module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Bock, Martin S. Andersen,
   "Preconditioner Design via the Bregman Divergence", arXiv:2304.12162,
   https://arxiv.org/abs/2304.12162. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12162.Defs
public import Papers.arxiv_2304_12162.BregmanOptimality
public import Papers.arxiv_2304_12162.RandomizedPreconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianRangeFinder

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.LinearAlgebra.Matrix.PseudoinverseComplement
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Probabilistic Bounds, Nyström Identities, and Errata (`arxiv-2304.12162`, Section 5)

Formalization of the probabilistic Bregman divergence suboptimality bounds, power-range Nyström
identity, single-pass equivalence, and source discrepancy refutations from Section 5 (`rsvd.tex`,
lines 51–236) of Andreas Bock and Martin S. Andersen, *Preconditioner Design via the Bregman
Divergence* (`arXiv:2304.12162`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Measurability and unconditional integrability**: Borel measurability and uniform boundedness
   of `Ω ↦ logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B)` and its excess over
   `scaledPrecond Q B r` wrt `stdGaussianMatrix n k`.
2. **Expected suboptimality (Theorem 5, `thm:expectation_of_sr`)**: absolute expectation bound
   `𝔼[D_LD(Ŝ⟨Ω⟩, S) - D_LD(Ŝ_r, S)] ≤ 2 ε c_r`, the sharper nonzero-rank relative bound
   `thm_expectation_of_sr_relative_rank` with `B.rank - r`, and the unconditional literal `n - r`
   relative bound `thm_expectation_of_sr_relative`.
3. **High-probability deviation bound (Theorem 6, `thm:point_probability_of_sr`)**: split tail
   bound with corrected sign `1 - 2 * t ^ (-p) - exp (-u ^ 2 / 2)`.
4. **Source discrepancy refutations (`rsvd.tex:85, 123, 146`)**: counterexamples to the pointwise
   and expectation truncation comparisons on `rsvd.tex:85`, the `n - r` lower bound on
   `rsvd.tex:123` when `B.rank < n`, and the probability sign slip `1 - 2 t^(-p) + exp (-u^2/2)`
   on `rsvd.tex:146, 154`.
5. **Power-range Nyström identity and single-pass equivalence (Lemma 2, `rsvd.tex:175-176,
   217-236`)**: `(G Θ) (Θᴴ G Θ)⁻¹ (G Θ)ᴴ = (G² Ω) (Ωᴴ G³ Ω)⁻¹ (G² Ω)ᴴ` and
   `singlePassApprox Θ G Ω = nystromApprox G Ω`, plus a concrete `Fin 2` non-vacuity witness.

## Source correspondence

- `rsvd.tex:51-68` (`thm:expectation_of_sr`): `measurable_logDetDiv_scaledRandPrecond`,
  `integrable_logDetDiv_scaledRandPrecond`, `integrable_logDetDiv_scaledRandPrecond_sub`,
  `integral_logDetDiv_scaledRandPrecond_sub_eq`, `thm_expectation_of_sr_absolute`,
  `thm_expectation_of_sr_relative_rank`, `thm_expectation_of_sr_relative`.
- `rsvd.tex:139-148` (`thm:point_probability_of_sr`): `thm_point_probability_of_sr`.
- `rsvd.tex:85, 123, 146, 154`: `erratum_rsvd_line85_counterexample`,
  `erratum_rsvd_line85_expectation_counterexample`, `erratum_rsvd_line123_counterexample`,
  `erratum_rsvd_line146_counterexample`.
- `rsvd.tex:175-176`: `powerRangeNystrom_eq`, `nystromApprox_eq_powerRangeNystrom`,
  `nystromApprox_eq_powerRangeNystrom_of_posDef`.
- `rsvd.tex:217-236` (Lemma 2, `eq:Gr_Theta:single_pass`):
  `isUnit_conjTranspose_mul_mul_of_singlePass`, `singlePassApprox_eq_of_isHermitian`,
  `singlePassApprox_eq_nystromApprox`, `singlePassApprox_eq_nystromApprox_of_posSemidef`,
  `exists_singlePass_powerRange_witness_fin_two`.

## Formalization Notes

- `rsvd.tex:85`: literal `‖G⟨Ω⟩ - G_r‖_F ≤ ‖G⟨Ω⟩ - G‖_F` (and its expectation under
  `stdGaussianMatrix 3 (1 + 2)`) fails when `r + p = n` (`G = diag(2, 1, 1)`, `r = 1`, `p = 2`).
- `rsvd.tex:123`: the intermediate lower bound `(n - r) * f(λ_{rank(B)}(G)) ≤ D_LD(Ŝ_r, S)` fails
  when `B.rank < n` (`n = 3`, `r = 0`, `p = 2`, `Q = 1`, `B = diag(1, 1, 0)`), although the final
  relative expectation bound in `thm:expectation_of_sr` with `n - r` holds unconditionally.
- `rsvd.tex:146, 154`: literal `1 - 2 t^{-p} + exp(-u² / 2)` exceeds `1` due to a `+` sign typo;
  the valid probability lower bound is `1 - 2 t^{-p} - exp(-u² / 2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_12162

open Matrix PaperLib.Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

/-! ### 0. Private Spectral, Algebraic, and Norm Helpers -/

section PrivateHelpers

private lemma mul_scaledMat_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {Q B : Matrix n n ℝ} (hQ : IsUnit Q) : Q * scaledMat Q B * Qᵀ = B := by
  have hQd := (isUnit_iff_isUnit_det Q).mp hQ
  have hQtd : IsUnit Qᵀ.det := by rw [det_transpose]; exact hQd
  rw [scaledMat_def, conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, mul_nonsing_inv Q hQd, Matrix.one_mul, Matrix.mul_assoc,
    transpose_nonsing_inv, nonsing_inv_mul Qᵀ hQtd, Matrix.mul_one]

private lemma rank_scaledMat_eq' {n : Type*} [Fintype n] [DecidableEq n]
    {Q B : Matrix n n ℝ} (hQ : IsUnit Q) : (scaledMat Q B).rank = B.rank := by
  refine le_antisymm ?_ ?_
  · rw [scaledMat_def]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · nth_rewrite 1 [← mul_scaledMat_mul_transpose (B := B) hQ]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private lemma pos_eigenvalues₀_of_lt_rank' {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.PosSemidef) {i : Fin (Fintype.card n)}
    (hi : (i : ℕ) < G.rank) : 0 < hG.isHermitian.eigenvalues₀ i := by
  refine lt_of_le_of_ne (hG.eigenvalues₀_nonneg i) fun h0 ↦ ?_
  have hle : G.rank ≤ (i : ℕ) := (hG.rank_le_iff_eigenvalues₀_eq_zero (i : ℕ)).mpr fun j hj ↦
    le_antisymm ((hG.isHermitian.eigenvalues₀_antitone hj).trans h0.symm.le)
      (hG.eigenvalues₀_nonneg j)
  omega

private lemma isHermitian_toEuclideanLin_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (i : Fin (Fintype.card n)) :
    H.toEuclideanLin
        ((isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace i) =
      hH.eigenvalues₀ i •
        (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace i := by
  rw [IsHermitian.eigenvalues₀]
  exact (isSymmetric_toEuclideanLin_iff.mpr hH).apply_eigenvectorBasis finrank_euclideanSpace i

private lemma posSemidef_eigenvalues₀_eq_singularValues' {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosSemidef) (i : Fin (Fintype.card n)) :
    hB.isHermitian.eigenvalues₀ i = (toEuclideanLin B).singularValues i := by
  let w := (isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian).eigenvectorBasis
    finrank_euclideanSpace
  have hw : ∀ j : Fin (Fintype.card n),
      (LinearMap.adjoint (toEuclideanLin B) ∘ₗ toEuclideanLin B) (w j) =
        (hB.isHermitian.eigenvalues₀ j ^ 2) • w j := fun j ↦ by
    have hj := isHermitian_toEuclideanLin_eigenvalues₀ hB.isHermitian j
    rw [LinearMap.comp_apply, show LinearMap.adjoint (toEuclideanLin B) = toEuclideanLin B from
      by rw [← toEuclideanLin_conjTranspose_eq_adjoint, hB.isHermitian.eq],
      hj, map_smul, hj, smul_smul, ← sq]
  exact (sq_eq_sq₀ (hB.eigenvalues₀_nonneg i) ((toEuclideanLin B).singularValues_nonneg i)).mp
    ((toEuclideanLin B).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis w (fun _ b hab ↦
      pow_le_pow_left₀ (hB.eigenvalues₀_nonneg b) (hB.isHermitian.eigenvalues₀_antitone hab) 2)
      hw i).symm

private lemma scalarLogDetGap_pos_of_pos {t : ℝ} (ht : 0 < t) :
    0 < 1 / (1 + t) - Real.log (1 / (1 + t)) - 1 := by
  have h1 : 1 < 1 + t := by linarith
  have hdiv_pos : 0 < 1 / (1 + t) := by positivity
  have hdiv_lt : 1 / (1 + t) < 1 := (div_lt_one (by positivity)).mpr h1
  linarith [Real.log_lt_sub_one_of_pos hdiv_pos hdiv_lt.ne]

private lemma scalarLogDetGap_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    1 / (1 + a) - Real.log (1 / (1 + a)) - 1 ≤
      1 / (1 + b) - Real.log (1 / (1 + b)) - 1 := by
  have hua : 1 ≤ 1 + a := by linarith
  have hvb : 1 ≤ 1 + b := by linarith
  have hlog : Real.log ((1 + a) / (1 + b)) ≤ (1 + a) / (1 + b) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by positivity) (by positivity))
  rw [Real.log_div (by positivity) (by positivity)] at hlog
  have hnum_nn : 0 ≤ (1 + b) - (1 + a) := by linarith
  have hdiv_le : ((1 + b) - (1 + a)) / ((1 + a) * (1 + b)) ≤ ((1 + b) - (1 + a)) / (1 + b) := by
    rw [mul_comm (1 + a) (1 + b), div_mul_eq_div_div]
    exact div_le_self (div_nonneg hnum_nn (by positivity)) hua
  have hfrac1 : 1 / (1 + a) - 1 / (1 + b) = ((1 + b) - (1 + a)) / ((1 + a) * (1 + b)) := by
    field_simp [(by positivity : 1 + a ≠ 0), (by positivity : 1 + b ≠ 0)]
  have hfrac2 : 1 - (1 + a) / (1 + b) = ((1 + b) - (1 + a)) / (1 + b) := by
    field_simp [(by positivity : 1 + b ≠ 0)]
  have hlog1a : Real.log (1 / (1 + a)) = -Real.log (1 + a) := by
    rw [one_div, Real.log_inv]
  have hlog1b : Real.log (1 / (1 + b)) = -Real.log (1 + b) := by
    rw [one_div, Real.log_inv]
  linarith

private lemma card_filter_Ico_fin {n r k : ℕ} (hrk : r ≤ k) (hkn : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) < k)).card = k - r := by
  rw [← Finset.card_fin (k - r)]
  symm
  refine Finset.card_bij (fun i _ ↦ ⟨r + i.1, by omega⟩) ?_ ?_ ?_
  · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1 - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

open scoped Matrix.Norms.Frobenius in
private lemma sum_sq_eigenvalues₀_tail_eq_frobenius_sub_truncatedSVD_sq {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef) (r : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ r ≤ (j : ℕ)),
        hG.isHermitian.eigenvalues₀ j ^ 2 =
      ‖G - G.truncatedSVD r‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sub_truncatedSVD_sq G r]
  refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by rw [min_self]; exact j.2⟩) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hb_lt : (b : ℕ) < Fintype.card (Fin n) := by simpa only [min_self] using b.isLt
    refine ⟨⟨b.1, hb_lt⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hb,
      Fin.ext rfl⟩
  · intro j _; dsimp only; rw [posSemidef_eigenvalues₀_eq_singularValues' hG j]

private lemma rank_le_fin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : B.rank ≤ n := by
  simpa only [Fintype.card_fin] using B.rank_le_card_height

private lemma logDetDiv_scaledPrecond_ge {n : ℕ} {Q B : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsUnit Q) (hB : B.PosSemidef) {r : ℕ} (hr : r < B.rank) :
    let lam := (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀
    let last : Fin (Fintype.card (Fin n)) :=
      ⟨B.rank - 1, by rw [Fintype.card_fin]; have := rank_le_fin B; omega⟩
    let denom := 1 / (1 + lam last) - Real.log (1 / (1 + lam last)) - 1
    0 < denom ∧ ((B.rank : ℝ) - r) * denom ≤ logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) ∧
      0 < logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) := by
  intro lam last denom
  let G := scaledMat Q B
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  have hBr_le : B.rank ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact rank_le_fin B
  have hrankG : G.rank = B.rank := rank_scaledMat_eq' hQ
  have hlast_pos : 0 < lam last := pos_eigenvalues₀_of_lt_rank' hG (by dsimp [last]; omega)
  have hdenom_pos : 0 < denom := scalarLogDetGap_pos_of_pos hlast_pos
  have hdiff_pos : 0 < (B.rank : ℝ) - r := by
    have : (r : ℝ) < B.rank := by exact_mod_cast hr
    linarith
  have hge : ((B.rank : ℝ) - r) * denom ≤ logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) := by
    rw [← conjTranspose_eq_transpose_of_trivial, logDetDiv_scaledPrecond_eq hQ hB r]
    let S := Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin n)) ↦ r ≤ (i : ℕ) ∧ (i : ℕ) < B.rank)
    have hcard : (S.card : ℝ) = (B.rank : ℝ) - r := by
      dsimp only [S]
      rw [card_filter_Ico_fin hr.le hBr_le, Nat.cast_sub hr.le]
    have hterm : ∀ i ∈ S, denom ≤ 1 / (1 + lam i) - Real.log (1 / (1 + lam i)) - 1 :=
      fun i hi ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine scalarLogDetGap_mono hlast_pos.le ?_
        exact hG.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
    calc ((B.rank : ℝ) - r) * denom
        = (S.card : ℝ) * denom := by rw [hcard]
      _ = ∑ _i ∈ S, denom := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, (1 / (1 + lam i) - Real.log (1 / (1 + lam i)) - 1) :=
          Finset.sum_le_sum hterm
  exact ⟨hdenom_pos, hge, (mul_pos hdiff_pos hdenom_pos).trans_le hge⟩

private lemma sum_tail_sq_eigenvalues₀_le {n : ℕ} {Q B : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsUnit Q) (hB : B.PosSemidef) {r : ℕ} (hr : r < B.rank) :
    let hG := posSemidef_scaledMat Q hB
    let lam := hG.isHermitian.eigenvalues₀
    let rIdx : Fin (Fintype.card (Fin n)) :=
      ⟨r, by rw [Fintype.card_fin]; have := rank_le_fin B; omega⟩
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ r ≤ (j : ℕ)), lam j ^ 2 ≤
      ((B.rank : ℝ) - r) * lam rIdx ^ 2 := by
  intro hG lam rIdx
  let G := scaledMat Q B
  have hBr_le : B.rank ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact rank_le_fin B
  have hrankG : G.rank = B.rank := rank_scaledMat_eq' hQ
  let S := Finset.univ.filter
    (fun j : Fin (Fintype.card (Fin n)) ↦ r ≤ (j : ℕ) ∧ (j : ℕ) < B.rank)
  have hsub :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ r ≤ (j : ℕ)), lam j ^ 2 =
        ∑ j ∈ S, lam j ^ 2 := by
    refine (Finset.sum_subset (fun j hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.1) fun j hj hnj ↦ ?_).symm
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hj hnj
    have h0 : lam j = 0 := hG.eigenvalues₀_eq_zero_of_rank_le hrankG.le j (hnj hj)
    rw [h0, zero_pow two_ne_zero]
  have hcard : (S.card : ℝ) = (B.rank : ℝ) - r := by
    dsimp only [S]; rw [card_filter_Ico_fin hr.le hBr_le, Nat.cast_sub hr.le]
  have hle : ∀ j ∈ S, lam j ^ 2 ≤ lam rIdx ^ 2 := fun j hj ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact pow_le_pow_left₀ (hG.eigenvalues₀_nonneg j)
      (hG.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj.1)) 2
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ r ≤ (j : ℕ)), lam j ^ 2
      = ∑ j ∈ S, lam j ^ 2 := hsub
    _ ≤ ∑ _j ∈ S, lam rIdx ^ 2 := Finset.sum_le_sum hle
    _ = ((B.rank : ℝ) - r) * lam rIdx ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

private lemma scalar_min_mul_sqrt_le {u q M N : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q)
    (hM : 0 ≤ M) (hMN : M ≤ N) :
    min (u + q) (Real.sqrt M) * Real.sqrt N ≤
      Real.sqrt M * (Real.sqrt (N - M + u ^ 2) + q) := by
  let A := Real.sqrt (N - M + u ^ 2)
  have hNMu_nn : 0 ≤ N - M + u ^ 2 := by linarith [sq_nonneg u]
  have hA_sq : A ^ 2 = N - M + u ^ 2 := Real.sq_sqrt hNMu_nn
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  by_cases hle : Real.sqrt M ≤ u
  · have hMu : M ≤ u ^ 2 := by
      calc M = Real.sqrt M ^ 2 := (Real.sq_sqrt hM).symm
        _ ≤ u ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    have hNA : Real.sqrt N ≤ A := Real.sqrt_le_sqrt (by linarith)
    exact mul_le_mul (min_le_right _ _) (hNA.trans (le_add_of_nonneg_right hq))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · push Not at hle
    let qmax := Real.sqrt M - u
    have hqmax_pos : 0 < qmax := sub_pos.mpr hle
    have huM : u ^ 2 ≤ M := by
      calc u ^ 2 ≤ Real.sqrt M ^ 2 := pow_le_pow_left₀ hu hle.le 2
        _ = M := Real.sq_sqrt hM
    have huA : u ≤ A := by
      rw [← Real.sqrt_sq hu]
      exact Real.sqrt_le_sqrt (by linarith)
    have hqmax_bd : Real.sqrt N ≤ A + qmax := by
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg hA_nn hqmax_pos.le, ?_⟩
      have hM_eq : M = (u + qmax) ^ 2 := by
        dsimp only [qmax]; rw [add_sub_cancel, Real.sq_sqrt hM]
      have hdiff : (A + qmax) ^ 2 - N = 2 * qmax * (A - u) := by
        calc (A + qmax) ^ 2 - N = A ^ 2 + 2 * A * qmax + qmax ^ 2 - N := by ring
          _ = 2 * qmax * (A - u) := by rw [hA_sq, hM_eq]; ring
      have hnn : 0 ≤ 2 * qmax * (A - u) :=
        mul_nonneg (mul_nonneg zero_le_two hqmax_pos.le) (sub_nonneg.mpr huA)
      linarith
    by_cases hqq : qmax ≤ q
    · exact mul_le_mul (min_le_right _ _) (hqmax_bd.trans (by linarith))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · push Not at hqq
      have hmin_eq : min (u + q) (Real.sqrt M) = u + q :=
        min_eq_left (by dsimp only [qmax] at hqq; linarith)
      have h0 : u * Real.sqrt N ≤ Real.sqrt M * A := by
        refine (sq_le_sq₀ (mul_nonneg hu (Real.sqrt_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _) hA_nn)).mp ?_
        have hN_nn : 0 ≤ N := hM.trans hMN
        rw [mul_pow, mul_pow, Real.sq_sqrt hN_nn, Real.sq_sqrt hM, hA_sq]
        have hprod : 0 ≤ (M - u ^ 2) * (N - M) :=
          mul_nonneg (sub_nonneg.mpr huM) (sub_nonneg.mpr hMN)
        linarith
      have h1 : Real.sqrt M * Real.sqrt N ≤ Real.sqrt M * (A + qmax) :=
        mul_le_mul_of_nonneg_left hqmax_bd (Real.sqrt_nonneg _)
      have hcomb : qmax * ((u + q) * Real.sqrt N) ≤ qmax * (Real.sqrt M * (A + q)) := by
        have hL : qmax * ((u + q) * Real.sqrt N) =
            (qmax - q) * (u * Real.sqrt N) + q * (Real.sqrt M * Real.sqrt N) := by
          have : Real.sqrt M = u + qmax := by dsimp only [qmax]; ring
          rw [this]; ring
        have hR : qmax * (Real.sqrt M * (A + q)) =
            (qmax - q) * (Real.sqrt M * A) + q * (Real.sqrt M * (A + qmax)) := by ring
        rw [hL, hR]
        exact add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hqq.le))
          (mul_le_mul_of_nonneg_left h1 hq)
      rw [hmin_eq]
      exact le_of_mul_le_mul_left hcomb hqmax_pos

end PrivateHelpers

/-! ### 1. Measurability and Unconditional Integrability -/

section Integrability

/-- Borel measurability of `Ω ↦ logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B)` on
`Matrix (Fin n) (Fin k) ℝ`. -/
theorem measurable_logDetDiv_scaledRandPrecond {n k : ℕ}
    {Q B : Matrix (Fin n) (Fin n) ℝ} (hQ : IsUnit Q) (hB : B.PosSemidef) :
    Measurable fun Ω : Matrix (Fin n) (Fin k) ℝ ↦
      logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) := by
  let G := scaledMat Q B
  let M : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun P ↦ (1 + P * G * P) * (1 + G)⁻¹
  have hM_cont : Continuous M :=
    (continuous_const.add ((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id)).matrix_mul continuous_const
  have htr_cont : Continuous fun P ↦ (M P).trace := hM_cont.matrix_trace
  have hdet_cont : Continuous fun P ↦ (M P).det := hM_cont.matrix_det
  have hφ_meas : Measurable fun P : Matrix (Fin n) (Fin n) ℝ ↦
      (M P).trace - Real.log (M P).det - (Fintype.card (Fin n) : ℝ) :=
    (htr_cont.measurable.sub (Real.measurable_log.comp hdet_cont.measurable)).sub_const _
  have hP_meas : Measurable fun Ω : Matrix (Fin n) (Fin k) ℝ ↦ (G * Ω).pinvProjLeft :=
    Matrix.measurable_pinvProjLeft.comp (continuous_const.matrix_mul continuous_id).measurable
  rw [show (fun Ω : Matrix (Fin n) (Fin k) ℝ ↦
        logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B)) =
      (fun P : Matrix (Fin n) (Fin n) ℝ ↦
        (M P).trace - Real.log (M P).det - (Fintype.card (Fin n) : ℝ)) ∘
        (fun Ω : Matrix (Fin n) (Fin k) ℝ ↦ (G * Ω).pinvProjLeft) from funext fun Ω ↦ by
    dsimp only [Function.comp_def, M]
    rw [scaledRandPrecond_eq_precondFromFactor, ← conjTranspose_eq_transpose_of_trivial,
      logDetDiv_precondFromFactor_eq hQ hB, logDetDiv_def, rangeProjApprox_def]
    simp only [RCLike.re_to_real]
    rfl]
  exact hφ_meas.comp hP_meas

/-- Unconditional Bochner integrability of
`Ω ↦ logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B)` wrt `stdGaussianMatrix n k`. -/
theorem integrable_logDetDiv_scaledRandPrecond {n k : ℕ}
    {Q B : Matrix (Fin n) (Fin n) ℝ} (hQ : IsUnit Q) (hB : B.PosSemidef) :
    Integrable (fun Ω : Matrix (Fin n) (Fin k) ℝ ↦
        logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B))
      (stdGaussianMatrix n k) := by
  let G := scaledMat Q B
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  have hG1 : (1 + G).PosDef := posDef_one_add_of_posSemidef hG
  have hS_pd : (Q * Qᵀ + B).PosDef := by
    rw [← conjTranspose_eq_transpose_of_trivial, add_eq_precondFromFactor_scaledMat hQ]
    exact precondFromFactor_posDef hQ hG
  open scoped Matrix.Norms.Frobenius in
  let C : ℝ := (1 + G)⁻¹.trace + ‖G‖ * ‖(1 + G)⁻¹‖ + Real.log (1 + G).det -
    (Fintype.card (Fin n) : ℝ)
  refine Integrable.of_bound
    (measurable_logDetDiv_scaledRandPrecond hQ hB).aestronglyMeasurable C
    (ae_of_all _ fun Ω ↦ ?_)
  open scoped Matrix.Norms.Frobenius in
  have hnn : 0 ≤ logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) :=
    PaperLib.Matrix.PosDef.logDetDiv_nonneg (posDef_scaledRandPrecond hQ hB Ω) hS_pd
  have hle : logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) ≤ C := by
    let H := rangeProjApprox (G * Ω) G
    have hH : H.PosSemidef := posSemidef_rangeProjApprox hG (G * Ω)
    have hH1 : (1 + H).PosDef := posDef_one_add_of_posSemidef hH
    have heq : logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) =
        ((1 + H) * (1 + G)⁻¹).trace - (Real.log (1 + H).det - Real.log (1 + G).det) -
          (Fintype.card (Fin n) : ℝ) := by
      rw [scaledRandPrecond_eq_precondFromFactor, ← conjTranspose_eq_transpose_of_trivial,
        logDetDiv_precondFromFactor_eq hQ hB,
        PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hH1 hG1]
      simp only [RCLike.re_to_real]
    have htr_split : ((1 + H) * (1 + G)⁻¹).trace =
        (1 + G)⁻¹.trace + (H * (1 + G)⁻¹).trace := by
      rw [Matrix.add_mul, Matrix.one_mul, trace_add]
    have hH_symm : Hᵀ = H := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
    have hcs : (H * (1 + G)⁻¹).trace ≤ ‖G‖ * ‖(1 + G)⁻¹‖ := by
      have hinner : (H * (1 + G)⁻¹).trace = ⟪H, (1 + G)⁻¹⟫_ℝ := by
        rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          conjTranspose_eq_transpose_of_trivial, hH_symm]
      rw [hinner]
      calc ⟪H, (1 + G)⁻¹⟫_ℝ ≤ |⟪H, (1 + G)⁻¹⟫_ℝ| := le_abs_self _
        _ ≤ ‖H‖ * ‖(1 + G)⁻¹‖ := abs_real_inner_le_norm H (1 + G)⁻¹
        _ ≤ ‖G‖ * ‖(1 + G)⁻¹‖ := mul_le_mul_of_nonneg_right
            (frobenius_norm_rangeProjApprox_le (G * Ω) G) (norm_nonneg _)
    have hdet_nn : 0 ≤ Real.log (1 + H).det := Real.log_nonneg hH.one_le_det_one_add
    rw [heq, htr_split]
    dsimp only [C]
    linarith
  rw [Real.norm_of_nonneg hnn]
  exact hle

/-- Unconditional Bochner integrability of the randomized Bregman excess
`Ω ↦ logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
  logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B)`
wrt `stdGaussianMatrix n k`. -/
theorem integrable_logDetDiv_scaledRandPrecond_sub {n k : ℕ}
    {Q B : Matrix (Fin n) (Fin n) ℝ} (hQ : IsUnit Q) (hB : B.PosSemidef) (r : ℕ) :
    Integrable (fun Ω : Matrix (Fin n) (Fin k) ℝ ↦
        logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
          logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B))
      (stdGaussianMatrix n k) :=
  (integrable_logDetDiv_scaledRandPrecond hQ hB).sub (integrable_const _)

/-- Linearity rewrite separating the constant deterministic Bregman divergence from the expectation
of `logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B)`. -/
theorem integral_logDetDiv_scaledRandPrecond_sub_eq {n k : ℕ}
    {Q B : Matrix (Fin n) (Fin n) ℝ} (hQ : IsUnit Q) (hB : B.PosSemidef) (r : ℕ) :
    ∫ Ω : Matrix (Fin n) (Fin k) ℝ,
        (logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
          logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B))
          ∂(stdGaussianMatrix n k) =
      (∫ Ω : Matrix (Fin n) (Fin k) ℝ,
          logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) ∂(stdGaussianMatrix n k)) -
        logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) := by
  rw [integral_sub (integrable_logDetDiv_scaledRandPrecond hQ hB) (integrable_const _),
    integral_const, probReal_univ, one_smul]

end Integrability

/-! ### 2. Expected and High-Probability Suboptimality Bounds -/

section RandomizedBounds

open scoped Matrix.Norms.Frobenius in
/-- **Absolute expectation suboptimality bound (`thm:expectation_of_sr`, `rsvd.tex:51-62`)**:
for invertible `Q`, positive semidefinite `B`, `2 ≤ p`, and `r + p ≤ B.rank`,
`𝔼[D_LD(Ŝ⟨Ω⟩, S) - D_LD(Ŝ_r, S)] ≤ 2 * ε * c_r`. -/
theorem thm_expectation_of_sr_absolute {n : ℕ} {Q B : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsUnit Q) (hB : B.PosSemidef) {r p : ℕ} (hp : 2 ≤ p) (hrp : r + p ≤ B.rank) :
    let G := scaledMat Q B
    let lam := (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀
    let last : Fin (Fintype.card (Fin n)) :=
      ⟨B.rank - 1, by rw [Fintype.card_fin]; have := rank_le_fin B; omega⟩
    let c_r := ‖(1 + G)⁻¹‖ + (r : ℝ) * (1 + lam last)⁻¹
    let ε := Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ r ≤ (j : ℕ)), lam j ^ 2)
    ∫ Ω : Matrix (Fin n) (Fin (r + p)) ℝ,
        (logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
          logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B))
          ∂(stdGaussianMatrix n (r + p)) ≤
      2 * ε * c_r := by
  intro G lam last c_r ε
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  have hB_pos : 0 < B.rank := by omega
  have hrp_G : r + p ≤ G.rank := (rank_scaledMat_eq' hQ).symm ▸ hrp
  have hae := hG.ae_posDef_transpose_mul_mul_stdGaussianMatrix (l := r + p) hrp_G
  have hpt : ∀ᵐ Ω ∂stdGaussianMatrix n (r + p),
      logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
          logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) ≤
        2 * c_r * ‖(1 - (G * Ω).pinvProjLeft) * G‖ := by
    filter_upwards [hae] with Ω ⟨_, _, _, hPGP_rk⟩
    have hrH : r ≤ (rangeProjApprox (G * Ω) G).rank := by
      rw [rangeProjApprox_def, hPGP_rk]; omega
    exact logDetDiv_scaledRandPrecond_sub_le hQ hB hB_pos Ω r hrH
  have hint_rhs : Integrable (fun Ω : Matrix (Fin n) (Fin (r + p)) ℝ ↦
      2 * c_r * ‖(1 - (G * Ω).pinvProjLeft) * G‖) (stdGaussianMatrix n (r + p)) :=
    (Matrix.integrable_frobenius_one_sub_pinvProjLeft_mul G).const_mul (2 * c_r)
  have hmono : ∫ Ω : Matrix (Fin n) (Fin (r + p)) ℝ,
        (logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
          logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B)) ∂(stdGaussianMatrix n (r + p)) ≤
      2 * c_r * ∫ Ω : Matrix (Fin n) (Fin (r + p)) ℝ,
        ‖(1 - (G * Ω).pinvProjLeft) * G‖ ∂(stdGaussianMatrix n (r + p)) := by
    calc ∫ Ω, (logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
            logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B)) ∂(stdGaussianMatrix n (r + p))
        ≤ ∫ Ω, 2 * c_r * ‖(1 - (G * Ω).pinvProjLeft) * G‖ ∂(stdGaussianMatrix n (r + p)) :=
          integral_mono_ae (integrable_logDetDiv_scaledRandPrecond_sub hQ hB r) hint_rhs hpt
      _ = 2 * c_r * ∫ Ω, ‖(1 - (G * Ω).pinvProjLeft) * G‖ ∂(stdGaussianMatrix n (r + p)) :=
          integral_const_mul _ _
  have hc_nn : 0 ≤ c_r :=
    add_nonneg (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg r) (inv_nonneg.mpr (by linarith [hG.eigenvalues₀_nonneg last])))
  have hhmt := Matrix.integral_frobenius_one_sub_pinvProjLeft_mul_le_hmt (k := r) hp G
  have hε_eq : Real.sqrt (1 + (r : ℝ) / ((p : ℝ) - 1)) * ‖G - G.truncatedSVD r‖ = ε := by
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hfac_nn : 0 ≤ 1 + (r : ℝ) / ((p : ℝ) - 1) :=
      add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg r) (by linarith))
    dsimp only [ε]
    rw [← Real.sqrt_sq (norm_nonneg (G - G.truncatedSVD r)), ← Real.sqrt_mul hfac_nn,
      sum_sq_eigenvalues₀_tail_eq_frobenius_sub_truncatedSVD_sq hG r]
  calc ∫ Ω, (logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
          logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B)) ∂(stdGaussianMatrix n (r + p))
      ≤ 2 * c_r * ∫ Ω, ‖(1 - (G * Ω).pinvProjLeft) * G‖ ∂(stdGaussianMatrix n (r + p)) := hmono
    _ ≤ 2 * c_r * (Real.sqrt (1 + (r : ℝ) / ((p : ℝ) - 1)) * ‖G - G.truncatedSVD r‖) :=
        mul_le_mul_of_nonneg_left hhmt (by positivity)
    _ = 2 * ε * c_r := by rw [hε_eq]; ring

open scoped Matrix.Norms.Frobenius in
/-- **Sharper rank-aware relative expectation suboptimality bound (`thm:expectation_of_sr`)**:
replaces `n - r` with the smaller nonzero-tail count `B.rank - r`. -/
theorem thm_expectation_of_sr_relative_rank {n : ℕ} {Q B : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsUnit Q) (hB : B.PosSemidef) {r p : ℕ} (hp : 2 ≤ p) (hrp : r + p ≤ B.rank) :
    let G := scaledMat Q B
    let lam := (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀
    let last : Fin (Fintype.card (Fin n)) :=
      ⟨B.rank - 1, by rw [Fintype.card_fin]; have := rank_le_fin B; omega⟩
    let rIdx : Fin (Fintype.card (Fin n)) :=
      ⟨r, by rw [Fintype.card_fin]; have := rank_le_fin B; omega⟩
    let c_r := ‖(1 + G)⁻¹‖ + (r : ℝ) * (1 + lam last)⁻¹
    let denom := 1 / (1 + lam last) - Real.log (1 / (1 + lam last)) - 1
    (∫ Ω : Matrix (Fin n) (Fin (r + p)) ℝ,
        logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B)
          ∂(stdGaussianMatrix n (r + p)) -
      logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B)) /
        logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) ≤
      2 * c_r * Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) / ((B.rank : ℝ) - r)) *
        (lam rIdx / denom) := by
  intro G lam last rIdx c_r denom
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  have hr_lt : r < B.rank := by omega
  obtain ⟨hdenom_pos, hDr_ge, _⟩ := logDetDiv_scaledPrecond_ge hQ hB hr_lt
  have habs := thm_expectation_of_sr_absolute hQ hB hp hrp
  rw [integral_logDetDiv_scaledRandPrecond_sub_eq hQ hB r] at habs
  have htail_le := sum_tail_sq_eigenvalues₀_le hQ hB hr_lt
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hfac_nn : 0 ≤ 1 + (r : ℝ) / ((p : ℝ) - 1) :=
    add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg r) (by linarith))
  have hdiff_pos : 0 < (B.rank : ℝ) - r := by
    have : (r : ℝ) < B.rank := by exact_mod_cast hr_lt
    linarith
  have hc_nn : 0 ≤ c_r :=
    add_nonneg (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg r) (inv_nonneg.mpr (by linarith [hG.eigenvalues₀_nonneg last])))
  have hε_le : Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ r ≤ (j : ℕ)), lam j ^ 2) ≤
      Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) * ((B.rank : ℝ) - r)) * lam rIdx := by
    calc Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ r ≤ (j : ℕ)),
            lam j ^ 2)
        ≤ Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) * (((B.rank : ℝ) - r) * lam rIdx ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htail_le hfac_nn)
      _ = Real.sqrt (((1 + (r : ℝ) / ((p : ℝ) - 1)) * ((B.rank : ℝ) - r)) * lam rIdx ^ 2) := by
          ring_nf
      _ = Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) * ((B.rank : ℝ) - r)) *
            Real.sqrt (lam rIdx ^ 2) := Real.sqrt_mul (mul_nonneg hfac_nn hdiff_pos.le) _
      _ = Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) * ((B.rank : ℝ) - r)) * lam rIdx := by
          rw [Real.sqrt_sq (hG.eigenvalues₀_nonneg rIdx)]
  have hsqrt_div :
      Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) * ((B.rank : ℝ) - r)) / ((B.rank : ℝ) - r) =
        Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) / ((B.rank : ℝ) - r)) := by
    calc Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) * ((B.rank : ℝ) - r)) / ((B.rank : ℝ) - r)
        = Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) * ((B.rank : ℝ) - r)) /
            Real.sqrt (((B.rank : ℝ) - r) ^ 2) := by rw [Real.sqrt_sq hdiff_pos.le]
      _ = Real.sqrt (((1 + (r : ℝ) / ((p : ℝ) - 1)) * ((B.rank : ℝ) - r)) /
            ((B.rank : ℝ) - r) ^ 2) := (Real.sqrt_div (mul_nonneg hfac_nn hdiff_pos.le) _).symm
      _ = Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) / ((B.rank : ℝ) - r)) := by
          congr 1; field_simp [hdiff_pos.ne']
  have hnum_le :
      ∫ Ω : Matrix (Fin n) (Fin (r + p)) ℝ,
          logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) ∂(stdGaussianMatrix n (r + p)) -
        logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) ≤
      2 * (Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) * ((B.rank : ℝ) - r)) * lam rIdx) * c_r :=
    habs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_le zero_le_two) hc_nn)
  have hdiv1 :
      (∫ Ω : Matrix (Fin n) (Fin (r + p)) ℝ,
          logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) ∂(stdGaussianMatrix n (r + p)) -
        logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B)) /
        logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) ≤
      (2 * (Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) * ((B.rank : ℝ) - r)) * lam rIdx) * c_r) /
        (((B.rank : ℝ) - r) * denom) := by
    refine div_le_div₀ ?_ hnum_le (mul_pos hdiff_pos hdenom_pos) hDr_ge
    exact mul_nonneg
      (mul_nonneg zero_le_two
        (mul_nonneg (Real.sqrt_nonneg _) (hG.eigenvalues₀_nonneg rIdx)))
      hc_nn
  refine hdiv1.trans_eq ?_
  calc (2 * (Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) * ((B.rank : ℝ) - r)) * lam rIdx) * c_r) /
        (((B.rank : ℝ) - r) * denom)
      = 2 * c_r *
          (Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) * ((B.rank : ℝ) - r)) / ((B.rank : ℝ) - r)) *
          (lam rIdx / denom) := by field_simp [hdiff_pos.ne', hdenom_pos.ne']
    _ = 2 * c_r * Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) / ((B.rank : ℝ) - r)) *
          (lam rIdx / denom) := by rw [hsqrt_div]

open scoped Matrix.Norms.Frobenius in
/-- **Relative expectation suboptimality bound (`thm:expectation_of_sr`, `rsvd.tex:63-68`)**:
holds unconditionally with literal `n - r` for every invertible `Q`, positive semidefinite `B`,
`2 ≤ p`, and `r + p ≤ B.rank`. -/
theorem thm_expectation_of_sr_relative {n : ℕ} {Q B : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsUnit Q) (hB : B.PosSemidef) {r p : ℕ} (hp : 2 ≤ p) (hrp : r + p ≤ B.rank) :
    let G := scaledMat Q B
    let lam := (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀
    let last : Fin (Fintype.card (Fin n)) :=
      ⟨B.rank - 1, by rw [Fintype.card_fin]; have := rank_le_fin B; omega⟩
    let rIdx : Fin (Fintype.card (Fin n)) :=
      ⟨r, by rw [Fintype.card_fin]; have := rank_le_fin B; omega⟩
    let c_r := ‖(1 + G)⁻¹‖ + (r : ℝ) * (1 + lam last)⁻¹
    let denom := 1 / (1 + lam last) - Real.log (1 / (1 + lam last)) - 1
    (∫ Ω : Matrix (Fin n) (Fin (r + p)) ℝ,
        logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B)
          ∂(stdGaussianMatrix n (r + p)) -
      logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B)) /
        logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) ≤
      2 * c_r * Real.sqrt ((1 + (r : ℝ) / ((p : ℝ) - 1)) / ((n : ℝ) - r)) *
        (lam rIdx / denom) := by
  intro G lam last rIdx c_r denom
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  have hBr_le : B.rank ≤ n := rank_le_fin B
  have hBr_pos : 0 < B.rank := by omega
  have hr_lt : r < B.rank := by omega
  have hrankG : G.rank = B.rank := rank_scaledMat_eq' hQ
  obtain ⟨hdenom_pos, hDr_ge, _⟩ := logDetDiv_scaledPrecond_ge hQ hB hr_lt
  let M : ℝ := (B.rank : ℝ) - r
  let N : ℝ := (n : ℝ) - r
  let S_rk := Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ (j : ℕ) < B.rank)
  let s : ℝ := ∑ j ∈ S_rk, (1 + lam j)⁻¹ ^ 2
  let u : ℝ := Real.sqrt s
  let q : ℝ := (r : ℝ) * (1 + lam last)⁻¹
  have hM_pos : 0 < M := by
    dsimp only [M]
    have : (r : ℝ) < B.rank := by exact_mod_cast hr_lt
    linarith
  have hMN : M ≤ N := by
    dsimp only [M, N]
    have : (B.rank : ℝ) ≤ n := by exact_mod_cast hBr_le
    linarith
  have hN_pos : 0 < N := lt_of_lt_of_le hM_pos hMN
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hq_nn : 0 ≤ q :=
    mul_nonneg (Nat.cast_nonneg r) (inv_nonneg.mpr (by linarith [hG.eigenvalues₀_nonneg last]))
  have hnorm_sq : ‖(1 + G)⁻¹‖ ^ 2 = N - M + u ^ 2 := by
    let S_tail := Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ B.rank ≤ (j : ℕ))
    have hnot : Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ ¬ ((j : ℕ) < B.rank)) =
        S_tail := by ext j; simp [S_tail, not_lt]
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin (Fintype.card (Fin n))))
      (fun j : Fin (Fintype.card (Fin n)) ↦ (j : ℕ) < B.rank) (fun j ↦ (1 + lam j)⁻¹ ^ 2)).symm
    rw [hnot] at hsplit
    have htail_sum : ∑ j ∈ S_tail, (1 + lam j)⁻¹ ^ 2 = (n : ℝ) - B.rank := by
      have hterm : ∀ j ∈ S_tail, (1 + lam j)⁻¹ ^ 2 = 1 := fun j hj ↦ by
        have hjG : G.rank ≤ (j : ℕ) := hrankG.symm ▸ (Finset.mem_filter.mp hj).2
        dsimp only [lam]
        rw [hG.eigenvalues₀_eq_zero_of_rank_le le_rfl j hjG]; norm_num
      have hS_tail_eq : S_tail = Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦
          B.rank ≤ (j : ℕ) ∧ (j : ℕ) < Fintype.card (Fin n)) := by
        ext j
        simp only [S_tail, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨h, j.isLt⟩, fun h ↦ h.1⟩
      have hcard : (S_tail.card : ℝ) = (n : ℝ) - B.rank := by
        rw [hS_tail_eq, card_filter_Ico_fin (by rw [Fintype.card_fin]; exact hBr_le) le_rfl,
          Fintype.card_fin, Nat.cast_sub hBr_le]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    rw [frobenius_norm_sq_one_add_inv hG, hsplit, htail_sum, Real.sq_sqrt hs_nn]
    dsimp only [M, N, s]; ring
  have hc_eq : c_r = Real.sqrt (N - M + u ^ 2) + q := by
    have h1 : ‖(1 + G)⁻¹‖ = Real.sqrt (N - M + u ^ 2) := by
      rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
    dsimp only [c_r, q]; rw [h1]
  have hrp_G : r + p ≤ G.rank := hrankG.symm ▸ hrp
  have hae := hG.ae_posDef_transpose_mul_mul_stdGaussianMatrix (l := r + p) hrp_G
  have hpt : ∀ᵐ Ω ∂stdGaussianMatrix n (r + p),
      logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
          logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) ≤
        2 * min (u + q) (Real.sqrt M) * ‖(1 - (G * Ω).pinvProjLeft) * G‖ := by
    filter_upwards [hae] with Ω ⟨_, _, _, hPGP_rk⟩
    have hrH : r ≤ (rangeProjApprox (G * Ω) G).rank := by
      rw [rangeProjApprox_def, hPGP_rk]; omega
    have h1 := logDetDiv_scaledRandPrecond_sub_le_rankSum hQ hB hBr_pos Ω r hrH
    have h2 := logDetDiv_scaledRandPrecond_sub_le_sqrtRank hQ hB Ω r hrH
    by_cases hmin : u + q ≤ Real.sqrt M
    · rwa [min_eq_left hmin]
    · rw [min_eq_right (le_of_not_ge hmin)]; exact h2
  let kmin := min (u + q) (Real.sqrt M)
  have hkmin_nn : 0 ≤ kmin := le_min (add_nonneg hu_nn hq_nn) (Real.sqrt_nonneg _)
  have hint_rhs : Integrable (fun Ω : Matrix (Fin n) (Fin (r + p)) ℝ ↦
      2 * kmin * ‖(1 - (G * Ω).pinvProjLeft) * G‖) (stdGaussianMatrix n (r + p)) :=
    (Matrix.integrable_frobenius_one_sub_pinvProjLeft_mul G).const_mul (2 * kmin)
  have hmono : ∫ Ω : Matrix (Fin n) (Fin (r + p)) ℝ,
        (logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
          logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B)) ∂(stdGaussianMatrix n (r + p)) ≤
      2 * kmin * ∫ Ω : Matrix (Fin n) (Fin (r + p)) ℝ,
        ‖(1 - (G * Ω).pinvProjLeft) * G‖ ∂(stdGaussianMatrix n (r + p)) := by
    calc ∫ Ω, (logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
            logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B)) ∂(stdGaussianMatrix n (r + p))
        ≤ ∫ Ω, 2 * kmin * ‖(1 - (G * Ω).pinvProjLeft) * G‖ ∂(stdGaussianMatrix n (r + p)) :=
          integral_mono_ae (integrable_logDetDiv_scaledRandPrecond_sub hQ hB r) hint_rhs hpt
      _ = 2 * kmin * ∫ Ω, ‖(1 - (G * Ω).pinvProjLeft) * G‖ ∂(stdGaussianMatrix n (r + p)) :=
          integral_const_mul _ _
  have hhmt := Matrix.integral_frobenius_one_sub_pinvProjLeft_mul_le_hmt (k := r) hp G
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let fac : ℝ := 1 + (r : ℝ) / ((p : ℝ) - 1)
  have hfac_nn : 0 ≤ fac := add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg r) (by linarith))
  have htail_le := sum_tail_sq_eigenvalues₀_le hQ hB hr_lt
  have hnorm_tail : ‖G - G.truncatedSVD r‖ ≤ Real.sqrt M * lam rIdx := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (hG.eigenvalues₀_nonneg rIdx))).mp ?_
    rw [← sum_sq_eigenvalues₀_tail_eq_frobenius_sub_truncatedSVD_sq hG r, mul_pow,
      Real.sq_sqrt hM_pos.le]
    exact htail_le
  have hnum_le :
      ∫ Ω : Matrix (Fin n) (Fin (r + p)) ℝ,
          logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) ∂(stdGaussianMatrix n (r + p)) -
        logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) ≤
      2 * (kmin * Real.sqrt M) * Real.sqrt fac * lam rIdx := by
    rw [← integral_logDetDiv_scaledRandPrecond_sub_eq hQ hB r]
    calc ∫ Ω, (logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
            logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B)) ∂(stdGaussianMatrix n (r + p))
        ≤ 2 * kmin * ∫ Ω, ‖(1 - (G * Ω).pinvProjLeft) * G‖ ∂(stdGaussianMatrix n (r + p)) :=
          hmono
      _ ≤ 2 * kmin * (Real.sqrt fac * ‖G - G.truncatedSVD r‖) :=
          mul_le_mul_of_nonneg_left hhmt (by positivity)
      _ ≤ 2 * kmin * (Real.sqrt fac * (Real.sqrt M * lam rIdx)) := by gcongr
      _ = 2 * (kmin * Real.sqrt M) * Real.sqrt fac * lam rIdx := by ring
  have hdiv_le :
      (∫ Ω : Matrix (Fin n) (Fin (r + p)) ℝ,
          logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) ∂(stdGaussianMatrix n (r + p)) -
        logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B)) /
        logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) ≤
      (2 * (kmin * Real.sqrt M) * Real.sqrt fac * lam rIdx) / (M * denom) := by
    refine div_le_div₀ ?_ hnum_le (mul_pos hM_pos hdenom_pos) hDr_ge
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hkmin_nn (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _)) (hG.eigenvalues₀_nonneg rIdx)
  have hscalar := scalar_min_mul_sqrt_le hu_nn hq_nn hM_pos.le hMN
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hk_div : kmin * Real.sqrt M / M ≤ c_r / Real.sqrt N := by
    have hM_sq : M = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt hM_pos.le).symm
    calc kmin * Real.sqrt M / M = kmin / Real.sqrt M := by
          nth_rewrite 2 [hM_sq]; field_simp [hsqrtM_pos.ne']
      _ = (kmin * Real.sqrt N) / (Real.sqrt M * Real.sqrt N) := by
          field_simp [hsqrtM_pos.ne', hsqrtN_pos.ne']
      _ ≤ (Real.sqrt M * (Real.sqrt (N - M + u ^ 2) + q)) / (Real.sqrt M * Real.sqrt N) := by
          gcongr
      _ = c_r / Real.sqrt N := by
          rw [← hc_eq]; field_simp [hsqrtM_pos.ne', hsqrtN_pos.ne']
  calc (∫ Ω : Matrix (Fin n) (Fin (r + p)) ℝ,
          logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) ∂(stdGaussianMatrix n (r + p)) -
        logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B)) /
        logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B)
      ≤ (2 * (kmin * Real.sqrt M) * Real.sqrt fac * lam rIdx) / (M * denom) := hdiv_le
    _ = 2 * (kmin * Real.sqrt M / M) * Real.sqrt fac * (lam rIdx / denom) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ ≤ 2 * (c_r / Real.sqrt N) * Real.sqrt fac * (lam rIdx / denom) := by
        have hlam_nn : 0 ≤ lam rIdx := hG.eigenvalues₀_nonneg rIdx
        gcongr
    _ = 2 * c_r * (Real.sqrt fac / Real.sqrt N) * (lam rIdx / denom) := by ring
    _ = 2 * c_r * Real.sqrt (fac / N) * (lam rIdx / denom) := by
        rw [← Real.sqrt_div hfac_nn]

open scoped Matrix.Norms.Frobenius in
/-- **High-probability Bregman suboptimality deviation bound (`thm:point_probability_of_sr`,
`rsvd.tex:139-148`)**: for invertible `Q`, positive semidefinite `B`, `4 ≤ p`, `r + p ≤ B.rank`,
`1 ≤ t`, and `0 ≤ u` (in particular `1 ≤ u`), with corrected sign `- Real.exp (-u ^ 2 / 2)`. -/
theorem thm_point_probability_of_sr {n : ℕ} {Q B : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsUnit Q) (hB : B.PosSemidef) {r p : ℕ} (hp : 4 ≤ p) (hrp : r + p ≤ B.rank)
    {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) :
    let G := scaledMat Q B
    let lam := (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀
    let last : Fin (Fintype.card (Fin n)) :=
      ⟨B.rank - 1, by rw [Fintype.card_fin]; have := rank_le_fin B; omega⟩
    let c_r := ‖(1 + G)⁻¹‖ + (r : ℝ) * (1 + lam last)⁻¹
    let τ := (1 + t * Real.sqrt (3 * (r : ℝ) / ((p : ℝ) + 1))) *
        Real.sqrt (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ r ≤ (j : ℕ)),
          lam j ^ 2) +
      u * t * (Real.exp 1 * Real.sqrt ((r : ℝ) + p) / ((p : ℝ) + 1)) *
        (toEuclideanLin G).singularValues r
    1 - 2 * t ^ (-(p : ℝ)) - Real.exp (-u ^ 2 / 2) ≤
      (stdGaussianMatrix n (r + p)).real
        {Ω : Matrix (Fin n) (Fin (r + p)) ℝ |
          logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
              logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) ≤
            2 * c_r * τ} := by
  intro G lam last c_r τ
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  have hB_pos : 0 < B.rank := by omega
  have hrp_G : r + p ≤ G.rank := (rank_scaledMat_eq' hQ).symm ▸ hrp
  have hc_nn : 0 ≤ c_r :=
    add_nonneg (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg r) (inv_nonneg.mpr (by linarith [hG.eigenvalues₀_nonneg last])))
  have hτ_eq : (1 + t * Real.sqrt (3 * (r : ℝ) / ((p : ℝ) + 1))) * ‖G - G.truncatedSVD r‖ +
      u * t * (Real.exp 1 * Real.sqrt ((r : ℝ) + p) / ((p : ℝ) + 1)) *
        (toEuclideanLin G).singularValues r = τ := by
    dsimp only [τ]
    rw [← Real.sqrt_sq (norm_nonneg (G - G.truncatedSVD r)),
      sum_sq_eigenvalues₀_tail_eq_frobenius_sub_truncatedSVD_sq hG r]
  let μ := stdGaussianMatrix n (r + p)
  let A : Set (Matrix (Fin n) (Fin (r + p)) ℝ) := {Ω | ‖(1 - (G * Ω).pinvProjLeft) * G‖ ≤ τ}
  let Bset : Set (Matrix (Fin n) (Fin (r + p)) ℝ) :=
    {Ω | logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
      logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) ≤ 2 * c_r * τ}
  let E_rank : Set (Matrix (Fin n) (Fin (r + p)) ℝ) :=
    {Ω | r ≤ (rangeProjApprox (G * Ω) G).rank}
  have hae_rank : ∀ᵐ Ω ∂μ, Ω ∈ E_rank := by
    filter_upwards [hG.ae_posDef_transpose_mul_mul_stdGaussianMatrix (l := r + p) hrp_G]
      with Ω ⟨_, _, _, hPGP_rk⟩
    change r ≤ (rangeProjApprox (G * Ω) G).rank
    rw [rangeProjApprox_def, hPGP_rk]
    omega
  have hA_sub : A ⊆ Bset ∪ E_rankᶜ := fun Ω hΩ ↦ by
    by_cases hE : Ω ∈ E_rank
    · left
      have hdet := logDetDiv_scaledRandPrecond_sub_le hQ hB hB_pos Ω r hE
      exact hdet.trans (mul_le_mul_of_nonneg_left hΩ (by positivity))
    · exact Or.inr hE
  have hcompl : μ E_rankᶜ = 0 := ae_iff.mp hae_rank
  have hμ_le : μ A ≤ μ Bset := by
    calc μ A ≤ μ (Bset ∪ E_rankᶜ) := measure_mono hA_sub
      _ ≤ μ Bset + μ E_rankᶜ := measure_union_le _ _
      _ = μ Bset := by rw [hcompl, add_zero]
  have hreal_le : μ.real A ≤ μ.real Bset := ENNReal.toReal_mono (measure_ne_top μ Bset) hμ_le
  have hhmt :=
    Matrix.measureReal_frobenius_one_sub_pinvProjLeft_mul_le_ge_hmt_split (k := r) hp G ht hu
  rw [hτ_eq] at hhmt
  exact hhmt.trans hreal_le

end RandomizedBounds

/-! ### 3. Refutation of `rsvd.tex` Statement and Proof Slips -/

section Errata

open scoped Matrix.Norms.Frobenius in
/-- **Refutation of `rsvd.tex:85` (pointwise form)**: `‖G⟨Ω⟩ - G_r‖_F ≤ ‖G⟨Ω⟩ - G‖_F` fails
for `n = 3`, `r = 1`, `p = 2` with `G = diag(2, 1, 1)` and `Ω = 1` (where `G.PosSemidef`,
`r + p ≤ G.rank`, and `(G⟨Ω⟩).rank = r + p`). -/
theorem erratum_rsvd_line85_counterexample :
    ∃ (G : Matrix (Fin 3) (Fin 3) ℝ) (Ω : Matrix (Fin 3) (Fin (1 + 2)) ℝ),
      G.PosSemidef ∧ 1 + 2 ≤ G.rank ∧ (rangeProjApprox (G * Ω) G).rank = 1 + 2 ∧
        ¬ (‖rangeProjApprox (G * Ω) G - G.truncatedSVD 1‖ ≤
          ‖rangeProjApprox (G * Ω) G - G‖) := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]
  let Ω : Matrix (Fin 3) (Fin (1 + 2)) ℝ := 1
  have hG_psd : G.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hG_unit : IsUnit G := (isUnit_iff_isUnit_det G).mpr <| by
    dsimp only [G]
    rw [det_diagonal, Fin.prod_univ_three]
    norm_num
  have hG_rk : G.rank = 3 := (Matrix.rank_of_isUnit G hG_unit).trans (Fintype.card_fin 3)
  have hGΩ_eq : G * Ω = G := Matrix.mul_one G
  have hH_eq : rangeProjApprox (G * Ω) G = G := by
    rw [rangeProjApprox_def, hGΩ_eq, hG_unit.pinvProjLeft_eq_one, Matrix.one_mul,
      Matrix.mul_one]
  have hpos : 0 < ‖G - G.truncatedSVD 1‖ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
    have hle := Matrix.rank_truncatedSVD_le G 1
    rw [← heq, hG_rk] at hle
    omega
  refine ⟨G, Ω, hG_psd, by omega, by rw [hH_eq, hG_rk], ?_⟩
  rw [hH_eq, sub_self, norm_zero]
  exact not_le.mpr hpos

open scoped Matrix.Norms.Frobenius in
/-- **Refutation of `rsvd.tex:85` (expectation form)**:
`𝔼[‖G⟨Ω⟩ - G_r‖_F] ≤ 𝔼[‖G⟨Ω⟩ - G‖_F]` fails under `Ω ~ stdGaussianMatrix 3 (1 + 2)` for
`G = diag(2, 1, 1)` (`r = 1`, `p = 2`, `1 + 2 ≤ G.rank`, and `(G⟨Ω⟩).rank = 1 + 2` a.s.). -/
theorem erratum_rsvd_line85_expectation_counterexample :
    ∃ G : Matrix (Fin 3) (Fin 3) ℝ,
      G.PosSemidef ∧ 1 + 2 ≤ G.rank ∧
        (∀ᵐ Ω ∂stdGaussianMatrix 3 (1 + 2), (rangeProjApprox (G * Ω) G).rank = 1 + 2) ∧
        ¬ (∫ Ω : Matrix (Fin 3) (Fin (1 + 2)) ℝ,
              ‖rangeProjApprox (G * Ω) G - G.truncatedSVD 1‖ ∂(stdGaussianMatrix 3 (1 + 2)) ≤
            ∫ Ω : Matrix (Fin 3) (Fin (1 + 2)) ℝ,
              ‖rangeProjApprox (G * Ω) G - G‖ ∂(stdGaussianMatrix 3 (1 + 2))) := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]
  have hG_psd : G.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hG_unit : IsUnit G := (isUnit_iff_isUnit_det G).mpr <| by
    dsimp only [G]
    rw [det_diagonal, Fin.prod_univ_three]
    norm_num
  have hG_rk : G.rank = 3 := (Matrix.rank_of_isUnit G hG_unit).trans (Fintype.card_fin 3)
  have hae := hG_psd.ae_posDef_transpose_mul_mul_stdGaussianMatrix (l := 1 + 2) (by omega)
  have hae_eq : ∀ᵐ Ω ∂stdGaussianMatrix 3 (1 + 2), rangeProjApprox (G * Ω) G = G := by
    filter_upwards [hae] with Ω ⟨_, hGΩ_inj, _, _⟩
    have hGΩ_unit : IsUnit (G * Ω) := mulVec_injective_iff_isUnit.mp hGΩ_inj
    rw [rangeProjApprox_def, hGΩ_unit.pinvProjLeft_eq_one, Matrix.one_mul,
      Matrix.mul_one]
  have hrhs0 : ∫ Ω : Matrix (Fin 3) (Fin (1 + 2)) ℝ,
      ‖rangeProjApprox (G * Ω) G - G‖ ∂(stdGaussianMatrix 3 (1 + 2)) = 0 := by
    rw [integral_congr_ae (hae_eq.mono fun Ω hΩ ↦ by rw [hΩ, sub_self, norm_zero]),
      integral_zero]
  have hlhs : ∫ Ω : Matrix (Fin 3) (Fin (1 + 2)) ℝ,
      ‖rangeProjApprox (G * Ω) G - G.truncatedSVD 1‖ ∂(stdGaussianMatrix 3 (1 + 2)) =
      ‖G - G.truncatedSVD 1‖ := by
    rw [integral_congr_ae (hae_eq.mono fun Ω hΩ ↦ by rw [hΩ]), integral_const, probReal_univ,
      one_smul]
  have hpos : 0 < ‖G - G.truncatedSVD 1‖ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
    have hle := Matrix.rank_truncatedSVD_le G 1
    rw [← heq, hG_rk] at hle
    omega
  refine ⟨G, hG_psd, by omega, ?_, ?_⟩
  · filter_upwards [hae_eq] with Ω hΩ
    rw [hΩ, hG_rk]
  · rw [hlhs, hrhs0]
    exact not_le.mpr hpos

/-- **Refutation of `rsvd.tex:123`**: `(n - r) * f(λ_{rank(B)}(G)) ≤ D_LD(Ŝ_r, S)` fails even
under the standing hypotheses `2 ≤ p` and `r + p ≤ B.rank` when `B.rank < n` (`n = 3`, `r = 0`,
`p = 2`, `Q = 1`, `B = diag(1, 1, 0)`). -/
theorem erratum_rsvd_line123_counterexample :
    ∃ (Q B : Matrix (Fin 3) (Fin 3) ℝ),
      IsUnit Q ∧ ∃ hB : B.PosSemidef,
        let r : ℕ := 0
        let p : ℕ := 2
        2 ≤ p ∧ r + p ≤ B.rank ∧ 0 < B.rank ∧ B.rank < 3 ∧
          let hG := posSemidef_scaledMat Q hB
          let lam := hG.isHermitian.eigenvalues₀
          have hBr_lt : B.rank - 1 < 3 := by
            have hBr_le : B.rank ≤ 3 := rank_le_fin B
            omega
          ¬ (((3 : ℝ) - (0 : ℕ)) *
              (1 / (1 + lam ⟨B.rank - 1, hBr_lt⟩) -
                Real.log (1 / (1 + lam ⟨B.rank - 1, hBr_lt⟩)) - 1) ≤
            logDetDiv (scaledPrecond Q B 0) (Q * Qᵀ + B)) := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := 1
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
  have hQ : IsUnit Q := isUnit_one
  have hB : B.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hG_eq : scaledMat Q B = B := by
    rw [scaledMat_def, show Q = 1 from rfl, inv_one, conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one]
  let e : OrthonormalBasis (Fin (Fintype.card (Fin 3))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).reindex (finCongr (Fintype.card_fin 3).symm)
  let μ : Fin (Fintype.card (Fin 3)) → ℝ := ![(1 : ℝ), 1, 0] ∘ Fin.cast (Fintype.card_fin 3)
  have heig : hB.isHermitian.eigenvalues₀ = μ := by
    refine (isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace e (fun i j hij ↦ ?_) fun i ↦ ?_
    · fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | exact le_rfl | exact zero_le_one
    · ext j
      fin_cases i <;> fin_cases j <;>
        simp [e, B, μ, OrthonormalBasis.reindex_apply, toLpLin_apply,
          EuclideanSpace.basisFun_apply]
  have h01_ne : (0 : Fin (Fintype.card (Fin 3))) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp [Fintype.card_fin] at this
  have hB_rk : B.rank = 2 := by
    rw [hB.isHermitian.rank_eq_card_non_zero_eigenvalues₀, heig,
      show Fintype.card {i : Fin (Fintype.card (Fin 3)) // μ i ≠ 0} =
        (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦ μ i ≠ 0).card from
        Fintype.card_subtype _,
      show (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦ μ i ≠ 0) = {0, 1} from by
        ext i; fin_cases i
        · simp [show μ 0 = 1 from rfl]
        · refine iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change (1 : ℝ) ≠ 0; norm_num⟩)
            (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
              (Fin.ext (by simp [Fintype.card_fin])))))
        · refine iff_of_false (fun h ↦ (Finset.mem_filter.mp h).2 rfl) (fun h ↦ ?_)
          rcases Finset.mem_insert.mp h with h0 | h1
          · exact absurd (congrArg Fin.val h0) (by simp)
          · exact absurd (congrArg Fin.val (Finset.mem_singleton.mp h1))
              (by simp [Fintype.card_fin])]
    rw [Finset.card_pair h01_ne]
  refine ⟨Q, B, hQ, hB, le_rfl, by omega, by omega, by omega, ?_⟩
  dsimp only
  intro hle
  have hlam : (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ = μ := by
    have hsub : ∀ {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian),
        A = B → hA.eigenvalues₀ = hB.isHermitian.eigenvalues₀ := by
      intro A hA h; subst h; rfl
    exact (hsub _ hG_eq).trans heig
  have hD_eq : logDetDiv (scaledPrecond Q B 0) (Q * Qᵀ + B) =
      2 * (1 / (1 + (1 : ℝ)) - Real.log (1 / (1 + (1 : ℝ))) - 1) := by
    rw [← conjTranspose_eq_transpose_of_trivial, logDetDiv_scaledPrecond_eq hQ hB 0,
      show Finset.univ.filter (fun i : Fin (Fintype.card (Fin 3)) ↦
          0 ≤ (i : ℕ) ∧ (i : ℕ) < B.rank) = {0, 1} from by
        ext i; fin_cases i
        · simp [hB_rk]
        · refine iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hB_rk]⟩)
            (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
              (Fin.ext (by simp [Fintype.card_fin])))))
        · refine iff_of_false (fun h ↦ by
              have hlt := (Finset.mem_filter.mp h).2.2
              simp [hB_rk] at hlt)
            (fun h ↦ ?_)
          rcases Finset.mem_insert.mp h with h0 | h1
          · exact absurd (congrArg Fin.val h0) (by simp)
          · exact absurd (congrArg Fin.val (Finset.mem_singleton.mp h1))
              (by simp [Fintype.card_fin]),
      Finset.sum_pair h01_ne, hlam]
    have hμ0 : μ 0 = 1 := rfl
    have hμ1 : μ 1 = 1 := by
      have h1eq : (1 : Fin (Fintype.card (Fin 3))) = ⟨1, by simp [Fintype.card_fin]⟩ :=
        Fin.ext (by simp [Fintype.card_fin])
      rw [h1eq]; rfl
    rw [hμ0, hμ1]
    ring
  have hpos_term : 0 < 1 / (1 + (1 : ℝ)) - Real.log (1 / (1 + (1 : ℝ))) - 1 :=
    scalarLogDetGap_pos_of_pos zero_lt_one
  rw [hD_eq, hlam] at hle
  have hμ_last : μ ⟨B.rank - 1, by
      have hBr_le : B.rank ≤ 3 := rank_le_fin B
      rw [Fintype.card_fin]; omega⟩ = 1 := by
    rw [show (⟨B.rank - 1, _⟩ : Fin (Fintype.card (Fin 3))) = ⟨1, by simp [Fintype.card_fin]⟩
      from Fin.ext (by simp [hB_rk])]
    rfl
  rw [hμ_last] at hle
  simp only [Nat.cast_zero, sub_zero] at hle
  linarith

/-- **Refutation of `rsvd.tex:146, 154`**: the probability expression `1 - 2 * t ^ (-p) +
exp (-u ^ 2 / 2)` exceeds `1` (at `t = 2`, `p = 4`, `u = 1`) due to the `+` sign typo. -/
theorem erratum_rsvd_line146_counterexample :
    1 < 1 - 2 * (2 : ℝ) ^ (-(4 : ℝ)) + Real.exp (-(1 : ℝ) ^ 2 / 2) := by
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 8 := by
    rw [Real.rpow_neg zero_le_two, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hexp : (1 / 2 : ℝ) < Real.exp (-(1 : ℝ) ^ 2 / 2) := by
    have h := Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
    linarith [show -(1 : ℝ) ^ 2 / 2 = -(1 / 2 : ℝ) by norm_num]
  linarith

end Errata

/-! ### 4. Power-Range Nyström Identity and Single-Pass Equivalence -/

section PowerRangeAndSinglePass

variable {𝕜 n k : Type*} [RCLike 𝕜] [Fintype n] [Fintype k] [DecidableEq k]

/-- **Power-range Nyström identity (`rsvd.tex:175-176`)**: for Hermitian `G`, QR-like sketch
factorization `G * Ω = Θ * R` with invertible `R`, and invertible `Θᴴ * G * Θ`, the compressed
Gram matrix `Ωᴴ * G ^ 3 * Ω` is invertible and
`(G * Θ) * (Θᴴ * G * Θ)⁻¹ * (G * Θ)ᴴ = (G ^ 2 * Ω) * (Ωᴴ * G ^ 3 * Ω)⁻¹ * (G ^ 2 * Ω)ᴴ`. -/
theorem powerRangeNystrom_eq [DecidableEq n] {G : Matrix n n 𝕜} (hG : G.IsHermitian)
    {Ω Θ : Matrix n k 𝕜} {R : Matrix k k 𝕜} (hQR : G * Ω = Θ * R) (hR : IsUnit R)
    (hΘGΘ : IsUnit (Θᴴ * G * Θ)) :
    IsUnit (Ωᴴ * G ^ 3 * Ω) ∧
      (G * Θ) * (Θᴴ * G * Θ)⁻¹ * (G * Θ)ᴴ =
        (G ^ 2 * Ω) * (Ωᴴ * G ^ 3 * Ω)⁻¹ * (G ^ 2 * Ω)ᴴ := by
  have hRh : IsUnit Rᴴ := by rw [← star_eq_conjTranspose]; exact hR.star
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  have hRhdet : IsUnit Rᴴ.det := (isUnit_iff_isUnit_det Rᴴ).mp hRh
  have hΘGΘ_det : IsUnit (Θᴴ * G * Θ).det := (isUnit_iff_isUnit_det _).mp hΘGΘ
  have hgram : Ωᴴ * G ^ 3 * Ω = Rᴴ * (Θᴴ * G * Θ) * R := by
    have hconj : Ωᴴ * G = Rᴴ * Θᴴ := by
      simpa only [conjTranspose_mul, hG.eq] using congrArg Matrix.conjTranspose hQR
    calc Ωᴴ * G ^ 3 * Ω
        = (Ωᴴ * G) * G * (G * Ω) := by
            rw [show G ^ 3 = G * G * G from by
              rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]]
            simp only [Matrix.mul_assoc]
      _ = (Rᴴ * Θᴴ) * G * (Θ * R) := by rw [hconj, hQR]
      _ = Rᴴ * (Θᴴ * G * Θ) * R := by simp only [Matrix.mul_assoc]
  have hunit : IsUnit (Ωᴴ * G ^ 3 * Ω) := by
    rw [hgram]; exact (hRh.mul hΘGΘ).mul hR
  have hinv : (Ωᴴ * G ^ 3 * Ω)⁻¹ = R⁻¹ * (Θᴴ * G * Θ)⁻¹ * Rᴴ⁻¹ := by
    rw [hgram]
    refine Matrix.inv_eq_right_inv ?_
    calc Rᴴ * (Θᴴ * G * Θ) * R * (R⁻¹ * (Θᴴ * G * Θ)⁻¹ * Rᴴ⁻¹)
        = Rᴴ * (Θᴴ * G * Θ) * (R * R⁻¹) * (Θᴴ * G * Θ)⁻¹ * Rᴴ⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = Rᴴ * ((Θᴴ * G * Θ) * (Θᴴ * G * Θ)⁻¹) * Rᴴ⁻¹ := by
            rw [mul_nonsing_inv R hRdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [mul_nonsing_inv _ hΘGΘ_det, Matrix.mul_one, mul_nonsing_inv Rᴴ hRhdet]
  have hG2Ω : G ^ 2 * Ω = (G * Θ) * R := by
    rw [pow_two, Matrix.mul_assoc, hQR, Matrix.mul_assoc]
  have hG2Ωh : (G ^ 2 * Ω)ᴴ = Rᴴ * (G * Θ)ᴴ := by rw [hG2Ω, conjTranspose_mul]
  refine ⟨hunit, ?_⟩
  rw [hG2Ωh, hG2Ω, hinv]
  calc (G * Θ) * (Θᴴ * G * Θ)⁻¹ * (G * Θ)ᴴ
      = (G * Θ) * ((R * R⁻¹) * (Θᴴ * G * Θ)⁻¹ * (Rᴴ⁻¹ * Rᴴ)) * (G * Θ)ᴴ := by
          rw [mul_nonsing_inv R hRdet, nonsing_inv_mul Rᴴ hRhdet, Matrix.one_mul, Matrix.mul_one]
    _ = ((G * Θ) * R) * (R⁻¹ * (Θᴴ * G * Θ)⁻¹ * Rᴴ⁻¹) * (Rᴴ * (G * Θ)ᴴ) := by
          simp only [Matrix.mul_assoc]

/-- **`nystromApprox` form of the power-range Nyström identity (`rsvd.tex:175-176`)**: when
`Θᴴ * G * Θ` is invertible and `G * Ω = Θ * R` with invertible `R`, `nystromApprox G Θ` equals
both `(G ^ 2 * Ω) * (Ωᴴ * G ^ 3 * Ω)⁻¹ * (G ^ 2 * Ω)ᴴ` and `nystromApprox G (G * Ω)`. -/
theorem nystromApprox_eq_powerRangeNystrom [DecidableEq n] {G : Matrix n n 𝕜}
    (hG : G.IsHermitian) {Ω Θ : Matrix n k 𝕜} {R : Matrix k k 𝕜} (hQR : G * Ω = Θ * R)
    (hR : IsUnit R) (hΘGΘ : IsUnit (Θᴴ * G * Θ)) :
    nystromApprox G Θ = (G ^ 2 * Ω) * (Ωᴴ * G ^ 3 * Ω)⁻¹ * (G ^ 2 * Ω)ᴴ ∧
      nystromApprox G Θ = nystromApprox G (G * Ω) := by
  obtain ⟨hunit, heq⟩ := powerRangeNystrom_eq hG hQR hR hΘGΘ
  have hΘGΘ_herm : (Θᴴ * G * Θ).IsHermitian := by
    simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hG.eq,
      Matrix.mul_assoc]
  have hΩG3Ω_herm : (Ωᴴ * G ^ 3 * Ω).IsHermitian := by
    have hG3 : (G ^ 3).IsHermitian := by
      rw [IsHermitian, show G ^ 3 = G * G * G from by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]]
      simp only [conjTranspose_mul, hG.eq, Matrix.mul_assoc]
    simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hG3.eq,
      Matrix.mul_assoc]
  have hnysΘ : nystromApprox G Θ = (G * Θ) * (Θᴴ * G * Θ)⁻¹ * (G * Θ)ᴴ := by
    rw [nystromApprox_def, hermitianPseudoInverse_of_isUnit hΘGΘ_herm hΘGΘ]
  have hnysGΩ : nystromApprox G (G * Ω) =
      (G ^ 2 * Ω) * (Ωᴴ * G ^ 3 * Ω)⁻¹ * (G ^ 2 * Ω)ᴴ := by
    have h1 : G * (G * Ω) = G ^ 2 * Ω := by rw [pow_two, Matrix.mul_assoc]
    have h2 : (G * Ω)ᴴ * G * (G * Ω) = Ωᴴ * G ^ 3 * Ω := by
      rw [conjTranspose_mul, hG.eq, show G ^ 3 = G * G * G from by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]]
      simp only [Matrix.mul_assoc]
    rw [nystromApprox_def, h1, h2, hermitianPseudoInverse_of_isUnit hΩG3Ω_herm hunit]
  exact ⟨hnysΘ.trans heq, (hnysΘ.trans heq).trans hnysGΩ.symm⟩

/-- Positive-definite specialization of `nystromApprox_eq_powerRangeNystrom`. -/
theorem nystromApprox_eq_powerRangeNystrom_of_posDef [DecidableEq n] {G : Matrix n n 𝕜}
    (hG : G.IsHermitian) {Ω Θ : Matrix n k 𝕜} {R : Matrix k k 𝕜} (hQR : G * Ω = Θ * R)
    (hR : IsUnit R) (hΘGΘ : (Θᴴ * G * Θ).PosDef) :
    nystromApprox G Θ = (G ^ 2 * Ω) * (Ωᴴ * G ^ 3 * Ω)⁻¹ * (G ^ 2 * Ω)ᴴ ∧
      nystromApprox G Θ = nystromApprox G (G * Ω) :=
  nystromApprox_eq_powerRangeNystrom hG hQR hR hΘGΘ.isUnit

/-- Invertibility of the compressed Gram matrix `Ωᴴ * G * Ω` under the single-pass hypotheses
of `rsvd.tex:217-236`. -/
theorem isUnit_conjTranspose_mul_mul_of_singlePass {G : Matrix n n 𝕜} (hG : G.IsHermitian)
    {Ω Θ : Matrix n k 𝕜} {R : Matrix k k 𝕜} (hQR : G * Ω = Θ * R) (hR : IsUnit R)
    (hΘΩ : IsUnit (Θᴴ * Ω)) : IsUnit (Ωᴴ * G * Ω) := by
  have hRh : IsUnit Rᴴ := by rw [← star_eq_conjTranspose]; exact hR.star
  have hconj : Ωᴴ * G = Rᴴ * Θᴴ := by
    simpa only [conjTranspose_mul, hG.eq] using congrArg Matrix.conjTranspose hQR
  rw [hconj, Matrix.mul_assoc]
  exact hRh.mul hΘΩ

/-- **Single-pass randomized SVD equivalence (`rsvd.tex:217-236`)**: when `G.IsHermitian`,
`Θᴴ * Θ = 1`, `G * Ω = Θ * R` with invertible `R`, and `Θᴴ * Ω` is invertible,
`singlePassApprox Θ G Ω = (G * Ω) * (Ωᴴ * G * Ω)⁻¹ * (G * Ω)ᴴ`. -/
theorem singlePassApprox_eq_of_isHermitian {G : Matrix n n 𝕜} (hG : G.IsHermitian)
    {Ω Θ : Matrix n k 𝕜} {R : Matrix k k 𝕜} (hΘ : Θᴴ * Θ = 1) (hQR : G * Ω = Θ * R)
    (hR : IsUnit R) (hΘΩ : IsUnit (Θᴴ * Ω)) :
    singlePassApprox Θ G Ω = (G * Ω) * (Ωᴴ * G * Ω)⁻¹ * (G * Ω)ᴴ := by
  have hRh : IsUnit Rᴴ := by rw [← star_eq_conjTranspose]; exact hR.star
  have hRhdet : IsUnit Rᴴ.det := (isUnit_iff_isUnit_det Rᴴ).mp hRh
  have hΘΩ_det : IsUnit (Θᴴ * Ω).det := (isUnit_iff_isUnit_det _).mp hΘΩ
  have hconj : Ωᴴ * G = Rᴴ * Θᴴ := by
    simpa only [conjTranspose_mul, hG.eq] using congrArg Matrix.conjTranspose hQR
  have hgram : Ωᴴ * G * Ω = Rᴴ * (Θᴴ * Ω) := by rw [hconj, Matrix.mul_assoc]
  have hinv_eq : (Θᴴ * Ω)⁻¹ = (Ωᴴ * G * Ω)⁻¹ * Rᴴ := by
    have hinv : (Ωᴴ * G * Ω)⁻¹ = (Θᴴ * Ω)⁻¹ * Rᴴ⁻¹ := by
      rw [hgram]
      refine Matrix.inv_eq_right_inv ?_
      calc Rᴴ * (Θᴴ * Ω) * ((Θᴴ * Ω)⁻¹ * Rᴴ⁻¹)
          = Rᴴ * ((Θᴴ * Ω) * (Θᴴ * Ω)⁻¹) * Rᴴ⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [mul_nonsing_inv _ hΘΩ_det, Matrix.mul_one, mul_nonsing_inv Rᴴ hRhdet]
    rw [hinv, Matrix.mul_assoc, nonsing_inv_mul Rᴴ hRhdet, Matrix.mul_one]
  have hmid : Θᴴ * G * Ω = R := by
    rw [Matrix.mul_assoc, hQR, ← Matrix.mul_assoc, hΘ, Matrix.one_mul]
  calc singlePassApprox Θ G Ω
      = Θ * ((Θᴴ * G * Ω) * (Θᴴ * Ω)⁻¹) * Θᴴ := singlePassApprox_def Θ G Ω
    _ = Θ * (R * ((Ωᴴ * G * Ω)⁻¹ * Rᴴ)) * Θᴴ := by rw [hmid, hinv_eq]
    _ = (Θ * R) * (Ωᴴ * G * Ω)⁻¹ * (Rᴴ * Θᴴ) := by simp only [Matrix.mul_assoc]
    _ = (G * Ω) * (Ωᴴ * G * Ω)⁻¹ * (G * Ω)ᴴ := by
        rw [← hQR, conjTranspose_mul, hG.eq, ← hconj]

/-- **Single-pass Nyström equivalence (`rsvd.tex:217-236`)**: under the single-pass QR and
invertibility hypotheses with `G.IsHermitian`, `singlePassApprox Θ G Ω = nystromApprox G Ω`. -/
theorem singlePassApprox_eq_nystromApprox {G : Matrix n n 𝕜} (hG : G.IsHermitian)
    {Ω Θ : Matrix n k 𝕜} {R : Matrix k k 𝕜} (hΘ : Θᴴ * Θ = 1) (hQR : G * Ω = Θ * R)
    (hR : IsUnit R) (hΘΩ : IsUnit (Θᴴ * Ω)) :
    singlePassApprox Θ G Ω = nystromApprox G Ω := by
  have hunit := isUnit_conjTranspose_mul_mul_of_singlePass hG hQR hR hΘΩ
  have hherm : (Ωᴴ * G * Ω).IsHermitian := by
    simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hG.eq,
      Matrix.mul_assoc]
  rw [singlePassApprox_eq_of_isHermitian hG hΘ hQR hR hΘΩ, nystromApprox_def,
    hermitianPseudoInverse_of_isUnit hherm hunit]

/-- Positive-semidefinite specialization of `singlePassApprox_eq_nystromApprox`. -/
theorem singlePassApprox_eq_nystromApprox_of_posSemidef {G : Matrix n n 𝕜} (hG : G.PosSemidef)
    {Ω Θ : Matrix n k 𝕜} {R : Matrix k k 𝕜} (hΘ : Θᴴ * Θ = 1) (hQR : G * Ω = Θ * R)
    (hR : IsUnit R) (hΘΩ : IsUnit (Θᴴ * Ω)) :
    singlePassApprox Θ G Ω = nystromApprox G Ω :=
  singlePassApprox_eq_nystromApprox hG.isHermitian hΘ hQR hR hΘΩ

/-- Concrete `Fin 2 × Fin 1` non-vacuity witness showing joint satisfiability of the hypotheses in
`powerRangeNystrom_eq` and `singlePassApprox_eq_nystromApprox`. -/
theorem exists_singlePass_powerRange_witness_fin_two :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (Ω Θ : Matrix (Fin 2) (Fin 1) ℝ)
        (R : Matrix (Fin 1) (Fin 1) ℝ),
      G.PosSemidef ∧ Θᴴ * Θ = 1 ∧ G * Ω = Θ * R ∧ IsUnit R ∧ IsUnit (Θᴴ * Ω) ∧
        IsUnit (Θᴴ * G * Θ) ∧
        nystromApprox G Θ = nystromApprox G (G * Ω) ∧
        singlePassApprox Θ G Ω = nystromApprox G Ω := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let Ω : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let Θ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  have hG : G.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hΘ : Θᴴ * Θ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Θ, Matrix.mul_apply, Fin.sum_univ_two]
  have hQR : G * Ω = Θ * R := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, Ω, Θ, R, Matrix.mul_apply, Fin.sum_univ_two]
  have hR : IsUnit R := (isUnit_iff_isUnit_det R).mpr <| by
    rw [det_fin_one]; norm_num [R]
  have hΘΩ : IsUnit (Θᴴ * Ω) := (isUnit_iff_isUnit_det _).mpr <| by
    rw [det_fin_one]; simp [Θ, Ω, Matrix.mul_apply, Fin.sum_univ_two]
  have hΘGΘ : IsUnit (Θᴴ * G * Θ) := (isUnit_iff_isUnit_det _).mpr <| by
    rw [det_fin_one]; simp [Θ, G, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨G, Ω, Θ, R, hG, hΘ, hQR, hR, hΘΩ, hΘGΘ,
    (nystromApprox_eq_powerRangeNystrom hG.isHermitian hQR hR hΘGΘ).2,
    singlePassApprox_eq_nystromApprox hG.isHermitian hΘ hQR hR hΘΩ⟩

end PowerRangeAndSinglePass

end Papers.arxiv_2304_12162

end
