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
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import PaperLib.LinearAlgebra.Matrix.PseudoinverseComplement
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Deterministic Randomized-Preconditioning Bounds (`arxiv-2304.12162`, Section 5)

Formalization of the deterministic range-projector, spectral, and Bregman suboptimality results
from Section 5 (`rsvd.tex`, lines 1–50 and 70–115) of Andreas Bock and Martin S. Andersen,
*Preconditioner Design via the Bregman Divergence* (`arXiv:2304.12162`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Range-projector positivity, QR equivalence, and Courant–Fischer eigenvalue bounds**:
   `posSemidef_rangeProjApprox`, `posDef_scaledRandPrecond`,
   `orthProjApprox_eq_rangeProjApprox_of_qr`, `eigenvalues₀_rangeProjApprox_le`, and
   `rangeProjApprox_eigenvalues₀_ge_min_nonzero`.
2. **Orthogonal Frobenius decomposition and Ruhe spectral-gap bound**:
   `frobenius_norm_sq_rangeProjApprox_sub_eq`,
   `frobenius_norm_sq_proj_mul_le_sum_eigenvalues₀_mul`,
   `sum_sq_eigenvalues₀_sub_rangeProjApprox_le`, and `frobenius_norm_sq_one_add_inv`.
3. **Deterministic Bregman suboptimality bounds**:
   `logDetDiv_scaledRandPrecond_sub_le`, `logDetDiv_scaledRandPrecond_sub_le_rankSum`, and
   `logDetDiv_scaledRandPrecond_sub_le_sqrtRank`.

Theorem 5 (`thm:expectation_of_sr`), Theorem 6 (`thm:point_probability_of_sr`), `rsvd.tex`
errata refutations, the power-range Nyström identity (`rsvd.tex:175-176`), and Lemma 2
(`rsvd.tex:217-236`) live in `Papers/arxiv_2304_12162/RandomizedBounds.lean`.
-/

public section

noncomputable section

open Matrix PaperLib.Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2304_12162

/-! ### 0. Private Spectral and Trace Helpers -/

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
    {G : Matrix n n ℝ} (hG : G.PosSemidef) {i : Fin (Fintype.card n)} (hi : (i : ℕ) < G.rank) :
    0 < hG.isHermitian.eigenvalues₀ i := by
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

private lemma eq_of_antitone_map_eq {m : ℕ} {f g : Fin m → ℝ}
    (hf : Antitone f) (hg : Antitone g)
    (hmap : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) : f = g := by
  have hcnt : ∀ t : ℝ, (Finset.univ.filter fun j ↦ t < f j).card =
      (Finset.univ.filter fun j ↦ t < g j).card := fun t ↦ by
    have h1 := congrArg (Multiset.countP (fun x ↦ decide (t < x))) hmap
    simpa only [Multiset.countP_map, Function.comp_def, decide_eq_true_eq,
      ← Finset.filter_val, Finset.card_def] using h1
  funext i
  refine le_antisymm ?_ ?_ <;> by_contra! hlt
  · have hge : i.1 + 1 ≤ (Finset.univ.filter fun j ↦ g i < f j).card := by
      rw [← Fin.card_Iic i]
      refine Finset.card_le_card fun j hj ↦ ?_
      rw [Finset.mem_Iic] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hlt (hf hj)⟩
    have hle : (Finset.univ.filter fun j ↦ g i < g j).card ≤ i.1 := by
      rw [← Fin.card_Iio i]
      refine Finset.card_le_card fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      by_contra! hji
      exact absurd hj.2 (not_lt.mpr (hg hji))
    linarith [hcnt (g i)]
  · have hge : i.1 + 1 ≤ (Finset.univ.filter fun j ↦ f i < g j).card := by
      rw [← Fin.card_Iic i]
      refine Finset.card_le_card fun j hj ↦ ?_
      rw [Finset.mem_Iic] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hlt (hg hj)⟩
    have hle : (Finset.univ.filter fun j ↦ f i < f j).card ≤ i.1 := by
      rw [← Fin.card_Iio i]
      refine Finset.card_le_card fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      by_contra! hji
      exact absurd hj.2 (not_lt.mpr (hf hji))
    linarith [hcnt (f i)]

open scoped Matrix.Norms.Frobenius in
private lemma frob_sq_eq_trace_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

private lemma trace_sq_eq_sum_sq_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (A * A).trace = ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i ^ 2 := by
  rw [← pow_two, hA.trace_pow_eq_sum_eigenvalues_pow 2, RCLike.ofReal_real_eq_id]
  simp only [id_eq]
  rw [← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hA.eigenvalues_apply_equivOfCardEq i]

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) : (1 : Matrix n n ℝ).toEuclideanLin v = v := by
  simp [toEuclideanLin, toLpLin_one]

private lemma toEuclideanLin_mul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [toEuclideanLin, toLpLin_mul_same]

private lemma toEuclideanLin_one_add_inv_eigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.PosSemidef) (j : Fin (Fintype.card n)) :
    (1 + G)⁻¹.toEuclideanLin
        ((isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian).eigenvectorBasis
          finrank_euclideanSpace j) =
      (1 + hG.isHermitian.eigenvalues₀ j)⁻¹ •
        (isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian).eigenvectorBasis
          finrank_euclideanSpace j := by
  have hG1 := posDef_one_add_of_posSemidef hG
  have hdet : IsUnit (1 + G).det := (isUnit_iff_isUnit_det _).mp hG1.isUnit
  let b := (isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian).eigenvectorBasis
    finrank_euclideanSpace
  have hb_one_add : (1 + G).toEuclideanLin (b j) =
      (1 + hG.isHermitian.eigenvalues₀ j) • b j := by
    rw [map_add, LinearMap.add_apply, toEuclideanLin_one_apply,
      isHermitian_toEuclideanLin_eigenvalues₀ hG.isHermitian j, add_smul, one_smul]
  have hcomp : (1 + G)⁻¹.toEuclideanLin ((1 + G).toEuclideanLin (b j)) = b j := by
    rw [← toEuclideanLin_mul_apply, nonsing_inv_mul _ hdet, toEuclideanLin_one_apply]
  have h1 := congrArg (1 + G)⁻¹.toEuclideanLin hb_one_add
  rw [hcomp, map_smul] at h1
  have hne : 1 + hG.isHermitian.eigenvalues₀ j ≠ 0 := by linarith [hG.eigenvalues₀_nonneg j]
  have h2 := congrArg ((1 + hG.isHermitian.eigenvalues₀ j)⁻¹ • ·) h1.symm
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2

private lemma trace_of_eigenbasis {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (b : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n))
    {d : Fin (Fintype.card n) → ℝ} (hb : ∀ i, M.toEuclideanLin (b i) = d i • b i) :
    M.trace = ∑ i, d i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  obtain ⟨U, hU, hk⟩ := exists_mem_unitaryGroup_mul_mul_star_apply_self_eq_inner M (b.reindex e)
  have htr : M.trace = ∑ k, ⟪(b.reindex e) k, M.toEuclideanLin ((b.reindex e) k)⟫_ℝ := by
    calc M.trace = (star U * U * M).trace := by rw [Unitary.star_mul_self_of_mem hU, Matrix.one_mul]
      _ = (star U * (U * M)).trace := by rw [Matrix.mul_assoc]
      _ = (U * M * star U).trace := trace_mul_comm _ _
      _ = ∑ k, ⟪(b.reindex e) k, M.toEuclideanLin ((b.reindex e) k)⟫_ℝ :=
          Finset.sum_congr rfl fun k _ ↦ hk k
  rw [htr]; simp only [OrthonormalBasis.reindex_apply]; rw [← Equiv.sum_comp e.symm]
  simp only [hb, real_inner_smul_right, b.inner_eq_one, mul_one]

private lemma posSemidef_of_eigenbasis_real {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {m : ℕ}
    (v : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ n)) (μ : Fin m → ℝ)
    (hμ_nn : ∀ i, 0 ≤ μ i) (hv : ∀ i, M.toEuclideanLin (v i) = μ i • v i) :
    M.PosSemidef := by
  have hsymm : M.toEuclideanLin.IsSymmetric := fun x y ↦ by
    conv_lhs => rw [← v.sum_repr' x, ← v.sum_repr' y]
    conv_rhs => rw [← v.sum_repr' x, ← v.sum_repr' y]
    simp only [map_sum, map_smul, hv, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, orthonormal_iff_ite.mp v.orthonormal]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [mul_one, mul_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hHerm : M.IsHermitian := isSymmetric_toEuclideanLin_iff.mp hsymm
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  let y : EuclideanSpace ℝ n := WithLp.toLp 2 x
  rw [star_trivial, show x ⬝ᵥ M *ᵥ x = RCLike.re ⟪M.toEuclideanLin y, y⟫_ℝ from by
      rw [RCLike.re_to_real, hsymm y y]
      simp [y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm],
    LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis M.toEuclideanLin v hv y]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ_nn i) (sq_nonneg _)

private lemma trace_eq_rank_of_symm_idempotent {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hPt : Pᵀ = P) (hPP : P * P = P) : P.trace = (P.rank : ℝ) := by
  classical
  have hP_herm : P.IsHermitian := isHermitian_iff_isSymm.mpr hPt
  let b := (isSymmetric_toEuclideanLin_iff.mpr hP_herm).eigenvectorBasis finrank_euclideanSpace
  let ν := hP_herm.eigenvalues₀
  have hν_sq : ∀ j, ν j ^ 2 = ν j := fun j ↦ by
    have h1 : (P * P).toEuclideanLin (b j) = (ν j ^ 2) • b j := by
      rw [toEuclideanLin_mul_apply, isHermitian_toEuclideanLin_eigenvalues₀ hP_herm j, map_smul,
        isHermitian_toEuclideanLin_eigenvalues₀ hP_herm j, smul_smul, ← sq]
    rw [hPP, isHermitian_toEuclideanLin_eigenvalues₀ hP_herm j] at h1
    exact smul_left_injective ℝ (b.orthonormal.ne_zero j) h1.symm
  have hν_01 : ∀ j, ν j = 0 ∨ ν j = 1 := fun j ↦
    (mul_eq_zero.mp (by linarith [hν_sq j] : ν j * (ν j - 1) = 0)).imp id fun h1 ↦ by linarith
  have hfilt : ∑ j : Fin (Fintype.card n), ν j =
      ((Finset.univ.filter fun j : Fin (Fintype.card n) ↦ ν j ≠ 0).card : ℝ) := by
    rw [← Finset.sum_filter_of_ne (p := fun j ↦ ν j ≠ 0) fun _ _ hne ↦ hne,
      Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact Finset.sum_congr rfl fun j hj ↦ (hν_01 j).resolve_left (Finset.mem_filter.mp hj).2
  rw [trace_of_eigenbasis b fun j ↦ isHermitian_toEuclideanLin_eigenvalues₀ hP_herm j, hfilt,
    hP_herm.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]

end PrivateHelpers

/-! ### 1. Range-Projector Positivity, QR Equivalence, and Courant–Fischer Bounds -/

section RangeProjectorSpectral

variable {n k : Type*} [Fintype n] [Fintype k]

/-- The real range-projector approximation `rangeProjApprox Y G = P_Y * G * P_Y` is positive
semidefinite whenever `G.PosSemidef`. -/
theorem posSemidef_rangeProjApprox {G : Matrix n n ℝ} (hG : G.PosSemidef) (Y : Matrix n k ℝ) :
    (rangeProjApprox Y G).PosSemidef := by
  rw [rangeProjApprox_def]
  nth_rewrite 1 [← transpose_pinvProjLeft Y]
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hG.conjTranspose_mul_mul_same Y.pinvProjLeft

/-- Rank bound `(rangeProjApprox Y G).rank ≤ Y.rank`. -/
theorem rank_rangeProjApprox_le_right (Y : Matrix n k ℝ) (G : Matrix n n ℝ) :
    (rangeProjApprox Y G).rank ≤ Y.rank := by
  rw [rangeProjApprox_def]
  calc (Y.pinvProjLeft * G * Y.pinvProjLeft).rank
      ≤ (Y.pinvProjLeft * G).rank := rank_mul_le_left _ _
    _ ≤ Y.pinvProjLeft.rank := rank_mul_le_left _ _
    _ = (Y * Y.pinv).rank := by rw [pinvProjLeft_def]
    _ ≤ Y.rank := rank_mul_le_left _ _

/-- Rank bound `(rangeProjApprox Y G).rank ≤ G.rank`. -/
theorem rank_rangeProjApprox_le_left (Y : Matrix n k ℝ) (G : Matrix n n ℝ) :
    (rangeProjApprox Y G).rank ≤ G.rank := by
  rw [rangeProjApprox_def]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- Representation `scaledRandPrecond Q B Ω = precondFromFactor Q (rangeProjApprox (G * Ω) G)`. -/
theorem scaledRandPrecond_eq_precondFromFactor [DecidableEq n] (Q B : Matrix n n ℝ)
    (Ω : Matrix n k ℝ) :
    scaledRandPrecond Q B Ω =
      precondFromFactor Q (rangeProjApprox (scaledMat Q B * Ω) (scaledMat Q B)) := by
  rw [scaledRandPrecond_def, precondFromFactor_def, conjTranspose_eq_transpose_of_trivial]

/-- For invertible `Q` and `B.PosSemidef`, `scaledRandPrecond Q B Ω` is positive definite for all
sketch matrices `Ω`. -/
theorem posDef_scaledRandPrecond [DecidableEq n] {Q B : Matrix n n ℝ} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (Ω : Matrix n k ℝ) : (scaledRandPrecond Q B Ω).PosDef := by
  rw [scaledRandPrecond_eq_precondFromFactor]
  exact precondFromFactor_posDef hQ (posSemidef_rangeProjApprox (posSemidef_scaledMat Q hB) _)

/-- Representation of `scaledRandPowerPrecond` via `precondFromFactor`. -/
theorem scaledRandPowerPrecond_eq_precondFromFactor [DecidableEq n] (Q B : Matrix n n ℝ)
    (Ω : Matrix n k ℝ) (q : ℕ) :
    scaledRandPowerPrecond Q B Ω q =
      precondFromFactor Q
        (rangeProjApprox (powerRangeSketch (scaledMat Q B) Ω q) (scaledMat Q B)) := by
  rw [scaledRandPowerPrecond_def, precondFromFactor_def, conjTranspose_eq_transpose_of_trivial]

/-- For invertible `Q` and `B.PosSemidef`, `scaledRandPowerPrecond Q B Ω q` is positive definite.
-/
theorem posDef_scaledRandPowerPrecond [DecidableEq n] {Q B : Matrix n n ℝ} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (Ω : Matrix n k ℝ) (q : ℕ) : (scaledRandPowerPrecond Q B Ω q).PosDef := by
  rw [scaledRandPowerPrecond_eq_precondFromFactor]
  exact precondFromFactor_posDef hQ (posSemidef_rangeProjApprox (posSemidef_scaledMat Q hB) _)

/-- If `Y = Θ * R` with `Θᵀ * Θ = 1` and `IsUnit R`, then `Y.pinvProjLeft = Θ * Θᵀ`. -/
theorem pinvProjLeft_eq_mul_transpose_of_qr [DecidableEq k] {Y Θ : Matrix n k ℝ}
    {R : Matrix k k ℝ} (hΘ : Θᵀ * Θ = 1) (hR : IsUnit R) (hY : Y = Θ * R) :
    Y.pinvProjLeft = Θ * Θᵀ := by
  have hP : Y.pinvProjLeft = Θ.pinvProjLeft := by
    rw [hY]; exact pinvProjLeft_eq_of_isUnit_right Θ hR
  have hpinv : Θ.pinv = Θᵀ := (IsMoorePenroseInverse.eq_pinv ⟨by
    rw [Matrix.mul_assoc, hΘ, Matrix.mul_one], by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Θᵀ Θ, hΘ, Matrix.one_mul], by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose], by
    rw [hΘ]; exact isHermitian_one⟩).symm
  rw [hP, pinvProjLeft_def, hpinv]

/-- QR equivalence (`rsvd.tex:7-25`): when `G * Ω = Θ * R` with `Θᵀ * Θ = 1` and `IsUnit R`,
`orthProjApprox Θ G = rangeProjApprox (G * Ω) G`. -/
theorem orthProjApprox_eq_rangeProjApprox_of_qr [DecidableEq k] {G : Matrix n n ℝ}
    {Ω Θ : Matrix n k ℝ} {R : Matrix k k ℝ} (hΘ : Θᵀ * Θ = 1) (hR : IsUnit R)
    (hQR : G * Ω = Θ * R) : orthProjApprox Θ G = rangeProjApprox (G * Ω) G := by
  rw [orthProjApprox_def, rangeProjApprox_def, conjTranspose_eq_transpose_of_trivial,
    pinvProjLeft_eq_mul_transpose_of_qr hΘ hR hQR]

/-- **Courant–Fischer eigenvalue upper bound**: for `G.PosSemidef` and `H = rangeProjApprox Y G`,
every sorted eigenvalue of `H` is bounded above by the corresponding sorted eigenvalue of `G`,
i.e., `η_i ≤ λ_i`. -/
theorem eigenvalues₀_rangeProjApprox_le [DecidableEq n] {G : Matrix n n ℝ} (hG : G.PosSemidef)
    (Y : Matrix n k ℝ) (i : Fin (Fintype.card n)) :
    (posSemidef_rangeProjApprox hG Y).isHermitian.eigenvalues₀ i ≤
      hG.isHermitian.eigenvalues₀ i := by
  let P := Y.pinvProjLeft
  let H := rangeProjApprox Y G
  let hH := posSemidef_rangeProjApprox hG Y
  let T_H := H.toEuclideanLin
  let T_G := G.toEuclideanLin
  let T_P := P.toEuclideanLin
  have hTH : T_H.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian
  have hTG : T_G.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian
  have hTP : T_P.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr (isSymm_pinvProjLeft Y))
  obtain ⟨V, hV_dim, hV_low⟩ :=
    hTH.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace i
  rw [IsHermitian.eigenvalues₀]
  by_cases hker : V ⊓ LinearMap.ker T_P = ⊥
  · have hinj : Function.Injective (T_P ∘ₗ V.subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, Submodule.eq_bot_iff]
      intro v hv
      rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker] at hv
      have hmem : (v : EuclideanSpace ℝ n) ∈ V ⊓ LinearMap.ker T_P := ⟨v.2, hv⟩
      rw [hker, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    have hmap_dim : Module.finrank ℝ (V.map T_P) = (i : ℕ) + 1 := by
      rw [show V.map T_P = LinearMap.range (T_P ∘ₗ V.subtype) from by
          ext y; simp [Submodule.mem_map],
        LinearMap.finrank_range_of_inj hinj, hV_dim]
    obtain ⟨y, hyV, hy1, hy_le⟩ :=
      hTG.exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace i (V.map T_P) hmap_dim
    obtain ⟨x, hxV, rfl⟩ := Submodule.mem_map.mp hyV
    have hPx_sq : ‖T_P x‖ ^ 2 = ⟪x, T_P x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, hTP x (T_P x), show T_P (T_P x) = T_P x from by
        rw [← LinearMap.comp_apply, ← toLpLin_mul_same, pinvProjLeft_mul_self]]
    have hnorm_ge : 1 ≤ ‖x‖ := by
      have hcs : ‖T_P x‖ ^ 2 ≤ ‖x‖ * ‖T_P x‖ := by
        rw [hPx_sq]; exact real_inner_le_norm x (T_P x)
      rw [hy1, one_pow, mul_one] at hcs
      exact hcs
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hnorm_ge
    let x' := ‖x‖⁻¹ • x
    have hx'1 : ‖x'‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
    have hH_ray : RCLike.re ⟪T_H x', x'⟫_ℝ = ‖x‖⁻¹ ^ 2 * RCLike.re ⟪T_G (T_P x), T_P x⟫_ℝ := by
      have hTH_eq : T_H = T_P ∘ₗ T_G ∘ₗ T_P := by
        simp [T_H, H, rangeProjApprox_def, T_P, P, T_G, toEuclideanLin, toLpLin_mul_same,
          Matrix.mul_assoc]
      simp only [RCLike.re_to_real, hTH_eq, LinearMap.comp_apply, map_smul, x']
      rw [real_inner_smul_left, real_inner_smul_right, hTP (T_G (T_P x)) x]
      ring
    have hG_nn : 0 ≤ RCLike.re ⟪T_G (T_P x), T_P x⟫_ℝ := by
      rw [RCLike.re_to_real]
      exact (Matrix.isPositive_toEuclideanLin_iff.mpr hG).re_inner_nonneg_left (T_P x)
    have hinv_le : ‖x‖⁻¹ ^ 2 ≤ 1 := by
      rw [inv_pow]
      exact inv_le_one_of_one_le₀ (by nlinarith)
    calc hTH.eigenvalues finrank_euclideanSpace i
        ≤ RCLike.re ⟪T_H x', x'⟫_ℝ := hV_low x' (V.smul_mem _ hxV) hx'1
      _ = ‖x‖⁻¹ ^ 2 * RCLike.re ⟪T_G (T_P x), T_P x⟫_ℝ := hH_ray
      _ ≤ 1 * RCLike.re ⟪T_G (T_P x), T_P x⟫_ℝ := mul_le_mul_of_nonneg_right hinv_le hG_nn
      _ = RCLike.re ⟪T_G (T_P x), T_P x⟫_ℝ := one_mul _
      _ ≤ hTG.eigenvalues finrank_euclideanSpace i := hy_le
  · obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    obtain ⟨hzV, hzP⟩ := Submodule.mem_inf.mp hz
    rw [LinearMap.mem_ker] at hzP
    have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    let x' := ‖z‖⁻¹ • z
    have hx'1 : ‖x'‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn]
    have hPx' : T_P x' = 0 := by simp [x', map_smul, hzP]
    have hHx' : T_H x' = 0 := by
      have hTH_eq : T_H = T_P ∘ₗ T_G ∘ₗ T_P := by
        simp [T_H, H, rangeProjApprox_def, T_P, P, T_G, toEuclideanLin, toLpLin_mul_same,
          Matrix.mul_assoc]
      rw [hTH_eq, LinearMap.comp_apply, LinearMap.comp_apply, hPx', map_zero, map_zero]
    calc hTH.eigenvalues finrank_euclideanSpace i
        ≤ RCLike.re ⟪T_H x', x'⟫_ℝ := hV_low x' (V.smul_mem _ hzV) hx'1
      _ = 0 := by simp [hHx']
      _ ≤ hG.isHermitian.eigenvalues₀ i := hG.eigenvalues₀_nonneg i

/-- **Lower bound on top nonzero eigenvalues of `rangeProjApprox (G * Ω) G`**: for any index `i`
with `(i : ℕ) < (rangeProjApprox (G * Ω) G).rank`, `λ_{G.rank - 1}(G) ≤ η_i(G⟨Ω⟩)`. -/
theorem rangeProjApprox_eigenvalues₀_ge_min_nonzero [DecidableEq n] {G : Matrix n n ℝ}
    (hG : G.PosSemidef) (Ω : Matrix n k ℝ) {i : Fin (Fintype.card n)}
    (hi : (i : ℕ) < (rangeProjApprox (G * Ω) G).rank) :
    hG.isHermitian.eigenvalues₀ ⟨G.rank - 1, Nat.sub_lt (lt_of_lt_of_le
        (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
        (rank_rangeProjApprox_le_left (G * Ω) G)) one_pos |>.trans_le
      (by rw [hG.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
          exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _))⟩ ≤
      (posSemidef_rangeProjApprox hG (G * Ω)).isHermitian.eigenvalues₀ i := by
  let H := rangeProjApprox (G * Ω) G
  let hH := posSemidef_rangeProjApprox hG (G * Ω)
  let P := (G * Ω).pinvProjLeft
  have hG_pos : 0 < G.rank := lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
    (rank_rangeProjApprox_le_left (G * Ω) G)
  have hG_le : G.rank ≤ Fintype.card n := by
    rw [hG.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
    exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  let last : Fin (Fintype.card n) := ⟨G.rank - 1, by omega⟩
  have hη_pos : 0 < hH.isHermitian.eigenvalues₀ i := pos_eigenvalues₀_of_lt_rank' hH hi
  let v := (isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian).eigenvectorBasis
    finrank_euclideanSpace i
  have hv_norm : ‖v‖ = 1 := ((isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian).eigenvectorBasis
    finrank_euclideanSpace).orthonormal.1 i
  have hv_eig : H.toEuclideanLin v = hH.isHermitian.eigenvalues₀ i • v :=
    isHermitian_toEuclideanLin_eigenvalues₀ hH.isHermitian i
  have hPv : P.toEuclideanLin v = v := by
    have hPP : P * H = H := by
      rw [show H = P * G * P from rangeProjApprox_def (G * Ω) G, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, pinvProjLeft_mul_self]
    have hv1 : P.toEuclideanLin (H.toEuclideanLin v) = H.toEuclideanLin v := by
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same, hPP]
    rw [hv_eig, map_smul] at hv1
    exact smul_right_injective _ hη_pos.ne' hv1
  have hv_range : ∃ w : EuclideanSpace ℝ n, G.toEuclideanLin w = v := by
    let Z := Ω * (G * Ω).pinv
    have hPZ : P = G * Z := by rw [show P = (G * Ω) * (G * Ω).pinv from pinvProjLeft_def _,
      Matrix.mul_assoc]
    refine ⟨Z.toEuclideanLin v, ?_⟩
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, ← hPZ, hPv]
  obtain ⟨w, hw⟩ := hv_range
  let b := (isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian).eigenvectorBasis
    finrank_euclideanSpace
  have hη_eq : hH.isHermitian.eigenvalues₀ i = ⟪v, G.toEuclideanLin v⟫_ℝ := by
    have h1 : ⟪v, H.toEuclideanLin v⟫_ℝ = hH.isHermitian.eigenvalues₀ i := by
      rw [hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    have h2 : H.toEuclideanLin v = P.toEuclideanLin (G.toEuclideanLin (P.toEuclideanLin v)) := by
      simp [H, rangeProjApprox_def, P, toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]
    have hTP : P.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_iff_isSymm.mpr (isSymm_pinvProjLeft (G * Ω)))
    rw [← h1, h2, hPv, ← hTP v (G.toEuclideanLin v), hPv]
  have hG_exp : ⟪v, G.toEuclideanLin v⟫_ℝ =
      ∑ j : Fin (Fintype.card n), hG.isHermitian.eigenvalues₀ j * (b.repr v j) ^ 2 := by
    have hG_sym := isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian
    rw [real_inner_comm, IsHermitian.eigenvalues₀]
    simpa only [RCLike.re_to_real, Real.norm_eq_abs, sq_abs] using
      hG_sym.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace v
  have hzero_tail : ∀ j : Fin (Fintype.card n), G.rank ≤ (j : ℕ) → b.repr v j = 0 := fun j hj ↦ by
    have hlam0 : hG.isHermitian.eigenvalues₀ j = 0 :=
      hG.eigenvalues₀_eq_zero_of_rank_le le_rfl j hj
    have hGbj : G.toEuclideanLin (b j) = 0 := by
      rw [isHermitian_toEuclideanLin_eigenvalues₀ hG.isHermitian j, hlam0, zero_smul]
    have hG_sym := isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian
    rw [b.repr_apply_apply, ← hw, ← hG_sym (b j) w, hGbj, inner_zero_left]
  have hsum_sq : ∑ j : Fin (Fintype.card n), (b.repr v j) ^ 2 = 1 := by
    have hp := b.sum_sq_norm_inner_right v
    simp only [Real.norm_eq_abs, sq_abs, b.repr_apply_apply, hv_norm, one_pow] at hp ⊢
    exact hp
  rw [hη_eq, hG_exp]
  calc hG.isHermitian.eigenvalues₀ last
      = hG.isHermitian.eigenvalues₀ last * ∑ j : Fin (Fintype.card n), (b.repr v j) ^ 2 := by
          rw [hsum_sq, mul_one]
    _ = ∑ j : Fin (Fintype.card n), hG.isHermitian.eigenvalues₀ last * (b.repr v j) ^ 2 := by
          rw [Finset.mul_sum]
    _ ≤ ∑ j : Fin (Fintype.card n), hG.isHermitian.eigenvalues₀ j * (b.repr v j) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : (j : ℕ) < G.rank
          · refine mul_le_mul_of_nonneg_right
              (hG.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))) (sq_nonneg _)
          · rw [hzero_tail j (not_lt.mp hj), sq, mul_zero, mul_zero, mul_zero]

end RangeProjectorSpectral

/-! ### 2. Orthogonal Frobenius Decomposition and Ruhe Trace Bound -/

section FrobeniusAndRuhe

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

open scoped Matrix.Norms.Frobenius in
/-- Left orthogonal projector splitting: `‖M‖ ^ 2 = ‖P * M‖ ^ 2 + ‖Q * M‖ ^ 2` for
`P = Y.pinvProjLeft` and `Q = 1 - Y.pinvProjLeft`. -/
theorem frobenius_norm_sq_eq_proj_add_compl (Y : Matrix n k ℝ) (M : Matrix n n ℝ) :
    ‖M‖ ^ 2 = ‖Y.pinvProjLeft * M‖ ^ 2 + ‖(1 - Y.pinvProjLeft) * M‖ ^ 2 := by
  let P := Y.pinvProjLeft
  let Q := 1 - Y.pinvProjLeft
  rw [frob_sq_eq_trace_transpose_mul_self, frob_sq_eq_trace_transpose_mul_self,
    frob_sq_eq_trace_transpose_mul_self]
  have hM : M = P * M + Q * M := by
    rw [← Matrix.add_mul, show P + Q = 1 from by dsimp [P, Q]; abel, Matrix.one_mul]
  have hPQ : (P * M)ᵀ * (Q * M) = 0 := by
    rw [transpose_mul, transpose_pinvProjLeft, Matrix.mul_assoc Mᵀ,
      ← Matrix.mul_assoc P Q M, pinvProjLeft_mul_one_sub, Matrix.zero_mul, Matrix.mul_zero]
  have hQP : (Q * M)ᵀ * (P * M) = 0 := by
    rw [transpose_mul, transpose_one_sub_pinvProjLeft, Matrix.mul_assoc Mᵀ,
      ← Matrix.mul_assoc Q P M, one_sub_pinvProjLeft_mul_pinvProjLeft, Matrix.zero_mul,
      Matrix.mul_zero]
  conv_lhs => rw [hM]
  rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hPQ, hQP, add_zero, zero_add,
    trace_add]

open scoped Matrix.Norms.Frobenius in
/-- Right orthogonal projector splitting: `‖M‖ ^ 2 = ‖M * P‖ ^ 2 + ‖M * Q‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_mul_proj_add_compl (Y : Matrix n k ℝ) (M : Matrix n n ℝ) :
    ‖M‖ ^ 2 = ‖M * Y.pinvProjLeft‖ ^ 2 + ‖M * (1 - Y.pinvProjLeft)‖ ^ 2 := by
  have htr : ∀ A : Matrix n n ℝ, ‖A‖ ^ 2 = ‖Aᵀ‖ ^ 2 := fun A ↦ by
    rw [frob_sq_eq_trace_transpose_mul_self, frob_sq_eq_trace_transpose_mul_self,
      transpose_transpose, trace_mul_comm]
  rw [htr M, htr (M * Y.pinvProjLeft), htr (M * (1 - Y.pinvProjLeft)),
    transpose_mul, transpose_mul, transpose_pinvProjLeft, transpose_one_sub_pinvProjLeft]
  exact frobenius_norm_sq_eq_proj_add_compl Y Mᵀ

open scoped Matrix.Norms.Frobenius in
/-- Orthogonal splitting of the residual `Q * G`:
`‖Q * G‖ ^ 2 = ‖P * G * Q‖ ^ 2 + ‖Q * G * Q‖ ^ 2` when `G.IsHermitian`. -/
theorem frobenius_norm_sq_compl_mul_eq (Y : Matrix n k ℝ) {G : Matrix n n ℝ}
    (hG : G.IsHermitian) :
    ‖(1 - Y.pinvProjLeft) * G‖ ^ 2 =
      ‖Y.pinvProjLeft * G * (1 - Y.pinvProjLeft)‖ ^ 2 +
        ‖(1 - Y.pinvProjLeft) * G * (1 - Y.pinvProjLeft)‖ ^ 2 := by
  have h1 := frobenius_norm_sq_eq_mul_proj_add_compl Y ((1 - Y.pinvProjLeft) * G)
  have hsym : ((1 - Y.pinvProjLeft) * G * Y.pinvProjLeft)ᵀ =
      Y.pinvProjLeft * G * (1 - Y.pinvProjLeft) := by
    rw [transpose_mul, transpose_mul, transpose_pinvProjLeft, transpose_one_sub_pinvProjLeft,
      show Gᵀ = G from by simpa only [conjTranspose_eq_transpose_of_trivial] using hG.eq,
      Matrix.mul_assoc]
  have hnorm : ‖(1 - Y.pinvProjLeft) * G * Y.pinvProjLeft‖ ^ 2 =
      ‖Y.pinvProjLeft * G * (1 - Y.pinvProjLeft)‖ ^ 2 := by
    rw [frob_sq_eq_trace_transpose_mul_self, frob_sq_eq_trace_transpose_mul_self, ← hsym,
      transpose_transpose, trace_mul_comm]
  rwa [hnorm] at h1

open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius identity linking `G`, `H = P * G * P`, and `P * G`:
`‖G‖ ^ 2 + ‖rangeProjApprox Y G‖ ^ 2 - 2 * ‖Y.pinvProjLeft * G‖ ^ 2 =
‖(1 - Y.pinvProjLeft) * G * (1 - Y.pinvProjLeft)‖ ^ 2`. -/
theorem frobenius_norm_sq_rangeProjApprox_sub_eq (Y : Matrix n k ℝ) {G : Matrix n n ℝ}
    (hG : G.IsHermitian) :
    ‖G‖ ^ 2 + ‖rangeProjApprox Y G‖ ^ 2 - 2 * ‖Y.pinvProjLeft * G‖ ^ 2 =
      ‖(1 - Y.pinvProjLeft) * G * (1 - Y.pinvProjLeft)‖ ^ 2 := by
  have h1 := frobenius_norm_sq_eq_proj_add_compl Y G
  have h2 := frobenius_norm_sq_eq_mul_proj_add_compl Y (Y.pinvProjLeft * G)
  have h3 := frobenius_norm_sq_compl_mul_eq Y hG
  rw [← rangeProjApprox_def] at h2
  linarith

open scoped Matrix.Norms.Frobenius in
/-- Deterministic Frobenius contraction: `‖rangeProjApprox Y G‖ ≤ ‖G‖`. -/
theorem frobenius_norm_rangeProjApprox_le (Y : Matrix n k ℝ) (G : Matrix n n ℝ) :
    ‖rangeProjApprox Y G‖ ≤ ‖G‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 := frobenius_norm_sq_eq_proj_add_compl Y G
  have h2 := frobenius_norm_sq_eq_mul_proj_add_compl Y (Y.pinvProjLeft * G)
  rw [← rangeProjApprox_def] at h2
  nlinarith [sq_nonneg ‖(1 - Y.pinvProjLeft) * G‖,
    sq_nonneg ‖Y.pinvProjLeft * G * (1 - Y.pinvProjLeft)‖]

open scoped Matrix.Norms.Frobenius in
/-- **Ruhe trace inequality for the range-projected Gram operator**:
`‖Y.pinvProjLeft * G‖ ^ 2 ≤ ∑ i, λ_i(G) * η_i(P * G * P)`. -/
theorem frobenius_norm_sq_proj_mul_le_sum_eigenvalues₀_mul {G : Matrix n n ℝ}
    (hG : G.PosSemidef) (Y : Matrix n k ℝ) :
    ‖Y.pinvProjLeft * G‖ ^ 2 ≤
      ∑ i : Fin (Fintype.card n),
        hG.isHermitian.eigenvalues₀ i *
          (posSemidef_rangeProjApprox hG Y).isHermitian.eigenvalues₀ i := by
  let P := Y.pinvProjLeft
  let H := rangeProjApprox Y G
  let hH := posSemidef_rangeProjApprox hG Y
  let R := CFC.sqrt G
  have hR_symm : Rᵀ = R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq
  have hRR : R * R = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  let A := P * R
  have hAAt : A * Aᵀ = H := by
    calc A * Aᵀ = P * R * (Rᵀ * Pᵀ) := by simp [A, transpose_mul]
      _ = P * (R * R) * P := by
          rw [hR_symm]; dsimp only [P]; rw [transpose_pinvProjLeft]; simp only [Matrix.mul_assoc]
      _ = H := by rw [hRR]; dsimp only [H, P]; rw [rangeProjApprox_def]
  have hAtA : Aᵀ * A = R * P * R := by
    calc Aᵀ * A = (Rᵀ * Pᵀ) * (P * R) := by simp [A, transpose_mul]
      _ = R * (P * P) * R := by
          rw [hR_symm]; dsimp only [P]; rw [transpose_pinvProjLeft]; simp only [Matrix.mul_assoc]
      _ = R * P * R := by dsimp only [P]; rw [pinvProjLeft_mul_self]
  let K := R * P * R
  have hK : K.PosSemidef := by
    rw [show K = Aᵀ * A from hAtA.symm]
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  have hchar : K.charpoly = H.charpoly := by
    rw [show K = Aᵀ * A from hAtA.symm, ← hAAt]
    exact Matrix.charpoly_mul_comm Aᵀ A
  have hroots : Multiset.map hK.isHermitian.eigenvalues₀ Finset.univ.val =
      Multiset.map hH.isHermitian.eigenvalues₀ Finset.univ.val := by
    have hK_r := hK.isHermitian.roots_charpoly_eq_eigenvalues₀
    have hH_r := hH.isHermitian.roots_charpoly_eq_eigenvalues₀
    have hroot_eq := congrArg Polynomial.roots hchar
    rw [hK_r, hH_r] at hroot_eq
    simpa only [RCLike.ofReal_real_eq_id, Function.comp_def, id_eq] using hroot_eq
  have heig_eq : hK.isHermitian.eigenvalues₀ = hH.isHermitian.eigenvalues₀ :=
    eq_of_antitone_map_eq hK.isHermitian.eigenvalues₀_antitone hH.isHermitian.eigenvalues₀_antitone
      hroots
  have htr_eq : (K * G).trace = ‖P * G‖ ^ 2 := by
    calc (K * G).trace
        = (R * (P * R * (R * R))).trace := by simp only [K, ← hRR, Matrix.mul_assoc]
      _ = (P * R * (R * R) * R).trace := trace_mul_comm _ _
      _ = (P * (R * R) * (R * R)).trace := by simp only [Matrix.mul_assoc]
      _ = (P * G * G).trace := by rw [hRR]
      _ = (G * (P * G)).trace := trace_mul_comm (P * G) G
      _ = ((P * G)ᵀ * (P * G)).trace := by
          rw [transpose_mul]
          dsimp only [P]
          rw [transpose_pinvProjLeft, show Gᵀ = G from by
              simpa only [conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq,
            Matrix.mul_assoc, ← Matrix.mul_assoc Y.pinvProjLeft Y.pinvProjLeft G,
            pinvProjLeft_mul_self]
      _ = ‖P * G‖ ^ 2 := (frob_sq_eq_trace_transpose_mul_self (P * G)).symm
  have hruhe := PaperLib.Matrix.IsHermitian.re_trace_mul_le_sum_eigenvalues₀_mul
    hK.isHermitian hG.isHermitian
  rw [RCLike.re_to_real, htr_eq, heig_eq] at hruhe
  refine hruhe.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

open scoped Matrix.Norms.Frobenius in
/-- **Spectral-gap Frobenius bound**:
`∑ i, (λ_i(G) - η_i(P * G * P)) ^ 2 ≤ ‖Q * G * Q‖ ^ 2`. -/
theorem sum_sq_eigenvalues₀_sub_rangeProjApprox_le {G : Matrix n n ℝ} (hG : G.PosSemidef)
    (Y : Matrix n k ℝ) :
    ∑ i : Fin (Fintype.card n),
        (hG.isHermitian.eigenvalues₀ i -
          (posSemidef_rangeProjApprox hG Y).isHermitian.eigenvalues₀ i) ^ 2 ≤
      ‖(1 - Y.pinvProjLeft) * G * (1 - Y.pinvProjLeft)‖ ^ 2 := by
  let H := rangeProjApprox Y G
  let hH := posSemidef_rangeProjApprox hG Y
  have hG_sq : ‖G‖ ^ 2 = ∑ i : Fin (Fintype.card n), hG.isHermitian.eigenvalues₀ i ^ 2 := by
    rw [frob_sq_eq_trace_transpose_mul_self,
      show Gᵀ = G from by
        simpa only [conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq,
      trace_sq_eq_sum_sq_eigenvalues₀ hG.isHermitian]
  have hH_sq : ‖H‖ ^ 2 = ∑ i : Fin (Fintype.card n), hH.isHermitian.eigenvalues₀ i ^ 2 := by
    rw [frob_sq_eq_trace_transpose_mul_self,
      show Hᵀ = H from by
        simpa only [conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq,
      trace_sq_eq_sum_sq_eigenvalues₀ hH.isHermitian]
  have hexp : ∑ i : Fin (Fintype.card n),
      (hG.isHermitian.eigenvalues₀ i - hH.isHermitian.eigenvalues₀ i) ^ 2 =
      ‖G‖ ^ 2 + ‖H‖ ^ 2 - 2 * ∑ i : Fin (Fintype.card n),
        hG.isHermitian.eigenvalues₀ i * hH.isHermitian.eigenvalues₀ i := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hG_sq, hH_sq]
    ring
  rw [hexp, ← frobenius_norm_sq_rangeProjApprox_sub_eq Y hG.isHermitian]
  have hruhe := frobenius_norm_sq_proj_mul_le_sum_eigenvalues₀_mul hG Y
  linarith

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of `(1 + G)⁻¹` expressed as `∑ i, (1 + λ_i(G))⁻¹ ^ 2`. -/
theorem frobenius_norm_sq_one_add_inv {G : Matrix n n ℝ} (hG : G.PosSemidef) :
    ‖(1 + G)⁻¹‖ ^ 2 =
      ∑ i : Fin (Fintype.card n), ((1 + hG.isHermitian.eigenvalues₀ i)⁻¹) ^ 2 := by
  have hG1 := posDef_one_add_of_posSemidef hG
  let b := (isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian).eigenvectorBasis
    finrank_euclideanSpace
  rw [frob_sq_eq_trace_transpose_mul_self,
    show (1 + G)⁻¹ᵀ = (1 + G)⁻¹ from by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hG1.inv.isHermitian.eq]
  refine trace_of_eigenbasis b fun j ↦ ?_
  rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, ← toEuclideanLin,
    toEuclideanLin_one_add_inv_eigenbasis hG j, map_smul,
    toEuclideanLin_one_add_inv_eigenbasis hG j, smul_smul, ← sq]

end FrobeniusAndRuhe

/-! ### 3a. Deterministic Bregman Suboptimality Bound -/

section DeterministicSuboptimality

private lemma eigenvalues₀_one_add_real {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (i : Fin (Fintype.card n)) :
    (posDef_one_add_of_posSemidef hX).isHermitian.eigenvalues₀ i =
      1 + hX.isHermitian.eigenvalues₀ i := by
  let hX_sym := isSymmetric_toEuclideanLin_iff.mpr hX.isHermitian
  let b := hX_sym.eigenvectorBasis finrank_euclideanSpace
  have hanti : Antitone (fun j ↦ 1 + hX.isHermitian.eigenvalues₀ j) := fun _ _ hab ↦ by
    dsimp only; linarith [hX.isHermitian.eigenvalues₀_antitone hab]
  have hb : ∀ j, (1 + X).toEuclideanLin (b j) = (1 + hX.isHermitian.eigenvalues₀ j) • b j :=
    fun j ↦ by
      rw [map_add, LinearMap.add_apply, show (1 : Matrix n n ℝ).toEuclideanLin (b j) = b j by
          simp [toEuclideanLin, toLpLin_one],
        isHermitian_toEuclideanLin_eigenvalues₀ hX.isHermitian j, add_smul, one_smul]
  exact congrFun ((isSymmetric_toEuclideanLin_iff.mpr
    (posDef_one_add_of_posSemidef hX).isHermitian).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace b hanti hb) i

private lemma log_det_one_add_real {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    Real.log (1 + X).det =
      ∑ i : Fin (Fintype.card n), Real.log (1 + hX.isHermitian.eigenvalues₀ i) := by
  have hdet : (1 + X).det = ∏ i : Fin (Fintype.card n), (1 + hX.isHermitian.eigenvalues₀ i) := by
    rw [(posDef_one_add_of_posSemidef hX).isHermitian.det_eq_prod_eigenvalues,
      ← Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [RCLike.ofReal_real_eq_id, id_eq, IsHermitian.eigenvalues_apply_equivOfCardEq,
      eigenvalues₀_one_add_real hX]
  rw [hdet, Real.log_prod fun i _ ↦ by linarith [hX.eigenvalues₀_nonneg i]]

private lemma logDetDiv_scaledRandPrecond_sub_expand {n k : Type*} [Fintype n]
    [DecidableEq n] [Fintype k] {Q B : Matrix n n ℝ} (hQ : IsUnit Q) (hB : B.PosSemidef)
    (Ω : Matrix n k ℝ) (r : ℕ) :
    let G := scaledMat Q B
    let H := rangeProjApprox (G * Ω) G
    let hG := posSemidef_scaledMat Q hB
    let hH := posSemidef_rangeProjApprox hG (G * Ω)
    let lam := hG.isHermitian.eigenvalues₀
    let eta := hH.isHermitian.eigenvalues₀
    logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
        logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) =
      ((H - G) * (1 + G)⁻¹).trace +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < r),
          (Real.log (1 + lam i) - Real.log (1 + eta i))) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ)),
          (lam i / (1 + lam i) - Real.log (1 + eta i))) := by
  intro G H hG hH lam eta
  have hG1 : (1 + G).PosDef := posDef_one_add_of_posSemidef hG
  have hH1 : (1 + H).PosDef := posDef_one_add_of_posSemidef hH
  have hS1 : logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) =
      logDetDiv (1 + H) (1 + G) := by
    rw [scaledRandPrecond_eq_precondFromFactor, ← conjTranspose_eq_transpose_of_trivial,
      logDetDiv_precondFromFactor_eq hQ hB]
  have h1G_det : IsUnit (1 + G).det := (isUnit_iff_isUnit_det _).mp hG1.isUnit
  have htr : ((1 + H) * (1 + G)⁻¹).trace - (Fintype.card n : ℝ) =
      ((H - G) * (1 + G)⁻¹).trace := by
    have hcard : (Fintype.card n : ℝ) = ((1 + G) * (1 + G)⁻¹).trace := by
      rw [mul_nonsing_inv (1 + G) h1G_det, trace_one]
    rw [hcard, ← trace_sub, ← Matrix.sub_mul]
    congr 2; abel
  have hD1 : logDetDiv (1 + H) (1 + G) =
      ((H - G) * (1 + G)⁻¹).trace +
        ∑ i : Fin (Fintype.card n), (Real.log (1 + lam i) - Real.log (1 + eta i)) := by
    rw [PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hH1 hG1, RCLike.re_to_real,
      RCLike.re_to_real, RCLike.re_to_real, log_det_one_add_real hH, log_det_one_add_real hG,
      sub_right_comm, htr, sub_eq_add_neg, neg_sub, ← Finset.sum_sub_distrib]
  have hD2 : logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ)),
        (Real.log (1 + lam i) - lam i / (1 + lam i)) := by
    rw [← conjTranspose_eq_transpose_of_trivial, logDetDiv_scaledPrecond_eq hQ hB r]
    have hrankG : G.rank = B.rank := rank_scaledMat_eq' hQ
    have hfilt : ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ) ∧ (i : ℕ) < B.rank),
        (1 / (1 + lam i) - Real.log (1 / (1 + lam i)) - 1) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ)),
          (1 / (1 + lam i) - Real.log (1 / (1 + lam i)) - 1) := by
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩)
        fun i hi hni ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hi hni
      have hlam0 : lam i = 0 := hG.eigenvalues₀_eq_zero_of_rank_le hrankG.le i (hni hi)
      simp [hlam0]
    rw [hfilt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpos : 0 < 1 + lam i := by linarith [hG.eigenvalues₀_nonneg i]
    rw [one_div, Real.log_inv]
    field_simp [hpos.ne']
    ring
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (Fintype.card n)))
    (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < r)
    (fun i ↦ Real.log (1 + lam i) - Real.log (1 + eta i))).symm
  have hnot_lt : Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ ¬ ((i : ℕ) < r)) =
      Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ)) := by
    ext i; simp [not_lt]
  rw [hnot_lt] at hsplit
  rw [hS1, hD1, hD2, hsplit]
  have hdiff : ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ)),
        (Real.log (1 + lam i) - Real.log (1 + eta i)) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ)),
        (Real.log (1 + lam i) - lam i / (1 + lam i)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ)),
        (lam i / (1 + lam i) - Real.log (1 + eta i)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma rangeProjApprox_sub_eq {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (G : Matrix n n ℝ) (Ω : Matrix n k ℝ) :
    rangeProjApprox (G * Ω) G - G =
      -((1 - (G * Ω).pinvProjLeft) * G * (1 - (G * Ω).pinvProjLeft)) -
        ((G * Ω).pinvProjLeft * G * (1 - (G * Ω).pinvProjLeft) +
          (1 - (G * Ω).pinvProjLeft) * G * (G * Ω).pinvProjLeft) := by
  let P := (G * Ω).pinvProjLeft
  let Qp := 1 - (G * Ω).pinvProjLeft
  have hG_exp : G = (P + Qp) * G * (P + Qp) := by
    rw [show P + Qp = 1 from by dsimp [P, Qp]; abel, Matrix.one_mul, Matrix.mul_one]
  rw [rangeProjApprox_def]
  conv_lhs => enter [2]; rw [hG_exp]
  simp only [Matrix.add_mul, Matrix.mul_add]
  abel

private lemma trace_compl_mul_one_add_inv_nonneg {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] {G : Matrix n n ℝ} (hG : G.PosSemidef) (Ω : Matrix n k ℝ) :
    0 ≤ (((1 - (G * Ω).pinvProjLeft) * G * (1 - (G * Ω).pinvProjLeft)) * (1 + G)⁻¹).trace := by
  let Qp := 1 - (G * Ω).pinvProjLeft
  have hQp_t : Qpᵀ = Qp := transpose_one_sub_pinvProjLeft (G * Ω)
  have hQGQ_psd : (Qp * G * Qp).PosSemidef := by
    nth_rewrite 1 [← hQp_t]; rw [← conjTranspose_eq_transpose_of_trivial]
    exact hG.conjTranspose_mul_mul_same Qp
  have hG1inv_psd : (1 + G)⁻¹.PosSemidef := (posDef_one_add_of_posSemidef hG).inv.posSemidef
  have hruhe := PaperLib.Matrix.IsHermitian.sum_eigenvalues₀_mul_eigenvaluesInc_le_re_trace_mul
    hQGQ_psd.isHermitian hG1inv_psd.isHermitian
  rw [RCLike.re_to_real] at hruhe
  refine le_trans (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hQGQ_psd.eigenvalues₀_nonneg i) ?_) hruhe
  rw [IsHermitian.eigenvaluesInc_def]
  exact hG1inv_psd.eigenvalues₀_nonneg i.rev

open scoped Matrix.Norms.Frobenius in
private lemma frob_norm_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [frob_sq_eq_trace_transpose_mul_self, frob_sq_eq_trace_transpose_mul_self,
      transpose_transpose, trace_mul_comm])

open scoped Matrix.Norms.Frobenius in
private lemma abs_trace_mul_le_frob {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    |(A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  have hinner : (A * B).trace = ⟪Aᵀ, B⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  rw [hinner, ← frob_norm_transpose A]
  exact abs_real_inner_le_norm Aᵀ B

private lemma trace_sub_mul_one_add_inv_le_abs {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] {G : Matrix n n ℝ} (hG : G.PosSemidef) (Ω : Matrix n k ℝ) :
    ((rangeProjApprox (G * Ω) G - G) * (1 + G)⁻¹).trace ≤
      |(((G * Ω).pinvProjLeft * G * (1 - (G * Ω).pinvProjLeft) +
        (1 - (G * Ω).pinvProjLeft) * G * (G * Ω).pinvProjLeft) * (1 + G)⁻¹).trace| := by
  have htr_nn := trace_compl_mul_one_add_inv_nonneg hG Ω
  rw [rangeProjApprox_sub_eq, Matrix.sub_mul, Matrix.neg_mul, trace_sub, trace_neg]
  linarith [neg_le_abs (((G * Ω).pinvProjLeft * G * (1 - (G * Ω).pinvProjLeft) +
    (1 - (G * Ω).pinvProjLeft) * G * (G * Ω).pinvProjLeft) * (1 + G)⁻¹).trace]

open scoped Matrix.Norms.Frobenius in
private lemma cross_proj_properties {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    {G : Matrix n n ℝ} (hG_symm : Gᵀ = G) (Ω : Matrix n k ℝ) :
    let P := (G * Ω).pinvProjLeft
    let Qp := 1 - (G * Ω).pinvProjLeft
    let M := P * G * Qp + Qp * G * P
    Mᵀ = M ∧ M.trace = 0 ∧ ‖Qp * G * P‖ = ‖P * G * Qp‖ ∧ ‖M‖ = Real.sqrt 2 * ‖P * G * Qp‖ := by
  intro P Qp M
  have hP_symm : Pᵀ = P := transpose_pinvProjLeft (G * Ω)
  have hQp_symm : Qpᵀ = Qp := transpose_one_sub_pinvProjLeft (G * Ω)
  have hM_symm : Mᵀ = M := by
    simp only [M, transpose_add, transpose_mul, hP_symm, hQp_symm, hG_symm, Matrix.mul_assoc,
      add_comm]
  have hPQ0 : P * Qp = 0 := pinvProjLeft_mul_one_sub (G * Ω)
  have hQP0 : Qp * P = 0 := one_sub_pinvProjLeft_mul_pinvProjLeft (G * Ω)
  have htr1 : (P * G * Qp).trace = 0 := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hQP0, Matrix.zero_mul, trace_zero]
  have htr2 : (Qp * G * P).trace = 0 := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hPQ0, Matrix.zero_mul, trace_zero]
  have hM_tr : M.trace = 0 := by
    rw [show M = P * G * Qp + Qp * G * P from rfl, trace_add, htr1, htr2, add_zero]
  have hPGQ_t : (P * G * Qp)ᵀ = Qp * G * P := by
    rw [transpose_mul, transpose_mul, hP_symm, hQp_symm, hG_symm, Matrix.mul_assoc]
  have hQGP_t : (Qp * G * P)ᵀ = P * G * Qp := by
    rw [transpose_mul, transpose_mul, hP_symm, hQp_symm, hG_symm, Matrix.mul_assoc]
  have hsym_norm : ‖Qp * G * P‖ = ‖P * G * Qp‖ := by rw [← hQGP_t, frob_norm_transpose]
  have hAB : (P * G * Qp)ᵀ * (Qp * G * P) = 0 := by
    calc (P * G * Qp)ᵀ * (Qp * G * P)
        = Qp * G * (P * Qp) * G * P := by rw [hPGQ_t]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPQ0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hBA : (Qp * G * P)ᵀ * (P * G * Qp) = 0 := by
    calc (Qp * G * P)ᵀ * (P * G * Qp)
        = P * G * (Qp * P) * G * Qp := by rw [hQGP_t]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQP0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hM_norm : ‖M‖ = Real.sqrt 2 * ‖P * G * Qp‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [frob_sq_eq_trace_transpose_mul_self]
    conv_lhs => rw [show M = P * G * Qp + Qp * G * P from rfl]
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hAB, hBA, add_zero,
      zero_add, trace_add, ← frob_sq_eq_trace_transpose_mul_self,
      ← frob_sq_eq_trace_transpose_mul_self, hsym_norm, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  exact ⟨hM_symm, hM_tr, hsym_norm, hM_norm⟩

open scoped Matrix.Norms.Frobenius in
private lemma piece2_sum_le {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    {Q B : Matrix n n ℝ} (hQ : IsUnit Q) (hB : B.PosSemidef) (hB_pos : 0 < B.rank)
    (Ω : Matrix n k ℝ) (r : ℕ)
    (hrH : r ≤ (rangeProjApprox (scaledMat Q B * Ω) (scaledMat Q B)).rank) :
    let G := scaledMat Q B
    let hG := posSemidef_scaledMat Q hB
    let hH := posSemidef_rangeProjApprox hG (G * Ω)
    let lam := hG.isHermitian.eigenvalues₀
    let eta := hH.isHermitian.eigenvalues₀
    let last : Fin (Fintype.card n) := ⟨B.rank - 1, by have := B.rank_le_card_height; omega⟩
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < r),
        (Real.log (1 + lam i) - Real.log (1 + eta i)) ≤
      (r : ℝ) * (1 + lam last)⁻¹ * ‖(1 - (G * Ω).pinvProjLeft) * G‖ := by
  intro G hG hH lam eta last
  let H := rangeProjApprox (G * Ω) G
  let P := (G * Ω).pinvProjLeft
  let Qp := 1 - (G * Ω).pinvProjLeft
  have hrankG : G.rank = B.rank := rank_scaledMat_eq' hQ
  have heta_le : ∀ i, eta i ≤ lam i := eigenvalues₀_rangeProjApprox_le hG (G * Ω)
  have hnorm_sq := frobenius_norm_sq_compl_mul_eq (G * Ω) hG.isHermitian
  have hQGQ_le : ‖Qp * G * Qp‖ ≤ ‖Qp * G‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    nlinarith [sq_nonneg ‖P * G * Qp‖]
  let S_lt := Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < r)
  have hP2_term : ∀ i ∈ S_lt,
      Real.log (1 + lam i) - Real.log (1 + eta i) ≤ (1 + lam last)⁻¹ * (lam i - eta i) := by
    intro i hi
    have hiH : (i : ℕ) < H.rank := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hrH
    have hge := rangeProjApprox_eigenvalues₀_ge_min_nonzero hG Ω hiH
    have hG_pos : 0 < G.rank := hrankG.symm ▸ hB_pos
    have hidx : (⟨G.rank - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hG_pos one_pos)
        G.rank_le_card_height⟩ : Fin (Fintype.card n)) = last :=
      Fin.ext (congrArg (· - 1) hrankG)
    rw [hidx] at hge
    have hlast_pos : 0 < 1 + lam last := by linarith [hG.eigenvalues₀_nonneg last]
    have heta_pos : 0 < 1 + eta i := by linarith
    have hlam_pos : 0 < 1 + lam i := by linarith [hG.eigenvalues₀_nonneg i]
    rw [← Real.log_div hlam_pos.ne' heta_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hlam_pos heta_pos)
    have hsub_eq : (1 + lam i) / (1 + eta i) - 1 = (lam i - eta i) / (1 + eta i) := by
      field_simp [heta_pos.ne']; ring
    rw [hsub_eq] at hlog
    have hdiv_le : (lam i - eta i) / (1 + eta i) ≤ (lam i - eta i) / (1 + lam last) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (heta_le i)) hlast_pos (by linarith)
    exact hlog.trans (hdiv_le.trans_eq (by rw [div_eq_mul_inv, mul_comm]))
  have hS_lt_card : S_lt.card ≤ r := by
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn Fin.val
      (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
  have hP2_sum : ∑ i ∈ S_lt, (lam i - eta i) ≤ (r : ℝ) * ‖Qp * G * Qp‖ := by
    have hnn : 0 ≤ ∑ i ∈ S_lt, (lam i - eta i) :=
      Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (heta_le i)
    refine (sq_le_sq₀ hnn (by positivity)).mp ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_lt (fun _ ↦ (1 : ℝ)) (fun i ↦ lam i - eta i)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsum_sq : ∑ i ∈ S_lt, (lam i - eta i) ^ 2 ≤ ‖Qp * G * Qp‖ ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ sq_nonneg _).trans (sum_sq_eigenvalues₀_sub_rangeProjApprox_le hG (G * Ω))
    have hcard_le : (S_lt.card : ℝ) ≤ (r : ℝ) ^ 2 := by
      have h1 : (S_lt.card : ℝ) ≤ r := by exact_mod_cast hS_lt_card
      rcases eq_or_ne r 0 with rfl | hr0
      · simpa using h1
      · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr0
        nlinarith
    calc (∑ i ∈ S_lt, (lam i - eta i)) ^ 2
        ≤ (S_lt.card : ℝ) * ∑ i ∈ S_lt, (lam i - eta i) ^ 2 := hcs
      _ ≤ (r : ℝ) ^ 2 * ‖Qp * G * Qp‖ ^ 2 :=
          mul_le_mul hcard_le hsum_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = ((r : ℝ) * ‖Qp * G * Qp‖) ^ 2 := by ring
  have hlast_inv_nn : 0 ≤ (1 + lam last)⁻¹ :=
    inv_nonneg.mpr (by linarith [hG.eigenvalues₀_nonneg last])
  calc ∑ i ∈ S_lt, (Real.log (1 + lam i) - Real.log (1 + eta i))
      ≤ ∑ i ∈ S_lt, (1 + lam last)⁻¹ * (lam i - eta i) := Finset.sum_le_sum hP2_term
    _ = (1 + lam last)⁻¹ * ∑ i ∈ S_lt, (lam i - eta i) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 + lam last)⁻¹ * ((r : ℝ) * ‖Qp * G * Qp‖) :=
        mul_le_mul_of_nonneg_left hP2_sum hlast_inv_nn
    _ ≤ (1 + lam last)⁻¹ * ((r : ℝ) * ‖Qp * G‖) := by gcongr
    _ = (r : ℝ) * (1 + lam last)⁻¹ * ‖Qp * G‖ := by ring

private lemma piece3_term_le {lam eta : ℝ} (heta_nn : 0 ≤ eta) (heta_le : eta ≤ lam) :
    lam / (1 + lam) - Real.log (1 + eta) ≤ (1 + lam)⁻¹ * (lam - eta) := by
  have heta1 : 0 < 1 + eta := by linarith
  have hlam1 : 0 < 1 + lam := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr heta1)
  rw [Real.log_inv] at hlog
  have hdiv_le : eta / (1 + lam) ≤ eta / (1 + eta) :=
    div_le_div_of_nonneg_left heta_nn heta1 (by linarith)
  have heq1 : (1 + eta)⁻¹ - 1 = -(eta / (1 + eta)) := by field_simp [heta1.ne']; ring
  have heq2 : lam / (1 + lam) - eta / (1 + lam) = (1 + lam)⁻¹ * (lam - eta) := by
    field_simp [hlam1.ne']
  linarith

private lemma pinvProjLeft_mul_G_and_P {n k : Type*} [Fintype n] [Fintype k]
    {G : Matrix n n ℝ} (hG_symm : Gᵀ = G) (Ω : Matrix n k ℝ) :
    let P_G := G.pinvProjLeft
    let P := (G * Ω).pinvProjLeft
    P_G * G = G ∧ G * P_G = G ∧ P_G * P = P ∧ P * P_G = P := by
  intro P_G P
  have hPG_symm : P_Gᵀ = P_G := transpose_pinvProjLeft G
  have hP_symm : Pᵀ = P := transpose_pinvProjLeft (G * Ω)
  have hPG_G : P_G * G = G := pinvProjLeft_mul G
  have hG_PG : G * P_G = G := by
    rw [← hG_symm, ← hPG_symm, ← transpose_mul, hPG_G, hG_symm]
  have hPG_P : P_G * P = P := by
    have hP_def : P = (G * Ω) * (G * Ω).pinv := pinvProjLeft_def (G * Ω)
    rw [hP_def, Matrix.mul_assoc G Ω, ← Matrix.mul_assoc P_G G, hPG_G]
  have hP_PG : P * P_G = P := by
    rw [← hP_symm, ← hPG_symm, ← transpose_mul, hPG_P, hP_symm]
  exact ⟨hPG_G, hG_PG, hPG_P, hP_PG⟩

open scoped Matrix.Norms.Frobenius in
/-- **Deterministic rank-sum Bregman suboptimality bound (Inequality I)**: replaces `‖(1 + G)⁻¹‖`
by the nonzero-rank spectral sum `√s` where `s = ∑_{j < B.rank} (1 + λ_j(G))⁻¹ ^ 2`. -/
theorem logDetDiv_scaledRandPrecond_sub_le_rankSum {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] {Q B : Matrix n n ℝ} (hQ : IsUnit Q) (hB : B.PosSemidef) (hB_pos : 0 < B.rank)
    (Ω : Matrix n k ℝ) (r : ℕ)
    (hrH : r ≤ (rangeProjApprox (scaledMat Q B * Ω) (scaledMat Q B)).rank) :
    let G := scaledMat Q B
    let hG := posSemidef_scaledMat Q hB
    let lam := hG.isHermitian.eigenvalues₀
    let hBr_lt : B.rank - 1 < Fintype.card n := by have := B.rank_le_card_height; omega
    let s := ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < B.rank),
      (1 + lam j)⁻¹ ^ 2
    let last : Fin (Fintype.card n) := ⟨B.rank - 1, hBr_lt⟩
    logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
        logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) ≤
      2 * (Real.sqrt s + (r : ℝ) * (1 + lam last)⁻¹) *
        ‖(1 - (G * Ω).pinvProjLeft) * G‖ := by
  intro G hG lam hBr_lt s last
  let H := rangeProjApprox (G * Ω) G
  let hH := posSemidef_rangeProjApprox hG (G * Ω)
  let eta := hH.isHermitian.eigenvalues₀
  let P_G := G.pinvProjLeft
  let P := (G * Ω).pinvProjLeft
  let Qp := 1 - (G * Ω).pinvProjLeft
  let G1inv := (1 + G)⁻¹
  let M := P * G * Qp + Qp * G * P
  have hrankG : G.rank = B.rank := rank_scaledMat_eq' hQ
  have heta_le : ∀ i, eta i ≤ lam i := eigenvalues₀_rangeProjApprox_le hG (G * Ω)
  have hG_symm : Gᵀ = G := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hPG_symm : P_Gᵀ = P_G := transpose_pinvProjLeft G
  have hG1inv_symm : G1invᵀ = G1inv := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posDef_one_add_of_posSemidef hG).inv.isHermitian.eq
  obtain ⟨hPG_G, hG_PG, _, hP_PG⟩ := pinvProjLeft_mul_G_and_P hG_symm Ω
  obtain ⟨_, _, _, hM_norm⟩ := cross_proj_properties hG_symm Ω
  have hPG_def : P_G = G * G.pinv := pinvProjLeft_def G
  have hQp_def : Qp = 1 - P := rfl
  have hQp_PG : Qp * P_G = P_G - P := by rw [hQp_def, Matrix.sub_mul, Matrix.one_mul, hP_PG]
  have hM_PG : M * P_G = M := by
    have h1 : (P * G * Qp) * P_G = P * G * Qp := by
      calc (P * G * Qp) * P_G = P * G * (Qp * P_G) := by simp only [Matrix.mul_assoc]
        _ = P * (G * P_G) - P * G * P := by
            rw [hQp_PG, Matrix.mul_sub]; simp only [Matrix.mul_assoc]
        _ = P * G * (1 - P) := by rw [hG_PG, Matrix.mul_sub, Matrix.mul_one]
        _ = P * G * Qp := by rw [← hQp_def]
    have h2 : (Qp * G * P) * P_G = Qp * G * P := by
      rw [Matrix.mul_assoc (Qp * G) P P_G, hP_PG]
    dsimp only [M]; rw [Matrix.add_mul, h1, h2]
  let b := (isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian).eigenvectorBasis
    finrank_euclideanSpace
  have hPG_b : ∀ j : Fin (Fintype.card n),
      P_G.toEuclideanLin (b j) = (if (j : ℕ) < B.rank then (1 : ℝ) else 0) • b j := fun j ↦ by
    by_cases hj : (j : ℕ) < B.rank
    · have hlam_pos : 0 < lam j := pos_eigenvalues₀_of_lt_rank' hG (hrankG.symm ▸ hj)
      have hb_eq : b j = (lam j)⁻¹ • G.toEuclideanLin (b j) := by
        rw [isHermitian_toEuclideanLin_eigenvalues₀ hG.isHermitian j, smul_smul,
          inv_mul_cancel₀ hlam_pos.ne', one_smul]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), one_smul]
      conv_lhs => rw [hb_eq]
      rw [map_smul, ← toEuclideanLin_mul_apply, hPG_G, ← hb_eq]
    · have hlam0 : hG.isHermitian.eigenvalues₀ j = 0 :=
        hG.eigenvalues₀_eq_zero_of_rank_le le_rfl j (hrankG.symm ▸ not_lt.mp hj)
      have hGb0 : G.toEuclideanLin (b j) = 0 := by
        rw [isHermitian_toEuclideanLin_eigenvalues₀ hG.isHermitian j, hlam0, zero_smul]
      have hPG_fac : P_G = G.pinvᵀ * G := by
        rw [← hPG_symm, hPG_def, transpose_mul, hG_symm]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_smul, hPG_fac, toEuclideanLin_mul_apply,
        hGb0, map_zero]
  have hPG_G1inv_norm : ‖P_G * G1inv‖ = Real.sqrt s := by
    have hprod : (P_G * G1inv)ᵀ * (P_G * G1inv) = G1inv * P_G * G1inv := by
      rw [transpose_mul, hPG_symm, hG1inv_symm, Matrix.mul_assoc G1inv P_G,
        ← Matrix.mul_assoc P_G P_G G1inv, pinvProjLeft_mul_self, Matrix.mul_assoc]
    have hsq : ‖P_G * G1inv‖ ^ 2 = s := by
      rw [frob_sq_eq_trace_transpose_mul_self, hprod]
      have htr := trace_of_eigenbasis b (M := G1inv * P_G * G1inv)
        (d := fun j ↦ if (j : ℕ) < B.rank then (1 + lam j)⁻¹ ^ 2 else 0) fun j ↦ by
          rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
            toEuclideanLin_one_add_inv_eigenbasis hG j, map_smul, hPG_b j]
          split_ifs
          · rw [one_smul, map_smul, toEuclideanLin_one_add_inv_eigenbasis hG j, smul_smul, ← sq]
          · simp
      exact htr.trans (Finset.sum_filter _ _).symm
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hP1 : ((H - G) * G1inv).trace ≤ Real.sqrt 2 * Real.sqrt s * ‖P * G * Qp‖ := by
    have hle := trace_sub_mul_one_add_inv_le_abs hG Ω
    have hcs : |(M * G1inv).trace| ≤ ‖M‖ * ‖P_G * G1inv‖ := by
      rw [show (M * G1inv).trace = (M * (P_G * G1inv)).trace from by rw [← Matrix.mul_assoc, hM_PG]]
      exact abs_trace_mul_le_frob M (P_G * G1inv)
    calc ((H - G) * G1inv).trace
        ≤ |(M * G1inv).trace| := hle
      _ ≤ ‖M‖ * ‖P_G * G1inv‖ := hcs
      _ = Real.sqrt 2 * Real.sqrt s * ‖P * G * Qp‖ := by rw [hM_norm, hPG_G1inv_norm]; ring
  let S_lt := Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < r)
  let S_ge := Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ))
  let S_rk := Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < B.rank)
  have hP2 : ∑ i ∈ S_lt, (Real.log (1 + lam i) - Real.log (1 + eta i)) ≤
      (r : ℝ) * (1 + lam last)⁻¹ * ‖Qp * G‖ := piece2_sum_le hQ hB hB_pos Ω r hrH
  have hP3 : ∑ i ∈ S_ge, (lam i / (1 + lam i) - Real.log (1 + eta i)) ≤
      Real.sqrt s * ‖Qp * G * Qp‖ := by
    have hnn : 0 ≤ ∑ i ∈ S_rk, (1 + lam i)⁻¹ * (lam i - eta i) :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (inv_nonneg.mpr (by linarith [hG.eigenvalues₀_nonneg i]))
          (sub_nonneg.mpr (heta_le i))
    have hsum_rk : ∑ i ∈ S_rk, (1 + lam i)⁻¹ * (lam i - eta i) ≤ Real.sqrt s * ‖Qp * G * Qp‖ := by
      refine (sq_le_sq₀ hnn (by positivity)).mp ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_rk (fun i ↦ (1 + lam i)⁻¹)
        (fun i ↦ lam i - eta i)
      have hsq : ∑ i ∈ S_rk, (lam i - eta i) ^ 2 ≤ ‖Qp * G * Qp‖ ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ sq_nonneg _).trans (sum_sq_eigenvalues₀_sub_rangeProjApprox_le hG (G * Ω))
      have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc (∑ i ∈ S_rk, (1 + lam i)⁻¹ * (lam i - eta i)) ^ 2
          ≤ s * ∑ i ∈ S_rk, (lam i - eta i) ^ 2 := hcs
        _ ≤ s * ‖Qp * G * Qp‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hs_nn
        _ = (Real.sqrt s * ‖Qp * G * Qp‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hs_nn]
    have hzero : ∀ i ∈ S_ge, i ∉ S_rk → (1 + lam i)⁻¹ * (lam i - eta i) = 0 := fun i _ hni ↦ by
      simp only [S_rk, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
      have hlam0 : lam i = 0 := hG.eigenvalues₀_eq_zero_of_rank_le le_rfl i (hrankG.symm ▸ hni)
      have heta0 : eta i = 0 := le_antisymm ((heta_le i).trans hlam0.le) (hH.eigenvalues₀_nonneg i)
      simp [hlam0, heta0]
    calc ∑ i ∈ S_ge, (lam i / (1 + lam i) - Real.log (1 + eta i))
        ≤ ∑ i ∈ S_ge, (1 + lam i)⁻¹ * (lam i - eta i) :=
          Finset.sum_le_sum fun i _ ↦ piece3_term_le (hH.eigenvalues₀_nonneg i) (heta_le i)
      _ = ∑ i ∈ S_ge ∩ S_rk, (1 + lam i)⁻¹ * (lam i - eta i) :=
          (Finset.sum_subset Finset.inter_subset_left fun i hi hni ↦
            hzero i hi fun h ↦ hni (Finset.mem_inter.mpr ⟨hi, h⟩)).symm
      _ ≤ ∑ i ∈ S_rk, (1 + lam i)⁻¹ * (lam i - eta i) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i _ _ ↦
            mul_nonneg (inv_nonneg.mpr (by linarith [hG.eigenvalues₀_nonneg i]))
              (sub_nonneg.mpr (heta_le i))
      _ ≤ Real.sqrt s * ‖Qp * G * Qp‖ := hsum_rk
  have hnorm_sq := frobenius_norm_sq_compl_mul_eq (G * Ω) hG.isHermitian
  have hP13_comb : Real.sqrt 2 * ‖P * G * Qp‖ + ‖Qp * G * Qp‖ ≤ 2 * ‖Qp * G‖ :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
      nlinarith [sq_nonneg (Real.sqrt 2 * ‖Qp * G * Qp‖ - ‖P * G * Qp‖),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hnorm_sq]
  have hP13 : ((H - G) * G1inv).trace +
      ∑ i ∈ S_ge, (lam i / (1 + lam i) - Real.log (1 + eta i)) ≤ 2 * Real.sqrt s * ‖Qp * G‖ :=
    calc ((H - G) * G1inv).trace + ∑ i ∈ S_ge, (lam i / (1 + lam i) - Real.log (1 + eta i))
        ≤ Real.sqrt s * (Real.sqrt 2 * ‖P * G * Qp‖ + ‖Qp * G * Qp‖) := by linarith
      _ ≤ Real.sqrt s * (2 * ‖Qp * G‖) := mul_le_mul_of_nonneg_left hP13_comb (Real.sqrt_nonneg s)
      _ = 2 * Real.sqrt s * ‖Qp * G‖ := by ring
  have hlast_inv_nn : 0 ≤ (1 + lam last)⁻¹ :=
    inv_nonneg.mpr (by linarith [hG.eigenvalues₀_nonneg last])
  have hP2_double : (r : ℝ) * (1 + lam last)⁻¹ * ‖Qp * G‖ ≤
      2 * ((r : ℝ) * (1 + lam last)⁻¹) * ‖Qp * G‖ := by
    have hnn : 0 ≤ (r : ℝ) * (1 + lam last)⁻¹ * ‖Qp * G‖ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg r) hlast_inv_nn) (norm_nonneg _)
    linarith
  have hexp := logDetDiv_scaledRandPrecond_sub_expand hQ hB Ω r
  dsimp only [G, H, hG, hH, lam, eta] at hexp
  change logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
      logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) = _ at hexp
  rw [hexp]
  calc ((H - G) * G1inv).trace +
        (∑ i ∈ S_lt, (Real.log (1 + lam i) - Real.log (1 + eta i))) +
        (∑ i ∈ S_ge, (lam i / (1 + lam i) - Real.log (1 + eta i)))
      = (((H - G) * G1inv).trace + ∑ i ∈ S_ge, (lam i / (1 + lam i) - Real.log (1 + eta i))) +
          ∑ i ∈ S_lt, (Real.log (1 + lam i) - Real.log (1 + eta i)) := by ring
    _ ≤ 2 * Real.sqrt s * ‖Qp * G‖ + 2 * ((r : ℝ) * (1 + lam last)⁻¹) * ‖Qp * G‖ :=
        add_le_add hP13 (hP2.trans hP2_double)
    _ = 2 * (Real.sqrt s + (r : ℝ) * (1 + lam last)⁻¹) * ‖Qp * G‖ := by ring

open scoped Matrix.Norms.Frobenius in
/-- **Deterministic Bregman suboptimality bound**: whenever `H = rangeProjApprox (G * Ω) G` has
rank at least `r` and `0 < B.rank`,
`D_LD(scaledRandPrecond Q B Ω, Q * Qᵀ + B) - D_LD(scaledPrecond Q B r, Q * Qᵀ + B) ≤
2 * c_r * ‖(1 - (G * Ω).pinvProjLeft) * G‖`. -/
theorem logDetDiv_scaledRandPrecond_sub_le {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] {Q B : Matrix n n ℝ} (hQ : IsUnit Q) (hB : B.PosSemidef) (hB_pos : 0 < B.rank)
    (Ω : Matrix n k ℝ) (r : ℕ)
    (hrH : r ≤ (rangeProjApprox (scaledMat Q B * Ω) (scaledMat Q B)).rank) :
    let G := scaledMat Q B
    let hG := posSemidef_scaledMat Q hB
    let lam := hG.isHermitian.eigenvalues₀
    let hBr_lt : B.rank - 1 < Fintype.card n := by have := B.rank_le_card_height; omega
    let c_r := ‖(1 + G)⁻¹‖ + (r : ℝ) * (1 + lam ⟨B.rank - 1, hBr_lt⟩)⁻¹
    logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
        logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) ≤
      2 * c_r * ‖(1 - (G * Ω).pinvProjLeft) * G‖ := by
  intro G hG lam hBr_lt c_r
  have hs_le : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < B.rank),
      (1 + lam j)⁻¹ ^ 2 ≤ ‖(1 + G)⁻¹‖ ^ 2 := by
    rw [frobenius_norm_sq_one_add_inv hG]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hsqrt_le : Real.sqrt (∑ j ∈ Finset.univ.filter
      (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < B.rank), (1 + lam j)⁻¹ ^ 2) ≤ ‖(1 + G)⁻¹‖ := by
    calc Real.sqrt _ ≤ Real.sqrt (‖(1 + G)⁻¹‖ ^ 2) := Real.sqrt_le_sqrt hs_le
      _ = ‖(1 + G)⁻¹‖ := Real.sqrt_sq (norm_nonneg _)
  have hbase := logDetDiv_scaledRandPrecond_sub_le_rankSum hQ hB hB_pos Ω r hrH
  exact hbase.trans (by dsimp only [c_r]; gcongr)

open scoped Matrix.Norms.Frobenius in
/-- **Deterministic square-root rank Bregman suboptimality bound (Inequality II)**:
`D_LD(scaledRandPrecond Q B Ω, Q * Qᵀ + B) - D_LD(scaledPrecond Q B r, Q * Qᵀ + B) ≤
2 * Real.sqrt (B.rank - r) * ‖(1 - (G * Ω).pinvProjLeft) * G‖`. -/
theorem logDetDiv_scaledRandPrecond_sub_le_sqrtRank {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] {Q B : Matrix n n ℝ} (hQ : IsUnit Q) (hB : B.PosSemidef) (Ω : Matrix n k ℝ)
    (r : ℕ) (hrH : r ≤ (rangeProjApprox (scaledMat Q B * Ω) (scaledMat Q B)).rank) :
    let G := scaledMat Q B
    logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
        logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) ≤
      2 * Real.sqrt ((B.rank : ℝ) - r) * ‖(1 - (G * Ω).pinvProjLeft) * G‖ := by
  intro G
  let hG := posSemidef_scaledMat Q hB
  let H := rangeProjApprox (G * Ω) G
  let hH := posSemidef_rangeProjApprox hG (G * Ω)
  let lam := hG.isHermitian.eigenvalues₀
  let eta := hH.isHermitian.eigenvalues₀
  let P_G := G.pinvProjLeft
  let P := (G * Ω).pinvProjLeft
  let Qp := 1 - (G * Ω).pinvProjLeft
  let G1inv := (1 + G)⁻¹
  let E := P_G - P
  let M := P * G * Qp + Qp * G * P
  have hrankG : G.rank = B.rank := rank_scaledMat_eq' hQ
  have hr_le_B : r ≤ B.rank := hrankG ▸ hrH.trans (rank_rangeProjApprox_le_left (G * Ω) G)
  have hdiff_nn : 0 ≤ (B.rank : ℝ) - r := by
    have : (r : ℝ) ≤ B.rank := by exact_mod_cast hr_le_B
    linarith
  have heta_le : ∀ i, eta i ≤ lam i := eigenvalues₀_rangeProjApprox_le hG (G * Ω)
  have hG_symm : Gᵀ = G := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hPG_symm : P_Gᵀ = P_G := transpose_pinvProjLeft G
  have hP_symm : Pᵀ = P := transpose_pinvProjLeft (G * Ω)
  have hG1inv_symm : G1invᵀ = G1inv := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posDef_one_add_of_posSemidef hG).inv.isHermitian.eq
  obtain ⟨hPG_G, hG_PG, hPG_P, hP_PG⟩ := pinvProjLeft_mul_G_and_P hG_symm Ω
  obtain ⟨_, hM_tr, hsym_norm, _⟩ := cross_proj_properties hG_symm Ω
  have hQp_def : Qp = 1 - P := rfl
  have hE_symm : Eᵀ = E := by rw [transpose_sub, hPG_symm, hP_symm]
  have hEE : E * E = E := by
    dsimp only [E]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, pinvProjLeft_mul_self, hPG_P, hP_PG,
      pinvProjLeft_mul_self]
    abel
  have hE_Qp : E * Qp = E := by
    dsimp only [E]
    rw [hQp_def, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPG_P, pinvProjLeft_mul_self,
      sub_self, sub_zero]
  have hPG_Qp : P_G * Qp = E := by rw [hQp_def, Matrix.mul_sub, Matrix.mul_one, hPG_P]
  have hQp_PG : Qp * P_G = E := by rw [hQp_def, Matrix.sub_mul, Matrix.one_mul, hP_PG]
  have hPG_tr : P_G.trace = (B.rank : ℝ) := by
    rw [trace_eq_rank_of_symm_idempotent hPG_symm (pinvProjLeft_mul_self G)]
    have hPG_rk : P_G.rank = G.rank := by
      rw [show P_G = G * G.pinv from pinvProjLeft_def G]
      exact (isMoorePenroseInverse_pinv G).isInnerInverse.rank_mul_left
    rw [hPG_rk, hrankG]
  have hP_tr_ge : (r : ℝ) ≤ P.trace := by
    rw [trace_eq_rank_of_symm_idempotent hP_symm (pinvProjLeft_mul_self (G * Ω))]
    have hr_le_P : r ≤ P.rank := by
      have h := hrH
      dsimp only [G, P] at h ⊢
      rw [rangeProjApprox_def] at h
      exact h.trans ((rank_mul_le_left _ _).trans (rank_mul_le_left _ _))
    exact_mod_cast hr_le_P
  have hE_tr_le : E.trace ≤ (B.rank : ℝ) - r := by
    dsimp only [E]; rw [trace_sub, hPG_tr]; linarith
  have hE_norm_le : ‖E‖ ≤ Real.sqrt ((B.rank : ℝ) - r) := by
    rw [← Real.sqrt_sq (norm_nonneg E), frob_sq_eq_trace_transpose_mul_self, hE_symm, hEE]
    exact Real.sqrt_le_sqrt hE_tr_le
  -- Piece 1 via K = (1 + G)⁻¹ - (1 / 2) • 1
  let K : Matrix n n ℝ := G1inv - (1 / 2 : ℝ) • 1
  have hK_symm : Kᵀ = K := by rw [transpose_sub, transpose_smul, transpose_one, hG1inv_symm]
  have hPGQ_E : P * G * Qp = (P * G * Qp) * E := by
    have h1 : P * G * Qp = P * G * E := by
      calc P * G * Qp = P * (G * P_G) * Qp := by rw [hG_PG]
        _ = P * G * (P_G * Qp) := by simp only [Matrix.mul_assoc]
        _ = P * G * E := by rw [hPG_Qp]
    calc P * G * Qp = P * G * E := h1
      _ = P * G * (E * E) := by rw [hEE]
      _ = (P * G * E) * E := (Matrix.mul_assoc _ _ _).symm
      _ = (P * G * Qp) * E := by rw [← h1]
  have hQGP_E : Qp * G * P = E * (Qp * G * P) := by
    have h1 : Qp * G * P = E * (G * P) := by
      calc Qp * G * P = Qp * (P_G * G) * P := by rw [hPG_G]
        _ = (Qp * P_G) * (G * P) := by simp only [Matrix.mul_assoc]
        _ = E * (G * P) := by rw [hQp_PG]
    calc Qp * G * P = E * (G * P) := h1
      _ = (E * E) * (G * P) := by rw [hEE]
      _ = E * (E * (G * P)) := Matrix.mul_assoc _ _ _
      _ = E * (Qp * G * P) := by rw [← h1]
  let b := (isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian).eigenvectorBasis
    finrank_euclideanSpace
  have hQuad_psd : ((1 / 4 : ℝ) • (1 : Matrix n n ℝ) - K * K).PosSemidef := by
    refine posSemidef_of_eigenbasis_real b
      (fun j ↦ 1 / 4 - ((1 + lam j)⁻¹ - 1 / 2) ^ 2) (fun j ↦ ?_) (fun j ↦ ?_)
    · have h1_le : 1 ≤ 1 + lam j := by linarith [hG.eigenvalues₀_nonneg j]
      have hinv_nn : 0 ≤ (1 + lam j)⁻¹ := by positivity
      have hinv_le : (1 + lam j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le
      nlinarith
    · have hKb : K.toEuclideanLin (b j) = ((1 + lam j)⁻¹ - 1 / 2) • b j := by
        dsimp only [K]
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
          toEuclideanLin_one_add_inv_eigenbasis hG j, toEuclideanLin_one_apply, sub_smul]
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
        toEuclideanLin_mul_apply, hKb, map_smul, hKb, smul_smul, ← sq, sub_smul]
  have hEK_norm : ‖E * K‖ ≤ (1 / 2 : ℝ) * Real.sqrt ((B.rank : ℝ) - r) := by
    have h1 : ‖E * K‖ ^ 2 = (E * (K * K)).trace := by
      calc ‖E * K‖ ^ 2 = ((E * K)ᵀ * (E * K)).trace := frob_sq_eq_trace_transpose_mul_self _
        _ = (K * (E * E) * K).trace := by
            rw [transpose_mul, hK_symm, hE_symm]; simp only [Matrix.mul_assoc]
        _ = (E * (K * K)).trace := by rw [hEE, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    have hE_quad_nn : 0 ≤ (E * ((1 / 4 : ℝ) • 1 - K * K)).trace := by
      have htr_conj : (E * ((1 / 4 : ℝ) • 1 - K * K)).trace =
          (E * ((1 / 4 : ℝ) • 1 - K * K) * Eᴴ).trace := by
        rw [conjTranspose_eq_transpose_of_trivial, hE_symm]
        conv_lhs => rw [show E * ((1 / 4 : ℝ) • 1 - K * K) =
          E * (E * ((1 / 4 : ℝ) • 1 - K * K)) from by rw [← Matrix.mul_assoc, hEE]]
        exact trace_mul_comm E _
      rw [htr_conj]
      exact (hQuad_psd.mul_mul_conjTranspose_same E).trace_nonneg
    have hsplit : (E * ((1 / 4 : ℝ) • 1 - K * K)).trace =
        (1 / 4 : ℝ) * E.trace - (E * (K * K)).trace := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt hdiff_nn]
    linarith
  have hKE_norm : ‖K * E‖ = ‖E * K‖ := by
    rw [show K * E = (E * K)ᵀ from by rw [transpose_mul, hE_symm, hK_symm], frob_norm_transpose]
  have hP1 : ((H - G) * G1inv).trace ≤ Real.sqrt ((B.rank : ℝ) - r) * ‖P * G * Qp‖ := by
    have hle := trace_sub_mul_one_add_inv_le_abs hG Ω
    have hMK_eq : (M * G1inv).trace =
        ((P * G * Qp) * (E * K)).trace + ((Qp * G * P) * (K * E)).trace := by
      have hMG : (M * G1inv).trace = (M * K).trace := by
        rw [show G1inv = K + (1 / 2 : ℝ) • 1 from by dsimp only [K]; abel, Matrix.mul_add,
          Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, smul_eq_mul, hM_tr, mul_zero,
          add_zero]
      have hterm1 : ((P * G * Qp) * K).trace = ((P * G * Qp) * (E * K)).trace := by
        conv_lhs => rw [hPGQ_E, Matrix.mul_assoc (P * G * Qp) E K]
      have hterm2 : ((Qp * G * P) * K).trace = ((Qp * G * P) * (K * E)).trace := by
        conv_lhs => rw [hQGP_E, Matrix.mul_assoc E (Qp * G * P) K]
        rw [trace_mul_comm E ((Qp * G * P) * K), Matrix.mul_assoc (Qp * G * P) K E]
      rw [hMG, show M * K = (P * G * Qp) * K + (Qp * G * P) * K from Matrix.add_mul _ _ K,
        trace_add, hterm1, hterm2]
    have hcs1 : |((P * G * Qp) * (E * K)).trace| ≤ ‖P * G * Qp‖ * ‖E * K‖ :=
      abs_trace_mul_le_frob _ _
    have hcs2 : |((Qp * G * P) * (K * E)).trace| ≤ ‖P * G * Qp‖ * ‖E * K‖ := by
      have h := abs_trace_mul_le_frob (Qp * G * P) (K * E)
      rwa [hsym_norm, hKE_norm] at h
    have hM_abs : |(M * G1inv).trace| ≤ Real.sqrt ((B.rank : ℝ) - r) * ‖P * G * Qp‖ := by
      rw [hMK_eq]
      calc |((P * G * Qp) * (E * K)).trace + ((Qp * G * P) * (K * E)).trace|
          ≤ |((P * G * Qp) * (E * K)).trace| + |((Qp * G * P) * (K * E)).trace| := abs_add_le _ _
        _ ≤ 2 * (‖P * G * Qp‖ * ‖E * K‖) := by linarith
        _ ≤ 2 * (‖P * G * Qp‖ * ((1 / 2 : ℝ) * Real.sqrt ((B.rank : ℝ) - r))) := by gcongr
        _ = Real.sqrt ((B.rank : ℝ) - r) * ‖P * G * Qp‖ := by ring
    exact hle.trans hM_abs
  -- Piece 2 + Piece 3
  let S_lt := Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < r)
  let S_ge := Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ))
  have hP2_term : ∀ i ∈ S_lt, Real.log (1 + lam i) - Real.log (1 + eta i) ≤ lam i - eta i := by
    intro i _
    have heta_nn : 0 ≤ eta i := hH.eigenvalues₀_nonneg i
    have heta1 : 0 < 1 + eta i := by linarith
    have hlam1 : 0 < 1 + lam i := by linarith [heta_le i]
    rw [← Real.log_div hlam1.ne' heta1.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hlam1 heta1)
    rw [show (1 + lam i) / (1 + eta i) - 1 = (lam i - eta i) / (1 + eta i) from by
      field_simp [heta1.ne']; ring] at hlog
    exact hlog.trans (div_le_self (sub_nonneg.mpr (heta_le i)) (by linarith))
  have hP3_term : ∀ i ∈ S_ge, lam i / (1 + lam i) - Real.log (1 + eta i) ≤ lam i - eta i :=
    fun i _ ↦ (piece3_term_le (hH.eigenvalues₀_nonneg i) (heta_le i)).trans <| by
      have hinv_le : (1 + lam i)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [hG.eigenvalues₀_nonneg i])
      nlinarith [sub_nonneg.mpr (heta_le i)]
  have hP23_sum : (∑ i ∈ S_lt, (Real.log (1 + lam i) - Real.log (1 + eta i))) +
      ∑ i ∈ S_ge, (lam i / (1 + lam i) - Real.log (1 + eta i)) ≤ (Qp * G * Qp).trace := by
    have hsplit : (∑ i ∈ S_lt, (lam i - eta i)) + ∑ i ∈ S_ge, (lam i - eta i) =
        ∑ i : Fin (Fintype.card n), (lam i - eta i) := by
      have hs := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (Fintype.card n)))
        (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < r) (fun i ↦ lam i - eta i)
      rwa [show Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ ¬ ((i : ℕ) < r)) = S_ge from by
        ext i; simp [S_ge, not_lt]] at hs
    have hG_tr : G.trace = ∑ i : Fin (Fintype.card n), lam i :=
      trace_of_eigenbasis b fun i ↦ isHermitian_toEuclideanLin_eigenvalues₀ hG.isHermitian i
    have hH_tr : H.trace = ∑ i : Fin (Fintype.card n), eta i :=
      trace_of_eigenbasis _ fun i ↦ isHermitian_toEuclideanLin_eigenvalues₀ hH.isHermitian i
    have hdiff_eq : G - H = Qp * G * Qp + M := by
      calc G - H = -(H - G) := (neg_sub H G).symm
        _ = -(-(Qp * G * Qp) - M) := by rw [rangeProjApprox_sub_eq G Ω]
        _ = Qp * G * Qp + M := by abel
    have hGH_tr : (∑ i : Fin (Fintype.card n), (lam i - eta i)) = (Qp * G * Qp).trace := by
      rw [Finset.sum_sub_distrib, ← hG_tr, ← hH_tr, ← trace_sub, hdiff_eq, trace_add, hM_tr,
        add_zero]
    exact (add_le_add (Finset.sum_le_sum hP2_term) (Finset.sum_le_sum hP3_term)).trans_eq
      (hsplit.trans hGH_tr)
  have hQGQ_E : Qp * G * Qp = E * (Qp * G * Qp) := by
    calc Qp * G * Qp = Qp * (P_G * G) * Qp := by rw [hPG_G]
      _ = (Qp * P_G) * G * Qp := by simp only [Matrix.mul_assoc]
      _ = (E * Qp) * G * Qp := by rw [hQp_PG, hE_Qp]
      _ = E * (Qp * G * Qp) := by simp only [Matrix.mul_assoc]
  have hP23 : (∑ i ∈ S_lt, (Real.log (1 + lam i) - Real.log (1 + eta i))) +
      ∑ i ∈ S_ge, (lam i / (1 + lam i) - Real.log (1 + eta i)) ≤
      Real.sqrt ((B.rank : ℝ) - r) * ‖Qp * G * Qp‖ := by
    have hcs : (Qp * G * Qp).trace ≤ ‖E‖ * ‖Qp * G * Qp‖ := by
      conv_lhs => rw [hQGQ_E]
      exact (le_abs_self _).trans (abs_trace_mul_le_frob E (Qp * G * Qp))
    exact hP23_sum.trans (hcs.trans (mul_le_mul_of_nonneg_right hE_norm_le (norm_nonneg _)))
  have hnorm_sq := frobenius_norm_sq_compl_mul_eq (G * Ω) hG.isHermitian
  have hcomb : ‖P * G * Qp‖ + ‖Qp * G * Qp‖ ≤ 2 * ‖Qp * G‖ :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
      nlinarith [sq_nonneg (‖P * G * Qp‖ - ‖Qp * G * Qp‖), hnorm_sq, sq_nonneg ‖Qp * G‖]
  have hexp := logDetDiv_scaledRandPrecond_sub_expand hQ hB Ω r
  dsimp only [G, H, hG, hH, lam, eta] at hexp
  change logDetDiv (scaledRandPrecond Q B Ω) (Q * Qᵀ + B) -
      logDetDiv (scaledPrecond Q B r) (Q * Qᵀ + B) = _ at hexp
  rw [hexp]
  calc ((H - G) * G1inv).trace +
        (∑ i ∈ S_lt, (Real.log (1 + lam i) - Real.log (1 + eta i))) +
        (∑ i ∈ S_ge, (lam i / (1 + lam i) - Real.log (1 + eta i)))
      = ((H - G) * G1inv).trace +
          ((∑ i ∈ S_lt, (Real.log (1 + lam i) - Real.log (1 + eta i))) +
            ∑ i ∈ S_ge, (lam i / (1 + lam i) - Real.log (1 + eta i))) := by ring
    _ ≤ Real.sqrt ((B.rank : ℝ) - r) * (‖P * G * Qp‖ + ‖Qp * G * Qp‖) := by linarith
    _ ≤ Real.sqrt ((B.rank : ℝ) - r) * (2 * ‖Qp * G‖) :=
        mul_le_mul_of_nonneg_left hcomb (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt ((B.rank : ℝ) - r) * ‖Qp * G‖ := by ring

end DeterministicSuboptimality

end Papers.arxiv_2304_12162

end
