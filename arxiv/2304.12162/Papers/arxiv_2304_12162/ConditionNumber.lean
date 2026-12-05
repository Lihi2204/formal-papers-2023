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

import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Spectral Condition Number Minimisation and Full-Rank Lifting (`arxiv-2304.12162`, Section 3)

Formalization of the condition-number minimisation results from Section 3 (`preconditioning.tex`,
lines 415–486) of Andreas Bock and Martin S. Andersen,
*Preconditioner Design via the Bregman Divergence* (`arXiv:2304.12162`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unitary similarity and condition-number reduction**: the unitary matrix
   `precondUnitary Q X = CFC.sqrt (1 + X) * Qᴴ * (CFC.sqrt (precondFromFactor Q X))⁻¹`
   conjugates `(CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹` onto `precondCongruence Q X S`, giving
   `cond2 ((CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹) = cond2 (precondCongruence Q X S)` and
   `cond2 (precondCongruence Q X S) ≤ cond2 (P⁻¹ * S)`.
2. **Theorem 2 (`thm:kappa2_minimisation`, `eq:kappa2_minimisation`)**: dimension-counting lower
   bound `1 + λ_r(G) ≤ λ₀(precondCongruence Q X S)` (for `r < Fintype.card n`), upper bound
   `λ_{n-1}(precondCongruence Q X S) ≤ 1` when `B.rank < Fintype.card n`, the universal
   condition-number lower bound `cond2_precondCongruence_ge_of_rank_lt_card`, and global
   optimality of `(scaledMat Q B).truncatedSVD r`.
3. **Full-rank `G` lower bound and erratum (`preconditioning.tex:460-470`)**: universal upper bound
   `λ_{n-1}(precondCongruence Q X S) ≤ 1 + λ_{n-1}(G)`, lower bounds
   `(1 + λ_r(G)) / (1 + λ_{n-1}(G)) ≤ cond2 (precondCongruence Q X S) ≤ cond2 (P⁻¹ * S)`, and a
   concrete `Fin 2` counterexample refuting the literal `≤` direction at `preconditioning.tex:466`.
4. **Lifted preconditioner (`eq:fullrankG`, `preconditioning.tex:473-486`)**: positive definiteness
   of `liftedPrecond Q G V r α`, exact eigenvalues `precondCongruence_liftedPrecond_eigenvalues₀`,
   attainment `cond2_liftedPrecond_eq` of `(1 + λ_r(G)) / (1 + λ_{n-1}(G))` when
   `λ_{n-1}(G) ≤ α ≤ λ_r(G)`, and exact `1`-multiplicity formula
   `roots_count_one_charpoly_liftedPrecond_inv_mul` (increasing multiplicity by `1` for a unique
   tail eigenvalue).

## Source correspondence

- `preconditioning.tex:415-457` (`thm:kappa2_minimisation`, `eq:kappa2_minimisation`):
  `precondUnitary`, `precondUnitary_mem_unitaryGroup`, `cond2_sqrt_inv_mul_eq_precondCongruence`,
  `cond2_precondCongruence_le_cond2_inv_mul`, `eigenvalues₀_zero_precondCongruence_ge`,
  `eigenvalues₀_last_precondCongruence_le_one`, `cond2_precondCongruence_ge_of_rank_lt_card`,
  `thm_kappa2_minimisation`.
- `preconditioning.tex:460-470` (full-rank lower bound and `≤` erratum):
  `eigenvalues₀_last_precondCongruence_le`, `cond2_precondCongruence_ge_fullRank`,
  `cond2_precondFromFactor_inv_mul_ge_fullRank`, `exists_fullRank_cond2_le_counterexample`.
- `preconditioning.tex:473-486` (`eq:fullrankG`): `liftedPrecond_posDef`,
  `precondCongruence_liftedPrecond_posDef`, `precondCongruence_liftedPrecond_eigenvalues₀`,
  `cond2_liftedPrecond_eq`, `roots_count_one_charpoly_liftedPrecond_inv_mul`,
  `roots_count_one_charpoly_liftedPrecond_inv_mul_eq_add_one`.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2304_12162

/-! ### Private Algebraic and Spectral Helpers -/

section Helpers

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma isUnit_conjTranspose' {Q : Matrix n n 𝕜} (hQ : IsUnit Q) : IsUnit Qᴴ := by
  rw [← star_eq_conjTranspose]; exact hQ.star

private lemma isUnit_cfcSqrt_of_posDef {M : Matrix n n 𝕜} (hM : M.PosDef) :
    IsUnit (CFC.sqrt M) :=
  hM.isStrictlyPositive.isUnit_cfcSqrt M

private lemma inv_cfcSqrt_mul_inv_cfcSqrt {M : Matrix n n 𝕜} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ := by
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  rw [← Matrix.mul_inv_rev, hsq]

private lemma conjTranspose_inv_cfcSqrt (M : Matrix n n 𝕜) :
    (CFC.sqrt M)⁻¹ᴴ = (CFC.sqrt M)⁻¹ := by
  rw [conjTranspose_nonsing_inv,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq]

private lemma toEuclideanLin_one_apply' (v : EuclideanSpace 𝕜 n) :
    (1 : Matrix n n 𝕜).toEuclideanLin v = v := by simp [toEuclideanLin, toLpLin_one]

private lemma toEuclideanLin_mul_apply' (A B : Matrix n n 𝕜) (v : EuclideanSpace 𝕜 n) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [toEuclideanLin, toLpLin_mul_same]

private lemma one_add_scaledMat_eq {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) :
    Q⁻¹ * (Q * Qᴴ + B) * Q⁻¹ᴴ = 1 + scaledMat Q B := by
  rw [add_eq_precondFromFactor_scaledMat hQ, precondFromFactor_def]
  have hQd := (isUnit_iff_isUnit_det Q).mp hQ
  have hQhd := (isUnit_iff_isUnit_det Qᴴ).mp (isUnit_conjTranspose' hQ)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul Q hQd, Matrix.one_mul,
    Matrix.mul_assoc, conjTranspose_nonsing_inv, mul_nonsing_inv Qᴴ hQhd, Matrix.mul_one]

private lemma precondFromFactor_inv' {Q X : Matrix n n 𝕜} (hQ : IsUnit Q) (hX : IsUnit (1 + X)) :
    (precondFromFactor Q X)⁻¹ = Q⁻¹ᴴ * (1 + X)⁻¹ * Q⁻¹ := by
  rw [precondFromFactor_def]
  refine Matrix.inv_eq_right_inv ?_
  have hQd := (isUnit_iff_isUnit_det Q).mp hQ
  have hQhd := (isUnit_iff_isUnit_det Qᴴ).mp (isUnit_conjTranspose' hQ)
  have hXd := (isUnit_iff_isUnit_det (1 + X)).mp hX
  simp only [Matrix.mul_assoc, conjTranspose_nonsing_inv]
  rw [← Matrix.mul_assoc Qᴴ, mul_nonsing_inv Qᴴ hQhd, Matrix.one_mul,
    ← Matrix.mul_assoc (1 + X), mul_nonsing_inv (1 + X) hXd, Matrix.one_mul,
    mul_nonsing_inv Q hQd]

private lemma precondFromFactor_inv_mul_eq_conj' {Q X S : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hX : (1 + X).PosDef) :
    let W : Matrix n n 𝕜 := CFC.sqrt (1 + X) * Qᴴ
    IsUnit W ∧ (precondFromFactor Q X)⁻¹ * S = W⁻¹ * precondCongruence Q X S * W := by
  intro W
  let R := CFC.sqrt (1 + X)
  have hQh := isUnit_conjTranspose' hQ
  have hR := isUnit_cfcSqrt_of_posDef hX
  have hRd := (isUnit_iff_isUnit_det R).mp hR
  have hQhd := (isUnit_iff_isUnit_det Qᴴ).mp hQh
  have hWinv : W⁻¹ = Q⁻¹ᴴ * R⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, conjTranspose_nonsing_inv,
      mul_nonsing_inv Qᴴ hQhd, Matrix.one_mul, mul_nonsing_inv R hRd]
  refine ⟨hR.mul hQh, ?_⟩
  rw [precondFromFactor_inv' hQ hX.isUnit, precondCongruence_def, hWinv,
    ← inv_cfcSqrt_mul_inv_cfcSqrt hX]
  simp only [Matrix.mul_assoc, conjTranspose_nonsing_inv]
  rw [show R⁻¹ * (R * Qᴴ) = Qᴴ from by rw [← Matrix.mul_assoc, nonsing_inv_mul R hRd,
    Matrix.one_mul], nonsing_inv_mul Qᴴ hQhd, Matrix.mul_one]

private lemma eigenvalues₀_inv_of_posDef' {H : Matrix n n 𝕜} (hH : H.PosDef)
    (i : Fin (Fintype.card n)) :
    hH.inv.isHermitian.eigenvalues₀ i = (hH.isHermitian.eigenvalues₀ i.rev)⁻¹ := by
  let hsym := isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian
  let w := (hsym.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  have hdet : IsUnit H.det := (isUnit_iff_isUnit_det H).mp hH.isUnit
  have hpos (j : Fin (Fintype.card n)) : 0 < hH.isHermitian.eigenvalues₀ j := by
    rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH.isHermitian j]
    exact hH.eigenvalues_pos _
  have hw : ∀ j : Fin (Fintype.card n),
      H⁻¹.toEuclideanLin (w j) = (((hH.isHermitian.eigenvalues₀ j.rev)⁻¹ : ℝ) : 𝕜) • w j := by
    intro j
    have hHw : H.toEuclideanLin (w j) = (hH.isHermitian.eigenvalues₀ j.rev : 𝕜) • w j := by
      rw [IsHermitian.eigenvalues₀]
      simp [w, OrthonormalBasis.reindex_apply, Fin.revPerm_symm]
    have h1 := congrArg H⁻¹.toEuclideanLin hHw
    rw [show H⁻¹.toEuclideanLin (H.toEuclideanLin (w j)) = w j from WithLp.ofLp_injective 2
      (by simp [toLpLin_apply, mulVec_mulVec, nonsing_inv_mul H hdet]), map_smul] at h1
    have h2 := congrArg (((hH.isHermitian.eigenvalues₀ j.rev : 𝕜)⁻¹) • ·) h1.symm
    rw [smul_smul, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (hpos j.rev).ne'), one_smul] at h2
    rwa [RCLike.ofReal_inv]
  exact congrFun
    ((isSymmetric_toEuclideanLin_iff.mpr hH.inv.isHermitian).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace w (fun a _ hab ↦ inv_anti₀ (hpos a.rev)
        (hH.isHermitian.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hab))) hw) i

private lemma cond2_eq_div_eigenvalues₀' [Nonempty n] {P : Matrix n n 𝕜} (hP : P.PosDef) :
    cond2 P = hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
      hP.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
  open scoped Matrix.Norms.L2Operator in
  rw [cond2_def, l2CondNumber_def, hP.posSemidef.l2_opNorm_eq_eigenvalues₀_zero,
    hP.inv.posSemidef.l2_opNorm_eq_eigenvalues₀_zero, eigenvalues₀_inv_of_posDef' hP,
    show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)).rev =
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ from Fin.ext (by simp),
    div_eq_mul_inv]

private lemma isHermitian_toEuclideanLin_apply_eigenvalues₀' {H : Matrix n n 𝕜}
    (hH : H.IsHermitian) (i : Fin (Fintype.card n)) :
    H.toEuclideanLin
        ((isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace i) =
      (hH.eigenvalues₀ i : 𝕜) •
        (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace i := by
  rw [IsHermitian.eigenvalues₀]
  exact (isSymmetric_toEuclideanLin_iff.mpr hH).apply_eigenvectorBasis finrank_euclideanSpace i

private lemma eigenvalues₀_eq_of_orthonormalBasis' {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (b : OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n))
    {μ : Fin (Fintype.card n) → ℝ} (hμ : Antitone μ)
    (hb : ∀ i, A.toEuclideanLin (b i) = (μ i : 𝕜) • b i) : hA.eigenvalues₀ = μ := by
  rw [Matrix.IsHermitian.eigenvalues₀]
  exact (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_eq_of_eigenbasis
    (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)) b hμ hb

private lemma eigenvalues₀_pos_of_posDef' {H : Matrix n n 𝕜} (hH : H.PosDef)
    (i : Fin (Fintype.card n)) : 0 < hH.isHermitian.eigenvalues₀ i := by
  rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH.isHermitian i]
  exact hH.eigenvalues_pos _

private def rightSingularBasisCard' (G : Matrix n n 𝕜) :
    OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) :=
  G.toEuclideanLin.rightSingularBasis.reindex (finCongr finrank_euclideanSpace)

private lemma rightSingularBasisCard'_apply (G : Matrix n n 𝕜) (i : Fin (Fintype.card n)) :
    rightSingularBasisCard' G i =
      G.toEuclideanLin.rightSingularBasis ((finCongr finrank_euclideanSpace).symm i) :=
  OrthonormalBasis.reindex_apply _ _ _

private lemma posSemidef_toEuclideanLin_rightSingularBasis' {G : Matrix n n 𝕜}
    (hG : G.PosSemidef) (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
    G.toEuclideanLin (G.toEuclideanLin.rightSingularBasis i) =
      ((G.toEuclideanLin.singularValues i : ℝ) : 𝕜) •
        G.toEuclideanLin.rightSingularBasis i := by
  let L := G.toEuclideanLin; let v := L.rightSingularBasis; let μ : ℝ := L.singularValues i
  rcases (L.singularValues_nonneg i).eq_or_lt with hμ0 | hμpos
  · have h0 : L (v i) = 0 := norm_eq_zero.mp (by rw [L.norm_apply_rightSingularBasis i, ← hμ0])
    simp [L, v, h0, ← hμ0]
  · have hadj : LinearMap.adjoint L = L := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, hG.isHermitian.eq]
    have hsq : L (L (v i)) = ((μ ^ 2 : ℝ) : 𝕜) • v i := by
      simpa only [LinearMap.comp_apply, hadj] using L.adjoint_comp_self_rightSingularBasis i
    set w := L (v i) - (μ : 𝕜) • v i
    have hLw : L w + (μ : 𝕜) • w = 0 := by
      simp only [w, map_sub, map_smul, hsq, RCLike.ofReal_pow]; module
    have hre : RCLike.re ⟪w, L w⟫_𝕜 + μ * ‖w‖ ^ 2 = 0 := by
      have h0 : RCLike.re ⟪w, L w + (μ : 𝕜) • w⟫_𝕜 = 0 := by rw [hLw, inner_zero_right, map_zero]
      rwa [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, map_add,
        RCLike.re_ofReal_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h0
    have hw_nn : 0 ≤ RCLike.re ⟪w, L w⟫_𝕜 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact (RCLike.nonneg_iff.mp (hG.dotProduct_mulVec_nonneg w.ofLp)).1
    have hsq0 : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

private lemma eigenvalues₀_posSemidef_eq_singularValues' {G : Matrix n n 𝕜} (hG : G.PosSemidef)
    (i : Fin (Fintype.card n)) :
    hG.isHermitian.eigenvalues₀ i = G.toEuclideanLin.singularValues i := by
  have heq := eigenvalues₀_eq_of_orthonormalBasis' hG.isHermitian (rightSingularBasisCard' G)
    (fun _ _ h ↦ G.toEuclideanLin.singularValues_antitone h) fun j ↦ by
      rw [rightSingularBasisCard'_apply]; exact posSemidef_toEuclideanLin_rightSingularBasis' hG _
  exact congrFun heq i

private lemma toEuclideanLin_rightSingularBasisCard' {G : Matrix n n 𝕜} (hG : G.PosSemidef)
    (i : Fin (Fintype.card n)) :
    G.toEuclideanLin (rightSingularBasisCard' G i) =
      (hG.isHermitian.eigenvalues₀ i : 𝕜) • rightSingularBasisCard' G i := by
  rw [rightSingularBasisCard'_apply, posSemidef_toEuclideanLin_rightSingularBasis' hG,
    show ((finCongr (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n))).symm i : ℕ) = (i : ℕ) from rfl,
    ← rightSingularBasisCard'_apply G i, eigenvalues₀_posSemidef_eq_singularValues' hG]

private lemma toEuclideanLin_truncatedSVD_rightSingularBasisCard' {G : Matrix n n 𝕜}
    (hG : G.PosSemidef) (r : ℕ) (i : Fin (Fintype.card n)) :
    (G.truncatedSVD r).toEuclideanLin (rightSingularBasisCard' G i) =
      ((if (i : ℕ) < r then hG.isHermitian.eigenvalues₀ i else 0 : ℝ) : 𝕜) •
        rightSingularBasisCard' G i := by
  let v := G.toEuclideanLin.rightSingularBasis
  let V := v.spanIndices {j | (j : ℕ) < r}
  let j := (finCongr (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n))).symm i
  have hj_val : (j : ℕ) = (i : ℕ) := rfl
  have htr : toEuclideanLin (G.truncatedSVD r) =
      G.toEuclideanLin ∘ₗ (V.starProjection : _ →ₗ[𝕜] _) := by
    rw [truncatedSVD_def, toEuclideanLin.apply_symm_apply]
  rw [rightSingularBasisCard'_apply, htr, LinearMap.comp_apply]
  change G.toEuclideanLin (V.starProjection (v j)) = _
  by_cases hi : (i : ℕ) < r
  · have hmem : v j ∈ V := v.mem_spanIndices_of_mem (show (j : ℕ) < r from hj_val ▸ hi)
    rw [Submodule.starProjection_eq_self_iff.mpr hmem,
      posSemidef_toEuclideanLin_rightSingularBasis' hG j, hj_val,
      ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      ← rightSingularBasisCard'_apply G i, eigenvalues₀_posSemidef_eq_singularValues' hG]
  · have horth : v j ∈ Vᗮ :=
      v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem (show ¬ (j : ℕ) < r from hj_val ▸ hi)
    rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hi), RCLike.ofReal_zero, zero_smul]

private lemma posSemidef_of_eigenbasis' {T : Matrix n n 𝕜}
    (b : OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n))
    {ν : Fin (Fintype.card n) → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (hb : ∀ i, T.toEuclideanLin (b i) = (ν i : 𝕜) • b i) : T.PosSemidef := by
  have hexp (u v : EuclideanSpace 𝕜 n) :
      ⟪u, T.toEuclideanLin v⟫_𝕜 = ∑ i, (ν i : 𝕜) * star ⟪b i, u⟫_𝕜 * ⟪b i, v⟫_𝕜 := by
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hb i, smul_smul, inner_smul_right, RCLike.star_def, inner_conj_symm]; ring
  have hHerm : T.IsHermitian := by
    rw [← isSymmetric_toEuclideanLin_iff]
    intro x y
    rw [← inner_conj_symm (T.toEuclideanLin x) y, ← RCLike.star_def, hexp y x, star_sum, hexp x y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [star_mul, RCLike.star_def, starRingEnd_self_apply, RCLike.conj_ofReal]; ring
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x ↦ ?_⟩
  have hinner : star x ⬝ᵥ (T *ᵥ x) =
      ⟪WithLp.toLp 2 x, T.toEuclideanLin (WithLp.toLp 2 x)⟫_𝕜 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [hinner, hexp]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [mul_assoc, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
  exact RCLike.ofReal_nonneg.mpr (mul_nonneg (hν i) (sq_nonneg _))

private lemma posDef_of_eigenbasis' {T : Matrix n n 𝕜}
    (b : OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n))
    {ν : Fin (Fintype.card n) → ℝ} (hν : ∀ i, 0 < ν i)
    (hb : ∀ i, T.toEuclideanLin (b i) = (ν i : 𝕜) • b i) : T.PosDef := by
  have hpsd := posSemidef_of_eigenbasis' b (fun i ↦ (hν i).le) hb
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ RCLike.pos_iff.mpr
    ⟨?_, hpsd.isHermitian.im_star_dotProduct_mulVec_self x⟩
  let y : EuclideanSpace 𝕜 n := WithLp.toLp 2 x
  have hy0 : y ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  have hre : RCLike.re (star x ⬝ᵥ T *ᵥ x) = ∑ i, ν i * ‖b.repr y i‖ ^ 2 := by
    rw [show RCLike.re (star x ⬝ᵥ T *ᵥ x) = RCLike.re ⟪T.toEuclideanLin y, y⟫_𝕜 from by
        rw [isSymmetric_toEuclideanLin_iff.mpr hpsd.isHermitian y y]
        simp [y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm],
      LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis T.toEuclideanLin b hb y]
  rw [hre]
  have hsum : ∑ i, ‖b.repr y i‖ ^ 2 = ‖y‖ ^ 2 := by
    simp_rw [b.repr_apply_apply]; exact b.sum_sq_norm_inner_right y
  have hpos_sq : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hsum]; exact hpos_sq.ne' : ∑ i : Fin (Fintype.card n), ‖b.repr y i‖ ^ 2 ≠ 0)
  have hterm : 0 < ν i₀ * ‖b.repr y i₀‖ ^ 2 :=
    mul_pos (hν i₀) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hi₀))
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (hν j).le (sq_nonneg ‖b.repr y j‖)) (Finset.mem_univ i₀))

private lemma rank_scaledMat_eq' {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) :
    (scaledMat Q B).rank = B.rank := by
  refine le_antisymm ?_ ?_
  · rw [scaledMat_def]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · have hmul : Q * scaledMat Q B * Qᴴ = B := by
      have hQd := (isUnit_iff_isUnit_det Q).mp hQ
      have hQhd := (isUnit_iff_isUnit_det Qᴴ).mp (isUnit_conjTranspose' hQ)
      rw [scaledMat_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv Q hQd,
        Matrix.one_mul, Matrix.mul_assoc, conjTranspose_nonsing_inv,
        nonsing_inv_mul Qᴴ hQhd, Matrix.mul_one]
    nth_rewrite 1 [← hmul]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private lemma re_inner_le_eigenvalues₀_zero_mul_sq [Nonempty n] {M : Matrix n n 𝕜}
    (hM : M.IsHermitian) (w : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪w, M.toEuclideanLin w⟫_𝕜 ≤ hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖w‖ ^ 2 := by
  let hsym := isSymmetric_toEuclideanLin_iff.mpr hM
  let b := hsym.eigenvectorBasis finrank_euclideanSpace
  have hsum_sq : ∑ i : Fin (Fintype.card n), ‖b.repr w i‖ ^ 2 = ‖w‖ ^ 2 := by
    simp_rw [b.repr_apply_apply]; exact b.sum_sq_norm_inner_right w
  rw [inner_re_symm (𝕜 := 𝕜) w, hsym.re_inner_apply_self_eq_sum_eigenvalues_mul_sq
      finrank_euclideanSpace w, ← hsum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone (Fin.zero_le i)) (sq_nonneg _)

private lemma eigenvalues₀_last_mul_sq_le_re_inner [Nonempty n] {M : Matrix n n 𝕜}
    (hM : M.IsHermitian) (w : EuclideanSpace 𝕜 n) :
    hM.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ * ‖w‖ ^ 2 ≤
      RCLike.re ⟪w, M.toEuclideanLin w⟫_𝕜 := by
  let hsym := isSymmetric_toEuclideanLin_iff.mpr hM
  let b := hsym.eigenvectorBasis finrank_euclideanSpace
  have hsum_sq : ∑ i : Fin (Fintype.card n), ‖b.repr w i‖ ^ 2 = ‖w‖ ^ 2 := by
    simp_rw [b.repr_apply_apply]; exact b.sum_sq_norm_inner_right w
  rw [inner_re_symm (𝕜 := 𝕜) w, hsym.re_inner_apply_self_eq_sum_eigenvalues_mul_sq
      finrank_euclideanSpace w, ← hsum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone ?_) (sq_nonneg _)
  exact Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)

end Helpers

/-! ### 1. Unitary Similarity and Condition-Number Reduction (`preconditioning.tex:415-457`) -/

section UnitarySimilarity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Positive definiteness of `Q * Qᴴ + B` for invertible `Q` and positive semidefinite `B`. -/
theorem posDef_mul_conjTranspose_add_of_isUnit {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) : (Q * Qᴴ + B).PosDef := by
  have hQQ : (Q * Qᴴ).PosDef := by
    simpa [Matrix.mul_one] using PosDef.one.conjTranspose_mul_mul_same
      (mulVec_injective_iff_isUnit.mpr (isUnit_conjTranspose' hQ))
  exact hQQ.add_posSemidef hB

/-- Positive definiteness of the Hermitian congruence representative `precondCongruence Q X S`
for invertible `Q`, positive definite `1 + X`, and positive definite `S`. -/
theorem precondCongruence_posDef {Q X S : Matrix n n 𝕜} (hQ : IsUnit Q) (hX : (1 + X).PosDef)
    (hS : S.PosDef) : (precondCongruence Q X S).PosDef := by
  rw [precondCongruence_def]
  have hS1 : (Q⁻¹ * S * Q⁻¹ᴴ).PosDef := by
    simpa [conjTranspose_conjTranspose] using hS.conjTranspose_mul_mul_same
      (mulVec_injective_iff_isUnit.mpr (isUnit_conjTranspose' (isUnit_nonsing_inv_iff.mpr hQ)))
  simpa [conjTranspose_inv_cfcSqrt (1 + X)] using hS1.conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr (isUnit_nonsing_inv_iff.mpr (isUnit_cfcSqrt_of_posDef hX)))

/-- The unitary similarity factor `U = (1 + X)¹/² Qᴴ P⁻¹/²` (`P = Q (1 + X) Qᴴ`) relating
`P⁻¹/² S P⁻¹/²` and `precondCongruence Q X S`. -/
def precondUnitary (Q X : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  CFC.sqrt (1 + X) * Qᴴ * (CFC.sqrt (precondFromFactor Q X))⁻¹

theorem precondUnitary_def (Q X : Matrix n n 𝕜) :
    precondUnitary Q X = CFC.sqrt (1 + X) * Qᴴ * (CFC.sqrt (precondFromFactor Q X))⁻¹ := by
  rw [precondUnitary]

@[simp]
theorem precondUnitary_apply (Q X : Matrix n n 𝕜) (i j : n) :
    precondUnitary Q X i j =
      (CFC.sqrt (1 + X) * Qᴴ * (CFC.sqrt (precondFromFactor Q X))⁻¹) i j := by
  rw [precondUnitary_def]

/-- `precondUnitary Q X` belongs to `unitaryGroup n 𝕜` whenever `IsUnit Q` and `X.PosSemidef`. -/
theorem precondUnitary_mem_unitaryGroup {Q X : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hX : X.PosSemidef) : precondUnitary Q X ∈ unitaryGroup n 𝕜 := by
  let P := precondFromFactor Q X
  have hX1 : (1 + X).PosDef := posDef_one_add_of_posSemidef hX
  have hP : P.PosDef := precondFromFactor_posDef hQ hX
  let C := CFC.sqrt (1 + X)
  let R := CFC.sqrt P
  have hCd := (isUnit_iff_isUnit_det C).mp (isUnit_cfcSqrt_of_posDef hX1)
  have hQd := (isUnit_iff_isUnit_det Q).mp hQ
  have hQhd := (isUnit_iff_isUnit_det Qᴴ).mp (isUnit_conjTranspose' hQ)
  have hmul : precondUnitary Q X * (precondUnitary Q X)ᴴ = 1 := by
    rw [precondUnitary_def, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 + X))).isHermitian.eq,
      conjTranspose_inv_cfcSqrt]
    calc C * Qᴴ * R⁻¹ * (R⁻¹ * (Q * C))
        = C * Qᴴ * (R⁻¹ * R⁻¹) * Q * C := by dsimp only [C, R, P]; simp only [Matrix.mul_assoc]
      _ = C * Qᴴ * (Q⁻¹ᴴ * (1 + X)⁻¹ * Q⁻¹) * Q * C := by
          rw [inv_cfcSqrt_mul_inv_cfcSqrt hP, precondFromFactor_inv' hQ hX1.isUnit]
      _ = C * (Qᴴ * Qᴴ⁻¹) * (C⁻¹ * C⁻¹) * (Q⁻¹ * Q) * C := by
          rw [← inv_cfcSqrt_mul_inv_cfcSqrt hX1, conjTranspose_nonsing_inv]
          dsimp only [C]; simp only [Matrix.mul_assoc]
      _ = (C * C⁻¹) * (C⁻¹ * C) := by
          rw [mul_nonsing_inv Qᴴ hQhd, Matrix.mul_one, nonsing_inv_mul Q hQd, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv C hCd, nonsing_inv_mul C hCd, Matrix.mul_one]
  exact ⟨_root_.mul_eq_one_comm.mp hmul, hmul⟩

/-- `precondUnitary Q X` conjugates `(CFC.sqrt (precondFromFactor Q X))⁻¹ * S * (CFC.sqrt ...)⁻¹`
to `precondCongruence Q X S`. -/
theorem precondUnitary_conj_sqrt_inv_mul {Q X : Matrix n n 𝕜} (S : Matrix n n 𝕜) (hQ : IsUnit Q)
    (hX : X.PosSemidef) :
    let U := precondUnitary Q X
    let R := CFC.sqrt (precondFromFactor Q X)
    U * (R⁻¹ * S * R⁻¹) * Uᴴ = precondCongruence Q X S := by
  intro U R
  let P := precondFromFactor Q X
  let C := CFC.sqrt (1 + X)
  have hX1 : (1 + X).PosDef := posDef_one_add_of_posSemidef hX
  have hP : P.PosDef := precondFromFactor_posDef hQ hX
  have hCd := (isUnit_iff_isUnit_det C).mp (isUnit_cfcSqrt_of_posDef hX1)
  have hQd := (isUnit_iff_isUnit_det Q).mp hQ
  have hQhd := (isUnit_iff_isUnit_det Qᴴ).mp (isUnit_conjTranspose' hQ)
  have hleft : C * Qᴴ * (R⁻¹ * R⁻¹) = C⁻¹ * Q⁻¹ := by
    rw [inv_cfcSqrt_mul_inv_cfcSqrt hP, precondFromFactor_inv' hQ hX1.isUnit,
      ← inv_cfcSqrt_mul_inv_cfcSqrt hX1]
    calc C * Qᴴ * (Q⁻¹ᴴ * (C⁻¹ * C⁻¹) * Q⁻¹)
        = C * (Qᴴ * Qᴴ⁻¹) * (C⁻¹ * C⁻¹) * Q⁻¹ := by
          rw [conjTranspose_nonsing_inv]; simp only [Matrix.mul_assoc]
      _ = (C * C⁻¹) * C⁻¹ * Q⁻¹ := by
          rw [mul_nonsing_inv Qᴴ hQhd, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = C⁻¹ * Q⁻¹ := by rw [mul_nonsing_inv C hCd, Matrix.one_mul]
  have hright : (R⁻¹ * R⁻¹) * Q * C = Q⁻¹ᴴ * C⁻¹ := by
    rw [inv_cfcSqrt_mul_inv_cfcSqrt hP, precondFromFactor_inv' hQ hX1.isUnit,
      ← inv_cfcSqrt_mul_inv_cfcSqrt hX1]
    calc (Q⁻¹ᴴ * (C⁻¹ * C⁻¹) * Q⁻¹) * Q * C
        = Q⁻¹ᴴ * (C⁻¹ * C⁻¹) * (Q⁻¹ * Q) * C := by simp only [Matrix.mul_assoc]
      _ = Q⁻¹ᴴ * C⁻¹ * (C⁻¹ * C) := by
          rw [nonsing_inv_mul Q hQd, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q⁻¹ᴴ * C⁻¹ := by rw [nonsing_inv_mul C hCd, Matrix.mul_one]
  calc U * (R⁻¹ * S * R⁻¹) * Uᴴ
      = (C * Qᴴ * (R⁻¹ * R⁻¹)) * S * ((R⁻¹ * R⁻¹) * Q * C) := by
        dsimp only [U]
        rw [precondUnitary_def, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 + X))).isHermitian.eq,
          conjTranspose_inv_cfcSqrt]
        dsimp only [C, R]
        simp only [Matrix.mul_assoc]
    _ = (C⁻¹ * Q⁻¹) * S * (Q⁻¹ᴴ * C⁻¹) := by rw [hleft, hright]
    _ = precondCongruence Q X S := by
        rw [precondCongruence_def]; dsimp only [C]; simp only [Matrix.mul_assoc]

/-- The Hermitian matrices `(CFC.sqrt (precondFromFactor Q X))⁻¹ * S * (CFC.sqrt ...)⁻¹` and
`precondCongruence Q X S` share the same sorted eigenvalues `eigenvalues₀`. -/
theorem eigenvalues₀_sqrt_inv_mul_eq_precondCongruence {Q X S : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hX : X.PosSemidef)
    (hR : ((CFC.sqrt (precondFromFactor Q X))⁻¹ * S *
      (CFC.sqrt (precondFromFactor Q X))⁻¹).IsHermitian)
    (hC : (precondCongruence Q X S).IsHermitian) (i : Fin (Fintype.card n)) :
    hR.eigenvalues₀ i = hC.eigenvalues₀ i := by
  let U := precondUnitary Q X
  let R := CFC.sqrt (precondFromFactor Q X)
  have hU : U ∈ unitaryGroup n 𝕜 := precondUnitary_mem_unitaryGroup hQ hX
  have hchar : (precondCongruence Q X S).charpoly = (R⁻¹ * S * R⁻¹).charpoly := by
    rw [← precondUnitary_conj_sqrt_inv_mul S hQ hX, Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, show Uᴴ * U = 1 from Unitary.star_mul_self_of_mem hU, Matrix.one_mul]
  have hlist : List.ofFn hC.eigenvalues₀ = List.ofFn hR.eigenvalues₀ := by
    rw [← hC.sort_roots_charpoly_eq_eigenvalues₀, ← hR.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  exact congrArg (fun f : Fin (Fintype.card n) → ℝ ↦ f i) (List.ofFn_injective hlist).symm

/-- Exact equality of `ℓ₂` condition numbers:
`cond2 ((CFC.sqrt (precondFromFactor Q X))⁻¹ * S * (CFC.sqrt (precondFromFactor Q X))⁻¹) =
  cond2 (precondCongruence Q X S)`. -/
theorem cond2_sqrt_inv_mul_eq_precondCongruence {Q X S : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hX : X.PosSemidef) :
    cond2 ((CFC.sqrt (precondFromFactor Q X))⁻¹ * S *
        (CFC.sqrt (precondFromFactor Q X))⁻¹) =
      cond2 (precondCongruence Q X S) := by
  have hU := precondUnitary_mem_unitaryGroup hQ hX
  rw [← precondUnitary_conj_sqrt_inv_mul S hQ hX, cond2_def, cond2_def]
  exact (Matrix.l2CondNumber_unitary_mul_mul _ hU (Unitary.star_mem hU)).symm

/-- Similarity lower bound (`preconditioning.tex:422`):
`cond2 (precondCongruence Q X S) ≤ cond2 ((precondFromFactor Q X)⁻¹ * S)` for invertible `Q`,
positive semidefinite `X`, and positive definite `S`. -/
theorem cond2_precondCongruence_le_cond2_inv_mul {Q X S : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hX : X.PosSemidef) (hS : S.PosDef) :
    cond2 (precondCongruence Q X S) ≤ cond2 ((precondFromFactor Q X)⁻¹ * S) := by
  open scoped Matrix.Norms.L2Operator in
  by_cases hne : Nonempty n
  · let M := precondCongruence Q X S
    let A := (precondFromFactor Q X)⁻¹ * S
    have hX1 : (1 + X).PosDef := posDef_one_add_of_posSemidef hX
    have hM : M.PosDef := precondCongruence_posDef hQ hX1 hS
    obtain ⟨hW_unit, hA_eq⟩ := precondFromFactor_inv_mul_eq_conj' (S := S) hQ hX1
    have hWd := (isUnit_iff_isUnit_det _).mp hW_unit
    have hA_unit : IsUnit A := by
      change IsUnit ((precondFromFactor Q X)⁻¹ * S)
      rw [hA_eq]
      have hM' : (precondCongruence Q X S).PosDef := hM
      exact ((isUnit_nonsing_inv_iff.mpr hW_unit).mul hM'.isUnit).mul hW_unit
    have hAd := (isUnit_iff_isUnit_det A).mp hA_unit
    have heig_bound (i : Fin (Fintype.card n)) :
        hM.isHermitian.eigenvalues₀ i ≤ ‖A‖ ∧ (hM.isHermitian.eigenvalues₀ i)⁻¹ ≤ ‖A⁻¹‖ := by
      let bM := (isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian).eigenvectorBasis
        finrank_euclideanSpace
      let v := bM i
      have hv_norm : ‖v‖ = 1 := bM.orthonormal.1 i
      let μ := hM.isHermitian.eigenvalues₀ i
      have hμ_pos : 0 < μ := eigenvalues₀_pos_of_posDef' hM i
      have hMv : M *ᵥ v.ofLp = (μ : 𝕜) • v.ofLp := by
        have h1 := congrArg WithLp.ofLp
          (isHermitian_toEuclideanLin_apply_eigenvalues₀' hM.isHermitian i)
        rw [WithLp.ofLp_smul] at h1
        exact h1
      let x : n → 𝕜 := (CFC.sqrt (1 + X) * Qᴴ)⁻¹ *ᵥ v.ofLp
      let xVec : EuclideanSpace 𝕜 n := WithLp.toLp 2 x
      have hxVec_ne : xVec ≠ 0 := fun h0 ↦ by
        have hx0 : x = 0 := congrArg WithLp.ofLp h0
        have hv0 : v.ofLp = 0 := (mulVec_injective_iff_isUnit.mpr
          (isUnit_nonsing_inv_iff.mpr hW_unit)) (by simpa [x, mulVec_zero] using hx0)
        have : ‖v‖ = 0 := norm_eq_zero.mpr (WithLp.ofLp_injective 2 hv0)
        linarith
      have hnorm_pos : 0 < ‖xVec‖ := norm_pos_iff.mpr hxVec_ne
      have hAx : A *ᵥ x = (μ : 𝕜) • x := by
        dsimp only [A, x]
        rw [hA_eq, mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hWd, Matrix.mul_one,
          ← mulVec_mulVec]
        change (CFC.sqrt (1 + X) * Qᴴ)⁻¹ *ᵥ (M *ᵥ v.ofLp) =
          (μ : 𝕜) • ((CFC.sqrt (1 + X) * Qᴴ)⁻¹ *ᵥ v.ofLp)
        rw [hMv, mulVec_smul]
      have hAinvx : A⁻¹ *ᵥ x = ((μ⁻¹ : ℝ) : 𝕜) • x := by
        have h1 := congrArg (A⁻¹ *ᵥ ·) hAx
        rw [mulVec_mulVec, nonsing_inv_mul A hAd, one_mulVec, mulVec_smul] at h1
        have h2 := congrArg (((μ : 𝕜)⁻¹) • ·) h1.symm
        rw [smul_smul, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr hμ_pos.ne'), one_smul] at h2
        rw [RCLike.ofReal_inv]
        exact h2
      have hle1 : μ * ‖xVec‖ ≤ ‖A‖ * ‖xVec‖ := by
        have hAx_lin : (EuclideanSpace.equiv n 𝕜).symm (A *ᵥ xVec.ofLp) = (μ : 𝕜) • xVec :=
          WithLp.ofLp_injective 2 hAx
        have hop := A.l2_opNorm_mulVec xVec
        rwa [hAx_lin, norm_smul, RCLike.norm_ofReal, abs_of_pos hμ_pos] at hop
      have hle2 : μ⁻¹ * ‖xVec‖ ≤ ‖A⁻¹‖ * ‖xVec‖ := by
        have hAinvx_lin :
            (EuclideanSpace.equiv n 𝕜).symm (A⁻¹ *ᵥ xVec.ofLp) = ((μ⁻¹ : ℝ) : 𝕜) • xVec :=
          WithLp.ofLp_injective 2 hAinvx
        have hop := A⁻¹.l2_opNorm_mulVec xVec
        rwa [hAinvx_lin, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hμ_pos)] at hop
      exact ⟨le_of_mul_le_mul_right hle1 hnorm_pos, le_of_mul_le_mul_right hle2 hnorm_pos⟩
    let i0 : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
    let ilast : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    have h0 := (heig_bound i0).1
    have hlast := (heig_bound ilast).2
    rw [cond2_eq_div_eigenvalues₀' hM, div_eq_mul_inv, cond2_def, l2CondNumber_def]
    exact mul_le_mul h0 hlast (inv_nonneg.mpr (eigenvalues₀_pos_of_posDef' hM ilast).le)
      (norm_nonneg A)
  · have _ : IsEmpty n := not_nonempty_iff.mp hne
    have hzero (T : Matrix n n 𝕜) : cond2 T = 0 := by
      have hT : T = 0 := Subsingleton.elim T 0
      rw [hT, cond2_def, Matrix.l2CondNumber_zero]
    rw [hzero, hzero]

end UnitarySimilarity

/-! ### 2. Theorem 2 and Full-Rank `G` Bounds (`preconditioning.tex:415-470`) -/

section ConditionNumberBounds

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma norm_sq_cfcSqrt_one_add {X : Matrix n n 𝕜} (hX : X.PosSemidef)
    (v : EuclideanSpace 𝕜 n) :
    ‖(CFC.sqrt (1 + X)).toEuclideanLin v‖ ^ 2 =
      ‖v‖ ^ 2 + RCLike.re ⟪v, X.toEuclideanLin v⟫_𝕜 := by
  let C := CFC.sqrt (1 + X)
  have hX1 : (1 + X).PosDef := posDef_one_add_of_posSemidef hX
  have hCC : C * C = 1 + X := CFC.sqrt_mul_sqrt_self (1 + X) hX1.posSemidef.nonneg
  have hinner : ((‖C.toEuclideanLin v‖ ^ 2 : ℝ) : 𝕜) =
      ((‖v‖ ^ 2 : ℝ) : 𝕜) + ⟪v, X.toEuclideanLin v⟫_𝕜 := by
    simp only [RCLike.ofReal_pow]
    rw [← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v,
      ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 + X))).isHermitian.eq,
      ← toEuclideanLin_mul_apply', hCC, map_add, LinearMap.add_apply, toEuclideanLin_one_apply',
      inner_add_right]
  have hre := congrArg RCLike.re hinner
  simpa only [RCLike.ofReal_re, map_add] using hre

private lemma re_inner_precondCongruence_cfcSqrt {Q B X : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hX : X.PosSemidef) (v : EuclideanSpace 𝕜 n) :
    let C := CFC.sqrt (1 + X)
    RCLike.re ⟪C.toEuclideanLin v,
        (precondCongruence Q X (Q * Qᴴ + B)).toEuclideanLin (C.toEuclideanLin v)⟫_𝕜 =
      ‖v‖ ^ 2 + RCLike.re ⟪v, (scaledMat Q B).toEuclideanLin v⟫_𝕜 := by
  intro C
  let hX1 := posDef_one_add_of_posSemidef hX
  have hC := isUnit_cfcSqrt_of_posDef hX1
  have hCd := (isUnit_iff_isUnit_det C).mp hC
  have hCinvC : C⁻¹.toEuclideanLin (C.toEuclideanLin v) = v := by
    rw [← toEuclideanLin_mul_apply', nonsing_inv_mul C hCd, toEuclideanLin_one_apply']
  have hM : (precondCongruence Q X (Q * Qᴴ + B)).toEuclideanLin (C.toEuclideanLin v) =
      C⁻¹.toEuclideanLin ((1 + scaledMat Q B).toEuclideanLin v) := by
    rw [precondCongruence_def, one_add_scaledMat_eq hQ, toEuclideanLin_mul_apply',
      toEuclideanLin_mul_apply', hCinvC]
  have hinner : ⟪C.toEuclideanLin v, C⁻¹.toEuclideanLin ((1 + scaledMat Q B).toEuclideanLin v)⟫_𝕜 =
      ⟪v, (1 + scaledMat Q B).toEuclideanLin v⟫_𝕜 := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_inv_cfcSqrt, hCinvC]
  rw [hM, hinner, map_add, LinearMap.add_apply, toEuclideanLin_one_apply', inner_add_right,
    map_add, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Dimension-counting lower bound for `thm:kappa2_minimisation` (`preconditioning.tex:433-437`):
when `r < Fintype.card n` and `X.rank ≤ r`,
`1 + λ_r(G) ≤ λ₀(precondCongruence Q X (Q * Qᴴ + B))`. -/
theorem eigenvalues₀_zero_precondCongruence_ge [Nonempty n] {Q B X : Matrix n n 𝕜}
    (hQ : IsUnit Q) (hB : B.PosSemidef) (hX : X.PosSemidef) {r : ℕ} (hXr : X.rank ≤ r)
    (hr : r < Fintype.card n) :
    1 + (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ ⟨r, hr⟩ ≤
      (precondCongruence_posDef hQ (posDef_one_add_of_posSemidef hX)
        (posDef_mul_conjTranspose_add_of_isUnit hQ hB)).isHermitian.eigenvalues₀
          ⟨0, Fintype.card_pos⟩ := by
  let G := scaledMat Q B
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  let hsymG := isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian
  let bG := hsymG.eigenvectorBasis finrank_euclideanSpace
  let V := bG.spanIndices ↑(Finset.Iic (⟨r, hr⟩ : Fin (Fintype.card n)))
  let K := LinearMap.ker X.toEuclideanLin
  have hVdim : Module.finrank 𝕜 V = r + 1 := by
    rw [bG.finrank_spanIndices, Fin.card_Iic]
  have hKdim : Fintype.card n - r ≤ Module.finrank 𝕜 K := by
    have hnull := LinearMap.finrank_range_add_finrank_ker X.toEuclideanLin
    rw [finrank_euclideanSpace, ← Matrix.rank_eq_finrank_range_toEuclideanLin] at hnull
    dsimp only [K]; omega
  have hinf : V ⊓ K ≠ ⊥ := Submodule.inf_ne_bot_of_finrank_lt (by
    rw [finrank_euclideanSpace]; omega)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hzV, hzK⟩ := Submodule.mem_inf.mp hz
  have hznorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  let y : EuclideanSpace 𝕜 n := ((‖z‖⁻¹ : ℝ) : 𝕜) • z
  have hyV : y ∈ V := V.smul_mem _ hzV
  have hyK : y ∈ K := K.smul_mem _ hzK
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hznorm]
  have hXy : X.toEuclideanLin y = 0 := LinearMap.mem_ker.mp hyK
  have hyG : hG.isHermitian.eigenvalues₀ ⟨r, hr⟩ ≤ RCLike.re ⟪y, G.toEuclideanLin y⟫_𝕜 := by
    have hle := hsymG.le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace
      (fun i hi ↦ hG.isHermitian.eigenvalues₀_antitone (by simpa using hi)) hyV
    rw [hy_norm, one_pow, mul_one, inner_re_symm (𝕜 := 𝕜) (G.toEuclideanLin y) y] at hle
    exact hle
  let w : EuclideanSpace 𝕜 n := (CFC.sqrt (1 + X)).toEuclideanLin y
  have hw_norm : ‖w‖ ^ 2 = 1 := by
    rw [norm_sq_cfcSqrt_one_add hX y, hXy, inner_zero_right, map_zero, add_zero, hy_norm, one_pow]
  let hM := precondCongruence_posDef hQ (posDef_one_add_of_posSemidef hX)
    (posDef_mul_conjTranspose_add_of_isUnit hQ hB)
  have hupper := re_inner_le_eigenvalues₀_zero_mul_sq hM.isHermitian w
  rw [hw_norm, mul_one, re_inner_precondCongruence_cfcSqrt hQ hX y, hy_norm, one_pow] at hupper
  linarith

/-- Universal lower bound on the smallest eigenvalue of `precondCongruence Q X (Q * Qᴴ + B)`
(`preconditioning.tex:462`): `λ_{n-1}(precondCongruence Q X S) ≤ 1 + λ_{n-1}(G)`. -/
theorem eigenvalues₀_last_precondCongruence_le [Nonempty n] {Q B X : Matrix n n 𝕜}
    (hQ : IsUnit Q) (hB : B.PosSemidef) (hX : X.PosSemidef) :
    (precondCongruence_posDef hQ (posDef_one_add_of_posSemidef hX)
      (posDef_mul_conjTranspose_add_of_isUnit hQ hB)).isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤
      1 + (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
  let G := scaledMat Q B
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  let ilast : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  let bG := (isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian).eigenvectorBasis
    finrank_euclideanSpace
  let v := bG ilast
  have hv_norm : ‖v‖ = 1 := bG.orthonormal.1 ilast
  have hvG : RCLike.re ⟪v, G.toEuclideanLin v⟫_𝕜 = hG.isHermitian.eigenvalues₀ ilast := by
    rw [isHermitian_toEuclideanLin_apply_eigenvalues₀' hG.isHermitian ilast, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hv_norm, RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re]
  let w := (CFC.sqrt (1 + X)).toEuclideanLin v
  have hw_ge : 1 ≤ ‖w‖ ^ 2 := by
    have hXnn : 0 ≤ RCLike.re ⟪v, X.toEuclideanLin v⟫_𝕜 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, toLpLin_apply]
      exact hX.re_dotProduct_nonneg v.ofLp
    rw [norm_sq_cfcSqrt_one_add hX v, hv_norm, one_pow]; linarith
  let hM := precondCongruence_posDef hQ (posDef_one_add_of_posSemidef hX)
    (posDef_mul_conjTranspose_add_of_isUnit hQ hB)
  have hMnn : 0 ≤ hM.isHermitian.eigenvalues₀ ilast :=
    (eigenvalues₀_pos_of_posDef' hM ilast).le
  have hlow := eigenvalues₀_last_mul_sq_le_re_inner hM.isHermitian w
  rw [re_inner_precondCongruence_cfcSqrt hQ hX v, hv_norm, one_pow, hvG] at hlow
  calc hM.isHermitian.eigenvalues₀ ilast
      = hM.isHermitian.eigenvalues₀ ilast * 1 := (mul_one _).symm
    _ ≤ hM.isHermitian.eigenvalues₀ ilast * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hw_ge hMnn
    _ ≤ 1 + hG.isHermitian.eigenvalues₀ ilast := hlow

/-- When `B.rank < Fintype.card n` (`G` is singular), `λ_{n-1}(precondCongruence Q X S) ≤ 1`
(`preconditioning.tex:445`). -/
theorem eigenvalues₀_last_precondCongruence_le_one [Nonempty n] {Q B X : Matrix n n 𝕜}
    (hQ : IsUnit Q) (hB : B.PosSemidef) (hX : X.PosSemidef)
    (hrank : B.rank < Fintype.card n) :
    (precondCongruence_posDef hQ (posDef_one_add_of_posSemidef hX)
      (posDef_mul_conjTranspose_add_of_isUnit hQ hB)).isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤ 1 := by
  have hG := posSemidef_scaledMat Q hB
  have hGrank : (scaledMat Q B).rank ≤ Fintype.card n - 1 := by
    rw [rank_scaledMat_eq' hQ]; omega
  have h0 : hG.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = 0 :=
    Matrix.PosSemidef.eigenvalues₀_eq_zero_of_rank_le hG hGrank _ le_rfl
  simpa only [h0, add_zero] using eigenvalues₀_last_precondCongruence_le hQ hB hX

/-- Condition-number lower bound when `B.rank < Fintype.card n` (`preconditioning.tex:449`):
`1 + λ_r(G) ≤ cond2 (precondCongruence Q X (Q * Qᴴ + B))` (or `1` when `Fintype.card n ≤ r`). -/
theorem cond2_precondCongruence_ge_of_rank_lt_card [Nonempty n] {Q B X : Matrix n n 𝕜}
    (hQ : IsUnit Q) (hB : B.PosSemidef) (hX : X.PosSemidef) {r : ℕ} (hXr : X.rank ≤ r)
    (hrank : B.rank < Fintype.card n) :
    1 + (if h : r < Fintype.card n then
        (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ ⟨r, h⟩ else 0) ≤
      cond2 (precondCongruence Q X (Q * Qᴴ + B)) := by
  let hM := precondCongruence_posDef hQ (posDef_one_add_of_posSemidef hX)
    (posDef_mul_conjTranspose_add_of_isUnit hQ hB)
  split_ifs with hr
  · rw [cond2_eq_div_eigenvalues₀' hM]
    have hnum := eigenvalues₀_zero_precondCongruence_ge hQ hB hX hXr hr
    have hden := eigenvalues₀_last_precondCongruence_le_one hQ hB hX hrank
    have hden_pos : 0 < hM.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ :=
      eigenvalues₀_pos_of_posDef' hM _
    have hnum_nn : 0 ≤ hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      (eigenvalues₀_pos_of_posDef' hM _).le
    refine hnum.trans ((le_div_iff₀ hden_pos).mpr ?_)
    calc hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
          hM.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
        ≤ hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * 1 :=
          mul_le_mul_of_nonneg_left hden hnum_nn
      _ = hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := mul_one _
  · rw [add_zero, cond2_def]
    exact Matrix.one_le_l2CondNumber hM.isUnit

/-- **Condition number minimality (`thm:kappa2_minimisation`, `preconditioning.tex:415-457`)**:
when `B.rank < Fintype.card n`, `(scaledMat Q B).truncatedSVD r` minimizes
`X ↦ cond2 ((CFC.sqrt (precondFromFactor Q X))⁻¹ * (Q * Qᴴ + B) *`
`(CFC.sqrt (precondFromFactor Q X))⁻¹)`
over `{X : Matrix n n 𝕜 | X.PosSemidef ∧ X.rank ≤ r}`. -/
theorem thm_kappa2_minimisation [Nonempty n] {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (hrank : B.rank < Fintype.card n) (r : ℕ) :
    IsMinOn (fun X ↦ cond2 ((CFC.sqrt (precondFromFactor Q X))⁻¹ * (Q * Qᴴ + B) *
        (CFC.sqrt (precondFromFactor Q X))⁻¹))
      {X : Matrix n n 𝕜 | X.PosSemidef ∧ X.rank ≤ r} ((scaledMat Q B).truncatedSVD r) := by
  intro X ⟨hX_psd, hX_rank⟩
  let G := scaledMat Q B
  change cond2 ((CFC.sqrt (precondFromFactor Q (G.truncatedSVD r)))⁻¹ * (Q * Qᴴ + B) *
      (CFC.sqrt (precondFromFactor Q (G.truncatedSVD r)))⁻¹) ≤
    cond2 ((CFC.sqrt (precondFromFactor Q X))⁻¹ * (Q * Qᴴ + B) *
      (CFC.sqrt (precondFromFactor Q X))⁻¹)
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  have hGr_psd : (G.truncatedSVD r).PosSemidef := posSemidef_truncatedSVD hG r
  rw [cond2_sqrt_inv_mul_eq_precondCongruence hQ hGr_psd,
    cond2_sqrt_inv_mul_eq_precondCongruence hQ hX_psd]
  let hM0 := precondCongruence_scaledPrecond_posDef hQ hB r
  rw [cond2_eq_div_eigenvalues₀' hM0]
  have hlast : hM0.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = 1 := by
    rw [precondCongruence_scaledPrecond_eigenvalues₀ hQ hB r]
    split_ifs with hlt
    · dsimp only at hlt; exact False.elim (by omega)
    · rfl
  rw [hlast, div_one, precondCongruence_scaledPrecond_eigenvalues₀ hQ hB r]
  split_ifs with hrB
  · have hr_lt : r < Fintype.card n := by omega
    have hge := cond2_precondCongruence_ge_of_rank_lt_card hQ hB hX_psd hX_rank hrank
    simpa only [hr_lt, ↓reduceDIte, Fin.val_mk, Nat.add_zero] using hge
  · let hMX := precondCongruence_posDef hQ (posDef_one_add_of_posSemidef hX_psd)
      (posDef_mul_conjTranspose_add_of_isUnit hQ hB)
    rw [cond2_def]
    exact Matrix.one_le_l2CondNumber hMX.isUnit

/-- Universal full-rank `G` condition-number lower bound (`preconditioning.tex:460-470`,
correcting the `≤` slip at line 466):
`(1 + λ_r(G)) / (1 + λ_{n-1}(G)) ≤ cond2 (precondCongruence Q X (Q * Qᴴ + B))`. -/
theorem cond2_precondCongruence_ge_fullRank [Nonempty n] {Q B X : Matrix n n 𝕜}
    (hQ : IsUnit Q) (hB : B.PosSemidef) (hX : X.PosSemidef) {r : ℕ} (hXr : X.rank ≤ r) :
    (1 + if h : r < Fintype.card n then
        (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ ⟨r, h⟩ else 0) /
      (1 + (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) ≤
      cond2 (precondCongruence Q X (Q * Qᴴ + B)) := by
  let G := scaledMat Q B
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  let hM := precondCongruence_posDef hQ (posDef_one_add_of_posSemidef hX)
    (posDef_mul_conjTranspose_add_of_isUnit hQ hB)
  let ilast : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hGlast_nn : 0 ≤ hG.isHermitian.eigenvalues₀ ilast :=
    Matrix.PosSemidef.eigenvalues₀_nonneg hG ilast
  split_ifs with hr
  · rw [cond2_eq_div_eigenvalues₀' hM]
    have hnum := eigenvalues₀_zero_precondCongruence_ge hQ hB hX hXr hr
    have hden := eigenvalues₀_last_precondCongruence_le hQ hB hX
    have hMlast_pos : 0 < hM.isHermitian.eigenvalues₀ ilast := eigenvalues₀_pos_of_posDef' hM ilast
    exact div_le_div₀ (eigenvalues₀_pos_of_posDef' hM _).le hnum hMlast_pos hden
  · rw [add_zero]
    have hle1 : 1 / (1 + hG.isHermitian.eigenvalues₀ ilast) ≤ 1 :=
      div_le_self zero_le_one (by linarith)
    rw [cond2_def]
    exact hle1.trans (Matrix.one_le_l2CondNumber hM.isUnit)

/-- Universal full-rank `G` lower bound for `P⁻¹ S` (`preconditioning.tex:460-470`):
`(1 + λ_r(G)) / (1 + λ_{n-1}(G)) ≤ cond2 ((precondFromFactor Q X)⁻¹ * (Q * Qᴴ + B))`. -/
theorem cond2_precondFromFactor_inv_mul_ge_fullRank [Nonempty n] {Q B X : Matrix n n 𝕜}
    (hQ : IsUnit Q) (hB : B.PosSemidef) (hX : X.PosSemidef) {r : ℕ} (hXr : X.rank ≤ r) :
    (1 + if h : r < Fintype.card n then
        (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ ⟨r, h⟩ else 0) /
      (1 + (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) ≤
      cond2 ((precondFromFactor Q X)⁻¹ * (Q * Qᴴ + B)) :=
  (cond2_precondCongruence_ge_fullRank hQ hB hX hXr).trans
    (cond2_precondCongruence_le_cond2_inv_mul hQ hX (posDef_mul_conjTranspose_add_of_isUnit hQ hB))

/-- **Concrete `Fin 2` counterexample refuting literal `≤` at `preconditioning.tex:466`**:
for `Q = 1`, `B = diagonal ![2, 1]`, `r = 1`, and `X = B.truncatedSVD 1`, `B` is positive
definite (full rank `2`), `X = diagonal ![2, 0]`, `cond2 ((precondFromFactor Q X)⁻¹ * (Q * Qᴴ + B))
= cond2 (precondCongruence Q X (Q * Qᴴ + B)) = 2`, whereas the right-hand bound equals `1`. -/
theorem exists_fullRank_cond2_le_counterexample :
    ∃ (Q B X : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit Q ∧ B.PosDef ∧ X.PosSemidef ∧ X.rank ≤ 1 ∧ X = B.truncatedSVD 1 ∧
        ∀ (hG : (scaledMat Q B).PosSemidef),
          let bound := (1 + hG.isHermitian.eigenvalues₀ ⟨1, by decide⟩) /
            (1 + hG.isHermitian.eigenvalues₀ ⟨1, by decide⟩)
          cond2 ((precondFromFactor Q X)⁻¹ * (Q * Qᴴ + B)) = 2 ∧
            cond2 (precondCongruence Q X (Q * Qᴴ + B)) = 2 ∧
            bound = 1 ∧
            ¬ cond2 ((precondFromFactor Q X)⁻¹ * (Q * Qᴴ + B)) ≤ bound ∧
            ¬ cond2 (precondCongruence Q X (Q * Qᴴ + B)) ≤ bound := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 1]
  let X : Matrix (Fin 2) (Fin 2) ℝ := B.truncatedSVD 1
  have hQ : IsUnit Q := isUnit_one
  have hB_pd : B.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hB_psd : B.PosSemidef := hB_pd.posSemidef
  have hB_eig : hB_psd.isHermitian.eigenvalues₀ = ![(2 : ℝ), 1] := by
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    have hanti : Antitone ![(2 : ℝ), 1] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have he : ∀ i : Fin 2, B.toEuclideanLin (e i) = ![(2 : ℝ), 1] i • e i := fun i ↦ by
      ext j
      simp only [e, B, toEuclideanLin, toLpLin_apply, mulVec_diagonal,
        EuclideanSpace.basisFun_apply, PiLp.ofLp_single, PiLp.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero]
      by_cases hji : j = i <;> simp [hji]
    exact eigenvalues₀_eq_of_orthonormalBasis' hB_psd.isHermitian e hanti he
  have hsing0 : (toEuclideanLin B).singularValues 0 = 2 := by
    have h := eigenvalues₀_posSemidef_eq_singularValues' hB_psd ⟨0, by decide⟩
    rw [hB_eig] at h; exact h.symm
  have hsing1 : (toEuclideanLin B).singularValues 1 = 1 := by
    have h := eigenvalues₀_posSemidef_eq_singularValues' hB_psd ⟨1, by decide⟩
    rw [hB_eig] at h; exact h.symm
  have hX_diag : X = diagonal ![(2 : ℝ), 0] := by
    have htol := (Matrix.truncSvdTol_eq_truncatedSVD_succ B (k := 0) (tol := 3 / 2)
      (by rw [hsing0]; norm_num) (by rw [hsing1]; norm_num)).symm
    have htol_diag := Matrix.truncSvdTol_diagonal_ofReal (𝕜 := ℝ) (d := ![(2 : ℝ), 1])
      (fun i ↦ by fin_cases i <;> norm_num) (3 / 2)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htol_diag
    rw [show X = B.truncatedSVD 1 from rfl, htol, show B = diagonal ![(2 : ℝ), 1] from rfl,
      htol_diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hP_eq : precondFromFactor Q X = diagonal ![(3 : ℝ), 1] := by
    rw [precondFromFactor_def, hX_diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q]; norm_num
  have hS_eq : Q * Qᴴ + B = diagonal ![(3 : ℝ), 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, B] <;> norm_num
  have hPinv_eq : (precondFromFactor Q X)⁻¹ = diagonal ![(1 / 3 : ℝ), 1] := by
    rw [hP_eq]; refine inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hPinvS : (precondFromFactor Q X)⁻¹ * (Q * Qᴴ + B) = diagonal ![(1 : ℝ), 2] := by
    rw [hPinv_eq, hS_eq, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcond_inv : cond2 ((precondFromFactor Q X)⁻¹ * (Q * Qᴴ + B)) = 2 := by
    open scoped Matrix.Norms.L2Operator in
    have hinv2 : (diagonal ![(1 : ℝ), 2])⁻¹ = diagonal ![(1 : ℝ), 1 / 2] := by
      refine inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hnorm1 : ‖diagonal ![(1 : ℝ), 2]‖ = 2 := by
      rw [Matrix.l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
        fin_cases i <;> simp) (by simpa using norm_le_pi_norm ![(1 : ℝ), 2] 1)
    have hnorm2 : ‖diagonal ![(1 : ℝ), 1 / 2]‖ = 1 := by
      rw [Matrix.l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
        fin_cases i <;> simp; norm_num) (by simpa using norm_le_pi_norm ![(1 : ℝ), 1 / 2] 0)
    rw [hPinvS, cond2_def, l2CondNumber_def, hinv2, hnorm1, hnorm2, mul_one]
  have hG_eq : scaledMat Q B = B := by simp [scaledMat_def, Q]
  have hcond_cong : cond2 (precondCongruence Q X (Q * Qᴴ + B)) = 2 := by
    have hX' : X = (scaledMat Q B).truncatedSVD 1 := by rw [hG_eq]
    rw [hX']
    let hM := precondCongruence_scaledPrecond_posDef hQ hB_psd 1
    let i0 : Fin (Fintype.card (Fin 2)) := ⟨0, Fintype.card_pos⟩
    let i1 : Fin (Fintype.card (Fin 2)) :=
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    rw [cond2_eq_div_eigenvalues₀' hM,
      precondCongruence_scaledPrecond_eigenvalues₀ hQ hB_psd 1 i0,
      precondCongruence_scaledPrecond_eigenvalues₀ hQ hB_psd 1 i1]
    have hBrank : B.rank = 2 := by
      rw [Matrix.rank_of_isUnit B hB_pd.isUnit]; exact Fintype.card_fin 2
    simp only [hBrank, i0, i1, Fintype.card_fin]
    split_ifs with h0 h1
    · exfalso; dsimp at h1; omega
    · simp only [Nat.add_zero]
      have hGeig : (posSemidef_scaledMat Q hB_psd).isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 1 := by
        have hcongr : (posSemidef_scaledMat Q hB_psd).isHermitian.eigenvalues₀ =
            hB_psd.isHermitian.eigenvalues₀ := by
          have h : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.IsHermitian),
              M = B → hM.eigenvalues₀ = hB_psd.isHermitian.eigenvalues₀ := by
            rintro M hM rfl; rfl
          exact h _ _ hG_eq
        rw [hcongr, hB_eig]; rfl
      rw [hGeig]; norm_num
    · exfalso; dsimp at h0; omega
    · exfalso; dsimp at h0; omega
  refine ⟨Q, B, X, hQ, hB_pd, posSemidef_truncatedSVD hB_psd 1, rank_truncatedSVD_le B 1, rfl,
    fun hG ↦ ?_⟩
  have hden : 1 + hG.isHermitian.eigenvalues₀ ⟨1, by decide⟩ ≠ 0 := by
    linarith [Matrix.PosSemidef.eigenvalues₀_nonneg hG ⟨1, by decide⟩]
  have hbound : (1 + hG.isHermitian.eigenvalues₀ ⟨1, by decide⟩) /
      (1 + hG.isHermitian.eigenvalues₀ ⟨1, by decide⟩) = 1 := div_self hden
  refine ⟨hcond_inv, hcond_cong, hbound, ?_, ?_⟩
  · rw [hcond_inv, hbound]; norm_num
  · rw [hcond_cong, hbound]; norm_num

end ConditionNumberBounds

/-! ### 3. Full-Rank Lifted Preconditioner (`eq:fullrankG`, `preconditioning.tex:473-486`) -/

section LiftedPreconditioner

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Identification of `liftedPrecond Q G V r α` with `precondFromFactor`. -/
theorem liftedPrecond_eq_precondFromFactor {r : ℕ} (Q G : Matrix n n 𝕜) (V : Matrix n (Fin r) 𝕜)
    (α : ℝ) :
    liftedPrecond Q G V r α = precondFromFactor Q (G.truncatedSVD r + (α : 𝕜) • (1 - V * Vᴴ)) := by
  rw [liftedPrecond_def, precondFromFactor_def, add_assoc]

private lemma toEuclideanLin_topEigenvectors_mul_conjTranspose (G : Matrix n n 𝕜) (r : ℕ)
    (hr : r ≤ Fintype.card n) (i : Fin (Fintype.card n)) :
    (topEigenvectors G r hr * (topEigenvectors G r hr)ᴴ).toEuclideanLin
        (rightSingularBasisCard' G i) =
      if (i : ℕ) < r then rightSingularBasisCard' G i else 0 := by
  let V := topEigenvectors G r hr
  let b := rightSingularBasisCard' G
  have hVh (j : Fin r) : (Vᴴ *ᵥ (b i).ofLp) j = ⟪b (Fin.castLE hr j), b i⟫_𝕜 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [V, b]
    rw [conjTranspose_apply, topEigenvectors_apply, rightSingularBasisCard'_apply,
      rightSingularBasisCard'_apply, mul_comm]; rfl
  apply WithLp.ofLp_injective 2
  rw [toLpLin_apply]
  by_cases hi : (i : ℕ) < r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    change (V * Vᴴ) *ᵥ (b i).ofLp = (b i).ofLp
    let j₀ : Fin r := ⟨i, hi⟩
    have hVhi : Vᴴ *ᵥ (b i).ofLp = fun j ↦ if j = j₀ then (1 : 𝕜) else 0 := by
      ext j; rw [hVh]
      by_cases hj : j = j₀
      · subst hj; have heq : Fin.castLE hr j₀ = i := Fin.ext rfl
        rw [heq, b.inner_eq_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · have hne : Fin.castLE hr j ≠ i := fun h ↦
          hj (Fin.ext (by simpa [j₀] using congrArg Fin.val h))
        rw [b.inner_eq_zero hne, ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    rw [← mulVec_mulVec, hVhi]
    ext a
    simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, V, topEigenvectors_apply, b, rightSingularBasisCard'_apply]
    rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    change (V * Vᴴ) *ᵥ (b i).ofLp = (0 : EuclideanSpace 𝕜 n).ofLp
    have hVhi : Vᴴ *ᵥ (b i).ofLp = 0 := by
      ext j; rw [hVh]
      have hne : Fin.castLE hr j ≠ i := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv; omega
      exact b.inner_eq_zero hne
    rw [← mulVec_mulVec, hVhi, mulVec_zero]; rfl

private lemma toEuclideanLin_liftedFactor_rightSingularBasisCard {G : Matrix n n 𝕜}
    (hG : G.PosSemidef) {r : ℕ} (hr : r ≤ Fintype.card n) (α : ℝ)
    (i : Fin (Fintype.card n)) :
    let V := topEigenvectors G r hr
    (G.truncatedSVD r + (α : 𝕜) • (1 - V * Vᴴ)).toEuclideanLin (rightSingularBasisCard' G i) =
      ((if (i : ℕ) < r then hG.isHermitian.eigenvalues₀ i else α : ℝ) : 𝕜) •
        rightSingularBasisCard' G i := by
  intro V
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply,
    toEuclideanLin_one_apply', toEuclideanLin_truncatedSVD_rightSingularBasisCard' hG r i,
    toEuclideanLin_topEigenvectors_mul_conjTranspose G r hr i]
  by_cases hi : (i : ℕ) < r <;> simp [hi]

private lemma toEuclideanLin_one_add_liftedFactor {G : Matrix n n 𝕜} (hG : G.PosSemidef)
    {r : ℕ} (hr : r ≤ Fintype.card n) (α : ℝ) (i : Fin (Fintype.card n)) :
    let V := topEigenvectors G r hr
    (1 + (G.truncatedSVD r + (α : 𝕜) • (1 - V * Vᴴ))).toEuclideanLin
        (rightSingularBasisCard' G i) =
      ((1 + if (i : ℕ) < r then hG.isHermitian.eigenvalues₀ i else α : ℝ) : 𝕜) •
        rightSingularBasisCard' G i := by
  intro V
  rw [map_add, LinearMap.add_apply, toEuclideanLin_one_apply',
    toEuclideanLin_liftedFactor_rightSingularBasisCard hG hr α i, RCLike.ofReal_add,
    RCLike.ofReal_one, add_smul, one_smul]

/-- For `G.PosSemidef`, `r ≤ Fintype.card n`, and `0 ≤ α`, the lifted factor
`G.truncatedSVD r + (α : 𝕜) • (1 - V * Vᴴ)` is positive semidefinite. -/
theorem posSemidef_liftedFactor {G : Matrix n n 𝕜} (hG : G.PosSemidef) {r : ℕ}
    (hr : r ≤ Fintype.card n) {α : ℝ} (hα : 0 ≤ α) :
    (G.truncatedSVD r + (α : 𝕜) •
      (1 - topEigenvectors G r hr * (topEigenvectors G r hr)ᴴ)).PosSemidef := by
  refine posSemidef_of_eigenbasis' (rightSingularBasisCard' G) (fun i ↦ ?_)
    (toEuclideanLin_liftedFactor_rightSingularBasisCard hG hr α)
  split_ifs
  · exact Matrix.PosSemidef.eigenvalues₀_nonneg hG i
  · exact hα

/-- For `G.PosSemidef`, `r ≤ Fintype.card n`, and `-1 < α`, `1 + X_lift` is positive definite. -/
theorem posDef_one_add_liftedFactor {G : Matrix n n 𝕜} (hG : G.PosSemidef) {r : ℕ}
    (hr : r ≤ Fintype.card n) {α : ℝ} (hα : -1 < α) :
    (1 + (G.truncatedSVD r + (α : 𝕜) •
      (1 - topEigenvectors G r hr * (topEigenvectors G r hr)ᴴ))).PosDef := by
  refine posDef_of_eigenbasis' (rightSingularBasisCard' G) (fun i ↦ ?_)
    (toEuclideanLin_one_add_liftedFactor hG hr α)
  split_ifs
  · linarith [Matrix.PosSemidef.eigenvalues₀_nonneg hG i]
  · linarith

/-- **Positive definiteness of `liftedPrecond` (`eq:fullrankG`, `preconditioning.tex:474`)**:
for invertible `Q`, positive semidefinite `G`, `r ≤ Fintype.card n`, and `-1 < α`,
`liftedPrecond Q G (topEigenvectors G r hr) r α` is positive definite. -/
theorem liftedPrecond_posDef {Q G : Matrix n n 𝕜} (hQ : IsUnit Q) (hG : G.PosSemidef)
    {r : ℕ} (hr : r ≤ Fintype.card n) {α : ℝ} (hα : -1 < α) :
    (liftedPrecond Q G (topEigenvectors G r hr) r α).PosDef := by
  rw [liftedPrecond_eq_precondFromFactor, precondFromFactor_def, ← star_eq_conjTranspose]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hQ).mpr
    (posDef_one_add_liftedFactor hG hr hα)

/-- Positive definiteness of the congruence representative for the lifted preconditioner. -/
theorem precondCongruence_liftedPrecond_posDef {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) {r : ℕ} (hr : r ≤ Fintype.card n) {α : ℝ} (hα : -1 < α) :
    let G := scaledMat Q B
    let V := topEigenvectors G r hr
    (precondCongruence Q (G.truncatedSVD r + (α : 𝕜) • (1 - V * Vᴴ)) (Q * Qᴴ + B)).PosDef :=
  precondCongruence_posDef hQ (posDef_one_add_liftedFactor (posSemidef_scaledMat Q hB) hr hα)
    (posDef_mul_conjTranspose_add_of_isUnit hQ hB)

private lemma filter_tail_gt_card_le {m : ℕ} {μ : Fin m → ℝ} {r : ℕ} (hr : r ≤ m) (α : ℝ) :
    (Finset.univ.filter fun i : Fin m ↦ r ≤ (i : ℕ) ∧ α < μ i).card ≤ m - r := by
  have hsub : Finset.univ.filter (fun i : Fin m ↦ r ≤ (i : ℕ) ∧ α < μ i) ⊆
      Finset.univ.filter (fun i : Fin m ↦ r ≤ (i : ℕ)) := fun _ hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (fun i : Fin m ↦ r ≤ (i : ℕ))
  simp_rw [not_le] at hsplit
  rw [Finset.card_univ, Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right hr] at hsplit
  exact (Finset.card_le_card hsub).trans (by omega)

private lemma tail_gt_iff_lt_add_card {m : ℕ} {μ : Fin m → ℝ} (hμ : Antitone μ) {r : ℕ} (α : ℝ)
    (j : Fin m) (hj : r ≤ (j : ℕ)) :
    α < μ j ↔ (j : ℕ) < r + (Finset.univ.filter fun i : Fin m ↦ r ≤ (i : ℕ) ∧ α < μ i).card := by
  let S := Finset.univ.filter fun i : Fin m ↦ r ≤ (i : ℕ) ∧ α < μ i
  change α < μ j ↔ (j : ℕ) < r + S.card
  constructor
  · intro hαj
    let T := Finset.univ.filter fun i : Fin m ↦ r ≤ (i : ℕ) ∧ (i : ℕ) ≤ j
    have hTS : T ⊆ S := fun i hi ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hi.1, hαj.trans_le (hμ (Fin.le_def.mpr hi.2))⟩
    let g : Fin ((j : ℕ) + 1 - r) → Fin m := fun t ↦ ⟨r + t, by omega⟩
    have hg_inj : Function.Injective g := fun t₁ t₂ h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp [g] at this; omega)
    have hg_mem : ∀ t, g t ∈ T := fun t ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, g]; omega
    have himg : (Finset.univ.image g).card = (j : ℕ) + 1 - r := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    have hcard : (j : ℕ) + 1 - r ≤ T.card := by
      rw [← himg]
      exact Finset.card_le_card fun x hx ↦ by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact hg_mem t
    have hle := hcard.trans (Finset.card_le_card hTS)
    omega
  · intro hjlt
    by_contra! hjle
    let T := Finset.univ.filter fun i : Fin m ↦ r ≤ (i : ℕ) ∧ (i : ℕ) < j
    have hST : S ⊆ T := fun i hi ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hi.1, ?_⟩
      by_contra! hji
      linarith [hμ (Fin.le_def.mpr hji)]
    have hT_le : T.card ≤ (j : ℕ) - r := by
      let g : {i : Fin m // i ∈ T} → Fin ((j : ℕ) - r) := fun x ↦
        ⟨(x.1 : ℕ) - r, by
          have hx := x.2; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega⟩
      have hg_inj : Function.Injective g := fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ h ↦ by
        have hv : (i₁ : ℕ) - r = (i₂ : ℕ) - r := congrArg Fin.val h
        have hi₁' : r ≤ (i₁ : ℕ) := ((Finset.mem_filter.mp hi₁).2).1
        have hi₂' : r ≤ (i₂ : ℕ) := ((Finset.mem_filter.mp hi₂).2).1
        exact Subtype.ext (Fin.ext (by dsimp; omega))
      calc T.card = Fintype.card {i : Fin m // i ∈ T} := (Fintype.card_coe T).symm
        _ ≤ Fintype.card (Fin ((j : ℕ) - r)) := Fintype.card_le_of_injective g hg_inj
        _ = (j : ℕ) - r := Fintype.card_fin _
    have hle := (Finset.card_le_card hST).trans hT_le
    omega

private lemma precondCongruence_liftedFactor_toEuclideanLin {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) {r : ℕ} (hr : r ≤ Fintype.card n) {α : ℝ} (hα : -1 < α)
    (i : Fin (Fintype.card n)) :
    let G := scaledMat Q B
    let hG := posSemidef_scaledMat Q hB
    let V := topEigenvectors G r hr
    let X := G.truncatedSVD r + (α : 𝕜) • (1 - V * Vᴴ)
    let μ := hG.isHermitian.eigenvalues₀
    (precondCongruence Q X (Q * Qᴴ + B)).toEuclideanLin (rightSingularBasisCard' G i) =
      (((if (i : ℕ) < r then 1 else (1 + μ i) / (1 + α) : ℝ) : 𝕜)) •
        rightSingularBasisCard' G i := by
  intro G hG V X μ
  let b := rightSingularBasisCard' G
  let ν : Fin (Fintype.card n) → ℝ := fun j ↦ if (j : ℕ) < r then μ j else α
  have hX1 : (1 + X).PosDef := posDef_one_add_liftedFactor hG hr hα
  have hν_pos (j : Fin (Fintype.card n)) : 0 < 1 + ν j := by
    dsimp [ν]; split_ifs
    · linarith [Matrix.PosSemidef.eigenvalues₀_nonneg hG j]
    · linarith
  have hbSqrt (j : Fin (Fintype.card n)) :
      (CFC.sqrt (1 + X)).toEuclideanLin (b j) = (Real.sqrt (1 + ν j) : 𝕜) • b j := by
    rw [Matrix.cfc_sqrt_eq_cfc_real_sqrt hX1.posSemidef]
    exact hX1.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.sqrt
      (toEuclideanLin_one_add_liftedFactor hG hr α j)
  have hbCinv : (CFC.sqrt (1 + X))⁻¹.toEuclideanLin (b i) =
      ((Real.sqrt (1 + ν i))⁻¹ : 𝕜) • b i := by
    let C := CFC.sqrt (1 + X)
    have hCd := (isUnit_iff_isUnit_det C).mp (isUnit_cfcSqrt_of_posDef hX1)
    have h1 : (C⁻¹ * C).toEuclideanLin (b i) = b i := by
      rw [nonsing_inv_mul C hCd, toEuclideanLin_one_apply']
    rw [toEuclideanLin_mul_apply', hbSqrt i, map_smul] at h1
    have hne : (Real.sqrt (1 + ν i) : 𝕜) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (hν_pos i)).ne'
    calc C⁻¹.toEuclideanLin (b i)
        = ((Real.sqrt (1 + ν i) : 𝕜)⁻¹ * (Real.sqrt (1 + ν i) : 𝕜)) • C⁻¹.toEuclideanLin (b i) :=
          by rw [inv_mul_cancel₀ hne, one_smul]
      _ = (Real.sqrt (1 + ν i) : 𝕜)⁻¹ • ((Real.sqrt (1 + ν i) : 𝕜) • C⁻¹.toEuclideanLin (b i)) :=
          by rw [smul_smul]
      _ = ((Real.sqrt (1 + ν i))⁻¹ : 𝕜) • b i := by rw [h1]
  have hb1G : (1 + G).toEuclideanLin (b i) = ((1 + μ i : ℝ) : 𝕜) • b i := by
    rw [map_add, LinearMap.add_apply, toEuclideanLin_one_apply',
      toEuclideanLin_rightSingularBasisCard' hG i, RCLike.ofReal_add, RCLike.ofReal_one,
      add_smul, one_smul]
  rw [precondCongruence_def, one_add_scaledMat_eq hQ, toEuclideanLin_mul_apply',
    toEuclideanLin_mul_apply', hbCinv, map_smul, hb1G, smul_smul, map_smul, hbCinv, smul_smul,
    ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
  congr 2
  have hsq : Real.sqrt (1 + ν i) * Real.sqrt (1 + ν i) = 1 + ν i :=
    Real.mul_self_sqrt (hν_pos i).le
  have hdiv : (Real.sqrt (1 + ν i))⁻¹ * (1 + μ i) * (Real.sqrt (1 + ν i))⁻¹ =
      (1 + μ i) / (1 + ν i) := by
    calc (Real.sqrt (1 + ν i))⁻¹ * (1 + μ i) * (Real.sqrt (1 + ν i))⁻¹
        = (1 + μ i) / (Real.sqrt (1 + ν i) * Real.sqrt (1 + ν i)) := by ring
      _ = (1 + μ i) / (1 + ν i) := by rw [hsq]
  rw [hdiv]
  dsimp only [ν]
  split_ifs with hi
  · exact div_self (by linarith [Matrix.PosSemidef.eigenvalues₀_nonneg hG i])
  · rfl

/-- **Exact sorted spectrum of the lifted preconditioned matrix (`eq:fullrankG`)**:
with `k₁ = #{i | r ≤ i ∧ α < μ i}`, the sorted eigenvalues of
`precondCongruence Q (G_r + α (I - V Vᴴ)) (Q Qᴴ + B)` are `(1 + μ_{r+k}) / (1 + α)` for
`k < k₁`, `1` for `k₁ ≤ k < r + k₁`, and `(1 + μ_k) / (1 + α)` for `r + k₁ ≤ k`. -/
theorem precondCongruence_liftedPrecond_eigenvalues₀ {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) {r : ℕ} (hr : r ≤ Fintype.card n) {α : ℝ} (hα : -1 < α)
    (k : Fin (Fintype.card n)) :
    let μ := (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀
    let k₁ := (Finset.univ.filter fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ) ∧ α < μ i).card
    (precondCongruence_liftedPrecond_posDef hQ hB hr hα).isHermitian.eigenvalues₀ k =
      if h1 : (k : ℕ) < k₁ then
        (1 + μ ⟨r + k, by
          have hsub :
              Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ) ∧ α < μ i) ⊆
                Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ)) := fun _ hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
          have hsplit := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (Fintype.card n)))) (fun i ↦ r ≤ (i : ℕ))
          simp_rw [not_le] at hsplit
          rw [Finset.card_univ, Fintype.card_fin, Fin.card_filter_val_lt,
            min_eq_right hr] at hsplit
          have hk₁_le : k₁ ≤ Fintype.card n - r := (Finset.card_le_card hsub).trans (by omega)
          omega⟩) / (1 + α)
      else if (k : ℕ) < r + k₁ then 1
      else (1 + μ k) / (1 + α) := by
  intro μ k₁
  let G := scaledMat Q B
  let V := topEigenvectors G r hr
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  have hμ_anti : Antitone μ := hG.isHermitian.eigenvalues₀_antitone
  have hk₁_le : k₁ ≤ Fintype.card n - r := filter_tail_gt_card_le hr α
  have h1α_pos : 0 < 1 + α := by linarith
  let f : Fin (Fintype.card n) → Fin (Fintype.card n) := fun j ↦
    if hj1 : (j : ℕ) < k₁ then ⟨r + j, by omega⟩
    else if hj2 : (j : ℕ) < r + k₁ then ⟨(j : ℕ) - k₁, by omega⟩
    else j
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    have hv : (f j₁ : ℕ) = (f j₂ : ℕ) := congrArg Fin.val h
    dsimp only [f] at hv
    split_ifs at hv <;> (try dsimp only at hv) <;> exact Fin.ext (by omega)
  let σ : Fin (Fintype.card n) ≃ Fin (Fintype.card n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  let target : Fin (Fintype.card n) → ℝ := fun j ↦
    if h1 : (j : ℕ) < k₁ then (1 + μ ⟨r + j, by omega⟩) / (1 + α)
    else if (j : ℕ) < r + k₁ then 1
    else (1 + μ j) / (1 + α)
  have hanti : Antitone target := fun a b hab ↦ by
    have hab_nat : (a : ℕ) ≤ (b : ℕ) := Fin.le_def.mp hab
    dsimp only [target]
    split_ifs with hb1 ha1 ha2 ha1 ha2 ha2
    · refine div_le_div_of_nonneg_right ?_ h1α_pos.le
      have hle : (⟨r + a, by omega⟩ : Fin (Fintype.card n)) ≤ ⟨r + b, by omega⟩ :=
        Fin.mk_le_mk.mpr (by omega)
      linarith [hμ_anti hle]
    · omega
    · omega
    · have hlt := (tail_gt_iff_lt_add_card hμ_anti α ⟨r + a, by omega⟩
        (Nat.le_add_right r a)).mpr (by dsimp; omega)
      exact (one_le_div h1α_pos).mpr (by linarith)
    · exact le_rfl
    · omega
    · refine div_le_div_of_nonneg_right ?_ h1α_pos.le
      have hle : (⟨r + a, by omega⟩ : Fin (Fintype.card n)) ≤ b := Fin.mk_le_mk.mpr (by omega)
      linarith [hμ_anti hle]
    · have hnot : ¬ α < μ b := by
        rw [tail_gt_iff_lt_add_card hμ_anti (r := r) α b (by omega)]; omega
      exact (div_le_one h1α_pos).mpr (by linarith [not_lt.mp hnot])
    · refine div_le_div_of_nonneg_right ?_ h1α_pos.le
      linarith [hμ_anti hab]
  let b := rightSingularBasisCard' G
  have hb_target : ∀ j,
      (precondCongruence Q (G.truncatedSVD r + (α : 𝕜) • (1 - V * Vᴴ))
          (Q * Qᴴ + B)).toEuclideanLin ((b.reindex σ.symm) j) =
        (target j : 𝕜) • (b.reindex σ.symm) j := fun j ↦ by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm,
      precondCongruence_liftedFactor_toEuclideanLin hQ hB hr hα (σ j)]
    congr 2
    rw [show σ j = f j from rfl]
    by_cases hj1 : (j : ℕ) < k₁
    · simp only [f, target, hj1, ↓reduceDIte, Fin.val_mk,
        show ¬ r + (j : ℕ) < r by omega, ↓reduceIte]; rfl
    · by_cases hj2 : (j : ℕ) < r + k₁
      · simp only [f, target, hj1, hj2, ↓reduceDIte, Fin.val_mk,
          show (j : ℕ) - k₁ < r by omega, ↓reduceIte]
      · simp only [f, target, hj1, hj2, ↓reduceDIte, show ¬ (j : ℕ) < r by omega, ↓reduceIte]; rfl
  have heq := eigenvalues₀_eq_of_orthonormalBasis'
    (precondCongruence_liftedPrecond_posDef hQ hB hr hα).isHermitian (b.reindex σ.symm)
    hanti hb_target
  have hres := congrFun heq k
  dsimp only [target] at hres
  exact hres

/-- **Optimal `ℓ₂` conditioning of the lifted preconditioner (`eq:fullrankG`,
`preconditioning.tex:473-480`)**: when `r < Fintype.card n` and `λ_{n-1}(G) ≤ α ≤ λ_r(G)`,
`liftedPrecond Q G V r α` achieves condition number `(1 + λ_r(G)) / (1 + λ_{n-1}(G))`, matching
the universal lower bound `cond2_precondCongruence_ge_fullRank`. -/
theorem cond2_liftedPrecond_eq [Nonempty n] {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) {r : ℕ} (hr_lt : r < Fintype.card n) (hr : r ≤ Fintype.card n)
    {α : ℝ}
    (hα_lo : (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤ α)
    (hα_hi : α ≤ (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ ⟨r, hr_lt⟩) :
    let G := scaledMat Q B
    let V := topEigenvectors G r hr
    let P := liftedPrecond Q G V r α
    cond2 ((CFC.sqrt P)⁻¹ * (Q * Qᴴ + B) * (CFC.sqrt P)⁻¹) =
      (1 + (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ ⟨r, hr_lt⟩) /
        (1 + (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) := by
  intro G V P
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  let μ := hG.isHermitian.eigenvalues₀
  let ilast : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hα_nn : 0 ≤ α := (Matrix.PosSemidef.eigenvalues₀_nonneg hG ilast).trans hα_lo
  have hα : -1 < α := by linarith
  have h1α_pos : 0 < 1 + α := by linarith
  let X := G.truncatedSVD r + (α : 𝕜) • (1 - V * Vᴴ)
  have hX_psd : X.PosSemidef := posSemidef_liftedFactor hG hr hα_nn
  have hP_eq : P = precondFromFactor Q X := liftedPrecond_eq_precondFromFactor Q G V α
  rw [hP_eq, cond2_sqrt_inv_mul_eq_precondCongruence hQ hX_psd]
  let hM := precondCongruence_liftedPrecond_posDef hQ hB hr hα
  rw [cond2_eq_div_eigenvalues₀' hM]
  let k₁ := (Finset.univ.filter fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ) ∧ α < μ i).card
  have hk₁_le : k₁ ≤ Fintype.card n - r := filter_tail_gt_card_le hr α
  have h0_eq :
      hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (1 + μ ⟨r, hr_lt⟩) / (1 + α) := by
    have hα_eq_of_k1 : ¬ (0 : ℕ) < k₁ → α = μ ⟨r, hr_lt⟩ := fun h1 ↦ by
      have hk₁_0 : k₁ = 0 := Nat.eq_zero_of_not_pos h1
      refine le_antisymm hα_hi ?_
      by_contra! hgt
      have hlt := (tail_gt_iff_lt_add_card hG.isHermitian.eigenvalues₀_antitone (r := r) α
        ⟨r, hr_lt⟩ le_rfl).mp hgt
      change r < r + k₁ at hlt; omega
    rw [precondCongruence_liftedPrecond_eigenvalues₀ hQ hB hr hα ⟨0, Fintype.card_pos⟩]
    change (if h1 : 0 < k₁ then (1 + μ ⟨r + 0, _⟩) / (1 + α)
      else if 0 < r + k₁ then 1 else (1 + μ ⟨0, Fintype.card_pos⟩) / (1 + α)) = _
    split_ifs with h1 h2
    · simp only [Nat.add_zero]
    · rw [hα_eq_of_k1 h1,
        div_self (by linarith [Matrix.PosSemidef.eigenvalues₀_nonneg hG ⟨r, hr_lt⟩])]
    · have hk₁_0 : k₁ = 0 := Nat.eq_zero_of_not_pos h1
      have hr0 : r = 0 := by omega
      have hr_eq : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)) = ⟨r, hr_lt⟩ := Fin.ext hr0.symm
      rw [← hr_eq, hα_eq_of_k1 h1, hr_eq]
  have hlast_eq : hM.isHermitian.eigenvalues₀ ilast = (1 + μ ilast) / (1 + α) := by
    have hnot : ¬ (ilast : ℕ) < r + k₁ := fun hlt ↦ by
      have hlt' : α < μ ilast :=
        (tail_gt_iff_lt_add_card hG.isHermitian.eigenvalues₀_antitone (r := r) α ilast (by
          dsimp [ilast]; omega)).mpr hlt
      exact hlt'.not_ge hα_lo
    have h1_not : ¬ (ilast : ℕ) < k₁ := fun h ↦ hnot (lt_of_lt_of_le h (Nat.le_add_left k₁ r))
    rw [precondCongruence_liftedPrecond_eigenvalues₀ hQ hB hr hα ilast]
    change (if h1 : (ilast : ℕ) < k₁ then _ else if (ilast : ℕ) < r + k₁ then 1 else _) = _
    simp only [h1_not, hnot, ↓reduceDIte, ↓reduceIte]; dsimp only [μ]
  rw [h0_eq, hlast_eq]
  field_simp [h1α_pos.ne']; dsimp only [μ, ilast]

private lemma charpoly_liftedPrecond_inv_mul_eq {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) {r : ℕ} (hr : r ≤ Fintype.card n) {α : ℝ} (hα : -1 < α) :
    let G := scaledMat Q B
    let V := topEigenvectors G r hr
    ((liftedPrecond Q G V r α)⁻¹ * (Q * Qᴴ + B)).charpoly =
      (precondCongruence Q (G.truncatedSVD r + (α : 𝕜) • (1 - V * Vᴴ)) (Q * Qᴴ + B)).charpoly := by
  intro G V
  let X := G.truncatedSVD r + (α : 𝕜) • (1 - V * Vᴴ)
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  have hX1 : (1 + X).PosDef := posDef_one_add_liftedFactor hG hr hα
  let C := CFC.sqrt (1 + X)
  have hCd := (isUnit_iff_isUnit_det C).mp (isUnit_cfcSqrt_of_posDef hX1)
  have hQd := (isUnit_iff_isUnit_det Q).mp hQ
  have hQhd := (isUnit_iff_isUnit_det Qᴴ).mp (isUnit_conjTranspose' hQ)
  rw [liftedPrecond_eq_precondFromFactor, precondFromFactor_inv' hQ hX1.isUnit,
    precondCongruence_def, one_add_scaledMat_eq hQ, add_eq_precondFromFactor_scaledMat hQ,
    precondFromFactor_def]
  calc ((Q⁻¹ᴴ * (1 + X)⁻¹ * Q⁻¹) * (Q * (1 + G) * Qᴴ)).charpoly
      = ((Q⁻¹ᴴ * ((1 + X)⁻¹ * (Q⁻¹ * Q) * (1 + G))) * Qᴴ).charpoly := by
          simp only [Matrix.mul_assoc]
    _ = (Qᴴ * (Q⁻¹ᴴ * ((1 + X)⁻¹ * (1 + G)))).charpoly := by
          rw [nonsing_inv_mul Q hQd, Matrix.mul_one, charpoly_mul_comm]
    _ = ((1 + X)⁻¹ * (1 + G)).charpoly := by
          rw [← Matrix.mul_assoc, conjTranspose_nonsing_inv, mul_nonsing_inv Qᴴ hQhd,
            Matrix.one_mul]
    _ = (C⁻¹ * (1 + G) * C⁻¹).charpoly := by
          rw [← inv_cfcSqrt_mul_inv_cfcSqrt hX1, Matrix.mul_assoc, charpoly_mul_comm]

/-- **Eigenvalue `1` multiplicity for `liftedPrecond` (`preconditioning.tex:482-484`)**:
for any `-1 < α`, the multiplicity of `1` as a root of
`((liftedPrecond Q G V r α)⁻¹ * (Q * Qᴴ + B)).charpoly` equals
`r + #{i | r ≤ i ∧ μ i = α}`. -/
theorem roots_count_one_charpoly_liftedPrecond_inv_mul {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) {r : ℕ} (hr : r ≤ Fintype.card n) {α : ℝ} (hα : -1 < α) :
    let G := scaledMat Q B
    let V := topEigenvectors G r hr
    let μ := (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀
    Multiset.count (1 : 𝕜) (((liftedPrecond Q G V r α)⁻¹ * (Q * Qᴴ + B)).charpoly.roots) =
      r + (Finset.univ.filter fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ) ∧ μ i = α).card := by
  intro G V μ
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  have hμ_anti : Antitone μ := (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀_antitone
  let hM := precondCongruence_liftedPrecond_posDef hQ hB hr hα
  rw [charpoly_liftedPrecond_inv_mul_eq hQ hB hr hα, hM.isHermitian.roots_charpoly_eq_eigenvalues₀,
    Multiset.count_map]
  let k₁ := (Finset.univ.filter fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ) ∧ α < μ i).card
  have hk₁_le : k₁ ≤ Fintype.card n - r := filter_tail_gt_card_le hr α
  have h1α_pos : 0 < 1 + α := by linarith
  have hfilt :
      (Finset.univ.val.filter fun k : Fin (Fintype.card n) ↦
        (1 : 𝕜) = (RCLike.ofReal ∘ hM.isHermitian.eigenvalues₀) k) =
      (Finset.univ.filter fun k : Fin (Fintype.card n) ↦
        (k₁ ≤ (k : ℕ) ∧ (k : ℕ) < r + k₁) ∨ (r ≤ (k : ℕ) ∧ μ k = α)).val := by
    rw [Finset.filter_val]; congr 1; funext k
    simp only [Function.comp_apply, eq_iff_iff]
    rw [← RCLike.ofReal_one, RCLike.ofReal_inj,
      precondCongruence_liftedPrecond_eigenvalues₀ hQ hB hr hα k]
    change (1 = if h1 : (k : ℕ) < k₁ then (1 + μ ⟨r + ↑k, _⟩) / (1 + α)
      else if (k : ℕ) < r + k₁ then 1 else (1 + μ k) / (1 + α)) ↔ _
    split_ifs with h1 h2
    · have hgt : α < μ ⟨r + k, by omega⟩ :=
        (tail_gt_iff_lt_add_card hμ_anti (r := r) α ⟨r + k, by omega⟩
          (Nat.le_add_right r k)).mpr (by dsimp; omega)
      have hne1 : 1 ≠ (1 + μ ⟨r + k, by omega⟩) / (1 + α) :=
        ((one_lt_div h1α_pos).mpr (by linarith)).ne
      exact ⟨fun h ↦ absurd h hne1, fun h ↦ by
        rcases h with ⟨hk1, _⟩ | ⟨hrk, hμk⟩
        · omega
        · have hlt := (tail_gt_iff_lt_add_card hμ_anti (r := r) α k hrk).mpr (by omega)
          linarith⟩
    · exact ⟨fun _ ↦ Or.inl ⟨not_lt.mp h1, h2⟩, fun _ ↦ rfl⟩
    · have hge : r ≤ (k : ℕ) := by omega
      have heq : (1 = (1 + μ k) / (1 + α)) ↔ μ k = α := by
        rw [eq_comm, div_eq_one_iff_eq h1α_pos.ne']
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [heq]
      exact ⟨fun h ↦ Or.inr ⟨hge, h⟩, fun h ↦ by
        rcases h with ⟨_, hk2⟩ | ⟨_, hμk⟩
        · exact absurd hk2 h2
        · exact hμk⟩
  rw [hfilt, ← Finset.card_def]
  let A := Finset.univ.filter fun k : Fin (Fintype.card n) ↦ k₁ ≤ (k : ℕ) ∧ (k : ℕ) < r + k₁
  let Bset := Finset.univ.filter fun k : Fin (Fintype.card n) ↦ r ≤ (k : ℕ) ∧ μ k = α
  have hAB : Finset.univ.filter
      (fun k : Fin (Fintype.card n) ↦
        (k₁ ≤ (k : ℕ) ∧ (k : ℕ) < r + k₁) ∨ (r ≤ (k : ℕ) ∧ μ k = α)) = A ∪ Bset := by
    ext k; simp [A, Bset]
  have hdisj : Disjoint A Bset := Finset.disjoint_filter.mpr fun k _ ⟨_, hk2⟩ ⟨hrk, hμk⟩ ↦ by
    have hlt := (tail_gt_iff_lt_add_card hμ_anti (r := r) α k hrk).mpr (by omega)
    linarith
  have hA_card : A.card = r := by
    let g : Fin r → Fin (Fintype.card n) := fun t ↦ ⟨k₁ + t, by omega⟩
    have hg_inj : Function.Injective g := fun t₁ t₂ h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp [g] at hv; omega)
    have hA_eq : A = Finset.univ.image g := by
      ext k; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨hk1, hk2⟩ ↦ ⟨⟨(k : ℕ) - k₁, by omega⟩, Fin.ext (by dsimp [g]; omega)⟩,
        fun ⟨t, h⟩ ↦ h ▸ ⟨Nat.le_add_right k₁ t, by dsimp [g]; omega⟩⟩
    rw [hA_eq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  rw [hAB, Finset.card_union_of_disjoint hdisj, hA_card]

/-- When `α` matches a unique tail eigenvalue `μ i₀` (`r ≤ i₀`), the lifted preconditioner
increases the eigenvalue `1` multiplicity from `r` to `r + 1` (`preconditioning.tex:482-484`). -/
theorem roots_count_one_charpoly_liftedPrecond_inv_mul_eq_add_one {Q B : Matrix n n 𝕜}
    (hQ : IsUnit Q) (hB : B.PosSemidef) {r : ℕ} (hr : r ≤ Fintype.card n) {α : ℝ}
    (i₀ : Fin (Fintype.card n)) (hi₀ : r ≤ (i₀ : ℕ))
    (hμ₀ : (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ i₀ = α)
    (huniq : ∀ j : Fin (Fintype.card n), r ≤ (j : ℕ) →
      (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ j = α → j = i₀) :
    let G := scaledMat Q B
    let V := topEigenvectors G r hr
    Multiset.count (1 : 𝕜) (((liftedPrecond Q G V r α)⁻¹ * (Q * Qᴴ + B)).charpoly.roots) =
      r + 1 := by
  intro G V; dsimp only [G, V]
  have hα : -1 < α := by
    linarith [Matrix.PosSemidef.eigenvalues₀_nonneg (posSemidef_scaledMat Q hB) i₀]
  rw [roots_count_one_charpoly_liftedPrecond_inv_mul hQ hB hr hα]
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card n) ↦
      r ≤ (i : ℕ) ∧ (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ i = α) = {i₀} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hj, hμj⟩ ↦ huniq j hj hμj, fun h ↦ h ▸ ⟨hi₀, hμ₀⟩⟩
  rw [hfilt, Finset.card_singleton]

end LiftedPreconditioner

end Papers.arxiv_2304_12162

end
