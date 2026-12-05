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
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import Mathlib.Analysis.Matrix.PosDef

/-!
# Spectral Properties, Low-Rank Conditioning, Diagonal Example, and Woodbury Identity

Formalization of Section 1.2 and Section 2 of Andreas Bock and Martin S. Andersen,
*Preconditioner Design via the Bregman Divergence* (`arXiv:2304.12162`):

1. **Matrix cones and spectral condition number** (`introduction.tex:107-120`).
2. **Positive semidefinite truncated SVD properties** (positivity, commutativity, sorted
   eigenvalues, and equivariance under positive scaling and unitary conjugation).
3. **Inverses, Rayleigh quotients, and Lemma 1** (`preconditioning.tex:6-32`).
4. **Section 2 `6 × 6` diagonal example (`B`, `B^{rev}`)** (`preconditioning.tex:44-137`),
   including exact `truncatedSVD`, sorted eigenvalues, strict/equality comparison, and a
   refutation of the literal strict inequality at `preconditioning.tex:113`.
5. **Corollary 1 (`cor:scaled_equals_nonscaled`, `preconditioning.tex:139-147`)**: equality
   `scaledPrecond Q B r = nonscaledPrecond ((α : 𝕜) • 1) B r` under a spectral-gap
   uniqueness condition `hk` (`Q * Qᴴ = (α : 𝕜) • 1`), together with the `Fin 2` unitary
   counterexample `cor1_counterexample_unitary` refuting the literal gap-free claim for
   general `Q`, plus `Q = (Real.sqrt α : 𝕜) • 1` (with canonical `Matrix.truncSvdTol`
   equivariance on tied singular values) and unconditional `Q = 1` specializations.
6. **Woodbury identity (`eq:woodbury`, `preconditioning.tex:500-507`)**: matrix inversion
   formula `(1 + F * Fᴴ)⁻¹ = 1 - F * (1 + Fᴴ * F)⁻¹ * Fᴴ` and application to
   `(scaledPrecond Q B r)⁻¹`.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2304_12162

/-! ### 1. Matrix Cones and Spectral Condition Number (`introduction.tex:107-120`) -/

section ConesAndConditionNumber

theorem posDefSet_subset_posSemidefSet {n 𝕜 : Type*} [RCLike 𝕜] :
    posDefSet n 𝕜 ⊆ posSemidefSet n 𝕜 := fun _ hA ↦
  mem_posSemidefSet_iff.mpr (mem_posDefSet_iff.mp hA).posSemidef

theorem posSemidefSet_subset_hermitianSet {n 𝕜 : Type*} [RCLike 𝕜] :
    posSemidefSet n 𝕜 ⊆ hermitianSet n 𝕜 := fun _ hA ↦
  mem_hermitianSet_iff.mpr (mem_posSemidefSet_iff.mp hA).isHermitian

/-- Inside `selfAdjoint (Matrix n n 𝕜)`, the positive definite cone is the topological interior
of the positive semidefinite cone (`introduction.tex:107-110`). -/
theorem coe_selfAdjoint_posDef_eq_interior {n 𝕜 : Type*} [Finite n] [RCLike 𝕜] :
    {A : selfAdjoint (Matrix n n 𝕜) | (A : Matrix n n 𝕜).PosDef} =
      interior {A : selfAdjoint (Matrix n n 𝕜) | (A : Matrix n n 𝕜).PosSemidef} := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  refine le_antisymm
    (interior_maximal (fun _ hA ↦ hA.posSemidef) Matrix.isOpen_setOfPred_posDef_selfAdjoint)
    fun A hA ↦ ?_
  have hAH : (A : Matrix n n 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.prop
  let f : ℝ → selfAdjoint (Matrix n n 𝕜) := fun t ↦
    ⟨(A : Matrix n n 𝕜) - (t : 𝕜) • 1, by rw [selfAdjoint.mem_iff, star_sub, star_smul, star_one,
      A.prop.star_eq, RCLike.star_def, RCLike.conj_ofReal]⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp <| (by dsimp only [f]; fun_prop :
    Continuous f).continuousAt.preimage_mem_nhds
      ((Subtype.ext (by simp [f]) : f 0 = A).symm ▸ mem_interior_iff_mem_nhds.mp hA)
  have hpsd : ((f (δ / 2) : selfAdjoint (Matrix n n 𝕜)) : Matrix n n 𝕜).PosSemidef := hδ <| by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]; linarith
  refine PosDef.of_dotProduct_mulVec_pos hAH fun x hx ↦
    RCLike.pos_iff.mpr ⟨?_, hAH.im_star_dotProduct_mulVec_self x⟩
  have hquad := hpsd.re_dotProduct_nonneg x; dsimp only [f] at hquad
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    map_sub, ← RCLike.real_smul_eq_coe_smul, RCLike.smul_re, sub_nonneg] at hquad
  exact lt_of_lt_of_le (mul_pos (half_pos hδ_pos)
    (by simpa using (PosDef.one (n := n) (R := 𝕜)).re_dotProduct_pos hx)) hquad

theorem mem_posDefSet_selfAdjoint_eq_interior {n 𝕜 : Type*} [Finite n] [RCLike 𝕜] :
    {A : selfAdjoint (Matrix n n 𝕜) | (A : Matrix n n 𝕜) ∈ posDefSet n 𝕜} =
      interior {A : selfAdjoint (Matrix n n 𝕜) | (A : Matrix n n 𝕜) ∈ posSemidefSet n 𝕜} := by
  simpa only [mem_posDefSet_iff, mem_posSemidefSet_iff] using
    (coe_selfAdjoint_posDef_eq_interior (n := n) (𝕜 := 𝕜))

private lemma eigenvalues₀_pos_of_posDef {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {H : Matrix n n 𝕜} (hH : H.PosDef) (i : Fin (Fintype.card n)) :
    0 < hH.isHermitian.eigenvalues₀ i := by
  rw [← hH.isHermitian.eigenvalues_apply_equivOfCardEq i]; exact hH.eigenvalues_pos _

private lemma isHermitian_toEuclideanLin_apply_eigenvalues₀ {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    (i : Fin (Fintype.card n)) :
    H.toEuclideanLin
        ((isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace i) =
      (hH.eigenvalues₀ i : 𝕜) •
        (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace i := by
  rw [IsHermitian.eigenvalues₀]
  exact (isSymmetric_toEuclideanLin_iff.mpr hH).apply_eigenvectorBasis finrank_euclideanSpace i

/-- The sorted eigenvalues of `H⁻¹` for positive definite `H` are the reversed reciprocals. -/
theorem eigenvalues₀_inv_of_posDef {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {H : Matrix n n 𝕜} (hH : H.PosDef) (i : Fin (Fintype.card n)) :
    hH.inv.isHermitian.eigenvalues₀ i = (hH.isHermitian.eigenvalues₀ i.rev)⁻¹ := by
  let w := ((isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian).eigenvectorBasis
    finrank_euclideanSpace).reindex Fin.revPerm
  have hdet : IsUnit H.det := (isUnit_iff_isUnit_det H).mp hH.isUnit
  have hw : ∀ j : Fin (Fintype.card n),
      H⁻¹.toEuclideanLin (w j) = (((hH.isHermitian.eigenvalues₀ j.rev)⁻¹ : ℝ) : 𝕜) • w j := by
    intro j
    have h1 := congrArg H⁻¹.toEuclideanLin (by
      simpa [w, OrthonormalBasis.reindex_apply, Fin.revPerm_symm] using
        isHermitian_toEuclideanLin_apply_eigenvalues₀ hH.isHermitian j.rev :
      H.toEuclideanLin (w j) = (hH.isHermitian.eigenvalues₀ j.rev : 𝕜) • w j)
    rw [show H⁻¹.toEuclideanLin (H.toEuclideanLin (w j)) = w j from WithLp.ofLp_injective 2
      (by simp [toLpLin_apply, mulVec_mulVec, nonsing_inv_mul H hdet]), map_smul] at h1
    have h2 := congrArg (((hH.isHermitian.eigenvalues₀ j.rev : 𝕜)⁻¹) • ·) h1.symm
    rw [smul_smul, inv_mul_cancel₀
      (RCLike.ofReal_ne_zero.mpr (eigenvalues₀_pos_of_posDef hH j.rev).ne'), one_smul] at h2
    rwa [RCLike.ofReal_inv]
  exact congrFun
    ((isSymmetric_toEuclideanLin_iff.mpr hH.inv.isHermitian).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace w (fun a _ hab ↦ inv_anti₀ (eigenvalues₀_pos_of_posDef hH a.rev)
        (hH.isHermitian.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hab))) hw) i

/-- For positive semidefinite `B`, `eigenvalues₀` equals `(toEuclideanLin B).singularValues`. -/
theorem posSemidef_eigenvalues₀_eq_singularValues {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {B : Matrix n n 𝕜} (hB : B.PosSemidef) (i : Fin (Fintype.card n)) :
    hB.isHermitian.eigenvalues₀ i = (toEuclideanLin B).singularValues i := by
  let w := (isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian).eigenvectorBasis
    finrank_euclideanSpace
  have hw : ∀ j : Fin (Fintype.card n),
      (LinearMap.adjoint (toEuclideanLin B) ∘ₗ toEuclideanLin B) (w j) =
        ((hB.isHermitian.eigenvalues₀ j ^ 2 : ℝ) : 𝕜) • w j := fun j ↦ by
    have hj := isHermitian_toEuclideanLin_apply_eigenvalues₀ hB.isHermitian j
    rw [LinearMap.comp_apply, show LinearMap.adjoint (toEuclideanLin B) = toEuclideanLin B from
      by rw [← toEuclideanLin_conjTranspose_eq_adjoint, hB.isHermitian.eq],
      hj, map_smul, hj, smul_smul, ← sq, ← RCLike.ofReal_pow]
  exact (sq_eq_sq₀ (hB.eigenvalues₀_nonneg i) ((toEuclideanLin B).singularValues_nonneg i)).mp
    ((toEuclideanLin B).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis w (fun _ b hab ↦
      pow_le_pow_left₀ (hB.eigenvalues₀_nonneg b) (hB.isHermitian.eigenvalues₀_antitone hab) 2)
      hw i).symm

/-- For any nonsingular matrix `A` on a nonempty finite index type,
`κ₂(A) = σ₀(A) / σ_{n-1}(A)` (`introduction.tex:112-120`). -/
theorem cond2_eq_div_singularValues {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) :
    cond2 A = (toEuclideanLin A).singularValues 0 /
      (toEuclideanLin A).singularValues (Fintype.card n - 1) := by
  open scoped Matrix.Norms.L2Operator in
  have hnormA : ‖A‖ = (toEuclideanLin A).singularValues 0 := by
    simpa [Matrix.truncatedSVD_zero] using Matrix.l2_opNorm_sub_truncatedSVD A 0
  have hAA : (A * Aᴴ).PosDef := by
    simpa [Matrix.mul_one] using PosDef.one.conjTranspose_mul_mul_same
      (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det Aᴴ).mpr <| by
        rw [det_conjTranspose]; exact IsUnit.map (starRingEnd 𝕜) ((isUnit_iff_isUnit_det A).mp hA)))
  have hlast : Fintype.card n - 1 < Fintype.card n := Nat.sub_lt Fintype.card_pos one_pos
  have hAA_eig : hAA.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, hlast⟩ =
      (toEuclideanLin A).singularValues (Fintype.card n - 1) ^ 2 := by
    rw [IsHermitian.eigenvalues₀, ← LinearMap.IsSymmetric.eigenvalues_congr
      (by rw [← toEuclideanLin_conjTranspose_eq_adjoint, toLpLin_mul_same] :
        toEuclideanLin A ∘ₗ LinearMap.adjoint (toEuclideanLin A) = toEuclideanLin (A * Aᴴ))
      (toEuclideanLin A).isSymmetric_self_comp_adjoint
      (isSymmetric_toEuclideanLin_iff.mpr hAA.isHermitian) finrank_euclideanSpace]
    exact ((toEuclideanLin A).sq_singularValues_eq_eigenvalues_self_comp_adjoint
      finrank_euclideanSpace hlast).symm
  have hnorm_inv : ‖A⁻¹‖ = ((toEuclideanLin A).singularValues (Fintype.card n - 1))⁻¹ := by
    refine (sq_eq_sq₀ (norm_nonneg _)
      (inv_nonneg.mpr ((toEuclideanLin A).singularValues_nonneg _))).mp ?_
    rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_nonsing_inv,
      ← Matrix.mul_inv_rev, hAA.inv.posSemidef.l2_opNorm_eq_eigenvalues₀_zero,
      eigenvalues₀_inv_of_posDef hAA,
      show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)).rev = ⟨Fintype.card n - 1, hlast⟩ from
        Fin.ext (by simp), hAA_eig, inv_pow]
  rw [cond2_def, l2CondNumber_def, hnormA, hnorm_inv, div_eq_mul_inv]

/-- For a positive definite matrix `P` on a nonempty index type,
`κ₂(P) = λ₀(P) / λ_{n-1}(P)` (`introduction.tex:112-120`). -/
theorem cond2_eq_div_eigenvalues₀ {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [RCLike 𝕜] {P : Matrix n n 𝕜} (hP : P.PosDef) :
    cond2 P = hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
      hP.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
  rw [cond2_eq_div_singularValues hP.isUnit,
    ← posSemidef_eigenvalues₀_eq_singularValues hP.posSemidef ⟨0, Fintype.card_pos⟩,
    ← posSemidef_eigenvalues₀_eq_singularValues hP.posSemidef
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩]

end ConesAndConditionNumber

/-! ### 2. Positive Semidefinite Truncated SVD Properties -/

section PSDTruncatedSVD

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For a positive semidefinite matrix `B`, the right singular vectors of `B` are eigenvectors
of `B` with eigenvalues equal to its singular values. -/
theorem toEuclideanLin_rightSingularBasis_of_posSemidef {B : Matrix n n 𝕜} (hB : B.PosSemidef)
    (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
    B.toEuclideanLin (B.toEuclideanLin.rightSingularBasis i) =
      ((B.toEuclideanLin.singularValues i : ℝ) : 𝕜) • B.toEuclideanLin.rightSingularBasis i := by
  let L := B.toEuclideanLin; let v := L.rightSingularBasis; let σ := L.singularValues i
  rcases (L.singularValues_nonneg i).eq_or_lt with hσ0 | hσpos
  · rw [norm_eq_zero.mp ((L.norm_apply_rightSingularBasis i).trans hσ0.symm), ← hσ0,
      RCLike.ofReal_zero, zero_smul]
  · have hsq : L (L (v i)) = ((σ ^ 2 : ℝ) : 𝕜) • v i := by
      simpa [LinearMap.comp_apply, show LinearMap.adjoint L = L from
        by rw [← toEuclideanLin_conjTranspose_eq_adjoint, hB.isHermitian.eq]] using
        L.adjoint_comp_self_rightSingularBasis i
    let y : EuclideanSpace 𝕜 n := L (v i) - (σ : 𝕜) • v i
    have hy_eq : L y + (σ : 𝕜) • y = 0 := by
      dsimp only [y]; rw [map_sub, map_smul, smul_sub, hsq, smul_smul, ← RCLike.ofReal_mul, ← sq]
      abel
    have hre_nn : 0 ≤ RCLike.re ⟪y, L y⟫_𝕜 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, toLpLin_apply]
      exact hB.re_dotProduct_nonneg y.ofLp
    have hre_sum : RCLike.re ⟪y, L y⟫_𝕜 + σ * ‖y‖ ^ 2 = 0 := by
      have h0 : RCLike.re ⟪y, L y + (σ : 𝕜) • y⟫_𝕜 = 0 := by rw [hy_eq, inner_zero_right, map_zero]
      rwa [inner_add_right, inner_smul_right, map_add, RCLike.mul_re, RCLike.ofReal_re,
        RCLike.ofReal_im, zero_mul, sub_zero, inner_self_eq_norm_sq] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖y‖])))

private lemma toEuclideanLin_truncatedSVD_rightSingularBasis {B : Matrix n n 𝕜}
    (hB : B.PosSemidef) (k : ℕ) (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
    (B.truncatedSVD k).toEuclideanLin (B.toEuclideanLin.rightSingularBasis i) =
      ((if (i : ℕ) < k then B.toEuclideanLin.singularValues i else 0 : ℝ) : 𝕜) •
        B.toEuclideanLin.rightSingularBasis i := by
  let v := B.toEuclideanLin.rightSingularBasis; let V := v.spanIndices {j | (j : ℕ) < k}
  rw [show toEuclideanLin (B.truncatedSVD k) = B.toEuclideanLin ∘ₗ (V.starProjection : _ →ₗ[𝕜] _)
    from by rw [Matrix.truncatedSVD_def, toEuclideanLin.apply_symm_apply], LinearMap.comp_apply]
  by_cases hi : (i : ℕ) < k
  · rw [ContinuousLinearMap.coe_coe,
      Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hi),
      ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      toEuclideanLin_rightSingularBasis_of_posSemidef hB i]
  · rw [ContinuousLinearMap.coe_coe, (Submodule.starProjection_apply_eq_zero_iff V).mpr
        (v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi),
      map_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), RCLike.ofReal_zero, zero_smul]

private lemma posSemidef_of_eigenbasis {M : Matrix n n 𝕜} {m : ℕ}
    (v : OrthonormalBasis (Fin m) 𝕜 (EuclideanSpace 𝕜 n)) (μ : Fin m → ℝ)
    (hμ_nn : ∀ i, 0 ≤ μ i) (hv : ∀ i, M.toEuclideanLin (v i) = (μ i : 𝕜) • v i) :
    M.PosSemidef := by
  have hsymm : M.toEuclideanLin.IsSymmetric := fun x y ↦ by
    conv_lhs => rw [← v.sum_repr' x, ← v.sum_repr' y]
    conv_rhs => rw [← v.sum_repr' x, ← v.sum_repr' y]
    simp only [map_sum, map_smul, hv, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal, orthonormal_iff_ite.mp v.orthonormal]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [mul_one, mul_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hHerm : M.IsHermitian := isSymmetric_toEuclideanLin_iff.mp hsymm
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ RCLike.nonneg_iff.mpr
    ⟨?_, hHerm.im_star_dotProduct_mulVec_self x⟩
  let y : EuclideanSpace 𝕜 n := WithLp.toLp 2 x
  rw [show RCLike.re (star x ⬝ᵥ M *ᵥ x) = RCLike.re ⟪M.toEuclideanLin y, y⟫_𝕜 from by
      rw [hsymm y y]; simp [y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm],
    LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis M.toEuclideanLin v hv y]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ_nn i) (sq_nonneg _)

/-- The remainder `B - B.truncatedSVD k` of a positive semidefinite matrix is positive
semidefinite. -/
theorem posSemidef_sub_truncatedSVD {B : Matrix n n 𝕜} (hB : B.PosSemidef) (k : ℕ) :
    (B - B.truncatedSVD k).PosSemidef :=
  posSemidef_of_eigenbasis B.toEuclideanLin.rightSingularBasis
    (fun i ↦ if (i : ℕ) < k then 0 else B.toEuclideanLin.singularValues i)
    (fun i ↦ by split_ifs; exacts [le_rfl, B.toEuclideanLin.singularValues_nonneg i]) fun i ↦ by
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin_rightSingularBasis_of_posSemidef hB i,
        toEuclideanLin_truncatedSVD_rightSingularBasis hB k i, ← sub_smul]; split_ifs <;> simp

theorem truncatedSVD_nonneg {B : Matrix n n 𝕜} (hB : B.PosSemidef) (k : ℕ) :
    0 ≤ B.truncatedSVD k := (posSemidef_truncatedSVD hB k).nonneg

theorem truncatedSVD_le_self {B : Matrix n n 𝕜} (hB : B.PosSemidef) (k : ℕ) :
    B.truncatedSVD k ≤ B := Matrix.le_iff.mpr (posSemidef_sub_truncatedSVD hB k)

/-- A positive semidefinite matrix `B` commutes with its truncated SVD `B.truncatedSVD k`. -/
theorem commute_truncatedSVD {B : Matrix n n 𝕜} (hB : B.PosSemidef) (k : ℕ) :
    Commute B (B.truncatedSVD k) := by
  change B * B.truncatedSVD k = B.truncatedSVD k * B
  refine toEuclideanLin.injective (by
    rw [toLpLin_mul_same, toLpLin_mul_same]
    refine B.toEuclideanLin.rightSingularBasis.toBasis.ext fun i ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply,
      toEuclideanLin_truncatedSVD_rightSingularBasis hB k,
      toEuclideanLin_rightSingularBasis_of_posSemidef hB, map_smul, smul_smul, mul_comm])

/-- The sorted eigenvalues of `B.truncatedSVD k` keep the top `k` eigenvalues of `B` and zero out
the rest. -/
theorem eigenvalues₀_truncatedSVD {B : Matrix n n 𝕜} (hB : B.PosSemidef) (k : ℕ)
    (i : Fin (Fintype.card n)) :
    (posSemidef_truncatedSVD hB k).isHermitian.eigenvalues₀ i =
      if (i : ℕ) < k then hB.isHermitian.eigenvalues₀ i else 0 := by
  let v := B.toEuclideanLin.rightSingularBasis.reindex (finCongr finrank_euclideanSpace)
  let μ : Fin (Fintype.card n) → ℝ :=
    fun j ↦ if (j : ℕ) < k then B.toEuclideanLin.singularValues j else 0
  have hanti : Antitone μ := fun a b hab ↦ by
    dsimp [μ]; by_cases ha : (a : ℕ) < k <;> by_cases hb : (b : ℕ) < k
    · simp [ha, hb, B.toEuclideanLin.singularValues_antitone hab]
    · simp [ha, hb, B.toEuclideanLin.singularValues_nonneg a]
    · exact absurd (Nat.lt_of_le_of_lt (Fin.le_def.mp hab) hb) ha
    · simp [ha, hb]
  have hv : ∀ j, (B.truncatedSVD k).toEuclideanLin (v j) = (μ j : 𝕜) • v j := fun j ↦ by
    simpa [v, μ, OrthonormalBasis.reindex_apply] using
      toEuclideanLin_truncatedSVD_rightSingularBasis hB k
        ((finCongr finrank_euclideanSpace).symm j)
  have heq := (isSymmetric_toEuclideanLin_iff.mpr
    (posSemidef_truncatedSVD hB k).isHermitian).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace v hanti hv
  rw [IsHermitian.eigenvalues₀, congrFun heq i]
  dsimp [μ]; split_ifs; exacts [(posSemidef_eigenvalues₀_eq_singularValues hB i).symm, rfl]

/-- For positive semidefinite `B`, `‖B - B.truncatedSVD k‖` equals `λ_k(B)` (0-indexed) when
`k < Fintype.card n`, and `0` otherwise. -/
theorem l2_opNorm_sub_truncatedSVD_eq_eigenvalues₀ {B : Matrix n n 𝕜} (hB : B.PosSemidef)
    (k : ℕ) :
    open scoped Matrix.Norms.L2Operator in
    ‖B - B.truncatedSVD k‖ =
      if h : k < Fintype.card n then hB.isHermitian.eigenvalues₀ ⟨k, h⟩ else 0 := by
  open scoped Matrix.Norms.L2Operator in rw [Matrix.l2_opNorm_sub_truncatedSVD B k]
  split_ifs with hk
  · exact (posSemidef_eigenvalues₀_eq_singularValues hB ⟨k, hk⟩).symm
  · exact B.toEuclideanLin.singularValues_of_finrank_le
      ((finrank_euclideanSpace : Module.finrank 𝕜 _ = Fintype.card n).symm ▸ not_lt.mp hk)

theorem truncatedSVD_eq_self_of_rank_le {A : Matrix n n 𝕜} {k : ℕ} (hk : A.rank ≤ k) :
    A.truncatedSVD k = A := by
  open scoped Matrix.Norms.L2Operator in
  exact (sub_eq_zero.mp (norm_eq_zero.mp <| by
    rw [Matrix.l2_opNorm_sub_truncatedSVD A k,
      LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin (A := A)]; exact hk)).symm

private lemma truncSvdTol_smul_conj_unitary {A : Matrix n n 𝕜} {c : ℝ} (hc : 0 < c)
    (U : unitaryGroup n 𝕜) {tol : ℝ} (htol : 0 < tol) :
    ((c : 𝕜) • ((U : Matrix n n 𝕜)ᴴ * A * (U : Matrix n n 𝕜))).truncSvdTol (c * tol) =
      (c : 𝕜) • ((U : Matrix n n 𝕜)ᴴ * A.truncSvdTol tol * (U : Matrix n n 𝕜)) := by
  set Um : Matrix n n 𝕜 := (U : Matrix n n 𝕜)
  have hU1 : Um * Umᴴ = 1 := Unitary.coe_mul_star_self U
  have hU2 : Umᴴ * Um = 1 := Unitary.coe_star_mul_self U
  let B := Aᴴ * A; have hB : B.IsHermitian := isHermitian_conjTranspose_mul_self A
  have hUBU : (Umᴴ * B * Um).IsHermitian := by
    simpa [Matrix.mul_assoc] using isHermitian_conjTranspose_mul_mul Um hB
  have hgram : ((c : 𝕜) • (Umᴴ * A * Um))ᴴ * ((c : 𝕜) • (Umᴴ * A * Um)) =
      ((c ^ 2 : ℝ) : 𝕜) • (Umᴴ * B * Um) := by
    rw [conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, smul_mul_smul_comm,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← sq, ← RCLike.ofReal_pow]
    congr 1; simp only [B, Matrix.mul_assoc]; rw [← Matrix.mul_assoc Um Umᴴ, hU1, Matrix.one_mul]
  have hconj : cfc (fun s ↦ if 0 < s ∧ (max tol 0) ^ 2 ≤ s then (1 : ℝ) else 0) (Umᴴ * B * Um) =
      Umᴴ * A.truncSvdProj tol * Um := by
    rw [← Matrix.mul_one (cfc _ _), ← hU2, ← Matrix.mul_assoc, hUBU.cfc_mul_eq_mul_cfc hB
      (by rw [Matrix.mul_assoc, Matrix.mul_assoc, hU1, Matrix.mul_one]), Matrix.truncSvdProj_def]
  have hproj : ((c : 𝕜) • (Umᴴ * A * Um)).truncSvdProj (c * tol) =
      Umᴴ * A.truncSvdProj tol * Um := by
    rw [Matrix.truncSvdProj_def, hgram, ← hconj]
    let w := (isSymmetric_toEuclideanLin_iff.mpr hUBU).eigenvectorBasis finrank_euclideanSpace
    refine toEuclideanLin.injective (w.toBasis.ext fun i ↦ ?_)
    simp only [OrthonormalBasis.coe_toBasis]
    have heig : (Umᴴ * B * Um).toEuclideanLin (w i) = (hUBU.eigenvalues₀ i : 𝕜) • w i :=
      isHermitian_toEuclideanLin_apply_eigenvalues₀ hUBU i
    have heig_sc : (((c ^ 2 : ℝ) : 𝕜) • (Umᴴ * B * Um)).toEuclideanLin (w i) =
        ((c ^ 2 * hUBU.eigenvalues₀ i : ℝ) : 𝕜) • w i := by
      rw [map_smul, LinearMap.smul_apply, heig, smul_smul, RCLike.ofReal_mul]
    rw [(hUBU.smul (isSelfAdjoint_iff.mpr (by simp))).toEuclideanLin_cfc_apply_of_apply_eq_smul _
      heig_sc, hUBU.toEuclideanLin_cfc_apply_of_apply_eq_smul _ heig]
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    simp_rw [max_eq_left (mul_pos hc htol).le, max_eq_left htol.le, mul_pow,
      mul_pos_iff_of_pos_left hc2, mul_le_mul_iff_right₀ hc2]
  rw [Matrix.truncSvdTol_def, hproj, Matrix.smul_mul, Matrix.truncSvdTol_def]
  congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Um Umᴴ, hU1, Matrix.one_mul]

/-- Under positive scaling and unitary conjugation, `truncatedSVD` is equivariant whenever the
rank-`k` truncation is uniquely separated (`k = 0`, `A.rank ≤ k`, or a strict singular-value gap
`σ_k(A) < σ_{k-1}(A)`). -/
theorem truncatedSVD_smul_conj_unitary (A : Matrix n n 𝕜) {c : ℝ} (hc : 0 < c)
    (U : unitaryGroup n 𝕜) {k : ℕ}
    (hk : k = 0 ∨ A.rank ≤ k ∨
      (toEuclideanLin A).singularValues k < (toEuclideanLin A).singularValues (k - 1)) :
    ((c : 𝕜) • ((U : Matrix n n 𝕜)ᴴ * A * (U : Matrix n n 𝕜))).truncatedSVD k =
      (c : 𝕜) • ((U : Matrix n n 𝕜)ᴴ * A.truncatedSVD k * (U : Matrix n n 𝕜)) := by
  let Um : Matrix n n 𝕜 := (U : Matrix n n 𝕜)
  rcases hk with rfl | hrank | hgap
  · simp [Matrix.truncatedSVD_zero]
  · have hrank' : ((c : 𝕜) • (Umᴴ * A * Um)).rank ≤ k := by
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_iff_ne_zero.mpr (RCLike.ofReal_ne_zero.mpr hc.ne'))]
      exact (Matrix.rank_mul_le_left _ Um).trans ((Matrix.rank_mul_le_right Umᴴ A).trans hrank)
    rw [truncatedSVD_eq_self_of_rank_le hrank', truncatedSVD_eq_self_of_rank_le hrank]
  · have hkpos : 0 < k := by by_contra h0; obtain rfl := Nat.eq_zero_of_not_pos h0; simp at hgap
    set tol : ℝ := ((toEuclideanLin A).singularValues (k - 1) +
      (toEuclideanLin A).singularValues k) / 2
    have htol : 0 < tol := by dsimp [tol]; linarith [(toEuclideanLin A).singularValues_nonneg k]
    have hlo : ∀ i : ℕ, i < k → tol ≤ (toEuclideanLin A).singularValues i := fun i hi ↦ by
      have := (toEuclideanLin A).singularValues_antitone (Nat.le_pred_of_lt hi)
      dsimp [tol] at *; linarith
    have hhi : (toEuclideanLin A).singularValues k < tol := by dsimp [tol]; linarith
    have hsing : ∀ j : ℕ, (toEuclideanLin ((c : 𝕜) • (Umᴴ * A * Um))).singularValues j =
        c * (toEuclideanLin A).singularValues j := fun j ↦ by
      rw [show toEuclideanLin ((c : 𝕜) • (Umᴴ * A * Um)) =
          (c : 𝕜) • toEuclideanLin (Umᴴ * A * Um) from map_smul _ _ _,
        LinearMap.singularValues_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        RCLike.norm_of_nonneg hc.le, Matrix.singularValues_toEuclideanLin_mul_unitary _ U]
      exact congrArg (fun f : ℕ →₀ ℝ ↦ c * f j) (by simpa only [Unitary.coe_star,
        star_eq_conjTranspose] using Matrix.singularValues_toEuclideanLin_unitary_mul A (star U))
    rw [← Matrix.truncSvdTol_eq_truncatedSVD A hlo hhi, ← Matrix.truncSvdTol_eq_truncatedSVD _
      (fun i hi ↦ by rw [hsing]; exact mul_le_mul_of_nonneg_left (hlo i hi) hc.le)
      (by rw [hsing]; exact mul_lt_mul_of_pos_left hhi hc)]
    exact truncSvdTol_smul_conj_unitary hc U htol

end PSDTruncatedSVD

/-! ### 3. Inverses, Rayleigh Quotients, and Lemma 1 (`preconditioning.tex:6-32`) -/

section LemmaOne

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma isUnit_conjTranspose {Q : Matrix n n 𝕜} (hQ : IsUnit Q) : IsUnit Qᴴ :=
  (isUnit_iff_isUnit_det Qᴴ).mpr <| by
    rw [det_conjTranspose]; exact IsUnit.map (starRingEnd 𝕜) ((isUnit_iff_isUnit_det Q).mp hQ)

theorem posDef_precondCongruence {Q X S : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hX : (1 + X).PosDef) (hS : S.PosDef) : (precondCongruence Q X S).PosDef := by
  rw [precondCongruence_def]
  have hS1 : (Q⁻¹ * S * Q⁻¹ᴴ).PosDef := by
    simpa [conjTranspose_conjTranspose] using hS.conjTranspose_mul_mul_same
      (mulVec_injective_iff_isUnit.mpr (isUnit_conjTranspose (isUnit_nonsing_inv_iff.mpr hQ)))
  have hsqrt_herm : ((CFC.sqrt (1 + X))⁻¹)ᴴ = (CFC.sqrt (1 + X))⁻¹ := by
    rw [conjTranspose_nonsing_inv,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 + X))).isHermitian.eq]
  simpa [hsqrt_herm] using hS1.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr
    (isUnit_nonsing_inv_iff.mpr (hX.isStrictlyPositive.isUnit_cfcSqrt (1 + X))))

theorem scaledMat_eq_add_factor {Q A B : Matrix n n 𝕜} (hQ : IsUnit Q) (hA : Q * Qᴴ = A) :
    Q * (1 + scaledMat Q B) * Qᴴ = A + B := by
  rw [scaledMat_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hA]; congr 1
  rw [conjTranspose_nonsing_inv, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q,
    mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ), Matrix.one_mul, Matrix.mul_assoc B,
    nonsing_inv_mul Qᴴ ((isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose hQ)), Matrix.mul_one]

theorem precondFromFactor_inv {Q X : Matrix n n 𝕜} (hQ : IsUnit Q) (hX : IsUnit (1 + X)) :
    (precondFromFactor Q X)⁻¹ = Q⁻¹ᴴ * (1 + X)⁻¹ * Q⁻¹ := by
  rw [precondFromFactor_def]; refine Matrix.inv_eq_right_inv ?_
  simp only [Matrix.mul_assoc, conjTranspose_nonsing_inv]
  rw [← Matrix.mul_assoc Qᴴ, mul_nonsing_inv Qᴴ ((isUnit_iff_isUnit_det _).mp
      (isUnit_conjTranspose hQ)), Matrix.one_mul, ← Matrix.mul_assoc (1 + X),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hX), Matrix.one_mul,
    mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ)]

private lemma nonscaledPrecond_eq_precondFromFactor {Q A B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hA : Q * Qᴴ = A) (r : ℕ) :
    nonscaledPrecond A B r = precondFromFactor Q (Q⁻¹ * B.truncatedSVD r * Q⁻¹ᴴ) := by
  rw [nonscaledPrecond_def, precondFromFactor_def]
  simpa only [scaledMat_def] using (scaledMat_eq_add_factor (B := B.truncatedSVD r) hQ hA).symm

/-- Inverse formula `S̃_r⁻¹ = Q⁻ᴴ (I + Q⁻¹ B_r Q⁻ᴴ)⁻¹ Q⁻¹` (`preconditioning.tex:8`). -/
theorem nonscaledPrecond_inv {Q A B : Matrix n n 𝕜} (hQ : IsUnit Q) (hA : Q * Qᴴ = A)
    (hB : B.PosSemidef) (r : ℕ) :
    (nonscaledPrecond A B r)⁻¹ = Q⁻¹ᴴ * (1 + Q⁻¹ * B.truncatedSVD r * Q⁻¹ᴴ)⁻¹ * Q⁻¹ := by
  rw [nonscaledPrecond_eq_precondFromFactor hQ hA r]
  exact precondFromFactor_inv hQ (PosDef.one.add_posSemidef
    ((posSemidef_truncatedSVD hB r).mul_mul_conjTranspose_same Q⁻¹)).isUnit

/-- Inverse formula `Ŝ_r⁻¹ = Q⁻ᴴ (I + G_r)⁻¹ Q⁻¹` (`preconditioning.tex:9`). -/
theorem scaledPrecond_inv {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) (hB : B.PosSemidef) (r : ℕ) :
    (scaledPrecond Q B r)⁻¹ = Q⁻¹ᴴ * (1 + (scaledMat Q B).truncatedSVD r)⁻¹ * Q⁻¹ := by
  rw [scaledPrecond_eq_precondFromFactor]
  exact precondFromFactor_inv hQ
    (PosDef.one.add_posSemidef (posSemidef_truncatedSVD (posSemidef_scaledMat Q hB) r)).isUnit

private lemma re_dotProduct_posSemidef_le_eigenvalues₀ {M : Matrix n n 𝕜} (hM : M.PosSemidef)
    [Nonempty n] (x : n → 𝕜) :
    RCLike.re (star x ⬝ᵥ M *ᵥ x) ≤
      hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * RCLike.re (star x ⬝ᵥ x) := by
  open scoped Matrix.Norms.L2Operator in let y : EuclideanSpace 𝕜 n := WithLp.toLp 2 x
  open scoped Matrix.Norms.L2Operator in
  have hop : ‖M.toEuclideanLin y‖ ≤ hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖y‖ := by
    rw [← hM.l2_opNorm_eq_eigenvalues₀_zero]; exact M.l2_opNorm_mulVec y
  calc RCLike.re (star x ⬝ᵥ M *ᵥ x) = RCLike.re ⟪y, M.toEuclideanLin y⟫_𝕜 := by
        simp [y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    _ ≤ ‖y‖ * ‖M.toEuclideanLin y‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖y‖ * (hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖y‖) :=
        mul_le_mul_of_nonneg_left hop (norm_nonneg y)
    _ = hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * RCLike.re (star x ⬝ᵥ x) := by
        rw [← show ‖y‖ ^ 2 = RCLike.re (star x ⬝ᵥ x) from by
          rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) y, EuclideanSpace.inner_eq_star_dotProduct,
            dotProduct_comm]]; ring

private lemma rayleigh_quotient_mem_Icc_of_le {G X : Matrix n n 𝕜} (hX : X.PosSemidef)
    (hGX : (G - X).PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hc_bound : ∀ x : n → 𝕜, RCLike.re (star x ⬝ᵥ (G - X) *ᵥ x) ≤ c * RCLike.re (star x ⬝ᵥ x))
    {x : n → 𝕜} (hx : x ≠ 0) :
    RCLike.re (star x ⬝ᵥ (1 + G) *ᵥ x) / RCLike.re (star x ⬝ᵥ (1 + X) *ᵥ x) ∈
      Set.Icc 1 (1 + c) := by
  have hden : 0 < RCLike.re (star x ⬝ᵥ (1 + X) *ᵥ x) :=
    (PosDef.one.add_posSemidef hX).re_dotProduct_pos hx
  have hle : RCLike.re (star x ⬝ᵥ x) ≤ RCLike.re (star x ⬝ᵥ (1 + X) *ᵥ x) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, map_add]
    exact le_add_of_nonneg_right (hX.re_dotProduct_nonneg x)
  have hsub : RCLike.re (star x ⬝ᵥ (G - X) *ᵥ x) =
      RCLike.re (star x ⬝ᵥ (1 + G) *ᵥ x) - RCLike.re (star x ⬝ᵥ (1 + X) *ᵥ x) := by
    rw [← show (1 + G) - (1 + X) = G - X by abel, Matrix.sub_mulVec, dotProduct_sub, map_sub]
  exact ⟨(one_le_div hden).mpr (by linarith [hGX.re_dotProduct_nonneg x]),
    (div_le_iff₀ hden).mpr (by linarith [hc_bound x, mul_le_mul_of_nonneg_left hle hc])⟩

/-- Generalized Rayleigh quotient bound `eq:Rayleigh:nonscaled` (`preconditioning.tex:27`). -/
theorem rayleigh_nonscaled_mem_Icc [Nonempty n] {Q B : Matrix n n 𝕜} (hB : B.PosSemidef)
    (r : ℕ) {x : n → 𝕜} (hx : x ≠ 0) :
    RCLike.re (star x ⬝ᵥ (1 + scaledMat Q B) *ᵥ x) /
        RCLike.re (star x ⬝ᵥ (1 + Q⁻¹ * B.truncatedSVD r * Q⁻¹ᴴ) *ᵥ x) ∈
      Set.Icc 1 (1 +
        (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  have hG := posSemidef_scaledMat Q hB
  have hX := (posSemidef_truncatedSVD hB r).mul_mul_conjTranspose_same Q⁻¹
  have hGX : (scaledMat Q B - Q⁻¹ * B.truncatedSVD r * Q⁻¹ᴴ).PosSemidef := by
    rw [scaledMat_def, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (posSemidef_sub_truncatedSVD hB r).mul_mul_conjTranspose_same Q⁻¹
  refine rayleigh_quotient_mem_Icc_of_le hX hGX (hG.eigenvalues₀_nonneg ⟨0, Fintype.card_pos⟩)
    (fun y ↦ (show RCLike.re (star y ⬝ᵥ (scaledMat Q B - Q⁻¹ * B.truncatedSVD r * Q⁻¹ᴴ) *ᵥ y) ≤
      RCLike.re (star y ⬝ᵥ scaledMat Q B *ᵥ y) from by
        rw [Matrix.sub_mulVec, dotProduct_sub, map_sub]; linarith [hX.re_dotProduct_nonneg y]).trans
      (re_dotProduct_posSemidef_le_eigenvalues₀ hG y)) hx

/-- Generalized Rayleigh quotient bound `eq:Rayleigh:scaled` (`preconditioning.tex:29`). -/
theorem rayleigh_scaled_mem_Icc {Q B : Matrix n n 𝕜} (hB : B.PosSemidef) (r : ℕ)
    {x : n → 𝕜} (hx : x ≠ 0) :
    RCLike.re (star x ⬝ᵥ (1 + scaledMat Q B) *ᵥ x) /
        RCLike.re (star x ⬝ᵥ (1 + (scaledMat Q B).truncatedSVD r) *ᵥ x) ∈
      Set.Icc 1 (1 + if h : r < Fintype.card n then
        (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ ⟨r, h⟩ else 0) := by
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hx; let _ : Nonempty n := ⟨i₀⟩
  have hG := posSemidef_scaledMat Q hB; have hsub := posSemidef_sub_truncatedSVD hG r
  have hnn : 0 ≤ if h : r < Fintype.card n then hG.isHermitian.eigenvalues₀ ⟨r, h⟩ else 0 := by
    split_ifs with hr; exacts [hG.eigenvalues₀_nonneg ⟨r, hr⟩, le_rfl]
  refine rayleigh_quotient_mem_Icc_of_le (posSemidef_truncatedSVD hG r) hsub hnn (fun y ↦ ?_) hx
  open scoped Matrix.Norms.L2Operator in have hle := re_dotProduct_posSemidef_le_eigenvalues₀ hsub y
  rwa [← hsub.l2_opNorm_eq_eigenvalues₀_zero,
    l2_opNorm_sub_truncatedSVD_eq_eigenvalues₀ hG r] at hle

/-- Similarity of `(precondFromFactor Q X)⁻¹ * S` to the Hermitian congruence matrix
`precondCongruence Q X S` via `W = CFC.sqrt (1 + X) * Qᴴ`. -/
theorem precondFromFactor_inv_mul_eq_conj {Q X S : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hX : (1 + X).PosDef) :
    let W : Matrix n n 𝕜 := CFC.sqrt (1 + X) * Qᴴ
    IsUnit W ∧ (precondFromFactor Q X)⁻¹ * S = W⁻¹ * precondCongruence Q X S * W := by
  intro W; let R := CFC.sqrt (1 + X); have hQstar := isUnit_conjTranspose hQ
  have hR : IsUnit R := hX.isStrictlyPositive.isUnit_cfcSqrt (1 + X)
  have hRd := (isUnit_iff_isUnit_det _).mp hR; have hQsd := (isUnit_iff_isUnit_det _).mp hQstar
  have hRinv : (1 + X)⁻¹ = R⁻¹ * R⁻¹ :=
    (CFC.sqrt_mul_sqrt_self (1 + X) hX.posSemidef.nonneg) ▸ Matrix.inv_eq_right_inv (by
      rw [Matrix.mul_assoc]; conv_lhs => rhs; rw [← Matrix.mul_assoc]
      rw [mul_nonsing_inv _ hRd, Matrix.one_mul, mul_nonsing_inv _ hRd])
  have hWinv : W⁻¹ = Q⁻¹ᴴ * R⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, conjTranspose_nonsing_inv,
      mul_nonsing_inv _ hQsd, Matrix.one_mul, mul_nonsing_inv _ hRd]
  refine ⟨hR.mul hQstar, ?_⟩
  rw [precondFromFactor_inv hQ hX.isUnit, precondCongruence_def, hWinv, hRinv]
  simp only [Matrix.mul_assoc, conjTranspose_nonsing_inv]
  rw [show R⁻¹ * (R * Qᴴ) = Qᴴ from by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hRd,
    Matrix.one_mul], nonsing_inv_mul _ hQsd, Matrix.mul_one]

private lemma one_add_scaledMat_eq {Q A B : Matrix n n 𝕜} (hQ : IsUnit Q) (hA : Q * Qᴴ = A) :
    Q⁻¹ * (A + B) * Q⁻¹ᴴ = 1 + scaledMat Q B := by
  rw [← hA, Matrix.mul_add, Matrix.add_mul, scaledMat_def, conjTranspose_nonsing_inv]
  congr 1; rw [← Matrix.mul_assoc Q⁻¹, nonsing_inv_mul Q ((isUnit_iff_isUnit_det Q).mp hQ),
    Matrix.one_mul, mul_nonsing_inv Qᴴ ((isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose hQ))]

private lemma eigenvalues₀_precondCongruence_eq_rayleigh {Q A B X : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hA : Q * Qᴴ = A) (hB : B.PosSemidef) (hX : X.PosSemidef) (i : Fin (Fintype.card n)) :
    let hM := posDef_precondCongruence hQ (PosDef.one.add_posSemidef hX)
      ((hA ▸ posDef_mul_conjTranspose_self_of_isUnit hQ).add_posSemidef hB)
    ∃ y : n → 𝕜, y ≠ 0 ∧ hM.isHermitian.eigenvalues₀ i =
      RCLike.re (star y ⬝ᵥ (1 + scaledMat Q B) *ᵥ y) / RCLike.re (star y ⬝ᵥ (1 + X) *ᵥ y) := by
  intro hM; let R := CFC.sqrt (1 + X)
  let v := (isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian).eigenvectorBasis
    finrank_euclideanSpace i
  have hv_norm : ‖v‖ = 1 := ((isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian).eigenvectorBasis
    finrank_euclideanSpace).orthonormal.1 i
  have hR_unit : IsUnit R :=
    (PosDef.one.add_posSemidef hX).isStrictlyPositive.isUnit_cfcSqrt (1 + X)
  let y : n → 𝕜 := R⁻¹ *ᵥ v.ofLp
  have hy_ne : y ≠ 0 := fun h ↦ by
    have hv0 : v.ofLp = 0 := (mulVec_injective_iff_isUnit.mpr
      (isUnit_nonsing_inv_iff.mpr hR_unit))
      (by simpa [y, mulVec_zero] using h : R⁻¹ *ᵥ v.ofLp = R⁻¹ *ᵥ 0)
    have : ‖v‖ = 0 := norm_eq_zero.mpr (WithLp.ofLp_injective 2 hv0)
    linarith
  have hRh : (R⁻¹)ᴴ = R⁻¹ := by rw [conjTranspose_nonsing_inv,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq]
  have hden : RCLike.re (star y ⬝ᵥ (1 + X) *ᵥ y) = 1 := by
    have hRd := (isUnit_iff_isUnit_det _).mp hR_unit
    have hRR : R * R = 1 + X :=
      CFC.sqrt_mul_sqrt_self (1 + X) (PosDef.one.add_posSemidef hX).posSemidef.nonneg
    rw [show star y ⬝ᵥ (1 + X) *ᵥ y = star v.ofLp ⬝ᵥ v.ofLp from by
        dsimp only [y]; rw [star_mulVec, hRh, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
          ← hRR, ← Matrix.mul_assoc R⁻¹ R, nonsing_inv_mul R hRd, Matrix.one_mul,
          mul_nonsing_inv R hRd, Matrix.one_mulVec],
      ← dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq,
      hv_norm, one_pow]
  have hnum : RCLike.re (star y ⬝ᵥ (1 + scaledMat Q B) *ᵥ y) = hM.isHermitian.eigenvalues₀ i := by
    rw [show star y ⬝ᵥ (1 + scaledMat Q B) *ᵥ y =
          star v.ofLp ⬝ᵥ precondCongruence Q X (A + B) *ᵥ v.ofLp from by
        dsimp only [y]; rw [precondCongruence_def, one_add_scaledMat_eq hQ hA, star_mulVec, hRh,
          ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec],
      show RCLike.re (star v.ofLp ⬝ᵥ precondCongruence Q X (A + B) *ᵥ v.ofLp) =
          RCLike.re ⟪v, (precondCongruence Q X (A + B)).toEuclideanLin v⟫_𝕜 from by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, toLpLin_apply],
      isHermitian_toEuclideanLin_apply_eigenvalues₀ hM.isHermitian i, inner_smul_right,
      RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero,
      inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  exact ⟨y, hy_ne, by rw [hnum, hden, div_one]⟩

/-- Eigenvalue bound for the Hermitian similarity representative of `S̃_r⁻¹ S`. -/
theorem eigenvalues₀_precondCongruence_nonscaled_mem_Icc {Q A B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hA : Q * Qᴴ = A) (hB : B.PosSemidef) (r : ℕ) (i : Fin (Fintype.card n)) :
    let _ : Nonempty n := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
    let hM := posDef_precondCongruence hQ (PosDef.one.add_posSemidef
      ((posSemidef_truncatedSVD hB r).mul_mul_conjTranspose_same Q⁻¹))
      ((hA ▸ posDef_mul_conjTranspose_self_of_isUnit hQ).add_posSemidef hB)
    hM.isHermitian.eigenvalues₀ i ∈ Set.Icc 1 (1 +
      (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  let _ : Nonempty n := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨_, hy_ne, hy⟩ := eigenvalues₀_precondCongruence_eq_rayleigh hQ hA hB
    ((posSemidef_truncatedSVD hB r).mul_mul_conjTranspose_same Q⁻¹) i
  dsimp only; rw [hy]; exact rayleigh_nonscaled_mem_Icc hB r hy_ne

/-- Eigenvalue bound for the Hermitian similarity representative of `Ŝ_r⁻¹ S`. -/
theorem eigenvalues₀_precondCongruence_scaled_mem_Icc {Q A B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hA : Q * Qᴴ = A) (hB : B.PosSemidef) (r : ℕ) (i : Fin (Fintype.card n)) :
    let hM := posDef_precondCongruence hQ
      (PosDef.one.add_posSemidef (posSemidef_truncatedSVD (posSemidef_scaledMat Q hB) r))
      ((hA ▸ posDef_mul_conjTranspose_self_of_isUnit hQ).add_posSemidef hB)
    hM.isHermitian.eigenvalues₀ i ∈ Set.Icc 1 (1 + if h : r < Fintype.card n then
      (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ ⟨r, h⟩ else 0) := by
  obtain ⟨_, hy_ne, hy⟩ := eigenvalues₀_precondCongruence_eq_rayleigh hQ hA hB
    (posSemidef_truncatedSVD (posSemidef_scaledMat Q hB) r) i
  dsimp only; rw [hy]; exact rayleigh_scaled_mem_Icc hB r hy_ne

theorem eigenvalues₀_precondCongruence_scaled_mem_Icc_of_lt_rank {Q A B : Matrix n n 𝕜}
    (hQ : IsUnit Q) (hA : Q * Qᴴ = A) (hB : B.PosSemidef) {r : ℕ} (hr : r < B.rank)
    (i : Fin (Fintype.card n)) :
    let hM := posDef_precondCongruence hQ
      (PosDef.one.add_posSemidef (posSemidef_truncatedSVD (posSemidef_scaledMat Q hB) r))
      ((hA ▸ posDef_mul_conjTranspose_self_of_isUnit hQ).add_posSemidef hB)
    hM.isHermitian.eigenvalues₀ i ∈ Set.Icc 1 (1 +
      (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀
        ⟨r, hr.trans_le B.rank_le_card_height⟩) := by
  simpa [hr.trans_le B.rank_le_card_height] using
    eigenvalues₀_precondCongruence_scaled_mem_Icc hQ hA hB r i

private lemma rayleigh_eq_of_mem_spectrum_precondFromFactor {Q A B X : Matrix n n 𝕜}
    (hQ : IsUnit Q) (hA : Q * Qᴴ = A) (hB : B.PosSemidef) (hX : X.PosSemidef) {μ : 𝕜}
    (hμ : μ ∈ spectrum 𝕜 ((precondFromFactor Q X)⁻¹ * (A + B))) :
    RCLike.im μ = 0 ∧ ∃ z : n → 𝕜, z ≠ 0 ∧ RCLike.re μ =
      RCLike.re (star z ⬝ᵥ (1 + scaledMat Q B) *ᵥ z) / RCLike.re (star z ⬝ᵥ (1 + X) *ᵥ z) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff] at hμ
  obtain ⟨x, hx, hmul⟩ := hμ
  have heig : ((precondFromFactor Q X)⁻¹ * (A + B)) *ᵥ x = μ • x := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact (sub_eq_zero.mp hmul).symm
  have hQstar := isUnit_conjTranspose hQ; have hQsd := (isUnit_iff_isUnit_det _).mp hQstar
  let z : n → 𝕜 := Qᴴ *ᵥ x
  have hz : z ≠ 0 := fun h ↦ hx ((mulVec_injective_iff_isUnit.mpr hQstar) (by simpa [z]))
  have hX1 : (1 + X).PosDef := PosDef.one.add_posSemidef hX
  have h_eq1 : (1 + scaledMat Q B) *ᵥ z = μ • ((1 + X) *ᵥ z) := by
    have hmul2 := congrArg (Qᴴ *ᵥ ·) (by
      rw [← heig, precondFromFactor_inv hQ hX1.isUnit, ← one_add_scaledMat_eq hQ hA]
      simp only [z, mulVec_mulVec, Matrix.mul_assoc, conjTranspose_nonsing_inv,
        nonsing_inv_mul Qᴴ hQsd, Matrix.mul_one] :
      (Q⁻¹ᴴ * ((1 + X)⁻¹ * (1 + scaledMat Q B))) *ᵥ z = μ • x)
    rw [mulVec_mulVec, ← Matrix.mul_assoc Qᴴ Q⁻¹ᴴ, conjTranspose_nonsing_inv,
      mul_nonsing_inv Qᴴ hQsd, Matrix.one_mul, mulVec_smul] at hmul2
    have hmul3 := congrArg ((1 + X) *ᵥ ·) hmul2
    rwa [mulVec_mulVec, ← Matrix.mul_assoc (1 + X),
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hX1.isUnit),
      Matrix.one_mul, mulVec_smul] at hmul3
  have hdot : star z ⬝ᵥ (1 + scaledMat Q B) *ᵥ z = μ * (star z ⬝ᵥ (1 + X) *ᵥ z) := by
    rw [h_eq1, dotProduct_smul, smul_eq_mul]
  have hden_pos : 0 < RCLike.re (star z ⬝ᵥ (1 + X) *ᵥ z) := hX1.re_dotProduct_pos hz
  have hden_im : RCLike.im (star z ⬝ᵥ (1 + X) *ᵥ z) = 0 :=
    hX1.isHermitian.im_star_dotProduct_mulVec_self z
  have him_zero : RCLike.im μ = 0 := by
    have him := congrArg RCLike.im hdot
    rw [(isHermitian_one.add (posSemidef_scaledMat Q hB).isHermitian).im_star_dotProduct_mulVec_self
      z, RCLike.mul_im, hden_im, mul_zero, zero_add] at him
    exact (mul_eq_zero.mp him.symm).resolve_right hden_pos.ne'
  have hre := congrArg RCLike.re hdot
  rw [RCLike.mul_re, him_zero, hden_im, mul_zero, sub_zero] at hre
  exact ⟨him_zero, z, hz, (eq_div_iff hden_pos.ne').mpr hre.symm⟩

private lemma mem_spectrum_of_hasEigenvalue_toEuclideanLin {M : Matrix n n 𝕜} {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue M.toEuclideanLin μ) : μ ∈ spectrum 𝕜 M := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨v.ofLp, fun h ↦ hv.2 (WithLp.ofLp_injective 2 h), by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, show M *ᵥ v.ofLp = μ • v.ofLp by
      simpa only [toLpLin_apply, WithLp.ofLp_smul] using congrArg WithLp.ofLp hv.apply_eq_smul,
      sub_self]⟩

/-- Spectrum bound for `S̃_r⁻¹ S` (`lemma:eigenvalues_preconditioned_matrices`). -/
theorem spectrum_nonscaledPrecond_inv_mul_mem_Icc [Nonempty n] {Q A B : Matrix n n 𝕜}
    (hQ : IsUnit Q) (hA : Q * Qᴴ = A) (hB : B.PosSemidef) (r : ℕ) {μ : 𝕜}
    (hμ : μ ∈ spectrum 𝕜 ((nonscaledPrecond A B r)⁻¹ * (A + B))) :
    RCLike.im μ = 0 ∧ RCLike.re μ ∈ Set.Icc 1 (1 +
      (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  rw [nonscaledPrecond_eq_precondFromFactor hQ hA r] at hμ
  obtain ⟨him, _, hz, hre⟩ := rayleigh_eq_of_mem_spectrum_precondFromFactor hQ hA hB
    ((posSemidef_truncatedSVD hB r).mul_mul_conjTranspose_same Q⁻¹) hμ
  exact ⟨him, hre ▸ rayleigh_nonscaled_mem_Icc hB r hz⟩

/-- Eigenvalue bound for `(S̃_r⁻¹ S).toEuclideanLin` (`preconditioning.tex:12-32`). -/
theorem hasEigenvalue_nonscaledPrecond_inv_mul_mem_Icc [Nonempty n] {Q A B : Matrix n n 𝕜}
    (hQ : IsUnit Q) (hA : Q * Qᴴ = A) (hB : B.PosSemidef) (r : ℕ) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue ((nonscaledPrecond A B r)⁻¹ * (A + B)).toEuclideanLin μ) :
    RCLike.im μ = 0 ∧ RCLike.re μ ∈ Set.Icc 1 (1 +
      (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) :=
  spectrum_nonscaledPrecond_inv_mul_mem_Icc hQ hA hB r
    (mem_spectrum_of_hasEigenvalue_toEuclideanLin hμ)

/-- Spectrum bound for `Ŝ_r⁻¹ S` (`lemma:eigenvalues_preconditioned_matrices`). -/
theorem spectrum_scaledPrecond_inv_mul_mem_Icc {Q A B : Matrix n n 𝕜}
    (hQ : IsUnit Q) (hA : Q * Qᴴ = A) (hB : B.PosSemidef) (r : ℕ) {μ : 𝕜}
    (hμ : μ ∈ spectrum 𝕜 ((scaledPrecond Q B r)⁻¹ * (A + B))) :
    RCLike.im μ = 0 ∧ RCLike.re μ ∈ Set.Icc 1 (1 + if h : r < Fintype.card n then
      (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ ⟨r, h⟩ else 0) := by
  rw [scaledPrecond_eq_precondFromFactor] at hμ
  obtain ⟨him, _, hz, hre⟩ := rayleigh_eq_of_mem_spectrum_precondFromFactor hQ hA hB
    (posSemidef_truncatedSVD (posSemidef_scaledMat Q hB) r) hμ
  exact ⟨him, hre ▸ rayleigh_scaled_mem_Icc hB r hz⟩

theorem spectrum_scaledPrecond_inv_mul_mem_Icc_of_lt_rank {Q A B : Matrix n n 𝕜}
    (hQ : IsUnit Q) (hA : Q * Qᴴ = A) (hB : B.PosSemidef) {r : ℕ} (hr : r < B.rank) {μ : 𝕜}
    (hμ : μ ∈ spectrum 𝕜 ((scaledPrecond Q B r)⁻¹ * (A + B))) :
    RCLike.im μ = 0 ∧ RCLike.re μ ∈ Set.Icc 1 (1 +
      (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀
        ⟨r, hr.trans_le B.rank_le_card_height⟩) := by
  simpa [hr.trans_le B.rank_le_card_height] using
    spectrum_scaledPrecond_inv_mul_mem_Icc hQ hA hB r hμ

/-- Eigenvalue bound for `(Ŝ_r⁻¹ S).toEuclideanLin` (`preconditioning.tex:12-32`). -/
theorem hasEigenvalue_scaledPrecond_inv_mul_mem_Icc {Q A B : Matrix n n 𝕜}
    (hQ : IsUnit Q) (hA : Q * Qᴴ = A) (hB : B.PosSemidef) (r : ℕ) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue ((scaledPrecond Q B r)⁻¹ * (A + B)).toEuclideanLin μ) :
    RCLike.im μ = 0 ∧ RCLike.re μ ∈ Set.Icc 1 (1 + if h : r < Fintype.card n then
      (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ ⟨r, h⟩ else 0) :=
  spectrum_scaledPrecond_inv_mul_mem_Icc hQ hA hB r
    (mem_spectrum_of_hasEigenvalue_toEuclideanLin hμ)

end LemmaOne

/-! ### 4. Section 2 `6 × 6` Diagonal Example (`preconditioning.tex:44-137`) -/

section DiagonalExample

private lemma cfc_sqrt_diagonal_of_nonneg {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (diagonal d) = diagonal (fun i ↦ Real.sqrt (d i)) := by
  refine (CFC.sqrt_eq_iff (diagonal d) (diagonal (fun i ↦ Real.sqrt (d i)))
    (Matrix.nonneg_iff_posSemidef.mpr (PosSemidef.diagonal hd))
    (Matrix.nonneg_iff_posSemidef.mpr (PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg _))).mpr ?_
  rw [diagonal_mul_diagonal]
  congr 1; funext i
  exact Real.mul_self_sqrt (hd i)

private lemma eigenvalues₀_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ)
    (π : Fin (Fintype.card n) ≃ n) (hπ : Antitone (d ∘ π)) :
    (isHermitian_diagonal d).eigenvalues₀ = d ∘ π := by
  let w := (EuclideanSpace.basisFun n ℝ).reindex π.symm
  have hw : ∀ i, (diagonal d).toEuclideanLin (w i) = (d (π i) : ℝ) • w i := fun i ↦ by
    simp only [w, OrthonormalBasis.reindex_apply, Equiv.symm_symm,
      Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_diagonal_apply_self (EuclideanSpace.basisFun n ℝ) d (π i)
  rw [IsHermitian.eigenvalues₀]
  exact (isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_diagonal d)).eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w hπ hw

private lemma eigenvalues₀_eq_of_eq_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {d : n → ℝ} (hEq : M = diagonal d)
    (π : Fin (Fintype.card n) ≃ n) (hπ : Antitone (d ∘ π)) :
    hM.eigenvalues₀ = d ∘ π := by
  subst hEq; exact eigenvalues₀_diagonal d π hπ

private lemma singularValues_diagonal_of_nonneg {m : ℕ} (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i)
    (π : Fin m ≃ Fin m) (hπ : Antitone (d ∘ π)) (k : Fin m) :
    (toEuclideanLin (diagonal d)).singularValues k = d (π k) := by
  have hnorm : ∀ j, ‖d (π j)‖ = d (π j) := fun j ↦ Real.norm_of_nonneg (hd (π j))
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simpa [hnorm] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin m) ℝ) d π
      (fun a b hab ↦ by dsimp only; rw [hnorm, hnorm]; exact hπ hab) k

private lemma truncatedSVD_two_diagonal_fin6 {d : Fin 6 → ℝ} (hd : ∀ i, 0 ≤ d i)
    (π : Fin 6 ≃ Fin 6) (hπ : Antitone (d ∘ π)) {tol : ℝ}
    (htol_lo : tol ≤ d (π 1)) (htol_hi : d (π 2) < tol) :
    (diagonal d).truncatedSVD 2 =
      diagonal (fun i ↦ if 0 < d i ∧ tol ≤ d i then d i else 0) := by
  have hlo : ∀ i : ℕ, i < 2 → tol ≤ (toEuclideanLin (diagonal d)).singularValues i := by
    intro i hi
    interval_cases i
    · change tol ≤ (toEuclideanLin (diagonal d)).singularValues (0 : Fin 6).val
      rw [singularValues_diagonal_of_nonneg d hd π hπ 0]
      exact htol_lo.trans (hπ (by decide : (0 : Fin 6) ≤ 1))
    · change tol ≤ (toEuclideanLin (diagonal d)).singularValues (1 : Fin 6).val
      rw [singularValues_diagonal_of_nonneg d hd π hπ 1]
      exact htol_lo
  have hhi : (toEuclideanLin (diagonal d)).singularValues 2 < tol := by
    change (toEuclideanLin (diagonal d)).singularValues (2 : Fin 6).val < tol
    rw [singularValues_diagonal_of_nonneg d hd π hπ 2]
    exact htol_hi
  rw [← Matrix.truncSvdTol_eq_truncatedSVD (diagonal d) hlo hhi]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    Matrix.truncSvdTol_diagonal_ofReal (𝕜 := ℝ) hd tol

private lemma inv_diagonal_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, d i ≠ 0) : (diagonal d)⁻¹ = diagonal (fun i ↦ (d i)⁻¹) :=
  Matrix.inv_eq_right_inv <| by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hd i)

private lemma scaledMat_diagonal_sqrt_fin6 {a b c : Fin 6 → ℝ} (ha : ∀ i, 0 < a i)
    (hc : ∀ i, b i / a i = c i) :
    scaledMat (diagonal (fun i ↦ Real.sqrt (a i))) (diagonal b) = diagonal c := by
  have hinv := inv_diagonal_of_ne_zero (fun i ↦ (Real.sqrt_pos.mpr (ha i)).ne')
  rw [scaledMat_def, hinv, diagonal_conjTranspose]
  simp only [star_trivial, diagonal_mul_diagonal]
  congr 1; funext i
  rw [mul_assoc, mul_comm (b i), ← mul_assoc, ← _root_.mul_inv_rev, Real.mul_self_sqrt (ha i).le,
    mul_comm, ← div_eq_mul_inv, hc i]

/-- Positive definite diagonal `6 × 6` matrix `A` from `eq:AB_diagonal_example`. -/
def diagExampleA : Matrix (Fin 6) (Fin 6) ℝ :=
  diagonal ![(11 / 10 : ℝ), 21 / 20, 3 / 8, 1 / 20, 1 / 20, 1 / 20]

theorem diagExampleA_def :
    diagExampleA = diagonal ![(11 / 10 : ℝ), 21 / 20, 3 / 8, 1 / 20, 1 / 20, 1 / 20] := by
  rw [diagExampleA]

/-- Positive semidefinite diagonal `6 × 6` matrix `B` from `eq:AB_diagonal_example`. -/
def diagExampleB : Matrix (Fin 6) (Fin 6) ℝ :=
  diagonal ![(1 : ℝ), 1 / 2, 1 / 4, 1 / 10, 0, 0]

theorem diagExampleB_def :
    diagExampleB = diagonal ![(1 : ℝ), 1 / 2, 1 / 4, 1 / 10, 0, 0] := by
  rw [diagExampleB]

/-- Reversed diagonal `6 × 6` matrix `B^{rev}` (`preconditioning.tex:119`). -/
def diagExampleBRev : Matrix (Fin 6) (Fin 6) ℝ :=
  diagonal ![(1 / 10 : ℝ), 1 / 4, 1 / 2, 1, 0, 0]

theorem diagExampleBRev_def :
    diagExampleBRev = diagonal ![(1 / 10 : ℝ), 1 / 4, 1 / 2, 1, 0, 0] := by
  rw [diagExampleBRev]

/-- Symmetric square-root factor `Q = A^{1/2}` for the diagonal example. -/
def diagExampleQ : Matrix (Fin 6) (Fin 6) ℝ :=
  CFC.sqrt diagExampleA

theorem diagExampleQ_def : diagExampleQ = CFC.sqrt diagExampleA := by rw [diagExampleQ]

private lemma diagExampleA_diag_pos (i : Fin 6) :
    0 < ![(11 / 10 : ℝ), 21 / 20, 3 / 8, 1 / 20, 1 / 20, 1 / 20] i := by
  fin_cases i <;> norm_num

private lemma diagExampleB_diag_nonneg (i : Fin 6) :
    0 ≤ ![(1 : ℝ), 1 / 2, 1 / 4, 1 / 10, 0, 0] i := by
  fin_cases i <;> norm_num

private lemma diagExampleBRev_diag_nonneg (i : Fin 6) :
    0 ≤ ![(1 / 10 : ℝ), 1 / 4, 1 / 2, 1, 0, 0] i := by
  fin_cases i <;> norm_num

theorem diagExampleQ_eq_diagonal :
    diagExampleQ =
      diagonal (fun i : Fin 6 ↦
        Real.sqrt (![(11 / 10 : ℝ), 21 / 20, 3 / 8, 1 / 20, 1 / 20, 1 / 20] i)) := by
  rw [diagExampleQ_def, diagExampleA_def]
  exact cfc_sqrt_diagonal_of_nonneg fun i ↦ (diagExampleA_diag_pos i).le

theorem diagExampleA_posDef : diagExampleA.PosDef := by
  rw [diagExampleA_def]; exact PosDef.diagonal diagExampleA_diag_pos

theorem diagExampleQ_posDef : diagExampleQ.PosDef := by
  rw [diagExampleQ_eq_diagonal]
  exact PosDef.diagonal fun i ↦ Real.sqrt_pos.mpr (diagExampleA_diag_pos i)

theorem diagExampleQ_isUnit : IsUnit diagExampleQ := diagExampleQ_posDef.isUnit

theorem diagExampleQ_mul_conjTranspose : diagExampleQ * diagExampleQᴴ = diagExampleA := by
  rw [diagExampleQ_posDef.isHermitian.eq, diagExampleQ_def,
    CFC.sqrt_mul_sqrt_self diagExampleA diagExampleA_posDef.posSemidef.nonneg]

theorem diagExampleB_posSemidef : diagExampleB.PosSemidef := by
  rw [diagExampleB_def]; exact PosSemidef.diagonal diagExampleB_diag_nonneg

theorem diagExampleBRev_posSemidef : diagExampleBRev.PosSemidef := by
  rw [diagExampleBRev_def]; exact PosSemidef.diagonal diagExampleBRev_diag_nonneg

theorem diagExampleB_rank : diagExampleB.rank = 4 := by
  rw [diagExampleB_def, Matrix.rank_diagonal, Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun i : Fin 6 ↦
      ![(1 : ℝ), 1 / 2, 1 / 4, 1 / 10, 0, 0] i ≠ 0) = {0, 1, 2, 3} := by
    ext i; fin_cases i <;> simp
  rw [hfilt]; decide

theorem diagExampleBRev_rank : diagExampleBRev.rank = 4 := by
  rw [diagExampleBRev_def, Matrix.rank_diagonal, Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun i : Fin 6 ↦
      ![(1 / 10 : ℝ), 1 / 4, 1 / 2, 1, 0, 0] i ≠ 0) = {0, 1, 2, 3} := by
    ext i; fin_cases i <;> simp
  rw [hfilt]; decide

theorem scaledMat_diagExample_eq :
    scaledMat diagExampleQ diagExampleB = diagonal ![(10 / 11 : ℝ), 10 / 21, 2 / 3, 2, 0, 0] := by
  rw [diagExampleQ_eq_diagonal, diagExampleB_def]
  exact scaledMat_diagonal_sqrt_fin6 diagExampleA_diag_pos fun i ↦ by fin_cases i <;> norm_num

theorem scaledMat_diagExampleRev_eq :
    scaledMat diagExampleQ diagExampleBRev =
      diagonal ![(1 / 11 : ℝ), 5 / 21, 4 / 3, 20, 0, 0] := by
  rw [diagExampleQ_eq_diagonal, diagExampleBRev_def]
  exact scaledMat_diagonal_sqrt_fin6 diagExampleA_diag_pos fun i ↦ by fin_cases i <;> norm_num

private def fin6Perm (f g : Fin 6 → Fin 6) (h₁ : ∀ i, g (f i) = i)
    (h₂ : ∀ i, f (g i) = i) : Fin 6 ≃ Fin 6 :=
  ⟨f, g, h₁, h₂⟩

private def permG : Fin 6 ≃ Fin 6 :=
  fin6Perm ![3, 0, 2, 1, 4, 5] ![1, 3, 2, 0, 4, 5] (by decide) (by decide)

private def permRev : Fin 6 ≃ Fin 6 :=
  fin6Perm ![3, 2, 1, 0, 4, 5] ![3, 2, 1, 0, 4, 5] (by decide) (by decide)

private def permScaledPrecond : Fin 6 ≃ Fin 6 :=
  fin6Perm ![2, 1, 0, 3, 4, 5] ![2, 1, 0, 3, 4, 5] (by decide) (by decide)

private def permNonscaledPrecond : Fin 6 ≃ Fin 6 :=
  fin6Perm ![3, 2, 0, 1, 4, 5] ![2, 3, 1, 0, 4, 5] (by decide) (by decide)

theorem diagExampleB_truncatedSVD_two :
    diagExampleB.truncatedSVD 2 = diagonal ![(1 : ℝ), 1 / 2, 0, 0, 0, 0] := by
  rw [diagExampleB_def]
  have hanti : Antitone (![(1 : ℝ), 1 / 2, 1 / 4, 1 / 10, 0, 0] ∘ Equiv.refl (Fin 6)) :=
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num
  have h := truncatedSVD_two_diagonal_fin6 diagExampleB_diag_nonneg (Equiv.refl (Fin 6)) hanti
    (tol := 3 / 8) (by norm_num) (by norm_num)
  rw [h]; congr 1; funext i; fin_cases i <;> norm_num

theorem scaledMat_diagExample_truncatedSVD_two :
    (scaledMat diagExampleQ diagExampleB).truncatedSVD 2 =
      diagonal ![(10 / 11 : ℝ), 0, 0, 2, 0, 0] := by
  rw [scaledMat_diagExample_eq]
  have hnn : ∀ i : Fin 6, 0 ≤ ![(10 / 11 : ℝ), 10 / 21, 2 / 3, 2, 0, 0] i := fun i ↦ by
    fin_cases i <;> norm_num
  have hanti : Antitone (![(10 / 11 : ℝ), 10 / 21, 2 / 3, 2, 0, 0] ∘ permG) :=
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [permG, fin6Perm] at hab ⊢ <;> norm_num
  have h := truncatedSVD_two_diagonal_fin6 hnn permG hanti (tol := 3 / 4)
    (by simp [permG, fin6Perm]; norm_num) (by simp [permG, fin6Perm]; norm_num)
  rw [h]; congr 1; funext i; fin_cases i <;> norm_num

theorem conj_diagExampleB_truncatedSVD_two :
    diagExampleQ⁻¹ * diagExampleB.truncatedSVD 2 * diagExampleQ⁻¹ᴴ =
      diagonal ![(10 / 11 : ℝ), 10 / 21, 0, 0, 0, 0] := by
  rw [← scaledMat_def, diagExampleQ_eq_diagonal, diagExampleB_truncatedSVD_two]
  exact scaledMat_diagonal_sqrt_fin6 diagExampleA_diag_pos fun i ↦ by fin_cases i <;> norm_num

theorem diagExampleBRev_truncatedSVD_two :
    diagExampleBRev.truncatedSVD 2 = diagonal ![(0 : ℝ), 0, 1 / 2, 1, 0, 0] := by
  rw [diagExampleBRev_def]
  have hanti : Antitone (![(1 / 10 : ℝ), 1 / 4, 1 / 2, 1, 0, 0] ∘ permRev) :=
    fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [permRev, fin6Perm] at hab ⊢ <;> norm_num
  have h := truncatedSVD_two_diagonal_fin6 diagExampleBRev_diag_nonneg permRev hanti
    (tol := 3 / 8) (by simp [permRev, fin6Perm]; norm_num) (by simp [permRev, fin6Perm]; norm_num)
  rw [h]; congr 1; funext i; fin_cases i <;> norm_num

theorem scaledMat_diagExampleRev_truncatedSVD_two :
    (scaledMat diagExampleQ diagExampleBRev).truncatedSVD 2 =
      diagonal ![(0 : ℝ), 0, 4 / 3, 20, 0, 0] := by
  rw [scaledMat_diagExampleRev_eq]
  have hnn : ∀ i : Fin 6, 0 ≤ ![(1 / 11 : ℝ), 5 / 21, 4 / 3, 20, 0, 0] i := fun i ↦ by
    fin_cases i <;> norm_num
  have hanti : Antitone (![(1 / 11 : ℝ), 5 / 21, 4 / 3, 20, 0, 0] ∘ permRev) :=
    fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [permRev, fin6Perm] at hab ⊢ <;> norm_num
  have h := truncatedSVD_two_diagonal_fin6 hnn permRev hanti (tol := 1)
    (by simp [permRev, fin6Perm]; norm_num) (by simp [permRev, fin6Perm]; norm_num)
  rw [h]; congr 1; funext i; fin_cases i <;> norm_num

private lemma conj_sqrt_one_add_diag_fin6 {a g c : Fin 6 → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ i, a i * (1 + g i) = c i) :
    diagonal (fun i ↦ Real.sqrt (a i)) * (1 + diagonal g) *
        (diagonal (fun i ↦ Real.sqrt (a i)))ᴴ = diagonal c := by
  rw [← diagonal_one, diagonal_add, diagonal_conjTranspose]
  simp only [star_trivial, diagonal_mul_diagonal]
  congr 1; funext i
  rw [mul_assoc, mul_comm (1 + g i), ← mul_assoc, Real.mul_self_sqrt (ha i), hc i]

theorem scaledPrecond_diagExampleRev_eq_nonscaledPrecond :
    scaledPrecond diagExampleQ diagExampleBRev 2 =
      nonscaledPrecond diagExampleA diagExampleBRev 2 := by
  rw [scaledPrecond_def, nonscaledPrecond_def, scaledMat_diagExampleRev_truncatedSVD_two,
    diagExampleBRev_truncatedSVD_two, diagExampleQ_eq_diagonal, diagExampleA_def, diagonal_add]
  refine conj_sqrt_one_add_diag_fin6 (fun i ↦ (diagExampleA_diag_pos i).le) fun i ↦ ?_
  fin_cases i <;> norm_num

theorem scaledPrecond_diagExample_eq :
    scaledPrecond diagExampleQ diagExampleB 2 =
      diagonal ![(21 / 10 : ℝ), 21 / 20, 3 / 8, 3 / 20, 1 / 20, 1 / 20] := by
  rw [scaledPrecond_def, scaledMat_diagExample_truncatedSVD_two, diagExampleQ_eq_diagonal]
  refine conj_sqrt_one_add_diag_fin6 (fun i ↦ (diagExampleA_diag_pos i).le) fun i ↦ ?_
  fin_cases i <;> norm_num

theorem nonscaledPrecond_diagExample_eq :
    nonscaledPrecond diagExampleA diagExampleB 2 =
      diagonal ![(21 / 10 : ℝ), 31 / 20, 3 / 8, 1 / 20, 1 / 20, 1 / 20] := by
  rw [nonscaledPrecond_def, diagExampleA_def, diagExampleB_truncatedSVD_two, diagonal_add]
  congr 1; funext i; fin_cases i <;> norm_num

theorem scaledPrecond_diagExample_inv_mul_eq :
    (scaledPrecond diagExampleQ diagExampleB 2)⁻¹ * (diagExampleA + diagExampleB) =
      diagonal ![(1 : ℝ), 31 / 21, 5 / 3, 1, 1, 1] := by
  rw [scaledPrecond_diagExample_eq, diagExampleA_def, diagExampleB_def, diagonal_add,
    inv_diagonal_of_ne_zero (fun i ↦ by fin_cases i <;> norm_num), diagonal_mul_diagonal]
  congr 1; funext i; fin_cases i <;> norm_num

theorem nonscaledPrecond_diagExample_inv_mul_eq :
    (nonscaledPrecond diagExampleA diagExampleB 2)⁻¹ * (diagExampleA + diagExampleB) =
      diagonal ![(1 : ℝ), 1, 5 / 3, 3, 1, 1] := by
  rw [nonscaledPrecond_diagExample_eq, diagExampleA_def, diagExampleB_def, diagonal_add,
    inv_diagonal_of_ne_zero (fun i ↦ by fin_cases i <;> norm_num), diagonal_mul_diagonal]
  congr 1; funext i; fin_cases i <;> norm_num

private lemma precondCongruence_diag_fin6 {a b x c : Fin 6 → ℝ} (ha : ∀ i, 0 < a i)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, (1 + x i)⁻¹ * (1 + b i / a i) = c i) :
    precondCongruence (diagonal (fun i ↦ Real.sqrt (a i))) (diagonal x)
        (diagonal a + diagonal b) = diagonal c := by
  have h1x : ∀ i, 0 < 1 + x i := fun i ↦ by linarith [hx i]
  have hsqrt : CFC.sqrt (1 + diagonal x) = diagonal (fun i ↦ Real.sqrt (1 + x i)) := by
    rw [← diagonal_one, diagonal_add]
    exact cfc_sqrt_diagonal_of_nonneg fun i ↦ (h1x i).le
  have hsqrt_inv : (CFC.sqrt (1 + diagonal x))⁻¹ =
      diagonal (fun i ↦ (Real.sqrt (1 + x i))⁻¹) := by
    rw [hsqrt]; exact inv_diagonal_of_ne_zero fun i ↦ (Real.sqrt_pos.mpr (h1x i)).ne'
  have hQinv := inv_diagonal_of_ne_zero (fun i ↦ (Real.sqrt_pos.mpr (ha i)).ne')
  rw [precondCongruence_def, hsqrt_inv, hQinv, diagonal_conjTranspose, diagonal_add]
  simp only [star_trivial, diagonal_mul_diagonal]
  congr 1; funext i
  have hmid : (Real.sqrt (a i))⁻¹ * (a i + b i) * (Real.sqrt (a i))⁻¹ = 1 + b i / a i := by
    rw [mul_assoc, mul_comm (a i + b i), ← mul_assoc, ← _root_.mul_inv_rev,
      Real.mul_self_sqrt (ha i).le, mul_comm, ← div_eq_mul_inv, add_div, div_self (ha i).ne']
  rw [hmid, mul_assoc, mul_comm (1 + b i / a i), ← mul_assoc, ← _root_.mul_inv_rev,
    Real.mul_self_sqrt (h1x i).le, hc i]

theorem precondCongruence_scaled_diagExample_eq :
    precondCongruence diagExampleQ ((scaledMat diagExampleQ diagExampleB).truncatedSVD 2)
        (diagExampleA + diagExampleB) =
      diagonal ![(1 : ℝ), 31 / 21, 5 / 3, 1, 1, 1] := by
  rw [scaledMat_diagExample_truncatedSVD_two, diagExampleQ_eq_diagonal, diagExampleA_def,
    diagExampleB_def]
  exact precondCongruence_diag_fin6 diagExampleA_diag_pos
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)

theorem precondCongruence_nonscaled_diagExample_eq :
    precondCongruence diagExampleQ
        (diagExampleQ⁻¹ * diagExampleB.truncatedSVD 2 * diagExampleQ⁻¹ᴴ)
        (diagExampleA + diagExampleB) =
      diagonal ![(1 : ℝ), 1, 5 / 3, 3, 1, 1] := by
  rw [conj_diagExampleB_truncatedSVD_two, diagExampleQ_eq_diagonal, diagExampleA_def,
    diagExampleB_def]
  exact precondCongruence_diag_fin6 diagExampleA_diag_pos
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)

theorem diagExample_scaledPrecond_inv_mul_posDef :
    ((scaledPrecond diagExampleQ diagExampleB 2)⁻¹ * (diagExampleA + diagExampleB)).PosDef := by
  rw [scaledPrecond_diagExample_inv_mul_eq]
  exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

theorem diagExample_nonscaledPrecond_inv_mul_posDef :
    ((nonscaledPrecond diagExampleA diagExampleB 2)⁻¹ *
      (diagExampleA + diagExampleB)).PosDef := by
  rw [nonscaledPrecond_diagExample_inv_mul_eq]
  exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

theorem eigenvalues₀_scaledMat_diagExample_truncatedSVD_two
    (hG2 : ((scaledMat diagExampleQ diagExampleB).truncatedSVD 2).IsHermitian) :
    hG2.eigenvalues₀ = ![(2 : ℝ), 10 / 11, 0, 0, 0, 0] := by
  have hanti : Antitone (![(10 / 11 : ℝ), 0, 0, 2, 0, 0] ∘ permG) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [permG, fin6Perm] at hab ⊢ <;> norm_num
  rw [eigenvalues₀_eq_of_eq_diagonal hG2 scaledMat_diagExample_truncatedSVD_two permG hanti]
  funext i; fin_cases i <;> rfl

theorem eigenvalues₀_conj_diagExampleB_truncatedSVD_two
    (hB2 : (diagExampleQ⁻¹ * diagExampleB.truncatedSVD 2 * diagExampleQ⁻¹ᴴ).IsHermitian) :
    hB2.eigenvalues₀ = ![(10 / 11 : ℝ), 10 / 21, 0, 0, 0, 0] := by
  have hanti : Antitone (![(10 / 11 : ℝ), 10 / 21, 0, 0, 0, 0] ∘ Equiv.refl (Fin 6)) :=
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num
  rw [eigenvalues₀_eq_of_eq_diagonal hB2 conj_diagExampleB_truncatedSVD_two
    (Equiv.refl (Fin 6)) hanti]
  rfl

theorem eigenvalues₀_scaledPrecond_diagExample_inv_mul
    (hS : ((scaledPrecond diagExampleQ diagExampleB 2)⁻¹ *
      (diagExampleA + diagExampleB)).IsHermitian) :
    hS.eigenvalues₀ = ![(5 / 3 : ℝ), 31 / 21, 1, 1, 1, 1] := by
  have hanti : Antitone (![(1 : ℝ), 31 / 21, 5 / 3, 1, 1, 1] ∘ permScaledPrecond) := fun a b hab ↦
    by fin_cases a <;> fin_cases b <;> simp [permScaledPrecond, fin6Perm] at hab ⊢ <;> norm_num
  rw [eigenvalues₀_eq_of_eq_diagonal hS scaledPrecond_diagExample_inv_mul_eq
    permScaledPrecond hanti]
  funext i; fin_cases i <;> rfl

theorem eigenvalues₀_precondCongruence_scaled_diagExample
    (hC : (precondCongruence diagExampleQ ((scaledMat diagExampleQ diagExampleB).truncatedSVD 2)
      (diagExampleA + diagExampleB)).IsHermitian) :
    hC.eigenvalues₀ = ![(5 / 3 : ℝ), 31 / 21, 1, 1, 1, 1] := by
  have hanti : Antitone (![(1 : ℝ), 31 / 21, 5 / 3, 1, 1, 1] ∘ permScaledPrecond) := fun a b hab ↦
    by fin_cases a <;> fin_cases b <;> simp [permScaledPrecond, fin6Perm] at hab ⊢ <;> norm_num
  rw [eigenvalues₀_eq_of_eq_diagonal hC precondCongruence_scaled_diagExample_eq
    permScaledPrecond hanti]
  funext i; fin_cases i <;> rfl

theorem eigenvalues₀_nonscaledPrecond_diagExample_inv_mul
    (hN : ((nonscaledPrecond diagExampleA diagExampleB 2)⁻¹ *
      (diagExampleA + diagExampleB)).IsHermitian) :
    hN.eigenvalues₀ = ![(3 : ℝ), 5 / 3, 1, 1, 1, 1] := by
  have hanti : Antitone (![(1 : ℝ), 1, 5 / 3, 3, 1, 1] ∘ permNonscaledPrecond) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [permNonscaledPrecond, fin6Perm] at hab ⊢ <;> norm_num
  rw [eigenvalues₀_eq_of_eq_diagonal hN nonscaledPrecond_diagExample_inv_mul_eq
    permNonscaledPrecond hanti]
  funext i; fin_cases i <;> rfl

theorem eigenvalues₀_precondCongruence_nonscaled_diagExample
    (hC : (precondCongruence diagExampleQ
      (diagExampleQ⁻¹ * diagExampleB.truncatedSVD 2 * diagExampleQ⁻¹ᴴ)
      (diagExampleA + diagExampleB)).IsHermitian) :
    hC.eigenvalues₀ = ![(3 : ℝ), 5 / 3, 1, 1, 1, 1] := by
  have hanti : Antitone (![(1 : ℝ), 1, 5 / 3, 3, 1, 1] ∘ permNonscaledPrecond) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [permNonscaledPrecond, fin6Perm] at hab ⊢ <;> norm_num
  rw [eigenvalues₀_eq_of_eq_diagonal hC precondCongruence_nonscaled_diagExample_eq
    permNonscaledPrecond hanti]
  funext i; fin_cases i <;> rfl

/-- `λ₀(G₂) = 2 = B₃₃ A₃₃⁻¹` and `λ₁(G₂) = 10 / 11 = λ₀(Q⁻¹ B₂ Q⁻ᴴ)` in 0-based indexing
(`preconditioning.tex:92, 107`). -/
theorem diagExample_G2_eigenvalues₀_zero_and_one
    (hG2 : ((scaledMat diagExampleQ diagExampleB).truncatedSVD 2).IsHermitian)
    (hB2 : (diagExampleQ⁻¹ * diagExampleB.truncatedSVD 2 * diagExampleQ⁻¹ᴴ).IsHermitian) :
    hG2.eigenvalues₀ 0 = 2 ∧
      hG2.eigenvalues₀ 0 = diagExampleB 3 3 * (diagExampleA 3 3)⁻¹ ∧
      hG2.eigenvalues₀ 1 = 10 / 11 ∧
      hG2.eigenvalues₀ 1 = hB2.eigenvalues₀ 0 := by
  rw [eigenvalues₀_scaledMat_diagExample_truncatedSVD_two hG2,
    eigenvalues₀_conj_diagExampleB_truncatedSVD_two hB2, diagExampleB_def, diagExampleA_def]
  simp only [diagonal_apply_eq]
  refine ⟨rfl, ?_, rfl, rfl⟩
  norm_num

/-- Sharp comparison of sorted eigenvalues for the `6 × 6` diagonal example:
`1 ≤ λ_i(Ŝ₂⁻¹ S) ≤ λ_i(S̃₂⁻¹ S)` for all `i : Fin 6`, strict `<` for `i = 0, 1`, and `= 1` for
`2 ≤ i`. -/
theorem diagExample_precond_eigenvalues₀_comparison
    (hS : ((scaledPrecond diagExampleQ diagExampleB 2)⁻¹ *
      (diagExampleA + diagExampleB)).IsHermitian)
    (hN : ((nonscaledPrecond diagExampleA diagExampleB 2)⁻¹ *
      (diagExampleA + diagExampleB)).IsHermitian) :
    (∀ i : Fin 6, 1 ≤ hS.eigenvalues₀ i ∧ hS.eigenvalues₀ i ≤ hN.eigenvalues₀ i) ∧
      hS.eigenvalues₀ 0 < hN.eigenvalues₀ 0 ∧
      hS.eigenvalues₀ 1 < hN.eigenvalues₀ 1 ∧
      (∀ i : Fin 6, 2 ≤ (i : ℕ) → hS.eigenvalues₀ i = 1 ∧ hN.eigenvalues₀ i = 1) := by
  rw [eigenvalues₀_scaledPrecond_diagExample_inv_mul hS,
    eigenvalues₀_nonscaledPrecond_diagExample_inv_mul hN]
  refine ⟨fun i ↦ ?_, by norm_num, by norm_num, fun i hi ↦ ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> simp at hi <;> norm_num

/-- Disproof of the literal strict inequality `∀ i : Fin 6, λ_i(Ŝ₂⁻¹ S) < λ_i(S̃₂⁻¹ S)` at
`preconditioning.tex:113`: at `i = 2, 3, 4, 5` (1-indexed `i = 3, 4, 5, 6`), both preconditioned
matrices have sorted eigenvalue `1`. -/
theorem erratum_preconditioning_line113_diagonal_example
    (hS : ((scaledPrecond diagExampleQ diagExampleB 2)⁻¹ *
      (diagExampleA + diagExampleB)).IsHermitian)
    (hN : ((nonscaledPrecond diagExampleA diagExampleB 2)⁻¹ *
      (diagExampleA + diagExampleB)).IsHermitian) :
    ¬ ∀ i : Fin 6, hS.eigenvalues₀ i < hN.eigenvalues₀ i := by
  intro hlt
  have h2 := hlt 2
  rw [eigenvalues₀_scaledPrecond_diagExample_inv_mul hS,
    eigenvalues₀_nonscaledPrecond_diagExample_inv_mul hN] at h2
  norm_num at h2

/-- Existential counterexample showing all standing hypotheses (`A.PosDef`, `B.PosSemidef`,
`IsUnit Q`, `Q * Qᴴ = A`, `r < B.rank`, and `1 ≤ λ_i(Ŝ_r⁻¹ S) ≤ λ_i(S̃_r⁻¹ S)`) hold jointly
while the literal strict inequality at `preconditioning.tex:113` fails. -/
theorem erratum_preconditioning_line113_counterexample :
    ∃ (A B Q : Matrix (Fin 6) (Fin 6) ℝ) (r : ℕ)
      (hS : ((scaledPrecond Q B r)⁻¹ * (A + B)).IsHermitian)
      (hN : ((nonscaledPrecond A B r)⁻¹ * (A + B)).IsHermitian),
      A.PosDef ∧ B.PosSemidef ∧ IsUnit Q ∧ Q * Qᴴ = A ∧ r < B.rank ∧
        (∀ i : Fin 6, 1 ≤ hS.eigenvalues₀ i ∧ hS.eigenvalues₀ i ≤ hN.eigenvalues₀ i) ∧
        ¬ ∀ i : Fin 6, hS.eigenvalues₀ i < hN.eigenvalues₀ i :=
  ⟨diagExampleA, diagExampleB, diagExampleQ, 2,
    diagExample_scaledPrecond_inv_mul_posDef.isHermitian,
    diagExample_nonscaledPrecond_inv_mul_posDef.isHermitian,
    diagExampleA_posDef, diagExampleB_posSemidef, diagExampleQ_isUnit,
    diagExampleQ_mul_conjTranspose, by rw [diagExampleB_rank]; decide,
    (diagExample_precond_eigenvalues₀_comparison _ _).1,
    erratum_preconditioning_line113_diagonal_example _ _⟩

end DiagonalExample

/-! ### 5. Corollary 1: Scaled Identity Factor (`preconditioning.tex:139-147`) -/

section CorollaryOne

/-- **Scaled–unscaled coincidence (`cor:scaled_equals_nonscaled`)**: when `Q * Qᴴ = (α : 𝕜) • 1`
with `0 < α` and the rank-`r` truncation of `B` is uniquely separated (`r = 0`, `B.rank ≤ r`,
or `σ_r(B) < σ_{r-1}(B)`), the scaled and unscaled preconditioners coincide: `Ŝ_r = S̃_r`.
The spectral-gap hypothesis `hk` is necessary for general factors `Q` satisfying
`Q * Qᴴ = (α : 𝕜) • 1`: when singular values tie at the cutoff `r`,
`cor1_counterexample_unitary` refutes the literal gap-free claim. -/
theorem scaledPrecond_eq_nonscaledPrecond_of_smul_one {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {α : ℝ} (hα : 0 < α) {Q B : Matrix n n 𝕜}
    (hA : Q * Qᴴ = (α : 𝕜) • 1) (r : ℕ)
    (hk : r = 0 ∨ B.rank ≤ r ∨
      (toEuclideanLin B).singularValues r < (toEuclideanLin B).singularValues (r - 1)) :
    scaledPrecond Q B r = nonscaledPrecond ((α : 𝕜) • 1) B r := by
  let c : ℝ := Real.sqrt α
  have hα_ne : (α : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hα.ne'
  have hcc : (c : 𝕜) * (c : 𝕜) = (α : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hα.le]
  have hUm_mem : ((c : 𝕜)⁻¹ • Q) ∈ unitaryGroup n 𝕜 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, RCLike.star_def,
      map_inv₀, RCLike.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hA, smul_smul,
      ← _root_.mul_inv_rev, hcc, inv_mul_cancel₀ hα_ne, one_smul]
  let U : unitaryGroup n 𝕜 := ⟨(c : 𝕜)⁻¹ • Q, hUm_mem⟩
  have hQ_right : Q * ((α : 𝕜)⁻¹ • Qᴴ) = 1 := by
    rw [Matrix.mul_smul, hA, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]
  have hQ_left : ((α : 𝕜)⁻¹ • Qᴴ) * Q = 1 := by
    have hU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := Unitary.coe_star_mul_self U
    have hUeq : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = ((α : 𝕜)⁻¹ • Qᴴ) * Q := by
      change ((c : 𝕜)⁻¹ • Q)ᴴ * ((c : 𝕜)⁻¹ • Q) = _
      rw [conjTranspose_smul, RCLike.star_def, map_inv₀, RCLike.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, ← _root_.mul_inv_rev, hcc, Matrix.smul_mul]
    rwa [hUeq] at hU
  have hQ : IsUnit Q := ⟨⟨Q, (α : 𝕜)⁻¹ • Qᴴ, hQ_right, hQ_left⟩, rfl⟩
  have hQinv : Q⁻¹ = (α : 𝕜)⁻¹ • Qᴴ := Matrix.inv_eq_right_inv hQ_right
  have hconj_eq : ∀ M : Matrix n n 𝕜,
      Q⁻¹ * M * Q⁻¹ᴴ = ((α⁻¹ : ℝ) : 𝕜) • ((U : Matrix n n 𝕜)ᴴ * M * (U : Matrix n n 𝕜)) :=
    fun M ↦ by
      have hUval : (U : Matrix n n 𝕜) = (c : 𝕜)⁻¹ • Q := rfl
      simp only [hQinv, hUval, conjTranspose_smul, RCLike.star_def, map_inv₀, RCLike.conj_ofReal,
        conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hcinv : (c : 𝕜)⁻¹ * (c : 𝕜)⁻¹ = (α : 𝕜)⁻¹ := by rw [← _root_.mul_inv_rev, hcc]
      rw [hcinv, RCLike.algebraMap_eq_ofReal]
  have htrunc : (scaledMat Q B).truncatedSVD r =
      ((α⁻¹ : ℝ) : 𝕜) • ((U : Matrix n n 𝕜)ᴴ * B.truncatedSVD r * (U : Matrix n n 𝕜)) := by
    rw [scaledMat_def, hconj_eq B]
    exact truncatedSVD_smul_conj_unitary B (inv_pos.mpr hα) U hk
  rw [scaledPrecond_eq_precondFromFactor, htrunc, ← hconj_eq (B.truncatedSVD r),
    ← nonscaledPrecond_eq_precondFromFactor hQ hA r]

/-- Specialization of `cor:scaled_equals_nonscaled` to the implicit symmetric square-root factor
`Q = (Real.sqrt α : 𝕜) • 1` (`A^{1/2}`). Here the gap hypothesis `hk` arises solely because
`Matrix.truncatedSVD` selects a `Classical.choose` orthonormal singular basis across tied
singular values separately for `scaledMat Q B` and `B`, whereas the canonical tolerance-cutoff
SVD `Matrix.truncSvdTol` is unconditionally invariant across tied singular values (see
`truncSvdTol_scaledMat_sqrt_smul_one`). -/
theorem scaledPrecond_eq_nonscaledPrecond_of_eq_sqrt_smul_one {n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {α : ℝ} (hα : 0 < α) (B : Matrix n n 𝕜) (r : ℕ)
    (hk : r = 0 ∨ B.rank ≤ r ∨
      (toEuclideanLin B).singularValues r < (toEuclideanLin B).singularValues (r - 1)) :
    scaledPrecond ((Real.sqrt α : 𝕜) • (1 : Matrix n n 𝕜)) B r =
      nonscaledPrecond ((α : 𝕜) • (1 : Matrix n n 𝕜)) B r := by
  have hA : ((Real.sqrt α : 𝕜) • (1 : Matrix n n 𝕜)) *
      ((Real.sqrt α : 𝕜) • (1 : Matrix n n 𝕜))ᴴ = (α : 𝕜) • 1 := by
    rw [conjTranspose_smul, conjTranspose_one, RCLike.star_def, RCLike.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← RCLike.ofReal_mul,
      Real.mul_self_sqrt hα.le]
  exact scaledPrecond_eq_nonscaledPrecond_of_smul_one hα hA r hk

/-- For the symmetric square root `Q = (Real.sqrt α : 𝕜) • 1`, the canonical tolerance-cutoff
SVD `Matrix.truncSvdTol` is unconditionally equivariant even across tied singular values. -/
theorem truncSvdTol_scaledMat_sqrt_smul_one {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 0 < α) (B : Matrix n n 𝕜) (tol : ℝ) :
    (scaledMat ((Real.sqrt α : 𝕜) • (1 : Matrix n n 𝕜)) B).truncSvdTol (α⁻¹ * tol) =
      (α⁻¹ : 𝕜) • B.truncSvdTol tol := by
  let Q : Matrix n n 𝕜 := (Real.sqrt α : 𝕜) • (1 : Matrix n n 𝕜)
  have hcc : (Real.sqrt α : 𝕜) * (Real.sqrt α : 𝕜) = (α : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hα.le]
  have hQinv : Q⁻¹ = ((Real.sqrt α : 𝕜)⁻¹) • (1 : Matrix n n 𝕜) :=
    Matrix.inv_eq_right_inv <| by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'), one_smul]
  have hscaled : scaledMat Q B = (α⁻¹ : 𝕜) • B := by
    rw [scaledMat_def, hQinv, conjTranspose_smul, conjTranspose_one, RCLike.star_def, map_inv₀,
      RCLike.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, ← _root_.mul_inv_rev, hcc]
  rw [hscaled]
  rcases le_or_gt tol 0 with htol | htol
  · have htol' : α⁻¹ * tol ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hα).le htol
    rw [Matrix.truncSvdTol_eq_self_of_nonpos _ htol', Matrix.truncSvdTol_eq_self_of_nonpos _ htol]
  · simpa [OneMemClass.coe_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      RCLike.ofReal_inv] using
      truncSvdTol_smul_conj_unitary (inv_pos.mpr hα) (1 : unitaryGroup n 𝕜) htol

/-- Unconditional specialization of `cor:scaled_equals_nonscaled` when `A = 1` and `Q = 1`
(no spectral gap assumption is needed because `scaledMat 1 B = B`). -/
theorem scaledPrecond_eq_nonscaledPrecond_of_eq_one {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (B : Matrix n n 𝕜) (r : ℕ) :
    scaledPrecond (1 : Matrix n n 𝕜) B r = nonscaledPrecond (1 : Matrix n n 𝕜) B r := by
  rw [scaledPrecond_def, nonscaledPrecond_def, scaledMat_def, inv_one, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- **Disproof of literal `cor:scaled_equals_nonscaled` (`preconditioning.tex:139-147`)**:
for a general factor `Q` satisfying `Q * Qᴴ = α • 1` with `0 < α` (here `α = 1`, `B = 1`,
`r = 1`, and `Q = !![0, -1; 1, 0]`), the singular values of `B` tie at the cutoff `r = 1` and
`scaledPrecond Q B r ≠ nonscaledPrecond (α • 1) B r` regardless of which rank-1 singular
projection `Matrix.truncatedSVD` selects. -/
theorem cor1_counterexample_unitary :
    ∃ (α : ℝ) (Q B : Matrix (Fin 2) (Fin 2) ℝ) (r : ℕ),
      0 < α ∧ IsUnit Q ∧ B.PosSemidef ∧ Q * Qᴴ = α • 1 ∧
        scaledPrecond Q B r ≠ nonscaledPrecond (α • 1) B r := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -1; 1, 0]
  have hQQh : Q * Qᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hQhQ : Qᴴ * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨1, Q, 1, 1, zero_lt_one, ⟨⟨Q, Qᴴ, hQQh, hQhQ⟩, rfl⟩, PosDef.one.posSemidef,
    by simpa using hQQh, fun heq ↦ ?_⟩
  let P : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ).truncatedSVD 1
  have hscaled : scaledMat Q (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [scaledMat_def, Matrix.inv_eq_right_inv hQQh, conjTranspose_conjTranspose, Matrix.mul_one,
      hQhQ]
  have hcomm : Q * P = P * Q := by
    rw [scaledPrecond_def, nonscaledPrecond_def, hscaled, one_smul] at heq
    have hQPQ : Q * P * Qᴴ = P := add_left_cancel <| (by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQQh] :
        Q * (1 + P) * Qᴴ = 1 + Q * P * Qᴴ).symm.trans heq
    rw [← Matrix.mul_one (Q * P), ← hQhQ, ← Matrix.mul_assoc (Q * P), hQPQ]
  have hP : P.PosSemidef := posSemidef_truncatedSVD PosDef.one.posSemidef 1
  have hP10 : P 1 0 = P 0 1 := by simpa using congrFun (congrFun hP.isHermitian.eq 0) 1
  have h00 := congrFun (congrFun hcomm 0) 0
  have h01 := congrFun (congrFun hcomm 0) 1
  simp only [Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
  have hP01 : P 0 1 = 0 := by linarith
  have hP10' : P 1 0 = 0 := by linarith
  have h1_eig : ∀ i : Fin (Fintype.card (Fin 2)),
      (PosDef.one (n := Fin 2) (R := ℝ)).posSemidef.isHermitian.eigenvalues₀ i = 1 := fun i ↦ by
    rw [eigenvalues₀_eq_of_eq_diagonal (PosDef.one (n := Fin 2) (R := ℝ)).posSemidef.isHermitian
      diagonal_one.symm (Equiv.refl (Fin 2)) (fun _ _ _ ↦ le_rfl)]; rfl
  have hP_eig : ∀ i : Fin (Fintype.card (Fin 2)),
      hP.isHermitian.eigenvalues₀ i = if (i : ℕ) < 1 then 1 else 0 := fun i ↦ by
    change (posSemidef_truncatedSVD
      (PosDef.one (n := Fin 2) (R := ℝ)).posSemidef 1).isHermitian.eigenvalues₀ i = _
    rw [eigenvalues₀_truncatedSVD PosDef.one.posSemidef 1 i, h1_eig i]
  let c : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)
  let φ : Fin 2 ≃ Fin 2 := c.symm.trans (Fintype.equivOfCardEq (Fintype.card_fin 2))
  have htrace : P.trace = 1 := by
    rw [hP.isHermitian.trace_eq_sum_eigenvalues]; simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [← Fintype.sum_equiv φ _ _ fun j ↦
      (hP.isHermitian.eigenvalues_apply_equivOfCardEq (c.symm j)).symm,
      Fin.sum_univ_two, hP_eig (c.symm 0), hP_eig (c.symm 1)]; simp [c]
  have hdet : P.det = 0 := by
    rw [hP.isHermitian.det_eq_prod_eigenvalues]; simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [← Fintype.prod_equiv φ _ _ fun j ↦
      (hP.isHermitian.eigenvalues_apply_equivOfCardEq (c.symm j)).symm,
      Fin.prod_univ_two, hP_eig (c.symm 0), hP_eig (c.symm 1)]; simp [c]
  rw [Matrix.trace_fin_two] at htrace; rw [Matrix.det_fin_two, hP01, hP10'] at hdet; nlinarith

end CorollaryOne

/-! ### 6. Woodbury Identity (`eq:woodbury`, `preconditioning.tex:500-507`) -/

section Woodbury

/-- Matrix inversion identity `(I + F Fᴴ)⁻¹ = I - F (I + Fᴴ F)⁻¹ Fᴴ` (`eq:woodbury`). -/
theorem one_add_mul_conjTranspose_inv_eq_woodbury {n m 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] (F : Matrix n m 𝕜) :
    (1 + F * Fᴴ)⁻¹ = 1 - F * (1 + Fᴴ * F)⁻¹ * Fᴴ := by
  simpa only [Matrix.mul_one, Matrix.one_mul, inv_one] using
    (Matrix.PosDef.one (n := n) (R := 𝕜)).woodbury_inv_eq_sub'
      (Matrix.PosDef.one (n := m) (R := 𝕜)) F

/-- Woodbury inverse formula for the scaled preconditioner `Ŝ_r⁻¹` when `G_r = F Fᴴ`
(`preconditioning.tex:500-507`). -/
theorem scaledPrecond_inv_woodbury {n m 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) (hB : B.PosSemidef)
    {r : ℕ} {F : Matrix n m 𝕜} (hF : (scaledMat Q B).truncatedSVD r = F * Fᴴ) :
    (scaledPrecond Q B r)⁻¹ = Q⁻¹ᴴ * (1 - F * (1 + Fᴴ * F)⁻¹ * Fᴴ) * Q⁻¹ := by
  rw [scaledPrecond_inv hQ hB r, hF, one_add_mul_conjTranspose_inv_eq_woodbury]

end Woodbury

end Papers.arxiv_2304_12162

end
