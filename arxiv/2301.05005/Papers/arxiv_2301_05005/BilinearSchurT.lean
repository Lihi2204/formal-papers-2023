module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Christensen, "Bilinear forms, Schur
   multipliers, complete boundedness and duality", arXiv:2301.05005,
   https://arxiv.org/abs/2301.05005, DOI: https://doi.org/10.7146/math.scand.a-140205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05005.SchurFactorization

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Complete Boundedness and Exact-Rank Factorization of the Bilinear Schur Operator `T_X`

Formalization of Theorem , Corollary , Proposition  (with
its following Remark), and padding invariance for `T_X : (Fin m → ℂ) × (ℂ^n →L[ℂ] ℂ^m) →
(ℂ^n →L[ℂ] ℂ^1)` from Erik Christensen, *Bilinear forms, Schur multipliers, complete boundedness and
duality* (`arXiv:2301.05005`, `main.tex`), proved under standard
Lean axioms:

- **Amplification bound & Stinespring**: `isOpCompletelyBounded_bilinT`,
  `opCbNorm_bilinT_diagonal_conjTranspose_mul_le`, `stinespring_bilinT_diagonal_conjTranspose_mul`.
- **Exact-rank factorization, `‖bilinT X‖ = (bilinT X).opCbNorm`, padding & unit ball**:
  `exists_exact_rank_bilinT_factorization`, `norm_bilinT_eq_opCbNorm`, `opCbNorm_bilinT_padMatrix`,
  `norm_bilinT_padMatrix`, `exists_exact_rank_bilinT_factorization_stinespring`,
  `opCbNorm_bilinT_le_one_iff_exists_factorization`, `opCbNorm_bilinT_le_one_iff_exists_any_dim`.

## Source correspondence

- `main.tex`:
  - Section 2, Theorem : `isOpCompletelyBounded_bilinT`,
    `opCbNorm_bilinT_diagonal_conjTranspose_mul_le`,
    `stinespring_bilinT_diagonal_conjTranspose_mul`,
    `exists_exact_rank_bilinT_factorization`, `opCbNorm_bilinT_padMatrix`,
    `norm_bilinT_padMatrix`, `exists_exact_rank_bilinT_factorization_stinespring`.
  - Section 3, Proposition  and following Remark:
    `opCbNorm_bilinT_le_one_iff_exists_factorization`, `opCbNorm_bilinT_le_one_iff_exists_any_dim`.
  - Section 3, Corollary : `norm_bilinT_eq_opCbNorm`.

## Formalization Notes

None.
-/

public section

open ContinuousMultilinearMap (BilinDom)
open scoped InnerProductSpace Matrix ComplexOrder

namespace Papers.arxiv_2301_05005

noncomputable section

/-! ### Amplification Upper Bound and Stinespring Factorization for `bilinT` -/

section UpperBoundAndStinespring

private lemma blockCLM_comp {N : ℕ} {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    [NormedAddCommGroup H₃] [NormedSpace ℂ H₃]
    (U : Matrix (Fin N) (Fin N) (H₂ →L[ℂ] H₃)) (V : Matrix (Fin N) (Fin N) (H₁ →L[ℂ] H₂)) :
    ContinuousLinearMap.blockCLM (Matrix.of fun p q ↦ ∑ s : Fin N, (U p s).comp (V s q)) =
      (ContinuousLinearMap.blockCLM U).comp (ContinuousLinearMap.blockCLM V) := by
  ext ξ p
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.blockCLM_apply, Matrix.of_apply,
    FunLike.coe_sum, Finset.sum_apply, map_sum]
  exact Finset.sum_comm

private lemma norm_blockCLM_map_comp_le {N : ℕ} {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    [NormedAddCommGroup H₃] [NormedSpace ℂ H₃]
    (T : H₂ →L[ℂ] H₃) (M : Matrix (Fin N) (Fin N) (H₁ →L[ℂ] H₂)) :
    ‖ContinuousLinearMap.blockCLM (M.map fun S ↦ T.comp S)‖ ≤
      ‖T‖ * ‖ContinuousLinearMap.blockCLM M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    ∑ p : Fin N, ‖ContinuousLinearMap.blockCLM (M.map fun S ↦ T.comp S) ξ p‖ ^ 2
        = ∑ p : Fin N, ‖T (ContinuousLinearMap.blockCLM M ξ p)‖ ^ 2 :=
          Finset.sum_congr rfl fun p _ ↦ by simp [ContinuousLinearMap.blockCLM_apply, map_sum]
    _ ≤ ∑ p : Fin N, (‖T‖ * ‖ContinuousLinearMap.blockCLM M ξ p‖) ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
    _ = ‖T‖ ^ 2 * ‖ContinuousLinearMap.blockCLM M ξ‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
    _ ≤ (‖T‖ * ‖ContinuousLinearMap.blockCLM M‖ * ‖ξ‖) ^ 2 := by
          have h := pow_le_pow_left₀ (norm_nonneg _)
            ((ContinuousLinearMap.blockCLM M).le_opNorm ξ) 2
          nlinarith [sq_nonneg ‖T‖]

private lemma bilinT_diagonal_mul_pair {m n : ℕ} (γ : EuclideanSpace ℂ (Fin m))
    (Y : Matrix (Fin m) (Fin n) ℂ) (a : Fin m → ℂ)
    (B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    bilinT (Matrix.diagonal γ.ofLp * Y) (BilinDom.pair a B) =
      ((rectCLM (rowVec γ)).comp (diagCStarRep m a)).comp (schurS Y B) := by
  rw [bilinT_pair, schurS_apply, diagCStarRep_apply, rectCLM_mul, rectCLM_mul]
  refine congrArg rectCLM (Matrix.ext fun r j ↦ ?_)
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [rowVec_apply, Matrix.hadamard_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring

private lemma norm_opMatrixAmplify_bilinT_diagonal_mul_le {m n : ℕ}
    (γ : EuclideanSpace ℂ (Fin m)) (Y : Matrix (Fin m) (Fin n) ℂ) (N : ℕ) :
    ‖(bilinT (Matrix.diagonal γ.ofLp * Y)).opMatrixAmplify N‖ ≤
      ‖γ‖ * Y.schurMultiplierNorm := by
  refine ((bilinT (Matrix.diagonal γ.ofLp * Y)).opMatrixAmplify N).opNorm_le_bound
    (mul_nonneg (norm_nonneg γ) Y.schurMultiplierNorm_nonneg) fun V ↦ ?_
  let A : OpMatrix ℂ N N (Fin m → ℂ) := V 0
  let B : OpMatrix ℂ N N (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) := V 1
  have hV : V = BilinDom.pairOpMatrix ℂ N A B := by funext r; fin_cases r <;> rfl
  have hprod : ∏ r : Fin 2, ‖BilinDom.pairOpMatrix ℂ N A B r‖ = ‖A‖ * ‖B‖ := by
    rw [Fin.prod_univ_two]; rfl
  rw [hV, hprod, OpMatrix.norm_def, ContinuousLinearMap.matrixNorm_apply]
  let U := (A.toMatrix.map (diagCStarRep m)).map fun S ↦ (rectCLM (rowVec γ)).comp S
  let W := B.toMatrix.map (schurS Y)
  have hmat :
      ((bilinT (Matrix.diagonal γ.ofLp * Y)).opMatrixAmplify N
          (BilinDom.pairOpMatrix ℂ N A B)).toMatrix =
        Matrix.of fun p q ↦ ∑ s : Fin N, (U p s).comp (W s q) := by
    refine Matrix.ext fun p q ↦ ?_
    rw [ContinuousMultilinearMap.opMatrixAmplify_two_apply]
    simp only [Matrix.of_apply, U, W, Matrix.map_apply]
    exact Finset.sum_congr rfl fun s _ ↦
      bilinT_diagonal_mul_pair γ Y (A.toMatrix p s) (B.toMatrix s q)
  have hU : ‖ContinuousLinearMap.blockCLM U‖ ≤ ‖γ‖ * ‖A‖ :=
    (norm_blockCLM_map_comp_le _ _).trans_eq <| by
      rw [norm_rectCLM_eq_l2OpNorm, l2OpNorm_rowVec, ← ContinuousLinearMap.matrixNorm_apply,
        matrixNorm_map_diagCStarRep, OpMatrix.norm_def]
  have hW : ‖ContinuousLinearMap.blockCLM W‖ ≤ Y.schurMultiplierNorm * ‖B‖ := by
    rw [show ‖ContinuousLinearMap.blockCLM W‖ = ‖(schurS Y).opAmplify N N B‖ by
      rw [OpMatrix.norm_def, ContinuousLinearMap.toMatrix_opAmplify,
        ContinuousLinearMap.matrixNorm_apply]]
    exact (((schurS Y).opAmplify N N).le_opNorm B).trans <|
      (mul_le_mul_of_nonneg_right ((schurS Y).norm_opAmplify_le_cbNorm
        (isCompletelyBounded_schurS Y) N N) (norm_nonneg B)).trans_eq (by rw [cbNorm_schurS_eq])
  rw [hmat, blockCLM_comp]
  exact ((ContinuousLinearMap.blockCLM U).opNorm_comp_le _).trans <|
    (mul_le_mul hU hW (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Every finite bilinear Schur operator `bilinT X` is completely bounded as an operator-valued
bilinear map. -/
theorem isOpCompletelyBounded_bilinT {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (bilinT X).IsOpCompletelyBounded := by
  let ones : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  rw [ContinuousMultilinearMap.isOpCompletelyBounded_iff_exists_bound]
  refine ⟨‖ones‖ * X.schurMultiplierNorm,
    mul_nonneg (norm_nonneg ones) X.schurMultiplierNorm_nonneg, fun N ↦ ?_⟩
  conv_lhs => rw [← show Matrix.diagonal ones.ofLp * X = X by ext i j; simp [ones]]
  exact norm_opMatrixAmplify_bilinT_diagonal_mul_le ones X N

/-- Upper bound for the completely bounded norm of `bilinT` on a diagonal-Gram product:
`(bilinT (Matrix.diagonal γ.ofLp * Lᴴ * R)).opCbNorm ≤ ‖γ‖ * L.maxColEuclideanNorm *
R.maxColEuclideanNorm`. -/
theorem opCbNorm_bilinT_diagonal_conjTranspose_mul_le {l m n : ℕ}
    (γ : EuclideanSpace ℂ (Fin m)) (L : Matrix (Fin l) (Fin m) ℂ)
    (R : Matrix (Fin l) (Fin n) ℂ) :
    (bilinT (Matrix.diagonal γ.ofLp * Lᴴ * R)).opCbNorm ≤
      ‖γ‖ * L.maxColEuclideanNorm * R.maxColEuclideanNorm := by
  rw [ContinuousMultilinearMap.opCbNorm_le_iff (isOpCompletelyBounded_bilinT _)
    (mul_nonneg (mul_nonneg (norm_nonneg γ) L.maxColEuclideanNorm_nonneg)
      R.maxColEuclideanNorm_nonneg)]
  intro N; rw [Matrix.mul_assoc, mul_assoc]
  exact (norm_opMatrixAmplify_bilinT_diagonal_mul_le γ (Lᴴ * R) N).trans
    (mul_le_mul_of_nonneg_left (schurMultiplierNorm_conjTranspose_mul_le L R) (norm_nonneg γ))

/-- Square Stinespring factorization for `bilinT (diagonal γ * Lᴴ * R)` on `ℂ^k`:
`T_X(a, B) = (γ_-) ∘ Δ_k(a) ∘ (V^* ∘ λ(Lᴴ)) ∘ ρ(B) ∘ (λ(R) ∘ V)`. -/
lemma stinespring_bilinT_diagonal_conjTranspose_mul (k : ℕ)
    (γ : EuclideanSpace ℂ (Fin k)) (L R B : Matrix (Fin k) (Fin k) ℂ) (a : Fin k → ℂ) :
    bilinT (Matrix.diagonal γ.ofLp * Lᴴ * R) (BilinDom.pair a (rectCLM B)) =
      (rectCLM (rowVec γ)).comp
        ((diagCStarRep k a).comp
          (((ContinuousLinearMap.adjoint (stinespringV k)).comp (stinespringLam k Lᴴ)).comp
            ((stinespringRho k B).comp ((stinespringLam k R).comp (stinespringV k))))) := by
  rw [Matrix.mul_assoc, bilinT_diagonal_mul_pair, stinespring_schurS_conjTranspose_mul]; rfl

end UpperBoundAndStinespring

/-! ### Hahn–Banach SDP Factorization from the Ordinary Norm `‖bilinT X‖` -/

section SeparationFactorization

private lemma posSemidef_diag_re_nonneg {ι : Type*} {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    (i : ι) : 0 ≤ Complex.re (M i i) := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := i))).1

private lemma posSemidef_norm_diag_eq_re {ι : Type*} {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    (i : ι) : ‖M i i‖ = Complex.re (M i i) := by
  have heq : M i i = ((Complex.re (M i i) : ℝ) : ℂ) :=
    Complex.ext rfl ((Complex.nonneg_iff.mp (hM.diag_nonneg (i := i))).2).symm
  conv_lhs => rw [heq]
  rw [Complex.norm_real, Real.norm_of_nonneg (posSemidef_diag_re_nonneg hM i)]

private lemma posSemidef_convex {ι : Type*} : Convex ℝ { M : Matrix ι ι ℂ | M.PosSemidef } :=
  fun _ hA _ hB _ _ ha hb _ ↦
    (hA.smul (RCLike.ofReal_nonneg.mpr ha)).add (hB.smul (RCLike.ofReal_nonneg.mpr hb))

private lemma isCompact_posSemidef_of_diag_le {ι : Type*} {S : Set (Matrix ι ι ℂ)} {c : ℝ}
    (hS : IsClosed S) (hbound : ∀ M ∈ S, M.PosSemidef ∧ ∀ i, Complex.re (M i i) ≤ c) :
    IsCompact S :=
  (isCompact_univ_pi fun _ : ι ↦ isCompact_univ_pi fun _ : ι ↦
    isCompact_closedBall (0 : ℂ) c).of_isClosed_subset hS fun M hM i _ j _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hbound M hM).1.norm_le_of_norm_apply_self_le
      (fun k ↦ by rw [posSemidef_norm_diag_eq_re (hbound M hM).1 k]; exact (hbound M hM).2 k) i j

private lemma re_conjTranspose_mul_diag {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℂ) (j : Fin n) :
    Complex.re ((Mᴴ * M) j j) = ∑ k : Fin d, ‖M k j‖ ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma exists_posSemidef_strict_sep {ι : Type*} [Fintype ι]
    (K : Set (Matrix ι ι ℂ)) (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hdisj : Disjoint K { M : Matrix ι ι ℂ | M.PosSemidef }) :
    ∃ (H : Matrix ι ι ℂ) (u : ℝ),
      H.PosSemidef ∧ u < 0 ∧ ∀ M ∈ K, M.IsHermitian → Complex.re (M * H).trace < u := by
  classical
  let E' := EuclideanSpace ℂ (ι × ι)
  let piEquiv := PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι × ι ↦ ℂ)
  let e : Matrix ι ι ℂ ≃L[ℂ] E' :=
    { toFun := fun M ↦ WithLp.toLp 2 fun p : ι × ι ↦ M p.1 p.2
      invFun := fun v ↦ Matrix.of fun i j ↦ v.ofLp (i, j)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      continuous_toFun := piEquiv.symm.continuous.comp
        (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply (i, j)).comp piEquiv.continuous }
  have hinner (A B : Matrix ι ι ℂ) : ⟪e A, e B⟫_ℂ = (Aᴴ * B).trace := by
    rw [PiLp.inner_apply, ← Finset.univ_product_univ, Finset.sum_product, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.inner_apply, ← RCLike.star_def]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have : LocallyConvexSpace ℝ E' := NormedSpace.toLocallyConvexSpace' (𝕜 := ℂ) (E := E')
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := RCLike.geometric_hahn_banach_compact_closed (𝕜 := ℂ)
    (hK_conv.linear_image (e.toLinearMap.restrictScalars ℝ)) (hK_comp.image e.continuous)
    (posSemidef_convex.linear_image (e.toLinearMap.restrictScalars ℝ))
    (e.toHomeomorph.isClosed_image.mpr isClosed_setOfPred_posSemidef)
    (Set.disjoint_image_of_injective e.injective hdisj)
  have hv_neg : v < 0 := by simpa [map_zero] using hfv (e 0) ⟨0, Matrix.PosSemidef.zero, rfl⟩
  have hf_nonneg (B : Matrix ι ι ℂ) (hB : B.PosSemidef) : 0 ≤ Complex.re (f (e B)) := by
    by_contra hneg; push Not at hneg
    let t : ℝ := (v - 1) / Complex.re (f (e B))
    have ht : 0 ≤ t := (div_pos_of_neg_of_neg (by linarith) hneg).le
    have hlt := hfv (e ((t : ℂ) • B)) ⟨(t : ℂ) • B, hB.smul (RCLike.ofReal_nonneg.mpr ht), rfl⟩
    rw [map_smul, map_smul, smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul,
      div_mul_cancel₀ _ hneg.ne] at hlt; linarith
  let H₀ : Matrix ι ι ℂ := e.symm ((InnerProductSpace.toDual ℂ E').symm f)
  have hf_eq (M : Matrix ι ι ℂ) : f (e M) = (H₀ᴴ * M).trace := by
    rw [← hinner, show e H₀ = (InnerProductSpace.toDual ℂ E').symm f from e.apply_symm_apply _,
      ← InnerProductSpace.toDual_apply_apply, (InnerProductSpace.toDual ℂ E').apply_symm_apply]
  let H : Matrix ι ι ℂ := ((2⁻¹ : ℝ) : ℂ) • (H₀ + H₀ᴴ)
  have hH_herm : H.IsHermitian := by
    dsimp [H]; rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, star_trivial, add_comm]
  have hrepr (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
      Complex.re (M * H).trace = Complex.re (f (e M)) := by
    have hconj : (M * H₀).trace = star (H₀ᴴ * M).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hM.eq]
    rw [show (M * H).trace = ((2⁻¹ : ℝ) : ℂ) * ((M * H₀).trace + (H₀ᴴ * M).trace) by
      simp only [H, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
        smul_eq_mul, Matrix.trace_mul_comm M H₀ᴴ],
      hconj, hf_eq, Complex.re_ofReal_mul, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hH_psd : H.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH_herm, fun x ↦ ?_⟩
    let A : Matrix (Fin 1) ι ℂ := Matrix.of fun _ b ↦ star (x b)
    have hB_psd : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
    have htrace : (Aᴴ * A * H).trace = star x ⬝ᵥ (H *ᵥ x) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A, Matrix.conjTranspose_apply,
        Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, star_star,
        dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have him : (star x ⬝ᵥ (H *ᵥ x)).im = 0 := Complex.conj_eq_iff_im.mp <| by
      rw [← Complex.star_def, ← Matrix.star_dotProduct, Matrix.star_mulVec, hH_herm.eq,
        Matrix.dotProduct_mulVec]
    rw [Complex.nonneg_iff]
    exact ⟨by rw [← htrace, hrepr _ hB_psd.isHermitian]; exact hf_nonneg _ hB_psd, him.symm⟩
  exact ⟨H, u, hH_psd, huv.trans hv_neg, fun M hMK hMh ↦ by
    rw [hrepr M hMh]; exact hfu (e M) ⟨M, hMK, rfl⟩⟩

private lemma exists_fromBlocks_gram_factor {m n : ℕ}
    {M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ} (hM : M.PosSemidef) :
    ∃ (U : Matrix (Fin (m + n)) (Fin m) ℂ) (V : Matrix (Fin (m + n)) (Fin n) ℂ),
      M = Matrix.fromBlocks (Uᴴ * U) (Uᴴ * V) (Vᴴ * U) (Vᴴ * V) := by
  obtain ⟨W₀, hW₀⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hM
  refine ⟨Matrix.of fun k i ↦ W₀ (finSumFinEquiv.symm k) (Sum.inl i),
    Matrix.of fun k j ↦ W₀ (finSumFinEquiv.symm k) (Sum.inr j), ?_⟩
  rw [hW₀]; ext (i | j) (i' | j') <;>
    exact (Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ ↦ rfl).symm

private lemma exists_opNorm_diagonal_of_trace_posSemidef_le {d n : ℕ} (hn : 0 < n)
    (V : Matrix (Fin d) (Fin n) ℂ) {α : ℝ} (hα : 0 ≤ α)
    (hV : ∀ E : Matrix (Fin n) (Fin n) ℂ, E.PosSemidef →
      (∀ j : Fin n, Complex.re (E j j) ≤ 1) → Complex.re (E * (Vᴴ * V)).trace ≤ α) :
    ∃ (V₀ : Matrix (Fin d) (Fin n) ℂ) (ζ : EuclideanSpace ℂ (Fin n)),
      V = V₀ * Matrix.diagonal ζ.ofLp ∧ Matrix.l2OpNorm V₀ ≤ 1 ∧ ‖ζ‖ ^ 2 = α := by
  let Δ : Set (Fin n → ℝ) := { p | (∀ j, 0 ≤ p j) ∧ ∑ j : Fin n, p j = 1 }
  have hΔ_conv : Convex ℝ Δ := fun _ ⟨hp0, hpsum⟩ _ ⟨hq0, hqsum⟩ _ _ ha hb hab ↦
    ⟨fun j ↦ add_nonneg (mul_nonneg ha (hp0 j)) (mul_nonneg hb (hq0 j)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hpsum, hqsum, mul_one, hab]⟩
  have hΔ_comp : IsCompact Δ :=
    (isCompact_univ_pi fun _ : Fin n ↦ isCompact_closedBall (0 : ℝ) 1).of_isClosed_subset
      ((show IsClosed { p : Fin n → ℝ | ∀ j, 0 ≤ p j } by
          rw [Set.ofPred_forall]
          exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const))
      fun p ⟨hp0, hpsum⟩ j _ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (hp0 j)]
        exact (Finset.single_le_sum (fun k _ ↦ hp0 k) (Finset.mem_univ j)).trans_eq hpsum
  let ψ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ :=
    fun p ↦ Matrix.diagonal fun j ↦ ((α * p j : ℝ) : ℂ)
  let φ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ := fun p ↦ -(Vᴴ * V) + ψ p
  have hφ_cont : Continuous φ := Continuous.add continuous_const <|
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      by_cases hij : i = j
      · subst hij; simpa only [ψ, Matrix.diagonal_apply_eq] using by fun_prop
      · simp only [ψ, Matrix.diagonal_apply_ne _ hij]; exact continuous_const
  have hK₁_conv : Convex ℝ (φ '' Δ) := by
    have hψ_lin : IsLinearMap ℝ ψ := ⟨fun _ _ ↦ by
      ext i j; by_cases hij : i = j <;> simp [ψ, hij, mul_add], fun _ _ ↦ by
      ext i j; by_cases hij : i = j <;> simp [ψ, hij, Complex.real_smul, mul_left_comm]⟩
    change Convex ℝ (((fun M ↦ -(Vᴴ * V) + M) ∘ ψ) '' Δ); rw [Set.image_comp]
    exact (hΔ_conv.is_linear_image hψ_lin).translate (-(Vᴴ * V))
  have hnot_disj : ¬ Disjoint (φ '' Δ) { M : Matrix (Fin n) (Fin n) ℂ | M.PosSemidef } := by
    intro hdisj
    obtain ⟨E, u, hE_psd, hu_neg, hE_sep⟩ :=
      exists_posSemidef_strict_sep _ hK₁_conv (hΔ_comp.image hφ_cont) hdisj
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ Complex.re (E j j))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let M_E : ℝ := Complex.re (E j₀ j₀); let p₀ : Fin n → ℝ := Pi.single j₀ 1
    have hp₀ : p₀ ∈ Δ := ⟨fun j ↦ by by_cases h : j = j₀ <;> simp [p₀, h], by simp [p₀]⟩
    have hlt0 : α * M_E - Complex.re (E * (Vᴴ * V)).trace < u := by
      have hlt := hE_sep (φ p₀) ⟨p₀, hp₀, rfl⟩ <|
        (Matrix.posSemidef_conjTranspose_mul_self V).isHermitian.neg.add (by
          ext i j; by_cases hij : i = j
          · subst hij; simp [ψ]
          · simp [ψ, Matrix.conjTranspose_apply, hij, Ne.symm hij])
      rw [show φ p₀ * E = -(Vᴴ * V * E) + ψ p₀ * E by simp [φ, Matrix.add_mul], Matrix.trace_add,
        Matrix.trace_neg, Complex.add_re, Complex.neg_re, Matrix.trace_mul_comm (Vᴴ * V) E,
        show Complex.re (ψ p₀ * E).trace = α * M_E by
          simp [ψ, Matrix.trace, Matrix.diagonal_mul, Complex.re_sum, p₀, Pi.single_apply, M_E]]
        at hlt
      linarith
    have hME_pos : 0 < M_E := by
      by_contra hle; push Not at hle
      have hE0 : E = 0 := Matrix.ext fun i j ↦ norm_le_zero_iff.mp <|
        hE_psd.norm_le_of_norm_apply_self_le
          (fun k ↦ by rw [posSemidef_norm_diag_eq_re hE_psd k]; exact (hj₀ k (by simp)).trans hle)
          i j
      simp [M_E, hE0] at hlt0; linarith
    have hbound := hV (((M_E⁻¹ : ℝ) : ℂ) • E)
      (hE_psd.smul (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hME_pos.le))) fun j ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
        exact (mul_le_mul_of_nonneg_left (hj₀ j (Finset.mem_univ j))
          (inv_nonneg.mpr hME_pos.le)).trans_eq (inv_mul_cancel₀ hME_pos.ne')
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hbound
    have h := mul_le_mul_of_nonneg_left hbound hME_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hME_pos.ne', one_mul] at h; linarith
  obtain ⟨_, ⟨p, ⟨hp0, hpsum⟩, rfl⟩, hpsd⟩ := Set.not_disjoint_iff.mp hnot_disj
  let ζ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ ((Real.sqrt (α * p j) : ℝ) : ℂ)
  let V₀ : Matrix (Fin d) (Fin n) ℂ :=
    Matrix.of fun k j ↦ if α * p j = 0 then 0 else V k j / ((Real.sqrt (α * p j) : ℝ) : ℂ)
  refine ⟨V₀, ζ, ?_, ?_, ?_⟩
  · ext k j; rw [Matrix.mul_diagonal]
    by_cases hj : α * p j = 0
    · have hcol0 : ∑ k' : Fin d, ‖V k' j‖ ^ 2 = 0 := by
        have hdiag := posSemidef_diag_re_nonneg hpsd j
        simp only [φ, ψ, Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq,
          Complex.add_re, Complex.neg_re, Complex.ofReal_re, hj, add_zero,
          re_conjTranspose_mul_diag] at hdiag
        exact le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hVkj : V k j = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hcol0 k (Finset.mem_univ k)
      simp [V₀, hj, hVkj]
    · have hpos : 0 < Real.sqrt (α * p j) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (mul_nonneg hα (hp0 j)) (Ne.symm hj))
      simp only [V₀, ζ, Matrix.of_apply, hj, ↓reduceIte,
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  · rw [← norm_rectCLM_eq_l2OpNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let y : Fin n → ℂ :=
      fun j ↦ if α * p j = 0 then 0 else x.ofLp j / ((Real.sqrt (α * p j) : ℝ) : ℂ)
    have hact (k : Fin d) : (rectCLM V₀ x).ofLp k = (V *ᵥ y) k := by
      simp only [rectCLM_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : α * p j = 0
      · simp [V₀, y, hj]
      · simp only [V₀, y, Matrix.of_apply, hj, ↓reduceIte]; ring
    have hquad : 0 ≤ Complex.re (star y ⬝ᵥ (φ p *ᵥ y)) :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 y)).1
    have hLHS : ‖rectCLM V₀ x‖ ^ 2 = Complex.re (star y ⬝ᵥ ((Vᴴ * V) *ᵥ y)) := by
      rw [EuclideanSpace.norm_sq_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.star_mulVec]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re, hact]
    have hdiag_quad : Complex.re (star y ⬝ᵥ (ψ p *ᵥ y)) ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [ψ, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show Complex.re (star (y j) * (((α * p j : ℝ) : ℂ) * y j)) = (α * p j) * ‖y j‖ ^ 2 by
        rw [show star (y j) * (((α * p j : ℝ) : ℂ) * y j) = (((α * p j) * ‖y j‖ ^ 2 : ℝ) : ℂ) by
          push_cast; rw [← Complex.conj_mul']; simp only [Complex.star_def]; ring,
          Complex.ofReal_re]]
      by_cases hj : α * p j = 0
      · simp [y, hj]
      · have hpos : 0 < α * p j := lt_of_le_of_ne (mul_nonneg hα (hp0 j)) (Ne.symm hj)
        simp only [y, hj, ↓reduceIte, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hpos.le,
          mul_div_cancel₀ _ hpos.ne', le_refl]
    simp only [φ, Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_add, dotProduct_neg,
      Complex.add_re, Complex.neg_re] at hquad
    linarith
  · rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin n, ‖ζ.ofLp j‖ ^ 2
        = ∑ j : Fin n, α * p j := Finset.sum_congr rfl fun j _ ↦ by
            simp only [ζ, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              Real.sq_sqrt (mul_nonneg hα (hp0 j))]
      _ = α := by rw [← Finset.mul_sum, hpsum, mul_one]

private lemma exists_unit_vector_attaining_l2OpNorm {d m : ℕ} (hm : 0 < m)
    (U : Matrix (Fin d) (Fin m) ℂ) :
    ∃ w : EuclideanSpace ℂ (Fin m), ‖w‖ = 1 ∧ ‖rectCLM U w‖ = Matrix.l2OpNorm U := by
  obtain ⟨w, hwS, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ (Fin m)) 1).exists_isMaxOn
    ⟨PiLp.single 2 ⟨0, hm⟩ 1, by simp⟩
    (continuous_norm.comp (rectCLM U).continuous).continuousOn
  have hw_norm : ‖w‖ = 1 := by simpa using hwS
  refine ⟨w, hw_norm, le_antisymm
    (by rw [← norm_rectCLM_eq_l2OpNorm]; simpa [hw_norm] using (rectCLM U).le_opNorm w) ?_⟩
  rw [← norm_rectCLM_eq_l2OpNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hle : ‖rectCLM U (((‖x‖⁻¹ : ℝ) : ℂ) • x)‖ ≤ ‖rectCLM U w‖ :=
      hmax (by simp [norm_smul, inv_mul_cancel₀ hx_pos.ne'])
    rw [map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hx_pos.le
    rwa [mul_comm (‖x‖⁻¹) _, mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one] at hmul

private lemma exists_frob_colNorm_factorization_le_norm_bilinT {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (L₀ : Matrix (Fin (m + n)) (Fin m) ℂ) (R₀ : Matrix (Fin (m + n)) (Fin n) ℂ),
      X = L₀ᴴ * R₀ ∧ frobNorm L₀ ≤ 1 ∧ R₀.maxColEuclideanNorm ≤ ‖bilinT X‖ := by
  by_cases hdeg : m = 0 ∨ n = 0 ∨ ‖bilinT X‖ = 0
  · have hX0 : X = 0 := by
      rcases hdeg with rfl | rfl | hr0
      · ext i; exact Fin.elim0 i
      · ext _ j; exact Fin.elim0 j
      · ext i j
        have heval := congrArg
          (fun T ↦ (T (BilinDom.pair (Pi.single i 1) (rectCLM (Matrix.single i j (1 : ℂ))))
            (PiLp.single 2 j 1)).ofLp 0) (norm_eq_zero.mp hr0)
        simp only [zero_apply, WithLp.ofLp_zero, Pi.zero_apply, bilinT_pair, rectCLM_apply,
          Matrix.mul_apply, rowVec_apply, Matrix.hadamard_apply, rectMat_rectCLM] at heval
        rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj']) (by simp),
          Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [Pi.single_eq_of_ne hi']) (by simp)]
          at heval
        simpa using heval
    exact ⟨0, 0, by simp [hX0], by simp [frobNorm_def], by simp⟩
  push Not at hdeg
  obtain ⟨hm0, hn0, hr0⟩ := hdeg
  have hm : 0 < m := Nat.pos_of_ne_zero hm0; have hn : 0 < n := Nat.pos_of_ne_zero hn0
  let r : ℝ := ‖bilinT X‖
  have hr : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
  let C₁ : Set (Matrix (Fin m) (Fin m) ℂ) := { D₁ | D₁.PosSemidef ∧ Complex.re D₁.trace ≤ 1 }
  let C₂ : Set (Matrix (Fin n) (Fin n) ℂ) :=
    { D₂ | D₂.PosSemidef ∧ ∀ j : Fin n, Complex.re (D₂ j j) ≤ r ^ 2 }
  have hC₁_conv : Convex ℝ C₁ := fun _ ⟨hA, hAtr⟩ _ ⟨hB, hBtr⟩ _ _ ha hb hab ↦
    ⟨posSemidef_convex hA hB ha hb hab, by
      simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
        Complex.re_ofReal_mul]; nlinarith⟩
  have hC₂_conv : Convex ℝ C₂ := fun _ ⟨hA, hAd⟩ _ ⟨hB, hBd⟩ _ _ ha hb hab ↦
    ⟨posSemidef_convex hA hB ha hb hab, fun j ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.add_re, Complex.real_smul,
        Complex.re_ofReal_mul]; nlinarith [hAd j, hBd j]⟩
  have hC₁_comp : IsCompact C₁ := isCompact_posSemidef_of_diag_le
    (isClosed_setOfPred_posSemidef.inter <| isClosed_le (Complex.continuous_re.comp <|
      continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i))
      continuous_const)
    fun D₁ ⟨hD₁, htr⟩ ↦ ⟨hD₁, fun k ↦ (Finset.single_le_sum
      (fun t _ ↦ posSemidef_diag_re_nonneg hD₁ t) (Finset.mem_univ k)).trans <|
      (Complex.re_sum Finset.univ fun t ↦ D₁ t t).symm.trans_le htr⟩
  have hC₂_comp : IsCompact C₂ := isCompact_posSemidef_of_diag_le
    (isClosed_setOfPred_posSemidef.inter <|
      (show IsClosed { D₂ : Matrix (Fin n) (Fin n) ℂ | ∀ j, Complex.re (D₂ j j) ≤ r ^ 2 } by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun j ↦ isClosed_le
          (Complex.continuous_re.comp ((continuous_apply j).comp (continuous_apply j)))
          continuous_const))
    fun _ h ↦ h
  let blk : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin n) (Fin n) ℂ →
      Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ := fun p ↦ Matrix.fromBlocks p.1 X Xᴴ p.2
  have hblk_cont : Continuous blk := continuous_pi fun a ↦ continuous_pi fun b ↦ by
    rcases a with i | j <;> rcases b with i' | j'
    · exact (continuous_apply i').comp ((continuous_apply i).comp continuous_fst)
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_apply j').comp ((continuous_apply j).comp continuous_snd)
  have hK₁_conv : Convex ℝ (blk '' (C₁ ×ˢ C₂)) := by
    let blk₀ : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin n) (Fin n) ℂ →
        Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ := fun p ↦ Matrix.fromBlocks p.1 0 0 p.2
    have hlin : IsLinearMap ℝ blk₀ := ⟨fun _ _ ↦ by ext (i | j) (i' | j') <;> simp [blk₀],
      fun _ _ ↦ by ext (i | j) (i' | j') <;> simp [blk₀]⟩
    rw [show blk = (fun M ↦ Matrix.fromBlocks 0 X Xᴴ 0 + M) ∘ blk₀ by
      ext p (i | j) (i' | j') <;> simp [blk, blk₀], Set.image_comp]
    exact ((hC₁_conv.prod hC₂_conv).is_linear_image hlin).translate (Matrix.fromBlocks 0 X Xᴴ 0)
  have hnot_disj : ¬ Disjoint (blk '' (C₁ ×ˢ C₂))
      { M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ | M.PosSemidef } := by
    intro hdisj
    obtain ⟨H, u, hH_psd, hu_neg, hH_sep⟩ := exists_posSemidef_strict_sep _ hK₁_conv
      ((hC₁_comp.prod hC₂_comp).image hblk_cont) hdisj
    obtain ⟨U, V, hH_fac⟩ := exists_fromBlocks_gram_factor hH_psd
    obtain ⟨w, hw_norm, hw_att⟩ := exists_unit_vector_attaining_l2OpNorm hm U
    let D₁ : Matrix (Fin m) (Fin m) ℂ := colVec w * (colVec w)ᴴ
    have hD₁_mem : D₁ ∈ C₁ := ⟨by
      rw [show D₁ = ((colVec w)ᴴ)ᴴ * (colVec w)ᴴ by simp [D₁]]
      exact Matrix.posSemidef_conjTranspose_mul_self _, by
      rw [show Complex.re D₁.trace = ‖w‖ ^ 2 by
        rw [show D₁.trace = ((colVec w)ᴴ * colVec w).trace from Matrix.trace_mul_comm _ _,
          Matrix.trace, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Matrix.diag_apply, re_conjTranspose_mul_diag, EuclideanSpace.norm_sq_eq]; rfl,
        hw_norm, one_pow]⟩
    have hD₁_val : Complex.re (D₁ * (Uᴴ * U)).trace = Matrix.l2OpNorm U ^ 2 := by
      rw [← hw_att, EuclideanSpace.norm_sq_eq,
        show (D₁ * (Uᴴ * U)).trace = ((U * colVec w)ᴴ * (U * colVec w)).trace by
          rw [show D₁ = colVec w * (colVec w)ᴴ from rfl, Matrix.mul_assoc, Matrix.trace_mul_comm,
            Matrix.mul_assoc, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc],
        Matrix.trace, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.diag_apply, re_conjTranspose_mul_diag]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.mul_apply]
    let g : Matrix (Fin n) (Fin n) ℂ → ℝ := fun D₂ ↦ Complex.re (D₂ * (Vᴴ * V)).trace
    have hg_cont : Continuous g := by
      rw [show g = fun D₂ ↦ Complex.re (∑ j, ∑ k, D₂ j k * (Vᴴ * V) k j) by
        ext D₂; simp [g, Matrix.trace, Matrix.mul_apply]]
      exact Complex.continuous_re.comp <| continuous_finsetSum _ fun j _ ↦
        continuous_finsetSum _ fun k _ ↦
          (continuous_mul_const _).comp ((continuous_apply k).comp (continuous_apply j))
    have h0C₂ : (0 : Matrix (Fin n) (Fin n) ℂ) ∈ C₂ := ⟨Matrix.PosSemidef.zero, fun _ ↦ by
      simp only [Matrix.zero_apply, Complex.zero_re]; positivity⟩
    obtain ⟨D₂, hD₂_mem, hD₂_max⟩ := hC₂_comp.exists_isMaxOn ⟨0, h0C₂⟩ hg_cont.continuousOn
    obtain ⟨V₀, ζ, hV_fac, hV₀_op, hζ_sq⟩ := exists_opNorm_diagonal_of_trace_posSemidef_le hn V
      (div_nonneg (by simpa [g] using hD₂_max h0C₂) (sq_nonneg r)) fun E hE hEd ↦ by
        have hmem : ((r ^ 2 : ℝ) : ℂ) • E ∈ C₂ :=
          ⟨hE.smul (RCLike.ofReal_nonneg.mpr (sq_nonneg r)), fun j ↦ by
            simp only [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]; nlinarith [hEd j]⟩
        have hle : g (((r ^ 2 : ℝ) : ℂ) • E) ≤ g D₂ := hD₂_max hmem
        simp only [g, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hle
        exact (le_div_iff₀' (sq_pos_of_pos hr)).mpr hle
    have hD₂_val : Complex.re (D₂ * (Vᴴ * V)).trace = (r * ‖ζ‖) ^ 2 := by
      change g D₂ = _; rw [mul_pow, hζ_sq, mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
    have hcross : ‖(X * (Vᴴ * U)).trace‖ ≤ r * Matrix.l2OpNorm U * ‖ζ‖ := by
      let a : Fin m → ℂ := fun _ ↦ 1; let B := (Uᴴ * V₀).map star
      let ξ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ star (ζ.ofLp j)
      have ha_norm : ‖a‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [a]
      have hB_op : Matrix.l2OpNorm B ≤ Matrix.l2OpNorm U := by
        rw [show B = (Uᴴ * V₀)ᴴᵀ by ext i j; simp [B, Matrix.mul_apply, mul_comm],
          Matrix.l2OpNorm_transpose, Matrix.l2OpNorm_conjTranspose]
        exact (Matrix.l2OpNorm_mul_le _ _).trans <| by
          rw [Matrix.l2OpNorm_conjTranspose]; nlinarith [Matrix.l2OpNorm_nonneg U]
      have hξ_norm : ‖ξ‖ = ‖ζ‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [EuclideanSpace.norm_sq_eq, ξ])
      have heval : (bilinT X (BilinDom.pair a (rectCLM B)) ξ).ofLp 0 = (X * (Vᴴ * U)).trace := by
        rw [bilinT_pair, rectCLM_apply, Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, rowVec_apply, Matrix.hadamard_apply,
          rectMat_rectCLM, a, one_mul, Finset.sum_mul, ξ, B, Matrix.map_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, show ∑ k, Vᴴ j k * U k i =
          star (∑ k, Uᴴ i k * V₀ k j) * star (ζ.ofLp j) by
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hV_fac]; simp only [Matrix.conjTranspose_apply, Matrix.mul_diagonal, star_mul,
            star_star]; ring]
      have hbilin : ‖bilinT X (BilinDom.pair a (rectCLM B))‖ ≤ r * Matrix.l2OpNorm U := by
        have hprod : ∏ s : Fin 2, ‖BilinDom.pair a (rectCLM B) s‖ = ‖a‖ * ‖rectCLM B‖ := by
          rw [Fin.prod_univ_two]; rfl
        have h0 : ‖bilinT X (BilinDom.pair a (rectCLM B))‖ ≤ r * (‖a‖ * ‖rectCLM B‖) := by
          simpa only [hprod, r] using (bilinT X).le_opNorm (BilinDom.pair a (rectCLM B))
        rw [norm_rectCLM_eq_l2OpNorm] at h0
        exact h0.trans <| (mul_le_mul_of_nonneg_left
          (mul_le_mul ha_norm hB_op (Matrix.l2OpNorm_nonneg _) zero_le_one) hr.le).trans_eq
          (by ring)
      calc ‖(X * (Vᴴ * U)).trace‖
          ≤ ‖bilinT X (BilinDom.pair a (rectCLM B))‖ * ‖ξ‖ := by
            rw [← heval]; exact (PiLp.norm_apply_le _ 0).trans ((bilinT X _).le_opNorm ξ)
        _ ≤ r * Matrix.l2OpNorm U * ‖ζ‖ := by
            rw [hξ_norm]; exact mul_le_mul_of_nonneg_right hbilin (norm_nonneg ζ)
    have hlt := hH_sep (blk (D₁, D₂)) ⟨(D₁, D₂), ⟨hD₁_mem, hD₂_mem⟩, rfl⟩ <| by
      rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hD₁_mem.1.isHermitian.eq,
        hD₂_mem.1.isHermitian.eq, Matrix.conjTranspose_conjTranspose]
    rw [hH_fac, show Complex.re (blk (D₁, D₂) *
          Matrix.fromBlocks (Uᴴ * U) (Uᴴ * V) (Vᴴ * U) (Vᴴ * V)).trace =
        Complex.re (D₁ * (Uᴴ * U)).trace + Complex.re (D₂ * (Vᴴ * V)).trace +
          2 * Complex.re (X * (Vᴴ * U)).trace by
      simp only [blk, Matrix.fromBlocks_multiply, Matrix.trace, Matrix.diag_apply,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
        Matrix.add_apply, Finset.sum_add_distrib, Complex.add_re]
      rw [show Complex.re (∑ j : Fin n, (Xᴴ * (Uᴴ * V)) j j) =
          Complex.re (∑ i : Fin m, (X * (Vᴴ * U)) i i) by
        simpa [Matrix.trace] using congrArg Complex.re <| show (Xᴴ * (Uᴴ * V)).trace =
          star (X * (Vᴴ * U)).trace by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]]; ring,
      hD₁_val, hD₂_val] at hlt
    have habs : -(r * Matrix.l2OpNorm U * ‖ζ‖) ≤ Complex.re (X * (Vᴴ * U)).trace :=
      (neg_le_neg ((Complex.abs_re_le_norm _).trans hcross)).trans (neg_abs_le _)
    nlinarith [sq_nonneg (Matrix.l2OpNorm U - r * ‖ζ‖)]
  obtain ⟨_, ⟨⟨D₁, D₂⟩, ⟨⟨_, hD₁_tr⟩, ⟨_, hD₂_d⟩⟩, rfl⟩, hM_psd⟩ :=
    Set.not_disjoint_iff.mp hnot_disj
  obtain ⟨L₀, R₀, hfac⟩ := exists_fromBlocks_gram_factor hM_psd
  obtain ⟨hD₁_eq, hX_eq, -, hD₂_eq⟩ := Matrix.fromBlocks_inj.mp hfac
  refine ⟨L₀, R₀, hX_eq, (sq_le_sq₀ (frobNorm_nonneg L₀) zero_le_one).mp ?_,
    (R₀.maxColEuclideanNorm_le_iff hr.le).mpr fun j ↦ (Real.sqrt_le_iff).mpr ⟨hr.le, ?_⟩⟩
  · rw [one_pow, frobNorm_sq, Finset.sum_comm,
      show ∑ i : Fin m, ∑ k : Fin (m + n), ‖L₀ k i‖ ^ 2 = Complex.re (L₀ᴴ * L₀).trace by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, re_conjTranspose_mul_diag],
      ← hD₁_eq]; exact hD₁_tr
  · rw [← re_conjTranspose_mul_diag, ← hD₂_eq]; exact hD₂_d j

end SeparationFactorization

/-! ### Theorem , Corollary , Padding Invariance, and Unit Ball -/

section MainTheorems

private lemma maxColEuclideanNorm_smul_le {m n : ℕ} (c : ℂ) (M : Matrix (Fin m) (Fin n) ℂ) :
    (c • M).maxColEuclideanNorm ≤ ‖c‖ * M.maxColEuclideanNorm :=
  (Matrix.maxColEuclideanNorm_le_iff _
    (mul_nonneg (norm_nonneg c) M.maxColEuclideanNorm_nonneg)).mpr fun j ↦ by
    simp_rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
    exact mul_le_mul_of_nonneg_left (M.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm j)
      (norm_nonneg c)

private lemma eq_zero_of_maxColEuclideanNorm_eq_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (hM : M.maxColEuclideanNorm = 0) : M = 0 := by
  ext i j
  have hsum : ∑ i' : Fin m, ‖M i' j‖ ^ 2 = 0 := le_antisymm
    (by simpa [hM] using M.sum_norm_sq_col_le_maxColEuclideanNorm_sq j)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)

private lemma bilinT_zero {m n : ℕ} : bilinT (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
  ext v ξ r
  obtain ⟨a, b, rfl⟩ :
      ∃ (a : Fin m → ℂ) (b : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)),
        v = BilinDom.pair a b :=
    ⟨v 0, v 1, (BilinDom.pair_eta v).symm⟩
  rw [bilinT_pair]; simp

private def padVec {m m' : ℕ} (_hm : m ≤ m') (γ : EuclideanSpace ℂ (Fin m)) :
    EuclideanSpace ℂ (Fin m') :=
  WithLp.toLp 2 fun i' : Fin m' ↦ if hi : i'.1 < m then γ.ofLp ⟨i'.1, hi⟩ else 0

private lemma norm_padVec {m m' : ℕ} (hm : m ≤ m') (γ : EuclideanSpace ℂ (Fin m)) :
    ‖padVec hm γ‖ = ‖γ‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hm))) fun i' _ hi' ↦
      by have h : ¬ i'.1 < m := fun hlt ↦
           hi' (Finset.mem_map.mpr ⟨⟨i'.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
         simp [padVec, h], Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [padVec, i.isLt]

private lemma padMatrix_diagonal_conjTranspose_mul {l l' m m' n n' : ℕ}
    (hl : l ≤ l') (hm : m ≤ m') (hn : n ≤ n')
    (γ : EuclideanSpace ℂ (Fin m)) (L : Matrix (Fin l) (Fin m) ℂ) (R : Matrix (Fin l) (Fin n) ℂ) :
    Matrix.diagonal (padVec hm γ).ofLp *
        (OperatorSpace.padMatrix hl hm L)ᴴ * OperatorSpace.padMatrix hl hn R =
      OperatorSpace.padMatrix hm hn (Matrix.diagonal γ.ofLp * Lᴴ * R) := by
  rw [Matrix.mul_assoc, padMatrix_conjTranspose_mul hl hm hn L R]
  ext i' j'; simp only [Matrix.diagonal_mul, OperatorSpace.padMatrix_apply, padVec]
  by_cases hi : i'.1 < m
  · by_cases hj : j'.1 < n
    · simp [hi, hj, Matrix.mul_assoc, Matrix.diagonal_mul]
    · simp [hi, hj]
  · simp [hi]

private lemma opCbNorm_bilinT_le_one_of_factorization {l m n : ℕ} {X : Matrix (Fin m) (Fin n) ℂ}
    (γ : EuclideanSpace ℂ (Fin m)) (L : Matrix (Fin l) (Fin m) ℂ) (R : Matrix (Fin l) (Fin n) ℂ)
    (hmul : Matrix.diagonal γ.ofLp * Lᴴ * R = X) (hγ : ‖γ‖ ≤ 1)
    (hL : L.maxColEuclideanNorm ≤ 1) (hR : R.maxColEuclideanNorm ≤ 1) :
    (bilinT X).opCbNorm ≤ 1 := by
  rw [← hmul]
  exact (opCbNorm_bilinT_diagonal_conjTranspose_mul_le γ L R).trans <|
    (mul_le_mul (mul_le_mul hγ hL L.maxColEuclideanNorm_nonneg zero_le_one) hR
      R.maxColEuclideanNorm_nonneg (by norm_num)).trans_eq (by ring)

/-- Exact-rank norm-optimal factorization for the bilinear Schur operator `T_X`:
every complex `m × n` matrix `X` admits `γ : EuclideanSpace ℂ (Fin m)` and
matrices `L : Matrix (Fin X.rank) (Fin m) ℂ`, `R : Matrix (Fin X.rank) (Fin n) ℂ` of rank
`X.rank` such that `Matrix.diagonal γ.ofLp * Lᴴ * R = X` and
`‖γ‖ * L.maxColEuclideanNorm * R.maxColEuclideanNorm = ‖bilinT X‖ = (bilinT X).opCbNorm`. -/
theorem exists_exact_rank_bilinT_factorization {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (γ : EuclideanSpace ℂ (Fin m))
      (L : Matrix (Fin X.rank) (Fin m) ℂ) (R : Matrix (Fin X.rank) (Fin n) ℂ),
      L.rank = X.rank ∧ R.rank = X.rank ∧
      Matrix.diagonal γ.ofLp * Lᴴ * R = X ∧
      ‖γ‖ * L.maxColEuclideanNorm * R.maxColEuclideanNorm = ‖bilinT X‖ ∧
      ‖bilinT X‖ = (bilinT X).opCbNorm := by
  obtain ⟨L₀, R₀, hX₀, hL₀_frob, hR₀_col⟩ := exists_frob_colNorm_factorization_le_norm_bilinT X
  by_cases hs0 : frobNorm L₀ = 0
  · have hL₀_zero : L₀ = 0 := by
      have hsq : ∑ k : Fin (m + n), ∑ i : Fin m, ‖L₀ k i‖ ^ 2 = 0 := by
        rw [← frobNorm_sq, hs0, zero_pow two_ne_zero]
      ext k i
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsq k (Finset.mem_univ k)
      exact norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hk i (Finset.mem_univ i)
    have hX_zero : X = 0 := by rw [hX₀, hL₀_zero, Matrix.conjTranspose_zero, Matrix.zero_mul]
    have hrank0 : X.rank = 0 := by rw [hX_zero]; exact Matrix.rank_zero
    exact ⟨0, 0, 0, by rw [Matrix.rank_zero, hrank0], by rw [Matrix.rank_zero, hrank0],
      by simp [hX_zero], by simp [hX_zero, bilinT_zero], by simp [hX_zero, bilinT_zero]⟩
  · let s : ℝ := frobNorm L₀
    have hs_pos : 0 < s := lt_of_le_of_ne (frobNorm_nonneg L₀) (Ne.symm hs0)
    let T : Matrix (Fin (m + n)) (Fin m) ℂ := ((s⁻¹ : ℝ) : ℂ) • L₀
    obtain ⟨L₁, ξ, hL₁_col, -, hξ_real, hξ_norm, hT_fac⟩ :=
      exists_colNorm_diagonal_factorization T <| by
        change frobNorm T = 1
        rw [frobNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
          inv_mul_cancel₀ hs_pos.ne']
    let γ : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i ↦ (s : ℂ) * ξ i
    have hγ_norm : ‖γ‖ = s := by
      rw [show γ = (s : ℂ) • (WithLp.toLp 2 ξ : EuclideanSpace ℂ (Fin m)) from rfl, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hs_pos.le, hξ_norm, mul_one]
    have hL₀h : L₀ᴴ = Matrix.diagonal γ.ofLp * L₁ᴴ := by
      rw [show L₀ = L₁ * Matrix.diagonal γ.ofLp by
        rw [show L₀ = (s : ℂ) • T by ext k i; simp only [T, Matrix.smul_apply, smul_eq_mul,
          ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one,
          one_mul], hT_fac]
        ext k i; simp [Matrix.mul_diagonal, γ, mul_left_comm],
        Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
      congr 1; ext i j; by_cases hij : i = j
      · subst hij; simp [γ, Complex.ext_iff, (hξ_real i).2]
      · simp [hij]
    let L₂ : Matrix (Fin (m + n)) (Fin m) ℂ :=
      Matrix.of fun k i ↦ if γ.ofLp i = 0 then 0 else L₁ k i
    have hX_L₂ : Matrix.diagonal γ.ofLp * (L₂ᴴ * R₀) = X := by
      rw [← Matrix.mul_assoc, show Matrix.diagonal γ.ofLp * L₂ᴴ = Matrix.diagonal γ.ofLp * L₁ᴴ by
        ext i k; simp only [Matrix.diagonal_mul, Matrix.conjTranspose_apply, L₂, Matrix.of_apply]
        by_cases hi : γ.ofLp i = 0 <;> simp [hi], ← hL₀h, ← hX₀]
    have hL₂_col : L₂.maxColEuclideanNorm ≤ 1 := by
      rw [← hL₁_col]
      exact (L₂.maxColEuclideanNorm_le_iff L₁.maxColEuclideanNorm_nonneg).mpr fun i ↦
        (Real.sqrt_le_sqrt <| Finset.sum_le_sum fun k _ ↦ by
          by_cases hi : γ.ofLp i = 0 <;> simp [L₂, hi]).trans
          (L₁.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm i)
    have hrank_L₂ : (L₂ᴴ * R₀).rank = X.rank := by
      refine le_antisymm ?_ (by rw [← hX_L₂]; exact Matrix.rank_mul_le_right _ _)
      let Dp : Matrix (Fin m) (Fin m) ℂ :=
        Matrix.diagonal fun i ↦ if γ.ofLp i = 0 then 0 else (γ.ofLp i)⁻¹
      have hDp : Dp * Matrix.diagonal γ.ofLp * L₂ᴴ = L₂ᴴ := by
        ext i k; simp only [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.conjTranspose_apply,
          Dp, L₂, Matrix.of_apply]
        by_cases hi : γ.ofLp i = 0
        · simp [hi]
        · simp only [hi, ↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hi, one_mul]
      rw [show L₂ᴴ * R₀ = Dp * X by rw [← hX_L₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDp]]
      exact Matrix.rank_mul_le_right Dp X
    have hred := exists_rank_reduction_conjTranspose_mul L₂ R₀; rw [hrank_L₂] at hred
    obtain ⟨L, R, hLR, hLr, hRr, hL_col, hR_col, -, -⟩ := hred
    have hfac : Matrix.diagonal γ.ofLp * Lᴴ * R = X := by rw [Matrix.mul_assoc, hLR, hX_L₂]
    have hupper : ‖γ‖ * L.maxColEuclideanNorm * R.maxColEuclideanNorm ≤ ‖bilinT X‖ :=
      (mul_le_mul (mul_le_mul (hγ_norm.symm ▸ hL₀_frob) (hL_col.trans hL₂_col)
        L.maxColEuclideanNorm_nonneg zero_le_one) (hR_col.trans hR₀_col)
        R.maxColEuclideanNorm_nonneg (by norm_num)).trans_eq (by ring)
    have hlower : (bilinT X).opCbNorm ≤ ‖γ‖ * L.maxColEuclideanNorm * R.maxColEuclideanNorm := by
      conv_lhs => rw [← hfac]
      exact opCbNorm_bilinT_diagonal_conjTranspose_mul_le γ L R
    have hnorm_le := ContinuousMultilinearMap.norm_le_opCbNorm (isOpCompletelyBounded_bilinT X)
    exact ⟨γ, L, R, hLr, hRr, hfac, le_antisymm hupper (hnorm_le.trans hlower),
      le_antisymm hnorm_le (hlower.trans hupper)⟩

/-- Norm-equals-cb-norm theorem for the bilinear Schur operator `T_X`:
for every complex `m × n` matrix `X`, `‖bilinT X‖ = (bilinT X).opCbNorm`. -/
theorem norm_bilinT_eq_opCbNorm {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖bilinT X‖ = (bilinT X).opCbNorm :=
  let ⟨_, _, _, _, _, _, _, h⟩ := exists_exact_rank_bilinT_factorization X; h

/-- Upper-left zero-padding preserves the completely bounded norm `(bilinT X).opCbNorm`. -/
@[simp] lemma opCbNorm_bilinT_padMatrix {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (X : Matrix (Fin m) (Fin n) ℂ) :
    (bilinT (OperatorSpace.padMatrix hm hn X)).opCbNorm = (bilinT X).opCbNorm := by
  refine le_antisymm ?_ ?_
  · obtain ⟨γ, L, R, -, -, hmul, hnorm, hcb⟩ := exists_exact_rank_bilinT_factorization X
    rw [← hcb, ← hnorm]
    conv_lhs => rw [← hmul, ← padMatrix_diagonal_conjTranspose_mul (le_refl _) hm hn]
    exact (opCbNorm_bilinT_diagonal_conjTranspose_mul_le _ _ _).trans_eq <| by
      rw [norm_padVec, maxColEuclideanNorm_padMatrix, maxColEuclideanNorm_padMatrix]
  · obtain ⟨γ', L', R', -, -, hmul, hnorm, hcb⟩ :=
      exists_exact_rank_bilinT_factorization (OperatorSpace.padMatrix hm hn X)
    let γ : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i ↦ γ'.ofLp (Fin.castLE hm i)
    let L := L'.submatrix id (Fin.castLE hm); let R := R'.submatrix id (Fin.castLE hn)
    have hX : Matrix.diagonal γ.ofLp * Lᴴ * R = X := by
      rw [Matrix.mul_assoc]; ext i j
      have h := congr_fun (congr_fun hmul (Fin.castLE hm i)) (Fin.castLE hn j)
      rw [Matrix.mul_assoc, Matrix.diagonal_mul] at h; rw [Matrix.diagonal_mul]
      simpa [γ, L, R, Matrix.mul_apply, OperatorSpace.padMatrix_apply, i.isLt, j.isLt] using h
    have hγ : ‖γ‖ ≤ ‖γ'‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa [γ] using Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ ‖γ'.ofLp i‖ ^ 2)
        (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hm))) fun _ _ _ ↦ sq_nonneg _
    have hL : L.maxColEuclideanNorm ≤ L'.maxColEuclideanNorm :=
      (L.maxColEuclideanNorm_le_iff L'.maxColEuclideanNorm_nonneg).mpr fun j ↦
        L'.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm (Fin.castLE hm j)
    have hR : R.maxColEuclideanNorm ≤ R'.maxColEuclideanNorm :=
      (R.maxColEuclideanNorm_le_iff R'.maxColEuclideanNorm_nonneg).mpr fun j ↦
        R'.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm (Fin.castLE hn j)
    conv_lhs => rw [← hX]
    rw [← hcb, ← hnorm]
    exact (opCbNorm_bilinT_diagonal_conjTranspose_mul_le γ L R).trans <|
      mul_le_mul (mul_le_mul hγ hL L.maxColEuclideanNorm_nonneg (norm_nonneg _)) hR
        R.maxColEuclideanNorm_nonneg (mul_nonneg (norm_nonneg _) L'.maxColEuclideanNorm_nonneg)

/-- Upper-left zero-padding preserves the ordinary bilinear operator norm `‖bilinT X‖`. -/
@[simp] lemma norm_bilinT_padMatrix {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖bilinT (OperatorSpace.padMatrix hm hn X)‖ = ‖bilinT X‖ := by
  rw [norm_bilinT_eq_opCbNorm, norm_bilinT_eq_opCbNorm, opCbNorm_bilinT_padMatrix]

/-- Exact-rank norm-optimal factorization together with the norm-optimal Stinespring representation
of the padded square bilinear Schur operator `T_X` on `ℂ^{max m n}`. -/
theorem exists_exact_rank_bilinT_factorization_stinespring {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (γ : EuclideanSpace ℂ (Fin m))
      (L : Matrix (Fin X.rank) (Fin m) ℂ) (R : Matrix (Fin X.rank) (Fin n) ℂ)
      (γk : EuclideanSpace ℂ (Fin (max m n)))
      (Xk Lk Rk : Matrix (Fin (max m n)) (Fin (max m n)) ℂ),
      L.rank = X.rank ∧ R.rank = X.rank ∧
      Matrix.diagonal γ.ofLp * Lᴴ * R = X ∧
      ‖γ‖ * L.maxColEuclideanNorm * R.maxColEuclideanNorm = ‖bilinT X‖ ∧
      ‖bilinT X‖ = (bilinT X).opCbNorm ∧
      γk = WithLp.toLp 2
        (fun i' : Fin (max m n) ↦ if hi : i'.1 < m then γ.ofLp ⟨i'.1, hi⟩ else 0) ∧
      Xk = OperatorSpace.padMatrix (le_max_left m n) (le_max_right m n) X ∧
      Lk = OperatorSpace.padMatrix
        ((X.rank_le_card_height.trans_eq (Fintype.card_fin m)).trans (le_max_left m n))
        (le_max_left m n) L ∧
      Rk = OperatorSpace.padMatrix
        ((X.rank_le_card_height.trans_eq (Fintype.card_fin m)).trans (le_max_left m n))
        (le_max_right m n) R ∧
      (∀ (a : Fin (max m n) → ℂ) (B : Matrix (Fin (max m n)) (Fin (max m n)) ℂ),
        bilinT Xk (BilinDom.pair a (rectCLM B)) =
          (rectCLM (rowVec γk)).comp
            ((diagCStarRep (max m n) a).comp
              (((ContinuousLinearMap.adjoint (stinespringV (max m n))).comp
                  (stinespringLam (max m n) Lkᴴ)).comp
                ((stinespringRho (max m n) B).comp
                  ((stinespringLam (max m n) Rk).comp (stinespringV (max m n))))))) ∧
      ‖rectCLM (rowVec γk)‖ *
        ‖(ContinuousLinearMap.adjoint (stinespringV (max m n))).comp
            (stinespringLam (max m n) Lkᴴ)‖ *
        ‖(stinespringLam (max m n) Rk).comp (stinespringV (max m n))‖ = (bilinT Xk).opCbNorm ∧
      (bilinT Xk).opCbNorm = (bilinT X).opCbNorm := by
  obtain ⟨γ, L, R, hLr, hRr, hmul, hnorm, hcb⟩ := exists_exact_rank_bilinT_factorization X
  have hm : m ≤ max m n := le_max_left m n; have hn : n ≤ max m n := le_max_right m n
  have hk : X.rank ≤ max m n := (X.rank_le_card_height.trans_eq (Fintype.card_fin m)).trans hm
  let γk := padVec hm γ; let Xk := OperatorSpace.padMatrix hm hn X
  let Lk := OperatorSpace.padMatrix hk hm L; let Rk := OperatorSpace.padMatrix hk hn R
  have hcb_pad : (bilinT Xk).opCbNorm = (bilinT X).opCbNorm := opCbNorm_bilinT_padMatrix hm hn X
  refine ⟨γ, L, R, γk, Xk, Lk, Rk, hLr, hRr, hmul, hnorm, hcb, rfl, rfl, rfl, rfl,
    fun a B ↦ by
      rw [← show Matrix.diagonal γk.ofLp * Lkᴴ * Rk = Xk by
        rw [padMatrix_diagonal_conjTranspose_mul hk hm hn, hmul]]
      exact stinespring_bilinT_diagonal_conjTranspose_mul _ _ _ _ B a, ?_, hcb_pad⟩
  rw [norm_rectCLM_eq_l2OpNorm, l2OpNorm_rowVec, norm_padVec,
    norm_stinespringV_adjoint_comp_stinespringLam, norm_stinespringLam_comp_stinespringV,
    maxColEuclideanNorm_padMatrix, maxColEuclideanNorm_padMatrix, hnorm, hcb, hcb_pad]

/-- Unit-ball factorization characterization for `bilinT X`:
`(bilinT X).opCbNorm ≤ 1` iff `X = Matrix.diagonal γ.ofLp * Lᴴ * R` with inner dimension
`min m n`, `‖γ‖ ≤ 1`, `L.maxColEuclideanNorm ≤ 1`, and `R.maxColEuclideanNorm ≤ 1`. -/
theorem opCbNorm_bilinT_le_one_iff_exists_factorization {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) :
    (bilinT X).opCbNorm ≤ 1 ↔
      ∃ (γ : EuclideanSpace ℂ (Fin m))
        (L : Matrix (Fin (min m n)) (Fin m) ℂ) (R : Matrix (Fin (min m n)) (Fin n) ℂ),
        Matrix.diagonal γ.ofLp * Lᴴ * R = X ∧
        ‖γ‖ ≤ 1 ∧ L.maxColEuclideanNorm ≤ 1 ∧ R.maxColEuclideanNorm ≤ 1 := by
  refine ⟨fun hX ↦ ?_, fun ⟨γ, L, R, hmul, hγ, hL, hR⟩ ↦
    opCbNorm_bilinT_le_one_of_factorization γ L R hmul hγ hL hR⟩
  obtain ⟨γ₀, L₀, R₀, -, -, hmul₀, hnorm₀, hcb₀⟩ := exists_exact_rank_bilinT_factorization X
  have hrank_le : X.rank ≤ min m n :=
    le_min (X.rank_le_card_height.trans_eq (Fintype.card_fin m))
      (X.rank_le_card_width.trans_eq (Fintype.card_fin n))
  let L' := OperatorSpace.padMatrix hrank_le (le_refl m) L₀
  let R' := OperatorSpace.padMatrix hrank_le (le_refl n) R₀
  have hmul' : Matrix.diagonal γ₀.ofLp * L'ᴴ * R' = X := by
    rw [Matrix.mul_assoc, padMatrix_conjTranspose_mul hrank_le (le_refl m) (le_refl n) L₀ R₀,
      OperatorSpace.padMatrix_refl, ← Matrix.mul_assoc, hmul₀]
  have hprod : ‖γ₀‖ * L'.maxColEuclideanNorm * R'.maxColEuclideanNorm ≤ 1 := by
    rw [maxColEuclideanNorm_padMatrix, maxColEuclideanNorm_padMatrix, hnorm₀, hcb₀]; exact hX
  by_cases h0 : ‖γ₀‖ = 0 ∨ L'.maxColEuclideanNorm = 0
  · have hX0 : X = 0 := by
      rcases h0 with hγ0 | hL0
      · rw [← hmul', norm_eq_zero.mp hγ0]; simp
      · rw [← hmul', eq_zero_of_maxColEuclideanNorm_eq_zero L' hL0]; simp
    exact ⟨0, 0, 0, by simp [hX0], by simp, by simp, by simp⟩
  · push Not at h0
    have ha_pos : 0 < ‖γ₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0.1)
    have hb_pos : 0 < L'.maxColEuclideanNorm :=
      lt_of_le_of_ne L'.maxColEuclideanNorm_nonneg (Ne.symm h0.2)
    let a := ‖γ₀‖; let b := L'.maxColEuclideanNorm
    refine ⟨(a⁻¹ : ℝ) • γ₀, ((b⁻¹ : ℝ) : ℂ) • L', (((a * b) : ℝ) : ℂ) • R', ?_, ?_, ?_, ?_⟩
    · have hdiag : Matrix.diagonal ((a⁻¹ : ℝ) • γ₀).ofLp =
          ((a⁻¹ : ℝ) : ℂ) • Matrix.diagonal γ₀.ofLp := by
        ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
      have hsc : ((a * b : ℝ) : ℂ) * (((b⁻¹ : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
        congr 1; calc (a * b) * (b⁻¹ * a⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ ha_pos.ne', mul_inv_cancel₀ hb_pos.ne', mul_one]
      simp only [hdiag, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc, one_smul, hmul']
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
      exact le_of_eq (inv_mul_cancel₀ ha_pos.ne')
    · exact (maxColEuclideanNorm_smul_le _ _).trans_eq <| by
        rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
          inv_mul_cancel₀ hb_pos.ne']
    · exact (maxColEuclideanNorm_smul_le _ _).trans <| by
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ha_pos.le hb_pos.le)]; exact hprod

/-- Unbounded-inner-dimension unit-ball characterization for `bilinT X`:
`(bilinT X).opCbNorm ≤ 1` iff `X = Matrix.diagonal γ.ofLp * Lᴴ * R`
for some inner dimension `l : ℕ`, `‖γ‖ ≤ 1`, `L.maxColEuclideanNorm ≤ 1`, and
`R.maxColEuclideanNorm ≤ 1`. -/
theorem opCbNorm_bilinT_le_one_iff_exists_any_dim {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) :
    (bilinT X).opCbNorm ≤ 1 ↔
      ∃ (l : ℕ) (γ : EuclideanSpace ℂ (Fin m))
        (L : Matrix (Fin l) (Fin m) ℂ) (R : Matrix (Fin l) (Fin n) ℂ),
        Matrix.diagonal γ.ofLp * Lᴴ * R = X ∧
        ‖γ‖ ≤ 1 ∧ L.maxColEuclideanNorm ≤ 1 ∧ R.maxColEuclideanNorm ≤ 1 :=
  ⟨fun hX ↦ let ⟨γ, L, R, h⟩ := (opCbNorm_bilinT_le_one_iff_exists_factorization X).mp hX
    ⟨min m n, γ, L, R, h⟩,
   fun ⟨_, γ, L, R, hmul, hγ, hL, hR⟩ ↦
    opCbNorm_bilinT_le_one_of_factorization γ L R hmul hγ hL hR⟩

end MainTheorems

end

end Papers.arxiv_2301_05005
