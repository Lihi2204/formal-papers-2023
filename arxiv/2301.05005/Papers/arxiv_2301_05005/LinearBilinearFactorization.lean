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

public import Papers.arxiv_2301_05005.GrothendieckConstants

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Optimal Linear and Bilinear Factorizations of Scalar Matrices

Reverse Stinespring completely bounded norm bounds and norm-optimal factorization theorems for
`opF X`, `opG X`, and `formB X` from Erik Christensen, *Bilinear forms, Schur multipliers,
complete boundedness and duality* (`arXiv:2301.05005`, `main.tex`),
proved strictly under standard Lean axioms via finite-dimensional Hahn–Banach separation on the
positive semidefinite cone and Gram factorization.

## Source correspondence

- Section 1, Eq. : `exists_grothendieck_factorization`.
- Section 2, Theorems , : `cbNorm_opF_mul_diagonal_le`,
  `cbNorm_opG_diagonal_mul_le`, `exists_unit_opF_factorization`, `exists_opF_factorization`,
  `exists_unit_opG_factorization`, `exists_opG_factorization`.
- Section 2, Theorem , Eq. : `formB_stinespring_formula`,
  `cbNorm_formB_diagonal_mul_diagonal_le`, `cbNorm_formB_le`, `exists_unit_formB_factorization`,
  `exists_formB_factorization`.
-/

public section

namespace Papers.arxiv_2301_05005

open ContinuousMultilinearMap (BilinDom)
open scoped InnerProductSpace Matrix ComplexOrder

noncomputable section

/-! ### Reverse Stinespring Bounds and Grothendieck Bound for `formB` -/

section ReverseStinespring

private def diagBlockCLM (k : ℕ) {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (T : E₁ →L[ℂ] E₂) :
    PiLp 2 (fun _ : Fin k ↦ E₁) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ E₂) :=
  ContinuousLinearMap.blockCLM (Matrix.diagonal fun _ : Fin k ↦ T)

private lemma diagBlockCLM_apply (k : ℕ) {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (T : E₁ →L[ℂ] E₂) (z : PiLp 2 (fun _ : Fin k ↦ E₁)) (p : Fin k) :
    diagBlockCLM k T z p = T (z p) := by
  rw [diagBlockCLM, ContinuousLinearMap.blockCLM_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hq; simp [hq.symm]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma norm_diagBlockCLM_le (k : ℕ) {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (T : E₁ →L[ℂ] E₂) :
    ‖diagBlockCLM k T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun z ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg z))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦ by
    rw [diagBlockCLM_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (z p)) 2

private lemma opNorm_comp_le_mul {E₁ E₂ E₃ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [SeminormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {S : E₂ →L[ℂ] E₃} {T : E₁ →L[ℂ] E₂} {a b : ℝ} (ha : 0 ≤ a) (hS : ‖S‖ ≤ a) (hT : ‖T‖ ≤ b) :
    ‖S.comp T‖ ≤ a * b :=
  (ContinuousLinearMap.opNorm_comp_le S T).trans (mul_le_mul hS hT (norm_nonneg T) ha)

private lemma norm_blockCLM_map_diagCStarRep {n k : ℕ} (A : OpMatrix ℂ k k (Fin n → ℂ)) :
    ‖ContinuousLinearMap.blockCLM (A.toMatrix.map (diagCStarRep n))‖ = ‖A‖ := by
  rw [← ContinuousLinearMap.matrixNorm_apply, matrixNorm_map_diagCStarRep, OpMatrix.norm_def]

private lemma l2OpNorm_opMatrix_proj_le {d k : ℕ} (A : OpMatrix ℂ k k (Fin d → ℂ)) (i : Fin d) :
    Matrix.l2OpNorm (A.toMatrix.map fun f ↦ f i) ≤ ‖A‖ := by
  rw [← OperatorSpace.matrixNorm_self (𝕜 := ℂ), OpMatrix.norm_def]
  exact Pi.matrixNorm_proj_le (𝕜 := ℂ) (E := fun _ ↦ ℂ) A.toMatrix i

private lemma norm_star_toLp {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    ‖(WithLp.toLp 2 fun i ↦ star (v.ofLp i) : EuclideanSpace ℂ (Fin d))‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [EuclideanSpace.norm_sq_eq])

private lemma cbNorm_formB_le_of_bound {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℂ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ (k : ℕ) (A : OpMatrix ℂ k k (Fin m → ℂ))
      (B : OpMatrix ℂ k k (Fin n → ℂ)) (x : EuclideanSpace ℂ (Fin k)),
      ‖rectCLM ((formB X).matrixAmplify k (BilinDom.pairOpMatrix ℂ k A B)).toMatrix x‖ ≤
        c * (‖A‖ * ‖B‖) * ‖x‖) :
    (formB X).cbNorm ≤ c := by
  rw [(formB X).cbNorm_le_iff (isCompletelyBounded_formB X) hc]
  refine fun k ↦ ((formB X).matrixAmplify k).opNorm_le_bound hc fun V ↦ ?_
  let A : OpMatrix ℂ k k (Fin m → ℂ) := V 0
  let B : OpMatrix ℂ k k (Fin n → ℂ) := V 1
  have hV : V = BilinDom.pairOpMatrix ℂ k A B := by funext r; fin_cases r <;> rfl
  rw [hV, Fin.prod_univ_two, BilinDom.pairOpMatrix_zero, BilinDom.pairOpMatrix_one,
    OpMatrix.norm_def, OperatorSpace.matrixNorm_self, ← norm_rectCLM_eq_l2OpNorm]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (h k A B)

private lemma rectCLM_matrixAmplify_formB {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (A : OpMatrix ℂ k k (Fin m → ℂ)) (B : OpMatrix ℂ k k (Fin n → ℂ))
    (x : EuclideanSpace ℂ (Fin k)) :
    rectCLM ((formB X).matrixAmplify k (BilinDom.pairOpMatrix ℂ k A B)).toMatrix x =
      ∑ i : Fin m, ∑ j : Fin n,
        X i j • rectCLM (A.toMatrix.map fun f ↦ f i)
          (rectCLM (B.toMatrix.map fun g ↦ g j) x) := by
  ext p
  simp only [rectCLM_apply, ContinuousMultilinearMap.matrixAmplify_two_apply, formB_pair,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <| Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <|
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Reverse Stinespring upper bound for `opF`: any factorization `C * diagonal ξ` satisfies
`(opF (C * Matrix.diagonal ξ.ofLp)).cbNorm ≤ Matrix.l2OpNorm C * ‖ξ‖`. -/
theorem cbNorm_opF_mul_diagonal_le {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℂ)
    (ξ : EuclideanSpace ℂ (Fin n)) :
    (opF (C * Matrix.diagonal ξ.ofLp)).cbNorm ≤ Matrix.l2OpNorm C * ‖ξ‖ := by
  have hnn := mul_nonneg (Matrix.l2OpNorm_nonneg C) (norm_nonneg ξ)
  rw [(opF _).cbNorm_le_iff (isCompletelyBounded_opF _) hnn]
  refine fun k ↦ ContinuousLinearMap.opNorm_le_bound _ hnn fun A ↦ ?_
  rw [OpMatrix.norm_def, ContinuousLinearMap.toMatrix_opAmplify,
    ContinuousLinearMap.matrixNorm_apply]
  let L := diagBlockCLM k (rectCLM C)
  let M := ContinuousLinearMap.blockCLM (A.toMatrix.map (diagCStarRep n))
  let R := diagBlockCLM k (rectCLM (colVec ξ))
  have hfac : ContinuousLinearMap.blockCLM (A.toMatrix.map (opF (C * Matrix.diagonal ξ.ofLp))) =
      L.comp (M.comp R) := by
    ext z p i
    simp only [L, M, R, ContinuousLinearMap.comp_apply, diagBlockCLM_apply,
      ContinuousLinearMap.blockCLM_apply, Matrix.map_apply, map_sum]
    refine congrArg (fun v : EuclideanSpace ℂ (Fin m) ↦ v.ofLp i)
      (Finset.sum_congr rfl fun q _ ↦ ?_)
    rw [opF_stinespring_formula _ C ξ rfl, diagCStarRep_apply, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, rectCLM_mul, rectCLM_mul, Matrix.mul_assoc]
  rw [hfac]
  exact (opNorm_comp_le_mul (Matrix.l2OpNorm_nonneg C)
    ((norm_diagBlockCLM_le k _).trans_eq (norm_rectCLM_eq_l2OpNorm C))
    (opNorm_comp_le_mul (norm_nonneg A) (norm_blockCLM_map_diagCStarRep A).le
      ((norm_diagBlockCLM_le k _).trans_eq
        ((norm_rectCLM_eq_l2OpNorm _).trans (l2OpNorm_colVec ξ))))).trans_eq (by ring)

/-- Reverse Stinespring upper bound for `opG`: any factorization `diagonal η * D` satisfies
`(opG (Matrix.diagonal η.ofLp * D)).cbNorm ≤ ‖η‖ * Matrix.l2OpNorm D`. -/
theorem cbNorm_opG_diagonal_mul_le {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℂ)
    (η : EuclideanSpace ℂ (Fin m)) :
    (opG (Matrix.diagonal η.ofLp * D)).cbNorm ≤ ‖η‖ * Matrix.l2OpNorm D := by
  let ηbar : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i ↦ star (η.ofLp i)
  have hconj : (Matrix.diagonal η.ofLp * D)ᴴ = Dᴴ * Matrix.diagonal ηbar.ofLp := by
    rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]; rfl
  rw [cbNorm_opG_eq_cbNorm_opF_conjTranspose, hconj]
  exact (cbNorm_opF_mul_diagonal_le Dᴴ ηbar).trans_eq
    (by rw [Matrix.l2OpNorm_conjTranspose, norm_star_toLp, mul_comm])

/-- Stinespring representation formula for `formB X`: when
`X = (Matrix.diagonal η.ofLp)ᴴ * C * Matrix.diagonal ξ.ofLp`, `formB X` evaluates as
`((colVec η)ᴴ * Matrix.diagonal a * C * Matrix.diagonal b * colVec ξ) 0 0`. -/
lemma formB_stinespring_formula {m n : ℕ} (X C : Matrix (Fin m) (Fin n) ℂ)
    (η : EuclideanSpace ℂ (Fin m)) (ξ : EuclideanSpace ℂ (Fin n))
    (hX : X = (Matrix.diagonal η.ofLp)ᴴ * C * Matrix.diagonal ξ.ofLp)
    (a : Fin m → ℂ) (b : Fin n → ℂ) :
    formB X (BilinDom.pair a b) =
      ((colVec η)ᴴ * Matrix.diagonal a * C * Matrix.diagonal b * colVec ξ) 0 0 := by
  subst hX; rw [formB_pair]
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Pi.star_apply]
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, colVec_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, colVec_apply]
  ring

/-- Reverse Stinespring upper bound for `formB`: any factorization
`(diagonal η)ᴴ * C * diagonal ξ` satisfies
`(formB ((Matrix.diagonal η.ofLp)ᴴ * C * Matrix.diagonal ξ.ofLp)).cbNorm ≤
  ‖η‖ * Matrix.l2OpNorm C * ‖ξ‖`. -/
theorem cbNorm_formB_diagonal_mul_diagonal_le {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℂ)
    (η : EuclideanSpace ℂ (Fin m)) (ξ : EuclideanSpace ℂ (Fin n)) :
    (formB ((Matrix.diagonal η.ofLp)ᴴ * C * Matrix.diagonal ξ.ofLp)).cbNorm ≤
      ‖η‖ * Matrix.l2OpNorm C * ‖ξ‖ := by
  set X : Matrix (Fin m) (Fin n) ℂ := (Matrix.diagonal η.ofLp)ᴴ * C * Matrix.diagonal ξ.ofLp
  refine cbNorm_formB_le_of_bound
    (mul_nonneg (mul_nonneg (norm_nonneg η) (Matrix.l2OpNorm_nonneg C)) (norm_nonneg ξ))
    fun k A B x ↦ ?_
  set M := ((formB X).matrixAmplify k (BilinDom.pairOpMatrix ℂ k A B)).toMatrix
  let L₁ := diagBlockCLM k (rectCLM (colVec η)ᴴ)
  let M₁ := ContinuousLinearMap.blockCLM (A.toMatrix.map (diagCStarRep m))
  let L₂ := diagBlockCLM k (rectCLM C)
  let M₂ := ContinuousLinearMap.blockCLM (B.toMatrix.map (diagCStarRep n))
  let L₃ := diagBlockCLM k (rectCLM (colVec ξ))
  let T := L₁.comp (M₁.comp (L₂.comp (M₂.comp L₃)))
  have hT_norm : ‖T‖ ≤ ‖η‖ * Matrix.l2OpNorm C * ‖ξ‖ * (‖A‖ * ‖B‖) :=
    (opNorm_comp_le_mul (norm_nonneg η)
      ((norm_diagBlockCLM_le k _).trans_eq <| by
        rw [norm_rectCLM_eq_l2OpNorm, Matrix.l2OpNorm_conjTranspose, l2OpNorm_colVec])
      (opNorm_comp_le_mul (norm_nonneg A) (norm_blockCLM_map_diagCStarRep A).le
        (opNorm_comp_le_mul (Matrix.l2OpNorm_nonneg C)
          ((norm_diagBlockCLM_le k _).trans_eq (norm_rectCLM_eq_l2OpNorm C))
          (opNorm_comp_le_mul (norm_nonneg B) (norm_blockCLM_map_diagCStarRep B).le
            ((norm_diagBlockCLM_le k _).trans_eq
              ((norm_rectCLM_eq_l2OpNorm _).trans (l2OpNorm_colVec ξ))))))).trans_eq (by ring)
  let zx : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin 1)) :=
    WithLp.toLp 2 fun q ↦ WithLp.toLp 2 fun _ ↦ x.ofLp q
  have hzx : ‖zx‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simp [PiLp.norm_sq_eq_of_L2, zx])
  have hact (p : Fin k) : (T zx p).ofLp 0 = (rectCLM M x).ofLp p := by
    have hM₂ (l : Fin k) (j : Fin n) :
        (M₂ (L₃ zx) l).ofLp j = ∑ q : Fin k, B.toMatrix l q j * (ξ.ofLp j * x.ofLp q) := by
      simp [M₂, L₃, ContinuousLinearMap.blockCLM_apply, diagBlockCLM_apply,
        Matrix.diagonal_apply, zx]
    have hM₁ (i : Fin m) : (M₁ (L₂ (M₂ (L₃ zx))) p).ofLp i = ∑ l : Fin k, A.toMatrix p l i *
        ∑ j : Fin n, C i j * ∑ q : Fin k, B.toMatrix l q j * (ξ.ofLp j * x.ofLp q) := by
      simp [M₁, L₂, ContinuousLinearMap.blockCLM_apply, diagBlockCLM_apply,
        Matrix.diagonal_apply, hM₂]
    rw [rectCLM_matrixAmplify_formB]
    change (L₁ (M₁ (L₂ (M₂ (L₃ zx)))) p).ofLp 0 = _
    simp only [L₁, diagBlockCLM_apply, rectCLM_apply, Matrix.conjTranspose_apply, colVec_apply,
      hM₁, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.map_apply, X, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm_act : ‖rectCLM M x‖ = ‖T zx‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, hact p]
  rw [hnorm_act]
  exact (T.le_opNorm zx).trans <| by
    rw [hzx]; exact mul_le_mul_of_nonneg_right hT_norm (norm_nonneg x)

/-- Grothendieck completely bounded norm estimate for `formB X`:
`(formB X).cbNorm ≤ complexGrothendieckConst * ‖formB X‖`. -/
theorem cbNorm_formB_le {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (formB X).cbNorm ≤ complexGrothendieckConst * ‖formB X‖ := by
  have hnn := mul_nonneg complexGrothendieckConst_nonneg (norm_nonneg (formB X))
  refine cbNorm_formB_le_of_bound hnn fun k A B x ↦ ?_
  set y : EuclideanSpace ℂ (Fin k) :=
    rectCLM ((formB X).matrixAmplify k (BilinDom.pairOpMatrix ℂ k A B)).toMatrix x
  by_cases hy : y = 0
  · rw [hy, norm_zero]; positivity
  have hu (i : Fin m) : ‖rectCLM ((A.toMatrix.map fun f ↦ f i)ᴴ) y‖ ≤ ‖A‖ * ‖y‖ :=
    ((rectCLM _).le_opNorm y).trans <| by
      rw [norm_rectCLM_eq_l2OpNorm, Matrix.l2OpNorm_conjTranspose]
      exact mul_le_mul_of_nonneg_right (l2OpNorm_opMatrix_proj_le A i) (norm_nonneg y)
  have hv (j : Fin n) : ‖rectCLM (B.toMatrix.map fun g ↦ g j) x‖ ≤ ‖B‖ * ‖x‖ :=
    ((rectCLM _).le_opNorm x).trans <| by
      rw [norm_rectCLM_eq_l2OpNorm]
      exact mul_le_mul_of_nonneg_right (l2OpNorm_opMatrix_proj_le B j) (norm_nonneg x)
  have hgroth := norm_sum_sum_mul_inner_le_complexGrothendieckConst_mul X
    (fun i ↦ rectCLM ((A.toMatrix.map fun f ↦ f i)ᴴ) y)
    (fun j ↦ rectCLM (B.toMatrix.map fun g ↦ g j) x)
    (by positivity) (by positivity) hu hv
  have hinner : ⟪y, y⟫_ℂ = ∑ i : Fin m, ∑ j : Fin n,
      X i j * ⟪rectCLM ((A.toMatrix.map fun f ↦ f i)ᴴ) y,
        rectCLM (B.toMatrix.map fun g ↦ g j) x⟫_ℂ := by
    change ⟪y, rectCLM ((formB X).matrixAmplify k (BilinDom.pairOpMatrix ℂ k A B)).toMatrix x⟫_ℂ = _
    rw [rectCLM_matrixAmplify_formB, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, rectCLM_conjTranspose]
  rw [← hinner, show ‖⟪y, y⟫_ℂ‖ = ‖y‖ * ‖y‖ by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg y), sq]] at hgroth
  exact le_of_mul_le_mul_right (by linarith [hgroth]) (norm_pos_iff.mpr hy)

end ReverseStinespring

/-! ### Hahn–Banach Separation and Gram Factorization on Matrices -/

section HahnBanachGram

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private def probSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  { p | (∀ i, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1 }

private lemma convex_probSimplex (n : ℕ) : Convex ℝ (probSimplex n) := fun p hp q hq a b ha hb hab ↦
  ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp.2, hq.2, mul_one, hab]⟩

private lemma isCompact_probSimplex (n : ℕ) : IsCompact (probSimplex n) := by
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_
    fun p hp i _ ↦
      ⟨hp.1 i, (Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)).trans_eq hp.2⟩
  rw [show probSimplex n = (⋂ i : Fin n, { p : Fin n → ℝ | 0 ≤ p i }) ∩
      { p : Fin n → ℝ | ∑ i, p i = 1 } by ext p; simp [probSimplex]]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)

private lemma single_mem_probSimplex {n : ℕ} (i₀ : Fin n) :
    Pi.single i₀ (1 : ℝ) ∈ probSimplex n :=
  ⟨fun i ↦ by by_cases hi : i = i₀ <;> simp [hi], by simp⟩

private lemma norm_sqrt_probSimplex {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ probSimplex n) :
    ‖(WithLp.toLp 2 fun j ↦ (Real.sqrt (p j) : ℂ) : EuclideanSpace ℂ (Fin n))‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  have hterm (j : Fin n) : ‖(Real.sqrt (p j) : ℂ)‖ ^ 2 = p j := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp.1 j)]
  simp_rw [hterm]; exact hp.2

private lemma diagReal_add_smul {k : ℕ} (c a b : ℝ) (p q : Fin k → ℝ) :
    Matrix.diagonal (fun i ↦ ((c * (a • p + b • q) i : ℝ) : ℂ)) =
      a • Matrix.diagonal (fun i ↦ ((c * p i : ℝ) : ℂ)) +
      b • Matrix.diagonal (fun i ↦ ((c * q i : ℝ) : ℂ)) := by
  ext i j; by_cases h : i = j
  · subst h; simp [Complex.real_smul]; ring
  · simp [Matrix.diagonal_apply_ne _ h]

private lemma isHermitian_diagonal_real {k : ℕ} (d : Fin k → ℝ) :
    (Matrix.diagonal fun i ↦ (d i : ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  ext i j; by_cases h : i = j <;> simp [h]

private lemma re_dotProduct_diagonal_inv_sqrt_le {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {p : Fin d → ℝ}
    (hp : ∀ i, 0 ≤ p i) (y : EuclideanSpace ℂ (Fin d)) (s : ℂ) (hs : ‖s‖ = 1) :
    let w : Fin d → ℂ := fun i ↦ if p i = 0 then 0 else s * y.ofLp i / (Real.sqrt (p i) : ℂ)
    (star w ⬝ᵥ ((Matrix.diagonal fun i ↦ ((c * p i : ℝ) : ℂ)) *ᵥ w)).re ≤ c * ‖y‖ ^ 2 := by
  intro w
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  rw [Complex.re_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hpi : p i = 0
  · simp only [w, hpi, ↓reduceIte, mul_zero, Complex.zero_re]; positivity
  · have hppos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hpi)
    simp only [w, hpi, ↓reduceIte]
    rw [mul_left_comm, Complex.re_ofReal_mul, re_star_mul_self]
    simp only [norm_div, norm_mul, hs, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hp i)]
    exact (by field_simp [ne_of_gt hppos] : c * p i * (‖y.ofLp i‖ ^ 2 / p i) = _).le

private lemma exists_gram_neg_of_disjoint_posSemidef {α : Type*} [Fintype α]
    {K : Set (Matrix α α ℂ)} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_herm : ∀ A ∈ K, A.IsHermitian)
    (hdisj : Disjoint K { M : Matrix α α ℂ | M.PosSemidef }) :
    ∃ W : Matrix α α ℂ, ∀ A ∈ K, (A * (Wᴴ * W)).trace.re < 0 := by
  classical
  let E' := EuclideanSpace ℂ (α × α)
  let piEquiv := PiLp.continuousLinearEquiv 2 ℂ (fun _ : α × α ↦ ℂ)
  let e : Matrix α α ℂ ≃L[ℂ] E' :=
    { toFun := fun X ↦ WithLp.toLp 2 fun p : α × α ↦ X p.1 p.2
      invFun := fun v ↦ Matrix.of fun i j ↦ v.ofLp (i, j)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      continuous_toFun := piEquiv.symm.continuous.comp
        (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))
      continuous_invFun := continuous_matrix fun i j ↦
        (continuous_apply (i, j)).comp piEquiv.continuous }
  have hsmul_psd (t : ℝ) (ht : 0 ≤ t) {M : Matrix α α ℂ} (hM : M.PosSemidef) :
      (t • M).PosSemidef := by
    rw [show t • M = ((t : ℂ) • M) by ext i j; simp [Complex.real_smul]]
    exact hM.smul (Complex.le_def.mpr ⟨ht, rfl⟩)
  have hK₂_conv : Convex ℝ { M : Matrix α α ℂ | M.PosSemidef } := fun _ hA _ hB a b ha hb _ ↦
    (hsmul_psd a ha hA).add (hsmul_psd b hb hB)
  obtain ⟨f, u, v, hu, huv, hv⟩ := RCLike.geometric_hahn_banach_compact_closed (𝕜 := ℂ)
    (hK_conv.linear_image (e.toLinearMap.restrictScalars ℝ)) (hK_comp.image e.continuous)
    (hK₂_conv.linear_image (e.toLinearMap.restrictScalars ℝ))
    (e.toHomeomorph.isClosed_image.mpr isClosed_setOfPred_posSemidef)
    (Set.disjoint_image_of_injective e.injective hdisj)
  have hv_neg : v < 0 := by simpa using hv (e 0) ⟨0, Matrix.PosSemidef.zero, rfl⟩
  have hf_nonneg (B : Matrix α α ℂ) (hB : B.PosSemidef) : 0 ≤ (f (e B)).re := by
    by_contra hlt; push Not at hlt
    let t : ℝ := v / (f (e B)).re + 1
    have ht : 0 ≤ t := by linarith [div_pos_of_neg_of_neg hv_neg hlt]
    have hftB : (f (e (t • B))).re = v + (f (e B)).re := by
      rw [show e (t • B) = (t : ℂ) • e B by rw [← map_smul]; congr 1,
        map_smul, smul_eq_mul, Complex.re_ofReal_mul]
      dsimp only [t]; field_simp [ne_of_lt hlt]
    have hv' := hv (e (t • B)) ⟨t • B, hsmul_psd t ht hB, rfl⟩
    simp only [RCLike.re_to_complex] at hv'; linarith
  let Y : Matrix α α ℂ := e.symm ((InnerProductSpace.toDual ℂ E').symm f)
  have hf_tr (A : Matrix α α ℂ) : f (e A) = (A * Yᴴ).trace := by
    rw [show f = InnerProductSpace.toDual ℂ E' (e Y) by simp [Y],
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, ← Finset.univ_product_univ,
      Finset.sum_product, Matrix.trace]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Matrix.diag_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  let H : Matrix α α ℂ := ((2 : ℂ)⁻¹) • (Yᴴ + Y)
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]; congr 1; simp
  have hf_herm {A : Matrix α α ℂ} (hA : A.IsHermitian) : (f (e A)).re = (A * H).trace.re := by
    have hconj : (A * Y).trace.re = (A * Yᴴ).trace.re := by
      calc (A * Y).trace.re = (star (A * Y).trace).re := (Complex.conj_re _).symm
        _ = (A * Y)ᴴ.trace.re := by rw [Matrix.trace_conjTranspose]
        _ = (Yᴴ * A).trace.re := by rw [Matrix.conjTranspose_mul, hA.eq]
        _ = (A * Yᴴ).trace.re := by rw [Matrix.trace_mul_comm]
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
      show ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re,
      hconj, ← hf_tr]; ring
  have hH_psd : H.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH_herm, fun w ↦
      Complex.le_def.mpr ⟨?_, (hH_herm.im_star_dotProduct_mulVec_self w).symm⟩⟩
    let B : Matrix α α ℂ := fun j l ↦ w j * star (w l)
    have hB : B.PosSemidef := by
      simpa [B] using TauCeti.posSemidef_rankOne (α := α) (R := ℂ) (fun j ↦ star (w j))
    have htr : (B * H).trace = star w ⬝ᵥ (H *ᵥ w) := by
      simp only [Matrix.trace, Matrix.diag_apply, B, dotProduct, Matrix.mulVec, Pi.star_apply,
        Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← htr, ← hf_herm hB.isHermitian]; exact hf_nonneg B hB
  obtain ⟨W, hW⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hH_psd
  exact ⟨W, fun A hA ↦ by
    rw [← hW, ← hf_herm (hK_herm A hA)]; exact (hu (e A) ⟨A, hA, rfl⟩).trans (huv.trans hv_neg)⟩

end HahnBanachGram

/-! ### Optimal Bilinear Factorization and Classical Grothendieck Factorization -/

section BilinearFactorization

private lemma exists_probSimplex_posSemidef_fromBlocks {m n : ℕ} [NeZero m] [NeZero n]
    (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (p : Fin m → ℝ) (q : Fin n → ℝ), p ∈ probSimplex m ∧ q ∈ probSimplex n ∧
      (Matrix.fromBlocks (Matrix.diagonal fun i ↦ (((formB X).cbNorm * p i : ℝ) : ℂ)) X Xᴴ
        (Matrix.diagonal fun j ↦ (((formB X).cbNorm * q j : ℝ) : ℂ))).PosSemidef := by
  set r : ℝ := (formB X).cbNorm
  by_contra hno; push Not at hno
  let φ : (Fin m → ℝ) × (Fin n → ℝ) → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
    fun pq ↦ Matrix.fromBlocks (Matrix.diagonal fun i ↦ ((r * pq.1 i : ℝ) : ℂ)) X Xᴴ
      (Matrix.diagonal fun j ↦ ((r * pq.2 j : ℝ) : ℂ))
  have hφ_cont : Continuous φ := continuous_matrix fun s t ↦ by
    rcases s with i | j <;> rcases t with i' | j' <;>
      simp only [φ, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply] <;>
      (try split_ifs) <;> fun_prop
  have hK_conv : Convex ℝ (φ '' (probSimplex m ×ˢ probSimplex n)) := by
    rintro _ ⟨⟨p₁, q₁⟩, ⟨hp₁, hq₁⟩, rfl⟩ _ ⟨⟨p₂, q₂⟩, ⟨hp₂, hq₂⟩, rfl⟩ a b ha hb hab
    refine ⟨(a • p₁ + b • p₂, a • q₁ + b • q₂),
      ⟨convex_probSimplex m hp₁ hp₂ ha hb hab, convex_probSimplex n hq₁ hq₂ ha hb hab⟩, ?_⟩
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    simp only [φ, Matrix.fromBlocks_smul, Matrix.fromBlocks_add, diagReal_add_smul]; congr 1
    · ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      linear_combination -(X i j) * habC
    · ext j i; simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      linear_combination -(Xᴴ j i) * habC
  obtain ⟨W, hW⟩ := exists_gram_neg_of_disjoint_posSemidef hK_conv
    (((isCompact_probSimplex m).prod (isCompact_probSimplex n)).image hφ_cont)
    (by rintro _ ⟨⟨p, q⟩, _, rfl⟩
        exact Matrix.IsHermitian.fromBlocks (isHermitian_diagonal_real _) rfl
          (isHermitian_diagonal_real _))
    (Set.disjoint_left.mpr fun _ ⟨⟨p, q⟩, ⟨hp, hq⟩, hEq⟩ hpsd ↦ by
      subst hEq; exact hno p q hp hq hpsd)
  set G : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ := Wᴴ * W
  let u : Fin m → EuclideanSpace ℂ (Fin (m + n)) := fun i ↦
    WithLp.toLp 2 fun k ↦ star (W (finSumFinEquiv.symm k) (Sum.inl i))
  let v : Fin n → EuclideanSpace ℂ (Fin (m + n)) := fun j ↦
    WithLp.toLp 2 fun k ↦ star (W (finSumFinEquiv.symm k) (Sum.inr j))
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin m ↦ ‖u i‖)
    Finset.univ_nonempty
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ ‖v j‖)
    Finset.univ_nonempty
  set U : ℝ := ‖u i₀‖
  set V : ℝ := ‖v j₀‖
  have hneg := hW (φ (Pi.single i₀ 1, Pi.single j₀ 1))
    ⟨(Pi.single i₀ 1, Pi.single j₀ 1), ⟨single_mem_probSimplex i₀, single_mem_probSimplex j₀⟩, rfl⟩
  have hinner (i : Fin m) (j : Fin n) : G (Sum.inr j) (Sum.inl i) = ⟪u i, v j⟫_ℂ := by
    rw [show G = Wᴴ * W from rfl, Matrix.mul_apply, PiLp.inner_apply,
      ← finSumFinEquiv.symm.sum_comp]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Matrix.conjTranspose_apply, u, v, RCLike.inner_apply, ← RCLike.star_def, star_star]
  have hdiagG (s : Fin m ⊕ Fin n) :
      (G s s).re = ∑ k : Fin (m + n), ‖W (finSumFinEquiv.symm k) s‖ ^ 2 := by
    rw [show G = Wᴴ * W from rfl, Matrix.mul_apply, Complex.re_sum, ← finSumFinEquiv.symm.sum_comp]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.conjTranspose_apply, re_star_mul_self]
  have htr : (φ (Pi.single i₀ 1, Pi.single j₀ 1) * G).trace.re =
      r * U ^ 2 + r * V ^ 2 + 2 * (∑ i : Fin m, ∑ j : Fin n, X i j * ⟪u i, v j⟫_ℂ).re := by
    have hGherm : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self W
    have h4 : ∑ j : Fin n, ∑ i : Fin m, Xᴴ j i * G (Sum.inl i) (Sum.inr j) =
        star (∑ i : Fin m, ∑ j : Fin n, X i j * ⟪u i, v j⟫_ℂ) := by
      rw [star_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [star_mul, ← hinner i j, Matrix.conjTranspose_apply, mul_comm]
        exact congrArg (· * star (X i j)) (hGherm.apply (Sum.inl i) (Sum.inr j)).symm
    rw [Matrix.trace, Fintype.sum_sum_type]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type, φ,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hinner, h4, Complex.add_re, Complex.star_def,
      Complex.conj_re]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Pi.single_eq_same, mul_one, Complex.re_ofReal_mul, hdiagG,
      show ∑ k, ‖W (finSumFinEquiv.symm k) (Sum.inl i₀)‖ ^ 2 = U ^ 2 by
        simp [U, EuclideanSpace.norm_sq_eq, u],
      show ∑ k, ‖W (finSumFinEquiv.symm k) (Sum.inr j₀)‖ ^ 2 = V ^ 2 by
        simp [V, EuclideanSpace.norm_sq_eq, v]]; ring
  rw [htr] at hneg
  have hcb_bound : ‖∑ i : Fin m, ∑ j : Fin n, X i j * ⟪u i, v j⟫_ℂ‖ ≤ r * U * V := by
    rcases (norm_nonneg (u i₀)).eq_or_lt with hU0 | hUpos
    · have hu0 (i : Fin m) : u i = 0 := norm_eq_zero.mp
        (le_antisymm ((hi₀ i (Finset.mem_univ i)).trans_eq hU0.symm) (norm_nonneg _))
      simp [hu0, U, ← hU0]
    rcases (norm_nonneg (v j₀)).eq_or_lt with hV0 | hVpos
    · have hv0 (j : Fin n) : v j = 0 := norm_eq_zero.mp
        (le_antisymm ((hj₀ j (Finset.mem_univ j)).trans_eq hV0.symm) (norm_nonneg _))
      simp [hv0, V, ← hV0]
    have hu1 (i : Fin m) : ‖U⁻¹ • u i‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hUpos)]
      exact inv_mul_le_one_of_le₀ (hi₀ i (Finset.mem_univ i)) hUpos.le
    have hv1 (j : Fin n) : ‖V⁻¹ • v j‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hVpos)]
      exact inv_mul_le_one_of_le₀ (hj₀ j (Finset.mem_univ j)) hVpos.le
    have key := (norm_sum_sum_mul_inner_le_matrixAmplify_formB X
      (fun i ↦ U⁻¹ • u i) (fun j ↦ V⁻¹ • v j) hu1 hv1).trans
      (ContinuousMultilinearMap.norm_matrixAmplify_le_cbNorm (isCompletelyBounded_formB X) (m + n))
    have hscale : (∑ i : Fin m, ∑ j : Fin n, X i j * ⟪U⁻¹ • u i, V⁻¹ • v j⟫_ℂ) =
        (U * V)⁻¹ • ∑ i : Fin m, ∑ j : Fin n, X i j * ⟪u i, v j⟫_ℂ := by
      rw [Complex.real_smul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal]; push_cast; ring
    rw [hscale, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (mul_pos hUpos hVpos))] at key
    linarith [(inv_mul_le_iff₀ (mul_pos hUpos hVpos)).mp key]
  have hre_ge := (neg_le_neg hcb_bound).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  have hsq_nn : 0 ≤ r * (U - V) ^ 2 := mul_nonneg (formB X).cbNorm_nonneg (sq_nonneg _)
  nlinarith

/-- Norm-optimal unit-vector factorization for `formB X`: there exist unit vectors
`η : EuclideanSpace ℂ (Fin m)`, `ξ : EuclideanSpace ℂ (Fin n)` and a matrix
`C : Matrix (Fin m) (Fin n) ℂ` with `Matrix.l2OpNorm C = (formB X).cbNorm`,
`(formB X).cbNorm ≤ complexGrothendieckConst * ‖formB X‖`,
`X = (Matrix.diagonal η.ofLp)ᴴ * C * Matrix.diagonal ξ.ofLp`, and the corresponding Stinespring
representation of `formB X`. -/
theorem exists_unit_formB_factorization {m n : ℕ} [NeZero m] [NeZero n]
    (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (η : EuclideanSpace ℂ (Fin m)) (ξ : EuclideanSpace ℂ (Fin n))
      (C : Matrix (Fin m) (Fin n) ℂ),
      ‖η‖ = 1 ∧ ‖ξ‖ = 1 ∧ Matrix.l2OpNorm C = (formB X).cbNorm ∧
      (formB X).cbNorm ≤ complexGrothendieckConst * ‖formB X‖ ∧
      X = (Matrix.diagonal η.ofLp)ᴴ * C * Matrix.diagonal ξ.ofLp ∧
      ∀ (a : Fin m → ℂ) (b : Fin n → ℂ),
        formB X (BilinDom.pair a b) =
          ((colVec η)ᴴ * Matrix.diagonal a * C * Matrix.diagonal b * colVec ξ) 0 0 := by
  set r : ℝ := (formB X).cbNorm
  obtain ⟨p, q, hp, hq, hpsd⟩ := exists_probSimplex_posSemidef_fromBlocks X
  let η : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i ↦ (Real.sqrt (p i) : ℂ)
  let ξ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ (Real.sqrt (q j) : ℂ)
  let C : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j ↦
    if p i = 0 ∨ q j = 0 then 0 else X i j / ((Real.sqrt (p i) * Real.sqrt (q j) : ℝ) : ℂ)
  have hη : ‖η‖ = 1 := norm_sqrt_probSimplex hp
  have hξ : ‖ξ‖ = 1 := norm_sqrt_probSimplex hq
  have hzero_right {j : Fin n} (hqj : q j = 0) (i : Fin m) : X i j = 0 := by
    have h22 : (Matrix.diagonal fun k : Fin n ↦ ((r * q k : ℝ) : ℂ)) *ᵥ
        Pi.single j (1 : ℂ) = 0 := by
      ext k; rw [Matrix.mulVec_diagonal]; by_cases h : k = j <;> simp [h, hqj]
    simpa [Matrix.mulVec_single_one] using
      congrFun (hpsd.toBlocks₁₂_mulVec_eq_zero (x := Pi.single j 1) (by simpa using h22)) i
  have hzero_left {i : Fin m} (hpi : p i = 0) (j : Fin n) : X i j = 0 := by
    have h11 : (Matrix.diagonal fun k : Fin m ↦ ((r * p k : ℝ) : ℂ)) *ᵥ
        Pi.single i (1 : ℂ) = 0 := by
      ext k; rw [Matrix.mulVec_diagonal]; by_cases h : k = i <;> simp [h, hpi]
    simpa [Matrix.mulVec_single_one] using
      congrFun (hpsd.toBlocks₂₁_mulVec_eq_zero (x := Pi.single i 1) (by simpa using h11)) j
  have hX : X = (Matrix.diagonal η.ofLp)ᴴ * C * Matrix.diagonal ξ.ofLp := by
    ext i j; rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    dsimp only [C, η, ξ, Matrix.of_apply, Pi.star_apply]
    by_cases h0 : p i = 0 ∨ q j = 0
    · rcases h0 with hpi | hqj
      · simp [hpi, hzero_left hpi j]
      · simp [hqj, hzero_right hqj i]
    · push Not at h0
      have hsq : ((Real.sqrt (p i) * Real.sqrt (q j) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_ne_zero
          (ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hp.1 i) (Ne.symm h0.1))))
          (ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hq.1 j) (Ne.symm h0.2)))))
      simp only [h0.1, h0.2, or_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      rw [show (Real.sqrt (p i) : ℂ) * (X i j / ((Real.sqrt (p i) * Real.sqrt (q j) : ℝ) : ℂ)) *
          (Real.sqrt (q j) : ℂ) = X i j * (((Real.sqrt (p i) * Real.sqrt (q j) : ℝ) : ℂ) /
          ((Real.sqrt (p i) * Real.sqrt (q j) : ℝ) : ℂ)) by push_cast; ring, div_self hsq, mul_one]
  have hC_le : Matrix.l2OpNorm C ≤ r := by
    rw [← norm_rectCLM_eq_l2OpNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (formB X).cbNorm_nonneg fun z ↦ ?_
    set y : EuclideanSpace ℂ (Fin m) := rectCLM C z
    by_cases hy : y = 0
    · rw [hy, norm_zero]; exact mul_nonneg (formB X).cbNorm_nonneg (norm_nonneg z)
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun hz0 ↦ hy (by simp [y, hz0])
    let y' : EuclideanSpace ℂ (Fin m) := ‖y‖⁻¹ • y
    let z' : EuclideanSpace ℂ (Fin n) := ‖z‖⁻¹ • z
    have hy' : ‖y'‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hy_pos)]
    have hz' : ‖z'‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hz_pos)]
    let w₁ : Fin m → ℂ := fun i ↦
      if p i = 0 then 0 else (-1 : ℂ) * y'.ofLp i / (Real.sqrt (p i) : ℂ)
    let w₂ : Fin n → ℂ := fun j ↦
      if q j = 0 then 0 else (1 : ℂ) * z'.ofLp j / (Real.sqrt (q j) : ℂ)
    have hquad := hpsd.re_dotProduct_nonneg (Sum.elim w₁ w₂)
    have h11 : (star w₁ ⬝ᵥ ((Matrix.diagonal fun i ↦ ((r * p i : ℝ) : ℂ)) *ᵥ w₁)).re ≤ r := by
      simpa only [hy', one_pow, mul_one] using
        re_dotProduct_diagonal_inv_sqrt_le (formB X).cbNorm_nonneg hp.1 y' (-1 : ℂ) (by simp)
    have h22 : (star w₂ ⬝ᵥ ((Matrix.diagonal fun j ↦ ((r * q j : ℝ) : ℂ)) *ᵥ w₂)).re ≤ r := by
      simpa only [hz', one_pow, mul_one] using
        re_dotProduct_diagonal_inv_sqrt_le (formB X).cbNorm_nonneg hq.1 z' (1 : ℂ) norm_one
    have h12 : star w₁ ⬝ᵥ (X *ᵥ w₂) = -((‖y‖ / ‖z‖ : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      have hterm (i : Fin m) (j : Fin n) :
          star (w₁ i) * (X i j * w₂ j) = -(star (y'.ofLp i) * (C i j * z'.ofLp j)) := by
        by_cases h0 : p i = 0 ∨ q j = 0
        · rcases h0 with hpi | hqj
          · simp [w₁, C, hpi]
          · simp [w₂, C, hqj]
        · push Not at h0
          simp only [w₁, w₂, C, Matrix.of_apply, h0.1, h0.2, or_self, ↓reduceIte, neg_mul, one_mul,
            star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
      simp_rw [hterm, Finset.sum_neg_distrib]; congr 1
      rw [show ∑ i : Fin m, ∑ j : Fin n, star (y'.ofLp i) * (C i j * z'.ofLp j) =
          ⟪y', rectCLM C z'⟫_ℂ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, rectCLM_apply,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
        show rectCLM C z' = ‖z‖⁻¹ • y by simp [z', y]]
      dsimp only [y']
      rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
      have hy_ne : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy_pos)
      push_cast; field_simp [hy_ne]
    have h21 : (star w₂ ⬝ᵥ (Xᴴ *ᵥ w₁)).re = -(‖y‖ / ‖z‖) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
        show star (X *ᵥ w₂) ⬝ᵥ w₁ = star (star w₁ ⬝ᵥ (X *ᵥ w₂)) by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star],
        h12]
      simp
    have hsum : star (Sum.elim w₁ w₂) ⬝ᵥ
        (Matrix.fromBlocks (Matrix.diagonal fun i ↦ ((r * p i : ℝ) : ℂ)) X Xᴴ
          (Matrix.diagonal fun j ↦ ((r * q j : ℝ) : ℂ)) *ᵥ Sum.elim w₁ w₂) =
        (star w₁ ⬝ᵥ ((Matrix.diagonal fun i ↦ ((r * p i : ℝ) : ℂ)) *ᵥ w₁) +
          star w₁ ⬝ᵥ (X *ᵥ w₂)) +
        (star w₂ ⬝ᵥ (Xᴴ *ᵥ w₁) +
          star w₂ ⬝ᵥ ((Matrix.diagonal fun j ↦ ((r * q j : ℝ) : ℂ)) *ᵥ w₂)) := by
      rw [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
      simp only [Pi.star_apply, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mul_add,
        Finset.sum_add_distrib, dotProduct]; rfl
    rw [RCLike.re_to_complex, hsum, Complex.add_re, Complex.add_re, Complex.add_re, h12, h21,
      Complex.neg_re, Complex.ofReal_re] at hquad
    exact (div_le_iff₀ hz_pos).mp (by linarith)
  have hC_ge : r ≤ Matrix.l2OpNorm C := by
    have hcb := cbNorm_formB_diagonal_mul_diagonal_le C η ξ
    rwa [← hX, hη, hξ, one_mul, mul_one] at hcb
  exact ⟨η, ξ, C, hη, hξ, le_antisymm hC_le hC_ge, cbNorm_formB_le X, hX,
    formB_stinespring_formula X C η ξ hX⟩

/-- General norm-optimal factorization for `formB X` valid for all dimensions `m, n : ℕ`. -/
theorem exists_formB_factorization {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (η : EuclideanSpace ℂ (Fin m)) (ξ : EuclideanSpace ℂ (Fin n))
      (C : Matrix (Fin m) (Fin n) ℂ),
      ‖η‖ ≤ 1 ∧ ‖ξ‖ ≤ 1 ∧ Matrix.l2OpNorm C = (formB X).cbNorm ∧
      ‖η‖ * Matrix.l2OpNorm C * ‖ξ‖ = (formB X).cbNorm ∧
      (formB X).cbNorm ≤ complexGrothendieckConst * ‖formB X‖ ∧
      X = (Matrix.diagonal η.ofLp)ᴴ * C * Matrix.diagonal ξ.ofLp ∧
      ∀ (a : Fin m → ℂ) (b : Fin n → ℂ),
        formB X (BilinDom.pair a b) =
          ((colVec η)ᴴ * Matrix.diagonal a * C * Matrix.diagonal b * colVec ξ) 0 0 := by
  by_cases hmn : m = 0 ∨ n = 0
  · have hX0 : X = 0 := by ext i j; rcases hmn with rfl | rfl <;> exact Fin.elim0 ‹_›
    have hcb0 : (formB X).cbNorm = 0 := by
      subst hX0
      rw [show formB (0 : Matrix (Fin m) (Fin n) ℂ) = 0 by
        ext v
        obtain ⟨a, b, rfl⟩ : ∃ (a : Fin m → ℂ) (b : Fin n → ℂ), v = BilinDom.pair a b :=
          ⟨v 0, v 1, (BilinDom.pair_eta v).symm⟩
        simp [formB_pair], ContinuousMultilinearMap.cbNorm_zero]
    exact ⟨0, 0, 0, by simp, by simp, by simp [hcb0], by simp [hcb0], cbNorm_formB_le X,
      by simp [hX0], formB_stinespring_formula X 0 0 0 (by simp [hX0])⟩
  · push Not at hmn
    have : NeZero m := ⟨hmn.1⟩; have : NeZero n := ⟨hmn.2⟩
    obtain ⟨η, ξ, C, hη, hξ, hC, hgb, hX, hst⟩ := exists_unit_formB_factorization X
    exact ⟨η, ξ, C, hη.le, hξ.le, hC, by rw [hη, hξ, hC, one_mul, mul_one], hgb, hX, hst⟩

/-- Classical Grothendieck matrix factorization: every complex `m × n` matrix `X` factors as
`X = (Matrix.diagonal η.ofLp)ᴴ * T * Matrix.diagonal ξ.ofLp` with unit vectors `η`, `ξ` and
`Matrix.l2OpNorm T ≤ complexGrothendieckConst * ‖formB X‖`. -/
theorem exists_grothendieck_factorization {m n : ℕ} [NeZero m] [NeZero n]
    (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (η : EuclideanSpace ℂ (Fin m)) (ξ : EuclideanSpace ℂ (Fin n))
      (T : Matrix (Fin m) (Fin n) ℂ),
      ‖η‖ = 1 ∧ ‖ξ‖ = 1 ∧ Matrix.l2OpNorm T ≤ complexGrothendieckConst * ‖formB X‖ ∧
      X = (Matrix.diagonal η.ofLp)ᴴ * T * Matrix.diagonal ξ.ofLp := by
  obtain ⟨η, ξ, C, hη, hξ, hC, hgb, hX, _⟩ := exists_unit_formB_factorization X
  exact ⟨η, ξ, C, hη, hξ, hC.le.trans hgb, hX⟩

end BilinearFactorization

/-! ### Optimal One-Sided Linear Factorizations for `opF` and `opG` -/

section LinearFactorization

private lemma exists_probSimplex_posSemidef_sub {m n : ℕ} [NeZero n]
    (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ p ∈ probSimplex n,
      (Matrix.diagonal (fun j ↦ (((opF X).cbNorm ^ 2 * p j : ℝ) : ℂ)) - Xᴴ * X).PosSemidef := by
  set r : ℝ := (opF X).cbNorm
  by_contra hno; push Not at hno
  let φ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ :=
    fun p ↦ Matrix.diagonal (fun j ↦ ((r ^ 2 * p j : ℝ) : ℂ)) - Xᴴ * X
  have hφ_cont : Continuous φ := continuous_matrix fun j l ↦ by
    simp only [φ, Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> fun_prop
  have hK_conv : Convex ℝ (φ '' probSimplex n) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ a b ha hb hab
    refine ⟨a • p₁ + b • p₂, convex_probSimplex n hp₁ hp₂ ha hb hab, ?_⟩
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    simp only [φ, smul_sub, sub_add_sub_comm, diagReal_add_smul]; congr 1
    ext j l; simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    linear_combination -((Xᴴ * X) j l) * habC
  obtain ⟨W, hW⟩ := exists_gram_neg_of_disjoint_posSemidef hK_conv
    ((isCompact_probSimplex n).image hφ_cont)
    (by rintro _ ⟨p, _, rfl⟩
        exact (isHermitian_diagonal_real _).sub (Matrix.isHermitian_conjTranspose_mul_self X))
    (Set.disjoint_left.mpr fun _ ⟨p, hp, hEq⟩ hpsd ↦ by subst hEq; exact hno p hp hpsd)
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun j ↦ WithLp.toLp 2 fun k ↦ star (W k j)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ ‖v j‖)
    Finset.univ_nonempty
  set M : ℝ := ‖v j₀‖
  have hneg := hW (φ (Pi.single j₀ 1)) ⟨Pi.single j₀ 1, single_mem_probSimplex j₀, rfl⟩
  have hdiag : ((Wᴴ * W) j₀ j₀).re = M ^ 2 := by
    rw [Matrix.mul_apply, Complex.re_sum, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.conjTranspose_apply, re_star_mul_self]; simp [v]
  have hgram : ((Xᴴ * X) * (Wᴴ * W)).trace.re = ∑ i : Fin m, ‖∑ j : Fin n, X i j • v j‖ ^ 2 := by
    have htr : ((Xᴴ * X) * (Wᴴ * W)).trace = ((X * Wᴴ)ᴴ * (X * Wᴴ)).trace := by
      calc ((Xᴴ * X) * (Wᴴ * W)).trace = (Xᴴ * (X * (Wᴴ * W))).trace := by rw [Matrix.mul_assoc]
        _ = (X * (Wᴴ * W) * Xᴴ).trace := Matrix.trace_mul_comm _ _
        _ = ((X * Wᴴ) * (W * Xᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((W * Xᴴ) * (X * Wᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = ((X * Wᴴ)ᴴ * (X * Wᴴ)).trace := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hdiag_re (k : Fin n) :
        (((X * Wᴴ)ᴴ * (X * Wᴴ)).diag k).re = ∑ i : Fin m, ‖(X * Wᴴ) i k‖ ^ 2 := by
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.conjTranspose_apply, re_star_mul_self]
    rw [htr, Matrix.trace, Complex.re_sum,
      Finset.sum_congr rfl fun k _ ↦ hdiag_re k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (‖·‖ ^ 2) ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, v]
  have hdiag_tr : (Matrix.diagonal
      (fun j ↦ ((r ^ 2 * (Pi.single j₀ (1 : ℝ) : Fin n → ℝ) j : ℝ) : ℂ)) * (Wᴴ * W)).trace.re =
      r ^ 2 * M ^ 2 := by
    rw [Matrix.trace, Complex.re_sum, Finset.sum_eq_single j₀]
    · rw [Matrix.diag_apply, Matrix.diagonal_mul, Pi.single_eq_same, mul_one,
        Complex.re_ofReal_mul, hdiag]
    · intro j _ hj; simp [Matrix.diag_apply, Matrix.diagonal_mul, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [show φ (Pi.single j₀ 1) * (Wᴴ * W) =
      Matrix.diagonal (fun j ↦ ((r ^ 2 * (Pi.single j₀ (1 : ℝ) : Fin n → ℝ) j : ℝ) : ℂ)) *
        (Wᴴ * W) - (Xᴴ * X) * (Wᴴ * W) from Matrix.sub_mul _ _ _,
    Matrix.trace_sub, Complex.sub_re, hdiag_tr, hgram] at hneg
  rcases (norm_nonneg (v j₀)).eq_or_lt with hM0 | hMpos
  · have hv0 (j : Fin n) : v j = 0 := norm_eq_zero.mp
      (le_antisymm ((hj₀ j (Finset.mem_univ j)).trans_eq hM0.symm) (norm_nonneg _))
    simp [hv0, M, ← hM0] at hneg
  · have hu1 (j : Fin n) : ‖M⁻¹ • v j‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMpos)]
      exact inv_mul_le_one_of_le₀ (hj₀ j (Finset.mem_univ j)) hMpos.le
    have hkey := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (sum_norm_sq_smul_le_cbNorm_opF X (fun j ↦ M⁻¹ • v j) hu1) 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hkey
    have hsc : (∑ i : Fin m, ‖∑ j : Fin n, X i j • (M⁻¹ • v j)‖ ^ 2) =
        (M ^ 2)⁻¹ * ∑ i : Fin m, ‖∑ j : Fin n, X i j • v j‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (∑ j : Fin n, X i j • (M⁻¹ • v j)) = M⁻¹ • ∑ j : Fin n, X i j • v j by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMpos), mul_pow, inv_pow]
    rw [hsc, inv_mul_le_iff₀ (sq_pos_of_pos hMpos)] at hkey
    linarith

/-- Norm-optimal unit-vector factorization for `opF X`: there exist a unit vector
`ξ : EuclideanSpace ℂ (Fin n)` and a matrix `C : Matrix (Fin m) (Fin n) ℂ` with
`Matrix.l2OpNorm C = (opF X).cbNorm`, `X = C * Matrix.diagonal ξ.ofLp`, and the corresponding
Stinespring representation of `opF X`. -/
theorem exists_unit_opF_factorization {m n : ℕ} [NeZero n] (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (ξ : EuclideanSpace ℂ (Fin n)) (C : Matrix (Fin m) (Fin n) ℂ),
      ‖ξ‖ = 1 ∧ Matrix.l2OpNorm C = (opF X).cbNorm ∧
      (opF X).cbNorm ≤ littleGrothendieckConst * ‖opF X‖ ∧
      X = C * Matrix.diagonal ξ.ofLp ∧
      ∀ a : Fin n → ℂ, opF X a = rectCLM (C * Matrix.diagonal a * colVec ξ) := by
  set r : ℝ := (opF X).cbNorm
  obtain ⟨p, hp, hpsd⟩ := exists_probSimplex_posSemidef_sub X
  let ξ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ (Real.sqrt (p j) : ℂ)
  let C : Matrix (Fin m) (Fin n) ℂ :=
    Matrix.of fun i j ↦ if p j = 0 then 0 else X i j / (Real.sqrt (p j) : ℂ)
  have hξ : ‖ξ‖ = 1 := norm_sqrt_probSimplex hp
  have hcol_zero {j : Fin n} (hpj : p j = 0) (i : Fin m) : X i j = 0 := by
    have h0 := hpsd.re_dotProduct_nonneg (Pi.single j (1 : ℂ))
    rw [RCLike.re_to_complex, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at h0
    have h1 : (star (Pi.single j (1 : ℂ)) ⬝ᵥ
        ((Matrix.diagonal fun k ↦ ((r ^ 2 * p k : ℝ) : ℂ)) *ᵥ Pi.single j 1)).re = 0 := by
      simp [hpj]
    have h2 : (star (Pi.single j (1 : ℂ)) ⬝ᵥ ((Xᴴ * X) *ᵥ Pi.single j 1)).re =
        ∑ i' : Fin m, ‖X i' j‖ ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
        Matrix.mulVec_single_one, dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun i' _ ↦ by
        rw [Pi.star_apply, re_star_mul_self, Matrix.col_apply]
    rw [h1, h2] at h0
    have hi : ‖X i j‖ ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun i' _ ↦ sq_nonneg ‖X i' j‖) (Finset.mem_univ i)).trans (by linarith)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))
  have hX : X = C * Matrix.diagonal ξ.ofLp := by
    ext i j; rw [Matrix.mul_diagonal]; dsimp only [C, ξ, Matrix.of_apply]
    by_cases hpj : p j = 0
    · simp [hpj, hcol_zero hpj i]
    · have hsq : (Real.sqrt (p j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hp.1 j) (Ne.symm hpj))))
      simp [hpj, div_mul_cancel₀ _ hsq]
  have hC_le : Matrix.l2OpNorm C ≤ r := by
    rw [← norm_rectCLM_eq_l2OpNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (opF X).cbNorm_nonneg fun z ↦
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (opF X).cbNorm_nonneg (norm_nonneg z))).mp ?_
    let w : Fin n → ℂ := fun j ↦ if p j = 0 then 0 else (1 : ℂ) * z.ofLp j / (Real.sqrt (p j) : ℂ)
    have hCz (i : Fin m) : (rectCLM C z).ofLp i = (X *ᵥ w) i := by
      simp only [rectCLM_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hpj : p j = 0
      · simp [C, w, hpj]
      · simp only [C, Matrix.of_apply, w, hpj, ↓reduceIte, one_mul]; ring
    have hnorm : ‖rectCLM C z‖ ^ 2 = (star w ⬝ᵥ ((Xᴴ * X) *ᵥ w)).re := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct,
        Complex.re_sum, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.star_apply, re_star_mul_self, hCz i]
    have hquad := hpsd.re_dotProduct_nonneg w
    rw [RCLike.re_to_complex, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hquad
    have hdiag := re_dotProduct_diagonal_inv_sqrt_le (sq_nonneg r) hp.1 z (1 : ℂ) norm_one
    rw [mul_pow]; linarith
  have hC_ge : r ≤ Matrix.l2OpNorm C := by
    have hcb := cbNorm_opF_mul_diagonal_le C ξ; rwa [← hX, hξ, mul_one] at hcb
  exact ⟨ξ, C, hξ, le_antisymm hC_le hC_ge, cbNorm_opF_le X, hX,
    opF_stinespring_formula X C ξ hX⟩

/-- General norm-optimal factorization for `opF X` valid for all dimensions `m, n : ℕ`. -/
theorem exists_opF_factorization {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (ξ : EuclideanSpace ℂ (Fin n)) (C : Matrix (Fin m) (Fin n) ℂ),
      ‖ξ‖ ≤ 1 ∧ Matrix.l2OpNorm C = (opF X).cbNorm ∧
      Matrix.l2OpNorm C * ‖ξ‖ = (opF X).cbNorm ∧
      X = C * Matrix.diagonal ξ.ofLp ∧
      ∀ a : Fin n → ℂ, opF X a = rectCLM (C * Matrix.diagonal a * colVec ξ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hX0 : X = 0 := Subsingleton.elim X 0
    have hcb0 : (opF X).cbNorm = 0 := by
      subst hX0
      rw [show opF (0 : Matrix (Fin m) (Fin 0) ℂ) = 0 by ext a ξ i; simp,
        ContinuousLinearMap.cbNorm_zero]
    exact ⟨0, 0, by simp, by simp [hcb0], by simp [hcb0], by simp [hX0],
      opF_stinespring_formula X 0 0 (by simp [hX0])⟩
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    obtain ⟨ξ, C, hξ, hC, _, hX, hst⟩ := exists_unit_opF_factorization X
    exact ⟨ξ, C, hξ.le, hC, by rw [hC, hξ, mul_one], hX, hst⟩

/-- Norm-optimal unit-vector factorization for `opG X`: there exist a unit vector
`η : EuclideanSpace ℂ (Fin m)` and a matrix `D : Matrix (Fin m) (Fin n) ℂ` with
`Matrix.l2OpNorm D = (opG X).cbNorm`, `X = Matrix.diagonal η.ofLp * D`, and the corresponding
Stinespring representation of `opG X`. -/
theorem exists_unit_opG_factorization {m n : ℕ} [NeZero m] (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (η : EuclideanSpace ℂ (Fin m)) (D : Matrix (Fin m) (Fin n) ℂ),
      ‖η‖ = 1 ∧ Matrix.l2OpNorm D = (opG X).cbNorm ∧
      (opG X).cbNorm ≤ littleGrothendieckConst * ‖opG X‖ ∧
      X = Matrix.diagonal η.ofLp * D ∧
      ∀ a : Fin m → ℂ, opG X a = rectCLM (rowVec η * Matrix.diagonal a * D) := by
  obtain ⟨ξ, C, hξ, hC, _, hX, _⟩ := exists_unit_opF_factorization Xᴴ
  let η : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i ↦ star (ξ.ofLp i)
  have hX' : X = Matrix.diagonal η.ofLp * Cᴴ := by
    have h := congrArg Matrix.conjTranspose hX
    rwa [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.diagonal_conjTranspose] at h
  exact ⟨η, Cᴴ, (norm_star_toLp ξ).trans hξ,
    by rw [Matrix.l2OpNorm_conjTranspose, hC, cbNorm_opG_eq_cbNorm_opF_conjTranspose],
    cbNorm_opG_le X, hX', opG_stinespring_formula X Cᴴ η hX'⟩

/-- General norm-optimal factorization for `opG X` valid for all dimensions `m, n : ℕ`. -/
theorem exists_opG_factorization {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (η : EuclideanSpace ℂ (Fin m)) (D : Matrix (Fin m) (Fin n) ℂ),
      ‖η‖ ≤ 1 ∧ Matrix.l2OpNorm D = (opG X).cbNorm ∧
      ‖η‖ * Matrix.l2OpNorm D = (opG X).cbNorm ∧
      X = Matrix.diagonal η.ofLp * D ∧
      ∀ a : Fin m → ℂ, opG X a = rectCLM (rowVec η * Matrix.diagonal a * D) := by
  obtain ⟨ξ, C, hξ, hC, hmul, hX, _⟩ := exists_opF_factorization Xᴴ
  let η : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i ↦ star (ξ.ofLp i)
  have hX' : X = Matrix.diagonal η.ofLp * Cᴴ := by
    have h := congrArg Matrix.conjTranspose hX
    rwa [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.diagonal_conjTranspose] at h
  exact ⟨η, Cᴴ, (norm_star_toLp ξ).le.trans hξ,
    by rw [Matrix.l2OpNorm_conjTranspose, hC, cbNorm_opG_eq_cbNorm_opF_conjTranspose],
    by rw [norm_star_toLp, Matrix.l2OpNorm_conjTranspose, mul_comm, hmul,
      cbNorm_opG_eq_cbNorm_opF_conjTranspose],
    hX', opG_stinespring_formula X Cᴴ η hX'⟩

end LinearFactorization

end

end Papers.arxiv_2301_05005
