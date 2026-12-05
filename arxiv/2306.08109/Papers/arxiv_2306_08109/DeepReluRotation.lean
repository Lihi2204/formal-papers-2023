module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Anastasios Kyrillidis,
   "Provable Accelerated Convergence of Nesterov's Momentum for Deep ReLU Neural Networks",
   arXiv:2306.08109 (v1), https://arxiv.org/abs/2306.08109. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08109.DeepReluAssumptions

/-!
# Full-Space Orthogonal Output Partition for Overparameterized Deep ReLU Networks

Full-space orthogonal output-layer rotation `Q = [U₀, U_perp]` for overparameterized deep ReLU
networks (`n ≤ dims (Fin.last L)`), verification of all six standing optimization assumptions on
the full parameter space without subspace restriction, and exact coordinate equivalence for
unconstrained Nesterov's momentum (`nesterovIter (dnnObj X Y)`).
-/

public section

namespace Papers.arxiv_2306_08109

open Filter Metric Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Orthonormal complement of `initialFeatureBasis` -/

section OrthBasis
variable {L n : ℕ} {dims : Fin (L + 1) → ℕ} (hnp : n ≤ dims (Fin.last L))
  (X : Matrix (Fin n) (Fin (dims 0)) ℝ)
  (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)

/-- Orthonormal complement `U_perp` of `initialFeatureBasis hnp X W₀` in `ℝ^{dims (Fin.last L)}`. -/
noncomputable def initialFeatureOrthBasis :
    Matrix (Fin (dims (Fin.last L))) (Fin (dims (Fin.last L) - n)) ℝ :=
  Classical.choose (Matrix.exists_isOrthonormalCols_compl
    (initialFeatureBasis_isOrthonormalCols hnp X W₀))

theorem initialFeatureOrthBasis_isOrthonormalCols :
    (initialFeatureOrthBasis hnp X W₀).IsOrthonormalCols :=
  (Classical.choose_spec (Matrix.exists_isOrthonormalCols_compl
    (initialFeatureBasis_isOrthonormalCols hnp X W₀))).1

theorem initialFeatureBasis_transpose_mul_orth :
    (initialFeatureBasis hnp X W₀)ᵀ * initialFeatureOrthBasis hnp X W₀ = 0 :=
  (Classical.choose_spec (Matrix.exists_isOrthonormalCols_compl
    (initialFeatureBasis_isOrthonormalCols hnp X W₀))).2.1

theorem initialFeatureOrthBasis_transpose_mul_basis :
    (initialFeatureOrthBasis hnp X W₀)ᵀ * initialFeatureBasis hnp X W₀ = 0 := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose (initialFeatureBasis_transpose_mul_orth hnp X W₀)

theorem initialFeatureBasis_mul_transpose_add_orth :
    initialFeatureBasis hnp X W₀ * (initialFeatureBasis hnp X W₀)ᵀ +
      initialFeatureOrthBasis hnp X W₀ * (initialFeatureOrthBasis hnp X W₀)ᵀ = 1 :=
  (Classical.choose_spec (Matrix.exists_isOrthonormalCols_compl
    (initialFeatureBasis_isOrthonormalCols hnp X W₀))).2.2

theorem spectralNorm_initialFeatureOrthBasis_le_one :
    (initialFeatureOrthBasis hnp X W₀).spectralNorm ≤ 1 :=
  (initialFeatureOrthBasis_isOrthonormalCols hnp X W₀).spectralNorm_le_one

/-- `reluFeatureLayer X W₀ * initialFeatureOrthBasis hnp X W₀ = 0`. -/
theorem reluFeatureLayer_mul_initialFeatureOrthBasis :
    Matrix.reluFeatureLayer X W₀ * initialFeatureOrthBasis hnp X W₀ = 0 := by
  let F₀ := Matrix.reluFeatureLayer X W₀; let b := F₀.toEuclideanLin.rightSingularBasis
  have hr_le : F₀.rank ≤ n := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
  ext i j
  let w : Euc (dims (Fin.last L)) :=
    (initialFeatureOrthBasis hnp X W₀).toEuclideanLin (EuclideanSpace.single j 1)
  have hw : ∀ r, w.ofLp r = initialFeatureOrthBasis hnp X W₀ r j := fun r ↦ by
    simp [w, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hzero : F₀.toEuclideanLin w = 0 := by
    rw [← b.sum_repr' w, map_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [map_smul]
    by_cases hk : (k : ℕ) < n
    · have hk_eq : k = ⟨k.1, lt_of_lt_of_le hk
          ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := dims (Fin.last L))).symm ▸ hnp)⟩ :=
        Fin.ext rfl
      have hinner : ⟪b k, w⟫_ℝ =
          ((initialFeatureBasis hnp X W₀)ᵀ * initialFeatureOrthBasis hnp X W₀) ⟨k.1, hk⟩ j := by
        rw [PiLp.inner_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hb : (b k).ofLp r = initialFeatureBasis hnp X W₀ r ⟨k.1, hk⟩ := by
          rw [initialFeatureBasis_apply]
        rw [RCLike.inner_apply, conj_trivial, hw r, Matrix.transpose_apply, hb]; exact mul_comm _ _
      rw [hinner, initialFeatureBasis_transpose_mul_orth, Matrix.zero_apply, zero_smul]
    · have hsv : F₀.toEuclideanLin.singularValues k = 0 := by
        rw [← Matrix.singularValue_def]
        exact Matrix.singularValue_eq_zero_of_rank_le (hr_le.trans (not_lt.mp hk))
      rw [(LinearMap.apply_rightSingularBasis_eq_zero_iff F₀.toEuclideanLin).mpr hsv, smul_zero]
  have hcol : (F₀ * initialFeatureOrthBasis hnp X W₀) i j = (F₀.toEuclideanLin w).ofLp i := by
    simp [w, F₀, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hcol, hzero]; rfl
end OrthBasis

/-! ### 2. Orthogonal coordinate linear isometries -/

private lemma frobenius_inner_mul_right {n q k : ℕ} (R : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin q) ℝ) (D : Matrix (Fin q) (Fin k) ℝ) :
    ⟪R, A * D⟫_ℝ = ⟪Aᵀ * R, D⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; conv_lhs => enter [2, r]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma frobenius_norm_sq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  norm_num [Real.norm_eq_abs, sq_abs]

section CoordEquivs
variable {L n : ℕ} {dims : Fin (L + 1) → ℕ} (hnp : n ≤ dims (Fin.last L))
  (X : Matrix (Fin n) (Fin (dims 0)) ℝ)
  (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) (dOut : ℕ)

/-- Orthogonal rotation `≃ₗᵢ[ℝ]` splitting `ℝ^{D * dOut}` along `U₀` and `U_perp`. -/
@[expose] noncomputable def rotOutEquiv :
    WithLp 2 (Euc (n * dOut) × Euc ((dims (Fin.last L) - n) * dOut)) ≃ₗᵢ[ℝ]
      Euc (dims (Fin.last L) * dOut) where
  toFun p := vecMatrixEquiv (dims (Fin.last L)) dOut
    (initialFeatureBasis hnp X W₀ * (vecMatrixEquiv n dOut).symm p.fst +
      initialFeatureOrthBasis hnp X W₀ *
        (vecMatrixEquiv (dims (Fin.last L) - n) dOut).symm p.snd)
  invFun w := WithLp.toLp 2
    (vecMatrixEquiv n dOut
      ((initialFeatureBasis hnp X W₀)ᵀ * (vecMatrixEquiv (dims (Fin.last L)) dOut).symm w),
     vecMatrixEquiv (dims (Fin.last L) - n) dOut ((initialFeatureOrthBasis hnp X W₀)ᵀ *
       (vecMatrixEquiv (dims (Fin.last L)) dOut).symm w))
  left_inv p := by
    have hU₀ := Matrix.isOrthonormalCols_iff.mp (initialFeatureBasis_isOrthonormalCols hnp X W₀)
    have hUp := Matrix.isOrthonormalCols_iff.mp
      (initialFeatureOrthBasis_isOrthonormalCols hnp X W₀)
    apply WithLp.ofLp_injective 2; rw [WithLp.ofLp_toLp]; ext1 <;>
      dsimp only <;> rw [LinearIsometryEquiv.symm_apply_apply, Matrix.mul_add, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc]
    · rw [hU₀, initialFeatureBasis_transpose_mul_orth, Matrix.one_mul, Matrix.zero_mul, add_zero,
        LinearIsometryEquiv.apply_symm_apply]; rfl
    · rw [initialFeatureOrthBasis_transpose_mul_basis, hUp, Matrix.zero_mul, Matrix.one_mul,
        zero_add, LinearIsometryEquiv.apply_symm_apply]; rfl
  right_inv w := by
    change vecMatrixEquiv (dims (Fin.last L)) dOut
      (initialFeatureBasis hnp X W₀ * (vecMatrixEquiv n dOut).symm (vecMatrixEquiv n dOut
        ((initialFeatureBasis hnp X W₀)ᵀ * (vecMatrixEquiv (dims (Fin.last L)) dOut).symm w)) +
       initialFeatureOrthBasis hnp X W₀ * (vecMatrixEquiv (dims (Fin.last L) - n) dOut).symm
         (vecMatrixEquiv (dims (Fin.last L) - n) dOut ((initialFeatureOrthBasis hnp X W₀)ᵀ *
           (vecMatrixEquiv (dims (Fin.last L)) dOut).symm w))) = w
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul,
      initialFeatureBasis_mul_transpose_add_orth, Matrix.one_mul,
      LinearIsometryEquiv.apply_symm_apply]
  map_add' p q := by
    change vecMatrixEquiv _ dOut (initialFeatureBasis hnp X W₀ * (vecMatrixEquiv n dOut).symm
      (p.fst + q.fst) + initialFeatureOrthBasis hnp X W₀ *
        (vecMatrixEquiv (dims (Fin.last L) - n) dOut).symm (p.snd + q.snd)) = _
    simp only [map_add, Matrix.mul_add]; abel
  map_smul' c p := by
    change vecMatrixEquiv _ dOut (initialFeatureBasis hnp X W₀ * (vecMatrixEquiv n dOut).symm
      (c • p.fst) + initialFeatureOrthBasis hnp X W₀ *
        (vecMatrixEquiv (dims (Fin.last L) - n) dOut).symm (c • p.snd)) =
      c • vecMatrixEquiv _ dOut _
    simp only [map_smul, Matrix.mul_smul, ← smul_add]
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    let M₁ := (vecMatrixEquiv n dOut).symm p.fst
    let M₂ := (vecMatrixEquiv (dims (Fin.last L) - n) dOut).symm p.snd
    change ‖vecMatrixEquiv (dims (Fin.last L)) dOut
      (initialFeatureBasis hnp X W₀ * M₁ + initialFeatureOrthBasis hnp X W₀ * M₂)‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_vecMatrixEquiv, norm_add_sq_real, WithLp.prod_norm_sq_eq_of_L2]
    have h1 : ‖initialFeatureBasis hnp X W₀ * M₁‖ = ‖p.fst‖ :=
      ((initialFeatureBasis_isOrthonormalCols hnp X W₀).frobenius_norm_mul_left_eq M₁).trans
        ((vecMatrixEquiv n dOut).symm.norm_map p.fst)
    have h2 : ‖initialFeatureOrthBasis hnp X W₀ * M₂‖ = ‖p.snd‖ :=
      ((initialFeatureOrthBasis_isOrthonormalCols hnp X W₀).frobenius_norm_mul_left_eq M₂).trans
        ((vecMatrixEquiv (dims (Fin.last L) - n) dOut).symm.norm_map p.snd)
    have hin : ⟪initialFeatureBasis hnp X W₀ * M₁, initialFeatureOrthBasis hnp X W₀ * M₂⟫_ℝ = 0 :=
      by rw [real_inner_comm, frobenius_inner_mul_right, ← Matrix.mul_assoc,
        initialFeatureBasis_transpose_mul_orth, Matrix.zero_mul, inner_zero_left]
    rw [h1, h2, hin]; ring

theorem rotOutEquiv_apply (p : WithLp 2 (Euc (n * dOut) × Euc ((dims (Fin.last L) - n) * dOut))) :
    rotOutEquiv hnp X W₀ dOut p = vecMatrixEquiv (dims (Fin.last L)) dOut
      (initialFeatureBasis hnp X W₀ * (vecMatrixEquiv n dOut).symm p.fst +
        initialFeatureOrthBasis hnp X W₀ *
          (vecMatrixEquiv (dims (Fin.last L) - n) dOut).symm p.snd) := rfl

@[simp, grind =] theorem rotOutEquiv_symm_apply (w : Euc (dims (Fin.last L) * dOut)) :
    (rotOutEquiv hnp X W₀ dOut).symm w = WithLp.toLp 2
      (vecMatrixEquiv n dOut
        ((initialFeatureBasis hnp X W₀)ᵀ * (vecMatrixEquiv (dims (Fin.last L)) dOut).symm w),
       vecMatrixEquiv (dims (Fin.last L) - n) dOut ((initialFeatureOrthBasis hnp X W₀)ᵀ *
         (vecMatrixEquiv (dims (Fin.last L)) dOut).symm w)) := rfl

/-- Linear isometry equivalence combining hidden weights and the orthogonal output component. -/
@[expose] noncomputable def hiddenPerpEquiv {L : ℕ} (dims : Fin (L + 1) → ℕ) (n dOut : ℕ) :
    WithLp 2 (Euc (hiddenWeightsDim dims) × Euc ((dims (Fin.last L) - n) * dOut)) ≃ₗᵢ[ℝ]
      Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut) :=
  ((PiLp.sumPiLpEquivProdLpPiLp 2 fun _ ↦ ℝ).symm).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).symm

theorem hiddenPerpEquiv_symm_eq_concatPermEquiv {L : ℕ} (dims : Fin (L + 1) → ℕ) (n dOut : ℕ) :
    (hiddenPerpEquiv dims n dOut).symm =
      concatPermEquiv (d₁ := hiddenWeightsDim dims) (d₂ := (dims (Fin.last L) - n) * dOut)
        rfl (Equiv.refl _) := rfl

@[simp, grind =] theorem hiddenPerpEquiv_apply_castAdd {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (n dOut : ℕ) (uH : Euc (hiddenWeightsDim dims))
    (xPerp : Euc ((dims (Fin.last L) - n) * dOut)) (i : Fin (hiddenWeightsDim dims)) :
    (hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (uH, xPerp))) (Fin.castAdd _ i) = uH i := by
  have h := congrArg (fun p : WithLp 2 (Euc _ × Euc _) ↦ p.fst i)
    ((hiddenPerpEquiv dims n dOut).symm_apply_apply (WithLp.toLp 2 (uH, xPerp)))
  rwa [hiddenPerpEquiv_symm_eq_concatPermEquiv, concatPermEquiv_fst_apply] at h

@[simp, grind =] theorem hiddenPerpEquiv_apply_natAdd {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (n dOut : ℕ) (uH : Euc (hiddenWeightsDim dims))
    (xPerp : Euc ((dims (Fin.last L) - n) * dOut))
    (j : Fin ((dims (Fin.last L) - n) * dOut)) :
    (hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (uH, xPerp))) (Fin.natAdd _ j) = xPerp j := by
  have h := congrArg (fun p : WithLp 2 (Euc _ × Euc _) ↦ p.snd j)
    ((hiddenPerpEquiv dims n dOut).symm_apply_apply (WithLp.toLp 2 (uH, xPerp)))
  rwa [hiddenPerpEquiv_symm_eq_concatPermEquiv, concatPermEquiv_snd_apply] at h

@[simp, grind =] theorem hiddenPerpEquiv_symm_fst_apply {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (n dOut : ℕ) (u : Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut))
    (i : Fin (hiddenWeightsDim dims)) :
    ((hiddenPerpEquiv dims n dOut).symm u).fst i = u (Fin.castAdd _ i) := rfl

@[simp, grind =] theorem hiddenPerpEquiv_symm_snd_apply {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (n dOut : ℕ) (u : Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut))
    (j : Fin ((dims (Fin.last L) - n) * dOut)) :
    ((hiddenPerpEquiv dims n dOut).symm u).snd j = u (Fin.natAdd _ j) := rfl

private lemma norm_hiddenPerp_sub {L : ℕ} (dims : Fin (L + 1) → ℕ) (n dOut : ℕ)
    (u v : Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut)) :
    ‖((hiddenPerpEquiv dims n dOut).symm u).fst - ((hiddenPerpEquiv dims n dOut).symm v).fst‖ ≤
        ‖u - v‖ ∧
      ‖((hiddenPerpEquiv dims n dOut).symm u).snd - ((hiddenPerpEquiv dims n dOut).symm v).snd‖ ≤
        ‖u - v‖ := by
  have hsq : ‖((hiddenPerpEquiv dims n dOut).symm u).fst -
        ((hiddenPerpEquiv dims n dOut).symm v).fst‖ ^ 2 +
      ‖((hiddenPerpEquiv dims n dOut).symm u).snd -
        ((hiddenPerpEquiv dims n dOut).symm v).snd‖ ^ 2 = ‖u - v‖ ^ 2 := by
    rw [← (hiddenPerpEquiv dims n dOut).symm.norm_map (u - v), map_sub,
      WithLp.prod_norm_sq_eq_of_L2]; rfl
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_,
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩ <;> linarith [sq_nonneg
    ‖((hiddenPerpEquiv dims n dOut).symm u).fst - ((hiddenPerpEquiv dims n dOut).symm v).fst‖,
    sq_nonneg
      ‖((hiddenPerpEquiv dims n dOut).symm u).snd - ((hiddenPerpEquiv dims n dOut).symm v).snd‖]
end CoordEquivs

/-! ### 3. Rotated full-space network objective, gradient, and `dnnRotG2` -/

section RotatedObjective
variable {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ} (hnp : n ≤ dims (Fin.last L))
  (X : Matrix (Fin n) (Fin (dims 0)) ℝ) (Y : Matrix (Fin n) (Fin dOut) ℝ)
  (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)

/-- Rotated full-space network output map `h_rot(x, u) = dnnMap X (rotOutEquiv (x, xPerp), uH)`. -/
@[expose] noncomputable def dnnRotMap
    (p : Euc (n * dOut) × Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut)) :
    Euc (n * dOut) :=
  dnnMap X (rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2
    (p.1, ((hiddenPerpEquiv dims n dOut).symm p.2).snd)),
    ((hiddenPerpEquiv dims n dOut).symm p.2).fst)

theorem dnnRotMap_def
    (p : Euc (n * dOut) × Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut)) :
    dnnRotMap hnp X W₀ p = dnnMap X (rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2
      (p.1, ((hiddenPerpEquiv dims n dOut).symm p.2).snd)),
      ((hiddenPerpEquiv dims n dOut).symm p.2).fst) := rfl

/-- Rotated full-space MSE objective `f_rot(x, u) = dnnMseLoss Y (dnnRotMap hnp X W₀ (x, u))`. -/
@[expose] noncomputable def dnnRotObj
    (p : Euc (n * dOut) × Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut)) : ℝ :=
  dnnMseLoss Y (dnnRotMap hnp X W₀ p)

theorem dnnRotObj_def
    (p : Euc (n * dOut) × Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut)) :
    dnnRotObj hnp X Y W₀ p = dnnMseLoss Y (dnnRotMap hnp X W₀ p) := rfl

theorem dnnRotObj_eq_dnnObj (x : Euc (n * dOut))
    (u : Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut)) :
    dnnRotObj hnp X Y W₀ (x, u) = dnnObj X Y (rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2
      (x, ((hiddenPerpEquiv dims n dOut).symm u).snd)),
      ((hiddenPerpEquiv dims n dOut).symm u).fst) := rfl

theorem dnnRotObj_eq_dnnLoss (x : Euc (n * dOut))
    (u : Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut)) :
    let uH := ((hiddenPerpEquiv dims n dOut).symm u).fst
    let WOut := (vecMatrixEquiv (dims (Fin.last L)) dOut).symm
      (rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x, ((hiddenPerpEquiv dims n dOut).symm u).snd)))
    dnnRotObj hnp X Y W₀ (x, u) = dnnLoss X Y ((hiddenWeightsEquiv dims).symm uH) WOut := by
  rw [dnnRotObj_eq_dnnObj, dnnObj_eq_dnnLoss]

private lemma dnnRotObj_grad₁_and_taylor (x y : Euc (n * dOut))
    (u : Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut)) :
    let uH := ((hiddenPerpEquiv dims n dOut).symm u).fst
    let U₀ := initialFeatureBasis hnp X W₀
    let WOut := (vecMatrixEquiv (dims (Fin.last L)) dOut).symm
      (rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x, ((hiddenPerpEquiv dims n dOut).symm u).snd)))
    let Fu := Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm uH)
    grad₁ (dnnRotObj hnp X Y W₀) x u = vecMatrixEquiv n dOut (U₀ᵀ * (Fuᵀ * (Fu * WOut - Y))) ∧
      dnnRotObj hnp X Y W₀ (y, u) = dnnRotObj hnp X Y W₀ (x, u) +
        ⟪grad₁ (dnnRotObj hnp X Y W₀) x u, y - x⟫_ℝ +
        ‖(Fu * U₀) * (vecMatrixEquiv n dOut).symm (y - x)‖ ^ 2 / 2 := by
  let uH := ((hiddenPerpEquiv dims n dOut).symm u).fst
  let xPerp := ((hiddenPerpEquiv dims n dOut).symm u).snd; let U₀ := initialFeatureBasis hnp X W₀
  let B₀ := initialFeatureOrthBasis hnp X W₀ *
    (vecMatrixEquiv (dims (Fin.last L) - n) dOut).symm xPerp
  let Fu := Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm uH)
  let A := Fu * U₀; let B := Y - Fu * B₀; let M := (vecMatrixEquiv n dOut).symm
  have hval : ∀ z : Euc (n * dOut), dnnRotObj hnp X Y W₀ (z, u) = ‖A * M z - B‖ ^ 2 / 2 :=
    fun z ↦ by
      rw [dnnRotObj_eq_dnnLoss, dnnLoss_def, Matrix.reluNetOutput_def, rotOutEquiv_apply,
        LinearIsometryEquiv.symm_apply_apply]
      exact congrArg (fun K ↦ ‖K‖ ^ 2 / 2) (by
        change Fu * (U₀ * M z + B₀) - Y = (Fu * U₀) * M z - (Y - Fu * B₀)
        simp only [Matrix.mul_add, Matrix.mul_assoc]; abel)
  have hrew : ∀ z : Euc (n * dOut), Aᵀ * (A * M z - B) =
      U₀ᵀ * (Fuᵀ * (Fu * ((vecMatrixEquiv (dims (Fin.last L)) dOut).symm
        (rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (z, xPerp)))) - Y)) := fun z ↦ by
    rw [rotOutEquiv_apply, LinearIsometryEquiv.symm_apply_apply, Matrix.transpose_mul,
      Matrix.mul_assoc]
    congr 2; change (Fu * U₀) * M z - (Y - Fu * B₀) = Fu * (U₀ * M z + B₀) - Y
    simp only [Matrix.mul_add, Matrix.mul_assoc]; abel
  let Tlin : Euc (n * dOut) →ₗ[ℝ] Euc (n * dOut) :=
    { toFun := fun z ↦ vecMatrixEquiv n dOut (A * M z)
      map_add' := fun _ _ ↦ by rw [map_add, Matrix.mul_add, map_add]
      map_smul' := fun _ _ ↦ by rw [map_smul, Matrix.mul_smul, map_smul]; rfl }
  let T := Tlin.toContinuousLinearMap; let b := vecMatrixEquiv n dOut B
  have hsub : ∀ z, T z - b = vecMatrixEquiv n dOut (A * M z - B) :=
    fun z ↦ (map_sub (vecMatrixEquiv n dOut) _ B).symm
  have hfd : HasFDerivAt (fun z ↦ ‖A * M z - B‖ ^ 2 / 2)
      (innerSL ℝ (vecMatrixEquiv n dOut (Aᵀ * (A * M x - B)))) x := by
    rw [show (fun z ↦ ‖A * M z - B‖ ^ 2 / 2) = fun z ↦ ‖T z - b‖ ^ 2 / 2 from
      funext fun z ↦ by rw [hsub, norm_vecMatrixEquiv]]
    refine ((TauCeti.hasLipschitzGrad_half_norm_sq (E := Euc (n * dOut))).hasFDerivAt
      (T x - b)).comp x (T.hasFDerivAt.sub_const b) |>.congr_fderiv ?_
    ext v; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, id_eq]
    rw [hsub x, show T v = vecMatrixEquiv n dOut (A * M v) from rfl, inner_vecMatrixEquiv,
      frobenius_inner_mul_right, ← inner_vecMatrixEquiv n dOut,
      LinearIsometryEquiv.apply_symm_apply]
  have hg₁ : grad₁ (dnnRotObj hnp X Y W₀) x u = vecMatrixEquiv n dOut (U₀ᵀ * (Fuᵀ * (Fu *
      ((vecMatrixEquiv (dims (Fin.last L)) dOut).symm
        (rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x, xPerp)))) - Y))) := by
    refine grad₁_eq_of_hasFDerivAt ?_; rw [funext hval]; rwa [hrew x] at hfd
  refine ⟨hg₁, ?_⟩
  rw [hval y, hval x, hg₁, ← hrew x,
    show A * M y - B = (A * M x - B) + A * M (y - x) by rw [map_sub, Matrix.mul_sub]; abel,
    norm_add_sq_real, frobenius_inner_mul_right, ← inner_vecMatrixEquiv n dOut,
    LinearIsometryEquiv.apply_symm_apply]; ring

/-- Exact first-block gradient `grad₁ (dnnRotObj hnp X Y W₀) x u` on the full parameter space. -/
theorem grad₁_dnnRotObj (x : Euc (n * dOut))
    (u : Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut)) :
    let uH := ((hiddenPerpEquiv dims n dOut).symm u).fst
    let WOut := (vecMatrixEquiv (dims (Fin.last L)) dOut).symm
      (rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x, ((hiddenPerpEquiv dims n dOut).symm u).snd)))
    let Fu := Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm uH)
    grad₁ (dnnRotObj hnp X Y W₀) x u =
      vecMatrixEquiv n dOut ((initialFeatureBasis hnp X W₀)ᵀ * (Fuᵀ * (Fu * WOut - Y))) :=
  (dnnRotObj_grad₁_and_taylor hnp X Y W₀ x 0 u).1

/-- Correspondence between `grad₁ (dnnRotObj ...)` and `U₀ᵀ`-projected `grad₁ (dnnObj ...)`. -/
theorem grad₁_dnnRotObj_eq_grad₁_dnnObj (x : Euc (n * dOut))
    (u : Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut)) :
    let uH := ((hiddenPerpEquiv dims n dOut).symm u).fst
    let w := rotOutEquiv hnp X W₀ dOut
      (WithLp.toLp 2 (x, ((hiddenPerpEquiv dims n dOut).symm u).snd))
    grad₁ (dnnRotObj hnp X Y W₀) x u = vecMatrixEquiv n dOut
      ((initialFeatureBasis hnp X W₀)ᵀ *
        (vecMatrixEquiv (dims (Fin.last L)) dOut).symm (grad₁ (dnnObj X Y) w uH)) := by
  dsimp only; rw [grad₁_dnnRotObj, grad₁_dnnObj, LinearIsometryEquiv.symm_apply_apply]

/-- Second-block gradient-like map `dnnRotG2` encoding
`(grad₂ (dnnObj X Y) w uH, vec(U_perpᵀ Fuᵀ (Fu WOut - Y)))`. -/
@[expose] noncomputable def dnnRotG2 (x : Euc (n * dOut))
    (u : Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut)) :
    Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut) :=
  let uH := ((hiddenPerpEquiv dims n dOut).symm u).fst
  let w := rotOutEquiv hnp X W₀ dOut
    (WithLp.toLp 2 (x, ((hiddenPerpEquiv dims n dOut).symm u).snd))
  let WOut := (vecMatrixEquiv (dims (Fin.last L)) dOut).symm w
  let Fu := Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm uH)
  hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (grad₂ (dnnObj X Y) w uH,
    vecMatrixEquiv (dims (Fin.last L) - n) dOut
      ((initialFeatureOrthBasis hnp X W₀)ᵀ * (Fuᵀ * (Fu * WOut - Y)))))

theorem dnnRotG2_def (x : Euc (n * dOut))
    (u : Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut)) :
    dnnRotG2 hnp X Y W₀ x u =
      let uH := ((hiddenPerpEquiv dims n dOut).symm u).fst
      let w := rotOutEquiv hnp X W₀ dOut
        (WithLp.toLp 2 (x, ((hiddenPerpEquiv dims n dOut).symm u).snd))
      let WOut := (vecMatrixEquiv (dims (Fin.last L)) dOut).symm w
      let Fu := Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm uH)
      hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (grad₂ (dnnObj X Y) w uH,
        vecMatrixEquiv (dims (Fin.last L) - n) dOut
          ((initialFeatureOrthBasis hnp X W₀)ᵀ * (Fuᵀ * (Fu * WOut - Y))))) := rfl
end RotatedObjective

/-! ### 4. Full-space bounds and verification of all six standing assumptions -/

section FullSpaceBounds
private lemma rot_ball_unpack {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ}
    (hnp : n ≤ dims (Fin.last L)) (X : Matrix (Fin n) (Fin (dims 0)) ℝ)
    (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ)
    {lam : Fin L → ℝ} {lamMin lamOut : ℝ} {Rx Ru : ℝ≥0∞}
    (hlamMin : 0 < lamMin) (hlamOut : 0 < lamOut) (hlam : ∀ l, lamMin ≤ lam l)
    (hW₀ : ∀ l, (W₀ l).spectralNorm ≤ lam l / 2)
    (hα₀ : 0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1))
    (hRx : Rx ≤ ENNReal.ofReal (lamOut / 2))
    (hRu : Ru ≤ ENNReal.ofReal (min (lamOut / 2) (lamMin / 2 * min 1
      ((Matrix.reluFeatureLayer X W₀).singularValue (n - 1) /
        (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l)))))
    {x : Euc (n * dOut)} {u : Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut)}
    (hx : x ∈ paramBall (vecMatrixEquiv n dOut ((initialFeatureBasis hnp X W₀)ᵀ * WOut₀)) Rx)
    (hu : u ∈ paramBall (hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (hiddenWeightsEquiv dims W₀,
      vecMatrixEquiv (dims (Fin.last L) - n) dOut
        ((initialFeatureOrthBasis hnp X W₀)ᵀ * WOut₀)))) Ru) :
    let uH := ((hiddenPerpEquiv dims n dOut).symm u).fst
    let xPerp := ((hiddenPerpEquiv dims n dOut).symm u).snd
    let RuH := ENNReal.ofReal (lamMin / 2 * min 1
      ((Matrix.reluFeatureLayer X W₀).singularValue (n - 1) /
        (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l)))
    uH ∈ paramBall (hiddenWeightsEquiv dims W₀) RuH ∧
      ‖uH - hiddenWeightsEquiv dims W₀‖ ≤
        lamMin / 2 * ((Matrix.reluFeatureLayer X W₀).singularValue (n - 1) /
          (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l)) ∧
      (∀ l, ((hiddenWeightsEquiv dims).symm uH l).spectralNorm ≤ lam l) ∧
      ((Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm uH) -
        Matrix.reluFeatureLayer X W₀) * initialFeatureOrthBasis hnp X W₀).spectralNorm ≤
        (Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin) * (lamOut / 2) ∧
      rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x, xPerp)) ∈
        paramBall (vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀) (ENNReal.ofReal lamOut) := by
  intro uH xPerp RuH
  have ⟨_, _, _⟩ := pos_and_le_width_of_singularValue_reluFeatureLayer_pos hα₀
  have hprod_pos : 0 < ∏ l, lam l := Finset.prod_pos fun l _ ↦ hlamMin.trans_le (hlam l)
  have hsqrt_pos : 0 < Real.sqrt (L + 1 : ℕ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos L))
  set x₀ := vecMatrixEquiv n dOut ((initialFeatureBasis hnp X W₀)ᵀ * WOut₀)
  set xPerp₀ := vecMatrixEquiv (dims (Fin.last L) - n) dOut
    ((initialFeatureOrthBasis hnp X W₀)ᵀ * WOut₀)
  set rH := lamMin / 2 * min 1 ((Matrix.reluFeatureLayer X W₀).singularValue (n - 1) /
    (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l))
  have hrH_nn : 0 ≤ rH :=
    mul_nonneg (by positivity) (le_min zero_le_one (div_pos hα₀ (by positivity)).le)
  have hu_norm : ‖u - hiddenPerpEquiv dims n dOut
      (WithLp.toLp 2 (hiddenWeightsEquiv dims W₀, xPerp₀))‖ ≤ min (lamOut / 2) rH :=
    (mem_paramBall_ofReal_iff (le_min (by positivity) hrH_nn)).mp (paramBall_mono hRu hu)
  have huH_le : ‖uH - hiddenWeightsEquiv dims W₀‖ ≤ min (lamOut / 2) rH := by
    simpa [uH, LinearIsometryEquiv.symm_apply_apply] using (norm_hiddenPerp_sub dims n dOut u
      (hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (hiddenWeightsEquiv dims W₀, xPerp₀)))).1.trans
      hu_norm
  have hxP_le : ‖xPerp - xPerp₀‖ ≤ lamOut / 2 := by
    simpa [xPerp, LinearIsometryEquiv.symm_apply_apply] using (norm_hiddenPerp_sub dims n dOut u
      (hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (hiddenWeightsEquiv dims W₀, xPerp₀)))).2.trans
      (hu_norm.trans (min_le_left _ _))
  have hx_le : ‖x - x₀‖ ≤ lamOut / 2 :=
    (mem_paramBall_ofReal_iff (by positivity)).mp (paramBall_mono hRx hx)
  have hspec : ∀ l, ((hiddenWeightsEquiv dims).symm uH l).spectralNorm ≤ lam l := fun l ↦ by
    have hu_l : ‖uH - hiddenWeightsEquiv dims W₀‖ ≤ lam l / 2 :=
      (huH_le.trans (min_le_right _ _)).trans <|
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans (by linarith [hlam l])
    rw [show (hiddenWeightsEquiv dims).symm uH l = W₀ l + ((hiddenWeightsEquiv dims).symm uH l -
        (hiddenWeightsEquiv dims).symm (hiddenWeightsEquiv dims W₀) l) by
      rw [LinearEquiv.symm_apply_apply]; abel]
    exact (Matrix.spectralNorm_add_le _ _).trans <|
      (add_le_add (hW₀ l) (spectralNorm_symm_hiddenWeightsEquiv_sub_le dims uH _ l)).trans
        (by linarith)
  have horth_spec : ((Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm uH) -
      Matrix.reluFeatureLayer X W₀) * initialFeatureOrthBasis hnp X W₀).spectralNorm ≤
      (Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin) * (lamOut / 2) := by
    have hlam_pos : ∀ l, 0 < lam l := fun l ↦ hlamMin.trans_le (hlam l)
    have hpert := Matrix.frobenius_norm_reluFeatureLayer_sub_le X hlam_pos hspec
      fun l ↦ (hW₀ l).trans (by linarith [hlam_pos l])
    have hsum_raw := sum_spectralNorm_symm_hiddenWeightsEquiv_sub_le_sqrt_succ
      dims uH (hiddenWeightsEquiv dims W₀)
    rw [LinearEquiv.symm_apply_apply] at hsum_raw
    have hsum : ∑ l : Fin L, (lam l)⁻¹ *
          ((hiddenWeightsEquiv dims).symm uH l - W₀ l).spectralNorm ≤
        lamMin⁻¹ * (Real.sqrt (L + 1 : ℕ) * (lamOut / 2)) :=
      (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (inv_anti₀ hlamMin (hlam l))
        (Matrix.spectralNorm_nonneg _)).trans <| (Finset.mul_sum _ _ _).symm.le.trans <|
          mul_le_mul_of_nonneg_left
            (hsum_raw.trans
              (mul_le_mul_of_nonneg_left (huH_le.trans (min_le_left _ _)) hsqrt_pos.le))
            (inv_nonneg.mpr hlamMin.le)
    refine (Matrix.spectralNorm_mul_le _ _).trans <|
      ((mul_le_mul (Matrix.spectralNorm_le_frobenius_norm _)
        (spectralNorm_initialFeatureOrthBasis_le_one hnp X W₀) (Matrix.spectralNorm_nonneg _)
        (norm_nonneg _)).trans_eq (mul_one _)).trans <|
      (hpert.trans (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq (by ring)
  have hw₀_eq : vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀ =
      rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x₀, xPerp₀)) := by
    conv_lhs => rw [← (rotOutEquiv hnp X W₀ dOut).apply_symm_apply
      (vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀), rotOutEquiv_symm_apply]
    simp only [x₀, xPerp₀, LinearIsometryEquiv.symm_apply_apply]
  have hw_norm : ‖rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x, xPerp)) -
      vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀‖ ≤ lamOut :=
    (sq_le_sq₀ (norm_nonneg _) hlamOut.le).mp <| by
      rw [hw₀_eq, ← map_sub, (rotOutEquiv hnp X W₀ dOut).norm_map,
        show WithLp.toLp 2 (x, xPerp) - WithLp.toLp 2 (x₀, xPerp₀) =
          WithLp.toLp 2 (x - x₀, xPerp - xPerp₀) from rfl, WithLp.prod_norm_sq_eq_of_L2]
      have h1 := sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ lamOut / 2) |>.mpr hx_le
      have h2 := sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ lamOut / 2) |>.mpr hxP_le
      change ‖x - x₀‖ ^ 2 + ‖xPerp - xPerp₀‖ ^ 2 ≤ lamOut ^ 2; nlinarith [sq_nonneg lamOut]
  refine ⟨(mem_paramBall_ofReal_iff hrH_nn).mpr (huH_le.trans (min_le_right _ _)),
    (huH_le.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (by positivity)), hspec, horth_spec, (mem_paramBall_ofReal_iff hlamOut.le).mpr hw_norm⟩

/-- Unconditional second-block gradient bound
`‖dnnRotG2 x u‖ ^ 2 ≤
  2 * G₁ ^ 2 * 1 * (dnnRotObj (x, u) - 0)` on `paramBall x₀ Rx × paramBall u₀ Ru`. -/
theorem dnnRotG2_norm_sq_le {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ}
    (hnp : n ≤ dims (Fin.last L))
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ) (Y : Matrix (Fin n) (Fin dOut) ℝ)
    (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ)
    {lam : Fin L → ℝ} {lamMin lamOut : ℝ} {Rx Ru : ℝ≥0∞}
    (hlamMin : 0 < lamMin) (hlamOut : 0 < lamOut) (hlam : ∀ l, lamMin ≤ lam l)
    (hW₀ : ∀ l, (W₀ l).spectralNorm ≤ lam l / 2) (hWOut₀ : WOut₀.spectralNorm ≤ lamOut / 2)
    (hα₀ : 0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1))
    (hRx : Rx ≤ ENNReal.ofReal (lamOut / 2))
    (hRu : Ru ≤ ENNReal.ofReal (min (lamOut / 2) (lamMin / 2 * min 1
      ((Matrix.reluFeatureLayer X W₀).singularValue (n - 1) /
        (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l))))) :
    let x₀ := vecMatrixEquiv n dOut ((initialFeatureBasis hnp X W₀)ᵀ * WOut₀)
    let u₀ := hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (hiddenWeightsEquiv dims W₀,
      vecMatrixEquiv (dims (Fin.last L) - n) dOut
        ((initialFeatureOrthBasis hnp X W₀)ᵀ * WOut₀)))
    let G₁ := 3 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ((∏ l, lam l) * lamOut) / lamMin
    ∀ {x : Euc (n * dOut)} {u : Euc (hiddenWeightsDim dims + (dims (Fin.last L) - n) * dOut)},
      x ∈ paramBall x₀ Rx → u ∈ paramBall u₀ Ru →
      ‖dnnRotG2 hnp X Y W₀ x u‖ ^ 2 ≤ 2 * G₁ ^ 2 * 1 * (dnnRotObj hnp X Y W₀ (x, u) - 0) := by
  intro x₀ u₀ G₁ x u hx hu
  set α₀ := (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)
  have ⟨_, _, _⟩ := pos_and_le_width_of_singularValue_reluFeatureLayer_pos hα₀
  have hprod_pos : 0 < ∏ l, lam l := Finset.prod_pos fun l _ ↦ hlamMin.trans_le (hlam l)
  have hsqrt_pos : 0 < Real.sqrt (L + 1 : ℕ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos L))
  set uH := ((hiddenPerpEquiv dims n dOut).symm u).fst
  set w := rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x, ((hiddenPerpEquiv dims n dOut).symm u).snd))
  obtain ⟨huH_mem, _, _, horth_spec, hw_mem⟩ :=
    rot_ball_unpack hnp X W₀ WOut₀ hlamMin hlamOut hlam hW₀ hα₀ hRx hRu hx hu
  have hRuH_pos : 0 < ENNReal.ofReal (lamMin / 2 * min 1
      (α₀ / (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l))) := ENNReal.ofReal_pos.mpr <|
    mul_pos (by positivity) (lt_min zero_lt_one (div_pos hα₀ (by positivity)))
  obtain ⟨_, hLoss, hLip, _, _, _⟩ := dnn_satisfies_smooth_lipschitz_universal X Y W₀ WOut₀
    hlamMin (mul_pos two_pos hlamOut) hlam hW₀ (hWOut₀.trans (by linarith only [hlamOut])) hα₀
    (show ENNReal.ofReal lamOut ≤ ENNReal.ofReal (2 * lamOut / 2) by
      rw [mul_div_cancel_left₀ _ two_ne_zero]) le_rfl
  have hg2_sub := norm_grad₂_sq_le hLoss hLip (Or.inl hRuH_pos) hw_mem huH_mem
  set B_F := Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin
  have hg2_bound : ‖grad₂ (dnnObj X Y) w uH‖ ^ 2 ≤
      2 * (2 * B_F * lamOut) ^ 2 * (dnnRotObj hnp X Y W₀ (x, u) - 0) := by
    rw [show dnnObj X Y (w, uH) = dnnRotObj hnp X Y W₀ (x, u) from rfl,
      show Real.sqrt (L + 1 : ℕ) * ‖X‖ * ((∏ l, lam l) * (2 * lamOut)) / lamMin = 2 * B_F * lamOut
        by dsimp only [B_F]; ring, mul_one] at hg2_sub
    exact hg2_sub
  set U_perp := initialFeatureOrthBasis hnp X W₀
  set Fu := Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm uH)
  set F₀ := Matrix.reluFeatureLayer X W₀
  set R := Fu * (vecMatrixEquiv (dims (Fin.last L)) dOut).symm w - Y
  have hUperp_F₀ : U_perpᵀ * F₀ᵀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_zero] using
      congrArg Matrix.transpose (reluFeatureLayer_mul_initialFeatureOrthBasis hnp X W₀)
  have hperp_sq : ‖vecMatrixEquiv (dims (Fin.last L) - n) dOut (U_perpᵀ * (Fuᵀ * R))‖ ^ 2 ≤
      2 * (B_F * (lamOut / 2)) ^ 2 * (dnnRotObj hnp X Y W₀ (x, u) - 0) := by
    have hnorm : ‖U_perpᵀ * (Fuᵀ * R)‖ ≤ (B_F * (lamOut / 2)) * ‖R‖ := by
      rw [show U_perpᵀ * (Fuᵀ * R) = ((Fu - F₀) * U_perp)ᵀ * R by
        rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.mul_sub U_perpᵀ Fuᵀ F₀ᵀ,
          hUperp_F₀, sub_zero, Matrix.mul_assoc]]
      refine (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans ?_
      rw [Matrix.spectralNorm_transpose]
      exact mul_le_mul_of_nonneg_right horth_spec (norm_nonneg _)
    rw [norm_vecMatrixEquiv]; have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow, show ‖R‖ ^ 2 = 2 * (dnnRotObj hnp X Y W₀ (x, u) - 0) by
      rw [sub_zero, dnnRotObj_eq_dnnLoss, dnnLoss_def, Matrix.reluNetOutput_def]; ring] at h1
    linarith only [h1]
  have hG2_sq : ‖dnnRotG2 hnp X Y W₀ x u‖ ^ 2 = ‖grad₂ (dnnObj X Y) w uH‖ ^ 2 +
      ‖vecMatrixEquiv (dims (Fin.last L) - n) dOut (U_perpᵀ * (Fuᵀ * R))‖ ^ 2 := by
    rw [dnnRotG2_def, (hiddenPerpEquiv dims n dOut).norm_map, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hloss_nn : 0 ≤ dnnRotObj hnp X Y W₀ (x, u) - 0 := by
    rw [sub_zero, dnnRotObj_eq_dnnLoss, dnnLoss_def]; positivity
  have hcoef : (2 * B_F * lamOut) ^ 2 + (B_F * (lamOut / 2)) ^ 2 ≤ (3 * B_F * lamOut) ^ 2 := by
    nlinarith [sq_nonneg (B_F * lamOut)]
  rw [hG2_sq, mul_one, show G₁ = 3 * B_F * lamOut by dsimp only [G₁, B_F]; ring]
  linarith [hg2_bound, hperp_sq, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcoef zero_le_two) hloss_nn]

/-- On the full parameter space `Euc (n * dOut) × Euc (hiddenWeightsDim dims + (D - n) * dOut)`,
`dnnRotObj hnp X Y W₀` satisfies **all six** standing partitioned optimization assumptions around
`(x₀, u₀)` whenever `n ≤ dims (Fin.last L)` and `0 < α₀`. -/
theorem dnnRot_satisfies_assumptions {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ}
    (hnp : n ≤ dims (Fin.last L))
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ) (Y : Matrix (Fin n) (Fin dOut) ℝ)
    (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ)
    {lam : Fin L → ℝ} {lamMin lamOut : ℝ} {Rx Ru : ℝ≥0∞}
    (hlamMin : 0 < lamMin) (hlamOut : 0 < lamOut) (hlam : ∀ l, lamMin ≤ lam l)
    (hW₀ : ∀ l, (W₀ l).spectralNorm ≤ lam l / 2) (hWOut₀ : WOut₀.spectralNorm ≤ lamOut / 2)
    (hα₀ : 0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1))
    (hRx : Rx ≤ ENNReal.ofReal (lamOut / 2))
    (hRu : Ru ≤ ENNReal.ofReal (min (lamOut / 2) (lamMin / 2 * min 1
      ((Matrix.reluFeatureLayer X W₀).singularValue (n - 1) /
        (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l))))) :
    let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)
    let x₀ := vecMatrixEquiv n dOut ((initialFeatureBasis hnp X W₀)ᵀ * WOut₀)
    let u₀ := hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (hiddenWeightsEquiv dims W₀,
      vecMatrixEquiv (dims (Fin.last L) - n) dOut
        ((initialFeatureOrthBasis hnp X W₀)ᵀ * WOut₀)))
    let B_F := Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin
    IsPartialStronglyConvex (dnnRotObj hnp X Y W₀) u₀ Ru (α₀ ^ 2 / 2) ∧
      IsPartialSmooth (dnnRotObj hnp X Y W₀) u₀ Ru (‖X‖ ^ 2 * (∏ l, lam l) ^ 2) ∧
      IsLossSmoothMatch (dnnRotObj hnp X Y W₀) (dnnMseLoss Y) (dnnRotMap hnp X W₀) 1 0 ∧
      IsSecondLipschitz (dnnRotMap hnp X W₀) x₀ Rx u₀ Ru (3 * B_F * lamOut) ∧
      IsFirstGradSecondLipschitz (dnnRotObj hnp X Y W₀) x₀ Rx u₀ Ru
        (2 * (4 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖) * B_F) ∧
      HasUniversalPartialMin (dnnRotObj hnp X Y W₀) u₀ Ru 0 := by
  intro α₀ x₀ u₀ B_F
  obtain ⟨hn1, _, hX_pos⟩ := pos_and_le_width_of_singularValue_reluFeatureLayer_pos hα₀
  have hprod_pos : 0 < ∏ l, lam l := Finset.prod_pos fun l _ ↦ hlamMin.trans_le (hlam l)
  have hsqrt_pos : 0 < Real.sqrt (L + 1 : ℕ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos L))
  set U₀ := initialFeatureBasis hnp X W₀; set U_perp := initialFeatureOrthBasis hnp X W₀
  have hlam_pos : ∀ l, 0 < lam l := fun l ↦ hlamMin.trans_le (hlam l)
  have hunp : ∀ {u}, u ∈ paramBall u₀ Ru →
      let uH := ((hiddenPerpEquiv dims n dOut).symm u).fst
      ‖uH - hiddenWeightsEquiv dims W₀‖ ≤ lamMin / 2 *
          (α₀ / (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l)) ∧
        (∀ l, ((hiddenWeightsEquiv dims).symm uH l).spectralNorm ≤ lam l) ∧
        ((Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm uH) -
          Matrix.reluFeatureLayer X W₀) * U_perp).spectralNorm ≤ B_F * (lamOut / 2) :=
    fun hu ↦ by
      let h := rot_ball_unpack hnp X W₀ WOut₀ hlamMin hlamOut hlam hW₀ hα₀ hRx hRu
        (center_mem_paramBall x₀ Rx) hu
      exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hsv_sub : ∀ {u}, u ∈ paramBall u₀ Ru → 3 / 4 * α₀ ≤ (Matrix.reluFeatureLayer X
        ((hiddenWeightsEquiv dims).symm ((hiddenPerpEquiv dims n dOut).symm u).fst) *
        U₀).singularValue (n - 1) := fun {u} hu ↦ by
    set uH := ((hiddenPerpEquiv dims n dOut).symm u).fst
    set Fu := Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm uH)
    have ⟨hu_rad, hspec, _⟩ := hunp hu
    have hpertF := Matrix.frobenius_norm_reluFeatureLayer_sub_le X hlam_pos hspec
      fun l ↦ (hW₀ l).trans (by linarith [hlam_pos l])
    have hsum_raw := sum_spectralNorm_symm_hiddenWeightsEquiv_sub_le_sqrt_succ
      dims uH (hiddenWeightsEquiv dims W₀)
    rw [LinearEquiv.symm_apply_apply] at hsum_raw
    have hsum : ∑ l : Fin L, (lam l)⁻¹ *
          ((hiddenWeightsEquiv dims).symm uH l - W₀ l).spectralNorm ≤
        lamMin⁻¹ * (Real.sqrt (L + 1 : ℕ) * ‖uH - hiddenWeightsEquiv dims W₀‖) :=
      (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (inv_anti₀ hlamMin (hlam l))
        (Matrix.spectralNorm_nonneg _)).trans <| (Finset.mul_sum _ _ _).symm.le.trans <|
          mul_le_mul_of_nonneg_left hsum_raw (inv_nonneg.mpr hlamMin.le)
    have hdiff : ‖Fu - Matrix.reluFeatureLayer X W₀‖ ≤ α₀ / 4 := by
      have h1 := hpertF.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      rw [← mul_assoc, ← mul_assoc] at h1
      refine h1.trans ((mul_le_mul_of_nonneg_left hu_rad (by positivity)).trans_eq ?_)
      have := hlamMin.ne'; have := hsqrt_pos.ne'; have := hX_pos.ne'; have := hprod_pos.ne'
      field_simp; ring
    have hpert : (Fu * U₀ - Matrix.reluFeatureLayer X W₀ * U₀).spectralNorm ≤ α₀ / 4 := by
      rw [← Matrix.sub_mul]; exact (Matrix.spectralNorm_mul_le _ _).trans <|
        ((mul_le_mul (Matrix.spectralNorm_le_frobenius_norm _)
          (spectralNorm_initialFeatureBasis_le_one hnp X W₀) (Matrix.spectralNorm_nonneg _)
          (norm_nonneg _)).trans_eq (mul_one _)).trans hdiff
    linarith [(abs_le.mp ((Matrix.abs_singularValue_sub_le
      (Fu * U₀) (Matrix.reluFeatureLayer X W₀ * U₀) (n - 1)).trans hpert)).1,
      le_singularValue_mul_initialFeatureBasis hnp X W₀]
  have hStrong : IsPartialStronglyConvex (dnnRotObj hnp X Y W₀) u₀ Ru (α₀ ^ 2 / 2) := by
    refine isPartialStronglyConvex_iff.mpr ⟨by dsimp [α₀]; positivity, fun u hu x y ↦ ?_⟩
    set Fu := Matrix.reluFeatureLayer X
      ((hiddenWeightsEquiv dims).symm ((hiddenPerpEquiv dims n dOut).symm u).fst)
    have hsv := hsv_sub hu; have hμ_le : α₀ ^ 2 / 2 ≤ (Fu * U₀).singularValue (n - 1) ^ 2 := by
      nlinarith [hα₀]
    let D := (vecMatrixEquiv n dOut).symm (y - x)
    have hlow : (Fu * U₀).singularValue (n - 1) ^ 2 * ‖D‖ ^ 2 ≤ ‖(Fu * U₀) * D‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq D, frobenius_norm_sq_eq_sum_sq ((Fu * U₀) * D)]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      let dCol : Euc n := WithLp.toLp 2 fun i ↦ D i j
      have hd : ∑ i : Fin n, (D i j) ^ 2 = ‖dCol‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [dCol, sq_abs]
      have hAd : ∑ i : Fin n, (((Fu * U₀) * D) i j) ^ 2 = ‖(Fu * U₀).toEuclideanLin dCol‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]; rfl
      rw [hd, hAd, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (Matrix.singularValue_nonneg _ _) (norm_nonneg _))
        (Matrix.singularValue_min_mul_norm_le_norm_apply hn1 (Fu * U₀) dCol) 2
    rw [(vecMatrixEquiv n dOut).symm.norm_map] at hlow
    have hq := (dnnRotObj_grad₁_and_taylor hnp X Y W₀ x y u).2; rw [hq]; nlinarith [sq_nonneg ‖y -
      x‖]
  have hSmooth : IsPartialSmooth (dnnRotObj hnp X Y W₀) u₀ Ru (‖X‖ ^ 2 * (∏ l, lam l) ^ 2) := by
    refine isPartialSmooth_iff.mpr ⟨by positivity, fun u hu x y ↦ ?_⟩
    set Fu := Matrix.reluFeatureLayer X
      ((hiddenWeightsEquiv dims).symm ((hiddenPerpEquiv dims n dOut).symm u).fst)
    have hFu := Matrix.frobenius_norm_reluFeatureLayer_le_of_spectralNorm_le X (hunp hu).2.1
    have hFUspec : (Fu * U₀).spectralNorm ≤ ‖X‖ * ∏ l, lam l :=
      (Matrix.spectralNorm_mul_le _ _).trans <|
        ((mul_le_mul (Matrix.spectralNorm_le_frobenius_norm Fu)
          (spectralNorm_initialFeatureBasis_le_one hnp X W₀)
          (Matrix.spectralNorm_nonneg _) (norm_nonneg Fu)).trans_eq (mul_one _)).trans hFu
    have hle : ‖(Fu * U₀) * (vecMatrixEquiv n dOut).symm (y - x)‖ ≤ (‖X‖ * ∏ l, lam l) * ‖y - x‖ :=
      (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans <| by
        rw [(vecMatrixEquiv n dOut).symm.norm_map]
        exact mul_le_mul_of_nonneg_right hFUspec (norm_nonneg _)
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (by ring :
      ((‖X‖ * ∏ l, lam l) * ‖y - x‖) ^ 2 = (‖X‖ ^ 2 * (∏ l, lam l) ^ 2) * ‖y - x‖ ^ 2)
    have hq := (dnnRotObj_grad₁_and_taylor hnp X Y W₀ x y u).2; rw [hq]; linarith
  have hUniv : HasUniversalPartialMin (dnnRotObj hnp X Y W₀) u₀ Ru 0 :=
    hasUniversalPartialMin_of_eq_fStar
      (fun x u ↦ by rw [dnnRotObj_eq_dnnLoss, dnnLoss_def]; positivity) fun u hu ↦ by
        set Fu := Matrix.reluFeatureLayer X
          ((hiddenWeightsEquiv dims).symm ((hiddenPerpEquiv dims n dOut).symm u).fst)
        set B₀ := U_perp * (vecMatrixEquiv (dims (Fin.last L) - n) dOut).symm
          ((hiddenPerpEquiv dims n dOut).symm u).snd
        have hlt : n - 1 < (Fu * U₀).rank :=
          (Matrix.singularValue_pos_iff (Fu * U₀) (n -
            1)).mp (lt_of_lt_of_le (by positivity) (hsv_sub hu))
        have hle : Module.finrank ℝ (LinearMap.range (Fu * U₀).toEuclideanLin) ≤
            Module.finrank ℝ (Euc n) := Submodule.finrank_le _
        have hfin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
        have htop : LinearMap.range (Fu * U₀).toEuclideanLin = ⊤ := Submodule.eq_top_of_finrank_eq
          (by rw [Matrix.rank_eq_finrank_range_toEuclideanLin] at hlt; omega)
        have hcol : ∀ j : Fin dOut, ∃ c : Euc n,
            (Fu * U₀).toEuclideanLin c = WithLp.toLp 2 fun i ↦ (Y - Fu * B₀) i j :=
          fun _ ↦ LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)
        let C : Matrix (Fin n) (Fin dOut) ℝ :=
          Matrix.of fun r j ↦ (Classical.choose (hcol j)).ofLp r
        have hC : (Fu * U₀) * C = Y - Fu * B₀ := by
          ext i j; exact congrArg (fun v : Euc n ↦ v.ofLp i) (Classical.choose_spec (hcol j))
        refine ⟨vecMatrixEquiv n dOut C, ?_⟩
        rw [dnnRotObj_eq_dnnLoss, dnnLoss_def, Matrix.reluNetOutput_def, rotOutEquiv_apply,
          LinearIsometryEquiv.symm_apply_apply]
        change ‖Fu * (U₀ * (vecMatrixEquiv n dOut).symm (vecMatrixEquiv n dOut C) +
          B₀) - Y‖ ^ 2 / 2 = 0
        rw [LinearIsometryEquiv.symm_apply_apply,
          show Fu * (U₀ * C + B₀) - Y = (Fu * U₀) * C - (Y - Fu * B₀) by
            simp only [Matrix.mul_add, Matrix.mul_assoc]; abel, hC, sub_self, norm_zero, sq,
          zero_mul, zero_div]
  obtain ⟨_, hLoss_sub, hLip1_sub, hLip2_sub, _, _⟩ :=
    dnn_satisfies_smooth_lipschitz_universal X Y W₀ WOut₀ hlamMin (mul_pos two_pos hlamOut) hlam
      hW₀ (hWOut₀.trans (by linarith only [hlamOut])) hα₀
      (show ENNReal.ofReal lamOut ≤ ENNReal.ofReal (2 * lamOut / 2) by
        rw [mul_div_cancel_left₀ _ two_ne_zero]) le_rfl
  have hLoss : IsLossSmoothMatch (dnnRotObj hnp X Y W₀) (dnnMseLoss Y) (dnnRotMap hnp X W₀) 1 0 :=
    isLossSmoothMatch_iff.mpr ⟨fun _ _ ↦ rfl, hLoss_sub.2.1, hLoss_sub.2.2.1, hUniv.1⟩
  have hW_diff : ∀ (x : Euc (n * dOut)) (xp yp : Euc ((dims (Fin.last L) - n) * dOut)),
      (vecMatrixEquiv (dims (Fin.last L)) dOut).symm
          (rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x, xp))) -
        (vecMatrixEquiv (dims (Fin.last L)) dOut).symm
          (rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x, yp))) =
        U_perp * (vecMatrixEquiv (dims (Fin.last L) - n) dOut).symm (xp - yp) := fun x xp yp ↦ by
    rw [rotOutEquiv_apply, rotOutEquiv_apply, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply, map_sub, Matrix.mul_sub]
    change U₀ * (vecMatrixEquiv n dOut).symm x + U_perp * _ -
      (U₀ * (vecMatrixEquiv n dOut).symm x + U_perp * _) = _; abel
  have hLip1 : IsSecondLipschitz (dnnRotMap hnp X W₀) x₀ Rx u₀ Ru (3 * B_F * lamOut) := by
    refine isSecondLipschitz_iff.mpr ⟨by positivity, fun x hx u hu v hv ↦ ?_⟩
    obtain ⟨huH_mem, _, _, _, hw_u⟩ :=
      rot_ball_unpack hnp X W₀ WOut₀ hlamMin hlamOut hlam hW₀ hα₀ hRx hRu hx hu
    obtain ⟨hvH_mem, _, _, horth_v, _⟩ :=
      rot_ball_unpack hnp X W₀ WOut₀ hlamMin hlamOut hlam hW₀ hα₀ hRx hRu hx hv
    set uH := ((hiddenPerpEquiv dims n dOut).symm u).fst
    set xPerp := ((hiddenPerpEquiv dims n dOut).symm u).snd
    set vH := ((hiddenPerpEquiv dims n dOut).symm v).fst
    set yPerp := ((hiddenPerpEquiv dims n dOut).symm v).snd
    set wu := rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x, xPerp))
    set wv := rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x, yPerp))
    set Fv := Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm vH)
    have h1 : ‖dnnMap X (wu, uH) - dnnMap X (wu, vH)‖ ≤ 2 * B_F * lamOut * ‖uH - vH‖ :=
      ((isSecondLipschitz_iff.mp hLip1_sub).2 wu hw_u uH huH_mem vH hvH_mem).trans_eq
        (by dsimp only [B_F]; ring)
    have h2 : ‖dnnMap X (wu, vH) - dnnMap X (wv, vH)‖ ≤
        (1 / 2 * B_F * lamOut) * ‖xPerp - yPerp‖ := by
      rw [dnnMap_def, dnnMap_def, ← map_sub, norm_vecMatrixEquiv, Matrix.reluNetOutput_def,
        Matrix.reluNetOutput_def, ← Matrix.mul_sub, hW_diff, ← Matrix.mul_assoc,
        show Fv * U_perp = (Fv - Matrix.reluFeatureLayer X W₀) * U_perp by
          rw [Matrix.sub_mul, reluFeatureLayer_mul_initialFeatureOrthBasis, sub_zero]]
      refine (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans ?_
      rw [(vecMatrixEquiv (dims (Fin.last L) - n) dOut).symm.norm_map]
      exact mul_le_mul_of_nonneg_right (horth_v.trans_eq (by ring)) (norm_nonneg _)
    have htri : ‖dnnRotMap hnp X W₀ (x, u) - dnnRotMap hnp X W₀ (x, v)‖ ≤
        2 * B_F * lamOut * ‖uH - vH‖ + (1 / 2 * B_F * lamOut) * ‖xPerp - yPerp‖ := by
      change ‖dnnMap X (wu, uH) - dnnMap X (wv, vH)‖ ≤ _
      rw [show dnnMap X (wu, uH) - dnnMap X (wv, vH) =
        (dnnMap X (wu, uH) - dnnMap X (wu, vH)) + (dnnMap X (wu, vH) - dnnMap X (wv, vH)) by abel]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have ⟨hdu, hdp⟩ := norm_hiddenPerp_sub dims n dOut u v
    have hdu' : 2 * B_F * lamOut * ‖uH - vH‖ ≤ 2 * B_F * lamOut * ‖u - v‖ :=
      mul_le_mul_of_nonneg_left hdu (by positivity)
    have hdp' : (1 / 2 * B_F * lamOut) * ‖xPerp - yPerp‖ ≤ (1 / 2 * B_F * lamOut) * ‖u - v‖ :=
      mul_le_mul_of_nonneg_left hdp (by positivity)
    exact htri.trans ((add_le_add hdu' hdp').trans
      (by nlinarith [show 0 ≤ B_F * lamOut * ‖u - v‖ by positivity]))
  have hLip2 : IsFirstGradSecondLipschitz (dnnRotObj hnp X Y W₀) x₀ Rx u₀ Ru
      (2 * (4 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖) * B_F) := by
    refine isFirstGradSecondLipschitz_iff.mpr ⟨by positivity, fun x hx u hu v hv ↦ ?_⟩
    obtain ⟨huH_mem, _, _, _, hw_u⟩ :=
      rot_ball_unpack hnp X W₀ WOut₀ hlamMin hlamOut hlam hW₀ hα₀ hRx hRu hx hu
    obtain ⟨hvH_mem, _, hv_spec, horth_v, _⟩ :=
      rot_ball_unpack hnp X W₀ WOut₀ hlamMin hlamOut hlam hW₀ hα₀ hRx hRu hx hv
    set uH := ((hiddenPerpEquiv dims n dOut).symm u).fst
    set xPerp := ((hiddenPerpEquiv dims n dOut).symm u).snd
    set vH := ((hiddenPerpEquiv dims n dOut).symm v).fst
    set yPerp := ((hiddenPerpEquiv dims n dOut).symm v).snd
    set wu := rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x, xPerp))
    set wv := rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2 (x, yPerp))
    set Fv := Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm vH)
    set C₂ := (4 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖) * B_F
    have h1 : ‖grad₁ (dnnObj X Y) wu uH - grad₁ (dnnObj X Y) wu vH‖ ≤ C₂ * ‖uH - vH‖ :=
      ((isFirstGradSecondLipschitz_iff.mp hLip2_sub).2 wu hw_u uH huH_mem vH hvH_mem).trans_eq
        (by dsimp only [C₂, B_F]; ring)
    have hFv_frob : ‖Fv‖ ≤ ‖X‖ * ∏ l, lam l :=
      Matrix.frobenius_norm_reluFeatureLayer_le_of_spectralNorm_le X hv_spec
    have h2 : ‖grad₁ (dnnObj X Y) wu vH - grad₁ (dnnObj X Y) wv vH‖ ≤ C₂ * ‖xPerp - yPerp‖ := by
      rw [grad₁_dnnObj, grad₁_dnnObj, ← map_sub, norm_vecMatrixEquiv,
        show Fvᵀ * (Fv * (vecMatrixEquiv (dims (Fin.last L)) dOut).symm wu - Y) -
            Fvᵀ * (Fv * (vecMatrixEquiv (dims (Fin.last L)) dOut).symm wv - Y) =
          Fvᵀ * ((Fv * U_perp) *
            (vecMatrixEquiv (dims (Fin.last L) - n) dOut).symm (xPerp - yPerp)) by
          rw [← Matrix.mul_sub, show (Fv * _ - Y) - (Fv * _ - Y) = Fv *
            ((vecMatrixEquiv (dims (Fin.last L)) dOut).symm wu -
              (vecMatrixEquiv (dims (Fin.last L)) dOut).symm wv) by
            simp only [Matrix.mul_sub]; abel, hW_diff]; simp only [Matrix.mul_assoc],
        show Fv * U_perp = (Fv - Matrix.reluFeatureLayer X W₀) * U_perp by
          rw [Matrix.sub_mul, reluFeatureLayer_mul_initialFeatureOrthBasis, sub_zero]]
      refine (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans <|
        (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _)
          (Matrix.spectralNorm_nonneg _)).trans ?_
      rw [(vecMatrixEquiv (dims (Fin.last L) - n) dOut).symm.norm_map,
        Matrix.spectralNorm_transpose, ← mul_assoc]
      have hcoef : Fv.spectralNorm *
          ((Fv - Matrix.reluFeatureLayer X W₀) * U_perp).spectralNorm ≤ C₂ :=
        (mul_le_mul ((Matrix.spectralNorm_le_frobenius_norm Fv).trans hFv_frob)
          horth_v (Matrix.spectralNorm_nonneg _) (by positivity)).trans <| by
          have hBnn : 0 ≤ B_F := by dsimp only [B_F]; positivity
          have hmid : (‖X‖ * ∏ l, lam l) * (B_F * (lamOut / 2)) =
              (1 / 2) * (‖X‖ * ((∏ l, lam l) * lamOut)) * B_F := by dsimp only [B_F]; ring
          rw [hmid]; dsimp only [C₂]
          nlinarith
            [mul_nonneg (mul_nonneg (norm_nonneg X) (mul_nonneg hprod_pos.le hlamOut.le)) hBnn,
             mul_nonneg (norm_nonneg Y) hBnn]
      exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    have hgrad_sub : ‖grad₁ (dnnRotObj hnp X Y W₀) x u - grad₁ (dnnRotObj hnp X Y W₀) x v‖ ≤
        ‖grad₁ (dnnObj X Y) wu uH - grad₁ (dnnObj X Y) wv vH‖ := by
      rw [grad₁_dnnRotObj_eq_grad₁_dnnObj, grad₁_dnnRotObj_eq_grad₁_dnnObj, ← map_sub,
        norm_vecMatrixEquiv, ← Matrix.mul_sub, ← map_sub]
      refine (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans ?_
      rw [Matrix.spectralNorm_transpose, (vecMatrixEquiv (dims (Fin.last L)) dOut).symm.norm_map]
      exact (mul_le_mul_of_nonneg_right (spectralNorm_initialFeatureBasis_le_one hnp X W₀)
        (norm_nonneg _)).trans_eq (one_mul _)
    have htri : ‖grad₁ (dnnObj X Y) wu uH - grad₁ (dnnObj X Y) wv vH‖ ≤
        C₂ * ‖uH - vH‖ + C₂ * ‖xPerp - yPerp‖ := by
      rw [show grad₁ (dnnObj X Y) wu uH - grad₁ (dnnObj X Y) wv vH =
        (grad₁ (dnnObj X Y) wu uH - grad₁ (dnnObj X Y) wu vH) +
          (grad₁ (dnnObj X Y) wu vH - grad₁ (dnnObj X Y) wv vH) by abel]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have ⟨hdu, hdp⟩ := norm_hiddenPerp_sub dims n dOut u v
    have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
    exact (hgrad_sub.trans htri).trans ((add_le_add (mul_le_mul_of_nonneg_left hdu hC₂_nn)
      (mul_le_mul_of_nonneg_left hdp hC₂_nn)).trans_eq (by dsimp only [C₂]; ring))
  exact ⟨hStrong, hSmooth, hLoss, hLip1, hLip2, hUniv⟩
end FullSpaceBounds

/-! ### 5. Exact coordinate correspondence for unconstrained Nesterov iterates -/

section UnconstrainedNesterov
/-- Generalized partitioned Nesterov recursion replacing `grad₂ f` with an explicit map `g₂`. -/
@[expose] noncomputable def nesterovIterWithG2 {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ)
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) (η β : ℝ) (x₀ : Euc d₁) (u₀ : Euc d₂) :
    ℕ → (Euc d₁ × Euc d₂) × (Euc d₁ × Euc d₂) :=
  Nat.rec ((x₀, u₀), (x₀, u₀)) fun _ s ↦
    let xNext := s.2.1 - η • grad₁ f s.2.1 s.2.2; let uNext := s.2.2 - η • g₂ s.2.1 s.2.2
    ((xNext, uNext), (xNext + β • (xNext - s.1.1), uNext + β • (uNext - s.1.2)))

theorem nesterovIterWithG2_def {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ)
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) (η β : ℝ) (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    nesterovIterWithG2 f g₂ η β x₀ u₀ k = Nat.rec ((x₀, u₀), (x₀, u₀)) (fun _ s ↦
      let xNext := s.2.1 - η • grad₁ f s.2.1 s.2.2; let uNext := s.2.2 - η • g₂ s.2.1 s.2.2
      ((xNext, uNext), (xNext + β • (xNext - s.1.1), uNext + β • (uNext - s.1.2)))) k := rfl

@[simp, grind =] theorem nesterovIterWithG2_zero {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ)
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) (η β : ℝ) (x₀ : Euc d₁) (u₀ : Euc d₂) :
    nesterovIterWithG2 f g₂ η β x₀ u₀ 0 = ((x₀, u₀), (x₀, u₀)) := rfl

@[simp, grind =] theorem nesterovIterWithG2_succ {d₁ d₂ : ℕ} (f : Euc d₁ × Euc d₂ → ℝ)
    (g₂ : Euc d₁ → Euc d₂ → Euc d₂) (η β : ℝ) (x₀ : Euc d₁) (u₀ : Euc d₂) (k : ℕ) :
    nesterovIterWithG2 f g₂ η β x₀ u₀ (k + 1) =
      let s := nesterovIterWithG2 f g₂ η β x₀ u₀ k
      let xNext := s.2.1 - η • grad₁ f s.2.1 s.2.2; let uNext := s.2.2 - η • g₂ s.2.1 s.2.2
      ((xNext, uNext), (xNext + β • (xNext - s.1.1), uNext + β • (uNext - s.1.2))) := rfl

section DnnNesterov
variable {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ}
  (X : Matrix (Fin n) (Fin (dims 0)) ℝ) (Y : Matrix (Fin n) (Fin dOut) ℝ)
  (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
  (WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ) (η β : ℝ)

/-- Hidden-layer weight tuple at step `k` of unconstrained Nesterov's momentum on `dnnObj X Y`. -/
@[expose] noncomputable def dnnNesterovHidden (k : ℕ) :
    (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ :=
  (hiddenWeightsEquiv dims).symm (nesterovU (dnnObj X Y) η β
    (vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀) (hiddenWeightsEquiv dims W₀) k)

theorem dnnNesterovHidden_def (k : ℕ) : dnnNesterovHidden X Y W₀ WOut₀ η β k =
    (hiddenWeightsEquiv dims).symm (nesterovU (dnnObj X Y) η β
      (vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀) (hiddenWeightsEquiv dims W₀) k) := rfl

@[simp, grind =] theorem dnnNesterovHidden_zero :
    dnnNesterovHidden X Y W₀ WOut₀ η β 0 = W₀ := by
  rw [dnnNesterovHidden_def, nesterovU_zero, LinearEquiv.symm_apply_apply]

/-- Output-layer matrix at step `k` of unconstrained Nesterov's momentum on `dnnObj X Y`. -/
@[expose] noncomputable def dnnNesterovOut (k : ℕ) :
    Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ :=
  (vecMatrixEquiv (dims (Fin.last L)) dOut).symm (nesterovX (dnnObj X Y) η β
    (vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀) (hiddenWeightsEquiv dims W₀) k)

theorem dnnNesterovOut_def (k : ℕ) : dnnNesterovOut X Y W₀ WOut₀ η β k =
    (vecMatrixEquiv (dims (Fin.last L)) dOut).symm (nesterovX (dnnObj X Y) η β
      (vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀) (hiddenWeightsEquiv dims W₀) k) := rfl

@[simp, grind =] theorem dnnNesterovOut_zero :
    dnnNesterovOut X Y W₀ WOut₀ η β 0 = WOut₀ := by
  rw [dnnNesterovOut_def, nesterovX_zero, LinearIsometryEquiv.symm_apply_apply]

/-- Exact coordinate equivalence between unconstrained `nesterovIter (dnnObj X Y)` and the
rotated Nesterov trajectory `nesterovIterWithG2 (dnnRotObj ...) (dnnRotG2 ...)` at every step
`k : ℕ`. -/
theorem dnnRot_nesterovIter_eq (hnp : n ≤ dims (Fin.last L)) (k : ℕ) :
    let w₀ := vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀
    let uH₀ := hiddenWeightsEquiv dims W₀
    let x₀ := vecMatrixEquiv n dOut ((initialFeatureBasis hnp X W₀)ᵀ * WOut₀)
    let u₀ := hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (uH₀,
      vecMatrixEquiv (dims (Fin.last L) - n) dOut
        ((initialFeatureOrthBasis hnp X W₀)ᵀ * WOut₀)))
    let t := nesterovIter (dnnObj X Y) η β w₀ uH₀ k
    let s := nesterovIterWithG2 (dnnRotObj hnp X Y W₀) (dnnRotG2 hnp X Y W₀) η β x₀ u₀ k
    t.1.1 = rotOutEquiv hnp X W₀ dOut
        (WithLp.toLp 2 (s.1.1, ((hiddenPerpEquiv dims n dOut).symm s.1.2).snd)) ∧
      t.1.2 = ((hiddenPerpEquiv dims n dOut).symm s.1.2).fst ∧
      t.2.1 = rotOutEquiv hnp X W₀ dOut
        (WithLp.toLp 2 (s.2.1, ((hiddenPerpEquiv dims n dOut).symm s.2.2).snd)) ∧
      t.2.2 = ((hiddenPerpEquiv dims n dOut).symm s.2.2).fst := by
  intro w₀ uH₀ x₀ u₀
  have hw₀_eq : w₀ = rotOutEquiv hnp X W₀ dOut
      (WithLp.toLp 2 (x₀, ((hiddenPerpEquiv dims n dOut).symm u₀).snd)) := by
    have hu₀_snd : ((hiddenPerpEquiv dims n dOut).symm u₀).snd =
        vecMatrixEquiv (dims (Fin.last L) - n) dOut
          ((initialFeatureOrthBasis hnp X W₀)ᵀ * WOut₀) := by
      change ((hiddenPerpEquiv dims n dOut).symm
        (hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (uH₀, _)))).snd = _
      rw [LinearIsometryEquiv.symm_apply_apply]; rfl
    rw [hu₀_snd]
    conv_lhs => rw [← (rotOutEquiv hnp X W₀ dOut).apply_symm_apply w₀, rotOutEquiv_symm_apply]
    congr 2; rw [show (vecMatrixEquiv (dims (Fin.last L)) dOut).symm w₀ = WOut₀ from
      LinearIsometryEquiv.symm_apply_apply _ _]
  have huH₀_eq : uH₀ = ((hiddenPerpEquiv dims n dOut).symm u₀).fst := by
    change uH₀ = ((hiddenPerpEquiv dims n dOut).symm
      (hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (uH₀, _)))).fst
    rw [LinearIsometryEquiv.symm_apply_apply]; rfl
  induction k with
  | zero => exact ⟨hw₀_eq, huH₀_eq, hw₀_eq, huH₀_eq⟩
  | succ k ih =>
    rcases ih with ⟨ih11, ih12, ih21, ih22⟩
    let tk := nesterovIter (dnnObj X Y) η β w₀ uH₀ k
    let sk := nesterovIterWithG2 (dnnRotObj hnp X Y W₀) (dnnRotG2 hnp X Y W₀) η β x₀ u₀ k
    have hgrad_out : (rotOutEquiv hnp X W₀ dOut).symm (grad₁ (dnnObj X Y) tk.2.1 tk.2.2) =
        WithLp.toLp 2 (grad₁ (dnnRotObj hnp X Y W₀) sk.2.1 sk.2.2,
          ((hiddenPerpEquiv dims n dOut).symm (dnnRotG2 hnp X Y W₀ sk.2.1 sk.2.2)).snd) := by
      apply WithLp.ofLp_injective 2; rw [WithLp.ofLp_toLp]; ext1
      · change ((rotOutEquiv hnp X W₀ dOut).symm (grad₁ (dnnObj X Y) tk.2.1 tk.2.2)).fst = _
        rw [show tk.2.1 = _ from ih21, show tk.2.2 = _ from ih22,
          grad₁_dnnRotObj_eq_grad₁_dnnObj, rotOutEquiv_symm_apply]; rfl
      · change ((rotOutEquiv hnp X W₀ dOut).symm (grad₁ (dnnObj X Y) tk.2.1 tk.2.2)).snd = _
        rw [dnnRotG2_def, LinearIsometryEquiv.symm_apply_apply, show tk.2.1 = _ from ih21,
          show tk.2.2 = _ from ih22, grad₁_dnnObj, rotOutEquiv_symm_apply,
          LinearIsometryEquiv.symm_apply_apply]; rfl
    have hgrad_hid : grad₂ (dnnObj X Y) tk.2.1 tk.2.2 =
        ((hiddenPerpEquiv dims n dOut).symm (dnnRotG2 hnp X Y W₀ sk.2.1 sk.2.2)).fst := by
      rw [dnnRotG2_def, LinearIsometryEquiv.symm_apply_apply, show tk.2.1 = _ from ih21,
        show tk.2.2 = _ from ih22]; rfl
    have h11 : (nesterovIter (dnnObj X Y) η β w₀ uH₀ (k + 1)).1.1 =
        rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2
          ((nesterovIterWithG2 (dnnRotObj hnp X Y W₀) (dnnRotG2 hnp X Y W₀) η β x₀ u₀ (k + 1)).1.1,
           ((hiddenPerpEquiv dims n dOut).symm (nesterovIterWithG2 (dnnRotObj hnp X Y W₀)
             (dnnRotG2 hnp X Y W₀) η β x₀ u₀ (k + 1)).1.2).snd)) := by
      change tk.2.1 - η • grad₁ (dnnObj X Y) tk.2.1 tk.2.2 = _
      rw [← (rotOutEquiv hnp X W₀ dOut).apply_symm_apply
        (tk.2.1 - η • grad₁ (dnnObj X Y) tk.2.1 tk.2.2)]
      congr 1; apply WithLp.ofLp_injective 2
      rw [map_sub, map_smul, hgrad_out, show tk.2.1 = _ from ih21,
        LinearIsometryEquiv.symm_apply_apply, nesterovIterWithG2_succ, map_sub, map_smul]
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul]; rfl
    have h12 : (nesterovIter (dnnObj X Y) η β w₀ uH₀ (k + 1)).1.2 =
        ((hiddenPerpEquiv dims n dOut).symm (nesterovIterWithG2 (dnnRotObj hnp X Y W₀)
          (dnnRotG2 hnp X Y W₀) η β x₀ u₀ (k + 1)).1.2).fst := by
      change tk.2.2 - η • grad₂ (dnnObj X Y) tk.2.1 tk.2.2 = _
      rw [hgrad_hid, show tk.2.2 = _ from ih22, nesterovIterWithG2_succ]
      change ((hiddenPerpEquiv dims n dOut).symm sk.2.2).fst - η • _ =
        ((hiddenPerpEquiv dims n dOut).symm (sk.2.2 - η • dnnRotG2 hnp X Y W₀ sk.2.1 sk.2.2)).fst
      rw [map_sub, map_smul]; rfl
    have h21 : (nesterovIter (dnnObj X Y) η β w₀ uH₀ (k + 1)).2.1 =
        rotOutEquiv hnp X W₀ dOut (WithLp.toLp 2
          ((nesterovIterWithG2 (dnnRotObj hnp X Y W₀) (dnnRotG2 hnp X Y W₀) η β x₀ u₀ (k + 1)).2.1,
           ((hiddenPerpEquiv dims n dOut).symm (nesterovIterWithG2 (dnnRotObj hnp X Y W₀)
             (dnnRotG2 hnp X Y W₀) η β x₀ u₀ (k + 1)).2.2).snd)) := by
      change (nesterovIter (dnnObj X Y) η β w₀ uH₀ (k + 1)).1.1 +
        β • ((nesterovIter (dnnObj X Y) η β w₀ uH₀ (k + 1)).1.1 - tk.1.1) = _
      rw [h11, show tk.1.1 = _ from ih11, ← map_sub, ← map_smul, ← map_add]; congr 1
    have h22 : (nesterovIter (dnnObj X Y) η β w₀ uH₀ (k + 1)).2.2 =
        ((hiddenPerpEquiv dims n dOut).symm (nesterovIterWithG2 (dnnRotObj hnp X Y W₀)
          (dnnRotG2 hnp X Y W₀) η β x₀ u₀ (k + 1)).2.2).fst := by
      change (nesterovIter (dnnObj X Y) η β w₀ uH₀ (k + 1)).1.2 +
        β • ((nesterovIter (dnnObj X Y) η β w₀ uH₀ (k + 1)).1.2 - tk.1.2) = _
      rw [h12, show tk.1.2 = _ from ih12, nesterovIterWithG2_succ]; dsimp only
      rw [map_add, map_sub, map_smul]; rfl
    exact ⟨h11, h12, h21, h22⟩

/-- Loss correspondence between unconstrained `dnnNesterovHidden` / `dnnNesterovOut` and the
rotated Nesterov iterates `nesterovIterWithG2 (dnnRotObj ...) (dnnRotG2 ...)`. -/
theorem dnnLoss_dnnNesterov (hnp : n ≤ dims (Fin.last L)) (k : ℕ) :
    let x₀ := vecMatrixEquiv n dOut ((initialFeatureBasis hnp X W₀)ᵀ * WOut₀)
    let u₀ := hiddenPerpEquiv dims n dOut (WithLp.toLp 2 (hiddenWeightsEquiv dims W₀,
      vecMatrixEquiv (dims (Fin.last L) - n) dOut
        ((initialFeatureOrthBasis hnp X W₀)ᵀ * WOut₀)))
    let s := nesterovIterWithG2 (dnnRotObj hnp X Y W₀) (dnnRotG2 hnp X Y W₀) η β x₀ u₀ k
    dnnLoss X Y (dnnNesterovHidden X Y W₀ WOut₀ η β k) (dnnNesterovOut X Y W₀ WOut₀ η β k) =
      dnnRotObj hnp X Y W₀ s.1 := by
  have heq := dnnRot_nesterovIter_eq X Y W₀ WOut₀ η β hnp k; dsimp only at heq ⊢
  rw [dnnNesterovHidden_def, dnnNesterovOut_def, nesterovX_def, nesterovU_def, heq.1, heq.2.1,
    dnnRotObj_eq_dnnLoss]
end DnnNesterov
end UnconstrainedNesterov

end Papers.arxiv_2306_08109
