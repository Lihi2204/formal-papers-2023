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

public import PaperLib.Probability.RandomMatrix.ReluFeatureGram
public import Papers.arxiv_2306_08109.Defs

/-!
# Deep ReLU Network Partitioned Objective, Feature Perturbation, and Assumption Verification

Matrix-to-Euclidean vectorization, partitioned MSE training objective for deep ReLU networks,
feature singular-value persistence, statement-discrepancy counterexamples, and verification of all
six partitioned optimization assumptions (at exact width and on the initial feature row-space
parameterization for wide networks) for `arXiv:2306.08109v1` under standard Lean axioms.

* `vecMatrixEquiv`, `hiddenWeightsDim`, `hiddenWeightsEquiv`, `dnnLoss`, `dnnMseLoss`, `dnnMap`,
  `dnnObj`, `dnnObj_eq_dnnLoss`, `grad₁_dnnObj`: Frobenius-isometric vectorization, partitioned
  deep ReLU MSE objective, and output gradient.
* `dnn_singularValue_feature_ge`, `dnn_satisfies_smooth_lipschitz_universal`: width-general
  singular-value persistence, smoothness, Lipschitz bounds `G₁`, `G₂`,
  universal slice optimality, and the Polyak–Łojasiewicz inequality.
* `errata_lem8_wide_not_partialStronglyConvex`, `errata_lem8_missing_lambda_last_G1`,
  `errata_lem8_extra_lambda_last_G2`: counterexamples for wide-layer `IsPartialStronglyConvex`,
  omitted `lamOut` in `G₁` (line 561), and extra `lamOut` factor in `G₂` (line 1664).
* `dnn_satisfies_assumptions_eq_width`, `initialFeatureBasis`, `dnnSubspaceMap`, `dnnSubspaceObj`,
  `dnnSubspace_satisfies_assumptions`: full verification of all six assumptions at exact width
  (`dims (Fin.last L) = n`) and on the top-`n` initial right-singular subspace (`n ≤ dims _`).
-/

@[expose] public section

namespace Papers.arxiv_2306_08109

open Filter Metric Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Matrix vectorization and deep ReLU network objective -/

private lemma frobenius_norm_sq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  norm_num [Real.norm_eq_abs, sq_abs]

private lemma frobenius_inner_mul_right {n q k : ℕ} (R : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin q) ℝ) (D : Matrix (Fin q) (Fin k) ℝ) :
    ⟪R, A * D⟫_ℝ = ⟪Aᵀ * R, D⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, r]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Isometric linear equivalence vectorizing `Matrix (Fin r) (Fin c) ℝ` (Frobenius norm) onto
`EuclideanSpace ℝ (Fin (r * c))` via `finProdFinEquiv`. -/
noncomputable def vecMatrixEquiv (r c : ℕ) : Matrix (Fin r) (Fin c) ℝ ≃ₗᵢ[ℝ] Euc (r * c) where
  toFun A :=
    WithLp.toLp 2 fun k : Fin (r * c) ↦ A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun x := Matrix.of fun i j ↦ x.ofLp (finProdFinEquiv (i, j))
  left_inv A := by ext i j; simp only [Matrix.of_apply, Equiv.symm_apply_apply]
  right_inv x := by ext k; simp only [Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  norm_map' A := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum_sq, ← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖A (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2‖ ^ 2 = A i j ^ 2
    rw [Equiv.symm_apply_apply, Real.norm_eq_abs, sq_abs]
theorem vecMatrixEquiv_def (r c : ℕ) (A : Matrix (Fin r) (Fin c) ℝ) :
    vecMatrixEquiv r c A = WithLp.toLp 2 fun k : Fin (r * c) ↦
      A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl
@[simp, grind =] theorem vecMatrixEquiv_apply_finProdFinEquiv (r c : ℕ)
    (A : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) (j : Fin c) :
    (vecMatrixEquiv r c A).ofLp (finProdFinEquiv (i, j)) = A i j := by
  rw [vecMatrixEquiv_def, WithLp.ofLp_toLp, Equiv.symm_apply_apply]

@[simp, grind =] theorem symm_vecMatrixEquiv_apply (r c : ℕ) (x : Euc (r * c))
    (i : Fin r) (j : Fin c) : (vecMatrixEquiv r c).symm x i j = x.ofLp (finProdFinEquiv (i, j)) :=
  rfl

/-- Vectorization preserves the Frobenius norm: `‖vecMatrixEquiv r c A‖ = ‖A‖`. -/
theorem norm_vecMatrixEquiv (r c : ℕ) (A : Matrix (Fin r) (Fin c) ℝ) :
    ‖vecMatrixEquiv r c A‖ = ‖A‖ := (vecMatrixEquiv r c).norm_map A

/-- Vectorization preserves the Frobenius inner product. -/
theorem inner_vecMatrixEquiv (r c : ℕ) (A B : Matrix (Fin r) (Fin c) ℝ) :
    ⟪vecMatrixEquiv r c A, vecMatrixEquiv r c B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [vecMatrixEquiv_def, vecMatrixEquiv_def, PiLp.inner_apply,
    Matrix.frobenius_real_inner_eq_sum_mul, ← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The spectral norm of `(vecMatrixEquiv r c).symm x` never exceeds `‖x‖`. -/
theorem spectralNorm_symm_vecMatrixEquiv_le (r c : ℕ) (x : Euc (r * c)) :
    ((vecMatrixEquiv r c).symm x).spectralNorm ≤ ‖x‖ :=
  (Matrix.spectralNorm_le_frobenius_norm _).trans_eq ((vecMatrixEquiv r c).symm.norm_map x)

private lemma spectralNorm_symm_vecMatrixEquiv_sub_le (r c : ℕ) (x y : Euc (r * c)) :
    ((vecMatrixEquiv r c).symm x - (vecMatrixEquiv r c).symm y).spectralNorm ≤ ‖x - y‖ := by
  rw [← map_sub]; exact spectralNorm_symm_vecMatrixEquiv_le r c (x - y)

/-- Total Euclidean dimension `∑ l : Fin L, dims l.castSucc * dims l.succ` of the `L` hidden
weight matrices for layer width tuple `dims : Fin (L + 1) → ℕ`. -/
def hiddenWeightsDim {L : ℕ} (dims : Fin (L + 1) → ℕ) : ℕ :=
  ∑ l : Fin L, dims l.castSucc * dims l.succ

theorem hiddenWeightsDim_def {L : ℕ} (dims : Fin (L + 1) → ℕ) :
    hiddenWeightsDim dims = ∑ l : Fin L, dims l.castSucc * dims l.succ := rfl

section HiddenEquiv
variable {L : ℕ} (dims : Fin (L + 1) → ℕ)

/-- Linear equivalence flattening an `L`-tuple of hidden weight matrices into
`EuclideanSpace ℝ (Fin (hiddenWeightsDim dims))` via `finSigmaFinEquiv` and `vecMatrixEquiv`. -/
noncomputable def hiddenWeightsEquiv :
    ((l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) ≃ₗ[ℝ]
      Euc (hiddenWeightsDim dims) where
  toFun W := WithLp.toLp 2 fun idx : Fin (hiddenWeightsDim dims) ↦
    (fun q : Σ l : Fin L, Fin (dims l.castSucc * dims l.succ) ↦
      (vecMatrixEquiv (dims q.1.castSucc) (dims q.1.succ) (W q.1)).ofLp q.2)
      ((finSigmaFinEquiv (n := fun l : Fin L ↦ dims l.castSucc * dims l.succ)).symm idx)
  invFun u l := (vecMatrixEquiv (dims l.castSucc) (dims l.succ)).symm
    (WithLp.toLp 2 fun k : Fin (dims l.castSucc * dims l.succ) ↦
      u.ofLp (finSigmaFinEquiv (n := fun l : Fin L ↦ dims l.castSucc * dims l.succ) ⟨l, k⟩))
  left_inv W := by
    ext l i j; dsimp only [symm_vecMatrixEquiv_apply]
    rw [Equiv.symm_apply_apply]; exact vecMatrixEquiv_apply_finProdFinEquiv _ _ (W l) i j
  right_inv u := by
    ext idx; change (vecMatrixEquiv _ _ ((vecMatrixEquiv _ _).symm _)).ofLp _ = u.ofLp idx
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact congrArg u.ofLp
      ((finSigmaFinEquiv (n := fun l : Fin L ↦ dims l.castSucc * dims l.succ)).apply_symm_apply idx)
  map_add' _ _ := by ext idx; dsimp only; rw [Pi.add_apply, map_add]; rfl
  map_smul' _ _ := by ext idx; dsimp only; rw [Pi.smul_apply, map_smul]; rfl

theorem hiddenWeightsEquiv_def
    (W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    hiddenWeightsEquiv dims W = WithLp.toLp 2 fun idx : Fin (hiddenWeightsDim dims) ↦
      (fun q : Σ l : Fin L, Fin (dims l.castSucc * dims l.succ) ↦
        (vecMatrixEquiv (dims q.1.castSucc) (dims q.1.succ) (W q.1)).ofLp q.2)
        ((finSigmaFinEquiv (n := fun l : Fin L ↦ dims l.castSucc * dims l.succ)).symm idx) := rfl

@[simp, grind =] theorem hiddenWeightsEquiv_apply_finSigmaFinEquiv
    (W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (l : Fin L) (k : Fin (dims l.castSucc * dims l.succ)) :
    (hiddenWeightsEquiv dims W).ofLp
      (finSigmaFinEquiv (n := fun l : Fin L ↦ dims l.castSucc * dims l.succ) ⟨l, k⟩) =
      (vecMatrixEquiv (dims l.castSucc) (dims l.succ) (W l)).ofLp k := by
  dsimp only [hiddenWeightsEquiv_def]; rw [Equiv.symm_apply_apply]

@[simp, grind =] theorem symm_hiddenWeightsEquiv_apply (u : Euc (hiddenWeightsDim dims))
    (l : Fin L) :
    (hiddenWeightsEquiv dims).symm u l = (vecMatrixEquiv (dims l.castSucc) (dims l.succ)).symm
      (WithLp.toLp 2 fun k : Fin (dims l.castSucc * dims l.succ) ↦
        u.ofLp (finSigmaFinEquiv (n := fun l : Fin L ↦ dims l.castSucc * dims l.succ) ⟨l, k⟩)) :=
  rfl

/-- Pythagorean identity `‖hiddenWeightsEquiv dims W‖ ^ 2 = ∑ l, ‖W l‖ ^ 2`. -/
theorem norm_hiddenWeightsEquiv_sq
    (W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    ‖hiddenWeightsEquiv dims W‖ ^ 2 = ∑ l : Fin L, ‖W l‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ i : Fin (∑ l : Fin L, dims l.castSucc * dims l.succ),
    ‖(hiddenWeightsEquiv dims W).ofLp i‖ ^ 2 = _
  rw [← (finSigmaFinEquiv (n := fun l : Fin L ↦ dims l.castSucc * dims l.succ)).sum_comp,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← norm_vecMatrixEquiv (dims l.castSucc) (dims l.succ) (W l), EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma sum_frobenius_norm_symm_hiddenWeightsEquiv_sq (w : Euc (hiddenWeightsDim dims)) :
    ∑ l : Fin L, ‖(hiddenWeightsEquiv dims).symm w l‖ ^ 2 = ‖w‖ ^ 2 := by
  simpa using (norm_hiddenWeightsEquiv_sq dims ((hiddenWeightsEquiv dims).symm w)).symm

/-- Each hidden layer block of `(hiddenWeightsEquiv dims).symm` is Frobenius `1`-Lipschitz. -/
theorem frobenius_norm_symm_hiddenWeightsEquiv_sub_le (u v : Euc (hiddenWeightsDim dims))
    (l : Fin L) :
    ‖(hiddenWeightsEquiv dims).symm u l - (hiddenWeightsEquiv dims).symm v l‖ ≤ ‖u - v‖ := by
  rw [← Pi.sub_apply, ← map_sub]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← sum_frobenius_norm_symm_hiddenWeightsEquiv_sq dims (u - v)]
  exact Finset.single_le_sum (f := fun k : Fin L ↦ ‖(hiddenWeightsEquiv dims).symm (u - v) k‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)

/-- Each hidden layer block of `(hiddenWeightsEquiv dims).symm` is spectral `1`-Lipschitz. -/
theorem spectralNorm_symm_hiddenWeightsEquiv_sub_le (u v : Euc (hiddenWeightsDim dims))
    (l : Fin L) :
    ((hiddenWeightsEquiv dims).symm u l - (hiddenWeightsEquiv dims).symm v l).spectralNorm ≤
      ‖u - v‖ :=
  (Matrix.spectralNorm_le_frobenius_norm _).trans
    (frobenius_norm_symm_hiddenWeightsEquiv_sub_le dims u v l)

/-- Cauchy–Schwarz bound `∑ l, ‖W_l(u) - W_l(v)‖₂ ≤ √L * ‖u - v‖` across the `L` hidden layers. -/
theorem sum_spectralNorm_symm_hiddenWeightsEquiv_sub_le (u v : Euc (hiddenWeightsDim dims)) :
    ∑ l : Fin L,
      ((hiddenWeightsEquiv dims).symm u l - (hiddenWeightsEquiv dims).symm v l).spectralNorm ≤
      Real.sqrt L * ‖u - v‖ := by
  let s : Fin L → ℝ := fun l ↦
    ((hiddenWeightsEquiv dims).symm u l - (hiddenWeightsEquiv dims).symm v l).spectralNorm
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ Matrix.spectralNorm_nonneg _)
    (by positivity)).mp ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin L ↦ (1 : ℝ)) s
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ l : Fin L, s l ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [← sum_frobenius_norm_symm_hiddenWeightsEquiv_sq dims (u - v)]
    refine Finset.sum_le_sum fun l _ ↦ ?_; dsimp only [s]; rw [← Pi.sub_apply, ← map_sub]
    exact pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _)
      (Matrix.spectralNorm_le_frobenius_norm _) 2
  calc (∑ l : Fin L, s l) ^ 2 ≤ (L : ℝ) * ∑ l : Fin L, s l ^ 2 := hcs
    _ ≤ (L : ℝ) * ‖u - v‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg L)
    _ = (Real.sqrt L * ‖u - v‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg L)]

/-- Relaxed `√(L + 1)` Cauchy–Schwarz bound matching `\sqrt{\Lambda}` (`\Lambda = L + 1`). -/
theorem sum_spectralNorm_symm_hiddenWeightsEquiv_sub_le_sqrt_succ
    (u v : Euc (hiddenWeightsDim dims)) :
    ∑ l : Fin L,
      ((hiddenWeightsEquiv dims).symm u l - (hiddenWeightsEquiv dims).symm v l).spectralNorm ≤
      Real.sqrt (L + 1 : ℕ) * ‖u - v‖ :=
  (sum_spectralNorm_symm_hiddenWeightsEquiv_sub_le dims u v).trans <|
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ L)) (norm_nonneg _)
end HiddenEquiv

/-- Outer Euclidean MSE loss `g(s) = ‖s - vecMatrixEquiv n dOut Y‖² / 2` on `ℝ^{n dOut}`. -/
noncomputable def dnnMseLoss {n dOut : ℕ} (Y : Matrix (Fin n) (Fin dOut) ℝ)
    (s : Euc (n * dOut)) : ℝ := ‖s - vecMatrixEquiv n dOut Y‖ ^ 2 / 2
theorem dnnMseLoss_def {n dOut : ℕ} (Y : Matrix (Fin n) (Fin dOut) ℝ) (s : Euc (n * dOut)) :
    dnnMseLoss Y s = ‖s - vecMatrixEquiv n dOut Y‖ ^ 2 / 2 := rfl

private lemma matrix_mse_taylor {n q dOut : ℕ} (A : Matrix (Fin n) (Fin q) ℝ)
    (B : Matrix (Fin n) (Fin dOut) ℝ) (x y : Euc (q * dOut)) :
    ‖A * (vecMatrixEquiv q dOut).symm y - B‖ ^ 2 / 2 =
      ‖A * (vecMatrixEquiv q dOut).symm x - B‖ ^ 2 / 2 +
        ⟪vecMatrixEquiv q dOut (Aᵀ * (A * (vecMatrixEquiv q dOut).symm x - B)), y - x⟫_ℝ +
        ‖A * (vecMatrixEquiv q dOut).symm (y - x)‖ ^ 2 / 2 := by
  let M := (vecMatrixEquiv q dOut).symm
  have hsplit : A * M y - B = (A * M x - B) + A * M (y - x) := by rw [map_sub, Matrix.mul_sub]; abel
  have hin : ⟪A * M x - B, A * M (y - x)⟫_ℝ =
      ⟪vecMatrixEquiv q dOut (Aᵀ * (A * M x - B)), y - x⟫_ℝ := by
    rw [frobenius_inner_mul_right, ← inner_vecMatrixEquiv q dOut,
      LinearIsometryEquiv.apply_symm_apply]
  rw [hsplit, norm_add_sq_real, hin]; ring
private lemma hasFDerivAt_matrix_mse {n q dOut : ℕ} (A : Matrix (Fin n) (Fin q) ℝ)
    (B : Matrix (Fin n) (Fin dOut) ℝ) (x : Euc (q * dOut)) :
    HasFDerivAt (fun x' : Euc (q * dOut) ↦ ‖A * (vecMatrixEquiv q dOut).symm x' - B‖ ^ 2 / 2)
      (innerSL ℝ (vecMatrixEquiv q dOut (Aᵀ * (A * (vecMatrixEquiv q dOut).symm x - B)))) x := by
  let Tlin : Euc (q * dOut) →ₗ[ℝ] Euc (n * dOut) :=
    { toFun := fun z ↦ vecMatrixEquiv n dOut (A * (vecMatrixEquiv q dOut).symm z)
      map_add' := fun _ _ ↦ by rw [map_add, Matrix.mul_add, map_add]
      map_smul' := fun _ _ ↦ by rw [map_smul, Matrix.mul_smul, map_smul]; rfl }
  let T : Euc (q * dOut) →L[ℝ] Euc (n * dOut) := Tlin.toContinuousLinearMap
  let b : Euc (n * dOut) := vecMatrixEquiv n dOut B
  have hsub_eq : ∀ z, T z - b = vecMatrixEquiv n dOut (A * (vecMatrixEquiv q dOut).symm z - B) :=
    fun z ↦ (map_sub (vecMatrixEquiv n dOut) _ B).symm
  have hfn : (fun x' : Euc (q * dOut) ↦ ‖A * (vecMatrixEquiv q dOut).symm x' - B‖ ^ 2 / 2) =
      fun x' ↦ ‖T x' - b‖ ^ 2 / 2 := funext fun x' ↦ by rw [hsub_eq, norm_vecMatrixEquiv]
  rw [hfn]
  have hhalf := (TauCeti.hasLipschitzGrad_half_norm_sq (E := Euc (n * dOut))).hasFDerivAt (T x - b)
  refine (hhalf.comp x (T.hasFDerivAt.sub_const b)).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, id_eq]
  have hTv : T v = vecMatrixEquiv n dOut (A * (vecMatrixEquiv q dOut).symm v) := rfl
  rw [hsub_eq x, hTv, inner_vecMatrixEquiv, frobenius_inner_mul_right,
    ← inner_vecMatrixEquiv q dOut, LinearIsometryEquiv.apply_symm_apply]
private lemma grad₁_and_taylor_affine_dnn {L n r dOut : ℕ} {dims : Fin (L + 1) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ) (Y : Matrix (Fin n) (Fin dOut) ℝ)
    (B₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ)
    (U : Matrix (Fin (dims (Fin.last L))) (Fin r) ℝ)
    (f : Euc (r * dOut) × Euc (hiddenWeightsDim dims) → ℝ)
    (hf : ∀ x u, f (x, u) = dnnMseLoss Y (vecMatrixEquiv n dOut
      (Matrix.reluNetOutput X ((hiddenWeightsEquiv dims).symm u)
        (B₀ + U * (vecMatrixEquiv r dOut).symm x)))) :
    (∀ x u, f (x, u) = ‖(Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) * U) *
      (vecMatrixEquiv r dOut).symm x -
      (Y - Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) * B₀)‖ ^ 2 / 2) ∧
    (∀ x u, grad₁ f x u = vecMatrixEquiv r dOut (Uᵀ *
      ((Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u))ᵀ *
        (Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) *
          (B₀ + U * (vecMatrixEquiv r dOut).symm x) - Y)))) ∧
      ∀ u x y, f (y, u) = f (x, u) + ⟪grad₁ f x u, y - x⟫_ℝ +
        ‖(Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) * U) *
          (vecMatrixEquiv r dOut).symm (y - x)‖ ^ 2 / 2 := by
  have hf_val : ∀ x u, f (x, u) =
      ‖(Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) * U) *
        (vecMatrixEquiv r dOut).symm x -
        (Y - Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) * B₀)‖ ^ 2 / 2 :=
    fun x u ↦ by
      rw [hf x u, dnnMseLoss_def, ← map_sub, norm_vecMatrixEquiv, Matrix.reluNetOutput_def]
      exact congrArg (fun M ↦ ‖M‖ ^ 2 / 2) (by simp only [Matrix.mul_add, Matrix.mul_assoc]; abel)
  have hrew : ∀ (Fu : Matrix (Fin n) (Fin (dims (Fin.last L))) ℝ) (x : Euc (r * dOut)),
      (Fu * U)ᵀ * ((Fu * U) * (vecMatrixEquiv r dOut).symm x - (Y - Fu * B₀)) =
        Uᵀ * (Fuᵀ * (Fu * (B₀ + U * (vecMatrixEquiv r dOut).symm x) - Y)) := fun Fu x ↦ by
    rw [Matrix.transpose_mul, Matrix.mul_assoc]; congr 2
    simp only [Matrix.mul_add, Matrix.mul_assoc]; abel
  have hg₁ : ∀ x u, grad₁ f x u = vecMatrixEquiv r dOut (Uᵀ *
      ((Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u))ᵀ *
        (Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) *
          (B₀ + U * (vecMatrixEquiv r dOut).symm x) - Y))) := fun x u ↦ by
    refine grad₁_eq_of_hasFDerivAt ?_; rw [funext fun x' ↦ hf_val x' u]
    have hfd := hasFDerivAt_matrix_mse
      (Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) * U)
      (Y - Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) * B₀) x
    rwa [hrew] at hfd
  exact ⟨hf_val, hg₁, fun u x y ↦ by
    rw [hf_val y u, hf_val x u, hg₁ x u, ← hrew]; exact matrix_mse_taylor _ _ x y⟩
private lemma singularValue_min_sq_mul_frobenius_norm_sq_le {m r k : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin k) ℝ) :
    A.singularValue (r - 1) ^ 2 * ‖D‖ ^ 2 ≤ ‖A * D‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq D, frobenius_norm_sq_eq_sum_sq (A * D),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin r))),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin m))), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let dCol : Euc r := WithLp.toLp 2 fun i : Fin r ↦ D i j
  have hdCol : ∑ i : Fin r, (D i j) ^ 2 = ‖dCol‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [dCol, Real.norm_eq_abs, sq_abs]
  have hAdCol : ∑ i : Fin m, ((A * D) i j) ^ 2 = ‖A.toEuclideanLin dCol‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((A * D) i j) ^ 2 = ‖(A *ᵥ dCol.ofLp) i‖ ^ 2
    simp [dCol, Matrix.mul_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  rw [hdCol, hAdCol, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (Matrix.singularValue_nonneg _ _) (norm_nonneg _))
    (Matrix.singularValue_min_mul_norm_le_norm_apply hr A dCol) 2
private lemma exists_mul_eq_of_singularValue_pos {n p k : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin p) ℝ} (hA : 0 < A.singularValue (n - 1))
    (B : Matrix (Fin n) (Fin k) ℝ) : ∃ C : Matrix (Fin p) (Fin k) ℝ, A * C = B := by
  have hlt : n - 1 < A.rank := (Matrix.singularValue_pos_iff A (n - 1)).mp hA
  have hle : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) ≤ Module.finrank ℝ (Euc n) :=
    Submodule.finrank_le _
  have hfin_n : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  have htop : LinearMap.range A.toEuclideanLin = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [Matrix.rank_eq_finrank_range_toEuclideanLin] at hlt; omega)
  have hcol : ∀ j : Fin k, ∃ c : Euc p,
      A.toEuclideanLin c = WithLp.toLp 2 (fun i : Fin n ↦ B i j) :=
    fun _ ↦ LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)
  refine ⟨Matrix.of fun r j ↦ (Classical.choose (hcol j)).ofLp r, ?_⟩
  ext i j; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
    congrArg (fun v : Euc n ↦ v.ofLp i) (Classical.choose_spec (hcol j))
private lemma hasLipschitzGrad_dnnMseLoss {n dOut : ℕ} (Y : Matrix (Fin n) (Fin dOut) ℝ) :
    TauCeti.HasLipschitzGrad 1 (dnnMseLoss Y) (gradient (dnnMseLoss Y)) ∧
      IsGLB (Set.range (dnnMseLoss Y)) 0 := by
  let yVec := vecMatrixEquiv n dOut Y
  have hfd : ∀ s : Euc (n * dOut), HasFDerivAt (dnnMseLoss Y) (innerSL ℝ (s - yVec)) s := fun s ↦ by
    have hhalf := (TauCeti.hasLipschitzGrad_half_norm_sq (E := Euc (n * dOut))).hasFDerivAt
      (s - yVec)
    refine (hhalf.comp s ((hasFDerivAt_id s).sub_const yVec)).congr_fderiv ?_; ext v; simp
  have hgrad : ∀ s : Euc (n * dOut), gradient (dnnMseLoss Y) s = s - yVec := fun s ↦ by
    simpa [grad₁_def] using (grad₁_eq_of_hasFDerivAt
      (f := fun q : Euc (n * dOut) × Euc 0 ↦ dnnMseLoss Y q.1) (u := 0) (hfd s))
  refine ⟨TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, fun s ↦ hgrad s ▸ hfd s, fun s₁ s₂ ↦ ?_⟩,
    ⟨fun _ ⟨s, hs⟩ ↦ hs ▸ by rw [dnnMseLoss_def]; positivity,
     fun b hb ↦ by simpa [dnnMseLoss_def, yVec] using hb ⟨yVec, rfl⟩⟩⟩
  rw [hgrad s₁, hgrad s₂, sub_sub_sub_cancel_right, one_mul]

section DnnObjective
variable {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ}
  (X : Matrix (Fin n) (Fin (dims 0)) ℝ) (Y : Matrix (Fin n) (Fin dOut) ℝ)

/-- Partitioned network output map `h(x, u) = vec(F_{Λ}(W(u), WOut(x)))`. -/
noncomputable def dnnMap
    (p : Euc (dims (Fin.last L) * dOut) × Euc (hiddenWeightsDim dims)) : Euc (n * dOut) :=
  vecMatrixEquiv n dOut (Matrix.reluNetOutput X ((hiddenWeightsEquiv dims).symm p.2)
    ((vecMatrixEquiv (dims (Fin.last L)) dOut).symm p.1))
theorem dnnMap_def (p : Euc (dims (Fin.last L) * dOut) × Euc (hiddenWeightsDim dims)) :
    dnnMap X p = vecMatrixEquiv n dOut (Matrix.reluNetOutput X ((hiddenWeightsEquiv dims).symm p.2)
      ((vecMatrixEquiv (dims (Fin.last L)) dOut).symm p.1)) := rfl

/-- Mean-squared Frobenius training loss `‖reluNetOutput X W WOut - Y‖² / 2` of an `(L + 1)`-layer
ReLU neural network with `L` hidden rectified layers and linear output layer `WOut`. -/
noncomputable def dnnLoss (W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (WOut : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ) : ℝ :=
  ‖Matrix.reluNetOutput X W WOut - Y‖ ^ 2 / 2
theorem dnnLoss_def (W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (WOut : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ) :
    dnnLoss X Y W WOut = ‖Matrix.reluNetOutput X W WOut - Y‖ ^ 2 / 2 := rfl

/-- Partitioned deep ReLU network training objective `f(x, u) = dnnMseLoss Y (dnnMap X (x, u))`. -/
noncomputable def dnnObj (p : Euc (dims (Fin.last L) * dOut) × Euc (hiddenWeightsDim dims)) : ℝ :=
  dnnMseLoss Y (dnnMap X p)
theorem dnnObj_def (p : Euc (dims (Fin.last L) * dOut) × Euc (hiddenWeightsDim dims)) :
    dnnObj X Y p = dnnMseLoss Y (dnnMap X p) := rfl

/-- Equivalence between `dnnObj` and the matrix Frobenius loss `dnnLoss`. -/
theorem dnnObj_eq_dnnLoss (x : Euc (dims (Fin.last L) * dOut)) (u : Euc (hiddenWeightsDim dims)) :
    dnnObj X Y (x, u) = dnnLoss X Y ((hiddenWeightsEquiv dims).symm u)
      ((vecMatrixEquiv (dims (Fin.last L)) dOut).symm x) := by
  rw [dnnObj_def, dnnMseLoss_def, dnnMap_def, ← map_sub, norm_vecMatrixEquiv, dnnLoss_def]
@[simp, grind =] theorem dnnObj_vecMatrixEquiv_hiddenWeightsEquiv
    (W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (WOut : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ) :
    dnnObj X Y (vecMatrixEquiv (dims (Fin.last L)) dOut WOut, hiddenWeightsEquiv dims W) =
      dnnLoss X Y W WOut := by
  rw [dnnObj_eq_dnnLoss, LinearIsometryEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- Exact partial Euclidean gradient `∇₁f(x, u) = vec(F(u)ᵀ (F(u) WOut(x) - Y))` of `dnnObj`. -/
theorem grad₁_dnnObj (x : Euc (dims (Fin.last L) * dOut)) (u : Euc (hiddenWeightsDim dims)) :
    grad₁ (dnnObj X Y) x u = vecMatrixEquiv (dims (Fin.last L)) dOut
      ((Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u))ᵀ *
        (Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) *
          (vecMatrixEquiv (dims (Fin.last L)) dOut).symm x - Y)) := by
  have h := (grad₁_and_taylor_affine_dnn X Y 0 1 (dnnObj X Y)
    fun x' u' ↦ by rw [dnnObj_def, dnnMap_def, zero_add, Matrix.one_mul]).2.1 x u
  simpa [Matrix.transpose_one, Matrix.one_mul, zero_add] using h
end DnnObjective

/-! ### 2. Width-general feature singular-value persistence and optimization properties -/

/-- Strict positivity of `(Matrix.reluFeatureLayer X W₀).singularValue (n - 1)` entails
`1 ≤ n`, `n ≤ dims (Fin.last L)`, and `0 < ‖X‖`. -/
theorem pos_and_le_width_of_singularValue_reluFeatureLayer_pos {L n : ℕ} {dims : Fin (L + 1) → ℕ}
    {X : Matrix (Fin n) (Fin (dims 0)) ℝ}
    {W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ}
    (hα₀ : 0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)) :
    1 ≤ n ∧ n ≤ dims (Fin.last L) ∧ 0 < ‖X‖ := by
  let F₀ := Matrix.reluFeatureLayer X W₀
  have hlt : n - 1 < F₀.rank := (Matrix.singularValue_pos_iff F₀ (n - 1)).mp hα₀
  have hr_n : F₀.rank ≤ n := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
  have hr_p : F₀.rank ≤ dims (Fin.last L) := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact (LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace_fin
  have hX : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) fun h0 ↦ hα₀.ne' <| by
    have hF0 : F₀ = 0 := by
      dsimp [F₀]; rw [norm_eq_zero.mp h0.symm, Matrix.reluFeatureLayer_zero_left]
    dsimp [F₀] at hF0; rw [hF0, Matrix.singularValue_zero]
  exact ⟨by omega, by omega, hX⟩

private noncomputable abbrev hiddenRadiusBound {L n : ℕ} {dims : Fin (L + 1) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ)
    (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (lam : Fin L → ℝ) (lamMin : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lamMin / 2 * min 1 ((Matrix.reluFeatureLayer X W₀).singularValue (n - 1) /
    (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l)))

section FeatureBall
variable {L n : ℕ} {dims : Fin (L + 1) → ℕ} {X : Matrix (Fin n) (Fin (dims 0)) ℝ}
  {W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ}
  {lam : Fin L → ℝ} {lamMin : ℝ} {Ru : ℝ≥0∞}

private lemma spectralNorm_hidden_le_of_mem_paramBall (hlamMin : 0 < lamMin)
    (hlam : ∀ l, lamMin ≤ lam l) (hW₀ : ∀ l, (W₀ l).spectralNorm ≤ lam l / 2)
    (hα₀ : 0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1))
    (hRu : Ru ≤ hiddenRadiusBound X W₀ lam lamMin)
    {u : Euc (hiddenWeightsDim dims)} (hu : u ∈ paramBall (hiddenWeightsEquiv dims W₀) Ru) :
    (∀ l, ((hiddenWeightsEquiv dims).symm u l).spectralNorm ≤ lam l) ∧
      ‖u - hiddenWeightsEquiv dims W₀‖ ≤ lamMin / 2 *
        ((Matrix.reluFeatureLayer X W₀).singularValue (n - 1) /
          (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l)) := by
  have ⟨_, _, hX_pos⟩ := pos_and_le_width_of_singularValue_reluFeatureLayer_pos hα₀
  have hprod_pos : 0 < ∏ l, lam l := Finset.prod_pos fun l _ ↦ hlamMin.trans_le (hlam l)
  have hsqrt_pos : 0 < Real.sqrt (L + 1 : ℕ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos L))
  set frac := (Matrix.reluFeatureLayer X W₀).singularValue (n - 1) /
    (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l)
  have hru_nn : 0 ≤ lamMin / 2 * min 1 frac :=
    mul_nonneg (by positivity) (le_min zero_le_one (div_pos hα₀ (by positivity)).le)
  have hu_norm : ‖u - hiddenWeightsEquiv dims W₀‖ ≤ lamMin / 2 * min 1 frac :=
    (mem_paramBall_ofReal_iff hru_nn).mp (paramBall_mono hRu hu)
  refine ⟨fun l ↦ ?_, hu_norm.trans (mul_le_mul_of_nonneg_left (min_le_right 1 frac)
    (by positivity))⟩
  have hu_l : ‖u - hiddenWeightsEquiv dims W₀‖ ≤ lam l / 2 :=
    (hu_norm.trans (mul_le_mul_of_nonneg_left (min_le_left 1 frac) (by positivity))).trans
      (by linarith [hlam l])
  have hsplit : (hiddenWeightsEquiv dims).symm u l = W₀ l +
      ((hiddenWeightsEquiv dims).symm u l -
        (hiddenWeightsEquiv dims).symm (hiddenWeightsEquiv dims W₀) l) := by
    rw [LinearEquiv.symm_apply_apply]; abel
  rw [hsplit]; exact (Matrix.spectralNorm_add_le _ _).trans <|
    (add_le_add (hW₀ l) (spectralNorm_symm_hiddenWeightsEquiv_sub_le dims u _ l)).trans
      (by linarith)

private lemma frobenius_norm_reluFeatureLayer_sub_le_of_mem_paramBall (hlamMin : 0 < lamMin)
    (hlam : ∀ l, lamMin ≤ lam l) (hW₀ : ∀ l, (W₀ l).spectralNorm ≤ lam l / 2)
    (hα₀ : 0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1))
    (hRu : Ru ≤ hiddenRadiusBound X W₀ lam lamMin) {u v : Euc (hiddenWeightsDim dims)}
    (hu : u ∈ paramBall (hiddenWeightsEquiv dims W₀) Ru)
    (hv : v ∈ paramBall (hiddenWeightsEquiv dims W₀) Ru) :
    ‖Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) -
        Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm v)‖ ≤
      (Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin) * ‖u - v‖ := by
  have hWu := (spectralNorm_hidden_le_of_mem_paramBall hlamMin hlam hW₀ hα₀ hRu hu).1
  have hWv := (spectralNorm_hidden_le_of_mem_paramBall hlamMin hlam hW₀ hα₀ hRu hv).1
  have hlam_pos : ∀ l, 0 < lam l := fun l ↦ hlamMin.trans_le (hlam l)
  have hpert := Matrix.frobenius_norm_reluFeatureLayer_sub_le X hlam_pos hWu hWv
  have hsum : ∑ l : Fin L, (lam l)⁻¹ *
        ((hiddenWeightsEquiv dims).symm u l - (hiddenWeightsEquiv dims).symm v l).spectralNorm ≤
      lamMin⁻¹ * (Real.sqrt (L + 1 : ℕ) * ‖u - v‖) :=
    (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (inv_anti₀ hlamMin (hlam l))
      (Matrix.spectralNorm_nonneg _)).trans <| (Finset.mul_sum _ _ _).symm.le.trans <|
        mul_le_mul_of_nonneg_left
          (sum_spectralNorm_symm_hiddenWeightsEquiv_sub_le_sqrt_succ dims u v)
          (inv_nonneg.mpr hlamMin.le)
  have hprod_nn : 0 ≤ ‖X‖ * ∏ l, lam l :=
    mul_nonneg (norm_nonneg X) (Finset.prod_nonneg fun l _ ↦ (hlam_pos l).le)
  exact hpert.trans ((mul_le_mul_of_nonneg_left hsum hprod_nn).trans_eq (by ring))
private lemma frobenius_norm_feature_sub_init_le_quarter (hlamMin : 0 < lamMin)
    (hlam : ∀ l, lamMin ≤ lam l) (hW₀ : ∀ l, (W₀ l).spectralNorm ≤ lam l / 2)
    (hα₀ : 0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1))
    (hRu : Ru ≤ hiddenRadiusBound X W₀ lam lamMin)
    {u : Euc (hiddenWeightsDim dims)} (hu : u ∈ paramBall (hiddenWeightsEquiv dims W₀) Ru) :
    ‖Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) -
        Matrix.reluFeatureLayer X W₀‖ ≤
      (Matrix.reluFeatureLayer X W₀).singularValue (n - 1) / 4 := by
  have ⟨_, _, hX_pos⟩ := pos_and_le_width_of_singularValue_reluFeatureLayer_pos hα₀
  have hprod_pos : 0 < ∏ l, lam l := Finset.prod_pos fun l _ ↦ hlamMin.trans_le (hlam l)
  have hsqrt_pos : 0 < Real.sqrt (L + 1 : ℕ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos L))
  have hlip := frobenius_norm_reluFeatureLayer_sub_le_of_mem_paramBall hlamMin hlam hW₀ hα₀ hRu hu
    (center_mem_paramBall (hiddenWeightsEquiv dims W₀) Ru)
  rw [LinearEquiv.symm_apply_apply] at hlip
  have hu_rad := (spectralNorm_hidden_le_of_mem_paramBall hlamMin hlam hW₀ hα₀ hRu hu).2
  refine hlip.trans ((mul_le_mul_of_nonneg_left hu_rad (by positivity)).trans_eq ?_)
  have := hlamMin.ne'; have := hsqrt_pos.ne'; have := hX_pos.ne'; have := hprod_pos.ne'
  field_simp; ring
end FeatureBall
private lemma frobenius_norm_grad_matrix_sub_le {n p dOut : ℕ}
    (Fu Fv : Matrix (Fin n) (Fin p) ℝ) (WOut : Matrix (Fin p) (Fin dOut) ℝ)
    (Y : Matrix (Fin n) (Fin dOut) ℝ) {bF lamOut : ℝ} (hbF : 0 ≤ bF)
    (hFu : ‖Fu‖ ≤ bF) (hFv : ‖Fv‖ ≤ bF) (hWOut : WOut.spectralNorm ≤ lamOut) :
    ‖Fuᵀ * (Fu * WOut - Y) - Fvᵀ * (Fv * WOut - Y)‖ ≤ (2 * bF * lamOut + ‖Y‖) * ‖Fu - Fv‖ := by
  have hdecomp : Fuᵀ * (Fu * WOut - Y) - Fvᵀ * (Fv * WOut - Y) =
      (Fuᵀ * (Fu - Fv) + (Fu - Fv)ᵀ * Fv) * WOut - (Fu - Fv)ᵀ * Y := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.transpose_sub,
      Matrix.mul_assoc]; abel
  have ha : ‖Fuᵀ * (Fu - Fv)‖ ≤ bF * ‖Fu - Fv‖ :=
    (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans <|
      mul_le_mul_of_nonneg_right ((Matrix.spectralNorm_transpose Fu).le.trans
        ((Matrix.spectralNorm_le_frobenius_norm Fu).trans hFu)) (norm_nonneg _)
  have hb : ‖(Fu - Fv)ᵀ * Fv‖ ≤ bF * ‖Fu - Fv‖ := by
    refine (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _).trans ?_
    rw [Matrix.frobenius_norm_transpose]
    exact (mul_le_mul_of_nonneg_left ((Matrix.spectralNorm_le_frobenius_norm Fv).trans hFv)
      (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hsum : ‖Fuᵀ * (Fu - Fv) + (Fu - Fv)ᵀ * Fv‖ ≤ 2 * bF * ‖Fu - Fv‖ :=
    (norm_add_le _ _).trans (by linarith)
  have hterm1 : ‖(Fuᵀ * (Fu - Fv) + (Fu - Fv)ᵀ * Fv) * WOut‖ ≤ 2 * bF * lamOut * ‖Fu - Fv‖ :=
    (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _).trans
      ((mul_le_mul hsum hWOut (Matrix.spectralNorm_nonneg _) (by positivity)).trans_eq (by ring))
  have hterm2 : ‖(Fu - Fv)ᵀ * Y‖ ≤ ‖Y‖ * ‖Fu - Fv‖ := by
    refine (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans ?_
    rw [Matrix.spectralNorm_transpose]
    exact (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm _)
      (norm_nonneg Y)).trans_eq (mul_comm _ _)
  rw [hdecomp]; exact (norm_sub_le _ _).trans (by linarith)

/-- Feature singular-value persistence `σ_{n-1}(F(u)) ≥ 3 / 4 * α₀` across `paramBall u₀ Ru`. -/
theorem dnn_singularValue_feature_ge {L n : ℕ} {dims : Fin (L + 1) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ)
    (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    {lam : Fin L → ℝ} {lamMin : ℝ} {Ru : ℝ≥0∞} (hlamMin : 0 < lamMin) (hlam : ∀ l, lamMin ≤ lam l)
    (hW₀ : ∀ l, (W₀ l).spectralNorm ≤ lam l / 2)
    (hα₀ : 0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1))
    (hRu : Ru ≤ ENNReal.ofReal (lamMin / 2 * min 1
      ((Matrix.reluFeatureLayer X W₀).singularValue (n - 1) /
        (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l))))
    {u : Euc (hiddenWeightsDim dims)} (hu : u ∈ paramBall (hiddenWeightsEquiv dims W₀) Ru) :
    3 / 4 * (Matrix.reluFeatureLayer X W₀).singularValue (n - 1) ≤
      (Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u)).singularValue (n - 1) := by
  have hdiff := frobenius_norm_feature_sub_init_le_quarter hlamMin hlam hW₀ hα₀ hRu hu
  have hweyl := Matrix.abs_singularValue_sub_le_frobenius_norm
    (Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u))
    (Matrix.reluFeatureLayer X W₀) (n - 1)
  linarith [(abs_le.mp (hweyl.trans hdiff)).1]
private lemma affine_dnn_smooth_lipschitz_universal {L n r dOut : ℕ} {dims : Fin (L + 1) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ) (Y : Matrix (Fin n) (Fin dOut) ℝ)
    (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (B₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ)
    (U : Matrix (Fin (dims (Fin.last L))) (Fin r) ℝ) (hU : U.spectralNorm ≤ 1)
    (h : Euc (r * dOut) × Euc (hiddenWeightsDim dims) → Euc (n * dOut))
    (f : Euc (r * dOut) × Euc (hiddenWeightsDim dims) → ℝ)
    (hh : ∀ x u, h (x, u) = vecMatrixEquiv n dOut (Matrix.reluNetOutput X
      ((hiddenWeightsEquiv dims).symm u) (B₀ + U * (vecMatrixEquiv r dOut).symm x)))
    (hf : ∀ x u, f (x, u) = dnnMseLoss Y (h (x, u)))
    {x₀ : Euc (r * dOut)} {lam : Fin L → ℝ} {lamMin lamOut : ℝ} {Rx Ru : ℝ≥0∞}
    (hlamMin : 0 < lamMin) (hlamOut : 0 < lamOut) (hlam : ∀ l, lamMin ≤ lam l)
    (hW₀ : ∀ l, (W₀ l).spectralNorm ≤ lam l / 2)
    (hα₀ : 0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1))
    (hRu : Ru ≤ hiddenRadiusBound X W₀ lam lamMin)
    (hWOut_ball : ∀ {x}, x ∈ paramBall x₀ Rx →
      (B₀ + U * (vecMatrixEquiv r dOut).symm x).spectralNorm ≤ lamOut)
    (hsv_pos : ∀ {u}, u ∈ paramBall (hiddenWeightsEquiv dims W₀) Ru → 0 <
      (Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) * U).singularValue (n - 1)) :
    let u₀ := hiddenWeightsEquiv dims W₀
    (∀ u x y, f (y, u) = f (x, u) + ⟪grad₁ f x u, y - x⟫_ℝ +
      ‖(Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) * U) *
        (vecMatrixEquiv r dOut).symm (y - x)‖ ^ 2 / 2) ∧
      IsPartialSmooth f u₀ Ru (‖X‖ ^ 2 * (∏ l, lam l) ^ 2) ∧
      IsLossSmoothMatch f (dnnMseLoss Y) h 1 0 ∧
      IsSecondLipschitz h x₀ Rx u₀ Ru
        (Real.sqrt (L + 1 : ℕ) * ‖X‖ * ((∏ l, lam l) * lamOut) / lamMin) ∧
      IsFirstGradSecondLipschitz f x₀ Rx u₀ Ru ((2 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖) *
        (Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin)) ∧
      HasUniversalPartialMin f u₀ Ru 0 := by
  intro u₀
  have ⟨hn1, _, _⟩ := pos_and_le_width_of_singularValue_reluFeatureLayer_pos hα₀
  have hprod_nn : 0 ≤ ∏ l, lam l := Finset.prod_nonneg fun l _ ↦ (hlamMin.trans_le (hlam l)).le
  obtain ⟨hf_val, hg₁, hquad⟩ := grad₁_and_taylor_affine_dnn X Y B₀ U f fun x u ↦ by rw [hf, hh]
  have hSmooth : IsPartialSmooth f u₀ Ru (‖X‖ ^ 2 * (∏ l, lam l) ^ 2) := by
    refine isPartialSmooth_iff.mpr ⟨by positivity, fun u hu x y ↦ ?_⟩
    set Fu := Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u)
    have hFu := Matrix.frobenius_norm_reluFeatureLayer_le_of_spectralNorm_le X
      (spectralNorm_hidden_le_of_mem_paramBall hlamMin hlam hW₀ hα₀ hRu hu).1
    have hFUspec : (Fu * U).spectralNorm ≤ ‖X‖ * ∏ l, lam l :=
      (Matrix.spectralNorm_mul_le _ _).trans <|
        ((mul_le_mul (Matrix.spectralNorm_le_frobenius_norm Fu) hU
          (Matrix.spectralNorm_nonneg _) (norm_nonneg Fu)).trans_eq (mul_one _)).trans hFu
    have hle : ‖(Fu * U) * (vecMatrixEquiv r dOut).symm (y - x)‖ ≤
        (‖X‖ * ∏ l, lam l) * ‖y - x‖ := by
      refine (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans ?_
      rw [(vecMatrixEquiv r dOut).symm.norm_map]
      exact mul_le_mul_of_nonneg_right hFUspec (norm_nonneg _)
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
      (show ((‖X‖ * ∏ l, lam l) * ‖y - x‖) ^ 2 = (‖X‖ ^ 2 * (∏ l, lam l) ^ 2) * ‖y - x‖ ^ 2 by ring)
    rw [hquad u x y]; linarith
  have hUniv : HasUniversalPartialMin f u₀ Ru 0 :=
    hasUniversalPartialMin_of_eq_fStar (fun x u ↦ by rw [hf_val x u]; positivity) fun u hu ↦ by
      obtain ⟨C, hC⟩ := exists_mul_eq_of_singularValue_pos hn1 (hsv_pos hu)
        (Y - Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) * B₀)
      refine ⟨vecMatrixEquiv r dOut C, ?_⟩
      rw [hf_val, LinearIsometryEquiv.symm_apply_apply, hC, sub_self, norm_zero, sq, zero_mul,
        zero_div]
  have hMse := hasLipschitzGrad_dnnMseLoss Y
  have hLoss : IsLossSmoothMatch f (dnnMseLoss Y) h 1 0 :=
    isLossSmoothMatch_iff.mpr ⟨hf, hMse.1, hMse.2, hUniv.1⟩
  have hLip1 : IsSecondLipschitz h x₀ Rx u₀ Ru
      (Real.sqrt (L + 1 : ℕ) * ‖X‖ * ((∏ l, lam l) * lamOut) / lamMin) := by
    refine isSecondLipschitz_iff.mpr ⟨by positivity, fun x hx u hu v hv ↦ ?_⟩
    rw [hh x u, hh x v, ← map_sub, norm_vecMatrixEquiv, Matrix.reluNetOutput_def,
      Matrix.reluNetOutput_def, ← Matrix.sub_mul]
    have hF := frobenius_norm_reluFeatureLayer_sub_le_of_mem_paramBall hlamMin hlam hW₀ hα₀ hRu
      hu hv
    exact (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _).trans
      ((mul_le_mul hF (hWOut_ball hx) (Matrix.spectralNorm_nonneg _) (by positivity)).trans_eq
        (by ring))
  have hLip2 : IsFirstGradSecondLipschitz f x₀ Rx u₀ Ru
      ((2 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖) *
        (Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin)) := by
    refine isFirstGradSecondLipschitz_iff.mpr ⟨by positivity, fun x hx u hu v hv ↦ ?_⟩
    rw [hg₁ x u, hg₁ x v, ← map_sub, norm_vecMatrixEquiv, ← Matrix.mul_sub]
    have hUt : ∀ M : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ, ‖Uᵀ * M‖ ≤ ‖M‖ := fun M ↦
      (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans <|
        (mul_le_mul_of_nonneg_right ((Matrix.spectralNorm_transpose U).le.trans hU)
          (norm_nonneg _)).trans_eq (one_mul _)
    have hFu := Matrix.frobenius_norm_reluFeatureLayer_le_of_spectralNorm_le X
      (spectralNorm_hidden_le_of_mem_paramBall hlamMin hlam hW₀ hα₀ hRu hu).1
    have hFv := Matrix.frobenius_norm_reluFeatureLayer_le_of_spectralNorm_le X
      (spectralNorm_hidden_le_of_mem_paramBall hlamMin hlam hW₀ hα₀ hRu hv).1
    have hg := frobenius_norm_grad_matrix_sub_le _ _ _ Y (mul_nonneg (norm_nonneg X) hprod_nn)
      hFu hFv (hWOut_ball hx)
    have hF := frobenius_norm_reluFeatureLayer_sub_le_of_mem_paramBall hlamMin hlam hW₀ hα₀ hRu
      hu hv
    exact (hUt _).trans (hg.trans ((mul_le_mul_of_nonneg_left hF (by positivity)).trans_eq
      (by ring)))
  exact ⟨hquad, hSmooth, hLoss, hLip1, hLip2, hUniv⟩

private lemma spectralNorm_one_le (m : ℕ) : (1 : Matrix (Fin m) (Fin m) ℝ).spectralNorm ≤ 1 :=
  (Matrix.isOrthonormalCols_one (n := Fin m) (R := ℝ)).spectralNorm_le_one

/-- Width-general optimization properties of `dnnObj X Y` for any `n ≤ dims (Fin.last L)` under
initial feature singular value `α₀ > 0`: partial `L₁`-smoothness, `1`-smooth MSE loss matching,
second-block Lipschitz constants `G₁` and `G₂`, universal partial optimality with `fStar = 0`, and
the Polyak–Łojasiewicz inequality `2 * (α₀ ^ 2 / 2) * f(x, u) ≤ ‖∇₁f(x, u)‖ ^ 2`. -/
theorem dnn_satisfies_smooth_lipschitz_universal {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ) (Y : Matrix (Fin n) (Fin dOut) ℝ)
    (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ)
    {lam : Fin L → ℝ} {lamMin lamOut : ℝ} {Rx Ru : ℝ≥0∞}
    (hlamMin : 0 < lamMin) (hlamOut : 0 < lamOut) (hlam : ∀ l, lamMin ≤ lam l)
    (hW₀ : ∀ l, (W₀ l).spectralNorm ≤ lam l / 2) (hWOut₀ : WOut₀.spectralNorm ≤ lamOut / 2)
    (hα₀ : 0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1))
    (hRx : Rx ≤ ENNReal.ofReal (lamOut / 2))
    (hRu : Ru ≤ ENNReal.ofReal (lamMin / 2 * min 1
      ((Matrix.reluFeatureLayer X W₀).singularValue (n - 1) /
        (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l)))) :
    let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)
    let x₀ := vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀; let u₀ := hiddenWeightsEquiv dims W₀
    IsPartialSmooth (dnnObj X Y) u₀ Ru (‖X‖ ^ 2 * (∏ l, lam l) ^ 2) ∧
      IsLossSmoothMatch (dnnObj X Y) (dnnMseLoss Y) (dnnMap X) 1 0 ∧
      IsSecondLipschitz (dnnMap X) x₀ Rx u₀ Ru
        (Real.sqrt (L + 1 : ℕ) * ‖X‖ * ((∏ l, lam l) * lamOut) / lamMin) ∧
      IsFirstGradSecondLipschitz (dnnObj X Y) x₀ Rx u₀ Ru
        ((2 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖) *
          (Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin)) ∧
      HasUniversalPartialMin (dnnObj X Y) u₀ Ru 0 ∧
      (∀ x, ∀ u ∈ paramBall u₀ Ru,
        2 * (α₀ ^ 2 / 2) * dnnObj X Y (x, u) ≤ ‖grad₁ (dnnObj X Y) x u‖ ^ 2) := by
  intro α₀ x₀ u₀
  have ⟨hn1, _, _⟩ := pos_and_le_width_of_singularValue_reluFeatureLayer_pos hα₀
  have hWOut_ball : ∀ {x}, x ∈ paramBall x₀ Rx →
      (0 + (1 : Matrix (Fin (dims (Fin.last L))) (Fin (dims (Fin.last L))) ℝ) *
        (vecMatrixEquiv (dims (Fin.last L)) dOut).symm x).spectralNorm ≤ lamOut := fun {x} hx ↦ by
    rw [zero_add, Matrix.one_mul]
    have hx_le : ‖x - x₀‖ ≤ lamOut / 2 :=
      (mem_paramBall_ofReal_iff (by positivity)).mp (paramBall_mono hRx hx)
    have hsp : (vecMatrixEquiv (dims (Fin.last L)) dOut).symm x = WOut₀ +
        ((vecMatrixEquiv (dims (Fin.last L)) dOut).symm x -
          (vecMatrixEquiv (dims (Fin.last L)) dOut).symm x₀) := by
      dsimp [x₀]; rw [LinearIsometryEquiv.symm_apply_apply]; abel
    rw [hsp]; exact (Matrix.spectralNorm_add_le _ _).trans <|
      (add_le_add hWOut₀ (spectralNorm_symm_vecMatrixEquiv_sub_le _ _ x x₀)).trans (by linarith)
  obtain ⟨_, hSmooth, hLoss, hLip1, hLip2, hUniv⟩ :=
    affine_dnn_smooth_lipschitz_universal X Y W₀ 0 1 (spectralNorm_one_le _)
      (dnnMap X) (dnnObj X Y) (fun _ _ ↦ by rw [dnnMap_def, zero_add, Matrix.one_mul])
      (fun _ _ ↦ rfl) hlamMin hlamOut hlam hW₀ hα₀ hRu hWOut_ball fun {u} hu ↦ by
        rw [Matrix.mul_one]
        exact lt_of_lt_of_le (by positivity)
          (dnn_singularValue_feature_ge X W₀ hlamMin hlam hW₀ hα₀ hRu hu)
  refine ⟨hSmooth, hLoss, hLip1, hLip2, hUniv, fun x u hu ↦ ?_⟩
  set Fu := Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u)
  set R := Fu * (vecMatrixEquiv (dims (Fin.last L)) dOut).symm x - Y
  have hsv : 3 / 4 * α₀ ≤ Fuᵀ.singularValue (n - 1) := by
    rw [Matrix.singularValue_transpose]
    exact dnn_singularValue_feature_ge X W₀ hlamMin hlam hW₀ hα₀ hRu hu
  have hsq_sv : α₀ ^ 2 / 2 ≤ Fuᵀ.singularValue (n - 1) ^ 2 := by nlinarith [hα₀]
  have hlow := singularValue_min_sq_mul_frobenius_norm_sq_le hn1 Fuᵀ R
  have hobj : dnnObj X Y (x, u) = ‖R‖ ^ 2 / 2 := by
    rw [dnnObj_eq_dnnLoss, dnnLoss_def, Matrix.reluNetOutput_def]
  rw [hobj, grad₁_dnnObj, norm_vecMatrixEquiv]
  calc 2 * (α₀ ^ 2 / 2) * (‖R‖ ^ 2 / 2) = (α₀ ^ 2 / 2) * ‖R‖ ^ 2 := by ring
    _ ≤ Fuᵀ.singularValue (n - 1) ^ 2 * ‖R‖ ^ 2 := mul_le_mul_of_nonneg_right hsq_sv (sq_nonneg _)
    _ ≤ ‖Fuᵀ * R‖ ^ 2 := hlow

/-! ### 3. Statement-discrepancy counterexamples -/

private def mat1 (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
private lemma norm_mat1_eq_abs (c : ℝ) : ‖mat1 c‖ = |c| :=
  (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp <| by
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_one, sq_abs]; rfl
private lemma mat1_sub (a b : ℝ) : mat1 a - mat1 b = mat1 (a - b) := by
  ext i j; fin_cases i; fin_cases j; rfl
private lemma mat1_mul (a b : ℝ) : mat1 a * mat1 b = mat1 (a * b) := by
  ext i j; fin_cases i; fin_cases j; simp [mat1, Matrix.mul_apply]
private lemma mat1_transpose (a : ℝ) : (mat1 a)ᵀ = mat1 a := by
  ext i j; fin_cases i; fin_cases j; rfl
private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 :=
  (sq_lt_sq₀ (Real.sqrt_nonneg 2) zero_le_two).mp (by rw [Real.sq_sqrt zero_le_two]; norm_num)

/-- Concrete wide-layer (`L = 1, n = 1, dims = ![1, 2], dOut = 1`, so `dims (Fin.last 1) = 2 > n`)
ReLU network satisfying all initialization and positive singular-value hypotheses while failing
`IsPartialStronglyConvex (dnnObj X Y) u₀ Ru μ` for every `μ : ℝ`. -/
theorem errata_lem8_wide_not_partialStronglyConvex :
    let dims : Fin 2 → ℕ := ![1, 2]
    let X : Matrix (Fin 1) (Fin (dims 0)) ℝ := Matrix.of fun _ _ ↦ 1
    let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let W₀ : (l : Fin 1) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ :=
      fun _ ↦ Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else 0
    let WOut₀ : Matrix (Fin (dims (Fin.last 1))) (Fin 1) ℝ := 0
    let lam : Fin 1 → ℝ := fun _ ↦ 2; let lamMin : ℝ := 2; let lamOut : ℝ := 2
    let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue 0
    let Ru := ENNReal.ofReal (lamMin / 2 * min 1
      (α₀ / (2 * Real.sqrt (1 + 1 : ℕ) * ‖X‖ * ∏ l, lam l)))
    0 < lamMin ∧ 0 < lamOut ∧ (∀ l, lamMin ≤ lam l) ∧ (∀ l, (W₀ l).spectralNorm ≤ lam l / 2) ∧
      WOut₀.spectralNorm ≤ lamOut / 2 ∧ 0 < α₀ ∧ 0 < Ru ∧
      ∀ μ : ℝ, ¬ IsPartialStronglyConvex (dnnObj X Y) (hiddenWeightsEquiv dims W₀) Ru μ := by
  intro dims X Y W₀ WOut₀ lam lamMin lamOut α₀ Ru
  let M0 : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else 0
  have hX_norm : ‖X‖ = 1 := by change ‖mat1 1‖ = 1; rw [norm_mat1_eq_abs]; norm_num
  have hW₀_norm : ‖M0‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_two]; norm_num [M0]
  have hF₀ : Matrix.reluFeatureLayer X W₀ = W₀ 0 := by
    rw [Matrix.reluFeatureLayer_succ, Matrix.reluFeatureLayer_zero]
    change (mat1 1 * M0).reluMatrix = M0
    ext i j; fin_cases i; fin_cases j <;> simp [mat1, M0, Matrix.mul_apply]
  have hα₀_eq : α₀ = 1 :=
    (Matrix.singularValue_zero_fin_one_row (Matrix.reluFeatureLayer X W₀)).trans
      (by rw [hF₀]; exact hW₀_norm)
  have hW₀_spec : ∀ l : Fin 1, (W₀ l).spectralNorm ≤ lam l / 2 := fun l ↦ by
    rw [Subsingleton.elim l 0]; exact (Matrix.spectralNorm_le_frobenius_norm _).trans
      (by change ‖M0‖ ≤ lam 0 / 2; rw [hW₀_norm]; norm_num [lam])
  have hRu_pos : 0 < Ru := by
    dsimp [Ru]; rw [ENNReal.ofReal_pos, hα₀_eq, hX_norm, Fin.prod_univ_one]
    have : 0 < Real.sqrt (1 + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
    exact mul_pos (by norm_num [lamMin]) (lt_min zero_lt_one (div_pos zero_lt_one (by positivity)))
  refine ⟨by norm_num [lamMin], by norm_num [lamOut], fun _ ↦ le_rfl, hW₀_spec,
    by simp [WOut₀, lamOut], by rw [hα₀_eq]; exact zero_lt_one, hRu_pos, fun μ hStrong ↦ ?_⟩
  have ⟨hμ, hsc⟩ := isPartialStronglyConvex_iff.mp hStrong; set u₀ := hiddenWeightsEquiv dims W₀
  let K0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if (i : ℕ) = 0 then 0 else 1
  let K : Matrix (Fin (dims (Fin.last 1))) (Fin 1) ℝ := K0
  let y : Euc (dims (Fin.last 1) * 1) := vecMatrixEquiv (dims (Fin.last 1)) 1 K
  have hy_norm : ‖y‖ ^ 2 = 1 := by
    dsimp only [y]; rw [norm_vecMatrixEquiv]; change ‖K0‖ ^ 2 = 1
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_one]; norm_num [K0]
  have hFK : Matrix.reluFeatureLayer X W₀ * K = 0 := by
    rw [hF₀]; change M0 * K0 = 0
    ext i j; fin_cases i; fin_cases j; simp [M0, K0, Matrix.mul_apply, Fin.sum_univ_two]
  have hobj_eq : ∀ c : ℝ, dnnObj X Y (c • y, u₀) = dnnObj X Y (0, u₀) := fun c ↦ by
    dsimp only [y]; rw [dnnObj_eq_dnnLoss, dnnObj_eq_dnnLoss, LinearEquiv.symm_apply_apply,
      map_smul, map_zero, LinearIsometryEquiv.symm_apply_apply, dnnLoss_def, dnnLoss_def,
      Matrix.reluNetOutput_def, Matrix.reluNetOutput_def, Matrix.mul_smul, hFK, smul_zero,
      Matrix.mul_zero]
  have h1 := hsc u₀ (center_mem_paramBall u₀ Ru) 0 y
  have h2 := hsc u₀ (center_mem_paramBall u₀ Ru) 0 (-y)
  have hy1 : dnnObj X Y (y, u₀) = dnnObj X Y (0, u₀) := by simpa using hobj_eq 1
  have hy2 : dnnObj X Y (-y, u₀) = dnnObj X Y (0, u₀) := by simpa using hobj_eq (-1)
  rw [sub_zero, hy1, hy_norm] at h1; rw [sub_zero, inner_neg_right, norm_neg, hy2, hy_norm] at h2
  linarith
private lemma one_by_one_setup :
    let dims : Fin 2 → ℕ := ![1, 1]; let lam : Fin 1 → ℝ := fun _ ↦ 2
    let X : Matrix (Fin 1) (Fin (dims 0)) ℝ := Matrix.of fun _ _ ↦ 1
    let W₀ : (l : Fin 1) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ 1
    let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue 0
    let ru : ℝ := (2 : ℝ) / 2 * min 1 (α₀ / (2 * Real.sqrt (1 + 1 : ℕ) * ‖X‖ * ∏ l, lam l))
    let W1 : (l : Fin 1) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ 1 + ru
    ‖X‖ = 1 ∧ 0 < α₀ ∧ (∀ l, (W₀ l).spectralNorm ≤ lam l / 2) ∧ 0 < ru ∧
      ‖hiddenWeightsEquiv dims W1 - hiddenWeightsEquiv dims W₀‖ = ru ∧
      hiddenWeightsEquiv dims W1 ∈ paramBall (hiddenWeightsEquiv dims W₀) (ENNReal.ofReal ru) ∧
      ∀ {c : ℝ}, 0 ≤ c →
        Matrix.reluFeatureLayer X (fun _ ↦ Matrix.of fun _ _ ↦ c) = Matrix.of fun _ _ ↦ c := by
  intro dims lam X W₀ α₀ ru W1
  have hX : ‖X‖ = 1 := by change ‖mat1 1‖ = 1; rw [norm_mat1_eq_abs]; norm_num
  have hW : ‖W₀ 0‖ = 1 := by change ‖mat1 1‖ = 1; rw [norm_mat1_eq_abs]; norm_num
  have hF : ∀ {c : ℝ}, 0 ≤ c →
      Matrix.reluFeatureLayer X (fun _ ↦ Matrix.of fun _ _ ↦ c) = Matrix.of fun _ _ ↦ c :=
    fun {c} hc ↦ by
      rw [Matrix.reluFeatureLayer_succ, Matrix.reluFeatureLayer_zero]
      change (mat1 1 * mat1 c).reluMatrix = mat1 c
      rw [mat1_mul, one_mul]; ext i j; fin_cases i; fin_cases j; simp [mat1, hc]
  have hα₀_eq : α₀ = 1 :=
    (Matrix.singularValue_zero_fin_one_row (Matrix.reluFeatureLayer X W₀)).trans
      (by rw [hF zero_le_one]; exact hW)
  have hW_spec : ∀ l : Fin 1, (W₀ l).spectralNorm ≤ lam l / 2 := fun l ↦ by
    rw [Subsingleton.elim l 0]
    exact (Matrix.spectralNorm_le_frobenius_norm _).trans (by rw [hW]; norm_num [lam])
  have hru_pos : 0 < ru := by
    dsimp [ru, lam]; rw [hα₀_eq, hX, Fin.prod_univ_one]
    have : 0 < Real.sqrt (1 + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
    exact mul_pos (by positivity) (lt_min zero_lt_one (div_pos zero_lt_one (by positivity)))
  have hu_norm : ‖hiddenWeightsEquiv dims W1 - hiddenWeightsEquiv dims W₀‖ = ru :=
    (sq_eq_sq₀ (norm_nonneg _) hru_pos.le).mp <| by
      rw [← map_sub, norm_hiddenWeightsEquiv_sq, Fin.sum_univ_one]
      change ‖mat1 (1 + ru) - mat1 1‖ ^ 2 = ru ^ 2; rw [mat1_sub, norm_mat1_eq_abs, sq_abs]; ring
  exact ⟨hX, by rw [hα₀_eq]; exact zero_lt_one, hW_spec, hru_pos, hu_norm,
    by rw [mem_paramBall_ofReal_iff hru_pos.le, hu_norm], hF⟩

/-- Concrete `1 × 1` network with `lamOut = 4` satisfying all hypotheses of
`dnn_satisfies_assumptions_eq_width` while refuting the `G₁` formula that omits `lamOut`. -/
theorem errata_lem8_missing_lambda_last_G1 :
    let dims : Fin 2 → ℕ := ![1, 1]; let lam : Fin 1 → ℝ := fun _ ↦ 2
    let X : Matrix (Fin 1) (Fin (dims 0)) ℝ := Matrix.of fun _ _ ↦ 1
    let W₀ : (l : Fin 1) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ 1
    let WOut₀ : Matrix (Fin (dims (Fin.last 1))) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let lamMin : ℝ := 2; let lamOut : ℝ := 4
    let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue 0; let Rx := ENNReal.ofReal (lamOut / 2)
    let Ru := ENNReal.ofReal (lamMin / 2 * min 1
      (α₀ / (2 * Real.sqrt (1 + 1 : ℕ) * ‖X‖ * ∏ l, lam l)))
    let x₀ := vecMatrixEquiv (dims (Fin.last 1)) 1 WOut₀; let u₀ := hiddenWeightsEquiv dims W₀
    0 < lamMin ∧ 0 < lamOut ∧ (∀ l, lamMin ≤ lam l) ∧
      (∀ l, (W₀ l).spectralNorm ≤ lam l / 2) ∧ WOut₀.spectralNorm ≤ lamOut / 2 ∧ 0 < α₀ ∧
      ¬ IsSecondLipschitz (dnnMap X) x₀ Rx u₀ Ru
          (Real.sqrt (1 + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin) := by
  intro dims lam X W₀ WOut₀ lamMin lamOut α₀ Rx Ru x₀ u₀
  obtain ⟨hX, hα₀, hW₀_spec, hru_pos, hu_norm, hu_mem, hF⟩ := one_by_one_setup
  have hWOut₀_norm : ‖WOut₀‖ = 2 := by change ‖mat1 2‖ = 2; rw [norm_mat1_eq_abs]; norm_num
  have hWOut₀_spec : WOut₀.spectralNorm ≤ lamOut / 2 :=
    (Matrix.spectralNorm_le_frobenius_norm _).trans (by rw [hWOut₀_norm]; norm_num [lamOut])
  refine ⟨by norm_num [lamMin], by norm_num [lamOut], fun _ ↦ le_rfl, hW₀_spec, hWOut₀_spec, hα₀,
    fun hLip ↦ ?_⟩
  set ru := lamMin / 2 * min 1 (α₀ / (2 * Real.sqrt (1 + 1 : ℕ) * ‖X‖ * ∏ l, lam l))
  let Wx : Matrix (Fin (dims (Fin.last 1))) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 4
  let x := vecMatrixEquiv (dims (Fin.last 1)) 1 Wx
  have hx_mem : x ∈ paramBall x₀ Rx := by
    rw [mem_paramBall_ofReal_iff (by norm_num [lamOut])]; dsimp only [x, x₀]
    rw [← map_sub, norm_vecMatrixEquiv, show ‖Wx - WOut₀‖ = 2 by
      change ‖mat1 4 - mat1 2‖ = 2; rw [mat1_sub, norm_mat1_eq_abs]; norm_num]
    norm_num [lamOut]
  let u := hiddenWeightsEquiv dims (fun _ ↦ Matrix.of fun _ _ ↦ 1 + ru)
  have hineq := (isSecondLipschitz_iff.mp hLip).2 x hx_mem u hu_mem u₀ (center_mem_paramBall u₀ Ru)
  have hmap_diff : ‖dnnMap X (x, u) - dnnMap X (x, u₀)‖ = 4 * ru := by
    rw [dnnMap_def, dnnMap_def, ← map_sub, norm_vecMatrixEquiv]; dsimp only [x, u, u₀]
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply, Matrix.reluNetOutput_def, Matrix.reluNetOutput_def,
      hF (by linarith : 0 ≤ 1 + ru), hF zero_le_one]
    change ‖mat1 (1 + ru) * mat1 4 - mat1 1 * mat1 4‖ = 4 * ru
    rw [mat1_mul, mat1_mul, mat1_sub, norm_mat1_eq_abs,
      show (1 + ru) * 4 - 1 * 4 = 4 * ru by ring, abs_of_nonneg (by positivity)]
  rw [hmap_diff, hu_norm, hX, Fin.prod_univ_one] at hineq
  rw [show Real.sqrt (1 + 1 : ℕ) * 1 * lam 0 / lamMin = Real.sqrt 2 by norm_num [lam, lamMin]]
    at hineq
  nlinarith [sqrt_two_lt_two]

/-- Concrete `1 × 1` network with `lamOut = 1 / 10` and `‖Y‖ = 10` satisfying all hypotheses of
`dnn_satisfies_assumptions_eq_width` while refuting the `G₂` formula that multiplies `(2 ‖X‖
(∏ lam * lamOut) + ‖Y‖)` by `G₁` instead of `√(L + 1) ‖X‖ (∏ lam) / lamMin`. -/
theorem errata_lem8_extra_lambda_last_G2 :
    let dims : Fin 2 → ℕ := ![1, 1]; let lam : Fin 1 → ℝ := fun _ ↦ 2
    let X : Matrix (Fin 1) (Fin (dims 0)) ℝ := Matrix.of fun _ _ ↦ 1
    let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 10
    let W₀ : (l : Fin 1) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ 1
    let WOut₀ : Matrix (Fin (dims (Fin.last 1))) (Fin 1) ℝ := 0
    let lamMin : ℝ := 2; let lamOut : ℝ := 1 / 10
    let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue 0; let Rx := ENNReal.ofReal (lamOut / 2)
    let Ru := ENNReal.ofReal (lamMin / 2 * min 1
      (α₀ / (2 * Real.sqrt (1 + 1 : ℕ) * ‖X‖ * ∏ l, lam l)))
    let x₀ := vecMatrixEquiv (dims (Fin.last 1)) 1 WOut₀; let u₀ := hiddenWeightsEquiv dims W₀
    let G₁ := Real.sqrt (1 + 1 : ℕ) * ‖X‖ * ((∏ l, lam l) * lamOut) / lamMin
    0 < lamMin ∧ 0 < lamOut ∧ (∀ l, lamMin ≤ lam l) ∧
      (∀ l, (W₀ l).spectralNorm ≤ lam l / 2) ∧ WOut₀.spectralNorm ≤ lamOut / 2 ∧ 0 < α₀ ∧
      ¬ IsFirstGradSecondLipschitz (dnnObj X Y) x₀ Rx u₀ Ru
          ((2 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖) * G₁) := by
  intro dims lam X Y W₀ WOut₀ lamMin lamOut α₀ Rx Ru x₀ u₀ G₁
  obtain ⟨hX, hα₀, hW₀_spec, hru_pos, hu_norm, hu_mem, hF⟩ := one_by_one_setup
  have hY : ‖Y‖ = 10 := by change ‖mat1 10‖ = 10; rw [norm_mat1_eq_abs]; norm_num
  refine ⟨by norm_num [lamMin], by norm_num [lamOut], fun _ ↦ le_rfl, hW₀_spec,
    by simp [WOut₀]; norm_num [lamOut], hα₀, fun hLip2 ↦ ?_⟩
  set ru := lamMin / 2 * min 1 (α₀ / (2 * Real.sqrt (1 + 1 : ℕ) * ‖X‖ * ∏ l, lam l))
  let u := hiddenWeightsEquiv dims (fun _ ↦ Matrix.of fun _ _ ↦ 1 + ru)
  have hineq := (isFirstGradSecondLipschitz_iff.mp hLip2).2 x₀ (center_mem_paramBall x₀ Rx)
    u hu_mem u₀ (center_mem_paramBall u₀ Ru)
  have hg_diff : ‖grad₁ (dnnObj X Y) x₀ u - grad₁ (dnnObj X Y) x₀ u₀‖ = 10 * ru := by
    rw [grad₁_dnnObj, grad₁_dnnObj, ← map_sub, norm_vecMatrixEquiv]; dsimp only [x₀, u, u₀]
    rw [LinearIsometryEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]; dsimp only [WOut₀]
    rw [Matrix.mul_zero, Matrix.mul_zero, hF (by linarith : 0 ≤ 1 + ru), hF zero_le_one]
    change ‖(mat1 (1 + ru))ᵀ * (mat1 0 - mat1 10) - (mat1 1)ᵀ * (mat1 0 - mat1 10)‖ = 10 * ru
    rw [mat1_transpose, mat1_transpose, mat1_sub, mat1_mul, mat1_mul, mat1_sub, norm_mat1_eq_abs,
      show (1 + ru) * (0 - 10) - 1 * (0 - 10) = -(10 * ru) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  rw [hg_diff, hu_norm] at hineq
  have hg2_lt : (2 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖) * G₁ < 10 := by
    dsimp only [G₁]; rw [hX, hY, Fin.prod_univ_one, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num]
    norm_num [lam, lamMin, lamOut]; linarith [sqrt_two_lt_two]
  nlinarith

/-! ### 4. Full verification of all six assumptions: exact width and wide-layer subspace -/

/-- At exact width `dims (Fin.last L) = n`, `dnnObj X Y` globally satisfies all six standing
partitioned optimization assumptions with `μ = α₀ ^ 2 / 2`, `L₁ = ‖X‖ ^ 2 * (∏ l, lam l) ^ 2`,
`L₂ = 1`, `fStar = 0`, and sharp Lipschitz constants `G₁`, `G₂`. -/
theorem dnn_satisfies_assumptions_eq_width {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ}
    (hwidth : dims (Fin.last L) = n)
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ) (Y : Matrix (Fin n) (Fin dOut) ℝ)
    (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ)
    {lam : Fin L → ℝ} {lamMin lamOut : ℝ} {Rx Ru : ℝ≥0∞}
    (hlamMin : 0 < lamMin) (hlamOut : 0 < lamOut) (hlam : ∀ l, lamMin ≤ lam l)
    (hW₀ : ∀ l, (W₀ l).spectralNorm ≤ lam l / 2) (hWOut₀ : WOut₀.spectralNorm ≤ lamOut / 2)
    (hα₀ : 0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1))
    (hRx : Rx ≤ ENNReal.ofReal (lamOut / 2))
    (hRu : Ru ≤ ENNReal.ofReal (lamMin / 2 * min 1
      ((Matrix.reluFeatureLayer X W₀).singularValue (n - 1) /
        (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l)))) :
    let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)
    let x₀ := vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀; let u₀ := hiddenWeightsEquiv dims W₀
    IsPartialStronglyConvex (dnnObj X Y) u₀ Ru (α₀ ^ 2 / 2) ∧
      IsPartialSmooth (dnnObj X Y) u₀ Ru (‖X‖ ^ 2 * (∏ l, lam l) ^ 2) ∧
      IsLossSmoothMatch (dnnObj X Y) (dnnMseLoss Y) (dnnMap X) 1 0 ∧
      IsSecondLipschitz (dnnMap X) x₀ Rx u₀ Ru
        (Real.sqrt (L + 1 : ℕ) * ‖X‖ * ((∏ l, lam l) * lamOut) / lamMin) ∧
      IsFirstGradSecondLipschitz (dnnObj X Y) x₀ Rx u₀ Ru
        ((2 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖) *
          (Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin)) ∧
      HasUniversalPartialMin (dnnObj X Y) u₀ Ru 0 := by
  intro α₀ x₀ u₀
  obtain ⟨hSm, hLoss, hLip1, hLip2, hUniv, _⟩ :=
    dnn_satisfies_smooth_lipschitz_universal X Y W₀ WOut₀ hlamMin hlamOut hlam hW₀ hWOut₀
      hα₀ hRx hRu
  have ⟨hn1, _, _⟩ := pos_and_le_width_of_singularValue_reluFeatureLayer_pos hα₀
  have hp1 : 1 ≤ dims (Fin.last L) := hwidth ▸ hn1
  have hquad := (grad₁_and_taylor_affine_dnn X Y 0 1 (dnnObj X Y)
    fun x' u' ↦ by rw [dnnObj_def, dnnMap_def, zero_add, Matrix.one_mul]).2.2
  refine ⟨isPartialStronglyConvex_iff.mpr ⟨by dsimp [α₀]; positivity, fun u hu x y ↦ ?_⟩,
    hSm, hLoss, hLip1, hLip2, hUniv⟩
  set Fu := Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u)
  have hsv : 3 / 4 * α₀ ≤ Fu.singularValue (dims (Fin.last L) - 1) := by
    rw [show dims (Fin.last L) - 1 = n - 1 by rw [hwidth]]
    exact dnn_singularValue_feature_ge X W₀ hlamMin hlam hW₀ hα₀ hRu hu
  have hμ_le : α₀ ^ 2 / 2 ≤ Fu.singularValue (dims (Fin.last L) - 1) ^ 2 := by nlinarith [hα₀]
  have hlow := singularValue_min_sq_mul_frobenius_norm_sq_le hp1 Fu
    ((vecMatrixEquiv (dims (Fin.last L)) dOut).symm (y - x))
  rw [(vecMatrixEquiv (dims (Fin.last L)) dOut).symm.norm_map] at hlow
  have hq := hquad u x y; rw [Matrix.mul_one] at hq; rw [hq]; nlinarith [sq_nonneg ‖y - x‖]

section Subspace
variable {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ} (hnp : n ≤ dims (Fin.last L))
  (X : Matrix (Fin n) (Fin (dims 0)) ℝ) (Y : Matrix (Fin n) (Fin dOut) ℝ)
  (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
  (WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ)

/-- Matrix `U₀` whose columns are the top `n` right singular vectors of `reluFeatureLayer X W₀`. -/
noncomputable def initialFeatureBasis : Matrix (Fin (dims (Fin.last L))) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ((Matrix.reluFeatureLayer X W₀).toEuclideanLin.rightSingularBasis
    ⟨j.1, lt_of_lt_of_le j.2
      ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := dims (Fin.last L))).symm ▸ hnp)⟩).ofLp i
theorem initialFeatureBasis_def :
    initialFeatureBasis hnp X W₀ = Matrix.of fun i j ↦
      ((Matrix.reluFeatureLayer X W₀).toEuclideanLin.rightSingularBasis ⟨j.1, lt_of_lt_of_le j.2
        ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := dims (Fin.last L))).symm ▸ hnp)⟩).ofLp i := rfl
@[simp, grind =] theorem initialFeatureBasis_apply (i : Fin (dims (Fin.last L))) (j : Fin n) :
    initialFeatureBasis hnp X W₀ i j =
      ((Matrix.reluFeatureLayer X W₀).toEuclideanLin.rightSingularBasis ⟨j.1, lt_of_lt_of_le j.2
        ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := dims (Fin.last L))).symm ▸ hnp)⟩).ofLp i := rfl

/-- `initialFeatureBasis hnp X W₀` has orthonormal columns: `U₀ᵀ * U₀ = 1`. -/
theorem initialFeatureBasis_isOrthonormalCols :
    (initialFeatureBasis hnp X W₀).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  let b := (Matrix.reluFeatureLayer X W₀).toEuclideanLin.rightSingularBasis
  let emb : Fin n → Fin (Module.finrank ℝ (Euc (dims (Fin.last L)))) := fun j ↦
    ⟨j.1, lt_of_lt_of_le j.2
      ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := dims (Fin.last L))).symm ▸ hnp)⟩
  ext j k; rw [Matrix.one_apply]
  have hinner : ((initialFeatureBasis hnp X W₀)ᵀ * initialFeatureBasis hnp X W₀) j k =
      ⟪b (emb j), b (emb k)⟫_ℝ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, initialFeatureBasis_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hemb : emb j = emb k ↔ j = k := ⟨fun h ↦ Fin.ext (Fin.mk.inj h), congrArg emb⟩
  rw [hinner, orthonormal_iff_ite.mp b.orthonormal]; simp only [hemb]

/-- `initialFeatureBasis hnp X W₀` has spectral norm at most `1`. -/
theorem spectralNorm_initialFeatureBasis_le_one : (initialFeatureBasis hnp X W₀).spectralNorm ≤ 1 :=
  (initialFeatureBasis_isOrthonormalCols hnp X W₀).spectralNorm_le_one

/-- Stretch bound `σ_{n-1}(F₀) * ‖z‖ ≤ ‖(F₀ * initialFeatureBasis hnp X W₀).toEuclideanLin z‖`. -/
theorem singularValue_mul_norm_le_initialFeatureBasis (z : Euc n) :
    (Matrix.reluFeatureLayer X W₀).singularValue (n - 1) * ‖z‖ ≤
      ‖(Matrix.reluFeatureLayer X W₀ * initialFeatureBasis hnp X W₀).toEuclideanLin z‖ := by
  let F₀ := Matrix.reluFeatureLayer X W₀; let U₀ := initialFeatureBasis hnp X W₀
  let b := F₀.toEuclideanLin.rightSingularBasis
  let emb : Fin n → Fin (Module.finrank ℝ (Euc (dims (Fin.last L)))) := fun j ↦
    ⟨j.1, lt_of_lt_of_le j.2
      ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := dims (Fin.last L))).symm ▸ hnp)⟩
  have hUz_eq : U₀.toEuclideanLin z = ∑ j : Fin n, z.ofLp j • b (emb j) := by
    ext i; change (U₀ *ᵥ z.ofLp) i = (∑ j : Fin n, z.ofLp j • b (emb j)).ofLp i
    simp only [Matrix.mulVec, dotProduct, U₀, initialFeatureBasis_apply, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hmem : U₀.toEuclideanLin z ∈ b.spanIndices {i | (i : ℕ) ≤ n - 1} := by
    rw [hUz_eq]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ <|
      b.mem_spanIndices_of_mem (by simp only [Set.mem_ofPred_eq, emb]; omega)
  have hmul : (F₀ * U₀).toEuclideanLin z = F₀.toEuclideanLin (U₀.toEuclideanLin z) := by
    ext i; exact (congrFun (Matrix.mulVec_mulVec z.ofLp F₀ U₀) i).symm
  rw [hmul, Matrix.singularValue_def,
    ← (initialFeatureBasis_isOrthonormalCols hnp X W₀).norm_toEuclideanLin z]
  exact F₀.toEuclideanLin.singularValues_mul_norm_le_norm_apply hmem

/-- Restricting `F₀` to `initialFeatureBasis hnp X W₀` preserves `σ_{n-1}` from below. -/
theorem le_singularValue_mul_initialFeatureBasis :
    (Matrix.reluFeatureLayer X W₀).singularValue (n - 1) ≤
      (Matrix.reluFeatureLayer X W₀ * initialFeatureBasis hnp X W₀).singularValue (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hr0 : (Matrix.reluFeatureLayer X W₀).rank ≤ 0 := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
    rw [Matrix.singularValue_eq_zero_of_rank_le hr0]; exact Matrix.singularValue_nonneg _ _
  · let A := (Matrix.reluFeatureLayer X W₀ * initialFeatureBasis hnp X W₀).toEuclideanLin
    let idx : Fin (Module.finrank ℝ (Euc n)) := ⟨n - 1, by rw [finrank_euclideanSpace_fin]; omega⟩
    have hlow := singularValue_mul_norm_le_initialFeatureBasis hnp X W₀ (A.rightSingularBasis idx)
    rwa [A.rightSingularBasis.norm_eq_one idx, mul_one, A.norm_apply_rightSingularBasis idx,
      ← Matrix.singularValue_def] at hlow

/-- When `1 ≤ n`, `initialFeatureBasis hnp X W₀` has spectral norm equal to `1`. -/
theorem spectralNorm_initialFeatureBasis_eq_one (hn : 1 ≤ n) :
    (initialFeatureBasis hnp X W₀).spectralNorm = 1 := by
  refine le_antisymm (spectralNorm_initialFeatureBasis_le_one hnp X W₀) ?_
  let e₀ : Euc n := EuclideanSpace.single ⟨0, hn⟩ 1
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (initialFeatureBasis hnp X W₀) e₀
  rw [(initialFeatureBasis_isOrthonormalCols hnp X W₀).norm_toEuclideanLin,
    show ‖e₀‖ = 1 by simp [e₀], mul_one] at hle
  exact hle

/-- Wide-layer output map restricting output updates along `initialFeatureBasis hnp X W₀`. -/
noncomputable def dnnSubspaceMap (p : Euc (n * dOut) × Euc (hiddenWeightsDim dims)) :
    Euc (n * dOut) :=
  vecMatrixEquiv n dOut (Matrix.reluNetOutput X ((hiddenWeightsEquiv dims).symm p.2)
    (WOut₀ + initialFeatureBasis hnp X W₀ * (vecMatrixEquiv n dOut).symm p.1))
theorem dnnSubspaceMap_def (p : Euc (n * dOut) × Euc (hiddenWeightsDim dims)) :
    dnnSubspaceMap hnp X W₀ WOut₀ p = vecMatrixEquiv n dOut
      (Matrix.reluNetOutput X ((hiddenWeightsEquiv dims).symm p.2)
        (WOut₀ + initialFeatureBasis hnp X W₀ * (vecMatrixEquiv n dOut).symm p.1)) := rfl

/-- Wide-layer partitioned MSE objective `dnnMseLoss Y (dnnSubspaceMap hnp X W₀ WOut₀ p)`. -/
noncomputable def dnnSubspaceObj (p : Euc (n * dOut) × Euc (hiddenWeightsDim dims)) : ℝ :=
  dnnMseLoss Y (dnnSubspaceMap hnp X W₀ WOut₀ p)
theorem dnnSubspaceObj_def (p : Euc (n * dOut) × Euc (hiddenWeightsDim dims)) :
    dnnSubspaceObj hnp X Y W₀ WOut₀ p = dnnMseLoss Y (dnnSubspaceMap hnp X W₀ WOut₀ p) := rfl

/-- Identification of `dnnSubspaceObj` with `dnnLoss` on the affine output parameterization. -/
theorem dnnSubspaceObj_eq_dnnLoss (x : Euc (n * dOut)) (u : Euc (hiddenWeightsDim dims)) :
    dnnSubspaceObj hnp X Y W₀ WOut₀ (x, u) = dnnLoss X Y ((hiddenWeightsEquiv dims).symm u)
      (WOut₀ + initialFeatureBasis hnp X W₀ * (vecMatrixEquiv n dOut).symm x) := by
  rw [dnnSubspaceObj_def, dnnMseLoss_def, dnnSubspaceMap_def, ← map_sub, norm_vecMatrixEquiv,
    dnnLoss_def]

/-- Embedding of `dnnSubspaceObj` into `dnnObj` via the affine output-layer parameterization. -/
theorem dnnSubspaceObj_eq_dnnObj (x : Euc (n * dOut)) (u : Euc (hiddenWeightsDim dims)) :
    dnnSubspaceObj hnp X Y W₀ WOut₀ (x, u) = dnnObj X Y (vecMatrixEquiv (dims (Fin.last L)) dOut
      (WOut₀ + initialFeatureBasis hnp X W₀ * (vecMatrixEquiv n dOut).symm x), u) := by
  rw [dnnSubspaceObj_eq_dnnLoss, dnnObj_eq_dnnLoss, LinearIsometryEquiv.symm_apply_apply]
@[simp, grind =] theorem dnnSubspaceObj_zero_init :
    dnnSubspaceObj hnp X Y W₀ WOut₀ (0, hiddenWeightsEquiv dims W₀) = dnnLoss X Y W₀ WOut₀ := by
  rw [dnnSubspaceObj_eq_dnnLoss, map_zero, Matrix.mul_zero, add_zero, LinearEquiv.symm_apply_apply]

/-- Partial Euclidean gradient of `dnnSubspaceObj` with respect to `x ∈ ℝ^{n dOut}`. -/
theorem grad₁_dnnSubspaceObj (x : Euc (n * dOut)) (u : Euc (hiddenWeightsDim dims)) :
    grad₁ (dnnSubspaceObj hnp X Y W₀ WOut₀) x u = vecMatrixEquiv n dOut
      ((initialFeatureBasis hnp X W₀)ᵀ *
        ((Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u))ᵀ *
          (Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) *
            (WOut₀ + initialFeatureBasis hnp X W₀ * (vecMatrixEquiv n dOut).symm x) - Y))) :=
  (grad₁_and_taylor_affine_dnn X Y WOut₀ (initialFeatureBasis hnp X W₀)
    (dnnSubspaceObj hnp X Y W₀ WOut₀) fun _ _ ↦ rfl).2.1 x u

/-- Hidden-layer gradient `grad₂` of `dnnSubspaceObj` coincides with `grad₂ (dnnObj X Y)`. -/
theorem grad₂_dnnSubspaceObj (x : Euc (n * dOut)) (u : Euc (hiddenWeightsDim dims)) :
    grad₂ (dnnSubspaceObj hnp X Y W₀ WOut₀) x u = grad₂ (dnnObj X Y)
      (vecMatrixEquiv (dims (Fin.last L)) dOut
        (WOut₀ + initialFeatureBasis hnp X W₀ * (vecMatrixEquiv n dOut).symm x)) u := by
  rw [grad₂_def, grad₂_def]
  exact congrArg (fun ϕ ↦ gradient ϕ u)
    (funext fun u' ↦ dnnSubspaceObj_eq_dnnObj hnp X Y W₀ WOut₀ x u')
end Subspace

/-- For every overparameterized width `n ≤ dims (Fin.last L)` with initial singular value `α₀ > 0`,
`dnnSubspaceObj hnp X Y W₀ WOut₀` satisfies **all six** standing optimization assumptions around
`(0, hiddenWeightsEquiv dims W₀)` with `μ = α₀ ^ 2 / 2`, `L₁`, `L₂ = 1`, `fStar = 0`, `G₁`, `G₂`. -/
theorem dnnSubspace_satisfies_assumptions {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ}
    (hnp : n ≤ dims (Fin.last L))
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ) (Y : Matrix (Fin n) (Fin dOut) ℝ)
    (W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ)
    {lam : Fin L → ℝ} {lamMin lamOut : ℝ} {Rx Ru : ℝ≥0∞}
    (hlamMin : 0 < lamMin) (hlamOut : 0 < lamOut) (hlam : ∀ l, lamMin ≤ lam l)
    (hW₀ : ∀ l, (W₀ l).spectralNorm ≤ lam l / 2) (hWOut₀ : WOut₀.spectralNorm ≤ lamOut / 2)
    (hα₀ : 0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1))
    (hRx : Rx ≤ ENNReal.ofReal (lamOut / 2))
    (hRu : Ru ≤ ENNReal.ofReal (lamMin / 2 * min 1
      ((Matrix.reluFeatureLayer X W₀).singularValue (n - 1) /
        (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l)))) :
    let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)
    let u₀ := hiddenWeightsEquiv dims W₀
    IsPartialStronglyConvex (dnnSubspaceObj hnp X Y W₀ WOut₀) u₀ Ru (α₀ ^ 2 / 2) ∧
      IsPartialSmooth (dnnSubspaceObj hnp X Y W₀ WOut₀) u₀ Ru (‖X‖ ^ 2 * (∏ l, lam l) ^ 2) ∧
      IsLossSmoothMatch (dnnSubspaceObj hnp X Y W₀ WOut₀) (dnnMseLoss Y)
        (dnnSubspaceMap hnp X W₀ WOut₀) 1 0 ∧
      IsSecondLipschitz (dnnSubspaceMap hnp X W₀ WOut₀) 0 Rx u₀ Ru
        (Real.sqrt (L + 1 : ℕ) * ‖X‖ * ((∏ l, lam l) * lamOut) / lamMin) ∧
      IsFirstGradSecondLipschitz (dnnSubspaceObj hnp X Y W₀ WOut₀) 0 Rx u₀ Ru
        ((2 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖) *
          (Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin)) ∧
      HasUniversalPartialMin (dnnSubspaceObj hnp X Y W₀ WOut₀) u₀ Ru 0 := by
  intro α₀ u₀
  have ⟨hn1, _, _⟩ := pos_and_le_width_of_singularValue_reluFeatureLayer_pos hα₀
  let U₀ := initialFeatureBasis hnp X W₀
  have hU₀_le : U₀.spectralNorm ≤ 1 := spectralNorm_initialFeatureBasis_le_one hnp X W₀
  have hsv_sub : ∀ {u}, u ∈ paramBall u₀ Ru → 3 / 4 * α₀ ≤
      (Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) * U₀).singularValue (n - 1) :=
    fun {u} hu ↦ by
      set Fu := Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u)
      set F₀ := Matrix.reluFeatureLayer X W₀
      have hdiff := frobenius_norm_feature_sub_init_le_quarter hlamMin hlam hW₀ hα₀ hRu hu
      have hweyl := Matrix.abs_singularValue_sub_le (Fu * U₀) (F₀ * U₀) (n - 1)
      have hpert : (Fu * U₀ - F₀ * U₀).spectralNorm ≤ α₀ / 4 := by
        rw [← Matrix.sub_mul]; exact (Matrix.spectralNorm_mul_le _ _).trans <|
          ((mul_le_mul (Matrix.spectralNorm_le_frobenius_norm _) hU₀_le
            (Matrix.spectralNorm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)).trans hdiff
      linarith [(abs_le.mp (hweyl.trans hpert)).1,
        le_singularValue_mul_initialFeatureBasis hnp X W₀]
  have hWOut_sub : ∀ {x : Euc (n * dOut)}, x ∈ paramBall (0 : Euc (n * dOut)) Rx →
      (WOut₀ + U₀ * (vecMatrixEquiv n dOut).symm x).spectralNorm ≤ lamOut := fun {x} hx ↦ by
    have hx_le : ‖x‖ ≤ lamOut / 2 := by
      simpa using (mem_paramBall_ofReal_iff (by positivity)).mp (paramBall_mono hRx hx)
    have hmul : (U₀ * (vecMatrixEquiv n dOut).symm x).spectralNorm ≤ lamOut / 2 :=
      (Matrix.spectralNorm_mul_le _ _).trans <|
        ((mul_le_mul hU₀_le (spectralNorm_symm_vecMatrixEquiv_le n dOut x)
          (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul _)).trans hx_le
    exact (Matrix.spectralNorm_add_le _ _).trans (by linarith [hWOut₀])
  obtain ⟨hquad, hSmooth, hLoss, hLip1, hLip2, hUniv⟩ :=
    affine_dnn_smooth_lipschitz_universal X Y W₀ WOut₀ U₀ hU₀_le
      (dnnSubspaceMap hnp X W₀ WOut₀) (dnnSubspaceObj hnp X Y W₀ WOut₀)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hlamMin hlamOut hlam hW₀ hα₀ hRu hWOut_sub
      fun {u} hu ↦ lt_of_lt_of_le (by positivity) (hsv_sub hu)
  refine ⟨isPartialStronglyConvex_iff.mpr ⟨by dsimp [α₀]; positivity, fun u hu x y ↦ ?_⟩,
    hSmooth, hLoss, hLip1, hLip2, hUniv⟩
  have hsv := hsv_sub hu
  have hμ_le : α₀ ^ 2 / 2 ≤
      (Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) *
        U₀).singularValue (n - 1) ^ 2 := by nlinarith [hα₀]
  have hlow := singularValue_min_sq_mul_frobenius_norm_sq_le hn1
    (Matrix.reluFeatureLayer X ((hiddenWeightsEquiv dims).symm u) * U₀)
    ((vecMatrixEquiv n dOut).symm (y - x))
  rw [(vecMatrixEquiv n dOut).symm.norm_map] at hlow
  rw [hquad u x y]; nlinarith [sq_nonneg ‖y - x‖]

end Papers.arxiv_2306_08109
