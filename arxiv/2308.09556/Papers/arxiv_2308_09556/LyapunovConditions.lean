module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Müller, "A Principle for Global
   Optimization with Gradients", arXiv:2308.09556 (v1), https://arxiv.org/abs/2308.09556.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09556.Defs
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Necessary and Sufficient Lyapunov Conditions for Non-Local Search Directions

Formalization of Section 2 (Theorem 2.1, Corollary 2.1, and Remark 1)
of Nils Müller, *A Principle for Global Optimization with Gradients* (`arXiv:2308.09556v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_09556.approxLeastSquaresObj_eq_frobenius` and
  `Papers.arxiv_2308_09556.unscaledApproxLeastSquaresObj_eq_frobenius`: Frobenius-norm
  matrix representations of the scaled and unscaled least-squares objectives $W(A, b)$.
* `Papers.arxiv_2308_09556.sub_colMean_mul_transpose_replicateColMat`,
  `Papers.arxiv_2308_09556.frobenius_norm_sq_mul_add_replicateColMat_sub`, and
  `Papers.arxiv_2308_09556.frobenius_norm_sq_symm_add_mul_sub`: centering orthogonality,
  Frobenius bias-centering decomposition, and quadratic expansion for symmetric perturbations.
* `Papers.arxiv_2308_09556.isBestQuadApprox_iff_isNscSystem` and
  `Papers.arxiv_2308_09556.isUnscaledBestQuadApprox_iff_isNscSystem`: Theorem 2.1
  characterizing minimizers of $W(A, b)$ via the Lyapunov-type normal equations and centering
  formula for $b$, generalized to arbitrary functions $f : \mathbb{R}^n \to \mathbb{R}$.
* `Papers.arxiv_2308_09556.exists_isNscSystem_iff_exists_lyapunov`,
  `Papers.arxiv_2308_09556.cor_nsc_unique_step`, and
  `Papers.arxiv_2308_09556.cor_nsc_existsUnique_step`: Corollary 2.1, proving
  equivalence of `IsNscSystem` and the symmetric Lyapunov equation and establishing existence and
  uniqueness of the unconstrained minimizer $\Delta x_t$ of $q_{A_t, b_t}$ when $\tilde{A}_t$ is
  positive definite.
* `Papers.arxiv_2308_09556.exists_trustRegion_minimizer_of_nonneg`,
  `Papers.arxiv_2308_09556.exists_trustRegion_minimizer`, and
  `Papers.arxiv_2308_09556.exists_trustRegion_bestQuadApprox_of_lyapunov`: Remark 1,
  proving existence of a minimizer of $q_{A,b}$ on any closed trust region
  $\{x \in \mathbb{R}^n \mid \|x\| \le \delta\}$ (in particular $D^n$ for $\delta = 1$)
  without definiteness assumptions.
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Papers.arxiv_2308_09556

/-! ### 1. Frobenius Matrix Representation and Completing-the-Square Algebra -/

section FrobeniusRepresentation

open scoped Matrix.Norms.Frobenius

variable {n k : ℕ}

private lemma sum_sq_grad_quadApprox_sub (y g : Fin k → EuclideanSpace ℝ (Fin n))
    (Z G : Matrix (Fin n) (Fin k) ℝ)
    (hZ : ∀ i j, Z i j = 2 * y j i) (hG : ∀ i j, G i j = g j i)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin k, ‖gradient (quadApprox A b) (y j) - g j‖ ^ 2 =
      ‖(A + Aᵀ) * Z + replicateColMat k b - G‖ ^ 2 := by
  have hnorm_vec : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
    intro v
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, sq]
  have hnorm_mat : ∀ M : Matrix (Fin n) (Fin k) ℝ,
      ‖M‖ ^ 2 = ∑ j : Fin k, ∑ i : Fin n, (M i j) ^ 2 := by
    intro M
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hnorm_mat]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hnorm_vec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (gradient (quadApprox A b) (y j) - g j) i =
      ((A + Aᵀ) * Z + replicateColMat k b - G) i j := by
    rw [PiLp.sub_apply, gradient_quadApprox, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hclm : (Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) (y j)) i =
        ∑ l : Fin n, (A + Aᵀ) i l * y j l := by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    rw [hclm, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, replicateColMat_apply, hG]
    have hmul : 2 * ∑ l : Fin n, (A + Aᵀ) i l * y j l =
        ∑ l : Fin n, (A + Aᵀ) i l * Z l j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hZ]
      ring
    linarith
  rw [hcoord]

/-- Frobenius-norm matrix representation of `approxLeastSquaresObj` (`main.tex:158-170`). -/
theorem approxLeastSquaresObj_eq_frobenius (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    approxLeastSquaresObj f x σ z A b =
      ‖(A + Aᵀ) * samplePointMatrix σ z + replicateColMat k b -
        sampleGradMatrix f x σ z‖ ^ 2 := by
  rw [approxLeastSquaresObj_def]
  exact sum_sq_grad_quadApprox_sub (fun j ↦ σ • z j) (fun j ↦ gradient f (x + σ • z j))
    (samplePointMatrix σ z) (sampleGradMatrix f x σ z)
    (fun i j ↦ by rw [samplePointMatrix_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    (fun i j ↦ by rw [sampleGradMatrix_apply]) A b

/-- Frobenius-norm matrix representation of `unscaledApproxLeastSquaresObj`
(`main.tex:96, 158-170`). -/
theorem unscaledApproxLeastSquaresObj_eq_frobenius (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    unscaledApproxLeastSquaresObj f x σ z A b =
      ‖(A + Aᵀ) * unscaledPointMatrix z + replicateColMat k b -
        sampleGradMatrix f x σ z‖ ^ 2 := by
  rw [unscaledApproxLeastSquaresObj_def]
  exact sum_sq_grad_quadApprox_sub z (fun j ↦ gradient f (x + σ • z j))
    (unscaledPointMatrix z) (sampleGradMatrix f x σ z)
    (fun i j ↦ by rw [unscaledPointMatrix_apply])
    (fun i j ↦ by rw [sampleGradMatrix_apply]) A b

private lemma sum_sub_colMean_eq_zero (M : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    ∑ j : Fin k, (M i j - colMean M i) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      colMean_apply]
    field_simp [hkr]
    ring

/-- Centering orthogonality: subtracting the column mean of `M` makes every row orthogonal to any
constant-column matrix `replicateColMat k v`. -/
theorem sub_colMean_mul_transpose_replicateColMat (M : Matrix (Fin n) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (M - replicateColMat k (colMean M)) * (replicateColMat k v)ᵀ = 0 := by
  ext i l
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, replicateColMat_apply,
    Matrix.zero_apply, ← Finset.sum_mul, sum_sub_colMean_eq_zero, zero_mul]

/-- Self-centering orthogonality `(Z - Zbar) * Zbarᵀ = 0`. -/
theorem sub_replicateColMat_colMean_mul_transpose_self (Z : Matrix (Fin n) (Fin k) ℝ) :
    (Z - replicateColMat k (colMean Z)) * (replicateColMat k (colMean Z))ᵀ = 0 :=
  sub_colMean_mul_transpose_replicateColMat Z (colMean Z)

/-- Cross-centering identity `(M - Mbar) * Zᵀ = (M - Mbar) * (Z - Zbar)ᵀ`. -/
theorem sub_replicateColMat_colMean_mul_transpose_eq (M Z : Matrix (Fin n) (Fin k) ℝ) :
    (M - replicateColMat k (colMean M)) * Zᵀ =
      (M - replicateColMat k (colMean M)) * (Z - replicateColMat k (colMean Z))ᵀ := by
  let Mbar := replicateColMat k (colMean M)
  let Zbar := replicateColMat k (colMean Z)
  have hZ : Zᵀ = (Z - Zbar)ᵀ + Zbarᵀ := by rw [Matrix.transpose_sub, sub_add_cancel]
  rw [hZ, Matrix.mul_add, sub_colMean_mul_transpose_replicateColMat M (colMean Z), add_zero]

/-- Transposed cross-centering identity `Z * (M - Mbar)ᵀ = (Z - Zbar) * (M - Mbar)ᵀ`. -/
theorem mul_sub_replicateColMat_colMean_transpose_eq (Z M : Matrix (Fin n) (Fin k) ℝ) :
    Z * (M - replicateColMat k (colMean M))ᵀ =
      (Z - replicateColMat k (colMean Z)) * (M - replicateColMat k (colMean M))ᵀ := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
    congrArg Matrix.transpose (sub_replicateColMat_colMean_mul_transpose_eq M Z)

private lemma mul_replicateColMat (S : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    S * replicateColMat k v = replicateColMat k (Matrix.toEuclideanCLM (𝕜 := ℝ) S v) := by
  ext i j
  simp only [Matrix.mul_apply, replicateColMat_apply]
  change ∑ l : Fin n, S i l * v l = (WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) S v)) i
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]

private lemma replicateColMat_sub (u v : EuclideanSpace ℝ (Fin n)) :
    replicateColMat k (u - v) = replicateColMat k u - replicateColMat k v := by
  ext i j; simp [replicateColMat_apply]

/-- Orthogonal bias-centering decomposition of the Frobenius least-squares objective
(`main.tex:171-183`). -/
theorem frobenius_norm_sq_mul_add_replicateColMat_sub (Z G : Matrix (Fin n) (Fin k) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    ‖S * Z + replicateColMat k b - G‖ ^ 2 =
      ‖S * (Z - replicateColMat k (colMean Z)) - (G - replicateColMat k (colMean G))‖ ^ 2 +
        (k : ℝ) * ‖b - (colMean G - Matrix.toEuclideanCLM (𝕜 := ℝ) S (colMean Z))‖ ^ 2 := by
  let Zbar := replicateColMat k (colMean Z)
  let Gbar := replicateColMat k (colMean G)
  let d := b - (colMean G - Matrix.toEuclideanCLM (𝕜 := ℝ) S (colMean Z))
  let Amat := S * (Z - Zbar) - (G - Gbar)
  let Bmat := replicateColMat k d
  have hdecomp : S * Z + replicateColMat k b - G = Amat + Bmat := by
    have hSZ : S * Z = S * (Z - Zbar) + S * Zbar := by rw [Matrix.mul_sub, sub_add_cancel]
    have hB : Bmat = replicateColMat k b - Gbar + S * Zbar := by
      dsimp only [Bmat, d]
      rw [replicateColMat_sub, replicateColMat_sub, mul_replicateColMat]
      abel
    rw [hSZ, hB]
    dsimp only [Amat]
    abel
  have horth : ⟪Amat, Bmat⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have htr : (Amatᵀ * Bmat).trace = (Amat * Bmatᵀ).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_mul_comm]
    have hmul : Amat * Bmatᵀ = 0 := by
      dsimp only [Amat, Bmat]
      rw [Matrix.sub_mul, Matrix.mul_assoc,
        sub_colMean_mul_transpose_replicateColMat Z d, Matrix.mul_zero,
        sub_colMean_mul_transpose_replicateColMat G d, sub_zero]
    rw [htr, hmul, Matrix.trace_zero]
  have hBnorm : ‖Bmat‖ ^ 2 = (k : ℝ) * ‖d‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Bmat, replicateColMat_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      RCLike.inner_apply, conj_trivial]
  rw [hdecomp, norm_add_sq_real, horth, hBnorm]
  ring

/-- Quadratic expansion for symmetric perturbations `H` around symmetric `S₀`
(`main.tex:184-210`). -/
theorem frobenius_norm_sq_symm_add_mul_sub (Z G : Matrix (Fin n) (Fin k) ℝ)
    {S₀ H : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀ᵀ = S₀) (hH : Hᵀ = H) :
    let Zc := Z - replicateColMat k (colMean Z)
    let Gc := G - replicateColMat k (colMean G)
    let P := Zc * Zᵀ
    let V := Gc * Zᵀ
    ‖(S₀ + H) * Zc - Gc‖ ^ 2 =
      ‖S₀ * Zc - Gc‖ ^ 2 + ‖H * Zc‖ ^ 2 + ⟪H, S₀ * P + Pᵀ * S₀ - (V + Vᵀ)⟫_ℝ := by
  intro Zc Gc P V
  have hadd : (S₀ + H) * Zc - Gc = (S₀ * Zc - Gc) + H * Zc := by
    rw [Matrix.add_mul]
    abel
  have hcross : ⟪H * Zc, S₀ * Zc - Gc⟫_ℝ = (H * (S₀ * P - V)).trace := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hH, Matrix.mul_assoc,
      Matrix.trace_mul_comm]
    have hPV : (S₀ * Zc - Gc) * Zcᵀ = S₀ * P - V := by
      rw [Matrix.sub_mul, Matrix.mul_assoc,
        ← sub_replicateColMat_colMean_mul_transpose_eq Z Z,
        ← sub_replicateColMat_colMean_mul_transpose_eq G Z]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc H (S₀ * Zc - Gc) Zcᵀ, hPV]
    simp only [P, V, Matrix.mul_assoc]
  have hgrad : ⟪H, S₀ * P + Pᵀ * S₀ - (V + Vᵀ)⟫_ℝ = 2 * (H * (S₀ * P - V)).trace := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hH]
    have hPV_tr : (S₀ * P - V)ᵀ = Pᵀ * S₀ - Vᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, hS₀]
    have hsym : S₀ * P + Pᵀ * S₀ - (V + Vᵀ) = (S₀ * P - V) + (S₀ * P - V)ᵀ := by
      rw [hPV_tr]
      abel
    have htr : (H * (S₀ * P - V)ᵀ).trace = (H * (S₀ * P - V)).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hH,
        Matrix.trace_mul_comm]
    rw [hsym, Matrix.mul_add, Matrix.trace_add, htr]
    ring
  have hcross' : ⟪S₀ * Zc - Gc, H * Zc⟫_ℝ = (H * (S₀ * P - V)).trace :=
    (real_inner_comm _ _).trans hcross
  rw [hadd, norm_add_sq_real, hcross', hgrad]
  ring

end FrobeniusRepresentation

/-! ### 2. Necessary and Sufficient Conditions (Theorem 2.1) -/

section NecessaryAndSufficient

open scoped Matrix.Norms.Frobenius

variable {n k : ℕ}

/-- Matrix-level equivalence (Theorem 2.1): `(A, b)` minimizes the Frobenius objective
over all `(A', b')` if and only if `(A, b)` satisfies `IsNscSystem Z G A b`. -/
theorem isNscSystem_iff_forall_le_frobenius (hk : 0 < k) (Z G : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    (∀ A' b',
      ‖(A + Aᵀ) * Z + replicateColMat k b - G‖ ^ 2 ≤
        ‖(A' + A'ᵀ) * Z + replicateColMat k b' - G‖ ^ 2) ↔
      IsNscSystem Z G A b := by
  let S := A + Aᵀ
  let zbar := colMean Z
  let gbar := colMean G
  let Zc := Z - replicateColMat k zbar
  let Gc := G - replicateColMat k gbar
  let P := Zc * Zᵀ
  let V := Gc * Zᵀ
  let b₀ := gbar - Matrix.toEuclideanCLM (𝕜 := ℝ) S zbar
  have hS : Sᵀ = S := by ext i j; simp [S, add_comm]
  have hP_tr : Pᵀ = Z * Zcᵀ := by simp [P, Matrix.transpose_mul]
  have hV_tr : Vᵀ = Z * Gcᵀ := by simp [V, Matrix.transpose_mul]
  constructor
  · intro hmin
    have hb : b = b₀ := by
      have h0 := hmin A b₀
      rw [frobenius_norm_sq_mul_add_replicateColMat_sub Z G S b,
        frobenius_norm_sq_mul_add_replicateColMat_sub Z G S b₀] at h0
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hzero : ‖b₀ - (colMean G - Matrix.toEuclideanCLM (𝕜 := ℝ) S (colMean Z))‖ ^ 2 = 0 := by
        simp [b₀, gbar, zbar]
      rw [hzero, mul_zero, add_zero] at h0
      have hle : (k : ℝ) * ‖b - b₀‖ ^ 2 ≤ 0 := by
        dsimp only [b₀, gbar, zbar] at h0 ⊢
        linarith
      have hsq : ‖b - b₀‖ ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hle hk_pos) (sq_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hlyap : S * P + Pᵀ * S = V + Vᵀ := by
      let R := S * P + Pᵀ * S - (V + Vᵀ)
      have hR_symm : Rᵀ = R := by
        simp only [R, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
          Matrix.transpose_transpose, hS]
        abel
      by_contra hR_ne
      have hR_ne' : R ≠ 0 := sub_ne_zero.mpr hR_ne
      have hR_sq : 0 < ‖R‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hR_ne')
      let C : ℝ := ‖R * Zc‖ ^ 2 + 1
      have hC_pos : 0 < C := by positivity
      let t : ℝ := ‖R‖ ^ 2 / (2 * C)
      have ht_pos : 0 < t := div_pos hR_sq (by positivity)
      let H := (-t) • R
      have hH_symm : Hᵀ = H := by simp [H, Matrix.transpose_smul, hR_symm]
      let A' := A + (1 / 2 : ℝ) • H
      have hA'_eq : A' + A'ᵀ = S + H := by
        ext i j
        have hij := congr_fun (congr_fun hH_symm i) j
        simp only [Matrix.transpose_apply] at hij
        simp only [A', S, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
        linarith
      let b' := gbar - Matrix.toEuclideanCLM (𝕜 := ℝ) (S + H) zbar
      have hb_zero : ‖b - (colMean G - Matrix.toEuclideanCLM (𝕜 := ℝ) S (colMean Z))‖ ^ 2 = 0 := by
        rw [hb]; simp [b₀, gbar, zbar]
      have hb'_zero :
          ‖b' - (colMean G - Matrix.toEuclideanCLM (𝕜 := ℝ) (S + H) (colMean Z))‖ ^ 2 = 0 := by
        simp [b', gbar, zbar]
      have hstep := hmin A' b'
      rw [frobenius_norm_sq_mul_add_replicateColMat_sub Z G S b, hb_zero, mul_zero, add_zero,
        frobenius_norm_sq_mul_add_replicateColMat_sub Z G (A' + A'ᵀ) b', hA'_eq, hb'_zero,
        mul_zero, add_zero, frobenius_norm_sq_symm_add_mul_sub Z G hS hH_symm] at hstep
      have hHZ : ‖H * Zc‖ ^ 2 = t ^ 2 * ‖R * Zc‖ ^ 2 := by
        rw [show H * Zc = (-t) • (R * Zc) by simp [H, Matrix.smul_mul], norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
      have hHR : ⟪H, R⟫_ℝ = -t * ‖R‖ ^ 2 := by
        rw [show H = (-t) • R from rfl, Matrix.frobenius_inner_smul_left,
          real_inner_self_eq_norm_sq]
        simp only [conj_trivial]
      change ‖S * Zc - Gc‖ ^ 2 ≤ ‖S * Zc - Gc‖ ^ 2 + ‖H * Zc‖ ^ 2 + ⟪H, R⟫_ℝ at hstep
      rw [hHZ, hHR] at hstep
      have ht_bound : t * ‖R‖ ^ 2 ≤ t ^ 2 * ‖R * Zc‖ ^ 2 := by linarith
      have ht_lt : t ^ 2 * ‖R * Zc‖ ^ 2 < t ^ 2 * C :=
        mul_lt_mul_of_pos_left (lt_add_one _) (sq_pos_of_pos ht_pos)
      have hC_eq : t ^ 2 * C = (t * ‖R‖ ^ 2) / 2 := by
        dsimp only [t]
        field_simp [hC_pos.ne']
      have hpos_prod : 0 < t * ‖R‖ ^ 2 := mul_pos ht_pos hR_sq
      linarith
    rw [isNscSystem_def]
    refine ⟨?_, hb⟩
    rw [Matrix.mul_assoc S Zc Zᵀ, ← hP_tr, ← hV_tr]
    exact hlyap
  · intro hNsc A' b'
    rw [isNscSystem_def] at hNsc
    rcases hNsc with ⟨hlyap, hb⟩
    have hEq : S * P + Pᵀ * S = V + Vᵀ := by
      simpa only [P, V, hP_tr, hV_tr, Matrix.mul_assoc] using hlyap
    let S' := A' + A'ᵀ
    let H := S' - S
    have hH_symm : Hᵀ = H := by
      ext i j
      simp [H, S', S, add_comm]
    have hS'_eq : S' = S + H := by simp [H]
    have hb_zero : ‖b - (colMean G - Matrix.toEuclideanCLM (𝕜 := ℝ) S (colMean Z))‖ ^ 2 = 0 := by
      rw [hb]
      dsimp only [S]
      simp
    rw [frobenius_norm_sq_mul_add_replicateColMat_sub Z G S b, hb_zero, mul_zero, add_zero,
      frobenius_norm_sq_mul_add_replicateColMat_sub Z G S' b', hS'_eq,
      frobenius_norm_sq_symm_add_mul_sub Z G hS hH_symm, sub_eq_zero.mpr hEq, inner_zero_right,
      add_zero]
    have h1 : 0 ≤ ‖H * Zc‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (k : ℝ) * ‖b' - (gbar - Matrix.toEuclideanCLM (𝕜 := ℝ) (S + H) zbar)‖ ^ 2 :=
      mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)
    linarith

/-- Theorem 2.1 (`main.tex:130-150`): `(A, b)` is a best quadratic approximation for
the scaled least-squares objective `approxLeastSquaresObj f x σ z` if and only if
`IsNscSystem (samplePointMatrix σ z) (sampleGradMatrix f x σ z) A b`. Generalizes to arbitrary
functions `f : EuclideanSpace ℝ (Fin n) → ℝ` without requiring `ContDiff ℝ 1 f`. -/
theorem isBestQuadApprox_iff_isNscSystem (hk : 0 < k) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    IsBestQuadApprox f x σ z A b ↔
      IsNscSystem (samplePointMatrix σ z) (sampleGradMatrix f x σ z) A b := by
  rw [isBestQuadApprox_iff]
  simp_rw [approxLeastSquaresObj_eq_frobenius]
  exact isNscSystem_iff_forall_le_frobenius hk (samplePointMatrix σ z)
    (sampleGradMatrix f x σ z) A b

/-- Unscaled variant of Theorem 2.1 (`main.tex:96, 130-150`): `(A, b)` minimizes
`unscaledApproxLeastSquaresObj f x σ z` if and only if
`IsNscSystem (unscaledPointMatrix z) (sampleGradMatrix f x σ z) A b`. -/
theorem isUnscaledBestQuadApprox_iff_isNscSystem (hk : 0 < k) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    IsUnscaledBestQuadApprox f x σ z A b ↔
      IsNscSystem (unscaledPointMatrix z) (sampleGradMatrix f x σ z) A b := by
  rw [isUnscaledBestQuadApprox_iff]
  simp_rw [unscaledApproxLeastSquaresObj_eq_frobenius]
  exact isNscSystem_iff_forall_le_frobenius hk (unscaledPointMatrix z)
    (sampleGradMatrix f x σ z) A b

end NecessaryAndSufficient

/-! ### 3. Lyapunov-Type Equation, Search Direction, and Trust Region (Corollary 2.1,
Remark 1) -/

section LyapunovStepAndTrustRegion

variable {n k : ℕ}

/-- Explicit construction of a solution `(A, b)` to `IsNscSystem Z G A b` from a solution `Atilde`
of the Lyapunov-type equation `Atilde * P + Pᵀ * Atilde = V + Vᵀ` (`main.tex:235-256`). -/
theorem isNscSystem_of_lyapunovEq (Z G : Matrix (Fin n) (Fin k) ℝ)
    (Atilde : Matrix (Fin n) (Fin n) ℝ)
    (hlyap : Atilde * ((Z - replicateColMat k (colMean Z)) * Zᵀ) +
        (Z * (Z - replicateColMat k (colMean Z))ᵀ) * Atilde =
      (G - replicateColMat k (colMean G)) * Zᵀ +
        Z * (G - replicateColMat k (colMean G))ᵀ) :
    let A := (1 / 4 : ℝ) • (Atilde + Atildeᵀ)
    let b := colMean G - Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) (colMean Z)
    IsNscSystem Z G A b := by
  let A := (1 / 4 : ℝ) • (Atilde + Atildeᵀ)
  let b := colMean G - Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) (colMean Z)
  have hA_symm : A + Aᵀ = (1 / 2 : ℝ) • (Atilde + Atildeᵀ) := by
    ext i j
    simp only [A, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  let P := (Z - replicateColMat k (colMean Z)) * Zᵀ
  let V := (G - replicateColMat k (colMean G)) * Zᵀ
  have hP_tr : Pᵀ = Z * (Z - replicateColMat k (colMean Z))ᵀ := by
    simp [P, Matrix.transpose_mul]
  have hV_tr : Vᵀ = Z * (G - replicateColMat k (colMean G))ᵀ := by
    simp [V, Matrix.transpose_mul]
  have hlyap_PV : Atilde * P + Pᵀ * Atilde = V + Vᵀ := by
    simpa only [P, V, hP_tr, hV_tr] using hlyap
  have hlyap_tr : Atildeᵀ * P + Pᵀ * Atildeᵀ = V + Vᵀ := by
    have htr := congrArg Matrix.transpose hlyap_PV
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose] at htr
    simpa only [add_comm] using htr
  rw [isNscSystem_def]
  refine ⟨?_, rfl⟩
  rw [Matrix.mul_assoc (A + Aᵀ) _ Zᵀ, ← hP_tr, ← hV_tr,
    hA_symm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, ← smul_add]
  have hcomb : Atilde * P + Atildeᵀ * P + (Pᵀ * Atilde + Pᵀ * Atildeᵀ) =
      (Atilde * P + Pᵀ * Atilde) + (Atildeᵀ * P + Pᵀ * Atildeᵀ) := by abel
  rw [hcomb, hlyap_PV, hlyap_tr, ← two_smul ℝ (V + Vᵀ), smul_smul]
  norm_num
  rfl

/-- Proof part (i) of Corollary 2.1 (`main.tex:235-256`): `IsNscSystem Z G` is
solvable if and only if the Lyapunov-type matrix equation `Atilde * P + Pᵀ * Atilde = V + Vᵀ`
is solvable. -/
theorem exists_isNscSystem_iff_exists_lyapunov (Z G : Matrix (Fin n) (Fin k) ℝ) :
    (∃ A b, IsNscSystem Z G A b) ↔
      ∃ Atilde : Matrix (Fin n) (Fin n) ℝ,
        Atilde * ((Z - replicateColMat k (colMean Z)) * Zᵀ) +
            (Z * (Z - replicateColMat k (colMean Z))ᵀ) * Atilde =
          (G - replicateColMat k (colMean G)) * Zᵀ +
            Z * (G - replicateColMat k (colMean G))ᵀ := by
  constructor
  · rintro ⟨A, b, h⟩
    rw [isNscSystem_def] at h
    refine ⟨A + Aᵀ, ?_⟩
    simpa only [Matrix.mul_assoc] using h.1
  · rintro ⟨Atilde, hlyap⟩
    exact ⟨_, _, isNscSystem_of_lyapunovEq Z G Atilde hlyap⟩

/-- First-order necessary and sufficient condition (`main.tex:258-262`) for `Δx` to globally
minimize the convex quadratic model `quadApprox A b` when `A + Aᵀ` is positive semidefinite. -/
theorem isMinOn_quadApprox_iff_gradient_eq_zero {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : (A + Aᵀ).PosSemidef) (b Δx : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (quadApprox A b) Set.univ Δx ↔ gradient (quadApprox A b) Δx = 0 := by
  constructor
  · intro hmin
    have hfderiv : fderiv ℝ (quadApprox A b) Δx = 0 :=
      (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
    have hgrad : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (gradient (quadApprox A b) Δx) = 0 := by
      rw [(hasGradientAt_quadApprox A b Δx).hasFDerivAt.fderiv] at hfderiv
      simpa only [gradient_quadApprox] using hfderiv
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).map_eq_zero_iff.mp hgrad
  · intro hgrad x' _
    rw [gradient_quadApprox] at hgrad
    let H := (2 : ℝ) • (A + Aᵀ)
    have hH_symm : H.IsSymm := by ext i j; simp [H, add_comm]
    have hH_psd : H.PosSemidef := hA.smul (by norm_num : (0 : ℝ) ≤ 2)
    have hstat : b.ofLp + H *ᵥ Δx.ofLp = 0 := by
      have h0 := congrArg WithLp.ofLp hgrad
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.ofLp_toEuclideanCLM, ← smul_mulVec] at h0
      simpa [H, add_comm] using h0
    have hdiff := Optimization.qpObj_sub_eq hH_symm b.ofLp Δx.ofLp x'.ofLp
    rw [hstat, zero_dotProduct, zero_add] at hdiff
    have hnn : 0 ≤ (x'.ofLp - Δx.ofLp) ⬝ᵥ (H *ᵥ (x'.ofLp - Δx.ofLp)) := by
      simpa only [star_trivial] using hH_psd.dotProduct_mulVec_nonneg (x'.ofLp - Δx.ofLp)
    change quadApprox A b Δx ≤ quadApprox A b x'
    rw [quadApprox_eq_qpObj, quadApprox_eq_qpObj]
    change Optimization.qpObj H b.ofLp Δx.ofLp ≤ Optimization.qpObj H b.ofLp x'.ofLp
    linarith

/-- Corollary 2.1 (`main.tex:213-224`): if `Atilde` satisfies `IsPosQuadratic` and
`(Atilde, Δx)` satisfies `IsLyapunovStepSystem`, then `A := (1 / 4) • (Atilde + Atildeᵀ)` and
`b := colMean G - toEuclideanCLM (A + Aᵀ) (colMean Z)` define a best quadratic approximation in
the sense of Theorem 2.1, and `Δx` is the unique global minimizer of `quadApprox A b`
on `Set.univ`. -/
theorem cor_nsc_unique_step (hk : 0 < k) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n))
    (Atilde : Matrix (Fin n) (Fin n) ℝ) (Δx : EuclideanSpace ℝ (Fin n))
    (hpos : IsPosQuadratic Atilde)
    (hlyap : IsLyapunovStepSystem (samplePointMatrix σ z) (sampleGradMatrix f x σ z) Atilde Δx) :
    let A := (1 / 4 : ℝ) • (Atilde + Atildeᵀ)
    let b := colMean (sampleGradMatrix f x σ z) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) (colMean (samplePointMatrix σ z))
    IsBestQuadApprox f x σ z A b ∧
      IsMinOn (quadApprox A b) Set.univ Δx ∧
      ∀ x', IsMinOn (quadApprox A b) Set.univ x' → x' = Δx := by
  let Z := samplePointMatrix σ z
  let G := sampleGradMatrix f x σ z
  let A := (1 / 4 : ℝ) • (Atilde + Atildeᵀ)
  let b := colMean G - Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) (colMean Z)
  rw [isLyapunovStepSystem_def] at hlyap
  rcases hlyap with ⟨hstat, hlyapEq⟩
  have hNsc : IsNscSystem Z G A b := isNscSystem_of_lyapunovEq Z G Atilde hlyapEq
  have hbest : IsBestQuadApprox f x σ z A b :=
    (isBestQuadApprox_iff_isNscSystem hk f x σ z A b).mpr hNsc
  let H := Atilde + Atildeᵀ
  have hH_pos : H.PosDef := (isPosQuadratic_iff_add_transpose_posDef Atilde).mp hpos
  have hH_eq : (2 : ℝ) • (A + Aᵀ) = H := by
    ext i j
    simp only [A, H, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  have hquad_eq : ∀ x' : EuclideanSpace ℝ (Fin n),
      quadApprox A b x' = Optimization.qpObj H b.ofLp x'.ofLp := fun x' ↦ by
    rw [quadApprox_eq_qpObj, hH_eq]
  have hH_mul : H *ᵥ Δx.ofLp = -b.ofLp := by
    have h0 := congrArg WithLp.ofLp hstat
    simpa only [H, b, A, Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_neg] using h0
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH_pos.isUnit
  have hΔx_eq : Δx.ofLp = Optimization.qpUnconstrainedMin H b.ofLp := by
    rw [Optimization.qpUnconstrainedMin_def, ← Matrix.mulVec_neg, ← hH_mul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul H hdet, one_mulVec]
  refine ⟨hbest, ?_, ?_⟩
  · intro x' _
    change quadApprox A b Δx ≤ quadApprox A b x'
    rw [hquad_eq Δx, hquad_eq x', hΔx_eq]
    exact Optimization.isMin_qpUnconstrainedMin hH_pos b.ofLp (Set.mem_univ x'.ofLp)
  · intro x' hx'
    have hx'_qp : IsMinOn (Optimization.qpObj H b.ofLp) Set.univ x'.ofLp := fun v _ ↦ by
      change Optimization.qpObj H b.ofLp x'.ofLp ≤ Optimization.qpObj H b.ofLp v
      have hv : quadApprox A b x' ≤ quadApprox A b (WithLp.toLp 2 v) :=
        hx' (Set.mem_univ (WithLp.toLp 2 v))
      simpa only [hquad_eq] using hv
    have hx'_eq : x'.ofLp = Δx.ofLp :=
      (Optimization.eq_qpUnconstrainedMin_of_isMin hH_pos hx'_qp).trans hΔx_eq.symm
    exact WithLp.ofLp_injective _ hx'_eq

/-- Existence and uniqueness form of Corollary 2.1 (`main.tex:213-224`): given a
positive quadratic solution `Atilde` of the Lyapunov equation, there exists a unique search
direction `Δx` solving `IsLyapunovStepSystem` and uniquely minimizing `quadApprox A b`. -/
theorem cor_nsc_existsUnique_step (hk : 0 < k) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n))
    (Atilde : Matrix (Fin n) (Fin n) ℝ) (hpos : IsPosQuadratic Atilde)
    (hlyap :
      let Z := samplePointMatrix σ z
      let G := sampleGradMatrix f x σ z
      Atilde * ((Z - replicateColMat k (colMean Z)) * Zᵀ) +
          (Z * (Z - replicateColMat k (colMean Z))ᵀ) * Atilde =
        (G - replicateColMat k (colMean G)) * Zᵀ +
          Z * (G - replicateColMat k (colMean G))ᵀ) :
    let A := (1 / 4 : ℝ) • (Atilde + Atildeᵀ)
    let b := colMean (sampleGradMatrix f x σ z) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) (colMean (samplePointMatrix σ z))
    IsBestQuadApprox f x σ z A b ∧
      ∃! Δx : EuclideanSpace ℝ (Fin n),
        IsLyapunovStepSystem (samplePointMatrix σ z) (sampleGradMatrix f x σ z) Atilde Δx ∧
          IsMinOn (quadApprox A b) Set.univ Δx := by
  let Z := samplePointMatrix σ z
  let G := sampleGradMatrix f x σ z
  let A := (1 / 4 : ℝ) • (Atilde + Atildeᵀ)
  let b := colMean G - Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) (colMean Z)
  let H := Atilde + Atildeᵀ
  have hH_pos : H.PosDef := (isPosQuadratic_iff_add_transpose_posDef Atilde).mp hpos
  obtain ⟨Δx₀, hmin₀, _⟩ :=
    Optimization.existsUnique_isMinOn_qpObj_univ_of_posDef hH_pos b.ofLp
  have hΔx₀_eq : Δx₀ = Optimization.qpUnconstrainedMin H b.ofLp :=
    Optimization.eq_qpUnconstrainedMin_of_isMin hH_pos hmin₀
  let Δx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 Δx₀
  have hstat : Matrix.toEuclideanCLM (𝕜 := ℝ) H Δx = -b := by
    apply WithLp.ofLp_injective
    rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_neg]
    change H *ᵥ Δx₀ = -b.ofLp
    rw [hΔx₀_eq]
    exact Optimization.mulVec_qpUnconstrainedMin hH_pos b.ofLp
  have hsys : IsLyapunovStepSystem Z G Atilde Δx :=
    (isLyapunovStepSystem_def Z G Atilde Δx).mpr ⟨hstat, hlyap⟩
  obtain ⟨hbest, hmin, huniq⟩ := cor_nsc_unique_step hk f x σ z Atilde Δx hpos hsys
  refine ⟨hbest, Δx, ⟨hsys, hmin⟩, fun Δx' ⟨_, hmin'⟩ ↦ huniq Δx' hmin'⟩

/-- Generalization of Remark 1 (`main.tex:225-232`) to any trust-region radius `δ ≥ 0`:
for arbitrary `(A, b)` without positive definiteness, `quadApprox A b` attains a minimum on
the closed ball `Metric.closedBall 0 δ`. -/
theorem exists_trustRegion_minimizer_of_nonneg (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ Δx ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ,
      IsMinOn (quadApprox A b) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ) Δx :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) δ).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hδ⟩ (continuous_quadApprox A b).continuousOn

/-- Remark 1 (`main.tex:225-232`): for arbitrary `(A, b)` without positive
definiteness, `quadApprox A b` attains a minimum on the unit trust region
$D^n = \{x \in \mathbb{R}^n \mid \|x\| \le 1\}$. -/
theorem exists_trustRegion_minimizer (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    ∃ Δx ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      IsMinOn (quadApprox A b) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) Δx :=
  exists_trustRegion_minimizer_of_nonneg A b zero_le_one

/-- Combined trust-region step for Remark 1 (`main.tex:225-232`): for any
(possibly indefinite or negative definite) solution `Atilde` of the Lyapunov equation, `(A, b)` is
a best quadratic approximation and admits a minimizer on `Metric.closedBall 0 1`. -/
theorem exists_trustRegion_bestQuadApprox_of_lyapunov (hk : 0 < k)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (z : Fin k → EuclideanSpace ℝ (Fin n)) (Atilde : Matrix (Fin n) (Fin n) ℝ)
    (hlyap :
      let Z := samplePointMatrix σ z
      let G := sampleGradMatrix f x σ z
      Atilde * ((Z - replicateColMat k (colMean Z)) * Zᵀ) +
          (Z * (Z - replicateColMat k (colMean Z))ᵀ) * Atilde =
        (G - replicateColMat k (colMean G)) * Zᵀ +
          Z * (G - replicateColMat k (colMean G))ᵀ) :
    let A := (1 / 4 : ℝ) • (Atilde + Atildeᵀ)
    let b := colMean (sampleGradMatrix f x σ z) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) (colMean (samplePointMatrix σ z))
    IsBestQuadApprox f x σ z A b ∧
      ∃ Δx ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        IsMinOn (quadApprox A b) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) Δx :=
  ⟨(isBestQuadApprox_iff_isNscSystem hk f x σ z _ _).mpr
      (isNscSystem_of_lyapunovEq _ _ Atilde hlyap),
    exists_trustRegion_minimizer _ _⟩

end LyapunovStepAndTrustRegion

end Papers.arxiv_2308_09556
