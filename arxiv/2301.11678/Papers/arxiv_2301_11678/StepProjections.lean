module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Welzel, Raphael A. Hauser,
   "Approximating Higher-Order Derivative Tensors Using Secant Updates", arXiv:2301.11678 (v2),
   https://arxiv.org/abs/2301.11678, DOI: https://doi.org/10.1137/23M1549687 (SIAM J. Optim.
   2024). Original paper copyright (c) 2023-2024 Karl Welzel and Raphael A. Hauser, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Step-Projection Matrices and Window Products

Euclidean step-projection operators, ordered matrix window products, `n`-step orthogonal
annihilation, telescoping perturbation bounds, and convergence under `W k → 1` for
`arXiv:2301.11678v2`:

- **Step projections**: `orthComplProj`, `scaledStepProj`, and `conjStepProj`, with symmetry,
  idempotence, Pythagorean decomposition, rank-one subtraction formula, left-rescaling invariance,
  and operator `2`-norm bounds.
- **Window matrix products and projection convergence**: `windowMatProd`, orthogonal `n`-step
  annihilation, telescoping perturbation bounds, and `W k → 1` convergence
  (`projection_matrices_convergence`).

## Main declarations

- `Papers.«arxiv-2301.11678».orthComplProj`, `Papers.«arxiv-2301.11678».scaledStepProj`,
  `Papers.«arxiv-2301.11678».conjStepProj`,
  `Papers.«arxiv-2301.11678».norm_orthComplProj_toEuclideanLin_sq`,
  `Papers.«arxiv-2301.11678».norm_orthComplProj_le_one`,
  `Papers.«arxiv-2301.11678».scaledStepProj_inv_mul`,
  `Papers.«arxiv-2301.11678».conjStepProj_eq_one_sub`,
  `Papers.«arxiv-2301.11678».norm_conjStepProj_le_l2CondNumber`.
- `Papers.«arxiv-2301.11678».windowMatProd`,
  `Papers.«arxiv-2301.11678».windowMatProd_orthComplProj_eq_zero`,
  `Papers.«arxiv-2301.11678».norm_windowMatProd_sub_le`,
  `Papers.«arxiv-2301.11678».tendsto_scaledStepProj_sub`,
  `Papers.«arxiv-2301.11678».tendsto_conjStepProj_sub`,
  `Papers.«arxiv-2301.11678».projection_matrices_convergence`.

## Source correspondence

- `arXiv:2301.11678v2`, Section 5:
  - Eq. (5.1) and Eq. (5.2) (lines 501–520): `orthComplProj`, `scaledStepProj`,
    `windowMatProd`, `windowMatProd_orthComplProj_eq_zero`.
  - Section 5.3, Eq. (5.9) (lines 624–629): `scaledStepProj_inv_mul`,
    `conjStepProj`, `conjStepProj_eq_one_sub`, `norm_conjStepProj_le_l2CondNumber`.
  - Lemma 5.5, Eq. (5.10), and Eq. (5.16) (lines 632–652, 680–692): `tendsto_scaledStepProj_sub`,
    `tendsto_conjStepProj_sub`, `projection_matrices_convergence`, `norm_windowMatProd_sub_le`.
-/

public section

namespace Papers.arxiv_2301_11678

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### Hyperplane orthogonal complement and weighted step projections -/

section StepProjections
variable {n : ℕ}

private lemma toEuclideanLin_of_mul (u v y : EuclideanSpace ℝ (Fin n)) :
    (Matrix.of (fun i j ↦ u i * v j)).toEuclideanLin y = ⟪v, y⟫_ℝ • u := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_toEuclideanLin_transpose_left (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  have hAT : Aᵀ = Aᴴ := by ext i j; simp
  rw [hAT, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma norm_toEuclideanLin_le (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.cstar_norm_def]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x

private lemma toEuclideanLin_mul_nonsing_inv {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W)
    (x : EuclideanSpace ℝ (Fin n)) : W.toEuclideanLin (W⁻¹.toEuclideanLin x) = x := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.mul_nonsing_inv W (W.isUnit_iff_isUnit_det.mp hW)]; simp

/-- Orthogonal projection matrix `1 - (⟪u, u⟫_ℝ)⁻¹ • (u uᵀ)` onto `{u}ᗮ` (`1` when `u = 0`). -/
noncomputable def orthComplProj (u : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (⟪u, u⟫_ℝ)⁻¹ • Matrix.of (fun i j ↦ u i * u j)

theorem orthComplProj_def (u : EuclideanSpace ℝ (Fin n)) :
    orthComplProj u = 1 - (⟪u, u⟫_ℝ)⁻¹ • Matrix.of (fun i j ↦ u i * u j) := by rfl

@[simp, grind =] theorem orthComplProj_zero : orthComplProj (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  simp [orthComplProj_def]

/-- Nonzero scalar rescaling of `u` leaves `orthComplProj u` unchanged. -/
theorem orthComplProj_smul_of_ne_zero (u : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : c ≠ 0) :
    orthComplProj (c • u) = orthComplProj u := by
  have hcc : c * c ≠ 0 := mul_ne_zero hc hc
  have hmat : Matrix.of (fun i j ↦ (c • u) i * (c • u) j) =
      (c * c) • Matrix.of (fun i j ↦ u i * u j) := by
    ext i j; simp only [Matrix.of_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [orthComplProj_def, orthComplProj_def, real_inner_smul_left, real_inner_smul_right, hmat,
    ← mul_assoc, mul_inv, smul_smul]; congr 2; field_simp [hcc]

@[simp, grind =] theorem orthComplProj_transpose (u : EuclideanSpace ℝ (Fin n)) :
    (orthComplProj u)ᵀ = orthComplProj u := by
  rw [orthComplProj_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
  congr 2; ext i j; simp [mul_comm]

/-- The matrix `orthComplProj u` is symmetric for every `u`. -/
theorem isSymm_orthComplProj (u : EuclideanSpace ℝ (Fin n)) : (orthComplProj u).IsSymm :=
  orthComplProj_transpose u

/-- Conjugate transposition leaves the real symmetric matrix `orthComplProj u` unchanged. -/
theorem orthComplProj_conjTranspose (u : EuclideanSpace ℝ (Fin n)) :
    (orthComplProj u)ᴴ = orthComplProj u := by
  rw [show (orthComplProj u)ᴴ = (orthComplProj u)ᵀ by ext i j; simp, orthComplProj_transpose]

/-- Explicit action of `orthComplProj u` on `y : EuclideanSpace ℝ (Fin n)`. -/
theorem orthComplProj_toEuclideanLin_eq (u y : EuclideanSpace ℝ (Fin n)) :
    (orthComplProj u).toEuclideanLin y = y - (⟪u, y⟫_ℝ / ⟪u, u⟫_ℝ) • u := by
  rw [orthComplProj_def, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    toEuclideanLin_of_mul, smul_smul, div_eq_mul_inv, mul_comm]; simp

@[simp, grind =] theorem orthComplProj_toEuclideanLin_self (u : EuclideanSpace ℝ (Fin n)) :
    (orthComplProj u).toEuclideanLin u = 0 := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [orthComplProj_toEuclideanLin_eq, div_self (inner_self_ne_zero.mpr hu), one_smul, sub_self]

/-- Vectors orthogonal to `u` are fixed by `(orthComplProj u).toEuclideanLin`. -/
theorem orthComplProj_toEuclideanLin_of_inner_eq_zero {u y : EuclideanSpace ℝ (Fin n)}
    (h : ⟪u, y⟫_ℝ = 0) : (orthComplProj u).toEuclideanLin y = y := by
  rw [orthComplProj_toEuclideanLin_eq, h, zero_div, zero_smul, sub_zero]

/-- Image vectors of `(orthComplProj u).toEuclideanLin` are orthogonal to `u`. -/
theorem inner_orthComplProj_toEuclideanLin_eq_zero (u y : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (orthComplProj u).toEuclideanLin y⟫_ℝ = 0 := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [orthComplProj_toEuclideanLin_eq, inner_sub_right, real_inner_smul_right,
      div_mul_cancel₀ _ (inner_self_ne_zero.mpr hu), sub_self]

/-- Distance from `y` to `(orthComplProj u).toEuclideanLin y` for nonzero `u`. -/
theorem norm_sub_orthComplProj_toEuclideanLin {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖y - (orthComplProj u).toEuclideanLin y‖ = |⟪u, y⟫_ℝ| / ‖u‖ := by
  have hunorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [orthComplProj_toEuclideanLin_eq, real_inner_self_eq_norm_sq, sub_sub_cancel, norm_smul,
    Real.norm_eq_abs, abs_div, abs_sq]; field_simp [hunorm]

@[simp, grind =] theorem orthComplProj_mul_self (u : EuclideanSpace ℝ (Fin n)) :
    orthComplProj u * orthComplProj u = orthComplProj u := by
  apply Matrix.toEuclideanLin.injective; ext y : 1
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  exact orthComplProj_toEuclideanLin_of_inner_eq_zero
    (inner_orthComplProj_toEuclideanLin_eq_zero u y)

/-- **Pythagorean decomposition for `orthComplProj`**: for nonzero `u`,
`‖(orthComplProj u).toEuclideanLin y‖ ^ 2 + ⟪u, y⟫_ℝ ^ 2 / ‖u‖ ^ 2 = ‖y‖ ^ 2`. -/
theorem norm_orthComplProj_toEuclideanLin_sq {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖(orthComplProj u).toEuclideanLin y‖ ^ 2 + ⟪u, y⟫_ℝ ^ 2 / ‖u‖ ^ 2 = ‖y‖ ^ 2 := by
  set z := (orthComplProj u).toEuclideanLin y; set r := y - z
  have horth : ⟪z, r⟫_ℝ = 0 := by
    rw [show r = (⟪u, y⟫_ℝ / ⟪u, u⟫_ℝ) • u by simp [r, z, orthComplProj_toEuclideanLin_eq],
      real_inner_smul_right, real_inner_comm u z, inner_orthComplProj_toEuclideanLin_eq_zero,
      mul_zero]
  conv_rhs =>
    rw [(add_sub_cancel z y).symm, norm_add_sq_real z r, horth, mul_zero, add_zero,
      norm_sub_orthComplProj_toEuclideanLin hu y, div_pow, sq_abs]

/-- Unconditional squared contraction bound for `(orthComplProj u).toEuclideanLin`. -/
theorem norm_orthComplProj_toEuclideanLin_sq_le (u y : EuclideanSpace ℝ (Fin n)) :
    ‖(orthComplProj u).toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [← norm_orthComplProj_toEuclideanLin_sq hu y]
    linarith [div_nonneg (sq_nonneg ⟪u, y⟫_ℝ) (sq_nonneg ‖u‖)]

/-- Unconditional Euclidean norm contraction bound for `(orthComplProj u).toEuclideanLin`. -/
theorem norm_orthComplProj_toEuclideanLin_le (u y : EuclideanSpace ℝ (Fin n)) :
    ‖(orthComplProj u).toEuclideanLin y‖ ≤ ‖y‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_orthComplProj_toEuclideanLin_sq_le u y)

/-- The Euclidean operator `2`-norm of `orthComplProj u` is at most `1`. -/
theorem norm_orthComplProj_le_one (u : EuclideanSpace ℝ (Fin n)) : ‖orthComplProj u‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul, Matrix.toEuclideanCLM_apply]; exact norm_orthComplProj_toEuclideanLin_le u y

/-- Orthogonal projection matrix `orthComplProj (W⁻¹.toEuclideanLin s)` onto `{W⁻¹ s}ᗮ`. -/
noncomputable def scaledStepProj (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := orthComplProj (W⁻¹.toEuclideanLin s)

theorem scaledStepProj_def (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    scaledStepProj W s = orthComplProj (W⁻¹.toEuclideanLin s) := by rfl

@[simp, grind =] theorem scaledStepProj_one (s : EuclideanSpace ℝ (Fin n)) :
    scaledStepProj (1 : Matrix (Fin n) (Fin n) ℝ) s = orthComplProj s := by
  simp [scaledStepProj_def]

@[simp, grind =] theorem scaledStepProj_zero (W : Matrix (Fin n) (Fin n) ℝ) :
    scaledStepProj W 0 = 1 := by simp [scaledStepProj_def]

/-- The matrix `scaledStepProj W s` is symmetric. -/
theorem isSymm_scaledStepProj (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    (scaledStepProj W s).IsSymm := isSymm_orthComplProj _

@[simp, grind =] theorem scaledStepProj_transpose (W : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) : (scaledStepProj W s)ᵀ = scaledStepProj W s :=
  orthComplProj_transpose _

@[simp, grind =] theorem scaledStepProj_mul_self (W : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    scaledStepProj W s * scaledStepProj W s = scaledStepProj W s :=
  orthComplProj_mul_self _

/-- The Euclidean operator `2`-norm of `scaledStepProj W s` is at most `1`. -/
theorem norm_scaledStepProj_le_one (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    ‖scaledStepProj W s‖ ≤ 1 := norm_orthComplProj_le_one _

@[simp, grind =] theorem scaledStepProj_toEuclideanLin_inv_self (W : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    (scaledStepProj W s).toEuclideanLin (W⁻¹.toEuclideanLin s) = 0 :=
  orthComplProj_toEuclideanLin_self _

/-- **Left-rescaling invariance of `scaledStepProj`**: for nonsingular `W_star` and `W`, rescaling
`W` to `W_star⁻¹ * W` and `s` to `W_star⁻¹.toEuclideanLin s` leaves `scaledStepProj` invariant. -/
theorem scaledStepProj_inv_mul {W_star W : Matrix (Fin n) (Fin n) ℝ} (hW_star : IsUnit W_star)
    (hW : IsUnit W) (s : EuclideanSpace ℝ (Fin n)) :
    scaledStepProj (W_star⁻¹ * W) (W_star⁻¹.toEuclideanLin s) = scaledStepProj W s := by
  have hinv : (W_star⁻¹ * W)⁻¹ = W⁻¹ * W_star := Matrix.inv_eq_right_inv <| by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc W W⁻¹ W_star,
      Matrix.mul_nonsing_inv W (W.isUnit_iff_isUnit_det.mp hW), Matrix.one_mul,
      Matrix.nonsing_inv_mul W_star (W_star.isUnit_iff_isUnit_det.mp hW_star)]
  rw [scaledStepProj_def, scaledStepProj_def, hinv, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    toEuclideanLin_mul_nonsing_inv hW_star s]

/-- The conjugated oblique step-projection matrix `W * scaledStepProj W s * W⁻¹`. -/
noncomputable def conjStepProj (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := W * scaledStepProj W s * W⁻¹

theorem conjStepProj_def (W : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    conjStepProj W s = W * scaledStepProj W s * W⁻¹ := by rfl

@[simp, grind =] theorem conjStepProj_one (s : EuclideanSpace ℝ (Fin n)) :
    conjStepProj (1 : Matrix (Fin n) (Fin n) ℝ) s = orthComplProj s := by simp [conjStepProj_def]

/-- For nonsingular `W`, `conjStepProj W s` is idempotent. -/
theorem conjStepProj_mul_self {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W)
    (s : EuclideanSpace ℝ (Fin n)) : conjStepProj W s * conjStepProj W s = conjStepProj W s := by
  calc
    conjStepProj W s * conjStepProj W s
        = W * scaledStepProj W s * (W⁻¹ * W) * scaledStepProj W s * W⁻¹ := by
          simp only [conjStepProj_def, Matrix.mul_assoc]
    _ = W * (scaledStepProj W s * scaledStepProj W s) * W⁻¹ := by
          rw [Matrix.nonsing_inv_mul W (W.isUnit_iff_isUnit_det.mp hW), Matrix.mul_one,
            Matrix.mul_assoc W]
    _ = conjStepProj W s := by rw [scaledStepProj_mul_self, conjStepProj_def]

/-- **Rank-one subtraction formula for `conjStepProj`**: for nonsingular `W` and
`v = (W⁻¹)ᵀ.toEuclideanLin (W⁻¹.toEuclideanLin s)`,
`conjStepProj W s = 1 - (⟪v, s⟫_ℝ)⁻¹ • Matrix.of (fun i j ↦ s i * v j)`. -/
theorem conjStepProj_eq_one_sub {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W)
    (s : EuclideanSpace ℝ (Fin n)) :
    let v := (W⁻¹)ᵀ.toEuclideanLin (W⁻¹.toEuclideanLin s)
    conjStepProj W s = 1 - (⟪v, s⟫_ℝ)⁻¹ • Matrix.of (fun i j ↦ s i * v j) := by
  intro v; set u := W⁻¹.toEuclideanLin s
  have hvs : ⟪v, s⟫_ℝ = ⟪u, u⟫_ℝ := inner_toEuclideanLin_transpose_left W⁻¹ u s
  apply Matrix.toEuclideanLin.injective; ext y : 1
  have hvy : ⟪v, y⟫_ℝ = ⟪u, W⁻¹.toEuclideanLin y⟫_ℝ := inner_toEuclideanLin_transpose_left W⁻¹ u y
  rw [conjStepProj_def, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    LinearMap.comp_apply, scaledStepProj_def, orthComplProj_toEuclideanLin_eq, map_sub, map_smul,
    toEuclideanLin_mul_nonsing_inv hW y, toEuclideanLin_mul_nonsing_inv hW s, map_sub,
    LinearMap.sub_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_of_mul, smul_smul, hvs,
    hvy, div_eq_mul_inv, mul_comm]; simp [u]

/-- For nonsingular `W`, `(conjStepProj W s).toEuclideanLin` annihilates `s`. -/
theorem conjStepProj_toEuclideanLin_self {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W)
    (s : EuclideanSpace ℝ (Fin n)) : (conjStepProj W s).toEuclideanLin s = 0 := by
  rw [conjStepProj_eq_one_sub hW s]
  by_cases hs : s = 0
  · simp [hs]
  · have hu_ne : W⁻¹.toEuclideanLin s ≠ 0 := fun h0 ↦ hs <| by
      rw [← toEuclideanLin_mul_nonsing_inv hW s, h0, map_zero]
    have hvs : ⟪(W⁻¹)ᵀ.toEuclideanLin (W⁻¹.toEuclideanLin s), s⟫_ℝ ≠ 0 := by
      rw [inner_toEuclideanLin_transpose_left]; exact inner_self_ne_zero.mpr hu_ne
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_of_mul,
      smul_smul, inv_mul_cancel₀ hvs, one_smul]; simp

/-- Operator `2`-norm bound `‖conjStepProj W s‖ ≤ W.l2CondNumber`. -/
theorem norm_conjStepProj_le_l2CondNumber (W : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) : ‖conjStepProj W s‖ ≤ W.l2CondNumber := by
  rw [conjStepProj_def, Matrix.l2CondNumber_def]
  exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _))).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (norm_scaledStepProj_le_one W s) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring))

end StepProjections

/-! ### Ordered window matrix products -/

section WindowMatProd
variable {n : ℕ}

/-- Ordered left-to-right matrix product `M k₀ * M (k₀ + 1) * ⋯ * M (k₀ + m - 1)` of length `m`
starting at index `k₀`. -/
def windowMatProd (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k₀ m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((List.range m).map (fun j ↦ M (k₀ + j))).prod

theorem windowMatProd_def (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k₀ m : ℕ) :
    windowMatProd M k₀ m = ((List.range m).map (fun j ↦ M (k₀ + j))).prod := by rfl

@[simp, grind =] theorem windowMatProd_zero (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k₀ : ℕ) :
    windowMatProd M k₀ 0 = 1 := by simp [windowMatProd_def]

@[simp, grind =] theorem windowMatProd_one (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k₀ : ℕ) :
    windowMatProd M k₀ 1 = M k₀ := by simp [windowMatProd_def]

/-- Right-step recursion `windowMatProd M k₀ (m + 1) = windowMatProd M k₀ m * M (k₀ + m)`. -/
theorem windowMatProd_succ (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k₀ m : ℕ) :
    windowMatProd M k₀ (m + 1) = windowMatProd M k₀ m * M (k₀ + m) := by
  simp [windowMatProd_def, List.range_succ]

/-- Left-step recursion `windowMatProd M k₀ (m + 1) = M k₀ * windowMatProd M (k₀ + 1) m`. -/
theorem windowMatProd_succ_left (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k₀ m : ℕ) :
    windowMatProd M k₀ (m + 1) = M k₀ * windowMatProd M (k₀ + 1) m := by
  rw [windowMatProd_def, windowMatProd_def, List.range_succ_eq_map, List.map_cons, List.prod_cons,
    Nat.add_zero, List.map_map]; congr 2
  exact List.map_congr_left fun j _ ↦ congr_arg M (by omega)

/-- Submultiplicativity of the Euclidean operator `2`-norm on `windowMatProd`. -/
theorem norm_windowMatProd_le (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k₀ m : ℕ) :
    ‖windowMatProd M k₀ m‖ ≤ ∏ j ∈ Finset.range m, ‖M (k₀ + j)‖ := by
  induction m with
  | zero => rw [windowMatProd_zero, Finset.prod_range_zero]; exact Matrix.l2_opNorm_one_le
  | succ m ih =>
    rw [windowMatProd_succ, Finset.prod_range_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

/-- **Pairwise orthogonal `n`-step annihilation**: if `u 0, …, u (n - 1)` are nonzero pairwise
orthogonal vectors in `EuclideanSpace ℝ (Fin n)`, then the `n`-step ordered product of their
orthogonal complement projections `orthComplProj (u k)` vanishes. -/
theorem windowMatProd_orthComplProj_eq_zero {u : ℕ → EuclideanSpace ℝ (Fin n)}
    (hu_ne : ∀ i < n, u i ≠ 0) (hu_orth : ∀ i < n, ∀ j < n, i ≠ j → ⟪u i, u j⟫_ℝ = 0) :
    windowMatProd (fun k ↦ orthComplProj (u k)) 0 n = 0 := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ d =>
    have hann : ∀ m ≤ d + 1, ∀ i < m,
        (windowMatProd (fun k ↦ orthComplProj (u k)) 0 m).toEuclideanLin (u i) = 0 := by
      intro m hm; induction m with
      | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
      | succ m ih =>
        intro i hi
        rw [windowMatProd_succ, Nat.zero_add, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · rw [orthComplProj_toEuclideanLin_of_inner_eq_zero
            (hu_orth m (Nat.lt_of_succ_le hm) i (hlt.trans (Nat.lt_of_succ_le hm)) hlt.ne')]
          exact ih (Nat.le_of_succ_le hm) i hlt
        · rw [orthComplProj_toEuclideanLin_self, map_zero]
    let v : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun i ↦ u i.val
    have hv_li : LinearIndependent ℝ v :=
      linearIndependent_of_ne_zero_of_inner_eq_zero (fun i ↦ hu_ne i.val i.isLt)
        (fun i j hij ↦ hu_orth i.val i.isLt j.val j.isLt (Fin.val_ne_of_ne hij))
    have hv_span : Submodule.span ℝ (Set.range v) = ⊤ :=
      hv_li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
    apply Matrix.toEuclideanLin.injective; rw [map_zero]
    exact LinearMap.ext_on_range hv_span fun i ↦ hann (d + 1) le_rfl i.val i.isLt

/-- **Telescoping window-product perturbation bound**: if `‖A (k₀ + j)‖ ≤ B` and `‖C (k₀ + j)‖ ≤ B`
(with `0 ≤ B`) for every `j < m`, then `‖windowMatProd A k₀ m - windowMatProd C k₀ m‖` is bounded by
`∑ j ∈ Finset.range m, B ^ (m - 1) * ‖A (k₀ + j) - C (k₀ + j)‖`. -/
theorem norm_windowMatProd_sub_le {A C : ℕ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ} (hB : 0 ≤ B)
    {k₀ m : ℕ} (hA : ∀ j < m, ‖A (k₀ + j)‖ ≤ B) (hC : ∀ j < m, ‖C (k₀ + j)‖ ≤ B) :
    ‖windowMatProd A k₀ m - windowMatProd C k₀ m‖ ≤
      ∑ j ∈ Finset.range m, B ^ (m - 1) * ‖A (k₀ + j) - C (k₀ + j)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      set P_A := windowMatProd A k₀ (m + 1); set P_C := windowMatProd C k₀ (m + 1)
      have hdecomp : windowMatProd A k₀ (m + 2) - windowMatProd C k₀ (m + 2) =
          (P_A - P_C) * A (k₀ + (m + 1)) + P_C * (A (k₀ + (m + 1)) - C (k₀ + (m + 1))) := by
        rw [windowMatProd_succ A k₀ (m + 1), windowMatProd_succ C k₀ (m + 1), sub_mul, mul_sub]
        abel
      have hC_prod : ‖P_C‖ ≤ B ^ (m + 1) := (norm_windowMatProd_le C k₀ (m + 1)).trans <| by
        simpa using Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦
          hC j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
      have ih' := ih (fun j hj ↦ hA j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hC j (Nat.lt_succ_of_lt hj))
      simp only [Nat.add_sub_cancel] at ih' ⊢
      have hterm1 : ‖(P_A - P_C) * A (k₀ + (m + 1))‖ ≤
          ∑ j ∈ Finset.range (m + 1), B ^ (m + 1) * ‖A (k₀ + j) - C (k₀ + j)‖ :=
        (((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hA (m + 1) (Nat.lt_succ_self _)) (norm_nonneg _))).trans
          (mul_le_mul_of_nonneg_right ih' hB)).trans_eq <| by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hterm2 : ‖P_C * (A (k₀ + (m + 1)) - C (k₀ + (m + 1)))‖ ≤
          B ^ (m + 1) * ‖A (k₀ + (m + 1)) - C (k₀ + (m + 1))‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hC_prod (norm_nonneg _))
      rw [hdecomp, Finset.sum_range_succ]; exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

end WindowMatProd

/-! ### Asymptotic convergence of step-projection matrices -/

section ProjectionConvergence
variable {n : ℕ}

/-- Quantitative bound on `‖W⁻¹‖` and `‖W⁻¹ - 1‖` when `W` is nonsingular and `‖W - 1‖ < 1 / 2`. -/
theorem norm_inv_le_two_and_norm_inv_sub_one_le {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnit W) (hdist : ‖W - 1‖ < 1 / 2) : ‖W⁻¹‖ ≤ 2 ∧ ‖W⁻¹ - 1‖ ≤ 2 * ‖W - 1‖ := by
  set c1 : ℝ := ‖(1 : Matrix (Fin n) (Fin n) ℝ)⁻¹‖
  have hc1_le : c1 ≤ 1 := by dsimp only [c1]; rw [inv_one]; exact Matrix.l2_opNorm_one_le
  have hprod : c1 * ‖W - 1‖ < 1 / 2 :=
    (mul_le_mul_of_nonneg_right hc1_le (norm_nonneg _)).trans_lt (by rwa [one_mul])
  have hlt1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)⁻¹‖ * ‖W - 1‖ < 1 := by
    change c1 * ‖W - 1‖ < 1; linarith
  have hbanach : ‖W⁻¹‖ ≤ c1 / (1 - c1 * ‖W - 1‖) := by
    have hb := (Matrix.isUnit_add_and_l2_opNorm_inv_le isUnit_one hlt1).2
    rwa [add_sub_cancel] at hb
  have hden : 1 / 2 ≤ 1 - c1 * ‖W - 1‖ := by linarith
  have hinv_le : ‖W⁻¹‖ ≤ 2 :=
    hbanach.trans ((div_le_div₀ zero_le_one hc1_le (by norm_num) hden).trans_eq (by norm_num))
  have hid : W⁻¹ - 1 = -(W - 1) * W⁻¹ := by
    rw [neg_sub, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_nonsing_inv W (W.isUnit_iff_isUnit_det.mp hW)]
  exact ⟨hinv_le, (congr_arg norm hid).trans_le (((norm_mul_le _ _).trans_eq
    (by rw [norm_neg])).trans ((mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)).trans_eq
      (mul_comm _ _)))⟩

private lemma norm_orthComplProj_sub_le_of_norm_eq_one {w₁ w₂ : EuclideanSpace ℝ (Fin n)}
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) : ‖orthComplProj w₁ - orthComplProj w₂‖ ≤ 2 * ‖w₁ - w₂‖ := by
  have h1 : ⟪w₁, w₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw₁, one_pow]
  have h2 : ⟪w₂, w₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw₂, one_pow]
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [Matrix.toEuclideanCLM_apply, map_sub, LinearMap.sub_apply, orthComplProj_toEuclideanLin_eq,
    orthComplProj_toEuclideanLin_eq, h1, h2, div_one, div_one,
    show y - ⟪w₁, y⟫_ℝ • w₁ - (y - ⟪w₂, y⟫_ℝ • w₂) =
      ⟪w₂ - w₁, y⟫_ℝ • w₂ + ⟪w₁, y⟫_ℝ • (w₂ - w₁) by rw [inner_sub_left, sub_smul, smul_sub]; abel]
  have hcs1 : |⟪w₂ - w₁, y⟫_ℝ| * ‖w₂‖ ≤ ‖w₁ - w₂‖ * ‖y‖ := by
    rw [hw₂, mul_one, norm_sub_rev w₁ w₂]; exact abs_real_inner_le_norm _ _
  have hcs2 : |⟪w₁, y⟫_ℝ| * ‖w₂ - w₁‖ ≤ ‖y‖ * ‖w₁ - w₂‖ := by
    rw [norm_sub_rev w₂ w₁]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa [hw₁] using abs_real_inner_le_norm w₁ y
  have htri := norm_add_le (⟪w₂ - w₁, y⟫_ℝ • w₂) (⟪w₁, y⟫_ℝ • (w₂ - w₁))
  simp only [norm_smul, Real.norm_eq_abs] at htri
  linarith

private lemma norm_orthComplProj_sub_le_eight_mul {u v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (huv : ‖u - v‖ ≤ 1 / 2) : ‖orthComplProj u - orthComplProj v‖ ≤ 8 * ‖u - v‖ := by
  have hu_ge : 1 / 2 ≤ ‖u‖ := by have htri := norm_le_insert u v; rw [hv] at htri; linarith
  have hu_pos : 0 < ‖u‖ := by linarith
  let w := ‖u‖⁻¹ • u
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
  have habs : |1 - ‖u‖| ≤ ‖u - v‖ := by rw [← hv, abs_sub_comm]; exact abs_norm_sub_norm_le u v
  have hinv_le : ‖u‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ hu_pos (by norm_num)]; linarith
  have hwv : ‖w - v‖ ≤ 4 * ‖u - v‖ := by
    rw [show w - v = ‖u‖⁻¹ • ((u - v) + (1 - ‖u‖) • v) by
      simp only [w, smul_add, smul_sub, sub_smul, one_smul, smul_smul, inv_mul_cancel₀ hu_pos.ne']
      abel, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos)]
    refine (mul_le_mul hinv_le (norm_add_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one]; linarith
  rw [(orthComplProj_smul_of_ne_zero u (inv_ne_zero hu_pos.ne')).symm]
  exact (norm_orthComplProj_sub_le_of_norm_eq_one hw_norm hv).trans (by linarith)

/-- **Asymptotic convergence of scaled step-projection matrices**: if nonsingular `W k → 1`, then
`‖scaledStepProj (W k) (s k) - orthComplProj (s k)‖ → 0` for every step sequence `s`. -/
theorem tendsto_scaledStepProj_sub {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : ∀ k, IsUnit (W k))
    (hlim : Filter.Tendsto W Filter.atTop (nhds 1)) (s : ℕ → EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun k ↦ ‖scaledStepProj (W k) (s k) - orthComplProj (s k)‖)
      Filter.atTop (nhds 0) := by
  have hnormW := tendsto_iff_norm_sub_tendsto_zero.mp hlim
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hnormW.const_mul 16)
  refine (hnormW.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun k hk ↦ ?_
  have hinv := (norm_inv_le_two_and_norm_inv_sub_one_le (hW k) (by linarith)).2
  by_cases hs : s k = 0
  · rw [hs, scaledStepProj_zero, orthComplProj_zero, sub_self, norm_zero]; positivity
  · have hsnorm : 0 < ‖s k‖ := norm_pos_iff.mpr hs
    have hs_inv : ‖s k‖⁻¹ ≠ 0 := inv_ne_zero hsnorm.ne'
    let v := ‖s k‖⁻¹ • s k
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsnorm), inv_mul_cancel₀ hsnorm.ne']
    have huv_le : ‖(W k)⁻¹.toEuclideanLin v - v‖ ≤ ‖(W k)⁻¹ - 1‖ := by
      rw [show (W k)⁻¹.toEuclideanLin v - v = ((W k)⁻¹ - 1).toEuclideanLin v by
        rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]]
      exact (norm_toEuclideanLin_le ((W k)⁻¹ - 1) v).trans_eq (by rw [hv, mul_one])
    rw [← show orthComplProj ((W k)⁻¹.toEuclideanLin v) = scaledStepProj (W k) (s k) by
        dsimp only [v]; rw [map_smul, orthComplProj_smul_of_ne_zero _ hs_inv, scaledStepProj_def],
      (orthComplProj_smul_of_ne_zero (s k) hs_inv).symm]
    have h8 := norm_orthComplProj_sub_le_eight_mul hv (huv_le.trans (by linarith))
    linarith [h8.trans (mul_le_mul_of_nonneg_left huv_le (by norm_num))]

/-- **Asymptotic convergence of conjugated step-projection matrices**: if nonsingular `W k → 1`,
then `‖conjStepProj (W k) (s k) - orthComplProj (s k)‖ → 0` for every step sequence `s`. -/
theorem tendsto_conjStepProj_sub {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : ∀ k, IsUnit (W k))
    (hlim : Filter.Tendsto W Filter.atTop (nhds 1)) (s : ℕ → EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun k ↦ ‖conjStepProj (W k) (s k) - orthComplProj (s k)‖)
      Filter.atTop (nhds 0) := by
  have hnormW := tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hP := tendsto_scaledStepProj_sub hW hlim s
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using (hnormW.const_mul 4).add (hP.const_mul 2))
  refine (hnormW.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun k hk ↦ ?_
  obtain ⟨hinv_le, hinv_sub⟩ := norm_inv_le_two_and_norm_inv_sub_one_le (hW k) hk
  set P := scaledStepProj (W k) (s k); set P_star := orthComplProj (s k)
  have h1 : ‖(W k - 1) * P * (W k)⁻¹‖ ≤ 2 * ‖W k - 1‖ :=
    ((norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) hinv_le (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).trans <| (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_scaledStepProj_le_one _ _) (norm_nonneg _))
        (by norm_num)).trans_eq (by ring)
  have h2 : ‖(P - P_star) * (W k)⁻¹‖ ≤ 2 * ‖P - P_star‖ :=
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _))).trans_eq
      (mul_comm _ _)
  have h3 : ‖P_star * ((W k)⁻¹ - 1)‖ ≤ 2 * ‖W k - 1‖ :=
    ((norm_mul_le _ _).trans (mul_le_mul (norm_orthComplProj_le_one _) hinv_sub (norm_nonneg _)
      zero_le_one)).trans_eq (one_mul _)
  rw [show conjStepProj (W k) (s k) - P_star =
      (W k - 1) * P * (W k)⁻¹ + (P - P_star) * (W k)⁻¹ + P_star * ((W k)⁻¹ - 1) by
    rw [conjStepProj_def]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel]
  linarith [norm_add_le ((W k - 1) * P * (W k)⁻¹ + (P - P_star) * (W k)⁻¹) (P_star * ((W k)⁻¹ - 1)),
    norm_add_le ((W k - 1) * P * (W k)⁻¹) ((P - P_star) * (W k)⁻¹)]

/-- **Joint convergence of scaled and conjugated step-projection matrices** as `W k → 1`. -/
theorem projection_matrices_convergence {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : ∀ k, IsUnit (W k))
    (hlim : Filter.Tendsto W Filter.atTop (nhds 1)) (s : ℕ → EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun k ↦ ‖scaledStepProj (W k) (s k) - orthComplProj (s k)‖)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ ‖conjStepProj (W k) (s k) - orthComplProj (s k)‖)
        Filter.atTop (nhds 0) :=
  ⟨tendsto_scaledStepProj_sub hW hlim s, tendsto_conjStepProj_sub hW hlim s⟩

end ProjectionConvergence

end Papers.arxiv_2301_11678
