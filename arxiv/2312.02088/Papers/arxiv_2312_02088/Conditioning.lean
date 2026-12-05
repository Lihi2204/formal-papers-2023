module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Petrov, Nikolai Zamarashkin,
   "Sufficient recovery conditions for noise-buried low rank tensors", arXiv:2312.02088v2,
   https://arxiv.org/abs/2312.02088. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2312_02088.Defs
/-!
# Condition Number Bounds, Two-Column Unit-Norm SVD, and Conditioned Basis Approximation
This module formalizes the conditioning lemmas and the conditioned rank-two orthonormal basis
approximation theorem of `arXiv:2312.02088v2` (Section 4, Lemmas 4.2, 4.3, 4.4, and Theorem 4.2)
inside `namespace Papers.arxiv_2312_02088`.
## Main declarations
* `Papers.arxiv_2312_02088.norm_toLp_sq_eq_dotProduct_self`,
  `Papers.arxiv_2312_02088.inner_toLp_eq_dotProduct`,
  `Papers.arxiv_2312_02088.norm_normalize_sub_normalize_le`,
  `Papers.arxiv_2312_02088.abs_approx_cosine_sub_le`,
  `Papers.arxiv_2312_02088.abs_approx_cosine_dotProduct_sub_le`:
  Lemma 4.2 (`\label{lemma:acosine}`).
* `Papers.arxiv_2312_02088.transpose_mul_self_unitCols`,
  `Papers.arxiv_2312_02088.singularValue_zero_unitCols`,
  `Papers.arxiv_2312_02088.singularValue_one_unitCols`,
  `Papers.arxiv_2312_02088.abs_dotProduct_iteratedKroneckerVec_le_mode`,
  `Papers.arxiv_2312_02088.cond2_kroneckerFactorMatrix_le_modeFactorMatrix`:
  Lemma 4.3 (`\label{lemma:cond}`).
* `Papers.arxiv_2312_02088.dotProduct_add_sub_of_unit`,
  `Papers.arxiv_2312_02088.twoColMatrix`, `Papers.arxiv_2312_02088.twoColUnitSVD`,
  `Papers.arxiv_2312_02088.isCompactSVD_twoColUnitSVD`,
  `Papers.arxiv_2312_02088.isOrderedThinSVD_twoColUnitSVD`,
  `Papers.arxiv_2312_02088.paramVecPos`, `Papers.arxiv_2312_02088.paramVecNeg`:
  Lemma 4.4 and `\label{eq:parrank2norm}`.
* `Papers.arxiv_2312_02088.subsetKroneckerVec`,
  `Papers.arxiv_2312_02088.dotProduct_subsetKroneckerVec`,
  `Papers.arxiv_2312_02088.exists_q2Omega_approx_of_mem_q2Infty`,
  `Papers.arxiv_2312_02088.exists_q2Omega_approx_of_mem_q2Set`:
  Theorem 4.2 (`\label{th:condappr}`).
## Source correspondence
* `article.tex`, Section 4, Lemma 4.2 (`\label{lemma:acosine}`,
  lines 295–312), Lemma 4.3 (`\label{lemma:cond}`, lines 315–334), Lemma 4.4
  (`\label{eq:parrank2norm}`, lines 337–378), and Theorem 4.2 (`\label{th:condappr}`,
  `\label{eq:tailtoalpha}`, `\label{eq:cosdiff1}`, lines 381–476).
-/
public section
namespace Papers.arxiv_2312_02088
open Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius Pointwise
/-! ### 1. Lemma 4.2: Approximate Cosine (`\label{lemma:acosine}`, `article.tex:295-312`) -/
section ApproxCosine
/-- Bridge between Euclidean norm squared on `WithLp 2 (Fin m → ℝ)` and `dotProduct`. -/
theorem norm_toLp_sq_eq_dotProduct_self {m : ℕ} (v : Fin m → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
/-- Bridge between Euclidean inner product on `WithLp 2 (Fin m → ℝ)` and `dotProduct`. -/
theorem inner_toLp_eq_dotProduct {m : ℕ} (u v : Fin m → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = dotProduct u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; exact dotProduct_comm v u
/-- Normalized vector perturbation bound (`article.tex:307-311`): for nonzero
$x, \hat{x} \in \mathbb{R}^m$ satisfying $\|x - \hat{x}\|_2 \le \eta_x \|x\|_2$,
$\|x / \|x\|_2 - \hat{x} / \|\hat{x}\|_2\|_2 \le 2 \eta_x$. -/
theorem norm_normalize_sub_normalize_le {m : ℕ} {x xhat : EuclideanSpace ℝ (Fin m)} {η_x : ℝ}
    (hx : x ≠ 0) (hxhat : xhat ≠ 0) (hη : ‖x - xhat‖ ≤ η_x * ‖x‖) :
    ‖(‖x‖⁻¹ • x) - (‖xhat‖⁻¹ • xhat)‖ ≤ 2 * η_x := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hxhat_pos : 0 < ‖xhat‖ := norm_pos_iff.mpr hxhat
  have hdecomp : (‖x‖⁻¹ • x) - (‖xhat‖⁻¹ • xhat) =
      ‖x‖⁻¹ • (x - xhat) + (‖x‖⁻¹ - ‖xhat‖⁻¹) • xhat := by rw [smul_sub, sub_smul]; abel
  have h1 : ‖‖x‖⁻¹ • (x - xhat)‖ ≤ η_x := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_le_iff₀ hx_pos, mul_comm]; exact hη
  have h2 : ‖(‖x‖⁻¹ - ‖xhat‖⁻¹) • xhat‖ ≤ η_x := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul : |‖x‖⁻¹ - ‖xhat‖⁻¹| * ‖xhat‖ = |‖x‖ - ‖xhat‖| / ‖x‖ := by
      have hid : (‖x‖⁻¹ - ‖xhat‖⁻¹) * ‖xhat‖ = (‖xhat‖ - ‖x‖) / ‖x‖ := by
        have hx0 : ‖x‖ ≠ 0 := hx_pos.ne'; have hxh0 : ‖xhat‖ ≠ 0 := hxhat_pos.ne'; field_simp
      calc |‖x‖⁻¹ - ‖xhat‖⁻¹| * ‖xhat‖
          = |‖x‖⁻¹ - ‖xhat‖⁻¹| * |‖xhat‖| := by rw [abs_of_pos hxhat_pos]
        _ = |(‖x‖⁻¹ - ‖xhat‖⁻¹) * ‖xhat‖| := (abs_mul _ _).symm
        _ = |‖x‖ - ‖xhat‖| / ‖x‖ := by rw [hid, abs_div, abs_of_pos hx_pos, abs_sub_comm]
    rw [hmul, div_le_iff₀ hx_pos]; exact (abs_norm_sub_norm_le x xhat).trans hη
  rw [hdecomp]; linarith [norm_add_le (‖x‖⁻¹ • (x - xhat)) ((‖x‖⁻¹ - ‖xhat‖⁻¹) • xhat)]

/-- **Lemma 4.2 (Approximate cosine, `\label{lemma:acosine}`, `article.tex:295-300`)**:
if nonzero vectors $x, y, \hat{x}, \hat{y} \in \mathbb{R}^m$ satisfy
$\|x - \hat{x}\|_2 \le \eta_x \|x\|_2$ and $\|y - \hat{y}\|_2 \le \eta_y \|y\|_2$, then
$|\langle x, y \rangle / (\|x\|_2 \|y\|_2) -
  \langle \hat{x}, \hat{y} \rangle / (\|\hat{x}\|_2 \|\hat{y}\|_2)| \le 2 \eta_x + 2 \eta_y$. -/
theorem abs_approx_cosine_sub_le {m : ℕ} {x y xhat yhat : EuclideanSpace ℝ (Fin m)} {η_x η_y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxhat : xhat ≠ 0) (hyhat : yhat ≠ 0)
    (hηx : ‖x - xhat‖ ≤ η_x * ‖x‖) (hηy : ‖y - yhat‖ ≤ η_y * ‖y‖) :
    |(⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)) - (⟪xhat, yhat⟫_ℝ / (‖xhat‖ * ‖yhat‖))| ≤ 2 * η_x + 2 * η_y := by
  let u : EuclideanSpace ℝ (Fin m) := ‖x‖⁻¹ • x; let v : EuclideanSpace ℝ (Fin m) := ‖y‖⁻¹ • y
  let uhat : EuclideanSpace ℝ (Fin m) := ‖xhat‖⁻¹ • xhat
  let vhat : EuclideanSpace ℝ (Fin m) := ‖yhat‖⁻¹ • yhat
  have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have huhat_norm : ‖uhat‖ = 1 := by
    simp [uhat, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxhat)]
  have huv : ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) = ⟪u, v⟫_ℝ := by
    simp only [u, v, real_inner_smul_left, real_inner_smul_right]; ring
  have huvhat : ⟪xhat, yhat⟫_ℝ / (‖xhat‖ * ‖yhat‖) = ⟪uhat, vhat⟫_ℝ := by
    simp only [uhat, vhat, real_inner_smul_left, real_inner_smul_right]; ring
  have hdiff : ⟪u, v⟫_ℝ - ⟪uhat, vhat⟫_ℝ = ⟪u - uhat, v⟫_ℝ + ⟪uhat, v - vhat⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [huv, huvhat, hdiff]
  calc |⟪u - uhat, v⟫_ℝ + ⟪uhat, v - vhat⟫_ℝ|
      ≤ |⟪u - uhat, v⟫_ℝ| + |⟪uhat, v - vhat⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖u - uhat‖ * ‖v‖ + ‖uhat‖ * ‖v - vhat‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ = ‖u - uhat‖ + ‖v - vhat‖ := by rw [hv_norm, huhat_norm, mul_one, one_mul]
    _ ≤ 2 * η_x + 2 * η_y := add_le_add (norm_normalize_sub_normalize_le hx hxhat hηx)
        (norm_normalize_sub_normalize_le hy hyhat hηy)
/-- Coordinate `dotProduct` form of `norm_normalize_sub_normalize_le` on `Fin m → ℝ`. -/
theorem norm_toLp_normalize_sub_le {m : ℕ} {x xhat : Fin m → ℝ} {η_x : ℝ}
    (hx : x ≠ 0) (hxhat : xhat ≠ 0)
    (hη : ‖WithLp.toLp 2 (x - xhat)‖ ≤ η_x * ‖WithLp.toLp 2 x‖) :
    ‖WithLp.toLp 2 (‖WithLp.toLp 2 x‖⁻¹ • x - ‖WithLp.toLp 2 xhat‖⁻¹ • xhat)‖ ≤ 2 * η_x := by
  have hx' : WithLp.toLp 2 x ≠ 0 := fun h ↦ hx (by simpa using congrArg WithLp.ofLp h)
  have hxhat' : WithLp.toLp 2 xhat ≠ 0 := fun h ↦ hxhat (by simpa using congrArg WithLp.ofLp h)
  simpa using norm_normalize_sub_normalize_le hx' hxhat' hη
/-- Coordinate `dotProduct` form of **Lemma 4.2 (`\label{lemma:acosine}`)** on `Fin m → ℝ`. -/
theorem abs_approx_cosine_dotProduct_sub_le {m : ℕ} {x y xhat yhat : Fin m → ℝ} {η_x η_y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxhat : xhat ≠ 0) (hyhat : yhat ≠ 0)
    (hηx : ‖WithLp.toLp 2 (x - xhat)‖ ≤ η_x * ‖WithLp.toLp 2 x‖)
    (hηy : ‖WithLp.toLp 2 (y - yhat)‖ ≤ η_y * ‖WithLp.toLp 2 y‖) :
    |(dotProduct x y / (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖)) -
      (dotProduct xhat yhat / (‖WithLp.toLp 2 xhat‖ * ‖WithLp.toLp 2 yhat‖))| ≤
      2 * η_x + 2 * η_y := by
  have hx' : WithLp.toLp 2 x ≠ 0 := fun h ↦ hx (by simpa using congrArg WithLp.ofLp h)
  have hy' : WithLp.toLp 2 y ≠ 0 := fun h ↦ hy (by simpa using congrArg WithLp.ofLp h)
  have hxhat' : WithLp.toLp 2 xhat ≠ 0 := fun h ↦ hxhat (by simpa using congrArg WithLp.ofLp h)
  have hyhat' : WithLp.toLp 2 yhat ≠ 0 := fun h ↦ hyhat (by simpa using congrArg WithLp.ofLp h)
  rw [← inner_toLp_eq_dotProduct x y, ← inner_toLp_eq_dotProduct xhat yhat]
  exact abs_approx_cosine_sub_le hx' hy' hxhat' hyhat' hηx hηy

end ApproxCosine

/-! ### 2. Lemma 4.3: Kronecker vs. Mode Factor Condition Number (`\label{lemma:cond}`) -/

section KroneckerCondBound

/-- The two-column matrix $\begin{bmatrix} c_1 & c_2 \end{bmatrix} \in \mathbb{R}^{M \times 2}$. -/
def twoColMatrix {M : ℕ} (c₁ c₂ : Fin M → ℝ) : Matrix (Fin M) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then c₁ i else c₂ i
theorem twoColMatrix_def {M : ℕ} (c₁ c₂ : Fin M → ℝ) :
    twoColMatrix c₁ c₂ = Matrix.of fun i j ↦ if j = 0 then c₁ i else c₂ i := by rfl
@[simp] theorem twoColMatrix_apply_zero {M : ℕ} (c₁ c₂ : Fin M → ℝ) (i : Fin M) :
    twoColMatrix c₁ c₂ i 0 = c₁ i := by rfl
@[simp] theorem twoColMatrix_apply_one {M : ℕ} (c₁ c₂ : Fin M → ℝ) (i : Fin M) :
    twoColMatrix c₁ c₂ i 1 = c₂ i := by rfl
/-- Any $M \times 2$ matrix coincides with `twoColMatrix` of its two columns. -/
theorem eq_twoColMatrix_cols {M : ℕ} (C : Matrix (Fin M) (Fin 2) ℝ) :
    C = twoColMatrix (fun i ↦ C i 0) (fun i ↦ C i 1) := by ext i j; fin_cases j <;> rfl
/-- `modeFactorMatrix` is `twoColMatrix` of the mode-$s$ factor vectors. -/
theorem modeFactorMatrix_eq_twoColMatrix {d : ℕ} {m : Fin d → ℕ}
    (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) (s : Fin d) :
    modeFactorMatrix w₁ w₂ s = twoColMatrix (w₁ s) (w₂ s) := by
  rw [modeFactorMatrix_def, twoColMatrix_def]
/-- `kroneckerFactorMatrix` is `twoColMatrix` of the iterated Kronecker vectors. -/
theorem kroneckerFactorMatrix_eq_twoColMatrix {d : ℕ} {m : Fin d → ℕ}
    (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) :
    kroneckerFactorMatrix w₁ w₂ =
      twoColMatrix (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂) := by
  rw [kroneckerFactorMatrix_def, twoColMatrix_def]

/-- Gram matrix of a two-column matrix with unit-norm columns (`article.tex:319-329`):
$C^T C = \begin{bmatrix} 1 & \gamma \\ \gamma & 1 \end{bmatrix}$ where $\gamma = c_1 \cdot c_2$. -/
theorem transpose_mul_self_unitCols {M : ℕ} {C : Matrix (Fin M) (Fin 2) ℝ}
    (hc₁ : dotProduct (fun i ↦ C i 0) (fun i ↦ C i 0) = 1)
    (hc₂ : dotProduct (fun i ↦ C i 1) (fun i ↦ C i 1) = 1) :
    Cᵀ * C = !![1, dotProduct (fun i ↦ C i 0) (fun i ↦ C i 1);
                dotProduct (fun i ↦ C i 0) (fun i ↦ C i 1), 1] := by
  ext i j; fin_cases i <;> fin_cases j
  · simpa [Matrix.mul_apply, dotProduct] using hc₁
  · simp [Matrix.mul_apply, dotProduct]
  · simp [Matrix.mul_apply, dotProduct, mul_comm]
  · simpa [Matrix.mul_apply, dotProduct] using hc₂
private lemma sq_singularValue_of_transpose_mul_self_eq {M : ℕ}
    {C : Matrix (Fin M) (Fin 2) ℝ} {γ : ℝ} (hgram : Cᵀ * C = !![1, γ; γ, 1]) :
    C.singularValue 0 ^ 2 = 1 + |γ| ∧ C.singularValue 1 ^ 2 = 1 - |γ| := by
  let s : ℝ := if 0 ≤ γ then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_mul : s * γ = |γ| := by
    dsimp only [s]; split_ifs with h <;>
      [rw [one_mul, abs_of_nonneg h]; rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]]
  have hsqrt2_sq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦
    if k = 0 then WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, s * (Real.sqrt 2)⁻¹]
    else WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, -s * (Real.sqrt 2)⁻¹]
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro k₁ k₂; fin_cases k₁ <;> fin_cases k₂ <;>
      simp only [v, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
        one_ne_zero, zero_ne_one, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;> (ring_nf; rw [hsqrt2_sq, hs_sq]) <;> ring
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Fintype.card (Fin 2) :=
    finrank_euclideanSpace
  let b0 := basisOfOrthonormalOfCardEqFinrank hv_ortho hcard.symm
  have hb0 : ∀ k, b0 k = v k := fun k ↦ by simp [b0]
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    b0.toOrthonormalBasis (by rw [show (⇑b0) = v from funext hb0]; exact hv_ortho)
  have hb_apply : ∀ k, b k = v k := fun k ↦ by simp [b, hb0]
  let μ : Fin 2 → ℝ := ![1 + |γ|, 1 - |γ|]
  have hanti : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [μ]; linarith [abs_nonneg γ]
  have heig : ∀ k : Fin 2,
      (LinearMap.adjoint (toEuclideanLin C) ∘ₗ toEuclideanLin C) (b k) = (μ k : ℝ) • b k := by
    intro k; rw [hb_apply, LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hmul : Cᵀ.toEuclideanLin (C.toEuclideanLin (v k)) = (Cᵀ * C).toEuclideanLin (v k) := by
      ext j; exact congrFun (Matrix.mulVec_mulVec (v k).ofLp Cᵀ C) j
    rw [hmul, hgram]; ext j; fin_cases k <;> fin_cases j <;>
      simp only [v, μ, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
        one_ne_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.empty_val', Pi.smul_apply, smul_eq_mul]
    · linear_combination (Real.sqrt 2)⁻¹ * hs_mul
    · linear_combination -((Real.sqrt 2)⁻¹ * γ) * hs_sq + (s * (Real.sqrt 2)⁻¹) * hs_mul
    · linear_combination -(Real.sqrt 2)⁻¹ * hs_mul
    · linear_combination -((Real.sqrt 2)⁻¹ * γ) * hs_sq + (s * (Real.sqrt 2)⁻¹) * hs_mul
  exact ⟨(toEuclideanLin C).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti heig 0,
    (toEuclideanLin C).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti heig 1⟩

/-- Squared largest singular value of a two-column matrix with unit-norm columns. -/
theorem sq_singularValue_zero_unitCols {M : ℕ} {C : Matrix (Fin M) (Fin 2) ℝ}
    (hc₁ : dotProduct (fun i ↦ C i 0) (fun i ↦ C i 0) = 1)
    (hc₂ : dotProduct (fun i ↦ C i 1) (fun i ↦ C i 1) = 1) :
    C.singularValue 0 ^ 2 = 1 + |dotProduct (fun i ↦ C i 0) (fun i ↦ C i 1)| :=
  (sq_singularValue_of_transpose_mul_self_eq (transpose_mul_self_unitCols hc₁ hc₂)).1
/-- Squared second singular value of a two-column matrix with unit-norm columns. -/
theorem sq_singularValue_one_unitCols {M : ℕ} {C : Matrix (Fin M) (Fin 2) ℝ}
    (hc₁ : dotProduct (fun i ↦ C i 0) (fun i ↦ C i 0) = 1)
    (hc₂ : dotProduct (fun i ↦ C i 1) (fun i ↦ C i 1) = 1) :
    C.singularValue 1 ^ 2 = 1 - |dotProduct (fun i ↦ C i 0) (fun i ↦ C i 1)| :=
  (sq_singularValue_of_transpose_mul_self_eq (transpose_mul_self_unitCols hc₁ hc₂)).2
/-- Cauchy–Schwarz bound $|c_1 \cdot c_2| \le 1$ for unit-norm columns $c_1, c_2$. -/
theorem abs_dotProduct_col_le_one_of_unitCols {M : ℕ} {C : Matrix (Fin M) (Fin 2) ℝ}
    (hc₁ : dotProduct (fun i ↦ C i 0) (fun i ↦ C i 0) = 1)
    (hc₂ : dotProduct (fun i ↦ C i 1) (fun i ↦ C i 1) = 1) :
    |dotProduct (fun i ↦ C i 0) (fun i ↦ C i 1)| ≤ 1 := by
  have hsq : 0 ≤ C.singularValue 1 ^ 2 := sq_nonneg _
  rw [sq_singularValue_one_unitCols hc₁ hc₂] at hsq; linarith
/-- Largest singular value $\sigma_1(C) = \sqrt{1 + |c_1 \cdot c_2|}$ (`article.tex:330`). -/
theorem singularValue_zero_unitCols {M : ℕ} {C : Matrix (Fin M) (Fin 2) ℝ}
    (hc₁ : dotProduct (fun i ↦ C i 0) (fun i ↦ C i 0) = 1)
    (hc₂ : dotProduct (fun i ↦ C i 1) (fun i ↦ C i 1) = 1) :
    C.singularValue 0 = Real.sqrt (1 + |dotProduct (fun i ↦ C i 0) (fun i ↦ C i 1)|) := by
  rw [← Real.sqrt_sq (C.singularValue_nonneg 0), sq_singularValue_zero_unitCols hc₁ hc₂]
/-- Second singular value $\sigma_2(C) = \sqrt{1 - |c_1 \cdot c_2|}$ (`article.tex:330`). -/
theorem singularValue_one_unitCols {M : ℕ} {C : Matrix (Fin M) (Fin 2) ℝ}
    (hc₁ : dotProduct (fun i ↦ C i 0) (fun i ↦ C i 0) = 1)
    (hc₂ : dotProduct (fun i ↦ C i 1) (fun i ↦ C i 1) = 1) :
    C.singularValue 1 = Real.sqrt (1 - |dotProduct (fun i ↦ C i 0) (fun i ↦ C i 1)|) := by
  rw [← Real.sqrt_sq (C.singularValue_nonneg 1), sq_singularValue_one_unitCols hc₁ hc₂]
/-- Sum of squared singular values $\sigma_1(C)^2 + \sigma_2(C)^2 = 2$ (`article.tex:524`). -/
private lemma sum_sq_singularValue_unitCols {M : ℕ} {C : Matrix (Fin M) (Fin 2) ℝ}
    (hc₁ : dotProduct (fun i ↦ C i 0) (fun i ↦ C i 0) = 1)
    (hc₂ : dotProduct (fun i ↦ C i 1) (fun i ↦ C i 1) = 1) :
    C.singularValue 0 ^ 2 + C.singularValue 1 ^ 2 = 2 := by
  rw [sq_singularValue_zero_unitCols hc₁ hc₂, sq_singularValue_one_unitCols hc₁ hc₂]; ring
/-- Squared Frobenius norm $\|C\|_F^2 = 2$ of a two-column matrix with unit-norm columns
(`article.tex:524`). -/
theorem sq_frobenius_norm_unitCols {M : ℕ} {C : Matrix (Fin M) (Fin 2) ℝ}
    (hc₁ : dotProduct (fun i ↦ C i 0) (fun i ↦ C i 0) = 1)
    (hc₂ : dotProduct (fun i ↦ C i 1) (fun i ↦ C i 1) = 1) : ‖C‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm,
    Fin.sum_univ_two]
  have h1 : (∑ x : Fin M, C x 0 * C x 0) = 1 := hc₁
  have h2 : (∑ x : Fin M, C x 1 * C x 1) = 1 := hc₂; linarith
/-- Condition number formula $\mathrm{cond}_2(C) = \frac{\sqrt{1 + |\gamma|}}{\sqrt{1 - |\gamma|}}$
(`article.tex:330`). -/
theorem cond2_unitCols {M : ℕ} {C : Matrix (Fin M) (Fin 2) ℝ}
    (hc₁ : dotProduct (fun i ↦ C i 0) (fun i ↦ C i 0) = 1)
    (hc₂ : dotProduct (fun i ↦ C i 1) (fun i ↦ C i 1) = 1) :
    cond2 C = Real.sqrt (1 + |dotProduct (fun i ↦ C i 0) (fun i ↦ C i 1)|) /
        Real.sqrt (1 - |dotProduct (fun i ↦ C i 0) (fun i ↦ C i 1)|) := by
  rw [cond2_def, singularValue_zero_unitCols hc₁ hc₂, singularValue_one_unitCols hc₁ hc₂]
/-- For unit-norm mode factors $w_1, w_2$, $|w_1^{(s)} \cdot w_2^{(s)}| \le 1$. -/
theorem abs_dotProduct_mode_le_one {d : ℕ} {m : Fin d → ℕ} {w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ}
    (hw₁ : IsUnitModeFactors w₁) (hw₂ : IsUnitModeFactors w₂) (s : Fin d) :
    |dotProduct (w₁ s) (w₂ s)| ≤ 1 := by
  simpa using abs_dotProduct_col_le_one_of_unitCols (C := modeFactorMatrix w₁ w₂ s)
    (by simpa using hw₁.dotProduct_self s) (by simpa using hw₂.dotProduct_self s)
/-- Kronecker inner product factorization (`article.tex:332`):
$|w_1 \cdot w_2| = \prod_{t=1}^d |w_1^{(t)} \cdot w_2^{(t)}|$. -/
private lemma abs_dotProduct_iteratedKroneckerVec_eq_prod {d : ℕ} {m : Fin d → ℕ}
    (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) :
    |dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂)| =
      ∏ t : Fin d, |dotProduct (w₁ t) (w₂ t)| := by
  rw [dotProduct_iteratedKroneckerVec, Finset.abs_prod]
/-- Kronecker inner product contraction (`article.tex:331-333`): for unit mode factors $w_1, w_2$
and any mode $s$, $|w_1 \cdot w_2| \le |w_1^{(s)} \cdot w_2^{(s)}| \le 1$. -/
theorem abs_dotProduct_iteratedKroneckerVec_le_mode {d : ℕ} {m : Fin d → ℕ}
    {w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ}
    (hw₁ : IsUnitModeFactors w₁) (hw₂ : IsUnitModeFactors w₂) (s : Fin d) :
    |dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂)| ≤
      |dotProduct (w₁ s) (w₂ s)| := by
  rw [abs_dotProduct_iteratedKroneckerVec_eq_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  have hprod : ∀ A : Finset (Fin d), (∏ t ∈ A, |dotProduct (w₁ t) (w₂ t)|) ≤ 1 := fun A ↦ by
    induction A using Finset.induction_on with
    | empty => simp
    | insert a A ha ih =>
      rw [Finset.prod_insert ha]
      nlinarith [abs_dotProduct_mode_le_one hw₁ hw₂ a,
        Finset.prod_nonneg fun t (_ : t ∈ A) ↦ abs_nonneg (dotProduct (w₁ t) (w₂ t))]
  exact mul_le_of_le_one_right (abs_nonneg _) (hprod _)
/-- Mode-to-Kronecker second singular value comparison (`article.tex:330-333`):
$\sigma_2(W^{(s)}) \le \sigma_2(W)$. -/
theorem singularValue_one_modeFactorMatrix_le_kroneckerFactorMatrix {d : ℕ} {m : Fin d → ℕ}
    {w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ}
    (hw₁ : IsUnitModeFactors w₁) (hw₂ : IsUnitModeFactors w₂) (s : Fin d) :
    (modeFactorMatrix w₁ w₂ s).singularValue 1 ≤
      (kroneckerFactorMatrix w₁ w₂).singularValue 1 := by
  rw [singularValue_one_unitCols (by simpa using hw₁.dotProduct_self s)
      (by simpa using hw₂.dotProduct_self s),
    singularValue_one_unitCols (by simpa using hw₁.dotProduct_iteratedKroneckerVec_self)
      (by simpa using hw₂.dotProduct_iteratedKroneckerVec_self)]
  exact Real.sqrt_le_sqrt (by
    simpa using sub_le_sub_left (abs_dotProduct_iteratedKroneckerVec_le_mode hw₁ hw₂ s) 1)
/-- Kronecker-to-mode largest singular value comparison (`article.tex:330-333`):
$\sigma_1(W) \le \sigma_1(W^{(s)})$. -/
theorem singularValue_zero_kroneckerFactorMatrix_le_modeFactorMatrix {d : ℕ} {m : Fin d → ℕ}
    {w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ}
    (hw₁ : IsUnitModeFactors w₁) (hw₂ : IsUnitModeFactors w₂) (s : Fin d) :
    (kroneckerFactorMatrix w₁ w₂).singularValue 0 ≤
      (modeFactorMatrix w₁ w₂ s).singularValue 0 := by
  rw [singularValue_zero_unitCols (by simpa using hw₁.dotProduct_iteratedKroneckerVec_self)
      (by simpa using hw₂.dotProduct_iteratedKroneckerVec_self),
    singularValue_zero_unitCols (by simpa using hw₁.dotProduct_self s)
      (by simpa using hw₂.dotProduct_self s)]
  exact Real.sqrt_le_sqrt (by
    simpa using add_le_add_right (abs_dotProduct_iteratedKroneckerVec_le_mode hw₁ hw₂ s) 1)
/-- **Lemma 4.3 (`\label{lemma:cond}`, `article.tex:315-334`)**: for unit mode factors $w_1, w_2$
and any mode $s$ with $\sigma_2(W^{(s)}) > 0$, we have $\sigma_2(W) > 0$ and
$\mathrm{cond}_2(W) \le \mathrm{cond}_2(W^{(s)})$. -/
theorem cond2_kroneckerFactorMatrix_le_modeFactorMatrix {d : ℕ} {m : Fin d → ℕ}
    {w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ}
    (hw₁ : IsUnitModeFactors w₁) (hw₂ : IsUnitModeFactors w₂) (s : Fin d)
    (hpos : 0 < (modeFactorMatrix w₁ w₂ s).singularValue 1) :
    0 < (kroneckerFactorMatrix w₁ w₂).singularValue 1 ∧
      cond2 (kroneckerFactorMatrix w₁ w₂) ≤ cond2 (modeFactorMatrix w₁ w₂ s) := by
  have hsv1 := singularValue_one_modeFactorMatrix_le_kroneckerFactorMatrix hw₁ hw₂ s
  have hsv0 := singularValue_zero_kroneckerFactorMatrix_le_modeFactorMatrix hw₁ hw₂ s
  refine ⟨lt_of_lt_of_le hpos hsv1, ?_⟩; rw [cond2_def, cond2_def]
  exact div_le_div₀ ((modeFactorMatrix w₁ w₂ s).singularValue_nonneg 0) hsv0 hpos hsv1

end KroneckerCondBound

/-! ### 3. Lemma 4.4: Two-Column Unit-Norm SVD and Parametrization (`article.tex:337-378`) -/

section TwoColUnitSVD

/-- For unit-norm vectors $c_1, c_2 \in \mathbb{R}^m$, $c_1 + c_2$ and $c_1 - c_2$ are orthogonal
(`article.tex:359-361`). -/
theorem dotProduct_add_sub_of_unit {m : ℕ} {c₁ c₂ : Fin m → ℝ}
    (hc₁ : dotProduct c₁ c₁ = 1) (hc₂ : dotProduct c₂ c₂ = 1) :
    dotProduct (c₁ + c₂) (c₁ - c₂) = 0 := by
  rw [add_dotProduct, dotProduct_sub, dotProduct_sub, hc₁, hc₂, dotProduct_comm c₂ c₁]; ring
/-- Squared Euclidean norm $\|c_1 + c_2\|_2^2 = 2 (1 + c_1 \cdot c_2)$ for unit vectors. -/
theorem norm_sq_add_of_unit {m : ℕ} {c₁ c₂ : Fin m → ℝ}
    (hc₁ : dotProduct c₁ c₁ = 1) (hc₂ : dotProduct c₂ c₂ = 1) :
    ‖WithLp.toLp 2 (c₁ + c₂)‖ ^ 2 = 2 * (1 + dotProduct c₁ c₂) := by
  rw [norm_toLp_sq_eq_dotProduct_self, add_dotProduct, dotProduct_add, dotProduct_add,
    hc₁, hc₂, dotProduct_comm c₂ c₁]; ring
/-- Squared Euclidean norm $\|c_1 - c_2\|_2^2 = 2 (1 - c_1 \cdot c_2)$ for unit vectors. -/
theorem norm_sq_sub_of_unit {m : ℕ} {c₁ c₂ : Fin m → ℝ}
    (hc₁ : dotProduct c₁ c₁ = 1) (hc₂ : dotProduct c₂ c₂ = 1) :
    ‖WithLp.toLp 2 (c₁ - c₂)‖ ^ 2 = 2 * (1 - dotProduct c₁ c₂) := by
  rw [norm_toLp_sq_eq_dotProduct_self, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hc₁, hc₂, dotProduct_comm c₂ c₁]; ring

/-- Explicit short-form `CompactSVD m 2 2` of $C = \begin{bmatrix} c_1 & c_2 \end{bmatrix}$
(`article.tex:343-355`). -/
noncomputable def twoColUnitSVD {m : ℕ} (c₁ c₂ : Fin m → ℝ) : CompactSVD m 2 2 where
  U := twoColMatrix (‖WithLp.toLp 2 (c₁ + c₂)‖⁻¹ • (c₁ + c₂))
         (‖WithLp.toLp 2 (c₁ - c₂)‖⁻¹ • (c₁ - c₂))
  s := ![(Real.sqrt 2)⁻¹ * ‖WithLp.toLp 2 (c₁ + c₂)‖,
         (Real.sqrt 2)⁻¹ * ‖WithLp.toLp 2 (c₁ - c₂)‖]
  V := !![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹; (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]
theorem twoColUnitSVD_U {m : ℕ} (c₁ c₂ : Fin m → ℝ) :
    (twoColUnitSVD c₁ c₂).U = twoColMatrix (‖WithLp.toLp 2 (c₁ + c₂)‖⁻¹ • (c₁ + c₂))
      (‖WithLp.toLp 2 (c₁ - c₂)‖⁻¹ • (c₁ - c₂)) := by rfl
theorem twoColUnitSVD_s {m : ℕ} (c₁ c₂ : Fin m → ℝ) :
    (twoColUnitSVD c₁ c₂).s = ![(Real.sqrt 2)⁻¹ * ‖WithLp.toLp 2 (c₁ + c₂)‖,
      (Real.sqrt 2)⁻¹ * ‖WithLp.toLp 2 (c₁ - c₂)‖] := by rfl
theorem twoColUnitSVD_V {m : ℕ} (c₁ c₂ : Fin m → ℝ) :
    (twoColUnitSVD c₁ c₂).V =
      !![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹; (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] := by rfl

/-- The right singular matrix $V$ of `twoColUnitSVD` has orthonormal columns. -/
theorem isOrthonormalCols_twoColUnitSVD_V {m : ℕ} (c₁ c₂ : Fin m → ℝ) :
    (twoColUnitSVD c₁ c₂).V.IsOrthonormalCols := by
  have hsqrt2_sq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [isOrthonormalCols_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [twoColUnitSVD_V, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val',
      Matrix.one_apply, one_ne_zero, zero_ne_one, ↓reduceIte]
  · ring_nf; rw [hsqrt2_sq]; ring
  · ring
  · ring
  · ring_nf; rw [hsqrt2_sq]; ring
private lemma dotProduct_norm_inv_smul_self {m : ℕ} {v : Fin m → ℝ}
    (hv : ‖WithLp.toLp 2 v‖ ≠ 0) :
    dotProduct (‖WithLp.toLp 2 v‖⁻¹ • v) (‖WithLp.toLp 2 v‖⁻¹ • v) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← norm_toLp_sq_eq_dotProduct_self]; field_simp
/-- The left singular matrix $U$ of `twoColUnitSVD` has orthonormal columns whenever
$c_1 \cdot c_1 = 1$, $c_2 \cdot c_2 = 1$, $\|c_1 + c_2\|_2 > 0$, and $\|c_1 - c_2\|_2 > 0$. -/
theorem isOrthonormalCols_twoColUnitSVD_U {m : ℕ} {c₁ c₂ : Fin m → ℝ}
    (hc₁ : dotProduct c₁ c₁ = 1) (hc₂ : dotProduct c₂ c₂ = 1)
    (hadd : 0 < ‖WithLp.toLp 2 (c₁ + c₂)‖) (hsub : 0 < ‖WithLp.toLp 2 (c₁ - c₂)‖) :
    (twoColUnitSVD c₁ c₂).U.IsOrthonormalCols := by
  have horth : dotProduct (‖WithLp.toLp 2 (c₁ + c₂)‖⁻¹ • (c₁ + c₂))
      (‖WithLp.toLp 2 (c₁ - c₂)‖⁻¹ • (c₁ - c₂)) = 0 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_add_sub_of_unit hc₁ hc₂, mul_zero, mul_zero]
  rw [isOrthonormalCols_iff, twoColUnitSVD_U,
    transpose_mul_self_unitCols (dotProduct_norm_inv_smul_self hadd.ne')
      (dotProduct_norm_inv_smul_self hsub.ne')]
  simp only [twoColMatrix_apply_zero, twoColMatrix_apply_one]
  change !![1, dotProduct (‖WithLp.toLp 2 (c₁ + c₂)‖⁻¹ • (c₁ + c₂))
      (‖WithLp.toLp 2 (c₁ - c₂)‖⁻¹ • (c₁ - c₂));
    dotProduct (‖WithLp.toLp 2 (c₁ + c₂)‖⁻¹ • (c₁ + c₂))
      (‖WithLp.toLp 2 (c₁ - c₂)‖⁻¹ • (c₁ - c₂)), 1] = 1
  rw [horth]; ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- Direct multiplication reconstructs `twoColMatrix c₁ c₂ = (twoColUnitSVD c₁ c₂).eval`
(`article.tex:358`). -/
theorem eval_twoColUnitSVD {m : ℕ} {c₁ c₂ : Fin m → ℝ}
    (hadd : 0 < ‖WithLp.toLp 2 (c₁ + c₂)‖) (hsub : 0 < ‖WithLp.toLp 2 (c₁ - c₂)‖) :
    (twoColUnitSVD c₁ c₂).eval = twoColMatrix c₁ c₂ := by
  have hsqrt2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 (i : Fin m) : ‖WithLp.toLp 2 (c₁ + c₂)‖⁻¹ * (c₁ i + c₂ i) *
      ((Real.sqrt 2)⁻¹ * ‖WithLp.toLp 2 (c₁ + c₂)‖) * (Real.sqrt 2)⁻¹ =
      (2 : ℝ)⁻¹ * (c₁ i + c₂ i) := by
    calc _ = (‖WithLp.toLp 2 (c₁ + c₂)‖⁻¹ * ‖WithLp.toLp 2 (c₁ + c₂)‖) *
            ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (c₁ i + c₂ i) := by ring
      _ = (2 : ℝ)⁻¹ * (c₁ i + c₂ i) := by rw [inv_mul_cancel₀ hadd.ne', hsqrt2, one_mul]
  have h2 (i : Fin m) : ‖WithLp.toLp 2 (c₁ - c₂)‖⁻¹ * (c₁ i - c₂ i) *
      ((Real.sqrt 2)⁻¹ * ‖WithLp.toLp 2 (c₁ - c₂)‖) * (Real.sqrt 2)⁻¹ =
      (2 : ℝ)⁻¹ * (c₁ i - c₂ i) := by
    calc _ = (‖WithLp.toLp 2 (c₁ - c₂)‖⁻¹ * ‖WithLp.toLp 2 (c₁ - c₂)‖) *
            ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (c₁ i - c₂ i) := by ring
      _ = (2 : ℝ)⁻¹ * (c₁ i - c₂ i) := by rw [inv_mul_cancel₀ hsub.ne', hsqrt2, one_mul]
  ext i j; rw [CompactSVD.eval_apply, Fin.sum_univ_two]; fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, twoColUnitSVD_U, twoColUnitSVD_s, twoColUnitSVD_V,
      twoColMatrix_apply_zero, twoColMatrix_apply_one, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.of_apply, Matrix.cons_val', h1 i, h2 i]; ring
  · simp only [Fin.mk_one, Fin.isValue, twoColUnitSVD_U, twoColUnitSVD_s, twoColUnitSVD_V,
      twoColMatrix_apply_zero, twoColMatrix_apply_one, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.of_apply, Matrix.cons_val', h1 i, mul_neg, h2 i]; ring
/-- **Lemma 4.4 (`article.tex:337-362`)**: `twoColUnitSVD c₁ c₂` is a compact SVD of
`twoColMatrix c₁ c₂`. -/
theorem isCompactSVD_twoColUnitSVD {m : ℕ} {c₁ c₂ : Fin m → ℝ}
    (hc₁ : dotProduct c₁ c₁ = 1) (hc₂ : dotProduct c₂ c₂ = 1)
    (hadd : 0 < ‖WithLp.toLp 2 (c₁ + c₂)‖) (hsub : 0 < ‖WithLp.toLp 2 (c₁ - c₂)‖) :
    (twoColUnitSVD c₁ c₂).IsCompactSVD (twoColMatrix c₁ c₂) := by
  refine ⟨isOrthonormalCols_twoColUnitSVD_U hc₁ hc₂ hadd hsub,
    isOrthonormalCols_twoColUnitSVD_V c₁ c₂, ?_, (eval_twoColUnitSVD hadd hsub).symm⟩
  intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, twoColUnitSVD_s,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> positivity
/-- **Lemma 4.4 (Ordered Thin SVD form, `article.tex:337-356`)**: when $2 \le m$ and
$0 < \|c_1 - c_2\|_2 \le \|c_1 + c_2\|_2$, `twoColUnitSVD c₁ c₂` (cast along $\min(m, 2) = 2$)
is an ordered thin SVD of `twoColMatrix c₁ c₂`. -/
theorem isOrderedThinSVD_twoColUnitSVD {m : ℕ} (hm : 2 ≤ m) {c₁ c₂ : Fin m → ℝ}
    (hc₁ : dotProduct c₁ c₁ = 1) (hc₂ : dotProduct c₂ c₂ = 1)
    (hsub : 0 < ‖WithLp.toLp 2 (c₁ - c₂)‖)
    (hle : ‖WithLp.toLp 2 (c₁ - c₂)‖ ≤ ‖WithLp.toLp 2 (c₁ + c₂)‖) :
    ((twoColUnitSVD c₁ c₂).castRank (Nat.min_eq_right hm).symm).IsOrderedThinSVD
      (twoColMatrix c₁ c₂) := by
  have hadd : 0 < ‖WithLp.toLp 2 (c₁ + c₂)‖ := lt_of_lt_of_le hsub hle
  have hanti : Antitone (twoColUnitSVD c₁ c₂).s := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try exact le_rfl
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, twoColUnitSVD_s,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    · exact absurd hab (by decide)
  refine ⟨(isCompactSVD_twoColUnitSVD hc₁ hc₂ hadd hsub).castRank _, fun i j hij ↦ ?_⟩
  exact hanti (show Fin.cast (Nat.min_eq_right hm) i ≤ Fin.cast (Nat.min_eq_right hm) j from hij)
/-- Singular values and condition number of `twoColMatrix c₁ c₂` in terms of
$\|c_1 + c_2\|_2$ and $\|c_1 - c_2\|_2$ when $0 < \|c_1 - c_2\|_2 \le \|c_1 + c_2\|_2$
(`article.tex:348-350, 377`). -/
theorem singularValue_and_cond2_twoColMatrix_of_sub_le_add {m : ℕ} {c₁ c₂ : Fin m → ℝ}
    (hc₁ : dotProduct c₁ c₁ = 1) (hc₂ : dotProduct c₂ c₂ = 1)
    (hsub : 0 < ‖WithLp.toLp 2 (c₁ - c₂)‖)
    (hle : ‖WithLp.toLp 2 (c₁ - c₂)‖ ≤ ‖WithLp.toLp 2 (c₁ + c₂)‖) :
    (twoColMatrix c₁ c₂).singularValue 0 = (Real.sqrt 2)⁻¹ * ‖WithLp.toLp 2 (c₁ + c₂)‖ ∧
    (twoColMatrix c₁ c₂).singularValue 1 = (Real.sqrt 2)⁻¹ * ‖WithLp.toLp 2 (c₁ - c₂)‖ ∧
    cond2 (twoColMatrix c₁ c₂) = ‖WithLp.toLp 2 (c₁ + c₂)‖ / ‖WithLp.toLp 2 (c₁ - c₂)‖ := by
  have hsq_le : ‖WithLp.toLp 2 (c₁ - c₂)‖ ^ 2 ≤ ‖WithLp.toLp 2 (c₁ + c₂)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [norm_sq_sub_of_unit hc₁ hc₂, norm_sq_add_of_unit hc₁ hc₂] at hsq_le
  have hdot_nonneg : 0 ≤ dotProduct c₁ c₂ := by linarith
  have hsv0 : (twoColMatrix c₁ c₂).singularValue 0 =
      (Real.sqrt 2)⁻¹ * ‖WithLp.toLp 2 (c₁ + c₂)‖ := by
    rw [singularValue_zero_unitCols hc₁ hc₂]
    simp only [twoColMatrix_apply_zero, twoColMatrix_apply_one, abs_of_nonneg hdot_nonneg]
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by linarith), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_sq_add_of_unit hc₁ hc₂]; ring
  have hsv1 : (twoColMatrix c₁ c₂).singularValue 1 =
      (Real.sqrt 2)⁻¹ * ‖WithLp.toLp 2 (c₁ - c₂)‖ := by
    rw [singularValue_one_unitCols hc₁ hc₂]
    simp only [twoColMatrix_apply_zero, twoColMatrix_apply_one, abs_of_nonneg hdot_nonneg]
    have h1 : 0 ≤ 1 - dotProduct c₁ c₂ := by
      have := norm_sq_sub_of_unit hc₁ hc₂; nlinarith [sq_nonneg ‖WithLp.toLp 2 (c₁ - c₂)‖]
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt h1, mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_sq_sub_of_unit hc₁ hc₂]; ring
  exact ⟨hsv0, hsv1, by rw [cond2_def, hsv0, hsv1, mul_div_mul_left _ _ (by positivity)]⟩

/-- Normalized positive parametrized column vector $\frac{a + \beta b}{\sqrt{1 + \beta^2}}$
(`\label{eq:parrank2norm}`, `article.tex:375, 406`). -/
noncomputable def paramVecPos {m : ℕ} (a b : Fin m → ℝ) (β : ℝ) : Fin m → ℝ :=
  (Real.sqrt (1 + β ^ 2))⁻¹ • (a + β • b)
/-- Normalized negative parametrized column vector $\frac{a - \beta b}{\sqrt{1 + \beta^2}}$
(`\label{eq:parrank2norm}`, `article.tex:376, 406`). -/
noncomputable def paramVecNeg {m : ℕ} (a b : Fin m → ℝ) (β : ℝ) : Fin m → ℝ :=
  (Real.sqrt (1 + β ^ 2))⁻¹ • (a - β • b)
theorem paramVecPos_def {m : ℕ} (a b : Fin m → ℝ) (β : ℝ) :
    paramVecPos a b β = (Real.sqrt (1 + β ^ 2))⁻¹ • (a + β • b) := by rfl
theorem paramVecNeg_def {m : ℕ} (a b : Fin m → ℝ) (β : ℝ) :
    paramVecNeg a b β = (Real.sqrt (1 + β ^ 2))⁻¹ • (a - β • b) := by rfl
/-- Reconstruction of unit-norm columns $c_1, c_2$ via the normalized parametrization
`\label{eq:parrank2norm}` (`article.tex:373-378`). -/
theorem eq_paramVec_of_unitCols {m : ℕ} {c₁ c₂ : Fin m → ℝ}
    (hc₁ : dotProduct c₁ c₁ = 1) (hc₂ : dotProduct c₂ c₂ = 1)
    (hsub : 0 < ‖WithLp.toLp 2 (c₁ - c₂)‖)
    (hle : ‖WithLp.toLp 2 (c₁ - c₂)‖ ≤ ‖WithLp.toLp 2 (c₁ + c₂)‖) :
    let α := ‖WithLp.toLp 2 (c₁ - c₂)‖ / ‖WithLp.toLp 2 (c₁ + c₂)‖
    let a := ‖WithLp.toLp 2 (c₁ + c₂)‖⁻¹ • (c₁ + c₂)
    let b := ‖WithLp.toLp 2 (c₁ - c₂)‖⁻¹ • (c₁ - c₂)
    c₁ = paramVecPos a b α ∧ c₂ = paramVecNeg a b α ∧ cond2 (twoColMatrix c₁ c₂) = 1 / α := by
  have hadd : 0 < ‖WithLp.toLp 2 (c₁ + c₂)‖ := lt_of_lt_of_le hsub hle
  set np := ‖WithLp.toLp 2 (c₁ + c₂)‖; set nm := ‖WithLp.toLp 2 (c₁ - c₂)‖; set α := nm / np
  set a := np⁻¹ • (c₁ + c₂); set b := nm⁻¹ • (c₁ - c₂)
  have hsum_sq : np ^ 2 + nm ^ 2 = 4 := by
    linarith [norm_sq_add_of_unit hc₁ hc₂, norm_sq_sub_of_unit hc₁ hc₂]
  have h1alpha : 1 + α ^ 2 = 4 / np ^ 2 := by
    dsimp only [α]; rw [div_pow, one_add_div (pow_ne_zero 2 hadd.ne'), hsum_sq]
  have hsqrt4 : Real.sqrt 4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : (Real.sqrt (1 + α ^ 2))⁻¹ = np / 2 := by
    rw [h1alpha, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4),
      Real.sqrt_sq hadd.le, hsqrt4, inv_div]
  have hαb : α • b = np⁻¹ • (c₁ - c₂) := by
    dsimp only [α, b]; have hnm0 : nm ≠ 0 := hsub.ne'
    rw [smul_smul, show nm / np * nm⁻¹ = np⁻¹ by field_simp]
  have hnp0 : np ≠ 0 := hadd.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [paramVecPos_def, hsqrt, hαb]; ext i
    simp only [a, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; field_simp; ring
  · rw [paramVecNeg_def, hsqrt, hαb]; ext i
    simp only [a, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; field_simp; ring
  · rw [(singularValue_and_cond2_twoColMatrix_of_sub_le_add hc₁ hc₂ hsub hle).2.2, one_div_div]
/-- Orthonormal vectors $a, b$ produce a unit-norm vector `paramVecPos a b β`. -/
theorem dotProduct_paramVecPos_self {m : ℕ} {a b : Fin m → ℝ}
    (ha : dotProduct a a = 1) (hb : dotProduct b b = 1) (hab : dotProduct a b = 0) (β : ℝ) :
    dotProduct (paramVecPos a b β) (paramVecPos a b β) = 1 := by
  have hpos : 0 < 1 + β ^ 2 := by positivity
  rw [paramVecPos_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ha, hb, hab, dotProduct_comm b a, hab]
  have hne : Real.sqrt (1 + β ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp; rw [Real.sq_sqrt hpos.le]; ring
/-- Orthonormal vectors $a, b$ produce a unit-norm vector `paramVecNeg a b β`. -/
theorem dotProduct_paramVecNeg_self {m : ℕ} {a b : Fin m → ℝ}
    (ha : dotProduct a a = 1) (hb : dotProduct b b = 1) (hab : dotProduct a b = 0) (β : ℝ) :
    dotProduct (paramVecNeg a b β) (paramVecNeg a b β) = 1 := by
  have hneg : paramVecNeg a b β = paramVecPos a b (-β) := by
    ext i; simp [paramVecNeg_def, paramVecPos_def, sub_eq_add_neg]
  rw [hneg]; exact dotProduct_paramVecPos_self ha hb hab (-β)
/-- Inner product between `paramVecPos a b β` and `paramVecNeg a b β` for orthonormal $a, b$. -/
theorem dotProduct_paramVecPos_paramVecNeg {m : ℕ} {a b : Fin m → ℝ}
    (ha : dotProduct a a = 1) (hb : dotProduct b b = 1) (hab : dotProduct a b = 0) (β : ℝ) :
    dotProduct (paramVecPos a b β) (paramVecNeg a b β) = (1 - β ^ 2) / (1 + β ^ 2) := by
  have hpos : 0 < 1 + β ^ 2 := by positivity
  rw [paramVecPos_def, paramVecNeg_def, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, add_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, ha, hb, hab, dotProduct_comm b a, hab]
  have hne : Real.sqrt (1 + β ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hne2 : 1 + β ^ 2 ≠ 0 := hpos.ne'; field_simp; rw [Real.sq_sqrt hpos.le]; ring
/-- Sum of `paramVecPos a b β` and `paramVecNeg a b β`. -/
theorem paramVecPos_add_paramVecNeg {m : ℕ} (a b : Fin m → ℝ) (β : ℝ) :
    paramVecPos a b β + paramVecNeg a b β = (2 / Real.sqrt (1 + β ^ 2)) • a := by
  ext i; simp only [paramVecPos_def, paramVecNeg_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]; ring
/-- Difference of `paramVecPos a b β` and `paramVecNeg a b β`. -/
theorem paramVecPos_sub_paramVecNeg {m : ℕ} (a b : Fin m → ℝ) (β : ℝ) :
    paramVecPos a b β - paramVecNeg a b β = (2 * β / Real.sqrt (1 + β ^ 2)) • b := by
  ext i; simp only [paramVecPos_def, paramVecNeg_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]; ring
/-- Singular values and condition number of `twoColMatrix (paramVecPos a b β) (paramVecNeg a b β)`
for orthonormal $a, b$ and $0 < \beta \le 1$ (`article.tex:377, 406-409`). -/
theorem singularValue_and_cond2_twoColMatrix_paramVec {m : ℕ} {a b : Fin m → ℝ}
    (ha : dotProduct a a = 1) (hb : dotProduct b b = 1) (hab : dotProduct a b = 0)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 1) :
    0 < (twoColMatrix (paramVecPos a b β) (paramVecNeg a b β)).singularValue 1 ∧
      cond2 (twoColMatrix (paramVecPos a b β) (paramVecNeg a b β)) = 1 / β := by
  have hc₁ := dotProduct_paramVecPos_self ha hb hab β
  have hc₂ := dotProduct_paramVecNeg_self ha hb hab β
  have h1sqrt : 0 < Real.sqrt (1 + β ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have ha_norm : ‖WithLp.toLp 2 a‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [norm_toLp_sq_eq_dotProduct_self, ha, one_pow])
  have hb_norm : ‖WithLp.toLp 2 b‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [norm_toLp_sq_eq_dotProduct_self, hb, one_pow])
  have hnorm_add : ‖WithLp.toLp 2 (paramVecPos a b β + paramVecNeg a b β)‖ =
      2 / Real.sqrt (1 + β ^ 2) := by
    rw [paramVecPos_add_paramVecNeg]; change ‖(2 / Real.sqrt (1 + β ^ 2)) • WithLp.toLp 2 a‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ha_norm, mul_one]
  have hnorm_sub : ‖WithLp.toLp 2 (paramVecPos a b β - paramVecNeg a b β)‖ =
      2 * β / Real.sqrt (1 + β ^ 2) := by
    rw [paramVecPos_sub_paramVecNeg]; change ‖(2 * β / Real.sqrt (1 + β ^ 2)) • WithLp.toLp 2 b‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hb_norm, mul_one]
  have hsub_pos : 0 < ‖WithLp.toLp 2 (paramVecPos a b β - paramVecNeg a b β)‖ := by
    rw [hnorm_sub]; positivity
  have hle : ‖WithLp.toLp 2 (paramVecPos a b β - paramVecNeg a b β)‖ ≤
      ‖WithLp.toLp 2 (paramVecPos a b β + paramVecNeg a b β)‖ := by
    rw [hnorm_sub, hnorm_add]; exact div_le_div_of_nonneg_right (by linarith) h1sqrt.le
  obtain ⟨_, hsv1, hcond⟩ :=
    singularValue_and_cond2_twoColMatrix_of_sub_le_add hc₁ hc₂ hsub_pos hle
  refine ⟨by rw [hsv1]; positivity, ?_⟩
  rw [hcond, hnorm_add, hnorm_sub, div_div_div_cancel_right₀ h1sqrt.ne']
  have hβ0 : β ≠ 0 := hβ_pos.ne'; field_simp

end TwoColUnitSVD

/-! ### 4. Theorem 4.2: Conditioned Orthonormal Basis Approximation (`\label{th:condappr}`) -/

section ConditionedBasisApprox

variable {d : ℕ} {m : Fin d → ℕ}

/-- The $2^d$ subset-indexed Kronecker basis vectors
$z_S := \bigotimes_{s=1}^d z_s$, where $z_s = b_s$ for $s \in S$ and $z_s = a_s$ for $s \notin S$
(`article.tex:426-428`). -/
def subsetKroneckerVec (a b : (s : Fin d) → Fin (m s) → ℝ) (S : Finset (Fin d)) :
    Fin (∏ s, m s) → ℝ := iteratedKroneckerVec (fun s ↦ if s ∈ S then b s else a s)
theorem subsetKroneckerVec_def (a b : (s : Fin d) → Fin (m s) → ℝ) (S : Finset (Fin d)) :
    subsetKroneckerVec a b S = iteratedKroneckerVec (fun s ↦ if s ∈ S then b s else a s) := by rfl
@[simp] theorem subsetKroneckerVec_empty (a b : (s : Fin d) → Fin (m s) → ℝ) :
    subsetKroneckerVec a b ∅ = iteratedKroneckerVec a := by simp [subsetKroneckerVec_def]
/-- Orthonormality of the $2^d$ subset-indexed Kronecker basis vectors (`article.tex:429`). -/
theorem dotProduct_subsetKroneckerVec {a b : (s : Fin d) → Fin (m s) → ℝ}
    (ha : ∀ s, dotProduct (a s) (a s) = 1) (hb : ∀ s, dotProduct (b s) (b s) = 1)
    (hab : ∀ s, dotProduct (a s) (b s) = 0) (S₁ S₂ : Finset (Fin d)) :
    dotProduct (subsetKroneckerVec a b S₁) (subsetKroneckerVec a b S₂) =
      if S₁ = S₂ then 1 else 0 := by
  rw [subsetKroneckerVec_def, subsetKroneckerVec_def, dotProduct_iteratedKroneckerVec]
  split_ifs with h
  · subst h; refine Finset.prod_eq_one fun s _ ↦ ?_; split_ifs <;> [exact hb s; exact ha s]
  · have hne : ∃ s : Fin d, (s ∈ S₁) ≠ (s ∈ S₂) := by
      by_contra h'; push Not at h'; apply h; ext s; simp [h' s]
    rcases hne with ⟨s, hs⟩; refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    by_cases hs₁ : s ∈ S₁
    · have hs₂ : s ∉ S₂ := fun h2 ↦ hs (by simp [hs₁, h2])
      simp [hs₁, hs₂, dotProduct_comm (b s) (a s), hab s]
    · have hs₂ : s ∈ S₂ := of_not_not (fun h2 ↦ hs (by simp [hs₁, h2]))
      simp [hs₁, hs₂, hab s]
/-- Inner product of two subset-indexed linear combinations of `subsetKroneckerVec a b S`. -/
theorem dotProduct_sum_smul_subsetKroneckerVec {a b : (s : Fin d) → Fin (m s) → ℝ}
    (ha : ∀ s, dotProduct (a s) (a s) = 1) (hb : ∀ s, dotProduct (b s) (b s) = 1)
    (hab : ∀ s, dotProduct (a s) (b s) = 0)
    (P₁ P₂ : Finset (Finset (Fin d))) (c₁ c₂ : Finset (Fin d) → ℝ) :
    dotProduct (∑ S ∈ P₁, c₁ S • subsetKroneckerVec a b S)
      (∑ S ∈ P₂, c₂ S • subsetKroneckerVec a b S) = ∑ S ∈ P₁ ∩ P₂, c₁ S * c₂ S := by
  rw [sum_dotProduct]
  have h1 : ∀ S₁ ∈ P₁, dotProduct (c₁ S₁ • subsetKroneckerVec a b S₁)
      (∑ S₂ ∈ P₂, c₂ S₂ • subsetKroneckerVec a b S₂) =
      if S₁ ∈ P₂ then c₁ S₁ * c₂ S₁ else 0 := fun S₁ _ ↦ by
    rw [dotProduct_sum]
    have hterm : ∀ S₂ ∈ P₂,
        dotProduct (c₁ S₁ • subsetKroneckerVec a b S₁) (c₂ S₂ • subsetKroneckerVec a b S₂) =
          if S₁ = S₂ then c₁ S₁ * c₂ S₁ else 0 := fun S₂ _ ↦ by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_subsetKroneckerVec ha hb hab]
      split_ifs with h <;> [subst h; skip] <;> ring
    rw [Finset.sum_congr rfl hterm]
    by_cases hS₁ : S₁ ∈ P₂
    · rw [Finset.sum_eq_single S₁ (fun S₂ _ hne ↦ by simp [hne.symm])
        (fun habs ↦ absurd hS₁ habs)]; simp [hS₁]
    · simp only [hS₁, ↓reduceIte]
      exact Finset.sum_eq_zero fun S₂ hS₂ ↦ by
        have hne : S₁ ≠ S₂ := fun heq ↦ hS₁ (heq ▸ hS₂); simp [hne]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
/-- Pythagorean squared Euclidean norm for a subset-indexed linear combination of
`subsetKroneckerVec a b S` (`article.tex:431`). -/
theorem norm_sq_sum_smul_subsetKroneckerVec {a b : (s : Fin d) → Fin (m s) → ℝ}
    (ha : ∀ s, dotProduct (a s) (a s) = 1) (hb : ∀ s, dotProduct (b s) (b s) = 1)
    (hab : ∀ s, dotProduct (a s) (b s) = 0)
    (P : Finset (Finset (Fin d))) (c : Finset (Fin d) → ℝ) :
    ‖WithLp.toLp 2 (∑ S ∈ P, c S • subsetKroneckerVec a b S)‖ ^ 2 = ∑ S ∈ P, c S ^ 2 := by
  rw [norm_toLp_sq_eq_dotProduct_self, dotProduct_sum_smul_subsetKroneckerVec ha hb hab,
    Finset.inter_self]
  exact Finset.sum_congr rfl fun S _ ↦ (sq (c S)).symm
/-- Mode-wise scalar multiplication factors out of `iteratedKroneckerVec`. -/
theorem iteratedKroneckerVec_smul (c : Fin d → ℝ) (u : (s : Fin d) → Fin (m s) → ℝ) :
    iteratedKroneckerVec (fun s ↦ c s • u s) = (∏ s : Fin d, c s) • iteratedKroneckerVec u := by
  ext p; obtain ⟨i, rfl⟩ := (colMajorEquiv m).surjective p
  simp [iteratedKroneckerVec_colMajorEquiv, Finset.prod_mul_distrib]
/-- Subset expansion of $\bigotimes_{s=1}^d (a_s + \alpha_s b_s)$ (`article.tex:418-428`). -/
theorem iteratedKroneckerVec_add_smul_eq_sum_subsetKroneckerVec
    (a b : (s : Fin d) → Fin (m s) → ℝ) (α : Fin d → ℝ) :
    iteratedKroneckerVec (fun s ↦ a s + α s • b s) =
      ∑ S : Finset (Fin d), (∏ s ∈ S, α s) • subsetKroneckerVec a b S := by
  ext p; obtain ⟨i, rfl⟩ := (colMajorEquiv m).surjective p
  simp only [iteratedKroneckerVec_colMajorEquiv, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, subsetKroneckerVec_def]
  have hadd : (∏ s : Fin d, (a s (i s) + α s * b s (i s))) =
      ∏ s : Fin d, (α s * b s (i s) + a s (i s)) := Finset.prod_congr rfl fun s _ ↦ add_comm _ _
  rw [hadd, Finset.prod_add, Finset.powerset_univ]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, mul_assoc]; congr 1
  rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm (∏ s ∈ Finset.univ \ S, _)]; congr 1
  · exact Finset.prod_congr rfl fun s hs ↦ by simp [hs]
  · exact Finset.prod_congr rfl fun s hs ↦ by simp [(Finset.mem_sdiff.mp hs).2]
private def tailProdSum (x : Fin d → ℝ) (k : ℕ) (A : Finset (Fin d)) : ℝ :=
  ∑ S ∈ A.powerset.filter (fun S ↦ k ≤ S.card), ∏ s ∈ S, x s
private lemma tailProdSum_nonneg {x : Fin d → ℝ} (hx : ∀ s, 0 ≤ x s) (k : ℕ)
    (A : Finset (Fin d)) : 0 ≤ tailProdSum x k A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun s _ ↦ hx s
private lemma tailProdSum_mono_set {x : Fin d → ℝ} (hx : ∀ s, 0 ≤ x s) (k : ℕ)
    {A B : Finset (Fin d)} (hAB : A ⊆ B) : tailProdSum x k A ≤ tailProdSum x k B := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Finset.prod_nonneg fun s _ ↦ hx s)
  intro S hS; rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢; exact ⟨hS.1.trans hAB, hS.2⟩
private lemma tailProdSum_succ_insert (x : Fin d → ℝ) (k : ℕ) {a : Fin d}
    {A : Finset (Fin d)} (ha : a ∉ A) : tailProdSum x (k + 1) (insert a A) =
      tailProdSum x (k + 1) A + x a * tailProdSum x k A := by
  unfold tailProdSum
  rw [← Finset.sum_filter_add_sum_filter_not
    ((insert a A).powerset.filter (fun S ↦ k + 1 ≤ S.card)) (fun S ↦ a ∈ S), add_comm]; congr 1
  · congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun ⟨⟨hS, hk⟩, hna⟩ ↦ ⟨fun s hs ↦ ?_, hk⟩,
      fun ⟨hS, hk⟩ ↦ ⟨⟨hS.trans (Finset.subset_insert a A), hk⟩, fun haS ↦ ha (hS haS)⟩⟩
    rcases Finset.mem_insert.mp (hS hs) with rfl | hsA <;> [exact absurd hs hna; exact hsA]
  · rw [Finset.mul_sum]; refine (Finset.sum_nbij (insert a) ?_ ?_ ?_ ?_).symm
    · intro T hT; simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      have haT : a ∉ T := fun haT ↦ ha (hT.1 haT)
      refine ⟨⟨Finset.insert_subset_insert a hT.1, ?_⟩, Finset.mem_insert_self a T⟩
      rw [Finset.card_insert_of_notMem haT]; exact Nat.add_le_add_right hT.2 1
    · intro T₁ hT₁ T₂ hT₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
      rw [← Finset.erase_insert (fun h ↦ ha (hT₁.1 h)), hEq,
        Finset.erase_insert (fun h ↦ ha (hT₂.1 h))]
    · intro S hS; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
      refine ⟨S.erase a, ?_, Finset.insert_erase hS.2⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      have hsub : S.erase a ⊆ A := fun s hs ↦ by
        rcases Finset.mem_insert.mp (hS.1.1 (Finset.mem_of_mem_erase hs)) with rfl | hsA
        · exact absurd rfl (Finset.ne_of_mem_erase hs)
        · exact hsA
      have hcard : S.card = (S.erase a).card + 1 := (Finset.card_erase_add_one hS.2).symm
      exact ⟨hsub, by omega⟩
    · intro T hT; simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      exact (Finset.prod_insert (fun h ↦ ha (hT.1 h))).symm
private lemma tailProdSum_succ_le {x : Fin d → ℝ} (hx : ∀ s, 0 ≤ x s) (k : ℕ)
    (A : Finset (Fin d)) : tailProdSum x (k + 1) A ≤ (∑ s ∈ A, x s) * tailProdSum x k A := by
  induction A using Finset.induction_on with
  | empty =>
    unfold tailProdSum; rw [Finset.sum_empty, zero_mul, Finset.sum_eq_zero]
    intro S hS; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty] at hS
    rcases hS with ⟨rfl, hcard⟩; exact absurd hcard (by simp)
  | insert a A ha ih =>
    rw [tailProdSum_succ_insert x k ha, Finset.sum_insert ha]
    have hmono := tailProdSum_mono_set hx k (Finset.subset_insert a A)
    have hsum_nn : 0 ≤ x a + ∑ s ∈ A, x s := add_nonneg (hx a) (Finset.sum_nonneg fun s _ ↦ hx s)
    calc tailProdSum x (k + 1) A + x a * tailProdSum x k A
        ≤ (∑ s ∈ A, x s) * tailProdSum x k A + x a * tailProdSum x k A := add_le_add_left ih _
      _ = (x a + ∑ s ∈ A, x s) * tailProdSum x k A := by ring
      _ ≤ (x a + ∑ s ∈ A, x s) * tailProdSum x k (insert a A) :=
          mul_le_mul_of_nonneg_left hmono hsum_nn
private lemma tailProdSum_zero_eq_add_one (x : Fin d → ℝ) (A : Finset (Fin d)) :
    tailProdSum x 0 A = tailProdSum x 1 A + 1 := by
  unfold tailProdSum
  have h0 : A.powerset.filter (fun S ↦ 0 ≤ S.card) = A.powerset :=
    Finset.filter_true_of_mem fun _ _ ↦ Nat.zero_le _
  rw [h0, ← Finset.sum_filter_add_sum_filter_not A.powerset (fun S ↦ 1 ≤ S.card)]; congr 1
  have hempty : A.powerset.filter (fun S ↦ ¬ 1 ≤ S.card) = {∅} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ Finset.card_eq_zero.mp (by omega), fun h ↦ by subst h; simp⟩
  rw [hempty, Finset.sum_singleton, Finset.prod_empty]
private lemma tailProdSum_two_and_three_le {x : Fin d → ℝ} (hx : ∀ s, 0 ≤ x s)
    (hsum : ∑ s : Fin d, x s ≤ 3 / 4) :
    tailProdSum x 2 Finset.univ ≤ 4 * (∑ s : Fin d, x s) ^ 2 ∧
    tailProdSum x 3 Finset.univ ≤ 4 * (∑ s : Fin d, x s) ^ 3 := by
  set S := ∑ s : Fin d, x s; have hS_nn : 0 ≤ S := Finset.sum_nonneg fun s _ ↦ hx s
  have hF0_nn : 0 ≤ tailProdSum x 0 Finset.univ := tailProdSum_nonneg hx 0 Finset.univ
  have hF1 := tailProdSum_succ_le hx 0 Finset.univ; have hF2 := tailProdSum_succ_le hx 1 Finset.univ
  have hF3 := tailProdSum_succ_le hx 2 Finset.univ
  have hF0_eq := tailProdSum_zero_eq_add_one x Finset.univ
  have hF0_le : tailProdSum x 0 Finset.univ ≤ 4 := by
    linarith [mul_le_mul_of_nonneg_right hsum hF0_nn]
  have h2 : tailProdSum x 2 Finset.univ ≤ 4 * S ^ 2 := by
    calc tailProdSum x 2 Finset.univ ≤ S * tailProdSum x 1 Finset.univ := hF2
      _ ≤ S * (S * tailProdSum x 0 Finset.univ) := mul_le_mul_of_nonneg_left hF1 hS_nn
      _ = S ^ 2 * tailProdSum x 0 Finset.univ := by ring
      _ ≤ S ^ 2 * 4 := mul_le_mul_of_nonneg_left hF0_le (sq_nonneg S)
      _ = 4 * S ^ 2 := by ring
  refine ⟨h2, ?_⟩
  calc tailProdSum x 3 Finset.univ ≤ S * tailProdSum x 2 Finset.univ := hF3
    _ ≤ S * (4 * S ^ 2) := mul_le_mul_of_nonneg_left h2 hS_nn
    _ = 4 * S ^ 3 := by ring
/-- Even-cardinality subset sum in the Kronecker expansion of $w_1 + w_2$ (`article.tex:466`). -/
noncomputable def evenModesVec (a b : (s : Fin d) → Fin (m s) → ℝ) (α : Fin d → ℝ) :
    Fin (∏ s, m s) → ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ Even S.card),
  (∏ s ∈ S, α s) • subsetKroneckerVec a b S
/-- Even-cardinality tail sum ($|S| \ge 2$, even) in $w_1 + w_2$ (`article.tex:466-469`). -/
noncomputable def evenTailVec (a b : (s : Fin d) → Fin (m s) → ℝ) (α : Fin d → ℝ) :
    Fin (∏ s, m s) → ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ Even S.card ∧ 2 ≤ S.card),
    (∏ s ∈ S, α s) • subsetKroneckerVec a b S
/-- Odd-cardinality subset sum in the Kronecker expansion of $w_1 - w_2$ (`article.tex:419-421`). -/
noncomputable def oddModesVec (a b : (s : Fin d) → Fin (m s) → ℝ) (α : Fin d → ℝ) :
    Fin (∏ s, m s) → ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ ¬ Even S.card),
  (∏ s ∈ S, α s) • subsetKroneckerVec a b S
/-- Singleton ($|S| = 1$) linear term $\sum_{s=1}^d \alpha_s z_{\{s\}}$ in $w_1 - w_2$
(`article.tex:419-421`). -/
noncomputable def oddLinearVec (a b : (s : Fin d) → Fin (m s) → ℝ) (α : Fin d → ℝ) :
    Fin (∏ s, m s) → ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = 1),
  (∏ s ∈ S, α s) • subsetKroneckerVec a b S
/-- Odd-cardinality tail sum $e_{\mathrm{tail}}$ ($|S| \ge 3$, odd) in $w_1 - w_2$
(`article.tex:423-425`). -/
noncomputable def oddTailVec (a b : (s : Fin d) → Fin (m s) → ℝ) (α : Fin d → ℝ) :
    Fin (∏ s, m s) → ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ ¬ Even S.card ∧ 3 ≤ S.card),
    (∏ s ∈ S, α s) • subsetKroneckerVec a b S
/-- Parity decomposition of $\bigotimes_{s=1}^d \frac{a_s + \alpha_s b_s}{\sqrt{1 + \alpha_s^2}} \pm
\bigotimes_{s=1}^d \frac{a_s - \alpha_s b_s}{\sqrt{1 + \alpha_s^2}}$ into `evenModesVec` and
`oddModesVec` (`article.tex:418-421, 466-469`). -/
theorem iteratedKroneckerVec_paramVec_add_and_sub
    (a b : (s : Fin d) → Fin (m s) → ℝ) (α : Fin d → ℝ) :
    let c := 2 * ∏ s : Fin d, (Real.sqrt (1 + α s ^ 2))⁻¹
    iteratedKroneckerVec (fun s ↦ paramVecPos (a s) (b s) (α s)) +
        iteratedKroneckerVec (fun s ↦ paramVecNeg (a s) (b s) (α s)) = c • evenModesVec a b α ∧
    iteratedKroneckerVec (fun s ↦ paramVecPos (a s) (b s) (α s)) -
        iteratedKroneckerVec (fun s ↦ paramVecNeg (a s) (b s) (α s)) = c • oddModesVec a b α := by
  set c₀ := ∏ s : Fin d, (Real.sqrt (1 + α s ^ 2))⁻¹
  have hpos_eq : iteratedKroneckerVec (fun s ↦ paramVecPos (a s) (b s) (α s)) =
      c₀ • ∑ S : Finset (Fin d), (∏ s ∈ S, α s) • subsetKroneckerVec a b S := by
    change iteratedKroneckerVec (fun s ↦ (Real.sqrt (1 + α s ^ 2))⁻¹ • (a s + α s • b s)) = _
    rw [iteratedKroneckerVec_smul, iteratedKroneckerVec_add_smul_eq_sum_subsetKroneckerVec]
  have hneg_eq : iteratedKroneckerVec (fun s ↦ paramVecNeg (a s) (b s) (α s)) =
      c₀ • ∑ S : Finset (Fin d), (∏ s ∈ S, (-α s)) • subsetKroneckerVec a b S := by
    have hfun : (fun s ↦ paramVecNeg (a s) (b s) (α s)) =
        fun s ↦ (Real.sqrt (1 + α s ^ 2))⁻¹ • (a s + (-α s) • b s) := by
      funext s; ext i; simp [paramVecNeg_def, sub_eq_add_neg]
    rw [hfun, iteratedKroneckerVec_smul, iteratedKroneckerVec_add_smul_eq_sum_subsetKroneckerVec]
  have hprod_neg (S : Finset (Fin d)) : (∏ s ∈ S, (-α s)) = (-1 : ℝ) ^ S.card * ∏ s ∈ S, α s := by
    rw [Finset.prod_neg]
  refine ⟨?_, ?_⟩
  · rw [hpos_eq, hneg_eq, ← smul_add, ← Finset.sum_add_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin d) ↦ Even S.card)]
    have hodd : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ ¬ Even S.card),
        ((∏ s ∈ S, α s) • subsetKroneckerVec a b S +
          (∏ s ∈ S, (-α s)) • subsetKroneckerVec a b S) = 0 :=
      Finset.sum_eq_zero fun S hS ↦ by
        have ho : Odd S.card := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hS).2
        rw [hprod_neg, ho.neg_one_pow, neg_one_mul, neg_smul, add_neg_cancel]
    have heven : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ Even S.card),
        ((∏ s ∈ S, α s) • subsetKroneckerVec a b S +
          (∏ s ∈ S, (-α s)) • subsetKroneckerVec a b S) = (2 : ℝ) • evenModesVec a b α := by
      rw [evenModesVec, Finset.smul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [hprod_neg, (Finset.mem_filter.mp hS).2.neg_one_pow, one_mul, ← two_smul ℝ]
    rw [hodd, add_zero, heven, smul_smul, mul_comm c₀ 2]
  · rw [hpos_eq, hneg_eq, ← smul_sub, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin d) ↦ Even S.card)]
    have heven : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ Even S.card),
        ((∏ s ∈ S, α s) • subsetKroneckerVec a b S -
          (∏ s ∈ S, (-α s)) • subsetKroneckerVec a b S) = 0 :=
      Finset.sum_eq_zero fun S hS ↦ by
        rw [hprod_neg, (Finset.mem_filter.mp hS).2.neg_one_pow, one_mul, sub_self]
    have hodd : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ ¬ Even S.card),
        ((∏ s ∈ S, α s) • subsetKroneckerVec a b S -
          (∏ s ∈ S, (-α s)) • subsetKroneckerVec a b S) = (2 : ℝ) • oddModesVec a b α := by
      rw [oddModesVec, Finset.smul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
      have ho : Odd S.card := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hS).2
      rw [hprod_neg, ho.neg_one_pow, neg_one_mul, neg_smul, sub_neg_eq_add, ← two_smul ℝ]
    rw [heven, zero_add, hodd, smul_smul, mul_comm c₀ 2]
/-- Main-term plus tail decomposition of `evenModesVec` (`article.tex:468`). -/
theorem evenModesVec_eq_add_evenTailVec (a b : (s : Fin d) → Fin (m s) → ℝ) (α : Fin d → ℝ) :
    evenModesVec a b α = subsetKroneckerVec a b ∅ + evenTailVec a b α := by
  unfold evenModesVec evenTailVec
  have hset : Finset.univ.filter (fun S : Finset (Fin d) ↦ Even S.card) =
      insert ∅ (Finset.univ.filter (fun S : Finset (Fin d) ↦ Even S.card ∧ 2 ≤ S.card)) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    refine ⟨fun he ↦ ?_, fun h ↦ by rcases h with rfl | ⟨he, -⟩ <;> [simp; exact he]⟩
    by_cases h0 : S = ∅ <;> [exact Or.inl h0; skip]
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    rcases he with ⟨k, hk⟩; exact Or.inr ⟨⟨k, hk⟩, by omega⟩
  have hnotMem : (∅ : Finset (Fin d)) ∉
      Finset.univ.filter (fun S : Finset (Fin d) ↦ Even S.card ∧ 2 ≤ S.card) := by simp
  rw [hset, Finset.sum_insert hnotMem, Finset.prod_empty, one_smul]
/-- Main-term plus tail decomposition of `oddModesVec` (`article.tex:419-425`). -/
theorem oddModesVec_eq_add_oddTailVec (a b : (s : Fin d) → Fin (m s) → ℝ) (α : Fin d → ℝ) :
    oddModesVec a b α = oddLinearVec a b α + oddTailVec a b α := by
  unfold oddModesVec oddLinearVec oddTailVec
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun S : Finset (Fin d) ↦ ¬ Even S.card)) (fun S ↦ S.card = 1)]; congr 1
  · congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; decide, h⟩⟩
  · congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hne, hn1⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, h3⟩ ↦ ⟨hne, by omega⟩⟩
    rcases Nat.not_even_iff_odd.mp hne with ⟨k, hk⟩; omega
/-- Singleton expansion of `oddLinearVec` (`article.tex:419`). -/
theorem oddLinearVec_eq_sum_singleton (a b : (s : Fin d) → Fin (m s) → ℝ) (α : Fin d → ℝ) :
    oddLinearVec a b α = ∑ s : Fin d, α s • subsetKroneckerVec a b {s} := by
  unfold oddLinearVec
  refine (Finset.sum_nbij (fun s : Fin d ↦ ({s} : Finset (Fin d)))
    (fun s _ ↦ by simp) (fun s₁ _ s₂ _ h ↦ Finset.singleton_injective h) ?_
    (fun s _ ↦ by simp)).symm
  intro S hS; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  rcases Finset.card_eq_one.mp hS with ⟨s, rfl⟩; exact ⟨s, Finset.mem_univ s, rfl⟩
/-- Inner product of two `oddLinearVec` vectors equals `dotProduct α β`. -/
theorem dotProduct_oddLinearVec {a b : (s : Fin d) → Fin (m s) → ℝ}
    (ha : ∀ s, dotProduct (a s) (a s) = 1) (hb : ∀ s, dotProduct (b s) (b s) = 1)
    (hab : ∀ s, dotProduct (a s) (b s) = 0) (α β : Fin d → ℝ) :
    dotProduct (oddLinearVec a b α) (oddLinearVec a b β) = dotProduct α β := by
  rw [oddLinearVec_eq_sum_singleton, oddLinearVec_eq_sum_singleton, sum_dotProduct]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [dotProduct_sum, Finset.sum_eq_single s]
  · simp [smul_dotProduct, dotProduct_smul, dotProduct_subsetKroneckerVec ha hb hab, mul_comm]
  · intro t _ hts
    have hne : ({s} : Finset (Fin d)) ≠ {t} := fun h ↦ hts (Finset.singleton_injective h).symm
    simp [smul_dotProduct, dotProduct_smul, dotProduct_subsetKroneckerVec ha hb hab, hne]
  · intro h; exact absurd (Finset.mem_univ s) h
/-- Euclidean norm of `oddLinearVec a b α` equals `‖WithLp.toLp 2 α‖`. -/
theorem norm_oddLinearVec {a b : (s : Fin d) → Fin (m s) → ℝ}
    (ha : ∀ s, dotProduct (a s) (a s) = 1) (hb : ∀ s, dotProduct (b s) (b s) = 1)
    (hab : ∀ s, dotProduct (a s) (b s) = 0) (α : Fin d → ℝ) :
    ‖WithLp.toLp 2 (oddLinearVec a b α)‖ = ‖WithLp.toLp 2 α‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_sq_eq_dotProduct_self, norm_toLp_sq_eq_dotProduct_self,
    dotProduct_oddLinearVec ha hb hab]
/-- Euclidean norm of `subsetKroneckerVec a b ∅` equals $1$. -/
theorem norm_subsetKroneckerVec_empty {a b : (s : Fin d) → Fin (m s) → ℝ}
    (ha : ∀ s, dotProduct (a s) (a s) = 1) :
    ‖WithLp.toLp 2 (subsetKroneckerVec a b ∅)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  have ha' : IsUnitModeFactors a := isUnitModeFactors_iff.mpr ha
  simp [norm_toLp_sq_eq_dotProduct_self, ha'.dotProduct_iteratedKroneckerVec_self]
private lemma sum_sq_le_three_fourths_of_norm_le {α : Fin d → ℝ}
    (hα : ‖WithLp.toLp 2 α‖ ≤ Real.sqrt 3 / 2) :
    (∑ s : Fin d, α s ^ 2 = ‖WithLp.toLp 2 α‖ ^ 2) ∧
    (∑ s : Fin d, α s ^ 2 ≤ 3 / 4) ∧ ‖WithLp.toLp 2 α‖ ≤ 1 := by
  have hsum : ∑ s : Fin d, α s ^ 2 = ‖WithLp.toLp 2 α‖ ^ 2 := by
    rw [norm_toLp_sq_eq_dotProduct_self]; exact Finset.sum_congr rfl fun s _ ↦ sq (α s)
  have hsum_le : ∑ s : Fin d, α s ^ 2 ≤ 3 / 4 := by
    rw [hsum]
    calc ‖WithLp.toLp 2 α‖ ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hα 2
      _ = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hle1 : ‖WithLp.toLp 2 α‖ ≤ 1 := by
    have : Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this; linarith
  exact ⟨hsum, hsum_le, hle1⟩
/-- Even tail norm bound (`article.tex:437-440`): for $\|\alpha\|_2 \le \sqrt{3}/2$,
$\|\mathrm{evenTailVec}\,a\,b\,\alpha\|_2 \le 2 \|\alpha\|_2^2 \le 2 \|\alpha\|_2$. -/
theorem norm_evenTailVec_le {a b : (s : Fin d) → Fin (m s) → ℝ}
    (ha : ∀ s, dotProduct (a s) (a s) = 1) (hb : ∀ s, dotProduct (b s) (b s) = 1)
    (hab : ∀ s, dotProduct (a s) (b s) = 0)
    {α : Fin d → ℝ} (hα : ‖WithLp.toLp 2 α‖ ≤ Real.sqrt 3 / 2) :
    ‖WithLp.toLp 2 (evenTailVec a b α)‖ ≤ 2 * ‖WithLp.toLp 2 α‖ ^ 2 ∧
    ‖WithLp.toLp 2 (evenTailVec a b α)‖ ≤ 2 * ‖WithLp.toLp 2 α‖ := by
  obtain ⟨hsum, hsum_le, hα_le_one⟩ := sum_sq_le_three_fourths_of_norm_le hα
  have hsq : ‖WithLp.toLp 2 (evenTailVec a b α)‖ ^ 2 ≤ (2 * ‖WithLp.toLp 2 α‖ ^ 2) ^ 2 := by
    rw [evenTailVec, norm_sq_sum_smul_subsetKroneckerVec ha hb hab]; simp_rw [← Finset.prod_pow]
    have hsub : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ Even S.card ∧ 2 ≤ S.card),
        ∏ s ∈ S, α s ^ 2) ≤ tailProdSum (fun s ↦ α s ^ 2) 2 Finset.univ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ ↦ Finset.prod_nonneg fun s _ ↦ sq_nonneg _)
      intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_powerset] at hS ⊢
      exact ⟨Finset.subset_univ S, hS.2.2⟩
    have htail := (tailProdSum_two_and_three_le (fun s ↦ sq_nonneg (α s)) hsum_le).1
    rw [hsum] at htail; linarith [hsub.trans htail,
      show 4 * (‖WithLp.toLp 2 α‖ ^ 2) ^ 2 = (2 * ‖WithLp.toLp 2 α‖ ^ 2) ^ 2 by ring]
  have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  exact ⟨h1, h1.trans (by nlinarith [norm_nonneg (WithLp.toLp 2 α)])⟩
/-- Odd tail norm bound (`\label{eq:tailtoalpha}`, `article.tex:437-441`): for
$\|\alpha\|_2 \le \sqrt{3}/2$,
$\|\mathrm{oddTailVec}\,a\,b\,\alpha\|_2 \le 2 \|\alpha\|_2^3 \le 2 \|\alpha\|_2^2$. -/
theorem norm_oddTailVec_le {a b : (s : Fin d) → Fin (m s) → ℝ}
    (ha : ∀ s, dotProduct (a s) (a s) = 1) (hb : ∀ s, dotProduct (b s) (b s) = 1)
    (hab : ∀ s, dotProduct (a s) (b s) = 0)
    {α : Fin d → ℝ} (hα : ‖WithLp.toLp 2 α‖ ≤ Real.sqrt 3 / 2) :
    ‖WithLp.toLp 2 (oddTailVec a b α)‖ ≤ 2 * ‖WithLp.toLp 2 α‖ ^ 3 ∧
    ‖WithLp.toLp 2 (oddTailVec a b α)‖ ≤ (2 * ‖WithLp.toLp 2 α‖) * ‖WithLp.toLp 2 α‖ := by
  obtain ⟨hsum, hsum_le, hα_le_one⟩ := sum_sq_le_three_fourths_of_norm_le hα
  have hsq : ‖WithLp.toLp 2 (oddTailVec a b α)‖ ^ 2 ≤ (2 * ‖WithLp.toLp 2 α‖ ^ 3) ^ 2 := by
    rw [oddTailVec, norm_sq_sum_smul_subsetKroneckerVec ha hb hab]; simp_rw [← Finset.prod_pow]
    have hsub : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ ¬ Even S.card ∧ 3 ≤ S.card),
        ∏ s ∈ S, α s ^ 2) ≤ tailProdSum (fun s ↦ α s ^ 2) 3 Finset.univ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ ↦ Finset.prod_nonneg fun s _ ↦ sq_nonneg _)
      intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_powerset] at hS ⊢
      exact ⟨Finset.subset_univ S, hS.2.2⟩
    have htail := (tailProdSum_two_and_three_le (fun s ↦ sq_nonneg (α s)) hsum_le).2
    rw [hsum] at htail; linarith [hsub.trans htail,
      show 4 * (‖WithLp.toLp 2 α‖ ^ 2) ^ 3 = (2 * ‖WithLp.toLp 2 α‖ ^ 3) ^ 2 by ring]
  have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hpow : ‖WithLp.toLp 2 α‖ ^ 3 ≤ ‖WithLp.toLp 2 α‖ ^ 2 := by
    calc ‖WithLp.toLp 2 α‖ ^ 3 = ‖WithLp.toLp 2 α‖ ^ 2 * ‖WithLp.toLp 2 α‖ := by ring
      _ ≤ ‖WithLp.toLp 2 α‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hα_le_one (sq_nonneg _)
      _ = ‖WithLp.toLp 2 α‖ ^ 2 := mul_one _
  exact ⟨h1, h1.trans (by linarith)⟩
private lemma one_le_norm_evenModesVec {a b : (s : Fin d) → Fin (m s) → ℝ}
    (ha : ∀ s, dotProduct (a s) (a s) = 1) (hb : ∀ s, dotProduct (b s) (b s) = 1)
    (hab : ∀ s, dotProduct (a s) (b s) = 0) (α : Fin d → ℝ) :
    1 ≤ ‖WithLp.toLp 2 (evenModesVec a b α)‖ := by
  refine (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp ?_
  rw [one_pow, evenModesVec, norm_sq_sum_smul_subsetKroneckerVec ha hb hab]
  have hmem : (∅ : Finset (Fin d)) ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ Even S.card) :=
    by simp
  rw [show (1 : ℝ) = (∏ s ∈ (∅ : Finset (Fin d)), α s) ^ 2 by simp]
  exact Finset.single_le_sum (f := fun S : Finset (Fin d) ↦ (∏ s ∈ S, α s) ^ 2)
    (fun _ _ ↦ sq_nonneg _) hmem
private lemma norm_le_norm_oddModesVec {a b : (s : Fin d) → Fin (m s) → ℝ}
    (ha : ∀ s, dotProduct (a s) (a s) = 1) (hb : ∀ s, dotProduct (b s) (b s) = 1)
    (hab : ∀ s, dotProduct (a s) (b s) = 0) (α : Fin d → ℝ) :
    ‖WithLp.toLp 2 α‖ ≤ ‖WithLp.toLp 2 (oddModesVec a b α)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← norm_oddLinearVec ha hb hab, oddLinearVec, oddModesVec,
    norm_sq_sum_smul_subsetKroneckerVec ha hb hab, norm_sq_sum_smul_subsetKroneckerVec ha hb hab]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
  intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; rw [hS]; decide
/-- Cosine alignment bound for normalized `evenModesVec` (`article.tex:466-473`). -/
theorem dotProduct_normalize_evenModesVec_ge {a b : (s : Fin d) → Fin (m s) → ℝ}
    (ha : ∀ s, dotProduct (a s) (a s) = 1) (hb : ∀ s, dotProduct (b s) (b s) = 1)
    (hab : ∀ s, dotProduct (a s) (b s) = 0)
    {α β : Fin d → ℝ} (hα : ‖WithLp.toLp 2 α‖ ≤ Real.sqrt 3 / 2)
    (hβ : ‖WithLp.toLp 2 β‖ ≤ Real.sqrt 3 / 2) :
    1 - (4 * ‖WithLp.toLp 2 α‖ + 4 * ‖WithLp.toLp 2 β‖) ≤
      dotProduct (‖WithLp.toLp 2 (evenModesVec a b α)‖⁻¹ • evenModesVec a b α)
        (‖WithLp.toLp 2 (evenModesVec a b β)‖⁻¹ • evenModesVec a b β) := by
  set z0 := subsetKroneckerVec a b ∅; set xhat := evenModesVec a b α; set yhat := evenModesVec a b β
  have hz0_norm : ‖WithLp.toLp 2 z0‖ = 1 := norm_subsetKroneckerVec_empty ha
  have hz0_ne : z0 ≠ 0 := fun h ↦ by simp [h] at hz0_norm
  have hxh_pos : 0 < ‖WithLp.toLp 2 xhat‖ :=
    lt_of_lt_of_le zero_lt_one (one_le_norm_evenModesVec ha hb hab α)
  have hyh_pos : 0 < ‖WithLp.toLp 2 yhat‖ :=
    lt_of_lt_of_le zero_lt_one (one_le_norm_evenModesVec ha hb hab β)
  have hxh_ne : xhat ≠ 0 := fun h ↦ hxh_pos.ne' (by simp [h])
  have hyh_ne : yhat ≠ 0 := fun h ↦ hyh_pos.ne' (by simp [h])
  have hdiff_x : z0 - xhat = -evenTailVec a b α := by
    rw [show xhat = z0 + evenTailVec a b α from evenModesVec_eq_add_evenTailVec a b α]; abel
  have hdiff_y : z0 - yhat = -evenTailVec a b β := by
    rw [show yhat = z0 + evenTailVec a b β from evenModesVec_eq_add_evenTailVec a b β]; abel
  have hηx : ‖WithLp.toLp 2 (z0 - xhat)‖ ≤ (2 * ‖WithLp.toLp 2 α‖) * ‖WithLp.toLp 2 z0‖ := by
    rw [hdiff_x, hz0_norm, mul_one]; change ‖-WithLp.toLp 2 (evenTailVec a b α)‖ ≤ _
    rw [norm_neg]; exact (norm_evenTailVec_le ha hb hab hα).2
  have hηy : ‖WithLp.toLp 2 (z0 - yhat)‖ ≤ (2 * ‖WithLp.toLp 2 β‖) * ‖WithLp.toLp 2 z0‖ := by
    rw [hdiff_y, hz0_norm, mul_one]; change ‖-WithLp.toLp 2 (evenTailVec a b β)‖ ≤ _
    rw [norm_neg]; exact (norm_evenTailVec_le ha hb hab hβ).2
  have hcos := abs_approx_cosine_dotProduct_sub_le hz0_ne hz0_ne hxh_ne hyh_ne hηx hηy
  have hz0_cos : dotProduct z0 z0 / (‖WithLp.toLp 2 z0‖ * ‖WithLp.toLp 2 z0‖) = 1 := by
    rw [← norm_toLp_sq_eq_dotProduct_self, hz0_norm]; norm_num
  have hhat_cos : dotProduct xhat yhat / (‖WithLp.toLp 2 xhat‖ * ‖WithLp.toLp 2 yhat‖) =
      dotProduct (‖WithLp.toLp 2 xhat‖⁻¹ • xhat) (‖WithLp.toLp 2 yhat‖⁻¹ • yhat) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hz0_cos, hhat_cos] at hcos; linarith [(abs_le.mp hcos).2]
/-- Cosine alignment bound for normalized `oddModesVec` under positive collinearity
$\beta = c \alpha$ (`\label{eq:cosdiff1}`, `article.tex:443-464`). -/
theorem dotProduct_normalize_oddModesVec_ge {a b : (s : Fin d) → Fin (m s) → ℝ}
    (ha : ∀ s, dotProduct (a s) (a s) = 1) (hb : ∀ s, dotProduct (b s) (b s) = 1)
    (hab : ∀ s, dotProduct (a s) (b s) = 0)
    {α : Fin d → ℝ} {c : ℝ} (hα_pos : 0 < ‖WithLp.toLp 2 α‖) (hc : 0 < c)
    (hα : ‖WithLp.toLp 2 α‖ ≤ Real.sqrt 3 / 2) (hβ : ‖WithLp.toLp 2 (c • α)‖ ≤ Real.sqrt 3 / 2) :
    1 - (4 * ‖WithLp.toLp 2 α‖ + 4 * ‖WithLp.toLp 2 (c • α)‖) ≤
      dotProduct (‖WithLp.toLp 2 (oddModesVec a b α)‖⁻¹ • oddModesVec a b α)
        (‖WithLp.toLp 2 (oddModesVec a b (c • α))‖⁻¹ • oddModesVec a b (c • α)) := by
  set β := c • α; set x := oddLinearVec a b α; set y := oddLinearVec a b β
  set xhat := oddModesVec a b α; set yhat := oddModesVec a b β
  have hx_norm : ‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 α‖ := norm_oddLinearVec ha hb hab α
  have hy_norm : ‖WithLp.toLp 2 y‖ = ‖WithLp.toLp 2 β‖ := norm_oddLinearVec ha hb hab β
  have hβ_norm : ‖WithLp.toLp 2 β‖ = c * ‖WithLp.toLp 2 α‖ := by
    change ‖c • WithLp.toLp 2 α‖ = _; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hβ_pos : 0 < ‖WithLp.toLp 2 β‖ := by rw [hβ_norm]; positivity
  have hx_ne : x ≠ 0 := fun h ↦ hα_pos.ne' (by simp [← hx_norm, h])
  have hy_ne : y ≠ 0 := fun h ↦ hβ_pos.ne' (by simp [← hy_norm, h])
  have hxh_pos : 0 < ‖WithLp.toLp 2 xhat‖ :=
    lt_of_lt_of_le hα_pos (norm_le_norm_oddModesVec ha hb hab α)
  have hyh_pos : 0 < ‖WithLp.toLp 2 yhat‖ :=
    lt_of_lt_of_le hβ_pos (norm_le_norm_oddModesVec ha hb hab β)
  have hxh_ne : xhat ≠ 0 := fun h ↦ hxh_pos.ne' (by simp [h])
  have hyh_ne : yhat ≠ 0 := fun h ↦ hyh_pos.ne' (by simp [h])
  have hdiff_x : x - xhat = -oddTailVec a b α := by
    rw [show xhat = x + oddTailVec a b α from oddModesVec_eq_add_oddTailVec a b α]; abel
  have hdiff_y : y - yhat = -oddTailVec a b β := by
    rw [show yhat = y + oddTailVec a b β from oddModesVec_eq_add_oddTailVec a b β]; abel
  have hηx : ‖WithLp.toLp 2 (x - xhat)‖ ≤ (2 * ‖WithLp.toLp 2 α‖) * ‖WithLp.toLp 2 x‖ := by
    rw [hdiff_x, hx_norm]; change ‖-WithLp.toLp 2 (oddTailVec a b α)‖ ≤ _
    rw [norm_neg]; exact (norm_oddTailVec_le ha hb hab hα).2
  have hηy : ‖WithLp.toLp 2 (y - yhat)‖ ≤ (2 * ‖WithLp.toLp 2 β‖) * ‖WithLp.toLp 2 y‖ := by
    rw [hdiff_y, hy_norm]; change ‖-WithLp.toLp 2 (oddTailVec a b β)‖ ≤ _
    rw [norm_neg]; exact (norm_oddTailVec_le ha hb hab hβ).2
  have hcos := abs_approx_cosine_dotProduct_sub_le hx_ne hy_ne hxh_ne hyh_ne hηx hηy
  have hxy_cos : dotProduct x y / (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) = 1 := by
    rw [dotProduct_oddLinearVec ha hb hab, dotProduct_smul, smul_eq_mul,
      ← norm_toLp_sq_eq_dotProduct_self, hx_norm, hy_norm, hβ_norm]
    have hα0 : ‖WithLp.toLp 2 α‖ ≠ 0 := hα_pos.ne'; have hc0 : c ≠ 0 := hc.ne'; field_simp
  have hhat_cos : dotProduct xhat yhat / (‖WithLp.toLp 2 xhat‖ * ‖WithLp.toLp 2 yhat‖) =
      dotProduct (‖WithLp.toLp 2 xhat‖⁻¹ • xhat) (‖WithLp.toLp 2 yhat‖⁻¹ • yhat) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hxy_cos, hhat_cos] at hcos; linarith [(abs_le.mp hcos).2]
/-- Frobenius norm perturbation bound for rank-two orthogonal projectors
$U_1 U_1^T - U_2 U_2^T$ from column inner products (`article.tex:475`). -/
theorem frobenius_norm_twoColMatrix_proj_sub_le {M : ℕ} {q₁ q₂ qt₁ qt₂ : Fin M → ℝ} {δ : ℝ}
    (hU₁ : (twoColMatrix q₁ q₂).IsOrthonormalCols)
    (hU₂ : (twoColMatrix qt₁ qt₂).IsOrthonormalCols) (hδ : 0 ≤ δ)
    (h1 : 1 - δ ≤ dotProduct q₁ qt₁) (h2 : 1 - δ ≤ dotProduct q₂ qt₂) :
    ‖(twoColMatrix q₁ q₂) * (twoColMatrix q₁ q₂)ᵀ -
      (twoColMatrix qt₁ qt₂) * (twoColMatrix qt₁ qt₂)ᵀ‖ ≤ 4 * Real.sqrt δ := by
  set U₁ := twoColMatrix q₁ q₂; set U₂ := twoColMatrix qt₁ qt₂
  have hU₁' := isOrthonormalCols_iff.mp hU₁; have hU₂' := isOrthonormalCols_iff.mp hU₂
  have hq₁ : dotProduct q₁ q₁ = 1 := by
    simpa [U₁, Matrix.mul_apply, dotProduct] using congrFun (congrFun hU₁' 0) 0
  have hq₂ : dotProduct q₂ q₂ = 1 := by
    simpa [U₁, Matrix.mul_apply, dotProduct] using congrFun (congrFun hU₁' 1) 1
  have hqt₁ : dotProduct qt₁ qt₁ = 1 := by
    simpa [U₂, Matrix.mul_apply, dotProduct] using congrFun (congrFun hU₂' 0) 0
  have hqt₂ : dotProduct qt₂ qt₂ = 1 := by
    simpa [U₂, Matrix.mul_apply, dotProduct] using congrFun (congrFun hU₂' 1) 1
  have hd₁ : dotProduct (q₁ - qt₁) (q₁ - qt₁) ≤ 2 * δ := by
    have := norm_sq_sub_of_unit hq₁ hqt₁; rw [norm_toLp_sq_eq_dotProduct_self] at this; linarith
  have hd₂ : dotProduct (q₂ - qt₂) (q₂ - qt₂) ≤ 2 * δ := by
    have := norm_sq_sub_of_unit hq₂ hqt₂; rw [norm_toLp_sq_eq_dotProduct_self] at this; linarith
  have hdiff_sq : ‖U₁ - U₂‖ ^ 2 ≤ (2 * Real.sqrt δ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm,
      Fin.sum_univ_two]
    have hc0 : (∑ i : Fin M, (U₁ - U₂) i 0 * (U₁ - U₂) i 0) =
        dotProduct (q₁ - qt₁) (q₁ - qt₁) := by rfl
    have hc1 : (∑ i : Fin M, (U₁ - U₂) i 1 * (U₁ - U₂) i 1) =
        dotProduct (q₂ - qt₂) (q₂ - qt₂) := by rfl
    rw [hc0, hc1, mul_pow, Real.sq_sqrt hδ]; linarith
  have htr_sq : ‖(U₁ - U₂)ᵀ‖ ^ 2 = ‖U₁ - U₂‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.sum_comm]; rfl
  have hdiff_le := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hdiff_sq
  have htr_le := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (htr_sq.trans_le hdiff_sq)
  have hid : U₁ * U₁ᵀ - U₂ * U₂ᵀ = (U₁ - U₂) * U₁ᵀ + U₂ * (U₁ - U₂)ᵀ := by
    rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub, sub_add_sub_cancel]
  rw [hid]
  calc ‖(U₁ - U₂) * U₁ᵀ + U₂ * (U₁ - U₂)ᵀ‖
      ≤ ‖(U₁ - U₂) * U₁ᵀ‖ + ‖U₂ * (U₁ - U₂)ᵀ‖ := norm_add_le _ _
    _ = ‖U₁ - U₂‖ + ‖(U₁ - U₂)ᵀ‖ := by
        rw [hU₁.frobenius_norm_mul_transpose_right, hU₂.frobenius_norm_mul_left_eq]
    _ ≤ 2 * Real.sqrt δ + 2 * Real.sqrt δ := add_le_add hdiff_le htr_le
    _ = 4 * Real.sqrt δ := by ring
/-- Any two orthonormal-column bases $Q_1, Q_2 \in \mathbb{R}^{M \times 2}$ of the same rank-two
matrix $W = Q_1 R_1 = Q_2 R_2$ (with $\sigma_2(W) > 0$) determine the same orthogonal projector
$Q_1 Q_1^T = Q_2 Q_2^T$. -/
theorem mul_transpose_eq_of_isOrthonormalCols_mul_eq {M : ℕ}
    {W Q₁ Q₂ : Matrix (Fin M) (Fin 2) ℝ} {R₁ R₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ₁ : Q₁.IsOrthonormalCols) (hQ₂ : Q₂.IsOrthonormalCols)
    (hW₁ : W = Q₁ * R₁) (hW₂ : W = Q₂ * R₂) (hpos : 0 < W.singularValue 1) :
    Q₁ * Q₁ᵀ = Q₂ * Q₂ᵀ := by
  have hproj : ∀ {Q_a Q_b : Matrix (Fin M) (Fin 2) ℝ} {R_a R_b : Matrix (Fin 2) (Fin 2) ℝ},
      Q_a.IsOrthonormalCols → Q_b.IsOrthonormalCols → W = Q_a * R_a → W = Q_b * R_b →
      (Q_a * Q_aᵀ) * (Q_b * Q_bᵀ) = Q_b * Q_bᵀ := by
    intro Q_a Q_b R_a R_b hQa hQb hWa hWb
    have hRb_pos : 0 < R_b.singularValue 1 := by
      rw [← hQb.singularValue_mul_left R_b 1, ← hWb]; exact hpos
    have hinj : Function.Injective R_b.toEuclideanLin := fun x y hxy ↦ by
      have h0 := singularValue_min_mul_norm_le_norm_apply (by decide : 1 ≤ 2) R_b (x - y)
      rw [map_sub, hxy, sub_self, norm_zero] at h0
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
    obtain ⟨x₀, hx₀⟩ := LinearMap.injective_iff_surjective.mp hinj (WithLp.toLp 2 ![1, 0])
    obtain ⟨x₁, hx₁⟩ := LinearMap.injective_iff_surjective.mp hinj (WithLp.toLp 2 ![0, 1])
    let X : Matrix (Fin 2) (Fin 2) ℝ := twoColMatrix x₀.ofLp x₁.ofLp
    have hRX : R_b * X = 1 := by
      ext i j; fin_cases j
      · have h0 := congrFun (congrArg WithLp.ofLp hx₀) i
        fin_cases i <;> simpa [X, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Matrix.toEuclideanLin] using h0
      · have h1 := congrFun (congrArg WithLp.ofLp hx₁) i
        fin_cases i <;> simpa [X, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Matrix.toEuclideanLin] using h1
    have hWX : W * X = Q_b := by rw [hWb, Matrix.mul_assoc, hRX, Matrix.mul_one]
    have hPW : (Q_a * Q_aᵀ) * W = W := by
      rw [hWa, ← Matrix.mul_assoc, Matrix.mul_assoc Q_a, isOrthonormalCols_iff.mp hQa,
        Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← hWX, ← Matrix.mul_assoc, hPW]
  calc Q₁ * Q₁ᵀ = (Q₂ * Q₂ᵀ) * (Q₁ * Q₁ᵀ) := (hproj hQ₂ hQ₁ hW₂ hW₁).symm
    _ = ((Q₁ * Q₁ᵀ) * (Q₂ * Q₂ᵀ))ᵀ := by
        simp [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc]
    _ = (Q₂ * Q₂ᵀ)ᵀ := by rw [hproj hQ₁ hQ₂ hW₁ hW₂]
    _ = Q₂ * Q₂ᵀ := by simp [Matrix.transpose_mul, Matrix.transpose_transpose]
private lemma exists_unit_orthogonal_of_two_le {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ}
    (ha : dotProduct a a = 1) : ∃ b : Fin n → ℝ, dotProduct b b = 1 ∧ dotProduct a b = 0 := by
  let U : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ a i
  have hU : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simpa [U, Matrix.mul_apply, dotProduct] using ha
  obtain ⟨U_perp, hUp, horth, _⟩ := exists_isOrthonormalCols_compl hU
  let j₀ : Fin (n - 1) := ⟨0, by omega⟩
  refine ⟨fun i ↦ U_perp i j₀, ?_, ?_⟩
  · simpa [Matrix.mul_apply, dotProduct] using
      congrFun (congrFun (isOrthonormalCols_iff.mp hUp) j₀) j₀
  · simpa [U, Matrix.mul_apply, dotProduct] using congrFun (congrFun horth 0) j₀
private lemma exists_orthonormal_paramVec_of_unit {n : ℕ} (hn : 2 ≤ n) {c₁ c₂ : Fin n → ℝ}
    (hc₁ : dotProduct c₁ c₁ = 1) (hc₂ : dotProduct c₂ c₂ = 1)
    (hle : ‖WithLp.toLp 2 (c₁ - c₂)‖ ≤ ‖WithLp.toLp 2 (c₁ + c₂)‖) :
    ∃ (a b : Fin n → ℝ) (α : ℝ),
      dotProduct a a = 1 ∧ dotProduct b b = 1 ∧ dotProduct a b = 0 ∧
      0 ≤ α ∧ α ≤ 1 ∧ c₁ = paramVecPos a b α ∧ c₂ = paramVecNeg a b α ∧
      (0 < α → 0 < (twoColMatrix c₁ c₂).singularValue 1 ∧
        cond2 (twoColMatrix c₁ c₂) = 1 / α) := by
  by_cases hsub : 0 < ‖WithLp.toLp 2 (c₁ - c₂)‖
  · have hadd : 0 < ‖WithLp.toLp 2 (c₁ + c₂)‖ := lt_of_lt_of_le hsub hle
    have ha := dotProduct_norm_inv_smul_self hadd.ne'
    have hb := dotProduct_norm_inv_smul_self hsub.ne'
    have hab : dotProduct (‖WithLp.toLp 2 (c₁ + c₂)‖⁻¹ • (c₁ + c₂))
        (‖WithLp.toLp 2 (c₁ - c₂)‖⁻¹ • (c₁ - c₂)) = 0 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_add_sub_of_unit hc₁ hc₂, mul_zero, mul_zero]
    obtain ⟨hc₁_eq, hc₂_eq, hcond_eq⟩ := eq_paramVec_of_unitCols hc₁ hc₂ hsub hle
    obtain ⟨_, hsv1, _⟩ := singularValue_and_cond2_twoColMatrix_of_sub_le_add hc₁ hc₂ hsub hle
    exact ⟨_, _, _, ha, hb, hab, (div_pos hsub hadd).le, (div_le_one hadd).mpr hle,
      hc₁_eq, hc₂_eq, fun _ ↦ ⟨by rw [hsv1]; positivity, hcond_eq⟩⟩
  · have hsub0 : WithLp.toLp 2 (c₁ - c₂) = 0 :=
      norm_eq_zero.mp (le_antisymm (not_lt.mp hsub) (norm_nonneg _))
    have hceq : c₁ = c₂ := sub_eq_zero.mp (by simpa using congrArg WithLp.ofLp hsub0)
    obtain ⟨b, hb, hab⟩ := exists_unit_orthogonal_of_two_le hn hc₁
    exact ⟨c₁, b, 0, hc₁, hb, hab, le_rfl, zero_le_one, (by simp [paramVecPos_def]),
      (by simp [paramVecNeg_def, hceq]), fun h ↦ absurd h (lt_irrefl 0)⟩
private lemma normalize_smul_pos {M : ℕ} {c : ℝ} (hc : 0 < c) (v : Fin M → ℝ) :
    ‖WithLp.toLp 2 (c • v)‖⁻¹ • (c • v) = ‖WithLp.toLp 2 v‖⁻¹ • v := by
  have hnorm : ‖WithLp.toLp 2 (c • v)‖ = c * ‖WithLp.toLp 2 v‖ := by
    change ‖c • WithLp.toLp 2 v‖ = _; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  rw [hnorm, mul_inv, smul_smul, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
private lemma kroneckerFactorMatrix_paramVec_basis {a b : (s : Fin d) → Fin (m s) → ℝ}
    (ha : ∀ s, dotProduct (a s) (a s) = 1) (hb : ∀ s, dotProduct (b s) (b s) = 1)
    (hab : ∀ s, dotProduct (a s) (b s) = 0) {γ : Fin d → ℝ}
    (hγ_pos : 0 < ‖WithLp.toLp 2 γ‖) :
    let w₁ := fun s ↦ paramVecPos (a s) (b s) (γ s)
    let w₂ := fun s ↦ paramVecNeg (a s) (b s) (γ s)
    let U := twoColMatrix (‖WithLp.toLp 2 (evenModesVec a b γ)‖⁻¹ • evenModesVec a b γ)
      (‖WithLp.toLp 2 (oddModesVec a b γ)‖⁻¹ • oddModesVec a b γ)
    IsUnitModeFactors w₁ ∧ IsUnitModeFactors w₂ ∧ U.IsOrthonormalCols ∧
      ∃ R : Matrix (Fin 2) (Fin 2) ℝ, kroneckerFactorMatrix w₁ w₂ = U * R := by
  set w₁ := fun s ↦ paramVecPos (a s) (b s) (γ s); set w₂ := fun s ↦ paramVecNeg (a s) (b s) (γ s)
  set U := twoColMatrix (‖WithLp.toLp 2 (evenModesVec a b γ)‖⁻¹ • evenModesVec a b γ)
    (‖WithLp.toLp 2 (oddModesVec a b γ)‖⁻¹ • oddModesVec a b γ)
  have hw₁ : IsUnitModeFactors w₁ :=
    isUnitModeFactors_iff.mpr fun s ↦ dotProduct_paramVecPos_self (ha s) (hb s) (hab s) (γ s)
  have hw₂ : IsUnitModeFactors w₂ :=
    isUnitModeFactors_iff.mpr fun s ↦ dotProduct_paramVecNeg_self (ha s) (hb s) (hab s) (γ s)
  set c₁ := iteratedKroneckerVec w₁; set c₂ := iteratedKroneckerVec w₂
  set c := 2 * ∏ s : Fin d, (Real.sqrt (1 + γ s ^ 2))⁻¹
  have hc_pos : 0 < c :=
    mul_pos two_pos (Finset.prod_pos fun s _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  obtain ⟨hadd_eq, hsub_eq⟩ := iteratedKroneckerVec_paramVec_add_and_sub a b γ
  have hadd_pos : 0 < ‖WithLp.toLp 2 (c₁ + c₂)‖ := by
    rw [hadd_eq]; change 0 < ‖c • WithLp.toLp 2 (evenModesVec a b γ)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    exact mul_pos hc_pos (lt_of_lt_of_le zero_lt_one (one_le_norm_evenModesVec ha hb hab γ))
  have hsub_pos : 0 < ‖WithLp.toLp 2 (c₁ - c₂)‖ := by
    rw [hsub_eq]; change 0 < ‖c • WithLp.toLp 2 (oddModesVec a b γ)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    exact mul_pos hc_pos (lt_of_lt_of_le hγ_pos (norm_le_norm_oddModesVec ha hb hab γ))
  have hU_eq : (twoColUnitSVD c₁ c₂).U = U := by
    rw [twoColUnitSVD_U, hadd_eq, hsub_eq, normalize_smul_pos hc_pos, normalize_smul_pos hc_pos]
  have hsvd := isCompactSVD_twoColUnitSVD hw₁.dotProduct_iteratedKroneckerVec_self
    hw₂.dotProduct_iteratedKroneckerVec_self hadd_pos hsub_pos
  refine ⟨hw₁, hw₂, hU_eq ▸ hsvd.1, Matrix.diagonal (twoColUnitSVD c₁ c₂).s *
    (twoColUnitSVD c₁ c₂).Vᵀ, ?_⟩
  rw [kroneckerFactorMatrix_eq_twoColMatrix, hsvd.2.2.2, CompactSVD.eval_def, hU_eq,
    Matrix.mul_assoc]
/-- **Theorem 4.2 (`\label{th:condappr}` on $\mathcal{Q}_{2,\infty}$, `article.tex:381-476`)**:
for $2 \le d$, $\forall s,\, 2 \le m_s$, $d \le \Omega$, and any $Q \in \mathcal{Q}_{2,\infty}$,
there exists $\tilde{Q} \in \mathcal{Q}_{2,\Omega}$ such that
$\|Q Q^T - \tilde{Q} \tilde{Q}^T\|_F \le 12 / \Omega^{1/4}$ and
$\|Q Q^T - \tilde{Q} \tilde{Q}^T\|_2 \le 12 / \Omega^{1/4}$. -/
theorem exists_q2Omega_approx_of_mem_q2Infty (hd : 2 ≤ d) (hm : ∀ s, 2 ≤ m s)
    {Ω : ℝ} (hΩ : (d : ℝ) ≤ Ω) {Q : Matrix (Fin (∏ s, m s)) (Fin 2) ℝ} (hQ : Q ∈ q2Infty m) :
    ∃ Q_tilde ∈ q2Omega m Ω,
      ‖Q * Qᵀ - Q_tilde * Q_tildeᵀ‖ ≤ 12 / Ω ^ (1 / 4 : ℝ) ∧
      spectralNorm (Q * Qᵀ - Q_tilde * Q_tildeᵀ) ≤ 12 / Ω ^ (1 / 4 : ℝ) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hΩ_ge2 : (2 : ℝ) ≤ Ω := hd_real.trans hΩ; have hΩ_pos : 0 < Ω := by linarith
  have hrpow_pos : 0 < Ω ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hΩ_pos _
  obtain ⟨hQ_ortho, w₁, w₂, R, hw₁, hw₂, hW_eq, hW_pos⟩ := mem_q2Infty_iff.mp hQ
  by_cases hcond_le : cond2 (kroneckerFactorMatrix w₁ w₂) ≤ Ω
  · refine ⟨Q, mem_q2Omega_iff.mpr ⟨hQ_ortho, w₁, w₂, R, hw₁, hw₂, hW_eq, hW_pos, hcond_le⟩,
      by rw [sub_self, norm_zero]; positivity, by rw [sub_self, spectralNorm_zero]; positivity⟩
  · have hcond_gt : Ω < cond2 (kroneckerFactorMatrix w₁ w₂) := not_le.mp hcond_le
    let ε : Fin d → ℝ := fun s ↦ if 0 ≤ dotProduct (w₁ s) (w₂ s) then 1 else -1
    let w₂' : (s : Fin d) → Fin (m s) → ℝ := fun s ↦ ε s • w₂ s
    have hε_sq (s : Fin d) : ε s * ε s = 1 := by dsimp only [ε]; split_ifs <;> norm_num
    have hε_abs (s : Fin d) : |ε s| = 1 := by dsimp only [ε]; split_ifs <;> norm_num
    have hw₂' : IsUnitModeFactors w₂' := isUnitModeFactors_iff.mpr fun s ↦ by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hε_sq s,
        one_mul, hw₂.dotProduct_self s]
    have hdot_nonneg (s : Fin d) : 0 ≤ dotProduct (w₁ s) (w₂' s) := by
      dsimp only [w₂', ε]; rw [dotProduct_smul, smul_eq_mul]; split_ifs with h <;> linarith
    have hle_mode (s : Fin d) :
        ‖WithLp.toLp 2 (w₁ s - w₂' s)‖ ≤ ‖WithLp.toLp 2 (w₁ s + w₂' s)‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sq_sub_of_unit (hw₁.dotProduct_self s) (hw₂'.dotProduct_self s),
        norm_sq_add_of_unit (hw₁.dotProduct_self s) (hw₂'.dotProduct_self s)]
      linarith [hdot_nonneg s]
    set σ : ℝ := ∏ s : Fin d, ε s
    have hσ_abs : |σ| = 1 := by rw [Finset.abs_prod]; exact Finset.prod_eq_one fun s _ ↦ hε_abs s
    have hkr_w₂' : iteratedKroneckerVec w₂' = σ • iteratedKroneckerVec w₂ :=
      iteratedKroneckerVec_smul ε w₂
    have hW'_eq : kroneckerFactorMatrix w₁ w₂' = Q * (R * !![1, 0; 0, σ]) := by
      rw [← Matrix.mul_assoc, ← hW_eq]; ext p j; fin_cases j <;>
        simp [kroneckerFactorMatrix_def, hkr_w₂', Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    have hdot_kr_abs : |dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂')| =
        |dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂)| := by
      rw [hkr_w₂', dotProduct_smul, smul_eq_mul, abs_mul, hσ_abs, one_mul]
    have hsv1_eq : (kroneckerFactorMatrix w₁ w₂').singularValue 1 =
        (kroneckerFactorMatrix w₁ w₂).singularValue 1 := by
      rw [singularValue_one_unitCols (by simpa using hw₁.dotProduct_iteratedKroneckerVec_self)
          (by simpa using hw₂'.dotProduct_iteratedKroneckerVec_self),
        singularValue_one_unitCols (by simpa using hw₁.dotProduct_iteratedKroneckerVec_self)
          (by simpa using hw₂.dotProduct_iteratedKroneckerVec_self)]
      simp only [kroneckerFactorMatrix_apply_zero, kroneckerFactorMatrix_apply_one, hdot_kr_abs]
    have hcond_eq : cond2 (kroneckerFactorMatrix w₁ w₂') = cond2 (kroneckerFactorMatrix w₁ w₂) := by
      rw [cond2_unitCols (by simpa using hw₁.dotProduct_iteratedKroneckerVec_self)
          (by simpa using hw₂'.dotProduct_iteratedKroneckerVec_self),
        cond2_unitCols (by simpa using hw₁.dotProduct_iteratedKroneckerVec_self)
          (by simpa using hw₂.dotProduct_iteratedKroneckerVec_self)]
      simp only [kroneckerFactorMatrix_apply_zero, kroneckerFactorMatrix_apply_one, hdot_kr_abs]
    have hW'_pos : 0 < (kroneckerFactorMatrix w₁ w₂').singularValue 1 := hsv1_eq ▸ hW_pos
    have hW'_cond : Ω < cond2 (kroneckerFactorMatrix w₁ w₂') := hcond_eq ▸ hcond_gt
    choose a b α ha hb hab hα_nn hα_le1 hw₁_eq hw₂'_eq hα_cond using fun s ↦
      exists_orthonormal_paramVec_of_unit (hm s) (hw₁.dotProduct_self s)
        (hw₂'.dotProduct_self s) (hle_mode s)
    have hα_lt (s : Fin d) : α s < 1 / Ω := by
      rcases eq_or_lt_of_le (hα_nn s) with h0 | hpos <;> [ (rw [← h0]; positivity); skip]
      obtain ⟨hsv_s, hcond_s⟩ := hα_cond s hpos
      rw [← modeFactorMatrix_eq_twoColMatrix] at hsv_s hcond_s
      have hle_s := (cond2_kroneckerFactorMatrix_le_modeFactorMatrix hw₁ hw₂' s hsv_s).2
      have hlt : Ω < 1 / α s := hW'_cond.trans_le (hle_s.trans_eq hcond_s)
      exact (lt_div_iff₀ hΩ_pos).mpr (by linarith [(lt_div_iff₀ hpos).mp hlt])
    have hex_pos : ∃ s : Fin d, 0 < α s := by
      by_contra h_all; push Not at h_all
      have hα0 : ∀ s, α s = 0 := fun s ↦ le_antisymm (h_all s) (hα_nn s)
      have hw_eq : w₁ = w₂' := by
        funext s; rw [hw₁_eq s, hw₂'_eq s, hα0 s]; simp [paramVecPos_def, paramVecNeg_def]
      have h0 := hW'_pos
      rw [singularValue_one_unitCols (by simpa using hw₁.dotProduct_iteratedKroneckerVec_self)
        (by simpa using hw₂'.dotProduct_iteratedKroneckerVec_self)] at h0
      simp [hw_eq, hw₂'.dotProduct_iteratedKroneckerVec_self] at h0
    rcases hex_pos with ⟨s₀, hs₀_pos⟩
    obtain ⟨s_max, _, hs_max⟩ := Finset.exists_max_image Finset.univ α ⟨s₀, Finset.mem_univ s₀⟩
    have hα_max_pos : 0 < α s_max := lt_of_lt_of_le hs₀_pos (hs_max s₀ (Finset.mem_univ s₀))
    have hα_max_lt : α s_max < 1 / Ω := hα_lt s_max
    have hα_norm_pos : 0 < ‖WithLp.toLp 2 α‖ :=
      norm_pos_iff.mpr fun h0 ↦ hα_max_pos.ne' (congrFun (congrArg WithLp.ofLp h0) s_max)
    set c : ℝ := 1 / (Ω * α s_max); have hc_pos : 0 < c := by positivity
    have h1_lt_c : 1 < c := (lt_div_iff₀ (mul_pos hΩ_pos hα_max_pos)).mpr
      (by linarith [(lt_div_iff₀ hΩ_pos).mp hα_max_lt])
    set β : Fin d → ℝ := c • α
    have hβ_smax : β s_max = 1 / Ω := by
      dsimp only [β, c]; rw [Pi.smul_apply, smul_eq_mul]
      have hne : α s_max ≠ 0 := hα_max_pos.ne'; field_simp
    have hβ_le (s : Fin d) : β s ≤ 1 / Ω := by
      rw [← hβ_smax]; exact mul_le_mul_of_nonneg_left (hs_max s (Finset.mem_univ s)) hc_pos.le
    have hβ_nn (s : Fin d) : 0 ≤ β s := mul_nonneg hc_pos.le (hα_nn s)
    have hα_le_β (s : Fin d) : α s ≤ β s := by
      dsimp only [β]; rw [Pi.smul_apply, smul_eq_mul]; nlinarith [hα_nn s, h1_lt_c]
    have hβ_norm_le : ‖WithLp.toLp 2 β‖ ≤ 1 / Real.sqrt Ω := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [norm_toLp_sq_eq_dotProduct_self, dotProduct, one_div, inv_pow, Real.sq_sqrt hΩ_pos.le]
      calc ∑ s : Fin d, β s * β s
          ≤ ∑ _s : Fin d, (1 / Ω) * (1 / Ω) :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul (hβ_le s) (hβ_le s) (hβ_nn s) (by positivity)
        _ = (d : ℝ) * (1 / Ω) ^ 2 := by simp [sq]
        _ ≤ Ω * (1 / Ω) ^ 2 := mul_le_mul_of_nonneg_right hΩ (sq_nonneg _)
        _ = Ω⁻¹ := by have : Ω ≠ 0 := hΩ_pos.ne'; field_simp
    have hα_norm_le_β : ‖WithLp.toLp 2 α‖ ≤ ‖WithLp.toLp 2 β‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_toLp_sq_eq_dotProduct_self, norm_toLp_sq_eq_dotProduct_self]
      exact Finset.sum_le_sum fun s _ ↦ mul_le_mul (hα_le_β s) (hα_le_β s) (hα_nn s) (hβ_nn s)
    have hα_norm_le : ‖WithLp.toLp 2 α‖ ≤ 1 / Real.sqrt Ω := hα_norm_le_β.trans hβ_norm_le
    have hinv_sqrt_le : 1 / Real.sqrt Ω ≤ Real.sqrt 3 / 2 := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, div_pow, one_pow, Real.sq_sqrt hΩ_pos.le,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hΩ_ge2]
    have hα_sqrt3 : ‖WithLp.toLp 2 α‖ ≤ Real.sqrt 3 / 2 := hα_norm_le.trans hinv_sqrt_le
    have hβ_sqrt3 : ‖WithLp.toLp 2 β‖ ≤ Real.sqrt 3 / 2 := hβ_norm_le.trans hinv_sqrt_le
    set q₁ := ‖WithLp.toLp 2 (evenModesVec a b α)‖⁻¹ • evenModesVec a b α
    set q₂ := ‖WithLp.toLp 2 (oddModesVec a b α)‖⁻¹ • oddModesVec a b α
    set qt₁ := ‖WithLp.toLp 2 (evenModesVec a b β)‖⁻¹ • evenModesVec a b β
    set qt₂ := ‖WithLp.toLp 2 (oddModesVec a b β)‖⁻¹ • oddModesVec a b β
    set U₁ := twoColMatrix q₁ q₂; set Q_tilde := twoColMatrix qt₁ qt₂
    have hβ_norm_pos : 0 < ‖WithLp.toLp 2 β‖ := lt_of_lt_of_le hα_norm_pos hα_norm_le_β
    obtain ⟨_, _, hU₁_ortho, R₁, hW₁_eq⟩ :=
      kroneckerFactorMatrix_paramVec_basis ha hb hab hα_norm_pos
    have hw₁_fun : (fun s ↦ paramVecPos (a s) (b s) (α s)) = w₁ := funext fun s ↦ (hw₁_eq s).symm
    have hw₂'_fun : (fun s ↦ paramVecNeg (a s) (b s) (α s)) = w₂' := funext fun s ↦ (hw₂'_eq s).symm
    rw [hw₁_fun, hw₂'_fun] at hW₁_eq
    have hQ_proj_eq : Q * Qᵀ = U₁ * U₁ᵀ :=
      mul_transpose_eq_of_isOrthonormalCols_mul_eq hQ_ortho hU₁_ortho hW'_eq hW₁_eq hW'_pos
    obtain ⟨hwt₁, hwt₂, hQt_ortho, Rt, hWt_eq⟩ :=
      kroneckerFactorMatrix_paramVec_basis ha hb hab hβ_norm_pos
    set wt₁ := fun s ↦ paramVecPos (a s) (b s) (β s)
    set wt₂ := fun s ↦ paramVecNeg (a s) (b s) (β s)
    have hβ_smax_pos : 0 < β s_max := by rw [hβ_smax]; positivity
    have hβ_smax_le1 : β s_max ≤ 1 := by
      rw [hβ_smax]; exact div_le_one_of_le₀ (by linarith) hΩ_pos.le
    obtain ⟨hsv_smax, hcond_smax⟩ := singularValue_and_cond2_twoColMatrix_paramVec
      (ha s_max) (hb s_max) (hab s_max) hβ_smax_pos hβ_smax_le1
    rw [← modeFactorMatrix_eq_twoColMatrix wt₁ wt₂ s_max] at hsv_smax hcond_smax
    rw [hβ_smax, one_div_one_div] at hcond_smax
    obtain ⟨hWt_pos, hWt_cond⟩ :=
      cond2_kroneckerFactorMatrix_le_modeFactorMatrix hwt₁ hwt₂ s_max hsv_smax
    have hQt_mem : Q_tilde ∈ q2Omega m Ω := mem_q2Omega_iff.mpr
      ⟨hQt_ortho, wt₁, wt₂, Rt, hwt₁, hwt₂, hWt_eq, hWt_pos, hWt_cond.trans_eq hcond_smax⟩
    set δ : ℝ := 8 / Real.sqrt Ω; have hδ_nn : 0 ≤ δ := by positivity
    have hδ_bound : 4 * ‖WithLp.toLp 2 α‖ + 4 * ‖WithLp.toLp 2 β‖ ≤ δ := by
      have h8 : 4 * (1 / Real.sqrt Ω) + 4 * (1 / Real.sqrt Ω) = δ := by dsimp only [δ]; ring
      linarith [hα_norm_le, hβ_norm_le]
    have hcos1 : 1 - δ ≤ dotProduct q₁ qt₁ := by
      linarith [dotProduct_normalize_evenModesVec_ge ha hb hab hα_sqrt3 hβ_sqrt3]
    have hcos2 : 1 - δ ≤ dotProduct q₂ qt₂ := by
      linarith [dotProduct_normalize_oddModesVec_ge ha hb hab hα_norm_pos hc_pos hα_sqrt3 hβ_sqrt3]
    have hproj_frob := frobenius_norm_twoColMatrix_proj_sub_le hU₁_ortho hQt_ortho hδ_nn hcos1 hcos2
    have h4sqrtδ : 4 * Real.sqrt δ ≤ 12 / Ω ^ (1 / 4 : ℝ) := by
      dsimp only [δ]; rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 8)]
      have hsqrt_sqrt : Real.sqrt (Real.sqrt Ω) = Ω ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hΩ_pos.le]; norm_num
      have hsqrt8 : Real.sqrt 8 ≤ 3 :=
        (Real.sqrt_le_sqrt (by norm_num : (8 : ℝ) ≤ 3 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
      rw [hsqrt_sqrt, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hrpow_pos.le
    have hfrob : ‖Q * Qᵀ - Q_tilde * Q_tildeᵀ‖ ≤ 12 / Ω ^ (1 / 4 : ℝ) := by
      rw [hQ_proj_eq]; exact hproj_frob.trans h4sqrtδ
    exact ⟨Q_tilde, hQt_mem, hfrob, (spectralNorm_le_frobenius_norm _).trans hfrob⟩
/-- **Theorem 4.2 (`\label{th:condappr}` on $\mathcal{Q}_2 = \overline{\mathcal{Q}_{2,\infty}}$,
`article.tex:381-388`)**: for $2 \le d$, $\forall s,\, 2 \le m_s$, $d \le \Omega$, and any
$Q \in \mathcal{Q}_2$, there exists $\tilde{Q} \in \mathcal{Q}_{2,\Omega}$ such that
$\|Q Q^T - \tilde{Q} \tilde{Q}^T\|_F \le 13 / \Omega^{1/4}$ and
$\|Q Q^T - \tilde{Q} \tilde{Q}^T\|_2 \le 13 / \Omega^{1/4}$. -/
theorem exists_q2Omega_approx_of_mem_q2Set (hd : 2 ≤ d) (hm : ∀ s, 2 ≤ m s)
    {Ω : ℝ} (hΩ : (d : ℝ) ≤ Ω) {Q : Matrix (Fin (∏ s, m s)) (Fin 2) ℝ} (hQ : Q ∈ q2Set m) :
    ∃ Q_tilde ∈ q2Omega m Ω,
      ‖Q * Qᵀ - Q_tilde * Q_tildeᵀ‖ ≤ 13 / Ω ^ (1 / 4 : ℝ) ∧
      spectralNorm (Q * Qᵀ - Q_tilde * Q_tildeᵀ) ≤ 13 / Ω ^ (1 / 4 : ℝ) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hΩ_pos : 0 < Ω := by linarith
  have hrpow_pos : 0 < Ω ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hΩ_pos _
  have hε_pos : 0 < 1 / (2 * Ω ^ (1 / 4 : ℝ)) := by positivity
  have hQ_cl : Q ∈ closure (q2Infty m) := by rwa [← q2Set_def]
  obtain ⟨Q', hQ'_mem, hdist⟩ := Metric.mem_closure_iff.mp hQ_cl (1 / (2 * Ω ^ (1 / 4 : ℝ))) hε_pos
  rw [dist_eq_norm] at hdist
  have hQ_ortho : Q.IsOrthonormalCols := isOrthonormalCols_of_mem_q2Set hQ
  have hQ'_ortho : Q'.IsOrthonormalCols := (mem_q2Infty_iff.mp hQ'_mem).1
  have htr_eq : ‖(Q - Q')ᵀ‖ = ‖Q - Q'‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.sum_comm]; rfl
  have hQQ'_le : ‖Q * Qᵀ - Q' * Q'ᵀ‖ ≤ 1 / Ω ^ (1 / 4 : ℝ) := by
    have hid : Q * Qᵀ - Q' * Q'ᵀ = (Q - Q') * Qᵀ + Q' * (Q - Q')ᵀ := by
      rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub, sub_add_sub_cancel]
    rw [hid]
    calc ‖(Q - Q') * Qᵀ + Q' * (Q - Q')ᵀ‖
        ≤ ‖(Q - Q') * Qᵀ‖ + ‖Q' * (Q - Q')ᵀ‖ := norm_add_le _ _
      _ = ‖Q - Q'‖ + ‖(Q - Q')ᵀ‖ := by
          rw [hQ_ortho.frobenius_norm_mul_transpose_right, hQ'_ortho.frobenius_norm_mul_left_eq]
      _ = 2 * ‖Q - Q'‖ := by rw [htr_eq]; ring
      _ ≤ 2 * (1 / (2 * Ω ^ (1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hdist.le zero_le_two
      _ = 1 / Ω ^ (1 / 4 : ℝ) := by ring
  obtain ⟨Q_tilde, hQt_mem, hQ'Qt_frob, _⟩ :=
    exists_q2Omega_approx_of_mem_q2Infty hd hm hΩ hQ'_mem
  have hfrob : ‖Q * Qᵀ - Q_tilde * Q_tildeᵀ‖ ≤ 13 / Ω ^ (1 / 4 : ℝ) := by
    calc ‖Q * Qᵀ - Q_tilde * Q_tildeᵀ‖
        = ‖(Q * Qᵀ - Q' * Q'ᵀ) + (Q' * Q'ᵀ - Q_tilde * Q_tildeᵀ)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖Q * Qᵀ - Q' * Q'ᵀ‖ + ‖Q' * Q'ᵀ - Q_tilde * Q_tildeᵀ‖ := norm_add_le _ _
      _ ≤ 1 / Ω ^ (1 / 4 : ℝ) + 12 / Ω ^ (1 / 4 : ℝ) := add_le_add hQQ'_le hQ'Qt_frob
      _ = 13 / Ω ^ (1 / 4 : ℝ) := by ring
  exact ⟨Q_tilde, hQt_mem, hfrob, (spectralNorm_le_frobenius_norm _).trans hfrob⟩
end ConditionedBasisApprox
end Papers.arxiv_2312_02088
