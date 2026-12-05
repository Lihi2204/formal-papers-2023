module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Zhang, Mingjie Shao, Qiang Li, Ju Liu,
   "An efficient algorithm for multiuser sum-rate maximization of large-scale active RIS-aided
   MIMO system", arXiv:2312.07941 (v1), https://arxiv.org/abs/2312.07941. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_07941/README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2312_07941.Projection
public import Papers.arxiv_2312_07941.WMMSE

/-!
# Section 3.2: The Active-RIS `ϕ`-Subproblem and Proximal Distance Update

This module formalizes the active-RIS reflection coefficient `ϕ`-subproblem (Equation (6),
lines 201–218), its proximal distance reformulation (Equation (7), lines 220–232), its distance
majorization surrogate (Equation (8), lines 233–243), and the closed-form update
`ϕ^{ℓ+1} = (Q + μ I_N)⁻¹ (z + μ Π_{C_BR ∩ C_RIS}(ϕ^ℓ))` (line 246) from Section 3.2 of
Qian Zhang, Mingjie Shao, Qiang Li, and Ju Liu, *"An efficient algorithm for multiuser sum-rate
maximization of large-scale active RIS-aided MIMO system"* (`arXiv:2312.07941v1`).

## Main declarations

* `Papers.arxiv_2312_07941.precoderCovMatrix`: Sum-of-outer-products matrix
  `W = ∑_{i=1}^K w_i w_i^H` (line 210) and its positive semidefiniteness
  `posSemidef_precoderCovMatrix`.
* `Papers.arxiv_2312_07941.risQMatrix`: Quadratic matrix `Q` of Equation (6) (lines 214–215) and
  its positive semidefiniteness `posSemidef_risQMatrix`.
* `Papers.arxiv_2312_07941.risZVec`, `Papers.arxiv_2312_07941.risZVecPrinted`: Linear vector `z`
  of Equation (6) (using the direct BS-user channel `\bar{h}_k` vs. the printed symbol `h_k` on
  line 216), together with the exact WMMSE expansions
  `wmmseObjective_star_sub_zero_eq_risQuadObjective` and
  `wmmseObjective_sub_zero_eq_risQuadObjective_conj`, and the counterexamples
  `errata_risZVecPrinted_counterexample` and `errata_risQuadObjective_unconjugated_counterexample`.
* `Papers.arxiv_2312_07941.risQuadObjective`, `Papers.arxiv_2312_07941.risPDAObjective`,
  `Papers.arxiv_2312_07941.risMajorizedObjective`: Objective functions of Equations (6), (7),
  and (8), majorization bound `risPDAObjective_le_risMajorizedObjective`, tightness
  `risMajorizedObjective_self_eq_risPDAObjective`, and monotone PDA descent
  `risPDAObjective_risUpdatePhi_le`.
* `Papers.arxiv_2312_07941.risUpdatePhi`, `Papers.arxiv_2312_07941.risUpdatePhiConj`,
  `Papers.arxiv_2312_07941.risMajorizedObjective_sub_risUpdatePhi`,
  `Papers.arxiv_2312_07941.isMinOn_risMajorizedObjective`,
  `Papers.arxiv_2312_07941.risMajorizedObjective_eq_min_iff`: Closed-form updates (line 246
  and its conjugate-consistent counterpart in the original `ϕ` variable), exact quadratic
  completion of the square, global optimality, and uniqueness.
* Hermitian quadratic-form and complex scalar helpers (`ofReal_nonneg_complex`,
  `ofReal_pos_complex`, `ofReal_mul_re_complex`, `isHermitian_dotProduct_mulVec_im`,
  `star_dotProduct_star`, `posSemidef_map_star`).
-/

@[expose] public section

namespace Papers.arxiv_2312_07941

open Matrix Complex
open scoped BigOperators Matrix ComplexOrder

/-! ## General Hermitian quadratic optimization and positive-definite matrix inversion -/

theorem ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨hr, rfl⟩

theorem ofReal_pos_complex {r : ℝ} (hr : 0 < r) : (0 : ℂ) < (r : ℂ) :=
  Complex.pos_iff.mpr ⟨hr, rfl⟩

theorem ofReal_mul_re_complex (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp [Complex.mul_re]

theorem star_dotProduct_mulVec_of_isHermitian {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (x y : Fin d → ℂ) :
    star (star x ⬝ᵥ (M *ᵥ y)) = star y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, hM.eq]

/-- For a Hermitian matrix `M`, the quadratic form `x^H M x` has zero imaginary part. -/
theorem isHermitian_dotProduct_mulVec_im {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (x : Fin d → ℂ) :
    (star x ⬝ᵥ (M *ᵥ x)).im = 0 :=
  Complex.conj_eq_iff_im.mp (star_dotProduct_mulVec_of_isHermitian hM x x)

/-- For a Hermitian matrix `M`, `(x - y)^H M (x - y)` expands as
`x^H M x - 2 Re(x^H (M y)) + y^H M y`. -/
theorem isHermitian_quadForm_sub_re {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (x y : Fin d → ℂ) :
    (star (x - y) ⬝ᵥ (M *ᵥ (x - y))).re =
      (star x ⬝ᵥ (M *ᵥ x)).re - 2 * (star x ⬝ᵥ (M *ᵥ y)).re +
        (star y ⬝ᵥ (M *ᵥ y)).re := by
  have hsymm : (star y ⬝ᵥ (M *ᵥ x)).re = (star x ⬝ᵥ (M *ᵥ y)).re := by
    rw [← star_dotProduct_mulVec_of_isHermitian hM x y, Complex.star_def, Complex.conj_re]
  simp only [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
    Complex.sub_re]
  linarith

/-- If `M` is positive semidefinite and `μ > 0`, then `M + μ I` is positive definite. -/
theorem posDef_add_smul_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) {μ : ℝ} (hμ : 0 < μ) :
    (M + (μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef := by
  have h1 : ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (ofReal_pos_complex hμ)
  exact Matrix.PosDef.posSemidef_add hM h1

/-- If `M` is positive semidefinite and `μ > 0`, then `M + μ I` is invertible (`IsUnit`) and
`(M + μ I) *ᵥ ((M + μ I)⁻¹ *ᵥ b) = b`. -/
theorem isUnit_add_smul_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) {μ : ℝ} (hμ : 0 < μ) :
    IsUnit (M + (μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :=
  (posDef_add_smul_one hM hμ).isUnit

theorem mulVec_inv_add_smul_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) {μ : ℝ} (hμ : 0 < μ) (b : Fin d → ℂ) :
    (M + (μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
      ((M + (μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹ *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp (isUnit_add_smul_one hM hμ)),
    Matrix.one_mulVec]

/-- Action of a rank-one outer product `a b^T` on a vector `v`:
`(a b^T) v = (b ⬝ᵥ v) • a`. -/
theorem vecMulVec_mulVec {d : ℕ} (a b v : Fin d → ℂ) :
    Matrix.vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext m
  simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum,
    mul_left_comm, mul_comm]

theorem star_dotProduct_star {d : ℕ} (a b : Fin d → ℂ) :
    star a ⬝ᵥ b = star (star b ⬝ᵥ a) := by
  simp [dotProduct, mul_comm]

/-! ## The precoder covariance matrix `W` and active-RIS quadratic matrix `Q` (lines 210–215) -/

/-- The precoder outer-product sum `W = ∑_{i=1}^K w_i w_i^H` (Section 3.2, line 210). -/
def precoderCovMatrix {M K : ℕ} (w : Fin K → Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ i : Fin K, Matrix.vecMulVec (w i) (star (w i))

theorem precoderCovMatrix_def {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    precoderCovMatrix w = ∑ i : Fin K, Matrix.vecMulVec (w i) (star (w i)) := rfl

theorem posSemidef_precoderCovMatrix {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    (precoderCovMatrix w).PosSemidef := by
  rw [precoderCovMatrix_def]
  exact Matrix.posSemidef_sum Finset.univ fun i _ =>
    Matrix.posSemidef_vecMulVec_self_star (w i)

theorem isHermitian_precoderCovMatrix {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    (precoderCovMatrix w).IsHermitian :=
  (posSemidef_precoderCovMatrix w).isHermitian

/-- For any vector `v ∈ ℂ^M`, `v^H W v = ∑_{i=1}^K |v^H w_i|²`. -/
theorem quadForm_precoderCovMatrix_re {M K : ℕ} (w : Fin K → Fin M → ℂ) (v : Fin M → ℂ) :
    (star v ⬝ᵥ (precoderCovMatrix w *ᵥ v)).re =
      ∑ i : Fin K, ‖star v ⬝ᵥ w i‖ ^ 2 := by
  rw [precoderCovMatrix_def, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vecMulVec_mulVec, dotProduct_smul, smul_eq_mul,
    star_dotProduct_star (w i) v, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The quadratic matrix `Q` for the `ϕ`-subproblem (Equation (6), lines 214–215):
`Q = ∑_{k=1}^K |u_k|² ρ_k Diag(f_k^H) G W G^H Diag(f_k)
  + σ_v² ∑_{k=1}^K |u_k|² ρ_k Diag(f_k^H) Diag(f_k)`. -/
noncomputable def risQMatrix {M N K : ℕ} (f : Fin K → Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (w : Fin K → Fin M → ℂ)
    (u : Fin K → ℂ) (ρ : Fin K → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (∑ k : Fin K, ((‖u k‖ ^ 2 * ρ k : ℝ) : ℂ) •
    (Matrix.diagonal (star (f k)) * G * precoderCovMatrix w * Gᴴ * Matrix.diagonal (f k))) +
  ((σv ^ 2 : ℝ) : ℂ) • (∑ k : Fin K, ((‖u k‖ ^ 2 * ρ k : ℝ) : ℂ) •
    (Matrix.diagonal (star (f k)) * Matrix.diagonal (f k)))

theorem risQMatrix_def {M N K : ℕ} (f : Fin K → Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (w : Fin K → Fin M → ℂ)
    (u : Fin K → ℂ) (ρ : Fin K → ℝ) :
    risQMatrix f G σv w u ρ =
      (∑ k : Fin K, ((‖u k‖ ^ 2 * ρ k : ℝ) : ℂ) •
        (Matrix.diagonal (star (f k)) * G * precoderCovMatrix w * Gᴴ * Matrix.diagonal (f k))) +
      ((σv ^ 2 : ℝ) : ℂ) • (∑ k : Fin K, ((‖u k‖ ^ 2 * ρ k : ℝ) : ℂ) •
        (Matrix.diagonal (star (f k)) * Matrix.diagonal (f k))) := rfl

/-- When `ρ_k ≥ 0` for all `k`, the matrix `Q` of Equation (6) is positive semidefinite. -/
theorem posSemidef_risQMatrix {M N K : ℕ} (f : Fin K → Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (w : Fin K → Fin M → ℂ)
    (u : Fin K → ℂ) (ρ : Fin K → ℝ) (hρ : ∀ k, 0 ≤ ρ k) :
    (risQMatrix f G σv w u ρ).PosSemidef := by
  rw [risQMatrix_def]
  refine Matrix.PosSemidef.add ?_ ?_
  · refine Matrix.posSemidef_sum Finset.univ fun k _ => ?_
    have hc : (0 : ℂ) ≤ ((‖u k‖ ^ 2 * ρ k : ℝ) : ℂ) :=
      ofReal_nonneg_complex (mul_nonneg (sq_nonneg _) (hρ k))
    have hfactor : Matrix.diagonal (star (f k)) * G * precoderCovMatrix w * Gᴴ *
        Matrix.diagonal (f k) =
        (Gᴴ * Matrix.diagonal (f k))ᴴ * precoderCovMatrix w *
          (Gᴴ * Matrix.diagonal (f k)) := by
      simp [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    rw [hfactor]
    exact ((posSemidef_precoderCovMatrix w).conjTranspose_mul_mul_same
      (Gᴴ * Matrix.diagonal (f k))).smul hc
  · have hσvC : (0 : ℂ) ≤ ((σv ^ 2 : ℝ) : ℂ) := ofReal_nonneg_complex (sq_nonneg σv)
    refine (Matrix.posSemidef_sum Finset.univ fun k _ => ?_).smul hσvC
    have hc : (0 : ℂ) ≤ ((‖u k‖ ^ 2 * ρ k : ℝ) : ℂ) :=
      ofReal_nonneg_complex (mul_nonneg (sq_nonneg _) (hρ k))
    have hdiag : Matrix.diagonal (star (f k)) * Matrix.diagonal (f k) =
        (Matrix.diagonal (f k))ᴴ * Matrix.diagonal (f k) := by
      rw [Matrix.diagonal_conjTranspose]
    rw [hdiag]
    exact (Matrix.posSemidef_conjTranspose_mul_self (Matrix.diagonal (f k))).smul hc

theorem isHermitian_risQMatrix {M N K : ℕ} (f : Fin K → Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (w : Fin K → Fin M → ℂ)
    (u : Fin K → ℂ) (ρ : Fin K → ℝ) (hρ : ∀ k, 0 ≤ ρ k) :
    (risQMatrix f G σv w u ρ).IsHermitian :=
  (posSemidef_risQMatrix f G σv w u ρ hρ).isHermitian

/-! ## The linear vector `z` and quadratic objective of Equation (6) (lines 204, 216) -/

/-- The linear vector `z` of Equation (6) using the `ϕ`-independent direct BS-user channel
`\bar{h}_k` (repairing the symbol `h_k` printed in line 216):
`z = ∑_{k=1}^K Diag(f_k^H) G (ρ_k u_k^* w_k - ρ_k |u_k|² W \bar{h}_k)`. -/
noncomputable def risZVec {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (u : Fin K → ℂ) (ρ : Fin K → ℝ) : Fin N → ℂ :=
  ∑ k : Fin K, (Matrix.diagonal (star (f k)) * G) *ᵥ
    (((ρ k : ℂ) * star (u k)) • w k -
      (((ρ k * ‖u k‖ ^ 2 : ℝ) : ℂ) • (precoderCovMatrix w *ᵥ hbar k)))

theorem risZVec_def {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (u : Fin K → ℂ) (ρ : Fin K → ℝ) :
    risZVec hbar f G w u ρ =
      ∑ k : Fin K, (Matrix.diagonal (star (f k)) * G) *ᵥ
        (((ρ k : ℂ) * star (u k)) • w k -
          (((ρ k * ‖u k‖ ^ 2 : ℝ) : ℂ) • (precoderCovMatrix w *ᵥ hbar k))) := rfl

/-- The literal printed expression for `z` in line 216 of `arXiv:2312.07941v1`, where the second
term inside the parentheses writes the combined channel `h_k(ϕ)` instead of the direct channel
`\bar{h}_k`. -/
noncomputable def risZVecPrinted {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (u : Fin K → ℂ) (ρ : Fin K → ℝ) : Fin N → ℂ :=
  ∑ k : Fin K, (Matrix.diagonal (star (f k)) * G) *ᵥ
    (((ρ k : ℂ) * star (u k)) • w k -
      (((ρ k * ‖u k‖ ^ 2 : ℝ) : ℂ) •
        (precoderCovMatrix w *ᵥ effectiveChannel (hbar k) (f k) G ϕ)))

/-- At `ϕ = 0`, `risZVecPrinted` coincides with `risZVec`. -/
@[simp]
theorem risZVecPrinted_zero {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (u : Fin K → ℂ) (ρ : Fin K → ℝ) :
    risZVecPrinted hbar f G w 0 u ρ = risZVec hbar f G w u ρ := by
  simp [risZVecPrinted, risZVec, effectiveChannel_def]

/-- The quadratic objective `ϕ^H Q ϕ - Re(2 ϕ^H z)` of the `ϕ`-subproblem
(Equation (6), line 204). -/
noncomputable def risQuadObjective {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (z ϕ : Fin N → ℂ) : ℝ :=
  (star ϕ ⬝ᵥ (Q *ᵥ ϕ)).re - (2 * (star ϕ ⬝ᵥ z)).re

theorem risQuadObjective_def {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (z ϕ : Fin N → ℂ) :
    risQuadObjective Q z ϕ = (star ϕ ⬝ᵥ (Q *ᵥ ϕ)).re - (2 * (star ϕ ⬝ᵥ z)).re := rfl

/-- Exact algebraic equivalence between the `ϕ`-dependent variation of the WMMSE objective
`g(w, ϕ^*, u, ρ) - g(w, 0, u, ρ)` and the quadratic objective `ϕ^H Q ϕ - Re(2 ϕ^H z)` of
Equation (6) (lines 204, 214–216) when `z = risZVec hbar f G w u ρ` uses `\bar{h}_k`. -/
theorem wmmseObjective_star_sub_zero_eq_risQuadObjective {M N K : ℕ}
    (hbar : Fin K → Fin M → ℂ) (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (σv : ℝ) (σ : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ)
    (u : Fin K → ℂ) (ρ : Fin K → ℝ) :
    wmmseObjective hbar f G σv σ w (star ϕ) u ρ -
        wmmseObjective hbar f G σv σ w 0 u ρ =
      risQuadObjective (risQMatrix f G σv w u ρ) (risZVec hbar f G w u ρ) ϕ := by
  have hinner_star : ∀ (k i : Fin K),
      star (effectiveChannel (hbar k) (f k) G (star ϕ)) ⬝ᵥ w i =
        star (hbar k) ⬝ᵥ w i +
          star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * G) *ᵥ w i) := by
    intro k i
    rw [effectiveChannel_inner, ← Matrix.mulVec_mulVec]
    congr 1
    simp [dotProduct, Matrix.vecMul, Matrix.mulVec, Matrix.diagonal_apply,
      mul_assoc, mul_left_comm]
  have hinner_zero : ∀ (k i : Fin K),
      star (effectiveChannel (hbar k) (f k) G 0) ⬝ᵥ w i = star (hbar k) ⬝ᵥ w i := by
    intro k i
    simp [effectiveChannel_def]
  have hnoise_star : ∀ k : Fin K,
      l2NormSq (star (f k) ᵥ* Matrix.diagonal (star ϕ)) =
        (star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * Matrix.diagonal (f k)) *ᵥ ϕ)).re := by
    intro k
    simp only [l2NormSq_eq_sum, Matrix.vecMul_diagonal, dotProduct,
      Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum,
      norm_mul, norm_star, mul_pow]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 : star (ϕ n) * (star (f k n) * f k n * ϕ n) =
        (star (f k n) * f k n) * (star (ϕ n) * ϕ n) := by ring
    rw [h1, Complex.star_def, Complex.conj_mul', Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnoise_zero : ∀ k : Fin K,
      l2NormSq (star (f k) ᵥ* Matrix.diagonal (0 : Fin N → ℂ)) = 0 := by
    intro k
    simp
  have hQ_quad : (star ϕ ⬝ᵥ (risQMatrix f G σv w u ρ *ᵥ ϕ)).re =
      ∑ k : Fin K, ρ k * ‖u k‖ ^ 2 *
        ((∑ i : Fin K, ‖star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * G) *ᵥ w i)‖ ^ 2) +
          l2NormSq (star (f k) ᵥ* Matrix.diagonal (star ϕ)) * σv ^ 2) := by
    rw [risQMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, Complex.add_re, smul_eq_mul, ofReal_mul_re_complex,
      Matrix.sum_mulVec, Matrix.sum_mulVec, dotProduct_sum, dotProduct_sum,
      Complex.re_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ofReal_mul_re_complex, ofReal_mul_re_complex,
      ← hnoise_star k]
    have hW : (star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * G *
        precoderCovMatrix w * Gᴴ * Matrix.diagonal (f k)) *ᵥ ϕ)).re =
        ∑ i : Fin K, ‖star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * G) *ᵥ w i)‖ ^ 2 := by
      set v : Fin M → ℂ := (Gᴴ * Matrix.diagonal (f k)) *ᵥ ϕ
      have hv_star : ∀ i : Fin K,
          star v ⬝ᵥ w i = star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * G) *ᵥ w i) := by
        intro i
        dsimp [v]
        rw [Matrix.star_mulVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.diagonal_conjTranspose, ← Matrix.dotProduct_mulVec]
      have hmat : (Matrix.diagonal (star (f k)) * G * precoderCovMatrix w *
          Gᴴ * Matrix.diagonal (f k)) *ᵥ ϕ =
          (Matrix.diagonal (star (f k)) * G) *ᵥ (precoderCovMatrix w *ᵥ v) := by
        dsimp [v]
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hdot : star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * G) *ᵥ (precoderCovMatrix w *ᵥ v)) =
          star v ⬝ᵥ (precoderCovMatrix w *ᵥ v) := by
        dsimp [v]
        rw [Matrix.star_mulVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.diagonal_conjTranspose, ← Matrix.dotProduct_mulVec]
      rw [hmat, hdot, quadForm_precoderCovMatrix_re]
      refine Finset.sum_congr rfl fun i _ => by rw [hv_star i]
    rw [hW]
    ring
  have hz_dot : (2 * (star ϕ ⬝ᵥ risZVec hbar f G w u ρ)).re =
      ∑ k : Fin K,
        (2 * ρ k * (star (u k) * (star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * G) *ᵥ w k))).re -
          2 * ρ k * ‖u k‖ ^ 2 *
            ∑ i : Fin K, (star (star (hbar k) ⬝ᵥ w i) *
              (star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * G) *ᵥ w i))).re) := by
    rw [risZVec_def, dotProduct_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_sub, dotProduct_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hWh : star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * G) *ᵥ
        (precoderCovMatrix w *ᵥ hbar k)) =
        ∑ i : Fin K, (star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * G) *ᵥ w i)) *
          star (star (hbar k) ⬝ᵥ w i) := by
      rw [precoderCovMatrix_def, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [vecMulVec_mulVec, star_dotProduct_star (w i) (hbar k),
        Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
    rw [hWh, Finset.mul_sum]
    simp only [mul_sub, Complex.sub_re, ← mul_assoc, Complex.re_sum, Finset.mul_sum]
    congr 1
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
  rw [wmmseObjective_def, wmmseObjective_def, ← Finset.sum_sub_distrib,
    risQuadObjective_def, hQ_quad, hz_dot, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wmmseAuxF_def, wmmseAuxF_def, totalReceivedPower_def, totalReceivedPower_def,
    hnoise_zero, hinner_star k k, hinner_zero k k]
  have hsum_sq : (∑ i : Fin K, ‖star (effectiveChannel (hbar k) (f k) G (star ϕ)) ⬝ᵥ w i‖ ^ 2) -
      (∑ i : Fin K, ‖star (effectiveChannel (hbar k) (f k) G 0) ⬝ᵥ w i‖ ^ 2) =
      (∑ i : Fin K, ‖star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * G) *ᵥ w i)‖ ^ 2) +
        2 * ∑ i : Fin K, (star (star (hbar k) ⬝ᵥ w i) *
          (star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * G) *ᵥ w i))).re := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hinner_star k i, hinner_zero k i]
    set a := star (hbar k) ⬝ᵥ w i
    set b := star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * G) *ᵥ w i)
    have hnorm : ‖a + b‖ ^ 2 - ‖a‖ ^ 2 = ‖b‖ ^ 2 + 2 * (star a * b).re := by
      have h1 := norm_sub_sq_complex a (-b)
      rw [sub_neg_eq_add, norm_neg, mul_neg, Complex.neg_re] at h1
      linarith
    exact hnorm
  have hlin : (star (u k) * (star (hbar k) ⬝ᵥ w k +
      star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * G) *ᵥ w k))).re =
      (star (u k) * (star ϕ ⬝ᵥ ((Matrix.diagonal (star (f k)) * G) *ᵥ w k))).re +
        (star (u k) * (star (hbar k) ⬝ᵥ w k)).re := by
    rw [mul_add, Complex.add_re, add_comm]
  rw [eq_add_of_sub_eq hsum_sq, hlin]
  ring

/-- Concrete counterexample on genuine system parameters (`M = N = K = 1`, `\bar{h}_1 = 0`,
`f_1 = 1`, `G = 1`, `w_1 = 1`, `ϕ_1 = 1`, `u_1 = 1`, `ρ_1 = 1`, `σ_v = 1`, `σ_1 = 1`) showing
that when `risZVecPrinted` substitutes the `ϕ`-dependent effective channel `h_k(ϕ)` for the
direct channel `\bar{h}_k` in line 216, the quadratic form `ϕ^H Q ϕ - Re(2 ϕ^H z)` no longer
equals `g(w, ϕ^*, u, ρ) - g(w, 0, u, ρ)`. -/
theorem errata_risZVecPrinted_counterexample :
    let hbar : Fin 1 → Fin 1 → ℂ := fun _ _ => 0
    let f : Fin 1 → Fin 1 → ℂ := fun _ _ => 1
    let G : Matrix (Fin 1) (Fin 1) ℂ := 1
    let w : Fin 1 → Fin 1 → ℂ := fun _ _ => 1
    let ϕ : Fin 1 → ℂ := fun _ => 1
    let u : Fin 1 → ℂ := fun _ => 1
    let ρ : Fin 1 → ℝ := fun _ => 1
    wmmseObjective hbar f G 1 (fun _ => 1) w (star ϕ) u ρ -
        wmmseObjective hbar f G 1 (fun _ => 1) w 0 u ρ ≠
      risQuadObjective (risQMatrix f G 1 w u ρ)
        (risZVecPrinted hbar f G w (star ϕ) u ρ) ϕ := by
  intro hbar f G w ϕ u ρ
  rw [wmmseObjective_star_sub_zero_eq_risQuadObjective]
  intro heq
  have hquad : risQuadObjective (risQMatrix f G 1 w u ρ) (risZVec hbar f G w u ρ) ϕ -
      risQuadObjective (risQMatrix f G 1 w u ρ)
        (risZVecPrinted hbar f G w (star ϕ) u ρ) ϕ = -2 := by
    simp [risQuadObjective, risZVec, risZVecPrinted, precoderCovMatrix, effectiveChannel_def,
      vecMulVec_mulVec, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
      hbar, f, G, w, ϕ, u, ρ]
  linarith

/-! ## Proximal distance reformulation (7), majorization (8), and closed-form update (line 246) -/

/-- The proximal distance objective of Equation (7) (line 223):
`ϕ^H Q ϕ - Re(2 ϕ^H z) + μ dist²(ϕ, C_BR ∩ C_RIS)`. -/
noncomputable def risPDAObjective {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin N → ℂ) (μ : ℝ) (X : Set (Fin N → ℂ)) (ϕ : Fin N → ℂ) : ℝ :=
  risQuadObjective Q z ϕ + μ * (setDist ϕ X) ^ 2

theorem risPDAObjective_def {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin N → ℂ) (μ : ℝ) (X : Set (Fin N → ℂ)) (ϕ : Fin N → ℂ) :
    risPDAObjective Q z μ X ϕ = risQuadObjective Q z ϕ + μ * (setDist ϕ X) ^ 2 := rfl

/-- The majorized proximal distance objective of Equation (8) (line 241):
`ϕ^H Q ϕ - Re(2 ϕ^H z) + μ ‖ϕ - \hat{ϕ}‖₂²`. -/
noncomputable def risMajorizedObjective {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin N → ℂ) (μ : ℝ) (ϕ_proj ϕ : Fin N → ℂ) : ℝ :=
  risQuadObjective Q z ϕ + μ * l2NormSq (ϕ - ϕ_proj)

theorem risMajorizedObjective_def {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin N → ℂ) (μ : ℝ) (ϕ_proj ϕ : Fin N → ℂ) :
    risMajorizedObjective Q z μ ϕ_proj ϕ =
      risQuadObjective Q z ϕ + μ * l2NormSq (ϕ - ϕ_proj) := rfl

/-- Majorization of Equation (7) by Equation (8) (lines 234–242):
for any `μ ≥ 0` and any feasible anchor `\hat{ϕ} ∈ X` (such as `\hat{ϕ} = Π_X(ϕ^ℓ)`),
`risPDAObjective Q z μ X ϕ ≤ risMajorizedObjective Q z μ \hat{ϕ} ϕ` for all `ϕ ∈ ℂ^N`. -/
theorem risPDAObjective_le_risMajorizedObjective {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin N → ℂ) {μ : ℝ} (hμ : 0 ≤ μ) {X : Set (Fin N → ℂ)}
    {ϕ_proj : Fin N → ℂ} (hproj : ϕ_proj ∈ X) (ϕ : Fin N → ℂ) :
    risPDAObjective Q z μ X ϕ ≤ risMajorizedObjective Q z μ ϕ_proj ϕ := by
  rw [risPDAObjective_def, risMajorizedObjective_def]
  have hdist := setDist_sq_le_l2NormSq_sub_of_mem ϕ hproj
  linarith [mul_le_mul_of_nonneg_left hdist hμ]

/-- The closed-form update `ϕ^{ℓ+1} = (Q + μ I_N)⁻¹ (z + μ \hat{ϕ})` for Problem (8)
(Section 3.2, line 246 & Algorithm 1, line 329). -/
noncomputable def risUpdatePhi {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin N → ℂ) (μ : ℝ) (ϕ_proj : Fin N → ℂ) : Fin N → ℂ :=
  (Q + (μ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *ᵥ (z + (μ : ℂ) • ϕ_proj)

theorem risUpdatePhi_def {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin N → ℂ) (μ : ℝ) (ϕ_proj : Fin N → ℂ) :
    risUpdatePhi Q z μ ϕ_proj =
      (Q + (μ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *ᵥ (z + (μ : ℂ) • ϕ_proj) := rfl

/-- When `Q` is positive semidefinite and `μ > 0`, `risUpdatePhi` solves the linear stationarity
system `(Q + μ I_N) ϕ^{ℓ+1} = z + μ \hat{ϕ}`. -/
theorem mulVec_risUpdatePhi {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.PosSemidef) (z : Fin N → ℂ) {μ : ℝ} (hμ : 0 < μ) (ϕ_proj : Fin N → ℂ) :
    (Q + (μ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ risUpdatePhi Q z μ ϕ_proj =
      z + (μ : ℂ) • ϕ_proj :=
  mulVec_inv_add_smul_one hQ hμ (z + (μ : ℂ) • ϕ_proj)

/-- Exact quadratic completion of the square for Problem (8) around `risUpdatePhi`:
`J(ϕ) - J(ϕ^{ℓ+1}) = (ϕ - ϕ^{ℓ+1})^H Q (ϕ - ϕ^{ℓ+1}) + μ ‖ϕ - ϕ^{ℓ+1}‖₂²`. -/
theorem risMajorizedObjective_sub_risUpdatePhi {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.PosSemidef) (z : Fin N → ℂ) {μ : ℝ} (hμ : 0 < μ)
    (ϕ_proj ϕ : Fin N → ℂ) :
    risMajorizedObjective Q z μ ϕ_proj ϕ -
        risMajorizedObjective Q z μ ϕ_proj (risUpdatePhi Q z μ ϕ_proj) =
      (star (ϕ - risUpdatePhi Q z μ ϕ_proj) ⬝ᵥ
        (Q *ᵥ (ϕ - risUpdatePhi Q z μ ϕ_proj))).re +
        μ * l2NormSq (ϕ - risUpdatePhi Q z μ ϕ_proj) := by
  set ϕ_next := risUpdatePhi Q z μ ϕ_proj
  have hstat : (Q + (μ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ ϕ_next =
      z + (μ : ℂ) • ϕ_proj := mulVec_risUpdatePhi hQ z hμ ϕ_proj
  have hz_eq : z = Q *ᵥ ϕ_next + (μ : ℂ) • (ϕ_next - ϕ_proj) := by
    have h1 : Q *ᵥ ϕ_next + (μ : ℂ) • ϕ_next = z + (μ : ℂ) • ϕ_proj := by
      simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using hstat
    rw [smul_sub, ← add_sub_assoc]
    exact eq_sub_iff_add_eq.mpr h1.symm
  have hQ_sub := isHermitian_quadForm_sub_re hQ.isHermitian ϕ ϕ_next
  have hnorm_sub : l2NormSq (ϕ - ϕ_proj) - l2NormSq (ϕ_next - ϕ_proj) =
      l2NormSq (ϕ - ϕ_next) + 2 * (star (ϕ - ϕ_next) ⬝ᵥ (ϕ_next - ϕ_proj)).re := by
    have hdecomp : ϕ - ϕ_proj = (ϕ - ϕ_next) - (ϕ_proj - ϕ_next) := by abel
    rw [hdecomp, l2NormSq_sub (ϕ - ϕ_next) (ϕ_proj - ϕ_next),
      l2NormSq_sub_comm ϕ_proj ϕ_next]
    have hneg : -(ϕ_proj - ϕ_next) = ϕ_next - ϕ_proj := by abel
    have hdot : (star (ϕ - ϕ_next) ⬝ᵥ (ϕ_next - ϕ_proj)).re =
        -(star (ϕ - ϕ_next) ⬝ᵥ (ϕ_proj - ϕ_next)).re := by
      rw [← hneg, dotProduct_neg, Complex.neg_re]
    linarith
  have hlin_sub : (2 * (star ϕ ⬝ᵥ z)).re - (2 * (star ϕ_next ⬝ᵥ z)).re =
      2 * (star (ϕ - ϕ_next) ⬝ᵥ (Q *ᵥ ϕ_next)).re +
        2 * μ * (star (ϕ - ϕ_next) ⬝ᵥ (ϕ_next - ϕ_proj)).re := by
    have h1 : (2 * (star ϕ ⬝ᵥ z)).re - (2 * (star ϕ_next ⬝ᵥ z)).re =
        2 * (star (ϕ - ϕ_next) ⬝ᵥ z).re := by
      rw [star_sub, sub_dotProduct]
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [h1, hz_eq, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Complex.add_re, ofReal_mul_re_complex]
    ring
  rw [risMajorizedObjective_def, risMajorizedObjective_def,
    risQuadObjective_def, risQuadObjective_def]
  have hQ_lin : (star (ϕ - ϕ_next) ⬝ᵥ (Q *ᵥ ϕ_next)).re =
      (star ϕ ⬝ᵥ (Q *ᵥ ϕ_next)).re - (star ϕ_next ⬝ᵥ (Q *ᵥ ϕ_next)).re := by
    rw [star_sub, sub_dotProduct, Complex.sub_re]
  nlinarith

/-- Global optimality of the closed-form update `ϕ^{ℓ+1} = (Q + μ I_N)⁻¹ (z + μ \hat{ϕ})`
for the majorized `ϕ`-subproblem (Equation (8), lines 241–246). -/
theorem isMinOn_risMajorizedObjective {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.PosSemidef) (z : Fin N → ℂ) {μ : ℝ} (hμ : 0 < μ) (ϕ_proj : Fin N → ℂ) :
    IsMinOn (risMajorizedObjective Q z μ ϕ_proj) Set.univ
      (risUpdatePhi Q z μ ϕ_proj) := by
  rw [isMinOn_iff]
  intro ϕ _
  have hsub := risMajorizedObjective_sub_risUpdatePhi hQ z hμ ϕ_proj ϕ
  have hQ_nonneg : 0 ≤ (star (ϕ - risUpdatePhi Q z μ ϕ_proj) ⬝ᵥ
      (Q *ᵥ (ϕ - risUpdatePhi Q z μ ϕ_proj))).re :=
    hQ.re_dotProduct_nonneg _
  have hnorm_nonneg : 0 ≤ μ * l2NormSq (ϕ - risUpdatePhi Q z μ ϕ_proj) :=
    mul_nonneg hμ.le (l2NormSq_nonneg _)
  linarith

/-- Strict uniqueness of the closed-form minimizer `ϕ^{ℓ+1} = risUpdatePhi Q z μ ϕ_proj` for
Problem (8) (lines 241–246). -/
theorem risMajorizedObjective_eq_min_iff {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.PosSemidef) (z : Fin N → ℂ) {μ : ℝ} (hμ : 0 < μ)
    (ϕ_proj ϕ : Fin N → ℂ) :
    risMajorizedObjective Q z μ ϕ_proj ϕ ≤
        risMajorizedObjective Q z μ ϕ_proj (risUpdatePhi Q z μ ϕ_proj) ↔
      ϕ = risUpdatePhi Q z μ ϕ_proj := by
  constructor
  · intro hle
    have hsub := risMajorizedObjective_sub_risUpdatePhi hQ z hμ ϕ_proj ϕ
    have hQ_nonneg : 0 ≤ (star (ϕ - risUpdatePhi Q z μ ϕ_proj) ⬝ᵥ
        (Q *ᵥ (ϕ - risUpdatePhi Q z μ ϕ_proj))).re :=
      hQ.re_dotProduct_nonneg _
    have hnorm_nonneg : 0 ≤ l2NormSq (ϕ - risUpdatePhi Q z μ ϕ_proj) :=
      l2NormSq_nonneg _
    have hnorm_zero : l2NormSq (ϕ - risUpdatePhi Q z μ ϕ_proj) = 0 := by
      nlinarith
    exact sub_eq_zero.mp (l2NormSq_eq_zero_iff.mp hnorm_zero)
  · rintro rfl
    exact le_rfl

/-! ## Entrywise conjugation invariance, direct `ϕ`-variable expansion, and PDA descent -/

/-- The active-RIS amplitude constraint set `C_RIS` is invariant under complex conjugation. -/
theorem star_mem_risConstraintSet_iff {N : ℕ} {η : Fin N → ℝ} {ϕ : Fin N → ℂ} :
    star ϕ ∈ risConstraintSet η ↔ ϕ ∈ risConstraintSet η := by
  simp [mem_risConstraintSet_iff]

/-- The coupled active-RIS power constraint `C_BR` is invariant under `ϕ ↦ ϕ^*`. -/
theorem star_mem_brConstraintSet_iff {M N K : ℕ} {G : Matrix (Fin N) (Fin M) ℂ}
    {σv PA : ℝ} {w : Fin K → Fin M → ℂ} {ϕ : Fin N → ℂ} :
    (w, star ϕ) ∈ brConstraintSet G σv PA ↔ (w, ϕ) ∈ brConstraintSet G σv PA := by
  rw [mem_brConstraintSet_iff_quadForm_risLambdaMatrix,
    mem_brConstraintSet_iff_quadForm_risLambdaMatrix,
    quadForm_risLambdaMatrix_re, quadForm_risLambdaMatrix_re]
  simp

/-- The slice `C_BR ∩ C_RIS` is invariant under complex conjugation. -/
theorem star_mem_risBrSliceSet_iff {N : ℕ} {lam η : Fin N → ℝ} {PA : ℝ} {ϕ : Fin N → ℂ} :
    star ϕ ∈ risBrSliceSet lam η PA ↔ ϕ ∈ risBrSliceSet lam η PA := by
  simp [mem_risBrSliceSet_iff]

/-- Entrywise conjugation of a matrix commutes with `mulVec` and vector conjugation. -/
theorem map_star_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    M.map star *ᵥ v = star (M *ᵥ star v) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Entrywise conjugation preserves positive semidefiniteness of complex matrices. -/
theorem posSemidef_map_star {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    (M.map star).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_star]
    have h := congrFun (congrFun hM.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply] using congrArg star h
  · have hquad : star x ⬝ᵥ (M.map star *ᵥ x) = star (star (star x) ⬝ᵥ (M *ᵥ star x)) := by
      rw [map_star_mulVec, dotProduct, dotProduct, star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [star_mul']
    rw [hquad]
    have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (star x)
    have him : (star (star x) ⬝ᵥ (M *ᵥ star x)).im = 0 :=
      isHermitian_dotProduct_mulVec_im hM.isHermitian (star x)
    have hre : 0 ≤ (star (star x) ⬝ᵥ (M *ᵥ star x)).re := (Complex.nonneg_iff.mp hnn).1
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · rw [Complex.star_def, Complex.conj_re]
      exact hre
    · rw [Complex.star_def, Complex.conj_im, him, neg_zero]

/-- Conjugating `Q` and `z` entrywise in `risQuadObjective` is equivalent to conjugating `ϕ`. -/
theorem risQuadObjective_map_star {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) (z ϕ : Fin N → ℂ) :
    risQuadObjective (Q.map star) (star z) ϕ = risQuadObjective Q z (star ϕ) := by
  rw [risQuadObjective_def, risQuadObjective_def]
  have h1 : (star ϕ ⬝ᵥ (Q.map star *ᵥ ϕ)).re = (star (star ϕ) ⬝ᵥ (Q *ᵥ star ϕ)).re := by
    have hdot : star ϕ ⬝ᵥ (Q.map star *ᵥ ϕ) = star (star (star ϕ) ⬝ᵥ (Q *ᵥ star ϕ)) := by
      rw [map_star_mulVec, dotProduct, dotProduct, star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [star_mul']
    rw [hdot, Complex.star_def, Complex.conj_re]
  have h2 : (2 * (star ϕ ⬝ᵥ star z)).re = (2 * (star (star ϕ) ⬝ᵥ z)).re := by
    have hdot : star ϕ ⬝ᵥ star z = star (star (star ϕ) ⬝ᵥ z) := by
      rw [dotProduct, dotProduct, star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [star_mul']
    rw [hdot]
    simp [Complex.mul_re]
  rw [h1, h2]

/-- Direct unconjugated WMMSE expansion in the original variable `ϕ` (matching line 108
`Φ = Diag(ϕ)`): `g(w, ϕ, u, ρ) - g(w, 0, u, ρ) = ϕ^H Q^* ϕ - Re(2 ϕ^H z^*)`. -/
theorem wmmseObjective_sub_zero_eq_risQuadObjective_conj {M N K : ℕ}
    (hbar : Fin K → Fin M → ℂ) (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (σv : ℝ) (σ : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ)
    (u : Fin K → ℂ) (ρ : Fin K → ℝ) :
    wmmseObjective hbar f G σv σ w ϕ u ρ -
        wmmseObjective hbar f G σv σ w 0 u ρ =
      risQuadObjective ((risQMatrix f G σv w u ρ).map star)
        (star (risZVec hbar f G w u ρ)) ϕ := by
  rw [risQuadObjective_map_star, ← wmmseObjective_star_sub_zero_eq_risQuadObjective, star_star]

/-- Counterexample showing that without conjugating `ϕ` (or conjugating `Q, z` entrywise), the
printed quadratic objective `ϕ^H Q ϕ - Re(2 ϕ^H z)` of Equation (6) (lines 204–216) does not equal
the WMMSE variation `g(w, ϕ, u, ρ) - g(w, 0, u, ρ)` for complex `ϕ`, even after replacing `h_k`
by `\bar{h}_k` in `z`, on a strictly feasible system with optimal `(u, ρ)`. -/
theorem errata_risQuadObjective_unconjugated_counterexample :
    let hbar : Fin 1 → Fin 1 → ℂ := fun _ _ => 0
    let f : Fin 1 → Fin 1 → ℂ := fun _ _ => 1
    let G : Matrix (Fin 1) (Fin 1) ℂ := 1
    let σv : ℝ := 1
    let σ : Fin 1 → ℝ := fun _ => 1
    let PB : ℝ := 2
    let PA : ℝ := 5
    let η : Fin 1 → ℝ := fun _ => 8
    let w : Fin 1 → Fin 1 → ℂ := fun _ _ => 1
    let ϕ : Fin 1 → ℂ := fun _ => Complex.I
    let u := optimalU hbar f G σv σ w ϕ
    let ρ := optimalRho hbar f G σv σ w ϕ
    (w, ϕ) ∈ feasibleSet G σv PB PA η ∧ ρ ∈ posOrthant 1 ∧
      wmmseObjective hbar f G σv σ w ϕ u ρ -
          wmmseObjective hbar f G σv σ w 0 u ρ ≠
        risQuadObjective (risQMatrix f G σv w u ρ) (risZVec hbar f G w u ρ) ϕ := by
  intro hbar f G σv σ PB PA η w ϕ u ρ
  have hfeas : (w, ϕ) ∈ feasibleSet G σv PB PA η := by
    refine ⟨?_, ?_, ?_⟩
    · simp [mem_bsConstraintSet_iff, l2NormSq_eq_sum, w, PB]
    · intro n
      simp [ϕ, η]
    · simp [mem_brConstraintSet_iff, l2NormSq_eq_sum, G, w, ϕ, σv, PA]
      norm_num
  have hρ : ρ ∈ posOrthant 1 :=
    optimalRho_mem_posOrthant hbar f G σv σ w ϕ (fun _ => by norm_num [σ])
  refine ⟨hfeas, hρ, ?_⟩
  have heff : effectiveChannel (hbar 0) (f 0) G ϕ = fun _ => -Complex.I := by
    ext i
    fin_cases i
    simp [effectiveChannel_def, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, hbar, f, G, ϕ]
  have hu_val : u 0 = Complex.I / 3 := by
    simp [u, optimalU_def, totalReceivedPower_def, l2NormSq_eq_sum, dotProduct, heff,
      σv, σ, w, ϕ]
    norm_num
  have hρ_val : ρ 0 = 3 / 2 := by
    rw [show ρ 0 = (1 - (star (u 0) * (star (effectiveChannel (hbar 0) (f 0) G ϕ) ⬝ᵥ w 0)).re)⁻¹
      from rfl, hu_val, heff]
    simp [dotProduct, w]
    norm_num
  rw [wmmseObjective_sub_zero_eq_risQuadObjective_conj]
  intro heq
  have hdiff : risQuadObjective ((risQMatrix f G σv w u ρ).map star)
        (star (risZVec hbar f G w u ρ)) ϕ -
      risQuadObjective (risQMatrix f G σv w u ρ) (risZVec hbar f G w u ρ) ϕ = -2 := by
    simp only [risQuadObjective_def, risQMatrix_def, risZVec_def, precoderCovMatrix_def,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Matrix.map_apply, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu_val, hρ_val, hbar, f, G, σv, w, ϕ]
    norm_num [Complex.mul_re, Complex.mul_im, Complex.norm_div]
  linarith

/-- Conjugate-consistent closed-form update in the original variable `ϕ`:
`ϕ^{ℓ+1} = (Q^* + μ I_N)⁻¹ (z^* + μ \hat{ϕ})`. -/
noncomputable def risUpdatePhiConj {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin N → ℂ) (μ : ℝ) (ϕ_proj : Fin N → ℂ) : Fin N → ℂ :=
  risUpdatePhi (Q.map star) (star z) μ ϕ_proj

theorem risUpdatePhiConj_def {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin N → ℂ) (μ : ℝ) (ϕ_proj : Fin N → ℂ) :
    risUpdatePhiConj Q z μ ϕ_proj = risUpdatePhi (Q.map star) (star z) μ ϕ_proj := rfl

/-- `risUpdatePhiConj` equals the complex conjugate of `risUpdatePhi` applied to `star ϕ_proj`. -/
theorem risUpdatePhiConj_eq_star_risUpdatePhi {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.PosSemidef) (z : Fin N → ℂ) {μ : ℝ} (hμ : 0 < μ) (ϕ_proj : Fin N → ℂ) :
    risUpdatePhiConj Q z μ ϕ_proj = star (risUpdatePhi Q z μ (star ϕ_proj)) := by
  have hQc : (Q.map star).PosSemidef := posSemidef_map_star hQ
  have hM : (Q.map star + (μ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
      risUpdatePhiConj Q z μ ϕ_proj =
      (Q.map star + (μ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
        star (risUpdatePhi Q z μ (star ϕ_proj)) := by
    rw [risUpdatePhiConj_def, mulVec_risUpdatePhi hQc (star z) hμ ϕ_proj]
    have hmap : Q.map star + (μ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
        (Q + (μ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).map star := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Matrix.one_apply_ne]
    rw [hmap, map_star_mulVec, star_star, mulVec_risUpdatePhi hQ z hμ (star ϕ_proj),
      star_add, star_smul, star_star]
    simp
  have hinv := congrArg (fun v => (Q.map star + (μ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *ᵥ v) hM
  have hu : IsUnit (Q.map star + (μ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_add_smul_one hQc hμ)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
    Matrix.one_mulVec, Matrix.one_mulVec] at hinv
  exact hinv

/-- On feasible points `ϕ ∈ X`, the PDA objective (7) agrees with the quadratic objective (6). -/
theorem risPDAObjective_eq_risQuadObjective_of_mem {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin N → ℂ) (μ : ℝ) {X : Set (Fin N → ℂ)} {ϕ : Fin N → ℂ} (hϕ : ϕ ∈ X) :
    risPDAObjective Q z μ X ϕ = risQuadObjective Q z ϕ := by
  have hdist0 : setDist ϕ X = 0 := by
    apply le_antisymm _ (setDist_nonneg ϕ X)
    calc
      setDist ϕ X ≤ l2Norm (ϕ - ϕ) := setDist_le_of_mem ϕ hϕ
      _ = 0 := by simp
  rw [risPDAObjective_def, hdist0]
  ring

/-- Majorization tightness of Equation (8) at the current iterate `ϕ`: when the anchor is the
Fact 2 projection `\hat{ϕ} = projRisBr ϕ lam η PA`, the majorized objective equals the PDA
objective (7) at `ϕ`. -/
theorem risMajorizedObjective_self_eq_risPDAObjective {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin N → ℂ) (μ : ℝ) (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ)
    (hlam : ∀ i, 0 < lam i) (hη : ∀ i, 0 ≤ η i) (hPA : 0 < PA) :
    risMajorizedObjective Q z μ (projRisBr ϕ lam η PA) ϕ =
      risPDAObjective Q z μ (risBrSliceSet lam η PA) ϕ := by
  rw [risMajorizedObjective_def, risPDAObjective_def,
    setDist_risBrSliceSet_eq ϕ lam η PA hlam hη hPA, l2Norm_sq]

/-- Monotone descent of the PDA objective (7) under one closed-form update (line 246):
`PDA(ϕ^{ℓ+1}) ≤ PDA(ϕ^ℓ)`. -/
theorem risPDAObjective_risUpdatePhi_le {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.PosSemidef) (z : Fin N → ℂ) {μ : ℝ} (hμ : 0 < μ)
    (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ)
    (hlam : ∀ i, 0 < lam i) (hη : ∀ i, 0 ≤ η i) (hPA : 0 < PA) :
    risPDAObjective Q z μ (risBrSliceSet lam η PA)
        (risUpdatePhi Q z μ (projRisBr ϕ lam η PA)) ≤
      risPDAObjective Q z μ (risBrSliceSet lam η PA) ϕ := by
  have hmem := fact_proj_mem ϕ lam η PA hlam hη hPA
  calc
    risPDAObjective Q z μ (risBrSliceSet lam η PA)
        (risUpdatePhi Q z μ (projRisBr ϕ lam η PA))
      ≤ risMajorizedObjective Q z μ (projRisBr ϕ lam η PA)
          (risUpdatePhi Q z μ (projRisBr ϕ lam η PA)) :=
        risPDAObjective_le_risMajorizedObjective Q z hμ.le hmem _
    _ ≤ risMajorizedObjective Q z μ (projRisBr ϕ lam η PA) ϕ :=
        isMinOn_risMajorizedObjective hQ z hμ (projRisBr ϕ lam η PA) (Set.mem_univ ϕ)
    _ = risPDAObjective Q z μ (risBrSliceSet lam η PA) ϕ :=
        risMajorizedObjective_self_eq_risPDAObjective Q z μ ϕ lam η PA hlam hη hPA

/-- Monotone descent of the unconjugated PDA objective (directly in the original variable `ϕ`)
under `risUpdatePhiConj`. -/
theorem risPDAObjective_risUpdatePhiConj_le {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.PosSemidef) (z : Fin N → ℂ) {μ : ℝ} (hμ : 0 < μ)
    (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ)
    (hlam : ∀ i, 0 < lam i) (hη : ∀ i, 0 ≤ η i) (hPA : 0 < PA) :
    risPDAObjective (Q.map star) (star z) μ (risBrSliceSet lam η PA)
        (risUpdatePhiConj Q z μ (projRisBr ϕ lam η PA)) ≤
      risPDAObjective (Q.map star) (star z) μ (risBrSliceSet lam η PA) ϕ :=
  risPDAObjective_risUpdatePhi_le (posSemidef_map_star hQ) (star z) hμ ϕ lam η PA hlam hη hPA

end Papers.arxiv_2312_07941
