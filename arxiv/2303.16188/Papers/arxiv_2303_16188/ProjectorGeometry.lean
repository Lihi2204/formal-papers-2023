module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188, https://arxiv.org/abs/2303.16188v7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16188.BlockBFGSUpdate

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.MatrixNormal.Rank

/-!
# Wielandt Projector Geometry and Gaussian Fourth-Moment Bounds

This module establishes the deterministic Wielandt equal-rank projector angle bound and the
Gaussian fourth-moment and second-moment whitened-projector contraction bounds supporting the
superlinear convergence analysis of randomized block BFGS and block DFP in Section 5 and
Appendix E of Chengchang Liu, Cheng Chen, and Luo Luo, *Symmetric Rank-$k$ Methods*,
`arXiv:2303.16188`, under standard Lean axioms.

## Main declarations

- **Contraction coefficients**:
  - `Papers.arxiv_2303_16188.rhoWielandt`, `rhoWielandt_def`, `rhoWielandt_nonneg`,
    `rhoWielandt_lt_one`: Wielandt perturbation factor
    $\rho_W = (\sqrt{\varkappa} - 1) / (\sqrt{\varkappa} + 1)$.
  - `Papers.arxiv_2303_16188.whitenedProjL2Coeff`, `whitenedProjL2Coeff_def`,
    `whitenedProjL2Coeff_nonneg`, `whitenedProjL2Coeff_lt_one`: combined $L^2$ contraction
    coefficient $\gamma_{d,k}(L, \mu)$.
- **Wielandt equal-rank projector bound**:
  - `Papers.arxiv_2303_16188.measurable_whitenedProj`,
    `opNorm_toEuclideanCLM_proj_le_one`, `opNorm_toEuclideanCLM_one_sub_whitenedProj_le_one`,
    `opNorm_toEuclideanCLM_proj_sub_whitenedProj_le`,
    `abs_norm_sq_one_sub_whitenedProj_sub_proj_le`:
    $\|P_U - \hat{P}\|_2 \le (\sqrt{\varkappa} - 1) / (\sqrt{\varkappa} + 1)$.
- **Gaussian fourth-moment projector identity and combined $L^2$ bound**:
  - `Papers.arxiv_2303_16188.integral_pow_four_gaussianReal`:
    $\mathbb{E}_{X \sim \mathcal{N}(0, 1)}[X^4] = 3$.
  - `Papers.arxiv_2303_16188.integral_norm_pow_four_one_sub_proj_eq`:
    $\mathbb{E}[\|(I_d - P_U) v\|_2^4] = \frac{(d - k)(d - k + 2)}{d(d + 2)} \|v\|_2^4$.
  - `Papers.arxiv_2303_16188.integral_norm_pow_four_one_sub_whitenedProj_le`:
    $\mathbb{E}[\|(I_d - \hat{P}) v\|_2^4] \le \gamma_{d,k}(L, \mu)^2 \|v\|_2^4$.
- **Matrix $L^2$ second-moment bounds and vector Cauchy–Schwarz bounds**:
  - `Papers.arxiv_2303_16188.integrable_bfgsMeasure_sq_blockBFGSUpdate`,
    `integral_bfgsMeasure_blockBFGSUpdate_sq_le`,
    `integrable_bfgsMeasure_sq_blockDFPUpdate`,
    `integral_bfgsMeasure_blockDFPUpdate_sq_le`:
    $\mathbb{E}[\sigma_A(G_+)^2] \le \gamma_{d,k}(L, \mu)^2 \sigma_A(G)^2$.
  - `Papers.arxiv_2303_16188.integral_one_sub_whitenedInverse_mulVec_norm_blockBFGSUpdate_le`,
    `integral_one_sub_whitenedInverse_mulVec_norm_blockDFPUpdate_le`:
    first- and second-moment bounds on $\|(I_d - A^{1/2} G_+^{-1} A^{1/2}) v\|_2$.

## Source correspondence

- Section 5 & Appendix E (`main.tex`, lines 995–1140, 1561–1653):
  - Whitened projector geometry and second-moment contraction for Theorem 5.3
    and Theorem 5.5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped BigOperators MatrixOrder ENNReal NNReal

namespace Papers.arxiv_2303_16188

/-! ### 1. Contraction Coefficients (`rhoWielandt` and `whitenedProjL2Coeff`) -/

section Coefficients

/-- Wielandt projector perturbation coefficient `(√ϰ - 1) / (√ϰ + 1)` for condition number
`ϰ = condNumber L μ`. -/
def rhoWielandt (L μ : ℝ) : ℝ :=
  (√(condNumber L μ) - 1) / (√(condNumber L μ) + 1)

theorem rhoWielandt_def (L μ : ℝ) :
    rhoWielandt L μ = (√(condNumber L μ) - 1) / (√(condNumber L μ) + 1) := by
  rw [rhoWielandt]

private lemma one_le_condNumber_of_le {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    1 ≤ condNumber L μ := by rw [condNumber_def]; exact (one_le_div hμ).mpr hμL

private lemma one_le_sqrt_condNumber {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    1 ≤ √(condNumber L μ) := by
  simpa using Real.sqrt_le_sqrt (one_le_condNumber_of_le hμ hμL)

theorem rhoWielandt_nonneg {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) : 0 ≤ rhoWielandt L μ := by
  have hsq := one_le_sqrt_condNumber hμ hμL
  rw [rhoWielandt_def]; exact div_nonneg (by linarith) (by linarith)

theorem rhoWielandt_lt_one {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) : rhoWielandt L μ < 1 := by
  have hsq := one_le_sqrt_condNumber hμ hμL
  rw [rhoWielandt_def, div_lt_one (by linarith)]; linarith

/-- Combined `L²` contraction coefficient for the `A^{1/2}`-whitened random orthogonal projector. -/
def whitenedProjL2Coeff (d k : ℕ) (L μ : ℝ) : ℝ :=
  min √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
    (√(((d - k : ℕ) : ℝ) * (((d - k : ℕ) : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) + 2))) +
      rhoWielandt L μ)

theorem whitenedProjL2Coeff_def (d k : ℕ) (L μ : ℝ) :
    whitenedProjL2Coeff d k L μ =
      min √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
        (√(((d - k : ℕ) : ℝ) * (((d - k : ℕ) : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) + 2))) +
          rhoWielandt L μ) := by
  rw [whitenedProjL2Coeff]

theorem whitenedProjL2Coeff_nonneg (d k : ℕ) {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    0 ≤ whitenedProjL2Coeff d k L μ := by
  rw [whitenedProjL2Coeff_def]
  exact le_min (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (rhoWielandt_nonneg hμ hμL))

/-- Nonnegativity of `1 - k / (d * condNumber L μ)` when `0 < μ ≤ L` and `k ≤ d`. -/
theorem one_sub_div_condNumber_nonneg {d k : ℕ} {L μ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hkd : k ≤ d) :
    0 ≤ 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hk_cond := one_le_condNumber_of_le hμ hμL
    have hden_pos : 0 < (d : ℝ) * condNumber L μ :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)) (zero_lt_one.trans_le hk_cond)
    have hkd_le : (k : ℝ) ≤ (d : ℝ) * condNumber L μ :=
      (Nat.cast_le.mpr hkd).trans <| by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hk_cond (Nat.cast_nonneg d)
    exact sub_nonneg.mpr ((div_le_one hden_pos).mpr hkd_le)

theorem whitenedProjL2Coeff_lt_one {d k : ℕ} (hk : 0 < k) (hkd : k ≤ d) {L μ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) : whitenedProjL2Coeff d k L μ < 1 := by
  rw [whitenedProjL2Coeff_def]; refine (min_le_left _ _).trans_lt ?_
  have hden_pos : 0 < (d : ℝ) * condNumber L μ :=
    mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hk hkd))
      (zero_lt_one.trans_le (one_le_condNumber_of_le hμ hμL))
  have hfrac_pos : 0 < (k : ℝ) / ((d : ℝ) * condNumber L μ) :=
    div_pos (Nat.cast_pos.mpr hk) hden_pos
  simpa using Real.sqrt_lt_sqrt (one_sub_div_condNumber_nonneg hμ hμL hkd) (sub_lt_self 1 hfrac_pos)

end Coefficients

/-! ### 2. Wielandt Equal-Rank Projector Bound -/

section WielandtBound

/-- Positive definiteness of the real symmetric matrix square root `CFC.sqrt M`. -/
theorem posDef_cfc_sqrt_real {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M).PosDef :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).posDef_iff_det_ne_zero.mpr fun h0 ↦ by
    have hpos := hM.det_pos
    rw [← CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos

private lemma posDef_of_posDef_le {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hXY : X ≤ Y) : Y.PosDef := by
  simpa only [add_sub_cancel] using hX.add_posSemidef (Matrix.le_iff.mp hXY)

/-- Symmetry of the orthogonal projection matrix `W * (Wᵀ * W)⁻¹ * Wᵀ`. -/
theorem isHermitian_proj {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    (W * (Wᵀ * W)⁻¹ * Wᵀ).IsHermitian := by
  have hgram : (Wᵀ * W).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      isHermitian_conjTranspose_mul_mul W (Matrix.isHermitian_one (n := Fin d))
  have hinv_t : ((Wᵀ * W)⁻¹)ᵀ = (Wᵀ * W)⁻¹ := by rw [transpose_nonsing_inv, hgram.isSymm.eq]
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_assoc] using
    isHermitian_conjTranspose_mul_mul Wᵀ (isHermitian_iff_isSymm.mpr hinv_t)

private lemma proj_mul_right_of_isUnit {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : IsUnit (Wᵀ * W)) : (W * (Wᵀ * W)⁻¹ * Wᵀ) * W = W := by
  rw [Matrix.mul_assoc (W * (Wᵀ * W)⁻¹), Matrix.mul_assoc W,
    nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hW), Matrix.mul_one]

/-- Idempotence of the orthogonal projection matrix when `Wᵀ * W` is invertible. -/
theorem proj_mul_self_of_isUnit {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : IsUnit (Wᵀ * W)) :
    (W * (Wᵀ * W)⁻¹ * Wᵀ) * (W * (Wᵀ * W)⁻¹ * Wᵀ) = W * (Wᵀ * W)⁻¹ * Wᵀ := by
  rw [← Matrix.mul_assoc _ (W * (Wᵀ * W)⁻¹) Wᵀ, ← Matrix.mul_assoc _ W (Wᵀ * W)⁻¹,
    proj_mul_right_of_isUnit hW]

private lemma symm_idem_one_sub {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hPsymm : Pᵀ = P) (hPidem : P * P = P) :
    (1 - P)ᵀ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P :=
  ⟨by rw [transpose_sub, transpose_one, hPsymm], by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPidem]; abel⟩

private lemma pythagoras_symm_idem {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hPsymm : Pᵀ = P) (hPidem : P * P = P) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) P x‖ ^ 2 +
      ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P) x‖ ^ 2 := by
  set px := toEuclideanCLM (n := Fin d) (𝕜 := ℝ) P x
  set qx := toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P) x
  have hsum : px + qx = x := by ext i; simp [px, qx, toEuclideanCLM_apply, toLpLin_apply]
  have horth : inner ℝ px qx = 0 := by
    have hP0 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPidem, sub_self]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [px, qx, toEuclideanCLM_apply, toLpLin_apply, star_trivial]
    rw [dotProduct_mulVec, ← mulVec_transpose, hPsymm, mulVec_mulVec, hP0, zero_mulVec,
      zero_dotProduct]
  have hpy := norm_add_sq_real px qx; rw [hsum, horth] at hpy; linarith

private lemma opNorm_le_one_of_symm_idem {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hPsymm : Pᵀ = P) (hPidem : P * P = P) : ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; have hpy := pythagoras_symm_idem hPsymm hPidem x
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P) x‖])

private lemma opNorm_one_sub_le_one_of_symm_idem {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hPsymm : Pᵀ = P) (hPidem : P * P = P) :
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P)‖ ≤ 1 :=
  let ⟨h1, h2⟩ := symm_idem_one_sub hPsymm hPidem; opNorm_le_one_of_symm_idem h1 h2

/-- Borel measurability of the `A^{1/2}`-whitened orthogonal projector `U ↦ P_hat U`. -/
theorem measurable_whitenedProj {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun U : Matrix (Fin d) (Fin k) ℝ ↦
      (CFC.sqrt A * U) * ((CFC.sqrt A * U)ᵀ * (CFC.sqrt A * U))⁻¹ * (CFC.sqrt A * U)ᵀ) :=
  measurable_proj.comp (continuous_const.matrix_mul continuous_id).measurable

/-- The Euclidean operator norm of `P_U = U (Uᵀ U)⁻¹ Uᵀ` is at most `1` when `Uᵀ U` is
invertible. -/
theorem opNorm_toEuclideanCLM_proj_le_one {d k : ℕ} {U : Matrix (Fin d) (Fin k) ℝ}
    (hU : IsUnit (Uᵀ * U)) :
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (U * (Uᵀ * U)⁻¹ * Uᵀ)‖ ≤ 1 :=
  opNorm_le_one_of_symm_idem (isHermitian_proj U).isSymm.eq (proj_mul_self_of_isUnit hU)

private lemma opNorm_toEuclideanCLM_one_sub_proj_le_one {d k : ℕ} {U : Matrix (Fin d) (Fin k) ℝ}
    (hU : IsUnit (Uᵀ * U)) :
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - U * (Uᵀ * U)⁻¹ * Uᵀ)‖ ≤ 1 :=
  opNorm_one_sub_le_one_of_symm_idem (isHermitian_proj U).isSymm.eq (proj_mul_self_of_isUnit hU)

/-- Invertibility of `(S_A * U)ᵀ * (S_A * U)` when `A` is positive definite and `Uᵀ * U` is a
unit. -/
theorem isUnit_whitened_gram {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hA : A.PosDef) (hU : IsUnit (Uᵀ * U)) :
    IsUnit ((CFC.sqrt A * U)ᵀ * (CFC.sqrt A * U)) := by
  have hgram : (CFC.sqrt A * U)ᵀ * (CFC.sqrt A * U) = Uᵀ * A * U := by
    simp only [transpose_mul, (posDef_cfc_sqrt_real hA).isHermitian.isSymm.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt A), CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  rw [hgram]; exact (posDef_transpose_mul_mul_of_isUnit hA hU).isUnit

private lemma inner_toEuclideanCLM_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (a b : EuclideanSpace ℝ (Fin d)) :
    inner ℝ a (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M b) =
      inner ℝ (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M a) b := by
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_toEuclideanCLM,
    conjTranspose_eq_transpose_of_trivial, hM.isSymm.eq]

/-- Compatibility of `toEuclideanCLM` with matrix multiplication. -/
theorem toEuclideanCLM_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A * B) x =
      toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B x) := by
  ext i; simp [toEuclideanCLM_apply, toLpLin_apply, mulVec_mulVec]

private lemma inner_self_proj_eq_norm_sq {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.IsHermitian) (hPidem : P * P = P) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ v (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) P v) =
      ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) P v‖ ^ 2 := by
  let clm := toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  calc inner ℝ v (clm P v)
      = inner ℝ v (clm P (clm P v)) := by rw [← toEuclideanCLM_mul_apply, hPidem]
    _ = inner ℝ (clm P v) (clm P v) := inner_toEuclideanCLM_symm hP v _
    _ = ‖clm P v‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- The Euclidean operator norm of `1 - P_hat` is at most `1` when `A` is positive definite and
`Uᵀ U` is invertible. -/
theorem opNorm_toEuclideanCLM_one_sub_whitenedProj_le_one {d k : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {U : Matrix (Fin d) (Fin k) ℝ}
    (hA : A.PosDef) (hU : IsUnit (Uᵀ * U)) :
    let S_A := CFC.sqrt A; let U_hat := S_A * U
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ)‖ ≤ 1 :=
  opNorm_toEuclideanCLM_one_sub_proj_le_one (isUnit_whitened_gram hA hU)

/-- Operator norm bound from uniform quadratic norm bounds on an orthonormal basis. -/
theorem opNorm_le_of_orthonormalBasis {d : ℕ}
    (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {M : Matrix (Fin d) (Fin d) ℝ} {w : Fin d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (heig : ∀ j : Fin d, M *ᵥ (e j).ofLp = w j • (e j).ofLp) (hw : ∀ j : Fin d, |w j| ≤ C) :
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  let c : Fin d → ℝ := fun j ↦ e.repr x j
  have hx : x = ∑ j : Fin d, c j • e j := (e.sum_repr x).symm
  have hTx : toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M x = ∑ j : Fin d, (c j * w j) • e j := by
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, toEuclideanCLM_apply, toLpLin_apply, heig j, WithLp.toLp_smul, smul_smul]
  have hnorm_sum (a : Fin d → ℝ) : ‖∑ j : Fin d, a j • e j‖ ^ 2 = ∑ j : Fin d, a j ^ 2 := by
    have hrepr : e.repr (∑ j : Fin d, a j • e j) = WithLp.toLp 2 a := by
      rw [map_sum]; ext i; simp [e.repr_self, Pi.single_apply]
    rw [← e.repr.norm_map, hrepr, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hTx_sq : ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [hTx, hnorm_sum, mul_pow, show ‖x‖ ^ 2 = ∑ j : Fin d, c j ^ 2 from by
      conv_lhs => rw [hx]; exact hnorm_sum c, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj : |c j * w j| ≤ C * |c j| := by
      rw [abs_mul, mul_comm C]; exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
    simpa [mul_pow, sq_abs] using (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC (abs_nonneg _))).mpr hj
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hTx_sq

private lemma rank_proj_eq {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ} (hW : IsUnit (Wᵀ * W)) :
    (W * (Wᵀ * W)⁻¹ * Wᵀ).rank = k := by
  have hle1 := (Matrix.rank_mul_le_left (W * (Wᵀ * W)⁻¹) Wᵀ).trans (Matrix.rank_mul_le_left _ _)
  have hle2 : W.rank ≤ (W * (Wᵀ * W)⁻¹ * Wᵀ).rank := by
    simpa only [proj_mul_right_of_isUnit hW] using
      Matrix.rank_mul_le_left (W * (Wᵀ * W)⁻¹ * Wᵀ) W
  have hW_rank : W.rank = k := by
    simpa only [conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card W).mp hW
  exact (le_antisymm hle1 hle2).trans hW_rank

/-- **Wielandt equal-rank projector bound**: for `0 < μ ≤ L`, `μ • 1 ≤ A ≤ L • 1`, and
`IsUnit (Uᵀ * U)`, the Euclidean operator norm of `P_U - P_hat` is at most
`rhoWielandt L μ = (√(L / μ) - 1) / (√(L / μ) + 1)`. -/
theorem opNorm_toEuclideanCLM_proj_sub_whitenedProj_le {d k : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {U : Matrix (Fin d) (Fin k) ℝ} {L μ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hU : IsUnit (Uᵀ * U)) :
    let S_A := CFC.sqrt A; let U_hat := S_A * U
    let P_U := U * (Uᵀ * U)⁻¹ * Uᵀ; let P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (P_U - P_hat)‖ ≤ rhoWielandt L μ := by
  dsimp only; let clm := toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  by_cases hd0 : d = 0
  · subst hd0; rw [Subsingleton.elim (clm _) 0, norm_zero]; exact rhoWielandt_nonneg hμ hμL
  have hA : A.PosDef := posDef_of_posDef_le (Matrix.PosDef.one.smul hμ) hμA
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  set S_A := CFC.sqrt A; set U_hat := S_A * U
  set P_U := U * (Uᵀ * U)⁻¹ * Uᵀ; set P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ
  have hSA_pd := posDef_cfc_sqrt_real hA; have hSA_herm := hSA_pd.isHermitian
  have hSS := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hUhat_unit := isUnit_whitened_gram hA hU
  have hPU_herm := isHermitian_proj U; have hPhat_herm := isHermitian_proj U_hat
  have hPU_idem := proj_mul_self_of_isUnit hU; have hPhat_idem := proj_mul_self_of_isUnit hUhat_unit
  let eS := hSA_herm.eigenvectorBasis; let s := hSA_herm.eigenvalues
  have hs_bounds (j : Fin d) : √μ ≤ s j ∧ s j ≤ √L := by
    have hs_pos : 0 < s j := hSA_pd.eigenvalues_pos j
    have hv_norm : (eS j).ofLp ⬝ᵥ (eS j).ofLp = 1 := by
      have h1 : inner ℝ (eS j) (eS j) = 1 := by
        rw [real_inner_self_eq_norm_sq, eS.orthonormal.1 j, one_pow]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    have hquad : (eS j).ofLp ⬝ᵥ (A *ᵥ (eS j).ofLp) = s j ^ 2 := by
      have hAv : A *ᵥ (eS j).ofLp = (s j ^ 2) • (eS j).ofLp := by
        rw [← hSS, ← mulVec_mulVec, hSA_herm.mulVec_eigenvectorBasis j, mulVec_smul,
          hSA_herm.mulVec_eigenvectorBasis j, smul_smul, sq]
      rw [hAv, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    have hbound {X Y : Matrix (Fin d) (Fin d) ℝ} (hXY : X ≤ Y) :
        (eS j).ofLp ⬝ᵥ (X *ᵥ (eS j).ofLp) ≤ (eS j).ofLp ⬝ᵥ (Y *ᵥ (eS j).ofLp) := by
      have h := (Matrix.le_iff.mp hXY).dotProduct_mulVec_nonneg (eS j).ofLp
      simp only [star_trivial, sub_mulVec, dotProduct_sub] at h; linarith
    have hlo : μ ≤ s j ^ 2 := by
      simpa [smul_mulVec, dotProduct_smul, hv_norm, hquad] using hbound hμA
    have hhi : s j ^ 2 ≤ L := by
      simpa [smul_mulVec, dotProduct_smul, hv_norm, hquad] using hbound hAL
    exact ⟨(Real.sqrt_le_sqrt hlo).trans_eq (Real.sqrt_sq hs_pos.le),
      (Real.sqrt_sq hs_pos.le).symm.trans_le (Real.sqrt_le_sqrt hhi)⟩
  let ρ := rhoWielandt L μ; have hρ_nn := rhoWielandt_nonneg hμ hμL
  have hsqrt_sum_pos : 0 < √L + √μ := add_pos (Real.sqrt_pos.mpr hL) (Real.sqrt_pos.mpr hμ)
  let α : ℝ := 2 / (√L + √μ)
  have hρ_eq : ρ = (√L - √μ) / (√L + √μ) := by
    rw [show ρ = rhoWielandt L μ from rfl, rhoWielandt_def, condNumber_def, Real.sqrt_div hL.le]
    field_simp [(Real.sqrt_pos.mpr hμ).ne', hsqrt_sum_pos.ne']
  have h1SA_norm : ‖clm (1 - α • S_A)‖ ≤ ρ := by
    refine opNorm_le_of_orthonormalBasis eS (w := fun j ↦ 1 - α * s j) hρ_nn
      (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [sub_mulVec, one_mulVec, smul_mulVec, hSA_herm.mulVec_eigenvectorBasis j, sub_smul,
        one_smul, smul_smul]
    · obtain ⟨hs_lo, hs_hi⟩ := hs_bounds j; have hα_pos : 0 < α := div_pos two_pos hsqrt_sum_pos
      have h1 : 1 - α * √μ = ρ := by
        rw [hρ_eq]; dsimp only [α]; field_simp [hsqrt_sum_pos.ne']; ring
      have h2 : 1 - α * √L = -ρ := by
        rw [hρ_eq]; dsimp only [α]; field_simp [hsqrt_sum_pos.ne']; ring
      rw [abs_le]; constructor <;> nlinarith
  have hprod_eq : (1 - P_hat) * P_U = ((1 - P_hat) * (1 - α • S_A)) * P_U := by
    have hPhat_SAU : (1 - P_hat) * (S_A * U) = 0 := by
      change (1 - P_hat) * U_hat = 0
      rw [Matrix.sub_mul, Matrix.one_mul, proj_mul_right_of_isUnit hUhat_unit, sub_self]
    have hkill : (1 - P_hat) * (α • S_A) * P_U = 0 := by
      simp only [P_U, Matrix.mul_smul, Matrix.smul_mul]
      rw [← Matrix.mul_assoc ((1 - P_hat) * S_A) (U * (Uᵀ * U)⁻¹) Uᵀ,
        ← Matrix.mul_assoc ((1 - P_hat) * S_A) U (Uᵀ * U)⁻¹,
        Matrix.mul_assoc (1 - P_hat) S_A U, hPhat_SAU, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
    rw [← sub_zero ((1 - P_hat) * P_U), ← hkill]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have hM_norm : ‖clm ((1 - P_hat) * (1 - α • S_A))‖ ≤ ρ := by
    rw [map_mul]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (opNorm_toEuclideanCLM_one_sub_whitenedProj_le_one hA hU) h1SA_norm
        (norm_nonneg _) zero_le_one).trans_eq (one_mul ρ))
  have h1PhatPU_norm : ‖clm ((1 - P_hat) * P_U)‖ ≤ ρ := by
    rw [hprod_eq, map_mul]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hM_norm (opNorm_toEuclideanCLM_proj_le_one hU)
        (norm_nonneg _) hρ_nn).trans_eq (mul_one ρ))
  have hker_range : ∀ w : EuclideanSpace ℝ (Fin d),
      w ∈ LinearMap.range P_hat.toEuclideanLin → P_U.toEuclideanLin w = 0 → w = 0 := by
    let φ : LinearMap.range P_U.toEuclideanLin →ₗ[ℝ] LinearMap.range P_hat.toEuclideanLin :=
      { toFun := fun x ↦ ⟨P_hat.toEuclideanLin x.1, LinearMap.mem_range_self _ x.1⟩
        map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
    have hfinrank : Module.finrank ℝ (LinearMap.range P_U.toEuclideanLin) =
        Module.finrank ℝ (LinearMap.range P_hat.toEuclideanLin) := by
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin P_U,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin P_hat, rank_proj_eq hU,
        rank_proj_eq hUhat_unit]
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]; rintro ⟨x, z, rfl⟩ hx0
      have hx_hat : clm P_hat (clm P_U z) = 0 := congrArg Subtype.val hx0
      have hPU_z : clm P_U (clm P_U z) = clm P_U z := by rw [← toEuclideanCLM_mul_apply, hPU_idem]
      have hx_eq : clm P_U z = clm ((1 - P_hat) * P_U) (clm P_U z) := by
        rw [toEuclideanCLM_mul_apply, hPU_z]; ext i
        simp [clm, toEuclideanCLM_apply, toLpLin_apply,
          show P_hat *ᵥ (P_U *ᵥ z.ofLp) = 0 from congrArg WithLp.ofLp hx_hat]
      have hnorm_le : ‖clm P_U z‖ ≤ ρ * ‖clm P_U z‖ := by
        conv_lhs => rw [hx_eq]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right h1PhatPU_norm (norm_nonneg _))
      have hρ_lt := rhoWielandt_lt_one hμ hμL
      have hnorm0 : ‖clm P_U z‖ = 0 := by nlinarith [norm_nonneg (clm P_U z)]
      exact Subtype.ext (norm_eq_zero.mp hnorm0)
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj
    intro w hw_range hw_ker
    obtain ⟨⟨x, z, rfl⟩, hx_eq⟩ := hsurj ⟨w, hw_range⟩
    have hw_eq : clm P_hat (clm P_U z) = w := congrArg Subtype.val hx_eq
    have hPU_z : clm P_U (clm P_U z) = clm P_U z := by rw [← toEuclideanCLM_mul_apply, hPU_idem]
    have hPhat_w : clm P_hat w = w := by rw [← hw_eq, ← toEuclideanCLM_mul_apply, hPhat_idem]
    have h1 : inner ℝ (clm P_U z) w = 0 := by
      rw [← hPU_z, ← inner_toEuclideanCLM_symm hPU_herm]
      change inner ℝ (clm P_U z) (P_U.toEuclideanLin w) = 0; rw [hw_ker, inner_zero_right]
    have h2 : inner ℝ (clm P_U z) w = inner ℝ w w := by
      calc inner ℝ (clm P_U z) w = inner ℝ (clm P_U z) (clm P_hat w) := by rw [hPhat_w]
        _ = inner ℝ (clm P_hat (clm P_U z)) w := inner_toEuclideanCLM_symm hPhat_herm _ w
        _ = inner ℝ w w := by rw [hw_eq]
    exact inner_self_eq_zero.mp (h2.symm.trans h1)
  let D := P_U - P_hat; have hD := hPU_herm.sub hPhat_herm
  refine opNorm_le_of_orthonormalBasis hD.eigenvectorBasis hρ_nn
    hD.mulVec_eigenvectorBasis fun j ↦ ?_
  let w := hD.eigenvectorBasis j; let l := hD.eigenvalues j
  let u := clm P_U w; let v := clm P_hat w
  have hw_norm : ‖w‖ = 1 := hD.eigenvectorBasis.orthonormal.1 j
  have huv : u - v = l • w := by
    have hDw : clm D w = l • w := by
      rw [toEuclideanCLM_apply, toLpLin_apply, hD.mulVec_eigenvectorBasis j, WithLp.toLp_smul]
    rw [← hDw]; ext i; simp [u, v, D, clm, toEuclideanCLM_apply, toLpLin_apply]
  have hPU_u : clm P_U u = u := by dsimp only [u]; rw [← toEuclideanCLM_mul_apply, hPU_idem]
  have hPhat_v : clm P_hat v = v := by dsimp only [v]; rw [← toEuclideanCLM_mul_apply, hPhat_idem]
  have h_wv_sq : ‖w - v‖ ^ 2 = 1 - ‖v‖ ^ 2 := by
    have hpy := pythagoras_symm_idem hPhat_herm.isSymm.eq hPhat_idem w
    have h1P : clm (1 - P_hat) w = w - v := by
      ext i; simp [v, clm, toEuclideanCLM_apply, toLpLin_apply]
    rw [hw_norm, one_pow, h1P] at hpy; linarith
  have h_diff_sq : ‖u‖ ^ 2 - ‖v‖ ^ 2 = l := by
    calc ‖u‖ ^ 2 - ‖v‖ ^ 2 = inner ℝ w u - inner ℝ w v := by
          rw [inner_self_proj_eq_norm_sq hPU_herm hPU_idem w,
            inner_self_proj_eq_norm_sq hPhat_herm hPhat_idem w]
      _ = inner ℝ w (l • w) := by rw [← inner_sub_right, huv]
      _ = l := by rw [inner_smul_right, real_inner_self_eq_norm_sq, hw_norm]; ring
  have hPU_v : clm P_U v = (1 - l) • u := by
    rw [show v = u - l • w by rw [← huv]; abel, map_sub, map_smul, hPU_u, sub_smul, one_smul]
  have hPhat_u : clm P_hat u = (1 + l) • v := by
    rw [show u = v + l • w by rw [← huv]; abel, map_add, map_smul, hPhat_v, add_smul, one_smul]
  have h_cross : (1 - l) * ‖u‖ ^ 2 = (1 + l) * ‖v‖ ^ 2 := by
    calc (1 - l) * ‖u‖ ^ 2
        = inner ℝ u (clm P_U v) := by rw [hPU_v, inner_smul_right, real_inner_self_eq_norm_sq]
      _ = inner ℝ u v := by rw [inner_toEuclideanCLM_symm hPU_herm, hPU_u]
      _ = inner ℝ u (clm P_hat v) := by rw [hPhat_v]
      _ = inner ℝ (clm P_hat u) v := inner_toEuclideanCLM_symm hPhat_herm u v
      _ = (1 + l) * ‖v‖ ^ 2 := by
          rw [hPhat_u, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  have h_quad_l : 2 * l * ‖v‖ ^ 2 = l * (1 - l) := by
    rw [show ‖u‖ ^ 2 = ‖v‖ ^ 2 + l by linarith] at h_cross; linarith
  by_cases hl : l = 0
  · change |l| ≤ ρ; rw [hl, abs_zero]; exact hρ_nn
  · have hv_sq : ‖v‖ ^ 2 = (1 - l) / 2 := by
      have h2v : 2 * ‖v‖ ^ 2 = 1 - l := mul_left_cancel₀ hl (by linarith); linarith
    have hu_sq : ‖u‖ ^ 2 = (1 + l) / 2 := by linarith
    have hwv_norm : ‖w - v‖ = ‖u‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [h_wv_sq, hv_sq, hu_sq]; ring)
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      have hw_eq_v : w = v := sub_eq_zero.mp (norm_eq_zero.mp (by rw [hwv_norm, hu0, norm_zero]))
      have hw0 : w = 0 := hker_range w
        ⟨w, by rw [← toEuclideanCLM_apply]; exact hw_eq_v.symm⟩
        (by rw [← toEuclideanCLM_apply]; exact hu0)
      rw [hw0, norm_zero] at hw_norm; exact zero_ne_one hw_norm
    have hact : clm ((1 - P_hat) * P_U) w = l • (w - v) := by
      have h1 : clm ((1 - P_hat) * P_U) w = u - clm P_hat u := by
        ext i; simp [u, clm, toEuclideanCLM_apply, toLpLin_apply, mulVec_mulVec]
      rw [h1, hPhat_u, smul_sub, ← huv, add_smul, one_smul]; abel
    have hl_mul : |l| * ‖u‖ ≤ ρ * ‖u‖ := by
      rw [← hwv_norm, ← Real.norm_eq_abs, ← norm_smul, ← hact, hprod_eq, toEuclideanCLM_mul_apply]
      exact (ContinuousLinearMap.le_opNorm _ u).trans
        ((mul_le_mul_of_nonneg_right hM_norm (norm_nonneg u)).trans_eq (by rw [hwv_norm]))
    exact le_of_mul_le_mul_right hl_mul (norm_pos_iff.mpr hu_ne)

/-- Squared residual difference bound between the `A^{1/2}`-whitened projector `P_hat` and the
Euclidean projector `P_U`. -/
theorem abs_norm_sq_one_sub_whitenedProj_sub_proj_le {d k : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {U : Matrix (Fin d) (Fin k) ℝ} {L μ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hU : IsUnit (Uᵀ * U))
    (v : EuclideanSpace ℝ (Fin d)) :
    let S_A := CFC.sqrt A; let U_hat := S_A * U
    let P_U := U * (Uᵀ * U)⁻¹ * Uᵀ; let P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ
    |‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P_hat) v‖ ^ 2 -
      ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P_U) v‖ ^ 2| ≤
      rhoWielandt L μ * ‖v‖ ^ 2 := by
  dsimp only; let clm := toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  have hA := posDef_of_posDef_le (Matrix.PosDef.one.smul hμ) hμA
  set S_A := CFC.sqrt A; set U_hat := S_A * U
  set P_U := U * (Uᵀ * U)⁻¹ * Uᵀ; set P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ
  have hPU_herm := isHermitian_proj U; have hPhat_herm := isHermitian_proj U_hat
  have hPU_idem := proj_mul_self_of_isUnit hU
  have hPhat_idem := proj_mul_self_of_isUnit (isUnit_whitened_gram hA hU)
  have hpy_U := pythagoras_symm_idem hPU_herm.isSymm.eq hPU_idem v
  have hpy_hat := pythagoras_symm_idem hPhat_herm.isSymm.eq hPhat_idem v
  have hdiff :
      ‖clm (1 - P_hat) v‖ ^ 2 - ‖clm (1 - P_U) v‖ ^ 2 = inner ℝ v (clm (P_U - P_hat) v) := by
    have hsub : clm (P_U - P_hat) v = clm P_U v - clm P_hat v := by
      ext i; simp [clm, toEuclideanCLM_apply, toLpLin_apply]
    rw [hsub, inner_sub_right, inner_self_proj_eq_norm_sq hPU_herm hPU_idem v,
      inner_self_proj_eq_norm_sq hPhat_herm hPhat_idem v]; linarith
  rw [hdiff]
  calc |inner ℝ v (clm (P_U - P_hat) v)|
      ≤ ‖v‖ * ‖clm (P_U - P_hat) v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (rhoWielandt L μ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right
            (opNorm_toEuclideanCLM_proj_sub_whitenedProj_le hμ hμL hμA hAL hU) (norm_nonneg v)))
          (norm_nonneg v)
    _ = rhoWielandt L μ * ‖v‖ ^ 2 := by ring

end WielandtBound

/-! ### 3. Gaussian Fourth-Moment Projector Identity and Combined `L^2` Bound -/

section GaussianFourthMoment

private lemma memLp_sq_gaussianReal_zero_one :
    MemLp (fun t : ℝ ↦ t ^ 2) 2 (gaussianReal 0 1) := by
  have h4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  simpa [sq] using h4.fun_mul h4

/-- Fourth moment of the standard real Gaussian distribution `N(0, 1)`. -/
theorem integral_pow_four_gaussianReal :
    Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) ∧
      ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  refine ⟨memLp_sq_gaussianReal_zero_one.integrable_sq.congr (ae_of_all _ fun x ↦ by ring), ?_⟩
  simpa only [sub_zero, NNReal.coe_one, one_pow, mul_one] using
    integral_sub_pow_four_gaussianReal 0 1

private lemma integral_sq_sum_mul_sq_pi_gaussianReal {d : ℕ} (w : Fin d → ℝ) :
    Integrable (fun z : Fin d → ℝ ↦ (∑ i : Fin d, w i * z i ^ 2) ^ 2)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) ∧
    ∫ z : Fin d → ℝ, (∑ i : Fin d, w i * z i ^ 2) ^ 2
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      2 * (∑ i : Fin d, w i ^ 2) + (∑ i : Fin d, w i) ^ 2 := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have h2 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using integral_sq_gaussianReal 0 1
  let X : Fin d → ℝ → ℝ := fun i t ↦ w i * t ^ 2
  have hX (i : Fin d) : MemLp (X i) 2 (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      ((integral_pow_four_gaussianReal.1.const_mul (w i ^ 2)).congr
        (ae_of_all _ fun t ↦ by dsimp only [X]; ring))
  let S : (Fin d → ℝ) → ℝ := fun z ↦ ∑ i : Fin d, w i * z i ^ 2
  have hS : MemLp S 2 μ := by
    change MemLp (fun z : Fin d → ℝ ↦ ∑ i ∈ Finset.univ, X i (z i)) 2 μ
    exact memLp_finsetSum Finset.univ fun i _ ↦
      (hX i).comp_measurePreserving (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i)
  have hvar1 : Var[fun t : ℝ ↦ t ^ 2; gaussianReal 0 1] = 2 := by
    rw [variance_eq_sub memLp_sq_gaussianReal_zero_one]
    have h4 : ∫ t : ℝ, (t ^ 2) ^ 2 ∂gaussianReal 0 1 = 3 :=
      (integral_congr_ae (ae_of_all _ fun t ↦ by ring)).trans integral_pow_four_gaussianReal.2
    simp only [Pi.pow_apply, h4, h2]; norm_num
  have hsum : S = ∑ i : Fin d, fun z : Fin d → ℝ ↦ X i (z i) := by funext z; simp [S, X]
  have hvarS : Var[S; μ] = 2 * ∑ i : Fin d, w i ^ 2 := by
    rw [hsum, variance_sum_pi hX]
    have hvi (i : Fin d) : Var[X i; gaussianReal 0 1] = w i ^ 2 * 2 := by
      simpa only [X] using
        (variance_const_mul (w i) (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1)).trans (by rw [hvar1])
    simp_rw [hvi, ← Finset.sum_mul, mul_comm _ (2 : ℝ)]
  have hmeanS : ∫ z : Fin d → ℝ, S z ∂μ = ∑ i : Fin d, w i := by
    have hi_int (i : Fin d) : Integrable (fun z : Fin d → ℝ ↦ X i (z i)) μ :=
      ((hX i).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i)).integrable one_le_two
    rw [hsum, Finset.sum_fn, integral_finsetSum Finset.univ fun i _ ↦ hi_int i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
    have hmap := integral_map (μ := μ) hmp.measurable.aemeasurable (f := X i) (by fun_prop)
    rw [hmp.map_eq] at hmap; change ∫ a : Fin d → ℝ, X i (a i) ∂μ = w i
    rw [← hmap]; dsimp only [X]; rw [integral_const_mul, h2, mul_one]
  have hve := variance_eq_sub hS; simp only [Pi.pow_apply] at hve
  refine ⟨hS.integrable_sq, ?_⟩
  dsimp only [S, μ] at hve hvarS hmeanS; rw [hmeanS, hvarS] at hve; linarith

private lemma opNorm_toEuclideanCLM_one_sub_proj_le_one_all {d k : ℕ}
    (U : Matrix (Fin d) (Fin k) ℝ) :
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - U * (Uᵀ * U)⁻¹ * Uᵀ)‖ ≤ 1 := by
  by_cases hU : IsUnit (Uᵀ * U)
  · exact opNorm_toEuclideanCLM_one_sub_proj_le_one hU
  · have hdet0 : (Uᵀ * U).det = 0 := by
      by_contra hne; exact hU ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
    rw [Matrix.inv_def, hdet0, Ring.inverse_zero, zero_smul, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero]
    exact opNorm_le_one_of_symm_idem transpose_one (Matrix.one_mul 1)

/-- Measurability of `U ↦ ‖toEuclideanCLM (1 - P U) v‖ ^ p` for measurable `P`. -/
theorem measurable_norm_one_sub_proj_pow {d k : ℕ}
    {P : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hP : Measurable P) (v : EuclideanSpace ℝ (Fin d)) (p : ℕ) :
    Measurable (fun U ↦ ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P U) v‖ ^ p) := by
  have hnorm_eq (U : Matrix (Fin d) (Fin k) ℝ) :
      ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P U) v‖ ^ p =
        (√(∑ i : Fin d, (∑ j : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) i j - P U i j) *
          v.ofLp j) ^ 2)) ^ p := by
    congr 1; rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [toEuclideanCLM_apply, toLpLin_apply, mulVec, dotProduct, Real.norm_eq_abs, sq_abs,
      Matrix.sub_apply]
  simp_rw [hnorm_eq]
  exact ((Finset.measurable_sum Finset.univ fun i _ ↦ (Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_const.sub ((Matrix.measurable_apply (i := i) (j := j)).comp hP)).mul
      measurable_const).pow_const 2).sqrt).pow_const p

private lemma integrable_norm_one_sub_proj_pow {d k : ℕ}
    {P : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hP : Measurable P) (hbound : ∀ U, ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P U)‖ ≤ 1)
    (v : EuclideanSpace ℝ (Fin d)) (p : ℕ) :
    Integrable (fun U ↦ ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P U) v‖ ^ p)
      (stdGaussianMatrix d k) := by
  refine (integrable_const (‖v‖ ^ p)).mono'
    (measurable_norm_one_sub_proj_pow hP v p).aestronglyMeasurable (ae_of_all _ fun U ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) p)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ v).trans
    ((mul_le_mul_of_nonneg_right (hbound U) (norm_nonneg v)).trans_eq (one_mul _))) p

private lemma norm_toEuclideanCLM_unitary {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Qᵀ * Q = 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q x‖ = ‖x‖ := by
  have hsq : ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [toEuclideanCLM_apply, toLpLin_apply, star_trivial]
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Exact Gaussian fourth-moment identity for the complement of a rank-`k` standard Gaussian
orthogonal projector:
`𝔼[‖(I_d - P_U) v‖_2^4] = ((d - k)(d - k + 2) / (d(d + 2))) ‖v‖_2^4`. -/
theorem integral_norm_pow_four_one_sub_proj_eq {d k : ℕ} (hkd : k ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦
      ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - U * (Uᵀ * U)⁻¹ * Uᵀ) v‖ ^ 4)
      (stdGaussianMatrix d k) ∧
    ∫ U : Matrix (Fin d) (Fin k) ℝ,
      ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - U * (Uᵀ * U)⁻¹ * Uᵀ) v‖ ^ 4
      ∂(stdGaussianMatrix d k) =
      (((d - k : ℕ) : ℝ) * (((d - k : ℕ) : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) + 2))) * ‖v‖ ^ 4 := by
  let P : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ := fun U ↦ U * (Uᵀ * U)⁻¹ * Uᵀ
  let clm := toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  let μG := stdGaussianMatrix d k; let μZ := stdGaussianMatrix d 1
  refine ⟨integrable_norm_one_sub_proj_pow measurable_proj
    opNorm_toEuclideanCLM_one_sub_proj_le_one_all v 4, ?_⟩
  by_cases hd0 : d = 0
  · subst hd0; rw [Subsingleton.elim v 0, norm_zero]
    simp only [map_zero, norm_zero, zero_pow (by norm_num : 4 ≠ 0), integral_zero, mul_zero]
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩; let e₀ : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single i₀ 1
  have hortho_inv {Q : Matrix (Fin d) (Fin d) ℝ} (hQTQ : Qᵀ * Q = 1)
      (w : EuclideanSpace ℝ (Fin d)) :
      ∫ U, ‖clm (1 - P U) (clm Q w)‖ ^ 4 ∂μG = ∫ U, ‖clm (1 - P U) w‖ ^ 4 ∂μG := by
    have hmp := measurePreserving_mul_left_stdGaussianMatrix (n := k) hQTQ
    have hcomp : ∫ U, ‖clm (1 - P U) (clm Q w)‖ ^ 4 ∂μG =
        ∫ U, ‖clm (1 - P (Q * U)) (clm Q w)‖ ^ 4 ∂μG := by
      dsimp only [μG]; conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable
        (measurable_norm_one_sub_proj_pow measurable_proj (clm Q w) 4).aestronglyMeasurable
    rw [hcomp]; refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
    have hP_conj : (1 - P (Q * U)) * Q = Q * (1 - P U) := by
      have hPU : P (Q * U) = Q * P U * Qᵀ := by
        calc P (Q * U) = Q * U * (Uᵀ * (Qᵀ * Q) * U)⁻¹ * (Uᵀ * Qᵀ) := by
              simp only [P, transpose_mul, Matrix.mul_assoc]
          _ = Q * P U * Qᵀ := by rw [hQTQ, Matrix.mul_one]; simp only [P, Matrix.mul_assoc]
      calc (1 - P (Q * U)) * Q
          = Q - Q * P U * (Qᵀ * Q) := by
            rw [hPU, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = Q * (1 - P U) := by rw [hQTQ, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one]
    have hvec_eq : clm (1 - P (Q * U)) (clm Q w) = clm Q (clm (1 - P U) w) := by
      rw [← toEuclideanCLM_mul_apply, hP_conj, toEuclideanCLM_mul_apply]
    dsimp only; rw [hvec_eq, norm_toEuclideanCLM_unitary hQTQ]
  let c₀ : ℝ := ∫ U, ‖clm (1 - P U) e₀‖ ^ 4 ∂μG
  have hrot (w : EuclideanSpace ℝ (Fin d)) :
      ∫ U, ‖clm (1 - P U) w‖ ^ 4 ∂μG = ‖w‖ ^ 4 * c₀ := by
    let H := Matrix.householder (Matrix.householderElimVec i₀ w)
    have hHTH : Hᵀ * H = 1 := by
      simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
        using Unitary.coe_star_mul_self
          ⟨H, Matrix.householder_mem_unitaryGroup (Matrix.householderElimVec i₀ w)⟩
    have hHw : clm H w = Matrix.householderTarget i₀ w • e₀ := by
      change toEuclideanCLM (n := Fin d) (𝕜 := ℝ) H w = _
      rw [toEuclideanCLM_apply]; exact Matrix.householder_householderElimVec_toEuclideanLin i₀ w
    have h1 := hortho_inv hHTH w; rw [hHw] at h1; rw [← h1]
    simp_rw [show ∀ U, ‖clm (1 - P U) (Matrix.householderTarget i₀ w • e₀)‖ ^ 4 =
      ‖w‖ ^ 4 * ‖clm (1 - P U) e₀‖ ^ 4 from fun U ↦ by
      rw [map_smul, norm_smul, mul_pow, Matrix.norm_householderTarget]]
    exact integral_const_mul (‖w‖ ^ 4) _
  let vecZ : Matrix (Fin d) (Fin 1) ℝ → EuclideanSpace ℝ (Fin d) :=
    fun Z ↦ WithLp.toLp 2 (fun i : Fin d ↦ Z i 0)
  have hmp_vecZ : MeasurePreserving (fun Z : Matrix (Fin d) (Fin 1) ℝ ↦ fun i : Fin d ↦ Z i 0)
      μZ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
    ((measurePreserving_piCongrLeft (fun _ : Fin d ↦ gaussianReal 0 1)
        (Equiv.prodUnique (Fin d) (Fin 1))).comp
      (measurePreserving_entry_stdGaussianMatrix d 1)).congr (by fun_prop) (ae_of_all _ fun Z ↦ by
        funext i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply])
  have hZ4_int_and_val :
      Integrable (fun Z ↦ ‖vecZ Z‖ ^ 4) μZ ∧ ∫ Z, ‖vecZ Z‖ ^ 4 ∂μZ = (d : ℝ) * ((d : ℝ) + 2) := by
    obtain ⟨hpi_int, hpi_val⟩ := integral_sq_sum_mul_sq_pi_gaussianReal (fun _ : Fin d ↦ (1 : ℝ))
    have hnorm4 (Z : Matrix (Fin d) (Fin 1) ℝ) :
        ‖vecZ Z‖ ^ 4 = (∑ i : Fin d, (1 : ℝ) * (Z i 0) ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, EuclideanSpace.norm_sq_eq]
      simp [vecZ, Real.norm_eq_abs, sq_abs]
    have hmeas_sum : Measurable (fun z : Fin d → ℝ ↦ (∑ i : Fin d, (1 : ℝ) * z i ^ 2) ^ 2) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul ((measurable_pi_apply i).pow_const 2)).pow_const 2
    have hmap :=
      integral_map (μ := μZ) hmp_vecZ.measurable.aemeasurable hmeas_sum.aestronglyMeasurable
    rw [hmp_vecZ.map_eq, hpi_val] at hmap
    refine ⟨(hmp_vecZ.integrable_comp_of_integrable hpi_int).congr
      (ae_of_all _ fun Z ↦ (hnorm4 Z).symm), ?_⟩
    simp_rw [hnorm4]; rw [← hmap]; simp; ring
  have hM_quad (M : Matrix (Fin d) (Fin d) ℝ) (hM_herm : M.IsHermitian) (hM_idem : M * M = M) :
      ∫ Z, ‖clm M (vecZ Z)‖ ^ 4 ∂μZ = M.trace * (M.trace + 2) := by
    let Q : Matrix (Fin d) (Fin d) ℝ := hM_herm.eigenvectorUnitary; let lam := hM_herm.eigenvalues
    have hspec : M = Q * diagonal lam * Qᵀ := by
      simpa only [Q, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
        hM_herm.spectral_theorem
    have hlam_idem (j : Fin d) : lam j ^ 2 = lam j := by
      let ej := hM_herm.eigenvectorBasis j
      have hej : clm M ej = lam j • ej := by
        rw [toEuclideanCLM_apply, toLpLin_apply, hM_herm.mulVec_eigenvectorBasis j,
          WithLp.toLp_smul]
      have h1 : inner ℝ ej (clm M (clm M ej)) = inner ℝ ej (clm M ej) := by
        rw [← toEuclideanCLM_mul_apply, hM_idem]
      rw [hej, map_smul, hej, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hM_herm.eigenvectorBasis.orthonormal.1 j] at h1
      linarith [show lam j * (lam j * 1 ^ 2) = lam j ^ 2 by ring,
        show lam j * 1 ^ 2 = lam j by ring]
    have hnorm4 (Z : Matrix (Fin d) (Fin 1) ℝ) :
        ‖clm M (vecZ Z)‖ ^ 4 = (∑ j : Fin d, lam j * ((Qᵀ * Z) j 0) ^ 2) ^ 2 := by
      have hsq : ‖clm M (vecZ Z)‖ ^ 2 = ∑ j : Fin d, lam j * ((Qᵀ * Z) j 0) ^ 2 := by
        rw [← inner_self_proj_eq_norm_sq hM_herm hM_idem (vecZ Z),
          EuclideanSpace.inner_eq_star_dotProduct]
        simp only [toEuclideanCLM_apply, toLpLin_apply, star_trivial]
        have hmul : (Q * diagonal lam * Qᵀ) *ᵥ (vecZ Z).ofLp =
            Q *ᵥ (diagonal lam *ᵥ (Qᵀ *ᵥ (vecZ Z).ofLp)) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
        rw [hspec, hmul, dotProduct_comm _ (vecZ Z).ofLp, dotProduct_mulVec, ← mulVec_transpose]
        simp only [dotProduct, mulVec_diagonal]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcoord : (Qᵀ *ᵥ (vecZ Z).ofLp) j = (Qᵀ * Z) j 0 := by
          simp [mulVec, dotProduct, Matrix.mul_apply, vecZ]
        rw [hcoord]; ring
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsq]
    have hQt_ortho : (Qᵀ)ᵀ * Qᵀ = 1 := by
      rw [transpose_transpose]
      simpa only [Q, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
        using Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
    have hmp_Q := hmp_vecZ.comp (measurePreserving_mul_left_stdGaussianMatrix (n := 1) hQt_ortho)
    obtain ⟨_, hpi_val⟩ := integral_sq_sum_mul_sq_pi_gaussianReal lam
    have hmeas_sum : Measurable (fun z : Fin d → ℝ ↦ (∑ j : Fin d, lam j * z j ^ 2) ^ 2) :=
      (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j).pow_const 2)).pow_const 2
    have hmap := integral_map (μ := μZ) hmp_Q.measurable.aemeasurable hmeas_sum.aestronglyMeasurable
    rw [hmp_Q.map_eq, hpi_val] at hmap
    dsimp only [Function.comp] at hmap; simp_rw [hnorm4]; rw [← hmap]
    have hsum_lam : ∑ j : Fin d, lam j = M.trace := by
      rw [hM_herm.trace_eq_sum_eigenvalues]; simp [lam]
    have hsum_lam_sq : ∑ j : Fin d, lam j ^ 2 = M.trace := by
      rw [← hsum_lam]; exact Finset.sum_congr rfl fun j _ ↦ hlam_idem j
    rw [hsum_lam_sq, hsum_lam]; ring
  let F : Matrix (Fin d) (Fin 1) ℝ → Matrix (Fin d) (Fin k) ℝ → ℝ :=
    fun Z U ↦ ‖clm (1 - P U) (vecZ Z)‖ ^ 4
  have hF_meas : Measurable (Function.uncurry F) := by
    have hnorm_eq (p : Matrix (Fin d) (Fin 1) ℝ × Matrix (Fin d) (Fin k) ℝ) :
        Function.uncurry F p =
          (∑ i : Fin d, (∑ j : Fin d,
            ((1 : Matrix (Fin d) (Fin d) ℝ) i j - P p.2 i j) * p.1 j 0) ^ 2) ^ 2 := by
      have hsq : ‖clm (1 - P p.2) (vecZ p.1)‖ ^ 2 =
          ∑ i : Fin d, (∑ j : Fin d,
            ((1 : Matrix (Fin d) (Fin d) ℝ) i j - P p.2 i j) * p.1 j 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [clm, toEuclideanCLM_apply, toLpLin_apply, mulVec, dotProduct, Real.norm_eq_abs,
          sq_abs, Matrix.sub_apply, vecZ, WithLp.ofLp_toLp]
      dsimp only [Function.uncurry, F]; rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsq]
    rw [funext hnorm_eq]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_const.sub ((Matrix.measurable_apply (i := i) (j := j)).comp
        (measurable_proj.comp measurable_snd))).mul
        ((Matrix.measurable_apply (i := j) (j := 0)).comp measurable_fst)).pow_const 2).pow_const 2
  have hF_int : Integrable (Function.uncurry F) (μZ.prod μG) := by
    refine (hZ4_int_and_val.1.comp_fst μG).mono'
      hF_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ (vecZ p.1)).trans
      ((mul_le_mul_of_nonneg_right (opNorm_toEuclideanCLM_one_sub_proj_le_one_all p.2)
        (norm_nonneg (vecZ p.1))).trans_eq (one_mul _))) 4
  have hswap := integral_integral_swap hF_int
  have hlhs : ∫ Z, ∫ U, F Z U ∂μG ∂μZ = ((d : ℝ) * ((d : ℝ) + 2)) * c₀ := by
    simp_rw [show ∀ Z, ∫ U, F Z U ∂μG = ‖vecZ Z‖ ^ 4 * c₀ from fun Z ↦ hrot (vecZ Z)]
    rw [integral_mul_const, hZ4_int_and_val.2]
  have hrhs : ∫ U, ∫ Z, F Z U ∂μZ ∂μG = ((d - k : ℕ) : ℝ) * (((d - k : ℕ) : ℝ) + 2) := by
    have hae : ∀ᵐ U ∂μG, ∫ Z, F Z U ∂μZ = ((d - k : ℕ) : ℝ) * (((d - k : ℕ) : ℝ) + 2) := by
      filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
      have htr : (1 - P U).trace = ((d - k : ℕ) : ℝ) := by
        have hPU_tr : (P U).trace = (k : ℝ) := by
          dsimp only [P]
          rw [trace_mul_comm (U * (Uᵀ * U)⁻¹) Uᵀ, ← Matrix.mul_assoc,
            mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), trace_one, Fintype.card_fin]
        rw [trace_sub, trace_one, Fintype.card_fin, hPU_tr, Nat.cast_sub hkd]
      rw [hM_quad (1 - P U) (isHermitian_one.sub (isHermitian_proj U))
        (symm_idem_one_sub (isHermitian_proj U).isSymm.eq (proj_mul_self_of_isUnit hU)).2, htr]
    rw [integral_congr_ae hae, integral_const]; simp
  have hden_pos : 0 < (d : ℝ) * ((d : ℝ) + 2) := by positivity
  have hc₀_eq : c₀ = ((d - k : ℕ) : ℝ) * (((d - k : ℕ) : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) + 2)) := by
    rw [eq_div_iff hden_pos.ne']; linarith [hlhs, hrhs, hswap]
  rw [hrot v, hc₀_eq, mul_comm]

private lemma integral_quad_combo {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) (a b : ℝ) :
    Integrable (fun ω ↦ g ω ^ 2 + a * g ω + b) μ ∧
      ∫ ω, (g ω ^ 2 + a * g ω + b) ∂μ = (∫ ω, g ω ^ 2 ∂μ) + a * (∫ ω, g ω ∂μ) + b := by
  refine ⟨(hg2.add (hg.const_mul a)).add (integrable_const b), ?_⟩
  rw [integral_add (f := fun ω ↦ g ω ^ 2 + a * g ω) (g := fun _ ↦ b)
      (hg2.add (hg.const_mul a)) (integrable_const b),
    integral_add (f := fun ω ↦ g ω ^ 2) (g := fun ω ↦ a * g ω) hg2 (hg.const_mul a),
    integral_const_mul, integral_const]; simp

/-- Combined Gaussian fourth-moment bound for the `A^{1/2}`-whitened orthogonal projector:
`𝔼[‖(I_d - \hat{P}) v‖_2^4] ≤ \gamma_{d,k}(L, \mu)^2 ‖v‖_2^4`. -/
theorem integral_norm_pow_four_one_sub_whitenedProj_le {d k : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {L μ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hkd : k ≤ d) (v : EuclideanSpace ℝ (Fin d)) :
    let S_A := CFC.sqrt A
    let P_hat : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun U ↦ (S_A * U) * ((S_A * U)ᵀ * (S_A * U))⁻¹ * (S_A * U)ᵀ
    Integrable (fun U ↦ ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P_hat U) v‖ ^ 4)
      (stdGaussianMatrix d k) ∧
    ∫ U, ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P_hat U) v‖ ^ 4
      ∂(stdGaussianMatrix d k) ≤
      whitenedProjL2Coeff d k L μ ^ 2 * ‖v‖ ^ 4 := by
  dsimp only; let clm := toEuclideanCLM (n := Fin d) (𝕜 := ℝ); let μG := stdGaussianMatrix d k
  let S_A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
  let P_hat : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun U ↦ (S_A * U) * ((S_A * U)ᵀ * (S_A * U))⁻¹ * (S_A * U)ᵀ
  let P_U : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ := fun U ↦ U * (Uᵀ * U)⁻¹ * Uᵀ
  have hA : A.PosDef := posDef_of_posDef_le (Matrix.PosDef.one.smul hμ) hμA
  have hint_hat : Integrable (fun U ↦ ‖clm (1 - P_hat U) v‖ ^ 4) μG :=
    integrable_norm_one_sub_proj_pow (measurable_whitenedProj A)
      (fun U ↦ opNorm_toEuclideanCLM_one_sub_proj_le_one_all (S_A * U)) v 4
  refine ⟨hint_hat, ?_⟩
  let f : Matrix (Fin d) (Fin k) ℝ → ℝ := fun U ↦ ‖clm (1 - P_hat U) v‖ ^ 2
  have hf_int := integrable_norm_sq_one_sub_whitenedProj_stdGaussianMatrix hA hkd v
  have hf2_eq (U : Matrix (Fin d) (Fin k) ℝ) : f U ^ 2 = ‖clm (1 - P_hat U) v‖ ^ 4 := by
    dsimp only [f]; ring
  let a : ℝ := √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ))
  let b : ℝ := √(((d - k : ℕ) : ℝ) * (((d - k : ℕ) : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) + 2))) +
    rhoWielandt L μ
  have hbound_a : ∫ U, f U ^ 2 ∂μG ≤ a ^ 2 * ‖v‖ ^ 4 := by
    have hpt (U : Matrix (Fin d) (Fin k) ℝ) : f U ^ 2 ≤ ‖v‖ ^ 2 * f U := by
      have hle := (ContinuousLinearMap.le_opNorm _ v).trans
        ((mul_le_mul_of_nonneg_right (opNorm_toEuclideanCLM_one_sub_proj_le_one_all (S_A * U))
          (norm_nonneg v)).trans_eq (one_mul _))
      calc f U ^ 2 = f U * f U := sq (f U)
        _ ≤ ‖v‖ ^ 2 * f U := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2)
            (sq_nonneg _)
    have hint1 : ∫ U, f U ^ 2 ∂μG ≤ ‖v‖ ^ 2 * ∫ U, f U ∂μG := by
      rw [← integral_const_mul]
      exact integral_mono (hint_hat.congr (ae_of_all _ fun U ↦ (hf2_eq U).symm))
        (hf_int.const_mul _) hpt
    calc ∫ U, f U ^ 2 ∂μG
        ≤ ‖v‖ ^ 2 * ((1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * ‖v‖ ^ 2) :=
          hint1.trans (mul_le_mul_of_nonneg_left
            (integral_norm_sq_one_sub_whitenedProj_le hμ hμA hAL hkd v) (sq_nonneg ‖v‖))
      _ = a ^ 2 * ‖v‖ ^ 4 := by
          dsimp only [a]; rw [Real.sq_sqrt (one_sub_div_condNumber_nonneg hμ hμL hkd)]; ring
  have hbound_b : ∫ U, f U ^ 2 ∂μG ≤ b ^ 2 * ‖v‖ ^ 4 := by
    let g : Matrix (Fin d) (Fin k) ℝ → ℝ := fun U ↦ ‖clm (1 - P_U U) v‖ ^ 2
    let ρ : ℝ := rhoWielandt L μ
    let q : ℝ := ((d - k : ℕ) : ℝ) * (((d - k : ℕ) : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) + 2))
    have hρ_nn : 0 ≤ ρ := rhoWielandt_nonneg hμ hμL; have hq_nn : 0 ≤ q := by positivity
    obtain ⟨hg2_int_raw, hg2_val⟩ := integral_norm_pow_four_one_sub_proj_eq hkd v
    have hg2_eq (U : Matrix (Fin d) (Fin k) ℝ) : g U ^ 2 = ‖clm (1 - P_U U) v‖ ^ 4 := by
      dsimp only [g]; ring
    have hg2_int : Integrable (fun U ↦ g U ^ 2) μG :=
      hg2_int_raw.congr (ae_of_all _ fun U ↦ (hg2_eq U).symm)
    have hg_int : Integrable g μG := integrable_norm_one_sub_proj_pow measurable_proj
      opNorm_toEuclideanCLM_one_sub_proj_le_one_all v 2
    have hg2_int_val : ∫ U, g U ^ 2 ∂μG = q * ‖v‖ ^ 4 := by simp_rw [hg2_eq]; exact hg2_val
    let mg : ℝ := ∫ U, g U ∂μG
    have hmg_le : mg ≤ √q * ‖v‖ ^ 2 := by
      have hvar_nn : 0 ≤ ∫ U, (g U ^ 2 + (-2 * mg) * g U + mg ^ 2) ∂μG :=
        integral_nonneg fun U ↦ by
          rw [show g U ^ 2 + (-2 * mg) * g U + mg ^ 2 = (g U - mg) ^ 2 by ring]; exact sq_nonneg _
      rw [(integral_quad_combo hg_int hg2_int (-2 * mg) (mg ^ 2)).2, hg2_int_val] at hvar_nn
      have hsq : mg ^ 2 ≤ (√q * ‖v‖ ^ 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hq_nn, ← pow_mul]; change mg ^ 2 ≤ q * ‖v‖ ^ 4
        linarith [show -2 * mg * ∫ ω, g ω ∂μG = -2 * mg ^ 2 from by change -2 * mg * mg = _; ring]
      exact (sq_le_sq₀ (integral_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg q) (sq_nonneg ‖v‖))).mp hsq
    have hae : ∀ᵐ U ∂μG, f U ^ 2 ≤ g U ^ 2 + (2 * ρ * ‖v‖ ^ 2) * g U + ρ ^ 2 * ‖v‖ ^ 4 := by
      filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
      have hf_le : f U ≤ g U + ρ * ‖v‖ ^ 2 := by
        have h := (abs_le.mp (abs_norm_sq_one_sub_whitenedProj_sub_proj_le hμ hμL hμA hAL hU v)).2
        dsimp only [f, g, ρ, P_hat, P_U, S_A]; linarith
      calc f U ^ 2 ≤ (g U + ρ * ‖v‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hf_le 2
        _ = g U ^ 2 + (2 * ρ * ‖v‖ ^ 2) * g U + ρ ^ 2 * ‖v‖ ^ 4 := by ring
    obtain ⟨hint_rhs, hval_rhs⟩ :=
      integral_quad_combo hg_int hg2_int (2 * ρ * ‖v‖ ^ 2) (ρ ^ 2 * ‖v‖ ^ 4)
    have hmono := (integral_mono_ae
      (hint_hat.congr (ae_of_all _ fun U ↦ (hf2_eq U).symm)) hint_rhs hae).trans_eq hval_rhs
    rw [hg2_int_val] at hmono
    have hcross_le : (2 * ρ * ‖v‖ ^ 2) * mg ≤ (2 * ρ * ‖v‖ ^ 2) * (√q * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hmg_le (by positivity)
    calc ∫ U, f U ^ 2 ∂μG
        ≤ q * ‖v‖ ^ 4 + (2 * ρ * ‖v‖ ^ 2) * (√q * ‖v‖ ^ 2) + ρ ^ 2 * ‖v‖ ^ 4 := by
          change _ ≤ q * ‖v‖ ^ 4 + (2 * ρ * ‖v‖ ^ 2) * mg + ρ ^ 2 * ‖v‖ ^ 4 at hmono; linarith
      _ = (√q + ρ) ^ 2 * ‖v‖ ^ 4 := by ring_nf; rw [Real.sq_sqrt hq_nn]; ring
      _ = b ^ 2 * ‖v‖ ^ 4 := rfl
  rw [show ∫ U, ‖clm (1 - P_hat U) v‖ ^ 4 ∂μG = ∫ U, f U ^ 2 ∂μG from
    integral_congr_ae (ae_of_all _ fun U ↦ (hf2_eq U).symm), whitenedProjL2Coeff_def]
  change ∫ U, f U ^ 2 ∂μG ≤ (min a b) ^ 2 * ‖v‖ ^ 4
  rcases le_total a b with hab | hba
  · rwa [min_eq_left hab]
  · rwa [min_eq_right hba]

end GaussianFourthMoment


end Papers.arxiv_2303_16188
