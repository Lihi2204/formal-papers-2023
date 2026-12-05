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

public import Papers.arxiv_2303_16188.ProjectorGeometry

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Matrix `L²` Second-Moment and Vector Cauchy–Schwarz Bounds for Block BFGS/DFP

This module establishes the matrix `L²` second-moment contraction bounds for `bfgsMeasure` and the
first- and second-moment bounds on `‖(I_d - A^{1/2} G_+^{-1} A^{1/2}) v‖_2` for randomized block
BFGS and randomized block DFP updates, building on the Wielandt projector geometry and Gaussian
fourth-moment identities in `Papers.arxiv_2303_16188.ProjectorGeometry`, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2303_16188.integrable_bfgsMeasure_sq_blockBFGSUpdate`,
  `Papers.arxiv_2303_16188.integral_bfgsMeasure_blockBFGSUpdate_sq_le`,
  `Papers.arxiv_2303_16188.integrable_bfgsMeasure_sq_blockDFPUpdate`,
  `Papers.arxiv_2303_16188.integral_bfgsMeasure_blockDFPUpdate_sq_le`:
  second-moment contraction $\mathbb{E}[\sigma_A(G_+)^2] \le \gamma_{d,k}(L, \mu)^2 \sigma_A(G)^2$.
- `Papers.arxiv_2303_16188.integral_one_sub_whitenedInverse_mulVec_norm_blockBFGSUpdate_le`,
  `Papers.arxiv_2303_16188.integral_one_sub_whitenedInverse_mulVec_norm_blockDFPUpdate_le`:
  first- and second-moment bounds on $\|(I_d - A^{1/2} G_+^{-1} A^{1/2}) v\|_2$.

## Source correspondence

- Section 5 & Appendix E (`main.tex`, lines 995–1140, 1561–1653):
  second-moment and whitened-inverse vector bounds supporting Theorem 5.3
  and Theorem 5.5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped BigOperators MatrixOrder ENNReal NNReal

namespace Papers.arxiv_2303_16188

/-! ### 4. Matrix `L^2` Second-Moment Bounds and Vector Cauchy–Schwarz Bounds -/

section SecondMomentBounds

private lemma posDef_of_posDef_le {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hXY : X ≤ Y) : Y.PosDef := by
  simpa only [add_sub_cancel] using hX.add_posSemidef (Matrix.le_iff.mp hXY)

private lemma measurable_bfgsMeasure_right {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {F : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ} (hF : Measurable F) :
    Measurable (fun U ↦ bfgsMeasure A (F U)) := by
  have hsub : Measurable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ F U - A) :=
    ((continuous_id (X := Matrix (Fin d) (Fin d) ℝ)).sub continuous_const).measurable.comp hF
  have hm := TauCeti.measurable_matrix_mul.comp ((measurable_const (a := A⁻¹)).prodMk hsub)
  simp only [bfgsMeasure_def, Matrix.trace, Matrix.diag_apply]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (Matrix.measurable_apply (i := i) (j := i)).comp hm

private lemma measurable_whitenedInv {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {F : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ} (hF : Measurable F) :
    Measurable (fun U ↦ CFC.sqrt A * (F U)⁻¹ * CFC.sqrt A) :=
  TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_mul.comp
    ((measurable_const (a := CFC.sqrt A)).prodMk
      (TauCeti.measurable_matrix_inv.comp hF))).prodMk (measurable_const (a := CFC.sqrt A)))

private lemma integrable_mul_of_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  refine ((hf2.add hg2).div_const 2).mono' (hf.mul hg).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
  constructor <;> nlinarith [sq_nonneg (f ω - g ω), sq_nonneg (f ω + g ω)]

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Z : Ω → ℝ}
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) μ) (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (hXZ : Integrable (fun ω ↦ X ω * Z ω) μ) :
    ∫ ω, X ω * Z ω ∂μ ≤ √(∫ ω, X ω ^ 2 ∂μ) * √(∫ ω, Z ω ^ 2 ∂μ) := by
  let EX2 := ∫ ω, X ω ^ 2 ∂μ; let EZ2 := ∫ ω, Z ω ^ 2 ∂μ
  have hEX2_nn : 0 ≤ EX2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hEZ2_nn : 0 ≤ EZ2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hzero {A B : Ω → ℝ} (hA2 : Integrable (fun ω ↦ A ω ^ 2) μ)
      (hA0 : ∫ ω, A ω ^ 2 ∂μ = 0) (hAB : ∫ ω, A ω * B ω ∂μ = ∫ ω, X ω * Z ω ∂μ) :
      ∫ ω, X ω * Z ω ∂μ ≤ √EX2 * √EZ2 := by
    have hae : (fun ω ↦ A ω * B ω) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hA2).mp hA0]
        with ω hω; rw [sq_eq_zero_iff.mp hω, zero_mul]
    rw [← hAB, integral_congr_ae hae, integral_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_cases hEX0 : EX2 = 0
  · exact hzero hX2 hEX0 rfl
  · by_cases hEZ0 : EZ2 = 0
    · exact hzero hZ2 hEZ0 (integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _))
    · have hprod_pos : 0 < √EX2 * √EZ2 :=
        mul_pos (Real.sqrt_pos.mpr (lt_of_le_of_ne hEX2_nn (Ne.symm hEX0)))
          (Real.sqrt_pos.mpr (lt_of_le_of_ne hEZ2_nn (Ne.symm hEZ0)))
      have hsq_nn : 0 ≤ ∫ ω, (√EZ2 * X ω - √EX2 * Z ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun ω ↦ (√EZ2 * X ω - √EX2 * Z ω) ^ 2) =
          fun ω ↦ EZ2 * X ω ^ 2 - 2 * (√EX2 * √EZ2) * (X ω * Z ω) + EX2 * Z ω ^ 2 := by
        funext ω; ring_nf; rw [Real.sq_sqrt hEZ2_nn, Real.sq_sqrt hEX2_nn]; ring
      rw [hexp, integral_add (f := fun ω ↦ EZ2 * X ω ^ 2 - 2 * (√EX2 * √EZ2) * (X ω * Z ω))
          (g := fun ω ↦ EX2 * Z ω ^ 2) ((hX2.const_mul EZ2).sub (hXZ.const_mul _))
          (hZ2.const_mul EX2),
        integral_sub (f := fun ω ↦ EZ2 * X ω ^ 2) (g := fun ω ↦ 2 * (√EX2 * √EZ2) * (X ω * Z ω))
          (hX2.const_mul EZ2) (hXZ.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul] at hsq_nn
      change 0 ≤ EZ2 * EX2 - 2 * (√EX2 * √EZ2) * (∫ ω, X ω * Z ω ∂μ) + EX2 * EZ2 at hsq_nn
      have hEXZ_eq : EX2 * EZ2 = (√EX2 * √EZ2) * (√EX2 * √EZ2) := by
        calc EX2 * EZ2 = √EX2 ^ 2 * √EZ2 ^ 2 := by rw [Real.sq_sqrt hEX2_nn, Real.sq_sqrt hEZ2_nn]
          _ = (√EX2 * √EZ2) * (√EX2 * √EZ2) := by ring
      nlinarith

private lemma posSemidef_whitened_diff {d : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hAG : A ≤ G) :
    let S_A := CFC.sqrt A; let R_hat := S_A⁻¹ * (G - A) * S_A⁻¹
    R_hat.PosSemidef ∧ R_hat.trace = bfgsMeasure A G := by
  set S_A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
  set R_hat : Matrix (Fin d) (Fin d) ℝ := S_A⁻¹ * (G - A) * S_A⁻¹
  have hSAinv_symm : (S_A⁻¹)ᵀ = S_A⁻¹ := by
    rw [transpose_nonsing_inv, (posDef_cfc_sqrt_real hA).isHermitian.isSymm.eq]
  have hR_psd : R_hat.PosSemidef := by
    simpa only [R_hat, conjTranspose_eq_transpose_of_trivial, hSAinv_symm] using
      (Matrix.le_iff.mp hAG).conjTranspose_mul_mul_same S_A⁻¹
  have hAinv : A⁻¹ = S_A⁻¹ * S_A⁻¹ := by
    rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, Matrix.mul_inv_rev]
  exact ⟨hR_psd, by
    rw [trace_mul_comm (S_A⁻¹ * (G - A)) S_A⁻¹, ← Matrix.mul_assoc, ← hAinv, bfgsMeasure_def]⟩

private lemma trace_symm_mul_herm_mul_symm {d : ℕ} {M R : Matrix (Fin d) (Fin d) ℝ}
    (hM : Mᵀ = M) (hR : R.IsHermitian) :
    (M * R * M).trace =
      ∑ i : Fin d, hR.eigenvalues i *
        ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M (hR.eigenvectorBasis i)‖ ^ 2 := by
  let Q : Matrix (Fin d) (Fin d) ℝ := hR.eigenvectorUnitary; let lam := hR.eigenvalues
  have hspec : R = Q * diagonal lam * Qᵀ := by
    simpa only [Q, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hR.spectral_theorem
  calc (M * R * M).trace = (M * (Q * diagonal lam * Qᵀ) * M).trace := by rw [hspec]
    _ = ((Qᵀ * M) * (M * Q) * diagonal lam).trace := by
        rw [show M * (Q * diagonal lam * Qᵀ) * M = ((M * Q) * diagonal lam) * (Qᵀ * M) by
          simp only [Matrix.mul_assoc], trace_mul_comm _ (Qᵀ * M), ← Matrix.mul_assoc]
    _ = ∑ i : Fin d, ((Qᵀ * M) * (M * Q)) i i * lam i := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    _ = ∑ i : Fin d, lam i *
          ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M (hR.eigenvectorBasis i)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm, EuclideanSpace.norm_sq_eq]; congr 1; rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hMQ : (M * Q) k i =
            (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M (hR.eigenvectorBasis i)).ofLp k := by
          simp only [Q, Matrix.mul_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
            toEuclideanCLM_apply, toLpLin_apply, mulVec, dotProduct]
        have hQtM : (Qᵀ * M) i k =
            (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M (hR.eigenvectorBasis i)).ofLp k := by
          simp only [Q, Matrix.mul_apply, transpose_apply,
            Matrix.IsHermitian.eigenvectorUnitary_apply, toEuclideanCLM_apply, toLpLin_apply,
            mulVec, dotProduct]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hMkl : M l k = M k l := (congrFun (congrFun hM l) k).symm
          rw [hMkl, mul_comm]
        rw [hQtM, hMQ, Real.norm_eq_abs, sq_abs, sq]

private lemma integrable_bfgsMeasure_sq_of_bound {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hkd : k ≤ d)
    (hmeas : Measurable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ upd G A U))
    (hle : ∀ U : Matrix (Fin d) (Fin k) ℝ, IsUnit (Uᵀ * U) →
      A ≤ upd G A U ∧ bfgsMeasure A (upd G A U) ≤ bfgsMeasure A G) :
    Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ bfgsMeasure A (upd G A U) ^ 2)
      (stdGaussianMatrix d k) := by
  refine (integrable_const (bfgsMeasure A G ^ 2)).mono'
    ((measurable_bfgsMeasure_right A hmeas).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (bfgsMeasure_nonneg_of_le hA (hle U hU).1) (hle U hU).2 2

private lemma integral_quad_trace_whitenedProj_sq_le {d k : ℕ}
    {G A : Matrix (Fin d) (Fin d) ℝ} {L μ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hAG : A ≤ G) (hkd : k ≤ d) :
    let S_A := CFC.sqrt A
    let P_hat : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun U ↦ (S_A * U) * ((S_A * U)ᵀ * (S_A * U))⁻¹ * (S_A * U)ᵀ
    let R_hat := S_A⁻¹ * (G - A) * S_A⁻¹
    Integrable (fun U ↦ ((1 - P_hat U) * R_hat * (1 - P_hat U)).trace ^ 2)
      (stdGaussianMatrix d k) ∧
    ∫ U, ((1 - P_hat U) * R_hat * (1 - P_hat U)).trace ^ 2 ∂(stdGaussianMatrix d k) ≤
      whitenedProjL2Coeff d k L μ ^ 2 * bfgsMeasure A G ^ 2 := by
  dsimp only; let μG := stdGaussianMatrix d k
  have hA : A.PosDef := posDef_of_posDef_le (Matrix.PosDef.one.smul hμ) hμA
  set S_A := CFC.sqrt A; set R_hat := S_A⁻¹ * (G - A) * S_A⁻¹
  set P_hat : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun U ↦ (S_A * U) * ((S_A * U)ᵀ * (S_A * U))⁻¹ * (S_A * U)ᵀ
  obtain ⟨hR_psd, hR_tr⟩ := posSemidef_whitened_diff hA hAG
  have hR_herm := hR_psd.isHermitian
  let e := hR_herm.eigenvectorBasis; let lam := hR_herm.eigenvalues
  have hlam_nn (i : Fin d) : 0 ≤ lam i := hR_psd.eigenvalues_nonneg i
  have hsum_lam : ∑ i : Fin d, lam i = bfgsMeasure A G := by
    rw [← hR_tr, hR_herm.trace_eq_sum_eigenvalues]; simp [lam]
  let f : Fin d → Matrix (Fin d) (Fin k) ℝ → ℝ :=
    fun i U ↦ ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P_hat U) (e i)‖ ^ 2
  let γ := whitenedProjL2Coeff d k L μ
  have hfi_meas (i : Fin d) : Measurable (f i) :=
    measurable_norm_one_sub_proj_pow (measurable_whitenedProj A) (e i) 2
  have hf2 (i : Fin d) : Integrable (fun U ↦ f i U ^ 2) μG ∧ ∫ U, f i U ^ 2 ∂μG ≤ γ ^ 2 := by
    obtain ⟨hint, hle⟩ := integral_norm_pow_four_one_sub_whitenedProj_le hμ hμL hμA hAL hkd (e i)
    have heq (U : Matrix (Fin d) (Fin k) ℝ) :
        f i U ^ 2 = ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P_hat U) (e i)‖ ^ 4 := by
      dsimp only [f]; ring
    rw [e.orthonormal.1 i, one_pow, mul_one] at hle
    exact ⟨hint.congr (ae_of_all _ fun U ↦ (heq U).symm),
      (integral_congr_ae (ae_of_all _ fun U ↦ heq U)).trans_le hle⟩
  have hfij (i j : Fin d) : Integrable (fun U ↦ f i U * f j U) μG ∧
      ∫ U, f i U * f j U ∂μG ≤ γ ^ 2 := by
    have hint := integrable_mul_of_sq (hfi_meas i) (hfi_meas j) (hf2 i).1 (hf2 j).1
    have havg : Integrable (fun U ↦ (f i U ^ 2 + f j U ^ 2) / 2) μG :=
      ((hf2 i).1.add (hf2 j).1).div_const 2
    refine ⟨hint, (integral_mono hint havg fun U ↦
      by nlinarith [sq_nonneg (f i U - f j U)]).trans ?_⟩
    rw [integral_div, integral_add (hf2 i).1 (hf2 j).1]; linarith [(hf2 i).2, (hf2 j).2]
  have htr_sq (U : Matrix (Fin d) (Fin k) ℝ) :
      ((1 - P_hat U) * R_hat * (1 - P_hat U)).trace ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, (lam i * lam j) * (f i U * f j U) := by
    rw [trace_symm_mul_herm_mul_symm (isHermitian_one.sub (isHermitian_proj (S_A * U))).isSymm.eq
      hR_herm, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f, lam, e]; ring
  have hint_tr : Integrable (fun U ↦ ((1 - P_hat U) * R_hat * (1 - P_hat U)).trace ^ 2) μG := by
    simp_rw [htr_sq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hfij i j).1.const_mul (lam i * lam j)
  refine ⟨hint_tr, ?_⟩
  calc ∫ U, ((1 - P_hat U) * R_hat * (1 - P_hat U)).trace ^ 2 ∂μG
      = ∑ i : Fin d, ∑ j : Fin d, (lam i * lam j) * ∫ U, f i U * f j U ∂μG := by
        simp_rw [htr_sq]
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ (hfij i j).1.const_mul (lam i * lam j)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j _ ↦ (hfij i j).1.const_mul (lam i * lam j)]
        exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, (lam i * lam j) * γ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hfij i j).2 (mul_nonneg (hlam_nn i) (hlam_nn j))
    _ = γ ^ 2 * (∑ i : Fin d, lam i) ^ 2 := by
        rw [sq (∑ i, lam i), Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = γ ^ 2 * bfgsMeasure A G ^ 2 := by rw [hsum_lam]

private lemma quad_trace_whitenedProj_le_bfgsMeasure {d k : ℕ}
    {G A : Matrix (Fin d) (Fin d) ℝ} {U : Matrix (Fin d) (Fin k) ℝ}
    (hA : A.PosDef) (hAG : A ≤ G) (hU : IsUnit (Uᵀ * U)) :
    let S_A := CFC.sqrt A; let U_hat := S_A * U
    let P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ; let R_hat := S_A⁻¹ * (G - A) * S_A⁻¹
    ((1 - P_hat) * R_hat * (1 - P_hat)).trace ≤ bfgsMeasure A G := by
  dsimp only; set S_A := CFC.sqrt A; set U_hat := S_A * U
  set P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ; set R_hat := S_A⁻¹ * (G - A) * S_A⁻¹
  obtain ⟨hR_psd, _⟩ := posSemidef_whitened_diff hA hAG
  have hP_psd : P_hat.PosSemidef := by
    rw [show P_hat = P_hatᴴ * P_hat by
      rw [conjTranspose_eq_transpose_of_trivial, (isHermitian_proj U_hat).isSymm.eq,
        proj_mul_self_of_isUnit (isUnit_whitened_gram hA hU)]]
    exact Matrix.posSemidef_conjTranspose_mul_self P_hat
  have hPR_nn : 0 ≤ (P_hat * R_hat).trace := by
    rw [trace_mul_comm P_hat R_hat, ← hP_psd.trace_sqrt_mul_mul_sqrt R_hat]
    have hS_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P_hat)).isHermitian
    simpa only [hS_herm.eq] using (hR_psd.conjTranspose_mul_mul_same (CFC.sqrt P_hat)).trace_nonneg
  have hquad := (bfgsMeasure_blockDFPUpdate_eq G hA hU).2
  have hdiff := (bfgsMeasure_blockDFPUpdate_eq G hA hU).1
  change bfgsMeasure A (blockDFPUpdate G A U) = ((1 - P_hat) * R_hat * (1 - P_hat)).trace at hquad
  change bfgsMeasure A (blockDFPUpdate G A U) = bfgsMeasure A G - (P_hat * R_hat).trace at hdiff
  linarith

private lemma integral_bfgsMeasure_sq_le_of_trace_bound {d k : ℕ}
    {G A : Matrix (Fin d) (Fin d) ℝ} {L μ : ℝ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hAG : A ≤ G) (hkd : k ≤ d)
    (hint : Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ bfgsMeasure A (upd G A U) ^ 2)
      (stdGaussianMatrix d k))
    (hupd_le : ∀ U : Matrix (Fin d) (Fin k) ℝ, IsUnit (Uᵀ * U) → A ≤ upd G A U)
    (hupd_tr : ∀ U : Matrix (Fin d) (Fin k) ℝ, IsUnit (Uᵀ * U) →
      let S_A := CFC.sqrt A; let U_hat := S_A * U
      let P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ; let R_hat := S_A⁻¹ * (G - A) * S_A⁻¹
      bfgsMeasure A (upd G A U) ≤ ((1 - P_hat) * R_hat * (1 - P_hat)).trace) :
    ∫ U : Matrix (Fin d) (Fin k) ℝ, bfgsMeasure A (upd G A U) ^ 2 ∂(stdGaussianMatrix d k) ≤
      whitenedProjL2Coeff d k L μ ^ 2 * bfgsMeasure A G ^ 2 := by
  have hA : A.PosDef := posDef_of_posDef_le (Matrix.PosDef.one.smul hμ) hμA
  obtain ⟨hint_tr, htr_le⟩ := integral_quad_trace_whitenedProj_sq_le hμ hμL hμA hAL hAG hkd
  refine (integral_mono_ae hint hint_tr ?_).trans htr_le
  filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
  exact pow_le_pow_left₀ (bfgsMeasure_nonneg_of_le hA (hupd_le U hU)) (hupd_tr U hU) 2

/-- Bochner integrability of `U ↦ bfgsMeasure A (blockBFGSUpdate G A U) ^ 2` under
`stdGaussianMatrix d k`. -/
theorem integrable_bfgsMeasure_sq_blockBFGSUpdate {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hAG : A ≤ G) (hkd : k ≤ d) :
    Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ bfgsMeasure A (blockBFGSUpdate G A U) ^ 2)
      (stdGaussianMatrix d k) :=
  integrable_bfgsMeasure_sq_of_bound hA hkd (measurable_blockBFGSUpdate_right (k := k) G A)
    fun _ hU ↦ ⟨le_blockBFGSUpdate hA hAG hU,
      ((bfgsMeasure_blockBFGSUpdate_le hA hAG hU).1.trans_eq
        (bfgsMeasure_blockBFGSUpdate_le hA hAG hU).2).trans
        (quad_trace_whitenedProj_le_bfgsMeasure hA hAG hU)⟩

/-- Matrix `L^2` second-moment contraction for `blockBFGSUpdate`:
`𝔼[σ_A(G_+)^2] ≤ γ_{d,k}(L, μ)^2 σ_A(G)^2`. -/
theorem integral_bfgsMeasure_blockBFGSUpdate_sq_le {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hAG : A ≤ G) (hkd : k ≤ d) :
    ∫ U : Matrix (Fin d) (Fin k) ℝ, bfgsMeasure A (blockBFGSUpdate G A U) ^ 2
      ∂(stdGaussianMatrix d k) ≤
      whitenedProjL2Coeff d k L μ ^ 2 * bfgsMeasure A G ^ 2 := by
  have hA : A.PosDef := posDef_of_posDef_le (Matrix.PosDef.one.smul hμ) hμA
  exact integral_bfgsMeasure_sq_le_of_trace_bound hμ hμL hμA hAL hAG hkd
    (integrable_bfgsMeasure_sq_blockBFGSUpdate hA hAG hkd)
    (fun _ hU ↦ le_blockBFGSUpdate hA hAG hU)
    (fun _ hU ↦ (bfgsMeasure_blockBFGSUpdate_le hA hAG hU).1.trans_eq
      (bfgsMeasure_blockBFGSUpdate_le hA hAG hU).2)

/-- Bochner integrability of `U ↦ bfgsMeasure A (blockDFPUpdate G A U) ^ 2` under
`stdGaussianMatrix d k`. -/
theorem integrable_bfgsMeasure_sq_blockDFPUpdate {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hAG : A ≤ G) (hkd : k ≤ d) :
    Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ bfgsMeasure A (blockDFPUpdate G A U) ^ 2)
      (stdGaussianMatrix d k) :=
  integrable_bfgsMeasure_sq_of_bound hA hkd (measurable_blockDFPUpdate_right (k := k) G A)
    fun U hU ↦ ⟨le_blockDFPUpdate hA.isHermitian hAG U,
      (le_of_eq (bfgsMeasure_blockDFPUpdate_eq G hA hU).2).trans
        (quad_trace_whitenedProj_le_bfgsMeasure hA hAG hU)⟩

/-- Matrix `L^2` second-moment contraction for `blockDFPUpdate`:
`𝔼[σ_A(G_+)^2] ≤ γ_{d,k}(L, μ)^2 σ_A(G)^2`. -/
theorem integral_bfgsMeasure_blockDFPUpdate_sq_le {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hAG : A ≤ G) (hkd : k ≤ d) :
    ∫ U : Matrix (Fin d) (Fin k) ℝ, bfgsMeasure A (blockDFPUpdate G A U) ^ 2
      ∂(stdGaussianMatrix d k) ≤
      whitenedProjL2Coeff d k L μ ^ 2 * bfgsMeasure A G ^ 2 := by
  have hA : A.PosDef := posDef_of_posDef_le (Matrix.PosDef.one.smul hμ) hμA
  exact integral_bfgsMeasure_sq_le_of_trace_bound hμ hμL hμA hAL hAG hkd
    (integrable_bfgsMeasure_sq_blockDFPUpdate hA hAG hkd)
    (fun U _ ↦ le_blockDFPUpdate hA.isHermitian hAG U)
    (fun _ hU ↦ le_of_eq (bfgsMeasure_blockDFPUpdate_eq G hA hU).2)

private lemma opNorm_one_sub_whitenedInv_bounds {d k : ℕ}
    {A Gp : Matrix (Fin d) (Fin d) ℝ} {U : Matrix (Fin d) (Fin k) ℝ}
    (hA : A.PosDef) (hAGp : A ≤ Gp) (hGpU : Gp * U = A * U) :
    let S_A := CFC.sqrt A; let W := S_A * Gp⁻¹ * S_A; let U_hat := S_A * U
    let P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - W)‖ ≤ 1 ∧
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - W)‖ ≤ bfgsMeasure A Gp ∧
    (1 - W) * (1 - P_hat) = 1 - W := by
  dsimp only; set S_A := CFC.sqrt A; set W := S_A * Gp⁻¹ * S_A; set U_hat := S_A * U
  set P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ
  have hSA_det := (Matrix.isUnit_iff_isUnit_det S_A).mp (posDef_cfc_sqrt_real hA).isUnit
  have hSS := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hGp_det := (Matrix.isUnit_iff_isUnit_det Gp).mp (posDef_of_posDef_le hA hAGp).isUnit
  let R := S_A⁻¹ * (Gp - A) * S_A⁻¹
  obtain ⟨hR_psd, hR_tr⟩ := posSemidef_whitened_diff hA hAGp
  have hR_herm := hR_psd.isHermitian
  have h1R : 1 + R = S_A⁻¹ * Gp * S_A⁻¹ := by
    have hSAinvA : S_A⁻¹ * A * S_A⁻¹ = 1 := by
      rw [← hSS, ← Matrix.mul_assoc S_A⁻¹ S_A S_A, nonsing_inv_mul S_A hSA_det,
        Matrix.one_mul, mul_nonsing_inv S_A hSA_det]
    dsimp only [R]; rw [Matrix.mul_sub, Matrix.sub_mul, hSAinvA, add_sub_cancel]
  have hW1R : W * (1 + R) = 1 := by
    rw [h1R]; simp only [W, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S_A S_A⁻¹, mul_nonsing_inv S_A hSA_det, Matrix.one_mul,
      ← Matrix.mul_assoc Gp⁻¹ Gp, nonsing_inv_mul Gp hGp_det, Matrix.one_mul,
      mul_nonsing_inv S_A hSA_det]
  let e := hR_herm.eigenvectorBasis; let lam := hR_herm.eigenvalues
  have hlam_nn (j : Fin d) : 0 ≤ lam j := hR_psd.eigenvalues_nonneg j
  have heig (j : Fin d) : (1 - W) *ᵥ (e j).ofLp = (lam j / (1 + lam j)) • (e j).ofLp := by
    have h1mW_eq : 1 - W = W * R := by
      rw [← hW1R, Matrix.mul_add, Matrix.mul_one, add_sub_cancel_left]
    have h1R_eig : (1 + R) *ᵥ (e j).ofLp = (1 + lam j) • (e j).ofLp := by
      rw [add_mulVec, one_mulVec, hR_herm.mulVec_eigenvectorBasis j, add_smul, one_smul]
    have hW_eig : W *ᵥ (e j).ofLp = (1 / (1 + lam j)) • (e j).ofLp := by
      have h1 : W *ᵥ ((1 + R) *ᵥ (e j).ofLp) = (e j).ofLp := by rw [mulVec_mulVec, hW1R, one_mulVec]
      rw [h1R_eig, mulVec_smul] at h1
      have hpos : (1 + lam j) ≠ 0 := by linarith [hlam_nn j]
      calc W *ᵥ (e j).ofLp = (1 / (1 + lam j)) • ((1 + lam j) • W *ᵥ (e j).ofLp) := by
            rw [smul_smul, one_div_mul_cancel hpos, one_smul]
        _ = (1 / (1 + lam j)) • (e j).ofLp := by rw [h1]
    rw [h1mW_eq, ← mulVec_mulVec, hR_herm.mulVec_eigenvectorBasis j, mulVec_smul, hW_eig,
      smul_smul, mul_one_div]
  have hsum_lam : ∑ i : Fin d, lam i = bfgsMeasure A Gp := by
    rw [← hR_tr, hR_herm.trace_eq_sum_eigenvalues]; simp [lam]
  refine ⟨opNorm_le_of_orthonormalBasis e (w := fun j ↦ lam j / (1 + lam j)) zero_le_one heig
      fun j ↦ ?_,
    opNorm_le_of_orthonormalBasis e (w := fun j ↦ lam j / (1 + lam j))
      (bfgsMeasure_nonneg_of_le hA hAGp) heig fun j ↦ ?_, ?_⟩
  · rw [abs_of_nonneg (div_nonneg (hlam_nn j) (by linarith [hlam_nn j]))]
    exact (div_le_one (by linarith [hlam_nn j])).mpr (by linarith)
  · rw [abs_of_nonneg (div_nonneg (hlam_nn j) (by linarith [hlam_nn j])), ← hsum_lam]
    exact (div_le_self (hlam_nn j) (by linarith [hlam_nn j])).trans
      (Finset.single_le_sum (fun i _ ↦ hlam_nn i) (Finset.mem_univ j))
  · have hWU : W * U_hat = U_hat := by
      simp only [W, U_hat, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S_A S_A U, hSS, ← hGpU, ← Matrix.mul_assoc Gp⁻¹ Gp,
        nonsing_inv_mul Gp hGp_det, Matrix.one_mul]
    have h1WP : (1 - W) * P_hat = 0 := by
      have h1 : (1 - W) * U_hat = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hWU, sub_self]
      dsimp only [P_hat]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.zero_mul,
        Matrix.zero_mul]
    rw [Matrix.mul_sub, Matrix.mul_one, h1WP, sub_zero]

/-- Pointwise projector-dominance and `bfgsMeasure`-Lipschitz bounds on
`‖(1 - A^{1/2} G_+^{-1} A^{1/2}) v‖_2` whenever `A ≤ G_+` and `G_+ * U = A * U`. -/
theorem norm_one_sub_whitenedInv_le_proj {d k : ℕ}
    {A Gp : Matrix (Fin d) (Fin d) ℝ} {U : Matrix (Fin d) (Fin k) ℝ}
    (hA : A.PosDef) (hAGp : A ≤ Gp) (hGpU : Gp * U = A * U)
    (v : EuclideanSpace ℝ (Fin d)) :
    let S_A := CFC.sqrt A; let W := S_A * Gp⁻¹ * S_A; let U_hat := S_A * U
    let P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - W) v‖ ≤
      ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P_hat) v‖ ∧
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - W) v‖ ≤
      bfgsMeasure A Gp * ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P_hat) v‖ := by
  dsimp only; set S_A := CFC.sqrt A; set W := S_A * Gp⁻¹ * S_A; set U_hat := S_A * U
  set P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ
  obtain ⟨hW1, hWsig, hWproj⟩ := opNorm_one_sub_whitenedInv_bounds hA hAGp hGpU
  have hvec : toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - W) v =
      toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - W)
        (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - P_hat) v) := by
    rw [← toEuclideanCLM_mul_apply, hWproj]
  refine ⟨?_, ?_⟩
  · rw [hvec]; exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right hW1 (norm_nonneg _)).trans_eq (one_mul _))
  · rw [hvec]; exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hWsig (norm_nonneg _))

private lemma integral_one_sub_whitenedInv_sq_le_of {d k : ℕ}
    {G A : Matrix (Fin d) (Fin d) ℝ} {L μ : ℝ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hμ : 0 < μ) (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hkd : k ≤ d)
    (hupd_meas : Measurable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ upd G A U))
    (hupd_le : ∀ U : Matrix (Fin d) (Fin k) ℝ, IsUnit (Uᵀ * U) → A ≤ upd G A U)
    (hupd_mul : ∀ U : Matrix (Fin d) (Fin k) ℝ, IsUnit (Uᵀ * U) → upd G A U * U = A * U)
    (v : EuclideanSpace ℝ (Fin d)) :
    let S_A := CFC.sqrt A
    let W : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun U ↦ S_A * (upd G A U)⁻¹ * S_A
    Integrable (fun U ↦ ‖toEuclideanCLM (𝕜 := ℝ) (1 - W U) v‖ ^ 2) (stdGaussianMatrix d k) ∧
      ∫ U, ‖toEuclideanCLM (𝕜 := ℝ) (1 - W U) v‖ ^ 2 ∂(stdGaussianMatrix d k) ≤
        (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * ‖v‖ ^ 2 := by
  let μG := stdGaussianMatrix d k; let clm := toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  have hA : A.PosDef := posDef_of_posDef_le (Matrix.PosDef.one.smul hμ) hμA
  set S_A := CFC.sqrt A
  set W : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ := fun U ↦ S_A * (upd G A U)⁻¹ * S_A
  set P_hat : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun U ↦ (S_A * U) * ((S_A * U)ᵀ * (S_A * U))⁻¹ * (S_A * U)ᵀ
  have hZ2_int := integrable_norm_sq_one_sub_whitenedProj_stdGaussianMatrix hA hkd v
  have hae2 : ∀ᵐ U ∂μG, ‖clm (1 - W U) v‖ ^ 2 ≤ ‖clm (1 - P_hat U) v‖ ^ 2 := by
    filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_one_sub_whitenedInv_le_proj hA (hupd_le U hU) (hupd_mul U hU) v).1 2
  have hint2 : Integrable (fun U ↦ ‖clm (1 - W U) v‖ ^ 2) μG := by
    refine hZ2_int.mono' (measurable_norm_one_sub_proj_pow
      (measurable_whitenedInv A hupd_meas) v 2).aestronglyMeasurable ?_
    filter_upwards [hae2] with U hU; rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact ⟨hint2, (integral_mono_ae hint2 hZ2_int hae2).trans
    (integral_norm_sq_one_sub_whitenedProj_le hμ hμA hAL hkd v)⟩

private lemma integral_one_sub_whitenedInv_norm_le_of {d k : ℕ}
    {G A : Matrix (Fin d) (Fin d) ℝ} {L μ : ℝ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hAG : A ≤ G) (hkd : k ≤ d)
    (hupd_meas : Measurable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ upd G A U))
    (hupd_le : ∀ U : Matrix (Fin d) (Fin k) ℝ, IsUnit (Uᵀ * U) → A ≤ upd G A U)
    (hupd_mul : ∀ U : Matrix (Fin d) (Fin k) ℝ, IsUnit (Uᵀ * U) → upd G A U * U = A * U)
    (hupd_tr : ∀ U : Matrix (Fin d) (Fin k) ℝ, IsUnit (Uᵀ * U) →
      let S_A := CFC.sqrt A; let U_hat := S_A * U
      let P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ; let R_hat := S_A⁻¹ * (G - A) * S_A⁻¹
      bfgsMeasure A (upd G A U) ≤ ((1 - P_hat) * R_hat * (1 - P_hat)).trace)
    (v : EuclideanSpace ℝ (Fin d)) :
    let S_A := CFC.sqrt A
    let W : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun U ↦ S_A * (upd G A U)⁻¹ * S_A
    Integrable (fun U ↦ ‖toEuclideanCLM (𝕜 := ℝ) (1 - W U) v‖) (stdGaussianMatrix d k) ∧
      ∫ U, ‖toEuclideanCLM (𝕜 := ℝ) (1 - W U) v‖ ∂(stdGaussianMatrix d k) ≤
        √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * whitenedProjL2Coeff d k L μ *
          bfgsMeasure A G * ‖v‖ := by
  let μG := stdGaussianMatrix d k; let clm := toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  have hA : A.PosDef := posDef_of_posDef_le (Matrix.PosDef.one.smul hμ) hμA
  set S_A := CFC.sqrt A
  set W : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ := fun U ↦ S_A * (upd G A U)⁻¹ * S_A
  set P_hat : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun U ↦ (S_A * U) * ((S_A * U)ᵀ * (S_A * U))⁻¹ * (S_A * U)ᵀ
  set R_hat := S_A⁻¹ * (G - A) * S_A⁻¹
  let X : Matrix (Fin d) (Fin k) ℝ → ℝ := fun U ↦ bfgsMeasure A (upd G A U)
  let Z : Matrix (Fin d) (Fin k) ℝ → ℝ := fun U ↦ ‖clm (1 - P_hat U) v‖
  have hae : ∀ᵐ U ∂μG, ‖clm (1 - W U) v‖ ≤ ‖v‖ ∧ ‖clm (1 - W U) v‖ ≤ X U * Z U := by
    filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
    obtain ⟨h1, h2⟩ := norm_one_sub_whitenedInv_le_proj hA (hupd_le U hU) (hupd_mul U hU) v
    have hZ_le_v : Z U ≤ ‖v‖ := (ContinuousLinearMap.le_opNorm _ v).trans
      ((mul_le_mul_of_nonneg_right (opNorm_toEuclideanCLM_one_sub_whitenedProj_le_one hA hU)
        (norm_nonneg v)).trans_eq (one_mul _))
    exact ⟨h1.trans hZ_le_v, h2⟩
  have hint1 : Integrable (fun U ↦ ‖clm (1 - W U) v‖) μG := by
    have hmeas1 : Measurable (fun U ↦ ‖clm (1 - W U) v‖) := by
      simpa only [pow_one] using
        measurable_norm_one_sub_proj_pow (measurable_whitenedInv A hupd_meas) v 1
    refine (integrable_const ‖v‖).mono' hmeas1.aestronglyMeasurable ?_
    filter_upwards [hae] with U ⟨h1, _⟩; rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hZ2_int := integrable_norm_sq_one_sub_whitenedProj_stdGaussianMatrix hA hkd v
  have hZ2_le := integral_norm_sq_one_sub_whitenedProj_le hμ hμA hAL hkd v
  obtain ⟨hint_tr, htr_le⟩ := integral_quad_trace_whitenedProj_sq_le hμ hμL hμA hAL hAG hkd
  have hX_meas : Measurable X := measurable_bfgsMeasure_right A hupd_meas
  have hZ_meas : Measurable Z := by
    simpa only [pow_one] using measurable_norm_one_sub_proj_pow (measurable_whitenedProj A) v 1
  have hae_X2 : ∀ᵐ U ∂μG, X U ^ 2 ≤ ((1 - P_hat U) * R_hat * (1 - P_hat U)).trace ^ 2 := by
    filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
    exact pow_le_pow_left₀ (bfgsMeasure_nonneg_of_le hA (hupd_le U hU)) (hupd_tr U hU) 2
  have hX2_int : Integrable (fun U ↦ X U ^ 2) μG := by
    refine hint_tr.mono' (hX_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hae_X2] with U hU; rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hX2_le := (integral_mono_ae hX2_int hint_tr hae_X2).trans htr_le
  have hXZ_int := integrable_mul_of_sq hX_meas hZ_meas hX2_int hZ2_int
  have hsqrt_X : √(∫ U, X U ^ 2 ∂μG) ≤ whitenedProjL2Coeff d k L μ * bfgsMeasure A G :=
    (Real.sqrt_le_sqrt hX2_le).trans_eq
      (by rw [← mul_pow, Real.sqrt_sq (mul_nonneg (whitenedProjL2Coeff_nonneg d k hμ hμL)
        (bfgsMeasure_nonneg_of_le hA hAG))])
  have hsqrt_Z : √(∫ U, Z U ^ 2 ∂μG) ≤ √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * ‖v‖ :=
    (Real.sqrt_le_sqrt hZ2_le).trans_eq (by
      rw [Real.sqrt_mul (one_sub_div_condNumber_nonneg hμ hμL hkd), Real.sqrt_sq (norm_nonneg v)])
  refine ⟨hint1, ?_⟩
  calc ∫ U, ‖clm (1 - W U) v‖ ∂μG
      ≤ ∫ U, X U * Z U ∂μG := integral_mono_ae hint1 hXZ_int (hae.mono fun _ h ↦ h.2)
    _ ≤ √(∫ U, X U ^ 2 ∂μG) * √(∫ U, Z U ^ 2 ∂μG) :=
        integral_mul_le_sqrt_mul_sqrt hX2_int hZ2_int hXZ_int
    _ ≤ (whitenedProjL2Coeff d k L μ * bfgsMeasure A G) *
          (√(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * ‖v‖) :=
        mul_le_mul hsqrt_X hsqrt_Z (Real.sqrt_nonneg _)
          (mul_nonneg (whitenedProjL2Coeff_nonneg d k hμ hμL) (bfgsMeasure_nonneg_of_le hA hAG))
    _ = √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * whitenedProjL2Coeff d k L μ *
          bfgsMeasure A G * ‖v‖ := by ring

/-- First- and second-moment bounds on `‖(I_d - A^{1/2} G_+^{-1} A^{1/2}) v‖_2` for the block
BFGS update `G_+ = blockBFGSUpdate G A U`. -/
theorem integral_one_sub_whitenedInverse_mulVec_norm_blockBFGSUpdate_le {d k : ℕ}
    {G A : Matrix (Fin d) (Fin d) ℝ} {L μ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hAG : A ≤ G) (hkd : k ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) :
    let S_A := CFC.sqrt A
    let W : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun U ↦ S_A * (blockBFGSUpdate G A U)⁻¹ * S_A
    Integrable (fun U ↦ ‖toEuclideanCLM (𝕜 := ℝ) (1 - W U) v‖) (stdGaussianMatrix d k) ∧
      Integrable (fun U ↦ ‖toEuclideanCLM (𝕜 := ℝ) (1 - W U) v‖ ^ 2) (stdGaussianMatrix d k) ∧
      (∫ U, ‖toEuclideanCLM (𝕜 := ℝ) (1 - W U) v‖ ∂(stdGaussianMatrix d k) ≤
        √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * whitenedProjL2Coeff d k L μ *
          bfgsMeasure A G * ‖v‖) ∧
      (∫ U, ‖toEuclideanCLM (𝕜 := ℝ) (1 - W U) v‖ ^ 2 ∂(stdGaussianMatrix d k) ≤
        (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * ‖v‖ ^ 2) := by
  have hA : A.PosDef := posDef_of_posDef_le (Matrix.PosDef.one.smul hμ) hμA
  obtain ⟨h1, hb1⟩ := integral_one_sub_whitenedInv_norm_le_of hμ hμL hμA hAL hAG hkd
    (measurable_blockBFGSUpdate_right (k := k) G A) (fun _ hU ↦ le_blockBFGSUpdate hA hAG hU)
    (fun _ hU ↦ blockBFGSUpdate_mul_eq_of_posDef (posDef_of_posDef_le hA hAG) hA hU)
    (fun _ hU ↦ (bfgsMeasure_blockBFGSUpdate_le hA hAG hU).1.trans_eq
      (bfgsMeasure_blockBFGSUpdate_le hA hAG hU).2) v
  obtain ⟨h2, hb2⟩ := integral_one_sub_whitenedInv_sq_le_of hμ hμA hAL hkd
    (measurable_blockBFGSUpdate_right (k := k) G A) (fun _ hU ↦ le_blockBFGSUpdate hA hAG hU)
    (fun _ hU ↦ blockBFGSUpdate_mul_eq_of_posDef (posDef_of_posDef_le hA hAG) hA hU) v
  exact ⟨h1, h2, hb1, hb2⟩

/-- First- and second-moment bounds on `‖(I_d - A^{1/2} G_+^{-1} A^{1/2}) v‖_2` for the block
DFP update `G_+ = blockDFPUpdate G A U`. -/
theorem integral_one_sub_whitenedInverse_mulVec_norm_blockDFPUpdate_le {d k : ℕ}
    {G A : Matrix (Fin d) (Fin d) ℝ} {L μ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hAG : A ≤ G) (hkd : k ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) :
    let S_A := CFC.sqrt A
    let W : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun U ↦ S_A * (blockDFPUpdate G A U)⁻¹ * S_A
    Integrable (fun U ↦ ‖toEuclideanCLM (𝕜 := ℝ) (1 - W U) v‖) (stdGaussianMatrix d k) ∧
      Integrable (fun U ↦ ‖toEuclideanCLM (𝕜 := ℝ) (1 - W U) v‖ ^ 2) (stdGaussianMatrix d k) ∧
      (∫ U, ‖toEuclideanCLM (𝕜 := ℝ) (1 - W U) v‖ ∂(stdGaussianMatrix d k) ≤
        √(1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * whitenedProjL2Coeff d k L μ *
          bfgsMeasure A G * ‖v‖) ∧
      (∫ U, ‖toEuclideanCLM (𝕜 := ℝ) (1 - W U) v‖ ^ 2 ∂(stdGaussianMatrix d k) ≤
        (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * ‖v‖ ^ 2) := by
  have hA : A.PosDef := posDef_of_posDef_le (Matrix.PosDef.one.smul hμ) hμA
  obtain ⟨h1, hb1⟩ := integral_one_sub_whitenedInv_norm_le_of hμ hμL hμA hAL hAG hkd
    (measurable_blockDFPUpdate_right (k := k) G A)
    (fun U _ ↦ le_blockDFPUpdate hA.isHermitian hAG U)
    (fun _ hU ↦ blockDFPUpdate_mul_eq_of_posDef G hA hU)
    (fun _ hU ↦ le_of_eq (bfgsMeasure_blockDFPUpdate_eq G hA hU).2) v
  obtain ⟨h2, hb2⟩ := integral_one_sub_whitenedInv_sq_le_of hμ hμA hAL hkd
    (measurable_blockDFPUpdate_right (k := k) G A)
    (fun U _ ↦ le_blockDFPUpdate hA.isHermitian hAG U)
    (fun _ hU ↦ blockDFPUpdate_mul_eq_of_posDef G hA hU) v
  exact ⟨h1, h2, hb1, hb2⟩

end SecondMomentBounds

end Papers.arxiv_2303_16188
