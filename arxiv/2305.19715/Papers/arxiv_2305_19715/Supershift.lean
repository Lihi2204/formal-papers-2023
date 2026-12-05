module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Infinite order
   differential operators associated with superoscillations in the half-plane barrier",
   arXiv:2305.19715 (v1), https://arxiv.org/abs/2305.19715v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19715.DiffOp
public import Papers.arxiv_2305_19715.Superoscillations

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PartialDeriv

/-!
# Time Persistence of Superoscillations, Discrete Supershift, and Entireness

This module formalizes Section 4 of `arXiv:2305.19715v1` under standard Lean axioms:

* Power-series representation and entireness of the wave-vector map
  $\mathbf{k} \mapsto \Psi_{D,N}(t, \mathbf{x}; e^{i \mathbf{k} \cdot})$
  (`psiWave_exp_cBilin_eq_tsum`, `differentiable_psiWave_exp_cBilin`, `main.tex:531-549`).
* Commutation of $\Psi_{D,N}(t, \mathbf{x}; \cdot)$ with complex-measure superpositions of
  bounded-frequency plane waves (`psiWave_complexMeasure_exp_integral_eq`).
* Time persistence of superoscillations as a supershift of $\Psi_{D,N}$ on
  $(0, \infty) \times \Omega$ (`psiWave_time_persistence`, `psiWave_time_persistence_eq`,
  `Eq_Fn_time_persistence`, `Eq_Psi_convergence`, `main.tex:470-508`).
* Discrete finite-sum supershift corollary (`psiWave_discrete_supershift`, `Eq_Psin_example`,
  `main.tex:512-527`) and non-vacuity witness via the standard superoscillating sequence
  (`admitsSupershift_psiWave_stdSuperosc`).

## Source correspondence

* `main.tex` (`arXiv:2305.19715v1`, Section 4, L470–549).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19715

open scoped Real ENNReal Topology
open MeasureTheory Set Filter

/-! ### Power-Series Representation and Entireness in the Wave Vector (`main.tex:531-549`) -/

private lemma hasSum_mittagLeffler_half (w : ℝ) :
    HasSum (fun n : ℕ ↦ w ^ n / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2))
      (Real.mittagLeffler (1 / 2) (1 / 2) w) :=
  (Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2) w).congr_fun
    fun n ↦ by rw [show (1 / 2 : ℝ) * (n : ℝ) + 1 / 2 = ((n + 1 : ℕ) : ℝ) / 2 by push_cast; ring]

private lemma pow_16t_eq' {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (16 * t) ^ (((m + 2 : ℕ) : ℝ) / 2) = (16 * t) * (4 * Real.sqrt t) ^ m := by
  have hs : 16 * t = (4 * Real.sqrt t) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.le]; norm_num
  conv_lhs =>
    rw [hs, ← Real.rpow_two (4 * Real.sqrt t), ← Real.rpow_mul (by positivity),
      show (2 : ℝ) * (((m + 2 : ℕ) : ℝ) / 2) = ((m + 2 : ℕ) : ℝ) by ring,
      Real.rpow_natCast, pow_add, mul_comm, ← hs]

private lemma norm_diffCoeff_mul_pow_le (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega) {R : ℝ} (hR : 0 ≤ R)
    (n₁ n₂ : ℕ) :
    ‖diffCoeff bc t x n₁ n₂‖ * R ^ (n₁ + n₂) ≤
      8 * Real.pi ^ 2 * Real.exp (9 * polarRadius x ^ 2 / (2 * t)) *
        (((4 * R * Real.sqrt t) ^ n₁ / Real.Gamma (((n₁ + 1 : ℕ) : ℝ) / 2)) *
         ((4 * R * Real.sqrt t) ^ n₂ / Real.Gamma (((n₂ + 1 : ℕ) : ℝ) / 2))) := by
  have h1 : Real.Gamma (((n₁ + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))).ne'
  have h2 : Real.Gamma (((n₂ + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))).ne'
  have hc := mul_le_mul_of_nonneg_right (norm_diffCoeff_le bc ht hx n₁ n₂) (pow_nonneg hR (n₁ + n₂))
  refine hc.trans_eq ?_
  rw [pow_16t_eq' ht (n₁ + n₂)]
  field_simp [ht.ne', h1, h2]
  simp only [pow_add, mul_pow]
  ring

/-- Power-series representation of $\Psi_{D,N}(t, \mathbf{x}; e^{i \mathbf{k} \cdot})$
(`main.tex:540-547`). -/
theorem psiWave_exp_cBilin_eq_tsum (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    (k : EuclideanSpace ℂ (Fin 2)) :
    psiWave bc t x (fun z ↦ Complex.exp (Complex.I * cBilin k z)) =
      ∑' p : ℕ × ℕ, diffCoeff bc t x p.1 p.2 * (Complex.I * k 0) ^ p.1 *
        (Complex.I * k 1) ^ p.2 := by
  rw [psiWave_eq_diffOp_zero bc ht hx (isExpTypeA1_exp_cBilin k), diffOp_def]
  refine tsum_congr fun p ↦ ?_
  rw [partialDeriv2D_exp_cBilin, cBilin_zero_right, mul_zero, Complex.exp_zero, mul_one, mul_assoc]

/-- Entireness of $\mathbf{k} \mapsto \Psi_{D,N}(t, \mathbf{x}; e^{i \mathbf{k} \cdot})$ on
$\mathbb{C}^2$ (Proposition, `main.tex:531-549`). -/
theorem differentiable_psiWave_exp_cBilin (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega) :
    Differentiable ℂ (fun k : EuclideanSpace ℂ (Fin 2) ↦
      psiWave bc t x (fun z ↦ Complex.exp (Complex.I * cBilin k z))) := by
  let e : EuclideanSpace ℂ (Fin 2) →L[ℂ] (Fin 2 → ℂ) := EuclideanSpace.equiv (Fin 2) ℂ
  let eIdx : ℕ × ℕ ≃ (Fin 2 → ℕ) :=
    ⟨fun p ↦ ![p.1, p.2], fun α ↦ (α 0, α 1), fun ⟨_, _⟩ ↦ rfl,
      fun α ↦ by ext i; fin_cases i <;> rfl⟩
  let c : (Fin 2 → ℕ) → ℂ := fun α ↦
    diffCoeff bc t x (α 0) (α 1) * Complex.I ^ (α 0 + α 1)
  have htsum_eq (k : EuclideanSpace ℂ (Fin 2)) :
      psiWave bc t x (fun z ↦ Complex.exp (Complex.I * cBilin k z)) =
        ∑' α : Fin 2 → ℕ, (∏ i, e k i ^ α i) • c α := by
    rw [psiWave_exp_cBilin_eq_tsum bc ht hx k, ← eIdx.tsum_eq]
    refine tsum_congr fun α ↦ ?_
    have hk0 : e k 0 = k 0 := rfl
    have hk1 : e k 1 = k 1 := rfl
    have h0 : eIdx α 0 = α.1 := rfl
    have h1 : eIdx α 1 = α.2 := rfl
    simp only [Fin.prod_univ_two, hk0, hk1, h0, h1, smul_eq_mul, c, pow_add, mul_pow]
    ring
  simp_rw [htsum_eq]
  intro k₀
  let R : ℝ := ‖k₀‖ + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let w : Fin 2 → ℂ := fun _ ↦ (R : ℂ)
  let ml : ℝ := Real.mittagLeffler (1 / 2) (1 / 2) (4 * R * Real.sqrt t)
  let M : ℝ := 8 * Real.pi ^ 2 * Real.exp (9 * polarRadius x ^ 2 / (2 * t)) * ml ^ 2
  have hf_sum := hasSum_mittagLeffler_half (4 * R * Real.sqrt t)
  have hf_nn : ∀ n : ℕ, 0 ≤ (4 * R * Real.sqrt t) ^ n / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) :=
    fun n ↦ div_nonneg (pow_nonneg (by positivity) n)
      (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))).le
  have hM_bound : ∀ α : Fin 2 → ℕ, ‖(∏ i, w i ^ α i) • c α‖ ≤ M := fun α ↦ by
    have hw_norm : ‖(∏ i, w i ^ α i) • c α‖ = ‖diffCoeff bc t x (α 0) (α 1)‖ * R ^ (α 0 + α 1) := by
      simp only [Fin.prod_univ_two, w, smul_eq_mul, c, norm_mul, norm_pow,
        Complex.norm_of_nonneg hR_pos.le, Complex.norm_I, one_pow, mul_one, pow_add]
      ring
    have hle1 := le_hasSum hf_sum (α 0) fun m _ ↦ hf_nn m
    have hle2 := le_hasSum hf_sum (α 1) fun m _ ↦ hf_nn m
    rw [hw_norm]
    refine (norm_diffCoeff_mul_pow_le bc ht hx hR_pos.le (α 0) (α 1)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((4 * R * Real.sqrt t) ^ α 0 / Real.Gamma (((α 0 + 1 : ℕ) : ℝ) / 2)) *
          ((4 * R * Real.sqrt t) ^ α 1 / Real.Gamma (((α 1 + 1 : ℕ) : ℝ) / 2))
        ≤ ml * ml := mul_le_mul hle1 hle2 (hf_nn (α 1)) ((hf_nn (α 0)).trans hle1)
      _ = ml ^ 2 := (sq ml).symm
  have hdiffOn := Complex.differentiableOn_monomial_tsum_of_norm_smul_le hM_bound
  have hU_open : IsOpen (univ.pi fun i : Fin 2 ↦ Metric.ball (0 : ℂ) ‖w i‖) :=
    isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hk₀_mem : e k₀ ∈ univ.pi fun i : Fin 2 ↦ Metric.ball (0 : ℂ) ‖w i‖ := fun i _ ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hwn : ‖w i‖ = R := Complex.norm_of_nonneg hR_pos.le
    rw [hwn]
    exact (PiLp.norm_apply_le k₀ i).trans_lt (lt_add_one ‖k₀‖)
  exact ((hdiffOn.differentiableAt (hU_open.mem_nhds hk₀_mem)).comp k₀ e.differentiableAt)

/-! ### Complex-Measure Commutation via Jordan Decomposition (`main.tex:484-500`) -/

private lemma jordan_parts_le_variation {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X) :
    σ.toJordanDecomposition.posPart ≤ σ.variation ∧
      σ.toJordanDecomposition.negPart ≤ σ.variation := by
  have hv : σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart = σ.variation :=
    SignedMeasure.totalVariation_eq_variation σ
  exact ⟨hv ▸ Measure.le_add_right le_rfl, hv ▸ Measure.le_add_left le_rfl⟩

private lemma complexMeasure_integral_ofReal_signed {X : Type*} [MeasurableSpace X]
    (σ : SignedMeasure X) {f : X → ℂ} (hf : σ.Integrable f) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ;
        (VectorMeasure.scalarMeasureOfReal σ : ComplexMeasure X)] =
      ∫ x, f x ∂σ.toJordanDecomposition.posPart -
        ∫ x, f x ∂σ.toJordanDecomposition.negPart := by
  have hre : σ.Integrable (fun x ↦ (f x).re) := hf.re
  have him : σ.Integrable (fun x ↦ (f x).im) := hf.im
  have hreℂ : (VectorMeasure.scalarMeasureOfReal σ : ComplexMeasure X).Integrable
      (fun x ↦ ((f x).re : ℂ)) := (VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr hre).ofReal
  have himℂ : (VectorMeasure.scalarMeasureOfReal σ : ComplexMeasure X).Integrable
      (fun x ↦ Complex.I * ((f x).im : ℂ)) :=
    ((VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr him).ofReal).const_mul _
  have hreim (x : X) : f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ) := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hofReal (g : X → ℝ) : ∫ᵛ x, (g x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
        (VectorMeasure.scalarMeasureOfReal σ : ComplexMeasure X)] =
      ((∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; σ] : ℝ) : ℂ) := by
    simpa [Complex.coe_algebraMap] using
      VectorMeasure.integral_ofReal_scalarMeasureOfReal (𝕜 := ℂ) (σ := σ) (f := g)
  have hL : ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ;
        (VectorMeasure.scalarMeasureOfReal σ : ComplexMeasure X)] =
      (((∫ x, (f x).re ∂σ.toJordanDecomposition.posPart -
          ∫ x, (f x).re ∂σ.toJordanDecomposition.negPart : ℝ) : ℂ) +
        Complex.I * ((∫ x, (f x).im ∂σ.toJordanDecomposition.posPart -
          ∫ x, (f x).im ∂σ.toJordanDecomposition.negPart : ℝ) : ℂ)) := by
    conv_lhs =>
      rw [show f = (fun x ↦ ((f x).re : ℂ)) + (fun x ↦ Complex.I * ((f x).im : ℂ)) from
        funext hreim]
    rw [VectorMeasure.integral_add hreℂ himℂ, VectorMeasure.integral_const_mul, hofReal, hofReal,
      VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hre,
      VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ him]
  have hparts := jordan_parts_le_variation σ
  have hsplit_pos (m : Measure X) (hm : Integrable f m) :
      ∫ x, f x ∂m = ((∫ x, (f x).re ∂m : ℝ) : ℂ) + Complex.I * ((∫ x, (f x).im ∂m : ℝ) : ℂ) := by
    have hre_m : Integrable (fun x ↦ (f x).re) m := by simpa [RCLike.re_to_complex] using hm.re
    have him_m : Integrable (fun x ↦ (f x).im) m := by simpa [RCLike.im_to_complex] using hm.im
    rw [show (∫ x, f x ∂m) = ∫ x, ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ) ∂m from
        integral_congr_ae (Eventually.of_forall hreim),
      integral_add (by simpa using hre_m.ofReal (𝕜 := ℂ))
        (by simpa using (him_m.ofReal (𝕜 := ℂ)).const_mul Complex.I),
      integral_complex_ofReal, integral_const_mul, integral_complex_ofReal]
  rw [hL, hsplit_pos _ (hf.mono_measure hparts.1), hsplit_pos _ (hf.mono_measure hparts.2)]
  push_cast; ring

private lemma complexMeasure_integral_eq_jordan {X : Type*} [MeasurableSpace X]
    (ν : ComplexMeasure X) {f : X → ℂ} (hf : ν.Integrable f) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν] =
      (∫ x, f x ∂(VectorMeasure.scalarMeasureRealPart ν).toJordanDecomposition.posPart -
        ∫ x, f x ∂(VectorMeasure.scalarMeasureRealPart ν).toJordanDecomposition.negPart) +
      Complex.I *
      (∫ x, f x ∂(VectorMeasure.scalarMeasureImagPart ν).toJordanDecomposition.posPart -
        ∫ x, f x ∂(VectorMeasure.scalarMeasureImagPart ν).toJordanDecomposition.negPart) := by
  have hre := hf.scalarMeasureRealPart; have him := hf.scalarMeasureImagPart
  have hre' : (VectorMeasure.scalarMeasureOfReal
      (VectorMeasure.scalarMeasureRealPart ν) : ComplexMeasure X).Integrable f :=
    VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr hre
  have him'' : (VectorMeasure.scalarMeasureOfReal
      (VectorMeasure.scalarMeasureImagPart ν) : ComplexMeasure X).Integrable f :=
    VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr him
  have him' : (Complex.I • (VectorMeasure.scalarMeasureOfReal
      (VectorMeasure.scalarMeasureImagPart ν) : ComplexMeasure X)).Integrable f := by
    refine Integrable.mono_measure him'' ?_
    rw [VectorMeasure.variation_smul, @VectorMeasure.variation_scalarMeasureOfReal X ℂ _ _
      (VectorMeasure.scalarMeasureImagPart ν)]
    simp [Complex.nnNorm_I]
  conv_lhs =>
    rw [← VectorMeasure.scalarMeasureOfReal_realPart_add_I_smul_imagPart ν, RCLike.I_to_complex]
  rw [VectorMeasure.integral_add_vectorMeasure hre' him',
    VectorMeasure.integral_smul_vectorMeasure_mul,
    complexMeasure_integral_ofReal_signed _ hre, complexMeasure_integral_ofReal_signed _ him]

private lemma ae_mem_of_signedPart {X : Type*} [MeasurableSpace X]
    {μ : ComplexMeasure X} {s : Set X} (hs : MeasurableSet s)
    (σ : SignedMeasure X) (hσ : σ.variation ≤ (μ.restrict s).variation) :
    (∀ᵐ x ∂σ.toJordanDecomposition.posPart, x ∈ s) ∧
      (∀ᵐ x ∂σ.toJordanDecomposition.negPart, x ∈ s) := by
  have hcompl : σ.variation sᶜ = 0 := by
    have h1 := hσ sᶜ
    rw [VectorMeasure.variation_restrict hs, Measure.restrict_apply hs.compl,
      compl_inter_self, measure_empty, nonpos_iff_eq_zero] at h1
    exact h1
  have hparts := jordan_parts_le_variation σ
  exact ⟨ae_iff.mpr (nonpos_iff_eq_zero.mp (hcompl ▸ hparts.1 sᶜ)),
    ae_iff.mpr (nonpos_iff_eq_zero.mp (hcompl ▸ hparts.2 sᶜ))⟩

private lemma differentiable_and_partialDeriv2D_integral_exp {k₀ : ℝ} (hk₀ : 0 < k₀)
    (m : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure m]
    (hm : ∀ᵐ k ∂m, k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) k₀) :
    Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦
      ∫ k, Complex.exp (Complex.I * cBilin (ofRealVec k) z) ∂m) ∧
    ∀ n₁ n₂ : ℕ, partialDeriv2D n₁ n₂ (fun z : EuclideanSpace ℂ (Fin 2) ↦
      ∫ k, Complex.exp (Complex.I * cBilin (ofRealVec k) z) ∂m) 0 =
        ∫ k, (Complex.I * (k 0 : ℂ)) ^ n₁ * (Complex.I * (k 1 : ℂ)) ^ n₂ ∂m := by
  let clamp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ (k₀ / max k₀ ‖k‖) • k
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun k ↦ ofRealVec (clamp k)
  have hclamp_cont : Continuous clamp :=
    (continuous_const.div (continuous_const.max continuous_norm)
      fun k ↦ (lt_of_lt_of_le hk₀ (le_max_left _ _)).ne').smul continuous_id
  have hφ_cont : Continuous φ := continuous_ofRealVec.comp hclamp_cont
  have hφK : ∀ k, φ k ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) k₀ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_ofRealVec]
    have hmax : 0 < max k₀ ‖k‖ := lt_of_lt_of_le hk₀ (le_max_left _ _)
    calc ‖(k₀ / max k₀ ‖k‖) • k‖ = k₀ * (‖k‖ / max k₀ ‖k‖) := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hk₀.le hmax.le)]; ring
      _ ≤ k₀ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hmax).mpr (le_max_right _ _)) hk₀.le
      _ = k₀ := mul_one k₀
  have hφ_eq : ∀ k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) k₀, φ k = ofRealVec k :=
    fun k hk ↦ by
      have hk' : ‖k‖ ≤ k₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hk
      simp [φ, clamp, max_eq_left hk', div_self hk₀.ne']
  let f : (Fin 2 → ℂ) × EuclideanSpace ℂ (Fin 2) → ℂ :=
    fun p ↦ Complex.exp (Complex.I * (p.2 0 * p.1 0 + p.2 1 * p.1 1))
  have hf_diff : Differentiable ℂ f := by
    let π₀ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 0
    let π₁ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 1
    let q₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)
    let q₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)
    let fstL := ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (EuclideanSpace ℂ (Fin 2))
    let sndL := ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (EuclideanSpace ℂ (Fin 2))
    have hfun : f = fun p ↦ Complex.exp (Complex.I *
        ((q₀.comp sndL) p * (π₀.comp fstL) p + (q₁.comp sndL) p * (π₁.comp fstL) p)) := rfl
    rw [hfun]
    exact ((((q₀.comp sndL).differentiable.mul (π₀.comp fstL).differentiable).add
      ((q₁.comp sndL).differentiable.mul (π₁.comp fstL).differentiable)).const_mul
      Complex.I).cexp
  let g : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun a b k ↦ (Complex.I * φ k 0) ^ a * (Complex.I * φ k 1) ^ b
  have hg_int (a b : ℕ) : Integrable (g a b) m := by
    have hcont : Continuous (g a b) :=
      ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous.comp
        hφ_cont)).pow a).mul
      ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous.comp
        hφ_cont)).pow b)
    refine Integrable.of_bound hcont.aestronglyMeasurable (k₀ ^ (a + b)) (ae_of_all m fun k ↦ ?_)
    have hk_norm : ‖φ k‖ ≤ k₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hφK k
    have h0 : ‖φ k 0‖ ≤ k₀ := (PiLp.norm_apply_le _ _).trans hk_norm
    have h1 : ‖φ k 1‖ ≤ k₀ := (PiLp.norm_apply_le _ _).trans hk_norm
    simp only [g, norm_mul, norm_pow, Complex.norm_I, one_mul, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h0 a)
      (pow_le_pow_left₀ (norm_nonneg _) h1 b) (by positivity) (by positivity)
  let I : ℕ → ℕ → (Fin 2 → ℂ) → ℂ := fun a b q ↦ ∫ k, g a b k • f (q, φ k) ∂m
  have hI_fderiv (a b : ℕ) (q : Fin 2 → ℂ) :
      HasFDerivAt (I a b)
        (∫ k, g a b k • (fderiv ℂ f (q, φ k)).comp
          (ContinuousLinearMap.inl ℂ (Fin 2 → ℂ) (EuclideanSpace ℂ (Fin 2))) ∂m) q :=
    TauCeti.hasFDerivAt_integral_smul_of_analyticAt (isCompact_closedBall 0 k₀) hφ_cont hφK
      (fun y _ ↦ hf_diff.differentiableOn.analyticAt_of_finiteDimensional
        (isOpen_univ.mem_nhds (mem_univ (q, y)))) (hg_int a b)
  have hI_pderiv (a b : ℕ) (i : Fin 2) (q : Fin 2 → ℂ) :
      TauCeti.partialDeriv i (I a b) q =
        ∫ k, (g a b k * (Complex.I * φ k i)) • f (q, φ k) ∂m := by
    let G : EuclideanSpace ℂ (Fin 2) → (Fin 2 → ℂ) →L[ℂ] ℂ :=
      fun y ↦ (fderiv ℂ f (q, y)).comp
        (ContinuousLinearMap.inl ℂ (Fin 2 → ℂ) (EuclideanSpace ℂ (Fin 2)))
    have hG_cont : Continuous G :=
      (ContinuousLinearMap.compL ℂ (Fin 2 → ℂ)
        ((Fin 2 → ℂ) × EuclideanSpace ℂ (Fin 2)) ℂ |>.flip
        (ContinuousLinearMap.inl ℂ (Fin 2 → ℂ) (EuclideanSpace ℂ (Fin 2)))).continuous.comp
        (hf_diff.fderiv_of_finiteDimensional.continuous.comp
          (continuous_const.prodMk continuous_id))
    obtain ⟨C, hC⟩ := (isCompact_closedBall
      (0 : EuclideanSpace ℂ (Fin 2)) k₀).exists_bound_of_continuousOn hG_cont.continuousOn
    have hint_G : Integrable (fun k ↦ g a b k • G (φ k)) m := by
      refine Integrable.of_bound
        ((hg_int a b).aestronglyMeasurable.smul (hG_cont.comp hφ_cont).aestronglyMeasurable)
        (k₀ ^ (a + b) * C) (ae_of_all m fun k ↦ ?_)
      have hk_norm : ‖φ k‖ ≤ k₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hφK k
      have hg_bd : ‖g a b k‖ ≤ k₀ ^ (a + b) := by
        simp only [g, norm_mul, norm_pow, Complex.norm_I, one_mul, pow_add]
        exact mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le _ _).trans hk_norm) a)
          (pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le _ _).trans hk_norm) b)
          (by positivity) (by positivity)
      rw [norm_smul]
      exact mul_le_mul hg_bd (hC (φ k) (hφK k)) (norm_nonneg _) (by positivity)
    have hf_slice (y : EuclideanSpace ℂ (Fin 2)) :
        fderiv ℂ f (q, y) (Pi.single i 1, 0) = (Complex.I * y i) * f (q, y) := by
      have hupd_eq : (fun s : ℂ ↦ Function.update q i s) =
          fun s ↦ q + (s - q i) • Pi.single i (1 : ℂ) := by
        ext s j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
      have hupd : HasDerivAt (fun s : ℂ ↦ (Function.update q i s, y)) (Pi.single i 1, 0) (q i) := by
        have h1 : HasDerivAt (fun s : ℂ ↦ q + (s - q i) • Pi.single i (1 : ℂ))
            (Pi.single i (1 : ℂ)) (q i) := by
          have h1' := (((hasDerivAt_id (q i)).sub_const (q i)).smul_const
            (Pi.single i (1 : ℂ))).const_add q
          rwa [one_smul] at h1'
        rw [show (fun s : ℂ ↦ (Function.update q i s, y)) =
            fun s ↦ (q + (s - q i) • Pi.single i (1 : ℂ), y) from
          funext fun s ↦ Prod.ext (congrFun hupd_eq s) rfl]
        exact h1.prodMk (hasDerivAt_const (q i) y)
      have hfd : HasFDerivAt f (fderiv ℂ f (q, y)) (Function.update q i (q i), y) := by
        rw [Function.update_eq_self]
        exact (hf_diff (q, y)).hasFDerivAt
      have hd1 : HasDerivAt (fun s : ℂ ↦ f (Function.update q i s, y))
          (fderiv ℂ f (q, y) (Pi.single i 1, 0)) (q i) := by
        simpa only [Function.comp_def] using hfd.comp_hasDerivAt (q i) hupd
      have hd2 : HasDerivAt (fun s : ℂ ↦ f (Function.update q i s, y))
          ((Complex.I * y i) * f (q, y)) (q i) := by
        fin_cases i <;> dsimp
        · have heq : (fun s : ℂ ↦ f (Function.update q 0 s, y)) =
              fun s ↦ Complex.exp (Complex.I * (y 0 * s + y 1 * q 1)) := by
            ext s; dsimp only [f]; simp
          have hlin : HasDerivAt (fun s : ℂ ↦ Complex.I * (y 0 * s + y 1 * q 1))
              (Complex.I * y 0) (q 0) := by
            simpa using (((hasDerivAt_id (q 0)).const_mul (y 0)).add_const
              (y 1 * q 1)).const_mul Complex.I
          rw [heq, mul_comm (Complex.I * y 0) (f (q, y))]
          dsimp only [f]; exact hlin.cexp
        · have heq : (fun s : ℂ ↦ f (Function.update q 1 s, y)) =
              fun s ↦ Complex.exp (Complex.I * (y 0 * q 0 + y 1 * s)) := by
            ext s; dsimp only [f]; simp
          have hlin : HasDerivAt (fun s : ℂ ↦ Complex.I * (y 0 * q 0 + y 1 * s))
              (Complex.I * y 1) (q 1) := by
            simpa using (((hasDerivAt_id (q 1)).const_mul (y 1)).const_add
              (y 0 * q 0)).const_mul Complex.I
          rw [heq, mul_comm (Complex.I * y 1) (f (q, y))]
          dsimp only [f]; exact hlin.cexp
      exact hd1.unique hd2
    rw [TauCeti.partialDeriv_apply, (hI_fderiv a b q).fderiv,
      ContinuousLinearMap.integral_apply hint_G]
    refine integral_congr_ae (ae_of_all m fun k ↦ ?_)
    simp only [G, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, hf_slice (φ k), smul_eq_mul, mul_assoc]
  have hI0 : ∀ a b, TauCeti.partialDeriv 0 (I a b) = I (a + 1) b := fun a b ↦ funext fun q ↦ by
    rw [hI_pderiv a b 0 q]
    simp only [I, g, pow_succ]
    refine integral_congr_ae (ae_of_all m fun k ↦ by ring)
  have hI1 : ∀ a b, TauCeti.partialDeriv 1 (I a b) = I a (b + 1) := fun a b ↦ funext fun q ↦ by
    rw [hI_pderiv a b 1 q]
    simp only [I, g, pow_succ]
    refine integral_congr_ae (ae_of_all m fun k ↦ by ring)
  have hI00 : I 0 0 =
      toCoordFun (fun z : EuclideanSpace ℂ (Fin 2) ↦
        ∫ k, Complex.exp (Complex.I * cBilin (ofRealVec k) z) ∂m) := by
    ext q
    simp only [I, g, pow_zero, mul_one, one_smul, toCoordFun_apply]
    refine integral_congr_ae ?_
    filter_upwards [hm] with k hk
    rw [hφ_eq k hk]
    simp only [f, cBilin_def, ofRealVec_apply]
    rfl
  refine ⟨?_, fun n₁ n₂ ↦ ?_⟩
  · let e : EuclideanSpace ℂ (Fin 2) →L[ℂ] (Fin 2 → ℂ) := EuclideanSpace.equiv (Fin 2) ℂ
    have hcomp : (fun z : EuclideanSpace ℂ (Fin 2) ↦
        ∫ k, Complex.exp (Complex.I * cBilin (ofRealVec k) z) ∂m) = I 0 0 ∘ e := by
      ext z
      simp only [Function.comp_apply, hI00, toCoordFun_apply, e,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    rw [hcomp]
    exact Differentiable.comp (fun q ↦ (hI_fderiv 0 0 q).differentiableAt) e.differentiable
  · have hit1 : (TauCeti.partialDeriv (1 : Fin 2))^[n₂] (I 0 0) = I 0 n₂ := by
      induction n₂ with
      | zero => rfl
      | succ n₂ ih => rw [Function.iterate_succ_apply', ih, hI1]
    have hit0 : (TauCeti.partialDeriv (0 : Fin 2))^[n₁] (I 0 n₂) = I n₁ n₂ := by
      induction n₁ with
      | zero => rfl
      | succ n₁ ih => rw [Function.iterate_succ_apply', ih, hI0]
    rw [partialDeriv2D_def, ← hI00, Complex.multiPartialDeriv_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hit1, hit0,
      show (EuclideanSpace.equiv (Fin 2) ℂ) 0 = 0 from map_zero _]
    simp only [I, smul_eq_mul]
    refine integral_congr_ae ?_
    filter_upwards [hm] with k hk
    simp only [g, f, hφ_eq k hk, ofRealVec_apply, Pi.zero_apply, mul_zero, add_zero,
      Complex.exp_zero, mul_one]

/-- Commutation of $\Psi_{D,N}(t, \mathbf{x}; \cdot)$ with complex-measure superpositions of
plane waves of frequency at most $k_0$ (`Eq_Psi_convergence`, `main.tex:477, 484-500`). -/
theorem psiWave_complexMeasure_exp_integral_eq (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega) {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    (μ : ComplexMeasure (EuclideanSpace ℝ (Fin 2))) :
    psiWave bc t x (fun z ↦ ∫ᵛ k in Metric.closedBall 0 k₀,
        Complex.exp (Complex.I * cBilin (ofRealVec k) z)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∫ᵛ k in Metric.closedBall 0 k₀,
        psiWave bc t x (fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec k) z))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rcases eq_or_lt_of_le hk₀ with rfl | hk₀_pos
  · have hsing (z : EuclideanSpace ℂ (Fin 2)) :
        ∫ᵛ k in Metric.closedBall 0 0, Complex.exp (Complex.I * cBilin (ofRealVec k) z)
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
          ((μ {0}) • fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec 0) z)) z := by
      rw [Metric.closedBall_zero, VectorMeasure.integral_singleton]
      simp [ContinuousLinearMap.mul_apply', mul_comm]
    have hsmul : IsExpTypeA1 ((μ {0}) • fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec 0) z)) :=
      isExpTypeA1_smul (μ {0}) (isExpTypeA1_exp_cBilin (ofRealVec 0))
    rw [funext hsing, psiWave_eq_diffOp_zero bc ht hx hsmul, diffOp_smul,
      ← psiWave_eq_diffOp_zero bc ht hx (isExpTypeA1_exp_cBilin _), Metric.closedBall_zero,
      VectorMeasure.integral_singleton, ContinuousLinearMap.mul_apply', mul_comm]
  · let s : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 k₀
    have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
    let ν : ComplexMeasure (EuclideanSpace ℝ (Fin 2)) := μ.restrict s
    let g : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun z k ↦ Complex.exp (Complex.I * cBilin (ofRealVec k) z)
    let F₀ : EuclideanSpace ℂ (Fin 2) → ℂ :=
      fun z ↦ ∫ᵛ k in s, g z k ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
    have hg_int (z : EuclideanSpace ℂ (Fin 2)) : ν.Integrable (g z) := by
      rw [VectorMeasure.Integrable, VectorMeasure.variation_restrict hs]
      refine Integrable.of_bound ((continuous_const.mul
        ((differentiable_cBilin_left z).continuous.comp
          continuous_ofRealVec)).cexp).aestronglyMeasurable (Real.exp (k₀ * ‖z‖)) ?_
      filter_upwards [ae_restrict_mem hs] with k hk
      have hk_norm : ‖k‖ ≤ k₀ := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hk
      dsimp only [g]; rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      calc ‖Complex.I * cBilin (ofRealVec k) z‖ = ‖cBilin (ofRealVec k) z‖ := by simp
        _ ≤ ‖ofRealVec k‖ * ‖z‖ := norm_cBilin_le _ _
        _ = ‖k‖ * ‖z‖ := by rw [norm_ofRealVec]
        _ ≤ k₀ * ‖z‖ := mul_le_mul_of_nonneg_right hk_norm (norm_nonneg z)
    have hre := ae_mem_of_signedPart hs (VectorMeasure.scalarMeasureRealPart ν)
      (VectorMeasure.variation_scalarMeasureRealPart_le ν)
    have him := ae_mem_of_signedPart hs (VectorMeasure.scalarMeasureImagPart ν)
      (VectorMeasure.variation_scalarMeasureImagPart_le ν)
    let m₁ := (VectorMeasure.scalarMeasureRealPart ν).toJordanDecomposition.posPart
    let m₂ := (VectorMeasure.scalarMeasureRealPart ν).toJordanDecomposition.negPart
    let m₃ := (VectorMeasure.scalarMeasureImagPart ν).toJordanDecomposition.posPart
    let m₄ := (VectorMeasure.scalarMeasureImagPart ν).toJordanDecomposition.negPart
    have hd1 := differentiable_and_partialDeriv2D_integral_exp hk₀_pos m₁ hre.1
    have hd2 := differentiable_and_partialDeriv2D_integral_exp hk₀_pos m₂ hre.2
    have hd3 := differentiable_and_partialDeriv2D_integral_exp hk₀_pos m₃ him.1
    have hd4 := differentiable_and_partialDeriv2D_integral_exp hk₀_pos m₄ him.2
    let J₁ : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ ∫ k, g z k ∂m₁
    let J₂ : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ ∫ k, g z k ∂m₂
    let J₃ : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ ∫ k, g z k ∂m₃
    let J₄ : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ ∫ k, g z k ∂m₄
    have hF₀_eq : F₀ = (J₁ - J₂) + Complex.I • (J₃ - J₄) :=
      funext fun z ↦ complexMeasure_integral_eq_jordan ν (hg_int z)
    have hderiv (n₁ n₂ : ℕ) : partialDeriv2D n₁ n₂ F₀ 0 =
        ∫ᵛ k in s, (Complex.I * (k 0 : ℂ)) ^ n₁ * (Complex.I * (k 1 : ℂ)) ^ n₂
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
      let M : EuclideanSpace ℝ (Fin 2) → ℂ :=
        fun k ↦ (Complex.I * (k 0 : ℂ)) ^ n₁ * (Complex.I * (k 1 : ℂ)) ^ n₂
      have hM_int : ν.Integrable M := by
        rw [VectorMeasure.Integrable, VectorMeasure.variation_restrict hs]
        have hM_cont : Continuous M :=
          ((continuous_const.mul (Complex.continuous_ofReal.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)).pow n₁).mul
          ((continuous_const.mul (Complex.continuous_ofReal.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).pow n₂)
        refine Integrable.of_bound hM_cont.aestronglyMeasurable (k₀ ^ (n₁ + n₂)) ?_
        filter_upwards [ae_restrict_mem hs] with k hk
        have hk_norm : ‖k‖ ≤ k₀ := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hk
        simp only [M, norm_mul, norm_pow, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          one_mul, pow_add]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
          ((PiLp.norm_apply_le k 0).trans hk_norm) n₁)
          (pow_le_pow_left₀ (abs_nonneg _) ((PiLp.norm_apply_le k 1).trans hk_norm) n₂)
          (by positivity) (by positivity)
      rw [hF₀_eq, partialDeriv2D_add n₁ n₂ (hd1.1.sub hd2.1) ((hd3.1.sub hd4.1).const_smul _) 0,
        partialDeriv2D_sub n₁ n₂ hd1.1 hd2.1 0, partialDeriv2D_smul,
        partialDeriv2D_sub n₁ n₂ hd3.1 hd4.1 0, hd1.2 n₁ n₂, hd2.2 n₁ n₂, hd3.2 n₁ n₂,
        hd4.2 n₁ n₂]
      exact (complexMeasure_integral_eq_jordan ν hM_int).symm
    let term : ℕ × ℕ → EuclideanSpace ℝ (Fin 2) → ℂ := fun p k ↦
      diffCoeff bc t x p.1 p.2 * (Complex.I * (k 0 : ℂ)) ^ p.1 * (Complex.I * (k 1 : ℂ)) ^ p.2
    have hterm_meas (p : ℕ × ℕ) : AEStronglyMeasurable (term p) ν.variation :=
      ((continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)).pow p.1)).mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).pow p.2)).aestronglyMeasurable
    let C : ℕ × ℕ → ℝ := fun p ↦ ‖diffCoeff bc t x p.1 p.2‖ * k₀ ^ (p.1 + p.2)
    have hC_sum : Summable C := by
      have hf_sum := hasSum_mittagLeffler_half (4 * k₀ * Real.sqrt t)
      have hf_nn : ∀ n : ℕ, 0 ≤ (4 * k₀ * Real.sqrt t) ^ n /
          Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) := fun n ↦
        div_nonneg (pow_nonneg (by positivity) n)
          (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))).le
      have hmaj : Summable (fun p : ℕ × ℕ ↦
          8 * Real.pi ^ 2 * Real.exp (9 * polarRadius x ^ 2 / (2 * t)) *
            (((4 * k₀ * Real.sqrt t) ^ p.1 / Real.Gamma (((p.1 + 1 : ℕ) : ℝ) / 2)) *
             ((4 * k₀ * Real.sqrt t) ^ p.2 / Real.Gamma (((p.2 + 1 : ℕ) : ℝ) / 2)))) :=
        (hf_sum.summable.mul_of_nonneg hf_sum.summable hf_nn hf_nn).mul_left _
      exact hmaj.of_nonneg_of_le (fun _ ↦ by dsimp [C]; positivity)
        fun p ↦ norm_diffCoeff_mul_pow_le bc ht hx hk₀_pos.le p.1 p.2
    have hterm_lintegral : ∑' p : ℕ × ℕ, ∫⁻ k, ‖term p k‖ₑ ∂ν.variation ≠ ∞ := by
      have hle_p (p : ℕ × ℕ) :
          ∫⁻ k, ‖term p k‖ₑ ∂ν.variation ≤ ENNReal.ofReal (C p) * ν.variation Set.univ := by
        calc ∫⁻ k, ‖term p k‖ₑ ∂ν.variation
            ≤ ∫⁻ _ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (C p) ∂ν.variation := by
              refine lintegral_mono_ae ?_
              rw [VectorMeasure.variation_restrict hs]
              filter_upwards [ae_restrict_mem hs] with k hk
              have hk_norm : ‖k‖ ≤ k₀ := by
                simpa [s, Metric.mem_closedBall, dist_zero_right] using hk
              rw [← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              simp only [term, C, norm_mul, norm_pow, Complex.norm_I, Complex.norm_real,
                Real.norm_eq_abs, one_mul, pow_add, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
                ((PiLp.norm_apply_le k 0).trans hk_norm) p.1)
                (pow_le_pow_left₀ (abs_nonneg _) ((PiLp.norm_apply_le k 1).trans hk_norm) p.2)
                (by positivity) (by positivity)
          _ = ENNReal.ofReal (C p) * ν.variation Set.univ := by simp
      refine (lt_of_le_of_lt (tsum_le_tsum hle_p) ?_).ne
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [C]; positivity)
        hC_sum]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    change psiWave bc t x F₀ = _
    rw [psiWave_eq_diffOp_zero bc ht hx (isExpTypeA1_complexMeasure_exp_integral hk₀_pos.le μ),
      diffOp_def]
    calc ∑' p : ℕ × ℕ, diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 F₀ 0
        = ∑' p : ℕ × ℕ, diffCoeff bc t x p.1 p.2 * ∫ᵛ k in s,
            (Complex.I * (k 0 : ℂ)) ^ p.1 * (Complex.I * (k 1 : ℂ)) ^ p.2
              ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by simp_rw [hderiv]
      _ = ∑' p : ℕ × ℕ, ∫ᵛ k in s, term p k ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
          tsum_congr fun p ↦ by
            rw [← VectorMeasure.integral_const_mul (μ.restrict s) (diffCoeff bc t x p.1 p.2)]
            simp only [term, mul_assoc]
      _ = ∫ᵛ k in s, ∑' p : ℕ × ℕ, term p k ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
          (VectorMeasure.integral_tsum hterm_meas hterm_lintegral).symm
      _ = ∫ᵛ k in s, psiWave bc t x (fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec k) z))
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
          VectorMeasure.setIntegral_congr_fun fun k _ ↦ by
            simpa [term] using (psiWave_exp_cBilin_eq_tsum bc ht hx (ofRealVec k)).symm

/-! ### Time Persistence of Superoscillations as Supershift (`Eq_Fn_time_persistence`) -/

/-- Explicit time persistence of superoscillations (`Eq_Fn_time_persistence` /
`Eq_Psi_convergence`, `main.tex:470-508`): given a superoscillating representation of `F` on
`Metric.closedBall 0 k₀` converging in $\mathcal{A}_1(\mathbb{C}^2)$ to a plane wave of
frequency `‖a‖ > k₀`, the evolved wave functions $\Psi_{D,N}(t, \mathbf{x}; F_n)$ admit a
supershift, satisfy the integral commutation identity, and converge uniformly on compact subsets
of $(0, \infty) \times \Omega$. -/
theorem psiWave_time_persistence_eq (bc : BoundaryCond)
    {F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {μ : ℕ → ComplexMeasure (EuclideanSpace ℝ (Fin 2))}
    {a : EuclideanSpace ℝ (Fin 2)} (ha : k₀ < ‖a‖)
    (hrep : ∀ n z, F n z =
      ∫ᵛ k in Metric.closedBall 0 k₀,
        Complex.exp (Complex.I * cBilin (ofRealVec k) z)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ n])
    (htend : A1Tendsto F (fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec a) z))) :
    AdmitsSupershift
        (fun k (p : ↥(Ioi (0 : ℝ) ×ˢ halfPlaneOmega)) ↦
          psiWave bc p.1.1 p.1.2 (fun z ↦ Complex.exp (Complex.I * cBilin k z)))
        (fun n (p : ↥(Ioi (0 : ℝ) ×ˢ halfPlaneOmega)) ↦
          psiWave bc p.1.1 p.1.2 (F n)) ∧
      (∀ {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}, 0 < t → x ∈ halfPlaneOmega → ∀ n,
        psiWave bc t x (F n) =
          ∫ᵛ k in Metric.closedBall 0 k₀,
            psiWave bc t x (fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec k) z))
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ n]) ∧
      (∀ {K : Set (ℝ × EuclideanSpace ℝ (Fin 2))}, IsCompact K →
        K ⊆ Ioi (0 : ℝ) ×ˢ halfPlaneOmega →
        TendstoUniformlyOn
          (fun n (p : ℝ × EuclideanSpace ℝ (Fin 2)) ↦ psiWave bc p.1 p.2 (F n))
          (fun p ↦ psiWave bc p.1 p.2 (fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec a) z)))
          atTop K) := by
  have heq : ∀ {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}, 0 < t → x ∈ halfPlaneOmega → ∀ n,
      psiWave bc t x (F n) =
        ∫ᵛ k in Metric.closedBall 0 k₀,
          psiWave bc t x (fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec k) z))
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ n] := fun ht hx n ↦ by
    rw [show F n = fun z ↦ ∫ᵛ k in Metric.closedBall 0 k₀,
        Complex.exp (Complex.I * cBilin (ofRealVec k) z)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ n] from funext (hrep n)]
    exact psiWave_complexMeasure_exp_integral_eq bc ht hx hk₀.le (μ n)
  have hunif : ∀ {K : Set (ℝ × EuclideanSpace ℝ (Fin 2))}, IsCompact K →
      K ⊆ Ioi (0 : ℝ) ×ˢ halfPlaneOmega →
      TendstoUniformlyOn
        (fun n (p : ℝ × EuclideanSpace ℝ (Fin 2)) ↦ psiWave bc p.1 p.2 (F n))
        (fun p ↦ psiWave bc p.1 p.2 (fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec a) z)))
        atTop K := fun hK hK_sub ↦ tendstoUniformlyOn_psiWave_compact bc htend hK hK_sub
  refine ⟨?_, heq, hunif⟩
  rw [admitsSupershift_def]
  refine ⟨fun p ↦ (differentiable_psiWave_exp_cBilin bc p.2.1 p.2.2).continuous,
    k₀, hk₀, fun n ↦ (μ n).map ofRealVec, ofRealVec a, by simpa [norm_ofRealVec] using ha,
    ?_, fun K hK ↦ ?_⟩
  · intro n p
    have hpre : ofRealVec ⁻¹' Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) k₀ =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) k₀ := by
      ext k; simp [Metric.mem_closedBall, dist_zero_right]
    rw [isClosedEmbedding_ofRealVec.setIntegral_map_vectorMeasure
      Metric.isClosed_closedBall.measurableSet, hpre]
    exact heq p.2.1 p.2.2 n
  · exact (hunif (hK.image continuous_subtype_val) (Subtype.coe_image_subset _ K)).comp
      Subtype.val |>.mono (subset_preimage_image _ _)

/-- **Time persistence of superoscillations** (Theorem `Eq_Fn_time_persistence`,
`main.tex:470-480`): if `F` is superoscillating, then the evolved wave functions
$\Psi_{D,N}(t, \mathbf{x}; F_n)$ admit a supershift on $(0, \infty) \times \Omega$. -/
theorem psiWave_time_persistence (bc : BoundaryCond)
    {F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsSuperoscillating F) :
    AdmitsSupershift
      (fun k (p : ↥(Ioi (0 : ℝ) ×ˢ halfPlaneOmega)) ↦
        psiWave bc p.1.1 p.1.2 (fun z ↦ Complex.exp (Complex.I * cBilin k z)))
      (fun n (p : ↥(Ioi (0 : ℝ) ×ˢ halfPlaneOmega)) ↦
        psiWave bc p.1.1 p.1.2 (F n)) := by
  rw [isSuperoscillating_def] at hF
  obtain ⟨k₀, hk₀, μ, a, ha, hrep, htend⟩ := hF
  exact (psiWave_time_persistence_eq bc hk₀ ha hrep htend).1

/-! ### Discrete Superposition Corollary (`Eq_Psin_example`, `main.tex:512-527`) -/

/-- **Discrete supershift corollary** (`Eq_Psin_example`, `main.tex:512-527`): finite
superpositions $F_n(\mathbf{z}) = \sum_{j=0}^n C_j(n) e^{i \mathbf{k}_j(n) \mathbf{z}}$ with
$|\mathbf{k}_j(n)| \le 1$ converging in $\mathcal{A}_1(\mathbb{C}^2)$ to $e^{i\mathbf{a}\mathbf{z}}$
with $|\mathbf{a}| > 1$ are superoscillating and yield a supershift of $\Psi_{D,N}$ with both
the wave functions and the finite linear combinations converging uniformly on compact subsets of
$(0, \infty) \times \Omega$. -/
theorem psiWave_discrete_supershift (bc : BoundaryCond)
    {C : ℕ → ℕ → ℂ} {k : ℕ → ℕ → EuclideanSpace ℝ (Fin 2)}
    (hk : ∀ n j, j ≤ n → ‖k n j‖ ≤ 1) {a : EuclideanSpace ℝ (Fin 2)} (ha : 1 < ‖a‖)
    {F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ}
    (hF : ∀ n z, F n z = ∑ j ∈ Finset.range (n + 1),
      C n j * Complex.exp (Complex.I * cBilin (ofRealVec (k n j)) z))
    (htend : A1Tendsto F (fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec a) z))) :
    IsSuperoscillating F ∧
      (∀ {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}, 0 < t → x ∈ halfPlaneOmega → ∀ n,
        psiWave bc t x (F n) = ∑ j ∈ Finset.range (n + 1),
          C n j * psiWave bc t x (fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec (k n j)) z))) ∧
      AdmitsSupershift
        (fun k' (p : ↥(Ioi (0 : ℝ) ×ˢ halfPlaneOmega)) ↦
          psiWave bc p.1.1 p.1.2 (fun z ↦ Complex.exp (Complex.I * cBilin k' z)))
        (fun n (p : ↥(Ioi (0 : ℝ) ×ˢ halfPlaneOmega)) ↦
          psiWave bc p.1.1 p.1.2 (F n)) ∧
      (∀ {K : Set (ℝ × EuclideanSpace ℝ (Fin 2))}, IsCompact K →
        K ⊆ Ioi (0 : ℝ) ×ˢ halfPlaneOmega →
        TendstoUniformlyOn
          (fun n (p : ℝ × EuclideanSpace ℝ (Fin 2)) ↦ psiWave bc p.1 p.2 (F n))
          (fun p ↦ psiWave bc p.1 p.2 (fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec a) z)))
          atTop K ∧
        TendstoUniformlyOn
          (fun n (p : ℝ × EuclideanSpace ℝ (Fin 2)) ↦ ∑ j ∈ Finset.range (n + 1),
            C n j * psiWave bc p.1 p.2
              (fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec (k n j)) z)))
          (fun p ↦ psiWave bc p.1 p.2 (fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec a) z)))
          atTop K) := by
  let μ : ℕ → ComplexMeasure (EuclideanSpace ℝ (Fin 2)) := fun n ↦
    ∑ j ∈ Finset.range (n + 1), C n j • VectorMeasure.dirac (k n j) 1
  have hsum_dirac (n : ℕ) (g : EuclideanSpace ℝ (Fin 2) → ℂ) :
      (∫ᵛ k' in Metric.closedBall 0 (1 : ℝ), g k' ∂[ContinuousLinearMap.mul ℝ ℂ; μ n]) =
        ∑ j ∈ Finset.range (n + 1), C n j * g (k n j) := by
    let s : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    rw [← VectorMeasure.integral_indicator Metric.isClosed_closedBall.measurableSet]
    have hint : ∀ j ∈ Finset.range (n + 1),
        (C n j • VectorMeasure.dirac (k n j) (1 : ℂ)).Integrable (s.indicator g) := fun j _ ↦ by
      rw [VectorMeasure.Integrable, VectorMeasure.variation_smul, VectorMeasure.variation_dirac]
      simp only [eNorm_one, one_smul]
      rw [show (‖C n j‖₊ • Measure.dirac (k n j)) =
          (‖C n j‖₊ : ℝ≥0∞) • Measure.dirac (k n j) from rfl]
      exact (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    rw [VectorMeasure.integral_finsetSum_vectorMeasure hint]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hmem : k n j ∈ s := by
      simpa [s, Metric.mem_closedBall, dist_zero_right] using
        hk n j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [VectorMeasure.integral_smul_vectorMeasure_mul, VectorMeasure.integral_dirac,
      ContinuousLinearMap.mul_apply', mul_one, Set.indicator_of_mem hmem]
  have hrep : ∀ n z, F n z = ∫ᵛ k' in Metric.closedBall 0 (1 : ℝ),
      Complex.exp (Complex.I * cBilin (ofRealVec k') z)
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ n] := fun n z ↦ by
    rw [hF n z, hsum_dirac]
  have hpers := psiWave_time_persistence_eq bc zero_lt_one ha hrep htend
  have heq : ∀ {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}, 0 < t → x ∈ halfPlaneOmega → ∀ n,
      psiWave bc t x (F n) = ∑ j ∈ Finset.range (n + 1),
        C n j * psiWave bc t x (fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec (k n j)) z)) :=
    fun ht hx n ↦ by rw [hpers.2.1 ht hx n, hsum_dirac]
  refine ⟨?_, heq, hpers.1, fun hK hK_sub ↦ ⟨hpers.2.2 hK hK_sub, ?_⟩⟩
  · rw [isSuperoscillating_def]
    exact ⟨1, zero_lt_one, μ, a, ha, hrep, htend⟩
  · refine (hpers.2.2 hK hK_sub).congr (Eventually.of_forall fun n p hp ↦ ?_)
    exact heq (hK_sub hp).1 (hK_sub hp).2 n

/-! ### Non-Vacuity Witness (`stdSuperosc`) -/

/-- Non-vacuity of `psiWave_time_persistence`: for any `a > 1` and `(p₁, p₂) ≠ (0, 0)`, the
evolved wave functions $\Psi_{D,N}(t, \mathbf{x}; \mathrm{stdSuperosc}(a, p_1, p_2)_n)$ admit a
supershift on $(0, \infty) \times \Omega$. -/
theorem admitsSupershift_psiWave_stdSuperosc (bc : BoundaryCond) {a : ℝ} (ha : 1 < a)
    {p₁ p₂ : ℕ} (hp : p₁ ≠ 0 ∨ p₂ ≠ 0) :
    AdmitsSupershift
      (fun k (p : ↥(Ioi (0 : ℝ) ×ˢ halfPlaneOmega)) ↦
        psiWave bc p.1.1 p.1.2 (fun z ↦ Complex.exp (Complex.I * cBilin k z)))
      (fun n (p : ↥(Ioi (0 : ℝ) ×ˢ halfPlaneOmega)) ↦
        psiWave bc p.1.1 p.1.2 (stdSuperosc a p₁ p₂ n)) :=
  psiWave_time_persistence bc (isSuperoscillating_stdSuperosc ha hp)

end Papers.arxiv_2305_19715
