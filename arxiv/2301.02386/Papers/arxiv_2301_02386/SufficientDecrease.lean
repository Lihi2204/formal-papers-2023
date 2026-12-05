/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Bui, Zichao Di, "A Stochastic ADMM
   Algorithm for Large-Scale Ptychography with Weighted Difference of Anisotropic and Isotropic
   Total Variation", arXiv:2301.02386 (v1), https://arxiv.org/abs/2301.02386, DOI:
   https://doi.org/10.1088/1361-6420/ad2cfa. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02386.Boundedness

/-!
# Expected Sufficient Decrease Inequalities

One-step descent inequalities for every subproblem of the stochastic ADMM iteration
(`arXiv:2301.02386v1`, `main.tex`, Section 3 and Appendix B):

1. **Quadratic curvature & expected inner-product identities**:
   `norm_grad2D_sq_le_opNorm_laplacian2D`, `opNorm_laplacian2D_le_eight`, and
   conditional-expectation orthogonality `integral_inner_eq_of_condExp_ae_eq`.
2. **Expected sufficient decrease for `(ω, z)` (`Lemma \ref{lemma:sufficient_decrease}`)**:
   `expected_sufficient_decrease_omega` with Lipschitz constant `Lω = β₁ * N * C ^ 2` and
   `expected_sufficient_decrease_z` with `Lz = β₁ * N * C ^ 2 + β₂ * ‖laplacian2D n‖`.
3. **Deterministic `(u, v)` and dual `(Λ, y)` step identities**:
   `augLagrangian_u_succ_le`, `augLagrangian_v_succ_le`, `augLagrangian_lambda_succ_sub`,
   `augLagrangian_y_succ_sub`, and the combined one-step expectation inequality
   `integral_augLagrangian_succ_sub_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.02386v1`):
- Sufficient decrease `Lemma \ref{lemma:sufficient_decrease}` (`lines 554–561`, proof
  `lines 1068–1091`): `expected_sufficient_decrease_omega`, `expected_sufficient_decrease_z`.
- Stepwise `(u, v, Λ, y)` telescoping inequalities (`lines 1108–1146`):
  `augLagrangian_u_succ_le`, `augLagrangian_v_succ_le`, `augLagrangian_lambda_succ_sub`,
  `augLagrangian_y_succ_sub`, `integral_augLagrangian_succ_sub_le`.
-/

public section

open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Real Topology ENNReal NNReal

namespace Papers.arxiv_2301_02386

section SufficientDecrease

private lemma secondCountable_complex : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

private noncomputable def coordReCLM (dim : ℕ) (k : Fin dim) :
    EuclideanSpace ℂ (Fin dim) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun x ↦ (x k).re
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp }
  cont := Complex.continuous_re.comp (PiLp.continuous_apply 2 (fun _ ↦ ℂ) k)

private noncomputable def coordImCLM (dim : ℕ) (k : Fin dim) :
    EuclideanSpace ℂ (Fin dim) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun x ↦ (x k).im
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp }
  cont := Complex.continuous_im.comp (PiLp.continuous_apply 2 (fun _ ↦ ℂ) k)

/-- Conditional-expectation orthogonality in `EuclideanSpace ℂ (Fin dim)`: if `X` is
`m`-measurable, `μ[g | m] =ᵐ[μ] X`, and both are `L²`, then `∫ ⟪X, g⟫ = ∫ ‖X‖²`. -/
theorem integral_inner_eq_of_condExp_ae_eq {Ω₀ : Type*} [mΩ : MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsFiniteMeasure μ] {m : MeasurableSpace Ω₀} (hm : m ≤ mΩ)
    {dim : ℕ} {X g : Ω₀ → EuclideanSpace ℂ (Fin dim)}
    (hX_meas : Measurable[m] X)
    (hX_sq : Integrable (fun ω₀ ↦ ‖X ω₀‖ ^ 2) μ)
    (hg_meas : Measurable[mΩ] g)
    (hg_sq : Integrable (fun ω₀ ↦ ‖g ω₀‖ ^ 2) μ)
    (hce : μ[g | m] =ᵐ[μ] X) :
    ∫ ω₀, ⟪X ω₀, g ω₀⟫_ℝ ∂μ = ∫ ω₀, ‖X ω₀‖ ^ 2 ∂μ ∧
      Integrable (fun ω₀ ↦ ⟪X ω₀, g ω₀⟫_ℝ) μ := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  have : SecondCountableTopology (EuclideanSpace ℂ (Fin dim)) := inferInstance
  have : BorelSpace (EuclideanSpace ℂ (Fin dim)) := inferInstance
  have hg_aem : @AEStronglyMeasurable Ω₀ (EuclideanSpace ℂ (Fin dim)) _ mΩ mΩ g μ :=
    hg_meas.aestronglyMeasurable
  have hg_int : Integrable g μ := by
    refine ((integrable_const (1 : ℝ)).add hg_sq).mono hg_aem (ae_of_all _ fun ω₀ ↦ ?_)
    change ‖g ω₀‖ ≤ ‖(1 : ℝ) + ‖g ω₀‖ ^ 2‖
    rw [Real.norm_of_nonneg (add_nonneg zero_le_one (sq_nonneg _))]
    nlinarith [sq_nonneg (‖g ω₀‖ - 1 / 2)]
  have hinner_expand : ∀ x y : EuclideanSpace ℂ (Fin dim),
      ⟪x, y⟫_ℝ = ∑ k : Fin dim, ((x k).re * (y k).re + (x k).im * (y k).im) := fun x y ↦ by
    rw [inner_real_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Complex.mul_re]
  have hprod_int : ∀ T : EuclideanSpace ℂ (Fin dim) →L[ℝ] ℝ,
      (∀ x, |T x| ≤ ‖x‖) →
      Integrable (fun ω₀ ↦ T (X ω₀) * T (g ω₀)) μ ∧
        ∫ ω₀, T (X ω₀) * T (g ω₀) ∂μ = ∫ ω₀, (T (X ω₀)) ^ 2 ∂μ := fun T hT ↦ by
    have hTX_meas_m : StronglyMeasurable[m] (fun ω₀ ↦ T (X ω₀)) :=
      (T.continuous.measurable.comp hX_meas).stronglyMeasurable
    have hTX_meas : @AEStronglyMeasurable Ω₀ ℝ _ mΩ mΩ (fun ω₀ ↦ T (X ω₀)) μ :=
      (hTX_meas_m.mono hm).aestronglyMeasurable
    have hTg_meas : @AEStronglyMeasurable Ω₀ ℝ _ mΩ mΩ (fun ω₀ ↦ T (g ω₀)) μ :=
      (T.continuous.measurable.comp hg_meas).aestronglyMeasurable
    have hprod : Integrable (fun ω₀ ↦ T (X ω₀) * T (g ω₀)) μ := by
      refine ((hX_sq.add hg_sq).div_const 2).mono (hTX_meas.mul hTg_meas)
        (ae_of_all _ fun ω₀ ↦ ?_)
      change |T (X ω₀) * T (g ω₀)| ≤ ‖(‖X ω₀‖ ^ 2 + ‖g ω₀‖ ^ 2) / 2‖
      rw [Real.norm_of_nonneg (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_two),
        abs_mul]
      have hx := pow_le_pow_left₀ (abs_nonneg _) (hT (X ω₀)) 2
      have hy := pow_le_pow_left₀ (abs_nonneg _) (hT (g ω₀)) 2
      nlinarith [sq_nonneg (|T (X ω₀)| - |T (g ω₀)|), sq_abs (T (X ω₀)), sq_abs (T (g ω₀))]
    have hTg_int : Integrable (fun ω₀ ↦ T (g ω₀)) μ := T.integrable_comp hg_int
    have hce_T : μ[fun ω₀ ↦ T (g ω₀) | m] =ᵐ[μ] fun ω₀ ↦ T (X ω₀) := by
      filter_upwards [(T.comp_condExp_comm hg_int).symm, hce] with ω₀ h1 h2
      simp only [Function.comp_def] at h1 ⊢
      rw [h1, h2]
    have hce_mul : μ[fun ω₀ ↦ T (X ω₀) * T (g ω₀) | m] =ᵐ[μ] fun ω₀ ↦ (T (X ω₀)) ^ 2 := by
      have hpull := condExp_mul_of_stronglyMeasurable_left hTX_meas_m hprod hTg_int
      filter_upwards [hpull, hce_T] with ω₀ h1 h2
      change μ[fun ω₀ ↦ T (X ω₀) * T (g ω₀) | m] ω₀ =
        T (X ω₀) * μ[fun ω₀ ↦ T (g ω₀) | m] ω₀ at h1
      rw [h1, h2, sq]
    refine ⟨hprod, ?_⟩
    rw [← integral_condExp hm, integral_congr_ae hce_mul]
  have hre_ok : ∀ k : Fin dim,
      Integrable (fun ω₀ ↦ (X ω₀ k).re * (g ω₀ k).re) μ ∧
        ∫ ω₀, (X ω₀ k).re * (g ω₀ k).re ∂μ = ∫ ω₀, (X ω₀ k).re ^ 2 ∂μ := fun k ↦
    hprod_int (coordReCLM dim k) fun x ↦
      (Complex.abs_re_le_norm (x k)).trans (PiLp.norm_apply_le x k)
  have him_ok : ∀ k : Fin dim,
      Integrable (fun ω₀ ↦ (X ω₀ k).im * (g ω₀ k).im) μ ∧
        ∫ ω₀, (X ω₀ k).im * (g ω₀ k).im ∂μ = ∫ ω₀, (X ω₀ k).im ^ 2 ∂μ := fun k ↦
    hprod_int (coordImCLM dim k) fun x ↦
      (Complex.abs_im_le_norm (x k)).trans (PiLp.norm_apply_le x k)
  have hint_all : Integrable (fun ω₀ ↦ ⟪X ω₀, g ω₀⟫_ℝ) μ := by
    simp_rw [hinner_expand]
    exact integrable_finsetSum _ fun k _ ↦ (hre_ok k).1.add (him_ok k).1
  refine ⟨?_, hint_all⟩
  have hadd_int : ∀ k : Fin dim,
      Integrable (fun ω₀ ↦ (X ω₀ k).re * (g ω₀ k).re + (X ω₀ k).im * (g ω₀ k).im) μ :=
    fun k ↦ (hre_ok k).1.add (him_ok k).1
  simp_rw [hinner_expand]
  rw [integral_finsetSum Finset.univ fun k _ ↦ hadd_int k]
  have hnorm_expand : ∀ x : EuclideanSpace ℂ (Fin dim),
      ‖x‖ ^ 2 = ∑ k : Fin dim, ((x k).re ^ 2 + (x k).im ^ 2) := fun x ↦ by
    rw [norm_sq_eq_sum_norm_sq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre2_int : ∀ k : Fin dim, Integrable (fun ω₀ ↦ (X ω₀ k).re ^ 2) μ := fun k ↦ by
    refine hX_sq.mono (((coordReCLM dim k).continuous.measurable.comp
        (hX_meas.mono hm le_rfl)).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω₀ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((Complex.abs_re_le_norm (X ω₀ k)).trans (PiLp.norm_apply_le (X ω₀) k)) 2
  have him2_int : ∀ k : Fin dim, Integrable (fun ω₀ ↦ (X ω₀ k).im ^ 2) μ := fun k ↦ by
    refine hX_sq.mono (((coordImCLM dim k).continuous.measurable.comp
        (hX_meas.mono hm le_rfl)).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω₀ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((Complex.abs_im_le_norm (X ω₀ k)).trans (PiLp.norm_apply_le (X ω₀) k)) 2
  have hadd2_int : ∀ k : Fin dim, Integrable (fun ω₀ ↦ (X ω₀ k).re ^ 2 + (X ω₀ k).im ^ 2) μ :=
    fun k ↦ (hre2_int k).add (him2_int k)
  simp_rw [hnorm_expand]
  rw [integral_finsetSum Finset.univ fun k _ ↦ hadd2_int k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_add (hre_ok k).1 (him_ok k).1, (hre_ok k).2, (him_ok k).2,
    integral_add (hre2_int k) (him2_int k)]

/-- Quadratic bound `‖∇z‖² ≤ ‖Δ‖ ‖z‖²` via `laplacian2D_eq_neg_gradTranspose_comp_grad2D`. -/
theorem norm_grad2D_sq_le_opNorm_laplacian2D (n : ℕ) [NeZero n]
    (z : EuclideanSpace ℂ (Fin (n * n))) :
    ‖grad2D n z‖ ^ 2 ≤ ‖laplacian2D n‖ * ‖z‖ ^ 2 := by
  have h1 : ‖grad2D n z‖ ^ 2 = ⟪z, -laplacian2D n z⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_grad2D_eq_grad2DTranspose,
      laplacian2D_eq_neg_gradTranspose_comp_grad2D, neg_neg]
  rw [h1]
  calc ⟪z, -laplacian2D n z⟫_ℝ
      ≤ ‖z‖ * ‖-laplacian2D n z‖ := real_inner_le_norm _ _
    _ = ‖z‖ * ‖laplacian2D n z‖ := by rw [norm_neg]
    _ ≤ ‖z‖ * (‖laplacian2D n‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left ((laplacian2D n).le_opNorm z) (norm_nonneg z)
    _ = ‖laplacian2D n‖ * ‖z‖ ^ 2 := by ring

/-- Operator norm bound `‖laplacian2D n‖ ≤ 8`. -/
theorem opNorm_laplacian2D_le_eight (n : ℕ) [NeZero n] : ‖laplacian2D n‖ ≤ 8 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (norm_laplacian2D_le n)

private lemma integrable_augLagrangian_stage {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] (m n N : ℕ) [NeZero m] [NeZero n] (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ)
    {fu : Ω₀ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {fω : Ω₀ → EuclideanSpace ℂ (Fin (m * m))}
    {fv : Ω₀ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {fz : Ω₀ → EuclideanSpace ℂ (Fin (n * n))}
    {fΛ : Ω₀ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {fy : Ω₀ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    (hu : Measurable fu) (hω : Measurable fω) (hv : Measurable fv)
    (hz : Measurable fz) (hΛ : Measurable fΛ) (hy : Measurable fy)
    {C : ℝ}
    (hbdd : ∀ ω₀,
      |augLagrangian m n N metric S d lam α β₁ β₂
        (fu ω₀) (fω ω₀) (fv ω₀) (fz ω₀) (fΛ ω₀) (fy ω₀)| ≤ C) :
    Integrable (fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
      (fu ω₀) (fω ω₀) (fv ω₀) (fz ω₀) (fΛ ω₀) (fy ω₀)) μ :=
  Integrable.of_bound
    ((measurable_augLagrangian_admmPoint m n N metric S d lam α β₁ β₂).comp
      (measurable_admmPoint_mk hu hω hv hz hΛ hy)).aestronglyMeasurable
    C (ae_of_all _ fun ω₀ ↦ by rw [Real.norm_eq_abs]; exact hbdd ω₀)

private lemma integrable_augLagrangian_stage_ipm_ball {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsFiniteMeasure μ] (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N)
    (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    (tu : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {fω : Ω₀ → EuclideanSpace ℂ (Fin (m * m))}
    {fv : Ω₀ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {fz : Ω₀ → EuclideanSpace ℂ (Fin (n * n))}
    {fΛ : Ω₀ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {fy : Ω₀ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    (hu : Measurable (fun ω₀ ↦
      (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ tu ω₀).u))
    (hω : Measurable fω) (hv : Measurable fv) (hz : Measurable fz)
    (hΛ : Measurable fΛ) (hy : Measurable fy)
    (hu_bdd : ∀ ω₀, ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch pt₀ tu ω₀).u‖ ≤ M)
    (hω_bdd : ∀ ω₀, ‖fω ω₀‖ ≤ M) (hv_bdd : ∀ ω₀, ‖fv ω₀‖ ≤ M)
    (hz_bdd : ∀ ω₀, ‖fz ω₀‖ ≤ M) (hΛ_bdd : ∀ ω₀, ‖fΛ ω₀‖ ≤ M) (hy_bdd : ∀ ω₀, ‖fy ω₀‖ ≤ M) :
    Integrable (fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
      (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ tu ω₀).u
      (fω ω₀) (fv ω₀) (fz ω₀) (fΛ ω₀) (fy ω₀)) μ := by
  have hrMin_ex : ∃ rMin : ℝ, 0 < rMin ∧ ∀ ω₀,
      metric = .ipm → ∀ j k, d j k ≠ 0 →
        rMin ≤ ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂
          δω δz gOmega gZ batch pt₀ tu ω₀).u j k‖ := by
    cases metric with
    | agm => exact ⟨1, zero_lt_one, fun _ h ↦ by cases h⟩
    | ipm =>
      obtain ⟨rMin, hrMin, hlow⟩ := ipm_iter_norm_lower_bound m n N blind hc₀ S hd lam α hβ₁ β₂
        δω δz gOmega gZ batch pt₀ (hinit_ipm rfl)
      exact ⟨rMin, hrMin, fun ω₀ _ j k hdk ↦ hlow tu ω₀ j k hdk⟩
  obtain ⟨rMin, hrMin_pos, hrMin_low⟩ := hrMin_ex
  let B_ball : ℝ :=
    (∑ j : Fin N, ∑ k : Fin (m * m),
      (1 / 2 * (M + Real.sqrt |d j k|) ^ 2 + 1 / 2 * M ^ 2 +
        |d j k| * max (|Real.log (rMin ^ 2)|) (|Real.log ((M + 1) ^ 2)|))) +
    (N : ℝ) * (M * (M + M ^ 2) + β₁ / 2 * (M + M ^ 2) ^ 2) +
    |lam| * (1 + |α|) * Real.sqrt (2 * (n * n : ℕ)) * M +
    M * (M + Real.sqrt 8 * M) + β₂ / 2 * (M + Real.sqrt 8 * M) ^ 2
  refine integrable_augLagrangian_stage m n N metric S d lam α β₁ β₂ hu hω hv hz hΛ hy
    (C := B_ball) fun ω₀ ↦ ?_
  exact augLagrangian_abs_le m n N metric S hS d lam α β₁ β₂ hβ₁ hβ₂ hrMin_pos hM
    (hu_bdd ω₀) (hω_bdd ω₀) (hv_bdd ω₀) (hz_bdd ω₀) (hΛ_bdd ω₀) (hy_bdd ω₀) (hrMin_low ω₀)

private lemma measurable_admmPoint_components {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {m n N : ℕ} {f : Ω₀ → ADMMPoint m n N} (hf : Measurable f) :
    Measurable (fun ω₀ ↦ (f ω₀).ω) ∧ Measurable (fun ω₀ ↦ (f ω₀).v) ∧
      Measurable (fun ω₀ ↦ (f ω₀).z) ∧ Measurable (fun ω₀ ↦ (f ω₀).Λ) ∧
      Measurable (fun ω₀ ↦ (f ω₀).y) :=
  ⟨measurable_admmPoint_ω.comp hf, measurable_admmPoint_v.comp hf,
   measurable_admmPoint_z.comp hf, measurable_admmPoint_Λ.comp hf,
   measurable_admmPoint_y.comp hf⟩

/-- Measurability of `gradOmegaAugLagrangian` from measurable component maps, avoiding `ADMMPoint`
`BorelSpace` reductions. -/
theorem measurable_gradOmegaAugLagrangian_of_components {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ)
    {fu : Ω₀ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {fω : Ω₀ → EuclideanSpace ℂ (Fin (m * m))}
    {fz : Ω₀ → EuclideanSpace ℂ (Fin (n * n))}
    {fΛ : Ω₀ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    (hu : Measurable fu) (hω : Measurable fω)
    (hz : Measurable fz) (hΛ : Measurable fΛ) :
    Measurable (fun ω₀ ↦
      gradOmegaAugLagrangian m n N S β₁ (fu ω₀) (fω ω₀) (fz ω₀) (fΛ ω₀)) := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  have : SecondCountableTopology (EuclideanSpace ℂ (Fin (m * m))) := inferInstance
  have : BorelSpace (EuclideanSpace ℂ (Fin (m * m))) := inferInstance
  have hfn : (fun ω₀ ↦ gradOmegaAugLagrangian m n N S β₁ (fu ω₀) (fω ω₀) (fz ω₀) (fΛ ω₀)) =
      fun ω₀ ↦ -∑ j : Fin N, β₁ • vecMul (vecConj (maskMul (S j) (fz ω₀)))
        ((dftEquiv m).symm (fu ω₀ j + β₁⁻¹ • fΛ ω₀ j) -
          probeMaskMul (S j) (fω ω₀) (fz ω₀)) := by
    funext ω₀; exact gradOmegaAugLagrangian_def m n N S β₁ _ _ _ _
  rw [hfn]
  refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).neg
  have huj : Measurable (fun ω₀ ↦ fu ω₀ j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) j).measurable.comp hu
  have hΛj : Measurable (fun ω₀ ↦ fΛ ω₀ j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) j).measurable.comp hΛ
  have hdft : Measurable (fun ω₀ ↦ (dftEquiv m).symm (fu ω₀ j + β₁⁻¹ • fΛ ω₀ j)) :=
    (dftEquiv m).symm.continuous.measurable.comp (huj.add (hΛj.const_smul β₁⁻¹))
  have hmask : Measurable (fun ω₀ ↦ maskMul (S j) (fz ω₀)) :=
    (maskMul (S j)).continuous.measurable.comp hz
  have hprobe : Measurable (fun ω₀ ↦ probeMaskMul (S j) (fω ω₀) (fz ω₀)) := by
    change Measurable (fun ω₀ ↦ WithLp.toLp 2 fun p : Fin (m * m) ↦
      fω ω₀ p * maskMul (S j) (fz ω₀) p)
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun p ↦ ?_)
    exact ((PiLp.continuous_apply 2 (fun _ : Fin (m * m) ↦ ℂ) p).measurable.comp hω).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin (m * m) ↦ ℂ) p).measurable.comp hmask)
  have hdiff : Measurable (fun ω₀ ↦
      (dftEquiv m).symm (fu ω₀ j + β₁⁻¹ • fΛ ω₀ j) - probeMaskMul (S j) (fω ω₀) (fz ω₀)) :=
    hdft.sub hprobe
  have hconj : Measurable (fun ω₀ ↦ vecConj (maskMul (S j) (fz ω₀))) := by
    change Measurable (fun ω₀ ↦ WithLp.toLp 2 fun p : Fin (m * m) ↦
      star (maskMul (S j) (fz ω₀) p))
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun p ↦ ?_)
    exact continuous_star.measurable.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin (m * m) ↦ ℂ) p).measurable.comp hmask)
  have hvec : Measurable (fun ω₀ ↦ vecMul (vecConj (maskMul (S j) (fz ω₀)))
      ((dftEquiv m).symm (fu ω₀ j + β₁⁻¹ • fΛ ω₀ j) - probeMaskMul (S j) (fω ω₀) (fz ω₀))) := by
    change Measurable (fun ω₀ ↦ WithLp.toLp 2 fun p : Fin (m * m) ↦
      vecConj (maskMul (S j) (fz ω₀)) p *
        ((dftEquiv m).symm (fu ω₀ j + β₁⁻¹ • fΛ ω₀ j) -
          probeMaskMul (S j) (fω ω₀) (fz ω₀)) p)
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun p ↦ ?_)
    exact ((PiLp.continuous_apply 2 (fun _ : Fin (m * m) ↦ ℂ) p).measurable.comp hconj).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin (m * m) ↦ ℂ) p).measurable.comp hdiff)
  exact hvec.const_smul β₁

/-- Measurability of `gradZAugLagrangian` from measurable component maps, avoiding `ADMMPoint`
`BorelSpace` reductions. -/
theorem measurable_gradZAugLagrangian_of_components {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ β₂ : ℝ)
    {fu : Ω₀ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {fω : Ω₀ → EuclideanSpace ℂ (Fin (m * m))}
    {fv : Ω₀ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {fz : Ω₀ → EuclideanSpace ℂ (Fin (n * n))}
    {fΛ : Ω₀ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {fy : Ω₀ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    (hu : Measurable fu) (hω : Measurable fω) (hv : Measurable fv)
    (hz : Measurable fz) (hΛ : Measurable fΛ) (hy : Measurable fy) :
    Measurable (fun ω₀ ↦
      gradZAugLagrangian m n N S β₁ β₂ (fu ω₀) (fω ω₀) (fv ω₀) (fz ω₀) (fΛ ω₀) (fy ω₀)) := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  have : SecondCountableTopology (EuclideanSpace ℂ (Fin (m * m))) := inferInstance
  have : BorelSpace (EuclideanSpace ℂ (Fin (m * m))) := inferInstance
  have : SecondCountableTopology (EuclideanSpace ℂ (Fin (n * n))) := inferInstance
  have : BorelSpace (EuclideanSpace ℂ (Fin (n * n))) := inferInstance
  have hterm : ∀ j : Fin N, Measurable (fun ω₀ ↦
      probeMaskAdjMul (S j) (fω ω₀)
        ((dftEquiv m).symm (fu ω₀ j + β₁⁻¹ • fΛ ω₀ j) -
          probeMaskMul (S j) (fω ω₀) (fz ω₀))) := fun j ↦ by
    have huj : Measurable (fun ω₀ ↦ fu ω₀ j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) j).measurable.comp
        hu
    have hΛj : Measurable (fun ω₀ ↦ fΛ ω₀ j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) j).measurable.comp
        hΛ
    have hdft : Measurable (fun ω₀ ↦ (dftEquiv m).symm (fu ω₀ j + β₁⁻¹ • fΛ ω₀ j)) :=
      (dftEquiv m).symm.continuous.measurable.comp (huj.add (hΛj.const_smul β₁⁻¹))
    have hmask : Measurable (fun ω₀ ↦ maskMul (S j) (fz ω₀)) :=
      (maskMul (S j)).continuous.measurable.comp hz
    have hprobe : Measurable (fun ω₀ ↦ probeMaskMul (S j) (fω ω₀) (fz ω₀)) := by
      change Measurable (fun ω₀ ↦ WithLp.toLp 2 fun p : Fin (m * m) ↦
        fω ω₀ p * maskMul (S j) (fz ω₀) p)
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun p ↦ ?_)
      exact ((PiLp.continuous_apply 2 (fun _ : Fin (m * m) ↦ ℂ) p).measurable.comp hω).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin (m * m) ↦ ℂ) p).measurable.comp hmask)
    have hdiff := hdft.sub hprobe
    have hvec : Measurable (fun ω₀ ↦ vecMul (vecConj (fω ω₀))
        ((dftEquiv m).symm (fu ω₀ j + β₁⁻¹ • fΛ ω₀ j) -
          probeMaskMul (S j) (fω ω₀) (fz ω₀))) := by
      change Measurable (fun ω₀ ↦ WithLp.toLp 2 fun p : Fin (m * m) ↦
        star (fω ω₀ p) *
          ((dftEquiv m).symm (fu ω₀ j + β₁⁻¹ • fΛ ω₀ j) -
            probeMaskMul (S j) (fω ω₀) (fz ω₀)) p)
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun p ↦ ?_)
      have h1 := continuous_star.measurable.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin (m * m) ↦ ℂ) p).measurable.comp hω)
      have h2 := (PiLp.continuous_apply 2 (fun _ : Fin (m * m) ↦ ℂ) p).measurable.comp hdiff
      exact h1.mul h2
    have hfin : (fun ω₀ ↦ probeMaskAdjMul (S j) (fω ω₀)
        ((dftEquiv m).symm (fu ω₀ j + β₁⁻¹ • fΛ ω₀ j) -
          probeMaskMul (S j) (fω ω₀) (fz ω₀))) =
        fun ω₀ ↦ maskTransposeMul (S j) (vecMul (vecConj (fω ω₀))
          ((dftEquiv m).symm (fu ω₀ j + β₁⁻¹ • fΛ ω₀ j) -
            probeMaskMul (S j) (fω ω₀) (fz ω₀))) := rfl
    rw [hfin]
    exact (maskTransposeMul (S j)).continuous.measurable.comp hvec
  have hv_comb : Measurable (fun ω₀ ↦ grad2DTranspose n (fv ω₀ + β₂⁻¹ • fy ω₀)) := by
    have hvy_eq : (fun ω₀ ↦ fv ω₀ + β₂⁻¹ • fy ω₀) = fun ω₀ ↦ WithLp.toLp 2 fun c : Fin 2 ↦
        WithLp.toLp 2 fun q : Fin (n * n) ↦ fv ω₀ c q + ((β₂⁻¹ : ℝ) : ℂ) * fy ω₀ c q := by
      ext ω₀ c q; simp [Complex.real_smul]
    have hvy_m : Measurable (fun ω₀ ↦ WithLp.toLp 2 fun c : Fin 2 ↦
        WithLp.toLp 2 fun q : Fin (n * n) ↦ fv ω₀ c q + ((β₂⁻¹ : ℝ) : ℂ) * fy ω₀ c q) := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun c ↦ ?_)
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun q ↦ ?_)
      have hvc := ((PiLp.continuous_apply 2 (fun _ : Fin (n * n) ↦ ℂ) q).comp
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))
          c)).measurable.comp hv
      have hyc := ((PiLp.continuous_apply 2 (fun _ : Fin (n * n) ↦ ℂ) q).comp
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))
          c)).measurable.comp hy
      exact hvc.add (measurable_const.mul hyc)
    rw [← hvy_eq] at hvy_m
    exact (grad2DTranspose n).continuous.measurable.comp hvy_m
  have hlap := (laplacian2D n).continuous.measurable.comp hz
  have hfn : (fun ω₀ ↦
      gradZAugLagrangian m n N S β₁ β₂ (fu ω₀) (fω ω₀) (fv ω₀) (fz ω₀) (fΛ ω₀) (fy ω₀)) =
      fun ω₀ ↦ (-∑ j : Fin N, β₁ • probeMaskAdjMul (S j) (fω ω₀)
        ((dftEquiv m).symm (fu ω₀ j + β₁⁻¹ • fΛ ω₀ j) -
          probeMaskMul (S j) (fω ω₀) (fz ω₀))) -
        β₂ • (grad2DTranspose n (fv ω₀ + β₂⁻¹ • fy ω₀) + laplacian2D n (fz ω₀)) := by
    funext ω₀; exact gradZAugLagrangian_def m n N S β₁ β₂ _ _ _ _ _ _
  rw [hfn]
  have hleft : Measurable (fun ω₀ ↦ -∑ j : Fin N, β₁ • probeMaskAdjMul (S j) (fω ω₀)
      ((dftEquiv m).symm (fu ω₀ j + β₁⁻¹ • fΛ ω₀ j) -
        probeMaskMul (S j) (fω ω₀) (fz ω₀))) :=
    (Finset.measurable_sum Finset.univ fun j _ ↦ (hterm j).const_smul β₁).neg
  exact hleft.sub ((hv_comb.add hlap).const_smul β₂)

/-- Expected one-step sufficient decrease for the `ω`-subproblem in the blind algorithm
(`blind = true`) with Lipschitz constant `Lω = β₁ * N * C ^ 2` (for `C > 0` bounding
`‖ω^t‖, ‖z^t‖`). -/
theorem expected_sufficient_decrease_omega {Ω₀ : Type*} [mΩ : MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsFiniteMeasure μ] (m n N : ℕ) [NeZero m] [NeZero n] [NeZero N]
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    {A₁ A₂ A₃ : ℝ}
    (hassume : StochasticGradAssumption μ m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch hbatch pt₀ A₁ A₂ A₃)
    {C R_dual : ℝ} (hC : 0 < C) (hRd : 0 ≤ R_dual)
    (hbdd_primal : ∀ t ω₀,
      ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω‖ ≤ C ∧
        ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z‖ ≤ C)
    (hsum_dual : ∀ ω₀,
      Summable (fun t ↦
        ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2) ∧
      (∑' t,
        (‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2))
        ≤ R_dual)
    {σ : ℝ} (hvar : ∀ t,
      μ[fun ω₀ ↦
        let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
        let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
        ‖gOmega t (batch t ω₀) pt1.u pt.ω pt.v pt.z pt.Λ pt.y‖ ^ 2 |
        omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t]
        ≤ᵐ[μ]
      fun ω₀ ↦
        let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
        let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
        ‖gradOmegaAugLagrangian m n N S β₁ pt1.u pt.ω pt.z pt.Λ‖ ^ 2 + σ ^ 2)
    (t : ℕ) :
    let Lω : ℝ := β₁ * (N : ℝ) * C ^ 2
    0 < Lω ∧
      (∫ ω₀,
        let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
        let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
        augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt1.ω pt.v pt.z pt.Λ pt.y ∂μ) -
      (∫ ω₀,
        let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
        let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
        augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt.ω pt.v pt.z pt.Λ pt.y ∂μ) ≤
      ((-2 * δω t + Lω * δω t ^ 2) / 2) *
        (∫ ω₀,
          let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
          let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
            (t + 1) ω₀
          ‖gradOmegaAugLagrangian m n N S β₁ pt1.u pt.ω pt.z pt.Λ‖ ^ 2 ∂μ) +
        Lω * δω t ^ 2 * σ ^ 2 / 2 * μ.real Set.univ := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  let Lω : ℝ := β₁ * (N : ℝ) * C ^ 2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hLω_pos : 0 < Lω := by positivity
  refine ⟨hLω_pos, ?_⟩
  let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  obtain ⟨M, B, G, _, hM_pos, _, _, _, hpt_bdd, _, hBG, _⟩ :=
    bounded_iterates_and_variance m n N true hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
      δω δz gOmega gZ batch hbatch pt₀ hinit_ipm hassume hC.le hRd hbdd_primal hsum_dual
  let L_old : Ω₀ → ℝ := fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
    (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y
  let L_new : Ω₀ → ℝ := fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
    (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run t ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y
  let X : Ω₀ → EuclideanSpace ℂ (Fin (m * m)) := fun ω₀ ↦
    gradOmegaAugLagrangian m n N S β₁ (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).z (run t ω₀).Λ
  let g : Ω₀ → EuclideanSpace ℂ (Fin (m * m)) := fun ω₀ ↦
    gOmega t (batch t ω₀) (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).v
      (run t ω₀).z (run t ω₀).Λ (run t ω₀).y
  have hrun_t := (measurable_admmRun_batchFiltration m n N true c₀ metric S d lam α β₁ β₂ δω δz
    hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ t).mono
    ((batchFiltration batch hbatch).le t) le_rfl
  have hrun_t1 := (measurable_admmRun_batchFiltration m n N true c₀ metric S d lam α β₁ β₂ δω δz
    hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ (t + 1)).mono
    ((batchFiltration batch hbatch).le (t + 1)) le_rfl
  have hL_old_int : Integrable L_old μ :=
    integrable_augLagrangian_stage m n N metric S d lam α β₁ β₂
      (measurable_admmPoint_u.comp hrun_t1) (measurable_admmPoint_ω.comp hrun_t)
      (measurable_admmPoint_v.comp hrun_t) (measurable_admmPoint_z.comp hrun_t)
      (measurable_admmPoint_Λ.comp hrun_t) (measurable_admmPoint_y.comp hrun_t)
      fun ω₀ ↦ (hBG t ω₀).1
  have hL_new_int : Integrable L_new μ :=
    integrable_augLagrangian_stage_ipm_ball m n N true hc₀ metric S hS hd hβ₁ hβ₂ δω δz
      gOmega gZ batch pt₀ hinit_ipm (t + 1) hM_pos.le
      (measurable_admmPoint_u.comp hrun_t1) (measurable_admmPoint_ω.comp hrun_t1)
      (measurable_admmPoint_v.comp hrun_t) (measurable_admmPoint_z.comp hrun_t)
      (measurable_admmPoint_Λ.comp hrun_t) (measurable_admmPoint_y.comp hrun_t)
      (fun ω₀ ↦ (hpt_bdd (t + 1) ω₀).1) (fun ω₀ ↦ (hpt_bdd (t + 1) ω₀).2.1)
      (fun ω₀ ↦ (hpt_bdd t ω₀).2.2.1) (fun ω₀ ↦ (hpt_bdd t ω₀).2.2.2.1)
      (fun ω₀ ↦ (hpt_bdd t ω₀).2.2.2.2.1) (fun ω₀ ↦ (hpt_bdd t ω₀).2.2.2.2.2)
  have hpt_step : ∀ ω₀, L_new ω₀ - L_old ω₀ ≤
      -δω t * ⟪X ω₀, g ω₀⟫_ℝ + Lω * δω t ^ 2 / 2 * ‖g ω₀‖ ^ 2 := fun ω₀ ↦ by
    have hdiff := augLagrangian_omega_sub_eq m n N metric S d lam α (β₂ := β₂) hβ₁.ne'
      (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run t ω₀).ω (run t ω₀).v (run t ω₀).z
      (run t ω₀).Λ (run t ω₀).y
    have hω_step : (run (t + 1) ω₀).ω - (run t ω₀).ω = -(δω t • g ω₀) := by
      dsimp only [run, g]
      rw [admmRun_succ, admmStep_ω]
      simp only [↓reduceIte]
      abel
    have hquad : β₁ / 2 * ∑ j : Fin N,
        ‖vecMul ((run (t + 1) ω₀).ω - (run t ω₀).ω) (maskMul (S j) (run t ω₀).z)‖ ^ 2 ≤
        Lω * δω t ^ 2 / 2 * ‖g ω₀‖ ^ 2 := by
      have hj_le : ∀ j : Fin N,
          ‖vecMul ((run (t + 1) ω₀).ω - (run t ω₀).ω) (maskMul (S j) (run t ω₀).z)‖ ^ 2 ≤
            C ^ 2 * (δω t ^ 2 * ‖g ω₀‖ ^ 2) := fun j ↦ by
        rw [vecMul_comm]
        have h1 := norm_vecMul_le_linfNorm_mul (maskMul (S j) (run t ω₀).z)
          ((run (t + 1) ω₀).ω - (run t ω₀).ω)
        have hlinf : linfNorm (maskMul (S j) (run t ω₀).z) ≤ C :=
          ((hS j).linfNorm_maskMul_le _).trans ((linfNorm_le_norm _).trans (hbdd_primal t ω₀).2)
        have hstep_norm : ‖(run (t + 1) ω₀).ω - (run t ω₀).ω‖ ^ 2 = δω t ^ 2 * ‖g ω₀‖ ^ 2 := by
          rw [hω_step, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        calc ‖vecMul (maskMul (S j) (run t ω₀).z) ((run (t + 1) ω₀).ω - (run t ω₀).ω)‖ ^ 2
            ≤ (C * ‖(run (t + 1) ω₀).ω - (run t ω₀).ω‖) ^ 2 := by
              refine pow_le_pow_left₀ (norm_nonneg _) (h1.trans ?_) 2
              exact mul_le_mul_of_nonneg_right hlinf (norm_nonneg _)
          _ = C ^ 2 * (δω t ^ 2 * ‖g ω₀‖ ^ 2) := by rw [mul_pow, hstep_norm]
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hj_le j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (half_pos hβ₁).le
      dsimp only [Lω]
      linarith
    have hinn : ⟪X ω₀, (run (t + 1) ω₀).ω - (run t ω₀).ω⟫_ℝ = -δω t * ⟪X ω₀, g ω₀⟫_ℝ := by
      rw [hω_step, inner_neg_right, real_inner_smul_right]; ring
    change L_new ω₀ - L_old ω₀ ≤ _
    dsimp only [L_new, L_old, X] at hdiff hinn ⊢
    rw [hdiff, hinn]
    linarith
  have hmStep_le : omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch hbatch pt₀ t ≤ mΩ :=
    omegaStepSigma_le m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t
  have hX_meas : Measurable[omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch hbatch pt₀ t] X := by
    have hpt_m : Measurable[omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz
        gOmega gZ batch hbatch pt₀ t] (run t) :=
      (measurable_admmRun_batchFiltration m n N true c₀ metric S d lam α β₁ β₂ δω δz
        hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ t).mono
        (batchFiltration_le_omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ
          batch hbatch pt₀ t) le_rfl
    have hu1_m : Measurable[omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz
        gOmega gZ batch hbatch pt₀ t] (fun ω₀ ↦ (run (t + 1) ω₀).u) :=
      measurable_u_succ_omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz
        hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ t
    have hc := @measurable_admmPoint_components Ω₀
      (omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t)
      m n N (run t) hpt_m
    exact @measurable_gradOmegaAugLagrangian_of_components Ω₀
      (omegaStepSigma m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t)
      m n N _ S β₁ _ _ _ _ hu1_m hc.1 hc.2.2.1 hc.2.2.2.1
  have hX_sq : Integrable (fun ω₀ ↦ ‖X ω₀‖ ^ 2) μ :=
    Integrable.of_bound
      (((hX_meas.mono hmStep_le le_rfl).norm.pow_const 2)).aestronglyMeasurable G
      (ae_of_all _ fun ω₀ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hBG t ω₀).2.2.2.1)
  have hg_meas : Measurable g := by
    have hmap : Measurable (fun p : Finset (Fin N) × ADMMPoint m n N ↦
        gOmega t p.1 p.2.u p.2.ω p.2.v p.2.z p.2.Λ p.2.y) :=
      measurable_from_prod_countable_right fun B ↦ hassume.measurable_gOmega t B
    exact hmap.comp ((hbatch t).prodMk (measurable_admmPoint_mk
      (measurable_admmPoint_u.comp hrun_t1) (measurable_admmPoint_ω.comp hrun_t)
      (measurable_admmPoint_v.comp hrun_t) (measurable_admmPoint_z.comp hrun_t)
      (measurable_admmPoint_Λ.comp hrun_t) (measurable_admmPoint_y.comp hrun_t)))
  have hg_sq : Integrable (fun ω₀ ↦ ‖g ω₀‖ ^ 2) μ := hassume.integrable_sq_gOmega t
  obtain ⟨hinn_eq, hinn_int⟩ := integral_inner_eq_of_condExp_ae_eq hmStep_le hX_meas hX_sq
    hg_meas hg_sq (hassume.unbiased_omega t)
  have hvar_int : ∫ ω₀, ‖g ω₀‖ ^ 2 ∂μ ≤
      (∫ ω₀, ‖X ω₀‖ ^ 2 ∂μ) + σ ^ 2 * μ.real Set.univ := by
    have hce_int : Integrable (μ[fun ω₀ ↦ ‖g ω₀‖ ^ 2 | omegaStepSigma m n N true c₀ metric S d
        lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t]) μ := integrable_condExp
    have hrhs_int : Integrable (fun ω₀ ↦ ‖X ω₀‖ ^ 2 + σ ^ 2) μ := hX_sq.add (integrable_const _)
    have hmono := integral_mono_ae hce_int hrhs_int (hvar t)
    rw [integral_condExp hmStep_le, integral_add hX_sq (integrable_const _),
      integral_const, smul_eq_mul, mul_comm (μ.real Set.univ)] at hmono
    exact hmono
  have hint_rhs : Integrable (fun ω₀ ↦ -δω t * ⟪X ω₀, g ω₀⟫_ℝ + Lω * δω t ^ 2 / 2 * ‖g ω₀‖ ^ 2) μ :=
    (hinn_int.const_mul (-δω t)).add (hg_sq.const_mul (Lω * δω t ^ 2 / 2))
  have hint_le := integral_mono (hL_new_int.sub hL_old_int) hint_rhs hpt_step
  change (∫ ω₀, L_new ω₀ - L_old ω₀ ∂μ) ≤
      ∫ ω₀, (-δω t * ⟪X ω₀, g ω₀⟫_ℝ) + (Lω * δω t ^ 2 / 2 * ‖g ω₀‖ ^ 2) ∂μ at hint_le
  rw [integral_sub hL_new_int hL_old_int,
    integral_add (hinn_int.const_mul (-δω t)) (hg_sq.const_mul (Lω * δω t ^ 2 / 2)),
    integral_const_mul, integral_const_mul, hinn_eq] at hint_le
  have hquad_mul := mul_le_mul_of_nonneg_left hvar_int (show 0 ≤ Lω * δω t ^ 2 / 2 by positivity)
  linarith

/-- Expected one-step sufficient decrease for the `z`-subproblem with Lipschitz constant
`Lz = β₁ * N * C ^ 2 + β₂ * ‖laplacian2D n‖`. -/
theorem expected_sufficient_decrease_z {Ω₀ : Type*} [mΩ : MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsFiniteMeasure μ] (m n N : ℕ) [NeZero m] [NeZero n] [NeZero N]
    (blind : Bool) {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    {A₁ A₂ A₃ : ℝ}
    (hassume : StochasticGradAssumption μ m n N blind c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch hbatch pt₀ A₁ A₂ A₃)
    {C R_dual : ℝ} (hC : 0 < C) (hRd : 0 ≤ R_dual)
    (hbdd_primal : ∀ t ω₀,
      ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω‖ ≤ C ∧
        ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z‖ ≤ C)
    (hsum_dual : ∀ ω₀,
      Summable (fun t ↦
        ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2) ∧
      (∑' t,
        (‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2))
        ≤ R_dual)
    {σ : ℝ} (hvar : ∀ t,
      μ[fun ω₀ ↦
        let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
        let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
          (t + 1) ω₀
        ‖gZ t (batch t ω₀) pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y‖ ^ 2 |
        zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t]
        ≤ᵐ[μ]
      fun ω₀ ↦
        let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
        let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
          (t + 1) ω₀
        ‖gradZAugLagrangian m n N S β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y‖ ^ 2 + σ ^ 2)
    (t : ℕ) :
    let Lz : ℝ := β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖
    0 < Lz ∧
      (∫ ω₀,
        let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
        let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
          (t + 1) ω₀
        augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt1.ω pt1.v pt1.z pt.Λ pt.y ∂μ) -
      (∫ ω₀,
        let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
        let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
          (t + 1) ω₀
        augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y ∂μ) ≤
      ((-2 * δz t + Lz * δz t ^ 2) / 2) *
        (∫ ω₀,
          let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
          let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
            (t + 1) ω₀
          ‖gradZAugLagrangian m n N S β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y‖ ^ 2 ∂μ) +
        Lz * δz t ^ 2 * σ ^ 2 / 2 * μ.real Set.univ := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  let Lz : ℝ := β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hLz_pos : 0 < Lz := by
    have h1 : 0 < β₁ * (N : ℝ) * C ^ 2 := by positivity
    have h2 : 0 ≤ β₂ * ‖laplacian2D n‖ := mul_nonneg hβ₂.le (norm_nonneg _)
    linarith
  refine ⟨hLz_pos, ?_⟩
  let run := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  obtain ⟨M, B, G, _, hM_pos, _, _, _, hpt_bdd, _, hBG, _⟩ :=
    bounded_iterates_and_variance m n N blind hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
      δω δz gOmega gZ batch hbatch pt₀ hinit_ipm hassume hC.le hRd hbdd_primal hsum_dual
  let L_old : Ω₀ → ℝ := fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
    (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v (run t ω₀).z
    (run t ω₀).Λ (run t ω₀).y
  let L_new : Ω₀ → ℝ := fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
    (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v (run (t + 1) ω₀).z
    (run t ω₀).Λ (run t ω₀).y
  let X : Ω₀ → EuclideanSpace ℂ (Fin (n * n)) := fun ω₀ ↦
    gradZAugLagrangian m n N S β₁ β₂ (run (t + 1) ω₀).u (run (t + 1) ω₀).ω
      (run (t + 1) ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y
  let g : Ω₀ → EuclideanSpace ℂ (Fin (n * n)) := fun ω₀ ↦
    gZ t (batch t ω₀) (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
      (run t ω₀).z (run t ω₀).Λ (run t ω₀).y
  have hrun_t := (measurable_admmRun_batchFiltration m n N blind c₀ metric S d lam α β₁ β₂ δω δz
    hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ t).mono
    ((batchFiltration batch hbatch).le t) le_rfl
  have hrun_t1 := (measurable_admmRun_batchFiltration m n N blind c₀ metric S d lam α β₁ β₂ δω δz
    hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ (t + 1)).mono
    ((batchFiltration batch hbatch).le (t + 1)) le_rfl
  have hL_old_int : Integrable L_old μ :=
    integrable_augLagrangian_stage m n N metric S d lam α β₁ β₂
      (measurable_admmPoint_u.comp hrun_t1) (measurable_admmPoint_ω.comp hrun_t1)
      (measurable_admmPoint_v.comp hrun_t1) (measurable_admmPoint_z.comp hrun_t)
      (measurable_admmPoint_Λ.comp hrun_t) (measurable_admmPoint_y.comp hrun_t)
      fun ω₀ ↦ (hBG t ω₀).2.1
  have hL_new_int : Integrable L_new μ :=
    integrable_augLagrangian_stage_ipm_ball m n N blind hc₀ metric S hS hd hβ₁ hβ₂ δω δz
      gOmega gZ batch pt₀ hinit_ipm (t + 1) hM_pos.le
      (measurable_admmPoint_u.comp hrun_t1) (measurable_admmPoint_ω.comp hrun_t1)
      (measurable_admmPoint_v.comp hrun_t1) (measurable_admmPoint_z.comp hrun_t1)
      (measurable_admmPoint_Λ.comp hrun_t) (measurable_admmPoint_y.comp hrun_t)
      (fun ω₀ ↦ (hpt_bdd (t + 1) ω₀).1) (fun ω₀ ↦ (hpt_bdd (t + 1) ω₀).2.1)
      (fun ω₀ ↦ (hpt_bdd (t + 1) ω₀).2.2.1) (fun ω₀ ↦ (hpt_bdd (t + 1) ω₀).2.2.2.1)
      (fun ω₀ ↦ (hpt_bdd t ω₀).2.2.2.2.1) (fun ω₀ ↦ (hpt_bdd t ω₀).2.2.2.2.2)
  have hpt_step : ∀ ω₀, L_new ω₀ - L_old ω₀ ≤
      -δz t * ⟪X ω₀, g ω₀⟫_ℝ + Lz * δz t ^ 2 / 2 * ‖g ω₀‖ ^ 2 := fun ω₀ ↦ by
    have hdiff := augLagrangian_z_sub_eq m n N metric S d lam α hβ₁.ne' hβ₂.ne'
      (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v (run (t + 1) ω₀).z (run t ω₀).z
      (run t ω₀).Λ (run t ω₀).y
    have hz_step : (run (t + 1) ω₀).z - (run t ω₀).z = -(δz t • g ω₀) := by
      dsimp only [run, g]
      rw [admmRun_succ, admmStep_z]
      dsimp only
      abel
    have hstep_norm : ‖(run (t + 1) ω₀).z - (run t ω₀).z‖ ^ 2 = δz t ^ 2 * ‖g ω₀‖ ^ 2 := by
      rw [hz_step, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hquad1 : β₁ / 2 * ∑ j : Fin N,
        ‖probeMaskMul (S j) (run (t + 1) ω₀).ω ((run (t + 1) ω₀).z - (run t ω₀).z)‖ ^ 2 ≤
        (β₁ * (N : ℝ) * C ^ 2) * δz t ^ 2 / 2 * ‖g ω₀‖ ^ 2 := by
      have hj_le : ∀ j : Fin N,
          ‖probeMaskMul (S j) (run (t + 1) ω₀).ω ((run (t + 1) ω₀).z - (run t ω₀).z)‖ ^ 2 ≤
            C ^ 2 * (δz t ^ 2 * ‖g ω₀‖ ^ 2) := fun j ↦ by
        rw [probeMaskMul_def]
        have h1 := norm_vecMul_le_linfNorm_mul (run (t + 1) ω₀).ω
          (maskMul (S j) ((run (t + 1) ω₀).z - (run t ω₀).z))
        have hlinf : linfNorm (run (t + 1) ω₀).ω ≤ C :=
          (linfNorm_le_norm _).trans (hbdd_primal (t + 1) ω₀).1
        have hmask := (hS j).norm_maskMul_le ((run (t + 1) ω₀).z - (run t ω₀).z)
        calc ‖vecMul (run (t + 1) ω₀).ω (maskMul (S j) ((run (t + 1) ω₀).z - (run t ω₀).z))‖ ^ 2
            ≤ (C * ‖(run (t + 1) ω₀).z - (run t ω₀).z‖) ^ 2 := by
              refine pow_le_pow_left₀ (norm_nonneg _) (h1.trans ?_) 2
              exact mul_le_mul hlinf hmask (norm_nonneg _) hC.le
          _ = C ^ 2 * (δz t ^ 2 * ‖g ω₀‖ ^ 2) := by rw [mul_pow, hstep_norm]
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hj_le j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (half_pos hβ₁).le
      linarith
    have hquad2 : β₂ / 2 * ‖grad2D n ((run (t + 1) ω₀).z - (run t ω₀).z)‖ ^ 2 ≤
        (β₂ * ‖laplacian2D n‖) * δz t ^ 2 / 2 * ‖g ω₀‖ ^ 2 := by
      have hlap := norm_grad2D_sq_le_opNorm_laplacian2D n ((run (t + 1) ω₀).z - (run t ω₀).z)
      rw [hstep_norm] at hlap
      have hmul := mul_le_mul_of_nonneg_left hlap (half_pos hβ₂).le
      linarith
    have hinn : ⟪X ω₀, (run (t + 1) ω₀).z - (run t ω₀).z⟫_ℝ = -δz t * ⟪X ω₀, g ω₀⟫_ℝ := by
      rw [hz_step, inner_neg_right, real_inner_smul_right]; ring
    change L_new ω₀ - L_old ω₀ ≤ _
    dsimp only [L_new, L_old, X, Lz] at hdiff hinn ⊢
    rw [hdiff, hinn]
    linarith
  have hmStep_le : zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch hbatch pt₀ t ≤ mΩ :=
    zStepSigma_le m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t
  have hX_meas : Measurable[zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch hbatch pt₀ t] X := by
    have hpt_m : Measurable[zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz
        gOmega gZ batch hbatch pt₀ t] (run t) :=
      (measurable_admmRun_batchFiltration m n N blind c₀ metric S d lam α β₁ β₂ δω δz
        hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ t).mono
        (batchFiltration_le_zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ
          batch hbatch pt₀ t) le_rfl
    have hu1_m : Measurable[zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz
        gOmega gZ batch hbatch pt₀ t] (fun ω₀ ↦ (run (t + 1) ω₀).u) :=
      measurable_u_succ_zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz
        hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ t
    have hω1_m : Measurable[zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz
        gOmega gZ batch hbatch pt₀ t] (fun ω₀ ↦ (run (t + 1) ω₀).ω) :=
      measurable_omega_succ_zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz
        hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ t
    have hv1_m : Measurable[zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz
        gOmega gZ batch hbatch pt₀ t] (fun ω₀ ↦ (run (t + 1) ω₀).v) :=
      measurable_v_succ_zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz
        hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ t
    have hc := @measurable_admmPoint_components Ω₀
      (zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t)
      m n N (run t) hpt_m
    exact @measurable_gradZAugLagrangian_of_components Ω₀
      (zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t)
      m n N _ _ S β₁ β₂ _ _ _ _ _ _ hu1_m hω1_m hv1_m hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
  have hX_sq : Integrable (fun ω₀ ↦ ‖X ω₀‖ ^ 2) μ :=
    Integrable.of_bound
      (((hX_meas.mono hmStep_le le_rfl).norm.pow_const 2)).aestronglyMeasurable G
      (ae_of_all _ fun ω₀ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hBG t ω₀).2.2.2.2)
  have hg_meas : Measurable g := by
    have hmap : Measurable (fun p : Finset (Fin N) × ADMMPoint m n N ↦
        gZ t p.1 p.2.u p.2.ω p.2.v p.2.z p.2.Λ p.2.y) :=
      measurable_from_prod_countable_right fun B ↦ hassume.measurable_gZ t B
    exact hmap.comp ((hbatch t).prodMk (measurable_admmPoint_mk
      (measurable_admmPoint_u.comp hrun_t1) (measurable_admmPoint_ω.comp hrun_t1)
      (measurable_admmPoint_v.comp hrun_t1) (measurable_admmPoint_z.comp hrun_t)
      (measurable_admmPoint_Λ.comp hrun_t) (measurable_admmPoint_y.comp hrun_t)))
  have hg_sq : Integrable (fun ω₀ ↦ ‖g ω₀‖ ^ 2) μ := hassume.integrable_sq_gZ t
  obtain ⟨hinn_eq, hinn_int⟩ := integral_inner_eq_of_condExp_ae_eq hmStep_le hX_meas hX_sq
    hg_meas hg_sq (hassume.unbiased_z t)
  have hvar_int : ∫ ω₀, ‖g ω₀‖ ^ 2 ∂μ ≤
      (∫ ω₀, ‖X ω₀‖ ^ 2 ∂μ) + σ ^ 2 * μ.real Set.univ := by
    have hce_int : Integrable (μ[fun ω₀ ↦ ‖g ω₀‖ ^ 2 | zStepSigma m n N blind c₀ metric S d
        lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t]) μ := integrable_condExp
    have hrhs_int : Integrable (fun ω₀ ↦ ‖X ω₀‖ ^ 2 + σ ^ 2) μ := hX_sq.add (integrable_const _)
    have hmono := integral_mono_ae hce_int hrhs_int (hvar t)
    rw [integral_condExp hmStep_le, integral_add hX_sq (integrable_const _),
      integral_const, smul_eq_mul, mul_comm (μ.real Set.univ)] at hmono
    exact hmono
  have hint_rhs : Integrable (fun ω₀ ↦ -δz t * ⟪X ω₀, g ω₀⟫_ℝ + Lz * δz t ^ 2 / 2 * ‖g ω₀‖ ^ 2) μ :=
    (hinn_int.const_mul (-δz t)).add (hg_sq.const_mul (Lz * δz t ^ 2 / 2))
  have hint_le := integral_mono (hL_new_int.sub hL_old_int) hint_rhs hpt_step
  change (∫ ω₀, L_new ω₀ - L_old ω₀ ∂μ) ≤
      ∫ ω₀, (-δz t * ⟪X ω₀, g ω₀⟫_ℝ) + (Lz * δz t ^ 2 / 2 * ‖g ω₀‖ ^ 2) ∂μ at hint_le
  rw [integral_sub hL_new_int hL_old_int,
    integral_add (hinn_int.const_mul (-δz t)) (hg_sq.const_mul (Lz * δz t ^ 2 / 2)),
    integral_const_mul, integral_const_mul, hinn_eq] at hint_le
  have hquad_mul := mul_le_mul_of_nonneg_left hvar_int (show 0 ≤ Lz * δz t ^ 2 / 2 by positivity)
  linarith

/-- Pointwise non-increase of the augmented Lagrangian along the `u`-subproblem update:
`ℒ(u^{t+1}, ω^t, v^t, z^t, Λ^t, y^t) ≤ ℒ(u^t, ω^t, v^t, z^t, Λ^t, y^t)`. -/
theorem augLagrangian_u_succ_le {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    (lam α : ℝ) {β₁ : ℝ} (hβ₁ : 0 < β₁) (β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N)
    (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    (t : ℕ) (ω₀ : Ω₀) :
    let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
    let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
      (t + 1) ω₀
    augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt.ω pt.v pt.z pt.Λ pt.y ≤
      augLagrangian m n N metric S d lam α β₁ β₂ pt.u pt.ω pt.v pt.z pt.Λ pt.y := by
  dsimp only
  let run := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  have hguard : ∀ τ : ℕ, metric = .ipm → ∀ j k, 0 < d j k → (run τ ω₀).u j k ≠ 0 := fun τ hm ↦ by
    subst hm
    exact fun j k hdk ↦ admmRun_u_ne_zero_of_ipm m n N blind hc₀ S hd lam α hβ₁ β₂ δω δz
      gOmega gZ batch pt₀ (hinit_ipm rfl) τ ω₀ hdk
  have hterm : ∀ j : Fin N,
      (fidelityTerm metric (d j) ((run (t + 1) ω₀).u j) +
        ⟪(run t ω₀).Λ j,
          (run (t + 1) ω₀).u j - dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)⟫_ℝ +
        β₁ / 2 * ‖(run (t + 1) ω₀).u j -
          dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)‖ ^ 2) ≤
      (fidelityTerm metric (d j) ((run t ω₀).u j) +
        ⟪(run t ω₀).Λ j,
          (run t ω₀).u j - dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)⟫_ℝ +
        β₁ / 2 * ‖(run t ω₀).u j -
          dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)‖ ^ 2) := fun j ↦ by
    by_cases hj : j ∈ batch t ω₀
    · have hu_eq : (run (t + 1) ω₀).u j = uUpdateVec c₀ metric β₁ (d j)
          (dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z) - β₁⁻¹ • (run t ω₀).Λ j) := by
        dsimp only [run]
        rw [admmRun_succ, admmStep_u_apply]
        simp only [hj, ↓reduceIte]
      have hmin := uUpdateVec_isMinOn hc₀ metric hβ₁ (hd j)
        (dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) ((run t ω₀).Λ j)
        (Set.mem_univ ((run t ω₀).u j))
      rw [← hu_eq] at hmin
      dsimp only [Set.mem_ofPred_eq] at hmin
      rw [fidelityTermEReal_eq_coe metric (d j) (fun hm k hk ↦ hguard (t + 1) hm j k hk),
        fidelityTermEReal_eq_coe metric (d j) (fun hm k hk ↦ hguard t hm j k hk),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
      linarith
    · have hu_eq : (run (t + 1) ω₀).u j = (run t ω₀).u j := by
        dsimp only [run]
        rw [admmRun_succ, admmStep_u_apply]
        simp only [hj, ↓reduceIte]
      rw [hu_eq]
  rw [augLagrangian_def, augLagrangian_def]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  linarith

/-- Pointwise non-increase of the augmented Lagrangian along the `v`-subproblem update:
`ℒ(u^{t+1}, ω^{t+1}, v^{t+1}, z^t, Λ^t, y^t) ≤ ℒ(u^{t+1}, ω^{t+1}, v^t, z^t, Λ^t, y^t)`. -/
theorem augLagrangian_v_succ_le {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) {lam α : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N) (t : ℕ) (ω₀ : Ω₀) :
    let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
    let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
      (t + 1) ω₀
    augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y ≤
      augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt1.ω pt.v pt.z pt.Λ pt.y := by
  dsimp only
  have hv : (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
      (t + 1) ω₀).v =
      vUpdate lam α β₂
        (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z
        (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y := by
    rw [admmRun_succ, admmStep_v]
  rw [hv]
  exact isMinOn_augLagrangian_vUpdate m n N metric S d hlam hα0 hα1 β₁ hβ₂ _ _ _ _ _
    (Set.mem_univ _)

/-- Pointwise change of the augmented Lagrangian along the `Λ`-dual update:
`ℒ(u^{t+1}, ω^{t+1}, v^{t+1}, z^{t+1}, Λ^{t+1}, y^t) - ℒ(..., Λ^t, y^t) = β₁⁻¹ * ‖Λ^{t+1} - Λ^t‖²`.
-/
theorem augLagrangian_lambda_succ_sub {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α : ℝ) {β₁ : ℝ} (hβ₁ : 0 < β₁) (β₂ : ℝ)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N) (t : ℕ) (ω₀ : Ω₀) :
    let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
    let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
      (t + 1) ω₀
    augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt1.ω pt1.v pt1.z pt1.Λ pt.y -
      augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt1.ω pt1.v pt1.z pt.Λ pt.y =
        β₁⁻¹ * ‖pt1.Λ - pt.Λ‖ ^ 2 := by
  dsimp only
  let run := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  rw [augLagrangian_def, augLagrangian_def]
  have hdiff_sum :
      (∑ j : Fin N,
          (fidelityTerm metric (d j) ((run (t + 1) ω₀).u j) +
            ⟪(run (t + 1) ω₀).Λ j, (run (t + 1) ω₀).u j -
              dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z)⟫_ℝ +
            β₁ / 2 * ‖(run (t + 1) ω₀).u j -
              dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z)‖ ^ 2) +
          lam * aitvReg α (run (t + 1) ω₀).v +
          ⟪(run t ω₀).y, (run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z⟫_ℝ +
          β₂ / 2 * ‖(run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z‖ ^ 2) -
        (∑ j : Fin N,
          (fidelityTerm metric (d j) ((run (t + 1) ω₀).u j) +
            ⟪(run t ω₀).Λ j, (run (t + 1) ω₀).u j -
              dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z)⟫_ℝ +
            β₁ / 2 * ‖(run (t + 1) ω₀).u j -
              dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z)‖ ^ 2) +
          lam * aitvReg α (run (t + 1) ω₀).v +
          ⟪(run t ω₀).y, (run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z⟫_ℝ +
          β₂ / 2 * ‖(run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z‖ ^ 2) =
      ∑ j : Fin N,
        ⟪(run (t + 1) ω₀).Λ j - (run t ω₀).Λ j, (run (t + 1) ω₀).u j -
          dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z)⟫_ℝ := by
    simp only [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sub_left]; ring
  have hterm : ∀ j : Fin N,
      ⟪(run (t + 1) ω₀).Λ j - (run t ω₀).Λ j, (run (t + 1) ω₀).u j -
        dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z)⟫_ℝ =
      β₁⁻¹ * ‖(run (t + 1) ω₀).Λ j - (run t ω₀).Λ j‖ ^ 2 := fun j ↦ by
    have hΛ_step : (run (t + 1) ω₀).Λ j =
        if j ∈ batch t ω₀ then
          (run t ω₀).Λ j + β₁ • ((run (t + 1) ω₀).u j -
            dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z))
        else (run t ω₀).Λ j := by
      dsimp only [run]; rw [admmRun_succ, admmStep_Λ_apply]
    by_cases hj : j ∈ batch t ω₀
    · simp only [hj, ↓reduceIte] at hΛ_step
      have hdiff : (run (t + 1) ω₀).Λ j - (run t ω₀).Λ j =
          β₁ • ((run (t + 1) ω₀).u j -
            dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z)) := by
        rw [hΛ_step, add_sub_cancel_left]
      have hres : (run (t + 1) ω₀).u j -
          dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z) =
          β₁⁻¹ • ((run (t + 1) ω₀).Λ j - (run t ω₀).Λ j) := by
        rw [hdiff, smul_smul, inv_mul_cancel₀ hβ₁.ne', one_smul]
      rw [hres, real_inner_smul_right, real_inner_self_eq_norm_sq]
    · simp only [hj, ↓reduceIte] at hΛ_step
      rw [hΛ_step, sub_self, inner_zero_left, norm_zero, sq, mul_zero, mul_zero]
  change (∑ j : Fin N, _) + _ + _ + _ - ((∑ j : Fin N, _) + _ + _ + _) = _
  rw [hdiff_sum]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2 _ ((run (t + 1) ω₀).Λ - (run t ω₀).Λ)]
  rfl

/-- Pointwise change of the augmented Lagrangian along the `y`-dual update:
`ℒ(u^{t+1}, ω^{t+1}, v^{t+1}, z^{t+1}, Λ^{t+1}, y^{t+1}) - ℒ(..., y^t) =`
`β₂⁻¹ * ‖y^{t+1} - y^t‖²`. -/
theorem augLagrangian_y_succ_sub {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N) (t : ℕ) (ω₀ : Ω₀) :
    let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
    let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
      (t + 1) ω₀
    augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt1.ω pt1.v pt1.z pt1.Λ pt1.y -
      augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt1.ω pt1.v pt1.z pt1.Λ pt.y =
        β₂⁻¹ * ‖pt1.y - pt.y‖ ^ 2 := by
  dsimp only
  let run := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  have hy_diff : (run (t + 1) ω₀).y - (run t ω₀).y =
      β₂ • ((run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z) := by
    dsimp only [run]; rw [admmRun_succ, admmStep_y]; dsimp only; abel
  have hres : (run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z =
      β₂⁻¹ • ((run (t + 1) ω₀).y - (run t ω₀).y) := by
    rw [hy_diff, smul_smul, inv_mul_cancel₀ hβ₂.ne', one_smul]
  rw [augLagrangian_def, augLagrangian_def]
  have hlin :
      augLagrangian m n N metric S d lam α β₁ β₂ (run (t + 1) ω₀).u (run (t + 1) ω₀).ω
          (run (t + 1) ω₀).v (run (t + 1) ω₀).z (run (t + 1) ω₀).Λ (run (t + 1) ω₀).y -
        augLagrangian m n N metric S d lam α β₁ β₂ (run (t + 1) ω₀).u (run (t + 1) ω₀).ω
          (run (t + 1) ω₀).v (run (t + 1) ω₀).z (run (t + 1) ω₀).Λ (run t ω₀).y =
      ⟪(run (t + 1) ω₀).y - (run t ω₀).y,
        (run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z⟫_ℝ := by
    rw [augLagrangian_def, augLagrangian_def, inner_sub_left]; ring
  rw [← augLagrangian_def, ← augLagrangian_def, hlin, hres, real_inner_smul_right,
    real_inner_self_eq_norm_sq]

/-- Combined one-step expected augmented Lagrangian descent inequality (`main.tex:1141–1145`)
in the blind setting (`blind = true`). -/
theorem integral_augLagrangian_succ_sub_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] (m n N : ℕ) [NeZero m] [NeZero n] [NeZero N]
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    {A₁ A₂ A₃ : ℝ}
    (hassume : StochasticGradAssumption μ m n N true c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch hbatch pt₀ A₁ A₂ A₃)
    {C R_dual : ℝ} (hC : 0 < C) (hRd : 0 ≤ R_dual)
    (hbdd_primal : ∀ t ω₀,
      ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω‖ ≤ C ∧
        ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z‖ ≤ C)
    (hsum_dual : ∀ ω₀,
      Summable (fun t ↦
        ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2) ∧
      (∑' t,
        (‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2))
        ≤ R_dual) :
    let Lω : ℝ := β₁ * (N : ℝ) * C ^ 2
    let Lz : ℝ := β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖
    ∃ σ : ℝ, 0 < σ ∧
      (∀ s : ℕ,
        (∫ ω₀,
          let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
            (s + 1) ω₀
          augLagrangian m n N metric S d lam α β₁ β₂ pt.u pt.ω pt.v pt.z pt.Λ pt.y ∂μ) -
        (∫ ω₀,
          let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ s ω₀
          augLagrangian m n N metric S d lam α β₁ β₂ pt.u pt.ω pt.v pt.z pt.Λ pt.y ∂μ) ≤
        ((-2 * δω s + Lω * δω s ^ 2) / 2) *
          (∫ ω₀,
            let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ s ω₀
            let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
              (s + 1) ω₀
            ‖gradOmegaAugLagrangian m n N S β₁ pt1.u pt.ω pt.z pt.Λ‖ ^ 2 ∂μ) +
        ((-2 * δz s + Lz * δz s ^ 2) / 2) *
          (∫ ω₀,
            let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ s ω₀
            let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
              (s + 1) ω₀
            ‖gradZAugLagrangian m n N S β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y‖ ^ 2 ∂μ) +
        (Lω * δω s ^ 2 + Lz * δz s ^ 2) * σ ^ 2 / 2 * μ.real Set.univ +
        (β₁⁻¹ * (∫ ω₀,
          let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ s ω₀
          let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
            (s + 1) ω₀
          ‖pt1.Λ - pt.Λ‖ ^ 2 ∂μ) +
        β₂⁻¹ * (∫ ω₀,
          let pt := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ s ω₀
          let pt1 := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
            (s + 1) ω₀
          ‖pt1.y - pt.y‖ ^ 2 ∂μ))) := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  let run := admmRun m n N true c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  obtain ⟨M, B, G, σ, hM_pos, hB_pos, hG_pos, hσ_pos, hpt_bdd, _, hBG, hvar⟩ :=
    bounded_iterates_and_variance m n N true hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
      δω δz gOmega gZ batch hbatch pt₀ hinit_ipm hassume hC.le hRd hbdd_primal hsum_dual
  refine ⟨σ, hσ_pos, fun s ↦ ?_⟩
  have hω_dec := (expected_sufficient_decrease_omega m n N hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
    δω δz gOmega gZ batch hbatch pt₀ hinit_ipm hassume hC hRd hbdd_primal hsum_dual
    (fun k ↦ (hvar k).1) s).2
  have hz_dec := (expected_sufficient_decrease_z m n N true hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
    δω δz gOmega gZ batch hbatch pt₀ hinit_ipm hassume hC hRd hbdd_primal hsum_dual
    (fun k ↦ (hvar k).2) s).2
  have hrun_m : ∀ k : ℕ, Measurable (run k) := fun k ↦
    (measurable_admmRun_batchFiltration m n N true c₀ metric S d lam α β₁ β₂ δω δz
      hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ k).mono
      ((batchFiltration batch hbatch).le k) le_rfl
  have hLt_int : Integrable (fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
      (run s ω₀).u (run s ω₀).ω (run s ω₀).v (run s ω₀).z (run s ω₀).Λ (run s ω₀).y) μ :=
    integrable_augLagrangian_stage m n N metric S d lam α β₁ β₂
      (measurable_admmPoint_u.comp (hrun_m s)) (measurable_admmPoint_ω.comp (hrun_m s))
      (measurable_admmPoint_v.comp (hrun_m s)) (measurable_admmPoint_z.comp (hrun_m s))
      (measurable_admmPoint_Λ.comp (hrun_m s)) (measurable_admmPoint_y.comp (hrun_m s))
      fun ω₀ ↦ (hBG s ω₀).2.2.1
  have hLu_int : Integrable (fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
      (run (s + 1) ω₀).u (run s ω₀).ω (run s ω₀).v (run s ω₀).z (run s ω₀).Λ (run s ω₀).y) μ :=
    integrable_augLagrangian_stage m n N metric S d lam α β₁ β₂
      (measurable_admmPoint_u.comp (hrun_m (s + 1))) (measurable_admmPoint_ω.comp (hrun_m s))
      (measurable_admmPoint_v.comp (hrun_m s)) (measurable_admmPoint_z.comp (hrun_m s))
      (measurable_admmPoint_Λ.comp (hrun_m s)) (measurable_admmPoint_y.comp (hrun_m s))
      fun ω₀ ↦ (hBG s ω₀).1
  have hLω_int : Integrable (fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
      (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run s ω₀).v (run s ω₀).z
      (run s ω₀).Λ (run s ω₀).y) μ :=
    integrable_augLagrangian_stage_ipm_ball m n N true hc₀ metric S hS hd hβ₁ hβ₂ δω δz
      gOmega gZ batch pt₀ hinit_ipm (s + 1) hM_pos.le
      (measurable_admmPoint_u.comp (hrun_m (s + 1)))
      (measurable_admmPoint_ω.comp (hrun_m (s + 1)))
      (measurable_admmPoint_v.comp (hrun_m s)) (measurable_admmPoint_z.comp (hrun_m s))
      (measurable_admmPoint_Λ.comp (hrun_m s)) (measurable_admmPoint_y.comp (hrun_m s))
      (fun ω₀ ↦ (hpt_bdd (s + 1) ω₀).1) (fun ω₀ ↦ (hpt_bdd (s + 1) ω₀).2.1)
      (fun ω₀ ↦ (hpt_bdd s ω₀).2.2.1) (fun ω₀ ↦ (hpt_bdd s ω₀).2.2.2.1)
      (fun ω₀ ↦ (hpt_bdd s ω₀).2.2.2.2.1) (fun ω₀ ↦ (hpt_bdd s ω₀).2.2.2.2.2)
  have hLv_int : Integrable (fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
      (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run (s + 1) ω₀).v (run s ω₀).z
      (run s ω₀).Λ (run s ω₀).y) μ :=
    integrable_augLagrangian_stage m n N metric S d lam α β₁ β₂
      (measurable_admmPoint_u.comp (hrun_m (s + 1)))
      (measurable_admmPoint_ω.comp (hrun_m (s + 1)))
      (measurable_admmPoint_v.comp (hrun_m (s + 1))) (measurable_admmPoint_z.comp (hrun_m s))
      (measurable_admmPoint_Λ.comp (hrun_m s)) (measurable_admmPoint_y.comp (hrun_m s))
      fun ω₀ ↦ (hBG s ω₀).2.1
  have hLz_int : Integrable (fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
      (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run (s + 1) ω₀).v (run (s + 1) ω₀).z
      (run s ω₀).Λ (run s ω₀).y) μ :=
    integrable_augLagrangian_stage_ipm_ball m n N true hc₀ metric S hS hd hβ₁ hβ₂ δω δz
      gOmega gZ batch pt₀ hinit_ipm (s + 1) hM_pos.le
      (measurable_admmPoint_u.comp (hrun_m (s + 1)))
      (measurable_admmPoint_ω.comp (hrun_m (s + 1)))
      (measurable_admmPoint_v.comp (hrun_m (s + 1)))
      (measurable_admmPoint_z.comp (hrun_m (s + 1)))
      (measurable_admmPoint_Λ.comp (hrun_m s)) (measurable_admmPoint_y.comp (hrun_m s))
      (fun ω₀ ↦ (hpt_bdd (s + 1) ω₀).1) (fun ω₀ ↦ (hpt_bdd (s + 1) ω₀).2.1)
      (fun ω₀ ↦ (hpt_bdd (s + 1) ω₀).2.2.1) (fun ω₀ ↦ (hpt_bdd (s + 1) ω₀).2.2.2.1)
      (fun ω₀ ↦ (hpt_bdd s ω₀).2.2.2.2.1) (fun ω₀ ↦ (hpt_bdd s ω₀).2.2.2.2.2)
  have hLΛ_int : Integrable (fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
      (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run (s + 1) ω₀).v (run (s + 1) ω₀).z
      (run (s + 1) ω₀).Λ (run s ω₀).y) μ :=
    integrable_augLagrangian_stage_ipm_ball m n N true hc₀ metric S hS hd hβ₁ hβ₂ δω δz
      gOmega gZ batch pt₀ hinit_ipm (s + 1) hM_pos.le
      (measurable_admmPoint_u.comp (hrun_m (s + 1)))
      (measurable_admmPoint_ω.comp (hrun_m (s + 1)))
      (measurable_admmPoint_v.comp (hrun_m (s + 1)))
      (measurable_admmPoint_z.comp (hrun_m (s + 1)))
      (measurable_admmPoint_Λ.comp (hrun_m (s + 1))) (measurable_admmPoint_y.comp (hrun_m s))
      (fun ω₀ ↦ (hpt_bdd (s + 1) ω₀).1) (fun ω₀ ↦ (hpt_bdd (s + 1) ω₀).2.1)
      (fun ω₀ ↦ (hpt_bdd (s + 1) ω₀).2.2.1) (fun ω₀ ↦ (hpt_bdd (s + 1) ω₀).2.2.2.1)
      (fun ω₀ ↦ (hpt_bdd (s + 1) ω₀).2.2.2.2.1) (fun ω₀ ↦ (hpt_bdd s ω₀).2.2.2.2.2)
  have hLs1_int : Integrable (fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
      (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run (s + 1) ω₀).v (run (s + 1) ω₀).z
      (run (s + 1) ω₀).Λ (run (s + 1) ω₀).y) μ :=
    integrable_augLagrangian_stage m n N metric S d lam α β₁ β₂
      (measurable_admmPoint_u.comp (hrun_m (s + 1)))
      (measurable_admmPoint_ω.comp (hrun_m (s + 1)))
      (measurable_admmPoint_v.comp (hrun_m (s + 1)))
      (measurable_admmPoint_z.comp (hrun_m (s + 1)))
      (measurable_admmPoint_Λ.comp (hrun_m (s + 1)))
      (measurable_admmPoint_y.comp (hrun_m (s + 1)))
      fun ω₀ ↦ (hBG (s + 1) ω₀).2.2.1
  have hu_int : ∫ ω₀, augLagrangian m n N metric S d lam α β₁ β₂
      (run (s + 1) ω₀).u (run s ω₀).ω (run s ω₀).v (run s ω₀).z (run s ω₀).Λ (run s ω₀).y ∂μ ≤
      ∫ ω₀, augLagrangian m n N metric S d lam α β₁ β₂
        (run s ω₀).u (run s ω₀).ω (run s ω₀).v (run s ω₀).z (run s ω₀).Λ (run s ω₀).y ∂μ :=
    integral_mono hLu_int hLt_int fun ω₀ ↦
      augLagrangian_u_succ_le m n N true hc₀ metric S hd lam α hβ₁ β₂ δω δz gOmega gZ batch
        pt₀ hinit_ipm s ω₀
  have hv_int : ∫ ω₀, augLagrangian m n N metric S d lam α β₁ β₂
      (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run (s + 1) ω₀).v (run s ω₀).z
      (run s ω₀).Λ (run s ω₀).y ∂μ ≤
      ∫ ω₀, augLagrangian m n N metric S d lam α β₁ β₂
        (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run s ω₀).v (run s ω₀).z
        (run s ω₀).Λ (run s ω₀).y ∂μ :=
    integral_mono hLv_int hLω_int fun ω₀ ↦
      augLagrangian_v_succ_le m n N true c₀ metric S d hlam hα0 hα1 β₁ hβ₂ δω δz gOmega gZ
        batch pt₀ s ω₀
  have hΛ_int : (∫ ω₀, augLagrangian m n N metric S d lam α β₁ β₂
      (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run (s + 1) ω₀).v (run (s + 1) ω₀).z
      (run (s + 1) ω₀).Λ (run s ω₀).y ∂μ) -
      (∫ ω₀, augLagrangian m n N metric S d lam α β₁ β₂
        (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run (s + 1) ω₀).v (run (s + 1) ω₀).z
        (run s ω₀).Λ (run s ω₀).y ∂μ) =
      β₁⁻¹ * ∫ ω₀, ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 ∂μ := by
    rw [← integral_sub hLΛ_int hLz_int, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω₀ ↦ ?_)
    exact augLagrangian_lambda_succ_sub m n N true c₀ metric S d lam α hβ₁ β₂ δω δz gOmega gZ
      batch pt₀ s ω₀
  have hy_int : (∫ ω₀, augLagrangian m n N metric S d lam α β₁ β₂
      (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run (s + 1) ω₀).v (run (s + 1) ω₀).z
      (run (s + 1) ω₀).Λ (run (s + 1) ω₀).y ∂μ) -
      (∫ ω₀, augLagrangian m n N metric S d lam α β₁ β₂
        (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run (s + 1) ω₀).v (run (s + 1) ω₀).z
        (run (s + 1) ω₀).Λ (run s ω₀).y ∂μ) =
      β₂⁻¹ * ∫ ω₀, ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2 ∂μ := by
    rw [← integral_sub hLs1_int hLΛ_int, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω₀ ↦ ?_)
    exact augLagrangian_y_succ_sub m n N true c₀ metric S d lam α β₁ hβ₂ δω δz gOmega gZ
      batch pt₀ s ω₀
  dsimp only at hω_dec hz_dec hu_int hv_int hΛ_int hy_int ⊢
  have hring :
      (β₁ * (N : ℝ) * C ^ 2) * δω s ^ 2 * σ ^ 2 / 2 * μ.real Set.univ +
        (β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖) * δz s ^ 2 * σ ^ 2 / 2 *
          μ.real Set.univ =
      ((β₁ * (N : ℝ) * C ^ 2) * δω s ^ 2 +
        (β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖) * δz s ^ 2) * σ ^ 2 / 2 *
          μ.real Set.univ := by
    ring
  linarith

end SufficientDecrease

end Papers.arxiv_2301_02386
