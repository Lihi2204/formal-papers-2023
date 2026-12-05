module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García-Meixide, Marcos Matabuena,
   "Causal survival embeddings: non-parametric counterfactual inference under censoring",
   arXiv:2306.11704, https://arxiv.org/abs/2306.11704, DOI:
   https://doi.org/10.1177/09622802241311455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11704.ApproximationError
public import Papers.arxiv_2306_11704.CovarianceAsymptotics
public import Papers.arxiv_2306_11704.FunctionalDelta

import Mathlib.Probability.Kernel.CondDistrib

/-!
# Stochastic Error Rate and Consistency of Causal Survival Embeddings

Formalization of Section 5.2--5.3 (`Chapter1.tex` lines 512--598, 708--717, and 969--976) of
*Causal survival embeddings: non-parametric counterfactual inference under censoring*
(`arXiv:2306.11704v1`) under standard Lean axioms:

- Full two-sample population and empirical assumptions (`CausalSurvivalSampleSetup`), empirical
  causal survival embedding estimator (`empiricalCausalSurvivalEmbedding`), and closed-form
  bridges to `counterfactualWeights` and `weightedKRREstimator`.
- Automatic disintegration and `AEStronglyMeasurable` identification of `condMeanEmbedding`
  (`condMeanEmbedding_measurable_and_disintegration`), plus `O_p(m_k^{-1/2})` and `O_p(n_k^{-1/2})`
  rates for the treated covariate kernel mean embedding
  (`isBigOInProbability_empMeanEmbedding_sub`).
- Convergence rate of the stochastic error (`\label{rate_stoch}`, `Chapter1.tex` L551--555):
  `theorem3_stochastic_error_rate_general` and `theorem3_stochastic_error_rate`.
- Consistency in RKHS norm (`\label{cons}`, `Chapter1.tex` L708--717, L969--976):
  `corollary1_consistency` and `corollary1_consistency_potentialOutcome`.

## Main declarations

- `Papers.arxiv_2306_11704.CausalSurvivalSampleSetup`,
  `Papers.arxiv_2306_11704.empiricalCausalSurvivalEmbedding`,
  `Papers.arxiv_2306_11704.empiricalCausalSurvivalEmbedding_eq_weightedKRR`
- `Papers.arxiv_2306_11704.condMeanEmbedding_measurable_and_disintegration`,
  `Papers.arxiv_2306_11704.isBigOInProbability_empMeanEmbedding_sub`
- `Papers.arxiv_2306_11704.theorem3_stochastic_error_rate_general`,
  `Papers.arxiv_2306_11704.theorem3_stochastic_error_rate`
- `Papers.arxiv_2306_11704.corollary1_consistency`,
  `Papers.arxiv_2306_11704.corollary1_consistency_potentialOutcome`

## Source correspondence

- `Chapter1.tex` lines 512--544: `CausalSurvivalSampleSetup`
- `Chapter1.tex` lines 496--502: `empiricalCausalSurvivalEmbedding`,
  `empiricalCausalSurvivalEmbedding_eq_sum_weights`,
  `empiricalCausalSurvivalEmbedding_eq_weightedKRR`
- `Chapter1.tex` lines 551--555:
  `theorem3_stochastic_error_rate_general`, `theorem3_stochastic_error_rate`
- `Chapter1.tex` lines 708--717, 969--976:
  `corollary1_consistency`, `corollary1_consistency_potentialOutcome`

## Formalization Notes

- In `Chapter1.tex` line 553, the stochastic error is written
  `O_p(n^{-1/2} ε_n^{-1})`; for unbounded `ε_n → ∞` the `(A)` and `(B)` terms scale as
  `n^{-1/2} ε_n^{-1/2}`, so `theorem3_stochastic_error_rate_general` gives
  `O_p(n_k^{-1/2} max(ε_k^{-1/2}, ε_k^{-1}))` for all `ε_k > 0` and
  `theorem3_stochastic_error_rate` recovers `O_p(n_k^{-1/2} ε_k^{-1})` whenever `ε_k` is bounded
  above (including every `ε_k → 0` schedule). The two-sample proportionality condition
  `m_k ≥ c_m n_k` (`c_m > 0`) relates treated sample size `m_k` (`L539`) to `n_k` (`L568`).
-/

namespace Papers.arxiv_2306_11704

public section

open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap Set
open scoped ENNReal NNReal Topology InnerProductSpace ProbabilityTheory BigOperators

/-! ### Full Two-Sample Causal Survival Setup and Empirical Estimator -/

section SetupAndEstimator

/-- Bundled two-sample population and i.i.d. sampling assumptions `(iii)`, `(iv)`, `(v)`, and `(vi)`
(`Chapter1.tex` lines 537--544) for causal survival embedding estimation on horizon `(-∞, τ]`. -/
structure CausalSurvivalSampleSetup {Ω_pop 𝒳 : Type*} [MeasurableSpace Ω_pop]
    [StandardBorelSpace Ω_pop] [MeasurableSpace 𝒳] (P_pop : Measure Ω_pop)
    [IsProbabilityMeasure P_pop] (Z_pop : Ω_pop → Bool) (T_pop C_pop : Ω_pop → ℝ)
    (X_pop : Ω_pop → 𝒳) {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    [∀ k, IsProbabilityMeasure (P k)] (n m : ℕ → ℕ)
    (T_s C_s : ∀ k, Fin (n k) → Ω k → ℝ) (X_s : ∀ k, Fin (n k) → Ω k → 𝒳)
    (X1_s : ∀ k, Fin (m k) → Ω k → 𝒳) (τ : ℝ) : Prop where
  /-- Control-arm IPCW assumptions `(iv)`--`(vi)` on `(-∞, τ]`. -/
  ctrl : ControlArmIPCWSetup P_pop Z_pop T_pop C_pop X_pop P n T_s C_s X_s τ
  /-- Treated arm `{Z = true}` has positive probability. -/
  hZ1 : P_pop {ω | Z_pop ω = true} ≠ 0
  /-- Assumption `(iii)` part 1: covariate absolute continuity `F_{X_1} ≪ F_{X_0}`. -/
  ac_X1_X0 : (armMeasure P_pop Z_pop true).map X_pop ≪ (armMeasure P_pop Z_pop false).map X_pop
  /-- Assumption `(iii)` part 2: Radon--Nikodym derivative `g = dF_{X_1}/dF_{X_0} ∈ L²(F_{X_0})`. -/
  rnDeriv_L2 : MemLp (fun x ↦ (((armMeasure P_pop Z_pop true).map X_pop).rnDeriv
    ((armMeasure P_pop Z_pop false).map X_pop) x).toReal) 2
    ((armMeasure P_pop Z_pop false).map X_pop)
  /-- Positive treated sample sizes `1 ≤ m_k`. -/
  hm : ∀ k, 1 ≤ m k
  /-- Two-sample proportionality `c_m * n_k ≤ m_k` (`0 < c_m`, e.g. `m_k = n_k`). -/
  hm_ge : ∃ c_m : ℝ, 0 < c_m ∧ ∀ k, c_m * (n k : ℝ) ≤ (m k : ℝ)
  /-- Assumption `(iv)` (treated arm): `X^1_{k, 1}, …, X^1_{k, m_k}` are mutually independent. -/
  indep_X1 : ∀ k, iIndepFun (X1_s k) (P k)
  /-- Assumption `(iv)` (treated arm): each `X^1_{k, j}` has treated covariate law `F_{X_1}`. -/
  law_X1 : ∀ k j, HasLaw (X1_s k j) ((armMeasure P_pop Z_pop true).map X_pop) (P k)

/-- Empirical causal survival embedding estimator
`μ̂_{T⟨0|1⟩} = 𝒞̂*_{TX} (𝒞̂*_{XX} + ε I)⁻¹ μ̂_{X_1}`
constructed from control-arm observations `(x, tStar, δ)` with reverse-Kaplan--Meier IPCW weights
`ipcwSampleWeights tStar δ` and treated-arm covariates `x1` (`Chapter1.tex` L496--502). -/
noncomputable def empiricalCausalSurvivalEmbedding {𝒳 : Type*} (G H : Type*)
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H ℝ ℝ] {n m : ℕ}
    (x : Fin n → 𝒳) (tStar : Fin n → ℝ) (δ : Fin n → Bool) (x1 : Fin m → 𝒳)
    {ε : ℝ} (hε : 0 < ε) : H :=
  let W := ipcwSampleWeights tStar δ
  let hW := ipcwSampleWeights_nonneg tStar δ
  empCovOpTX G H x tStar W ((empCovResolventEquiv G x W hW hε).symm (empMeanEmbedding G x1))

/-- Definitional unfolding of `empiricalCausalSurvivalEmbedding`. -/
theorem empiricalCausalSurvivalEmbedding_def {𝒳 : Type*} (G H : Type*)
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H ℝ ℝ] {n m : ℕ}
    (x : Fin n → 𝒳) (tStar : Fin n → ℝ) (δ : Fin n → Bool) (x1 : Fin m → 𝒳)
    {ε : ℝ} (hε : 0 < ε) :
    empiricalCausalSurvivalEmbedding G H x tStar δ x1 hε =
      empCovOpTX G H x tStar (ipcwSampleWeights tStar δ)
        ((empCovResolventEquiv G x (ipcwSampleWeights tStar δ)
          (ipcwSampleWeights_nonneg tStar δ) hε).symm (empMeanEmbedding G x1)) := by rfl

/-- Closed-form kernel-weight representation `μ̂_{T⟨0|1⟩} = ∑_{i=1}^n (W_i β_i) l(·, T*_i)`
(`\label{l3}`, `Chapter1.tex` L496--502). -/
theorem empiricalCausalSurvivalEmbedding_eq_sum_weights {𝒳 : Type*} (G H : Type*)
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H ℝ ℝ] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → 𝒳) (tStar : Fin n → ℝ) (δ : Fin n → Bool) (x1 : Fin m → 𝒳)
    {ε : ℝ} (hε : 0 < ε) :
    let W := ipcwSampleWeights tStar δ
    empiricalCausalSurvivalEmbedding G H x tStar δ x1 hε =
      ∑ i : Fin n, (W i * counterfactualWeights G x x1 W ε i) • RKHS.kerFun H (tStar i) 1 :=
  counterfactualEstimator_eq_empCovOpTX_resolvent G H hn hm x tStar x1
    (ipcwSampleWeights_nonneg tStar δ) hε

/-- Equivalence between `empiricalCausalSurvivalEmbedding` and the treated-sample average of the
unique IPCW-weighted vector-valued KRR minimizer `weightedKRREstimator` (`\label{l2}` +
`\label{l3}`, `Chapter1.tex` L449--502). -/
theorem empiricalCausalSurvivalEmbedding_eq_weightedKRR {𝒳 : Type*} (G H F : Type*)
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H ℝ ℝ] [RKHS ℝ F 𝒳 H]
    (hΓ : IsScalarIdRKHS G F) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → 𝒳) (tStar : Fin n → ℝ) (δ : Fin n → Bool) (x1 : Fin m → 𝒳)
    {ε : ℝ} (hε : 0 < ε) :
    empiricalCausalSurvivalEmbedding G H x tStar δ x1 hε =
      (m : ℝ)⁻¹ • ∑ j : Fin m,
        weightedKRREstimator F x (fun i ↦ RKHS.kerFun H (tStar i) 1)
          (ipcwSampleWeights tStar δ) hε (x1 j) :=
  counterfactualEstimator_weightedKRR_eq_empCovOpTX_resolvent G H F hΓ hn hm x tStar x1
    (ipcwSampleWeights_nonneg tStar δ) hε

end SetupAndEstimator

/-! ### Conditional Mean Disintegration and Treated Covariate Embedding Rate -/

section DisintegrationAndTreatedMean

/-- Automatic `AEStronglyMeasurable` regularity and disintegration identity for
`condMeanEmbedding H P_pop Z_pop T_pop X_pop false` under bounded measurable RKHS features. -/
theorem condMeanEmbedding_measurable_and_disintegration
    {Ω_pop 𝒳 : Type*} [MeasurableSpace Ω_pop] [MeasurableSpace 𝒳]
    {P_pop : Measure Ω_pop} [IsProbabilityMeasure P_pop]
    {Z_pop : Ω_pop → Bool} {T_pop : Ω_pop → ℝ} {X_pop : Ω_pop → 𝒳}
    (hZ0 : P_pop {ω | Z_pop ω = false} ≠ 0) (hX : Measurable X_pop) (hT : Measurable T_pop)
    (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H ℝ ℝ]
    (hG_meas : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1)
      ((armMeasure P_pop Z_pop false).map X_pop))
    (hH_meas : AEStronglyMeasurable (fun t : ℝ ↦ RKHS.kerFun H t 1)
      ((armMeasure P_pop Z_pop false).map T_pop))
    {Ck Cl : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck)
    (hCl : (∀ t : ℝ, RKHS.kernel H t t 1 ≤ Cl) ∧ 0 ≤ Cl) :
    let P0 := armMeasure P_pop Z_pop false
    let μX0 := P0.map X_pop
    let μTX0 := P0.map (fun ω ↦ (X_pop ω, T_pop ω))
    AEStronglyMeasurable (condMeanEmbedding H P_pop Z_pop T_pop X_pop false) μX0 ∧
      ∀ (h : H) (f : G),
        ∫ x, ⟪h, condMeanEmbedding H P_pop Z_pop T_pop X_pop false x⟫_ℝ * f x ∂μX0 =
          ∫ xt, h xt.2 * f xt.1 ∂μTX0 := by
  intro P0 μX0 μTX0
  have : IsProbabilityMeasure P0 := isProbabilityMeasure_armMeasure hZ0
  have hfst_map : μTX0.map Prod.fst = (armMeasure P_pop Z_pop false).map X_pop := by
    rw [Measure.map_map measurable_fst (hX.prodMk hT)]; rfl
  have hsnd_map : μTX0.map Prod.snd = (armMeasure P_pop Z_pop false).map T_pop := by
    rw [Measure.map_map measurable_snd (hX.prodMk hT)]; rfl
  have hGj : AEStronglyMeasurable (fun xt : 𝒳 × ℝ ↦ RKHS.kerFun G xt.1 1) μTX0 :=
    (hfst_map ▸ hG_meas).comp_measurable measurable_fst
  have hHj : AEStronglyMeasurable (fun xt : 𝒳 × ℝ ↦ RKHS.kerFun H xt.2 1) μTX0 :=
    (hsnd_map ▸ hH_meas).comp_measurable measurable_snd
  have hHj_int : Integrable (fun xt : 𝒳 × ℝ ↦ RKHS.kerFun H xt.2 1) μTX0 :=
    Integrable.of_bound hHj (Real.sqrt Cl) (.of_forall fun xt ↦ by
      rw [norm_kerFun_one H xt.2]; exact Real.sqrt_le_sqrt (hCl.1 xt.2))
  have hmH_int : Integrable (condMeanEmbedding H P_pop Z_pop T_pop X_pop false) μX0 := by
    simpa [condMeanEmbedding_def, rkhsMeanEmbedding_def] using
      hHj_int.integral_condDistrib_map hX.aemeasurable hT.aemeasurable
  refine ⟨hmH_int.aestronglyMeasurable, fun h f ↦ ?_⟩
  let κ := ProbabilityTheory.condDistrib T_pop X_pop P0
  have hcomp : μX0 ⊗ₘ κ = μTX0 :=
    ProbabilityTheory.compProd_map_condDistrib hX.aemeasurable hT.aemeasurable
  let ψ : 𝒳 × ℝ → ℝ := fun xt ↦ h xt.2 * f xt.1
  have hψ_eq : ψ = fun xt ↦ ⟪h, RKHS.kerFun H xt.2 1⟫_ℝ * ⟪f, RKHS.kerFun G xt.1 1⟫_ℝ := by
    ext xt
    have hh : ⟪h, RKHS.kerFun H xt.2 1⟫_ℝ = h xt.2 := by
      rw [real_inner_comm, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
    have hf : ⟪f, RKHS.kerFun G xt.1 1⟫_ℝ = f xt.1 := by
      rw [real_inner_comm, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
    rw [hh, hf]
  have hψ_asm : AEStronglyMeasurable ψ μTX0 := by
    rw [hψ_eq]
    exact ((innerSL ℝ h).continuous.comp_aestronglyMeasurable hHj).mul
      ((innerSL ℝ f).continuous.comp_aestronglyMeasurable hGj)
  have hψ_int : Integrable ψ μTX0 :=
    Integrable.of_bound hψ_asm ((Real.sqrt Cl * ‖h‖) * (Real.sqrt Ck * ‖f‖))
      (.of_forall fun xt ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (rkhs_abs_apply_le_of_diag_le H hCl.1 h xt.2)
          (rkhs_abs_apply_le_of_diag_le G hCk.1 f xt.1) (abs_nonneg _) (by positivity))
  have hrhs : ∫ xt, ψ xt ∂μTX0 = ∫ x, (∫ t, h t * f x ∂(κ x)) ∂μX0 := by
    rw [← hcomp, Measure.integral_compProd (hcomp.symm ▸ hψ_int)]
  rw [hrhs]
  refine integral_congr_ae ?_
  filter_upwards [hHj_int.condDistrib_ae_map hX.aemeasurable hT.aemeasurable] with x hx_int
  rw [condMeanEmbedding_def, inner_rkhsMeanEmbedding_right H hx_int h, integral_mul_const]

/-- Uncensored treated-arm covariate kernel mean embedding convergence rate
`‖μ̂_{X_1} - μ_{X_1}‖_G = O_p(m_k^{-1/2})` (`Chapter1.tex` L566--571). -/
theorem isBigOInProbability_empMeanEmbedding_sub
    {𝒳 : Type*} [MeasurableSpace 𝒳] (μX1 : Measure 𝒳) [IsProbabilityMeasure μX1]
    (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] [RKHS ℝ G 𝒳 ℝ]
    (hG_X1 : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1) μX1)
    {Ck : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {m : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k)
    {X1_s : ∀ k, Fin (m k) → Ω k → 𝒳}
    (h_indep : ∀ k, iIndepFun (X1_s k) (P k))
    (h_law : ∀ k j, HasLaw (X1_s k j) μX1 (P k)) :
    IsBigOInProbability P
      (fun k ω ↦ ‖empMeanEmbedding G (fun j ↦ X1_s k j ω) - rkhsMeanEmbedding G μX1‖)
      (fun k ↦ (Real.sqrt (m k : ℝ))⁻¹) := by
  simp_rw [empMeanEmbedding_def, rkhsMeanEmbedding_def]
  exact isBigOInProbability_norm_iid_hilbertMean_sub μX1 hG_X1 (Real.sqrt_nonneg Ck)
    (fun x ↦ by rw [norm_kerFun_one G x]; exact Real.sqrt_le_sqrt (hCk.1 x))
    hm h_indep h_law

/-- Under two-sample proportionality `c_m * n_k ≤ m_k` (`0 < c_m`),
`‖μ̂_{X_1} - μ_{X_1}‖_G = O_p(n_k^{-1/2})`. -/
theorem isBigOInProbability_empMeanEmbedding_sub_of_ge
    {𝒳 : Type*} [MeasurableSpace 𝒳] (μX1 : Measure 𝒳) [IsProbabilityMeasure μX1]
    (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] [RKHS ℝ G 𝒳 ℝ]
    (hG_X1 : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1) μX1)
    {Ck : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n m : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hm : ∀ k, 1 ≤ m k)
    (hm_ge : ∃ c_m : ℝ, 0 < c_m ∧ ∀ k, c_m * (n k : ℝ) ≤ (m k : ℝ))
    {X1_s : ∀ k, Fin (m k) → Ω k → 𝒳}
    (h_indep : ∀ k, iIndepFun (X1_s k) (P k))
    (h_law : ∀ k j, HasLaw (X1_s k j) μX1 (P k)) :
    IsBigOInProbability P
      (fun k ω ↦ ‖empMeanEmbedding G (fun j ↦ X1_s k j ω) - rkhsMeanEmbedding G μX1‖)
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := by
  obtain ⟨c_m, hc_m, hge⟩ := hm_ge
  refine (isBigOInProbability_empMeanEmbedding_sub μX1 G hG_X1 hCk hm h_indep h_law).mono
    (C := (Real.sqrt c_m)⁻¹) fun k ↦ ?_
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
  have hsqrt_le : Real.sqrt c_m * Real.sqrt (n k : ℝ) ≤ Real.sqrt (m k : ℝ) := by
    rw [← Real.sqrt_mul hc_m.le]
    exact Real.sqrt_le_sqrt (hge k)
  simp only [abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_inv]
  exact inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hc_m) (Real.sqrt_pos.mpr hn_pos)) hsqrt_le

end DisintegrationAndTreatedMean

/-! ### Theorem 3: Convergence Rate of the Stochastic Error -/

section Theorem3StochasticRate

private lemma sqrt_le_add_one {u : ℝ} (hu : 0 ≤ u) : Real.sqrt u ≤ u + 1 := by
  nlinarith [Real.sq_sqrt hu, sq_nonneg (Real.sqrt u - 1 / 2)]

private lemma nat_rpow_neg_half (n : ℕ) : (n : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (Nat.cast_nonneg n), Real.sqrt_eq_rpow]

private lemma inv_sqrt_eq_rpow {x : ℝ} (hx : 0 < x) : (Real.sqrt x)⁻¹ = x ^ (-1 / 2 : ℝ) := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]

private lemma inv_sqrt_le_sqrt_max_mul_inv {x E_max : ℝ} (hx : 0 < x) (hle : x ≤ E_max) :
    (Real.sqrt x)⁻¹ ≤ Real.sqrt (max E_max 1) * x⁻¹ := by
  have h1 : x ≤ max E_max 1 := hle.trans (le_max_left _ _)
  have hsq : Real.sqrt x ≤ Real.sqrt (max E_max 1) := Real.sqrt_le_sqrt h1
  have hid : (Real.sqrt x)⁻¹ = Real.sqrt x * x⁻¹ := by
    field_simp [hx.ne', (Real.sqrt_pos.mpr hx).ne']
    exact (Real.sq_sqrt hx.le).symm
  rw [hid]
  exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hx.le)

/-- Squared feature norm `x ↦ ‖k(·, x)‖²` is integrable under `k(x, x) ≤ Ck`. -/
theorem integrable_kerFun_sq_of_diag_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] [RKHS ℝ G 𝒳 ℝ]
    (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (hG : AEStronglyMeasurable (fun z : 𝒳 ↦ RKHS.kerFun G z 1) μ)
    {Ck : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck) :
    Integrable (fun z : 𝒳 ↦ ‖RKHS.kerFun G z 1‖ ^ 2) μ :=
  Integrable.of_bound (hG.norm.pow 2) Ck (.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_kerFun_one G z,
      Real.sq_sqrt (rkhs_kernel_diag_nonneg G z)]
    exact hCk.1 z)

/-- **Unrestricted Stochastic Error Rate (`\label{rate_stoch}`, all `ε_k > 0`)**:
Under `CausalSurvivalSampleSetup` and Assumption `(i)`, for *any* positive regularization sequence
`ε_k > 0` (without requiring `ε_k` to be bounded above), the stochastic error satisfies
`O_p(n_k^{-1/2} * max(ε_k^{-1/2}, ε_k^{-1}))`. -/
theorem theorem3_stochastic_error_rate_general
    {Ω_pop 𝒳 : Type*} [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace 𝒳]
    {P_pop : Measure Ω_pop} [IsProbabilityMeasure P_pop]
    {Z_pop : Ω_pop → Bool} {T_pop C_pop : Ω_pop → ℝ} {X_pop : Ω_pop → 𝒳}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n m : ℕ → ℕ}
    {T_s C_s : ∀ k, Fin (n k) → Ω k → ℝ} {X_s : ∀ k, Fin (n k) → Ω k → 𝒳}
    {X1_s : ∀ k, Fin (m k) → Ω k → 𝒳} {τ : ℝ}
    (hSetup : CausalSurvivalSampleSetup P_pop Z_pop T_pop C_pop X_pop P n m T_s C_s X_s X1_s τ)
    (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H ℝ ℝ]
    (hG_meas : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1)
      ((armMeasure P_pop Z_pop false).map X_pop))
    (hH_meas : AEStronglyMeasurable (fun t : ℝ ↦ RKHS.kerFun H t 1)
      ((armMeasure P_pop Z_pop false).map T_pop))
    {Ck Cl : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck)
    (hCl : (∀ t : ℝ, RKHS.kernel H t t 1 ≤ Cl) ∧ 0 ≤ Cl)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) :
    let P0 := armMeasure P_pop Z_pop false
    let μX0 := P0.map X_pop
    let μX1 := (armMeasure P_pop Z_pop true).map X_pop
    let μTX0 := P0.map (fun ω ↦ (X_pop ω, T_pop ω))
    let hint := integrable_kerFun_sq_of_diag_le G μX0 hG_meas hCk
    IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        ‖empiricalCausalSurvivalEmbedding G H (fun i ↦ X_s k i ω) tStar δ
            (fun j ↦ X1_s k j ω) (hε k) -
          covOp G H μTX0 ((covOpResolventEquiv G μX0 hG_meas hint (hε k)).symm
            (rkhsMeanEmbedding G μX1))‖)
      (fun k ↦ (n k : ℝ) ^ (-1 / 2 : ℝ) * max ((Real.sqrt (ε k))⁻¹) ((ε k)⁻¹)) := by
  intro P0 μX0 μX1 μTX0 hint
  have : IsProbabilityMeasure (armMeasure P_pop Z_pop true) :=
    isProbabilityMeasure_armMeasure hSetup.hZ1
  have : IsProbabilityMeasure μX1 :=
    (Measure.isProbabilityMeasure_map_iff hSetup.ctrl.hX_meas.aemeasurable).mpr inferInstance
  let S := rkhsToL2 G μX0 hG_meas hCk
  let gL2 := hSetup.rnDeriv_L2.toLp _
  have hRpop_le : ∀ k,
      ‖(covOpResolventEquiv G μX0 hG_meas hint (hε k)).symm (rkhsMeanEmbedding G μX1)‖ ≤
        (2 * Real.sqrt (ε k))⁻¹ * ‖gL2‖ := fun k ↦ by
    rw [covOpResolventEquiv_eq_tikhonovNormalEquiv G μX0 hG_meas hCk hint (hε k),
      rkhsMeanEmbedding_eq_adjoint_rnDeriv G μX0 hG_meas hCk hSetup.ac_X1_X0 hSetup.rnDeriv_L2,
      ← ContinuousLinearMap.tikhonovOp_apply]
    exact S.norm_tikhonovOp_apply_le (hε k) gL2
  have hW_bo := (isBigOInProbability_ipcwWeightMean_sub_one hSetup.ctrl).2.2
  have hconst1 : IsBigOInProbability P (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 1) :=
    isBigOInProbability_of_le_const (C := 1) fun _ _ ↦ by simp
  have hW1_bo := hW_bo.add hconst1
  have hBaker_bo : IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        let W := ipcwSampleWeights tStar δ
        Real.sqrt Cl * (((n k : ℝ)⁻¹ * ∑ i : Fin (n k), W i) + 1) * (2 * Real.sqrt (ε k))⁻¹)
      (fun k ↦ (Real.sqrt (ε k))⁻¹) := by
    have hdet : IsBigOInProbability P
        (fun k _ ↦ Real.sqrt Cl * (2 * Real.sqrt (ε k))⁻¹)
        (fun k ↦ (Real.sqrt (ε k))⁻¹) :=
      isBigOInProbability_of_le_const (C := Real.sqrt Cl / 2) fun k _ ↦ by
        have hpos : 0 < Real.sqrt (ε k) := Real.sqrt_pos.mpr (hε k)
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact le_of_eq (by field_simp [hpos.ne'])
    refine isBigOInProbability_of_ae_le ((hW1_bo.mul hdet).mono (C := 1) fun k ↦ by simp)
      fun k ↦ .of_forall fun ω ↦ ?_
    exact le_of_eq (congr_arg abs (by dsimp only; ring))
  have hμ1_bo := isBigOInProbability_empMeanEmbedding_sub_of_ge μX1 G
    (hG_meas.mono_ac hSetup.ac_X1_X0) hCk hSetup.ctrl.hn hSetup.hm hSetup.hm_ge
    hSetup.indep_X1 hSetup.law_X1
  have hTX_bo := (isBigOInProbability_empCovOpTX_sub_covOp hSetup.ctrl G H
    hG_meas hH_meas hCk hCl).2
  have hXX_bo := (isBigOInProbability_empCovOpXX_sub_covOpSelf hSetup.ctrl G hG_meas hCk).2
  let r_max : ℕ → ℝ := fun k ↦ (n k : ℝ) ^ (-1 / 2 : ℝ) * max ((Real.sqrt (ε k))⁻¹) ((ε k)⁻¹)
  have hA_bo : IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        let W := ipcwSampleWeights tStar δ
        (Real.sqrt Cl * (((n k : ℝ)⁻¹ * ∑ i : Fin (n k), W i) + 1) * (2 * Real.sqrt (ε k))⁻¹) *
          ‖empMeanEmbedding G (fun j ↦ X1_s k j ω) - rkhsMeanEmbedding G μX1‖)
      r_max :=
    (hBaker_bo.mul hμ1_bo).mono (C := 1) fun k ↦ by
      have hmax_nn : 0 ≤ max ((Real.sqrt (ε k))⁻¹) ((ε k)⁻¹) :=
        le_trans (by positivity) (le_max_left _ _)
      dsimp only [r_max]
      rw [one_mul, nat_rpow_neg_half, abs_of_nonneg (by positivity),
        abs_of_nonneg (mul_nonneg (by positivity) hmax_nn), mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hB_bo : IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        let W := ipcwSampleWeights tStar δ
        ‖empCovOpTX G H (fun i ↦ X_s k i ω) tStar W - covOp G H μTX0‖ *
          ((2 * Real.sqrt (ε k))⁻¹ * ‖gL2‖))
      r_max := by
    have hdet : IsBigOInProbability P
        (fun k _ ↦ (2 * Real.sqrt (ε k))⁻¹ * ‖gL2‖) (fun k ↦ (Real.sqrt (ε k))⁻¹) :=
      isBigOInProbability_of_le_const (C := ‖gL2‖ / 2) fun k _ ↦ by
        have hpos : 0 < Real.sqrt (ε k) := Real.sqrt_pos.mpr (hε k)
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact le_of_eq (by field_simp [hpos.ne'])
    refine (hTX_bo.mul hdet).mono (C := 1) fun k ↦ ?_
    have hmax_nn : 0 ≤ max ((Real.sqrt (ε k))⁻¹) ((ε k)⁻¹) :=
      le_trans (by positivity) (le_max_left _ _)
    dsimp only [r_max]
    rw [one_mul, nat_rpow_neg_half, abs_of_nonneg (by positivity),
      abs_of_nonneg (mul_nonneg (by positivity) hmax_nn)]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hC_bo : IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        let W := ipcwSampleWeights tStar δ
        (Real.sqrt Cl * (((n k : ℝ)⁻¹ * ∑ i : Fin (n k), W i) + 1) * (2 * Real.sqrt (ε k))⁻¹) *
          ‖empCovOpXX G (fun i ↦ X_s k i ω) W - covOpSelf G μX0‖ *
          ((2 * Real.sqrt (ε k))⁻¹ * ‖gL2‖))
      r_max := by
    have hdet : IsBigOInProbability P
        (fun k _ ↦ (2 * Real.sqrt (ε k))⁻¹ * ‖gL2‖) (fun k ↦ (Real.sqrt (ε k))⁻¹) :=
      isBigOInProbability_of_le_const (C := ‖gL2‖ / 2) fun k _ ↦ by
        have hpos : 0 < Real.sqrt (ε k) := Real.sqrt_pos.mpr (hε k)
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact le_of_eq (by field_simp [hpos.ne'])
    refine ((hBaker_bo.mul hXX_bo).mul hdet).mono (C := 1) fun k ↦ ?_
    have hmax_nn : 0 ≤ max ((Real.sqrt (ε k))⁻¹) ((ε k)⁻¹) :=
      le_trans (by positivity) (le_max_left _ _)
    have hsq : (Real.sqrt (ε k))⁻¹ * (Real.sqrt (ε k))⁻¹ = (ε k)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (hε k).le]
    dsimp only [r_max]
    rw [one_mul, nat_rpow_neg_half, abs_of_nonneg (by positivity),
      abs_of_nonneg (mul_nonneg (by positivity) hmax_nn),
      mul_right_comm (Real.sqrt (ε k))⁻¹, hsq, mul_comm ((ε k)⁻¹)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  refine isBigOInProbability_of_ae_le ((hA_bo.add hB_bo).add hC_bo) fun k ↦ .of_forall fun ω ↦ ?_
  let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
  let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
  let W := ipcwSampleWeights tStar δ
  have hW : ∀ i, 0 ≤ W i := ipcwSampleWeights_nonneg tStar δ
  have hsum_nn : 0 ≤ (n k : ℝ)⁻¹ * ∑ i : Fin (n k), W i :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ hW i)
  have hBaker_pt :
      ‖(empCovOpTX G H (fun i ↦ X_s k i ω) tStar W).comp
          (empCovResolventEquiv G (fun i ↦ X_s k i ω) W hW (hε k)).symm.toContinuousLinearMap‖ ≤
        Real.sqrt Cl * (((n k : ℝ)⁻¹ * ∑ i : Fin (n k), W i) + 1) * (2 * Real.sqrt (ε k))⁻¹ :=
    (norm_empCovOpTX_comp_resolvent_le G H (fun i ↦ X_s k i ω) tStar hW (hε k)
      ⟨fun i ↦ hCl.1 (tStar i), hCl.2⟩).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_le_add_one hsum_nn) (Real.sqrt_nonneg Cl))
        (by positivity))
  have hdecomp := stochasticError_decomposition_le G H (fun i ↦ X_s k i ω) tStar hW
    μTX0 μX0 hG_meas hint (hε k) (empMeanEmbedding G (fun j ↦ X1_s k j ω))
    (rkhsMeanEmbedding G μX1)
  rw [abs_of_nonneg (norm_nonneg _), empiricalCausalSurvivalEmbedding_def]
  refine (hdecomp.trans ?_).trans (le_abs_self _)
  rw [norm_sub_rev (covOpSelf G μX0)]
  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hBaker_pt (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hRpop_le k) (norm_nonneg _))) ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right hBaker_pt (norm_nonneg _))
    (hRpop_le k) (norm_nonneg _) (by positivity)

/-- **Theorem 3 (`\label{rate_stoch}`, `Chapter1.tex` L551--555)**:
Convergence rate of the stochastic error of the causal survival embedding estimator:
under Assumptions `(i)` and `(iii)`--`(vi)` (`CausalSurvivalSampleSetup`) and any bounded positive
regularization sequence `0 < ε_k ≤ E_max` (including every `ε_k → 0` sequence),
`‖𝒞̂*_{TX}(𝒞̂*_{XX} + ε_k I)⁻¹ μ̂_{X_1} - 𝒞_{TX}(𝒞_{XX} + ε_k I)⁻¹ μ_{X_1}‖_H` is
`O_p(n_k^{-1/2} ε_k^{-1})`.
-/
theorem theorem3_stochastic_error_rate
    {Ω_pop 𝒳 : Type*} [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace 𝒳]
    {P_pop : Measure Ω_pop} [IsProbabilityMeasure P_pop]
    {Z_pop : Ω_pop → Bool} {T_pop C_pop : Ω_pop → ℝ} {X_pop : Ω_pop → 𝒳}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n m : ℕ → ℕ}
    {T_s C_s : ∀ k, Fin (n k) → Ω k → ℝ} {X_s : ∀ k, Fin (n k) → Ω k → 𝒳}
    {X1_s : ∀ k, Fin (m k) → Ω k → 𝒳} {τ : ℝ}
    (hSetup : CausalSurvivalSampleSetup P_pop Z_pop T_pop C_pop X_pop P n m T_s C_s X_s X1_s τ)
    (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H ℝ ℝ]
    (hG_meas : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1)
      ((armMeasure P_pop Z_pop false).map X_pop))
    (hH_meas : AEStronglyMeasurable (fun t : ℝ ↦ RKHS.kerFun H t 1)
      ((armMeasure P_pop Z_pop false).map T_pop))
    {Ck Cl : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck)
    (hCl : (∀ t : ℝ, RKHS.kernel H t t 1 ≤ Cl) ∧ 0 ≤ Cl)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε_bdd : ∃ E_max : ℝ, ∀ k, ε k ≤ E_max) :
    let P0 := armMeasure P_pop Z_pop false
    let μX0 := P0.map X_pop
    let μX1 := (armMeasure P_pop Z_pop true).map X_pop
    let μTX0 := P0.map (fun ω ↦ (X_pop ω, T_pop ω))
    let hint := integrable_kerFun_sq_of_diag_le G μX0 hG_meas hCk
    IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        ‖empiricalCausalSurvivalEmbedding G H (fun i ↦ X_s k i ω) tStar δ
            (fun j ↦ X1_s k j ω) (hε k) -
          covOp G H μTX0 ((covOpResolventEquiv G μX0 hG_meas hint (hε k)).symm
            (rkhsMeanEmbedding G μX1))‖)
      (fun k ↦ (n k : ℝ) ^ (-1 / 2 : ℝ) * (ε k)⁻¹) := by
  obtain ⟨E_max, hE⟩ := hε_bdd
  refine (theorem3_stochastic_error_rate_general hSetup G H hG_meas hH_meas hCk hCl hε).mono
    (C := Real.sqrt (max E_max 1)) fun k ↦ ?_
  have h1 : 1 ≤ Real.sqrt (max E_max 1) := Real.one_le_sqrt.mpr (le_max_right _ _)
  have hmax : max ((Real.sqrt (ε k))⁻¹) ((ε k)⁻¹) ≤ Real.sqrt (max E_max 1) * (ε k)⁻¹ :=
    max_le (inv_sqrt_le_sqrt_max_mul_inv (hε k) (hE k))
      (le_mul_of_one_le_left (inv_nonneg.mpr (hε k).le) h1)
  rw [abs_mul, abs_mul, abs_of_nonneg (lt_max_of_lt_right (inv_pos.mpr (hε k))).le,
    abs_of_nonneg (inv_nonneg.mpr (hε k).le)]
  exact (mul_le_mul_of_nonneg_left hmax (abs_nonneg _)).trans_eq (by ring)

end Theorem3StochasticRate

/-! ### Corollary 1: Consistency in RKHS Norm -/

section Corollary1Consistency

private lemma bdd_of_tendsto_nhds {ε : ℕ → ℝ} {L : ℝ} (h : Tendsto ε atTop (𝓝 L)) :
    ∃ E_max : ℝ, ∀ k, ε k ≤ E_max := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp h) 1 zero_lt_one)
  let B_fin : ℝ := ∑ i ∈ Finset.range N, |ε i|
  refine ⟨max (|L| + 1) B_fin, fun k ↦ ?_⟩
  rcases le_or_gt N k with hk | hk
  · have hd := hN k hk
    rw [Real.dist_eq] at hd
    have hlt : ε k < |L| + 1 := by linarith [le_abs_self L, abs_sub_lt_iff.mp hd]
    exact hlt.le.trans (le_max_left _ _)
  · have hmem : k ∈ Finset.range N := Finset.mem_range.mpr hk
    have hle_sum : ε k ≤ B_fin :=
      (le_abs_self (ε k)).trans (Finset.single_le_sum (fun i _ ↦ abs_nonneg (ε i)) hmem)
    exact hle_sum.trans (le_max_right _ _)

private lemma isLittleOInProbability_one_of_det_tendsto_zero
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    IsLittleOInProbability P (fun k _ ↦ a k) (fun _ ↦ 1) := by
  rw [isLittleOInProbability_one_iff]
  intro δ hδ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Metric.tendsto_nhds.mp ha) δ hδ] with k hk
  rw [Real.dist_eq, sub_zero] at hk
  have hemp : {ω : Ω k | δ < |a k|} = ∅ := by
    ext ω; simp [not_lt.mpr hk.le]
  simp [hemp]

/-- Under `F_{X_1} ≪ F_{X_0}`, `counterfactualMeasure ... false true` is absolutely continuous
with respect to `(armMeasure P_pop Z_pop false).map T_pop`. -/
theorem counterfactualMeasure_absolutelyContinuous
    {Ω_pop 𝒳 : Type*} [MeasurableSpace Ω_pop] [MeasurableSpace 𝒳]
    {P_pop : Measure Ω_pop} [IsProbabilityMeasure P_pop]
    {Z_pop : Ω_pop → Bool} {T_pop : Ω_pop → ℝ} {X_pop : Ω_pop → 𝒳}
    (hZ0 : P_pop {ω | Z_pop ω = false} ≠ 0) (hX : Measurable X_pop) (hT : Measurable T_pop)
    (hac : (armMeasure P_pop Z_pop true).map X_pop ≪ (armMeasure P_pop Z_pop false).map X_pop) :
    counterfactualMeasure P_pop Z_pop T_pop X_pop false true ≪
      (armMeasure P_pop Z_pop false).map T_pop := by
  let P0 := armMeasure P_pop Z_pop false
  have : IsProbabilityMeasure P0 := isProbabilityMeasure_armMeasure hZ0
  let κ := ProbabilityTheory.condDistrib T_pop X_pop P0
  let μX0 := P0.map X_pop
  let μX1 := (armMeasure P_pop Z_pop true).map X_pop
  have hbind0 : κ ∘ₘ μX0 = P0.map T_pop := by
    have hcomp := ProbabilityTheory.compProd_map_condDistrib (μ := P0) hX.aemeasurable
      hT.aemeasurable
    have hsnd := congr_arg Measure.snd hcomp
    rwa [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd (hX.prodMk hT)] at hsnd
  rw [counterfactualMeasure_def, ← hbind0]
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [Measure.bind_apply hs κ.aemeasurable] at h0 ⊢
  have hae0 : ∀ᵐ x ∂μX0, κ x s = 0 :=
    (lintegral_eq_zero_iff (ProbabilityTheory.Kernel.measurable_coe κ hs)).mp h0
  exact lintegral_eq_zero_of_ae_eq_zero (hac.ae_le hae0)

/-- **Corollary 1 (`\label{cons}`, `Chapter1.tex` L708--717, L969--976)**:
Consistency of the causal survival embedding estimator in RKHS norm: under Assumptions `(i)`--`(vi)`
(`CausalSurvivalSampleSetup` + `DenseRange (rkhsToL2 G μX0 hG_meas hCk)`), if `ε_k > 0`,
`ε_k → 0`, and `√n_k * ε_k → ∞`, then `‖μ̂_{T⟨0|1⟩} - μ_{T⟨0|1⟩}‖_H = o_p(1)`. -/
theorem corollary1_consistency
    {Ω_pop 𝒳 : Type*} [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace 𝒳]
    {P_pop : Measure Ω_pop} [IsProbabilityMeasure P_pop]
    {Z_pop : Ω_pop → Bool} {T_pop C_pop : Ω_pop → ℝ} {X_pop : Ω_pop → 𝒳}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n m : ℕ → ℕ}
    {T_s C_s : ∀ k, Fin (n k) → Ω k → ℝ} {X_s : ∀ k, Fin (n k) → Ω k → 𝒳}
    {X1_s : ∀ k, Fin (m k) → Ω k → 𝒳} {τ : ℝ}
    (hSetup : CausalSurvivalSampleSetup P_pop Z_pop T_pop C_pop X_pop P n m T_s C_s X_s X1_s τ)
    (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H ℝ ℝ]
    (hG_meas : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1)
      ((armMeasure P_pop Z_pop false).map X_pop))
    (hH_meas : AEStronglyMeasurable (fun t : ℝ ↦ RKHS.kerFun H t 1)
      ((armMeasure P_pop Z_pop false).map T_pop))
    {Ck Cl : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck)
    (hCl : (∀ t : ℝ, RKHS.kernel H t t 1 ≤ Cl) ∧ 0 ≤ Cl)
    (hDense : DenseRange (rkhsToL2 G ((armMeasure P_pop Z_pop false).map X_pop) hG_meas hCk))
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε_zero : Tendsto ε atTop (𝓝 0))
    (h_rate : Tendsto (fun k ↦ Real.sqrt (n k : ℝ) * ε k) atTop atTop) :
    IsLittleOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        ‖empiricalCausalSurvivalEmbedding G H (fun i ↦ X_s k i ω) tStar δ
            (fun j ↦ X1_s k j ω) (hε k) -
          counterfactualMeanEmbedding H P_pop Z_pop T_pop X_pop false true‖)
      (fun _ ↦ 1) := by
  let P0 := armMeasure P_pop Z_pop false
  let μX0 := P0.map X_pop
  let μX1 := (armMeasure P_pop Z_pop true).map X_pop
  let μTX0 := P0.map (fun ω ↦ (X_pop ω, T_pop ω))
  let hint := integrable_kerFun_sq_of_diag_le G μX0 hG_meas hCk
  have hstoch_bo := theorem3_stochastic_error_rate hSetup G H hG_meas hH_meas hCk hCl hε
    (bdd_of_tendsto_nhds hε_zero)
  have hr_zero : Tendsto (fun k ↦ (n k : ℝ) ^ (-1 / 2 : ℝ) * (ε k)⁻¹) atTop (𝓝 0) := by
    have heq : (fun k ↦ (n k : ℝ) ^ (-1 / 2 : ℝ) * (ε k)⁻¹) =
        fun k ↦ (Real.sqrt (n k : ℝ) * ε k)⁻¹ := by
      ext k; rw [nat_rpow_neg_half, mul_inv]
    rw [heq]
    exact tendsto_inv_atTop_zero.comp h_rate
  have hstoch_lo := hstoch_bo.isLittleOInProbability_one_of_tendsto_zero hr_zero
  obtain ⟨hmH, hdis⟩ := condMeanEmbedding_measurable_and_disintegration
    hSetup.ctrl.hZ0 hSetup.ctrl.hX_meas hSetup.ctrl.hT_meas G H hG_meas hH_meas hCk hCl
  have hfst_map : μTX0.map Prod.fst = (armMeasure P_pop Z_pop false).map X_pop := by
    rw [Measure.map_map measurable_fst (hSetup.ctrl.hX_meas.prodMk hSetup.ctrl.hT_meas)]; rfl
  have hsnd_map : μTX0.map Prod.snd = (armMeasure P_pop Z_pop false).map T_pop := by
    rw [Measure.map_map measurable_snd (hSetup.ctrl.hX_meas.prodMk hSetup.ctrl.hT_meas)]; rfl
  have hGj : AEStronglyMeasurable (fun xt : 𝒳 × ℝ ↦ RKHS.kerFun G xt.1 1) μTX0 :=
    (hfst_map ▸ hG_meas).comp_measurable measurable_fst
  have hHj : AEStronglyMeasurable (fun xt : 𝒳 × ℝ ↦ RKHS.kerFun H xt.2 1) μTX0 :=
    (hsnd_map ▸ hH_meas).comp_measurable measurable_snd
  have hintj : Integrable (fun xt : 𝒳 × ℝ ↦ ‖RKHS.kerFun H xt.2 1‖ * ‖RKHS.kerFun G xt.1 1‖)
      μTX0 :=
    Integrable.of_bound (hHj.norm.mul hGj.norm) (Real.sqrt Cl * Real.sqrt Ck)
      (.of_forall fun xt ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul (by rw [norm_kerFun_one H xt.2]; exact Real.sqrt_le_sqrt (hCl.1 xt.2))
          (by rw [norm_kerFun_one G xt.1]; exact Real.sqrt_le_sqrt (hCk.1 xt.1))
          (norm_nonneg _) (Real.sqrt_nonneg _))
  have happrox_nhds := tendsto_covOp_resolvent_approxError_zero G H μX0 hG_meas hCk hint hDense
    (condMeanEmbedding H P_pop Z_pop T_pop X_pop false) hmH
    ⟨fun x ↦ norm_condMeanEmbedding_le_of_diag_le H P_pop Z_pop T_pop X_pop false x hCl, hCl.2⟩
    μTX0 hGj hHj hintj hdis hSetup.ac_X1_X0 hSetup.rnDeriv_L2
  have hε_nhdsGT : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε hε_zero (.of_forall hε)
  let a_approx : ℕ → ℝ := fun k ↦
    ‖covOp G H μTX0 ((covOpResolventEquiv G μX0 hG_meas hint (hε k)).symm
        (rkhsMeanEmbedding G μX1)) -
      counterfactualMeanEmbedding H P_pop Z_pop T_pop X_pop false true‖
  have happrox_seq : Tendsto a_approx atTop (𝓝 0) := by
    refine (happrox_nhds.comp hε_nhdsGT).congr fun k ↦ ?_
    simp only [Function.comp_apply, dite_eq_left (hε k), counterfactualMeanEmbedding_def, a_approx,
      μX1]
  have happrox_lo := isLittleOInProbability_one_of_det_tendsto_zero P happrox_seq
  refine isLittleOInProbability_of_ae_le (hstoch_lo.add happrox_lo)
    (.of_forall fun k ↦ .of_forall fun ω ↦ ?_)
  let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
  let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
  let μhat := empiricalCausalSurvivalEmbedding G H (fun i ↦ X_s k i ω) tStar δ
    (fun j ↦ X1_s k j ω) (hε k)
  let μreg := covOp G H μTX0 ((covOpResolventEquiv G μX0 hG_meas hint (hε k)).symm
    (rkhsMeanEmbedding G μX1))
  let μcf := counterfactualMeanEmbedding H P_pop Z_pop T_pop X_pop false true
  rw [abs_of_nonneg (norm_nonneg _)]
  have htri : ‖μhat - μcf‖ ≤ ‖μhat - μreg‖ + ‖μreg - μcf‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (μhat - μreg) (μreg - μcf)
  exact htri.trans (le_abs_self _)

/-- **Corollary 1 with Potential-Outcome Identification**:
Under conditional exogeneity `Tpot false ⟂ᵢ[X_pop; P_pop] Z_pop`, `empiricalCausalSurvivalEmbedding`
converges in probability in `H`-norm to the counterfactual potential-outcome survival embedding
`rkhsMeanEmbedding H ((armMeasure P_pop Z_pop true).map (Tpot false))`. -/
theorem corollary1_consistency_potentialOutcome
    {Ω_pop 𝒳 : Type*} [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace 𝒳]
    {P_pop : Measure Ω_pop} [IsProbabilityMeasure P_pop]
    {Z_pop : Ω_pop → Bool} (hZ : Measurable Z_pop) {Tpot : Bool → Ω_pop → ℝ}
    (hT0 : Measurable (Tpot false)) {C_pop : Ω_pop → ℝ} {X_pop : Ω_pop → 𝒳}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n m : ℕ → ℕ}
    {T_s C_s : ∀ k, Fin (n k) → Ω k → ℝ} {X_s : ∀ k, Fin (n k) → Ω k → 𝒳}
    {X1_s : ∀ k, Fin (m k) → Ω k → 𝒳} {τ : ℝ}
    (hSetup : CausalSurvivalSampleSetup P_pop Z_pop (realizedTime Z_pop Tpot) C_pop X_pop P n m
      T_s C_s X_s X1_s τ)
    (hExog : Tpot false ⟂ᵢ[X_pop, hSetup.ctrl.hX_meas; P_pop] Z_pop)
    (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H ℝ ℝ]
    (hG_meas : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1)
      ((armMeasure P_pop Z_pop false).map X_pop))
    (hH_meas : AEStronglyMeasurable (fun t : ℝ ↦ RKHS.kerFun H t 1)
      ((armMeasure P_pop Z_pop false).map (realizedTime Z_pop Tpot)))
    {Ck Cl : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck)
    (hCl : (∀ t : ℝ, RKHS.kernel H t t 1 ≤ Cl) ∧ 0 ≤ Cl)
    (hDense : DenseRange (rkhsToL2 G ((armMeasure P_pop Z_pop false).map X_pop) hG_meas hCk))
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε_zero : Tendsto ε atTop (𝓝 0))
    (h_rate : Tendsto (fun k ↦ Real.sqrt (n k : ℝ) * ε k) atTop atTop) :
    IsLittleOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        ‖empiricalCausalSurvivalEmbedding G H (fun i ↦ X_s k i ω) tStar δ
            (fun j ↦ X1_s k j ω) (hε k) -
          rkhsMeanEmbedding H ((armMeasure P_pop Z_pop true).map (Tpot false))‖)
      (fun _ ↦ 1) := by
  have hac_cf := counterfactualMeasure_absolutelyContinuous hSetup.ctrl.hZ0 hSetup.ctrl.hX_meas
    hSetup.ctrl.hT_meas hSetup.ac_X1_X0
  have hmeas_cross := counterfactualMeasure_cross (P := P_pop) hZ Tpot hSetup.ctrl.hX_meas hT0
    hExog hSetup.ac_X1_X0
  have hH_T01 : AEStronglyMeasurable (fun t : ℝ ↦ RKHS.kerFun H t 1)
      ((armMeasure P_pop Z_pop true).map (Tpot false)) :=
    hH_meas.mono_ac (hmeas_cross ▸ hac_cf)
  have hint_T01 : Integrable (fun t : ℝ ↦ RKHS.kerFun H t 1)
      ((armMeasure P_pop Z_pop true).map (Tpot false)) :=
    Integrable.of_bound hH_T01 (Real.sqrt Cl) (.of_forall fun t ↦ by
      rw [norm_kerFun_one H t]; exact Real.sqrt_le_sqrt (hCl.1 t))
  rw [← counterfactualMeanEmbedding_cross H hZ Tpot hSetup.ctrl.hX_meas hT0 hExog hSetup.ac_X1_X0
    hint_T01]
  exact corollary1_consistency hSetup G H hG_meas hH_meas hCk hCl hDense hε hε_zero h_rate

end Corollary1Consistency

end

end Papers.arxiv_2306_11704
