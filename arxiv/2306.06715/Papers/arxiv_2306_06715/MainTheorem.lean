module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Costantini, Giovanni Neglia,
   Thrasyvoulos Spyropoulos, "FedDec: Peer-to-peer Aided Federated Learning", arXiv:2306.06715
   (v1), https://arxiv.org/abs/2306.06715v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06715.LocalConvergenceLemmas
public import Papers.arxiv_2306_06715.QuadraticInstance

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Main Convergence Theorem and Joint Non-Vacuity for FedDec

Formalizes Theorem 1 and its intermediate
expected-distance inequality, the fixed-mixing-matrix corollary
(`4_analysis.tex:20`), the synchronization-round output corollary (`3_model_and_algorithm.tex:64`),
and the joint non-vacuity instantiation on the multi-agent stochastic non-i.i.d. quadratic instance
from `Papers.arxiv_2306_06715.QuadraticInstance` (`arXiv:2306.06715v1`).

## Main declarations

- **Main convergence results**:
  - `Papers.arxiv_2306_06715.fedDec_one_step_recurrence`: one-step recurrence for
    $\Delta^t = \mathbb{E}\|\overline{\mathbf{z}}^t - \mathbf{z}^*\|^2$.
  - `Papers.arxiv_2306_06715.fedDec_expected_norm_sq_le`:
    $\mathbb{E}\|\overline{\mathbf{z}}^t - \mathbf{z}^*\|^2 \le \frac{v}{\gamma + t} \le
    \frac{1}{\gamma + t}\bigl(\frac{4B}{\mu^2} +
    (\gamma + 1)\|\mathbf{z}^1 - \mathbf{z}^*\|^2\bigr)$.
  - `Papers.arxiv_2306_06715.integrable_fedDecGlobalCost_avg`: integrability of
    $f(\overline{\mathbf{z}}^t)$ under $L$-smoothness and $L^2$ iterates.
  - `Papers.arxiv_2306_06715.convergence_non_iid_partial_participation`: Theorem 1 bounding
    $\mathbb{E}[f(\overline{\mathbf{z}}^t)] - f(\mathbf{z}^*)$.
  - `Papers.arxiv_2306_06715.convergence_non_iid_partial_participation_at_sync`: output-iterate
    convergence $\mathbb{E}[f(\mathbf{z}_i^t)] - f(\mathbf{z}^*)$ when $H \mid t$.
  - `Papers.arxiv_2306_06715.convergence_fixed_mixing_matrix`: fixed-matrix specialization with
    $|\widehat{\lambda}_2| = |\lambda_2(W)|^2$.
- **Intended-domain joint non-vacuity**:
  - `Papers.arxiv_2306_06715.quad_convergence_non_iid_partial_participation`: concrete application
    of `convergence_non_iid_partial_participation` to the multi-agent heterogeneous noisy random
    link-outage quadratic system (`d = 2, n = 3, K = 2, H = 2`).

## Source correspondence

- `versions/arxiv/4_analysis.tex` (`\label{theo:convergence_non-iid_partial_participation}`,
  lines 5–24, 97–136).
- `versions/arxiv/3_model_and_algorithm.tex` (line 64).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2306_06715

open scoped RealInnerProductSpace Matrix BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

section Helpers

private lemma memLp_finset_sum_mt {Ω ι E : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μP) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [heq]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma memLp_fedDecAvg_mt {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    {d n : ℕ} {X : Ω → Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i : Fin n, MemLp (fun ω ↦ X ω i) 2 μP) :
    MemLp (fun ω ↦ fedDecAvg n (X ω)) 2 μP := by
  have heq : (fun ω ↦ fedDecAvg n (X ω)) = fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, X ω i :=
    funext fun ω ↦ fedDecAvg_def n (X ω)
  rw [heq]
  exact (memLp_finset_sum_mt univ fun i _ ↦ hX i).const_smul (n : ℝ)⁻¹

private lemma measurable_fedDecAvg_mt {d n : ℕ} :
    Measurable (fun v : Fin n → EuclideanSpace ℝ (Fin d) ↦ fedDecAvg n v) := by
  have heq : (fun v : Fin n → EuclideanSpace ℝ (Fin d) ↦ fedDecAvg n v) =
      fun v ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, v i := funext fun v ↦ fedDecAvg_def n v
  rw [heq]
  exact (continuous_const_smul (n : ℝ)⁻¹).measurable.comp
    (Finset.measurable_sum univ fun i _ ↦ measurable_pi_apply i)

private lemma integrable_smooth_comp_memLp {Ω E : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsFiniteMeasure μP] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : TauCeti.HasLipschitzGrad L f g) {Z : Ω → E}
    (hZ_meas : Measurable Z) (hZ_L2 : MemLp Z 2 μP) :
    Integrable (fun ω ↦ f (Z ω)) μP := by
  have hnorm_int : Integrable (fun ω ↦ ‖Z ω‖) μP := hZ_L2.norm.integrable one_le_two
  have hsq_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μP :=
    (memLp_two_iff_integrable_sq_norm hZ_L2.aestronglyMeasurable).mp hZ_L2
  have hdom : Integrable (fun ω ↦ |f 0| + ‖g 0‖ * ‖Z ω‖ + (L / 2) * ‖Z ω‖ ^ 2) μP :=
    ((integrable_const |f 0|).add (hnorm_int.const_mul ‖g 0‖)).add (hsq_int.const_mul (L / 2))
  refine hdom.mono' (hf.continuous.measurable.comp hZ_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have habs := hf.abs_sub_sub_inner_le 0 (Z ω)
  rw [sub_zero] at habs
  have hcs := abs_real_inner_le_norm (g 0) (Z ω)
  have h1 := (abs_le.mp habs).1
  have h2 := (abs_le.mp habs).2
  have hcs1 := (abs_le.mp hcs).1
  have hcs2 := (abs_le.mp hcs).2
  have hf1 := neg_abs_le (f 0)
  have hf2 := le_abs_self (f 0)
  exact ⟨by linarith, by linarith⟩

end Helpers

section MainConvergence

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μP : Measure Ω} {d n K : ℕ}

/-- Integrability of the global federated cost $f(\overline{\mathbf{z}}^t)$ under $L$-smoothness and
bounded local gradient variance. -/
theorem integrable_fedDecGlobalCost_avg [IsProbabilityMeasure μP] [NeZero n]
    (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    (t : ℕ) :
    Integrable (fun ω ↦ fedDecGlobalCost F (fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)))
      μP := by
  have hmem := memLp_fedDec_iterates_of_bounded_var H z₁ hF_smooth hgrad_meas hW_meas hW_ds
    hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_var t
  have hZ_meas := measurable_fedDecZ H z₁ hgrad_meas hW_meas hξ_meas hS_meas η t
  have hf_smooth : TauCeti.HasLipschitzGrad L (fedDecGlobalCost F)
      (gradient (fedDecGlobalCost F)) := by
    have heq : fedDecGlobalCost F = fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F i z :=
      funext (fedDecGlobalCost_def F)
    rw [heq]
    exact hasLipschitzGrad_avg_gradient hF_smooth
  exact integrable_smooth_comp_memLp hf_smooth
    (measurable_fedDecAvg_mt.comp hZ_meas) (memLp_fedDecAvg_mt hmem.1)

/-- One-step recurrence of the expected squared distance
$\Delta^t = \mathbb{E}\|\overline{\mathbf{z}}^t - \mathbf{z}^*\|^2$ (`4_analysis.tex:98-120`):
`Δ (t + 1) ≤ (1 - μ * η t) * Δ t + (η t) ^ 2 * fedDecB K H n L α G Γ (fedDecAvgSigmaSq σ)`. -/
theorem fedDec_one_step_recurrence [IsProbabilityMeasure μP] [NeZero n] [NeZero K]
    (H : ℕ) (hH : 1 ≤ H) (z₁ : EuclideanSpace ℝ (Fin d)) {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    (hF_conv : ∀ i, StrongConvexOn Set.univ μ (F i))
    {zStar : EuclideanSpace ℝ (Fin d)} (hzStar : IsMinOn (fedDecGlobalCost F) Set.univ zStar)
    {zLocalStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hzLocalStar : ∀ i, IsMinOn (F i) Set.univ (zLocalStar i))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    (hW_symm : ∀ t, 1 ≤ t → ∀ ω, (W t ω).IsSymm)
    (hW_iid : ∀ t, 1 ≤ t →
      IdentDistrib (fun ω (i j : Fin n) ↦ W t ω i j) (fun ω (i j : Fin n) ↦ W 1 ω i j) μP μP)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (hS_unif : ∀ t, 2 ≤ t → H ∣ t → ∀ l (i : Fin n), (μP (S t l ⁻¹' {i})).toReal = (n : ℝ)⁻¹)
    (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_unbiased : ∀ t, 1 ≤ t → ∀ i x, ∫ ω, gradEst i x (ξ t i ω) ∂μP = gradient (F i) x)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} {G : ℝ}
    (hZ_mem : ∀ s, 1 ≤ s → ∀ ω i,
      fedDecZ H z₁ gradEst W ξ S (fedDecStepsize μ (fedDecGamma L μ H)) s ω i ∈ D)
    (hgrad_energy : ∀ t, 1 ≤ t → ∀ i, ∀ x ∈ D,
      ∫ ω, ‖gradEst i x (ξ t i ω)‖ ^ 2 ∂μP ≤ G ^ 2)
    (hlam2 : (expectedMixGram μP (W 1)).secondEigenvalueAbs < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    let η := fedDecStepsize μ (fedDecGamma L μ H)
    ∫ ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (t + 1) ω) - zStar‖ ^ 2 ∂μP ≤
      (1 - μ * η t) *
        ∫ ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar‖ ^ 2 ∂μP +
      (η t) ^ 2 * fedDecB K H n L
        (fedDecAlpha (expectedMixGram μP (W 1)).secondEigenvalueAbs) G
        (fedDecHeterogeneity F zStar zLocalStar) (fedDecAvgSigmaSq σ) := by
  intro η
  have hγ_pos : 0 < fedDecGamma L μ H :=
    zero_lt_one.trans_le (one_le_fedDecGamma L μ hH)
  have hη_nonneg : ∀ s, 1 ≤ s → 0 ≤ η s := fun s _ ↦
    (fedDecStepsize_pos hμ hγ_pos s).le
  have hη_anti : ∀ ⦃s₁ s₂⦄, 1 ≤ s₁ → s₁ ≤ s₂ → η s₂ ≤ η s₁ := fun s₁ s₂ _ hs12 ↦
    fedDecStepsize_antitone hμ hγ_pos hs12
  have hη_step : ∀ s, 1 ≤ s → η s ≤ 2 * η (s + H) := fun s _ ↦
    fedDecStepsize_le_two_mul_add hμ L hH s
  have hηL : η t ≤ 1 / (4 * L) :=
    fedDecStepsize_le_one_div_four_mul hμ hL H ht
  have ht2 : 2 ≤ t + 1 := by omega
  have hmem_next := memLp_fedDec_iterates_of_bounded_var H z₁ hF_smooth hgrad_meas hW_meas hW_ds
    hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_var (t + 1)
  have hAvgZ_L2 := memLp_fedDecAvg_mt hmem_next.1
  have hAvgX_L2 := memLp_fedDecAvg_mt hmem_next.2.1
  have hdiff_int : Integrable (fun ω ↦
      ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (t + 1) ω) -
        fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω)‖ ^ 2) μP :=
    (memLp_two_iff_integrable_sq_norm (hAvgZ_L2.sub hAvgX_L2).aestronglyMeasurable).mp
      (hAvgZ_L2.sub hAvgX_L2)
  have hgapX_int : Integrable (fun ω ↦
      ‖fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω) - zStar‖ ^ 2) μP :=
    (memLp_two_iff_integrable_sq_norm
      (hAvgX_L2.sub (memLp_const zStar)).aestronglyMeasurable).mp
      (hAvgX_L2.sub (memLp_const zStar))
  have horth := integral_inner_fedDecAvg_sub_eq_zero H z₁ zStar hF_smooth hgrad_meas hW_meas
    hW_ds hξ_meas hS_meas hS_unif η h_indep hgrad_pt_L2 hgrad_var ht2
  have hexp_pt : ∀ ω : Ω,
      ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (t + 1) ω) - zStar‖ ^ 2 =
        ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (t + 1) ω) -
            fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω)‖ ^ 2 +
          2 * ⟪fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (t + 1) ω) -
              fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω),
            fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω) - zStar⟫ +
          ‖fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω) - zStar‖ ^ 2 := fun ω ↦ by
    have hsub : fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (t + 1) ω) - zStar =
        (fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (t + 1) ω) -
          fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω)) +
        (fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω) - zStar) := by abel
    rw [hsub, norm_add_sq_real]
  have hpyth : ∫ ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (t + 1) ω) - zStar‖ ^ 2 ∂μP =
      ∫ ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (t + 1) ω) -
        fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω)‖ ^ 2 ∂μP +
      ∫ ω, ‖fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω) - zStar‖ ^ 2 ∂μP := by
    have hadd1 := integral_add (hdiff_int.add (horth.1.const_mul 2)) hgapX_int
    have hadd2 := integral_add hdiff_int (horth.1.const_mul 2)
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp_pt), hadd1, hadd2,
      integral_const_mul, horth.2, mul_zero, add_zero]
  let α := fedDecAlpha (expectedMixGram μP (W 1)).secondEigenvalueAbs
  have hα : 0 ≤ α := fedDecAlpha_nonneg (Matrix.secondEigenvalueAbs_nonneg _) hlam2
  have hsrv_bound : ∫ ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (t + 1) ω) -
        fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω)‖ ^ 2 ∂μP ≤
      (4 / (K : ℝ)) * (η t) ^ 2 * α * (H : ℝ) * G ^ 2 := by
    by_cases hdvd : H ∣ t + 1
    · have hlem3 := difference_averages H hH z₁ hF_smooth hgrad_meas hW_meas hW_ds hW_symm
        hW_iid hξ_meas hS_meas hS_unif η hη_nonneg hη_anti hη_step h_indep hgrad_pt_L2 hgrad_var
        hZ_mem hgrad_energy hlam2 (by omega : 1 ≤ t + 1) hdvd
      have hrev : ∫ ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (t + 1) ω) -
            fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω)‖ ^ 2 ∂μP =
          ∫ ω, ‖fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω) -
            fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (t + 1) ω)‖ ^ 2 ∂μP :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only
          rw [norm_sub_rev])
      have hsq_le : (η (t + 1)) ^ 2 ≤ (η t) ^ 2 :=
        pow_le_pow_left₀ (hη_nonneg (t + 1) (by omega)) (hη_anti ht (Nat.le_succ t)) 2
      have hC_nn : 0 ≤ (4 / (K : ℝ)) * α * (H : ℝ) * G ^ 2 := by positivity
      have hstep_sq := mul_le_mul_of_nonneg_right hsq_le hC_nn
      rw [hrev]
      calc ∫ ω, ‖fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω) -
              fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (t + 1) ω)‖ ^ 2 ∂μP
          ≤ (K : ℝ)⁻¹ * (η (t + 1)) ^ 2 * 4 * α * (H : ℝ) * G ^ 2 := hlem3
        _ = (η (t + 1)) ^ 2 * ((4 / (K : ℝ)) * α * (H : ℝ) * G ^ 2) := by ring
        _ ≤ (η t) ^ 2 * ((4 / (K : ℝ)) * α * (H : ℝ) * G ^ 2) := hstep_sq
        _ = (4 / (K : ℝ)) * (η t) ^ 2 * α * (H : ℝ) * G ^ 2 := by ring
    · have h0 : ∀ ω : Ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (t + 1) ω) -
          fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω)‖ ^ 2 = 0 := fun ω ↦ by
        have hZX : fedDecZ H z₁ gradEst W ξ S η (t + 1) ω =
            fedDecX H z₁ gradEst W ξ S η (t + 1) ω := by
          ext i
          rw [fedDecZ_succ (H := H) z₁ gradEst W ξ S η ht ω, fedDecBroadcast_of_not_dvd _ hdvd]
        rw [hZX, sub_self, norm_zero, zero_pow (by decide)]
      simp_rw [h0]
      rw [integral_zero]
      positivity
  have hlem1 := bound_avg_to_optim H z₁ hL hμ hF_smooth hF_conv hzStar hzLocalStar hgrad_meas
    hW_meas hW_ds hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_unbiased hgrad_var ht
    (hη_nonneg t ht) hηL
  have hlem2 := bound_local_to_avg_z H hH z₁ hF_smooth hgrad_meas hW_meas hW_ds hW_symm hW_iid
    hξ_meas hS_meas η hη_nonneg hη_anti hη_step h_indep hgrad_pt_L2 hgrad_var hZ_mem hgrad_energy
    hlam2 ht
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hlem2_div : (2 / (n : ℝ)) *
        ∫ ω, ∑ i : Fin n, ‖fedDecZ H z₁ gradEst W ξ S η t ω i -
          fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 ∂μP ≤
      8 * (η t) ^ 2 * α * (H : ℝ) * G ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hlem2 (by positivity : 0 ≤ 2 / (n : ℝ))
    refine hm.trans_eq ?_
    change (2 / (n : ℝ)) * ((η t) ^ 2 * 4 * α * (H : ℝ) * (n : ℝ) * G ^ 2) = _
    field_simp [hn0]
    ring
  rw [hpyth, fedDecB_def]
  change _ ≤ (1 - μ * η t) *
      ∫ ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar‖ ^ 2 ∂μP +
    (η t) ^ 2 * ((4 / (K : ℝ) + 8) * α * (H : ℝ) * G ^ 2 +
      6 * L * fedDecHeterogeneity F zStar zLocalStar + fedDecAvgSigmaSq σ / (n : ℝ))
  linarith [hsrv_bound, hlem1, hlem2_div]

/-- Expected squared-distance decay (`\label{eq:final_inequality}`, `4_analysis.tex:126-129`):
both the sharper `max`-form bound and the additive-sum bound hold for all `1 ≤ t`. -/
theorem fedDec_expected_norm_sq_le [IsProbabilityMeasure μP] [NeZero n] [NeZero K]
    (H : ℕ) (hH : 1 ≤ H) (z₁ : EuclideanSpace ℝ (Fin d)) {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    (hF_conv : ∀ i, StrongConvexOn Set.univ μ (F i))
    {zStar : EuclideanSpace ℝ (Fin d)} (hzStar : IsMinOn (fedDecGlobalCost F) Set.univ zStar)
    {zLocalStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hzLocalStar : ∀ i, IsMinOn (F i) Set.univ (zLocalStar i))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    (hW_symm : ∀ t, 1 ≤ t → ∀ ω, (W t ω).IsSymm)
    (hW_iid : ∀ t, 1 ≤ t →
      IdentDistrib (fun ω (i j : Fin n) ↦ W t ω i j) (fun ω (i j : Fin n) ↦ W 1 ω i j) μP μP)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (hS_unif : ∀ t, 2 ≤ t → H ∣ t → ∀ l (i : Fin n), (μP (S t l ⁻¹' {i})).toReal = (n : ℝ)⁻¹)
    (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_unbiased : ∀ t, 1 ≤ t → ∀ i x, ∫ ω, gradEst i x (ξ t i ω) ∂μP = gradient (F i) x)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} {G : ℝ}
    (hZ_mem : ∀ s, 1 ≤ s → ∀ ω i,
      fedDecZ H z₁ gradEst W ξ S (fedDecStepsize μ (fedDecGamma L μ H)) s ω i ∈ D)
    (hgrad_energy : ∀ t, 1 ≤ t → ∀ i, ∀ x ∈ D,
      ∫ ω, ‖gradEst i x (ξ t i ω)‖ ^ 2 ∂μP ≤ G ^ 2)
    (hlam2 : (expectedMixGram μP (W 1)).secondEigenvalueAbs < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    let γ := fedDecGamma L μ H
    let η := fedDecStepsize μ γ
    let α := fedDecAlpha (expectedMixGram μP (W 1)).secondEigenvalueAbs
    let B := fedDecB K H n L α G (fedDecHeterogeneity F zStar zLocalStar) (fedDecAvgSigmaSq σ)
    ∫ ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar‖ ^ 2 ∂μP ≤
      max (4 * B / μ ^ 2) ((γ + 1) * ‖z₁ - zStar‖ ^ 2) / (γ + t) ∧
    ∫ ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar‖ ^ 2 ∂μP ≤
      (1 / (γ + t)) * (4 * B / μ ^ 2 + (γ + 1) * ‖z₁ - zStar‖ ^ 2) := by
  intro γ η α B
  let Δ : ℕ → ℝ := fun s ↦
    ∫ ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η s ω) - zStar‖ ^ 2 ∂μP
  have hγ1 : 1 ≤ γ := one_le_fedDecGamma L μ hH
  have hα : 0 ≤ α := fedDecAlpha_nonneg (Matrix.secondEigenvalueAbs_nonneg _) hlam2
  have hB : 0 ≤ B := fedDecB_nonneg hL.le hα (fedDecHeterogeneity_nonneg hzLocalStar)
    (fedDecAvgSigmaSq_nonneg σ)
  have hΔ1 : Δ 1 = ‖z₁ - zStar‖ ^ 2 := by
    have hpt : ∀ ω : Ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η 1 ω) - zStar‖ ^ 2 =
        ‖z₁ - zStar‖ ^ 2 := fun ω ↦ by
      have hfun : fedDecZ H z₁ gradEst W ξ S η 1 ω = fun _ ↦ z₁ :=
        funext (fedDecZ_one H z₁ gradEst W ξ S η ω)
      rw [hfun, fedDecAvg_const]
    dsimp only [Δ]
    simp_rw [hpt]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hη_eq : ∀ s : ℕ, 1 ≤ s → η s = 2 / (μ * (γ + s)) := fun s _ ↦
    fedDecStepsize_def μ γ s
  have hrec : ∀ s : ℕ, 1 ≤ s → Δ (s + 1) ≤ (1 - μ * η s) * Δ s + (η s) ^ 2 * B := fun s hs ↦
    fedDec_one_step_recurrence H hH z₁ hL hμ hF_smooth hF_conv hzStar hzLocalStar hgrad_meas
      hW_meas hW_ds hW_symm hW_iid hξ_meas hS_meas hS_unif h_indep hgrad_pt_L2 hgrad_unbiased
      hgrad_var hZ_mem hgrad_energy hlam2 hs
  have hsharp := technical_lemma_li hμ hB hγ1 hη_eq hrec t ht
  rw [hΔ1] at hsharp
  refine ⟨hsharp, hsharp.trans ?_⟩
  have hden_pos : 0 < γ + (t : ℝ) := by
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hmax_le : max (4 * B / μ ^ 2) ((γ + 1) * ‖z₁ - zStar‖ ^ 2) ≤
      4 * B / μ ^ 2 + (γ + 1) * ‖z₁ - zStar‖ ^ 2 := by
    refine max_le ?_ ?_
    · have hnn : 0 ≤ (γ + 1) * ‖z₁ - zStar‖ ^ 2 := by positivity
      linarith
    · have hnn : 0 ≤ 4 * B / μ ^ 2 := by positivity
      linarith
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hmax_le hden_pos.le

/-- **Theorem 1** (`\label{theo:convergence_non-iid_partial_participation}`,
`versions/arxiv/4_analysis.tex:5-15`):
under Assumption 1 (`hF_smooth`, `hF_conv`, `hgrad_unbiased`, `hgrad_var`, `hZ_mem`,
`hgrad_energy`), Assumption 2 (`hW_ds`, `hW_symm`, `hW_iid`, `hlam2`), uniform server sampling
with replacement (`hS_unif`), and diminishing stepsize
$\eta_t = \frac{2}{\mu(\gamma + t)}$ with $\gamma = \max\{8(L/\mu) - 1, H\}$, FedDec satisfies
$$\mathbb{E}[f(\overline{\mathbf{z}}^t)] - f(\mathbf{z}^*) \le
  \frac{L}{\gamma + t}\left(\frac{2B}{\mu^2} + \frac{\gamma + 1}{2}\|\mathbf{z}^1 -
  \mathbf{z}^*\|^2\right)$$
for every $t \ge 1$. -/
theorem convergence_non_iid_partial_participation [IsProbabilityMeasure μP] [NeZero n] [NeZero K]
    (H : ℕ) (hH : 1 ≤ H) (z₁ : EuclideanSpace ℝ (Fin d)) {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    (hF_conv : ∀ i, StrongConvexOn Set.univ μ (F i))
    {zStar : EuclideanSpace ℝ (Fin d)} (hzStar : IsMinOn (fedDecGlobalCost F) Set.univ zStar)
    {zLocalStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hzLocalStar : ∀ i, IsMinOn (F i) Set.univ (zLocalStar i))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    (hW_symm : ∀ t, 1 ≤ t → ∀ ω, (W t ω).IsSymm)
    (hW_iid : ∀ t, 1 ≤ t →
      IdentDistrib (fun ω (i j : Fin n) ↦ W t ω i j) (fun ω (i j : Fin n) ↦ W 1 ω i j) μP μP)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (hS_unif : ∀ t, 2 ≤ t → H ∣ t → ∀ l (i : Fin n), (μP (S t l ⁻¹' {i})).toReal = (n : ℝ)⁻¹)
    (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_unbiased : ∀ t, 1 ≤ t → ∀ i x, ∫ ω, gradEst i x (ξ t i ω) ∂μP = gradient (F i) x)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} {G : ℝ}
    (hZ_mem : ∀ s, 1 ≤ s → ∀ ω i,
      fedDecZ H z₁ gradEst W ξ S (fedDecStepsize μ (fedDecGamma L μ H)) s ω i ∈ D)
    (hgrad_energy : ∀ t, 1 ≤ t → ∀ i, ∀ x ∈ D,
      ∫ ω, ‖gradEst i x (ξ t i ω)‖ ^ 2 ∂μP ≤ G ^ 2)
    (hlam2 : (expectedMixGram μP (W 1)).secondEigenvalueAbs < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    let γ := fedDecGamma L μ H
    let η := fedDecStepsize μ γ
    let α := fedDecAlpha (expectedMixGram μP (W 1)).secondEigenvalueAbs
    let B := fedDecB K H n L α G (fedDecHeterogeneity F zStar zLocalStar) (fedDecAvgSigmaSq σ)
    ∫ ω, fedDecGlobalCost F (fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)) ∂μP -
        fedDecGlobalCost F zStar ≤
      (L / (γ + t)) * (2 * B / μ ^ 2 + (γ + 1) / 2 * ‖z₁ - zStar‖ ^ 2) := by
  intro γ η α B
  have hnorm_bound := (fedDec_expected_norm_sq_le H hH z₁ hL hμ hF_smooth hF_conv hzStar
    hzLocalStar hgrad_meas hW_meas hW_ds hW_symm hW_iid hξ_meas hS_meas hS_unif h_indep
    hgrad_pt_L2 hgrad_unbiased hgrad_var hZ_mem hgrad_energy hlam2 ht).2
  have hf_smooth : TauCeti.HasLipschitzGrad L (fedDecGlobalCost F)
      (gradient (fedDecGlobalCost F)) := by
    have heq : fedDecGlobalCost F = fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F i z :=
      funext (fedDecGlobalCost_def F)
    rw [heq]
    exact hasLipschitzGrad_avg_gradient hF_smooth
  have hgrad0 : gradient (fedDecGlobalCost F) zStar = 0 :=
    hf_smooth.grad_eq_zero_of_isMin hzStar
  have hpt : ∀ ω : Ω,
      fedDecGlobalCost F (fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)) -
        fedDecGlobalCost F zStar ≤
      (L / 2) * ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar‖ ^ 2 := fun ω ↦ by
    have hub := hf_smooth.apply_le_add_inner_add_div_norm_sq zStar
      (fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω))
    rw [hgrad0, inner_zero_left, add_zero] at hub
    linarith
  have hf_int := integrable_fedDecGlobalCost_avg H z₁ hF_smooth hgrad_meas hW_meas hW_ds hξ_meas
    hS_meas η h_indep hgrad_pt_L2 hgrad_var t
  have hmem := memLp_fedDec_iterates_of_bounded_var H z₁ hF_smooth hgrad_meas hW_meas hW_ds
    hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_var t
  have hAvgZ_L2 := memLp_fedDecAvg_mt hmem.1
  have hgap_int : Integrable (fun ω ↦
      ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar‖ ^ 2) μP :=
    (memLp_two_iff_integrable_sq_norm
      (hAvgZ_L2.sub (memLp_const zStar)).aestronglyMeasurable).mp
      (hAvgZ_L2.sub (memLp_const zStar))
  have hcost_le : ∫ ω, fedDecGlobalCost F (fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)) ∂μP -
        fedDecGlobalCost F zStar ≤
      (L / 2) * ∫ ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar‖ ^ 2 ∂μP := by
    have hsub := integral_sub hf_int (integrable_const (fedDecGlobalCost F zStar))
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hsub
    rw [← hsub]
    calc ∫ ω, (fedDecGlobalCost F (fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)) -
            fedDecGlobalCost F zStar) ∂μP
        ≤ ∫ ω, (L / 2) * ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar‖ ^ 2 ∂μP :=
          integral_mono (hf_int.sub (integrable_const _)) (hgap_int.const_mul (L / 2)) hpt
      _ = (L / 2) * ∫ ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar‖ ^ 2 ∂μP :=
          integral_const_mul _ _
  have hmul := mul_le_mul_of_nonneg_left hnorm_bound (by positivity : 0 ≤ L / 2)
  have hγt_ne : fedDecGamma L μ H + (t : ℝ) ≠ 0 := by
    have h1 := one_le_fedDecGamma L μ hH
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  refine hcost_le.trans (hmul.trans_eq ?_)
  change (L / 2) * ((1 / (fedDecGamma L μ H + ↑t)) *
      (4 * B / μ ^ 2 + (fedDecGamma L μ H + 1) * ‖z₁ - zStar‖ ^ 2)) =
    (L / (fedDecGamma L μ H + ↑t)) *
      (2 * B / μ ^ 2 + (fedDecGamma L μ H + 1) / 2 * ‖z₁ - zStar‖ ^ 2)
  field_simp [hγt_ne, hμ.ne']
  ring

/-- Synchronization-round specialization (`3_model_and_algorithm.tex:64`): when `t = 1` or
`(2 ≤ t ∧ H ∣ t)`, every agent holds the broadcasted iterate `zᵢᵗ = z̄ᵗ`, so
`𝔼[f(zᵢᵗ)] - f(z*)` obeys the exact Theorem 1 rate bound. -/
theorem convergence_non_iid_partial_participation_at_sync [IsProbabilityMeasure μP] [NeZero n]
    [NeZero K] (H : ℕ) (hH : 1 ≤ H) (z₁ : EuclideanSpace ℝ (Fin d)) {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ)
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    (hF_conv : ∀ i, StrongConvexOn Set.univ μ (F i))
    {zStar : EuclideanSpace ℝ (Fin d)} (hzStar : IsMinOn (fedDecGlobalCost F) Set.univ zStar)
    {zLocalStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hzLocalStar : ∀ i, IsMinOn (F i) Set.univ (zLocalStar i))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    (hW_symm : ∀ t, 1 ≤ t → ∀ ω, (W t ω).IsSymm)
    (hW_iid : ∀ t, 1 ≤ t →
      IdentDistrib (fun ω (i j : Fin n) ↦ W t ω i j) (fun ω (i j : Fin n) ↦ W 1 ω i j) μP μP)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (hS_unif : ∀ t, 2 ≤ t → H ∣ t → ∀ l (i : Fin n), (μP (S t l ⁻¹' {i})).toReal = (n : ℝ)⁻¹)
    (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_unbiased : ∀ t, 1 ≤ t → ∀ i x, ∫ ω, gradEst i x (ξ t i ω) ∂μP = gradient (F i) x)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} {G : ℝ}
    (hZ_mem : ∀ s, 1 ≤ s → ∀ ω i,
      fedDecZ H z₁ gradEst W ξ S (fedDecStepsize μ (fedDecGamma L μ H)) s ω i ∈ D)
    (hgrad_energy : ∀ t, 1 ≤ t → ∀ i, ∀ x ∈ D,
      ∫ ω, ‖gradEst i x (ξ t i ω)‖ ^ 2 ∂μP ≤ G ^ 2)
    (hlam2 : (expectedMixGram μP (W 1)).secondEigenvalueAbs < 1)
    {t : ℕ} (ht : t = 1 ∨ (2 ≤ t ∧ H ∣ t)) (i : Fin n) :
    let γ := fedDecGamma L μ H
    let η := fedDecStepsize μ γ
    let α := fedDecAlpha (expectedMixGram μP (W 1)).secondEigenvalueAbs
    let B := fedDecB K H n L α G (fedDecHeterogeneity F zStar zLocalStar) (fedDecAvgSigmaSq σ)
    ∫ ω, fedDecGlobalCost F (fedDecZ H z₁ gradEst W ξ S η t ω i) ∂μP -
        fedDecGlobalCost F zStar ≤
      (L / (γ + t)) * (2 * B / μ ^ 2 + (γ + 1) / 2 * ‖z₁ - zStar‖ ^ 2) := by
  intro γ η α B
  have ht1 : 1 ≤ t := by rcases ht with rfl | ⟨ht2, _⟩ <;> omega
  have heq : ∫ ω, fedDecGlobalCost F (fedDecZ H z₁ gradEst W ξ S η t ω i) ∂μP =
      ∫ ω, fedDecGlobalCost F (fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)) ∂μP :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [fedDecZ_eq_fedDecAvg H z₁ gradEst W ξ S η ht ω i])
  rw [heq]
  exact convergence_non_iid_partial_participation H hH z₁ hL hμ hF_smooth hF_conv hzStar
    hzLocalStar hgrad_meas hW_meas hW_ds hW_symm hW_iid hξ_meas hS_meas hS_unif h_indep
    hgrad_pt_L2 hgrad_unbiased hgrad_var hZ_mem hgrad_energy hlam2 ht1

/-- Fixed-mixing-matrix specialization (`4_analysis.tex:20`): when all peer-to-peer links are
deterministically active (`W t ω = W_fixed` for a symmetric doubly-stochastic matrix `W_fixed` with
`W_fixed.secondEigenvalueAbs < 1`), $|\widehat{\lambda}_2| = |\lambda_2(W_{\mathrm{fixed}})|^2$ and
FedDec converges with $\alpha = |\lambda_2|^2 / (1 - |\lambda_2|^2)$. -/
theorem convergence_fixed_mixing_matrix [IsProbabilityMeasure μP] [NeZero n] [NeZero K]
    (H : ℕ) (hH : 1 ≤ H) (z₁ : EuclideanSpace ℝ (Fin d)) {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    (hF_conv : ∀ i, StrongConvexOn Set.univ μ (F i))
    {zStar : EuclideanSpace ℝ (Fin d)} (hzStar : IsMinOn (fedDecGlobalCost F) Set.univ zStar)
    {zLocalStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hzLocalStar : ∀ i, IsMinOn (F i) Set.univ (zLocalStar i))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W_fixed : Matrix (Fin n) (Fin n) ℝ}
    (hWf_ds : W_fixed ∈ doublyStochastic ℝ (Fin n))
    (hWf_symm : W_fixed.IsSymm)
    (hWf_lam2 : W_fixed.secondEigenvalueAbs < 1)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (hS_unif : ∀ t, 2 ≤ t → H ∣ t → ∀ l (i : Fin n), (μP (S t l ⁻¹' {i})).toReal = (n : ℝ)⁻¹)
    (h_indep : iIndepFun (fedDecRandFamily (fun _ _ ↦ W_fixed) ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_unbiased : ∀ t, 1 ≤ t → ∀ i x, ∫ ω, gradEst i x (ξ t i ω) ∂μP = gradient (F i) x)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} {G : ℝ}
    (hZ_mem : ∀ s, 1 ≤ s → ∀ ω i,
      fedDecZ H z₁ gradEst (fun _ _ ↦ W_fixed) ξ S
        (fedDecStepsize μ (fedDecGamma L μ H)) s ω i ∈ D)
    (hgrad_energy : ∀ t, 1 ≤ t → ∀ i, ∀ x ∈ D,
      ∫ ω, ‖gradEst i x (ξ t i ω)‖ ^ 2 ∂μP ≤ G ^ 2)
    {t : ℕ} (ht : 1 ≤ t) :
    let γ := fedDecGamma L μ H
    let η := fedDecStepsize μ γ
    let α := fedDecAlpha (W_fixed.secondEigenvalueAbs ^ 2)
    let B := fedDecB K H n L α G (fedDecHeterogeneity F zStar zLocalStar) (fedDecAvgSigmaSq σ)
    ∫ ω, fedDecGlobalCost F
        (fedDecAvg n (fedDecZ H z₁ gradEst (fun _ _ ↦ W_fixed) ξ S η t ω)) ∂μP -
      fedDecGlobalCost F zStar ≤
      (L / (γ + t)) * (2 * B / μ ^ 2 + (γ + 1) / 2 * ‖z₁ - zStar‖ ^ 2) := by
  intro γ η α B
  have hgram : expectedMixGram μP (fun _ : Ω ↦ W_fixed) = W_fixed * W_fixedᵀ := by
    ext i j
    rw [expectedMixGram_apply, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hlam_sq : (expectedMixGram μP (fun _ : Ω ↦ W_fixed)).secondEigenvalueAbs =
      W_fixed.secondEigenvalueAbs ^ 2 := by
    rw [hgram]
    exact secondEigenvalueAbs_mul_transpose_self hWf_symm
      (one_vecMul_of_mem_doublyStochastic hWf_ds)
  have hlam2 : (expectedMixGram μP (fun _ : Ω ↦ W_fixed)).secondEigenvalueAbs < 1 := by
    rw [hlam_sq]
    nlinarith [Matrix.secondEigenvalueAbs_nonneg W_fixed]
  have hW_const_meas : Measurable (fun _ : Ω ↦ fun (i j : Fin n) ↦ W_fixed i j) :=
    measurable_const
  have hW_iid : ∀ s : ℕ, 1 ≤ s →
      IdentDistrib (fun (_ : Ω) (i j : Fin n) ↦ W_fixed i j)
        (fun (_ : Ω) (i j : Fin n) ↦ W_fixed i j) μP μP :=
    fun _ _ ↦ IdentDistrib.refl hW_const_meas.aemeasurable
  have hmain : ∫ ω, fedDecGlobalCost F
        (fedDecAvg n (fedDecZ H z₁ gradEst (fun _ _ ↦ W_fixed) ξ S η t ω)) ∂μP -
      fedDecGlobalCost F zStar ≤
      (L / (γ + t)) *
        (2 * fedDecB K H n L
            (fedDecAlpha (expectedMixGram μP (fun _ : Ω ↦ W_fixed)).secondEigenvalueAbs) G
            (fedDecHeterogeneity F zStar zLocalStar) (fedDecAvgSigmaSq σ) / μ ^ 2 +
          (γ + 1) / 2 * ‖z₁ - zStar‖ ^ 2) :=
    convergence_non_iid_partial_participation (W := fun _ _ ↦ W_fixed) H hH z₁ hL hμ hF_smooth
      hF_conv hzStar hzLocalStar hgrad_meas (fun _ _ _ ↦ measurable_const) (fun _ _ _ ↦ hWf_ds)
      (fun _ _ _ ↦ hWf_symm) hW_iid hξ_meas hS_meas hS_unif h_indep hgrad_pt_L2 hgrad_unbiased
      hgrad_var hZ_mem hgrad_energy hlam2 ht
  rwa [hlam_sq] at hmain

end MainConvergence

/-! ### Joint Non-Vacuity on the Heterogeneous Noisy Random-Outage Quadratic System -/

section JointNonVacuity

/-- Joint non-vacuity and concrete instantiation of `convergence_non_iid_partial_participation` on
the explicit multi-agent (`n = 3, d = 2, K = 2, H = 2`) heterogeneous stochastic quadratic system
with random peer-to-peer link outages (`0 < |\widehat{\lambda}_2| = 5/8 < 1`), strictly positive
heterogeneity (`\Gamma = 4/9 > 0`), and strictly positive local gradient variance
(`\overline{\sigma}^2 = 1/4 > 0`). -/
theorem quad_convergence_non_iid_partial_participation {t : ℕ} (ht : 1 ≤ t) :
    let γ := fedDecGamma 1 1 2
    let η := fedDecStepsize 1 γ
    let α := fedDecAlpha (5 / 8 : ℝ)
    let B := fedDecB 2 2 3 1 α (9 / 2)
      (fedDecHeterogeneity quadLocalCost quadGlobalMin quadCenter) (fedDecAvgSigmaSq quadSigma)
    0 < fedDecHeterogeneity quadLocalCost quadGlobalMin quadCenter ∧
    0 < fedDecAvgSigmaSq quadSigma ∧
    (expectedMixGram quadProbMeasure (quadMixSeq 1)).secondEigenvalueAbs = 5 / 8 ∧
    (∃ ω₁ ω₂ : QuadSampleSpace, quadMixSeq 1 ω₁ ≠ quadMixSeq 1 ω₂) ∧
    ∫ ω, fedDecGlobalCost quadLocalCost
        (fedDecAvg 3 (fedDecZ 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq η t ω))
        ∂quadProbMeasure -
      fedDecGlobalCost quadLocalCost quadGlobalMin ≤
      (1 / (γ + t)) * (2 * B / 1 ^ 2 + (γ + 1) / 2 * ‖(0 : EuclideanSpace ℝ (Fin 2)) -
        quadGlobalMin‖ ^ 2) := by
  intro γ η α B
  refine ⟨quadHeterogeneity_pos, quadAvgSigmaSq_pos, quadExpectedMixGram_secondEigenvalueAbs,
    quadMixSeq_exists_ne 1, ?_⟩
  have hmain : ∫ ω, fedDecGlobalCost quadLocalCost
        (fedDecAvg 3 (fedDecZ 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq η t ω))
        ∂quadProbMeasure -
      fedDecGlobalCost quadLocalCost quadGlobalMin ≤
      ((1 : ℝ) / (γ + t)) *
        (2 * fedDecB 2 2 3 1
            (fedDecAlpha (expectedMixGram quadProbMeasure (quadMixSeq 1)).secondEigenvalueAbs)
            (9 / 2) (fedDecHeterogeneity quadLocalCost quadGlobalMin quadCenter)
            (fedDecAvgSigmaSq quadSigma) / 1 ^ 2 +
          (γ + 1) / 2 * ‖(0 : EuclideanSpace ℝ (Fin 2)) - quadGlobalMin‖ ^ 2) :=
    convergence_non_iid_partial_participation (μP := quadProbMeasure) (d := 2)
      (n := 3) (K := 2) 2 (by decide) 0 zero_lt_one zero_lt_one quadLocalCost_hasLipschitzGrad
      quadLocalCost_strongConvexOn quadGlobalMin_isMinOn quadCenter_isMinOn quadGradEst_measurable
      quadMixSeq_measurable (fun s _ ω ↦ quadMixSeq_mem_doublyStochastic s ω)
      (fun s _ ω ↦ quadMixSeq_isSymm s ω) (fun s _ ↦ quadMixSeq_identDistrib s)
      quadBatchSeq_measurable quadServerSeq_measurable (fun s _ _ l i ↦ quadServerSeq_unif s l i)
      quadRandFamily_iIndepFun (fun s _ i x ↦ quadGradEst_memLp s i x)
      (fun s _ i x ↦ quadGradEst_unbiased s i x) (fun s _ i x ↦ quadGradEst_variance_le s i x)
      (D := quadDomain) (G := 9 / 2) (fun s _ ω i ↦ quadIterates_mem_domain s ω i)
      (fun s _ i _x hx ↦ quadGradEst_energy_le s i hx)
      quadExpectedMixGram_secondEigenvalueAbs_lt_one ht
  rwa [quadExpectedMixGram_secondEigenvalueAbs] at hmain

end JointNonVacuity

end Papers.arxiv_2306_06715
