module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haitong Liu, Qiang Li, Hoi-To Wai,
   "Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data",
   arXiv:2310.05792, https://arxiv.org/abs/2310.05792. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05792.Setup
public import Papers.arxiv_2310_05792.AuxiliaryLemmas
public import Papers.arxiv_2310_05792.RateBounds
public import Papers.arxiv_2310_05792.InnerEpoch
public import Papers.arxiv_2310_05792.Algorithm

import Papers.arxiv_2310_05792.ProbTVBounds
import PaperLib.Probability.Coupling.DoeblinMinorization
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Genuine-Carrier Counterexamples for Unstated Hypotheses and Index Conventions

This module constructs concrete Markovian performative prediction models `(ℓ, D, T)` on
`EuclideanSpace ℝ (Fin 1)` and genuine sample spaces (`ℝ`, `ℕ`, and `Bool`) witnessing the
sharpness of the repaired hypotheses and index ranges in Haitong Liu, Qiang Li, and Hoi-To Wai,
*Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data*
(`arXiv:2310.05792v1`), all proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2310_05792.counterexample_decomposition_k_from_one`: refutes the `k = 1..t`
  summation range on the right-hand side of the four-term decomposition (`proof_outline.tex`,
  Lemma 4.1).
* `Papers.arxiv_2310_05792.counterexample_lemma42_missing_smoothness`: refutes the `I₃(t)`
  upper bound in Lemma 4.2 (`proof_outline.tex`, lines 89–115) when performative-risk smoothness
  (`IsSmoothPerfRisk`, Assumption 3.1) is omitted.
* `Papers.arxiv_2310_05792.counterexample_lemmaC4_large_beta`: refutes the `I₄(t)` upper bound
  in Lemma C.4 (`appendix.tex`, lines 286–320) when `2 * β - α > 1`.
* `Papers.arxiv_2310_05792.counterexample_corollary31_missing_t0`: refutes the finite-horizon
  stationarity bound in Corollary 3.1 (`main_results.tex`, lines 68–73) when the asymptotic
  threshold condition `T ≥ t₀` from Theorem 3.1 is omitted.
* `Papers.arxiv_2310_05792.lemmaC2_eq226_empty_at_lam_zero`: shows that the threshold set in
  `appendix.tex` eq. (226) is empty when `lam = 0` and `M > 0`.
* `Papers.arxiv_2310_05792.counterexample_lemmaC2_missing_lipschitzLoss`: refutes Lemma C.2
  (`appendix.tex`) for every threshold pair `(t₁, t₂)` under
  Assumptions 3.1–3.5 alone when `0 < lam < 1` and `0 < ρ < 1` without `HasLipschitzLoss`.
* `Papers.arxiv_2310_05792.counterexample_thm1_missing_lipschitzLoss`: refutes Theorem 3.1
  (`main_results.tex`) for every threshold `t₀` under Assumptions 3.1–3.5 alone
  when `0 < lam < 1` and `0 < ρ < 1` without `HasLipschitzLoss`.

## Source correspondence

Read against `arXiv:2310.05792v1`:

* `proof_outline.tex`, `\label{lem:decomposition}` (Lemma 4.1, lines 10–24):
  `counterexample_decomposition_k_from_one`.
* `proof_outline.tex`, `\label{lem:bound_four_terms}` (Lemma 4.2, lines 89–115):
  `counterexample_lemma42_missing_smoothness`.
* `appendix.tex`, `\label{lem:bound_term_4}` (Lemma C.4, lines 286–320):
  `counterexample_lemmaC4_large_beta`.
* `main_results.tex`, Corollary 3.1 (lines 68–73):
  `counterexample_corollary31_missing_t0`.
* `appendix.tex`, `\label{lem:bound_term_2}` (Lemma C.2, lines 105–232) and `\eqref{eq:const-t2}`,
  together with `main_results.tex`, `\label{thm1}` (Theorem 3.1, lines 45–66):
  `lemmaC2_eq226_empty_at_lam_zero`, `counterexample_lemmaC2_missing_lipschitzLoss`,
  `counterexample_thm1_missing_lipschitzLoss`.

## Formalization notes

Documents the compiled-statement discrepancies recorded in `Papers/arxiv_2310_05792/README.md`
(`## Formalization Notes`) via genuine-carrier counterexamples satisfying all stated standing
and local hypotheses of the corresponding unguarded claims.
-/

public section

noncomputable section

open Filter Finset Function InnerProductSpace MeasureTheory Metric Module NonsmoothOptimization
  Preorder ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05792

/-! ### 1. One-Dimensional Euclidean, Constant-Kernel, and Sinusoidal Risk Helpers -/

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  have hsq : ‖x‖ ^ 2 = |x.ofLp 0| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg _)).mp hsq

private lemma fin1_eq_single (x : EuclideanSpace ℝ (Fin 1)) :
    x = (x.ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  fin_cases i
  simp

private lemma sphere_fin1_ofLp_eq_one_or_neg_one
    (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    (u : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 1 ∨
      (u : EuclideanSpace ℝ (Fin 1)).ofLp 0 = -1 := by
  have h1 : |(u : EuclideanSpace ℝ (Fin 1)).ofLp 0| = 1 := by
    rw [← norm_fin1_eq_abs]
    exact norm_eq_of_mem_sphere u
  exact abs_eq zero_le_one |>.mp h1

private lemma hasGradientAt_perfRisk_sin {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin 1) → Z → ℝ} {D : EuclideanSpace ℝ (Fin 1) → Measure Z}
    {a b : ℝ} (hperf : ∀ θ, perfRisk ℓ D θ = a * Real.sin (b * θ.ofLp 0))
    (θ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (perfRisk ℓ D)
      ((a * b * Real.cos (b * θ.ofLp 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) θ := by
  let L0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd_lin : HasDerivAt (fun t : ℝ ↦ b * t) b (L0 θ) := by
    simpa using (hasDerivAt_id (L0 θ)).const_mul b
  have hd1 : HasDerivAt (fun t : ℝ ↦ a * Real.sin (b * t))
      (a * b * Real.cos (b * θ.ofLp 0)) (L0 θ) := by
    refine (((Real.hasDerivAt_sin (b * L0 θ)).comp (L0 θ) hd_lin).const_mul a).congr_deriv ?_
    dsimp [L0]
    ring
  have hf : HasFDerivAt (perfRisk ℓ D)
      ((a * b * Real.cos (b * θ.ofLp 0)) • L0) θ :=
    (hd1.comp_hasFDerivAt θ L0.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hperf)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [L0, toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma isSmoothPerfRisk_of_perfRisk_sin {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin 1) → Z → ℝ} {D : EuclideanSpace ℝ (Fin 1) → Measure Z}
    {a b L : ℝ} (hL : 0 < L) (hb : 0 ≤ b) (hab : |a| * b ^ 2 ≤ L)
    (hperf : ∀ θ, perfRisk ℓ D θ = a * Real.sin (b * θ.ofLp 0)) :
    IsSmoothPerfRisk ℓ D L := by
  rw [isSmoothPerfRisk_iff]
  refine ⟨hL, fun θ ↦ (hasGradientAt_perfRisk_sin hperf θ).differentiableAt, fun v₁ v₂ ↦ ?_⟩
  rw [(hasGradientAt_perfRisk_sin hperf v₁).gradient,
    (hasGradientAt_perfRisk_sin hperf v₂).gradient, ← sub_smul, norm_smul, Real.norm_eq_abs,
    show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 by simp, mul_one,
    show a * b * Real.cos (b * v₁.ofLp 0) - a * b * Real.cos (b * v₂.ofLp 0) =
      (a * b) * (Real.cos (b * v₁.ofLp 0) - Real.cos (b * v₂.ofLp 0)) by ring,
    abs_mul, abs_mul, abs_of_nonneg hb]
  have hcos : |Real.cos (b * v₁.ofLp 0) - Real.cos (b * v₂.ofLp 0)| ≤ b * ‖v₁ - v₂‖ := by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [show b * v₁.ofLp 0 - b * v₂.ofLp 0 = b * (v₁ - v₂).ofLp 0 by simp [ mul_sub ],
      abs_mul, abs_of_nonneg hb, ← norm_fin1_eq_abs]
  calc
    |a| * b * |Real.cos (b * v₁.ofLp 0) - Real.cos (b * v₂.ofLp 0)|
        ≤ |a| * b * (b * ‖v₁ - v₂‖) :=
          mul_le_mul_of_nonneg_left hcos (mul_nonneg (abs_nonneg a) hb)
    _ = (|a| * b ^ 2) * ‖v₁ - v₂‖ := by ring
    _ ≤ L * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_right hab (norm_nonneg _)

private lemma hasLipschitzDistMap_const {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) {L₁ : ℝ} (hL₁ : 0 < L₁) :
    HasLipschitzDistMap (fun _ : EuclideanSpace ℝ (Fin d) ↦ μ) L₁ := by
  rw [hasLipschitzDistMap_iff]
  refine ⟨hL₁, fun θ₁ θ₂ ↦ ?_⟩
  rw [probTvDist_self]
  exact mul_nonneg hL₁.le (norm_nonneg _)

private lemma hasSmoothKernel_const {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (κ : Kernel Z Z) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) :
    HasSmoothKernel (fun _ : EuclideanSpace ℝ (Fin d) ↦ κ) L₂ := by
  rw [hasSmoothKernel_iff]
  refine ⟨hL₂, fun θ₁ θ₂ z ↦ ?_⟩
  rw [probTvDist_self]
  exact mul_nonneg hL₂ (norm_nonneg _)

private lemma kernel_const_pow_succ {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (k : ℕ) (z : Z) :
    ((Kernel.const Z μ) ^ (k + 1)) z = μ := by
  induction k with
  | zero => simp [pow_one]
  | succ k ih =>
    rw [pow_succ']
    change ((Kernel.const Z μ ∘ₖ (Kernel.const Z μ ^ (k + 1))) z) = μ
    rw [Kernel.comp_apply, ih]
    simp

private lemma hasGeometricMixing_const_kernel {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] :
    HasGeometricMixing (fun _ : EuclideanSpace ℝ (Fin d) ↦ Kernel.const Z μ)
      (fun _ ↦ μ) 0 1 := by
  rw [hasGeometricMixing_iff]
  refine ⟨le_rfl, zero_lt_one, zero_le_one, fun _ ↦ ?_, fun _ k z ↦ ?_⟩
  · simp [Kernel.Invariant]
  · cases k with
    | zero =>
      rw [pow_zero, Kernel.one_def, Kernel.id_apply, pow_zero, mul_one]
      exact probTvDist_le_one _ _
    | succ k =>
      rw [kernel_const_pow_succ μ k z, probTvDist_self]
      positivity

private lemma map_eval_zero_dfoTrajectoryMeasure {d : ℕ} [NeZero d]
    {Z : Type*} [MeasurableSpace Z]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) :
    (dfoTrajectoryMeasure hT ℓ hℓ δ η lam τ θ₀ z₀).map (fun ω ↦ ω 0) =
      Measure.dirac (θ₀, z₀) := by
  rw [dfoTrajectoryMeasure_def, Kernel.trajMeasure]
  let e := MeasurableEquiv.piUnique fun i : Finset.Iic 0 ↦ OuterX d Z i
  have heval : (fun ω : Π n, OuterX d Z n ↦ ω 0) = e ∘ frestrictLe 0 := rfl
  rw [heval, ← Measure.map_map e.measurable (measurable_frestrictLe 0),
    Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_map e.measurable e.symm.measurable]
  simp

private lemma ae_eval_zero_dfoTrajectoryMeasure {d : ℕ} [NeZero d]
    {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) :
    ∀ᵐ ω ∂(dfoTrajectoryMeasure hT ℓ hℓ δ η lam τ θ₀ z₀), ω 0 = (θ₀, z₀) := by
  rw [ae_iff]
  have hsing : MeasurableSet ({(θ₀, z₀)}ᶜ : Set (EuclideanSpace ℝ (Fin d) × Z)) :=
    (measurableSet_singleton (θ₀, z₀)).compl
  have hmap := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin d) × Z) ↦ ν {(θ₀, z₀)}ᶜ)
    (map_eval_zero_dfoTrajectoryMeasure hT ℓ hℓ δ η lam τ θ₀ z₀)
  rw [Measure.map_apply (measurable_pi_apply 0) hsing,
    Measure.dirac_apply' (θ₀, z₀) hsing] at hmap
  simpa [Set.preimage, Set.indicator_of_notMem] using hmap

private lemma dfoTrajectoryMeasure_eq_ofLaw {d : ℕ} [NeZero d] {Z : Type*} [MeasurableSpace Z]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) :
    dfoTrajectoryMeasure hT ℓ hℓ δ η lam τ θ₀ z₀ =
      dfoTrajectoryMeasureOfLaw (Measure.dirac (θ₀, z₀)) hT ℓ hℓ δ η lam τ := by
  rw [dfoTrajectoryMeasure_def, dfoTrajectoryMeasureOfLaw_def]

/-! ### 2. Counterexamples for Decomposition Lower Index, Smoothness, and Variance Exponent -/

/-- **Counterexample to starting the four-term decomposition sum at `k = 1`**: on dimension `d = 1`
and sample space `ℝ`, there exists a model `(ℓ, D, T)` satisfying all standing smoothness,
boundedness, distribution-Lipschitz, geometric-mixing, kernel-smoothness, and loss-Lipschitz
assumptions together with positive step sizes `η`, positive query radii `δ`, `0 ≤ lam < 1`,
epoch lengths `τ k ≥ 1`, and horizon `t ≥ 1` such that `gradNormSqSum` strictly exceeds the sum of
the four right-hand-side terms indexed over `k ∈ Finset.Icc 1 t` (omitting `k = 0`). -/
theorem counterexample_decomposition_k_from_one :
    ∃ (ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (D : EuclideanSpace ℝ (Fin 1) → Measure ℝ)
      (T : EuclideanSpace ℝ (Fin 1) → Kernel ℝ ℝ)
      (L G L₁ ρ M L₂ L₀ : ℝ) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ)
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (z₀ : ℝ)
      (_ : ∀ θ, IsProbabilityMeasure (D θ))
      (_ : ∀ θ, IsMarkovKernel (T θ))
      (hG : HasBoundedLoss ℓ G)
      (hT : HasSmoothKernel T L₂),
      IsSmoothPerfRisk ℓ D L ∧
      HasLipschitzDistMap D L₁ ∧
      HasGeometricMixing T D ρ M ∧
      HasLipschitzLoss ℓ L₀ ∧
      (∀ k, 0 < δ k) ∧ (∀ k, 0 < η k) ∧ 0 ≤ lam ∧ lam < 1 ∧ (∀ k, 1 ≤ τ k) ∧ 1 ≤ t ∧
      let P := dfoTrajectoryMeasure hT ℓ hG.measurable_uncurry δ η lam τ θ₀ z₀
      (∑ k ∈ Finset.Icc 1 t, ((1 - lam) / η k) *
          ((∫ ω, perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω) ∂P) -
            (∫ ω, perfRisk ℓ D (dfoTheta ℓ δ η lam τ (k + 1) ω) ∂P))) +
        (-∑ k ∈ Finset.Icc 1 t, ∫ ω, ⟪gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω),
          (1 - lam) • ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) • (dfoGradEst ℓ δ η lam τ k m ω -
            ∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
              (dfoDir k ω : EuclideanSpace ℝ (Fin 1)) z
              ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin 1)))))⟫
          ∂P) +
        (-∑ k ∈ Finset.Icc 1 t, ∫ ω, ⟪gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω),
          (1 - lam) • (∑ m ∈ Finset.Icc 1 (τ k),
            lam ^ (τ k - m) • gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)) -
            gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)⟫ ∂P) +
        ((L * (1 - lam) / 2) *
          ∑ k ∈ Finset.Icc 1 t, η k * ∫ ω, ‖dfoEpochSum ℓ δ η lam τ k ω‖ ^ 2 ∂P) <
        gradNormSqSum P ℓ D δ η lam τ t := by
  let ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun θ _ ↦ Real.sin (θ.ofLp 0)
  let D : EuclideanSpace ℝ (Fin 1) → Measure ℝ := fun _ ↦ Measure.dirac 0
  let T : EuclideanSpace ℝ (Fin 1) → Kernel ℝ ℝ := fun _ ↦ Kernel.const ℝ (Measure.dirac 0)
  let δ : ℕ → ℝ := fun _ ↦ Real.pi
  let η : ℕ → ℝ := fun _ ↦ 1
  let τ : ℕ → ℕ := fun _ ↦ 1
  have hprob : ∀ θ, IsProbabilityMeasure (D θ) := fun _ ↦ inferInstance
  have hMk : ∀ θ, IsMarkovKernel (T θ) := fun _ ↦ inferInstance
  have hperf (θ : EuclideanSpace ℝ (Fin 1)) : perfRisk ℓ D θ = 1 * Real.sin (1 * θ.ofLp 0) := by
    simp [perfRisk_def, ℓ, D]
  have hSmooth : IsSmoothPerfRisk ℓ D 1 :=
    isSmoothPerfRisk_of_perfRisk_sin zero_lt_one zero_le_one (by norm_num) hperf
  have hBdd : HasBoundedLoss ℓ 1 := by
    refine HasBoundedLoss.of_continuous zero_lt_one (fun _ ↦ ?_) (fun _ ↦ measurable_const)
      fun θ _ ↦ Real.abs_sin_le_one _
    exact Real.continuous_sin.comp (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hDist : HasLipschitzDistMap D 1 := hasLipschitzDistMap_const _ zero_lt_one
  have hMix : HasGeometricMixing T D 0 1 := hasGeometricMixing_const_kernel _
  have hSmoothK : HasSmoothKernel T 0 := hasSmoothKernel_const _ le_rfl
  have hLipLoss : HasLipschitzLoss ℓ 1 := by
    rw [hasLipschitzLoss_iff]
    refine ⟨zero_lt_one, fun v₁ v₂ _ ↦ ?_⟩
    simpa [ℓ, norm_fin1_eq_abs] using Real.abs_sin_sub_sin_le (v₁.ofLp 0) (v₂.ofLp 0)
  have honePt_zero (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (z : ℝ) :
      onePointGradEst ℓ Real.pi 0 (u : EuclideanSpace ℝ (Fin 1)) z = 0 := by
    have hsin : Real.sin (((0 : EuclideanSpace ℝ (Fin 1)) +
        Real.pi • (u : EuclideanSpace ℝ (Fin 1))).ofLp 0) = 0 := by
      rcases sphere_fin1_ofLp_eq_one_or_neg_one u with hu | hu
      · have harg : ((0 : EuclideanSpace ℝ (Fin 1)) +
            Real.pi • (u : EuclideanSpace ℝ (Fin 1))).ofLp 0 = Real.pi := by simp [hu]
        rw [harg, Real.sin_pi]
      · have harg : ((0 : EuclideanSpace ℝ (Fin 1)) +
            Real.pi • (u : EuclideanSpace ℝ (Fin 1))).ofLp 0 = -Real.pi := by simp [hu]
        rw [harg, Real.sin_neg, Real.sin_pi, neg_zero]
    rw [onePointGradEst_def]
    dsimp only [ℓ]
    rw [hsin, zero_smul, smul_zero]
  have hsm_grad_zero : gradient (smoothedPerfRisk ℓ D Real.pi) 0 = 0 := by
    rw [← expected_onePointGradEst_eq_gradient_smoothedPerfRisk_of_hasBoundedLoss
      Real.pi_pos hSmooth.continuous hBdd 0]
    simp [honePt_zero]
  have hgrad0 : gradient (perfRisk ℓ D) 0 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    simpa using (hasGradientAt_perfRisk_sin hperf 0).gradient
  refine ⟨ℓ, D, T, 1, 1, 1, 0, 1, 0, 1, δ, η, 0, τ, 1, 0, 0, hprob, hMk, hBdd, hSmoothK,
    hSmooth, hDist, hMix, hLipLoss, fun _ ↦ Real.pi_pos, fun _ ↦ zero_lt_one, le_rfl,
    zero_lt_one, fun _ ↦ le_rfl, le_rfl, ?_⟩
  intro P
  have hae0 : ∀ᵐ ω ∂P, dfoTheta ℓ δ η 0 τ 0 ω = 0 := by
    filter_upwards [ae_eval_zero_dfoTrajectoryMeasure hSmoothK ℓ hBdd.measurable_uncurry
      δ η 0 τ 0 0] with ω hω
    simp [hω]
  have hEpoch0 (ω : Π n, OuterX 1 ℝ n) (hθ : dfoTheta ℓ δ η 0 τ 0 ω = 0) :
      dfoEpochSum ℓ δ η 0 τ 0 ω = 0 := by
    rw [dfoEpochSum_eq_sum_dfoGradEst]
    simp [τ, dfoGradEst_def, dfoInnerTheta_def, hθ, δ, honePt_zero]
  have hae1 : ∀ᵐ ω ∂P, dfoTheta ℓ δ η 0 τ 1 ω = 0 := by
    filter_upwards [hae0] with ω hω
    rw [dfoTheta_succ, hEpoch0 ω hω, smul_zero, sub_zero, hω]
  have hEpoch1 (ω : Π n, OuterX 1 ℝ n) (hθ : dfoTheta ℓ δ η 0 τ 1 ω = 0) :
      dfoEpochSum ℓ δ η 0 τ 1 ω = 0 := by
    rw [dfoEpochSum_eq_sum_dfoGradEst]
    simp [τ, dfoGradEst_def, dfoInnerTheta_def, hθ, δ, honePt_zero]
  have hae2 : ∀ᵐ ω ∂P, dfoTheta ℓ δ η 0 τ 2 ω = 0 := by
    filter_upwards [hae1] with ω hω
    rw [dfoTheta_succ, hEpoch1 ω hω, smul_zero, sub_zero, hω]
  have hrisk1 : ∫ ω, perfRisk ℓ D (dfoTheta ℓ δ η 0 τ 1 ω) ∂P = 0 := by
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ ℝ)
    filter_upwards [hae1] with ω hω; simp [hω, hperf]
  have hrisk2 : ∫ ω, perfRisk ℓ D (dfoTheta ℓ δ η 0 τ 2 ω) ∂P = 0 := by
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ ℝ)
    filter_upwards [hae2] with ω hω; simp [hω, hperf]
  have hI2_1 : ∫ ω, ⟪gradient (perfRisk ℓ D) (dfoTheta ℓ δ η 0 τ 1 ω),
      (1 - (0 : ℝ)) • ∑ m ∈ Finset.Icc 1 (τ 1), (0 : ℝ) ^ (τ 1 - m) • (dfoGradEst ℓ δ η 0 τ 1 m ω -
        ∫ z, onePointGradEst ℓ (δ 1) (dfoTheta ℓ δ η 0 τ 1 ω)
          (dfoDir 1 ω : EuclideanSpace ℝ (Fin 1)) z
          ∂D (dfoTheta ℓ δ η 0 τ 1 ω +
            δ 1 • (dfoDir 1 ω : EuclideanSpace ℝ (Fin 1))))⟫ ∂P = 0 := by
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ ℝ)
    filter_upwards [hae1] with ω hω
    simp [τ, dfoGradEst_def, dfoInnerTheta_def, hω, δ, honePt_zero]
  have hI3_1 : ∫ ω, ⟪gradient (perfRisk ℓ D) (dfoTheta ℓ δ η 0 τ 1 ω),
      (1 - (0 : ℝ)) • (∑ m ∈ Finset.Icc 1 (τ 1),
        (0 : ℝ) ^ (τ 1 - m) • gradient (smoothedPerfRisk ℓ D (δ 1)) (dfoTheta ℓ δ η 0 τ 1 ω)) -
        gradient (perfRisk ℓ D) (dfoTheta ℓ δ η 0 τ 1 ω)⟫ ∂P = -1 := by
    refine (integral_congr_ae (g := fun _ ↦ (-1 : ℝ)) ?_).trans ?_
    · filter_upwards [hae1] with ω hω
      simp [τ, δ, hω, hsm_grad_zero, hgrad0]
    · rw [integral_const, probReal_univ, one_smul]
  have hI4_1 : ∫ ω, ‖dfoEpochSum ℓ δ η 0 τ 1 ω‖ ^ 2 ∂P = 0 := by
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ ℝ)
    filter_upwards [hae1] with ω hω; simp [hEpoch1 ω hω]
  have hgrad_sq0 : ∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η 0 τ 0 ω)‖ ^ 2 ∂P = 1 := by
    refine (integral_congr_ae (g := fun _ ↦ (1 : ℝ)) ?_).trans ?_
    · filter_upwards [hae0] with ω hω; simp [hω, hgrad0]
    · rw [integral_const, probReal_univ, one_smul]
  have hgrad_sq1 : ∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η 0 τ 1 ω)‖ ^ 2 ∂P = 1 := by
    refine (integral_congr_ae (g := fun _ ↦ (1 : ℝ)) ?_).trans ?_
    · filter_upwards [hae1] with ω hω; simp [hω, hgrad0]
    · rw [integral_const, probReal_univ, one_smul]
  have hsum : gradNormSqSum P ℓ D δ η 0 τ 1 = 2 := by
    rw [gradNormSqSum_def, Finset.sum_range_succ, Finset.sum_range_one, hgrad_sq0, hgrad_sq1]
    norm_num
  simp only [Finset.Icc_self, Finset.sum_singleton, hrisk1, hrisk2, hI2_1, hI3_1, hI4_1, hsum, η]
  norm_num

/-- **Counterexample to the four-term bound when performative-risk smoothness is omitted**: on
dimension `d = 1` and sample space `ℝ`, there exists a model `(ℓ, D, T)` with differentiable
`perfRisk ℓ D` satisfying `HasBoundedLoss`, `HasLipschitzDistMap`, `HasGeometricMixing`,
`HasSmoothKernel`, and `HasLipschitzLoss`, together with step-size parameters `α ∈ (0, 1)`,
`β ∈ (0, 1 / 2)`, `0 < 2 * α - 4 * β < 1`, epoch lengths `τ`, and threshold witnesses `t₁ = t₂ = 0`
satisfying both threshold inequalities at `t = 0`, for which `termI3` strictly exceeds
`c₃ * √(avgGradNormSq) * (1 + t) ^ (1 - β)` at `t = 0`. -/
theorem counterexample_lemma42_missing_smoothness :
    ∃ (ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (D : EuclideanSpace ℝ (Fin 1) → Measure ℝ)
      (T : EuclideanSpace ℝ (Fin 1) → Kernel ℝ ℝ)
      (L G L₁ ρ M L₂ L₀ η₀ δ₀ α β lam : ℝ) (τ : ℕ → ℕ) (t₁ t₂ t : ℕ)
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (z₀ : ℝ)
      (_ : ∀ θ, IsProbabilityMeasure (D θ))
      (_ : ∀ θ, IsMarkovKernel (T θ))
      (hG : HasBoundedLoss ℓ G)
      (hT : HasSmoothKernel T L₂),
      0 < L ∧ Differentiable ℝ (perfRisk ℓ D) ∧
      HasLipschitzDistMap D L₁ ∧
      HasGeometricMixing T D ρ M ∧
      HasLipschitzLoss ℓ L₀ ∧
      0 < η₀ ∧ 0 < δ₀ ∧ 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 / 2 ∧
      0 < 2 * α - 4 * β ∧ 2 * α - 4 * β < 1 ∧ 0 ≤ lam ∧ lam < 1 ∧
      (∀ k, 1 ≤ τ k) ∧
      (∀ k : ℕ,
        (1 / Real.log (1 / max ρ lam)) * (Real.log (1 + (k : ℝ)) + max (Real.log (δ₀ / 1)) 0) ≤
          (τ k : ℝ)) ∧
      (let δ : ℕ → ℝ := fun k ↦ δ₀ * (1 + (k : ℝ)) ^ (-β)
       let η : ℕ → ℝ := fun k ↦ η₀ * (1 + (k : ℝ)) ^ (-α)
       let c₈ : ℝ := 2 * (Real.sqrt (L * G) + G * L₁)
       let P := dfoTrajectoryMeasure hT ℓ hG.measurable_uncurry δ η lam τ θ₀ z₀
       (1 : ℝ) ^ 6 * lam ^ 4 * L ^ 2 * G ^ 4 / 4 *
           (∑ k ∈ Finset.range (t₁ + 1), η k ^ 4 / δ k ^ 6) ≤
         (1 : ℝ) ^ 2 * lam ^ 2 * (2 * L₂ * G ^ 2 * 1 + c₈ * G * 1) ^ 2 / (1 - lam) ^ 4 *
           (∑ k ∈ Finset.range (t₁ + 1), η k ^ 2 / δ k ^ 4) ∧
       (1 : ℝ) ^ 2 * G ^ 2 * M ^ 2 *
           (∑ k ∈ Finset.range (t₂ + 1), (τ k : ℝ) ^ 2 / (δ k ^ 2 * (1 + (k : ℝ)) ^ 2)) ≤
         (1 : ℝ) ^ 2 * lam ^ 2 * (2 * L₂ * G ^ 2 * 1 + c₈ * G * 1) ^ 2 / (1 - lam) ^ 4 *
           (∑ k ∈ Finset.range (t₂ + 1), η k ^ 2 / δ k ^ 4) ∧
       max t₁ t₂ ≤ t ∧
       (2 / Real.sqrt (1 - 2 * β)) * max (L * δ₀) (G * Real.sqrt (1 - β)) *
           Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) * (1 + (t : ℝ)) ^ (1 - β) <
         termI3 P ℓ D δ η lam τ t) := by
  let ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun θ _ ↦ Real.sin (10 * θ.ofLp 0)
  let D : EuclideanSpace ℝ (Fin 1) → Measure ℝ := fun _ ↦ Measure.dirac 0
  let T : EuclideanSpace ℝ (Fin 1) → Kernel ℝ ℝ := fun _ ↦ Kernel.const ℝ (Measure.dirac 0)
  let δ₀ : ℝ := Real.pi / 10
  let τ : ℕ → ℕ := fun k ↦ max 1 ⌈(1 / Real.log 2) * Real.log (1 + (k : ℝ))⌉₊
  have hprob : ∀ θ, IsProbabilityMeasure (D θ) := fun _ ↦ inferInstance
  have hMk : ∀ θ, IsMarkovKernel (T θ) := fun _ ↦ inferInstance
  have hperf (θ : EuclideanSpace ℝ (Fin 1)) : perfRisk ℓ D θ = 1 * Real.sin (10 * θ.ofLp 0) := by
    simp [perfRisk_def, ℓ, D]
  have hSmooth100 : IsSmoothPerfRisk ℓ D 100 :=
    isSmoothPerfRisk_of_perfRisk_sin (by norm_num) (by norm_num) (by norm_num) hperf
  have hBdd : HasBoundedLoss ℓ 1 := by
    refine HasBoundedLoss.of_continuous zero_lt_one (fun _ ↦ ?_) (fun _ ↦ measurable_const)
      fun θ _ ↦ Real.abs_sin_le_one _
    exact Real.continuous_sin.comp
      (continuous_const.mul (EuclideanSpace.proj (0 : Fin 1)).continuous)
  have hDist : HasLipschitzDistMap D 1 := hasLipschitzDistMap_const _ zero_lt_one
  have hMix : HasGeometricMixing T D 0 1 := hasGeometricMixing_const_kernel _
  have hSmoothK : HasSmoothKernel T 0 := hasSmoothKernel_const _ le_rfl
  have hLipLoss : HasLipschitzLoss ℓ 10 := by
    rw [hasLipschitzLoss_iff]
    refine ⟨by norm_num, fun v₁ v₂ _ ↦ ?_⟩
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [show 10 * v₁.ofLp 0 - 10 * v₂.ofLp 0 = 10 * (v₁ - v₂).ofLp 0 by simp [mul_sub],
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10), ← norm_fin1_eq_abs]
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt4 : Real.pi ≤ 4 := Real.pi_le_four
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδ₀_lt_one : δ₀ < 1 := by dsimp [δ₀]; linarith
  have hτ_ge (k : ℕ) :
      (1 / Real.log (1 / max (0 : ℝ) (1 / 2))) *
        (Real.log (1 + (k : ℝ)) + max (Real.log (δ₀ / 1)) 0) ≤ (τ k : ℝ) := by
    have hmax1 : (1 : ℝ) / max (0 : ℝ) (1 / 2) = 2 := by norm_num
    have hlog_neg : Real.log (δ₀ / 1) ≤ 0 := by
      rw [div_one]
      exact Real.log_nonpos hδ₀_pos.le hδ₀_lt_one.le
    rw [hmax1, max_eq_right hlog_neg, add_zero]
    dsimp [τ]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hτ0 : τ 0 = 1 := by simp [τ]
  refine ⟨ℓ, D, T, 1, 1, 1, 0, 1, 0, 10, 1, δ₀, 3 / 4, 1 / 4, 1 / 2, τ, 0, 0, 0, 0, 0,
    hprob, hMk, hBdd, hSmoothK, zero_lt_one, hSmooth100.differentiable, hDist, hMix, hLipLoss,
    zero_lt_one, hδ₀_pos, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, fun _ ↦ le_max_left 1 _, hτ_ge, ?_⟩
  have hδ₀_gt : (3 / 10 : ℝ) < δ₀ := by dsimp [δ₀]; linarith
  have hδ₀_lt : δ₀ ≤ 2 / 5 := by dsimp [δ₀]; linarith
  refine ⟨?_, ?_, le_rfl, ?_⟩
  · change (1 : ℝ) ^ 6 * (1 / 2) ^ 4 * 1 ^ 2 * 1 ^ 4 / 4 *
        (∑ k ∈ Finset.range 1,
          ((1 : ℝ) * (1 + (k : ℝ)) ^ (-(3 / 4 : ℝ))) ^ 4 /
            (δ₀ * (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ))) ^ 6) ≤
      (1 : ℝ) ^ 2 * (1 / 2) ^ 2 *
        (2 * 0 * 1 ^ 2 * 1 + 2 * (Real.sqrt (1 * 1) + 1 * 1) * 1 * 1) ^ 2 / (1 - 1 / 2) ^ 4 *
        (∑ k ∈ Finset.range 1,
          ((1 : ℝ) * (1 + (k : ℝ)) ^ (-(3 / 4 : ℝ))) ^ 2 /
            (δ₀ * (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ))) ^ 4)
    rw [Finset.sum_range_one, Finset.sum_range_one]
    simp only [Nat.cast_zero, add_zero, Real.one_rpow, mul_one, Real.sqrt_one]
    have hδ2 : (9 / 100 : ℝ) < δ₀ ^ 2 := by nlinarith
    field_simp [hδ₀_pos.ne']
    nlinarith
  · change (1 : ℝ) ^ 2 * 1 ^ 2 * 1 ^ 2 *
        (∑ k ∈ Finset.range 1,
          (τ k : ℝ) ^ 2 / ((δ₀ * (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ))) ^ 2 * (1 + (k : ℝ)) ^ 2)) ≤
      (1 : ℝ) ^ 2 * (1 / 2) ^ 2 *
        (2 * 0 * 1 ^ 2 * 1 + 2 * (Real.sqrt (1 * 1) + 1 * 1) * 1 * 1) ^ 2 / (1 - 1 / 2) ^ 4 *
        (∑ k ∈ Finset.range 1,
          ((1 : ℝ) * (1 + (k : ℝ)) ^ (-(3 / 4 : ℝ))) ^ 2 /
            (δ₀ * (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ))) ^ 4)
    rw [Finset.sum_range_one, Finset.sum_range_one, hτ0]
    simp only [Nat.cast_zero, add_zero, Real.one_rpow, mul_one, Real.sqrt_one, Nat.cast_one]
    have hδ2_ub : δ₀ ^ 2 ≤ 4 / 25 := by nlinarith
    field_simp [hδ₀_pos.ne']
    nlinarith
  · let δ : ℕ → ℝ := fun k ↦ δ₀ * (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ))
    let η : ℕ → ℝ := fun k ↦ (1 : ℝ) * (1 + (k : ℝ)) ^ (-(3 / 4 : ℝ))
    let P := dfoTrajectoryMeasure hSmoothK ℓ hBdd.measurable_uncurry δ η (1 / 2) τ 0 0
    have hδ0 : δ 0 = δ₀ := by simp [δ]
    have honePt_zero (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (z : ℝ) :
        onePointGradEst ℓ δ₀ 0 (u : EuclideanSpace ℝ (Fin 1)) z = 0 := by
      have hsin : Real.sin (10 * ((0 : EuclideanSpace ℝ (Fin 1)) +
          δ₀ • (u : EuclideanSpace ℝ (Fin 1))).ofLp 0) = 0 := by
        rcases sphere_fin1_ofLp_eq_one_or_neg_one u with hu | hu
        · have harg : 10 * ((0 : EuclideanSpace ℝ (Fin 1)) +
              δ₀ • (u : EuclideanSpace ℝ (Fin 1))).ofLp 0 = Real.pi := by
            simp [hu, δ₀]; ring
          rw [harg, Real.sin_pi]
        · have harg : 10 * ((0 : EuclideanSpace ℝ (Fin 1)) +
              δ₀ • (u : EuclideanSpace ℝ (Fin 1))).ofLp 0 = -Real.pi := by
            simp [hu, δ₀]; ring
          rw [harg, Real.sin_neg, Real.sin_pi, neg_zero]
      rw [onePointGradEst_def]
      dsimp only [ℓ]
      rw [hsin, zero_smul, smul_zero]
    have hsm_grad_zero : gradient (smoothedPerfRisk ℓ D δ₀) 0 = 0 := by
      rw [← expected_onePointGradEst_eq_gradient_smoothedPerfRisk_of_hasBoundedLoss
        hδ₀_pos hSmooth100.continuous hBdd 0]
      simp [honePt_zero]
    have hgrad0 : gradient (perfRisk ℓ D) 0 = (10 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1 := by
      simpa using (hasGradientAt_perfRisk_sin hperf 0).gradient
    have hae0 : ∀ᵐ ω ∂P, dfoTheta ℓ δ η (1 / 2) τ 0 ω = 0 := by
      filter_upwards [ae_eval_zero_dfoTrajectoryMeasure hSmoothK ℓ hBdd.measurable_uncurry
        δ η (1 / 2) τ 0 0] with ω hω
      simp [hω]
    have havg : avgGradNormSq P ℓ D δ η (1 / 2) τ 0 = 100 := by
      rw [avgGradNormSq_def, gradNormSqSum_def, Finset.sum_range_one]
      have hint : ∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η (1 / 2) τ 0 ω)‖ ^ 2 ∂P = 100 := by
        have hcongr : ∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η (1 / 2) τ 0 ω)‖ ^ 2 ∂P =
            ∫ _ : (n : ℕ) → OuterX 1 ℝ n, (100 : ℝ) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hae0] with ω hω
          rw [hω, hgrad0, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
          simp; norm_num
        rw [hcongr, integral_const, probReal_univ, one_smul]
      rw [hint]; norm_num
    have hI3 : termI3 P ℓ D δ η (1 / 2) τ 0 = 100 := by
      rw [termI3_def, Finset.sum_range_one]
      have hint : ∫ ω, ⟪gradient (perfRisk ℓ D) (dfoTheta ℓ δ η (1 / 2) τ 0 ω),
          (1 - (1 / 2 : ℝ)) • (∑ m ∈ Finset.Icc 1 (τ 0),
            (1 / 2 : ℝ) ^ (τ 0 - m) •
              gradient (smoothedPerfRisk ℓ D (δ 0)) (dfoTheta ℓ δ η (1 / 2) τ 0 ω)) -
            gradient (perfRisk ℓ D) (dfoTheta ℓ δ η (1 / 2) τ 0 ω)⟫ ∂P = -100 := by
        have hcongr : ∫ ω, ⟪gradient (perfRisk ℓ D) (dfoTheta ℓ δ η (1 / 2) τ 0 ω),
            (1 - (1 / 2 : ℝ)) • (∑ m ∈ Finset.Icc 1 (τ 0),
              (1 / 2 : ℝ) ^ (τ 0 - m) •
                gradient (smoothedPerfRisk ℓ D (δ 0)) (dfoTheta ℓ δ η (1 / 2) τ 0 ω)) -
              gradient (perfRisk ℓ D) (dfoTheta ℓ δ η (1 / 2) τ 0 ω)⟫ ∂P =
            ∫ _ : (n : ℕ) → OuterX 1 ℝ n, (-100 : ℝ) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hae0] with ω hω
          rw [hω, hτ0, hδ0, hsm_grad_zero]
          simp [hgrad0, norm_smul]; norm_num
        rw [hcongr, integral_const, probReal_univ, one_smul]
      rw [hint]; norm_num
    change (2 / Real.sqrt (1 - 2 * (1 / 4 : ℝ))) *
        max (1 * δ₀) (1 * Real.sqrt (1 - (1 / 4 : ℝ))) *
        Real.sqrt (avgGradNormSq P ℓ D δ η (1 / 2) τ 0) *
        (1 + ((0 : ℕ) : ℝ)) ^ (1 - (1 / 4 : ℝ)) < termI3 P ℓ D δ η (1 / 2) τ 0
    rw [havg, hI3]
    have hmax_eq : max (1 * δ₀) (1 * Real.sqrt (1 - (1 / 4 : ℝ))) = Real.sqrt (3 / 4) := by
      rw [one_mul, one_mul, show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num, max_eq_right_iff]
      rw [← Real.sqrt_sq hδ₀_pos.le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [hmax_eq, show (100 : ℝ) = 10 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10), Nat.cast_zero, add_zero, Real.one_rpow, mul_one,
      show (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num]
    have hsq_lhs : ((2 / Real.sqrt (1 / 2)) * Real.sqrt (3 / 4) * 10) ^ 2 < (10 ^ 2) ^ 2 := by
      calc
        ((2 / Real.sqrt (1 / 2)) * Real.sqrt (3 / 4) * 10) ^ 2
            = (4 / (Real.sqrt (1 / 2)) ^ 2) * (Real.sqrt (3 / 4)) ^ 2 * 100 := by ring
        _ = (4 / (1 / 2)) * (3 / 4) * 100 := by
              rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        _ = 600 := by norm_num
        _ < (10 ^ 2) ^ 2 := by norm_num
    nlinarith [sq_nonneg ((2 / Real.sqrt (1 / 2)) * Real.sqrt (3 / 4) * 10),
      Real.sqrt_nonneg (1 / 2), Real.sqrt_nonneg (3 / 4)]

/-- **Counterexample to the epoch-variance bound when `2 * β - α > 1`**: on dimension `d = 1` and
sample space `ℝ`, there exists a constant-loss model `(ℓ, D, T)` satisfying all standing
smoothness, boundedness, distribution-Lipschitz, geometric-mixing, kernel-smoothness, and
loss-Lipschitz assumptions together with `0 < α < 1`, `0 ≤ β` (`α = 1 / 2`, `β = 2`, so
`2 * β - α = 7 / 2 > 1`), `0 ≤ lam < 1`, and epoch lengths `τ k ≥ 1` such that `termI4` strictly
exceeds `(η₀ * L * G ^ 2 / (δ₀ ^ 2 * (2 * β - α + 1))) * (d ^ 2 / (1 - lam)) *
(1 + t) ^ (1 - (α - 2 * β))` at `t = 0`. -/
theorem counterexample_lemmaC4_large_beta :
    ∃ (ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (D : EuclideanSpace ℝ (Fin 1) → Measure ℝ)
      (T : EuclideanSpace ℝ (Fin 1) → Kernel ℝ ℝ)
      (L G L₁ ρ M L₂ L₀ η₀ δ₀ α β lam : ℝ) (τ : ℕ → ℕ) (t : ℕ)
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (z₀ : ℝ)
      (_ : ∀ θ, IsProbabilityMeasure (D θ))
      (_ : ∀ θ, IsMarkovKernel (T θ))
      (hG : HasBoundedLoss ℓ G)
      (hT : HasSmoothKernel T L₂),
      IsSmoothPerfRisk ℓ D L ∧
      HasLipschitzDistMap D L₁ ∧
      HasGeometricMixing T D ρ M ∧
      HasLipschitzLoss ℓ L₀ ∧
      0 < η₀ ∧ 0 < δ₀ ∧ 0 < α ∧ α < 1 ∧ 0 ≤ β ∧ 0 ≤ lam ∧ lam < 1 ∧ (∀ k, 1 ≤ τ k) ∧
      (let δ : ℕ → ℝ := fun k ↦ δ₀ * (1 + (k : ℝ)) ^ (-β)
       let η : ℕ → ℝ := fun k ↦ η₀ * (1 + (k : ℝ)) ^ (-α)
       let P := dfoTrajectoryMeasure hT ℓ hG.measurable_uncurry δ η lam τ θ₀ z₀
       (η₀ * L * G ^ 2 / (δ₀ ^ 2 * (2 * β - α + 1))) * ((1 : ℝ) ^ 2 / (1 - lam)) *
           (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) <
         termI4 P ℓ L δ η lam τ t) := by
  let ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ ↦ 1
  let D : EuclideanSpace ℝ (Fin 1) → Measure ℝ := fun _ ↦ Measure.dirac 0
  let T : EuclideanSpace ℝ (Fin 1) → Kernel ℝ ℝ := fun _ ↦ Kernel.const ℝ (Measure.dirac 0)
  let τ : ℕ → ℕ := fun _ ↦ 2
  have hprob : ∀ θ, IsProbabilityMeasure (D θ) := fun _ ↦ inferInstance
  have hMk : ∀ θ, IsMarkovKernel (T θ) := fun _ ↦ inferInstance
  have hperf : perfRisk ℓ D = fun _ ↦ 1 := funext fun θ ↦ by simp [perfRisk_def, ℓ, D]
  have hSmooth : IsSmoothPerfRisk ℓ D 1 := by
    rw [isSmoothPerfRisk_iff, hperf]
    refine ⟨zero_lt_one, differentiable_const 1, fun θ₁ θ₂ ↦ ?_⟩
    have hg0 (θ : EuclideanSpace ℝ (Fin 1)) :
        gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) θ = 0 :=
      (hasGradientAt_const θ (1 : ℝ)).gradient
    rw [hg0, hg0, sub_self, norm_zero]
    exact mul_nonneg zero_le_one (norm_nonneg _)
  have hBdd : HasBoundedLoss ℓ 1 :=
    HasBoundedLoss.of_continuous zero_lt_one (fun _ ↦ continuous_const)
      (fun _ ↦ measurable_const) fun _ _ ↦ by simp [ℓ]
  have hDist : HasLipschitzDistMap D 1 := hasLipschitzDistMap_const _ zero_lt_one
  have hMix : HasGeometricMixing T D 0 1 := hasGeometricMixing_const_kernel _
  have hSmoothK : HasSmoothKernel T 0 := hasSmoothKernel_const _ le_rfl
  have hLipLoss : HasLipschitzLoss ℓ 1 := by
    rw [hasLipschitzLoss_iff]
    exact ⟨zero_lt_one, fun _ _ _ ↦ by simp [ℓ]⟩
  refine ⟨ℓ, D, T, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1 / 2, 2, 1 / 2, τ, 0, 0, 0,
    hprob, hMk, hBdd, hSmoothK, hSmooth, hDist, hMix, hLipLoss, zero_lt_one, zero_lt_one,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ ↦ by decide, ?_⟩
  let δ : ℕ → ℝ := fun k ↦ 1 * (1 + (k : ℝ)) ^ (-(2 : ℝ))
  let η : ℕ → ℝ := fun k ↦ 1 * (1 + (k : ℝ)) ^ (-(1 / 2 : ℝ))
  let P := dfoTrajectoryMeasure hSmoothK ℓ hBdd.measurable_uncurry δ η (1 / 2) τ 0 0
  have hsum_norm (ω : Π n, OuterX 1 ℝ n) : ‖dfoEpochSum ℓ δ η (1 / 2) τ 0 ω‖ ^ 2 = 9 / 4 := by
    rw [dfoEpochSum_eq_sum_dfoGradEst]
    have hIcc : Finset.Icc 1 (τ 0) = {1, 2} := rfl
    have hg1 : dfoGradEst ℓ δ η (1 / 2) τ 0 1 ω = (dfoDir 0 ω : EuclideanSpace ℝ (Fin 1)) := by
      simp [dfoGradEst_def, onePointGradEst_def, δ, ℓ]
    have hg2 : dfoGradEst ℓ δ η (1 / 2) τ 0 2 ω = (dfoDir 0 ω : EuclideanSpace ℝ (Fin 1)) := by
      simp [dfoGradEst_def, onePointGradEst_def, δ, ℓ]
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton, hg1, hg2]
    dsimp [τ]
    rw [← add_smul, norm_smul, norm_eq_of_mem_sphere (dfoDir 0 ω), mul_one]
    norm_num
  have hI4 : termI4 P ℓ 1 δ η (1 / 2) τ 0 = 9 / 16 := by
    rw [termI4_def, Finset.sum_range_one]
    simp_rw [hsum_norm]
    rw [integral_const, probReal_univ, one_smul]
    simp only [η, Nat.cast_zero, add_zero, Real.one_rpow, one_mul]
    norm_num
  change (1 * 1 * 1 ^ 2 / (1 ^ 2 * (2 * 2 - 1 / 2 + 1))) * ((1 : ℝ) ^ 2 / (1 - 1 / 2)) *
      (1 + ((0 : ℕ) : ℝ)) ^ (1 - (1 / 2 - 2 * (2 : ℝ))) < termI4 P ℓ 1 δ η (1 / 2) τ 0
  rw [hI4]
  norm_num

/-- **Emptiness of the second threshold set at `lam = 0`**: when the forgetting factor vanishes
(`lam = 0`) and `d ≥ 1`, `G > 0`, `M > 0`, `δ k > 0`, and `τ k ≥ 1`, the set of horizons `t : ℕ`
satisfying the second threshold inequality has no elements (`= ∅`), because its right-hand side
contains `lam ^ 2 = 0` while its left-hand side is strictly positive at `k = 0`. -/
theorem lemmaC2_eq226_empty_at_lam_zero {d : ℕ} (hd : 1 ≤ d) {G M L₂ c₈ : ℝ} (hG : 0 < G)
    (hM : 0 < M) {δ η : ℕ → ℝ} (hδ : ∀ k, 0 < δ k) {τ : ℕ → ℕ} (hτ : ∀ k, 1 ≤ τ k) :
    {t : ℕ |
      (d : ℝ) ^ 2 * G ^ 2 * M ^ 2 *
          (∑ k ∈ Finset.range (t + 1), (τ k : ℝ) ^ 2 / (δ k ^ 2 * (1 + (k : ℝ)) ^ 2)) ≤
        (d : ℝ) ^ 2 * (0 : ℝ) ^ 2 * (2 * L₂ * G ^ 2 * (d : ℝ) + c₈ * G * (d : ℝ)) ^ 2 /
          (1 - (0 : ℝ)) ^ 4 * (∑ k ∈ Finset.range (t + 1), η k ^ 2 / δ k ^ 4)} = ∅ := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  have hrhs : (d : ℝ) ^ 2 * (0 : ℝ) ^ 2 * (2 * L₂ * G ^ 2 * (d : ℝ) + c₈ * G * (d : ℝ)) ^ 2 /
      (1 - (0 : ℝ)) ^ 4 * (∑ k ∈ Finset.range (t + 1), η k ^ 2 / δ k ^ 4) = 0 := by ring
  rw [hrhs]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ0_pos : (0 : ℝ) < (τ 0 : ℝ) := Nat.cast_pos.mpr (by have := hτ 0; omega)
  have hδ0_pos : 0 < δ 0 := hδ 0
  have hsum_pos :
      0 < ∑ k ∈ Finset.range (t + 1), (τ k : ℝ) ^ 2 / (δ k ^ 2 * (1 + (k : ℝ)) ^ 2) := by
    refine Finset.sum_pos' (fun k _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos t), ?_⟩
    positivity
  positivity

/-! ### 3. Counterexample to Finite-Horizon Complexity Without the Asymptotic Threshold -/

private lemma deterministic_cap_pow {N : ℕ} (k : ℕ) (z : ℕ) :
    ((Kernel.deterministic (fun x : ℕ ↦ min (x + 1) N) (measurable_of_countable _)) ^ (k + 1)) z =
      Measure.dirac (min (z + (k + 1)) N) := by
  let f : ℕ → ℕ := fun x ↦ min (x + 1) N
  have hf : Measurable f := measurable_of_countable _
  have hpow (m : ℕ) (x : ℕ) : ((Kernel.deterministic f hf) ^ m) x = Measure.dirac (f^[m] x) := by
    induction m generalizing x with
    | zero => rw [pow_zero, Kernel.one_def, Kernel.id_apply]; rfl
    | succ m ih =>
      rw [pow_succ']
      change ((Kernel.deterministic f hf ∘ₖ (Kernel.deterministic f hf ^ m)) x) = _
      rw [Kernel.comp_apply, ih x, Measure.dirac_bind (Kernel.measurable _),
        Kernel.deterministic_apply, Function.iterate_succ_apply']
  rw [hpow (k + 1) z]
  congr 1
  induction k generalizing z with
  | zero => simp [f]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (f z)]
    dsimp [f]
    omega

/-- **Counterexample to finite-horizon `ε`-stationarity without the threshold `T ≥ t₀`**: on
dimension `d = 1` and countable state space `ℕ`, there exists a model `(ℓ, D, T)` satisfying all
standing smoothness, boundedness, distribution-Lipschitz, geometric-mixing, kernel-smoothness, and
loss-Lipschitz assumptions together with the two-timescale step sizes `η_k = (1 + k) ^ (-2 / 3)`,
query radii `δ_k = (1 + k) ^ (-1 / 6)`, `lam = 0`, mixing-adapted epoch lengths `τ_k`, accuracy
`ε = 1 / 2 > 0`, and horizon `T` satisfying
`T ≥ (12 * max (c₅ * (1 - lam)) (max c₆ (c₇ / (1 - lam)))) ^ 3 * d ^ 2 / ε ^ 3` such that
`avgGradNormSq P ℓ D δ η lam τ T > ε`. -/
theorem counterexample_corollary31_missing_t0 :
    ∃ (ℓ : EuclideanSpace ℝ (Fin 1) → ℕ → ℝ)
      (D : EuclideanSpace ℝ (Fin 1) → Measure ℕ)
      (T_ker : EuclideanSpace ℝ (Fin 1) → Kernel ℕ ℕ)
      (L G L₁ ρ M L₂ L₀ lam ε : ℝ) (T : ℕ)
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (z₀ : ℕ)
      (_ : ∀ θ, IsProbabilityMeasure (D θ))
      (_ : ∀ θ, IsMarkovKernel (T_ker θ))
      (hG : HasBoundedLoss ℓ G)
      (hT : HasSmoothKernel T_ker L₂),
      IsSmoothPerfRisk ℓ D L ∧
      HasLipschitzDistMap D L₁ ∧
      HasGeometricMixing T_ker D ρ M ∧
      HasLipschitzLoss ℓ L₀ ∧
      0 ≤ lam ∧ lam < 1 ∧ 0 < ε ∧
      (let δ : ℕ → ℝ := fun k ↦ (1 : ℝ) ^ (1 / 3 : ℝ) * (1 + (k : ℝ)) ^ (-1 / 6 : ℝ)
       let η : ℕ → ℝ := fun k ↦ (1 : ℝ) ^ (-2 / 3 : ℝ) * (1 + (k : ℝ)) ^ (-2 / 3 : ℝ)
       let τ : ℕ → ℕ := fun k ↦ max 1 ⌈(2 / Real.log (1 / max ρ lam)) * Real.log (1 + (k : ℝ))⌉₊
       let c₅ : ℝ := 2 * G
       let c₆ : ℝ := max (L ^ 2) (G ^ 2 * (1 - 1 / 6)) / (1 - 2 * (1 / 6))
       let c₇ : ℝ := L * G ^ 2 / (2 * (1 / 6) - 2 / 3 + 1)
       let P := dfoTrajectoryMeasure hT ℓ hG.measurable_uncurry δ η lam τ θ₀ z₀
       (12 * max (c₅ * (1 - lam)) (max c₆ (c₇ / (1 - lam)))) ^ 3 * (1 : ℝ) ^ 2 / ε ^ 3 ≤
           (T : ℝ) ∧
         ε < avgGradNormSq P ℓ D δ η lam τ T) := by
  let T_hor : ℕ := 110592
  let τ : ℕ → ℕ :=
    fun k ↦ max 1 ⌈(2 / Real.log (1 / max (1 / 2 : ℝ) 0)) * Real.log (1 + (k : ℝ))⌉₊
  let N : ℕ := (∑ k ∈ Finset.range (T_hor + 1), τ k) + 1
  let ℓ : EuclideanSpace ℝ (Fin 1) → ℕ → ℝ :=
    fun θ z ↦ if z = N then Real.sin (θ.ofLp 0) else 0
  let D : EuclideanSpace ℝ (Fin 1) → Measure ℕ := fun _ ↦ Measure.dirac N
  let T_ker : EuclideanSpace ℝ (Fin 1) → Kernel ℕ ℕ :=
    fun _ ↦ Kernel.deterministic (fun z ↦ min (z + 1) N) (measurable_of_countable _)
  have hprob : ∀ θ, IsProbabilityMeasure (D θ) := fun _ ↦ inferInstance
  have hMk : ∀ θ, IsMarkovKernel (T_ker θ) := fun _ ↦ inferInstance
  have hperf (θ : EuclideanSpace ℝ (Fin 1)) : perfRisk ℓ D θ = 1 * Real.sin (1 * θ.ofLp 0) := by
    simp [perfRisk_def, ℓ, D]
  have hSmooth : IsSmoothPerfRisk ℓ D 1 :=
    isSmoothPerfRisk_of_perfRisk_sin zero_lt_one zero_le_one (by norm_num) hperf
  have hBdd : HasBoundedLoss ℓ 1 := by
    refine HasBoundedLoss.of_continuous zero_lt_one (fun z ↦ ?_)
      (fun _ ↦ measurable_of_countable _) fun θ z ↦ ?_
    · by_cases hz : z = N
      · have hfun : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ℓ θ z) =
            fun θ ↦ Real.sin (θ.ofLp 0) := funext fun θ ↦ by simp [ℓ, hz]
        rw [hfun]
        exact Real.continuous_sin.comp (EuclideanSpace.proj (0 : Fin 1)).continuous
      · have hfun : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ℓ θ z) = fun _ ↦ 0 :=
          funext fun θ ↦ by simp [ℓ, hz]
        rw [hfun]
        exact continuous_const
    · by_cases hz : z = N
      · simpa [ℓ, hz] using Real.abs_sin_le_one (θ.ofLp 0)
      · simp [ℓ, hz]
  have hDist : HasLipschitzDistMap D 1 := hasLipschitzDistMap_const _ zero_lt_one
  have hSmoothK : HasSmoothKernel T_ker 0 := hasSmoothKernel_const _ le_rfl
  have hLipLoss : HasLipschitzLoss ℓ 1 := by
    rw [hasLipschitzLoss_iff]
    refine ⟨zero_lt_one, fun v₁ v₂ z ↦ ?_⟩
    by_cases hz : z = N
    · simpa [ℓ, hz, norm_fin1_eq_abs] using Real.abs_sin_sub_sin_le (v₁.ofLp 0) (v₂.ofLp 0)
    · simp [ℓ, hz]
  have hMix : HasGeometricMixing T_ker D (1 / 2) ((2 : ℝ) ^ N) := by
    rw [hasGeometricMixing_iff]
    refine ⟨by norm_num, by norm_num, by positivity, fun _ ↦ ?_, fun θ k z ↦ ?_⟩
    · rw [Kernel.Invariant, Measure.dirac_bind (T_ker 0).measurable]
      simp [T_ker, D, Kernel.deterministic_apply]
    · cases k with
      | zero =>
        rw [pow_zero, Kernel.one_def, Kernel.id_apply, pow_zero, mul_one]
        exact (probTvDist_le_one _ _).trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      | succ k =>
        rw [show (T_ker θ ^ (k + 1)) z = Measure.dirac (min (z + (k + 1)) N) from
          deterministic_cap_pow k z]
        by_cases hge : N ≤ k + 1
        · have hmin : min (z + (k + 1)) N = N := Nat.min_eq_right (by omega)
          rw [hmin, show D θ = Measure.dirac N from rfl, probTvDist_self]
          positivity
        · have hle : k + 1 ≤ N := by omega
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + 1) := by
            have heq : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (N - (k + 1)) := by
              have hsplit : N = (N - (k + 1)) + (k + 1) := (Nat.sub_add_cancel hle).symm
              nth_rw 1 [hsplit]
              rw [pow_add, mul_assoc, ← mul_pow]
              norm_num
            rw [heq]
            exact one_le_pow₀ (by norm_num)
          exact (probTvDist_le_one _ _).trans hpow
  refine ⟨ℓ, D, T_ker, 1, 1, 1, 1 / 2, (2 : ℝ) ^ N, 0, 1, 0, 1 / 2, T_hor, 0, 0,
    hprob, hMk, hBdd, hSmoothK, hSmooth, hDist, hMix, hLipLoss, le_rfl, by norm_num,
    by norm_num, ?_⟩
  refine ⟨by norm_num [T_hor], ?_⟩
  let δ : ℕ → ℝ := fun k ↦ (1 : ℝ) ^ (1 / 3 : ℝ) * (1 + (k : ℝ)) ^ (-1 / 6 : ℝ)
  let η : ℕ → ℝ := fun k ↦ (1 : ℝ) ^ (-2 / 3 : ℝ) * (1 + (k : ℝ)) ^ (-2 / 3 : ℝ)
  let P := dfoTrajectoryMeasure hSmoothK ℓ hBdd.measurable_uncurry δ η 0 τ 0 0
  let S : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range k, τ j
  have hinner_step (k : ℕ) (hk : k ≤ T_hor) (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (z₀ : ℕ) (hz₀ : z₀ ≤ S k) :
      ∀ m ≤ τ k, ∀ᵐ zSeq ∂(innerTrajKernel hSmoothK ℓ hBdd.measurable_uncurry
        (δ k) (η k) 0 (τ k) (0, u, z₀)),
        zSeq m ≤ z₀ + m ∧
          epochIterate ℓ (δ k) (η k) 0 (τ k) 0 (u : EuclideanSpace ℝ (Fin 1)) zSeq m = 0 := by
    let Q := innerTrajKernel hSmoothK ℓ hBdd.measurable_uncurry (δ k) (η k) 0 (τ k) (0, u, z₀)
    intro m hm
    induction m with
    | zero =>
      have hmap := innerTrajKernel_map_eval_zero hSmoothK ℓ hBdd.measurable_uncurry
        (δ k) (η k) 0 (τ k) 0 u z₀
      have hae_z0 : ∀ᵐ zSeq ∂Q, zSeq 0 = z₀ := by
        rw [ae_iff]
        have hsing : MeasurableSet ({z₀}ᶜ : Set ℕ) := (measurableSet_singleton z₀).compl
        have hm0 := congrArg (fun ν : Measure ℕ ↦ ν {z₀}ᶜ) hmap
        rw [Measure.map_apply (measurable_pi_apply 0) hsing,
          Measure.dirac_apply' z₀ hsing] at hm0
        simpa [Set.preimage, Set.indicator_of_notMem] using hm0
      filter_upwards [hae_z0] with zSeq hz
      simp [hz]
    | succ m ih =>
      have hm_le : m ≤ τ k := Nat.le_of_succ_le hm
      let bad : (EuclideanSpace ℝ (Fin 1) × ℕ) → ℕ → ℝ :=
        fun st z' ↦ if st.2 ≤ z₀ + m ∧ z₀ + m + 1 < z' then 1 else 0
      have hbad_meas : StronglyMeasurable (Function.uncurry bad) := by
        have hm1 : Measurable fun q : (EuclideanSpace ℝ (Fin 1) × ℕ) × ℕ ↦ (q.1.2, q.2) :=
          (measurable_snd.comp measurable_fst).prodMk measurable_snd
        have heq : Function.uncurry bad =
            (fun p : ℕ × ℕ ↦ if p.1 ≤ z₀ + m ∧ z₀ + m + 1 < p.2 then (1 : ℝ) else 0) ∘
              fun q ↦ (q.1.2, q.2) := rfl
        rw [heq]
        exact ((measurable_of_countable _).comp hm1).stronglyMeasurable
      have hbad_bdd : ∃ C : ℝ, ∀ st z', ‖bad st z'‖ ≤ C :=
        ⟨1, fun st z' ↦ by dsimp [bad]; split_ifs <;> norm_num⟩
      have hstep := integral_innerTrajKernel_step hSmoothK ℓ hBdd.measurable_uncurry
        (δ k) (η k) 0 (τ k) m 0 u z₀ hbad_meas hbad_bdd
      have hinner_zero (zSeq : ℕ → ℕ) :
          ∫ z', bad (epochIterate ℓ (δ k) (η k) 0 (τ k) 0 (u : EuclideanSpace ℝ (Fin 1)) zSeq m,
            zSeq m) z' ∂T_ker (epochIterate ℓ (δ k) (η k) 0 (τ k) 0
              (u : EuclideanSpace ℝ (Fin 1)) zSeq m + δ k • (u : EuclideanSpace ℝ (Fin 1)))
              (zSeq m) = 0 := by
        simp only [T_ker, Kernel.deterministic_apply, integral_dirac, bad]
        split_ifs with hcond
        · exfalso; omega
        · rfl
      simp_rw [hinner_zero, integral_zero] at hstep
      have hbad_obs_meas : Measurable fun zSeq : ℕ → ℕ ↦
          bad (epochIterate ℓ (δ k) (η k) 0 (τ k) 0 (u : EuclideanSpace ℝ (Fin 1)) zSeq m,
            zSeq m) (zSeq (m + 1)) := by
        have harg : Measurable fun zSeq : ℕ → ℕ ↦
            ((epochIterate ℓ (δ k) (η k) 0 (τ k) 0 (u : EuclideanSpace ℝ (Fin 1)) zSeq m, zSeq m),
              zSeq (m + 1)) :=
          (((measurable_epochIterate hBdd.measurable_uncurry (δ k) (η k) 0 (τ k) m).comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk
              (measurable_pi_apply m)).prodMk (measurable_pi_apply (m + 1))
        exact hbad_meas.measurable.comp harg
      have hbad_ae : ∀ᵐ zSeq ∂Q,
          bad (epochIterate ℓ (δ k) (η k) 0 (τ k) 0 (u : EuclideanSpace ℝ (Fin 1)) zSeq m,
            zSeq m) (zSeq (m + 1)) = 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae ?_ ?_).mp hstep
        · exact Filter.Eventually.of_forall fun zSeq ↦ by dsimp [bad]; split_ifs <;> norm_num
        · exact Integrable.of_bound hbad_obs_meas.aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun zSeq ↦ by dsimp [bad]; split_ifs <;> norm_num)
      have hSk_lt : z₀ + (m + 1) < N := by
        have hsum_le : S k + τ k ≤ ∑ j ∈ Finset.range (T_hor + 1), τ j := by
          have hsub : Finset.range (k + 1) ⊆ Finset.range (T_hor + 1) :=
            Finset.range_mono (Nat.succ_le_succ hk)
          simpa [S, Finset.sum_range_succ] using
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
        dsimp [N]
        omega
      filter_upwards [ih hm_le, hbad_ae] with zSeq ⟨hzm, hit⟩ hbz
      have hz_succ : zSeq (m + 1) ≤ z₀ + (m + 1) := by
        by_contra hgt
        have hlt : z₀ + m + 1 < zSeq (m + 1) := by omega
        have : (if zSeq m ≤ z₀ + m ∧ z₀ + m + 1 < zSeq (m + 1) then (1 : ℝ) else 0) = 0 := hbz
        simp [hzm, hlt] at this
      have hneN : zSeq (m + 1) ≠ N := by omega
      refine ⟨hz_succ, ?_⟩
      rw [epochIterate_succ, hit]
      simp [onePointGradEst_def, ℓ, hneN]
  have houter_ae : ∀ k ≤ T_hor + 1, ∀ᵐ ω ∂P,
      dfoTheta ℓ δ η 0 τ k ω = 0 ∧ dfoState ℓ δ η 0 τ k ω ≤ S k := by
    intro k hk
    induction k with
    | zero =>
      filter_upwards [ae_eval_zero_dfoTrajectoryMeasure hSmoothK ℓ hBdd.measurable_uncurry
        δ η 0 τ 0 0] with ω hω
      simp [hω, S]
    | succ k ih =>
      have hkT : k ≤ T_hor := by omega
      let badO : (EuclideanSpace ℝ (Fin 1) × ℕ) → OuterX 1 ℕ (k + 1) → ℝ :=
        fun st p ↦
          if st.1 = 0 ∧ st.2 ≤ S k then
            if outerStateStep ℓ δ η 0 τ k st p = (0, p.2 (τ k)) ∧ p.2 (τ k) ≤ S (k + 1)
            then 0 else 1
          else 0
      have hbadO_meas : Measurable (Function.uncurry badO) := by
        let QO := (EuclideanSpace ℝ (Fin 1) × ℕ) × OuterX 1 ℕ (k + 1)
        have hc1 : MeasurableSet {q : QO | q.1.1 = 0 ∧ q.1.2 ≤ S k} := by
          have heq : {q : QO | q.1.1 = 0 ∧ q.1.2 ≤ S k} =
              {q : QO | q.1.1 = 0} ∩ {q : QO | q.1.2 ≤ S k} := by ext q; rfl
          rw [heq]
          exact ((measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 1))).preimage
            (measurable_fst.comp measurable_fst)).inter
            ((MeasurableSet.of_discrete (s := {n : ℕ | n ≤ S k})).preimage
              (measurable_snd.comp measurable_fst))
        have hc2 : MeasurableSet
            {q : QO | outerStateStep ℓ δ η 0 τ k q.1 q.2 = (0, q.2.2 (τ k)) ∧
              q.2.2 (τ k) ≤ S (k + 1)} := by
          have hm_step : Measurable fun q : QO ↦ (outerStateStep ℓ δ η 0 τ k q.1 q.2).1 :=
            measurable_fst.comp (measurable_outerStateStep hBdd.measurable_uncurry δ η 0 τ k)
          have hm_z : Measurable fun q : QO ↦ q.2.2 (τ k) :=
            (measurable_pi_apply (τ k)).comp (measurable_snd.comp measurable_snd)
          have hpair_eq :
              {q : QO | outerStateStep ℓ δ η 0 τ k q.1 q.2 = (0, q.2.2 (τ k)) ∧
                q.2.2 (τ k) ≤ S (k + 1)} =
              {q : QO | (outerStateStep ℓ δ η 0 τ k q.1 q.2).1 = 0} ∩
                {q : QO | q.2.2 (τ k) ≤ S (k + 1)} := by
            ext q; simp [outerStateStep_def]
          rw [hpair_eq]
          exact ((measurableSet_singleton 0).preimage hm_step).inter
            ((MeasurableSet.of_discrete (s := {n : ℕ | n ≤ S (k + 1)})).preimage hm_z)
        refine Measurable.ite hc1 ?_ measurable_const
        exact Measurable.ite hc2 measurable_const measurable_const
      have hbadO_bdd : ∃ C : ℝ, ∀ st p, |badO st p| ≤ C :=
        ⟨1, fun st p ↦ by dsimp [badO]; split_ifs <;> norm_num⟩
      have hdis := disintegrate_outerEpoch (Measure.dirac (0, 0)) hSmoothK ℓ
        hBdd.measurable_uncurry δ η 0 τ k hbadO_meas hbadO_bdd
      have hinnerO_zero (θ : EuclideanSpace ℝ (Fin 1)) (z₀ : ℕ) :
          ∫ p, badO (θ, z₀) p
            ∂outerEpochKernel hSmoothK ℓ hBdd.measurable_uncurry δ η 0 τ k (θ, z₀) = 0 := by
        by_cases hst : θ = 0 ∧ z₀ ≤ S k
        · rcases hst with ⟨rfl, hz₀⟩
          have hint_epoch : Integrable (fun p ↦ badO (0, z₀) p)
              (outerEpochKernel hSmoothK ℓ hBdd.measurable_uncurry δ η 0 τ k (0, z₀)) :=
            Integrable.of_bound
              (hbadO_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun p ↦ by dsimp [badO]; split_ifs <;> norm_num)
          rw [integral_outerEpochKernel hSmoothK ℓ hBdd.measurable_uncurry δ η 0 τ k 0 z₀
            hint_epoch]
          have hu_zero (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
              ∫ zSeq, badO (0, z₀) (u, zSeq)
                ∂innerTrajKernel hSmoothK ℓ hBdd.measurable_uncurry
                  (δ k) (η k) 0 (τ k) (0, u, z₀) = 0 := by
            refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ ℝ)
            filter_upwards [hinner_step k hkT u z₀ hz₀ (τ k) le_rfl] with zSeq ⟨hzτ, hitτ⟩
            have hS_succ : zSeq (τ k) ≤ S (k + 1) := by
              simpa [S, Finset.sum_range_succ] using hzτ.trans (Nat.add_le_add_right hz₀ (τ k))
            simp [badO, hz₀, outerStateStep_def, hitτ, hS_succ]
          simp_rw [hu_zero, integral_zero]
        · refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ))
            (Filter.Eventually.of_forall fun p ↦ ?_)).trans (integral_zero _ ℝ)
          dsimp [badO]
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hst]
      simp_rw [hinnerO_zero, integral_zero] at hdis
      have hP_eq : P = dfoTrajectoryMeasureOfLaw (Measure.dirac (0, 0)) hSmoothK ℓ
          hBdd.measurable_uncurry δ η 0 τ :=
        dfoTrajectoryMeasure_eq_ofLaw hSmoothK ℓ hBdd.measurable_uncurry δ η 0 τ 0 0
      rw [← hP_eq] at hdis
      have hobsO_meas : Measurable fun ω : Π n, OuterX 1 ℕ n ↦
          badO (dfoTheta ℓ δ η 0 τ k ω, dfoState ℓ δ η 0 τ k ω) (ω (k + 1)) :=
        hbadO_meas.comp (((dfoTheta_measurable hBdd.measurable_uncurry δ η 0 τ k).prodMk
          (dfoState_measurable hBdd.measurable_uncurry δ η 0 τ k)).prodMk
            (measurable_pi_apply (k + 1)))
      have hbadO_ae : ∀ᵐ ω ∂P,
          badO (dfoTheta ℓ δ η 0 τ k ω, dfoState ℓ δ η 0 τ k ω) (ω (k + 1)) = 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae ?_ ?_).mp hdis
        · exact Filter.Eventually.of_forall fun ω ↦ by dsimp [badO]; split_ifs <;> norm_num
        · exact Integrable.of_bound hobsO_meas.aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun ω ↦ by dsimp [badO]; split_ifs <;> norm_num)
      filter_upwards [ih (Nat.le_of_succ_le hk), hbadO_ae] with ω ⟨hθk, hzk⟩ hbω
      have hstep_ok :
          outerStateStep ℓ δ η 0 τ k (dfoTheta ℓ δ η 0 τ k ω, dfoState ℓ δ η 0 τ k ω) (ω (k + 1)) =
            (0, (ω (k + 1)).2 (τ k)) ∧ (ω (k + 1)).2 (τ k) ≤ S (k + 1) := by
        by_contra hnot
        have : badO (dfoTheta ℓ δ η 0 τ k ω, dfoState ℓ δ η 0 τ k ω) (ω (k + 1)) = 1 := by
          dsimp [badO]
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hθk, hzk⟩ hc,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot]
        linarith
      have hθ_succ : dfoTheta ℓ δ η 0 τ (k + 1) ω = 0 := by
        rw [dfoTheta_succ, dfoEpochSum_def, ← epochIterate_tau_eq_sub_smul_epochGradSum]
        have := congrArg Prod.fst hstep_ok.1
        simpa [outerStateStep_def, dfoDir_def, dfoInnerZ_def] using this
      exact ⟨hθ_succ, by simpa [dfoState_succ, dfoInnerZ_def] using hstep_ok.2⟩
  have hgrad0 : gradient (perfRisk ℓ D) 0 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    simpa using (hasGradientAt_perfRisk_sin hperf 0).gradient
  have havg_eq : avgGradNormSq P ℓ D δ η 0 τ T_hor = 1 := by
    rw [avgGradNormSq_def, gradNormSqSum_def]
    have hterm (k : ℕ) (hk : k ∈ Finset.range (T_hor + 1)) :
        ∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η 0 τ k ω)‖ ^ 2 ∂P = 1 := by
      have hk_le : k ≤ T_hor + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans
        (Nat.le_succ _)
      have hcongr : ∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η 0 τ k ω)‖ ^ 2 ∂P =
          ∫ _ : (n : ℕ) → OuterX 1 ℕ n, (1 : ℝ) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [houter_ae k hk_le] with ω hω
        simp [hω.1, hgrad0]
      rw [hcongr, integral_const, probReal_univ, one_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hpos : (0 : ℝ) < 1 + (T_hor : ℝ) := by positivity
    push_cast
    field_simp [hpos.ne']
    ring
  change (1 / 2 : ℝ) < avgGradNormSq P ℓ D δ η 0 τ T_hor
  rw [havg_eq]
  norm_num

end Papers.arxiv_2310_05792
