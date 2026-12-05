module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarit Khirirat, Eduard Gorbunov, Samuel
   Horváth, Rustem Islamov, Fakhri Karray, Peter Richtárik, "Clip21: Error Feedback for Gradient
   Clipping", arXiv:2305.18929 (v1), https://arxiv.org/abs/2305.18929. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import Papers.arxiv_2305_18929.DPClipLyapunov

/-!
# DP-Clip21-GD Stochastic Lyapunov Convergence and Utility Guarantees

Canonical Euclidean Gaussian vector and trajectory laws, Borel measurability and integrability of
`DP-Clip21-GD` states and Lyapunov potentials, expected one-step Lyapunov contraction, multi-step
horizon utility bounds, and intended-domain non-vacuity instantiation (`arXiv:2305.18929v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_18929.dpClip21GaussianVecMeasure`,
  `Papers.arxiv_2305_18929.dpClip21GaussianTrajMeasure`,
  `Papers.arxiv_2305_18929.integral_norm_sq_dpClip21GaussianVecMeasure`,
  `Papers.arxiv_2305_18929.integral_norm_clip_sq_dpClip21GaussianVecMeasure`,
  `Papers.arxiv_2305_18929.integral_norm_clip_sq_dpClip21GaussianTrajMeasure`: isotropic
  Euclidean Gaussian vector and trajectory laws with clipped second-moment bound `min (ν^2) (σ^2)`.
* `Papers.arxiv_2305_18929.measurable_dpClip21State`,
  `Papers.arxiv_2305_18929.measurable_dpClip21Iter`,
  `Papers.arxiv_2305_18929.measurable_dpClip21Vel`,
  `Papers.arxiv_2305_18929.measurable_dpClip21Lyapunov`,
  `Papers.arxiv_2305_18929.integrable_dpClip21Lyapunov_of_le`: Borel measurability and finite
  measure integrability of `DP-Clip21-GD` states and Lyapunov potentials.
* `Papers.arxiv_2305_18929.dpClip21AvgObj`, `Papers.arxiv_2305_18929.dpClip21Beta1`,
  `Papers.arxiv_2305_18929.dpClip21Beta2`,
  `Papers.arxiv_2305_18929.dpClip21_expected_step_descent`,
  `Papers.arxiv_2305_18929.dpClip21_expected_step_descent_explicit`,
  `Papers.arxiv_2305_18929.dpClip21_gaussian_step_descent`,
  `Papers.arxiv_2305_18929.dpClip21_gaussian_step_descent_explicit`: empirical objective,
  stepsize constants `β₁, β₂`, and expected one-step Lyapunov contraction.
* `Papers.arxiv_2305_18929.dpClip21_unroll_contraction`,
  `Papers.arxiv_2305_18929.dpClip21_gaussian_utility_convergence`,
  `Papers.arxiv_2305_18929.dpClip21_gaussian_utility_convergence_explicit`,
  `Papers.arxiv_2305_18929.dpClip21_gaussian_utility_sigmaMin`,
  `Papers.arxiv_2305_18929.dpClip21_gaussian_utility_sigmaMin_explicit`,
  `Papers.arxiv_2305_18929.dpClip21_utility_sigmaMin_eq_contradiction`,
  `Papers.arxiv_2305_18929.dpClip21_gaussian_utility_sigmaMin_of_private`,
  `Papers.arxiv_2305_18929.dpClip21_gaussian_utility_sigmaMin_explicit_of_private`,
  `Papers.arxiv_2305_18929.dpClip21_utility_nonvacuity_witness`: horizon utility bounds and
  concrete 2-worker, 2D active-clipping non-vacuity witness under private parameters.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`):
* Appendix L (`thm:DPclipEF21_utility`, `\eqref{eq:stepsize_DP_clipped_EF21}`) and Appendix P
  (`\eqref{eq:descentIneq_DP_clipped_EF21_utility}`, lines 2218–2229): `dpClip21Beta1`,
  `dpClip21Beta2`, `dpClip21_unroll_contraction`, `dpClip21_gaussian_utility_convergence`,
  `dpClip21_gaussian_utility_convergence_explicit`, `dpClip21_gaussian_utility_sigmaMin`,
  `dpClip21_gaussian_utility_sigmaMin_explicit`, `dpClip21_utility_sigmaMin_eq_contradiction`,
  `dpClip21_gaussian_utility_sigmaMin_of_private`,
  `dpClip21_gaussian_utility_sigmaMin_explicit_of_private`.
* Appendix M (`thm:DP-clippedEF21`, `\eqref{eq:descentIneq_DP_clipped_EF21}`) and Appendix N.2
  (`\eqref{eq:DP_DescentIneq_final_Case1}`): `dpClip21GaussianVecMeasure`,
  `dpClip21GaussianTrajMeasure`, `dpClip21_expected_step_descent`,
  `dpClip21_expected_step_descent_explicit`, `dpClip21_gaussian_step_descent`,
  `dpClip21_gaussian_step_descent_explicit`.

## Formalization Notes

* Both `thm:DP-clippedEF21` and `thm:DPclipEF21_utility` inherit the implicit third stepsize
  branch `γ ≤ φ_0 / (B - τ / 2)^2` in `\eqref{eq:stepsize_DP_clipped_EF21}` (`DPClipClaims`) and
  the Case-2 Lyapunov omission in Appendix N.2 (`DPClipLyapunov`). Both results are proved under
  `B ≤ τ ∨ γ * (B - τ / 2)^2 ≤ F_0` and under `2 * LMax * γ * max 0 (B - τ / 2) ≤ τ / 8`.
* Because `δ ≤ exp (-ε / 8)` forces `6 * τ^2 < σ_min^2(K)` while the utility noise-radius cap
  forces `ν ≤ τ / 4` (`dpClip21_utility_sigmaMin_eq_contradiction`), the privacy-calibrated utility
  theorems assume `min (ν^2) (σ^2) ≤ σ_min^2(K)` (or deduce it automatically in the `_of_private`
  theorems when `δ ≤ exp (-ε / 8)`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

private lemma integrable_of_nonneg_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {g : Ω → ℝ} {M : ℝ} (hg : Measurable g) (h0 : ∀ ω, 0 ≤ g ω)
    (hM : ∀ ω, g ω ≤ M) : Integrable g P :=
  Integrable.of_bound hg.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (h0 ω)]; exact hM ω)

private lemma drop_vel_integral {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {A B C γ : ℝ} {v : Ω → E} (hγ : 0 ≤ γ)
    (h : A ≤ B - (γ / 4) * (∫ ω, ‖v ω‖ ^ 2 ∂P) + C) : A ≤ B + C := by
  have hnn : 0 ≤ (γ / 4) * ∫ ω, ‖v ω‖ ^ 2 ∂P :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

/-! ### Canonical Euclidean Gaussian noise and trajectory measures -/

section GaussianMeasures

/-- Isotropic zero-mean Gaussian measure `𝒩(0, (σ^2 / d) I_d)` on `EuclideanSpace ℝ (Fin d)`. -/
def dpClip21GaussianVecMeasure (d : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (σ ^ 2 / d).toNNReal).map (WithLp.toLp 2)

theorem dpClip21GaussianVecMeasure_def (d : ℕ) (σ : ℝ) :
    dpClip21GaussianVecMeasure d σ =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (σ ^ 2 / d).toNNReal).map (WithLp.toLp 2) := by
  rfl

/-- `dpClip21GaussianVecMeasure d σ` is a probability measure for all `d : ℕ` and `σ : ℝ`. -/
instance isProbabilityMeasure_dpClip21GaussianVecMeasure (d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (dpClip21GaussianVecMeasure d σ) := by
  rw [dpClip21GaussianVecMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable).mpr inferInstance

private lemma integrable_coord_sq_gaussianPi (d : ℕ) (σ : ℝ) (j : Fin d) :
    Integrable (fun y : Fin d → ℝ ↦ (y j) ^ 2)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (σ ^ 2 / d).toNNReal) := by
  have h1d : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 (σ ^ 2 / d).toNNReal) :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
  exact ((measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 (σ ^ 2 / d).toNNReal)
    j).integrable_comp h1d.aestronglyMeasurable).mpr h1d

private lemma integrable_norm_sq_dpClip21GaussianVecMeasure (d : ℕ) (σ : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (dpClip21GaussianVecMeasure d σ) := by
  rw [dpClip21GaussianVecMeasure_def]
  refine (integrable_map_measure (by fun_prop)
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable).mpr ?_
  rw [show ((fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) ∘ WithLp.toLp 2) =
      fun y : Fin d → ℝ ↦ ∑ j : Fin d, (y j) ^ 2 from
    funext fun y ↦ EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 y)]
  exact integrable_finsetSum Finset.univ fun j _ ↦ integrable_coord_sq_gaussianPi d σ j

/-- For `d > 0`, `𝔼[‖z‖ ^ 2] = σ ^ 2` under `dpClip21GaussianVecMeasure d σ`. -/
theorem integral_norm_sq_dpClip21GaussianVecMeasure {d : ℕ} (hd : 0 < d) (σ : ℝ) :
    ∫ z, ‖z‖ ^ 2 ∂dpClip21GaussianVecMeasure d σ = σ ^ 2 := by
  set v : ℝ≥0 := (σ ^ 2 / d).toNNReal
  set μPi := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  rw [dpClip21GaussianVecMeasure_def,
    integral_map (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable (by fun_prop)]
  simp only [EuclideanSpace.real_norm_sq_eq]
  change ∫ y : Fin d → ℝ, ∑ j : Fin d, (y j) ^ 2 ∂μPi = σ ^ 2
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_coord_sq_gaussianPi d σ j]
  have hcoord : ∀ j : Fin d, ∫ y : Fin d → ℝ, (y j) ^ 2 ∂μPi = σ ^ 2 / d := fun j ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 v) j
    have hcomp : ∫ y : Fin d → ℝ, (y j) ^ 2 ∂μPi = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v := by
      rw [← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable]
    rw [hcomp, TauCeti.Probability.integral_sq_gaussianReal,
      Real.coe_toNNReal _ (div_nonneg (sq_nonneg σ) hd_pos.le)]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hcoord j]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_pos.ne']

/-- Clipped second-moment bound `𝔼[‖clip ν ζ‖ ^ 2] ≤ min (ν^2) (σ^2)` on any probability space. -/
theorem integral_norm_clip_sq_le_min {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {ζ : Ω → E} {ν σ : ℝ} (hν : 0 ≤ ν) (hζ : Measurable ζ)
    (hζ_int : Integrable (fun ω ↦ ‖ζ ω‖ ^ 2) P) (hζ_var : ∫ ω, ‖ζ ω‖ ^ 2 ∂P ≤ σ ^ 2) :
    ∫ ω, ‖clip ν (ζ ω)‖ ^ 2 ∂P ≤ min (ν ^ 2) (σ ^ 2) := by
  have hbound_ν : ∀ ω, ‖clip ν (ζ ω)‖ ^ 2 ≤ ν ^ 2 := fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_clip_le hν (ζ ω)) 2
  have hint_clip := integrable_of_nonneg_le (P := P)
    ((((measurable_clip ν).comp hζ).norm).pow_const 2) (fun _ ↦ sq_nonneg _) hbound_ν
  refine le_min ((integral_mono hint_clip (integrable_const _) hbound_ν).trans_eq (by simp)) ?_
  exact (integral_mono hint_clip hζ_int fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_clip_le_norm hν (ζ ω)) 2).trans hζ_var

/-- For `d > 0` and `0 ≤ ν`, `𝔼[‖clip ν z‖ ^ 2] ≤ min (ν ^ 2) (σ ^ 2)` under the Gaussian law. -/
theorem integral_norm_clip_sq_dpClip21GaussianVecMeasure {d : ℕ} (hd : 0 < d) {ν : ℝ}
    (hν : 0 ≤ ν) (σ : ℝ) :
    ∫ z, ‖clip ν z‖ ^ 2 ∂dpClip21GaussianVecMeasure d σ ≤ min (ν ^ 2) (σ ^ 2) :=
  integral_norm_clip_sq_le_min hν measurable_id
    (integrable_norm_sq_dpClip21GaussianVecMeasure d σ)
    (integral_norm_sq_dpClip21GaussianVecMeasure hd σ).le

/-- Product trajectory measure on `ℕ → Fin n → EuclideanSpace ℝ (Fin d)` drawing independent
isotropic Gaussian vectors `dpClip21GaussianVecMeasure d σ` across iterations and workers. -/
def dpClip21GaussianTrajMeasure (n d : ℕ) (σ : ℝ) :
    Measure (ℕ → Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ dpClip21GaussianVecMeasure d σ

theorem dpClip21GaussianTrajMeasure_def (n d : ℕ) (σ : ℝ) :
    dpClip21GaussianTrajMeasure n d σ =
      Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ dpClip21GaussianVecMeasure d σ :=
  by rfl

/-- `dpClip21GaussianTrajMeasure n d σ` is a probability measure for all `n, d : ℕ` and `σ : ℝ`. -/
instance isProbabilityMeasure_dpClip21GaussianTrajMeasure (n d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (dpClip21GaussianTrajMeasure n d σ) := by
  rw [dpClip21GaussianTrajMeasure_def]; infer_instance

private lemma measurePreserving_eval_dpClip21GaussianTrajMeasure (n d : ℕ) (σ : ℝ) (k : ℕ)
    (i : Fin n) : MeasurePreserving (fun ζ : ℕ → Fin n → EuclideanSpace ℝ (Fin d) ↦ ζ k i)
      (dpClip21GaussianTrajMeasure n d σ) (dpClip21GaussianVecMeasure d σ) := by
  rw [dpClip21GaussianTrajMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin n ↦ dpClip21GaussianVecMeasure d σ) i).comp
    (measurePreserving_eval_infinitePi
      (μ := fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ dpClip21GaussianVecMeasure d σ) k)

private lemma integrable_norm_sq_dpClip21GaussianTrajMeasure (n d : ℕ) (σ : ℝ) (k : ℕ)
    (i : Fin n) : Integrable (fun ζ : ℕ → Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖ζ k i‖ ^ 2)
      (dpClip21GaussianTrajMeasure n d σ) := by
  have h1 := integrable_norm_sq_dpClip21GaussianVecMeasure d σ
  exact ((measurePreserving_eval_dpClip21GaussianTrajMeasure n d σ k i).integrable_comp
    h1.aestronglyMeasurable).mpr h1

private lemma integral_norm_sq_dpClip21GaussianTrajMeasure {n d : ℕ} (hd : 0 < d) (σ : ℝ) (k : ℕ)
    (i : Fin n) : ∫ ζ, ‖ζ k i‖ ^ 2 ∂dpClip21GaussianTrajMeasure n d σ = σ ^ 2 := by
  have hmp := measurePreserving_eval_dpClip21GaussianTrajMeasure n d σ k i
  rw [← integral_norm_sq_dpClip21GaussianVecMeasure hd σ, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (by fun_prop)]

/-- Marginal clipped second-moment bound `𝔼[‖clip ν (ζ k i)‖ ^ 2] ≤ min (ν^2) (σ^2)` under
`dpClip21GaussianTrajMeasure n d σ`. -/
theorem integral_norm_clip_sq_dpClip21GaussianTrajMeasure {n d : ℕ} (hd : 0 < d) {ν : ℝ}
    (hν : 0 ≤ ν) (σ : ℝ) (k : ℕ) (i : Fin n) :
    ∫ ζ, ‖clip ν (ζ k i)‖ ^ 2 ∂dpClip21GaussianTrajMeasure n d σ ≤ min (ν ^ 2) (σ ^ 2) :=
  integral_norm_clip_sq_le_min hν ((measurable_pi_apply i).comp (measurable_pi_apply k))
    (integrable_norm_sq_dpClip21GaussianTrajMeasure n d σ k i)
    (integral_norm_sq_dpClip21GaussianTrajMeasure hd σ k i).le

end GaussianMeasures

/-! ### Borel measurability and integrability of states and Lyapunov potentials -/

section MeasurabilityAndIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

private lemma measurable_dpClip21Iter_and_vel {n : ℕ} {f : Fin n → E → ℝ} {L_i : Fin n → ℝ}
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (γ τ ν : ℝ) (x₀ : E) (vInit : Fin n → E) (k : ℕ) :
    Measurable (fun ζ : ℕ → Fin n → E ↦ dpClip21Iter f γ τ ν x₀ vInit ζ k) ∧
      ∀ i : Fin n, Measurable (fun ζ : ℕ → Fin n → E ↦ dpClip21Vel f γ τ ν x₀ vInit ζ k i) := by
  induction k with
  | zero =>
      refine ⟨by simpa only [dpClip21Iter_zero] using measurable_const, fun i ↦ ?_⟩
      simp only [dpClip21Vel_zero]
      exact measurable_const.add
        ((measurable_clip ν).comp ((measurable_pi_apply i).comp (measurable_pi_apply 0)))
  | succ k ih =>
      obtain ⟨hm_iter, hm_vel⟩ := ih
      have hm_avg : Measurable (fun ζ : ℕ → Fin n → E ↦ dpClip21AvgVel f γ τ ν x₀ vInit ζ k) := by
        simp only [dpClip21AvgVel_def]
        exact (Finset.measurable_sum Finset.univ fun j _ ↦ hm_vel j).const_smul (n : ℝ)⁻¹
      have hm_next :
          Measurable (fun ζ : ℕ → Fin n → E ↦ dpClip21Iter f γ τ ν x₀ vInit ζ (k + 1)) := by
        simp only [dpClip21Iter_succ]; exact hm_iter.sub (hm_avg.const_smul γ)
      refine ⟨hm_next, fun i ↦ ?_⟩
      simp only [dpClip21Vel_succ_apply]
      exact (hm_vel i).add ((measurable_clip τ).comp
        (((hf_i i).continuous_grad.measurable.comp hm_next).sub (hm_vel i))) |>.add
        ((measurable_clip ν).comp ((measurable_pi_apply i).comp (measurable_pi_apply (k + 1))))

/-- Borel measurability of the coupled `DP-Clip21-GD` state `dpClip21State` in `ζ`. -/
theorem measurable_dpClip21State {n : ℕ} {f : Fin n → E → ℝ} {L_i : Fin n → ℝ}
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (γ τ ν : ℝ) (x₀ : E) (vInit : Fin n → E) (k : ℕ) :
    Measurable (fun ζ : ℕ → Fin n → E ↦ dpClip21State f γ τ ν x₀ vInit ζ k) := by
  obtain ⟨hm_iter, hm_vel⟩ := measurable_dpClip21Iter_and_vel hf_i γ τ ν x₀ vInit k
  have heq : (fun ζ : ℕ → Fin n → E ↦ dpClip21State f γ τ ν x₀ vInit ζ k) =
      fun ζ ↦ (dpClip21Iter f γ τ ν x₀ vInit ζ k, dpClip21Vel f γ τ ν x₀ vInit ζ k) :=
    funext fun ζ ↦ Prod.ext (dpClip21Iter_def f γ τ ν x₀ vInit ζ k).symm
      (dpClip21Vel_def f γ τ ν x₀ vInit ζ k).symm
  rw [heq]; exact hm_iter.prodMk (measurable_pi_iff.2 hm_vel)

/-- Borel measurability of the `DP-Clip21-GD` model iterate `dpClip21Iter` in `ζ`. -/
theorem measurable_dpClip21Iter {n : ℕ} {f : Fin n → E → ℝ} {L_i : Fin n → ℝ}
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (γ τ ν : ℝ) (x₀ : E) (vInit : Fin n → E) (k : ℕ) :
    Measurable (fun ζ : ℕ → Fin n → E ↦ dpClip21Iter f γ τ ν x₀ vInit ζ k) :=
  (measurable_dpClip21Iter_and_vel hf_i γ τ ν x₀ vInit k).1

/-- Borel measurability of the per-worker control variate `dpClip21Vel` in `ζ`. -/
theorem measurable_dpClip21Vel {n : ℕ} {f : Fin n → E → ℝ} {L_i : Fin n → ℝ}
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (γ τ ν : ℝ) (x₀ : E) (vInit : Fin n → E) (k : ℕ) (i : Fin n) :
    Measurable (fun ζ : ℕ → Fin n → E ↦ dpClip21Vel f γ τ ν x₀ vInit ζ k i) :=
  (measurable_dpClip21Iter_and_vel hf_i γ τ ν x₀ vInit k).2 i

private lemma measurable_dpClip21AvgVel {n : ℕ} {f : Fin n → E → ℝ} {L_i : Fin n → ℝ}
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (γ τ ν : ℝ) (x₀ : E) (vInit : Fin n → E) (k : ℕ) :
    Measurable (fun ζ : ℕ → Fin n → E ↦ dpClip21AvgVel f γ τ ν x₀ vInit ζ k) := by
  simp only [dpClip21AvgVel_def]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_dpClip21Vel hf_i γ τ ν x₀ vInit k i).const_smul (n : ℝ)⁻¹

/-- Borel measurability of the `DP-Clip21-GD` Lyapunov potential `dpClip21Lyapunov` in `ζ`. -/
theorem measurable_dpClip21Lyapunov {n : ℕ} {f : Fin n → E → ℝ} {L_i : Fin n → ℝ}
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (fStar γ τ ν η : ℝ) (x₀ : E) (vInit : Fin n → E) (k : ℕ) :
    Measurable (fun ζ : ℕ → Fin n → E ↦ dpClip21Lyapunov f fStar γ τ ν η x₀ vInit ζ k) := by
  simp only [dpClip21Lyapunov_def]
  have hm_iter := measurable_dpClip21Iter hf_i γ τ ν x₀ vInit k
  have hm_obj := (Finset.measurable_sum Finset.univ fun i _ ↦
    (hf_i i).continuous.measurable.comp hm_iter).const_mul (n : ℝ)⁻¹
  have hm_err := (Finset.measurable_sum Finset.univ fun i _ ↦
    (((hf_i i).continuous_grad.measurable.comp hm_iter).sub
      (measurable_dpClip21Vel hf_i γ τ ν x₀ vInit k i)).norm.pow_const 2).const_mul (n : ℝ)⁻¹
  exact (hm_obj.sub measurable_const).add (hm_err.const_mul (2 * γ / η))

/-- Uniformly bounded non-negative `dpClip21Lyapunov` trajectories are integrable under any finite
measure `P`. -/
theorem integrable_dpClip21Lyapunov_of_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {n : ℕ} {f : Fin n → E → ℝ} {L_i : Fin n → ℝ}
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    {fStar γ τ ν η M : ℝ} {x₀ : E} {vInit : Fin n → E} {ζ : Ω → ℕ → Fin n → E}
    (hζ : Measurable ζ) (k : ℕ)
    (hbound : ∀ ω : Ω, 0 ≤ dpClip21Lyapunov f fStar γ τ ν η x₀ vInit (ζ ω) k ∧
      dpClip21Lyapunov f fStar γ τ ν η x₀ vInit (ζ ω) k ≤ M) :
    Integrable (fun ω : Ω ↦ dpClip21Lyapunov f fStar γ τ ν η x₀ vInit (ζ ω) k) P :=
  integrable_of_nonneg_le ((measurable_dpClip21Lyapunov hf_i fStar γ τ ν η x₀ vInit k).comp hζ)
    (fun ω ↦ (hbound ω).1) (fun ω ↦ (hbound ω).2)

end MeasurabilityAndIntegrability

/-! ### Empirical objective, stepsize constants, and expected one-step contraction -/

section ExpectedStepContraction

/-- Empirical average objective `f(x) = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x` of `DP-Clip21-GD`. -/
def dpClip21AvgObj {E : Type*} {n : ℕ} (f : Fin n → E → ℝ) (x : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i x

theorem dpClip21AvgObj_def {E : Type*} {n : ℕ} (f : Fin n → E → ℝ) :
    dpClip21AvgObj f = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := by rfl

@[simp, grind =]
theorem dpClip21AvgObj_apply {E : Type*} {n : ℕ} (f : Fin n → E → ℝ) (x : E) :
    dpClip21AvgObj f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := by rfl

/-- Quadratic stepsize coupling constant
`β₁ = (1 + 2 / η) * (1 - η) * (1 - η / 2) / η * (LMax / L) ^ 2` of `DP-Clip21-GD`. -/
def dpClip21Beta1 (η L LMax : ℝ) : ℝ :=
  (1 + 2 / η) * (1 - η) * (1 - η / 2) / η * (LMax / L) ^ 2

theorem dpClip21Beta1_def (η L LMax : ℝ) :
    dpClip21Beta1 η L LMax = (1 + 2 / η) * (1 - η) * (1 - η / 2) / η * (LMax / L) ^ 2 := by rfl

/-- Radical stepsize constant `β₂ = F₀ + G₀ * τ / (2 * √(2 * η) * LMax)` of `DP-Clip21-GD`. -/
def dpClip21Beta2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n : ℕ} (f : Fin n → E → ℝ) (fStar τ ν η LMax : ℝ) (x₀ : E) : ℝ :=
  (dpClip21AvgObj f x₀ - fStar) +
    dpClip21ResidualBound f τ ν x₀ * τ / (2 * Real.sqrt (2 * η) * LMax)

theorem dpClip21Beta2_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (f : Fin n → E → ℝ) (fStar τ ν η LMax : ℝ) (x₀ : E) :
    dpClip21Beta2 f fStar τ ν η LMax x₀ = (dpClip21AvgObj f x₀ - fStar) +
      dpClip21ResidualBound f τ ν x₀ * τ / (2 * Real.sqrt (2 * η) * LMax) := by rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

private lemma expected_step_from_pathwise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ} {L_i : Fin n → ℝ}
    {μ fStar γ τ ν σ : ℝ} {x₀ : E} (hτ : 0 < τ) (hν_pos : 0 < ν) (hγ_pos : 0 < γ) (hμ_pos : 0 < μ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * μ)) {ζ : Ω → ℕ → Fin n → E} (hζ : Measurable ζ)
    (hζ_int : ∀ k i, Integrable (fun ω ↦ ‖ζ ω k i‖ ^ 2) P)
    (hζ_var : ∀ k i, ∫ ω, ‖ζ ω k i‖ ^ 2 ∂P ≤ σ ^ 2)
    (hpath : let η := dpClip21Eta hn f τ x₀; ∀ ω k,
      (0 ≤ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k ∧
        dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k ≤
          dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) 0 + dpClip21NoiseConst η μ * ν ^ 2) ∧
      dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) (k + 1) ≤
        (1 - γ * μ) * dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k -
          (γ / 4) * ‖dpClip21AvgVel f γ τ ν x₀ 0 (ζ ω) k‖ ^ 2 +
          (2 * γ / η) * (1 + 2 / η) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖clip ν (ζ ω (k + 1) i)‖ ^ 2)) :
    (∀ k, Integrable (fun ω ↦ dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0
      (ζ ω) k) P) ∧
    ∀ k, ∫ ω, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 (ζ ω) (k + 1) ∂P ≤
      (1 - γ * μ) * ∫ ω, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 (ζ ω) k ∂P -
        (γ / 4) * ∫ ω, ‖dpClip21AvgVel f γ τ ν x₀ 0 (ζ ω) k‖ ^ 2 ∂P +
        (2 * (1 + 2 / dpClip21Eta hn f τ x₀) / dpClip21Eta hn f τ x₀) * γ * min (ν ^ 2) (σ ^ 2) :=
by
  set η := dpClip21Eta hn f τ x₀; set C := dpClip21NoiseConst η μ
  set φ₀_det := (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar) +
    (2 * γ / η) * (dpClip21ResidualBound f τ ν x₀) ^ 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hη_pos : 0 < η := dpClip21Eta_pos hn f hτ x₀
  have hη_le : η ≤ 1 := dpClip21Eta_le_one hn f hτ.le x₀
  have hγμ_le : γ * μ ≤ 1 := by
    have := (le_div_iff₀ (mul_pos (by norm_num) hμ_pos)).1 hγ_mu; linarith
  have hφ_ub_det : ∀ ω k, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k ≤ φ₀_det + C * ν ^ 2 :=
    fun ω k ↦ (hpath ω k).1.2.trans (by
      linarith [dpClip21Lyapunov_zero_le f (fStar := fStar) hγ_pos.le hτ.le hν_pos.le hη_pos x₀
        (ζ ω)])
  have hint_φ : ∀ k, Integrable (fun ω ↦ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k) P :=
    fun k ↦ integrable_dpClip21Lyapunov_of_le P hf_i hζ k fun ω ↦ ⟨(hpath ω k).1.1, hφ_ub_det ω k⟩
  refine ⟨hint_φ, fun k ↦ ?_⟩
  have hM_vel : ∀ ω, ‖dpClip21AvgVel f γ τ ν x₀ 0 (ζ ω) k‖ ^ 2 ≤ (4 / γ) *
      ((1 - γ * μ) * (φ₀_det + C * ν ^ 2) + (2 * γ / η) * (1 + 2 / η) * ν ^ 2) := fun ω ↦ by
    have hsum : ∑ i : Fin n, ‖clip ν (ζ ω (k + 1) i)‖ ^ 2 ≤ (n : ℝ) * ν ^ 2 :=
      (Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_clip_le hν_pos.le _) 2).trans_eq (by simp [nsmul_eq_mul])
    have hclip_ub : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖clip ν (ζ ω (k + 1) i)‖ ^ 2 ≤ ν ^ 2 :=
      (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)).trans_eq
        (by field_simp [hn_pos.ne'])
    have hv_le : (γ / 4) * ‖dpClip21AvgVel f γ τ ν x₀ 0 (ζ ω) k‖ ^ 2 ≤
        (1 - γ * μ) * (φ₀_det + C * ν ^ 2) + (2 * γ / η) * (1 + 2 / η) * ν ^ 2 := by
      linarith [(hpath ω k).2, (hpath ω (k + 1)).1.1,
        mul_le_mul_of_nonneg_left (hφ_ub_det ω k) (sub_nonneg.2 hγμ_le),
        mul_le_mul_of_nonneg_left hclip_ub (by positivity : 0 ≤ (2 * γ / η) * (1 + 2 / η))]
    have hc : (4 / γ) * ((γ / 4) * ‖dpClip21AvgVel f γ τ ν x₀ 0 (ζ ω) k‖ ^ 2) =
        ‖dpClip21AvgVel f γ τ ν x₀ 0 (ζ ω) k‖ ^ 2 := by field_simp [hγ_pos.ne']
    linarith [mul_le_mul_of_nonneg_left hv_le (by positivity : 0 ≤ 4 / γ)]
  have hint_vel : Integrable (fun ω ↦ ‖dpClip21AvgVel f γ τ ν x₀ 0 (ζ ω) k‖ ^ 2) P :=
    integrable_of_nonneg_le
      ((((measurable_dpClip21AvgVel hf_i γ τ ν x₀ 0 k).comp hζ).norm).pow_const 2)
      (fun _ ↦ sq_nonneg _) hM_vel
  have hint_clip : ∀ i : Fin n, Integrable (fun ω ↦ ‖clip ν (ζ ω (k + 1) i)‖ ^ 2) P := fun i ↦
    integrable_of_nonneg_le ((((measurable_clip ν).comp
      (((measurable_pi_apply i).comp (measurable_pi_apply (k + 1))).comp hζ)).norm).pow_const 2)
      (fun _ ↦ sq_nonneg _) fun _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_clip_le hν_pos.le _) 2
  have hint_t1 := (hint_φ k).const_mul (1 - γ * μ)
  have hint_t2 := hint_vel.const_mul (γ / 4)
  have hint_t3 := ((integrable_finsetSum Finset.univ fun i _ ↦ hint_clip i).const_mul
    (n : ℝ)⁻¹).const_mul ((2 * γ / η) * (1 + 2 / η))
  have hint_lhs : Integrable (fun ω ↦ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) (k + 1) +
      (γ / 4) * ‖dpClip21AvgVel f γ τ ν x₀ 0 (ζ ω) k‖ ^ 2) P := (hint_φ (k + 1)).add hint_t2
  have hint_rhs : Integrable (fun ω ↦ (1 - γ * μ) * dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k +
      (2 * γ / η) * (1 + 2 / η) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖clip ν (ζ ω (k + 1) i)‖ ^ 2)) P :=
    hint_t1.add hint_t3
  have hint_mono := integral_mono hint_lhs hint_rhs fun ω ↦ by linarith [(hpath ω k).2]
  rw [integral_add (hint_φ (k + 1)) hint_t2, integral_add hint_t1 hint_t3] at hint_mono
  simp only [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_clip i] at hint_mono
  have hle : ∑ i : Fin n, ∫ ω, ‖clip ν (ζ ω (k + 1) i)‖ ^ 2 ∂P ≤ (n : ℝ) * min (ν ^ 2) (σ ^ 2) :=
    (Finset.sum_le_sum fun i _ ↦ integral_norm_clip_sq_le_min hν_pos.le
      (((measurable_pi_apply i).comp (measurable_pi_apply (k + 1))).comp hζ)
      (hζ_int (k + 1) i) (hζ_var (k + 1) i)).trans_eq (by simp [nsmul_eq_mul])
  have hsum_clip : (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖clip ν (ζ ω (k + 1) i)‖ ^ 2 ∂P ≤
      min (ν ^ 2) (σ ^ 2) :=
    (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hn_pos.le)).trans_eq (by field_simp [hn_pos.ne'])
  have hm_noise := mul_le_mul_of_nonneg_left hsum_clip
    (by positivity : 0 ≤ (2 * γ / η) * (1 + 2 / η))
  have hcoef_eq : (2 * γ / η) * (1 + 2 / η) = (2 * (1 + 2 / η) / η) * γ := by ring
  rw [hcoef_eq] at hint_mono hm_noise; linarith

/-- General stochastic convergence theorem for `DP-Clip21-GD` under `B ≤ τ ∨ γ * (B - τ/2)^2 ≤ F₀`
on any probability space `(Ω, P)` whose noise coordinates have second moment at most `σ ^ 2`. -/
theorem dpClip21_expected_step_descent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ} {L_i : Fin n → ℝ}
    {L LMax μ fStar γ τ ν σ : ℝ} {x₀ : E} (hL : 0 < L) (hLMax_pos : 0 < LMax) (hτ : 0 < τ)
    (hν_pos : 0 < ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L * dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ) + 2)))
    (hγ_pos : 0 < γ) (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    {ζ : Ω → ℕ → Fin n → E} (hζ : Measurable ζ)
    (hζ_int : ∀ k i, Integrable (fun ω ↦ ‖ζ ω k i‖ ^ 2) P)
    (hζ_var : ∀ k i, ∫ ω, ‖ζ ω k i‖ ^ 2 ∂P ≤ σ ^ 2)
    (hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * μ)) (hγ_LMax : γ ≤ 2 * μ / LMax ^ 2)
    (hγ_B : dpClip21MaxGradNorm hn f x₀ ≤ τ ∨
      γ * (dpClip21MaxGradNorm hn f x₀ - τ / 2) ^ 2 ≤ dpClip21AvgObj f x₀ - fStar)
    (hγ_quad : γ ≤ (1 - 1 / Real.sqrt 2) /
      (L * (1 + Real.sqrt (1 + 8 * dpClip21Beta1 (dpClip21Eta hn f τ x₀) L LMax))))
    (hγ_rad : γ ≤ τ ^ 2 / (64 * LMax ^ 2 * (Real.sqrt (dpClip21AvgObj f x₀ - fStar) +
      Real.sqrt (dpClip21Beta2 f fStar τ ν (dpClip21Eta hn f τ x₀) LMax x₀)) ^ 2)) :
    let η := dpClip21Eta hn f τ x₀; let C := dpClip21NoiseConst η μ
    (∀ ω k, 0 ≤ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k ∧
      dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k ≤
        dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) 0 + C * ν ^ 2) ∧
    (∀ k, Integrable (fun ω ↦ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k) P) ∧
    (∀ k, ∫ ω, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) (k + 1) ∂P ≤
      (1 - γ * μ) * ∫ ω, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k ∂P -
        (γ / 4) * ∫ ω, ‖dpClip21AvgVel f γ τ ν x₀ 0 (ζ ω) k‖ ^ 2 ∂P +
        (2 * (1 + 2 / η) / η) * γ * min (ν ^ 2) (σ ^ 2)) ∧
    (∀ k, ∫ ω, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) (k + 1) ∂P ≤
      (1 - γ * μ) * ∫ ω, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k ∂P +
        (2 * (1 + 2 / η) / η) * γ * min (ν ^ 2) (σ ^ 2)) := by
  intro η C
  rw [dpClip21AvgObj_def] at hf hPL; rw [dpClip21AvgObj_apply] at hγ_B
  rw [dpClip21Beta1_def] at hγ_quad; rw [dpClip21Beta2_def, dpClip21AvgObj_apply] at hγ_rad
  have hpw := fun ω ↦ dpClip21_pathwise_descent hn hL hLMax_pos hτ hν_pos hν_le hγ_pos hf_i hLMax
    hf hPL (ζ ω) hγ_mu hγ_LMax hγ_B hγ_quad hγ_rad
  have hexp := expected_step_from_pathwise P hn hτ hν_pos hγ_pos hPL.pos hf_i hγ_mu hζ hζ_int
    hζ_var fun ω k ↦ ⟨(hpw ω k).1, (hpw ω k).2.2.2.2⟩
  exact ⟨fun ω k ↦ (hpw ω k).1, hexp.1, hexp.2, fun k ↦ drop_vel_integral hγ_pos.le (hexp.2 k)⟩

/-- General stochastic convergence theorem for `DP-Clip21-GD` under the explicit stepsize condition
`2 * LMax * γ * max 0 (B - τ / 2) ≤ τ / 8`. -/
theorem dpClip21_expected_step_descent_explicit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ} {L_i : Fin n → ℝ}
    {L LMax μ fStar γ τ ν σ : ℝ} {x₀ : E} (hL : 0 < L) (hLMax_pos : 0 < LMax) (hτ : 0 < τ)
    (hν_pos : 0 < ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L * dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ) + 2)))
    (hγ_pos : 0 < γ) (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    {ζ : Ω → ℕ → Fin n → E} (hζ : Measurable ζ)
    (hζ_int : ∀ k i, Integrable (fun ω ↦ ‖ζ ω k i‖ ^ 2) P)
    (hζ_var : ∀ k i, ∫ ω, ‖ζ ω k i‖ ^ 2 ∂P ≤ σ ^ 2)
    (hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * μ)) (hγ_LMax : γ ≤ 2 * μ / LMax ^ 2)
    (hγ_B : 2 * LMax * γ * max 0 (dpClip21MaxGradNorm hn f x₀ - τ / 2) ≤ τ / 8)
    (hγ_quad : γ ≤ (1 - 1 / Real.sqrt 2) /
      (L * (1 + Real.sqrt (1 + 8 * dpClip21Beta1 (dpClip21Eta hn f τ x₀) L LMax))))
    (hγ_rad : γ ≤ τ ^ 2 / (64 * LMax ^ 2 * (Real.sqrt (dpClip21AvgObj f x₀ - fStar) +
      Real.sqrt (dpClip21Beta2 f fStar τ ν (dpClip21Eta hn f τ x₀) LMax x₀)) ^ 2)) :
    let η := dpClip21Eta hn f τ x₀; let C := dpClip21NoiseConst η μ
    (∀ ω k, 0 ≤ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k ∧
      dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k ≤
        dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) 0 + C * ν ^ 2) ∧
    (∀ k, Integrable (fun ω ↦ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k) P) ∧
    (∀ k, ∫ ω, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) (k + 1) ∂P ≤
      (1 - γ * μ) * ∫ ω, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k ∂P -
        (γ / 4) * ∫ ω, ‖dpClip21AvgVel f γ τ ν x₀ 0 (ζ ω) k‖ ^ 2 ∂P +
        (2 * (1 + 2 / η) / η) * γ * min (ν ^ 2) (σ ^ 2)) ∧
    (∀ k, ∫ ω, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) (k + 1) ∂P ≤
      (1 - γ * μ) * ∫ ω, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 (ζ ω) k ∂P +
        (2 * (1 + 2 / η) / η) * γ * min (ν ^ 2) (σ ^ 2)) := by
  intro η C
  rw [dpClip21AvgObj_def] at hf hPL; rw [dpClip21Beta1_def] at hγ_quad
  rw [dpClip21Beta2_def, dpClip21AvgObj_apply] at hγ_rad
  have hpw := fun ω ↦ dpClip21_pathwise_descent_explicit hn hL hLMax_pos hτ hν_pos hν_le hγ_pos
    hf_i hLMax hf hPL (ζ ω) hγ_mu hγ_LMax hγ_B hγ_quad hγ_rad
  have hexp := expected_step_from_pathwise P hn hτ hν_pos hγ_pos hPL.pos hf_i hγ_mu hζ hζ_int
    hζ_var fun ω k ↦ ⟨(hpw ω k).1, (hpw ω k).2.2.2.2⟩
  exact ⟨fun ω k ↦ (hpw ω k).1, hexp.1, hexp.2, fun k ↦ drop_vel_integral hγ_pos.le (hexp.2 k)⟩

end ExpectedStepContraction

/-! ### Specialization to canonical Gaussian trajectories and horizon utility bounds -/

section GaussianConvergenceAndUtility

/-- Expected one-step Lyapunov contraction under `dpClip21GaussianTrajMeasure` and
`B ≤ τ ∨ γ * (B - τ / 2) ^ 2 ≤ F₀`. -/
theorem dpClip21_gaussian_step_descent {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L_i : Fin n → ℝ} {L LMax μ fStar γ τ ν : ℝ}
    (σ : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)} (hL : 0 < L) (hLMax_pos : 0 < LMax) (hτ : 0 < τ)
    (hν_pos : 0 < ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L * dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ) + 2)))
    (hγ_pos : 0 < γ) (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * μ)) (hγ_LMax : γ ≤ 2 * μ / LMax ^ 2)
    (hγ_B : dpClip21MaxGradNorm hn f x₀ ≤ τ ∨
      γ * (dpClip21MaxGradNorm hn f x₀ - τ / 2) ^ 2 ≤ dpClip21AvgObj f x₀ - fStar)
    (hγ_quad : γ ≤ (1 - 1 / Real.sqrt 2) /
      (L * (1 + Real.sqrt (1 + 8 * dpClip21Beta1 (dpClip21Eta hn f τ x₀) L LMax))))
    (hγ_rad : γ ≤ τ ^ 2 / (64 * LMax ^ 2 * (Real.sqrt (dpClip21AvgObj f x₀ - fStar) +
      Real.sqrt (dpClip21Beta2 f fStar τ ν (dpClip21Eta hn f τ x₀) LMax x₀)) ^ 2)) :
    let η := dpClip21Eta hn f τ x₀; let C := dpClip21NoiseConst η μ
    let P := dpClip21GaussianTrajMeasure n d σ
    (∀ ζ k, 0 ≤ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ∧
      dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ≤
        dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ 0 + C * ν ^ 2) ∧
    (∀ k, Integrable (fun ζ ↦ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k) P) ∧
    (∀ k, ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ (k + 1) ∂P ≤
      (1 - γ * μ) * ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ∂P -
        (γ / 4) * ∫ ζ, ‖dpClip21AvgVel f γ τ ν x₀ 0 ζ k‖ ^ 2 ∂P +
        (2 * (1 + 2 / η) / η) * γ * min (ν ^ 2) (σ ^ 2)) ∧
    (∀ k, ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ (k + 1) ∂P ≤
      (1 - γ * μ) * ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ∂P +
        (2 * (1 + 2 / η) / η) * γ * min (ν ^ 2) (σ ^ 2)) :=
  dpClip21_expected_step_descent (dpClip21GaussianTrajMeasure n d σ) hn hL hLMax_pos hτ hν_pos
    hν_le hγ_pos hf_i hLMax hf hPL measurable_id
    (integrable_norm_sq_dpClip21GaussianTrajMeasure n d σ)
    (fun k i ↦ (integral_norm_sq_dpClip21GaussianTrajMeasure hd σ k i).le)
    hγ_mu hγ_LMax hγ_B hγ_quad hγ_rad

/-- Expected one-step Lyapunov contraction under `dpClip21GaussianTrajMeasure` and
`2 * LMax * γ * max 0 (B - τ / 2) ≤ τ / 8`. -/
theorem dpClip21_gaussian_step_descent_explicit {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L_i : Fin n → ℝ} {L LMax μ fStar γ τ ν : ℝ}
    (σ : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)} (hL : 0 < L) (hLMax_pos : 0 < LMax) (hτ : 0 < τ)
    (hν_pos : 0 < ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L * dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ) + 2)))
    (hγ_pos : 0 < γ) (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * μ)) (hγ_LMax : γ ≤ 2 * μ / LMax ^ 2)
    (hγ_B : 2 * LMax * γ * max 0 (dpClip21MaxGradNorm hn f x₀ - τ / 2) ≤ τ / 8)
    (hγ_quad : γ ≤ (1 - 1 / Real.sqrt 2) /
      (L * (1 + Real.sqrt (1 + 8 * dpClip21Beta1 (dpClip21Eta hn f τ x₀) L LMax))))
    (hγ_rad : γ ≤ τ ^ 2 / (64 * LMax ^ 2 * (Real.sqrt (dpClip21AvgObj f x₀ - fStar) +
      Real.sqrt (dpClip21Beta2 f fStar τ ν (dpClip21Eta hn f τ x₀) LMax x₀)) ^ 2)) :
    let η := dpClip21Eta hn f τ x₀; let C := dpClip21NoiseConst η μ
    let P := dpClip21GaussianTrajMeasure n d σ
    (∀ ζ k, 0 ≤ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ∧
      dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ≤
        dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ 0 + C * ν ^ 2) ∧
    (∀ k, Integrable (fun ζ ↦ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k) P) ∧
    (∀ k, ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ (k + 1) ∂P ≤
      (1 - γ * μ) * ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ∂P -
        (γ / 4) * ∫ ζ, ‖dpClip21AvgVel f γ τ ν x₀ 0 ζ k‖ ^ 2 ∂P +
        (2 * (1 + 2 / η) / η) * γ * min (ν ^ 2) (σ ^ 2)) ∧
    (∀ k, ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ (k + 1) ∂P ≤
      (1 - γ * μ) * ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ∂P +
        (2 * (1 + 2 / η) / η) * γ * min (ν ^ 2) (σ ^ 2)) :=
  dpClip21_expected_step_descent_explicit (dpClip21GaussianTrajMeasure n d σ) hn hL hLMax_pos hτ
    hν_pos hν_le hγ_pos hf_i hLMax hf hPL measurable_id
    (integrable_norm_sq_dpClip21GaussianTrajMeasure n d σ)
    (fun k i ↦ (integral_norm_sq_dpClip21GaussianTrajMeasure hd σ k i).le)
    hγ_mu hγ_LMax hγ_B hγ_quad hγ_rad

/-- Finite-horizon unrolling of `E (k + 1) ≤ (1 - r) * E k + r * M` for `r ≤ 1` and `0 ≤ M`. -/
theorem dpClip21_unroll_contraction {E : ℕ → ℝ} {r M : ℝ} {K : ℕ} (hr1 : r ≤ 1) (hM : 0 ≤ M)
    (hstep : ∀ k < K, E (k + 1) ≤ (1 - r) * E k + r * M) :
    E K ≤ (1 - r) ^ K * E 0 + (1 - (1 - r) ^ K) * M ∧ E K ≤ (1 - r) ^ K * E 0 + M := by
  have h1mr : 0 ≤ 1 - r := sub_nonneg.2 hr1
  have hexact : E K ≤ (1 - r) ^ K * E 0 + (1 - (1 - r) ^ K) * M := by
    induction K with
    | zero => simp
    | succ k ih =>
        have hk := mul_le_mul_of_nonneg_left (ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)) h1mr
        have hlast := hstep k (Nat.lt_succ_self k)
        have halg : (1 - r) * ((1 - r) ^ k * E 0 + (1 - (1 - r) ^ k) * M) + r * M =
            (1 - r) ^ (k + 1) * E 0 + (1 - (1 - r) ^ (k + 1)) * M := by ring
        linarith
  refine ⟨hexact, hexact.trans ?_⟩
  linarith [mul_le_mul_of_nonneg_right (by linarith [pow_nonneg h1mr K] : 1 - (1 - r) ^ K ≤ 1) hM]

private lemma measure_unroll_from_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] {n : ℕ} {f : Fin n → E → ℝ} {μ fStar γ τ ν σ η : ℝ}
    {x₀ : E} {μP : Measure (ℕ → Fin n → E)} [IsProbabilityMeasure μP]
    (hτ : 0 < τ) (hν_pos : 0 < ν) (hγ_pos : 0 < γ) (hμ_pos : 0 < μ) (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hγ_mu : γ ≤ η / (4 * μ))
    (hint : ∀ k, Integrable (fun ζ ↦ dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k) μP)
    (hstep : ∀ k, ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ (k + 1) ∂μP ≤
      (1 - γ * μ) * ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ∂μP +
        (2 * (1 + 2 / η) / η) * γ * min (ν ^ 2) (σ ^ 2)) (K : ℕ) :
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ K ∂μP ≤
      (1 - γ * μ) ^ K * ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ 0 ∂μP +
        dpClip21NoiseConst η μ * min (ν ^ 2) (σ ^ 2) ∧
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ K ∂μP ≤
      (1 - γ * μ) ^ K * ((dpClip21AvgObj f x₀ - fStar) +
        (2 * γ / η) * (dpClip21ResidualBound f τ ν x₀) ^ 2) +
        dpClip21NoiseConst η μ * min (ν ^ 2) (σ ^ 2) := by
  have hr1 : γ * μ ≤ 1 := by
    have := (le_div_iff₀ (mul_pos (by norm_num) hμ_pos)).1 hγ_mu; linarith
  set M := dpClip21NoiseConst η μ * min (ν ^ 2) (σ ^ 2)
  set seq : ℕ → ℝ := fun k ↦ ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ k ∂μP
  have hM_nn : 0 ≤ M :=
    mul_nonneg (dpClip21NoiseConst_pos hη_pos hμ_pos).le (le_min (sq_nonneg ν) (sq_nonneg σ))
  have hstep' : ∀ k < K, seq (k + 1) ≤ (1 - γ * μ) * seq k + (γ * μ) * M := fun k _ ↦ by
    have hrel : (2 * (1 + 2 / η) / η) * γ * min (ν ^ 2) (σ ^ 2) = (γ * μ) * M := by
      dsimp only [M]; rw [dpClip21NoiseConst_def]; field_simp [hη_pos.ne', hμ_pos.ne']
    dsimp only [seq]; rw [← hrel]; exact hstep k
  have hunroll := (dpClip21_unroll_contraction (E := seq) hr1 hM_nn hstep').2
  refine ⟨hunroll, hunroll.trans ?_⟩
  rw [dpClip21AvgObj_apply]
  have hφ₀_le : seq 0 ≤ (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar) +
      (2 * γ / η) * (dpClip21ResidualBound f τ ν x₀) ^ 2 :=
    (integral_mono (hint 0) (integrable_const _) fun ζ ↦
      dpClip21Lyapunov_zero_le f hγ_pos.le hτ.le hν_pos.le hη_pos x₀ ζ).trans_eq (by simp)
  linarith [mul_le_mul_of_nonneg_left hφ₀_le (pow_nonneg (sub_nonneg.2 hr1) K)]

/-- Multi-step horizon convergence bound under `dpClip21GaussianTrajMeasure` and
`B ≤ τ ∨ γ * (B - τ / 2) ^ 2 ≤ F₀`. -/
theorem dpClip21_gaussian_utility_convergence {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L_i : Fin n → ℝ} {L LMax μ fStar γ τ ν : ℝ}
    (σ : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)} (hL : 0 < L) (hLMax_pos : 0 < LMax) (hτ : 0 < τ)
    (hν_pos : 0 < ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L * dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ) + 2)))
    (hγ_pos : 0 < γ) (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * μ)) (hγ_LMax : γ ≤ 2 * μ / LMax ^ 2)
    (hγ_B : dpClip21MaxGradNorm hn f x₀ ≤ τ ∨
      γ * (dpClip21MaxGradNorm hn f x₀ - τ / 2) ^ 2 ≤ dpClip21AvgObj f x₀ - fStar)
    (hγ_quad : γ ≤ (1 - 1 / Real.sqrt 2) /
      (L * (1 + Real.sqrt (1 + 8 * dpClip21Beta1 (dpClip21Eta hn f τ x₀) L LMax))))
    (hγ_rad : γ ≤ τ ^ 2 / (64 * LMax ^ 2 * (Real.sqrt (dpClip21AvgObj f x₀ - fStar) +
      Real.sqrt (dpClip21Beta2 f fStar τ ν (dpClip21Eta hn f τ x₀) LMax x₀)) ^ 2)) (K : ℕ) :
    let η := dpClip21Eta hn f τ x₀; let P := dpClip21GaussianTrajMeasure n d σ
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ K ∂P ≤
      (1 - γ * μ) ^ K * ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ 0 ∂P +
        dpClip21NoiseConst η μ * min (ν ^ 2) (σ ^ 2) ∧
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ K ∂P ≤
      (1 - γ * μ) ^ K * ((dpClip21AvgObj f x₀ - fStar) +
        (2 * γ / η) * (dpClip21ResidualBound f τ ν x₀) ^ 2) +
        dpClip21NoiseConst η μ * min (ν ^ 2) (σ ^ 2) := by
  have hstep := dpClip21_gaussian_step_descent hn hd σ hL hLMax_pos hτ hν_pos hν_le hγ_pos
    hf_i hLMax hf hPL hγ_mu hγ_LMax hγ_B hγ_quad hγ_rad
  exact measure_unroll_from_step hτ hν_pos hγ_pos hPL.pos (dpClip21Eta_pos hn f hτ x₀)
    (dpClip21Eta_le_one hn f hτ.le x₀) hγ_mu hstep.2.1 hstep.2.2.2 K

/-- Multi-step horizon convergence bound under `dpClip21GaussianTrajMeasure` and
`2 * LMax * γ * max 0 (B - τ / 2) ≤ τ / 8`. -/
theorem dpClip21_gaussian_utility_convergence_explicit {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L_i : Fin n → ℝ} {L LMax μ fStar γ τ ν : ℝ}
    (σ : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)} (hL : 0 < L) (hLMax_pos : 0 < LMax) (hτ : 0 < τ)
    (hν_pos : 0 < ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L * dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ) + 2)))
    (hγ_pos : 0 < γ) (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * μ)) (hγ_LMax : γ ≤ 2 * μ / LMax ^ 2)
    (hγ_B : 2 * LMax * γ * max 0 (dpClip21MaxGradNorm hn f x₀ - τ / 2) ≤ τ / 8)
    (hγ_quad : γ ≤ (1 - 1 / Real.sqrt 2) /
      (L * (1 + Real.sqrt (1 + 8 * dpClip21Beta1 (dpClip21Eta hn f τ x₀) L LMax))))
    (hγ_rad : γ ≤ τ ^ 2 / (64 * LMax ^ 2 * (Real.sqrt (dpClip21AvgObj f x₀ - fStar) +
      Real.sqrt (dpClip21Beta2 f fStar τ ν (dpClip21Eta hn f τ x₀) LMax x₀)) ^ 2)) (K : ℕ) :
    let η := dpClip21Eta hn f τ x₀; let P := dpClip21GaussianTrajMeasure n d σ
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ K ∂P ≤
      (1 - γ * μ) ^ K * ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ 0 ∂P +
        dpClip21NoiseConst η μ * min (ν ^ 2) (σ ^ 2) ∧
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ K ∂P ≤
      (1 - γ * μ) ^ K * ((dpClip21AvgObj f x₀ - fStar) +
        (2 * γ / η) * (dpClip21ResidualBound f τ ν x₀) ^ 2) +
        dpClip21NoiseConst η μ * min (ν ^ 2) (σ ^ 2) := by
  have hstep := dpClip21_gaussian_step_descent_explicit hn hd σ hL hLMax_pos hτ hν_pos hν_le
    hγ_pos hf_i hLMax hf hPL hγ_mu hγ_LMax hγ_B hγ_quad hγ_rad
  exact measure_unroll_from_step hτ hν_pos hγ_pos hPL.pos (dpClip21Eta_pos hn f hτ x₀)
    (dpClip21Eta_le_one hn f hτ.le x₀) hγ_mu hstep.2.1 hstep.2.2.2 K

private lemma utility_sigmaMin_of_conv {n d : ℕ} (hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {μ fStar γ τ ν α ε δ : ℝ}
    {σ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {K : ℕ}
    (hτ : 0 < τ) (hμ_pos : 0 < μ) (hα : α < 1) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hK : 0 < K) (hσ_min : min (ν ^ 2) (σ ^ 2) ≤ dpClip21SigmaMinSq τ α ε δ K)
    (hconv :
      ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ K
          ∂(dpClip21GaussianTrajMeasure n d σ) ≤
        (1 - γ * μ) ^ K *
            ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ 0
              ∂(dpClip21GaussianTrajMeasure n d σ) +
          dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ * min (ν ^ 2) (σ ^ 2) ∧
      ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ K
          ∂(dpClip21GaussianTrajMeasure n d σ) ≤
        (1 - γ * μ) ^ K * ((dpClip21AvgObj f x₀ - fStar) +
          (2 * γ / dpClip21Eta hn f τ x₀) * (dpClip21ResidualBound f τ ν x₀) ^ 2) +
          dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ * min (ν ^ 2) (σ ^ 2)) :
    0 < dpClip21SigmaMinSq τ α ε δ K ∧
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ K
        ∂(dpClip21GaussianTrajMeasure n d σ) ≤
      (1 - γ * μ) ^ K *
          ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ 0
            ∂(dpClip21GaussianTrajMeasure n d σ) +
        dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ * dpClip21SigmaMinSq τ α ε δ K ∧
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ K
        ∂(dpClip21GaussianTrajMeasure n d σ) ≤
      (1 - γ * μ) ^ K * ((dpClip21AvgObj f x₀ - fStar) +
        (2 * γ / dpClip21Eta hn f τ x₀) * (dpClip21ResidualBound f τ ν x₀) ^ 2) +
        dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ * dpClip21SigmaMinSq τ α ε δ K := by
  have hnc_nn : 0 ≤ dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ :=
    (dpClip21NoiseConst_pos (dpClip21Eta_pos hn f hτ x₀) hμ_pos).le
  have hmul := mul_le_mul_of_nonneg_left hσ_min hnc_nn
  exact ⟨dpClip21SigmaMinSq_pos hτ.ne' hα hε hδ0 hδ1 hK, hconv.1.trans (by linarith),
    hconv.2.trans (by linarith)⟩

/-- Privacy-calibrated utility guarantee under `B ≤ τ ∨ γ * (B - τ / 2) ^ 2 ≤ F₀` when
`min (ν ^ 2) (σ ^ 2) ≤ dpClip21SigmaMinSq τ α ε δ K`. -/
theorem dpClip21_gaussian_utility_sigmaMin {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L_i : Fin n → ℝ}
    {L LMax μ fStar γ τ ν α ε δ : ℝ} (σ : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)} {K : ℕ}
    (hL : 0 < L) (hLMax_pos : 0 < LMax) (hτ : 0 < τ) (hν_pos : 0 < ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L * dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ) + 2)))
    (hα : α < 1) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 0 < K)
    (hσ_min : min (ν ^ 2) (σ ^ 2) ≤ dpClip21SigmaMinSq τ α ε δ K) (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * μ)) (hγ_LMax : γ ≤ 2 * μ / LMax ^ 2)
    (hγ_B : dpClip21MaxGradNorm hn f x₀ ≤ τ ∨
      γ * (dpClip21MaxGradNorm hn f x₀ - τ / 2) ^ 2 ≤ dpClip21AvgObj f x₀ - fStar)
    (hγ_quad : γ ≤ (1 - 1 / Real.sqrt 2) /
      (L * (1 + Real.sqrt (1 + 8 * dpClip21Beta1 (dpClip21Eta hn f τ x₀) L LMax))))
    (hγ_rad : γ ≤ τ ^ 2 / (64 * LMax ^ 2 * (Real.sqrt (dpClip21AvgObj f x₀ - fStar) +
      Real.sqrt (dpClip21Beta2 f fStar τ ν (dpClip21Eta hn f τ x₀) LMax x₀)) ^ 2)) :
    0 < dpClip21SigmaMinSq τ α ε δ K ∧
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ K
        ∂(dpClip21GaussianTrajMeasure n d σ) ≤
      (1 - γ * μ) ^ K *
          ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ 0
            ∂(dpClip21GaussianTrajMeasure n d σ) +
        dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ * dpClip21SigmaMinSq τ α ε δ K ∧
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ K
        ∂(dpClip21GaussianTrajMeasure n d σ) ≤
      (1 - γ * μ) ^ K * ((dpClip21AvgObj f x₀ - fStar) +
        (2 * γ / dpClip21Eta hn f τ x₀) * (dpClip21ResidualBound f τ ν x₀) ^ 2) +
        dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ * dpClip21SigmaMinSq τ α ε δ K :=
  utility_sigmaMin_of_conv hn hτ hPL.pos hα hε hδ0 hδ1 hK hσ_min
    (dpClip21_gaussian_utility_convergence hn hd σ hL hLMax_pos hτ hν_pos hν_le
      hγ_pos hf_i hLMax hf hPL hγ_mu hγ_LMax hγ_B hγ_quad hγ_rad K)

/-- Privacy-calibrated utility guarantee under `2 * LMax * γ * max 0 (B - τ / 2) ≤ τ / 8` and
`min (ν ^ 2) (σ ^ 2) ≤ dpClip21SigmaMinSq τ α ε δ K`. -/
theorem dpClip21_gaussian_utility_sigmaMin_explicit {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L_i : Fin n → ℝ}
    {L LMax μ fStar γ τ ν α ε δ : ℝ} (σ : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)} {K : ℕ}
    (hL : 0 < L) (hLMax_pos : 0 < LMax) (hτ : 0 < τ) (hν_pos : 0 < ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L * dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ) + 2)))
    (hα : α < 1) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 0 < K)
    (hσ_min : min (ν ^ 2) (σ ^ 2) ≤ dpClip21SigmaMinSq τ α ε δ K) (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * μ)) (hγ_LMax : γ ≤ 2 * μ / LMax ^ 2)
    (hγ_B : 2 * LMax * γ * max 0 (dpClip21MaxGradNorm hn f x₀ - τ / 2) ≤ τ / 8)
    (hγ_quad : γ ≤ (1 - 1 / Real.sqrt 2) /
      (L * (1 + Real.sqrt (1 + 8 * dpClip21Beta1 (dpClip21Eta hn f τ x₀) L LMax))))
    (hγ_rad : γ ≤ τ ^ 2 / (64 * LMax ^ 2 * (Real.sqrt (dpClip21AvgObj f x₀ - fStar) +
      Real.sqrt (dpClip21Beta2 f fStar τ ν (dpClip21Eta hn f τ x₀) LMax x₀)) ^ 2)) :
    0 < dpClip21SigmaMinSq τ α ε δ K ∧
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ K
        ∂(dpClip21GaussianTrajMeasure n d σ) ≤
      (1 - γ * μ) ^ K *
          ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ 0
            ∂(dpClip21GaussianTrajMeasure n d σ) +
        dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ * dpClip21SigmaMinSq τ α ε δ K ∧
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ K
        ∂(dpClip21GaussianTrajMeasure n d σ) ≤
      (1 - γ * μ) ^ K * ((dpClip21AvgObj f x₀ - fStar) +
        (2 * γ / dpClip21Eta hn f τ x₀) * (dpClip21ResidualBound f τ ν x₀) ^ 2) +
        dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ * dpClip21SigmaMinSq τ α ε δ K :=
  utility_sigmaMin_of_conv hn hτ hPL.pos hα hε hδ0 hδ1 hK hσ_min
    (dpClip21_gaussian_utility_convergence_explicit hn hd σ hL hLMax_pos hτ hν_pos
      hν_le hγ_pos hf_i hLMax hf hPL hγ_mu hγ_LMax hγ_B hγ_quad hγ_rad K)

private lemma sigmaMinSq_gt_six_mul_sq {τ α ε δ : ℝ} {K : ℕ} (hτ : 0 < τ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-ε / 8)) (hK : 0 < K) :
    6 * τ ^ 2 < dpClip21SigmaMinSq τ α ε δ K := by
  have hlog_ge : ε / 8 ≤ Real.log (1 / δ) := by
    have hinv : Real.exp (ε / 8) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      calc Real.exp (ε / 8) * δ ≤ Real.exp (ε / 8) * Real.exp (-ε / 8) :=
            mul_le_mul_of_nonneg_left hδ_le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, show ε / 8 + -ε / 8 = 0 by ring, Real.exp_zero]
    exact (Real.log_exp (ε / 8)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hinv)
  have h1K : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
  have h2K : ε / 4 ≤ 2 * (K : ℝ) * Real.log (1 / δ) := by nlinarith
  have hsqrt_ge : Real.sqrt ε / 2 ≤ Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)) := by
    have hsq_eq : Real.sqrt (ε / 4) = Real.sqrt ε / 2 := by
      rw [Real.sqrt_div hε0.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    exact hsq_eq ▸ Real.sqrt_le_sqrt h2K
  have hsqrt_gt : ε < Real.sqrt ε := by
    have hlt1 : Real.sqrt ε < 1 := (Real.sqrt_lt_sqrt hε0.le hε1).trans_eq Real.sqrt_one
    have hsq := Real.sq_sqrt hε0.le
    nlinarith [Real.sqrt_pos.2 hε0]
  have hden_pos : 0 < (1 - α) * ε := mul_pos (sub_pos.2 hα1) hε0
  rw [dpClip21SigmaMinSq_def, lt_div_iff₀ hden_pos]
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have h1 : (1 - α) * ε ≤ ε := mul_le_of_le_one_left hε0.le (by linarith)
  nlinarith

/-- In the valid privacy composition regime `0 ≤ α < 1`, `0 < ε < 1`, `0 < δ ≤ exp(-ε / 8)`,
`0 < K`, the utility radius hypothesis `hν_le` (`ν ≤ τ / 4`) forces
`min (ν ^ 2) (σ ^ 2) < dpClip21SigmaMinSq τ α ε δ K` (and hence `≠`) for every `σ : ℝ`. -/
theorem dpClip21_utility_sigmaMin_eq_contradiction {n : ℕ} (hn : 0 < n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : Fin n → E → ℝ) (x₀ : E) {L μ τ ν α ε δ : ℝ} (σ : ℝ) {K : ℕ}
    (hτ : 0 < τ) (hν_nn : 0 ≤ ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L * dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ) + 2)))
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-ε / 8)) (hK : 0 < K) :
    min (ν ^ 2) (σ ^ 2) < dpClip21SigmaMinSq τ α ε δ K ∧
      min (ν ^ 2) (σ ^ 2) ≠ dpClip21SigmaMinSq τ α ε δ K := by
  have hν_quarter : ν ≤ τ / 4 := by
    have h4 : 4 ≤ 2 * (Real.sqrt (2 * L * dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ) + 2) := by
      linarith [Real.sqrt_nonneg (2 * L * dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ)]
    exact hν_le.trans (div_le_div_of_nonneg_left hτ.le (by norm_num) h4)
  have hν_sq : ν ^ 2 ≤ (τ / 4) ^ 2 := pow_le_pow_left₀ hν_nn hν_quarter 2
  have hsix := sigmaMinSq_gt_six_mul_sq hτ hα0 hα1 hε0 hε1 hδ0 hδ_le hK
  have hlt : ν ^ 2 < dpClip21SigmaMinSq τ α ε δ K := by nlinarith [sq_pos_of_pos hτ]
  have hmin : min (ν ^ 2) (σ ^ 2) < dpClip21SigmaMinSq τ α ε δ K :=
    (min_le_left _ _).trans_lt hlt
  exact ⟨hmin, hmin.ne⟩

/-- Unconditional privacy-calibrated utility guarantee in the valid privacy composition regime
`0 ≤ α < 1`, `0 < ε < 1`, `0 < δ ≤ exp(-ε / 8)`, `0 < K`, requiring no equality or upper-bound
hypothesis between `min (ν ^ 2) (σ ^ 2)` and `dpClip21SigmaMinSq τ α ε δ K`. -/
theorem dpClip21_gaussian_utility_sigmaMin_of_private {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L_i : Fin n → ℝ}
    {L LMax μ fStar γ τ ν α ε δ : ℝ} (σ : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)} {K : ℕ}
    (hL : 0 < L) (hLMax_pos : 0 < LMax) (hτ : 0 < τ) (hν_pos : 0 < ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L * dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ) + 2)))
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-ε / 8)) (hK : 0 < K) (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * μ)) (hγ_LMax : γ ≤ 2 * μ / LMax ^ 2)
    (hγ_B : dpClip21MaxGradNorm hn f x₀ ≤ τ ∨
      γ * (dpClip21MaxGradNorm hn f x₀ - τ / 2) ^ 2 ≤ dpClip21AvgObj f x₀ - fStar)
    (hγ_quad : γ ≤ (1 - 1 / Real.sqrt 2) /
      (L * (1 + Real.sqrt (1 + 8 * dpClip21Beta1 (dpClip21Eta hn f τ x₀) L LMax))))
    (hγ_rad : γ ≤ τ ^ 2 / (64 * LMax ^ 2 * (Real.sqrt (dpClip21AvgObj f x₀ - fStar) +
      Real.sqrt (dpClip21Beta2 f fStar τ ν (dpClip21Eta hn f τ x₀) LMax x₀)) ^ 2)) :
    0 < dpClip21SigmaMinSq τ α ε δ K ∧
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ K
        ∂(dpClip21GaussianTrajMeasure n d σ) ≤
      (1 - γ * μ) ^ K *
          ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ 0
            ∂(dpClip21GaussianTrajMeasure n d σ) +
        dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ * dpClip21SigmaMinSq τ α ε δ K ∧
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ K
        ∂(dpClip21GaussianTrajMeasure n d σ) ≤
      (1 - γ * μ) ^ K * ((dpClip21AvgObj f x₀ - fStar) +
        (2 * γ / dpClip21Eta hn f τ x₀) * (dpClip21ResidualBound f τ ν x₀) ^ 2) +
        dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ * dpClip21SigmaMinSq τ α ε δ K :=
  dpClip21_gaussian_utility_sigmaMin hn hd σ hL hLMax_pos hτ hν_pos hν_le hα1 hε0 hδ0
    (hδ_le.trans_lt (Real.exp_lt_one_iff.2 (by linarith))) hK
    (dpClip21_utility_sigmaMin_eq_contradiction hn f x₀ σ hτ hν_pos.le
      hν_le hα0 hα1 hε0 hε1 hδ0 hδ_le hK).1.le
    hγ_pos hf_i hLMax hf hPL hγ_mu hγ_LMax hγ_B hγ_quad hγ_rad

/-- Explicit-branch privacy-calibrated utility guarantee in the valid privacy composition regime
`0 ≤ α < 1`, `0 < ε < 1`, `0 < δ ≤ exp(-ε / 8)`, `0 < K`, requiring no equality or upper-bound
hypothesis between `min (ν ^ 2) (σ ^ 2)` and `dpClip21SigmaMinSq τ α ε δ K`. -/
theorem dpClip21_gaussian_utility_sigmaMin_explicit_of_private {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L_i : Fin n → ℝ}
    {L LMax μ fStar γ τ ν α ε δ : ℝ} (σ : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)} {K : ℕ}
    (hL : 0 < L) (hLMax_pos : 0 < LMax) (hτ : 0 < τ) (hν_pos : 0 < ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L * dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ) + 2)))
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-ε / 8)) (hK : 0 < K) (hγ_pos : 0 < γ)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)))
    (hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * μ)) (hγ_LMax : γ ≤ 2 * μ / LMax ^ 2)
    (hγ_B : 2 * LMax * γ * max 0 (dpClip21MaxGradNorm hn f x₀ - τ / 2) ≤ τ / 8)
    (hγ_quad : γ ≤ (1 - 1 / Real.sqrt 2) /
      (L * (1 + Real.sqrt (1 + 8 * dpClip21Beta1 (dpClip21Eta hn f τ x₀) L LMax))))
    (hγ_rad : γ ≤ τ ^ 2 / (64 * LMax ^ 2 * (Real.sqrt (dpClip21AvgObj f x₀ - fStar) +
      Real.sqrt (dpClip21Beta2 f fStar τ ν (dpClip21Eta hn f τ x₀) LMax x₀)) ^ 2)) :
    0 < dpClip21SigmaMinSq τ α ε δ K ∧
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ K
        ∂(dpClip21GaussianTrajMeasure n d σ) ≤
      (1 - γ * μ) ^ K *
          ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ 0
            ∂(dpClip21GaussianTrajMeasure n d σ) +
        dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ * dpClip21SigmaMinSq τ α ε δ K ∧
    ∫ ζ, dpClip21Lyapunov f fStar γ τ ν (dpClip21Eta hn f τ x₀) x₀ 0 ζ K
        ∂(dpClip21GaussianTrajMeasure n d σ) ≤
      (1 - γ * μ) ^ K * ((dpClip21AvgObj f x₀ - fStar) +
        (2 * γ / dpClip21Eta hn f τ x₀) * (dpClip21ResidualBound f τ ν x₀) ^ 2) +
        dpClip21NoiseConst (dpClip21Eta hn f τ x₀) μ * dpClip21SigmaMinSq τ α ε δ K :=
  dpClip21_gaussian_utility_sigmaMin_explicit hn hd σ hL hLMax_pos hτ hν_pos hν_le hα1 hε0 hδ0
    (hδ_le.trans_lt (Real.exp_lt_one_iff.2 (by linarith))) hK
    (dpClip21_utility_sigmaMin_eq_contradiction hn f x₀ σ hτ hν_pos.le
      hν_le hα0 hα1 hε0 hε1 hδ0 hδ_le hK).1.le
    hγ_pos hf_i hLMax hf hPL hγ_mu hγ_LMax hγ_B hγ_quad hγ_rad

end GaussianConvergenceAndUtility

/-! ### Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

private lemma hasLipschitzGrad_shifted_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    TauCeti.HasLipschitzGrad 1 (fun x : E ↦ ‖x - c‖ ^ 2 / 2) (fun x : E ↦ x - c) := by
  have h0 := TauCeti.hasLipschitzGrad_half_norm_sq (E := E)
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by rw [sub_sub_sub_cancel_right, one_mul]⟩
  refine ((h0.hasFDerivAt (x - c)).comp x ((hasFDerivAt_id x).sub_const c)).congr_fderiv ?_
  ext v; simp

private lemma hasLipschitzGrad_half_norm_sq_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) :
    TauCeti.HasLipschitzGrad 1 (fun x : E ↦ ‖x‖ ^ 2 / 2 + c) id := by
  have h0 := TauCeti.hasLipschitzGrad_half_norm_sq (E := E)
  exact ⟨zero_le_one, fun x ↦ (h0.hasFDerivAt x).add_const c, h0.lipschitz⟩

/-- Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`n = d = 2`, distinct
client objectives `‖x ∓ e₀‖^2 / 2`, active clipping `τ = 2 < 4 = B`, `η = 1 / 2`, `K = 2`,
genuine private parameters `α = 1 / 2`, `ε = 1 / 2`, `δ = 1 / 100000 ≤ exp (-ε / 8)`, and
`σ = √(σ_min^2(2)) > 0`) jointly instantiating one-step contraction and horizon utility. -/
theorem dpClip21_utility_nonvacuity_witness :
    let E := EuclideanSpace ℝ (Fin 2); let a₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    let f : Fin 2 → E → ℝ := fun i x ↦ if i = 0 then ‖x - a₀‖ ^ 2 / 2 else ‖x + a₀‖ ^ 2 / 2
    let hn : 0 < 2 := Nat.zero_lt_two; let x₀ : E := (3 : ℝ) • a₀
    let τ : ℝ := 2; let ν : ℝ := 1 / 10; let γ : ℝ := 1 / 1000
    let α : ℝ := 1 / 2; let ε : ℝ := 1 / 2; let δ : ℝ := 1 / 100000
    let K : ℕ := 2; let σ : ℝ := Real.sqrt (dpClip21SigmaMinSq τ α ε δ K)
    let B := dpClip21MaxGradNorm hn f x₀; let η := dpClip21Eta hn f τ x₀
    let P := dpClip21GaussianTrajMeasure 2 2 σ
    f 0 ≠ f 1 ∧ B = 4 ∧ τ < B ∧ η = 1 / 2 ∧
      δ ≤ Real.exp (-ε / 8) ∧ 0 < σ ∧
      dpClip21SigmaMinSq τ α ε δ K ≤ σ ^ 2 ∧
      min (ν ^ 2) (σ ^ 2) ≤ dpClip21SigmaMinSq τ α ε δ K ∧
      0 < dpClip21SigmaMinSq τ α ε δ K ∧
      (∀ k : ℕ, ∫ ζ, dpClip21Lyapunov f (1 / 2) γ τ ν η x₀ 0 ζ (k + 1) ∂P ≤
        (1 - γ) * ∫ ζ, dpClip21Lyapunov f (1 / 2) γ τ ν η x₀ 0 ζ k ∂P +
          (2 * (1 + 2 / η) / η) * γ * min (ν ^ 2) (σ ^ 2)) ∧
      ∫ ζ, dpClip21Lyapunov f (1 / 2) γ τ ν η x₀ 0 ζ K ∂P ≤
        (1 - γ) ^ K * ∫ ζ, dpClip21Lyapunov f (1 / 2) γ τ ν η x₀ 0 ζ 0 ∂P +
          dpClip21NoiseConst η 1 * dpClip21SigmaMinSq τ α ε δ K := by
  intro E a₀ f hn x₀ τ ν γ α ε δ K σ B η P
  have ha₀_norm : ‖a₀‖ = 1 := by dsimp only [a₀]; rw [PiLp.norm_eq_of_L2]; simp
  have hf1_def : ∀ x : E, f 1 x = ‖x + a₀‖ ^ 2 / 2 := fun x ↦
    ite_eq_right_iff.2 fun h ↦ absurd h (by decide)
  have hf_ne : f 0 ≠ f 1 := fun h ↦ by
    have hval := congr_fun h a₀
    have h2 : ‖a₀ + a₀‖ = 2 := by
      rw [← two_smul ℝ a₀, norm_smul, Real.norm_of_nonneg zero_le_two, ha₀_norm, mul_one]
    have h0_val : f 0 a₀ = 0 := by change ‖a₀ - a₀‖ ^ 2 / 2 = 0; simp
    rw [h0_val, hf1_def a₀, h2] at hval; norm_num at hval
  have hf0_raw := hasLipschitzGrad_shifted_half_norm_sq a₀
  have hf1_raw : TauCeti.HasLipschitzGrad 1 (f 1) (fun x : E ↦ x - (-a₀)) := by
    rw [show f 1 = fun x : E ↦ ‖x - (-a₀)‖ ^ 2 / 2 by ext x; rw [hf1_def x, sub_neg_eq_add]]
    exact hasLipschitzGrad_shifted_half_norm_sq (-a₀)
  have hgrad0 : ∀ x : E, gradient (f 0) x = x - a₀ :=
    PaperLib.Optimization.HasLipschitzGrad.gradient_eq hf0_raw
  have hgrad1 : ∀ x : E, gradient (f 1) x = x + a₀ := fun x ↦ by
    simpa [sub_neg_eq_add] using PaperLib.Optimization.HasLipschitzGrad.gradient_eq hf1_raw x
  have hf_i : ∀ i : Fin 2, TauCeti.HasLipschitzGrad ((fun _ : Fin 2 ↦ (1 : ℝ)) i) (f i)
      (gradient (f i)) := by
    rw [Fin.forall_fin_two]; exact ⟨by rw [funext hgrad0]; exact hf0_raw,
      by rw [show gradient (f 1) = fun x : E ↦ x - (-a₀) from
        funext fun x ↦ by simp [hgrad1 x, sub_neg_eq_add]]; exact hf1_raw⟩
  have hfAvg_eq : dpClip21AvgObj f = fun x : E ↦ ‖x‖ ^ 2 / 2 + 1 / 2 := by
    ext x; rw [dpClip21AvgObj_apply, Nat.cast_two, Fin.sum_univ_two, hf1_def x]
    change (2 : ℝ)⁻¹ * (‖x - a₀‖ ^ 2 / 2 + ‖x + a₀‖ ^ 2 / 2) = ‖x‖ ^ 2 / 2 + 1 / 2
    rw [norm_sub_sq_real, norm_add_sq_real, ha₀_norm]; ring
  have hfAvg_raw : TauCeti.HasLipschitzGrad 1 (dpClip21AvgObj f) id := by
    rw [hfAvg_eq]; exact hasLipschitzGrad_half_norm_sq_add_const (1 / 2)
  have hf : TauCeti.HasLipschitzGrad 1 (dpClip21AvgObj f) (gradient (dpClip21AvgObj f)) := by
    rw [funext (PaperLib.Optimization.HasLipschitzGrad.gradient_eq hfAvg_raw)]; exact hfAvg_raw
  have hPL : TauCeti.IsPolyakLojasiewicz 1 (1 / 2) (dpClip21AvgObj f)
      (gradient (dpClip21AvgObj f)) := by
    rw [TauCeti.isPolyakLojasiewicz_iff]; refine ⟨zero_lt_one, fun x ↦ ⟨?_, ?_⟩⟩
    · rw [hfAvg_eq]; linarith [sq_nonneg ‖x‖]
    · rw [PaperLib.Optimization.HasLipschitzGrad.gradient_eq hfAvg_raw x, hfAvg_eq]
      dsimp only [id]; ring_nf; exact le_rfl
  have hg0_norm : ‖gradient (f 0) x₀‖ = 2 := by
    rw [hgrad0 x₀, show x₀ - a₀ = (2 : ℝ) • a₀ by dsimp only [x₀]; module, norm_smul,
      Real.norm_of_nonneg zero_le_two, ha₀_norm, mul_one]
  have hg1_norm : ‖gradient (f 1) x₀‖ = 4 := by
    rw [hgrad1 x₀, show x₀ + a₀ = (4 : ℝ) • a₀ by dsimp only [x₀]; module, norm_smul,
      Real.norm_of_nonneg (by norm_num), ha₀_norm, mul_one]
  have hB_eq : B = 4 := by
    dsimp only [B]; rw [dpClip21MaxGradNorm_def, show Finset.sup' Finset.univ
      ⟨0, Finset.mem_univ 0⟩ (fun i : Fin 2 ↦ ‖gradient (f i) x₀‖) =
      max ‖gradient (f 0) x₀‖ ‖gradient (f 1) x₀‖ from rfl, hg0_norm, hg1_norm]; norm_num
  have hτ_lt_B : τ < B := by rw [hB_eq]; norm_num [τ]
  have hη_eq : η = 1 / 2 := by
    change dpClip21Eta hn f τ x₀ = 1 / 2
    rw [dpClip21Eta_of_lt hn hτ_lt_B]; change τ / B = 1 / 2; rw [hB_eq]; norm_num [τ]
  have hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * 1 * dpClip21NoiseConst η 1) + 2)) := by
    rw [hη_eq, dpClip21NoiseConst_def]
    have hsq : Real.sqrt (2 * 1 * (2 * (1 + 2 / (1 / 2 : ℝ)) / (1 / 2 * 1))) < 7 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact (by norm_num [ν] : ν ≤ (2 : ℝ) / 18).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  have hδ_le : δ ≤ Real.exp (-ε / 8) := by
    have hexp := Real.add_one_le_exp (-ε / 8)
    norm_num [δ, ε] at hexp ⊢; linarith
  have hs_pos : 0 < dpClip21SigmaMinSq τ α ε δ K :=
    dpClip21SigmaMinSq_pos (by norm_num [τ]) (by norm_num [α]) (by norm_num [ε])
      (by norm_num [δ]) (by norm_num [δ]) (by decide)
  have hσ_sq : dpClip21SigmaMinSq τ α ε δ K ≤ σ ^ 2 := by
    rw [Real.sq_sqrt hs_pos.le]
  have hσ_min : min (ν ^ 2) (σ ^ 2) ≤ dpClip21SigmaMinSq τ α ε δ K :=
    (dpClip21_utility_sigmaMin_eq_contradiction hn f x₀ σ (by norm_num [τ]) (by norm_num [ν])
      hν_le (by norm_num [α]) (by norm_num [α]) (by norm_num [ε]) (by norm_num [ε])
      (by norm_num [δ]) hδ_le (by decide)).1.le
  have hF₀_eq : dpClip21AvgObj f x₀ - (1 / 2 : ℝ) = 9 / 2 := by
    rw [hfAvg_eq]; dsimp only [x₀]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), ha₀_norm]
    norm_num
  have hγ_mu : γ ≤ dpClip21Eta hn f τ x₀ / (4 * 1) := by
    change γ ≤ η / (4 * 1); rw [hη_eq]; norm_num [γ]
  have hγ_B : B ≤ τ ∨ γ * (B - τ / 2) ^ 2 ≤ dpClip21AvgObj f x₀ - (1 / 2 : ℝ) :=
    Or.inr (by rw [hB_eq, hF₀_eq]; norm_num [γ, τ])
  have hγ_quad : γ ≤ (1 - 1 / Real.sqrt 2) /
      (1 * (1 + Real.sqrt (1 + 8 * dpClip21Beta1 η 1 1))) := by
    rw [dpClip21Beta1_def, hη_eq]
    have hrad : Real.sqrt (1 + 8 * ((1 + 2 / (1 / 2 : ℝ)) * (1 - 1 / 2) *
        (1 - (1 / 2) / 2) / (1 / 2) * (1 / 1) ^ 2)) < 6 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hinv_lt : 1 / Real.sqrt 2 < 3 / 4 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [Real.lt_sqrt_of_sq_lt (by norm_num : ((4 / 3 : ℝ) ^ 2) < 2)]
    exact (by norm_num [γ] : γ ≤ (1 / 4 : ℝ) / 7).trans
      (div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith))
  have hγ_rad : γ ≤ τ ^ 2 / (64 * 1 ^ 2 * (Real.sqrt (dpClip21AvgObj f x₀ - 1 / 2) +
      Real.sqrt (dpClip21Beta2 f (1 / 2) τ ν η 1 x₀)) ^ 2) := by
    rw [dpClip21Beta2_def, hF₀_eq, hη_eq, show Real.sqrt (2 * (1 / 2 : ℝ)) = 1 by norm_num]
    have hG₀_lt : dpClip21ResidualBound f τ ν x₀ < 2 := by
      rw [dpClip21ResidualBound_def, Real.sqrt_lt' zero_lt_two, Fin.sum_univ_two,
        hg0_norm, hg1_norm]; norm_num [τ, ν]
    have hs1 : Real.sqrt (9 / 2 : ℝ) < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs2 : Real.sqrt (9 / 2 + dpClip21ResidualBound f τ ν x₀ * τ / (2 * 1 * 1)) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have := dpClip21ResidualBound_nonneg f τ ν x₀; norm_num [τ]; linarith
    have hsum_pos : 0 < Real.sqrt (9 / 2 : ℝ) +
        Real.sqrt (9 / 2 + dpClip21ResidualBound f τ ν x₀ * τ / (2 * 1 * 1)) :=
      add_pos_of_pos_of_nonneg (by positivity) (Real.sqrt_nonneg _)
    exact (by norm_num [γ, τ] : γ ≤ τ ^ 2 / 2304).trans
      (div_le_div_of_nonneg_left (by norm_num [τ]) (by positivity) (by nlinarith))
  have hstep := dpClip21_gaussian_step_descent hn Nat.zero_lt_two σ zero_lt_one zero_lt_one
    (by norm_num [τ]) (by norm_num [ν]) hν_le (by norm_num [γ]) hf_i (fun _ ↦ le_rfl) hf hPL hγ_mu
    (by norm_num [γ]) hγ_B hγ_quad hγ_rad
  have hutil := dpClip21_gaussian_utility_sigmaMin_of_private (α := α) (ε := ε) (δ := δ) (K := K)
    hn Nat.zero_lt_two σ zero_lt_one zero_lt_one (by norm_num [τ]) (by norm_num [ν]) hν_le
    (by norm_num [α]) (by norm_num [α]) (by norm_num [ε]) (by norm_num [ε]) (by norm_num [δ])
    hδ_le (by decide) (by norm_num [γ]) hf_i (fun _ ↦ le_rfl) hf hPL hγ_mu (by norm_num [γ])
    hγ_B hγ_quad hγ_rad
  exact ⟨hf_ne, hB_eq, hτ_lt_B, hη_eq, hδ_le, Real.sqrt_pos.2 hs_pos, hσ_sq, hσ_min, hutil.1,
    fun k ↦ by simpa only [mul_one] using hstep.2.2.2 k,
    by simpa only [mul_one] using hutil.2.1⟩

end NonVacuityWitness

end Papers.arxiv_2305_18929

end
