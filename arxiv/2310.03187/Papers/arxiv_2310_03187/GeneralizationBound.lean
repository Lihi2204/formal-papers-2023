module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Tang, "Synthesis of Data-Driven
   Nonlinear State Observers using Lipschitz-Bounded Neural Networks", arXiv:2310.03187 (v1),
   https://arxiv.org/abs/2310.03187v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.LipschitzSandwich
public import PaperLib.Optimization.Control.KKLObserver
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Generalization Loss Bounds for Lipschitz-Bounded Neural KKL State Observers

This module formalizes the statistical generalization and noise-perturbation analysis for
Kazantzis–Kravaris/Luenberger (KKL) state observers equipped with Lipschitz-bounded neural network
readouts on finite-dimensional Euclidean spaces:

1. **Empirical Loss, Generalization Loss, and Excess Bound**: `empiricalLoss`,
   `generalizationLoss`, and `generalizationExcess`, together with nonnegativity and unfolding
   lemmas.
2. **Deterministic Perturbation and Cauchy–Schwarz Bounds**: `norm_sub_comp_le_of_lipschitz`,
   `norm_sub_comp_le_of_lipschitz_zero`, `cleanEmpiricalLoss_le_of_perturbation`,
   `mean_norm_le_sqrt_mean_sq_norm`, and `cleanEmpiricalLoss_le_of_perturbation_cs`.
3. **Markov and Hoeffding Tail Bounds**: `prob_mean_noiseSq_gt_le` (with two-point sharpness
   counterexample `exists_not_prob_mean_noiseSq_le_one_div_one_sub_half`),
   `prob_generalization_sub_cleanEmpirical_gt_le`, and the `log (4 / α)` variants
   `prob_generalization_sub_cleanEmpirical_gt_log_four_le` and
   `prob_generalization_sub_cleanEmpirical_gt_log_four_le_half`.
4. **Main Generalization Theorem, Wang–Manchester Specialization, and Monotonicity**:
   `generalization_loss_bound`, `wangManchester_kkl_generalization_loss_bound`,
   `wangManchester_kkl_ltiH2_generalization_loss_bound`, `generalizationExcess_mono_lipschitz`,
   and the concrete `(4, 8, 8, 3)` witness `exists_lorenz_kkl_observer_generalization_witness`.

## Main declarations

- `Papers.arxiv_2310_03187.empiricalLoss`, `empiricalLoss_def`, `empiricalLoss_apply`,
  `empiricalLoss_nonneg`, `empiricalLoss_zero`, `empiricalLoss_comp_self`.
- `Papers.arxiv_2310_03187.generalizationLoss`, `generalizationLoss_def`,
  `generalizationLoss_nonneg`.
- `Papers.arxiv_2310_03187.generalizationExcess`, `generalizationExcess_def`,
  `generalizationExcess_apply`, `generalizationExcess_nonneg`.
- `Papers.arxiv_2310_03187.norm_sub_comp_le_of_lipschitz`,
  `norm_sub_comp_le_of_lipschitz_zero`, `cleanEmpiricalLoss_le_of_perturbation`,
  `mean_norm_le_sqrt_mean_sq_norm`, `cleanEmpiricalLoss_le_of_perturbation_cs`.
- `Papers.arxiv_2310_03187.prob_mean_noiseSq_gt_le`,
  `exists_not_prob_mean_noiseSq_le_one_div_one_sub_half`,
  `prob_generalization_sub_cleanEmpirical_gt_le`,
  `prob_generalization_sub_cleanEmpirical_gt_log_four_le`,
  `prob_generalization_sub_cleanEmpirical_gt_log_four_le_half`.
- `Papers.arxiv_2310_03187.generalization_loss_bound`,
  `wangManchester_kkl_generalization_loss_bound`,
  `wangManchester_kkl_ltiH2_generalization_loss_bound`,
  `generalizationExcess_mono_lipschitz`,
  `exists_lorenz_kkl_observer_generalization_witness`.

## Source correspondence

Formalizes Section 3 of
`LipschitzNeuralObserver_20230911.tex` (`arXiv:2310.03187v1`):
- Eq. (7): `empiricalLoss`.
- Eqs. (9)–(13): `norm_sub_comp_le_of_lipschitz`, `norm_sub_comp_le_of_lipschitz_zero`,
  `cleanEmpiricalLoss_le_of_perturbation`, `mean_norm_le_sqrt_mean_sq_norm`,
  `cleanEmpiricalLoss_le_of_perturbation_cs`.
- Eqs. (14)–(16): `prob_mean_noiseSq_gt_le`.
- Eqs. (17)–(18):
  `prob_generalization_sub_cleanEmpirical_gt_le`,
  `prob_generalization_sub_cleanEmpirical_gt_log_four_le`.
- Theorem 1, Eqs. (19)–(21): `generalizationLoss`,
  `generalizationExcess`, `generalization_loss_bound`,
  `wangManchester_kkl_generalization_loss_bound`.
- Remark 1: `generalizationExcess_mono_lipschitz`.

## Formalization Notes

In `arXiv:2310.03187v1`, Section 3, several constants in the intermediate
inequalities and Theorem 1 are stated with algebraic slips that are repaired here:
1. In Eq. (9) (following Assumption 4), the Lipschitz bound on
   $\|S(T(x_i) + v_i + v_i' \mid \theta) - S(T(x_i) \mid \theta)\|$ includes an extraneous factor
   $L_T$; since $S(\cdot \mid \theta)$ is $L_S(\theta)$-Lipschitz, the bound is
   $L_S(\theta)(\|v_i\| + \epsilon)$.
2. In Eqs. (11)–(13), the perturbation terms carry $(L_S(\theta) L_T + 1)^2$ instead of
   $L_S(\theta)^2$ and $2 L_S(\theta)(M + L_S(\theta)\epsilon)$, and the Cauchy–Schwarz step
   (Eq. (13)) omits the averaging factor $1 / m$ inside $(\sum_{i=1}^m \|v_i\|^2)^{1/2}$.
3. In Eq. (15), the Markov inequality upper bound at confidence $1 - \alpha/2$ is written as
   $\frac{1}{1 - \alpha/2} h^2 \sigma^2$ rather than $\frac{2}{\alpha} h^2 \sigma^2$; see
   `exists_not_prob_mean_noiseSq_le_one_div_one_sub_half` for a two-point counterexample at
   $\alpha = 1/2$.
4. In Theorem 1 (Eqs. (20)–(21)), assembling the repaired perturbation, Cauchy–Schwarz, Markov,
   and Hoeffding bounds (and retaining $b_0 = \|S(T(0) \mid \theta)\|$ when $S(T(0) \mid \theta)
   \neq 0$) yields `generalizationExcess`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2310_03187

/-! ### 1. Empirical Loss, Generalization Loss, and Excess Bound -/

section LossesAndExcess

/-- Empirical mean-squared state-reconstruction loss over an `m`-sample `(xSample, zSample)`
evaluated by a readout map `S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n)`. -/
noncomputable def empiricalLoss {n nz : ℕ} (m : ℕ)
    (S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n))
    (xSample : Fin m → EuclideanSpace ℝ (Fin n))
    (zSample : Fin m → EuclideanSpace ℝ (Fin nz)) : ℝ :=
  ((m : ℝ)⁻¹) * ∑ i : Fin m, ‖S (zSample i) - xSample i‖ ^ 2

/-- Definitional unfolding of `empiricalLoss`. -/
lemma empiricalLoss_def {n nz : ℕ} (m : ℕ)
    (S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n))
    (xSample : Fin m → EuclideanSpace ℝ (Fin n))
    (zSample : Fin m → EuclideanSpace ℝ (Fin nz)) :
    empiricalLoss m S xSample zSample =
      ((m : ℝ)⁻¹) * ∑ i : Fin m, ‖S (zSample i) - xSample i‖ ^ 2 := rfl

/-- Evaluation rule for `empiricalLoss`. -/
@[simp, grind =]
lemma empiricalLoss_apply {n nz : ℕ} (m : ℕ)
    (S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n))
    (xSample : Fin m → EuclideanSpace ℝ (Fin n))
    (zSample : Fin m → EuclideanSpace ℝ (Fin nz)) :
    empiricalLoss m S xSample zSample =
      ((m : ℝ)⁻¹) * ∑ i : Fin m, ‖S (zSample i) - xSample i‖ ^ 2 := rfl

/-- `empiricalLoss` is always nonnegative. -/
lemma empiricalLoss_nonneg {n nz : ℕ} (m : ℕ)
    (S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n))
    (xSample : Fin m → EuclideanSpace ℝ (Fin n))
    (zSample : Fin m → EuclideanSpace ℝ (Fin nz)) :
    0 ≤ empiricalLoss m S xSample zSample := by
  rw [empiricalLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On an empty sample (`m = 0`), `empiricalLoss` equals `0`. -/
lemma empiricalLoss_zero {n nz : ℕ}
    (S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n))
    (xSample : Fin 0 → EuclideanSpace ℝ (Fin n))
    (zSample : Fin 0 → EuclideanSpace ℝ (Fin nz)) :
    empiricalLoss 0 S xSample zSample = 0 := by
  simp

/-- Clean immersion empirical loss `empiricalLoss m (S ∘ T) x x` written in terms of
`‖x i - S (T (x i))‖ ^ 2`. -/
lemma empiricalLoss_comp_self {n nz : ℕ} (m : ℕ)
    (S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz))
    (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    empiricalLoss m (S ∘ T) x x =
      ((m : ℝ)⁻¹) * ∑ i : Fin m, ‖x i - S (T (x i))‖ ^ 2 := by
  rw [empiricalLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply, norm_sub_rev]

/-- Generalization loss `𝔼[‖X - S (T X)‖ ^ 2]` of a readout `S` composed with an immersion `T`
under state law `μ`. -/
noncomputable def generalizationLoss {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {n nz : ℕ}
    (S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz))
    (X : Ω → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ω, ‖X ω - S (T (X ω))‖ ^ 2 ∂μ

/-- Definitional unfolding of `generalizationLoss`. -/
lemma generalizationLoss_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {n nz : ℕ}
    (S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz))
    (X : Ω → EuclideanSpace ℝ (Fin n)) :
    generalizationLoss μ S T X = ∫ ω, ‖X ω - S (T (X ω))‖ ^ 2 ∂μ := rfl

/-- `generalizationLoss` is always nonnegative. -/
lemma generalizationLoss_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {n nz : ℕ}
    (S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz))
    (X : Ω → EuclideanSpace ℝ (Fin n)) :
    0 ≤ generalizationLoss μ S T X := by
  rw [generalizationLoss_def]
  exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- High-probability generalization excess bound `generalizationExcess L_S L_T D b₀ h σ α ε m`
combining Hoeffding concentration, Markov noise energy, and deterministic Lipschitz perturbation
terms. -/
noncomputable def generalizationExcess (L_S L_T D b₀ h σ α ε : ℝ) (m : ℕ) : ℝ :=
  let M := (L_S * L_T + 1) * D + b₀
  M ^ 2 * Real.sqrt (Real.log (2 / α) / (2 * m)) +
    L_S ^ 2 * (2 / α * (h ^ 2 * σ ^ 2)) +
    2 * L_S * (M + L_S * ε) * (h * σ / Real.sqrt (α / 2)) +
    L_S * (2 * M + L_S * ε) * ε

/-- Definitional unfolding of `generalizationExcess`. -/
lemma generalizationExcess_def (L_S L_T D b₀ h σ α ε : ℝ) (m : ℕ) :
    generalizationExcess L_S L_T D b₀ h σ α ε m =
      let M := (L_S * L_T + 1) * D + b₀
      M ^ 2 * Real.sqrt (Real.log (2 / α) / (2 * m)) +
        L_S ^ 2 * (2 / α * (h ^ 2 * σ ^ 2)) +
        2 * L_S * (M + L_S * ε) * (h * σ / Real.sqrt (α / 2)) +
        L_S * (2 * M + L_S * ε) * ε := rfl

/-- Evaluation rule for `generalizationExcess`. -/
@[simp, grind =]
lemma generalizationExcess_apply (L_S L_T D b₀ h σ α ε : ℝ) (m : ℕ) :
    generalizationExcess L_S L_T D b₀ h σ α ε m =
      let M := (L_S * L_T + 1) * D + b₀
      M ^ 2 * Real.sqrt (Real.log (2 / α) / (2 * m)) +
        L_S ^ 2 * (2 / α * (h ^ 2 * σ ^ 2)) +
        2 * L_S * (M + L_S * ε) * (h * σ / Real.sqrt (α / 2)) +
        L_S * (2 * M + L_S * ε) * ε := rfl

/-- Nonnegativity of `generalizationExcess` under nonnegative problem parameters. -/
lemma generalizationExcess_nonneg {L_S L_T D b₀ h σ α ε : ℝ} {m : ℕ}
    (hLS : 0 ≤ L_S) (hLT : 0 ≤ L_T) (hD : 0 ≤ D) (hb₀ : 0 ≤ b₀)
    (hh : 0 ≤ h) (hσ : 0 ≤ σ) (hα : 0 ≤ α) (hε : 0 ≤ ε) :
    0 ≤ generalizationExcess L_S L_T D b₀ h σ α ε m := by
  rw [generalizationExcess_def]
  dsimp only
  positivity

end LossesAndExcess

/-! ### 2. Deterministic Perturbation and Cauchy–Schwarz Bounds -/

section DeterministicBounds

/-- Pointwise state-reconstruction error bound: if `S` is `L_S`-Lipschitz, `T` is
`L_T`-Lipschitz on `𝒳` with `0 ∈ 𝒳`, and `x ∈ 𝒳` satisfies `‖x‖ ≤ D`, then
`‖x - S (T x)‖ ≤ (L_S * L_T + 1) * D + ‖S (T 0)‖`. -/
theorem norm_sub_comp_le_of_lipschitz {n nz : ℕ} {L_S L_T : ℝ≥0}
    {S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n)}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} {D : ℝ}
    (hS : LipschitzWith L_S S) (hT : LipschitzOnWith L_T T 𝒳)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ 𝒳) (hx : x ∈ 𝒳) (hxD : ‖x‖ ≤ D) :
    ‖x - S (T x)‖ ≤ ((L_S : ℝ) * (L_T : ℝ) + 1) * D + ‖S (T 0)‖ := by
  have hST_lip : ‖S (T x) - S (T 0)‖ ≤ (L_S : ℝ) * (L_T : ℝ) * D := by
    have h1 : ‖S (T x) - S (T 0)‖ ≤ (L_S : ℝ) * ‖T x - T 0‖ := by
      simpa only [dist_eq_norm] using hS.dist_le_mul (T x) (T 0)
    have h2 : ‖T x - T 0‖ ≤ (L_T : ℝ) * ‖x‖ := by
      simpa only [dist_eq_norm, sub_zero] using hT.dist_le_mul x hx 0 h0
    calc
      ‖S (T x) - S (T 0)‖ ≤ (L_S : ℝ) * ‖T x - T 0‖ := h1
      _ ≤ (L_S : ℝ) * ((L_T : ℝ) * ‖x‖) :=
        mul_le_mul_of_nonneg_left h2 L_S.coe_nonneg
      _ ≤ (L_S : ℝ) * ((L_T : ℝ) * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxD L_T.coe_nonneg) L_S.coe_nonneg
      _ = (L_S : ℝ) * (L_T : ℝ) * D := (mul_assoc _ _ _).symm
  have htri : ‖x - S (T x)‖ ≤ ‖x‖ + ‖S (T x) - S (T 0)‖ + ‖S (T 0)‖ := by
    have heq : x - S (T x) = x - (S (T x) - S (T 0)) - S (T 0) := by abel
    calc
      ‖x - S (T x)‖ = ‖x - (S (T x) - S (T 0)) - S (T 0)‖ := by rw [heq]
      _ ≤ ‖x - (S (T x) - S (T 0))‖ + ‖S (T 0)‖ := norm_sub_le _ _
      _ ≤ (‖x‖ + ‖S (T x) - S (T 0)‖) + ‖S (T 0)‖ := by
        gcongr
        exact norm_sub_le _ _
      _ = ‖x‖ + ‖S (T x) - S (T 0)‖ + ‖S (T 0)‖ := rfl
  linarith

/-- Pointwise state-reconstruction error bound when `S (T 0) = 0`. -/
theorem norm_sub_comp_le_of_lipschitz_zero {n nz : ℕ} {L_S L_T : ℝ≥0}
    {S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n)}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} {D : ℝ}
    (hS : LipschitzWith L_S S) (hT : LipschitzOnWith L_T T 𝒳)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ 𝒳) (hx : x ∈ 𝒳) (hxD : ‖x‖ ≤ D)
    (hST0 : S (T 0) = 0) :
    ‖x - S (T x)‖ ≤ ((L_S : ℝ) * (L_T : ℝ) + 1) * D := by
  simpa [hST0] using norm_sub_comp_le_of_lipschitz hS hT h0 hx hxD

private lemma sq_norm_sub_comp_le_of_perturbation {n nz : ℕ} {L_S : ℝ≥0}
    {S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n)}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    {x : EuclideanSpace ℝ (Fin n)} {z v v' : EuclideanSpace ℝ (Fin nz)}
    {M ε : ℝ} (hS : LipschitzWith L_S S) (hM : 0 ≤ M)
    (hxM : ‖x - S (T x)‖ ≤ M) (hε : 0 ≤ ε)
    (hz : z = T x + v + v') (hv' : ‖v'‖ ≤ ε) :
    ‖x - S (T x)‖ ^ 2 ≤ ‖S z - x‖ ^ 2 +
      (L_S : ℝ) ^ 2 * ‖v‖ ^ 2 +
      2 * (L_S : ℝ) * (M + (L_S : ℝ) * ε) * ‖v‖ +
      (L_S : ℝ) * (2 * M + (L_S : ℝ) * ε) * ε := by
  have hdiff : ‖S (T x) - S z‖ ≤ (L_S : ℝ) * (‖v‖ + ε) := by
    have h1 : ‖S (T x) - S z‖ ≤ (L_S : ℝ) * ‖T x - z‖ := by
      simpa only [dist_eq_norm] using hS.dist_le_mul (T x) z
    have h2 : ‖T x - z‖ ≤ ‖v‖ + ε := by
      have htz : T x - z = -(v + v') := by
        rw [hz]
        abel
      rw [htz, norm_neg]
      exact (norm_add_le v v').trans (by gcongr)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L_S.coe_nonneg)
  have hsub_eq : x - S (T x) = (x - S z) + (S z - S (T x)) := by abel
  set A : ℝ := ‖x - S (T x)‖
  set B : ℝ := ‖S z - x‖
  set C : ℝ := (L_S : ℝ) * (‖v‖ + ε)
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  have hC0 : 0 ≤ C := mul_nonneg L_S.coe_nonneg (add_nonneg (norm_nonneg _) hε)
  have htri : A ≤ B + C := by
    calc
      A = ‖(x - S z) + (S z - S (T x))‖ := by rw [← hsub_eq]
      _ ≤ ‖x - S z‖ + ‖S z - S (T x)‖ := norm_add_le _ _
      _ = B + ‖S (T x) - S z‖ := by rw [norm_sub_rev x (S z), norm_sub_rev (S z) (S (T x))]
      _ ≤ B + C := by gcongr
  have hsq_bound : A ^ 2 ≤ B ^ 2 + 2 * M * C + C ^ 2 := by
    rcases le_total A B with hAB | hBA
    · nlinarith
    · have hsub : A - B ≤ C := sub_le_iff_le_add'.mpr htri
      have hsum : A + B ≤ 2 * M := by linarith
      have hprod : (A - B) * (A + B) ≤ C * (2 * M) :=
        mul_le_mul hsub hsum (add_nonneg hA0 hB0) hC0
      nlinarith [sq_nonneg C]
  calc
    A ^ 2 ≤ B ^ 2 + 2 * M * C + C ^ 2 := hsq_bound
    _ = B ^ 2 + (L_S : ℝ) ^ 2 * ‖v‖ ^ 2 +
          2 * (L_S : ℝ) * (M + (L_S : ℝ) * ε) * ‖v‖ +
          (L_S : ℝ) * (2 * M + (L_S : ℝ) * ε) * ε := by
      simp only [C]
      ring

/-- Deterministic perturbation bound comparing the noise-free immersion empirical loss
`empiricalLoss m (S ∘ T) x x` with the perturbed empirical loss `empiricalLoss m S x z` when
`z i = T (x i) + v i + v' i` and `‖v' i‖ ≤ ε`. -/
theorem cleanEmpiricalLoss_le_of_perturbation {n nz m : ℕ} (hm : 1 ≤ m) {L_S : ℝ≥0}
    {S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n)}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {z v v' : Fin m → EuclideanSpace ℝ (Fin nz)}
    {M ε : ℝ} (hS : LipschitzWith L_S S) (hM : 0 ≤ M)
    (hxM : ∀ i, ‖x i - S (T (x i))‖ ≤ M) (hε : 0 ≤ ε)
    (hz : ∀ i, z i = T (x i) + v i + v' i) (hv' : ∀ i, ‖v' i‖ ≤ ε) :
    empiricalLoss m (S ∘ T) x x ≤ empiricalLoss m S x z +
      (L_S : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ i, ‖v i‖ ^ 2) +
      2 * (L_S : ℝ) * (M + (L_S : ℝ) * ε) * ((m : ℝ)⁻¹ * ∑ i, ‖v i‖) +
      (L_S : ℝ) * (2 * M + (L_S : ℝ) * ε) * ε := by
  have hpoint : ∀ i : Fin m,
      ‖x i - S (T (x i))‖ ^ 2 ≤ ‖S (z i) - x i‖ ^ 2 +
        (L_S : ℝ) ^ 2 * ‖v i‖ ^ 2 +
        2 * (L_S : ℝ) * (M + (L_S : ℝ) * ε) * ‖v i‖ +
        (L_S : ℝ) * (2 * M + (L_S : ℝ) * ε) * ε :=
    fun i ↦ sq_norm_sub_comp_le_of_perturbation hS hM (hxM i) hε (hz i) (hv' i)
  have hsum : ∑ i : Fin m, ‖x i - S (T (x i))‖ ^ 2 ≤
      ∑ i : Fin m, ‖S (z i) - x i‖ ^ 2 +
        (L_S : ℝ) ^ 2 * ∑ i : Fin m, ‖v i‖ ^ 2 +
        2 * (L_S : ℝ) * (M + (L_S : ℝ) * ε) * ∑ i : Fin m, ‖v i‖ +
        (m : ℝ) * ((L_S : ℝ) * (2 * M + (L_S : ℝ) * ε) * ε) := by
    calc
      ∑ i : Fin m, ‖x i - S (T (x i))‖ ^ 2
          ≤ ∑ i : Fin m, (‖S (z i) - x i‖ ^ 2 +
              (L_S : ℝ) ^ 2 * ‖v i‖ ^ 2 +
              2 * (L_S : ℝ) * (M + (L_S : ℝ) * ε) * ‖v i‖ +
              (L_S : ℝ) * (2 * M + (L_S : ℝ) * ε) * ε) :=
            Finset.sum_le_sum fun i _ ↦ hpoint i
      _ = ∑ i : Fin m, ‖S (z i) - x i‖ ^ 2 +
            (L_S : ℝ) ^ 2 * ∑ i : Fin m, ‖v i‖ ^ 2 +
            2 * (L_S : ℝ) * (M + (L_S : ℝ) * ε) * ∑ i : Fin m, ‖v i‖ +
            (m : ℝ) * ((L_S : ℝ) * (2 * M + (L_S : ℝ) * ε) * ε) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul]
          ring
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg m))
  rw [empiricalLoss_comp_self]
  refine hmul.trans_eq ?_
  rw [empiricalLoss_def]
  field_simp

/-- Cauchy–Schwarz inequality relating the sample mean of norms to the root-mean-square norm. -/
theorem mean_norm_le_sqrt_mean_sq_norm {E : Type*} [SeminormedAddCommGroup E]
    {m : ℕ} (hm : 1 ≤ m) (v : Fin m → E) :
    ((m : ℝ)⁻¹ * ∑ i, ‖v i‖) ≤ Real.sqrt ((m : ℝ)⁻¹ * ∑ i, ‖v i‖ ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖v i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    ((m : ℝ)⁻¹ * ∑ i, ‖v i‖) ^ 2
        = (m : ℝ)⁻¹ ^ 2 * (∑ i, ‖v i‖) ^ 2 := by ring
    _ ≤ (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * ∑ i, ‖v i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (m : ℝ)⁻¹ * ∑ i, ‖v i‖ ^ 2 := by
      field_simp

/-- Combined deterministic perturbation and Cauchy–Schwarz inequality bounding the clean
immersion empirical loss by the perturbed empirical loss and the mean squared noise energy. -/
theorem cleanEmpiricalLoss_le_of_perturbation_cs {n nz m : ℕ} (hm : 1 ≤ m) {L_S : ℝ≥0}
    {S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n)}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {z v v' : Fin m → EuclideanSpace ℝ (Fin nz)}
    {M ε : ℝ} (hS : LipschitzWith L_S S) (hM : 0 ≤ M)
    (hxM : ∀ i, ‖x i - S (T (x i))‖ ≤ M) (hε : 0 ≤ ε)
    (hz : ∀ i, z i = T (x i) + v i + v' i) (hv' : ∀ i, ‖v' i‖ ≤ ε) :
    empiricalLoss m (S ∘ T) x x ≤ empiricalLoss m S x z +
      (L_S : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ i, ‖v i‖ ^ 2) +
      2 * (L_S : ℝ) * (M + (L_S : ℝ) * ε) * Real.sqrt ((m : ℝ)⁻¹ * ∑ i, ‖v i‖ ^ 2) +
      (L_S : ℝ) * (2 * M + (L_S : ℝ) * ε) * ε := by
  have h1 := cleanEmpiricalLoss_le_of_perturbation hm hS hM hxM hε hz hv'
  have h2 := mean_norm_le_sqrt_mean_sq_norm hm v
  have hcoeff : 0 ≤ 2 * (L_S : ℝ) * (M + (L_S : ℝ) * ε) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h2 hcoeff
  linarith

end DeterministicBounds

/-! ### 3. Markov Tail Bound for Observer Noise Energy -/

section MarkovBound

/-- Markov tail bound for nonnegative integrable random variables: if `0 ≤ᵐ[μ] Y` and
`∫ ω, Y ω ∂μ ≤ c` with `0 ≤ c` and `0 < α`, then `μ.real {ω | 2 / α * c < Y ω} ≤ α / 2`. -/
theorem prob_mean_noiseSq_gt_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_meas : AEMeasurable Y μ) (hY_nonneg : 0 ≤ᵐ[μ] Y)
    (hY_int : MeasureTheory.Integrable Y μ) {c α : ℝ}
    (hc : 0 ≤ c) (hY_exp : ∫ ω, Y ω ∂μ ≤ c) (hα : 0 < α) :
    μ.real {ω | 2 / α * c < Y ω} ≤ α / 2 := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have h_nonneg : 0 ≤ ∫ ω, Y ω ∂μ := MeasureTheory.integral_nonneg_of_ae hY_nonneg
    have h_zero : ∫ ω, Y ω ∂μ = 0 := le_antisymm hY_exp h_nonneg
    have hY_ae : Y =ᵐ[μ] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hY_nonneg
        ⟨hY_meas.aestronglyMeasurable, hY_int.2⟩).mp h_zero
    have hnull : μ {ω | (0 : ℝ) < Y ω} = 0 :=
      MeasureTheory.measure_mono_null (fun _ h ↦ ne_of_gt h) (MeasureTheory.ae_iff.mp hY_ae)
    have hreal : μ.real {ω | 2 / α * 0 < Y ω} = 0 := by
      simp [MeasureTheory.measureReal_def, hnull]
    rw [hreal]
    positivity
  · set t : ℝ := 2 / α * c
    have ht_pos : 0 < t := by positivity
    have hmono : μ.real {ω | t < Y ω} ≤ μ.real {ω | t ≤ Y ω} :=
      MeasureTheory.measureReal_mono (fun _ (h : t < Y _) ↦ le_of_lt h)
    have hmarkov : t * μ.real {ω | t ≤ Y ω} ≤ ∫ ω, Y ω ∂μ :=
      MeasureTheory.mul_meas_ge_le_integral_of_nonneg hY_nonneg hY_int t
    have hle_c : t * μ.real {ω | t ≤ Y ω} ≤ c := hmarkov.trans hY_exp
    have hdiv : μ.real {ω | t ≤ Y ω} ≤ c / t := (le_div_iff₀' ht_pos).mpr hle_c
    have hct : c / t = α / 2 := by
      have hc_ne : c ≠ 0 := ne_of_gt hc_pos
      have hα_ne : α ≠ 0 := ne_of_gt hα
      simp only [t]
      field_simp
    exact hmono.trans (hdiv.trans_eq hct)

/-- Counterexample showing that replacing `2 / α` by `1 / (1 - α / 2)` in Markov's inequality
does not yield confidence `1 - α / 2`: under the uniform probability measure on `Bool`, the
nonnegative random variable `Y b = if b then 2 else 0` has expectation `1`, yet at `α = 1 / 2`
satisfies `μ.real {b | Y b ≤ 1 / (1 - α / 2) * 1} = 1 / 2 < 1 - α / 2`. -/
theorem exists_not_prob_mean_noiseSq_le_one_div_one_sub_half :
    ∃ (μ : MeasureTheory.Measure Bool) (_ : MeasureTheory.IsProbabilityMeasure μ)
      (Y : Bool → ℝ), 0 ≤ᵐ[μ] Y ∧ MeasureTheory.Integrable Y μ ∧
      ∫ b, Y b ∂μ = 1 ∧
      let α : ℝ := 1 / 2
      μ.real {b | Y b ≤ 1 / (1 - α / 2) * 1} < 1 - α / 2 := by
  let μ : MeasureTheory.Measure Bool :=
    (1 / 2 : ℝ≥0) • MeasureTheory.Measure.dirac true +
      (1 / 2 : ℝ≥0) • MeasureTheory.Measure.dirac false
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, ENNReal.inv_two_add_inv_two]
  have hμ_prob : MeasureTheory.IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let Y : Bool → ℝ := fun b ↦ if b then 2 else 0
  have hY_nonneg : 0 ≤ᵐ[μ] Y := Filter.Eventually.of_forall fun b ↦ by
    cases b <;> simp [Y]
  have hY_int : MeasureTheory.Integrable Y μ := MeasureTheory.Integrable.of_finite
  have hY_exp : ∫ b, Y b ∂μ = 1 := by
    have h1 : MeasureTheory.Integrable Y ((1 / 2 : ℝ≥0) • MeasureTheory.Measure.dirac true) :=
      MeasureTheory.Integrable.of_finite
    have h2 : MeasureTheory.Integrable Y ((1 / 2 : ℝ≥0) • MeasureTheory.Measure.dirac false) :=
      MeasureTheory.Integrable.of_finite
    rw [MeasureTheory.integral_add_measure h1 h2,
      MeasureTheory.integral_smul_nnreal_measure, MeasureTheory.integral_smul_nnreal_measure,
      MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
    simp only [Y, ↓reduceIte, Bool.false_eq_true, smul_zero, add_zero]
    rw [NNReal.smul_def]
    norm_num
  refine ⟨μ, hμ_prob, Y, hY_nonneg, hY_int, hY_exp, ?_⟩
  dsimp only
  have hset : {b : Bool | Y b ≤ 1 / (1 - (1 / 2 : ℝ) / 2) * 1} = {false} := by
    ext b
    cases b <;> simp [Y] <;> norm_num
  rw [hset]
  have hmeas : μ {false} = (1 / 2 : ℝ≥0∞) := by
    simp [μ]
  rw [MeasureTheory.measureReal_def, hmeas]
  norm_num

end MarkovBound

/-! ### 4. Hoeffding Empirical-Process Tail Bound -/

section HoeffdingBound

private lemma prob_generalization_sub_cleanEmpirical_gt_le_aux
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {n m : ℕ} (hm : 1 ≤ m) {M R δ : ℝ} (hM : 0 ≤ M) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf_cont : Continuous f)
    (hX_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω - f (X i ω)‖ ≤ M)
    (hX_exp : ∀ i, ∫ ω, ‖X i ω - f (X i ω)‖ ^ 2 ∂μ = R) :
    μ.real {ω | M ^ 2 * Real.sqrt (Real.log (1 / δ) / (2 * m)) <
      R - ((m : ℝ)⁻¹ * ∑ i, ‖X i ω - f (X i ω)‖ ^ 2)} ≤ δ := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hm_pos : 0 < m := hm
    let i₀ : Fin m := ⟨0, hm_pos⟩
    have h0_ae : ∀ᵐ ω ∂μ, ‖X i₀ ω - f (X i₀ ω)‖ ^ 2 = 0 := by
      filter_upwards [hX_bound i₀] with ω hω
      have hnorm0 : ‖X i₀ ω - f (X i₀ ω)‖ = 0 := le_antisymm hω (norm_nonneg _)
      simp [hnorm0]
    have hR0 : R = 0 := by
      rw [← hX_exp i₀, MeasureTheory.integral_congr_ae h0_ae, MeasureTheory.integral_zero]
    have hall_ae : ∀ᵐ ω ∂μ, ∀ i : Fin m, ‖X i ω - f (X i ω)‖ ^ 2 = 0 := by
      rw [MeasureTheory.ae_all_iff]
      intro i
      filter_upwards [hX_bound i] with ω hω
      have hnorm0 : ‖X i ω - f (X i ω)‖ = 0 := le_antisymm hω (norm_nonneg _)
      simp [hnorm0]
    have hdiff_ae : ∀ᵐ ω ∂μ, R - ((m : ℝ)⁻¹ * ∑ i, ‖X i ω - f (X i ω)‖ ^ 2) = 0 := by
      filter_upwards [hall_ae] with ω hω
      simp [hR0, hω]
    have hnull : μ {ω | (0 : ℝ) < R - ((m : ℝ)⁻¹ * ∑ i, ‖X i ω - f (X i ω)‖ ^ 2)} = 0 := by
      refine MeasureTheory.measure_mono_null (fun ω h ↦ ?_) (MeasureTheory.ae_iff.mp hdiff_ae)
      exact ne_of_gt h
    have hreal : μ.real {ω | (0 : ℝ) ^ 2 * Real.sqrt (Real.log (1 / δ) / (2 * m)) <
        R - ((m : ℝ)⁻¹ * ∑ i, ‖X i ω - f (X i ω)‖ ^ 2)} = 0 := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        MeasureTheory.measureReal_def, hnull, ENNReal.toReal_zero]
    rw [hreal]
    exact le_of_lt hδ_pos
  · have hlog_nonneg : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg (one_le_one_div hδ_pos hδ_le)
    have harg_nonneg : 0 ≤ Real.log (1 / δ) / (2 * m) := by positivity
    set t : ℝ := M ^ 2 * Real.sqrt (Real.log (1 / δ) / (2 * m))
    have ht_nonneg : 0 ≤ t := by positivity
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ R - ‖x - f x‖ ^ 2
    have hg_cont : Continuous g :=
      continuous_const.sub ((continuous_id.sub hf_cont).norm.pow 2)
    have hg_meas : Measurable g := hg_cont.measurable
    let W : Fin m → Ω → ℝ := fun i ↦ g ∘ X i
    have hW_indep : ProbabilityTheory.iIndepFun W μ :=
      hX_indep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hW_meas : ∀ i, AEMeasurable (W i) μ :=
      fun i ↦ hg_meas.comp_aemeasurable (hX_meas i)
    have hW_mem : ∀ i, ∀ᵐ ω ∂μ, W i ω ∈ Set.Icc (R - M ^ 2) R := by
      intro i
      filter_upwards [hX_bound i] with ω hω
      have hsq : ‖X i ω - f (X i ω)‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hω 2
      exact ⟨sub_le_sub_left hsq R, sub_le_self R (sq_nonneg _)⟩
    have hW_exp : ∀ i, μ[W i] = 0 := by
      intro i
      have hsq_meas : AEMeasurable (fun ω ↦ ‖X i ω - f (X i ω)‖ ^ 2) μ :=
        ((continuous_id.sub hf_cont).norm.pow 2).measurable.comp_aemeasurable (hX_meas i)
      have hsq_mem : ∀ᵐ ω ∂μ, ‖X i ω - f (X i ω)‖ ^ 2 ∈ Set.Icc (0 : ℝ) (M ^ 2) := by
        filter_upwards [hX_bound i] with ω hω
        exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) hω 2⟩
      have hsq_int : MeasureTheory.Integrable (fun ω ↦ ‖X i ω - f (X i ω)‖ ^ 2) μ :=
        MeasureTheory.Integrable.of_mem_Icc 0 (M ^ 2) hsq_meas hsq_mem
      have hW_eq : W i = fun ω ↦ R - ‖X i ω - f (X i ω)‖ ^ 2 := rfl
      rw [hW_eq, MeasureTheory.integral_sub (MeasureTheory.integrable_const R) hsq_int,
        MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul,
        hX_exp i, sub_self]
    let c : ℝ≥0 := (‖R - (R - M ^ 2)‖₊ / 2) ^ 2
    have hW_subG : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ProbabilityTheory.HasSubgaussianMGF (W i) c μ :=
      fun i _ ↦ ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (hW_meas i) (hW_mem i) (hW_exp i)
    set ε₀ : ℝ := (m : ℝ) * t
    have hε₀_nonneg : 0 ≤ ε₀ := by positivity
    have hhoeff := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      hW_indep hW_subG hε₀_nonneg
    have hsub : {ω | t < R - ((m : ℝ)⁻¹ * ∑ i, ‖X i ω - f (X i ω)‖ ^ 2)} ⊆
        {ω | ε₀ ≤ ∑ i : Fin m, W i ω} := by
      intro ω hω
      have hle : t ≤ R - ((m : ℝ)⁻¹ * ∑ i, ‖X i ω - f (X i ω)‖ ^ 2) := le_of_lt hω
      have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul := mul_le_mul_of_nonneg_left hle hm_nonneg
      have hsum_eq : ∑ i : Fin m, W i ω =
          (m : ℝ) * (R - ((m : ℝ)⁻¹ * ∑ i, ‖X i ω - f (X i ω)‖ ^ 2)) := by
        simp only [W, g, Function.comp_apply, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        field_simp
      exact hmul.trans_eq hsum_eq.symm
    have hmono := MeasureTheory.measureReal_mono (μ := μ) hsub
    have hc_real : (c : ℝ) = M ^ 4 / 4 := by
      have hsub_eq : R - (R - M ^ 2) = M ^ 2 := by ring
      have hnn_coe : (‖R - (R - M ^ 2)‖₊ : ℝ) = M ^ 2 := by
        rw [coe_nnNorm, hsub_eq, Real.norm_of_nonneg (sq_nonneg M)]
      dsimp only [c]
      rw [NNReal.coe_pow, NNReal.coe_div, hnn_coe, NNReal.coe_ofNat]
      ring
    have hexp_eq : -ε₀ ^ 2 / (2 * ∑ _i : Fin m, (c : ℝ)) = Real.log δ := by
      have hsum_c : ∑ _i : Fin m, (c : ℝ) = (m : ℝ) * (M ^ 4 / 4) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hc_real]
      have hsqrt_sq : Real.sqrt (Real.log (1 / δ) / (2 * m)) ^ 2 =
          Real.log (1 / δ) / (2 * m) :=
        Real.sq_sqrt harg_nonneg
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      rw [hsum_c]
      calc
        -ε₀ ^ 2 / (2 * ((m : ℝ) * (M ^ 4 / 4)))
            = -((m : ℝ) ^ 2 * (M ^ 4 * Real.sqrt (Real.log (1 / δ) / (2 * m)) ^ 2)) /
                (2 * ((m : ℝ) * (M ^ 4 / 4))) := by
              simp only [ε₀, t]
              ring
        _ = -((m : ℝ) ^ 2 * (M ^ 4 * (Real.log (1 / δ) / (2 * m)))) /
              (2 * ((m : ℝ) * (M ^ 4 / 4))) := by rw [hsqrt_sq]
        _ = -Real.log (1 / δ) := by
              field_simp
              ring
        _ = Real.log δ := by rw [one_div, Real.log_inv, neg_neg]
    refine hmono.trans (hhoeff.trans_eq ?_)
    rw [NNReal.coe_sum, hexp_eq, Real.exp_log hδ_pos]

/-- Hoeffding concentration bound for bounded independent state samples: if `‖X i ω - f (X i ω)‖
is almost surely bounded by `M` with common squared expectation `R`, then the clean empirical
loss underestimates `R` by more than `M ^ 2 * √(log (2 / α) / (2 * m))` with probability at most
`α / 2`. -/
theorem prob_generalization_sub_cleanEmpirical_gt_le
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {n m : ℕ} (hm : 1 ≤ m) {M R α : ℝ} (hM : 0 ≤ M) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf_cont : Continuous f)
    (hX_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω - f (X i ω)‖ ≤ M)
    (hX_exp : ∀ i, ∫ ω, ‖X i ω - f (X i ω)‖ ^ 2 ∂μ = R) :
    μ.real {ω | M ^ 2 * Real.sqrt (Real.log (2 / α) / (2 * m)) <
      R - ((m : ℝ)⁻¹ * ∑ i, ‖X i ω - f (X i ω)‖ ^ 2)} ≤ α / 2 := by
  have h1 : 1 / (α / 2) = 2 / α := by ring
  rw [← h1]
  exact prob_generalization_sub_cleanEmpirical_gt_le_aux μ hm hM
    (by positivity) (by linarith) hX_indep hX_meas hf_cont hX_bound hX_exp

/-- Two-sided-confidence Hoeffding variant with `log (4 / α)` bounding the downward deviation
probability by `α / 4` (and hence by `α / 2`). -/
theorem prob_generalization_sub_cleanEmpirical_gt_log_four_le
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {n m : ℕ} (hm : 1 ≤ m) {M R α : ℝ} (hM : 0 ≤ M) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf_cont : Continuous f)
    (hX_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω - f (X i ω)‖ ≤ M)
    (hX_exp : ∀ i, ∫ ω, ‖X i ω - f (X i ω)‖ ^ 2 ∂μ = R) :
    μ.real {ω | M ^ 2 * Real.sqrt (Real.log (4 / α) / (2 * m)) <
      R - ((m : ℝ)⁻¹ * ∑ i, ‖X i ω - f (X i ω)‖ ^ 2)} ≤ α / 4 := by
  have h1 : 1 / (α / 4) = 4 / α := by ring
  rw [← h1]
  exact prob_generalization_sub_cleanEmpirical_gt_le_aux μ hm hM
    (by positivity) (by linarith) hX_indep hX_meas hf_cont hX_bound hX_exp

/-- Two-sided-confidence Hoeffding variant with `log (4 / α)` bounding the downward deviation
probability by `α / 2`. -/
theorem prob_generalization_sub_cleanEmpirical_gt_log_four_le_half
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {n m : ℕ} (hm : 1 ≤ m) {M R α : ℝ} (hM : 0 ≤ M) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf_cont : Continuous f)
    (hX_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω - f (X i ω)‖ ≤ M)
    (hX_exp : ∀ i, ∫ ω, ‖X i ω - f (X i ω)‖ ^ 2 ∂μ = R) :
    μ.real {ω | M ^ 2 * Real.sqrt (Real.log (4 / α) / (2 * m)) <
      R - ((m : ℝ)⁻¹ * ∑ i, ‖X i ω - f (X i ω)‖ ^ 2)} ≤ α / 2 :=
  (prob_generalization_sub_cleanEmpirical_gt_log_four_le μ hm hM hα_pos hα_le
    hX_indep hX_meas hf_cont hX_bound hX_exp).trans (by linarith)

end HoeffdingBound

/-! ### 5. Main Generalization Bound, Wang–Manchester Specialization, and Monotonicity -/

section MainTheorem

private lemma exists_continuous_extension_of_lipschitzOn {n nz : ℕ} {L_T : ℝ≥0}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (hT : LipschitzOnWith L_T T 𝒳) :
    ∃ T' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz),
      Continuous T' ∧ ∀ x ∈ 𝒳, T' x = T x := by
  let fPi : EuclideanSpace ℝ (Fin n) → (Fin nz → ℝ) := fun x i ↦ T x i
  have hfPi_lip : LipschitzOnWith L_T fPi 𝒳 := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hdist : dist (fPi x) (fPi y) ≤ dist (T x) (T y) := by
      rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg (T x - T y))]
      intro i
      simpa only [fPi, Pi.sub_apply, PiLp.sub_apply] using PiLp.norm_apply_le (T x - T y) i
    exact hdist.trans (hT.dist_le_mul x hx y hy)
  obtain ⟨gPi, hgPi_lip, hgPi_eq⟩ := hfPi_lip.extend_pi
  refine ⟨fun x ↦ (EuclideanSpace.equiv (Fin nz) ℝ).symm (gPi x),
    (EuclideanSpace.equiv (Fin nz) ℝ).symm.continuous.comp hgPi_lip.continuous,
    fun x hx ↦ ?_⟩
  ext i
  exact congrFun (hgPi_eq hx).symm i

/-- **Generalization Loss Bound for Lipschitz-Bounded KKL Observers**:
Given `m ≥ 1` independent state samples `X i` supported almost surely in a `D`-ball within `𝒳`
(`0 ∈ 𝒳`), an `L_T`-Lipschitz immersion `T` on `𝒳`, an `L_S`-Lipschitz readout `S`, and
perturbed observer states `Z i ω = T (X i ω) + V i ω + V' i ω` with bounded transient error
`‖V' i ω‖ ≤ ε` and mean-square stochastic noise expectation `≤ h ^ 2 * σ ^ 2`, the
generalization loss is bounded by `empiricalLoss + generalizationExcess` with probability at least
`1 - α`. -/
theorem generalization_loss_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {n nz m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {L_S L_T : ℝ≥0}
    {S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n)} (hS : LipschitzWith L_S S)
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (hT : LipschitzOnWith L_T T 𝒳)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ 𝒳) {D : ℝ} (hD : 0 ≤ D)
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_indep : ProbabilityTheory.iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (hX_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ 𝒳) (hX_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ D)
    (hX_exp : ∀ i,
      ∫ ω, ‖X i ω - S (T (X i ω))‖ ^ 2 ∂μ = generalizationLoss μ S T (X ⟨0, hm⟩))
    {V V' : Fin m → Ω → EuclideanSpace ℝ (Fin nz)}
    {ε : ℝ} (hε : 0 ≤ ε) (hV' : ∀ i ω, ‖V' i ω‖ ≤ ε)
    {h σ : ℝ} (hh : 0 ≤ h) (hσ : 0 ≤ σ)
    (hV_int : MeasureTheory.Integrable (fun ω ↦ (m : ℝ)⁻¹ * ∑ i, ‖V i ω‖ ^ 2) μ)
    (hV_exp : ∫ ω, (m : ℝ)⁻¹ * ∑ i, ‖V i ω‖ ^ 2 ∂μ ≤ h ^ 2 * σ ^ 2)
    {Z : Fin m → Ω → EuclideanSpace ℝ (Fin nz)}
    (hZ : ∀ i ω, Z i ω = T (X i ω) + V i ω + V' i ω) :
    1 - α ≤ μ.real {ω | generalizationLoss μ S T (X ⟨0, hm⟩) ≤
      empiricalLoss m S (fun i ↦ X i ω) (fun i ↦ Z i ω) +
        generalizationExcess L_S L_T D ‖S (T 0)‖ h σ α ε m} := by
  set M : ℝ := ((L_S : ℝ) * (L_T : ℝ) + 1) * D + ‖S (T 0)‖
  have hM : 0 ≤ M := by positivity
  obtain ⟨T', hT'_cont, hT'_eq⟩ := exists_continuous_extension_of_lipschitzOn hT
  let f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := S ∘ T'
  have hf'_cont : Continuous f' := hS.continuous.comp hT'_cont
  have hX_bound' : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω - f' (X i ω)‖ ≤ M := by
    intro i
    filter_upwards [hX_mem i, hX_bound i] with ω hω_mem hω_D
    simp only [f', Function.comp_apply, hT'_eq (X i ω) hω_mem]
    exact norm_sub_comp_le_of_lipschitz hS hT h0 hω_mem hω_D
  have hX_exp' : ∀ i,
      ∫ ω, ‖X i ω - f' (X i ω)‖ ^ 2 ∂μ = generalizationLoss μ S T (X ⟨0, hm⟩) := by
    intro i
    rw [← hX_exp i]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hX_mem i] with ω hω_mem
    simp only [f', Function.comp_apply, hT'_eq (X i ω) hω_mem]
  have hHoeff := prob_generalization_sub_cleanEmpirical_gt_le μ hm hM hα_pos hα_le
    hX_indep (fun i ↦ (hX_meas i).aemeasurable) hf'_cont hX_bound' hX_exp'
  let Y : Ω → ℝ := fun ω ↦ (m : ℝ)⁻¹ * ∑ i, ‖V i ω‖ ^ 2
  have hY_nonneg : 0 ≤ᵐ[μ] Y := Filter.Eventually.of_forall fun ω ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hMarkov := prob_mean_noiseSq_gt_le μ hV_int.aestronglyMeasurable.aemeasurable
    hY_nonneg hV_int (mul_nonneg (sq_nonneg h) (sq_nonneg σ)) hV_exp hα_pos
  let G : Set Ω := {ω | ∀ i : Fin m, X i ω ∈ 𝒳 ∧ ‖X i ω‖ ≤ D}
  have hG_ae : ∀ᵐ ω ∂μ, ω ∈ G :=
    MeasureTheory.ae_all_iff.mpr fun i ↦ (hX_mem i).and (hX_bound i)
  have hGc_null : μ Gᶜ = 0 := MeasureTheory.ae_iff.mp hG_ae
  have hGc_real : μ.real Gᶜ = 0 := by
    simp only [MeasureTheory.measureReal_def, hGc_null, ENNReal.toReal_zero]
  let E₁ : Set Ω := {ω | 2 / α * (h ^ 2 * σ ^ 2) < Y ω}
  let E₂ : Set Ω := {ω | M ^ 2 * Real.sqrt (Real.log (2 / α) / (2 * m)) <
    generalizationLoss μ S T (X ⟨0, hm⟩) - ((m : ℝ)⁻¹ * ∑ i, ‖X i ω - f' (X i ω)‖ ^ 2)}
  let Good : Set Ω := {ω | generalizationLoss μ S T (X ⟨0, hm⟩) ≤
    empiricalLoss m S (fun i ↦ X i ω) (fun i ↦ Z i ω) +
      generalizationExcess L_S L_T D ‖S (T 0)‖ h σ α ε m}
  have hsub : Goodᶜ ⊆ E₁ ∪ E₂ ∪ Gᶜ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    rcases hnot with ⟨⟨hE₁, hE₂⟩, hωG⟩
    have hY_le : Y ω ≤ 2 / α * (h ^ 2 * σ ^ 2) := not_lt.mp hE₁
    have hsqrt_le : Real.sqrt (Y ω) ≤ h * σ / Real.sqrt (α / 2) := by
      have h1 : Real.sqrt (Y ω) ≤ Real.sqrt (2 / α * (h ^ 2 * σ ^ 2)) :=
        Real.sqrt_le_sqrt hY_le
      have h2 : Real.sqrt (2 / α * (h ^ 2 * σ ^ 2)) = h * σ / Real.sqrt (α / 2) := by
        have h_eq : 2 / α * (h ^ 2 * σ ^ 2) = (h * σ) ^ 2 / (α / 2) := by ring
        rw [h_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_nonneg hh hσ)]
      exact h1.trans_eq h2
    have hxM : ∀ i, ‖X i ω - S (T (X i ω))‖ ≤ M :=
      fun i ↦ norm_sub_comp_le_of_lipschitz hS hT h0 (hωG i).1 (hωG i).2
    have hdet := cleanEmpiricalLoss_le_of_perturbation_cs hm hS hM hxM hε
      (fun i ↦ hZ i ω) (fun i ↦ hV' i ω)
    have hf'_eq_sum : ∑ i : Fin m, ‖X i ω - f' (X i ω)‖ ^ 2 =
        ∑ i : Fin m, ‖X i ω - S (T (X i ω))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [f', Function.comp_apply, hT'_eq (X i ω) (hωG i).1]
    have hhoeff_le : generalizationLoss μ S T (X ⟨0, hm⟩) ≤
        empiricalLoss m (S ∘ T) (fun i ↦ X i ω) (fun i ↦ X i ω) +
          M ^ 2 * Real.sqrt (Real.log (2 / α) / (2 * m)) := by
      have hle : generalizationLoss μ S T (X ⟨0, hm⟩) -
          ((m : ℝ)⁻¹ * ∑ i, ‖X i ω - f' (X i ω)‖ ^ 2) ≤
          M ^ 2 * Real.sqrt (Real.log (2 / α) / (2 * m)) := not_lt.mp hE₂
      rw [hf'_eq_sum, ← empiricalLoss_comp_self] at hle
      linarith
    have hLS_nonneg : 0 ≤ (L_S : ℝ) := L_S.coe_nonneg
    have hterm1 : (L_S : ℝ) ^ 2 * Y ω ≤ (L_S : ℝ) ^ 2 * (2 / α * (h ^ 2 * σ ^ 2)) :=
      mul_le_mul_of_nonneg_left hY_le (sq_nonneg _)
    have hterm2 : 2 * (L_S : ℝ) * (M + (L_S : ℝ) * ε) * Real.sqrt (Y ω) ≤
        2 * (L_S : ℝ) * (M + (L_S : ℝ) * ε) * (h * σ / Real.sqrt (α / 2)) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    have hgood : ω ∈ Good := by
      change generalizationLoss μ S T (X ⟨0, hm⟩) ≤
        empiricalLoss m S (fun i ↦ X i ω) (fun i ↦ Z i ω) +
          generalizationExcess L_S L_T D ‖S (T 0)‖ h σ α ε m
      rw [generalizationExcess_def]
      dsimp only [M] at hdet hhoeff_le hterm1 hterm2 ⊢
      linarith
    exact hω hgood
  have hunion : μ.real Goodᶜ ≤ α := by
    calc
      μ.real Goodᶜ ≤ μ.real (E₁ ∪ E₂ ∪ Gᶜ) := MeasureTheory.measureReal_mono hsub
      _ ≤ μ.real (E₁ ∪ E₂) + μ.real Gᶜ := MeasureTheory.measureReal_union_le _ _
      _ ≤ (μ.real E₁ + μ.real E₂) + μ.real Gᶜ := by
        gcongr
        exact MeasureTheory.measureReal_union_le E₁ E₂
      _ ≤ (α / 2 + α / 2) + 0 := by
        rw [hGc_real]
        gcongr
      _ = α := by ring
  have huniv : (1 : ℝ) ≤ μ.real Good + μ.real Goodᶜ := by
    calc
      (1 : ℝ) = μ.real Set.univ := MeasureTheory.probReal_univ.symm
      _ = μ.real (Good ∪ Goodᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ.real Good + μ.real Goodᶜ := MeasureTheory.measureReal_union_le _ _
  linarith

/-- Specialization of `generalization_loss_bound` to a ReLU Wang–Manchester neural network
`net : NeuralNetwork.WangManchesterNet nz hiddenOutDim n` satisfying `net.eval relu (T 0) = 0`. -/
theorem wangManchester_kkl_generalization_loss_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {n hiddenOutDim nz m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (net : NeuralNetwork.WangManchesterNet nz hiddenOutDim n)
    {L_T : ℝ≥0} {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (hT : LipschitzOnWith L_T T 𝒳)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ 𝒳)
    (hNet0 : net.eval NeuralNetwork.relu (T 0) = 0)
    {D : ℝ} (hD : 0 ≤ D)
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_indep : ProbabilityTheory.iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (hX_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ 𝒳) (hX_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ D)
    (hX_exp : ∀ i, ∫ ω, ‖X i ω - net.eval NeuralNetwork.relu (T (X i ω))‖ ^ 2 ∂μ =
      generalizationLoss μ (net.eval NeuralNetwork.relu) T (X ⟨0, hm⟩))
    {V V' : Fin m → Ω → EuclideanSpace ℝ (Fin nz)}
    {ε : ℝ} (hε : 0 ≤ ε) (hV' : ∀ i ω, ‖V' i ω‖ ≤ ε)
    {h σ : ℝ} (hh : 0 ≤ h) (hσ : 0 ≤ σ)
    (hV_int : MeasureTheory.Integrable (fun ω ↦ (m : ℝ)⁻¹ * ∑ i, ‖V i ω‖ ^ 2) μ)
    (hV_exp : ∫ ω, (m : ℝ)⁻¹ * ∑ i, ‖V i ω‖ ^ 2 ∂μ ≤ h ^ 2 * σ ^ 2)
    {Z : Fin m → Ω → EuclideanSpace ℝ (Fin nz)}
    (hZ : ∀ i ω, Z i ω = T (X i ω) + V i ω + V' i ω) :
    1 - α ≤ μ.real {ω | generalizationLoss μ (net.eval NeuralNetwork.relu) T (X ⟨0, hm⟩) ≤
      empiricalLoss m (net.eval NeuralNetwork.relu) (fun i ↦ X i ω) (fun i ↦ Z i ω) +
        generalizationExcess net.lipBound L_T D 0 h σ α ε m} := by
  have hbound := generalization_loss_bound μ hm hα_pos hα_le net.lipschitzWith_relu
    hT h0 hD hX_indep hX_meas hX_mem hX_bound hX_exp hε hV' hh hσ hV_int hV_exp hZ
  have hnorm0 : ‖net.eval NeuralNetwork.relu (T 0)‖ = 0 := by rw [hNet0, norm_zero]
  rw [hnorm0] at hbound
  exact hbound

/-- Specialization of `wangManchester_kkl_generalization_loss_bound` expressing the noise gain via
the continuous-time LTI observer $H_2$ norm `Dynamics.ltiH2Norm A B`. -/
theorem wangManchester_kkl_ltiH2_generalization_loss_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {n hiddenOutDim nz p m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (net : NeuralNetwork.WangManchesterNet nz hiddenOutDim n)
    (A : Matrix (Fin nz) (Fin nz) ℝ) (B : Matrix (Fin nz) (Fin p) ℝ)
    {L_T : ℝ≥0} {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (hT : LipschitzOnWith L_T T 𝒳)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ 𝒳)
    (hNet0 : net.eval NeuralNetwork.relu (T 0) = 0)
    {D : ℝ} (hD : 0 ≤ D)
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_indep : ProbabilityTheory.iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (hX_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ 𝒳) (hX_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ D)
    (hX_exp : ∀ i, ∫ ω, ‖X i ω - net.eval NeuralNetwork.relu (T (X i ω))‖ ^ 2 ∂μ =
      generalizationLoss μ (net.eval NeuralNetwork.relu) T (X ⟨0, hm⟩))
    {V V' : Fin m → Ω → EuclideanSpace ℝ (Fin nz)}
    {ε : ℝ} (hε : 0 ≤ ε) (hV' : ∀ i ω, ‖V' i ω‖ ≤ ε)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hV_int : MeasureTheory.Integrable (fun ω ↦ (m : ℝ)⁻¹ * ∑ i, ‖V i ω‖ ^ 2) μ)
    (hV_exp : ∫ ω, (m : ℝ)⁻¹ * ∑ i, ‖V i ω‖ ^ 2 ∂μ ≤ Dynamics.ltiH2Norm A B ^ 2 * σ ^ 2)
    {Z : Fin m → Ω → EuclideanSpace ℝ (Fin nz)}
    (hZ : ∀ i ω, Z i ω = T (X i ω) + V i ω + V' i ω) :
    1 - α ≤ μ.real {ω | generalizationLoss μ (net.eval NeuralNetwork.relu) T (X ⟨0, hm⟩) ≤
      empiricalLoss m (net.eval NeuralNetwork.relu) (fun i ↦ X i ω) (fun i ↦ Z i ω) +
        generalizationExcess net.lipBound L_T D 0 (Dynamics.ltiH2Norm A B) σ α ε m} :=
  wangManchester_kkl_generalization_loss_bound μ hm hα_pos hα_le net hT h0 hNet0 hD
    hX_indep hX_meas hX_mem hX_bound hX_exp hε hV' (Dynamics.ltiH2Norm_nonneg A B) hσ
    hV_int hV_exp hZ

/-- Monotonicity of `generalizationExcess` in the neural network Lipschitz bound `L_S`:
tighter Lipschitz bounds yield smaller excess generalization error bounds. -/
theorem generalizationExcess_mono_lipschitz
    {L₁ L₂ L_T D b₀ h σ α ε : ℝ} {m : ℕ}
    (hL₁ : 0 ≤ L₁) (hL₁₂ : L₁ ≤ L₂) (hLT : 0 ≤ L_T) (hD : 0 ≤ D)
    (hb₀ : 0 ≤ b₀) (hh : 0 ≤ h) (hσ : 0 ≤ σ) (hα : 0 < α) (hε : 0 ≤ ε) :
    generalizationExcess L₁ L_T D b₀ h σ α ε m ≤
      generalizationExcess L₂ L_T D b₀ h σ α ε m := by
  rw [generalizationExcess_def, generalizationExcess_def]
  dsimp only
  set M₁ : ℝ := (L₁ * L_T + 1) * D + b₀
  set M₂ : ℝ := (L₂ * L_T + 1) * D + b₀
  have hM₁_nonneg : 0 ≤ M₁ := by positivity
  have hM₁₂ : M₁ ≤ M₂ := by
    simp only [M₁, M₂]
    gcongr
  have hL₂ : 0 ≤ L₂ := hL₁.trans hL₁₂
  gcongr

private lemma iIndepFun_dirac {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (f : ∀ i, Unit → β i) :
    ProbabilityTheory.iIndepFun f (MeasureTheory.Measure.dirac ()) := by
  rw [ProbabilityTheory.iIndepFun_iff]
  intro s f' _
  simp only [MeasureTheory.Measure.dirac_apply]
  by_cases h : ∀ i ∈ s, () ∈ f' i
  · have hinter : (⋂ i ∈ s, f' i) = Set.univ := by
      ext ⟨⟩
      simpa using h
    rw [hinter, Set.indicator_univ, Pi.one_apply, eq_comm]
    exact Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem (h i hi) _
  · push Not at h
    rcases h with ⟨i₀, hi₀, hi₀_mem⟩
    have hinter : (⋂ i ∈ s, f' i) = ∅ := by
      ext ⟨⟩
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨i₀, hi₀, hi₀_mem⟩
    rw [hinter, Set.indicator_empty, eq_comm]
    exact Finset.prod_eq_zero hi₀ (Set.indicator_of_notMem hi₀_mem _)

/-- Concrete non-vacuity witness on a `(4, 8, 8, 3)` Wang–Manchester KKL observer with
diagonal Hurwitz filter `A = -diag(8, 4, 2, 1)` and `B = [1, 1, 1, 1]ᵀ` over `2000` samples. -/
theorem exists_lorenz_kkl_observer_generalization_witness :
    ∃ (net : NeuralNetwork.WangManchesterNet 4 8 3)
      (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Matrix (Fin 4) (Fin 1) ℝ),
      net.depth = 3 ∧ net.hiddenDims = [8, 8] ∧ net.paramCount = 292 ∧
      net.lipBound = 10 ∧
      Dynamics.ltiH2Norm A B ^ 2 = 15 / 16 ∧
      ∀ (T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
        (L_T : ℝ≥0) (𝒳 : Set (EuclideanSpace ℝ (Fin 3))),
        LipschitzOnWith L_T T 𝒳 →
        (0 : EuclideanSpace ℝ (Fin 3)) ∈ 𝒳 →
        T 0 = 0 →
        let μ : MeasureTheory.Measure Unit := MeasureTheory.Measure.dirac ()
        let X : Fin 2000 → Unit → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ 0
        1 - (1 / 10 : ℝ) ≤ μ.real {ω |
          generalizationLoss μ (net.eval NeuralNetwork.relu) T (X 0) ≤
            empiricalLoss 2000 (net.eval NeuralNetwork.relu)
              (fun i ↦ X i ω) (fun i ↦ T (X i ω)) +
            generalizationExcess net.lipBound L_T 1 0 (Dynamics.ltiH2Norm A B) 0
              (1 / 10) 0 2000} := by
  let L₁ : NeuralNetwork.SandwichLayer 4 8 := ⟨1, Matrix.of fun _ _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩
  let L₂ : NeuralNetwork.SandwichLayer 8 8 := ⟨1, Matrix.of fun _ _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩
  let H : NeuralNetwork.HalfSandwichLayer 8 3 := ⟨1, Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩
  let net : NeuralNetwork.WangManchesterNet 4 8 3 :=
    ⟨NeuralNetwork.SandwichChain.cons L₁
      (NeuralNetwork.SandwichChain.cons L₂ NeuralNetwork.SandwichChain.nil), H, 10, by norm_num⟩
  let d : Fin 4 → ℝ := ![8, 4, 2, 1]
  have hd : ∀ i : Fin 4, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  let A : Matrix (Fin 4) (Fin 4) ℝ := -Matrix.diagonal d
  let B : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hh2 : Dynamics.ltiH2Norm A B ^ 2 = 15 / 16 := by
    rw [Dynamics.sq_ltiH2Norm_of_isHurwitzStable (Dynamics.isHurwitzStable_neg_diagonal d hd) B,
      Dynamics.ltiH2NormSq_neg_diagonal d hd B]
    simp [Fin.sum_univ_four, d, B]
    norm_num
  have hzero_sandwich : ∀ {c k : ℕ} (L : NeuralNetwork.SandwichLayer c k),
      L.b = 0 → L.eval NeuralNetwork.relu 0 = 0 := by
    intro c k L hb
    ext i
    rw [NeuralNetwork.SandwichLayer.eval_apply]
    have hb0 : L.b = fun _ ↦ 0 := hb
    have h0vec : (⇑(0 : EuclideanSpace ℝ (Fin c)) : Fin c → ℝ) = 0 := rfl
    simp only [h0vec, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, hb0, add_zero]
    have hrelu0 : NeuralNetwork.relu 0 = 0 := by simp [NeuralNetwork.relu_def]
    have hvec0 : (fun j : Fin k ↦
        Real.exp (L.s j) * NeuralNetwork.relu 0) = 0 := by
      ext j
      simp [hrelu0]
    rw [hvec0, Matrix.mulVec_zero, Pi.zero_apply, mul_zero]
    rfl
  have hnet0 : net.eval NeuralNetwork.relu 0 = 0 := by
    rw [NeuralNetwork.WangManchesterNet.eval_def, smul_zero]
    have hL1 : L₁.eval NeuralNetwork.relu 0 = 0 := hzero_sandwich L₁ rfl
    have hL2 : L₂.eval NeuralNetwork.relu 0 = 0 := hzero_sandwich L₂ rfl
    have hchain : net.layers.eval NeuralNetwork.relu 0 = 0 := by
      simp [net, hL1, hL2]
    rw [hchain]
    ext i
    rw [NeuralNetwork.HalfSandwichLayer.eval_apply]
    have h0vec : (⇑(0 : EuclideanSpace ℝ (Fin 8)) : Fin 8 → ℝ) = 0 := rfl
    have hb0 : net.outLayer.b i = 0 := rfl
    simp only [h0vec, Matrix.mulVec_zero, Pi.zero_apply, hb0, add_zero, mul_zero]
    rfl
  refine ⟨net, A, B, rfl, rfl, by simp [net], rfl, hh2, ?_⟩
  intro T L_T 𝒳 hT h0 hT0
  dsimp only
  have hNetT0 : net.eval NeuralNetwork.relu (T 0) = 0 := by rw [hT0, hnet0]
  have hm : 1 ≤ 2000 := by decide
  have hbound := wangManchester_kkl_ltiH2_generalization_loss_bound
    (μ := MeasureTheory.Measure.dirac ()) (hm := hm) (α := 1 / 10)
    (hα_pos := by norm_num) (hα_le := by norm_num) net A B hT h0 hNetT0
    (D := 1) (hD := zero_le_one)
    (X := fun _ _ ↦ 0)
    (hX_indep := iIndepFun_dirac _)
    (hX_meas := fun _ ↦ measurable_const)
    (hX_mem := fun _ ↦ Filter.Eventually.of_forall fun _ ↦ h0)
    (hX_bound := fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp)
    (hX_exp := fun _ ↦ rfl)
    (V := fun _ _ ↦ 0) (V' := fun _ _ ↦ 0)
    (hε := le_rfl) (hV' := fun _ _ ↦ by simp)
    (hσ := le_rfl)
    (hV_int := by simp)
    (hV_exp := by simp)
    (Z := fun i ω ↦ T ((fun (_ : Fin 2000) (_ : Unit) ↦ (0 : EuclideanSpace ℝ (Fin 3))) i ω))
    (hZ := fun _ _ ↦ by simp)
  simpa using hbound

end MainTheorem

end Papers.arxiv_2310_03187
