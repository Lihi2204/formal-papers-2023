module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunglip Bae, Jang Ho Kim, Woo Chang Kim,
   "Universal Approximation of Parametric Optimization via Neural Networks with Piecewise Linear
   Policy Approximation", arXiv:2308.10534v1, https://arxiv.org/abs/2308.10534v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10534.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Suitability of Neural Networks: Error Preservation, Counterexample, and Approximation Error

This module formalizes Theorem 4.1, the Section 4.1 loss/network definitions and
counterexample (`thm_ge_counterexample`), and Section 4.2 approximation error of
`arXiv:2308.10534v1`. The repaired multi-layer, arbitrary-width, vector-valued generalization error
and empirical Rademacher complexity theorem (`thm_ge`) is proved in
`Papers.arxiv_2308_10534.Generalization`.

## Main declarations

- `Papers.arxiv_2308_10534.isEpsInfeasible_of_norm_sub_lt_half`,
  `Papers.arxiv_2308_10534.thm_nn_infeasible`, `Papers.arxiv_2308_10534.thm_nn_suboptimal`,
  `Papers.arxiv_2308_10534.thm_nn`: Theorem 4.1.
- `Papers.arxiv_2308_10534.squaredLoss`, `Papers.arxiv_2308_10534.empiricalLoss`,
  `Papers.arxiv_2308_10534.uniformExpectedLoss`, `Papers.arxiv_2308_10534.generalizationError`,
  `Papers.arxiv_2308_10534.expectedLoss`, `Papers.arxiv_2308_10534.probGeneralizationError`:
  loss and generalization error functionals.
- `Papers.arxiv_2308_10534.thm_ge_counterexample`: counterexample to the unscaled squared-loss
  bound in Theorem 4.2.
- `Papers.arxiv_2308_10534.reluMultiLayerStep`,
  `Papers.arxiv_2308_10534.abs_reluMultiLayerStep_le`,
  `Papers.arxiv_2308_10534.ReluNetWeights`, `Papers.arxiv_2308_10534.reluNetVecEval`,
  `Papers.arxiv_2308_10534.reluNetEval`, `Papers.arxiv_2308_10534.abs_reluNetEval_coord_le`,
  `Papers.arxiv_2308_10534.reluNetClass`, `Papers.arxiv_2308_10534.squaredLossClass`,
  `Papers.arxiv_2308_10534.counterexample_ball_eq_reluNetClass`: multi-layer arbitrary-width
  vector-valued depth-`L` ReLU network architecture and hypothesis class.
- `Papers.arxiv_2308_10534.approximationError`,
  `Papers.arxiv_2308_10534.approximationError_eq_zero_of_mem`,
  `Papers.arxiv_2308_10534.eps_infeasible_suboptimal_of_realize_target`,
  `Papers.arxiv_2308_10534.eq_target_of_uniformExpectedLoss_squaredLoss_eq_zero`:
  Section 4.2 approximation error analysis.

## Source correspondence

- `\label{thm_nn}` (`UAPO.tex`, lines 594–629):
  `isEpsInfeasible_of_norm_sub_lt_half`, `thm_nn_infeasible`, `thm_nn_suboptimal`, `thm_nn`.
- `\label{thm_ge}` (`UAPO.tex`, lines 590–592, 630–649):
  `squaredLoss`, `empiricalLoss`, `uniformExpectedLoss`, `generalizationError`, `expectedLoss`,
  `probGeneralizationError`, `thm_ge_counterexample`, `reluMultiLayerStep`,
  `abs_reluMultiLayerStep_le`, `ReluNetWeights`, `reluNetVecEval`, `reluNetEval`,
  `abs_reluNetEval_coord_le`, `reluNetClass`, `squaredLossClass`,
  `counterexample_ball_eq_reluNetClass` (continued in `Generalization.lean`).
- Section 4.2 (`UAPO.tex`, lines 650–656):
  `approximationError`, `approximationError_eq_zero_of_mem`,
  `eps_infeasible_suboptimal_of_realize_target`,
  `eq_target_of_uniformExpectedLoss_squaredLoss_eq_zero`.

## Formalization Notes

In `UAPO.tex` (`arXiv:2308.10534v1`), Theorem 4.2 (`\label{thm_ge}`,
lines 641–648) restates a `1`-Lipschitz Rademacher generalization bound
`\mathcal{G}(\mathcal{H}^L) \le 2 (\prod_{l=0}^L B_l) / \sqrt{m}` from Shultzman et al.
(`arXiv:2304.09802`) directly for the squared Euclidean loss
`\ell(h(\theta), x^\ast(\theta)) = \|h(\theta) - x^\ast(\theta)\|^2` without scaling by the
squared-loss Lipschitz factor on the output/target range (nor accounting for depth/output-dimension
peeling constants). Theorem `thm_ge_counterexample` exhibits a 1-layer ReLU setting (`n = k = 1`,
`L = 1`, `m = 1`, `B_0 = 1`, `B_1 = 10`, `C(\theta) = \{0\}`, `f(x, \theta) = \|x\|^2`,
`x^\ast(\theta) = 0`) satisfying all standing assumptions of Section 2.4 for which
`\mathcal{G}(\mathcal{H}^1) = 25 > 20 = 2 B_0 B_1 / \sqrt{1}`. The repaired multi-layer
arbitrary-width vector-valued Theorem 4.2 (`thm_ge`) is proved in `Generalization.lean`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_10534

open Set Metric Filter Topology NeuralNetwork MeasureTheory

/-! ## Section 4: Suitability of Neural Networks -/

/-- Explicit `\delta = \varepsilon / 2` form of Theorem 4.1(a) (`\label{thm_nn}`(a)): if
`\|\hat{x}(\theta) - h(\theta)\| < \varepsilon / 2` and `\hat{x}(\theta)` is
`(\varepsilon / 2)`-infeasible at `\theta`, then `h(\theta)` is `\varepsilon`-infeasible at
`\theta`. -/
theorem isEpsInfeasible_of_norm_sub_lt_half {n k : ℕ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin k)}
    {x_hat h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (h_dist : ‖x_hat θ - h θ‖ < ε / 2)
    (hx_inf : IsEpsInfeasible C (ε / 2) θ (x_hat θ)) :
    IsEpsInfeasible C ε θ (h θ) := by
  rw [isEpsInfeasible_iff, mem_thickening_iff_exists_norm_sub_lt] at hx_inf ⊢
  rcases hx_inf with ⟨x, hxC, hxx_hat⟩
  refine ⟨x, hxC, ?_⟩
  calc
    ‖x - h θ‖ = ‖(x - x_hat θ) + (x_hat θ - h θ)‖ := by congr 1; abel
    _ ≤ ‖x - x_hat θ‖ + ‖x_hat θ - h θ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hxx_hat h_dist
    _ = ε := add_halves ε

/-- **Theorem 4.1(a)** (`\label{thm_nn}`(a), lines 597, 603–607):
For every `\varepsilon > 0`, there exists `\delta > 0` (namely `\delta = \varepsilon / 2`) such
that for any estimator `h : \mathbb{R}^k \to \mathbb{R}^n`, if
`\|\hat{x}(\theta) - h(\theta)\| < \delta` and `\hat{x}(\theta)` is an
`(\varepsilon / 2)`-infeasible solution, then `h(\theta)` is an `\varepsilon`-infeasible
solution. -/
theorem thm_nn_infeasible {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin k))
    (x_hat : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n),
      ‖x_hat θ - h θ‖ < δ →
      IsEpsInfeasible C (ε / 2) θ (x_hat θ) →
      IsEpsInfeasible C ε θ (h θ) :=
  ⟨ε / 2, half_pos hε, fun _ h_dist hx_inf ↦ isEpsInfeasible_of_norm_sub_lt_half h_dist hx_inf⟩

/-- **Theorem 4.1(b)** (`\label{thm_nn}`(b), lines 598, 609–628):
If `x \mapsto f(x, \theta)` is continuous at `\hat{x}(\theta)`, then for every `\varepsilon > 0`,
there exists `\delta > 0` such that for any estimator `h : \mathbb{R}^k \to \mathbb{R}^n`, if
`\|\hat{x}(\theta) - h(\theta)\| < \delta` and `\hat{x}(\theta)` is an
`(\varepsilon / 2)`-suboptimal solution, then `h(\theta)` is an `\varepsilon`-suboptimal
solution. -/
theorem thm_nn_suboptimal {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin k))
    (x_hat : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) (hf : ContinuousAt (fun x ↦ f x θ) (x_hat θ)) :
    ∃ δ > 0, ∀ h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n),
      ‖x_hat θ - h θ‖ < δ →
      IsEpsSuboptimal f C (ε / 2) θ (x_hat θ) →
      IsEpsSuboptimal f C ε θ (h θ) := by
  rcases Metric.continuousAt_iff.mp hf (ε / 2) (half_pos hε) with ⟨δ, hδ, h_cont⟩
  refine ⟨δ, hδ, fun h h_dist hx_sub ↦ ?_⟩
  rw [isEpsSuboptimal_iff] at hx_sub ⊢
  have hd : dist (h θ) (x_hat θ) < δ := by rwa [dist_eq_norm, norm_sub_rev]
  have h_fdiff : |f (h θ) θ - f (x_hat θ) θ| < ε / 2 := by
    simpa [Real.dist_eq] using h_cont hd
  calc
    |f (h θ) θ - optimalValue f C θ| =
        |(f (h θ) θ - f (x_hat θ) θ) + (f (x_hat θ) θ - optimalValue f C θ)| := by ring_nf
    _ ≤ |f (h θ) θ - f (x_hat θ) θ| + |f (x_hat θ) θ - optimalValue f C θ| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h_fdiff hx_sub
    _ = ε := add_halves ε

/-- **Theorem 4.1** (`\label{thm_nn}`, lines 594–629):
Joint preservation of `\varepsilon`-infeasibility and `\varepsilon`-suboptimality for a neural
network estimator `h` sufficiently close to the piecewise linear approximation `\hat{x}` at
`\theta`. -/
theorem thm_nn {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin k))
    (x_hat : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) (hf : ContinuousAt (fun x ↦ f x θ) (x_hat θ)) :
    ∃ δ > 0, ∀ h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n),
      ‖x_hat θ - h θ‖ < δ →
        (IsEpsInfeasible C (ε / 2) θ (x_hat θ) → IsEpsInfeasible C ε θ (h θ)) ∧
        (IsEpsSuboptimal f C (ε / 2) θ (x_hat θ) → IsEpsSuboptimal f C ε θ (h θ)) := by
  rcases thm_nn_infeasible C θ x_hat hε with ⟨δ₁, hδ₁, h₁⟩
  rcases thm_nn_suboptimal f C θ x_hat hε hf with ⟨δ₂, hδ₂, h₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h h_dist ↦ ?_⟩
  exact ⟨h₁ h (lt_of_lt_of_le h_dist (min_le_left _ _)),
    h₂ h (lt_of_lt_of_le h_dist (min_le_right _ _))⟩

/-! ## Section 4.1: Generalization Error and Theorem 4.2 -/

/-- The squared Euclidean loss function `\ell(y, x^\ast) = \|y - x^\ast\|^2` used to train the
neural network on optimal policy samples (line 632). -/
noncomputable def squaredLoss {n : ℕ} (y x_star : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖y - x_star‖ ^ 2

theorem squaredLoss_def {n : ℕ} :
    squaredLoss (n := n) = fun y x_star ↦ ‖y - x_star‖ ^ 2 := by rfl

@[simp]
theorem squaredLoss_apply {n : ℕ} (y x_star : EuclideanSpace ℝ (Fin n)) :
    squaredLoss y x_star = ‖y - x_star‖ ^ 2 := by rfl

theorem squaredLoss_nonneg {n : ℕ} (y x_star : EuclideanSpace ℝ (Fin n)) :
    0 ≤ squaredLoss y x_star := sq_nonneg ‖y - x_star‖

theorem squaredLoss_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    squaredLoss x x = 0 := by simp

/-- The empirical loss `L_T(h) = \frac{1}{m} \sum_{i=1}^m \ell(h(\theta_i), x^\ast(\theta_i))`
over a training sample `T` of size `m` (line 639). -/
noncomputable def empiricalLoss {m : ℕ} {θ_type α : Type*}
    (ℓ : α → α → ℝ) (x_star : θ_type → α) (T : Fin m → θ_type) (h : θ_type → α) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, ℓ (h (T i)) (x_star (T i))

theorem empiricalLoss_def {m : ℕ} {θ_type α : Type*}
    (ℓ : α → α → ℝ) (x_star : θ_type → α) (T : Fin m → θ_type) :
    empiricalLoss ℓ x_star T =
      fun h ↦ (1 / (m : ℝ)) * ∑ i : Fin m, ℓ (h (T i)) (x_star (T i)) := by rfl

@[simp]
theorem empiricalLoss_apply {m : ℕ} {θ_type α : Type*}
    (ℓ : α → α → ℝ) (x_star : θ_type → α) (T : Fin m → θ_type) (h : θ_type → α) :
    empiricalLoss ℓ x_star T h =
      (1 / (m : ℝ)) * ∑ i : Fin m, ℓ (h (T i)) (x_star (T i)) := by rfl

/-- The expected loss `L_D(h) = \mathbb{E}_{\theta \sim D}[\ell(h(\theta), x^\ast(\theta))]` over a
finite uniformly weighted parameter support `\Omega` (line 639). -/
noncomputable def uniformExpectedLoss {Ω α : Type*} [Fintype Ω]
    (ℓ : α → α → ℝ) (x_star : Ω → α) (h : Ω → α) : ℝ :=
  (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, ℓ (h ω) (x_star ω)

theorem uniformExpectedLoss_def {Ω α : Type*} [Fintype Ω]
    (ℓ : α → α → ℝ) (x_star : Ω → α) :
    uniformExpectedLoss ℓ x_star =
      fun h ↦ (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, ℓ (h ω) (x_star ω) := by rfl

@[simp]
theorem uniformExpectedLoss_apply {Ω α : Type*} [Fintype Ω]
    (ℓ : α → α → ℝ) (x_star : Ω → α) (h : Ω → α) :
    uniformExpectedLoss ℓ x_star h =
      (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, ℓ (h ω) (x_star ω) := by rfl

/-- The generalization error
`\mathcal{G}(\mathcal{H}) = \mathbb{E}_T[\sup_{h \in \mathcal{H}}(L_D(h) - L_T(h))]` over `m` i.i.d.
uniform training samples `T : \mathrm{Fin}\,m \to \Omega` (lines 636–639). -/
noncomputable def generalizationError {Ω α : Type*} [Fintype Ω]
    (m : ℕ) (ℓ : α → α → ℝ) (x_star : Ω → α) (H : Set (Ω → α)) : ℝ :=
  (1 / ((Fintype.card Ω : ℝ) ^ m)) *
    ∑ T : Fin m → Ω,
      sSup ((fun h ↦ uniformExpectedLoss ℓ x_star h - empiricalLoss ℓ x_star T h) '' H)

theorem generalizationError_def {Ω α : Type*} [Fintype Ω]
    (m : ℕ) (ℓ : α → α → ℝ) (x_star : Ω → α) (H : Set (Ω → α)) :
    generalizationError m ℓ x_star H =
      (1 / ((Fintype.card Ω : ℝ) ^ m)) *
        ∑ T : Fin m → Ω,
          sSup ((fun h ↦ uniformExpectedLoss ℓ x_star h - empiricalLoss ℓ x_star T h) '' H) := by
  rfl

/-- The expected loss `L_D(h) = \mathbb{E}_{\omega \sim P}[\ell(h(\omega), x^\ast(\omega))]` with
respect to an arbitrary probability measure `P` on `\Omega` (line 639). -/
noncomputable def expectedLoss {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ℓ : α → α → ℝ) (x_star : Ω → α) (h : Ω → α) : ℝ :=
  ∫ ω, ℓ (h ω) (x_star ω) ∂P

theorem expectedLoss_def {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ℓ : α → α → ℝ) (x_star : Ω → α) (h : Ω → α) :
    expectedLoss P ℓ x_star h = ∫ ω, ℓ (h ω) (x_star ω) ∂P := by rfl

/-- The generalization error
`\mathcal{G}(\mathcal{H}) = \mathbb{E}_{T \sim P^{\otimes m}}[\sup_{h \in \mathcal{H}}
(L_D(h) - L_T(h))]` for an arbitrary parameter distribution `P` and `m` i.i.d. training samples
(lines 636–639). -/
noncomputable def probGeneralizationError {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m : ℕ) (ℓ : α → α → ℝ) (x_star : Ω → α) (H : Set (Ω → α)) : ℝ :=
  ∫ T : Fin m → Ω,
    sSup ((fun h ↦ expectedLoss P ℓ x_star h - empiricalLoss ℓ x_star T h) '' H)
      ∂Measure.pi (fun _ : Fin m ↦ P)

theorem probGeneralizationError_def {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m : ℕ) (ℓ : α → α → ℝ) (x_star : Ω → α) (H : Set (Ω → α)) :
    probGeneralizationError P m ℓ x_star H =
      ∫ T : Fin m → Ω,
        sSup ((fun h ↦ expectedLoss P ℓ x_star h - empiricalLoss ℓ x_star T h) '' H)
          ∂Measure.pi (fun _ : Fin m ↦ P) := by rfl

/-! ### Counterexample to the Unscaled Squared-Loss Bound in Theorem 4.2 -/

private lemma norm_sq_fin_one (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_le_of_sq_le_fin_one {v : EuclideanSpace ℝ (Fin 1)} {B : ℝ}
    (hB : 0 ≤ B) (hsq : (v.ofLp 0) ^ 2 ≤ B ^ 2) : ‖v‖ ≤ B := by
  have h1 : ‖v‖ ^ 2 ≤ B ^ 2 := by rwa [norm_sq_fin_one]
  nlinarith [norm_nonneg v, abs_le_of_sq_le_sq' h1 hB]

/-- Parameter embedding `\theta : \mathrm{Bool} \to \mathbb{R}^1` with `\theta(\mathrm{false}) = 0`
and `\theta(\mathrm{true}) = 1` for the Theorem 4.2 squared-loss counterexample. -/
noncomputable def counterexampleParam (ω : Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ if ω then (1 : ℝ) else 0)

theorem counterexampleParam_def (ω : Bool) :
    counterexampleParam ω = WithLp.toLp 2 (fun _ : Fin 1 ↦ if ω then (1 : ℝ) else 0) := by rfl

/-- Single-layer ReLU hypothesis `h_w(\theta) = \mathrm{ReLU}(w \theta)` parameterized by weight
`w \in \mathbb{R}` on the two-point parameter support `\mathrm{Bool}`. -/
noncomputable def counterexampleReluNet (w : ℝ) (ω : Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ NeuralNetwork.relu (w * (counterexampleParam ω).ofLp 0))

theorem counterexampleReluNet_def (w : ℝ) (ω : Bool) :
    counterexampleReluNet w ω =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ NeuralNetwork.relu (w * (counterexampleParam ω).ofLp 0)) := by
  rfl

private lemma squaredLoss_counterexampleReluNet_false (w : ℝ) :
    squaredLoss (counterexampleReluNet w false) 0 = 0 := by
  rw [squaredLoss_apply, sub_zero, norm_sq_fin_one]
  simp [counterexampleReluNet, counterexampleParam, NeuralNetwork.relu_zero]

private lemma squaredLoss_counterexampleReluNet_true (w : ℝ) :
    squaredLoss (counterexampleReluNet w true) 0 = (NeuralNetwork.relu w) ^ 2 := by
  rw [squaredLoss_apply, sub_zero, norm_sq_fin_one]
  simp [counterexampleReluNet, counterexampleParam]

private lemma uniformExpectedLoss_counterexampleReluNet (w : ℝ) :
    uniformExpectedLoss squaredLoss (fun _ : Bool ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (counterexampleReluNet w) = (NeuralNetwork.relu w) ^ 2 / 2 := by
  rw [uniformExpectedLoss_apply, Fintype.card_bool, Fintype.sum_bool,
    squaredLoss_counterexampleReluNet_true, squaredLoss_counterexampleReluNet_false]; ring

private lemma empiricalLoss_counterexampleReluNet_false (w : ℝ) :
    empiricalLoss squaredLoss (fun _ : Bool ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (fun _ : Fin 1 ↦ false) (counterexampleReluNet w) = 0 := by
  rw [empiricalLoss_apply, Fin.sum_univ_one, squaredLoss_counterexampleReluNet_false]; ring

private lemma empiricalLoss_counterexampleReluNet_true (w : ℝ) :
    empiricalLoss squaredLoss (fun _ : Bool ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (fun _ : Fin 1 ↦ true) (counterexampleReluNet w) = (NeuralNetwork.relu w) ^ 2 := by
  rw [empiricalLoss_apply, Fin.sum_univ_one, squaredLoss_counterexampleReluNet_true]; ring

private lemma sSup_image_eq_of_mem_of_le {α : Type*} {φ : α → ℝ} {H : Set α} {h₀ : α} {c : ℝ}
    (hh₀ : h₀ ∈ H) (h_eq : φ h₀ = c) (h_le : ∀ h ∈ H, φ h ≤ c) :
    sSup (φ '' H) = c := by
  apply le_antisymm
  · apply csSup_le (Set.Nonempty.image φ ⟨h₀, hh₀⟩)
    rintro _ ⟨h, hh, rfl⟩; exact h_le h hh
  · refine le_csSup ⟨c, ?_⟩ ⟨h₀, hh₀, h_eq⟩
    rintro _ ⟨h, hh, rfl⟩; exact h_le h hh

/-- **Compiling counterexample to the unscaled squared-loss bound in Theorem 4.2**
(`\label{thm_ge}`, lines 641–648; documented in `README.md#formalization-notes`):
Under all standing assumptions of Section 2.4 (`SatisfiesStandingAssumptions`), with `n = k = 1`,
`L = 1`, `m = 1`, parameter support `\Theta = \{0, 1\} \subset \mathbb{R}^1` bounded by
`B_0 = 1`, feasible correspondence `C(\theta) = \{0\}`, objective `f(x, \theta) = \|x\|^2`,
unique optimal policy `x^\ast(\theta) = 0`, and weight bound `B_1 = 10`, both the two-network
class `\mathcal{H}_2 = \{h_0, h_{10}\}` and the full norm-bounded 1-layer ReLU class
`\mathcal{H}^1 = \{h_w \mid |w| \le B_1\}` have generalization error
`\mathcal{G}(\mathcal{H}^1) = 25 > 20 = 2 (B_0 B_1) / \sqrt{m}`. -/
theorem thm_ge_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x _ ↦ ‖x‖ ^ 2
    let C : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ {0}
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Set.range counterexampleParam
    let x_star : Bool → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let B₀ : ℝ := 1
    let B₁ : ℝ := 10
    let H_two : Set (Bool → EuclideanSpace ℝ (Fin 1)) :=
      {counterexampleReluNet 0, counterexampleReluNet B₁}
    let H_ball : Set (Bool → EuclideanSpace ℝ (Fin 1)) :=
      {h | ∃ w : ℝ, |w| ≤ B₁ ∧ h = counterexampleReluNet w}
    SatisfiesStandingAssumptions f Set.univ Θ C ∧
      (∀ ω : Bool, ‖counterexampleParam ω‖ ≤ B₀) ∧
      (∀ ω : Bool, x_star ω ∈ optimalPolicy f C (counterexampleParam ω)) ∧
      H_two ⊆ H_ball ∧
      generalizationError 1 squaredLoss x_star H_two = 25 ∧
      generalizationError 1 squaredLoss x_star H_ball = 25 ∧
      2 * (B₀ * B₁) / Real.sqrt (1 : ℝ) < generalizationError 1 squaredLoss x_star H_two ∧
      2 * (B₀ * B₁) / Real.sqrt (1 : ℝ) < generalizationError 1 squaredLoss x_star H_ball := by
  dsimp only
  have h_stand :
      SatisfiesStandingAssumptions (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) Set.univ
        (Set.range counterexampleParam) (fun _ ↦ {0}) := by
    rw [satisfiesStandingAssumptions_iff]
    refine ⟨(continuous_norm.pow 2).comp_continuousOn continuousOn_fst,
      fun _ _ ↦ subset_univ _, fun _ _ ↦ isCompact_singleton,
      fun _ _ ↦ singleton_nonempty 0, ?_⟩
    rw [isContinuousCorrespondenceOn_def]
    intro _ _
    rw [isContinuousCorrespondenceAt_iff, isUpperHemicontinuousAt_iff, isLowerHemicontinuousAt_iff]
    exact ⟨fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ Metric.self_subset_thickening hε _⟩,
      fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ Metric.self_subset_thickening hε _⟩⟩
  have h_param_norm : ∀ ω : Bool, ‖counterexampleParam ω‖ ≤ 1 := by
    intro ω; apply norm_le_of_sq_le_fin_one zero_le_one; cases ω <;> simp [counterexampleParam]
  have h_opt : ∀ ω : Bool,
      (0 : EuclideanSpace ℝ (Fin 1)) ∈
        optimalPolicy (fun x _ ↦ ‖x‖ ^ 2) (fun _ ↦ {0}) (counterexampleParam ω) := by
    intro ω; rw [mem_optimalPolicy_iff, optimalValue_def]; simp
  have h_sub :
      ({counterexampleReluNet 0, counterexampleReluNet 10} :
          Set (Bool → EuclideanSpace ℝ (Fin 1))) ⊆
        {h | ∃ w : ℝ, |w| ≤ 10 ∧ h = counterexampleReluNet w} := by
    rintro h (rfl | rfl)
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨10, by norm_num, rfl⟩
  let g : (Fin 1 → Bool) → (Bool → EuclideanSpace ℝ (Fin 1)) → ℝ := fun T h ↦
    uniformExpectedLoss squaredLoss (fun _ : Bool ↦ (0 : EuclideanSpace ℝ (Fin 1))) h -
      empiricalLoss squaredLoss (fun _ : Bool ↦ (0 : EuclideanSpace ℝ (Fin 1))) T h
  have hg_false : ∀ w : ℝ, g (fun _ ↦ false) (counterexampleReluNet w) =
      (NeuralNetwork.relu w) ^ 2 / 2 := fun w ↦ by
    dsimp [g]
    rw [uniformExpectedLoss_counterexampleReluNet, empiricalLoss_counterexampleReluNet_false]; ring
  have hg_true : ∀ w : ℝ, g (fun _ ↦ true) (counterexampleReluNet w) =
      -(NeuralNetwork.relu w) ^ 2 / 2 := fun w ↦ by
    dsimp [g]
    rw [uniformExpectedLoss_counterexampleReluNet, empiricalLoss_counterexampleReluNet_true]; ring
  have hrelu_ten : NeuralNetwork.relu (10 : ℝ) = 10 :=
    NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)
  have hrelu_zero : NeuralNetwork.relu (0 : ℝ) = 0 := NeuralNetwork.relu_zero
  have hrelu_sq_le : ∀ w : ℝ, |w| ≤ 10 → (NeuralNetwork.relu w) ^ 2 ≤ 100 := fun w hw ↦ by
    have h1 : 0 ≤ NeuralNetwork.relu w := NeuralNetwork.relu_nonneg w
    have h2 : NeuralNetwork.relu w ≤ 10 := by
      rw [NeuralNetwork.relu_def]; exact max_le (le_trans (le_abs_self w) hw) (by norm_num)
    nlinarith
  have h_sup_two_false :
      sSup (g (fun _ ↦ false) '' {counterexampleReluNet 0, counterexampleReluNet 10}) = 50 := by
    refine sSup_image_eq_of_mem_of_le (Or.inr rfl) (by rw [hg_false, hrelu_ten]; norm_num) ?_
    rintro _ (rfl | rfl) <;> [rw [hg_false, hrelu_zero]; rw [hg_false, hrelu_ten]] <;> norm_num
  have h_sup_two_true :
      sSup (g (fun _ ↦ true) '' {counterexampleReluNet 0, counterexampleReluNet 10}) = 0 := by
    refine sSup_image_eq_of_mem_of_le (Or.inl rfl) (by rw [hg_true, hrelu_zero]; norm_num) ?_
    rintro _ (rfl | rfl) <;> [rw [hg_true, hrelu_zero]; rw [hg_true, hrelu_ten]] <;> norm_num
  have h_sup_ball_false :
      sSup (g (fun _ ↦ false) '' {h | ∃ w : ℝ, |w| ≤ 10 ∧ h = counterexampleReluNet w}) = 50 := by
    refine sSup_image_eq_of_mem_of_le ⟨10, by norm_num, rfl⟩
      (by rw [hg_false, hrelu_ten]; norm_num) ?_
    rintro _ ⟨w, hw, rfl⟩; rw [hg_false]; linarith [hrelu_sq_le w hw]
  have h_sup_ball_true :
      sSup (g (fun _ ↦ true) '' {h | ∃ w : ℝ, |w| ≤ 10 ∧ h = counterexampleReluNet w}) = 0 := by
    refine sSup_image_eq_of_mem_of_le ⟨0, by norm_num, rfl⟩
      (by rw [hg_true, hrelu_zero]; norm_num) ?_
    rintro _ ⟨w, _, rfl⟩; rw [hg_true]; linarith [sq_nonneg (NeuralNetwork.relu w)]
  have h_sum_fin1_bool : ∀ φ : (Fin 1 → Bool) → ℝ,
      ∑ T : Fin 1 → Bool, φ T = φ (fun _ ↦ true) + φ (fun _ ↦ false) := fun φ ↦ by
    have h_eq : ∑ T : Fin 1 → Bool, φ T = ∑ b : Bool, φ (fun _ ↦ b) := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) φ (fun b ↦ φ (fun _ ↦ b)) ?_
      intro T; congr 1; ext i; fin_cases i; rfl
    rw [h_eq, Fintype.sum_bool]
  have h_ge_two :
      generalizationError 1 squaredLoss (fun _ : Bool ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        {counterexampleReluNet 0, counterexampleReluNet 10} = 25 := by
    rw [generalizationError_def, Fintype.card_bool, h_sum_fin1_bool]
    change (1 / ((2 : ℝ) ^ 1)) *
      (sSup (g (fun _ ↦ true) '' {counterexampleReluNet 0, counterexampleReluNet 10}) +
        sSup (g (fun _ ↦ false) '' {counterexampleReluNet 0, counterexampleReluNet 10})) = 25
    rw [h_sup_two_true, h_sup_two_false]; norm_num
  have h_ge_ball :
      generalizationError 1 squaredLoss (fun _ : Bool ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        {h | ∃ w : ℝ, |w| ≤ 10 ∧ h = counterexampleReluNet w} = 25 := by
    rw [generalizationError_def, Fintype.card_bool, h_sum_fin1_bool]
    change (1 / ((2 : ℝ) ^ 1)) *
      (sSup (g (fun _ ↦ true) '' {h | ∃ w : ℝ, |w| ≤ 10 ∧ h = counterexampleReluNet w}) +
        sSup (g (fun _ ↦ false) '' {h | ∃ w : ℝ, |w| ≤ 10 ∧ h = counterexampleReluNet w})) = 25
    rw [h_sup_ball_true, h_sup_ball_false]; norm_num
  have h_lt_two :
      2 * ((1 : ℝ) * 10) / Real.sqrt (1 : ℝ) <
        generalizationError 1 squaredLoss (fun _ : Bool ↦ (0 : EuclideanSpace ℝ (Fin 1)))
          {counterexampleReluNet 0, counterexampleReluNet 10} := by
    rw [h_ge_two, Real.sqrt_one]; norm_num
  have h_lt_ball :
      2 * ((1 : ℝ) * 10) / Real.sqrt (1 : ℝ) <
        generalizationError 1 squaredLoss (fun _ : Bool ↦ (0 : EuclideanSpace ℝ (Fin 1)))
          {h | ∃ w : ℝ, |w| ≤ 10 ∧ h = counterexampleReluNet w} := by
    rw [h_ge_ball, Real.sqrt_one]; norm_num
  exact ⟨h_stand, h_param_norm, h_opt, h_sub, h_ge_two, h_ge_ball, h_lt_two, h_lt_ball⟩

/-! ### Multi-Layer Vector-Valued Depth-`L` ReLU Networks -/

/-- Multi-neuron ReLU layer transformation `h^l = \mathrm{ReLU}(W^l h^{l-1})` mapping
`v \in \mathbb{R}^{n_{\mathrm{in}}}` to `\mathbb{R}^{n_{\mathrm{out}}}` (line 592). -/
noncomputable def reluMultiLayerStep {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) : Fin m → ℝ :=
  fun i ↦ NeuralNetwork.relu (∑ j : Fin n, W i j * v j)

theorem reluMultiLayerStep_def {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    reluMultiLayerStep W v = fun i ↦ NeuralNetwork.relu (∑ j : Fin n, W i j * v j) := by rfl

@[simp]
theorem reluMultiLayerStep_apply {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin m) :
    reluMultiLayerStep W v i = NeuralNetwork.relu (∑ j : Fin n, W i j * v j) := by rfl

/-- If a weight matrix `W` has `\ell_\infty` operator norm (maximum absolute row sum) bounded by
`B_W \ge 0` (`\sum_j |W_{i,j}| \le B_W` for all `i`) and the input vector `v` satisfies
`\|v\|_\infty \le B_v` (`|v_j| \le B_v` for all `j`) with `B_v \ge 0`, then every coordinate of
`\mathrm{ReLU}(W v)` is bounded in absolute value by `B_W B_v` (line 592). -/
theorem abs_reluMultiLayerStep_le {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) {B_W B_v : ℝ}
    (hBW_nn : 0 ≤ B_W) (hBv_nn : 0 ≤ B_v)
    (hW : ∀ i : Fin m, ∑ j : Fin n, |W i j| ≤ B_W)
    (hv : ∀ j : Fin n, |v j| ≤ B_v) (i : Fin m) :
    |reluMultiLayerStep W v i| ≤ B_W * B_v := by
  rw [reluMultiLayerStep_apply, abs_of_nonneg (NeuralNetwork.relu_nonneg _),
    NeuralNetwork.relu_def]
  refine max_le ?_ (mul_nonneg hBW_nn hBv_nn)
  calc
    ∑ j : Fin n, W i j * v j ≤ ∑ j : Fin n, |W i j * v j| :=
      Finset.sum_le_sum (fun j _ ↦ le_abs_self _)
    _ = ∑ j : Fin n, |W i j| * |v j| := Finset.sum_congr rfl (fun j _ ↦ abs_mul _ _)
    _ ≤ ∑ j : Fin n, |W i j| * B_v :=
      Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _))
    _ = (∑ j : Fin n, |W i j|) * B_v := by rw [← Finset.sum_mul]
    _ ≤ B_W * B_v := mul_le_mul_of_nonneg_right (hW i) hBv_nn

/-- Dependent tuple of weight matrices `(W^1, \dots, W^L)` for a depth-`L` feedforward ReLU network
with arbitrary layer widths `w : \mathrm{Fin}\,(L + 1) \to \mathbb{N}`, where `w 0` is the input
dimension `k` and `w (\mathrm{Fin.last}\,L)` is the output dimension `n` (line 592). -/
abbrev ReluNetWeights (L : ℕ) (w : Fin (L + 1) → ℕ) : Type :=
  (l : Fin L) → Matrix (Fin (w l.succ)) (Fin (w l.castSucc)) ℝ

/-- Recursive coordinate-vector evaluation of a multi-layer feedforward ReLU network of depth `L`
with layer widths `w` and weight matrices `W` (`h^0(v) = v`,
`h^{l}(v) = \mathrm{ReLU}(W^l h^{l-1}(v))`, line 592). -/
noncomputable def reluNetVecEval :
    (L : ℕ) → (w : Fin (L + 1) → ℕ) → ReluNetWeights L w →
      (Fin (w 0) → ℝ) → (Fin (w (Fin.last L)) → ℝ)
  | 0, _, _, v => v
  | L + 1, w, W, v =>
      reluMultiLayerStep (W (Fin.last L))
        (reluNetVecEval L (fun i ↦ w i.castSucc) (fun i ↦ W i.castSucc) v)

theorem reluNetVecEval_zero (w : Fin 1 → ℕ) (W : ReluNetWeights 0 w) (v : Fin (w 0) → ℝ) :
    reluNetVecEval 0 w W v = v := by rfl

theorem reluNetVecEval_succ (L : ℕ) (w : Fin (L + 2) → ℕ) (W : ReluNetWeights (L + 1) w)
    (v : Fin (w 0) → ℝ) :
    reluNetVecEval (L + 1) w W v =
      reluMultiLayerStep (W (Fin.last L))
        (reluNetVecEval L (fun i ↦ w i.castSucc) (fun i ↦ W i.castSucc) v) := by rfl

/-- Evaluation of a depth-`L` multi-layer feedforward ReLU network mapping
`\mathbb{R}^{w_0} \to \mathbb{R}^{w_L}` in `EuclideanSpace` (line 592). -/
noncomputable def reluNetEval (L : ℕ) (w : Fin (L + 1) → ℕ) (W : ReluNetWeights L w)
    (θ : EuclideanSpace ℝ (Fin (w 0))) : EuclideanSpace ℝ (Fin (w (Fin.last L))) :=
  WithLp.toLp 2 (reluNetVecEval L w W θ.ofLp)

theorem reluNetEval_def (L : ℕ) (w : Fin (L + 1) → ℕ) (W : ReluNetWeights L w)
    (θ : EuclideanSpace ℝ (Fin (w 0))) :
    reluNetEval L w W θ = WithLp.toLp 2 (reluNetVecEval L w W θ.ofLp) := by rfl

/-- Coordinatewise output bound for a depth-`L` multi-layer ReLU network: if every layer weight
matrix satisfies the `\ell_\infty` row-sum bound `\sum_j |W^l_{i,j}| \le B_{l+1}` and the input
vector satisfies `\|\theta\| \le B_0`, then every output coordinate satisfies
`|h^L(\theta)_r| \le \prod_{l=0}^L B_l` (lines 592, 642–646). -/
theorem abs_reluNetEval_coord_le (L : ℕ) (w : Fin (L + 1) → ℕ) (W : ReluNetWeights L w)
    (B : Fin (L + 1) → ℝ) (θ : EuclideanSpace ℝ (Fin (w 0)))
    (hB_nn : ∀ l : Fin (L + 1), 0 ≤ B l)
    (hθ : ‖θ‖ ≤ B 0)
    (hW : ∀ (l : Fin L) (i : Fin (w l.succ)), ∑ j : Fin (w l.castSucc), |W l i j| ≤ B l.succ)
    (r : Fin (w (Fin.last L))) :
    |(reluNetEval L w W θ).ofLp r| ≤ ∏ l : Fin (L + 1), B l := by
  have hvec : ∀ (L' : ℕ) (w' : Fin (L' + 1) → ℕ) (W' : ReluNetWeights L' w')
      (B' : Fin (L' + 1) → ℝ) (v : Fin (w' 0) → ℝ),
      (∀ l : Fin (L' + 1), 0 ≤ B' l) →
      (∀ j : Fin (w' 0), |v j| ≤ B' 0) →
      (∀ (l : Fin L') (i : Fin (w' l.succ)),
        ∑ j : Fin (w' l.castSucc), |W' l i j| ≤ B' l.succ) →
      ∀ r' : Fin (w' (Fin.last L')),
        |reluNetVecEval L' w' W' v r'| ≤ ∏ l : Fin (L' + 1), B' l := by
    intro L'
    induction L' with
    | zero =>
      intro w' W' B' v _ hv _ r'
      rw [reluNetVecEval_zero, Fin.prod_univ_one]
      exact hv r'
    | succ L' ih =>
      intro w' W' B' v hB' hv' hW' r'
      rw [reluNetVecEval_succ, Fin.prod_univ_castSucc, mul_comm]
      exact abs_reluMultiLayerStep_le (W' (Fin.last L'))
        (reluNetVecEval L' (fun i ↦ w' i.castSucc) (fun i ↦ W' i.castSucc) v)
        (hB' (Fin.last (L' + 1))) (Finset.prod_nonneg (fun i _ ↦ hB' i.castSucc))
        (hW' (Fin.last L'))
        (ih (fun i ↦ w' i.castSucc) (fun i ↦ W' i.castSucc) (fun i ↦ B' i.castSucc) v
          (fun i ↦ hB' i.castSucc) hv' (fun l ↦ hW' l.castSucc)) r'
  rw [reluNetEval_def]
  refine hvec L w W B θ.ofLp hB_nn (fun j ↦ ?_) hW r
  exact le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ j) hθ

/-- The hypothesis class `\mathcal{H}^L` of depth-`L` feedforward ReLU networks
`\mathbb{R}^{w_0} \to \mathbb{R}^{w_L}` with arbitrary layer widths `w` and `\ell_\infty`
matrix norm bounds `\|W^l\|_\infty = \max_i \sum_j |W^l_{i,j}| \le B_l` (lines 592, 643). -/
def reluNetClass {Ω : Type*} (L : ℕ) (w : Fin (L + 1) → ℕ)
    (B : Fin (L + 1) → ℝ) (θ_val : Ω → EuclideanSpace ℝ (Fin (w 0))) :
    Set (Ω → EuclideanSpace ℝ (Fin (w (Fin.last L)))) :=
  {h | ∃ W : ReluNetWeights L w,
    (∀ (l : Fin L) (i : Fin (w l.succ)), ∑ j : Fin (w l.castSucc), |W l i j| ≤ B l.succ) ∧
    h = fun ω ↦ reluNetEval L w W (θ_val ω)}

theorem reluNetClass_def {Ω : Type*} (L : ℕ) (w : Fin (L + 1) → ℕ)
    (B : Fin (L + 1) → ℝ) (θ_val : Ω → EuclideanSpace ℝ (Fin (w 0))) :
    reluNetClass L w B θ_val =
      {h | ∃ W : ReluNetWeights L w,
        (∀ (l : Fin L) (i : Fin (w l.succ)), ∑ j : Fin (w l.castSucc), |W l i j| ≤ B l.succ) ∧
        h = fun ω ↦ reluNetEval L w W (θ_val ω)} := by rfl

/-- The squared-loss function class
`\{\omega \mapsto \|h(\omega) - x^\ast(\omega)\|^2 \mid h \in \mathcal{H}\}` associated with a
vector-valued hypothesis class `\mathcal{H}` and target policy `x^\ast`. -/
noncomputable def squaredLossClass {Ω : Type*} {n : ℕ}
    (x_star : Ω → EuclideanSpace ℝ (Fin n))
    (H : Set (Ω → EuclideanSpace ℝ (Fin n))) : Set (Ω → ℝ) :=
  (fun h ω ↦ squaredLoss (h ω) (x_star ω)) '' H

theorem squaredLossClass_def {Ω : Type*} {n : ℕ}
    (x_star : Ω → EuclideanSpace ℝ (Fin n))
    (H : Set (Ω → EuclideanSpace ℝ (Fin n))) :
    squaredLossClass x_star H = (fun h ω ↦ squaredLoss (h ω) (x_star ω)) '' H := by rfl

/-- The norm-bounded 1-layer ReLU class `H_ball` in `thm_ge_counterexample` is literally the
`L = 1`, `w = (1, 1)`, `B = ![1, 10]` instance of `reluNetClass`. -/
theorem counterexample_ball_eq_reluNetClass :
    {h : Bool → EuclideanSpace ℝ (Fin 1) |
      ∃ w : ℝ, |w| ≤ 10 ∧ h = counterexampleReluNet w} =
    reluNetClass 1 (fun _ : Fin 2 ↦ 1) ![1, 10] counterexampleParam := by
  ext h
  rw [reluNetClass_def]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun _ ↦ Matrix.of fun _ _ ↦ c, ?_, ?_⟩
    · intro l i; fin_cases l; fin_cases i; simpa using hc
    · ext ω i; fin_cases i
      rw [counterexampleReluNet_def, reluNetEval_def, reluNetVecEval_succ, reluNetVecEval_zero]
      simp [reluMultiLayerStep_apply]
  · rintro ⟨W, hW, rfl⟩
    refine ⟨W 0 0 0, ?_, ?_⟩
    · have h0 := hW 0 0; simpa using h0
    · ext ω i; fin_cases i
      rw [counterexampleReluNet_def, reluNetEval_def, reluNetVecEval_succ, reluNetVecEval_zero]
      simp [reluMultiLayerStep_apply]

/-! ## Section 4.2: Approximation Error (lines 650–656) -/

/-- The approximation error `\mathcal{A}(\mathcal{H}) = \inf_{h \in \mathcal{H}} L_D(h)` of a
hypothesis class `\mathcal{H}` with respect to an expected loss functional `L_D` (line 653). -/
noncomputable def approximationError {α : Type*} (L_D : α → ℝ) (H : Set α) : ℝ := sInf (L_D '' H)

theorem approximationError_def {α : Type*} (L_D : α → ℝ) (H : Set α) :
    approximationError L_D H = sInf (L_D '' H) := by rfl

/-- If the target piecewise linear policy approximation `\hat{x}` can be represented in the deep
ReLU hypothesis class `\mathcal{H}` (`\hat{x} \in \mathcal{H}`) with `L_D(\hat{x}) = 0` and
`L_D(h) \ge 0` for all `h \in \mathcal{H}`, then `\mathcal{A}(\mathcal{H}) = 0` (line 655). -/
theorem approximationError_eq_zero_of_mem {α : Type*} {L_D : α → ℝ} {H : Set α} {x_hat : α}
    (hx_mem : x_hat ∈ H) (hx_zero : L_D x_hat = 0) (h_nonneg : ∀ h ∈ H, 0 ≤ L_D h) :
    approximationError L_D H = 0 := by
  rw [approximationError_def]
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨x_hat, hx_mem, hx_zero⟩; rintro _ ⟨h, hh, rfl⟩; exact h_nonneg h hh
  · refine le_csInf (Set.Nonempty.image L_D ⟨x_hat, hx_mem⟩) ?_
    rintro _ ⟨h, hh, rfl⟩; exact h_nonneg h hh

/-- If an optimal hypothesis `h^\ast \in \mathcal{H}` realizes the piecewise linear policy
approximation `\hat{x}` on `\Theta` and `\hat{x}(\theta)` is `\varepsilon`-infeasible and
`\varepsilon`-suboptimal at `\theta \in \Theta`, then `h^\ast(\theta)` is `\varepsilon`-infeasible
and `\varepsilon`-suboptimal at `\theta` (line 655). -/
theorem eps_infeasible_suboptimal_of_realize_target {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {x_hat h_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {ε : ℝ} {θ : EuclideanSpace ℝ (Fin k)}
    (h_eq : ∀ θ' ∈ Θ, h_star θ' = x_hat θ') (hθ : θ ∈ Θ)
    (h_inf : IsEpsInfeasible C ε θ (x_hat θ)) (h_sub : IsEpsSuboptimal f C ε θ (x_hat θ)) :
    IsEpsInfeasible C ε θ (h_star θ) ∧ IsEpsSuboptimal f C ε θ (h_star θ) := by
  rw [h_eq θ hθ]; exact ⟨h_inf, h_sub⟩

/-- If `h^\ast` achieves zero expected squared loss `L_D(h^\ast) = 0` with respect to the target
policy `\hat{x}` over a nonempty finite parameter support `\Omega`, then `h^\ast(\omega) =
\hat{x}(\omega)` for every `\omega \in \Omega` (line 655). -/
theorem eq_target_of_uniformExpectedLoss_squaredLoss_eq_zero {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {n : ℕ} {x_hat h_star : Ω → EuclideanSpace ℝ (Fin n)}
    (h_zero : uniformExpectedLoss squaredLoss x_hat h_star = 0) (ω : Ω) :
    h_star ω = x_hat ω := by
  rw [uniformExpectedLoss_apply] at h_zero
  have hcard_pos : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h_sum_zero : ∑ ω' : Ω, squaredLoss (h_star ω') (x_hat ω') = 0 := by
    rcases mul_eq_zero.mp h_zero with h_inv | h_s
    · exact False.elim (ne_of_gt (one_div_pos.mpr hcard_pos) h_inv)
    · exact h_s
  have h_term_zero : squaredLoss (h_star ω) (x_hat ω) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ ↦ squaredLoss_nonneg _ _)).mp h_sum_zero ω
      (Finset.mem_univ ω)
  rwa [squaredLoss_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h_term_zero

end Papers.arxiv_2308_10534
