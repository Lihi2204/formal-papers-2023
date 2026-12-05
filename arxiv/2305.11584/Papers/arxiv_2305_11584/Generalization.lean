module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Shixiang Chen, Liang
   Ding, Dacheng Tao, "Dynamic Regularized Sharpness Aware Minimization in Federated Learning:
   Approaching Global Consistency and Smooth Landscape", arXiv:2305.11584 (v2),
   https://arxiv.org/abs/2305.11584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.NumericalAnalysis.NeuralNetwork.SpectralPerturbation
public import PaperLib.Probability.EmpiricalProcess.Basic
public import PaperLib.Probability.PacBayes.MarginDerandomization
public import PaperLib.Probability.RandomMatrix.GaussianMatrixTail
public import Papers.arxiv_2305_11584.Defs

/-!
# Federated Sharpness-Aware Minimization: Margin Generalization Bound

This module formalizes Section 4.2 (`\label{generalization_bound}`) and Appendix C.2 of
`arXiv:2305.11584v2` under standard Lean axioms:

1. **Population and empirical margin risks**: global population margin risk `globalMarginRisk`,
   global misclassification risk `globalMisclassRisk`, empirical margin risk
   `empiricalMarginRisk`, global federated predictor `fedPredictor`, and the split client margin
   risk `fedSAMSplitMarginRisk` of `FedSAM`.
2. **PAC-Bayes margin derandomization over heterogeneous client samples (Appendix Lemma C.7)**:
   `pacBayes_margin_derandomization_fed` and `pacBayes_margin_derandomization_fed_family`.
3. **Feedforward spectral perturbation & sharpness (Appendix Lemma C.8)**:
   `nn_spectral_perturbation_bound` for uniform-width `(L + 1)`-layer networks and
   `four_layer_spectral_perturbation_sharpness`.
4. **Matrix Gaussian perturbation concentration, exact KL divergence, and Erratum 4**:
   `layerGaussian_spectralNorm_union_bound`, `layerGaussian_output_perturbation_half_prob`,
   `toReal_klDiv_layerGaussianPosterior`, `toReal_klDiv_layerGaussianPosterior_balanced`, and
   `not_unbalanced_complexity_step` (disproving the unbalanced intermediate inequality in
   `text/appendix.tex:523` on a 2-layer diagonal network and proving equality after
   `1`-homogeneous layer balancing).
5. **Theorem 4.4 (`\label{generalization_bound}`) and non-vacuity witness**:
   `theorem_generalization_bound_balanced`, `theorem_generalization_bound_rebalanced`, and
   `exists_generalization_bound_nontrivial_witness`.

## Main declarations

* `Papers.«arxiv-2305.11584».globalMarginRisk`, `Papers.«arxiv-2305.11584».globalMisclassRisk`,
  `Papers.«arxiv-2305.11584».empiricalMarginRisk`, `Papers.«arxiv-2305.11584».fedPredictor`,
  `Papers.«arxiv-2305.11584».fedSAMSplitMarginRisk`
* `Papers.«arxiv-2305.11584».pacBayes_margin_derandomization_fed`,
  `Papers.«arxiv-2305.11584».pacBayes_margin_derandomization_fed_family`
* `Papers.«arxiv-2305.11584».nnPredictor`, `Papers.«arxiv-2305.11584».frobeniusNormSq`,
  `Papers.«arxiv-2305.11584».spectralFrobeniusComplexity`,
  `Papers.«arxiv-2305.11584».nn_spectral_perturbation_bound`,
  `Papers.«arxiv-2305.11584».four_layer_spectral_perturbation_sharpness`
* `Papers.«arxiv-2305.11584».layerGaussianPerturbMeasure`,
  `Papers.«arxiv-2305.11584».layerGaussianPosterior`,
  `Papers.«arxiv-2305.11584».layerGaussian_spectralNorm_union_bound`,
  `Papers.«arxiv-2305.11584».layerGaussian_output_perturbation_half_prob`,
  `Papers.«arxiv-2305.11584».toReal_klDiv_layerGaussianPosterior`,
  `Papers.«arxiv-2305.11584».not_unbalanced_complexity_step`
* `Papers.«arxiv-2305.11584».theorem_generalization_bound_balanced`,
  `Papers.«arxiv-2305.11584».theorem_generalization_bound_rebalanced`,
  `Papers.«arxiv-2305.11584».exists_generalization_bound_nontrivial_witness`

## Source correspondence

* `text/theoretical_analysis.tex`:
  - `\label{111}` & split `FedSAM` margin risk (lines 36–43): `globalMarginRisk`,
    `globalMisclassRisk`, `empiricalMarginRisk`, `fedPredictor`, `fedSAMSplitMarginRisk`.
  - Theorem 4.4 `\label{generalization_bound}` (lines 44–51):
    `theorem_generalization_bound_balanced`, `theorem_generalization_bound_rebalanced`.
* `text/appendix.tex`:
  - `\label{222}` (lines 475–485): `globalMarginRisk`, `globalMisclassRisk`,
    `empiricalMarginRisk`, `spectralFrobeniusComplexity`.
  - Appendix Lemma C.7 (lines 487–493): `pacBayes_margin_derandomization_fed`,
    `pacBayes_margin_derandomization_fed_family`.
  - Appendix Lemma C.8 (lines 495–501): `nn_spectral_perturbation_bound`,
    `four_layer_spectral_perturbation_sharpness`.
  - Matrix Gaussian tail union bound & Gaussian KL derivation (lines 504–528):
    `layerGaussian_spectralNorm_union_bound`, `layerGaussian_output_perturbation_half_prob`,
    `toReal_klDiv_layerGaussianPosterior`, `toReal_klDiv_layerGaussianPosterior_balanced`,
    `not_unbalanced_complexity_step`.

## Formalization notes

* **Unbalanced layer spectral-norm step** (`text/appendix.tex`, line 523, Appendix C.2): In the KL
  divergence bound for Theorem 4.4, the derivation asserts without layer balancing that
  `∑_{l=1}^L ‖w_l‖_F^2 / (∏_{k=1}^L ‖w_k‖_2^{2/L}) ≤ ∑_{l=1}^L ‖w_l‖_F^2 / ‖w_l‖_2^2`. For
  the unbalanced 2-layer diagonal network `w_0 = diag(10, 0)`, `w_1 = diag(1/10, 0)`, the
  left-hand side is `100.01 = 10001 / 100` whereas the right-hand side is `2`. Applying
  `1`-homogeneous layer balancing (`NeuralNetwork.balancedWeights`) preserves the network
  predictor and complexity `𝒱_L` while making all layer spectral norms equal, restoring exact
  equality (`not_unbalanced_complexity_step` and `theorem_generalization_bound_rebalanced`).
* **Lemma C.8 perturbation condition** (`text/appendix.tex`, lines 495–501, Appendix C.2): The
  literal hypothesis `∀ l, ‖s_l‖ ≤ ‖w_l‖` is false for `L ≥ 3`
  (`four_layer_spectral_perturbation_sharpness`);
  `nn_spectral_perturbation_bound` repairs it with `∑ l, ‖S l‖₂ / ‖W l‖₂ ≤ 1`, `a 0 = 0`, and
  `0 < ‖W l‖₂`.
-/

public section

namespace Papers.arxiv_2305_11584

open MeasureTheory ProbabilityTheory InformationTheory NeuralNetwork
open scoped ENNReal NNReal

/-! ### 1. Global and Split Margin Generalization Risks -/

section MarginRisks

/-- Global population margin risk `G_ε^f(w + s)` averaged across heterogeneous client sample
distributions `𝒟 : Fin D → Measure (X × Y)` (`\label{111}`, `\label{222}`). -/
noncomputable def globalMarginRisk {ℋ X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Add ℋ] {D : ℕ} (𝒟 : Fin D → Measure (X × Y)) (ε : ℝ)
    (f : ℋ → X → Y → ℝ) (w s : ℋ) : ℝ :=
  indepPopExpectation 𝒟 (marginLoss ε f (w + s))

theorem globalMarginRisk_def {ℋ X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Add ℋ] {D : ℕ} (𝒟 : Fin D → Measure (X × Y)) (ε : ℝ)
    (f : ℋ → X → Y → ℝ) (w s : ℋ) :
    globalMarginRisk 𝒟 ε f w s = indepPopExpectation 𝒟 (marginLoss ε f (w + s)) := by rfl

@[simp, grind =]
theorem globalMarginRisk_apply {ℋ X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Add ℋ] {D : ℕ} (𝒟 : Fin D → Measure (X × Y)) (ε : ℝ)
    (f : ℋ → X → Y → ℝ) (w s : ℋ) :
    globalMarginRisk 𝒟 ε f w s = indepPopExpectation 𝒟 (marginLoss ε f (w + s)) := by rfl

/-- Global population misclassification risk `G^f(w)` at margin `ε = 0`. -/
noncomputable def globalMisclassRisk {ℋ X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {D : ℕ} (𝒟 : Fin D → Measure (X × Y)) (f : ℋ → X → Y → ℝ) (w : ℋ) : ℝ :=
  indepPopExpectation 𝒟 (marginLoss 0 f w)

theorem globalMisclassRisk_def {ℋ X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {D : ℕ} (𝒟 : Fin D → Measure (X × Y)) (f : ℋ → X → Y → ℝ) (w : ℋ) :
    globalMisclassRisk 𝒟 f w = indepPopExpectation 𝒟 (marginLoss 0 f w) := by rfl

@[simp, grind =]
theorem globalMisclassRisk_apply {ℋ X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {D : ℕ} (𝒟 : Fin D → Measure (X × Y)) (f : ℋ → X → Y → ℝ) (w : ℋ) :
    globalMisclassRisk 𝒟 f w = indepPopExpectation 𝒟 (marginLoss 0 f w) := by rfl

/-- At `ε = 0` and `s = 0`, `globalMarginRisk` coincides with `globalMisclassRisk`. -/
theorem globalMarginRisk_zero_eq_globalMisclassRisk {ℋ X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [AddZeroClass ℋ]
    {D : ℕ} (𝒟 : Fin D → Measure (X × Y)) (f : ℋ → X → Y → ℝ) (w : ℋ) :
    globalMarginRisk 𝒟 0 f w 0 = globalMisclassRisk 𝒟 f w := by
  simp [globalMarginRisk_apply, globalMisclassRisk_apply]

/-- Empirical margin risk `\widetilde{G}_ε^f(w)` on a heterogeneous sample tuple
`z : Fin D → X × Y`. -/
noncomputable def empiricalMarginRisk {ℋ X Y : Type*} {D : ℕ}
    (ε : ℝ) (f : ℋ → X → Y → ℝ) (w : ℋ) (z : Fin D → X × Y) : ℝ :=
  (D : ℝ)⁻¹ * ∑ k : Fin D, marginLoss ε f w (z k)

theorem empiricalMarginRisk_def {ℋ X Y : Type*} {D : ℕ}
    (ε : ℝ) (f : ℋ → X → Y → ℝ) (w : ℋ) (z : Fin D → X × Y) :
    empiricalMarginRisk ε f w z = (D : ℝ)⁻¹ * ∑ k : Fin D, marginLoss ε f w (z k) := by rfl

@[simp, grind =]
theorem empiricalMarginRisk_apply {ℋ X Y : Type*} {D : ℕ}
    (ε : ℝ) (f : ℋ → X → Y → ℝ) (w : ℋ) (z : Fin D → X × Y) :
    empiricalMarginRisk ε f w z = (D : ℝ)⁻¹ * ∑ k : Fin D, marginLoss ε f w (z k) := by rfl

private theorem empiricalExpectation_marginLoss_eq {ℋ X Y : Type*} {D : ℕ}
    (ε : ℝ) (f : ℋ → X → Y → ℝ) (w : ℋ) (z : Fin D → X × Y) :
    empiricalExpectation z (marginLoss ε f w) = empiricalMarginRisk ε f w z := by
  simp [empiricalExpectation_def]

/-- Global federated class-score predictor `(1 / m) * ∑ i, f_i(h, x, y)` across `m` clients. -/
noncomputable def fedPredictor {m : ℕ} {ℋ X Y : Type*}
    (f_local : Fin m → ℋ → X → Y → ℝ) (h : ℋ) (x : X) (y : Y) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, f_local i h x y

theorem fedPredictor_def {m : ℕ} {ℋ X Y : Type*}
    (f_local : Fin m → ℋ → X → Y → ℝ) (h : ℋ) (x : X) (y : Y) :
    fedPredictor f_local h x y = (m : ℝ)⁻¹ * ∑ i : Fin m, f_local i h x y := by rfl

@[simp, grind =]
theorem fedPredictor_apply {m : ℕ} {ℋ X Y : Type*}
    (f_local : Fin m → ℋ → X → Y → ℝ) (h : ℋ) (x : X) (y : Y) :
    fedPredictor f_local h x y = (m : ℝ)⁻¹ * ∑ i : Fin m, f_local i h x y := by rfl

/-- `FedSAM` averaged local margin risk `(1 / m) * ∑ i, P_i(f_i(w + s_i, x)[y] ≤ ... + ε)`
with client-specific perturbations `s_i` (`text/theoretical_analysis.tex:42`). -/
noncomputable def fedSAMSplitMarginRisk {ℋ X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Add ℋ] {m : ℕ}
    (𝒟_client : Fin m → Measure (X × Y)) (ε : ℝ)
    (f_local : Fin m → ℋ → X → Y → ℝ) (w : ℋ) (s_local : Fin m → ℋ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    indepPopExpectation (fun _ : Fin 1 ↦ 𝒟_client i) (marginLoss ε (f_local i) (w + s_local i))

theorem fedSAMSplitMarginRisk_def {ℋ X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Add ℋ] {m : ℕ}
    (𝒟_client : Fin m → Measure (X × Y)) (ε : ℝ)
    (f_local : Fin m → ℋ → X → Y → ℝ) (w : ℋ) (s_local : Fin m → ℋ) :
    fedSAMSplitMarginRisk 𝒟_client ε f_local w s_local =
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        indepPopExpectation (fun _ : Fin 1 ↦ 𝒟_client i)
          (marginLoss ε (f_local i) (w + s_local i)) := by rfl

@[simp, grind =]
theorem fedSAMSplitMarginRisk_apply {ℋ X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Add ℋ] {m : ℕ}
    (𝒟_client : Fin m → Measure (X × Y)) (ε : ℝ)
    (f_local : Fin m → ℋ → X → Y → ℝ) (w : ℋ) (s_local : Fin m → ℋ) :
    fedSAMSplitMarginRisk 𝒟_client ε f_local w s_local =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ z, marginLoss ε (f_local i) (w + s_local i) z ∂(𝒟_client i) := by
  simp [fedSAMSplitMarginRisk_def]

end MarginRisks

/-! ### 2. PAC-Bayes Margin Derandomization (Appendix Lemma C.7) -/

section PacBayesDerandomization

/-- **Appendix Lemma C.7 (single-prior PAC-Bayes margin derandomization)**: over `D ≥ 2`
independent heterogeneous sample distributions `𝒟 : Fin D → Measure (X × Y)` supported on
`X₀ : Set X`, with `Measure.pi 𝒟`-probability at least `1 - p`, every predictor `w : ℋ` and
posterior `Q` concentrating at least `1 / 2` probability on perturbations changing outputs on `X₀`
by at most `ε / 4` satisfies
`G^f(w) ≤ \widetilde{G}_ε^f(w) + 4 * √((KL(Q ‖ P) + log(6D/p))/(D-1))`. -/
theorem pacBayes_margin_derandomization_fed
    {ℋ X Y : Type*} [MeasurableSpace ℋ] [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y]
    (P : Measure ℋ) [IsProbabilityMeasure P]
    {D : ℕ} (hD : 2 ≤ D) (𝒟 : Fin D → Measure (X × Y)) [∀ i, IsProbabilityMeasure (𝒟 i)]
    {X₀ : Set X} (hX₀_meas : MeasurableSet X₀)
    (hX₀_supp : ∀ i : Fin D, ∀ᵐ z ∂(𝒟 i), z.1 ∈ X₀)
    {f : ℋ → X → Y → ℝ} (hf : ∀ j : Y, Measurable (fun q : ℋ × X ↦ f q.1 q.2 j))
    {ε p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ E : Set (Fin D → X × Y), MeasurableSet E ∧
      1 - p ≤ (Measure.pi 𝒟).real E ∧
      (∀ z ∈ E, ∀ i : Fin D, (z i).1 ∈ X₀) ∧
      ∀ z ∈ E, ∀ (w : ℋ) (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        ∀ (A : Set ℋ), MeasurableSet A → 1 / 2 ≤ Q.real A →
          (∀ h ∈ A, ∀ x ∈ X₀, ∀ j : Y, |f h x j - f w x j| ≤ ε / 4) →
          globalMisclassRisk 𝒟 f w ≤
            empiricalMarginRisk ε f w z +
              4 * Real.sqrt
                (((klDiv Q P).toReal + Real.log (6 * (D : ℝ) / p)) / ((D : ℝ) - 1)) := by
  obtain ⟨E, hE_meas, hE_prob, hE_supp, hE_bd⟩ :=
    pacBayes_margin_derandomization (γ := ε) P hD 𝒟 hX₀_meas hX₀_supp hf hp0 hp1
  refine ⟨E, hE_meas, hE_prob, hE_supp, fun z hz w Q _ hkl A hA_meas hA_prob hA_pert ↦ ?_⟩
  rw [globalMisclassRisk_def, ← empiricalExpectation_marginLoss_eq]
  exact hE_bd z hz w Q hkl A hA_meas hA_prob hA_pert

/-- **Appendix Lemma C.7 (finite-prior union-bound PAC-Bayes margin derandomization)**:
union-bounding over `1 ≤ M` prior measures `P : Fin M → Measure ℋ` replaces `log(6 * D / p)` by
`log(6 * M * D / p)` uniformly over all `k : Fin M`, `w : ℋ`, and posteriors `Q`. -/
theorem pacBayes_margin_derandomization_fed_family
    {ℋ X Y : Type*} [MeasurableSpace ℋ] [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y]
    {M : ℕ} (hM : 1 ≤ M) (P : Fin M → Measure ℋ) [∀ k, IsProbabilityMeasure (P k)]
    {D : ℕ} (hD : 2 ≤ D) (𝒟 : Fin D → Measure (X × Y)) [∀ i, IsProbabilityMeasure (𝒟 i)]
    {X₀ : Set X} (hX₀_meas : MeasurableSet X₀)
    (hX₀_supp : ∀ i : Fin D, ∀ᵐ z ∂(𝒟 i), z.1 ∈ X₀)
    {f : ℋ → X → Y → ℝ} (hf : ∀ j : Y, Measurable (fun q : ℋ × X ↦ f q.1 q.2 j))
    {ε p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ E : Set (Fin D → X × Y), MeasurableSet E ∧
      1 - p ≤ (Measure.pi 𝒟).real E ∧
      (∀ z ∈ E, ∀ i : Fin D, (z i).1 ∈ X₀) ∧
      ∀ z ∈ E, ∀ (k : Fin M) (w : ℋ) (Q : Measure ℋ) [IsProbabilityMeasure Q],
        klDiv Q (P k) ≠ ∞ →
        ∀ (A : Set ℋ), MeasurableSet A → 1 / 2 ≤ Q.real A →
          (∀ h ∈ A, ∀ x ∈ X₀, ∀ j : Y, |f h x j - f w x j| ≤ ε / 4) →
          globalMisclassRisk 𝒟 f w ≤
            empiricalMarginRisk ε f w z +
              4 * Real.sqrt
                (((klDiv Q (P k)).toReal + Real.log (6 * (M : ℝ) * (D : ℝ) / p)) /
                  ((D : ℝ) - 1)) := by
  obtain ⟨E, hE_meas, hE_prob, hE_supp, hE_bd⟩ :=
    pacBayes_margin_derandomization_family (γ := ε) hM P hD 𝒟 hX₀_meas hX₀_supp hf hp0 hp1
  refine ⟨E, hE_meas, hE_prob, hE_supp, fun z hz k w Q _ hkl A hA_meas hA_prob hA_pert ↦ ?_⟩
  rw [globalMisclassRisk_def, ← empiricalExpectation_marginLoss_eq]
  exact hE_bd z hz k w Q hkl A hA_meas hA_prob hA_pert

end PacBayesDerandomization

/-! ### 3. Feedforward Network Predictor, Complexity, and Perturbation Bound (Appendix Lemma C.8) -/

section NetworkPerturbation

/-- Score predictor of a zero-bias `(L + 1)`-layer uniform-width-`d` feedforward neural network
with scalar activation `a : ℝ → ℝ`. -/
noncomputable def nnPredictor (L d : ℕ) (a : ℝ → ℝ)
    (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (j : Fin d) : ℝ :=
  (ANNChain.ofUniformWeights L W).realize a x j

theorem nnPredictor_def (L d : ℕ) (a : ℝ → ℝ)
    (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (j : Fin d) :
    nnPredictor L d a W x j = (ANNChain.ofUniformWeights L W).realize a x j := by rfl

@[simp, grind =]
theorem nnPredictor_apply (L d : ℕ) (a : ℝ → ℝ)
    (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (j : Fin d) :
    nnPredictor L d a W x j = (ANNChain.ofUniformWeights L W).realize a x j := by rfl

private theorem measurable_realize_ofUniformWeights :
    ∀ (L d : ℕ) {a : ℝ → ℝ}, Measurable a →
      Measurable (fun q : (Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ) ↦
        (ANNChain.ofUniformWeights L q.1).realize a q.2)
  | 0, d, a, _ => by
      have heq : (fun q : (Fin 1 → Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ) ↦
          (ANNChain.ofUniformWeights 0 q.1).realize a q.2) =
          fun q ↦ (q.1 0).mulVec q.2 := by
        funext q; exact ANNChain.realize_ofUniformWeights_zero q.1 a q.2
      rw [heq]
      refine measurable_pi_iff.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst))).mul
        ((measurable_pi_apply j).comp measurable_snd)
  | L + 1, d, a, ha => by
      have heq : (fun q : (Fin (L + 2) → Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ) ↦
          (ANNChain.ofUniformWeights (L + 1) q.1).realize a q.2) =
          fun q ↦ (ANNChain.ofUniformWeights L (fun l ↦ q.1 l.succ)).realize a
            (multidimAct a ((q.1 0).mulVec q.2)) := by
        funext q; exact ANNChain.realize_ofUniformWeights_succ L q.1 a q.2
      rw [heq]
      have hmul : Measurable (fun q : (Fin (L + 2) → Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ) ↦
          (q.1 0).mulVec q.2) := by
        refine measurable_pi_iff.mpr fun i ↦ ?_
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          ((measurable_pi_apply (0 : Fin (L + 2))).comp measurable_fst))).mul
          ((measurable_pi_apply j).comp measurable_snd)
      have hact : Measurable (fun q : (Fin (L + 2) → Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ) ↦
          multidimAct a ((q.1 0).mulVec q.2)) :=
        measurable_pi_iff.mpr fun i ↦ ha.comp ((measurable_pi_apply i).comp hmul)
      have htail : Measurable (fun q : (Fin (L + 2) → Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ) ↦
          ((fun l : Fin (L + 1) ↦ q.1 l.succ), multidimAct a ((q.1 0).mulVec q.2))) :=
        (measurable_pi_iff.mpr fun l ↦
          (measurable_pi_apply l.succ).comp measurable_fst).prodMk hact
      exact (measurable_realize_ofUniformWeights L d ha).comp htail

/-- For any measurable activation `a : ℝ → ℝ`, every coordinate of `nnPredictor L d a` is jointly
measurable in `(W, x)`. -/
theorem measurable_uncurry_nnPredictor (L d : ℕ) {a : ℝ → ℝ} (ha : Measurable a) (j : Fin d) :
    Measurable (fun q : (Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ) ↦
      nnPredictor L d a q.1 q.2 j) :=
  (measurable_pi_apply j).comp (measurable_realize_ofUniformWeights L d ha)

/-- Squared Frobenius norm `‖A‖_F^2 = ∑ i, ∑ j, A i j ^ 2`. -/
def frobeniusNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2

theorem frobeniusNormSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq A = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by rfl

private theorem frobeniusNormSq_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq (c • A) = c ^ 2 * frobeniusNormSq A := by
  simp only [frobeniusNormSq_def, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

private theorem spectralNorm_le_sqrt_frobeniusNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.spectralNorm A ≤ Real.sqrt (frobeniusNormSq A) := by
  have hf_nn : 0 ≤ frobeniusNormSq A :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)]
  intro x
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (Real.sqrt (frobeniusNormSq A) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hf_nn, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _),
      frobeniusNormSq_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Real.norm_eq_abs, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)
  by_contra hlt
  push Not at hlt
  have hlt2 : (Real.sqrt (frobeniusNormSq A) * ‖x‖) ^ 2 < ‖A.toEuclideanLin x‖ ^ 2 :=
    pow_lt_pow_left₀ hlt (by positivity) (by decide)
  linarith

/-- Spectral-Frobenius complexity `𝒱_L = (∏ l, ‖W_l‖₂^2) * ∑ l, ‖W_l‖_F^2 / ‖W_l‖₂^2`
(`text/theoretical_analysis.tex:50`, `text/appendix.tex:485`). -/
noncomputable def spectralFrobeniusComplexity {L d : ℕ}
    (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∏ l : Fin (L + 1), Matrix.spectralNorm (W l) ^ 2) *
    ∑ l : Fin (L + 1), frobeniusNormSq (W l) / Matrix.spectralNorm (W l) ^ 2

theorem spectralFrobeniusComplexity_def {L d : ℕ}
    (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ) :
    spectralFrobeniusComplexity W =
      (∏ l : Fin (L + 1), Matrix.spectralNorm (W l) ^ 2) *
        ∑ l : Fin (L + 1), frobeniusNormSq (W l) / Matrix.spectralNorm (W l) ^ 2 := by rfl

/-- When all layers share the same positive spectral norm `β`, `spectralFrobeniusComplexity W`
simplifies to `β ^ (2 * L) * ∑ l, ‖W l‖_F ^ 2`. -/
theorem spectralFrobeniusComplexity_balanced {L d : ℕ}
    (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ) {β : ℝ} (hβ : 0 < β)
    (hbal : ∀ l : Fin (L + 1), Matrix.spectralNorm (W l) = β) :
    spectralFrobeniusComplexity W = β ^ (2 * L) * ∑ l : Fin (L + 1), frobeniusNormSq (W l) := by
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ.ne'
  rw [spectralFrobeniusComplexity_def]
  simp_rw [hbal, div_eq_mul_inv]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul, ← mul_assoc,
    ← pow_mul]
  have hexp : 2 * (L + 1) = 2 * L + 2 := by ring
  rw [hexp, pow_add]
  field_simp [hβ2]

private theorem balancedWeights_spectralNorm {L d : ℕ}
    (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ l : Fin (L + 1), 0 < Matrix.spectralNorm (W l)) (l : Fin (L + 1)) :
    Matrix.spectralNorm (balancedWeights L (fun _ ↦ d) W l) =
      (∏ k : Fin (L + 1), Matrix.spectralNorm (W k)) ^ (((L + 1 : ℕ) : ℝ)⁻¹) := by
  let P : ℝ := ∏ k : Fin (L + 1), Matrix.spectralNorm (W k)
  let β : ℝ := P ^ (((L + 1 : ℕ) : ℝ)⁻¹)
  have hP : 0 < P := Finset.prod_pos fun k _ ↦ hW k
  have hβ : 0 < β := Real.rpow_pos_of_pos hP _
  rw [balancedWeights_apply]
  have hcast : ((L + 1 : ℝ)⁻¹) = (((L + 1 : ℕ) : ℝ)⁻¹) := by push_cast; rfl
  rw [hcast, Matrix.spectralNorm_smul, abs_of_pos (div_pos hβ (hW l))]
  exact div_mul_cancel₀ β (hW l).ne'

private theorem balancedWeights_realize_eq {L d : ℕ}
    (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ)
    {a : ℝ → ℝ} (ha : IsPosHomogeneous a)
    (hW : ∀ l : Fin (L + 1), 0 < Matrix.spectralNorm (W l)) (x : Fin d → ℝ) :
    (ANNChain.ofUniformWeights L (balancedWeights L (fun _ ↦ d) W)).realize a x =
      (ANNChain.ofUniformWeights L W).realize a x := by
  let P : ℝ := ∏ k : Fin (L + 1), Matrix.spectralNorm (W k)
  let β : ℝ := P ^ ((L + 1 : ℝ)⁻¹)
  let α : Fin (L + 1) → ℝ := fun l ↦ β / Matrix.spectralNorm (W l)
  have hP : 0 < P := Finset.prod_pos fun k _ ↦ hW k
  have hβ : 0 < β := Real.rpow_pos_of_pos hP _
  have hLne : (L + 1 : ℝ) ≠ 0 := by positivity
  have hβ_pow : β ^ (L + 1) = P := by
    rw [← Real.rpow_natCast β (L + 1)]
    dsimp only [β]
    rw [← Real.rpow_mul hP.le]
    push_cast
    rw [inv_mul_cancel₀ hLne, Real.rpow_one]
  have hα_pos : ∀ l : Fin (L + 1), 0 < α l := fun l ↦ div_pos hβ (hW l)
  have hα_prod : ∏ l : Fin (L + 1), α l = 1 := by
    dsimp only [α]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hβ_pow, div_self hP.ne']
  rw [ANNChain.ofUniformWeights_def, ANNChain.ofUniformWeights_def, balancedWeights_def]
  exact realize_ofLinearWeights_smul_eq_of_prod_eq_one
    (dims := fun _ ↦ d) W ha (fun l ↦ (hα_pos l).le) hα_prod x

/-- `1`-homogeneous layer balancing leaves `spectralFrobeniusComplexity` invariant. -/
theorem spectralFrobeniusComplexity_balancedWeights {L d : ℕ}
    (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ l : Fin (L + 1), 0 < Matrix.spectralNorm (W l)) :
    spectralFrobeniusComplexity (balancedWeights L (fun _ ↦ d) W) =
      spectralFrobeniusComplexity W := by
  let P : ℝ := ∏ k : Fin (L + 1), Matrix.spectralNorm (W k)
  let β : ℝ := P ^ (((L + 1 : ℕ) : ℝ)⁻¹)
  have hP : 0 < P := Finset.prod_pos fun k _ ↦ hW k
  have hβ : 0 < β := Real.rpow_pos_of_pos hP _
  have hLne : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hβ_pow : β ^ (L + 1) = P := by
    rw [← Real.rpow_natCast β (L + 1)]
    dsimp only [β]
    rw [← Real.rpow_mul hP.le, inv_mul_cancel₀ hLne, Real.rpow_one]
  have hspec : ∀ l : Fin (L + 1), Matrix.spectralNorm (balancedWeights L (fun _ ↦ d) W l) = β :=
    balancedWeights_spectralNorm W hW
  rw [spectralFrobeniusComplexity_def, spectralFrobeniusComplexity_def]
  have hprod_sq :
      (∏ l : Fin (L + 1), Matrix.spectralNorm (balancedWeights L (fun _ ↦ d) W l) ^ 2) =
        ∏ l : Fin (L + 1), Matrix.spectralNorm (W l) ^ 2 := by
    simp_rw [hspec]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm 2, pow_mul,
      hβ_pow, Finset.prod_pow]
  rw [hprod_sq]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  let c : ℝ := ((∏ k : Fin (L + 1), Matrix.spectralNorm (W k)) ^ ((L + 1 : ℝ)⁻¹)) /
    Matrix.spectralNorm (W l)
  have hc : c ≠ 0 := div_ne_zero (Real.rpow_pos_of_pos hP _).ne' (hW l).ne'
  rw [balancedWeights_apply]
  change frobeniusNormSq (c • W l) / Matrix.spectralNorm (c • W l) ^ 2 =
    frobeniusNormSq (W l) / Matrix.spectralNorm (W l) ^ 2
  rw [frobeniusNormSq_smul, Matrix.spectralNorm_smul, mul_pow, sq_abs]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- **Appendix Lemma C.8 (Neyshabur et al. 2018 Lemma 2)**: for a uniform-width `(L + 1)`-layer
zero-bias network with `1`-Lipschitz activation `a` satisfying `a 0 = 0`, positive layer spectral
norms `‖W l‖₂ > 0`, total relative perturbation `∑ l, ‖S l‖₂ / ‖W l‖₂ ≤ 1`, and input `x` with
`‖WithLp.toLp 2 x‖ ≤ L_n`, the Euclidean output perturbation is bounded by
`exp 1 * L_n * (∏ l, ‖W l‖₂) * ∑ l, ‖S l‖₂ / ‖W l‖₂`. -/
theorem nn_spectral_perturbation_bound {L d : ℕ}
    (W S : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ)
    {a : ℝ → ℝ} (ha : LipschitzWith 1 a) (ha0 : a 0 = 0)
    (hW : ∀ l : Fin (L + 1), 0 < Matrix.spectralNorm (W l))
    (hS : ∑ l : Fin (L + 1), Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l) ≤ 1)
    {L_n : ℝ} {x : Fin d → ℝ} (hx : ‖WithLp.toLp 2 x‖ ≤ L_n) :
    ‖WithLp.toLp 2 ((ANNChain.ofUniformWeights L (W + S)).realize a x -
        (ANNChain.ofUniformWeights L W).realize a x)‖ ≤
      Real.exp 1 * L_n *
        (∏ l : Fin (L + 1), Matrix.spectralNorm (W l)) *
        ∑ l : Fin (L + 1), Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l) := by
  have hbase := spectral_perturbation_le (dims := fun _ ↦ d) W S ha ha0 hW hS x
  have hprod_nn : 0 ≤ ∏ l : Fin (L + 1), Matrix.spectralNorm (W l) :=
    Finset.prod_nonneg fun l _ ↦ (hW l).le
  have hsum_nn : 0 ≤ ∑ l : Fin (L + 1), Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l) :=
    Finset.sum_nonneg fun l _ ↦ div_nonneg (Matrix.spectralNorm_nonneg _) (hW l).le
  have hfac_nn :
      0 ≤ (∏ l : Fin (L + 1), Matrix.spectralNorm (W l)) *
        ∑ l : Fin (L + 1), Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l) :=
    mul_nonneg hprod_nn hsum_nn
  rw [ANNChain.ofUniformWeights_def, ANNChain.ofUniformWeights_def]
  refine hbase.trans ?_
  rw [mul_assoc (Real.exp 1 * ‖WithLp.toLp 2 x‖), mul_assoc (Real.exp 1 * L_n)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (Real.exp_pos 1).le) hfac_nn

/-- Four-layer sharpness counterexample
(`NeuralNetwork.not_spectral_perturbation_of_le_one_four_layers`): requiring only
`∀ l, ‖S l‖₂ ≤ ‖W l‖₂` instead of `∑ l, ‖S l‖₂ / ‖W l‖₂ ≤ 1` falsifies the perturbation
inequality (`4 * exp 1 < 15`). -/
theorem four_layer_spectral_perturbation_sharpness :
    ∃ (dims : Fin 5 → ℕ)
      (W S : ∀ l : Fin 4, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
      (a : ℝ → ℝ) (x : Fin (dims 0) → ℝ),
      LipschitzWith 1 a ∧ a 0 = 0 ∧
      (∀ l : Fin 4, 0 < Matrix.spectralNorm (W l)) ∧
      (∀ l : Fin 4, Matrix.spectralNorm (S l) ≤ Matrix.spectralNorm (W l)) ∧
      Real.exp 1 * ‖WithLp.toLp 2 x‖ *
          (∏ l : Fin 4, Matrix.spectralNorm (W l)) *
          (∑ l : Fin 4, Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l)) <
        ‖WithLp.toLp 2 ((ANNChain.ofLinearWeights 3 dims (fun l ↦ W l + S l)).realize a x -
          (ANNChain.ofLinearWeights 3 dims W).realize a x)‖ :=
  not_spectral_perturbation_of_le_one_four_layers

end NetworkPerturbation

/-! ### 4. Gaussian Weight Perturbation Concentration, Exact KL Divergence, and Erratum 4 -/

section GaussianPerturbationAndKL

/-- Product law of `L_l` independent `d × d` Gaussian perturbation matrices with entrywise
standard deviation `σ`. -/
noncomputable def layerGaussianPerturbMeasure (L_l d : ℕ) (σ : ℝ) :
    Measure (Fin L_l → Matrix (Fin d) (Fin d) ℝ) :=
  Measure.pi (fun _ : Fin L_l ↦ TauCeti.Probability.scaledGaussianMatrix d d σ)

theorem layerGaussianPerturbMeasure_def (L_l d : ℕ) (σ : ℝ) :
    layerGaussianPerturbMeasure L_l d σ =
      Measure.pi (fun _ : Fin L_l ↦ TauCeti.Probability.scaledGaussianMatrix d d σ) := by rfl

instance isProbabilityMeasure_layerGaussianPerturbMeasure (L_l d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (layerGaussianPerturbMeasure L_l d σ) := by
  rw [layerGaussianPerturbMeasure_def]
  infer_instance

/-- Shifted Gaussian posterior `W + S` centered at network weights `W` with perturbation scale
`σ`. -/
noncomputable def layerGaussianPosterior {L_l d : ℕ}
    (W : Fin L_l → Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    Measure (Fin L_l → Matrix (Fin d) (Fin d) ℝ) :=
  (layerGaussianPerturbMeasure L_l d σ).map (fun S ↦ W + S)

theorem layerGaussianPosterior_def {L_l d : ℕ}
    (W : Fin L_l → Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    layerGaussianPosterior W σ =
      (layerGaussianPerturbMeasure L_l d σ).map (fun S ↦ W + S) := by rfl

private theorem measurable_add_const_matrixPi {L_l d : ℕ}
    (W : Fin L_l → Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun S : Fin L_l → Matrix (Fin d) (Fin d) ℝ ↦ W + S) :=
  measurable_pi_iff.mpr fun l ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_const.add ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_pi_apply l)))

instance isProbabilityMeasure_layerGaussianPosterior {L_l d : ℕ}
    (W : Fin L_l → Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    IsProbabilityMeasure (layerGaussianPosterior W σ) := by
  rw [layerGaussianPosterior_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_add_const_matrixPi W).aemeasurable).mpr inferInstance

/-- Perturbation noise scale `σ = ε / (4 * e * L_l * L_n * β ^ (L_l - 1) * √(2 d log(4 d L_l)))`
used in the PAC-Bayes proof of Theorem 4.4. -/
noncomputable def perturbScale (L_l d : ℕ) (L_n ε β : ℝ) : ℝ :=
  ε / (4 * Real.exp 1 * (L_l : ℝ) * L_n * β ^ (L_l - 1) *
    Real.sqrt (2 * (d : ℝ) * Real.log (4 * (d : ℝ) * (L_l : ℝ))))

theorem perturbScale_def (L_l d : ℕ) (L_n ε β : ℝ) :
    perturbScale L_l d L_n ε β =
      ε / (4 * Real.exp 1 * (L_l : ℝ) * L_n * β ^ (L_l - 1) *
        Real.sqrt (2 * (d : ℝ) * Real.log (4 * (d : ℝ) * (L_l : ℝ)))) := by rfl

private theorem log_four_mul_pos {d L_l : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L_l) :
    0 < Real.log (4 * (d : ℝ) * (L_l : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL1 : (1 : ℝ) ≤ L_l := by exact_mod_cast hL
  refine Real.log_pos ?_
  nlinarith

theorem perturbScale_pos {L_l d : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L_l)
    {L_n ε β : ℝ} (hLn : 0 < L_n) (hε : 0 < ε) (hβ : 0 < β) :
    0 < perturbScale L_l d L_n ε β := by
  have hL_pos : (0 : ℝ) < L_l := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log (4 * (d : ℝ) * (L_l : ℝ)) := log_four_mul_pos hd hL
  rw [perturbScale_def]
  positivity

private theorem measurable_spectralNorm_matrix {m n : ℕ} :
    Measurable (Matrix.spectralNorm : Matrix (Fin m) (Fin n) ℝ → ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  have hcont : Continuous (Matrix.spectralNorm : Matrix (Fin m) (Fin n) ℝ → ℝ) := by
    refine Metric.continuous_iff.mpr fun A ε hε ↦ ⟨ε, hε, fun B hBA ↦ ?_⟩
    rw [dist_eq_norm] at hBA
    rw [Real.dist_eq]
    have h1 : Matrix.spectralNorm B - Matrix.spectralNorm A ≤ ‖B - A‖ :=
      (sub_le_iff_le_add.mpr (by simpa [sub_add_cancel] using
        Matrix.spectralNorm_add_le (B - A) A)).trans
        (by simp [Matrix.spectralNorm_le_frobenius_norm])
    have h2 : Matrix.spectralNorm A - Matrix.spectralNorm B ≤ ‖B - A‖ :=
      (sub_le_iff_le_add.mpr (by simpa [sub_add_cancel] using
        Matrix.spectralNorm_add_le (A - B) B)).trans
        (by rw [← norm_neg, neg_sub]; exact Matrix.spectralNorm_le_frobenius_norm _)
    exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans_lt hBA
  exact hcont.measurable

/-- **Union bound over `L_l` Gaussian perturbation matrices**: for `1 ≤ d`, `1 ≤ L_l`, `0 < σ`, and
`t = σ * √(2 * d * log(4 * d * L_l))`, every layer perturbation matrix has spectral norm at most
`t` with probability at least `1 / 2`. -/
theorem layerGaussian_spectralNorm_union_bound {L_l d : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L_l)
    {σ : ℝ} (hσ : 0 < σ) :
    let t : ℝ := σ * Real.sqrt (2 * (d : ℝ) * Real.log (4 * (d : ℝ) * (L_l : ℝ)))
    1 / 2 ≤ (layerGaussianPerturbMeasure L_l d σ).real
      {S : Fin L_l → Matrix (Fin d) (Fin d) ℝ | ∀ l : Fin L_l, Matrix.spectralNorm (S l) ≤ t} := by
  intro t
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < L_l := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log (4 * (d : ℝ) * (L_l : ℝ)) := log_four_mul_pos hd hL
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  let G : Set (Fin L_l → Matrix (Fin d) (Fin d) ℝ) :=
    {S | ∀ l : Fin L_l, Matrix.spectralNorm (S l) ≤ t}
  let B : Fin L_l → Set (Fin L_l → Matrix (Fin d) (Fin d) ℝ) :=
    fun l ↦ {S | t < Matrix.spectralNorm (S l)}
  have hG_meas : MeasurableSet G := by
    have hG_eq : G = ⋂ l : Fin L_l, {S | Matrix.spectralNorm (S l) ≤ t} := by ext S; simp [G]
    rw [hG_eq]
    exact MeasurableSet.iInter fun l ↦
      measurableSet_le (measurable_spectralNorm_matrix.comp (measurable_pi_apply l))
        measurable_const
  have hcompl : Gᶜ = ⋃ l ∈ (Finset.univ : Finset (Fin L_l)), B l := by ext S; simp [G, B]
  have hterm : ∀ l : Fin L_l,
      (layerGaussianPerturbMeasure L_l d σ).real (B l) ≤ (2 * (L_l : ℝ))⁻¹ := by
    intro l
    let μl : Fin L_l → Measure (Matrix (Fin d) (Fin d) ℝ) :=
      fun _ ↦ TauCeti.Probability.scaledGaussianMatrix d d σ
    have hmap : (Measure.pi μl).map (fun f : Fin L_l → Matrix (Fin d) (Fin d) ℝ ↦ f l) = μl l :=
      (measurePreserving_eval μl l).map_eq
    have hset_meas : MeasurableSet {M : Matrix (Fin d) (Fin d) ℝ | t < Matrix.spectralNorm M} :=
      measurableSet_lt measurable_const measurable_spectralNorm_matrix
    have hsub :
        (fun f : Fin L_l → Matrix (Fin d) (Fin d) ℝ ↦ f l) ⁻¹'
          {M : Matrix (Fin d) (Fin d) ℝ | t < Matrix.spectralNorm M} = B l :=
      rfl
    have hev : (layerGaussianPerturbMeasure L_l d σ).real (B l) =
        (μl l).real {M : Matrix (Fin d) (Fin d) ℝ | t < Matrix.spectralNorm M} := by
      rw [layerGaussianPerturbMeasure_def, ← hsub, ← hmap]
      dsimp only [μl]
      simp only [Measure.real]
      rw [Measure.map_apply (measurable_pi_apply l) hset_meas]
    rw [hev]
    refine (measureReal_spectralNorm_scaledGaussianMatrix_square_gt_le hd σ ht_pos.le).trans_eq ?_
    have hsq : t ^ 2 = σ ^ 2 * (2 * (d : ℝ) * Real.log (4 * (d : ℝ) * (L_l : ℝ))) := by
      dsimp only [t]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hexp_arg : -t ^ 2 / (2 * (d : ℝ) * σ ^ 2) = -Real.log (4 * (d : ℝ) * (L_l : ℝ)) := by
      rw [hsq]; field_simp [hd_pos.ne', hσ.ne']
    rw [hexp_arg, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hd_pos.ne', hL_pos.ne']
    norm_num
  have hunion : (layerGaussianPerturbMeasure L_l d σ).real Gᶜ ≤ 1 / 2 := by
    rw [hcompl]
    calc (layerGaussianPerturbMeasure L_l d σ).real
          (⋃ l ∈ (Finset.univ : Finset (Fin L_l)), B l)
        ≤ ∑ l ∈ (Finset.univ : Finset (Fin L_l)),
            (layerGaussianPerturbMeasure L_l d σ).real (B l) :=
          measureReal_biUnion_finset_le Finset.univ B
      _ ≤ ∑ _l ∈ (Finset.univ : Finset (Fin L_l)), (2 * (L_l : ℝ))⁻¹ :=
          Finset.sum_le_sum fun l _ ↦ hterm l
      _ = 1 / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hL_pos.ne']
  have hcompl_eq : (layerGaussianPerturbMeasure L_l d σ).real Gᶜ =
      1 - (layerGaussianPerturbMeasure L_l d σ).real G := by
    rw [MeasureTheory.measureReal_compl hG_meas, MeasureTheory.probReal_univ]
  linarith

/-- **High-probability uniform output stability under Gaussian weight perturbation**: for a
balanced `(L + 1)`-layer network `W` with common layer spectral norm `β_W > 0`, choosing
`σ = perturbScale (L + 1) d L_n ε β_W` yields a measurable event `A` of posterior probability at
least `1 / 2` on which `|nnPredictor L d a W' x j - nnPredictor L d a W x j| ≤ ε / 4` for every
input `x` with `‖WithLp.toLp 2 x‖ ≤ L_n` and every output coordinate `j : Fin d`. -/
theorem layerGaussian_output_perturbation_half_prob {L d : ℕ} (hd : 1 ≤ d)
    (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ)
    {β_W : ℝ} (hβ : 0 < β_W) (hbal : ∀ l : Fin (L + 1), Matrix.spectralNorm (W l) = β_W)
    {a : ℝ → ℝ} (ha : LipschitzWith 1 a) (ha0 : a 0 = 0)
    {L_n ε : ℝ} (hLn : 0 < L_n) (hε : 0 < ε)
    (hε_le : ε ≤ 4 * Real.exp 1 * L_n * β_W ^ (L + 1)) :
    let σ : ℝ := perturbScale (L + 1) d L_n ε β_W
    ∃ A : Set (Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ), MeasurableSet A ∧
      1 / 2 ≤ (layerGaussianPosterior W σ).real A ∧
      ∀ W' ∈ A, ∀ x : Fin d → ℝ, ‖WithLp.toLp 2 x‖ ≤ L_n → ∀ j : Fin d,
        |nnPredictor L d a W' x j - nnPredictor L d a W x j| ≤ ε / 4 := by
  intro σ
  have hL1 : 1 ≤ L + 1 := Nat.succ_le_succ (Nat.zero_le L)
  have hL_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log (4 * (d : ℝ) * ((L + 1 : ℕ) : ℝ)) := log_four_mul_pos hd hL1
  have hσ : 0 < σ := perturbScale_pos hd hL1 hLn hε hβ
  let t : ℝ := σ * Real.sqrt (2 * (d : ℝ) * Real.log (4 * (d : ℝ) * ((L + 1 : ℕ) : ℝ)))
  have ht_eq : t = ε / (4 * Real.exp 1 * ((L + 1 : ℕ) : ℝ) * L_n * β_W ^ L) := by
    dsimp only [t, σ, perturbScale]
    simp only [Nat.add_sub_cancel]
    field_simp [hL_pos.ne', hLn.ne', hβ.ne']
    exact div_self (Real.sqrt_ne_zero'.mpr (mul_pos (by positivity) (log_four_mul_pos hL1 hd)))
  let A : Set (Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ) :=
    {W' | ∀ l : Fin (L + 1), Matrix.spectralNorm (W' l - W l) ≤ t}
  have hA_meas : MeasurableSet A := by
    have hA_eq : A = ⋂ l : Fin (L + 1), {W' | Matrix.spectralNorm (W' l - W l) ≤ t} := by
      ext W'; simp [A]
    rw [hA_eq]
    refine MeasurableSet.iInter fun l ↦ measurableSet_le ?_ measurable_const
    have hsub : Measurable (fun W' : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ ↦ W' l - W l) := by
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
      have hi : Measurable (fun W' : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ ↦ W' l i) :=
        (measurable_pi_apply i : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i)).comp
          (measurable_pi_apply l)
      have hij : Measurable (fun W' : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ ↦ W' l i j) :=
        (measurable_pi_apply j : Measurable (fun v : Fin d → ℝ ↦ v j)).comp hi
      exact hij.sub measurable_const
    exact measurable_spectralNorm_matrix.comp hsub
  have hpre : (fun S : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ ↦ W + S) ⁻¹' A =
      {S | ∀ l : Fin (L + 1), Matrix.spectralNorm (S l) ≤ t} := by
    ext S; simp [A]
  have hA_prob : 1 / 2 ≤ (layerGaussianPosterior W σ).real A := by
    rw [layerGaussianPosterior_def, Measure.real,
      Measure.map_apply (measurable_add_const_matrixPi W) hA_meas, hpre, ← Measure.real]
    exact layerGaussian_spectralNorm_union_bound hd hL1 hσ
  refine ⟨A, hA_meas, hA_prob, fun W' hW' x hx j ↦ ?_⟩
  let S : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ := W' - W
  have hWS : W + S = W' := add_sub_cancel W W'
  have hratio : ∀ l : Fin (L + 1),
      Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l) ≤
        ε / (4 * Real.exp 1 * ((L + 1 : ℕ) : ℝ) * L_n * β_W ^ (L + 1)) := by
    intro l
    rw [hbal l]
    refine (div_le_div_of_nonneg_right (hW' l) hβ.le).trans_eq ?_
    rw [ht_eq, pow_succ]
    field_simp [hL_pos.ne', hLn.ne', hβ.ne']
  have hsum :
      ∑ l : Fin (L + 1), Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l) ≤
        ε / (4 * Real.exp 1 * L_n * β_W ^ (L + 1)) := by
    calc ∑ l : Fin (L + 1), Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l)
        ≤ ∑ _l : Fin (L + 1),
            ε / (4 * Real.exp 1 * ((L + 1 : ℕ) : ℝ) * L_n * β_W ^ (L + 1)) :=
          Finset.sum_le_sum fun l _ ↦ hratio l
      _ = ε / (4 * Real.exp 1 * L_n * β_W ^ (L + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hL_pos.ne', hLn.ne', hβ.ne']
  have hsum_le_one :
      ∑ l : Fin (L + 1), Matrix.spectralNorm (S l) / Matrix.spectralNorm (W l) ≤ 1 :=
    hsum.trans ((div_le_one (by positivity)).mpr hε_le)
  have hpert := nn_spectral_perturbation_bound W S ha ha0
    (fun l ↦ by rw [hbal l]; exact hβ) hsum_le_one hx
  rw [hWS] at hpert
  have hprod_W : ∏ l : Fin (L + 1), Matrix.spectralNorm (W l) = β_W ^ (L + 1) := by
    simp_rw [hbal]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have habs :
      |nnPredictor L d a W' x j - nnPredictor L d a W x j| ≤
        ‖WithLp.toLp 2 ((ANNChain.ofUniformWeights L W').realize a x -
          (ANNChain.ofUniformWeights L W).realize a x)‖ :=
    abs_apply_le_norm_toLp
      ((ANNChain.ofUniformWeights L W').realize a x - (ANNChain.ofUniformWeights L W).realize a x) j
  calc |nnPredictor L d a W' x j - nnPredictor L d a W x j|
      ≤ Real.exp 1 * L_n * β_W ^ (L + 1) *
          (ε / (4 * Real.exp 1 * L_n * β_W ^ (L + 1))) := by
        rw [hprod_W] at hpert
        exact habs.trans (hpert.trans (mul_le_mul_of_nonneg_left hsum (by positivity)))
    _ = ε / 4 := by field_simp [hLn.ne', hβ.ne']

private noncomputable def entryMeasurableEquiv (L_l d : ℕ) :
    (Fin L_l → Matrix (Fin d) (Fin d) ℝ) ≃ᵐ (Fin L_l × Fin d × Fin d → ℝ) where
  toFun W p := W p.1 p.2.1 p.2.2
  invFun x l := Matrix.of fun i j ↦ x (l, i, j)
  left_inv W := by ext l i j; rfl
  right_inv x := by ext ⟨l, i, j⟩; rfl
  measurable_toFun := measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply p.2.2 : Measurable (fun v : Fin d → ℝ ↦ v p.2.2)).comp
      ((measurable_pi_apply p.2.1 : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M p.2.1)).comp
        (measurable_pi_apply p.1))
  measurable_invFun := measurable_pi_iff.mpr fun _ ↦
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

private theorem map_entry_scaledGaussianMatrix (d : ℕ) (σ : ℝ) :
    (TauCeti.Probability.scaledGaussianMatrix d d σ).map
        (fun M : Matrix (Fin d) (Fin d) ℝ ↦ fun q : Fin d × Fin d ↦ M q.1 q.2) =
      Measure.pi (fun _ : Fin d × Fin d ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change (TauCeti.Probability.scaledGaussianMatrix d d σ).map
      (fun M : Matrix (Fin d) (Fin d) ℝ ↦ fun q : Fin d × Fin d ↦ M q.1 q.2) =
    Measure.pi (fun _ : Fin d × Fin d ↦ gaussianReal 0 v)
  have hmeas_entry :
      Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ fun q : Fin d × Fin d ↦ M q.1 q.2) :=
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  have hmeas_smul : Measurable (fun G : Matrix (Fin d) (Fin d) ℝ ↦ σ • G) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hmeas_scale : Measurable (fun y : Fin d × Fin d → ℝ ↦ fun q : Fin d × Fin d ↦ σ * y q) :=
    measurable_pi_iff.mpr fun q ↦ measurable_const.mul (measurable_pi_apply q)
  rw [TauCeti.Probability.scaledGaussianMatrix_def, Measure.map_map hmeas_entry hmeas_smul]
  have hcomp :
      ((fun M : Matrix (Fin d) (Fin d) ℝ ↦ fun q : Fin d × Fin d ↦ M q.1 q.2) ∘
          fun G : Matrix (Fin d) (Fin d) ℝ ↦ σ • G) =
        (fun y : Fin d × Fin d → ℝ ↦ fun q : Fin d × Fin d ↦ σ * y q) ∘
          (fun G : Matrix (Fin d) (Fin d) ℝ ↦ fun q : Fin d × Fin d ↦ G q.1 q.2) := by
    funext G q; rfl
  rw [hcomp, ← Measure.map_map hmeas_scale hmeas_entry,
    (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix d d).map_eq]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hpre :
      (fun y : Fin d × Fin d → ℝ ↦ fun q : Fin d × Fin d ↦ σ * y q) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun q : Fin d × Fin d ↦ (fun r : ℝ ↦ σ * r) ⁻¹' s q) := by
    ext y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
  rw [Measure.map_apply hmeas_scale (MeasurableSet.univ_pi hs), hpre,
    Measure.pi_pi (μ := fun _ : Fin d × Fin d ↦ gaussianReal 0 1)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  have hg : (gaussianReal (0 : ℝ) 1).map (fun r : ℝ ↦ σ * r) = gaussianReal 0 v := by
    simp only [gaussianReal_map_const_mul, mul_zero, mul_one]; rfl
  rw [← hg, Measure.map_apply (measurable_const_mul σ) (hs q)]

private theorem map_entry_layerGaussianPerturbMeasure (L_l d : ℕ) (σ : ℝ) :
    (layerGaussianPerturbMeasure L_l d σ).map (entryMeasurableEquiv L_l d) =
      Measure.pi (fun _ : Fin L_l × Fin d × Fin d ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change (layerGaussianPerturbMeasure L_l d σ).map (entryMeasurableEquiv L_l d) =
    Measure.pi (fun _ : Fin L_l × Fin d × Fin d ↦ gaussianReal 0 v)
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hpre :
      (entryMeasurableEquiv L_l d) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun l : Fin L_l ↦
          (fun M : Matrix (Fin d) (Fin d) ℝ ↦ fun q : Fin d × Fin d ↦ M q.1 q.2) ⁻¹'
            Set.univ.pi (fun q : Fin d × Fin d ↦ s (l, q.1, q.2))) := by
    ext S; simp [entryMeasurableEquiv]
  rw [Measure.map_apply (entryMeasurableEquiv L_l d).measurable (MeasurableSet.univ_pi hs),
    hpre, layerGaussianPerturbMeasure_def,
    Measure.pi_pi (μ := fun _ : Fin L_l ↦ TauCeti.Probability.scaledGaussianMatrix d d σ)]
  have hlayer : ∀ l : Fin L_l,
      (TauCeti.Probability.scaledGaussianMatrix d d σ)
          ((fun M : Matrix (Fin d) (Fin d) ℝ ↦ fun q : Fin d × Fin d ↦ M q.1 q.2) ⁻¹'
            Set.univ.pi (fun q : Fin d × Fin d ↦ s (l, q.1, q.2))) =
        ∏ q : Fin d × Fin d, gaussianReal 0 v (s (l, q.1, q.2)) := by
    intro l
    have hm : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ fun q : Fin d × Fin d ↦ M q.1 q.2) :=
      measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
    rw [← Measure.map_apply hm (MeasurableSet.univ_pi fun q ↦ hs (l, q.1, q.2)),
      map_entry_scaledGaussianMatrix d σ,
      Measure.pi_pi (μ := fun _ : Fin d × Fin d ↦ gaussianReal 0 v)]
  simp_rw [hlayer, Fintype.prod_prod_type]

private theorem map_entry_layerGaussianPosterior {L_l d : ℕ}
    (W : Fin L_l → Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    (layerGaussianPosterior W σ).map (entryMeasurableEquiv L_l d) =
      Measure.pi (fun p : Fin L_l × Fin d × Fin d ↦
        gaussianReal (W p.1 p.2.1 p.2.2) ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change (layerGaussianPosterior W σ).map (entryMeasurableEquiv L_l d) =
    Measure.pi (fun p : Fin L_l × Fin d × Fin d ↦ gaussianReal (W p.1 p.2.1 p.2.2) v)
  have hshift :
      (entryMeasurableEquiv L_l d) ∘
          (fun S : Fin L_l → Matrix (Fin d) (Fin d) ℝ ↦ W + S) =
        (fun x : Fin L_l × Fin d × Fin d → ℝ ↦
          fun p ↦ W p.1 p.2.1 p.2.2 + x p) ∘
          (entryMeasurableEquiv L_l d) := by
    funext S p; rfl
  have hmeas_add :
      Measurable (fun x : Fin L_l × Fin d × Fin d → ℝ ↦ fun p ↦ W p.1 p.2.1 p.2.2 + x p) :=
    measurable_pi_iff.mpr fun p ↦ measurable_const.add (measurable_pi_apply p)
  rw [layerGaussianPosterior_def]
  change ((layerGaussianPerturbMeasure L_l d σ).map (fun S ↦ W + S)).map
    (entryMeasurableEquiv L_l d) = _
  rw [Measure.map_map (entryMeasurableEquiv L_l d).measurable (measurable_add_const_matrixPi W),
    hshift, ← Measure.map_map hmeas_add (entryMeasurableEquiv L_l d).measurable,
    map_entry_layerGaussianPerturbMeasure L_l d σ]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hpre :
      (fun x : Fin L_l × Fin d × Fin d → ℝ ↦ fun p ↦ W p.1 p.2.1 p.2.2 + x p) ⁻¹'
          Set.univ.pi s =
        Set.univ.pi (fun p ↦ (fun r : ℝ ↦ W p.1 p.2.1 p.2.2 + r) ⁻¹' s p) := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
  rw [Measure.map_apply hmeas_add (MeasurableSet.univ_pi hs), hpre,
    Measure.pi_pi (μ := fun _ : Fin L_l × Fin d × Fin d ↦ gaussianReal 0 v)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hg : (gaussianReal (0 : ℝ) v).map (fun r : ℝ ↦ W p.1 p.2.1 p.2.2 + r) =
      gaussianReal (W p.1 p.2.1 p.2.2) v := by
    simp only [gaussianReal_map_const_add, zero_add]
  rw [← hg, Measure.map_apply (measurable_const_add (W p.1 p.2.1 p.2.2)) (hs p)]

private theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  have : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map ν e
  refine le_antisymm (klDiv_map_le (μ := μ) (ν := ν) e.measurable) ?_
  have hle := klDiv_map_le (μ := μ.map e) (ν := ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, MeasurableEquiv.symm_comp_self,
    Measure.map_id, Measure.map_map e.symm.measurable e.measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id] at hle

/-- **Exact Gaussian posterior-to-prior KL divergence**: for `0 < σ`, the KL divergence between
`layerGaussianPosterior W σ` and `layerGaussianPerturbMeasure L_l d σ` is finite and equals
`(∑ l, ‖W l‖_F ^ 2) / (2 * σ ^ 2)` (`text/appendix.tex:521`). -/
theorem toReal_klDiv_layerGaussianPosterior {L_l d : ℕ}
    (W : Fin L_l → Matrix (Fin d) (Fin d) ℝ) {σ : ℝ} (hσ : 0 < σ) :
    klDiv (layerGaussianPosterior W σ) (layerGaussianPerturbMeasure L_l d σ) ≠ ∞ ∧
      (klDiv (layerGaussianPosterior W σ) (layerGaussianPerturbMeasure L_l d σ)).toReal =
        (∑ l : Fin L_l, frobeniusNormSq (W l)) / (2 * σ ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    exact pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h)
  have hkl_eq :
      klDiv (layerGaussianPosterior W σ) (layerGaussianPerturbMeasure L_l d σ) =
        klDiv
          (Measure.pi fun p : Fin L_l × Fin d × Fin d ↦ gaussianReal (W p.1 p.2.1 p.2.2) v)
          (Measure.pi fun _ : Fin L_l × Fin d × Fin d ↦ gaussianReal 0 v) := by
    rw [← klDiv_map_measurableEquiv (entryMeasurableEquiv L_l d),
      map_entry_layerGaussianPosterior W σ, map_entry_layerGaussianPerturbMeasure L_l d σ]
  refine ⟨?_, ?_⟩
  · rw [hkl_eq]
    exact klDiv_pi_gaussianReal_ne_top _ _ (fun _ ↦ hv) (fun _ ↦ hv)
  · rw [hkl_eq, toReal_klDiv_pi_gaussianReal _ _ (fun _ ↦ hv) (fun _ ↦ hv)]
    have hterm : ∀ p : Fin L_l × Fin d × Fin d,
        Real.log ((v : ℝ) / v) + ((v : ℝ) + (W p.1 p.2.1 p.2.2 - 0) ^ 2) / v - 1 =
          W p.1 p.2.1 p.2.2 ^ 2 / σ ^ 2 := by
      intro p
      have hv_real : (v : ℝ) = σ ^ 2 := rfl
      rw [hv_real, div_self (pow_ne_zero 2 hσ.ne'), Real.log_one, zero_add, sub_zero,
        add_div, div_self (pow_ne_zero 2 hσ.ne'), add_sub_cancel_left]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.sum_div, ← frobeniusNormSq_def]
    ring

/-- **Balanced-network KL divergence evaluation**: substituting
`σ = perturbScale (L + 1) d L_n ε β_W` for a balanced network `W` expresses the KL divergence in
terms of `spectralFrobeniusComplexity W`. -/
theorem toReal_klDiv_layerGaussianPosterior_balanced {L d : ℕ} (hd : 1 ≤ d)
    (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ)
    {β_W : ℝ} (hβ : 0 < β_W) (hbal : ∀ l : Fin (L + 1), Matrix.spectralNorm (W l) = β_W)
    {L_n ε : ℝ} (hLn : 0 < L_n) (hε : 0 < ε) :
    let σ : ℝ := perturbScale (L + 1) d L_n ε β_W
    klDiv (layerGaussianPosterior W σ) (layerGaussianPerturbMeasure (L + 1) d σ) ≠ ∞ ∧
      (klDiv (layerGaussianPosterior W σ) (layerGaussianPerturbMeasure (L + 1) d σ)).toReal =
        (16 * Real.exp 2 * ((L + 1 : ℕ) : ℝ) ^ 2 * L_n ^ 2 * (d : ℝ) *
            Real.log (4 * (d : ℝ) * ((L + 1 : ℕ) : ℝ)) / ε ^ 2) *
          spectralFrobeniusComplexity W := by
  intro σ
  have hL1 : 1 ≤ L + 1 := Nat.succ_le_succ (Nat.zero_le L)
  have hL_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log (4 * (d : ℝ) * ((L + 1 : ℕ) : ℝ)) := log_four_mul_pos hd hL1
  have hσ : 0 < σ := perturbScale_pos hd hL1 hLn hε hβ
  obtain ⟨hfin, hkl⟩ := toReal_klDiv_layerGaussianPosterior W hσ
  refine ⟨hfin, ?_⟩
  rw [hkl, spectralFrobeniusComplexity_balanced W hβ hbal]
  have hσ_sq :
      σ ^ 2 = ε ^ 2 / (32 * Real.exp 2 * ((L + 1 : ℕ) : ℝ) ^ 2 * L_n ^ 2 *
        β_W ^ (2 * L) * (d : ℝ) * Real.log (4 * (d : ℝ) * ((L + 1 : ℕ) : ℝ))) := by
    dsimp only [σ, perturbScale]
    simp only [Nat.add_sub_cancel]
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, ← pow_mul]
    have hexp2 : ((2 : ℕ) : ℝ) * 1 = 2 := by norm_num
    rw [hexp2]
    ring
  rw [hσ_sq]
  have hlog_ne : Real.log (4 * (d : ℝ) * ((L + 1 : ℕ) : ℝ)) ≠ 0 := hlog.ne'
  field_simp [hε.ne', hL_pos.ne', hLn.ne', hβ.ne', hd_pos.ne', hlog_ne]
  ring

private theorem spectralNorm_diag_two_zero {c : ℝ} (hc : 0 ≤ c) :
    Matrix.spectralNorm (Matrix.diagonal (![c, 0] : Fin 2 → ℝ)) = c := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![c, 0]
  have hfrob : Real.sqrt (frobeniusNormSq D) = c := by
    have hsq : frobeniusNormSq D = c ^ 2 := by
      simp [D, frobeniusNormSq, Fin.sum_univ_two]
    rw [hsq, Real.sqrt_sq hc]
  have hle : Matrix.spectralNorm D ≤ c :=
    (spectralNorm_le_sqrt_frobeniusNormSq D).trans_eq hfrob
  have hge : c ≤ Matrix.spectralNorm D := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_two]
    have hDe₀ : ‖D.toEuclideanLin e₀‖ = c := by
      rw [EuclideanSpace.norm_eq]
      simp only [D, e₀, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne (![c, 0] : Fin 2 → ℝ) (by decide : (0 : Fin 2) ≠ 1),
        Matrix.diagonal_apply_ne (![c, 0] : Fin 2 → ℝ) (by decide : (1 : Fin 2) ≠ 0)]
      norm_num
      exact Real.sqrt_sq hc
    have hb := Matrix.norm_toEuclideanLin_le_spectralNorm D e₀
    rwa [hDe₀, he₀, mul_one] at hb
  exact le_antisymm hle hge

/-- **Erratum 4 (`text/appendix.tex:523`)**: without `1`-homogeneous layer balancing, the
inequality `∑ l, ‖W l‖_F ^ 2 / (∏ k, ‖W k‖_2 ^ (2 / L)) ≤ ∑ l, ‖W l‖_F ^ 2 / ‖W l‖_2 ^ 2` fails
on the unbalanced 2-layer diagonal network `W 0 = diag(10, 0)`, `W 1 = diag(1/10, 0)`
(`100.01 > 2`), whereas `1`-homogeneous layer balancing (`NeuralNetwork.balancedWeights`) preserves
the network predictor and restores exact equality (`2 = 2`). -/
theorem not_unbalanced_complexity_step :
    let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.diagonal ![10, 0], Matrix.diagonal ![1 / 10, 0]]
    let W' : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := balancedWeights 1 (fun _ ↦ 2) W
    (∑ l : Fin 2, frobeniusNormSq (W l) / Matrix.spectralNorm (W l) ^ 2 = 2) ∧
      (∑ l : Fin 2,
          frobeniusNormSq (W l) / ((∏ k : Fin 2, Matrix.spectralNorm (W k)) ^ ((2 : ℝ) / 2)) =
        10001 / 100) ∧
      (2 : ℝ) < 10001 / 100 ∧
      nnPredictor 1 2 relu W' = nnPredictor 1 2 relu W ∧
      (∑ l : Fin 2,
          frobeniusNormSq (W' l) / ((∏ k : Fin 2, Matrix.spectralNorm (W' k)) ^ ((2 : ℝ) / 2)) =
        ∑ l : Fin 2, frobeniusNormSq (W' l) / Matrix.spectralNorm (W' l) ^ 2) := by
  intro W W'
  have hs0 : Matrix.spectralNorm (W 0) = 10 := spectralNorm_diag_two_zero (by norm_num)
  have hs1 : Matrix.spectralNorm (W 1) = 1 / 10 := spectralNorm_diag_two_zero (by norm_num)
  have hf0 : frobeniusNormSq (W 0) = 100 := by
    simp [W, frobeniusNormSq, Fin.sum_univ_two]; norm_num
  have hf1 : frobeniusNormSq (W 1) = 1 / 100 := by
    simp [W, frobeniusNormSq, Fin.sum_univ_two]; norm_num
  have hprod : ∏ k : Fin 2, Matrix.spectralNorm (W k) = 1 := by
    rw [Fin.prod_univ_two, hs0, hs1]; norm_num
  have hpos : ∀ l : Fin 2, 0 < Matrix.spectralNorm (W l) := by
    intro l; fin_cases l <;> simp [hs0, hs1]
  refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
  · rw [Fin.sum_univ_two, hs0, hs1, hf0, hf1]; norm_num
  · rw [Fin.sum_univ_two, hprod, hf0, hf1]; norm_num
  · funext x j
    simp only [nnPredictor_apply]
    exact congrFun (balancedWeights_realize_eq W isPosHomogeneous_relu hpos x) j
  · have hspec' : ∀ l : Fin 2, Matrix.spectralNorm (W' l) = 1 := fun l ↦ by
      rw [balancedWeights_spectralNorm W hpos l, hprod, Real.one_rpow]
    have hprod_one : ∏ k : Fin 2, Matrix.spectralNorm (W' k) = 1 := by
      rw [Fin.prod_univ_two, hspec' 0, hspec' 1]; norm_num
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hprod_one, hspec' 0, hspec' 1]
    norm_num

end GaussianPerturbationAndKL

/-! ### 5. Main Margin Generalization Bound (Theorem 4.4) and Non-Vacuity Witness -/

section TheoremGeneralizationBound

/-- **Theorem 4.4 (`\label{generalization_bound}`, balanced networks)**: for a uniform-width
`(L + 1)`-layer zero-bias neural network with continuous `1`-Lipschitz activation `a` (`a 0 = 0`),
inputs supported in the `L₂`-ball of radius `L_n > 0` across `D ≥ 2` heterogeneous client sample
distributions `𝒟`, and a finite scale grid `β_grid : Fin M → ℝ` (`1 ≤ M`), with `Measure.pi 𝒟`-
probability at least `1 - p`, every balanced network `W` whose common layer spectral norm equals
`β_grid k` for some `k : Fin M` and satisfies `ε ≤ 4 * e * L_n * (β_grid k) ^ (L + 1)` obeys
`G^f(W) ≤ \widetilde{G}_ε^f(W) +
  4 * √((16 e^2 (L+1)^2 L_n^2 d log(4 d (L+1)) 𝒱_L / ε^2 + log(6 M D / p)) / (D - 1))`. -/
theorem theorem_generalization_bound_balanced {L d D M : ℕ}
    (hd : 1 ≤ d) (hD : 2 ≤ D) (hM : 1 ≤ M)
    {a : ℝ → ℝ} (ha_cont : Continuous a) (ha_lip : LipschitzWith 1 a) (ha0 : a 0 = 0)
    (𝒟 : Fin D → Measure ((Fin d → ℝ) × Fin d)) [∀ i, IsProbabilityMeasure (𝒟 i)]
    {L_n ε p : ℝ} (hLn : 0 < L_n) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hX₀_supp : ∀ i : Fin D, ∀ᵐ z ∂(𝒟 i), ‖WithLp.toLp 2 z.1‖ ≤ L_n)
    (β_grid : Fin M → ℝ) (hβ_grid : ∀ k : Fin M, 0 < β_grid k) :
    ∃ E : Set (Fin D → (Fin d → ℝ) × Fin d), MeasurableSet E ∧
      1 - p ≤ (Measure.pi 𝒟).real E ∧
      ∀ z ∈ E, ∀ (k : Fin M) (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ),
        (∀ l : Fin (L + 1), Matrix.spectralNorm (W l) = β_grid k) →
        ε ≤ 4 * Real.exp 1 * L_n * (β_grid k) ^ (L + 1) →
        globalMisclassRisk 𝒟 (nnPredictor L d a) W ≤
          empiricalMarginRisk ε (nnPredictor L d a) W z +
            4 * Real.sqrt
              (((16 * Real.exp 2 * ((L + 1 : ℕ) : ℝ) ^ 2 * L_n ^ 2 * (d : ℝ) *
                    Real.log (4 * (d : ℝ) * ((L + 1 : ℕ) : ℝ)) *
                    spectralFrobeniusComplexity W / ε ^ 2) +
                  Real.log (6 * (M : ℝ) * (D : ℝ) / p)) /
                ((D : ℝ) - 1)) := by
  let X₀ : Set (Fin d → ℝ) := {x | ‖WithLp.toLp 2 x‖ ≤ L_n}
  have hX₀_cont : Continuous (fun x : Fin d → ℝ ↦ ‖WithLp.toLp 2 x‖) := by
    simp_rw [EuclideanSpace.norm_eq]
    fun_prop
  have hX₀_meas : MeasurableSet X₀ := measurableSet_le hX₀_cont.measurable measurable_const
  let P : Fin M → Measure (Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ) :=
    fun k ↦ layerGaussianPerturbMeasure (L + 1) d (perturbScale (L + 1) d L_n ε (β_grid k))
  have hP_prob : ∀ k : Fin M, IsProbabilityMeasure (P k) := fun k ↦ by
    dsimp only [P]; infer_instance
  obtain ⟨E, hE_meas, hE_prob, _, hE_bd⟩ :=
    pacBayes_margin_derandomization_fed_family hM P hD 𝒟 hX₀_meas hX₀_supp
      (measurable_uncurry_nnPredictor L d ha_cont.measurable) hp0 hp1
  refine ⟨E, hE_meas, hE_prob, fun z hz k W hbal hε_le ↦ ?_⟩
  let σ : ℝ := perturbScale (L + 1) d L_n ε (β_grid k)
  let Q : Measure (Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ) := layerGaussianPosterior W σ
  obtain ⟨A, hA_meas, hA_prob, hA_pert⟩ :=
    layerGaussian_output_perturbation_half_prob hd W (hβ_grid k) hbal ha_lip ha0 hLn hε hε_le
  obtain ⟨hkl_fin, hkl_val⟩ :=
    toReal_klDiv_layerGaussianPosterior_balanced hd W (hβ_grid k) hbal hLn hε
  have hbd := hE_bd z hz k W Q hkl_fin A hA_meas hA_prob hA_pert
  rwa [hkl_val, div_mul_eq_mul_div] at hbd

/-- **Theorem 4.4 (`\label{generalization_bound}`, arbitrary nonzero-layer networks via
`1`-homogeneous rebalancing)**: for any network `W` with strictly positive layer spectral norms
and positively `1`-homogeneous `1`-Lipschitz activation `a` (such as ReLU) whose geometric-mean
spectral norm `(∏ l, ‖W l‖₂) ^ (1 / (L + 1))` falls on `β_grid`, the exact same margin
generalization bound holds without requiring a priori balanced layer norms. -/
theorem theorem_generalization_bound_rebalanced {L d D M : ℕ}
    (hd : 1 ≤ d) (hD : 2 ≤ D) (hM : 1 ≤ M)
    {a : ℝ → ℝ} (ha_cont : Continuous a) (ha_lip : LipschitzWith 1 a) (ha_hom : IsPosHomogeneous a)
    (𝒟 : Fin D → Measure ((Fin d → ℝ) × Fin d)) [∀ i, IsProbabilityMeasure (𝒟 i)]
    {L_n ε p : ℝ} (hLn : 0 < L_n) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hX₀_supp : ∀ i : Fin D, ∀ᵐ z ∂(𝒟 i), ‖WithLp.toLp 2 z.1‖ ≤ L_n)
    (β_grid : Fin M → ℝ) (hβ_grid : ∀ k : Fin M, 0 < β_grid k) :
    ∃ E : Set (Fin D → (Fin d → ℝ) × Fin d), MeasurableSet E ∧
      1 - p ≤ (Measure.pi 𝒟).real E ∧
      ∀ z ∈ E, ∀ (k : Fin M) (W : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ),
        (∀ l : Fin (L + 1), 0 < Matrix.spectralNorm (W l)) →
        (∏ l : Fin (L + 1), Matrix.spectralNorm (W l)) ^ (((L + 1 : ℕ) : ℝ)⁻¹) = β_grid k →
        ε ≤ 4 * Real.exp 1 * L_n * ∏ l : Fin (L + 1), Matrix.spectralNorm (W l) →
        globalMisclassRisk 𝒟 (nnPredictor L d a) W ≤
          empiricalMarginRisk ε (nnPredictor L d a) W z +
            4 * Real.sqrt
              (((16 * Real.exp 2 * ((L + 1 : ℕ) : ℝ) ^ 2 * L_n ^ 2 * (d : ℝ) *
                    Real.log (4 * (d : ℝ) * ((L + 1 : ℕ) : ℝ)) *
                    spectralFrobeniusComplexity W / ε ^ 2) +
                  Real.log (6 * (M : ℝ) * (D : ℝ) / p)) /
                ((D : ℝ) - 1)) := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    theorem_generalization_bound_balanced (L := L) hd hD hM ha_cont ha_lip ha_hom.map_zero 𝒟
      hLn hε hp0 hp1 hX₀_supp β_grid hβ_grid
  refine ⟨E, hE_meas, hE_prob, fun z hz k W hW hgeom hε_le ↦ ?_⟩
  let W' : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ := balancedWeights L (fun _ ↦ d) W
  have hbal' : ∀ l : Fin (L + 1), Matrix.spectralNorm (W' l) = β_grid k := fun l ↦ by
    rw [balancedWeights_spectralNorm W hW l, hgeom]
  have hβ_pow : (β_grid k) ^ (L + 1) = ∏ l : Fin (L + 1), Matrix.spectralNorm (W l) := by
    have hP_pos : 0 < ∏ l : Fin (L + 1), Matrix.spectralNorm (W l) :=
      Finset.prod_pos fun l _ ↦ hW l
    have hLne : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← hgeom, ← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le,
      inv_mul_cancel₀ hLne, Real.rpow_one]
  have hpred_eq : nnPredictor L d a W' = nnPredictor L d a W := by
    funext x j
    simp only [nnPredictor_apply]
    exact congrFun (balancedWeights_realize_eq W ha_hom hW x) j
  have hmargin_eq :
      ∀ γ : ℝ, marginLoss γ (nnPredictor L d a) W' = marginLoss γ (nnPredictor L d a) W :=
    fun γ ↦ by ext u; simp only [marginLoss_apply, hpred_eq]; split_ifs <;> rfl
  have hcomp_eq : spectralFrobeniusComplexity W' = spectralFrobeniusComplexity W :=
    spectralFrobeniusComplexity_balancedWeights W hW
  have hbd := hE_bd z hz k W' hbal' (hβ_pow.symm ▸ hε_le)
  rw [globalMisclassRisk_def, empiricalMarginRisk_def] at hbd ⊢
  simp only [hmargin_eq, hcomp_eq] at hbd
  exact hbd

/-- **Non-vacuity witness for Theorem 4.4**: on a concrete 2-layer (`L = 1`, `d = 2`) ReLU
network with identity weight matrices `W 0 = 1`, `W 1 = 1` (`β_W = 1`, `𝒱_L = 4`) and
heterogeneous client point-mass distributions supported on the unit sphere in `ℝ²`, all hypotheses
of `theorem_generalization_bound_balanced` are jointly satisfied and yield an explicit finite
generalization bound. -/
theorem exists_generalization_bound_nontrivial_witness :
    let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let 𝒟 : Fin 2 → Measure ((Fin 2 → ℝ) × Fin 2) :=
      fun i ↦ Measure.dirac (if i = 0 then (![1, 0], 0) else (![0, 1], 1))
    let β_grid : Fin 1 → ℝ := fun _ ↦ 1
    (∀ l : Fin 2, Matrix.spectralNorm (W l) = β_grid 0) ∧
      spectralFrobeniusComplexity W = 4 ∧
      (∀ i : Fin 2, ∀ᵐ z ∂(𝒟 i), ‖WithLp.toLp 2 z.1‖ ≤ 1) ∧
      (1 : ℝ) ≤ 4 * Real.exp 1 * 1 * (β_grid 0) ^ 2 ∧
      ∃ E : Set (Fin 2 → (Fin 2 → ℝ) × Fin 2), MeasurableSet E ∧
        1 / 2 ≤ (Measure.pi 𝒟).real E ∧
        ∀ z ∈ E,
          globalMisclassRisk 𝒟 (nnPredictor 1 2 relu) W ≤
            empiricalMarginRisk 1 (nnPredictor 1 2 relu) W z +
              4 * Real.sqrt
                (((16 * Real.exp 2 * 4 * 1 * 2 * Real.log 16 * 4 / 1) +
                    Real.log (6 * 1 * 2 / (1 / 2))) / (2 - 1)) := by
  intro W 𝒟 β_grid
  have hspec1 : Matrix.spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    have hle : Matrix.spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 := by
      rw [Matrix.spectralNorm_le_iff zero_le_one]
      intro x
      have hx : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x = x := by
        ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i
      rw [hx, one_mul]
    have hge : 1 ≤ Matrix.spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_two]
      have hx : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin e₀ = e₀ := by
        ext i; exact congrFun (Matrix.one_mulVec e₀.ofLp) i
      have hb := Matrix.norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) e₀
      rwa [hx, he₀, mul_one] at hb
    exact le_antisymm hle hge
  have hbal : ∀ l : Fin 2, Matrix.spectralNorm (W l) = β_grid 0 := fun _ ↦ hspec1
  have hcomp : spectralFrobeniusComplexity W = 4 := by
    rw [spectralFrobeniusComplexity_balanced (L := 1) W zero_lt_one hbal]
    have hf : frobeniusNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
      simp only [frobeniusNormSq, Fin.sum_univ_two, Matrix.one_apply]
      norm_num
    have hsum : ∑ l : Fin (1 + 1), frobeniusNormSq (W l) = 4 := by
      simp only [W, hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hsum]
    norm_num
  have hsupp : ∀ i : Fin 2, ∀ᵐ z ∂(𝒟 i), ‖WithLp.toLp 2 z.1‖ ≤ 1 := by
    intro i
    fin_cases i <;> simp [𝒟, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hε_le : (1 : ℝ) ≤ 4 * Real.exp 1 * 1 * (β_grid 0) ^ 2 := by
    have hexp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    simp only [β_grid]; nlinarith
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    theorem_generalization_bound_balanced (L := 1) (d := 2) (D := 2) (M := 1)
      (by omega) (by omega) (by omega)
      lipschitzWith_one_relu.continuous lipschitzWith_one_relu isPosHomogeneous_relu.map_zero
      𝒟 (L_n := 1) (ε := 1) (p := 1 / 2)
      zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      hsupp β_grid (fun _ ↦ zero_lt_one)
  refine ⟨hbal, hcomp, hsupp, hε_le, E, hE_meas, by linarith, fun z hz ↦ ?_⟩
  have hbd := hE_bd z hz 0 W hbal hε_le
  have hnum :
      (16 * Real.exp 2 * ((1 + 1 : ℕ) : ℝ) ^ 2 * (1 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) *
          Real.log (4 * ((2 : ℕ) : ℝ) * ((1 + 1 : ℕ) : ℝ)) *
          spectralFrobeniusComplexity W / (1 : ℝ) ^ 2 +
        Real.log (6 * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / (1 / 2))) /
        (((2 : ℕ) : ℝ) - 1) =
      (16 * Real.exp 2 * 4 * 1 * 2 * Real.log 16 * 4 / 1 +
        Real.log (6 * 1 * 2 / (1 / 2))) / (2 - 1) := by
    rw [hcomp]
    push_cast
    norm_num
  rw [hnum] at hbd
  exact hbd

end TheoremGeneralizationBound

end Papers.arxiv_2305_11584
