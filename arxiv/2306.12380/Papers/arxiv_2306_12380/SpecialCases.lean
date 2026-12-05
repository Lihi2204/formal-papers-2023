module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir M. Perlaza, Iñaki Esnaola, Gaetan
   Bisson, H. Vincent Poor, "On the Validation of Gibbs Algorithms: Training Datasets, Test
   Datasets and their Aggregation", arXiv:2306.12380 (v1), https://arxiv.org/abs/2306.12380v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Papers.arxiv_2306_12380.Validation

/-!
# Special Cases of Gibbs Algorithm Validation: Homogeneous Priors and Jeffreys Divergence

This module formalizes Section IV-D of *On the Validation of Gibbs
Algorithms: Training Datasets, Test Datasets and their Aggregation* (`arXiv:2306.12380v1`) by
Samir M. Perlaza, Iñaki Esnaola, Gaetan Bisson, and H. Vincent Poor on canonical
`TauCeti.boltzmannEntropy` and `InformationTheory.jeffreysDiv` carriers, together with a concrete
intended-domain non-vacuity and strict-positivity witness:

1. **Homogeneous priors, proportional regularization, and Jeffreys divergence**:
   - Identity between the dataset-size-weighted validation error sum and $\lambda_0$ times the
     canonical `InformationTheory.jeffreysDiv`
     (`Papers.arxiv_2306_12380.weighted_test_sub_training_eq_mul_jeffreysDiv`,
     `Papers.arxiv_2306_12380.weighted_test_sub_training_eq_mul_boltzmannEntropy`), holding in
     `EReal` without requiring finiteness of cross test errors, plus the zero-integrability
     finite-prior specialization
     `Papers.arxiv_2306_12380.weighted_test_sub_training_eq_mul_jeffreysDiv_of_isFiniteMeasure`.
2. **Dominance of weighted test errors over weighted training errors**:
   - Inequality in $[0, +\infty]$ showing that the dataset-size-weighted sum of test errors is at
     least the weighted sum of training errors
     (`Papers.arxiv_2306_12380.weighted_training_le_weighted_test`, holding unconditionally on
     arbitrary nonzero priors without any finiteness hypotheses on any of the four risks, and its
     finite-prior specialization
     `Papers.arxiv_2306_12380.weighted_training_le_weighted_test_of_isFiniteMeasure`).
3. **Concrete intended-domain non-vacuity and strict-positivity witness**:
   - `Papers.arxiv_2306_12380.exists_validation_strict_pos_witness` exhibits a concrete binary
     equality-classification problem ($M = X = Y = \mathrm{Bool}$) with non-uniform unnormalized
     prior $Q = 2\,\delta_{\mathrm{true}} + 3\,\delta_{\mathrm{false}}$, $0$-$1$ loss, non-singleton
     datasets $z_1 = [(\mathrm{true}, \mathrm{true}), (\mathrm{false}, \mathrm{false})]$ ($n_1 = 2$)
     and $z_2 = [(\mathrm{true}, \mathrm{false})]$ ($n_2 = 1$), and proportional regularization
     $\lambda_0 = 1$, $\lambda_1 = 3/2$, $\lambda_2 = 3$ where all hypotheses of Theorems 1–5
     and Corollaries 1–3 hold jointly and the sensitivity, Jeffreys divergence, and weighted
     test-minus-training error gap are all strictly positive.

## Main declarations

- `Papers.arxiv_2306_12380.weighted_test_sub_training_eq_mul_jeffreysDiv`,
  `Papers.arxiv_2306_12380.weighted_test_sub_training_eq_mul_boltzmannEntropy`,
  `Papers.arxiv_2306_12380.weighted_test_sub_training_eq_mul_jeffreysDiv_of_isFiniteMeasure`:
  Corollary 2.
- `Papers.arxiv_2306_12380.weighted_training_le_weighted_test`,
  `Papers.arxiv_2306_12380.weighted_training_le_weighted_test_of_isFiniteMeasure`:
  Corollary 3.
- `Papers.arxiv_2306_12380.exists_validation_strict_pos_witness`: intended-domain non-vacuity
  and strict-positivity witness.

## Source correspondence

- `CameraReady-ISIT2023.tex` (`arXiv:2306.12380v1`):
  - Section , Corollary : `weighted_test_sub_training_eq_mul_jeffreysDiv`,
    `weighted_test_sub_training_eq_mul_boltzmannEntropy`,
    `weighted_test_sub_training_eq_mul_jeffreysDiv_of_isFiniteMeasure`.
  - Corollary : `weighted_training_le_weighted_test`,
    `weighted_training_le_weighted_test_of_isFiniteMeasure`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Real InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_12380

/-! ### Section IV-D: Special Cases — Homogeneous Priors, Proportional Regularization, and
Jeffreys Divergence -/

section SpecialCases

variable {M X Y : Type*} [MeasurableSpace M]

/-- **Connection between training errors, test errors, and Jeffreys divergence under homogeneous
priors and proportional regularization**:
under a common nonzero prior $Q$ and proportional regularization
$\lambda_1 = \frac{n_0}{n_1} \lambda_0$, $\lambda_2 = \frac{n_0}{n_2} \lambda_0$, whenever the two
training errors $\mathsf{R}_{z_1}(P_1)$ and $\mathsf{R}_{z_2}(P_2)$ are finite,
$$\left( \frac{n_1}{n_0} \mathsf{R}_{z_1}(P_2) - \frac{n_2}{n_0} \mathsf{R}_{z_2}(P_2) \right) +
\left( \frac{n_2}{n_0} \mathsf{R}_{z_2}(P_1) - \frac{n_1}{n_0} \mathsf{R}_{z_1}(P_1) \right) =
\lambda_0 \, D_{\mathrm{J}}(P_1, P_2)$$
in `EReal` on the canonical `InformationTheory.jeffreysDiv` carrier, without requiring finiteness
of the cross test errors $\mathsf{R}_{z_1}(P_2)$ or $\mathsf{R}_{z_2}(P_1)$. -/
theorem weighted_test_sub_training_eq_mul_jeffreysDiv {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Q : Measure M} [NeZero Q] {z₁ z₂ : List (X × Y)} (hz₁ : z₁ ≠ []) (hz₂ : z₂ ≠ [])
    (hQfin₁ : Q {θ | empiricalRisk f ℓ z₁ θ = ⊤} = 0)
    (hQfin₂ : Q {θ | empiricalRisk f ℓ z₂ θ = ⊤} = 0)
    (hmeas₁ : AEMeasurable (empiricalRisk f ℓ z₁) Q)
    (hmeas₂ : AEMeasurable (empiricalRisk f ℓ z₂) Q) {lam₀ lam₁ lam₂ : ℝ}
    (hprop₁ : lam₁ = (((z₁ ++ z₂).length : ℝ) / (z₁.length : ℝ)) * lam₀)
    (hprop₂ : lam₂ = (((z₁ ++ z₂).length : ℝ) / (z₂.length : ℝ)) * lam₀)
    (hlam₁ : lam₁ ∈ admissibleRegSet f ℓ Q z₁)
    (hlam₂ : lam₂ ∈ admissibleRegSet f ℓ Q z₂)
    (hR₁₁ : expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₁ lam₁) ≠ ⊤)
    (hR₂₂ : expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₂ lam₂) ≠ ⊤) :
    ((((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
        (expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₂ lam₂) : EReal) -
      (((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
        (expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₂ lam₂) : EReal)) +
    ((((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
        (expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₁ lam₁) : EReal) -
      (((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
        (expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₁ lam₁) : EReal)) =
      (lam₀ : EReal) *
        (InformationTheory.jeffreysDiv (gibbsMeasure f ℓ Q z₁ lam₁)
          (gibbsMeasure f ℓ Q z₂ lam₂) : EReal) := by
  have hP₁prob : IsProbabilityMeasure (gibbsMeasure f ℓ Q z₁ lam₁) :=
    isProbabilityMeasure_gibbsMeasure hQfin₁ hmeas₁ hlam₁
  have hP₂prob : IsProbabilityMeasure (gibbsMeasure f ℓ Q z₂ lam₂) :=
    isProbabilityMeasure_gibbsMeasure hQfin₂ hmeas₂ hlam₂
  have ⟨hE₁_top, hE₁_bot⟩ :=
    boltzmannEntropy_gibbsMeasure_ne_top_and_ne_bot hQfin₁ hmeas₁ hlam₁ hR₁₁
  have ⟨hE₂_top, hE₂_bot⟩ :=
    boltzmannEntropy_gibbsMeasure_ne_top_and_ne_bot hQfin₂ hmeas₂ hlam₂ hR₂₂
  have hn₁ : 0 < (z₁.length : ℝ) := Nat.cast_pos.2 (List.length_pos_iff.2 hz₁)
  have hn₂ : 0 < (z₂.length : ℝ) := Nat.cast_pos.2 (List.length_pos_iff.2 hz₂)
  have hn₀ : 0 < ((z₁ ++ z₂).length : ℝ) := by
    rw [List.length_append, Nat.cast_add]
    positivity
  have hw₁ : 0 < (z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) := div_pos hn₁ hn₀
  have hw₂ : 0 < (z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) := div_pos hn₂ hn₀
  have hlam₀_pos : 0 < lam₀ := by
    have h1 : 0 < lam₁ := hlam₁.1
    rw [hprop₁] at h1
    exact pos_of_mul_pos_right h1 (div_nonneg hn₀.le hn₁.le)
  have hmul₁ : (z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) * lam₁ = lam₀ := by
    rw [hprop₁]
    field_simp [hn₁.ne', hn₀.ne']
  have hmul₂ : (z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) * lam₂ = lam₀ := by
    rw [hprop₂]
    field_simp [hn₂.ne', hn₀.ne']
  have hT₁ := expectedEmpiricalRisk_gibbsMeasure_sub_self Measure.AbsolutelyContinuous.rfl hQfin₁
    hQfin₂ hmeas₁ hmeas₂ hlam₁ hlam₂ hR₁₁ hE₂_top
  have hT₂ := expectedEmpiricalRisk_gibbsMeasure_sub_self Measure.AbsolutelyContinuous.rfl hQfin₂
    hQfin₁ hmeas₂ hmeas₁ hlam₂ hlam₁ hR₂₂ hE₁_top
  rw [InformationTheory.jeffreysDiv_def, EReal.coe_ennreal_add]
  by_cases hR₁₂ : expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₂ lam₂) = ⊤
  · have hkl₂₁ : InformationTheory.klDiv (gibbsMeasure f ℓ Q z₂ lam₂)
        (gibbsMeasure f ℓ Q z₁ lam₁) = ⊤ := by
      have hb := boltzmannEntropy_gibbsMeasure_right
        (gibbsMeasure_absolutelyContinuous f ℓ Q z₂ lam₂) hQfin₁ hmeas₁ hlam₁ hE₂_top hE₂_bot
      rw [boltzmannEntropy_eq_klDiv_of_isProbabilityMeasure (gibbsMeasure f ℓ Q z₂ lam₂)
          (gibbsMeasure f ℓ Q z₁ lam₁), hR₁₂, EReal.coe_ennreal_top,
        logPartitionFun_eq_logPartition hQfin₁ hmeas₁ hlam₁,
        EReal.coe_mul_top_of_pos (one_div_pos.2 hlam₁.1), EReal.coe_add_top,
        EReal.top_add_of_ne_bot hE₂_bot] at hb
      exact EReal.coe_ennreal_eq_top_iff.1 hb
    have hterm₂_ne_bot : ((((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
          (expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₁ lam₁) : EReal) -
        (((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
          (expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₁ lam₁) : EReal)) ≠ ⊥ := by
      rw [← EReal.coe_ennreal_toReal hR₁₁, ← EReal.coe_mul]
      by_cases hR₂₁ : expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₁ lam₁) = ⊤
      · rw [hR₂₁, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hw₂, EReal.top_sub_coe]
        exact top_ne_bot
      · rw [← EReal.coe_ennreal_toReal hR₂₁, ← EReal.coe_mul, ← EReal.coe_sub]
        exact EReal.coe_ne_bot _
    rw [hR₁₂, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hw₁,
      ← EReal.coe_ennreal_toReal hR₂₂, ← EReal.coe_mul, EReal.top_sub_coe,
      EReal.top_add_of_ne_bot hterm₂_ne_bot, hkl₂₁, EReal.coe_ennreal_top,
      EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _), EReal.coe_mul_top_of_pos hlam₀_pos]
  · by_cases hR₂₁ : expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₁ lam₁) = ⊤
    · have hkl₁₂ : InformationTheory.klDiv (gibbsMeasure f ℓ Q z₁ lam₁)
          (gibbsMeasure f ℓ Q z₂ lam₂) = ⊤ := by
        have hb := boltzmannEntropy_gibbsMeasure_right
          (gibbsMeasure_absolutelyContinuous f ℓ Q z₁ lam₁) hQfin₂ hmeas₂ hlam₂ hE₁_top hE₁_bot
        rw [boltzmannEntropy_eq_klDiv_of_isProbabilityMeasure (gibbsMeasure f ℓ Q z₁ lam₁)
            (gibbsMeasure f ℓ Q z₂ lam₂), hR₂₁, EReal.coe_ennreal_top,
          logPartitionFun_eq_logPartition hQfin₂ hmeas₂ hlam₂,
          EReal.coe_mul_top_of_pos (one_div_pos.2 hlam₂.1), EReal.coe_add_top,
          EReal.top_add_of_ne_bot hE₁_bot] at hb
        exact EReal.coe_ennreal_eq_top_iff.1 hb
      have hterm₁_ne_bot : ((((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
            (expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₂ lam₂) : EReal) -
          (((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
            (expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₂ lam₂) : EReal)) ≠ ⊥ := by
        rw [← EReal.coe_ennreal_toReal hR₁₂, ← EReal.coe_ennreal_toReal hR₂₂, ← EReal.coe_mul,
          ← EReal.coe_mul, ← EReal.coe_sub]
        exact EReal.coe_ne_bot _
      rw [hR₂₁, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hw₂,
        ← EReal.coe_ennreal_toReal hR₁₁, ← EReal.coe_mul, EReal.top_sub_coe,
        EReal.add_top_of_ne_bot hterm₁_ne_bot, hkl₁₂, EReal.coe_ennreal_top,
        EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _), EReal.coe_mul_top_of_pos hlam₀_pos]
    · have hkl₂₁ : InformationTheory.klDiv (gibbsMeasure f ℓ Q z₂ lam₂)
          (gibbsMeasure f ℓ Q z₁ lam₁) ≠ ⊤ := by
        have hb := boltzmannEntropy_gibbsMeasure_right
          (gibbsMeasure_absolutelyContinuous f ℓ Q z₂ lam₂) hQfin₁ hmeas₁ hlam₁ hE₂_top hE₂_bot
        rw [boltzmannEntropy_eq_klDiv_of_isProbabilityMeasure (gibbsMeasure f ℓ Q z₂ lam₂)
            (gibbsMeasure f ℓ Q z₁ lam₁),
          logPartitionFun_eq_logPartition hQfin₁ hmeas₁ hlam₁, ← EReal.coe_ennreal_toReal hR₁₂,
          ← EReal.coe_toReal hE₂_top hE₂_bot, ← EReal.coe_mul, ← EReal.coe_add,
          ← EReal.coe_add] at hb
        intro htop
        rw [htop, EReal.coe_ennreal_top] at hb
        exact EReal.top_ne_coe _ hb
      have hkl₁₂ : InformationTheory.klDiv (gibbsMeasure f ℓ Q z₁ lam₁)
          (gibbsMeasure f ℓ Q z₂ lam₂) ≠ ⊤ := by
        have hb := boltzmannEntropy_gibbsMeasure_right
          (gibbsMeasure_absolutelyContinuous f ℓ Q z₁ lam₁) hQfin₂ hmeas₂ hlam₂ hE₁_top hE₁_bot
        rw [boltzmannEntropy_eq_klDiv_of_isProbabilityMeasure (gibbsMeasure f ℓ Q z₁ lam₁)
            (gibbsMeasure f ℓ Q z₂ lam₂),
          logPartitionFun_eq_logPartition hQfin₂ hmeas₂ hlam₂, ← EReal.coe_ennreal_toReal hR₂₁,
          ← EReal.coe_toReal hE₁_top hE₁_bot, ← EReal.coe_mul, ← EReal.coe_add,
          ← EReal.coe_add] at hb
        intro htop
        rw [htop, EReal.coe_ennreal_top] at hb
        exact EReal.top_ne_coe _ hb
      rw [boltzmannEntropy_eq_klDiv_of_isProbabilityMeasure (gibbsMeasure f ℓ Q z₂ lam₂)
          (gibbsMeasure f ℓ Q z₁ lam₁), ← EReal.coe_ennreal_toReal hR₁₂,
        ← EReal.coe_ennreal_toReal hR₁₁, ← EReal.coe_toReal hE₁_top hE₁_bot,
        ← EReal.coe_toReal hE₂_top hE₂_bot, ← EReal.coe_ennreal_toReal hkl₂₁] at hT₁
      rw [boltzmannEntropy_eq_klDiv_of_isProbabilityMeasure (gibbsMeasure f ℓ Q z₁ lam₁)
          (gibbsMeasure f ℓ Q z₂ lam₂), ← EReal.coe_ennreal_toReal hR₂₁,
        ← EReal.coe_ennreal_toReal hR₂₂, ← EReal.coe_toReal hE₂_top hE₂_bot,
        ← EReal.coe_toReal hE₁_top hE₁_bot, ← EReal.coe_ennreal_toReal hkl₁₂] at hT₂
      have hT₁' : (expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₂ lam₂)).toReal -
          (expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₁ lam₁)).toReal =
          lam₁ * ((TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z₁ lam₁)).toReal +
            (InformationTheory.klDiv (gibbsMeasure f ℓ Q z₂ lam₂)
              (gibbsMeasure f ℓ Q z₁ lam₁)).toReal -
            (TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z₂ lam₂)).toReal) := by
        exact_mod_cast hT₁
      have hT₂' : (expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₁ lam₁)).toReal -
          (expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₂ lam₂)).toReal =
          lam₂ * ((TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z₂ lam₂)).toReal +
            (InformationTheory.klDiv (gibbsMeasure f ℓ Q z₁ lam₁)
              (gibbsMeasure f ℓ Q z₂ lam₂)).toReal -
            (TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z₁ lam₁)).toReal) := by
        exact_mod_cast hT₂
      rw [← EReal.coe_ennreal_toReal hR₁₂, ← EReal.coe_ennreal_toReal hR₂₂,
        ← EReal.coe_ennreal_toReal hR₂₁, ← EReal.coe_ennreal_toReal hR₁₁,
        ← EReal.coe_ennreal_toReal hkl₁₂, ← EReal.coe_ennreal_toReal hkl₂₁]
      norm_cast
      linear_combination
        ((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ)) * hT₁' +
        ((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ)) * hT₂' +
        ((TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z₁ lam₁)).toReal +
          (InformationTheory.klDiv (gibbsMeasure f ℓ Q z₂ lam₂)
            (gibbsMeasure f ℓ Q z₁ lam₁)).toReal -
          (TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z₂ lam₂)).toReal) * hmul₁ +
        ((TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z₂ lam₂)).toReal +
          (InformationTheory.klDiv (gibbsMeasure f ℓ Q z₁ lam₁)
            (gibbsMeasure f ℓ Q z₂ lam₂)).toReal -
          (TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z₁ lam₁)).toReal) * hmul₂

/-- Equivalent form of Corollary 2
written explicitly with the symmetric sum $D(P_1 \Vert P_2) + D(P_2 \Vert P_1)$ of
`TauCeti.boltzmannEntropy`. -/
theorem weighted_test_sub_training_eq_mul_boltzmannEntropy {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Q : Measure M} [NeZero Q] {z₁ z₂ : List (X × Y)} (hz₁ : z₁ ≠ []) (hz₂ : z₂ ≠ [])
    (hQfin₁ : Q {θ | empiricalRisk f ℓ z₁ θ = ⊤} = 0)
    (hQfin₂ : Q {θ | empiricalRisk f ℓ z₂ θ = ⊤} = 0)
    (hmeas₁ : AEMeasurable (empiricalRisk f ℓ z₁) Q)
    (hmeas₂ : AEMeasurable (empiricalRisk f ℓ z₂) Q) {lam₀ lam₁ lam₂ : ℝ}
    (hprop₁ : lam₁ = (((z₁ ++ z₂).length : ℝ) / (z₁.length : ℝ)) * lam₀)
    (hprop₂ : lam₂ = (((z₁ ++ z₂).length : ℝ) / (z₂.length : ℝ)) * lam₀)
    (hlam₁ : lam₁ ∈ admissibleRegSet f ℓ Q z₁)
    (hlam₂ : lam₂ ∈ admissibleRegSet f ℓ Q z₂)
    (hR₁₁ : expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₁ lam₁) ≠ ⊤)
    (hR₂₂ : expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₂ lam₂) ≠ ⊤) :
    ((((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
        (expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₂ lam₂) : EReal) -
      (((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
        (expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₂ lam₂) : EReal)) +
    ((((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
        (expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₁ lam₁) : EReal) -
      (((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
        (expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₁ lam₁) : EReal)) =
      (lam₀ : EReal) *
        (TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q z₂ lam₂) (gibbsMeasure f ℓ Q z₁ lam₁) +
          TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q z₁ lam₁) (gibbsMeasure f ℓ Q z₂ lam₂)) := by
  have : IsProbabilityMeasure (gibbsMeasure f ℓ Q z₁ lam₁) :=
    isProbabilityMeasure_gibbsMeasure hQfin₁ hmeas₁ hlam₁
  have : IsProbabilityMeasure (gibbsMeasure f ℓ Q z₂ lam₂) :=
    isProbabilityMeasure_gibbsMeasure hQfin₂ hmeas₂ hlam₂
  rw [weighted_test_sub_training_eq_mul_jeffreysDiv hz₁ hz₂ hQfin₁ hQfin₂ hmeas₁ hmeas₂ hprop₁
    hprop₂ hlam₁ hlam₂ hR₁₁ hR₂₂, InformationTheory.jeffreysDiv_def, EReal.coe_ennreal_add,
    ← boltzmannEntropy_eq_klDiv_of_isProbabilityMeasure,
    ← boltzmannEntropy_eq_klDiv_of_isProbabilityMeasure]

/-- Finite-prior specialization of Corollary 2, requiring zero
admissibility or integrability hypotheses beyond $\lambda_0 > 0$. -/
theorem weighted_test_sub_training_eq_mul_jeffreysDiv_of_isFiniteMeasure {f : M → X → Y}
    {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q] {z₁ z₂ : List (X × Y)}
    (hz₁ : z₁ ≠ []) (hz₂ : z₂ ≠ [])
    (hQfin₁ : Q {θ | empiricalRisk f ℓ z₁ θ = ⊤} = 0)
    (hQfin₂ : Q {θ | empiricalRisk f ℓ z₂ θ = ⊤} = 0)
    (hmeas₁ : AEMeasurable (empiricalRisk f ℓ z₁) Q)
    (hmeas₂ : AEMeasurable (empiricalRisk f ℓ z₂) Q) {lam₀ lam₁ lam₂ : ℝ} (hlam₀ : 0 < lam₀)
    (hprop₁ : lam₁ = (((z₁ ++ z₂).length : ℝ) / (z₁.length : ℝ)) * lam₀)
    (hprop₂ : lam₂ = (((z₁ ++ z₂).length : ℝ) / (z₂.length : ℝ)) * lam₀) :
    ((((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
        (expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₂ lam₂) : EReal) -
      (((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
        (expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₂ lam₂) : EReal)) +
    ((((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
        (expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₁ lam₁) : EReal) -
      (((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) : ℝ) : EReal) *
        (expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₁ lam₁) : EReal)) =
      (lam₀ : EReal) *
        (InformationTheory.jeffreysDiv (gibbsMeasure f ℓ Q z₁ lam₁)
          (gibbsMeasure f ℓ Q z₂ lam₂) : EReal) := by
  have hn₁ : 0 < (z₁.length : ℝ) := Nat.cast_pos.2 (List.length_pos_iff.2 hz₁)
  have hn₂ : 0 < (z₂.length : ℝ) := Nat.cast_pos.2 (List.length_pos_iff.2 hz₂)
  have hn₀ : 0 < ((z₁ ++ z₂).length : ℝ) := by
    rw [List.length_append, Nat.cast_add]
    positivity
  have hlam₁_pos : 0 < lam₁ := by rw [hprop₁]; positivity
  have hlam₂_pos : 0 < lam₂ := by rw [hprop₂]; positivity
  obtain ⟨hadm₁, hR₁₁⟩ :=
    mem_admissibleRegSet_and_expectedEmpiricalRisk_ne_top_of_isFiniteMeasure hQfin₁ hmeas₁ hlam₁_pos
  obtain ⟨hadm₂, hR₂₂⟩ :=
    mem_admissibleRegSet_and_expectedEmpiricalRisk_ne_top_of_isFiniteMeasure hQfin₂ hmeas₂ hlam₂_pos
  exact weighted_test_sub_training_eq_mul_jeffreysDiv hz₁ hz₂ hQfin₁ hQfin₂ hmeas₁ hmeas₂ hprop₁
    hprop₂ hadm₁ hadm₂ hR₁₁ hR₂₂

private lemma lintegral_ofReal_linear_mul_density {M X Y : Type*} [MeasurableSpace M]
    {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q P : Measure M} [IsProbabilityMeasure P]
    {z : List (X × Y)} (hPfin : P {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {p : M → ℝ}
    (hp_meas : AEMeasurable p Q) (hp_nn : ∀ θ, 0 ≤ p θ)
    (hP : P = Q.withDensity (fun θ ↦ ENNReal.ofReal (p θ)))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ θ, ENNReal.ofReal ((a * empiricalRiskReal f ℓ z θ + b) * p θ) ∂Q =
      ENNReal.ofReal a * expectedEmpiricalRisk f ℓ z P + ENNReal.ofReal b := by
  have hL_nn : ∀ θ, 0 ≤ empiricalRiskReal f ℓ z θ := empiricalRiskReal_nonneg f ℓ z
  have hcongr : (fun θ ↦ ENNReal.ofReal ((a * empiricalRiskReal f ℓ z θ + b) * p θ)) =
      fun θ ↦ ENNReal.ofReal (p θ) *
          (ENNReal.ofReal a * ENNReal.ofReal (empiricalRiskReal f ℓ z θ)) +
        ENNReal.ofReal (p θ) * ENNReal.ofReal b := by
    ext θ
    have h1 : (a * empiricalRiskReal f ℓ z θ + b) * p θ =
        p θ * (a * empiricalRiskReal f ℓ z θ) + p θ * b := by ring
    rw [h1, ENNReal.ofReal_add (mul_nonneg (hp_nn θ) (mul_nonneg ha (hL_nn θ)))
        (mul_nonneg (hp_nn θ) hb),
      ENNReal.ofReal_mul (hp_nn θ), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (hp_nn θ)]
  have hpE : AEMeasurable (fun θ ↦ ENNReal.ofReal (p θ)) Q := hp_meas.ennreal_ofReal
  have hLE : AEMeasurable (fun θ ↦ ENNReal.ofReal (empiricalRiskReal f ℓ z θ)) Q :=
    hmeas.ennreal_toReal.ennreal_ofReal
  have hterm1 : AEMeasurable (fun θ ↦ ENNReal.ofReal (p θ) *
      (ENNReal.ofReal a * ENNReal.ofReal (empiricalRiskReal f ℓ z θ))) Q :=
    hpE.mul (aemeasurable_const.mul hLE)
  rw [hcongr, lintegral_add_left' hterm1]
  have hI₁ : ∫⁻ θ, ENNReal.ofReal (p θ) *
      (ENNReal.ofReal a * ENNReal.ofReal (empiricalRiskReal f ℓ z θ)) ∂Q =
      ENNReal.ofReal a * expectedEmpiricalRisk f ℓ z P := by
    have hpi : (∫⁻ θ, ENNReal.ofReal (p θ) *
        (ENNReal.ofReal a * ENNReal.ofReal (empiricalRiskReal f ℓ z θ)) ∂Q) =
        ∫⁻ θ, ((fun θ ↦ ENNReal.ofReal (p θ)) *
          fun θ ↦ ENNReal.ofReal a * ENNReal.ofReal (empiricalRiskReal f ℓ z θ)) θ ∂Q := rfl
    rw [hpi, ← lintegral_withDensity_eq_lintegral_mul₀ hpE (hLE.const_mul (ENNReal.ofReal a)),
      ← hP, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, expectedEmpiricalRisk_def]
    congr 1
    exact lintegral_congr_ae (ae_ofReal_empiricalRiskReal hPfin)
  have hI₂ : ∫⁻ θ, ENNReal.ofReal (p θ) * ENNReal.ofReal b ∂Q = ENNReal.ofReal b := by
    have hpi : (∫⁻ θ, ENNReal.ofReal (p θ) * ENNReal.ofReal b ∂Q) =
        ∫⁻ θ, ((fun θ ↦ ENNReal.ofReal (p θ)) * fun _ : M ↦ ENNReal.ofReal b) θ ∂Q := rfl
    rw [hpi, ← lintegral_withDensity_eq_lintegral_mul₀ hpE aemeasurable_const, ← hP,
      lintegral_const, measure_univ, mul_one]
  rw [hI₁, hI₂]

/-- **Weighted sum of test errors dominates weighted sum of training errors under homogeneous
priors and proportional regularization**: in $[0, +\infty]$,
$$\frac{n_1}{n_0} \mathsf{R}_{z_1}(P_1) + \frac{n_2}{n_0} \mathsf{R}_{z_2}(P_2) \le
\frac{n_1}{n_0} \mathsf{R}_{z_1}(P_2) + \frac{n_2}{n_0} \mathsf{R}_{z_2}(P_1),$$
holding unconditionally on arbitrary nonzero (including infinite $\sigma$-finite) priors $Q$
without requiring finiteness of any of the four expected empirical risks
$\mathsf{R}_{z_i}(P_j)$. -/
theorem weighted_training_le_weighted_test {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M}
    [NeZero Q] {z₁ z₂ : List (X × Y)} (hz₁ : z₁ ≠ []) (hz₂ : z₂ ≠ [])
    (hQfin₁ : Q {θ | empiricalRisk f ℓ z₁ θ = ⊤} = 0)
    (hQfin₂ : Q {θ | empiricalRisk f ℓ z₂ θ = ⊤} = 0)
    (hmeas₁ : AEMeasurable (empiricalRisk f ℓ z₁) Q)
    (hmeas₂ : AEMeasurable (empiricalRisk f ℓ z₂) Q) {lam₀ lam₁ lam₂ : ℝ}
    (hprop₁ : lam₁ = (((z₁ ++ z₂).length : ℝ) / (z₁.length : ℝ)) * lam₀)
    (hprop₂ : lam₂ = (((z₁ ++ z₂).length : ℝ) / (z₂.length : ℝ)) * lam₀)
    (hlam₁ : lam₁ ∈ admissibleRegSet f ℓ Q z₁)
    (hlam₂ : lam₂ ∈ admissibleRegSet f ℓ Q z₂) :
    (z₁.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) *
        expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₁ lam₁) +
      (z₂.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) *
        expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₂ lam₂) ≤
    (z₁.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) *
        expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₂ lam₂) +
      (z₂.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) *
        expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₁ lam₁) := by
  have hn₁ : 0 < (z₁.length : ℝ) := Nat.cast_pos.2 (List.length_pos_iff.2 hz₁)
  have hn₂ : 0 < (z₂.length : ℝ) := Nat.cast_pos.2 (List.length_pos_iff.2 hz₂)
  have hn₀ : 0 < ((z₁ ++ z₂).length : ℝ) := by
    rw [List.length_append, Nat.cast_add]
    positivity
  have hlam₀_pos : 0 < lam₀ := by
    have h1 : 0 < lam₁ := hlam₁.1
    rw [hprop₁] at h1
    exact pos_of_mul_pos_right h1 (div_nonneg hn₀.le hn₁.le)
  have hP₁prob : IsProbabilityMeasure (gibbsMeasure f ℓ Q z₁ lam₁) :=
    isProbabilityMeasure_gibbsMeasure hQfin₁ hmeas₁ hlam₁
  have hP₂prob : IsProbabilityMeasure (gibbsMeasure f ℓ Q z₂ lam₂) :=
    isProbabilityMeasure_gibbsMeasure hQfin₂ hmeas₂ hlam₂
  let u : M → ℝ := fun θ ↦ (1 / lam₁) * empiricalRiskReal f ℓ z₁ θ
  let v : M → ℝ := fun θ ↦ (1 / lam₂) * empiricalRiskReal f ℓ z₂ θ
  let K₁ : ℝ := MeasureTheory.logPartition Q (1 / lam₁) (empiricalRiskReal f ℓ z₁)
  let K₂ : ℝ := MeasureTheory.logPartition Q (1 / lam₂) (empiricalRiskReal f ℓ z₂)
  let p₁ : M → ℝ := fun θ ↦ Real.exp (-K₁ - u θ)
  let p₂ : M → ℝ := fun θ ↦ Real.exp (-K₂ - v θ)
  let C : ℝ := |K₁| + |K₂|
  have hu_nn : ∀ θ, 0 ≤ u θ := fun θ ↦
    mul_nonneg (one_div_nonneg.2 hlam₁.1.le) (empiricalRiskReal_nonneg f ℓ z₁ θ)
  have hv_nn : ∀ θ, 0 ≤ v θ := fun θ ↦
    mul_nonneg (one_div_nonneg.2 hlam₂.1.le) (empiricalRiskReal_nonneg f ℓ z₂ θ)
  have hKC₁_nn : 0 ≤ K₁ + C := by linarith [neg_abs_le K₁, abs_nonneg K₂]
  have hKC₂_nn : 0 ≤ K₂ + C := by linarith [neg_abs_le K₂, abs_nonneg K₁]
  have hp₁_pos : ∀ θ, 0 < p₁ θ := fun _ ↦ Real.exp_pos _
  have hp₂_pos : ∀ θ, 0 < p₂ θ := fun _ ↦ Real.exp_pos _
  have hpt : ∀ θ : M,
      (u θ + K₁ + C) * p₁ θ + (v θ + K₂ + C) * p₂ θ ≤
        (u θ + K₁ + C) * p₂ θ + (v θ + K₂ + C) * p₁ θ := by
    intro θ
    have hprod : 0 ≤ (u θ + K₁ - (v θ + K₂)) * (p₂ θ - p₁ θ) := by
      rcases le_total (u θ + K₁) (v θ + K₂) with hle | hle
      · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle) (sub_nonpos.2 ?_)
        exact Real.exp_le_exp.2 (by linarith)
      · refine mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 ?_)
        exact Real.exp_le_exp.2 (by linarith)
    have heq : ((u θ + K₁) * p₂ θ + (v θ + K₂) * p₁ θ) -
        ((u θ + K₁) * p₁ θ + (v θ + K₂) * p₂ θ) =
        (u θ + K₁ - (v θ + K₂)) * (p₂ θ - p₁ θ) := by ring
    linarith
  have hint₁ : Integrable (fun θ ↦ Real.exp (-u θ)) Q :=
    ((mem_admissibleRegSet_iff_integrable hQfin₁ hmeas₁).1 hlam₁).2
  have hint₂ : Integrable (fun θ ↦ Real.exp (-v θ)) Q :=
    ((mem_admissibleRegSet_iff_integrable hQfin₂ hmeas₂).1 hlam₂).2
  have hZ₁_pos : 0 < ∫ θ, Real.exp (-u θ) ∂Q := integral_exp_pos hint₁
  have hZ₂_pos : 0 < ∫ θ, Real.exp (-v θ) ∂Q := integral_exp_pos hint₂
  have hP₁_eq : gibbsMeasure f ℓ Q z₁ lam₁ = Q.withDensity (fun θ ↦ ENNReal.ofReal (p₁ θ)) := by
    rw [gibbsMeasure_eq_paperLib_gibbsMeasure hQfin₁ hmeas₁ hlam₁,
      MeasureTheory.gibbsMeasure_def, Measure.tilted]
    congr 1 with θ
    have hK : Real.exp K₁ = ∫ y, Real.exp (-u y) ∂Q := by
      dsimp only [K₁]
      rw [MeasureTheory.logPartition_def, MeasureTheory.gibbsPartition_def]
      exact Real.exp_log hZ₁_pos
    have hexp : Real.exp (-u θ) / ∫ y, Real.exp (-u y) ∂Q = p₁ θ := by
      rw [← hK, ← Real.exp_sub]
      congr 1
      ring
    rw [hexp]
  have hP₂_eq : gibbsMeasure f ℓ Q z₂ lam₂ = Q.withDensity (fun θ ↦ ENNReal.ofReal (p₂ θ)) := by
    rw [gibbsMeasure_eq_paperLib_gibbsMeasure hQfin₂ hmeas₂ hlam₂,
      MeasureTheory.gibbsMeasure_def, Measure.tilted]
    congr 1 with θ
    have hK : Real.exp K₂ = ∫ y, Real.exp (-v y) ∂Q := by
      dsimp only [K₂]
      rw [MeasureTheory.logPartition_def, MeasureTheory.gibbsPartition_def]
      exact Real.exp_log hZ₂_pos
    have hexp : Real.exp (-v θ) / ∫ y, Real.exp (-v y) ∂Q = p₂ θ := by
      rw [← hK, ← Real.exp_sub]
      congr 1
      ring
    rw [hexp]
  have hu_meas : AEMeasurable u Q := hmeas₁.ennreal_toReal.const_mul (1 / lam₁)
  have hv_meas : AEMeasurable v Q := hmeas₂.ennreal_toReal.const_mul (1 / lam₂)
  have hp₁_meas : AEMeasurable p₁ Q := (hu_meas.const_sub (-K₁)).exp
  have hp₂_meas : AEMeasurable p₂ Q := (hv_meas.const_sub (-K₂)).exp
  have hlint :
      ∫⁻ θ, ENNReal.ofReal ((u θ + K₁ + C) * p₁ θ + (v θ + K₂ + C) * p₂ θ) ∂Q ≤
        ∫⁻ θ, ENNReal.ofReal ((u θ + K₁ + C) * p₂ θ + (v θ + K₂ + C) * p₁ θ) ∂Q :=
    lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal (hpt θ)
  have hLHS_eq :
      ∫⁻ θ, ENNReal.ofReal ((u θ + K₁ + C) * p₁ θ + (v θ + K₂ + C) * p₂ θ) ∂Q =
        (ENNReal.ofReal (1 / lam₁) * expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₁ lam₁) +
          ENNReal.ofReal (K₁ + C)) +
        (ENNReal.ofReal (1 / lam₂) * expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₂ lam₂) +
          ENNReal.ofReal (K₂ + C)) := by
    have hsplit : (fun θ ↦ ENNReal.ofReal ((u θ + K₁ + C) * p₁ θ + (v θ + K₂ + C) * p₂ θ)) =
        fun θ ↦ ENNReal.ofReal ((u θ + K₁ + C) * p₁ θ) +
          ENNReal.ofReal ((v θ + K₂ + C) * p₂ θ) := by
      ext θ
      exact ENNReal.ofReal_add (mul_nonneg (by linarith [hu_nn θ]) (hp₁_pos θ).le)
        (mul_nonneg (by linarith [hv_nn θ]) (hp₂_pos θ).le)
    have hmL : AEMeasurable (fun θ ↦ ENNReal.ofReal ((u θ + K₁ + C) * p₁ θ)) Q := by
      simpa only [Pi.mul_apply] using
        (((hu_meas.add_const K₁).add_const C).mul hp₁_meas).ennreal_ofReal
    rw [hsplit, lintegral_add_left' hmL]
    have h1 : ∫⁻ θ, ENNReal.ofReal ((u θ + K₁ + C) * p₁ θ) ∂Q =
        ENNReal.ofReal (1 / lam₁) * expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₁ lam₁) +
          ENNReal.ofReal (K₁ + C) := by
      simpa only [u, add_assoc] using lintegral_ofReal_linear_mul_density
        ((gibbsMeasure_absolutelyContinuous f ℓ Q z₁ lam₁) hQfin₁) hmeas₁ hp₁_meas
        (fun θ ↦ (hp₁_pos θ).le) hP₁_eq (one_div_nonneg.2 hlam₁.1.le) hKC₁_nn
    have h2 : ∫⁻ θ, ENNReal.ofReal ((v θ + K₂ + C) * p₂ θ) ∂Q =
        ENNReal.ofReal (1 / lam₂) * expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₂ lam₂) +
          ENNReal.ofReal (K₂ + C) := by
      simpa only [v, add_assoc] using lintegral_ofReal_linear_mul_density
        ((gibbsMeasure_absolutelyContinuous f ℓ Q z₂ lam₂) hQfin₂) hmeas₂ hp₂_meas
        (fun θ ↦ (hp₂_pos θ).le) hP₂_eq (one_div_nonneg.2 hlam₂.1.le) hKC₂_nn
    rw [h1, h2]
  have hRHS_eq :
      ∫⁻ θ, ENNReal.ofReal ((u θ + K₁ + C) * p₂ θ + (v θ + K₂ + C) * p₁ θ) ∂Q =
        (ENNReal.ofReal (1 / lam₁) * expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₂ lam₂) +
          ENNReal.ofReal (K₁ + C)) +
        (ENNReal.ofReal (1 / lam₂) * expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₁ lam₁) +
          ENNReal.ofReal (K₂ + C)) := by
    have hsplit : (fun θ ↦ ENNReal.ofReal ((u θ + K₁ + C) * p₂ θ + (v θ + K₂ + C) * p₁ θ)) =
        fun θ ↦ ENNReal.ofReal ((u θ + K₁ + C) * p₂ θ) +
          ENNReal.ofReal ((v θ + K₂ + C) * p₁ θ) := by
      ext θ
      exact ENNReal.ofReal_add (mul_nonneg (by linarith [hu_nn θ]) (hp₂_pos θ).le)
        (mul_nonneg (by linarith [hv_nn θ]) (hp₁_pos θ).le)
    have hmR : AEMeasurable (fun θ ↦ ENNReal.ofReal ((u θ + K₁ + C) * p₂ θ)) Q := by
      simpa only [Pi.mul_apply] using
        (((hu_meas.add_const K₁).add_const C).mul hp₂_meas).ennreal_ofReal
    rw [hsplit, lintegral_add_left' hmR]
    have h1 : ∫⁻ θ, ENNReal.ofReal ((u θ + K₁ + C) * p₂ θ) ∂Q =
        ENNReal.ofReal (1 / lam₁) * expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₂ lam₂) +
          ENNReal.ofReal (K₁ + C) := by
      simpa only [u, add_assoc] using lintegral_ofReal_linear_mul_density
        ((gibbsMeasure_absolutelyContinuous f ℓ Q z₂ lam₂) hQfin₁) hmeas₁ hp₂_meas
        (fun θ ↦ (hp₂_pos θ).le) hP₂_eq (one_div_nonneg.2 hlam₁.1.le) hKC₁_nn
    have h2 : ∫⁻ θ, ENNReal.ofReal ((v θ + K₂ + C) * p₁ θ) ∂Q =
        ENNReal.ofReal (1 / lam₂) * expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₁ lam₁) +
          ENNReal.ofReal (K₂ + C) := by
      simpa only [v, add_assoc] using lintegral_ofReal_linear_mul_density
        ((gibbsMeasure_absolutelyContinuous f ℓ Q z₁ lam₁) hQfin₂) hmeas₂ hp₁_meas
        (fun θ ↦ (hp₁_pos θ).le) hP₁_eq (one_div_nonneg.2 hlam₂.1.le) hKC₂_nn
    rw [h1, h2]
  rw [hLHS_eq, hRHS_eq] at hlint
  conv_lhs at hlint => rw [add_add_add_comm]
  conv_rhs at hlint => rw [add_add_add_comm]
  have hcancel :
      ENNReal.ofReal (1 / lam₁) * expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₁ lam₁) +
        ENNReal.ofReal (1 / lam₂) * expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₂ lam₂) ≤
      ENNReal.ofReal (1 / lam₁) * expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₂ lam₂) +
        ENNReal.ofReal (1 / lam₂) * expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₁ lam₁) :=
    (ENNReal.add_le_add_iff_right
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).1 hlint
  have hmul : ENNReal.ofReal lam₀ *
      (ENNReal.ofReal (1 / lam₁) * expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₁ lam₁) +
        ENNReal.ofReal (1 / lam₂) * expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₂ lam₂)) ≤
      ENNReal.ofReal lam₀ *
      (ENNReal.ofReal (1 / lam₁) * expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₂ lam₂) +
        ENNReal.ofReal (1 / lam₂) * expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₁ lam₁)) := by
    gcongr
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc] at hmul
  have hc₁ : ENNReal.ofReal lam₀ * ENNReal.ofReal (1 / lam₁) =
      (z₁.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_mul hlam₀_pos.le]
    have hEq : lam₀ * (1 / lam₁) = (z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) := by
      rw [hprop₁]
      field_simp [hn₁.ne', hn₀.ne', hlam₀_pos.ne']
    rw [hEq, ENNReal.ofReal_div_of_pos hn₀, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hc₂ : ENNReal.ofReal lam₀ * ENNReal.ofReal (1 / lam₂) =
      (z₂.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_mul hlam₀_pos.le]
    have hEq : lam₀ * (1 / lam₂) = (z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) := by
      rw [hprop₂]
      field_simp [hn₂.ne', hn₀.ne', hlam₀_pos.ne']
    rw [hEq, ENNReal.ofReal_div_of_pos hn₀, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rwa [hc₁, hc₂] at hmul

/-- Finite-prior specialization of Corollary 3, eliminating the
admissibility hypotheses $\lambda_1 \in \mathcal{K}_{Q, z_1}$ and
$\lambda_2 \in \mathcal{K}_{Q, z_2}$ whenever $Q$ is finite and $\lambda_0 > 0$. -/
theorem weighted_training_le_weighted_test_of_isFiniteMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q] {z₁ z₂ : List (X × Y)} (hz₁ : z₁ ≠ [])
    (hz₂ : z₂ ≠ []) (hQfin₁ : Q {θ | empiricalRisk f ℓ z₁ θ = ⊤} = 0)
    (hQfin₂ : Q {θ | empiricalRisk f ℓ z₂ θ = ⊤} = 0)
    (hmeas₁ : AEMeasurable (empiricalRisk f ℓ z₁) Q)
    (hmeas₂ : AEMeasurable (empiricalRisk f ℓ z₂) Q) {lam₀ lam₁ lam₂ : ℝ} (hlam₀ : 0 < lam₀)
    (hprop₁ : lam₁ = (((z₁ ++ z₂).length : ℝ) / (z₁.length : ℝ)) * lam₀)
    (hprop₂ : lam₂ = (((z₁ ++ z₂).length : ℝ) / (z₂.length : ℝ)) * lam₀) :
    (z₁.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) *
        expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₁ lam₁) +
      (z₂.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) *
        expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₂ lam₂) ≤
    (z₁.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) *
        expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₂ lam₂) +
      (z₂.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) *
        expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₁ lam₁) := by
  have hn₁ : 0 < (z₁.length : ℝ) := Nat.cast_pos.2 (List.length_pos_iff.2 hz₁)
  have hn₂ : 0 < (z₂.length : ℝ) := Nat.cast_pos.2 (List.length_pos_iff.2 hz₂)
  have hn₀ : 0 < ((z₁ ++ z₂).length : ℝ) := by
    rw [List.length_append, Nat.cast_add]
    positivity
  have hlam₁_pos : 0 < lam₁ := by rw [hprop₁]; positivity
  have hlam₂_pos : 0 < lam₂ := by rw [hprop₂]; positivity
  have hadm₁ : lam₁ ∈ admissibleRegSet f ℓ Q z₁ :=
    (mem_admissibleRegSet_and_expectedEmpiricalRisk_ne_top_of_isFiniteMeasure hQfin₁ hmeas₁
      hlam₁_pos).1
  have hadm₂ : lam₂ ∈ admissibleRegSet f ℓ Q z₂ :=
    (mem_admissibleRegSet_and_expectedEmpiricalRisk_ne_top_of_isFiniteMeasure hQfin₂ hmeas₂
      hlam₂_pos).1
  exact weighted_training_le_weighted_test hz₁ hz₂ hQfin₁ hQfin₂ hmeas₁ hmeas₂ hprop₁ hprop₂
    hadm₁ hadm₂

end SpecialCases

/-! ### Concrete Intended-Domain Non-Vacuity and Strict-Positivity Witness -/

section NonVacuityWitness

/-- Concrete binary equality-classification prediction function $f(\theta, x) = (\theta == x)$ on
$M = X = Y = \mathrm{Bool}$, depending non-trivially on both $\theta$ and $x$. -/
def eqClassifierPred (θ x : Bool) : Bool := (θ == x)

@[simp]
lemma eqClassifierPred_apply (θ x : Bool) : eqClassifierPred θ x = (θ == x) := rfl

/-- Concrete $0$-$1$ classification loss $\ell(y_1, y_2) = 0$ if $y_1 = y_2$ and $1$ otherwise,
valued in $[0, +\infty]$. -/
def zeroOneLoss (y₁ y₂ : Bool) : ℝ≥0∞ :=
  if y₁ = y₂ then 0 else 1

@[simp]
lemma zeroOneLoss_self (y : Bool) : zeroOneLoss y y = 0 := by
  simp [zeroOneLoss]

/-- Non-uniform unnormalized finite reference measure $Q = 2\,\delta_{\mathrm{true}} +
3\,\delta_{\mathrm{false}}$ on $\mathrm{Bool}$ (total mass $5$). -/
noncomputable def weightedBoolPrior : Measure Bool :=
  (2 : ℝ≥0∞) • Measure.dirac true + (3 : ℝ≥0∞) • Measure.dirac false

local instance instIsFiniteMeasureWeightedBoolPrior : IsFiniteMeasure weightedBoolPrior := by
  rw [isFiniteMeasure_iff, weightedBoolPrior]
  simp

local instance instNeZeroWeightedBoolPrior : NeZero weightedBoolPrior := by
  refine ⟨fun h ↦ ?_⟩
  have h1 : weightedBoolPrior Set.univ = 0 := by simp [h]
  simp [weightedBoolPrior] at h1

/-- **Intended-domain non-vacuity and strict-positivity witness**: on the binary equality
classification space $M = X = Y = \mathrm{Bool}$ with non-uniform unnormalized prior
$Q = 2\,\delta_{\mathrm{true}} + 3\,\delta_{\mathrm{false}}$ (total mass $5$), $0$-$1$ loss
$\ell : \mathrm{Bool} \to \mathrm{Bool} \to [0, +\infty]$, non-singleton constituent dataset
$z_1 = [(\mathrm{true}, \mathrm{true}), (\mathrm{false}, \mathrm{false})]$ ($n_1 = 2$) and
$z_2 = [(\mathrm{true}, \mathrm{false})]$ ($n_2 = 1$, $n_0 = 3$), and proportional regularization
$\lambda_0 = 1$, $\lambda_1 = 3/2$, $\lambda_2 = 3$, all hypotheses of Theorems 1–5 and
Corollaries 1–3 hold jointly, and the sensitivity, Jeffreys divergence, and weighted
test-minus-training error gap are all strictly positive. -/
theorem exists_validation_strict_pos_witness :
    ∃ (f : Bool → Bool → Bool) (ℓ : Bool → Bool → ℝ≥0∞) (Q : Measure Bool)
      (z₁ z₂ : List (Bool × Bool)) (lam₀ lam₁ lam₂ : ℝ),
      IsFiniteMeasure Q ∧ NeZero Q ∧ (∀ y, ℓ y y = 0) ∧ (¬ ∀ x₁ x₂ θ, f θ x₁ = f θ x₂) ∧
      z₁ ≠ [] ∧ z₂ ≠ [] ∧
      lam₁ = (((z₁ ++ z₂).length : ℝ) / (z₁.length : ℝ)) * lam₀ ∧
      lam₂ = (((z₁ ++ z₂).length : ℝ) / (z₂.length : ℝ)) * lam₀ ∧
      lam₀ ∈ admissibleRegSet f ℓ Q (z₁ ++ z₂) ∧
      lam₁ ∈ admissibleRegSet f ℓ Q z₁ ∧
      lam₂ ∈ admissibleRegSet f ℓ Q z₂ ∧
      (0 : EReal) < sensitivity f ℓ Q lam₁ z₁ (gibbsMeasure f ℓ Q z₂ lam₂) ∧
      (0 : ℝ≥0∞) < InformationTheory.jeffreysDiv
        (gibbsMeasure f ℓ Q z₁ lam₁) (gibbsMeasure f ℓ Q z₂ lam₂) ∧
      ((z₁.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) *
          expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₁ lam₁) +
        (z₂.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) *
          expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₂ lam₂) <
      (z₁.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) *
          expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q z₂ lam₂) +
        (z₂.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) *
          expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q z₁ lam₁)) := by
  let z₁ : List (Bool × Bool) := [(true, true), (false, false)]
  let z₂ : List (Bool × Bool) := [(true, false)]
  have hQfin : ∀ z : List (Bool × Bool),
      weightedBoolPrior {θ | empiricalRisk eqClassifierPred zeroOneLoss z θ = ⊤} = 0 := by
    intro z
    have hempty : {θ : Bool | empiricalRisk eqClassifierPred zeroOneLoss z θ = ⊤} = ∅ := by
      ext θ
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rcases z with _ | ⟨p, z⟩
      · simp [empiricalRisk_nil]
      · rw [empiricalRisk_def]
        refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (by simp))) ?_
        induction (p :: z) with
        | nil => simp
        | cons q w ih =>
          simp only [List.map_cons, List.sum_cons]
          refine ENNReal.add_ne_top.2 ⟨?_, ih⟩
          unfold zeroOneLoss
          split_ifs <;> simp
    rw [hempty, measure_empty]
  have hadm₀ : (1 : ℝ) ∈ admissibleRegSet eqClassifierPred zeroOneLoss weightedBoolPrior
      (z₁ ++ z₂) :=
    (mem_admissibleRegSet_and_expectedEmpiricalRisk_ne_top_of_isFiniteMeasure (hQfin _)
      (measurable_of_finite _).aemeasurable zero_lt_one).1
  have hadm₁ : (3 / 2 : ℝ) ∈ admissibleRegSet eqClassifierPred zeroOneLoss weightedBoolPrior z₁ :=
    (mem_admissibleRegSet_and_expectedEmpiricalRisk_ne_top_of_isFiniteMeasure (hQfin _)
      (measurable_of_finite _).aemeasurable (by norm_num : (0 : ℝ) < 3 / 2)).1
  have hadm₂ : (3 : ℝ) ∈ admissibleRegSet eqClassifierPred zeroOneLoss weightedBoolPrior z₂ :=
    (mem_admissibleRegSet_and_expectedEmpiricalRisk_ne_top_of_isFiniteMeasure (hQfin _)
      (measurable_of_finite _).aemeasurable (by norm_num : (0 : ℝ) < 3)).1
  have hL₁_t : empiricalRisk eqClassifierPred zeroOneLoss z₁ true = 0 := by
    simp [z₁, empiricalRisk_def]
  have hL₁_f : empiricalRisk eqClassifierPred zeroOneLoss z₁ false = 1 := by
    simp only [z₁, empiricalRisk_def, zeroOneLoss, eqClassifierPred_apply]
    norm_num
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  have hL₂_t : empiricalRisk eqClassifierPred zeroOneLoss z₂ true = 1 := by
    simp [z₂, zeroOneLoss]
  have hL₂_f : empiricalRisk eqClassifierPred zeroOneLoss z₂ false = 0 := by
    simp [z₂, zeroOneLoss]
  have hint_Q : ∀ g : Bool → ℝ, ∫ θ, g θ ∂weightedBoolPrior = 2 * g true + 3 * g false := fun g ↦ by
    rw [weightedBoolPrior, integral_add_measure
        (Integrable.of_finite.smul_measure (by simp))
        (Integrable.of_finite.smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [smul_eq_mul]
  have hZ₁ : ∫ θ, Real.exp (-((1 / (3 / 2 : ℝ)) *
      empiricalRiskReal eqClassifierPred zeroOneLoss z₁ θ)) ∂weightedBoolPrior =
      2 + 3 * Real.exp (-(2 / 3)) := by
    rw [hint_Q, empiricalRiskReal_def, empiricalRiskReal_def, hL₁_t, hL₁_f]
    norm_num
  have hZ₂ : ∫ θ, Real.exp (-((1 / (3 : ℝ)) *
      empiricalRiskReal eqClassifierPred zeroOneLoss z₂ θ)) ∂weightedBoolPrior =
      2 * Real.exp (-(1 / 3)) + 3 := by
    rw [hint_Q, empiricalRiskReal_def, empiricalRiskReal_def, hL₂_t, hL₂_f]
    norm_num
  have hR_eval : ∀ (z_tr z_te : List (Bool × Bool)) (lam : ℝ),
      lam ∈ admissibleRegSet eqClassifierPred zeroOneLoss weightedBoolPrior z_tr →
      expectedEmpiricalRisk eqClassifierPred zeroOneLoss z_te
        (gibbsMeasure eqClassifierPred zeroOneLoss weightedBoolPrior z_tr lam) =
        ENNReal.ofReal (∫ θ, empiricalRiskReal eqClassifierPred zeroOneLoss z_te θ
          ∂MeasureTheory.gibbsMeasure weightedBoolPrior (1 / lam)
            (empiricalRiskReal eqClassifierPred zeroOneLoss z_tr)) := by
    intro z_tr z_te lam hadm
    have hac := gibbsMeasure_absolutelyContinuous eqClassifierPred zeroOneLoss weightedBoolPrior
      z_tr lam
    have hPfin : gibbsMeasure eqClassifierPred zeroOneLoss weightedBoolPrior z_tr lam
        {θ | empiricalRisk eqClassifierPred zeroOneLoss z_te θ = ⊤} = 0 := hac (hQfin z_te)
    have hPmeas : AEMeasurable (empiricalRisk eqClassifierPred zeroOneLoss z_te)
        (gibbsMeasure eqClassifierPred zeroOneLoss weightedBoolPrior z_tr lam) :=
      (measurable_of_finite _).aemeasurable
    have hRne : expectedEmpiricalRisk eqClassifierPred zeroOneLoss z_te
        (gibbsMeasure eqClassifierPred zeroOneLoss weightedBoolPrior z_tr lam) ≠ ⊤ := by
      have : IsProbabilityMeasure
          (gibbsMeasure eqClassifierPred zeroOneLoss weightedBoolPrior z_tr lam) :=
        isProbabilityMeasure_gibbsMeasure (hQfin z_tr) (measurable_of_finite _).aemeasurable hadm
      exact (integrable_empiricalRiskReal_iff hPfin hPmeas).1 Integrable.of_finite
    rw [← ENNReal.ofReal_toReal hRne, ← integral_empiricalRiskReal_eq_toReal hPfin hPmeas,
      gibbsMeasure_eq_paperLib_gibbsMeasure (hQfin z_tr) (measurable_of_finite _).aemeasurable
        hadm]
  have hR₁₁ : expectedEmpiricalRisk eqClassifierPred zeroOneLoss z₁
      (gibbsMeasure eqClassifierPred zeroOneLoss weightedBoolPrior z₁ (3 / 2)) =
      ENNReal.ofReal (3 * Real.exp (-(2 / 3)) / (2 + 3 * Real.exp (-(2 / 3)))) := by
    rw [hR_eval z₁ z₁ (3 / 2) hadm₁, MeasureTheory.integral_gibbsMeasure,
      MeasureTheory.gibbsPartition_def, hZ₁, hint_Q]
    simp_rw [empiricalRiskReal_def, hL₁_t, hL₁_f]
    congr 1
    norm_num [smul_eq_mul]
    ring
  have hR₁₂ : expectedEmpiricalRisk eqClassifierPred zeroOneLoss z₁
      (gibbsMeasure eqClassifierPred zeroOneLoss weightedBoolPrior z₂ 3) =
      ENNReal.ofReal (3 / (2 * Real.exp (-(1 / 3)) + 3)) := by
    rw [hR_eval z₂ z₁ 3 hadm₂, MeasureTheory.integral_gibbsMeasure,
      MeasureTheory.gibbsPartition_def, hZ₂, hint_Q]
    simp_rw [empiricalRiskReal_def, hL₁_t, hL₁_f, hL₂_t, hL₂_f]
    congr 1
    norm_num [smul_eq_mul]
    ring
  have hR₂₂ : expectedEmpiricalRisk eqClassifierPred zeroOneLoss z₂
      (gibbsMeasure eqClassifierPred zeroOneLoss weightedBoolPrior z₂ 3) =
      ENNReal.ofReal (2 * Real.exp (-(1 / 3)) / (2 * Real.exp (-(1 / 3)) + 3)) := by
    rw [hR_eval z₂ z₂ 3 hadm₂, MeasureTheory.integral_gibbsMeasure,
      MeasureTheory.gibbsPartition_def, hZ₂, hint_Q]
    simp_rw [empiricalRiskReal_def, hL₂_t, hL₂_f]
    congr 1
    norm_num [smul_eq_mul]
    ring
  have hR₂₁ : expectedEmpiricalRisk eqClassifierPred zeroOneLoss z₂
      (gibbsMeasure eqClassifierPred zeroOneLoss weightedBoolPrior z₁ (3 / 2)) =
      ENNReal.ofReal (2 / (2 + 3 * Real.exp (-(2 / 3)))) := by
    rw [hR_eval z₁ z₂ (3 / 2) hadm₁, MeasureTheory.integral_gibbsMeasure,
      MeasureTheory.gibbsPartition_def, hZ₁, hint_Q]
    simp_rw [empiricalRiskReal_def, hL₁_t, hL₁_f, hL₂_t, hL₂_f]
    congr 1
    norm_num [smul_eq_mul]
    ring
  have hexp₁ : Real.exp (-(2 / 3)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hexp₂ : Real.exp (-(1 / 3)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hden₁_pos : 0 < 2 + 3 * Real.exp (-(2 / 3)) := by positivity
  have hden₂_pos : 0 < 2 * Real.exp (-(1 / 3)) + 3 := by positivity
  have hR₁₁_lt_R₁₂ : 3 * Real.exp (-(2 / 3)) / (2 + 3 * Real.exp (-(2 / 3))) <
      3 / (2 * Real.exp (-(1 / 3)) + 3) := by
    rw [div_lt_div_iff₀ hden₁_pos hden₂_pos]
    nlinarith [Real.exp_pos (-(2 / 3)), Real.exp_pos (-(1 / 3))]
  have hR₂₂_lt_R₂₁ : 2 * Real.exp (-(1 / 3)) / (2 * Real.exp (-(1 / 3)) + 3) <
      2 / (2 + 3 * Real.exp (-(2 / 3))) := by
    rw [div_lt_div_iff₀ hden₂_pos hden₁_pos]
    nlinarith [Real.exp_pos (-(2 / 3)), Real.exp_pos (-(1 / 3))]
  have hP₁_ne_P₂ : gibbsMeasure eqClassifierPred zeroOneLoss weightedBoolPrior z₁ (3 / 2) ≠
      gibbsMeasure eqClassifierPred zeroOneLoss weightedBoolPrior z₂ 3 := by
    intro heq
    have h1 := congrArg (expectedEmpiricalRisk eqClassifierPred zeroOneLoss z₁) heq
    rw [hR₁₁, hR₁₂] at h1
    have h2 : 3 * Real.exp (-(2 / 3)) / (2 + 3 * Real.exp (-(2 / 3))) =
        3 / (2 * Real.exp (-(1 / 3)) + 3) := by
      have := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at this
    exact hR₁₁_lt_R₁₂.ne h2
  have hnotconst : ¬ ∀ x₁ x₂ θ, eqClassifierPred θ x₁ = eqClassifierPred θ x₂ := by
    intro h
    have := h true false true
    simp at this
  refine ⟨eqClassifierPred, zeroOneLoss, weightedBoolPrior, z₁, z₂, 1, 3 / 2, 3,
    inferInstance, inferInstance, zeroOneLoss_self, hnotconst,
    by simp [z₁], by simp [z₂], by norm_num [z₁, z₂], by norm_num [z₁, z₂],
    hadm₀, hadm₁, hadm₂, ?_, ?_, ?_⟩
  · rw [sensitivity_of_mem hadm₁, hR₁₂, hR₁₁,
      EReal.coe_ennreal_ofReal, max_eq_left (by positivity),
      EReal.coe_ennreal_ofReal, max_eq_left (by positivity),
      ← EReal.coe_sub, EReal.coe_pos]
    linarith
  · have : IsProbabilityMeasure
        (gibbsMeasure eqClassifierPred zeroOneLoss weightedBoolPrior z₁ (3 / 2)) :=
      isProbabilityMeasure_gibbsMeasure (hQfin z₁) (measurable_of_finite _).aemeasurable hadm₁
    have : IsProbabilityMeasure
        (gibbsMeasure eqClassifierPred zeroOneLoss weightedBoolPrior z₂ 3) :=
      isProbabilityMeasure_gibbsMeasure (hQfin z₂) (measurable_of_finite _).aemeasurable hadm₂
    exact pos_iff_ne_zero.2 fun h0 ↦
      hP₁_ne_P₂ (InformationTheory.jeffreysDiv_eq_zero_iff.1 h0)
  · have hw₁ : (z₁.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) = ENNReal.ofReal (2 / 3) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp [z₁, z₂]
    have hw₂ : (z₂.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp [z₁, z₂]
    rw [hw₁, hw₂, hR₁₁, hR₁₂, hR₂₂, hR₂₁,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)

end NonVacuityWitness

end Papers.arxiv_2306_12380
