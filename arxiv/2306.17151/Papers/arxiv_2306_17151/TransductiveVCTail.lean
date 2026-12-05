module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17151.TransductiveVCProjection

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.MeasureTheory.Measure.Tilted
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Convex

/-!
# Two-Point Localized KL Identities and Coordinate-Swap Union Tails

This module establishes the two-point comparison posterior identities, localized relative-entropy
bound, and equivariant coordinate-swap union tail inequality used in the proof of Proposition 4
of *"Local Risk Bounds for Statistical Aggregation"*
(`arXiv:2306.17151v1`) under standard Lean axioms without requiring $\mathcal{F}$ to be countable:

1. **Two-point comparison posterior identities and localized KL bound**:
   `empiricalRisk_twoPoint_add_variance_eq`, `empiricalRisk_twoPoint_add_variance_eq_bool`,
   `boolRisk₁`, `boolRisk₂`, `boolNormSq₁`, `boolNormSq₂`, `projLocalizedPrior`, and
   `toReal_klDiv_twoPoint_localized_le` on `projBin`/`projBoolPrior`.
2. **Equivariant coordinate-swap union tail and MGF criterion**:
   `swap_mgf_le_one_of_sq_le`, `prob_exists_mem_swap_equivariant_gt_le`, and
   `prob_exists_mem_swap_gt_le`.

## Main declarations

- `Papers.arxiv_2306_17151.empiricalRisk_twoPoint_add_variance_eq`,
  `Papers.arxiv_2306_17151.empiricalRisk_twoPoint_add_variance_eq_bool`,
  `Papers.arxiv_2306_17151.boolRisk₁`,
  `Papers.arxiv_2306_17151.boolRisk₂`,
  `Papers.arxiv_2306_17151.boolNormSq₁`,
  `Papers.arxiv_2306_17151.boolNormSq₂`,
  `Papers.arxiv_2306_17151.projLocalizedPrior`,
  `Papers.arxiv_2306_17151.toReal_klDiv_twoPoint_localized_le`.
- `Papers.arxiv_2306_17151.swap_mgf_le_one_of_sq_le`,
  `Papers.arxiv_2306_17151.prob_exists_mem_swap_equivariant_gt_le`,
  `Papers.arxiv_2306_17151.prob_exists_mem_swap_gt_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Section 3.4 (`\label{sec:transductive}`, lines 1050–1067) and Appendix A.7 (lines 2902–2952),
  supporting Proposition 4.

## Formalization Notes

None for the algebraic two-point identity, localized KL bound, or swap-MGF union tail in this
module.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

/-! ### 1. Two-Point Comparison Posterior Risk-Variance and Localized KL Bounds -/

section TwoPointLocalized

private lemma smul_nnreal_dirac_eq_coe {α : Type*} [MeasurableSpace α] (c : ℝ≥0) (a : α) :
    (c • Measure.dirac a) = ((c : ℝ≥0∞) • Measure.dirac a) := rfl

private lemma integral_twoPoint_rep {𝒳 : Type*} {ℱ : Set (𝒳 → ℝ)} (θ₁ θ₂ : ↥ℱ) (g : ↥ℱ → ℝ) :
    let _ : MeasurableSpace ↥ℱ := ⊤
    let γ : Measure ↥ℱ := (1 / 2 : ℝ≥0) • Measure.dirac θ₁ + (1 / 2 : ℝ≥0) • Measure.dirac θ₂
    ∫ θ, g θ ∂γ = (1 / 2 : ℝ) * g θ₁ + (1 / 2 : ℝ) * g θ₂ := by
  dsimp only
  let _ : MeasurableSpace ↥ℱ := ⊤
  have h1 : Integrable g ((1 / 2 : ℝ≥0) • Measure.dirac θ₁) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have h2 : Integrable g ((1 / 2 : ℝ≥0) • Measure.dirac θ₂) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [integral_add_measure h1 h2, smul_nnreal_dirac_eq_coe, smul_nnreal_dirac_eq_coe,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [smul_eq_mul]

private lemma integral_twoPoint_bool {n : ℕ} (v₁ v₂ : Fin (2 * n) → Bool)
    (g : (Fin (2 * n) → Bool) → ℝ) :
    let γ : Measure (Fin (2 * n) → Bool) :=
      (1 / 2 : ℝ≥0) • Measure.dirac v₁ + (1 / 2 : ℝ≥0) • Measure.dirac v₂
    ∫ v, g v ∂γ = (1 / 2 : ℝ) * g v₁ + (1 / 2 : ℝ) * g v₂ := by
  dsimp only
  have h1 : Integrable g ((1 / 2 : ℝ≥0) • Measure.dirac v₁) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have h2 : Integrable g ((1 / 2 : ℝ≥0) • Measure.dirac v₂) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [integral_add_measure h1 h2, smul_nnreal_dirac_eq_coe, smul_nnreal_dirac_eq_coe,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [smul_eq_mul]

private lemma isProbabilityMeasure_twoPoint_bool {n : ℕ} (v₁ v₂ : Fin (2 * n) → Bool) :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0) • Measure.dirac v₁ + (1 / 2 : ℝ≥0) • Measure.dirac v₂) := by
  refine ⟨?_⟩
  rw [smul_nnreal_dirac_eq_coe, smul_nnreal_dirac_eq_coe]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add]
  norm_cast
  norm_num

/-- **Two-point risk–variance midpoint identity**: for the symmetric two-point posterior
$\gamma = \frac{1}{2}\delta_{\theta_1} + \frac{1}{2}\delta_{\theta_2}$ on `(↥ℱ, ⊤)`,
$R_n(f_\gamma) + \frac{3}{4}V_n(\gamma) = \frac{1}{2}(R_n(\theta_1) + R_n(\theta_2)) -
\frac{1}{16}\|f_{\theta_1} - f_{\theta_2}\|_n^2$. -/
theorem empiricalRisk_twoPoint_add_variance_eq {𝒳 : Type*} {n : ℕ} (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) {ℱ : Set (𝒳 → ℝ)} (θ₁ θ₂ : ↥ℱ) :
    let _ : MeasurableSpace ↥ℱ := ⊤
    let γ : Measure ↥ℱ := (1 / 2 : ℝ≥0) • Measure.dirac θ₁ + (1 / 2 : ℝ≥0) • Measure.dirac θ₂
    let f_rep : ↥ℱ → 𝒳 → ℝ := fun θ x ↦ θ.1 x
    empiricalRisk X Y (mixturePredictor f_rep γ) + (3 / 4 : ℝ) * empiricalVariance X f_rep γ =
      (1 / 2 : ℝ) * (empiricalRisk X Y (f_rep θ₁) + empiricalRisk X Y (f_rep θ₂)) -
        (1 / 16 : ℝ) * empiricalNormSq X (fun x ↦ f_rep θ₁ x - f_rep θ₂ x) := by
  dsimp only
  let _ : MeasurableSpace ↥ℱ := ⊤
  set γ : Measure ↥ℱ := (1 / 2 : ℝ≥0) • Measure.dirac θ₁ + (1 / 2 : ℝ≥0) • Measure.dirac θ₂
  set f_rep : ↥ℱ → 𝒳 → ℝ := fun θ x ↦ θ.1 x
  have hmix (x : 𝒳) : mixturePredictor f_rep γ x = (1 / 2 : ℝ) * (θ₁.1 x + θ₂.1 x) := by
    rw [mixturePredictor_apply, integral_twoPoint_rep θ₁ θ₂ (fun θ ↦ θ.1 x)]
    ring
  have hvar :
      empiricalVariance X f_rep γ =
        (1 / 4 : ℝ) * empiricalNormSq X (fun x ↦ f_rep θ₁ x - f_rep θ₂ x) := by
    rw [empiricalVariance_def, integral_twoPoint_rep θ₁ θ₂]
    simp_rw [empiricalNormSq_def, hmix]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f_rep]
    ring
  rw [hvar, empiricalRisk_def, empiricalRisk_def, empiricalRisk_def, empiricalNormSq_def]
  simp_rw [hmix]
  simp only [← mul_div_assoc, ← add_div, ← sub_div]
  congr 1
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [f_rep]
  ring

/-- **Boolean-projection two-point risk–variance midpoint identity**: for the symmetric
two-point posterior $\gamma = \frac{1}{2}\delta_{v_1} + \frac{1}{2}\delta_{v_2}$ on
`Fin (2 * n) → Bool` and any predictor map `f : (Fin (2 * n) → Bool) → 𝒳 → ℝ`,
$R_n(f_\gamma) + \frac{3}{4}V_n(\gamma) = \frac{1}{2}(R_n(f_{v_1}) + R_n(f_{v_2})) -
\frac{1}{16}\|f_{v_1} - f_{v_2}\|_n^2$. -/
theorem empiricalRisk_twoPoint_add_variance_eq_bool {𝒳 : Type*} {n : ℕ} (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : (Fin (2 * n) → Bool) → 𝒳 → ℝ) (v₁ v₂ : Fin (2 * n) → Bool) :
    let γ : Measure (Fin (2 * n) → Bool) :=
      (1 / 2 : ℝ≥0) • Measure.dirac v₁ + (1 / 2 : ℝ≥0) • Measure.dirac v₂
    empiricalRisk X Y (mixturePredictor f γ) + (3 / 4 : ℝ) * empiricalVariance X f γ =
      (1 / 2 : ℝ) * (empiricalRisk X Y (f v₁) + empiricalRisk X Y (f v₂)) -
        (1 / 16 : ℝ) * empiricalNormSq X (fun x ↦ f v₁ x - f v₂ x) := by
  dsimp only
  set γ : Measure (Fin (2 * n) → Bool) :=
    (1 / 2 : ℝ≥0) • Measure.dirac v₁ + (1 / 2 : ℝ≥0) • Measure.dirac v₂
  have hmix (x : 𝒳) : mixturePredictor f γ x = (1 / 2 : ℝ) * (f v₁ x + f v₂ x) := by
    rw [mixturePredictor_apply, integral_twoPoint_bool v₁ v₂ (fun v ↦ f v x)]
    ring
  have hvar :
      empiricalVariance X f γ =
        (1 / 4 : ℝ) * empiricalNormSq X (fun x ↦ f v₁ x - f v₂ x) := by
    rw [empiricalVariance_def, integral_twoPoint_bool v₁ v₂]
    simp_rw [empiricalNormSq_def, hmix]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hvar, empiricalRisk_def, empiricalRisk_def, empiricalRisk_def, empiricalNormSq_def]
  simp_rw [hmix]
  simp only [← mul_div_assoc, ← add_div, ← sub_div]
  congr 1
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- First-half empirical risk of `boolVecToReal v` against label vector `Y₁`. -/
noncomputable def boolRisk₁ {n : ℕ} (v : Fin (2 * n) → Bool) (Y₁ : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (boolVecToReal v ⟨i.1, by omega⟩ - Y₁ i) ^ 2) / (n : ℝ)

/-- Defining formula for `boolRisk₁`. -/
theorem boolRisk₁_def {n : ℕ} (v : Fin (2 * n) → Bool) (Y₁ : Fin n → ℝ) :
    boolRisk₁ v Y₁ = (∑ i : Fin n, (boolVecToReal v ⟨i.1, by omega⟩ - Y₁ i) ^ 2) / (n : ℝ) :=
  by rfl

/-- Second-half empirical risk of `boolVecToReal v` against label vector `Y₂`. -/
noncomputable def boolRisk₂ {n : ℕ} (v : Fin (2 * n) → Bool) (Y₂ : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (boolVecToReal v ⟨n + i.1, by omega⟩ - Y₂ i) ^ 2) / (n : ℝ)

/-- Defining formula for `boolRisk₂`. -/
theorem boolRisk₂_def {n : ℕ} (v : Fin (2 * n) → Bool) (Y₂ : Fin n → ℝ) :
    boolRisk₂ v Y₂ = (∑ i : Fin n, (boolVecToReal v ⟨n + i.1, by omega⟩ - Y₂ i) ^ 2) / (n : ℝ) :=
  by rfl

/-- First-half squared empirical norm of `boolVecToReal u - boolVecToReal v`. -/
noncomputable def boolNormSq₁ {n : ℕ} (u v : Fin (2 * n) → Bool) : ℝ :=
  (∑ i : Fin n, (boolVecToReal u ⟨i.1, by omega⟩ - boolVecToReal v ⟨i.1, by omega⟩) ^ 2) /
    (n : ℝ)

/-- Defining formula for `boolNormSq₁`. -/
theorem boolNormSq₁_def {n : ℕ} (u v : Fin (2 * n) → Bool) :
    boolNormSq₁ u v =
      (∑ i : Fin n, (boolVecToReal u ⟨i.1, by omega⟩ - boolVecToReal v ⟨i.1, by omega⟩) ^ 2) /
        (n : ℝ) :=
  by rfl

/-- Second-half squared empirical norm of `boolVecToReal u - boolVecToReal v`. -/
noncomputable def boolNormSq₂ {n : ℕ} (u v : Fin (2 * n) → Bool) : ℝ :=
  (∑ i : Fin n, (boolVecToReal u ⟨n + i.1, by omega⟩ - boolVecToReal v ⟨n + i.1, by omega⟩) ^ 2) /
    (n : ℝ)

/-- Defining formula for `boolNormSq₂`. -/
theorem boolNormSq₂_def {n : ℕ} (u v : Fin (2 * n) → Bool) :
    boolNormSq₂ u v =
      (∑ i : Fin n, (boolVecToReal u ⟨n + i.1, by omega⟩ - boolVecToReal v ⟨n +
        i.1, by omega⟩) ^ 2) /
        (n : ℝ) :=
  by rfl

/-- Evaluation of `projPredictor` on first-half empirical risk equals `boolRisk₁` on `projBin`. -/
theorem empiricalRisk_projPredictor_fst_eq {𝒳 : Type*} {n : ℕ} {ℱ : Set (𝒳 → ℝ)}
    {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)} {v : Fin (2 * n) → Bool}
    (hv : v ∈ projBin ℱ (splitCovariates p)) :
    empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2)
        (projPredictor (splitCovariates p) v) =
      boolRisk₁ v (fun i ↦ (p.1 i).2) := by
  simp only [empiricalRisk_def, boolRisk₁_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [projPredictor_fst_apply hv i]

/-- Evaluation of `projPredictor` on second-half empirical risk equals `boolRisk₂` on `projBin`. -/
theorem empiricalRisk_projPredictor_snd_eq {𝒳 : Type*} {n : ℕ} {ℱ : Set (𝒳 → ℝ)}
    {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)} {v : Fin (2 * n) → Bool}
    (hv : v ∈ projBin ℱ (splitCovariates p)) :
    empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)
        (projPredictor (splitCovariates p) v) =
      boolRisk₂ v (fun i ↦ (p.2 i).2) := by
  simp only [empiricalRisk_def, boolRisk₂_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [projPredictor_snd_apply hv i]

/-- Evaluation of `projPredictor` differences on first-half empirical norm equals `boolNormSq₁`. -/
theorem empiricalNormSq_projPredictor_fst_eq {𝒳 : Type*} {n : ℕ} {ℱ : Set (𝒳 → ℝ)}
    {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)} {u v : Fin (2 * n) → Bool}
    (hu : u ∈ projBin ℱ (splitCovariates p)) (hv : v ∈ projBin ℱ (splitCovariates p)) :
    empiricalNormSq (fun i ↦ (p.1 i).1)
        (fun x ↦ projPredictor (splitCovariates p) u x - projPredictor (splitCovariates p) v x) =
      boolNormSq₁ u v := by
  simp only [empiricalNormSq_def, boolNormSq₁_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [projPredictor_fst_apply hu i, projPredictor_fst_apply hv i]

/-- Evaluation of `projPredictor` differences on second-half empirical norm equals `boolNormSq₂`. -/
theorem empiricalNormSq_projPredictor_snd_eq {𝒳 : Type*} {n : ℕ} {ℱ : Set (𝒳 → ℝ)}
    {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)} {u v : Fin (2 * n) → Bool}
    (hu : u ∈ projBin ℱ (splitCovariates p)) (hv : v ∈ projBin ℱ (splitCovariates p)) :
    empiricalNormSq (fun i ↦ (p.2 i).1)
        (fun x ↦ projPredictor (splitCovariates p) u x - projPredictor (splitCovariates p) v x) =
      boolNormSq₂ u v := by
  simp only [empiricalNormSq_def, boolNormSq₂_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [projPredictor_snd_apply hu i, projPredictor_snd_apply hv i]

/-- The **transductive localized projection prior** on `Fin (2 * n) → Bool`:
exponential tilt of `projBoolPrior ℱ (splitCovariates p)` by
$-\frac{\beta}{6}(R_1(v) + R_2(v))$. -/
noncomputable def projLocalizedPrior {𝒳 : Type*} {n : ℕ} (β : ℝ) (ℱ : Set (𝒳 → ℝ))
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) : Measure (Fin (2 * n) → Bool) :=
  transductiveLocalizedPrior β (fun _ ↦ projBoolPrior ℱ (splitCovariates p))
    (projPredictor (splitCovariates p)) p

/-- Defining formula for `projLocalizedPrior`. -/
theorem projLocalizedPrior_def {𝒳 : Type*} {n : ℕ} (β : ℝ) (ℱ : Set (𝒳 → ℝ))
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    projLocalizedPrior β ℱ p =
      transductiveLocalizedPrior β (fun _ ↦ projBoolPrior ℱ (splitCovariates p))
        (projPredictor (splitCovariates p)) p := by rfl

/-- `projLocalizedPrior β ℱ p` is a probability measure whenever `ℱ` is a nonempty binary class
and `0 ≤ β`. -/
theorem isProbabilityMeasure_projLocalizedPrior {𝒳 : Type*} {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    IsProbabilityMeasure (projLocalizedPrior β ℱ p) := by
  have := isProbabilityMeasure_projBoolPrior hℱ hℱ_ne (splitCovariates p)
  exact isProbabilityMeasure_transductiveLocalizedPrior hβ p fun _ ↦ measurable_of_countable _

/-- Almost everywhere under `projLocalizedPrior β ℱ p`, vectors lie in
`projBin ℱ (splitCovariates p)`. -/
theorem ae_mem_projLocalizedPrior {𝒳 : Type*} {n : ℕ} (β : ℝ) (ℱ : Set (𝒳 → ℝ))
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    ∀ᵐ v ∂(projLocalizedPrior β ℱ p), v ∈ projBin ℱ (splitCovariates p) := by
  rw [projLocalizedPrior_def, transductiveLocalizedPrior_def]
  exact (tilted_absolutelyContinuous (projBoolPrior ℱ (splitCovariates p)) _).ae_le
    (ae_mem_projBoolPrior ℱ (splitCovariates p))

private lemma measure_finsetSum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma integrable_finsetSum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) {g : α → ℝ} (hg : ∀ i ∈ s, Integrable g (ν i)) :
    Integrable g (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) {g : α → ℝ} (hg : ∀ i ∈ s, Integrable g (ν i)) :
    ∫ x, g x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, g x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable g (ν a) := hg a (Finset.mem_insert_self a s)
    have hs_int : Integrable g (∑ i ∈ s, ν i) :=
      integrable_finsetSum_measure s ν fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure ha_int hs_int,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma toReal_klDiv_dirac_localized_bool {𝒳 : Type*} {n : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty) {β : ℝ} (hβ : 0 ≤ β)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) {v₁ v : Fin (2 * n) → Bool}
    (hv : v ∈ projBin ℱ (splitCovariates p)) :
    let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
    let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
    let f_bool := projPredictor (splitCovariates p)
    let ν := projLocalizedPrior β ℱ p
    klDiv (Measure.dirac v) ν ≠ ⊤ ∧
      (klDiv (Measure.dirac v) ν).toReal =
        (β / 6 : ℝ) * (empiricalRisk X₁ Y₁ (f_bool v) + empiricalRisk X₂ Y₂ (f_bool v) -
            empiricalRisk X₁ Y₁ (f_bool v₁) - empiricalRisk X₂ Y₂ (f_bool v₁)) +
          Real.log (∑ u ∈ projBin ℱ (splitCovariates p),
            Real.exp (-(β / 6 : ℝ) * (empiricalRisk X₁ Y₁ (f_bool u) +
              empiricalRisk X₂ Y₂ (f_bool u) -
              empiricalRisk X₁ Y₁ (f_bool v₁) - empiricalRisk X₂ Y₂ (f_bool v₁)))) := by
  classical
  dsimp only
  set X₁ := fun i ↦ (p.1 i).1; set Y₁ := fun i ↦ (p.1 i).2
  set X₂ := fun i ↦ (p.2 i).1; set Y₂ := fun i ↦ (p.2 i).2
  set f_bool := projPredictor (splitCovariates p)
  set π_bool := projBoolPrior ℱ (splitCovariates p)
  set ν := projLocalizedPrior β ℱ p
  have hπ_prob : IsProbabilityMeasure π_bool :=
    isProbabilityMeasure_projBoolPrior hℱ hℱ_ne (splitCovariates p)
  set B_fin := projBin ℱ (splitCovariates p)
  set N : ℕ := B_fin.card
  have hN_pos : 0 < N := Finset.card_pos.mpr ⟨v, hv⟩
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hπ_sing : π_bool {v} = (N : ℝ≥0∞)⁻¹ := by
    rw [show π_bool = projBoolPrior ℱ (splitCovariates p) from rfl, projBoolPrior_def,
      smul_apply, measure_finsetSum_apply]
    have hsum1 : (∑ u ∈ B_fin, Measure.dirac u {v}) = 1 := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ hne
        rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp [hne.symm]
      · intro hnot; exact absurd hv hnot
    change ((N : ℝ≥0∞)⁻¹ • ∑ u ∈ B_fin, Measure.dirac u {v}) = _
    rw [hsum1, smul_eq_mul, mul_one]
  have hπ_sing_pos : 0 < π_bool {v} := by
    rw [hπ_sing]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top N)
  have h_ac : Measure.dirac v ≪ π_bool := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    by_cases hmem : v ∈ s
    · exfalso
      have hle : π_bool {v} ≤ π_bool s := measure_mono (Set.singleton_subset_iff.mpr hmem)
      rw [hs] at hle
      exact absurd hle (not_le_of_gt hπ_sing_pos)
    · simp [hmem]
  have h_llr_int : Integrable (llr (Measure.dirac v) π_bool) (Measure.dirac v) :=
    integrable_dirac eNorm_lt_top
  have hkl_π_ne : klDiv (Measure.dirac v) π_bool ≠ ⊤ := klDiv_ne_top h_ac h_llr_int
  have hkl_π_val : (klDiv (Measure.dirac v) π_bool).toReal = Real.log (N : ℝ) := by
    rw [toReal_klDiv h_ac h_llr_int, integral_dirac, probReal_univ, probReal_univ,
      add_sub_cancel_right, Measure.llr_eq_log_real_div_real_singleton _ _ v
        hπ_sing_pos.ne' (measure_ne_top π_bool _)]
    have hdir : (Measure.dirac v).real {v} = 1 := by simp [Measure.real]
    have hπr : π_bool.real {v} = (N : ℝ)⁻¹ := by simp [Measure.real, hπ_sing]
    rw [hdir, hπr, one_div, inv_inv]
  let pot : (Fin (2 * n) → Bool) → ℝ := fun u ↦
    (β / 6 : ℝ) * (empiricalRisk X₁ Y₁ (f_bool u) + empiricalRisk X₂ Y₂ (f_bool u))
  have hpot_meas : Measurable pot := measurable_of_countable pot
  have hpot_nn : ∀ u, 0 ≤ pot u := fun u ↦
    mul_nonneg (by positivity)
      (add_nonneg (empiricalRisk_nonneg _ _ _) (empiricalRisk_nonneg _ _ _))
  have h_tilt_eq : ν = π_bool.tilted (fun u ↦ -pot u) := by
    dsimp only [ν, pot]
    rw [projLocalizedPrior_def, transductiveLocalizedPrior_def]
    congr 1; ext u; ring
  have hkl_ν_ne : klDiv (Measure.dirac v) ν ≠ ⊤ := by
    rw [h_tilt_eq]
    exact klDiv_tilted_neg_ne_top_of_nonneg hpot_meas.aemeasurable hpot_nn
      (integrable_dirac eNorm_lt_top) hkl_π_ne
  refine ⟨hkl_ν_ne, ?_⟩
  have hkl_ν := toReal_klDiv_tilted_neg_of_nonneg (π := π_bool) (γ := Measure.dirac v)
    hpot_meas.aemeasurable hpot_nn (integrable_dirac eNorm_lt_top) hkl_π_ne
  rw [← h_tilt_eq, hkl_π_val, integral_dirac] at hkl_ν
  have h_int_π :
      ∫ u, Real.exp (-pot u) ∂π_bool = (N : ℝ)⁻¹ * ∑ u ∈ B_fin, Real.exp (-pot u) := by
    rw [show π_bool = projBoolPrior ℱ (splitCovariates p) from rfl, projBoolPrior_def]
    change ∫ u, Real.exp (-pot u) ∂((N : ℝ≥0∞)⁻¹ • ∑ u ∈ B_fin, Measure.dirac u) = _
    rw [integral_smul_measure,
      integral_finsetSum_measure _ _ fun _ _ ↦ integrable_dirac eNorm_lt_top]
    simp_rw [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  let S : ℝ := ∑ u ∈ B_fin, Real.exp (-pot u)
  have hS_pos : 0 < S :=
    Finset.sum_pos' (fun _ _ ↦ (Real.exp_pos _).le) ⟨v, hv, Real.exp_pos _⟩
  let c : ℝ := pot v₁
  let Z : ℝ := ∑ u ∈ B_fin, Real.exp (-(β / 6 : ℝ) *
    (empiricalRisk X₁ Y₁ (f_bool u) + empiricalRisk X₂ Y₂ (f_bool u) -
      empiricalRisk X₁ Y₁ (f_bool v₁) - empiricalRisk X₂ Y₂ (f_bool v₁)))
  have hZ_eq : Z = Real.exp c * S := by
    dsimp only [Z, S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    dsimp only [c, pot]
    ring
  have h_log_sum : Real.log (N : ℝ) + Real.log (∫ u, Real.exp (-pot u) ∂π_bool) =
      Real.log Z - c := by
    rw [h_int_π, Real.log_mul (inv_ne_zero hN_real.ne') hS_pos.ne', Real.log_inv]
    have hlogZ : Real.log Z = c + Real.log S := by
      rw [hZ_eq, Real.log_mul (Real.exp_pos _).ne' hS_pos.ne', Real.log_exp]
    linarith
  have h_pot_diff : pot v - c =
      (β / 6 : ℝ) * (empiricalRisk X₁ Y₁ (f_bool v) + empiricalRisk X₂ Y₂ (f_bool v) -
        empiricalRisk X₁ Y₁ (f_bool v₁) - empiricalRisk X₂ Y₂ (f_bool v₁)) := by
    dsimp only [pot, c]; ring
  rw [hkl_ν]
  linarith

/-- **Two-point localized KL bound**: for $\gamma = \frac{1}{2}\delta_{v_1} +
\frac{1}{2}\delta_{v_2}$ with $v_1, v_2 \in \mathrm{projBin}(p)$ and $\nu_p$
the transductive localized prior `projLocalizedPrior`,
$D_{\mathrm{KL}}(\gamma, \nu_p) \neq \top$ and
$D_{\mathrm{KL}}(\gamma, \nu_p) \le \frac{\beta}{12}\big(R_1(v_2) + R_2(v_2) -
R_1(v_1) - R_2(v_1)\big) + \log Z(v_1)$. -/
theorem toReal_klDiv_twoPoint_localized_le {𝒳 : Type*} {n : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty) {β : ℝ} (hβ : 0 ≤ β)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) {v₁ v₂ : Fin (2 * n) → Bool}
    (hv₁ : v₁ ∈ projBin ℱ (splitCovariates p))
    (hv₂ : v₂ ∈ projBin ℱ (splitCovariates p)) :
    let γ : Measure (Fin (2 * n) → Bool) :=
      (1 / 2 : ℝ≥0) • Measure.dirac v₁ + (1 / 2 : ℝ≥0) • Measure.dirac v₂
    let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
    let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
    let f_bool := projPredictor (splitCovariates p)
    let ν := projLocalizedPrior β ℱ p
    IsProbabilityMeasure γ ∧ klDiv γ ν ≠ ⊤ ∧
      (klDiv γ ν).toReal ≤
        (β / 12 : ℝ) * (empiricalRisk X₁ Y₁ (f_bool v₂) + empiricalRisk X₂ Y₂ (f_bool v₂) -
            empiricalRisk X₁ Y₁ (f_bool v₁) - empiricalRisk X₂ Y₂ (f_bool v₁)) +
          Real.log (∑ v ∈ projBin ℱ (splitCovariates p),
            Real.exp (-(β / 6 : ℝ) * (empiricalRisk X₁ Y₁ (f_bool v) +
              empiricalRisk X₂ Y₂ (f_bool v) -
              empiricalRisk X₁ Y₁ (f_bool v₁) - empiricalRisk X₂ Y₂ (f_bool v₁)))) := by
  dsimp only
  set γ : Measure (Fin (2 * n) → Bool) :=
    (1 / 2 : ℝ≥0) • Measure.dirac v₁ + (1 / 2 : ℝ≥0) • Measure.dirac v₂
  let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
  let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
  let f_bool := projPredictor (splitCovariates p)
  set ν := projLocalizedPrior β ℱ p
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_projLocalizedPrior hβ hℱ hℱ_ne p
  have hγ_prob : IsProbabilityMeasure γ := isProbabilityMeasure_twoPoint_bool v₁ v₂
  obtain ⟨hkl₁_ne, hkl₁_eq⟩ := toReal_klDiv_dirac_localized_bool hℱ hℱ_ne hβ p (v₁ := v₁) hv₁
  obtain ⟨hkl₂_ne, hkl₂_eq⟩ := toReal_klDiv_dirac_localized_bool hℱ hℱ_ne hβ p (v₁ := v₁) hv₂
  have hm₁ : Measure.dirac v₁ ∈ {μ : Measure (Fin (2 * n) → Bool) |
      IsFiniteMeasure μ ∧ klDiv μ ν ≠ ⊤} :=
    ⟨inferInstance, hkl₁_ne⟩
  have hm₂ : Measure.dirac v₂ ∈ {μ : Measure (Fin (2 * n) → Bool) |
      IsFiniteMeasure μ ∧ klDiv μ ν ≠ ⊤} :=
    ⟨inferInstance, hkl₂_ne⟩
  have hγ_mem : γ ∈ {μ : Measure (Fin (2 * n) → Bool) | IsFiniteMeasure μ ∧ klDiv μ ν ≠ ⊤} :=
    (TauCeti.convex_setOf_isFiniteMeasure_klDiv_ne_top (ρ := ν)) hm₁ hm₂
      (by norm_num) (by norm_num) (by norm_num)
  have hconv := (TauCeti.strictConvexOn_toReal_klDiv (α := Fin (2 * n) → Bool)
    (ρ := ν)).convexOn.2 hm₁ hm₂
    (by norm_num : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num)
  change (klDiv γ ν).toReal ≤
    ((1 / 2 : ℝ≥0) : ℝ) * (klDiv (Measure.dirac v₁) ν).toReal +
      ((1 / 2 : ℝ≥0) : ℝ) * (klDiv (Measure.dirac v₂) ν).toReal at hconv
  norm_num at hconv
  rw [hkl₁_eq, hkl₂_eq] at hconv
  refine ⟨hγ_prob, hγ_mem.2, ?_⟩
  linarith

end TwoPointLocalized

/-! ### 2. Coordinate-Swap Finite-Union Tail Bounds -/

section SwapUnionTail

/-- **Pointwise coordinate-swap MGF bound from local quadratic dominance**: if
$\frac{1}{2} c_1^2 (h(z_2) - h(z_1))^2 \le c_2 (\phi(z_1) + \phi(z_2))$ on both coordinates
at every index $i$, then
$\frac{1}{2^n} \sum_\varepsilon \exp\big(\sum_i (c_1 (h((\mathrm{swap}_i)_2) -
h((\mathrm{swap}_i)_1)) - c_2 (\phi((\mathrm{swap}_i)_1) + \phi((\mathrm{swap}_i)_2)))\big)
\le 1$. -/
theorem swap_mgf_le_one_of_sq_le {𝒵 : Type*} {n : ℕ} {c₁ c₂ : ℝ}
    {h φ : 𝒵 → ℝ} (p : (Fin n → 𝒵) × (Fin n → 𝒵))
    (hdom : ∀ i : Fin n,
      (1 / 2 : ℝ) * c₁ ^ 2 * (h (p.2 i) - h (p.1 i)) ^ 2 ≤ c₂ * (φ (p.1 i) + φ (p.2 i))) :
    (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
      Real.exp (∑ i : Fin n,
        (c₁ * (h ((coordSwap ε p).2 i) - h ((coordSwap ε p).1 i)) -
          c₂ * (φ ((coordSwap ε p).1 i) + φ ((coordSwap ε p).2 i)))) ≤ 1 := by
  let d (i : Fin n) : ℝ := c₁ * (h (p.2 i) - h (p.1 i))
  let pen : ℝ := ∑ i : Fin n, c₂ * (φ (p.1 i) + φ (p.2 i))
  have h_split (ε : Fin n → Bool) :
      Real.exp (∑ i : Fin n,
        (c₁ * (h ((coordSwap ε p).2 i) - h ((coordSwap ε p).1 i)) -
          c₂ * (φ ((coordSwap ε p).1 i) + φ ((coordSwap ε p).2 i)))) =
        Real.exp (-pen) * Real.exp (∑ i : Fin n, rademacherSign (ε i) * d i) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [pen, d]
    rw [Finset.sum_sub_distrib, neg_add_eq_sub]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases hc : ε i
      · simp [coordSwap_def, hc, rademacherSign_def]; ring
      · simp [coordSwap_def, hc, rademacherSign_def]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases hc : ε i
      · rw [coordSwap_fst, coordSwap_snd, hc]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · rw [coordSwap_fst, coordSwap_snd, hc]; simp only [↓reduceIte]
  simp_rw [h_split, ← Finset.mul_sum]
  rw [show (1 / 2 ^ n : ℝ) * (Real.exp (-pen) *
      ∑ ε : Fin n → Bool, Real.exp (∑ i : Fin n, rademacherSign (ε i) * d i)) =
      Real.exp (-pen) * ((1 / 2 ^ n : ℝ) *
        ∑ ε : Fin n → Bool, Real.exp (∑ i : Fin n, rademacherSign (ε i) * d i)) by ring]
  refine (mul_le_mul_of_nonneg_left (sum_exp_rademacherSign_le d) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_one_iff]
  have hsum : (1 / 2 : ℝ) * ∑ i : Fin n, (d i) ^ 2 ≤ pen := by
    dsimp only [pen, d]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdi : (1 / 2 : ℝ) * (c₁ * (h (p.2 i) - h (p.1 i))) ^ 2 =
        (1 / 2 : ℝ) * c₁ ^ 2 * (h (p.2 i) - h (p.1 i)) ^ 2 := by ring
    rw [hdi]
    exact hdom i
  linarith

/-- **Equivariant coordinate-swap union tail inequality**: if $H(p) \subseteq T$ is a
measurable family of finite candidate sets of cardinality at most $N_0 > 0$ equivariant under
an involutive action `act ε : T → T` ($u \in H(\mathrm{coordSwap}\;\varepsilon\;p) \leftrightarrow
\mathrm{act}\;\varepsilon\;u \in H(p)$) on a `coordSwap`-invariant almost-sure event $E$, and
$W_u(p)$ satisfies the equivariant coordinate-swap MGF bound
$\frac{1}{2^n}\sum_\varepsilon \exp(W_{\mathrm{act}\;\varepsilon\;u}(\mathrm{coordSwap}\;
\varepsilon\;p)) \le 1$, then with $\mu$-probability at least $1 - \eta$, simultaneously for all
$u \in H(p)$, $W_u(p) \le \log(N_0 / \eta)$. -/
theorem prob_exists_mem_swap_equivariant_gt_le {Ω 𝒳 T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Countable T] {n : ℕ} {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {μ : Measure Ω} {Z : Fin (2 * n) → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {E : Set ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ))} (hE_meas : MeasurableSet E)
    (hE_swap : ∀ ε p, coordSwap ε p ∈ E ↔ p ∈ E)
    (hE_ae : ∀ᵐ ω ∂μ, splitSampleZ Z ω ∈ E)
    (H : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Finset T)
    (act : (Fin n → Bool) → T → T)
    (hact_invol : ∀ ε u, act ε (act ε u) = u)
    (hH_swap : ∀ ε p u, u ∈ H (coordSwap ε p) ↔ act ε u ∈ H p)
    (hH_meas : ∀ u : T, MeasurableSet {p | u ∈ H p})
    {N₀ : ℝ} (hN₀ : 0 < N₀) (hH_card : ∀ p ∈ E, ((H p).card : ℝ) ≤ N₀)
    {W : T → ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ}
    (hW_meas : ∀ u : T, Measurable (W u))
    (hW_mgf : ∀ p ∈ E, ∀ u ∈ H p, (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
      Real.exp (W (act ε u) (coordSwap ε p)) ≤ 1)
    {η : ℝ} (hη0 : 0 < η) :
    μ {ω | ∀ u ∈ H (splitSampleZ Z ω), W u (splitSampleZ Z ω) ≤ Real.log (N₀ / η)}ᶜ ≤
      ENNReal.ofReal η := by
  classical
  let μn : Measure (Fin n → 𝒳 × ℝ) := Measure.pi fun _ : Fin n ↦ P
  have hsplit := hasLaw_splitSampleZ hZ_indep hZ_law
  let g : T → ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ≥0∞ := fun u p ↦
    if p ∈ E ∧ u ∈ H p then ENNReal.ofReal (Real.exp (W u p)) else 0
  have hg_meas (u : T) : Measurable (g u) :=
    Measurable.ite (hE_meas.inter (hH_meas u))
      (ENNReal.measurable_ofReal.comp (hW_meas u).exp) measurable_const
  let F : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ≥0∞ := fun p ↦ ∑' u : T, g u p
  have hF_meas : Measurable F := by
    simp_rw [F, tsum_eq_iSup_sum]
    exact Measurable.iSup fun s ↦ s.measurable_fun_sum fun u _ ↦ hg_meas u
  have hF_eq_sum {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)} (hp : p ∈ E) :
      F p = ∑ u ∈ H p, ENNReal.ofReal (Real.exp (W u p)) := by
    dsimp only [F]
    rw [tsum_eq_sum (s := H p) fun u hu ↦ by simp [g, hu]]
    exact Finset.sum_congr rfl fun u hu ↦ by simp [g, hp, hu]
  have hF_eq_zero {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)} (hp : p ∉ E) : F p = 0 := by
    dsimp only [F]
    have hg0 (u : T) : g u p = 0 := by simp [g, hp]
    simp [hg0]
  have h_pt_swap (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
      ∑ ε : Fin n → Bool, F (coordSwap ε p) ≤ (2 ^ n : ℝ≥0∞) * ENNReal.ofReal N₀ := by
    by_cases hp : p ∈ E
    · have h_swap_mem (ε : Fin n → Bool) : coordSwap ε p ∈ E := (hE_swap ε p).mpr hp
      have hact_inj (ε : Fin n → Bool) : Function.Injective (act ε) :=
        fun u₁ u₂ h ↦ by simpa [hact_invol] using congrArg (act ε) h
      have hF_sw (ε : Fin n → Bool) :
          F (coordSwap ε p) =
            ∑ u ∈ H p, ENNReal.ofReal (Real.exp (W (act ε u) (coordSwap ε p))) := by
        rw [hF_eq_sum (h_swap_mem ε)]
        refine Finset.sum_bij (fun v _ ↦ act ε v)
          (fun v hv ↦ (hH_swap ε p v).mp hv)
          (fun v₁ _ v₂ _ h ↦ hact_inj ε h)
          (fun u hu ↦ ⟨act ε u, (hH_swap ε p _).mpr (by simpa [hact_invol] using hu),
            hact_invol ε u⟩)
          (fun v _ ↦ by simp [hact_invol])
      rw [Finset.sum_congr rfl fun ε _ ↦ hF_sw ε, Finset.sum_comm]
      have h_u_le (u : T) (hu : u ∈ H p) :
          ∑ ε : Fin n → Bool, ENNReal.ofReal (Real.exp (W (act ε u) (coordSwap ε p))) ≤
            (2 ^ n : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun ε _ ↦ (Real.exp_pos _).le]
        have hsum_le : ∑ ε : Fin n → Bool, Real.exp (W (act ε u) (coordSwap ε p)) ≤
            (2 ^ n : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left (hW_mgf p hp u hu)
            (show (0 : ℝ) ≤ 2 ^ n by positivity)
          have h2n_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
          have hcancel : (2 ^ n : ℝ) * ((1 / 2 ^ n : ℝ) *
              ∑ ε : Fin n → Bool, Real.exp (W (act ε u) (coordSwap ε p))) =
              ∑ ε : Fin n → Bool, Real.exp (W (act ε u) (coordSwap ε p)) := by
            field_simp [h2n_ne]
          linarith
        exact (ENNReal.ofReal_le_ofReal hsum_le).trans_eq (by
          rw [show (2 ^ n : ℝ) = ((2 ^ n : ℕ) : ℝ) by norm_cast, ENNReal.ofReal_natCast]; norm_cast)
      calc ∑ u ∈ H p, ∑ ε : Fin n → Bool, ENNReal.ofReal (Real.exp (W (act ε u) (coordSwap ε p)))
          ≤ ∑ _u ∈ H p, (2 ^ n : ℝ≥0∞) := Finset.sum_le_sum fun u hu ↦ h_u_le u hu
        _ = ((H p).card : ℝ≥0∞) * (2 ^ n : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal N₀ * (2 ^ n : ℝ≥0∞) := by
            gcongr
            simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (hH_card p hp)
        _ = (2 ^ n : ℝ≥0∞) * ENNReal.ofReal N₀ := mul_comm _ _
    · have hF0 (ε : Fin n → Bool) : F (coordSwap ε p) = 0 :=
        hF_eq_zero fun hmem ↦ hp ((hE_swap ε p).mp hmem)
      simp [hF0]
  have h_eq_ε (ε : Fin n → Bool) :
      ∫⁻ p, F (coordSwap ε p) ∂(μn.prod μn) = ∫⁻ p, F p ∂(μn.prod μn) := by
    rw [← lintegral_map hF_meas (measurable_coordSwap ε), (measurePreserving_coordSwap P ε).map_eq]
  have h_lint_sum :
      (2 ^ n : ℝ≥0∞) * ∫⁻ p, F p ∂(μn.prod μn) ≤ (2 ^ n : ℝ≥0∞) * ENNReal.ofReal N₀ := by
    have hsum_eq :
        (2 ^ n : ℝ≥0∞) * ∫⁻ p, F p ∂(μn.prod μn) =
          ∫⁻ p, (∑ ε : Fin n → Bool, F (coordSwap ε p)) ∂(μn.prod μn) := by
      rw [lintegral_finsetSum (f := fun ε p ↦ F (coordSwap ε p)) Finset.univ
        fun ε _ ↦ hF_meas.comp (measurable_coordSwap ε)]
      simp_rw [h_eq_ε, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_cast
    rw [hsum_eq]
    exact (lintegral_mono h_pt_swap).trans_eq (by simp)
  have h2n_ne0 : (2 ^ n : ℝ≥0∞) ≠ 0 := by positivity
  have h2n_ne_top : (2 ^ n : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hF_lint : ∫⁻ p, F p ∂(μn.prod μn) ≤ ENNReal.ofReal N₀ :=
    (ENNReal.mul_le_mul_iff_right h2n_ne0 h2n_ne_top).mp h_lint_sum
  let A : Set ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :=
    {p ∈ E | ∃ u ∈ H p, Real.log (N₀ / η) < W u p}
  have hA_eq : A = E ∩ ⋃ u : T, ({p | u ∈ H p} ∩ {p | Real.log (N₀ / η) < W u p}) := by
    ext p; simp [A]
  have hA_meas : MeasurableSet A := by
    rw [hA_eq]
    exact hE_meas.inter (MeasurableSet.iUnion fun u ↦
      (hH_meas u).inter (measurableSet_lt measurable_const (hW_meas u)))
  have hA_sub : A ⊆ {p | ENNReal.ofReal (N₀ / η) ≤ F p} := by
    rintro p ⟨hpE, u, huH, huW⟩
    rw [Set.mem_ofPred, hF_eq_sum hpE]
    have h_exp : N₀ / η ≤ Real.exp (W u p) := by
      have hpos : 0 < N₀ / η := div_pos hN₀ hη0
      have hex := Real.exp_lt_exp.mpr huW
      rw [Real.exp_log hpos] at hex
      exact hex.le
    exact (ENNReal.ofReal_le_ofReal h_exp).trans
      (Finset.single_le_sum (f := fun v ↦ ENNReal.ofReal (Real.exp (W v p)))
        (fun _ _ ↦ bot_le) huH)
  have hA_markov : (μn.prod μn) A ≤ ENNReal.ofReal η := by
    have hm := (mul_le_mul_of_nonneg_left (measure_mono hA_sub)
      (zero_le (a := ENNReal.ofReal (N₀ / η)))).trans
      ((mul_meas_ge_le_lintegral₀ hF_meas.aemeasurable
        (ENNReal.ofReal (N₀ / η)) (μ := μn.prod μn)).trans hF_lint)
    have hm2 := mul_le_mul_of_nonneg_left hm (zero_le (a := ENNReal.ofReal (η / N₀)))
    have h_cancel1 : ENNReal.ofReal (η / N₀) * ENNReal.ofReal (N₀ / η) = 1 := by
      rw [← ENNReal.ofReal_mul (div_nonneg hη0.le hN₀.le)]
      have h1 : (η / N₀) * (N₀ / η) = 1 := by field_simp [hη0.ne', hN₀.ne']
      rw [h1, ENNReal.ofReal_one]
    have h_cancel2 : ENNReal.ofReal (η / N₀) * ENNReal.ofReal N₀ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_mul (div_nonneg hη0.le hN₀.le)]
      congr 1; field_simp [hN₀.ne']
    rwa [← mul_assoc, h_cancel1, one_mul, h_cancel2] at hm2
  have hsub_ω :
      {ω | ∀ u ∈ H (splitSampleZ Z ω), W u (splitSampleZ Z ω) ≤ Real.log (N₀ / η)}ᶜ ⊆
        {ω | splitSampleZ Z ω ∈ A} ∪ {ω | splitSampleZ Z ω ∉ E} := by
    intro ω hω
    rw [Set.mem_compl_iff, Set.mem_ofPred] at hω
    push Not at hω
    by_cases hE : splitSampleZ Z ω ∈ E
    · exact Or.inl ⟨hE, hω⟩
    · exact Or.inr hE
  refine (measure_mono hsub_ω).trans ((measure_union_le _ _).trans ?_)
  rw [ae_iff.mp hE_ae, add_zero]
  change μ (splitSampleZ Z ⁻¹' A) ≤ ENNReal.ofReal η
  rw [← Measure.map_apply_of_aemeasurable hsplit.aemeasurable hA_meas, hsplit.map_eq]
  exact hA_markov

/-- **Coordinate-swap union tail inequality**: if $H(p) \subseteq T$ is a `coordSwap`-invariant
measurable family of finite candidate sets of cardinality at most $N_0 > 0$ on a
`coordSwap`-invariant almost-sure event $E$, and $W_u(p)$ satisfies the coordinate-swap MGF bound
on $H(p)$ for $p \in E$, then with $\mu$-probability at least $1 - \eta$, simultaneously for all
$u \in H(p)$, $W_u(p) \le \log(N_0 / \eta)$. -/
theorem prob_exists_mem_swap_gt_le {Ω 𝒳 T : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Countable T] {n : ℕ} {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {μ : Measure Ω} {Z : Fin (2 * n) → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {E : Set ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ))} (hE_meas : MeasurableSet E)
    (hE_swap : ∀ ε p, coordSwap ε p ∈ E ↔ p ∈ E)
    (hE_ae : ∀ᵐ ω ∂μ, splitSampleZ Z ω ∈ E)
    (H : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Finset T)
    (hH_swap : ∀ ε p, H (coordSwap ε p) = H p)
    (hH_meas : ∀ u : T, MeasurableSet {p | u ∈ H p})
    {N₀ : ℝ} (hN₀ : 0 < N₀) (hH_card : ∀ p ∈ E, ((H p).card : ℝ) ≤ N₀)
    {W : T → ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ}
    (hW_meas : ∀ u : T, Measurable (W u))
    (hW_mgf : ∀ p ∈ E, ∀ u ∈ H p, (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
      Real.exp (W u (coordSwap ε p)) ≤ 1)
    {η : ℝ} (hη0 : 0 < η) :
    μ {ω | ∀ u ∈ H (splitSampleZ Z ω), W u (splitSampleZ Z ω) ≤ Real.log (N₀ / η)}ᶜ ≤
      ENNReal.ofReal η :=
  prob_exists_mem_swap_equivariant_gt_le hZ_indep hZ_law hE_meas hE_swap hE_ae H
    (fun _ u ↦ u) (fun _ _ ↦ rfl) (fun ε p u ↦ by rw [hH_swap ε p]) hH_meas
    hN₀ hH_card hW_meas hW_mgf hη0

end SwapUnionTail

end Papers.arxiv_2306_17151
