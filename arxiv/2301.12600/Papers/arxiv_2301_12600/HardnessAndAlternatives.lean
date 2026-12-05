module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake A. Soloff, Rina Foygel Barber, Rebecca
   Willett, "Bagging Provides Assumption-free Stability", arXiv:2301.12600 (v1),
   https://arxiv.org/abs/2301.12600. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_12600.BoundedStability

import PaperLib.Probability.Concentration.BoundedMomentsMGF
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# Worst-Case Stability Hardness and Alternative Stability Criteria

Formalizes Sections 5.2 and 5.3 of Jake A. Soloff, Rina Foygel Barber, and Rebecca Willett,
*"Bagging Provides Assumption-free Stability"*, `arXiv:2301.12600v1`.

## Main declarations

- `Papers.arxiv_2301_12600.derandBagging_worstCaseStable_of_inclusionProb_eq_one`: boundary
  `p = 1` worst-case `(1, δ)`-stability of derandomized bagging (complementing
  `Papers.arxiv_2301_12600.derandBagging_isWorstCaseStable` in `BoundedStability.lean`).
- `Papers.arxiv_2301_12600.memorizingAlg`,
  `Papers.arxiv_2301_12600.not_isDerandBaggingWorstCaseStable_memorizing`,
  `Papers.arxiv_2301_12600.exists_alg_not_isDerandBaggingWorstCaseStable`,
  `Papers.arxiv_2301_12600.memorizingAlg_inSample_avg`,
  `Papers.arxiv_2301_12600.memorizingAlg_inSample_avg_at_inclusionProb_eq_zero`,
  `Papers.arxiv_2301_12600.exists_memorizingAlg_inSample_avg_at_inclusionProb_ne_one`:
  worst-case and in-sample instability of the covariate-memorizing base algorithm `A†` for every
  `ε < p` and `δ < 1` whenever `|𝒳| > 1`, plus the `ε = p` boundary evaluation and counterexample.
- `Papers.arxiv_2301_12600.predictionStabilityLevel`,
  `Papers.arxiv_2301_12600.genericBagging_integral_abs_sub_derandBagging_le`,
  `Papers.arxiv_2301_12600.genericBagging_isBaggingExpectationStable`: expectation stability
  guarantee at level `β_{n,m,B}`.
- `Papers.arxiv_2301_12600.IsJointlyMeasurableAlg`,
  `Papers.arxiv_2301_12600.genericBagging_isRandomHypothesisStable`,
  `Papers.arxiv_2301_12600.genericBagging_isReplaceOneHypothesisStable`: random hypothesis
  stability at level `L * β_{n,m,B}` and replace-one hypothesis stability at level
  `2 * L * β_{n,m,B}` for `L`-Lipschitz losses.
- `Papers.arxiv_2301_12600.real_l1_bagging_stability_of_resampling`,
  `Papers.arxiv_2301_12600.exists_real_l1_bagging_stability_witness`: joint intended-domain
  non-vacuity witnesses on `𝒳 = ℝ`, `𝒴 = ℝ`, `P = unitUniform.prod unitUniform`, and `L¹` loss.

## Source correspondence

- `src/body.tex` (`\label{sec-worst-case}`, `\label{thm:worst}`,
  `\label{sec-alt-frameworks}`, `\label{eq:def-oos-prediction-stability}`,
  `\label{cor:expectation}`, `\label{eq:prediction-stability-level}`,
  `\label{sec:loss-stability}`, `\label{eq:hypothesis-stability}`, `\label{cor:loss-stability}`,
  and the unlabelled replace-one corollary in Section 5.3.3).
- `src/appendix.tex` (Proofs of `\label{thm:worst}`,
  `\label{cor:expectation}`, and `\label{cor:loss-stability}`).
-/

public section

namespace Papers.arxiv_2301_12600

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

attribute [local instance] listDiscreteMeasurableSpace

local instance instMeasurableSingletonClassListHardness {α : Type*} :
    MeasurableSingletonClass (List α) :=
  ⟨fun _ ↦ trivial⟩

section WorstCaseHardness

variable {𝒳 : Type*} {𝒴 : Type*}

/-- In the degenerate boundary case `p = 1`, `[0, 1]`-bounded derandomized bagging is worst-case
`(1, δ)`-stable for every `δ ≥ 0` and every `Q_prev`. -/
theorem derandBagging_worstCaseStable_of_inclusionProb_eq_one {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} (Q : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    IsDerandBaggingWorstCaseStable A Q Q_prev 1 δ := by
  rw [isDerandBaggingWorstCaseStable_iff]
  intro D x i
  have h1 := derandBagging_mem_Icc hAb hAm Q D x
  have h2 := derandBagging_mem_Icc hAb hAm Q_prev (looDataset D i) x
  have habs : |derandBagging (A := A) Q D x -
      derandBagging (A := A) Q_prev (looDataset D i) x| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  simp [not_lt.mpr habs, hδ]

/-- Covariate-memorizing base algorithm `A†(D)(x) := 1{∃ j, (D j).1 = x}` used to witness the
failure of worst-case stability below `ε = p`. -/
noncomputable def memorizingAlg : LearningAlg 𝒳 𝒴 :=
  fun D _ x ↦ @ite ℝ (∃ j, (D j).1 = x) (Classical.propDecidable _) 1 0

/-- Definitional equality for `memorizingAlg`. -/
theorem memorizingAlg_def {k : ℕ} (D : Fin k → 𝒳 × 𝒴) (ξ : ℝ) (x : 𝒳) :
    memorizingAlg D ξ x = @ite ℝ (∃ j, (D j).1 = x) (Classical.propDecidable _) 1 0 := by
  unfold memorizingAlg; rfl

/-- `memorizingAlg` outputs `1` whenever `x` appears among the training covariates. -/
@[simp]
theorem memorizingAlg_apply_eq_one {k : ℕ} (D : Fin k → 𝒳 × 𝒴) (ξ : ℝ) (x : 𝒳)
    (hx : ∃ j, (D j).1 = x) :
    memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴) D ξ x = 1 := by
  simp only [memorizingAlg_def, hx, ↓reduceIte]

/-- `memorizingAlg` outputs `0` whenever `x` does not appear among the training covariates. -/
@[simp] theorem memorizingAlg_apply_eq_zero {k : ℕ} (D : Fin k → 𝒳 × 𝒴) (ξ : ℝ) (x : 𝒳)
    (hx : ¬ ∃ j, (D j).1 = x) : memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴) D ξ x = 0 := by
  simp only [memorizingAlg_def, hx, ↓reduceIte]

/-- `memorizingAlg` has outputs in `[0, 1]`. -/
theorem memorizingAlg_isBoundedAlg : IsBoundedAlg (memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴)) := by
  rw [isBoundedAlg_iff]; intro k D ξ x; rw [memorizingAlg_def]; split_ifs <;> norm_num

/-- `memorizingAlg` is deterministic and hence seed-measurable. -/
theorem memorizingAlg_isSeedMeasurable :
    IsSeedMeasurable (memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴)) := by
  rw [isSeedMeasurable_iff]; intro k D x
  rw [show (fun ξ : ℝ ↦ memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴) D ξ x) =
      fun _ ↦ memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴) D 0 x by ext ξ; simp [memorizingAlg_def]]
  exact measurable_const

/-- If covariate `x` occurs in `D` at index `i₀` and nowhere else, derandomized bagging of
`memorizingAlg` at `x` equals `inclusionProb Q`. -/
theorem derandBagging_memorizingAlg_eq_inclusionProb_of_unique {n : ℕ}
    {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (D : Fin n → 𝒳 × 𝒴) (i₀ : Fin n) (x : 𝒳)
    (hat : (D i₀).1 = x) (hother : ∀ j : Fin n, j ≠ i₀ → (D j).1 ≠ x) :
    derandBagging (A := memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴)) Q D x = inclusionProb Q := by
  rw [derandBagging_eq_integral _ _ _ _
    (integrable_derandCondExp memorizingAlg_isBoundedAlg memorizingAlg_isSeedMeasurable Q D x)]
  have hcond : ∀ r : List (Fin n),
      derandCondExp (A := memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴)) (bagDataset D r) x =
        if i₀ ∈ r then (1 : ℝ) else 0 := fun r ↦ by
    rw [derandCondExp_def]; by_cases hir : i₀ ∈ r
    · simp only [hir, ↓reduceIte]; obtain ⟨idx, hidx⟩ := List.mem_iff_getElem.mp hir
      have hex : ∃ j : Fin r.length, (bagDataset D r j).1 = x :=
        ⟨⟨idx, hidx.1⟩, by simp [bagDataset_apply, hidx.2, hat]⟩
      simp_rw [memorizingAlg_apply_eq_one _ _ _ hex]; simp [probReal_univ]
    · simp only [hir, ↓reduceIte]
      have hnex : ¬ ∃ j : Fin r.length, (bagDataset D r j).1 = x := fun ⟨j, hj⟩ ↦
        hother r[j] (fun heq ↦ hir (heq ▸ List.getElem_mem j.2)) (by rwa [bagDataset_apply] at hj)
      simp_rw [memorizingAlg_apply_eq_zero _ _ _ hnex]; simp
  simp_rw [hcond]
  have hind : (fun r : List (Fin n) ↦ if i₀ ∈ r then (1 : ℝ) else 0) =
      {r : List (Fin n) | i₀ ∈ r}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext r; by_cases hir : i₀ ∈ r <;> simp [hir]
  rw [hind, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one,
    ← inclusionProbOf_def, ← hQ.inclusionProb_eq i₀]

/-- If `x` does not occur among the covariates of `D` outside index `i₀`, derandomized bagging
of `memorizingAlg` on `looDataset D i₀` at `x` equals `0`. -/
theorem derandBagging_memorizingAlg_looDataset_eq_zero {n : ℕ}
    (Q_prev : PMF (List (Fin (n - 1)))) (D : Fin n → 𝒳 × 𝒴) (i₀ : Fin n) (x : 𝒳)
    (hother : ∀ j : Fin n, j ≠ i₀ → (D j).1 ≠ x) :
    derandBagging (A := memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴)) Q_prev (looDataset D i₀) x = 0 := by
  rw [derandBagging_eq_integral _ _ _ _
    (integrable_derandCondExp memorizingAlg_isBoundedAlg memorizingAlg_isSeedMeasurable
      Q_prev (looDataset D i₀) x)]
  have hcond : ∀ r' : List (Fin (n - 1)),
      derandCondExp (A := memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴)) (bagDataset (looDataset D i₀) r') x =
        0 := fun r' ↦ by
    rw [derandCondExp_def]
    have hnex : ¬ ∃ j : Fin r'.length, (bagDataset (looDataset D i₀) r' j).1 = x := fun ⟨j, hj⟩ ↦
      hother (looIndex i₀ r'[j]) (looIndex_ne i₀ r'[j])
        (by rwa [bagDataset_apply, looDataset_apply] at hj)
    simp_rw [memorizingAlg_apply_eq_zero _ _ _ hnex]; simp
  simp_rw [hcond]
  simp

/-- For any covariate space with `|𝒳| > 1` (`[Nontrivial 𝒳]`), `[Nonempty 𝒴]`, `0 < n`, and
symmetric `Q` with `p < 1`, derandomized bagging of `memorizingAlg` is not worst-case
`(ε, δ)`-stable for any `ε < inclusionProb Q` and `δ < 1`. -/
theorem not_isDerandBaggingWorstCaseStable_memorizing [Nontrivial 𝒳] [Nonempty 𝒴]
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hn : 0 < n) (hp : inclusionProb Q < 1) {ε δ : ℝ}
    (hε : ε < inclusionProb Q) (hδ : δ < 1) :
    ¬ IsDerandBaggingWorstCaseStable (memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴)) Q
      (condResampling Q hQ hn hp) ε δ := by
  intro hstable
  obtain ⟨x₁, x₀, hxne⟩ := exists_pair_ne 𝒳
  obtain ⟨y₀⟩ := ‹Nonempty 𝒴›
  let i₀ : Fin n := ⟨0, hn⟩
  let D : Fin n → 𝒳 × 𝒴 := fun j ↦ if j = i₀ then (x₁, y₀) else (x₀, y₀)
  have hat : (D i₀).1 = x₁ := by simp [D]
  have hother : ∀ j : Fin n, j ≠ i₀ → (D j).1 ≠ x₁ := fun j hj ↦ by simp [D, hj, hxne.symm]
  have hf : derandBagging (A := memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴)) Q D x₁ = inclusionProb Q :=
    derandBagging_memorizingAlg_eq_inclusionProb_of_unique hQ D i₀ x₁ hat hother
  have hfloo : derandBagging (A := memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴))
      (condResampling Q hQ hn hp) (looDataset D i₀) x₁ = 0 :=
    derandBagging_memorizingAlg_looDataset_eq_zero (condResampling Q hQ hn hp) D i₀ x₁ hother
  have hbound := (isDerandBaggingWorstCaseStable_iff _ _ _ _ _).mp hstable D x₁ i₀
  rw [hf, hfloo, sub_zero, abs_of_nonneg (inclusionProb_mem_Icc Q).1] at hbound
  simp only [hε, ↓reduceIte] at hbound; linarith

/-- Whenever `|𝒳| > 1` (`[Nontrivial 𝒳]`), `[Nonempty 𝒴]`, `0 < n`, and `Q` is symmetric with
`inclusionProb Q < 1`, there exists a single `[0, 1]`-bounded seed-measurable base algorithm `A`
whose derandomized bagging is not worst-case `(ε, δ)`-stable for any `ε < inclusionProb Q` and
`δ < 1`. -/
theorem exists_alg_not_isDerandBaggingWorstCaseStable [Nontrivial 𝒳] [Nonempty 𝒴]
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hn : 0 < n) (hp : inclusionProb Q < 1) :
    ∃ A : LearningAlg 𝒳 𝒴, IsBoundedAlg A ∧ IsSeedMeasurable A ∧
      ∀ ⦃ε δ : ℝ⦄, ε < inclusionProb Q → δ < 1 →
        ¬ IsDerandBaggingWorstCaseStable A Q (condResampling Q hQ hn hp) ε δ :=
  ⟨memorizingAlg, memorizingAlg_isBoundedAlg, memorizingAlg_isSeedMeasurable,
    fun _ _ hε hδ ↦ not_isDerandBaggingWorstCaseStable_memorizing hQ hn hp hε hδ⟩

/-- Pointwise in-sample leave-one-out perturbation of `memorizingAlg` when training covariates
`x : Fin n → 𝒳` are pairwise distinct. -/
theorem memorizingAlg_inSample_abs_sub {n : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (Q_prev : PMF (List (Fin (n - 1))))
    {x : Fin n → 𝒳} (hx : Function.Injective x)
    (D : Fin n → 𝒳 × 𝒴) (hD : ∀ i : Fin n, (D i).1 = x i) (i : Fin n) :
    |derandBagging (A := memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴)) Q D (x i) -
      derandBagging (A := memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴)) Q_prev (looDataset D i) (x i)| =
        inclusionProb Q := by
  have hother : ∀ j : Fin n, j ≠ i → (D j).1 ≠ x i := fun j hj heq ↦ hj (hx ((hD j).symm.trans heq))
  rw [derandBagging_memorizingAlg_eq_inclusionProb_of_unique hQ D i (x i) (hD i) hother,
    derandBagging_memorizingAlg_looDataset_eq_zero Q_prev D i (x i) hother,
    sub_zero, abs_of_nonneg (inclusionProb_mem_Icc Q).1]

/-- Exact in-sample stability indicator average for `memorizingAlg` when `0 < n` and the
training covariates `x : Fin n → 𝒳` are distinct: equals `1` if `ε < inclusionProb Q` and `0`
otherwise. -/
theorem memorizingAlg_inSample_avg {n : ℕ} (hn : 0 < n) {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (Q_prev : PMF (List (Fin (n - 1))))
    {x : Fin n → 𝒳} (hx : Function.Injective x)
    (D : Fin n → 𝒳 × 𝒴) (hD : ∀ i : Fin n, (D i).1 = x i) (ε : ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        (if ε < |derandBagging (A := memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴)) Q D (x i) -
            derandBagging (A := memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴)) Q_prev (looDataset D i) (x i)|
          then (1 : ℝ) else 0) =
      if ε < inclusionProb Q then (1 : ℝ) else 0 := by
  simp_rw [memorizingAlg_inSample_abs_sub hQ Q_prev hx D hD]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  split_ifs with hε
  · simp [nsmul_eq_mul, inv_mul_cancel₀ hn_pos.ne']
  · simp

/-- At the boundary `ε = inclusionProb Q`, the strict in-sample leave-one-out indicator average
for `memorizingAlg` on distinct training covariates (`0 < n`) equals `0`. -/
theorem memorizingAlg_inSample_avg_at_inclusionProb_eq_zero {n : ℕ} (hn : 0 < n)
    {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q) (Q_prev : PMF (List (Fin (n - 1))))
    {x : Fin n → 𝒳} (hx : Function.Injective x)
    (D : Fin n → 𝒳 × 𝒴) (hD : ∀ i : Fin n, (D i).1 = x i) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        (if inclusionProb Q <
            |derandBagging (A := memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴)) Q D (x i) -
              derandBagging (A := memorizingAlg (𝒳 := 𝒳) (𝒴 := 𝒴)) Q_prev (looDataset D i) (x i)|
          then (1 : ℝ) else 0) = 0 := by
  simp only [memorizingAlg_inSample_avg hn hQ Q_prev hx D hD, lt_irrefl, ↓reduceIte]

end WorstCaseHardness

section ExpectationStability

variable {𝒳 : Type*} {𝒴 : Type*}

/-- Prediction stability level `β_{n,m,B}` in expectation for finite-`B` generic bagging:
`√((1 / (4 * n)) * (p / (1 - p) + q / (1 - p)^2)) + √(2 * π / B)`. -/
noncomputable def predictionStabilityLevel {n : ℕ} (Q : PMF (List (Fin n))) (B : ℕ) : ℝ :=
  Real.sqrt ((1 / (4 * (n : ℝ))) * (inclusionProb Q / (1 - inclusionProb Q) +
    negInclusionCov Q / (1 - inclusionProb Q) ^ 2)) +
  Real.sqrt (2 * Real.pi / (B : ℝ))

/-- Definitional equality for `predictionStabilityLevel`. -/
theorem predictionStabilityLevel_def {n : ℕ} (Q : PMF (List (Fin n))) (B : ℕ) :
    predictionStabilityLevel Q B =
      Real.sqrt ((1 / (4 * (n : ℝ))) * (inclusionProb Q / (1 - inclusionProb Q) +
        negInclusionCov Q / (1 - inclusionProb Q) ^ 2)) +
      Real.sqrt (2 * Real.pi / (B : ℝ)) := by
  unfold predictionStabilityLevel; rfl

/-- `predictionStabilityLevel Q B` is nonnegative. -/
theorem predictionStabilityLevel_nonneg {n : ℕ} (Q : PMF (List (Fin n))) (B : ℕ) :
    0 ≤ predictionStabilityLevel Q B := by
  rw [predictionStabilityLevel_def]
  exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Monte Carlo `L^1` error bound between finite-`B` generic bagging and derandomized bagging:
`E_{ω ~ baggingMeasure Q B}[|f̂_B(x) - f̂_∞(x)|] ≤ √(π / (2 * B))` for `B ≥ 1`. -/
theorem genericBagging_integral_abs_sub_derandBagging_le {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n B : ℕ} (hB : 1 ≤ B) (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    ∫ ω : BaggingSample n B,
        |genericBagging (A := A) Q B D ω x - derandBagging (A := A) Q D x|
        ∂(baggingMeasure Q B) ≤
      Real.sqrt (Real.pi / (2 * (B : ℝ))) := by
  obtain ⟨hmeas, hbd, hint⟩ :=
    genericBagging_eq_integral_and_hasBoundedDifferences hAb hAm hB Q D x
  have hsub := hbd.hasSubgaussianMGF_sub_integral
    (fun _ : Fin B ↦ Q.toMeasure.prod unitUniform) hmeas
  rw [← baggingMeasure_def, hint] at hsub
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  set σ : ℝ := 1 / Real.sqrt (B : ℝ)
  have hσ_nn : 0 ≤ σ := by positivity
  have hσ_sq : σ ^ 2 = (B : ℝ)⁻¹ := by
    dsimp only [σ]
    rw [one_div, inv_pow, Real.sq_sqrt hBpos.le]
  have hproxy : (∑ _b : Fin B, ((B : ℝ)⁻¹).toNNReal ^ 2 / 4) =
      Real.toNNReal (σ ^ 2 / 4) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, Real.coe_toNNReal _ (by positivity)]
    simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
      Real.coe_toNNReal _ (inv_nonneg.mpr hBpos.le),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hσ_sq]
    field_simp [hBpos.ne']
  rw [hproxy] at hsub
  have hmom := hsub.integral_abs_rpow_le hσ_nn (p := 1) zero_lt_one
  simp only [Real.rpow_one, mul_one, Real.Gamma_one_half_eq] at hmom
  refine hmom.trans_eq ?_
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have hBne : Real.sqrt (B : ℝ) ≠ 0 := by positivity
  dsimp only [σ]
  rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg two_pos.le,
    ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul two_pos.le]
  field_simp

/-- Product-measure `L^1` perturbation bound comparing finite-`B` generic bagging on `(D, Q_n)`
and `(D^{\setminus i}, Q_prev)` against their derandomized limits:
`E[|f̂_B(x) - f̂_B^{\setminus i}(x)|] ≤ |f̂_∞(x) - f̂_∞^{\setminus i}(x)| + √(2 * π / B)`. -/
theorem genericBagging_abs_sub_bagging_integral_le {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n B : ℕ} (hB : 1 ≤ B) (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (i : Fin n) :
    ∫ ω : BaggingSample n B × BaggingSample (n - 1) B,
        |genericBagging (A := A) Q_n B D ω.1 x -
          genericBagging (A := A) Q_prev B (looDataset D i) ω.2 x|
        ∂((baggingMeasure Q_n B).prod (baggingMeasure Q_prev B)) ≤
      |derandBagging (A := A) Q_n D x -
        derandBagging (A := A) Q_prev (looDataset D i) x| +
      Real.sqrt (2 * Real.pi / (B : ℝ)) := by
  set μ₁ := baggingMeasure Q_n B
  set μ₂ := baggingMeasure Q_prev B
  set d := |derandBagging (A := A) Q_n D x -
    derandBagging (A := A) Q_prev (looDataset D i) x|
  set g₁ : BaggingSample n B → ℝ := fun ω₁ ↦
    |genericBagging (A := A) Q_n B D ω₁ x - derandBagging (A := A) Q_n D x|
  set g₂ : BaggingSample (n - 1) B → ℝ := fun ω₂ ↦
    |genericBagging (A := A) Q_prev B (looDataset D i) ω₂ x -
      derandBagging (A := A) Q_prev (looDataset D i) x|
  have hmeas₁ : Measurable g₁ :=
    continuous_abs.measurable.comp ((genericBagging_measurable hAm Q_n D x).sub measurable_const)
  have hmeas₂ : Measurable g₂ := continuous_abs.measurable.comp
    ((genericBagging_measurable hAm Q_prev (looDataset D i) x).sub measurable_const)
  have hint_lhs : Integrable (fun ω : BaggingSample n B × BaggingSample (n - 1) B ↦
      |genericBagging (A := A) Q_n B D ω.1 x -
        genericBagging (A := A) Q_prev B (looDataset D i) ω.2 x|) (μ₁.prod μ₂) :=
    Integrable.of_mem_Icc 0 1
      (continuous_abs.measurable.comp
        (((genericBagging_measurable hAm Q_n D x).comp measurable_fst).sub
          ((genericBagging_measurable hAm Q_prev (looDataset D i) x).comp
            measurable_snd))).aemeasurable
      (ae_of_all _ fun ω ↦ ⟨abs_nonneg _, by
        have h1 := genericBagging_mem_Icc hAb hB Q_n D ω.1 x
        have h2 := genericBagging_mem_Icc hAb hB Q_prev (looDataset D i) ω.2 x
        rw [abs_le]; exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩⟩)
  have hint₁ : Integrable g₁ μ₁ := Integrable.of_mem_Icc 0 1 hmeas₁.aemeasurable
    (ae_of_all _ fun ω₁ ↦ ⟨abs_nonneg _, by
      have h1 := genericBagging_mem_Icc hAb hB Q_n D ω₁ x
      have h2 := derandBagging_mem_Icc hAb hAm Q_n D x
      rw [abs_le]; exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩⟩)
  have hint₂ : Integrable g₂ μ₂ := Integrable.of_mem_Icc 0 1 hmeas₂.aemeasurable
    (ae_of_all _ fun ω₂ ↦ ⟨abs_nonneg _, by
      have h1 := genericBagging_mem_Icc hAb hB Q_prev (looDataset D i) ω₂ x
      have h2 := derandBagging_mem_Icc hAb hAm Q_prev (looDataset D i) x
      rw [abs_le]; exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩⟩)
  have hint_rhs : Integrable (fun ω : BaggingSample n B × BaggingSample (n - 1) B ↦
      (g₁ ω.1 + d) + g₂ ω.2) (μ₁.prod μ₂) :=
    ((hint₁.comp_fst (ν := μ₂)).add (integrable_const d)).add (hint₂.comp_snd (μ := μ₁))
  have hpt : ∀ ω : BaggingSample n B × BaggingSample (n - 1) B,
      |genericBagging (A := A) Q_n B D ω.1 x -
        genericBagging (A := A) Q_prev B (looDataset D i) ω.2 x| ≤
      (g₁ ω.1 + d) + g₂ ω.2 := by
    intro ω
    have h1 : |genericBagging (A := A) Q_n B D ω.1 x -
        derandBagging (A := A) Q_prev (looDataset D i) x| ≤ g₁ ω.1 + d := by
      simpa only [g₁, d, sub_add_sub_cancel] using abs_add_le
        (genericBagging (A := A) Q_n B D ω.1 x - derandBagging (A := A) Q_n D x)
        (derandBagging (A := A) Q_n D x - derandBagging (A := A) Q_prev (looDataset D i) x)
    have h2 : |genericBagging (A := A) Q_n B D ω.1 x -
        genericBagging (A := A) Q_prev B (looDataset D i) ω.2 x| ≤
        |genericBagging (A := A) Q_n B D ω.1 x -
          derandBagging (A := A) Q_prev (looDataset D i) x| + g₂ ω.2 := by
      simpa only [g₂, sub_sub_sub_cancel_right] using abs_sub
        (genericBagging (A := A) Q_n B D ω.1 x - derandBagging (A := A) Q_prev (looDataset D i) x)
        (genericBagging (A := A) Q_prev B (looDataset D i) ω.2 x -
          derandBagging (A := A) Q_prev (looDataset D i) x)
    linarith
  have h12 : ∫ ω : BaggingSample n B × BaggingSample (n - 1) B,
      (g₁ ω.1 + d) ∂(μ₁.prod μ₂) = (∫ ω₁, g₁ ω₁ ∂μ₁) + d := by
    rw [integral_add (hint₁.comp_fst (ν := μ₂)) (integrable_const d),
      integral_prod (fun ω : BaggingSample n B × BaggingSample (n - 1) B ↦ g₁ ω.1)
        (hint₁.comp_fst (ν := μ₂)),
      integral_const]
    simp [probReal_univ]
  have h123 : ∫ ω : BaggingSample n B × BaggingSample (n - 1) B,
      ((g₁ ω.1 + d) + g₂ ω.2) ∂(μ₁.prod μ₂) =
      (∫ ω : BaggingSample n B × BaggingSample (n - 1) B, (g₁ ω.1 + d) ∂(μ₁.prod μ₂)) +
        ∫ ω : BaggingSample n B × BaggingSample (n - 1) B, g₂ ω.2 ∂(μ₁.prod μ₂) :=
    integral_add ((hint₁.comp_fst (ν := μ₂)).add (integrable_const d))
      (hint₂.comp_snd (μ := μ₁))
  have heval_rhs : ∫ ω : BaggingSample n B × BaggingSample (n - 1) B,
      ((g₁ ω.1 + d) + g₂ ω.2) ∂(μ₁.prod μ₂) =
      (∫ ω₁, g₁ ω₁ ∂μ₁) + d + (∫ ω₂, g₂ ω₂ ∂μ₂) := by
    rw [h123, h12,
      integral_prod (fun ω : BaggingSample n B × BaggingSample (n - 1) B ↦ g₂ ω.2)
        (hint₂.comp_snd (μ := μ₁))]
    simp [probReal_univ]
  have hb₁ := genericBagging_integral_abs_sub_derandBagging_le hAb hAm hB Q_n D x
  have hb₂ := genericBagging_integral_abs_sub_derandBagging_le
    hAb hAm hB Q_prev (looDataset D i) x
  have hhalf : Real.sqrt (Real.pi / (2 * (B : ℝ))) =
      (1 / 2) * Real.sqrt (2 * Real.pi / (B : ℝ)) := by
    rw [show Real.pi / (2 * (B : ℝ)) = (1 / 2) ^ 2 * (2 * Real.pi / (B : ℝ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  calc ∫ ω : BaggingSample n B × BaggingSample (n - 1) B,
        |genericBagging (A := A) Q_n B D ω.1 x -
          genericBagging (A := A) Q_prev B (looDataset D i) ω.2 x| ∂(μ₁.prod μ₂)
      ≤ ∫ ω : BaggingSample n B × BaggingSample (n - 1) B,
          ((g₁ ω.1 + d) + g₂ ω.2) ∂(μ₁.prod μ₂) :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (∫ ω₁, g₁ ω₁ ∂μ₁) + d + (∫ ω₂, g₂ ω₂ ∂μ₂) := heval_rhs
    _ ≤ Real.sqrt (Real.pi / (2 * (B : ℝ))) + d + Real.sqrt (Real.pi / (2 * (B : ℝ))) := by
        linarith
    _ = d + Real.sqrt (2 * Real.pi / (B : ℝ)) := by linarith

/-- Average-case stability in expectation for finite-`B` generic bagging on `[0, 1]`-bounded
base algorithms at level `predictionStabilityLevel Q B`. -/
theorem genericBagging_isBaggingExpectationStable {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n B : ℕ} (hB : 1 ≤ B) {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hQnd : IsNondegenerateResampling Q) :
    IsBaggingExpectationStable A Q
      (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one) B
      (predictionStabilityLevel Q B) := by
  rw [isBaggingExpectationStable_iff]
  intro D x
  have hn := hQnd.nat_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlp := derandBagging_lp_mean_le hAb hAm hQ hQnd (k := 1) zero_lt_one D x
  have hmax : max (1 : ℝ) 2 = 2 := max_eq_right one_le_two
  rw [hmax, div_self two_ne_zero, sub_self, Real.rpow_one, Real.rpow_zero, mul_one,
    div_one, Real.rpow_one] at hlp
  simp only [Real.rpow_one] at hlp
  have hderand : (n : ℝ)⁻¹ * ∑ i : Fin n,
      |derandBagging (A := A) Q D x -
        derandBagging (A := A) (condResampling Q hQ hn hQnd.inclusionProb_lt_one)
          (looDataset D i) x| ≤
      Real.sqrt ((1 / (4 * (n : ℝ))) * (inclusionProb Q / (1 - inclusionProb Q) +
        negInclusionCov Q / (1 - inclusionProb Q) ^ 2)) :=
    hlp.trans (stabilityConst_le_sqrt Q)
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ ω : BaggingSample n B × BaggingSample (n - 1) B,
          |genericBagging (A := A) Q B D ω.1 x -
            genericBagging (A := A) (condResampling Q hQ hn hQnd.inclusionProb_lt_one) B
              (looDataset D i) ω.2 x|
          ∂((baggingMeasure Q B).prod
            (baggingMeasure (condResampling Q hQ hn hQnd.inclusionProb_lt_one) B))
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          (|derandBagging (A := A) Q D x -
            derandBagging (A := A) (condResampling Q hQ hn hQnd.inclusionProb_lt_one)
              (looDataset D i) x| +
          Real.sqrt (2 * Real.pi / (B : ℝ))) := by
        gcongr with i _
        exact genericBagging_abs_sub_bagging_integral_le hAb hAm hB Q
          (condResampling Q hQ hn hQnd.inclusionProb_lt_one) D x i
    _ = ((n : ℝ)⁻¹ * ∑ i : Fin n,
          |derandBagging (A := A) Q D x -
            derandBagging (A := A) (condResampling Q hQ hn hQnd.inclusionProb_lt_one)
              (looDataset D i) x|) +
        Real.sqrt (2 * Real.pi / (B : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_add]
        congr 1
        field_simp [hn_pos.ne']
    _ ≤ predictionStabilityLevel Q B := by
        rw [predictionStabilityLevel_def]
        linarith

end ExpectationStability

section LossAndReplaceOneStability

variable {𝒳 : Type*} {𝒴 : Type*}

/-- Joint measurability of a learning algorithm `A` in `(D, ξ, x)` for every sample size `k`. -/
def IsJointlyMeasurableAlg [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (A : LearningAlg 𝒳 𝒴) : Prop :=
  ∀ {k : ℕ}, Measurable (fun p : (Fin k → 𝒳 × 𝒴) × ℝ × 𝒳 ↦ A p.1 p.2.1 p.2.2)

/-- Definitional characterization of `IsJointlyMeasurableAlg`. -/
theorem isJointlyMeasurableAlg_iff [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (A : LearningAlg 𝒳 𝒴) :
    IsJointlyMeasurableAlg A ↔
      ∀ {k : ℕ}, Measurable (fun p : (Fin k → 𝒳 × 𝒴) × ℝ × 𝒳 ↦ A p.1 p.2.1 p.2.2) :=
  Iff.rfl

/-- Joint measurability implies seed-wise measurability `IsSeedMeasurable`. -/
theorem IsJointlyMeasurableAlg.isSeedMeasurable [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {A : LearningAlg 𝒳 𝒴} (hAjm : IsJointlyMeasurableAlg A) : IsSeedMeasurable A := by
  rw [isSeedMeasurable_iff]
  intro k D x
  exact (hAjm (k := k)).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

private lemma integral_comp_of_measurePreserving {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable, hf.map_eq]

private noncomputable def looPerm {n : ℕ} (i j : Fin n) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun k ↦
    if hk : k = j then i else looIndex i (looIndexInv j k hk)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun a b hab ↦ by
    dsimp only [f] at hab
    split_ifs at hab with ha hb hb
    · exact ha.trans hb.symm
    · exact absurd hab.symm (looIndex_ne i _)
    · exact absurd hab (looIndex_ne i _)
    · have h1 := looIndex_injective i hab
      have h2 := congrArg (looIndex j) h1
      simpa only [looIndex_looIndexInv] using h2)

private lemma looPerm_apply_looIndex {n : ℕ} (i j : Fin n) (k : Fin (n - 1)) :
    looPerm i j (looIndex j k) = looIndex i k := by
  simp only [looPerm, Equiv.ofBijective_apply]
  split_ifs with h
  · exact absurd h (looIndex_ne j k)
  · simp only [looIndexInv_looIndex]

private lemma looDataset_comp_looPerm {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (i j : Fin n) :
    looDataset (D ∘ looPerm i j) j = looDataset D i := by
  funext k
  simp [looDataset_apply, looPerm_apply_looIndex]

private def extendFinLast {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun k ↦ Fin.castSucc (τ k))
  invFun := Fin.lastCases (Fin.last n) (fun k ↦ Fin.castSucc (τ.symm k))
  left_inv x := by
    refine Fin.lastCases ?_ ?_ x <;> simp
  right_inv x := by
    refine Fin.lastCases ?_ ?_ x <;> simp

@[simp]
private lemma extendFinLast_last {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    extendFinLast τ (Fin.last n) = Fin.last n := by
  dsimp only [extendFinLast, Equiv.coe_fn_mk]
  exact Fin.lastCases_last

@[simp]
private lemma extendFinLast_castSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) (k : Fin n) :
    extendFinLast τ (Fin.castSucc k) = Fin.castSucc (τ k) := by
  dsimp only [extendFinLast, Equiv.coe_fn_mk]
  exact Fin.lastCases_castSucc k

private lemma alg_bagDataset_map_perm (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (D : Fin n → 𝒳 × 𝒴) (r : List (Fin n)) (σ : Equiv.Perm (Fin n)) (ξ : ℝ) (x : 𝒳) :
    A (bagDataset D (r.map σ)) ξ x = A (bagDataset (D ∘ σ) r) ξ x := by
  have hlen : (r.map σ).length = r.length := List.length_map σ
  have hfun : ∀ m (hm : m = r.length) (f : Fin m → 𝒳 × 𝒴)
      (hf : ∀ (j : Fin m), f j = D (σ r[j.1])),
      A f ξ x = A (bagDataset (D ∘ σ) r) ξ x := by
    rintro m rfl f hf
    congr 1
    ext j <;> simp [hf j, bagDataset_apply]
  refine hfun (r.map σ).length hlen (bagDataset D (r.map σ)) fun j ↦ ?_
  rw [bagDataset_apply]
  congr 1
  exact List.getElem_map (f := σ) (l := r) (i := j.1)

private lemma measurePreserving_mapBagSample {n B : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun ω : BaggingSample n B ↦ fun b ↦ ((ω b).1.map σ, (ω b).2))
      (baggingMeasure Q B) (baggingMeasure Q B) := by
  have hQ_mp : MeasurePreserving (List.map σ) Q.toMeasure Q.toMeasure := by
    refine ⟨measurable_of_countable _, ?_⟩
    rw [PMF.toMeasure_map (List.map σ) Q (measurable_of_countable _), hQ.map_list_perm σ]
  have hstep : MeasurePreserving (fun p : List (Fin n) × ℝ ↦ (p.1.map σ, p.2))
      (Q.toMeasure.prod unitUniform) (Q.toMeasure.prod unitUniform) :=
    hQ_mp.prod (MeasurePreserving.id unitUniform)
  rw [baggingMeasure_def]
  exact measurePreserving_pi (fun _ : Fin B ↦ Q.toMeasure.prod unitUniform)
    (fun _ : Fin B ↦ Q.toMeasure.prod unitUniform) (fun _ ↦ hstep)

private lemma measurable_genericBagging_joint [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {A : LearningAlg 𝒳 𝒴} (hAjm : ∀ {k : ℕ},
      Measurable (fun p : (Fin k → 𝒳 × 𝒴) × ℝ × 𝒳 ↦ A p.1 p.2.1 p.2.2))
    {n B : ℕ} (Q : PMF (List (Fin n))) {α : Type*} [MeasurableSpace α]
    {D_of : α → Fin n → 𝒳 × 𝒴} (hD : Measurable D_of)
    {x_of : α → 𝒳} (hx : Measurable x_of) :
    Measurable (fun p : α × BaggingSample n B ↦
      genericBagging (A := A) Q B (D_of p.1) p.2 (x_of p.1)) := by
  simp_rw [genericBagging_apply]
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun b _ ↦ ?_) _
  intro s hs
  have hrew : (fun p : α × BaggingSample n B ↦
      A (bagDataset (D_of p.1) (p.2 b).1) (p.2 b).2 (x_of p.1)) ⁻¹' s =
      ⋃ r : List (Fin n),
        {p : α × BaggingSample n B | (p.2 b).1 = r} ∩
          {p : α × BaggingSample n B |
            A (bagDataset (D_of p.1) r) (p.2 b).2 (x_of p.1) ∈ s} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hp ↦ ⟨(p.2 b).1, rfl, hp⟩, fun ⟨r, hr, hp⟩ ↦ hr ▸ hp⟩
  rw [hrew]
  refine MeasurableSet.iUnion fun r ↦ MeasurableSet.inter ?_ ?_
  · exact (measurable_fst.comp ((measurable_pi_apply b).comp measurable_snd))
      (MeasurableSet.singleton r)
  · have hbag_meas : Measurable (fun p : α × BaggingSample n B ↦
        bagDataset (D_of p.1) r) := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      simp_rw [bagDataset_apply]
      exact (measurable_pi_apply r[j]).comp (hD.comp measurable_fst)
    have hξ_meas : Measurable (fun p : α × BaggingSample n B ↦ (p.2 b).2) :=
      measurable_snd.comp ((measurable_pi_apply b).comp measurable_snd)
    exact (hAjm (k := r.length)).comp
      (hbag_meas.prodMk (hξ_meas.prodMk (hx.comp measurable_fst))) hs

private lemma measurable_genericBagging_abs_sub [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {A : LearningAlg 𝒳 𝒴} (hAjm : ∀ {k : ℕ},
      Measurable (fun p : (Fin k → 𝒳 × 𝒴) × ℝ × 𝒳 ↦ A p.1 p.2.1 p.2.2))
    {n₁ n₂ B : ℕ} (Q₁ : PMF (List (Fin n₁))) (Q₂ : PMF (List (Fin n₂)))
    {α : Type*} [MeasurableSpace α]
    {D₁ : α → Fin n₁ → 𝒳 × 𝒴} (hD₁ : Measurable D₁)
    {D₂ : α → Fin n₂ → 𝒳 × 𝒴} (hD₂ : Measurable D₂)
    {x_of : α → 𝒳} (hx : Measurable x_of) :
    Measurable (fun p : α × (BaggingSample n₁ B × BaggingSample n₂ B) ↦
      |genericBagging (A := A) Q₁ B (D₁ p.1) p.2.1 (x_of p.1) -
        genericBagging (A := A) Q₂ B (D₂ p.1) p.2.2 (x_of p.1)|) := by
  have h1 : Measurable (fun p : α × (BaggingSample n₁ B × BaggingSample n₂ B) ↦
      genericBagging (A := A) Q₁ B (D₁ p.1) p.2.1 (x_of p.1)) :=
    (measurable_genericBagging_joint (fun {k} ↦ hAjm (k := k)) (n := n₁) Q₁ hD₁ hx).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun p : α × (BaggingSample n₁ B × BaggingSample n₂ B) ↦
      genericBagging (A := A) Q₂ B (D₂ p.1) p.2.2 (x_of p.1)) :=
    (measurable_genericBagging_joint (fun {k} ↦ hAjm (k := k)) (n := n₂) Q₂ hD₂ hx).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact continuous_abs.measurable.comp (h1.sub h2)

private lemma integrable_genericBagging_abs_sub [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {A : LearningAlg 𝒳 𝒴} (hAb : IsBoundedAlg A) (hAjm : ∀ {k : ℕ},
      Measurable (fun p : (Fin k → 𝒳 × 𝒴) × ℝ × 𝒳 ↦ A p.1 p.2.1 p.2.2))
    {n₁ n₂ B : ℕ} (hB : 1 ≤ B) (Q₁ : PMF (List (Fin n₁))) (Q₂ : PMF (List (Fin n₂)))
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {D₁ : α → Fin n₁ → 𝒳 × 𝒴} (hD₁ : Measurable D₁)
    {D₂ : α → Fin n₂ → 𝒳 × 𝒴} (hD₂ : Measurable D₂)
    {x_of : α → 𝒳} (hx : Measurable x_of) :
    Integrable (fun p : α × (BaggingSample n₁ B × BaggingSample n₂ B) ↦
      |genericBagging (A := A) Q₁ B (D₁ p.1) p.2.1 (x_of p.1) -
        genericBagging (A := A) Q₂ B (D₂ p.1) p.2.2 (x_of p.1)|)
      (μ.prod ((baggingMeasure Q₁ B).prod (baggingMeasure Q₂ B))) := by
  refine Integrable.of_mem_Icc 0 1
    (measurable_genericBagging_abs_sub (fun {k} ↦ hAjm (k := k))
      Q₁ Q₂ hD₁ hD₂ hx).aemeasurable
    (ae_of_all _ fun p ↦ ⟨abs_nonneg _, ?_⟩)
  have hb1 := genericBagging_mem_Icc hAb hB Q₁ (D₁ p.1) p.2.1 (x_of p.1)
  have hb2 := genericBagging_mem_Icc hAb hB Q₂ (D₂ p.1) p.2.2 (x_of p.1)
  rw [abs_le]
  exact ⟨by linarith [hb1.1, hb2.2], by linarith [hb1.2, hb2.1]⟩

private lemma integral_genericBagging_abs_sub_eq_of_perm [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {A : LearningAlg 𝒳 𝒴} (hAjm : ∀ {k : ℕ},
      Measurable (fun p : (Fin k → 𝒳 × 𝒴) × ℝ × 𝒳 ↦ A p.1 p.2.1 p.2.2))
    {n B : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (Q_prev : PMF (List (Fin (n - 1)))) (P : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P]
    {x_of : 𝒳 × 𝒴 → 𝒳} (hx : Measurable x_of) (i j : Fin n) :
    ∫ p : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample (n - 1) B),
        |genericBagging (A := A) Q B (fun k : Fin n ↦ p.1 (Fin.castSucc k)) p.2.1
            (x_of (p.1 (Fin.last n))) -
          genericBagging (A := A) Q_prev B
            (looDataset (fun k : Fin n ↦ p.1 (Fin.castSucc k)) i) p.2.2
            (x_of (p.1 (Fin.last n)))|
        ∂((Measure.pi fun _ : Fin (n + 1) ↦ P).prod
          ((baggingMeasure Q B).prod (baggingMeasure Q_prev B))) =
      ∫ p : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample (n - 1) B),
        |genericBagging (A := A) Q B (fun k : Fin n ↦ p.1 (Fin.castSucc k)) p.2.1
            (x_of (p.1 (Fin.last n))) -
          genericBagging (A := A) Q_prev B
            (looDataset (fun k : Fin n ↦ p.1 (Fin.castSucc k)) j) p.2.2
            (x_of (p.1 (Fin.last n)))|
        ∂((Measure.pi fun _ : Fin (n + 1) ↦ P).prod
          ((baggingMeasure Q B).prod (baggingMeasure Q_prev B))) := by
  let τ : Equiv.Perm (Fin n) := looPerm j i
  let τ' : Equiv.Perm (Fin (n + 1)) := extendFinLast τ
  let φ₁ : (Fin (n + 1) → 𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ 𝒳 × 𝒴) τ'.symm
  let φ₂ : BaggingSample n B → BaggingSample n B :=
    fun ω₁ b ↦ ((ω₁ b).1.map τ.symm, (ω₁ b).2)
  let Φ : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample (n - 1) B) →
      (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample (n - 1) B) :=
    Prod.map φ₁ (Prod.map φ₂ id)
  have hmp₁ : MeasurePreserving φ₁ (Measure.pi fun _ : Fin (n + 1) ↦ P)
      (Measure.pi fun _ : Fin (n + 1) ↦ P) :=
    measurePreserving_piCongrLeft (fun _ : Fin (n + 1) ↦ P) τ'.symm
  have hmp₂ : MeasurePreserving φ₂ (baggingMeasure Q B) (baggingMeasure Q B) :=
    measurePreserving_mapBagSample hQ τ.symm
  have hmp : MeasurePreserving Φ
      ((Measure.pi fun _ : Fin (n + 1) ↦ P).prod
        ((baggingMeasure Q B).prod (baggingMeasure Q_prev B)))
      ((Measure.pi fun _ : Fin (n + 1) ↦ P).prod
        ((baggingMeasure Q B).prod (baggingMeasure Q_prev B))) :=
    hmp₁.prod (hmp₂.prod (MeasurePreserving.id _))
  let F : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample (n - 1) B) → ℝ :=
    fun p ↦ |genericBagging (A := A) Q B (fun k : Fin n ↦ p.1 (Fin.castSucc k)) p.2.1
        (x_of (p.1 (Fin.last n))) -
      genericBagging (A := A) Q_prev B
        (looDataset (fun k : Fin n ↦ p.1 (Fin.castSucc k)) i) p.2.2
        (x_of (p.1 (Fin.last n)))|
  have hD_cast : Measurable (fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦ fun k : Fin n ↦ Z (Fin.castSucc k)) :=
    measurable_pi_iff.mpr fun k ↦
      measurable_pi_apply (X := fun _ : Fin (n + 1) ↦ 𝒳 × 𝒴) (Fin.castSucc k)
  have hx_last : Measurable (fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦ x_of (Z (Fin.last n))) :=
    hx.comp (measurable_pi_apply (X := fun _ : Fin (n + 1) ↦ 𝒳 × 𝒴) (Fin.last n))
  have hF_meas : Measurable F := by
    dsimp only [F]
    refine measurable_genericBagging_abs_sub (fun {k} ↦ hAjm (k := k)) (B := B) Q Q_prev
      (D₂ := fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦ looDataset (fun k : Fin n ↦ Z (Fin.castSucc k)) i)
      (x_of := fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦ x_of (Z (Fin.last n)))
      hD_cast ?_ hx_last
    refine measurable_pi_iff.mpr fun k ↦ ?_
    simp_rw [looDataset_apply]
    exact measurable_pi_apply (looIndex i k).castSucc
  have hcomp : ∀ p, F (Φ p) =
      |genericBagging (A := A) Q B (fun k : Fin n ↦ p.1 (Fin.castSucc k)) p.2.1
          (x_of (p.1 (Fin.last n))) -
        genericBagging (A := A) Q_prev B
          (looDataset (fun k : Fin n ↦ p.1 (Fin.castSucc k)) j) p.2.2
          (x_of (p.1 (Fin.last n)))| := by
    intro p
    have hφ1_apply : ∀ idx : Fin (n + 1), φ₁ p.1 idx = p.1 (τ' idx) := by
      intro idx
      dsimp only [φ₁]
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      simp
    have hlast : φ₁ p.1 (Fin.last n) = p.1 (Fin.last n) := by
      rw [hφ1_apply, extendFinLast_last]
    have hD_eq : (fun k : Fin n ↦ φ₁ p.1 (Fin.castSucc k)) =
        (fun k : Fin n ↦ p.1 (Fin.castSucc k)) ∘ τ := by
      funext k
      dsimp only [Function.comp_apply]
      rw [hφ1_apply, extendFinLast_castSucc]
    have hD_cancel : ((fun k : Fin n ↦ p.1 (Fin.castSucc k)) ∘ τ) ∘ τ.symm =
        fun k : Fin n ↦ p.1 (Fin.castSucc k) := by
      funext k; simp
    have hbag1 : genericBagging (A := A) Q B (fun k : Fin n ↦ φ₁ p.1 (Fin.castSucc k))
        (φ₂ p.2.1) (x_of (φ₁ p.1 (Fin.last n))) =
        genericBagging (A := A) Q B (fun k : Fin n ↦ p.1 (Fin.castSucc k)) p.2.1
          (x_of (p.1 (Fin.last n))) := by
      rw [hD_eq, hlast]
      simp only [genericBagging_apply, φ₂]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [alg_bagDataset_map_perm A ((fun k : Fin n ↦ p.1 (Fin.castSucc k)) ∘ τ)
        (p.2.1 b).1 τ.symm (p.2.1 b).2 (x_of (p.1 (Fin.last n))), hD_cancel]
    have hbag2 : genericBagging (A := A) Q_prev B
        (looDataset (fun k : Fin n ↦ φ₁ p.1 (Fin.castSucc k)) i) p.2.2
        (x_of (φ₁ p.1 (Fin.last n))) =
        genericBagging (A := A) Q_prev B
          (looDataset (fun k : Fin n ↦ p.1 (Fin.castSucc k)) j) p.2.2
          (x_of (p.1 (Fin.last n))) := by
      rw [hD_eq, hlast]
      congr 1
      exact looDataset_comp_looPerm (fun k : Fin n ↦ p.1 (Fin.castSucc k)) j i
    change |genericBagging (A := A) Q B (fun k : Fin n ↦ φ₁ p.1 (Fin.castSucc k)) (φ₂ p.2.1)
        (x_of (φ₁ p.1 (Fin.last n))) -
      genericBagging (A := A) Q_prev B
        (looDataset (fun k : Fin n ↦ φ₁ p.1 (Fin.castSucc k)) i) p.2.2
        (x_of (φ₁ p.1 (Fin.last n)))| = _
    rw [hbag1, hbag2]
  have hcomp_fun : (fun p ↦ F (Φ p)) =
      fun p ↦ |genericBagging (A := A) Q B (fun k : Fin n ↦ p.1 (Fin.castSucc k)) p.2.1
          (x_of (p.1 (Fin.last n))) -
        genericBagging (A := A) Q_prev B
          (looDataset (fun k : Fin n ↦ p.1 (Fin.castSucc k)) j) p.2.2
          (x_of (p.1 (Fin.last n)))| :=
    funext hcomp
  rw [← hcomp_fun]
  exact (integral_comp_of_measurePreserving hmp hF_meas).symm

private lemma integral_genericBagging_abs_sub_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {A : LearningAlg 𝒳 𝒴} (hAb : IsBoundedAlg A) (hAjm : ∀ {k : ℕ},
      Measurable (fun p : (Fin k → 𝒳 × 𝒴) × ℝ × 𝒳 ↦ A p.1 p.2.1 p.2.2))
    {n B : ℕ} (hB : 1 ≤ B) {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hQnd : IsNondegenerateResampling Q) (P : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P]
    {x_of : 𝒳 × 𝒴 → 𝒳} (hx : Measurable x_of) (i : Fin n) :
    ∫ p : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample (n - 1) B),
        |genericBagging (A := A) Q B (fun k : Fin n ↦ p.1 (Fin.castSucc k)) p.2.1
            (x_of (p.1 (Fin.last n))) -
          genericBagging (A := A)
            (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one) B
            (looDataset (fun k : Fin n ↦ p.1 (Fin.castSucc k)) i) p.2.2
            (x_of (p.1 (Fin.last n)))|
        ∂((Measure.pi fun _ : Fin (n + 1) ↦ P).prod
          ((baggingMeasure Q B).prod
            (baggingMeasure (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one) B))) ≤
      predictionStabilityLevel Q B := by
  have hn := hQnd.nat_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set Q_prev := condResampling Q hQ hn hQnd.inclusionProb_lt_one
  set μZ := Measure.pi fun _ : Fin (n + 1) ↦ P
  set μΩ := (baggingMeasure Q B).prod (baggingMeasure Q_prev B)
  let I : Fin n → ℝ := fun j ↦ ∫ p : (Fin (n + 1) → 𝒳 × 𝒴) ×
      (BaggingSample n B × BaggingSample (n - 1) B),
      |genericBagging (A := A) Q B (fun k : Fin n ↦ p.1 (Fin.castSucc k)) p.2.1
          (x_of (p.1 (Fin.last n))) -
        genericBagging (A := A) Q_prev B
          (looDataset (fun k : Fin n ↦ p.1 (Fin.castSucc k)) j) p.2.2
          (x_of (p.1 (Fin.last n)))| ∂(μZ.prod μΩ)
  have hI_eq : ∀ j : Fin n, I i = I j :=
    integral_genericBagging_abs_sub_eq_of_perm (fun {k} ↦ hAjm (k := k)) hQ Q_prev P hx i
  have havg_eq : I i = (n : ℝ)⁻¹ * ∑ j : Fin n, I j := by
    simp_rw [← hI_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hloo_meas : ∀ j : Fin n, Measurable (fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦
      looDataset (fun k : Fin n ↦ Z (Fin.castSucc k)) j) := by
    intro j
    refine measurable_pi_iff.mpr fun k ↦ ?_
    simp_rw [looDataset_apply]
    exact measurable_pi_apply (looIndex j k).castSucc
  have hinner : ∀ j : Fin n, I j = ∫ Z : Fin (n + 1) → 𝒳 × 𝒴,
      (∫ ω : BaggingSample n B × BaggingSample (n - 1) B,
        |genericBagging (A := A) Q B (fun k : Fin n ↦ Z (Fin.castSucc k)) ω.1
            (x_of (Z (Fin.last n))) -
          genericBagging (A := A) Q_prev B
            (looDataset (fun k : Fin n ↦ Z (Fin.castSucc k)) j) ω.2
            (x_of (Z (Fin.last n)))| ∂μΩ) ∂μZ := by
    intro j
    exact integral_prod (fun p : (Fin (n + 1) → 𝒳 × 𝒴) ×
        (BaggingSample n B × BaggingSample (n - 1) B) ↦
        |genericBagging (A := A) Q B (fun k : Fin n ↦ p.1 (Fin.castSucc k)) p.2.1
            (x_of (p.1 (Fin.last n))) -
          genericBagging (A := A) Q_prev B
            (looDataset (fun k : Fin n ↦ p.1 (Fin.castSucc k)) j) p.2.2
            (x_of (p.1 (Fin.last n)))|)
      (integrable_genericBagging_abs_sub hAb (fun {k} ↦ hAjm (k := k))
        hB Q Q_prev μZ
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Fin.castSucc k))
        (hloo_meas j)
        (hx.comp (measurable_pi_apply (a := Fin.last n))))
  have hint_inner : ∀ j ∈ Finset.univ, Integrable (fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦
      ∫ ω : BaggingSample n B × BaggingSample (n - 1) B,
        |genericBagging (A := A) Q B (fun k : Fin n ↦ Z (Fin.castSucc k)) ω.1
            (x_of (Z (Fin.last n))) -
          genericBagging (A := A) Q_prev B
            (looDataset (fun k : Fin n ↦ Z (Fin.castSucc k)) j) ω.2
            (x_of (Z (Fin.last n)))| ∂μΩ) μZ := by
    intro j _
    exact (integrable_genericBagging_abs_sub hAb (fun {k} ↦ hAjm (k := k)) hB Q Q_prev μZ
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Fin.castSucc k))
      (hloo_meas j)
      (hx.comp (measurable_pi_apply (a := Fin.last n)))).integral_prod_left
  have hexp := (isBaggingExpectationStable_iff _ _ _ _ _).mp
    (genericBagging_isBaggingExpectationStable hAb
      (IsJointlyMeasurableAlg.isSeedMeasurable fun {k} ↦ hAjm (k := k)) hB hQ hQnd)
  change I i ≤ predictionStabilityLevel Q B
  rw [havg_eq]
  simp_rw [hinner]
  rw [← integral_finsetSum Finset.univ hint_inner, ← integral_const_mul]
  calc ∫ Z : Fin (n + 1) → 𝒳 × 𝒴, (n : ℝ)⁻¹ * ∑ j : Fin n,
        ∫ ω : BaggingSample n B × BaggingSample (n - 1) B,
          |genericBagging (A := A) Q B (fun k : Fin n ↦ Z (Fin.castSucc k)) ω.1
              (x_of (Z (Fin.last n))) -
            genericBagging (A := A) Q_prev B
              (looDataset (fun k : Fin n ↦ Z (Fin.castSucc k)) j) ω.2
              (x_of (Z (Fin.last n)))| ∂μΩ ∂μZ
      ≤ ∫ _Z : Fin (n + 1) → 𝒳 × 𝒴, predictionStabilityLevel Q B ∂μZ :=
        integral_mono ((integrable_finsetSum Finset.univ hint_inner).const_mul _)
          (integrable_const _)
          (fun Z ↦ hexp (fun k : Fin n ↦ Z (Fin.castSucc k)) (x_of (Z (Fin.last n))))
    _ = predictionStabilityLevel Q B := by simp [probReal_univ]

/-- Random hypothesis stability at level `L * β_{n,m,B}` for finite-`B` generic bagging of any
`[0, 1]`-bounded algorithm with respect to any loss `ℓ` that is `L`-Lipschitz in its first
argument on `[0, 1]`. -/
theorem genericBagging_isRandomHypothesisStable [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P]
    {A : LearningAlg 𝒳 𝒴} (hAb : IsBoundedAlg A) (hAjm : IsJointlyMeasurableAlg A)
    {n B : ℕ} (hB : 1 ≤ B) {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hQnd : IsNondegenerateResampling Q) {L : ℝ} (hL : 0 ≤ L) {ℓ : ℝ → 𝒴 → ℝ}
    (hℓ : ∀ y₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y : 𝒴,
      |ℓ y₁ y - ℓ y₂ y| ≤ L * |y₁ - y₂|)
    (hℓm : Measurable (Function.uncurry ℓ)) :
    IsRandomHypothesisStable P ℓ A Q
      (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one) B
      (L * predictionStabilityLevel Q B) := by
  rw [isRandomHypothesisStable_iff]
  intro i
  set Q_prev := condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one
  set μ := (Measure.pi fun _ : Fin (n + 1) ↦ P).prod
    ((baggingMeasure Q B).prod (baggingMeasure Q_prev B))
  let f₁ : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample (n - 1) B) → ℝ :=
    fun p ↦ genericBagging (A := A) Q B (fun j : Fin n ↦ p.1 (Fin.castSucc j)) p.2.1
      (p.1 (Fin.last n)).1
  let f₂ : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample (n - 1) B) → ℝ :=
    fun p ↦ genericBagging (A := A) Q_prev B
      (looDataset (fun j : Fin n ↦ p.1 (Fin.castSucc j)) i) p.2.2
      (p.1 (Fin.last n)).1
  have hD_cast : Measurable (fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦ fun j : Fin n ↦ Z (Fin.castSucc j)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Fin.castSucc k)
  have hx_last : Measurable (fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦ (Z (Fin.last n)).1) :=
    measurable_fst.comp (measurable_pi_apply (a := Fin.last n))
  have hloo_meas : Measurable (fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦
      looDataset (fun j : Fin n ↦ Z (Fin.castSucc j)) i) := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    simp_rw [looDataset_apply]
    exact measurable_pi_apply (looIndex i k).castSucc
  have hf₁_meas : Measurable f₁ :=
    (measurable_genericBagging_joint (fun {k} ↦ hAjm (k := k)) (n := n) Q
      hD_cast hx_last).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hf₂_meas : Measurable f₂ :=
    (measurable_genericBagging_joint (fun {k} ↦ hAjm (k := k)) (n := n - 1) Q_prev
      hloo_meas hx_last).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hy_meas : Measurable
      (fun p : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample (n - 1) B) ↦
        (p.1 (Fin.last n)).2) :=
    measurable_snd.comp ((measurable_pi_apply (a := Fin.last n)).comp measurable_fst)
  have hint_lhs : Integrable
      (fun p : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample (n - 1) B) ↦
        |ℓ (f₁ p) (p.1 (Fin.last n)).2 - ℓ (f₂ p) (p.1 (Fin.last n)).2|) μ := by
    refine Integrable.of_mem_Icc 0 L
      (continuous_abs.measurable.comp
        ((hℓm.comp (hf₁_meas.prodMk hy_meas)).sub
          (hℓm.comp (hf₂_meas.prodMk hy_meas)))).aemeasurable
      (ae_of_all _ fun p ↦ ⟨abs_nonneg _, ?_⟩)
    have hb1 := genericBagging_mem_Icc hAb hB Q
      (fun j : Fin n ↦ p.1 (Fin.castSucc j)) p.2.1 (p.1 (Fin.last n)).1
    have hb2 := genericBagging_mem_Icc hAb hB Q_prev
      (looDataset (fun j : Fin n ↦ p.1 (Fin.castSucc j)) i) p.2.2 (p.1 (Fin.last n)).1
    have hdiff : |f₁ p - f₂ p| ≤ 1 := by
      rw [abs_le]; exact ⟨by linarith [hb1.1, hb2.2], by linarith [hb1.2, hb2.1]⟩
    exact (hℓ (f₁ p) hb1 (f₂ p) hb2 (p.1 (Fin.last n)).2).trans
      ((mul_le_mul_of_nonneg_left hdiff hL).trans_eq (mul_one L))
  have hint_rhs : Integrable (fun p ↦ L * |f₁ p - f₂ p|) μ :=
    (integrable_genericBagging_abs_sub hAb (fun {k} ↦ hAjm (k := k)) hB Q Q_prev _
      hD_cast hloo_meas hx_last).const_mul L
  calc ∫ p, |ℓ (f₁ p) (p.1 (Fin.last n)).2 - ℓ (f₂ p) (p.1 (Fin.last n)).2| ∂μ
      ≤ ∫ p, L * |f₁ p - f₂ p| ∂μ := integral_mono hint_lhs hint_rhs fun p ↦
        hℓ (f₁ p) (genericBagging_mem_Icc hAb hB Q
            (fun j : Fin n ↦ p.1 (Fin.castSucc j)) p.2.1 (p.1 (Fin.last n)).1)
          (f₂ p) (genericBagging_mem_Icc hAb hB Q_prev
            (looDataset (fun j : Fin n ↦ p.1 (Fin.castSucc j)) i) p.2.2 (p.1 (Fin.last n)).1)
          (p.1 (Fin.last n)).2
    _ = L * ∫ p, |f₁ p - f₂ p| ∂μ := integral_const_mul _ _
    _ ≤ L * predictionStabilityLevel Q B := mul_le_mul_of_nonneg_left
        (integral_genericBagging_abs_sub_le hAb (fun {k} ↦ hAjm (k := k))
          hB hQ hQnd P measurable_fst i) hL

/-- Random replace-one hypothesis stability at level `2 * L * β_{n,m,B}` for finite-`B` generic
bagging of any `[0, 1]`-bounded algorithm with respect to any loss `ℓ` that is `L`-Lipschitz in its
first argument on `[0, 1]`. -/
theorem genericBagging_isReplaceOneHypothesisStable [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P]
    {A : LearningAlg 𝒳 𝒴} (hAb : IsBoundedAlg A) (hAjm : IsJointlyMeasurableAlg A)
    {n B : ℕ} (hB : 1 ≤ B) {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hQnd : IsNondegenerateResampling Q) {L : ℝ} (hL : 0 ≤ L) {ℓ : ℝ → 𝒴 → ℝ}
    (hℓ : ∀ y₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y : 𝒴,
      |ℓ y₁ y - ℓ y₂ y| ≤ L * |y₁ - y₂|) :
    IsReplaceOneHypothesisStable P ℓ A Q B (2 * L * predictionStabilityLevel Q B) := by
  rw [isReplaceOneHypothesisStable_iff]
  intro i x y
  set Q_prev := condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one
  set μZ := Measure.pi fun _ : Fin (n + 1) ↦ P
  set ν := baggingMeasure Q B
  set ν' := baggingMeasure Q_prev B
  set μ₂ := μZ.prod (ν.prod ν)
  set μ₃ := μ₂.prod ν'
  let f₁ : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample n B) → ℝ :=
    fun p ↦ genericBagging (A := A) Q B (fun j : Fin n ↦ p.1 (Fin.castSucc j)) p.2.1 x
  let f₂ : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample n B) → ℝ :=
    fun p ↦ genericBagging (A := A) Q B
      (replaceOneDataset (fun j : Fin n ↦ p.1 (Fin.castSucc j)) i (p.1 (Fin.last n))) p.2.2 x
  let f₃ : (Fin (n + 1) → 𝒳 × 𝒴) × BaggingSample (n - 1) B → ℝ :=
    fun q ↦ genericBagging (A := A) Q_prev B
      (looDataset (fun j : Fin n ↦ q.1 (Fin.castSucc j)) i) q.2 x
  have hD_cast : Measurable (fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦ fun j : Fin n ↦ Z (Fin.castSucc j)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Fin.castSucc k)
  have hloo_meas : Measurable (fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦
      looDataset (fun j : Fin n ↦ Z (Fin.castSucc j)) i) := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    simp_rw [looDataset_apply]
    exact measurable_pi_apply (looIndex i k).castSucc
  have hf₁_meas : Measurable f₁ :=
    (measurable_genericBagging_joint (fun {k} ↦ hAjm (k := k)) (n := n) Q
      hD_cast measurable_const).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hrep_meas : Measurable (fun Z : Fin (n + 1) → 𝒳 × 𝒴 ↦
      replaceOneDataset (fun j : Fin n ↦ Z (Fin.castSucc j)) i (Z (Fin.last n))) := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    simp only [replaceOneDataset_apply]
    by_cases hk : k = i
    · subst hk
      simpa using measurable_pi_apply (a := Fin.last n)
    · simpa [Function.update_of_ne hk] using measurable_pi_apply (Fin.castSucc k)
  have hf₂_meas : Measurable f₂ :=
    (measurable_genericBagging_joint (fun {k} ↦ hAjm (k := k)) (n := n) Q hrep_meas
      measurable_const).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hf₃_meas : Measurable f₃ :=
    measurable_genericBagging_joint (fun {k} ↦ hAjm (k := k)) (n := n - 1) Q_prev
      hloo_meas measurable_const
  have hcont_ℓ : Continuous (fun t : ℝ ↦ ℓ (Set.projIcc 0 1 zero_le_one t) y) := by
    rw [Metric.continuous_iff]
    intro a ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun b hab ↦ ?_⟩
    rw [Real.dist_eq] at hab ⊢
    have hproj : |(Set.projIcc (0 : ℝ) 1 zero_le_one b : ℝ) -
        (Set.projIcc (0 : ℝ) 1 zero_le_one a : ℝ)| ≤ |b - a| :=
      Set.abs_projIcc_sub_projIcc zero_le_one
    calc |ℓ (Set.projIcc 0 1 zero_le_one b) y - ℓ (Set.projIcc 0 1 zero_le_one a) y|
        ≤ L * |(Set.projIcc (0 : ℝ) 1 zero_le_one b : ℝ) -
            (Set.projIcc (0 : ℝ) 1 zero_le_one a : ℝ)| :=
          hℓ _ (Set.projIcc 0 1 zero_le_one b).2 _ (Set.projIcc 0 1 zero_le_one a).2 y
      _ ≤ L * |b - a| := mul_le_mul_of_nonneg_left hproj hL
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hab.le hL
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  have hℓ_eq_proj : ∀ p, |ℓ (f₁ p) y - ℓ (f₂ p) y| =
      |ℓ (Set.projIcc 0 1 zero_le_one (f₁ p)) y -
        ℓ (Set.projIcc 0 1 zero_le_one (f₂ p)) y| := by
    intro p
    have hb1 := genericBagging_mem_Icc hAb hB Q
      (fun j : Fin n ↦ p.1 (Fin.castSucc j)) p.2.1 x
    have hb2 := genericBagging_mem_Icc hAb hB Q
      (replaceOneDataset (fun j : Fin n ↦ p.1 (Fin.castSucc j)) i (p.1 (Fin.last n))) p.2.2 x
    rw [Set.projIcc_of_mem zero_le_one hb1, Set.projIcc_of_mem zero_le_one hb2]
  have hint_lhs : Integrable (fun p ↦ |ℓ (f₁ p) y - ℓ (f₂ p) y|) μ₂ := by
    simp_rw [hℓ_eq_proj]
    refine Integrable.of_mem_Icc 0 L
      (continuous_abs.measurable.comp
        ((hcont_ℓ.measurable.comp hf₁_meas).sub
          (hcont_ℓ.measurable.comp hf₂_meas))).aemeasurable
      (ae_of_all _ fun p ↦ ⟨abs_nonneg _, ?_⟩)
    rw [← hℓ_eq_proj p]
    have hb1 := genericBagging_mem_Icc hAb hB Q
      (fun j : Fin n ↦ p.1 (Fin.castSucc j)) p.2.1 x
    have hb2 := genericBagging_mem_Icc hAb hB Q
      (replaceOneDataset (fun j : Fin n ↦ p.1 (Fin.castSucc j)) i (p.1 (Fin.last n))) p.2.2 x
    have hdiff : |f₁ p - f₂ p| ≤ 1 := by
      rw [abs_le]; exact ⟨by linarith [hb1.1, hb2.2], by linarith [hb1.2, hb2.1]⟩
    exact (hℓ (f₁ p) hb1 (f₂ p) hb2 y).trans
      ((mul_le_mul_of_nonneg_left hdiff hL).trans_eq (mul_one L))
  have hint_t1 : Integrable (fun q : ((Fin (n + 1) → 𝒳 × 𝒴) ×
      (BaggingSample n B × BaggingSample n B)) × BaggingSample (n - 1) B ↦
      |f₁ q.1 - f₃ (q.1.1, q.2)|) μ₃ := by
    refine Integrable.of_mem_Icc 0 1
      (continuous_abs.measurable.comp
        ((hf₁_meas.comp measurable_fst).sub
          (hf₃_meas.comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).aemeasurable
      (ae_of_all _ fun q ↦ ⟨abs_nonneg _, ?_⟩)
    have hb1 := genericBagging_mem_Icc hAb hB Q
      (fun j : Fin n ↦ q.1.1 (Fin.castSucc j)) q.1.2.1 x
    have hb3 := genericBagging_mem_Icc hAb hB Q_prev
      (looDataset (fun j : Fin n ↦ q.1.1 (Fin.castSucc j)) i) q.2 x
    rw [abs_le]; exact ⟨by linarith [hb1.1, hb3.2], by linarith [hb1.2, hb3.1]⟩
  have hint_t2 : Integrable (fun q : ((Fin (n + 1) → 𝒳 × 𝒴) ×
      (BaggingSample n B × BaggingSample n B)) × BaggingSample (n - 1) B ↦
      |f₂ q.1 - f₃ (q.1.1, q.2)|) μ₃ := by
    refine Integrable.of_mem_Icc 0 1
      (continuous_abs.measurable.comp
        ((hf₂_meas.comp measurable_fst).sub
          (hf₃_meas.comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).aemeasurable
      (ae_of_all _ fun q ↦ ⟨abs_nonneg _, ?_⟩)
    have hb2 := genericBagging_mem_Icc hAb hB Q
      (replaceOneDataset (fun j : Fin n ↦ q.1.1 (Fin.castSucc j)) i (q.1.1 (Fin.last n)))
      q.1.2.2 x
    have hb3 := genericBagging_mem_Icc hAb hB Q_prev
      (looDataset (fun j : Fin n ↦ q.1.1 (Fin.castSucc j)) i) q.2 x
    rw [abs_le]; exact ⟨by linarith [hb2.1, hb3.2], by linarith [hb2.2, hb3.1]⟩
  let π₁ : ((Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample n B)) ×
      BaggingSample (n - 1) B →
      ((Fin (n + 1) → 𝒳 × 𝒴) × BaggingSample n B) × BaggingSample (n - 1) B :=
    fun q ↦ ((q.1.1, q.1.2.1), q.2)
  have hmp_π₁ : MeasurePreserving π₁ μ₃ ((μZ.prod ν).prod ν') :=
    ((MeasurePreserving.id μZ).prod (measurePreserving_fst (μ := ν) (ν := ν))).prod
      (MeasurePreserving.id ν')
  let σSwap : Equiv.Perm (Fin (n + 1)) := Equiv.swap (Fin.castSucc i) (Fin.last n)
  let φZ : (Fin (n + 1) → 𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ 𝒳 × 𝒴) σSwap
  let π₂ : ((Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample n B)) ×
      BaggingSample (n - 1) B →
      ((Fin (n + 1) → 𝒳 × 𝒴) × BaggingSample n B) × BaggingSample (n - 1) B :=
    fun q ↦ ((φZ q.1.1, q.1.2.2), q.2)
  have hmp_φZ : MeasurePreserving φZ μZ μZ :=
    measurePreserving_piCongrLeft (fun _ : Fin (n + 1) ↦ P) σSwap
  have hmp_π₂ : MeasurePreserving π₂ μ₃ ((μZ.prod ν).prod ν') :=
    (hmp_φZ.prod (measurePreserving_snd (μ := ν) (ν := ν))).prod (MeasurePreserving.id ν')
  let G' : ((Fin (n + 1) → 𝒳 × 𝒴) × BaggingSample n B) × BaggingSample (n - 1) B → ℝ :=
    fun r ↦ |genericBagging (A := A) Q B (fun j : Fin n ↦ r.1.1 (Fin.castSucc j)) r.1.2 x -
      genericBagging (A := A) Q_prev B
        (looDataset (fun j : Fin n ↦ r.1.1 (Fin.castSucc j)) i) r.2 x|
  have hG'_meas : Measurable G' := by
    have h1 : Measurable (fun r : ((Fin (n + 1) → 𝒳 × 𝒴) × BaggingSample n B) ×
        BaggingSample (n - 1) B ↦
        genericBagging (A := A) Q B (fun j : Fin n ↦ r.1.1 (Fin.castSucc j)) r.1.2 x) :=
      (measurable_genericBagging_joint (fun {k} ↦ hAjm (k := k)) (n := n) Q
        hD_cast measurable_const).comp measurable_fst
    have h2 : Measurable (fun r : ((Fin (n + 1) → 𝒳 × 𝒴) × BaggingSample n B) ×
        BaggingSample (n - 1) B ↦
        genericBagging (A := A) Q_prev B
          (looDataset (fun j : Fin n ↦ r.1.1 (Fin.castSucc j)) i) r.2 x) :=
      (measurable_genericBagging_joint (fun {k} ↦ hAjm (k := k)) (n := n - 1) Q_prev
        hloo_meas measurable_const).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact continuous_abs.measurable.comp (h1.sub h2)
  have hG'_π₂ : ∀ q, G' (π₂ q) = |f₂ q.1 - f₃ (q.1.1, q.2)| := by
    intro q
    have hφZ_apply : ∀ idx : Fin (n + 1), φZ q.1.1 idx = q.1.1 (σSwap.symm idx) := by
      intro idx
      dsimp only [φZ]
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      simp
    have hD_rep : (fun j : Fin n ↦ φZ q.1.1 (Fin.castSucc j)) =
        replaceOneDataset (fun j : Fin n ↦ q.1.1 (Fin.castSucc j)) i (q.1.1 (Fin.last n)) := by
      ext j : 1
      rw [hφZ_apply, replaceOneDataset_apply]
      by_cases hji : j = i
      · subst hji
        simp [σSwap]
      · have hne1 : Fin.castSucc j ≠ Fin.castSucc i := fun h ↦ hji (Fin.castSucc_inj.mp h)
        have hne2 : Fin.castSucc j ≠ Fin.last n := Fin.castSucc_ne_last j
        simp [σSwap, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Function.update_of_ne hji]
    dsimp only [G', π₂, f₂, f₃]
    rw [hD_rep, looDataset_replaceOneDataset]
  have hlift_lhs : ∫ p, |ℓ (f₁ p) y - ℓ (f₂ p) y| ∂μ₂ =
      ∫ q, |ℓ (f₁ q.1) y - ℓ (f₂ q.1) y| ∂μ₃ := by
    have hmp0 : MeasurePreserving (Prod.fst :
        ((Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample n B)) ×
        BaggingSample (n - 1) B → _) μ₃ μ₂ :=
      measurePreserving_fst (μ := μ₂) (ν := ν')
    have hf_meas : Measurable (fun p ↦ |ℓ (f₁ p) y - ℓ (f₂ p) y|) := by
      have heq : (fun p ↦ |ℓ (f₁ p) y - ℓ (f₂ p) y|) =
          fun p ↦ |ℓ (Set.projIcc 0 1 zero_le_one (f₁ p)) y -
            ℓ (Set.projIcc 0 1 zero_le_one (f₂ p)) y| := funext hℓ_eq_proj
      rw [heq]
      exact continuous_abs.measurable.comp
        ((hcont_ℓ.measurable.comp hf₁_meas).sub (hcont_ℓ.measurable.comp hf₂_meas))
    exact (integral_comp_of_measurePreserving hmp0 hf_meas).symm
  have hG'_bound : ∫ r, G' r ∂((μZ.prod ν).prod ν') ≤ predictionStabilityLevel Q B := by
    have hG'_int : Integrable G' ((μZ.prod ν).prod ν') := by
      refine Integrable.of_mem_Icc 0 1 hG'_meas.aemeasurable (ae_of_all _ fun r ↦ ?_)
      have hb1 := genericBagging_mem_Icc hAb hB Q
        (fun j : Fin n ↦ r.1.1 (Fin.castSucc j)) r.1.2 x
      have hb2 := genericBagging_mem_Icc hAb hB Q_prev
        (looDataset (fun j : Fin n ↦ r.1.1 (Fin.castSucc j)) i) r.2 x
      refine ⟨abs_nonneg _, ?_⟩
      rw [abs_le]; exact ⟨by linarith [hb1.1, hb2.2], by linarith [hb1.2, hb2.1]⟩
    have hG_int : Integrable (fun r : (Fin (n + 1) → 𝒳 × 𝒴) ×
        (BaggingSample n B × BaggingSample (n - 1) B) ↦ G' ((r.1, r.2.1), r.2.2))
        (μZ.prod (ν.prod ν')) :=
      integrable_genericBagging_abs_sub hAb (fun {k} ↦ hAjm (k := k)) hB Q Q_prev _
        hD_cast hloo_meas measurable_const
    have hfub : ∫ r, G' r ∂((μZ.prod ν).prod ν') =
        ∫ r : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample (n - 1) B),
          G' ((r.1, r.2.1), r.2.2) ∂(μZ.prod (ν.prod ν')) := by
      rw [integral_prod _ hG'_int, integral_prod _ hG'_int.integral_prod_left,
        integral_prod _ hG_int]
      refine integral_congr_ae (ae_of_all _ fun Z ↦ ?_)
      dsimp only
      have hZ_int : Integrable (fun r' : BaggingSample n B × BaggingSample (n - 1) B ↦
          G' ((Z, r'.1), r'.2)) (ν.prod ν') := by
        refine Integrable.of_mem_Icc 0 1
          (hG'_meas.comp
            ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
          (ae_of_all _ fun r' ↦ ?_)
        have hb1 := genericBagging_mem_Icc hAb hB Q
          (fun j : Fin n ↦ Z (Fin.castSucc j)) r'.1 x
        have hb2 := genericBagging_mem_Icc hAb hB Q_prev
          (looDataset (fun j : Fin n ↦ Z (Fin.castSucc j)) i) r'.2 x
        refine ⟨abs_nonneg _, ?_⟩
        rw [abs_le]; exact ⟨by linarith [hb1.1, hb2.2], by linarith [hb1.2, hb2.1]⟩
      rw [integral_prod _ hZ_int]
    rw [hfub]
    exact integral_genericBagging_abs_sub_le hAb (fun {k} ↦ hAjm (k := k))
      hB hQ hQnd P measurable_const i
  calc ∫ p, |ℓ (f₁ p) y - ℓ (f₂ p) y| ∂μ₂
      = ∫ q, |ℓ (f₁ q.1) y - ℓ (f₂ q.1) y| ∂μ₃ := hlift_lhs
    _ ≤ ∫ q, L * (|f₁ q.1 - f₃ (q.1.1, q.2)| + |f₂ q.1 - f₃ (q.1.1, q.2)|) ∂μ₃ := by
        refine integral_mono
          (hint_lhs.comp_fst (ν := ν'))
          ((hint_t1.add hint_t2).const_mul L) fun q ↦ ?_
        have hb1 := genericBagging_mem_Icc hAb hB Q
          (fun j : Fin n ↦ q.1.1 (Fin.castSucc j)) q.1.2.1 x
        have hb2 := genericBagging_mem_Icc hAb hB Q
          (replaceOneDataset (fun j : Fin n ↦ q.1.1 (Fin.castSucc j)) i (q.1.1 (Fin.last n)))
          q.1.2.2 x
        have htri := abs_sub (f₁ q.1 - f₃ (q.1.1, q.2)) (f₂ q.1 - f₃ (q.1.1, q.2))
        rw [show (f₁ q.1 - f₃ (q.1.1, q.2)) - (f₂ q.1 - f₃ (q.1.1, q.2)) =
          f₁ q.1 - f₂ q.1 by ring] at htri
        exact (hℓ (f₁ q.1) hb1 (f₂ q.1) hb2 y).trans (mul_le_mul_of_nonneg_left htri hL)
    _ = L * ((∫ q, |f₁ q.1 - f₃ (q.1.1, q.2)| ∂μ₃) +
          (∫ q, |f₂ q.1 - f₃ (q.1.1, q.2)| ∂μ₃)) := by
        rw [integral_const_mul, integral_add hint_t1 hint_t2]
    _ = L * ((∫ r, G' r ∂((μZ.prod ν).prod ν')) + (∫ r, G' r ∂((μZ.prod ν).prod ν'))) := by
        have heq1 : (∫ q, |f₁ q.1 - f₃ (q.1.1, q.2)| ∂μ₃) = ∫ r, G' r ∂((μZ.prod ν).prod ν') :=
          integral_comp_of_measurePreserving hmp_π₁ hG'_meas
        have heq2 : (∫ q, |f₂ q.1 - f₃ (q.1.1, q.2)| ∂μ₃) = ∫ r, G' r ∂((μZ.prod ν).prod ν') := by
          simp_rw [← hG'_π₂]
          exact integral_comp_of_measurePreserving hmp_π₂ hG'_meas
        rw [heq1, heq2]
    _ ≤ 2 * L * predictionStabilityLevel Q B := by
        nlinarith [hG'_bound, predictionStabilityLevel_nonneg Q B]

end LossAndReplaceOneStability

section IntendedDomainNonVacuity

private noncomputable def clippedSeedAlg : LearningAlg ℝ ℝ :=
  fun D ξ x ↦ Set.projIcc 0 1 zero_le_one ((∑ j, (D j).2) + ξ + x)

private lemma clippedSeedAlg_isBoundedAlg : IsBoundedAlg clippedSeedAlg := by
  rw [isBoundedAlg_iff]; intro k D ξ x; exact (Set.projIcc 0 1 zero_le_one _).2

private lemma clippedSeedAlg_isJointlyMeasurableAlg : IsJointlyMeasurableAlg clippedSeedAlg := by
  rw [isJointlyMeasurableAlg_iff]; intro k
  exact (continuous_subtype_val.comp continuous_projIcc).measurable.comp
    (((Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)).add
      (measurable_fst.comp measurable_snd)).add (measurable_snd.comp measurable_snd))

private noncomputable def uniformFin2 : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞)) (by rw [Fin.sum_univ_two, ENNReal.add_halves])

private noncomputable def uniformSingletonBagFin2 : PMF (List (Fin 2)) :=
  uniformFin2.map (fun i : Fin 2 ↦ [i])

private lemma uniformSingletonBagFin2_symm_and_nondeg :
    IsSymmetricResampling uniformSingletonBagFin2 ∧
      IsNondegenerateResampling uniformSingletonBagFin2 := by
  have hsymm : IsSymmetricResampling uniformSingletonBagFin2 := by
    rw [isSymmetricResampling_iff]; intro r σ
    simp only [uniformSingletonBagFin2, PMF.map_apply, uniformFin2, PMF.ofFintype_apply,
      tsum_fintype]
    rw [← Equiv.sum_comp σ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : r = [i]
    · simp [h]
    · have h' : r.map σ ≠ [σ i] := fun hm ↦
        h (List.map_injective_iff.mpr σ.injective (by simpa using hm))
      simp [h, h']
  have hmeas : ∀ S : Set (List (Fin 2)), uniformSingletonBagFin2.toMeasure.real S =
      (∑ i : Fin 2, S.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) [i]).toReal := fun S ↦ by
    rw [Measure.real_def, uniformSingletonBagFin2,
      ← PMF.toMeasure_map _ uniformFin2 (measurable_of_countable _),
      Measure.map_apply (measurable_of_countable _) .of_discrete, PMF.toMeasure_apply_fintype]
    rfl
  have hp : inclusionProb uniformSingletonBagFin2 = 1 / 2 := by
    rw [inclusionProb_def]; simp only [Nat.zero_lt_two, ↓reduceDIte, inclusionProbOf_def, hmeas,
      Fin.sum_univ_two]
    rw [Set.indicator_of_mem (by simp), Set.indicator_of_notMem (by decide), add_zero]; simp
  have hq : negInclusionCov uniformSingletonBagFin2 = 1 / 4 := by
    rw [negInclusionCov_def]; simp only [Nat.one_lt_two, ↓reduceDIte, hp, pairInclusionProbOf_def,
      hmeas, Fin.sum_univ_two]
    rw [Set.indicator_of_notMem (by decide), Set.indicator_of_notMem (by decide), add_zero]
    norm_num
  exact ⟨hsymm, by rw [isNondegenerateResampling_iff, hp, hq]; norm_num⟩

/-- Joint intended-domain instantiation of expectation, random hypothesis, and replace-one
hypothesis stability on `𝒳 = ℝ`, `𝒴 = ℝ`, `P = unitUniform.prod unitUniform`, and `L¹` loss
`ℓ(yhat, y) = |yhat - y|` for a genuinely non-constant randomized algorithm. -/
theorem real_l1_bagging_stability_of_resampling {n B : ℕ} (hB : 1 ≤ B)
    {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q) (hQnd : IsNondegenerateResampling Q) :
    ∃ A : LearningAlg ℝ ℝ, IsBoundedAlg A ∧ IsJointlyMeasurableAlg A ∧
      (∃ (D₁ D₂ : Fin 1 → ℝ × ℝ) (ξ₁ ξ₂ x₁ x₂ : ℝ),
        A D₁ ξ₁ x₁ ≠ A D₂ ξ₁ x₁ ∧ A D₁ ξ₁ x₁ ≠ A D₁ ξ₂ x₁ ∧ A D₁ ξ₁ x₁ ≠ A D₁ ξ₁ x₂) ∧
      IsBaggingExpectationStable A Q
        (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one) B
        (predictionStabilityLevel Q B) ∧
      IsRandomHypothesisStable (unitUniform.prod unitUniform) (fun yhat y : ℝ ↦ |yhat - y|) A Q
        (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one) B
        (predictionStabilityLevel Q B) ∧
      IsReplaceOneHypothesisStable (unitUniform.prod unitUniform) (fun yhat y : ℝ ↦ |yhat - y|) A
        Q B (2 * predictionStabilityLevel Q B) := by
  have hlip : ∀ y₁ y₂ y : ℝ, |(|y₁ - y| - |y₂ - y|)| ≤ 1 * |y₁ - y₂| := fun y₁ y₂ y ↦ by
    rw [one_mul]; exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by ring_nf)
  have hrand := genericBagging_isRandomHypothesisStable (P := unitUniform.prod unitUniform)
    clippedSeedAlg_isBoundedAlg @clippedSeedAlg_isJointlyMeasurableAlg hB hQ hQnd
    zero_le_one (fun y₁ _ y₂ _ y ↦ hlip y₁ y₂ y)
    (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
  have hrep := genericBagging_isReplaceOneHypothesisStable (P := unitUniform.prod unitUniform)
    clippedSeedAlg_isBoundedAlg @clippedSeedAlg_isJointlyMeasurableAlg hB hQ hQnd
    zero_le_one (fun y₁ _ y₂ _ y ↦ hlip y₁ y₂ y)
  rw [one_mul] at hrand; rw [mul_one] at hrep
  refine ⟨clippedSeedAlg, clippedSeedAlg_isBoundedAlg, @clippedSeedAlg_isJointlyMeasurableAlg,
    ⟨fun _ ↦ (0, 0), fun _ ↦ (0, 1), 0, 1, 0, 1, ?_⟩,
    genericBagging_isBaggingExpectationStable clippedSeedAlg_isBoundedAlg
      (@clippedSeedAlg_isJointlyMeasurableAlg).isSeedMeasurable hB hQ hQnd, hrand, hrep⟩
  simp [clippedSeedAlg]

/-- Unconditional concrete non-vacuity witness on `𝒳 = ℝ`, `𝒴 = ℝ`, `n = 2` (uniform 1-element
subbagging), `P = unitUniform.prod unitUniform`, and `ℓ(yhat, y) = |yhat - y|`. -/
theorem exists_real_l1_bagging_stability_witness {B : ℕ} (hB : 1 ≤ B) :
    ∃ (Q : PMF (List (Fin 2))) (hQ : IsSymmetricResampling Q)
      (hQnd : IsNondegenerateResampling Q) (A : LearningAlg ℝ ℝ),
      IsBoundedAlg A ∧ IsJointlyMeasurableAlg A ∧
      (∃ (D₁ D₂ : Fin 1 → ℝ × ℝ) (ξ₁ ξ₂ x₁ x₂ : ℝ),
        A D₁ ξ₁ x₁ ≠ A D₂ ξ₁ x₁ ∧ A D₁ ξ₁ x₁ ≠ A D₁ ξ₂ x₁ ∧ A D₁ ξ₁ x₁ ≠ A D₁ ξ₁ x₂) ∧
      IsBaggingExpectationStable A Q
        (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one) B
        (predictionStabilityLevel Q B) ∧
      IsRandomHypothesisStable (unitUniform.prod unitUniform) (fun yhat y : ℝ ↦ |yhat - y|) A Q
        (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one) B
        (predictionStabilityLevel Q B) ∧
      IsReplaceOneHypothesisStable (unitUniform.prod unitUniform) (fun yhat y : ℝ ↦ |yhat - y|) A
        Q B (2 * predictionStabilityLevel Q B) :=
  let ⟨hQ, hQnd⟩ := uniformSingletonBagFin2_symm_and_nondeg
  let ⟨A, hA⟩ := real_l1_bagging_stability_of_resampling hB hQ hQnd
  ⟨uniformSingletonBagFin2, hQ, hQnd, A, hA⟩

/-- Unconditional concrete counterexample to the `ε ≤ p` boundary case of the in-sample
perturbation display for `memorizingAlg` on `𝒳 = ℝ`, `𝒴 = ℝ`, `n = 2`: there exist a symmetric
nondegenerate resampling distribution `Q : PMF (List (Fin 2))` and dataset `D : Fin 2 → ℝ × ℝ`
with pairwise distinct covariates such that at `ε = inclusionProb Q`, the strict in-sample
leave-one-out indicator average equals `0` (`≠ 1`). -/
theorem exists_memorizingAlg_inSample_avg_at_inclusionProb_ne_one :
    ∃ (Q : PMF (List (Fin 2))) (hQ : IsSymmetricResampling Q)
      (hQnd : IsNondegenerateResampling Q) (D : Fin 2 → ℝ × ℝ),
      Function.Injective (fun i : Fin 2 ↦ (D i).1) ∧
      ((2 : ℝ)⁻¹ * ∑ i : Fin 2,
          (if inclusionProb Q <
              |derandBagging (A := memorizingAlg (𝒳 := ℝ) (𝒴 := ℝ)) Q D (D i).1 -
                derandBagging (A := memorizingAlg (𝒳 := ℝ) (𝒴 := ℝ))
                  (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one)
                  (looDataset D i) (D i).1|
            then (1 : ℝ) else 0) = 0) ∧
      ((2 : ℝ)⁻¹ * ∑ i : Fin 2,
          (if inclusionProb Q <
              |derandBagging (A := memorizingAlg (𝒳 := ℝ) (𝒴 := ℝ)) Q D (D i).1 -
                derandBagging (A := memorizingAlg (𝒳 := ℝ) (𝒴 := ℝ))
                  (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one)
                  (looDataset D i) (D i).1|
            then (1 : ℝ) else 0) ≠ 1) := by
  obtain ⟨hQ, hQnd⟩ := uniformSingletonBagFin2_symm_and_nondeg
  let D : Fin 2 → ℝ × ℝ := fun i ↦ ((i.1 : ℝ), 0)
  have hx : Function.Injective (fun i : Fin 2 ↦ (D i).1) := fun i j hij ↦
    Fin.ext (Nat.cast_injective hij)
  have h0 : (2 : ℝ)⁻¹ * ∑ i : Fin 2,
      (if inclusionProb uniformSingletonBagFin2 <
          |derandBagging (A := memorizingAlg (𝒳 := ℝ) (𝒴 := ℝ))
              uniformSingletonBagFin2 D (D i).1 -
            derandBagging (A := memorizingAlg (𝒳 := ℝ) (𝒴 := ℝ))
              (condResampling uniformSingletonBagFin2 hQ hQnd.nat_pos
                hQnd.inclusionProb_lt_one)
              (looDataset D i) (D i).1|
        then (1 : ℝ) else 0) = 0 := by
    simpa using memorizingAlg_inSample_avg_at_inclusionProb_eq_zero (𝒴 := ℝ) Nat.zero_lt_two hQ
      (condResampling uniformSingletonBagFin2 hQ hQnd.nat_pos hQnd.inclusionProb_lt_one)
      hx D (fun _ ↦ rfl)
  exact ⟨uniformSingletonBagFin2, hQ, hQnd, D, hx, h0, by rw [h0]; norm_num⟩

end IntendedDomainNonVacuity

end Papers.arxiv_2301_12600
