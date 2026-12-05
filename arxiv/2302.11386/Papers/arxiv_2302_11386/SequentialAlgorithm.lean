module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaohe Luo, Warren B. Powell, "Entropy Minimization for Optimization of Expensive, Unimodal
Functions", arXiv:2302.11386, https://arxiv.org/abs/2302.11386. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_11386.SurrogateObjective
public import Papers.arxiv_2302_11386.UnimodalGaussianBelief

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Sequential SBES Transition Process, Surrogate Optimization, and `[0, 1]` Witnesses

Sequential decision process `S^{n+1} = S^M(S^n, (h, z), W^{n+1})` for Sampled Belief Entropy
Search (SBES), existence of optimal discrete/discretized query pairs `(h, z)` and final maximizer
decisions `\bar{x}^N`, multi-step trajectory rollout, and concrete intended-domain witnesses on
`[0, 1]` for Xiaohe Luo and Warren B. Powell (`arXiv:2302.11386v1`).

## Main declarations

* **Sequential transition, optimization, and trajectory rollout (Section A)**:
  `sbesStep`, `sbesStep_density`, `sbesStep_history`, `sbesStep_obs`, `sbesStep_corrProb`,
  `sbesStep_midProb`, `sbesStep_beliefWeights`, `exists_sbesAction_minimizer`,
  `exists_sbesReturn_maximizer_finset`, `exists_sbesReturn_maximizer_of_compact`,
  `sbesTrajectory`, `sbesTrajectory_zero`, `sbesTrajectory_succ`.
* **Intended-domain witnesses on `[0, 1]` (Section B)**:
  `sampleQuadraticCenters`, `sampleQuadraticCurves`, `sampleUpdatedWeights`,
  `isStrictUnimodalOn_sampleQuadraticCurves`, `injective_sampleQuadraticCenters`,
  `sampleUpdatedWeights_pos`, `sum_sampleUpdatedWeights`, `sample_updatedCorrectProb_mem_Ico`,
  `sample_updatedMiddleProb_mem_Ioo`, `sampleGaussianPairMeasure`,
  `sample_regionCorrectProb_mem_Ico`, `sample_middleRegionProb_mem_Ioo`, `sampleSBESStateZero`,
  `sampleSBESStateZero_corrProb_mem_Ioo`, `sampleSBESStateZero_midProb_mem_Ioo`,
  `sampleSBESStateOne`, `sample_sbesSurrogateObj_neg`, `sample_expected_posterior_entropy_lt`.

## Source correspondence

Formalizes Sections 3.1, 3.2, and 3.3.2 of `main.tex`
(`arXiv:2302.11386v1`):
* `\label{SBES}` (Section 3.1, Algorithm 1): `sbesTrajectory` and final return rules
  `exists_sbesReturn_maximizer_finset`, `exists_sbesReturn_maximizer_of_compact`.
* `\label{five_elements}` (Section 3.2, state transition `S^{n+1} = S^M(S^n, x^n, W^{n+1})`):
  `sbesStep` and projection lemmas.
* `\label{discretize}` (Section 3.3.2, `\eqref{objective}`): `exists_sbesAction_minimizer`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Papers.arxiv_2302_11386

/-! ### Section A: Sequential SBES State Transition, Policy Optimization, and Rollout -/

/-- Sequential SBES state transition `S^{n+1} = S^M(S^n, (h, z), W^{n+1})` updating the posterior
density on `X`, query history `insert z H^n`, observation map, region-assignment probabilities, and
Bayesian belief weights. -/
noncomputable def sbesStep {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) (hX : MeasurableSet X)
    (xStar : ι → ℝ) (f : ι → ℝ → ℝ)
    {σ h z : ℝ} (hσ : 0 < σ) (hne : h ≠ z) (hz : z ∈ X)
    (hg : S.corrProb (min h z) (max h z) ∈ Set.Ioo 0 1)
    (hgBar : S.midProb (min h z) (max h z) ∈ Set.Ioo 0 1)
    (yHat : Bool) (yObs : ℝ) : SBESState ι X where
  density :=
    let xL := min h z
    let xR := max h z
    if yHat then
      sbesPosteriorDensityOne S.density S.cdfFn (S.corrProb xL xR) (S.midProb xL xR) xL xR
    else
      sbesPosteriorDensityZero S.density S.cdfFn (S.corrProb xL xR) (S.midProb xL xR) xL xR
  density_nonneg := by
    let xL := min h z
    let xR := max h z
    have hLR : xL < xR := min_lt_max.mpr hne
    dsimp only
    rw [SBESState.cdfFn_def]
    cases yHat
    · exact sbesPosteriorDensityZero_nonneg S.density_nonneg ⟨hg.1.le, hg.2.le⟩
        ⟨hgBar.1.le, hgBar.2.le⟩ (cdf_nonneg S.measure xL) (monotone_cdf S.measure hLR.le)
        (cdf_le_one S.measure xR)
    · exact sbesPosteriorDensityOne_nonneg S.density_nonneg ⟨hg.1.le, hg.2.le⟩
        ⟨hgBar.1.le, hgBar.2.le⟩ (cdf_nonneg S.measure xL) (monotone_cdf S.measure hLR.le)
        (cdf_le_one S.measure xR)
  density_integrable := by
    cases yHat
    · exact integrableOn_sbesPosteriorDensityZero S.density_integrable S.cdfFn _ _ _ _
    · exact integrableOn_sbesPosteriorDensityOne S.density_integrable S.cdfFn _ _ _ _
  density_integral_one := by
    have hLR : min h z < max h z := min_lt_max.mpr hne
    dsimp only
    rw [SBESState.cdfFn_def, SBESState.measure_def]
    cases yHat
    · exact integral_sbesPosteriorDensityZero_eq_one hX S.density_nonneg S.density_integrable
        S.density_integral_one hg hgBar hLR
    · exact integral_sbesPosteriorDensityOne_eq_one hX S.density_nonneg S.density_integrable
        S.density_integral_one hg hgBar hLR
  history := insert z S.history
  history_nonempty := Finset.insert_nonempty z S.history
  history_subset := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hz S.history_subset
  obs := Function.update S.obs z yObs
  corrProb := updatedCorrectProb S.beliefWeights f σ
  midProb := updatedMiddleProb S.beliefWeights xStar f σ
  beliefWeights := bayesUpdateWeights S.beliefWeights f σ z yObs
  beliefWeights_nonneg := bayesUpdateWeights_nonneg S.beliefWeights_nonneg f σ z yObs
  beliefWeights_sum := by
    have hpos : ∃ k : ι, 0 < S.beliefWeights k := by
      by_contra hnone
      push Not at hnone
      have hle : ∑ k : ι, S.beliefWeights k ≤ 0 := Finset.sum_nonpos fun k _ ↦ hnone k
      linarith [S.beliefWeights_sum]
    exact sum_bayesUpdateWeights hσ S.beliefWeights_nonneg hpos

/-- Posterior density projection of `sbesStep`. -/
@[simp, grind =]
theorem sbesStep_density {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) (hX : MeasurableSet X) (xStar : ι → ℝ) (f : ι → ℝ → ℝ)
    {σ h z : ℝ} (hσ : 0 < σ) (hne : h ≠ z) (hz : z ∈ X)
    (hg : S.corrProb (min h z) (max h z) ∈ Set.Ioo 0 1)
    (hgBar : S.midProb (min h z) (max h z) ∈ Set.Ioo 0 1)
    (yHat : Bool) (yObs : ℝ) :
    (sbesStep S hX xStar f hσ hne hz hg hgBar yHat yObs).density =
      if yHat then
        sbesPosteriorDensityOne S.density S.cdfFn
          (S.corrProb (min h z) (max h z)) (S.midProb (min h z) (max h z)) (min h z) (max h z)
      else
        sbesPosteriorDensityZero S.density S.cdfFn
          (S.corrProb (min h z) (max h z)) (S.midProb (min h z) (max h z)) (min h z) (max h z) :=
  rfl

/-- Query history projection of `sbesStep`. -/
@[simp, grind =]
theorem sbesStep_history {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) (hX : MeasurableSet X) (xStar : ι → ℝ) (f : ι → ℝ → ℝ)
    {σ h z : ℝ} (hσ : 0 < σ) (hne : h ≠ z) (hz : z ∈ X)
    (hg : S.corrProb (min h z) (max h z) ∈ Set.Ioo 0 1)
    (hgBar : S.midProb (min h z) (max h z) ∈ Set.Ioo 0 1)
    (yHat : Bool) (yObs : ℝ) :
    (sbesStep S hX xStar f hσ hne hz hg hgBar yHat yObs).history = insert z S.history :=
  rfl

/-- Observation map projection of `sbesStep`. -/
@[simp, grind =]
theorem sbesStep_obs {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) (hX : MeasurableSet X) (xStar : ι → ℝ) (f : ι → ℝ → ℝ)
    {σ h z : ℝ} (hσ : 0 < σ) (hne : h ≠ z) (hz : z ∈ X)
    (hg : S.corrProb (min h z) (max h z) ∈ Set.Ioo 0 1)
    (hgBar : S.midProb (min h z) (max h z) ∈ Set.Ioo 0 1)
    (yHat : Bool) (yObs : ℝ) :
    (sbesStep S hX xStar f hσ hne hz hg hgBar yHat yObs).obs = Function.update S.obs z yObs :=
  rfl

/-- Correct region assignment probability projection of `sbesStep`. -/
@[simp, grind =]
theorem sbesStep_corrProb {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) (hX : MeasurableSet X) (xStar : ι → ℝ) (f : ι → ℝ → ℝ)
    {σ h z : ℝ} (hσ : 0 < σ) (hne : h ≠ z) (hz : z ∈ X)
    (hg : S.corrProb (min h z) (max h z) ∈ Set.Ioo 0 1)
    (hgBar : S.midProb (min h z) (max h z) ∈ Set.Ioo 0 1)
    (yHat : Bool) (yObs : ℝ) :
    (sbesStep S hX xStar f hσ hne hz hg hgBar yHat yObs).corrProb =
      updatedCorrectProb S.beliefWeights f σ :=
  rfl

/-- Middle-region probability projection of `sbesStep`. -/
@[simp, grind =]
theorem sbesStep_midProb {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) (hX : MeasurableSet X) (xStar : ι → ℝ) (f : ι → ℝ → ℝ)
    {σ h z : ℝ} (hσ : 0 < σ) (hne : h ≠ z) (hz : z ∈ X)
    (hg : S.corrProb (min h z) (max h z) ∈ Set.Ioo 0 1)
    (hgBar : S.midProb (min h z) (max h z) ∈ Set.Ioo 0 1)
    (yHat : Bool) (yObs : ℝ) :
    (sbesStep S hX xStar f hσ hne hz hg hgBar yHat yObs).midProb =
      updatedMiddleProb S.beliefWeights xStar f σ :=
  rfl

/-- Sampled-belief weight projection of `sbesStep`. -/
@[simp, grind =]
theorem sbesStep_beliefWeights {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) (hX : MeasurableSet X) (xStar : ι → ℝ) (f : ι → ℝ → ℝ)
    {σ h z : ℝ} (hσ : 0 < σ) (hne : h ≠ z) (hz : z ∈ X)
    (hg : S.corrProb (min h z) (max h z) ∈ Set.Ioo 0 1)
    (hgBar : S.midProb (min h z) (max h z) ∈ Set.Ioo 0 1)
    (yHat : Bool) (yObs : ℝ) :
    (sbesStep S hX xStar f hσ hne hz hg hgBar yHat yObs).beliefWeights =
      bayesUpdateWeights S.beliefWeights f σ z yObs :=
  rfl

/-- Existence of a minimizer `(hStar, zStar) ∈ S.history ×ˢ A` of the SBES surrogate objective
`\nu^n(h, z)` for any nonempty finite candidate set `A` (covering both finite domains `X` and
discretized candidate subsets `A^n`). -/
theorem exists_sbesAction_minimizer {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) {A : Finset ℝ} (hA : A.Nonempty) :
    ∃ hStar ∈ S.history, ∃ zStar ∈ A,
      ∀ h ∈ S.history, ∀ z ∈ A,
        sbesSurrogateObj (S.corrProb (min hStar zStar) (max hStar zStar))
          (S.midProb (min hStar zStar) (max hStar zStar)) S.cdfFn hStar zStar ≤
        sbesSurrogateObj (S.corrProb (min h z) (max h z))
          (S.midProb (min h z) (max h z)) S.cdfFn h z := by
  let obj : ℝ × ℝ → ℝ := fun p ↦
    sbesSurrogateObj (S.corrProb (min p.1 p.2) (max p.1 p.2))
      (S.midProb (min p.1 p.2) (max p.1 p.2)) S.cdfFn p.1 p.2
  obtain ⟨pStar, hpStar, hmin⟩ := (S.history ×ˢ A).exists_min_image obj
    (S.history_nonempty.product hA)
  rw [Finset.mem_product] at hpStar
  refine ⟨pStar.1, hpStar.1, pStar.2, hpStar.2, fun h hh z hz ↦ ?_⟩
  exact hmin (h, z) (Finset.mem_product.mpr ⟨hh, hz⟩)

/-- Existence of a final maximizer `\bar{x}^N ∈ G` of the terminal belief density `S.density` on
any nonempty finite candidate grid `G`. -/
theorem exists_sbesReturn_maximizer_finset {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) {G : Finset ℝ} (hG : G.Nonempty) :
    ∃ xBar ∈ G, ∀ x ∈ G, S.density x ≤ S.density xBar :=
  G.exists_max_image S.density hG

/-- Existence of a final maximizer `\bar{x}^N ∈ X` of the terminal belief density `S.density` on a
nonempty compact search domain `X` when `S.density` is continuous on `X`. -/
theorem exists_sbesReturn_maximizer_of_compact {ι : Type*} [Fintype ι] {X : Set ℝ}
    (S : SBESState ι X) (hX : IsCompact X) (hne : X.Nonempty)
    (hcont : ContinuousOn S.density X) :
    ∃ xBar ∈ X, IsMaxOn S.density X xBar :=
  hX.exists_isMaxOn hne hcont

/-- Multi-step rollout of the SBES transition process over `N` iterations: given an initial state
`S₀`, a policy `π : SBESState ι X → ℝ × ℝ`, an exogenous observation stream `obsSeq : ℕ → ℝ`, and
step-wise validity witnesses, produces the sequence of states `S^0, S^1, ..., S^N`. -/
noncomputable def sbesTrajectory {ι : Type*} [Fintype ι] {X : Set ℝ}
    (hX : MeasurableSet X) (xStar : ι → ℝ) (f : ι → ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (π : SBESState ι X → ℝ × ℝ) (obsSeq : ℕ → ℝ)
    (hvalid : ∀ S : SBESState ι X,
      let a := π S
      a.1 ≠ a.2 ∧ a.2 ∈ X ∧
        S.corrProb (min a.1 a.2) (max a.1 a.2) ∈ Set.Ioo 0 1 ∧
        S.midProb (min a.1 a.2) (max a.1 a.2) ∈ Set.Ioo 0 1)
    (S₀ : SBESState ι X) : ℕ → SBESState ι X
  | 0 => S₀
  | n + 1 =>
      let S := sbesTrajectory hX xStar f hσ π obsSeq hvalid S₀ n
      let a := π S
      let v := hvalid S
      let yObs := obsSeq n
      let yHat := decide (if a.1 ≤ a.2 then S.obs a.1 ≤ yObs else yObs ≤ S.obs a.1)
      sbesStep S hX xStar f hσ v.1 v.2.1 v.2.2.1 v.2.2.2 yHat yObs

/-- Base step `n = 0` of `sbesTrajectory`. -/
@[simp, grind =]
theorem sbesTrajectory_zero {ι : Type*} [Fintype ι] {X : Set ℝ}
    (hX : MeasurableSet X) (xStar : ι → ℝ) (f : ι → ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (π : SBESState ι X → ℝ × ℝ) (obsSeq : ℕ → ℝ)
    (hvalid : ∀ S : SBESState ι X,
      let a := π S
      a.1 ≠ a.2 ∧ a.2 ∈ X ∧
        S.corrProb (min a.1 a.2) (max a.1 a.2) ∈ Set.Ioo 0 1 ∧
        S.midProb (min a.1 a.2) (max a.1 a.2) ∈ Set.Ioo 0 1)
    (S₀ : SBESState ι X) :
    sbesTrajectory hX xStar f hσ π obsSeq hvalid S₀ 0 = S₀ :=
  rfl

/-- Recursive step `n + 1` of `sbesTrajectory`. -/
theorem sbesTrajectory_succ {ι : Type*} [Fintype ι] {X : Set ℝ}
    (hX : MeasurableSet X) (xStar : ι → ℝ) (f : ι → ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (π : SBESState ι X → ℝ × ℝ) (obsSeq : ℕ → ℝ)
    (hvalid : ∀ S : SBESState ι X,
      let a := π S
      a.1 ≠ a.2 ∧ a.2 ∈ X ∧
        S.corrProb (min a.1 a.2) (max a.1 a.2) ∈ Set.Ioo 0 1 ∧
        S.midProb (min a.1 a.2) (max a.1 a.2) ∈ Set.Ioo 0 1)
    (S₀ : SBESState ι X) (n : ℕ) :
    let S := sbesTrajectory hX xStar f hσ π obsSeq hvalid S₀ n
    let a := π S
    let v := hvalid S
    let yObs := obsSeq n
    let yHat := decide (if a.1 ≤ a.2 then S.obs a.1 ≤ yObs else yObs ≤ S.obs a.1)
    sbesTrajectory hX xStar f hσ π obsSeq hvalid S₀ (n + 1) =
      sbesStep S hX xStar f hσ v.1 v.2.1 v.2.2.1 v.2.2.2 yHat yObs :=
  rfl

/-! ### Section B: Concrete Intended-Domain Witnesses on `[0, 1]` -/

/-- Three distinct maximizers in `[0, 1]` for a concrete quadratic sampled-belief family. -/
noncomputable def sampleQuadraticCenters : Fin 3 → ℝ :=
  ![1 / 4, 1 / 2, 3 / 4]

/-- Concrete 3-curve strictly unimodal quadratic family `1 - (x - c_k)^2` on `[0, 1]`. -/
noncomputable def sampleQuadraticCurves (k : Fin 3) (x : ℝ) : ℝ :=
  1 - (x - sampleQuadraticCenters k) ^ 2

/-- Bayesian updated weights from `uniformBelief (Fin 3)` after observing `y = 1` at `z = 1 / 2`
with noise standard deviation `σ = 1`. -/
noncomputable def sampleUpdatedWeights : Fin 3 → ℝ :=
  bayesUpdateWeights (uniformBelief (Fin 3)) sampleQuadraticCurves 1 (1 / 2) 1

private lemma isStrictUnimodalOn_neg_sq_shift (X : Set ℝ) {c : ℝ} (hc : c ∈ X) :
    IsStrictUnimodalOn (fun x ↦ 1 - (x - c) ^ 2) X c := by
  rw [isStrictUnimodalOn_iff]
  refine ⟨hc, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · dsimp only
    have hyc : y ≤ c := Set.mem_Iic.mp hy.2
    have hxc : x ≤ c := Set.mem_Iic.mp hx.2
    have hsq : (y - c) ^ 2 < (x - c) ^ 2 := by nlinarith
    linarith
  · dsimp only
    have hcx : c ≤ x := Set.mem_Ici.mp hx.2
    have hcy : c ≤ y := Set.mem_Ici.mp hy.2
    have hsq : (x - c) ^ 2 < (y - c) ^ 2 := by nlinarith
    linarith

/-- Each curve in `sampleQuadraticCurves` is strictly unimodal on `[0, 1]` at its designated
center. -/
theorem isStrictUnimodalOn_sampleQuadraticCurves (k : Fin 3) :
    IsStrictUnimodalOn (sampleQuadraticCurves k) (Set.Icc 0 1) (sampleQuadraticCenters k) := by
  refine isStrictUnimodalOn_neg_sq_shift (Set.Icc 0 1) ?_
  fin_cases k <;> simp [sampleQuadraticCenters] <;> norm_num

/-- The three curves in `sampleQuadraticCurves` have pairwise distinct maximizers. -/
theorem injective_sampleQuadraticCenters : Function.Injective sampleQuadraticCenters := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [sampleQuadraticCenters] at hij ⊢ <;> norm_num at hij

/-- All updated weights `sampleUpdatedWeights k` are strictly positive. -/
theorem sampleUpdatedWeights_pos (k : Fin 3) : 0 < sampleUpdatedWeights k :=
  bayesUpdateWeights_pos zero_lt_one
    (fun j ↦ (uniformBelief_pos (Fin 3) j).le) (uniformBelief_pos (Fin 3) k)

/-- The updated weights `sampleUpdatedWeights` sum to `1`. -/
theorem sum_sampleUpdatedWeights : ∑ k : Fin 3, sampleUpdatedWeights k = 1 :=
  sum_bayesUpdateWeights zero_lt_one
    (fun j ↦ (uniformBelief_pos (Fin 3) j).le) ⟨0, uniformBelief_pos (Fin 3) 0⟩

/-- On the 3-curve witness with `σ = 1`, `updatedCorrectProb` lies in `[1 / 2, 1)` for all
pairs `(x, y)`. -/
theorem sample_updatedCorrectProb_mem_Ico (x y : ℝ) :
    updatedCorrectProb sampleUpdatedWeights sampleQuadraticCurves 1 x y ∈ Set.Ico (1 / 2) 1 := by
  have hp_nn : ∀ k : Fin 3, 0 ≤ sampleUpdatedWeights k := fun k ↦ (sampleUpdatedWeights_pos k).le
  exact ⟨half_le_updatedCorrectProb hp_nn sum_sampleUpdatedWeights sampleQuadraticCurves
      zero_lt_one x y,
    updatedCorrectProb_lt_one hp_nn sum_sampleUpdatedWeights sampleQuadraticCurves 1 x y⟩

/-- On the 3-curve witness with `σ = 1` and query interval `(0, 1)`, `updatedMiddleProb` lies
strictly in `(0, 1)`. -/
theorem sample_updatedMiddleProb_mem_Ioo :
    updatedMiddleProb sampleUpdatedWeights sampleQuadraticCenters sampleQuadraticCurves 1 0 1 ∈
      Set.Ioo 0 1 := by
  refine updatedMiddleProb_mem_Ioo sampleUpdatedWeights_pos sampleQuadraticCenters
    sampleQuadraticCurves 1 0 1 ⟨0, ?_⟩
  simp [sampleQuadraticCenters]
  norm_num

/-- Product Gaussian observation measure for the 0th quadratic curve evaluated at `0` and `1` with
unit noise variance. -/
noncomputable def sampleGaussianPairMeasure : Measure (ℝ × ℝ) :=
  (gaussianReal (sampleQuadraticCurves 0 0) 1).prod
    (gaussianReal (sampleQuadraticCurves 0 1) 1)

private lemma samplePair_hasLaw_zero :
    HasLaw (fun ω : ℝ × ℝ ↦ if (0 : ℝ) ≤ 0 then ω.1 else ω.2)
      (gaussianReal (sampleQuadraticCurves 0 0) ⟨1 ^ 2, sq_nonneg 1⟩)
      sampleGaussianPairMeasure := by
  have hfun : (fun ω : ℝ × ℝ ↦ if (0 : ℝ) ≤ 0 then ω.1 else ω.2) = Prod.fst := by
    ext ω; simp
  have hv : (⟨1 ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
  rw [hfun, hv]
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  rw [sampleGaussianPairMeasure, Measure.map_fst_prod, measure_univ, one_smul]
  rfl

private lemma samplePair_hasLaw_one :
    HasLaw (fun ω : ℝ × ℝ ↦ if (1 : ℝ) ≤ 0 then ω.1 else ω.2)
      (gaussianReal (sampleQuadraticCurves 0 1) ⟨1 ^ 2, sq_nonneg 1⟩)
      sampleGaussianPairMeasure := by
  have hfun : (fun ω : ℝ × ℝ ↦ if (1 : ℝ) ≤ 0 then ω.1 else ω.2) = Prod.snd := by
    ext ω; simp
  have hv : (⟨1 ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
  rw [hfun, hv]
  refine ⟨measurable_snd.aemeasurable, ?_⟩
  rw [sampleGaussianPairMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  rfl

private lemma samplePair_indepFun :
    (fun ω : ℝ × ℝ ↦ if (0 : ℝ) ≤ 0 then ω.1 else ω.2) ⟂ᵢ[sampleGaussianPairMeasure]
      (fun ω : ℝ × ℝ ↦ if (1 : ℝ) ≤ 0 then ω.1 else ω.2) := by
  have h1 : (fun ω : ℝ × ℝ ↦ if (0 : ℝ) ≤ 0 then ω.1 else ω.2) = fun ω : ℝ × ℝ ↦ ω.1 := by
    ext ω; simp
  have h2 : (fun ω : ℝ × ℝ ↦ if (1 : ℝ) ≤ 0 then ω.1 else ω.2) = fun ω : ℝ × ℝ ↦ ω.2 := by
    ext ω; simp
  rw [h1, h2]
  exact indepFun_prod measurable_id measurable_id

/-- Inhabitation of `regionCorrectProb` on `sampleGaussianPairMeasure`: the probability of
correct region assignment lies in `[1 / 2, 1)`. -/
theorem sample_regionCorrectProb_mem_Ico :
    regionCorrectProb sampleGaussianPairMeasure (sampleQuadraticCurves 0)
        (fun x ω ↦ if x ≤ 0 then ω.1 else ω.2) 0 1 ∈ Set.Ico (1 / 2) 1 :=
  ⟨half_le_regionCorrectProb zero_lt_one (fun _ ↦ samplePair_indepFun)
      samplePair_hasLaw_zero samplePair_hasLaw_one,
    regionCorrectProb_lt_one zero_lt_one samplePair_indepFun
      samplePair_hasLaw_zero samplePair_hasLaw_one⟩

/-- Inhabitation of `middleRegionProb` on `sampleGaussianPairMeasure`: `\bar{g}(0, 1)` lies
strictly in `(0, 1)`. -/
theorem sample_middleRegionProb_mem_Ioo :
    middleRegionProb sampleGaussianPairMeasure
        (fun x ω ↦ if x ≤ 0 then ω.1 else ω.2) (sampleQuadraticCenters 0) 0 1 ∈ Set.Ioo 0 1 :=
  middleRegionProb_mem_Ioo zero_lt_one (fun _ ↦ samplePair_indepFun)
    samplePair_hasLaw_zero samplePair_hasLaw_one

/-- Concrete initial `SBESState (Fin 3) (Set.Icc 0 1)` with uniform Lebesgue prior density `1` on
`[0, 1]`, initial evaluated pair `{1 / 8, 7 / 8}`, `sampleQuadraticCurves` under `σ = 1`, and
`uniformBelief (Fin 3)`. -/
noncomputable def sampleSBESStateZero : SBESState (Fin 3) (Set.Icc (0 : ℝ) 1) where
  density := fun _ ↦ 1
  density_nonneg := fun _ _ ↦ zero_le_one
  density_integrable := integrableOn_const (by simp)
  density_integral_one := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]
    simp
  history := {1 / 8, 7 / 8}
  history_nonempty := by simp
  history_subset := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num
  obs := sampleQuadraticCurves 1
  corrProb := updatedCorrectProb (uniformBelief (Fin 3)) sampleQuadraticCurves 1
  midProb := updatedMiddleProb (uniformBelief (Fin 3)) sampleQuadraticCenters
    sampleQuadraticCurves 1
  beliefWeights := uniformBelief (Fin 3)
  beliefWeights_nonneg := fun k ↦ (uniformBelief_pos (Fin 3) k).le
  beliefWeights_sum := sum_uniformBelief (Fin 3)

private lemma sampleSBESStateZero_corrProb_gt_half :
    1 / 2 < sampleSBESStateZero.corrProb (min (1 / 8 : ℝ) (1 / 2)) (max (1 / 8 : ℝ) (1 / 2)) := by
  have hmin : min (1 / 8 : ℝ) (1 / 2) = 1 / 8 := by norm_num
  have hmax : max (1 / 8 : ℝ) (1 / 2) = 1 / 2 := by norm_num
  rw [hmin, hmax]
  change 1 / 2 < updatedCorrectProb (uniformBelief (Fin 3)) sampleQuadraticCurves 1 (1 / 8) (1 / 2)
  have hc1 : sampleQuadraticCenters 1 = 1 / 2 := rfl
  have hlt_curve : sampleQuadraticCurves 1 (1 / 8) < sampleQuadraticCurves 1 (1 / 2) :=
    (isStrictUnimodalOn_sampleQuadraticCurves 1).lt_of_le_right
      (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have hpos_arg : 0 < |sampleQuadraticCurves 1 (1 / 8) - sampleQuadraticCurves 1 (1 / 2)| /
      (√2 * 1) :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr hlt_curve.ne)) (by positivity)
  have hstrict : 1 / 2 < curveCorrectProb (sampleQuadraticCurves 1) 1 (1 / 8) (1 / 2) :=
    calc (1 / 2 : ℝ)
        = cdf (gaussianReal 0 1) 0 :=
            (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero).symm
      _ < cdf (gaussianReal 0 1)
            (|sampleQuadraticCurves 1 (1 / 8) - sampleQuadraticCurves 1 (1 / 2)| / (√2 * 1)) :=
          TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hpos_arg
      _ = curveCorrectProb (sampleQuadraticCurves 1) 1 (1 / 8) (1 / 2) :=
          (curveCorrectProb_eq_cdf_abs _ _ _ _).symm
  calc (1 / 2 : ℝ)
      = ∑ k : Fin 3, uniformBelief (Fin 3) k * (1 / 2 : ℝ) := by
          rw [← Finset.sum_mul, sum_uniformBelief (Fin 3), one_mul]
    _ < ∑ k : Fin 3, uniformBelief (Fin 3) k *
          curveCorrectProb (sampleQuadraticCurves k) 1 (1 / 8) (1 / 2) := by
        refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨1, Finset.mem_univ 1, ?_⟩
        · exact mul_le_mul_of_nonneg_left
            (half_le_curveCorrectProb (sampleQuadraticCurves k) zero_lt_one (1 / 8) (1 / 2))
            (uniformBelief_pos (Fin 3) k).le
        · exact mul_lt_mul_of_pos_left hstrict (uniformBelief_pos (Fin 3) 1)
    _ = updatedCorrectProb (uniformBelief (Fin 3)) sampleQuadraticCurves 1 (1 / 8) (1 / 2) :=
        (updatedCorrectProb_def _ _ _ _ _).symm

/-- At `(1 / 8, 1 / 2)`, `sampleSBESStateZero.corrProb` lies strictly in `(0, 1)`. -/
theorem sampleSBESStateZero_corrProb_mem_Ioo :
    sampleSBESStateZero.corrProb (min (1 / 8 : ℝ) (1 / 2)) (max (1 / 8 : ℝ) (1 / 2)) ∈
      Set.Ioo 0 1 := by
  refine ⟨by linarith [sampleSBESStateZero_corrProb_gt_half], ?_⟩
  exact updatedCorrectProb_lt_one (fun k ↦ (uniformBelief_pos (Fin 3) k).le)
    (sum_uniformBelief (Fin 3)) sampleQuadraticCurves 1 _ _

/-- At `(1 / 8, 1 / 2)`, `sampleSBESStateZero.midProb` lies strictly in `(0, 1)`. -/
theorem sampleSBESStateZero_midProb_mem_Ioo :
    sampleSBESStateZero.midProb (min (1 / 8 : ℝ) (1 / 2)) (max (1 / 8 : ℝ) (1 / 2)) ∈
      Set.Ioo 0 1 := by
  have hmin : min (1 / 8 : ℝ) (1 / 2) = 1 / 8 := by norm_num
  have hmax : max (1 / 8 : ℝ) (1 / 2) = 1 / 2 := by norm_num
  have hc0 : sampleQuadraticCenters 0 = 1 / 4 := rfl
  rw [hmin, hmax]
  exact updatedMiddleProb_mem_Ioo (uniformBelief_pos (Fin 3)) sampleQuadraticCenters
    sampleQuadraticCurves 1 (1 / 8) (1 / 2) ⟨0, by linarith, by linarith⟩

/-- Concrete stepped state `S^1 : SBESState (Fin 3) (Set.Icc 0 1)` obtained from
`sampleSBESStateZero` by applying `sbesStep` at historical point `h = 1 / 8` and query point
`z = 1 / 2` with `σ = 1`, `yHat = true`, and `yObs = 1`. -/
noncomputable def sampleSBESStateOne : SBESState (Fin 3) (Set.Icc (0 : ℝ) 1) :=
  sbesStep sampleSBESStateZero measurableSet_Icc sampleQuadraticCenters sampleQuadraticCurves
    zero_lt_one (by norm_num : (1 / 8 : ℝ) ≠ 1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    sampleSBESStateZero_corrProb_mem_Ioo sampleSBESStateZero_midProb_mem_Ioo true 1

private lemma sampleSBESStateZero_cdfFn_apply {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    sampleSBESStateZero.cdfFn a = a := by
  rw [SBESState.cdfFn_def, SBESState.measure_def, ← setIntegral_Iic_eq_cdf measurableSet_Icc
    sampleSBESStateZero.density_nonneg sampleSBESStateZero.density_integrable
    sampleSBESStateZero.density_integral_one a]
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic a = Set.Icc 0 a := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    exact ⟨fun ⟨⟨h0, _⟩, hxa⟩ ↦ ⟨h0, hxa⟩, fun ⟨h0, hxa⟩ ↦ ⟨⟨h0, hxa.trans ha.2⟩, hxa⟩⟩
  change ∫ _ in Set.Icc (0 : ℝ) 1 ∩ Set.Iic a, (1 : ℝ) = a
  rw [hinter, setIntegral_const, Real.volume_real_Icc_of_le ha.1]
  simp

/-- Concrete witness of strict surrogate entropy reduction: at `(h, z) = (1 / 8, 1 / 2)` on
`sampleSBESStateZero`, the analytical SBES surrogate objective is strictly negative. -/
theorem sample_sbesSurrogateObj_neg :
    sbesSurrogateObj
      (sampleSBESStateZero.corrProb (min (1 / 8) (1 / 2)) (max (1 / 8) (1 / 2)))
      (sampleSBESStateZero.midProb (min (1 / 8) (1 / 2)) (max (1 / 8) (1 / 2)))
      sampleSBESStateZero.cdfFn (1 / 8) (1 / 2) < 0 := by
  have hg := sampleSBESStateZero_corrProb_mem_Ioo
  have hgb := sampleSBESStateZero_midProb_mem_Ioo
  have hmin : min (1 / 8 : ℝ) (1 / 2) = 1 / 8 := by norm_num
  have hmax : max (1 / 8 : ℝ) (1 / 2) = 1 / 2 := by norm_num
  have hFL : sampleSBESStateZero.cdfFn (min (1 / 8) (1 / 2)) = 1 / 8 := by
    rw [hmin]
    exact sampleSBESStateZero_cdfFn_apply (by norm_num)
  have hFR : sampleSBESStateZero.cdfFn (max (1 / 8) (1 / 2)) = 1 / 2 := by
    rw [hmax]
    exact sampleSBESStateZero_cdfFn_apply (by norm_num)
  exact sbesSurrogateObj_neg ⟨hg.1.le, hg.2.le⟩ ⟨hgb.1.le, hgb.2.le⟩
    (ne_of_gt sampleSBESStateZero_corrProb_gt_half)
    (by linarith) (by linarith) (by linarith)

/-- Concrete witness that the one-step expected posterior base-2 differential entropy on `[0, 1]`
after querying `(1 / 8, 1 / 2)` from `sampleSBESStateZero` is strictly less than the prior base-2
differential entropy. -/
theorem sample_expected_posterior_entropy_lt :
    let F := sampleSBESStateZero.cdfFn
    let xL := min (1 / 8 : ℝ) (1 / 2)
    let xR := max (1 / 8 : ℝ) (1 / 2)
    let g := sampleSBESStateZero.corrProb xL xR
    let gBar := sampleSBESStateZero.midProb xL xR
    sbesNormOne g gBar F xL xR *
        diffEntropyBase2 (Set.Icc 0 1)
          (sbesPosteriorDensityOne sampleSBESStateZero.density F g gBar xL xR) +
      sbesNormZero g gBar F xL xR *
        diffEntropyBase2 (Set.Icc 0 1)
          (sbesPosteriorDensityZero sampleSBESStateZero.density F g gBar xL xR) <
      diffEntropyBase2 (Set.Icc 0 1) sampleSBESStateZero.density := by
  dsimp only
  have hent_int : IntegrableOn
      (fun x ↦ sampleSBESStateZero.density x * Real.logb 2 (sampleSBESStateZero.density x))
      (Set.Icc 0 1) volume := by
    change IntegrableOn (fun _ : ℝ ↦ (1 : ℝ) * Real.logb 2 1) (Set.Icc 0 1) volume
    simp
  have heq := sbesSurrogateObj_eq_expected_entropy_change measurableSet_Icc
    sampleSBESStateZero.density_nonneg sampleSBESStateZero.density_integrable
    sampleSBESStateZero.density_integral_one hent_int
    sampleSBESStateZero_corrProb_mem_Ioo sampleSBESStateZero_midProb_mem_Ioo
    (by norm_num : (1 / 8 : ℝ) ≠ 1 / 2)
  dsimp only at heq
  rw [← SBESState.measure_def, ← SBESState.cdfFn_def] at heq
  linarith [heq, sample_sbesSurrogateObj_neg]

end Papers.arxiv_2302_11386
