module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Infinite
   Horizon Average Cost Optimality Criteria for Mean-Field Control", arXiv:2309.11744,
   https://arxiv.org/abs/2309.11744, DOI: https://doi.org/10.1137/23m1603649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11744.ModelRegularity
public import Papers.arxiv_2309_11744.DiscountedMDP

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Vanishing-Discount ACOE Solutions, Equicontinuity, and Uniform Finite-Horizon Bounds

This module formalizes Sections 2.3, 3.2, and the uniform finite-horizon sandwich of Section 4.1
in Bayraktar and Kara (`arXiv:2309.11744`, SICON 2024, DOI `10.1137/23m1603649`) under standard
Lean axioms:

1. **Uniform Lipschitz constants and $N$-independent diameter bound**: `betaLipConst`,
   `unifLipConst`, `unifRelValBound`, and `diam_empiricalSimplex_le`.
2. **Section 2.3 (finite population)**: `finiteRelDiscountedVal`, Bellman Lipschitz preservation
   `lipschitzWith_mdpDiscountedBellmanOp_finite`, equicontinuity
   `abs_optDiscountedCost_finite_sub_le` (`fin_equi`), Theorem 3
   `exists_vanishingDiscount_acoe_finite` (`van_disc_fin`) with uniform relative value bound
   `unifRelValBound X Kf Kc`, and Proposition 1 `tendsto_one_sub_mul_optDiscountedCost_finite`
   (`van_val`).
3. **Section 3.2 (infinite population)**: `infRelDiscountedVal`, Bellman Lipschitz preservation
   `lipschitzWith_mdpDiscountedBellmanOp_inf`, equicontinuity `abs_optDiscountedCost_inf_sub_le`
   (`inf_equi`), Theorem 4 `exists_vanishingDiscount_acoe_inf` (`van_disc_inf`), and Proposition 2
   `tendsto_one_sub_mul_optDiscountedCost_inf` (`van_disc_seq`).
4. **Section 4.1 (uniform ACOE finite-horizon sandwich)**:
   `abs_finiteHorizonCost_div_sub_optAverageCost_finite_le` (`unif_over_N`),
   `abs_finiteHorizonCost_div_sub_optAverageCost_inf_le`, and
   `tendsto_finiteHorizonCost_div_sub_optAverageCost_finite_uniform` (`finite_to_inf`).

## Main declarations

- `Papers.arxiv_2309_11744.betaLipConst`, `Papers.arxiv_2309_11744.unifLipConst`,
  `Papers.arxiv_2309_11744.unifRelValBound`,
  `Papers.arxiv_2309_11744.diam_empiricalSimplex_le`.
- `Papers.arxiv_2309_11744.finiteRelDiscountedVal`,
  `Papers.arxiv_2309_11744.lipschitzWith_mdpDiscountedBellmanOp_finite`,
  `Papers.arxiv_2309_11744.abs_optDiscountedCost_finite_sub_le`,
  `Papers.arxiv_2309_11744.exists_vanishingDiscount_acoe_finite`,
  `Papers.arxiv_2309_11744.tendsto_one_sub_mul_optDiscountedCost_finite`.
- `Papers.arxiv_2309_11744.infRelDiscountedVal`,
  `Papers.arxiv_2309_11744.lipschitzWith_mdpDiscountedBellmanOp_inf`,
  `Papers.arxiv_2309_11744.abs_optDiscountedCost_inf_sub_le`,
  `Papers.arxiv_2309_11744.exists_vanishingDiscount_acoe_inf`,
  `Papers.arxiv_2309_11744.tendsto_one_sub_mul_optDiscountedCost_inf`.
- `Papers.arxiv_2309_11744.abs_finiteHorizonCost_div_sub_optAverageCost_finite_le`,
  `Papers.arxiv_2309_11744.abs_finiteHorizonCost_div_sub_optAverageCost_inf_le`,
  `Papers.arxiv_2309_11744.tendsto_finiteHorizonCost_div_sub_optAverageCost_finite_uniform`.

## Source correspondence

- Section 2.3: finite-population discounted equicontinuity,
  vanishing-discount ACOE, and discounted-value convergence.
- Section 3.2: infinite-population discounted equicontinuity, vanishing-discount
  ACOE, and discounted-value convergence.
- Section 4.1: uniform finite-horizon sandwich
  bounds and uniform convergence as $T \to \infty$.

## Formalization Notes

None for the vanishing-discount ACOE theorems and uniform finite-horizon bounds in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11744

open Filter Finset MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### 1. Uniform Lipschitz Constants and Diameter Bound -/

section LipConstants

/-- Discounted value-function Lipschitz modulus `2 * Kc / (1 - 2 * Kf * β)` in `ℝ≥0`. -/
def betaLipConst (Kf Kc β : ℝ) : ℝ≥0 :=
  Real.toNNReal ((2 * Kc) / (1 - 2 * Kf * β))

/-- Definitional formula for `betaLipConst`. -/
theorem betaLipConst_def (Kf Kc β : ℝ) :
    betaLipConst Kf Kc β = Real.toNNReal ((2 * Kc) / (1 - 2 * Kf * β)) := by
  rfl

/-- Coercion formula for `betaLipConst` under `0 ≤ Kf`, `2 * Kf < 1`, `0 ≤ Kc`, and `β ≤ 1`. -/
theorem coe_betaLipConst {Kf Kc β : ℝ} (hKf₀ : 0 ≤ Kf) (hKf₁ : 2 * Kf < 1) (hKc : 0 ≤ Kc)
    (hβ₁ : β ≤ 1) :
    (betaLipConst Kf Kc β : ℝ) = (2 * Kc) / (1 - 2 * Kf * β) := by
  have hden : 0 < 1 - 2 * Kf * β := by nlinarith
  rw [betaLipConst_def, Real.coe_toNNReal _ (div_nonneg (mul_nonneg zero_le_two hKc) hden.le)]

/-- Uniform `β`-independent Lipschitz modulus `2 * Kc / (1 - 2 * Kf)` in `ℝ≥0`. -/
def unifLipConst (Kf Kc : ℝ) : ℝ≥0 :=
  Real.toNNReal ((2 * Kc) / (1 - 2 * Kf))

/-- Definitional formula for `unifLipConst`. -/
theorem unifLipConst_def (Kf Kc : ℝ) :
    unifLipConst Kf Kc = Real.toNNReal ((2 * Kc) / (1 - 2 * Kf)) := by
  rfl

/-- Coercion formula for `unifLipConst` under `2 * Kf < 1` and `0 ≤ Kc`. -/
theorem coe_unifLipConst {Kf Kc : ℝ} (hKf₁ : 2 * Kf < 1) (hKc : 0 ≤ Kc) :
    (unifLipConst Kf Kc : ℝ) = (2 * Kc) / (1 - 2 * Kf) := by
  have hden : 0 < 1 - 2 * Kf := sub_pos.mpr hKf₁
  rw [unifLipConst_def, Real.coe_toNNReal _ (div_nonneg (mul_nonneg zero_le_two hKc) hden.le)]

/-- Monotonicity `betaLipConst Kf Kc β ≤ unifLipConst Kf Kc` for `0 ≤ β ≤ 1`. -/
theorem betaLipConst_le_unifLipConst {Kf Kc β : ℝ} (hKf₀ : 0 ≤ Kf) (hKf₁ : 2 * Kf < 1)
    (hKc : 0 ≤ Kc) (hβ₁ : β ≤ 1) :
    betaLipConst Kf Kc β ≤ unifLipConst Kf Kc := by
  rw [← NNReal.coe_le_coe, coe_betaLipConst hKf₀ hKf₁ hKc hβ₁, coe_unifLipConst hKf₁ hKc]
  have hden₁ : 0 < 1 - 2 * Kf := sub_pos.mpr hKf₁
  have hden₂ : 1 - 2 * Kf ≤ 1 - 2 * Kf * β := by nlinarith
  exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two hKc) hden₁ hden₂

/-- `N`- and `β`-independent uniform bound `(unifLipConst Kf Kc) * diam(P₁(X))` for relative
ACOE value functions. -/
def unifRelValBound (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (Kf Kc : ℝ) : ℝ :=
  (unifLipConst Kf Kc : ℝ) * Metric.diam (Set.univ : Set (TauCeti.WassersteinSpace 1 X))

/-- Definitional formula for `unifRelValBound`. -/
theorem unifRelValBound_def (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (Kf Kc : ℝ) :
    unifRelValBound X Kf Kc =
      (unifLipConst Kf Kc : ℝ) * Metric.diam (Set.univ : Set (TauCeti.WassersteinSpace 1 X)) := by
  rfl

/-- Nonnegativity of `unifRelValBound`. -/
theorem unifRelValBound_nonneg (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (Kf Kc : ℝ) : 0 ≤ unifRelValBound X Kf Kc := by
  rw [unifRelValBound_def]
  exact mul_nonneg (unifLipConst Kf Kc).coe_nonneg Metric.diam_nonneg

/-- The `W₁`-diameter of the $N$-point empirical simplex `empiricalSimplex N 1 X` is bounded
uniformly in `N` by the `W₁`-diameter of `TauCeti.WassersteinSpace 1 X`. -/
theorem diam_empiricalSimplex_le (N : ℕ) [NeZero N] (X : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    Metric.diam (Set.univ : Set ↥(empiricalSimplex N 1 X)) ≤
      Metric.diam (Set.univ : Set (TauCeti.WassersteinSpace 1 X)) := by
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun μ _ ν _ ↦ ?_
  rw [Subtype.dist_eq]
  exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ μ.1) (Set.mem_univ ν.1)

end LipConstants

section Helpers

private lemma abs_sInf_coupled_sub_le {Z A : Type*} [PseudoMetricSpace Z]
    {U : Z → Set A} (hU_ne : ∀ z, (U z).Nonempty) {F : Z → A → ℝ}
    (hF_bdd : ∀ z, BddBelow (F z '' U z)) {C : ℝ}
    (h_coup : ∀ z z', ∀ a ∈ U z, ∃ a' ∈ U z', |F z a - F z' a'| ≤ C * dist z z')
    (z₁ z₂ : Z) :
    |sInf (F z₁ '' U z₁) - sInf (F z₂ '' U z₂)| ≤ C * dist z₁ z₂ := by
  have h_one : ∀ u v : Z, sInf (F v '' U v) - C * dist u v ≤ sInf (F u '' U u) := by
    intro u v
    refine le_csInf ((hU_ne u).image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨a', ha', hdiff⟩ := h_coup u v a ha
    have hle : sInf (F v '' U v) ≤ F v a' := csInf_le (hF_bdd v) ⟨a', ha', rfl⟩
    linarith [(abs_le.mp hdiff).1]
  rw [abs_le]
  have h1 := h_one z₁ z₂
  have h2 := h_one z₂ z₁
  rw [dist_comm] at h2
  exact ⟨by linarith, by linarith⟩

private lemma betaLipConst_bellman_eq {Kf Kc β : ℝ} (hKf₀ : 0 ≤ Kf) (hKf₁ : 2 * Kf < 1)
    (hKc : 0 ≤ Kc) (hβ₁ : β ≤ 1) :
    2 * Kc + (betaLipConst Kf Kc β : ℝ) * (2 * Kf) * β = (betaLipConst Kf Kc β : ℝ) := by
  rw [coe_betaLipConst hKf₀ hKf₁ hKc hβ₁]
  have hden : 1 - 2 * Kf * β ≠ 0 := by nlinarith
  field_simp [hden]
  ring

private lemma unifLipConst_bellman_le {Kf Kc β : ℝ} (hKf₀ : 0 ≤ Kf) (hKf₁ : 2 * Kf < 1)
    (hKc : 0 ≤ Kc) (hβ₁ : β ≤ 1) :
    2 * Kc + (unifLipConst Kf Kc : ℝ) * (2 * Kf) * β ≤ (unifLipConst Kf Kc : ℝ) := by
  rw [coe_unifLipConst hKf₁ hKc]
  have hden : 0 < 1 - 2 * Kf := sub_pos.mpr hKf₁
  have hmul : (2 * Kc) / (1 - 2 * Kf) * (2 * Kf) * β ≤
      (2 * Kc) / (1 - 2 * Kf) * (2 * Kf) * 1 := by
    refine mul_le_mul_of_nonneg_left hβ₁ ?_
    exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two hKc) hden.le)
      (mul_nonneg zero_le_two hKf₀)
  have heq : 2 * Kc + (2 * Kc) / (1 - 2 * Kf) * (2 * Kf) * 1 = (2 * Kc) / (1 - 2 * Kf) := by
    field_simp [hden.ne']
    ring
  linarith

private lemma abs_sub_le_of_sandwich {a b M : ℝ} (h₁ : -M ≤ a - b) (h₂ : a - b ≤ M) :
    |a - b| ≤ M :=
  abs_le.mpr ⟨h₁, h₂⟩

private lemma continuous_uncurry_finiteStageCost {X U W W₀ : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    {N : ℕ} [NeZero N] (hLip : LipschitzRegularity f c Kf Kc) :
    Continuous (Function.uncurry (finiteStageCost (U := U) (X := X) N c)) :=
  (continuous_finiteStageCost N hLip).congr fun ⟨_, _⟩ ↦ rfl

private lemma continuous_uncurry_stageCost {X U W W₀ : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) :
    Continuous (Function.uncurry (stageCost (U := U) (X := X) c)) :=
  (continuous_stageCost hLip).congr fun ⟨_, _⟩ ↦ rfl

private lemma borelSpace_empiricalSimplex_one (N : ℕ) [NeZero N] {Y : Type*} [MetricSpace Y]
    [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    BorelSpace ↥(empiricalSimplex N 1 Y) :=
  have : BorelSpace (TauCeti.WassersteinSpace 1 Y) := borelSpace_wassersteinSpace_one
  Subtype.borelSpace _

private lemma measurable_uncurry_finiteStageCost {X U W W₀ : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    {N : ℕ} [NeZero N] (hLip : LipschitzRegularity f c Kf Kc) :
    Measurable (Function.uncurry (finiteStageCost (U := U) (X := X) N c)) := by
  have : PolishSpace (TauCeti.WassersteinSpace 1 X) := polishSpace_wassersteinSpace_one
  have : PolishSpace (TauCeti.WassersteinSpace 1 (U × X)) := polishSpace_wassersteinSpace_one
  have : PolishSpace ↥(empiricalSimplex N 1 X) := polishSpace_empiricalSimplex_one N
  have : PolishSpace ↥(empiricalSimplex N 1 (U × X)) := polishSpace_empiricalSimplex_one N
  have : BorelSpace ↥(empiricalSimplex N 1 X) := borelSpace_empiricalSimplex_one N
  have : BorelSpace ↥(empiricalSimplex N 1 (U × X)) := borelSpace_empiricalSimplex_one N
  have : BorelSpace (↥(empiricalSimplex N 1 X) × ↥(empiricalSimplex N 1 (U × X))) :=
    inferInstance
  exact (continuous_uncurry_finiteStageCost hLip).measurable

private lemma measurable_uncurry_stageCost {X U W W₀ : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) :
    Measurable (Function.uncurry (stageCost (U := U) (X := X) c)) := by
  have : PolishSpace (TauCeti.WassersteinSpace 1 X) := polishSpace_wassersteinSpace_one
  have : PolishSpace (TauCeti.WassersteinSpace 1 (U × X)) := polishSpace_wassersteinSpace_one
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  have : BorelSpace (TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 (U × X)) :=
    inferInstance
  exact (continuous_uncurry_stageCost hLip).measurable

end Helpers

/-! ### 2. Section 2.3: Finite-Population Equicontinuity, Theorem 3, and Proposition 1 -/

section FinitePopulation

variable {X U W W₀ : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace W] (Pw : Measure W) [IsProbabilityMeasure Pw]
  [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
  {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}

omit [CompactSpace U] in
private lemma finiteAdmissibleActions_nonempty_of_compact {N : ℕ} [NeZero N]
    (μ : ↥(empiricalSimplex N 1 X)) :
    (finiteAdmissibleActions (U := U) N μ).Nonempty :=
  ⟨finiteConstActionLift N (Classical.arbitrary U) μ,
    finiteConstActionLift_mem_finiteAdmissibleActions N _ μ⟩

omit [Nonempty U] in
private lemma bddBelow_finiteBellmanImage {N : ℕ} [NeZero N]
    (hLip : LipschitzRegularity f c Kf Kc) (β : ℝ) (v : ↥(empiricalSimplex N 1 X) →ᵇ ℝ)
    (μ : ↥(empiricalSimplex N 1 X)) :
    BddBelow ((fun Θ ↦ finiteStageCost N c μ Θ +
      β * ∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) ''
        finiteAdmissibleActions N μ) := by
  obtain ⟨Ck, -, hk_bdd⟩ := exists_abs_finiteStageCost_le N hLip
  refine ⟨-(Ck + |β| * ‖v‖), ?_⟩
  rintro _ ⟨Θ, -, rfl⟩
  have h1 := (abs_le.mp (hk_bdd μ Θ)).1
  have hv_int : |∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)| ≤ ‖v‖ :=
    abs_integral_le_of_bound (finiteTransitionKernel Pw P0 f hf (μ, Θ)) fun ν ↦ by
      simpa [Real.norm_eq_abs] using v.norm_coe_le_norm ν
  have h2 : |β * ∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)| ≤ |β| * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv_int (abs_nonneg β)
  linarith [(abs_le.mp h2).1]

/-- Finite-population relative discounted value function
`h_β^N(μ) = K_β^{N,*}(μ) - K_β^{N,*}(μ₀)` anchored at `μ₀ ∈ P_N(X)`. -/
def finiteRelDiscountedVal (hLip : LipschitzRegularity f c Kf Kc) (N : ℕ) [NeZero N]
    (β : ℝ) (μ₀ : ↥(empiricalSimplex N 1 X)) :
    ↥(empiricalSimplex N 1 X) →ᵇ ℝ :=
  have : BorelSpace ↥(empiricalSimplex N 1 X) := borelSpace_empiricalSimplex_one N
  have : CompactSpace ↥(empiricalSimplex N 1 X) := compactSpace_empiricalSimplex N
  relDiscountedValue (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
    (finiteStageCost N c) (continuous_uncurry_finiteStageCost hLip)
    (fun _ hv ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := N) hLip hv)
    (isContinuousCorrespondence_finiteAdmissibleActions N) β μ₀

private lemma optDiscountedCost_finite_eq_bcf (hLip : LipschitzRegularity f c Kf Kc)
    (N : ℕ) [NeZero N] [CompactSpace ↥(empiricalSimplex N 1 X)]
    [BorelSpace ↥(empiricalSimplex N 1 X)] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (μ : ↥(empiricalSimplex N 1 X)) :
    optDiscountedCost (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) β μ =
      optDiscountedBCF (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) (continuous_uncurry_finiteStageCost hLip)
        (fun _ hv ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := N) hLip hv)
        (isContinuousCorrespondence_finiteAdmissibleActions N) β μ := by
  have : BorelSpace ↥(empiricalSimplex N 1 (U × X)) := borelSpace_empiricalSimplex_one N
  have : CompactSpace ↥(empiricalSimplex N 1 (U × X)) := compactSpace_empiricalSimplex N
  exact optDiscountedCost_eq_optDiscountedBCF
    (isContinuousCorrespondence_finiteAdmissibleActions N)
    (measurableSet_graph_finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
    (continuous_uncurry_finiteStageCost hLip)
    (fun _ hv ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := N) hLip hv) hβ₀ hβ₁ μ

/-- Pointwise evaluation formula for `finiteRelDiscountedVal` when `0 ≤ β < 1`. -/
theorem finiteRelDiscountedVal_apply (hLip : LipschitzRegularity f c Kf Kc) (N : ℕ) [NeZero N]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (μ₀ μ : ↥(empiricalSimplex N 1 X)) :
    finiteRelDiscountedVal Pw P0 f hf hLip N β μ₀ μ =
      optDiscountedCost (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) β μ -
      optDiscountedCost (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) β μ₀ := by
  have : BorelSpace ↥(empiricalSimplex N 1 X) := borelSpace_empiricalSimplex_one N
  have : CompactSpace ↥(empiricalSimplex N 1 X) := compactSpace_empiricalSimplex N
  change relDiscountedValue (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
    (finiteStageCost N c) (continuous_uncurry_finiteStageCost hLip)
    (fun _ hv ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := N) hLip hv)
    (isContinuousCorrespondence_finiteAdmissibleActions N) β μ₀ μ = _
  rw [relDiscountedValue_apply,
    optDiscountedCost_finite_eq_bcf Pw P0 f hf hLip N hβ₀ hβ₁ μ,
    optDiscountedCost_finite_eq_bcf Pw P0 f hf hLip N hβ₀ hβ₁ μ₀]

/-- Normalization `finiteRelDiscountedVal ... N β μ₀ μ₀ = 0` at the anchor state `μ₀`. -/
@[simp, grind =]
theorem finiteRelDiscountedVal_self (hLip : LipschitzRegularity f c Kf Kc) (N : ℕ) [NeZero N]
    (β : ℝ) (μ₀ : ↥(empiricalSimplex N 1 X)) :
    finiteRelDiscountedVal Pw P0 f hf hLip N β μ₀ μ₀ = 0 := by
  have : BorelSpace ↥(empiricalSimplex N 1 X) := borelSpace_empiricalSimplex_one N
  have : CompactSpace ↥(empiricalSimplex N 1 X) := compactSpace_empiricalSimplex N
  change relDiscountedValue (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
    (finiteStageCost N c) (continuous_uncurry_finiteStageCost hLip)
    (fun _ hv ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := N) hLip hv)
    (isContinuousCorrespondence_finiteAdmissibleActions N) β μ₀ μ₀ = 0
  exact relDiscountedValue_self _ _ _ _ _ _ β μ₀

/-- Relative discounted Bellman equation for `finiteRelDiscountedVal`. -/
theorem finiteRelDiscountedVal_bellman_eq (hLip : LipschitzRegularity f c Kf Kc)
    (N : ℕ) [NeZero N] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (μ₀ μ : ↥(empiricalSimplex N 1 X)) :
    (1 - β) * optDiscountedCost (finiteAdmissibleActions N)
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) β μ₀ +
        finiteRelDiscountedVal Pw P0 f hf hLip N β μ₀ μ =
      sInf ((fun Θ ↦ finiteStageCost N c μ Θ +
        β * ∫ μ₁, finiteRelDiscountedVal Pw P0 f hf hLip N β μ₀ μ₁
          ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) '' finiteAdmissibleActions N μ) := by
  have : BorelSpace ↥(empiricalSimplex N 1 X) := borelSpace_empiricalSimplex_one N
  have : CompactSpace ↥(empiricalSimplex N 1 X) := compactSpace_empiricalSimplex N
  rw [optDiscountedCost_finite_eq_bcf Pw P0 f hf hLip N hβ₀ hβ₁ μ₀]
  exact relDiscountedValue_bellman_eq (finiteAdmissibleActions N)
    (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c)
    (continuous_uncurry_finiteStageCost hLip)
    (fun _ hv ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := N) hLip hv)
    (isContinuousCorrespondence_finiteAdmissibleActions N) hβ₀ hβ₁ μ₀ μ

private lemma lipschitzWith_mdpDiscountedBellmanOp_finite_of_le
    (hLip : LipschitzRegularity f c Kf Kc) (N : ℕ) [NeZero N] {β : ℝ} (hβ₀ : 0 ≤ β)
    {L : ℝ≥0} (hL : 2 * Kc + (L : ℝ) * (2 * Kf) * β ≤ L)
    (v : ↥(empiricalSimplex N 1 X) →ᵇ ℝ) (hv : LipschitzWith L v) :
    LipschitzWith L
      (@mdpDiscountedBellmanOp _ _ _ (compactSpace_empiricalSimplex N) _ _ _
        (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) (continuous_uncurry_finiteStageCost hLip)
        (fun _ hφ ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := N) hLip hφ)
        (isContinuousCorrespondence_finiteAdmissibleActions N) β v) := by
  have : CompactSpace ↥(empiricalSimplex N 1 X) := compactSpace_empiricalSimplex N
  refine LipschitzWith.of_dist_le_mul fun μ μ' ↦ ?_
  rw [Real.dist_eq, mdpDiscountedBellmanOp_apply, mdpDiscountedBellmanOp_apply]
  refine (abs_sInf_coupled_sub_le (finiteAdmissibleActions_nonempty_of_compact (U := U))
    (bddBelow_finiteBellmanImage Pw P0 f hf hLip β v)
    (C := 2 * Kc + (L : ℝ) * (2 * Kf) * β) (fun z z' Θ hΘ ↦ ?_) μ μ').trans
    (mul_le_mul_of_nonneg_right hL dist_nonneg)
  obtain ⟨Θ', hΘ', hcost, hker⟩ := finite_coupled_cost_and_transition_bound Pw P0 hf hLip z z' hΘ
  refine ⟨Θ', hΘ', ?_⟩
  have hv_int := hker v L.coe_nonneg fun ν₁ ν₂ ↦ by
    simpa [Real.dist_eq] using hv.dist_le_mul ν₁ ν₂
  have hsplit : (finiteStageCost N c z Θ +
        β * ∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf (z, Θ)) -
      (finiteStageCost N c z' Θ' +
        β * ∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf (z', Θ')) =
      (finiteStageCost N c z Θ - finiteStageCost N c z' Θ') +
        β * (∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf (z, Θ) -
          ∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf (z', Θ')) := by ring
  rw [hsplit, Subtype.dist_eq]
  calc |(finiteStageCost N c z Θ - finiteStageCost N c z' Θ') +
          β * (∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf (z, Θ) -
            ∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf (z', Θ'))|
      ≤ |finiteStageCost N c z Θ - finiteStageCost N c z' Θ'| +
          |β * (∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf (z, Θ) -
            ∫ μ₁, v μ₁ ∂finiteTransitionKernel Pw P0 f hf (z', Θ'))| := abs_add_le _ _
    _ ≤ 2 * Kc * dist z.1 z'.1 +
          β * (((L : ℝ) * (2 * Kf)) * dist z.1 z'.1) := by
        rw [abs_mul, abs_of_nonneg hβ₀]
        exact add_le_add hcost (mul_le_mul_of_nonneg_left hv_int hβ₀)
    _ = (2 * Kc + (L : ℝ) * (2 * Kf) * β) * dist z.1 z'.1 := by ring

/-- Preservation of `LipschitzWith (betaLipConst Kf Kc β)` by the finite-population discounted
Bellman operator for `0 ≤ β < 1`. -/
theorem lipschitzWith_mdpDiscountedBellmanOp_finite
    (hLip : LipschitzRegularity f c Kf Kc) (N : ℕ) [NeZero N] {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (v : ↥(empiricalSimplex N 1 X) →ᵇ ℝ)
    (hv : LipschitzWith (betaLipConst Kf Kc β) v) :
    LipschitzWith (betaLipConst Kf Kc β)
      (@mdpDiscountedBellmanOp _ _ _ (compactSpace_empiricalSimplex N) _ _ _
        (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) ((continuous_finiteStageCost N hLip).congr fun ⟨_, _⟩ ↦ rfl)
        (fun _ hφ ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := N) hLip hφ)
        (isContinuousCorrespondence_finiteAdmissibleActions N) β v) :=
  lipschitzWith_mdpDiscountedBellmanOp_finite_of_le Pw P0 f hf hLip N hβ₀
    (betaLipConst_bellman_eq hLip.Kf_nonneg hLip.two_mul_Kf_lt_one hLip.Kc_nonneg hβ₁.le).le
    v hv

/-- Preservation of the uniform Lipschitz modulus `unifLipConst Kf Kc` by the finite-population
discounted Bellman operator for `0 ≤ β < 1`. -/
theorem lipschitzWith_mdpDiscountedBellmanOp_finite_unif
    (hLip : LipschitzRegularity f c Kf Kc) (N : ℕ) [NeZero N] {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (v : ↥(empiricalSimplex N 1 X) →ᵇ ℝ)
    (hv : LipschitzWith (unifLipConst Kf Kc) v) :
    LipschitzWith (unifLipConst Kf Kc)
      (@mdpDiscountedBellmanOp _ _ _ (compactSpace_empiricalSimplex N) _ _ _
        (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) ((continuous_finiteStageCost N hLip).congr fun ⟨_, _⟩ ↦ rfl)
        (fun _ hφ ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := N) hLip hφ)
        (isContinuousCorrespondence_finiteAdmissibleActions N) β v) :=
  lipschitzWith_mdpDiscountedBellmanOp_finite_of_le Pw P0 f hf hLip N hβ₀
    (unifLipConst_bellman_le hLip.Kf_nonneg hLip.two_mul_Kf_lt_one hLip.Kc_nonneg hβ₁.le)
    v hv

/-- **`fin_equi`**: `betaLipConst Kf Kc β`-Lipschitz regularity of the finite-population optimal
discounted value function `optDiscountedCost ... β` for `0 ≤ β < 1`. -/
theorem abs_optDiscountedCost_finite_sub_le (hLip : LipschitzRegularity f c Kf Kc)
    (N : ℕ) [NeZero N] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (μ μ' : ↥(empiricalSimplex N 1 X)) :
    |optDiscountedCost (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) β μ -
      optDiscountedCost (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) β μ'| ≤
      (2 * Kc / (1 - 2 * Kf * β)) * dist μ.1 μ'.1 := by
  have : BorelSpace ↥(empiricalSimplex N 1 X) := borelSpace_empiricalSimplex_one N
  have : CompactSpace ↥(empiricalSimplex N 1 X) := compactSpace_empiricalSimplex N
  have hLipOpt := lipschitzWith_optDiscountedBCF (finiteAdmissibleActions N)
    (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c)
    (continuous_uncurry_finiteStageCost hLip)
    (fun _ hφ ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := N) hLip hφ)
    (isContinuousCorrespondence_finiteAdmissibleActions N) hβ₀ hβ₁
    (lipschitzWith_mdpDiscountedBellmanOp_finite Pw P0 f hf hLip N hβ₀ hβ₁)
  have hdist := hLipOpt.dist_le_mul μ μ'
  rw [Real.dist_eq, ← optDiscountedCost_finite_eq_bcf Pw P0 f hf hLip N hβ₀ hβ₁ μ,
    ← optDiscountedCost_finite_eq_bcf Pw P0 f hf hLip N hβ₀ hβ₁ μ', Subtype.dist_eq,
    coe_betaLipConst hLip.Kf_nonneg hLip.two_mul_Kf_lt_one hLip.Kc_nonneg hβ₁.le] at hdist
  exact hdist

/-- Uniform `β`-independent `unifLipConst Kf Kc` equicontinuity of finite-population optimal
discounted values for `0 ≤ β < 1`. -/
theorem abs_optDiscountedCost_finite_sub_le_unif (hLip : LipschitzRegularity f c Kf Kc)
    (N : ℕ) [NeZero N] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (μ μ' : ↥(empiricalSimplex N 1 X)) :
    |optDiscountedCost (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) β μ -
      optDiscountedCost (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) β μ'| ≤
      (unifLipConst Kf Kc : ℝ) * dist μ.1 μ'.1 := by
  refine (abs_optDiscountedCost_finite_sub_le Pw P0 f hf hLip N hβ₀ hβ₁ μ μ').trans ?_
  rw [← coe_betaLipConst hLip.Kf_nonneg hLip.two_mul_Kf_lt_one hLip.Kc_nonneg hβ₁.le]
  exact mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr (betaLipConst_le_unifLipConst hLip.Kf_nonneg hLip.two_mul_Kf_lt_one
      hLip.Kc_nonneg hβ₁.le))
    dist_nonneg

/-- Uniform `β`- and `N`-independent bound `|finiteRelDiscountedVal ...| ≤ unifRelValBound`. -/
theorem abs_finiteRelDiscountedVal_le (hLip : LipschitzRegularity f c Kf Kc)
    (N : ℕ) [NeZero N] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (μ₀ μ : ↥(empiricalSimplex N 1 X)) :
    |finiteRelDiscountedVal Pw P0 f hf hLip N β μ₀ μ| ≤ unifRelValBound X Kf Kc := by
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  rw [finiteRelDiscountedVal_apply Pw P0 f hf hLip N hβ₀ hβ₁ μ₀ μ]
  refine (abs_optDiscountedCost_finite_sub_le_unif Pw P0 f hf hLip N hβ₀ hβ₁ μ μ₀).trans ?_
  rw [unifRelValBound_def]
  exact mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ μ.1) (Set.mem_univ μ₀.1))
    (unifLipConst Kf Kc).coe_nonneg

/-- **Theorem 3**: for every `N ≥ 1`, there exists an ACOE solution
`(jstar, h)` with `h` `(unifLipConst Kf Kc)`-Lipschitz and bounded uniformly over `N` by
`unifRelValBound X Kf Kc`, together with an optimal Borel measurable admissible stationary
deterministic Markov policy `gstar`. -/
theorem exists_vanishingDiscount_acoe_finite [Nonempty X]
    (hLip : LipschitzRegularity f c Kf Kc) (N : ℕ) [NeZero N] :
    ∃ (jstar : ℝ) (h : ↥(empiricalSimplex N 1 X) →ᵇ ℝ)
      (gstar : ↥(empiricalSimplex N 1 X) → ↥(empiricalSimplex N 1 (U × X)))
      (hgstar : Measurable gstar),
      LipschitzWith (unifLipConst Kf Kc) h ∧
      (∀ μ, |h μ| ≤ unifRelValBound X Kf Kc) ∧
      (∀ μ, jstar + h μ = sInf ((fun Θ ↦ finiteStageCost N c μ Θ +
        ∫ μ₁, h μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ)) ''
          finiteAdmissibleActions N μ)) ∧
      (∀ μ, gstar μ ∈ finiteAdmissibleActions N μ) ∧
      (∀ μ, jstar + h μ = finiteStageCost N c μ (gstar μ) +
        ∫ μ₁, h μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, gstar μ)) ∧
      IsAdmissiblePolicy (finiteAdmissibleActions (U := U) N)
        (HistoryPolicy.ofMarkov gstar hgstar) ∧
      (∀ μ, optAverageCost (finiteAdmissibleActions (U := U) N)
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) μ = jstar) ∧
      (∀ μ, averageCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c)
        (HistoryPolicy.ofMarkov gstar hgstar) μ = jstar) := by
  have : BorelSpace ↥(empiricalSimplex N 1 X) := borelSpace_empiricalSimplex_one N
  have : BorelSpace ↥(empiricalSimplex N 1 (U × X)) := borelSpace_empiricalSimplex_one N
  have : CompactSpace ↥(empiricalSimplex N 1 X) := compactSpace_empiricalSimplex N
  have : CompactSpace ↥(empiricalSimplex N 1 (U × X)) := compactSpace_empiricalSimplex N
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let μ₀ : ↥(empiricalSimplex N 1 X) :=
    ⟨empiricalMeasureToWassersteinSpace 1 (fun _ ↦ x₀),
      empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 _⟩
  have : Nonempty ↥(empiricalSimplex N 1 X) := ⟨μ₀⟩
  have : Nonempty ↥(empiricalSimplex N 1 (U × X)) :=
    ⟨finiteConstActionLift N (Classical.arbitrary U) μ₀⟩
  have hGraph : MeasurableSet
      (SetValuedMap.graph (finiteAdmissibleActions (U := U) (X := X) N)) :=
    measurableSet_graph_finiteAdmissibleActions N
  obtain ⟨jstar, hstar, gstar, hgstar, hstar_lip, -, hstar_bdd, hacoe, hmem, hmin, hopt, havg⟩ :=
    exists_vanishingDiscount_acoe_of_lipschitz
      (isContinuousCorrespondence_finiteAdmissibleActions N)
      hGraph (finiteTransitionKernel Pw P0 f hf) (continuous_uncurry_finiteStageCost hLip)
      (fun _ hφ ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := N) hLip hφ) μ₀
      (fun β hβ₀ hβ₁ v hv ↦
        lipschitzWith_mdpDiscountedBellmanOp_finite_unif Pw P0 f hf hLip N hβ₀.le hβ₁ v hv)
  have hU_meas : ∀ μ : ↥(empiricalSimplex N 1 X),
      MeasurableSet (finiteAdmissibleActions (U := U) N μ) :=
    fun μ ↦ (measurable_const.prodMk measurable_id) hGraph
  have h_unif_bdd : ∀ μ, |hstar μ| ≤ unifRelValBound X Kf Kc := fun μ ↦
    (hstar_bdd μ).trans (by
      rw [unifRelValBound_def]
      exact mul_le_mul_of_nonneg_left (diam_empiricalSimplex_le N X)
        (unifLipConst Kf Kc).coe_nonneg)
  exact ⟨jstar, hstar, gstar, hgstar, hstar_lip, h_unif_bdd, hacoe, hmem, hmin,
    isAdmissiblePolicy_ofMarkov_of_measurableSet hU_meas hgstar hmem, hopt, havg⟩

/-- **Proposition 1**: full vanishing-discount limit
`(1 - β) * K_β^{N,*}(μ) → K_∞^{N,*}(μ)` as `β → 1⁻` for every `N ≥ 1` and `μ ∈ P_N(X)`. -/
theorem tendsto_one_sub_mul_optDiscountedCost_finite (hLip : LipschitzRegularity f c Kf Kc)
    (N : ℕ) [NeZero N] (μ : ↥(empiricalSimplex N 1 X)) :
    Tendsto (fun β ↦ (1 - β) * optDiscountedCost (finiteAdmissibleActions (U := U) N)
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) β μ)
      (𝓝[<] 1)
      (𝓝 (optAverageCost (finiteAdmissibleActions (U := U) N)
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) μ)) := by
  have : BorelSpace ↥(empiricalSimplex N 1 X) := borelSpace_empiricalSimplex_one N
  have : BorelSpace ↥(empiricalSimplex N 1 (U × X)) := borelSpace_empiricalSimplex_one N
  have : CompactSpace ↥(empiricalSimplex N 1 X) := compactSpace_empiricalSimplex N
  have : CompactSpace ↥(empiricalSimplex N 1 (U × X)) := compactSpace_empiricalSimplex N
  have : Nonempty ↥(empiricalSimplex N 1 X) := ⟨μ⟩
  have : Nonempty ↥(empiricalSimplex N 1 (U × X)) :=
    ⟨finiteConstActionLift N (Classical.arbitrary U) μ⟩
  exact tendsto_one_sub_mul_optDiscountedCost_nhdsWithin
    (isContinuousCorrespondence_finiteAdmissibleActions N)
    (measurableSet_graph_finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
    (continuous_uncurry_finiteStageCost hLip)
    (fun _ hφ ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := N) hLip hφ)
    (fun β hβ₀ hβ₁ v hv ↦
      lipschitzWith_mdpDiscountedBellmanOp_finite_unif Pw P0 f hf hLip N hβ₀.le hβ₁ v hv) μ

end FinitePopulation

/-! ### 3. Section 3.2: Infinite-Population Equicontinuity, Theorem 4, and Proposition 2 -/

section InfinitePopulation

variable {X U W W₀ : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace W] (Pw : Measure W) [IsProbabilityMeasure Pw]
  [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
  {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}

omit [CompactSpace U] in
private lemma infAdmissibleActions_nonempty_of_compact (μ : TauCeti.WassersteinSpace 1 X) :
    (infAdmissibleActions (U := U) μ).Nonempty :=
  ⟨constActionLift (Classical.arbitrary U) μ, constActionLift_mem_infAdmissibleActions _ μ⟩

omit [Nonempty U] in
private lemma bddBelow_infBellmanImage (hLip : LipschitzRegularity f c Kf Kc) (β : ℝ)
    (v : TauCeti.WassersteinSpace 1 X →ᵇ ℝ) (μ : TauCeti.WassersteinSpace 1 X) :
    BddBelow ((fun Θ ↦ stageCost c μ Θ +
      β * ∫ μ₁, v μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ)) ''
        infAdmissibleActions μ) := by
  obtain ⟨Ck, -, hk_bdd⟩ := exists_abs_stageCost_le hLip
  refine ⟨-(Ck + |β| * ‖v‖), ?_⟩
  rintro _ ⟨Θ, -, rfl⟩
  have h1 := (abs_le.mp (hk_bdd μ Θ)).1
  have hv_int : |∫ μ₁, v μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ)| ≤ ‖v‖ :=
    abs_integral_le_of_bound (infTransitionKernel Pw P0 f hf (μ, Θ)) fun ν ↦ by
      simpa [Real.norm_eq_abs] using v.norm_coe_le_norm ν
  have h2 : |β * ∫ μ₁, v μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ)| ≤ |β| * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv_int (abs_nonneg β)
  linarith [(abs_le.mp h2).1]

/-- Infinite-population relative discounted value function
`h_β(μ) = K_β^*(μ) - K_β^*(μ₀)` anchored at `μ₀ ∈ P₁(X)`. -/
def infRelDiscountedVal (hLip : LipschitzRegularity f c Kf Kc)
    (β : ℝ) (μ₀ : TauCeti.WassersteinSpace 1 X) :
    TauCeti.WassersteinSpace 1 X →ᵇ ℝ :=
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  relDiscountedValue infAdmissibleActions (infTransitionKernel Pw P0 f hf)
    (stageCost c) (continuous_uncurry_stageCost hLip)
    (fun _ hv ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hv)
    isContinuousCorrespondence_infAdmissibleActions β μ₀

private lemma optDiscountedCost_inf_eq_bcf (hLip : LipschitzRegularity f c Kf Kc)
    [CompactSpace (TauCeti.WassersteinSpace 1 X)] [BorelSpace (TauCeti.WassersteinSpace 1 X)]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (μ : TauCeti.WassersteinSpace 1 X) :
    optDiscountedCost infAdmissibleActions (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
      optDiscountedBCF infAdmissibleActions (infTransitionKernel Pw P0 f hf)
        (stageCost c) (continuous_uncurry_stageCost hLip)
        (fun _ hv ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hv)
        isContinuousCorrespondence_infAdmissibleActions β μ := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  exact optDiscountedCost_eq_optDiscountedBCF isContinuousCorrespondence_infAdmissibleActions
    measurableSet_graph_infAdmissibleActions (infTransitionKernel Pw P0 f hf)
    (continuous_uncurry_stageCost hLip)
    (fun _ hv ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hv) hβ₀ hβ₁ μ

/-- Pointwise evaluation formula for `infRelDiscountedVal` when `0 ≤ β < 1`. -/
theorem infRelDiscountedVal_apply (hLip : LipschitzRegularity f c Kf Kc)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (μ₀ μ : TauCeti.WassersteinSpace 1 X) :
    infRelDiscountedVal Pw P0 f hf hLip β μ₀ μ =
      optDiscountedCost infAdmissibleActions (infTransitionKernel Pw P0 f hf)
        (stageCost c) β μ -
      optDiscountedCost infAdmissibleActions (infTransitionKernel Pw P0 f hf)
        (stageCost c) β μ₀ := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  change relDiscountedValue infAdmissibleActions (infTransitionKernel Pw P0 f hf)
    (stageCost c) (continuous_uncurry_stageCost hLip)
    (fun _ hv ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hv)
    isContinuousCorrespondence_infAdmissibleActions β μ₀ μ = _
  rw [relDiscountedValue_apply,
    optDiscountedCost_inf_eq_bcf Pw P0 f hf hLip hβ₀ hβ₁ μ,
    optDiscountedCost_inf_eq_bcf Pw P0 f hf hLip hβ₀ hβ₁ μ₀]

/-- Normalization `infRelDiscountedVal ... β μ₀ μ₀ = 0` at the anchor state `μ₀`. -/
@[simp, grind =]
theorem infRelDiscountedVal_self (hLip : LipschitzRegularity f c Kf Kc)
    (β : ℝ) (μ₀ : TauCeti.WassersteinSpace 1 X) :
    infRelDiscountedVal Pw P0 f hf hLip β μ₀ μ₀ = 0 := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  change relDiscountedValue infAdmissibleActions (infTransitionKernel Pw P0 f hf)
    (stageCost c) (continuous_uncurry_stageCost hLip)
    (fun _ hv ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hv)
    isContinuousCorrespondence_infAdmissibleActions β μ₀ μ₀ = 0
  exact relDiscountedValue_self _ _ _ _ _ _ β μ₀

private lemma lipschitzWith_mdpDiscountedBellmanOp_inf_of_le
    (hLip : LipschitzRegularity f c Kf Kc) {β : ℝ} (hβ₀ : 0 ≤ β)
    {L : ℝ≥0} (hL : 2 * Kc + (L : ℝ) * (2 * Kf) * β ≤ L)
    (v : TauCeti.WassersteinSpace 1 X →ᵇ ℝ) (hv : LipschitzWith L v) :
    LipschitzWith L
      (@mdpDiscountedBellmanOp _ _ _ (compactSpace_wassersteinSpace ENNReal.one_ne_top) _ _ _
        infAdmissibleActions (infTransitionKernel Pw P0 f hf)
        (stageCost c) (continuous_uncurry_stageCost hLip)
        (fun _ hφ ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hφ)
        isContinuousCorrespondence_infAdmissibleActions β v) := by
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  refine LipschitzWith.of_dist_le_mul fun μ μ' ↦ ?_
  rw [Real.dist_eq, mdpDiscountedBellmanOp_apply, mdpDiscountedBellmanOp_apply]
  refine (abs_sInf_coupled_sub_le (infAdmissibleActions_nonempty_of_compact (U := U))
    (bddBelow_infBellmanImage Pw P0 f hf hLip β v)
    (C := 2 * Kc + (L : ℝ) * (2 * Kf) * β) (fun z z' Θ hΘ ↦ ?_) μ μ').trans
    (mul_le_mul_of_nonneg_right hL dist_nonneg)
  obtain ⟨Θ', hΘ', hcost, hker⟩ := inf_coupled_cost_and_transition_bound Pw P0 hf hLip z z' hΘ
  refine ⟨Θ', hΘ', ?_⟩
  have hv_int := hker v L.coe_nonneg fun ν₁ ν₂ ↦ by
    simpa [Real.dist_eq] using hv.dist_le_mul ν₁ ν₂
  have hsplit : (stageCost c z Θ + β * ∫ μ₁, v μ₁ ∂infTransitionKernel Pw P0 f hf (z, Θ)) -
      (stageCost c z' Θ' + β * ∫ μ₁, v μ₁ ∂infTransitionKernel Pw P0 f hf (z', Θ')) =
      (stageCost c z Θ - stageCost c z' Θ') +
        β * (∫ μ₁, v μ₁ ∂infTransitionKernel Pw P0 f hf (z, Θ) -
          ∫ μ₁, v μ₁ ∂infTransitionKernel Pw P0 f hf (z', Θ')) := by ring
  rw [hsplit]
  calc |(stageCost c z Θ - stageCost c z' Θ') +
          β * (∫ μ₁, v μ₁ ∂infTransitionKernel Pw P0 f hf (z, Θ) -
            ∫ μ₁, v μ₁ ∂infTransitionKernel Pw P0 f hf (z', Θ'))|
      ≤ |stageCost c z Θ - stageCost c z' Θ'| +
          |β * (∫ μ₁, v μ₁ ∂infTransitionKernel Pw P0 f hf (z, Θ) -
            ∫ μ₁, v μ₁ ∂infTransitionKernel Pw P0 f hf (z', Θ'))| := abs_add_le _ _
    _ ≤ 2 * Kc * dist z z' + β * (((L : ℝ) * (2 * Kf)) * dist z z') := by
        rw [abs_mul, abs_of_nonneg hβ₀]
        exact add_le_add hcost (mul_le_mul_of_nonneg_left hv_int hβ₀)
    _ = (2 * Kc + (L : ℝ) * (2 * Kf) * β) * dist z z' := by ring

/-- Preservation of `LipschitzWith (betaLipConst Kf Kc β)` by the infinite-population discounted
Bellman operator for `0 ≤ β < 1`. -/
theorem lipschitzWith_mdpDiscountedBellmanOp_inf
    (hLip : LipschitzRegularity f c Kf Kc) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (v : TauCeti.WassersteinSpace 1 X →ᵇ ℝ)
    (hv : LipschitzWith (betaLipConst Kf Kc β) v) :
    LipschitzWith (betaLipConst Kf Kc β)
      (@mdpDiscountedBellmanOp _ _ _ (compactSpace_wassersteinSpace ENNReal.one_ne_top) _ _ _
        infAdmissibleActions (infTransitionKernel Pw P0 f hf)
        (stageCost c) ((continuous_stageCost hLip).congr fun ⟨_, _⟩ ↦ rfl)
        (fun _ hφ ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hφ)
        isContinuousCorrespondence_infAdmissibleActions β v) :=
  lipschitzWith_mdpDiscountedBellmanOp_inf_of_le Pw P0 f hf hLip hβ₀
    (betaLipConst_bellman_eq hLip.Kf_nonneg hLip.two_mul_Kf_lt_one hLip.Kc_nonneg hβ₁.le).le
    v hv

/-- Preservation of the uniform Lipschitz modulus `unifLipConst Kf Kc` by the infinite-population
discounted Bellman operator for `0 ≤ β < 1`. -/
theorem lipschitzWith_mdpDiscountedBellmanOp_inf_unif
    (hLip : LipschitzRegularity f c Kf Kc) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (v : TauCeti.WassersteinSpace 1 X →ᵇ ℝ)
    (hv : LipschitzWith (unifLipConst Kf Kc) v) :
    LipschitzWith (unifLipConst Kf Kc)
      (@mdpDiscountedBellmanOp _ _ _ (compactSpace_wassersteinSpace ENNReal.one_ne_top) _ _ _
        infAdmissibleActions (infTransitionKernel Pw P0 f hf)
        (stageCost c) ((continuous_stageCost hLip).congr fun ⟨_, _⟩ ↦ rfl)
        (fun _ hφ ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hφ)
        isContinuousCorrespondence_infAdmissibleActions β v) :=
  lipschitzWith_mdpDiscountedBellmanOp_inf_of_le Pw P0 f hf hLip hβ₀
    (unifLipConst_bellman_le hLip.Kf_nonneg hLip.two_mul_Kf_lt_one hLip.Kc_nonneg hβ₁.le)
    v hv

/-- **`inf_equi`**: `betaLipConst Kf Kc β`-Lipschitz regularity of the infinite-population optimal
discounted value function `optDiscountedCost ... β` for `0 ≤ β < 1`. -/
theorem abs_optDiscountedCost_inf_sub_le (hLip : LipschitzRegularity f c Kf Kc)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (μ μ' : TauCeti.WassersteinSpace 1 X) :
    |optDiscountedCost infAdmissibleActions (infTransitionKernel Pw P0 f hf)
        (stageCost c) β μ -
      optDiscountedCost infAdmissibleActions (infTransitionKernel Pw P0 f hf)
        (stageCost c) β μ'| ≤
      (2 * Kc / (1 - 2 * Kf * β)) * dist μ μ' := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have hLipOpt := lipschitzWith_optDiscountedBCF infAdmissibleActions
    (infTransitionKernel Pw P0 f hf) (stageCost c) (continuous_uncurry_stageCost hLip)
    (fun _ hφ ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hφ)
    isContinuousCorrespondence_infAdmissibleActions hβ₀ hβ₁
    (lipschitzWith_mdpDiscountedBellmanOp_inf Pw P0 f hf hLip hβ₀ hβ₁)
  have hdist := hLipOpt.dist_le_mul μ μ'
  rw [Real.dist_eq, ← optDiscountedCost_inf_eq_bcf Pw P0 f hf hLip hβ₀ hβ₁ μ,
    ← optDiscountedCost_inf_eq_bcf Pw P0 f hf hLip hβ₀ hβ₁ μ',
    coe_betaLipConst hLip.Kf_nonneg hLip.two_mul_Kf_lt_one hLip.Kc_nonneg hβ₁.le] at hdist
  exact hdist

/-- Uniform `β`-independent `unifLipConst Kf Kc` equicontinuity of infinite-population optimal
discounted values for `0 ≤ β < 1`. -/
theorem abs_optDiscountedCost_inf_sub_le_unif (hLip : LipschitzRegularity f c Kf Kc)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (μ μ' : TauCeti.WassersteinSpace 1 X) :
    |optDiscountedCost infAdmissibleActions (infTransitionKernel Pw P0 f hf)
        (stageCost c) β μ -
      optDiscountedCost infAdmissibleActions (infTransitionKernel Pw P0 f hf)
        (stageCost c) β μ'| ≤
      (unifLipConst Kf Kc : ℝ) * dist μ μ' := by
  refine (abs_optDiscountedCost_inf_sub_le Pw P0 f hf hLip hβ₀ hβ₁ μ μ').trans ?_
  rw [← coe_betaLipConst hLip.Kf_nonneg hLip.two_mul_Kf_lt_one hLip.Kc_nonneg hβ₁.le]
  exact mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr (betaLipConst_le_unifLipConst hLip.Kf_nonneg hLip.two_mul_Kf_lt_one
      hLip.Kc_nonneg hβ₁.le))
    dist_nonneg

/-- Uniform `β`-independent bound `|infRelDiscountedVal ...| ≤ unifRelValBound`. -/
theorem abs_infRelDiscountedVal_le (hLip : LipschitzRegularity f c Kf Kc)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (μ₀ μ : TauCeti.WassersteinSpace 1 X) :
    |infRelDiscountedVal Pw P0 f hf hLip β μ₀ μ| ≤ unifRelValBound X Kf Kc := by
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  rw [infRelDiscountedVal_apply Pw P0 f hf hLip hβ₀ hβ₁ μ₀ μ]
  refine (abs_optDiscountedCost_inf_sub_le_unif Pw P0 f hf hLip hβ₀ hβ₁ μ μ₀).trans ?_
  rw [unifRelValBound_def]
  exact mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ μ) (Set.mem_univ μ₀))
    (unifLipConst Kf Kc).coe_nonneg

/-- **Theorem 4**: there exists an infinite-population ACOE solution
`(jstar, h)` with `h` `(unifLipConst Kf Kc)`-Lipschitz and bounded by `unifRelValBound X Kf Kc`,
together with an optimal Borel measurable admissible stationary deterministic Markov policy
`gstar`. -/
theorem exists_vanishingDiscount_acoe_inf [Nonempty X] (hLip : LipschitzRegularity f c Kf Kc) :
    ∃ (jstar : ℝ) (h : TauCeti.WassersteinSpace 1 X →ᵇ ℝ)
      (gstar : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X))
      (hgstar : Measurable gstar),
      LipschitzWith (unifLipConst Kf Kc) h ∧
      (∀ μ, |h μ| ≤ unifRelValBound X Kf Kc) ∧
      (∀ μ, jstar + h μ = sInf ((fun Θ ↦ stageCost c μ Θ +
        ∫ μ₁, h μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ)) ''
          infAdmissibleActions μ)) ∧
      (∀ μ, gstar μ ∈ infAdmissibleActions μ) ∧
      (∀ μ, jstar + h μ = stageCost c μ (gstar μ) +
        ∫ μ₁, h μ₁ ∂infTransitionKernel Pw P0 f hf (μ, gstar μ)) ∧
      IsAdmissiblePolicy (infAdmissibleActions (U := U))
        (HistoryPolicy.ofMarkov gstar hgstar) ∧
      (∀ μ, optAverageCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) μ = jstar) ∧
      (∀ μ, averageCost (infTransitionKernel Pw P0 f hf) (stageCost c)
        (HistoryPolicy.ofMarkov gstar hgstar) μ = jstar) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let μ₀ : TauCeti.WassersteinSpace 1 X :=
    TauCeti.WassersteinSpace.mk ⟨Measure.dirac x₀, inferInstance⟩
      (TauCeti.hasFiniteMoment_dirac 1 x₀)
  have : Nonempty (TauCeti.WassersteinSpace 1 X) := ⟨μ₀⟩
  have : Nonempty (TauCeti.WassersteinSpace 1 (U × X)) :=
    ⟨constActionLift (Classical.arbitrary U) μ₀⟩
  have hGraph : MeasurableSet (SetValuedMap.graph (infAdmissibleActions (U := U) (X := X))) :=
    measurableSet_graph_infAdmissibleActions
  obtain ⟨jstar, hstar, gstar, hgstar, hstar_lip, -, hstar_bdd, hacoe, hmem, hmin, hopt, havg⟩ :=
    exists_vanishingDiscount_acoe_of_lipschitz isContinuousCorrespondence_infAdmissibleActions
      hGraph (infTransitionKernel Pw P0 f hf) (continuous_uncurry_stageCost hLip)
      (fun _ hφ ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hφ) μ₀
      (fun β hβ₀ hβ₁ v hv ↦
        lipschitzWith_mdpDiscountedBellmanOp_inf_unif Pw P0 f hf hLip hβ₀.le hβ₁ v hv)
  have hU_meas : ∀ μ : TauCeti.WassersteinSpace 1 X,
      MeasurableSet (infAdmissibleActions (U := U) μ) :=
    fun μ ↦ (measurable_const.prodMk measurable_id) hGraph
  have h_unif_bdd : ∀ μ, |hstar μ| ≤ unifRelValBound X Kf Kc := fun μ ↦
    (hstar_bdd μ).trans (by rw [unifRelValBound_def])
  exact ⟨jstar, hstar, gstar, hgstar, hstar_lip, h_unif_bdd, hacoe, hmem, hmin,
    isAdmissiblePolicy_ofMarkov_of_measurableSet hU_meas hgstar hmem, hopt, havg⟩

/-- **Proposition 2**: full vanishing-discount limit
`(1 - β) * K_β^*(μ) → K_∞^*(μ)` as `β → 1⁻` for every `μ ∈ P₁(X)`. -/
theorem tendsto_one_sub_mul_optDiscountedCost_inf (hLip : LipschitzRegularity f c Kf Kc)
    (μ : TauCeti.WassersteinSpace 1 X) :
    Tendsto (fun β ↦ (1 - β) * optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β μ)
      (𝓝[<] 1)
      (𝓝 (optAverageCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) μ)) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : Nonempty (TauCeti.WassersteinSpace 1 X) := ⟨μ⟩
  have : Nonempty (TauCeti.WassersteinSpace 1 (U × X)) :=
    ⟨constActionLift (Classical.arbitrary U) μ⟩
  exact tendsto_one_sub_mul_optDiscountedCost_nhdsWithin
    isContinuousCorrespondence_infAdmissibleActions measurableSet_graph_infAdmissibleActions
    (infTransitionKernel Pw P0 f hf) (continuous_uncurry_stageCost hLip)
    (fun _ hφ ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hφ)
    (fun β hβ₀ hβ₁ v hv ↦
      lipschitzWith_mdpDiscountedBellmanOp_inf_unif Pw P0 f hf hLip hβ₀.le hβ₁ v hv) μ

end InfinitePopulation

/-! ### 4. Section 4.1: Uniform ACOE Finite-Horizon Sandwich -/

section UniformFiniteHorizon

variable {X U W W₀ : Type*}
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace W] (Pw : Measure W) [IsProbabilityMeasure Pw]
  [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
  {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}

/-- **Eq. (finite population)**: for all `N ≥ 1`, `T ≥ 1`, and
`μ ∈ P_N(X)`, `|T⁻¹ * K_T^{N,*}(μ) - K_∞^{N,*}(μ)| ≤ 2 * unifRelValBound X Kf Kc / T`,
uniformly in `N` and `μ`. -/
theorem abs_finiteHorizonCost_div_sub_optAverageCost_finite_le
    (hLip : LipschitzRegularity f c Kf Kc) (N : ℕ) [NeZero N] {T : ℕ} (hT : 0 < T)
    (μ : ↥(empiricalSimplex N 1 X)) :
    |(T : ℝ)⁻¹ * optFiniteHorizonCost (finiteAdmissibleActions (U := U) N)
          (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) T μ -
        optAverageCost (finiteAdmissibleActions (U := U) N)
          (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) μ| ≤
      2 * unifRelValBound X Kf Kc / (T : ℝ) := by
  have : BorelSpace ↥(empiricalSimplex N 1 X) := borelSpace_empiricalSimplex_one N
  have : BorelSpace ↥(empiricalSimplex N 1 (U × X)) := borelSpace_empiricalSimplex_one N
  obtain ⟨Ck, -, hk_bdd⟩ := exists_abs_finiteStageCost_le N hLip
  obtain ⟨jstar, h, gstar, hgstar, -, h_bdd, hacoe, hmem, hmin, -, hopt, -⟩ :=
    exists_vanishingDiscount_acoe_finite Pw P0 f hf hLip N
  have hs := acoe_finiteHorizon_sandwich (measurableSet_graph_finiteAdmissibleActions N)
    (finiteTransitionKernel Pw P0 f hf) (measurable_uncurry_finiteStageCost hLip)
    hk_bdd h.continuous.measurable h_bdd hacoe hgstar hmem hmin hT μ
  rw [hopt μ, ← div_eq_inv_mul]
  exact abs_sub_le_of_sandwich hs.1 (hs.2.1.trans hs.2.2)

/-- **Eq. (infinite population)**: for all `T ≥ 1` and `μ ∈ P₁(X)`,
`|T⁻¹ * K_T^*(μ) - K_∞^*(μ)| ≤ 2 * unifRelValBound X Kf Kc / T`. -/
theorem abs_finiteHorizonCost_div_sub_optAverageCost_inf_le
    (hLip : LipschitzRegularity f c Kf Kc) {T : ℕ} (hT : 0 < T)
    (μ : TauCeti.WassersteinSpace 1 X) :
    |(T : ℝ)⁻¹ * optFiniteHorizonCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) T μ -
        optAverageCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) μ| ≤
      2 * unifRelValBound X Kf Kc / (T : ℝ) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  obtain ⟨Ck, -, hk_bdd⟩ := exists_abs_stageCost_le hLip
  obtain ⟨jstar, h, gstar, hgstar, -, h_bdd, hacoe, hmem, hmin, -, hopt, -⟩ :=
    exists_vanishingDiscount_acoe_inf Pw P0 f hf hLip
  have hs := acoe_finiteHorizon_sandwich measurableSet_graph_infAdmissibleActions
    (infTransitionKernel Pw P0 f hf) (measurable_uncurry_stageCost hLip)
    hk_bdd h.continuous.measurable h_bdd hacoe hgstar hmem hmin hT μ
  rw [hopt μ, ← div_eq_inv_mul]
  exact abs_sub_le_of_sandwich hs.1 (hs.2.1.trans hs.2.2)

/-- **Eq.**: `T⁻¹ * K_T^{N,*}(μ) - K_∞^{N,*}(μ) → 0` as `T → ∞`
uniformly over all population sizes `N ≥ 1` and initial distributions `μ ∈ P_N(X)`, and
simultaneously `T⁻¹ * K_T^*(μ∞) - K_∞^*(μ∞) → 0` uniformly over `μ∞ ∈ P₁(X)`. -/
theorem tendsto_finiteHorizonCost_div_sub_optAverageCost_finite_uniform
    (hLip : LipschitzRegularity f c Kf Kc) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ (T : ℕ), T₀ ≤ T →
      (∀ (N : ℕ) [NeZero N] (μ : ↥(empiricalSimplex N 1 X)),
        |(T : ℝ)⁻¹ * optFiniteHorizonCost (finiteAdmissibleActions (U := U) N)
              (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) T μ -
            optAverageCost (finiteAdmissibleActions (U := U) N)
              (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) μ| < ε) ∧
      (∀ (μ : TauCeti.WassersteinSpace 1 X),
        |(T : ℝ)⁻¹ * optFiniteHorizonCost (infAdmissibleActions (U := U))
              (infTransitionKernel Pw P0 f hf) (stageCost c) T μ -
            optAverageCost (infAdmissibleActions (U := U))
              (infTransitionKernel Pw P0 f hf) (stageCost c) μ| < ε) := by
  have htend : Tendsto (fun T : ℕ ↦ 2 * unifRelValBound X Kf Kc / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds hε))
  refine ⟨max T₁ 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_right T₁ 1)) hT
  have hbound : 2 * unifRelValBound X Kf Kc / (T : ℝ) < ε := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two
      (unifRelValBound_nonneg X Kf Kc)) (Nat.cast_nonneg T))] using
      hT₁ T ((le_max_left T₁ 1).trans hT)
  exact ⟨fun N _ μ ↦
      (abs_finiteHorizonCost_div_sub_optAverageCost_finite_le Pw P0 f hf hLip N hT_pos μ).trans_lt
        hbound,
    fun μ ↦
      (abs_finiteHorizonCost_div_sub_optAverageCost_inf_le Pw P0 f hf hLip hT_pos μ).trans_lt
        hbound⟩

end UniformFiniteHorizon

end Papers.arxiv_2309_11744
