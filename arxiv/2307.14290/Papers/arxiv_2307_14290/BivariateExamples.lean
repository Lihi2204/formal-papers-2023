module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Capaldo, Antonio Di Crescenzo,
   Alessandra Meoli, "Cumulative Information Generating Function and Generalized Gini
   Functions", arXiv:2307.14290 (v2), https://arxiv.org/abs/2307.14290v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14290.Bivariate

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Bivariate CIGF Examples: Discrete Four-Point and Triangular Uniform Laws

Formalizes Examples 6.1 and 6.2 of Section 6 of
`paper_arXiv.tex` (`arXiv:2307.14290v2`) under standard Lean
axioms:

- **Example 6.1**: symmetric four-point law
  `discreteSymmBivariateMeasure` on $\{0, 1\}^2$ with parameter $\theta \in (-1/4, 1/4)$,
  proving $\mathcal{S}_{(X,Y)} = [0, 1)^2$, $D_{(X,Y)} = \mathbb{R}^2$, and
  $G_{(X,Y)}(\alpha, \beta) = (\frac{1}{4} + \theta)^{\alpha + \beta}$.
- **Example 6.2**: uniform probability law `triangularUniformMeasure` on the standard triangle
  $\mathcal{T} = \{(x, y) : 0 \le x, 0 \le y, x + y \le 1\}$, proving
  $F(x, y) = 2xy$, $\overline{F}(x, y) = (1 - x - y)^2$, $\mathcal{S}_{(X,Y)} = \mathcal{T}^\circ$,
  $D_{(X,Y)} = \{(\alpha, \beta) : \alpha > -1, \beta > -1/2\}$, and
  $G_{(X,Y)}(\alpha, \beta) =
  2^\alpha B(\alpha + 1, 2\beta + 1) B(\alpha + 1, \alpha + 2\beta + 2)$.

## Main declarations

- `Papers.arxiv_2307_14290.discreteSymmBivariateMeasure`,
  `Papers.arxiv_2307_14290.bivariateCigfDomain_discreteSymmBivariateMeasure`,
  `Papers.arxiv_2307_14290.bivariateCigf_discreteSymmBivariateMeasure`
- `Papers.arxiv_2307_14290.triangularDomain`, `Papers.arxiv_2307_14290.triangularInterior`,
  `Papers.arxiv_2307_14290.triangularUniformMeasure`,
  `Papers.arxiv_2307_14290.bivariateCigfDomain_triangularUniformMeasure`,
  `Papers.arxiv_2307_14290.bivariateCigf_triangularUniformMeasure`

## Source correspondence

Formalizes `paper_arXiv.tex` (`arXiv:2307.14290v2`),
lines 1464–1514 (Examples 6.1 and 6.2).

## Source notes

See `Papers/arxiv_2307_14290/README.md` (`## Formalization Notes`) for source notes elsewhere.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2307_14290

/-! ### Example 6.1: Symmetric discrete bivariate law on `{0, 1}²` -/

section DiscreteSymmExample

/-- Symmetric four-point probability measure on $\{0, 1\}^2$ placing mass $\frac{1}{4} + \theta$ at
$(0, 0)$ and $(1, 1)$ and mass $\frac{1}{4} - \theta$ at $(0, 1)$ and $(1, 0)$ for
$\theta \in (-1/4, 1/4)$ (Example 6.1). -/
noncomputable def discreteSymmBivariateMeasure (θ : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 / 4 + θ) • Measure.dirac (0, 0) +
    ENNReal.ofReal (1 / 4 - θ) • Measure.dirac (0, 1) +
    ENNReal.ofReal (1 / 4 - θ) • Measure.dirac (1, 0) +
    ENNReal.ofReal (1 / 4 + θ) • Measure.dirac (1, 1)

/-- Definitional expansion of `discreteSymmBivariateMeasure`. -/
theorem discreteSymmBivariateMeasure_def (θ : ℝ) :
    discreteSymmBivariateMeasure θ =
      ENNReal.ofReal (1 / 4 + θ) • Measure.dirac (0, 0) +
        ENNReal.ofReal (1 / 4 - θ) • Measure.dirac (0, 1) +
        ENNReal.ofReal (1 / 4 - θ) • Measure.dirac (1, 0) +
        ENNReal.ofReal (1 / 4 + θ) • Measure.dirac (1, 1) := by rfl

/-- `discreteSymmBivariateMeasure θ` is a probability measure for $\theta \in (-1/4, 1/4)$. -/
theorem isProbabilityMeasure_discreteSymmBivariateMeasure {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    IsProbabilityMeasure (discreteSymmBivariateMeasure θ) := by
  constructor
  simp only [discreteSymmBivariateMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [hθ.1]) (by linarith [hθ.2]),
    ← ENNReal.ofReal_add (by linarith [hθ.1, hθ.2]) (by linarith [hθ.2]),
    ← ENNReal.ofReal_add (by linarith [hθ.1, hθ.2]) (by linarith [hθ.1])]
  have hsum : 1 / 4 + θ + (1 / 4 - θ) + (1 / 4 - θ) + (1 / 4 + θ) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- Evaluation of `discreteSymmBivariateMeasure θ` on any measurable planar set. -/
theorem discreteSymmBivariateMeasure_apply_of_measurable {θ : ℝ}
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    discreteSymmBivariateMeasure θ S =
      ENNReal.ofReal (1 / 4 + θ) * S.indicator 1 (0, 0) +
        ENNReal.ofReal (1 / 4 - θ) * S.indicator 1 (0, 1) +
        ENNReal.ofReal (1 / 4 - θ) * S.indicator 1 (1, 0) +
        ENNReal.ofReal (1 / 4 + θ) * S.indicator 1 (1, 1) := by
  simp only [discreteSymmBivariateMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]

/-- On $(0, 1) \times (0, 1)$, the joint CDF of `discreteSymmBivariateMeasure θ` equals
$\frac{1}{4} + \theta$. -/
theorem jointCdf_discreteSymmBivariateMeasure_of_mem_Ioo_prod {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) {p : ℝ × ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.jointCdf (discreteSymmBivariateMeasure θ) p.1 p.2 = 1 / 4 + θ := by
  rw [ProbabilityTheory.jointCdf_def, measureReal_def,
    discreteSymmBivariateMeasure_apply_of_measurable (measurableSet_Iic.prod measurableSet_Iic)]
  have h00 : ((0, 0) : ℝ × ℝ) ∈ Set.Iic p.1 ×ˢ Set.Iic p.2 := ⟨hp.1.1.le, hp.2.1.le⟩
  have h01 : ((0, 1) : ℝ × ℝ) ∉ Set.Iic p.1 ×ˢ Set.Iic p.2 :=
    fun h ↦ not_le.mpr hp.2.2 h.2
  have h10 : ((1, 0) : ℝ × ℝ) ∉ Set.Iic p.1 ×ˢ Set.Iic p.2 :=
    fun h ↦ not_le.mpr hp.1.2 h.1
  have h11 : ((1, 1) : ℝ × ℝ) ∉ Set.Iic p.1 ×ˢ Set.Iic p.2 :=
    fun h ↦ not_le.mpr hp.1.2 h.1
  rw [Set.indicator_of_mem h00, Set.indicator_of_notMem h01, Set.indicator_of_notMem h10,
    Set.indicator_of_notMem h11]
  simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
  exact ENNReal.toReal_ofReal (by linarith [hθ.1])

/-- On $(0, 1) \times (0, 1)$, the joint survival function of `discreteSymmBivariateMeasure θ`
equals $\frac{1}{4} + \theta$. -/
theorem jointSurvival_discreteSymmBivariateMeasure_of_mem_Ioo_prod {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) {p : ℝ × ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.jointSurvival (discreteSymmBivariateMeasure θ) p.1 p.2 = 1 / 4 + θ := by
  rw [ProbabilityTheory.jointSurvival_def, measureReal_def,
    discreteSymmBivariateMeasure_apply_of_measurable (measurableSet_Ioi.prod measurableSet_Ioi)]
  have h00 : ((0, 0) : ℝ × ℝ) ∉ Set.Ioi p.1 ×ˢ Set.Ioi p.2 :=
    fun h ↦ not_lt.mpr hp.1.1.le h.1
  have h01 : ((0, 1) : ℝ × ℝ) ∉ Set.Ioi p.1 ×ˢ Set.Ioi p.2 :=
    fun h ↦ not_lt.mpr hp.1.1.le h.1
  have h10 : ((1, 0) : ℝ × ℝ) ∉ Set.Ioi p.1 ×ˢ Set.Ioi p.2 :=
    fun h ↦ not_lt.mpr hp.2.1.le h.2
  have h11 : ((1, 1) : ℝ × ℝ) ∈ Set.Ioi p.1 ×ˢ Set.Ioi p.2 := ⟨hp.1.2, hp.2.2⟩
  rw [Set.indicator_of_notMem h00, Set.indicator_of_notMem h01, Set.indicator_of_notMem h10,
    Set.indicator_of_mem h11]
  simp only [Pi.one_apply, mul_one, mul_zero, zero_add]
  exact ENNReal.toReal_ofReal (by linarith [hθ.1])

/-- Exact active bivariate support domain of `discreteSymmBivariateMeasure θ` is $[0, 1)^2$. -/
theorem bivariateSupportDomain_discreteSymmBivariateMeasure {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    bivariateSupportDomain (discreteSymmBivariateMeasure θ) =
      Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
  ext p
  simp only [mem_bivariateSupportDomain_iff, Set.mem_prod, Set.mem_Ico]
  have h_pos1 : 0 < 1 / 4 + θ := by linarith [hθ.1]
  have hm_iic : MeasurableSet (Set.Iic p.1 ×ˢ Set.Iic p.2) :=
    measurableSet_Iic.prod measurableSet_Iic
  have hm_ioi : MeasurableSet (Set.Ioi p.1 ×ˢ Set.Ioi p.2) :=
    measurableSet_Ioi.prod measurableSet_Ioi
  constructor
  · rintro ⟨hc, hs⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · by_contra hlt
      have hp1 : p.1 < 0 := not_le.mp hlt
      have hc0 : ProbabilityTheory.jointCdf (discreteSymmBivariateMeasure θ) p.1 p.2 = 0 := by
        rw [ProbabilityTheory.jointCdf_def, measureReal_def,
          discreteSymmBivariateMeasure_apply_of_measurable hm_iic]
        have h1 : ((0, 0) : ℝ × ℝ) ∉ Set.Iic p.1 ×ˢ Set.Iic p.2 := fun h ↦ not_le.mpr hp1 h.1
        have h2 : ((0, 1) : ℝ × ℝ) ∉ Set.Iic p.1 ×ˢ Set.Iic p.2 := fun h ↦ not_le.mpr hp1 h.1
        have h3 : ((1, 0) : ℝ × ℝ) ∉ Set.Iic p.1 ×ˢ Set.Iic p.2 :=
          fun h ↦ not_le.mpr (hp1.trans_le zero_le_one) h.1
        have h4 : ((1, 1) : ℝ × ℝ) ∉ Set.Iic p.1 ×ˢ Set.Iic p.2 :=
          fun h ↦ not_le.mpr (hp1.trans_le zero_le_one) h.1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3,
          Set.indicator_of_notMem h4]
        simp
      linarith
    · by_contra hge
      have hp1 : 1 ≤ p.1 := not_lt.mp hge
      have hs0 : ProbabilityTheory.jointSurvival (discreteSymmBivariateMeasure θ) p.1 p.2 = 0 := by
        rw [ProbabilityTheory.jointSurvival_def, measureReal_def,
          discreteSymmBivariateMeasure_apply_of_measurable hm_ioi]
        have h1 : ((0, 0) : ℝ × ℝ) ∉ Set.Ioi p.1 ×ˢ Set.Ioi p.2 :=
          fun h ↦ not_lt.mpr (zero_le_one.trans hp1) h.1
        have h2 : ((0, 1) : ℝ × ℝ) ∉ Set.Ioi p.1 ×ˢ Set.Ioi p.2 :=
          fun h ↦ not_lt.mpr (zero_le_one.trans hp1) h.1
        have h3 : ((1, 0) : ℝ × ℝ) ∉ Set.Ioi p.1 ×ˢ Set.Ioi p.2 := fun h ↦ not_lt.mpr hp1 h.1
        have h4 : ((1, 1) : ℝ × ℝ) ∉ Set.Ioi p.1 ×ˢ Set.Ioi p.2 := fun h ↦ not_lt.mpr hp1 h.1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3,
          Set.indicator_of_notMem h4]
        simp
      linarith
    · by_contra hlt
      have hp2 : p.2 < 0 := not_le.mp hlt
      have hc0 : ProbabilityTheory.jointCdf (discreteSymmBivariateMeasure θ) p.1 p.2 = 0 := by
        rw [ProbabilityTheory.jointCdf_def, measureReal_def,
          discreteSymmBivariateMeasure_apply_of_measurable hm_iic]
        have h1 : ((0, 0) : ℝ × ℝ) ∉ Set.Iic p.1 ×ˢ Set.Iic p.2 := fun h ↦ not_le.mpr hp2 h.2
        have h2 : ((0, 1) : ℝ × ℝ) ∉ Set.Iic p.1 ×ˢ Set.Iic p.2 :=
          fun h ↦ not_le.mpr (hp2.trans_le zero_le_one) h.2
        have h3 : ((1, 0) : ℝ × ℝ) ∉ Set.Iic p.1 ×ˢ Set.Iic p.2 := fun h ↦ not_le.mpr hp2 h.2
        have h4 : ((1, 1) : ℝ × ℝ) ∉ Set.Iic p.1 ×ˢ Set.Iic p.2 :=
          fun h ↦ not_le.mpr (hp2.trans_le zero_le_one) h.2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3,
          Set.indicator_of_notMem h4]
        simp
      linarith
    · by_contra hge
      have hp2 : 1 ≤ p.2 := not_lt.mp hge
      have hs0 : ProbabilityTheory.jointSurvival (discreteSymmBivariateMeasure θ) p.1 p.2 = 0 := by
        rw [ProbabilityTheory.jointSurvival_def, measureReal_def,
          discreteSymmBivariateMeasure_apply_of_measurable hm_ioi]
        have h1 : ((0, 0) : ℝ × ℝ) ∉ Set.Ioi p.1 ×ˢ Set.Ioi p.2 :=
          fun h ↦ not_lt.mpr (zero_le_one.trans hp2) h.2
        have h2 : ((0, 1) : ℝ × ℝ) ∉ Set.Ioi p.1 ×ˢ Set.Ioi p.2 := fun h ↦ not_lt.mpr hp2 h.2
        have h3 : ((1, 0) : ℝ × ℝ) ∉ Set.Ioi p.1 ×ˢ Set.Ioi p.2 :=
          fun h ↦ not_lt.mpr (zero_le_one.trans hp2) h.2
        have h4 : ((1, 1) : ℝ × ℝ) ∉ Set.Ioi p.1 ×ˢ Set.Ioi p.2 := fun h ↦ not_lt.mpr hp2 h.2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3,
          Set.indicator_of_notMem h4]
        simp
      linarith
  · rintro ⟨⟨hp1_0, hp1_1⟩, ⟨hp2_0, hp2_1⟩⟩
    refine ⟨?_, ?_⟩
    · rw [ProbabilityTheory.jointCdf_def, measureReal_def,
        discreteSymmBivariateMeasure_apply_of_measurable hm_iic]
      have h00 : ((0, 0) : ℝ × ℝ) ∈ Set.Iic p.1 ×ˢ Set.Iic p.2 := ⟨hp1_0, hp2_0⟩
      have h01 : ((0, 1) : ℝ × ℝ) ∉ Set.Iic p.1 ×ˢ Set.Iic p.2 :=
        fun h ↦ not_le.mpr hp2_1 h.2
      have h10 : ((1, 0) : ℝ × ℝ) ∉ Set.Iic p.1 ×ˢ Set.Iic p.2 :=
        fun h ↦ not_le.mpr hp1_1 h.1
      have h11 : ((1, 1) : ℝ × ℝ) ∉ Set.Iic p.1 ×ˢ Set.Iic p.2 :=
        fun h ↦ not_le.mpr hp1_1 h.1
      rw [Set.indicator_of_mem h00, Set.indicator_of_notMem h01, Set.indicator_of_notMem h10,
        Set.indicator_of_notMem h11]
      simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
      rw [ENNReal.toReal_ofReal h_pos1.le]
      exact h_pos1
    · rw [ProbabilityTheory.jointSurvival_def, measureReal_def,
        discreteSymmBivariateMeasure_apply_of_measurable hm_ioi]
      have h00 : ((0, 0) : ℝ × ℝ) ∉ Set.Ioi p.1 ×ˢ Set.Ioi p.2 :=
        fun h ↦ not_lt.mpr hp1_0 h.1
      have h01 : ((0, 1) : ℝ × ℝ) ∉ Set.Ioi p.1 ×ˢ Set.Ioi p.2 :=
        fun h ↦ not_lt.mpr hp1_0 h.1
      have h10 : ((1, 0) : ℝ × ℝ) ∉ Set.Ioi p.1 ×ˢ Set.Ioi p.2 :=
        fun h ↦ not_lt.mpr hp2_0 h.2
      have h11 : ((1, 1) : ℝ × ℝ) ∈ Set.Ioi p.1 ×ˢ Set.Ioi p.2 := ⟨hp1_1, hp2_1⟩
      rw [Set.indicator_of_notMem h00, Set.indicator_of_notMem h01, Set.indicator_of_notMem h10,
        Set.indicator_of_mem h11]
      simp only [Pi.one_apply, mul_one, mul_zero, zero_add]
      rw [ENNReal.toReal_ofReal h_pos1.le]
      exact h_pos1

/-- Lebesgue-a.e. agreement of `bivariateSupportDomain (discreteSymmBivariateMeasure θ)` with the
open unit square $(0, 1)^2$ (Example 6.1). -/
theorem bivariateSupportDomain_discreteSymmBivariateMeasure_ae_eq {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    bivariateSupportDomain (discreteSymmBivariateMeasure θ) =ᵐ[volume]
      Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
  rw [bivariateSupportDomain_discreteSymmBivariateMeasure hθ]
  have h1 : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun p (hp : ¬p.1 ≠ 0) ↦
      show p ∈ ({(0 : ℝ)} ×ˢ (Set.univ : Set ℝ)) from ⟨not_not.mp hp, Set.mem_univ _⟩) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have h2 : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun p (hp : ¬p.2 ≠ 0) ↦
      show p ∈ ((Set.univ : Set ℝ) ×ˢ {(0 : ℝ)}) from ⟨Set.mem_univ _, not_not.mp hp⟩) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  filter_upwards [h1, h2] with p hp1 hp2
  exact ⟨fun ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ ↦
      ⟨⟨lt_of_le_of_ne h1a hp1.symm, h1b⟩, ⟨lt_of_le_of_ne h2a hp2.symm, h2b⟩⟩,
    fun ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ ↦ ⟨⟨h1a.le, h1b⟩, ⟨h2a.le, h2b⟩⟩⟩

/-- Finiteness domain of `discreteSymmBivariateMeasure θ` is all of $\mathbb{R}^2$
(Example 6.1). -/
theorem bivariateCigfDomain_discreteSymmBivariateMeasure {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    bivariateCigfDomain (discreteSymmBivariateMeasure θ) = Set.univ := by
  ext ⟨α, β⟩
  simp only [mem_bivariateCigfDomain_iff, Set.mem_univ, iff_true]
  rw [integrableOn_congr_set_ae (bivariateSupportDomain_discreteSymmBivariateMeasure_ae_eq hθ)]
  have hfin : volume (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  refine (integrableOn_const (C := (1 / 4 + θ) ^ α * (1 / 4 + θ) ^ β) hfin).congr_fun
    (fun p hp ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [jointCdf_discreteSymmBivariateMeasure_of_mem_Ioo_prod hθ hp,
    jointSurvival_discreteSymmBivariateMeasure_of_mem_Ioo_prod hθ hp]

/-- Closed-form bivariate CIGF of `discreteSymmBivariateMeasure θ`:
$G_{(X,Y)}(\alpha, \beta) = (\frac{1}{4} + \theta)^{\alpha + \beta}$ (Example 6.1). -/
theorem bivariateCigf_discreteSymmBivariateMeasure {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) (α β : ℝ) :
    bivariateCigf (discreteSymmBivariateMeasure θ) α β = (1 / 4 + θ) ^ (α + β) := by
  rw [bivariateCigf_def,
    setIntegral_congr_set (bivariateSupportDomain_discreteSymmBivariateMeasure_ae_eq hθ)]
  have hcongr : EqOn
      (fun p ↦ ProbabilityTheory.jointCdf (discreteSymmBivariateMeasure θ) p.1 p.2 ^ α *
        ProbabilityTheory.jointSurvival (discreteSymmBivariateMeasure θ) p.1 p.2 ^ β)
      (fun _ ↦ (1 / 4 + θ) ^ α * (1 / 4 + θ) ^ β)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := fun p hp ↦ by
    dsimp only
    rw [jointCdf_discreteSymmBivariateMeasure_of_mem_Ioo_prod hθ hp,
      jointSurvival_discreteSymmBivariateMeasure_of_mem_Ioo_prod hθ hp]
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hcongr,
    setIntegral_const, Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
    ← Real.rpow_add (show (0 : ℝ) < 1 / 4 + θ by linarith [hθ.1])]
  simp

end DiscreteSymmExample

/-! ### Example 6.2: Uniform distribution on the standard triangle -/

section TriangularUniformExample

/-- Closed standard triangle
$\mathcal{T} = \{(x, y) \in \mathbb{R}^2 : 0 \le x, 0 \le y, x + y \le 1\}$ (Example 6.2). -/
def triangularDomain : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- Definitional expansion of `triangularDomain`. -/
theorem triangularDomain_def :
    triangularDomain = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by rfl

/-- Open standard triangle
$\mathcal{T}^\circ = \{(x, y) \in \mathbb{R}^2 : 0 < x, 0 < y, x + y < 1\}$. -/
def triangularInterior : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

/-- Definitional expansion of `triangularInterior`. -/
theorem triangularInterior_def :
    triangularInterior = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} := by rfl

private lemma measurableSet_triangularDomain : MeasurableSet triangularDomain :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

private lemma measurableSet_triangularInterior : MeasurableSet triangularInterior :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))

/-- Uniform probability measure on the triangle $\mathcal{T}$ with density $f(x, y) = 2$
(Example 6.2). -/
noncomputable def triangularUniformMeasure : Measure (ℝ × ℝ) :=
  volume.withDensity (triangularDomain.indicator fun _ ↦ (2 : ℝ≥0∞))

/-- Definitional expansion of `triangularUniformMeasure`. -/
theorem triangularUniformMeasure_def :
    triangularUniformMeasure =
      volume.withDensity (triangularDomain.indicator fun _ ↦ (2 : ℝ≥0∞)) := by rfl

private lemma volume_eq_lintegral_slice {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    volume E = ∫⁻ x : ℝ, volume {y : ℝ | (x, y) ∈ E} := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hE]
  rfl

private lemma volume_triangularDomain : volume triangularDomain = ENNReal.ofReal (1 / 2) := by
  rw [volume_eq_lintegral_slice measurableSet_triangularDomain]
  have hslice : (fun x : ℝ ↦ volume {y : ℝ | (x, y) ∈ triangularDomain}) =
      (Set.Icc (0 : ℝ) 1).indicator fun x ↦ ENNReal.ofReal (1 - x) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have heq : {y : ℝ | (x, y) ∈ triangularDomain} = Set.Icc 0 (1 - x) := by
        ext y; simp only [triangularDomain, Set.mem_ofPred_eq, Set.mem_Icc]; constructor
        · rintro ⟨_, hy0, hxy⟩; exact ⟨hy0, by linarith⟩
        · rintro ⟨hy0, hy1⟩; exact ⟨hx.1, hy0, by linarith⟩
      rw [Set.indicator_of_mem hx, heq, Real.volume_Icc, sub_zero]
    · have heq : {y : ℝ | (x, y) ∈ triangularDomain} = ∅ := by
        ext y; simp only [triangularDomain, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx0, hy0, hxy⟩; exact hx ⟨hx0, by linarith⟩
      rw [Set.indicator_of_notMem hx, heq, measure_empty]
  rw [hslice, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ sub_nonneg.mpr hx.2)]
  congr 1
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - x) x :=
    fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2)
          (1 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) x :=
        (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)
      convert h1 using 1
      norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

/-- `triangularUniformMeasure` is a probability measure. -/
scoped instance instIsProbabilityMeasureTriangularUniformMeasure :
    IsProbabilityMeasure triangularUniformMeasure := by
  constructor
  rw [triangularUniformMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_indicator_const measurableSet_triangularDomain, volume_triangularDomain,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- On $\mathcal{T}^\circ$, the joint CDF of `triangularUniformMeasure` is $F(x, y) = 2xy$
(Example 6.2). -/
theorem jointCdf_triangularUniformMeasure_of_mem_interior {p : ℝ × ℝ}
    (hp : p ∈ triangularInterior) :
    ProbabilityTheory.jointCdf triangularUniformMeasure p.1 p.2 = 2 * p.1 * p.2 := by
  rw [ProbabilityTheory.jointCdf_def, measureReal_def, triangularUniformMeasure,
    withDensity_apply _ (measurableSet_Iic.prod measurableSet_Iic),
    ← lintegral_indicator (measurableSet_Iic.prod measurableSet_Iic)]
  have hind : (Set.Iic p.1 ×ˢ Set.Iic p.2).indicator
      (triangularDomain.indicator fun _ ↦ (2 : ℝ≥0∞)) =
      (Set.Icc 0 p.1 ×ˢ Set.Icc 0 p.2).indicator fun _ ↦ (2 : ℝ≥0∞) := by
    ext q
    by_cases hq1 : q ∈ Set.Iic p.1 ×ˢ Set.Iic p.2
    · by_cases hq2 : q ∈ triangularDomain
      · have hq3 : q ∈ Set.Icc 0 p.1 ×ˢ Set.Icc 0 p.2 :=
          ⟨⟨hq2.1, hq1.1⟩, ⟨hq2.2.1, hq1.2⟩⟩
        rw [Set.indicator_of_mem hq1, Set.indicator_of_mem hq2, Set.indicator_of_mem hq3]
      · have hq3 : q ∉ Set.Icc 0 p.1 ×ˢ Set.Icc 0 p.2 := fun h ↦
          hq2 ⟨h.1.1, h.2.1, by linarith [h.1.2, h.2.2, hp.2.2]⟩
        rw [Set.indicator_of_mem hq1, Set.indicator_of_notMem hq2, Set.indicator_of_notMem hq3]
    · have hq3 : q ∉ Set.Icc 0 p.1 ×ˢ Set.Icc 0 p.2 := fun h ↦ hq1 ⟨h.1.2, h.2.2⟩
      rw [Set.indicator_of_notMem hq1, Set.indicator_of_notMem hq3]
  rw [hind, lintegral_indicator_const (measurableSet_Icc.prod measurableSet_Icc),
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
    sub_zero, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.1.le,
    ENNReal.toReal_ofReal hp.2.1.le, show ((2 : ℝ≥0∞)).toReal = 2 by norm_num]
  ring

/-- On $\mathcal{T}^\circ$, the joint survival function of `triangularUniformMeasure` is
$\overline{F}(x, y) = (1 - x - y)^2$ (Example 6.2). -/
theorem jointSurvival_triangularUniformMeasure_of_mem_interior {p : ℝ × ℝ}
    (hp : p ∈ triangularInterior) :
    ProbabilityTheory.jointSurvival triangularUniformMeasure p.1 p.2 = (1 - p.1 - p.2) ^ 2 := by
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | p.1 < q.1 ∧ p.2 < q.2 ∧ q.1 + q.2 ≤ 1}
  have hU_meas : MeasurableSet U :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
  rw [ProbabilityTheory.jointSurvival_def, measureReal_def, triangularUniformMeasure,
    withDensity_apply _ (measurableSet_Ioi.prod measurableSet_Ioi),
    ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi)]
  have hind : (Set.Ioi p.1 ×ˢ Set.Ioi p.2).indicator
      (triangularDomain.indicator fun _ ↦ (2 : ℝ≥0∞)) = U.indicator fun _ ↦ (2 : ℝ≥0∞) := by
    ext q
    by_cases hq1 : q ∈ Set.Ioi p.1 ×ˢ Set.Ioi p.2
    · by_cases hq2 : q ∈ triangularDomain
      · have hq3 : q ∈ U := ⟨hq1.1, hq1.2, hq2.2.2⟩
        rw [Set.indicator_of_mem hq1, Set.indicator_of_mem hq2, Set.indicator_of_mem hq3]
      · have hq3 : q ∉ U := fun h ↦
          hq2 ⟨(hp.1.trans h.1).le, (hp.2.1.trans h.2.1).le, h.2.2⟩
        rw [Set.indicator_of_mem hq1, Set.indicator_of_notMem hq2, Set.indicator_of_notMem hq3]
    · have hq3 : q ∉ U := fun h ↦ hq1 ⟨h.1, h.2.1⟩
      rw [Set.indicator_of_notMem hq1, Set.indicator_of_notMem hq3]
  have hvolU : volume U = ENNReal.ofReal ((1 - p.1 - p.2) ^ 2 / 2) := by
    rw [volume_eq_lintegral_slice hU_meas]
    have hslice : (fun u : ℝ ↦ volume {v : ℝ | (u, v) ∈ U}) =
        (Set.Ioo p.1 (1 - p.2)).indicator fun u ↦ ENNReal.ofReal (1 - u - p.2) := by
      ext u
      by_cases hu : u ∈ Set.Ioo p.1 (1 - p.2)
      · have heq : {v : ℝ | (u, v) ∈ U} = Set.Ioc p.2 (1 - u) := by
          ext v; simp only [U, Set.mem_ofPred_eq, Set.mem_Ioc]; constructor
          · rintro ⟨_, hv1, huv⟩; exact ⟨hv1, by linarith⟩
          · rintro ⟨hv1, hv2⟩; exact ⟨hu.1, hv1, by linarith⟩
        rw [Set.indicator_of_mem hu, heq, Real.volume_Ioc]
      · have heq : {v : ℝ | (u, v) ∈ U} = ∅ := by
          ext v; simp only [U, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hu1, hv1, huv⟩; exact hu ⟨hu1, by linarith⟩
        rw [Set.indicator_of_notMem hu, heq, measure_empty]
    have hint_oo : IntegrableOn (fun u : ℝ ↦ 1 - u - p.2) (Set.Ioo p.1 (1 - p.2)) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
    rw [hslice, lintegral_indicator measurableSet_Ioo,
      ← ofReal_integral_eq_lintegral_ofReal hint_oo
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ by
          change (0 : ℝ) ≤ 1 - u - p.2; linarith [hu.2])]
    congr 1
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hp.2.2])]
    have hd : ∀ u ∈ Set.uIcc p.1 (1 - p.2),
        HasDerivAt (fun t : ℝ ↦ -(1 - t - p.2) ^ 2 / 2) (1 - u - p.2) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t - p.2) (-1) u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).sub_const p.2
      convert (h1.pow 2).neg.div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) p.1 (1 - p.2))]
    have hzero : 1 - (1 - p.2) - p.2 = 0 := by ring
    rw [hzero]
    ring
  rw [hind, lintegral_indicator_const hU_meas, hvolU, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (by norm_num)))]
  ring

/-- Active bivariate support domain of `triangularUniformMeasure` is $\mathcal{T}^\circ$
(Example 6.2). -/
theorem bivariateSupportDomain_triangularUniformMeasure :
    bivariateSupportDomain triangularUniformMeasure = triangularInterior := by
  ext p
  simp only [mem_bivariateSupportDomain_iff, triangularInterior, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hc, hs⟩
    refine ⟨?_, ?_, ?_⟩
    · by_contra hle
      have hp1 : p.1 ≤ 0 := not_lt.mp hle
      have hnull : volume ((Set.Iic p.1 ×ˢ Set.Iic p.2) ∩ triangularDomain) = 0 := by
        refine measure_mono_null (t := {(0 : ℝ)} ×ˢ (Set.univ : Set ℝ)) (fun q hq ↦ ?_) ?_
        · simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Iic, triangularDomain,
            Set.mem_ofPred_eq] at hq
          exact ⟨le_antisymm (hq.1.1.trans hp1) hq.2.1, Set.mem_univ _⟩
        · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
      have hc0 : ProbabilityTheory.jointCdf triangularUniformMeasure p.1 p.2 = 0 := by
        rw [ProbabilityTheory.jointCdf_def, measureReal_def, triangularUniformMeasure,
          withDensity_apply _ (measurableSet_Iic.prod measurableSet_Iic),
          ← lintegral_indicator (measurableSet_Iic.prod measurableSet_Iic)]
        have hind : (Set.Iic p.1 ×ˢ Set.Iic p.2).indicator
            (triangularDomain.indicator fun _ ↦ (2 : ℝ≥0∞)) =
            ((Set.Iic p.1 ×ˢ Set.Iic p.2) ∩ triangularDomain).indicator
              fun _ ↦ (2 : ℝ≥0∞) := by
          ext q
          by_cases h1 : q ∈ Set.Iic p.1 ×ˢ Set.Iic p.2 <;>
            by_cases h2 : q ∈ triangularDomain <;>
            simp only [Set.mem_inter_iff, h1, h2, and_self, and_true, and_false,
              not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem]
        rw [hind, lintegral_indicator_const
          ((measurableSet_Iic.prod measurableSet_Iic).inter measurableSet_triangularDomain),
          hnull, mul_zero, ENNReal.toReal_zero]
      linarith
    · by_contra hle
      have hp2 : p.2 ≤ 0 := not_lt.mp hle
      have hnull : volume ((Set.Iic p.1 ×ˢ Set.Iic p.2) ∩ triangularDomain) = 0 := by
        refine measure_mono_null (t := (Set.univ : Set ℝ) ×ˢ {(0 : ℝ)}) (fun q hq ↦ ?_) ?_
        · simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Iic, triangularDomain,
            Set.mem_ofPred_eq] at hq
          exact ⟨Set.mem_univ _, le_antisymm (hq.1.2.trans hp2) hq.2.2.1⟩
        · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
      have hc0 : ProbabilityTheory.jointCdf triangularUniformMeasure p.1 p.2 = 0 := by
        rw [ProbabilityTheory.jointCdf_def, measureReal_def, triangularUniformMeasure,
          withDensity_apply _ (measurableSet_Iic.prod measurableSet_Iic),
          ← lintegral_indicator (measurableSet_Iic.prod measurableSet_Iic)]
        have hind : (Set.Iic p.1 ×ˢ Set.Iic p.2).indicator
            (triangularDomain.indicator fun _ ↦ (2 : ℝ≥0∞)) =
            ((Set.Iic p.1 ×ˢ Set.Iic p.2) ∩ triangularDomain).indicator
              fun _ ↦ (2 : ℝ≥0∞) := by
          ext q
          by_cases h1 : q ∈ Set.Iic p.1 ×ˢ Set.Iic p.2 <;>
            by_cases h2 : q ∈ triangularDomain <;>
            simp only [Set.mem_inter_iff, h1, h2, and_self, and_true, and_false,
              not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem]
        rw [hind, lintegral_indicator_const
          ((measurableSet_Iic.prod measurableSet_Iic).inter measurableSet_triangularDomain),
          hnull, mul_zero, ENNReal.toReal_zero]
      linarith
    · by_contra hge
      have hp12 : 1 ≤ p.1 + p.2 := not_lt.mp hge
      have hemp : (Set.Ioi p.1 ×ˢ Set.Ioi p.2) ∩ triangularDomain = ∅ :=
        Set.eq_empty_of_forall_notMem fun q hq ↦ by
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, triangularDomain,
            Set.mem_ofPred_eq] at hq
          linarith [hq.1.1, hq.1.2, hq.2.2.2, hp12]
      have hs0 : ProbabilityTheory.jointSurvival triangularUniformMeasure p.1 p.2 = 0 := by
        rw [ProbabilityTheory.jointSurvival_def, measureReal_def, triangularUniformMeasure,
          withDensity_apply _ (measurableSet_Ioi.prod measurableSet_Ioi),
          ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi)]
        have hind : (Set.Ioi p.1 ×ˢ Set.Ioi p.2).indicator
            (triangularDomain.indicator fun _ ↦ (2 : ℝ≥0∞)) =
            ((Set.Ioi p.1 ×ˢ Set.Ioi p.2) ∩ triangularDomain).indicator
              fun _ ↦ (2 : ℝ≥0∞) := by
          ext q
          by_cases h1 : q ∈ Set.Ioi p.1 ×ˢ Set.Ioi p.2 <;>
            by_cases h2 : q ∈ triangularDomain <;>
            simp only [Set.mem_inter_iff, h1, h2, and_self, and_true, and_false,
              not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem]
        rw [hind, hemp, Set.indicator_empty, lintegral_zero, ENNReal.toReal_zero]
      linarith
  · intro hp
    rw [jointCdf_triangularUniformMeasure_of_mem_interior hp,
      jointSurvival_triangularUniformMeasure_of_mem_interior hp]
    exact ⟨mul_pos (mul_pos (by norm_num) hp.1) hp.2.1, pow_pos (by linarith [hp.2.2]) 2⟩

private lemma integrableOn_triangular_inner_iff {α β x : ℝ} (_hx0 : 0 < x) (hx1 : x < 1) :
    IntegrableOn (fun y : ℝ ↦ y ^ α * (1 - x - y) ^ (2 * β)) (Set.Ioo 0 (1 - x)) ↔
      -1 < α ∧ -(1 / 2 : ℝ) < β := by
  let c : ℝ := 1 - x
  have hc : 0 < c := sub_pos.mpr hx1
  rw [← integrable_indicator_iff measurableSet_Ioo]
  have hscale : Integrable ((Set.Ioo (0 : ℝ) c).indicator
      (fun y : ℝ ↦ y ^ α * (c - y) ^ (2 * β))) ↔
      Integrable (fun t : ℝ ↦ (c ^ (α + 2 * β)) *
        ((Set.Ioo (0 : ℝ) 1).indicator (fun t : ℝ ↦ t ^ α * (1 - t) ^ (2 * β)) t)) := by
    have heq : (fun t : ℝ ↦ (Set.Ioo (0 : ℝ) c).indicator
        (fun y : ℝ ↦ y ^ α * (c - y) ^ (2 * β)) (c * t)) =
        fun t : ℝ ↦ (c ^ (α + 2 * β)) *
          ((Set.Ioo (0 : ℝ) 1).indicator (fun t : ℝ ↦ t ^ α * (1 - t) ^ (2 * β)) t) := by
      ext t
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · have hct : c * t ∈ Set.Ioo (0 : ℝ) c :=
          ⟨mul_pos hc ht.1, (mul_lt_iff_lt_one_right hc).mpr ht.2⟩
        simp only [ht, hct, Set.indicator_of_mem]
        have hsub : c - c * t = c * (1 - t) := by ring
        rw [hsub, Real.mul_rpow hc.le ht.1.le, Real.mul_rpow hc.le (sub_nonneg.mpr ht.2.le),
          Real.rpow_add hc]
        ring
      · have hct : c * t ∉ Set.Ioo (0 : ℝ) c := by
          simp only [Set.mem_Ioo, not_and_or, not_lt] at ht ⊢
          rcases ht with h1 | h2
          · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos hc.le h1)
          · exact Or.inr ((le_mul_iff_one_le_right hc).mpr h2)
        simp [ht, hct]
    rw [← heq]
    exact (integrable_comp_mul_left_iff
      ((Set.Ioo (0 : ℝ) c).indicator (fun y : ℝ ↦ y ^ α * (c - y) ^ (2 * β))) hc.ne').symm
  rw [hscale, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos hc _).ne'),
    integrable_indicator_iff measurableSet_Ioo]
  have hrewrite : (fun t : ℝ ↦ t ^ α * (1 - t) ^ (2 * β)) =
      fun t : ℝ ↦ t ^ ((α + 1) - 1) * (1 - t) ^ ((2 * β + 1) - 1) := by
    ext t; simp only [add_sub_cancel_right]
  rw [hrewrite, TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma setIntegral_triangular_inner {α β x : ℝ} (_hx0 : 0 < x) (hx1 : x < 1)
    (hα : -1 < α) (hβ : -(1 / 2 : ℝ) < β) :
    ∫ y in Set.Ioo 0 (1 - x), y ^ α * (1 - x - y) ^ (2 * β) =
      (1 - x) ^ (α + 2 * β + 1) * ProbabilityTheory.beta (α + 1) (2 * β + 1) := by
  let c : ℝ := 1 - x
  have hc : 0 < c := sub_pos.mpr hx1
  rw [← integral_indicator measurableSet_Ioo]
  have hscale := Measure.integral_comp_mul_left
    ((Set.Ioo (0 : ℝ) c).indicator (fun y : ℝ ↦ y ^ α * (c - y) ^ (2 * β))) c
  rw [abs_of_pos (inv_pos.mpr hc), smul_eq_mul] at hscale
  have hmul : ∫ y : ℝ, (Set.Ioo (0 : ℝ) c).indicator (fun y : ℝ ↦ y ^ α * (c - y) ^ (2 * β)) y =
      c * ∫ t : ℝ, (Set.Ioo (0 : ℝ) c).indicator
        (fun y : ℝ ↦ y ^ α * (c - y) ^ (2 * β)) (c * t) := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have heq : (fun t : ℝ ↦ (Set.Ioo (0 : ℝ) c).indicator
      (fun y : ℝ ↦ y ^ α * (c - y) ^ (2 * β)) (c * t)) =
      fun t : ℝ ↦ c ^ (α + 2 * β) *
        ((Set.Ioo (0 : ℝ) 1).indicator (fun t : ℝ ↦ t ^ α * (1 - t) ^ (2 * β)) t) := by
    ext t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · have hct : c * t ∈ Set.Ioo (0 : ℝ) c :=
        ⟨mul_pos hc ht.1, (mul_lt_iff_lt_one_right hc).mpr ht.2⟩
      simp only [ht, hct, Set.indicator_of_mem]
      have hsub : c - c * t = c * (1 - t) := by ring
      rw [hsub, Real.mul_rpow hc.le ht.1.le, Real.mul_rpow hc.le (sub_nonneg.mpr ht.2.le),
        Real.rpow_add hc]
      ring
    · have hct : c * t ∉ Set.Ioo (0 : ℝ) c := by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at ht ⊢
        rcases ht with h1' | h2'
        · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos hc.le h1')
        · exact Or.inr ((le_mul_iff_one_le_right hc).mpr h2')
      simp [ht, hct]
  rw [hmul, heq, integral_const_mul, integral_indicator measurableSet_Ioo,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hrewrite : (fun t : ℝ ↦ t ^ α * (1 - t) ^ (2 * β)) =
      fun t : ℝ ↦ t ^ ((α + 1) - 1) * (1 - t) ^ ((2 * β + 1) - 1) := by
    ext t; simp only [add_sub_cancel_right]
  rw [hrewrite, TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith),
    ← mul_assoc]
  nth_rw 1 [← Real.rpow_one c]
  rw [← Real.rpow_add hc]
  congr 2; ring

private lemma triangular_integrand_eq {α β : ℝ} {p : ℝ × ℝ} (hp : p ∈ triangularInterior) :
    ProbabilityTheory.jointCdf triangularUniformMeasure p.1 p.2 ^ α *
        ProbabilityTheory.jointSurvival triangularUniformMeasure p.1 p.2 ^ β =
      (2 : ℝ) ^ α * p.1 ^ α * p.2 ^ α * (1 - p.1 - p.2) ^ (2 * β) := by
  have hsub_nn : 0 ≤ 1 - p.1 - p.2 := by linarith [hp.2.2]
  rw [jointCdf_triangularUniformMeasure_of_mem_interior hp,
    jointSurvival_triangularUniformMeasure_of_mem_interior hp,
    Real.mul_rpow (mul_nonneg (by norm_num) hp.1.le) hp.2.1.le,
    Real.mul_rpow (by norm_num) hp.1.le,
    ← Real.rpow_natCast (1 - p.1 - p.2) 2, ← Real.rpow_mul hsub_nn]
  simp only [Nat.cast_ofNat]

/-- Finiteness domain of `triangularUniformMeasure` is
$D_{(X,Y)} = \{(\alpha, \beta) \in \mathbb{R}^2 : \alpha > -1, \beta > -\frac{1}{2}\}$
(Example 6.2). -/
theorem bivariateCigfDomain_triangularUniformMeasure :
    bivariateCigfDomain triangularUniformMeasure =
      {q : ℝ × ℝ | -1 < q.1 ∧ -(1 / 2 : ℝ) < q.2} := by
  ext ⟨α, β⟩
  simp only [mem_bivariateCigfDomain_iff, Set.mem_ofPred_eq,
    bivariateSupportDomain_triangularUniformMeasure]
  let Φ : ℝ × ℝ → ℝ := triangularInterior.indicator
    fun p ↦ (2 : ℝ) ^ α * p.1 ^ α * p.2 ^ α * (1 - p.1 - p.2) ^ (2 * β)
  have hcongr : IntegrableOn
      (fun p ↦ ProbabilityTheory.jointCdf triangularUniformMeasure p.1 p.2 ^ α *
        ProbabilityTheory.jointSurvival triangularUniformMeasure p.1 p.2 ^ β)
      triangularInterior ↔ Integrable Φ volume := by
    rw [← integrable_indicator_iff measurableSet_triangularInterior]
    refine integrable_congr (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ triangularInterior
    · simp only [Φ, hp, Set.indicator_of_mem]
      exact triangular_integrand_eq hp
    · simp [Φ, hp]
  rw [hcongr, Measure.volume_eq_prod, integrable_prod_iff]
  · constructor
    · rintro ⟨hae, _⟩
      have hex : ∃ x ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun y ↦ Φ (x, y)) volume := by
        by_contra hall
        push Not at hall
        have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {x : ℝ | ¬Integrable (fun y ↦ Φ (x, y)) volume} :=
          fun x hx ↦ hall x hx
        have h0 := measure_mono_null hsub (ae_iff.mp hae)
        simp at h0
      rcases hex with ⟨x, hx, hint_x⟩
      have hslice : (fun y : ℝ ↦ Φ (x, y)) =
          fun y : ℝ ↦ ((2 : ℝ) ^ α * x ^ α) *
            ((Set.Ioo (0 : ℝ) (1 - x)).indicator
              (fun y : ℝ ↦ y ^ α * (1 - x - y) ^ (2 * β)) y) := by
        ext y
        by_cases hy : y ∈ Set.Ioo (0 : ℝ) (1 - x)
        · have hp : (x, y) ∈ triangularInterior := ⟨hx.1, hy.1, by linarith [hy.2]⟩
          simp only [Φ, hp, hy, Set.indicator_of_mem]; ring
        · have hp : (x, y) ∉ triangularInterior := fun h ↦ hy ⟨h.2.1, by linarith [h.2.2]⟩
          simp [Φ, hp, hy]
      have hne : (2 : ℝ) ^ α * x ^ α ≠ 0 :=
        mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne'
          (Real.rpow_pos_of_pos hx.1 _).ne'
      rw [hslice, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hne),
        integrable_indicator_iff measurableSet_Ioo] at hint_x
      exact (integrableOn_triangular_inner_iff hx.1 hx.2).mp hint_x
    · rintro ⟨hα, hβ⟩
      refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
      · by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
        · have hslice : (fun y : ℝ ↦ Φ (x, y)) =
              fun y : ℝ ↦ ((2 : ℝ) ^ α * x ^ α) *
                ((Set.Ioo (0 : ℝ) (1 - x)).indicator
                  (fun y : ℝ ↦ y ^ α * (1 - x - y) ^ (2 * β)) y) := by
            ext y
            by_cases hy : y ∈ Set.Ioo (0 : ℝ) (1 - x)
            · have hp : (x, y) ∈ triangularInterior := ⟨hx.1, hy.1, by linarith [hy.2]⟩
              simp only [Φ, hp, hy, Set.indicator_of_mem]; ring
            · have hp : (x, y) ∉ triangularInterior := fun h ↦ hy ⟨h.2.1, by linarith [h.2.2]⟩
              simp [Φ, hp, hy]
          rw [hslice]
          exact (((integrableOn_triangular_inner_iff hx.1 hx.2).mpr ⟨hα, hβ⟩).integrable_indicator
            measurableSet_Ioo).const_mul _
        · have hzero : (fun y : ℝ ↦ Φ (x, y)) = 0 := by
            ext y
            have hp : (x, y) ∉ triangularInterior := fun h ↦ hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩
            simp [Φ, hp]
          rw [hzero]
          exact integrable_zero _ _ _
      · have hnorm_eq : (fun x : ℝ ↦ ∫ y : ℝ, ‖Φ (x, y)‖) =
            (Set.Ioo (0 : ℝ) 1).indicator fun x ↦
              (2 : ℝ) ^ α * ProbabilityTheory.beta (α + 1) (2 * β + 1) *
                (x ^ ((α + 1) - 1) * (1 - x) ^ ((α + 2 * β + 2) - 1)) := by
          ext x
          by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
          · simp only [hx, Set.indicator_of_mem]
            have hslice : (fun y : ℝ ↦ ‖Φ (x, y)‖) =
                (Set.Ioo (0 : ℝ) (1 - x)).indicator
                  (fun y : ℝ ↦ ((2 : ℝ) ^ α * x ^ α) * (y ^ α * (1 - x - y) ^ (2 * β))) := by
              ext y
              by_cases hy : y ∈ Set.Ioo (0 : ℝ) (1 - x)
              · have hp : (x, y) ∈ triangularInterior := ⟨hx.1, hy.1, by linarith [hy.2]⟩
                have hpos : 0 < (2 : ℝ) ^ α * x ^ α * y ^ α * (1 - x - y) ^ (2 * β) :=
                  mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
                    (Real.rpow_pos_of_pos hx.1 _)) (Real.rpow_pos_of_pos hy.1 _))
                    (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _)
                simp only [Φ, hp, hy, Set.indicator_of_mem, Real.norm_eq_abs, abs_of_pos hpos]
                ring
              · have hp : (x, y) ∉ triangularInterior := fun h ↦ hy ⟨h.2.1, by linarith [h.2.2]⟩
                simp [Φ, hp, hy]
            rw [hslice, integral_indicator measurableSet_Ioo, integral_const_mul,
              setIntegral_triangular_inner hx.1 hx.2 hα hβ]
            simp only [add_sub_cancel_right]
            rw [show α + 2 * β + 2 - 1 = α + 2 * β + 1 by ring]
            ring
          · rw [Set.indicator_of_notMem hx]
            have hzero : ∀ y : ℝ, Φ (x, y) = 0 := fun y ↦ by
              have hp : (x, y) ∉ triangularInterior := fun h ↦ hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩
              simp [Φ, hp]
            simp [hzero]
        rw [hnorm_eq, integrable_indicator_iff measurableSet_Ioo]
        exact (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
          ⟨by linarith, by linarith⟩).const_mul _
  · exact (((measurable_const.mul (measurable_fst.pow_const α)).mul
      (measurable_snd.pow_const α)).mul
      (((measurable_const.sub measurable_fst).sub measurable_snd).pow_const (2 * β))).indicator
      measurableSet_triangularInterior |>.aestronglyMeasurable

/-- Closed-form bivariate CIGF of `triangularUniformMeasure` for $\alpha > -1$ and
$\beta > -\frac{1}{2}$:
$G_{(X,Y)}(\alpha, \beta) = 2^\alpha B(\alpha + 1, 2\beta + 1) B(\alpha + 1, \alpha + 2\beta + 2)$
(Example 6.2). -/
theorem bivariateCigf_triangularUniformMeasure {α β : ℝ} (hα : -1 < α)
    (hβ : -(1 / 2 : ℝ) < β) :
    bivariateCigf triangularUniformMeasure α β =
      (2 : ℝ) ^ α * ProbabilityTheory.beta (α + 1) (2 * β + 1) *
        ProbabilityTheory.beta (α + 1) (α + 2 * β + 2) := by
  let Φ : ℝ × ℝ → ℝ := triangularInterior.indicator
    fun p ↦ (2 : ℝ) ^ α * p.1 ^ α * p.2 ^ α * (1 - p.1 - p.2) ^ (2 * β)
  have hdom : Integrable Φ volume := by
    have hm := bivariateCigfDomain_triangularUniformMeasure
    have hmem : (α, β) ∈ bivariateCigfDomain triangularUniformMeasure := by
      rw [hm]; exact ⟨hα, hβ⟩
    rw [mem_bivariateCigfDomain_iff, bivariateSupportDomain_triangularUniformMeasure,
      ← integrable_indicator_iff measurableSet_triangularInterior] at hmem
    refine hmem.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ triangularInterior
    · simp only [Φ, hp, Set.indicator_of_mem]
      exact triangular_integrand_eq hp
    · simp [Φ, hp]
  rw [bivariateCigf_def, bivariateSupportDomain_triangularUniformMeasure,
    ← integral_indicator measurableSet_triangularInterior]
  have heq : (triangularInterior.indicator fun p ↦
      ProbabilityTheory.jointCdf triangularUniformMeasure p.1 p.2 ^ α *
        ProbabilityTheory.jointSurvival triangularUniformMeasure p.1 p.2 ^ β) =
      Φ := by
    ext p
    by_cases hp : p ∈ triangularInterior
    · simp only [Φ, hp, Set.indicator_of_mem]
      exact triangular_integrand_eq hp
    · simp [Φ, hp]
  rw [heq, Measure.volume_eq_prod, integral_prod Φ hdom]
  have houter : (fun x : ℝ ↦ ∫ y : ℝ, Φ (x, y)) =
      (Set.Ioo (0 : ℝ) 1).indicator fun x ↦
        ((2 : ℝ) ^ α * ProbabilityTheory.beta (α + 1) (2 * β + 1)) *
          (x ^ ((α + 1) - 1) * (1 - x) ^ ((α + 2 * β + 2) - 1)) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · simp only [hx, Set.indicator_of_mem]
      have hslice : (fun y : ℝ ↦ Φ (x, y)) =
          (Set.Ioo (0 : ℝ) (1 - x)).indicator
            (fun y : ℝ ↦ ((2 : ℝ) ^ α * x ^ α) * (y ^ α * (1 - x - y) ^ (2 * β))) := by
        ext y
        by_cases hy : y ∈ Set.Ioo (0 : ℝ) (1 - x)
        · have hp : (x, y) ∈ triangularInterior := ⟨hx.1, hy.1, by linarith [hy.2]⟩
          simp only [Φ, hp, hy, Set.indicator_of_mem]; ring
        · have hp : (x, y) ∉ triangularInterior := fun h ↦ hy ⟨h.2.1, by linarith [h.2.2]⟩
          simp [Φ, hp, hy]
      rw [hslice, integral_indicator measurableSet_Ioo, integral_const_mul,
        setIntegral_triangular_inner hx.1 hx.2 hα hβ]
      simp only [add_sub_cancel_right]
      rw [show α + 2 * β + 2 - 1 = α + 2 * β + 1 by ring]
      ring
    · rw [Set.indicator_of_notMem hx]
      have hzero : (fun y : ℝ ↦ Φ (x, y)) = 0 := by
        ext y
        have hp : (x, y) ∉ triangularInterior := fun h ↦ hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩
        simp [Φ, hp]
      simp [hzero]
  rw [houter, integral_indicator measurableSet_Ioo, integral_const_mul,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith)]

end TriangularUniformExample

end Papers.arxiv_2307_14290
