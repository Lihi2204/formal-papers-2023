module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dexter Kozen, Alexandra Silva, Erik Voogd,
   "Joint Distributions in Probabilistic Semantics", arXiv:2309.06913,
   https://arxiv.org/abs/2309.06913, DOI: https://doi.org/10.46298/entics.12279. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2309_06913.Approximants

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composition of Joint Distributions and Theorem 2

This module formalizes the sound core of Section 6 (`sec:JDist`) of Kozen, Silva, and Voogd,
*Joint Distributions in Probabilistic Semantics* (`arXiv:2309.06913`):

1. **Theorem 2 (`thm:arbint`, lines 619–639)**: convergence of the partition-refinement sum
   `∑_{B ∈ D, μ(B) > 0} ν(B) * ξ(B) / μ(B)` to `∫ f * g dμ = ⨅ n, ∫ (dν/dμ)_n^+ (dξ/dμ)_n^+ dμ`.
   The proof avoids the unsubstantiated inequality at line 675 of the paper by sandwiching both
   the partition sum and `∫ (dν/dμ)_D^+ (dξ/dμ)_D^+ dμ` against the Radon–Nikodym integral
   `∫ (dν/dμ) (dξ/dμ) dμ`.
2. **Rectangle composition `compRect` (equation `eq:comp`, line 606)**: existence of the limit for
   arbitrary couplings on arbitrary probability spaces, finite additivity on rectangles, recovery of
   marginals, and dagger-transpose symmetry.
3. **Unconditional kernel-composition agreement (Theorem 3 calculation, lines 739–769)**: for
   arbitrary measurable spaces and Markov kernels `P, Q`, `compRect (μ ⊗ₘ P) (ν ⊗ₘ Q) ν A C` agrees
   with `(μ ⊗ₘ (Q ∘ₖ P)) (A ×ˢ C)` on all measurable rectangles.
4. **Standard Borel category `JDistStdBorel` and full-and-faithful functor (line 771)**: when
   restricted to nonempty standard Borel probability spaces (where disintegration exists via
   disintegration exists via Mathlib's `Measure.condKernel`), `compRect` extends uniquely to a
   coupling, yielding a dagger category `JDistStdBorel` and a full and faithful functor
   `JStdBorel : KrnStdBorel ⥤ JDistStdBorel`.

The unqualified general-space Corollary (lines 679–681) is refuted in
`Papers.arxiv_2309_06913.Refutation`.

## Main definitions

- `Papers.arxiv_2309_06913.partitionProductSum`: `∑_{B ∈ D, μ(B) > 0} ν(B) * ξ(B) / μ(B)`.
- `Papers.arxiv_2309_06913.IsSufficientlyFineChain`: monotone chain of partitions eventually
  satisfying Lemma 2 for every `ε > 0` for both `ν` and `ξ`.
- `Papers.arxiv_2309_06913.leftSlice` and `Papers.arxiv_2309_06913.rightSlice`: marginal slice
  measures `B ↦ θ (A ×ˢ B)` and `B ↦ η (B ×ˢ C)`.
- `Papers.arxiv_2309_06913.compRect`: rectangle composition `(θ ; η)(A ×ˢ C)`.
- `Papers.arxiv_2309_06913.composeWithKernel`: coupling composition when the second factor
  disintegrates as `ν ⊗ₘ Q`.
- `Papers.arxiv_2309_06913.StdBorelProbSpace`, `Papers.arxiv_2309_06913.KrnStdBorel`,
  `Papers.arxiv_2309_06913.JDistStdBorel`, and `Papers.arxiv_2309_06913.JStdBorel`.

## Main results

- `Papers.arxiv_2309_06913.tendsto_partitionProductSum` and
  `Papers.arxiv_2309_06913.arbint_chain`: Theorem 2 (`thm:arbint`).
- `Papers.arxiv_2309_06913.tendsto_compRect`: convergence of equation `eq:comp` for all couplings.
- `Papers.arxiv_2309_06913.compRect_compProd_eq`: kernel composition matches `compRect` on
  arbitrary probability spaces (lines 739–766).
- `Papers.arxiv_2309_06913.existsUnique_measure_compRect_of_standardBorel`: unique extension on
  standard Borel spaces.
- `Papers.arxiv_2309_06913.JStdBorel_full` and `Papers.arxiv_2309_06913.JStdBorel_faithful`:
  fullness and faithfulness on standard Borel probability spaces (line 771).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_06913

section Theorem2

variable {Y : Type*} [MeasurableSpace Y]

/-- The partition-refinement sum `∑_{B ∈ D, μ(B) > 0} ν(B) * ξ(B) / μ(B)` (equation
`eq:arbintlimit`, line 629 of `arXiv:2309.06913`). -/
noncomputable def partitionProductSum (μ ν ξ : Measure Y) (D : CountableMeasurablePartition Y) :
    ℝ≥0∞ :=
  ∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, ν B.1 * ξ B.1 / μ B.1

/-- Product-integral formula (lines 642–646 of `arXiv:2309.06913`):
`∫⁻ t, (dν/dμ)_D^+(t) * (dξ/dμ)_D^+(t) ∂μ = ∑' B, upperCell μ ν B * upperCell μ ξ B * μ B`. -/
theorem lintegral_upperApprox_mul (μ ν ξ : Measure Y) (D : CountableMeasurablePartition Y) :
    ∫⁻ t, upperApprox μ ν D t * upperApprox μ ξ D t ∂μ =
      ∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, upperCell μ ν B.1 * upperCell μ ξ B.1 * μ B.1 := by
  have : Countable {B // B ∈ D.cells ∧ 0 < μ B} :=
    (D.countable.mono (s₁ := {B | B ∈ D.cells ∧ 0 < μ B}) fun _ h ↦ h.1).to_subtype
  let g : {B // B ∈ D.cells ∧ 0 < μ B} → Y → ℝ≥0∞ :=
    fun B t ↦ Set.indicator B.1 (fun _ ↦ upperCell μ ν B.1 * upperCell μ ξ B.1) t
  have hpt : (fun t ↦ upperApprox μ ν D t * upperApprox μ ξ D t) = fun t ↦ ∑' B, g B t := by
    funext t
    by_cases ht : t ∈ D.posUnion μ
    · obtain ⟨B, hB, hpos, htB⟩ := CountableMeasurablePartition.mem_posUnion_iff.mp ht
      rw [upperApprox_of_mem hB hpos htB, upperApprox_of_mem hB hpos htB]
      symm
      rw [tsum_eq_single (⟨B, hB, hpos⟩ : {B // B ∈ D.cells ∧ 0 < μ B})]
      · simp [g, htB]
      · rintro ⟨B', hB', hpos'⟩ hne
        have hval : B' ≠ B := fun h ↦ hne (Subtype.ext h)
        have hnot : t ∉ B' := fun ht' ↦
          Set.disjoint_left.mp (D.pairwiseDisjoint hB' hB hval) ht' htB
        simp [g, hnot]
    · rw [upperApprox_of_notMem_posUnion ht, zero_mul]
      symm
      refine tsum_eq_zero_iff.mpr fun B ↦ ?_
      have hnot : t ∉ B.1 := fun htB ↦
        ht (CountableMeasurablePartition.mem_posUnion_iff.mpr ⟨B.1, B.2.1, B.2.2, htB⟩)
      simp [g, hnot]
  have hg : ∀ B, AEMeasurable (g B) μ := fun B ↦
    (measurable_const.indicator (D.measurable B.1 B.2.1)).aemeasurable
  rw [hpt, lintegral_tsum hg]
  refine tsum_congr fun B ↦ ?_
  dsimp only [g]
  rw [lintegral_indicator (D.measurable B.1 B.2.1), lintegral_const, Measure.restrict_apply_univ]

/-- Lower bound (lines 649–651 of `arXiv:2309.06913`):
`partitionProductSum μ ν ξ D ≤ ∫⁻ t, upperApprox μ ν D t * upperApprox μ ξ D t ∂μ`. -/
theorem partitionProductSum_le_lintegral_upperApprox_mul (μ ν ξ : Measure Y) [IsFiniteMeasure μ]
    (D : CountableMeasurablePartition Y) :
    partitionProductSum μ ν ξ D ≤ ∫⁻ t, upperApprox μ ν D t * upperApprox μ ξ D t ∂μ := by
  rw [lintegral_upperApprox_mul, partitionProductSum]
  refine tsum_le_tsum fun B ↦ ?_
  have hBm : MeasurableSet B.1 := D.measurable B.1 B.2.1
  have hpos : 0 < μ B.1 := B.2.2
  have hne0 : μ B.1 ≠ 0 := ne_of_gt hpos
  have hnetop : μ B.1 ≠ ⊤ := measure_ne_top μ B.1
  have h1 : ν B.1 / μ B.1 ≤ upperCell μ ν B.1 := div_le_upperCell hBm hpos
  have h2 : ξ B.1 / μ B.1 ≤ upperCell μ ξ B.1 := div_le_upperCell hBm hpos
  calc
    ν B.1 * ξ B.1 / μ B.1
      = (ν B.1 / μ B.1) * (ξ B.1 / μ B.1) * μ B.1 := by
        rw [mul_assoc, ENNReal.div_mul_cancel hne0 hnetop, ENNReal.div_eq_inv_mul,
          ENNReal.div_eq_inv_mul]
        ring
    _ ≤ upperCell μ ν B.1 * upperCell μ ξ B.1 * μ B.1 :=
        mul_le_mul_left (mul_le_mul' h1 h2) (μ B.1)

/-- Upper bound (lines 651–655 of `arXiv:2309.06913`): when `D` satisfies `HasApproxBounds` for
both `ν` and `ξ` at tolerance `ε ≥ 0`, `∫⁻ upperApprox_ν * upperApprox_ξ ∂μ` exceeds
`partitionProductSum μ ν ξ D` by at most `ε * (ν univ + ξ univ) + ε^2 * μ univ`. -/
theorem lintegral_upperApprox_mul_le_partitionProductSum_add (μ ν ξ : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    {ε : ℝ} (hε : 0 ≤ ε) {D : CountableMeasurablePartition Y}
    (hDν : HasApproxBounds μ ν ε D) (hDξ : HasApproxBounds μ ξ ε D) :
    ∫⁻ t, upperApprox μ ν D t * upperApprox μ ξ D t ∂μ ≤
      partitionProductSum μ ν ξ D +
        ENNReal.ofReal ε * (ν Set.univ + ξ Set.univ) + ENNReal.ofReal (ε ^ 2) * μ Set.univ := by
  rw [lintegral_upperApprox_mul, partitionProductSum]
  set e : ℝ≥0∞ := ENNReal.ofReal ε
  have he2 : e * e = ENNReal.ofReal (ε ^ 2) := by
    rw [sq, ← ENNReal.ofReal_mul hε]
  have hterm : ∀ B : {B // B ∈ D.cells ∧ 0 < μ B},
      upperCell μ ν B.1 * upperCell μ ξ B.1 * μ B.1 ≤
        ν B.1 * ξ B.1 / μ B.1 + e * ν B.1 + e * ξ B.1 + e * e * μ B.1 := by
    intro B
    have hBm : MeasurableSet B.1 := D.measurable B.1 B.2.1
    have hpos : 0 < μ B.1 := B.2.2
    have hne0 : μ B.1 ≠ 0 := ne_of_gt hpos
    have hnetop : μ B.1 ≠ ⊤ := measure_ne_top μ B.1
    obtain ⟨s, hs⟩ := D.nonempty B.1 B.2.1
    have hUν : upperCell μ ν B.1 ≤ ν B.1 / μ B.1 + e := by
      calc
        upperCell μ ν B.1 = upperApprox μ ν D s := (upperApprox_of_mem B.2.1 hpos hs).symm
        _ ≤ lowerApprox μ ν D s + e := upperApprox_le_lowerApprox_add hε hDν s
        _ = lowerCell μ ν B.1 + e := by rw [lowerApprox_of_mem B.2.1 hpos hs]
        _ ≤ ν B.1 / μ B.1 + e := add_le_add_left (lowerCell_le_div hBm hpos) e
    have hUξ : upperCell μ ξ B.1 ≤ ξ B.1 / μ B.1 + e := by
      calc
        upperCell μ ξ B.1 = upperApprox μ ξ D s := (upperApprox_of_mem B.2.1 hpos hs).symm
        _ ≤ lowerApprox μ ξ D s + e := upperApprox_le_lowerApprox_add hε hDξ s
        _ = lowerCell μ ξ B.1 + e := by rw [lowerApprox_of_mem B.2.1 hpos hs]
        _ ≤ ξ B.1 / μ B.1 + e := add_le_add_left (lowerCell_le_div hBm hpos) e
    calc
      upperCell μ ν B.1 * upperCell μ ξ B.1 * μ B.1
        ≤ (ν B.1 / μ B.1 + e) * (ξ B.1 / μ B.1 + e) * μ B.1 :=
          mul_le_mul_left (mul_le_mul' hUν hUξ) (μ B.1)
      _ = (ν B.1 / μ B.1) * (ξ B.1 / μ B.1) * μ B.1 + e * ((ν B.1 / μ B.1) * μ B.1) +
            e * ((ξ B.1 / μ B.1) * μ B.1) + e * e * μ B.1 := by ring
      _ = ν B.1 * ξ B.1 / μ B.1 + e * ν B.1 + e * ξ B.1 + e * e * μ B.1 := by
          rw [ENNReal.div_mul_cancel hne0 hnetop, ENNReal.div_mul_cancel hne0 hnetop,
            mul_assoc (ν B.1 / μ B.1), ENNReal.div_mul_cancel hne0 hnetop]
          congr 3
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
          ring
  have hsum_ν : ∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, ν B.1 ≤ ν Set.univ := by
    let emb : {B // B ∈ D.cells ∧ 0 < μ B} ↪ D.cells :=
      ⟨fun B ↦ ⟨B.1, B.2.1⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun x : D.cells ↦ x.1) h)⟩
    calc
      ∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, ν B.1
        ≤ ∑' B : D.cells, ν B.1 :=
          tsum_comp_le_tsum_of_injective emb.injective fun B ↦ ν B.1
      _ = ν Set.univ := by
          simpa only [Set.univ_inter] using
            CountableMeasurablePartition.tsum_measure_cells ν D Set.univ
  have hsum_ξ : ∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, ξ B.1 ≤ ξ Set.univ := by
    let emb : {B // B ∈ D.cells ∧ 0 < μ B} ↪ D.cells :=
      ⟨fun B ↦ ⟨B.1, B.2.1⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun x : D.cells ↦ x.1) h)⟩
    calc
      ∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, ξ B.1
        ≤ ∑' B : D.cells, ξ B.1 :=
          tsum_comp_le_tsum_of_injective emb.injective fun B ↦ ξ B.1
      _ = ξ Set.univ := by
          simpa only [Set.univ_inter] using
            CountableMeasurablePartition.tsum_measure_cells ξ D Set.univ
  have hsum_μ : ∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, μ B.1 = μ Set.univ := by
    simpa only [Set.univ_inter] using
      CountableMeasurablePartition.tsum_measure_pos_cells μ D Set.univ
  calc
    ∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, upperCell μ ν B.1 * upperCell μ ξ B.1 * μ B.1
      ≤ ∑' B : {B // B ∈ D.cells ∧ 0 < μ B},
          (ν B.1 * ξ B.1 / μ B.1 + e * ν B.1 + e * ξ B.1 + e * e * μ B.1) :=
        tsum_le_tsum hterm
    _ = (∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, ν B.1 * ξ B.1 / μ B.1) +
          e * (∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, ν B.1) +
          e * (∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, ξ B.1) +
          e * e * (∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, μ B.1) := by
        simp only [tsum_add, ENNReal.tsum_mul_left]
    _ ≤ (∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, ν B.1 * ξ B.1 / μ B.1) +
          e * ν Set.univ + e * ξ Set.univ + e * e * μ Set.univ := by
        rw [hsum_μ]
        gcongr
    _ = (∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, ν B.1 * ξ B.1 / μ B.1) +
          e * (ν Set.univ + ξ Set.univ) + ENNReal.ofReal (ε ^ 2) * μ Set.univ := by
        rw [he2, mul_add, add_assoc (∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, ν B.1 * ξ B.1 / μ B.1)]

/-- The Radon–Nikodym product integral is always bounded above by any partition upper-approximant
product integral. -/
theorem lintegral_rnDeriv_mul_le_upperApprox_mul (μ ν ξ : Measure Y)
    [IsFiniteMeasure μ] (D : CountableMeasurablePartition Y) :
    ∫⁻ t, ν.rnDeriv μ t * ξ.rnDeriv μ t ∂μ ≤
      ∫⁻ t, upperApprox μ ν D t * upperApprox μ ξ D t ∂μ := by
  refine lintegral_mono_ae ?_
  filter_upwards [rnDeriv_ae_le_upperApprox μ ν D, rnDeriv_ae_le_upperApprox μ ξ D] with t h1 h2
  exact mul_le_mul' h1 h2

/-- When `D` satisfies `HasApproxBounds` for `ν` and `ξ` at tolerance `ε ≥ 0`, the upper-approximant
product integral exceeds `∫⁻ ν.rnDeriv μ * ξ.rnDeriv μ ∂μ` by at most
`ε * (ν univ + ξ univ) + ε^2 * μ univ`. -/
theorem lintegral_upperApprox_mul_le_rnDeriv_mul_add (μ ν ξ : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    {ε : ℝ} (hε : 0 ≤ ε) {D : CountableMeasurablePartition Y}
    (hDν : HasApproxBounds μ ν ε D) (hDξ : HasApproxBounds μ ξ ε D) :
    ∫⁻ t, upperApprox μ ν D t * upperApprox μ ξ D t ∂μ ≤
      (∫⁻ t, ν.rnDeriv μ t * ξ.rnDeriv μ t ∂μ) +
        ENNReal.ofReal ε * (ν Set.univ + ξ Set.univ) + ENNReal.ofReal (ε ^ 2) * μ Set.univ := by
  set e : ℝ≥0∞ := ENNReal.ofReal ε
  have he2 : e * e = ENNReal.ofReal (ε ^ 2) := by rw [sq, ← ENNReal.ofReal_mul hε]
  have hle_ae : (fun t ↦ upperApprox μ ν D t * upperApprox μ ξ D t) ≤ᵐ[μ]
      fun t ↦ ν.rnDeriv μ t * ξ.rnDeriv μ t + e * ν.rnDeriv μ t + e * ξ.rnDeriv μ t + e * e := by
    filter_upwards [lowerApprox_ae_le_rnDeriv μ ν D, lowerApprox_ae_le_rnDeriv μ ξ D] with t h1 h2
    have hu1 : upperApprox μ ν D t ≤ ν.rnDeriv μ t + e :=
      (upperApprox_le_lowerApprox_add hε hDν t).trans (add_le_add_left h1 e)
    have hu2 : upperApprox μ ξ D t ≤ ξ.rnDeriv μ t + e :=
      (upperApprox_le_lowerApprox_add hε hDξ t).trans (add_le_add_left h2 e)
    calc
      upperApprox μ ν D t * upperApprox μ ξ D t
        ≤ (ν.rnDeriv μ t + e) * (ξ.rnDeriv μ t + e) := mul_le_mul' hu1 hu2
      _ = ν.rnDeriv μ t * ξ.rnDeriv μ t + e * ν.rnDeriv μ t + e * ξ.rnDeriv μ t + e * e := by ring
  have hint_ν : ∫⁻ t, ν.rnDeriv μ t ∂μ ≤ ν Set.univ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    exact Measure.withDensity_rnDeriv_le ν μ Set.univ
  have hint_ξ : ∫⁻ t, ξ.rnDeriv μ t ∂μ ≤ ξ Set.univ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    exact Measure.withDensity_rnDeriv_le ξ μ Set.univ
  have hmν : Measurable (ν.rnDeriv μ) := Measure.measurable_rnDeriv ν μ
  have hmξ : Measurable (ξ.rnDeriv μ) := Measure.measurable_rnDeriv ξ μ
  calc
    ∫⁻ t, upperApprox μ ν D t * upperApprox μ ξ D t ∂μ
      ≤ ∫⁻ t, (ν.rnDeriv μ t * ξ.rnDeriv μ t + e * ν.rnDeriv μ t +
          e * ξ.rnDeriv μ t + e * e) ∂μ := lintegral_mono_ae hle_ae
    _ = (∫⁻ t, ν.rnDeriv μ t * ξ.rnDeriv μ t ∂μ) + e * (∫⁻ t, ν.rnDeriv μ t ∂μ) +
          e * (∫⁻ t, ξ.rnDeriv μ t ∂μ) + e * e * μ Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (hmξ.const_mul e),
          lintegral_add_right _ (hmν.const_mul e), lintegral_const_mul _ hmν,
          lintegral_const_mul _ hmξ, lintegral_const]
    _ ≤ (∫⁻ t, ν.rnDeriv μ t * ξ.rnDeriv μ t ∂μ) + e * ν Set.univ +
          e * ξ Set.univ + e * e * μ Set.univ := by gcongr
    _ = (∫⁻ t, ν.rnDeriv μ t * ξ.rnDeriv μ t ∂μ) +
          e * (ν Set.univ + ξ Set.univ) + ENNReal.ofReal (ε ^ 2) * μ Set.univ := by
        rw [he2, mul_add, add_assoc (∫⁻ t, ν.rnDeriv μ t * ξ.rnDeriv μ t ∂μ)]

/-- Part 1 of Theorem 2 (`thm:arbint`, equation `eq:arbintlimit`, lines 619–636 of
`arXiv:2309.06913`): if `∫⁻ upperApprox_ν * upperApprox_ξ ∂μ < ⊤` for some countable measurable
partition `D₀`, then the Radon–Nikodym product integral is finite and `partitionProductSum μ ν ξ D`
converges along the refinement filter `atTop` on `CountableMeasurablePartition Y` to
`∫⁻ t, ν.rnDeriv μ t * ξ.rnDeriv μ t ∂μ` (in both `ℝ≥0∞` and `ℝ`). -/
theorem tendsto_partitionProductSum (μ ν ξ : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    (hfin : ∃ D₀ : CountableMeasurablePartition Y,
      ∫⁻ t, upperApprox μ ν D₀ t * upperApprox μ ξ D₀ t ∂μ < ⊤) :
    (∫⁻ t, ν.rnDeriv μ t * ξ.rnDeriv μ t ∂μ < ⊤) ∧
    Tendsto (fun D ↦ partitionProductSum μ ν ξ D) atTop
      (𝓝 (∫⁻ t, ν.rnDeriv μ t * ξ.rnDeriv μ t ∂μ)) ∧
    Tendsto (fun D ↦ (partitionProductSum μ ν ξ D).toReal) atTop
      (𝓝 (∫⁻ t, ν.rnDeriv μ t * ξ.rnDeriv μ t ∂μ).toReal) := by
  obtain ⟨D₀, hD₀⟩ := hfin
  set I : ℝ≥0∞ := ∫⁻ t, ν.rnDeriv μ t * ξ.rnDeriv μ t ∂μ
  have hI_lt : I < ⊤ :=
    lt_of_le_of_lt (lintegral_rnDeriv_mul_le_upperApprox_mul μ ν ξ D₀) hD₀
  have hI_ne : I ≠ ⊤ := ne_of_lt hI_lt
  have hreal : Tendsto (fun D ↦ (partitionProductSum μ ν ξ D).toReal) atTop (𝓝 I.toReal) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set C : ℝ := ν.real Set.univ + ξ.real Set.univ + μ.real Set.univ + 1
    have hC_pos : 0 < C := by positivity
    set ε : ℝ := min 1 (δ / (2 * C))
    have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le : ε ≤ δ / (2 * C) := min_le_right _ _
    obtain ⟨Dν, hDν⟩ := exists_partition_hasApproxBounds μ ν hε_pos
    obtain ⟨Dξ, hDξ⟩ := exists_partition_hasApproxBounds μ ξ hε_pos
    refine ⟨Dν ⊔ Dξ, fun D hD ↦ ?_⟩
    have hν' : HasApproxBounds μ ν ε D := hDν.mono_le (le_sup_left.trans hD)
    have hξ' : HasApproxBounds μ ξ ε D := hDξ.mono_le (le_sup_right.trans hD)
    set E : ℝ≥0∞ :=
      ENNReal.ofReal ε * (ν Set.univ + ξ Set.univ) + ENNReal.ofReal (ε ^ 2) * μ Set.univ
    have hE_ne : E ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ξ _⟩),
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)⟩
    have hE_toReal : E.toReal < δ := by
      have h1 : E.toReal = ε * (ν.real Set.univ + ξ.real Set.univ) + ε ^ 2 * μ.real Set.univ := by
        simp only [E, ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ξ _⟩))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hε_pos),
          ENNReal.toReal_ofReal (sq_nonneg ε),
          ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ξ _)]
        rfl
      have hsq : ε ^ 2 ≤ ε := by nlinarith
      have h2 : E.toReal ≤ ε * C := by
        rw [h1]
        have hμ0 : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
        nlinarith
      have h3 : ε * C ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_right hε_le (le_of_lt hC_pos)
        have hEq : δ / (2 * C) * C = δ / 2 := by field_simp [ne_of_gt hC_pos]
        linarith
      linarith
    set U : ℝ≥0∞ := ∫⁻ t, upperApprox μ ν D t * upperApprox μ ξ D t ∂μ
    set S : ℝ≥0∞ := partitionProductSum μ ν ξ D
    have hU_le_I : U ≤ I + E :=
      (lintegral_upperApprox_mul_le_rnDeriv_mul_add μ ν ξ (le_of_lt hε_pos) hν' hξ').trans_eq
        (add_assoc _ _ _)
    have hU_le_S : U ≤ S + E :=
      (lintegral_upperApprox_mul_le_partitionProductSum_add μ ν ξ
        (le_of_lt hε_pos) hν' hξ').trans_eq (add_assoc _ _ _)
    have hI_le_U : I ≤ U := lintegral_rnDeriv_mul_le_upperApprox_mul μ ν ξ D
    have hS_le_U : S ≤ U := partitionProductSum_le_lintegral_upperApprox_mul μ ν ξ D
    have hU_ne : U ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hU_le_I
      (ENNReal.add_lt_top.mpr ⟨hI_lt, lt_top_iff_ne_top.mpr hE_ne⟩))
    have hS_ne : S ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hS_le_U (lt_top_iff_ne_top.mpr hU_ne))
    have hU_le_Ir : U.toReal ≤ I.toReal + E.toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hI_ne, hE_ne⟩) hU_le_I
      rwa [ENNReal.toReal_add hI_ne hE_ne] at this
    have hU_le_Sr : U.toReal ≤ S.toReal + E.toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hS_ne, hE_ne⟩) hU_le_S
      rwa [ENNReal.toReal_add hS_ne hE_ne] at this
    have hI_le_Ur : I.toReal ≤ U.toReal := ENNReal.toReal_mono hU_ne hI_le_U
    have hS_le_Ur : S.toReal ≤ U.toReal := ENNReal.toReal_mono hU_ne hS_le_U
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have henn : Tendsto (fun D ↦ partitionProductSum μ ν ξ D) atTop (𝓝 I) := by
    have hofReal : Tendsto (fun D ↦ ENNReal.ofReal (partitionProductSum μ ν ξ D).toReal)
        atTop (𝓝 (ENNReal.ofReal I.toReal)) :=
      (ENNReal.continuous_ofReal.tendsto I.toReal).comp hreal
    rw [ENNReal.ofReal_toReal hI_ne] at hofReal
    obtain ⟨Dν, hDν⟩ := exists_partition_hasApproxBounds μ ν zero_lt_one
    obtain ⟨Dξ, hDξ⟩ := exists_partition_hasApproxBounds μ ξ zero_lt_one
    refine hofReal.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨Dν ⊔ Dξ, fun D hD ↦ ?_⟩
    have hν' := hDν.mono_le (le_sup_left.trans hD)
    have hξ' := hDξ.mono_le (le_sup_right.trans hD)
    have hU_lt : ∫⁻ t, upperApprox μ ν D t * upperApprox μ ξ D t ∂μ < ⊤ := by
      refine lt_of_le_of_lt
        (lintegral_upperApprox_mul_le_rnDeriv_mul_add μ ν ξ zero_le_one hν' hξ') ?_
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨hI_lt, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.mpr ⟨measure_lt_top ν _, measure_lt_top ξ _⟩)⟩,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)⟩
    have hS_ne : partitionProductSum μ ν ξ D ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (partitionProductSum_le_lintegral_upperApprox_mul μ ν ξ D) hU_lt)
    exact ENNReal.ofReal_toReal hS_ne
  exact ⟨hI_lt, henn, hreal⟩

/-- A monotone chain `D : ℕ → CountableMeasurablePartition Y` is sufficiently fine for `(μ, ν, ξ)`
when for every `ε > 0`, some `D n` satisfies Lemma 2 (`HasApproxBounds`) for both `ν` and `ξ`. -/
def IsSufficientlyFineChain (μ ν ξ : Measure Y) (D : ℕ → CountableMeasurablePartition Y) : Prop :=
  Monotone D ∧ ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, HasApproxBounds μ ν ε (D n) ∧ HasApproxBounds μ ξ ε (D n)

/-- Every triple `(μ, ν, ξ)` of finite measures admits a sufficiently fine chain starting above any
chosen partition `D₀`. -/
theorem exists_isSufficientlyFineChain (μ ν ξ : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    (D₀ : CountableMeasurablePartition Y) :
    ∃ D : ℕ → CountableMeasurablePartition Y,
      D₀ ≤ D 0 ∧ IsSufficientlyFineChain μ ν ξ D := by
  have hP : ∀ n : ℕ, ∃ P : CountableMeasurablePartition Y,
      HasApproxBounds μ ν (1 / (n + 1 : ℝ)) P ∧ HasApproxBounds μ ξ (1 / (n + 1 : ℝ)) P := by
    intro n
    obtain ⟨Pν, hPν⟩ := exists_partition_hasApproxBounds μ ν (ε := 1 / (n + 1 : ℝ)) (by positivity)
    obtain ⟨Pξ, hPξ⟩ := exists_partition_hasApproxBounds μ ξ (ε := 1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨Pν ⊔ Pξ, hPν.mono_le le_sup_left, hPξ.mono_le le_sup_right⟩
  choose P hPν hPξ using hP
  let D : ℕ → CountableMeasurablePartition Y :=
    Nat.rec (D₀ ⊔ P 0) (fun n acc ↦ acc ⊔ P (n + 1))
  have hD_mono : Monotone D := monotone_nat_of_le_succ fun _ ↦ le_sup_left
  have hP_le : ∀ n, P n ≤ D n := by
    intro n
    cases n with
    | zero => exact le_sup_right
    | succ k => exact le_sup_right
  refine ⟨D, le_sup_left, hD_mono, fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨n, (hPν n).mono_le (hP_le n) |>.mono_eps (by positivity) (le_of_lt hn),
    (hPξ n).mono_le (hP_le n) |>.mono_eps (by positivity) (le_of_lt hn)⟩

/-- Full Theorem 2 (`thm:arbint`, equations `eq:arbintlimit` and `eq:arbintlimit2`, lines 619–639
of `arXiv:2309.06913`): for any sufficiently fine countable chain `D_0 ≤ D_1 ≤ ...` with
`f = ⨅ n, (dν/dμ)_{D_n}^+` and `g = ⨅ n, (dξ/dμ)_{D_n}^+`, the partition sums converge to
`∫⁻ f * g ∂μ = ⨅ n, ∫⁻ (dν/dμ)_{D_n}^+ * (dξ/dμ)_{D_n}^+ ∂μ = ∫⁻ ν.rnDeriv μ * ξ.rnDeriv μ ∂μ`,
and likewise in `ℝ` with Bochner integrals. -/
theorem arbint_chain (μ ν ξ : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    (hfin : ∃ D₀ : CountableMeasurablePartition Y,
      ∫⁻ t, upperApprox μ ν D₀ t * upperApprox μ ξ D₀ t ∂μ < ⊤)
    {D : ℕ → CountableMeasurablePartition Y} (hD : IsSufficientlyFineChain μ ν ξ D) :
    let f : Y → ℝ≥0∞ := fun t ↦ ⨅ n, upperApprox μ ν (D n) t
    let g : Y → ℝ≥0∞ := fun t ↦ ⨅ n, upperApprox μ ξ (D n) t
    (∫⁻ t, f t * g t ∂μ = ∫⁻ t, ν.rnDeriv μ t * ξ.rnDeriv μ t ∂μ) ∧
    (∫⁻ t, f t * g t ∂μ = ⨅ n, ∫⁻ t, upperApprox μ ν (D n) t * upperApprox μ ξ (D n) t ∂μ) ∧
    Tendsto (fun n ↦ partitionProductSum μ ν ξ (D n)) atTop (𝓝 (∫⁻ t, f t * g t ∂μ)) ∧
    Tendsto (fun n ↦ (partitionProductSum μ ν ξ (D n)).toReal) atTop
      (𝓝 (∫ t, (f t).toReal * (g t).toReal ∂μ)) := by
  intro f g
  obtain ⟨D₀, hD₀⟩ := hfin
  set I : ℝ≥0∞ := ∫⁻ t, ν.rnDeriv μ t * ξ.rnDeriv μ t ∂μ
  have hI_lt : I < ⊤ := lt_of_le_of_lt (lintegral_rnDeriv_mul_le_upperApprox_mul μ ν ξ D₀) hD₀
  have hI_ne : I ≠ ⊤ := ne_of_lt hI_lt
  -- Step 1: `f =ᵐ[μ] ν.rnDeriv μ` and `g =ᵐ[μ] ξ.rnDeriv μ`.
  have hf_ae : f =ᵐ[μ] ν.rnDeriv μ := by
    have hge : ν.rnDeriv μ ≤ᵐ[μ] f := by
      have hall : ∀ᵐ t ∂μ, ∀ n : ℕ, ν.rnDeriv μ t ≤ upperApprox μ ν (D n) t :=
        ae_all_iff.mpr fun n ↦ rnDeriv_ae_le_upperApprox μ ν (D n)
      filter_upwards [hall] with t ht
      exact le_iInf ht
    have hle : f ≤ᵐ[μ] ν.rnDeriv μ := by
      have hstep : ∀ k : ℕ, ∀ᵐ t ∂μ, f t ≤ ν.rnDeriv μ t + ENNReal.ofReal (1 / (k + 1 : ℝ)) := by
        intro k
        obtain ⟨n, hnν, _⟩ := hD.2 (1 / (k + 1 : ℝ)) (by positivity)
        filter_upwards [lowerApprox_ae_le_rnDeriv μ ν (D n)] with t ht
        exact (iInf_le _ n).trans ((upperApprox_le_lowerApprox_add (by positivity) hnν t).trans
          (add_le_add_left ht _))
      filter_upwards [ae_all_iff.mpr hstep] with t ht
      refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (ε : ℝ) from hε)
      have hof : ENNReal.ofReal (1 / (k + 1 : ℝ)) ≤ (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hk)
      exact (ht k).trans (add_le_add_right hof _)
    exact Filter.EventuallyLE.antisymm hle hge
  have hg_ae : g =ᵐ[μ] ξ.rnDeriv μ := by
    have hge : ξ.rnDeriv μ ≤ᵐ[μ] g := by
      have hall : ∀ᵐ t ∂μ, ∀ n : ℕ, ξ.rnDeriv μ t ≤ upperApprox μ ξ (D n) t :=
        ae_all_iff.mpr fun n ↦ rnDeriv_ae_le_upperApprox μ ξ (D n)
      filter_upwards [hall] with t ht
      exact le_iInf ht
    have hle : g ≤ᵐ[μ] ξ.rnDeriv μ := by
      have hstep : ∀ k : ℕ, ∀ᵐ t ∂μ, g t ≤ ξ.rnDeriv μ t + ENNReal.ofReal (1 / (k + 1 : ℝ)) := by
        intro k
        obtain ⟨n, _, hnξ⟩ := hD.2 (1 / (k + 1 : ℝ)) (by positivity)
        filter_upwards [lowerApprox_ae_le_rnDeriv μ ξ (D n)] with t ht
        exact (iInf_le _ n).trans ((upperApprox_le_lowerApprox_add (by positivity) hnξ t).trans
          (add_le_add_left ht _))
      filter_upwards [ae_all_iff.mpr hstep] with t ht
      refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (ε : ℝ) from hε)
      have hof : ENNReal.ofReal (1 / (k + 1 : ℝ)) ≤ (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hk)
      exact (ht k).trans (add_le_add_right hof _)
    exact Filter.EventuallyLE.antisymm hle hge
  have hfg_eq_I : ∫⁻ t, f t * g t ∂μ = I := by
    refine lintegral_congr_ae ?_
    filter_upwards [hf_ae, hg_ae] with t hft hgt
    rw [hft, hgt]
  -- Step 2: `I = ⨅ n, ∫⁻ upperApprox_ν (D n) * upperApprox_ξ (D n) ∂μ`.
  have hinf_eq : I = ⨅ n, ∫⁻ t, upperApprox μ ν (D n) t * upperApprox μ ξ (D n) t ∂μ := by
    refine le_antisymm ?_ ?_
    · exact le_iInf fun n ↦ lintegral_rnDeriv_mul_le_upperApprox_mul μ ν ξ (D n)
    · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      set C : ℝ := ν.real Set.univ + ξ.real Set.univ + μ.real Set.univ + 1
      have hC_pos : 0 < C := by positivity
      set ε : ℝ := min 1 ((δ : ℝ) / (2 * C))
      have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
      obtain ⟨n, hnν, hnξ⟩ := hD.2 ε hε_pos
      have hbound := lintegral_upperApprox_mul_le_rnDeriv_mul_add μ ν ξ (le_of_lt hε_pos) hnν hnξ
      have hE_le : ENNReal.ofReal ε * (ν Set.univ + ξ Set.univ) +
          ENNReal.ofReal (ε ^ 2) * μ Set.univ ≤ (δ : ℝ≥0∞) := by
        have hE_ne : ENNReal.ofReal ε * (ν Set.univ + ξ Set.univ) +
            ENNReal.ofReal (ε ^ 2) * μ Set.univ ≠ ⊤ :=
          ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ξ _⟩),
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)⟩
        rw [← ENNReal.ofReal_toReal hE_ne, ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (ENNReal.ofReal ε * (ν Set.univ + ξ Set.univ) +
            ENNReal.ofReal (ε ^ 2) * μ Set.univ).toReal =
            ε * (ν.real Set.univ + ξ.real Set.univ) + ε ^ 2 * μ.real Set.univ := by
          simp only [ENNReal.toReal_add
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ξ _⟩))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hε_pos),
            ENNReal.toReal_ofReal (sq_nonneg ε),
            ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ξ _)]
          rfl
        have hε1 : ε ≤ 1 := min_le_left _ _
        have hε2 : ε ≤ (δ : ℝ) / (2 * C) := min_le_right _ _
        have hsq : ε ^ 2 ≤ ε := by nlinarith
        have hμ0 : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
        have h2 : ε * (ν.real Set.univ + ξ.real Set.univ) + ε ^ 2 * μ.real Set.univ ≤ ε * C := by
          nlinarith
        have h3 : ε * C ≤ (δ : ℝ) / 2 := by
          have := mul_le_mul_of_nonneg_right hε2 (le_of_lt hC_pos)
          have hEq : (δ : ℝ) / (2 * C) * C = (δ : ℝ) / 2 := by field_simp [ne_of_gt hC_pos]
          linarith
        have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := δ.coe_nonneg
        linarith
      calc
        ⨅ m, ∫⁻ t, upperApprox μ ν (D m) t * upperApprox μ ξ (D m) t ∂μ
          ≤ ∫⁻ t, upperApprox μ ν (D n) t * upperApprox μ ξ (D n) t ∂μ := iInf_le _ n
        _ ≤ I + (ENNReal.ofReal ε * (ν Set.univ + ξ Set.univ) +
              ENNReal.ofReal (ε ^ 2) * μ Set.univ) := hbound.trans_eq (add_assoc _ _ _)
        _ ≤ I + (δ : ℝ≥0∞) := add_le_add_right hE_le I
  -- Step 3: Convergence of `partitionProductSum μ ν ξ (D n)` to `I` (in `ℝ` and `ℝ≥0∞`).
  have hreal_chain :
      Tendsto (fun n ↦ (partitionProductSum μ ν ξ (D n)).toReal) atTop (𝓝 I.toReal) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set C : ℝ := ν.real Set.univ + ξ.real Set.univ + μ.real Set.univ + 1
    have hC_pos : 0 < C := by positivity
    set ε : ℝ := min 1 (δ / (2 * C))
    have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
    obtain ⟨N, hNν, hNξ⟩ := hD.2 ε hε_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hν' : HasApproxBounds μ ν ε (D n) := hNν.mono_le (hD.1 hn)
    have hξ' : HasApproxBounds μ ξ ε (D n) := hNξ.mono_le (hD.1 hn)
    set E : ℝ≥0∞ :=
      ENNReal.ofReal ε * (ν Set.univ + ξ Set.univ) + ENNReal.ofReal (ε ^ 2) * μ Set.univ
    have hE_ne : E ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ξ _⟩),
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)⟩
    have hE_lt : E.toReal < δ := by
      have h1 : E.toReal = ε * (ν.real Set.univ + ξ.real Set.univ) + ε ^ 2 * μ.real Set.univ := by
        simp only [E, ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ξ _⟩))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hε_pos),
          ENNReal.toReal_ofReal (sq_nonneg ε),
          ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ξ _)]
        rfl
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hε2 : ε ≤ δ / (2 * C) := min_le_right _ _
      have hsq : ε ^ 2 ≤ ε := by nlinarith
      have hμ0 : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
      have h2 : E.toReal ≤ ε * C := by rw [h1]; nlinarith
      have h3 : ε * C ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_right hε2 (le_of_lt hC_pos)
        have hEq : δ / (2 * C) * C = δ / 2 := by field_simp [ne_of_gt hC_pos]
        linarith
      linarith
    set U : ℝ≥0∞ := ∫⁻ t, upperApprox μ ν (D n) t * upperApprox μ ξ (D n) t ∂μ
    set S : ℝ≥0∞ := partitionProductSum μ ν ξ (D n)
    have hU_le_I : U ≤ I + E :=
      (lintegral_upperApprox_mul_le_rnDeriv_mul_add μ ν ξ (le_of_lt hε_pos) hν' hξ').trans_eq
        (add_assoc _ _ _)
    have hU_le_S : U ≤ S + E :=
      (lintegral_upperApprox_mul_le_partitionProductSum_add μ ν ξ
        (le_of_lt hε_pos) hν' hξ').trans_eq (add_assoc _ _ _)
    have hI_le_U : I ≤ U := lintegral_rnDeriv_mul_le_upperApprox_mul μ ν ξ (D n)
    have hS_le_U : S ≤ U := partitionProductSum_le_lintegral_upperApprox_mul μ ν ξ (D n)
    have hU_ne : U ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hU_le_I
      (ENNReal.add_lt_top.mpr ⟨hI_lt, lt_top_iff_ne_top.mpr hE_ne⟩))
    have hS_ne : S ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hS_le_U (lt_top_iff_ne_top.mpr hU_ne))
    have hU_le_Ir : U.toReal ≤ I.toReal + E.toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hI_ne, hE_ne⟩) hU_le_I
      rwa [ENNReal.toReal_add hI_ne hE_ne] at this
    have hU_le_Sr : U.toReal ≤ S.toReal + E.toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hS_ne, hE_ne⟩) hU_le_S
      rwa [ENNReal.toReal_add hS_ne hE_ne] at this
    have hI_le_Ur : I.toReal ≤ U.toReal := ENNReal.toReal_mono hU_ne hI_le_U
    have hS_le_Ur : S.toReal ≤ U.toReal := ENNReal.toReal_mono hU_ne hS_le_U
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have henn_chain : Tendsto (fun n ↦ partitionProductSum μ ν ξ (D n)) atTop (𝓝 I) := by
    have hofReal : Tendsto (fun n ↦ ENNReal.ofReal (partitionProductSum μ ν ξ (D n)).toReal)
        atTop (𝓝 (ENNReal.ofReal I.toReal)) :=
      (ENNReal.continuous_ofReal.tendsto I.toReal).comp hreal_chain
    rw [ENNReal.ofReal_toReal hI_ne] at hofReal
    obtain ⟨N, hNν, hNξ⟩ := hD.2 1 zero_lt_one
    refine hofReal.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hν' := hNν.mono_le (hD.1 hn)
    have hξ' := hNξ.mono_le (hD.1 hn)
    have hU_lt : ∫⁻ t, upperApprox μ ν (D n) t * upperApprox μ ξ (D n) t ∂μ < ⊤ := by
      refine lt_of_le_of_lt
        (lintegral_upperApprox_mul_le_rnDeriv_mul_add μ ν ξ zero_le_one hν' hξ') ?_
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨hI_lt, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.mpr ⟨measure_lt_top ν _, measure_lt_top ξ _⟩)⟩,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)⟩
    have hS_ne : partitionProductSum μ ν ξ (D n) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (partitionProductSum_le_lintegral_upperApprox_mul μ ν ξ (D n)) hU_lt)
    exact ENNReal.ofReal_toReal hS_ne
  -- Step 4: Bochner integral `∫ t, (f t).toReal * (g t).toReal ∂μ = I.toReal`.
  have hbochner : ∫ t, (f t).toReal * (g t).toReal ∂μ = I.toReal := by
    have hf_meas : Measurable f := Measurable.iInf fun n ↦ measurable_upperApprox μ ν (D n)
    have hg_meas : Measurable g := Measurable.iInf fun n ↦ measurable_upperApprox μ ξ (D n)
    have hprod_meas : Measurable (fun t ↦ (f t).toReal * (g t).toReal) :=
      hf_meas.ennreal_toReal.mul hg_meas.ennreal_toReal
    have hnonneg : ∀ t, 0 ≤ (f t).toReal * (g t).toReal :=
      fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg)
      hprod_meas.aestronglyMeasurable, ← hfg_eq_I]
    congr 1
    refine lintegral_congr_ae ?_
    obtain ⟨N, hNν, hNξ⟩ := hD.2 1 zero_lt_one
    refine Eventually.of_forall fun t ↦ ?_
    have hf_lt : f t < ⊤ := lt_of_le_of_lt (iInf_le _ N)
      (upperApprox_lt_top_of_hasApproxBounds hNν t)
    have hg_lt : g t < ⊤ := lt_of_le_of_lt (iInf_le _ N)
      (upperApprox_lt_top_of_hasApproxBounds hNξ t)
    dsimp only
    rw [← ENNReal.toReal_mul, ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ne_of_lt hf_lt)
      (ne_of_lt hg_lt))]
  refine ⟨hfg_eq_I, hfg_eq_I.trans hinf_eq, ?_, ?_⟩
  · rwa [hfg_eq_I]
  · rwa [hbochner]

end Theorem2

section RectangleComposition

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Left slice measure `B ↦ θ (A ×ˢ B)` on `Y` for a joint measure `θ` on `X × Y`. -/
noncomputable def leftSlice (θ : Measure (X × Y)) (A : Set X) : Measure Y :=
  (θ.restrict (A ×ˢ Set.univ)).snd

/-- Right slice measure `B ↦ η (B ×ˢ C)` on `Y` for a joint measure `η` on `Y × Z`. -/
noncomputable def rightSlice (η : Measure (Y × Z)) (C : Set Z) : Measure Y :=
  (η.restrict (Set.univ ×ˢ C)).fst

/-- Evaluation of `leftSlice θ A` on a measurable set `B`. -/
theorem leftSlice_apply (θ : Measure (X × Y)) {A : Set X} {B : Set Y}
    (hB : MeasurableSet B) :
    leftSlice θ A B = θ (A ×ˢ B) := by
  rw [leftSlice, Measure.snd_apply hB, Measure.restrict_apply (measurable_snd hB)]
  congr 1
  ext ⟨x, y⟩
  simp [and_comm]

/-- Evaluation of `rightSlice η C` on a measurable set `B`. -/
theorem rightSlice_apply (η : Measure (Y × Z)) {B : Set Y} {C : Set Z}
    (hB : MeasurableSet B) :
    rightSlice η C B = η (B ×ˢ C) := by
  rw [rightSlice, Measure.fst_apply hB, Measure.restrict_apply (measurable_fst hB)]
  congr 1
  ext ⟨y, z⟩
  simp

/-- For a coupling `θ` of `μ` and `ν`, `leftSlice θ A ≤ ν`. -/
theorem leftSlice_le {θ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hθ : TauCeti.IsCoupling θ μ ν) (A : Set X) :
    leftSlice θ A ≤ ν := by
  rw [← hθ.snd_eq, leftSlice, Measure.snd, Measure.snd]
  exact Measure.map_mono Measure.restrict_le_self measurable_snd

/-- For a coupling `η` of `ν` and `ξ`, `rightSlice η C ≤ ν`. -/
theorem rightSlice_le {η : Measure (Y × Z)} {ν : Measure Y} {ξ : Measure Z}
    (hη : TauCeti.IsCoupling η ν ξ) (C : Set Z) :
    rightSlice η C ≤ ν := by
  rw [← hη.fst_eq, rightSlice, Measure.fst, Measure.fst]
  exact Measure.map_mono Measure.restrict_le_self measurable_fst

/-- `leftSlice θ A` is finite whenever `ν` is finite. -/
theorem isFiniteMeasure_leftSlice {θ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure ν] (hθ : TauCeti.IsCoupling θ μ ν) (A : Set X) :
    IsFiniteMeasure (leftSlice θ A) :=
  isFiniteMeasure_of_le ν (leftSlice_le hθ A)

/-- `rightSlice η C` is finite whenever `ν` is finite. -/
theorem isFiniteMeasure_rightSlice {η : Measure (Y × Z)} {ν : Measure Y} {ξ : Measure Z}
    [IsFiniteMeasure ν] (hη : TauCeti.IsCoupling η ν ξ) (C : Set Z) :
    IsFiniteMeasure (rightSlice η C) :=
  isFiniteMeasure_of_le ν (rightSlice_le hη C)

omit [MeasurableSpace X] [MeasurableSpace Y] in
private lemma swap_preimage_prod {A : Set X} {B : Set Y} :
    Prod.swap ⁻¹' (B ×ˢ A) = A ×ˢ B := by
  ext ⟨x, y⟩
  simp

/-- Swapping coordinates exchanges `leftSlice` and `rightSlice` on measurable sets. -/
theorem leftSlice_map_swap (η : Measure (Y × Z)) {C : Set Z} (hC : MeasurableSet C) :
    leftSlice (η.map Prod.swap) C = rightSlice η C := by
  ext B hB
  rw [leftSlice_apply _ hB, rightSlice_apply _ hB,
    Measure.map_apply measurable_swap (hC.prod hB), swap_preimage_prod]

/-- Rectangle composition `(θ ; η)(A ×ˢ C)` (equation `eq:comp`, line 606 of `arXiv:2309.06913`),
defined as the Radon–Nikodym product integral `∫⁻ t, d(θ(A × -))/dν * d(η(- × C))/dν ∂ν`,
which by Theorem 2 equals the partition-refinement limit
`lim_D ∑_{B ∈ D, ν(B)>0} θ(A × B) η(B × C) / ν(B)`. -/
noncomputable def compRect (θ : Measure (X × Y)) (η : Measure (Y × Z)) (ν : Measure Y)
    (A : Set X) (C : Set Z) : ℝ≥0∞ :=
  ∫⁻ t, (leftSlice θ A).rnDeriv ν t * (rightSlice η C).rnDeriv ν t ∂ν

/-- Convergence of the partition-refinement formula (equation `eq:comp`, line 606 of
`arXiv:2309.06913`) to `compRect θ η ν A C` for arbitrary couplings on arbitrary probability
(or finite measure) spaces. -/
theorem tendsto_compRect {θ : Measure (X × Y)} {η : Measure (Y × Z)}
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z} [IsFiniteMeasure ν]
    (hθ : TauCeti.IsCoupling θ μ ν) (hη : TauCeti.IsCoupling η ν ξ) (A : Set X) (C : Set Z) :
    Tendsto
      (fun D : CountableMeasurablePartition Y ↦
        ∑' B : {B // B ∈ D.cells ∧ 0 < ν B}, θ (A ×ˢ B.1) * η (B.1 ×ˢ C) / ν B.1)
      atTop (𝓝 (compRect θ η ν A C)) := by
  have : IsFiniteMeasure (leftSlice θ A) := isFiniteMeasure_leftSlice hθ A
  have : IsFiniteMeasure (rightSlice η C) := isFiniteMeasure_rightSlice hη C
  have hfin : ∃ D₀ : CountableMeasurablePartition Y,
      ∫⁻ t, upperApprox ν (leftSlice θ A) D₀ t * upperApprox ν (rightSlice η C) D₀ t ∂ν < ⊤ := by
    refine ⟨⊥, ?_⟩
    have hle1 : ∀ t, upperApprox ν (leftSlice θ A) ⊥ t ≤ 1 := by
      intro t
      by_cases ht : t ∈ (⊥ : CountableMeasurablePartition Y).posUnion ν
      · obtain ⟨B, hB, hpos, htB⟩ := CountableMeasurablePartition.mem_posUnion_iff.mp ht
        rw [upperApprox_of_mem hB hpos htB]
        refine upperCell_le_of_le fun C' _ _ _ ↦ ?_
        exact ENNReal.div_le_of_le_mul (by simpa using leftSlice_le hθ A C')
      · rw [upperApprox_of_notMem_posUnion ht]
        exact zero_le_one
    have hle2 : ∀ t, upperApprox ν (rightSlice η C) ⊥ t ≤ 1 := by
      intro t
      by_cases ht : t ∈ (⊥ : CountableMeasurablePartition Y).posUnion ν
      · obtain ⟨B, hB, hpos, htB⟩ := CountableMeasurablePartition.mem_posUnion_iff.mp ht
        rw [upperApprox_of_mem hB hpos htB]
        refine upperCell_le_of_le fun C' _ _ _ ↦ ?_
        exact ENNReal.div_le_of_le_mul (by simpa using rightSlice_le hη C C')
      · rw [upperApprox_of_notMem_posUnion ht]
        exact zero_le_one
    calc
      ∫⁻ t, upperApprox ν (leftSlice θ A) ⊥ t * upperApprox ν (rightSlice η C) ⊥ t ∂ν
        ≤ ∫⁻ _t, (1 : ℝ≥0∞) ∂ν :=
          lintegral_mono fun t ↦ by simpa using mul_le_mul' (hle1 t) (hle2 t)
      _ = ν Set.univ := by rw [lintegral_const, one_mul]
      _ < ⊤ := measure_lt_top ν _
  have htend := (tendsto_partitionProductSum ν (leftSlice θ A) (rightSlice η C) hfin).2.1
  refine htend.congr fun D ↦ ?_
  unfold partitionProductSum
  refine tsum_congr fun B ↦ ?_
  rw [leftSlice_apply θ (D.measurable B.1 B.2.1), rightSlice_apply η (D.measurable B.1 B.2.1)]

/-- Left marginal of `compRect`: `(θ ; η)(A ×ˢ Z) = μ A`. -/
theorem compRect_univ_right {θ : Measure (X × Y)} {η : Measure (Y × Z)}
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z} [IsFiniteMeasure ν]
    (hθ : TauCeti.IsCoupling θ μ ν) (hη : TauCeti.IsCoupling η ν ξ)
    {A : Set X} (hA : MeasurableSet A) :
    compRect θ η ν A Set.univ = μ A := by
  have : IsFiniteMeasure (leftSlice θ A) := isFiniteMeasure_leftSlice hθ A
  have hright : rightSlice η Set.univ = ν := by
    ext B hB
    rw [rightSlice_apply η hB, hη.measure_prod_univ hB]
  have hrn1 : (rightSlice η Set.univ).rnDeriv ν =ᵐ[ν] 1 := by
    rw [hright]
    exact Measure.rnDeriv_self ν
  have hac : leftSlice θ A ≪ ν := Measure.absolutelyContinuous_of_le (leftSlice_le hθ A)
  calc
    compRect θ η ν A Set.univ
      = ∫⁻ t, (leftSlice θ A).rnDeriv ν t * 1 ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hrn1] with t ht
        rw [ht, Pi.one_apply]
    _ = ∫⁻ t, (leftSlice θ A).rnDeriv ν t ∂ν := by simp
    _ = (ν.withDensity ((leftSlice θ A).rnDeriv ν)) Set.univ := by
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    _ = leftSlice θ A Set.univ := by rw [Measure.withDensity_rnDeriv_eq _ _ hac]
    _ = θ (A ×ˢ Set.univ) := leftSlice_apply θ MeasurableSet.univ
    _ = μ A := hθ.measure_prod_univ hA

/-- Right marginal of `compRect`: `(θ ; η)(X ×ˢ C) = ξ C`. -/
theorem compRect_univ_left {θ : Measure (X × Y)} {η : Measure (Y × Z)}
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z} [IsFiniteMeasure ν]
    (hθ : TauCeti.IsCoupling θ μ ν) (hη : TauCeti.IsCoupling η ν ξ)
    {C : Set Z} (hC : MeasurableSet C) :
    compRect θ η ν Set.univ C = ξ C := by
  have : IsFiniteMeasure (rightSlice η C) := isFiniteMeasure_rightSlice hη C
  have hleft : leftSlice θ Set.univ = ν := by
    ext B hB
    rw [leftSlice_apply θ hB, hθ.measure_univ_prod hB]
  have hrn1 : (leftSlice θ Set.univ).rnDeriv ν =ᵐ[ν] 1 := by
    rw [hleft]
    exact Measure.rnDeriv_self ν
  have hac : rightSlice η C ≪ ν := Measure.absolutelyContinuous_of_le (rightSlice_le hη C)
  calc
    compRect θ η ν Set.univ C
      = ∫⁻ t, 1 * (rightSlice η C).rnDeriv ν t ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hrn1] with t ht
        rw [ht, Pi.one_apply]
    _ = ∫⁻ t, (rightSlice η C).rnDeriv ν t ∂ν := by simp
    _ = (ν.withDensity ((rightSlice η C).rnDeriv ν)) Set.univ := by
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    _ = rightSlice η C Set.univ := by rw [Measure.withDensity_rnDeriv_eq _ _ hac]
    _ = η (Set.univ ×ˢ C) := rightSlice_apply η MeasurableSet.univ
    _ = ξ C := hη.measure_univ_prod hC

/-- Evaluating `compRect` when the left and right slice measures are restrictions of `ν` to
measurable sets `E` and `F`. -/
theorem compRect_of_slices_eq_restrict {θ : Measure (X × Y)} {η : Measure (Y × Z)}
    {ν : Measure Y} [SigmaFinite ν] {A : Set X} {C : Set Z} {E F : Set Y}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hleft : leftSlice θ A = ν.restrict E) (hright : rightSlice η C = ν.restrict F) :
    compRect θ η ν A C = ν (E ∩ F) := by
  unfold compRect
  rw [hleft, hright]
  have h1 := Measure.rnDeriv_restrict_self ν hE
  have h2 := Measure.rnDeriv_restrict_self ν hF
  calc
    ∫⁻ t, (ν.restrict E).rnDeriv ν t * (ν.restrict F).rnDeriv ν t ∂ν
      = ∫⁻ t, (E ∩ F).indicator (1 : Y → ℝ≥0∞) t ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [h1, h2] with t ht1 ht2
        rw [ht1, ht2]
        by_cases hte : t ∈ E <;> by_cases htf : t ∈ F <;> simp [hte, htf]
    _ = ν (E ∩ F) := by
        rw [lintegral_indicator (hE.inter hF), Pi.one_def, lintegral_const, one_mul,
          Measure.restrict_apply_univ]

/-- Dagger symmetry of `compRect` (Section 6, lines 616–617 of `arXiv:2309.06913`):
`(η† ; θ†)(C ×ˢ A) = (θ ; η)(A ×ˢ C)` for measurable `A, C`. -/
theorem compRect_swap (θ : Measure (X × Y)) (η : Measure (Y × Z)) (ν : Measure Y)
    {A : Set X} (hA : MeasurableSet A) {C : Set Z} (hC : MeasurableSet C) :
    compRect (η.map Prod.swap) (θ.map Prod.swap) ν C A = compRect θ η ν A C := by
  have h1 : leftSlice (η.map Prod.swap) C = rightSlice η C := by
    ext B hB
    rw [leftSlice_apply _ hB, rightSlice_apply _ hB,
      Measure.map_apply measurable_swap (hC.prod hB), swap_preimage_prod]
  have h2 : rightSlice (θ.map Prod.swap) A = leftSlice θ A := by
    ext B hB
    rw [rightSlice_apply _ hB, leftSlice_apply _ hB,
      Measure.map_apply measurable_swap (hB.prod hA), swap_preimage_prod]
  unfold compRect
  rw [h1, h2]
  congr 1
  funext t
  exact mul_comm _ _

/-- Finite additivity of `compRect` on pairwise disjoint measurable sets in the first factor
(Corollary proof part (i), lines 686–709 of `arXiv:2309.06913`). -/
theorem compRect_biUnion_left {ι : Type*} (s : Finset ι)
    {θ : Measure (X × Y)} {η : Measure (Y × Z)}
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z} [IsFiniteMeasure ν]
    (hθ : TauCeti.IsCoupling θ μ ν) (hη : TauCeti.IsCoupling η ν ξ)
    {A : ι → Set X} (hA_meas : ∀ i ∈ s, MeasurableSet (A i))
    (hA_disj : (s : Set ι).PairwiseDisjoint A) (C : Set Z) :
    compRect θ η ν (⋃ i ∈ s, A i) C = ∑ i ∈ s, compRect θ η ν (A i) C := by
  classical
  have : IsFiniteMeasure (rightSlice η C) := isFiniteMeasure_rightSlice hη C
  have hsum_apply : ∀ (t : Finset ι) (m : ι → Measure Y) (B : Set Y),
      (∑ i ∈ t, m i) B = ∑ i ∈ t, m i B := by
    intro t m B
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  have hslice_eq : ∀ t : Finset ι, (∀ i ∈ t, MeasurableSet (A i)) →
      (t : Set ι).PairwiseDisjoint A →
      leftSlice θ (⋃ i ∈ t, A i) = ∑ i ∈ t, leftSlice θ (A i) := by
    intro t ht_meas ht_disj
    ext B hB
    rw [leftSlice_apply θ hB, hsum_apply]
    simp_rw [leftSlice_apply θ hB]
    have hprod : (⋃ i ∈ t, A i) ×ˢ B = ⋃ i ∈ t, (A i ×ˢ B) := by
      ext ⟨x, y⟩
      simp only [Set.mem_prod, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨⟨i, hi, hxi⟩, hy⟩ ↦ ⟨i, hi, hxi, hy⟩, fun ⟨i, hi, hxi, hy⟩ ↦ ⟨⟨i, hi, hxi⟩, hy⟩⟩
    rw [hprod, measure_biUnion_finset]
    · intro i hi j hj hij
      exact Set.disjoint_left.mpr fun p hp1 hp2 ↦
        Set.disjoint_left.mp (ht_disj hi hj hij) hp1.1 hp2.1
    · intro i hi
      exact (ht_meas i hi).prod hB
  have hrn_sum : (leftSlice θ (⋃ i ∈ s, A i)).rnDeriv ν =ᵐ[ν]
      fun t ↦ ∑ i ∈ s, (leftSlice θ (A i)).rnDeriv ν t := by
    rw [hslice_eq s hA_meas hA_disj]
    have hfin_each : ∀ i ∈ s, IsFiniteMeasure (leftSlice θ (A i)) :=
      fun i _ ↦ isFiniteMeasure_leftSlice hθ (A i)
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Measure.rnDeriv_zero ν
    | @insert a t ha ih =>
      have : IsFiniteMeasure (leftSlice θ (A a)) := hfin_each a (Finset.mem_insert_self a t)
      have : IsFiniteMeasure (∑ i ∈ t, leftSlice θ (A i)) := by
        have hle : ∑ i ∈ t, leftSlice θ (A i) ≤ leftSlice θ (⋃ i ∈ insert a t, A i) := by
          rw [hslice_eq (insert a t) hA_meas hA_disj, Finset.sum_insert ha]
          exact Measure.le_add_left le_rfl
        exact isFiniteMeasure_of_le _ (hle.trans (leftSlice_le hθ _))
      have hsub : ∀ i ∈ t, IsFiniteMeasure (leftSlice θ (A i)) :=
        fun i hi ↦ hfin_each i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha]
      have hadd := Measure.rnDeriv_add (leftSlice θ (A a)) (∑ i ∈ t, leftSlice θ (A i)) ν
      have hih := ih (fun i hi ↦ hA_meas i (Finset.mem_insert_of_mem hi))
        (hA_disj.subset (Finset.subset_insert a t)) hsub
      filter_upwards [hadd, hih] with x hax htx
      rw [hax, Pi.add_apply, htx, Finset.sum_insert ha]
  unfold compRect
  calc
    ∫⁻ t, (leftSlice θ (⋃ i ∈ s, A i)).rnDeriv ν t * (rightSlice η C).rnDeriv ν t ∂ν
      = ∫⁻ t, (∑ i ∈ s, (leftSlice θ (A i)).rnDeriv ν t) * (rightSlice η C).rnDeriv ν t ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hrn_sum] with t ht
        rw [ht]
    _ = ∫⁻ t, ∑ i ∈ s, (leftSlice θ (A i)).rnDeriv ν t * (rightSlice η C).rnDeriv ν t ∂ν := by
        congr 1; funext t; rw [Finset.sum_mul]
    _ = ∑ i ∈ s, ∫⁻ t, (leftSlice θ (A i)).rnDeriv ν t * (rightSlice η C).rnDeriv ν t ∂ν :=
        lintegral_finsetSum s fun i _ ↦
          (Measure.measurable_rnDeriv _ _).mul (Measure.measurable_rnDeriv _ _)

/-- Finite additivity of `compRect` on pairwise disjoint measurable sets in the second factor. -/
theorem compRect_biUnion_right {ι : Type*} (s : Finset ι)
    {θ : Measure (X × Y)} {η : Measure (Y × Z)}
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z} [IsFiniteMeasure ν]
    (hθ : TauCeti.IsCoupling θ μ ν) (hη : TauCeti.IsCoupling η ν ξ)
    {A : Set X} (hA : MeasurableSet A)
    {C : ι → Set Z} (hC_meas : ∀ i ∈ s, MeasurableSet (C i))
    (hC_disj : (s : Set ι).PairwiseDisjoint C) :
    compRect θ η ν A (⋃ i ∈ s, C i) = ∑ i ∈ s, compRect θ η ν A (C i) := by
  have hC_un : MeasurableSet (⋃ i ∈ s, C i) := Finset.measurableSet_biUnion s hC_meas
  rw [← compRect_swap θ η ν hA hC_un,
    compRect_biUnion_left s hη.swap hθ.swap hC_meas hC_disj A]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact compRect_swap θ η ν hA (hC_meas i hi)

end RectangleComposition

section KernelAgreementAndStandardBorel

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- When the second coupling disintegrates as `ν ⊗ₘ Q`, composition with an arbitrary coupling
`θ` on `X × Y` produces a genuine probability measure on `X × Z` given by pushing forward
`θ ⊗ₘ Q.prodMkLeft X` along `((x, y), z) ↦ (x, z)`. -/
noncomputable def composeWithKernel (θ : Measure (X × Y)) (Q : Kernel Y Z) : Measure (X × Z) :=
  (θ ⊗ₘ Q.prodMkLeft X).map (fun p : (X × Y) × Z ↦ (p.1.1, p.2))

/-- `composeWithKernel θ Q` is a coupling of `μ` and `Q ∘ₘ ν` whenever `θ` couples `μ` and `ν`. -/
theorem isCoupling_composeWithKernel {θ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] (hθ : TauCeti.IsCoupling θ μ ν) (Q : Kernel Y Z) [IsMarkovKernel Q] :
    TauCeti.IsCoupling (composeWithKernel θ Q) μ (Q ∘ₘ ν) := by
  have : IsFiniteMeasure θ := hθ.isFiniteMeasure
  have hmeas_proj : Measurable (fun p : (X × Y) × Z ↦ (p.1.1, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  constructor
  · rw [Measure.fst, composeWithKernel, Measure.map_map measurable_fst hmeas_proj]
    have hcomp : Prod.fst ∘ (fun p : (X × Y) × Z ↦ (p.1.1, p.2)) = Prod.fst ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_fst]
    change (θ ⊗ₘ Q.prodMkLeft X).fst.fst = μ
    rw [Measure.fst_compProd, hθ.fst_eq]
  · rw [Measure.snd, composeWithKernel, Measure.map_map measurable_snd hmeas_proj]
    have hcomp : Prod.snd ∘ (fun p : (X × Y) × Z ↦ (p.1.1, p.2)) = Prod.snd := rfl
    rw [hcomp]
    change (θ ⊗ₘ Q.prodMkLeft X).snd = Q ∘ₘ ν
    rw [Measure.snd_compProd, ← hθ.snd_eq]
    ext C hC
    rw [Measure.bind_apply hC (Q.prodMkLeft X).aemeasurable, Measure.bind_apply hC Q.aemeasurable,
      Measure.snd, lintegral_map (Kernel.measurable_coe Q hC) measurable_snd]
    rfl

/-- `composeWithKernel θ Q` agrees with `compRect θ (ν ⊗ₘ Q) ν` on all measurable rectangles
(establishing unique measure extension whenever the second coupling admits a disintegration). -/
theorem composeWithKernel_apply_prod {θ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hθ : TauCeti.IsCoupling θ μ ν)
    (Q : Kernel Y Z) [IsMarkovKernel Q]
    {A : Set X} (hA : MeasurableSet A) {C : Set Z} (hC : MeasurableSet C) :
    composeWithKernel θ Q (A ×ˢ C) = compRect θ (ν ⊗ₘ Q) ν A C := by
  have : IsFiniteMeasure θ := hθ.isFiniteMeasure
  have : IsFiniteMeasure (leftSlice θ A) := isFiniteMeasure_leftSlice hθ A
  have : IsFiniteMeasure (rightSlice (ν ⊗ₘ Q) C) :=
    isFiniteMeasure_rightSlice (isCoupling_compProd ν Q) C
  have hmeas_proj : Measurable (fun p : (X × Y) × Z ↦ (p.1.1, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hpre : (fun p : (X × Y) × Z ↦ (p.1.1, p.2)) ⁻¹' (A ×ˢ C) = (A ×ˢ Set.univ) ×ˢ C := by
    ext ⟨⟨x, y⟩, z⟩; simp
  have hright_wd : rightSlice (ν ⊗ₘ Q) C = ν.withDensity (fun y ↦ Q y C) := by
    ext B hB
    rw [rightSlice_apply _ hB, Measure.compProd_apply_prod hB hC, withDensity_apply _ hB]
  have hrn_Q : (rightSlice (ν ⊗ₘ Q) C).rnDeriv ν =ᵐ[ν] fun y ↦ Q y C := by
    rw [hright_wd]
    exact Measure.rnDeriv_withDensity ν (Kernel.measurable_coe Q hC)
  have hac : leftSlice θ A ≪ ν := Measure.absolutelyContinuous_of_le (leftSlice_le hθ A)
  calc
    composeWithKernel θ Q (A ×ˢ C)
      = (θ ⊗ₘ Q.prodMkLeft X) ((A ×ˢ Set.univ) ×ˢ C) := by
        rw [composeWithKernel, Measure.map_apply hmeas_proj (hA.prod hC), hpre]
    _ = ∫⁻ xy in A ×ˢ Set.univ, Q xy.2 C ∂θ := by
        rw [Measure.compProd_apply_prod (hA.prod MeasurableSet.univ) hC]
        rfl
    _ = ∫⁻ y, Q y C ∂(leftSlice θ A) := by
        rw [leftSlice, Measure.snd, lintegral_map (Kernel.measurable_coe Q hC) measurable_snd]
    _ = ∫⁻ y, (leftSlice θ A).rnDeriv ν y * Q y C ∂ν :=
        (lintegral_rnDeriv_mul hac (Kernel.measurable_coe Q hC).aemeasurable).symm
    _ = compRect θ (ν ⊗ₘ Q) ν A C := by
        unfold compRect
        refine lintegral_congr_ae ?_
        filter_upwards [hrn_Q] with y hy
        rw [hy]

/-- Unconditional composition of kernel-induced couplings: `composeWithKernel (μ ⊗ₘ P) Q` equals
`μ ⊗ₘ (Q ∘ₖ P)` for arbitrary measurable spaces. -/
theorem composeWithKernel_compProd (μ : Measure X) [IsProbabilityMeasure μ]
    (P : Kernel X Y) [IsMarkovKernel P] (Q : Kernel Y Z) [IsMarkovKernel Q] :
    composeWithKernel (μ ⊗ₘ P) Q = μ ⊗ₘ (Q ∘ₖ P) := by
  have hθ := isCoupling_compProd μ P
  have : IsProbabilityMeasure (composeWithKernel (μ ⊗ₘ P) Q) :=
    (isCoupling_composeWithKernel hθ Q).isProbabilityMeasure
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, C, hC, rfl⟩
    have hmeas_proj : Measurable (fun p : (X × Y) × Z ↦ (p.1.1, p.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hpre : (fun p : (X × Y) × Z ↦ (p.1.1, p.2)) ⁻¹' (A ×ˢ C) = (A ×ˢ Set.univ) ×ˢ C := by
      ext ⟨⟨x, y⟩, z⟩; simp
    calc
      composeWithKernel (μ ⊗ₘ P) Q (A ×ˢ C)
        = ((μ ⊗ₘ P) ⊗ₘ Q.prodMkLeft X) ((A ×ˢ Set.univ) ×ˢ C) := by
          rw [composeWithKernel, Measure.map_apply hmeas_proj (hA.prod hC), hpre]
      _ = ∫⁻ xy in A ×ˢ Set.univ, Q xy.2 C ∂(μ ⊗ₘ P) := by
          rw [Measure.compProd_apply_prod (hA.prod MeasurableSet.univ) hC]
          rfl
      _ = ∫⁻ x in A, ∫⁻ y in Set.univ, Q y C ∂(P x) ∂μ :=
          Measure.setLIntegral_compProd ((Kernel.measurable_coe Q hC).comp measurable_snd)
            hA MeasurableSet.univ
      _ = ∫⁻ x in A, (Q ∘ₖ P) x C ∂μ := by
          refine setLIntegral_congr_fun hA fun x _ ↦ ?_
          rw [setLIntegral_univ, Kernel.comp_apply' Q P x hC]
      _ = (μ ⊗ₘ (Q ∘ₖ P)) (A ×ˢ C) := (Measure.compProd_apply_prod hA hC).symm
  · rw [measure_univ, measure_univ]

/-- Unconditional kernel-composition identity of Theorem 3 (`thm:embed`, lines 739–766 of
`arXiv:2309.06913`): for arbitrary probability spaces and Markov kernels `P : Kernel X Y`,
`Q : Kernel Y Z` with `ν = P ∘ₘ μ`, the rectangle composition `(J P ; J Q)(A ×ˢ C)` equals
`J(Q ∘ₖ P)(A ×ˢ C)`. -/
theorem compRect_compProd_eq (μ : Measure X) [IsProbabilityMeasure μ]
    (P : Kernel X Y) [IsMarkovKernel P] (Q : Kernel Y Z) [IsMarkovKernel Q]
    {A : Set X} (hA : MeasurableSet A) {C : Set Z} (hC : MeasurableSet C) :
    compRect (μ ⊗ₘ P) ((P ∘ₘ μ) ⊗ₘ Q) (P ∘ₘ μ) A C = (μ ⊗ₘ (Q ∘ₖ P)) (A ×ˢ C) := by
  rw [← composeWithKernel_apply_prod (isCoupling_compProd μ P) Q hA hC,
    composeWithKernel_compProd μ P Q]

/-- Identity-preservation laws of Theorem 3 (`thm:embed`, line 768 of `arXiv:2309.06913`) on
measurable rectangles for arbitrary probability spaces. -/
theorem compRect_id_left (μ : Measure X) [IsProbabilityMeasure μ]
    (P : Kernel X Y) [IsMarkovKernel P]
    {A : Set X} (hA : MeasurableSet A) {B : Set Y} (hB : MeasurableSet B) :
    compRect (μ ⊗ₘ Kernel.id) (μ ⊗ₘ P) μ A B = (μ ⊗ₘ P) (A ×ˢ B) := by
  have hid : Kernel.id ∘ₘ μ = μ := by
    ext s hs
    rw [Measure.bind_apply hs Kernel.id.aemeasurable]
    simp [Kernel.id_apply, hs]
  have h := compRect_compProd_eq μ Kernel.id P hA hB
  rwa [hid, Kernel.comp_id] at h

/-- Right identity-preservation law of Theorem 3 (`thm:embed`, line 768 of `arXiv:2309.06913`). -/
theorem compRect_id_right (μ : Measure X) [IsProbabilityMeasure μ]
    (P : Kernel X Y) [IsMarkovKernel P]
    {A : Set X} (hA : MeasurableSet A) {B : Set Y} (hB : MeasurableSet B) :
    compRect (μ ⊗ₘ P) ((P ∘ₘ μ) ⊗ₘ Kernel.id) (P ∘ₘ μ) A B = (μ ⊗ₘ P) (A ×ˢ B) := by
  have h := compRect_compProd_eq μ P Kernel.id hA hB
  rwa [Kernel.id_comp] at h

/-- Positive extension theorem under standard Borel hypothesis (matching the classical
disintegration setting of Section 1 and line 771 of `arXiv:2309.06913`): when `Z` is a nonempty
standard Borel space, `compRect θ η ν` extends uniquely to a joint probability measure (coupling)
on `X × Z`. -/
theorem existsUnique_measure_compRect_of_standardBorel [Nonempty Z] [StandardBorelSpace Z]
    {θ : Measure (X × Y)} {η : Measure (Y × Z)}
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hθ : TauCeti.IsCoupling θ μ ν) (hη : TauCeti.IsCoupling η ν ξ) :
    ∃! ζ : Measure (X × Z),
      (∀ (A : Set X) (C : Set Z), MeasurableSet A → MeasurableSet C →
        ζ (A ×ˢ C) = compRect θ η ν A C) ∧
      TauCeti.IsCoupling ζ μ ξ := by
  have : IsProbabilityMeasure η := hη.isProbabilityMeasure
  let Q : Kernel Y Z := η.condKernel
  have hη_eq : ν ⊗ₘ Q = η := by
    have hdis := η.disintegrate (ρCond := Q)
    rwa [hη.fst_eq] at hdis
  have hQ_comp : Q ∘ₘ ν = ξ := by
    rw [← Measure.snd_compProd ν Q, hη_eq, hη.snd_eq]
  let ζ : Measure (X × Z) := composeWithKernel θ Q
  have hζ_coup : TauCeti.IsCoupling ζ μ ξ := by
    rw [← hQ_comp]
    exact isCoupling_composeWithKernel hθ Q
  have hζ_rect : ∀ (A : Set X) (C : Set Z), MeasurableSet A → MeasurableSet C →
      ζ (A ×ˢ C) = compRect θ η ν A C := by
    intro A C hA hC
    rw [← hη_eq]
    exact composeWithKernel_apply_prod hθ Q hA hC
  refine ⟨ζ, ⟨hζ_rect, hζ_coup⟩, ?_⟩
  rintro ζ' ⟨hζ'_rect, hζ'_coup⟩
  have : IsProbabilityMeasure ζ := hζ_coup.isProbabilityMeasure
  have : IsProbabilityMeasure ζ' := hζ'_coup.isProbabilityMeasure
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, C, hC, rfl⟩
    rw [hζ'_rect A C hA hC, hζ_rect A C hA hC]
  · rw [measure_univ, measure_univ]

end KernelAgreementAndStandardBorel

section StandardBorelCategory

universe u

/-- A nonempty standard Borel probability space, forming the objects of `KrnStdBorel` and
`JDistStdBorel` (Dahlqvist et al. and Section 6, line 771 of `arXiv:2309.06913`). -/
structure StdBorelProbSpace where
  /-- Underlying probability space. -/
  toProbSpace : ProbSpace.{u}
  /-- The underlying carrier is nonempty. -/
  nonempty : Nonempty toProbSpace.carrier
  /-- The measurable space is standard Borel. -/
  stdBorel : @StandardBorelSpace toProbSpace.carrier toProbSpace.meas

attribute [instance] StdBorelProbSpace.nonempty StdBorelProbSpace.stdBorel

/-- Type synonym for `StdBorelProbSpace` carrying the `Krn` category structure (morphisms are
`≡_μ`-equivalence classes of measure-preserving Markov kernels). -/
structure KrnStdBorel where
  /-- Underlying standard Borel probability space. -/
  obj : StdBorelProbSpace.{u}

/-- Type synonym for `StdBorelProbSpace` carrying the `JDist` category structure (morphisms are
couplings). -/
structure JDistStdBorel where
  /-- Underlying standard Borel probability space. -/
  obj : StdBorelProbSpace.{u}

/-- Morphisms in `JDistStdBorel`: couplings `θ` of `X.measure` and `Y.measure`. -/
@[ext]
structure JDistHom (X Y : JDistStdBorel.{u}) where
  /-- The joint probability measure on `X × Y`. -/
  measure : Measure (X.obj.toProbSpace.carrier × Y.obj.toProbSpace.carrier)
  /-- Marginals match `X.measure` and `Y.measure`. -/
  isCoupling : TauCeti.IsCoupling measure X.obj.toProbSpace.measure Y.obj.toProbSpace.measure

namespace JDistHom

/-- Identity coupling `μ.diagonalCoupling = μ ⊗ₘ Kernel.id` (Section 6, line 611 of
`arXiv:2309.06913`). -/
noncomputable def id (X : JDistStdBorel.{u}) : JDistHom X X where
  measure := X.obj.toProbSpace.measure.diagonalCoupling
  isCoupling := Measure.isCoupling_diagonalCoupling X.obj.toProbSpace.measure

/-- Composition of couplings in `JDistStdBorel`, defined as the unique measure extension of
`compRect θ η ν` on measurable rectangles. -/
noncomputable def comp {X Y Z : JDistStdBorel.{u}} (θ : JDistHom X Y) (η : JDistHom Y Z) :
    JDistHom X Z where
  measure :=
    (existsUnique_measure_compRect_of_standardBorel θ.isCoupling η.isCoupling).choose
  isCoupling :=
    (existsUnique_measure_compRect_of_standardBorel θ.isCoupling η.isCoupling).choose_spec.1.2

/-- On measurable rectangles, `(comp θ η).measure` evaluates to `compRect`. -/
theorem comp_apply_prod {X Y Z : JDistStdBorel.{u}} (θ : JDistHom X Y) (η : JDistHom Y Z)
    {A : Set X.obj.toProbSpace.carrier} (hA : MeasurableSet A)
    {C : Set Z.obj.toProbSpace.carrier} (hC : MeasurableSet C) :
    (comp θ η).measure (A ×ˢ C) =
      compRect θ.measure η.measure Y.obj.toProbSpace.measure A C :=
  (existsUnique_measure_compRect_of_standardBorel θ.isCoupling η.isCoupling).choose_spec.1.1
    A C hA hC

/-- Characterization of `comp θ η` via disintegration `composeWithKernel`. -/
theorem comp_eq_composeWithKernel {X Y Z : JDistStdBorel.{u}}
    (θ : JDistHom X Y) (η : JDistHom Y Z) :
    have : IsProbabilityMeasure η.measure := η.isCoupling.isProbabilityMeasure
    (comp θ η).measure = composeWithKernel θ.measure η.measure.condKernel := by
  have : IsProbabilityMeasure η.measure := η.isCoupling.isProbabilityMeasure
  let Q := η.measure.condKernel
  have hη_eq : Y.obj.toProbSpace.measure ⊗ₘ Q = η.measure := by
    have hdis := η.measure.disintegrate (ρCond := Q)
    rwa [η.isCoupling.fst_eq] at hdis
  have hQ_comp : Q ∘ₘ Y.obj.toProbSpace.measure = Z.obj.toProbSpace.measure := by
    rw [← Measure.snd_compProd _ Q, hη_eq, η.isCoupling.snd_eq]
  have huniq :=
    (existsUnique_measure_compRect_of_standardBorel θ.isCoupling η.isCoupling).choose_spec.2
      (composeWithKernel θ.measure Q)
  refine (huniq ⟨fun A C hA hC ↦ ?_, ?_⟩).symm
  · rw [← hη_eq]
    exact composeWithKernel_apply_prod θ.isCoupling Q hA hC
  · rw [← hQ_comp]
    exact isCoupling_composeWithKernel θ.isCoupling Q

/-- Dagger transpose involution `θ† = θ.map Prod.swap` (Section 6, lines 616–617 of
`arXiv:2309.06913`). -/
noncomputable def swap {X Y : JDistStdBorel.{u}} (θ : JDistHom X Y) : JDistHom Y X where
  measure := θ.measure.map Prod.swap
  isCoupling := θ.isCoupling.swap

/-- The dagger transpose is an involution: `(θ†)† = θ`. -/
@[simp]
theorem swap_swap {X Y : JDistStdBorel.{u}} (θ : JDistHom X Y) : θ.swap.swap = θ := by
  ext1
  change (θ.measure.map Prod.swap).map Prod.swap = θ.measure
  rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]

/-- The dagger transpose fixes identity morphisms: `(id X)† = id X`. -/
@[simp]
theorem swap_id (X : JDistStdBorel.{u}) : (id X).swap = id X := by
  ext1
  have : IsProbabilityMeasure (id X).measure := (id X).isCoupling.isProbabilityMeasure
  have : IsProbabilityMeasure (id X).swap.measure := (id X).swap.isCoupling.isProbabilityMeasure
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    change (X.obj.toProbSpace.measure.diagonalCoupling.map Prod.swap) (A ×ˢ B) =
      X.obj.toProbSpace.measure.diagonalCoupling (A ×ˢ B)
    rw [Measure.map_apply measurable_swap (hA.prod hB), swap_preimage_prod,
      Measure.diagonalCoupling_apply _ (hB.prod hA), Measure.diagonalCoupling_apply _ (hA.prod hB)]
    congr 1
    ext x
    simp [and_comm]
  · rw [measure_univ, measure_univ]

/-- The dagger transpose reverses composition: `(θ ; η)† = η† ; θ†`. -/
theorem swap_comp {X Y Z : JDistStdBorel.{u}} (θ : JDistHom X Y) (η : JDistHom Y Z) :
    (comp θ η).swap = comp η.swap θ.swap := by
  ext1
  have : IsProbabilityMeasure (comp θ η).swap.measure :=
    (comp θ η).swap.isCoupling.isProbabilityMeasure
  have : IsProbabilityMeasure (comp η.swap θ.swap).measure :=
    (comp η.swap θ.swap).isCoupling.isProbabilityMeasure
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨C, hC, A, hA, rfl⟩
    change ((comp θ η).measure.map Prod.swap) (C ×ˢ A) = (comp η.swap θ.swap).measure (C ×ˢ A)
    rw [Measure.map_apply measurable_swap (hC.prod hA), swap_preimage_prod,
      comp_apply_prod θ η hA hC, comp_apply_prod η.swap θ.swap hC hA]
    exact (compRect_swap θ.measure η.measure Y.obj.toProbSpace.measure hA hC).symm
  · rw [measure_univ, measure_univ]

private lemma diagonalCoupling_eq_compProd_id (X : ProbSpace.{u}) :
    X.measure.diagonalCoupling = X.measure ⊗ₘ Kernel.id := by
  have : IsProbabilityMeasure X.measure.diagonalCoupling := inferInstance
  have hdiag : Measurable (Function.diag : X.carrier → X.carrier × X.carrier) :=
    measurable_id.prodMk measurable_id
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [Measure.diagonalCoupling_apply _ (hA.prod hB), Measure.compProd_id,
      Measure.map_apply hdiag (hA.prod hB)]
    rfl
  · rw [measure_univ, measure_univ]

/-- Standard Borel couplings form a category `JDistStdBorel` (Section 6, line 771 of
`arXiv:2309.06913`). -/
noncomputable instance instCategoryJDistStdBorel :
    CategoryTheory.Category.{u, u + 1} JDistStdBorel.{u} where
  Hom := JDistHom
  id := JDistHom.id
  comp := JDistHom.comp
  id_comp {X Y} θ := by
    ext1
    have : IsProbabilityMeasure θ.measure := θ.isCoupling.isProbabilityMeasure
    let P := θ.measure.condKernel
    have hθ_eq : X.obj.toProbSpace.measure ⊗ₘ P = θ.measure := by
      have hdis := θ.measure.disintegrate (ρCond := P)
      rwa [θ.isCoupling.fst_eq] at hdis
    have hid_eq : (id X).measure = X.obj.toProbSpace.measure ⊗ₘ Kernel.id :=
      diagonalCoupling_eq_compProd_id X.obj.toProbSpace
    rw [comp_eq_composeWithKernel, hid_eq, composeWithKernel_compProd, Kernel.comp_id, hθ_eq]
  comp_id {X Y} θ := by
    have h := congrArg swap (swap_comp θ (id Y))
    rw [swap_swap, swap_id] at h
    rw [h]
    have hleft : comp (id Y) θ.swap = θ.swap := by
      ext1
      have : IsProbabilityMeasure θ.swap.measure := θ.swap.isCoupling.isProbabilityMeasure
      let P := θ.swap.measure.condKernel
      have hθs_eq : Y.obj.toProbSpace.measure ⊗ₘ P = θ.swap.measure := by
        have hdis := θ.swap.measure.disintegrate (ρCond := P)
        rwa [θ.swap.isCoupling.fst_eq] at hdis
      have hid_eq : (id Y).measure = Y.obj.toProbSpace.measure ⊗ₘ Kernel.id :=
        diagonalCoupling_eq_compProd_id Y.obj.toProbSpace
      rw [comp_eq_composeWithKernel, hid_eq, composeWithKernel_compProd, Kernel.comp_id, hθs_eq]
    rw [hleft, swap_swap]
  assoc {W X Y Z} θ η ζ := by
    ext1
    have : IsProbabilityMeasure θ.measure := θ.isCoupling.isProbabilityMeasure
    have : IsProbabilityMeasure η.measure := η.isCoupling.isProbabilityMeasure
    have : IsProbabilityMeasure ζ.measure := ζ.isCoupling.isProbabilityMeasure
    let P := θ.measure.condKernel
    let Q := η.measure.condKernel
    let R := ζ.measure.condKernel
    have hθ_eq : W.obj.toProbSpace.measure ⊗ₘ P = θ.measure := by
      have hdis := θ.measure.disintegrate (ρCond := P)
      rwa [θ.isCoupling.fst_eq] at hdis
    have hη_eq : X.obj.toProbSpace.measure ⊗ₘ Q = η.measure := by
      have hdis := η.measure.disintegrate (ρCond := Q)
      rwa [η.isCoupling.fst_eq] at hdis
    have hζ_eq : Y.obj.toProbSpace.measure ⊗ₘ R = ζ.measure := by
      have hdis := ζ.measure.disintegrate (ρCond := R)
      rwa [ζ.isCoupling.fst_eq] at hdis
    have h1 : (comp (comp θ η) ζ).measure = W.obj.toProbSpace.measure ⊗ₘ (R ∘ₖ (Q ∘ₖ P)) := by
      rw [comp_eq_composeWithKernel, comp_eq_composeWithKernel, ← hθ_eq,
        composeWithKernel_compProd, composeWithKernel_compProd]
    have h2 : (comp θ (comp η ζ)).measure = W.obj.toProbSpace.measure ⊗ₘ ((R ∘ₖ Q) ∘ₖ P) := by
      have hηζ : (comp η ζ).measure = X.obj.toProbSpace.measure ⊗ₘ (R ∘ₖ Q) := by
        rw [comp_eq_composeWithKernel, ← hη_eq, composeWithKernel_compProd]
      have : IsProbabilityMeasure (comp θ (comp η ζ)).measure :=
        (comp θ (comp η ζ)).isCoupling.isProbabilityMeasure
      refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
      · rintro _ ⟨A, hA, D, hD, rfl⟩
        rw [comp_apply_prod θ (comp η ζ) hA hD, ← hθ_eq, hηζ]
        have hP_comp : P ∘ₘ W.obj.toProbSpace.measure = X.obj.toProbSpace.measure := by
          rw [← Measure.snd_compProd _ P, hθ_eq, θ.isCoupling.snd_eq]
        rw [← hP_comp]
        exact compRect_compProd_eq W.obj.toProbSpace.measure P (R ∘ₖ Q) hA hD
      · rw [measure_univ, measure_univ]
    rw [h1, h2, Kernel.comp_assoc]

end JDistHom

/-- Full subcategory `KrnStdBorel` of `Krn` on nonempty standard Borel probability spaces. -/
noncomputable instance instCategoryKrnStdBorel :
    CategoryTheory.Category.{u, u + 1} KrnStdBorel.{u} where
  Hom X Y := KrnHom X.obj.toProbSpace Y.obj.toProbSpace
  id X := KrnHom.id X.obj.toProbSpace
  comp f g := KrnHom.comp f g
  id_comp {X Y} f :=
    CategoryTheory.Category.id_comp (obj := ProbSpace.{u}) (X := X.obj.toProbSpace)
      (Y := Y.obj.toProbSpace) f
  comp_id {X Y} f :=
    CategoryTheory.Category.comp_id (obj := ProbSpace.{u}) (X := X.obj.toProbSpace)
      (Y := Y.obj.toProbSpace) f
  assoc {W X Y Z} f g h :=
    CategoryTheory.Category.assoc (obj := ProbSpace.{u}) (W := W.obj.toProbSpace)
      (X := X.obj.toProbSpace) (Y := Y.obj.toProbSpace) (Z := Z.obj.toProbSpace) f g h

/-- The embedding functor `JStdBorel : KrnStdBorel ⥤ JDistStdBorel` on standard Borel probability
spaces (Section 6, line 771 of `arXiv:2309.06913`). -/
@[expose]
noncomputable def JStdBorel : CategoryTheory.Functor KrnStdBorel.{u} JDistStdBorel.{u} where
  obj X := ⟨X.obj⟩
  map f := ⟨KrnHom.toJoint f, KrnHom.isCoupling_toJoint f⟩
  map_id X := by
    refine JDistHom.ext ?_
    change (KrnHom.id X.obj.toProbSpace).toJoint = X.obj.toProbSpace.measure.diagonalCoupling
    rw [KrnHom.toJoint_id]
    exact (JDistHom.diagonalCoupling_eq_compProd_id X.obj.toProbSpace).symm
  map_comp {X Y Z} f g := by
    refine JDistHom.ext ?_
    change (KrnHom.comp f g).toJoint =
      (JDistHom.comp (X := ⟨X.obj⟩) (Y := ⟨Y.obj⟩) (Z := ⟨Z.obj⟩)
        ⟨KrnHom.toJoint f, KrnHom.isCoupling_toJoint f⟩
        ⟨KrnHom.toJoint g, KrnHom.isCoupling_toJoint g⟩).measure
    refine KrnHom.induction_on₂
      (p := fun f g ↦ (KrnHom.comp f g).toJoint =
        (JDistHom.comp (X := ⟨X.obj⟩) (Y := ⟨Y.obj⟩) (Z := ⟨Z.obj⟩)
          ⟨KrnHom.toJoint f, KrnHom.isCoupling_toJoint f⟩
          ⟨KrnHom.toJoint g, KrnHom.isCoupling_toJoint g⟩).measure) f g fun P Q ↦ ?_
    rw [KrnHom.toJoint_comp_mk]
    have : IsProbabilityMeasure (JDistHom.comp (X := ⟨X.obj⟩) (Y := ⟨Y.obj⟩) (Z := ⟨Z.obj⟩)
        ⟨(KrnHom.mk P).toJoint, (KrnHom.mk P).isCoupling_toJoint⟩
        ⟨(KrnHom.mk Q).toJoint, (KrnHom.mk Q).isCoupling_toJoint⟩).measure :=
      (JDistHom.comp _ _).isCoupling.isProbabilityMeasure
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, hA, C, hC, rfl⟩
      rw [JDistHom.comp_apply_prod _ _ hA hC]
      dsimp only
      rw [KrnHom.toJoint_mk, KrnHom.toJoint_mk, ← P.comp_eq]
      exact (compRect_compProd_eq X.obj.toProbSpace.measure P.kernel Q.kernel hA hC).symm
    · rw [measure_univ, measure_univ]

/-- `JStdBorel` is faithful (Lemma 1 `(i) ↔ (iv)`). -/
instance instFaithfulJStdBorel : CategoryTheory.Functor.Faithful (JStdBorel.{u}) where
  map_injective h := KrnHom.toJoint_injective (congrArg JDistHom.measure h)

/-- `JStdBorel` is full on standard Borel probability spaces (Section 6, line 771 of
`arXiv:2309.06913`), via Mathlib's disintegration `Measure.condKernel`. -/
instance instFullJStdBorel : CategoryTheory.Functor.Full (JStdBorel.{u}) where
  map_surjective {X Y} θ := by
    let θ' : JDistHom ⟨X.obj⟩ ⟨Y.obj⟩ := θ
    have : IsProbabilityMeasure θ'.measure := θ'.isCoupling.isProbabilityMeasure
    let P : Kernel X.obj.toProbSpace.carrier Y.obj.toProbSpace.carrier := θ'.measure.condKernel
    have : IsMarkovKernel P := Measure.instIsMarkovKernelCondKernel θ'.measure
    have hdis : X.obj.toProbSpace.measure ⊗ₘ P = θ'.measure := by
      have h := θ'.measure.disintegrate (ρCond := P)
      rwa [θ'.isCoupling.fst_eq] at h
    have hcomp : P ∘ₘ X.obj.toProbSpace.measure = Y.obj.toProbSpace.measure := by
      rw [← Measure.snd_compProd _ P, hdis, θ'.isCoupling.snd_eq]
    refine ⟨KrnHom.mk ⟨P, inferInstance, hcomp⟩, ?_⟩
    refine JDistHom.ext ?_
    change (KrnHom.mk ⟨P, inferInstance, hcomp⟩).toJoint = θ'.measure
    rw [KrnHom.toJoint_mk]
    exact hdis

end StandardBorelCategory

end Papers.arxiv_2309_06913
