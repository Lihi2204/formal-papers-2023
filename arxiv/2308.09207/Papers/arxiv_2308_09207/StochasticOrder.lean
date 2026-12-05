module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Uniform Stochastic Order Calculus

Uniform-in-distribution stochastic order predicates (`o_𝒫`, `O_𝒫`, rate variants, and extended
`[0, ∞]` versions) over law families `P : κ → Measure Ω`, `ENNReal` ↔ `ℝ` bridges,
high-probability event bridges, complete algebraic/order/rate calculus, and finite-dimensional
coordinatewise/operator-norm equivalences from Harvey Klyne and Rajen D. Shah,
*Average partial effect estimation using double machine learning*
(`main_aos.tex`).

## Main declarations

- **Uniform stochastic order predicates & `[0, ∞]` variants**:
  - `IsLittleOUniform`, `isLittleOUniform_def`, `isLittleOUniform_iff`,
    `isLittleOUniform_iff_tendsto_iSup`, `isLittleOUniform_iff_le`.
  - `IsBigOUniform`, `isBigOUniform_def`, `isBigOUniform_iff`, `isBigOUniform_iff_le`.
  - `IsLittleORateUniform`, `isLittleORateUniform_def`, `isLittleORateUniform_iff`.
  - `IsBigORateUniform`, `isBigORateUniform_def`, `isBigORateUniform_iff`.
  - `IsLittleOUniformENNReal`, `IsBigOUniformENNReal`, `IsLittleORateUniformENNReal`,
    `IsBigORateUniformENNReal`, `ENNReal` ↔ `ℝ` bridges, and high-probability event bridges
    (`isLittleOUniform_of_event_bound`, `isBigOUniform_of_event_bound`,
    `isBigORateUniform_of_event_bound`, `isLittleORateUniform_of_event_bound`).
  - Complete calculus (`add`, `sub`, `neg`, `mul`, `const_mul`, `smul`, `sum`, `max`, `sq`,
    `sqrt`, `rpow`, `mono_norm`, product and rate algebra, and coordinatewise ↔ operator-norm
    equivalences on `EuclideanSpace ℝ ι` and `Matrix ι ι ℝ`).
- **`[Nontrivial]` non-vacuity witnesses**:
  - `exists_isLittleOUniform_and_isBigOUniform_witness`.

## Source correspondence

- `main_aos.tex`:
  - Section 2.1 (`\label{sec:notation}`, lines 283–287): `IsLittleOUniform`, `IsBigOUniform`,
    `IsLittleORateUniform`, `IsBigORateUniform`, calculus and norm equivalences.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter Finset MeasureTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal NNReal Topology

/-! ### 1. Definitions and Basic Equivalences -/

section UniformStochasticOrderDefs

variable {κ Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]

/-- Uniform convergence in probability to `0` (`W_{p,n} = o_𝒫(1)`) over `P : κ → Measure Ω`. -/
def IsLittleOUniform (P : κ → Measure Ω) (W : κ → ℕ → Ω → E) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
    (P p).real {ω | ε < ‖W p n ω‖} < δ

/-- Definitional unfolding of `ProbabilityTheory.IsLittleOUniform`. -/
theorem isLittleOUniform_def (P : κ → Measure Ω) (W : κ → ℕ → Ω → E) :
    IsLittleOUniform P W =
      (∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
        (P p).real {ω | ε < ‖W p n ω‖} < δ) := by rfl

@[simp, grind =]
theorem isLittleOUniform_iff (P : κ → Measure Ω) (W : κ → ℕ → Ω → E) :
    IsLittleOUniform P W ↔
      ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
        (P p).real {ω | ε < ‖W p n ω‖} < δ := by rfl

/-- Uniform boundedness in probability (`W_{p,n} = O_𝒫(1)`) over `P : κ → Measure Ω`. -/
def IsBigOUniform (P : κ → Measure Ω) (W : κ → ℕ → Ω → E) : Prop :=
  ∀ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
    (P p).real {ω | M < ‖W p n ω‖} < ε

/-- Definitional unfolding of `ProbabilityTheory.IsBigOUniform`. -/
theorem isBigOUniform_def (P : κ → Measure Ω) (W : κ → ℕ → Ω → E) :
    IsBigOUniform P W =
      (∀ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
        (P p).real {ω | M < ‖W p n ω‖} < ε) := by rfl

@[simp, grind =]
theorem isBigOUniform_iff (P : κ → Measure Ω) (W : κ → ℕ → Ω → E) :
    IsBigOUniform P W ↔
      ∀ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
        (P p).real {ω | M < ‖W p n ω‖} < ε := by rfl

/-- Relative uniform little-o rate (`W_{p,n} = o_𝒫(V_{p,n})`): `W = V * R` with `R = o_𝒫(1)`. -/
def IsLittleORateUniform (P : κ → Measure Ω) (W V : κ → ℕ → Ω → ℝ) : Prop :=
  ∃ R : κ → ℕ → Ω → ℝ, (∀ p n ω, W p n ω = V p n ω * R p n ω) ∧ IsLittleOUniform P R

/-- Definitional unfolding of `ProbabilityTheory.IsLittleORateUniform`. -/
theorem isLittleORateUniform_def (P : κ → Measure Ω) (W V : κ → ℕ → Ω → ℝ) :
    IsLittleORateUniform P W V =
      (∃ R : κ → ℕ → Ω → ℝ, (∀ p n ω, W p n ω = V p n ω * R p n ω) ∧ IsLittleOUniform P R) := by
  rfl

@[simp, grind =]
theorem isLittleORateUniform_iff (P : κ → Measure Ω) (W V : κ → ℕ → Ω → ℝ) :
    IsLittleORateUniform P W V ↔
      ∃ R : κ → ℕ → Ω → ℝ, (∀ p n ω, W p n ω = V p n ω * R p n ω) ∧ IsLittleOUniform P R := by
  rfl

/-- Relative uniform big-O rate (`W_{p,n} = O_𝒫(V_{p,n})`): `W = V * R` with `R = O_𝒫(1)`. -/
def IsBigORateUniform (P : κ → Measure Ω) (W V : κ → ℕ → Ω → ℝ) : Prop :=
  ∃ R : κ → ℕ → Ω → ℝ, (∀ p n ω, W p n ω = V p n ω * R p n ω) ∧ IsBigOUniform P R

/-- Definitional unfolding of `ProbabilityTheory.IsBigORateUniform`. -/
theorem isBigORateUniform_def (P : κ → Measure Ω) (W V : κ → ℕ → Ω → ℝ) :
    IsBigORateUniform P W V =
      (∃ R : κ → ℕ → Ω → ℝ, (∀ p n ω, W p n ω = V p n ω * R p n ω) ∧ IsBigOUniform P R) := by
  rfl

@[simp, grind =]
theorem isBigORateUniform_iff (P : κ → Measure Ω) (W V : κ → ℕ → Ω → ℝ) :
    IsBigORateUniform P W V ↔
      ∃ R : κ → ℕ → Ω → ℝ, (∀ p n ω, W p n ω = V p n ω * R p n ω) ∧ IsBigOUniform P R := by
  rfl

/-- Extended `[0, ∞]`-valued uniform convergence in probability to `0`. -/
def IsLittleOUniformENNReal (P : κ → Measure Ω) (W : κ → ℕ → Ω → ℝ≥0∞) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
    (P p).real {ω | ENNReal.ofReal ε < W p n ω} < δ

/-- Definitional unfolding of `ProbabilityTheory.IsLittleOUniformENNReal`. -/
theorem isLittleOUniformENNReal_def (P : κ → Measure Ω) (W : κ → ℕ → Ω → ℝ≥0∞) :
    IsLittleOUniformENNReal P W =
      (∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
        (P p).real {ω | ENNReal.ofReal ε < W p n ω} < δ) := by rfl

@[simp, grind =]
theorem isLittleOUniformENNReal_iff (P : κ → Measure Ω) (W : κ → ℕ → Ω → ℝ≥0∞) :
    IsLittleOUniformENNReal P W ↔
      ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
        (P p).real {ω | ENNReal.ofReal ε < W p n ω} < δ := by rfl

/-- Extended `[0, ∞]`-valued uniform boundedness in probability. -/
def IsBigOUniformENNReal (P : κ → Measure Ω) (W : κ → ℕ → Ω → ℝ≥0∞) : Prop :=
  ∀ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
    (P p).real {ω | ENNReal.ofReal M < W p n ω} < ε

/-- Definitional unfolding of `ProbabilityTheory.IsBigOUniformENNReal`. -/
theorem isBigOUniformENNReal_def (P : κ → Measure Ω) (W : κ → ℕ → Ω → ℝ≥0∞) :
    IsBigOUniformENNReal P W =
      (∀ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
        (P p).real {ω | ENNReal.ofReal M < W p n ω} < ε) := by rfl

@[simp, grind =]
theorem isBigOUniformENNReal_iff (P : κ → Measure Ω) (W : κ → ℕ → Ω → ℝ≥0∞) :
    IsBigOUniformENNReal P W ↔
      ∀ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
        (P p).real {ω | ENNReal.ofReal M < W p n ω} < ε := by rfl

/-- Extended `[0, ∞]`-valued relative uniform little-o rate. -/
def IsLittleORateUniformENNReal (P : κ → Measure Ω) (W V : κ → ℕ → Ω → ℝ≥0∞) : Prop :=
  ∃ R : κ → ℕ → Ω → ℝ≥0∞, (∀ p n ω, W p n ω = V p n ω * R p n ω) ∧ IsLittleOUniformENNReal P R

/-- Definitional unfolding of `ProbabilityTheory.IsLittleORateUniformENNReal`. -/
theorem isLittleORateUniformENNReal_def (P : κ → Measure Ω) (W V : κ → ℕ → Ω → ℝ≥0∞) :
    IsLittleORateUniformENNReal P W V =
      (∃ R : κ → ℕ → Ω → ℝ≥0∞,
        (∀ p n ω, W p n ω = V p n ω * R p n ω) ∧ IsLittleOUniformENNReal P R) := by rfl

@[simp, grind =]
theorem isLittleORateUniformENNReal_iff (P : κ → Measure Ω) (W V : κ → ℕ → Ω → ℝ≥0∞) :
    IsLittleORateUniformENNReal P W V ↔
      ∃ R : κ → ℕ → Ω → ℝ≥0∞,
        (∀ p n ω, W p n ω = V p n ω * R p n ω) ∧ IsLittleOUniformENNReal P R := by rfl

/-- Extended `[0, ∞]`-valued relative uniform big-O rate. -/
def IsBigORateUniformENNReal (P : κ → Measure Ω) (W V : κ → ℕ → Ω → ℝ≥0∞) : Prop :=
  ∃ R : κ → ℕ → Ω → ℝ≥0∞, (∀ p n ω, W p n ω = V p n ω * R p n ω) ∧ IsBigOUniformENNReal P R

/-- Definitional unfolding of `ProbabilityTheory.IsBigORateUniformENNReal`. -/
theorem isBigORateUniformENNReal_def (P : κ → Measure Ω) (W V : κ → ℕ → Ω → ℝ≥0∞) :
    IsBigORateUniformENNReal P W V =
      (∃ R : κ → ℕ → Ω → ℝ≥0∞,
        (∀ p n ω, W p n ω = V p n ω * R p n ω) ∧ IsBigOUniformENNReal P R) := by rfl

@[simp, grind =]
theorem isBigORateUniformENNReal_iff (P : κ → Measure Ω) (W V : κ → ℕ → Ω → ℝ≥0∞) :
    IsBigORateUniformENNReal P W V ↔
      ∃ R : κ → ℕ → Ω → ℝ≥0∞,
        (∀ p n ω, W p n ω = V p n ω * R p n ω) ∧ IsBigOUniformENNReal P R := by rfl

end UniformStochasticOrderDefs

/-! ### 2. `iSup` Characterization and `ENNReal` Bridges -/

section UniformStochasticOrderEquivAndENNReal

variable {κ Ω E : Type*} [MeasurableSpace Ω] {P : κ → Measure Ω}

private lemma measureReal_lt_of_subset_union {μ : Measure Ω} [IsFiniteMeasure μ]
    {A B C : Set Ω} {a b c : ℝ} (hsub : A ⊆ B ∪ C) (hB : μ.real B < a) (hC : μ.real C < b)
    (hab : a + b ≤ c) : μ.real A < c :=
  ((measureReal_mono hsub).trans (measureReal_union_le B C)).trans_lt (by linarith)

/-- On a nonempty family of probability measures, `IsLittleOUniform P W` is equivalent to
`⨆ p : κ, (P p).real {ω | ε < ‖W p n ω‖} → 0` for every `ε > 0`. -/
theorem isLittleOUniform_iff_tendsto_iSup [SeminormedAddCommGroup E]
    [Nonempty κ] [∀ p, IsProbabilityMeasure (P p)] (W : κ → ℕ → Ω → E) :
    IsLittleOUniform P W ↔
      ∀ ε > (0 : ℝ), Tendsto (fun n ↦ ⨆ p : κ, (P p).real {ω | ε < ‖W p n ω‖}) atTop (𝓝 0) := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε δ hδ ↦ ?_⟩
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨N, hN⟩ := h ε hε (δ / 2) (half_pos hδ)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hbdd : BddAbove (Set.range fun p : κ ↦ (P p).real {ω | ε < ‖W p n ω‖}) :=
      ⟨1, by rintro _ ⟨p, rfl⟩; exact measureReal_le_one⟩
    have hnn : 0 ≤ ⨆ p : κ, (P p).real {ω | ε < ‖W p n ω‖} :=
      le_ciSup_of_le hbdd (Classical.arbitrary κ) measureReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (ciSup_le fun p ↦ (hN n hn p).le).trans_lt (half_lt_self hδ)
  · obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (h ε hε)) δ hδ)
    refine ⟨N, fun n hn p ↦ ?_⟩
    have hbdd : BddAbove (Set.range fun q : κ ↦ (P q).real {ω | ε < ‖W q n ω‖}) :=
      ⟨1, by rintro _ ⟨q, rfl⟩; exact measureReal_le_one⟩
    have hle := le_ciSup hbdd p
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (measureReal_nonneg.trans hle)] at hdist
    exact hle.trans_lt hdist

/-- Equivalent non-strict tail formulation of `IsLittleOUniform` under finite measures. -/
theorem isLittleOUniform_iff_le [SeminormedAddCommGroup E] [∀ p, IsFiniteMeasure (P p)]
    (W : κ → ℕ → Ω → E) :
    IsLittleOUniform P W ↔
      ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
        (P p).real {ω | ε ≤ ‖W p n ω‖} ≤ δ := by
  constructor
  · intro h ε hε δ hδ
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε) δ hδ
    refine ⟨N, fun n hn p ↦ (measureReal_mono ?_).trans (hN n hn p).le⟩
    exact fun ω (hω : ε ≤ ‖W p n ω‖) ↦ (half_lt_self hε).trans_le hω
  · intro h ε hε δ hδ
    obtain ⟨N, hN⟩ := h ε hε (δ / 2) (half_pos hδ)
    refine ⟨N, fun n hn p ↦ (measureReal_mono ?_).trans_lt ((hN n hn p).trans_lt (half_lt_self hδ))⟩
    exact fun ω (hω : ε < ‖W p n ω‖) ↦ hω.le

/-- Equivalent non-strict tail formulation of `IsBigOUniform` under finite measures. -/
theorem isBigOUniform_iff_le [SeminormedAddCommGroup E] [∀ p, IsFiniteMeasure (P p)]
    (W : κ → ℕ → Ω → E) :
    IsBigOUniform P W ↔
      ∀ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
        (P p).real {ω | M ≤ ‖W p n ω‖} ≤ ε := by
  constructor
  · intro h ε hε
    obtain ⟨M, _, N, hN⟩ := h ε hε
    refine ⟨M + 1, by positivity, N, fun n hn p ↦ (measureReal_mono ?_).trans (hN n hn p).le⟩
    exact fun ω (hω : M + 1 ≤ ‖W p n ω‖) ↦ lt_of_lt_of_le (by linarith) hω
  · intro h ε hε
    obtain ⟨M, hM, N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨M, hM, N, fun n hn p ↦
      (measureReal_mono ?_).trans_lt ((hN n hn p).trans_lt (half_lt_self hε))⟩
    exact fun ω (hω : M < ‖W p n ω‖) ↦ hω.le

theorem isLittleOUniform_norm_iff [SeminormedAddCommGroup E] (W : κ → ℕ → Ω → E) :
    IsLittleOUniform P (fun p n ω ↦ ‖W p n ω‖) ↔ IsLittleOUniform P W := by
  simp only [isLittleOUniform_iff, norm_norm]

theorem isBigOUniform_norm_iff [SeminormedAddCommGroup E] (W : κ → ℕ → Ω → E) :
    IsBigOUniform P (fun p n ω ↦ ‖W p n ω‖) ↔ IsBigOUniform P W := by
  simp only [isBigOUniform_iff, norm_norm]

theorem isLittleOUniformENNReal_ofReal_norm_iff [SeminormedAddCommGroup E]
    (W : κ → ℕ → Ω → E) :
    IsLittleOUniformENNReal P (fun p n ω ↦ ENNReal.ofReal ‖W p n ω‖) ↔ IsLittleOUniform P W := by
  refine forall₂_congr fun ε hε ↦ forall₂_congr fun δ _ ↦ exists_congr fun N ↦ ?_
  simp only [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le]

theorem isBigOUniformENNReal_ofReal_norm_iff [SeminormedAddCommGroup E]
    (W : κ → ℕ → Ω → E) :
    IsBigOUniformENNReal P (fun p n ω ↦ ENNReal.ofReal ‖W p n ω‖) ↔ IsBigOUniform P W := by
  refine forall₂_congr fun ε _ ↦ exists_congr fun M ↦ and_congr_right fun hM ↦ ?_
  simp only [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM.le]

private lemma ofReal_lt_of_lt_toReal {x : ℝ≥0∞} {ε : ℝ} (hε : 0 < ε) (hx : ε < x.toReal) :
    ENNReal.ofReal ε < x := by
  have hne : x ≠ ⊤ := fun h ↦ by simp [h] at hx; linarith
  rw [← ENNReal.ofReal_toReal hne]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).mpr hx

/-- Converting an `ENNReal` uniform `o_𝒫(1)` sequence to `ℝ` via `ENNReal.toReal` preserves
`IsLittleOUniform`. -/
theorem IsLittleOUniformENNReal.toReal [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → ℝ≥0∞}
    (hW : IsLittleOUniformENNReal P W) :
    IsLittleOUniform P (fun p n ω ↦ (W p n ω).toReal) := by
  intro ε hε δ hδ
  obtain ⟨N, hN⟩ := hW ε hε δ hδ
  refine ⟨N, fun n hn p ↦ (measureReal_mono ?_).trans_lt (hN n hn p)⟩
  intro ω (hω : ε < ‖(W p n ω).toReal‖)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg] at hω
  exact ofReal_lt_of_lt_toReal hε hω

/-- Converting an `ENNReal` uniform `O_𝒫(1)` sequence to `ℝ` via `ENNReal.toReal` preserves
`IsBigOUniform`. -/
theorem IsBigOUniformENNReal.toReal [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → ℝ≥0∞}
    (hW : IsBigOUniformENNReal P W) :
    IsBigOUniform P (fun p n ω ↦ (W p n ω).toReal) := by
  intro ε hε
  obtain ⟨M, hM, N, hN⟩ := hW ε hε
  refine ⟨M, hM, N, fun n hn p ↦ (measureReal_mono ?_).trans_lt (hN n hn p)⟩
  intro ω (hω : M < ‖(W p n ω).toReal‖)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg] at hω
  exact ofReal_lt_of_lt_toReal hM hω

/-- An `ENNReal` uniform `O_𝒫(1)` sequence takes the value `⊤` with uniformly vanishing
probability. -/
theorem IsBigOUniformENNReal.eventually_measureReal_eq_top_lt [∀ p, IsFiniteMeasure (P p)]
    {W : κ → ℕ → Ω → ℝ≥0∞} (hW : IsBigOUniformENNReal P W) :
    ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ, (P p).real {ω | W p n ω = ⊤} < δ := by
  intro δ hδ
  obtain ⟨M, _, N, hN⟩ := hW δ hδ
  refine ⟨N, fun n hn p ↦ (measureReal_mono ?_).trans_lt (hN n hn p)⟩
  intro ω (hω : W p n ω = ⊤)
  change ENNReal.ofReal M < W p n ω
  rw [hω]; exact ENNReal.ofReal_lt_top

/-- Converse `ℝ → ℝ≥0∞` bridge for `IsLittleOUniformENNReal` under uniformly vanishing `{W = ⊤}`
probability. -/
theorem isLittleOUniformENNReal_of_toReal_of_eventually_lt_top [∀ p, IsFiniteMeasure (P p)]
    {W : κ → ℕ → Ω → ℝ≥0∞}
    (htop : ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ, (P p).real {ω | W p n ω = ⊤} < δ)
    (hreal : IsLittleOUniform P (fun p n ω ↦ (W p n ω).toReal)) :
    IsLittleOUniformENNReal P W := by
  intro ε hε δ hδ
  obtain ⟨N₁, hN₁⟩ := htop (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := hreal ε hε (δ / 2) (half_pos hδ)
  refine ⟨max N₁ N₂, fun n hn p ↦ measureReal_lt_of_subset_union (fun ω hω ↦ ?_)
    (hN₁ n (le_trans (le_max_left _ _) hn) p) (hN₂ n (le_trans (le_max_right _ _) hn) p)
    (by linarith)⟩
  by_cases htop_ω : W p n ω = ⊤
  · exact Or.inl htop_ω
  · refine Or.inr ?_
    change ε < ‖(W p n ω).toReal‖
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hε.le htop_ω).mp hω

/-- Converse `ℝ → ℝ≥0∞` bridge for `IsLittleOUniformENNReal` when `W p n < ⊤` almost surely. -/
theorem isLittleOUniformENNReal_of_toReal_of_ae_lt_top [∀ p, IsFiniteMeasure (P p)]
    {W : κ → ℕ → Ω → ℝ≥0∞} (htop : ∀ p n, ∀ᵐ ω ∂(P p), W p n ω < ⊤)
    (hreal : IsLittleOUniform P (fun p n ω ↦ (W p n ω).toReal)) :
    IsLittleOUniformENNReal P W := by
  refine isLittleOUniformENNReal_of_toReal_of_eventually_lt_top
    (fun δ hδ ↦ ⟨0, fun n _ p ↦ ?_⟩) hreal
  have hsub : {ω | W p n ω = ⊤} ⊆ {ω | ¬ W p n ω < ⊤} := fun _ h hlt ↦ hlt.ne h
  rw [Measure.real, measure_mono_null hsub (ae_iff.mp (htop p n)), ENNReal.toReal_zero]
  exact hδ

/-- Converse `ℝ → ℝ≥0∞` bridge for `IsBigOUniformENNReal` under uniformly vanishing `{W = ⊤}`
probability. -/
theorem isBigOUniformENNReal_of_toReal_of_eventually_lt_top [∀ p, IsFiniteMeasure (P p)]
    {W : κ → ℕ → Ω → ℝ≥0∞}
    (htop : ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ, (P p).real {ω | W p n ω = ⊤} < δ)
    (hreal : IsBigOUniform P (fun p n ω ↦ (W p n ω).toReal)) :
    IsBigOUniformENNReal P W := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := htop (ε / 2) (half_pos hε)
  obtain ⟨M, hM, N₂, hN₂⟩ := hreal (ε / 2) (half_pos hε)
  refine ⟨M, hM, max N₁ N₂, fun n hn p ↦ measureReal_lt_of_subset_union (fun ω hω ↦ ?_)
    (hN₁ n (le_trans (le_max_left _ _) hn) p) (hN₂ n (le_trans (le_max_right _ _) hn) p)
    (by linarith)⟩
  by_cases htop_ω : W p n ω = ⊤
  · exact Or.inl htop_ω
  · refine Or.inr ?_
    change M < ‖(W p n ω).toReal‖
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hM.le htop_ω).mp hω

/-- Monotonicity of `IsLittleOUniformENNReal` under pointwise inequality. -/
theorem IsLittleOUniformENNReal.mono [∀ p, IsFiniteMeasure (P p)] {W Z : κ → ℕ → Ω → ℝ≥0∞}
    (hZ : IsLittleOUniformENNReal P Z) (hle : ∀ p n ω, W p n ω ≤ Z p n ω) :
    IsLittleOUniformENNReal P W := by
  intro ε hε δ hδ
  obtain ⟨N, hN⟩ := hZ ε hε δ hδ
  exact ⟨N, fun n hn p ↦ (measureReal_mono fun _ hω ↦ lt_of_lt_of_le hω (hle p n _)).trans_lt
    (hN n hn p)⟩

/-- Monotonicity of `IsBigOUniformENNReal` under pointwise inequality. -/
theorem IsBigOUniformENNReal.mono [∀ p, IsFiniteMeasure (P p)] {W Z : κ → ℕ → Ω → ℝ≥0∞}
    (hZ : IsBigOUniformENNReal P Z) (hle : ∀ p n ω, W p n ω ≤ Z p n ω) :
    IsBigOUniformENNReal P W := by
  intro ε hε
  obtain ⟨M, hM, N, hN⟩ := hZ ε hε
  exact ⟨M, hM, N, fun n hn p ↦
    (measureReal_mono fun _ hω ↦ lt_of_lt_of_le hω (hle p n _)).trans_lt (hN n hn p)⟩

/-- Every `IsLittleOUniformENNReal` family is `IsBigOUniformENNReal`. -/
theorem IsLittleOUniformENNReal.isBigOUniformENNReal {W : κ → ℕ → Ω → ℝ≥0∞}
    (hW : IsLittleOUniformENNReal P W) : IsBigOUniformENNReal P W :=
  fun ε hε ↦ let ⟨N, hN⟩ := hW 1 one_pos ε hε; ⟨1, one_pos, N, hN⟩

/-- Addition preserves `IsLittleOUniformENNReal`. -/
theorem IsLittleOUniformENNReal.add [∀ p, IsFiniteMeasure (P p)] {W Z : κ → ℕ → Ω → ℝ≥0∞}
    (hW : IsLittleOUniformENNReal P W) (hZ : IsLittleOUniformENNReal P Z) :
    IsLittleOUniformENNReal P (fun p n ω ↦ W p n ω + Z p n ω) := by
  intro ε hε δ hδ
  obtain ⟨N₁, hN₁⟩ := hW (ε / 2) (half_pos hε) (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := hZ (ε / 2) (half_pos hε) (δ / 2) (half_pos hδ)
  refine ⟨max N₁ N₂, fun n hn p ↦ measureReal_lt_of_subset_union (fun ω hω ↦ ?_)
    (hN₁ n (le_trans (le_max_left _ _) hn) p) (hN₂ n (le_trans (le_max_right _ _) hn) p)
    (by linarith)⟩
  by_contra hnot
  have h1 : W p n ω ≤ ENNReal.ofReal (ε / 2) := not_lt.mp fun h ↦ hnot (Or.inl h)
  have h2 : Z p n ω ≤ ENNReal.ofReal (ε / 2) := not_lt.mp fun h ↦ hnot (Or.inr h)
  have hsum : W p n ω + Z p n ω ≤ ENNReal.ofReal ε :=
    (add_le_add h1 h2).trans_eq
      (by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]; ring_nf)
  exact not_lt_of_ge hsum hω

/-- Addition preserves `IsBigOUniformENNReal`. -/
theorem IsBigOUniformENNReal.add [∀ p, IsFiniteMeasure (P p)] {W Z : κ → ℕ → Ω → ℝ≥0∞}
    (hW : IsBigOUniformENNReal P W) (hZ : IsBigOUniformENNReal P Z) :
    IsBigOUniformENNReal P (fun p n ω ↦ W p n ω + Z p n ω) := by
  intro ε hε
  obtain ⟨M₁, hM₁, N₁, hN₁⟩ := hW (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, N₂, hN₂⟩ := hZ (ε / 2) (half_pos hε)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, max N₁ N₂, fun n hn p ↦
    measureReal_lt_of_subset_union (fun ω hω ↦ ?_)
      (hN₁ n (le_trans (le_max_left _ _) hn) p) (hN₂ n (le_trans (le_max_right _ _) hn) p)
      (by linarith)⟩
  by_contra hnot
  have hsum : W p n ω + Z p n ω ≤ ENNReal.ofReal (M₁ + M₂) :=
    (add_le_add (not_lt.mp fun h ↦ hnot (Or.inl h)) (not_lt.mp fun h ↦ hnot (Or.inr h))).trans_eq
      (ENNReal.ofReal_add hM₁.le hM₂.le).symm
  exact not_lt_of_ge hsum hω

/-- `IsBigOUniformENNReal` times `IsLittleOUniformENNReal` is `IsLittleOUniformENNReal`. -/
theorem IsBigOUniformENNReal.mul_isLittleOUniformENNReal [∀ p, IsFiniteMeasure (P p)]
    {W Z : κ → ℕ → Ω → ℝ≥0∞} (hW : IsBigOUniformENNReal P W) (hZ : IsLittleOUniformENNReal P Z) :
    IsLittleOUniformENNReal P (fun p n ω ↦ W p n ω * Z p n ω) := by
  intro ε hε δ hδ
  obtain ⟨M, hM, N₁, hN₁⟩ := hW (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := hZ (ε / M) (div_pos hε hM) (δ / 2) (half_pos hδ)
  refine ⟨max N₁ N₂, fun n hn p ↦ measureReal_lt_of_subset_union (fun ω hω ↦ ?_)
    (hN₁ n (le_trans (le_max_left _ _) hn) p) (hN₂ n (le_trans (le_max_right _ _) hn) p)
    (by linarith)⟩
  by_contra hnot
  have hprod : W p n ω * Z p n ω ≤ ENNReal.ofReal ε :=
    (mul_le_mul' (not_lt.mp fun h ↦ hnot (Or.inl h)) (not_lt.mp fun h ↦ hnot (Or.inr h))).trans_eq
      (by rw [← ENNReal.ofReal_mul hM.le, mul_div_cancel₀ _ hM.ne'])
  exact not_lt_of_ge hprod hω

/-- Multiplication preserves `IsBigOUniformENNReal`. -/
theorem IsBigOUniformENNReal.mul [∀ p, IsFiniteMeasure (P p)] {W Z : κ → ℕ → Ω → ℝ≥0∞}
    (hW : IsBigOUniformENNReal P W) (hZ : IsBigOUniformENNReal P Z) :
    IsBigOUniformENNReal P (fun p n ω ↦ W p n ω * Z p n ω) := by
  intro ε hε
  obtain ⟨M₁, hM₁, N₁, hN₁⟩ := hW (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, N₂, hN₂⟩ := hZ (ε / 2) (half_pos hε)
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, max N₁ N₂, fun n hn p ↦
    measureReal_lt_of_subset_union (fun ω hω ↦ ?_)
      (hN₁ n (le_trans (le_max_left _ _) hn) p) (hN₂ n (le_trans (le_max_right _ _) hn) p)
      (by linarith)⟩
  by_contra hnot
  have hprod : W p n ω * Z p n ω ≤ ENNReal.ofReal (M₁ * M₂) :=
    (mul_le_mul' (not_lt.mp fun h ↦ hnot (Or.inl h)) (not_lt.mp fun h ↦ hnot (Or.inr h))).trans_eq
      (ENNReal.ofReal_mul hM₁.le).symm
  exact not_lt_of_ge hprod hω

/-- Factorization criterion for `IsLittleORateUniformENNReal` when `V < ⊤`. -/
theorem IsLittleORateUniformENNReal.of_le_mul [∀ p, IsFiniteMeasure (P p)]
    {W V Z : κ → ℕ → Ω → ℝ≥0∞} (hV : ∀ p n ω, V p n ω ≠ ⊤)
    (hle : ∀ p n ω, W p n ω ≤ V p n ω * Z p n ω) (hZ : IsLittleOUniformENNReal P Z) :
    IsLittleORateUniformENNReal P W V := by
  classical
  let R : κ → ℕ → Ω → ℝ≥0∞ := fun p n ω ↦ if V p n ω = 0 then 0 else W p n ω / V p n ω
  refine ⟨R, fun p n ω ↦ ?_, hZ.mono fun p n ω ↦ ?_⟩
  · by_cases h0 : V p n ω = 0
    · have hW0 : W p n ω = 0 := le_antisymm (by simpa [h0] using hle p n ω) bot_le
      simp [R, h0, hW0]
    · simp only [R, h0, ↓reduceIte]
      exact (ENNReal.mul_div_cancel' (fun h0' ↦ absurd h0' h0)
        (fun htop ↦ absurd htop (hV p n ω))).symm
  · by_cases h0 : V p n ω = 0
    · simp [R, h0]
    · simp only [R, h0, ↓reduceIte]
      exact ENNReal.div_le_of_le_mul' (by simpa only [mul_comm] using hle p n ω)

/-- Factorization criterion for `IsBigORateUniformENNReal` when `V < ⊤`. -/
theorem IsBigORateUniformENNReal.of_le_mul [∀ p, IsFiniteMeasure (P p)]
    {W V Z : κ → ℕ → Ω → ℝ≥0∞} (hV : ∀ p n ω, V p n ω ≠ ⊤)
    (hle : ∀ p n ω, W p n ω ≤ V p n ω * Z p n ω) (hZ : IsBigOUniformENNReal P Z) :
    IsBigORateUniformENNReal P W V := by
  classical
  let R : κ → ℕ → Ω → ℝ≥0∞ := fun p n ω ↦ if V p n ω = 0 then 0 else W p n ω / V p n ω
  refine ⟨R, fun p n ω ↦ ?_, hZ.mono fun p n ω ↦ ?_⟩
  · by_cases h0 : V p n ω = 0
    · have hW0 : W p n ω = 0 := le_antisymm (by simpa [h0] using hle p n ω) bot_le
      simp [R, h0, hW0]
    · simp only [R, h0, ↓reduceIte]
      exact (ENNReal.mul_div_cancel' (fun h0' ↦ absurd h0' h0)
        (fun htop ↦ absurd htop (hV p n ω))).symm
  · by_cases h0 : V p n ω = 0
    · simp [R, h0]
    · simp only [R, h0, ↓reduceIte]
      exact ENNReal.div_le_of_le_mul' (by simpa only [mul_comm] using hle p n ω)

end UniformStochasticOrderEquivAndENNReal

/-! ### 3. High-Probability Event Bridges and Calculus -/

section EventBridgesAndCalculus

variable {κ Ω E F : Type*} [MeasurableSpace Ω] {P : κ → Measure Ω}

/-- High-probability event bridge for `IsLittleOUniform`. -/
theorem isLittleOUniform_of_event_bound [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [∀ p, IsFiniteMeasure (P p)] {E_set : κ → ℕ → Set Ω}
    {W : κ → ℕ → Ω → E} {Z : κ → ℕ → Ω → F}
    (hE : ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ, (P p).real (E_set p n)ᶜ < δ)
    (hle : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : κ, ∀ ω ∈ E_set p n, ‖W p n ω‖ ≤ ‖Z p n ω‖)
    (hZ : IsLittleOUniform P Z) :
    IsLittleOUniform P W := by
  intro ε hε δ hδ
  obtain ⟨N₁, hN₁⟩ := hE (δ / 2) (half_pos hδ)
  obtain ⟨N₀, hN₀⟩ := hle
  obtain ⟨N₂, hN₂⟩ := hZ ε hε (δ / 2) (half_pos hδ)
  refine ⟨max N₀ (max N₁ N₂), fun n hn p ↦
    measureReal_lt_of_subset_union (fun ω hω ↦ ?_)
      (hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) p)
      (hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) p) (by linarith)⟩
  by_cases hmem : ω ∈ E_set p n
  · exact Or.inr (lt_of_lt_of_le hω (hN₀ n (le_trans (le_max_left _ _) hn) p ω hmem))
  · exact Or.inl hmem

/-- High-probability event bridge for `IsBigOUniform`. -/
theorem isBigOUniform_of_event_bound [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [∀ p, IsFiniteMeasure (P p)] {E_set : κ → ℕ → Set Ω}
    {W : κ → ℕ → Ω → E} {Z : κ → ℕ → Ω → F}
    (hE : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ, (P p).real (E_set p n)ᶜ < ε)
    (hle : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : κ, ∀ ω ∈ E_set p n, ‖W p n ω‖ ≤ ‖Z p n ω‖)
    (hZ : IsBigOUniform P Z) :
    IsBigOUniform P W := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hE (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := hle
  obtain ⟨M, hM, N₂, hN₂⟩ := hZ (ε / 2) (half_pos hε)
  refine ⟨M, hM, max N₀ (max N₁ N₂), fun n hn p ↦
    measureReal_lt_of_subset_union (fun ω hω ↦ ?_)
      (hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) p)
      (hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) p) (by linarith)⟩
  by_cases hmem : ω ∈ E_set p n
  · exact Or.inr (lt_of_lt_of_le hω (hN₀ n (le_trans (le_max_left _ _) hn) p ω hmem))
  · exact Or.inl hmem

private noncomputable def rateQuotient (W V : κ → ℕ → Ω → ℝ) : κ → ℕ → Ω → ℝ :=
  fun p n ω ↦ if V p n ω = 0 then 0 else W p n ω / V p n ω

omit [MeasurableSpace Ω] in
private lemma mul_rateQuotient_eq {W V : κ → ℕ → Ω → ℝ}
    (hzero : ∀ p n ω, V p n ω = 0 → W p n ω = 0) (p : κ) (n : ℕ) (ω : Ω) :
    W p n ω = V p n ω * rateQuotient W V p n ω := by
  by_cases h0 : V p n ω = 0
  · simp [rateQuotient, h0, hzero p n ω h0]
  · simp [rateQuotient, h0, mul_div_cancel₀]

omit [MeasurableSpace Ω] in
private lemma abs_rateQuotient_le {W V : κ → ℕ → Ω → ℝ} {c : ℝ} {p : κ} {n : ℕ} {ω : Ω}
    (hle : |W p n ω| ≤ |V p n ω| * c) :
    |rateQuotient W V p n ω| ≤ c ∨ rateQuotient W V p n ω = 0 := by
  by_cases h0 : V p n ω = 0
  · right; simp [rateQuotient, h0]
  · left
    simp only [rateQuotient, h0, ↓reduceIte, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr h0)).mpr (by simpa only [mul_comm] using hle)

/-- High-probability event bridge for `IsBigORateUniform`. -/
theorem isBigORateUniform_of_event_bound [SeminormedAddCommGroup E]
    [∀ p, IsFiniteMeasure (P p)] {E_set : κ → ℕ → Set Ω}
    {W V : κ → ℕ → Ω → ℝ} {Z : κ → ℕ → Ω → E}
    (hzero : ∀ p n ω, V p n ω = 0 → W p n ω = 0)
    (hE : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ, (P p).real (E_set p n)ᶜ < ε)
    (hle : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : κ, ∀ ω ∈ E_set p n, |W p n ω| ≤ |V p n ω| * ‖Z p n ω‖)
    (hZ : IsBigOUniform P Z) :
    IsBigORateUniform P W V := by
  refine ⟨rateQuotient W V, fun p n ω ↦ mul_rateQuotient_eq hzero p n ω, ?_⟩
  obtain ⟨N₀, hN₀⟩ := hle
  refine isBigOUniform_of_event_bound hE ⟨N₀, fun n hn p ω hω ↦ ?_⟩ hZ
  rcases abs_rateQuotient_le (hN₀ n hn p ω hω) with h1 | h0
  · simpa only [Real.norm_eq_abs] using h1
  · simp [h0, norm_nonneg]

/-- High-probability event bridge for `IsLittleORateUniform`. -/
theorem isLittleORateUniform_of_event_bound [SeminormedAddCommGroup E]
    [∀ p, IsFiniteMeasure (P p)] {E_set : κ → ℕ → Set Ω}
    {W V : κ → ℕ → Ω → ℝ} {Z : κ → ℕ → Ω → E}
    (hzero : ∀ p n ω, V p n ω = 0 → W p n ω = 0)
    (hE : ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ, (P p).real (E_set p n)ᶜ < δ)
    (hle : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : κ, ∀ ω ∈ E_set p n, |W p n ω| ≤ |V p n ω| * ‖Z p n ω‖)
    (hZ : IsLittleOUniform P Z) :
    IsLittleORateUniform P W V := by
  refine ⟨rateQuotient W V, fun p n ω ↦ mul_rateQuotient_eq hzero p n ω, ?_⟩
  obtain ⟨N₀, hN₀⟩ := hle
  refine isLittleOUniform_of_event_bound hE ⟨N₀, fun n hn p ω hω ↦ ?_⟩ hZ
  rcases abs_rateQuotient_le (hN₀ n hn p ω hω) with h1 | h0
  · simpa only [Real.norm_eq_abs] using h1
  · simp [h0, norm_nonneg]

private lemma isLittleOUniform_of_norm_le_mul [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {G : Type*} [SeminormedAddCommGroup G]
    [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → E}
    {A : κ → ℕ → Ω → F} {B : κ → ℕ → Ω → G}
    (hle : ∀ p n ω, ‖W p n ω‖ ≤ ‖A p n ω‖ * ‖B p n ω‖)
    (hA : IsBigOUniform P A) (hB : IsLittleOUniform P B) :
    IsLittleOUniform P W := by
  intro ε hε δ hδ
  obtain ⟨M, hM, N₁, hN₁⟩ := hA (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := hB (ε / M) (div_pos hε hM) (δ / 2) (half_pos hδ)
  refine ⟨max N₁ N₂, fun n hn p ↦ measureReal_lt_of_subset_union (fun ω hω ↦ ?_)
    (hN₁ n (le_trans (le_max_left _ _) hn) p) (hN₂ n (le_trans (le_max_right _ _) hn) p)
    (by linarith)⟩
  by_contra hnot
  have hprod : ‖W p n ω‖ ≤ ε := (hle p n ω).trans <|
    (mul_le_mul (not_lt.mp fun h ↦ hnot (Or.inl h)) (not_lt.mp fun h ↦ hnot (Or.inr h))
      (norm_nonneg _) hM.le).trans_eq (mul_div_cancel₀ _ hM.ne')
  exact not_lt_of_ge hprod hω

private lemma isBigOUniform_of_norm_le_mul [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {G : Type*} [SeminormedAddCommGroup G]
    [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → E}
    {A : κ → ℕ → Ω → F} {B : κ → ℕ → Ω → G}
    (hle : ∀ p n ω, ‖W p n ω‖ ≤ ‖A p n ω‖ * ‖B p n ω‖)
    (hA : IsBigOUniform P A) (hB : IsBigOUniform P B) :
    IsBigOUniform P W := by
  intro ε hε
  obtain ⟨M₁, hM₁, N₁, hN₁⟩ := hA (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, N₂, hN₂⟩ := hB (ε / 2) (half_pos hε)
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, max N₁ N₂, fun n hn p ↦
    measureReal_lt_of_subset_union (fun ω hω ↦ ?_)
      (hN₁ n (le_trans (le_max_left _ _) hn) p) (hN₂ n (le_trans (le_max_right _ _) hn) p)
      (by linarith)⟩
  by_contra hnot
  have hprod : ‖W p n ω‖ ≤ M₁ * M₂ := (hle p n ω).trans
    (mul_le_mul (not_lt.mp fun h ↦ hnot (Or.inl h)) (not_lt.mp fun h ↦ hnot (Or.inr h))
      (norm_nonneg _) hM₁.le)
  exact not_lt_of_ge hprod hω

private lemma abs_max_le_abs_add_abs (a b : ℝ) : |max a b| ≤ |a| + |b| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (abs_nonneg _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (abs_nonneg _)

/-- The zero family is `o_𝒫(1)`. -/
theorem isLittleOUniform_zero [SeminormedAddCommGroup E] (P : κ → Measure Ω) :
    IsLittleOUniform P (fun _ _ _ ↦ (0 : E)) := by
  intro ε hε δ hδ
  refine ⟨0, fun _ _ _ ↦ ?_⟩
  have hempty : {ω : Ω | ε < ‖(0 : E)‖} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, norm_zero, Set.mem_empty_iff_false, iff_false, not_lt]
    exact hε.le
  simpa only [hempty, measureReal_empty] using hδ

/-- A deterministic sequence tending uniformly to `0` is `o_𝒫(1)`. -/
theorem isLittleOUniform_of_tendsto_zero [SeminormedAddCommGroup E] (P : κ → Measure Ω)
    {c : κ → ℕ → E} (hc : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ, ‖c p n‖ < ε) :
    IsLittleOUniform P (fun p n _ ↦ c p n) := by
  intro ε hε δ hδ
  obtain ⟨N, hN⟩ := hc ε hε
  refine ⟨N, fun n hn p ↦ ?_⟩
  have hempty : {ω : Ω | ε < ‖c p n‖} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (hN n hn p).le
  simpa only [hempty, measureReal_empty] using hδ

/-- Any constant is `O_𝒫(1)`. -/
theorem isBigOUniform_of_const [SeminormedAddCommGroup E] (P : κ → Measure Ω) (c : E) :
    IsBigOUniform P (fun _ _ _ ↦ c) := by
  intro ε hε
  refine ⟨‖c‖ + 1, by positivity, 0, fun _ _ _ ↦ ?_⟩
  have hempty : {ω : Ω | ‖c‖ + 1 < ‖c‖} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]; linarith
  simpa only [hempty, measureReal_empty] using hε

/-- Any uniformly bounded family is `O_𝒫(1)`. -/
theorem isBigOUniform_of_bounded [SeminormedAddCommGroup E] (P : κ → Measure Ω)
    {W : κ → ℕ → Ω → E} {C : ℝ} (hC : ∀ p n ω, ‖W p n ω‖ ≤ C) :
    IsBigOUniform P W := by
  intro ε hε
  refine ⟨max C 0 + 1, by positivity, 0, fun n _ p ↦ ?_⟩
  have hempty : {ω | max C 0 + 1 < ‖W p n ω‖} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (hC p n ω).trans ((le_max_left C 0).trans (by linarith))
  simpa only [hempty, measureReal_empty] using hε

/-- Pointwise norm comparison preserves `IsLittleOUniform`. -/
theorem IsLittleOUniform.mono_norm [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → E} {Z : κ → ℕ → Ω → F}
    (hZ : IsLittleOUniform P Z) (hle : ∀ p n ω, ‖W p n ω‖ ≤ ‖Z p n ω‖) :
    IsLittleOUniform P W := by
  intro ε hε δ hδ
  obtain ⟨N, hN⟩ := hZ ε hε δ hδ
  exact ⟨N, fun n hn p ↦ (measureReal_mono fun _ hω ↦ lt_of_lt_of_le hω (hle p n _)).trans_lt
    (hN n hn p)⟩

/-- Pointwise norm comparison preserves `IsBigOUniform`. -/
theorem IsBigOUniform.mono_norm [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → E} {Z : κ → ℕ → Ω → F}
    (hZ : IsBigOUniform P Z) (hle : ∀ p n ω, ‖W p n ω‖ ≤ ‖Z p n ω‖) :
    IsBigOUniform P W := by
  intro ε hε
  obtain ⟨M, hM, N, hN⟩ := hZ ε hε
  exact ⟨M, hM, N, fun n hn p ↦
    (measureReal_mono fun _ hω ↦ lt_of_lt_of_le hω (hle p n _)).trans_lt (hN n hn p)⟩

/-- Every `o_𝒫(1)` family is `O_𝒫(1)`. -/
theorem IsLittleOUniform.isBigOUniform [SeminormedAddCommGroup E] {W : κ → ℕ → Ω → E}
    (hW : IsLittleOUniform P W) : IsBigOUniform P W :=
  fun ε hε ↦ let ⟨N, hN⟩ := hW 1 one_pos ε hε; ⟨1, one_pos, N, hN⟩

/-- Sum of two `o_𝒫(1)` families is `o_𝒫(1)`. -/
theorem IsLittleOUniform.add [SeminormedAddCommGroup E] [∀ p, IsFiniteMeasure (P p)]
    {W Z : κ → ℕ → Ω → E} (hW : IsLittleOUniform P W) (hZ : IsLittleOUniform P Z) :
    IsLittleOUniform P (fun p n ω ↦ W p n ω + Z p n ω) := by
  intro ε hε δ hδ
  obtain ⟨N₁, hN₁⟩ := hW (ε / 2) (half_pos hε) (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := hZ (ε / 2) (half_pos hε) (δ / 2) (half_pos hδ)
  refine ⟨max N₁ N₂, fun n hn p ↦ measureReal_lt_of_subset_union (fun ω hω ↦ ?_)
    (hN₁ n (le_trans (le_max_left _ _) hn) p) (hN₂ n (le_trans (le_max_right _ _) hn) p)
    (by linarith)⟩
  by_contra hnot
  have h1 : ‖W p n ω‖ ≤ ε / 2 := not_lt.mp fun h ↦ hnot (Or.inl h)
  have h2 : ‖Z p n ω‖ ≤ ε / 2 := not_lt.mp fun h ↦ hnot (Or.inr h)
  exact not_lt_of_ge ((norm_add_le _ _).trans (by linarith)) hω

/-- Negation preserves `o_𝒫(1)`. -/
theorem IsLittleOUniform.neg [SeminormedAddCommGroup E] {W : κ → ℕ → Ω → E}
    (hW : IsLittleOUniform P W) : IsLittleOUniform P (fun p n ω ↦ -W p n ω) := by
  simpa only [isLittleOUniform_iff, norm_neg] using hW

/-- Difference of two `o_𝒫(1)` families is `o_𝒫(1)`. -/
theorem IsLittleOUniform.sub [SeminormedAddCommGroup E] [∀ p, IsFiniteMeasure (P p)]
    {W Z : κ → ℕ → Ω → E} (hW : IsLittleOUniform P W) (hZ : IsLittleOUniform P Z) :
    IsLittleOUniform P (fun p n ω ↦ W p n ω - Z p n ω) := by
  simpa only [sub_eq_add_neg] using hW.add hZ.neg

/-- Sum of two `O_𝒫(1)` families is `O_𝒫(1)`. -/
theorem IsBigOUniform.add [SeminormedAddCommGroup E] [∀ p, IsFiniteMeasure (P p)]
    {W Z : κ → ℕ → Ω → E} (hW : IsBigOUniform P W) (hZ : IsBigOUniform P Z) :
    IsBigOUniform P (fun p n ω ↦ W p n ω + Z p n ω) := by
  intro ε hε
  obtain ⟨M₁, hM₁, N₁, hN₁⟩ := hW (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, N₂, hN₂⟩ := hZ (ε / 2) (half_pos hε)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, max N₁ N₂, fun n hn p ↦
    measureReal_lt_of_subset_union (fun ω hω ↦ ?_)
      (hN₁ n (le_trans (le_max_left _ _) hn) p) (hN₂ n (le_trans (le_max_right _ _) hn) p)
      (by linarith)⟩
  by_contra hnot
  exact not_lt_of_ge ((norm_add_le _ _).trans
    (add_le_add (not_lt.mp fun h ↦ hnot (Or.inl h)) (not_lt.mp fun h ↦ hnot (Or.inr h)))) hω

/-- Negation preserves `O_𝒫(1)`. -/
theorem IsBigOUniform.neg [SeminormedAddCommGroup E] {W : κ → ℕ → Ω → E}
    (hW : IsBigOUniform P W) : IsBigOUniform P (fun p n ω ↦ -W p n ω) := by
  simpa only [isBigOUniform_iff, norm_neg] using hW

/-- Difference of two `O_𝒫(1)` families is `O_𝒫(1)`. -/
theorem IsBigOUniform.sub [SeminormedAddCommGroup E] [∀ p, IsFiniteMeasure (P p)]
    {W Z : κ → ℕ → Ω → E} (hW : IsBigOUniform P W) (hZ : IsBigOUniform P Z) :
    IsBigOUniform P (fun p n ω ↦ W p n ω - Z p n ω) := by
  simpa only [sub_eq_add_neg] using hW.add hZ.neg

/-- `O_𝒫(1)` times `o_𝒫(1)` is `o_𝒫(1)` in any `SeminormedRing`. -/
theorem IsBigOUniform.mul_isLittleOUniform {R : Type*} [SeminormedRing R]
    [∀ p, IsFiniteMeasure (P p)] {W Z : κ → ℕ → Ω → R}
    (hW : IsBigOUniform P W) (hZ : IsLittleOUniform P Z) :
    IsLittleOUniform P (fun p n ω ↦ W p n ω * Z p n ω) :=
  isLittleOUniform_of_norm_le_mul (fun _ _ _ ↦ norm_mul_le _ _) hW hZ

/-- `o_𝒫(1)` times `O_𝒫(1)` is `o_𝒫(1)` in any `SeminormedRing`. -/
theorem IsLittleOUniform.mul_isBigOUniform {R : Type*} [SeminormedRing R]
    [∀ p, IsFiniteMeasure (P p)] {W Z : κ → ℕ → Ω → R}
    (hW : IsLittleOUniform P W) (hZ : IsBigOUniform P Z) :
    IsLittleOUniform P (fun p n ω ↦ W p n ω * Z p n ω) :=
  isLittleOUniform_of_norm_le_mul (fun _ _ _ ↦ (norm_mul_le _ _).trans_eq (mul_comm _ _)) hZ hW

/-- Product of two `o_𝒫(1)` families is `o_𝒫(1)` in any `SeminormedRing`. -/
theorem IsLittleOUniform.mul {R : Type*} [SeminormedRing R] [∀ p, IsFiniteMeasure (P p)]
    {W Z : κ → ℕ → Ω → R} (hW : IsLittleOUniform P W) (hZ : IsLittleOUniform P Z) :
    IsLittleOUniform P (fun p n ω ↦ W p n ω * Z p n ω) :=
  hW.mul_isBigOUniform hZ.isBigOUniform

/-- Product of two `O_𝒫(1)` families is `O_𝒫(1)` in any `SeminormedRing`. -/
theorem IsBigOUniform.mul {R : Type*} [SeminormedRing R] [∀ p, IsFiniteMeasure (P p)]
    {W Z : κ → ℕ → Ω → R} (hW : IsBigOUniform P W) (hZ : IsBigOUniform P Z) :
    IsBigOUniform P (fun p n ω ↦ W p n ω * Z p n ω) :=
  isBigOUniform_of_norm_le_mul (fun _ _ _ ↦ norm_mul_le _ _) hW hZ

/-- Scalar `O_𝒫(1)` times vector `o_𝒫(1)` is `o_𝒫(1)`. -/
theorem IsBigOUniform.smul_isLittleOUniform [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [∀ p, IsFiniteMeasure (P p)] {c : κ → ℕ → Ω → ℝ} {W : κ → ℕ → Ω → E}
    (hc : IsBigOUniform P c) (hW : IsLittleOUniform P W) :
    IsLittleOUniform P (fun p n ω ↦ c p n ω • W p n ω) :=
  isLittleOUniform_of_norm_le_mul (fun _ _ _ ↦ (norm_smul _ _).le) hc hW

/-- Scalar `o_𝒫(1)` times vector `O_𝒫(1)` is `o_𝒫(1)`. -/
theorem IsLittleOUniform.smul_isBigOUniform [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [∀ p, IsFiniteMeasure (P p)] {c : κ → ℕ → Ω → ℝ} {W : κ → ℕ → Ω → E}
    (hc : IsLittleOUniform P c) (hW : IsBigOUniform P W) :
    IsLittleOUniform P (fun p n ω ↦ c p n ω • W p n ω) :=
  isLittleOUniform_of_norm_le_mul
    (fun _ _ _ ↦ (norm_smul _ _).le.trans_eq (mul_comm _ _)) hW hc

/-- Scalar `O_𝒫(1)` times vector `O_𝒫(1)` is `O_𝒫(1)`. -/
theorem IsBigOUniform.smul [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [∀ p, IsFiniteMeasure (P p)] {c : κ → ℕ → Ω → ℝ} {W : κ → ℕ → Ω → E}
    (hc : IsBigOUniform P c) (hW : IsBigOUniform P W) :
    IsBigOUniform P (fun p n ω ↦ c p n ω • W p n ω) :=
  isBigOUniform_of_norm_le_mul (fun _ _ _ ↦ (norm_smul _ _).le) hc hW

/-- Constant scaling preserves `o_𝒫(1)`. -/
theorem IsLittleOUniform.const_smul [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → E} (hW : IsLittleOUniform P W) (c : ℝ) :
    IsLittleOUniform P (fun p n ω ↦ c • W p n ω) :=
  (isBigOUniform_of_const P c).smul_isLittleOUniform hW

/-- Constant scaling preserves `O_𝒫(1)`. -/
theorem IsBigOUniform.const_smul [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → E} (hW : IsBigOUniform P W) (c : ℝ) :
    IsBigOUniform P (fun p n ω ↦ c • W p n ω) :=
  (isBigOUniform_of_const P c).smul hW

/-- Constant real multiplication preserves `o_𝒫(1)`. -/
theorem IsLittleOUniform.const_mul [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → ℝ}
    (hW : IsLittleOUniform P W) (c : ℝ) : IsLittleOUniform P (fun p n ω ↦ c * W p n ω) :=
  hW.const_smul c

/-- Constant real multiplication preserves `O_𝒫(1)`. -/
theorem IsBigOUniform.const_mul [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → ℝ}
    (hW : IsBigOUniform P W) (c : ℝ) : IsBigOUniform P (fun p n ω ↦ c * W p n ω) :=
  hW.const_smul c

/-- Operator `O_𝒫(1)` applied to vector `o_𝒫(1)` is `o_𝒫(1)`. -/
theorem IsBigOUniform.clm_apply_isLittleOUniform [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [∀ p, IsFiniteMeasure (P p)]
    {T : κ → ℕ → Ω → (E →L[ℝ] F)} {W : κ → ℕ → Ω → E}
    (hT : IsBigOUniform P T) (hW : IsLittleOUniform P W) :
    IsLittleOUniform P (fun p n ω ↦ T p n ω (W p n ω)) :=
  isLittleOUniform_of_norm_le_mul (fun p n ω ↦ (T p n ω).le_opNorm (W p n ω)) hT hW

/-- Operator `o_𝒫(1)` applied to vector `O_𝒫(1)` is `o_𝒫(1)`. -/
theorem IsLittleOUniform.clm_apply_isBigOUniform [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [∀ p, IsFiniteMeasure (P p)]
    {T : κ → ℕ → Ω → (E →L[ℝ] F)} {W : κ → ℕ → Ω → E}
    (hT : IsLittleOUniform P T) (hW : IsBigOUniform P W) :
    IsLittleOUniform P (fun p n ω ↦ T p n ω (W p n ω)) :=
  isLittleOUniform_of_norm_le_mul
    (fun p n ω ↦ ((T p n ω).le_opNorm (W p n ω)).trans_eq (mul_comm _ _)) hW hT

/-- Operator `O_𝒫(1)` applied to vector `O_𝒫(1)` is `O_𝒫(1)`. -/
theorem IsBigOUniform.clm_apply [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [∀ p, IsFiniteMeasure (P p)]
    {T : κ → ℕ → Ω → (E →L[ℝ] F)} {W : κ → ℕ → Ω → E}
    (hT : IsBigOUniform P T) (hW : IsBigOUniform P W) :
    IsBigOUniform P (fun p n ω ↦ T p n ω (W p n ω)) :=
  isBigOUniform_of_norm_le_mul (fun p n ω ↦ (T p n ω).le_opNorm (W p n ω)) hT hW

/-- Finite sums preserve `IsLittleOUniform`. -/
theorem isLittleOUniform_sum {ι : Type*} [SeminormedAddCommGroup E] [∀ p, IsFiniteMeasure (P p)]
    (s : Finset ι) {f : ι → κ → ℕ → Ω → E} (hf : ∀ i ∈ s, IsLittleOUniform P (f i)) :
    IsLittleOUniform P (fun p n ω ↦ ∑ i ∈ s, f i p n ω) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact isLittleOUniform_zero P
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite sums preserve `IsBigOUniform`. -/
theorem isBigOUniform_sum {ι : Type*} [SeminormedAddCommGroup E] [∀ p, IsFiniteMeasure (P p)]
    (s : Finset ι) {f : ι → κ → ℕ → Ω → E} (hf : ∀ i ∈ s, IsBigOUniform P (f i)) :
    IsBigOUniform P (fun p n ω ↦ ∑ i ∈ s, f i p n ω) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact isBigOUniform_of_const P (0 : E)
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Pointwise `max` preserves `IsLittleOUniform` on real sequences. -/
theorem IsLittleOUniform.max [∀ p, IsFiniteMeasure (P p)] {W Z : κ → ℕ → Ω → ℝ}
    (hW : IsLittleOUniform P W) (hZ : IsLittleOUniform P Z) :
    IsLittleOUniform P (fun p n ω ↦ max (W p n ω) (Z p n ω)) :=
  (((isLittleOUniform_norm_iff W).mpr hW).add ((isLittleOUniform_norm_iff Z).mpr hZ)).mono_norm
    fun p n ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      simpa only [Real.norm_eq_abs] using abs_max_le_abs_add_abs (W p n ω) (Z p n ω)

/-- Pointwise `max` preserves `IsBigOUniform` on real sequences. -/
theorem IsBigOUniform.max [∀ p, IsFiniteMeasure (P p)] {W Z : κ → ℕ → Ω → ℝ}
    (hW : IsBigOUniform P W) (hZ : IsBigOUniform P Z) :
    IsBigOUniform P (fun p n ω ↦ max (W p n ω) (Z p n ω)) :=
  (((isBigOUniform_norm_iff W).mpr hW).add ((isBigOUniform_norm_iff Z).mpr hZ)).mono_norm
    fun p n ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      simpa only [Real.norm_eq_abs] using abs_max_le_abs_add_abs (W p n ω) (Z p n ω)

/-- Squaring preserves `IsLittleOUniform` on real sequences. -/
theorem IsLittleOUniform.sq [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → ℝ}
    (hW : IsLittleOUniform P W) : IsLittleOUniform P (fun p n ω ↦ W p n ω ^ 2) :=
  (hW.mul hW).mono_norm fun _ _ _ ↦ by rw [_root_.sq]

/-- Squaring preserves `IsBigOUniform` on real sequences. -/
theorem IsBigOUniform.sq [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → ℝ}
    (hW : IsBigOUniform P W) : IsBigOUniform P (fun p n ω ↦ W p n ω ^ 2) :=
  (hW.mul hW).mono_norm fun _ _ _ ↦ by rw [_root_.sq]

/-- Positive powers `‖W‖ ^ r` (`r > 0`) preserve `IsLittleOUniform`. -/
theorem IsLittleOUniform.rpow_norm [SeminormedAddCommGroup E] [∀ p, IsFiniteMeasure (P p)]
    {W : κ → ℕ → Ω → E} (hW : IsLittleOUniform P W) {r : ℝ} (hr : 0 < r) :
    IsLittleOUniform P (fun p n ω ↦ ‖W p n ω‖ ^ r) := by
  intro ε hε δ hδ
  obtain ⟨N, hN⟩ := hW (ε ^ (1 / r)) (Real.rpow_pos_of_pos hε _) δ hδ
  refine ⟨N, fun n hn p ↦ (measureReal_mono ?_).trans_lt (hN n hn p)⟩
  intro ω (hω : ε < ‖‖W p n ω‖ ^ r‖)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hω
  by_contra hnot
  have hrpow : ‖W p n ω‖ ^ r ≤ (ε ^ (1 / r)) ^ r :=
    Real.rpow_le_rpow (norm_nonneg _) (not_lt.mp hnot) hr.le
  rw [← Real.rpow_mul hε.le, one_div_mul_cancel hr.ne', Real.rpow_one] at hrpow
  exact not_lt_of_ge hrpow hω

/-- Nonnegative powers `‖W‖ ^ r` (`0 ≤ r`) preserve `IsBigOUniform`. -/
theorem IsBigOUniform.rpow_norm [SeminormedAddCommGroup E] [∀ p, IsFiniteMeasure (P p)]
    {W : κ → ℕ → Ω → E} (hW : IsBigOUniform P W) {r : ℝ} (hr : 0 ≤ r) :
    IsBigOUniform P (fun p n ω ↦ ‖W p n ω‖ ^ r) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simpa only [Real.rpow_zero] using isBigOUniform_of_const P (1 : ℝ)
  · intro ε hε
    obtain ⟨M, hM, N, hN⟩ := hW ε hε
    refine ⟨M ^ r, Real.rpow_pos_of_pos hM r, N, fun n hn p ↦
      (measureReal_mono ?_).trans_lt (hN n hn p)⟩
    intro ω (hω : M ^ r < ‖‖W p n ω‖ ^ r‖)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hω
    by_contra hnot
    exact not_lt_of_ge (Real.rpow_le_rpow (norm_nonneg _) (not_lt.mp hnot) hr_pos.le) hω

/-- Positive powers `W ^ r` (`r > 0`, `0 ≤ W`) preserve `IsLittleOUniform`. -/
theorem IsLittleOUniform.rpow [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → ℝ}
    (hW : IsLittleOUniform P W) (hnn : ∀ p n ω, 0 ≤ W p n ω) {r : ℝ} (hr : 0 < r) :
    IsLittleOUniform P (fun p n ω ↦ W p n ω ^ r) :=
  (hW.rpow_norm hr).mono_norm fun p n ω ↦ by rw [Real.norm_of_nonneg (hnn p n ω)]

/-- Nonnegative powers `W ^ r` (`0 ≤ r`, `0 ≤ W`) preserve `IsBigOUniform`. -/
theorem IsBigOUniform.rpow [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → ℝ}
    (hW : IsBigOUniform P W) (hnn : ∀ p n ω, 0 ≤ W p n ω) {r : ℝ} (hr : 0 ≤ r) :
    IsBigOUniform P (fun p n ω ↦ W p n ω ^ r) :=
  (hW.rpow_norm hr).mono_norm fun p n ω ↦ by rw [Real.norm_of_nonneg (hnn p n ω)]

/-- Square root preserves `IsLittleOUniform` for nonnegative real sequences. -/
theorem IsLittleOUniform.sqrt [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → ℝ}
    (hW : IsLittleOUniform P W) (hnn : ∀ p n ω, 0 ≤ W p n ω) :
    IsLittleOUniform P (fun p n ω ↦ Real.sqrt (W p n ω)) := by
  simpa only [Real.sqrt_eq_rpow] using hW.rpow hnn (by positivity : (0 : ℝ) < 1 / 2)

/-- Square root preserves `IsBigOUniform` for nonnegative real sequences. -/
theorem IsBigOUniform.sqrt [∀ p, IsFiniteMeasure (P p)] {W : κ → ℕ → Ω → ℝ}
    (hW : IsBigOUniform P W) (hnn : ∀ p n ω, 0 ≤ W p n ω) :
    IsBigOUniform P (fun p n ω ↦ Real.sqrt (W p n ω)) := by
  simpa only [Real.sqrt_eq_rpow] using hW.rpow hnn (by positivity : (0 : ℝ) ≤ 1 / 2)

/-! #### Rate Calculus (`IsLittleORateUniform`, `IsBigORateUniform`) -/

/-- Factoring `|W| ≤ |V| * Z` with `Z = o_𝒫(1)` gives `W = o_𝒫(V)`. -/
theorem IsLittleORateUniform.of_le_mul [∀ p, IsFiniteMeasure (P p)]
    {W V Z : κ → ℕ → Ω → ℝ} (hle : ∀ p n ω, |W p n ω| ≤ |V p n ω| * Z p n ω)
    (hZ : IsLittleOUniform P Z) : IsLittleORateUniform P W V := by
  refine ⟨rateQuotient W V, fun p n ω ↦ mul_rateQuotient_eq
    (fun p n ω h0 ↦ abs_nonpos_iff.mp (by simpa [h0] using hle p n ω)) p n ω, ?_⟩
  refine hZ.mono_norm fun p n ω ↦ ?_
  rcases abs_rateQuotient_le (hle p n ω) with h1 | h0
  · exact (Real.norm_eq_abs _).symm.trans_le (h1.trans (le_abs_self _))
  · simp [h0]

/-- Factoring `0 ≤ W ≤ V * Z` (`0 ≤ V`) with `Z = o_𝒫(1)` gives `W = o_𝒫(V)`. -/
theorem IsLittleORateUniform.of_nonneg_le_mul [∀ p, IsFiniteMeasure (P p)]
    {W V Z : κ → ℕ → Ω → ℝ} (hW : ∀ p n ω, 0 ≤ W p n ω) (hV : ∀ p n ω, 0 ≤ V p n ω)
    (hle : ∀ p n ω, W p n ω ≤ V p n ω * Z p n ω) (hZ : IsLittleOUniform P Z) :
    IsLittleORateUniform P W V :=
  IsLittleORateUniform.of_le_mul (fun p n ω ↦ by
    rw [abs_of_nonneg (hW p n ω), abs_of_nonneg (hV p n ω)]; exact hle p n ω) hZ

/-- Factoring `|W| ≤ |V| * Z` with `Z = O_𝒫(1)` gives `W = O_𝒫(V)`. -/
theorem IsBigORateUniform.of_le_mul [∀ p, IsFiniteMeasure (P p)]
    {W V Z : κ → ℕ → Ω → ℝ} (hle : ∀ p n ω, |W p n ω| ≤ |V p n ω| * Z p n ω)
    (hZ : IsBigOUniform P Z) : IsBigORateUniform P W V := by
  refine ⟨rateQuotient W V, fun p n ω ↦ mul_rateQuotient_eq
    (fun p n ω h0 ↦ abs_nonpos_iff.mp (by simpa [h0] using hle p n ω)) p n ω, ?_⟩
  refine hZ.mono_norm fun p n ω ↦ ?_
  rcases abs_rateQuotient_le (hle p n ω) with h1 | h0
  · exact (Real.norm_eq_abs _).symm.trans_le (h1.trans (le_abs_self _))
  · simp [h0]

/-- Factoring `0 ≤ W ≤ V * Z` (`0 ≤ V`) with `Z = O_𝒫(1)` gives `W = O_𝒫(V)`. -/
theorem IsBigORateUniform.of_nonneg_le_mul [∀ p, IsFiniteMeasure (P p)]
    {W V Z : κ → ℕ → Ω → ℝ} (hW : ∀ p n ω, 0 ≤ W p n ω) (hV : ∀ p n ω, 0 ≤ V p n ω)
    (hle : ∀ p n ω, W p n ω ≤ V p n ω * Z p n ω) (hZ : IsBigOUniform P Z) :
    IsBigORateUniform P W V :=
  IsBigORateUniform.of_le_mul (fun p n ω ↦ by
    rw [abs_of_nonneg (hW p n ω), abs_of_nonneg (hV p n ω)]; exact hle p n ω) hZ

/-- `W = o_𝒫(V)` implies `W = O_𝒫(V)`. -/
theorem IsLittleORateUniform.isBigORateUniform {W V : κ → ℕ → Ω → ℝ}
    (h : IsLittleORateUniform P W V) : IsBigORateUniform P W V :=
  let ⟨R, heq, hR⟩ := h; ⟨R, heq, hR.isBigOUniform⟩

/-- `O_𝒫(V)` is closed under addition. -/
theorem IsBigORateUniform.add [∀ p, IsFiniteMeasure (P p)] {W₁ W₂ V : κ → ℕ → Ω → ℝ}
    (h₁ : IsBigORateUniform P W₁ V) (h₂ : IsBigORateUniform P W₂ V) :
    IsBigORateUniform P (fun p n ω ↦ W₁ p n ω + W₂ p n ω) V := by
  obtain ⟨R₁, heq₁, hR₁⟩ := h₁
  obtain ⟨R₂, heq₂, hR₂⟩ := h₂
  exact ⟨fun p n ω ↦ R₁ p n ω + R₂ p n ω,
    fun p n ω ↦ by dsimp only; rw [heq₁ p n ω, heq₂ p n ω, mul_add], hR₁.add hR₂⟩

/-- `o_𝒫(V)` is closed under addition. -/
theorem IsLittleORateUniform.add [∀ p, IsFiniteMeasure (P p)] {W₁ W₂ V : κ → ℕ → Ω → ℝ}
    (h₁ : IsLittleORateUniform P W₁ V) (h₂ : IsLittleORateUniform P W₂ V) :
    IsLittleORateUniform P (fun p n ω ↦ W₁ p n ω + W₂ p n ω) V := by
  obtain ⟨R₁, heq₁, hR₁⟩ := h₁
  obtain ⟨R₂, heq₂, hR₂⟩ := h₂
  exact ⟨fun p n ω ↦ R₁ p n ω + R₂ p n ω,
    fun p n ω ↦ by dsimp only; rw [heq₁ p n ω, heq₂ p n ω, mul_add], hR₁.add hR₂⟩

/-- Transitivity of `O_𝒫`: `W = O_𝒫(V)` and `V = O_𝒫(U)` imply `W = O_𝒫(U)`. -/
theorem IsBigORateUniform.trans [∀ p, IsFiniteMeasure (P p)] {W V U : κ → ℕ → Ω → ℝ}
    (hWV : IsBigORateUniform P W V) (hVU : IsBigORateUniform P V U) :
    IsBigORateUniform P W U := by
  obtain ⟨R₁, heq₁, hR₁⟩ := hWV
  obtain ⟨R₂, heq₂, hR₂⟩ := hVU
  exact ⟨fun p n ω ↦ R₂ p n ω * R₁ p n ω,
    fun p n ω ↦ by dsimp only; rw [heq₁ p n ω, heq₂ p n ω, mul_assoc], hR₂.mul hR₁⟩

/-- Transitivity of `o_𝒫`: `W = o_𝒫(V)` and `V = o_𝒫(U)` imply `W = o_𝒫(U)`. -/
theorem IsLittleORateUniform.trans [∀ p, IsFiniteMeasure (P p)] {W V U : κ → ℕ → Ω → ℝ}
    (hWV : IsLittleORateUniform P W V) (hVU : IsLittleORateUniform P V U) :
    IsLittleORateUniform P W U := by
  obtain ⟨R₁, heq₁, hR₁⟩ := hWV
  obtain ⟨R₂, heq₂, hR₂⟩ := hVU
  exact ⟨fun p n ω ↦ R₂ p n ω * R₁ p n ω,
    fun p n ω ↦ by dsimp only; rw [heq₁ p n ω, heq₂ p n ω, mul_assoc], hR₂.mul hR₁⟩

/-- `W = O_𝒫(V)` and `V = o_𝒫(U)` imply `W = o_𝒫(U)`. -/
theorem IsBigORateUniform.trans_isLittleORateUniform [∀ p, IsFiniteMeasure (P p)]
    {W V U : κ → ℕ → Ω → ℝ} (hWV : IsBigORateUniform P W V) (hVU : IsLittleORateUniform P V U) :
    IsLittleORateUniform P W U := by
  obtain ⟨R₁, heq₁, hR₁⟩ := hWV
  obtain ⟨R₂, heq₂, hR₂⟩ := hVU
  exact ⟨fun p n ω ↦ R₂ p n ω * R₁ p n ω,
    fun p n ω ↦ by dsimp only; rw [heq₁ p n ω, heq₂ p n ω, mul_assoc],
    hR₂.mul_isBigOUniform hR₁⟩

/-- `W = o_𝒫(V)` and `V = O_𝒫(U)` imply `W = o_𝒫(U)`. -/
theorem IsLittleORateUniform.trans_isBigORateUniform [∀ p, IsFiniteMeasure (P p)]
    {W V U : κ → ℕ → Ω → ℝ} (hWV : IsLittleORateUniform P W V) (hVU : IsBigORateUniform P V U) :
    IsLittleORateUniform P W U := by
  obtain ⟨R₁, heq₁, hR₁⟩ := hWV
  obtain ⟨R₂, heq₂, hR₂⟩ := hVU
  exact ⟨fun p n ω ↦ R₂ p n ω * R₁ p n ω,
    fun p n ω ↦ by dsimp only; rw [heq₁ p n ω, heq₂ p n ω, mul_assoc],
    hR₂.mul_isLittleOUniform hR₁⟩

/-- `W = O_𝒫(V)` times `Z = o_𝒫(1)` is `o_𝒫(V)`. -/
theorem IsBigORateUniform.mul_isLittleOUniform [∀ p, IsFiniteMeasure (P p)]
    {W V Z : κ → ℕ → Ω → ℝ} (hWV : IsBigORateUniform P W V) (hZ : IsLittleOUniform P Z) :
    IsLittleORateUniform P (fun p n ω ↦ W p n ω * Z p n ω) V := by
  obtain ⟨R, heq, hR⟩ := hWV
  exact ⟨fun p n ω ↦ R p n ω * Z p n ω,
    fun p n ω ↦ by dsimp only; rw [heq p n ω, mul_assoc], hR.mul_isLittleOUniform hZ⟩

/-- `W = o_𝒫(V)` and `V = O_𝒫(1)` imply `W = o_𝒫(1)`. -/
theorem IsLittleORateUniform.isLittleOUniform_of_isBigOUniform [∀ p, IsFiniteMeasure (P p)]
    {W V : κ → ℕ → Ω → ℝ} (hWV : IsLittleORateUniform P W V) (hV : IsBigOUniform P V) :
    IsLittleOUniform P W := by
  obtain ⟨R, heq, hR⟩ := hWV
  have hfun : W = fun p n ω ↦ V p n ω * R p n ω := funext fun p ↦ funext fun n ↦ funext (heq p n)
  rw [hfun]; exact hV.mul_isLittleOUniform hR

/-- `W = O_𝒫(V)` and `V = O_𝒫(1)` imply `W = O_𝒫(1)`. -/
theorem IsBigORateUniform.isBigOUniform_of_isBigOUniform [∀ p, IsFiniteMeasure (P p)]
    {W V : κ → ℕ → Ω → ℝ} (hWV : IsBigORateUniform P W V) (hV : IsBigOUniform P V) :
    IsBigOUniform P W := by
  obtain ⟨R, heq, hR⟩ := hWV
  have hfun : W = fun p n ω ↦ V p n ω * R p n ω := funext fun p ↦ funext fun n ↦ funext (heq p n)
  rw [hfun]; exact hV.mul hR

/-! #### Finite-Dimensional Coordinatewise ↔ Norm Equivalences -/

/-- A family in `EuclideanSpace ℝ ι` (`[Fintype ι]`) is `o_𝒫(1)` if and only if each coordinate
is `o_𝒫(1)`. -/
theorem isLittleOUniform_euclideanSpace_iff_coord {ι : Type*} [Fintype ι]
    [∀ p, IsFiniteMeasure (P p)] (X : κ → ℕ → Ω → EuclideanSpace ℝ ι) :
    IsLittleOUniform P X ↔ ∀ j : ι, IsLittleOUniform P (fun p n ω ↦ X p n ω j) := by
  constructor
  · intro hX j
    exact hX.mono_norm fun p n ω ↦ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (X p n ω) j
  · intro hcoord ε hε δ hδ
    by_cases hι : IsEmpty ι
    · refine ⟨0, fun n _ p ↦ ?_⟩
      have h0 (ω : Ω) : ‖X p n ω‖ = 0 := by rw [norm_eq_zero]; ext j; exact (hι.false j).elim
      have hempty : {ω | ε < ‖X p n ω‖} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, h0, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hε.le
      simpa only [hempty, measureReal_empty] using hδ
    · have _ : Nonempty ι := not_isEmpty_iff.mp hι
      let d : ℝ := (Fintype.card ι : ℝ)
      have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
      let η : ℝ := ε / Real.sqrt (d + 1)
      have hη_pos : 0 < η := div_pos hε (Real.sqrt_pos.mpr (by positivity))
      choose N hN using fun j : ι ↦ hcoord j η hη_pos (δ / (2 * d)) (by positivity)
      refine ⟨Finset.univ.sup N, fun n hn p ↦ ?_⟩
      have hsub : {ω | ε < ‖X p n ω‖} ⊆ ⋃ j : ι, {ω | η < |X p n ω j|} := by
        intro ω hω
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
        have hsq : ‖X p n ω‖ ^ 2 < ε ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ j : ι, ‖X p n ω j‖ ^ 2 ≤ ∑ _ : ι, η ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
                  (by simpa only [Real.norm_eq_abs] using hnot j) 2
            _ = d * η ^ 2 := by simp [d, nsmul_eq_mul]
            _ = d / (d + 1) * ε ^ 2 := by
                dsimp only [η]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
            _ < 1 * ε ^ 2 := mul_lt_mul_of_pos_right
                ((div_lt_one (by positivity)).mpr (lt_add_one d)) (sq_pos_of_pos hε)
            _ = ε ^ 2 := one_mul _
        exact not_le_of_gt hω (le_of_sq_le_sq hsq.le hε.le)
      have hle_sum : (P p).real {ω | ε < ‖X p n ω‖} ≤
          ∑ j : ι, (P p).real {ω | η < ‖X p n ω j‖} :=
        (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
      have hlt_sum : ∑ j : ι, (P p).real {ω | η < ‖X p n ω j‖} < d * (δ / (2 * d)) := by
        calc ∑ j : ι, (P p).real {ω | η < ‖X p n ω j‖}
            < ∑ _ : ι, δ / (2 * d) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
                hN j n ((Finset.le_sup (Finset.mem_univ j)).trans hn) p
          _ = d * (δ / (2 * d)) := by simp [d, nsmul_eq_mul]
      have hhalf : d * (δ / (2 * d)) = δ / 2 := by field_simp [hd_pos.ne']
      linarith [half_lt_self hδ]

/-- A family in `EuclideanSpace ℝ ι` (`[Fintype ι]`) is `O_𝒫(1)` if and only if each coordinate
is `O_𝒫(1)`. -/
theorem isBigOUniform_euclideanSpace_iff_coord {ι : Type*} [Fintype ι]
    [∀ p, IsFiniteMeasure (P p)] (X : κ → ℕ → Ω → EuclideanSpace ℝ ι) :
    IsBigOUniform P X ↔ ∀ j : ι, IsBigOUniform P (fun p n ω ↦ X p n ω j) := by
  constructor
  · intro hX j
    exact hX.mono_norm fun p n ω ↦ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (X p n ω) j
  · intro hcoord ε hε
    by_cases hι : IsEmpty ι
    · refine ⟨1, one_pos, 0, fun n _ p ↦ ?_⟩
      have h0 (ω : Ω) : ‖X p n ω‖ = 0 := by rw [norm_eq_zero]; ext j; exact (hι.false j).elim
      have hempty : {ω | 1 < ‖X p n ω‖} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, h0, Set.mem_empty_iff_false, iff_false, not_lt]
        exact zero_le_one
      simpa only [hempty, measureReal_empty] using hε
    · have _ : Nonempty ι := not_isEmpty_iff.mp hι
      let d : ℝ := (Fintype.card ι : ℝ)
      have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
      choose M hM N hN using fun j : ι ↦ hcoord j (ε / (2 * d)) (by positivity)
      let M₀ : ℝ := Real.sqrt (d + 1) * (Finset.univ.sup' Finset.univ_nonempty M)
      have hM₀_pos : 0 < M₀ := by
        obtain ⟨j₀⟩ := ‹Nonempty ι›
        exact mul_pos (Real.sqrt_pos.mpr (by positivity))
          ((hM j₀).trans_le (Finset.le_sup' M (Finset.mem_univ j₀)))
      refine ⟨M₀, hM₀_pos, Finset.univ.sup N, fun n hn p ↦ ?_⟩
      have hsub : {ω | M₀ < ‖X p n ω‖} ⊆ ⋃ j : ι, {ω | M j < |X p n ω j|} := by
        intro ω hω
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
        let Mmax := Finset.univ.sup' Finset.univ_nonempty M
        have hsq : ‖X p n ω‖ ^ 2 < M₀ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ j : ι, ‖X p n ω j‖ ^ 2
              ≤ ∑ _ : ι, Mmax ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                have hnj : ‖X p n ω j‖ ≤ M j := by
                  simpa only [Real.norm_eq_abs] using hnot j
                exact pow_le_pow_left₀ (norm_nonneg _)
                  (hnj.trans (Finset.le_sup' M (Finset.mem_univ j))) 2
            _ = d * Mmax ^ 2 := by simp [d, nsmul_eq_mul]
            _ < (d + 1) * Mmax ^ 2 := by
                have hMmax_pos : 0 < Mmax := by
                  obtain ⟨j₀⟩ := ‹Nonempty ι›
                  exact (hM j₀).trans_le (Finset.le_sup' M (Finset.mem_univ j₀))
                nlinarith [sq_pos_of_pos hMmax_pos]
            _ = M₀ ^ 2 := by dsimp only [M₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact not_le_of_gt hω (le_of_sq_le_sq hsq.le hM₀_pos.le)
      have hle_sum : (P p).real {ω | M₀ < ‖X p n ω‖} ≤
          ∑ j : ι, (P p).real {ω | M j < ‖X p n ω j‖} :=
        (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
      have hlt_sum : ∑ j : ι, (P p).real {ω | M j < ‖X p n ω j‖} < d * (ε / (2 * d)) := by
        calc ∑ j : ι, (P p).real {ω | M j < ‖X p n ω j‖}
            < ∑ _ : ι, ε / (2 * d) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
                hN j n ((Finset.le_sup (Finset.mem_univ j)).trans hn) p
          _ = d * (ε / (2 * d)) := by simp [d, nsmul_eq_mul]
      have hhalf : d * (ε / (2 * d)) = ε / 2 := by field_simp [hd_pos.ne']
      linarith [half_lt_self hε]

private lemma opNorm_toEuclideanCLM_le_norm_card_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤
      ‖(WithLp.toLp 2 (fun q : ι × ι ↦ (Fintype.card ι : ℝ) * A q.1 q.2) :
        EuclideanSpace ℝ (ι × ι))‖ := by
  let v : EuclideanSpace ℝ (ι × ι) :=
    WithLp.toLp 2 (fun q : ι × ι ↦ (Fintype.card ι : ℝ) * A q.1 q.2)
  by_cases hι : IsEmpty ι
  · have hA0 : A = 0 := by ext i j; exact (hι.false i).elim
    simp [hA0]
  · have _ : Nonempty ι := not_isEmpty_iff.mp hι
    have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun x ↦ ?_
    have hentry (i j : ι) : ‖A i j‖ ≤ ‖v‖ / (Fintype.card ι : ℝ) := by
      have h1 := PiLp.norm_apply_le v (i, j)
      have hv_eq : ‖v (i, j)‖ = (Fintype.card ι : ℝ) * ‖A i j‖ := by
        dsimp only [v]; rw [norm_mul, Real.norm_natCast]
      rw [hv_eq] at h1
      exact (le_div_iff₀' hd_pos).mpr h1
    have hmul := Matrix.norm_toEuclideanLin_le_of_entry_le_square hentry x
    change ‖A.toEuclideanLin x‖ ≤ ‖v‖ * ‖x‖
    exact hmul.trans_eq (by rw [mul_div_cancel₀ _ hd_pos.ne'])

/-- Operator norm `‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M p n ω)‖` is `o_𝒫(1)` if and only if
every matrix entry is `o_𝒫(1)`. -/
theorem isLittleOUniform_toEuclideanCLM_iff_entrywise {ι : Type*} [Fintype ι] [DecidableEq ι]
    [∀ p, IsFiniteMeasure (P p)] (M : κ → ℕ → Ω → Matrix ι ι ℝ) :
    IsLittleOUniform P (fun p n ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M p n ω)) ↔
      ∀ i j : ι, IsLittleOUniform P (fun p n ω ↦ M p n ω i j) := by
  open scoped Matrix.Norms.L2Operator in
  constructor
  · intro hM i j
    refine hM.mono_norm fun p n ω ↦ ?_
    simpa only [Matrix.l2_opNorm_toEuclideanCLM] using Matrix.norm_apply_le_l2_opNorm (M p n ω) i j
  · intro hentry
    let v : κ → ℕ → Ω → EuclideanSpace ℝ (ι × ι) :=
      fun p n ω ↦ WithLp.toLp 2 (fun q : ι × ι ↦ (Fintype.card ι : ℝ) * M p n ω q.1 q.2)
    have hv : IsLittleOUniform P v :=
      (isLittleOUniform_euclideanSpace_iff_coord v).mpr fun q ↦ (hentry q.1 q.2).const_mul _
    exact hv.mono_norm fun p n ω ↦ opNorm_toEuclideanCLM_le_norm_card_mul (M p n ω)

/-- Operator norm `‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M p n ω)‖` is `O_𝒫(1)` if and only if
every matrix entry is `O_𝒫(1)`. -/
theorem isBigOUniform_toEuclideanCLM_iff_entrywise {ι : Type*} [Fintype ι] [DecidableEq ι]
    [∀ p, IsFiniteMeasure (P p)] (M : κ → ℕ → Ω → Matrix ι ι ℝ) :
    IsBigOUniform P (fun p n ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M p n ω)) ↔
      ∀ i j : ι, IsBigOUniform P (fun p n ω ↦ M p n ω i j) := by
  open scoped Matrix.Norms.L2Operator in
  constructor
  · intro hM i j
    refine hM.mono_norm fun p n ω ↦ ?_
    simpa only [Matrix.l2_opNorm_toEuclideanCLM] using Matrix.norm_apply_le_l2_opNorm (M p n ω) i j
  · intro hentry
    let v : κ → ℕ → Ω → EuclideanSpace ℝ (ι × ι) :=
      fun p n ω ↦ WithLp.toLp 2 (fun q : ι × ι ↦ (Fintype.card ι : ℝ) * M p n ω q.1 q.2)
    have hv : IsBigOUniform P v :=
      (isBigOUniform_euclideanSpace_iff_coord v).mpr fun q ↦ (hentry q.1 q.2).const_mul _
    exact hv.mono_norm fun p n ω ↦ opNorm_toEuclideanCLM_le_norm_card_mul (M p n ω)

end EventBridgesAndCalculus

/-! ### 4. `[Nontrivial]` Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- **Active positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`**: exhibits a
genuinely varying pair of probability measures `P : Bool → Measure (EuclideanSpace ℝ (Fin 2))`,
a nonzero `o_𝒫(1)` sequence `W₁`, a separating sequence `W₂` satisfying
`IsBigOUniform P W₂ ∧ ¬ IsLittleOUniform P W₂`, and an unbounded sequence `W₃` with
`¬ IsBigOUniform P W₃`. -/
theorem exists_isLittleOUniform_and_isBigOUniform_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (P : Bool → Measure (EuclideanSpace ℝ (Fin 2)))
        (W₁ W₂ W₃ : Bool → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        (∀ p, IsProbabilityMeasure (P p)) ∧
        (∀ p n, W₁ p n ≠ 0) ∧
        IsLittleOUniform P W₁ ∧
        IsBigOUniform P W₂ ∧ ¬ IsLittleOUniform P W₂ ∧
        ¬ IsBigOUniform P W₃ := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, toLp 2 ![1, 0], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let P : Bool → Measure (EuclideanSpace ℝ (Fin 2)) := fun b ↦
    if b then multivariateGaussian 0 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    else multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hP_prob (b : Bool) : IsProbabilityMeasure (P b) := by
    cases b <;> dsimp only [P] <;> infer_instance
  let e₀ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 0]
  let W₁ : Bool → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ n ω ↦ ((n : ℝ) + 1)⁻¹ • ω
  let W₂ : Bool → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ω ↦ ω
  let W₃ : Bool → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ n _ ↦ ((n : ℝ) + 1) • e₀
  have hW₁_ne (p : Bool) (n : ℕ) : W₁ p n ≠ 0 := by
    intro h0
    have hev := congrArg (fun f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ↦ f e₀ 0) h0
    simp only [W₁, Pi.zero_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, e₀,
      Matrix.cons_val_zero, mul_one] at hev
    linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
  have hcoord_mom (b : Bool) (j : Fin 2) :
      Integrable (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω j ^ 2) (P b) := by
    have hmem : MemLp (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω j) 2 (P b) := by
      cases b
      · have hmp := measurePreserving_eval_multivariateGaussian
          (μ := (0 : EuclideanSpace ℝ (Fin 2))) Matrix.PosSemidef.one (i := j)
        exact (memLp_id_gaussianReal 2).comp_measurePreserving hmp
      · have hmp := measurePreserving_eval_multivariateGaussian
          (μ := (0 : EuclideanSpace ℝ (Fin 2)))
          (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2)) (i := j)
        exact (memLp_id_gaussianReal 2).comp_measurePreserving hmp
    exact hmem.integrable_sq
  have hW₂_O : IsBigOUniform P W₂ := by
    refine (isBigOUniform_euclideanSpace_iff_coord W₂).mpr fun j ε hε ↦ ?_
    let C : ℝ := max (∫ ω, ω j ^ 2 ∂(P false)) (∫ ω, ω j ^ 2 ∂(P true))
    have hC_nn : 0 ≤ C := le_max_of_le_left (integral_nonneg fun _ ↦ sq_nonneg _)
    let M : ℝ := Real.sqrt ((C + 1) / ε) + 1
    refine ⟨M, by positivity, 0, fun n _ b ↦ ?_⟩
    have hM2 : (C + 1) / ε < M ^ 2 := by
      have hlt : Real.sqrt ((C + 1) / ε) < M := by dsimp only [M]; linarith
      have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hsub : {ω : EuclideanSpace ℝ (Fin 2) | M < |ω j|} ⊆ {ω | M ^ 2 ≤ ω j ^ 2} := by
      intro ω (hω : M < |ω j|)
      change M ^ 2 ≤ ω j ^ 2
      rw [← sq_abs (ω j)]
      exact pow_le_pow_left₀ (by positivity) hω.le 2
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω : EuclideanSpace ℝ (Fin 2) ↦ sq_nonneg (ω j)) (hcoord_mom b j) (M ^ 2)
    have hM2_pos : 0 < M ^ 2 := by positivity
    have hCb : ∫ ω, ω j ^ 2 ∂(P b) ≤ C := by
      cases b <;> [exact le_max_left _ _; exact le_max_right _ _]
    calc (P b).real {ω | M < ‖W₂ b n ω j‖}
        ≤ (P b).real {ω | M ^ 2 ≤ ω j ^ 2} := by
          simpa only [W₂, Real.norm_eq_abs] using measureReal_mono hsub
      _ ≤ (M ^ 2)⁻¹ * ∫ ω, ω j ^ 2 ∂(P b) := (le_inv_mul_iff₀ hM2_pos).mpr hmarkov
      _ ≤ (M ^ 2)⁻¹ * C := mul_le_mul_of_nonneg_left hCb (by positivity)
      _ < ε := by
          rw [inv_mul_lt_iff₀ hM2_pos]
          have h1 : C + 1 < M ^ 2 * ε := (div_lt_iff₀ hε).mp hM2
          linarith
  have hW₁_o : IsLittleOUniform P W₁ := by
    let c : Bool → ℕ → ℝ := fun _ n ↦ ((n : ℝ) + 1)⁻¹
    have hc : IsLittleOUniform P (fun p n _ ↦ c p n) := by
      refine isLittleOUniform_of_tendsto_zero P fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      refine ⟨N, fun n hn _ ↦ ?_⟩
      rw [Real.norm_of_nonneg (by dsimp [c]; positivity)]
      exact (inv_lt_comm₀ hε (by positivity)).mp
        (hN.trans_le ((by exact_mod_cast hn : (N : ℝ) ≤ (n : ℝ)).trans (by linarith)))
    exact hc.smul_isBigOUniform hW₂_O
  have hW₂_not_o : ¬ IsLittleOUniform P W₂ := by
    intro ho
    let δ₀ : ℝ := 1 - cdf (gaussianReal 0 1) 1
    have hδ₀_pos : 0 < δ₀ :=
      sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1)
    obtain ⟨N, hN⟩ := ho 1 one_pos δ₀ hδ₀_pos
    have hlt := hN N le_rfl false
    have hsub : {ω : EuclideanSpace ℝ (Fin 2) | 1 < ω 0} ⊆ {ω | 1 < ‖W₂ false N ω‖} :=
      fun ω (hω : 1 < ω 0) ↦ hω.trans_le ((le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ω 0))
    have heq0 : (P false).real {ω : EuclideanSpace ℝ (Fin 2) | 1 < ω 0} = δ₀ := by
      have hmp := measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 2))) Matrix.PosSemidef.one (i := (0 : Fin 2))
      have hmeas0 : Measurable (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 0) :=
        (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _) |>.measurable
      have hcompl : {ω : EuclideanSpace ℝ (Fin 2) | 1 < ω 0} =
          ((fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 0) ⁻¹' Set.Iic 1)ᶜ := by
        ext ω; simp [not_le]
      have hpre : (P false).real ((fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 0) ⁻¹' Set.Iic 1) =
          cdf (gaussianReal 0 1) 1 := by
        change (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).real
          ((fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 0) ⁻¹' Set.Iic 1) = _
        rw [Measure.real, ← Measure.map_apply hmeas0 measurableSet_Iic, hmp.map_eq,
          ← Measure.real]
        simp [cdf_eq_real]
      have hcompl_eq := measureReal_compl (μ := P false)
        (hmeas0 (measurableSet_Iic (a := (1 : ℝ))))
      rw [hcompl, hcompl_eq, hpre, probReal_univ]
    exact not_lt_of_ge (heq0.symm.trans_le (measureReal_mono hsub)) hlt
  have hW₃_not_O : ¬ IsBigOUniform P W₃ := by
    intro hO
    obtain ⟨M, _, N, hN⟩ := hO (1 / 2) (by norm_num)
    obtain ⟨K, hK⟩ := exists_nat_gt M
    let n : ℕ := max N K
    have hnorm : M < ‖W₃ false n 0‖ := by
      have he0 : ‖e₀‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
        simp [e₀, Fin.sum_univ_two]
      rw [show ‖W₃ false n 0‖ = (n : ℝ) + 1 by
        dsimp only [W₃]; rw [norm_smul, he0, mul_one, Real.norm_of_nonneg (by positivity)]]
      have hnK : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N K
      linarith
    have huniv : {ω : EuclideanSpace ℝ (Fin 2) | M < ‖W₃ false n ω‖} = Set.univ := by
      ext ω; simp [W₃, hnorm]
    have hlt := hN n (le_max_left N K) false
    rw [huniv, probReal_univ] at hlt
    linarith
  exact ⟨hnt, P, W₁, W₂, W₃, hP_prob, hW₁_ne, hW₁_o, hW₂_O, hW₂_not_o, hW₃_not_O⟩

end Witnesses

end Papers.arxiv_2308_09207
