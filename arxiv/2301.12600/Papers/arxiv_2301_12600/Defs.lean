module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake A. Soloff, Rina Foygel Barber, Rebecca
   Willett, "Bagging Provides Assumption-free Stability", arXiv:2301.12600 (v3),
   https://arxiv.org/abs/2301.12600. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions for Algorithmic Stability and Bagging

Core definitions for Jake A. Soloff, Rina Foygel Barber, and Rebecca Willett, *"Bagging Provides
Assumption-free Stability"*, `arXiv:2301.12600v3`.

## Main declarations

- `Papers.arxiv_2301_12600.unitUniform`: the uniform probability measure on `[0, 1]`.
- `Papers.arxiv_2301_12600.LearningAlg`: randomized learning algorithms mapping finite
  training datasets and an auxiliary uniform random seed `ξ ~ Unif([0, 1])` to predictors `𝒳 → ℝ`.
- `Papers.arxiv_2301_12600.bagDataset`, `Papers.arxiv_2301_12600.looDataset`,
  `Papers.arxiv_2301_12600.replaceOneDataset`: resampled, leave-one-out, and replace-one
  training datasets.
- `Papers.arxiv_2301_12600.IsWorstCaseStable`,
  `Papers.arxiv_2301_12600.IsAverageCaseStable`,
  `Papers.arxiv_2301_12600.IsLossAverageCaseStable`,
  `Papers.arxiv_2301_12600.IsScaleAverageCaseStable`,
  `Papers.arxiv_2301_12600.IsBaggingAverageCaseStable`: algorithmic stability notions.
- `Papers.arxiv_2301_12600.genericBagging`, `Papers.arxiv_2301_12600.derandBagging`: generic
  finite-`B` bagging and derandomized (`B → ∞`) bagging meta-algorithms.
- `Papers.arxiv_2301_12600.IsBaggingScaleAverageCaseStable`,
  `Papers.arxiv_2301_12600.IsBaggingExpectationStable`,
  `Papers.arxiv_2301_12600.IsRandomHypothesisStable`,
  `Papers.arxiv_2301_12600.IsReplaceOneHypothesisStable`: bagging stability predicates.

## Source correspondence

- `src/body.tex` (`\label{def:intro-stability}`,
  `\label{def:worst-case-stability}`, `\label{def:average-case-stability}`,
  `\label{alg:bagging}`, `\label{alg:bagging-derand}`, Section 2, Section 5.1, Section 5.3).
-/

public section

namespace Papers.arxiv_2301_12600

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

section SeedMeasure

/-- The uniform probability measure on `[0, 1]` used for auxiliary algorithm randomization. -/
noncomputable def unitUniform : Measure ℝ :=
  TauCeti.Probability.uniformMeasure 0 1

/-- Definitional equality for `unitUniform`. -/
theorem unitUniform_def : unitUniform = TauCeti.Probability.uniformMeasure 0 1 := by
  unfold unitUniform; rfl

/-- `unitUniform` is a probability measure. -/
instance instIsProbabilityMeasureUnitUniform : IsProbabilityMeasure unitUniform := by
  rw [unitUniform_def]
  infer_instance

end SeedMeasure

section Datasets

universe u v

variable {𝒳 : Type u} {𝒴 : Type v}

/-- A randomized learning algorithm taking a training dataset of arbitrary finite size `k`,
an auxiliary seed `ξ : ℝ`, and a test covariate `x : 𝒳` to a real-valued prediction. -/
abbrev LearningAlg (𝒳 : Type u) (𝒴 : Type v) : Type (max u v) :=
  ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → ℝ → 𝒳 → ℝ

/-- Subsample dataset `D_r = (Z_{i_1}, ..., Z_{i_m})` induced by a bag `r : List (Fin n)`. -/
def bagDataset {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (r : List (Fin n)) :
    Fin r.length → 𝒳 × 𝒴 :=
  fun j ↦ D r[j]

/-- Definitional equality for `bagDataset`. -/
theorem bagDataset_def {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (r : List (Fin n)) :
    bagDataset D r = fun j ↦ D r[j] := by
  unfold bagDataset; rfl

/-- Pointwise evaluation of `bagDataset`. -/
@[simp]
theorem bagDataset_apply {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (r : List (Fin n)) (j : Fin r.length) :
    bagDataset D r j = D r[j] := by
  unfold bagDataset; rfl

/-- Re-indexing `bagDataset` after permuting indices in the bag `r`. -/
theorem bagDataset_map_perm {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (r : List (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    ∃ e : Fin (r.map σ).length ≃ Fin r.length,
      ∀ j, bagDataset D (r.map σ) j = bagDataset (D ∘ σ) r (e j) := by
  refine ⟨Fin.castOrderIso (List.length_map σ) |>.toEquiv, fun j ↦ ?_⟩
  simp [bagDataset_apply]

/-- The order-preserving embedding `Fin (n - 1) → Fin n` skipping index `i : Fin n`. -/
def looIndex {n : ℕ} (i : Fin n) (j : Fin (n - 1)) : Fin n :=
  ⟨if j.1 < i.1 then j.1 else j.1 + 1, by
    have hj : j.1 < n - 1 := j.2
    have hi : i.1 < n := i.2
    split_ifs <;> omega⟩

/-- Definitional equality for `looIndex`. -/
theorem looIndex_def {n : ℕ} (i : Fin n) (j : Fin (n - 1)) :
    (looIndex i j).1 = if j.1 < i.1 then j.1 else j.1 + 1 := by
  unfold looIndex; rfl

/-- `looIndex i` never hits `i`. -/
@[simp]
theorem looIndex_ne {n : ℕ} (i : Fin n) (j : Fin (n - 1)) : looIndex i j ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  rw [looIndex_def] at hval
  split_ifs at hval <;> omega

/-- `looIndex i` is injective. -/
theorem looIndex_injective {n : ℕ} (i : Fin n) : Function.Injective (looIndex i) := by
  intro j₁ j₂ h
  have hval := congrArg Fin.val h
  rw [looIndex_def, looIndex_def] at hval
  ext
  split_ifs at hval <;> omega

/-- Left inverse to `looIndex i` on `k ≠ i`. -/
def looIndexInv {n : ℕ} (i k : Fin n) (hk : k ≠ i) : Fin (n - 1) :=
  ⟨if k.1 < i.1 then k.1 else k.1 - 1, by
    have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
    have hk_lt : k.1 < n := k.2
    have hi_lt : i.1 < n := i.2
    split_ifs <;> omega⟩

/-- `looIndexInv` is a right inverse to `looIndex` on `{k | k ≠ i}`. -/
@[simp]
theorem looIndex_looIndexInv {n : ℕ} {i k : Fin n} (hk : k ≠ i) :
    looIndex i (looIndexInv i k hk) = k := by
  ext
  rw [looIndex_def]
  unfold looIndexInv
  have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
  dsimp only
  split_ifs <;> omega

/-- `looIndexInv` is a left inverse to `looIndex`. -/
@[simp]
theorem looIndexInv_looIndex {n : ℕ} (i : Fin n) (j : Fin (n - 1)) :
    looIndexInv i (looIndex i j) (looIndex_ne i j) = j :=
  looIndex_injective i (looIndex_looIndexInv (looIndex_ne i j))

/-- Splitting a sum over `Fin n` at index `i` into `f i` plus the sum over `looIndex i`. -/
theorem add_sum_looIndex {M : Type*} [AddCommMonoid M] {n : ℕ} (i : Fin n) (f : Fin n → M) :
    f i + ∑ j : Fin (n - 1), f (looIndex i j) = ∑ k : Fin n, f k := by
  classical
  have hbij : Finset.univ.image (looIndex i) = Finset.univ.erase i := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    constructor
    · rintro ⟨j, rfl⟩
      exact looIndex_ne i j
    · intro hk
      exact ⟨looIndexInv i k hk, looIndex_looIndexInv hk⟩
  rw [← Finset.sum_image (f := f) (fun j₁ _ j₂ _ h ↦ looIndex_injective i h), hbij,
    Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]

/-- Leave-one-out dataset `D^{\setminus i} = (Z_j)_{j ≠ i}` of size `n - 1`. -/
def looDataset {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (i : Fin n) : Fin (n - 1) → 𝒳 × 𝒴 :=
  fun j ↦ D (looIndex i j)

/-- Definitional equality for `looDataset`. -/
theorem looDataset_def {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (i : Fin n) :
    looDataset D i = fun j ↦ D (looIndex i j) := by
  unfold looDataset; rfl

/-- Pointwise evaluation of `looDataset`. -/
@[simp]
theorem looDataset_apply {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (i : Fin n) (j : Fin (n - 1)) :
    looDataset D i j = D (looIndex i j) := by
  unfold looDataset; rfl

/-- Replace-one dataset `D^{(i)}` obtained by replacing entry `i` with `z'`. -/
def replaceOneDataset {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (i : Fin n) (z' : 𝒳 × 𝒴) :
    Fin n → 𝒳 × 𝒴 :=
  Function.update D i z'

/-- Definitional equality for `replaceOneDataset`. -/
theorem replaceOneDataset_def {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (i : Fin n) (z' : 𝒳 × 𝒴) :
    replaceOneDataset D i z' = Function.update D i z' := by
  unfold replaceOneDataset; rfl

/-- Pointwise evaluation of `replaceOneDataset`. -/
@[simp]
theorem replaceOneDataset_apply {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (i : Fin n) (z' : 𝒳 × 𝒴)
    (j : Fin n) :
    replaceOneDataset D i z' j = Function.update D i z' j := by
  unfold replaceOneDataset; rfl

/-- Removing index `i` from `replaceOneDataset D i z'` recovers `looDataset D i`. -/
@[simp]
theorem looDataset_replaceOneDataset {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (i : Fin n) (z' : 𝒳 × 𝒴) :
    looDataset (replaceOneDataset D i z') i = looDataset D i := by
  ext j <;> simp [looDataset_apply, replaceOneDataset_apply]

end Datasets

section AlgorithmProperties

universe u v

variable {𝒳 : Type u} {𝒴 : Type v}

/-- Condition that a learning algorithm outputs predictions in `[0, 1]`. -/
def IsBoundedAlg (A : LearningAlg 𝒳 𝒴) : Prop :=
  ∀ {k : ℕ} (D : Fin k → 𝒳 × 𝒴) (ξ : ℝ) (x : 𝒳), A D ξ x ∈ Set.Icc (0 : ℝ) 1

/-- Characterization of `IsBoundedAlg`. -/
theorem isBoundedAlg_iff (A : LearningAlg 𝒳 𝒴) :
    IsBoundedAlg A ↔
      ∀ {k : ℕ} (D : Fin k → 𝒳 × 𝒴) (ξ : ℝ) (x : 𝒳), 0 ≤ A D ξ x ∧ A D ξ x ≤ 1 :=
  Iff.rfl

/-- Nonnegativity of predictions from a `[0, 1]`-bounded algorithm. -/
theorem IsBoundedAlg.nonneg {A : LearningAlg 𝒳 𝒴} (hA : IsBoundedAlg A)
    {k : ℕ} (D : Fin k → 𝒳 × 𝒴) (ξ : ℝ) (x : 𝒳) : 0 ≤ A D ξ x :=
  (hA D ξ x).1

/-- Upper bound `≤ 1` for predictions from a `[0, 1]`-bounded algorithm. -/
theorem IsBoundedAlg.le_one {A : LearningAlg 𝒳 𝒴} (hA : IsBoundedAlg A)
    {k : ℕ} (D : Fin k → 𝒳 × 𝒴) (ξ : ℝ) (x : 𝒳) : A D ξ x ≤ 1 :=
  (hA D ξ x).2

/-- Any two predictions of a `[0, 1]`-bounded algorithm differ by at most `1`. -/
theorem IsBoundedAlg.abs_sub_le_one {A : LearningAlg 𝒳 𝒴} (hA : IsBoundedAlg A)
    {k₁ k₂ : ℕ} (D₁ : Fin k₁ → 𝒳 × 𝒴) (ξ₁ : ℝ) (x₁ : 𝒳)
    (D₂ : Fin k₂ → 𝒳 × 𝒴) (ξ₂ : ℝ) (x₂ : 𝒳) :
    |A D₁ ξ₁ x₁ - A D₂ ξ₂ x₂| ≤ 1 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [hA.nonneg D₁ ξ₁ x₁, hA.le_one D₁ ξ₁ x₁,
    hA.nonneg D₂ ξ₂ x₂, hA.le_one D₂ ξ₂ x₂]

/-- Measurability of a learning algorithm with respect to the random seed `ξ`. -/
def IsSeedMeasurable (A : LearningAlg 𝒳 𝒴) : Prop :=
  ∀ {k : ℕ} (D : Fin k → 𝒳 × 𝒴) (x : 𝒳), Measurable (fun ξ ↦ A D ξ x)

/-- Characterization of `IsSeedMeasurable`. -/
theorem isSeedMeasurable_iff (A : LearningAlg 𝒳 𝒴) :
    IsSeedMeasurable A ↔ ∀ {k : ℕ} (D : Fin k → 𝒳 × 𝒴) (x : 𝒳), Measurable (fun ξ ↦ A D ξ x) :=
  Iff.rfl

/-- Seed-wise integrability for a `[0, 1]`-bounded seed-measurable algorithm. -/
theorem IsBoundedAlg.integrable_seed {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {k : ℕ} (D : Fin k → 𝒳 × 𝒴) (x : 𝒳) :
    Integrable (fun ξ ↦ A D ξ x) unitUniform :=
  Integrable.of_mem_Icc 0 1 (hAm D x).aemeasurable (ae_of_all unitUniform fun ξ ↦ hAb D ξ x)

end AlgorithmProperties

section StabilityDefinitions

universe u v w

variable {𝒳 : Type u} {𝒴 : Type v}

/-- Worst-case `(ε, δ)`-stability with respect to a general seed space `(Ω, μ)`. -/
def IsWorstCaseStableOn {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → Ω → 𝒳 → ℝ) (n : ℕ) (ε δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (i : Fin n),
    μ.real {ω | ε < |A D ω x - A (looDataset D i) ω x|} ≤ δ

/-- Definitional characterization of `IsWorstCaseStableOn`. -/
theorem isWorstCaseStableOn_iff {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → Ω → 𝒳 → ℝ) (n : ℕ) (ε δ : ℝ) :
    IsWorstCaseStableOn μ A n ε δ ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (i : Fin n),
        μ.real {ω | ε < |A D ω x - A (looDataset D i) ω x|} ≤ δ :=
  Iff.rfl

/-- Worst-case `(ε, δ)`-stability of a randomized learning algorithm `A`. -/
def IsWorstCaseStable (A : LearningAlg 𝒳 𝒴) (n : ℕ) (ε δ : ℝ) : Prop :=
  IsWorstCaseStableOn unitUniform A n ε δ

/-- Definitional characterization of `IsWorstCaseStable`. -/
theorem isWorstCaseStable_iff (A : LearningAlg 𝒳 𝒴) (n : ℕ) (ε δ : ℝ) :
    IsWorstCaseStable A n ε δ ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (i : Fin n),
        unitUniform.real {ξ | ε < |A D ξ x - A (looDataset D i) ξ x|} ≤ δ :=
  Iff.rfl

/-- Average-case `(ε, δ)`-stability with respect to a general seed space `(Ω, μ)`. -/
def IsAverageCaseStableOn {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → Ω → 𝒳 → ℝ) (n : ℕ) (ε δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
    (n : ℝ)⁻¹ * ∑ i : Fin n, μ.real {ω | ε < |A D ω x - A (looDataset D i) ω x|} ≤ δ

/-- Definitional characterization of `IsAverageCaseStableOn`. -/
theorem isAverageCaseStableOn_iff {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → Ω → 𝒳 → ℝ) (n : ℕ) (ε δ : ℝ) :
    IsAverageCaseStableOn μ A n ε δ ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
        (n : ℝ)⁻¹ * ∑ i : Fin n, μ.real {ω | ε < |A D ω x - A (looDataset D i) ω x|} ≤ δ :=
  Iff.rfl

/-- Average-case `(ε, δ)`-stability of a randomized learning algorithm `A`. -/
def IsAverageCaseStable (A : LearningAlg 𝒳 𝒴) (n : ℕ) (ε δ : ℝ) : Prop :=
  IsAverageCaseStableOn unitUniform A n ε δ

/-- Definitional characterization of `IsAverageCaseStable`. -/
theorem isAverageCaseStable_iff (A : LearningAlg 𝒳 𝒴) (n : ℕ) (ε δ : ℝ) :
    IsAverageCaseStable A n ε δ ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          unitUniform.real {ξ | ε < |A D ξ x - A (looDataset D i) ξ x|} ≤ δ :=
  Iff.rfl

/-- Deterministic average-case `(ε, δ)`-stability. -/
def IsDetAverageCaseStable (F : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → 𝒳 → ℝ)
    (n : ℕ) (ε δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
    (n : ℝ)⁻¹ * ∑ i : Fin n, (if ε < |F D x - F (looDataset D i) x| then (1 : ℝ) else 0) ≤ δ

/-- Definitional characterization of `IsDetAverageCaseStable`. -/
theorem isDetAverageCaseStable_iff (F : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → 𝒳 → ℝ)
    (n : ℕ) (ε δ : ℝ) :
    IsDetAverageCaseStable F n ε δ ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (if ε < |F D x - F (looDataset D i) x| then (1 : ℝ) else 0) ≤ δ :=
  Iff.rfl

/-- For deterministic algorithms, `IsAverageCaseStable` coincides with `IsDetAverageCaseStable`. -/
theorem isAverageCaseStable_det_iff (F : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → 𝒳 → ℝ)
    (n : ℕ) (ε δ : ℝ) :
    IsAverageCaseStable (fun D _ x ↦ F D x) n ε δ ↔ IsDetAverageCaseStable F n ε δ := by
  rw [isAverageCaseStable_iff, isDetAverageCaseStable_iff]
  refine forall₂_congr fun D x ↦ ?_
  have hterm : ∀ i : Fin n,
      unitUniform.real {ξ : ℝ | ε < |F D x - F (looDataset D i) x|} =
        if ε < |F D x - F (looDataset D i) x| then (1 : ℝ) else 0 := by
    intro i
    split_ifs with h
    · have hs : {ξ : ℝ | ε < |F D x - F (looDataset D i) x|} = Set.univ :=
        Set.ext fun _ ↦ by simp [h]
      rw [hs, probReal_univ]
    · have hs : {ξ : ℝ | ε < |F D x - F (looDataset D i) x|} = ∅ :=
        Set.ext fun _ ↦ by simp [h]
      rw [hs, measureReal_empty]
  simp_rw [hterm]

/-- Data-dependent `(ε, δ, R)`-stability of a randomized algorithm `A`. -/
def IsScaleAverageCaseStable (A : LearningAlg 𝒳 𝒴) (n : ℕ)
    (R : (Fin n → 𝒳 × 𝒴) → 𝒳 → ℝ) (ε δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      unitUniform.real {ξ | ε * R D x < |A D ξ x - A (looDataset D i) ξ x|} ≤ δ

/-- Definitional characterization of `IsScaleAverageCaseStable`. -/
theorem isScaleAverageCaseStable_iff (A : LearningAlg 𝒳 𝒴) (n : ℕ)
    (R : (Fin n → 𝒳 × 𝒴) → 𝒳 → ℝ) (ε δ : ℝ) :
    IsScaleAverageCaseStable A n R ε δ ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          unitUniform.real {ξ | ε * R D x < |A D ξ x - A (looDataset D i) ξ x|} ≤ δ :=
  Iff.rfl

/-- For deterministic algorithms, `IsScaleAverageCaseStable` reduces to indicator averages. -/
theorem isScaleAverageCaseStable_det_iff (F : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → 𝒳 → ℝ)
    (n : ℕ) (R : (Fin n → 𝒳 × 𝒴) → 𝒳 → ℝ) (ε δ : ℝ) :
    IsScaleAverageCaseStable (fun D _ x ↦ F D x) n R ε δ ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (if ε * R D x < |F D x - F (looDataset D i) x| then (1 : ℝ) else 0) ≤ δ := by
  rw [isScaleAverageCaseStable_iff]
  refine forall₂_congr fun D x ↦ ?_
  have hterm : ∀ i : Fin n,
      unitUniform.real {ξ : ℝ | ε * R D x < |F D x - F (looDataset D i) x|} =
        if ε * R D x < |F D x - F (looDataset D i) x| then (1 : ℝ) else 0 := by
    intro i
    split_ifs with h
    · have hs : {ξ : ℝ | ε * R D x < |F D x - F (looDataset D i) x|} = Set.univ :=
        Set.ext fun _ ↦ by simp [h]
      rw [hs, probReal_univ]
    · have hs : {ξ : ℝ | ε * R D x < |F D x - F (looDataset D i) x|} = ∅ :=
        Set.ext fun _ ↦ by simp [h]
      rw [hs, measureReal_empty]
  simp_rw [hterm]

/-- Worst-case `(ε, δ)`-stability on `(Ω, μ)` implies average-case `(ε, δ)`-stability when
`0 < n`. -/
theorem IsWorstCaseStableOn.isAverageCaseStableOn {Ω : Type w} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → Ω → 𝒳 → ℝ} {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (h : IsWorstCaseStableOn μ A n ε δ) : IsAverageCaseStableOn μ A n ε δ := by
  rw [isAverageCaseStableOn_iff]
  intro D x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, μ.real {ω | ε < |A D ω x - A (looDataset D i) ω x|}
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, δ := by
        gcongr with i _
        exact (isWorstCaseStableOn_iff μ A n ε δ).mp h D x i
    _ = δ := by
        simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']

/-- Worst-case `(ε, δ)`-stability implies average-case `(ε, δ)`-stability when `0 < n`. -/
theorem IsWorstCaseStable.isAverageCaseStable {A : LearningAlg 𝒳 𝒴} {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (h : IsWorstCaseStable A n ε δ) : IsAverageCaseStable A n ε δ :=
  IsWorstCaseStableOn.isAverageCaseStableOn hn h

/-- Average-case `(ε, δ)`-stability with respect to a loss function `ℓ : ℝ → 𝒴 → ℝ`. -/
def IsLossAverageCaseStable (ℓ : ℝ → 𝒴 → ℝ) (A : LearningAlg 𝒳 𝒴) (n : ℕ) (ε δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴),
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      unitUniform.real {ξ | ε < |ℓ (A D ξ x) y - ℓ (A (looDataset D i) ξ x) y|} ≤ δ

/-- Definitional characterization of `IsLossAverageCaseStable`. -/
@[simp]
theorem isLossAverageCaseStable_iff (ℓ : ℝ → 𝒴 → ℝ) (A : LearningAlg 𝒳 𝒴) (n : ℕ) (ε δ : ℝ) :
    IsLossAverageCaseStable ℓ A n ε δ ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴),
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          unitUniform.real {ξ | ε < |ℓ (A D ξ x) y - ℓ (A (looDataset D i) ξ x) y|} ≤ δ :=
  Iff.rfl

/-- An `(ε, δ)`-stable algorithm is `(L * ε, δ)`-stable with respect to any loss function `ℓ`
that is `L`-Lipschitz (`0 < L`) in its first argument. -/
theorem IsAverageCaseStable.isLossAverageCaseStable {A : LearningAlg 𝒳 𝒴} {n : ℕ} {ε δ L : ℝ}
    (hL : 0 < L) {ℓ : ℝ → 𝒴 → ℝ}
    (hℓ : ∀ (u₁ u₂ : ℝ) (y : 𝒴), |ℓ u₁ y - ℓ u₂ y| ≤ L * |u₁ - u₂|)
    (hA : IsAverageCaseStable A n ε δ) :
    IsLossAverageCaseStable ℓ A n (L * ε) δ := by
  rw [isLossAverageCaseStable_iff]
  intro D x y
  refine le_trans ?_ ((isAverageCaseStable_iff A n ε δ).mp hA D x)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine measureReal_mono fun ξ hξ ↦ ?_
  change L * ε < _ at hξ
  change ε < _
  exact lt_of_mul_lt_mul_left (hξ.trans_le (hℓ _ _ y)) hL.le

/-- Counterexample to `(ε / L, δ)` loss stability scaling: on `𝒳 = ℝ`, `𝒴 = ℝ`, sample size
`n = 2`, `ε = 1`, `δ = 0`, and `L = 2`, there exist a `[0, 1]`-bounded seed-measurable
`(1, 0)`-stable algorithm `A` and a nonnegative `2`-Lipschitz loss `ℓ` for which `A` is not
`(1 / 2, 0)`-stable with respect to `ℓ`. -/
theorem not_isLossAverageCaseStable_div_lip :
    ∃ (A : LearningAlg ℝ ℝ) (ℓ : ℝ → ℝ → ℝ),
      IsBoundedAlg A ∧ IsSeedMeasurable A ∧
      (∀ u y, 0 ≤ ℓ u y) ∧
      (∀ u₁ u₂ y, |ℓ u₁ y - ℓ u₂ y| ≤ 2 * |u₁ - u₂|) ∧
      IsAverageCaseStable A 2 1 0 ∧
      ¬ IsLossAverageCaseStable ℓ A 2 (1 / 2) 0 := by
  let A : LearningAlg ℝ ℝ := fun {k} _ _ _ ↦ if k = 2 then 1 else 0
  let ℓ : ℝ → ℝ → ℝ := fun u _ ↦ 2 * |u|
  refine ⟨A, ℓ, ?_, ?_, fun u _ ↦ by positivity, fun u₁ u₂ _ ↦ ?_, ?_, ?_⟩
  · rw [isBoundedAlg_iff]; intro k _ _ _; dsimp [A]; split_ifs <;> norm_num
  · rw [isSeedMeasurable_iff]; intro k _ _; dsimp [A]; exact measurable_const
  · dsimp [ℓ]; rw [← mul_sub]
    exact (abs_mul 2 (|u₁| - |u₂|)).trans_le (by
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub u₁ u₂) zero_le_two)
  · rw [isAverageCaseStable_iff]; intro D x
    have hset : ∀ i : Fin 2,
        {ξ : ℝ | (1 : ℝ) < |A D ξ x - A (looDataset D i) ξ x|} = ∅ := fun _ ↦ by
      ext ξ; simp [A]
    simp [hset]
  · rw [isLossAverageCaseStable_iff]; push Not
    refine ⟨fun _ ↦ (0, 0), 0, 0, ?_⟩
    have hset : ∀ i : Fin 2,
        {ξ : ℝ | (1 / 2 : ℝ) <
          |ℓ (A (fun _ : Fin 2 ↦ ((0 : ℝ), (0 : ℝ))) ξ 0) 0 -
            ℓ (A (looDataset (fun _ : Fin 2 ↦ ((0 : ℝ), (0 : ℝ))) i) ξ 0) 0|} = Set.univ := by
      intro i; ext ξ; simp [A, ℓ]; norm_num
    simp_rw [hset, probReal_univ]
    norm_num

end StabilityDefinitions

section BaggingDefinitions

universe u v

variable {𝒳 : Type u} {𝒴 : Type v}

/-- Discrete measurable space on `List α` used for finite sequence resampling spaces. -/
@[instance_reducible, expose]
def listDiscreteMeasurableSpace {α : Type*} : MeasurableSpace (List α) := ⊤

attribute [local instance] listDiscreteMeasurableSpace

/-- Singletons are measurable on `List α` under the discrete measurable space. -/
local instance instMeasurableSingletonClassList {α : Type*} :
    MeasurableSingletonClass (List α) :=
  ⟨fun _ ↦ trivial⟩

/-- Sample space of `B` independent bags and `B` independent uniform seeds. -/
abbrev BaggingSample (n B : ℕ) : Type :=
  Fin B → List (Fin n) × ℝ

/-- Product probability measure on `BaggingSample n B` induced by resampling distribution `Q`. -/
noncomputable def baggingMeasure {n : ℕ} (Q : PMF (List (Fin n))) (B : ℕ) :
    Measure (BaggingSample n B) :=
  Measure.pi fun _ : Fin B ↦ Q.toMeasure.prod unitUniform

/-- Definitional equality for `baggingMeasure`. -/
theorem baggingMeasure_def {n : ℕ} (Q : PMF (List (Fin n))) (B : ℕ) :
    baggingMeasure Q B = Measure.pi fun _ : Fin B ↦ Q.toMeasure.prod unitUniform := by
  unfold baggingMeasure; rfl

/-- `baggingMeasure Q B` is a probability measure. -/
instance instIsProbabilityMeasureBaggingMeasure {n : ℕ} (Q : PMF (List (Fin n))) (B : ℕ) :
    IsProbabilityMeasure (baggingMeasure Q B) := by
  unfold baggingMeasure
  infer_instance

/-- Generic bagging `Ã_B` averaging `B` resampled fits. -/
noncomputable def genericBagging (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q : PMF (List (Fin n))) (B : ℕ) (D : Fin n → 𝒳 × 𝒴)
    (ω : BaggingSample n B) (x : 𝒳) : ℝ :=
  let _ := Q
  (B : ℝ)⁻¹ * ∑ b : Fin B, A (bagDataset D (ω b).1) (ω b).2 x

/-- Definitional equality for `genericBagging`. -/
theorem genericBagging_def (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q : PMF (List (Fin n))) (B : ℕ) (D : Fin n → 𝒳 × 𝒴) :
    genericBagging (A := A) Q B D =
      fun ω x ↦ (B : ℝ)⁻¹ * ∑ b : Fin B, A (bagDataset D (ω b).1) (ω b).2 x := by
  unfold genericBagging; rfl

/-- Pointwise evaluation of `genericBagging`. -/
@[simp]
theorem genericBagging_apply (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q : PMF (List (Fin n))) (B : ℕ) (D : Fin n → 𝒳 × 𝒴)
    (ω : BaggingSample n B) (x : 𝒳) :
    genericBagging (A := A) Q B D ω x =
      (B : ℝ)⁻¹ * ∑ b : Fin B, A (bagDataset D (ω b).1) (ω b).2 x := by
  unfold genericBagging; rfl

/-- Generic bagging preserves `[0, 1]`-boundedness for `B ≥ 1`. -/
theorem genericBagging_mem_Icc {A : LearningAlg 𝒳 𝒴} (hAb : IsBoundedAlg A)
    {n B : ℕ} (hB : 1 ≤ B) (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴)
    (ω : BaggingSample n B) (x : 𝒳) :
    genericBagging (A := A) Q B D ω x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [genericBagging_apply]
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hBpos.le)
      (Finset.sum_nonneg fun b _ ↦ hAb.nonneg _ _ _)
  · calc (B : ℝ)⁻¹ * ∑ b : Fin B, A (bagDataset D (ω b).1) (ω b).2 x
        ≤ (B : ℝ)⁻¹ * ∑ _b : Fin B, (1 : ℝ) := by
          gcongr with b _
          exact hAb.le_one _ _ _
      _ = 1 := by
          simp [inv_mul_cancel₀ hBpos.ne']

/-- Conditional expectation `ŷ^{(r)} = E_ξ[A(D_r; ξ)(x)]` over the random seed `ξ`. -/
noncomputable def derandCondExp (A : LearningAlg 𝒳 𝒴) {k : ℕ}
    (D : Fin k → 𝒳 × 𝒴) (x : 𝒳) : ℝ :=
  ∫ ξ, A D ξ x ∂unitUniform

/-- Definitional equality for `derandCondExp`. -/
theorem derandCondExp_def (A : LearningAlg 𝒳 𝒴) {k : ℕ} (D : Fin k → 𝒳 × 𝒴) (x : 𝒳) :
    derandCondExp (A := A) D x = ∫ ξ, A D ξ x ∂unitUniform := by
  unfold derandCondExp; rfl

/-- `derandCondExp` lies in `[0, 1]` when `A` is `[0, 1]`-bounded and seed-measurable. -/
theorem derandCondExp_mem_Icc {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {k : ℕ} (D : Fin k → 𝒳 × 𝒴) (x : 𝒳) :
    derandCondExp (A := A) D x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [derandCondExp_def]
  have hint := hAb.integrable_seed hAm D x
  constructor
  · exact integral_nonneg fun ξ ↦ hAb.nonneg D ξ x
  · calc ∫ ξ, A D ξ x ∂unitUniform
        ≤ ∫ _ξ, (1 : ℝ) ∂unitUniform :=
          integral_mono hint (integrable_const 1) (fun ξ ↦ hAb.le_one D ξ x)
      _ = 1 := by simp

/-- Derandomized bagging `Ã_∞` taking the full expectation over `r ~ Q` and `ξ ~ Unif([0, 1])`. -/
noncomputable def derandBagging (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) : ℝ :=
  ∑' r : List (Fin n), (Q r).toReal * derandCondExp (A := A) (bagDataset D r) x

/-- Definitional equality for `derandBagging`. -/
theorem derandBagging_def (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    derandBagging (A := A) Q D x =
      ∑' r : List (Fin n), (Q r).toReal * derandCondExp (A := A) (bagDataset D r) x := by
  unfold derandBagging; rfl

/-- Expressing `derandBagging` as a Lebesgue integral with respect to `Q.toMeasure`. -/
theorem derandBagging_eq_integral (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (hint : Integrable (fun r ↦ derandCondExp (A := A) (bagDataset D r) x) Q.toMeasure) :
    derandBagging (A := A) Q D x =
      ∫ r, derandCondExp (A := A) (bagDataset D r) x ∂Q.toMeasure := by
  rw [derandBagging_def, PMF.integral_eq_tsum Q _ hint]
  simp_rw [smul_eq_mul]

/-- Integrability of `r ↦ derandCondExp A (bagDataset D r) x` under `Q.toMeasure` when `A` is
`[0, 1]`-bounded and seed-measurable. -/
theorem integrable_derandCondExp {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    Integrable (fun r ↦ derandCondExp (A := A) (bagDataset D r) x) Q.toMeasure :=
  Integrable.of_mem_Icc 0 1 Measurable.of_discrete.aemeasurable
    (ae_of_all Q.toMeasure fun r ↦ derandCondExp_mem_Icc hAb hAm (bagDataset D r) x)

/-- `derandBagging` lies in `[0, 1]` when `A` is `[0, 1]`-bounded and seed-measurable. -/
theorem derandBagging_mem_Icc {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    derandBagging (A := A) Q D x ∈ Set.Icc (0 : ℝ) 1 := by
  have hint := integrable_derandCondExp hAb hAm Q D x
  rw [derandBagging_eq_integral A Q D x hint]
  constructor
  · exact integral_nonneg fun r ↦ (derandCondExp_mem_Icc hAb hAm (bagDataset D r) x).1
  · calc ∫ r, derandCondExp (A := A) (bagDataset D r) x ∂Q.toMeasure
        ≤ ∫ _r, (1 : ℝ) ∂Q.toMeasure :=
          integral_mono hint (integrable_const 1)
            (fun r ↦ (derandCondExp_mem_Icc hAb hAm (bagDataset D r) x).2)
      _ = 1 := by simp

end BaggingDefinitions

section BaggingStabilityPredicates

universe u v

variable {𝒳 : Type u} {𝒴 : Type v}

attribute [local instance] listDiscreteMeasurableSpace

/-- Average-case `(ε, δ)`-stability of generic bagging `Ã_B` comparing `(D, Q_n)` against
`(D^{\setminus i}, Q_{n-1})`. -/
def IsBaggingAverageCaseStable (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    (B : ℕ) (ε δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((baggingMeasure Q_n B).prod (baggingMeasure Q_prev B)).real
        {ω : BaggingSample n B × BaggingSample (n - 1) B |
          ε < |genericBagging (A := A) Q_n B D ω.1 x -
            genericBagging (A := A) Q_prev B (looDataset D i) ω.2 x|} ≤ δ

/-- Definitional characterization of `IsBaggingAverageCaseStable`. -/
theorem isBaggingAverageCaseStable_iff (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    (B : ℕ) (ε δ : ℝ) :
    IsBaggingAverageCaseStable A Q_n Q_prev B ε δ ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((baggingMeasure Q_n B).prod (baggingMeasure Q_prev B)).real
            {ω : BaggingSample n B × BaggingSample (n - 1) B |
              ε < |genericBagging (A := A) Q_n B D ω.1 x -
                genericBagging (A := A) Q_prev B (looDataset D i) ω.2 x|} ≤ δ :=
  Iff.rfl

/-- Data-dependent `(ε, δ, R)`-stability of generic bagging `Ã_B`. -/
def IsBaggingScaleAverageCaseStable (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    (B : ℕ) (R : (Fin n → 𝒳 × 𝒴) → 𝒳 → ℝ) (ε δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((baggingMeasure Q_n B).prod (baggingMeasure Q_prev B)).real
        {ω : BaggingSample n B × BaggingSample (n - 1) B |
          ε * R D x < |genericBagging (A := A) Q_n B D ω.1 x -
            genericBagging (A := A) Q_prev B (looDataset D i) ω.2 x|} ≤ δ

/-- Definitional characterization of `IsBaggingScaleAverageCaseStable`. -/
theorem isBaggingScaleAverageCaseStable_iff (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    (B : ℕ) (R : (Fin n → 𝒳 × 𝒴) → 𝒳 → ℝ) (ε δ : ℝ) :
    IsBaggingScaleAverageCaseStable A Q_n Q_prev B R ε δ ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((baggingMeasure Q_n B).prod (baggingMeasure Q_prev B)).real
            {ω : BaggingSample n B × BaggingSample (n - 1) B |
              ε * R D x < |genericBagging (A := A) Q_n B D ω.1 x -
                genericBagging (A := A) Q_prev B (looDataset D i) ω.2 x|} ≤ δ :=
  Iff.rfl

/-- Average-case stability in expectation at level `β`. -/
def IsBaggingExpectationStable (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    (B : ℕ) (β : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      ∫ ω : BaggingSample n B × BaggingSample (n - 1) B,
        |genericBagging (A := A) Q_n B D ω.1 x -
          genericBagging (A := A) Q_prev B (looDataset D i) ω.2 x|
        ∂((baggingMeasure Q_n B).prod (baggingMeasure Q_prev B)) ≤ β

/-- Definitional characterization of `IsBaggingExpectationStable`. -/
theorem isBaggingExpectationStable_iff (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    (B : ℕ) (β : ℝ) :
    IsBaggingExpectationStable A Q_n Q_prev B β ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ ω : BaggingSample n B × BaggingSample (n - 1) B,
            |genericBagging (A := A) Q_n B D ω.1 x -
              genericBagging (A := A) Q_prev B (looDataset D i) ω.2 x|
            ∂((baggingMeasure Q_n B).prod (baggingMeasure Q_prev B)) ≤ β :=
  Iff.rfl

/-- Random hypothesis stability at level `β` with respect to loss `ℓ` and data distribution `P`. -/
def IsRandomHypothesisStable [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (P : Measure (𝒳 × 𝒴)) (ℓ : ℝ → 𝒴 → ℝ)
    (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    (B : ℕ) (β : ℝ) : Prop :=
  ∀ i : Fin n,
    ∫ p : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample (n - 1) B),
      |ℓ (genericBagging (A := A) Q_n B (fun j : Fin n ↦ p.1 (Fin.castSucc j)) p.2.1
          (p.1 (Fin.last n)).1) (p.1 (Fin.last n)).2 -
       ℓ (genericBagging (A := A) Q_prev B
          (looDataset (fun j : Fin n ↦ p.1 (Fin.castSucc j)) i) p.2.2
          (p.1 (Fin.last n)).1) (p.1 (Fin.last n)).2|
      ∂((Measure.pi fun _ : Fin (n + 1) ↦ P).prod
        ((baggingMeasure Q_n B).prod (baggingMeasure Q_prev B))) ≤ β

/-- Definitional characterization of `IsRandomHypothesisStable`. -/
theorem isRandomHypothesisStable_iff [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (P : Measure (𝒳 × 𝒴)) (ℓ : ℝ → 𝒴 → ℝ)
    (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    (B : ℕ) (β : ℝ) :
    IsRandomHypothesisStable P ℓ A Q_n Q_prev B β ↔
      ∀ i : Fin n,
        ∫ p : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample (n - 1) B),
          |ℓ (genericBagging (A := A) Q_n B (fun j : Fin n ↦ p.1 (Fin.castSucc j)) p.2.1
              (p.1 (Fin.last n)).1) (p.1 (Fin.last n)).2 -
           ℓ (genericBagging (A := A) Q_prev B
              (looDataset (fun j : Fin n ↦ p.1 (Fin.castSucc j)) i) p.2.2
              (p.1 (Fin.last n)).1) (p.1 (Fin.last n)).2|
          ∂((Measure.pi fun _ : Fin (n + 1) ↦ P).prod
            ((baggingMeasure Q_n B).prod (baggingMeasure Q_prev B))) ≤ β :=
  Iff.rfl

/-- Random replace-one hypothesis stability at level `β` with respect to loss `ℓ` and data
distribution `P`. -/
def IsReplaceOneHypothesisStable [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (P : Measure (𝒳 × 𝒴)) (ℓ : ℝ → 𝒴 → ℝ)
    (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (B : ℕ) (β : ℝ) : Prop :=
  ∀ (i : Fin n) (x : 𝒳) (y : 𝒴),
    ∫ p : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample n B),
      |ℓ (genericBagging (A := A) Q_n B (fun j : Fin n ↦ p.1 (Fin.castSucc j)) p.2.1 x) y -
       ℓ (genericBagging (A := A) Q_n B
          (replaceOneDataset (fun j : Fin n ↦ p.1 (Fin.castSucc j)) i
            (p.1 (Fin.last n))) p.2.2 x) y|
      ∂((Measure.pi fun _ : Fin (n + 1) ↦ P).prod
        ((baggingMeasure Q_n B).prod (baggingMeasure Q_n B))) ≤ β

/-- Definitional characterization of `IsReplaceOneHypothesisStable`. -/
theorem isReplaceOneHypothesisStable_iff [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (P : Measure (𝒳 × 𝒴)) (ℓ : ℝ → 𝒴 → ℝ)
    (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (B : ℕ) (β : ℝ) :
    IsReplaceOneHypothesisStable P ℓ A Q_n B β ↔
      ∀ (i : Fin n) (x : 𝒳) (y : 𝒴),
        ∫ p : (Fin (n + 1) → 𝒳 × 𝒴) × (BaggingSample n B × BaggingSample n B),
          |ℓ (genericBagging (A := A) Q_n B (fun j : Fin n ↦ p.1 (Fin.castSucc j)) p.2.1 x) y -
           ℓ (genericBagging (A := A) Q_n B
              (replaceOneDataset (fun j : Fin n ↦ p.1 (Fin.castSucc j)) i
                (p.1 (Fin.last n))) p.2.2 x) y|
          ∂((Measure.pi fun _ : Fin (n + 1) ↦ P).prod
            ((baggingMeasure Q_n B).prod (baggingMeasure Q_n B))) ≤ β :=
  Iff.rfl

end BaggingStabilityPredicates

end Papers.arxiv_2301_12600
