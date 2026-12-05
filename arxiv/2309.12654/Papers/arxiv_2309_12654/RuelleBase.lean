module

/- Source paper attribution (adapted work):
   Adapted from: Gabriela Ileana Sebe, Dan Lascu, and Bilel Selmi,
   "On the Extreme Value Behavior of vartheta-Expansions" (preprint TeX:
   "Some extreme value theory for theta-expansions", G. I. Sebe and D. Lascu),
   arXiv:2309.12654, https://arxiv.org/abs/2309.12654.
   Copyright (c) 2023-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Probability.CentralLimitTheorem.PsiMixingBlocking
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Papers.arxiv_2309_12654.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# $\psi$-Mixing Setup, Stationary Digit Tail Laws, and $\theta$-Ruelle Operator Foundations

This module formalizes Definition 4.1, Lemma 4.2, and the foundational definitions, contraction-rate
bounds, and $C^2[0, \theta]$ regularity preservation for Lemma 4.2a of the source preprint on
$\theta$-expansions ($\theta = m^{-1/2}$, $1 \le m$). The full $C^2$ contraction proof for
Lemma 4.2a is completed in `Papers/arxiv-2309.12654/RuelleOperator.lean`.

## Main declarations (in `Papers.«arxiv-2309.12654».ThetaExpansion`)

- `thetaPastSigma`,
  `thetaPastSigma_le`,
  `thetaFutureSigma`,
  `thetaFutureSigma_le`,
  `IsPaperPsiMixing`,
  `IsPaperPsiMixing.isPsiMixing`,
  `IsPaperPsiMixing.of_isPsiMixing`,
  `isPaperPsiMixing_iff_isPsiMixing`.
- `thetaDigitTailProb`,
  `thetaDigitTailProb_pos`,
  `thetaDigitTailProb_le`,
  `le_thetaDigitTailProb`,
  `one_sub_inv_two_mul_div_le_thetaDigitTailProb`,
  `thetaGaussMeasure_real_thetaDigit_ge`,
  `thetaGaussMeasure_real_thetaDigit_ge_univ`.
- `thetaRuelleRate`,
  `thetaRuelleRate_pos`,
  `thetaRuelleRate_lt_one`,
  `thetaTransferWeight`,
  `thetaRuelleOp`,
  `thetaRuelleAux`,
  `contDiffOn_thetaRuelleOp`,
  `thetaRuelleAux_thetaRuelleOp`,
  `contDiffOn_iterate_thetaRuelleOp`.

## Source correspondence

- Source preprint (`main.tex`, Section 4):
  - Definition 4.1 (`def.4.1`): `thetaPastSigma`,
    `thetaFutureSigma`,
    `IsPaperPsiMixing`,
    `IsPaperPsiMixing.isPsiMixing`.
  - Lemma 4.2 (`lema4.2`): `thetaDigitTailProb`,
    `thetaGaussMeasure_real_thetaDigit_ge`.
  - Lemma 4.2a (`lema4.2a`, equations `(4.001)`, `(4.02)`):
    `thetaRuelleRate`,
    `thetaTransferWeight`,
    `thetaRuelleOp`,
    `thetaRuelleAux`,
    `contDiffOn_thetaRuelleOp`,
    `thetaRuelleAux_thetaRuelleOp`.

-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology symmDiff

namespace Papers.arxiv_2309_12654.ThetaExpansion

/-! ### 1. Digit $\sigma$-Algebras and $\psi$-Mixing (Definition 4.1) -/

section PsiMixing

private lemma measurable_natCast_thetaDigit (m n : ℕ) :
    Measurable (fun x : ℝ ↦ (thetaDigit m x n : ℝ)) :=
  (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_thetaDigit m n)

/-- Past digit $\sigma$-algebra $\mathcal{B}_1^k = \sigma(a_1, \dots, a_k)$ on `ℝ` for parameter
`m`. -/
@[instance_reducible]
noncomputable def thetaPastSigma (m k : ℕ) : MeasurableSpace ℝ :=
  ⨆ i : Fin k, MeasurableSpace.comap (fun x : ℝ ↦ (thetaDigit m x (i.1 + 1) : ℝ)) inferInstance

/-- Definitional unfolding of `thetaPastSigma`. -/
theorem thetaPastSigma_def (m k : ℕ) :
    thetaPastSigma m k =
      ⨆ i : Fin k,
        MeasurableSpace.comap (fun x : ℝ ↦ (thetaDigit m x (i.1 + 1) : ℝ)) inferInstance := rfl

/-- Future digit $\sigma$-algebra $\mathcal{B}_k^\infty = \sigma(a_k, a_{k+1}, \dots)$ on `ℝ` for
parameter `m`. -/
@[instance_reducible]
noncomputable def thetaFutureSigma (m k : ℕ) : MeasurableSpace ℝ :=
  ⨆ j : ℕ, MeasurableSpace.comap (fun x : ℝ ↦ (thetaDigit m x (k + j) : ℝ)) inferInstance

/-- Definitional unfolding of `thetaFutureSigma`. -/
theorem thetaFutureSigma_def (m k : ℕ) :
    thetaFutureSigma m k =
      ⨆ j : ℕ, MeasurableSpace.comap (fun x : ℝ ↦ (thetaDigit m x (k + j) : ℝ)) inferInstance :=
  rfl

/-- `thetaPastSigma m k` is contained in the Borel $\sigma$-algebra on `ℝ`. -/
theorem thetaPastSigma_le (m k : ℕ) : thetaPastSigma m k ≤ (inferInstance : MeasurableSpace ℝ) :=
  iSup_le fun i ↦ (measurable_natCast_thetaDigit m (i.1 + 1)).comap_le

/-- `thetaFutureSigma m k` is contained in the Borel $\sigma$-algebra on `ℝ`. -/
theorem thetaFutureSigma_le (m k : ℕ) :
    thetaFutureSigma m k ≤ (inferInstance : MeasurableSpace ℝ) :=
  iSup_le fun j ↦ (measurable_natCast_thetaDigit m (k + j)).comap_le

/-- Monotonicity of `thetaPastSigma m k` in `k`. -/
theorem thetaPastSigma_mono {m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    thetaPastSigma m k₁ ≤ thetaPastSigma m k₂ := by
  rw [thetaPastSigma_def, thetaPastSigma_def]
  exact iSup_le fun i ↦ le_iSup_of_le ⟨i.1, lt_of_lt_of_le i.2 hk⟩ le_rfl

/-- Antitonicity of `thetaFutureSigma m k` in `k`. -/
theorem thetaFutureSigma_anti {m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    thetaFutureSigma m k₂ ≤ thetaFutureSigma m k₁ := by
  rw [thetaFutureSigma_def, thetaFutureSigma_def]
  refine iSup_le fun j ↦ ?_
  have hle := le_iSup (fun r : ℕ ↦
    MeasurableSpace.comap (fun x : ℝ ↦ (thetaDigit m x (k₁ + r) : ℝ)) inferInstance)
    (k₂ - k₁ + j)
  rwa [show k₁ + (k₂ - k₁ + j) = k₂ + j by omega] at hle

/-- Identification of `thetaPastSigma m k` with `blockSigma` on `Set.Iio k`. -/
theorem thetaPastSigma_eq_blockSigma_Iio (m k : ℕ) :
    thetaPastSigma m k =
      TauCeti.Probability.blockSigma (fun i x ↦ (thetaDigit m x (i + 1) : ℝ)) (Set.Iio k) := by
  rw [thetaPastSigma_def, TauCeti.Probability.blockSigma_def]
  exact le_antisymm (iSup_le fun i ↦ le_iSup₂_of_le i.1 (Set.mem_Iio.mpr i.2) le_rfl)
    (iSup₂_le fun i hi ↦ le_iSup_of_le (⟨i, Set.mem_Iio.mp hi⟩ : Fin k) le_rfl)

/-- Identification of `thetaFutureSigma m k` with `blockSigma` on `Set.Ici (k - 1)` for `1 ≤ k`. -/
theorem thetaFutureSigma_eq_blockSigma_Ici {m k : ℕ} (hk : 1 ≤ k) :
    thetaFutureSigma m k =
      TauCeti.Probability.blockSigma (fun i x ↦ (thetaDigit m x (i + 1) : ℝ))
        (Set.Ici (k - 1)) := by
  rw [thetaFutureSigma_def, TauCeti.Probability.blockSigma_def]
  refine le_antisymm (iSup_le fun j ↦ ?_) (iSup₂_le fun i hi ↦ ?_)
  · have hmem : k - 1 + j ∈ Set.Ici (k - 1) := Set.mem_Ici.mpr (Nat.le_add_right _ _)
    have heq : (k - 1 + j) + 1 = k + j := by omega
    refine (le_iSup (fun r ↦ ⨆ (_ : r ∈ Set.Ici (k - 1)), MeasurableSpace.comap
      (fun x : ℝ ↦ (thetaDigit m x (r + 1) : ℝ)) inferInstance) (k - 1 + j)).trans' ?_
    refine (le_iSup (fun (_ : k - 1 + j ∈ Set.Ici (k - 1)) ↦ MeasurableSpace.comap
      (fun x : ℝ ↦ (thetaDigit m x ((k - 1 + j) + 1) : ℝ)) inferInstance) hmem).trans' ?_
    rw [heq]
  · have hi' : k - 1 ≤ i := Set.mem_Ici.mp hi
    simpa only [show k + (i - (k - 1)) = i + 1 by omega] using le_iSup (fun j ↦
      MeasurableSpace.comap (fun x : ℝ ↦ (thetaDigit m x (k + j) : ℝ)) inferInstance)
      (i - (k - 1))

/-- Multiplicative $\psi$-mixing in the sense of Definition 4.1: `ψ n → 0` as `n → ∞`, and for
all `k ≥ 1`, `n ≥ 1`, past `A ∈ σ(ξ_1, ..., ξ_k)`, and future `B ∈ σ(ξ_{k+n}, ...)`,
`|μ.real (A ∩ B) - μ.real A * μ.real B| ≤ ψ n * μ.real A * μ.real B`. -/
def IsPaperPsiMixing {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ξ : ℕ → X → ℝ) (ψ : ℕ → ℝ) : Prop :=
  Tendsto ψ atTop (𝓝 0) ∧
    ∀ ⦃k n : ℕ⦄, 1 ≤ k → 1 ≤ n →
      ∀ ⦃A B : Set X⦄,
        MeasurableSet[⨆ i : Fin k, MeasurableSpace.comap (ξ (i.1 + 1)) inferInstance] A →
        MeasurableSet[⨆ j : ℕ, MeasurableSpace.comap (ξ (k + n + j)) inferInstance] B →
        |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ ψ n * μ.real A * μ.real B

/-- Definitional unfolding of `IsPaperPsiMixing`. -/
theorem isPaperPsiMixing_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ξ : ℕ → X → ℝ) (ψ : ℕ → ℝ) :
    IsPaperPsiMixing μ ξ ψ =
      (Tendsto ψ atTop (𝓝 0) ∧
        ∀ ⦃k n : ℕ⦄, 1 ≤ k → 1 ≤ n →
          ∀ ⦃A B : Set X⦄,
            MeasurableSet[⨆ i : Fin k, MeasurableSpace.comap (ξ (i.1 + 1)) inferInstance] A →
            MeasurableSet[⨆ j : ℕ, MeasurableSpace.comap (ξ (k + n + j)) inferInstance] B →
            |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ ψ n * μ.real A * μ.real B) := rfl

/-- Equivalence characterization of `IsPaperPsiMixing`. -/
@[simp, grind =]
theorem isPaperPsiMixing_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ξ : ℕ → X → ℝ} {ψ : ℕ → ℝ} :
    IsPaperPsiMixing μ ξ ψ ↔
      Tendsto ψ atTop (𝓝 0) ∧
        ∀ ⦃k n : ℕ⦄, 1 ≤ k → 1 ≤ n →
          ∀ ⦃A B : Set X⦄,
            MeasurableSet[⨆ i : Fin k, MeasurableSpace.comap (ξ (i.1 + 1)) inferInstance] A →
            MeasurableSet[⨆ j : ℕ, MeasurableSpace.comap (ξ (k + n + j)) inferInstance] B →
            |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ ψ n * μ.real A * μ.real B := Iff.rfl

/-- Forward bridge from `IsPaperPsiMixing` to `ProbabilityTheory.IsPsiMixing`. -/
theorem IsPaperPsiMixing.isPsiMixing {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ξ : ℕ → X → ℝ} {ψ : ℕ → ℝ} (hmix : IsPaperPsiMixing μ ξ ψ) :
    ProbabilityTheory.IsPsiMixing (fun i x ↦ ξ (i + 1) x) μ ψ := by
  rw [ProbabilityTheory.isPsiMixing_iff]
  intro a b c d _ hbc _ A B hA hB
  let k : ℕ := b + 1
  let n : ℕ := c - b
  have hpast :
      TauCeti.Probability.blockSigma (fun i x ↦ ξ (i + 1) x) (Set.Icc a b) ≤
        ⨆ i : Fin k, MeasurableSpace.comap (ξ (i.1 + 1)) inferInstance := by
    rw [TauCeti.Probability.blockSigma_le_iff]; intro i hi
    exact Measurable.of_comap_le (le_iSup
      (fun j : Fin k ↦ MeasurableSpace.comap (ξ (j.1 + 1)) inferInstance)
      ⟨i, by simp only [Set.mem_Icc] at hi; omega⟩)
  have hfuture :
      TauCeti.Probability.blockSigma (fun i x ↦ ξ (i + 1) x) (Set.Icc c d) ≤
        ⨆ j : ℕ, MeasurableSpace.comap (ξ (k + n + j)) inferInstance := by
    rw [TauCeti.Probability.blockSigma_le_iff]; intro i hi
    have hci : c ≤ i := (Set.mem_Icc.mp hi).1
    refine Measurable.of_comap_le ?_
    simpa only [show k + n + (i - c) = i + 1 by omega] using le_iSup
      (fun j : ℕ ↦ MeasurableSpace.comap (ξ (k + n + j)) inferInstance) (i - c)
  exact hmix.2 (by omega) (by omega) (hpast A hA) (hfuture B hB)

private lemma tailSigma_eq_generateFrom_blockRing {X : Type*} (ξ : ℕ → X → ℝ) (k n : ℕ)
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (⨆ j : ℕ, MeasurableSpace.comap (ξ (k + n + j)) inferInstance) =
      MeasurableSpace.generateFrom
        {S : Set X | ∃ d : ℕ, k + n - 1 ≤ d ∧
          MeasurableSet[TauCeti.Probability.blockSigma (fun i x ↦ ξ (i + 1) x)
            (Set.Icc (k + n - 1) d)] S} := by
  let c : ℕ := k + n - 1; let Z : ℕ → X → ℝ := fun i x ↦ ξ (i + 1) x
  refine le_antisymm (iSup_le fun j ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
  · have hcomap : MeasurableSpace.comap (ξ (k + n + j)) inferInstance ≤
        TauCeti.Probability.blockSigma Z (Set.Icc c (c + j)) := by
      simpa only [Z, show k + n + j = (c + j) + 1 by omega] using
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
          (Set.mem_Icc.mpr ⟨Nat.le_add_right _ _, le_rfl⟩)).comap_le
    exact hcomap.trans fun S hS ↦
      MeasurableSpace.measurableSet_generateFrom ⟨c + j, Nat.le_add_right _ _, hS⟩
  · rintro S ⟨d, _, hS⟩
    refine (TauCeti.Probability.blockSigma_le_iff.mpr fun i hi ↦ ?_) S hS
    have hci : c ≤ i := (Set.mem_Icc.mp hi).1
    refine Measurable.of_comap_le ?_
    simpa only [Z, show k + n + (i - c) = i + 1 by omega] using le_iSup
      (fun j : ℕ ↦ MeasurableSpace.comap (ξ (k + n + j)) inferInstance) (i - c)

private lemma isSetRing_finiteFutureBlocks {X : Type*} (ξ : ℕ → X → ℝ) (c : ℕ) :
    IsSetRing {S : Set X | ∃ d : ℕ, c ≤ d ∧
      MeasurableSet[TauCeti.Probability.blockSigma (fun i x ↦ ξ (i + 1) x) (Set.Icc c d)] S} := by
  let Z : ℕ → X → ℝ := fun i x ↦ ξ (i + 1) x
  refine ⟨⟨c, le_rfl, @MeasurableSet.empty X (TauCeti.Probability.blockSigma Z (Set.Icc c c))⟩, ?_,
    ?_⟩
  · rintro S T ⟨d₁, hc₁, hS⟩ ⟨d₂, _, hT⟩
    exact ⟨max d₁ d₂, hc₁.trans (le_max_left _ _),
      (TauCeti.Probability.blockSigma_mono (Z := Z) (Set.Icc_subset_Icc_right (le_max_left d₁ d₂))
        S hS).union (TauCeti.Probability.blockSigma_mono (Z := Z)
        (Set.Icc_subset_Icc_right (le_max_right d₁ d₂)) T hT)⟩
  · rintro S T ⟨d₁, hc₁, hS⟩ ⟨d₂, _, hT⟩
    exact ⟨max d₁ d₂, hc₁.trans (le_max_left _ _),
      (TauCeti.Probability.blockSigma_mono (Z := Z) (Set.Icc_subset_Icc_right (le_max_left d₁ d₂))
        S hS).diff (TauCeti.Probability.blockSigma_mono (Z := Z)
        (Set.Icc_subset_Icc_right (le_max_right d₁ d₂)) T hT)⟩

private lemma abs_measureReal_sub_le_symmDiff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (s t : Set X) :
    |μ.real s - μ.real t| ≤ μ.real (s ∆ t) := by
  rw [abs_sub_le_iff]; simp only [measureReal_def]; refine ⟨?_, ?_⟩
  · have h1 := ENNReal.toReal_mono (measure_ne_top μ _)
      (le_measure_symmDiff (μ := μ) (s₁ := s) (s₂ := t))
    linarith [ENNReal.le_toReal_sub (measure_ne_top μ t) (a := μ s)]
  · have h1 := ENNReal.toReal_mono (measure_ne_top μ _)
      (le_measure_symmDiff (μ := μ) (s₁ := t) (s₂ := s))
    rw [symmDiff_comm] at h1
    linarith [ENNReal.le_toReal_sub (measure_ne_top μ s) (a := μ t)]

/-- Converse bridge: under `[IsFiniteMeasure μ]`, measurability of coordinates, and `ψ n → 0`,
`ProbabilityTheory.IsPsiMixing` for the 0-indexed shift implies `IsPaperPsiMixing`. -/
theorem IsPaperPsiMixing.of_isPsiMixing {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ξ : ℕ → X → ℝ} {ψ : ℕ → ℝ}
    (hξ : ∀ n, 1 ≤ n → Measurable (ξ n)) (hψ : Tendsto ψ atTop (𝓝 0))
    (hmix : ProbabilityTheory.IsPsiMixing (fun i x ↦ ξ (i + 1) x) μ ψ) :
    IsPaperPsiMixing μ ξ ψ := by
  rw [isPaperPsiMixing_iff]; refine ⟨hψ, fun k n hk hn A B hA hB ↦ ?_⟩
  let Z : ℕ → X → ℝ := fun i x ↦ ξ (i + 1) x; let c : ℕ := k + n - 1
  have hA' : MeasurableSet[TauCeti.Probability.blockSigma Z (Set.Icc 0 (k - 1))] A :=
    (iSup_le fun i ↦ (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
      (Set.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)).comap_le) A hA
  have hmTail_le : (⨆ j : ℕ, MeasurableSpace.comap (ξ (k + n + j)) inferInstance) ≤ mX :=
    iSup_le fun j ↦ (hξ (k + n + j) (by omega)).comap_le
  let C : Set (Set X) :=
    {S : Set X | ∃ d : ℕ, c ≤ d ∧ MeasurableSet[TauCeti.Probability.blockSigma Z (Set.Icc c d)] S}
  have hgen := tailSigma_eq_generateFrom_blockRing ξ k n hk hn
  have hD : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ (μ.trim hmTail_le) (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, fun S hS ↦ by
      rw [Set.mem_singleton_iff.mp hS]; exact ⟨c, le_rfl, @MeasurableSet.univ X _⟩, by simp⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let K : ℝ := 1 + |ψ n * μ.real A| + μ.real A
  have hK : 0 < K := by positivity
  let δ : ℝ := ε / K; have hδ : 0 < δ := div_pos hε hK
  obtain ⟨t, htC, ht_symm⟩ :=
    @MeasureTheory.exists_measure_symmDiff_lt_of_generateFrom_isSetRing X
      (⨆ j : ℕ, MeasurableSpace.comap (ξ (k + n + j)) inferInstance) (μ.trim hmTail_le)
      (isFiniteMeasure_trim hmTail_le) C (isSetRing_finiteFutureBlocks ξ c) hD hgen B hB
      (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  have ht_tail : MeasurableSet[⨆ j : ℕ, MeasurableSpace.comap (ξ (k + n + j)) inferInstance] t := by
    rw [hgen]; exact MeasurableSpace.measurableSet_generateFrom htC
  have hsymm_real : μ.real (t ∆ B) < δ := by
    have h_symm_tail :
        MeasurableSet[⨆ j : ℕ, MeasurableSpace.comap (ξ (k + n + j)) inferInstance] (t ∆ B) :=
      @MeasurableSet.symmDiff X
        (⨆ j : ℕ, MeasurableSpace.comap (ξ (k + n + j)) inferInstance) t B ht_tail hB
    rw [measureReal_def, ← trim_measurableSet_eq hmTail_le h_symm_tail]
    have hlt := (ENNReal.toReal_lt_toReal (ne_top_of_lt ht_symm) ENNReal.ofReal_ne_top).mpr ht_symm
    rwa [ENNReal.toReal_ofReal hδ.le] at hlt
  have htB_abs := (abs_measureReal_sub_le_symmDiff μ t B).trans hsymm_real.le
  have hAtB_abs : |μ.real (A ∩ t) - μ.real (A ∩ B)| ≤ δ :=
    ((abs_measureReal_sub_le_symmDiff μ (A ∩ t) (A ∩ B)).trans (measureReal_mono fun x hx ↦ by
      simp only [Set.mem_symmDiff, Set.mem_inter_iff] at hx ⊢; tauto)).trans hsymm_real.le
  obtain ⟨d, hcd, htd⟩ := htC
  have hmix_t : |μ.real (A ∩ t) - μ.real A * μ.real t| ≤ ψ n * μ.real A * μ.real t := by
    have hstep := (ProbabilityTheory.isPsiMixing_iff.mp hmix)
      (Nat.zero_le (k - 1)) (by omega : k - 1 < c) hcd hA' htd
    rwa [show c - (k - 1) = n by omega] at hstep
  have hprod_err :
      ψ n * μ.real A * μ.real t ≤ ψ n * μ.real A * μ.real B + |ψ n * μ.real A| * δ := by
    have hdiff : ψ n * μ.real A * (μ.real t - μ.real B) ≤ |ψ n * μ.real A| * δ := by
      calc ψ n * μ.real A * (μ.real t - μ.real B) ≤ |ψ n * μ.real A * (μ.real t - μ.real B)| :=
            le_abs_self _
        _ = |ψ n * μ.real A| * |μ.real t - μ.real B| := abs_mul _ _
        _ ≤ |ψ n * μ.real A| * δ := mul_le_mul_of_nonneg_left htB_abs (abs_nonneg _)
    linarith
  have hA_err : |μ.real A * μ.real t - μ.real A * μ.real B| ≤ μ.real A * δ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left htB_abs measureReal_nonneg
  have htri : |μ.real (A ∩ B) - μ.real A * μ.real B| ≤
      |μ.real (A ∩ t) - μ.real (A ∩ B)| + |μ.real (A ∩ t) - μ.real A * μ.real t| +
        |μ.real A * μ.real t - μ.real A * μ.real B| := by
    rw [abs_sub_comm (μ.real (A ∩ t)) (μ.real (A ∩ B))]
    have h1 := abs_sub_le (μ.real (A ∩ B)) (μ.real (A ∩ t)) (μ.real A * μ.real B)
    have h2 := abs_sub_le (μ.real (A ∩ t)) (μ.real A * μ.real t) (μ.real A * μ.real B)
    linarith
  have hδ_eq : δ + |ψ n * μ.real A| * δ + μ.real A * δ = ε := by
    have hm := mul_div_cancel₀ ε hK.ne'
    dsimp only [K, δ] at hm ⊢
    linarith
  linarith [htri, hAtB_abs, hmix_t, hprod_err, hA_err, hδ_eq]

/-- Bidirectional equivalence between `IsPaperPsiMixing` and `ProbabilityTheory.IsPsiMixing`. -/
theorem isPaperPsiMixing_iff_isPsiMixing {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ξ : ℕ → X → ℝ} {ψ : ℕ → ℝ}
    (hξ : ∀ n, 1 ≤ n → Measurable (ξ n)) (hψ : Tendsto ψ atTop (𝓝 0)) :
    IsPaperPsiMixing μ ξ ψ ↔ ProbabilityTheory.IsPsiMixing (fun i x ↦ ξ (i + 1) x) μ ψ :=
  ⟨IsPaperPsiMixing.isPsiMixing, IsPaperPsiMixing.of_isPsiMixing hξ hψ⟩

/-- Specialization of `IsPaperPsiMixing` to `thetaPastSigma` and `thetaFutureSigma`. -/
theorem IsPaperPsiMixing.thetaPast_thetaFuture {m : ℕ} {ψ : ℕ → ℝ}
    (hmix : IsPaperPsiMixing (thetaGaussMeasure m) (fun n x ↦ (thetaDigit m x n : ℝ)) ψ)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {A B : Set ℝ}
    (hA : MeasurableSet[thetaPastSigma m k] A) (hB : MeasurableSet[thetaFutureSigma m (k + n)] B) :
    |(thetaGaussMeasure m).real (A ∩ B) -
        (thetaGaussMeasure m).real A * (thetaGaussMeasure m).real B| ≤
      ψ n * (thetaGaussMeasure m).real A * (thetaGaussMeasure m).real B :=
  hmix.2 hk hn hA hB

end PsiMixing

/-! ### 2. Stationary Digit Tail Probability (Lemma 4.2) -/

section DigitTailProb

/-- Tail probability $p_\theta(w) = (\log(1 + \theta^2))^{-1} \log(1 + 1 / w)$ from Lemma 4.2. -/
noncomputable def thetaDigitTailProb (m w : ℕ) : ℝ :=
  (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * Real.log (1 + 1 / (w : ℝ))

/-- Definitional unfolding of `thetaDigitTailProb`. -/
theorem thetaDigitTailProb_def (m w : ℕ) :
    thetaDigitTailProb m w =
      (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * Real.log (1 + 1 / (w : ℝ)) := rfl

private lemma log_one_add_thetaParam_sq_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < Real.log (1 + (thetaParam m) ^ 2) :=
  Real.log_pos (by linarith [sq_pos_of_pos (thetaParam_pos hm)])

/-- Nonnegativity of `thetaDigitTailProb m w` for all `m w : ℕ`. -/
theorem thetaDigitTailProb_nonneg (m w : ℕ) : 0 ≤ thetaDigitTailProb m w := by
  rw [thetaDigitTailProb_def]
  exact mul_nonneg (inv_nonneg.mpr (Real.log_nonneg (by linarith [sq_nonneg (thetaParam m)])))
    (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (w : ℝ) by positivity]))

/-- Strict positivity of `thetaDigitTailProb m w` for `1 ≤ m` and `1 ≤ w`. -/
theorem thetaDigitTailProb_pos {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) :
    0 < thetaDigitTailProb m w := by
  rw [thetaDigitTailProb_def]
  have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  exact mul_pos (inv_pos.mpr (log_one_add_thetaParam_sq_pos hm))
    (Real.log_pos (by linarith [one_div_pos.mpr hwpos]))

/-- Upper bound `thetaDigitTailProb m w ≤ ((w : ℝ) * Real.log (1 + (thetaParam m) ^ 2))⁻¹`. -/
theorem thetaDigitTailProb_le {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) :
    thetaDigitTailProb m w ≤ ((w : ℝ) * Real.log (1 + (thetaParam m) ^ 2))⁻¹ := by
  rw [thetaDigitTailProb_def]
  have hlog_pos := log_one_add_thetaParam_sq_pos hm
  have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hlog_le : Real.log (1 + 1 / (w : ℝ)) ≤ 1 / (w : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (x := 1 + 1 / (w : ℝ)) (by positivity)]
  calc (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * Real.log (1 + 1 / (w : ℝ))
      ≤ (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * (1 / (w : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hlog_pos.le)
    _ = ((w : ℝ) * Real.log (1 + (thetaParam m) ^ 2))⁻¹ := by rw [one_div, mul_comm, mul_inv]

/-- Lower bound `1 / (((w : ℝ) + 1) * Real.log (1 + (thetaParam m) ^ 2)) ≤ thetaDigitTailProb m w`.
-/
theorem le_thetaDigitTailProb {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) :
    1 / (((w : ℝ) + 1) * Real.log (1 + (thetaParam m) ^ 2)) ≤ thetaDigitTailProb m w := by
  rw [thetaDigitTailProb_def]
  have hlog_pos := log_one_add_thetaParam_sq_pos hm
  have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hdiv : 1 / ((w : ℝ) + 1) ≤ Real.log (1 + 1 / (w : ℝ)) := by
    have hlog := Real.log_le_sub_one_of_pos (x := (w : ℝ) / ((w : ℝ) + 1)) (by positivity)
    have hneg := neg_le_neg hlog
    have hrec : ((w : ℝ) / ((w : ℝ) + 1))⁻¹ = 1 + 1 / (w : ℝ) := by field_simp [hwpos.ne']
    rw [← Real.log_inv, hrec] at hneg
    have hsub : -((w : ℝ) / ((w : ℝ) + 1) - 1) = 1 / ((w : ℝ) + 1) := by field_simp; ring
    linarith
  calc 1 / (((w : ℝ) + 1) * Real.log (1 + (thetaParam m) ^ 2))
      = (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * (1 / ((w : ℝ) + 1)) := by
        rw [one_div, mul_inv, one_div, mul_comm]
    _ ≤ (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * Real.log (1 + 1 / (w : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hlog_pos.le)

/-- Quadratic lower bound `(1 - 1 / (2 * (w : ℝ))) / ((w : ℝ) * Real.log (1 + (thetaParam m) ^ 2))
≤ thetaDigitTailProb m w`. -/
theorem one_sub_inv_two_mul_div_le_thetaDigitTailProb {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) :
    (1 - 1 / (2 * (w : ℝ))) / ((w : ℝ) * Real.log (1 + (thetaParam m) ^ 2)) ≤
      thetaDigitTailProb m w := by
  rw [thetaDigitTailProb_def]
  have hlog_pos := log_one_add_thetaParam_sq_pos hm
  have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht ↦ ?_).sub
        (continuousOn_id.sub (continuousOn_pow 2 |>.div_const 2))
      dsimp only [Pi.add_apply, id_eq]; linarith [Set.mem_Ici.mp ht]
    · intro t ht; rw [interior_Ici] at ht
      exact (HasDerivAt.log ((hasDerivAt_id' t).const_add 1)
        (by linarith [Set.mem_Ioi.mp ht])).sub
        ((hasDerivAt_id' t).sub ((HasDerivAt.pow (hasDerivAt_id' t) 2).div_const 2))
        |>.differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using HasDerivAt.log ((hasDerivAt_id' t).const_add 1)
          (by linarith [Set.mem_Ioi.mp ht])
      have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
        have hsub := (hasDerivAt_id' t).sub ((HasDerivAt.pow (hasDerivAt_id' t) 2).div_const 2)
        refine (hsub.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
        norm_num
      change 0 ≤ deriv φ t
      have hd := ((h1.sub h2).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) :
        HasDerivAt φ (1 / (1 + t) - (1 - t)) t).deriv
      rw [hd]
      have hpos1 : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
      rw [show 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) by field_simp [hpos1.ne']; ring]; positivity
  have hφt := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by positivity))
    (show (0 : ℝ) ≤ 1 / (w : ℝ) by positivity)
  have hlog_ge : (1 - 1 / (2 * (w : ℝ))) / (w : ℝ) ≤ Real.log (1 + 1 / (w : ℝ)) := by
    rw [show (1 - 1 / (2 * (w : ℝ))) / (w : ℝ) = 1 / (w : ℝ) - (1 / (w : ℝ)) ^ 2 / 2 by
      field_simp [hwpos.ne']]
    linarith [show 0 ≤ Real.log (1 + 1 / (w : ℝ)) - (1 / (w : ℝ) - (1 / (w : ℝ)) ^ 2 / 2) from
      by simpa only [φ, add_zero, zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, sub_zero, Real.log_one] using hφt]
  calc (1 - 1 / (2 * (w : ℝ))) / ((w : ℝ) * Real.log (1 + (thetaParam m) ^ 2))
      = (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * ((1 - 1 / (2 * (w : ℝ))) / (w : ℝ)) := by
        field_simp [hwpos.ne', hlog_pos.ne']
    _ ≤ (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * Real.log (1 + 1 / (w : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hlog_pos.le)

private lemma setOf_le_thetaDigit_one {m w : ℕ} (hm : 1 ≤ m) (hw : m ≤ w) :
    {x : ℝ | w ≤ thetaDigit m x 1} = Set.Ioc 0 (thetaParam m * ((m : ℝ) / (w : ℝ))) := by
  have hθ_pos := thetaParam_pos hm; have hw1 : 1 ≤ w := hm.trans hw
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw1
  ext x; change w ≤ thetaDigit m x 1 ↔ x ∈ Set.Ioc 0 (thetaParam m * ((m : ℝ) / (w : ℝ)))
  simp only [Set.mem_Ioc, thetaDigit_one]
  have htoNat : w ≤ (⌊(x * thetaParam m)⁻¹⌋).toNat ↔ (w : ℤ) ≤ ⌊(x * thetaParam m)⁻¹⌋ := by
    refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
    have hpos : 0 < (⌊(x * thetaParam m)⁻¹⌋).toNat := lt_of_lt_of_le hw1 h
    by_contra hlt; rw [Int.toNat_of_nonpos (by omega : ⌊(x * thetaParam m)⁻¹⌋ ≤ 0)] at hpos; omega
  rw [htoNat, Int.le_floor, Int.cast_natCast]; constructor
  · intro hle
    have hxθ_pos : 0 < x * thetaParam m := inv_pos.mp (lt_of_lt_of_le hw_pos hle)
    refine ⟨(mul_pos_iff_of_pos_right hθ_pos).mp hxθ_pos, ?_⟩
    calc x = (x * thetaParam m) * (thetaParam m)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hθ_pos.ne', mul_one]
      _ ≤ (w : ℝ)⁻¹ * ((m : ℝ) * thetaParam m) := by
          rw [← natCast_mul_thetaParam_eq_inv hm]
          exact mul_le_mul_of_nonneg_right ((le_inv_comm₀ hxθ_pos hw_pos).mpr hle) (by positivity)
      _ = thetaParam m * ((m : ℝ) / (w : ℝ)) := by ring
  · rintro ⟨hx_pos, hx_le⟩
    have hmul : x * thetaParam m ≤ (w : ℝ)⁻¹ := by
      calc x * thetaParam m ≤ (thetaParam m * ((m : ℝ) / (w : ℝ))) * thetaParam m :=
            mul_le_mul_of_nonneg_right hx_le hθ_pos.le
        _ = ((m : ℝ) * (thetaParam m) ^ 2) / (w : ℝ) := by ring
        _ = (w : ℝ)⁻¹ := by rw [natCast_mul_thetaParam_sq hm, one_div]
    exact (le_inv_comm₀ (mul_pos hx_pos hθ_pos) hw_pos).mp hmul

/-- Full-space variant of Lemma 4.2 (`lema4.2`): for `1 ≤ m`, `1 ≤ n`, and `m ≤ w`,
`(thetaGaussMeasure m).real {x : ℝ | w ≤ thetaDigit m x n} = thetaDigitTailProb m w`. -/
theorem thetaGaussMeasure_real_thetaDigit_ge_univ {m n w : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hw : m ≤ w) :
    (thetaGaussMeasure m).real {x : ℝ | w ≤ thetaDigit m x n} = thetaDigitTailProb m w := by
  have hθ_pos := thetaParam_pos hm; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (hm.trans hw)
  have hset_shift : {x : ℝ | w ≤ thetaDigit m x n} =
      ((thetaMap m)^[n - 1]) ⁻¹' {y : ℝ | w ≤ thetaDigit m y 1} := by
    ext x; change w ≤ thetaDigit m x n ↔ w ≤ thetaDigit m ((thetaMap m)^[n - 1] x) 1
    have heq := thetaDigit_iterate_thetaMap m (n - 1) x (le_refl 1)
    rw [show n - 1 + 1 = n by omega] at heq; rw [heq]
  have hpre : Set.Ioc 0 (thetaParam m * ((m : ℝ) / (w : ℝ))) =
      (· / thetaParam m) ⁻¹' Set.Ioc 0 ((m : ℝ) / (w : ℝ)) := by
    ext x; simp only [Set.mem_Ioc, Set.mem_preimage]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨div_pos h0 hθ_pos, (div_le_iff₀ hθ_pos).mpr (by linarith)⟩,
      fun ⟨h0, h1⟩ ↦ ⟨(div_pos_iff_of_pos_right hθ_pos).mp h0,
        by linarith [(div_le_iff₀ hθ_pos).mp h1]⟩⟩
  have hmp : MeasurePreserving (· / thetaParam m) (thetaGaussMeasure m)
      (GenContFract.genGaussMeasure (m : ℝ)) :=
    ⟨measurable_id.div_const _, map_div_thetaParam_thetaGaussMeasure hm⟩
  rw [hset_shift, setOf_le_thetaDigit_one hm hw,
    (measurePreserving_iterate_thetaMap hm (n - 1)).measureReal_preimage
      measurableSet_Ioc.nullMeasurableSet,
    hpre, hmp.measureReal_preimage measurableSet_Ioc.nullMeasurableSet,
    GenContFract.genGaussMeasure_real_Ioc hm_pos le_rfl (by positivity)
      ((div_le_one hw_pos).mpr (by exact_mod_cast hw)),
    GenContFract.genGaussCDF_zero, sub_zero, GenContFract.genGaussCDF_def, thetaDigitTailProb_def]
  have h1 : 1 + (m : ℝ) / (w : ℝ) / (m : ℝ) = 1 + 1 / (w : ℝ) := by field_simp [hm_pos.ne']
  rw [h1, thetaParam_sq m, div_eq_inv_mul]

/-- Lemma 4.2 (`lema4.2`): for `1 ≤ m`, `1 ≤ n`, and `m ≤ w`,
`(thetaGaussMeasure m).real {x ∈ thetaIrrationalSet m | w ≤ thetaDigit m x n} =
thetaDigitTailProb m w`. -/
theorem thetaGaussMeasure_real_thetaDigit_ge {m n w : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hw : m ≤ w) :
    (thetaGaussMeasure m).real {x ∈ thetaIrrationalSet m | w ≤ thetaDigit m x n} =
      thetaDigitTailProb m w := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  have hcompl : thetaGaussMeasure m (thetaIrrationalSet m)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_thetaIrrationalSet m)).mpr
      (thetaGaussMeasure_thetaIrrationalSet_eq_one hm)
  have hle1 : thetaGaussMeasure m {x ∈ thetaIrrationalSet m | w ≤ thetaDigit m x n} ≤
      thetaGaussMeasure m {x : ℝ | w ≤ thetaDigit m x n} := measure_mono fun _ hx ↦ hx.2
  have hle2 : thetaGaussMeasure m {x : ℝ | w ≤ thetaDigit m x n} ≤
      thetaGaussMeasure m {x ∈ thetaIrrationalSet m | w ≤ thetaDigit m x n} := by
    have hunion : {x : ℝ | w ≤ thetaDigit m x n} ⊆
        {x ∈ thetaIrrationalSet m | w ≤ thetaDigit m x n} ∪ (thetaIrrationalSet m)ᶜ := fun x hx ↦
      by by_cases hirr : x ∈ thetaIrrationalSet m <;> [exact Or.inl ⟨hirr, hx⟩; exact Or.inr hirr]
    calc thetaGaussMeasure m {x : ℝ | w ≤ thetaDigit m x n}
        ≤ thetaGaussMeasure m {x ∈ thetaIrrationalSet m | w ≤ thetaDigit m x n} +
            thetaGaussMeasure m (thetaIrrationalSet m)ᶜ :=
          (measure_mono hunion).trans (measure_union_le _ _)
      _ = thetaGaussMeasure m {x ∈ thetaIrrationalSet m | w ≤ thetaDigit m x n} := by
          rw [hcompl, add_zero]
  rw [measureReal_def, le_antisymm hle1 hle2, ← measureReal_def]
  exact thetaGaussMeasure_real_thetaDigit_ge_univ hm hn hw

/-- `ENNReal`-valued measure version of `thetaGaussMeasure_real_thetaDigit_ge`. -/
theorem thetaGaussMeasure_thetaDigit_ge {m n w : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hw : m ≤ w) :
    thetaGaussMeasure m {x ∈ thetaIrrationalSet m | w ≤ thetaDigit m x n} =
      ENNReal.ofReal (thetaDigitTailProb m w) := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    thetaGaussMeasure_real_thetaDigit_ge hm hn hw]

end DigitTailProb

/-! ### 3. Ruelle Rate, Transfer Weights, and $C^2$ Regularity (Lemma 4.2a) -/

section RuelleBase

/-- Contraction rate $q_\theta$ from `(4.02)` of Lemma 4.2a, indexed by `k = i - m : ℕ`. -/
noncomputable def thetaRuelleRate (m : ℕ) : ℝ :=
  (m : ℝ) * ∑' k : ℕ,
    ((m : ℝ) / (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ)) +
      ((k + 1 : ℕ) : ℝ) / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ) ^ 3))

/-- Definitional unfolding of `thetaRuelleRate`. -/
theorem thetaRuelleRate_def (m : ℕ) :
    thetaRuelleRate m =
      (m : ℝ) * ∑' k : ℕ,
        ((m : ℝ) / (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ)) +
          ((k + 1 : ℕ) : ℝ) / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ) ^ 3)) := rfl

lemma tsum_telescope_inv_pow {a p : ℕ} (ha : 1 ≤ a) (hp : 1 ≤ p) :
    Summable (fun k : ℕ ↦ 1 / ((a + k : ℕ) : ℝ) ^ p - 1 / ((a + k + 1 : ℕ) : ℝ) ^ p) ∧
      ∑' k : ℕ, (1 / ((a + k : ℕ) : ℝ) ^ p - 1 / ((a + k + 1 : ℕ) : ℝ) ^ p) = 1 / (a : ℝ) ^ p := by
  let f : ℕ → ℝ := fun k ↦ 1 / ((a + k : ℕ) : ℝ) ^ p
  have hf_nn : ∀ k : ℕ, 0 ≤ f k - f (k + 1) := fun k ↦ by
    have ha_pos : (0 : ℝ) < ((a + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos ha_pos p) (pow_le_pow_left₀ ha_pos.le
      (by exact_mod_cast (by omega : a + k ≤ a + (k + 1))) p))
  have hsum : HasSum (fun k : ℕ ↦ f k - f (k + 1)) (1 / (a : ℝ) ^ p) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hf_nn]
    have hpow : Tendsto (fun N : ℕ ↦ ((a + N : ℕ) : ℝ) ^ p) atTop atTop :=
      (tendsto_pow_atTop (by omega : p ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.comp (by simpa only [add_comm] using tendsto_add_atTop_nat a))
    have hlim : Tendsto (fun N : ℕ ↦ f 0 - f N) atTop (𝓝 (1 / (a : ℝ) ^ p - 0)) :=
      tendsto_const_nhds.sub
        (by simpa only [f, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hpow)
    have hfin : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (f k - f (k + 1))) = fun N ↦ f 0 - f N :=
      funext (Finset.sum_range_sub' f)
    simpa only [hfin, sub_zero] using hlim
  exact ⟨hsum.summable, hsum.tsum_eq⟩

private lemma inv_cube_mul_succ_le_sub (i : ℕ) (hi : 2 ≤ i) :
    1 / ((i : ℝ) ^ 3 * ((i : ℝ) + 1)) ≤
      (1 / 3 : ℝ) * (1 / ((i - 1 : ℕ) : ℝ) ^ 3 - 1 / (i : ℝ) ^ 3) := by
  have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  have h2r : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : 0 < (i : ℝ) - 1 := by linarith
  have hdiff : (1 / 3 : ℝ) * (1 / ((i : ℝ) - 1) ^ 3 - 1 / (i : ℝ) ^ 3) -
      1 / ((i : ℝ) ^ 3 * ((i : ℝ) + 1)) =
      (9 * (i : ℝ) ^ 2 - 11 * (i : ℝ) + 4) /
        (3 * ((i : ℝ) - 1) ^ 3 * (i : ℝ) ^ 3 * ((i : ℝ) + 1)) := by
    field_simp [h1.ne', hi0.ne', show (i : ℝ) + 1 ≠ 0 by linarith]; ring
  rw [← sub_nonneg, hdiff]
  have hquad : 0 < 9 * (i : ℝ) ^ 2 - 11 * (i : ℝ) + 4 := by nlinarith
  positivity

private lemma inv_mul_succ_sq_le_sub (i : ℕ) (hi : 1 ≤ i) :
    1 / ((i : ℝ) * ((i : ℝ) + 1) ^ 2) ≤
      (1 / 2 : ℝ) * (1 / (i : ℝ) ^ 2 - 1 / ((i + 1 : ℕ) : ℝ) ^ 2) := by
  have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi; push_cast
  have hdiff : (1 / 2 : ℝ) * (1 / (i : ℝ) ^ 2 - 1 / ((i : ℝ) + 1) ^ 2) -
      1 / ((i : ℝ) * ((i : ℝ) + 1) ^ 2) = 1 / (2 * (i : ℝ) ^ 2 * ((i : ℝ) + 1) ^ 2) := by
    field_simp [hi0.ne', show (i : ℝ) + 1 ≠ 0 by linarith]; ring
  rw [← sub_nonneg, hdiff]; positivity

private lemma inv_cube_le_sq_sub (i : ℕ) (hi : 2 ≤ i) :
    1 / (i : ℝ) ^ 3 ≤ (1 / 2 : ℝ) * (1 / ((i - 1 : ℕ) : ℝ) ^ 2 - 1 / (i : ℝ) ^ 2) := by
  have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  have h2r : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : 0 < (i : ℝ) - 1 := by linarith
  have hdiff : (1 / 2 : ℝ) * (1 / ((i : ℝ) - 1) ^ 2 - 1 / (i : ℝ) ^ 2) - 1 / (i : ℝ) ^ 3 =
      (3 * (i : ℝ) - 2) / (2 * ((i : ℝ) - 1) ^ 2 * (i : ℝ) ^ 3) := by
    field_simp [h1.ne', hi0.ne']; ring
  rw [← sub_nonneg, hdiff]
  have h32 : 0 < 3 * (i : ℝ) - 2 := by linarith
  positivity

lemma summable_inv_cube_mul_succ {a : ℕ} (ha : 1 ≤ a) :
    Summable (fun k : ℕ ↦ 1 / (((a + k : ℕ) : ℝ) ^ 3 * ((a + k + 1 : ℕ) : ℝ))) := by
  have hs2 : Summable (fun k : ℕ ↦ 1 / ((a + k : ℕ) : ℝ) ^ 2) := by
    have hinj : Function.Injective (fun k : ℕ ↦ a + k) := fun x y hxy ↦ by
      have : a + x = a + y := hxy; omega
    have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective hinj
    simpa only [Function.comp_def] using h
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hs2
  have hk1 : (1 : ℝ) ≤ ((a + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a + k)
  have hle : ((a + k : ℕ) : ℝ) ≤ ((a + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (a + k)
  have hcube : ((a + k : ℕ) : ℝ) ^ 2 ≤ ((a + k : ℕ) : ℝ) ^ 3 := by nlinarith
  have hsucc : (1 : ℝ) ≤ ((a + k + 1 : ℕ) : ℝ) := by linarith
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

lemma tsum_inv_cube_mul_succ_tail_le {a : ℕ} (ha : 2 ≤ a) :
    (∑' k : ℕ, 1 / (((a + k : ℕ) : ℝ) ^ 3 * ((a + k + 1 : ℕ) : ℝ))) ≤
      1 / (3 * ((a - 1 : ℕ) : ℝ) ^ 3) := by
  have ht := tsum_telescope_inv_pow (a := a - 1) (p := 3) (by omega) (by norm_num)
  have hle : ∀ k : ℕ,
      1 / (((a + k : ℕ) : ℝ) ^ 3 * ((a + k + 1 : ℕ) : ℝ)) ≤
        (1 / 3 : ℝ) *
          (1 / (((a - 1) + k : ℕ) : ℝ) ^ 3 - 1 / (((a - 1) + k + 1 : ℕ) : ℝ) ^ 3) := fun k ↦ by
    have hstep := inv_cube_mul_succ_le_sub (a + k) (by omega)
    have hsub1 : a + k - 1 = (a - 1) + k := by omega
    have hsub2 : ((a + k : ℕ) : ℝ) + 1 = ((a + k + 1 : ℕ) : ℝ) := by push_cast; ring
    have hsub3 : a + k = (a - 1) + k + 1 := by omega
    rw [hsub1, hsub2] at hstep
    conv_rhs at hstep => rw [hsub3]
    exact hstep
  have htsum := (summable_inv_cube_mul_succ (by omega : 1 ≤ a)).tsum_le_tsum hle
    (Summable.mul_left (1 / 3 : ℝ) ht.1)
  rw [tsum_mul_left, ht.2] at htsum
  linarith [show (1 / 3 : ℝ) * (1 / ((a - 1 : ℕ) : ℝ) ^ 3) = 1 / (3 * ((a - 1 : ℕ) : ℝ) ^ 3) by
    ring]

lemma summable_thetaRuelleRate_terms {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun k : ℕ ↦ (m : ℝ) / (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ))) ∧
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ) ^ 3)) := by
  have hs1 : Summable (fun k : ℕ ↦ (m : ℝ) / (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ))) :=
    (Summable.mul_left (m : ℝ) (summable_inv_cube_mul_succ hm)).congr fun k ↦
      (div_eq_mul_one_div _ _).symm
  have hs2 : Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ) ^ 3)) := by
    have h2 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        Nat.succ_injective
      simpa only [Function.comp_def, Nat.succ_eq_add_one] using h
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) h2
    have hmk : (1 : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + k)
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((m + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + 1 ≤ m + k + 1)
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hcube : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ ((m + k + 1 : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_left₀ hk1.le hk_le 3
    have hprod : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ ((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ) ^ 3 := by
      nlinarith [pow_pos hk1 3]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact ⟨hs1, hs2⟩

/-- Nonnegativity of `thetaRuelleRate m` for all `m : ℕ`. -/
theorem thetaRuelleRate_nonneg (m : ℕ) : 0 ≤ thetaRuelleRate m := by
  rw [thetaRuelleRate_def]; exact mul_nonneg (Nat.cast_nonneg m) (tsum_nonneg fun _ ↦ by positivity)

/-- Strict positivity of `thetaRuelleRate m` for `1 ≤ m`. -/
theorem thetaRuelleRate_pos {m : ℕ} (hm : 1 ≤ m) : 0 < thetaRuelleRate m := by
  rw [thetaRuelleRate_def]
  have ⟨hs1, hs2⟩ := summable_thetaRuelleRate_terms hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h0_pos : 0 < (m : ℝ) / (((m + 0 : ℕ) : ℝ) ^ 3 * ((m + 0 + 1 : ℕ) : ℝ)) +
      ((0 + 1 : ℕ) : ℝ) / (((m + 0 : ℕ) : ℝ) * ((m + 0 + 1 : ℕ) : ℝ) ^ 3) := by positivity
  exact mul_pos hm_pos (lt_of_lt_of_le h0_pos ((hs1.add hs2).le_tsum 0 fun _ _ ↦ by positivity))

private lemma thetaRuelleRate_one_le : thetaRuelleRate 1 ≤ 173 / 216 := by
  rw [thetaRuelleRate_def, Nat.cast_one, one_mul]
  have ⟨hs1, hs2⟩ := summable_thetaRuelleRate_terms (le_refl 1)
  rw [Nat.cast_one] at hs1
  rw [← (hs1.add hs2).sum_add_tsum_nat_add 2]
  have hfin : ∑ k ∈ Finset.range 2,
      ((1 : ℝ) / (((1 + k : ℕ) : ℝ) ^ 3 * ((1 + k + 1 : ℕ) : ℝ)) +
        ((k + 1 : ℕ) : ℝ) / (((1 + k : ℕ) : ℝ) * ((1 + k + 1 : ℕ) : ℝ) ^ 3)) =
      5 / 8 + 17 / 216 := by rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  have ht1 : (∑' k : ℕ, (1 : ℝ) / (((1 + (k + 2) : ℕ) : ℝ) ^ 3 * ((1 + (k + 2) + 1 : ℕ) : ℝ))) ≤
      1 / 24 := by
    rw [show (fun k : ℕ ↦ (1 : ℝ) / (((1 + (k + 2) : ℕ) : ℝ) ^ 3 *
      ((1 + (k + 2) + 1 : ℕ) : ℝ))) = fun k ↦ 1 / (((3 + k : ℕ) : ℝ) ^ 3 * ((3 + k + 1 : ℕ) : ℝ))
      from funext fun k ↦ by rw [show 1 + (k + 2) = 3 + k by omega]]
    exact (tsum_inv_cube_mul_succ_tail_le (a := 3) (by norm_num)).trans_eq (by norm_num)
  have ht2 : (∑' k : ℕ,
      (((k + 2 + 1 : ℕ) : ℝ) / (((1 + (k + 2) : ℕ) : ℝ) * ((1 + (k + 2) + 1 : ℕ) : ℝ) ^ 3))) ≤
      1 / 18 := by
    have ht := tsum_telescope_inv_pow (a := 3) (p := 2) (by norm_num) (by norm_num)
    have hle : ∀ k : ℕ,
        ((k + 2 + 1 : ℕ) : ℝ) / (((1 + (k + 2) : ℕ) : ℝ) * ((1 + (k + 2) + 1 : ℕ) : ℝ) ^ 3) ≤
          (1 / 2 : ℝ) * (1 / ((3 + k : ℕ) : ℝ) ^ 2 - 1 / ((3 + k + 1 : ℕ) : ℝ) ^ 2) := fun k ↦ by
      have hpos : ((1 + (k + 2) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show ((k + 2 + 1 : ℕ) : ℝ) / (((1 + (k + 2) : ℕ) : ℝ) * ((1 + (k + 2) + 1 : ℕ) : ℝ) ^ 3) =
        1 / ((4 + k : ℕ) : ℝ) ^ 3 by
        rw [show k + 2 + 1 = 1 + (k + 2) by omega, show 1 + (k + 2) + 1 = 4 + k by omega]
        field_simp [hpos]]
      have hstep := inv_cube_le_sq_sub (4 + k) (by omega)
      have heq1 : 4 + k - 1 = 3 + k := by omega
      have heq2 : 4 + k = 3 + k + 1 := by omega
      rw [heq1] at hstep
      conv_rhs at hstep => rw [heq2]
      exact hstep
    have htsum := ((summable_nat_add_iff 2).mpr hs2).tsum_le_tsum hle
      (Summable.mul_left (1 / 2 : ℝ) ht.1)
    rw [tsum_mul_left, ht.2] at htsum
    linarith [show (1 / 2 : ℝ) * (1 / (3 : ℝ) ^ 2) = 1 / 18 by norm_num]
  have hadd := ((summable_nat_add_iff 2).mpr hs1).tsum_add ((summable_nat_add_iff 2).mpr hs2)
  change ∑ x ∈ Finset.range 2, _ + ∑' x, _ ≤ _
  rw [hfin, hadd]
  linarith

private lemma thetaRuelleRate_le_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    thetaRuelleRate m ≤ 13 / 27 := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [thetaRuelleRate_def]
  have ⟨hs1, hs2⟩ := summable_thetaRuelleRate_terms hm1
  rw [← (hs1.add hs2).sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have hs1' := (summable_nat_add_iff 1).mpr hs1
  have hs2' := (summable_nat_add_iff 1).mpr hs2
  have htail1 : (∑' k : ℕ,
      (m : ℝ) / (((m + (k + 1) : ℕ) : ℝ) ^ 3 * ((m + (k + 1) + 1 : ℕ) : ℝ))) ≤
      1 / (3 * (m : ℝ) ^ 2) := by
    have hts := tsum_inv_cube_mul_succ_tail_le (a := m + 1) (by omega)
    have hmul := mul_le_mul_of_nonneg_left hts hm_pos.le
    rw [show m + 1 - 1 = m by omega] at hmul
    rw [show (∑' k : ℕ, (m : ℝ) / (((m + (k + 1) : ℕ) : ℝ) ^ 3 * ((m + (k + 1) + 1 : ℕ) : ℝ))) =
      (m : ℝ) * ∑' k : ℕ, 1 / (((m + 1 + k : ℕ) : ℝ) ^ 3 * ((m + 1 + k + 1 : ℕ) : ℝ)) by
      rw [← tsum_mul_left]; congr 1; ext k; rw [show m + (k + 1) = m + 1 + k by omega, mul_one_div]]
    refine hmul.trans_eq ?_; field_simp [hm_pos.ne']
  have htail2 : (∑' k : ℕ,
      ((k + 1 + 1 : ℕ) : ℝ) / (((m + (k + 1) : ℕ) : ℝ) * ((m + (k + 1) + 1 : ℕ) : ℝ) ^ 3)) ≤
      1 / (2 * ((m : ℝ) + 1) ^ 2) := by
    have ht := tsum_telescope_inv_pow (a := m + 1) (p := 2) (by omega) (by norm_num)
    have hle : ∀ k : ℕ,
        ((k + 1 + 1 : ℕ) : ℝ) / (((m + (k + 1) : ℕ) : ℝ) * ((m + (k + 1) + 1 : ℕ) : ℝ) ^ 3) ≤
          (1 / 2 : ℝ) * (1 / ((m + 1 + k : ℕ) : ℝ) ^ 2 - 1 / ((m + 1 + k + 1 : ℕ) : ℝ) ^ 2) := by
      intro k; rw [show m + (k + 1) = m + 1 + k by omega]
      have hden1 : (0 : ℝ) < ((m + 1 + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden2 : (0 : ℝ) < ((m + 1 + k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnum : ((k + 1 + 1 : ℕ) : ℝ) ≤ ((m + 1 + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + 1 + 1 ≤ m + 1 + k + 1)
      have h1 : ((k + 1 + 1 : ℕ) : ℝ) / (((m + 1 + k : ℕ) : ℝ) * ((m + 1 + k + 1 : ℕ) : ℝ) ^ 3) ≤
          1 / (((m + 1 + k : ℕ) : ℝ) * (((m + 1 + k : ℕ) : ℝ) + 1) ^ 2) := by
        rw [show ((m + 1 + k : ℕ) : ℝ) + 1 = ((m + 1 + k + 1 : ℕ) : ℝ) by push_cast; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hden1 (pow_pos hden2 2)]
      have h2 := inv_mul_succ_sq_le_sub (m + 1 + k) (by omega)
      exact h1.trans h2
    have htsum := hs2'.tsum_le_tsum hle (Summable.mul_left (1 / 2 : ℝ) ht.1)
    rw [tsum_mul_left, ht.2] at htsum
    refine htsum.trans_eq ?_
    have hm1_nz : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hm1_nz]
  have h0_eq1 : (m : ℝ) * ((m : ℝ) / (((m + 0 : ℕ) : ℝ) ^ 3 * ((m + 0 + 1 : ℕ) : ℝ))) =
      1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
    simp only [Nat.add_zero]; push_cast; field_simp [hm_pos.ne']
  have h0_eq2 : (m : ℝ) * (((0 + 1 : ℕ) : ℝ) / (((m + 0 : ℕ) : ℝ) * ((m + 0 + 1 : ℕ) : ℝ) ^ 3)) =
      1 / ((m : ℝ) + 1) ^ 3 := by
    simp only [Nat.add_zero, zero_add]; push_cast; field_simp [hm_pos.ne']
  have hb1 : 1 / ((m : ℝ) * ((m : ℝ) + 1)) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hb2 : 1 / (3 * (m : ℝ)) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hb3 : 1 / ((m : ℝ) + 1) ^ 3 ≤ 1 / 27 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hb4 : (m : ℝ) * (1 / (2 * ((m : ℝ) + 1) ^ 2)) ≤ 1 / 9 := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hrew : (m : ℝ) * (1 / (3 * (m : ℝ) ^ 2)) = 1 / (3 * (m : ℝ)) := by field_simp [hm_pos.ne']
  rw [hs1'.tsum_add hs2', mul_add, mul_add, mul_add, h0_eq1, h0_eq2]
  have htail1' := mul_le_mul_of_nonneg_left htail1 hm_pos.le
  have htail2' := mul_le_mul_of_nonneg_left htail2 hm_pos.le
  rw [hrew] at htail1'
  linarith

/-- Contraction bound `thetaRuelleRate m < 1` for every `1 ≤ m` (`(4.02)`). -/
theorem thetaRuelleRate_lt_one {m : ℕ} (hm : 1 ≤ m) : thetaRuelleRate m < 1 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact lt_of_le_of_lt thetaRuelleRate_one_le (by norm_num)
  · exact lt_of_le_of_lt (thetaRuelleRate_le_of_two_le hm2) (by norm_num)

/-- Transfer weight $P_{\theta, i}(x) = (\theta x + 1) / ((x + \theta i)(x + \theta(i + 1)))$. -/
noncomputable def thetaTransferWeight (m i : ℕ) (x : ℝ) : ℝ :=
  (thetaParam m * x + 1) /
    ((x + thetaParam m * (i : ℝ)) * (x + thetaParam m * ((i + 1 : ℕ) : ℝ)))

/-- Definitional unfolding of `thetaTransferWeight`. -/
theorem thetaTransferWeight_def (m i : ℕ) (x : ℝ) :
    thetaTransferWeight m i x =
      (thetaParam m * x + 1) /
        ((x + thetaParam m * (i : ℝ)) * (x + thetaParam m * ((i + 1 : ℕ) : ℝ))) := rfl

/-- Positivity of `thetaTransferWeight m i x` for `1 ≤ m`, `1 ≤ i`, and `0 ≤ x`. -/
theorem thetaTransferWeight_pos {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) {x : ℝ} (hx : 0 ≤ x) :
    0 < thetaTransferWeight m i x := by
  rw [thetaTransferWeight_def]
  have hθ := thetaParam_pos hm; have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi; positivity

/-- Partial-fraction identity for `thetaTransferWeight m i x`. -/
theorem thetaTransferWeight_eq_sub {m i : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (h1 : x + thetaParam m * (i : ℝ) ≠ 0) (h2 : x + thetaParam m * ((i + 1 : ℕ) : ℝ) ≠ 0) :
    thetaTransferWeight m i x =
      (thetaParam m)⁻¹ *
        ((1 - (thetaParam m) ^ 2 * (i : ℝ)) / (x + thetaParam m * (i : ℝ)) -
          (1 - (thetaParam m) ^ 2 * ((i + 1 : ℕ) : ℝ)) /
            (x + thetaParam m * ((i + 1 : ℕ) : ℝ))) := by
  have h2' : x + thetaParam m * ((i : ℝ) + 1) ≠ 0 := by simpa using h2
  rw [thetaTransferWeight_def]; push_cast; field_simp [thetaParam_ne_zero hm, h1, h2']; ring

/-- The $\theta$-Ruelle transfer operator:
$(\mathcal{L}_\theta f)(x) = \sum_{k=0}^\infty (f(1 / (\theta(m+k))) - f(1 / (x + \theta(m+k))))$.
-/
noncomputable def thetaRuelleOp (m : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ,
    (f (1 / (thetaParam m * ((m + k : ℕ) : ℝ))) -
      f (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ))))

/-- Definitional unfolding of `thetaRuelleOp`. -/
theorem thetaRuelleOp_def (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    thetaRuelleOp m f x =
      ∑' k : ℕ,
        (f (1 / (thetaParam m * ((m + k : ℕ) : ℝ))) -
          f (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)))) := rfl

/-- Auxiliary density-weighted derivative $g(x) = (\theta x + 1) f'(x)$ on $[0, \theta]$
(`(4.001)`). -/
noncomputable def thetaRuelleAux (m : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (thetaParam m * x + 1) * derivWithin f (Set.Icc 0 (thetaParam m)) x

/-- Definitional unfolding of `thetaRuelleAux`. -/
theorem thetaRuelleAux_def (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    thetaRuelleAux m f x =
      (thetaParam m * x + 1) * derivWithin f (Set.Icc 0 (thetaParam m)) x := rfl

/-- At `x = 0`, `thetaRuelleOp m f 0 = 0` unconditionally. -/
@[simp, grind =]
theorem thetaRuelleOp_zero (m : ℕ) (f : ℝ → ℝ) : thetaRuelleOp m f 0 = 0 := by
  simp [thetaRuelleOp_def]

lemma branchPoint_mem_Icc {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (thetaParam m)) (k : ℕ) :
    1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)) ∈ Set.Icc 0 (thetaParam m) := by
  have hθ := thetaParam_pos hm
  have hden : 0 < x + thetaParam m * ((m + k : ℕ) : ℝ) := by
    have hk : (0 : ℝ) < ((m + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith [hx.1, mul_pos hθ hk]
  have hm_le : (m : ℝ) * thetaParam m ≤ x + thetaParam m * ((m + k : ℕ) : ℝ) := by
    have : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m k
    nlinarith [hx.1]
  refine ⟨by positivity, (one_div_le_one_div_of_le (by positivity) hm_le).trans_eq ?_⟩
  rw [natCast_mul_thetaParam_eq_inv hm, one_div, inv_inv]

/-- At `x = thetaParam m`, `thetaRuelleOp m f (thetaParam m) = f (thetaParam m) - f 0` whenever
`f` is `C¹` on `[0, thetaParam m]`. -/
theorem thetaRuelleOp_thetaParam {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 (thetaParam m))) :
    thetaRuelleOp m f (thetaParam m) = f (thetaParam m) - f 0 := by
  have hθ := thetaParam_pos hm
  have hf'_cont := hf.continuousOn_derivWithin (uniqueDiffOn_Icc hθ) le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hf'_cont.abs
  let a : ℕ → ℝ := fun k ↦ 1 / (thetaParam m * ((m + k : ℕ) : ℝ))
  have ha_mem : ∀ k : ℕ, a k ∈ Set.Icc 0 (thetaParam m) := fun k ↦ by
    simpa only [a, zero_add] using branchPoint_mem_Icc hm ⟨le_rfl, hθ.le⟩ k
  have ha0 : a 0 = thetaParam m := by
    simp only [a, Nat.add_zero, mul_comm (thetaParam m), natCast_mul_thetaParam_eq_inv hm,
      one_div, inv_inv]
  have ha_succ : ∀ k : ℕ, 1 / (thetaParam m + thetaParam m * ((m + k : ℕ) : ℝ)) = a (k + 1) :=
    fun k ↦ by rw [show thetaParam m + thetaParam m * ((m + k : ℕ) : ℝ) =
      thetaParam m * ((m + (k + 1) : ℕ) : ℝ) by push_cast; ring]
  have hsumm : Summable (fun k : ℕ ↦ f (a k) - f (a (k + 1))) := by
    refine Summable.of_norm_bounded (Summable.mul_left (C * (thetaParam m)⁻¹)
      (tsum_telescope_inv_pow hm le_rfl).1) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    have hle := (convex_Icc 0 (thetaParam m)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hf.differentiableOn (by decide : (1 : WithTop ℕ∞) ≠ 0) u hu).hasDerivWithinAt)
      (fun u hu ↦ hC ⟨u, hu, rfl⟩) (ha_mem (k + 1)) (ha_mem k)
    have hpos_diff : 0 ≤ a k - a (k + 1) := by
      have hden_pos : 0 < thetaParam m * ((m + k : ℕ) : ℝ) := by
        have hm_k : (0 : ℝ) < ((m + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hden_pos
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ (m + k)) hθ.le))
    have ha_diff : a k - a (k + 1) =
        (thetaParam m)⁻¹ * (1 / ((m + k : ℕ) : ℝ) - 1 / ((m + k + 1 : ℕ) : ℝ)) := by
      have h1 : ((m + k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m + k ≠ 0)
      have h2 : ((m + (k + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m + (k + 1) ≠ 0)
      simp only [a]; push_cast; field_simp [hθ.ne', h1, h2]; ring
    simp only [Real.norm_eq_abs] at hle
    rw [abs_sub_comm (f (a k)) (f (a (k + 1))), abs_of_nonneg hpos_diff, ha_diff] at hle
    simpa only [pow_one, mul_assoc] using hle
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have hden : Tendsto (fun k : ℕ ↦ thetaParam m * ((m + k : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp
        (by simpa only [add_comm] using tendsto_add_atTop_nat m)).const_mul_atTop hθ
    simpa only [a, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden
  have hf_lim : Tendsto (fun k : ℕ ↦ f (a k)) atTop (𝓝 (f 0)) :=
    (hf.continuousOn 0 ⟨le_rfl, hθ.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_lim (.of_forall ha_mem))
  have hpart : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (f (a k) - f (a (k + 1)))) atTop
      (𝓝 (f (thetaParam m) - f 0)) := by
    have hsub : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (f (a k) - f (a (k + 1)))) =
        fun N : ℕ ↦ f (thetaParam m) - f (a N) := by
      ext N; rw [Finset.sum_range_sub' (fun k ↦ f (a k)) N, ha0]
    rw [hsub]; exact tendsto_const_nhds.sub hf_lim
  rw [thetaRuelleOp_def, show (fun k ↦ f (1 / (thetaParam m * ((m + k : ℕ) : ℝ))) -
    f (1 / (thetaParam m + thetaParam m * ((m + k : ℕ) : ℝ)))) =
    fun k ↦ f (a k) - f (a (k + 1)) by ext k; rw [ha_succ]]
  exact tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hpart

private lemma hasDerivAt_piecewise_Icc {a b : ℝ} (hab : a < b)
    {p q f p' q' f' : ℝ → ℝ} (hp : ∀ x, HasDerivAt p (p' x) x) (hq : ∀ x, HasDerivAt q (q' x) x)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hpa : p a = f a) (hp'a : p' a = f' a) (hqb : q b = f b) (hq'b : q' b = f' b) :
    ∀ x : ℝ, HasDerivAt (fun t ↦ if t < a then p t else if b < t then q t else f t)
      (if x < a then p' x else if b < x then q' x else f' x) x := by
  let F : ℝ → ℝ := fun t ↦ if t < a then p t else if b < t then q t else f t
  have hunionL : Set.Iic a ∪ Set.Icc a b = Set.Iic b := by
    ext t; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]; constructor
    · intro h; rcases h with h | h <;> linarith
    · intro h; rcases le_or_gt t a with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1.le, h⟩
  have hunionR : Set.Icc a b ∪ Set.Ici b = Set.Ici a := by
    ext t; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]; constructor
    · intro h; rcases h with h | h <;> linarith
    · intro h; rcases le_or_gt b t with h1 | h1
      · exact Or.inr h1
      · exact Or.inl ⟨h, h1.le⟩
  intro x
  rcases lt_trichotomy x a with hxa | hxa_eq | hax
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxa h]
    exact (hp x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hxa) fun t ht ↦
        ite_eq_left_iff.mpr fun h ↦ absurd ht h)
  · rw [hxa_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl a),
      ite_eq_right_iff.mpr fun h ↦ absurd h hab.not_gt]
    have hL : HasDerivWithinAt F (f' a) (Set.Iic a) a := by
      rw [← hp'a]
      refine (hp a).hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simp [F, hpa, hab.not_gt])
      rcases lt_or_eq_of_le (Set.mem_Iic.mp ht) with hta | rfl
      · simp [F, hta]
      · simp [F, hpa, hab.not_gt]
    have hR : HasDerivWithinAt F (f' a) (Set.Icc a b) a :=
      (hf a ⟨le_rfl, hab.le⟩).congr
        (fun t ht ↦ by simp only [F, not_lt.mpr ht.1, not_lt.mpr ht.2, ↓reduceIte])
        (by simp only [F, lt_irrefl a, hab.not_gt, ↓reduceIte])
    exact (hL.union hR).hasDerivAt (by rw [hunionL]; exact Iic_mem_nhds hab)
  · rcases lt_trichotomy x b with hxb | hxb_eq | hbx
    · simp only [not_lt.mpr hax.le, hxb.not_gt, ↓reduceIte]
      exact ((hf x ⟨hax.le, hxb.le⟩).congr
        (fun t ht ↦ by simp only [not_lt.mpr ht.1, not_lt.mpr ht.2, ↓reduceIte])
        (by simp only [not_lt.mpr hax.le, hxb.not_gt, ↓reduceIte])).hasDerivAt
        (mem_of_superset (Ioo_mem_nhds hax hxb) Set.Ioo_subset_Icc_self)
    · rw [hxb_eq]; simp only [not_lt.mpr hab.le, lt_irrefl b, ↓reduceIte]
      have hL : HasDerivWithinAt F (f' b) (Set.Icc a b) b :=
        (hf b ⟨hab.le, le_rfl⟩).congr
          (fun t ht ↦ by simp only [F, not_lt.mpr ht.1, not_lt.mpr ht.2, ↓reduceIte])
          (by simp only [F, not_lt.mpr hab.le, lt_irrefl b, ↓reduceIte])
      have hR : HasDerivWithinAt F (f' b) (Set.Ici b) b := by
        rw [← hq'b]
        refine (hq b).hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simp [F, hqb, not_lt.mpr hab.le])
        rcases lt_or_eq_of_le (Set.mem_Ici.mp ht) with hbt | rfl
        · simp [F, hbt, (hab.trans hbt).not_gt]
        · simp [F, hqb, not_lt.mpr hab.le]
      exact (hL.union hR).hasDerivAt (by rw [hunionR]; exact Ici_mem_nhds hab)
    · simp only [not_lt.mpr (hab.trans hbx).le, hbx, ↓reduceIte]
      exact (hq x).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hbx) fun t ht ↦ by
        have hbt : b < t := ht
        have hta : ¬ t < a := (hab.trans hbt).not_gt
        simp only [hta, hbt, ↓reduceIte])

lemma exists_contDiff_two_extension {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 2 F ∧
      (∀ x ∈ Set.Icc a b, F x = f x) ∧
      (∀ x ∈ Set.Icc a b, deriv F x = derivWithin f (Set.Icc a b) x) := by
  let f₁ : ℝ → ℝ := derivWithin f (Set.Icc a b)
  let f₂ : ℝ → ℝ := derivWithin f₁ (Set.Icc a b)
  have hf₁ : ContDiffOn ℝ 1 f₁ (Set.Icc a b) := hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hf₂ := hf₁.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  let p : ℝ → ℝ := fun x ↦ f a + f₁ a * (x - a) + f₂ a / 2 * (x - a) ^ 2
  let q : ℝ → ℝ := fun x ↦ f b + f₁ b * (x - b) + f₂ b / 2 * (x - b) ^ 2
  let p₁ : ℝ → ℝ := fun x ↦ f₁ a + f₂ a * (x - a)
  let q₁ : ℝ → ℝ := fun x ↦ f₁ b + f₂ b * (x - b)
  let F : ℝ → ℝ := fun x ↦ if x < a then p x else if b < x then q x else f x
  let F₁ : ℝ → ℝ := fun x ↦ if x < a then p₁ x else if b < x then q₁ x else f₁ x
  let F₂ : ℝ → ℝ := fun x ↦ if x < a then f₂ a else if b < x then f₂ b else f₂ x
  have hp_d : ∀ x, HasDerivAt p (p₁ x) x := fun x ↦ by
    have h1 := ((hasDerivAt_id' x).sub_const a).const_mul (f₁ a) |>.const_add (f a)
    have h2 := (HasDerivAt.pow ((hasDerivAt_id' x).sub_const a) 2).const_mul (f₂ a / 2)
    refine (h1.add h2).congr_deriv ?_; simp only [p₁]; ring
  have hq_d : ∀ x, HasDerivAt q (q₁ x) x := fun x ↦ by
    have h1 := ((hasDerivAt_id' x).sub_const b).const_mul (f₁ b) |>.const_add (f b)
    have h2 := (HasDerivAt.pow ((hasDerivAt_id' x).sub_const b) 2).const_mul (f₂ b / 2)
    refine (h1.add h2).congr_deriv ?_; simp only [q₁]; ring
  have hp₁_d : ∀ x, HasDerivAt p₁ (f₂ a) x := fun x ↦ by
    simpa only [p₁, mul_one] using
      (((hasDerivAt_id' x).sub_const a).const_mul (f₂ a)).const_add (f₁ a)
  have hq₁_d : ∀ x, HasDerivAt q₁ (f₂ b) x := fun x ↦ by
    simpa only [q₁, mul_one] using
      (((hasDerivAt_id' x).sub_const b).const_mul (f₂ b)).const_add (f₁ b)
  have hF_d := hasDerivAt_piecewise_Icc hab hp_d hq_d
    (fun x hx ↦ (hf.differentiableOn (by decide) x hx).hasDerivWithinAt)
    (by dsimp only [p]; ring) (by dsimp only [p₁, f₁]; ring)
    (by dsimp only [q]; ring) (by dsimp only [q₁, f₁]; ring)
  have hF₁_d := hasDerivAt_piecewise_Icc hab hp₁_d hq₁_d
    (fun x hx ↦ (hf₁.differentiableOn (by decide : (1 : WithTop ℕ∞) ≠ 0) x hx).hasDerivWithinAt)
    (by dsimp only [p₁]; ring) rfl (by dsimp only [q₁]; ring) rfl
  have hF₂_cont : Continuous F₂ := by
    rw [← continuousOn_univ]
    have h1 : ContinuousOn F₂ (Set.Iic a) :=
      (continuousOn_const (c := f₂ a)).congr fun x hx ↦ by
        rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with hxa | rfl
        · simp [F₂, hxa]
        · simp [F₂, hab.not_gt]
    have h2 : ContinuousOn F₂ (Set.Icc a b) := hf₂.congr fun x hx ↦ by
      simp [F₂, not_lt.mpr hx.1, not_lt.mpr hx.2]; rfl
    have h3 : ContinuousOn F₂ (Set.Ici b) :=
      (continuousOn_const (c := f₂ b)).congr fun x hx ↦ by
        rcases lt_or_eq_of_le (Set.mem_Ici.mp hx) with hbx | rfl
        · simp [F₂, hbx, (hab.trans hbx).not_gt]
        · simp [F₂, not_lt.mpr hab.le]
    have hunion := (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed h3
      (isClosed_Iic.union isClosed_Icc) isClosed_Ici
    have huniv : (Set.Iic a ∪ Set.Icc a b) ∪ Set.Ici b = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ,
        iff_true]
      rcases le_total x a with h | h
      · exact Or.inl (Or.inl h)
      · exact (le_total x b).elim (fun h' ↦ Or.inl (Or.inr ⟨h, h'⟩)) Or.inr
    rwa [huniv] at hunion
  have hF₁_cd : ContDiff ℝ 1 F₁ := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hF₁_d x).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv F₁ = F₂ from funext fun x ↦ (hF₁_d x).deriv, contDiff_zero]; exact hF₂_cont
  have hF_cd : ContDiff ℝ 2 F := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hF_d x).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rwa [show deriv F = F₁ from funext fun x ↦ (hF_d x).deriv]
  exact ⟨F, hF_cd, fun x hx ↦ by simp only [F, not_lt.mpr hx.1, not_lt.mpr hx.2, ↓reduceIte],
    fun x hx ↦ by
      rw [(hF_d x).deriv]
      simp only [not_lt.mpr hx.1, not_lt.mpr hx.2, ↓reduceIte]⟩

lemma inv_shift_bounds {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Ioo (-(thetaParam m / 2)) (2 * thetaParam m)) (k : ℕ) :
    thetaParam m / 2 * ((k + 1 : ℕ) : ℝ) ≤ x + thetaParam m * ((m + k : ℕ) : ℝ) ∧
      0 < 1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)) ∧
      1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)) ≤ 2 / thetaParam m := by
  have hθ := thetaParam_pos hm; have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlow : thetaParam m / 2 * ((k + 1 : ℕ) : ℝ) ≤ x + thetaParam m * ((m + k : ℕ) : ℝ) := by
    push_cast; nlinarith [hx.1]
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hden_pos : thetaParam m / 2 ≤ x + thetaParam m * ((m + k : ℕ) : ℝ) := by nlinarith
  exact ⟨hlow, one_div_pos.mpr (lt_of_lt_of_le (by positivity) hden_pos),
    (one_div_le_one_div_of_le (by positivity) hden_pos).trans_eq (by ring)⟩

lemma inv_shift_pow_le {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Ioo (-(thetaParam m / 2)) (2 * thetaParam m)) (k p : ℕ) :
    ((x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ p)⁻¹ ≤
      (2 / thetaParam m) ^ p * (1 / ((k + 1 : ℕ) : ℝ) ^ p) := by
  have hθ := thetaParam_pos hm
  have hpow := pow_le_pow_left₀ (by positivity) (inv_shift_bounds hm hx k).1 p
  rw [← one_div]
  calc 1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ p
      ≤ 1 / (thetaParam m / 2 * ((k + 1 : ℕ) : ℝ)) ^ p :=
        one_div_le_one_div_of_le (by positivity) hpow
    _ = _ := by
        rw [one_div, one_div, ← inv_pow, ← inv_pow, ← mul_pow]
        congr 1; field_simp [hθ.ne']

lemma branch_hasDerivAt {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Ioo (-(thetaParam m / 2)) (2 * thetaParam m)) (k : ℕ) :
    HasDerivAt (fun y : ℝ ↦ 1 / (y + thetaParam m * ((m + k : ℕ) : ℝ)))
      (-(1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2)) x := by
  have hθ := thetaParam_pos hm
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hden : 0 < x + thetaParam m * ((m + k : ℕ) : ℝ) := by
    linarith [(inv_shift_bounds hm hx k).1, mul_pos (half_pos hθ) hk]
  have hd := HasDerivAt.inv ((hasDerivAt_id' x).add_const (thetaParam m * ((m + k : ℕ) : ℝ)))
    hden.ne'
  refine (hd.congr_of_eventuallyEq (.of_forall fun y ↦ by
    dsimp only [Pi.inv_apply]; rw [one_div])).congr_deriv ?_
  simp only [neg_div, one_div]

private lemma summable_inv_succ_sq : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
    Nat.succ_injective
  simpa only [Function.comp_def, Nat.succ_eq_add_one] using hs

private lemma thetaRuelleOp_extension_deriv {m : ℕ} (hm : 1 ≤ m) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) :
    let s := Set.Ioo (-(thetaParam m / 2)) (2 * thetaParam m)
    ∀ x ∈ s,
      HasDerivAt (thetaRuelleOp m F)
        (∑' k : ℕ, deriv F (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ))) /
          (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2) x ∧
      HasDerivAt
        (fun y ↦ ∑' k : ℕ, deriv F (1 / (y + thetaParam m * ((m + k : ℕ) : ℝ))) /
          (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2)
        (∑' k : ℕ,
          (-(deriv (deriv F) (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ))) /
              (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 4) -
            2 * deriv F (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ))) /
              (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 3)) x ∧
      ContinuousOn
        (fun y ↦ ∑' k : ℕ,
          (-(deriv (deriv F) (1 / (y + thetaParam m * ((m + k : ℕ) : ℝ))) /
              (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 4) -
            2 * deriv F (1 / (y + thetaParam m * ((m + k : ℕ) : ℝ))) /
              (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 3)) s := by
  intro s
  have hθ := thetaParam_pos hm; have h0_mem : (0 : ℝ) ∈ s := ⟨by linarith, by linarith⟩
  have hF1_cd : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hF).2.2
  have hF_diff : Differentiable ℝ F := hF.differentiable (by decide)
  have hF1_diff : Differentiable ℝ (deriv F) := hF1_cd.differentiable (by decide)
  have hF2_cont : Continuous (deriv (deriv F)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hF1_cd).2.2.continuous
  have hd1 : (0 : ℝ) < 2 / thetaParam m := by positivity
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 / thetaParam m)).bddAbove_image
    hF1_diff.continuous.continuousOn.abs
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 / thetaParam m)).bddAbove_image
    hF2_cont.continuousOn.abs
  have hC₁_nn : 0 ≤ C₁ := (abs_nonneg (deriv F 0)).trans (hC₁ ⟨0, ⟨le_rfl, hd1.le⟩, rfl⟩)
  have hC₂_nn : 0 ≤ C₂ :=
    (abs_nonneg (deriv (deriv F) 0)).trans (hC₂ ⟨0, ⟨le_rfl, hd1.le⟩, rfl⟩)
  let u : ℕ → ℝ → ℝ := fun k y ↦ 1 / (y + thetaParam m * ((m + k : ℕ) : ℝ))
  let H' : ℕ → ℝ → ℝ := fun k y ↦ deriv F (u k y) / (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2
  let H'' : ℕ → ℝ → ℝ := fun k y ↦
    -(deriv (deriv F) (u k y) / (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 4) -
      2 * deriv F (u k y) / (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 3
  let w₁ : ℕ → ℝ := fun k ↦ C₁ * (2 / thetaParam m) ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)
  let w₂ : ℕ → ℝ := fun k ↦ (C₂ * (2 / thetaParam m) ^ 4 + 2 * C₁ * (2 / thetaParam m) ^ 3) *
    (1 / ((k + 1 : ℕ) : ℝ) ^ 2)
  have hH'_bdd : ∀ k : ℕ, ∀ y ∈ s, ‖H' k y‖ ≤ w₁ k := fun k y hy ↦ by
    obtain ⟨_, hu_pos, hu_le⟩ := inv_shift_bounds hm hy k
    rw [Real.norm_eq_abs, abs_div, abs_sq, div_eq_mul_inv]
    exact (mul_le_mul (hC₁ ⟨u k y, ⟨hu_pos.le, hu_le⟩, rfl⟩)
      (inv_shift_pow_le hm hy k 2) (by positivity) hC₁_nn).trans_eq (by ring)
  have hH'_d : ∀ k : ℕ, ∀ y ∈ s, HasDerivAt (H' k) (H'' k y) y := fun k y hy ↦ by
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hden : 0 < y + thetaParam m * ((m + k : ℕ) : ℝ) := by
      linarith [(inv_shift_bounds hm hy k).1, mul_pos (half_pos hθ) hk_pos]
    have hd_num := (hF1_diff (u k y)).hasDerivAt.comp y (branch_hasDerivAt hm hy k)
    have hd_den : HasDerivAt (fun z ↦ (z + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2)
        (2 * (y + thetaParam m * ((m + k : ℕ) : ℝ))) y := by
      have hp := HasDerivAt.pow ((hasDerivAt_id' y).add_const (thetaParam m * ((m + k : ℕ) : ℝ))) 2
      refine (hp.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp [Nat.cast_ofNat]
    refine ((hd_num.div hd_den (pow_ne_zero 2 hden.ne')).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [H'', Function.comp_def]; field_simp [hden.ne']
  have hH''_bdd : ∀ k : ℕ, ∀ y ∈ s, ‖H'' k y‖ ≤ w₂ k := fun k y hy ↦ by
    obtain ⟨_, hu_pos, hu_le⟩ := inv_shift_bounds hm hy k
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have h32 : 1 / ((k + 1 : ℕ) : ℝ) ^ 3 ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hk1 (by norm_num : 2 ≤ 3))
    have h42 : 1 / ((k + 1 : ℕ) : ℝ) ^ 4 ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hk1 (by norm_num : 2 ≤ 4))
    have hden_pos : 0 < y + thetaParam m * ((m + k : ℕ) : ℝ) := by
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      linarith [(inv_shift_bounds hm hy k).1, mul_pos (half_pos hθ) hk_pos]
    rw [Real.norm_eq_abs, show H'' k y =
      -(deriv (deriv F) (u k y) / (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 4) +
        -(2 * deriv F (u k y) / (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 3) from sub_eq_add_neg _ _]
    have ht1 : |deriv (deriv F) (u k y) / (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 4| ≤
        C₂ * (2 / thetaParam m) ^ 4 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      rw [abs_div, abs_of_nonneg (pow_nonneg hden_pos.le 4), div_eq_mul_inv]
      exact (mul_le_mul (hC₂ ⟨u k y, ⟨hu_pos.le, hu_le⟩, rfl⟩) (inv_shift_pow_le hm hy k 4)
        (by positivity) hC₂_nn).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h42 (by positivity))
    have ht2 : |2 * deriv F (u k y) / (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 3| ≤
        2 * C₁ * (2 / thetaParam m) ^ 3 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (pow_nonneg hden_pos.le 3),
        div_eq_mul_inv]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hC₁ ⟨u k y, ⟨hu_pos.le, hu_le⟩, rfl⟩)
        (by norm_num)) (inv_shift_pow_le hm hy k 3) (by positivity) (by positivity)).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h32 (by positivity))
    have htri := abs_add_le
      (-(deriv (deriv F) (u k y) / (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 4))
      (-(2 * deriv F (u k y) / (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 3))
    rw [abs_neg, abs_neg] at htri
    exact htri.trans ((add_le_add ht1 ht2).trans_eq (by simp only [w₂]; ring))
  have hw₁ : Summable w₁ := Summable.mul_left _ summable_inv_succ_sq
  have hw₂ : Summable w₂ := Summable.mul_left _ summable_inv_succ_sq
  have hcont_sum : ContinuousOn (fun y ↦ ∑' k : ℕ, H'' k y) s := by
    refine continuousOn_tsum (fun k ↦ ?_) hw₂ hH''_bdd
    have hden_ne : ∀ y ∈ s, y + thetaParam m * ((m + k : ℕ) : ℝ) ≠ 0 := fun y hy ↦ by
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      linarith [(inv_shift_bounds hm hy k).1, mul_pos (half_pos hθ) hk_pos]
    have hu_cont : ContinuousOn (u k) s :=
      continuousOn_const.div (continuousOn_id.add continuousOn_const) hden_ne
    have hp4 : ContinuousOn (fun y ↦ (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 4) s :=
      (continuousOn_id.add continuousOn_const).pow 4
    have hp3 : ContinuousOn (fun y ↦ (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 3) s :=
      (continuousOn_id.add continuousOn_const).pow 3
    have hd1_cont := hF1_diff.continuous.comp_continuousOn hu_cont
    exact (((hF2_cont.comp_continuousOn hu_cont).div hp4
      fun y hy ↦ pow_ne_zero 4 (hden_ne y hy)).neg).sub
      ((continuousOn_const.mul hd1_cont).div hp3 fun y hy ↦ pow_ne_zero 3 (hden_ne y hy))
  intro x hx
  have hd1 := hasDerivAt_tsum_of_isPreconnected hw₁ isOpen_Ioo isPreconnected_Ioo (fun k y hy ↦ by
    have hcomp := (hasDerivAt_const y (F (u k 0))).sub
      ((hF_diff (u k y)).hasDerivAt.comp y (branch_hasDerivAt hm hy k))
    refine hcomp.congr_deriv ?_; simp only [H', div_eq_mul_inv]; ring) hH'_bdd h0_mem
    (by simp [u]) hx
  have hd2 := hasDerivAt_tsum_of_isPreconnected hw₂ isOpen_Ioo isPreconnected_Ioo hH'_d hH''_bdd
    h0_mem (Summable.of_norm_bounded hw₁ fun k ↦ hH'_bdd k 0 h0_mem) hx
  have hd1' : HasDerivAt (thetaRuelleOp m F) (∑' n : ℕ, H' n x) x := by
    refine hd1.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    rw [thetaRuelleOp_def]; congr 1; ext k; simp [u]
  exact ⟨hd1', hd2, hcont_sum⟩

/-- $C^2[0, \theta]$ regularity preservation for `thetaRuelleOp m` when `1 ≤ m`. -/
theorem contDiffOn_thetaRuelleOp {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 (thetaParam m))) :
    ContDiffOn ℝ 2 (thetaRuelleOp m f) (Set.Icc 0 (thetaParam m)) := by
  have hθ := thetaParam_pos hm
  obtain ⟨F, hF, hF_eq, _⟩ := exists_contDiff_two_extension hθ hf
  let s : Set ℝ := Set.Ioo (-(thetaParam m / 2)) (2 * thetaParam m)
  have hext := thetaRuelleOp_extension_deriv hm hF
  have hcd_s : ContDiffOn ℝ 2 (thetaRuelleOp m F) s := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx ↦ (hext x hx).1.differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ContDiffOn.congr ?_ (fun x hx ↦ (hext x hx).1.deriv)⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx ↦ (hext x hx).2.1.differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    exact ((hext 0 ⟨by linarith, by linarith⟩).2.2).congr fun x hx ↦ (hext x hx).2.1.deriv
  refine (hcd_s.mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩).congr fun x hx ↦ ?_
  rw [thetaRuelleOp_def, thetaRuelleOp_def]; congr 1; ext k
  rw [hF_eq _ (by simpa only [zero_add] using branchPoint_mem_Icc hm ⟨le_rfl, hθ.le⟩ k),
    hF_eq _ (branchPoint_mem_Icc hm hx k)]

/-- Exact transfer-weight series representation for `thetaRuelleAux m (thetaRuelleOp m f)`
(`(4.001)`). -/
theorem thetaRuelleAux_thetaRuelleOp {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 (thetaParam m))) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (thetaParam m)) :
    thetaRuelleAux m (thetaRuelleOp m f) x =
      ∑' k : ℕ,
        thetaTransferWeight m (m + k) x *
          thetaRuelleAux m f (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ))) := by
  have hθ := thetaParam_pos hm
  obtain ⟨F, hF, hF_eq, hF_deriv⟩ := exists_contDiff_two_extension hθ hf
  have hx_s : x ∈ Set.Ioo (-(thetaParam m / 2)) (2 * thetaParam m) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have heq_Icc : Set.EqOn (thetaRuelleOp m f) (thetaRuelleOp m F) (Set.Icc 0 (thetaParam m)) :=
    fun y hy ↦ by
      rw [thetaRuelleOp_def, thetaRuelleOp_def]; congr 1; ext k
      rw [hF_eq _ (by simpa only [zero_add] using branchPoint_mem_Icc hm ⟨le_rfl, hθ.le⟩ k),
        hF_eq _ (branchPoint_mem_Icc hm hy k)]
  have hhasW := ((thetaRuelleOp_extension_deriv hm hF x hx_s).1).hasDerivWithinAt.congr
    (fun _ hy ↦ heq_Icc hy) (heq_Icc hx)
  rw [thetaRuelleAux_def, hhasW.derivWithin (uniqueDiffOn_Icc hθ x hx), ← tsum_mul_left]
  congr 1; ext k
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hden1 : 0 < x + thetaParam m * ((m + k : ℕ) : ℝ) := by
    linarith [(inv_shift_bounds hm hx_s k).1, mul_pos (half_pos hθ) hk]
  have hd1 : ((m + k + 1 : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
  have hden2 : 0 < x + thetaParam m * ((m + k + 1 : ℕ) : ℝ) := by
    rw [hd1, mul_add, mul_one]; linarith [hden1, hθ]
  have hden2' : x + thetaParam m * (((m + k : ℕ) : ℝ) + 1) ≠ 0 := hd1 ▸ hden2.ne'
  rw [thetaRuelleAux_def, thetaTransferWeight_def, ← hF_deriv _ (branchPoint_mem_Icc hm hx k), hd1]
  field_simp [hden1.ne', hden2']; ring

/-- Iterates `(thetaRuelleOp m)^[n] f0` remain `C²` on `[0, thetaParam m]` for every `n : ℕ`. -/
theorem contDiffOn_iterate_thetaRuelleOp {m : ℕ} (hm : 1 ≤ m) {f0 : ℝ → ℝ}
    (hf0 : ContDiffOn ℝ 2 f0 (Set.Icc 0 (thetaParam m))) (n : ℕ) :
    ContDiffOn ℝ 2 ((thetaRuelleOp m)^[n] f0) (Set.Icc 0 (thetaParam m)) := by
  induction n with
  | zero => simpa using hf0
  | succ n ih => rw [Function.iterate_succ_apply']; exact contDiffOn_thetaRuelleOp hm ih

/-- Preservation of the left boundary condition `(thetaRuelleOp m)^[n] f0 0 = 0`. -/
theorem iterate_thetaRuelleOp_zero {m : ℕ} {f0 : ℝ → ℝ} (h0 : f0 0 = 0) (n : ℕ) :
    (thetaRuelleOp m)^[n] f0 0 = 0 := by
  cases n with
  | zero => simpa using h0
  | succ n => rw [Function.iterate_succ_apply']; exact thetaRuelleOp_zero m _

/-- Preservation of the right boundary condition `(thetaRuelleOp m)^[n] f0 (thetaParam m) = 1`. -/
theorem iterate_thetaRuelleOp_thetaParam {m : ℕ} (hm : 1 ≤ m) {f0 : ℝ → ℝ}
    (hf0 : ContDiffOn ℝ 2 f0 (Set.Icc 0 (thetaParam m))) (h0 : f0 0 = 0)
    (hθ : f0 (thetaParam m) = 1) (n : ℕ) :
    (thetaRuelleOp m)^[n] f0 (thetaParam m) = 1 := by
  induction n with
  | zero => simpa using hθ
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      thetaRuelleOp_thetaParam hm ((contDiffOn_iterate_thetaRuelleOp hm hf0 n).of_le one_le_two),
      ih, iterate_thetaRuelleOp_zero h0 n, sub_zero]

/-- `thetaRuelleAux m f` is `C¹` on `[0, thetaParam m]` whenever `f` is `C²` there. -/
theorem contDiffOn_thetaRuelleAux {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 (thetaParam m))) :
    ContDiffOn ℝ 1 (thetaRuelleAux m f) (Set.Icc 0 (thetaParam m)) :=
  ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).mul
    (hf.derivWithin (uniqueDiffOn_Icc (thetaParam_pos hm)) (by norm_num))

end RuelleBase

end Papers.arxiv_2309_12654.ThetaExpansion
