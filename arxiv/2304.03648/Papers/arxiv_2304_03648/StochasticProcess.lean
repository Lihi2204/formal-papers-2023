module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaoqing Chen, Ross Bannister, Gavin Shaddick, and James V. Zidek, "On the Stochasticity of
Reanalysis Outputs of 4D-Var", arXiv:2304.03648 (v1), https://arxiv.org/abs/2304.03648v1.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.AEMeasurableSequence
public import Papers.arxiv_2304_03648.CostFunction

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Map

/-!
# Perspective 1: 4D-Var Reanalysis Outputs as Random Objects and Stochastic Processes

This module formalizes Perspective 1 under standard Lean axioms (Section 3, Section 4.1, and
Appendices D.1–D.2 of Chen–Bannister–Shaddick–Zidek, *On the Stochasticity of Reanalysis Outputs
of 4D-Var*, `arXiv:2304.03648v1`):

1. **Random objects, stochastic processes, and realisations (Section 3.1, Section 3.2)**:
   - A stochastic process indexed by `T` with state space `U` on a measurable space `Ω` is a family
     `X : T → Ω → U` whose coordinate maps `X t` are all measurable (`IsStochasticProcess`),
     reducing to a single measurable random object when `T` has one element
     (`isStochasticProcess_unique`).
   - For a fixed sample point `ω : Ω`, the trajectory `t ↦ X t ω` is one realisation (sample path)
     of `X` (`IsRealisation`), including the single-cycle trivial-process realisation
     (`isRealisation_trivial_reanalysisOutput`).
   - Rectangular preimages decompose as coordinatewise intersections (`preimage_univ_pi`), and the
     induced law `P.map f` of a measurable reanalysis output is a Borel probability measure
     (`isProbabilityMeasure_map_reanalysisOutput`).
2. **Lemma 1**:
   - Each single-step linear observation term `G_k(y) = K_k y_k` is continuous hence Borel
     measurable (`measurable_obsGain_mulVec`), with explicit Borel measurable preimages of half-open
     Cartesian boxes `∏_i (-∞, b_i)` (`preimage_pi_Iio_obsGain_mulVec`,
     `measurableSet_preimage_pi_Iio_obsGain_mulVec`).
   - The 4D-Var reanalysis output `X^A_t = 𝒢(Y_t) = L x^B_t + ∑_k K_k Y_{t,k}` is Borel measurable
     (`measurable_analysisState`, `measurable_analysisState_joint`, `measurable_reanalysisOutput`).
3. **Lemma 2**:
   - Both the stationary/unrolled time-indexed collection `{X^A_t : t ∈ ℕ}`
     (`isStochasticProcess_temporalReanalysis`) and the full coupled sequential 4D-Var recursion
     `x^B_{t+1} = M_win x^A_t` (`recursiveReanalysis`,
     `isStochasticProcess_recursiveReanalysis`) form single-sided temporal stochastic processes.
4. **Lemma 3 & Theorem 1**:
   - Proved both for stacked finite-grid 4D-Var vectors in `ℝ^{N · P}` (`spatialComponent`,
     `spatialReanalysis`, `isStochasticProcess_spatialReanalysis`,
     `isRealisation_spatialReanalysis`, `isRealisation_spatialReanalysis_restrict`) and for general
     (possibly countably infinite) spatial index sets `S` with product Borel structure on
     `S → Fin P → ℝ` and finite sub-collections `I : Finset S`
     (`isStochasticProcess_spatialField`, `isRealisation_spatialField`,
     `isStochasticProcess_spatialField_finset`, `isRealisation_spatialField_finset`).

## Main declarations

* `Papers.arxiv_2304_03648.IsStochasticProcess`, `Papers.arxiv_2304_03648.IsRealisation`,
  `Papers.arxiv_2304_03648.isStochasticProcess_unique`,
  `Papers.arxiv_2304_03648.preimage_univ_pi`.
* `Papers.arxiv_2304_03648.measurable_obsGain_mulVec`,
  `Papers.arxiv_2304_03648.preimage_pi_Iio_obsGain_mulVec`,
  `Papers.arxiv_2304_03648.measurableSet_preimage_pi_Iio_obsGain_mulVec`,
  `Papers.arxiv_2304_03648.measurable_analysisState`,
  `Papers.arxiv_2304_03648.measurable_analysisState_joint`,
  `Papers.arxiv_2304_03648.reanalysisOutput`,
  `Papers.arxiv_2304_03648.measurable_reanalysisOutput`,
  `Papers.arxiv_2304_03648.isProbabilityMeasure_map_reanalysisOutput`,
  `Papers.arxiv_2304_03648.isRealisation_trivial_reanalysisOutput`.
* `Papers.arxiv_2304_03648.isStochasticProcess_temporalReanalysis`,
  `Papers.arxiv_2304_03648.recursiveReanalysis`,
  `Papers.arxiv_2304_03648.isStochasticProcess_recursiveReanalysis`.
* `Papers.arxiv_2304_03648.spatialComponent`, `Papers.arxiv_2304_03648.spatialReanalysis`,
  `Papers.arxiv_2304_03648.isStochasticProcess_spatialReanalysis`,
  `Papers.arxiv_2304_03648.isRealisation_spatialReanalysis`,
  `Papers.arxiv_2304_03648.isRealisation_spatialReanalysis_restrict`,
  `Papers.arxiv_2304_03648.isStochasticProcess_spatialField`,
  `Papers.arxiv_2304_03648.isRealisation_spatialField`,
  `Papers.arxiv_2304_03648.isStochasticProcess_spatialField_finset`,
  `Papers.arxiv_2304_03648.isRealisation_spatialField_finset`.

## Source correspondence

* `main.tex` (`arXiv:2304.03648v1`):
  * Section 3.1 & Section 3.2:
    `IsStochasticProcess`, `IsRealisation`, `isStochasticProcess_unique`,
    `isRealisation_trivial_reanalysisOutput`.
  * Section 4.1, Lemma 1:
    `preimage_univ_pi`, `measurable_obsGain_mulVec`, `preimage_pi_Iio_obsGain_mulVec`,
    `measurableSet_preimage_pi_Iio_obsGain_mulVec`, `measurable_analysisState`,
    `measurable_reanalysisOutput`, `isProbabilityMeasure_map_reanalysisOutput`.
  * Section 4.1, Lemma 2:
    `isStochasticProcess_temporalReanalysis`, `isStochasticProcess_recursiveReanalysis`.
  * Section 4.1 & Appendix D.1, Lemma 3:
    `spatialComponent`, `isStochasticProcess_spatialReanalysis`, `isStochasticProcess_spatialField`,
    `isStochasticProcess_spatialField_finset`.
  * Section 4.1 & Appendix D.2, Theorem 1: `isRealisation_spatialReanalysis`,
    `isRealisation_spatialReanalysis_restrict`, `isRealisation_spatialField`,
    `isRealisation_spatialField_finset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03648

open MeasureTheory Set

/-! ### 1. Stochastic Processes and Realisations -/

section ProcessConcepts

/-- A stochastic process indexed by `T` with state space `U` on a measurable space `Ω` is a family
`X : T → Ω → U` such that every coordinate map `X t : Ω → U` is measurable. -/
@[expose] def IsStochasticProcess {T Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (X : T → Ω → U) : Prop :=
  ∀ t : T, Measurable (X t)

/-- Definitional unfolding of `IsStochasticProcess`. -/
lemma isStochasticProcess_def {T Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (X : T → Ω → U) :
    IsStochasticProcess X = (∀ t : T, Measurable (X t)) := rfl

@[simp, grind =]
lemma isStochasticProcess_iff {T Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (X : T → Ω → U) :
    IsStochasticProcess X ↔ ∀ t : T, Measurable (X t) := Iff.rfl

/-- A deterministic trajectory `x : T → U` is one realisation (sample path) of a stochastic
process `X : T → Ω → U` if `X` is a stochastic process and there exists a fixed sample point
`ω : Ω` such that `x t = X t ω` for every `t : T`. -/
@[expose] def IsRealisation {T Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (X : T → Ω → U) (x : T → U) : Prop :=
  IsStochasticProcess X ∧ ∃ ω : Ω, ∀ t : T, x t = X t ω

/-- Definitional unfolding of `IsRealisation`. -/
lemma isRealisation_def {T Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (X : T → Ω → U) (x : T → U) :
    IsRealisation X x = (IsStochasticProcess X ∧ ∃ ω : Ω, ∀ t : T, x t = X t ω) := rfl

@[simp, grind =]
lemma isRealisation_iff {T Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (X : T → Ω → U) (x : T → U) :
    IsRealisation X x ↔ IsStochasticProcess X ∧ ∃ ω : Ω, ∀ t : T, x t = X t ω := Iff.rfl

/-- When the index type `T` has a unique element, `X` is a stochastic process if and only if its
single component `X default` is a measurable random object. -/
theorem isStochasticProcess_unique {T Ω U : Type*} [Unique T] [MeasurableSpace Ω]
    [MeasurableSpace U] (X : T → Ω → U) :
    IsStochasticProcess X ↔ Measurable (X default) := by
  constructor
  · intro h; exact h default
  · intro h t; rw [Unique.eq_default t]; exact h

/-- Reindexing or restricting a stochastic process along any map `ι : T' → T` preserves the
stochastic process property. -/
theorem IsStochasticProcess.comp_index {T T' Ω U : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] {X : T → Ω → U} (hX : IsStochasticProcess X) (ι : T' → T) :
    IsStochasticProcess (fun s ↦ X (ι s)) :=
  fun s ↦ hX (ι s)

/-- Reindexing or restricting a realisation along any map `ι : T' → T` yields a realisation of the
restricted stochastic process. -/
theorem IsRealisation.comp_index {T T' Ω U : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] {X : T → Ω → U} {x : T → U} (hx : IsRealisation X x) (ι : T' → T) :
    IsRealisation (fun s ↦ X (ι s)) (fun s ↦ x (ι s)) :=
  ⟨hx.1.comp_index ι, hx.2.imp fun _ hω s ↦ hω (ι s)⟩

/-- Coordinatewise intersection formula for the preimage of a Cartesian product rectangle
$\prod_i B_i$ under any product-valued map $f : \Omega \to \prod_i E_i$. -/
theorem preimage_univ_pi {Ω ι : Type*} {E : ι → Type*} (f : Ω → ∀ i, E i)
    (B : ∀ i, Set (E i)) :
    f ⁻¹' Set.univ.pi B = ⋂ i : ι, {ω : Ω | f ω i ∈ B i} := by
  ext ω
  simp [Set.mem_pi, Set.mem_iInter]

end ProcessConcepts

/-! ### 2. Measurability and Induced Law of the 4D-Var Reanalysis Output -/

section RandomObject

variable {n m W : ℕ}

/-- Each single-step linear observation gain map $G_k(y) = K_k y$ is continuous, hence Borel
measurable from $\mathbb{R}^m$ to $\mathbb{R}^n$. -/
theorem measurable_obsGain_mulVec (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) (k : Fin W) :
    Measurable (fun y : Fin m → ℝ ↦ (obsGain Binv Rinv A k).mulVec y) :=
  (Matrix.mulVecLin (obsGain Binv Rinv A k)).continuous_of_finiteDimensional.measurable

/-- Explicit preimage formula for half-open Cartesian boxes $\prod_{i=1}^n (-\infty, b_i)$ under
the linear observation gain map $G_k(y) = K_k y$. -/
theorem preimage_pi_Iio_obsGain_mulVec (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) (k : Fin W) (b : Fin n → ℝ) :
    (fun y : Fin m → ℝ ↦ (obsGain Binv Rinv A k).mulVec y) ⁻¹'
        Set.univ.pi (fun i ↦ Set.Iio (b i)) =
      ⋂ i : Fin n, {y : Fin m → ℝ | (obsGain Binv Rinv A k).mulVec y i < b i} :=
  preimage_univ_pi _ _

/-- Preimages of half-open Cartesian boxes $\prod_{i=1}^n (-\infty, b_i)$ under $G_k(y) = K_k y$
are Borel measurable sets in $\mathbb{R}^m$. -/
theorem measurableSet_preimage_pi_Iio_obsGain_mulVec (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) (k : Fin W) (b : Fin n → ℝ) :
    MeasurableSet
      ((fun y : Fin m → ℝ ↦ (obsGain Binv Rinv A k).mulVec y) ⁻¹'
        Set.univ.pi (fun i ↦ Set.Iio (b i))) :=
  (measurable_obsGain_mulVec Binv Rinv A k) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio)

/-- For fixed background state $x^B \in \mathbb{R}^n$, the 4D-Var analysis map
$\mathcal{G}(y) = L x^B + \sum_k K_k y_k$ is Borel measurable from $(\mathbb{R}^m)^W$ to
$\mathbb{R}^n$. -/
theorem measurable_analysisState (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) (xB : Fin n → ℝ) :
    Measurable (fun y : Fin W → Fin m → ℝ ↦ analysisState Binv Rinv A xB y) :=
  (continuous_analysisState Binv Rinv A xB).measurable

/-- Joint Borel measurability of the coupled 4D-Var analysis map
$(x^B, y) \mapsto \mathfrak{G}(x^B, y) = L x^B + \sum_k K_k y_k$. -/
theorem measurable_analysisState_joint (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin W → Fin m → ℝ) ↦
      analysisState Binv Rinv A p.1 p.2) :=
  (continuous_analysisState_joint Binv Rinv A).measurable

/-- General form of the 4D-Var reanalysis output $X^A(\omega) = \mathcal{G}(Y(\omega))$ evaluated
on a random window-observation family $Y : \Omega \to (\mathrm{Fin}\, W \to \mathrm{Fin}\, m \to
\mathbb{R})$. -/
noncomputable def reanalysisOutput {Ω : Type*} (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (Y : Ω → Fin W → Fin m → ℝ) (ω : Ω) : Fin n → ℝ :=
  analysisState Binv Rinv A xB (Y ω)

/-- Definitional unfolding of `reanalysisOutput`. -/
lemma reanalysisOutput_def {Ω : Type*} (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (Y : Ω → Fin W → Fin m → ℝ) (ω : Ω) :
    reanalysisOutput Binv Rinv A xB Y ω = analysisState Binv Rinv A xB (Y ω) := by rfl

@[simp, grind =]
lemma reanalysisOutput_apply {Ω : Type*} (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (Y : Ω → Fin W → Fin m → ℝ) (ω : Ω) :
    reanalysisOutput Binv Rinv A xB Y ω = analysisState Binv Rinv A xB (Y ω) := by rfl

/-- For any measurable window-observation family $Y$ on $(\Omega, \mathcal{A})$, the 4D-Var
reanalysis output $X^A = \mathcal{G}(Y)$ is a measurable $\mathbb{R}^n$-valued random object. -/
theorem measurable_reanalysisOutput {Ω : Type*} [MeasurableSpace Ω]
    (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) {Y : Ω → Fin W → Fin m → ℝ} (hY : Measurable Y) :
    Measurable (reanalysisOutput Binv Rinv A xB Y) :=
  (measurable_analysisState Binv Rinv A xB).comp hY

/-- On a probability space $(\Omega, \mathcal{A}, P)$, the pushforward law $P \mathcal{G}^{-1}$ of
the 4D-Var reanalysis output on $(\mathbb{R}^n, \mathcal{B}(\mathbb{R}^n))$ is a probability
measure. -/
theorem isProbabilityMeasure_map_reanalysisOutput {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) {Y : Ω → Fin W → Fin m → ℝ} (hY : Measurable Y) :
    IsProbabilityMeasure (P.map (reanalysisOutput Binv Rinv A xB Y)) :=
  ⟨by rw [Measure.map_apply (measurable_reanalysisOutput Binv Rinv A xB hY) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

/-- Each single-cycle reanalysis output $x^A_t = X^A_t(\omega_t)$ is one realisation of the
corresponding `Unit`-indexed trivial stochastic process. -/
theorem isRealisation_trivial_reanalysisOutput {Ω : Type*} [MeasurableSpace Ω]
    (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) {Y : Ω → Fin W → Fin m → ℝ} (hY : Measurable Y) (ωt : Ω) :
    IsRealisation (fun _ : Unit ↦ reanalysisOutput Binv Rinv A xB Y)
      (fun _ : Unit ↦ analysisState Binv Rinv A xB (Y ωt)) :=
  ⟨fun _ ↦ measurable_reanalysisOutput Binv Rinv A xB hY, ωt, fun _ ↦ by rfl⟩

end RandomObject

/-! ### 3. Single-Sided Temporal Stochastic Process -/

section TemporalProcess

variable {n m W : ℕ}

/-- The time-indexed collection of 4D-Var reanalysis outputs $\{X^A_t : t \in \mathbb{N}\}$ defined
on a common measurable space $(\Omega, \mathcal{A})$ is a single-sided temporal stochastic
process. -/
theorem isStochasticProcess_temporalReanalysis {Ω : Type*} [MeasurableSpace Ω]
    (Binv : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Rinv : ℕ → Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : ℕ → Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : ℕ → Fin n → ℝ)
    {Y : ℕ → Ω → Fin W → Fin m → ℝ} (hY : ∀ t, Measurable (Y t)) :
    IsStochasticProcess
      (fun t : ℕ ↦ reanalysisOutput (Binv t) (Rinv t) (A t) (xB t) (Y t)) :=
  fun t ↦ measurable_reanalysisOutput (Binv t) (Rinv t) (A t) (xB t) (hY t)

/-- Coupled sequential 4D-Var recursion in which the background state at cycle $t + 1$ is
propagated from the previous cycle's analysis output via $x^B_{t+1} = M_{\mathrm{win}, t} x^A_t$. -/
noncomputable def recursiveReanalysis {Ω : Type*}
    (Binv : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Rinv : ℕ → Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : ℕ → Fin W → Matrix (Fin m) (Fin n) ℝ)
    (Mwin : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (xB0 : Ω → Fin n → ℝ)
    (Y : ℕ → Ω → Fin W → Fin m → ℝ) : ℕ → Ω → Fin n → ℝ
  | 0, ω => analysisState (Binv 0) (Rinv 0) (A 0) (xB0 ω) (Y 0 ω)
  | t + 1, ω =>
      analysisState (Binv (t + 1)) (Rinv (t + 1)) (A (t + 1))
        ((Mwin t).mulVec (recursiveReanalysis Binv Rinv A Mwin xB0 Y t ω)) (Y (t + 1) ω)

@[simp, grind =]
lemma recursiveReanalysis_zero {Ω : Type*}
    (Binv : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Rinv : ℕ → Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : ℕ → Fin W → Matrix (Fin m) (Fin n) ℝ)
    (Mwin : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (xB0 : Ω → Fin n → ℝ) (Y : ℕ → Ω → Fin W → Fin m → ℝ) (ω : Ω) :
    recursiveReanalysis Binv Rinv A Mwin xB0 Y 0 ω =
      analysisState (Binv 0) (Rinv 0) (A 0) (xB0 ω) (Y 0 ω) := by rfl

@[simp, grind =]
lemma recursiveReanalysis_succ {Ω : Type*}
    (Binv : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Rinv : ℕ → Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : ℕ → Fin W → Matrix (Fin m) (Fin n) ℝ)
    (Mwin : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (xB0 : Ω → Fin n → ℝ) (Y : ℕ → Ω → Fin W → Fin m → ℝ) (t : ℕ) (ω : Ω) :
    recursiveReanalysis Binv Rinv A Mwin xB0 Y (t + 1) ω =
      analysisState (Binv (t + 1)) (Rinv (t + 1)) (A (t + 1))
        ((Mwin t).mulVec (recursiveReanalysis Binv Rinv A Mwin xB0 Y t ω)) (Y (t + 1) ω) := by rfl

/-- The full coupled sequential 4D-Var recursion with measurable initial guess $x^B_0$ and feedback
$x^B_{t+1} = M_{\mathrm{win}, t} x^A_t$ is a single-sided temporal stochastic process. -/
theorem isStochasticProcess_recursiveReanalysis {Ω : Type*} [MeasurableSpace Ω]
    (Binv : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Rinv : ℕ → Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : ℕ → Fin W → Matrix (Fin m) (Fin n) ℝ)
    (Mwin : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {xB0 : Ω → Fin n → ℝ} (hxB0 : Measurable xB0)
    {Y : ℕ → Ω → Fin W → Fin m → ℝ} (hY : ∀ t, Measurable (Y t)) :
    IsStochasticProcess (recursiveReanalysis Binv Rinv A Mwin xB0 Y) := by
  intro t
  induction t with
  | zero =>
    exact (measurable_analysisState_joint (Binv 0) (Rinv 0) (A 0)).comp (hxB0.prodMk (hY 0))
  | succ t ih =>
    have hM : Measurable (fun ω ↦ (Mwin t).mulVec
        (recursiveReanalysis Binv Rinv A Mwin xB0 Y t ω)) :=
      (Matrix.mulVecLin (Mwin t)).continuous_of_finiteDimensional.measurable.comp ih
    exact (measurable_analysisState_joint (Binv (t + 1)) (Rinv (t + 1)) (A (t + 1))).comp
      (hM.prodMk (hY (t + 1)))

end TemporalProcess

/-! ### 4. Spatial Stochastic Process and Single-Time Realisation -/

section SpatialProcess

variable {N P m W : ℕ}

/-- Spatial block projection extracting the $P$-dimensional vector of atmospheric compositions at
grid location $s \in \mathrm{Fin}\, N$ from a stacked state vector in $\mathbb{R}^{N \cdot P}$ via
`finProdFinEquiv : Fin N × Fin P ≃ Fin (N * P)`. -/
def spatialComponent (x : Fin (N * P) → ℝ) (s : Fin N) : Fin P → ℝ :=
  fun p ↦ x (finProdFinEquiv (s, p))

/-- Definitional unfolding of `spatialComponent`. -/
lemma spatialComponent_def (x : Fin (N * P) → ℝ) (s : Fin N) (p : Fin P) :
    spatialComponent x s p = x (finProdFinEquiv (s, p)) := by rfl

@[simp, grind =]
lemma spatialComponent_apply (x : Fin (N * P) → ℝ) (s : Fin N) (p : Fin P) :
    spatialComponent x s p = x (finProdFinEquiv (s, p)) := by rfl

/-- Spatial block projection `x ↦ spatialComponent x s` is continuous. -/
theorem continuous_spatialComponent (s : Fin N) :
    Continuous (fun x : Fin (N * P) → ℝ ↦ spatialComponent x s) :=
  continuous_pi fun p ↦ continuous_apply (finProdFinEquiv (s, p))

/-- Spatial block projection `x ↦ spatialComponent x s` is Borel measurable. -/
theorem measurable_spatialComponent (s : Fin N) :
    Measurable (fun x : Fin (N * P) → ℝ ↦ spatialComponent x s) :=
  (continuous_spatialComponent s).measurable

/-- Spatial random field $X^A_s(t)(\omega) \in \mathbb{R}^P$ at grid location
$s \in \mathrm{Fin}\, N$ extracted from the 4D-Var reanalysis output at a fixed time step. -/
noncomputable def spatialReanalysis {Ω : Type*}
    (Binv : Matrix (Fin (N * P)) (Fin (N * P)) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin (N * P)) ℝ)
    (xB : Fin (N * P) → ℝ) (Y : Ω → Fin W → Fin m → ℝ)
    (s : Fin N) (ω : Ω) : Fin P → ℝ :=
  spatialComponent (reanalysisOutput Binv Rinv A xB Y ω) s

/-- Definitional unfolding of `spatialReanalysis`. -/
lemma spatialReanalysis_def {Ω : Type*}
    (Binv : Matrix (Fin (N * P)) (Fin (N * P)) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin (N * P)) ℝ)
    (xB : Fin (N * P) → ℝ) (Y : Ω → Fin W → Fin m → ℝ)
    (s : Fin N) (ω : Ω) :
    spatialReanalysis Binv Rinv A xB Y s ω =
      spatialComponent (reanalysisOutput Binv Rinv A xB Y ω) s := by rfl

/-- At a fixed assimilation cycle, the spatially indexed collection of 4D-Var reanalysis outputs
$\{X^A_s(t) : s \in \mathrm{Fin}\, N\}$ is a spatial stochastic process with values in
$\mathbb{R}^P$. -/
theorem isStochasticProcess_spatialReanalysis {Ω : Type*} [MeasurableSpace Ω]
    (Binv : Matrix (Fin (N * P)) (Fin (N * P)) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin (N * P)) ℝ)
    (xB : Fin (N * P) → ℝ) {Y : Ω → Fin W → Fin m → ℝ} (hY : Measurable Y) :
    IsStochasticProcess (spatialReanalysis Binv Rinv A xB Y) :=
  fun s ↦ (measurable_spatialComponent s).comp (measurable_reanalysisOutput Binv Rinv A xB hY)

/-- At a fixed assimilation cycle and fixed sample observation $\omega_t \in \Omega$, the spatial
field $\{x^A_s(t) : s \in \mathrm{Fin}\, N\}$ of 4D-Var reanalysis outputs is one realisation of
the spatial stochastic process `spatialReanalysis`. -/
theorem isRealisation_spatialReanalysis {Ω : Type*} [MeasurableSpace Ω]
    (Binv : Matrix (Fin (N * P)) (Fin (N * P)) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin (N * P)) ℝ)
    (xB : Fin (N * P) → ℝ) {Y : Ω → Fin W → Fin m → ℝ} (hY : Measurable Y)
    (ωt : Ω) :
    IsRealisation (spatialReanalysis Binv Rinv A xB Y)
      (fun s ↦ spatialComponent (analysisState Binv Rinv A xB (Y ωt)) s) :=
  ⟨isStochasticProcess_spatialReanalysis Binv Rinv A xB hY, ωt, fun _ ↦ by rfl⟩

/-- For any spatial sub-collection `ι : S' → Fin N`, the restricted reanalysis outputs form one
realisation of the restricted spatial stochastic process. -/
theorem isRealisation_spatialReanalysis_restrict {Ω S' : Type*} [MeasurableSpace Ω]
    (Binv : Matrix (Fin (N * P)) (Fin (N * P)) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin (N * P)) ℝ)
    (xB : Fin (N * P) → ℝ) {Y : Ω → Fin W → Fin m → ℝ} (hY : Measurable Y)
    (ωt : Ω) (ι : S' → Fin N) :
    IsRealisation (fun s ↦ spatialReanalysis Binv Rinv A xB Y (ι s))
      (fun s ↦ spatialComponent (analysisState Binv Rinv A xB (Y ωt)) (ι s)) :=
  (isRealisation_spatialReanalysis Binv Rinv A xB hY ωt).comp_index ι

/-- Over an arbitrary (finite or infinite) spatial index type `S`, any product-measurable random
reanalysis field `XA : Ω → (S → Fin P → ℝ)` defines an `S`-indexed spatial stochastic process
`s ↦ (ω ↦ XA ω s)`. -/
theorem isStochasticProcess_spatialField {Ω S : Type*} [MeasurableSpace Ω]
    {XA : Ω → S → Fin P → ℝ} (hXA : Measurable XA) :
    IsStochasticProcess (fun s : S ↦ fun ω ↦ XA ω s) :=
  fun s ↦ (measurable_pi_apply s).comp hXA

/-- Over an arbitrary (finite or infinite) spatial index type `S`, evaluating a product-measurable
reanalysis field `XA : Ω → (S → Fin P → ℝ)` at a fixed sample observation `ωt : Ω` yields one
realisation of the `S`-indexed spatial stochastic process. -/
theorem isRealisation_spatialField {Ω S : Type*} [MeasurableSpace Ω]
    {XA : Ω → S → Fin P → ℝ} (hXA : Measurable XA) (ωt : Ω) :
    IsRealisation (fun s : S ↦ fun ω ↦ XA ω s) (fun s : S ↦ XA ωt s) :=
  ⟨isStochasticProcess_spatialField hXA, ωt, fun _ ↦ by rfl⟩

/-- Restricting a spatial stochastic process over an arbitrary index set `S` to any finite subset
`I : Finset S` yields a finite-domain spatial stochastic process. -/
theorem isStochasticProcess_spatialField_finset {Ω S : Type*} [MeasurableSpace Ω]
    {XA : Ω → S → Fin P → ℝ} (hXA : Measurable XA) (I : Finset S) :
    IsStochasticProcess (fun s : I ↦ fun ω ↦ XA ω s.1) :=
  (isStochasticProcess_spatialField hXA).comp_index Subtype.val

/-- Restricting the spatial reanalysis field `s ↦ XA ωt s` to any finite spatial subset
`I : Finset S` yields one realisation of the restricted finite-domain spatial stochastic
process. -/
theorem isRealisation_spatialField_finset {Ω S : Type*} [MeasurableSpace Ω]
    {XA : Ω → S → Fin P → ℝ} (hXA : Measurable XA) (ωt : Ω) (I : Finset S) :
    IsRealisation (fun s : I ↦ fun ω ↦ XA ω s.1) (fun s : I ↦ XA ωt s.1) :=
  (isRealisation_spatialField hXA ωt).comp_index Subtype.val

end SpatialProcess

end Papers.arxiv_2304_03648
