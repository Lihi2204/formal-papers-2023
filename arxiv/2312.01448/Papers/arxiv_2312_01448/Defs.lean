module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. R. Yusupov, M. Ehrhardt, Kh. Sh.
   Matyokubov, D. U. Matrasulov, "Driven transparent quantum graphs", arXiv:2312.01448 (v1),
   https://arxiv.org/abs/2312.01448v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.TruncatedGreen
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Norm

/-!
# Shared Carriers and Boundary Conditions for Driven Transparent Quantum Graphs

Shared canonical metric-graph carriers, vertex matching conditions (generalized continuity and
weighted current conservation), transparency sum rules, and 1D stationary Schrödinger and TBC
predicates for `arXiv:2312.01448v1`.

## Main declarations

* `Papers.arxiv_2312_01448.starGraphRays`,
  `Papers.arxiv_2312_01448.finiteStarGraph`: star metric graphs built on
  `MetricGraph.starRayGraph` and `MetricGraph.ofEdgeLen`.
* `Papers.arxiv_2312_01448.SatisfiesContinuity`,
  `Papers.arxiv_2312_01448.SatisfiesCurrentConservation`,
  `Papers.arxiv_2312_01448.SatisfiesRealContinuity`,
  `Papers.arxiv_2312_01448.SatisfiesRealCurrentConservation`: vertex continuity (`bc1`) and
  current conservation (`bc2`), plus `rescaledStarRayFun` and `rescaledFiniteStarFun` bridges
  to single-valued functions on `MetricGraph.Point`.
* `Papers.arxiv_2312_01448.SumRule`, `Papers.arxiv_2312_01448.MultiLeadSumRule`: single-lead
  and multi-lead vertex transparency sum rules.
* `Papers.arxiv_2312_01448.tbcSqrt`, `Papers.arxiv_2312_01448.secondOrderTBCCoeff`,
  `Papers.arxiv_2312_01448.fourthOrderTBCCoeff`: upper-half-plane square-root branch and
  second-order and fourth-order TBC boundary coefficients.
* `Papers.arxiv_2312_01448.SolvesHelmholtz1D`,
  `Papers.arxiv_2312_01448.SolvesRealHelmholtz1D`,
  `Papers.arxiv_2312_01448.SolvesSchrodinger1D`: stationary 1D ODE solution predicates.

## Source correspondence

* `main.tex` (`arXiv:2312.01448v1`):
  - `eq::1`, `tbc1d1`, `tbc1d2`: `SolvesSchrodinger1D`, `tbcSqrt`, `secondOrderTBCCoeff`,
    `fourthOrderTBCCoeff`.
  - `se`, `bc1`, `bc2`, `sumrule`, Eq. (443): `starGraphRays`, `SatisfiesContinuity`,
    `SatisfiesCurrentConservation`, `SumRule`, `MultiLeadSumRule`.
  - Section 4 (`fig::star`): `finiteStarGraph`, `SolvesRealHelmholtz1D`,
    `SatisfiesRealContinuity`, `SatisfiesRealCurrentConservation`.

## Formalization Notes

None in shared definitions (errata are established in the respective section modules and
documented in `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2312_01448

open Finset

/-! ### 1. Metric Star-Graph Carriers -/

/-- The semi-infinite `N`-bond star metric graph with a single central vertex `()` and `N`
unbounded rays `j : Fin N` parameterized on `[0, ∞)`, built on `MetricGraph.starRayGraph`. -/
def starGraphRays (N : ℕ) : MetricGraph Unit Empty (Fin N) :=
  MetricGraph.starRayGraph (Fin N)

/-- Definitional unfolding of `starGraphRays`. -/
theorem starGraphRays_def (N : ℕ) :
    starGraphRays N = MetricGraph.starRayGraph (Fin N) :=
  starGraphRays.eq_1 N

@[simp]
theorem starGraphRays_rayOrigin (N : ℕ) (j : Fin N) :
    (starGraphRays N).rayOrigin j = () := by
  rw [starGraphRays_def]

/-- The finite `N`-bond star metric graph with central vertex `none`, `N` outer vertices
`some j`, and bounded edges of lengths `L j > 0` oriented from `none` to `some j`. -/
def finiteStarGraph {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    MetricGraph (Option (Fin N)) (Fin N) Empty :=
  MetricGraph.ofEdgeLen (fun _ ↦ none) some L hL Empty.elim

/-- Definitional unfolding of `finiteStarGraph`. -/
theorem finiteStarGraph_def {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    finiteStarGraph L hL = MetricGraph.ofEdgeLen (fun _ ↦ none) some L hL Empty.elim :=
  finiteStarGraph.eq_1 L hL

@[simp]
theorem finiteStarGraph_src {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (j : Fin N) :
    (finiteStarGraph L hL).src j = none := by
  rw [finiteStarGraph_def]; simp

@[simp]
theorem finiteStarGraph_tgt {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (j : Fin N) :
    (finiteStarGraph L hL).tgt j = some j := by
  rw [finiteStarGraph_def]; simp

@[simp]
theorem finiteStarGraph_edgeLen {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (j : Fin N) :
    (finiteStarGraph L hL).edgeLen j = L j := by
  rw [finiteStarGraph_def]; simp

/-! ### 2. Generalized Continuity and Current Conservation -/

/-- Generalized vertex continuity condition `bc1`:
`α_1 ψ_1(0) = α_2 ψ_2(0) = ⋯ = α_N ψ_N(0)`. -/
def SatisfiesContinuity {N : ℕ} (α : Fin N → ℝ) (ψ : Fin N → ℝ → ℂ) : Prop :=
  ∀ j₁ j₂ : Fin N, (α j₁ : ℂ) * ψ j₁ 0 = (α j₂ : ℂ) * ψ j₂ 0

/-- Definitional unfolding of `SatisfiesContinuity`. -/
theorem satisfiesContinuity_def {N : ℕ} (α : Fin N → ℝ) (ψ : Fin N → ℝ → ℂ) :
    SatisfiesContinuity α ψ =
      ∀ j₁ j₂ : Fin N, (α j₁ : ℂ) * ψ j₁ 0 = (α j₂ : ℂ) * ψ j₂ 0 :=
  SatisfiesContinuity.eq_1 α ψ

@[simp]
theorem satisfiesContinuity_iff {N : ℕ} {α : Fin N → ℝ} {ψ : Fin N → ℝ → ℂ} :
    SatisfiesContinuity α ψ ↔
      ∀ j₁ j₂ : Fin N, (α j₁ : ℂ) * ψ j₁ 0 = (α j₂ : ℂ) * ψ j₂ 0 := by
  rw [satisfiesContinuity_def]

/-- Generalized vertex current conservation condition `bc2`:
`∑_{j=1}^N α_j⁻¹ (dψ_j/dx)(0) = 0`. -/
def SatisfiesCurrentConservation {N : ℕ} (α : Fin N → ℝ) (ψ : Fin N → ℝ → ℂ) : Prop :=
  ∑ j : Fin N, (α j : ℂ)⁻¹ * deriv (ψ j) 0 = 0

/-- Definitional unfolding of `SatisfiesCurrentConservation`. -/
theorem satisfiesCurrentConservation_def {N : ℕ} (α : Fin N → ℝ) (ψ : Fin N → ℝ → ℂ) :
    SatisfiesCurrentConservation α ψ =
      (∑ j : Fin N, (α j : ℂ)⁻¹ * deriv (ψ j) 0 = 0) :=
  SatisfiesCurrentConservation.eq_1 α ψ

@[simp]
theorem satisfiesCurrentConservation_iff {N : ℕ} {α : Fin N → ℝ} {ψ : Fin N → ℝ → ℂ} :
    SatisfiesCurrentConservation α ψ ↔ ∑ j : Fin N, (α j : ℂ)⁻¹ * deriv (ψ j) 0 = 0 := by
  rw [satisfiesCurrentConservation_def]

/-- Real-valued generalized vertex continuity condition `bc1` at `x = 0`. -/
def SatisfiesRealContinuity {N : ℕ} (α : Fin N → ℝ) (ψ : Fin N → ℝ → ℝ) : Prop :=
  ∀ j₁ j₂ : Fin N, α j₁ * ψ j₁ 0 = α j₂ * ψ j₂ 0

/-- Definitional unfolding of `SatisfiesRealContinuity`. -/
theorem satisfiesRealContinuity_def {N : ℕ} (α : Fin N → ℝ) (ψ : Fin N → ℝ → ℝ) :
    SatisfiesRealContinuity α ψ = ∀ j₁ j₂ : Fin N, α j₁ * ψ j₁ 0 = α j₂ * ψ j₂ 0 :=
  SatisfiesRealContinuity.eq_1 α ψ

@[simp]
theorem satisfiesRealContinuity_iff {N : ℕ} {α : Fin N → ℝ} {ψ : Fin N → ℝ → ℝ} :
    SatisfiesRealContinuity α ψ ↔ ∀ j₁ j₂ : Fin N, α j₁ * ψ j₁ 0 = α j₂ * ψ j₂ 0 := by
  rw [satisfiesRealContinuity_def]

/-- Real-valued vertex current conservation condition `bc2` at `x = 0`. -/
def SatisfiesRealCurrentConservation {N : ℕ} (α : Fin N → ℝ) (ψ : Fin N → ℝ → ℝ) : Prop :=
  ∑ j : Fin N, (α j)⁻¹ * deriv (ψ j) 0 = 0

/-- Definitional unfolding of `SatisfiesRealCurrentConservation`. -/
theorem satisfiesRealCurrentConservation_def {N : ℕ} (α : Fin N → ℝ) (ψ : Fin N → ℝ → ℝ) :
    SatisfiesRealCurrentConservation α ψ = (∑ j : Fin N, (α j)⁻¹ * deriv (ψ j) 0 = 0) :=
  SatisfiesRealCurrentConservation.eq_1 α ψ

@[simp]
theorem satisfiesRealCurrentConservation_iff {N : ℕ} {α : Fin N → ℝ} {ψ : Fin N → ℝ → ℝ} :
    SatisfiesRealCurrentConservation α ψ ↔ ∑ j : Fin N, (α j)⁻¹ * deriv (ψ j) 0 = 0 := by
  rw [satisfiesRealCurrentConservation_def]

private lemma differentiableAt_ofReal_comp_iff (f : ℝ → ℝ) (x : ℝ) :
    DifferentiableAt ℝ (fun t ↦ (f t : ℂ)) x ↔ DifferentiableAt ℝ f x := by
  refine ⟨fun h ↦ ?_, fun h ↦ Complex.ofRealCLM.differentiable.differentiableAt.comp x h⟩
  exact (Complex.reCLM.differentiable.differentiableAt.comp x h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma deriv_ofReal_comp (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun t ↦ (f t : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x
  · simpa [Function.comp_def] using
      (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasDerivAt.hasFDerivAt).hasDerivAt.deriv
  · have hfc : ¬ DifferentiableAt ℝ (fun t ↦ (f t : ℂ)) x :=
      (differentiableAt_ofReal_comp_iff f x).not.mpr hf
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hfc,
      Complex.ofReal_zero]

/-- Real continuity at `0` coincides with complex continuity of the cast wave function. -/
theorem satisfiesContinuity_ofReal_iff {N : ℕ} {α : Fin N → ℝ} {ψ : Fin N → ℝ → ℝ} :
    SatisfiesContinuity α (fun j x ↦ (ψ j x : ℂ)) ↔ SatisfiesRealContinuity α ψ := by
  simp only [satisfiesContinuity_iff, satisfiesRealContinuity_iff]
  refine forall₂_congr fun j₁ j₂ ↦ ?_
  exact_mod_cast Iff.rfl

/-- Real current conservation at `0` coincides with complex current conservation of the cast
wave function. -/
theorem satisfiesCurrentConservation_ofReal_iff {N : ℕ} {α : Fin N → ℝ} {ψ : Fin N → ℝ → ℝ} :
    SatisfiesCurrentConservation α (fun j x ↦ (ψ j x : ℂ)) ↔
      SatisfiesRealCurrentConservation α ψ := by
  simp only [satisfiesCurrentConservation_iff, satisfiesRealCurrentConservation_iff]
  have hsum : (∑ j : Fin N, (α j : ℂ)⁻¹ * deriv (fun x ↦ (ψ j x : ℂ)) 0) =
      ((∑ j : Fin N, (α j)⁻¹ * deriv (ψ j) 0 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [deriv_ofReal_comp]
  rw [hsum, Complex.ofReal_eq_zero]

/-! ### 3. Single-Valued `MetricGraph.Point` Bridges -/

/-- Canonical rescaled field `Φ_j = α_j ψ_j` assembled as a point function on
`starGraphRays N`. Under `SatisfiesContinuity α ψ`, `Φ` agrees across all rays at the
central vertex `()`. -/
noncomputable def rescaledStarRayFun {N : ℕ} (α : Fin N → ℝ) (ψ : Fin N → ℝ → ℂ) :
    (starGraphRays N).Point → ℂ
  | .vertex _ => if h : 0 < N then (α ⟨0, h⟩ : ℂ) * ψ ⟨0, h⟩ 0 else 0
  | .edge e _ => e.elim
  | .ray r t => (α r : ℂ) * ψ r t.1

/-- Evaluation of `rescaledStarRayFun` at the central vertex when `0 < N`. -/
@[simp]
theorem rescaledStarRayFun_vertex {N : ℕ} (hN : 0 < N) (α : Fin N → ℝ) (ψ : Fin N → ℝ → ℂ) :
    rescaledStarRayFun α ψ (.vertex ()) = (α ⟨0, hN⟩ : ℂ) * ψ ⟨0, hN⟩ 0 := by
  simp [rescaledStarRayFun, hN]

/-- Evaluation of `rescaledStarRayFun` along ray `j` at `t ≥ 0` under `SatisfiesContinuity`. -/
theorem rescaledStarRayFun_rayMap {N : ℕ} {α : Fin N → ℝ} {ψ : Fin N → ℝ → ℂ}
    (hbc : SatisfiesContinuity α ψ) (j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    rescaledStarRayFun α ψ ((starGraphRays N).rayMap j t) = (α j : ℂ) * ψ j t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [MetricGraph.rayMap_zero, starGraphRays_rayOrigin,
      rescaledStarRayFun_vertex j.pos α ψ]
    exact (satisfiesContinuity_iff.mp hbc) ⟨0, j.pos⟩ j
  · rw [(starGraphRays N).rayMap_of_pos j ht_pos]
    rfl

/-- Canonical rescaled field `Φ_j = α_j ψ_j` assembled on `finiteStarGraph L hL`. Under
`SatisfiesRealContinuity α ψ`, `Φ` is single-valued at the central vertex `none`. -/
noncomputable def rescaledFiniteStarFun {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (α : Fin N → ℝ) (ψ : Fin N → ℝ → ℝ) : (finiteStarGraph L hL).Point → ℝ
  | .vertex none => if h : 0 < N then α ⟨0, h⟩ * ψ ⟨0, h⟩ 0 else 0
  | .vertex (some j) => α j * ψ j (L j)
  | .edge j t => α j * ψ j t.1
  | .ray r _ => r.elim

/-- Evaluation of `rescaledFiniteStarFun` along bounded edge `j` on `[0, L j]` under
`SatisfiesRealContinuity`. -/
theorem rescaledFiniteStarFun_edgeMap {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {α : Fin N → ℝ} {ψ : Fin N → ℝ → ℝ} (hbc : SatisfiesRealContinuity α ψ)
    (j : Fin N) {t : ℝ} (ht : t ∈ Set.Icc 0 (L j)) :
    rescaledFiniteStarFun L hL α ψ ((finiteStarGraph L hL).edgeMap j t) = α j * ψ j t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [MetricGraph.edgeMap_zero, finiteStarGraph_src]
    simpa [rescaledFiniteStarFun, j.pos] using (satisfiesRealContinuity_iff.mp hbc) ⟨0, j.pos⟩ j
  · rcases eq_or_lt_of_le ht.2 with htL | htL
    · rw [htL, show (finiteStarGraph L hL).edgeMap j (L j) = .vertex (some j) by
        rw [← finiteStarGraph_edgeLen L hL j, (finiteStarGraph L hL).edgeMap_edgeLen j,
          finiteStarGraph_tgt]]
      rfl
    · have htIoo : t ∈ Set.Ioo 0 ((finiteStarGraph L hL).edgeLen j) := by
        rw [finiteStarGraph_edgeLen]; exact ⟨ht0, htL⟩
      rw [(finiteStarGraph L hL).edgeMap_of_mem_Ioo j htIoo]
      rfl

/-! ### 4. Vertex Transparency Sum Rules -/

/-- Vertex transparency sum rule `sumrule` at incoming bond `i`:
`α_i⁻² = ∑_{j ≠ i} α_j⁻²`. -/
def SumRule {N : ℕ} (α : Fin N → ℝ) (i : Fin N) : Prop :=
  (α i ^ 2)⁻¹ = ∑ j ∈ Finset.univ.erase i, (α j ^ 2)⁻¹

/-- Definitional unfolding of `SumRule`. -/
theorem sumRule_def {N : ℕ} (α : Fin N → ℝ) (i : Fin N) :
    SumRule α i = ((α i ^ 2)⁻¹ = ∑ j ∈ Finset.univ.erase i, (α j ^ 2)⁻¹) :=
  SumRule.eq_1 α i

@[simp]
theorem sumRule_iff {N : ℕ} {α : Fin N → ℝ} {i : Fin N} :
    SumRule α i ↔ (α i ^ 2)⁻¹ = ∑ j ∈ Finset.univ.erase i, (α j ^ 2)⁻¹ := by
  rw [sumRule_def]

/-- Ratio form `smrule` of the sum rule when `α i ≠ 0`:
`SumRule α i ↔ ∑_{j ≠ i} (α i / α j)² = 1`. -/
theorem sumRule_iff_sum_div_sq_eq_one {N : ℕ} {α : Fin N → ℝ} {i : Fin N} (hi : α i ≠ 0) :
    SumRule α i ↔ ∑ j ∈ Finset.univ.erase i, (α i / α j) ^ 2 = 1 := by
  rw [sumRule_iff]
  have hsq : α i ^ 2 ≠ 0 := pow_ne_zero 2 hi
  have hmul : (∑ j ∈ Finset.univ.erase i, (α i / α j) ^ 2) =
      α i ^ 2 * ∑ j ∈ Finset.univ.erase i, (α j ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_pow, div_eq_mul_inv]
  rw [hmul]
  constructor
  · intro h; rw [← h, mul_inv_cancel₀ hsq]
  · intro h
    have h' := congrArg ((α i ^ 2)⁻¹ * ·) h
    simpa [← mul_assoc, inv_mul_cancel₀ hsq] using h'.symm

/-- Multi-lead transparency sum rule (Eq. 443) for `M` incoming leads (`j < M`) and
`N - M` outgoing leads (`M ≤ j`): `∑_{j < M} α_j⁻² = ∑_{M ≤ j} α_j⁻²`. -/
def MultiLeadSumRule {N : ℕ} (M : ℕ) (α : Fin N → ℝ) : Prop :=
  (∑ j : Fin N, if (j : ℕ) < M then (α j ^ 2)⁻¹ else 0) =
    ∑ j : Fin N, if M ≤ (j : ℕ) then (α j ^ 2)⁻¹ else 0

/-- Definitional unfolding of `MultiLeadSumRule`. -/
theorem multiLeadSumRule_def {N : ℕ} (M : ℕ) (α : Fin N → ℝ) :
    MultiLeadSumRule M α =
      ((∑ j : Fin N, if (j : ℕ) < M then (α j ^ 2)⁻¹ else 0) =
        ∑ j : Fin N, if M ≤ (j : ℕ) then (α j ^ 2)⁻¹ else 0) :=
  MultiLeadSumRule.eq_1 M α

@[simp]
theorem multiLeadSumRule_iff {N : ℕ} {M : ℕ} {α : Fin N → ℝ} :
    MultiLeadSumRule M α ↔
      (∑ j : Fin N, if (j : ℕ) < M then (α j ^ 2)⁻¹ else 0) =
        ∑ j : Fin N, if M ≤ (j : ℕ) then (α j ^ 2)⁻¹ else 0 := by
  rw [multiLeadSumRule_def]

/-! ### 5. TBC Square-Root Branch and Stationary 1D ODE Predicates -/

/-- Square-root branch for transparent boundary conditions: `√z` for `z ≥ 0` and
`i √(-z)` for `z < 0`, satisfying `(tbcSqrt z)^2 = z` and `0 ≤ (tbcSqrt z).re`,
`0 ≤ (tbcSqrt z).im`. -/
noncomputable def tbcSqrt (z : ℝ) : ℂ :=
  if 0 ≤ z then (Real.sqrt z : ℂ) else Complex.I * (Real.sqrt (-z) : ℂ)

/-- Definitional unfolding of `tbcSqrt`. -/
theorem tbcSqrt_def (z : ℝ) :
    tbcSqrt z = if 0 ≤ z then (Real.sqrt z : ℂ) else Complex.I * (Real.sqrt (-z) : ℂ) :=
  tbcSqrt.eq_1 z

@[simp]
theorem tbcSqrt_of_nonneg {z : ℝ} (hz : 0 ≤ z) : tbcSqrt z = (Real.sqrt z : ℂ) := by
  rw [tbcSqrt_def, ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]

@[simp]
theorem tbcSqrt_of_neg {z : ℝ} (hz : z < 0) :
    tbcSqrt z = Complex.I * (Real.sqrt (-z) : ℂ) := by
  rw [tbcSqrt_def, ite_eq_right_iff.mpr (fun h ↦ absurd hz (not_lt.mpr h))]

@[simp]
theorem tbcSqrt_sq (z : ℝ) : tbcSqrt z ^ 2 = (z : ℂ) := by
  by_cases hz : 0 ≤ z
  · rw [tbcSqrt_of_nonneg hz, ← Complex.ofReal_pow, Real.sq_sqrt hz]
  · have hlt : z < 0 := lt_of_not_ge hz
    rw [tbcSqrt_of_neg hlt, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (neg_pos.mpr hlt).le]
    push_cast; ring

@[simp]
theorem tbcSqrt_eq_zero_iff {z : ℝ} : tbcSqrt z = 0 ↔ z = 0 := by
  by_cases hz : 0 ≤ z
  · rw [tbcSqrt_of_nonneg hz, Complex.ofReal_eq_zero, Real.sqrt_eq_zero hz]
  · have hlt : z < 0 := lt_of_not_ge hz
    rw [tbcSqrt_of_neg hlt, mul_eq_zero, or_iff_right Complex.I_ne_zero,
      Complex.ofReal_eq_zero, Real.sqrt_eq_zero (neg_pos.mpr hlt).le]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem tbcSqrt_re_pos {z : ℝ} (hz : 0 < z) : 0 < (tbcSqrt z).re := by
  rw [tbcSqrt_of_nonneg hz.le, Complex.ofReal_re]
  exact Real.sqrt_pos.mpr hz

/-- Second-order stationary TBC boundary coefficient `i √(E - V₀)`. -/
noncomputable def secondOrderTBCCoeff (E V₀ : ℝ) : ℂ :=
  Complex.I * tbcSqrt (E - V₀)

/-- Definitional unfolding of `secondOrderTBCCoeff`. -/
theorem secondOrderTBCCoeff_def (E V₀ : ℝ) :
    secondOrderTBCCoeff E V₀ = Complex.I * tbcSqrt (E - V₀) :=
  secondOrderTBCCoeff.eq_1 E V₀

/-- Fourth-order stationary TBC boundary coefficient
`i √(E - V₀) + (1/4) (∂_n V₀) / (E - V₀)`. -/
noncomputable def fourthOrderTBCCoeff (E V₀ dVn : ℝ) : ℂ :=
  Complex.I * tbcSqrt (E - V₀) + (1 / 4 : ℂ) * ((dVn : ℂ) / ((E : ℂ) - (V₀ : ℂ)))

/-- Definitional unfolding of `fourthOrderTBCCoeff`. -/
theorem fourthOrderTBCCoeff_def (E V₀ dVn : ℝ) :
    fourthOrderTBCCoeff E V₀ dVn =
      Complex.I * tbcSqrt (E - V₀) + (1 / 4 : ℂ) * ((dVn : ℂ) / ((E : ℂ) - (V₀ : ℂ))) :=
  fourthOrderTBCCoeff.eq_1 E V₀ dVn

/-- Complex-valued 1D stationary free Schrödinger equation `-y'' = k² y` on `ℝ`. -/
def SolvesHelmholtz1D (k : ℝ) (y : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 y ∧ ∀ x : ℝ, -deriv (deriv y) x = (k : ℂ) ^ 2 * y x

/-- Definitional unfolding of `SolvesHelmholtz1D`. -/
theorem solvesHelmholtz1D_def (k : ℝ) (y : ℝ → ℂ) :
    SolvesHelmholtz1D k y =
      (ContDiff ℝ 2 y ∧ ∀ x : ℝ, -deriv (deriv y) x = (k : ℂ) ^ 2 * y x) :=
  SolvesHelmholtz1D.eq_1 k y

@[simp]
theorem solvesHelmholtz1D_iff {k : ℝ} {y : ℝ → ℂ} :
    SolvesHelmholtz1D k y ↔
      ContDiff ℝ 2 y ∧ ∀ x : ℝ, -deriv (deriv y) x = (k : ℂ) ^ 2 * y x := by
  rw [solvesHelmholtz1D_def]

/-- Real-valued 1D stationary free Schrödinger equation `-y'' = k² y` on `ℝ`. -/
def SolvesRealHelmholtz1D (k : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 y ∧ ∀ x : ℝ, -deriv (deriv y) x = k ^ 2 * y x

/-- Definitional unfolding of `SolvesRealHelmholtz1D`. -/
theorem solvesRealHelmholtz1D_def (k : ℝ) (y : ℝ → ℝ) :
    SolvesRealHelmholtz1D k y = (ContDiff ℝ 2 y ∧ ∀ x : ℝ, -deriv (deriv y) x = k ^ 2 * y x) :=
  SolvesRealHelmholtz1D.eq_1 k y

@[simp]
theorem solvesRealHelmholtz1D_iff {k : ℝ} {y : ℝ → ℝ} :
    SolvesRealHelmholtz1D k y ↔ ContDiff ℝ 2 y ∧ ∀ x : ℝ, -deriv (deriv y) x = k ^ 2 * y x := by
  rw [solvesRealHelmholtz1D_def]

/-- Complex-valued 1D stationary Schrödinger equation `-y'' + V y = E y` on `ℝ`. -/
def SolvesSchrodinger1D (V : ℝ → ℝ) (E : ℝ) (y : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 y ∧ ∀ x : ℝ, -deriv (deriv y) x + (V x : ℂ) * y x = (E : ℂ) * y x

/-- Definitional unfolding of `SolvesSchrodinger1D`. -/
theorem solvesSchrodinger1D_def (V : ℝ → ℝ) (E : ℝ) (y : ℝ → ℂ) :
    SolvesSchrodinger1D V E y =
      (ContDiff ℝ 2 y ∧ ∀ x : ℝ, -deriv (deriv y) x + (V x : ℂ) * y x = (E : ℂ) * y x) :=
  SolvesSchrodinger1D.eq_1 V E y

@[simp]
theorem solvesSchrodinger1D_iff {V : ℝ → ℝ} {E : ℝ} {y : ℝ → ℂ} :
    SolvesSchrodinger1D V E y ↔
      ContDiff ℝ 2 y ∧ ∀ x : ℝ, -deriv (deriv y) x + (V x : ℂ) * y x = (E : ℂ) * y x := by
  rw [solvesSchrodinger1D_def]

end Papers.arxiv_2312_01448
