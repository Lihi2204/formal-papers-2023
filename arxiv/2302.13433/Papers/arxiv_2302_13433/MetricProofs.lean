module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Castro, Zhibin Chang, Ethan Ha, Evan Hall, Hiren Maharaj, "On a Subset Metric",
arXiv:2302.13433 (2023-02-26), https://arxiv.org/abs/2302.13433. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.SubsetMetric.Basic
public import PaperLib.Topology.SubsetMetric.Defs
public import PaperLib.Topology.SubsetMetric.Metric

/-!
# Section 2: Main Theorems, Monotonicity, Cardinality Stabilization, and Completeness

This module formalizes every theorem, lemma, corollary, and remark of Section 2 (`\label{sec2}`)
of Castro, Chang, Ha, Hall, and Maharaj, *On a Subset Metric* (`arXiv:2302.13433`):
- optimal injections fixing `X₁ ∩ X₂` pointwise
  (`Papers.«arxiv-2302.13433».subsetDist_optimal_inj_fixing`),
- reduction to symmetric differences (`Papers.«arxiv-2302.13433».subsetDist_eq_sdiff`),
- single-point insertion and subset monotonicity
  (`Papers.«arxiv-2302.13433».subsetDist_le_insert_larger`,
  `Papers.«arxiv-2302.13433».subsetDist_mono_subset_larger`),
- the pseudometric, sharp metric, and nonempty-subset metric theorems
  (`Papers.«arxiv-2302.13433».subsetDistPseudoMetricSpace`,
  `Papers.«arxiv-2302.13433».subsetDistMetricSpaceOfPos`,
  `Papers.«arxiv-2302.13433».subsetDistMetricSpaceOfNontrivial`,
  `Papers.«arxiv-2302.13433».subsetDist_isMetric_iff`,
  `Papers.«arxiv-2302.13433».subsetDist_nonempty_definite`),
- uniform positive lower bounds on nontrivial spaces
  (`Papers.«arxiv-2302.13433».subsetWeight_pos_lower_bound`,
  `Papers.«arxiv-2302.13433».exists_pos_le_of_nontrivial`),
- cardinality stabilization of Cauchy sequences
  (`Papers.«arxiv-2302.13433».subsetDist_cauchy_card_eventually_eq`,
  `Papers.«arxiv-2302.13433».subsetDist_cauchy_card_eventually_eq_of_pos`),
- completeness over complete discrete spaces
  (`Papers.«arxiv-2302.13433».subsetDist_complete_of_discrete_complete`,
  `Papers.«arxiv-2302.13433».subsetDist_complete_of_discrete_nontrivial`) and incompleteness on
  `[0, 1]` with `M(y) = max y (1 - y)`
  (`Papers.«arxiv-2302.13433».subsetDist_unitInterval_incomplete`).

## Main declarations

- `Papers.«arxiv-2302.13433».subsetDist_optimal_inj_fixing`
- `Papers.«arxiv-2302.13433».subsetDist_eq_sdiff`
- `Papers.«arxiv-2302.13433».subsetDist_le_insert_larger`
- `Papers.«arxiv-2302.13433».subsetDist_mono_subset_larger`
- `Papers.«arxiv-2302.13433».subsetDistPseudoMetricSpace`,
  `Papers.«arxiv-2302.13433».subsetDistMetricSpaceOfPos`,
  `Papers.«arxiv-2302.13433».subsetDistMetricSpaceOfNontrivial`,
  `Papers.«arxiv-2302.13433».subsetDist_isMetric_iff`,
  `Papers.«arxiv-2302.13433».subsetDist_nonempty_definite`
- `Papers.«arxiv-2302.13433».subsetWeight_pos_lower_bound`,
  `Papers.«arxiv-2302.13433».exists_pos_le_of_nontrivial`
- `Papers.«arxiv-2302.13433».subsetDist_cauchy_card_eventually_eq`,
  `Papers.«arxiv-2302.13433».subsetDist_cauchy_card_eventually_eq_of_pos`
- `Papers.«arxiv-2302.13433».subsetDist_complete_of_discrete_complete`,
  `Papers.«arxiv-2302.13433».subsetDist_complete_of_discrete_nontrivial`
- `Papers.«arxiv-2302.13433».subsetDist_unitInterval_incomplete`

## Source correspondence

- `main.tex` (`\section{Proofs}\label{sec2}`):
  - `\label{lemma1}`: `Papers.«arxiv-2302.13433».subsetDist_optimal_inj_fixing`.
  - Unlabelled Corollary after `\label{lemma1}`: `Papers.«arxiv-2302.13433».subsetDist_eq_sdiff`.
  - `\label{simple}`: `Papers.«arxiv-2302.13433».subsetDist_le_insert_larger`.
  - `\label{grow}`: `Papers.«arxiv-2302.13433».subsetDist_mono_subset_larger`.
  - `\label{metric}`: `Papers.«arxiv-2302.13433».subsetDistPseudoMetricSpace`,
    `Papers.«arxiv-2302.13433».subsetDistMetricSpaceOfPos`,
    `Papers.«arxiv-2302.13433».subsetDistMetricSpaceOfNontrivial`,
    `Papers.«arxiv-2302.13433».subsetDist_isMetric_iff`,
    `Papers.«arxiv-2302.13433».subsetDist_nonempty_definite`.
  - `\label{remark1}`: `Papers.«arxiv-2302.13433».subsetWeight_pos_lower_bound`,
    `Papers.«arxiv-2302.13433».exists_pos_le_of_nontrivial`.
  - `\label{remark2}`: `Papers.«arxiv-2302.13433».subsetDist_cauchy_card_eventually_eq`,
    `Papers.«arxiv-2302.13433».subsetDist_cauchy_card_eventually_eq_of_pos`.
  - Unlabelled Remark after `\label{remark2}` (lines 543--550):
    `Papers.«arxiv-2302.13433».subsetDist_complete_of_discrete_complete`,
    `Papers.«arxiv-2302.13433».subsetDist_complete_of_discrete_nontrivial`,
    `Papers.«arxiv-2302.13433».subsetDist_unitInterval_incomplete`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13433

open Filter Metric

section PaperResults

variable {X : Type*} [MetricSpace X]

/-- Optimal injection realizing `subsetDist M X₁ X₂` while fixing `X₁ ∩ X₂` pointwise whenever
`X₁.card ≤ X₂.card` and `M` is an admissible subset weight. -/
theorem subsetDist_optimal_inj_fixing (M : X → ℝ) (hM : IsSubsetWeight M)
    (X₁ X₂ : Finset X) (hcard : X₁.card ≤ X₂.card) :
    ∃ χ₀ : X₁ ↪ X₂, subsetDist M X₁ X₂ = injSubsetDist M χ₀ ∧
      ∀ x : X₁, x.1 ∈ X₂ → (χ₀ x).1 = x.1 :=
  exists_inj_subsetDist_eq_fixing hM hcard

/-- Reduction of `subsetDist M X₁ X₂` to symmetric differences `X₁ \ X₂` and `X₂ \ X₁`. -/
theorem subsetDist_eq_sdiff [DecidableEq X] (M : X → ℝ) (hM : IsSubsetWeight M)
    (X₁ X₂ : Finset X) :
    subsetDist M X₁ X₂ = subsetDist M (X₁ \ X₂) (X₂ \ X₁) :=
  subsetDist_sdiff hM X₁ X₂

/-- Inserting any point `b` into the larger set cannot decrease `subsetDist`. -/
theorem subsetDist_le_insert_larger [DecidableEq X] (M : X → ℝ) (hM : IsSubsetWeight M)
    (X₁ X₂ : Finset X) (hcard : X₁.card ≤ X₂.card) (b : X) :
    subsetDist M X₁ X₂ ≤ subsetDist M X₁ (insert b X₂) :=
  subsetDist_le_insert hM hcard b

/-- Monotonicity with respect to shrinking the larger set while preserving
`X₁.card ≤ X₂'.card` (which automatically implies `X₁.card ≤ X₂.card`). -/
theorem subsetDist_mono_subset_larger (M : X → ℝ) (hM : IsSubsetWeight M)
    (X₁ X₂ X₂' : Finset X) (hsub : X₂' ⊆ X₂) (hcard' : X₁.card ≤ X₂'.card) :
    subsetDist M X₁ X₂' ≤ subsetDist M X₁ X₂ :=
  subsetDist_mono_right hM hsub hcard'

/-- Unconditional pseudometric structure on `Finset X` for any admissible weight `M` on `X`. -/
@[instance_reducible]
noncomputable def subsetDistPseudoMetricSpace (M : X → ℝ) (hM : IsSubsetWeight M) :
    PseudoMetricSpace (Finset X) :=
  @Metric.subsetPseudoMetricSpace X _ M hM

/-- Sharp metric space structure on `Finset X` whenever `M` is admissible and strictly positive
everywhere on `X`. -/
@[instance_reducible]
noncomputable def subsetDistMetricSpaceOfPos (M : X → ℝ) (hM : IsSubsetWeight M)
    (hpos : ∀ y : X, 0 < M y) : MetricSpace (Finset X) :=
  @Metric.subsetMetricSpace X _ M hM hpos

/-- Metric space structure on `Finset X` for any admissible weight `M` when `X` has at least two
elements. -/
@[instance_reducible]
noncomputable def subsetDistMetricSpaceOfNontrivial [Nontrivial X] (M : X → ℝ)
    (hM : IsSubsetWeight M) : MetricSpace (Finset X) :=
  @Metric.subsetMetricSpaceOfNontrivial X _ _ M hM

/-- Exact characterization of metric definiteness of `subsetDist M` on `Finset X`. -/
theorem subsetDist_isMetric_iff (M : X → ℝ) (hM : IsSubsetWeight M) :
    (∀ A B : Finset X, subsetDist M A B = 0 ↔ A = B) ↔ ∀ y : X, 0 < M y :=
  subsetDist_eq_zero_iff_forall_pos hM

/-- On nonempty finite subsets of a metric space `X`, `subsetDist M` separates points
unconditionally without any positivity assumption on `M`. -/
theorem subsetDist_nonempty_definite (M : X → ℝ) (hM : IsSubsetWeight M)
    {A B : Finset X} (hA : A.Nonempty) (hB : B.Nonempty) :
    subsetDist M A B = 0 ↔ A = B :=
  subsetDist_eq_zero_iff_of_nonempty hM hA hB

/-- On a metric space with at least two elements, any admissible weight `M` satisfies
`0 < M x / 2` and `M x / 2 ≤ M y` for all `x, y : X`. -/
theorem subsetWeight_pos_lower_bound [Nontrivial X] (M : X → ℝ) (hM : IsSubsetWeight M)
    (x : X) : 0 < M x / 2 ∧ ∀ y : X, M x / 2 ≤ M y :=
  div_two_le_of_isSubsetWeight hM x

/-- On a metric space with at least two elements, any admissible weight `M` admits a uniform
positive lower bound `C > 0` with `C ≤ M y` for all `y : X`. -/
theorem exists_pos_le_of_nontrivial [Nontrivial X] (M : X → ℝ) (hM : IsSubsetWeight M) :
    ∃ C > 0, ∀ y : X, C ≤ M y :=
  Metric.exists_pos_le_of_nontrivial hM

/-- On a nontrivial metric space, any Cauchy sequence `(A n)` with respect to `subsetDist M`
eventually has constant cardinality. -/
theorem subsetDist_cauchy_card_eventually_eq [Nontrivial X] (M : X → ℝ) (hM : IsSubsetWeight M)
    (A : ℕ → Finset X)
    (hA : @CauchySeq (Finset X) ℕ (subsetDistMetricSpaceOfNontrivial M hM).toUniformSpace _ A) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (A m).card = (A n).card :=
  eventually_card_eq_of_cauchySeq_of_nontrivial hM hA

/-- For any strictly positive admissible weight `M` on `X`, any Cauchy sequence `(A n)` with
respect to `subsetDist M` eventually has constant cardinality. -/
theorem subsetDist_cauchy_card_eventually_eq_of_pos (M : X → ℝ) (hM : IsSubsetWeight M)
    (hpos : ∀ y : X, 0 < M y) (A : ℕ → Finset X)
    (hA : @CauchySeq (Finset X) ℕ (subsetDistMetricSpaceOfPos M hM hpos).toUniformSpace _ A) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (A m).card = (A n).card := by
  obtain ⟨C, hC, hCle⟩ := exists_pos_le_of_forall_pos hM hpos
  exact eventually_card_eq_of_cauchySeq hM hC hCle hA

/-- Repaired completeness criterion: if `X` is complete and discrete and `M` is strictly positive
and admissible, then `(Finset X, subsetDist M)` is complete. -/
theorem subsetDist_complete_of_discrete_complete [DiscreteTopology X] [CompleteSpace X]
    (M : X → ℝ) (hM : IsSubsetWeight M) (hpos : ∀ y : X, 0 < M y) :
    @CompleteSpace (Finset X) (subsetDistMetricSpaceOfPos M hM hpos).toUniformSpace :=
  completeSpace_subsetMetricSpace_of_discrete hM hpos

/-- On a nontrivial complete discrete metric space `X`, `(Finset X, subsetDist M)` is complete
for every admissible weight `M`. -/
theorem subsetDist_complete_of_discrete_nontrivial [DiscreteTopology X] [CompleteSpace X]
    [Nontrivial X] (M : X → ℝ) (hM : IsSubsetWeight M) :
    @CompleteSpace (Finset X) (subsetDistMetricSpaceOfNontrivial M hM).toUniformSpace := by
  obtain ⟨C, hC, hCle⟩ := Metric.exists_pos_le_of_nontrivial hM
  exact completeSpace_subsetMetricSpace_of_discrete hM fun y ↦ lt_of_lt_of_le hC (hCle y)

/-- Incompleteness on `[0, 1]` with Euclidean distance and `M(y) = max y (1 - y)`. -/
theorem subsetDist_unitInterval_incomplete :
    let _ : BoundedSpace (Set.Icc (0 : ℝ) 1) := boundedSpace_iff.mpr ⟨1, fun a b ↦ by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [a.2.1, b.2.2], by linarith [a.2.2, b.2.1]⟩⟩
    let M : Set.Icc (0 : ℝ) 1 → ℝ := fun y ↦ max y.1 (1 - y.1)
    let hM : IsSubsetWeight M := by
      have hEq : (fun y : Set.Icc (0 : ℝ) 1 ↦ max y.1 (1 - y.1)) = supDistWeight :=
        funext fun y ↦ (supDistWeight_unitInterval y).symm
      change IsSubsetWeight (fun y : Set.Icc (0 : ℝ) 1 ↦ max y.1 (1 - y.1))
      rw [hEq]
      exact isSubsetWeight_supDistWeight
    let hpos : ∀ y : Set.Icc (0 : ℝ) 1, 0 < M y := fun y ↦ show 0 < max y.1 (1 - y.1) from by
      rcases le_total y.1 (1 / 2) with hy | hy
      · exact lt_max_of_lt_right (by linarith)
      · exact lt_max_of_lt_left (by linarith)
    ¬ @CompleteSpace (Finset (Set.Icc (0 : ℝ) 1)) (subsetMetricSpace hM hpos).toUniformSpace :=
  not_completeSpace_subsetMetricSpace_unitInterval

end PaperResults

end Papers.arxiv_2302_13433
