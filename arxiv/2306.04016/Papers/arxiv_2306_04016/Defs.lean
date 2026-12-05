module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyao Meng, Mengqi Lou, Jianyu Lin, Vince
   Lyzinski, Donniell E. Fishkind, "On seeded subgraph-to-subgraph matching: The ssSGM Algorithm
   and matchability information theory", arXiv:2306.04016 (v2),
   https://arxiv.org/abs/2306.04016v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Seeded Subgraph-to-Subgraph Matching

This module defines the combinatorial, polyhedral, algorithmic, and probabilistic objects of
Meng, Lou, Lin, Lyzinski, and Fishkind (`arXiv:2306.04016v2`):

- **Graph matching & adjacency matrices**: `disagreeingPairCount`, `paramAdjMatrix`,
  `signedAdjMatrix` (`{-1, 1}` adjacency with `-1` diagonal), and `zeroDiagSignedAdjMatrix`
  (`{-1, 1}` off-diagonal adjacency with `0` diagonal).
- **Partial permutation & doubly substochastic polytopes**: `partialPermMatrices c d e`
  (`Π_{c,d,e}`), `doublySubstochasticFixedSum c d e` (`𝒟_{c,d,e}`), `canonicalCoreMatrix m n K`,
  and `seedDirectSum s X` (`I_s ⊕ X`).
- **Optimization objectives & ssSGM / GLAP algorithms**: `matchingTraceObj`, `seededMatchingObj`,
  `glapObj`, `augmentedAssignmentMatrix`, `fwInitMatrix`, `fwLinearCoeff`, `fwLineSearchCoeff`,
  `fwLineSearchStep`, `ssSgmStep`, `ssSgmIter`, `ssSgmProject`, and `ssSgmDecode`.
- **Correlated Bernoulli random graph model & consistency regime**: `CorrelatedBernoulliParams`,
  `IsCorrelatedBernoulliGraphs`, `correlatedBernoulliSampleMeasure`,
  `couplingGraphG`, `couplingGraphH`, and `ConsistencyAssumptions`.

## Main declarations

- `Papers.arxiv_2306_04016.disagreeingPairCount`: number of ordered disagreeing vertex pairs
  under a subgraph bijection `ϕ : Ω ≃ Λ`.
- `Papers.arxiv_2306_04016.signedAdjMatrix`,
  `Papers.arxiv_2306_04016.zeroDiagSignedAdjMatrix`: `±1` adjacency matrices with `-1` and `0`
  diagonals respectively.
- `Papers.arxiv_2306_04016.partialPermMatrices`,
  `Papers.arxiv_2306_04016.doublySubstochasticFixedSum`: binary partial permutation matrices
  `Π_{c,d,e}` and their convex relaxation `𝒟_{c,d,e}`.
- `Papers.arxiv_2306_04016.canonicalCoreMatrix`, `Papers.arxiv_2306_04016.seedDirectSum`:
  top-left `K × K` core identity matrix and seeded block direct sum `I_s ⊕ X`.
- `Papers.arxiv_2306_04016.matchingTraceObj`, `Papers.arxiv_2306_04016.seededMatchingObj`,
  `Papers.arxiv_2306_04016.glapObj`: trace objectives for unseeded, seeded, and generalized
  linear assignment problems.
- `Papers.arxiv_2306_04016.fwInitMatrix`, `Papers.arxiv_2306_04016.fwLinearCoeff`,
  `Papers.arxiv_2306_04016.fwLineSearchStep`, `Papers.arxiv_2306_04016.ssSgmStep`,
  `Papers.arxiv_2306_04016.ssSgmIter`, `Papers.arxiv_2306_04016.ssSgmProject`,
  `Papers.arxiv_2306_04016.ssSgmLeftSupport`, `Papers.arxiv_2306_04016.ssSgmRightSupport`:
  Frank-Wolfe and projection steps of Algorithm 1 (`ssSGM`) and Algorithm 2 (`GLAP`).
- `Papers.arxiv_2306_04016.CorrelatedBernoulliParams`,
  `Papers.arxiv_2306_04016.IsCorrelatedBernoulliGraphs`,
  `Papers.arxiv_2306_04016.correlatedBernoulliSampleMeasure`,
  `Papers.arxiv_2306_04016.ConsistencyAssumptions`: generalized correlated Bernoulli random
  graph model and asymptotic matchability hypotheses.

## Source correspondence

- `ssSGM.tex`, Section 2:
  `disagreeingPairCount`, `paramAdjMatrix`, `signedAdjMatrix`, `partialPermMatrices`,
  `matchingTraceObj`, `seedDirectSum`, `seededMatchingObj`.
- `ssSGM.tex`, Section 3: `doublySubstochasticFixedSum`,
  `glapObj`, `augmentedAssignmentMatrix`, `fwInitMatrix`, `fwLinearCoeff`, `fwLineSearchCoeff`,
  `fwLineSearchStep`, `ssSgmStep`, `ssSgmIter`, `ssSgmProject`, `ssSgmLeftSupport`,
  `ssSgmRightSupport`.
- `ssSGM.tex`, Section 6 and Appendix A:
  `zeroDiagSignedAdjMatrix`, `canonicalCoreMatrix`, `CorrelatedBernoulliParams`,
  `IsCorrelatedBernoulliGraphs`, `correlatedBernoulliSampleMeasure`, `couplingGraphG`,
  `couplingGraphH`, `ConsistencyAssumptions`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2306_04016

/-! ### Graph Adjacency Matrices and Disagreeing Pairs -/

section GraphMatching

variable {V W : Type*}

/-- The number of ordered disagreeing vertex pairs `(u, v) ∈ Ω × Ω` under a bijection
`ϕ : Ω ≃ Λ` between subsets `Ω : Finset V` and `Λ : Finset W`, where `(u, v)` disagrees when
`G.Adj u v` is not equivalent to `H.Adj (ϕ u) (ϕ v)`. -/
noncomputable def disagreeingPairCount (G : SimpleGraph V) (H : SimpleGraph W)
    (Ω : Finset V) (Λ : Finset W) (ϕ : Ω ≃ Λ) : ℕ := by
  classical
  exact ((Ω ×ˢ Ω).filter fun p : V × V ↦
    if h : p.1 ∈ Ω ∧ p.2 ∈ Ω then
      ¬(G.Adj p.1 p.2 ↔ H.Adj (ϕ ⟨p.1, h.1⟩) (ϕ ⟨p.2, h.2⟩))
    else False).card

/-- Definitional equality for `disagreeingPairCount`. -/
lemma disagreeingPairCount_def (G : SimpleGraph V) (H : SimpleGraph W)
    (Ω : Finset V) (Λ : Finset W) (ϕ : Ω ≃ Λ) :
    disagreeingPairCount G H Ω Λ ϕ = by
      classical
      exact ((Ω ×ˢ Ω).filter fun p : V × V ↦
        if h : p.1 ∈ Ω ∧ p.2 ∈ Ω then
          ¬(G.Adj p.1 p.2 ↔ H.Adj (ϕ ⟨p.1, h.1⟩) (ϕ ⟨p.2, h.2⟩))
        else False).card := rfl

/-- Evaluation of `disagreeingPairCount` in terms of `Finset.card` with explicit decidability. -/
theorem disagreeingPairCount_eq_card [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (Ω : Finset V) (Λ : Finset W) (ϕ : Ω ≃ Λ) :
    disagreeingPairCount G H Ω Λ ϕ =
      ((Ω ×ˢ Ω).filter fun p : V × V ↦
        if h : p.1 ∈ Ω ∧ p.2 ∈ Ω then
          ¬(G.Adj p.1 p.2 ↔ H.Adj (ϕ ⟨p.1, h.1⟩) (ϕ ⟨p.2, h.2⟩))
        else False).card := by
  rw [disagreeingPairCount_def]
  congr 1
  ext p
  simp

/-- Generalized parametrized adjacency matrix of a simple graph `G` taking value `δ₁` on edges,
`δ₂` on non-edges, and `δ₃` on the diagonal. -/
noncomputable def paramAdjMatrix (G : SimpleGraph V) (δ₁ δ₂ δ₃ : ℝ) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦ if i = j then δ₃ else if G.Adj i j then δ₁ else δ₂

/-- Definitional equality for `paramAdjMatrix`. -/
lemma paramAdjMatrix_def (G : SimpleGraph V) (δ₁ δ₂ δ₃ : ℝ) :
    paramAdjMatrix G δ₁ δ₂ δ₃ = by
      classical
      exact Matrix.of fun i j ↦ if i = j then δ₃ else if G.Adj i j then δ₁ else δ₂ := rfl

/-- Entrywise evaluation of `paramAdjMatrix`. -/
@[simp]
theorem paramAdjMatrix_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ₁ δ₂ δ₃ : ℝ) (i j : V) :
    paramAdjMatrix G δ₁ δ₂ δ₃ i j = if i = j then δ₃ else if G.Adj i j then δ₁ else δ₂ := by
  rw [paramAdjMatrix_def, Matrix.of_apply]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hadj : G.Adj i j <;> simp [hij, hadj]

/-- The `{-1, 1}`-adjacency matrix of a simple graph `G` with `-1` on the diagonal, `1` on edges,
and `-1` on distinct non-edges (Section 2 of the paper). -/
noncomputable def signedAdjMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  paramAdjMatrix G 1 (-1) (-1)

/-- Definitional equality for `signedAdjMatrix`. -/
lemma signedAdjMatrix_def (G : SimpleGraph V) :
    signedAdjMatrix G = paramAdjMatrix G 1 (-1) (-1) := rfl

/-- Entrywise evaluation of `signedAdjMatrix`. -/
@[simp]
theorem signedAdjMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    signedAdjMatrix G i j = if G.Adj i j then 1 else -1 := by
  classical
  rw [signedAdjMatrix_def, paramAdjMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hadj : G.Adj i j <;> simp [hij, hadj]

/-- `signedAdjMatrix G` is symmetric. -/
theorem signedAdjMatrix_isSymm (G : SimpleGraph V) : (signedAdjMatrix G).IsSymm := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, signedAdjMatrix_apply]
  by_cases hadj : G.Adj j i
  · have hadj' : G.Adj i j := G.symm.symm j i hadj
    simp [hadj, hadj']
  · have hadj' : ¬G.Adj i j := fun h ↦ hadj (G.symm.symm i j h)
    simp [hadj, hadj']

/-- The zero-diagonal `{-1, 1}`-adjacency matrix of a simple graph `G` with `0` on the diagonal,
`1` on edges, and `-1` on distinct non-edges (Section 6 of the paper). -/
noncomputable def zeroDiagSignedAdjMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  paramAdjMatrix G 1 (-1) 0

/-- Definitional equality for `zeroDiagSignedAdjMatrix`. -/
lemma zeroDiagSignedAdjMatrix_def (G : SimpleGraph V) :
    zeroDiagSignedAdjMatrix G = paramAdjMatrix G 1 (-1) 0 := rfl

/-- Entrywise evaluation of `zeroDiagSignedAdjMatrix`. -/
@[simp]
theorem zeroDiagSignedAdjMatrix_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V) :
    zeroDiagSignedAdjMatrix G i j = if i = j then 0 else if G.Adj i j then 1 else -1 := by
  rw [zeroDiagSignedAdjMatrix_def, paramAdjMatrix_apply]

/-- `zeroDiagSignedAdjMatrix G` is symmetric. -/
theorem zeroDiagSignedAdjMatrix_isSymm (G : SimpleGraph V) :
    (zeroDiagSignedAdjMatrix G).IsSymm := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, zeroDiagSignedAdjMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases hadj : G.Adj j i
    · have hadj' : G.Adj i j := G.symm.symm j i hadj
      simp [hij, hji, hadj, hadj']
    · have hadj' : ¬G.Adj i j := fun h ↦ hadj (G.symm.symm i j h)
      simp [hij, hji, hadj, hadj']

end GraphMatching

/-! ### Partial Permutation Matrices and Doubly Substochastic Polytopes -/

section Polytopes

/-- The set `Π_{c,d,e}` of `c × d` binary partial permutation matrices with row sums at most `1`,
column sums at most `1`, and total entry sum equal to `e`. -/
def partialPermMatrices (c d e : ℕ) : Set (Matrix (Fin c) (Fin d) ℝ) :=
  {X | (∀ i j, X i j = 0 ∨ X i j = 1) ∧
    (∀ i, ∑ j, X i j ≤ 1) ∧
    (∀ j, ∑ i, X i j ≤ 1) ∧
    ∑ i, ∑ j, X i j = (e : ℝ)}

/-- Definitional equality for `partialPermMatrices`. -/
lemma partialPermMatrices_def (c d e : ℕ) :
    partialPermMatrices c d e =
      {X | (∀ i j, X i j = 0 ∨ X i j = 1) ∧
        (∀ i, ∑ j, X i j ≤ 1) ∧
        (∀ j, ∑ i, X i j ≤ 1) ∧
        ∑ i, ∑ j, X i j = (e : ℝ)} := rfl

/-- Membership characterization for `partialPermMatrices`. -/
@[simp]
theorem mem_partialPermMatrices_iff {c d e : ℕ} {X : Matrix (Fin c) (Fin d) ℝ} :
    X ∈ partialPermMatrices c d e ↔
      (∀ i j, X i j = 0 ∨ X i j = 1) ∧
      (∀ i, ∑ j, X i j ≤ 1) ∧
      (∀ j, ∑ i, X i j ≤ 1) ∧
      ∑ i, ∑ j, X i j = (e : ℝ) := Iff.rfl

/-- The convex polytope `𝒟_{c,d,e}` of `c × d` entrywise nonnegative real matrices with row
sums at most `1`, column sums at most `1`, and total entry sum equal to `e`. -/
def doublySubstochasticFixedSum (c d e : ℕ) : Set (Matrix (Fin c) (Fin d) ℝ) :=
  {X | (∀ i j, 0 ≤ X i j) ∧
    (∀ i, ∑ j, X i j ≤ 1) ∧
    (∀ j, ∑ i, X i j ≤ 1) ∧
    ∑ i, ∑ j, X i j = (e : ℝ)}

/-- Definitional equality for `doublySubstochasticFixedSum`. -/
lemma doublySubstochasticFixedSum_def (c d e : ℕ) :
    doublySubstochasticFixedSum c d e =
      {X | (∀ i j, 0 ≤ X i j) ∧
        (∀ i, ∑ j, X i j ≤ 1) ∧
        (∀ j, ∑ i, X i j ≤ 1) ∧
        ∑ i, ∑ j, X i j = (e : ℝ)} := rfl

/-- Membership characterization for `doublySubstochasticFixedSum`. -/
@[simp]
theorem mem_doublySubstochasticFixedSum_iff {c d e : ℕ} {X : Matrix (Fin c) (Fin d) ℝ} :
    X ∈ doublySubstochasticFixedSum c d e ↔
      (∀ i j, 0 ≤ X i j) ∧
      (∀ i, ∑ j, X i j ≤ 1) ∧
      (∀ j, ∑ i, X i j ≤ 1) ∧
      ∑ i, ∑ j, X i j = (e : ℝ) := Iff.rfl

/-- Every partial permutation matrix in `Π_{c,d,e}` lies in `𝒟_{c,d,e}`. -/
theorem partialPermMatrices_subset_doublySubstochasticFixedSum (c d e : ℕ) :
    partialPermMatrices c d e ⊆ doublySubstochasticFixedSum c d e := by
  rintro X ⟨h01, hr, hc, hs⟩
  refine ⟨fun i j ↦ ?_, hr, hc, hs⟩
  rcases h01 i j with h0 | h1 <;> linarith

/-- The canonical `m × n` core alignment matrix `[[I_K, 0], [0, 0]]` with `1`s on the first `K`
diagonal entries and `0`s elsewhere. -/
def canonicalCoreMatrix (m n K : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) < K ∧ (i : ℕ) = (j : ℕ) then 1 else 0

/-- Definitional equality for `canonicalCoreMatrix`. -/
lemma canonicalCoreMatrix_def (m n K : ℕ) :
    canonicalCoreMatrix m n K =
      Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if (i : ℕ) < K ∧ (i : ℕ) = (j : ℕ) then 1 else 0 := rfl

/-- Entrywise evaluation of `canonicalCoreMatrix`. -/
@[simp]
theorem canonicalCoreMatrix_apply (m n K : ℕ) (i : Fin m) (j : Fin n) :
    canonicalCoreMatrix m n K i j = if (i : ℕ) < K ∧ (i : ℕ) = (j : ℕ) then 1 else 0 := rfl

/-- For `K ≤ min m n`, `canonicalCoreMatrix m n K` belongs to `Π_{m,n,K}`. -/
theorem canonicalCoreMatrix_mem_partialPermMatrices {m n K : ℕ} (hKm : K ≤ m) (hKn : K ≤ n) :
    canonicalCoreMatrix m n K ∈ partialPermMatrices m n K := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · simp only [canonicalCoreMatrix_apply]
    split_ifs <;> simp
  · calc
      ∑ j : Fin n, canonicalCoreMatrix m n K i j
          ≤ ∑ j : Fin n, if (j : ℕ) = (i : ℕ) then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [canonicalCoreMatrix_apply]
        split_ifs with h₁ h₂ h₃
        · exact le_rfl
        · exact False.elim (h₂ h₁.2.symm)
        · norm_num
        · exact le_rfl
      _ ≤ 1 := by
        by_cases hin : (i : ℕ) < n
        · let j₀ : Fin n := ⟨i, hin⟩
          have heq : (∑ j : Fin n, if (j : ℕ) = (i : ℕ) then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single j₀]
            · simp [j₀]
            · intro j _ hj
              have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hj (Fin.ext h)
              simp [hne]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
          linarith
        · have h0 : ∀ j : Fin n, (if (j : ℕ) = (i : ℕ) then (1 : ℝ) else 0) = 0 := by
            intro j
            have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hin (h ▸ j.isLt)
            simp [hne]
          simp [h0]
  · calc
      ∑ i : Fin m, canonicalCoreMatrix m n K i j
          ≤ ∑ i : Fin m, if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [canonicalCoreMatrix_apply]
        split_ifs with h₁ h₂ h₃
        · exact le_rfl
        · exact False.elim (h₂ h₁.2)
        · norm_num
        · exact le_rfl
      _ ≤ 1 := by
        by_cases hjm : (j : ℕ) < m
        · let i₀ : Fin m := ⟨j, hjm⟩
          have heq : (∑ i : Fin m, if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single i₀]
            · simp [i₀]
            · intro i _ hi
              have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hi (Fin.ext h)
              simp [hne]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
          linarith
        · have h0 : ∀ i : Fin m, (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) = 0 := by
            intro i
            have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hjm (h ▸ i.isLt)
            simp [hne]
          simp [h0]
  · have hrow : ∀ i : Fin m,
        (∑ j : Fin n, canonicalCoreMatrix m n K i j) = if (i : ℕ) < K then 1 else 0 := by
      intro i
      by_cases hiK : (i : ℕ) < K
      · let j₀ : Fin n := ⟨i, lt_of_lt_of_le hiK hKn⟩
        rw [Finset.sum_eq_single j₀]
        · simp [j₀, hiK]
        · intro j _ hj
          have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
          simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hiK h))]
        apply Finset.sum_eq_zero
        intro j _
        simp [hiK]
    simp_rw [hrow]
    rw [← Finset.sum_filter]
    calc
      ∑ i ∈ Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < K, (1 : ℝ)
          = ∑ k : Fin K, (1 : ℝ) := by
        symm
        refine Finset.sum_nbij (fun k : Fin K ↦ (⟨k, lt_of_lt_of_le k.isLt hKm⟩ : Fin m))
          ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro k _
          simp [k.isLt]
        · intro k₁ _ k₂ _ hk
          exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hk)
        · intro i hi
          rw [Finset.coe_filter, Set.mem_ofPred_eq] at hi
          exact ⟨⟨i, hi.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      _ = (K : ℝ) := by simp

/-- The block direct sum `I_s ⊕ X : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin d) ℝ` fixing the first
`s` seed vertices identically and placing `X` on the nonseed block. -/
def seedDirectSum {s c d : ℕ} (X : Matrix (Fin c) (Fin d) ℝ) :
    Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) 0 0 X

/-- Definitional equality for `seedDirectSum`. -/
lemma seedDirectSum_def {s c d : ℕ} (X : Matrix (Fin c) (Fin d) ℝ) :
    seedDirectSum (s := s) X = Matrix.fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) 0 0 X := rfl

/-- Evaluation of `seedDirectSum` on the top-left seed block. -/
@[simp]
theorem seedDirectSum_inl_inl {s c d : ℕ} (X : Matrix (Fin c) (Fin d) ℝ) (i j : Fin s) :
    seedDirectSum (s := s) X (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
  simp [seedDirectSum_def, Matrix.one_apply]

/-- Evaluation of `seedDirectSum` on the top-right off-diagonal block. -/
@[simp]
theorem seedDirectSum_inl_inr {s c d : ℕ} (X : Matrix (Fin c) (Fin d) ℝ) (i : Fin s) (j : Fin d) :
    seedDirectSum (s := s) X (Sum.inl i) (Sum.inr j) = 0 := by
  simp [seedDirectSum_def]

/-- Evaluation of `seedDirectSum` on the bottom-left off-diagonal block. -/
@[simp]
theorem seedDirectSum_inr_inl {s c d : ℕ} (X : Matrix (Fin c) (Fin d) ℝ) (i : Fin c) (j : Fin s) :
    seedDirectSum (s := s) X (Sum.inr i) (Sum.inl j) = 0 := by
  simp [seedDirectSum_def]

/-- Evaluation of `seedDirectSum` on the bottom-right nonseed block. -/
@[simp]
theorem seedDirectSum_inr_inr {s c d : ℕ} (X : Matrix (Fin c) (Fin d) ℝ) (i : Fin c) (j : Fin d) :
    seedDirectSum (s := s) X (Sum.inr i) (Sum.inr j) = X i j := by
  simp [seedDirectSum_def]

end Polytopes

/-! ### Matching Objectives, GLAP Reduction, and the ssSGM Algorithm -/

section Algorithm

/-- The quadratic graph-matching trace objective `trace (A * X * B * Xᵀ)`. -/
def matchingTraceObj {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (X : Matrix α β ℝ) : ℝ :=
  Matrix.trace (A * X * B * Xᵀ)

/-- Definitional equality for `matchingTraceObj`. -/
lemma matchingTraceObj_def {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (X : Matrix α β ℝ) :
    matchingTraceObj A B X = Matrix.trace (A * X * B * Xᵀ) := rfl

/-- The seeded subgraph-subgraph matching objective `trace (A * (I_s ⊕ X) * B * (I_s ⊕ X)ᵀ)`. -/
def seededMatchingObj {s c d : ℕ}
    (A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ)
    (B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ)
    (X : Matrix (Fin c) (Fin d) ℝ) : ℝ :=
  matchingTraceObj A B (seedDirectSum (s := s) X)

/-- Definitional equality for `seededMatchingObj`. -/
lemma seededMatchingObj_def {s c d : ℕ}
    (A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ)
    (B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ)
    (X : Matrix (Fin c) (Fin d) ℝ) :
    seededMatchingObj A B X = matchingTraceObj A B (seedDirectSum (s := s) X) := rfl

/-- The linear objective `trace (Mᵀ * X)` of the generalized linear assignment problem (GLAP). -/
def glapObj {c d : ℕ} (M : Matrix (Fin c) (Fin d) ℝ) (X : Matrix (Fin c) (Fin d) ℝ) : ℝ :=
  Matrix.trace (Mᵀ * X)

/-- Definitional equality for `glapObj`. -/
lemma glapObj_def {c d : ℕ} (M : Matrix (Fin c) (Fin d) ℝ) (X : Matrix (Fin c) (Fin d) ℝ) :
    glapObj M X = Matrix.trace (Mᵀ * X) := rfl

/-- `glapObj M X` equals the entrywise inner product `∑ i, ∑ j, M i j * X i j`. -/
theorem glapObj_eq_sum {c d : ℕ} (M : Matrix (Fin c) (Fin d) ℝ) (X : Matrix (Fin c) (Fin d) ℝ) :
    glapObj M X = ∑ i : Fin c, ∑ j : Fin d, M i j * X i j := by
  simp only [glapObj_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The `(c + (d - e)) × (d + (c - e))` augmented cost matrix
`[[M, u E], [u E, l E]]` reducing GLAP on `Π_{c,d,e}` to a square linear assignment problem
(Lemma 2 / Algorithm 2 of the paper). -/
def augmentedAssignmentMatrix {c d : ℕ} (M : Matrix (Fin c) (Fin d) ℝ) (e : ℕ) (l u : ℝ) :
    Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ :=
  Matrix.fromBlocks M (Matrix.of fun _ _ ↦ u) (Matrix.of fun _ _ ↦ u) (Matrix.of fun _ _ ↦ l)

/-- Definitional equality for `augmentedAssignmentMatrix`. -/
lemma augmentedAssignmentMatrix_def {c d : ℕ} (M : Matrix (Fin c) (Fin d) ℝ) (e : ℕ) (l u : ℝ) :
    augmentedAssignmentMatrix M e l u =
      Matrix.fromBlocks M (Matrix.of fun _ _ ↦ u)
        (Matrix.of fun _ _ ↦ u) (Matrix.of fun _ _ ↦ l) := rfl

/-- Top-left block of `augmentedAssignmentMatrix`. -/
@[simp]
theorem augmentedAssignmentMatrix_inl_inl {c d : ℕ} (M : Matrix (Fin c) (Fin d) ℝ)
    (e : ℕ) (l u : ℝ) (i : Fin c) (j : Fin d) :
    augmentedAssignmentMatrix M e l u (Sum.inl i) (Sum.inl j) = M i j := by
  simp [augmentedAssignmentMatrix_def]

/-- Top-right block of `augmentedAssignmentMatrix`. -/
@[simp]
theorem augmentedAssignmentMatrix_inl_inr {c d : ℕ} (M : Matrix (Fin c) (Fin d) ℝ)
    (e : ℕ) (l u : ℝ) (i : Fin c) (j : Fin (c - e)) :
    augmentedAssignmentMatrix M e l u (Sum.inl i) (Sum.inr j) = u := by
  simp [augmentedAssignmentMatrix_def]

/-- Bottom-left block of `augmentedAssignmentMatrix`. -/
@[simp]
theorem augmentedAssignmentMatrix_inr_inl {c d : ℕ} (M : Matrix (Fin c) (Fin d) ℝ)
    (e : ℕ) (l u : ℝ) (i : Fin (d - e)) (j : Fin d) :
    augmentedAssignmentMatrix M e l u (Sum.inr i) (Sum.inl j) = u := by
  simp [augmentedAssignmentMatrix_def]

/-- Bottom-right block of `augmentedAssignmentMatrix`. -/
@[simp]
theorem augmentedAssignmentMatrix_inr_inr {c d : ℕ} (M : Matrix (Fin c) (Fin d) ℝ)
    (e : ℕ) (l u : ℝ) (i : Fin (d - e)) (j : Fin (c - e)) :
    augmentedAssignmentMatrix M e l u (Sum.inr i) (Sum.inr j) = l := by
  simp [augmentedAssignmentMatrix_def]

/-- The uniform initial Frank-Wolfe matrix in `𝒟_{c,d,e}` with every entry equal to
`e / (c * d)`. -/
noncomputable def fwInitMatrix (c d e : ℕ) : Matrix (Fin c) (Fin d) ℝ :=
  Matrix.of fun _ _ ↦ (e : ℝ) / ((c : ℝ) * (d : ℝ))

/-- Definitional equality for `fwInitMatrix`. -/
lemma fwInitMatrix_def (c d e : ℕ) :
    fwInitMatrix c d e = Matrix.of fun _ _ ↦ (e : ℝ) / ((c : ℝ) * (d : ℝ)) := rfl

/-- Entrywise evaluation of `fwInitMatrix`. -/
@[simp]
theorem fwInitMatrix_apply (c d e : ℕ) (i : Fin c) (j : Fin d) :
    fwInitMatrix c d e i j = (e : ℝ) / ((c : ℝ) * (d : ℝ)) := rfl

/-- The Frank-Wolfe linearization coefficient matrix
`A^{(21)} B^{(12)} + A^{(22)} Z B^{(22)}` at current iterate `Z` (Section 3.2 of the paper). -/
def fwLinearCoeff {s c d : ℕ}
    (A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ)
    (B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ)
    (Z : Matrix (Fin c) (Fin d) ℝ) : Matrix (Fin c) (Fin d) ℝ :=
  A.toBlocks₂₁ * B.toBlocks₁₂ + A.toBlocks₂₂ * Z * B.toBlocks₂₂

/-- Definitional equality for `fwLinearCoeff`. -/
lemma fwLinearCoeff_def {s c d : ℕ}
    (A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ)
    (B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ)
    (Z : Matrix (Fin c) (Fin d) ℝ) :
    fwLinearCoeff A B Z = A.toBlocks₂₁ * B.toBlocks₁₂ + A.toBlocks₂₂ * Z * B.toBlocks₂₂ := rfl

/-- Exact 1D line-search step size `λ* ∈ [0, 1]` maximizing the quadratic objective
`λ ↦ seededMatchingObj A B (λ • X* + (1 - λ) • Z)` on `[0, 1]`. -/
noncomputable def fwLineSearchCoeff {s c d : ℕ}
    (A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ)
    (B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ)
    (Z Xstar : Matrix (Fin c) (Fin d) ℝ) : ℝ :=
  let Δ := Xstar - Z
  let q2 := Matrix.trace (A.toBlocks₂₂ * Δ * B.toBlocks₂₂ * Δᵀ)
  let q1 := 2 * glapObj (fwLinearCoeff A B Z) Δ
  if q2 < 0 then max 0 (min 1 (-q1 / (2 * q2)))
  else if 0 < q1 + q2 then 1 else 0

/-- Definitional equality for `fwLineSearchCoeff`. -/
lemma fwLineSearchCoeff_def {s c d : ℕ}
    (A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ)
    (B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ)
    (Z Xstar : Matrix (Fin c) (Fin d) ℝ) :
    fwLineSearchCoeff A B Z Xstar =
      let Δ := Xstar - Z
      let q2 := Matrix.trace (A.toBlocks₂₂ * Δ * B.toBlocks₂₂ * Δᵀ)
      let q1 := 2 * glapObj (fwLinearCoeff A B Z) Δ
      if q2 < 0 then max 0 (min 1 (-q1 / (2 * q2)))
      else if 0 < q1 + q2 then 1 else 0 := rfl

/-- The convex combination `λ* • X* + (1 - λ*) • Z` produced by the Frank-Wolfe line search. -/
noncomputable def fwLineSearchStep {s c d : ℕ}
    (A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ)
    (B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ)
    (Z Xstar : Matrix (Fin c) (Fin d) ℝ) : Matrix (Fin c) (Fin d) ℝ :=
  let lam := fwLineSearchCoeff A B Z Xstar
  lam • Xstar + (1 - lam) • Z

/-- Definitional equality for `fwLineSearchStep`. -/
lemma fwLineSearchStep_def {s c d : ℕ}
    (A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ)
    (B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ)
    (Z Xstar : Matrix (Fin c) (Fin d) ℝ) :
    fwLineSearchStep A B Z Xstar =
      let lam := fwLineSearchCoeff A B Z Xstar
      lam • Xstar + (1 - lam) • Z := rfl

/-- Exact GLAP maximizer `arg max_{X ∈ Π_{c,d,e}} trace (Mᵀ * X)` (Algorithm 2 of the paper,
returning `0` if `e > min c d`). -/
noncomputable def glapSolve {c d : ℕ} (M : Matrix (Fin c) (Fin d) ℝ) (e : ℕ) :
    Matrix (Fin c) (Fin d) ℝ := by
  classical
  exact if h : ∃ X ∈ partialPermMatrices c d e, ∀ Y ∈ partialPermMatrices c d e,
      glapObj M Y ≤ glapObj M X then
    Classical.choose h
  else 0

/-- Definitional equality for `glapSolve`. -/
lemma glapSolve_def {c d : ℕ} (M : Matrix (Fin c) (Fin d) ℝ) (e : ℕ) :
    glapSolve M e = by
      classical
      exact if h : ∃ X ∈ partialPermMatrices c d e, ∀ Y ∈ partialPermMatrices c d e,
          glapObj M Y ≤ glapObj M X then
        Classical.choose h
      else 0 := rfl

/-- One Frank-Wolfe iteration of the `ssSGM` algorithm (Algorithm 1 loop body). -/
noncomputable def ssSgmStep {s c d : ℕ}
    (A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ)
    (B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ)
    (e : ℕ) (Z : Matrix (Fin c) (Fin d) ℝ) : Matrix (Fin c) (Fin d) ℝ :=
  let M := fwLinearCoeff A B Z
  let Xstar := glapSolve M e
  fwLineSearchStep A B Z Xstar

/-- Definitional equality for `ssSgmStep`. -/
lemma ssSgmStep_def {s c d : ℕ}
    (A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ)
    (B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ)
    (e : ℕ) (Z : Matrix (Fin c) (Fin d) ℝ) :
    ssSgmStep A B e Z = fwLineSearchStep A B Z (glapSolve (fwLinearCoeff A B Z) e) := rfl

/-- `T` Frank-Wolfe iterations of `ssSGM` starting from `fwInitMatrix c d e`. -/
noncomputable def ssSgmIter {s c d : ℕ}
    (A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ)
    (B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ)
    (e : ℕ) : ℕ → Matrix (Fin c) (Fin d) ℝ
  | 0 => fwInitMatrix c d e
  | t + 1 => ssSgmStep A B e (ssSgmIter A B e t)

/-- Final discrete projection step of `ssSGM`: `arg max_{X ∈ Π_{c,d,e}} trace (Zᵀ * X)`. -/
noncomputable def ssSgmProject {c d : ℕ} (Z : Matrix (Fin c) (Fin d) ℝ) (e : ℕ) :
    Matrix (Fin c) (Fin d) ℝ :=
  glapSolve Z e

/-- Definitional equality for `ssSgmProject`. -/
lemma ssSgmProject_def {c d : ℕ} (Z : Matrix (Fin c) (Fin d) ℝ) (e : ℕ) :
    ssSgmProject Z e = glapSolve Z e := rfl

/-- Decoded row support `Ω` of a seeded matching matrix `I_s ⊕ X*` in `Fin s ⊕ Fin c`. -/
noncomputable def ssSgmLeftSupport {s c d : ℕ} (Xstar : Matrix (Fin c) (Fin d) ℝ) :
    Finset (Fin s ⊕ Fin c) := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ j : Fin s ⊕ Fin d, seedDirectSum (s := s) Xstar i j = 1

/-- Decoded column support `Λ` of a seeded matching matrix `I_s ⊕ X*` in `Fin s ⊕ Fin d`. -/
noncomputable def ssSgmRightSupport {s c d : ℕ} (Xstar : Matrix (Fin c) (Fin d) ℝ) :
    Finset (Fin s ⊕ Fin d) := by
  classical
  exact Finset.univ.filter fun j ↦ ∃ i : Fin s ⊕ Fin c, seedDirectSum (s := s) Xstar i j = 1

end Algorithm

/-! ### Correlated Bernoulli Random Graph Model and Consistency Assumptions -/

section RandomGraphModel

open MeasureTheory ProbabilityTheory

/-- Parameters `(m, n, K, p, ρ)` of the generalized correlated Bernoulli random graph model
(Section 6.1 of the paper), with `1 ≤ K ≤ min m n`, edge probabilities `p i j ∈ [0, 1]`, and
core Pearson correlations `ρ i j ∈ [0, 1]`. -/
structure CorrelatedBernoulliParams where
  /-- Number of vertices in the first graph `G`. -/
  m : ℕ
  /-- Number of vertices in the second graph `H`. -/
  n : ℕ
  /-- Number of latent aligned core vertices. -/
  K : ℕ
  /-- Positivity of the core size `K`. -/
  K_pos : 1 ≤ K
  /-- Core size bounded by `m`. -/
  K_le_m : K ≤ m
  /-- Core size bounded by `n`. -/
  K_le_n : K ≤ n
  /-- Edge probability table on `{0, ..., max m n - 1}`. -/
  p : ℕ → ℕ → ℝ
  /-- Edge probabilities lie in `[0, 1]`. -/
  p_mem_Icc : ∀ i j, i < j → j < max m n → p i j ∈ Set.Icc (0 : ℝ) 1
  /-- Core edge correlation table on `{0, ..., K - 1}`. -/
  ρ : ℕ → ℕ → ℝ
  /-- Core edge correlations lie in `[0, 1]`. -/
  ρ_mem_Icc : ∀ i j, i < j → j < K → ρ i j ∈ Set.Icc (0 : ℝ) 1

/-- The joint probability of `(G.Adj i j, H.Adj i j)` in the correlated Bernoulli model
(Equation `(eqn:probs)` in Section 6.2). -/
def correlatedEdgeCellProb (pVal ρVal : ℝ) (a b : Bool) : ℝ :=
  match a, b with
  | true, true => pVal ^ 2 + ρVal * pVal * (1 - pVal)
  | true, false => (1 - ρVal) * pVal * (1 - pVal)
  | false, true => (1 - ρVal) * pVal * (1 - pVal)
  | false, false => (1 - pVal) ^ 2 + ρVal * pVal * (1 - pVal)

/-- Definitional equality for `correlatedEdgeCellProb`. -/
lemma correlatedEdgeCellProb_def (pVal ρVal : ℝ) (a b : Bool) :
    correlatedEdgeCellProb pVal ρVal a b =
      match a, b with
      | true, true => pVal ^ 2 + ρVal * pVal * (1 - pVal)
      | true, false => (1 - ρVal) * pVal * (1 - pVal)
      | false, true => (1 - ρVal) * pVal * (1 - pVal)
      | false, false => (1 - pVal) ^ 2 + ρVal * pVal * (1 - pVal) := rfl

/-- Unordered vertex pair `(i, j)` with `i < j < max θ.m θ.n` in the correlated Bernoulli model. -/
abbrev CouplingEdge (θ : CorrelatedBernoulliParams) : Type :=
  {p : Fin (max θ.m θ.n) × Fin (max θ.m θ.n) // (p.1 : ℕ) < (p.2 : ℕ)}

/-- Classical boolean indicator of adjacency in a simple graph `G`. -/
noncomputable def adjBool {V : Type*} (G : SimpleGraph V) (i j : V) : Bool := by
  classical
  exact decide (G.Adj i j)

/-- `adjBool G i j = true` if and only if `G.Adj i j`. -/
@[simp]
theorem adjBool_eq_true_iff {V : Type*} (G : SimpleGraph V) (i j : V) :
    adjBool G i j = true ↔ G.Adj i j := by
  classical
  simp [adjBool]

/-- `adjBool G i j = false` if and only if `¬G.Adj i j`. -/
@[simp]
theorem adjBool_eq_false_iff {V : Type*} (G : SimpleGraph V) (i j : V) :
    adjBool G i j = false ↔ ¬G.Adj i j := by
  classical
  simp [adjBool]

/-- Predicate stating that a pair of random simple graphs `(G, H)` on `(Ω, P)` follows the
correlated Bernoulli random graph distribution with parameters `θ`. -/
def IsCorrelatedBernoulliGraphs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ : CorrelatedBernoulliParams)
    (G : Ω → SimpleGraph (Fin θ.m)) (H : Ω → SimpleGraph (Fin θ.n)) : Prop :=
  Measurable G ∧ Measurable H ∧
  (∀ (i j : Fin θ.m), (i : ℕ) < (j : ℕ) →
    P.real {ω | (G ω).Adj i j} = θ.p i j) ∧
  (∀ (i j : Fin θ.n), (i : ℕ) < (j : ℕ) →
    P.real {ω | (H ω).Adj i j} = θ.p i j) ∧
  (∀ (i j : Fin θ.K) (a b : Bool), (i : ℕ) < (j : ℕ) →
    P.real {ω | adjBool (G ω) (Fin.castLE θ.K_le_m i) (Fin.castLE θ.K_le_m j) = a ∧
      adjBool (H ω) (Fin.castLE θ.K_le_n i) (Fin.castLE θ.K_le_n j) = b} =
      correlatedEdgeCellProb (θ.p i j) (θ.ρ i j) a b) ∧
  (∀ (i j : Fin (min θ.m θ.n)) (a b : Bool), (i : ℕ) < (j : ℕ) → θ.K ≤ (j : ℕ) →
    P.real {ω |
      adjBool (G ω) (Fin.castLE (min_le_left _ _) i) (Fin.castLE (min_le_left _ _) j) = a ∧
      adjBool (H ω) (Fin.castLE (min_le_right _ _) i) (Fin.castLE (min_le_right _ _) j) = b} =
      correlatedEdgeCellProb (θ.p i j) 0 a b) ∧
  iIndepFun (fun e : CouplingEdge θ ↦
    fun ω : Ω ↦
      ((if h1 : (e.1.1 : ℕ) < θ.m then
          if h2 : (e.1.2 : ℕ) < θ.m then
            adjBool (G ω) ⟨e.1.1, h1⟩ ⟨e.1.2, h2⟩
          else false
        else false),
       (if h1 : (e.1.1 : ℕ) < θ.n then
          if h2 : (e.1.2 : ℕ) < θ.n then
            adjBool (H ω) ⟨e.1.1, h1⟩ ⟨e.1.2, h2⟩
          else false
        else false))) P

/-- Coordinate index type for the constructive 3-Bernoulli coupling of `(G, H)` (Section 6.2):
for each unordered pair `i < j < max m n`, branch `0` is `Y_{ij}`, branch `1` is
`Y_{ij,Heads}`, and branch `2` is `Y_{ij,Tails}`. -/
abbrev CouplingCoord (θ : CorrelatedBernoulliParams) : Type :=
  CouplingEdge θ × Fin 3

/-- Bernoulli success probability in `[0, 1]` for each coordinate of the 3-Bernoulli coupling. -/
noncomputable def couplingBernoulliParam (θ : CorrelatedBernoulliParams)
    (idx : CouplingCoord θ) : ℝ :=
  let i : ℕ := idx.1.1.1
  let j : ℕ := idx.1.1.2
  let pVal := θ.p i j
  let ρVal := θ.ρ i j
  match idx.2 with
  | 0 => pVal
  | 1 => if j < θ.K then ρVal + (1 - ρVal) * pVal else pVal
  | 2 => if j < θ.K then (1 - ρVal) * pVal else pVal

/-- `couplingBernoulliParam` lies in `[0, 1]` for every coordinate. -/
theorem couplingBernoulliParam_mem_Icc (θ : CorrelatedBernoulliParams)
    (idx : CouplingCoord θ) : couplingBernoulliParam θ idx ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := θ.p_mem_Icc idx.1.1.1 idx.1.1.2 idx.1.2 idx.1.1.2.isLt
  rcases hp with ⟨hp0, hp1⟩
  rcases idx with ⟨e, k⟩
  fin_cases k
  · simp [couplingBernoulliParam, hp0, hp1]
  · simp only [couplingBernoulliParam]
    split_ifs with hj
    · have hρ := θ.ρ_mem_Icc e.1.1 e.1.2 e.2 hj
      rcases hρ with ⟨hρ0, hρ1⟩
      constructor <;> nlinarith
    · exact ⟨hp0, hp1⟩
  · simp only [couplingBernoulliParam]
    split_ifs with hj
    · have hρ := θ.ρ_mem_Icc e.1.1 e.1.2 e.2 hj
      rcases hρ with ⟨hρ0, hρ1⟩
      constructor <;> nlinarith
    · exact ⟨hp0, hp1⟩

/-- The canonical product Bernoulli probability measure on `CouplingCoord θ → Bool` realizing
the correlated Bernoulli random graph pair `(G, H)`. -/
noncomputable def correlatedBernoulliSampleMeasure (θ : CorrelatedBernoulliParams) :
    Measure (CouplingCoord θ → Bool) :=
  Measure.pi fun idx ↦
    bernoulliMeasure true false ⟨couplingBernoulliParam θ idx, couplingBernoulliParam_mem_Icc θ idx⟩

/-- First graph `G(ω)` extracted from a sample `ω : CouplingCoord θ → Bool`. -/
def couplingGraphG (θ : CorrelatedBernoulliParams) (ω : CouplingCoord θ → Bool) :
    SimpleGraph (Fin θ.m) where
  Adj u v :=
    if hlt : (u : ℕ) < (v : ℕ) then
      let e : CouplingEdge θ :=
        ⟨(Fin.castLE (le_max_left _ _) u, Fin.castLE (le_max_left _ _) v), hlt⟩
      ω (e, 0) = true
    else if hgt : (v : ℕ) < (u : ℕ) then
      let e : CouplingEdge θ :=
        ⟨(Fin.castLE (le_max_left _ _) v, Fin.castLE (le_max_left _ _) u), hgt⟩
      ω (e, 0) = true
    else False
  symm := ⟨fun u v ↦ by
    dsimp only
    by_cases hlt : (u : ℕ) < (v : ℕ)
    · have hnot : ¬((v : ℕ) < (u : ℕ)) := Nat.not_lt_of_gt hlt
      simp [hlt, hnot]
    · by_cases hgt : (v : ℕ) < (u : ℕ)
      · simp [hlt, hgt]
      · simp [hlt, hgt]⟩
  loopless := ⟨fun u ↦ by simp⟩

/-- Second graph `H(ω)` extracted from a sample `ω : CouplingCoord θ → Bool` using the
three-Bernoulli coupling `Y_{ij}` (branch `0`), `Y_{ij,Heads}` (branch `1`), and
`Y_{ij,Tails}` (branch `2`). -/
def couplingGraphH (θ : CorrelatedBernoulliParams) (ω : CouplingCoord θ → Bool) :
    SimpleGraph (Fin θ.n) where
  Adj u v :=
    if hlt : (u : ℕ) < (v : ℕ) then
      let e : CouplingEdge θ :=
        ⟨(Fin.castLE (le_max_right _ _) u, Fin.castLE (le_max_right _ _) v), hlt⟩
      if (v : ℕ) < θ.K then
        if ω (e, 0) then ω (e, 1) = true else ω (e, 2) = true
      else ω (e, 1) = true
    else if hgt : (v : ℕ) < (u : ℕ) then
      let e : CouplingEdge θ :=
        ⟨(Fin.castLE (le_max_right _ _) v, Fin.castLE (le_max_right _ _) u), hgt⟩
      if (u : ℕ) < θ.K then
        if ω (e, 0) then ω (e, 1) = true else ω (e, 2) = true
      else ω (e, 1) = true
    else False
  symm := ⟨fun u v ↦ by
    dsimp only
    by_cases hlt : (u : ℕ) < (v : ℕ)
    · have hnot : ¬((v : ℕ) < (u : ℕ)) := Nat.not_lt_of_gt hlt
      simp [hlt, hnot]
    · by_cases hgt : (v : ℕ) < (u : ℕ)
      · simp [hlt, hgt]
      · simp [hlt, hgt]⟩
  loopless := ⟨fun u ↦ by simp⟩

/-- Minimum excess correlation `ε(θ) = min_{i < j < K} (ρ_{ij} - (1 - 2q)^2)` (or `1/2` when
`K ≤ 1`). -/
noncomputable def excessCorrelation (θ : CorrelatedBernoulliParams) (q : ℝ) : ℝ :=
  if hK : 2 ≤ θ.K then
    let pairs := (Finset.range θ.K ×ˢ Finset.range θ.K).filter fun p : ℕ × ℕ ↦ p.1 < p.2
    have hne : pairs.Nonempty := by
      refine ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, Nat.zero_lt_one⟩⟩
      exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    pairs.inf' hne fun p ↦ θ.ρ p.1 p.2 - (1 - 2 * q) ^ 2
  else 1 / 2

/-- Definitional equality for `excessCorrelation`. -/
lemma excessCorrelation_def (θ : CorrelatedBernoulliParams) (q : ℝ) :
    excessCorrelation θ q =
      if hK : 2 ≤ θ.K then
        let pairs := (Finset.range θ.K ×ˢ Finset.range θ.K).filter fun p : ℕ × ℕ ↦ p.1 < p.2
        have hne : pairs.Nonempty := by
          refine ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, Nat.zero_lt_one⟩⟩
          exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
        pairs.inf' hne fun p ↦ θ.ρ p.1 p.2 - (1 - 2 * q) ^ 2
      else 1 / 2 := rfl

/-- The three standing assumptions of Section 6 on a sequence of
correlated Bernoulli random graph models indexed by `𝔫 : ℕ` (for `𝔫 ≥ 1`):
1. `max (θ 𝔫).m (θ 𝔫).n = 𝔫` for all `𝔫 ≥ 1`.
2. There exists a sequence `q : ℕ → ℝ` with `q 𝔫 ∈ (0, 1/2)` for all `𝔫 ≥ 1` such that
   `p_{ij} ∈ [q 𝔫, 1 - q 𝔫]` for all `i < j < 𝔫` and `ρ_{ij} > (1 - 2 q 𝔫)^2` for all
   `i < j < K`.
3. `ε(𝔫)^2 * K(𝔫) / log 𝔫 → ∞` as `𝔫 → ∞`. -/
structure ConsistencyAssumptions (θ : ℕ → CorrelatedBernoulliParams) : Type where
  /-- Scaling normalization `max m(𝔫) n(𝔫) = 𝔫` for all `𝔫 ≥ 1`. -/
  max_eq : ∀ 𝔫, 1 ≤ 𝔫 → max (θ 𝔫).m (θ 𝔫).n = 𝔫
  /-- Density-separation sequence `q(𝔫) ∈ (0, 1/2)` as a function of `𝔫` (`ssSGM.tex:722`). -/
  q : ℕ → ℝ
  /-- `0 < q 𝔫` for all `𝔫 ≥ 1`. -/
  q_pos : ∀ 𝔫, 1 ≤ 𝔫 → 0 < q 𝔫
  /-- `q 𝔫 < 1/2` for all `𝔫 ≥ 1`. -/
  q_lt_half : ∀ 𝔫, 1 ≤ 𝔫 → q 𝔫 < 1 / 2
  /-- Non-degeneracy `p_{ij} ∈ [q 𝔫, 1 - q 𝔫]` for all `i < j < 𝔫`. -/
  p_bounds : ∀ 𝔫, 1 ≤ 𝔫 → ∀ i j, i < j → j < 𝔫 → (θ 𝔫).p i j ∈ Set.Icc (q 𝔫) (1 - q 𝔫)
  /-- Excess correlation `ρ_{ij} > (1 - 2 q 𝔫)^2` for all `i < j < K(𝔫)`. -/
  ρ_gt : ∀ 𝔫, 1 ≤ 𝔫 → ∀ i j, i < j → j < (θ 𝔫).K → (1 - 2 * q 𝔫) ^ 2 < (θ 𝔫).ρ i j
  /-- Information-theoretic threshold `ε(𝔫)^2 * K(𝔫) / log 𝔫 → ∞`. -/
  snr_tendsto : Filter.Tendsto
    (fun 𝔫 : ℕ ↦ (excessCorrelation (θ 𝔫) (q 𝔫)) ^ 2 * ((θ 𝔫).K : ℝ) / Real.log (𝔫 : ℝ))
    Filter.atTop Filter.atTop

end RandomGraphModel

end Papers.arxiv_2306_04016
