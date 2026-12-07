module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Hoppe, Michael T. Schaub,
   "Representing Edge Flows on Graphs via Sparse Cell Complexes", arXiv:2309.01632,
   https://arxiv.org/abs/2309.01632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2309_01632.HodgeDecomposition

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flow Representation Learning Loss and Decision Cell Selection (`DCS`)

This module formalizes Section 3 (`sec:problem`, `main.tex:212-255`) of Josef Hoppe and
Michael T. Schaub, *Representing Edge Flows on Graphs via Sparse Cell Complexes*
(`arXiv:2309.01632`).

## Main definitions

- `Papers.arxiv_2309_01632.cellComplexLossSq`, `Papers.arxiv_2309_01632.cellComplexLoss`:
  squared and Frobenius harmonic-residual loss `loss(𝒞, F) = ‖harm_𝒞(F)‖_F` (`main.tex:235`).
- `Papers.arxiv_2309_01632.CellSelectionFeasible`: semantic feasibility predicate for
  `DCS(G, F, n, ε)` (`main.tex:251-254`).
- `Papers.arxiv_2309_01632.optMinCells`, `Papers.arxiv_2309_01632.optMinLoss`: the two
  optimization variants `(𝒫₁)` and `(𝒫₂)` (`main.tex:240-246`).
- `Papers.arxiv_2309_01632.DCSInstance`, `Papers.arxiv_2309_01632.encDCSInstance`:
  finite rational input representation and standard binary bitstring encoding of `(G, F, n, ε)`.
- `Papers.arxiv_2309_01632.DCSLanguage`, `Papers.arxiv_2309_01632.DCSGradientFreeLanguage`:
  decision languages for unrestricted and gradient-free edge flows.

## Main results

- `cellComplexLoss_le_of_subset`: greedy cell addition monotonically decreases loss.
- `cellComplexLoss_reorient`: invariance of `cellComplexLoss` under edge reorientation.
- `optMinCells_le_iff`, `optMinLoss_lt_iff`: exact correspondence between `(𝒫₁)`, `(𝒫₂)`, and
  the decision predicate `DCS`.
- `mem_DCSLanguage_iff_of_orientation`: `DCSLanguage` is independent of the choice of internal
  edge orientation on `G.induced`.
- `dcsGradientFreeLanguage_nonempty` and `dcsLanguage_compl_nonempty`: concrete non-degenerate
  positive and negative witnesses on a triangle `K₃` with unit cyclic flow.
-/

public section

namespace Papers.arxiv_2309_01632

open scoped BigOperators
open Turing.MultiTapeTM

section LossAndOptimization

variable {V : Type*} {G : SimpleGraph V} {O : EdgeOrientation G}
  [Fintype V] [Fintype G.edgeSet]

/-- Squared Frobenius norm of the harmonic projections `∑ᵢ ‖harm_𝒞(fᵢ)‖₂²` (`main.tex:235, 848`). -/
noncomputable def cellComplexLossSq (C : CellComplex2 G O)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) : ℝ :=
  (flows.map fun f ↦ ‖C.harmProj f‖ ^ 2).sum

/-- Frobenius harmonic loss `loss(𝒞, F) = √(∑ᵢ ‖harm_𝒞(fᵢ)‖₂²)` (`main.tex:235`). -/
noncomputable def cellComplexLoss (C : CellComplex2 G O)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) : ℝ :=
  Real.sqrt (cellComplexLossSq C flows)

/-- The squared loss is always nonnegative. -/
theorem cellComplexLossSq_nonneg (C : CellComplex2 G O)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) :
    0 ≤ cellComplexLossSq C flows := by
  unfold cellComplexLossSq
  exact List.sum_nonneg fun x hx ↦ by
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hx
    exact sq_nonneg _

/-- The loss function is always nonnegative. -/
theorem cellComplexLoss_nonneg (C : CellComplex2 G O)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) :
    0 ≤ cellComplexLoss C flows :=
  Real.sqrt_nonneg (cellComplexLossSq C flows)

/-- Squaring `cellComplexLoss` recovers `cellComplexLossSq`. -/
theorem cellComplexLoss_sq (C : CellComplex2 G O)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) :
    cellComplexLoss C flows ^ 2 = cellComplexLossSq C flows :=
  Real.sq_sqrt (cellComplexLossSq_nonneg C flows)

/-- For a positive threshold `ε > 0`, `loss(𝒞, F) < ε` iff `loss(𝒞, F)² < ε²`. -/
theorem cellComplexLoss_lt_iff (C : CellComplex2 G O)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) {ε : ℝ} (hε : 0 < ε) :
    cellComplexLoss C flows < ε ↔ cellComplexLossSq C flows < ε ^ 2 := by
  change Real.sqrt (cellComplexLossSq C flows) < ε ↔ cellComplexLossSq C flows < ε ^ 2
  rw [Real.sqrt_lt' hε]

/-- Empty flow list has zero squared loss. -/
@[simp]
theorem cellComplexLossSq_nil (C : CellComplex2 G O) :
    cellComplexLossSq C [] = 0 := by
  change (([] : List (EuclideanSpace ℝ G.edgeSet)).map fun f ↦ ‖C.harmProj f‖ ^ 2).sum = 0
  simp

/-- Empty flow list has zero loss. -/
@[simp]
theorem cellComplexLoss_nil (C : CellComplex2 G O) :
    cellComplexLoss C [] = 0 := by
  rw [cellComplexLoss, cellComplexLossSq_nil C, Real.sqrt_zero]

/-- Single flow squared loss is `‖harm_𝒞(f)‖²`. -/
@[simp]
theorem cellComplexLossSq_singleton (C : CellComplex2 G O)
    (f : EuclideanSpace ℝ G.edgeSet) :
    cellComplexLossSq C [f] = ‖C.harmProj f‖ ^ 2 := by
  change ([f].map fun x ↦ ‖C.harmProj x‖ ^ 2).sum = ‖C.harmProj f‖ ^ 2
  simp

/-- Single flow loss is `‖harm_𝒞(f)‖`. -/
@[simp]
theorem cellComplexLoss_singleton (C : CellComplex2 G O)
    (f : EuclideanSpace ℝ G.edgeSet) :
    cellComplexLoss C [f] = ‖C.harmProj f‖ := by
  rw [cellComplexLoss, cellComplexLossSq_singleton C f, Real.sqrt_sq (norm_nonneg _)]

/-- Cons expansion for squared loss. -/
theorem cellComplexLossSq_cons (C : CellComplex2 G O)
    (f : EuclideanSpace ℝ G.edgeSet) (flows : List (EuclideanSpace ℝ G.edgeSet)) :
    cellComplexLossSq C (f :: flows) = ‖C.harmProj f‖ ^ 2 + cellComplexLossSq C flows := by
  change ((f :: flows).map fun x ↦ ‖C.harmProj x‖ ^ 2).sum =
    ‖C.harmProj f‖ ^ 2 + (flows.map fun x ↦ ‖C.harmProj x‖ ^ 2).sum
  simp

/-- Adding 2-cells monotonically decreases squared loss (`main.tex:270-276`). -/
theorem cellComplexLossSq_le_of_subset {C₁ C₂ : CellComplex2 G O}
    (hsub : C₁.curlSubspace ≤ C₂.curlSubspace)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) :
    cellComplexLossSq C₂ flows ≤ cellComplexLossSq C₁ flows := by
  induction flows with
  | nil => simp
  | cons f fs ih =>
    rw [cellComplexLossSq_cons, cellComplexLossSq_cons]
    have hnorm := CellComplex2.norm_harmProj_le_of_subset hsub f
    have hsq : ‖C₂.harmProj f‖ ^ 2 ≤ ‖C₁.harmProj f‖ ^ 2 := by
      nlinarith [norm_nonneg (C₁.harmProj f), norm_nonneg (C₂.harmProj f)]
    linarith

/-- Adding 2-cells monotonically decreases Frobenius loss (`main.tex:270-276`). -/
theorem cellComplexLoss_le_of_subset {C₁ C₂ : CellComplex2 G O}
    (hsub : C₁.curlSubspace ≤ C₂.curlSubspace)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) :
    cellComplexLoss C₂ flows ≤ cellComplexLoss C₁ flows :=
  Real.sqrt_le_sqrt (cellComplexLossSq_le_of_subset hsub flows)

/-- Reorienting edges preserves squared loss. -/
theorem cellComplexLossSq_reorient (O₁ O₂ : EdgeOrientation G) (C : CellComplex2 G O₁)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) :
    cellComplexLossSq (C.reorient O₂) (flows.map (reorientFlow O₁ O₂)) =
      cellComplexLossSq C flows := by
  induction flows with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, cellComplexLossSq_cons]
    rw [CellComplex2.norm_harmProj_reorient O₁ O₂ C f, ih]

/-- Reorienting edges preserves Frobenius loss (`main.tex:162, 582`). -/
theorem cellComplexLoss_reorient (O₁ O₂ : EdgeOrientation G) (C : CellComplex2 G O₁)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) :
    cellComplexLoss (C.reorient O₂) (flows.map (reorientFlow O₁ O₂)) =
      cellComplexLoss C flows := by
  rw [cellComplexLoss, cellComplexLoss, cellComplexLossSq_reorient O₁ O₂ C flows]

/-- **Decision Cell Selection predicate (`eq:DCS`, `main.tex:251-254`)**: there exists a regular
2-dimensional cell complex `𝒞` extending `G` with at most `n` 2-cells and `loss(𝒞, F) < ε`. -/
def CellSelectionFeasible (O : EdgeOrientation G)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ C : CellComplex2 G O, C.cells.length ≤ n ∧ cellComplexLoss C flows < ε

/-- Unfolding lemma for `CellSelectionFeasible`. -/
theorem cellSelectionFeasible_iff (O : EdgeOrientation G)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) (n : ℕ) (ε : ℝ) :
    CellSelectionFeasible O flows n ε ↔
      ∃ C : CellComplex2 G O, C.cells.length ≤ n ∧ cellComplexLoss C flows < ε := by rfl

/-- Feasibility is invariant under changing edge reference orientations. -/
theorem cellSelectionFeasible_reorient (O₁ O₂ : EdgeOrientation G)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) (n : ℕ) (ε : ℝ) :
    CellSelectionFeasible O₂ (flows.map (reorientFlow O₁ O₂)) n ε ↔
      CellSelectionFeasible O₁ flows n ε := by
  constructor
  · rintro ⟨C, hlen, hloss⟩
    refine ⟨C.reorient O₁, hlen, ?_⟩
    have hback : (flows.map (reorientFlow O₁ O₂)).map (reorientFlow O₂ O₁) = flows := by
      rw [List.map_map]
      have hid : ((reorientFlow O₂ O₁ : _ → _) ∘ (reorientFlow O₁ O₂ : _ → _)) = id := by
        funext f
        ext e
        simp only [Function.comp_apply, id_eq, reorientFlow_apply]
        rw [orientationSign_symm O₂ O₁ e, ← mul_assoc, orientationSign_mul_self, one_mul]
      rw [hid, List.map_id]
    have hre := cellComplexLoss_reorient O₂ O₁ C (flows.map (reorientFlow O₁ O₂))
    rw [hback] at hre
    rwa [hre]
  · rintro ⟨C, hlen, hloss⟩
    refine ⟨C.reorient O₂, hlen, ?_⟩
    rwa [cellComplexLoss_reorient O₁ O₂ C flows]

/-- Optimization variant `(𝒫₁)` (`main.tex:240-242`): minimum number of 2-cells achieving
`loss(𝒞, F) < ε`. -/
noncomputable def optMinCells (O : EdgeOrientation G)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ C : CellComplex2 G O, C.cells.length = k ∧ cellComplexLoss C flows < ε}

/-- Optimization variant `(𝒫₂)` (`main.tex:244-246`): minimum loss achievable using at most `n`
2-cells. -/
noncomputable def optMinLoss (O : EdgeOrientation G)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ C : CellComplex2 G O, C.cells.length ≤ n ∧ r = cellComplexLoss C flows}

/-- `(𝒫₁)` attains at most `n` iff `DCS(G, F, n, ε)` holds (assuming some finite cell complex
achieves loss `< ε`). -/
theorem optMinCells_le_iff (flows : List (EuclideanSpace ℝ G.edgeSet)) (n : ℕ) (ε : ℝ)
    (hEx : ∃ C : CellComplex2 G O, cellComplexLoss C flows < ε) :
    optMinCells O flows ε ≤ n ↔ CellSelectionFeasible O flows n ε := by
  let S : Set ℕ :=
    {k : ℕ | ∃ C : CellComplex2 G O, C.cells.length = k ∧ cellComplexLoss C flows < ε}
  have hne : S.Nonempty := by
    obtain ⟨C, hC⟩ := hEx
    exact ⟨C.cells.length, C, rfl, hC⟩
  change sInf S ≤ n ↔ CellSelectionFeasible O flows n ε
  constructor
  · intro hle
    have hmem : sInf S ∈ S := Nat.sInf_mem hne
    obtain ⟨C, hlen, hloss⟩ := hmem
    exact ⟨C, hlen.le.trans hle, hloss⟩
  · rintro ⟨C, hlen, hloss⟩
    exact (Nat.sInf_le (s := S) ⟨C, rfl, hloss⟩).trans hlen

/-- `(𝒫₂)` has infimum strictly below `ε` iff `DCS(G, F, n, ε)` holds. -/
theorem optMinLoss_lt_iff (flows : List (EuclideanSpace ℝ G.edgeSet)) (n : ℕ) (ε : ℝ) :
    optMinLoss O flows n < ε ↔ CellSelectionFeasible O flows n ε := by
  let S : Set ℝ :=
    {r : ℝ | ∃ C : CellComplex2 G O, C.cells.length ≤ n ∧ r = cellComplexLoss C flows}
  have hne : S.Nonempty := ⟨cellComplexLoss (CellComplex2.skeleton G O) flows,
    CellComplex2.skeleton G O, Nat.zero_le n, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro r ⟨C, -, rfl⟩; exact cellComplexLoss_nonneg C flows⟩
  change sInf S < ε ↔ CellSelectionFeasible O flows n ε
  constructor
  · intro hlt
    obtain ⟨r, hr, hlt'⟩ := exists_lt_of_csInf_lt hne hlt
    obtain ⟨C, hlen, rfl⟩ := hr
    exact ⟨C, hlen, hlt'⟩
  · rintro ⟨C, hlen, hloss⟩
    exact lt_of_le_of_lt (csInf_le hbdd ⟨C, hlen, rfl⟩) hloss

end LossAndOptimization

section DecisionProblem

/-- A finite rational instance of the Decision Cell Selection (`DCS`) problem (`main.tex:251-254`),
representing a graph `G = (V, E)` with oriented edge list, observed rational edge flows
`F ∈ ℚ^{E × s}`, cell budget `n ∈ ℕ`, and loss threshold `ε ∈ ℚ`. -/
@[ext]
structure DCSInstance where
  /-- The underlying graph with vertex list and oriented reference edge list. -/
  graph : Cslib.Complexity.Graph
  /-- Observed rational edge flows, each entry aligned with `graph.edges`. -/
  flows : List (List ℚ)
  /-- Maximum allowed number of 2-cells `n`. -/
  maxCells : ℕ
  /-- Strict Frobenius loss threshold `ε`. -/
  threshold : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Tuple encoding underlying `encDCSInstance`: binary graph, binary rational flow matrix, binary
natural cell budget, and binary rational threshold. -/
abbrev encDCSFields :
    Cslib.Complexity.Graph × (List (List ℚ) × (ℕ × ℚ)) ↪ List Bool :=
  encPair Cslib.Complexity.encGraph
    (encPair (encList (encList encRat)) (encPair encNat encRat))

/-- Standard binary bitstring encoding of `DCSInstance`. -/
def encDCSInstance : DCSInstance ↪ List Bool where
  toFun inst := encDCSFields (inst.graph, (inst.flows, (inst.maxCells, inst.threshold)))
  inj' a b hab := by
    have h := encDCSFields.injective hab
    cases a; cases b
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Bitstring expansion of `encDCSInstance`. -/
theorem encDCSInstance_apply (inst : DCSInstance) :
    encDCSInstance inst =
      encDCSFields (inst.graph, (inst.flows, (inst.maxCells, inst.threshold))) := by rfl

/-- Constructing a `DCSInstance` from polynomial-time fields is polynomial-time. -/
theorem computableInPolyTime_dcsInstance_mk {α : Type} {encIn : α ↪ List Bool}
    {g : α → Cslib.Complexity.Graph} {f : α → List (List ℚ)}
    {n : α → ℕ} {ε : α → ℚ}
    (hg : ComputableInPolyTime g encIn Cslib.Complexity.encGraph)
    (hf : ComputableInPolyTime f encIn (encList (encList encRat)))
    (hn : ComputableInPolyTime n encIn encNat)
    (hε : ComputableInPolyTime ε encIn encRat) :
    ComputableInPolyTime (fun a ↦ DCSInstance.mk (g a) (f a) (n a) (ε a))
      encIn encDCSInstance :=
  ComputableInPolyTime.of_enc_eq (hg.prod (hf.prod (hn.prod hε))) fun a ↦
    (encDCSInstance_apply (DCSInstance.mk (g a) (f a) (n a) (ε a))).symm

/-- Convert a list of rational flow values aligned with `G.edges` into a real 1-cochain on the
induced simple graph `G.induced` with reference orientation `O`. Each edge `(u, v) = G.edges[i]`
contributes `+vals[i]` along `(u, v)` and `-vals[i]` along `(v, u)`. -/
noncomputable def orientedFlowOfList (G : Cslib.Complexity.Graph)
    (O : EdgeOrientation G.induced) (vals : List ℚ) :
    EuclideanSpace ℝ G.induced.edgeSet :=
  WithLp.toLp 2 fun e : G.induced.edgeSet ↦
    ∑ i : Fin G.edges.length,
      if G.edges[i] = ((O.dart e).fst.val, (O.dart e).snd.val) then (vals.getD i.val 0 : ℝ)
      else if G.edges[i] = ((O.dart e).snd.val, (O.dart e).fst.val) then -(vals.getD i.val 0 : ℝ)
      else 0

/-- Coordinatewise evaluation of `orientedFlowOfList`. -/
theorem orientedFlowOfList_apply (G : Cslib.Complexity.Graph)
    (O : EdgeOrientation G.induced) (vals : List ℚ) (e : G.induced.edgeSet) :
    orientedFlowOfList G O vals e =
      ∑ i : Fin G.edges.length,
        if G.edges[i] = ((O.dart e).fst.val, (O.dart e).snd.val) then (vals.getD i.val 0 : ℝ)
        else if G.edges[i] = ((O.dart e).snd.val, (O.dart e).fst.val) then -(vals.getD i.val 0 : ℝ)
        else 0 := by rfl

/-- `orientedFlowOfList` transforms covariantly under changing edge reference orientations. -/
theorem orientedFlowOfList_reorient (G : Cslib.Complexity.Graph)
    (O₁ O₂ : EdgeOrientation G.induced) (vals : List ℚ) :
    orientedFlowOfList G O₂ vals = reorientFlow O₁ O₂ (orientedFlowOfList G O₁ vals) := by
  classical
  ext e
  rw [reorientFlow_apply]
  change (∑ i : Fin G.edges.length,
    if G.edges[i] = ((O₂.dart e).fst.val, (O₂.dart e).snd.val) then (vals.getD i.val 0 : ℝ)
    else if G.edges[i] = ((O₂.dart e).snd.val, (O₂.dart e).fst.val) then -(vals.getD i.val 0 : ℝ)
    else 0) = orientationSign O₁ O₂ e * (∑ i : Fin G.edges.length,
    if G.edges[i] = ((O₁.dart e).fst.val, (O₁.dart e).snd.val) then (vals.getD i.val 0 : ℝ)
    else if G.edges[i] = ((O₁.dart e).snd.val, (O₁.dart e).fst.val) then -(vals.getD i.val 0 : ℝ)
    else 0)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hEq : O₁.dart e = O₂.dart e
  · rw [orientationSign_eq_one_of_eq hEq, hEq, one_mul]
  · rw [orientationSign_eq_neg_one_of_ne hEq]
    have hSymm : O₂.dart e = (O₁.dart e).symm := by
      rcases O₁.eq_or_eq_symm (O₂.dart e) e (O₂.dart_edge e) with h | h
      · exact absurd h.symm hEq
      · exact h
    have hne : (O₁.dart e).fst.val ≠ (O₁.dart e).snd.val := by
      intro heq
      exact G.induced.ne_of_adj (O₁.dart e).adj (Subtype.ext heq)
    have hfst : (O₂.dart e).fst = (O₁.dart e).snd := by rw [hSymm]; rfl
    have hsnd : (O₂.dart e).snd = (O₁.dart e).fst := by rw [hSymm]; rfl
    simp only [hfst, hsnd]
    by_cases h1 : G.edges[i.val] = ((O₁.dart e).fst.val, (O₁.dart e).snd.val)
    · simp [h1, hne, hne.symm]
    · by_cases h2 : G.edges[i.val] = ((O₁.dart e).snd.val, (O₁.dart e).fst.val)
      · simp [h2, hne, hne.symm]
      · simp [h1, h2]

/-- The real flow vectors associated to a `DCSInstance` under reference orientation `O`. -/
noncomputable def DCSInstance.toFlows (inst : DCSInstance)
    (O : EdgeOrientation inst.graph.induced) :
    List (EuclideanSpace ℝ inst.graph.induced.edgeSet) :=
  inst.flows.map (orientedFlowOfList inst.graph O)

/-- List-map formula for `DCSInstance.toFlows`. -/
theorem DCSInstance.toFlows_eq (inst : DCSInstance)
    (O : EdgeOrientation inst.graph.induced) :
    inst.toFlows O = inst.flows.map (orientedFlowOfList inst.graph O) := by rfl

/-- `toFlows` transforms via `reorientFlow` under orientation changes. -/
theorem DCSInstance.toFlows_reorient (inst : DCSInstance)
    (O₁ O₂ : EdgeOrientation inst.graph.induced) :
    inst.toFlows O₂ = (inst.toFlows O₁).map (reorientFlow O₁ O₂) := by
  simp only [DCSInstance.toFlows, List.map_map]
  refine List.map_congr_left fun vals _ ↦ ?_
  exact orientedFlowOfList_reorient inst.graph O₁ O₂ vals

/-- **Decision Cell Selection language (`eq:DCS`, `main.tex:251-254`)**: the set of finite
rational instances `(G, F, n, ε)` admitting a 2-cell complex `𝒞 ⊇ G` with `|𝒞₂| ≤ n` and
`loss(𝒞, F) < ε`. -/
def DCSLanguage : Set DCSInstance :=
  {inst |
    let O := EdgeOrientation.arbitrary inst.graph.induced
    CellSelectionFeasible O (inst.toFlows O) inst.maxCells inst.threshold}

/-- Membership in `DCSLanguage` can be checked using any reference orientation `O`. -/
theorem mem_DCSLanguage_iff_of_orientation (inst : DCSInstance)
    (O : EdgeOrientation inst.graph.induced) :
    inst ∈ DCSLanguage ↔
      CellSelectionFeasible O (inst.toFlows O) inst.maxCells inst.threshold := by
  change CellSelectionFeasible
    (EdgeOrientation.arbitrary inst.graph.induced)
    (inst.toFlows (EdgeOrientation.arbitrary inst.graph.induced)) inst.maxCells inst.threshold ↔ _
  rw [inst.toFlows_reorient (EdgeOrientation.arbitrary inst.graph.induced) O,
    cellSelectionFeasible_reorient]

/-- A `DCSInstance` is gradient-free if every observed flow satisfies `B₁ f = 0`
(`main.tex:224`). -/
def DCSInstance.IsGradientFree (inst : DCSInstance) : Prop :=
  let O := EdgeOrientation.arbitrary inst.graph.induced
  ∀ f ∈ inst.toFlows O, boundaryLin1 O f = 0

/-- Gradient-freeness is independent of the choice of edge orientation `O`. -/
theorem DCSInstance.isGradientFree_iff_of_orientation (inst : DCSInstance)
    (O : EdgeOrientation inst.graph.induced) :
    inst.IsGradientFree ↔ ∀ f ∈ inst.toFlows O, boundaryLin1 O f = 0 := by
  let O₀ := EdgeOrientation.arbitrary inst.graph.induced
  change (∀ f ∈ inst.toFlows O₀, boundaryLin1 O₀ f = 0) ↔ _
  rw [inst.toFlows_reorient O₀ O]
  constructor
  · intro h f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    rw [CellComplex2.boundaryLin1_reorient O₀ O g]
    exact h g hg
  · intro h g hg
    have := h (reorientFlow O₀ O g) (List.mem_map_of_mem hg)
    rwa [CellComplex2.boundaryLin1_reorient O₀ O g] at this

/-- **Gradient-free Decision Cell Selection language** (`main.tex:224, 251-254`). -/
def DCSGradientFreeLanguage : Set DCSInstance :=
  {inst | inst.IsGradientFree ∧ inst ∈ DCSLanguage}

/-- Characterization of membership in `DCSGradientFreeLanguage`. -/
theorem mem_DCSGradientFreeLanguage_iff (inst : DCSInstance) :
    inst ∈ DCSGradientFreeLanguage ↔ inst.IsGradientFree ∧ inst ∈ DCSLanguage := by rfl

end DecisionProblem

section NonVacuityWitnesses

/-- Concrete triangle graph `K₃` with vertices `[0, 1, 2]` and oriented cycle edges
`[(0, 1), (1, 2), (2, 0)]`. -/
def triangleGraph : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩

private theorem triangle_adj_01 :
    triangleGraph.induced.Adj ⟨0, by simp [triangleGraph]⟩ ⟨1, by simp [triangleGraph]⟩ := by
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  exact ⟨by decide, Or.inl (by simp [triangleGraph])⟩

private theorem triangle_adj_12 :
    triangleGraph.induced.Adj ⟨1, by simp [triangleGraph]⟩ ⟨2, by simp [triangleGraph]⟩ := by
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  exact ⟨by decide, Or.inl (by simp [triangleGraph])⟩

private theorem triangle_adj_20 :
    triangleGraph.induced.Adj ⟨2, by simp [triangleGraph]⟩ ⟨0, by simp [triangleGraph]⟩ := by
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  exact ⟨by decide, Or.inl (by simp [triangleGraph])⟩

private def triangleCycle : OrientedSimpleCycle triangleGraph.induced where
  verts :=
    [⟨0, by simp [triangleGraph]⟩, ⟨1, by simp [triangleGraph]⟩, ⟨2, by simp [triangleGraph]⟩]
  length_ge_three := by decide
  nodup := by decide
  adj_cycle i := by
    fin_cases i
    · exact triangle_adj_01
    · exact triangle_adj_12
    · exact triangle_adj_20

private theorem triangle_flow_eq_boundaryVec (O : EdgeOrientation triangleGraph.induced) :
    orientedFlowOfList triangleGraph O [1, 1, 1] = triangleCycle.boundaryVec O := by
  classical
  ext e
  have hfst_eq : ∀ i : Fin 3, (triangleCycle.stepDart i).fst.val = triangleGraph.edges[i].1 := by
    intro i
    have h1 := congrArg Subtype.val (triangleCycle.stepDart_fst i)
    rw [h1]
    fin_cases i <;> rfl
  have hsnd_eq : ∀ i : Fin 3, (triangleCycle.stepDart i).snd.val = triangleGraph.edges[i].2 := by
    intro i
    have h2 := congrArg Subtype.val (triangleCycle.stepDart_snd i)
    rw [h2]
    fin_cases i <;> rfl
  have hmem : ∃ i : Fin 3, triangleCycle.stepEdge i = e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, Cslib.Complexity.Graph.induced_adj,
        Cslib.Complexity.Graph.toSimpleGraph_adj] at hs
      rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
      simp only [triangleGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv hs
      have hstep_edge : ∀ (i : Fin 3) (a b : {v // v ∈ triangleGraph.vertices}),
          (triangleCycle.stepDart i).fst.val = a.val →
          (triangleCycle.stepDart i).snd.val = b.val →
          (triangleCycle.stepEdge i).1 = s(a, b) := by
        intro i a b ha hb
        change s((triangleCycle.stepDart i).fst, (triangleCycle.stepDart i).snd) = s(a, b)
        rw [Subtype.ext ha, Subtype.ext hb]
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl hs.1
      · exact ⟨0, Subtype.ext (hstep_edge 0 _ _ (hfst_eq 0) (hsnd_eq 0))⟩
      · exact ⟨2, Subtype.ext
          ((hstep_edge 2 _ _ (hfst_eq 2) (hsnd_eq 2)).trans Sym2.eq_swap)⟩
      · exact ⟨0, Subtype.ext
          ((hstep_edge 0 _ _ (hfst_eq 0) (hsnd_eq 0)).trans Sym2.eq_swap)⟩
      · exact absurd rfl hs.1
      · exact ⟨1, Subtype.ext (hstep_edge 1 _ _ (hfst_eq 1) (hsnd_eq 1))⟩
      · exact ⟨2, Subtype.ext (hstep_edge 2 _ _ (hfst_eq 2) (hsnd_eq 2))⟩
      · exact ⟨1, Subtype.ext
          ((hstep_edge 1 _ _ (hfst_eq 1) (hsnd_eq 1)).trans Sym2.eq_swap)⟩
      · exact absurd rfl hs.1
  obtain ⟨i₀, hi₀⟩ := hmem
  have hiff1 : ∀ i : Fin 3,
      triangleGraph.edges[i] = ((O.dart e).fst.val, (O.dart e).snd.val) ↔
        triangleCycle.stepDart i = O.dart e := fun i ↦ by
    constructor
    · intro h
      apply SimpleGraph.Dart.ext
      apply Prod.ext <;> apply Subtype.ext
      · rw [hfst_eq]; exact congrArg Prod.fst h
      · rw [hsnd_eq]; exact congrArg Prod.snd h
    · intro h
      apply Prod.ext
      · rw [← hfst_eq, h]
      · rw [← hsnd_eq, h]
  have hiff2 : ∀ i : Fin 3,
      triangleGraph.edges[i] = ((O.dart e).snd.val, (O.dart e).fst.val) ↔
        triangleCycle.stepDart i = (O.dart e).symm := fun i ↦ by
    constructor
    · intro h
      apply SimpleGraph.Dart.ext
      apply Prod.ext <;> apply Subtype.ext
      · rw [hfst_eq]; exact congrArg Prod.fst h
      · rw [hsnd_eq]; exact congrArg Prod.snd h
    · intro h
      apply Prod.ext
      · rw [← hfst_eq, h]; rfl
      · rw [← hsnd_eq, h]; rfl
  have hval : ∀ i : Fin 3, (([1, 1, 1] : List ℚ).getD i.val 0 : ℝ) = 1 := by
    intro i; fin_cases i <;> norm_num [List.getD]
  have hlhs : orientedFlowOfList triangleGraph O [1, 1, 1] e =
      ∑ i : Fin 3,
        if triangleCycle.stepDart i = O.dart e then (1 : ℝ)
        else if triangleCycle.stepDart i = (O.dart e).symm then (-1 : ℝ)
        else 0 := by
    change (∑ i : Fin 3,
      if triangleGraph.edges[i] = ((O.dart e).fst.val, (O.dart e).snd.val) then
        (([1, 1, 1] : List ℚ).getD i.val 0 : ℝ)
      else if triangleGraph.edges[i] = ((O.dart e).snd.val, (O.dart e).fst.val) then
        -(([1, 1, 1] : List ℚ).getD i.val 0 : ℝ)
      else 0) = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hiff1 i, hiff2 i, hval i]
  rw [hlhs]
  have hsum_single : ∀ x : ℝ, (∑ i : Fin 3,
      if triangleCycle.stepDart i = O.dart e then (1 : ℝ)
      else if triangleCycle.stepDart i = (O.dart e).symm then (-1 : ℝ)
      else 0) =
      (if triangleCycle.stepDart i₀ = O.dart e then (1 : ℝ)
      else if triangleCycle.stepDart i₀ = (O.dart e).symm then (-1 : ℝ)
      else 0) := by
    intro _
    rw [Finset.sum_eq_single i₀]
    · intro j _ hj
      have hne_e : triangleCycle.stepEdge j ≠ triangleCycle.stepEdge i₀ :=
        fun h ↦ hj (triangleCycle.stepEdge_injective h)
      have hne1 : triangleCycle.stepDart j ≠ O.dart e := by
        intro hd
        apply hne_e
        apply Subtype.ext
        change (triangleCycle.stepDart j).edge = (triangleCycle.stepDart i₀).edge
        rw [hd, O.dart_edge e, ← hi₀]
        rfl
      have hne2 : triangleCycle.stepDart j ≠ (O.dart e).symm := by
        intro hd
        apply hne_e
        apply Subtype.ext
        change (triangleCycle.stepDart j).edge = (triangleCycle.stepDart i₀).edge
        rw [hd, SimpleGraph.Dart.edge_symm, O.dart_edge e, ← hi₀]
        rfl
      simp [hne1, hne2]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [hsum_single 0]
  have hedge : (triangleCycle.stepDart i₀).edge = e.1 := congrArg Subtype.val hi₀
  rcases O.eq_or_eq_symm (triangleCycle.stepDart i₀) e hedge with hd | hd
  · rw [triangleCycle.boundaryVec_apply_of_stepDart_eq O hd]
    simp [hd]
  · have hne : (O.dart e).symm ≠ O.dart e := (dart_ne_symm (O.dart e)).symm
    rw [triangleCycle.boundaryVec_apply_of_stepDart_symm O hd]
    simp [hd, hne]

/-- **Non-vacuity witness (YES instance)**: a triangle `K₃` with unit cyclic flow belongs to both
`DCSGradientFreeLanguage` and `DCSLanguage` when `n = 1` and `ε = 1/2`. -/
theorem dcsGradientFreeLanguage_nonempty :
    (⟨triangleGraph, [[1, 1, 1]], 1, 1 / 2⟩ : DCSInstance) ∈ DCSGradientFreeLanguage := by
  let O := EdgeOrientation.arbitrary triangleGraph.induced
  refine ⟨?_, ?_⟩
  · rw [DCSInstance.isGradientFree_iff_of_orientation _ O]
    intro f hf
    simp only [DCSInstance.toFlows, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    subst hf
    rw [triangle_flow_eq_boundaryVec O]
    ext v
    have hv := congrFun (CellComplex2.boundaryMatrix1_mulVec_boundaryVec O triangleCycle) v
    rw [boundaryLin1_apply]
    simpa [Matrix.mulVec, dotProduct] using hv
  · rw [mem_DCSLanguage_iff_of_orientation _ O]
    let C : CellComplex2 triangleGraph.induced O := ⟨[triangleCycle], by simp⟩
    refine ⟨C, le_refl 1, ?_⟩
    have hloss : cellComplexLoss C
        ((DCSInstance.mk triangleGraph [[1, 1, 1]] 1 (1 / 2)).toFlows O) = 0 := by
      simp only [DCSInstance.toFlows, List.map_cons, List.map_nil, cellComplexLoss_singleton]
      rw [triangle_flow_eq_boundaryVec O]
      have hsq : ‖C.harmProj (triangleCycle.boundaryVec O)‖ ^ 2 ≤ 0 := by
        let ξ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
        have hle := C.norm_harmProj_sq_le (triangleCycle.boundaryVec O) ξ
        have heq : C.boundaryLin2 ξ = triangleCycle.boundaryVec O := by
          ext e
          rw [C.boundaryLin2_apply]
          simp [C, ξ]
        rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at hle
        exact hle
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    rw [hloss]
    norm_num

/-- **Non-vacuity witness (NO instance)**: the same triangle `K₃` with unit cyclic flow does NOT
belong to `DCSLanguage` when `n = 0` and `ε = 1/2`. -/
theorem dcsLanguage_compl_nonempty :
    (⟨triangleGraph, [[1, 1, 1]], 0, 1 / 2⟩ : DCSInstance) ∉ DCSLanguage := by
  let O := EdgeOrientation.arbitrary triangleGraph.induced
  rw [mem_DCSLanguage_iff_of_orientation _ O]
  rintro ⟨C, hlen, hloss⟩
  have hnil : C.cells = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  have hC : C = CellComplex2.skeleton triangleGraph.induced O := by
    ext
    rw [hnil, CellComplex2.skeleton_cells]
  subst hC
  have hloss' : ‖(CellComplex2.skeleton triangleGraph.induced O).harmProj
      (orientedFlowOfList triangleGraph O [1, 1, 1])‖ < ((1 / 2 : ℚ) : ℝ) := by
    simpa only [DCSInstance.toFlows, List.map_cons, List.map_nil,
      cellComplexLoss_singleton] using hloss
  rw [triangle_flow_eq_boundaryVec O] at hloss'
  have hgf : boundaryLin1 O (triangleCycle.boundaryVec O) = 0 := by
    ext v
    have hv := congrFun (CellComplex2.boundaryMatrix1_mulVec_boundaryVec O triangleCycle) v
    rw [boundaryLin1_apply]
    simpa [Matrix.mulVec, dotProduct] using hv
  rw [CellComplex2.harmProj_skeleton_of_gradFree O hgf] at hloss'
  have hnorm_ge : 1 ≤ ‖triangleCycle.boundaryVec O‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hmem : triangleCycle.stepEdge ⟨0, by decide⟩ ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.single_le_sum
      (f := fun e : triangleGraph.induced.edgeSet ↦ ‖triangleCycle.boundaryVec O e‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hmem
    refine le_trans ?_ hle
    rcases O.eq_or_eq_symm (triangleCycle.stepDart ⟨0, by decide⟩)
        (triangleCycle.stepEdge ⟨0, by decide⟩) rfl with hd | hd
    · rw [triangleCycle.boundaryVec_apply_of_stepDart_eq O hd]; norm_num
    · rw [triangleCycle.boundaryVec_apply_of_stepDart_symm O hd]; norm_num
  have hlt_sq : ‖triangleCycle.boundaryVec O‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    have h1 : ‖triangleCycle.boundaryVec O‖ < (1 / 2 : ℝ) := by simpa using hloss'
    nlinarith [norm_nonneg (triangleCycle.boundaryVec O)]
  linarith

end NonVacuityWitnesses

end Papers.arxiv_2309_01632
