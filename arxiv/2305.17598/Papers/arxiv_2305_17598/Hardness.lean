module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Crane, Brian Lavallee, Blair D.
   Sullivan, Nate Veldt, "Overlapping and Robust Edge-Colored Clustering in Hypergraphs",
   arXiv:2305.17598, https://arxiv.org/abs/2305.17598. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17598.Defs
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_2305_17598.PartialVertexCover
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Data.Sym.Sym2
import Papers.arxiv_2305_17598.SetCoverW2Hard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card

/-!
# Parameterized hardness of Local, Global, and Robust ECC (Section 5.1)

This module formalizes the three parameterized hardness theorems of Section 5.1 of
Crane–Lavallee–Sullivan–Veldt (`arXiv:2305.17598`), unconditionally under standard Lean axioms:

* **Theorem 5.1 (`thm:loecc-w2`)**: Local ECC is `W[2]`-hard (and hence `W[1]`-hard) with respect
  to the mistake bound `t`, by a polynomial-time fpt-reduction from `Cslib.Complexity.SetCover`
  (proved `W[2]`-hard in `Papers.arxiv_2305_17598.SetCoverW2Hard`).
* **Theorem 5.2 (`thm:goecc-w1`)**: Global ECC is `W[1]`-hard with respect to `t`, by a
  polynomial-time fpt-reduction from `PartialVertexCover` (proved `W[1]`-hard in
  `Papers.arxiv_2305_17598.PartialVertexCover`).
* **Theorem 5.3 (`thm:recc-w1`)**: Robust ECC is `W[1]`-hard with respect to `t`, by the same
  reduction from `PartialVertexCover`.

## Main definitions

* `Papers.arxiv_2305_17598.setCoverToLocalECC`: the reduction of Theorem 5.1.
* `Papers.arxiv_2305_17598.pvcToECC`: the shared reduction of Theorems 5.2 and 5.3.

## Main results

* `Papers.arxiv_2305_17598.LocalECC_w2Hard`, `Papers.arxiv_2305_17598.LocalECC_w1Hard`
  (Theorem 5.1).
* `Papers.arxiv_2305_17598.GlobalECC_w1Hard` (Theorem 5.2).
* `Papers.arxiv_2305_17598.RobustECC_w1Hard` (Theorem 5.3).
-/

public section

namespace Papers.arxiv_2305_17598

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Trivial YES/NO gadgets for `LocalECC`, `GlobalECC`, and `RobustECC` -/

/-- Trivial empty YES-instance `(∅, 0, b)` for ECC variants. -/
private def eccTrivialYes (b : ℕ) : ECCInstance :=
  ⟨⟨[], []⟩, 0, b⟩

/-- Trivial single-vertex two-color NO-instance with budget `b` (`0` for Global/Robust, `1` for
Local) and `t = 0`. -/
private def eccTrivialNo (b : ℕ) : ECCInstance :=
  ⟨⟨[0], [([0], 0), ([0], 1)]⟩, 0, b⟩

private theorem eccTrivialYes_mem_LocalECC (b : ℕ) : eccTrivialYes b ∈ LocalECC := by
  rw [mem_LocalECC_iff, EdgeColoredHypergraph.hasLocalSolution_iff_exists_deleteEdges]
  refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
  rw [EdgeColoredHypergraph.canSatisfyLocal_iff]
  intro v hv
  rw [EdgeColoredHypergraph.deleteEdges_verts,
    EncodedHypergraph.toEdgeColoredHypergraph_verts] at hv
  simp [eccTrivialYes] at hv

private theorem eccTrivialNo_chromaticDegree_ge_two (b : ℕ) :
    2 ≤ ((eccTrivialNo b).graph.toEdgeColoredHypergraph.deleteEdges ∅).chromaticDegree 0 := by
  have h01 : ({0, 1} : Finset ℕ) ⊆
      ((eccTrivialNo b).graph.toEdgeColoredHypergraph.deleteEdges ∅).incColors 0 := by
    intro c hc
    rw [EdgeColoredHypergraph.mem_incColors_iff]
    rcases Finset.mem_insert.1 hc with rfl | hc'
    · refine ⟨⟨0, by simp [eccTrivialNo]⟩,
        (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).2
          ⟨by rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.mem_univ _,
            by simp⟩, ?_, ?_⟩
      · rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _
          ((EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).2
            ⟨by rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.mem_univ _,
              by simp⟩), EncodedHypergraph.mem_toEdgeColoredHypergraph_inc]
        simp [eccTrivialNo]
      · rw [EdgeColoredHypergraph.deleteEdges_color,
          EncodedHypergraph.toEdgeColoredHypergraph_color]
        rfl
    · rw [Finset.mem_singleton.1 hc']
      refine ⟨⟨1, by simp [eccTrivialNo]⟩,
        (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).2
          ⟨by rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.mem_univ _,
            by simp⟩, ?_, ?_⟩
      · rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _
          ((EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).2
            ⟨by rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.mem_univ _,
              by simp⟩), EncodedHypergraph.mem_toEdgeColoredHypergraph_inc]
        simp [eccTrivialNo]
      · rw [EdgeColoredHypergraph.deleteEdges_color,
          EncodedHypergraph.toEdgeColoredHypergraph_color]
        rfl
  rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
  exact (show (2 : ℕ) = ({0, 1} : Finset ℕ).card by decide).trans_le (Finset.card_le_card h01)

private theorem eccTrivialNo_not_mem_LocalECC : eccTrivialNo 1 ∉ LocalECC := by
  rw [mem_LocalECC_iff, EdgeColoredHypergraph.hasLocalSolution_iff_exists_deleteEdges]
  rintro ⟨X, -, hX0, hsat⟩
  have hXe : X = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hX0)
  subst hXe
  rw [EdgeColoredHypergraph.canSatisfyLocal_iff] at hsat
  have h0v : (0 : ℕ) ∈ ((eccTrivialNo 1).graph.toEdgeColoredHypergraph.deleteEdges ∅).verts := by
    rw [EdgeColoredHypergraph.deleteEdges_verts, EncodedHypergraph.toEdgeColoredHypergraph_verts]
    simp [eccTrivialNo]
  have hdeg :
      ((eccTrivialNo 1).graph.toEdgeColoredHypergraph.deleteEdges ∅).chromaticDegree 0 ≤ 1 :=
    hsat 0 h0v
  have hcard := eccTrivialNo_chromaticDegree_ge_two 1
  omega

private theorem eccTrivialNo_not_mem_GlobalECC : eccTrivialNo 0 ∉ GlobalECC := by
  rw [mem_GlobalECC_iff, EdgeColoredHypergraph.hasGlobalSolution_iff_exists_deleteEdges]
  rintro ⟨X, -, hX0, hsat⟩
  have hXe : X = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hX0)
  subst hXe
  rw [EdgeColoredHypergraph.canSatisfyGlobal_iff _ _
    (by
      rw [EdgeColoredHypergraph.deleteEdges_colors]
      exact (eccTrivialNo 0).graph.colors_nonempty)] at hsat
  have hcard := eccTrivialNo_chromaticDegree_ge_two 0
  have h0v : (0 : ℕ) ∈ ((eccTrivialNo 0).graph.toEdgeColoredHypergraph.deleteEdges ∅).verts := by
    rw [EdgeColoredHypergraph.deleteEdges_verts, EncodedHypergraph.toEdgeColoredHypergraph_verts]
    simp [eccTrivialNo]
  have hle := Finset.single_le_sum
    (f := fun v ↦ ((eccTrivialNo 0).graph.toEdgeColoredHypergraph.deleteEdges ∅).chromaticDegree v
      - 1) (fun _ _ ↦ Nat.zero_le _) h0v
  have hb0 : (eccTrivialNo 0).b = 0 := rfl
  omega

private theorem eccTrivialNo_not_mem_RobustECC : eccTrivialNo 0 ∉ RobustECC := by
  rw [mem_RobustECC_iff, EdgeColoredHypergraph.hasRobustSolution_iff_exists_deleteEdges]
  rintro ⟨X, -, hX0, hsat⟩
  have hXe : X = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hX0)
  subst hXe
  rw [EdgeColoredHypergraph.canSatisfyRobust_iff _ _
    (by
      rw [EdgeColoredHypergraph.deleteEdges_colors]
      exact (eccTrivialNo 0).graph.colors_nonempty)] at hsat
  have hcard := eccTrivialNo_chromaticDegree_ge_two 0
  have h0v : (0 : ℕ) ∈ ((eccTrivialNo 0).graph.toEdgeColoredHypergraph.deleteEdges ∅).verts := by
    rw [EdgeColoredHypergraph.deleteEdges_verts, EncodedHypergraph.toEdgeColoredHypergraph_verts]
    simp [eccTrivialNo]
  have hmem : (0 : ℕ) ∈ @Finset.filter ℕ
      (fun v ↦ 2 ≤ ((eccTrivialNo 0).graph.toEdgeColoredHypergraph.deleteEdges ∅).chromaticDegree v)
      (Classical.decPred _)
      ((eccTrivialNo 0).graph.toEdgeColoredHypergraph.deleteEdges ∅).verts :=
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨h0v, hcard⟩
  have hpos : 0 < (@Finset.filter ℕ
      (fun v ↦ 2 ≤ ((eccTrivialNo 0).graph.toEdgeColoredHypergraph.deleteEdges ∅).chromaticDegree v)
      (Classical.decPred _)
      ((eccTrivialNo 0).graph.toEdgeColoredHypergraph.deleteEdges ∅).verts).card :=
    Finset.card_pos.2 ⟨0, hmem⟩
  have hb0 : (eccTrivialNo 0).b = 0 := rfl
  omega

/-! ### Theorem 5.1 (`thm:loecc-w2`): `LocalECC` is `W[2]`-hard w.r.t. `t` -/

section Theorem51

/-- Deduplicated ground elements of a `SetSystem`. -/
private def distinctGround (S : SetSystem) : List ℕ :=
  selectDistinct S.ground (List.replicate S.ground.length true)

private theorem mem_distinctGround {S : SetSystem} {x : ℕ} :
    x ∈ distinctGround S ↔ x ∈ S.ground :=
  mem_selectDistinct_replicate

/-- The hypergraph built from a coverable `SetSystem` with `m ≥ 2` sets in Theorem 5.1:
nodes `2 * j` represent ground elements `U[j]`, nodes `2 * i + 1` represent sets `S_i`,
main hyperedges `e_i` have color `i`, and companion pair hyperedges `{2 * j, 2 * i + 1}` for
`U[j] ∉ S_i` also have color `i`. -/
private def setCoverHypergraph (S : SetSystem) : EncodedHypergraph :=
  let U := distinctGround S
  let m := S.sets.length
  let verts := (List.range U.length).map (fun j ↦ 2 * j) ++
    (List.range m).map (fun i ↦ 2 * i + 1)
  let mainEdges := S.sets.zipIdx.map fun p ↦
    ((2 * p.2 + 1) :: ((U.zipIdx.filter fun q ↦ decide (q.1 ∈ p.1)).map fun q ↦ 2 * q.2), p.2)
  let compEdges := S.sets.zipIdx.flatMap fun p ↦
    (U.zipIdx.filter fun q ↦ !decide (q.1 ∈ p.1)).map fun q ↦ ([2 * q.2, 2 * p.2 + 1], p.2)
  { vertices := verts, edges := mainEdges ++ compEdges }

/-- The polynomial-time fpt-reduction from `SetCover` to `LocalECC` (Theorem 5.1, `thm:loecc-w2`),
handling degenerate cases (`U = ∅`, uncoverable systems, `m = 1`) cleanly before invoking the
paper's `b = m - 1` gadget. -/
def setCoverToLocalECC (p : SetSystem × ℕ) : ECCInstance :=
  let S := p.1
  let t := p.2
  let U := distinctGround S
  let m := S.sets.length
  if decide (U.length = 0) then eccTrivialYes 1
  else if !S.coverableBool then eccTrivialNo 1
  else if decide (m = 1) then
    if decide (t = 0) then eccTrivialNo 1 else eccTrivialYes 1
  else ⟨setCoverHypergraph S, t, m - 1⟩

private theorem setCoverToLocalECC_t_le (p : SetSystem × ℕ) :
    (setCoverToLocalECC p).t ≤ p.2 := by
  unfold setCoverToLocalECC
  dsimp only
  split_ifs <;> simp [eccTrivialYes, eccTrivialNo]

private theorem computableInPolyTime_setCoverToLocalECC :
    ComputableInPolyTime setCoverToLocalECC encSetCover encECCInstance := by
  have hS : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1) encSetCover encSetSystem := by
    fun_prop
  have ht : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.2) encSetCover encNat := by fun_prop
  have hU : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ distinctGround p.1) encSetCover
      (encList encNat) := by
    unfold distinctGround; fun_prop
  have hm : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.sets.length) encSetCover
      encUnary := by fun_prop
  have hH : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ setCoverHypergraph p.1) encSetCover
      encEncodedHypergraph := by
    unfold setCoverHypergraph
    refine computableInPolyTime_encodedHypergraph_mk ?_ ?_
    · refine ComputableInPolyTime.listAppend' ?_ ?_
      · refine ComputableInPolyTime.mapWithInput
          (ComputableInPolyTime.range.comp (by fun_prop)) ?_
        have hj : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ ↦ q.2)
            (encPair encSetCover encUnary) encNat :=
          ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
        polytime
      · refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm) ?_
        have hi : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ ↦ q.2)
            (encPair encSetCover encUnary) encNat :=
          ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
        polytime
    · refine ComputableInPolyTime.listAppend' ?_ ?_
      · refine ComputableInPolyTime.mapWithInput
          ((ComputableInPolyTime.zipIdx _).comp (by fun_prop)) ?_
        have hhd : ComputableInPolyTime
            (fun q : (SetSystem × ℕ) × (List ℕ × ℕ) ↦ 2 * q.2.2 + 1)
            (encPair encSetCover (encPair (encList encNat) encUnary)) encNat := by
          have hi : ComputableInPolyTime (fun q : (SetSystem × ℕ) × (List ℕ × ℕ) ↦ q.2.2)
              (encPair encSetCover (encPair (encList encNat) encUnary)) encNat :=
            ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
          polytime
        have hflt : ComputableInPolyTime
            (fun q : (SetSystem × ℕ) × (List ℕ × ℕ) ↦
              (distinctGround q.1.1).zipIdx.filter fun r ↦ decide (r.1 ∈ q.2.1))
            (encPair encSetCover (encPair (encList encNat) encUnary))
            (encList (encPair encNat encUnary)) :=
          ComputableInPolyTime.filterWithInput
            ((ComputableInPolyTime.zipIdx _).comp (hU.comp (by fun_prop))) (by polytime)
        have htl : ComputableInPolyTime
            (fun q : (SetSystem × ℕ) × (List ℕ × ℕ) ↦
              ((distinctGround q.1.1).zipIdx.filter fun r ↦ decide (r.1 ∈ q.2.1)).map
                fun r ↦ 2 * r.2)
            (encPair encSetCover (encPair (encList encNat) encUnary)) (encList encNat) := by
          refine ComputableInPolyTime.mapWithInput hflt ?_
          have hj : ComputableInPolyTime
              (fun z : ((SetSystem × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ) ↦ z.2.2)
              (encPair (encPair encSetCover (encPair (encList encNat) encUnary))
                (encPair encNat encUnary)) encNat :=
            ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
          polytime
        have hcol : ComputableInPolyTime (fun q : (SetSystem × ℕ) × (List ℕ × ℕ) ↦ q.2.2)
            (encPair encSetCover (encPair (encList encNat) encUnary)) encNat :=
          ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
        exact (ComputableInPolyTime.cons' hhd htl).prod hcol
      · refine ComputableInPolyTime.flatMapWithInput
          ((ComputableInPolyTime.zipIdx _).comp (by fun_prop)) ?_
        have hflt : ComputableInPolyTime
            (fun q : (SetSystem × ℕ) × (List ℕ × ℕ) ↦
              (distinctGround q.1.1).zipIdx.filter fun r ↦ !decide (r.1 ∈ q.2.1))
            (encPair encSetCover (encPair (encList encNat) encUnary))
            (encList (encPair encNat encUnary)) :=
          ComputableInPolyTime.filterWithInput
            ((ComputableInPolyTime.zipIdx _).comp (hU.comp (by fun_prop))) (by polytime)
        refine ComputableInPolyTime.mapWithInput hflt ?_
        have hj : ComputableInPolyTime
            (fun z : ((SetSystem × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ) ↦ z.2.2)
            (encPair (encPair encSetCover (encPair (encList encNat) encUnary))
              (encPair encNat encUnary)) encNat :=
          ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
        have hi : ComputableInPolyTime
            (fun z : ((SetSystem × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ) ↦ z.1.2.2)
            (encPair (encPair encSetCover (encPair (encList encNat) encUnary))
              (encPair encNat encUnary)) encNat :=
          ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
        polytime
  unfold setCoverToLocalECC
  refine ComputableInPolyTime.ite' (by polytime) (.const (eccTrivialYes 1)) ?_
  refine ComputableInPolyTime.ite' (by polytime) (.const (eccTrivialNo 1)) ?_
  refine ComputableInPolyTime.ite' (by polytime)
    (ComputableInPolyTime.ite' (by polytime) (.const (eccTrivialNo 1))
      (.const (eccTrivialYes 1))) ?_
  exact computableInPolyTime_eccInstance_mk hH ht
    (ComputableInPolyTime.unary_to_binary.comp (by polytime))

private theorem mem_zipIdx_iff' {α : Type*} {l : List α} {a : α} {idx : ℕ} :
    (a, idx) ∈ l.zipIdx ↔ ∃ h : idx < l.length, l[idx]'h = a := by
  constructor
  · intro hm
    rw [List.mem_iff_getElem] at hm
    obtain ⟨i, hi, heq⟩ := hm
    simp only [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at heq
    exact ⟨heq.2 ▸ hi, heq.2 ▸ heq.1⟩
  · rintro ⟨h, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨idx, by simpa using h, by simp⟩

/-- Correctness of `setCoverToLocalECC` (Theorem 5.1). -/
private theorem setCoverToLocalECC_mem_iff (p : SetSystem × ℕ) :
    p ∈ SetCover ↔ setCoverToLocalECC p ∈ LocalECC := by
  rcases p with ⟨S, t⟩
  set U := distinctGround S
  set m := S.sets.length
  unfold setCoverToLocalECC
  dsimp only
  by_cases hU0 : U.length = 0
  · simp only [show (distinctGround S).length = U.length from rfl, decide_eq_true hU0, ↓reduceIte]
    have hge : S.ground = [] := by
      cases h : S.ground with
      | nil => rfl
      | cons a rest =>
        have hmem : a ∈ U := mem_distinctGround.2 (by simp [h])
        have hpos : 0 < U.length := List.length_pos_of_mem hmem
        omega
    refine ⟨fun _ ↦ eccTrivialYes_mem_LocalECC 1, fun _ ↦ ?_⟩
    rw [mem_SetCover_iff]
    exact ⟨∅, fun u hu ↦ by simp [hge] at hu, by simp⟩
  · simp only [show (distinctGround S).length = U.length from rfl, decide_eq_false hU0,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hcov : S.coverableBool = true
    · simp only [hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hCoverable : S.Coverable := (S.coverableBool_eq_true_iff).1 hcov
      have hU_ne : ∃ x, x ∈ S.ground := by
        cases h : U with
        | nil => simp [h] at hU0
        | cons a _ =>
          exact ⟨a, mem_distinctGround.1 (show a ∈ distinctGround S by change a ∈ U; rw [h]; simp)⟩
      have hm_pos : 0 < m := by
        obtain ⟨x, hx⟩ := hU_ne
        obtain ⟨C, hC⟩ := hCoverable
        obtain ⟨i, -, -⟩ := hC x hx
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      by_cases hm1 : m = 1
      · simp only [show S.sets.length = m from rfl, decide_eq_true hm1, ↓reduceIte]
        by_cases ht0 : t = 0
        · simp only [decide_eq_true ht0, ↓reduceIte]
          refine ⟨fun h ↦ ?_, fun h ↦ (eccTrivialNo_not_mem_LocalECC h).elim⟩
          rw [mem_SetCover_iff] at h
          obtain ⟨C, hC, hCt⟩ := h
          have hCe : C = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (ht0 ▸ hCt))
          obtain ⟨x, hx⟩ := hU_ne
          obtain ⟨i, hi, -⟩ := hC x hx
          simp [hCe] at hi
        · simp only [decide_eq_false ht0, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun _ ↦ eccTrivialYes_mem_LocalECC 1, fun _ ↦ ?_⟩
          rw [mem_SetCover_iff]
          obtain ⟨C, hC⟩ := hCoverable
          refine ⟨C, hC, ?_⟩
          have : C.card ≤ Fintype.card (Fin S.sets.length) := Finset.card_le_univ C
          rw [Fintype.card_fin] at this
          omega
      · -- Main case: `U ≠ []`, `S.Coverable`, `2 ≤ m`.
        simp only [show S.sets.length = m from rfl, decide_eq_false hm1, Bool.false_eq_true,
          ↓reduceIte]
        have hm2 : 2 ≤ m := by omega
        set Hraw := setCoverHypergraph S
        set H := Hraw.toEdgeColoredHypergraph
        set mainE := S.sets.zipIdx.map fun p ↦
          ((2 * p.2 + 1) :: ((U.zipIdx.filter fun q ↦ decide (q.1 ∈ p.1)).map fun q ↦ 2 * q.2), p.2)
        set compE := S.sets.zipIdx.flatMap fun p ↦
          (U.zipIdx.filter fun q ↦ !decide (q.1 ∈ p.1)).map fun q ↦ ([2 * q.2, 2 * p.2 + 1], p.2)
        have hmain_len : mainE.length = m := by simp [mainE, m]
        have hHedges : Hraw.edges = mainE ++ compE := rfl
        have hHverts : ∀ v, v ∈ Hraw.vertices ↔
            (∃ j < U.length, v = 2 * j) ∨ (∃ i < m, v = 2 * i + 1) := by
          intro v
          simp only [Hraw, setCoverHypergraph, List.mem_append, List.mem_map, List.mem_range, U, m]
          exact ⟨fun h ↦ h.imp (fun ⟨j, hj, eq⟩ ↦ ⟨j, hj, eq.symm⟩)
              (fun ⟨i, hi, eq⟩ ↦ ⟨i, hi, eq.symm⟩),
            fun h ↦ h.imp (fun ⟨j, hj, eq⟩ ↦ ⟨j, hj, eq.symm⟩)
              (fun ⟨i, hi, eq⟩ ↦ ⟨i, hi, eq.symm⟩)⟩
        have hmain_get : ∀ i (hi : i < m),
            Hraw.edges[i]'(by rw [hHedges, List.length_append, hmain_len]; omega) =
              ((2 * i + 1) :: ((U.zipIdx.filter fun q ↦ decide (q.1 ∈ S.sets[i]'hi)).map
                fun q ↦ 2 * q.2), i) := by
          intro i hi
          have hi' : i < mainE.length := by omega
          simp only [hHedges, List.getElem_append_left hi', mainE, List.getElem_map,
            List.getElem_zipIdx, zero_add]
        have hcomp_mem : ∀ e : List ℕ × ℕ, e ∈ compE ↔
            ∃ (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < U.length),
              U[j]'hj ∉ S.sets[i]'hi ∧ e = ([2 * j, 2 * i + 1], i) := by
          intro e
          simp only [compE, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.not_eq_true',
            decide_eq_false_iff_not]
          constructor
          · rintro ⟨⟨A, i⟩, hAi, ⟨x, j⟩, ⟨hxj, hxnot⟩, rfl⟩
            obtain ⟨hi, rfl⟩ := mem_zipIdx_iff'.1 hAi
            obtain ⟨hj, rfl⟩ := mem_zipIdx_iff'.1 hxj
            exact ⟨i, hi, j, hj, hxnot, rfl⟩
          · rintro ⟨i, hi, j, hj, hxnot, rfl⟩
            exact ⟨(S.sets[i]'hi, i), mem_zipIdx_iff'.2 ⟨hi, rfl⟩,
              (U[j]'hj, j), ⟨mem_zipIdx_iff'.2 ⟨hj, rfl⟩, hxnot⟩, rfl⟩
        -- Every edge with index `≥ m` belongs to `compE`.
        have hedge_comp_of_ge : ∀ (e : Fin Hraw.edges.length), m ≤ e.1 → Hraw.edges[e] ∈ compE := by
          intro e hge
          have hlt : e.1 < mainE.length + compE.length := by
            simpa only [hHedges, List.length_append] using e.isLt
          have heq : Hraw.edges[e] = compE[e.1 - mainE.length]'(by omega) := by
            have := List.getElem_append_right (as := mainE) (bs := compE) (i := e.1)
              (by omega : mainE.length ≤ e.1) (h₂ := by rw [List.length_append]; exact hlt)
            simpa only [Fin.getElem_fin, hHedges] using this
          rw [heq]
          exact List.getElem_mem _
        have hedge_odd' : ∀ (e : Fin Hraw.edges.length) (i : ℕ),
            2 * i + 1 ∈ Hraw.edges[e].1 → Hraw.edges[e].2 = i := by
          intro e i hmem
          by_cases he : e.1 < m
          · rw [Fin.getElem_fin, hmain_get e.1 he] at hmem ⊢
            simp only [List.mem_cons, List.mem_map] at hmem
            rcases hmem with h1 | ⟨q, -, h2⟩ <;> omega
          · obtain ⟨i', _, j', _, _, heq⟩ := (hcomp_mem _).1 (hedge_comp_of_ge e (by omega))
            rw [heq] at hmem ⊢
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h1 | h2 <;> omega
        have hedge_col_lt : ∀ (e : Fin Hraw.edges.length), Hraw.edges[e].2 < m := by
          intro e
          by_cases he : e.1 < m
          · rw [Fin.getElem_fin, hmain_get e.1 he]; exact he
          · obtain ⟨i', hi', _, _, _, heq⟩ := (hcomp_mem _).1 (hedge_comp_of_ge e (by omega))
            rw [heq]; exact hi'
        rw [mem_SetCover_iff, mem_LocalECC_iff,
          EdgeColoredHypergraph.hasLocalSolution_iff_exists_deleteEdges]
        constructor
        · -- Forward: set cover `Y` of size `≤ t` → delete `X = {e_i | i ∈ Y}`.
          rintro ⟨Y, hYcov, hYt⟩
          let emb : Fin m ↪ Fin Hraw.edges.length :=
            ⟨fun i ↦ ⟨i.1, by rw [hHedges, List.length_append, hmain_len]; omega⟩,
              fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩
          have hYsub : Y.map emb ⊆ H.edges := by
            rw [show H.edges = Finset.univ from Hraw.toEdgeColoredHypergraph_edges]
            exact Finset.subset_univ _
          refine ⟨Y.map emb, hYsub, by rwa [Finset.card_map], ?_⟩
          rw [EdgeColoredHypergraph.canSatisfyLocal_iff]
          intro v hv
          rw [EdgeColoredHypergraph.deleteEdges_verts,
            EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset] at hv
          rcases (hHverts v).1 hv with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
          · -- `v = 2 * j`: covered by some `i ∈ Y`, so color `i` is absent in `H \ X`.
            obtain ⟨i, hiY, hui⟩ := hYcov (U[j]'hj) (mem_distinctGround.1 (List.getElem_mem hj))
            have hsub : (H.deleteEdges (Y.map emb)).incColors (2 * j) ⊆
                (Finset.range m).erase i.1 := by
              intro c hc
              rw [EdgeColoredHypergraph.mem_incColors_iff] at hc
              obtain ⟨e, he_del, hv_inc, rfl⟩ := hc
              obtain ⟨-, he_notX⟩ := (H.mem_deleteEdges_edges_iff _).1 he_del
              rw [H.deleteEdges_inc_of_mem _ he_del,
                EncodedHypergraph.mem_toEdgeColoredHypergraph_inc] at hv_inc
              have hcol_e : (H.deleteEdges (Y.map emb)).color e = Hraw.edges[e].2 := by
                rw [EdgeColoredHypergraph.deleteEdges_color,
                  show H.color e = Hraw.edges[e].2 from Hraw.toEdgeColoredHypergraph_color e]
              refine Finset.mem_erase.2 ⟨?_, Finset.mem_range.2 (hcol_e ▸ hedge_col_lt e)⟩
              intro hcol_eq
              rw [hcol_e] at hcol_eq
              by_cases he : e.1 < m
              · rw [Fin.getElem_fin, hmain_get e.1 he] at hcol_eq
                have he_eq : e = emb i := Fin.ext hcol_eq
                exact he_notX (Finset.mem_map.2 ⟨i, hiY, he_eq.symm⟩)
              · obtain ⟨i', hi', j', hj', hnot, heq⟩ :=
                  (hcomp_mem _).1 (hedge_comp_of_ge e (by omega))
                rw [heq] at hcol_eq hv_inc
                dsimp only at hcol_eq hv_inc
                subst hcol_eq
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_inc
                have hj_eq : j' = j := by rcases hv_inc.1 with h1 | h2 <;> omega
                subst hj_eq
                exact hnot hui
            rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
            calc ((H.deleteEdges (Y.map emb)).incColors (2 * j)).card
                ≤ ((Finset.range m).erase i.1).card := Finset.card_le_card hsub
              _ = m - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_range.2 i.isLt), Finset.card_range]
          · -- `v = 2 * i + 1`: only incident to color `i`, so chromatic degree `≤ 1 ≤ m - 1`.
            have hsub : (H.deleteEdges (Y.map emb)).incColors (2 * i + 1) ⊆ {i} := by
              intro c hc
              rw [EdgeColoredHypergraph.mem_incColors_iff] at hc
              obtain ⟨e, he_del, hv_inc, rfl⟩ := hc
              rw [H.deleteEdges_inc_of_mem _ he_del,
                EncodedHypergraph.mem_toEdgeColoredHypergraph_inc] at hv_inc
              rw [EdgeColoredHypergraph.deleteEdges_color,
                show H.color e = Hraw.edges[e].2 from Hraw.toEdgeColoredHypergraph_color e]
              exact Finset.mem_singleton.2 (hedge_odd' e i hv_inc.1)
            rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
            exact (Finset.card_le_card hsub).trans (by simp; omega)
        · -- Backward: `X` of size `≤ t` making `H \ X` locally `(m - 1)`-satisfiable → set cover.
          rintro ⟨X, -, hXt, hsat⟩
          rw [EdgeColoredHypergraph.canSatisfyLocal_iff] at hsat
          have hpick_elem : ∀ j (hj : j < U.length), ∃ i : Fin m, U[j]'hj ∈ S.sets[i] := by
            intro j hj
            obtain ⟨C, hC⟩ := hCoverable
            obtain ⟨i, -, hui⟩ := hC (U[j]'hj) (mem_distinctGround.1 (List.getElem_mem hj))
            exact ⟨i, hui⟩
          have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
          choose! coverOf hcoverOf using hpick_elem
          -- Map each edge `e` to a set index in `Fin m`.
          let mapEdge : Fin Hraw.edges.length → Fin m := fun e ↦
            if he : e.1 < m then ⟨e.1, he⟩
            else
              let j := Hraw.edges[e].1.headD 0 / 2
              coverOf j
          classical
          refine ⟨X.image mapEdge, ?_, Finset.card_image_le.trans hXt⟩
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_distinctGround.2 hx)
          -- Show SOME edge `e ∈ X` contains `2 * j`.
          have hex : ∃ e ∈ X, 2 * j ∈ Hraw.edges[e].1 := by
            by_contra! hnone
            have hall : Finset.range m ⊆ (H.deleteEdges X).incColors (2 * j) := by
              intro i hi
              rw [Finset.mem_range] at hi
              rw [EdgeColoredHypergraph.mem_incColors_iff]
              by_cases hmem : U[j]'hj ∈ S.sets[i]'hi
              · let e : Fin Hraw.edges.length :=
                  ⟨i, by rw [hHedges, List.length_append, hmain_len]; omega⟩
                have he_inc : 2 * j ∈ Hraw.edges[e].1 := by
                  rw [Fin.getElem_fin]; dsimp only [e]; rw [hmain_get i hi]
                  refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨(U[j]'hj, j), ?_, rfl⟩)
                  exact List.mem_filter.2 ⟨mem_zipIdx_iff'.2 ⟨hj, rfl⟩, decide_eq_true hmem⟩
                have he_notX : e ∉ X := fun heX ↦ hnone e heX he_inc
                have he_mem : e ∈ H.edges := by
                  rw [show H.edges = Finset.univ from Hraw.toEdgeColoredHypergraph_edges]
                  exact Finset.mem_univ _
                have he_del : e ∈ (H.deleteEdges X).edges :=
                  (H.mem_deleteEdges_edges_iff X).2 ⟨he_mem, he_notX⟩
                refine ⟨e, he_del, ?_, ?_⟩
                · rw [H.deleteEdges_inc_of_mem X he_del,
                    EncodedHypergraph.mem_toEdgeColoredHypergraph_inc]
                  exact ⟨he_inc, (hHverts (2 * j)).2 (Or.inl ⟨j, hj, rfl⟩)⟩
                · rw [EdgeColoredHypergraph.deleteEdges_color,
                    show H.color e = Hraw.edges[e].2 from Hraw.toEdgeColoredHypergraph_color e,
                    Fin.getElem_fin]; dsimp only [e]; rw [hmain_get i hi]
              · have hce : ([2 * j, 2 * i + 1], i) ∈ compE :=
                  (hcomp_mem _).2 ⟨i, hi, j, hj, hmem, rfl⟩
                obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hce
                let e : Fin Hraw.edges.length :=
                  ⟨mainE.length + idx, by rw [hHedges, List.length_append]; omega⟩
                have he_eq : Hraw.edges[e] = ([2 * j, 2 * i + 1], i) := by
                  have hget := List.getElem_append_right (as := mainE) (bs := compE)
                    (i := mainE.length + idx) (Nat.le_add_right _ _)
                    (h₂ := by rw [List.length_append]; omega)
                  simpa only [Fin.getElem_fin, hHedges, e, Nat.add_sub_cancel_left, hidx_eq] using
                    hget
                have he_inc : 2 * j ∈ Hraw.edges[e].1 := by rw [he_eq]; simp
                have he_notX : e ∉ X := fun heX ↦ hnone e heX he_inc
                have he_mem : e ∈ H.edges := by
                  rw [show H.edges = Finset.univ from Hraw.toEdgeColoredHypergraph_edges]
                  exact Finset.mem_univ _
                have he_del : e ∈ (H.deleteEdges X).edges :=
                  (H.mem_deleteEdges_edges_iff X).2 ⟨he_mem, he_notX⟩
                refine ⟨e, he_del, ?_, ?_⟩
                · rw [H.deleteEdges_inc_of_mem X he_del,
                    EncodedHypergraph.mem_toEdgeColoredHypergraph_inc]
                  exact ⟨he_inc, (hHverts (2 * j)).2 (Or.inl ⟨j, hj, rfl⟩)⟩
                · rw [EdgeColoredHypergraph.deleteEdges_color,
                    show H.color e = Hraw.edges[e].2 from Hraw.toEdgeColoredHypergraph_color e,
                    he_eq]
            have hdeg := hsat (2 * j) (by
              rw [EdgeColoredHypergraph.deleteEdges_verts,
                EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset]
              exact (hHverts (2 * j)).2 (Or.inl ⟨j, hj, rfl⟩))
            rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors] at hdeg
            change ((H.deleteEdges X).incColors (2 * j)).card ≤ m - 1 at hdeg
            have hle := Finset.card_le_card hall
            rw [Finset.card_range] at hle
            omega
          obtain ⟨e, heX, he_inc⟩ := hex
          refine ⟨mapEdge e, Finset.mem_image_of_mem mapEdge heX, ?_⟩
          by_cases he : e.1 < m
          · simp only [mapEdge, he, ↓reduceDIte]
            rw [Fin.getElem_fin, hmain_get e.1 he] at he_inc
            simp only [List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq] at he_inc
            rcases he_inc with h1 | ⟨⟨x', j'⟩, ⟨hxj', hxmem⟩, hj_eq⟩
            · omega
            · have hj' : j' = j := by omega
              subst hj'
              obtain ⟨_, hUeq⟩ := mem_zipIdx_iff'.1 hxj'
              exact hUeq.symm ▸ hxmem
          · simp only [mapEdge, he, ↓reduceDIte]
            obtain ⟨i', hi', j', hj', _, heq⟩ := (hcomp_mem _).1 (hedge_comp_of_ge e (by omega))
            rw [heq] at he_inc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he_inc
            have hj' : j' = j := by rcases he_inc with h1 | h2 <;> omega
            subst hj'
            have hhead : Hraw.edges[e].1.headD 0 / 2 = j' := by
              rw [heq]
              simp only [List.headD_cons, Nat.mul_div_right _ (by decide : 0 < 2)]
            exact (congrArg (fun k ↦ (distinctGround S)[j']'hj ∈ S.sets[coverOf k])
              hhead.symm).mp (hcoverOf j' hj')
    · -- Uncoverable SetSystem: both sides are false.
      have hnot_cov : ¬ S.Coverable := fun hc ↦ hcov ((S.coverableBool_eq_true_iff).2 hc)
      have hfalse : S.coverableBool = false := by
        revert hcov; cases S.coverableBool <;> decide
      simp only [hfalse, Bool.not_false, ↓reduceIte]
      refine ⟨fun h ↦ ?_, fun h ↦ (eccTrivialNo_not_mem_LocalECC h).elim⟩
      rw [mem_SetCover_iff] at h
      obtain ⟨C, hC, -⟩ := h
      exact (hnot_cov ⟨C, hC⟩).elim

/-- `SetCover` fpt-reduces to `LocalECC` parameterized by `t` (Theorem 5.1, `thm:loecc-w2`). -/
theorem fptReducible_SetCover_LocalECC :
    FPTReducible encSetCover encECCInstance Prod.snd ECCInstance.t SetCover LocalECC :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_setCoverToLocalECC
    (h := id) setCoverToLocalECC_t_le setCoverToLocalECC_mem_iff

/-- **Theorem 5.1 (`thm:loecc-w2`)**: `LocalECC` is `W[2]`-hard with respect to `t`. -/
theorem LocalECC_w2Hard : WHard 2 encECCInstance ECCInstance.t LocalECC :=
  SetCover_w2Hard.trans fptReducible_SetCover_LocalECC

/-- Corollary of Theorem 5.1: `LocalECC` is also `W[1]`-hard with respect to `t`. -/
theorem LocalECC_w1Hard : WHard 1 encECCInstance ECCInstance.t LocalECC :=
  LocalECC_w2Hard.mono (fun _ _ ↦ W_mono (by decide : 1 ≤ 2))

end Theorem51


/-! ### Theorems 5.2 (`thm:goecc-w1`) and 5.3 (`thm:recc-w1`): `GlobalECC`/`RobustECC` W[1]-hard -/

section Theorems52And53

/-- Canonical deduplicated list of undirected edges `(i, j)` (`i < j`) of `G` indexed by
`G.distinctVertices`. -/
private def canonicalEdgeList (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  (List.range n).flatMap fun i ↦
    ((List.range n).filter fun j ↦
      decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0)).map (i, ·)

/-- The shared polynomial-time fpt-reduction from `PartialVertexCover` to `GlobalECC` and
`RobustECC` (Theorems 5.2 and 5.3, `main.tex:718-748`): each undirected edge `f` becomes a node
`u_f`, each vertex `v` becomes a uniquely colored hyperedge `e_v`, and `b = m - s`. -/
def pvcToECC (x : PartialVertexCoverInstance) : ECCInstance :=
  let G := x.graph
  let E := canonicalEdgeList G
  let m := E.length
  let n := G.distinctVertices.length
  if decide (m < x.s) then eccTrivialNo 0
  else
    let verts := List.range m
    let edges := (List.range n).map fun v ↦
      (((E.zipIdx.filter fun p ↦ decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd), v)
    ⟨⟨verts, edges⟩, x.t, m - x.s⟩

private theorem pvcToECC_t_le (x : PartialVertexCoverInstance) : (pvcToECC x).t ≤ x.t := by
  unfold pvcToECC
  dsimp only
  split_ifs <;> simp [eccTrivialNo]

private theorem computableInPolyTime_canonicalEdgeList :
    ComputableInPolyTime canonicalEdgeList encGraph (encList (encPair encUnary encUnary)) := by
  unfold canonicalEdgeList
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary := by
    fun_prop
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
  have hVi : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1.distinctVertices.getD p.2 0)
      (encPair encGraph encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput (hV.comp (by fun_prop)) (by fun_prop) 0
  have hflt : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        (List.range p.1.distinctVertices.length).filter fun j ↦
          decide (p.2 < j) && p.1.adjBool (p.1.distinctVertices.getD p.2 0)
            (p.1.distinctVertices.getD j 0))
      (encPair encGraph encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
    have hVj : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.getD q.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (hV.comp (by fun_prop)) (by fun_prop) 0
    exact ComputableInPolyTime.bool_and' (by polytime)
      (Graph.computableInPolyTime_adjBool_comp (by fun_prop) (hVi.comp (by fun_prop)) hVj)
  refine ComputableInPolyTime.mapWithInput hflt ?_
  polytime

private theorem computableInPolyTime_pvcToECC :
    ComputableInPolyTime pvcToECC encPartialVertexCover encECCInstance := by
  have hG : ComputableInPolyTime (fun x : PartialVertexCoverInstance ↦ x.graph)
      encPartialVertexCover encGraph := by fun_prop
  have ht : ComputableInPolyTime (fun x : PartialVertexCoverInstance ↦ x.t)
      encPartialVertexCover encNat := by fun_prop
  have hs : ComputableInPolyTime (fun x : PartialVertexCoverInstance ↦ x.s)
      encPartialVertexCover encNat := by fun_prop
  have hE : ComputableInPolyTime (fun x : PartialVertexCoverInstance ↦ canonicalEdgeList x.graph)
      encPartialVertexCover (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_canonicalEdgeList.comp hG
  have hm : ComputableInPolyTime
      (fun x : PartialVertexCoverInstance ↦ (canonicalEdgeList x.graph).length)
      encPartialVertexCover encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hE
  have hn : ComputableInPolyTime
      (fun x : PartialVertexCoverInstance ↦ x.graph.distinctVertices.length)
      encPartialVertexCover encUnary := by fun_prop
  have hcond : ComputableInPolyTime
      (fun x : PartialVertexCoverInstance ↦ decide ((canonicalEdgeList x.graph).length < x.s))
      encPartialVertexCover encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hm) hs
  have hverts : ComputableInPolyTime
      (fun x : PartialVertexCoverInstance ↦ List.range (canonicalEdgeList x.graph).length)
      encPartialVertexCover (encList encNat) := by
    have hmap : ComputableInPolyTime
        (fun x : PartialVertexCoverInstance ↦
          (List.range (canonicalEdgeList x.graph).length).map id)
        encPartialVertexCover (encList encNat) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm)
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd encPartialVertexCover encUnary))
    simpa only [List.map_id] using hmap
  have hedges : ComputableInPolyTime
      (fun x : PartialVertexCoverInstance ↦
        (List.range x.graph.distinctVertices.length).map fun v ↦
          ((((canonicalEdgeList x.graph).zipIdx.filter fun p ↦
            decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd), v))
      encPartialVertexCover (encList encColoredEdge) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hflt : ComputableInPolyTime
        (fun q : PartialVertexCoverInstance × ℕ ↦
          (canonicalEdgeList q.1.graph).zipIdx.filter fun p ↦
            decide (p.1.1 = q.2) || decide (p.1.2 = q.2))
        (encPair encPartialVertexCover encUnary)
        (encList (encPair (encPair encUnary encUnary) encUnary)) :=
      ComputableInPolyTime.filterWithInput
        ((ComputableInPolyTime.zipIdx _).comp (hE.comp (by fun_prop))) (by polytime)
    have hinc : ComputableInPolyTime
        (fun q : PartialVertexCoverInstance × ℕ ↦
          ((canonicalEdgeList q.1.graph).zipIdx.filter fun p ↦
            decide (p.1.1 = q.2) || decide (p.1.2 = q.2)).map Prod.snd)
        (encPair encPartialVertexCover encUnary) (encList encNat) :=
      ComputableInPolyTime.mapWithInput hflt
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
    exact hinc.prod (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  have hb : ComputableInPolyTime
      (fun x : PartialVertexCoverInstance ↦ (canonicalEdgeList x.graph).length - x.s)
      encPartialVertexCover encNat :=
    ComputableInPolyTime.binary_sub' (ComputableInPolyTime.unary_to_binary.comp hm) hs
  unfold pvcToECC
  refine ComputableInPolyTime.ite' hcond (.const (eccTrivialNo 0)) ?_
  exact computableInPolyTime_eccInstance_mk
    (computableInPolyTime_encodedHypergraph_mk hverts hedges) ht hb

/-- Shared edge-bijection and chromatic-degree analysis for `pvcToECC` (Theorems 5.2 & 5.3). -/
private theorem pvcToECC_core_iff (x : PartialVertexCoverInstance) :
    (x ∈ PartialVertexCover ↔ pvcToECC x ∈ GlobalECC) ∧
      (x ∈ PartialVertexCover ↔ pvcToECC x ∈ RobustECC) := by
  set G := x.graph
  set V := G.distinctVertices
  set n := V.length
  set E := canonicalEdgeList G
  set m := E.length
  have hV_get : ∀ i (hi : i < n), V.getD i 0 = V[i]'hi := fun i hi ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hE_nodup : E.Nodup := by
    unfold E canonicalEdgeList
    refine List.nodup_flatMap.2 ⟨fun i _ ↦ ?_, List.nodup_range.imp fun {i j} hij ↦ ?_⟩
    · exact List.Nodup.map (fun _ _ h ↦ (Prod.mk.inj h).2) (List.Nodup.filter _ List.nodup_range)
    · dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro e he1 he2
      simp only [List.mem_map] at he1 he2
      obtain ⟨_, -, rfl⟩ := he1
      obtain ⟨_, -, heq⟩ := he2
      exact hij (Prod.mk.inj heq).1.symm
  have hE_mem : ∀ i j, (i, j) ∈ E ↔
      i < n ∧ j < n ∧ i < j ∧ G.toSimpleGraph.Adj (V.getD i 0) (V.getD j 0) := by
    intro i j
    simp only [E, canonicalEdgeList, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨i', hi', j', ⟨hj', hij, hadj⟩, rfl, rfl⟩; exact ⟨hi', hj', hij, hadj⟩
    · rintro ⟨hi, hj, hij, hadj⟩; exact ⟨i, hi, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩
  -- Bijection between `Fin m` and `simpleEdges G`.
  let toSym2 : Fin m → Sym2 ℕ := fun f ↦ s(V.getD E[f].1 0, V.getD E[f].2 0)
  have htoSym2_mem : ∀ f : Fin m, toSym2 f ∈ simpleEdges G := by
    intro f
    obtain ⟨h1, h2, -, hadj⟩ := (hE_mem E[f].1 E[f].2).1 (List.getElem_mem f.isLt)
    exact mem_simpleEdges_iff.2 ⟨V.getD E[f].1 0, by
        rw [hV_get _ h1]; exact G.mem_distinctVertices.1 (List.getElem_mem h1),
      V.getD E[f].2 0, by
        rw [hV_get _ h2]; exact G.mem_distinctVertices.1 (List.getElem_mem h2), hadj, rfl⟩
  have htoSym2_inj : Function.Injective toSym2 := by
    intro f₁ f₂ heq
    obtain ⟨h1₁, h2₁, hlt₁, -⟩ := (hE_mem E[f₁].1 E[f₁].2).1 (List.getElem_mem f₁.isLt)
    obtain ⟨h1₂, h2₂, hlt₂, -⟩ := (hE_mem E[f₂].1 E[f₂].2).1 (List.getElem_mem f₂.isLt)
    have hVinj : ∀ a b, a < n → b < n → V.getD a 0 = V.getD b 0 → a = b := fun a b ha hb h ↦ by
      rw [hV_get a ha, hV_get b hb] at h
      exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).1 h
    have hpair : E[f₁] = E[f₂] := by
      rcases Sym2.eq_iff.1 heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (hVinj _ _ h1₁ h1₂ ha) (hVinj _ _ h2₁ h2₂ hb)
      · have h1 := hVinj _ _ h1₁ h2₂ ha
        have h2 := hVinj _ _ h2₁ h1₂ hb
        omega
    exact Fin.ext ((List.Nodup.getElem_inj_iff hE_nodup).1 hpair)
  have htoSym2_surj : ∀ e ∈ simpleEdges G, ∃ f : Fin m, toSym2 f = e := by
    intro e he
    obtain ⟨u, hu, v, hv, hadj, rfl⟩ := mem_simpleEdges_iff.1 he
    let i := V.idxOf u
    let j := V.idxOf v
    have hi : i < n := List.idxOf_lt_length_iff.2 (G.mem_distinctVertices.2 hu)
    have hj : j < n := List.idxOf_lt_length_iff.2 (G.mem_distinctVertices.2 hv)
    have hui : V.getD i 0 = u := by rw [hV_get i hi, List.getElem_idxOf]
    have hvj : V.getD j 0 = v := by rw [hV_get j hj, List.getElem_idxOf]
    have hij : i ≠ j := fun h ↦ hadj.ne (hui ▸ hvj ▸ congrArg (fun t ↦ V.getD t 0) h)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hmem : (i, j) ∈ E := (hE_mem i j).2 ⟨hi, hj, hlt, by rwa [hui, hvj]⟩
      obtain ⟨f, hf, hfeq⟩ := List.getElem_of_mem hmem
      exact ⟨⟨f, hf⟩, by simp only [toSym2, Fin.getElem_fin, hfeq, hui, hvj]⟩
    · have hmem : (j, i) ∈ E :=
        (hE_mem j i).2 ⟨hj, hi, hgt, by rw [hui, hvj]; exact hadj.symm⟩
      obtain ⟨f, hf, hfeq⟩ := List.getElem_of_mem hmem
      exact ⟨⟨f, hf⟩, by simp only [toSym2, Fin.getElem_fin, hfeq, hui, hvj]; exact Sym2.eq_swap⟩
  have hcard_simple : (simpleEdges G).card = m := by
    have himg : Finset.univ.image toSym2 = simpleEdges G := by
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨f, h⟩ ↦ h ▸ htoSym2_mem f, htoSym2_surj e⟩
    rw [← himg, Finset.card_image_of_injective _ htoSym2_inj, Finset.card_univ, Fintype.card_fin]
  unfold pvcToECC
  dsimp only
  by_cases hms : m < x.s
  · simp only [show (canonicalEdgeList x.graph).length = m from rfl, decide_eq_true hms,
      ↓reduceIte]
    have hnoPVC : x ∉ PartialVertexCover := by
      rw [mem_PartialVertexCover_iff]
      rintro ⟨Y, -, -, hcov⟩
      change x.s ≤ (coveredEdges G Y).card at hcov
      have hle : (coveredEdges G Y).card ≤ (simpleEdges G).card :=
        Finset.card_le_card fun e he ↦ (mem_coveredEdges_iff.1 he).1
      omega
    exact ⟨⟨fun h ↦ (hnoPVC h).elim, fun h ↦ (eccTrivialNo_not_mem_GlobalECC h).elim⟩,
      ⟨fun h ↦ (hnoPVC h).elim, fun h ↦ (eccTrivialNo_not_mem_RobustECC h).elim⟩⟩
  · simp only [show (canonicalEdgeList x.graph).length = m from rfl, decide_eq_false hms,
      Bool.false_eq_true, ↓reduceIte]
    have hsm : x.s ≤ m := Nat.le_of_not_lt hms
    set Hraw : EncodedHypergraph :=
      ⟨List.range m, (List.range n).map fun v ↦
        (((E.zipIdx.filter fun p ↦ decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd), v)⟩
    set H := Hraw.toEdgeColoredHypergraph
    have hHlen : Hraw.edges.length = n := by simp [Hraw]
    have hHverts : H.verts = Finset.range m := by
      rw [show H.verts = Hraw.vertices.toFinset from Hraw.toEdgeColoredHypergraph_verts]
      ext f; simp [Hraw]
    -- For any `X : Finset (Fin Hraw.edges.length)` and `f < m`, characterize `incColors` of `f`.
    have hinc_f : ∀ (X : Finset (Fin Hraw.edges.length)) (f : Fin m),
        let i : Fin Hraw.edges.length := ⟨E[f].1, by
          have := ((hE_mem E[f].1 E[f].2).1 (List.getElem_mem f.isLt)).1; omega⟩
        let j : Fin Hraw.edges.length := ⟨E[f].2, by
          have := ((hE_mem E[f].1 E[f].2).1 (List.getElem_mem f.isLt)).2.1; omega⟩
        (H.deleteEdges X).chromaticDegree f.1 =
          (if i ∈ X then 0 else 1) + (if j ∈ X then 0 else 1) := by
      intro X f i j
      have hEf := (hE_mem E[f].1 E[f].2).1 (List.getElem_mem f.isLt)
      have hij : E[f].1 ≠ E[f].2 := ne_of_lt hEf.2.2.1
      have hcol_eq : ∀ c, c ∈ (H.deleteEdges X).incColors f.1 ↔
          (c = E[f].1 ∧ i ∉ X) ∨ (c = E[f].2 ∧ j ∉ X) := by
        intro c
        rw [EdgeColoredHypergraph.mem_incColors_iff]
        constructor
        · rintro ⟨e, he_del, hf_inc, rfl⟩
          obtain ⟨-, he_notX⟩ := (H.mem_deleteEdges_edges_iff X).1 he_del
          rw [H.deleteEdges_inc_of_mem X he_del,
            EncodedHypergraph.mem_toEdgeColoredHypergraph_inc] at hf_inc
          have he_lt : e.1 < n := by omega
          have he_get : Hraw.edges[e] =
              (((E.zipIdx.filter fun p ↦ decide (p.1.1 = e.1) || decide (p.1.2 = e.1)).map
                Prod.snd), e.1) := by
            simp [Hraw, List.getElem_map, List.getElem_range]
          rw [he_get] at hf_inc
          simp only [List.mem_map, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hf_inc
          obtain ⟨⟨p, idx⟩, ⟨hpidx, hor⟩, hidx_eq⟩ := hf_inc.1
          have hidx_f : idx = f.1 := hidx_eq
          subst hidx_f
          obtain ⟨_, hpeq⟩ := mem_zipIdx_iff'.1 hpidx
          have hpeq' : p = E[f] := hpeq.symm
          subst hpeq'
          rw [EdgeColoredHypergraph.deleteEdges_color,
            show H.color e = Hraw.edges[e].2 from Hraw.toEdgeColoredHypergraph_color e, he_get]
          rcases hor with h1 | h2
          · left; exact ⟨h1.symm, by convert he_notX; exact Fin.ext h1⟩
          · right; exact ⟨h2.symm, by convert he_notX; exact Fin.ext h2⟩
        · rintro (⟨rfl, hiX⟩ | ⟨rfl, hjX⟩)
          · have hi_del : i ∈ (H.deleteEdges X).edges :=
              (H.mem_deleteEdges_edges_iff X).2
                ⟨by rw [show H.edges = Finset.univ from Hraw.toEdgeColoredHypergraph_edges]; exact
                  Finset.mem_univ _, hiX⟩
            refine ⟨i, hi_del, ?_, ?_⟩
            · rw [H.deleteEdges_inc_of_mem X hi_del,
                EncodedHypergraph.mem_toEdgeColoredHypergraph_inc]
              refine ⟨?_, List.mem_range.2 f.isLt⟩
              simp only [Hraw, Fin.getElem_fin, List.getElem_map, List.getElem_range, List.mem_map,
                List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, i]
              exact ⟨(E[f], f.1), ⟨mem_zipIdx_iff'.2 ⟨f.isLt, rfl⟩, Or.inl rfl⟩, rfl⟩
            · rw [EdgeColoredHypergraph.deleteEdges_color,
                show H.color i = Hraw.edges[i].2 from Hraw.toEdgeColoredHypergraph_color i]
              simp [Hraw, i]
          · have hj_del : j ∈ (H.deleteEdges X).edges :=
              (H.mem_deleteEdges_edges_iff X).2
                ⟨by rw [show H.edges = Finset.univ from Hraw.toEdgeColoredHypergraph_edges]; exact
                  Finset.mem_univ _, hjX⟩
            refine ⟨j, hj_del, ?_, ?_⟩
            · rw [H.deleteEdges_inc_of_mem X hj_del,
                EncodedHypergraph.mem_toEdgeColoredHypergraph_inc]
              refine ⟨?_, List.mem_range.2 f.isLt⟩
              simp only [Hraw, Fin.getElem_fin, List.getElem_map, List.getElem_range, List.mem_map,
                List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, j]
              exact ⟨(E[f], f.1), ⟨mem_zipIdx_iff'.2 ⟨f.isLt, rfl⟩, Or.inr rfl⟩, rfl⟩
            · rw [EdgeColoredHypergraph.deleteEdges_color,
                show H.color j = Hraw.edges[j].2 from Hraw.toEdgeColoredHypergraph_color j]
              simp [Hraw, j]
      rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
      by_cases hiX : i ∈ X <;> by_cases hjX : j ∈ X
      · have hemp : (H.deleteEdges X).incColors f.1 = ∅ := by
          ext c; simp [hcol_eq, hiX, hjX]
        simp [hemp, hiX, hjX]
      · have hsing : (H.deleteEdges X).incColors f.1 = {E[f].2} := by
          ext c; simp [hcol_eq, hiX, hjX]
        simp [hsing, hiX, hjX]
      · have hsing : (H.deleteEdges X).incColors f.1 = {E[f].1} := by
          ext c; simp [hcol_eq, hiX, hjX]
        simp [hsing, hiX, hjX]
      · have hpair : (H.deleteEdges X).incColors f.1 = {E[f].1, E[f].2} := by
          ext c; simp [hcol_eq, hiX, hjX]
        rw [hpair, Finset.card_pair hij]
        simp [hiX, hjX]
    -- Show that for any `X`, `CanSatisfyGlobal (m - s)` AND `CanSatisfyRobust (m - s)` BOTH
    -- reduce to the exact same uncovered-edge count `≤ m - s`!
    have hboth : ∀ (X : Finset (Fin Hraw.edges.length)),
        let Y : Finset ℕ := X.image fun e ↦ V.getD e.1 0
        ((H.deleteEdges X).CanSatisfyGlobal (m - x.s) ↔ x.s ≤ (coveredEdges G Y).card) ∧
        ((H.deleteEdges X).CanSatisfyRobust (m - x.s) ↔ x.s ≤ (coveredEdges G Y).card) := by
      intro X Y
      classical
      -- Define the set of `f : Fin m` whose edge is uncovered by `Y`.
      let uncov : Finset (Fin m) := Finset.univ.filter fun f ↦ toSym2 f ∉ coveredEdges G Y
      have huncov_iff : ∀ f : Fin m, f ∈ uncov ↔
          2 ≤ (H.deleteEdges X).chromaticDegree f.1 := by
        intro f
        have hEf := (hE_mem E[f].1 E[f].2).1 (List.getElem_mem f.isLt)
        let i : Fin Hraw.edges.length := ⟨E[f].1, by omega⟩
        let j : Fin Hraw.edges.length := ⟨E[f].2, by omega⟩
        have hdeg := hinc_f X f
        dsimp only at hdeg
        have hVinj : ∀ a b, a < n → b < n → V.getD a 0 = V.getD b 0 → a = b := fun a b ha hb h ↦ by
          rw [hV_get a ha, hV_get b hb] at h
          exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).1 h
        have hcov_f : toSym2 f ∈ coveredEdges G Y ↔ i ∈ X ∨ j ∈ X := by
          rw [mem_coveredEdges_iff]
          refine ⟨fun ⟨_, v, hvY, hve⟩ ↦ ?_, fun hor ↦ ⟨htoSym2_mem f, ?_⟩⟩
          · obtain ⟨e, heX, rfl⟩ := Finset.mem_image.1 hvY
            have he_lt : e.1 < n := by omega
            rcases Sym2.mem_iff.1 hve with h1 | h2
            · left; exact (Fin.ext (hVinj e.1 E[f].1 he_lt hEf.1 h1) : e = i) ▸ heX
            · right; exact (Fin.ext (hVinj e.1 E[f].2 he_lt hEf.2.1 h2) : e = j) ▸ heX
          · rcases hor with hiX | hjX
            · exact ⟨V.getD E[f].1 0, Finset.mem_image.2 ⟨i, hiX, rfl⟩, Sym2.mem_mk_left _ _⟩
            · exact ⟨V.getD E[f].2 0, Finset.mem_image.2 ⟨j, hjX, rfl⟩, Sym2.mem_mk_right _ _⟩
        simp only [uncov, Finset.mem_filter, Finset.mem_univ, true_and, hcov_f, not_or]
        change (i ∉ X ∧ j ∉ X) ↔ 2 ≤ (H.deleteEdges X).chromaticDegree f.1
        change (H.deleteEdges X).chromaticDegree f.1 =
          (if i ∈ X then 0 else 1) + (if j ∈ X then 0 else 1) at hdeg
        rw [hdeg]
        by_cases hiX : i ∈ X <;> by_cases hjX : j ∈ X <;> simp [hiX, hjX]
      have hdeg_sub_one : ∀ f : Fin m,
          (H.deleteEdges X).chromaticDegree f.1 - 1 = if f ∈ uncov then 1 else 0 := by
        intro f
        have hEf := (hE_mem E[f].1 E[f].2).1 (List.getElem_mem f.isLt)
        have hdeg := hinc_f X f
        dsimp only at hdeg
        simp only [huncov_iff f]
        have hle2 : (H.deleteEdges X).chromaticDegree f.1 ≤ 2 := by
          rw [hdeg]; split_ifs <;> omega
        split_ifs <;> omega
      have hcard_cov_add_uncov : (coveredEdges G Y).card + uncov.card = m := by
        have hcov_eq :
            coveredEdges G Y = (Finset.univ.filter fun f : Fin m ↦ f ∉ uncov).image toSym2 := by
          ext e
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, uncov, not_not]
          constructor
          · intro he
            obtain ⟨f, rfl⟩ := htoSym2_surj e (mem_coveredEdges_iff.1 he).1
            exact ⟨f, he, rfl⟩
          · rintro ⟨f, hf, rfl⟩; exact hf
        rw [hcov_eq, Finset.card_image_of_injective _ htoSym2_inj]
        have hdisj : Disjoint (Finset.univ.filter fun f : Fin m ↦ f ∉ uncov) uncov := by
          rw [Finset.disjoint_left]
          intro f hf1 hf2
          exact (Finset.mem_filter.1 hf1).2 hf2
        have hunion : (Finset.univ.filter fun f : Fin m ↦ f ∉ uncov) ∪ uncov = Finset.univ := by
          ext f
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact em' (f ∈ uncov)
        have hcard := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
        exact hcard.symm
      have hsum_eq : ∑ v ∈ (H.deleteEdges X).verts, ((H.deleteEdges X).chromaticDegree v - 1) =
          uncov.card := by
        rw [EdgeColoredHypergraph.deleteEdges_verts, hHverts, ← Fin.sum_univ_eq_sum_range]
        rw [Finset.sum_congr rfl fun f _ ↦ hdeg_sub_one f, Finset.sum_boole, Nat.cast_id]
        simp
      have hrob_eq : (@Finset.filter ℕ
          (fun v ↦ 2 ≤ (H.deleteEdges X).chromaticDegree v) (Classical.decPred _)
          (H.deleteEdges X).verts).card = uncov.card := by
        have himg : uncov.image Fin.val = @Finset.filter ℕ
            (fun v ↦ 2 ≤ (H.deleteEdges X).chromaticDegree v) (Classical.decPred _)
            (H.deleteEdges X).verts := by
          ext v
          rw [@Finset.mem_filter _ _ (Classical.decPred _), EdgeColoredHypergraph.deleteEdges_verts,
            hHverts, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨f, hf, rfl⟩
            exact ⟨f.isLt, (huncov_iff f).1 hf⟩
          · rintro ⟨hv, h2⟩
            exact ⟨⟨v, hv⟩, (huncov_iff ⟨v, hv⟩).2 h2, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ Fin.val_injective]
      have hne_col : (H.deleteEdges X).colors.Nonempty := by
        rw [EdgeColoredHypergraph.deleteEdges_colors]; exact Hraw.colors_nonempty
      rw [EdgeColoredHypergraph.canSatisfyGlobal_iff _ _ hne_col,
        EdgeColoredHypergraph.canSatisfyRobust_iff _ _ hne_col, hsum_eq, hrob_eq]
      exact ⟨by omega, by omega⟩
    -- Now connect `Y ⊆ G.vertices.toFinset` with `X : Finset (Fin Hraw.edges.length)`!
    have hY_X : ∀ P : Finset (Fin Hraw.edges.length) → Prop,
        (∀ X, P X ↔ x.s ≤ (coveredEdges G (X.image fun e ↦ V.getD e.1 0)).card) →
        (x ∈ PartialVertexCover ↔ ∃ X ⊆ H.edges, X.card ≤ x.t ∧ P X) := by
      intro P hP
      rw [mem_PartialVertexCover_iff]
      constructor
      · rintro ⟨Y, hYsub, hYt, hYcov⟩
        classical
        by_cases hYe : Y = ∅
        · refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, (hP ∅).2 ?_⟩
          simpa [hYe] using hYcov
        · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.2 hYe
          have hn_pos : 0 < Hraw.edges.length := by
            have hidx_lt : V.idxOf w₀ < n := List.idxOf_lt_length_iff.2
              (G.mem_distinctVertices.2 (List.mem_toFinset.1 (hYsub hw₀)))
            omega
          let fY : ℕ → Fin Hraw.edges.length := fun v ↦
            if hv : V.idxOf v < Hraw.edges.length then ⟨V.idxOf v, hv⟩ else ⟨0, hn_pos⟩
          let X : Finset (Fin Hraw.edges.length) := Y.image fY
          have hXsub : X ⊆ H.edges := by
            rw [show H.edges = Finset.univ from Hraw.toEdgeColoredHypergraph_edges]
            exact Finset.subset_univ _
          refine ⟨X, hXsub, Finset.card_image_le.trans hYt, (hP X).2 ?_⟩
          have himg : X.image (fun e ↦ V.getD e.1 0) = Y := by
            ext v
            simp only [X, Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨u, huY, rfl⟩, rfl⟩
              have hu_lt : V.idxOf u < n :=
                List.idxOf_lt_length_iff.2
                  (G.mem_distinctVertices.2 (List.mem_toFinset.1 (hYsub huY)))
              have hu_lt' : V.idxOf u < Hraw.edges.length := by omega
              simp only [fY, hu_lt', ↓reduceDIte]
              rwa [hV_get _ hu_lt, List.getElem_idxOf]
            · intro hvY
              have hv_lt : V.idxOf v < n :=
                List.idxOf_lt_length_iff.2
                  (G.mem_distinctVertices.2 (List.mem_toFinset.1 (hYsub hvY)))
              have hv_lt' : V.idxOf v < Hraw.edges.length := by omega
              refine ⟨fY v, ⟨v, hvY, rfl⟩, ?_⟩
              simp only [fY, hv_lt', ↓reduceDIte]
              rw [hV_get _ hv_lt, List.getElem_idxOf]
          rwa [himg]
      · rintro ⟨X, -, hXt, hPX⟩
        classical
        refine ⟨X.image fun e ↦ V.getD e.1 0, fun v hv ↦ ?_, Finset.card_image_le.trans hXt,
          (hP X).1 hPX⟩
        obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hv
        have he_lt : e.1 < n := by omega
        rw [hV_get _ he_lt, List.mem_toFinset]
        exact G.mem_distinctVertices.1 (List.getElem_mem he_lt)
    constructor
    · rw [mem_GlobalECC_iff, EdgeColoredHypergraph.hasGlobalSolution_iff_exists_deleteEdges]
      exact hY_X (fun X ↦ (H.deleteEdges X).CanSatisfyGlobal (m - x.s)) fun X ↦ (hboth X).1
    · rw [mem_RobustECC_iff, EdgeColoredHypergraph.hasRobustSolution_iff_exists_deleteEdges]
      exact hY_X (fun X ↦ (H.deleteEdges X).CanSatisfyRobust (m - x.s)) fun X ↦ (hboth X).2

/-- `PartialVertexCover` fpt-reduces to `GlobalECC` parameterized by `t` (Theorem 5.2). -/
theorem fptReducible_PartialVertexCover_GlobalECC :
    FPTReducible encPartialVertexCover encECCInstance PartialVertexCoverInstance.t
      ECCInstance.t PartialVertexCover GlobalECC :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_pvcToECC
    (h := id) pvcToECC_t_le fun x ↦ (pvcToECC_core_iff x).1

/-- `PartialVertexCover` fpt-reduces to `RobustECC` parameterized by `t` (Theorem 5.3). -/
theorem fptReducible_PartialVertexCover_RobustECC :
    FPTReducible encPartialVertexCover encECCInstance PartialVertexCoverInstance.t
      ECCInstance.t PartialVertexCover RobustECC :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_pvcToECC
    (h := id) pvcToECC_t_le fun x ↦ (pvcToECC_core_iff x).2

/-- **Theorem 5.2 (`thm:goecc-w1`)**: `GlobalECC` is `W[1]`-hard with respect to `t`. -/
theorem GlobalECC_w1Hard : WHard 1 encECCInstance ECCInstance.t GlobalECC :=
  PartialVertexCover_w1Hard.trans fptReducible_PartialVertexCover_GlobalECC

/-- **Theorem 5.3 (`thm:recc-w1`)**: `RobustECC` is `W[1]`-hard with respect to `t`. -/
theorem RobustECC_w1Hard : WHard 1 encECCInstance ECCInstance.t RobustECC :=
  PartialVertexCover_w1Hard.trans fptReducible_PartialVertexCover_RobustECC

end Theorems52And53

end Papers.arxiv_2305_17598
