module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joni Driessen, Joost de Kruijf, Joachim
   Arts, Geert-Jan van Houtum, "Optimal Design of Lines Replaceable Units", arXiv:2308.03388 (v1),
   https://arxiv.org/abs/2308.03388. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03388.CycleSplitting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Example 1: 13-Vertex Graph, 6-Edge Precedence Chain, and 5-LRU Cycle Splitting

This module formalizes Example 1 (`\label{ex:illustrate_LRU_cycle}`, `main4.tex:775–887`) of
Driessen, de Kruijff, Arts, and
van Houtum, *Optimal Design of Line Replaceable Units* (`arXiv:2308.03388v1`):

- **Graph & precedence DAG**: 13-part connection graph `ex1Graph : SimpleGraph (Fin 13)`
  (0-indexed `0..12` corresponding to paper labels `1..13`, with 19 undirected edges from
  `main4.tex:812–830`) and 6-edge linear precedence path `ex1Prec : Digraph ex1Graph.edgeSet`
  (`{5,11} → {11,12} → {12,2} → {2,4} → {4,3} → {3,5}`, `main4.tex:853–865`), proven to satisfy
  `ex1Graph.Connected`, `IsAdjacentEdgePrecedence ex1Graph ex1Prec`, and `ex1Prec.IsAcyclic`.
- **5-LRU cycle (`main4.tex:794–840`)**: `ex1Cycle : Fin 5 → Finset (Fin 13)` with
  `Q_0 = {1,2,3,4}`, `Q_1 = {2,11,12,13}`, `Q_2 = {9,10,11}`, `Q_3 = {7,8,9}`, `Q_4 = {3,5,6,7}`,
  shown to form a valid `IsLRUCycle` with pairwise disjoint adjacent intersections (`{2}`, `{11}`,
  `{9}`, `{7}`, `{3}`) and unit weights `w ≡ 1`.
- **Exact disassembly & relative-disassembly identities (`main4.tex:875–882`)**: verifies
  `Γ(Q_i)`, `Γ(Q_{i+1})`, `Γ(Q_{i-1})`, `Γ(Q_i ∩ Q_{i-1})`, `Γ(Q_i \ Q_{i-1})`,
  `F(Q_i ∩ Q_{i-1}, Q_i) = {{1,3}}`, `F(Q_i ∩ Q_{i-1}, Q_{i-1}) = {{3,6}}`, and the corrected
  identity `F(Q_i ∩ Q_{i+1}, Q_{i+1}) = {{2,13}}` (rather than `{{2,12}, {2,13}}` printed at
  `main4.tex:880`).
- **Strictly improving splits (`main4.tex:885`)**: instantiates Theorem 2
  (`exists_lpmObj_lt_of_isLRUCycle_disjoint_at`) on a concrete feasible `LPM` point supported on
  `ex1Cycle` (completed to all vertices), yielding strictly cheaper solutions both when splitting
  `Q_i` along `Q_{i+1}` (`main4.tex:776`) and when splitting along `Q_{i-1}` (`main4.tex:878–882`).

## Main declarations

- `Papers.arxiv_2308_03388.ex1Graph`, `Papers.arxiv_2308_03388.ex1Prec`,
  `Papers.arxiv_2308_03388.ex1Cycle`, `Papers.arxiv_2308_03388.ex1CycleLPMVec`
- `Papers.arxiv_2308_03388.isConnected_ex1Graph`,
  `Papers.arxiv_2308_03388.isAdjacentEdgePrecedence_ex1`,
  `Papers.arxiv_2308_03388.isAcyclic_ex1Prec`, `Papers.arxiv_2308_03388.isLRUCycle_ex1Cycle`
- `Papers.arxiv_2308_03388.disassemblyEdges_ex1_Qi`,
  `Papers.arxiv_2308_03388.disassemblyEdges_ex1_Qnext`,
  `Papers.arxiv_2308_03388.disassemblyEdges_ex1_Qprev`,
  `Papers.arxiv_2308_03388.disassemblyEdges_ex1_inter_prev`,
  `Papers.arxiv_2308_03388.disassemblyEdges_ex1_sdiff_prev`,
  `Papers.arxiv_2308_03388.extraDisassemblyEdges_ex1_inter_next_right`,
  `Papers.arxiv_2308_03388.extraDisassemblyEdges_ex1_inter_prev_left`,
  `Papers.arxiv_2308_03388.extraDisassemblyEdges_ex1_inter_prev_right`
- `Papers.arxiv_2308_03388.exists_ex1_split_next_lt`,
  `Papers.arxiv_2308_03388.exists_ex1_split_prev_lt`

## Source correspondence

- `main4.tex` (`arXiv:2308.03388v1`):
  - Section 3.1 (`\label{ex:illustrate_LRU_cycle}`, lines
    775–887): Example 1 and Figure 3.

## Formalization Notes

- In `main4.tex:880` (`arXiv:2308.03388v1`), $\mathcal{F}(Q_i \cap Q_{i+1}, Q_{i+1})$ is printed
  as `{{2, 12}, {2, 13}}`; because `{12, 2} ∈ B(Q_{i+1}) ⊆ Γ(Q_{i+1})` when
  `Q_{i+1} = {2, 11, 12, 13}` and `Q_i ∩ Q_{i+1} = {2}`, the actual relative disassembly set is
  `{{2, 13}}`. In addition, `main4.tex:776` describes splitting `Q_i` along `Q_{i+1}` while lines
  `878–882` display sets for splitting `Q_i` along `Q_{i-1}`; both yield `cycleSplitWeight = 1`
  and strictly improve the objective (`exists_ex1_split_next_lt` and `exists_ex1_split_prev_lt`).
-/

@[expose] public section

namespace Papers.arxiv_2308_03388

open Finset Relation

section ExampleOne

/-- List of directed edge endpoint pairs defining the 13-part connection graph `ex1Graph`. -/
def ex1EdgePairs : List (Fin 13 × Fin 13) :=
  [(1, 0), (1, 3), (3, 2), (3, 11), (3, 4), (0, 2), (2, 5), (2, 4), (4, 6), (5, 6),
   (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (10, 12), (11, 1), (12, 1), (10, 4)]

/-- Decidable Boolean adjacency predicate for `ex1Graph`. -/
def ex1AdjBool (u v : Fin 13) : Bool :=
  ex1EdgePairs.contains (u, v) || ex1EdgePairs.contains (v, u)

/-- Thirteen-part connection graph (`0..12` corresponding to 1-indexed part labels `1..13`) with
19 undirected edges. -/
def ex1Graph : SimpleGraph (Fin 13) where
  Adj u v := ex1AdjBool u v = true
  symm := ⟨fun u v h ↦ by
    simp only [ex1AdjBool, Bool.or_eq_true] at h ⊢
    exact h.symm⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

instance instDecidableRelEx1GraphAdj : DecidableRel ex1Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (ex1AdjBool u v = true))

/-- Canonical edge constructor on `ex1Graph`. -/
def mkEx1Edge (u v : Fin 13) (h : ex1AdjBool u v = true := by decide) : ex1Graph.edgeSet :=
  ⟨s(u, v), ex1Graph.mem_edgeSet.mpr h⟩

/-- Edge `{1, 2}` of `ex1Graph` (`{0, 1}` in 0-indexed coordinates). -/
def ex1E_1_2 : ex1Graph.edgeSet := mkEx1Edge 0 1
/-- Edge `{1, 3}` of `ex1Graph` (`{0, 2}` in 0-indexed coordinates). -/
def ex1E_1_3 : ex1Graph.edgeSet := mkEx1Edge 0 2
/-- Edge `{2, 4}` of `ex1Graph` (`{1, 3}` in 0-indexed coordinates). -/
def ex1E_2_4 : ex1Graph.edgeSet := mkEx1Edge 1 3
/-- Edge `{2, 12}` of `ex1Graph` (`{1, 11}` in 0-indexed coordinates). -/
def ex1E_2_12 : ex1Graph.edgeSet := mkEx1Edge 1 11
/-- Edge `{2, 13}` of `ex1Graph` (`{1, 12}` in 0-indexed coordinates). -/
def ex1E_2_13 : ex1Graph.edgeSet := mkEx1Edge 1 12
/-- Edge `{3, 4}` of `ex1Graph` (`{2, 3}` in 0-indexed coordinates). -/
def ex1E_3_4 : ex1Graph.edgeSet := mkEx1Edge 2 3
/-- Edge `{3, 5}` of `ex1Graph` (`{2, 4}` in 0-indexed coordinates). -/
def ex1E_3_5 : ex1Graph.edgeSet := mkEx1Edge 2 4
/-- Edge `{3, 6}` of `ex1Graph` (`{2, 5}` in 0-indexed coordinates). -/
def ex1E_3_6 : ex1Graph.edgeSet := mkEx1Edge 2 5
/-- Edge `{4, 5}` of `ex1Graph` (`{3, 4}` in 0-indexed coordinates). -/
def ex1E_4_5 : ex1Graph.edgeSet := mkEx1Edge 3 4
/-- Edge `{4, 12}` of `ex1Graph` (`{3, 11}` in 0-indexed coordinates). -/
def ex1E_4_12 : ex1Graph.edgeSet := mkEx1Edge 3 11
/-- Edge `{5, 7}` of `ex1Graph` (`{4, 6}` in 0-indexed coordinates). -/
def ex1E_5_7 : ex1Graph.edgeSet := mkEx1Edge 4 6
/-- Edge `{5, 11}` of `ex1Graph` (`{4, 10}` in 0-indexed coordinates). -/
def ex1E_5_11 : ex1Graph.edgeSet := mkEx1Edge 4 10
/-- Edge `{6, 7}` of `ex1Graph` (`{5, 6}` in 0-indexed coordinates). -/
def ex1E_6_7 : ex1Graph.edgeSet := mkEx1Edge 5 6
/-- Edge `{7, 8}` of `ex1Graph` (`{6, 7}` in 0-indexed coordinates). -/
def ex1E_7_8 : ex1Graph.edgeSet := mkEx1Edge 6 7
/-- Edge `{8, 9}` of `ex1Graph` (`{7, 8}` in 0-indexed coordinates). -/
def ex1E_8_9 : ex1Graph.edgeSet := mkEx1Edge 7 8
/-- Edge `{9, 10}` of `ex1Graph` (`{8, 9}` in 0-indexed coordinates). -/
def ex1E_9_10 : ex1Graph.edgeSet := mkEx1Edge 8 9
/-- Edge `{10, 11}` of `ex1Graph` (`{9, 10}` in 0-indexed coordinates). -/
def ex1E_10_11 : ex1Graph.edgeSet := mkEx1Edge 9 10
/-- Edge `{11, 12}` of `ex1Graph` (`{10, 11}` in 0-indexed coordinates). -/
def ex1E_11_12 : ex1Graph.edgeSet := mkEx1Edge 10 11
/-- Edge `{11, 13}` of `ex1Graph` (`{10, 12}` in 0-indexed coordinates). -/
def ex1E_11_13 : ex1Graph.edgeSet := mkEx1Edge 10 12

/-- Topological rank along the 6-edge precedence chain of `ex1Prec`, used to prove acyclicity. -/
def ex1ChainRank (e : Sym2 (Fin 13)) : Option (Fin 6) :=
  if e = s(4, 10) then some 0
  else if e = s(10, 11) then some 1
  else if e = s(11, 1) then some 2
  else if e = s(1, 3) then some 3
  else if e = s(3, 2) then some 4
  else if e = s(2, 4) then some 5
  else none

/-- Precedence digraph `D` on `ex1Graph.edgeSet`: the 5-arc directed path
`{5, 11} → {11, 12} → {12, 2} → {2, 4} → {4, 3} → {3, 5}` (0-indexed `{4, 10} → {10, 11} →
{11, 1} → {1, 3} → {3, 2} → {2, 4}`). -/
def ex1Prec : Digraph ex1Graph.edgeSet where
  Adj e₁ e₂ :=
    match ex1ChainRank e₁.1, ex1ChainRank e₂.1 with
    | some r₁, some r₂ => r₁.1 + 1 = r₂.1
    | _, _ => False

/-- `ex1Graph` is connected. -/
theorem isConnected_ex1Graph : ex1Graph.Connected := by
  have hwalk : ∀ v : Fin 13, ex1Graph.Reachable 0 v := by
    have e01 : ex1Graph.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
    have e02 : ex1Graph.Reachable 0 2 := SimpleGraph.Adj.reachable (by decide)
    have e13 : ex1Graph.Reachable 1 3 := SimpleGraph.Adj.reachable (by decide)
    have e24 : ex1Graph.Reachable 2 4 := SimpleGraph.Adj.reachable (by decide)
    have e25 : ex1Graph.Reachable 2 5 := SimpleGraph.Adj.reachable (by decide)
    have e46 : ex1Graph.Reachable 4 6 := SimpleGraph.Adj.reachable (by decide)
    have e67 : ex1Graph.Reachable 6 7 := SimpleGraph.Adj.reachable (by decide)
    have e78 : ex1Graph.Reachable 7 8 := SimpleGraph.Adj.reachable (by decide)
    have e89 : ex1Graph.Reachable 8 9 := SimpleGraph.Adj.reachable (by decide)
    have e9_10 : ex1Graph.Reachable 9 10 := SimpleGraph.Adj.reachable (by decide)
    have e1_11 : ex1Graph.Reachable 1 11 := SimpleGraph.Adj.reachable (by decide)
    have e1_12 : ex1Graph.Reachable 1 12 := SimpleGraph.Adj.reachable (by decide)
    intro v
    fin_cases v
    · exact .refl 0
    · exact e01
    · exact e02
    · exact e01.trans e13
    · exact e02.trans e24
    · exact e02.trans e25
    · exact e02.trans (e24.trans e46)
    · exact e02.trans (e24.trans (e46.trans e67))
    · exact e02.trans (e24.trans (e46.trans (e67.trans e78)))
    · exact e02.trans (e24.trans (e46.trans (e67.trans (e78.trans e89))))
    · exact e02.trans (e24.trans (e46.trans (e67.trans (e78.trans (e89.trans e9_10)))))
    · exact e01.trans e1_11
    · exact e01.trans e1_12
  exact ⟨fun u v ↦ (hwalk u).symm.trans (hwalk v)⟩

/-- `ex1Prec` satisfies `IsAdjacentEdgePrecedence ex1Graph ex1Prec`. -/
theorem isAdjacentEdgePrecedence_ex1 : IsAdjacentEdgePrecedence ex1Graph ex1Prec := by
  intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hadj
  dsimp only [ex1Prec] at hadj
  cases h₁ : ex1ChainRank e₁ with
  | none => simp [h₁] at hadj
  | some r₁ =>
    cases h₂ : ex1ChainRank e₂ with
    | none => simp [h₁, h₂] at hadj
    | some r₂ =>
      simp only [h₁, h₂] at hadj
      have hr_eq : ∀ e r, ex1ChainRank e = some r →
          (r = 0 ∧ e = s(4, 10)) ∨ (r = 1 ∧ e = s(10, 11)) ∨ (r = 2 ∧ e = s(11, 1)) ∨
            (r = 3 ∧ e = s(1, 3)) ∨ (r = 4 ∧ e = s(3, 2)) ∨ (r = 5 ∧ e = s(2, 4)) := by
        intro e r hr
        dsimp only [ex1ChainRank] at hr
        split_ifs at hr with h0 h1' h2' h3 h4 h5 <;> cases hr
        · exact Or.inl ⟨rfl, h0⟩
        · exact Or.inr (Or.inl ⟨rfl, h1'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, h2'⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h3⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h4⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h5⟩))))
      rcases hr_eq e₁ r₁ h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hr_eq e₂ r₂ h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp at hadj
      · exact ⟨fun h ↦ by have hv := congrArg Subtype.val h; simp at hv,
          10, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      · exact ⟨fun h ↦ by have hv := congrArg Subtype.val h; simp at hv,
          11, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      · exact ⟨fun h ↦ by have hv := congrArg Subtype.val h; simp at hv,
          1, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      · exact ⟨fun h ↦ by have hv := congrArg Subtype.val h; simp at hv,
          3, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      · exact ⟨fun h ↦ by have hv := congrArg Subtype.val h; simp at hv,
          2, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩

/-- `ex1Prec` is acyclic. -/
theorem isAcyclic_ex1Prec : ex1Prec.IsAcyclic := by
  have hmono : ∀ ⦃a b : ex1Graph.edgeSet⦄, TransGen ex1Prec.Adj a b →
      ∃ r₁ r₂ : Fin 6, ex1ChainRank a.1 = some r₁ ∧ ex1ChainRank b.1 = some r₂ ∧ r₁.1 < r₂.1 := by
    intro a b hab
    induction hab with
    | single h =>
      dsimp only [ex1Prec] at h
      cases h₁ : ex1ChainRank a.1 with
      | none => rw [h₁] at h; exact False.elim h
      | some r₁ =>
        cases h₂ : ex1ChainRank _ with
        | none => rw [h₁, h₂] at h; exact False.elim h
        | some r₂ =>
          simp only [h₁, h₂] at h
          exact ⟨r₁, r₂, rfl, rfl, by omega⟩
    | @tail c d _ hbc ih =>
      obtain ⟨r₁, r₂, ha, hb, hlt⟩ := ih
      dsimp only [ex1Prec] at hbc
      rw [hb] at hbc
      cases h₃ : ex1ChainRank d.1 with
      | none => rw [h₃] at hbc; exact False.elim hbc
      | some r₃ =>
        simp only [h₃] at hbc
        exact ⟨r₁, r₃, ha, rfl, by omega⟩
  rw [Digraph.isAcyclic_iff]
  intro e hee
  obtain ⟨r₁, r₂, hr₁, hr₂, hlt⟩ := hmono hee
  rw [hr₁] at hr₂
  cases hr₂
  omega

/-- Five-LRU cycle on `Fin 13` in 0-indexed coordinates (`k ↦ k + 1`):
`Q_0 = {1,2,3,4}`, `Q_1 = {2,11,12,13}`, `Q_2 = {9,10,11}`, `Q_3 = {7,8,9}`, `Q_4 = {3,5,6,7}`. -/
def ex1Cycle : Fin 5 → Finset (Fin 13)
  | 0 => {0, 1, 2, 3}
  | 1 => {1, 10, 11, 12}
  | 2 => {8, 9, 10}
  | 3 => {6, 7, 8}
  | 4 => {2, 4, 5, 6}

private lemma ex1_induce_connected_pair_or_walk {Q : Finset (Fin 13)}
    (hconn :
      ∀ (a : Fin 13) (ha : a ∈ Q) (b : Fin 13) (hb : b ∈ Q),
        (ex1Graph.induce (Q : Set (Fin 13))).Reachable ⟨a, ha⟩ ⟨b, hb⟩)
    (hne : Q.Nonempty) :
    (ex1Graph.induce (Q : Set (Fin 13))).Connected :=
  { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ hconn a ha b hb
    nonempty := let ⟨x, hx⟩ := hne; ⟨⟨x, hx⟩⟩ }

private lemma ex1_reach_adj {Q : Finset (Fin 13)} {a b : Fin 13} (ha : a ∈ Q) (hb : b ∈ Q)
    (hadj : ex1Graph.Adj a b) :
    (ex1Graph.induce (Q : Set (Fin 13))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  SimpleGraph.Adj.reachable hadj

/-- `ex1Cycle` is an `IsLRUCycle` on `ex1Graph` with pairwise disjoint adjacent overlaps. -/
theorem isLRUCycle_ex1Cycle :
    IsLRUCycle ex1Graph ex1Cycle ∧
      ∀ j : Fin 5, Disjoint (ex1Cycle (cycPrev j) ∩ ex1Cycle j)
        (ex1Cycle j ∩ ex1Cycle (cycNext j)) := by
  have hinj : Function.Injective ex1Cycle := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  have hc0 : (ex1Graph.induce (ex1Cycle 0 : Set (Fin 13))).Connected := by
    have h1 : 1 ∈ ex1Cycle 0 := by decide
    have h0 : 0 ∈ ex1Cycle 0 := by decide
    have h2 : 2 ∈ ex1Cycle 0 := by decide
    have h3 : 3 ∈ ex1Cycle 0 := by decide
    have r10 := ex1_reach_adj h1 h0 (by decide)
    have r13 := ex1_reach_adj h1 h3 (by decide)
    have r32 := ex1_reach_adj h3 h2 (by decide)
    have r0 : ∀ x (hx : x ∈ ex1Cycle 0),
        (ex1Graph.induce (ex1Cycle 0 : Set (Fin 13))).Reachable ⟨1, h1⟩ ⟨x, hx⟩ := by
      intro x hx
      fin_cases x <;> first
        | exact False.elim (by revert hx; decide)
        | exact .refl _
        | exact r10
        | exact r13
        | exact r13.trans r32
    exact ex1_induce_connected_pair_or_walk (fun a ha b hb ↦ (r0 a ha).symm.trans (r0 b hb))
      ⟨1, h1⟩
  have hc1 : (ex1Graph.induce (ex1Cycle 1 : Set (Fin 13))).Connected := by
    have h10 : 10 ∈ ex1Cycle 1 := by decide
    have h11 : 11 ∈ ex1Cycle 1 := by decide
    have h12 : 12 ∈ ex1Cycle 1 := by decide
    have h1 : 1 ∈ ex1Cycle 1 := by decide
    have r10_11 := ex1_reach_adj h10 h11 (by decide)
    have r10_12 := ex1_reach_adj h10 h12 (by decide)
    have r11_1 := ex1_reach_adj h11 h1 (by decide)
    have r0 : ∀ x (hx : x ∈ ex1Cycle 1),
        (ex1Graph.induce (ex1Cycle 1 : Set (Fin 13))).Reachable ⟨10, h10⟩ ⟨x, hx⟩ := by
      intro x hx
      fin_cases x <;> first
        | exact False.elim (by revert hx; decide)
        | exact .refl _
        | exact r10_11
        | exact r10_12
        | exact r10_11.trans r11_1
    exact ex1_induce_connected_pair_or_walk (fun a ha b hb ↦ (r0 a ha).symm.trans (r0 b hb))
      ⟨10, h10⟩
  have hc2 : (ex1Graph.induce (ex1Cycle 2 : Set (Fin 13))).Connected := by
    have h8 : 8 ∈ ex1Cycle 2 := by decide
    have h9 : 9 ∈ ex1Cycle 2 := by decide
    have h10 : 10 ∈ ex1Cycle 2 := by decide
    have r89 := ex1_reach_adj h8 h9 (by decide)
    have r9_10 := ex1_reach_adj h9 h10 (by decide)
    have r0 : ∀ x (hx : x ∈ ex1Cycle 2),
        (ex1Graph.induce (ex1Cycle 2 : Set (Fin 13))).Reachable ⟨8, h8⟩ ⟨x, hx⟩ := by
      intro x hx
      fin_cases x <;> first
        | exact False.elim (by revert hx; decide)
        | exact .refl _
        | exact r89
        | exact r89.trans r9_10
    exact ex1_induce_connected_pair_or_walk (fun a ha b hb ↦ (r0 a ha).symm.trans (r0 b hb))
      ⟨8, h8⟩
  have hc3 : (ex1Graph.induce (ex1Cycle 3 : Set (Fin 13))).Connected := by
    have h6 : 6 ∈ ex1Cycle 3 := by decide
    have h7 : 7 ∈ ex1Cycle 3 := by decide
    have h8 : 8 ∈ ex1Cycle 3 := by decide
    have r67 := ex1_reach_adj h6 h7 (by decide)
    have r78 := ex1_reach_adj h7 h8 (by decide)
    have r0 : ∀ x (hx : x ∈ ex1Cycle 3),
        (ex1Graph.induce (ex1Cycle 3 : Set (Fin 13))).Reachable ⟨6, h6⟩ ⟨x, hx⟩ := by
      intro x hx
      fin_cases x <;> first
        | exact False.elim (by revert hx; decide)
        | exact .refl _
        | exact r67
        | exact r67.trans r78
    exact ex1_induce_connected_pair_or_walk (fun a ha b hb ↦ (r0 a ha).symm.trans (r0 b hb))
      ⟨6, h6⟩
  have hc4 : (ex1Graph.induce (ex1Cycle 4 : Set (Fin 13))).Connected := by
    have h2 : 2 ∈ ex1Cycle 4 := by decide
    have h4 : 4 ∈ ex1Cycle 4 := by decide
    have h5 : 5 ∈ ex1Cycle 4 := by decide
    have h6 : 6 ∈ ex1Cycle 4 := by decide
    have r24 := ex1_reach_adj h2 h4 (by decide)
    have r25 := ex1_reach_adj h2 h5 (by decide)
    have r46 := ex1_reach_adj h4 h6 (by decide)
    have r0 : ∀ x (hx : x ∈ ex1Cycle 4),
        (ex1Graph.induce (ex1Cycle 4 : Set (Fin 13))).Reachable ⟨2, h2⟩ ⟨x, hx⟩ := by
      intro x hx
      fin_cases x <;> first
        | exact False.elim (by revert hx; decide)
        | exact .refl _
        | exact r24
        | exact r25
        | exact r24.trans r46
    exact ex1_induce_connected_pair_or_walk (fun a ha b hb ↦ (r0 a ha).symm.trans (r0 b hb))
      ⟨2, h2⟩
  refine ⟨⟨by omega, hinj, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩, fun j ↦ ?_⟩
  · fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases j <;> decide

private def ex1ChainEdge : Fin 6 → ex1Graph.edgeSet
  | 0 => ex1E_5_11
  | 1 => ex1E_11_12
  | 2 => ex1E_2_12
  | 3 => ex1E_2_4
  | 4 => ex1E_3_4
  | 5 => ex1E_3_5

private lemma ex1ChainRank_eq_some_iff {e : ex1Graph.edgeSet} {r : Fin 6} :
    ex1ChainRank e.1 = some r ↔ e = ex1ChainEdge r := by
  constructor
  · intro hr
    dsimp only [ex1ChainRank] at hr
    split_ifs at hr with h0 h1 h2 h3 h4 h5 <;> cases hr
    · exact Subtype.ext h0
    · exact Subtype.ext h1
    · exact Subtype.ext (h2.trans Sym2.eq_swap)
    · exact Subtype.ext h3
    · exact Subtype.ext (h4.trans Sym2.eq_swap)
    · exact Subtype.ext h5
  · rintro rfl
    fin_cases r <;>
      simp [ex1ChainEdge, ex1ChainRank, ex1E_5_11, ex1E_11_12, ex1E_2_12, ex1E_2_4,
        ex1E_3_4, ex1E_3_5, mkEx1Edge]

private lemma ex1Prec_chain_step (r : Fin 5) :
    ex1Prec.Adj (ex1ChainEdge r.castSucc) (ex1ChainEdge r.succ) := by
  fin_cases r <;>
    simp [ex1Prec, ex1ChainEdge, ex1ChainRank, ex1E_5_11, ex1E_11_12, ex1E_2_12, ex1E_2_4,
      ex1E_3_4, ex1E_3_5, mkEx1Edge]

private lemma ex1Prec_reflTransGen_of_le (r₁ r₂ : Fin 6) (hle : r₁.1 ≤ r₂.1) :
    ReflTransGen ex1Prec.Adj (ex1ChainEdge r₁) (ex1ChainEdge r₂) := by
  suffices h : ∀ d : ℕ, ∀ (a b : Fin 6), a.1 + d = b.1 →
      ReflTransGen ex1Prec.Adj (ex1ChainEdge a) (ex1ChainEdge b) from
    h (r₂.1 - r₁.1) r₁ r₂ (Nat.add_sub_of_le hle)
  intro d
  induction d with
  | zero =>
    intro a b hab
    have : a = b := Fin.ext (by omega)
    subst this
    exact .refl
  | succ k ih =>
    intro a b hab
    have hmid_lt : a.1 + k < 6 := by omega
    let m : Fin 6 := ⟨a.1 + k, hmid_lt⟩
    have hm1 : a.1 + k = m.1 := rfl
    have hstep_lt : a.1 + k < 5 := by omega
    let ms : Fin 5 := ⟨a.1 + k, hstep_lt⟩
    have h1 : ms.castSucc = m := rfl
    have h2 : ms.succ = b := Fin.ext (by simp [ms]; omega)
    exact (ih a m hm1).tail (h1 ▸ h2 ▸ ex1Prec_chain_step ms)

private lemma ex1_successorEdges_mem {b e : ex1Graph.edgeSet} :
    e ∈ successorEdges ex1Prec b ↔
      e = b ∨
      (∃ r₁ r₂ : Fin 6, ex1ChainRank b.1 = some r₁ ∧ ex1ChainRank e.1 = some r₂ ∧ r₁.1 ≤ r₂.1) := by
  rw [mem_successorEdges_iff]
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail c d _ hcd ih =>
      right
      dsimp only [ex1Prec] at hcd
      cases hrc : ex1ChainRank c.1 with
      | none => rw [hrc] at hcd; exact False.elim hcd
      | some rc =>
        cases hrd : ex1ChainRank d.1 with
        | none => rw [hrc, hrd] at hcd; exact False.elim hcd
        | some rd =>
          simp only [hrc, hrd] at hcd
          rcases ih with rfl | ⟨rb, rc', hrb, hrc', hlt⟩
          · exact ⟨rc, rd, hrc, rfl, by omega⟩
          · rw [hrc'] at hrc; cases hrc
            exact ⟨rb, rd, hrb, rfl, by omega⟩
  · rintro (rfl | ⟨r₁, r₂, hr₁, hr₂, hle⟩)
    · exact .refl
    · obtain rfl := ex1ChainRank_eq_some_iff.mp hr₁
      obtain rfl := ex1ChainRank_eq_some_iff.mp hr₂
      exact ex1Prec_reflTransGen_of_le r₁ r₂ hle

private lemma mem_disassemblyEdges_ex1_iff (Q : Finset (Fin 13)) (e : ex1Graph.edgeSet) :
    e ∈ disassemblyEdges ex1Graph ex1Prec Q ↔
      ∃ u v : Fin 13, ex1Graph.Adj u v ∧ u ∈ Q ∧ v ∉ Q ∧
        (e.1 = s(u, v) ∨ ∃ r₁ r₂ : Fin 6, ex1ChainRank s(u, v) = some r₁ ∧
          ex1ChainRank e.1 = some r₂ ∧ r₁.1 ≤ r₂.1) := by
  rw [mem_disassemblyEdges_iff]
  constructor
  · rintro ⟨b, hb, heb⟩
    obtain ⟨u, v, hbuv, hu, hv⟩ := mem_boundaryEdges_iff.mp hb
    have hadj : ex1Graph.Adj u v := ex1Graph.mem_edgeSet.mp (hbuv ▸ b.2)
    rcases (ex1_successorEdges_mem.mp heb) with rfl | ⟨r₁, r₂, hr₁, hr₂, hle⟩
    · exact ⟨u, v, hadj, hu, hv, Or.inl hbuv⟩
    · exact ⟨u, v, hadj, hu, hv, Or.inr ⟨r₁, r₂, hbuv ▸ hr₁, hr₂, hle⟩⟩
  · rintro ⟨u, v, hadj, hu, hv, hrel⟩
    let b : ex1Graph.edgeSet := ⟨s(u, v), ex1Graph.mem_edgeSet.mpr hadj⟩
    refine ⟨b, mem_boundaryEdges_iff.mpr ⟨u, v, rfl, hu, hv⟩, ex1_successorEdges_mem.mpr ?_⟩
    rcases hrel with he | ⟨r₁, r₂, hr₁, hr₂, hle⟩
    · exact Or.inl (Subtype.ext he)
    · exact Or.inr ⟨r₁, r₂, hr₁, hr₂, hle⟩

private def ex1EdgePairsNat : List (ℕ × ℕ) :=
  [(1, 0), (1, 3), (3, 2), (3, 11), (3, 4), (0, 2), (2, 5), (2, 4), (4, 6), (5, 6),
   (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (10, 12), (11, 1), (12, 1), (10, 4)]

private lemma mem_ex1EdgePairs_iff_nat (u v : Fin 13) :
    (u, v) ∈ ex1EdgePairs ↔ (u.1, v.1) ∈ ex1EdgePairsNat := by
  have h : ∀ a b : Fin 13, ((a, b) ∈ ex1EdgePairs ↔ (a.1, b.1) ∈ ex1EdgePairsNat) := by
    decide
  exact h u v

private def ex1CanonPairsNat : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 3), (1, 11), (1, 12), (2, 3), (2, 4), (2, 5), (3, 4), (3, 11),
   (4, 6), (4, 10), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (10, 12)]

private def ex1DirEdgePairsNat : List (ℕ × ℕ) :=
  ex1EdgePairsNat ++ ex1EdgePairsNat.map Prod.swap

private lemma mem_ex1DirEdgePairsNat_of_adj {u v : Fin 13} (h : ex1Graph.Adj u v) :
    (u.1, v.1) ∈ ex1DirEdgePairsNat := by
  have h' : (u, v) ∈ ex1EdgePairs ∨ (v, u) ∈ ex1EdgePairs := by
    simpa [ex1Graph, ex1AdjBool] using h
  rcases h' with huv | hvu
  · exact List.mem_append_left _ ((mem_ex1EdgePairs_iff_nat u v).mp huv)
  · exact List.mem_append_right _
      (List.mem_map.mpr ⟨(v.1, u.1), (mem_ex1EdgePairs_iff_nat v u).mp hvu, rfl⟩)

private lemma ex1EdgePairsNat_lt :
    ∀ q ∈ ex1EdgePairsNat, q.1 < 13 ∧ q.2 < 13 := by
  have h : ex1EdgePairsNat.all (fun q ↦ decide (q.1 < 13 ∧ q.2 < 13)) = true := by decide
  intro q hq
  simpa using List.all_eq_true.mp h q hq

private lemma adj_of_mem_ex1DirEdgePairsNat {a b : ℕ} (h : (a, b) ∈ ex1DirEdgePairsNat) :
    ∃ ha : a < 13, ∃ hb : b < 13, ex1Graph.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  rcases List.mem_append.mp h with hab | hba
  · obtain ⟨ha, hb⟩ := ex1EdgePairsNat_lt (a, b) hab
    refine ⟨ha, hb, ?_⟩
    simpa [ex1Graph, ex1AdjBool, mem_ex1EdgePairs_iff_nat] using Or.inl hab
  · obtain ⟨⟨x, y⟩, hxy, hswap⟩ := List.mem_map.mp hba
    have ha' : y = a := congrArg Prod.fst hswap
    have hb' : x = b := congrArg Prod.snd hswap
    subst ha' hb'
    obtain ⟨hb, ha⟩ := ex1EdgePairsNat_lt (x, y) hxy
    refine ⟨ha, hb, ?_⟩
    simpa [ex1Graph, ex1AdjBool, mem_ex1EdgePairs_iff_nat] using Or.inr hxy

private def ex1ChainRankNat (u v : ℕ) : Option ℕ :=
  let a := min u v
  let b := max u v
  if a = 4 ∧ b = 10 then some 0
  else if a = 10 ∧ b = 11 then some 1
  else if a = 1 ∧ b = 11 then some 2
  else if a = 1 ∧ b = 3 then some 3
  else if a = 2 ∧ b = 3 then some 4
  else if a = 2 ∧ b = 4 then some 5
  else none

private def ex1PairInGammaNat (QL : List ℕ) (p : ℕ × ℕ) : Bool :=
  ex1DirEdgePairsNat.any fun uv ↦
    QL.contains uv.1 && !(QL.contains uv.2) &&
      (((uv.1 == p.1) && (uv.2 == p.2)) || ((uv.1 == p.2) && (uv.2 == p.1)) ||
        match ex1ChainRankNat uv.1 uv.2, ex1ChainRankNat p.1 p.2 with
        | some r₁, some r₂ => decide (r₁ ≤ r₂)
        | _, _ => false)

private lemma ex1ChainRankNat_eq (u v : Fin 13) :
    ex1ChainRankNat u.1 v.1 = Option.map Fin.val (ex1ChainRank s(u, v)) := by
  have h : ∀ a b : Fin 13, ex1ChainRankNat a.1 b.1 = Option.map Fin.val (ex1ChainRank s(a, b)) :=
    by decide
  exact h u v

private lemma mem_disassemblyEdges_ex1_pair {Q : Finset (Fin 13)} {QL : List ℕ}
    (hQL : ∀ v : Fin 13, v ∈ Q ↔ v.1 ∈ QL) {u v : Fin 13} (hadj : ex1Graph.Adj u v) :
    ⟨s(u, v), ex1Graph.mem_edgeSet.mpr hadj⟩ ∈ disassemblyEdges ex1Graph ex1Prec Q ↔
      ex1PairInGammaNat QL (u.1, v.1) = true := by
  rw [mem_disassemblyEdges_ex1_iff, ex1PairInGammaNat]
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, beq_iff_eq, decide_eq_true_eq, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, ha, hb, hrel⟩
    refine ⟨a.1, b.1, mem_ex1DirEdgePairsNat_of_adj hab, ⟨⟨(hQL a).mp ha, ?_⟩, ?_⟩⟩
    · exact decide_eq_false (fun hba ↦ hb ((hQL b).mpr hba))
    · rcases hrel with he | ⟨r₁, r₂, h1, h2, hle⟩
      · left
        have he' := Sym2.eq_iff.mp he
        rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨congrArg Fin.val h1.symm, congrArg Fin.val h2.symm⟩
        · right; exact ⟨congrArg Fin.val h2.symm, congrArg Fin.val h1.symm⟩
      · right
        rw [ex1ChainRankNat_eq a b, ex1ChainRankNat_eq u v, h1, h2]
        simpa using hle
  · rintro ⟨a, b, hmem, ⟨⟨ha, hb⟩, hrel⟩⟩
    obtain ⟨ha13, hb13, hadj_ab⟩ := adj_of_mem_ex1DirEdgePairsNat hmem
    let fa : Fin 13 := ⟨a, ha13⟩
    let fb : Fin 13 := ⟨b, hb13⟩
    have hbnot : fb ∉ Q := fun hbQ ↦ by
      have hbt : decide (b ∈ QL) = true := decide_eq_true ((hQL fb).mp hbQ)
      rw [hbt] at hb
      exact Bool.false_ne_true hb.symm
    refine ⟨fa, fb, hadj_ab, (hQL fa).mpr ha, hbnot, ?_⟩
    rcases hrel with (⟨h1, h2⟩ | ⟨h1, h2⟩) | hm
    · left; rw [Sym2.eq_iff]; exact Or.inl ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
    · left; rw [Sym2.eq_iff]; exact Or.inr ⟨Fin.ext h2.symm, Fin.ext h1.symm⟩
    · change (match ex1ChainRankNat fa.1 fb.1, ex1ChainRankNat u.1 v.1 with
          | some r₁, some r₂ => decide (r₁ ≤ r₂) | _, _ => false) = true at hm
      rw [ex1ChainRankNat_eq fa fb, ex1ChainRankNat_eq u v] at hm
      cases h1 : ex1ChainRank s(fa, fb) with
      | none => simp [h1] at hm
      | some r₁ =>
        cases h2 : ex1ChainRank s(u, v) with
        | none => simp [h1, h2] at hm
        | some r₂ =>
          have hm' : r₁.1 ≤ r₂.1 := by simpa [h1, h2] using hm
          exact Or.inr ⟨r₁, r₂, rfl, rfl, hm'⟩

private lemma ex1EdgePairsNat_canon :
    ∀ q ∈ ex1EdgePairsNat, (min q.1 q.2, max q.1 q.2) ∈ ex1CanonPairsNat := by
  have h : ex1EdgePairsNat.all
      (fun q ↦ ex1CanonPairsNat.contains (min q.1 q.2, max q.1 q.2)) = true := by decide
  intro q hq
  simpa using List.all_eq_true.mp h q hq

private lemma ex1CanonPairsNat_prop :
    ∀ p ∈ ex1CanonPairsNat, p.1 < p.2 ∧ p.2 < 13 := by
  have h : ex1CanonPairsNat.all (fun p ↦ decide (p.1 < p.2 ∧ p.2 < 13)) = true := by decide
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private lemma ex1_edge_of_pair (e : ex1Graph.edgeSet) :
    ∃ p ∈ ex1CanonPairsNat, e.1 = s(Fin.ofNat 13 p.1, Fin.ofNat 13 p.2) := by
  rcases e with ⟨es, hes⟩
  induction es using Sym2.ind with
  | _ u v =>
    have hadj : ex1Graph.Adj u v := ex1Graph.mem_edgeSet.mp hes
    have h' : (u, v) ∈ ex1EdgePairs ∨ (v, u) ∈ ex1EdgePairs := by
      simpa [ex1Graph, ex1AdjBool] using hadj
    rcases h' with huv | hvu
    · have hnat := (mem_ex1EdgePairs_iff_nat u v).mp huv
      have hcan := ex1EdgePairsNat_canon (u.1, v.1) hnat
      refine ⟨(min u.1 v.1, max u.1 v.1), hcan, ?_⟩
      have hu : Fin.ofNat 13 u.1 = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
      have hv : Fin.ofNat 13 v.1 = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
      dsimp only
      rcases le_total u.1 v.1 with h | h
      · rw [min_eq_left h, max_eq_right h, hu, hv]
      · rw [min_eq_right h, max_eq_left h, hu, hv, Sym2.eq_swap]
    · have hnat := (mem_ex1EdgePairs_iff_nat v u).mp hvu
      have hcan := ex1EdgePairsNat_canon (v.1, u.1) hnat
      refine ⟨(min v.1 u.1, max v.1 u.1), hcan, ?_⟩
      have hu : Fin.ofNat 13 u.1 = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
      have hv : Fin.ofNat 13 v.1 = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
      dsimp only
      rcases le_total v.1 u.1 with h | h
      · rw [min_eq_left h, max_eq_right h, hv, hu, Sym2.eq_swap]
      · rw [min_eq_right h, max_eq_left h, hv, hu]

private lemma ex1CanonPairsNat_sym2_inj {p q : ℕ × ℕ}
    (hp : p ∈ ex1CanonPairsNat) (hq : q ∈ ex1CanonPairsNat)
    (heq : s(Fin.ofNat 13 p.1, Fin.ofNat 13 p.2) = s(Fin.ofNat 13 q.1, Fin.ofNat 13 q.2)) :
    p = q := by
  obtain ⟨hp_lt, hp2⟩ := ex1CanonPairsNat_prop p hp
  obtain ⟨hq_lt, hq2⟩ := ex1CanonPairsNat_prop q hq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' := congrArg Fin.val h1
    have h2' := congrArg Fin.val h2
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (lt_trans hp_lt hp2), Nat.mod_eq_of_lt hp2,
      Nat.mod_eq_of_lt (lt_trans hq_lt hq2), Nat.mod_eq_of_lt hq2] at h1' h2'
    exact Prod.ext h1' h2'
  · have h1' := congrArg Fin.val h1
    have h2' := congrArg Fin.val h2
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (lt_trans hp_lt hp2), Nat.mod_eq_of_lt hp2,
      Nat.mod_eq_of_lt (lt_trans hq_lt hq2), Nat.mod_eq_of_lt hq2] at h1' h2'
    exfalso; omega

private lemma ex1_disassembly_of_list {Q : Finset (Fin 13)} {QL : List ℕ}
    (hQL : ∀ v : Fin 13, v ∈ Q ↔ v.1 ∈ QL)
    (L : List (ℕ × ℕ)) (S : Finset ex1Graph.edgeSet)
    (h1 : ex1CanonPairsNat.filter (ex1PairInGammaNat QL) = L)
    (hSL : ∀ e ∈ S, ∃ q ∈ L, e.1 = s(Fin.ofNat 13 q.1, Fin.ofNat 13 q.2))
    (hLS : ∀ q ∈ L, ∃ e ∈ S, e.1 = s(Fin.ofNat 13 q.1, Fin.ofNat 13 q.2)) :
    disassemblyEdges ex1Graph ex1Prec Q = S := by
  have hL_sub : ∀ q ∈ L, q ∈ ex1CanonPairsNat := fun q hq ↦ (List.mem_filter.mp (h1 ▸ hq)).1
  ext e
  obtain ⟨p, hp_mem, hep⟩ := ex1_edge_of_pair e
  obtain ⟨hp12, hp213⟩ := ex1CanonPairsNat_prop p hp_mem
  have hp_adj : ex1Graph.Adj (Fin.ofNat 13 p.1) (Fin.ofNat 13 p.2) :=
    ex1Graph.mem_edgeSet.mp (hep ▸ e.2)
  have he_eq : e = ⟨s(Fin.ofNat 13 p.1, Fin.ofNat 13 p.2), ex1Graph.mem_edgeSet.mpr hp_adj⟩ :=
    Subtype.ext hep
  have hp_val1 : (Fin.ofNat 13 p.1).1 = p.1 := by
    simp [Nat.mod_eq_of_lt (lt_trans hp12 hp213)]
  have hp_val2 : (Fin.ofNat 13 p.2).1 = p.2 := by
    simp [Nat.mod_eq_of_lt hp213]
  have hp_iff : ex1PairInGammaNat QL p = true ↔ p ∈ L := by
    rw [← h1, List.mem_filter]
    exact ⟨fun h ↦ ⟨hp_mem, h⟩, fun h ↦ h.2⟩
  rw [he_eq, mem_disassemblyEdges_ex1_pair hQL hp_adj, hp_val1, hp_val2, hp_iff]
  constructor
  · intro hpL
    obtain ⟨e', he', he'p⟩ := hLS p hpL
    rwa [show ⟨s(Fin.ofNat 13 p.1, Fin.ofNat 13 p.2), ex1Graph.mem_edgeSet.mpr hp_adj⟩ = e'
      from Subtype.ext he'p.symm]
  · intro heS
    obtain ⟨q, hqL, heq⟩ := hSL _ heS
    exact (ex1CanonPairsNat_sym2_inj hp_mem (hL_sub q hqL) heq) ▸ hqL

private lemma ex1_extra_of_list {X Y : Finset (Fin 13)} {XL YL : List ℕ}
    (hXL : ∀ v : Fin 13, v ∈ X ↔ v.1 ∈ XL)
    (hYL : ∀ v : Fin 13, v ∈ Y ↔ v.1 ∈ YL)
    (L : List (ℕ × ℕ)) (S : Finset ex1Graph.edgeSet)
    (h1 : ex1CanonPairsNat.filter (fun p ↦ ex1PairInGammaNat XL p && !(ex1PairInGammaNat YL p)) = L)
    (hSL : ∀ e ∈ S, ∃ q ∈ L, e.1 = s(Fin.ofNat 13 q.1, Fin.ofNat 13 q.2))
    (hLS : ∀ q ∈ L, ∃ e ∈ S, e.1 = s(Fin.ofNat 13 q.1, Fin.ofNat 13 q.2)) :
    extraDisassemblyEdges ex1Graph ex1Prec X Y = S := by
  have hL_sub : ∀ q ∈ L, q ∈ ex1CanonPairsNat := fun q hq ↦ (List.mem_filter.mp (h1 ▸ hq)).1
  ext e
  obtain ⟨p, hp_mem, hep⟩ := ex1_edge_of_pair e
  obtain ⟨hp12, hp213⟩ := ex1CanonPairsNat_prop p hp_mem
  have hp_adj : ex1Graph.Adj (Fin.ofNat 13 p.1) (Fin.ofNat 13 p.2) :=
    ex1Graph.mem_edgeSet.mp (hep ▸ e.2)
  have he_eq : e = ⟨s(Fin.ofNat 13 p.1, Fin.ofNat 13 p.2), ex1Graph.mem_edgeSet.mpr hp_adj⟩ :=
    Subtype.ext hep
  have hp_val1 : (Fin.ofNat 13 p.1).1 = p.1 := by
    simp [Nat.mod_eq_of_lt (lt_trans hp12 hp213)]
  have hp_val2 : (Fin.ofNat 13 p.2).1 = p.2 := by
    simp [Nat.mod_eq_of_lt hp213]
  have hp_iff :
      (ex1PairInGammaNat XL p = true ∧ ¬ ex1PairInGammaNat YL p = true) ↔ p ∈ L := by
    rw [← h1, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hp_mem, hx, Bool.eq_false_iff.mpr hy⟩,
      fun ⟨_, hx, hy⟩ ↦ ⟨hx, by rw [hy]; decide⟩⟩
  rw [he_eq, mem_extraDisassemblyEdges_iff, mem_disassemblyEdges_ex1_pair hXL hp_adj,
    mem_disassemblyEdges_ex1_pair hYL hp_adj, hp_val1, hp_val2, hp_iff]
  constructor
  · intro hpL
    obtain ⟨e', he', he'p⟩ := hLS p hpL
    rwa [show ⟨s(Fin.ofNat 13 p.1, Fin.ofNat 13 p.2), ex1Graph.mem_edgeSet.mpr hp_adj⟩ = e'
      from Subtype.ext he'p.symm]
  · intro heS
    obtain ⟨q, hqL, heq⟩ := hSL _ heS
    exact (ex1CanonPairsNat_sym2_inj hp_mem (hL_sub q hqL) heq) ▸ hqL

private lemma ex1_mem_list_of_cycle0 (v : Fin 13) : v ∈ ex1Cycle 0 ↔ v.1 ∈ [0, 1, 2, 3] := by
  fin_cases v <;> decide

private lemma ex1_mem_list_of_cycle1 (v : Fin 13) :
    v ∈ ex1Cycle 1 ↔ v.1 ∈ [1, 10, 11, 12] := by
  fin_cases v <;> decide

private lemma ex1_mem_list_of_cycle2 (v : Fin 13) : v ∈ ex1Cycle 2 ↔ v.1 ∈ [8, 9, 10] := by
  fin_cases v <;> decide

private lemma ex1_mem_list_of_cycle3 (v : Fin 13) : v ∈ ex1Cycle 3 ↔ v.1 ∈ [6, 7, 8] := by
  fin_cases v <;> decide

private lemma ex1_mem_list_of_cycle4 (v : Fin 13) : v ∈ ex1Cycle 4 ↔ v.1 ∈ [2, 4, 5, 6] := by
  fin_cases v <;> decide

private lemma ex1_mem_list_inter01 (v : Fin 13) : v ∈ ex1Cycle 0 ∩ ex1Cycle 1 ↔ v.1 ∈ [1] := by
  fin_cases v <;> decide

private lemma ex1_mem_list_inter12 (v : Fin 13) : v ∈ ex1Cycle 1 ∩ ex1Cycle 2 ↔ v.1 ∈ [10] := by
  fin_cases v <;> decide

private lemma ex1_mem_list_inter23 (v : Fin 13) : v ∈ ex1Cycle 2 ∩ ex1Cycle 3 ↔ v.1 ∈ [8] := by
  fin_cases v <;> decide

private lemma ex1_mem_list_inter34 (v : Fin 13) : v ∈ ex1Cycle 3 ∩ ex1Cycle 4 ↔ v.1 ∈ [6] := by
  fin_cases v <;> decide

private lemma ex1_mem_list_inter04 (v : Fin 13) : v ∈ ex1Cycle 0 ∩ ex1Cycle 4 ↔ v.1 ∈ [2] := by
  fin_cases v <;> decide

private lemma ex1_mem_list_sdiff04 (v : Fin 13) :
    v ∈ ex1Cycle 0 \ ex1Cycle 4 ↔ v.1 ∈ [0, 1, 3] := by
  fin_cases v <;> decide

/-- Exact disassembly set `Γ(ex1Cycle 0)`:
`{{2,12}, {2,13}, {2,4}, {3,4}, {3,5}, {3,6}, {4,5}, {4,12}}`. -/
theorem disassemblyEdges_ex1_Qi :
    disassemblyEdges ex1Graph ex1Prec (ex1Cycle 0) =
      {ex1E_2_12, ex1E_2_13, ex1E_2_4, ex1E_3_4, ex1E_3_5, ex1E_3_6, ex1E_4_5, ex1E_4_12} :=
  ex1_disassembly_of_list ex1_mem_list_of_cycle0
    [(1,3),(1,11),(1,12),(2,3),(2,4),(2,5),(3,4),(3,11)] _
    (by decide)
    (fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(1,11), by simp, rfl⟩
      · exact ⟨(1,12), by simp, rfl⟩
      · exact ⟨(1,3), by simp, rfl⟩
      · exact ⟨(2,3), by simp, rfl⟩
      · exact ⟨(2,4), by simp, rfl⟩
      · exact ⟨(2,5), by simp, rfl⟩
      · exact ⟨(3,4), by simp, rfl⟩
      · exact ⟨(3,11), by simp, rfl⟩)
    (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨ex1E_2_4, by simp, rfl⟩
      · exact ⟨ex1E_2_12, by simp, rfl⟩
      · exact ⟨ex1E_2_13, by simp, rfl⟩
      · exact ⟨ex1E_3_4, by simp, rfl⟩
      · exact ⟨ex1E_3_5, by simp, rfl⟩
      · exact ⟨ex1E_3_6, by simp, rfl⟩
      · exact ⟨ex1E_4_5, by simp, rfl⟩
      · exact ⟨ex1E_4_12, by simp, rfl⟩)

/-- Exact disassembly set `Γ(ex1Cycle 1)`:
`{{1,2}, {10,11}, {4,12}, {5,11}, {11,12}, {2,12}, {2,4}, {3,4}, {3,5}}`. -/
theorem disassemblyEdges_ex1_Qnext :
    disassemblyEdges ex1Graph ex1Prec (ex1Cycle 1) =
      {ex1E_1_2, ex1E_10_11, ex1E_4_12, ex1E_5_11, ex1E_11_12, ex1E_2_12, ex1E_2_4,
        ex1E_3_4, ex1E_3_5} :=
  ex1_disassembly_of_list ex1_mem_list_of_cycle1
    [(0,1),(1,3),(1,11),(2,3),(2,4),(3,11),(4,10),(9,10),(10,11)] _
    (by decide)
    (fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(0,1), by simp, rfl⟩
      · exact ⟨(9,10), by simp, rfl⟩
      · exact ⟨(3,11), by simp, rfl⟩
      · exact ⟨(4,10), by simp, rfl⟩
      · exact ⟨(10,11), by simp, rfl⟩
      · exact ⟨(1,11), by simp, rfl⟩
      · exact ⟨(1,3), by simp, rfl⟩
      · exact ⟨(2,3), by simp, rfl⟩
      · exact ⟨(2,4), by simp, rfl⟩)
    (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨ex1E_1_2, by simp, rfl⟩
      · exact ⟨ex1E_2_4, by simp, rfl⟩
      · exact ⟨ex1E_2_12, by simp, rfl⟩
      · exact ⟨ex1E_3_4, by simp, rfl⟩
      · exact ⟨ex1E_3_5, by simp, rfl⟩
      · exact ⟨ex1E_4_12, by simp, rfl⟩
      · exact ⟨ex1E_5_11, by simp, rfl⟩
      · exact ⟨ex1E_10_11, by simp, rfl⟩
      · exact ⟨ex1E_11_12, by simp, rfl⟩)

/-- Exact disassembly set `Γ(ex1Cycle 4)`:
`{{1,3}, {4,5}, {7,8}, {5,11}, {11,12}, {2,12}, {2,4}, {3,4}, {3,5}}`. -/
theorem disassemblyEdges_ex1_Qprev :
    disassemblyEdges ex1Graph ex1Prec (ex1Cycle 4) =
      {ex1E_1_3, ex1E_4_5, ex1E_7_8, ex1E_5_11, ex1E_11_12, ex1E_2_12, ex1E_2_4,
        ex1E_3_4, ex1E_3_5} :=
  ex1_disassembly_of_list ex1_mem_list_of_cycle4
    [(0,2),(1,3),(1,11),(2,3),(2,4),(3,4),(4,10),(6,7),(10,11)] _
    (by decide)
    (fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(0,2), by simp, rfl⟩
      · exact ⟨(3,4), by simp, rfl⟩
      · exact ⟨(6,7), by simp, rfl⟩
      · exact ⟨(4,10), by simp, rfl⟩
      · exact ⟨(10,11), by simp, rfl⟩
      · exact ⟨(1,11), by simp, rfl⟩
      · exact ⟨(1,3), by simp, rfl⟩
      · exact ⟨(2,3), by simp, rfl⟩
      · exact ⟨(2,4), by simp, rfl⟩)
    (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨ex1E_1_3, by simp, rfl⟩
      · exact ⟨ex1E_2_4, by simp, rfl⟩
      · exact ⟨ex1E_2_12, by simp, rfl⟩
      · exact ⟨ex1E_3_4, by simp, rfl⟩
      · exact ⟨ex1E_3_5, by simp, rfl⟩
      · exact ⟨ex1E_4_5, by simp, rfl⟩
      · exact ⟨ex1E_5_11, by simp, rfl⟩
      · exact ⟨ex1E_7_8, by simp, rfl⟩
      · exact ⟨ex1E_11_12, by simp, rfl⟩)

/-- Exact disassembly set `Γ(ex1Cycle 0 ∩ ex1Cycle 4)`:
`{{1,3}, {3,4}, {3,5}, {3,6}}`. -/
theorem disassemblyEdges_ex1_inter_prev :
    disassemblyEdges ex1Graph ex1Prec (ex1Cycle 0 ∩ ex1Cycle 4) =
      {ex1E_1_3, ex1E_3_4, ex1E_3_5, ex1E_3_6} :=
  ex1_disassembly_of_list ex1_mem_list_inter04 [(0,2),(2,3),(2,4),(2,5)] _
    (by decide)
    (fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨(0,2), by simp, rfl⟩
      · exact ⟨(2,3), by simp, rfl⟩
      · exact ⟨(2,4), by simp, rfl⟩
      · exact ⟨(2,5), by simp, rfl⟩)
    (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨ex1E_1_3, by simp, rfl⟩
      · exact ⟨ex1E_3_4, by simp, rfl⟩
      · exact ⟨ex1E_3_5, by simp, rfl⟩
      · exact ⟨ex1E_3_6, by simp, rfl⟩)

/-- Exact disassembly set `Γ(ex1Cycle 0 \ ex1Cycle 4)`:
`{{1,3}, {2,12}, {2,13}, {2,4}, {3,4}, {3,5}, {4,5}, {4,12}}`. -/
theorem disassemblyEdges_ex1_sdiff_prev :
    disassemblyEdges ex1Graph ex1Prec (ex1Cycle 0 \ ex1Cycle 4) =
      {ex1E_1_3, ex1E_2_12, ex1E_2_13, ex1E_2_4, ex1E_3_4, ex1E_3_5, ex1E_4_5, ex1E_4_12} :=
  ex1_disassembly_of_list ex1_mem_list_sdiff04
    [(0,2),(1,3),(1,11),(1,12),(2,3),(2,4),(3,4),(3,11)] _
    (by decide)
    (fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(0,2), by simp, rfl⟩
      · exact ⟨(1,11), by simp, rfl⟩
      · exact ⟨(1,12), by simp, rfl⟩
      · exact ⟨(1,3), by simp, rfl⟩
      · exact ⟨(2,3), by simp, rfl⟩
      · exact ⟨(2,4), by simp, rfl⟩
      · exact ⟨(3,4), by simp, rfl⟩
      · exact ⟨(3,11), by simp, rfl⟩)
    (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨ex1E_1_3, by simp, rfl⟩
      · exact ⟨ex1E_2_4, by simp, rfl⟩
      · exact ⟨ex1E_2_12, by simp, rfl⟩
      · exact ⟨ex1E_2_13, by simp, rfl⟩
      · exact ⟨ex1E_3_4, by simp, rfl⟩
      · exact ⟨ex1E_3_5, by simp, rfl⟩
      · exact ⟨ex1E_4_5, by simp, rfl⟩
      · exact ⟨ex1E_4_12, by simp, rfl⟩)

/-- Exact relative disassembly set `F(ex1Cycle 0 ∩ ex1Cycle 1, ex1Cycle 1) = {{2,13}}`. -/
theorem extraDisassemblyEdges_ex1_inter_next_right :
    extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 0 ∩ ex1Cycle 1) (ex1Cycle 1) =
      {ex1E_2_13} :=
  ex1_extra_of_list ex1_mem_list_inter01 ex1_mem_list_of_cycle1 [(1,12)] _
    (by decide)
    (fun e he ↦ ⟨(1,12), List.mem_singleton.mpr rfl, by
      rw [Finset.mem_singleton.mp he]; rfl⟩)
    (fun q hq ↦ ⟨ex1E_2_13, Finset.mem_singleton_self _, by
      rw [List.mem_singleton.mp hq]; rfl⟩)

/-- Exact relative disassembly set `F(ex1Cycle 0 ∩ ex1Cycle 4, ex1Cycle 0) = {{1,3}}`. -/
theorem extraDisassemblyEdges_ex1_inter_prev_left :
    extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 0 ∩ ex1Cycle 4) (ex1Cycle 0) =
      {ex1E_1_3} :=
  ex1_extra_of_list ex1_mem_list_inter04 ex1_mem_list_of_cycle0 [(0,2)] _
    (by decide)
    (fun e he ↦ ⟨(0,2), List.mem_singleton.mpr rfl, by
      rw [Finset.mem_singleton.mp he]; rfl⟩)
    (fun q hq ↦ ⟨ex1E_1_3, Finset.mem_singleton_self _, by
      rw [List.mem_singleton.mp hq]; rfl⟩)

/-- Exact relative disassembly set `F(ex1Cycle 0 ∩ ex1Cycle 4, ex1Cycle 4) = {{3,6}}`. -/
theorem extraDisassemblyEdges_ex1_inter_prev_right :
    extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 0 ∩ ex1Cycle 4) (ex1Cycle 4) =
      {ex1E_3_6} :=
  ex1_extra_of_list ex1_mem_list_inter04 ex1_mem_list_of_cycle4 [(2,5)] _
    (by decide)
    (fun e he ↦ ⟨(2,5), List.mem_singleton.mpr rfl, by
      rw [Finset.mem_singleton.mp he]; rfl⟩)
    (fun q hq ↦ ⟨ex1E_3_6, Finset.mem_singleton_self _, by
      rw [List.mem_singleton.mp hq]; rfl⟩)

/-- Explicit feasible fractional `LPM` solution on `(ex1Graph, ex1Prec)` supported at `1/2` on
the 5-LRU cycle `ex1Cycle` and on the residual vertex subsets `{0, 3}`, `{4, 5}`, `{7}`, `{9}`,
`{11, 12}` with weight `1/2`. -/
noncomputable def ex1CycleLPMVec : Finset (Fin 13) → ℝ := fun Q ↦
  if Q ∈ ({ex1Cycle 0, ex1Cycle 1, ex1Cycle 2, ex1Cycle 3, ex1Cycle 4,
      {0, 3}, {4, 5}, {7}, {9}, {11, 12}} : Finset (Finset (Fin 13)))
  then (1 / 2 : ℝ) else 0

private def ex1SupportSet : Finset (Finset (Fin 13)) :=
  {ex1Cycle 0, ex1Cycle 1, ex1Cycle 2, ex1Cycle 3, ex1Cycle 4,
    {0, 3}, {4, 5}, {7}, {9}, {11, 12}}

/-- `ex1CycleLPMVec` is `LPM`-feasible and contains every LRU of `ex1Cycle` in its support. -/
theorem isLPMFeasible_ex1CycleLPMVec :
    IsLPMFeasible ex1CycleLPMVec ∧ ∀ j : Fin 5, ex1Cycle j ∈ lpmSupport ex1CycleLPMVec := by
  have hfeas : IsLPMFeasible ex1CycleLPMVec := by
    rw [isLPMFeasible_iff]
    refine ⟨fun v ↦ ?_, fun Q ↦ ?_⟩
    · have hsub : ∀ Q ∈ (Finset.univ : Finset (Finset (Fin 13))),
          Q ∉ ex1SupportSet → (if v ∈ Q then ex1CycleLPMVec Q else 0) = 0 := by
        intro Q _ hQ
        simp [ex1CycleLPMVec, show Q ∉ ({ex1Cycle 0, ex1Cycle 1, ex1Cycle 2, ex1Cycle 3,
          ex1Cycle 4, {0, 3}, {4, 5}, {7}, {9}, {11, 12}} : Finset (Finset (Fin 13))) from hQ]
      rw [← Finset.sum_subset (Finset.subset_univ ex1SupportSet) hsub]
      have hconst : ∀ Q ∈ ex1SupportSet,
          (if v ∈ Q then ex1CycleLPMVec Q else 0) =
            (if v ∈ Q then (1 / 2 : ℝ) else 0) := fun Q hQ ↦ by
        simp only [ex1CycleLPMVec, ex1SupportSet] at hQ ⊢
        simp [hQ]
      rw [Finset.sum_congr rfl hconst]
      have hcnt : (ex1SupportSet.filter (fun Q ↦ v ∈ Q)).card = 2 := by
        clear hsub hconst
        fin_cases v <;> decide
      have hsum_cnt : ∑ Q ∈ ex1SupportSet, (if v ∈ Q then (1 / 2 : ℝ) else 0) =
          ((ex1SupportSet.filter (fun Q ↦ v ∈ Q)).card : ℝ) * (1 / 2 : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_cnt, hcnt]
      norm_num
    · simp only [ex1CycleLPMVec]; split_ifs <;> norm_num
  refine ⟨hfeas, fun j ↦ ?_⟩
  rw [mem_lpmSupport_iff]
  simp only [ex1CycleLPMVec]
  fin_cases j <;> simp

private lemma ex1_extra_Qnext_Qi :
    extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 0 ∩ ex1Cycle 1) (ex1Cycle 0) =
      {ex1E_1_2} :=
  ex1_extra_of_list ex1_mem_list_inter01 ex1_mem_list_of_cycle0 [(0,1)] _
    (by decide)
    (fun e he ↦ ⟨(0,1), List.mem_singleton.mpr rfl, by
      rw [Finset.mem_singleton.mp he]; rfl⟩)
    (fun q hq ↦ ⟨ex1E_1_2, Finset.mem_singleton_self _, by
      rw [List.mem_singleton.mp hq]; rfl⟩)

private lemma ex1_extra_cycle_costs (j : Fin 5) :
    cycleSplitWeight ex1Graph ex1Prec (fun _ ↦ (1 : ℝ)) ex1Cycle j = 1 ∧
      cycleSplitWeight ex1Graph ex1Prec (fun _ ↦ (1 : ℝ)) ex1Cycle 0 ≤
        cycleSplitWeight ex1Graph ex1Prec (fun _ ↦ (1 : ℝ)) ex1Cycle j := by
  have hc0 : extraDisassemblyCost ex1Graph ex1Prec (fun _ ↦ (1 : ℝ))
      (ex1Cycle 0 ∩ ex1Cycle 1) (ex1Cycle 0) = 1 := by
    rw [extraDisassemblyCost_def, ex1_extra_Qnext_Qi, Finset.sum_singleton]
  have hc0p : extraDisassemblyCost ex1Graph ex1Prec (fun _ ↦ (1 : ℝ))
      (ex1Cycle 0 ∩ ex1Cycle 4) (ex1Cycle 0) = 1 := by
    rw [extraDisassemblyCost_def, extraDisassemblyEdges_ex1_inter_prev_left, Finset.sum_singleton]
  have hc1n : extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 1 ∩ ex1Cycle 2) (ex1Cycle 1) =
      {ex1E_11_13} :=
    ex1_extra_of_list ex1_mem_list_inter12 ex1_mem_list_of_cycle1 [(10,12)] _
      (by decide)
      (fun e he ↦ ⟨(10,12), List.mem_singleton.mpr rfl, by
        rw [Finset.mem_singleton.mp he]; rfl⟩)
      (fun q hq ↦ ⟨ex1E_11_13, Finset.mem_singleton_self _, by
        rw [List.mem_singleton.mp hq]; rfl⟩)
  have hc1p : extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 1 ∩ ex1Cycle 0) (ex1Cycle 1) =
      {ex1E_2_13} := by
    simpa [Finset.inter_comm] using extraDisassemblyEdges_ex1_inter_next_right
  have hc2n : extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 2 ∩ ex1Cycle 3) (ex1Cycle 2) =
      {ex1E_9_10} :=
    ex1_extra_of_list ex1_mem_list_inter23 ex1_mem_list_of_cycle2 [(8,9)] _
      (by decide)
      (fun e he ↦ ⟨(8,9), List.mem_singleton.mpr rfl, by
        rw [Finset.mem_singleton.mp he]; rfl⟩)
      (fun q hq ↦ ⟨ex1E_9_10, Finset.mem_singleton_self _, by
        rw [List.mem_singleton.mp hq]; rfl⟩)
  have hc2p : extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 2 ∩ ex1Cycle 1) (ex1Cycle 2) =
      {ex1E_10_11} :=
    ex1_extra_of_list (fun v ↦ by rw [Finset.inter_comm]; exact ex1_mem_list_inter12 v)
      ex1_mem_list_of_cycle2 [(9,10)] _
      (by decide)
      (fun e he ↦ ⟨(9,10), List.mem_singleton.mpr rfl, by
        rw [Finset.mem_singleton.mp he]; rfl⟩)
      (fun q hq ↦ ⟨ex1E_10_11, Finset.mem_singleton_self _, by
        rw [List.mem_singleton.mp hq]; rfl⟩)
  have hc3n : extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 3 ∩ ex1Cycle 4) (ex1Cycle 3) =
      {ex1E_7_8} :=
    ex1_extra_of_list ex1_mem_list_inter34 ex1_mem_list_of_cycle3
      [(6,7)] _ (by decide)
      (fun e he ↦ ⟨(6,7), List.mem_singleton.mpr rfl, by
        rw [Finset.mem_singleton.mp he]; rfl⟩)
      (fun q hq ↦ ⟨ex1E_7_8, Finset.mem_singleton_self _, by
        rw [List.mem_singleton.mp hq]; rfl⟩)
  have hc3p : extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 3 ∩ ex1Cycle 2) (ex1Cycle 3) =
      {ex1E_8_9} :=
    ex1_extra_of_list (fun v ↦ by rw [Finset.inter_comm]; exact ex1_mem_list_inter23 v)
      ex1_mem_list_of_cycle3 [(7,8)] _ (by decide)
      (fun e he ↦ ⟨(7,8), List.mem_singleton.mpr rfl, by
        rw [Finset.mem_singleton.mp he]; rfl⟩)
      (fun q hq ↦ ⟨ex1E_8_9, Finset.mem_singleton_self _, by
        rw [List.mem_singleton.mp hq]; rfl⟩)
  have hc4n : extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 4 ∩ ex1Cycle 0) (ex1Cycle 4) =
      {ex1E_3_6} := by
    simpa [Finset.inter_comm] using extraDisassemblyEdges_ex1_inter_prev_right
  have hc4p : extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 4 ∩ ex1Cycle 3) (ex1Cycle 4) =
      {ex1E_5_7, ex1E_6_7} :=
    ex1_extra_of_list (fun v ↦ by rw [Finset.inter_comm]; exact ex1_mem_list_inter34 v)
      ex1_mem_list_of_cycle4 [(4,6),(5,6)] _ (by decide)
      (fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact ⟨(4,6), by simp, rfl⟩
        · exact ⟨(5,6), by simp, rfl⟩)
      (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨ex1E_5_7, by simp, rfl⟩
        · exact ⟨ex1E_6_7, by simp, rfl⟩)
  have hmin0 : cycleSplitWeight ex1Graph ex1Prec (fun _ ↦ 1) ex1Cycle 0 = 1 := by
    rw [cycleSplitWeight_def]
    simp only [cycNext_eq_add_one, cycPrev_eq_sub_one, Fin.reduceAdd, Fin.reduceSub]
    rw [hc0, hc0p, min_self]
  fin_cases j
  · exact ⟨hmin0, le_of_eq rfl⟩
  · have h1 : cycleSplitWeight ex1Graph ex1Prec (fun _ ↦ 1) ex1Cycle 1 = 1 := by
      rw [cycleSplitWeight_def]
      simp only [cycNext_eq_add_one, cycPrev_eq_sub_one, Fin.reduceAdd, Fin.reduceSub,
        extraDisassemblyCost_def]
      rw [hc1n, hc1p, Finset.sum_singleton, Finset.sum_singleton, min_self]
    exact ⟨h1, by change cycleSplitWeight _ _ _ _ 0 ≤ cycleSplitWeight _ _ _ _ 1; rw [hmin0, h1]⟩
  · have h2 : cycleSplitWeight ex1Graph ex1Prec (fun _ ↦ 1) ex1Cycle 2 = 1 := by
      rw [cycleSplitWeight_def]
      simp only [cycNext_eq_add_one, cycPrev_eq_sub_one, Fin.reduceAdd, Fin.reduceSub,
        extraDisassemblyCost_def]
      rw [hc2n, hc2p, Finset.sum_singleton, Finset.sum_singleton, min_self]
    exact ⟨h2, by change cycleSplitWeight _ _ _ _ 0 ≤ cycleSplitWeight _ _ _ _ 2; rw [hmin0, h2]⟩
  · have h3 : cycleSplitWeight ex1Graph ex1Prec (fun _ ↦ 1) ex1Cycle 3 = 1 := by
      rw [cycleSplitWeight_def]
      simp only [cycNext_eq_add_one, cycPrev_eq_sub_one, Fin.reduceAdd, Fin.reduceSub,
        extraDisassemblyCost_def]
      rw [hc3n, hc3p, Finset.sum_singleton, Finset.sum_singleton, min_self]
    exact ⟨h3, by change cycleSplitWeight _ _ _ _ 0 ≤ cycleSplitWeight _ _ _ _ 3; rw [hmin0, h3]⟩
  · have h4 : cycleSplitWeight ex1Graph ex1Prec (fun _ ↦ 1) ex1Cycle 4 = 1 := by
      rw [cycleSplitWeight_def]
      simp only [cycNext_eq_add_one, cycPrev_eq_sub_one, Fin.reduceAdd, Fin.reduceSub,
        extraDisassemblyCost_def]
      have hcard : ({ex1E_5_7, ex1E_6_7} : Finset ex1Graph.edgeSet).card = 2 := by
        rw [Finset.card_pair (by
          intro h
          have hv := congrArg Subtype.val h
          simp [ex1E_5_7, ex1E_6_7, mkEx1Edge] at hv)]
      rw [hc4n, hc4p, Finset.sum_singleton, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      norm_num
    exact ⟨h4, by change cycleSplitWeight _ _ _ _ 0 ≤ cycleSplitWeight _ _ _ _ 4; rw [hmin0, h4]⟩

/-- Splitting `ex1Cycle 0` along `ex1Cycle 1` into `ex1Cycle 0 ∩ ex1Cycle 1` and
`ex1Cycle 0 \ ex1Cycle 1` under unit edge weights `w ≡ 1` produces a feasible `LPM` solution with
strictly smaller objective than `ex1CycleLPMVec`. -/
theorem exists_ex1_split_next_lt {ell : Fin 13 → ℝ} (hell : ∀ v, 0 < ell v)
    {lam : Finset (Fin 13) → ℝ} (hlam : IsFailureRateFn lam) :
    ∃ x' : Finset (Fin 13) → ℝ, IsLPMFeasible x' ∧ x' (ex1Cycle 0) = 0 ∧
      lpmObj ex1Graph ex1Prec (fun _ ↦ 1) ell lam x' <
        lpmObj ex1Graph ex1Prec (fun _ ↦ 1) ell lam ex1CycleLPMVec := by
  exact exists_lpmObj_lt_of_isLRUCycle_disjoint_at isAdjacentEdgePrecedence_ex1
    (fun _ ↦ zero_le_one) hell hlam isLPMFeasible_ex1CycleLPMVec.1 isLRUCycle_ex1Cycle.1
    isLPMFeasible_ex1CycleLPMVec.2 (fun j ↦ (ex1_extra_cycle_costs j).2)
    (isLRUCycle_ex1Cycle.2 0)

/-- Splitting `ex1Cycle 0` along `ex1Cycle 4` into `ex1Cycle 0 ∩ ex1Cycle 4` and
`ex1Cycle 0 \ ex1Cycle 4` under unit edge weights `w ≡ 1` produces a feasible `LPM` solution with
weight `1 / 2` on both split pieces and strictly smaller objective than `ex1CycleLPMVec`. -/
theorem exists_ex1_split_prev_lt {ell : Fin 13 → ℝ} (hell : ∀ v, 0 < ell v)
    {lam : Finset (Fin 13) → ℝ} (hlam : IsFailureRateFn lam) :
    ∃ x' : Finset (Fin 13) → ℝ, IsLPMFeasible x' ∧ x' (ex1Cycle 0) = 0 ∧
      x' (ex1Cycle 0 ∩ ex1Cycle 4) = 1 / 2 ∧ x' (ex1Cycle 0 \ ex1Cycle 4) = 1 / 2 ∧
      lpmObj ex1Graph ex1Prec (fun _ ↦ 1) ell lam x' <
        lpmObj ex1Graph ex1Prec (fun _ ↦ 1) ell lam ex1CycleLPMVec := by
  let Qi := ex1Cycle 0
  let P₁ := Qi ∩ ex1Cycle 4
  let P₂ := Qi \ ex1Cycle 4
  let w : ex1Graph.edgeSet → ℝ := fun _ ↦ 1
  have hw0 : disassemblyCost ex1Graph ex1Prec w P₁ ≤ disassemblyCost ex1Graph ex1Prec w Qi := by
    rw [disassemblyCost_def, disassemblyCost_def, disassemblyEdges_ex1_inter_prev,
      disassemblyEdges_ex1_Qi]
    have hc1 : ({ex1E_1_3, ex1E_3_4, ex1E_3_5, ex1E_3_6} : Finset ex1Graph.edgeSet).card = 4 := by
      decide
    have hc0 : ({ex1E_2_12, ex1E_2_13, ex1E_2_4, ex1E_3_4, ex1E_3_5, ex1E_3_6, ex1E_4_5,
        ex1E_4_12} : Finset ex1Graph.edgeSet).card = 8 := by decide
    simp only [w, Finset.sum_const, nsmul_eq_mul, mul_one, hc1, hc0]
    norm_num
  have hw1 : disassemblyCost ex1Graph ex1Prec w P₂ ≤ disassemblyCost ex1Graph ex1Prec w Qi := by
    rw [disassemblyCost_def, disassemblyCost_def, disassemblyEdges_ex1_sdiff_prev,
      disassemblyEdges_ex1_Qi]
    have hc2 : ({ex1E_1_3, ex1E_2_12, ex1E_2_13, ex1E_2_4, ex1E_3_4, ex1E_3_5, ex1E_4_5,
        ex1E_4_12} : Finset ex1Graph.edgeSet).card = 8 := by decide
    have hc0 : ({ex1E_2_12, ex1E_2_13, ex1E_2_4, ex1E_3_4, ex1E_3_5, ex1E_3_6, ex1E_4_5,
        ex1E_4_12} : Finset ex1Graph.edgeSet).card = 8 := by decide
    simp only [w, Finset.sum_const, nsmul_eq_mul, mul_one, hc2, hc0]
    norm_num
  have hP₁_ne : P₁.Nonempty := ⟨2, by decide⟩
  have hP₂_ne : P₂.Nonempty := ⟨0, by decide⟩
  have hdisj : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion : P₁ ∪ P₂ = Qi := by ext x; simp [P₁, P₂]
  have hlam_sup : lam P₁ + lam P₂ ≤ lam Qi := by
    have hs := hlam.superadditive hdisj
    rwa [hunion] at hs
  have hell1 : ∑ u ∈ P₁, ell u < ∑ u ∈ Qi, ell u :=
    Finset.sum_lt_sum_of_subset Finset.inter_subset_left (show (0 : Fin 13) ∈ Qi by decide)
      (by decide) (hell 0) (fun u _ _ ↦ (hell u).le)
  have hell2 : ∑ u ∈ P₂, ell u < ∑ u ∈ Qi, ell u :=
    Finset.sum_lt_sum_of_subset Finset.sdiff_subset (show (2 : Fin 13) ∈ Qi by decide)
      (by decide) (hell 2) (fun u _ _ ↦ (hell u).le)
  have hlru_lt : lruCost ex1Graph ex1Prec w ell lam P₁ + lruCost ex1Graph ex1Prec w ell lam P₂ <
      lruCost ex1Graph ex1Prec w ell lam Qi := by
    have hc1 : lruCost ex1Graph ex1Prec w ell lam P₁ <
        lam P₁ * (disassemblyCost ex1Graph ex1Prec w Qi + ∑ u ∈ Qi, ell u) :=
      mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt hw0 hell1) (hlam.pos_of_nonempty hP₁_ne)
    have hc2 : lruCost ex1Graph ex1Prec w ell lam P₂ <
        lam P₂ * (disassemblyCost ex1Graph ex1Prec w Qi + ∑ u ∈ Qi, ell u) :=
      mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt hw1 hell2) (hlam.pos_of_nonempty hP₂_ne)
    have htot : 0 ≤ disassemblyCost ex1Graph ex1Prec w Qi + ∑ u ∈ Qi, ell u :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ zero_le_one) (Finset.sum_nonneg fun u _ ↦ (hell u).le)
    calc lruCost ex1Graph ex1Prec w ell lam P₁ + lruCost ex1Graph ex1Prec w ell lam P₂
        < (lam P₁ + lam P₂) * (disassemblyCost ex1Graph ex1Prec w Qi + ∑ u ∈ Qi, ell u) := by
          linarith
      _ ≤ lam Qi * (disassemblyCost ex1Graph ex1Prec w Qi + ∑ u ∈ Qi, ell u) :=
          mul_le_mul_of_nonneg_right hlam_sup htot
      _ = lruCost ex1Graph ex1Prec w ell lam Qi := rfl
  let x' : Finset (Fin 13) → ℝ := fun R ↦
    if R = Qi then 0 else ex1CycleLPMVec R +
      (if R = P₁ then ex1CycleLPMVec Qi else 0) + (if R = P₂ then ex1CycleLPMVec Qi else 0)
  have hP₁_neQ : P₁ ≠ Qi := by decide
  have hP₂_neQ : P₂ ≠ Qi := by decide
  have hP₁₂ : P₁ ≠ P₂ := by decide
  have hP₁_not_mem : P₁ ∉ ex1SupportSet := by decide
  have hP₂_not_mem : P₂ ∉ ex1SupportSet := by decide
  have hP₁_0 : ex1CycleLPMVec P₁ = 0 := by
    simp [ex1CycleLPMVec, show P₁ ∉ ({ex1Cycle 0, ex1Cycle 1, ex1Cycle 2, ex1Cycle 3,
      ex1Cycle 4, {0, 3}, {4, 5}, {7}, {9}, {11, 12}} : Finset (Finset (Fin 13))) from
      hP₁_not_mem]
  have hP₂_0 : ex1CycleLPMVec P₂ = 0 := by
    simp [ex1CycleLPMVec, show P₂ ∉ ({ex1Cycle 0, ex1Cycle 1, ex1Cycle 2, ex1Cycle 3,
      ex1Cycle 4, {0, 3}, {4, 5}, {7}, {9}, {11, 12}} : Finset (Finset (Fin 13))) from
      hP₂_not_mem]
  have hQi_val : ex1CycleLPMVec Qi = 1 / 2 := by simp [ex1CycleLPMVec, Qi]
  have hx'0 : ∀ R, 0 ≤ x' R := fun R ↦ by
    dsimp only [x']; split_ifs <;> linarith [(isLPMFeasible_ex1CycleLPMVec.1.2 R).1, hQi_val]
  have hx'_row : ∀ v : Fin 13, ∑ R : Finset (Fin 13), (if v ∈ R then x' R else 0) = 1 := fun v ↦ by
    have hsplit : ∀ R : Finset (Fin 13), (if v ∈ R then x' R else 0) =
        (if v ∈ R then ex1CycleLPMVec R else 0) -
          (if R = Qi then (if v ∈ Qi then ex1CycleLPMVec Qi else 0) else 0) +
          (if R = P₁ then (if v ∈ P₁ then ex1CycleLPMVec Qi else 0) else 0) +
          (if R = P₂ then (if v ∈ P₂ then ex1CycleLPMVec Qi else 0) else 0) := fun R ↦ by
      dsimp only [x']
      by_cases hRQ : R = Qi
      · simp [hRQ, hP₁_neQ.symm, hP₂_neQ.symm]
      · by_cases hR1 : R = P₁
        · simp [hR1, hP₁_neQ, hP₁₂]; split_ifs <;> simp
        · by_cases hR2 : R = P₂
          · simp [hR2, hP₂_neQ, hP₁₂.symm]; split_ifs <;> simp
          · simp [hRQ, hR1, hR2]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, isLPMFeasible_ex1CycleLPMVec.1.1 v]
    by_cases hvQ : v ∈ Qi
    · rcases Finset.mem_union.mp (hunion ▸ hvQ) with hv1 | hv2
      · have hv2n : v ∉ P₂ := fun hv2 ↦ Finset.disjoint_left.mp hdisj hv1 hv2
        simp [hvQ, hv1, hv2n]
      · have hv1n : v ∉ P₁ := fun hv1 ↦ Finset.disjoint_left.mp hdisj hv1 hv2
        simp [hvQ, hv1n, hv2]
    · have hv1n : v ∉ P₁ := fun hv1 ↦ hvQ (hunion ▸ Finset.mem_union_left P₂ hv1)
      have hv2n : v ∉ P₂ := fun hv2 ↦ hvQ (hunion ▸ Finset.mem_union_right P₁ hv2)
      simp [hvQ, hv1n, hv2n]
  have hx'_feas : IsLPMFeasible x' := by
    refine ⟨hx'_row, fun R ↦ ⟨hx'0 R, ?_⟩⟩
    rcases R.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · have hQ_ne : Qi ≠ ∅ := by decide
      have hP1_ne' : P₁ ≠ ∅ := hP₁_ne.ne_empty
      have hP2_ne' : P₂ ≠ ∅ := hP₂_ne.ne_empty
      have hx'emp : x' ∅ = ex1CycleLPMVec ∅ := by
        simp [x', hQ_ne.symm, hP1_ne'.symm, hP2_ne'.symm]
      rw [hx'emp]; exact (isLPMFeasible_ex1CycleLPMVec.1.2 ∅).2
    · have hle : x' R ≤ ∑ T : Finset (Fin 13), (if v ∈ T then x' T else 0) := by
        calc x' R = (if v ∈ R then x' R else 0) := by simp [hv]
          _ ≤ _ := Finset.single_le_sum
              (f := fun T : Finset (Fin 13) ↦ if v ∈ T then x' T else 0)
              (fun T _ ↦ by split_ifs <;> [exact hx'0 T; exact le_rfl])
              (Finset.mem_univ R)
      linarith [hx'_row v]
  have hobj_lt : lpmObj ex1Graph ex1Prec w ell lam x' <
      lpmObj ex1Graph ex1Prec w ell lam ex1CycleLPMVec := by
    simp only [lpmObj_def]
    have hsplit : ∀ R : Finset (Fin 13), lruCost ex1Graph ex1Prec w ell lam R * x' R =
        lruCost ex1Graph ex1Prec w ell lam R * ex1CycleLPMVec R -
          (if R = Qi then lruCost ex1Graph ex1Prec w ell lam Qi * ex1CycleLPMVec Qi else 0) +
          (if R = P₁ then lruCost ex1Graph ex1Prec w ell lam P₁ * ex1CycleLPMVec Qi else 0) +
          (if R = P₂ then lruCost ex1Graph ex1Prec w ell lam P₂ * ex1CycleLPMVec Qi else 0) :=
      fun R ↦ by
        dsimp only [x']
        by_cases hRQ : R = Qi
        · simp [hRQ, hP₁_neQ.symm, hP₂_neQ.symm]
        · by_cases hR1 : R = P₁
          · simp [hR1, hP₁_neQ, hP₁₂]; ring
          · by_cases hR2 : R = P₂
            · simp [hR2, hP₂_neQ, hP₁₂.symm]; ring
            · simp [hRQ, hR1, hR2]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    nlinarith [hQi_val]
  refine ⟨x', hx'_feas, by simp [x', Qi], ?_, ?_, hobj_lt⟩
  · simp [x', P₁, Qi, hP₁_neQ, hP₁₂, hP₁_0, hQi_val]
  · simp [x', P₂, Qi, hP₂_neQ, hP₁₂.symm, hP₂_0, hQi_val]

end ExampleOne

end Papers.arxiv_2308_03388
