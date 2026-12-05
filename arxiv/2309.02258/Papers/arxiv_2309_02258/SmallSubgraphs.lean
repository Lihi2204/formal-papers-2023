module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Patrick Bachmann, Ignaz Rutter, Peter
   Stumpf, "On 3-Coloring Circle Graphs", arXiv:2309.02258, https://arxiv.org/abs/2309.02258.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2309_02258.Defs

/-!
# 2-SAT Characterizations of Small Important Subgraphs (Section 2)

This module proves that for the 4-vertex important subgraphs $G_{\tailtriangle}$ (`pawGraph`),
$G_{\boxslash}$ (`diamondGraph`), and $G_{\square}$ (`SimpleGraph.cycleGraph 4`), realizability
of an auxiliary coloring function is characterized exactly by the 2-SAT CNF clauses described in
Section 2 and Figure 2 of Bachmann, Rutter, and Stumpf (`arXiv:2309.02258`, `main.tex:159-179`),
expressed using `Cslib.Logic.PL.CNF`.

## Main definitions

- `pawCNF`, `diamondCNF`, `squareCNF`: the 2-SAT clauses for $G_{\tailtriangle}$, $G_{\boxslash}$,
  and $G_{\square}$.
- `pentagonTwoSATCNF`: the auxiliary 2-SAT clauses for $G_{\pentagon} = C_5$ (`main.tex:170-171`).
- `smallFamilyCNF`: the combined 2-SAT CNF formula $\Phi(\mathcal{G})$ for any finite family
  `𝒢` of induced subgraphs isomorphic to $G_{\tailtriangle}$, $G_{\boxslash}$, or $G_{\square}$.

## Main results

- `eq_color_of_diamond`: two common neighbors of an edge must receive the same color in any
  3-coloring (used in both Section 3 and Appendix B non-3-colorability proofs).
- `isRealizable_pawGraph_iff`, `isRealizable_diamondGraph_iff`,
  `isRealizable_cycleGraph_four_iff`: exact realizability characterizations for the three 4-vertex
  templates and their 2-SAT CNF formulas.
- `isRealizable_induce_of_iso_paw`, `isRealizable_induce_of_iso_diamond`,
  `isRealizable_induce_of_iso_square`: transported realizability criteria for induced subgraphs.
- `smallFamilyCNF_isTwoSAT`, `smallFamilyCNF_eval_iff`,
  `smallFamilyCNF_satisfiable_iff_exists_consistent`: every clause of `smallFamilyCNF` has length
  at most 2, and its satisfiability is equivalent to existence of a consistent auxiliary coloring.
-/

public section

namespace Papers.arxiv_2309_02258

open SimpleGraph
open Cslib.Logic.PL

section DiamondColorForcing

variable {V : Type*}

/-- In any 3-coloring of `G`, if `c` and `d` are adjacent and both `a` and `b` are adjacent to
both `c` and `d`, then `col a = col b` (`main.tex:242-244, 591-593`). -/
theorem eq_color_of_diamond {G : SimpleGraph V} (col : G.Coloring (Fin 3))
    {a b c d : V} (hcd : G.Adj c d)
    (hac : G.Adj a c) (had : G.Adj a d) (hbc : G.Adj b c) (hbd : G.Adj b d) :
    col a = col b := by
  have h1 : col c ≠ col d := col.valid hcd
  have h2 : col a ≠ col c := col.valid hac
  have h3 : col a ≠ col d := col.valid had
  have h4 : col b ≠ col c := col.valid hbc
  have h5 : col b ≠ col d := col.valid hbd
  revert h1 h2 h3 h4 h5
  generalize col a = ca; generalize col b = cb; generalize col c = cc; generalize col d = cd
  fin_cases ca <;> fin_cases cb <;> fin_cases cc <;> fin_cases cd <;> decide

end DiamondColorForcing

section SmallCNFClauses

variable {V : Type*}

/-- The 2-SAT XOR formula `(p₁ ∨ p₂) ∧ (¬p₁ ∨ ¬p₂)` for an induced paw graph $G_{\tailtriangle}$
(`main.tex:165-167`, Table 1(c)). -/
def pawCNF (p₁ p₂ : V) : CNF V :=
  [[(p₁, true), (p₂, true)], [(p₁, false), (p₂, false)]]

/-- Every clause of `pawCNF` has length at most 2. -/
theorem pawCNF_clause_length_le_two (p₁ p₂ : V) {c : Clause V} (hc : c ∈ pawCNF p₁ p₂) :
    c.length ≤ 2 := by
  simp only [pawCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp

/-- `pawCNF p₁ p₂` evaluates to `true` under `σ` iff `σ p₁ ≠ σ p₂`. -/
theorem pawCNF_eval_eq_true_iff (σ : V → Bool) (p₁ p₂ : V) :
    (pawCNF p₁ p₂).eval σ = true ↔ σ p₁ ≠ σ p₂ := by
  simp only [pawCNF, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.and_true, Bool.or_false]
  cases σ p₁ <;> cases σ p₂ <;> decide

/-- The unit clause `(p)` for an induced diamond graph $G_{\boxslash}$ (`main.tex:165-167`,
Table 1(b)). -/
def diamondCNF (p : V) : CNF V :=
  [[(p, true)]]

/-- Every clause of `diamondCNF` has length at most 2. -/
theorem diamondCNF_clause_length_le_two (p : V) {c : Clause V} (hc : c ∈ diamondCNF p) :
    c.length ≤ 2 := by
  simp only [diamondCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  simp

/-- `diamondCNF p` evaluates to `true` under `σ` iff `σ p = true`. -/
theorem diamondCNF_eval_eq_true_iff (σ : V → Bool) (p : V) :
    (diamondCNF p).eval σ = true ↔ σ p = true := by
  simp only [diamondCNF, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.and_true, Bool.or_false]
  cases σ p <;> decide

/-- The 2-SAT disjunction `(p₁ ∨ p₂)` for an induced chordless 4-cycle $G_{\square}$
(`main.tex:165-167`, Table 1(a)). -/
def squareCNF (p₁ p₂ : V) : CNF V :=
  [[(p₁, true), (p₂, true)]]

/-- Every clause of `squareCNF` has length at most 2. -/
theorem squareCNF_clause_length_le_two (p₁ p₂ : V) {c : Clause V} (hc : c ∈ squareCNF p₁ p₂) :
    c.length ≤ 2 := by
  simp only [squareCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  simp

/-- `squareCNF p₁ p₂` evaluates to `true` under `σ` iff `σ p₁ = true ∨ σ p₂ = true`. -/
theorem squareCNF_eval_eq_true_iff (σ : V → Bool) (p₁ p₂ : V) :
    (squareCNF p₁ p₂).eval σ = true ↔ σ p₁ = true ∨ σ p₂ = true := by
  simp only [squareCNF, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.and_true, Bool.or_false]
  cases σ p₁ <;> cases σ p₂ <;> decide

/-- The auxiliary 2-SAT clauses for $G_{\pentagon} = C_5$: no two distance-2 pairs sharing a
vertex can both be equal (`main.tex:170-171`). -/
def pentagonTwoSATCNF : CNF (Sym2 (Fin 5)) :=
  (List.finRange 5).map fun i ↦ [(s(i, i + 2), false), (s(i + 2, i + 4), false)]

/-- Every clause of `pentagonTwoSATCNF` has length at most 2. -/
theorem pentagonTwoSATCNF_clause_length_le_two {c : Clause (Sym2 (Fin 5))}
    (hc : c ∈ pentagonTwoSATCNF) : c.length ≤ 2 := by
  simp only [pentagonTwoSATCNF, List.mem_map] at hc
  rcases hc with ⟨_, _, rfl⟩
  simp

end SmallCNFClauses

section TemplateRealizability

private def pawColorTrueFalse : pawGraph.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun v ↦ match v with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 2) (by
    intro u v h
    revert h; fin_cases u <;> fin_cases v <;> decide)

private def pawColorFalseTrue : pawGraph.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun v ↦ match v with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 2) (by
    intro u v h
    revert h; fin_cases u <;> fin_cases v <;> decide)

/-- An auxiliary coloring function on `pawGraph` ($G_{\tailtriangle}$) is realizable if and only
if the two non-adjacent common-neighbor pairs receive opposite Boolean values (`main.tex:163-167`).
-/
theorem isRealizable_pawGraph_iff (f : Sym2 (Fin 4) → Bool) :
    IsRealizable pawGraph (commonNeighborPairs pawGraph) (fun p ↦ f p.1) ↔
      f s(0, 2) ≠ f s(0, 3) := by
  rw [isRealizable_iff]
  constructor
  · rintro ⟨col, hcol⟩
    have h02 : col 0 = col 2 ↔ f s(0, 2) = true := by
      simpa only [sameColor_mk] using
        hcol ⟨s(0, 2), mem_commonNeighborPairs_pawGraph.mpr (Or.inl rfl)⟩
    have h03 : col 0 = col 3 ↔ f s(0, 3) = true := by
      simpa only [sameColor_mk] using
        hcol ⟨s(0, 3), mem_commonNeighborPairs_pawGraph.mpr (Or.inr rfl)⟩
    have h01 : col 0 ≠ col 1 := col.valid (by decide : pawGraph.Adj 0 1)
    have h12 : col 1 ≠ col 2 := col.valid (by decide : pawGraph.Adj 1 2)
    have h13 : col 1 ≠ col 3 := col.valid (by decide : pawGraph.Adj 1 3)
    have h23 : col 2 ≠ col 3 := col.valid (by decide : pawGraph.Adj 2 3)
    intro heq
    have hiff : col 0 = col 2 ↔ col 0 = col 3 := by
      rw [h02, h03, heq]
    revert h01 h12 h13 h23 hiff
    generalize col 0 = c0; generalize col 1 = c1; generalize col 2 = c2; generalize col 3 = c3
    fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide
  · intro hne
    rcases h2 : f s(0, 2) with _ | _ <;> rcases h3 : f s(0, 3) with _ | _
    · exact (hne (h2.trans h3.symm)).elim
    · refine ⟨pawColorFalseTrue, fun p ↦ ?_⟩
      rcases mem_commonNeighborPairs_pawGraph.mp p.2 with hp | hp <;>
        (rw [hp, sameColor_mk]; first | (rw [h2]; decide) | (rw [h3]; decide))
    · refine ⟨pawColorTrueFalse, fun p ↦ ?_⟩
      rcases mem_commonNeighborPairs_pawGraph.mp p.2 with hp | hp <;>
        (rw [hp, sameColor_mk]; first | (rw [h2]; decide) | (rw [h3]; decide))
    · exact (hne (h2.trans h3.symm)).elim

/-- CNF equivalence for `pawGraph` ($G_{\tailtriangle}$): realizability equals satisfaction of
`pawCNF s(0, 2) s(0, 3)`. -/
theorem isRealizable_pawGraph_iff_cnf (f : Sym2 (Fin 4) → Bool) :
    IsRealizable pawGraph (commonNeighborPairs pawGraph) (fun p ↦ f p.1) ↔
      (pawCNF s(0, 2) s(0, 3)).eval f = true := by
  rw [isRealizable_pawGraph_iff, pawCNF_eval_eq_true_iff]

private def diamondColor : diamondGraph.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun v ↦ match v with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0) (by
    intro u v h
    revert h; fin_cases u <;> fin_cases v <;> decide)

/-- An auxiliary coloring function on `diamondGraph` ($G_{\boxslash}$) is realizable if and only
if the unique non-adjacent pair `{0, 3}` is assigned `true` (`main.tex:163-167`). -/
theorem isRealizable_diamondGraph_iff (f : Sym2 (Fin 4) → Bool) :
    IsRealizable diamondGraph (commonNeighborPairs diamondGraph) (fun p ↦ f p.1) ↔
      f s(0, 3) = true := by
  rw [isRealizable_iff]
  constructor
  · rintro ⟨col, hcol⟩
    have h03 : col 0 = col 3 ↔ f s(0, 3) = true := by
      simpa only [sameColor_mk] using hcol ⟨s(0, 3), mem_commonNeighborPairs_diamondGraph.mpr rfl⟩
    exact h03.mp (eq_color_of_diamond col (c := 1) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro htrue
    refine ⟨diamondColor, fun p ↦ ?_⟩
    have hp : p.1 = s(0, 3) := mem_commonNeighborPairs_diamondGraph.mp p.2
    rw [hp, sameColor_mk, htrue]
    decide

/-- CNF equivalence for `diamondGraph` ($G_{\boxslash}$): realizability equals satisfaction of
`diamondCNF s(0, 3)`. -/
theorem isRealizable_diamondGraph_iff_cnf (f : Sym2 (Fin 4) → Bool) :
    IsRealizable diamondGraph (commonNeighborPairs diamondGraph) (fun p ↦ f p.1) ↔
      (diamondCNF s(0, 3)).eval f = true := by
  rw [isRealizable_diamondGraph_iff, diamondCNF_eval_eq_true_iff]

private def squareColorTT : (SimpleGraph.cycleGraph 4).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun v ↦ match v with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1) (by decide)

private def squareColorTF : (SimpleGraph.cycleGraph 4).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun v ↦ match v with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2) (by decide)

private def squareColorFT : (SimpleGraph.cycleGraph 4).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun v ↦ match v with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 0) (by decide)

/-- An auxiliary coloring function on `cycleGraph 4` ($G_{\square}$) is realizable if and only if
at least one of the two opposite pairs `{0, 2}` or `{1, 3}` is assigned `true`
(`main.tex:163-167`). -/
theorem isRealizable_cycleGraph_four_iff (f : Sym2 (Fin 4) → Bool) :
    IsRealizable (SimpleGraph.cycleGraph 4) (commonNeighborPairs (SimpleGraph.cycleGraph 4))
        (fun p ↦ f p.1) ↔
      f s(0, 2) = true ∨ f s(1, 3) = true := by
  rw [isRealizable_iff]
  constructor
  · rintro ⟨col, hcol⟩
    have h02 : col 0 = col 2 ↔ f s(0, 2) = true := by
      simpa only [sameColor_mk] using
        hcol ⟨s(0, 2), mem_commonNeighborPairs_cycleGraph_four.mpr (Or.inl rfl)⟩
    have h13 : col 1 = col 3 ↔ f s(1, 3) = true := by
      simpa only [sameColor_mk] using
        hcol ⟨s(1, 3), mem_commonNeighborPairs_cycleGraph_four.mpr (Or.inr rfl)⟩
    have h01 : col 0 ≠ col 1 := col.valid (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1)
    have h12 : col 1 ≠ col 2 := col.valid (by decide : (SimpleGraph.cycleGraph 4).Adj 1 2)
    have h23 : col 2 ≠ col 3 := col.valid (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3)
    have h30 : col 3 ≠ col 0 := col.valid (by decide : (SimpleGraph.cycleGraph 4).Adj 3 0)
    rw [← h02, ← h13]
    revert h01 h12 h23 h30
    generalize col 0 = c0; generalize col 1 = c1; generalize col 2 = c2; generalize col 3 = c3
    fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide
  · intro hor
    rcases h02 : f s(0, 2) with _ | _ <;> rcases h13 : f s(1, 3) with _ | _
    · simp [h02, h13] at hor
    · refine ⟨squareColorFT, fun p ↦ ?_⟩
      rcases mem_commonNeighborPairs_cycleGraph_four.mp p.2 with hp | hp <;>
        (rw [hp, sameColor_mk]; first | (rw [h02]; decide) | (rw [h13]; decide))
    · refine ⟨squareColorTF, fun p ↦ ?_⟩
      rcases mem_commonNeighborPairs_cycleGraph_four.mp p.2 with hp | hp <;>
        (rw [hp, sameColor_mk]; first | (rw [h02]; decide) | (rw [h13]; decide))
    · refine ⟨squareColorTT, fun p ↦ ?_⟩
      rcases mem_commonNeighborPairs_cycleGraph_four.mp p.2 with hp | hp <;>
        (rw [hp, sameColor_mk]; first | (rw [h02]; decide) | (rw [h13]; decide))

/-- CNF equivalence for `cycleGraph 4` ($G_{\square}$): realizability equals satisfaction of
`squareCNF s(0, 2) s(1, 3)`. -/
theorem isRealizable_cycleGraph_four_iff_cnf (f : Sym2 (Fin 4) → Bool) :
    IsRealizable (SimpleGraph.cycleGraph 4) (commonNeighborPairs (SimpleGraph.cycleGraph 4))
        (fun p ↦ f p.1) ↔
      (squareCNF s(0, 2) s(1, 3)).eval f = true := by
  rw [isRealizable_cycleGraph_four_iff, squareCNF_eval_eq_true_iff]

/-- Every realizable auxiliary coloring function on `cycleGraph 5` ($G_{\pentagon}$) satisfies
the 2-SAT clauses `pentagonTwoSATCNF` (`main.tex:170-171`). -/
theorem pentagonTwoSATCNF_eval_of_realizable {f : Sym2 (Fin 5) → Bool}
    (h : IsRealizable (SimpleGraph.cycleGraph 5)
      (commonNeighborPairs (SimpleGraph.cycleGraph 5)) (fun p ↦ f p.1)) :
    pentagonTwoSATCNF.eval f = true := by
  rw [isRealizable_iff] at h
  rcases h with ⟨col, hcol⟩
  rw [pentagonTwoSATCNF, CNF.eval_map_eq_true_iff]
  intro i _
  have hp1 : s(i, i + 2) ∈ commonNeighborPairs (SimpleGraph.cycleGraph 5) := by
    rw [mem_commonNeighborPairs_mk]
    fin_cases i <;> decide
  have hp2 : s(i + 2, i + 4) ∈ commonNeighborPairs (SimpleGraph.cycleGraph 5) := by
    rw [mem_commonNeighborPairs_mk]
    fin_cases i <;> decide
  have h1 : col i = col (i + 2) ↔ f s(i, i + 2) = true := by
    simpa only [sameColor_mk] using hcol ⟨s(i, i + 2), hp1⟩
  have h2 : col (i + 2) = col (i + 4) ↔ f s(i + 2, i + 4) = true := by
    simpa only [sameColor_mk] using hcol ⟨s(i + 2, i + 4), hp2⟩
  have hadj : (SimpleGraph.cycleGraph 5).Adj i (i + 4) := by fin_cases i <;> decide
  have hne : col i ≠ col (i + 4) := col.valid hadj
  rw [Clause.eval_eq_true_iff]
  by_cases hf1 : f s(i, i + 2) = false
  · exact ⟨(s(i, i + 2), false), by simp, hf1⟩
  · have ht1 : f s(i, i + 2) = true := by cases hf : f s(i, i + 2) <;> simp_all
    have hf2 : f s(i + 2, i + 4) = false := by
      cases hf : f s(i + 2, i + 4)
      · rfl
      · exfalso
        exact hne ((h1.mpr ht1).trans (h2.mpr hf))
    exact ⟨(s(i + 2, i + 4), false), by simp, hf2⟩

end TemplateRealizability

section InducedTransport

variable {V : Type*}

/-- Transported realizability criterion for an induced paw graph `e : G.induce S ≃g pawGraph`. -/
theorem isRealizable_induce_of_iso_paw {G : SimpleGraph V} {S : Set V}
    (e : G.induce S ≃g pawGraph) (f : Sym2 V → Bool) :
    IsRealizable (G.induce S) (commonNeighborPairs (G.induce S))
        (fun p ↦ f (p.1.map Subtype.val)) ↔
      (pawCNF s((e.symm 0 : V), (e.symm 2 : V))
        s((e.symm 0 : V), (e.symm 3 : V))).eval f = true := by
  let g : Sym2 (Fin 4) → Bool := fun q ↦ f (q.map (Subtype.val ∘ e.symm))
  have hcongr : IsRealizable (G.induce S) (commonNeighborPairs (G.induce S))
      (fun p ↦ g (p.1.map e)) ↔
      IsRealizable pawGraph (commonNeighborPairs pawGraph) (fun p ↦ g p.1) :=
    isRealizable_congr e
  have hfn : (fun p : commonNeighborPairs (G.induce S) ↦ f (p.1.map Subtype.val)) =
      (fun p ↦ g (p.1.map e)) := by
    ext p
    simp only [g, Sym2.map_map]
    congr 2
    ext x
    simp
  rw [hfn, hcongr, isRealizable_pawGraph_iff_cnf]
  simp only [pawCNF_eval_eq_true_iff, g]
  rfl

/-- Transported realizability criterion for an induced diamond graph
`e : G.induce S ≃g diamondGraph`. -/
theorem isRealizable_induce_of_iso_diamond {G : SimpleGraph V} {S : Set V}
    (e : G.induce S ≃g diamondGraph) (f : Sym2 V → Bool) :
    IsRealizable (G.induce S) (commonNeighborPairs (G.induce S))
        (fun p ↦ f (p.1.map Subtype.val)) ↔
      (diamondCNF s((e.symm 0 : V), (e.symm 3 : V))).eval f = true := by
  let g : Sym2 (Fin 4) → Bool := fun q ↦ f (q.map (Subtype.val ∘ e.symm))
  have hcongr : IsRealizable (G.induce S) (commonNeighborPairs (G.induce S))
      (fun p ↦ g (p.1.map e)) ↔
      IsRealizable diamondGraph (commonNeighborPairs diamondGraph) (fun p ↦ g p.1) :=
    isRealizable_congr e
  have hfn : (fun p : commonNeighborPairs (G.induce S) ↦ f (p.1.map Subtype.val)) =
      (fun p ↦ g (p.1.map e)) := by
    ext p
    simp only [g, Sym2.map_map]
    congr 2
    ext x
    simp
  rw [hfn, hcongr, isRealizable_diamondGraph_iff_cnf]
  simp only [diamondCNF_eval_eq_true_iff, g]
  rfl

/-- Transported realizability criterion for an induced chordless 4-cycle
`e : G.induce S ≃g cycleGraph 4`. -/
theorem isRealizable_induce_of_iso_square {G : SimpleGraph V} {S : Set V}
    (e : G.induce S ≃g SimpleGraph.cycleGraph 4) (f : Sym2 V → Bool) :
    IsRealizable (G.induce S) (commonNeighborPairs (G.induce S))
        (fun p ↦ f (p.1.map Subtype.val)) ↔
      (squareCNF s((e.symm 0 : V), (e.symm 2 : V))
        s((e.symm 1 : V), (e.symm 3 : V))).eval f = true := by
  let g : Sym2 (Fin 4) → Bool := fun q ↦ f (q.map (Subtype.val ∘ e.symm))
  have hcongr : IsRealizable (G.induce S) (commonNeighborPairs (G.induce S))
      (fun p ↦ g (p.1.map e)) ↔
      IsRealizable (SimpleGraph.cycleGraph 4) (commonNeighborPairs (SimpleGraph.cycleGraph 4))
        (fun p ↦ g p.1) :=
    isRealizable_congr e
  have hfn : (fun p : commonNeighborPairs (G.induce S) ↦ f (p.1.map Subtype.val)) =
      (fun p ↦ g (p.1.map e)) := by
    ext p
    simp only [g, Sym2.map_map]
    congr 2
    ext x
    simp
  rw [hfn, hcongr, isRealizable_cycleGraph_four_iff_cnf]
  simp only [squareCNF_eval_eq_true_iff, g]
  rfl

/-- The 2-SAT CNF clauses contributed by a single induced subgraph `S` of `G` when `G.induce S` is
isomorphic to `pawGraph`, `diamondGraph`, or `cycleGraph 4` (`main.tex:163-172`). -/
noncomputable def smallSubgraphCNF (G : SimpleGraph V) (S : Set V) : CNF (Sym2 V) := by
  classical
  exact
    if h1 : Nonempty (G.induce S ≃g pawGraph) then
      let e := Classical.choice h1
      pawCNF s((e.symm 0 : V), (e.symm 2 : V)) s((e.symm 0 : V), (e.symm 3 : V))
    else if h2 : Nonempty (G.induce S ≃g diamondGraph) then
      let e := Classical.choice h2
      diamondCNF s((e.symm 0 : V), (e.symm 3 : V))
    else if h3 : Nonempty (G.induce S ≃g SimpleGraph.cycleGraph 4) then
      let e := Classical.choice h3
      squareCNF s((e.symm 0 : V), (e.symm 2 : V)) s((e.symm 1 : V), (e.symm 3 : V))
    else []

/-- Every clause of `smallSubgraphCNF G S` has length at most 2. -/
theorem smallSubgraphCNF_clause_length_le_two (G : SimpleGraph V) (S : Set V)
    {c : Clause (Sym2 V)} (hc : c ∈ smallSubgraphCNF G S) : c.length ≤ 2 := by
  classical
  simp only [smallSubgraphCNF] at hc
  split_ifs at hc with h1 h2 h3
  · exact pawCNF_clause_length_le_two _ _ hc
  · exact diamondCNF_clause_length_le_two _ hc
  · exact squareCNF_clause_length_le_two _ _ hc
  · exact False.elim (List.not_mem_nil hc)

/-- For any induced subgraph `S` isomorphic to $G_{\tailtriangle}$, $G_{\boxslash}$, or
$G_{\square}$, `smallSubgraphCNF G S` is satisfied by `f` iff `f` is realizable on `G.induce S`.
-/
theorem smallSubgraphCNF_eval_iff {G : SimpleGraph V} {S : Set V}
    (hsmall : Nonempty (G.induce S ≃g pawGraph) ∨ Nonempty (G.induce S ≃g diamondGraph) ∨
      Nonempty (G.induce S ≃g SimpleGraph.cycleGraph 4)) (f : Sym2 V → Bool) :
    (smallSubgraphCNF G S).eval f = true ↔
      IsRealizable (G.induce S) (commonNeighborPairs (G.induce S))
        (fun p ↦ f (p.1.map Subtype.val)) := by
  classical
  simp only [smallSubgraphCNF]
  split_ifs with h1 h2 h3
  · exact (isRealizable_induce_of_iso_paw (Classical.choice h1) f).symm
  · exact (isRealizable_induce_of_iso_diamond (Classical.choice h2) f).symm
  · exact (isRealizable_induce_of_iso_square (Classical.choice h3) f).symm
  · rcases hsmall with h | h | h
    · exact (h1 h).elim
    · exact (h2 h).elim
    · exact (h3 h).elim

/-- The combined 2-SAT CNF formula $\Phi(\mathcal{G}) = \bigwedge_{S \in \mathcal{G}} \Phi(G[S])$
for a finite family `𝒢` of induced 4-vertex important subgraphs (`main.tex:172, 368-369`). -/
noncomputable def smallFamilyCNF (G : SimpleGraph V) (𝒢 : List (Set V)) : CNF (Sym2 V) :=
  𝒢.flatMap (smallSubgraphCNF G)

/-- Every clause of `smallFamilyCNF G 𝒢` has length at most 2 (i.e., it is a 2-SAT instance). -/
theorem smallFamilyCNF_isTwoSAT (G : SimpleGraph V) (𝒢 : List (Set V))
    {c : Clause (Sym2 V)} (hc : c ∈ smallFamilyCNF G 𝒢) : c.length ≤ 2 := by
  simp only [smallFamilyCNF, List.mem_flatMap] at hc
  rcases hc with ⟨S, _, hS⟩
  exact smallSubgraphCNF_clause_length_le_two G S hS

/-- `smallFamilyCNF G 𝒢` evaluates to `true` under `f` iff `f` is realizable on every `S ∈ 𝒢`. -/
theorem smallFamilyCNF_eval_iff {G : SimpleGraph V} {𝒢 : List (Set V)}
    (hsmall : ∀ S ∈ 𝒢, Nonempty (G.induce S ≃g pawGraph) ∨
      Nonempty (G.induce S ≃g diamondGraph) ∨
      Nonempty (G.induce S ≃g SimpleGraph.cycleGraph 4)) (f : Sym2 V → Bool) :
    (smallFamilyCNF G 𝒢).eval f = true ↔
      ∀ S ∈ 𝒢, IsRealizable (G.induce S) (commonNeighborPairs (G.induce S))
        (fun p ↦ f (p.1.map Subtype.val)) := by
  rw [smallFamilyCNF, CNF.eval_flatMap_eq_true_iff]
  exact forall₂_congr fun S hS ↦ smallSubgraphCNF_eval_iff (hsmall S hS) f

/-- `smallFamilyCNF G 𝒢` is satisfiable (in `Cslib.Logic.PL.CNF.Satisfiable`) if and only if
there exists a consistent auxiliary coloring function for the family `{S | S ∈ 𝒢}`
(`main.tex:172`). -/
theorem smallFamilyCNF_satisfiable_iff_exists_consistent {G : SimpleGraph V} {𝒢 : List (Set V)}
    (hsmall : ∀ S ∈ 𝒢, Nonempty (G.induce S ≃g pawGraph) ∨
      Nonempty (G.induce S ≃g diamondGraph) ∨
      Nonempty (G.induce S ≃g SimpleGraph.cycleGraph 4)) :
    (smallFamilyCNF G 𝒢).Satisfiable ↔
      ∃ caux : familyPairs G {S | S ∈ 𝒢} → Bool, IsConsistent G {S | S ∈ 𝒢} caux := by
  rw [exists_consistent_iff_exists_total]
  exact exists_congr fun f ↦ smallFamilyCNF_eval_iff hsmall f

end InducedTransport

end Papers.arxiv_2309_02258
