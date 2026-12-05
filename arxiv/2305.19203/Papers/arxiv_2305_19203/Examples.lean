module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eytan Singher, Shachar Itzhaky, "Colored
   E-Graph: Equality Reasoning with Conditions", arXiv:2305.19203,
   https://arxiv.org/abs/2305.19203. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19203.Optimizations
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.FinCases

/-!
# Worked Examples and Non-Vacuity Witnesses from `arXiv:2305.19203`

This module formalizes the concrete worked examples from Sections 1–4 of Eytan Singher and
Shachar Itzhaky, *Colored E-Graph: Equality Reasoning with Conditions* (`arXiv:2305.19203`,
`main.tex`) and provides unconditional non-degenerate
joint-hypothesis witnesses for all main structures and theorems in this formalization.

## Main definitions and results

* **Section 2 example (`main.tex:266-278`)**: `arithMulAddEGraph` represents `a · (b + c)` across
  five e-classes with verified parents (`example_abc_parents`), canonicality, congruence, and term
  representation (`example_abc_represents`).
* **Section 3 examples (`main.tex:328-333, 394-431`, Figures 1–2)**:
  `maxMinColoredEGraph` proves `max(x, y) ≅_blue y`, `max(x, y) ≅_red x`, and
  `max(x, y) - min(x, y) ≅ |x - y|` in both blue and red layers while remaining distinct in black
  (`example_max_min_colored_proof`), and `example_max_min_abs_sound` proves
  `max(x, y) - min(x, y) = |x - y|` unconditionally on `ℤ` via `caseSplit_sound`.
* **Section 1 motivating example (`main.tex:162-189, 204-208`)**:
  `example_filter_comm_16cases` verifies the 16-case commutativity split
  `filter q (filter p [x, y]) = filter p (filter q [x, y])`.
* **Section 4 duplicate-match example (`main.tex:597-602, 609-611`)**:
  `mulOneColoredEGraph` verifies that `1 · ?v` has 3 distinct black-class match targets
  `{1, x, y}` collapsing to 2 distinct blue equivalence classes (`example_mulOne_matches_3_vs_2`),
  and verifies the combinatorial count `∏ i, |[xᵢ]_b| = 1 * 2 = 2`.
* **Section 4.2 rebuild-depth reduction example (`main.tex:661-664`)**:
  `fgRebuildOptGraph` proves that for `{x, y, f(x), f(y), g(y), f(f(x)), f(g(y))}` with blue
  assumption `g(y) ≅_b f(y)` and black union `x ≅ y`, naive colored rebuilding requires
  `rebuildDepth = 2` whereas black-reuse rebuilding reduces the depth to `rebuildDepth = 1`
  while deriving the identical equivalence `f(f(x)) ≅_b f(g(y))`
  (`example_fg_rebuildDepth_strict_reduction`).
* **Joint non-vacuity witnesses**: `witness_optColoredEGraph_pruning_minimization_forking` and
  `witness_unionFindEGraph_realization` inhabit `OptColoredEGraph`, strict `pruneColor`,
  `IsColorDedicated` + `minimizeColorClasses`, `ForkedMatchPath`, and `UnionFindEGraph`
  simultaneously on concrete non-degenerate multi-class, multi-color e-graphs.
-/

public section

namespace Papers.arxiv_2305_19203

open FirstOrder FirstOrder.Language
open Cslib.DataStructure.DisjointSet

/-! ### Example 1: Five-E-Class E-Graph for `a · (b + c)` (`main.tex:266-278`) -/

section ExampleABC

/-- Nullary symbols `a`, `b`, `c` for the Section 2 example (`main.tex:266-278`). -/
inductive ABCConst : Type
  | a | b | c
  deriving DecidableEq

/-- Binary symbols `+`, `·` for the Section 2 example (`main.tex:266-278`). -/
inductive ABCBin : Type
  | add | mul
  deriving DecidableEq

/-- First-order signature `{a, b, c, +, ·}` for `a · (b + c)`. -/
@[expose]
def abcLang : Language.{0, 0} where
  Functions
    | 0 => ABCConst
    | 2 => ABCBin
    | _ => Empty
  Relations _ := Empty

/-- Decidable equality on all function-symbol arities of `abcLang`. -/
instance instDecidableEqABCLang : ∀ r, DecidableEq (abcLang.Functions r)
  | 0 => inferInstanceAs (DecidableEq ABCConst)
  | 2 => inferInstanceAs (DecidableEq ABCBin)
  | 1 => inferInstanceAs (DecidableEq Empty)
  | _ + 3 => inferInstanceAs (DecidableEq Empty)

/-- Ground term `a · (b + c)` in `abcLang.Term Empty`. -/
def abcTargetTerm : abcLang.Term Empty :=
  Term.func (l := 2) ABCBin.mul
    ![Term.func (l := 0) ABCConst.a Fin.elim0,
      Term.func (l := 2) ABCBin.add
        ![Term.func (l := 0) ABCConst.b Fin.elim0,
          Term.func (l := 0) ABCConst.c Fin.elim0] ]

/-- Concrete 5-e-class e-graph for `a · (b + c)` (`main.tex:266-278`), with IDs `0..4`
representing `[1]..[5]`. -/
def arithMulAddEGraph : EGraph abcLang 5 where
  partition := Partition.discrete 5
  nodes
    | 0 => {ENode.mk 0 ABCConst.a Fin.elim0}
    | 1 => {ENode.mk 0 ABCConst.b Fin.elim0}
    | 2 => {ENode.mk 0 ABCConst.c Fin.elim0}
    | 3 => {ENode.mk 2 ABCBin.add ![1, 2]}
    | 4 => {ENode.mk 2 ABCBin.mul ![0, 3]}

/-- `arithMulAddEGraph` satisfies both canonicality and congruence closure. -/
theorem example_abc_canonical_and_congruent :
    arithMulAddEGraph.IsCanonical ∧ arithMulAddEGraph.IsCongruent := by
  constructor
  · rw [EGraph.isCanonical_iff]
    intro e nd hnd
    fin_cases e <;> simp only [arithMulAddEGraph, Finset.mem_singleton] at hnd <;> subst hnd <;>
      exact ENode.isCanonical_mk_iff.mpr fun i ↦ partitionRep_discrete _
  · refine EGraph.isCongruent_intro fun e₁ e₂ n₁ hn₁ n₂ hn₂ hcanon ↦ ?_
    fin_cases e₁ <;> fin_cases e₂ <;>
      simp only [arithMulAddEGraph, Finset.mem_singleton] at hn₁ hn₂ <;>
      subst hn₁ <;> subst hn₂ <;>
      first
      | exact (Partition.discrete 5).refl _
      | (obtain ⟨h1, h2, _⟩ := ENode.canon_eq_iff.mp hcanon;
         first
         | exact absurd h1 (by decide)
         | exact absurd (eq_of_heq h2) (by decide))

/-- Exact parent sets of `arithMulAddEGraph` matching `main.tex:272-276`:
`[1] → {[5]}`, `[2] → {[4]}`, `[3] → {[4]}`, `[4] → {[5]}`, `[5] → ∅`. -/
theorem example_abc_parents :
    arithMulAddEGraph.parents 0 = {4} ∧
    arithMulAddEGraph.parents 1 = {3} ∧
    arithMulAddEGraph.parents 2 = {3} ∧
    arithMulAddEGraph.parents 3 = {4} ∧
    arithMulAddEGraph.parents 4 = ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext p <;> rw [EGraph.mem_parents_iff] <;>
    fin_cases p <;> simp [arithMulAddEGraph]

/-- E-class `4` (corresponding to `[5]`) represents `a · (b + c)`. -/
theorem example_abc_represents : arithMulAddEGraph.Represents 4 abcTargetTerm := by
  have ha : arithMulAddEGraph.Represents 0 (Term.func (l := 0) ABCConst.a Fin.elim0) :=
    EGraph.Represents.func (G := arithMulAddEGraph) (r := 0) ABCConst.a Fin.elim0 Fin.elim0
      ((Partition.discrete 5).refl 0) (Finset.mem_singleton_self _) (fun i ↦ Fin.elim0 i)
  have hb : arithMulAddEGraph.Represents 1 (Term.func (l := 0) ABCConst.b Fin.elim0) :=
    EGraph.Represents.func (G := arithMulAddEGraph) (r := 0) ABCConst.b Fin.elim0 Fin.elim0
      ((Partition.discrete 5).refl 1) (Finset.mem_singleton_self _) (fun i ↦ Fin.elim0 i)
  have hc : arithMulAddEGraph.Represents 2 (Term.func (l := 0) ABCConst.c Fin.elim0) :=
    EGraph.Represents.func (G := arithMulAddEGraph) (r := 0) ABCConst.c Fin.elim0 Fin.elim0
      ((Partition.discrete 5).refl 2) (Finset.mem_singleton_self _) (fun i ↦ Fin.elim0 i)
  have hbc : arithMulAddEGraph.Represents 3
      (Term.func (l := 2) ABCBin.add
        ![Term.func (l := 0) ABCConst.b Fin.elim0, Term.func (l := 0) ABCConst.c Fin.elim0]) :=
    EGraph.Represents.func (G := arithMulAddEGraph) (r := 2) ABCBin.add ![1, 2] _
      ((Partition.discrete 5).refl 3) (Finset.mem_singleton_self _)
      (fun i ↦ by fin_cases i <;> assumption)
  exact EGraph.Represents.func (G := arithMulAddEGraph) (r := 2) ABCBin.mul ![0, 3] _
    ((Partition.discrete 5).refl 4) (Finset.mem_singleton_self _)
    (fun i ↦ by fin_cases i <;> assumption)

end ExampleABC

/-! ### Examples 2 & 3: `max(x, y)` and `max(x, y) - min(x, y) = |x - y|` (`main.tex:394-431`) -/

section ExampleMaxMin

/-- Nullary symbols `x, y, true, false` for the Section 3 `max`/`min` examples. -/
inductive MaxMinConst : Type
  | x | y | ttrue | tfalse
  deriving DecidableEq

/-- Unary symbol `abs` (`|·|`). -/
inductive MaxMinUnary : Type
  | abs
  deriving DecidableEq

/-- Binary symbols `<`, `max`, `min`, `-`. -/
inductive MaxMinBin : Type
  | lt | max | min | sub
  deriving DecidableEq

/-- First-order signature `{x, y, true, false, |·|, <, max, min, -}` (`main.tex:394-431`). -/
@[expose]
def maxMinLang : Language.{0, 0} where
  Functions
    | 0 => MaxMinConst
    | 1 => MaxMinUnary
    | 2 => MaxMinBin
    | _ => Empty
  Relations _ := Empty

/-- Decidable equality on function symbols of `maxMinLang`. -/
instance instDecidableEqMaxMinLang : ∀ r, DecidableEq (maxMinLang.Functions r)
  | 0 => inferInstanceAs (DecidableEq MaxMinConst)
  | 1 => inferInstanceAs (DecidableEq MaxMinUnary)
  | 2 => inferInstanceAs (DecidableEq MaxMinBin)
  | _ + 3 => inferInstanceAs (DecidableEq Empty)

/-- Ground term constructors for `maxMinLang`. -/
def mmX : maxMinLang.Term Empty := Term.func (l := 0) MaxMinConst.x Fin.elim0
/-- Ground term `y`. -/
def mmY : maxMinLang.Term Empty := Term.func (l := 0) MaxMinConst.y Fin.elim0
/-- Ground term `true`. -/
def mmTrue : maxMinLang.Term Empty := Term.func (l := 0) MaxMinConst.ttrue Fin.elim0
/-- Ground term `false`. -/
def mmFalse : maxMinLang.Term Empty := Term.func (l := 0) MaxMinConst.tfalse Fin.elim0
/-- Ground term `x < y`. -/
def mmXLtY : maxMinLang.Term Empty := Term.func (l := 2) MaxMinBin.lt ![mmX, mmY]
/-- Ground term `max(x, y)`. -/
def mmMaxXY : maxMinLang.Term Empty := Term.func (l := 2) MaxMinBin.max ![mmX, mmY]
/-- Ground term `min(x, y)`. -/
def mmMinXY : maxMinLang.Term Empty := Term.func (l := 2) MaxMinBin.min ![mmX, mmY]
/-- Ground term `x - y`. -/
def mmXSubY : maxMinLang.Term Empty := Term.func (l := 2) MaxMinBin.sub ![mmX, mmY]
/-- Ground term `y - x`. -/
def mmYSubX : maxMinLang.Term Empty := Term.func (l := 2) MaxMinBin.sub ![mmY, mmX]
/-- Ground term `max(x, y) - min(x, y)`. -/
def mmMaxSubMin : maxMinLang.Term Empty := Term.func (l := 2) MaxMinBin.sub ![mmMaxXY, mmMinXY]
/-- Ground term `|x - y|`. -/
def mmAbsXSubY : maxMinLang.Term Empty := Term.func (l := 1) MaxMinUnary.abs ![mmXSubY]

/-- Colored e-graph from Figures 1–2 (`main.tex:394-431`) with two color layers (`true` = blue
for `x < y`, `false` = red for `x ≥ y`) and 11 e-classes:
`0: x`, `1: y`, `2: true`, `3: false`, `4: x < y`, `5: max(x, y)`, `6: min(x, y)`,
`7: x - y`, `8: y - x`, `9: max(x, y) - min(x, y)`, `10: |x - y|`. -/
def maxMinColoredEGraph : ColoredEGraph maxMinLang Bool 11 where
  black := Partition.discrete 11
  overlay
    | true =>
      -- Blue (`x < y`): `(x < y) = true`, `max(x,y) = y`, `min(x,y) = x`, `|x - y| = y - x`.
      ((((Partition.discrete 11).merge 4 2).merge 5 1).merge 6 0).merge 10 8
    | false =>
      -- Red (`x ≥ y`): `(x < y) = false`, `max(x,y) = x`, `min(x,y) = y`, `|x - y| = x - y`.
      ((((Partition.discrete 11).merge 4 3).merge 5 0).merge 6 1).merge 10 7
  nodes
    | 0 => {ENode.mk 0 MaxMinConst.x Fin.elim0}
    | 1 => {ENode.mk 0 MaxMinConst.y Fin.elim0}
    | 2 => {ENode.mk 0 MaxMinConst.ttrue Fin.elim0}
    | 3 => {ENode.mk 0 MaxMinConst.tfalse Fin.elim0}
    | 4 => {ENode.mk 2 MaxMinBin.lt ![0, 1]}
    | 5 => {ENode.mk 2 MaxMinBin.max ![0, 1]}
    | 6 => {ENode.mk 2 MaxMinBin.min ![0, 1]}
    | 7 => {ENode.mk 2 MaxMinBin.sub ![0, 1]}
    | 8 => {ENode.mk 2 MaxMinBin.sub ![1, 0]}
    | 9 => {ENode.mk 2 MaxMinBin.sub ![5, 6]}
    | 10 => {ENode.mk 1 MaxMinUnary.abs ![7]}

private theorem maxMin_black_represents_all :
    maxMinColoredEGraph.blackEGraph.Represents 0 mmX ∧
    maxMinColoredEGraph.blackEGraph.Represents 1 mmY ∧
    maxMinColoredEGraph.blackEGraph.Represents 5 mmMaxXY ∧
    maxMinColoredEGraph.blackEGraph.Represents 6 mmMinXY ∧
    maxMinColoredEGraph.blackEGraph.Represents 7 mmXSubY ∧
    maxMinColoredEGraph.blackEGraph.Represents 8 mmYSubX ∧
    maxMinColoredEGraph.blackEGraph.Represents 9 mmMaxSubMin ∧
    maxMinColoredEGraph.blackEGraph.Represents 10 mmAbsXSubY := by
  have hx : maxMinColoredEGraph.blackEGraph.Represents 0 mmX :=
    EGraph.Represents.func (G := maxMinColoredEGraph.blackEGraph) (r := 0) MaxMinConst.x
      Fin.elim0 Fin.elim0 (maxMinColoredEGraph.blackEGraph.partition.refl 0)
      (by rw [ColoredEGraph.blackEGraph_nodes]; exact Finset.mem_singleton_self _)
      (fun i ↦ Fin.elim0 i)
  have hy : maxMinColoredEGraph.blackEGraph.Represents 1 mmY :=
    EGraph.Represents.func (G := maxMinColoredEGraph.blackEGraph) (r := 0) MaxMinConst.y
      Fin.elim0 Fin.elim0 (maxMinColoredEGraph.blackEGraph.partition.refl 1)
      (by rw [ColoredEGraph.blackEGraph_nodes]; exact Finset.mem_singleton_self _)
      (fun i ↦ Fin.elim0 i)
  have hmax : maxMinColoredEGraph.blackEGraph.Represents 5 mmMaxXY :=
    EGraph.Represents.func (G := maxMinColoredEGraph.blackEGraph) (r := 2) MaxMinBin.max
      ![0, 1] ![mmX, mmY] (maxMinColoredEGraph.blackEGraph.partition.refl 5)
      (by rw [ColoredEGraph.blackEGraph_nodes]; exact Finset.mem_singleton_self _)
      (fun i ↦ by fin_cases i <;> assumption)
  have hmin : maxMinColoredEGraph.blackEGraph.Represents 6 mmMinXY :=
    EGraph.Represents.func (G := maxMinColoredEGraph.blackEGraph) (r := 2) MaxMinBin.min
      ![0, 1] ![mmX, mmY] (maxMinColoredEGraph.blackEGraph.partition.refl 6)
      (by rw [ColoredEGraph.blackEGraph_nodes]; exact Finset.mem_singleton_self _)
      (fun i ↦ by fin_cases i <;> assumption)
  have hxy : maxMinColoredEGraph.blackEGraph.Represents 7 mmXSubY :=
    EGraph.Represents.func (G := maxMinColoredEGraph.blackEGraph) (r := 2) MaxMinBin.sub
      ![0, 1] ![mmX, mmY] (maxMinColoredEGraph.blackEGraph.partition.refl 7)
      (by rw [ColoredEGraph.blackEGraph_nodes]; exact Finset.mem_singleton_self _)
      (fun i ↦ by fin_cases i <;> assumption)
  have hyx : maxMinColoredEGraph.blackEGraph.Represents 8 mmYSubX :=
    EGraph.Represents.func (G := maxMinColoredEGraph.blackEGraph) (r := 2) MaxMinBin.sub
      ![1, 0] ![mmY, mmX] (maxMinColoredEGraph.blackEGraph.partition.refl 8)
      (by rw [ColoredEGraph.blackEGraph_nodes]; exact Finset.mem_singleton_self _)
      (fun i ↦ by fin_cases i <;> assumption)
  have hsub : maxMinColoredEGraph.blackEGraph.Represents 9 mmMaxSubMin :=
    EGraph.Represents.func (G := maxMinColoredEGraph.blackEGraph) (r := 2) MaxMinBin.sub
      ![5, 6] ![mmMaxXY, mmMinXY] (maxMinColoredEGraph.blackEGraph.partition.refl 9)
      (by rw [ColoredEGraph.blackEGraph_nodes]; exact Finset.mem_singleton_self _)
      (fun i ↦ by fin_cases i <;> assumption)
  have habs : maxMinColoredEGraph.blackEGraph.Represents 10 mmAbsXSubY :=
    EGraph.Represents.func (G := maxMinColoredEGraph.blackEGraph) (r := 1) MaxMinUnary.abs
      ![7] ![mmXSubY] (maxMinColoredEGraph.blackEGraph.partition.refl 10)
      (by rw [ColoredEGraph.blackEGraph_nodes]; exact Finset.mem_singleton_self _)
      (fun i ↦ by fin_cases i; exact hxy)
  exact ⟨hx, hy, hmax, hmin, hxy, hyx, hsub, habs⟩

/-- Figure 1 & Figure 2 (`main.tex:405-431`): after colored rebuilding,
`max(x, y) ≅_blue y`, `max(x, y) ≅_red x`, and in BOTH blue and red layers
`max(x, y) - min(x, y) ≅ |x - y|`, whereas in the black layer `max(x, y)` is neither `x` nor `y`
and `max(x, y) - min(x, y)` is not equal to `|x - y|`. -/
theorem example_max_min_colored_proof :
    let G := maxMinColoredEGraph.rebuildAll
    (G.colorEGraph true).TermEquiv mmMaxXY mmY ∧
    (G.colorEGraph false).TermEquiv mmMaxXY mmX ∧
    (G.colorEGraph true).TermEquiv mmMaxSubMin mmAbsXSubY ∧
    (G.colorEGraph false).TermEquiv mmMaxSubMin mmAbsXSubY ∧
    G.black.rel 5 0 = false ∧
    G.black.rel 5 1 = false ∧
    G.black.rel 9 10 = false := by
  have hreps := maxMin_black_represents_all
  rcases hreps with ⟨hx, hy, hmax, hmin, hxy, hyx, hsub, habs⟩
  have hblk_cong : maxMinColoredEGraph.blackEGraph.IsCongruent := by
    refine EGraph.isCongruent_intro fun e₁ e₂ n₁ hn₁ n₂ hn₂ hcanon ↦ ?_
    by_cases he : e₁ = e₂
    · subst he; exact maxMinColoredEGraph.blackEGraph.partition.refl _
    · rw [ColoredEGraph.blackEGraph_partition] at hcanon ⊢
      rw [ColoredEGraph.blackEGraph_nodes] at hn₁ hn₂
      fin_cases e₁ <;> fin_cases e₂ <;>
        simp only [maxMinColoredEGraph, Finset.mem_singleton] at hn₁ hn₂ <;>
        subst hn₁ <;> subst hn₂ <;>
        first
        | exact absurd rfl he
        | (obtain ⟨h1, h2, h3⟩ := ENode.canon_eq_iff.mp hcanon;
           first
           | exact absurd h1 (by decide)
           | (cases h1;
              first
              | exact absurd (eq_of_heq h2) (by decide)
              | (have h0 := h3 0; dsimp only [Fin.cast_refl, Matrix.cons_val_zero] at h0;
                 exact absurd h0 (by decide))))
  have hblk_reb : maxMinColoredEGraph.blackEGraph.rebuild = maxMinColoredEGraph.blackEGraph :=
    EGraph.rebuild_of_isCongruent hblk_cong
  have hG_blk : maxMinColoredEGraph.rebuildAll.black = Partition.discrete 11 := by
    have h := congrArg (fun E ↦ E.black.partition) maxMinColoredEGraph.toCloneFamily_rebuildAll
    simp only [CloneFamily.rebuildAll_black, ColoredEGraph.toCloneFamily_black, hblk_reb,
      ColoredEGraph.blackEGraph_partition] at h
    exact h
  have hclone_col : ∀ b : Bool,
      maxMinColoredEGraph.rebuildAll.colorEGraph b = (maxMinColoredEGraph.colorEGraph b).rebuild :=
    fun b ↦ by
      have h := congrArg (fun E ↦ E.color b) maxMinColoredEGraph.toCloneFamily_rebuildAll
      simpa only [ColoredEGraph.toCloneFamily_color, CloneFamily.rebuildAll_color] using h
  have hrep_col : ∀ b c t, maxMinColoredEGraph.blackEGraph.Represents c t →
      (maxMinColoredEGraph.rebuildAll.colorEGraph b).Represents c t := by
    intro b c t h
    rw [hclone_col b]
    refine EGraph.represents_mono ?_ ?_ h
    · rw [ColoredEGraph.blackEGraph_partition]
      exact partitionLe_trans (maxMinColoredEGraph.black_le_colorPartition b)
        (by rw [← ColoredEGraph.colorEGraph_partition]; exact EGraph.partitionLe_rebuild _)
    · intro x
      rw [EGraph.rebuild_nodes, ColoredEGraph.blackEGraph_nodes, ColoredEGraph.colorEGraph_nodes]
  have hblue_ov : PartitionLe (maxMinColoredEGraph.overlay true)
      (maxMinColoredEGraph.rebuildAll.colorEGraph true).partition := by
    rw [hclone_col true]
    exact partitionLe_trans
      (by rw [ColoredEGraph.colorEGraph_partition, ColoredEGraph.colorPartition_eq_join]
          exact partitionLe_join_right _ _)
      (EGraph.partitionLe_rebuild (maxMinColoredEGraph.colorEGraph true))
  have hred_ov : PartitionLe (maxMinColoredEGraph.overlay false)
      (maxMinColoredEGraph.rebuildAll.colorEGraph false).partition := by
    rw [hclone_col false]
    exact partitionLe_trans
      (by rw [ColoredEGraph.colorEGraph_partition, ColoredEGraph.colorPartition_eq_join]
          exact partitionLe_join_right _ _)
      (EGraph.partitionLe_rebuild (maxMinColoredEGraph.colorEGraph false))
  have hb51 : (maxMinColoredEGraph.rebuildAll.colorEGraph true).partition.rel 5 1 = true :=
    hblue_ov.rel (by decide)
  have hb60 : (maxMinColoredEGraph.rebuildAll.colorEGraph true).partition.rel 6 0 = true :=
    hblue_ov.rel (by decide)
  have hb108 : (maxMinColoredEGraph.rebuildAll.colorEGraph true).partition.rel 10 8 = true :=
    hblue_ov.rel (by decide)
  have hr50 : (maxMinColoredEGraph.rebuildAll.colorEGraph false).partition.rel 5 0 = true :=
    hred_ov.rel (by decide)
  have hr61 : (maxMinColoredEGraph.rebuildAll.colorEGraph false).partition.rel 6 1 = true :=
    hred_ov.rel (by decide)
  have hr107 : (maxMinColoredEGraph.rebuildAll.colorEGraph false).partition.rel 10 7 = true :=
    hred_ov.rel (by decide)
  have hb_cong : (maxMinColoredEGraph.rebuildAll.colorEGraph true).IsCongruent := by
    rw [hclone_col true]; exact EGraph.rebuild_isCongruent _
  have hr_cong : (maxMinColoredEGraph.rebuildAll.colorEGraph false).IsCongruent := by
    rw [hclone_col false]; exact EGraph.rebuild_isCongruent _
  -- In blue: `sub(5, 6)` and `sub(1, 0)` are congruent because `5 ≅_b 1` and `6 ≅_b 0`!
  have hb98 : (maxMinColoredEGraph.rebuildAll.colorEGraph true).partition.rel 9 8 = true := by
    refine hb_cong.rel (n₁ := ENode.mk 2 MaxMinBin.sub ![5, 6])
      (n₂ := ENode.mk 2 MaxMinBin.sub ![1, 0]) ?_ ?_ ?_
    · rw [hclone_col true, EGraph.rebuild_nodes, ColoredEGraph.colorEGraph_nodes]
      exact Finset.mem_singleton_self _
    · rw [hclone_col true, EGraph.rebuild_nodes, ColoredEGraph.colorEGraph_nodes]
      exact Finset.mem_singleton_self _
    · exact (ENode.canon_mk_eq_iff _ _ _ _).mpr fun i ↦ by fin_cases i <;> assumption
  have hb910 : (maxMinColoredEGraph.rebuildAll.colorEGraph true).partition.rel 9 10 = true :=
    (maxMinColoredEGraph.rebuildAll.colorEGraph true).partition.trans hb98
      ((maxMinColoredEGraph.rebuildAll.colorEGraph true).partition.symm hb108)
  -- In red: `sub(5, 6)` and `sub(0, 1)` are congruent because `5 ≅_r 0` and `6 ≅_r 1`!
  have hr97 : (maxMinColoredEGraph.rebuildAll.colorEGraph false).partition.rel 9 7 = true := by
    refine hr_cong.rel (n₁ := ENode.mk 2 MaxMinBin.sub ![5, 6])
      (n₂ := ENode.mk 2 MaxMinBin.sub ![0, 1]) ?_ ?_ ?_
    · rw [hclone_col false, EGraph.rebuild_nodes, ColoredEGraph.colorEGraph_nodes]
      exact Finset.mem_singleton_self _
    · rw [hclone_col false, EGraph.rebuild_nodes, ColoredEGraph.colorEGraph_nodes]
      exact Finset.mem_singleton_self _
    · exact (ENode.canon_mk_eq_iff _ _ _ _).mpr fun i ↦ by fin_cases i <;> assumption
  have hr910 : (maxMinColoredEGraph.rebuildAll.colorEGraph false).partition.rel 9 10 = true :=
    (maxMinColoredEGraph.rebuildAll.colorEGraph false).partition.trans hr97
      ((maxMinColoredEGraph.rebuildAll.colorEGraph false).partition.symm hr107)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact EGraph.termEquiv_iff.mpr
      ⟨5, hrep_col true 5 _ hmax, EGraph.represents_of_rel hb51 (hrep_col true 1 _ hy)⟩
  · exact EGraph.termEquiv_iff.mpr
      ⟨5, hrep_col false 5 _ hmax, EGraph.represents_of_rel hr50 (hrep_col false 0 _ hx)⟩
  · exact EGraph.termEquiv_iff.mpr
      ⟨9, hrep_col true 9 _ hsub, EGraph.represents_of_rel hb910 (hrep_col true 10 _ habs)⟩
  · exact EGraph.termEquiv_iff.mpr
      ⟨9, hrep_col false 9 _ hsub, EGraph.represents_of_rel hr910 (hrep_col false 10 _ habs)⟩
  · rw [hG_blk]; decide
  · rw [hG_blk]; decide
  · rw [hG_blk]; decide

/-- Standard integer `maxMinLang.Structure` interpreting `x ↦ a`, `y ↦ b`, `true ↦ 1`, `false ↦ 0`,
`lt u v ↦ if u < v then 1 else 0`, `max`, `min`, `-`, and `|·|` on `ℤ`. -/
@[instance_reducible]
def maxMinIntStructure (a b : ℤ) : maxMinLang.Structure ℤ where
  funMap {r} f v :=
    match r, f with
    | 0, MaxMinConst.x => a
    | 0, MaxMinConst.y => b
    | 0, MaxMinConst.ttrue => 1
    | 0, MaxMinConst.tfalse => 0
    | 1, MaxMinUnary.abs => |v 0|
    | 2, MaxMinBin.lt => if v 0 < v 1 then 1 else 0
    | 2, MaxMinBin.max => max (v 0) (v 1)
    | 2, MaxMinBin.min => min (v 0) (v 1)
    | 2, MaxMinBin.sub => v 0 - v 1
    | _ + 3, f => Empty.elim f
  RelMap {_} r _ := Empty.elim r

/-- Semantic case-split proof of `max(a, b) - min(a, b) = |a - b|` for all `a b : ℤ` via
`caseSplit_sound` (`main.tex:413-431`). -/
theorem example_max_min_abs_sound (a b : ℤ) :
    @Term.realize maxMinLang ℤ (maxMinIntStructure a b) Empty Empty.elim mmMaxSubMin =
      @Term.realize maxMinLang ℤ (maxMinIntStructure a b) Empty Empty.elim mmAbsXSubY ∧
      max a b - min a b = |a - b| := by
  let A : Bool → maxMinLang.Term Empty → maxMinLang.Term Empty → Prop
    | true, u, w =>
        (u = mmMaxXY ∧ w = mmY) ∨ (u = mmMinXY ∧ w = mmX) ∨ (u = mmAbsXSubY ∧ w = mmYSubX)
    | false, u, w =>
        (u = mmMaxXY ∧ w = mmX) ∨ (u = mmMinXY ∧ w = mmY) ∨ (u = mmAbsXSubY ∧ w = mmXSubY)
  have hreal :
      @Term.realize maxMinLang ℤ (maxMinIntStructure a b) Empty Empty.elim mmMaxSubMin =
        @Term.realize maxMinLang ℤ (maxMinIntStructure a b) Empty Empty.elim mmAbsXSubY := by
    refine @caseSplit_sound maxMinLang Empty Bool ℤ (maxMinIntStructure a b) Empty.elim
      (fun _ _ ↦ False) A (fun h ↦ False.elim h) ?_ _ _ ?_
    · by_cases hab : a < b
      · refine ⟨true, ?_⟩
        rintro u w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · change max a b = b; exact max_eq_right (le_of_lt hab)
        · change min a b = a; exact min_eq_left (le_of_lt hab)
        · change |a - b| = b - a; rw [abs_of_neg (sub_neg.mpr hab), neg_sub]
      · refine ⟨false, ?_⟩
        rintro u w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · change max a b = a; exact max_eq_left (not_lt.mp hab)
        · change min a b = b; exact min_eq_right (not_lt.mp hab)
        · change |a - b| = a - b; exact abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hab))
    · intro c
      cases c
      · have h1 : CongruenceClosure (fun u w ↦ False ∨ A false u w) mmMaxXY mmX :=
          CongruenceClosure.rel (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have h2 : CongruenceClosure (fun u w ↦ False ∨ A false u w) mmMinXY mmY :=
          CongruenceClosure.rel (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have h3 : CongruenceClosure (fun u w ↦ False ∨ A false u w) mmAbsXSubY mmXSubY :=
          CongruenceClosure.rel (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        have hsub : CongruenceClosure (fun u w ↦ False ∨ A false u w) mmMaxSubMin mmXSubY :=
          CongruenceClosure.cong (L := maxMinLang) (n := 2) MaxMinBin.sub
            fun i ↦ by fin_cases i <;> assumption
        exact CongruenceClosure.trans hsub (CongruenceClosure.symm h3)
      · have h1 : CongruenceClosure (fun u w ↦ False ∨ A true u w) mmMaxXY mmY :=
          CongruenceClosure.rel (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have h2 : CongruenceClosure (fun u w ↦ False ∨ A true u w) mmMinXY mmX :=
          CongruenceClosure.rel (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have h3 : CongruenceClosure (fun u w ↦ False ∨ A true u w) mmAbsXSubY mmYSubX :=
          CongruenceClosure.rel (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        have hsub : CongruenceClosure (fun u w ↦ False ∨ A true u w) mmMaxSubMin mmYSubX :=
          CongruenceClosure.cong (L := maxMinLang) (n := 2) MaxMinBin.sub
            fun i ↦ by fin_cases i <;> assumption
        exact CongruenceClosure.trans hsub (CongruenceClosure.symm h3)
  exact ⟨hreal, hreal⟩

end ExampleMaxMin

/-! ### Example 4: Section 1 `filter` Case-Split and 16-Case Commutativity (`main.tex:162-208`) -/

section ExampleFilter

/-- Section 1 `filter` case-split identity (`main.tex:162-189, 204-208`):
`filter q (filter p [x, y]) = filter p (filter q [x, y])` holds via the 16-color case split over
`(p x, p y, q x, q y) : Fin 4 → Bool` (matching `×16` in `main.tex:189`). -/
theorem example_filter_comm_16cases {α : Type*} (p q : α → Bool) (x y : α) :
    ([x, y].filter p).filter q = ([x, y].filter q).filter p ∧
      Fintype.card (Fin 4 → Bool) = 16 := by
  refine ⟨?_, ?_⟩
  · cases hpx : p x <;> cases hpy : p y <;> cases hqx : q x <;> cases hqy : q y <;>
      simp [hpx, hpy, hqx, hqy]
  · simpa only [nested_binary_splits_clone_count] using (by decide : 2 ^ 4 = 16)

end ExampleFilter

/-! ### Example 5: Duplicate E-Matching & Representation Count (`main.tex:597-611`) -/

section ExampleMulOne

/-- Nullary symbols `1, x, y` for the Section 4 duplicate-match example (`main.tex:597-602`). -/
inductive MulOneConst : Type
  | one | x | y
  deriving DecidableEq

/-- Binary symbol `·` for the Section 4 duplicate-match example. -/
inductive MulOneBin : Type
  | mul
  deriving DecidableEq

/-- First-order signature `{1, x, y, ·}` (`main.tex:597-602`). -/
@[expose]
def mulOneLang : Language.{0, 0} where
  Functions
    | 0 => MulOneConst
    | 2 => MulOneBin
    | _ => Empty
  Relations _ := Empty

/-- Decidable equality on function symbols of `mulOneLang`. -/
instance instDecidableEqMulOneLang : ∀ r, DecidableEq (mulOneLang.Functions r)
  | 0 => inferInstanceAs (DecidableEq MulOneConst)
  | 2 => inferInstanceAs (DecidableEq MulOneBin)
  | 1 => inferInstanceAs (DecidableEq Empty)
  | _ + 3 => inferInstanceAs (DecidableEq Empty)

/-- Colored e-graph from Section 4 (`main.tex:597-602`) representing `1·1`, `1·x`, `1·y`, `x·y`
with blue assumption `x ≅_b y`:
`0: 1`, `1: x`, `2: y`, `3: 1·1`, `4: 1·x`, `5: 1·y`, `6: x·y`. -/
def mulOneColoredEGraph : ColoredEGraph mulOneLang Bool 7 where
  black := Partition.discrete 7
  overlay
    | true => ((Partition.discrete 7).merge 1 2).merge 4 5
    | false => Partition.discrete 7
  nodes
    | 0 => {ENode.mk 0 MulOneConst.one Fin.elim0}
    | 1 => {ENode.mk 0 MulOneConst.x Fin.elim0}
    | 2 => {ENode.mk 0 MulOneConst.y Fin.elim0}
    | 3 => {ENode.mk 2 MulOneBin.mul ![0, 0]}
    | 4 => {ENode.mk 2 MulOneBin.mul ![0, 1]}
    | 5 => {ENode.mk 2 MulOneBin.mul ![0, 2]}
    | 6 => {ENode.mk 2 MulOneBin.mul ![1, 2]}

/-- Pattern `1 · ?v` (`main.tex:600`). -/
def mulOnePattern : mulOneLang.Term Unit :=
  Term.func (l := 2) MulOneBin.mul ![Term.func (l := 0) MulOneConst.one Fin.elim0, Term.var ()]

/-- Section 4 duplicate-match & combinatorial blowup verification (`main.tex:597-611`):
1. Pattern `1 · ?v` matches with all 3 distinct black IDs `v ∈ {0, 1, 2}` (`1, x, y`) in blue.
2. Modulo blue equivalence (`x ≅_b y`), those 3 matches collapse to only 2 blue equivalence
   classes (`[1]_b` and `[x]_b = [y]_b`).
3. For e-node `mul(1, x)`, `blackCanonNodesFor` has exact cardinality `|[1]_b| * |[x]_b| = 1 * 2
   = 2` (`1 · x` and `1 · y`). -/
theorem example_mulOne_matches_3_vs_2 :
    (∀ v ∈ ({0, 1, 2} : Finset (Fin 7)),
      ∃ c : Fin 7, mulOneColoredEGraph.SiblingMatches true c mulOnePattern (fun _ ↦ v)) ∧
    ({0, 1, 2} : Finset (Fin 7)).card = 3 ∧
    (({0, 1, 2} : Finset (Fin 7)).image
      (partitionRep (mulOneColoredEGraph.colorPartition true))).card = 2 ∧
    (blackCanonNodesFor (L := mulOneLang) (r := 2) mulOneColoredEGraph.black
      (mulOneColoredEGraph.colorPartition true) MulOneBin.mul ![0, 1]).card = 2 := by
  have hblue_eq : mulOneColoredEGraph.colorPartition true =
      ((Partition.discrete 7).merge 1 2).merge 4 5 := by
    rw [ColoredEGraph.colorPartition_eq_join]
    exact partitionJoin_of_le_right (partitionLe_discrete _)
  have h1 : ∀ v ∈ ({0, 1, 2} : Finset (Fin 7)),
      ∃ c : Fin 7, mulOneColoredEGraph.SiblingMatches true c mulOnePattern (fun _ ↦ v) := by
    intro v hv
    have hm1 : mulOneColoredEGraph.SiblingMatches true 0
        (Term.func (l := 0) MulOneConst.one Fin.elim0) (fun _ : Unit ↦ v) :=
      ColoredEGraph.SiblingMatches.func
        ((mulOneColoredEGraph.mem_colorSiblings_iff true 0 0).mpr (Partition.rel_refl _ 0))
        (Finset.mem_singleton_self _) (fun i ↦ Fin.elim0 i)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · refine ⟨3, ColoredEGraph.SiblingMatches.func
        ((mulOneColoredEGraph.mem_colorSiblings_iff true 3 3).mpr (Partition.rel_refl _ 3))
        (Finset.mem_singleton_self _) fun i ↦ ?_⟩
      fin_cases i
      · exact hm1
      · exact ColoredEGraph.SiblingMatches.var
          ((mulOneColoredEGraph.mem_colorSiblings_iff true 0 0).mpr (Partition.rel_refl _ 0))
    · refine ⟨4, ColoredEGraph.SiblingMatches.func
        ((mulOneColoredEGraph.mem_colorSiblings_iff true 4 4).mpr (Partition.rel_refl _ 4))
        (Finset.mem_singleton_self _) fun i ↦ ?_⟩
      fin_cases i
      · exact hm1
      · exact ColoredEGraph.SiblingMatches.var
          ((mulOneColoredEGraph.mem_colorSiblings_iff true 1 1).mpr (Partition.rel_refl _ 1))
    · refine ⟨5, ColoredEGraph.SiblingMatches.func
        ((mulOneColoredEGraph.mem_colorSiblings_iff true 5 5).mpr (Partition.rel_refl _ 5))
        (Finset.mem_singleton_self _) fun i ↦ ?_⟩
      fin_cases i
      · exact hm1
      · exact ColoredEGraph.SiblingMatches.var
          ((mulOneColoredEGraph.mem_colorSiblings_iff true 2 2).mpr (Partition.rel_refl _ 2))
  have hrep12 : partitionRep (mulOneColoredEGraph.colorPartition true) 1 =
      partitionRep (mulOneColoredEGraph.colorPartition true) 2 := by
    rw [partitionRep_eq_iff, hblue_eq]
    decide
  have hrep01 : partitionRep (mulOneColoredEGraph.colorPartition true) 0 ≠
      partitionRep (mulOneColoredEGraph.colorPartition true) 1 := by
    intro h
    have hr := (partitionRep_eq_iff _ _ _).mp h
    rw [hblue_eq] at hr
    exact absurd hr (by decide)
  have hcard2 : (({0, 1, 2} : Finset (Fin 7)).image
      (partitionRep (mulOneColoredEGraph.colorPartition true))).card = 2 := by
    have himg : ({0, 1, 2} : Finset (Fin 7)).image
        (partitionRep (mulOneColoredEGraph.colorPartition true)) =
        {partitionRep (mulOneColoredEGraph.colorPartition true) 0,
         partitionRep (mulOneColoredEGraph.colorPartition true) 1} := by
      ext z
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl | rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr hrep12.symm
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, rfl⟩
        · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
    rw [himg, Finset.card_pair hrep01]
  have hreps0 : blackRepsInColorClass mulOneColoredEGraph.black
      (mulOneColoredEGraph.colorPartition true) 0 = {0} := by
    ext r
    rw [mem_blackRepsInColorClass_iff, hblue_eq]
    simp only [mulOneColoredEGraph, partitionRep_discrete, exists_eq_right, Finset.mem_singleton]
    fin_cases r <;> decide
  have hreps1 : blackRepsInColorClass mulOneColoredEGraph.black
      (mulOneColoredEGraph.colorPartition true) 1 = {1, 2} := by
    ext r
    rw [mem_blackRepsInColorClass_iff, hblue_eq]
    simp only [mulOneColoredEGraph, partitionRep_discrete, exists_eq_right,
      Finset.mem_insert, Finset.mem_singleton]
    fin_cases r <;> decide
  have hcomb : (blackCanonNodesFor (L := mulOneLang) (r := 2) mulOneColoredEGraph.black
      (mulOneColoredEGraph.colorPartition true) (MulOneBin.mul : mulOneLang.Functions 2)
      ![0, 1]).card = 2 := by
    refine (card_blackCanonNodesFor (L := mulOneLang) (r := 2) mulOneColoredEGraph.black
      (mulOneColoredEGraph.colorPartition true) (MulOneBin.mul : mulOneLang.Functions 2)
      ![0, 1]).trans ?_
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hreps0, hreps1]
    decide
  exact ⟨h1, by decide, hcard2, hcomb⟩

end ExampleMulOne

/-! ### Example 6: Rebuild Depth Reduction (`main.tex:661-664`) -/

section ExampleFGRebuild

/-- Nullary symbols `x, y` for the Section 4.2 rebuild-depth example (`main.tex:661-664`). -/
inductive FGConst : Type
  | x | y
  deriving DecidableEq

/-- Unary symbols `f, g` for the Section 4.2 rebuild-depth example. -/
inductive FGUnary : Type
  | f | g
  deriving DecidableEq

/-- First-order signature `{x, y, f, g}` (`main.tex:661-664`). -/
@[expose]
def fgLang : Language.{0, 0} where
  Functions
    | 0 => FGConst
    | 1 => FGUnary
    | _ => Empty
  Relations _ := Empty

/-- Decidable equality on function symbols of `fgLang`. -/
instance instDecidableEqFGLang : ∀ r, DecidableEq (fgLang.Functions r)
  | 0 => inferInstanceAs (DecidableEq FGConst)
  | 1 => inferInstanceAs (DecidableEq FGUnary)
  | _ + 2 => inferInstanceAs (DecidableEq Empty)

/-- Optimized colored e-graph from Section 4.2 (`main.tex:661-664`):
`0: x`, `1: y`, `2: f(x)`, `3: f(y)`, `4: g(y)`, `5: f(f(x))`, `6: f(g(y))`,
with blue assumption `g(y) ≅_b f(y)` (`3 ≅_b 4`) and black union `x ≅ y` (`0 ≅ 1`). -/
def fgRebuildOptGraph : OptColoredEGraph fgLang Bool 7 where
  black := (Partition.discrete 7).merge 0 1
  overlay
    | true => (Partition.discrete 7).merge 3 4
    | false => Partition.discrete 7
  blackNodes
    | 0 => {ENode.mk 0 FGConst.x Fin.elim0}
    | 1 => {ENode.mk 0 FGConst.y Fin.elim0}
    | 2 => {ENode.mk 1 FGUnary.f ![0]}
    | 3 => {ENode.mk 1 FGUnary.f ![1]}
    | 4 => {ENode.mk 1 FGUnary.g ![1]}
    | 5 => {ENode.mk 1 FGUnary.f ![2]}
    | 6 => {ENode.mk 1 FGUnary.f ![4]}
  coloredNodes _ _ := ∅

private theorem fg_nodes_eq :
    fgRebuildOptGraph.effectiveNodes true = fgRebuildOptGraph.blackNodes := by
  funext e
  rw [OptColoredEGraph.effectiveNodes_eq]
  simp [fgRebuildOptGraph]

private theorem fg_black_rebuild_partition :
    fgRebuildOptGraph.blackEGraph.rebuild.partition =
      ((Partition.discrete 7).merge 0 1).merge 2 3 := by
  let p1 := ((Partition.discrete 7).merge 0 1).merge 2 3
  have h12 : PartitionLe fgRebuildOptGraph.blackEGraph.partition p1 := by
    rw [OptColoredEGraph.blackEGraph_partition]
    exact partitionLe_merge _ 2 3
  have hcong1 : (EGraph.mk p1 fgRebuildOptGraph.blackNodes).IsCongruent := by
    refine EGraph.isCongruent_intro fun e₁ e₂ n₁ hn₁ n₂ hn₂ hcanon ↦ ?_
    by_cases he : e₁ = e₂
    · subst he; exact p1.refl _
    · fin_cases e₁ <;> fin_cases e₂ <;>
        simp only [fgRebuildOptGraph, Finset.mem_singleton] at hn₁ hn₂ <;>
        subst hn₁ <;> subst hn₂ <;>
        first
        | exact absurd rfl he
        | (dsimp only [p1]; decide)
        | (obtain ⟨h1, h2, h3⟩ := ENode.canon_eq_iff.mp hcanon;
           first
           | exact absurd h1 (by decide)
           | (cases h1;
              first
              | exact absurd (eq_of_heq h2) (by decide)
              | (have h0 := h3 0; dsimp only [Fin.cast_refl, Matrix.cons_val_zero] at h0;
                 exact absurd h0 (by decide))))
  have hle : PartitionLe fgRebuildOptGraph.blackEGraph.rebuild.partition p1 := by
    rw [← OptColoredEGraph.blackEGraph_nodes] at hcong1
    exact EGraph.rebuild_minimal h12 hcong1
  have h23 : fgRebuildOptGraph.blackEGraph.rebuild.partition.rel 2 3 = true := by
    refine (EGraph.rebuild_isCongruent fgRebuildOptGraph.blackEGraph).rel
      (n₁ := ENode.mk 1 FGUnary.f ![0]) (n₂ := ENode.mk 1 FGUnary.f ![1])
      (by rw [EGraph.rebuild_nodes, OptColoredEGraph.blackEGraph_nodes];
          exact Finset.mem_singleton_self _)
      (by rw [EGraph.rebuild_nodes, OptColoredEGraph.blackEGraph_nodes];
          exact Finset.mem_singleton_self _) ?_
    refine (ENode.canon_mk_eq_iff _ _ _ _).mpr fun i ↦ ?_
    fin_cases i
    exact (EGraph.partitionLe_rebuild fgRebuildOptGraph.blackEGraph).rel
      (by rw [OptColoredEGraph.blackEGraph_partition]; decide)
  have hge : PartitionLe p1 fgRebuildOptGraph.blackEGraph.rebuild.partition :=
    merge_le_of_le (by
      have h := EGraph.partitionLe_rebuild fgRebuildOptGraph.blackEGraph
      rwa [OptColoredEGraph.blackEGraph_partition] at h) h23
  exact partitionLe_antisymm hle hge

private theorem fg_blue_init_partition :
    fgRebuildOptGraph.colorPartition true = ((Partition.discrete 7).merge 0 1).merge 3 4 := by
  rw [OptColoredEGraph.colorPartition_eq_join]
  simp only [fgRebuildOptGraph]
  rw [partitionJoin_merge_right, partitionJoin_of_le_left (partitionLe_discrete _)]

private theorem fg_blue_afterBlack_partition :
    (fgRebuildOptGraph.colorAfterBlackRebuild true).partition =
      (((Partition.discrete 7).merge 0 1).merge 3 4).merge 2 3 := by
  rw [OptColoredEGraph.colorAfterBlackRebuild_partition, fg_black_rebuild_partition,
    fg_blue_init_partition, partitionJoin_merge_left,
    partitionJoin_of_le_right (partitionLe_merge _ 3 4)]

/-- Section 4.2 rebuild-depth theorem (`main.tex:661-664`):
on `{x, y, f(x), f(y), g(y), f(f(x)), f(g(y))}` with blue `g(y) ≅_b f(y)` and black union `x ≅ y`:
1. Naive blue rebuilding takes **exact depth 2** (`rebuildDepth = 2`);
2. Black-reuse blue rebuilding takes **exact depth 1** (`rebuildDepth = 1 < 2`);
3. Both derive `f(f(x)) ≅_b f(g(y))` (`rel 5 6 = true`). -/
theorem example_fg_rebuildDepth_strict_reduction :
    (fgRebuildOptGraph.colorEGraph true).rebuildDepth = 2 ∧
    (fgRebuildOptGraph.colorAfterBlackRebuild true).rebuildDepth = 1 ∧
    (fgRebuildOptGraph.rebuildColorReuseBlack true).partition.rel 5 6 = true := by
  let q0 := ((Partition.discrete 7).merge 0 1).merge 3 4
  let q1 := q0.merge 2 3
  let q2 := q1.merge 5 6
  have hq0_step_eq : (fgRebuildOptGraph.colorEGraph true).rebuildStep.partition = q1 := by
    have hle : PartitionLe (fgRebuildOptGraph.colorEGraph true).rebuildStep.partition q1 := by
      refine EGraph.rebuildStep_le_of_pairs ?_ ?_
      · rw [OptColoredEGraph.colorEGraph_partition, fg_blue_init_partition]
        exact partitionLe_merge q0 2 3
      · intro e₁ e₂ n₁ hn₁ n₂ hn₂ hcanon
        by_cases he : e₁ = e₂
        · subst he; exact q1.refl _
        · rw [OptColoredEGraph.colorEGraph_nodes, fg_nodes_eq] at hn₁ hn₂
          rw [OptColoredEGraph.colorEGraph_partition, fg_blue_init_partition] at hcanon
          fin_cases e₁ <;> fin_cases e₂ <;>
            simp only [fgRebuildOptGraph, Finset.mem_singleton] at hn₁ hn₂ <;>
            subst hn₁ <;> subst hn₂ <;>
            first
            | exact absurd rfl he
            | (dsimp only [q1, q0]; decide)
            | (obtain ⟨h1, h2, h3⟩ := ENode.canon_eq_iff.mp hcanon;
               first
               | exact absurd h1 (by decide)
               | (cases h1;
                  first
                  | exact absurd (eq_of_heq h2) (by decide)
                  | (have h0 := h3 0; dsimp only [Fin.cast_refl, Matrix.cons_val_zero] at h0;
                     exact absurd h0 (by decide))))
    have h23 : (fgRebuildOptGraph.colorEGraph true).rebuildStep.partition.rel 2 3 = true := by
      refine EGraph.rebuildStep_rel_of_colliding
        (n₁ := ENode.mk 1 FGUnary.f ![0]) (n₂ := ENode.mk 1 FGUnary.f ![1])
        (by rw [OptColoredEGraph.colorEGraph_nodes, fg_nodes_eq]; exact Finset.mem_singleton_self _)
        (by rw [OptColoredEGraph.colorEGraph_nodes, fg_nodes_eq]; exact Finset.mem_singleton_self _)
        ?_
      rw [OptColoredEGraph.colorEGraph_partition, fg_blue_init_partition]
      exact (ENode.canon_mk_eq_iff _ _ _ _).mpr fun i ↦ by fin_cases i; decide
    have hq0_le : PartitionLe q0 (fgRebuildOptGraph.colorEGraph true).rebuildStep.partition := by
      have h := EGraph.partitionLe_rebuildStep (fgRebuildOptGraph.colorEGraph true)
      rwa [OptColoredEGraph.colorEGraph_partition, fg_blue_init_partition] at h
    have hge : PartitionLe q1 (fgRebuildOptGraph.colorEGraph true).rebuildStep.partition :=
      merge_le_of_le hq0_le h23
    exact partitionLe_antisymm hle hge
  have hq1_cong_false : ¬ (EGraph.mk q1 fgRebuildOptGraph.blackNodes).IsCongruent := by
    intro hcong
    have h56 : q1.rel 5 6 = true := by
      refine hcong.rel (n₁ := ENode.mk 1 FGUnary.f ![2]) (n₂ := ENode.mk 1 FGUnary.f ![4])
        (Finset.mem_singleton_self _) (Finset.mem_singleton_self _) ?_
      exact (ENode.canon_mk_eq_iff _ _ _ _).mpr fun i ↦ by fin_cases i; decide
    exact absurd h56 (by decide)
  have hq2_cong : (EGraph.mk q2 fgRebuildOptGraph.blackNodes).IsCongruent := by
    refine EGraph.isCongruent_intro fun e₁ e₂ n₁ hn₁ n₂ hn₂ hcanon ↦ ?_
    by_cases he : e₁ = e₂
    · subst he; exact q2.refl _
    · fin_cases e₁ <;> fin_cases e₂ <;>
        simp only [fgRebuildOptGraph, Finset.mem_singleton] at hn₁ hn₂ <;>
        subst hn₁ <;> subst hn₂ <;>
        first
        | exact absurd rfl he
        | (dsimp only [q2, q1, q0]; decide)
        | (obtain ⟨h1, h2, h3⟩ := ENode.canon_eq_iff.mp hcanon;
           first
           | exact absurd h1 (by decide)
           | (cases h1;
              first
              | exact absurd (eq_of_heq h2) (by decide)
              | (have h0 := h3 0; dsimp only [Fin.cast_refl, Matrix.cons_val_zero] at h0;
                 exact absurd h0 (by decide))))
  have hq1_step_eq : (EGraph.mk q1 fgRebuildOptGraph.blackNodes).rebuildStep.partition = q2 := by
    have hle : PartitionLe (EGraph.mk q1 fgRebuildOptGraph.blackNodes).rebuildStep.partition q2 :=
      EGraph.rebuildStep_le_of_isCongruent (partitionLe_merge q1 5 6) hq2_cong
    have h56 :
        (EGraph.mk q1 fgRebuildOptGraph.blackNodes).rebuildStep.partition.rel 5 6 = true := by
      refine EGraph.rebuildStep_rel_of_colliding
        (n₁ := ENode.mk 1 FGUnary.f ![2]) (n₂ := ENode.mk 1 FGUnary.f ![4])
        (Finset.mem_singleton_self _) (Finset.mem_singleton_self _) ?_
      exact (ENode.canon_mk_eq_iff _ _ _ _).mpr fun i ↦ by fin_cases i; decide
    exact partitionLe_antisymm hle
      (merge_le_of_le (EGraph.partitionLe_rebuildStep (EGraph.mk q1 fgRebuildOptGraph.blackNodes))
        h56)
  have hafter_eq : fgRebuildOptGraph.colorAfterBlackRebuild true =
      EGraph.mk q1 fgRebuildOptGraph.blackNodes :=
    EGraph.ext fg_blue_afterBlack_partition
      (by rw [OptColoredEGraph.colorAfterBlackRebuild_nodes]; exact fg_nodes_eq)
  have hnaive1_eq : (fgRebuildOptGraph.colorEGraph true).rebuildIter 1 =
      EGraph.mk q1 fgRebuildOptGraph.blackNodes := by
    apply EGraph.ext
    · simpa only [EGraph.rebuildIter_succ, EGraph.rebuildIter_zero] using hq0_step_eq
    · rw [EGraph.rebuildIter_nodes, OptColoredEGraph.colorEGraph_nodes, fg_nodes_eq]
  have hnaive2_eq : (fgRebuildOptGraph.colorEGraph true).rebuildIter 2 =
      EGraph.mk q2 fgRebuildOptGraph.blackNodes := by
    rw [EGraph.rebuildIter_succ, hnaive1_eq]
    exact EGraph.ext hq1_step_eq (EGraph.rebuildStep_nodes _)
  have hdepth_naive_le : (fgRebuildOptGraph.colorEGraph true).rebuildDepth ≤ 2 := by
    rw [EGraph.rebuildDepth_le_iff, hnaive2_eq]
    exact hq2_cong
  have hdepth_naive_gt1 : ¬ (fgRebuildOptGraph.colorEGraph true).rebuildDepth ≤ 1 := by
    rw [EGraph.rebuildDepth_le_iff, hnaive1_eq]
    exact hq1_cong_false
  have hdepth_reuse_le : (fgRebuildOptGraph.colorAfterBlackRebuild true).rebuildDepth ≤ 1 := by
    rw [EGraph.rebuildDepth_le_iff, hafter_eq, EGraph.rebuildIter_succ, EGraph.rebuildIter_zero]
    have hstep_g : (EGraph.mk q1 fgRebuildOptGraph.blackNodes).rebuildStep =
        EGraph.mk q2 fgRebuildOptGraph.blackNodes :=
      EGraph.ext hq1_step_eq (EGraph.rebuildStep_nodes _)
    rw [hstep_g]
    exact hq2_cong
  have hdepth_reuse_gt0 : ¬ (fgRebuildOptGraph.colorAfterBlackRebuild true).rebuildDepth ≤ 0 := by
    rw [EGraph.rebuildDepth_le_iff, EGraph.rebuildIter_zero, hafter_eq]
    exact hq1_cong_false
  have hreb56 : (fgRebuildOptGraph.rebuildColorReuseBlack true).partition.rel 5 6 = true := by
    have hstep1 : (fgRebuildOptGraph.colorAfterBlackRebuild true).rebuildIter 1 =
        (fgRebuildOptGraph.colorAfterBlackRebuild true).rebuild := by
      refine EGraph.rebuildIter_eq_rebuild_of_isCongruent ?_
      exact (EGraph.rebuildDepth_le_iff _ 1).mp hdepth_reuse_le
    have hpart : (fgRebuildOptGraph.rebuildColorReuseBlack true).partition = q2 := by
      rw [OptColoredEGraph.rebuildColorReuseBlack_eq, ← hstep1, hafter_eq,
        EGraph.rebuildIter_succ, EGraph.rebuildIter_zero]
      exact hq1_step_eq
    rw [hpart]
    decide
  exact ⟨by omega, by omega, hreb56⟩

end ExampleFGRebuild

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section JointWitnesses

/-- Non-degenerate optimized colored e-graph witness over `fgLang` with 5 e-classes and 2 colors,
simultaneously inhabiting `HasUniqueColoredCanon`, strict black-subsumed pruning, dedicated
colored-class minimization (`IsColorDedicated` on two distinct dedicated blue classes merged into
one black class), and non-trivial black + forked matching paths (`ForkedMatchPath`). -/
def jointWitnessOptGraph : OptColoredEGraph fgLang Bool 5 where
  black := (Partition.discrete 5).merge 0 1
  overlay
    | true => ((Partition.discrete 5).merge 2 3).merge 3 4
    | false => Partition.discrete 5
  blackNodes
    | 0 => {ENode.mk 0 FGConst.x Fin.elim0}
    | 1 => {ENode.mk 0 FGConst.y Fin.elim0}
    | 2 => {ENode.mk 1 FGUnary.f ![0]}
    | 3 => ∅
    | 4 => ∅
  coloredNodes
    | true, 3 => {ENode.mk 1 FGUnary.f ![1], ENode.mk 1 FGUnary.g ![0]}
    | true, 4 => {ENode.mk 1 FGUnary.g ![1]}
    | _, _ => ∅

/-- Unconditional joint non-vacuity witness for the Section 4 optimizations (`pruneColor`,
`minimizeColorClasses`, `colorMatchPathEquivBlackSumForked`):
1. E-node `f(1)` in colored class `3` is subsumed by black e-node `f(0)` in class `2` (`0 ≅ 1`
   and `2 ≅_b 3`), so `pruneColor` strictly shrinks colored e-nodes while preserving `Represents`.
2. Classes `3` and `4` are distinct dedicated blue classes (`black.rel 3 4 = false`) in the same
   blue equivalence class (`2 ≅_b 3 ≅_b 4`), so `minimizeColorClasses` merges `3` and `4` in black
   while preserving black representation.
3. Pattern `f(?v)` admits BOTH a pure `BlackMatchPath` (at `2`, `?v ↦ 0`) and a genuinely forked
   `ForkedMatchPath` (at `3`, jumping to strict blue sibling `2`). -/
theorem witness_optColoredEGraph_pruning_minimization_forking :
    (∑ e : Fin 5, ((jointWitnessOptGraph.pruneColor true).coloredNodes true e).card <
      ∑ e : Fin 5, (jointWitnessOptGraph.coloredNodes true e).card) ∧
    (jointWitnessOptGraph.IsColorDedicated true 3 ∧
      jointWitnessOptGraph.IsColorDedicated true 4 ∧
      jointWitnessOptGraph.black.rel 3 4 = false ∧
      (jointWitnessOptGraph.minimizeColorClasses true).black.rel 3 4 = true) ∧
    Nonempty (BlackMatchPath jointWitnessOptGraph 2
      (Term.func (l := 1) FGUnary.f ![Term.var ()]) (fun _ ↦ 0)) ∧
    Nonempty (ForkedMatchPath jointWitnessOptGraph true 3
      (Term.func (l := 1) FGUnary.f ![Term.var ()]) (fun _ ↦ 0)) := by
  have hblue : jointWitnessOptGraph.colorPartition true =
      (((Partition.discrete 5).merge 0 1).merge 2 3).merge 3 4 := by
    rw [OptColoredEGraph.colorPartition_eq_join]
    simp only [jointWitnessOptGraph]
    rw [partitionJoin_merge_right, partitionJoin_merge_right,
      partitionJoin_of_le_left (partitionLe_discrete _)]
  have hsub : jointWitnessOptGraph.isSubsumedByBlack true 3 (ENode.mk 1 FGUnary.f ![1]) := by
    rw [OptColoredEGraph.isSubsumedByBlack_iff]
    refine ⟨2, ?_, ENode.mk 1 FGUnary.f ![0], Finset.mem_singleton_self _, ?_⟩
    · rw [hblue]; decide
    · rw [hblue]
      exact (ENode.canon_mk_eq_iff _ _ _ _).mpr fun i ↦ by fin_cases i; decide
  have hprune : ∑ e : Fin 5, ((jointWitnessOptGraph.pruneColor true).coloredNodes true e).card <
      ∑ e : Fin 5, (jointWitnessOptGraph.coloredNodes true e).card :=
    jointWitnessOptGraph.pruneColor_totalColoredNodes_lt (e₀ := 3)
      (nd₀ := ENode.mk 1 FGUnary.f ![1]) (Finset.mem_insert_self _ _) hsub
  have hded3 : jointWitnessOptGraph.IsColorDedicated true 3 := by
    rw [OptColoredEGraph.isColorDedicated_iff]
    refine ⟨⟨?_, ?_⟩, ⟨ENode.mk 1 FGUnary.f ![1], Finset.mem_insert_self _ _⟩⟩
    · intro a ha
      fin_cases a <;> first | rfl | exact absurd ha (by decide)
    · intro a nd hnd i
      fin_cases a <;> simp only [jointWitnessOptGraph, Finset.mem_singleton,
        Finset.notMem_empty] at hnd
      · subst hnd; exact Fin.elim0 i
      · subst hnd; exact Fin.elim0 i
      · subst hnd; fin_cases i; decide
  have hded4 : jointWitnessOptGraph.IsColorDedicated true 4 := by
    rw [OptColoredEGraph.isColorDedicated_iff]
    refine ⟨⟨?_, ?_⟩, ⟨ENode.mk 1 FGUnary.g ![1], Finset.mem_singleton_self _⟩⟩
    · intro a ha
      fin_cases a <;> first | rfl | exact absurd ha (by decide)
    · intro a nd hnd i
      fin_cases a <;> simp only [jointWitnessOptGraph, Finset.mem_singleton,
        Finset.notMem_empty] at hnd
      · subst hnd; exact Fin.elim0 i
      · subst hnd; exact Fin.elim0 i
      · subst hnd; fin_cases i; decide
  have hmin : (jointWitnessOptGraph.minimizeColorClasses true).black.rel 3 4 = true :=
    jointWitnessOptGraph.minimizeColorClasses_at_most_one_black_class true hded3 hded4
      (by rw [hblue]; decide)
  have hblkMatch : Nonempty (BlackMatchPath jointWitnessOptGraph 2
      (Term.func (l := 1) FGUnary.f ![Term.var ()]) (fun _ ↦ 0)) :=
    ⟨BlackMatchPath.func (e' := 2) (cs := ![0]) (jointWitnessOptGraph.black.refl 2)
      (Finset.mem_singleton_self _) fun
        | ⟨0, _⟩ => BlackMatchPath.var (jointWitnessOptGraph.black.refl 0)⟩
  have hforkMatch : Nonempty (ForkedMatchPath jointWitnessOptGraph true 3
      (Term.func (l := 1) FGUnary.f ![Term.var ()]) (fun _ ↦ 0)) :=
    ⟨ForkedMatchPath.funcHere (e' := 2) (cs := ![0]) (by rw [hblue]; decide)
      ((jointWitnessOptGraph.mem_effectiveNodes_iff true 2 _).mpr
        (Or.inl (Finset.mem_singleton_self _)))
      (Or.inl (by decide)) fun
        | ⟨0, _⟩ => ColorMatchPath.var ((jointWitnessOptGraph.colorPartition true).refl 0)⟩
  exact ⟨hprune, ⟨hded3, hded4, by decide, hmin⟩, hblkMatch, hforkMatch⟩

/-- Unconditional concrete `UnionFindEGraph` witness realizing `arithMulAddEGraph` followed by a
union of e-classes `0` and `1`, certifying `UnionFind.Rep`, effective merge answer `true`, and
the `CslibFrontier` `O(log n)` step bound. -/
theorem witness_unionFindEGraph_realization :
    let U₀ : UnionFindEGraph abcLang 5 :=
      ⟨Cslib.DataStructure.DisjointSet.UnionFind.init 5, arithMulAddEGraph.nodes⟩
    let res := U₀.union 0 1
    res.1.Realizes (arithMulAddEGraph.union 0 1) ∧
    res.2.1 = true ∧
    res.2.2 ≤ 2 * (Nat.log 2 5 + 1) + 1 := by
  have hinit := unionFindEGraph_init 5 arithMulAddEGraph.nodes
  have hcorr := unionFindEGraph_union_correct hinit 0 1
  exact ⟨hcorr.1, hcorr.2.1.trans (by decide), hcorr.2.2⟩

end JointWitnesses

end Papers.arxiv_2305_19203
