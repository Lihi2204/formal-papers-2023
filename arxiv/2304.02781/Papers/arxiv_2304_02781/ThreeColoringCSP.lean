module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Inapproximability
   of sufficient reasons for decision trees", arXiv:2304.02781,
   https://arxiv.org/abs/2304.02781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.PCP.Encoded.Basic
public import CslibFrontier.Logics.Propositional.CNF.UnsatVal
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PCP.Encoded.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gap-Preserving 3-Coloring + Equality CSP from E3SAT

Reduces `GapExactThreeSAT` (`CNF ℕ`) to a `Bool`-labeled 3-coloring + equality CSP (`colorEval`
on `Fin 3`) in polynomial time, preserving perfect completeness and retaining `unsatVal / 24`.

## Main definitions

* `colorEval`, `threeColoringCSP`: binary `{=, ≠}` evaluator on `Fin 3` and the E3SAT reduction.

## Main results

* `wellFormed_threeColoringCSP`, `satisfiable_threeColoringCSP`,
  `unsatVal_threeColoringCSP_ge`, `isPolyTime_threeColoringCSP`.
-/

public section

namespace Papers.arxiv_2304_02781

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Finset
open Turing.MultiTapeTM

/-! ### Part 1: Gap-preserving 3-Coloring + Equality CSP from E3SAT -/

/-- Binary constraint evaluator on `Fin 3`: `true` is disequality (`≠`), `false` is equality (`=`).
-/
@[expose] def colorEval (c : Bool) (a b : Fin 3) : Bool :=
  if c then decide (a ≠ b) else decide (a = b)

@[simp]
theorem colorEval_true (a b : Fin 3) : colorEval true a b = decide (a ≠ b) := rfl

@[simp]
theorem colorEval_false (a b : Fin 3) : colorEval false a b = decide (a = b) := rfl

/-- `colorEval` is symmetric in its two label arguments. -/
theorem colorEval_comm (c : Bool) (a b : Fin 3) : colorEval c a b = colorEval c b a := by
  cases c <;> simp [colorEval, eq_comm]

/-- Vertex index for the positive literal of variable index `i`. -/
@[expose] def posLitVertex (i : ℕ) : ℕ := 3 + 2 * i

/-- Vertex index for the negative literal of variable index `i`. -/
@[expose] def negLitVertex (i : ℕ) : ℕ := 3 + 2 * i + 1

/-- Vertex index for literal `(v, b)` in a formula with variable list `vars`. -/
@[expose] def litVertex (vars : List ℕ) (l : Literal ℕ) : ℕ :=
  if l.2 then posLitVertex (vars.idxOf l.1) else negLitVertex (vars.idxOf l.1)

/-- Variable-consistency triangle edges for variable index `i` (connected to base vertex `2`). -/
@[expose] def varTriangleEdges (i : ℕ) : List (Edge Bool) :=
  [⟨posLitVertex i, negLitVertex i, true⟩,
   ⟨posLitVertex i, 2, true⟩,
   ⟨negLitVertex i, 2, true⟩]

/-- The 21-edge 3-coloring gadget for an E3SAT clause `c` at index `j` (given `vars` and `V`):
three variable triangles (9 edges) and a two-triangle OR gadget (12 edges) connected to palette
vertices `1` (`F`) and `2` (`B`). -/
@[expose] def clauseGadgetEdges (vars : List ℕ) (V : ℕ) (c : Clause ℕ) (j : ℕ) :
    List (Edge Bool) :=
  let l₀ := c.getD 0 (0, true)
  let l₁ := c.getD 1 (0, true)
  let l₂ := c.getD 2 (0, true)
  let i₀ := vars.idxOf l₀.1
  let i₁ := vars.idxOf l₁.1
  let i₂ := vars.idxOf l₂.1
  let base := 3 + 2 * V + 6 * j
  let a₁ := base
  let b₁ := base + 1
  let c₁ := base + 2
  let a₂ := base + 3
  let b₂ := base + 4
  let c₂ := base + 5
  varTriangleEdges i₀ ++ varTriangleEdges i₁ ++ varTriangleEdges i₂ ++
  [⟨a₁, b₁, true⟩, ⟨b₁, c₁, true⟩, ⟨c₁, a₁, true⟩,
   ⟨litVertex vars l₀, a₁, true⟩, ⟨litVertex vars l₁, b₁, true⟩,
   ⟨a₂, b₂, true⟩, ⟨b₂, c₂, true⟩, ⟨c₂, a₂, true⟩,
   ⟨c₁, a₂, true⟩, ⟨litVertex vars l₂, b₂, true⟩,
   ⟨c₂, 1, true⟩, ⟨c₂, 2, true⟩]

/-- The palette triangle edges `(0, 1), (1, 2), (2, 0)`. -/
@[expose] def paletteTriangle : List (Edge Bool) :=
  [⟨0, 1, true⟩, ⟨1, 2, true⟩, ⟨2, 0, true⟩]

/-- Gap-preserving reduction from E3SAT (`CNF ℕ`) to a `Graph Bool` 3-coloring CSP.
Empty formulas map to a single satisfiable palette triangle. -/
@[expose] def threeColoringCSP (φ : CNF ℕ) : Graph Bool :=
  if φ.isEmpty then ⟨3, paletteTriangle⟩
  else
    let vars := φ.vars
    let V := vars.length
    let m := φ.length
    let pal := (List.range m).flatMap fun _ => paletteTriangle
    let cls := (List.range m).flatMap fun j =>
      clauseGadgetEdges vars V (φ.getD j []) j
    ⟨3 + 2 * V + 6 * m, pal ++ cls⟩

/-- Every clause gadget has exactly 21 edges. -/
theorem length_clauseGadgetEdges (vars : List ℕ) (V : ℕ) (c : Clause ℕ) (j : ℕ) :
    (clauseGadgetEdges vars V c j).length = 21 := by
  simp [clauseGadgetEdges, varTriangleEdges]

/-- For a nonempty formula `φ`, `threeColoringCSP φ` has `24 * φ.length` edges. -/
theorem length_edges_threeColoringCSP_of_ne_nil {φ : CNF ℕ} (hne : φ ≠ []) :
    (threeColoringCSP φ).edges.length = 24 * φ.length := by
  have hemp : φ.isEmpty = false := by cases φ <;> simp_all
  simp only [threeColoringCSP, hemp, Bool.false_eq_true, ↓reduceIte, List.length_append,
    List.length_flatMap]
  have h1 : ((List.range φ.length).map fun _ => paletteTriangle.length).sum = 3 * φ.length := by
    simp [paletteTriangle, List.map_const', List.sum_replicate, Nat.mul_comm]
  have h2 : ((List.range φ.length).map fun j =>
      (clauseGadgetEdges φ.vars φ.vars.length (φ.getD j []) j).length).sum =
      21 * φ.length := by
    simp_rw [length_clauseGadgetEdges]
    simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  rw [h1, h2]
  omega

/-- `threeColoringCSP φ` always has at least one edge. -/
theorem edges_threeColoringCSP_ne_nil (φ : CNF ℕ) : (threeColoringCSP φ).edges ≠ [] := by
  intro h
  rcases eq_or_ne φ [] with rfl | hne
  · simp [threeColoringCSP, paletteTriangle] at h
  · have hlen := length_edges_threeColoringCSP_of_ne_nil hne
    rw [h, List.length_nil] at hlen
    have hpos : 0 < φ.length := List.length_pos_iff.mpr hne
    omega

/-- `threeColoringCSP φ` is well-formed on E3SAT formulas (every clause has length 3). -/
theorem wellFormed_threeColoringCSP {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3) :
    (threeColoringCSP φ).WellFormed := by
  rcases eq_or_ne φ [] with rfl | hne
  · intro e he
    simp only [threeColoringCSP, List.isEmpty_nil, ↓reduceIte, paletteTriangle, List.mem_cons,
      List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl | rfl <;> exact ⟨by dsimp; omega, by dsimp; omega⟩
  · have hemp : φ.isEmpty = false := by cases φ <;> simp_all
    intro e he
    simp only [threeColoringCSP, hemp, Bool.false_eq_true, ↓reduceIte, List.mem_append,
      List.mem_flatMap, List.mem_range] at he ⊢
    rcases he with ⟨j, hj, hpal⟩ | ⟨j, hj, hcl⟩
    · simp only [paletteTriangle, List.mem_cons, List.not_mem_nil, or_false] at hpal
      rcases hpal with rfl | rfl | rfl <;> exact ⟨by dsimp; omega, by dsimp; omega⟩
    · have hc : φ.getD j [] ∈ φ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      have hclen : (φ.getD j []).length = 3 := h3 _ hc
      have hidx : ∀ t < 3, φ.vars.idxOf ((φ.getD j []).getD t (0, true)).1 < φ.vars.length := by
        intro t ht
        rw [List.idxOf_lt_length_iff]
        have hmem : (φ.getD j []).getD t (0, true) ∈ φ.getD j [] := by
          have ht' : t < (φ.getD j []).length := by omega
          rw [List.getD_eq_getElem?_getD (l := φ.getD j []), List.getElem?_eq_getElem ht',
            Option.getD_some]
          exact List.getElem_mem ht'
        exact CNF.mem_vars.2 ⟨φ.getD j [], hc, _, hmem⟩
      have hi0 := hidx 0 (by omega)
      have hi1 := hidx 1 (by omega)
      have hi2 := hidx 2 (by omega)
      have hlit : ∀ l : Literal ℕ, φ.vars.idxOf l.1 < φ.vars.length →
          litVertex φ.vars l < 3 + 2 * φ.vars.length + 6 * φ.length := by
        intro l hl
        unfold litVertex posLitVertex negLitVertex
        cases l.2 <;> simp <;> omega
      simp only [clauseGadgetEdges, varTriangleEdges, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hcl
      rcases hcl with (((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals
        simp only [posLitVertex, negLitVertex]
        first
        | exact ⟨by omega, by omega⟩
        | exact ⟨hlit _ hi0, by omega⟩
        | exact ⟨hlit _ hi1, by omega⟩
        | exact ⟨hlit _ hi2, by omega⟩

private theorem fin3_exhaustive {a b c : Fin 3} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a)
    (x : Fin 3) : x = a ∨ x = b ∨ x = c := by
  fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- Helper: if `l` is a literal of `c` and `σ` colors `0, 1, 2` distinctly and satisfies the
variable triangle for `i = vars.idxOf l.1`, and `τ v = decide (σ (posLitVertex (vars.idxOf v))
= σ 0)` falsifies `l`, then `σ (litVertex vars l) = σ 1`. -/
private theorem litVertex_color_of_falsified (vars : List ℕ) (σ : ℕ → Fin 3)
    (h01 : σ 0 ≠ σ 1) (h12 : σ 1 ≠ σ 2) (h20 : σ 2 ≠ σ 0)
    (l : Literal ℕ)
    (hvar : ∀ e ∈ varTriangleEdges (vars.idxOf l.1),
      colorEval e.constraint (σ e.src) (σ e.dst) = true)
    (hfals : Literal.eval (fun v => decide (σ (posLitVertex (vars.idxOf v)) = σ 0)) l = false) :
    σ (litVertex vars l) = σ 1 := by
  have hpne : σ (posLitVertex (vars.idxOf l.1)) ≠ σ (negLitVertex (vars.idxOf l.1)) := by
    have := hvar ⟨posLitVertex (vars.idxOf l.1), negLitVertex (vars.idxOf l.1), true⟩
      (by simp [varTriangleEdges])
    simpa [colorEval] using this
  have hp2 : σ (posLitVertex (vars.idxOf l.1)) ≠ σ 2 := by
    have := hvar ⟨posLitVertex (vars.idxOf l.1), 2, true⟩ (by simp [varTriangleEdges])
    simpa [colorEval] using this
  have hn2 : σ (negLitVertex (vars.idxOf l.1)) ≠ σ 2 := by
    have := hvar ⟨negLitVertex (vars.idxOf l.1), 2, true⟩ (by simp [varTriangleEdges])
    simpa [colorEval] using this
  rcases l with ⟨v, b⟩
  cases b
  · simp only [Literal.eval, beq_false, Bool.not_eq_false', decide_eq_true_eq] at hfals
    simp only [litVertex, Bool.false_eq_true, ↓reduceIte]
    rcases fin3_exhaustive h01 h12 h20 (σ (negLitVertex (vars.idxOf v))) with h | h | h
    · exact absurd (hfals.trans h.symm) hpne
    · exact h
    · exact absurd h hn2
  · simp only [Literal.eval, beq_true, decide_eq_false_iff_not] at hfals
    simp only [litVertex, ↓reduceIte]
    rcases fin3_exhaustive h01 h12 h20 (σ (posLitVertex (vars.idxOf v))) with h | h | h
    · exact absurd h hfals
    · exact h
    · exact absurd h hp2

/-- Helper: a satisfied two-triangle OR gadget with all three inputs colored `σ 1` forces a
contradiction. -/
private theorem clauseGadget_unsat_of_falsified (vars : List ℕ) (V : ℕ) (c : Clause ℕ) (j : ℕ)
    (σ : ℕ → Fin 3) (h01 : σ 0 ≠ σ 1) (h12 : σ 1 ≠ σ 2) (h20 : σ 2 ≠ σ 0)
    (hc : c.length = 3)
    (hfals : c.eval (fun v => decide (σ (posLitVertex (vars.idxOf v)) = σ 0)) = false) :
    ∃ e ∈ clauseGadgetEdges vars V c j, colorEval e.constraint (σ e.src) (σ e.dst) = false := by
  by_contra hall
  push Not at hall
  have hsat : ∀ e ∈ clauseGadgetEdges vars V c j,
      colorEval e.constraint (σ e.src) (σ e.dst) = true := by
    intro e he
    have := hall e he
    cases h : colorEval e.constraint (σ e.src) (σ e.dst) <;> simp_all
  have hfin3 := fin3_exhaustive h01 h12 h20
  have hlit_fals : ∀ t < 3,
      Literal.eval (fun v => decide (σ (posLitVertex (vars.idxOf v)) = σ 0))
        (c.getD t (0, true)) = false := by
    intro t ht
    have hmem : c.getD t (0, true) ∈ c := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem (by omega)
    have hallf := List.any_eq_false.mp hfals (c.getD t (0, true)) hmem
    exact Bool.eq_false_iff.2 hallf
  have hvt : ∀ t, t = 0 ∨ t = 1 ∨ t = 2 →
      ∀ e ∈ varTriangleEdges (vars.idxOf (c.getD t (0, true)).1),
        colorEval e.constraint (σ e.src) (σ e.dst) = true := by
    intro t ht e he
    refine hsat e ?_
    simp only [clauseGadgetEdges, List.mem_append]
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl he))
    · exact Or.inl (Or.inl (Or.inr he))
    · exact Or.inl (Or.inr he)
  have hl0 := litVertex_color_of_falsified vars σ h01 h12 h20 _ (hvt 0 (Or.inl rfl))
    (hlit_fals 0 (by omega))
  have hl1 := litVertex_color_of_falsified vars σ h01 h12 h20 _ (hvt 1 (Or.inr (Or.inl rfl)))
    (hlit_fals 1 (by omega))
  have hl2 := litVertex_color_of_falsified vars σ h01 h12 h20 _ (hvt 2 (Or.inr (Or.inr rfl)))
    (hlit_fals 2 (by omega))
  let base := 3 + 2 * V + 6 * j
  have hne : ∀ e ∈ clauseGadgetEdges vars V c j, e.constraint = true → σ e.src ≠ σ e.dst := by
    intro e he htr
    have := hsat e he
    simpa [colorEval, htr] using this
  have ha1b1 : σ base ≠ σ (base + 1) := hne ⟨base, base + 1, true⟩
    (by simp [clauseGadgetEdges, base]) rfl
  have hb1c1 : σ (base + 1) ≠ σ (base + 2) := hne ⟨base + 1, base + 2, true⟩
    (by simp [clauseGadgetEdges, base]) rfl
  have hc1a1 : σ (base + 2) ≠ σ base := hne ⟨base + 2, base, true⟩
    (by simp [clauseGadgetEdges, base]) rfl
  have ha1l0 : σ (litVertex vars (c.getD 0 (0, true))) ≠ σ base :=
    hne ⟨litVertex vars (c.getD 0 (0, true)), base, true⟩ (by simp [clauseGadgetEdges, base]) rfl
  have hb1l1 : σ (litVertex vars (c.getD 1 (0, true))) ≠ σ (base + 1) :=
    hne ⟨litVertex vars (c.getD 1 (0, true)), base + 1, true⟩
      (by simp [clauseGadgetEdges, base]) rfl
  have ha2b2 : σ (base + 3) ≠ σ (base + 4) := hne ⟨base + 3, base + 4, true⟩
    (by simp [clauseGadgetEdges, base]) rfl
  have hb2c2 : σ (base + 4) ≠ σ (base + 5) := hne ⟨base + 4, base + 5, true⟩
    (by simp [clauseGadgetEdges, base]) rfl
  have hc2a2 : σ (base + 5) ≠ σ (base + 3) := hne ⟨base + 5, base + 3, true⟩
    (by simp [clauseGadgetEdges, base]) rfl
  have ha2c1 : σ (base + 2) ≠ σ (base + 3) := hne ⟨base + 2, base + 3, true⟩
    (by simp [clauseGadgetEdges, base]) rfl
  have hb2l2 : σ (litVertex vars (c.getD 2 (0, true))) ≠ σ (base + 4) :=
    hne ⟨litVertex vars (c.getD 2 (0, true)), base + 4, true⟩
      (by simp [clauseGadgetEdges, base]) rfl
  have hc21 : σ (base + 5) ≠ σ 1 := hne ⟨base + 5, 1, true⟩
    (by simp [clauseGadgetEdges, base]) rfl
  have hc22 : σ (base + 5) ≠ σ 2 := hne ⟨base + 5, 2, true⟩
    (by simp [clauseGadgetEdges, base]) rfl
  rw [hl0] at ha1l0; rw [hl1] at hb1l1; rw [hl2] at hb2l2
  have hc1_eq : σ (base + 2) = σ 1 := by
    rcases hfin3 (σ base) with ha | ha | ha
    · rcases hfin3 (σ (base + 1)) with hb | hb | hb
      · exact absurd (ha.trans hb.symm) ha1b1
      · exact absurd hb.symm hb1l1
      · rcases hfin3 (σ (base + 2)) with hc1 | hc1 | hc1
        · exact absurd (hc1.trans ha.symm) hc1a1
        · exact hc1
        · exact absurd (hb.trans hc1.symm) hb1c1
    · exact absurd ha.symm ha1l0
    · rcases hfin3 (σ (base + 1)) with hb | hb | hb
      · rcases hfin3 (σ (base + 2)) with hc1 | hc1 | hc1
        · exact absurd (hb.trans hc1.symm) hb1c1
        · exact hc1
        · exact absurd (hc1.trans ha.symm) hc1a1
      · exact absurd hb.symm hb1l1
      · exact absurd (ha.trans hb.symm) ha1b1
  rw [hc1_eq] at ha2c1
  rcases hfin3 (σ (base + 3)) with ha | ha | ha
  · rcases hfin3 (σ (base + 4)) with hb | hb | hb
    · exact absurd (ha.trans hb.symm) ha2b2
    · exact absurd hb.symm hb2l2
    · rcases hfin3 (σ (base + 5)) with hc2 | hc2 | hc2
      · exact absurd (hc2.trans ha.symm) hc2a2
      · exact absurd hc2 hc21
      · exact absurd (hb.trans hc2.symm) hb2c2
  · exact absurd ha.symm ha2c1
  · rcases hfin3 (σ (base + 4)) with hb | hb | hb
    · rcases hfin3 (σ (base + 5)) with hc2 | hc2 | hc2
      · exact absurd (hb.trans hc2.symm) hb2c2
      · exact absurd hc2 hc21
      · exact absurd (hc2.trans ha.symm) hc2a2
    · exact absurd hb.symm hb2l2
    · exact absurd (ha.trans hb.symm) ha2b2

/-- Completeness of `threeColoringCSP`: every satisfiable E3SAT formula yields a satisfiable
3-coloring CSP. -/
theorem satisfiable_threeColoringCSP {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3)
    (hsat : φ.Satisfiable) : ((threeColoringCSP φ).toGraph colorEval).Satisfiable := by
  rcases eq_or_ne φ [] with rfl | hne
  · refine ⟨fun v => if v = 0 then 0 else if v = 1 then 1 else 2, fun i => ?_⟩
    fin_cases i <;>
      simp [threeColoringCSP, paletteTriangle, Graph.toGraph, ConstraintGraph.Satisfies, colorEval]
  · obtain ⟨τ, hτ⟩ := hsat
    have hemp : φ.isEmpty = false := by cases φ <;> simp_all
    let vars := φ.vars
    let V := vars.length
    let σ : ℕ → Fin 3 := fun v =>
      if v = 0 then 0
      else if v = 1 then 1
      else if v = 2 then 2
      else if v < 3 + 2 * V then
        let i := (v - 3) / 2
        let side := (v - 3) % 2
        let b := τ (vars.getD i 0)
        if side = 0 then (if b then 0 else 1) else (if b then 1 else 0)
      else
        let j := (v - (3 + 2 * V)) / 6
        let r := (v - (3 + 2 * V)) % 6
        let c := φ.getD j []
        let l₀ := c.getD 0 (0, true)
        let l₁ := c.getD 1 (0, true)
        if Literal.eval τ l₀ then
          if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 0
          else if r = 3 then 1 else if r = 4 then 2 else 0
        else if Literal.eval τ l₁ then
          if r = 0 then 2 else if r = 1 then 1 else if r = 2 then 0
          else if r = 3 then 1 else if r = 4 then 2 else 0
        else
          if r = 0 then 0 else if r = 1 then 2 else if r = 2 then 1
          else if r = 3 then 2 else if r = 4 then 1 else 0
    refine ⟨σ, fun idx => ?_⟩
    generalize he_def : (threeColoringCSP φ).edges.get idx = e
    have hmem : e ∈ (threeColoringCSP φ).edges := he_def ▸ List.get_mem _ _
    simp only [Graph.toGraph, ConstraintGraph.Satisfies, he_def]
    simp only [threeColoringCSP, hemp, Bool.false_eq_true, ↓reduceIte, List.mem_append,
      List.mem_flatMap, List.mem_range] at hmem
    rcases hmem with ⟨j, hj, hpal⟩ | ⟨j, hj, hcl⟩
    · simp only [paletteTriangle, List.mem_cons, List.not_mem_nil, or_false] at hpal
      rcases hpal with rfl | rfl | rfl <;> simp [colorEval, σ]
    · have hcj : φ.getD j [] ∈ φ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      have hclen : (φ.getD j []).length = 3 := h3 _ hcj
      have hceval : (φ.getD j []).eval τ = true := (CNF.eval_eq_true_iff τ φ).1 hτ _ hcj
      have hlit_val : ∀ (l : Literal ℕ), l ∈ φ.getD j [] →
          σ (litVertex vars l) = if Literal.eval τ l then 0 else 1 := by
        intro l hl
        have hi : vars.idxOf l.1 < V :=
          List.idxOf_lt_length_iff.2 (CNF.mem_vars.2 ⟨φ.getD j [], hcj, l.2, hl⟩)
        have hget : vars.getD (vars.idxOf l.1) 0 = l.1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
            List.getElem_idxOf]
        rcases l with ⟨v, b⟩
        dsimp only at hi
        cases b
        · simp only [litVertex, Bool.false_eq_true, ↓reduceIte, negLitVertex, Literal.eval,
            beq_false, σ]
          have h1 : ¬(3 + 2 * vars.idxOf v + 1 = 0) := by omega
          have h2 : ¬(3 + 2 * vars.idxOf v + 1 = 1) := by omega
          have h3' : ¬(3 + 2 * vars.idxOf v + 1 = 2) := by omega
          have h4 : 3 + 2 * vars.idxOf v + 1 < 3 + 2 * V := by omega
          have hdiv : (3 + 2 * vars.idxOf v + 1 - 3) / 2 = vars.idxOf v := by omega
          have hmod : (3 + 2 * vars.idxOf v + 1 - 3) % 2 = 1 := by omega
          simp only [h1, h2, h3', h4, ↓reduceIte, hdiv, hmod, hget]
          cases τ v <;> simp
        · simp only [litVertex, ↓reduceIte, posLitVertex, Literal.eval, beq_true, σ]
          have h1 : ¬(3 + 2 * vars.idxOf v = 0) := by omega
          have h2 : ¬(3 + 2 * vars.idxOf v = 1) := by omega
          have h3' : ¬(3 + 2 * vars.idxOf v = 2) := by omega
          have h4 : 3 + 2 * vars.idxOf v < 3 + 2 * V := by omega
          have hdiv : (3 + 2 * vars.idxOf v - 3) / 2 = vars.idxOf v := by omega
          have hmod : (3 + 2 * vars.idxOf v - 3) % 2 = 0 := by omega
          simp only [h1, h2, h3', h4, ↓reduceIte, hdiv, hmod, hget]
      have hvt_sat : ∀ i < V, ∀ e' ∈ varTriangleEdges i,
          colorEval e'.constraint (σ e'.src) (σ e'.dst) = true := by
        intro i hi e' he'
        have hpos : σ (posLitVertex i) = if τ (vars.getD i 0) then 0 else 1 := by
          simp only [posLitVertex, σ]
          have h4 : 3 + 2 * i < 3 + 2 * V := by omega
          have h2 : ¬(3 + 2 * i = 1) := by omega
          have h3' : ¬(3 + 2 * i = 2) := by omega
          simp [h2, h3', h4]
        have hneg : σ (negLitVertex i) = if τ (vars.getD i 0) then 1 else 0 := by
          simp only [negLitVertex, σ]
          have h4 : 3 + 2 * i + 1 < 3 + 2 * V := by omega
          have h3' : ¬(3 + 2 * i + 1 = 2) := by omega
          have hdiv : (3 + 2 * i - 2) / 2 = i := by omega
          have hmod : (3 + 2 * i - 2) % 2 = 1 := by omega
          simp [h3', h4, hdiv, hmod]
        have h2v : σ 2 = 2 := by simp [σ]
        simp only [varTriangleEdges, List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl | rfl <;>
          simp only [colorEval, ↓reduceIte, hpos, hneg, h2v, decide_eq_true_eq] <;>
          cases τ (vars.getD i 0) <;> decide
      have hidx_lt : ∀ t < 3,
          vars.idxOf ((φ.getD j []).getD t (0, true)).1 < V ∧
            (φ.getD j []).getD t (0, true) ∈ φ.getD j [] := by
        intro t ht
        have ht' : t < (φ.getD j []).length := by omega
        have hmemt : (φ.getD j []).getD t (0, true) ∈ φ.getD j [] := by
          rw [List.getD_eq_getElem?_getD (l := φ.getD j []), List.getElem?_eq_getElem ht',
            Option.getD_some]
          exact List.getElem_mem ht'
        exact ⟨List.idxOf_lt_length_iff.2 (CNF.mem_vars.2 ⟨φ.getD j [], hcj, _, hmemt⟩), hmemt⟩
      have haux : ∀ r < 6,
          σ (3 + 2 * V + 6 * j + r) =
            let c := φ.getD j []
            let l₀ := c.getD 0 (0, true)
            let l₁ := c.getD 1 (0, true)
            if Literal.eval τ l₀ then
              if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 0
              else if r = 3 then 1 else if r = 4 then 2 else 0
            else if Literal.eval τ l₁ then
              if r = 0 then 2 else if r = 1 then 1 else if r = 2 then 0
              else if r = 3 then 1 else if r = 4 then 2 else 0
            else
              if r = 0 then 0 else if r = 1 then 2 else if r = 2 then 1
              else if r = 3 then 2 else if r = 4 then 1 else 0 := by
        intro r hr
        simp only [σ]
        have h2 : ¬(3 + 2 * V + 6 * j + r = 1) := by omega
        have h3' : ¬(3 + 2 * V + 6 * j + r = 2) := by omega
        have h4 : ¬(3 + 2 * V + 6 * j + r < 3 + 2 * V) := by omega
        have hdiv : (3 + 2 * V + 6 * j + r - (3 + 2 * V)) / 6 = j := by omega
        have hmod : (3 + 2 * V + 6 * j + r - (3 + 2 * V)) % 6 = r := by omega
        simp [h2, h3', h4, hdiv, hmod]
      have hor : Literal.eval τ ((φ.getD j []).getD 0 (0, true)) = true ∨
          Literal.eval τ ((φ.getD j []).getD 1 (0, true)) = true ∨
          Literal.eval τ ((φ.getD j []).getD 2 (0, true)) = true := by
        obtain ⟨l, hl, hlt⟩ := List.any_eq_true.mp hceval
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hl
        have ht3 : t < 3 := by omega
        have hget : (φ.getD j []).getD t (0, true) = (φ.getD j [])[t] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
        interval_cases t
        · exact Or.inl (hget ▸ hlt)
        · exact Or.inr (Or.inl (hget ▸ hlt))
        · exact Or.inr (Or.inr (hget ▸ hlt))
      simp only [clauseGadgetEdges, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hcl
      rcases hcl with ((hvt0 | hvt1) | hvt2) | hrem
      · exact hvt_sat _ (hidx_lt 0 (by omega)).1 _ hvt0
      · exact hvt_sat _ (hidx_lt 1 (by omega)).1 _ hvt1
      · exact hvt_sat _ (hidx_lt 2 (by omega)).1 _ hvt2
      · have h0 := hlit_val _ (hidx_lt 0 (by omega)).2
        have h1 := hlit_val _ (hidx_lt 1 (by omega)).2
        have h2 := hlit_val _ (hidx_lt 2 (by omega)).2
        have ha0 := haux 0 (by omega); rw [Nat.add_zero] at ha0
        have ha1 := haux 1 (by omega); have ha2 := haux 2 (by omega)
        have ha3 := haux 3 (by omega); have ha4 := haux 4 (by omega)
        have ha5 := haux 5 (by omega)
        have hσ1 : σ 1 = 1 := by simp [σ]
        have hσ2 : σ 2 = 2 := by simp [σ]
        dsimp only [V, vars] at h0 h1 h2 ha0 ha1 ha2 ha3 ha4 ha5
        generalize Literal.eval τ ((φ.getD j []).getD 0 (0, true)) = b0
          at h0 ha0 ha1 ha2 ha3 ha4 ha5 hor
        generalize Literal.eval τ ((φ.getD j []).getD 1 (0, true)) = b1
          at h1 ha0 ha1 ha2 ha3 ha4 ha5 hor
        generalize Literal.eval τ ((φ.getD j []).getD 2 (0, true)) = b2 at h2 hor
        rcases hrem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          simp only [colorEval, ↓reduceIte, decide_eq_true_eq, h0, h1, h2,
            ha0, ha1, ha2, ha3, ha4, ha5, hσ1, hσ2]
          cases b0 <;> cases b1 <;> cases b2 <;> simp at hor ⊢

/-- Soundness of `threeColoringCSP`: every coloring violates at least `φ.unsatVal / 24` of the
edges. -/
theorem unsatVal_threeColoringCSP_ge {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3) :
    φ.unsatVal / 24 ≤ ((threeColoringCSP φ).toGraph colorEval).unsatVal := by
  rcases eq_or_ne φ [] with rfl | hne
  · have h0 : CNF.unsatVal ([] : CNF ℕ) = 0 := (CNF.unsatVal_eq_zero_iff _).2 ⟨fun _ => false, rfl⟩
    rw [h0, zero_div]
    exact ConstraintGraph.unsatVal_nonneg _
  · have hemp : φ.isEmpty = false := by cases φ <;> simp_all
    have hm : 0 < φ.length := List.length_pos_iff.mpr hne
    have hlen : (threeColoringCSP φ).edges.length = 24 * φ.length :=
      length_edges_threeColoringCSP_of_ne_nil hne
    refine (ConstraintGraph.le_unsatVal_iff _).2 fun σ => ?_
    rw [Graph.unsatFrac_toGraph, hlen]
    by_cases hpal : σ 0 ≠ σ 1 ∧ σ 1 ≠ σ 2 ∧ σ 2 ≠ σ 0
    · obtain ⟨h01, h12, h20⟩ := hpal
      let τ : ℕ → Bool := fun v => decide (σ (posLitVertex (φ.vars.idxOf v)) = σ 0)
      have hcount : φ.countUnsat τ ≤
          (threeColoringCSP φ).edges.countP
            (fun d => !colorEval d.constraint (σ d.src) (σ d.dst)) := by
        have hcls : φ.countUnsat τ ≤
            ((List.range φ.length).flatMap fun j =>
              clauseGadgetEdges φ.vars φ.vars.length (φ.getD j []) j).countP
              (fun d => !colorEval d.constraint (σ d.src) (σ d.dst)) := by
          rw [CNF.countUnsat_eq_card, List.countP_flatMap]
          have h1 : #{j : Fin φ.length | φ[j].eval τ = false} =
              (List.range φ.length).countP (fun j => decide ((φ.getD j []).eval τ = false)) := by
            have hbi : (List.range φ.length).countP
                (fun j => decide ((φ.getD j []).eval τ = false)) =
                #{j : Fin φ.length | (φ.getD j.val []).eval τ = false} := by
              have : ∀ (k : ℕ) (hk : k ≤ φ.length),
                  (List.range k).countP (fun j => decide ((φ.getD j []).eval τ = false)) =
                  #{j : Fin φ.length | j.val < k ∧ (φ.getD j.val []).eval τ = false} := by
                intro k hk
                induction k with
                | zero => simp
                | succ k ih =>
                  rw [List.range_succ, List.countP_append, ih (by omega), List.countP_singleton]
                  have hsplit : ({j : Fin φ.length | j.val < k + 1 ∧
                        (φ.getD j.val []).eval τ = false} : Finset _) =
                      ({j : Fin φ.length | j.val < k ∧
                        (φ.getD j.val []).eval τ = false} : Finset _) ∪
                      if (φ.getD k []).eval τ = false then {⟨k, hk⟩} else ∅ := by
                    ext ⟨j, hj⟩
                    split_ifs with hkf
                    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                        Finset.mem_singleton, Fin.mk.injEq]
                      constructor
                      · intro ⟨h1, h2⟩
                        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with hlt | rfl
                        · exact Or.inl ⟨hlt, h2⟩
                        · exact Or.inr rfl
                      · rintro (⟨hlt, h2⟩ | heq)
                        · exact ⟨Nat.lt_succ_of_lt hlt, h2⟩
                        · subst heq; exact ⟨Nat.lt_succ_self _, hkf⟩
                    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                        Finset.notMem_empty, or_false]
                      constructor
                      · intro ⟨h1, h2⟩
                        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with hlt | heq
                        · exact ⟨hlt, h2⟩
                        · subst heq; exact absurd h2 hkf
                      · intro ⟨hlt, h2⟩
                        exact ⟨Nat.lt_succ_of_lt hlt, h2⟩
                  rw [hsplit, Finset.card_union_of_disjoint]
                  · by_cases hkf : (φ.getD k []).eval τ = false
                    · simp only [hkf, ↓reduceIte, decide_true, Finset.card_singleton]
                    · rw [Bool.eq_true_of_not_eq_false hkf]; simp
                  · by_cases hkf : (φ.getD k []).eval τ = false
                    · rw [ite_eq_left hkf]
                      simp only [Finset.disjoint_singleton_right,
                        Finset.mem_filter, Finset.mem_univ, true_and, not_and]
                      intro hlt; exact absurd hlt (Nat.lt_irrefl k)
                    · rw [ite_eq_right hkf]; simp
              simpa using this φ.length le_rfl
            rw [hbi]
            congr 1
            ext ⟨j, hj⟩
            simp [List.getD_eq_getElem?_getD]
          rw [h1]
          have hle_sum : ∀ (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ),
              (∀ j ∈ l, p j = true → 1 ≤ f j) → l.countP p ≤ (l.map f).sum := by
            intro l p f hpf
            induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.countP_cons, List.map_cons, List.sum_cons]
              have ih' := ih (fun j hj => hpf j (List.mem_cons_of_mem _ hj))
              by_cases hpa : p a = true
              · have h1a := hpf a (List.mem_cons_self ..) hpa
                simp only [hpa, ↓reduceIte]
                omega
              · simp only [hpa, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                omega
          refine hle_sum (List.range φ.length) _ _ fun j hj hfj => ?_
          have hjm : j < φ.length := List.mem_range.1 hj
          have hcj : φ.getD j [] ∈ φ := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm, Option.getD_some]
            exact List.getElem_mem hjm
          obtain ⟨e, he, hbad⟩ := clauseGadget_unsat_of_falsified φ.vars φ.vars.length
            (φ.getD j []) j σ h01 h12 h20 (h3 _ hcj) (of_decide_eq_true hfj)
          exact List.countP_pos_iff.2 ⟨e, he, by simp [hbad]⟩
        refine hcls.trans ?_
        simp only [threeColoringCSP, hemp, Bool.false_eq_true, ↓reduceIte, List.countP_append]
        omega
      have hval : φ.unsatVal ≤ (φ.countUnsat τ : ℝ) / φ.length := φ.unsatVal_le τ
      have hcountR : (φ.countUnsat τ : ℝ) ≤
          ((threeColoringCSP φ).edges.countP
            (fun d => !colorEval d.constraint (σ d.src) (σ d.dst)) : ℝ) :=
        Nat.cast_le.2 hcount
      calc φ.unsatVal / 24
          ≤ ((φ.countUnsat τ : ℝ) / φ.length) / 24 := by gcongr
        _ ≤ (((threeColoringCSP φ).edges.countP
              (fun d => !colorEval d.constraint (σ d.src) (σ d.dst)) : ℝ) / φ.length) / 24 := by
            gcongr
        _ = ((threeColoringCSP φ).edges.countP
              (fun d => !colorEval d.constraint (σ d.src) (σ d.dst)) : ℝ) /
              ((24 * φ.length : ℕ) : ℝ) := by
            push_cast; ring
    · -- Palette violated: at least `φ.length` palette edges are violated
      have hpal1 : 1 ≤ paletteTriangle.countP
          (fun d => !colorEval d.constraint (σ d.src) (σ d.dst)) := by
        have hnot : ¬(σ 0 ≠ σ 1 ∧ σ 1 ≠ σ 2 ∧ σ 2 ≠ σ 0) := hpal
        by_cases h01 : σ 0 = σ 1
        · exact List.countP_pos_iff.2 ⟨⟨0, 1, true⟩, by simp [paletteTriangle],
            by simp [colorEval, h01]⟩
        · by_cases h12 : σ 1 = σ 2
          · exact List.countP_pos_iff.2 ⟨⟨1, 2, true⟩, by simp [paletteTriangle],
              by simp [colorEval, h12]⟩
          · have h20 : σ 2 = σ 0 := by tauto
            exact List.countP_pos_iff.2 ⟨⟨2, 0, true⟩, by simp [paletteTriangle],
              by simp [colorEval, h20]⟩
      have hcount : φ.length ≤ (threeColoringCSP φ).edges.countP
          (fun d => !colorEval d.constraint (σ d.src) (σ d.dst)) := by
        simp only [threeColoringCSP, hemp, Bool.false_eq_true, ↓reduceIte, List.countP_append,
          List.countP_flatMap]
        have hsum : φ.length ≤ ((List.range φ.length).map fun _ =>
            paletteTriangle.countP (fun d => !colorEval d.constraint (σ d.src) (σ d.dst))).sum := by
          simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
          exact Nat.le_mul_of_pos_right _ hpal1
        exact hsum.trans (Nat.le_add_right _ _)
      have hle1 : φ.unsatVal ≤ 1 := by
        refine (φ.unsatVal_le (fun _ => false)).trans ?_
        rw [div_le_one (Nat.cast_pos.2 hm)]
        exact_mod_cast φ.countUnsat_le_length _
      have hcountR : (φ.length : ℝ) ≤
          ((threeColoringCSP φ).edges.countP
            (fun d => !colorEval d.constraint (σ d.src) (σ d.dst)) : ℝ) :=
        Nat.cast_le.2 hcount
      have hmR : (0 : ℝ) < φ.length := Nat.cast_pos.2 hm
      calc φ.unsatVal / 24
          ≤ 1 / 24 := by gcongr
        _ = (φ.length : ℝ) / ((24 * φ.length : ℕ) : ℝ) := by
            push_cast; field_simp
        _ ≤ ((threeColoringCSP φ).edges.countP
              (fun d => !colorEval d.constraint (σ d.src) (σ d.dst)) : ℝ) /
              ((24 * φ.length : ℕ) : ℝ) := by gcongr

/-- Helper polynomial-time certificate for `clauseGadgetEdges` on a `(vars, (clause, j))` triple. -/
private theorem isPolyTime_clauseGadgetEdges :
    ComputableInPolyTime
      (fun p : List ℕ × (Clause ℕ × ℕ) => clauseGadgetEdges p.1 p.1.length p.2.1 p.2.2)
      (encPair (encList encNat) (encPair (encList (encPair encNat encBool)) encUnary))
      (encList (Edge.encoding encBool)) := by
  have hpos : ComputableInPolyTime posLitVertex encUnary encUnary :=
    ComputableInPolyTime.unary_add' (.const 3)
      (ComputableInPolyTime.unary_mul' (.const 2) .id')
  have hneg : ComputableInPolyTime negLitVertex encUnary encUnary :=
    ComputableInPolyTime.unary_add' hpos (.const 1)
  have hvar : ComputableInPolyTime (fun i : ℕ => varTriangleEdges i) encUnary
      (encList (Edge.encoding encBool)) :=
    (Edge.isPolyTime_mk hpos hneg (.const true)).cons' <|
    (Edge.isPolyTime_mk hpos (.const 2) (.const true)).cons' <|
    (Edge.isPolyTime_mk hneg (.const 2) (.const true)).cons' (.const [])
  have hlit : ComputableInPolyTime (fun p : List ℕ × Literal ℕ => litVertex p.1 p.2)
      (encPair (encList encNat) (encPair encNat encBool)) encUnary := by
    have hidx : ComputableInPolyTime (fun p : List ℕ × Literal ℕ => p.1.idxOf p.2.1)
        (encPair (encList encNat) (encPair encNat encBool)) encUnary :=
      ComputableInPolyTime.idxOfWithInput (.fst _ _) ((ComputableInPolyTime.snd _ _).fst')
    exact ((ComputableInPolyTime.snd _ _).snd').ite' (hpos.comp hidx) (hneg.comp hidx)
  have hvlist : ComputableInPolyTime (fun p : List ℕ × (Clause ℕ × ℕ) => p.1)
      (encPair (encList encNat) (encPair (encList (encPair encNat encBool)) encUnary))
      (encList encNat) := .fst _ _
  have hclause : ComputableInPolyTime (fun p : List ℕ × (Clause ℕ × ℕ) => p.2.1)
      (encPair (encList encNat) (encPair (encList (encPair encNat encBool)) encUnary))
      (encList (encPair encNat encBool)) := (ComputableInPolyTime.snd _ _).fst'
  have hj : ComputableInPolyTime (fun p : List ℕ × (Clause ℕ × ℕ) => p.2.2)
      (encPair (encList encNat) (encPair (encList (encPair encNat encBool)) encUnary))
      encUnary := (ComputableInPolyTime.snd _ _).snd'
  have hcl0 := (ComputableInPolyTime.listGetD (encA := encPair encNat encBool) (0, true)).comp
    (hclause.prod (.const 0))
  have hcl1 := (ComputableInPolyTime.listGetD (encA := encPair encNat encBool) (0, true)).comp
    (hclause.prod (.const 1))
  have hcl2 := (ComputableInPolyTime.listGetD (encA := encPair encNat encBool) (0, true)).comp
    (hclause.prod (.const 2))
  have hi0 := ComputableInPolyTime.idxOfWithInput hvlist (hcl0.fst')
  have hi1 := ComputableInPolyTime.idxOfWithInput hvlist (hcl1.fst')
  have hi2 := ComputableInPolyTime.idxOfWithInput hvlist (hcl2.fst')
  have hl0 := hlit.comp (hvlist.prod hcl0)
  have hl1 := hlit.comp (hvlist.prod hcl1)
  have hl2 := hlit.comp (hvlist.prod hcl2)
  have hvars_len := (ComputableInPolyTime.length encNat).comp hvlist
  have hbase := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (.const 3)
      (ComputableInPolyTime.unary_mul' (.const 2) hvars_len))
    (ComputableInPolyTime.unary_mul' (.const 6) hj)
  have hadd (k : ℕ) := ComputableInPolyTime.unary_add' hbase (.const k)
  have hvt0 := hvar.comp hi0
  have hvt1 := hvar.comp hi1
  have hvt2 := hvar.comp hi2
  have htr : ComputableInPolyTime (fun _ : List ℕ × (Clause ℕ × ℕ) => true)
      (encPair (encList encNat) (encPair (encList (encPair encNat encBool)) encUnary)) encBool :=
    .const true
  have hnil : ComputableInPolyTime (fun _ : List ℕ × (Clause ℕ × ℕ) => ([] : List (Edge Bool)))
      (encPair (encList encNat) (encPair (encList (encPair encNat encBool)) encUnary))
      (encList (Edge.encoding encBool)) := .const []
  have htail :=
    (Edge.isPolyTime_mk hbase (hadd 1) htr).cons' <|
    (Edge.isPolyTime_mk (hadd 1) (hadd 2) htr).cons' <|
    (Edge.isPolyTime_mk (hadd 2) hbase htr).cons' <|
    (Edge.isPolyTime_mk hl0 hbase htr).cons' <|
    (Edge.isPolyTime_mk hl1 (hadd 1) htr).cons' <|
    (Edge.isPolyTime_mk (hadd 3) (hadd 4) htr).cons' <|
    (Edge.isPolyTime_mk (hadd 4) (hadd 5) htr).cons' <|
    (Edge.isPolyTime_mk (hadd 5) (hadd 3) htr).cons' <|
    (Edge.isPolyTime_mk (hadd 2) (hadd 3) htr).cons' <|
    (Edge.isPolyTime_mk hl2 (hadd 4) htr).cons' <|
    (Edge.isPolyTime_mk (hadd 5) (.const 1) htr).cons' <|
    (Edge.isPolyTime_mk (hadd 5) (.const 2) htr).cons' hnil
  unfold clauseGadgetEdges
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hvt0 hvt1) hvt2) htail

/-- `threeColoringCSP` is polynomial-time computable. -/
@[fun_prop]
theorem isPolyTime_threeColoringCSP :
    ComputableInPolyTime threeColoringCSP encCNF (Graph.encoding encBool) := by
  have hcg : ComputableInPolyTime
      (fun p : (CNF ℕ × List ℕ) × ℕ =>
        clauseGadgetEdges p.1.2 p.1.2.length (p.1.1.getD p.2 []) p.2)
      (encPair (encPair encCNF (encList encNat)) encUnary)
      (encList (Edge.encoding encBool)) := by
    have hclause : ComputableInPolyTime
        (fun p : (CNF ℕ × List ℕ) × ℕ => p.1.1.getD p.2 [])
        (encPair (encPair encCNF (encList encNat)) encUnary)
        (encList (encPair encNat encBool)) := by
      have hcast : ComputableInPolyTime (fun φ : CNF ℕ => (φ : List (Clause ℕ)))
          encCNF (encList (encList (encPair encNat encBool))) :=
        ComputableInPolyTime.of_eq fun _ => rfl
      have hget : ComputableInPolyTime
          (fun p : List (Clause ℕ) × ℕ => p.1.getD p.2 [])
          (encPair (encList (encList (encPair encNat encBool))) encUnary)
          (encList (encPair encNat encBool)) :=
        ComputableInPolyTime.listGetD (encA := encList (encPair encNat encBool)) []
      exact hget.comp
        ((hcast.comp ((ComputableInPolyTime.fst _ _).fst')).prod (ComputableInPolyTime.snd _ _))
    have harg : ComputableInPolyTime
        (fun p : (CNF ℕ × List ℕ) × ℕ => (p.1.2, (p.1.1.getD p.2 [], p.2)))
        (encPair (encPair encCNF (encList encNat)) encUnary)
        (encPair (encList encNat) (encPair (encList (encPair encNat encBool)) encUnary)) :=
      ((ComputableInPolyTime.fst _ _).snd').prod (hclause.prod (ComputableInPolyTime.snd _ _))
    simpa only [Function.comp_def] using isPolyTime_clauseGadgetEdges.comp harg
  have hcls : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (List.range φ.length).flatMap fun j =>
          clauseGadgetEdges φ.vars φ.vars.length (φ.getD j []) j)
      encCNF (encList (Edge.encoding encBool)) := by
    have hpair : ComputableInPolyTime (fun φ : CNF ℕ => (φ, φ.vars))
        encCNF (encPair encCNF (encList encNat)) :=
      ComputableInPolyTime.id'.prod SAT.computableInPolyTime_vars
    have hrange : ComputableInPolyTime (fun φ : CNF ℕ => List.range φ.length)
        encCNF (encList encUnary) :=
      ComputableInPolyTime.range.comp (SAT.computableInPolyTime_length .id')
    have hraw := ComputableInPolyTime.flatMapWith
      (encIn := encCNF) (encP := encPair encCNF (encList encNat))
      (encA := encUnary) (encB := Edge.encoding encBool) hcg hpair hrange
    exact hraw
  have hpal : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range φ.length).flatMap fun _ => paletteTriangle)
      encCNF (encList (Edge.encoding encBool)) := by
    have hrange : ComputableInPolyTime (fun φ : CNF ℕ => List.range φ.length)
        encCNF (encList encUnary) :=
      ComputableInPolyTime.range.comp (SAT.computableInPolyTime_length .id')
    exact ComputableInPolyTime.flatMapWithInput hrange (.const paletteTriangle)
  have hnonempty : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (⟨3 + 2 * φ.vars.length + 6 * φ.length,
          ((List.range φ.length).flatMap fun _ => paletteTriangle) ++
            ((List.range φ.length).flatMap fun j =>
              clauseGadgetEdges φ.vars φ.vars.length (φ.getD j []) j)⟩ : Graph Bool))
      encCNF (Graph.encoding encBool) := by
    have hverts : ComputableInPolyTime (fun φ : CNF ℕ => 3 + 2 * φ.vars.length + 6 * φ.length)
        encCNF encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (.const 3)
          (ComputableInPolyTime.unary_mul' (.const 2) (SAT.computableInPolyTime_vars_length .id')))
        (ComputableInPolyTime.unary_mul' (.const 6) (SAT.computableInPolyTime_length .id'))
    exact Graph.isPolyTime_mk hverts (ComputableInPolyTime.listAppend' hpal hcls)
  unfold threeColoringCSP
  have hemp : ComputableInPolyTime (fun φ : CNF ℕ => φ.isEmpty) encCNF encBool := by
    unfold encCNF
    exact ComputableInPolyTime.listIsEmpty' _
  exact hemp.ite' (.const (⟨3, paletteTriangle⟩ : Graph Bool)) hnonempty


end Papers.arxiv_2304_02781
