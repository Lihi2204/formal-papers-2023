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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2309_01632.CellComplex

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete-Graph Simple Cycle Counting and Appendix B.1 Analysis

This module formalizes the complete-graph 2-cell counting argument of Section 4.1
(`sec:appr-heuristics`, `main.tex:282`) and Appendix B.1 (`sec:apx-heuristics`,
`main.tex:598-609`) of Josef Hoppe and Michael T. Schaub,
*Representing Edge Flows on Graphs via Sparse Cell Complexes* (`arXiv:2309.01632`).

## Main definitions

- `Papers.arxiv_2309_01632.OrientedSimpleCycle.edgeFinset`: finite edge set of an oriented
  simple cycle.
- `Papers.arxiv_2309_01632.completeGraphUnorientedCycles`: finite set of all unoriented simple
  cycles (2-cells) in the complete graph `K_n`.
- `Papers.arxiv_2309_01632.completeGraphCycleCount`: exact repaired cycle count
  `∑ l ∈ Icc 3 n, n.choose l * (l - 1)! / 2`.
- `Papers.arxiv_2309_01632.paperLiteralCycleSum`: literal Appendix B.1 expression
  `∑ l ∈ Icc 3 n, n.choose l / (2 * l)` (`main.tex:607`).

## Main results

- `card_fiber_cycleOfEmbedding`: every unoriented length-`l` simple cycle in `K_n` is represented
  by exactly `2 * l` ordered vertex tuples (`main.tex:600-603`).
- `card_completeGraphUnorientedCycles`: the number of unoriented simple cycles in `K_n` equals
  `completeGraphCycleCount n`.
- `completeGraphCycleCount_ge_exp`: for all `n ≥ 10`, `exp n ≤ completeGraphCycleCount n`,
  establishing the `Ω(e^{|𝒞₀|})` lower bound (`main.tex:282, 607`).
- `paperLiteralCycleSum_four_ne_cycleCount`, `paperLiteralCycleSum_not_omega_exp`: exact disproof
  of the literal Appendix B.1 formula (`main.tex:607`), which omits `l!`, evaluates to
  `19 / 24 ≠ 7` at `n = 4`, and satisfies `paperLiteralCycleSum n ≤ 2^n = o(e^n)`.
-/

public section

namespace Papers.arxiv_2309_01632

open scoped BigOperators

section CompleteGraphCycles

private theorem stepDart_edge_eq {V : Type*} {G : SimpleGraph V} (c : OrientedSimpleCycle G)
    (i : Fin c.verts.length) :
    (c.stepDart i).edge = s(c.verts[i], c.verts[c.nextIdx i]) := by
  change s((c.stepDart i).fst, (c.stepDart i).snd) = _
  rw [c.stepDart_fst, c.stepDart_snd]

/-- The finite set of undirected edges traversed by an oriented simple cycle. -/
def OrientedSimpleCycle.edgeFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (c : OrientedSimpleCycle G) : Finset (Sym2 V) :=
  Finset.univ.image fun i : Fin c.verts.length ↦ (c.stepDart i).edge

/-- Coercion of `edgeFinset` to `Set (Sym2 V)` equals `edgeSetOf`. -/
theorem OrientedSimpleCycle.coe_edgeFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (c : OrientedSimpleCycle G) :
    (c.edgeFinset : Set (Sym2 V)) = c.edgeSetOf := by
  ext e
  simp [edgeFinset, OrientedSimpleCycle.mem_edgeSetOf_iff]

/-- The edge set of an oriented simple cycle has cardinality equal to its length. -/
theorem OrientedSimpleCycle.card_edgeFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (c : OrientedSimpleCycle G) :
    c.edgeFinset.card = c.verts.length := by
  rw [edgeFinset, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact c.stepEdge_injective (Subtype.ext hij)

/-- An injective cyclic labeling `φ : ZMod l ↪ Fin n` of length `l ≥ 3` induces an oriented
simple cycle in the complete graph `K_n = ⊤`. -/
def cycleOfZModEmbedding {n l : ℕ} (hl : 3 ≤ l) (φ : ZMod l ↪ Fin n) :
    OrientedSimpleCycle (⊤ : SimpleGraph (Fin n)) where
  verts := (List.finRange l).map fun i : Fin l ↦ φ (i.val : ZMod l)
  length_ge_three := by simpa using hl
  nodup := by
    have : NeZero l := ⟨by omega⟩
    refine (List.nodup_finRange l).map ?_
    intro i j hij
    have hZ : (i.val : ZMod l) = (j.val : ZMod l) := φ.injective hij
    have hv := congrArg ZMod.val hZ
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hv
    exact Fin.ext hv
  adj_cycle i := by
    have : NeZero l := ⟨by omega⟩
    have hi : i.val < l := by simpa using i.isLt
    have hnext : (i.val + 1) % l < l := Nat.mod_lt _ (by omega)
    have h1 : ((List.finRange l).map fun k : Fin l ↦ φ (k.val : ZMod l))[i.val]'(
        by simpa using hi) = φ (i.val : ZMod l) := by
      simp
    have h2 : ((List.finRange l).map fun k : Fin l ↦ φ (k.val : ZMod l))[(i.val + 1) % l]'(
        by simpa using hnext) = φ (((i.val + 1) % l : ℕ) : ZMod l) := by
      simp
    change (⊤ : SimpleGraph (Fin n)).Adj _ _
    simp only [List.length_map, List.length_finRange, Fin.getElem_fin, h1, h2, SimpleGraph.top_adj]
    intro heq
    have hZ : (i.val : ZMod l) = (((i.val + 1) % l : ℕ) : ZMod l) := φ.injective heq
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one] at hZ
    have h01 : (0 : ZMod l) = 1 := by
      have := congrArg (fun x : ZMod l ↦ x - (i.val : ZMod l)) hZ
      simpa using this
    have hv := congrArg ZMod.val h01
    rw [ZMod.val_zero, ← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
    omega

private theorem mem_edgeFinset_cycleOfZModEmbedding {n l : ℕ} (hl : 3 ≤ l)
    (φ : ZMod l ↪ Fin n) (e : Sym2 (Fin n)) :
    e ∈ (cycleOfZModEmbedding hl φ).edgeFinset ↔
      ∃ x : ZMod l, s(φ x, φ (x + 1)) = e := by
  have : NeZero l := ⟨by omega⟩
  simp only [OrientedSimpleCycle.edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    rw [stepDart_edge_eq] at hj
    have hjlt : j.val < l := by simpa [cycleOfZModEmbedding] using j.isLt
    have h1 : (cycleOfZModEmbedding hl φ).verts[j] = φ (j.val : ZMod l) := by
      change ((List.finRange l).map fun k : Fin l ↦ φ (k.val : ZMod l))[j.val]'(
        by simpa using hjlt) = φ (j.val : ZMod l)
      simp
    have h2 : (cycleOfZModEmbedding hl φ).verts[(cycleOfZModEmbedding hl φ).nextIdx j] =
        φ ((j.val : ZMod l) + 1) := by
      have hmod : (((j.val + 1) % l : ℕ) : ZMod l) = (j.val : ZMod l) + 1 := by
        rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
      rw [Fin.getElem_fin]
      simp only [OrientedSimpleCycle.val_nextIdx]
      simp [cycleOfZModEmbedding, hmod]
    rw [h1, h2] at hj
    exact ⟨(j.val : ZMod l), hj⟩
  · rintro ⟨x, rfl⟩
    have hxlt : x.val < l := x.val_lt
    let j : Fin (cycleOfZModEmbedding hl φ).verts.length :=
      ⟨x.val, by simp [cycleOfZModEmbedding, hxlt]⟩
    refine ⟨j, ?_⟩
    rw [stepDart_edge_eq]
    have h1 : (cycleOfZModEmbedding hl φ).verts[j] = φ x := by
      simp [cycleOfZModEmbedding, j]
    have h2 : (cycleOfZModEmbedding hl φ).verts[(cycleOfZModEmbedding hl φ).nextIdx j] =
        φ (x + 1) := by
      have hmod : (((x.val + 1) % l : ℕ) : ZMod l) = x + 1 := by
        rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [Fin.getElem_fin]
      simp only [OrientedSimpleCycle.val_nextIdx]
      simp [cycleOfZModEmbedding, j, hmod]
    rw [h1, h2]

private theorem cycleOfZModEmbedding_neighbors {n l : ℕ} (hl : 3 ≤ l) (φ : ZMod l ↪ Fin n)
    (x : ZMod l) (w : Fin n)
    (hmem : s(φ x, w) ∈ (cycleOfZModEmbedding hl φ).edgeFinset) :
    w = φ (x + 1) ∨ w = φ (x - 1) := by
  obtain ⟨y, hy⟩ := (mem_edgeFinset_cycleOfZModEmbedding hl φ _).mp hmem
  rcases Sym2.eq_iff.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have hxy : y = x := φ.injective h1
    rw [← h2, hxy]
  · right
    have hxy : y + 1 = x := φ.injective h2
    have hyx : y = x - 1 := eq_sub_of_add_eq hxy
    rw [← h1, hyx]

private def dihedralShift {n l : ℕ} (φ : ZMod l ↪ Fin n) (k : ZMod l) (dir : Bool) :
    ZMod l ↪ Fin n where
  toFun x := if dir then φ (k + x) else φ (k - x)
  inj' x y h := by
    cases dir
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact sub_right_injective (φ.injective h)
    · simp only [↓reduceIte] at h
      exact add_right_injective k (φ.injective h)

private theorem dihedralShift_injective {n l : ℕ} (hl : 3 ≤ l) (φ : ZMod l ↪ Fin n) :
    Function.Injective (fun p : ZMod l × Bool ↦ dihedralShift φ p.1 p.2) := by
  have : NeZero l := ⟨by omega⟩
  rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ h
  have h0 := congrArg (fun ψ : ZMod l ↪ Fin n ↦ ψ 0) h
  have hk : k₁ = k₂ := by
    have : φ k₁ = φ k₂ := by cases b₁ <;> cases b₂ <;> simpa [dihedralShift] using h0
    exact φ.injective this
  subst hk
  have h1 := congrArg (fun ψ : ZMod l ↪ Fin n ↦ ψ 1) h
  cases b₁ <;> cases b₂
  · rfl
  · exfalso
    simp only [dihedralShift, Function.Embedding.coeFn_mk, Bool.false_eq_true, ↓reduceIte] at h1
    have heq : k₁ - 1 = k₁ + 1 := φ.injective h1
    have h2 : (2 : ZMod l) = 0 := by
      calc (2 : ZMod l) = (k₁ + 1) - (k₁ - 1) := by ring
        _ = 0 := sub_eq_zero.mpr heq.symm
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_zero, show (2 : ZMod l) = ((2 : ℕ) : ZMod l) by norm_num,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · exfalso
    simp only [dihedralShift, Function.Embedding.coeFn_mk, Bool.false_eq_true, ↓reduceIte] at h1
    have heq : k₁ + 1 = k₁ - 1 := φ.injective h1
    have h2 : (2 : ZMod l) = 0 := by
      calc (2 : ZMod l) = (k₁ + 1) - (k₁ - 1) := by ring
        _ = 0 := sub_eq_zero.mpr heq
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_zero, show (2 : ZMod l) = ((2 : ℕ) : ZMod l) by norm_num,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · rfl

private theorem edgeFinset_dihedralShift {n l : ℕ} (hl : 3 ≤ l) (φ : ZMod l ↪ Fin n)
    (k : ZMod l) (dir : Bool) :
    (cycleOfZModEmbedding hl (dihedralShift φ k dir)).edgeFinset =
      (cycleOfZModEmbedding hl φ).edgeFinset := by
  ext e
  rw [mem_edgeFinset_cycleOfZModEmbedding, mem_edgeFinset_cycleOfZModEmbedding]
  cases dir
  · constructor
    · rintro ⟨x, rfl⟩
      refine ⟨k - x - 1, ?_⟩
      simp only [dihedralShift, Function.Embedding.coeFn_mk, Bool.false_eq_true, ↓reduceIte]
      rw [Sym2.eq_swap]
      have h1 : k - x - 1 + 1 = k - x := by ring
      have h2 : k - (x + 1) = k - x - 1 := by ring
      rw [h1, h2]
    · rintro ⟨y, rfl⟩
      refine ⟨k - y - 1, ?_⟩
      simp only [dihedralShift, Function.Embedding.coeFn_mk, Bool.false_eq_true, ↓reduceIte]
      rw [Sym2.eq_swap]
      have h1 : k - (k - y - 1) = y + 1 := by ring
      have h2 : k - (k - y - 1 + 1) = y := by ring
      rw [h1, h2]
  · constructor
    · rintro ⟨x, rfl⟩
      refine ⟨k + x, ?_⟩
      simp only [dihedralShift, Function.Embedding.coeFn_mk, ↓reduceIte, add_assoc]
    · rintro ⟨y, rfl⟩
      refine ⟨y - k, ?_⟩
      simp only [dihedralShift, Function.Embedding.coeFn_mk, ↓reduceIte]
      have h1 : k + (y - k) = y := by ring
      have h2 : k + (y - k + 1) = y + 1 := by ring
      rw [h1, h2]

private theorem exists_dihedralShift_of_edgeFinset_eq {n l : ℕ} (hl : 3 ≤ l)
    (φ ψ : ZMod l ↪ Fin n)
    (heq : (cycleOfZModEmbedding hl ψ).edgeFinset = (cycleOfZModEmbedding hl φ).edgeFinset) :
    ∃ p : ZMod l × Bool, dihedralShift φ p.1 p.2 = ψ := by
  have : NeZero l := ⟨by omega⟩
  have hedge : ∀ x : ZMod l, s(ψ x, ψ (x + 1)) ∈ (cycleOfZModEmbedding hl φ).edgeFinset := by
    intro x
    rw [← heq, mem_edgeFinset_cycleOfZModEmbedding]
    exact ⟨x, rfl⟩
  have h0mem : ∃ k : ZMod l, φ k = ψ 0 := by
    obtain ⟨y, hy⟩ := (mem_edgeFinset_cycleOfZModEmbedding hl φ _).mp (hedge 0)
    rcases Sym2.eq_iff.mp hy with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨y, h1⟩
    · exact ⟨y + 1, h2⟩
  obtain ⟨k, hk0⟩ := h0mem
  have h1mem : s(φ k, ψ 1) ∈ (cycleOfZModEmbedding hl φ).edgeFinset := by
    simpa [hk0] using hedge 0
  rcases cycleOfZModEmbedding_neighbors hl φ k (ψ 1) h1mem with h1 | h1
  · refine ⟨(k, true), ?_⟩
    have hnat : ∀ j : ℕ, j < l → φ (k + (j : ZMod l)) = ψ (j : ZMod l) := by
      intro j hj
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        match j with
        | 0 => simpa using hk0
        | 1 => simpa using h1.symm
        | j + 2 =>
          have hp1 := ih (j + 1) (by omega) (by omega)
          have hp0 := ih j (by omega) (by omega)
          have hs : s(φ (k + ((j + 1 : ℕ) : ZMod l)), ψ ((j + 2 : ℕ) : ZMod l)) ∈
              (cycleOfZModEmbedding hl φ).edgeFinset := by
            have hstep := hedge ((j + 1 : ℕ) : ZMod l)
            have hadd : ((j + 1 : ℕ) : ZMod l) + 1 = ((j + 2 : ℕ) : ZMod l) := by
              push_cast; ring
            rw [← hp1, hadd] at hstep
            exact hstep
          rcases cycleOfZModEmbedding_neighbors hl φ _ _ hs with hf | hb
          · rw [hf]
            congr 1
            push_cast
            ring
          · exfalso
            have hEq : ψ ((j + 2 : ℕ) : ZMod l) = ψ (j : ZMod l) := by
              rw [hb, ← hp0]
              congr 1
              push_cast
              ring
            have hZ := ψ.injective hEq
            have hv := congrArg ZMod.val hZ
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hj,
              Nat.mod_eq_of_lt (by omega)] at hv
            omega
    exact DFunLike.ext _ _ fun x ↦ by
      simpa [dihedralShift, ZMod.natCast_zmod_val] using hnat x.val x.val_lt
  · refine ⟨(k, false), ?_⟩
    have hnat : ∀ j : ℕ, j < l → φ (k - (j : ZMod l)) = ψ (j : ZMod l) := by
      intro j hj
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        match j with
        | 0 => simpa using hk0
        | 1 => simpa using h1.symm
        | j + 2 =>
          have hp1 := ih (j + 1) (by omega) (by omega)
          have hp0 := ih j (by omega) (by omega)
          have hs : s(φ (k - ((j + 1 : ℕ) : ZMod l)), ψ ((j + 2 : ℕ) : ZMod l)) ∈
              (cycleOfZModEmbedding hl φ).edgeFinset := by
            have hstep := hedge ((j + 1 : ℕ) : ZMod l)
            have hadd : ((j + 1 : ℕ) : ZMod l) + 1 = ((j + 2 : ℕ) : ZMod l) := by
              push_cast; ring
            rw [← hp1, hadd] at hstep
            exact hstep
          rcases cycleOfZModEmbedding_neighbors hl φ _ _ hs with hf | hb
          · exfalso
            have hEq : ψ ((j + 2 : ℕ) : ZMod l) = ψ (j : ZMod l) := by
              rw [hf, ← hp0]
              congr 1
              push_cast
              ring
            have hZ := ψ.injective hEq
            have hv := congrArg ZMod.val hZ
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hj,
              Nat.mod_eq_of_lt (by omega)] at hv
            omega
          · rw [hb]
            congr 1
            push_cast
            ring
    exact DFunLike.ext _ _ fun x ↦ by
      simpa [dihedralShift, ZMod.natCast_zmod_val] using hnat x.val x.val_lt

/-- The finite set of unoriented length-`l` simple cycles in `K_n` (represented by their edge
sets). -/
noncomputable def completeGraphUnorientedCyclesOfLen (n l : ℕ) (hl : 3 ≤ l) :
    Finset (Finset (Sym2 (Fin n))) :=
  have : NeZero l := ⟨by omega⟩
  Finset.univ.image fun φ : ZMod l ↪ Fin n ↦ (cycleOfZModEmbedding hl φ).edgeFinset

/-- Every unoriented length-`l` simple cycle in `K_n` is represented by exactly `2 * l` ordered
vertex tuples (`main.tex:600-603`). -/
theorem card_fiber_cycleOfEmbedding {n l : ℕ} [NeZero l] (hl : 3 ≤ l) (φ : ZMod l ↪ Fin n) :
    (Finset.univ.filter fun ψ : ZMod l ↪ Fin n ↦
      (cycleOfZModEmbedding hl ψ).edgeFinset = (cycleOfZModEmbedding hl φ).edgeFinset).card =
      2 * l := by
  have hEq : (Finset.univ.filter fun ψ : ZMod l ↪ Fin n ↦
      (cycleOfZModEmbedding hl ψ).edgeFinset = (cycleOfZModEmbedding hl φ).edgeFinset) =
      Finset.univ.image (fun p : ZMod l × Bool ↦ dihedralShift φ p.1 p.2) := by
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact exists_dihedralShift_of_edgeFinset_eq hl φ ψ h
    · rintro ⟨⟨k, b⟩, rfl⟩
      exact edgeFinset_dihedralShift hl φ k b
  rw [hEq, Finset.card_image_of_injective _ (dihedralShift_injective hl φ)]
  simp [ZMod.card, Nat.mul_comm]

/-- Exact count of unoriented length-`l` simple cycles in `K_n`:
`C(n, l) * (l - 1)! / 2`. -/
theorem card_completeGraphUnorientedCyclesOfLen (n l : ℕ) (hl : 3 ≤ l) :
    (completeGraphUnorientedCyclesOfLen n l hl).card =
      n.choose l * (l - 1).factorial / 2 := by
  have : NeZero l := ⟨by omega⟩
  have hsum : (Finset.univ : Finset (ZMod l ↪ Fin n)).card =
      ∑ S ∈ completeGraphUnorientedCyclesOfLen n l hl,
        (Finset.univ.filter fun ψ : ZMod l ↪ Fin n ↦
          (cycleOfZModEmbedding hl ψ).edgeFinset = S).card := by
    simpa [completeGraphUnorientedCyclesOfLen] using
      (Finset.card_eq_sum_card_image
        (fun ψ : ZMod l ↪ Fin n ↦ (cycleOfZModEmbedding hl ψ).edgeFinset) Finset.univ)
  have hconst : ∀ S ∈ completeGraphUnorientedCyclesOfLen n l hl,
      (Finset.univ.filter fun ψ : ZMod l ↪ Fin n ↦
        (cycleOfZModEmbedding hl ψ).edgeFinset = S).card = 2 * l := by
    intro S hS
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.mp hS
    exact card_fiber_cycleOfEmbedding hl φ
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hsum
  have hcardEmb : (Finset.univ : Finset (ZMod l ↪ Fin n)).card = n.descFactorial l := by
    simp [Fintype.card_embedding_eq, ZMod.card]
  rw [hcardEmb, Nat.descFactorial_eq_factorial_mul_choose] at hsum
  have hlfact : l.factorial = l * (l - 1).factorial := by
    cases l with
    | zero => omega
    | succ m => exact Nat.factorial_succ m
  have h2div : 2 ∣ (l - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
  obtain ⟨q, hq⟩ := h2div
  have hmul : (completeGraphUnorientedCyclesOfLen n l hl).card * (2 * l) =
      (n.choose l * q) * (2 * l) := by
    rw [← hsum, hlfact, hq]
    ring
  have hcard : (completeGraphUnorientedCyclesOfLen n l hl).card = n.choose l * q :=
    Nat.eq_of_mul_eq_mul_right (by omega) hmul
  rw [hcard, hq]
  have : n.choose l * (2 * q) = (n.choose l * q) * 2 := by ring
  rw [this, Nat.mul_div_cancel _ (by omega)]

/-- The finite set of all unoriented simple cycles in the complete graph `K_n`. -/
noncomputable def completeGraphUnorientedCycles (n : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  (Finset.Icc 3 n).biUnion fun l ↦
    if hl : 3 ≤ l then completeGraphUnorientedCyclesOfLen n l hl else ∅

/-- Every oriented simple cycle in `K_n` has its edge set in `completeGraphUnorientedCycles n`. -/
theorem mem_completeGraphUnorientedCycles {n : ℕ}
    (c : OrientedSimpleCycle (⊤ : SimpleGraph (Fin n))) :
    c.edgeFinset ∈ completeGraphUnorientedCycles n := by
  have hl : 3 ≤ c.verts.length := c.length_ge_three
  have : NeZero c.verts.length := ⟨by omega⟩
  have hle : c.verts.length ≤ n := by
    have := c.nodup.length_le_card
    simpa using this
  rw [completeGraphUnorientedCycles, Finset.mem_biUnion]
  refine ⟨c.verts.length, Finset.mem_Icc.mpr ⟨hl, hle⟩, ?_⟩
  simp only [hl, ↓reduceDIte, completeGraphUnorientedCyclesOfLen, Finset.mem_image,
    Finset.mem_univ, true_and]
  let φ : ZMod c.verts.length ↪ Fin n :=
    ⟨fun x ↦ c.verts[x.val]'x.val_lt, fun x y hxy ↦ by
      have hinj := List.nodup_iff_injective_getElem.mp c.nodup
      have hfin : (⟨x.val, x.val_lt⟩ : Fin c.verts.length) = ⟨y.val, y.val_lt⟩ := hinj hxy
      have hval : x.val = y.val := congrArg Fin.val hfin
      exact (ZMod.val_injective c.verts.length) hval⟩
  refine ⟨φ, ?_⟩
  ext e
  rw [mem_edgeFinset_cycleOfZModEmbedding hl φ e]
  simp only [OrientedSimpleCycle.edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨x.val, x.val_lt⟩, ?_⟩
    rw [stepDart_edge_eq]
    have h1val : (1 : ZMod c.verts.length).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hval : (x + 1).val = (x.val + 1) % c.verts.length := by
      rw [ZMod.val_add, h1val]
    change s(c.verts[x.val]'x.val_lt, c.verts[(x.val + 1) % c.verts.length]'(Nat.mod_lt _
      c.length_pos)) = s(c.verts[x.val]'x.val_lt, c.verts[(x + 1).val]'(x + 1).val_lt)
    simp only [hval]
  · rintro ⟨i, rfl⟩
    refine ⟨(i.val : ZMod c.verts.length), ?_⟩
    rw [stepDart_edge_eq]
    have h1val : (1 : ZMod c.verts.length).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have h1 : (i.val : ZMod c.verts.length).val = i.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    have h2 : ((i.val : ZMod c.verts.length) + 1).val = (i.val + 1) % c.verts.length := by
      rw [ZMod.val_add, h1, h1val]
    change s(c.verts[(i.val : ZMod c.verts.length).val]'_,
      c.verts[((i.val : ZMod c.verts.length) + 1).val]'_) =
      s(c.verts[i.val]'i.isLt, c.verts[(i.val + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))
    simp only [h1, h2]

/-- Exact count of unoriented simple cycles in the complete graph `K_n`:
`∑ l ∈ Icc 3 n, C(n, l) * (l - 1)! / 2` (repaired form of `main.tex:607`). -/
@[expose] def completeGraphCycleCount (n : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc 3 n, n.choose l * (l - 1).factorial / 2

/-- The cardinality of `completeGraphUnorientedCycles n` equals `completeGraphCycleCount n`. -/
theorem card_completeGraphUnorientedCycles (n : ℕ) :
    (completeGraphUnorientedCycles n).card = completeGraphCycleCount n := by
  unfold completeGraphUnorientedCycles completeGraphCycleCount
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl3 : 3 ≤ l := (Finset.mem_Icc.mp hl).1
    simp only [hl3, ↓reduceDIte]
    exact card_completeGraphUnorientedCyclesOfLen n l hl3
  · intro l₁ hl₁ l₂ hl₂ hne
    have h1 : 3 ≤ l₁ := (Finset.mem_Icc.mp hl₁).1
    have h2 : 3 ≤ l₂ := (Finset.mem_Icc.mp hl₂).1
    dsimp only [Function.onFun]
    simp only [h1, h2, ↓reduceDIte]
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨φ₁, -, rfl⟩ := Finset.mem_image.mp hS1
    obtain ⟨φ₂, -, hEq⟩ := Finset.mem_image.mp hS2
    have hc1 : (cycleOfZModEmbedding h1 φ₁).edgeFinset.card = l₁ := by
      simpa [cycleOfZModEmbedding] using (cycleOfZModEmbedding h1 φ₁).card_edgeFinset
    have hc2 : (cycleOfZModEmbedding h2 φ₂).edgeFinset.card = l₂ := by
      simpa [cycleOfZModEmbedding] using (cycleOfZModEmbedding h2 φ₂).card_edgeFinset
    exact hne (hc1.symm.trans ((congrArg Finset.card hEq.symm).trans hc2))

/-- For `K_4`, there are exactly `7` unoriented simple cycles (`4` triangles and `3` 4-cycles). -/
theorem completeGraphCycleCount_four : completeGraphCycleCount 4 = 7 := by
  decide

private theorem two_mul_three_pow_le_factorial_pred :
    ∀ n : ℕ, 10 ≤ n → 2 * 3 ^ n ≤ (n - 1).factorial := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have hfact : k.factorial = k * (k - 1).factorial := by
      cases k with
      | zero => omega
      | succ m => exact Nat.factorial_succ m
    rw [hfact, pow_succ]
    have hk3 : 3 ≤ k := by omega
    calc 2 * (3 ^ k * 3) = 3 * (2 * 3 ^ k) := by ring
      _ ≤ k * (2 * 3 ^ k) := Nat.mul_le_mul_right _ hk3
      _ ≤ k * (k - 1).factorial := Nat.mul_le_mul_left _ ih

/-- The number of simple cycles in `K_n` grows at least as `e^n` (`Ω(e^{|𝒞₀|})`,
`main.tex:282, 607`). -/
theorem completeGraphCycleCount_ge_exp {n : ℕ} (hn : 10 ≤ n) :
    Real.exp (n : ℝ) ≤ (completeGraphCycleCount n : ℝ) := by
  have hmem : n ∈ Finset.Icc 3 n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hterm : n.choose n * (n - 1).factorial / 2 ≤ completeGraphCycleCount n :=
    Finset.single_le_sum (f := fun l ↦ n.choose l * (l - 1).factorial / 2)
      (fun _ _ ↦ Nat.zero_le _) hmem
  rw [Nat.choose_self, one_mul] at hterm
  have hpow : 3 ^ n ≤ (n - 1).factorial / 2 := by
    have h2 := two_mul_three_pow_le_factorial_pred n hn
    omega
  have hexp : Real.exp (n : ℝ) ≤ (3 : ℝ) ^ n := by
    rw [show (n : ℝ) = (n : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt Real.exp_one_lt_three) n
  have hnat : (3 : ℝ) ^ n ≤ (completeGraphCycleCount n : ℝ) := by
    exact_mod_cast le_trans hpow hterm
  exact le_trans hexp hnat

/-- The literal Appendix B.1 formula `∑_{l=3}^n (1 / (2l)) C(n, l)` (`main.tex:607`), which
omits the ordering factor `l!`. -/
noncomputable def paperLiteralCycleSum (n : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 3 n, (n.choose l : ℝ) / (2 * (l : ℝ))

/-- Counterexample at `n = 4`: the literal Appendix B.1 formula evaluates to `19 / 24`, whereas
`K_4` has `7` unoriented simple cycles (`main.tex:607`). -/
theorem paperLiteralCycleSum_four : paperLiteralCycleSum 4 = 19 / 24 := by
  unfold paperLiteralCycleSum
  have hIcc : Finset.Icc 3 4 = {3, 4} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  norm_num [Nat.choose]

/-- At `n = 4`, the literal Appendix B.1 formula disagrees with the actual cycle count of `K_4`. -/
theorem paperLiteralCycleSum_four_ne_cycleCount :
    paperLiteralCycleSum 4 ≠ (completeGraphCycleCount 4 : ℝ) := by
  rw [paperLiteralCycleSum_four, completeGraphCycleCount_four]
  norm_num

/-- For every `n`, the literal Appendix B.1 sum is bounded above by `2^n`. -/
theorem paperLiteralCycleSum_le_two_pow (n : ℕ) :
    paperLiteralCycleSum n ≤ (2 : ℝ) ^ n := by
  unfold paperLiteralCycleSum
  have hterm : ∀ l ∈ Finset.Icc 3 n,
      (n.choose l : ℝ) / (2 * (l : ℝ)) ≤ (n.choose l : ℝ) := by
    intro l hl
    have hl3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
    exact div_le_self (Nat.cast_nonneg _) (by linarith)
  calc ∑ l ∈ Finset.Icc 3 n, (n.choose l : ℝ) / (2 * (l : ℝ))
      ≤ ∑ l ∈ Finset.Icc 3 n, (n.choose l : ℝ) := Finset.sum_le_sum hterm
    _ ≤ ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
        intro l hl
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)
    _ = (2 : ℝ) ^ n := by
        exact_mod_cast Nat.sum_range_choose n

/-- The literal Appendix B.1 formula is `O(2^n) = o(e^n)` and therefore NOT `Ω(e^n)`
(`main.tex:607`). -/
theorem paperLiteralCycleSum_not_omega_exp :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, C * Real.exp (n : ℝ) ≤ paperLiteralCycleSum n := by
  rintro ⟨C, hC, N₀, hbound⟩
  have hratio_lt : (2 : ℝ) / Real.exp 1 < 1 :=
    (div_lt_one (Real.exp_pos 1)).mpr Real.exp_one_gt_two
  have hratio_nonneg : 0 ≤ (2 : ℝ) / Real.exp 1 := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one hC hratio_lt
  let n := max N₀ N₁
  have hn0 : N₀ ≤ n := le_max_left _ _
  have hn1 : N₁ ≤ n := le_max_right _ _
  have h1 : C * Real.exp (n : ℝ) ≤ (2 : ℝ) ^ n :=
    le_trans (hbound n hn0) (paperLiteralCycleSum_le_two_pow n)
  have h2 : ((2 : ℝ) / Real.exp 1) ^ n < C := by
    calc ((2 : ℝ) / Real.exp 1) ^ n
        ≤ ((2 : ℝ) / Real.exp 1) ^ N₁ := pow_le_pow_of_le_one hratio_nonneg (le_of_lt hratio_lt) hn1
      _ < C := hN₁
  have hexp_eq : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [show (n : ℝ) = (n : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
  rw [div_pow, ← hexp_eq, div_lt_iff₀ (Real.exp_pos _)] at h2
  linarith

end CompleteGraphCycles

end Papers.arxiv_2309_01632
