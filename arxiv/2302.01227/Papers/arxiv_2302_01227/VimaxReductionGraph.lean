module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Paul, Susan Martonosi, "The All-Pairs
   Vitality-Maximization (VIMAX) Problem", arXiv:2302.01227, https://arxiv.org/abs/2302.01227v1,
   DOI: https://doi.org/10.1007/s10479-024-06022-4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01227.VimaxDecision

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# 3-SAT to VIMAX Reduction Graph and Capacity Characterization (Appendix A)

Defines the 3-SAT to VIMAX Karp reduction instance `threeSATToVimax` (`arXiv:2302.01227v1`,
Appendix A, , lines 739–751, Figure `np_proof.png`), vertex constructors
(`redD1`, `redK`, `redD2`, variable and clause gadgets, source and sink leaves), injectivity lemmas,
and the arithmetic characterization `vimaxRedCapRaw_eq` of `vimaxRedCapRaw`.

## Main declarations

- **Reduction parameters & capacity matrix**: `vimaxRedM`, `vimaxRedM_def`, `one_le_vimaxRedM`,
  `vimaxRedNV`, `vimaxRedNV_def`, `vimaxRedThreshold`, `vimaxRedThreshold_def`, `clauseHasLit`,
  `clauseHasLit_iff`, `vimaxRedCapRaw`, `vimaxRedCapRaw_def`, `vimaxRedCapRaw_eq`,
  `threeSATToVimax`, `threeSATToVimax_def`, `encodeVimaxInstance_threeSATToVimax`.
- **Reduction vertices & index API**: `redCap`, `redCap_nonneg`, `redCap_apply`, `redD1`, `redK`,
  `redD2`, `redVarA`, `redVarB`, `redVarT`, `redVarF`, `redClauseU`, `redClauseV`, `redSrcLeaf`,
  `redSnkLeaf`, `mem_vimaxLanguage_threeSATToVimax_iff`, `redVal_ne`, `redVarA_inj`, `redVarT_inj`,
  `redVarF_inj`, `redClauseU_inj`, `redSrcLeaf_inj`, `redSnkLeaf_inj`.

## Source correspondence

- `Networks.tex` (`arXiv:2302.01227v1`, Appendix A,
  , lines 739–751, Figure `np_proof.png`):
  - Reduction network & capacity assignments: `vimaxRedCapRaw`, `threeSATToVimax`.

## Formalization Notes

- In Appendix A (`Networks.tex`, line 743), the source states unit capacities on leaf-incident
  edges `(srcLeaf p, d₁)` and `(d₂, snkLeaf q)` and `M = 8 * (m + n + n * m)`. To preserve full
  pairwise vitality through `d₁` and `d₂` without bottlenecking at `1` (line 758) and to satisfy
  `(M + 1) * ∑_{s ∈ Mid} L_k(s, d₂) < (M + 1) ^ 2` uniformly for all `n, m : ℕ` (including
  `m = 0`), `threeSATToVimax` assigns capacity `3 * n + m` to leaf edges and sets
  `M = 40 * (n + m + 1) ^ 2 + 1`.
-/

public section

namespace Papers.arxiv_2302_01227

open TauCeti Finset
open scoped Papers.arxiv_2302_01227

/-! ### 1. Reduction Parameters, Capacity Matrix, and VIMAX Instance -/

/-- Leaf multiplicity `M = 40 * (n + m + 1) ^ 2 + 1` in the 3-SAT to VIMAX reduction. -/
def vimaxRedM (Φ : Computability.ThreeSATInstance) : ℕ :=
  40 * (Φ.numVars + Φ.clauses.length + 1) ^ 2 + 1

/-- Definitional unfolding of `vimaxRedM`. -/
theorem vimaxRedM_def (Φ : Computability.ThreeSATInstance) :
    vimaxRedM Φ = 40 * (Φ.numVars + Φ.clauses.length + 1) ^ 2 + 1 := by
  unfold vimaxRedM; rfl

/-- Positivity bound `1 ≤ vimaxRedM Φ`. -/
theorem one_le_vimaxRedM (Φ : Computability.ThreeSATInstance) : 1 ≤ vimaxRedM Φ := by
  rw [vimaxRedM_def]; omega

/-- Total vertex count `3 + 4 * n + 2 * m + 2 * M` in the 3-SAT to VIMAX reduction. -/
def vimaxRedNV (Φ : Computability.ThreeSATInstance) : ℕ :=
  3 + 4 * Φ.numVars + 2 * Φ.clauses.length + 2 * vimaxRedM Φ

/-- Definitional unfolding of `vimaxRedNV`. -/
theorem vimaxRedNV_def (Φ : Computability.ThreeSATInstance) :
    vimaxRedNV Φ = 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + 2 * vimaxRedM Φ := by
  unfold vimaxRedNV; rfl

/-- Vitality decision threshold `C = (M + 1) ^ 2 * (n + m)` in the 3-SAT to VIMAX reduction. -/
def vimaxRedThreshold (Φ : Computability.ThreeSATInstance) : ℕ :=
  (vimaxRedM Φ + 1) ^ 2 * (Φ.numVars + Φ.clauses.length)

/-- Definitional unfolding of `vimaxRedThreshold`. -/
theorem vimaxRedThreshold_def (Φ : Computability.ThreeSATInstance) :
    vimaxRedThreshold Φ = (vimaxRedM Φ + 1) ^ 2 * (Φ.numVars + Φ.clauses.length) := by
  unfold vimaxRedThreshold; rfl

/-- Boolean test checking whether clause `j` of `Φ` contains literal `(x_i, pol)`. -/
def clauseHasLit (Φ : Computability.ThreeSATInstance) (j i : ℕ) (pol : Bool) : Bool :=
  (decide (Computability.clauseLit1Var Φ j = i) && (Computability.clauseLit1Pol Φ j == pol)) ||
  (decide (Computability.clauseLit2Var Φ j = i) && (Computability.clauseLit2Pol Φ j == pol)) ||
  (decide (Computability.clauseLit3Var Φ j = i) && (Computability.clauseLit3Pol Φ j == pol))

/-- Definitional unfolding of `clauseHasLit`. -/
theorem clauseHasLit_def (Φ : Computability.ThreeSATInstance) (j i : ℕ) (pol : Bool) :
    clauseHasLit Φ j i pol =
      ((decide (Computability.clauseLit1Var Φ j = i) &&
          (Computability.clauseLit1Pol Φ j == pol)) ||
       (decide (Computability.clauseLit2Var Φ j = i) &&
          (Computability.clauseLit2Pol Φ j == pol)) ||
       (decide (Computability.clauseLit3Var Φ j = i) &&
          (Computability.clauseLit3Pol Φ j == pol))) := by
  unfold clauseHasLit; rfl

/-- Characterization of `clauseHasLit Φ j i pol = true` for valid clause and variable indices. -/
theorem clauseHasLit_iff {Φ : Computability.ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) {i : ℕ} (hi : i < Φ.numVars) (pol : Bool) :
    clauseHasLit Φ j i pol = true ↔
      (Φ.clauses[j]'hj).1 = (⟨i, hi⟩, pol) ∨
      (Φ.clauses[j]'hj).2.1 = (⟨i, hi⟩, pol) ∨
      (Φ.clauses[j]'hj).2.2 = (⟨i, hi⟩, pol) := by
  rw [clauseHasLit_def]
  simp only [Computability.clauseLit1Var_of_lt hj, Computability.clauseLit1Pol_of_lt hj,
    Computability.clauseLit2Var_of_lt hj, Computability.clauseLit2Pol_of_lt hj,
    Computability.clauseLit3Var_of_lt hj, Computability.clauseLit3Pol_of_lt hj,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.ext_iff, Fin.ext_iff,
    and_comm, or_assoc]

/-- Raw capacity matrix entry `(u, v)` on vertex indices `0 ≤ u, v < vimaxRedNV Φ` in the 3-SAT
to VIMAX reduction. -/
def vimaxRedCapRaw (Φ : Computability.ThreeSATInstance) (u v : ℕ) : ℕ :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let M := vimaxRedM Φ
  let bVar := 3 + 4 * n
  let bCl := bVar + 2 * m
  let bSrc := bCl + M
  let bSnk := bSrc + M
  let isVar (r x : ℕ) : Bool :=
    (decide (3 ≤ x) && decide (x < bVar)) && decide ((x - 3) % 4 = r)
  let isCl (r x : ℕ) : Bool :=
    (decide (bVar ≤ x) && decide (x < bCl)) && decide ((x - bVar) % 2 = r)
  let uCl := (u - bVar) / 2
  let vCl := (v - bVar) / 2
  let uVar := (u - 3) / 4
  let vVar := (v - 3) / 4
  if decide (u = 1) && decide (v = 2) then n + m
  else if (decide (u = 0) && isVar 0 v) ||
      (isVar 0 u && (decide (v = u + 2) || decide (v = u + 3))) then 2
  else if (((isVar 2 u || isVar 3 u) &&
        (decide (v = 4 * uVar + 4) || decide (v = 2))) ||
      ((isVar 1 u && decide (v = 1)) ||
      ((decide (u = 0) && isCl 0 v) ||
      ((isCl 1 u && decide (v = 1)) ||
      (((isCl 0 u && isVar 2 v) && clauseHasLit Φ uCl vVar true) ||
      (((isCl 0 u && isVar 3 v) && clauseHasLit Φ uCl vVar false) ||
      (((isVar 2 u && isCl 1 v) && clauseHasLit Φ vCl uVar true) ||
       ((isVar 3 u && isCl 1 v) && clauseHasLit Φ vCl uVar false)))))))) then 1
  else if ((decide (bCl ≤ u) && decide (u < bSrc)) && decide (v = 0)) ||
      (decide (u = 2) && (decide (bSrc ≤ v) && decide (v < bSnk))) then 3 * n + m
  else 0

/-- Definitional unfolding of `vimaxRedCapRaw`. -/
theorem vimaxRedCapRaw_def (Φ : Computability.ThreeSATInstance) (u v : ℕ) :
    vimaxRedCapRaw Φ u v =
      let n := Φ.numVars
      let m := Φ.clauses.length
      let M := vimaxRedM Φ
      let bVar := 3 + 4 * n
      let bCl := bVar + 2 * m
      let bSrc := bCl + M
      let bSnk := bSrc + M
      let isVar (r x : ℕ) : Bool :=
        (decide (3 ≤ x) && decide (x < bVar)) && decide ((x - 3) % 4 = r)
      let isCl (r x : ℕ) : Bool :=
        (decide (bVar ≤ x) && decide (x < bCl)) && decide ((x - bVar) % 2 = r)
      let uCl := (u - bVar) / 2
      let vCl := (v - bVar) / 2
      let uVar := (u - 3) / 4
      let vVar := (v - 3) / 4
      if decide (u = 1) && decide (v = 2) then n + m
      else if (decide (u = 0) && isVar 0 v) ||
          (isVar 0 u && (decide (v = u + 2) || decide (v = u + 3))) then 2
      else if (((isVar 2 u || isVar 3 u) &&
            (decide (v = 4 * uVar + 4) || decide (v = 2))) ||
          ((isVar 1 u && decide (v = 1)) ||
          ((decide (u = 0) && isCl 0 v) ||
          ((isCl 1 u && decide (v = 1)) ||
          (((isCl 0 u && isVar 2 v) && clauseHasLit Φ uCl vVar true) ||
          (((isCl 0 u && isVar 3 v) && clauseHasLit Φ uCl vVar false) ||
          (((isVar 2 u && isCl 1 v) && clauseHasLit Φ vCl uVar true) ||
           ((isVar 3 u && isCl 1 v) && clauseHasLit Φ vCl uVar false)))))))) then 1
      else if ((decide (bCl ≤ u) && decide (u < bSrc)) && decide (v = 0)) ||
          (decide (u = 2) && (decide (bSrc ≤ v) && decide (v < bSnk))) then 3 * n + m
      else 0 := by
  unfold vimaxRedCapRaw; rfl

/-- Polynomial-time Karp reduction mapping a 3-SAT instance `Φ` to its corresponding VIMAX
decision instance (`arXiv:2302.01227v1`, Appendix A, lines 739–750, Figure `np_proof.png`). -/
def threeSATToVimax (Φ : Computability.ThreeSATInstance) : VimaxInstance where
  nV := vimaxRedNV Φ
  cap := fun u v ↦ vimaxRedCapRaw Φ u.1 v.1
  keyVertex := ⟨1, by unfold vimaxRedNV; omega⟩
  threshold := vimaxRedThreshold Φ

/-- Definitional unfolding of `threeSATToVimax`. -/
theorem threeSATToVimax_def (Φ : Computability.ThreeSATInstance) :
    threeSATToVimax Φ =
      { nV := vimaxRedNV Φ
        cap := fun u v ↦ vimaxRedCapRaw Φ u.1 v.1
        keyVertex := ⟨1, by unfold vimaxRedNV; omega⟩
        threshold := vimaxRedThreshold Φ } := by
  unfold threeSATToVimax; rfl

/-- Bit-string encoding of `threeSATToVimax Φ` expanded in terms of `vimaxRedNV`,
`vimaxRedThreshold`, and `vimaxRedCapRaw`. -/
theorem encodeVimaxInstance_threeSATToVimax (Φ : Computability.ThreeSATInstance) :
    encodeVimaxInstance (threeSATToVimax Φ) =
      Computability.encodeUnaryNat (vimaxRedNV Φ) ++
      Computability.encodeUnaryNat 1 ++
      Computability.encodeUnaryNat (vimaxRedThreshold Φ) ++
      (List.finRange (vimaxRedNV Φ)).flatMap fun u ↦
        (List.finRange (vimaxRedNV Φ)).flatMap fun v ↦
          Computability.encodeUnaryNat (vimaxRedCapRaw Φ u.1 v.1) := by
  rw [encodeVimaxInstance_def, threeSATToVimax_def]

/-! ### 2. Reduction Vertices and Raw Capacity Characterization -/

section ReductionGraph

/-- Integer-valued capacity assignment on `Fin (vimaxRedNV Φ)` for the reduction network. -/
@[expose] def redCap (Φ : Computability.ThreeSATInstance) :
    Assignment (UnitHom (Fin (vimaxRedNV Φ))) ℤ :=
  fun u w _ ↦ (vimaxRedCapRaw Φ u.1 w.1 : ℤ)

/-- `redCap Φ` is entrywise nonnegative. -/
theorem redCap_nonneg (Φ : Computability.ThreeSATInstance) : 0 ≤ redCap Φ :=
  fun _ _ _ ↦ Int.natCast_nonneg _

/-- Entrywise evaluation of `redCap Φ`. -/
@[simp] theorem redCap_apply (Φ : Computability.ThreeSATInstance)
    (u w : Fin (vimaxRedNV Φ)) :
    redCap Φ (.edge : UnitHom _ u w) = (vimaxRedCapRaw Φ u.1 w.1 : ℤ) := rfl

/-- Source hub vertex `d₁` (index `0`). -/
@[expose] def redD1 (Φ : Computability.ThreeSATInstance) : Fin (vimaxRedNV Φ) :=
  ⟨0, by unfold vimaxRedNV; omega⟩

/-- Key vertex `k` (index `1`). -/
@[expose] def redK (Φ : Computability.ThreeSATInstance) : Fin (vimaxRedNV Φ) :=
  ⟨1, by unfold vimaxRedNV; omega⟩

/-- Sink hub vertex `d₂` (index `2`). -/
@[expose] def redD2 (Φ : Computability.ThreeSATInstance) : Fin (vimaxRedNV Φ) :=
  ⟨2, by unfold vimaxRedNV; omega⟩

/-- Variable entry vertex `a_i` (index `3 + 4 * i`). -/
@[expose] def redVarA (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    Fin (vimaxRedNV Φ) := ⟨3 + 4 * i.1, by unfold vimaxRedNV; omega⟩

/-- Variable exit vertex `b_i` (index `3 + 4 * i + 1`). -/
@[expose] def redVarB (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    Fin (vimaxRedNV Φ) := ⟨3 + 4 * i.1 + 1, by unfold vimaxRedNV; omega⟩

/-- Positive literal vertex `t_i` (index `3 + 4 * i + 2`). -/
@[expose] def redVarT (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    Fin (vimaxRedNV Φ) := ⟨3 + 4 * i.1 + 2, by unfold vimaxRedNV; omega⟩

/-- Negative literal vertex `f_i` (index `3 + 4 * i + 3`). -/
@[expose] def redVarF (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    Fin (vimaxRedNV Φ) := ⟨3 + 4 * i.1 + 3, by unfold vimaxRedNV; omega⟩

/-- Clause entry vertex `u_j` (index `3 + 4 * n + 2 * j`). -/
@[expose] def redClauseU (Φ : Computability.ThreeSATInstance) (j : Fin Φ.clauses.length) :
    Fin (vimaxRedNV Φ) := ⟨3 + 4 * Φ.numVars + 2 * j.1, by unfold vimaxRedNV; omega⟩

/-- Clause exit vertex `v_j` (index `3 + 4 * n + 2 * j + 1`). -/
@[expose] def redClauseV (Φ : Computability.ThreeSATInstance) (j : Fin Φ.clauses.length) :
    Fin (vimaxRedNV Φ) := ⟨3 + 4 * Φ.numVars + 2 * j.1 + 1, by unfold vimaxRedNV; omega⟩

/-- Source-side leaf vertex `p` feeding `d₁`. -/
@[expose] def redSrcLeaf (Φ : Computability.ThreeSATInstance) (p : Fin (vimaxRedM Φ)) :
    Fin (vimaxRedNV Φ) :=
  ⟨3 + 4 * Φ.numVars + 2 * Φ.clauses.length + p.1, by unfold vimaxRedNV; omega⟩

/-- Sink-side leaf vertex `q` fed by `d₂`. -/
@[expose] def redSnkLeaf (Φ : Computability.ThreeSATInstance) (q : Fin (vimaxRedM Φ)) :
    Fin (vimaxRedNV Φ) :=
  ⟨3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ + q.1, by unfold vimaxRedNV; omega⟩

/-- Index of `redD1 Φ` is `0`. -/
@[simp] theorem val_redD1 (Φ : Computability.ThreeSATInstance) : (redD1 Φ).1 = 0 := rfl

/-- Index of `redK Φ` is `1`. -/
@[simp] theorem val_redK (Φ : Computability.ThreeSATInstance) : (redK Φ).1 = 1 := rfl

/-- Index of `redD2 Φ` is `2`. -/
@[simp] theorem val_redD2 (Φ : Computability.ThreeSATInstance) : (redD2 Φ).1 = 2 := rfl

/-- Index of `redVarA Φ i` is `3 + 4 * i`. -/
@[simp] theorem val_redVarA (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    (redVarA Φ i).1 = 3 + 4 * i.1 := rfl

/-- Index of `redVarB Φ i` is `3 + 4 * i + 1`. -/
@[simp] theorem val_redVarB (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    (redVarB Φ i).1 = 3 + 4 * i.1 + 1 := rfl

/-- Index of `redVarT Φ i` is `3 + 4 * i + 2`. -/
@[simp] theorem val_redVarT (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    (redVarT Φ i).1 = 3 + 4 * i.1 + 2 := rfl

/-- Index of `redVarF Φ i` is `3 + 4 * i + 3`. -/
@[simp] theorem val_redVarF (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    (redVarF Φ i).1 = 3 + 4 * i.1 + 3 := rfl

/-- Index of `redClauseU Φ j` is `3 + 4 * n + 2 * j`. -/
@[simp] theorem val_redClauseU (Φ : Computability.ThreeSATInstance)
    (j : Fin Φ.clauses.length) : (redClauseU Φ j).1 = 3 + 4 * Φ.numVars + 2 * j.1 := rfl

/-- Index of `redClauseV Φ j` is `3 + 4 * n + 2 * j + 1`. -/
@[simp] theorem val_redClauseV (Φ : Computability.ThreeSATInstance)
    (j : Fin Φ.clauses.length) : (redClauseV Φ j).1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1 := rfl

/-- Index of `redSrcLeaf Φ p` is `3 + 4 * n + 2 * m + p`. -/
@[simp] theorem val_redSrcLeaf (Φ : Computability.ThreeSATInstance)
    (p : Fin (vimaxRedM Φ)) :
    (redSrcLeaf Φ p).1 = 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + p.1 := rfl

/-- Index of `redSnkLeaf Φ q` is `3 + 4 * n + 2 * m + M + q`. -/
@[simp] theorem val_redSnkLeaf (Φ : Computability.ThreeSATInstance)
    (q : Fin (vimaxRedM Φ)) :
    (redSnkLeaf Φ q).1 = 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ + q.1 := rfl

/-- `Finset`-indexed membership of `threeSATToVimax Φ` in `vimaxLanguage` expressed directly on
`redCap Φ`, `redK Φ`, and `vimaxRedThreshold Φ`. -/
theorem mem_vimaxLanguage_threeSATToVimax_iff (Φ : Computability.ThreeSATInstance) :
    threeSATToVimax Φ ∈ vimaxLanguage ↔
      ∃ S : Finset (Fin (vimaxRedNV Φ)), redK Φ ∉ S ∧
        (vimaxRedThreshold Φ : ℤ) ≤
          allPairsVitality (deleteVertsCap (redCap Φ) (S : Set (Fin (vimaxRedNV Φ))))
            (redK Φ) := by
  rw [mem_vimaxLanguage_iff_finset, threeSATToVimax_def, vimaxInstanceCap_def]
  rfl

/-- Distinct `Fin (vimaxRedNV Φ)` indices yield distinct vertices. -/
theorem redVal_ne {Φ : Computability.ThreeSATInstance} {x y : Fin (vimaxRedNV Φ)}
    (h : x.1 ≠ y.1) : x ≠ y := fun hxy ↦ h (congrArg Fin.val hxy)

/-- Injectivity of `redVarA Φ` on variable indices. -/
theorem redVarA_inj (Φ : Computability.ThreeSATInstance) :
    Set.InjOn (redVarA Φ) ↑(univ : Finset (Fin Φ.numVars)) :=
  fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- Injectivity of `redVarT Φ` on variable indices. -/
theorem redVarT_inj (Φ : Computability.ThreeSATInstance) :
    Set.InjOn (redVarT Φ) ↑(univ : Finset (Fin Φ.numVars)) :=
  fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- Injectivity of `redVarF Φ` on variable indices. -/
theorem redVarF_inj (Φ : Computability.ThreeSATInstance) :
    Set.InjOn (redVarF Φ) ↑(univ : Finset (Fin Φ.numVars)) :=
  fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- Injectivity of `redClauseU Φ` on clause indices. -/
theorem redClauseU_inj (Φ : Computability.ThreeSATInstance) :
    Set.InjOn (redClauseU Φ) ↑(univ : Finset (Fin Φ.clauses.length)) :=
  fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- Injectivity of `redSrcLeaf Φ` on any subset `A`. -/
theorem redSrcLeaf_inj (Φ : Computability.ThreeSATInstance)
    {A : Finset (Fin (vimaxRedM Φ))} : Set.InjOn (redSrcLeaf Φ) ↑A :=
  fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- Injectivity of `redSnkLeaf Φ` on any subset `A`. -/
theorem redSnkLeaf_inj (Φ : Computability.ThreeSATInstance)
    {A : Finset (Fin (vimaxRedM Φ))} : Set.InjOn (redSnkLeaf Φ) ↑A :=
  fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

private lemma isVar_iff (Φ : Computability.ThreeSATInstance) (r : ℕ) (hr : r < 4)
    (x : Fin (vimaxRedNV Φ)) :
    (3 ≤ x.1 ∧ x.1 < 3 + 4 * Φ.numVars) ∧ (x.1 - 3) % 4 = r ↔
      ∃ i : Fin Φ.numVars, x.1 = 3 + 4 * i.1 + r := by
  constructor
  · rintro ⟨⟨h3, hlt⟩, hmod⟩; exact ⟨⟨(x.1 - 3) / 4, by omega⟩, by simp; omega⟩
  · rintro ⟨i, hx⟩; have hi := i.2; omega

private lemma isCl_iff (Φ : Computability.ThreeSATInstance) (r : ℕ) (hr : r < 2)
    (x : Fin (vimaxRedNV Φ)) :
    (3 + 4 * Φ.numVars ≤ x.1 ∧ x.1 < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length) ∧
      (x.1 - (3 + 4 * Φ.numVars)) % 2 = r ↔
      ∃ j : Fin Φ.clauses.length, x.1 = 3 + 4 * Φ.numVars + 2 * j.1 + r := by
  constructor
  · rintro ⟨⟨h3, hlt⟩, hmod⟩
    exact ⟨⟨(x.1 - (3 + 4 * Φ.numVars)) / 2, by omega⟩, by simp; omega⟩
  · rintro ⟨j, hx⟩; have hj := j.2; omega

private lemma isSrc_iff (Φ : Computability.ThreeSATInstance) (x : Fin (vimaxRedNV Φ)) :
    3 + 4 * Φ.numVars + 2 * Φ.clauses.length ≤ x.1 ∧
      x.1 < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ ↔
      ∃ p : Fin (vimaxRedM Φ), x.1 = 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + p.1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x.1 - (3 + 4 * Φ.numVars + 2 * Φ.clauses.length), by omega⟩, by simp; omega⟩
  · rintro ⟨p, hx⟩; have hp := p.2; omega

private lemma isSnk_iff (Φ : Computability.ThreeSATInstance) (x : Fin (vimaxRedNV Φ)) :
    3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ ≤ x.1 ∧
      x.1 < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + 2 * vimaxRedM Φ ↔
      ∃ q : Fin (vimaxRedM Φ),
        x.1 = 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ + q.1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x.1 - (3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ), by omega⟩,
      by simp; omega⟩
  · rintro ⟨q, hx⟩; have hq := q.2; omega

/-- Arithmetic characterization of `vimaxRedCapRaw Φ u.1 v.1` for vertices `u, v` in the
reduction network. -/
theorem vimaxRedCapRaw_eq (Φ : Computability.ThreeSATInstance)
    (u v : Fin (vimaxRedNV Φ)) :
    vimaxRedCapRaw Φ u.1 v.1 =
      if u.1 = 1 ∧ v.1 = 2 then Φ.numVars + Φ.clauses.length
      else if (u.1 = 0 ∧ ∃ i : Fin Φ.numVars, v.1 = 3 + 4 * i.1) ∨
          (∃ i : Fin Φ.numVars, u.1 = 3 + 4 * i.1 ∧
            (v.1 = 3 + 4 * i.1 + 2 ∨ v.1 = 3 + 4 * i.1 + 3)) then 2
      else if (∃ i : Fin Φ.numVars, (u.1 = 3 + 4 * i.1 + 2 ∨ u.1 = 3 + 4 * i.1 + 3) ∧
            (v.1 = 3 + 4 * i.1 + 1 ∨ v.1 = 2)) ∨
          (∃ i : Fin Φ.numVars, u.1 = 3 + 4 * i.1 + 1 ∧ v.1 = 1) ∨
          (u.1 = 0 ∧ ∃ j : Fin Φ.clauses.length, v.1 = 3 + 4 * Φ.numVars + 2 * j.1) ∨
          (∃ j : Fin Φ.clauses.length, u.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧ v.1 = 1) ∨
          (∃ (j : Fin Φ.clauses.length) (i : Fin Φ.numVars),
            u.1 = 3 + 4 * Φ.numVars + 2 * j.1 ∧ v.1 = 3 + 4 * i.1 + 2 ∧
            clauseHasLit Φ j.1 i.1 true = true) ∨
          (∃ (j : Fin Φ.clauses.length) (i : Fin Φ.numVars),
            u.1 = 3 + 4 * Φ.numVars + 2 * j.1 ∧ v.1 = 3 + 4 * i.1 + 3 ∧
            clauseHasLit Φ j.1 i.1 false = true) ∨
          (∃ (i : Fin Φ.numVars) (j : Fin Φ.clauses.length),
            u.1 = 3 + 4 * i.1 + 2 ∧ v.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧
            clauseHasLit Φ j.1 i.1 true = true) ∨
          (∃ (i : Fin Φ.numVars) (j : Fin Φ.clauses.length),
            u.1 = 3 + 4 * i.1 + 3 ∧ v.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧
            clauseHasLit Φ j.1 i.1 false = true) then 1
      else if (∃ p : Fin (vimaxRedM Φ), u.1 = 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + p.1 ∧
            v.1 = 0) ∨
          (u.1 = 2 ∧ ∃ q : Fin (vimaxRedM Φ),
            v.1 = 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ + q.1) then
        3 * Φ.numVars + Φ.clauses.length
      else 0 := by
  dsimp only [vimaxRedCapRaw]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    isVar_iff Φ 0 (by omega), isVar_iff Φ 1 (by omega), isVar_iff Φ 2 (by omega),
    isVar_iff Φ 3 (by omega), isCl_iff Φ 0 (by omega), isCl_iff Φ 1 (by omega),
    isSrc_iff Φ, add_zero]
  have h2 : (u.1 = 0 ∧ ∃ i : Fin Φ.numVars, v.1 = 3 + 4 * i.1) ∨
      ((∃ i : Fin Φ.numVars, u.1 = 3 + 4 * i.1) ∧ (v.1 = u.1 + 2 ∨ v.1 = u.1 + 3)) ↔
      (u.1 = 0 ∧ ∃ i : Fin Φ.numVars, v.1 = 3 + 4 * i.1) ∨
      (∃ i : Fin Φ.numVars, u.1 = 3 + 4 * i.1 ∧
        (v.1 = 3 + 4 * i.1 + 2 ∨ v.1 = 3 + 4 * i.1 + 3)) :=
    or_congr Iff.rfl ⟨fun ⟨⟨i, hu⟩, hv⟩ ↦ ⟨i, hu, by omega⟩, fun ⟨i, hu, hv⟩ ↦ ⟨⟨i, hu⟩, by omega⟩⟩
  have h3 : (((∃ i : Fin Φ.numVars, u.1 = 3 + 4 * i.1 + 2) ∨
        (∃ i : Fin Φ.numVars, u.1 = 3 + 4 * i.1 + 3)) ∧
        (v.1 = 4 * ((u.1 - 3) / 4) + 4 ∨ v.1 = 2)) ∨
      (((∃ i : Fin Φ.numVars, u.1 = 3 + 4 * i.1 + 1) ∧ v.1 = 1) ∨
      ((u.1 = 0 ∧ ∃ j : Fin Φ.clauses.length, v.1 = 3 + 4 * Φ.numVars + 2 * j.1) ∨
      (((∃ j : Fin Φ.clauses.length, u.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1) ∧ v.1 = 1) ∨
      ((((∃ j : Fin Φ.clauses.length, u.1 = 3 + 4 * Φ.numVars + 2 * j.1) ∧
          ∃ i : Fin Φ.numVars, v.1 = 3 + 4 * i.1 + 2) ∧
          clauseHasLit Φ ((u.1 - (3 + 4 * Φ.numVars)) / 2) ((v.1 - 3) / 4) true = true) ∨
      ((((∃ j : Fin Φ.clauses.length, u.1 = 3 + 4 * Φ.numVars + 2 * j.1) ∧
          ∃ i : Fin Φ.numVars, v.1 = 3 + 4 * i.1 + 3) ∧
          clauseHasLit Φ ((u.1 - (3 + 4 * Φ.numVars)) / 2) ((v.1 - 3) / 4) false = true) ∨
      ((((∃ i : Fin Φ.numVars, u.1 = 3 + 4 * i.1 + 2) ∧
          ∃ j : Fin Φ.clauses.length, v.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1) ∧
          clauseHasLit Φ ((v.1 - (3 + 4 * Φ.numVars)) / 2) ((u.1 - 3) / 4) true = true) ∨
       (((∃ i : Fin Φ.numVars, u.1 = 3 + 4 * i.1 + 3) ∧
          ∃ j : Fin Φ.clauses.length, v.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1) ∧
          clauseHasLit Φ ((v.1 - (3 + 4 * Φ.numVars)) / 2) ((u.1 - 3) / 4) false = true))))))) ↔
      (∃ i : Fin Φ.numVars, (u.1 = 3 + 4 * i.1 + 2 ∨ u.1 = 3 + 4 * i.1 + 3) ∧
        (v.1 = 3 + 4 * i.1 + 1 ∨ v.1 = 2)) ∨
      (∃ i : Fin Φ.numVars, u.1 = 3 + 4 * i.1 + 1 ∧ v.1 = 1) ∨
      (u.1 = 0 ∧ ∃ j : Fin Φ.clauses.length, v.1 = 3 + 4 * Φ.numVars + 2 * j.1) ∨
      (∃ j : Fin Φ.clauses.length, u.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧ v.1 = 1) ∨
      (∃ (j : Fin Φ.clauses.length) (i : Fin Φ.numVars),
        u.1 = 3 + 4 * Φ.numVars + 2 * j.1 ∧ v.1 = 3 + 4 * i.1 + 2 ∧
        clauseHasLit Φ j.1 i.1 true = true) ∨
      (∃ (j : Fin Φ.clauses.length) (i : Fin Φ.numVars),
        u.1 = 3 + 4 * Φ.numVars + 2 * j.1 ∧ v.1 = 3 + 4 * i.1 + 3 ∧
        clauseHasLit Φ j.1 i.1 false = true) ∨
      (∃ (i : Fin Φ.numVars) (j : Fin Φ.clauses.length),
        u.1 = 3 + 4 * i.1 + 2 ∧ v.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧
        clauseHasLit Φ j.1 i.1 true = true) ∨
      (∃ (i : Fin Φ.numVars) (j : Fin Φ.clauses.length),
        u.1 = 3 + 4 * i.1 + 3 ∧ v.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧
        clauseHasLit Φ j.1 i.1 false = true) := by
    constructor
    · rintro (⟨⟨i, hu⟩ | ⟨i, hu⟩, hv⟩ | ⟨⟨i, hu⟩, hv⟩ | h | ⟨⟨j, hu⟩, hv⟩ |
        ⟨⟨⟨j, hu⟩, ⟨i, hv⟩⟩, hc⟩ | ⟨⟨⟨j, hu⟩, ⟨i, hv⟩⟩, hc⟩ |
        ⟨⟨⟨i, hu⟩, ⟨j, hv⟩⟩, hc⟩ | ⟨⟨⟨i, hu⟩, ⟨j, hv⟩⟩, hc⟩)
      · exact Or.inl ⟨i, Or.inl hu, hv.imp (fun h ↦ by omega) id⟩
      · exact Or.inl ⟨i, Or.inr hu, hv.imp (fun h ↦ by omega) id⟩
      · exact Or.inr (Or.inl ⟨i, hu, hv⟩)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hu, hv⟩)))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, hu, hv, ?_⟩))))
        convert hc using 2 <;> omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, hu, hv, ?_⟩)))))
        convert hc using 2 <;> omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hu, hv, ?_⟩))))))
        convert hc using 2 <;> omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hu, hv, ?_⟩))))))
        convert hc using 2 <;> omega
    · rintro (⟨i, hu | hu, hv⟩ | ⟨i, hu, hv⟩ | h | ⟨j, hu, hv⟩ |
        ⟨j, i, hu, hv, hc⟩ | ⟨j, i, hu, hv, hc⟩ | ⟨i, j, hu, hv, hc⟩ | ⟨i, j, hu, hv, hc⟩)
      · exact Or.inl ⟨Or.inl ⟨i, hu⟩, hv.imp (fun h ↦ by omega) id⟩
      · exact Or.inl ⟨Or.inr ⟨i, hu⟩, hv.imp (fun h ↦ by omega) id⟩
      · exact Or.inr (Or.inl ⟨⟨i, hu⟩, hv⟩)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨j, hu⟩, hv⟩)))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨⟨j, hu⟩, ⟨i, hv⟩⟩, ?_⟩))))
        convert hc using 2 <;> omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨⟨j, hu⟩, ⟨i, hv⟩⟩, ?_⟩)))))
        convert hc using 2 <;> omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨⟨i, hu⟩, ⟨j, hv⟩⟩, ?_⟩))))))
        convert hc using 2 <;> omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨⟨i, hu⟩, ⟨j, hv⟩⟩, ?_⟩))))))
        convert hc using 2 <;> omega
  have h4 : ((∃ p : Fin (vimaxRedM Φ), u.1 = 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + p.1) ∧
        v.1 = 0) ∨
      (u.1 = 2 ∧
        3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ ≤ v.1 ∧
        v.1 < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ + vimaxRedM Φ) ↔
      (∃ p : Fin (vimaxRedM Φ), u.1 = 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + p.1 ∧ v.1 = 0) ∨
      (u.1 = 2 ∧ ∃ q : Fin (vimaxRedM Φ),
        v.1 = 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ + q.1) := by
    exact or_congr ⟨fun ⟨⟨p, hu⟩, hv⟩ ↦ ⟨p, hu, hv⟩, fun ⟨p, hu, hv⟩ ↦ ⟨⟨p, hu⟩, hv⟩⟩
      (and_congr_right fun _ ↦ by
        rw [show 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ + vimaxRedM Φ =
          3 + 4 * Φ.numVars + 2 * Φ.clauses.length + 2 * vimaxRedM Φ by omega]
        exact isSnk_iff Φ v)
  simp only [h2, h3, h4]

end ReductionGraph

end Papers.arxiv_2302_01227
