module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2304_02524.TwoSAT

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Appendix C (Part 1): `#XSAT`, `PerfMatch`, Spider Fusion, and ZW Graph Compiler

This module provides Definitions 5 & 6 (`#XSAT`, `#1-in-3SAT`, `PerfMatch`), the ZW-calculus
spider-fusion and modular `Z_2` identities (`zw_w_spider_fusion`, `zw_z_spider_fusion`,
`zw_z2_mod_gadget_eq`), ordered filter helper `zw_pairwise_filter_range`, and the
polynomial-time ZW-calculus graph compiler `xsatToPerfMatchGraph` with recovery map
`xsatToPerfMatchPost` (`Theorem 8`, `qpl_paper.tex:769–811`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Definitions 5 & 6 and ZW-Calculus Spider Fusion -/

/-- Exact-one Boolean evaluation of a clause `c`: `true` iff Hamming weight of satisfied literals is
`1` (`Definition 5`, `qpl_paper.tex:717–723`). -/
@[expose]
def evalExactOneClause (σ : ℕ → Bool) (c : Clause ℕ) : Bool :=
  (c.filter fun l ↦ σ l.1 == l.2).length == 1

lemma evalExactOneClause_def (σ : ℕ → Bool) (c : Clause ℕ) :
    evalExactOneClause σ c = ((c.filter fun l ↦ σ l.1 == l.2).length == 1) := rfl

/-- Exact-one Boolean evaluation of a `DeclaredCNF` on `x : Fin φ.numVars → Bool`. -/
@[expose]
def evalDeclaredXSAT (φ : DeclaredCNF) (x : Fin φ.numVars → Bool) : Bool :=
  φ.formula.all fun c ↦
    evalExactOneClause (fun v ↦ if h : v < φ.numVars then x ⟨v, h⟩ else false) c

lemma evalDeclaredXSAT_def (φ : DeclaredCNF) (x : Fin φ.numVars → Bool) :
    evalDeclaredXSAT φ x =
      (φ.formula.all fun c ↦
        evalExactOneClause (fun v ↦ if h : v < φ.numVars then x ⟨v, h⟩ else false) c) := rfl

/-- **Definition 5 (`#XSAT`, `qpl_paper.tex:717–723`)**: number of assignments `x ∈ 𝔹^n` under which
every clause of `φ` has exact Hamming weight `1` (`0` if `φ` is ill-formed). -/
@[expose]
def SharpDeclaredXSAT (φ : DeclaredCNF) : ℕ :=
  if φ.wellFormed then
    (Finset.univ.filter fun x : Fin φ.numVars → Bool ↦ evalDeclaredXSAT φ x = true).card
  else 0

lemma SharpDeclaredXSAT_def (φ : DeclaredCNF) :
    SharpDeclaredXSAT φ =
      if φ.wellFormed then
        (Finset.univ.filter fun x : Fin φ.numVars → Bool ↦ evalDeclaredXSAT φ x = true).card
      else 0 := rfl

/-- Domain of `1-in-3SAT` instances (`k_i = 3` for all clauses `i`, `Definition 5`). -/
@[expose]
def oneInThreeSATSet : Set DeclaredCNF :=
  {φ | φ.WellFormed ∧ ∀ c ∈ φ.formula, c.length = 3}

/-- **`#1-in-3SAT`** (`Definition 5` restricted to `oneInThreeSATSet`). -/
@[expose]
def SharpOneInThreeSAT (φ : {φ : DeclaredCNF // φ ∈ oneInThreeSATSet}) : ℕ :=
  SharpDeclaredXSAT φ.1

/-- **Definition 6 (`#PERFECT-MATCHINGS`, `qpl_paper.tex:725–727`)**: number of perfect matchings
`PerfMatch(G)` of an undirected simple graph `G` (`Cslib.Complexity.Graph`). -/
@[expose]
noncomputable def PerfMatch (G : Graph) : ℕ :=
  Nat.card {M : G.induced.Subgraph // M.IsPerfectMatching}

lemma PerfMatch_def (G : Graph) :
    PerfMatch G = Nat.card {M : G.induced.Subgraph // M.IsPerfectMatching} := rfl

/-- **ZW-Calculus W-Spider Fusion (`\tikzfig{reductions/perfmatch-zwfusion}`,
`qpl_paper.tex:735`)**: contracting an `(m + 1)`-legged W-spider and an `(n + 1)`-legged W-spider
across a `2`-legged W-spider yields an `(m + n)`-legged W-spider. -/
theorem zw_w_spider_fusion (m n : ℕ) (x : Fin m → Bool) (y : Fin n → Bool) :
    (∑ u : Bool, ∑ v : Bool,
      wSpiderTensor (m + 1) (Fin.snoc (α := fun _ ↦ Bool) x u) * wSpiderTensor 2 ![u, v] *
        wSpiderTensor (n + 1) (Fin.cons v y)) =
      wSpiderTensor (m + n) (Fin.append x y) := by
  have hcard_snoc : ∀ u : Bool,
      (Finset.univ.filter fun i : Fin (m + 1) ↦
        Fin.snoc (α := fun _ ↦ Bool) x u i = true).card =
        (Finset.univ.filter fun i : Fin m ↦ x i = true).card + (if u = true then 1 else 0) := by
    intro u
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp
  have hcard_cons : ∀ v : Bool,
      (Finset.univ.filter fun j : Fin (n + 1) ↦
        Fin.cons (α := fun _ ↦ Bool) v y j = true).card =
        (if v = true then 1 else 0) + (Finset.univ.filter fun j : Fin n ↦ y j = true).card := by
    intro v
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp
  have hcard_app :
      (Finset.univ.filter fun k : Fin (m + n) ↦ Fin.append x y k = true).card =
        (Finset.univ.filter fun i : Fin m ↦ x i = true).card +
          (Finset.univ.filter fun j : Fin n ↦ y j = true).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [wSpiderTensor_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [wSpiderTensor_eq_ite, hcard_snoc, hcard_cons, hcard_app]
  set a := (Finset.univ.filter fun i : Fin m ↦ x i = true).card
  set b := (Finset.univ.filter fun j : Fin n ↦ y j = true).card
  rcases a with _ | _ | a <;> rcases b with _ | _ | b
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp; omega

/-- **ZW-Calculus Z-Spider Fusion (`\tikzfig{reductions/perfmatch-zwfusion}`,
`qpl_paper.tex:735`)**: contracting an `(m + 1)`-legged ZW Z-spider and an `(n + 1)`-legged ZW
Z-spider across a `2`-legged ZW Z-spider yields an `(m + n)`-legged ZW Z-spider. -/
theorem zw_z_spider_fusion (m n : ℕ) (x : Fin m → Bool) (y : Fin n → Bool) :
    (∑ u : Bool, ∑ v : Bool,
      zwZSpiderTensor (m + 1) (Fin.snoc (α := fun _ ↦ Bool) x u) * zwZSpiderTensor 2 ![u, v] *
        zwZSpiderTensor (n + 1) (Fin.cons v y)) =
      zwZSpiderTensor (m + n) (Fin.append x y) := by
  have hsnoc : ∀ (u b : Bool),
      (∀ i : Fin (m + 1), Fin.snoc (α := fun _ ↦ Bool) x u i = b) ↔
        (∀ i : Fin m, x i = b) ∧ u = b := fun u b ↦ by
    rw [Fin.forall_fin_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, and_comm]
  have hcons : ∀ (v b : Bool),
      (∀ j : Fin (n + 1), Fin.cons (α := fun _ ↦ Bool) v y j = b) ↔
        v = b ∧ (∀ j : Fin n, y j = b) := fun v b ↦ by
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have happ : ∀ b : Bool,
      (∀ k : Fin (m + n), Fin.append x y k = b) ↔
        (∀ i : Fin m, x i = b) ∧ (∀ j : Fin n, y j = b) := fun b ↦ by
    constructor
    · intro h
      exact ⟨fun i ↦ by simpa [Fin.append_left] using h (Fin.castAdd n i),
             fun j ↦ by simpa [Fin.append_right] using h (Fin.natAdd m j)⟩
    · rintro ⟨hx, hy⟩ k
      refine Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hx i)
        (fun j ↦ by simpa [Fin.append_right] using hy j) k
  rw [Fintype.sum_bool, Fintype.sum_bool]
  simp only [zwZSpiderTensor_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [zwZSpiderTensor_eq_ite, hsnoc, hcons, happ]
  rcases m with _ | m <;> rcases n with _ | n
  · simp
  · by_cases hy0 : ∀ j : Fin (n + 1), y j = false <;>
      by_cases hy1 : ∀ j : Fin (n + 1), y j = true
    · exact False.elim (Bool.false_ne_true ((hy0 0).symm.trans (hy1 0)))
    · simp [hy0]
    · simp [hy1]
    · simp [hy0, hy1]
  · by_cases hx0 : ∀ i : Fin (m + 1), x i = false <;>
      by_cases hx1 : ∀ i : Fin (m + 1), x i = true
    · exact False.elim (Bool.false_ne_true ((hx0 0).symm.trans (hx1 0)))
    · simp [hx0]
    · simp [hx1]
    · simp [hx0, hx1]
  · by_cases hx0 : ∀ i : Fin (m + 1), x i = false <;>
      by_cases hx1 : ∀ i : Fin (m + 1), x i = true
    · exact False.elim (Bool.false_ne_true ((hx0 0).symm.trans (hx1 0)))
    · by_cases hy0 : ∀ j : Fin (n + 1), y j = false <;>
        by_cases hy1 : ∀ j : Fin (n + 1), y j = true
      · exact False.elim (Bool.false_ne_true ((hy0 0).symm.trans (hy1 0)))
      · simp [hx0, hy0]
      · simp [hx0, hy1]
      · simp [hx0, hy0, hy1]
    · by_cases hy0 : ∀ j : Fin (n + 1), y j = false <;>
        by_cases hy1 : ∀ j : Fin (n + 1), y j = true
      · exact False.elim (Bool.false_ne_true ((hy0 0).symm.trans (hy1 0)))
      · simp [hx1, hy0]
      · simp [hx1, hy1]
      · simp [hx1, hy0, hy1]
    · by_cases hy0 : ∀ j : Fin (n + 1), y j = false <;>
        by_cases hy1 : ∀ j : Fin (n + 1), y j = true
      · exact False.elim (Bool.false_ne_true ((hy0 0).symm.trans (hy1 0)))
      · simp [hx0, hx1, hy0]
      · simp [hx0, hx1, hy1]
      · simp [hx0, hx1, hy0, hy1]

/-- **Modular `Z_2`-Spider Elimination (Appendix C, `qpl_paper.tex:787–789`)**: `t`
copies in series of the `diag(1, 2)` W-spider gadget equal `diag(1, 2^t)`, which is congruent modulo
`2^t + 1` to the `2`-legged ZW Z-spider `diag(1, -1)`. -/
theorem zw_z2_mod_gadget_eq (t : ℕ) (x y : Bool) :
    (if x = y then (if x then (2 : ℤ) ^ t else 1) else 0) ≡
      (if x = y then (if x then (-1 : ℤ) else 1) else 0) [ZMOD ((2 : ℤ) ^ t + 1)] := by
  cases x <;> cases y <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  · rfl
  · rfl
  · rfl
  · rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩

/-! ### 2. ZW-Calculus Graph Compiler `xsatToPerfMatchGraph` -/

/-- Flattened list of literal occurrences in `Cs : CNF ℕ`. -/
@[expose]
def zwFlatLits (Cs : CNF ℕ) : List (Literal ℕ) :=
  (List.range Cs.length).flatMap fun j ↦ Cs.getD j []

/-- Prefix literal count before clause `j`. -/
@[expose]
def zwLitPrefixLen (Cs : CNF ℕ) (j : ℕ) : ℕ :=
  ((List.range j).flatMap fun j' ↦ Cs.getD j' []).length

/-- Clause index containing flat literal occurrence `e`. -/
@[expose]
def zwClauseOf (Cs : CNF ℕ) (e : ℕ) : ℕ :=
  ((List.range Cs.length).filter fun j ↦ decide (zwLitPrefixLen Cs (j + 1) ≤ e)).length

/-- Earlier occurrences `< e` of the same variable as `lits[e]`. -/
@[expose]
def zwPrevOccs (lits : List (Literal ℕ)) (e : ℕ) : List ℕ :=
  (List.range e).filter fun e' ↦ decide ((lits.getD e' (0, false)).1 = (lits.getD e (0, false)).1)

/-- Later occurrences `> e` of the same variable as `lits[e]`. -/
@[expose]
def zwNextOccs (lits : List (Literal ℕ)) (e : ℕ) : List ℕ :=
  (List.range lits.length).filter fun e' ↦
    decide (e < e' ∧ (lits.getD e' (0, false)).1 = (lits.getD e (0, false)).1)

/-- Occurrences of degree-`1` variables (`prev = []`, `next = []`). -/
@[expose]
def zwOneOccs (lits : List (Literal ℕ)) : List ℕ :=
  (List.range lits.length).filter fun e ↦
    (zwPrevOccs lits e).isEmpty && (zwNextOccs lits e).isEmpty

/-- Non-first occurrences (`prev ≠ []`), one per `Z_3`-gadget. -/
@[expose]
def zwNonFirstOccs (lits : List (Literal ℕ)) : List ℕ :=
  (List.range lits.length).filter fun e ↦ !(zwPrevOccs lits e).isEmpty

/-- Occurrences with `≥ 2` earlier occurrences (`2 ≤ prev.length`), one per fusion `Z_2`. -/
@[expose]
def zwTwoPlusOccs (lits : List (Literal ℕ)) : List ℕ :=
  (List.range lits.length).filter fun e ↦ decide (2 ≤ (zwPrevOccs lits e).length)

/-- Last occurrences of degree-`≥ 2` variables (`prev ≠ []`, `next = []`). -/
@[expose]
def zwLastMultiOccs (lits : List (Literal ℕ)) : List ℕ :=
  (List.range lits.length).filter fun e ↦
    !(zwPrevOccs lits e).isEmpty && (zwNextOccs lits e).isEmpty

/-- Negated literal occurrences (`l.2 = false`). -/
@[expose]
def zwNegOccs (lits : List (Literal ℕ)) : List ℕ :=
  (List.range lits.length).filter fun e ↦ !(lits.getD e (0, false)).2

/-- Position of `e` among strictly sorted elements `< e` in `S`. -/
@[expose]
def zwFilterIdx (S : List ℕ) (e : ℕ) : ℕ :=
  (S.filter fun e' ↦ decide (e' < e)).length

/-- Starting vertex index for negative-literal degree-2 `Z` vertices. -/
@[expose]
def zwBaseNeg (Cs : CNF ℕ) : ℕ := Cs.length

/-- Starting vertex index for `Z_3` variable-copy gadgets. -/
@[expose]
def zwBaseZ3 (Cs : CNF ℕ) : ℕ :=
  let lits := zwFlatLits Cs
  zwBaseNeg Cs + (zwNegOccs lits).length

/-- Starting vertex index for `diag(1,2)` parity chains. -/
@[expose]
def zwBaseDiag (Cs : CNF ℕ) : ℕ :=
  let lits := zwFlatLits Cs
  zwBaseZ3 Cs + 8 * (zwNonFirstOccs lits).length

/-- Total number of `diag(1,2)` parity chains in `zwCoreGraph`. -/
@[expose]
def zwNumZ2 (lits : List (Literal ℕ)) : ℕ :=
  (zwOneOccs lits).length + 2 * (zwNonFirstOccs lits).length + (zwTwoPlusOccs lits).length

/-- Starting vertex index for the final `Z_1`-merge tree. -/
@[expose]
def zwBaseMerge (Cs : CNF ℕ) : ℕ :=
  let lits := zwFlatLits Cs
  let L := lits.length
  zwBaseDiag Cs + 6 * (L + 1) * zwNumZ2 lits

/-- Vertex count before adding the closing parity-fixing vertices. -/
@[expose]
def zwVpre (Cs : CNF ℕ) : ℕ :=
  let L := (zwFlatLits Cs).length
  zwBaseMerge Cs + 4 * (L - 1)

/-- Vertex index `r` inside the `k`-th `Z_3` gadget. -/
@[expose]
def zwZ3V (Cs : CNF ℕ) (k r : ℕ) : ℕ :=
  zwBaseZ3 Cs + 8 * k + r

/-- Vertex index `r` at stage `s` of the `d`-th `diag(1,2)` gadget. -/
@[expose]
def zwDiagV (Cs : CNF ℕ) (d s r : ℕ) : ℕ :=
  let L := (zwFlatLits Cs).length
  zwBaseDiag Cs + 6 * (L + 1) * d + 6 * s + r

/-- Vertex index `r` at step `j` of the `Z_1`-merge chain. -/
@[expose]
def zwMergeV (Cs : CNF ℕ) (j r : ℕ) : ℕ :=
  zwBaseMerge Cs + 4 * j + r

/-- Variable-side endpoint vertex for literal occurrence `e`. -/
@[expose]
def zwVarPort (Cs : CNF ℕ) (e : ℕ) : ℕ :=
  let lits := zwFlatLits Cs
  if (zwPrevOccs lits e).isEmpty then
    if (zwNextOccs lits e).isEmpty then
      zwDiagV Cs (zwFilterIdx (zwOneOccs lits) e) 0 0
    else
      zwZ3V Cs (zwFilterIdx (zwNonFirstOccs lits) ((zwNextOccs lits e).getD 0 0)) 0
  else
    zwZ3V Cs (zwFilterIdx (zwNonFirstOccs lits) e) 2

/-- All `K = L` `Z_1`-spider port vertices (`nOne + nMulti + c`). -/
@[expose]
def zwZ1Ports (Cs : CNF ℕ) : List ℕ :=
  let lits := zwFlatLits Cs
  let L := lits.length
  let oneOccs := zwOneOccs lits
  let nonFirst := zwNonFirstOccs lits
  let lastMulti := zwLastMultiOccs lits
  ((List.range oneOccs.length).map fun idx ↦ zwDiagV Cs idx L 1) ++
    ((List.range lastMulti.length).map fun idx ↦
      zwZ3V Cs (zwFilterIdx nonFirst (lastMulti.getD idx 0)) 1) ++
    ((List.range nonFirst.length).map fun k ↦ zwZ3V Cs k 3)

/-- Output `Z_1` vertex feeding into the closing parity edge. -/
@[expose]
def zwFinalZVert (Cs : CNF ℕ) : ℕ :=
  let L := (zwFlatLits Cs).length
  if L ≤ 1 then (zwZ1Ports Cs).getD 0 0 else zwMergeV Cs (L - 2) 3

/-- Edge list of the permanent-free ZW-calculus core graph `zwCoreGraph Cs`. -/
@[expose]
def zwCoreEdges (Cs : CNF ℕ) : List (ℕ × ℕ) :=
  let lits := zwFlatLits Cs
  let L := lits.length
  let oneOccs := zwOneOccs lits
  let nonFirst := zwNonFirstOccs lits
  let twoPlus := zwTwoPlusOccs lits
  let negOccs := zwNegOccs lits
  let nOne := oneOccs.length
  let c := nonFirst.length
  let numZ2 := zwNumZ2 lits
  let z1s := zwZ1Ports Cs
  let eClause := (List.range L).map fun e ↦
    (zwClauseOf Cs e,
      if (lits.getD e (0, false)).2 then zwVarPort Cs e
      else zwBaseNeg Cs + zwFilterIdx negOccs e)
  let eNeg := (List.range negOccs.length).map fun idx ↦
    (zwBaseNeg Cs + idx, zwVarPort Cs (negOccs.getD idx 0))
  let eZ3 := (List.range c).flatMap fun k ↦
    [(zwZ3V Cs k 0, zwZ3V Cs k 5), (zwZ3V Cs k 1, zwZ3V Cs k 4),
     (zwZ3V Cs k 2, zwZ3V Cs k 7), (zwZ3V Cs k 3, zwZ3V Cs k 6),
     (zwZ3V Cs k 4, zwZ3V Cs k 6), (zwZ3V Cs k 4, zwZ3V Cs k 7),
     (zwZ3V Cs k 5, zwZ3V Cs k 6), (zwZ3V Cs k 5, zwZ3V Cs k 7)]
  let eDiag := (List.range numZ2).flatMap fun d ↦
    (List.range (L + 1)).flatMap fun s ↦
      [(zwDiagV Cs d s 0, zwDiagV Cs d s 2), (zwDiagV Cs d s 1, zwDiagV Cs d s 3),
       (zwDiagV Cs d s 2, zwDiagV Cs d s 3), (zwDiagV Cs d s 2, zwDiagV Cs d s 5),
       (zwDiagV Cs d s 3, zwDiagV Cs d s 4), (zwDiagV Cs d s 4, zwDiagV Cs d s 5)]
  let eDiagLink := (List.range numZ2).flatMap fun d ↦
    (List.range L).map fun s ↦ (zwDiagV Cs d s 1, zwDiagV Cs d (s + 1) 0)
  let eZ2Z3 := (List.range c).flatMap fun k ↦
    [(zwZ3V Cs k 2, zwDiagV Cs (nOne + 2 * k) 0 0),
     (zwZ3V Cs k 6, zwDiagV Cs (nOne + 2 * k) L 1),
     (zwZ3V Cs k 3, zwDiagV Cs (nOne + 2 * k + 1) 0 0),
     (zwZ3V Cs k 7, zwDiagV Cs (nOne + 2 * k + 1) L 1)]
  let eZ2Fus := (List.range twoPlus.length).flatMap fun f ↦
    let e := twoPlus.getD f 0
    let ePrev := (zwPrevOccs lits e).reverse.getD 0 0
    let dF := nOne + 2 * c + f
    [(zwZ3V Cs (zwFilterIdx nonFirst ePrev) 1, zwDiagV Cs dF 0 0),
     (zwZ3V Cs (zwFilterIdx nonFirst e) 0, zwDiagV Cs dF L 1)]
  let eMerge := (List.range (L - 1)).flatMap fun j ↦
    [(zwMergeV Cs j 0, zwMergeV Cs j 2), (zwMergeV Cs j 0, zwMergeV Cs j 3),
     (zwMergeV Cs j 2, zwMergeV Cs j 3), (zwMergeV Cs j 1, zwMergeV Cs j 2)]
  let eMergeConn := (List.range (L - 1)).flatMap fun j ↦
    [((if j = 0 then z1s.getD 0 0 else zwMergeV Cs (j - 1) 3), zwMergeV Cs j 0),
     (z1s.getD (j + 1) 0, zwMergeV Cs j 1)]
  let vpre := zwVpre Cs
  let vz := zwFinalZVert Cs
  let eClose := if vpre % 2 == 0 then [(vz, vpre), (vpre, vpre + 1)] else [(vz, vpre)]
  eClause ++ eNeg ++ eZ3 ++ eDiag ++ eDiagLink ++ eZ2Z3 ++ eZ2Fus ++ eMerge ++ eMergeConn ++ eClose

/-- Core ZW-calculus graph whose perfect-matching count encodes `#XSAT(Cs)`. -/
@[expose]
def zwCoreGraph (Cs : CNF ℕ) : Graph :=
  let vpre := zwVpre Cs
  let vtot := vpre + (if vpre % 2 == 0 then 2 else 1)
  ⟨List.range vtot, zwCoreEdges Cs⟩

/-- Polynomial-time ZW-calculus graph reduction from `#XSAT` (`SharpDeclaredXSAT`) to
`#PERFECT-MATCHINGS` (`PerfMatch`, `Theorem 8`, `qpl_paper.tex:769–811`). -/
@[expose]
def xsatToPerfMatchGraph (φ : DeclaredCNF) : Graph :=
  if !φ.wellFormed || (φ.formula.any List.isEmpty) then ⟨[0], []⟩
  else if φ.formula.isEmpty then ⟨[], []⟩
  else zwCoreGraph φ.formula

/-- Polynomial-time recovery map for `xsatToPerfMatchGraph` (`Theorem 8`). -/
@[expose]
def xsatToPerfMatchPost (p : DeclaredCNF × ℕ) : ℕ :=
  let φ := p.1
  let val := p.2
  if !φ.wellFormed || (φ.formula.any List.isEmpty) then 0
  else if φ.formula.isEmpty then 2 ^ φ.numVars * val
  else
    let lits := zwFlatLits φ.formula
    let L := lits.length
    let nAct := (zwOneOccs lits).length + (zwLastMultiOccs lits).length
    let unused := φ.numVars - nAct
    let M := 2 ^ (L + 1) + 1
    let vpre := zwVpre φ.formula
    let coeff := if vpre % 2 == 0 then M - 2 ^ (nAct + 1) else 2 ^ (nAct + 1)
    2 ^ unused * ((coeff * val) % M)

lemma zwFlatLits_def (Cs : CNF ℕ) :
    zwFlatLits Cs = (List.range Cs.length).flatMap fun j ↦ Cs.getD j [] := rfl

lemma zwNegOccs_def (lits : List (Literal ℕ)) :
    zwNegOccs lits = (List.range lits.length).filter fun e ↦ !(lits.getD e (0, false)).2 := rfl

lemma zwBaseNeg_def (Cs : CNF ℕ) : zwBaseNeg Cs = Cs.length := rfl

lemma zwBaseZ3_def (Cs : CNF ℕ) :
    zwBaseZ3 Cs = zwBaseNeg Cs + (zwNegOccs (zwFlatLits Cs)).length := rfl

lemma zwBaseDiag_def (Cs : CNF ℕ) :
    zwBaseDiag Cs = zwBaseZ3 Cs + 8 * (zwNonFirstOccs (zwFlatLits Cs)).length := rfl

lemma zwNumZ2_def (lits : List (Literal ℕ)) :
    zwNumZ2 lits =
      (zwOneOccs lits).length + 2 * (zwNonFirstOccs lits).length + (zwTwoPlusOccs lits).length :=
  rfl

lemma zwBaseMerge_def (Cs : CNF ℕ) :
    zwBaseMerge Cs =
      zwBaseDiag Cs + 6 * ((zwFlatLits Cs).length + 1) * zwNumZ2 (zwFlatLits Cs) := rfl

lemma zwVpre_def (Cs : CNF ℕ) :
    zwVpre Cs = zwBaseMerge Cs + 4 * ((zwFlatLits Cs).length - 1) := rfl

lemma zwZ3V_def (Cs : CNF ℕ) (k r : ℕ) : zwZ3V Cs k r = zwBaseZ3 Cs + 8 * k + r := rfl

lemma zwDiagV_def (Cs : CNF ℕ) (d s r : ℕ) :
    zwDiagV Cs d s r = zwBaseDiag Cs + 6 * ((zwFlatLits Cs).length + 1) * d + 6 * s + r := rfl

lemma zwMergeV_def (Cs : CNF ℕ) (j r : ℕ) :
    zwMergeV Cs j r = zwBaseMerge Cs + 4 * j + r := rfl

lemma zwVarPort_def (Cs : CNF ℕ) (e : ℕ) :
    zwVarPort Cs e =
      let lits := zwFlatLits Cs
      if (zwPrevOccs lits e).isEmpty then
        if (zwNextOccs lits e).isEmpty then
          zwDiagV Cs (zwFilterIdx (zwOneOccs lits) e) 0 0
        else
          zwZ3V Cs (zwFilterIdx (zwNonFirstOccs lits) ((zwNextOccs lits e).getD 0 0)) 0
      else
        zwZ3V Cs (zwFilterIdx (zwNonFirstOccs lits) e) 2 := rfl

lemma zwFinalZVert_def (Cs : CNF ℕ) :
    zwFinalZVert Cs =
      if (zwFlatLits Cs).length ≤ 1 then (zwZ1Ports Cs).getD 0 0
      else zwMergeV Cs ((zwFlatLits Cs).length - 2) 3 := rfl

lemma zwCoreEdges_def (Cs : CNF ℕ) :
    zwCoreEdges Cs =
      let lits := zwFlatLits Cs
      let L := lits.length
      let oneOccs := zwOneOccs lits
      let nonFirst := zwNonFirstOccs lits
      let twoPlus := zwTwoPlusOccs lits
      let negOccs := zwNegOccs lits
      let nOne := oneOccs.length
      let c := nonFirst.length
      let numZ2 := zwNumZ2 lits
      let z1s := zwZ1Ports Cs
      let eClause := (List.range L).map fun e ↦
        (zwClauseOf Cs e,
          if (lits.getD e (0, false)).2 then zwVarPort Cs e
          else zwBaseNeg Cs + zwFilterIdx negOccs e)
      let eNeg := (List.range negOccs.length).map fun idx ↦
        (zwBaseNeg Cs + idx, zwVarPort Cs (negOccs.getD idx 0))
      let eZ3 := (List.range c).flatMap fun k ↦
        [(zwZ3V Cs k 0, zwZ3V Cs k 5), (zwZ3V Cs k 1, zwZ3V Cs k 4),
         (zwZ3V Cs k 2, zwZ3V Cs k 7), (zwZ3V Cs k 3, zwZ3V Cs k 6),
         (zwZ3V Cs k 4, zwZ3V Cs k 6), (zwZ3V Cs k 4, zwZ3V Cs k 7),
         (zwZ3V Cs k 5, zwZ3V Cs k 6), (zwZ3V Cs k 5, zwZ3V Cs k 7)]
      let eDiag := (List.range numZ2).flatMap fun d ↦
        (List.range (L + 1)).flatMap fun s ↦
          [(zwDiagV Cs d s 0, zwDiagV Cs d s 2), (zwDiagV Cs d s 1, zwDiagV Cs d s 3),
           (zwDiagV Cs d s 2, zwDiagV Cs d s 3), (zwDiagV Cs d s 2, zwDiagV Cs d s 5),
           (zwDiagV Cs d s 3, zwDiagV Cs d s 4), (zwDiagV Cs d s 4, zwDiagV Cs d s 5)]
      let eDiagLink := (List.range numZ2).flatMap fun d ↦
        (List.range L).map fun s ↦ (zwDiagV Cs d s 1, zwDiagV Cs d (s + 1) 0)
      let eZ2Z3 := (List.range c).flatMap fun k ↦
        [(zwZ3V Cs k 2, zwDiagV Cs (nOne + 2 * k) 0 0),
         (zwZ3V Cs k 6, zwDiagV Cs (nOne + 2 * k) L 1),
         (zwZ3V Cs k 3, zwDiagV Cs (nOne + 2 * k + 1) 0 0),
         (zwZ3V Cs k 7, zwDiagV Cs (nOne + 2 * k + 1) L 1)]
      let eZ2Fus := (List.range twoPlus.length).flatMap fun f ↦
        let e := twoPlus.getD f 0
        let ePrev := (zwPrevOccs lits e).reverse.getD 0 0
        let dF := nOne + 2 * c + f
        [(zwZ3V Cs (zwFilterIdx nonFirst ePrev) 1, zwDiagV Cs dF 0 0),
         (zwZ3V Cs (zwFilterIdx nonFirst e) 0, zwDiagV Cs dF L 1)]
      let eMerge := (List.range (L - 1)).flatMap fun j ↦
        [(zwMergeV Cs j 0, zwMergeV Cs j 2), (zwMergeV Cs j 0, zwMergeV Cs j 3),
         (zwMergeV Cs j 2, zwMergeV Cs j 3), (zwMergeV Cs j 1, zwMergeV Cs j 2)]
      let eMergeConn := (List.range (L - 1)).flatMap fun j ↦
        [((if j = 0 then z1s.getD 0 0 else zwMergeV Cs (j - 1) 3), zwMergeV Cs j 0),
         (z1s.getD (j + 1) 0, zwMergeV Cs j 1)]
      let vpre := zwVpre Cs
      let vz := zwFinalZVert Cs
      let eClose := if vpre % 2 == 0 then [(vz, vpre), (vpre, vpre + 1)] else [(vz, vpre)]
      eClause ++ eNeg ++ eZ3 ++ eDiag ++ eDiagLink ++
        eZ2Z3 ++ eZ2Fus ++ eMerge ++ eMergeConn ++ eClose := rfl

lemma zwCoreGraph_def (Cs : CNF ℕ) :
    zwCoreGraph Cs =
      let vpre := zwVpre Cs
      let vtot := vpre + (if vpre % 2 == 0 then 2 else 1)
      ⟨List.range vtot, zwCoreEdges Cs⟩ := rfl

lemma xsatToPerfMatchGraph_def (φ : DeclaredCNF) :
    xsatToPerfMatchGraph φ =
      if !φ.wellFormed || (φ.formula.any List.isEmpty) then ⟨[0], []⟩
      else if φ.formula.isEmpty then ⟨[], []⟩
      else zwCoreGraph φ.formula := rfl

lemma xsatToPerfMatchPost_def (p : DeclaredCNF × ℕ) :
    xsatToPerfMatchPost p =
      let φ := p.1
      let val := p.2
      if !φ.wellFormed || (φ.formula.any List.isEmpty) then 0
      else if φ.formula.isEmpty then 2 ^ φ.numVars * val
      else
        let lits := zwFlatLits φ.formula
        let L := lits.length
        let nAct := (zwOneOccs lits).length + (zwLastMultiOccs lits).length
        let unused := φ.numVars - nAct
        let M := 2 ^ (L + 1) + 1
        let vpre := zwVpre φ.formula
        let coeff := if vpre % 2 == 0 then M - 2 ^ (nAct + 1) else 2 ^ (nAct + 1)
        2 ^ unused * ((coeff * val) % M) := rfl

/-! ### 3. Structural Validity, Edge Uniqueness, and Polynomial-Time Computability -/

lemma zwLitPrefixLen_zero (Cs : CNF ℕ) : zwLitPrefixLen Cs 0 = 0 := by
  simp [zwLitPrefixLen]

lemma zwLitPrefixLen_succ (Cs : CNF ℕ) (j : ℕ) :
    zwLitPrefixLen Cs (j + 1) = zwLitPrefixLen Cs j + (Cs.getD j []).length := by
  simp [zwLitPrefixLen, List.range_succ]

lemma zwLitPrefixLen_mono (Cs : CNF ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    zwLitPrefixLen Cs j₁ ≤ zwLitPrefixLen Cs j₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [zwLitPrefixLen_succ]
    exact ih.trans (Nat.le_add_right _ _)

lemma zwLitPrefixLen_length (Cs : CNF ℕ) :
    zwLitPrefixLen Cs Cs.length = (zwFlatLits Cs).length := rfl

lemma zwFlatLits_getElem (Cs : CNF ℕ) {j i : ℕ} (hj : j < Cs.length)
    (hi : i < Cs[j].length) :
    ∃ he : zwLitPrefixLen Cs j + i < (zwFlatLits Cs).length,
      (zwFlatLits Cs)[zwLitPrefixLen Cs j + i]'he = Cs[j][i] := by
  have he_lt : zwLitPrefixLen Cs j + i < (zwFlatLits Cs).length := by
    have hsucc : zwLitPrefixLen Cs (j + 1) ≤ zwLitPrefixLen Cs Cs.length :=
      zwLitPrefixLen_mono Cs hj
    rw [zwLitPrefixLen_succ, List.getD_eq_getElem _ _ hj] at hsucc
    rw [← zwLitPrefixLen_length]
    omega
  refine ⟨he_lt, ?_⟩
  have hr : List.range Cs.length =
      List.range j ++ j :: (List.range (Cs.length - j - 1)).map (fun x ↦ j + 1 + x) := by
    have h1 : List.range (j + (Cs.length - j)) =
        List.range j ++ (List.range (Cs.length - j)).map (j + ·) := List.range_add
    rw [show j + (Cs.length - j) = Cs.length by omega] at h1
    have h2 : Cs.length - j = 1 + (Cs.length - j - 1) := by omega
    rw [h2, List.range_add] at h1
    simpa [List.range_one, List.map_map, Function.comp_def, Nat.add_assoc] using h1
  have hflat : zwFlatLits Cs =
      ((List.range j).flatMap fun j' ↦ Cs.getD j' []) ++
        (Cs[j] ++ ((List.range (Cs.length - j - 1)).map (fun x ↦ j + 1 + x) |>.flatMap
          fun j' ↦ Cs.getD j' [])) := by
    unfold zwFlatLits
    nth_rw 1 [hr]
    rw [List.flatMap_append, List.flatMap_cons, List.getD_eq_getElem _ _ hj]
  have hpref_len : ((List.range j).flatMap fun j' ↦ Cs.getD j' []).length = zwLitPrefixLen Cs j :=
    rfl
  have hget := congrArg (fun l : List (Literal ℕ) ↦ l[zwLitPrefixLen Cs j + i]?) hflat
  rw [List.getElem?_eq_getElem he_lt, List.getElem?_append_right (by omega), hpref_len,
    Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at hget
  exact Option.some.inj hget

lemma zwClauseOf_lt (Cs : CNF ℕ) {e : ℕ} (he : e < (zwFlatLits Cs).length) :
    zwClauseOf Cs e < Cs.length := by
  unfold zwClauseOf
  have hne : Cs.length ≠ 0 := by
    intro h0
    simp [zwFlatLits, h0] at he
  have hlast : Cs.length - 1 ∈ List.range Cs.length := List.mem_range.mpr (by omega)
  have hnot : decide (zwLitPrefixLen Cs (Cs.length - 1 + 1) ≤ e) = false := by
    rw [decide_eq_false_iff_not, show Cs.length - 1 + 1 = Cs.length by omega, zwLitPrefixLen_length]
    omega
  have hlt : ((List.range Cs.length).filter fun j ↦
      decide (zwLitPrefixLen Cs (j + 1) ≤ e)).length < (List.range Cs.length).length := by
    have hle := List.length_filter_le (fun j ↦ decide (zwLitPrefixLen Cs (j + 1) ≤ e))
      (List.range Cs.length)
    have hne_eq : ((List.range Cs.length).filter fun j ↦
        decide (zwLitPrefixLen Cs (j + 1) ≤ e)) ≠ List.range Cs.length := by
      intro hEq
      have hm : Cs.length - 1 ∈ (List.range Cs.length).filter fun j ↦
          decide (zwLitPrefixLen Cs (j + 1) ≤ e) := by
        rw [hEq]; exact hlast
      simp [hnot] at hm
    rcases Nat.eq_or_lt_of_le hle with hEqLen | hltLen
    · exfalso; apply hne_eq
      exact List.Sublist.eq_of_length (List.filter_sublist) hEqLen
    · exact hltLen
  simpa using hlt

lemma zwClauseOf_spec {Cs : CNF ℕ} (hne : ∀ c ∈ Cs, c ≠ []) {e : ℕ}
    (he : e < (zwFlatLits Cs).length) :
    zwLitPrefixLen Cs (zwClauseOf Cs e) ≤ e ∧
      e < zwLitPrefixLen Cs (zwClauseOf Cs e + 1) := by
  have hstrict : ∀ j < Cs.length, zwLitPrefixLen Cs j < zwLitPrefixLen Cs (j + 1) := by
    intro j hj
    rw [zwLitPrefixLen_succ, List.getD_eq_getElem _ _ hj]
    have hpos : 0 < Cs[j].length := List.length_pos_of_ne_nil (hne _ (List.getElem_mem hj))
    omega
  have hex : ∃ j < Cs.length, zwLitPrefixLen Cs j ≤ e ∧ e < zwLitPrefixLen Cs (j + 1) := by
    have hs : ∀ m ≤ Cs.length, e < zwLitPrefixLen Cs m →
        ∃ j < m, zwLitPrefixLen Cs j ≤ e ∧ e < zwLitPrefixLen Cs (j + 1) := by
      intro m
      induction m with
      | zero => intro _ h0; simp [zwLitPrefixLen] at h0
      | succ m ih =>
        intro hm hlt
        by_cases hm_le : zwLitPrefixLen Cs m ≤ e
        · exact ⟨m, Nat.lt_succ_self m, hm_le, hlt⟩
        · obtain ⟨j, hj, h1, h2⟩ := ih (Nat.le_of_succ_le hm) (by omega)
          exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    exact hs Cs.length le_rfl (by rwa [zwLitPrefixLen_length])
  obtain ⟨j₀, hj₀, hle0, hlt0⟩ := hex
  have hlen_eq : zwClauseOf Cs e = j₀ := by
    unfold zwClauseOf
    have hperm : ((List.range Cs.length).filter fun j ↦
        decide (zwLitPrefixLen Cs (j + 1) ≤ e)).Perm (List.range j₀) := by
      refine List.perm_of_nodup_nodup_toFinset_eq
        ((List.nodup_range).filter _) List.nodup_range ?_
      ext j
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hjle⟩
        by_contra hnot
        have hle_j0 : j₀ + 1 ≤ j + 1 := by omega
        have := zwLitPrefixLen_mono Cs hle_j0
        omega
      · intro hj
        exact ⟨hj.trans hj₀, (zwLitPrefixLen_mono Cs hj).trans hle0⟩
    simpa using hperm.length_eq
  rw [hlen_eq]
  exact ⟨hle0, hlt0⟩

lemma zw_pairwise_filter_range (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter p

lemma zwFilterIdx_lt_raw {S : List ℕ} {e : ℕ} (he : e ∈ S) :
    zwFilterIdx S e < S.length := by
  induction S with
  | nil => cases he
  | cons a tl ih =>
    rcases List.mem_cons.mp he with rfl | hetl
    · have hle : (tl.filter fun e' ↦ decide (e' < e)).length ≤ tl.length :=
        List.length_filter_le _ _
      simp only [zwFilterIdx, List.filter_cons, lt_self_iff_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      omega
    · have h1 := ih hetl
      simp only [zwFilterIdx, List.filter_cons, List.length_cons] at h1 ⊢
      split_ifs
      · simp only [List.length_cons]; omega
      · exact Nat.lt_succ_of_lt h1

lemma zw_sorted_filter_lt_getElem {S : List ℕ} (hS : S.Pairwise (· < ·)) {e : ℕ} (he : e ∈ S) :
    zwFilterIdx S e < S.length ∧ S[zwFilterIdx S e]'(zwFilterIdx_lt_raw he) = e := by
  refine ⟨zwFilterIdx_lt_raw he, ?_⟩
  induction S with
  | nil => cases he
  | cons a tl ih =>
    rw [List.pairwise_cons] at hS
    rcases List.mem_cons.mp he with hEq | hetl
    · subst hEq
      have hfilt : (e :: tl).filter (fun e' ↦ decide (e' < e)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxtl
        · simp
        · exact by simp [Nat.not_lt_of_gt (hS.1 x hxtl)]
      have hidx0 : zwFilterIdx (e :: tl) e = 0 := by simp [zwFilterIdx, hfilt]
      simp [hidx0]
    · have halt : a < e := hS.1 e hetl
      have hidx : zwFilterIdx (a :: tl) e = zwFilterIdx tl e + 1 := by
        simp [zwFilterIdx, halt, Nat.add_comm]
      have hget_tl := ih hS.2 hetl
      simp only [hidx]
      exact hget_tl

lemma zwFilterIdx_lt {S : List ℕ} (_hS : S.Pairwise (· < ·)) {e : ℕ} (he : e ∈ S) :
    zwFilterIdx S e < S.length :=
  zwFilterIdx_lt_raw he

lemma zwFilterIdx_injOn {S : List ℕ} (hS : S.Pairwise (· < ·)) :
    Set.InjOn (zwFilterIdx S) {e | e ∈ S} := by
  intro e₁ he₁ e₂ he₂ heq
  have h1 := (zw_sorted_filter_lt_getElem hS he₁).2
  have h2 := (zw_sorted_filter_lt_getElem hS he₂).2
  calc e₁ = S[zwFilterIdx S e₁]'(zwFilterIdx_lt_raw he₁) := h1.symm
    _ = S[zwFilterIdx S e₂]'(zwFilterIdx_lt_raw he₂) := by congr 1
    _ = e₂ := h2

lemma zw_length_filter_compl {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x ↦ !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a <;> simp [hp] <;> omega

lemma zw_nOne_add_nMulti_add_c_eq (lits : List (Literal ℕ)) :
    (zwOneOccs lits).length + (zwLastMultiOccs lits).length =
      (lits.map Prod.fst).toFinset.card ∧
    (zwOneOccs lits).length + (zwLastMultiOccs lits).length +
      (zwNonFirstOccs lits).length = lits.length := by
  let L := lits.length
  let firstOccs : List ℕ := (List.range L).filter fun e ↦ (zwPrevOccs lits e).isEmpty
  let lastOccs : List ℕ := (List.range L).filter fun e ↦ (zwNextOccs lits e).isEmpty
  have hfirst_add : firstOccs.length + (zwNonFirstOccs lits).length = L := by
    simpa [firstOccs, zwNonFirstOccs] using
      zw_length_filter_compl (List.range L) (fun e ↦ (zwPrevOccs lits e).isEmpty)
  have hlast_split : (zwOneOccs lits).length + (zwLastMultiOccs lits).length = lastOccs.length := by
    have heq1 : zwOneOccs lits = lastOccs.filter fun e ↦ (zwPrevOccs lits e).isEmpty := by
      rw [List.filter_filter]
      refine List.filter_congr fun e _ ↦ ?_
      simp [Bool.and_comm]
    have heq2 : zwLastMultiOccs lits =
        lastOccs.filter fun e ↦ !(zwPrevOccs lits e).isEmpty := by
      rw [List.filter_filter]
      refine List.filter_congr fun e _ ↦ ?_
      simp [Bool.and_comm]
    rw [heq1, heq2]
    exact zw_length_filter_compl lastOccs (fun e ↦ (zwPrevOccs lits e).isEmpty)
  have hvars_eq : (lits.map Prod.fst).toFinset =
      ((List.range L).map fun e ↦ (lits.getD e (0, false)).1).toFinset := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨⟨w, b⟩, hw_mem, rfl⟩
      obtain ⟨e, he, hget⟩ := List.getElem_of_mem hw_mem
      exact ⟨e, he, by rw [List.getD_eq_getElem _ _ he, hget]⟩
    · rintro ⟨e, he, rfl⟩
      refine ⟨lits[e]'he, List.getElem_mem he, ?_⟩
      rw [List.getD_eq_getElem _ _ he]
  have hfirst_nd : (firstOccs.map fun e ↦ (lits.getD e (0, false)).1).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_range.filter _)]
    intro e₁ he₁ e₂ he₂ heqv
    simp only [List.mem_filter, List.mem_range] at he₁ he₂
    simp only [List.getD_eq_getElem?_getD] at heqv
    rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
    · exfalso
      have hmem : e₁ ∈ zwPrevOccs lits e₂ := by
        simp [zwPrevOccs, List.mem_filter, List.mem_range, hlt, heqv]
      have hemp := List.isEmpty_iff.mp he₂.2
      rw [hemp] at hmem; cases hmem
    · rfl
    · exfalso
      have hmem : e₂ ∈ zwPrevOccs lits e₁ := by
        simp [zwPrevOccs, List.mem_filter, List.mem_range, hgt, heqv.symm]
      have hemp := List.isEmpty_iff.mp he₁.2
      rw [hemp] at hmem; cases hmem
  have hlast_nd : (lastOccs.map fun e ↦ (lits.getD e (0, false)).1).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_range.filter _)]
    intro e₁ he₁ e₂ he₂ heqv
    simp only [List.mem_filter, List.mem_range] at he₁ he₂
    simp only [List.getD_eq_getElem?_getD] at heqv
    rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
    · exfalso
      have he₂L : e₂ < lits.length := he₂.1
      have hmem : e₂ ∈ zwNextOccs lits e₁ := by
        simp [zwNextOccs, List.mem_filter, List.mem_range, he₂L, hlt, heqv]
      have hemp := List.isEmpty_iff.mp he₁.2
      rw [hemp] at hmem; cases hmem
    · rfl
    · exfalso
      have he₁L : e₁ < lits.length := he₁.1
      have hmem : e₁ ∈ zwNextOccs lits e₂ := by
        simp [zwNextOccs, List.mem_filter, List.mem_range, he₁L, hgt, heqv.symm]
      have hemp := List.isEmpty_iff.mp he₂.2
      rw [hemp] at hmem; cases hmem
  have hfirst_set : (firstOccs.map fun e ↦ (lits.getD e (0, false)).1).toFinset =
      (lits.map Prod.fst).toFinset := by
    rw [hvars_eq]
    ext v
    simp only [List.mem_toFinset, List.mem_map, List.mem_range, firstOccs, List.mem_filter]
    constructor
    · rintro ⟨e, ⟨heL, _⟩, rfl⟩
      exact ⟨e, heL, rfl⟩
    · rintro ⟨e, heL, rfl⟩
      let S : Finset ℕ :=
        (Finset.range L).filter fun e' ↦ (lits.getD e' (0, false)).1 = (lits.getD e (0, false)).1
      have hSne : S.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr heL, rfl⟩⟩
      let m := S.min' hSne
      have hmS : m ∈ S := Finset.min'_mem S hSne
      rw [Finset.mem_filter, Finset.mem_range] at hmS
      refine ⟨m, ⟨hmS.1, ?_⟩, hmS.2⟩
      rw [List.isEmpty_iff]
      unfold zwPrevOccs
      rw [List.filter_eq_nil_iff]
      intro e' he' hdec
      rw [List.mem_range] at he'
      simp only [decide_eq_true_eq, List.getD_eq_getElem?_getD] at hdec
      have he'S : e' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (he'.trans hmS.1),
        by simpa [List.getD_eq_getElem?_getD] using hdec.trans hmS.2⟩
      have hle := Finset.min'_le S e' he'S
      omega
  have hlast_set : (lastOccs.map fun e ↦ (lits.getD e (0, false)).1).toFinset =
      (lits.map Prod.fst).toFinset := by
    rw [hvars_eq]
    ext v
    simp only [List.mem_toFinset, List.mem_map, List.mem_range, lastOccs, List.mem_filter]
    constructor
    · rintro ⟨e, ⟨heL, _⟩, rfl⟩
      exact ⟨e, heL, rfl⟩
    · rintro ⟨e, heL, rfl⟩
      let S : Finset ℕ :=
        (Finset.range L).filter fun e' ↦ (lits.getD e' (0, false)).1 = (lits.getD e (0, false)).1
      have hSne : S.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr heL, rfl⟩⟩
      let M := S.max' hSne
      have hMS : M ∈ S := Finset.max'_mem S hSne
      rw [Finset.mem_filter, Finset.mem_range] at hMS
      refine ⟨M, ⟨hMS.1, ?_⟩, hMS.2⟩
      rw [List.isEmpty_iff]
      unfold zwNextOccs
      rw [List.filter_eq_nil_iff]
      intro e' he' hdec
      rw [List.mem_range] at he'
      simp only [decide_eq_true_eq, List.getD_eq_getElem?_getD] at hdec
      have he'S : e' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he',
        by simpa [List.getD_eq_getElem?_getD] using hdec.2.trans hMS.2⟩
      have hle := Finset.le_max' S e' he'S
      omega
  have hfirst_card : firstOccs.length = (lits.map Prod.fst).toFinset.card := by
    rw [← hfirst_set, List.toFinset_card_of_nodup hfirst_nd, List.length_map]
  have hlast_card : lastOccs.length = (lits.map Prod.fst).toFinset.card := by
    rw [← hlast_set, List.toFinset_card_of_nodup hlast_nd, List.length_map]
  refine ⟨by rw [hlast_split, hlast_card],
    by rw [hlast_split, hlast_card, ← hfirst_card, hfirst_add]⟩

lemma zwZ1Ports_length (Cs : CNF ℕ) :
    (zwZ1Ports Cs).length = (zwFlatLits Cs).length := by
  simp only [zwZ1Ports, List.length_append, List.length_map, List.length_range]
  exact (zw_nOne_add_nMulti_add_c_eq (zwFlatLits Cs)).2

lemma mem_zwPrevOccs {lits : List (Literal ℕ)} {e e' : ℕ} :
    e' ∈ zwPrevOccs lits e ↔
      e' < e ∧ (lits.getD e' (0, false)).1 = (lits.getD e (0, false)).1 := by
  simp [zwPrevOccs, List.mem_filter, List.mem_range, List.getD_eq_getElem?_getD]

lemma mem_zwNextOccs {lits : List (Literal ℕ)} {e e' : ℕ} :
    e' ∈ zwNextOccs lits e ↔
      e' < lits.length ∧ e < e' ∧ (lits.getD e' (0, false)).1 = (lits.getD e (0, false)).1 := by
  simp [zwNextOccs, List.mem_filter, List.mem_range, List.getD_eq_getElem?_getD]

lemma mem_zwOneOccs {lits : List (Literal ℕ)} {e : ℕ} :
    e ∈ zwOneOccs lits ↔
      e < lits.length ∧
        (zwPrevOccs lits e).isEmpty = true ∧ (zwNextOccs lits e).isEmpty = true := by
  simp [zwOneOccs, List.mem_filter, List.mem_range]

lemma mem_zwNonFirstOccs {lits : List (Literal ℕ)} {e : ℕ} :
    e ∈ zwNonFirstOccs lits ↔ e < lits.length ∧ (zwPrevOccs lits e).isEmpty = false := by
  simp [zwNonFirstOccs, List.mem_filter, List.mem_range]

lemma mem_zwTwoPlusOccs {lits : List (Literal ℕ)} {e : ℕ} :
    e ∈ zwTwoPlusOccs lits ↔ e < lits.length ∧ 2 ≤ (zwPrevOccs lits e).length := by
  simp [zwTwoPlusOccs, List.mem_filter, List.mem_range]

lemma mem_zwLastMultiOccs {lits : List (Literal ℕ)} {e : ℕ} :
    e ∈ zwLastMultiOccs lits ↔
      e < lits.length ∧
        (zwPrevOccs lits e).isEmpty = false ∧ (zwNextOccs lits e).isEmpty = true := by
  simp [zwLastMultiOccs, List.mem_filter, List.mem_range]

lemma mem_zwNegOccs {lits : List (Literal ℕ)} {e : ℕ} :
    e ∈ zwNegOccs lits ↔ e < lits.length ∧ (lits.getD e (0, false)).2 = false := by
  simp [zwNegOccs, List.mem_filter, List.mem_range, List.getD_eq_getElem?_getD]

lemma zwSuccOcc_spec {lits : List (Literal ℕ)} {e : ℕ} (he : e < lits.length)
    (hne : (zwNextOccs lits e).isEmpty = false) :
    let e₁ := (zwNextOccs lits e).getD 0 0
    e₁ ∈ zwNextOccs lits e ∧
      e₁ ∈ zwNonFirstOccs lits ∧
      (zwPrevOccs lits e₁).reverse.getD 0 0 = e ∧
      ((zwPrevOccs lits e).isEmpty = true → zwPrevOccs lits e₁ = [e]) ∧
      ((zwPrevOccs lits e).isEmpty = false → e₁ ∈ zwTwoPlusOccs lits) := by
  have hlen_pos : 0 < (zwNextOccs lits e).length :=
    List.length_pos_of_ne_nil (by simpa [List.isEmpty_iff] using hne)
  let e₁ := (zwNextOccs lits e).getD 0 0
  have he₁_eq : e₁ = (zwNextOccs lits e)[0]'hlen_pos := List.getD_eq_getElem _ _ hlen_pos
  have he₁_mem : e₁ ∈ zwNextOccs lits e := he₁_eq ▸ List.getElem_mem hlen_pos
  obtain ⟨he₁_lt, he_lt_e₁, hvar⟩ := mem_zwNextOccs.mp he₁_mem
  have hmin : ∀ e' ∈ zwNextOccs lits e, e₁ ≤ e' := by
    intro e' he'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · exact le_of_eq he₁_eq
    · exact le_of_lt (he₁_eq ▸ (zw_pairwise_filter_range lits.length _).rel_get_of_lt hi_pos)
  have hgap : ∀ e', e < e' → e' < e₁ →
      (lits.getD e' (0, false)).1 ≠ (lits.getD e (0, false)).1 := by
    intro e' h1 h2 heqv
    have he'_mem : e' ∈ zwNextOccs lits e := mem_zwNextOccs.mpr ⟨h2.trans he₁_lt, h1, heqv⟩
    have := hmin e' he'_mem
    omega
  have he_in_prev : e ∈ zwPrevOccs lits e₁ :=
    mem_zwPrevOccs.mpr ⟨he_lt_e₁, hvar.symm⟩
  have hprev_ne : (zwPrevOccs lits e₁).isEmpty = false := by
    cases h : (zwPrevOccs lits e₁).isEmpty
    · rfl
    · exfalso; exact List.ne_nil_of_mem he_in_prev (List.isEmpty_iff.mp h)
  have he₁_nf : e₁ ∈ zwNonFirstOccs lits := mem_zwNonFirstOccs.mpr ⟨he₁_lt, hprev_ne⟩
  have hprev_sub : ∀ e' ∈ zwPrevOccs lits e₁, e' ≤ e := by
    intro e' he'
    obtain ⟨h1, h2⟩ := mem_zwPrevOccs.mp he'
    by_contra hnot
    exact hgap e' (by omega) h1 (h2.trans hvar)
  have hprev_rev : (zwPrevOccs lits e₁).reverse.getD 0 0 = e := by
    have hpe₁_ne : zwPrevOccs lits e₁ ≠ [] := List.ne_nil_of_mem he_in_prev
    have hplen : 0 < (zwPrevOccs lits e₁).length := List.length_pos_of_ne_nil hpe₁_ne
    have hlast_le : (zwPrevOccs lits e₁).getLast hpe₁_ne ≤ e :=
      hprev_sub _ (List.getLast_mem _)
    have he_le_last : e ≤ (zwPrevOccs lits e₁).getLast hpe₁_ne := by
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem he_in_prev
      rw [List.getLast_eq_getElem]
      rcases Nat.eq_or_lt_of_le (Nat.le_pred_of_lt hj) with hEq | hlt
      · subst hEq; exact le_of_eq hj_eq.symm
      · rw [← hj_eq]
        exact le_of_lt ((zw_pairwise_filter_range e₁ _).rel_get_of_lt (Fin.mk_lt_mk.mpr hlt))
    have heq_e : (zwPrevOccs lits e₁).getLast hpe₁_ne = e :=
      le_antisymm hlast_le he_le_last
    rw [List.getD_eq_getElem _ _ (by simpa using hplen), List.getElem_reverse]
    simpa [List.getLast_eq_getElem] using heq_e
  refine ⟨he₁_mem, he₁_nf, hprev_rev, ?_, ?_⟩
  · intro hemp
    have hmem_iff : ∀ e', e' ∈ zwPrevOccs lits e₁ ↔ e' = e := by
      intro e'
      constructor
      · intro he'
        have hle := hprev_sub e' he'
        rcases Nat.lt_or_eq_of_le hle with hlt | rfl
        · exfalso
          have h2 := (mem_zwPrevOccs.mp he').2
          have hmem0 : e' ∈ zwPrevOccs lits e := mem_zwPrevOccs.mpr ⟨hlt, h2.trans hvar⟩
          rw [List.isEmpty_iff.mp hemp] at hmem0; cases hmem0
        · rfl
      · rintro rfl; exact he_in_prev
    have hperm : (zwPrevOccs lits e₁).Perm [e] :=
      List.perm_of_nodup_nodup_toFinset_eq ((List.nodup_range).filter _) (List.nodup_singleton e)
        (by ext x; simp [hmem_iff])
    exact List.perm_singleton.mp hperm
  · intro hne_prev
    have hpe_ne : zwPrevOccs lits e ≠ [] := by simpa [List.isEmpty_iff] using hne_prev
    obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hpe_ne
    obtain ⟨he₀_lt, he₀_var⟩ := mem_zwPrevOccs.mp he₀
    have he₀_in : e₀ ∈ zwPrevOccs lits e₁ :=
      mem_zwPrevOccs.mpr ⟨he₀_lt.trans he_lt_e₁, he₀_var.trans hvar.symm⟩
    have hsub : ({e₀, e} : Finset ℕ) ⊆ (zwPrevOccs lits e₁).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [he₀_in, he_in_prev]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (by omega)] at hcard
    exact mem_zwTwoPlusOccs.mpr ⟨he₁_lt, hcard.trans (List.toFinset_card_le _)⟩

lemma zwPredOcc_spec {lits : List (Literal ℕ)} {e : ℕ} (he : e ∈ zwNonFirstOccs lits) :
    let e₀ := (zwPrevOccs lits e).reverse.getD 0 0
    e₀ ∈ zwPrevOccs lits e ∧
      (zwNextOccs lits e₀).isEmpty = false ∧
      (zwNextOccs lits e₀).getD 0 0 = e ∧
      (e ∈ zwTwoPlusOccs lits → e₀ ∈ zwNonFirstOccs lits) ∧
      (e ∉ zwTwoPlusOccs lits →
        zwPrevOccs lits e = [e₀] ∧ (zwPrevOccs lits e₀).isEmpty = true) := by
  obtain ⟨he_lt, hprev_ne⟩ := mem_zwNonFirstOccs.mp he
  have hpe_ne : zwPrevOccs lits e ≠ [] := by simpa [List.isEmpty_iff] using hprev_ne
  have hplen : 0 < (zwPrevOccs lits e).length := List.length_pos_of_ne_nil hpe_ne
  let e₀ := (zwPrevOccs lits e).reverse.getD 0 0
  have he₀_eq : e₀ = (zwPrevOccs lits e).getLast hpe_ne := by
    dsimp only [e₀]
    rw [List.getD_eq_getElem _ _ (by simpa using hplen), List.getElem_reverse,
      List.getLast_eq_getElem]
    simp
  have he₀_mem : e₀ ∈ zwPrevOccs lits e := he₀_eq ▸ List.getLast_mem hpe_ne
  obtain ⟨he₀_lt, hvar⟩ := mem_zwPrevOccs.mp he₀_mem
  have hmax : ∀ e' ∈ zwPrevOccs lits e, e' ≤ e₀ := by
    intro e' he'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he'
    rw [he₀_eq, List.getLast_eq_getElem]
    rcases Nat.eq_or_lt_of_le (Nat.le_pred_of_lt hj) with hEq | hlt
    · subst hEq; exact le_rfl
    · exact le_of_lt ((zw_pairwise_filter_range e _).rel_get_of_lt (Fin.mk_lt_mk.mpr hlt))
  have he_in_next : e ∈ zwNextOccs lits e₀ :=
    mem_zwNextOccs.mpr ⟨he_lt, he₀_lt, hvar.symm⟩
  have hnext_ne : (zwNextOccs lits e₀).isEmpty = false := by
    cases h : (zwNextOccs lits e₀).isEmpty
    · rfl
    · exfalso; exact List.ne_nil_of_mem he_in_next (List.isEmpty_iff.mp h)
  have hsucc_eq : (zwNextOccs lits e₀).getD 0 0 = e := by
    have hnlen : 0 < (zwNextOccs lits e₀).length :=
      List.length_pos_of_ne_nil (List.ne_nil_of_mem he_in_next)
    rw [List.getD_eq_getElem _ _ hnlen]
    have hmem0 : (zwNextOccs lits e₀)[0]'hnlen ∈ zwNextOccs lits e₀ := List.getElem_mem hnlen
    obtain ⟨h1, h2, h3⟩ := mem_zwNextOccs.mp hmem0
    have hle_e : (zwNextOccs lits e₀)[0]'hnlen ≤ e := by
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem he_in_next
      rw [← hj_eq]
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact le_rfl
      · exact le_of_lt
          ((zw_pairwise_filter_range lits.length _).rel_get_of_lt (Fin.mk_lt_mk.mpr hpos))
    rcases Nat.lt_or_eq_of_le hle_e with hlt | hEq
    · exfalso
      have hmem_prev : (zwNextOccs lits e₀)[0]'hnlen ∈ zwPrevOccs lits e :=
        mem_zwPrevOccs.mpr ⟨hlt, h3.trans hvar⟩
      have := hmax _ hmem_prev
      omega
    · exact hEq
  refine ⟨he₀_mem, hnext_ne, hsucc_eq, ?_, ?_⟩
  · intro h2p
    obtain ⟨_, h2le⟩ := mem_zwTwoPlusOccs.mp h2p
    have he₀_0_lt : (zwPrevOccs lits e)[0]'(by omega) < e₀ := by
      have hlt0 : (zwPrevOccs lits e)[0]'(by omega) <
          (zwPrevOccs lits e)[(zwPrevOccs lits e).length - 1]'(by omega) :=
        (zw_pairwise_filter_range e _).rel_get_of_lt (Fin.mk_lt_mk.mpr (by omega))
      rwa [he₀_eq, List.getLast_eq_getElem]
    have h0_mem : (zwPrevOccs lits e)[0]'(by omega) ∈ zwPrevOccs lits e := List.getElem_mem _
    have h0_var := (mem_zwPrevOccs.mp h0_mem).2
    have h0_prev : (zwPrevOccs lits e)[0]'(by omega) ∈ zwPrevOccs lits e₀ :=
      mem_zwPrevOccs.mpr ⟨he₀_0_lt, h0_var.trans hvar.symm⟩
    refine mem_zwNonFirstOccs.mpr ⟨he₀_lt.trans he_lt, ?_⟩
    cases h : (zwPrevOccs lits e₀).isEmpty
    · rfl
    · exfalso; exact List.ne_nil_of_mem h0_prev (List.isEmpty_iff.mp h)
  · intro hnot
    have hlen1 : (zwPrevOccs lits e).length = 1 := by
      have : ¬ 2 ≤ (zwPrevOccs lits e).length := fun h ↦ hnot (mem_zwTwoPlusOccs.mpr ⟨he_lt, h⟩)
      omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
    have hx_eq : x = e₀ := by
      have : x = (zwPrevOccs lits e).getLast hpe_ne := by simp [hx]
      exact this.trans he₀_eq.symm
    subst hx_eq
    refine ⟨hx, ?_⟩
    rw [List.isEmpty_iff]
    unfold zwPrevOccs
    rw [List.filter_eq_nil_iff]
    intro y hy hdec
    rw [List.mem_range] at hy
    simp only [decide_eq_true_eq, List.getD_eq_getElem?_getD] at hdec
    have hy_mem : y ∈ zwPrevOccs lits e := mem_zwPrevOccs.mpr ⟨hy.trans he₀_lt,
      by simpa [List.getD_eq_getElem?_getD] using hdec.trans hvar⟩
    rw [hx, List.mem_singleton] at hy_mem
    subst hy_mem
    exact Nat.lt_irrefl _ hy

lemma zwVarPort_cases (Cs : CNF ℕ) {e : ℕ} (he : e < (zwFlatLits Cs).length) :
    let lits := zwFlatLits Cs
    let oneOccs := zwOneOccs lits
    let nonFirst := zwNonFirstOccs lits
    (e ∈ oneOccs ∧ zwVarPort Cs e = zwDiagV Cs (zwFilterIdx oneOccs e) 0 0 ∧
      zwBaseDiag Cs ≤ zwVarPort Cs e ∧ zwVarPort Cs e < zwBaseMerge Cs) ∨
    ((zwPrevOccs lits e).isEmpty = true ∧ (zwNextOccs lits e).isEmpty = false ∧
      let e₁ := (zwNextOccs lits e).getD 0 0
      e₁ ∈ nonFirst ∧ e₁ ∉ zwTwoPlusOccs lits ∧
      zwVarPort Cs e = zwZ3V Cs (zwFilterIdx nonFirst e₁) 0 ∧
      zwBaseZ3 Cs ≤ zwVarPort Cs e ∧ zwVarPort Cs e < zwBaseDiag Cs) ∨
    (e ∈ nonFirst ∧ zwVarPort Cs e = zwZ3V Cs (zwFilterIdx nonFirst e) 2 ∧
      zwBaseZ3 Cs ≤ zwVarPort Cs e ∧ zwVarPort Cs e < zwBaseDiag Cs) := by
  set lits := zwFlatLits Cs
  by_cases hp : (zwPrevOccs lits e).isEmpty = true
  · by_cases hn : (zwNextOccs lits e).isEmpty = true
    · left
      have he_one : e ∈ zwOneOccs lits := mem_zwOneOccs.mpr ⟨he, hp, hn⟩
      have hidx : zwFilterIdx (zwOneOccs lits) e < (zwOneOccs lits).length :=
        zwFilterIdx_lt_raw he_one
      have hport : zwVarPort Cs e = zwDiagV Cs (zwFilterIdx (zwOneOccs lits) e) 0 0 := by
        simp [zwVarPort, lits, hp, hn]
      have hnum : (zwOneOccs lits).length ≤ zwNumZ2 lits := by simp [zwNumZ2]; omega
      have hlt : zwDiagV Cs (zwFilterIdx (zwOneOccs lits) e) 0 0 < zwBaseMerge Cs := by
        dsimp only [zwDiagV, zwBaseMerge]
        change zwBaseDiag Cs + 6 * (lits.length + 1) * zwFilterIdx (zwOneOccs lits) e +
            6 * 0 + 0 < zwBaseDiag Cs + 6 * (lits.length + 1) * zwNumZ2 lits
        have : zwFilterIdx (zwOneOccs lits) e < zwNumZ2 lits := hidx.trans_le hnum
        nlinarith
      exact ⟨he_one, hport, by simp [hport, zwDiagV], hport ▸ hlt⟩
    · right; left
      have hnf : (zwNextOccs lits e).isEmpty = false := Bool.eq_false_iff.mpr hn
      obtain ⟨_, he₁_nf, _, honly, _⟩ := zwSuccOcc_spec he hnf
      have he₁_not2p : (zwNextOccs lits e).getD 0 0 ∉ zwTwoPlusOccs lits := by
        intro h2p
        obtain ⟨_, h2le⟩ := mem_zwTwoPlusOccs.mp h2p
        rw [honly hp] at h2le
        simp at h2le
      have hidx : zwFilterIdx (zwNonFirstOccs lits) ((zwNextOccs lits e).getD 0 0) <
          (zwNonFirstOccs lits).length := zwFilterIdx_lt_raw he₁_nf
      have hport : zwVarPort Cs e =
          zwZ3V Cs (zwFilterIdx (zwNonFirstOccs lits) ((zwNextOccs lits e).getD 0 0)) 0 := by
        simp [zwVarPort, lits, hp, hnf]
      refine ⟨hp, hnf, he₁_nf, he₁_not2p, hport, by simp [hport, zwZ3V], ?_⟩
      rw [hport]
      change zwBaseZ3 Cs + 8 * zwFilterIdx (zwNonFirstOccs lits)
        ((zwNextOccs lits e).getD 0 0) + 0 < zwBaseZ3 Cs + 8 * (zwNonFirstOccs lits).length
      omega
  · right; right
    have hpf : (zwPrevOccs lits e).isEmpty = false := Bool.eq_false_iff.mpr hp
    have he_nf : e ∈ zwNonFirstOccs lits := mem_zwNonFirstOccs.mpr ⟨he, hpf⟩
    have hidx : zwFilterIdx (zwNonFirstOccs lits) e < (zwNonFirstOccs lits).length :=
      zwFilterIdx_lt_raw he_nf
    have hport : zwVarPort Cs e = zwZ3V Cs (zwFilterIdx (zwNonFirstOccs lits) e) 2 := by
      simp [zwVarPort, lits, hpf]
    refine ⟨he_nf, hport, ?_, ?_⟩
    · rw [hport]; dsimp only [zwZ3V]; omega
    · rw [hport]
      change zwBaseZ3 Cs + 8 * zwFilterIdx (zwNonFirstOccs lits) e + 2 <
        zwBaseZ3 Cs + 8 * (zwNonFirstOccs lits).length
      omega

lemma zwVarPort_injOn (Cs : CNF ℕ) :
    Set.InjOn (zwVarPort Cs) {e | e < (zwFlatLits Cs).length} := by
  intro e₁ he₁ e₂ he₂ heq
  set lits := zwFlatLits Cs
  have h1 := zwVarPort_cases Cs he₁
  have h2 := zwVarPort_cases Cs he₂
  rcases h1 with ⟨ho₁, hp₁, hb₁, ht₁⟩ | ⟨_, _, hn₁, _, hp₁, hb₁, ht₁⟩ | ⟨hn₁, hp₁, hb₁, ht₁⟩ <;>
    rcases h2 with ⟨ho₂, hp₂, hb₂, ht₂⟩ | ⟨_, _, hn₂, _, hp₂, hb₂, ht₂⟩ | ⟨hn₂, hp₂, hb₂, ht₂⟩
  · rw [hp₁, hp₂] at heq
    change zwBaseDiag Cs + 6 * (lits.length + 1) * zwFilterIdx (zwOneOccs lits) e₁ + 6 * 0 + 0 =
        zwBaseDiag Cs + 6 * (lits.length + 1) * zwFilterIdx (zwOneOccs lits) e₂ + 6 * 0 + 0 at heq
    have h6 : 6 * (lits.length + 1) * zwFilterIdx (zwOneOccs lits) e₁ =
        6 * (lits.length + 1) * zwFilterIdx (zwOneOccs lits) e₂ := by omega
    have hidx : zwFilterIdx (zwOneOccs lits) e₁ = zwFilterIdx (zwOneOccs lits) e₂ :=
      Nat.eq_of_mul_eq_mul_left (by omega) h6
    exact zwFilterIdx_injOn (zw_pairwise_filter_range _ _) ho₁ ho₂ hidx
  · omega
  · omega
  · omega
  · rw [hp₁, hp₂] at heq
    change zwBaseZ3 Cs + 8 * zwFilterIdx (zwNonFirstOccs lits)
          ((zwNextOccs lits e₁).getD 0 0) + 0 =
        zwBaseZ3 Cs + 8 * zwFilterIdx (zwNonFirstOccs lits)
          ((zwNextOccs lits e₂).getD 0 0) + 0 at heq
    have hidx : zwFilterIdx (zwNonFirstOccs lits) ((zwNextOccs lits e₁).getD 0 0) =
        zwFilterIdx (zwNonFirstOccs lits) ((zwNextOccs lits e₂).getD 0 0) := by omega
    have he_next : (zwNextOccs lits e₁).getD 0 0 = (zwNextOccs lits e₂).getD 0 0 :=
      zwFilterIdx_injOn (zw_pairwise_filter_range _ _) hn₁ hn₂ hidx
    have hs1 := (zwSuccOcc_spec he₁ (by assumption)).2.2.1
    have hs2 := (zwSuccOcc_spec he₂ (by assumption)).2.2.1
    rw [← hs1, ← hs2, he_next]
  · rw [hp₁, hp₂] at heq
    change zwBaseZ3 Cs + 8 * _ + 0 = zwBaseZ3 Cs + 8 * _ + 2 at heq; omega
  · omega
  · rw [hp₁, hp₂] at heq
    change zwBaseZ3 Cs + 8 * _ + 2 = zwBaseZ3 Cs + 8 * _ + 0 at heq; omega
  · rw [hp₁, hp₂] at heq
    change zwBaseZ3 Cs + 8 * zwFilterIdx (zwNonFirstOccs lits) e₁ + 2 =
        zwBaseZ3 Cs + 8 * zwFilterIdx (zwNonFirstOccs lits) e₂ + 2 at heq
    have hidx : zwFilterIdx (zwNonFirstOccs lits) e₁ =
        zwFilterIdx (zwNonFirstOccs lits) e₂ := by omega
    exact zwFilterIdx_injOn (zw_pairwise_filter_range _ _) hn₁ hn₂ hidx

lemma zwZ1Ports_bounds (Cs : CNF ℕ) {u : ℕ} (hu : u ∈ zwZ1Ports Cs) :
    zwBaseZ3 Cs ≤ u ∧ u < zwBaseMerge Cs := by
  set lits := zwFlatLits Cs
  simp only [zwZ1Ports, List.mem_append, List.mem_map, List.mem_range] at hu
  rcases hu with (⟨idx, hidx, rfl⟩ | ⟨idx, hidx, rfl⟩) | ⟨k, hk, rfl⟩
  · have hnum : (zwOneOccs lits).length ≤ zwNumZ2 lits := by simp [zwNumZ2]; omega
    constructor
    · simp only [zwDiagV, zwBaseDiag]; omega
    · simp only [zwDiagV, zwBaseMerge]
      have hlt : idx < zwNumZ2 lits := hidx.trans_le hnum
      change zwBaseDiag Cs + 6 * (lits.length + 1) * idx + 6 * lits.length + 1 <
        zwBaseDiag Cs + 6 * (lits.length + 1) * zwNumZ2 lits
      nlinarith
  · have he_mem : (zwLastMultiOccs lits).getD idx 0 ∈ zwLastMultiOccs lits := by
      rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
    obtain ⟨heL, hpf, _⟩ := mem_zwLastMultiOccs.mp he_mem
    have he_nf : (zwLastMultiOccs lits).getD idx 0 ∈ zwNonFirstOccs lits :=
      mem_zwNonFirstOccs.mpr ⟨heL, hpf⟩
    have hk := zwFilterIdx_lt_raw he_nf
    simp only [zwZ3V, zwBaseMerge, zwBaseDiag] at *
    constructor
    · omega
    · change zwBaseZ3 Cs + 8 * zwFilterIdx (zwNonFirstOccs lits)
        ((zwLastMultiOccs lits).getD idx 0) + 1 <
        zwBaseZ3 Cs + 8 * (zwNonFirstOccs lits).length +
          6 * (lits.length + 1) * zwNumZ2 lits
      omega
  · simp only [zwZ3V, zwBaseMerge, zwBaseDiag]
    constructor
    · omega
    · have hk' : k < (zwNonFirstOccs lits).length := hk
      dsimp only [lits] at hk' ⊢
      omega

lemma zwZ1Ports_nodup (Cs : CNF ℕ) : (zwZ1Ports Cs).Nodup := by
  set lits := zwFlatLits Cs
  let oneOccs := zwOneOccs lits
  let nonFirst := zwNonFirstOccs lits
  let lastMulti := zwLastMultiOccs lits
  have h1 : ((List.range oneOccs.length).map fun idx ↦ zwDiagV Cs idx lits.length 1).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a _ b _ hab
    simp only [zwDiagV] at hab
    dsimp only [lits] at hab
    have hmul : 6 * ((zwFlatLits Cs).length + 1) * a =
        6 * ((zwFlatLits Cs).length + 1) * b := by omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (Nat.succ_pos _)) hmul
  have h2 : ((List.range lastMulti.length).map fun idx ↦
      zwZ3V Cs (zwFilterIdx nonFirst (lastMulti.getD idx 0)) 1).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    dsimp only [zwZ3V] at hab
    have hidx : zwFilterIdx nonFirst (lastMulti.getD a 0) =
        zwFilterIdx nonFirst (lastMulti.getD b 0) := by omega
    have ha_mem : lastMulti.getD a 0 ∈ lastMulti :=
      List.getD_eq_getElem _ _ ha ▸ List.getElem_mem ha
    have hb_mem : lastMulti.getD b 0 ∈ lastMulti :=
      List.getD_eq_getElem _ _ hb ▸ List.getElem_mem hb
    have ha_nf : lastMulti.getD a 0 ∈ nonFirst :=
      mem_zwNonFirstOccs.mpr
        ⟨(mem_zwLastMultiOccs.mp ha_mem).1, (mem_zwLastMultiOccs.mp ha_mem).2.1⟩
    have hb_nf : lastMulti.getD b 0 ∈ nonFirst :=
      mem_zwNonFirstOccs.mpr
        ⟨(mem_zwLastMultiOccs.mp hb_mem).1, (mem_zwLastMultiOccs.mp hb_mem).2.1⟩
    have heq_e := zwFilterIdx_injOn (zw_pairwise_filter_range _ _) ha_nf hb_nf hidx
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at heq_e
    exact (zw_pairwise_filter_range _ _).nodup.getElem_inj_iff.mp heq_e
  have h3 : ((List.range nonFirst.length).map fun k ↦ zwZ3V Cs k 3).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a _ b _ hab
    dsimp only [zwZ3V] at hab; omega
  unfold zwZ1Ports
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h1, h2, ?_⟩, h3, ?_⟩
  · intro u hu1 v hv2 hne
    subst hne
    simp only [List.mem_map, List.mem_range] at hu1 hv2
    obtain ⟨idx1, hidx1, rfl⟩ := hu1
    obtain ⟨idx2, hidx2, heq⟩ := hv2
    have hm2 : lastMulti.getD idx2 0 ∈ lastMulti :=
      List.getD_eq_getElem _ _ hidx2 ▸ List.getElem_mem hidx2
    have hnf2 : zwFilterIdx (zwNonFirstOccs lits) (lastMulti.getD idx2 0) <
        (zwNonFirstOccs lits).length :=
      zwFilterIdx_lt_raw (mem_zwNonFirstOccs.mpr
        ⟨(mem_zwLastMultiOccs.mp hm2).1, (mem_zwLastMultiOccs.mp hm2).2.1⟩)
    simp only [zwDiagV, zwZ3V, zwBaseDiag] at heq
    dsimp only [lits, lastMulti] at hnf2 heq
    omega
  · intro u hu12 v hv3 hne
    subst hne
    simp only [List.mem_append, List.mem_map, List.mem_range] at hu12 hv3
    obtain ⟨k, hk, rfl⟩ := hv3
    rcases hu12 with ⟨idx1, hidx1, heq⟩ | ⟨idx2, hidx2, heq⟩
    · simp only [zwDiagV, zwZ3V, zwBaseDiag] at heq; omega
    · simp only [zwZ3V] at heq; omega

end Papers.arxiv_2304_02524

end
