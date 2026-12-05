module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prayaag Venkat, "Efficient Algorithms for
   Certifying Lower Bounds on the Discrepancy of Random Matrices", lipics-itcs-2023-98, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.98. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_98.LLLBitBounds
public import CslibFrontier.Computability.PolyTime.Int.Table
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD

/-!
# Executable polynomial-time LLL and `GapSVP` deciders

This module defines an executable exact-rational LLL algorithm (`lllIntTable`) on runtime integer
row tables (`Cslib.LinearAlgebra.IntTable`), uniform denominator clearing (`scaleRatTable`) on
rational row tables (`Cslib.LinearAlgebra.RatTable`), and the deterministic `GapSVP` deciders
(`lllGapSVPIntDecider`, `lllGapSVPDecider`), proving multi-tape Turing machine polynomial-time
computability (`Turing.MultiTapeTM.ComputableInPolyTime`) for all of them. Correctness and
Theorem 5 are proved in `PolyTimeLLLSpec.lean`.

## Main definitions

* `Papers.«lipics-itcs-2023-98».lllIntTable`: executable LLL reduction on `IntTable`.
* `Papers.«lipics-itcs-2023-98».globalDenomProd`, `scaleRatTable`: uniform denominator clearing.
* `Papers.«lipics-itcs-2023-98».lllGapSVPIntDecider`, `lllGapSVPDecider`: deterministic `GapSVP`
  deciders on integer and rational bases.

## Main results

* `Papers.«lipics-itcs-2023-98».lllIntTable_computableInPolyTime`
* `Papers.«lipics-itcs-2023-98».globalDenomProd_computableInPolyTime`
* `Papers.«lipics-itcs-2023-98».scaleRatTable_computableInPolyTime`
* `Papers.«lipics-itcs-2023-98».lllGapSVPIntDecider_computableInPolyTime`
* `Papers.«lipics-itcs-2023-98».lllGapSVPDecider_computableInPolyTime`
-/

public section

namespace Papers.lipics_itcs_2023_98

open Turing.MultiTapeTM ComputableInPolyTime Cslib.LinearAlgebra Cslib.Algorithms.LatticeReduction
open scoped IntTable RatTable

/-! ### Executable guarded list-based LLL -/

/-- Test whether a rational's numerator and denominator both have binary size at most `cap`. -/
@[expose] def ratFits (cap : ℕ) (q : ℚ) : Bool :=
  decide (q.num.natAbs.size ≤ cap) && decide (q.den.size ≤ cap)

/-- Test whether an integer's magnitude has binary size at most `cap`. -/
@[expose] def intFits (cap : ℕ) (z : ℤ) : Bool :=
  decide (z.natAbs.size ≤ cap)

/-- Test whether an integer row list has shape `n × m` and every entry has size at most `cap`. -/
@[expose] def tableFits (n m cap : ℕ) (rows : List (List ℤ)) : Bool :=
  decide (rows.length = n) &&
    rows.all (fun r => decide (r.length = m) && r.all (intFits cap))

/-- Test whether a rational row list has shape `n × m` and every entry fits in `cap` bits. -/
@[expose] def ratTableFits (n m cap : ℕ) (G : List (List ℚ)) : Bool :=
  decide (G.length = n) &&
    G.all (fun r => decide (r.length = m) && r.all (ratFits cap))

/-- Left-folded rational sum with a bit-size guard on each intermediate partial sum. -/
@[expose] def guardedRatSum (cap : ℕ) (qs : List ℚ) : ℚ :=
  qs.foldl (fun acc q => let s := acc + q; if ratFits cap s then s else acc) 0

/-- Guarded rational dot product of two lists. -/
@[expose] def dotRatList (cap : ℕ) (u v : List ℚ) : ℚ :=
  guardedRatSum cap ((u.zip v).map fun p => p.1 * p.2)

/-- Guarded Gram–Schmidt projection coefficient `⟨g, v⟩ / ⟨g, g⟩`. -/
@[expose] def projCoeffList (cap : ℕ) (g v : List ℚ) : ℚ :=
  dotRatList cap g v / dotRatList cap g g

/-- Cast an integer row to rationals. -/
@[expose] def castRowList (r : List ℤ) : List ℚ :=
  r.map (Int.cast : ℤ → ℚ)

/-- Compute orthogonalized row `t` given previous Gram–Schmidt rows `G`. -/
@[expose] def gsNewRow (m cap : ℕ) (bt : List ℚ) (G : List (List ℚ)) (t : ℕ) : List ℚ :=
  (List.range m).map fun c =>
    bt.getD c 0 - guardedRatSum cap
      ((List.range t).map fun j => projCoeffList cap (G.getD j []) bt * (G.getD j []).getD c 0)

/-- One orthogonalization step computing row `t` of Gram–Schmidt with bit-size guards. -/
@[expose] def gsRowStep (n m cap : ℕ) (B : List (List ℤ)) (G : List (List ℚ)) (t : ℕ) :
    List (List ℚ) :=
  let bt := castRowList (B.getD t [])
  let newRow := gsNewRow m cap bt G t
  let G' := (List.range n).map fun i => if i == t then newRow else G.getD i []
  if ratTableFits n m cap G' then G' else G

/-- Guarded exact rational Gram–Schmidt on a list-of-rows integer matrix. -/
@[expose] def gramSchmidtList (n m cap : ℕ) (B : List (List ℤ)) : List (List ℚ) :=
  let initRaw := B.map castRowList
  let initG := if ratTableFits n m cap initRaw then initRaw
    else List.replicate n (List.replicate m (0 : ℚ))
  (List.range n).foldl (gsRowStep n m cap B) initG

/-- Nearest integer rounding `⌊q + 1/2⌋` matching Mathlib's `round` on `ℚ`. -/
@[expose] def roundRat (q : ℚ) : ℤ :=
  (q + 1 / 2).floor

theorem roundRat_eq_round (q : ℚ) : roundRat q = round q := by
  rw [roundRat, round_eq]
  rfl

/-- Subtract `r` times row `j` from row `i` in an `n × m` integer table. -/
@[expose] def subRowList (n m : ℕ) (B : List (List ℤ)) (i j : ℕ) (r : ℤ) : List (List ℤ) :=
  (List.range n).map fun idx =>
    if idx == i then
      (List.range m).map fun c => Cslib.rowEntry B i c - r * Cslib.rowEntry B j c
    else B.getD idx []

/-- Guarded single size-reduction step `bᵢ ← bᵢ - ⌊μᵢⱼ⌉ bⱼ`. -/
@[expose] def reduceStepList (n m cap : ℕ) (G : List (List ℚ)) (B : List (List ℤ)) (i j : ℕ) :
    List (List ℤ) :=
  let r := roundRat (projCoeffList cap (G.getD j []) (castRowList (B.getD i [])))
  let B' := subRowList n m B i j r
  if tableFits n m cap B' then B' else B

/-- Guarded size reduction of row `i` against rows `t - 1, …, 0`. -/
@[expose] def reduceRowList (n m cap : ℕ) (G : List (List ℚ)) (i t : ℕ) (B : List (List ℤ)) :
    List (List ℤ) :=
  (List.range t).foldl (fun cur step => reduceStepList n m cap G cur i (t - 1 - step)) B

/-- Swap rows `i` and `j` of an `n`-row integer table. -/
@[expose] def swapRowsList (n : ℕ) (B : List (List ℤ)) (i j : ℕ) : List (List ℤ) :=
  (List.range n).map fun idx =>
    if idx == i then B.getD j [] else if idx == j then B.getD i [] else B.getD idx []

/-- Boolean Lovász exchange test `(3/4) ‖b*ᵢ‖² ≤ ‖b*ⱼ‖² + μⱼᵢ² ‖b*ᵢ‖²`. -/
@[expose] def exchangeCondList (cap : ℕ) (G : List (List ℚ)) (B : List (List ℤ)) (i j : ℕ) :
    Bool :=
  let gi := G.getD i []
  let gj := G.getD j []
  let ni := dotRatList cap gi gi
  let nj := dotRatList cap gj gj
  let mu := projCoeffList cap gi (castRowList (B.getD j []))
  decide ((3 / 4 : ℚ) * ni ≤ nj + mu * mu * ni)

/-- Single guarded step of the `3/4`-LLL loop on `(B, k)`. -/
@[expose] def lllStepList (n m cap : ℕ) (st : List (List ℤ) × ℕ) : List (List ℤ) × ℕ :=
  let B := st.1
  let k := st.2
  if k < n then
    if k == 0 then (B, 1)
    else
      let G := gramSchmidtList n m cap B
      let B₁ := reduceStepList n m cap G B k (k - 1)
      if exchangeCondList cap G B₁ (k - 1) k then
        (reduceRowList n m cap G k (k - 1) B₁, k + 1)
      else
        (swapRowsList n B₁ (k - 1) k, k - 1)
  else (B, k)

/-- Sum of squared entries of an integer row list `∑ᵢ ‖bᵢ‖²`. -/
@[expose] def tableSqNormSum (rows : List (List ℤ)) : ℕ :=
  (rows.map fun (r : List ℤ) => (r.map fun z => z * z).sum).sum.toNat

/-- Executable polynomial-time LLL reduction on an `IntTable`. Returns `T` unchanged if `T` is not
rectangular (`WellFormed`). -/
@[expose] def lllIntTable (T : IntTable) : IntTable :=
  let n := T.numRows
  let m := T.numCols
  if decide (T.rows.length = n) && T.rows.all (fun r => decide (r.length = m)) then
    let sM := (tableSqNormSum T.rows + 1).size
    let cap := lllBitCap n m sM
    let fuel := n + 2 * (3 * (sM + 1) * (n * n) + 1)
    let rows' := ((lllStepList n m cap)^[fuel] (T.rows, 0)).1
    ⟨n, m, rows'⟩
  else T

/-- Integer dot product of two integer lists. -/
@[expose] def dotIntList (u v : List ℤ) : ℤ :=
  ((u.zip v).map fun p => p.1 * p.2).sum

/-- Global product of all denominators in a `RatTable`. -/
@[expose] def globalDenomProd (M : RatTable) : ℕ :=
  M.rows.foldl (fun acc r => acc * rowDenomProd r) 1

/-- Scale a `RatTable` uniformly by `globalDenomProd M` to obtain an `IntTable` spanning the
uniformly scaled lattice `D • L`. -/
@[expose] def scaleRatTable (M : RatTable) : IntTable :=
  let D := globalDenomProd M
  Cslib.RowTable.tabulate M.numRows M.numCols fun i j =>
    let q := M.entry i j
    q.num * Int.ofNat (D / q.den)

/-- Deterministic polynomial-time `GapSVP_{2^{(k-1)/2}}` (and `GapSVP_{2^{k/2}}`) decider on
integer lattice bases `(T, r)`. -/
@[expose] def lllGapSVPIntDecider (inp : IntTable × ℚ) : Bool :=
  let T := inp.1
  let r := inp.2
  if decide (T.numRows = 0) || decide (r < 0) then false
  else
    let R := lllIntTable T
    let v := R.rows.getD 0 []
    decide ((dotIntList v v : ℚ) ≤ ((2 ^ (T.numRows - 1) : ℕ) : ℚ) * r ^ 2)

/-- Deterministic polynomial-time `GapSVP_{2^{(k-1)/2}}` (and `GapSVP_{2^{k/2}}`) decider on
rational lattice bases `(M, r)` (Theorem 5). -/
@[expose] def lllGapSVPDecider (inp : RatTable × ℚ) : Bool :=
  let M := inp.1
  let r := inp.2
  if decide (M.numRows = 0) || decide (r < 0) then false
  else
    let D := globalDenomProd M
    lllGapSVPIntDecider (scaleRatTable M, (D : ℚ) * r)

/-! ### Semantic API lemmas for guarded list-based LLL and scaling -/

theorem ratFits_eq_true (cap : ℕ) (q : ℚ) :
    ratFits cap q = true ↔ q.num.natAbs.size ≤ cap ∧ q.den.size ≤ cap := by
  simp [ratFits]

theorem intFits_eq_true (cap : ℕ) (z : ℤ) : intFits cap z = true ↔ z.natAbs.size ≤ cap := by
  simp [intFits]

theorem tableFits_eq_true (n m cap : ℕ) (rows : List (List ℤ)) :
    tableFits n m cap rows = true ↔
      rows.length = n ∧ ∀ r ∈ rows, r.length = m ∧ ∀ z ∈ r, intFits cap z = true := by
  simp [tableFits]

theorem ratTableFits_eq_true (n m cap : ℕ) (G : List (List ℚ)) :
    ratTableFits n m cap G = true ↔
      G.length = n ∧ ∀ r ∈ G, r.length = m ∧ ∀ q ∈ r, ratFits cap q = true := by
  simp [ratTableFits]

theorem guardedRatSum_eq (cap : ℕ) (qs : List ℚ) :
    guardedRatSum cap qs =
      qs.foldl (fun acc q => let s := acc + q; if ratFits cap s then s else acc) 0 := by rfl

theorem dotRatList_eq (cap : ℕ) (u v : List ℚ) :
    dotRatList cap u v = guardedRatSum cap ((u.zip v).map fun p => p.1 * p.2) := by rfl

theorem projCoeffList_eq (cap : ℕ) (g v : List ℚ) :
    projCoeffList cap g v = dotRatList cap g v / dotRatList cap g g := by rfl

theorem length_castRowList (r : List ℤ) : (castRowList r).length = r.length := by
  simp [castRowList]

theorem getElem_castRowList (r : List ℤ) {i : ℕ} (hi : i < r.length) :
    (castRowList r)[i]'(by rw [length_castRowList]; exact hi) = (r[i] : ℚ) := by
  simp [castRowList]

theorem mem_castRowList {r : List ℤ} {q : ℚ} : q ∈ castRowList r ↔ ∃ z ∈ r, (z : ℚ) = q := by
  simp [castRowList]

theorem length_gsNewRow (m cap : ℕ) (bt : List ℚ) (G : List (List ℚ)) (t : ℕ) :
    (gsNewRow m cap bt G t).length = m := by simp [gsNewRow]

theorem getElem_gsNewRow (m cap : ℕ) (bt : List ℚ) (G : List (List ℚ)) (t : ℕ) {c : ℕ}
    (hc : c < m) :
    (gsNewRow m cap bt G t)[c]'(by rw [length_gsNewRow]; exact hc) =
      bt.getD c 0 - guardedRatSum cap
        ((List.range t).map fun j => projCoeffList cap (G.getD j []) bt * (G.getD j []).getD c 0) :=
  by simp [gsNewRow]

theorem gramSchmidtList_of_fits {n m cap : ℕ} {B : List (List ℤ)}
    (h : ratTableFits n m cap (B.map castRowList) = true) :
    gramSchmidtList n m cap B = (List.range n).foldl (gsRowStep n m cap B) (B.map castRowList) := by
  simp [gramSchmidtList, h]

theorem length_subRowList (n m : ℕ) (B : List (List ℤ)) (i j : ℕ) (r : ℤ) :
    (subRowList n m B i j r).length = n := by simp [subRowList]

theorem getElem_subRowList (n m : ℕ) (B : List (List ℤ)) (i j : ℕ) (r : ℤ) {idx : ℕ}
    (hidx : idx < n) :
    (subRowList n m B i j r)[idx]'(by rw [length_subRowList]; exact hidx) =
      if idx == i then (List.range m).map fun c => Cslib.rowEntry B i c - r * Cslib.rowEntry B j c
      else B.getD idx [] := by simp [subRowList]

theorem length_swapRowsList (n : ℕ) (B : List (List ℤ)) (i j : ℕ) :
    (swapRowsList n B i j).length = n := by simp [swapRowsList]

theorem getElem_swapRowsList (n : ℕ) (B : List (List ℤ)) (i j : ℕ) {idx : ℕ} (hidx : idx < n) :
    (swapRowsList n B i j)[idx]'(by rw [length_swapRowsList]; exact hidx) =
      if idx == i then B.getD j [] else if idx == j then B.getD i [] else B.getD idx [] := by
  simp [swapRowsList]

theorem reduceStepList_of_fits {n m cap : ℕ} {G : List (List ℚ)} {B : List (List ℤ)} {i j : ℕ}
    (h : tableFits n m cap (subRowList n m B i j
      (roundRat (projCoeffList cap (G.getD j []) (castRowList (B.getD i []))))) = true) :
    reduceStepList n m cap G B i j = subRowList n m B i j
      (roundRat (projCoeffList cap (G.getD j []) (castRowList (B.getD i [])))) := by
  unfold reduceStepList; dsimp only; rw [h]; rfl

theorem reduceRowList_zero (n m cap : ℕ) (G : List (List ℚ)) (i : ℕ) (B : List (List ℤ)) :
    reduceRowList n m cap G i 0 B = B := by simp [reduceRowList]

theorem reduceRowList_succ (n m cap : ℕ) (G : List (List ℚ)) (i t : ℕ) (B : List (List ℤ)) :
    reduceRowList n m cap G i (t + 1) B =
      reduceRowList n m cap G i t (reduceStepList n m cap G B i t) := by
  unfold reduceRowList
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  have h0 : t + 1 - 1 - 0 = t := by omega
  rw [h0]
  congr 1; funext cur step; congr 1; omega

theorem exchangeCondList_eq_true (cap : ℕ) (G : List (List ℚ)) (B : List (List ℤ)) (i j : ℕ) :
    exchangeCondList cap G B i j = true ↔
      (3 / 4 : ℚ) * dotRatList cap (G.getD i []) (G.getD i []) ≤
        dotRatList cap (G.getD j []) (G.getD j []) +
          projCoeffList cap (G.getD i []) (castRowList (B.getD j [])) *
            projCoeffList cap (G.getD i []) (castRowList (B.getD j [])) *
            dotRatList cap (G.getD i []) (G.getD i []) := by
  simp [exchangeCondList]

theorem lllStepList_of_not_lt {n m cap : ℕ} {B : List (List ℤ)} {k : ℕ} (hk : ¬ k < n) :
    lllStepList n m cap (B, k) = (B, k) := by simp [lllStepList, hk]

theorem lllStepList_zero {n m cap : ℕ} {B : List (List ℤ)} (hn : 0 < n) :
    lllStepList n m cap (B, 0) = (B, 1) := by simp [lllStepList, hn]

theorem lllStepList_pos_of_exchange {n m cap : ℕ} {B : List (List ℤ)} {k : ℕ} (hk : k < n)
    (hk0 : k ≠ 0)
    (hex : exchangeCondList cap (gramSchmidtList n m cap B)
      (reduceStepList n m cap (gramSchmidtList n m cap B) B k (k - 1)) (k - 1) k = true) :
    lllStepList n m cap (B, k) =
      (reduceRowList n m cap (gramSchmidtList n m cap B) k (k - 1)
        (reduceStepList n m cap (gramSchmidtList n m cap B) B k (k - 1)), k + 1) := by
  have h0b : (k == 0) = false := beq_false_of_ne hk0
  simp [lllStepList, hk, h0b, hex]

theorem lllStepList_pos_of_not_exchange {n m cap : ℕ} {B : List (List ℤ)} {k : ℕ} (hk : k < n)
    (hk0 : k ≠ 0)
    (hex : exchangeCondList cap (gramSchmidtList n m cap B)
      (reduceStepList n m cap (gramSchmidtList n m cap B) B k (k - 1)) (k - 1) k = false) :
    lllStepList n m cap (B, k) =
      (swapRowsList n (reduceStepList n m cap (gramSchmidtList n m cap B) B k (k - 1))
        (k - 1) k, k - 1) := by
  have h0b : (k == 0) = false := beq_false_of_ne hk0
  simp [lllStepList, hk, h0b, hex]

theorem tableSqNormSum_eq (rows : List (List ℤ)) :
    tableSqNormSum rows = (rows.map fun (r : List ℤ) => (r.map fun z => z * z).sum).sum.toNat := by
  rfl

theorem lllIntTable_of_wf {T : IntTable} (h1 : T.rows.length = T.numRows)
    (h2 : ∀ r ∈ T.rows, r.length = T.numCols) :
    let sM := (tableSqNormSum T.rows + 1).size
    lllIntTable T = ⟨T.numRows, T.numCols,
      ((lllStepList T.numRows T.numCols (lllBitCap T.numRows T.numCols sM))^[
        T.numRows + 2 * (3 * (sM + 1) * (T.numRows * T.numRows) + 1)] (T.rows, 0)).1⟩ := by
  have hall : T.rows.all (fun r => decide (r.length = T.numCols)) = true :=
    List.all_eq_true.2 fun r hr => decide_eq_true (h2 r hr)
  unfold lllIntTable
  simp only [h1, hall, decide_true, Bool.and_self, ↓reduceIte]

theorem dotIntList_eq (u v : List ℤ) :
    dotIntList u v = ((u.zip v).map fun p => p.1 * p.2).sum := by rfl

theorem globalDenomProd_eq (M : RatTable) :
    globalDenomProd M = M.rows.foldl (fun acc r => acc * rowDenomProd r) 1 := by rfl

theorem scaleRatTable_wellFormed (M : RatTable) : (scaleRatTable M).WellFormed := by
  unfold scaleRatTable; exact Cslib.RowTable.wellFormed_tabulate _ _ _

theorem scaleRatTable_numRows (M : RatTable) : (scaleRatTable M).numRows = M.numRows := by
  unfold scaleRatTable; exact Cslib.RowTable.numRows_tabulate _ _ _

theorem scaleRatTable_numCols (M : RatTable) : (scaleRatTable M).numCols = M.numCols := by
  unfold scaleRatTable; exact Cslib.RowTable.numCols_tabulate _ _ _

theorem scaleRatTable_entry (M : RatTable) {i j : ℕ} (hi : i < M.numRows) (hj : j < M.numCols) :
    (scaleRatTable M).entry i j =
      (M.entry i j).num * Int.ofNat (globalDenomProd M / (M.entry i j).den) := by
  unfold scaleRatTable; exact Cslib.RowTable.entry_tabulate_of_lt _ hi hj

theorem lllGapSVPIntDecider_of_pos {T : IntTable} {r : ℚ} (hT : T.numRows ≠ 0) (hr : 0 ≤ r) :
    lllGapSVPIntDecider (T, r) =
      decide ((dotIntList ((lllIntTable T).rows.getD 0 [])
        ((lllIntTable T).rows.getD 0 []) : ℚ) ≤ ((2 ^ (T.numRows - 1) : ℕ) : ℚ) * r ^ 2) := by
  unfold lllGapSVPIntDecider
  simp [hT, not_lt.2 hr]

theorem lllGapSVPDecider_of_pos {M : RatTable} {r : ℚ} (hM : M.numRows ≠ 0) (hr : 0 ≤ r) :
    lllGapSVPDecider (M, r) =
      lllGapSVPIntDecider (scaleRatTable M, (globalDenomProd M : ℚ) * r) := by
  unfold lllGapSVPDecider
  simp [hM, not_lt.2 hr]

/-! ### Encoding-size bounds and multi-tape `ComputableInPolyTime` certificates -/

section PolyTimeProofs

attribute [local irreducible] encRat encIntBin encNat IntTable.enc RatTable.enc

private lemma length_encRat_of_ratFits {cap : ℕ} {q : ℚ} (h : ratFits cap q = true) :
    (encRat q).length ≤ 3 * cap + 3 := by
  simp only [ratFits, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [length_encRat]
  omega

private lemma length_encIntBin_of_intFits {cap : ℕ} {z : ℤ} (h : intFits cap z = true) :
    (encIntBin z).length ≤ cap + 1 := by
  simp only [intFits, decide_eq_true_eq] at h
  rw [length_encIntBin]
  omega

private lemma length_encIntTable_of_tableFits {n m cap : ℕ} {rows : List (List ℤ)}
    (h : tableFits n m cap rows = true) :
    (Cslib.encIntTable rows).length ≤ n * (2 * (m * (2 * (cap + 1) + 1)) + 1) := by
  simp only [tableFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine (length_encList_le (encList encIntBin) rows
    (b := m * (2 * (cap + 1) + 1)) ?_).trans (by rw [h.1])
  intro r hr
  have hr' := h.2 r hr
  refine (length_encList_le encIntBin r (b := cap + 1) ?_).trans (by rw [hr'.1])
  intro z hz
  exact length_encIntBin_of_intFits (hr'.2 z hz)

private lemma length_encRatTable_of_ratTableFits {n m cap : ℕ} {G : List (List ℚ)}
    (h : ratTableFits n m cap G = true) :
    (encList (encList encRat) G).length ≤ n * (2 * (m * (2 * (3 * cap + 4) + 1)) + 1) := by
  simp only [ratTableFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine (length_encList_le (encList encRat) G
    (b := m * (2 * (3 * cap + 4) + 1)) ?_).trans (by rw [h.1])
  intro r hr
  have hr' := h.2 r hr
  refine (length_encList_le encRat r (b := 3 * cap + 4) ?_).trans (by rw [hr'.1])
  intro q hq
  exact (length_encRat_of_ratFits (hr'.2 q hq)).trans (by omega)

private lemma length_encRatTable_replicate_zero (n m cap : ℕ) :
    (encList (encList encRat) (List.replicate n (List.replicate m (0 : ℚ)))).length ≤
      n * (2 * (m * (2 * (3 * cap + 4) + 1)) + 1) := by
  refine (length_encList_le (encList encRat) _ (b := m * (2 * (3 * cap + 4) + 1)) ?_).trans
    (by simp)
  intro r hr
  obtain rfl := List.eq_of_mem_replicate hr
  refine (length_encList_le encRat _ (b := 3 * cap + 4) ?_).trans (by simp)
  intro q hq
  obtain rfl := List.eq_of_mem_replicate hq
  rw [length_encRat]
  simp only [Rat.num_zero, Int.natAbs_zero, Nat.size_zero, Rat.den_zero, Nat.size_one]
  omega

private lemma tableFits_swapRowsList {n m cap : ℕ} {B : List (List ℤ)}
    (h : tableFits n m cap B = true) {i j : ℕ} (hi : i < n) (hj : j < n) :
    tableFits n m cap (swapRowsList n B i j) = true := by
  simp only [tableFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  refine ⟨by simp [swapRowsList], fun r hr => ?_⟩
  unfold swapRowsList at hr
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 hr
  have hidx_lt : idx < n := List.mem_range.1 hidx
  have hget : ∀ u, u < n → (B.getD u []).length = m ∧ ∀ z ∈ B.getD u [], intFits cap z = true := by
    intro u hu
    rw [List.getD_eq_getElem _ _ (h.1.symm ▸ hu)]
    exact h.2 _ (List.getElem_mem _)
  split_ifs with h1 h2
  · exact hget j hj
  · exact hget i hi
  · exact hget idx hidx_lt

private lemma tableFits_reduceStepList {n m cap : ℕ} (G : List (List ℚ)) {B : List (List ℤ)}
    (h : tableFits n m cap B = true) (i j : ℕ) :
    tableFits n m cap (reduceStepList n m cap G B i j) = true := by
  unfold reduceStepList
  dsimp only
  split_ifs with h'
  · exact h'
  · exact h

private lemma tableFits_reduceRowList {n m cap : ℕ} (G : List (List ℚ)) {B : List (List ℤ)}
    (h : tableFits n m cap B = true) (i t : ℕ) :
    tableFits n m cap (reduceRowList n m cap G i t B) = true := by
  unfold reduceRowList
  suffices ∀ (l : List ℕ) (acc : List (List ℤ)),
      tableFits n m cap acc = true →
      tableFits n m cap
        (l.foldl (fun cur step => reduceStepList n m cap G cur i (t - 1 - step)) acc) = true from
    this _ _ h
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons a l ih =>
    intro acc hacc
    exact ih _ (tableFits_reduceStepList G hacc _ _)

private lemma tableFits_lllStepList {n m cap : ℕ} {st : List (List ℤ) × ℕ}
    (hB : tableFits n m cap st.1 = true) (hk : st.2 ≤ n) :
    tableFits n m cap (lllStepList n m cap st).1 = true ∧ (lllStepList n m cap st).2 ≤ n := by
  unfold lllStepList
  dsimp only
  split_ifs with hlt h0 hex
  · exact ⟨hB, by omega⟩
  · have h1 := tableFits_reduceStepList (gramSchmidtList n m cap st.1) hB st.2 (st.2 - 1)
    exact ⟨tableFits_reduceRowList (gramSchmidtList n m cap st.1) h1 _ _, by omega⟩
  · have h1 := tableFits_reduceStepList (gramSchmidtList n m cap st.1) hB st.2 (st.2 - 1)
    exact ⟨tableFits_swapRowsList h1 (by omega) hlt, by omega⟩
  · exact ⟨hB, hk⟩

private lemma tableFits_iterate_lllStepList {n m cap : ℕ} {B : List (List ℤ)}
    (hB : tableFits n m cap B = true) (i : ℕ) :
    tableFits n m cap ((lllStepList n m cap)^[i] (B, 0)).1 = true ∧
      ((lllStepList n m cap)^[i] (B, 0)).2 ≤ n := by
  induction i with
  | zero => exact ⟨hB, Nat.zero_le n⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact tableFits_lllStepList ih.1 ih.2

private lemma sum_sq_nonneg (row : List ℤ) : 0 ≤ (row.map fun x => x * x).sum := by
  induction row with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [mul_self_nonneg a]

private lemma sq_le_sum_sq_of_mem {r : List ℤ} {z : ℤ} (hz : z ∈ r) :
    z * z ≤ (r.map fun x => x * x).sum := by
  induction r with
  | nil => cases hz
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hz with rfl | hzl
    · linarith [sum_sq_nonneg l]
    · linarith [mul_self_nonneg a, ih hzl]

private lemma table_sum_sq_nonneg (rows : List (List ℤ)) :
    0 ≤ (rows.map fun (row : List ℤ) => (row.map fun x => x * x).sum).sum := by
  induction rows with
  | nil => simp
  | cons b ls ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [sum_sq_nonneg b]

private lemma row_sum_sq_le_table_sum {rows : List (List ℤ)} {r : List ℤ} (hr : r ∈ rows) :
    (r.map fun x => x * x).sum ≤
      (rows.map fun (row : List ℤ) => (row.map fun x => x * x).sum).sum := by
  induction rows with
  | nil => cases hr
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hr with rfl | hrl
    · linarith [table_sum_sq_nonneg l]
    · linarith [sum_sq_nonneg a, ih hrl]

private lemma tableFits_init_of_wellFormed {T : IntTable}
    (hwf : decide (T.rows.length = T.numRows) &&
      T.rows.all (fun r => decide (r.length = T.numCols)) = true) :
    let sM := (tableSqNormSum T.rows + 1).size
    tableFits T.numRows T.numCols (lllBitCap T.numRows T.numCols sM) T.rows = true := by
  intro sM
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
  simp only [tableFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hwf.1, fun r hr => ⟨hwf.2 r hr, fun z hz => ?_⟩⟩
  simp only [intFits, decide_eq_true_eq]
  have hz_le : z.natAbs ≤ tableSqNormSum T.rows := by
    have hzz : (z.natAbs : ℤ) ≤ z * z := by
      have : (z.natAbs : ℤ) * (z.natAbs : ℤ) = z * z := by
        rw [← Int.abs_eq_natAbs, abs_mul_abs_self]
      nlinarith [Int.natCast_nonneg z.natAbs]
    have h1 : (z.natAbs : ℤ) ≤
        (T.rows.map fun (row : List ℤ) => (row.map fun x => x * x).sum).sum :=
      hzz.trans ((sq_le_sum_sq_of_mem hz).trans (row_sum_sq_le_table_sum hr))
    unfold tableSqNormSum
    omega
  have hsM_lt : z.natAbs < 2 ^ sM :=
    (Nat.lt_succ_of_le hz_le).trans (Nat.lt_size_self _)
  have hsz : z.natAbs.size ≤ sM := Nat.size_le.mpr hsM_lt
  exact hsz.trans (le_lllBitCap T.numRows T.numCols sM)

@[local fun_prop]
private theorem ratFits_poly {α : Type} {encIn : α ↪ List Bool} {cap : α → ℕ} {q : α → ℚ}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun x => ratFits (cap x) (q x)) encIn encBool := by
  have hbase : ComputableInPolyTime (fun p : ℕ × ℚ => ratFits p.1 p.2)
      (encPair encUnary encRat) encBool := by
    unfold ratFits
    fun_prop
  exact hbase.comp (hcap.prod hq)

@[local fun_prop]
private theorem intFits_poly {α : Type} {encIn : α ↪ List Bool} {cap : α → ℕ} {z : α → ℤ}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hz : ComputableInPolyTime z encIn encIntBin) :
    ComputableInPolyTime (fun x => intFits (cap x) (z x)) encIn encBool := by
  have hbase : ComputableInPolyTime (fun p : ℕ × ℤ => intFits p.1 p.2)
      (encPair encUnary encIntBin) encBool := by
    unfold intFits
    fun_prop
  exact hbase.comp (hcap.prod hz)

@[local fun_prop]
private theorem tableFits_poly {α : Type} {encIn : α ↪ List Bool}
    {n m cap : α → ℕ} {rows : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn Cslib.encIntTable) :
    ComputableInPolyTime (fun x => tableFits (n x) (m x) (cap x) (rows x)) encIn encBool := by
  have hbase : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (List ℤ) => tableFits p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) Cslib.encIntTable) encBool := by
    unfold tableFits
    refine bool_and' (by fun_prop) ?_
    refine allWithInput (snd _ _) ?_
    refine bool_and' (by fun_prop) ?_
    exact allWithInput (snd _ _) (by fun_prop)
  exact hbase.comp (((hn.prod hm).prod hcap).prod hrows)

@[local fun_prop]
private theorem ratTableFits_poly {α : Type} {encIn : α ↪ List Bool}
    {n m cap : α → ℕ} {G : α → List (List ℚ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hG : ComputableInPolyTime G encIn (encList (encList encRat))) :
    ComputableInPolyTime (fun x => ratTableFits (n x) (m x) (cap x) (G x)) encIn encBool := by
  have hbase : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (List ℚ) => ratTableFits p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encList (encList encRat)))
      encBool := by
    unfold ratTableFits
    refine bool_and' (by fun_prop) ?_
    refine allWithInput (snd _ _) ?_
    refine bool_and' (by fun_prop) ?_
    exact allWithInput (snd _ _) (by fun_prop)
  exact hbase.comp (((hn.prod hm).prod hcap).prod hG)

@[local fun_prop]
private theorem guardedRatSum_poly {α : Type} {encIn : α ↪ List Bool}
    {cap : α → ℕ} {qs : α → List ℚ}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hqs : ComputableInPolyTime qs encIn (encList encRat)) :
    ComputableInPolyTime (fun x => guardedRatSum (cap x) (qs x)) encIn encRat := by
  have hbase : ComputableInPolyTime (fun p : ℕ × List ℚ => guardedRatSum p.1 p.2)
      (encPair encUnary (encList encRat)) encRat := by
    unfold guardedRatSum
    have hcapB : PolyBounded (fun p : ℕ × List ℚ => (encPair encUnary (encList encRat) p).length)
        (fun p => 3 * p.1 + 4) := by
      have h1 := (fst encUnary (encList encRat)).polyBounded
      growth_poly
    refine (foldlWith_spec (encP := encUnary) (encA := encRat) (encB := encRat)
      (par := Prod.fst) (list := Prod.snd) (init := fun _ => (0 : ℚ))
      (step := fun cap acc q => let s := acc + q; if ratFits cap s then s else acc)
      (fst _ _) (snd _ _) (const 0) (by fun_prop)
      (fun p _ acc => acc = 0 ∨ ratFits p.1 acc = true)
      (fun _ => Or.inl rfl)
      (fun p _ acc q _ hinv => by
        dsimp only
        split_ifs with h
        · exact Or.inr h
        · exact hinv)
      hcapB
      (fun p _ acc _ hinv => by
        rcases hinv with rfl | h
        · rw [length_encRat]
          simp only [Rat.num_zero, Int.natAbs_zero, Nat.size_zero, Rat.den_zero, Nat.size_one]
          omega
        · exact (length_encRat_of_ratFits h).trans (by omega))).1
  exact hbase.comp (hcap.prod hqs)

@[local fun_prop]
private theorem dotRatList_poly {α : Type} {encIn : α ↪ List Bool}
    {cap : α → ℕ} {u v : α → List ℚ}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hu : ComputableInPolyTime u encIn (encList encRat))
    (hv : ComputableInPolyTime v encIn (encList encRat)) :
    ComputableInPolyTime (fun x => dotRatList (cap x) (u x) (v x)) encIn encRat := by
  have hbase : ComputableInPolyTime
      (fun p : (ℕ × List ℚ) × List ℚ => dotRatList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encRat)) (encList encRat)) encRat := by
    unfold dotRatList
    have hzip : ComputableInPolyTime
        (fun p : (ℕ × List ℚ) × List ℚ => (p.1.2.zip p.2).map fun q => q.1 * q.2)
        (encPair (encPair encUnary (encList encRat)) (encList encRat)) (encList encRat) :=
      mapWithInput (by fun_prop) (by fun_prop)
    fun_prop
  exact hbase.comp ((hcap.prod hu).prod hv)

@[local fun_prop]
private theorem projCoeffList_poly {α : Type} {encIn : α ↪ List Bool}
    {cap : α → ℕ} {g v : α → List ℚ}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hg : ComputableInPolyTime g encIn (encList encRat))
    (hv : ComputableInPolyTime v encIn (encList encRat)) :
    ComputableInPolyTime (fun x => projCoeffList (cap x) (g x) (v x)) encIn encRat := by
  unfold projCoeffList
  fun_prop

@[local fun_prop]
private theorem castRowList_poly {α : Type} {encIn : α ↪ List Bool}
    {r : α → List ℤ} (hr : ComputableInPolyTime r encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => castRowList (r x)) encIn (encList encRat) := by
  have hbase : ComputableInPolyTime castRowList (encList encIntBin) (encList encRat) := by
    unfold castRowList
    exact mapWithInput id' (by fun_prop)
  exact hbase.comp hr

@[local fun_prop]
private theorem gsNewRow_poly {α : Type} {encIn : α ↪ List Bool}
    {m cap t : α → ℕ} {bt : α → List ℚ} {G : α → List (List ℚ)}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hbt : ComputableInPolyTime bt encIn (encList encRat))
    (hG : ComputableInPolyTime G encIn (encList (encList encRat)))
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => gsNewRow (m x) (cap x) (bt x) (G x) (t x))
      encIn (encList encRat) := by
  let encCtx := encPair (encPair (encPair (encPair encUnary encUnary) (encList encRat))
    (encList (encList encRat))) encUnary
  have hbase : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List ℚ) × List (List ℚ)) × ℕ =>
        gsNewRow p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      encCtx (encList encRat) := by
    unfold gsNewRow
    have hm0 : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × List ℚ) × List (List ℚ)) × ℕ => p.1.1.1.1) encCtx encUnary := by
      fun_prop
    refine mapWithInput (unary_range' hm0) ?_
    have hcap1 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℚ) × List (List ℚ)) × ℕ) × ℕ => q.1.1.1.1.2)
        (encPair encCtx encUnary) encUnary := by fun_prop
    have hbt1 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℚ) × List (List ℚ)) × ℕ) × ℕ => q.1.1.1.2)
        (encPair encCtx encUnary) (encList encRat) := by fun_prop
    have hG1 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℚ) × List (List ℚ)) × ℕ) × ℕ => q.1.1.2)
        (encPair encCtx encUnary) (encList (encList encRat)) := by fun_prop
    have ht1 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℚ) × List (List ℚ)) × ℕ) × ℕ => q.1.2)
        (encPair encCtx encUnary) encUnary := by fun_prop
    have hc1 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List ℚ) × List (List ℚ)) × ℕ) × ℕ => q.2)
        (encPair encCtx encUnary) encUnary := snd _ _
    refine rat_sub' (listGetDWithInput hbt1 hc1 0) ?_
    refine guardedRatSum_poly hcap1 ?_
    refine mapWithInput (unary_range' ht1) ?_
    have hcap2 := hcap1.comp (fst (encPair encCtx encUnary) encUnary)
    have hbt2 := hbt1.comp (fst (encPair encCtx encUnary) encUnary)
    have hG2 := hG1.comp (fst (encPair encCtx encUnary) encUnary)
    have hc2 := hc1.comp (fst (encPair encCtx encUnary) encUnary)
    have hj2 : ComputableInPolyTime
        (fun r : (((((ℕ × ℕ) × List ℚ) × List (List ℚ)) × ℕ) × ℕ) × ℕ => r.2)
        (encPair (encPair encCtx encUnary) encUnary) encUnary := snd _ _
    have hGj : ComputableInPolyTime
        (fun r : (((((ℕ × ℕ) × List ℚ) × List (List ℚ)) × ℕ) × ℕ) × ℕ =>
          r.1.1.1.2.getD r.2 [])
        (encPair (encPair encCtx encUnary) encUnary) (encList encRat) :=
      listGetDWithInput hG2 hj2 []
    exact rat_mul' (projCoeffList_poly hcap2 hGj hbt2) (listGetDWithInput hGj hc2 0)
  exact hbase.comp ((((hm.prod hcap).prod hbt).prod hG).prod ht)

private theorem gsRowStep_poly :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × List (List ℤ)) × List (List ℚ)) × ℕ =>
        gsRowStep p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) Cslib.encIntTable)
        (encList (encList encRat))) encUnary)
      (encList (encList encRat)) := by
  let encCtx := encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary)
    Cslib.encIntTable) (encList (encList encRat))) encUnary
  unfold gsRowStep
  have hn : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × List (List ℤ)) × List (List ℚ)) × ℕ => p.1.1.1.1.1)
      encCtx encUnary := by fun_prop
  have hm : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × List (List ℤ)) × List (List ℚ)) × ℕ => p.1.1.1.1.2)
      encCtx encUnary := by fun_prop
  have hcap : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × List (List ℤ)) × List (List ℚ)) × ℕ => p.1.1.1.2)
      encCtx encUnary := by fun_prop
  have hB : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × List (List ℤ)) × List (List ℚ)) × ℕ => p.1.1.2)
      encCtx Cslib.encIntTable := by fun_prop
  have hG : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × List (List ℤ)) × List (List ℚ)) × ℕ => p.1.2)
      encCtx (encList (encList encRat)) := by fun_prop
  have ht : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × List (List ℤ)) × List (List ℚ)) × ℕ => p.2)
      encCtx encUnary := snd _ _
  have hbt : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × List (List ℤ)) × List (List ℚ)) × ℕ =>
        castRowList (p.1.1.2.getD p.2 []))
      encCtx (encList encRat) :=
    castRowList_poly (listGetDWithInput hB ht [])
  have hnewRow : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × List (List ℤ)) × List (List ℚ)) × ℕ =>
        gsNewRow p.1.1.1.1.2 p.1.1.1.2 (castRowList (p.1.1.2.getD p.2 [])) p.1.2 p.2)
      encCtx (encList encRat) :=
    gsNewRow_poly hm hcap hbt hG ht
  have hG' : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × List (List ℤ)) × List (List ℚ)) × ℕ =>
        (List.range p.1.1.1.1.1).map fun i =>
          if i == p.2 then
            gsNewRow p.1.1.1.1.2 p.1.1.1.2 (castRowList (p.1.1.2.getD p.2 [])) p.1.2 p.2
          else p.1.2.getD i [])
      encCtx (encList (encList encRat)) := by
    refine mapWithInput (unary_range' hn) ?_
    exact (unary_beq (snd _ _) (ht.comp (fst _ _))).ite
      (hnewRow.comp (fst _ _)) (listGetDWithInput (hG.comp (fst _ _)) (snd _ _) [])
  exact (ratTableFits_poly hn hm hcap hG').ite hG' hG

private lemma gsRowStep_preserves_inv {n m cap : ℕ} {B : List (List ℤ)} {G : List (List ℚ)}
    (t : ℕ) (hinv : ratTableFits n m cap G = true ∨
      G = List.replicate n (List.replicate m (0 : ℚ))) :
    ratTableFits n m cap (gsRowStep n m cap B G t) = true ∨
      gsRowStep n m cap B G t = List.replicate n (List.replicate m (0 : ℚ)) := by
  unfold gsRowStep; dsimp only
  split_ifs with h
  · exact Or.inl h
  · exact hinv

attribute [local irreducible] gsRowStep

@[local fun_prop]
private theorem gramSchmidtList_poly {α : Type} {encIn : α ↪ List Bool}
    {n m cap : α → ℕ} {B : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hB : ComputableInPolyTime B encIn Cslib.encIntTable) :
    ComputableInPolyTime (fun x => gramSchmidtList (n x) (m x) (cap x) (B x))
      encIn (encList (encList encRat)) := by
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary) Cslib.encIntTable
  have hbase : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (List ℤ) => gramSchmidtList p.1.1.1 p.1.1.2 p.1.2 p.2)
      encP (encList (encList encRat)) := by
    unfold gramSchmidtList
    have hn0 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℤ) => p.1.1.1)
        encP encUnary := by fun_prop
    have hm0 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℤ) => p.1.1.2)
        encP encUnary := by fun_prop
    have hcap0 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List ℤ) => p.1.2)
        encP encUnary := by fun_prop
    have hinitRaw : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × ℕ) × List (List ℤ) => p.2.map castRowList)
        encP (encList (encList encRat)) :=
      mapWithInput (snd _ _) (castRowList_poly (snd _ _))
    have hinitG : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × ℕ) × List (List ℤ) =>
          if ratTableFits p.1.1.1 p.1.1.2 p.1.2 (p.2.map castRowList) then p.2.map castRowList
          else List.replicate p.1.1.1 (List.replicate p.1.1.2 (0 : ℚ)))
        encP (encList (encList encRat)) :=
      (ratTableFits_poly hn0 hm0 hcap0 hinitRaw).ite hinitRaw
        (replicate hn0 (replicate hm0 (const (0 : ℚ))))
    have hnb : PolyBounded (fun p => (encP p).length) (fun p => p.1.1.1) := hn0.polyBounded
    have hmb : PolyBounded (fun p => (encP p).length) (fun p => p.1.1.2) := hm0.polyBounded
    have hcb : PolyBounded (fun p => (encP p).length) (fun p => p.1.2) := hcap0.polyBounded
    have hbound : PolyBounded (fun p => (encP p).length)
        (fun p => p.1.1.1 * (2 * (p.1.1.2 * (2 * (3 * p.1.2 + 4) + 1)) + 1)) :=
      hnb.mul (((PolyBounded.const 2).mul
        (hmb.mul (((PolyBounded.const 2).mul
          (((PolyBounded.const 3).mul hcb).add (PolyBounded.const 4))).add
          (PolyBounded.const 1)))).add (PolyBounded.const 1))
    refine (foldlWith_spec (encP := encP) (encA := encUnary) (encB := encList (encList encRat))
      (par := id) (list := fun p => List.range p.1.1.1)
      (init := fun p =>
        if ratTableFits p.1.1.1 p.1.1.2 p.1.2 (p.2.map castRowList) then p.2.map castRowList
        else List.replicate p.1.1.1 (List.replicate p.1.1.2 (0 : ℚ)))
      (step := fun p G t => gsRowStep p.1.1.1 p.1.1.2 p.1.2 p.2 G t)
      id' (unary_range' hn0) hinitG gsRowStep_poly
      (fun p _ G => ratTableFits p.1.1.1 p.1.1.2 p.1.2 G = true ∨
        G = List.replicate p.1.1.1 (List.replicate p.1.1.2 (0 : ℚ)))
      (fun p => by split_ifs with h <;> simp [h])
      (fun _ _ _ t _ hinv => gsRowStep_preserves_inv t hinv)
      hbound
      (fun p _ G _ hinv => by
        rcases hinv with h | rfl
        · exact length_encRatTable_of_ratTableFits h
        · exact length_encRatTable_replicate_zero _ _ _)).1
  exact hbase.comp (((hn.prod hm).prod hcap).prod hB)

@[local fun_prop]
private theorem roundRat_poly {α : Type} {encIn : α ↪ List Bool} {q : α → ℚ}
    (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun x => roundRat (q x)) encIn encIntBin := by
  have hbase : ComputableInPolyTime roundRat encRat encIntBin := by
    unfold roundRat
    fun_prop
  exact hbase.comp hq

@[local fun_prop]
private theorem subRowList_poly {α : Type} {encIn : α ↪ List Bool}
    {n m i j : α → ℕ} {B : α → List (List ℤ)} {r : α → ℤ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hB : ComputableInPolyTime B encIn Cslib.encIntTable)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hr : ComputableInPolyTime r encIn encIntBin) :
    ComputableInPolyTime (fun x => subRowList (n x) (m x) (B x) (i x) (j x) (r x))
      encIn Cslib.encIntTable := by
  let encP := encPair (encPair (encPair (encPair (encPair encUnary encUnary) Cslib.encIntTable)
    encUnary) encUnary) encIntBin
  have hbase : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List ℤ)) × ℕ) × ℕ) × ℤ =>
        subRowList p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      encP Cslib.encIntTable := by
    unfold subRowList
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    refine (unary_beq (snd _ _) (by fun_prop)).ite ?_ (by fun_prop)
    exact mapWithInput (unary_range' (by fun_prop)) (by fun_prop)
  exact hbase.comp (((((hn.prod hm).prod hB).prod hi).prod hj).prod hr)

@[local fun_prop]
private theorem reduceStepList_poly {α : Type} {encIn : α ↪ List Bool}
    {n m cap i j : α → ℕ} {G : α → List (List ℚ)} {B : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hG : ComputableInPolyTime G encIn (encList (encList encRat)))
    (hB : ComputableInPolyTime B encIn Cslib.encIntTable)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => reduceStepList (n x) (m x) (cap x) (G x) (B x) (i x) (j x))
      encIn Cslib.encIntTable := by
  unfold reduceStepList
  have hB' : ComputableInPolyTime
      (fun x => subRowList (n x) (m x) (B x) (i x) (j x)
        (roundRat (projCoeffList (cap x) ((G x).getD (j x) [])
          (castRowList ((B x).getD (i x) [])))))
      encIn Cslib.encIntTable :=
    subRowList_poly hn hm hB hi hj
      (roundRat_poly (projCoeffList_poly hcap (listGetDWithInput hG hj [])
        (castRowList_poly (listGetDWithInput hB hi []))))
  exact (tableFits_poly hn hm hcap hB').ite hB' hB

@[local fun_prop]
private theorem reduceRowList_poly {α : Type} {encIn : α ↪ List Bool}
    {n m cap i t : α → ℕ} {G : α → List (List ℚ)} {B : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hG : ComputableInPolyTime G encIn (encList (encList encRat)))
    (hi : ComputableInPolyTime i encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hB : ComputableInPolyTime B encIn Cslib.encIntTable) :
    ComputableInPolyTime (fun x => reduceRowList (n x) (m x) (cap x) (G x) (i x) (t x) (B x))
      encIn Cslib.encIntTable := by
  let encP := encPair (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary)
    (encList (encList encRat))) encUnary) encUnary) Cslib.encIntTable
  have hbase : ComputableInPolyTime
      (fun p : (((((ℕ × ℕ) × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ) =>
        reduceRowList p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      encP Cslib.encIntTable := by
    unfold reduceRowList
    have hn0 : ComputableInPolyTime (fun p => p.1.1.1.1.1.1) encP encUnary := by fun_prop
    have hm0 : ComputableInPolyTime (fun p => p.1.1.1.1.1.2) encP encUnary := by fun_prop
    have hc0 : ComputableInPolyTime (fun p => p.1.1.1.1.2) encP encUnary := by fun_prop
    have hG0 : ComputableInPolyTime (fun p => p.1.1.1.2) encP (encList (encList encRat)) := by
      fun_prop
    have hi0 : ComputableInPolyTime (fun p => p.1.1.2) encP encUnary := by fun_prop
    have ht0 : ComputableInPolyTime (fun p => p.1.2) encP encUnary := by fun_prop
    have hnb : PolyBounded (fun p => (encP p).length) (fun p => p.1.1.1.1.1.1) := hn0.polyBounded
    have hmb : PolyBounded (fun p => (encP p).length) (fun p => p.1.1.1.1.1.2) := hm0.polyBounded
    have hcb : PolyBounded (fun p => (encP p).length) (fun p => p.1.1.1.1.2) := hc0.polyBounded
    have hBb : PolyBounded (fun p => (encP p).length) (fun p => (Cslib.encIntTable p.2).length) :=
      (snd _ _).polyBounded_length
    have hbound : PolyBounded (fun p => (encP p).length)
        (fun p => (Cslib.encIntTable p.2).length +
          p.1.1.1.1.1.1 * (2 * (p.1.1.1.1.1.2 * (2 * (p.1.1.1.1.2 + 1) + 1)) + 1)) :=
      hBb.add (hnb.mul (((PolyBounded.const 2).mul
        (hmb.mul (((PolyBounded.const 2).mul (hcb.add (PolyBounded.const 1))).add
          (PolyBounded.const 1)))).add (PolyBounded.const 1)))
    have hstep : ComputableInPolyTime
        (fun q : (((((((ℕ × ℕ) × ℕ) × List (List ℚ)) × ℕ) × ℕ) × List (List ℤ)) ×
            List (List ℤ)) × ℕ =>
          reduceStepList q.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2
            q.1.2 q.1.1.1.1.2 (q.1.1.1.2 - 1 - q.2))
        (encPair (encPair encP Cslib.encIntTable) encUnary) Cslib.encIntTable := by
      have hp := (fst encP Cslib.encIntTable).comp (fst (encPair encP Cslib.encIntTable) encUnary)
      have hcur := (snd encP Cslib.encIntTable).comp (fst (encPair encP Cslib.encIntTable) encUnary)
      exact reduceStepList_poly (hn0.comp hp) (hm0.comp hp) (hc0.comp hp) (hG0.comp hp) hcur
        (hi0.comp hp) (unary_sub' (unary_sub' (ht0.comp hp) (const 1)) (snd _ _))
    refine (foldlWith_spec (encP := encP) (encA := encUnary) (encB := Cslib.encIntTable)
      (par := id) (list := fun p => List.range p.1.2) (init := fun p => p.2)
      (step := fun p cur step =>
        reduceStepList p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 cur
          p.1.1.2 (p.1.2 - 1 - step))
      id' (unary_range' ht0) (snd _ _) hstep
      (fun p _ cur => cur = p.2 ∨ tableFits p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 cur = true)
      (fun _ => Or.inl rfl)
      (fun p _ cur step _ hinv => by
        unfold reduceStepList; dsimp only
        split_ifs with h
        · exact Or.inr h
        · exact hinv)
      hbound
      (fun p _ cur _ hinv => by
        rcases hinv with rfl | h
        · exact Nat.le_add_right _ _
        · exact (length_encIntTable_of_tableFits h).trans (Nat.le_add_left _ _))).1
  exact hbase.comp ((((((hn.prod hm).prod hcap).prod hG).prod hi).prod ht).prod hB)

@[local fun_prop]
private theorem swapRowsList_poly {α : Type} {encIn : α ↪ List Bool}
    {n i j : α → ℕ} {B : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hB : ComputableInPolyTime B encIn Cslib.encIntTable)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => swapRowsList (n x) (B x) (i x) (j x))
      encIn Cslib.encIntTable := by
  let encP := encPair (encPair (encPair encUnary Cslib.encIntTable) encUnary) encUnary
  have hbase : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × ℕ) × ℕ => swapRowsList p.1.1.1 p.1.1.2 p.1.2 p.2)
      encP Cslib.encIntTable := by
    unfold swapRowsList
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    exact (unary_beq (snd _ _) (by fun_prop)).ite (by fun_prop)
      ((unary_beq (snd _ _) (by fun_prop)).ite (by fun_prop) (by fun_prop))
  exact hbase.comp (((hn.prod hB).prod hi).prod hj)

@[local fun_prop]
private theorem exchangeCondList_poly {α : Type} {encIn : α ↪ List Bool}
    {cap i j : α → ℕ} {G : α → List (List ℚ)} {B : α → List (List ℤ)}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hG : ComputableInPolyTime G encIn (encList (encList encRat)))
    (hB : ComputableInPolyTime B encIn Cslib.encIntTable)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => exchangeCondList (cap x) (G x) (B x) (i x) (j x))
      encIn encBool := by
  unfold exchangeCondList
  have hgi := listGetDWithInput hG hi []
  have hgj := listGetDWithInput hG hj []
  have hni := dotRatList_poly hcap hgi hgi
  have hnj := dotRatList_poly hcap hgj hgj
  have hmu := projCoeffList_poly hcap hgi (castRowList_poly (listGetDWithInput hB hj []))
  exact rat_le' (rat_mul' (const (3 / 4 : ℚ)) hni) (rat_add' hnj (rat_mul' (rat_mul' hmu hmu) hni))

private theorem lllStepList_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List ℤ) × ℕ) =>
        lllStepList p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encPair Cslib.encIntTable encUnary))
      (encPair Cslib.encIntTable encUnary) := by
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary)
    (encPair Cslib.encIntTable encUnary)
  unfold lllStepList
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (List (List ℤ) × ℕ) => p.1.1.1)
      encP encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (List (List ℤ) × ℕ) => p.1.1.2)
      encP encUnary := by fun_prop
  have hcap : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (List (List ℤ) × ℕ) => p.1.2)
      encP encUnary := by fun_prop
  have hB : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (List (List ℤ) × ℕ) => p.2.1)
      encP Cslib.encIntTable := by fun_prop
  have hk : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (List (List ℤ) × ℕ) => p.2.2)
      encP encUnary := by fun_prop
  have hk1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (List (List ℤ) × ℕ) => p.2.2 - 1)
      encP encUnary := unary_sub' hk (const 1)
  have hG := gramSchmidtList_poly hn hm hcap hB
  have hB₁ := reduceStepList_poly hn hm hcap hG hB hk hk1
  have hcase2 := (reduceRowList_poly hn hm hcap hG hk hk1 hB₁).prod (unary_add' hk (const 1))
  have hcase1 := (swapRowsList_poly hn hB₁ hk1 hk).prod hk1
  have hbranch := (exchangeCondList_poly hcap hG hB₁ hk1 hk).ite hcase2 hcase1
  have hres := (unary_lt' hk hn).ite' ((unary_beq hk (const 0)).ite (hB.prod (const 1)) hbranch)
    (snd _ _)
  refine hres.of_enc_eq fun p => congrArg (encPair Cslib.encIntTable encUnary) ?_
  simp only [decide_eq_true_eq]

attribute [local irreducible] lllStepList

@[local fun_prop]
private theorem tableSqNormSum_poly {α : Type} {encIn : α ↪ List Bool}
    {rows : α → List (List ℤ)}
    (hrows : ComputableInPolyTime rows encIn Cslib.encIntTable) :
    ComputableInPolyTime (fun x => tableSqNormSum (rows x)) encIn encNat := by
  have hbase : ComputableInPolyTime tableSqNormSum Cslib.encIntTable encNat := by
    unfold tableSqNormSum
    have hrowSq : ComputableInPolyTime
        (fun rows : List (List ℤ) => rows.map fun (r : List ℤ) => (r.map fun z => z * z).sum)
        Cslib.encIntTable (encList encIntBin) := by
      refine mapWithInput id' ?_
      have hsq : ComputableInPolyTime
          (fun p : List (List ℤ) × List ℤ => p.2.map fun z => z * z)
          (encPair Cslib.encIntTable (encList encIntBin)) (encList encIntBin) :=
        mapWithInput (snd _ _) (intBin_mul' (snd _ _) (snd _ _))
      exact intBin_sum.comp hsq
    exact intBin_toNat.comp (intBin_sum.comp hrowSq)
  exact hbase.comp hrows

@[local fun_prop]
private theorem lllBitCap_poly {α : Type} {encIn : α ↪ List Bool}
    {n m sM : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hsM : ComputableInPolyTime sM encIn encUnary) :
    ComputableInPolyTime (fun x => lllBitCap (n x) (m x) (sM x)) encIn encUnary := by
  have heq : (fun x => lllBitCap (n x) (m x) (sM x)) =
      fun x => 6 * (n x + 1) * (n x + 1) * (sM x + 2) + m x + 32 :=
    funext fun x => lllBitCap_eq (n x) (m x) (sM x)
  rw [heq]
  fun_prop

attribute [local irreducible] tableSqNormSum lllBitCap

private def lllWfCond (T : IntTable) : Bool :=
  decide (T.rows.length = T.numRows) && T.rows.all (fun r => decide (r.length = T.numCols))

private def lllSMOf (T : IntTable) : ℕ :=
  (tableSqNormSum T.rows + 1).size

private def lllCapOf (T : IntTable) : ℕ :=
  lllBitCap T.numRows T.numCols (lllSMOf T)

private def lllFuelOf (T : IntTable) : ℕ :=
  if lllWfCond T then T.numRows + 2 * (3 * (lllSMOf T + 1) * (T.numRows * T.numRows) + 1) else 0

private theorem lllWfCond_poly : ComputableInPolyTime lllWfCond IntTable.enc encBool := by
  unfold lllWfCond
  have hnr : ComputableInPolyTime (fun T : IntTable => T.numRows) IntTable.enc encUnary := by
    fun_prop
  have hnc : ComputableInPolyTime (fun T : IntTable => T.numCols) IntTable.enc encUnary := by
    fun_prop
  have hrw : ComputableInPolyTime (fun T : IntTable => T.rows) IntTable.enc Cslib.encIntTable := by
    fun_prop
  have h1 : ComputableInPolyTime (fun T : IntTable => decide (T.rows.length = T.numRows))
      IntTable.enc encBool :=
    (unary_beq ((length_list (encList encIntBin)).comp hrw) hnr).of_enc_eq fun T =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  have h2 : ComputableInPolyTime
      (fun p : IntTable × List ℤ => decide (p.2.length = p.1.numCols))
      (encPair IntTable.enc (encList encIntBin)) encBool :=
    (unary_beq ((length_list encIntBin).comp (snd _ _)) (hnc.comp (fst _ _))).of_enc_eq fun p =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  exact bool_and' h1 (allWithInput hrw h2)

private theorem lllSMOf_poly : ComputableInPolyTime lllSMOf IntTable.enc encUnary := by
  unfold lllSMOf
  have hrw : ComputableInPolyTime (fun T : IntTable => T.rows) IntTable.enc Cslib.encIntTable := by
    fun_prop
  exact binary_size.comp (binary_add' (tableSqNormSum_poly hrw) (const 1))

private theorem lllCapOf_poly : ComputableInPolyTime lllCapOf IntTable.enc encUnary := by
  unfold lllCapOf
  have hnr : ComputableInPolyTime (fun T : IntTable => T.numRows) IntTable.enc encUnary := by
    fun_prop
  have hnc : ComputableInPolyTime (fun T : IntTable => T.numCols) IntTable.enc encUnary := by
    fun_prop
  exact lllBitCap_poly hnr hnc lllSMOf_poly

private theorem lllFuelOf_poly : ComputableInPolyTime lllFuelOf IntTable.enc encUnary := by
  unfold lllFuelOf
  have hnr : ComputableInPolyTime (fun T : IntTable => T.numRows) IntTable.enc encUnary := by
    fun_prop
  have hpos : ComputableInPolyTime
      (fun T : IntTable => T.numRows + 2 * (3 * (lllSMOf T + 1) * (T.numRows * T.numRows) + 1))
      IntTable.enc encUnary :=
    unary_add' hnr (unary_mul' (const 2)
      (unary_add' (unary_mul' (unary_mul' (const 3) (unary_add' lllSMOf_poly (const 1)))
        (unary_mul' hnr hnr)) (const 1)))
  exact lllWfCond_poly.ite hpos (const 0)

attribute [local irreducible] lllWfCond lllSMOf lllCapOf lllFuelOf

private theorem lllIntTable_iter_poly :
    ComputableInPolyTime
      (fun T : IntTable =>
        (lllStepList T.numRows T.numCols (lllCapOf T))^[lllFuelOf T] (T.rows, 0))
      IntTable.enc (encPair Cslib.encIntTable encUnary) := by
  have hnr : ComputableInPolyTime (fun T : IntTable => T.numRows) IntTable.enc encUnary := by
    fun_prop
  have hnc : ComputableInPolyTime (fun T : IntTable => T.numCols) IntTable.enc encUnary := by
    fun_prop
  have hrw : ComputableInPolyTime (fun T : IntTable => T.rows) IntTable.enc Cslib.encIntTable := by
    fun_prop
  have hpar_poly : ComputableInPolyTime (fun T : IntTable => ((T.numRows, T.numCols), lllCapOf T))
      IntTable.enc (encPair (encPair encUnary encUnary) encUnary) :=
    (hnr.prod hnc).prod lllCapOf_poly
  have hinit_poly : ComputableInPolyTime (fun T : IntTable => (T.rows, 0))
      IntTable.enc (encPair Cslib.encIntTable encUnary) :=
    hrw.prod (const 0)
  have hnb : PolyBounded (fun T => (IntTable.enc T).length) (fun T => T.numRows) :=
    hnr.polyBounded
  have hmb : PolyBounded (fun T => (IntTable.enc T).length) (fun T => T.numCols) :=
    hnc.polyBounded
  have hcb : PolyBounded (fun T => (IntTable.enc T).length) lllCapOf := lllCapOf_poly.polyBounded
  have hRb : PolyBounded (fun T => (IntTable.enc T).length)
      (fun T => (Cslib.encIntTable T.rows).length) := hrw.polyBounded_length
  let boundFn : IntTable → ℕ := fun T =>
    2 * ((Cslib.encIntTable T.rows).length +
      T.numRows * (2 * (T.numCols * (2 * (lllCapOf T + 1) + 1)) + 1)) + 1 + T.numRows
  have hbound : PolyBounded (fun T => (IntTable.enc T).length) boundFn :=
    ((((PolyBounded.const 2).mul
      (hRb.add (hnb.mul (((PolyBounded.const 2).mul
        (hmb.mul (((PolyBounded.const 2).mul (hcb.add (PolyBounded.const 1))).add
          (PolyBounded.const 1)))).add (PolyBounded.const 1))))).add
      (PolyBounded.const 1)).add hnb)
  have hstates : ∀ (T : IntTable) (i : ℕ), i ≤ lllFuelOf T →
      ((encPair Cslib.encIntTable encUnary)
        ((lllStepList T.numRows T.numCols (lllCapOf T))^[i] (T.rows, 0))).length ≤
        boundFn T := by
    intro T i hi
    by_cases hwf : lllWfCond T = true
    · have hwf' : (decide (T.rows.length = T.numRows) &&
          T.rows.all (fun r => decide (r.length = T.numCols))) = true := by
        unfold lllWfCond at hwf; exact hwf
      have hinitFits : tableFits T.numRows T.numCols (lllCapOf T) T.rows = true := by
        unfold lllCapOf lllSMOf
        exact tableFits_init_of_wellFormed hwf'
      have hfit := tableFits_iterate_lllStepList hinitFits i
      rw [length_encPair, encUnary_apply, List.length_replicate]
      have hlen1 := length_encIntTable_of_tableFits hfit.1
      have hlen2 := hfit.2
      dsimp only [boundFn]
      omega
    · have hfuel0 : lllFuelOf T = 0 := by unfold lllFuelOf; simp [hwf]
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [Function.iterate_zero, id_eq, length_encPair, encUnary_apply,
        List.length_replicate]
      dsimp only [boundFn]
      omega
  exact iterateWith
    (encIn := IntTable.enc)
    (encPar := encPair (encPair encUnary encUnary) encUnary)
    (encState := encPair Cslib.encIntTable encUnary)
    (par := fun T : IntTable => ((T.numRows, T.numCols), lllCapOf T))
    (count := lllFuelOf)
    (init := fun T : IntTable => (T.rows, 0))
    (step := fun p st => lllStepList p.1.1 p.1.2 p.2 st)
    hpar_poly lllFuelOf_poly hinit_poly lllStepList_poly hbound hstates

/-- `lllIntTable` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem lllIntTable_computableInPolyTime :
    ComputableInPolyTime lllIntTable IntTable.enc IntTable.enc := by
  have hnr : ComputableInPolyTime (fun T : IntTable => T.numRows) IntTable.enc encUnary := by
    fun_prop
  have hnc : ComputableInPolyTime (fun T : IntTable => T.numCols) IntTable.enc encUnary := by
    fun_prop
  have hrows' : ComputableInPolyTime
      (fun T : IntTable =>
        ((lllStepList T.numRows T.numCols (lllCapOf T))^[lllFuelOf T] (T.rows, 0)).1)
      IntTable.enc Cslib.encIntTable :=
    (fst Cslib.encIntTable encUnary).comp lllIntTable_iter_poly
  have hmk : ComputableInPolyTime
      (fun T : IntTable =>
        Cslib.RowTable.mk T.numRows T.numCols
          (((lllStepList T.numRows T.numCols (lllCapOf T))^[lllFuelOf T] (T.rows, 0)).1))
      IntTable.enc IntTable.enc := by
    fun_prop
  have hmain : ComputableInPolyTime
      (fun T : IntTable =>
        if lllWfCond T then
          ⟨T.numRows, T.numCols,
            ((lllStepList T.numRows T.numCols (lllCapOf T))^[lllFuelOf T] (T.rows, 0)).1⟩
        else T)
      IntTable.enc IntTable.enc :=
    lllWfCond_poly.ite hmk id'
  refine hmain.of_enc_eq fun T => congrArg IntTable.enc ?_
  by_cases h : lllWfCond T = true
  · have h' : (decide (T.rows.length = T.numRows) &&
        T.rows.all (fun r => decide (r.length = T.numCols))) = true := by
      unfold lllWfCond at h; exact h
    unfold lllIntTable lllFuelOf lllCapOf lllSMOf
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ (decide (T.rows.length = T.numRows) &&
        T.rows.all (fun r => decide (r.length = T.numCols))) = true := by
      unfold lllWfCond at h; exact h
    unfold lllIntTable
    simp only [h, h', Bool.false_eq_true, ↓reduceIte]

/-- `dotIntList` is computable in polynomial time. -/
@[fun_prop]
theorem dotIntList_poly {α : Type} {encIn : α ↪ List Bool}
    {u v : α → List ℤ}
    (hu : ComputableInPolyTime u encIn (encList encIntBin))
    (hv : ComputableInPolyTime v encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => dotIntList (u x) (v x)) encIn encIntBin := by
  have hbase : ComputableInPolyTime (fun p : List ℤ × List ℤ => dotIntList p.1 p.2)
      (encPair (encList encIntBin) (encList encIntBin)) encIntBin := by
    unfold dotIntList
    have hmul : ComputableInPolyTime
        (fun p : List ℤ × List ℤ => (p.1.zip p.2).map fun q => q.1 * q.2)
        (encPair (encList encIntBin) (encList encIntBin)) (encList encIntBin) :=
      mapWithInput (by fun_prop) (by fun_prop)
    exact intBin_sum.comp hmul
  exact hbase.comp (hu.prod hv)

private lemma rowDenomProd_le_two_pow_length (row : List ℚ) :
    rowDenomProd row ≤ 2 ^ (encList encRat row).length := by
  unfold rowDenomProd
  suffices ∀ (l : List ℚ) (acc : ℕ),
      l.foldl (fun a q => a * q.den) acc ≤ acc * 2 ^ (encList encRat l).length by
    simpa using this row 1
  intro l
  induction l with
  | nil => intro acc; simp
  | cons q l ih =>
    intro acc
    simp only [List.foldl_cons, encList_cons, List.length_append, length_frame]
    have hq : q.den ≤ 2 ^ (encRat q).length := (den_lt_two_pow_length_encRat q).le
    have hpow : 2 ^ (encRat q).length ≤ 2 ^ (2 * (encRat q).length + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc l.foldl (fun a q' => a * q'.den) (acc * q.den)
        ≤ (acc * q.den) * 2 ^ (encList encRat l).length := ih _
      _ ≤ (acc * 2 ^ (2 * (encRat q).length + 1)) * 2 ^ (encList encRat l).length :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hq.trans hpow))
      _ = acc * 2 ^ (2 * (encRat q).length + 1 + (encList encRat l).length) := by
          rw [Nat.mul_assoc, ← Nat.pow_add]

@[local fun_prop]
private theorem rowDenomProd_poly' {α : Type} {encIn : α ↪ List Bool} {r : α → List ℚ}
    (hr : ComputableInPolyTime r encIn (encList encRat)) :
    ComputableInPolyTime (fun a => rowDenomProd (r a)) encIn encNat := by
  have hbase : ComputableInPolyTime rowDenomProd (encList encRat) encNat := by
    unfold rowDenomProd
    refine (foldlWith_spec (encP := encBool) (encA := encRat) (encB := encNat)
      (par := fun _ => false) (list := fun row => row) (init := fun _ => 1)
      (step := fun _ acc q => acc * q.den)
      (const false) id' (const 1)
      (binary_mul' ((snd _ _).comp (fst _ _)) (rat_den.comp (snd _ _)))
      (fun _ consumed acc => acc ≤ 2 ^ (encList encRat consumed).length)
      (fun _ => Nat.one_le_two_pow)
      (fun _ consumed state value _ hinv => by
        have hval : value.den ≤ 2 ^ (encRat value).length :=
          (den_lt_two_pow_length_encRat value).le
        have hlen : (encList encRat (consumed ++ [value])).length =
            (encList encRat consumed).length + (2 * (encRat value).length + 1) := by
          rw [encList_append, List.length_append, encList_cons, encList_nil,
            List.append_nil, length_frame]
        rw [hlen]
        have hpow : 2 ^ ((encList encRat consumed).length + (encRat value).length) ≤
            2 ^ ((encList encRat consumed).length + (2 * (encRat value).length + 1)) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact (Nat.mul_le_mul hinv hval).trans (by rw [← Nat.pow_add]; exact hpow))
      (size := fun row => (encList encRat row).length + 1)
      (PolyBounded.self.add (PolyBounded.const 1))
      (fun row consumed state hpre hinv => by
        obtain ⟨rest, rfl⟩ := hpre
        have hpre_len : (encList encRat consumed).length ≤
            (encList encRat (consumed ++ rest)).length := by
          simp only [encList_append, List.length_append, Nat.le_add_right]
        have hlt : state < 2 ^ ((encList encRat (consumed ++ rest)).length + 1) :=
          (hinv.trans (Nat.pow_le_pow_right (by omega) hpre_len)).trans_lt
            (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
        have hsize : state.size ≤ (encList encRat (consumed ++ rest)).length + 1 :=
          Nat.size_le.mpr hlt
        simpa only [encNat_apply, Nat.size_eq_bits_len] using hsize)).1
  exact hbase.comp hr

/-- `globalDenomProd` is computable in polynomial time. -/
@[fun_prop]
theorem globalDenomProd_computableInPolyTime :
    ComputableInPolyTime globalDenomProd RatTable.enc encNat := by
  unfold globalDenomProd
  have hrows : ComputableInPolyTime (fun M : RatTable => M.rows)
      RatTable.enc (encList (encList encRat)) := by fun_prop
  have hrows_len : PolyBounded (fun M => (RatTable.enc M).length)
      (fun M => (encList (encList encRat) M.rows).length + 1) :=
    hrows.polyBounded_length.add (PolyBounded.const 1)
  refine (foldlWith_spec (encP := encBool) (encA := encList encRat) (encB := encNat)
    (par := fun _ => false) (list := fun M : RatTable => M.rows) (init := fun _ => 1)
    (step := fun _ acc r => acc * rowDenomProd r)
    (const false) hrows (const 1)
    (binary_mul' ((snd _ _).comp (fst _ _)) (rowDenomProd_poly' (snd _ _)))
    (fun _ consumed acc => acc ≤ 2 ^ (encList (encList encRat) consumed).length)
    (fun _ => Nat.one_le_two_pow)
    (fun _ consumed state value _ hinv => by
      have hval := rowDenomProd_le_two_pow_length value
      have hlen : (encList (encList encRat) (consumed ++ [value])).length =
          (encList (encList encRat) consumed).length +
            (2 * (encList encRat value).length + 1) := by
        rw [encList_append, List.length_append, encList_cons, encList_nil,
          List.append_nil, length_frame]
      rw [hlen]
      have hpow : 2 ^ ((encList (encList encRat) consumed).length +
            (encList encRat value).length) ≤
          2 ^ ((encList (encList encRat) consumed).length +
            (2 * (encList encRat value).length + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact (Nat.mul_le_mul hinv hval).trans (by rw [← Nat.pow_add]; exact hpow))
    hrows_len
    (fun M consumed state hpre hinv => by
      obtain ⟨rest, hrest⟩ := hpre
      have hpre_len : (encList (encList encRat) consumed).length ≤
          (encList (encList encRat) M.rows).length := by
        rw [← hrest, encList_append, List.length_append]
        exact Nat.le_add_right _ _
      have hlt : state < 2 ^ ((encList (encList encRat) M.rows).length + 1) :=
        (hinv.trans (Nat.pow_le_pow_right (by omega) hpre_len)).trans_lt
          (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
      have hsize : state.size ≤ (encList (encList encRat) M.rows).length + 1 :=
        Nat.size_le.mpr hlt
      simpa only [encNat_apply, Nat.size_eq_bits_len] using hsize)).1

/-- `scaleRatTable` is computable in polynomial time. -/
@[fun_prop]
theorem scaleRatTable_computableInPolyTime :
    ComputableInPolyTime scaleRatTable RatTable.enc IntTable.enc := by
  unfold scaleRatTable Cslib.RowTable.tabulate
  have hent : ComputableInPolyTime
      (fun p : (RatTable × ℕ) × ℕ => (p.1.1.entry p.1.2 p.2))
      (encPair (encPair RatTable.enc encUnary) encUnary) encRat := by
    unfold Cslib.RowTable.entry
    fun_prop
  have hcell : ComputableInPolyTime
      (fun p : (RatTable × ℕ) × ℕ =>
        let D := globalDenomProd p.1.1
        let q := p.1.1.entry p.1.2 p.2
        q.num * Int.ofNat (D / q.den))
      (encPair (encPair RatTable.enc encUnary) encUnary) encIntBin := by
    have hD : ComputableInPolyTime (fun p : (RatTable × ℕ) × ℕ => globalDenomProd p.1.1)
        (encPair (encPair RatTable.enc encUnary) encUnary) encNat :=
      globalDenomProd_computableInPolyTime.comp ((fst _ _).comp (fst _ _))
    have hdiv : ComputableInPolyTime
        (fun p : (RatTable × ℕ) × ℕ => globalDenomProd p.1.1 / (p.1.1.entry p.1.2 p.2).den)
        (encPair (encPair RatTable.enc encUnary) encUnary) encNat :=
      binary_div' hD (rat_den.comp hent)
    exact intBin_mul' (rat_num.comp hent) (intBin_natCast.comp hdiv)
  have hrows : ComputableInPolyTime
      (fun M : RatTable =>
        (List.range M.numRows).map fun i => (List.range M.numCols).map fun j =>
          let D := globalDenomProd M
          let q := M.entry i j
          q.num * Int.ofNat (D / q.den))
      RatTable.enc Cslib.encIntTable := by
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    exact mapWithInput (unary_range' (by fun_prop)) hcell
  have hres : ComputableInPolyTime
      (fun M : RatTable =>
        Cslib.RowTable.mk M.numRows M.numCols
          ((List.range M.numRows).map fun i => (List.range M.numCols).map fun j =>
            let D := globalDenomProd M
            let q := M.entry i j
            q.num * Int.ofNat (D / q.den)))
      RatTable.enc IntTable.enc := by fun_prop
  exact hres.of_enc_eq fun _ => rfl

/-- `lllGapSVPIntDecider` is computable in polynomial time. -/
@[fun_prop]
theorem lllGapSVPIntDecider_computableInPolyTime :
    ComputableInPolyTime lllGapSVPIntDecider (encPair IntTable.enc encRat) encBool := by
  unfold lllGapSVPIntDecider
  have hpow2 : ComputableInPolyTime
      (fun inp : IntTable × ℚ => ((2 ^ (inp.1.numRows - 1) : ℕ) : ℚ))
      (encPair IntTable.enc encRat) encRat :=
    rat_natCast.comp (binary_two_pow.comp (by fun_prop))
  have hdot : ComputableInPolyTime
      (fun inp : IntTable × ℚ =>
        ((dotIntList ((lllIntTable inp.1).rows.getD 0 [])
          ((lllIntTable inp.1).rows.getD 0 []) : ℤ) : ℚ))
      (encPair IntTable.enc encRat) encRat := by
    have hv : ComputableInPolyTime
        (fun inp : IntTable × ℚ => (lllIntTable inp.1).rows.getD 0 [])
        (encPair IntTable.enc encRat) (encList encIntBin) := by fun_prop
    exact rat_intCast.comp (dotIntList_poly hv hv)
  have hr2 : ComputableInPolyTime (fun inp : IntTable × ℚ => inp.2 ^ 2)
      (encPair IntTable.enc encRat) encRat :=
    rat_pow' (snd _ _) (const 2)
  have hcmp : ComputableInPolyTime
      (fun inp : IntTable × ℚ =>
        decide ((dotIntList ((lllIntTable inp.1).rows.getD 0 [])
          ((lllIntTable inp.1).rows.getD 0 []) : ℚ) ≤
          ((2 ^ (inp.1.numRows - 1) : ℕ) : ℚ) * inp.2 ^ 2))
      (encPair IntTable.enc encRat) encBool :=
    rat_le' hdot (rat_mul' hpow2 hr2)
  exact (bool_or' (by fun_prop) (by fun_prop)).ite (const false) hcmp

/-- `lllGapSVPDecider` is computable in polynomial time (Theorem 5 complexity). -/
@[fun_prop]
theorem lllGapSVPDecider_computableInPolyTime :
    ComputableInPolyTime lllGapSVPDecider (encPair RatTable.enc encRat) encBool := by
  unfold lllGapSVPDecider
  have harg : ComputableInPolyTime
      (fun inp : RatTable × ℚ => (scaleRatTable inp.1, (globalDenomProd inp.1 : ℚ) * inp.2))
      (encPair RatTable.enc encRat) (encPair IntTable.enc encRat) := by
    have hD : ComputableInPolyTime (fun inp : RatTable × ℚ => (globalDenomProd inp.1 : ℚ))
        (encPair RatTable.enc encRat) encRat :=
      rat_natCast.comp (globalDenomProd_computableInPolyTime.comp (fst _ _))
    exact (scaleRatTable_computableInPolyTime.comp (fst _ _)).prod (rat_mul' hD (snd _ _))
  exact (bool_or' (by fun_prop) (by fun_prop)).ite (const false)
    (lllGapSVPIntDecider_computableInPolyTime.comp harg)

end PolyTimeProofs

end Papers.lipics_itcs_2023_98
