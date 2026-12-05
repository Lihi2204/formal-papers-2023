module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01804.LenstraEuclid
public import Papers.arxiv_2312_01804.LenstraGeo
public import Papers.arxiv_2312_01804.LenstraLLL
public import Papers.arxiv_2312_01804.LenstraLinAlgOps
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable Clamped Lenstra ILP Solver Definitions and Core Helper Specifications

This module defines the executable worklist-stack fixed-dimension ILP decider `lenstraDecider`
together with its helper routines (`sysSizeOk`, `checkIntPoint`, `checkRatPoint`,
`incrTuplesClamped`, `enumVertices`, `findMaxSimplex`, `clearRowDenClamped`, `commonDenClamped`,
`substituteSlice`, `solveOneVar`, `lenstraExpandNode`, `lenstraWorklistStep`) and proves the
algebraic correctness lemmas for vertex enumeration, maximum-determinant simplex selection,
unimodular hyperplane slicing, and the 1D base case.
-/

namespace Papers.arxiv_2312_01804

public section

/-! ### Executable Definitions for Clamped Lenstra ILP Decider -/

/-- Check that `sys` fits within the uniform dimension, row-count, and bit-length bounds
`(maxVars, maxRows, maxBits)`. -/
@[expose]
def sysSizeOk (maxBits maxRows maxVars : ℕ) (sys : IntLinearSystem) : Bool :=
  decide (sys.numVars ≤ maxVars) &&
  decide (sys.rows.length ≤ maxRows) &&
  sys.rows.all fun r =>
    decide (r.1.length ≤ maxVars) && r.1.all (intSizeOk maxBits) && intSizeOk maxBits r.2

/-- Check whether an integer point `x` satisfies all inequalities of `sys`. -/
@[expose]
def checkIntPoint (sys : IntLinearSystem) (x : List ℤ) : Bool :=
  sys.rows.all fun r =>
    decide ((List.range sys.numVars).foldl (fun acc j =>
      acc + r.1.getD j 0 * x.getD j 0) 0 ≤ r.2)

/-- Check whether a rational point `x` satisfies all inequalities of `sys`. -/
@[expose]
def checkRatPoint (sys : IntLinearSystem) (x : List ℚ) : Bool :=
  sys.rows.all fun r =>
    decide ((List.range sys.numVars).foldl (fun acc j =>
      acc + (r.1.getD j 0 : ℚ) * x.getD j 0) 0 ≤ (r.2 : ℚ))

/-- One extension step of strictly increasing tuple enumeration, clamped to length `cap`. -/
@[expose]
def incrTuplesStep (cap m : ℕ) (acc : List (List ℕ)) (_ : ℕ) : List (List ℕ) :=
  (acc.flatMap fun s =>
    let lo := match s.getLast? with
      | none => 0
      | some last => last + 1
    ((List.range m).filter fun x => decide (lo ≤ x)).map fun x => s ++ [x]).take cap

/-- Enumerate strictly increasing `p`-tuples in `{0, ..., m - 1}`, clamped at each step by `cap`. -/
@[expose]
def incrTuplesClamped (cap m p : ℕ) : List (List ℕ) :=
  (List.range p).foldl (incrTuplesStep cap m) [[]]

/-- Solve the `p × p` linear subsystem of `sys` indexed by row indices `idxs`. -/
@[expose]
def solveRowSubset (maxBits : ℕ) (sys : IntLinearSystem) (idxs : List ℕ) : Option (List ℚ) :=
  let p := sys.numVars
  let A := (List.range p).map fun r =>
    let row := (sys.rows.getD (idxs.getD r 0) ([], 0)).1
    (List.range p).map fun c => (row.getD c 0 : ℚ)
  let b := (List.range p).map fun r =>
    ((sys.rows.getD (idxs.getD r 0) ([], 0)).2 : ℚ)
  ratSolve maxBits p A b

/-- Enumerate all basic feasible vertices of `sys` up to `cap` candidates. -/
@[expose]
def enumVertices (maxBits cap : ℕ) (sys : IntLinearSystem) : List (List ℚ) :=
  ((incrTuplesClamped cap sys.rows.length sys.numVars).filterMap fun idxs =>
    match solveRowSubset maxBits sys idxs with
    | none => none
    | some v => if checkRatPoint sys v then some v else none).take cap

/-- Build the `p × p` difference matrix `A_{r,c} = v_{c+1}[r] - v_0[r]` from `[v₀, ..., v_p]`. -/
@[expose]
def simplexMatList (p : ℕ) (vs : List (List ℚ)) : List (List ℚ) :=
  (List.range p).map fun r =>
    (List.range p).map fun c => (vs.getD (c + 1) []).getD r 0 - (vs.getD 0 []).getD r 0

/-- One fold step searching for a `(p + 1)`-tuple of vertices maximizing `|det (simplexMatList)|`.
-/
@[expose]
def findMaxSimplexStep (maxBits p : ℕ) (verts : List (List ℚ))
    (best : Option (ℚ × List (List ℚ))) (idxs : List ℕ) : Option (ℚ × List (List ℚ)) :=
  let vs := idxs.map fun idx => verts.getD idx []
  let raw := ratDet maxBits p (simplexMatList p vs)
  let d := if raw < 0 then -raw else raw
  if 0 < d then
    match best with
    | none => some (d, vs)
    | some (bd, _) => if bd < d then some (d, vs) else best
  else best

/-- Find a `(p + 1)`-tuple of vertices from `verts` maximizing `|det (simplexMatList p vs)| > 0`. -/
@[expose]
def findMaxSimplex (maxBits cap p : ℕ) (verts : List (List ℚ)) : Option (List (List ℚ)) :=
  ((incrTuplesClamped cap verts.length (p + 1)).foldl
    (findMaxSimplexStep maxBits p verts) none).map Prod.snd

/-- Multiply a `p × p` rational list matrix `M` by a length-`p` rational list vector `v`. -/
@[expose]
def ratMatMulVec (p : ℕ) (M : List (List ℚ)) (v : List ℚ) : List ℚ :=
  (List.range p).map fun r =>
    (List.range p).foldl (fun acc c => acc + (M.getD r []).getD c 0 * v.getD c 0) 0

/-- Scale a rational row by the clamped product of its denominators so entries become integral. -/
@[expose]
def clearRowDenClamped (maxBits : ℕ) (row : List ℚ) : List ℚ :=
  let d : ℕ := row.foldl
    (fun (acc : ℕ) q => if (acc * q.den).size ≤ maxBits then acc * q.den else acc) 1
  row.map fun q => (d : ℚ) * q

/-- Compute a clamped positive common denominator clearing all entries of `M` and `v`. -/
@[expose]
def commonDenClamped (maxBits : ℕ) (M : List (List ℚ)) (v : List ℚ) : ℕ :=
  let d0 := v.foldl (fun acc q => if (acc * q.den).size ≤ maxBits then acc * q.den else acc) 1
  M.foldl (fun acc row =>
    row.foldl (fun a q => if (a * q.den).size ≤ maxBits then a * q.den else a) acc) d0

/-- Substitute `x = U *ᵥ (c', z)` (`c' ∈ ℤ^{p-1}`, `z : ℤ`) into `sys`, producing a
`(p - 1)`-variable integer linear system. -/
@[expose]
def substituteSlice (sys : IntLinearSystem) (U : List (List ℤ)) (z : ℤ) : IntLinearSystem :=
  let p := sys.numVars
  let p' := p - 1
  let newRows := sys.rows.map fun r =>
    let aU := (List.range p).map fun j =>
      (List.range p).foldl (fun acc i => acc + r.1.getD i 0 * (U.getD i []).getD j 0) 0
    let coeffs := (List.range p').map fun j => aU.getD j 0
    let rhs := r.2 - aU.getD p' 0 * z
    (coeffs, rhs)
  ⟨p', newRows⟩

/-- One fold step intersecting a 1D integer inequality `a * x ≤ b` into `(ok, lo, hi)`. -/
@[expose]
def solveOneVarStep (st : Bool × Option ℤ × Option ℤ) (r : List ℤ × ℤ) :
    Bool × Option ℤ × Option ℤ :=
  let (ok, lo, hi) := st
  if !ok then (false, lo, hi)
  else
    let a := r.1.getD 0 0
    let b := r.2
    if a == 0 then
      (decide (0 ≤ b), lo, hi)
    else if 0 < a then
      let ub := b / a
      let hi' := match hi with
        | none => some ub
        | some cur => some (min cur ub)
      (true, lo, hi')
    else
      let lb := -(b / (-a))
      let lo' := match lo with
        | none => some lb
        | some cur => some (max cur lb)
      (true, lo', hi)

/-- Exact decider for any 1-variable integer linear inequality system `a_i * x ≤ b_i`. -/
@[expose]
def solveOneVar (sys : IntLinearSystem) : Bool :=
  let (ok, lo, hi) := sys.rows.foldl solveOneVarStep (true, none, none)
  if !ok then false
  else
    match lo, hi with
    | some l, some u => decide (l ≤ u)
    | _, _ => true

/-- Expand one node `cur` in Lenstra's worklist search, returning `(true, [])` if an integer point
was found directly or `(false, children)` with dimension-reduced child systems. -/
@[expose]
def lenstraExpandNode (maxBits budget maxRows maxVars : ℕ) (cur : IntLinearSystem) :
    Bool × List IntLinearSystem :=
  if !sysSizeOk maxBits maxRows maxVars cur then (false, [])
  else if cur.numVars == 0 then
    (cur.rows.all fun r => decide (0 ≤ r.2), [])
  else if cur.numVars == 1 then
    (solveOneVar cur, [])
  else
    let p := cur.numVars
    let verts := enumVertices maxBits budget cur
    if verts.isEmpty then (false, [])
    else
      let v0 := verts.headD []
      let diffMat := verts.map fun v =>
        clearRowDenClamped maxBits ((List.range p).map fun j => v.getD j 0 - v0.getD j 0)
      match ratNullVec maxBits p diffMat with
      | some h =>
        let (U, _Uinv, g) := euclidUnimodular p h
        if g == 0 then (false, [])
        else
          let rhsQ := (List.range p).foldl (fun acc j =>
            acc + (h.getD j 0 : ℚ) * v0.getD j 0) 0
          if rhsQ.den == 1 && rhsQ.num % g == 0 then
            let z := rhsQ.num / g
            let child := substituteSlice cur U z
            if sysSizeOk maxBits maxRows maxVars child then (false, [child]) else (false, [])
          else (false, [])
      | none =>
        match findMaxSimplex maxBits budget p verts with
        | none => (false, [])
        | some vs =>
          let A_simp := simplexMatList p vs
          match ratInv maxBits p A_simp with
          | none => (false, [])
          | some B_mat =>
            let bary := (List.range p).map fun r =>
              ((List.range (p + 1)).foldl (fun acc k =>
                acc + (vs.getD k []).getD r 0) 0) / ((p + 1 : ℕ) : ℚ)
            let t_Q := ratMatMulVec p B_mat bary
            let D_L := commonDenClamped maxBits B_mat t_Q
            let L_rows := (List.range p).map fun j =>
              (List.range p).map fun r => ((D_L : ℚ) * (B_mat.getD r []).getD j 0).num
            let t_Z := (List.range p).map fun r => ((D_L : ℚ) * t_Q.getD r 0).num
            let lllFuelCap := p + 2 * (3 * (maxBits + 1) * (p * (p - 1) / 2) + 1)
            let lllFuel := min lllFuelCap (p + 2 * (lllSwapBudget p (listSqNormSum p L_rows) + 1))
            let B_red := listLLLClamped maxBits p lllFuel L_rows
            let y_Z := listNearestPlaneClamped maxBits p B_red t_Z
            let y_Q := (List.range p).map fun r => (y_Z.getD r 0 : ℚ)
            let x0_Q := (ratMatMulVec p A_simp y_Q).map fun q => q / (D_L : ℚ)
            let x0_Z := x0_Q.map Rat.num
            if x0_Q.all (fun q => q.den == 1) && checkIntPoint cur x0_Z then (true, [])
            else
              let U_cols_Q := (List.range p).map fun k =>
                (ratMatMulVec p A_simp ((List.range p).map fun r =>
                  ((B_red.getD k []).getD r 0 : ℚ))).map fun q => q / (D_L : ℚ)
              let U_Q := (List.range p).map fun r =>
                (List.range p).map fun k => (U_cols_Q.getD k []).getD r 0
              let U_Z := U_Q.map fun row => row.map Rat.num
              match ratInv maxBits p U_Q with
              | none => (false, [])
              | some Uinv_Q =>
                let ct_last := (List.range p).foldl (fun acc j =>
                  acc + (Uinv_Q.getD (p - 1) []).getD j 0 * bary.getD j 0) 0
                let expCap := min p (budget.size + 1)
                let W := min budget (p * p * (p + 1) * 2 ^ expCap)
                let lo : ℤ := ⌊ct_last⌋ - (W : ℤ)
                let numSlices := 2 * W + 2
                let children := ((List.range numSlices).map fun s =>
                  substituteSlice cur U_Z (lo + (s : ℤ))).filter
                    (sysSizeOk maxBits maxRows maxVars)
                (false, children)

/-- One DFS worklist step of Lenstra's solver, clamped to stack length `budget`. -/
@[expose]
def lenstraWorklistStep (maxBits budget maxRows maxVars : ℕ)
    (st : Bool × List IntLinearSystem) (_ : ℕ) : Bool × List IntLinearSystem :=
  if st.1 then (true, [])
  else
    match st.2 with
    | [] => (false, [])
    | cur :: rest =>
      let (found, children) := lenstraExpandNode maxBits budget maxRows maxVars cur
      if found then (true, [])
      else (false, (children ++ rest).take budget)

/-- Executable clamped Lenstra ILP decider taking `(sys, budget)` where `budget` is passed in
unary. -/
@[expose]
def lenstraDecider (inp : IntLinearSystem × ℕ) : Bool :=
  let sys := inp.1
  let budget := inp.2
  let maxBits := budget * (maxSysBits sys + 1)
  let maxRows := sys.rows.length
  let maxVars := sys.numVars
  let initSys : IntLinearSystem :=
    ⟨sys.numVars, sys.rows.map fun r =>
      ((List.range sys.numVars).map fun j => r.1.getD j 0, r.2)⟩
  ((List.range budget).foldl
    (lenstraWorklistStep maxBits budget maxRows maxVars) (false, [initSys])).1

theorem sysSizeOk_eq (maxBits maxRows maxVars : ℕ) (sys : IntLinearSystem) :
    sysSizeOk maxBits maxRows maxVars sys =
      (decide (sys.numVars ≤ maxVars) &&
      decide (sys.rows.length ≤ maxRows) &&
      sys.rows.all fun r =>
        decide (r.1.length ≤ maxVars) && r.1.all (intSizeOk maxBits) && intSizeOk maxBits r.2) :=
  rfl

theorem incrTuplesStep_eq (cap m : ℕ) (acc : List (List ℕ)) (idx : ℕ) :
    incrTuplesStep cap m acc idx =
      (acc.flatMap fun s =>
        let lo := match s.getLast? with
          | none => 0
          | some last => last + 1
        ((List.range m).filter fun x => decide (lo ≤ x)).map fun x => s ++ [x]).take cap := rfl

theorem incrTuplesClamped_eq (cap m p : ℕ) :
    incrTuplesClamped cap m p = (List.range p).foldl (incrTuplesStep cap m) [[]] := rfl

theorem enumVertices_eq (maxBits cap : ℕ) (sys : IntLinearSystem) :
    enumVertices maxBits cap sys =
      ((incrTuplesClamped cap sys.rows.length sys.numVars).filterMap fun idxs =>
        match solveRowSubset maxBits sys idxs with
        | none => none
        | some v => if checkRatPoint sys v then some v else none).take cap := rfl

theorem simplexMatList_eq (p : ℕ) (vs : List (List ℚ)) :
    simplexMatList p vs =
      ((List.range p).map fun r =>
        (List.range p).map fun c => (vs.getD (c + 1) []).getD r 0 - (vs.getD 0 []).getD r 0) := rfl

theorem findMaxSimplexStep_eq (maxBits p : ℕ) (verts : List (List ℚ))
    (best : Option (ℚ × List (List ℚ))) (idxs : List ℕ) :
    findMaxSimplexStep maxBits p verts best idxs =
      (let vs := idxs.map fun idx => verts.getD idx []
      let raw := ratDet maxBits p (simplexMatList p vs)
      let d := if raw < 0 then -raw else raw
      if 0 < d then
        match best with
        | none => some (d, vs)
        | some (bd, _) => if bd < d then some (d, vs) else best
      else best) := rfl

theorem findMaxSimplex_eq (maxBits cap p : ℕ) (verts : List (List ℚ)) :
    findMaxSimplex maxBits cap p verts =
      ((incrTuplesClamped cap verts.length (p + 1)).foldl
        (findMaxSimplexStep maxBits p verts) none).map Prod.snd := rfl

theorem length_ratMatMulVec (p : ℕ) (M : List (List ℚ)) (v : List ℚ) :
    (ratMatMulVec p M v).length = p := by simp [ratMatMulVec]

theorem clearRowDenClamped_eq (maxBits : ℕ) (row : List ℚ) :
    clearRowDenClamped maxBits row =
      (let d : ℕ := row.foldl
        (fun (acc : ℕ) q => if (acc * q.den).size ≤ maxBits then acc * q.den else acc) 1
      row.map fun q => (d : ℚ) * q) := rfl

theorem commonDenClamped_eq (maxBits : ℕ) (M : List (List ℚ)) (v : List ℚ) :
    commonDenClamped maxBits M v =
      (let d0 := v.foldl
        (fun acc q => if (acc * q.den).size ≤ maxBits then acc * q.den else acc) 1
      M.foldl (fun acc row =>
        row.foldl (fun a q => if (a * q.den).size ≤ maxBits then a * q.den else a) acc) d0) := rfl

theorem substituteSlice_eq (sys : IntLinearSystem) (U : List (List ℤ)) (z : ℤ) :
    substituteSlice sys U z =
      (let p := sys.numVars
      let p' := p - 1
      let newRows := sys.rows.map fun r =>
        let aU := (List.range p).map fun j =>
          (List.range p).foldl (fun acc i => acc + r.1.getD i 0 * (U.getD i []).getD j 0) 0
        let coeffs := (List.range p').map fun j => aU.getD j 0
        let rhs := r.2 - aU.getD p' 0 * z
        (coeffs, rhs)
      ⟨p', newRows⟩) := rfl

theorem solveOneVarStep_eq (st : Bool × Option ℤ × Option ℤ) (r : List ℤ × ℤ) :
    solveOneVarStep st r =
      (let (ok, lo, hi) := st
      if !ok then (false, lo, hi)
      else
        let a := r.1.getD 0 0
        let b := r.2
        if a == 0 then
          (decide (0 ≤ b), lo, hi)
        else if 0 < a then
          let ub := b / a
          let hi' := match hi with
            | none => some ub
            | some cur => some (min cur ub)
          (true, lo, hi')
        else
          let lb := -(b / (-a))
          let lo' := match lo with
            | none => some lb
            | some cur => some (max cur lb)
          (true, lo', hi)) := rfl

theorem solveOneVar_eq (sys : IntLinearSystem) :
    solveOneVar sys =
      (let (ok, lo, hi) := sys.rows.foldl solveOneVarStep (true, none, none)
      if !ok then false
      else
        match lo, hi with
        | some l, some u => decide (l ≤ u)
        | _, _ => true) := rfl

theorem lenstraExpandNode_eq (maxBits budget maxRows maxVars : ℕ) (cur : IntLinearSystem) :
    lenstraExpandNode maxBits budget maxRows maxVars cur =
      (if !sysSizeOk maxBits maxRows maxVars cur then (false, [])
      else if cur.numVars == 0 then
        (cur.rows.all fun r => decide (0 ≤ r.2), [])
      else if cur.numVars == 1 then
        (solveOneVar cur, [])
      else
        let p := cur.numVars
        let verts := enumVertices maxBits budget cur
        if verts.isEmpty then (false, [])
        else
          let v0 := verts.headD []
          let diffMat := verts.map fun v =>
            clearRowDenClamped maxBits ((List.range p).map fun j => v.getD j 0 - v0.getD j 0)
          match ratNullVec maxBits p diffMat with
          | some h =>
            let (U, _Uinv, g) := euclidUnimodular p h
            if g == 0 then (false, [])
            else
              let rhsQ := (List.range p).foldl (fun acc j =>
                acc + (h.getD j 0 : ℚ) * v0.getD j 0) 0
              if rhsQ.den == 1 && rhsQ.num % g == 0 then
                let z := rhsQ.num / g
                let child := substituteSlice cur U z
                if sysSizeOk maxBits maxRows maxVars child then (false, [child]) else (false, [])
              else (false, [])
          | none =>
            match findMaxSimplex maxBits budget p verts with
            | none => (false, [])
            | some vs =>
              let A_simp := simplexMatList p vs
              match ratInv maxBits p A_simp with
              | none => (false, [])
              | some B_mat =>
                let bary := (List.range p).map fun r =>
                  ((List.range (p + 1)).foldl (fun acc k =>
                    acc + (vs.getD k []).getD r 0) 0) / ((p + 1 : ℕ) : ℚ)
                let t_Q := ratMatMulVec p B_mat bary
                let D_L := commonDenClamped maxBits B_mat t_Q
                let L_rows := (List.range p).map fun j =>
                  (List.range p).map fun r => ((D_L : ℚ) * (B_mat.getD r []).getD j 0).num
                let t_Z := (List.range p).map fun r => ((D_L : ℚ) * t_Q.getD r 0).num
                let lllFuelCap := p + 2 * (3 * (maxBits + 1) * (p * (p - 1) / 2) + 1)
                let lllFuel :=
                  min lllFuelCap (p + 2 * (lllSwapBudget p (listSqNormSum p L_rows) + 1))
                let B_red := listLLLClamped maxBits p lllFuel L_rows
                let y_Z := listNearestPlaneClamped maxBits p B_red t_Z
                let y_Q := (List.range p).map fun r => (y_Z.getD r 0 : ℚ)
                let x0_Q := (ratMatMulVec p A_simp y_Q).map fun q => q / (D_L : ℚ)
                let x0_Z := x0_Q.map Rat.num
                if x0_Q.all (fun q => q.den == 1) && checkIntPoint cur x0_Z then (true, [])
                else
                  let U_cols_Q := (List.range p).map fun k =>
                    (ratMatMulVec p A_simp ((List.range p).map fun r =>
                      ((B_red.getD k []).getD r 0 : ℚ))).map fun q => q / (D_L : ℚ)
                  let U_Q := (List.range p).map fun r =>
                    (List.range p).map fun k => (U_cols_Q.getD k []).getD r 0
                  let U_Z := U_Q.map fun row => row.map Rat.num
                  match ratInv maxBits p U_Q with
                  | none => (false, [])
                  | some Uinv_Q =>
                    let ct_last := (List.range p).foldl (fun acc j =>
                      acc + (Uinv_Q.getD (p - 1) []).getD j 0 * bary.getD j 0) 0
                    let expCap := min p (budget.size + 1)
                    let W := min budget (p * p * (p + 1) * 2 ^ expCap)
                    let lo : ℤ := ⌊ct_last⌋ - (W : ℤ)
                    let numSlices := 2 * W + 2
                    let children := ((List.range numSlices).map fun s =>
                      substituteSlice cur U_Z (lo + (s : ℤ))).filter
                        (sysSizeOk maxBits maxRows maxVars)
                    (false, children)) := rfl

theorem lenstraWorklistStep_eq (maxBits budget maxRows maxVars : ℕ)
    (st : Bool × List IntLinearSystem) (idx : ℕ) :
    lenstraWorklistStep maxBits budget maxRows maxVars st idx =
      (if st.1 then (true, [])
      else
        match st.2 with
        | [] => (false, [])
        | cur :: rest =>
          let (found, children) := lenstraExpandNode maxBits budget maxRows maxVars cur
          if found then (true, [])
          else (false, (children ++ rest).take budget)) := rfl

theorem lenstraDecider_eq (inp : IntLinearSystem × ℕ) :
    lenstraDecider inp =
      (let sys := inp.1
      let budget := inp.2
      let maxBits := budget * (maxSysBits sys + 1)
      let maxRows := sys.rows.length
      let maxVars := sys.numVars
      let initSys : IntLinearSystem :=
        ⟨sys.numVars, sys.rows.map fun r =>
          ((List.range sys.numVars).map fun j => r.1.getD j 0, r.2)⟩
      ((List.range budget).foldl
        (lenstraWorklistStep maxBits budget maxRows maxVars) (false, [initSys])).1) := rfl

/-! ### Core Algebraic Specifications of Helper Routines -/

/-- Generic range-fold-to-`Finset.sum` bridge on any additive commutative monoid. -/
theorem range_foldl_add_eq_fin_sum {α : Type*} [AddCommMonoid α] (p : ℕ) (f : ℕ → α) :
    (List.range p).foldl (fun acc j => acc + f j) 0 = ∑ j : Fin p, f j.val := by
  have hgo : ∀ k ≤ p,
      (List.range k).foldl (fun acc j => acc + f j) 0 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p => j.val < k), f j.val := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hflt : Finset.univ.filter (fun j : Fin p => j.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin p => j.val < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hflt, Finset.sum_insert (by simp), add_comm]
  have h := hgo p le_rfl
  have huniv : Finset.univ.filter (fun j : Fin p => j.val < p) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact j.isLt
  rw [huniv] at h; exact h

/-- `checkIntPoint sys x = true` iff `intVecOfList sys.numVars x` satisfies every row of `sys`. -/
theorem checkIntPoint_eq_true (sys : IntLinearSystem) (x : List ℤ) :
    checkIntPoint sys x = true ↔
      ∀ r ∈ sys.rows, (∑ j : Fin sys.numVars, r.1.getD j.val 0 * x.getD j.val 0) ≤ r.2 := by
  simp only [checkIntPoint, List.all_eq_true, decide_eq_true_eq, range_foldl_add_eq_fin_sum]

/-- `checkRatPoint sys x = true` iff `fun j => (x.getD j.val 0 : ℝ)` lies in `P(sys)`. -/
theorem checkRatPoint_eq_true (sys : IntLinearSystem) (x : List ℚ) :
    checkRatPoint sys x = true ↔
      InPolyhedron sys (fun j : Fin sys.numVars => (x.getD j.val 0 : ℝ)) := by
  rw [inPolyhedron_iff]
  simp only [checkRatPoint, List.all_eq_true, decide_eq_true_eq, range_foldl_add_eq_fin_sum]
  refine forall₂_congr fun r _ => ?_
  rw [← Rat.cast_le (K := ℝ)]
  push_cast; rfl

/-- `ratMatMulVec` agrees with `Matrix.mulVec` on `ratMatOfList` and `ratVecOfList`. -/
theorem ratVecOfList_ratMatMulVec (p : ℕ) (M : List (List ℚ)) (v : List ℚ) :
    ratVecOfList p (ratMatMulVec p M v) = (ratMatOfList p p M).mulVec (ratVecOfList p v) := by
  ext r
  dsimp only [ratMatMulVec, Matrix.mulVec, dotProduct]
  simp only [ratVecOfList_apply, ratMatOfList_apply]
  rw [List.getD_eq_getElem _ _ (by simp [r.isLt]), List.getElem_map, List.getElem_range]
  exact range_foldl_add_eq_fin_sum p fun c => (M.getD r.val []).getD c 0 * v.getD c 0

/-- Exact specification of `solveOneVar` for any 1-variable `IntLinearSystem`. -/
theorem solveOneVar_iff_ilpFeasible (sys : IntLinearSystem) (h1 : sys.numVars = 1) :
    solveOneVar sys = true ↔ ILPFeasible sys := by
  have hinv : ∀ (L : List (List ℤ × ℤ)) (x : ℤ),
      (∀ r ∈ L, r.1.getD 0 0 * x ≤ r.2) ↔
        (L.foldl solveOneVarStep (true, none, none)).1 = true ∧
        (∀ l, (L.foldl solveOneVarStep (true, none, none)).2.1 = some l → l ≤ x) ∧
        (∀ u, (L.foldl solveOneVarStep (true, none, none)).2.2 = some u → x ≤ u) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro x; simp
    | append_singleton L r ih =>
      intro x
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := L.foldl solveOneVarStep (true, none, none)
      rcases hst : st with ⟨ok, lo, hi⟩
      have ihx := ih x
      change (∀ r ∈ L, r.1.getD 0 0 * x ≤ r.2) ↔
        st.1 = true ∧ (∀ l, st.2.1 = some l → l ≤ x) ∧ (∀ u, st.2.2 = some u → x ≤ u) at ihx
      rw [hst] at ihx
      have hall : (∀ q ∈ L ++ [r], q.1.getD 0 0 * x ≤ q.2) ↔
          (∀ q ∈ L, q.1.getD 0 0 * x ≤ q.2) ∧ r.1.getD 0 0 * x ≤ r.2 := by
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · intro h; exact ⟨fun q hq => h q (Or.inl hq), h r (Or.inr rfl)⟩
        · rintro ⟨hL, hr⟩ q (hq | rfl); exacts [hL q hq, hr]
      rw [hall, ihx]
      dsimp only [solveOneVarStep]
      cases ok with
      | false =>
        simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
        set a := r.1.getD 0 0
        set b := r.2
        by_cases ha0 : a = 0
        · simp only [ha0, beq_self_eq_true, ↓reduceIte, zero_mul, decide_eq_true_eq]
          tauto
        · have hab : (a == 0) = false := beq_eq_false_iff_ne.mpr ha0
          simp only [hab, Bool.false_eq_true, ↓reduceIte]
          by_cases hap : 0 < a
          · simp only [hap, ↓reduceIte, true_and]
            have hdiv : a * x ≤ b ↔ x ≤ b / a := by
              rw [mul_comm, ← Int.le_ediv_iff_mul_le hap]
            cases hi with
            | none => simp [hdiv]
            | some u =>
              simp only [Option.some.injEq, forall_eq', le_min_iff, hdiv]; tauto
          · simp only [hap, ↓reduceIte, true_and]
            have hneg : 0 < -a := by omega
            have hdiv : a * x ≤ b ↔ -(b / (-a)) ≤ x := by
              have h1' : a * x ≤ b ↔ (-x) * (-a) ≤ b := by
                have : (-x) * (-a) = a * x := by ring
                rw [this]
              rw [h1', ← Int.le_ediv_iff_mul_le hneg]; omega
            cases lo with
            | none => simp [hdiv, and_comm]
            | some l =>
              simp only [Option.some.injEq, forall_eq', max_le_iff, hdiv]; tauto
  have hfe : ILPFeasible sys ↔ ∃ x : ℤ, ∀ r ∈ sys.rows, r.1.getD 0 0 * x ≤ r.2 := by
    rw [ilpFeasible_iff]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x ⟨0, by omega⟩, fun r hr => ?_⟩
      have h := hx r hr
      have hsum : (∑ j : Fin sys.numVars, r.1.getD j.val 0 * x j) =
          r.1.getD 0 0 * x ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · intro j _ hj; exfalso; exact hj (Fin.ext (by have := j.isLt; omega))
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rwa [hsum] at h
    · rintro ⟨x, hx⟩
      refine ⟨fun _ => x, fun r hr => ?_⟩
      have hsum : (∑ j : Fin sys.numVars, r.1.getD j.val 0 * x) = r.1.getD 0 0 * x := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · intro j _ hj; exfalso; exact hj (Fin.ext (by have := j.isLt; omega))
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum]; exact hx r hr
  rw [hfe]
  dsimp only [solveOneVar]
  rcases hst : sys.rows.foldl solveOneVarStep (true, none, none) with ⟨ok, lo, hi⟩
  have hspec := hinv sys.rows
  rw [hst] at hspec
  cases ok with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨x, hx⟩
    exact Bool.false_ne_true ((hspec x).mp hx).1
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases lo with
    | none =>
      cases hi with
      | none =>
        simp only [true_iff]
        exact ⟨0, (hspec 0).mpr ⟨rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩⟩
      | some u =>
        simp only [true_iff]
        exact ⟨u, (hspec u).mpr ⟨rfl, fun _ h => by simp at h, fun _ h => by
          cases h; exact le_rfl⟩⟩
    | some l =>
      cases hi with
      | none =>
        simp only [true_iff]
        exact ⟨l, (hspec l).mpr ⟨rfl, fun _ h => by cases h; exact le_rfl,
          fun _ h => by simp at h⟩⟩
      | some u =>
        simp only [decide_eq_true_eq]
        constructor
        · intro hlu
          exact ⟨l, (hspec l).mpr ⟨rfl, fun _ h => by cases h; exact le_rfl,
            fun _ h => by cases h; exact hlu⟩⟩
        · rintro ⟨x, hx⟩
          obtain ⟨_, hl, hu⟩ := (hspec x).mp hx
          exact le_trans (hl l rfl) (hu u rfl)

/-- Substituting `x = U *ᵥ (c', z)` maps every feasible point of `substituteSlice sys U z` to a
feasible point of `sys` (unconditional soundness, for any integer matrix `U`). -/
theorem substituteSlice_sound_ilp {sys : IntLinearSystem} (hp : 1 ≤ sys.numVars)
    (U : List (List ℤ)) (z : ℤ) :
    ILPFeasible (substituteSlice sys U z) → ILPFeasible sys := by
  rw [ilpFeasible_iff, ilpFeasible_iff]
  rintro ⟨c', hc'⟩
  let p := sys.numVars
  let c : Fin p → ℤ := fun j => if hj : j.val < p - 1 then c' ⟨j.val, hj⟩ else z
  refine ⟨(intMatOfList p p U).mulVec c, fun r hr => ?_⟩
  have hmem : ((List.range (p - 1)).map (fun j =>
      ((List.range p).map fun k => (List.range p).foldl (fun acc i =>
        acc + r.1.getD i 0 * (U.getD i []).getD k 0) 0).getD j 0),
      r.2 - ((List.range p).map fun k => (List.range p).foldl (fun acc i =>
        acc + r.1.getD i 0 * (U.getD i []).getD k 0) 0).getD (p - 1) 0 * z) ∈
      (substituteSlice sys U z).rows := List.mem_map_of_mem hr
  have hrow := hc' _ hmem
  have haU : ∀ j : Fin p,
      ((List.range p).map fun k => (List.range p).foldl (fun acc i =>
        acc + r.1.getD i 0 * (U.getD i []).getD k 0) 0).getD j.val 0 =
      ∑ i : Fin p, r.1.getD i.val 0 * intMatOfList p p U i j := by
    intro j
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
    exact range_foldl_add_eq_fin_sum p fun i => r.1.getD i 0 * (U.getD i []).getD j.val 0
  have hsum_eq : ∑ i : Fin p, r.1.getD i.val 0 * (intMatOfList p p U).mulVec c i =
      (∑ j : Fin (p - 1), (∑ i : Fin p, r.1.getD i.val 0 * intMatOfList p p U i ⟨j.val, by omega⟩) *
        c' j) +
      (∑ i : Fin p, r.1.getD i.val 0 * intMatOfList p p U i ⟨p - 1, by omega⟩) * z := by
    have h1 : ∑ i : Fin p, r.1.getD i.val 0 * (intMatOfList p p U).mulVec c i =
        ∑ j : Fin p, (∑ i : Fin p, r.1.getD i.val 0 * intMatOfList p p U i j) * c j := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    let last : Fin p := ⟨p - 1, by omega⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last)]
    have hlast : c last = z := by dsimp [c, last]; simp
    rw [hlast]
    congr 1
    symm
    refine Finset.sum_bij (fun (j : Fin (p - 1)) _ => (⟨j.val, by omega⟩ : Fin p))
      (fun j _ => Finset.mem_erase.mpr ⟨Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [last]; omega)),
        Finset.mem_univ _⟩)
      (fun a₁ _ a₂ _ h => Fin.ext (congrArg (Fin.val (n := p)) h))
      (fun b hb => ⟨⟨b.val, by
        have hne := Finset.ne_of_mem_erase hb
        have hnv : b.val ≠ p - 1 := fun hv => hne (Fin.ext hv)
        have := b.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by dsimp only [c]; simp only [j.isLt, ↓reduceDIte]; rfl)
  have hrow_simp : (∑ j : Fin (p - 1),
      (∑ i : Fin p, r.1.getD i.val 0 * intMatOfList p p U i ⟨j.val, by omega⟩) * c' j) ≤
      r.2 - (∑ i : Fin p, r.1.getD i.val 0 * intMatOfList p p U i ⟨p - 1, by omega⟩) * z := by
    have hlast_eq := haU ⟨p - 1, by omega⟩
    rw [hlast_eq] at hrow
    refine le_trans (le_of_eq ?_) hrow
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
    exact (haU ⟨j.val, by omega⟩).symm
  linarith

/-- Real polyhedron correspondence for `substituteSlice`: `c' ∈ P(substituteSlice sys U z)` iff
`U *ᵥ (c', z) ∈ P(sys)`. -/
theorem substituteSlice_inPolyhedron_iff {sys : IntLinearSystem} (hp : 1 ≤ sys.numVars)
    (U : List (List ℤ)) (z : ℤ) (c' : Fin (substituteSlice sys U z).numVars → ℝ) :
    InPolyhedron (substituteSlice sys U z) c' ↔
      InPolyhedron sys ((Matrix.of fun i j : Fin sys.numVars =>
        (intMatOfList sys.numVars sys.numVars U i j : ℝ)).mulVec
          (fun j : Fin sys.numVars => if hj : j.val < sys.numVars - 1 then c' ⟨j.val, hj⟩
            else (z : ℝ))) := by
  let p := sys.numVars
  let U_R : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j => (intMatOfList p p U i j : ℝ)
  let c : Fin p → ℝ := fun j => if hj : j.val < p - 1 then c' ⟨j.val, hj⟩ else (z : ℝ)
  let rowFn : List ℤ × ℤ → List ℤ × ℤ := fun row =>
    let aU := (List.range p).map fun k =>
      (List.range p).foldl (fun acc i => acc + row.1.getD i 0 * (U.getD i []).getD k 0) 0
    ((List.range (p - 1)).map fun j => aU.getD j 0, row.2 - aU.getD (p - 1) 0 * z)
  have hrows : (substituteSlice sys U z).rows = sys.rows.map rowFn := rfl
  rw [inPolyhedron_iff, inPolyhedron_iff, hrows]
  have hrow_iff : ∀ r : List ℤ × ℤ,
      (∑ j : Fin (p - 1), ((rowFn r).1.getD j.val 0 : ℝ) * c' j) ≤ ((rowFn r).2 : ℝ) ↔
      (∑ i : Fin p, (r.1.getD i.val 0 : ℝ) * U_R.mulVec c i) ≤ (r.2 : ℝ) := by
    intro r
    have haU : ∀ j : Fin p,
        (((List.range p).map fun m => (List.range p).foldl (fun acc i =>
          acc + r.1.getD i 0 * (U.getD i []).getD m 0) 0).getD j.val 0 : ℝ) =
        ∑ i : Fin p, (r.1.getD i.val 0 : ℝ) * U_R i j := by
      intro j
      rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range,
        range_foldl_add_eq_fin_sum p]
      push_cast; rfl
    have hsum_eq : ∑ i : Fin p, (r.1.getD i.val 0 : ℝ) * U_R.mulVec c i =
        (∑ j : Fin (p - 1), (∑ i : Fin p, (r.1.getD i.val 0 : ℝ) * U_R i ⟨j.val, by omega⟩) *
          c' j) +
        (∑ i : Fin p, (r.1.getD i.val 0 : ℝ) * U_R i ⟨p - 1, by omega⟩) * (z : ℝ) := by
      have h1 : ∑ i : Fin p, (r.1.getD i.val 0 : ℝ) * U_R.mulVec c i =
          ∑ j : Fin p, (∑ i : Fin p, (r.1.getD i.val 0 : ℝ) * U_R i j) * c j := by
        simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      let last : Fin p := ⟨p - 1, by omega⟩
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last)]
      have hlast : c last = (z : ℝ) := by dsimp [c, last]; simp
      rw [hlast]
      congr 1
      symm
      refine Finset.sum_bij (fun (j : Fin (p - 1)) _ => (⟨j.val, by omega⟩ : Fin p))
        (fun j _ => Finset.mem_erase.mpr ⟨Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [last]; omega)),
          Finset.mem_univ _⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (congrArg (Fin.val (n := p)) h))
        (fun b hb => ⟨⟨b.val, by
          have hne := Finset.ne_of_mem_erase hb
          have hnv : b.val ≠ p - 1 := fun hv => hne (Fin.ext hv)
          have := b.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => by dsimp only [c]; simp only [j.isLt, ↓reduceDIte]; rfl)
    have hlhs : (∑ j : Fin (p - 1), ((rowFn r).1.getD j.val 0 : ℝ) * c' j) =
        ∑ j : Fin (p - 1), (∑ i : Fin p, (r.1.getD i.val 0 : ℝ) * U_R i ⟨j.val, by omega⟩) *
          c' j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      dsimp only [rowFn]
      rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
      exact haU ⟨j.val, by omega⟩
    have hrhs : ((rowFn r).2 : ℝ) =
        (r.2 : ℝ) - (∑ i : Fin p, (r.1.getD i.val 0 : ℝ) * U_R i ⟨p - 1, by omega⟩) * (z : ℝ) := by
      dsimp only [rowFn]
      rw [Int.cast_sub, Int.cast_mul, haU ⟨p - 1, by omega⟩]
    rw [hlhs, hrhs, hsum_eq]; constructor <;> intro h <;> linarith
  constructor
  · intro h r hr
    exact (hrow_iff r).mp (h (rowFn r) (List.mem_map_of_mem hr))
  · intro h row hrow
    simp only [List.mem_map] at hrow
    obtain ⟨r, hr, rfl⟩ := hrow
    exact (hrow_iff r).mpr (h r hr)

/-- Unimodular slicing preserves `IsBoundedLP`. -/
theorem substituteSlice_isBoundedLP {sys : IntLinearSystem} (hp : 1 ≤ sys.numVars)
    (hb : IsBoundedLP sys) (U Uinv : List (List ℤ))
    (hinv : intMatOfList sys.numVars sys.numVars Uinv *
      intMatOfList sys.numVars sys.numVars U = 1) (z : ℤ) :
    IsBoundedLP (substituteSlice sys U z) := by
  let p := sys.numVars
  obtain ⟨R, hR⟩ := (isBoundedLP_iff sys).mp hb
  let U_R : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j => (intMatOfList p p U i j : ℝ)
  let Uinv_R : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j => (intMatOfList p p Uinv i j : ℝ)
  have hmul : Uinv_R * U_R = 1 := by
    ext i j
    have h := congrFun (congrFun hinv i) j
    have hR' := congrArg (Int.cast : ℤ → ℝ) h
    simpa [Uinv_R, U_R, Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] using hR'
  let M : ℝ := ∑ i : Fin p, ∑ j : Fin p, |Uinv_R i j|
  rw [isBoundedLP_iff]
  refine ⟨M * max R 0, fun c' hc' j => ?_⟩
  have hj_lt : j.val < p - 1 := j.isLt
  let c : Fin p → ℝ := fun k => if hk : k.val < p - 1 then c' ⟨k.val, hk⟩ else (z : ℝ)
  have hx : InPolyhedron sys (U_R.mulVec c) :=
    (substituteSlice_inPolyhedron_iff hp U z c').mp hc'
  have hc_eq : c = Uinv_R.mulVec (U_R.mulVec c) := by
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  let jP : Fin p := ⟨j.val, by omega⟩
  have hj_eq : c' j = (Uinv_R.mulVec (U_R.mulVec c)) jP := by
    have := congrFun hc_eq jP
    simpa [c, jP, hj_lt] using this
  rw [hj_eq, Matrix.mulVec, dotProduct]
  calc |∑ k : Fin p, Uinv_R jP k * U_R.mulVec c k|
      ≤ ∑ k : Fin p, |Uinv_R jP k * U_R.mulVec c k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin p, |Uinv_R jP k| * |U_R.mulVec c k| := by
        refine Finset.sum_congr rfl fun k _ => abs_mul _ _
    _ ≤ ∑ k : Fin p, |Uinv_R jP k| * max R 0 := by
        refine Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (le_trans (hR _ hx k) (le_max_left R 0)) (abs_nonneg _)
    _ = (∑ k : Fin p, |Uinv_R jP k|) * max R 0 := (Finset.sum_mul _ _ _).symm
    _ ≤ M * max R 0 := by
        refine mul_le_mul_of_nonneg_right ?_ (le_max_right R 0)
        exact Finset.single_le_sum (f := fun i : Fin p => ∑ k : Fin p, |Uinv_R i k|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ jP)

/-- Unimodular slicing completeness: if `x ∈ ℤ^p` is feasible for `sys` and `(Uinv *ᵥ x)_{p-1} = z`,
then `substituteSlice sys U z` is `ILPFeasible`. -/
theorem substituteSlice_complete_ilp {sys : IntLinearSystem} (hp : 1 ≤ sys.numVars)
    (U Uinv : List (List ℤ))
    (hright : intMatOfList sys.numVars sys.numVars U *
      intMatOfList sys.numVars sys.numVars Uinv = 1)
    {x : Fin sys.numVars → ℤ}
    (hx : ∀ r ∈ sys.rows, (∑ j : Fin sys.numVars, r.1.getD j.val 0 * x j) ≤ r.2)
    {z : ℤ} (hz : (intMatOfList sys.numVars sys.numVars Uinv).mulVec x
      ⟨sys.numVars - 1, by omega⟩ = z) :
    ILPFeasible (substituteSlice sys U z) := by
  let p := sys.numVars
  let c : Fin p → ℤ := (intMatOfList p p Uinv).mulVec x
  let c' : Fin (substituteSlice sys U z).numVars → ℤ := fun j => c ⟨j.val, by
    have : j.val < p - 1 := j.isLt; omega⟩
  have hUc : (intMatOfList p p U).mulVec c = x := by
    dsimp only [c]; rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
  have hc_real : InPolyhedron (substituteSlice sys U z) (fun j => (c' j : ℝ)) := by
    rw [substituteSlice_inPolyhedron_iff hp U z (fun j => (c' j : ℝ))]
    have hvec : (Matrix.of fun i j : Fin p => (intMatOfList p p U i j : ℝ)).mulVec
        (fun j : Fin p => if hj : j.val < p - 1 then (c' ⟨j.val, hj⟩ : ℝ) else (z : ℝ)) =
        fun i : Fin p => (x i : ℝ) := by
      ext i
      have h1 := congrArg (Int.cast : ℤ → ℝ) (congrFun hUc i)
      rw [Matrix.mulVec, dotProduct, Int.cast_sum] at h1
      rw [Matrix.mulVec, dotProduct, ← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.of_apply, Int.cast_mul]
      congr 1
      by_cases hj : j.val < p - 1
      · simp [hj, c']
      · have hjeq : j = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
        simp only [hj, ↓reduceDIte]
        rw [hjeq]
        exact congrArg (Int.cast : ℤ → ℝ) hz.symm
    rw [hvec, inPolyhedron_iff]
    intro r hr
    exact_mod_cast hx r hr
  rw [ilpFeasible_iff]
  refine ⟨c', fun r hr => ?_⟩
  have hR := (inPolyhedron_iff _ _).mp hc_real r hr
  exact_mod_cast hR

/-- Specification of `incrTuplesClamped`: when `(m + 1) ^ p ≤ cap`, every strictly increasing
`p`-tuple of indices `< m` belongs to `incrTuplesClamped cap m p`, and every element in the output
is a strictly increasing length-`p` list of naturals `< m`. -/
theorem incrTuplesClamped_spec {cap m p : ℕ} (hcap : (m + 1) ^ p ≤ cap) :
    (incrTuplesClamped cap m p).length ≤ (m + 1) ^ p ∧
    (∀ s ∈ incrTuplesClamped cap m p,
      s.length = p ∧ (∀ x ∈ s, x < m) ∧ s.Pairwise (· < ·)) ∧
    ∀ f : Fin p → Fin m, StrictMono f →
      List.ofFn (fun i : Fin p => (f i).val) ∈ incrTuplesClamped cap m p := by
  have hgo : ∀ k ≤ p,
      let L := (List.range k).foldl (incrTuplesStep cap m) [[]]
      L.length ≤ (m + 1) ^ k ∧
      (∀ s ∈ L, s.length = k ∧ (∀ x ∈ s, x < m) ∧ s.Pairwise (· < ·)) ∧
      ∀ s : List ℕ, s.length = k → (∀ x ∈ s, x < m) → s.Pairwise (· < ·) → s ∈ L := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp, ?_, ?_⟩
      · intro s hs; simp only [List.range_zero, List.foldl_nil, List.mem_singleton] at hs
        subst hs; simp
      · intro s hlen _ _; cases s with
        | nil => simp
        | cons _ _ => simp at hlen
    | succ k ih =>
      obtain ⟨hlen, hsound, hcomp⟩ := ih (by omega)
      set L := (List.range k).foldl (incrTuplesStep cap m) [[]]
      set raw := L.flatMap fun s =>
        let lo := match s.getLast? with | none => 0 | some last => last + 1
        ((List.range m).filter fun x => decide (lo ≤ x)).map fun x => s ++ [x]
      have hraw_len : raw.length ≤ (m + 1) ^ (k + 1) := by
        have hstep : ∀ s ∈ L,
            (((List.range m).filter fun x =>
              decide ((match s.getLast? with | none => 0 | some last => last + 1) ≤ x)).map
              fun x => s ++ [x]).length ≤ m + 1 := fun s _ => by
          rw [List.length_map]
          exact le_trans (List.length_filter_le _ _) (by simp)
        have hflat : raw.length ≤ L.length * (m + 1) := by
          dsimp only [raw]
          have hgen : ∀ (A : List (List ℕ)), (∀ s ∈ A,
              (((List.range m).filter fun x =>
                decide ((match s.getLast? with | none => 0 | some last => last + 1) ≤ x)).map
                fun x => s ++ [x]).length ≤ m + 1) →
              (A.flatMap fun s =>
                ((List.range m).filter fun x =>
                  decide ((match s.getLast? with | none => 0 | some last => last + 1) ≤ x)).map
                  fun x => s ++ [x]).length ≤ A.length * (m + 1) := by
            intro A hA
            induction A with
            | nil => simp
            | cons a tl ihA =>
              rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
              have h1 := hA a (by simp)
              have h2 := ihA fun s hs => hA s (by simp [hs])
              omega
          exact hgen L hstep
        calc raw.length ≤ L.length * (m + 1) := hflat
          _ ≤ (m + 1) ^ k * (m + 1) := Nat.mul_le_mul_right _ hlen
          _ = (m + 1) ^ (k + 1) := (pow_succ _ _).symm
      have hraw_le_cap : raw.length ≤ cap :=
        le_trans hraw_len (le_trans (Nat.pow_le_pow_right (Nat.succ_pos m) hk) hcap)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [incrTuplesStep]
      rw [List.take_of_length_le hraw_le_cap]
      refine ⟨hraw_len, ?_, ?_⟩
      · intro s' hs'
        dsimp only [raw] at hs'
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq] at hs'
        obtain ⟨s, hsL, x, ⟨hxm, hlo⟩, rfl⟩ := hs'
        obtain ⟨hslen, hsm, hspw⟩ := hsound s hsL
        refine ⟨by simp [hslen], ?_, ?_⟩
        · intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl; exacts [hsm y hy, hxm]
        · rw [List.pairwise_append]
          refine ⟨hspw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb
          cases hs_eq : s.getLast? with
          | none =>
            have : s = [] := List.getLast?_eq_none_iff.mp hs_eq
            subst this; simp at ha
          | some last =>
            rw [hs_eq] at hlo
            have hle_last : a ≤ last := by
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
              have hlast_eq : s[s.length - 1]'(by omega) = last := by
                have hne : s ≠ [] := by intro h; subst h; simp at hs_eq
                rw [List.getLast?_eq_some_getLast hne] at hs_eq
                have hget : s.getLast hne = s[s.length - 1]'(by omega) := List.getLast_eq_getElem _
                rw [← hget]; exact Option.some.inj hs_eq
              by_cases hilt : i < s.length - 1
              · exact le_of_lt (hlast_eq ▸ List.pairwise_iff_getElem.mp hspw i (s.length - 1)
                  hi (by omega) hilt)
              · have hieq : i = s.length - 1 := by omega
                subst hieq; exact le_of_eq hlast_eq
            dsimp only at hlo; omega
      · intro s' hs'len hs'm hs'pw
        have hne : s' ≠ [] := by intro h; subst h; simp at hs'len
        let s := s'.dropLast
        let x := s'.getLast hne
        have hs'_eq : s ++ [x] = s' := List.dropLast_append_getLast hne
        have hslen : s.length = k := by simp [s, hs'len]
        have hsm : ∀ y ∈ s, y < m := fun y hy => hs'm y (hs'_eq ▸ List.mem_append_left _ hy)
        have hspw : s.Pairwise (· < ·) := by
          rw [← hs'_eq, List.pairwise_append] at hs'pw; exact hs'pw.1
        have hsL : s ∈ L := hcomp s hslen hsm hspw
        have hxm : x < m := hs'm x (hs'_eq ▸ List.mem_append_right _ (by simp))
        have hlo : (match s.getLast? with | none => 0 | some last => last + 1) ≤ x := by
          cases hs_eq : s.getLast? with
          | none => simp
          | some last =>
            have hlast_mem : last ∈ s := List.mem_of_getLast? hs_eq
            rw [← hs'_eq, List.pairwise_append] at hs'pw
            have hlt : last < x := hs'pw.2.2 last hlast_mem x (by simp)
            dsimp; omega
        rw [← hs'_eq]
        dsimp only [raw]
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        exact ⟨s, hsL, x, ⟨hxm, hlo⟩, rfl⟩
  obtain ⟨hlen, hsound, hcomp⟩ := hgo p le_rfl
  refine ⟨hlen, hsound, fun f hf => ?_⟩
  refine hcomp _ (List.length_ofFn) (fun x hx => ?_) ?_
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (f i).isLt
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_ofFn] at hi hj
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact hf (Fin.lt_def.mpr hij)

/-- Permuting the `p + 1` vertices of a simplex preserves `|det (simplexMatrix v)|`. -/
theorem abs_det_simplexMatrix_perm {p : ℕ} (v : Fin (p + 1) → Fin p → ℝ)
    (σ : Equiv.Perm (Fin (p + 1))) :
    |(simplexMatrix (v ∘ σ)).det| = |(simplexMatrix v).det| := by
  -- Helper: the bordered `(p + 1) × (p + 1)` matrix with top row `1` and remaining rows `v k r`
  -- has determinant equal to `(simplexMatrix v).det`.
  have hborder : ∀ w : Fin (p + 1) → Fin p → ℝ,
      (Matrix.of fun r c : Fin (p + 1) =>
        Fin.cases (1 : ℝ) (fun i => w c i) r).det = (simplexMatrix w).det := by
    intro w
    let B : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      Matrix.of fun r c => Fin.cases (1 : ℝ) (fun i => w c i) r
    -- Subtract column `0` from columns `1, ..., p` via an upper-triangular unit matrix `T`.
    let T : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      Matrix.of fun r c => if r = c then 1 else if r = 0 then -1 else 0
    have hT_det : T.det = 1 := by
      have htri : T.BlockTriangular id := by
        intro i j hij
        have hne : i ≠ j := ne_of_gt hij
        have hi0 : i ≠ 0 := by intro h0; subst h0; exact not_lt_of_ge (Fin.zero_le j) hij
        simp [T, hne, hi0]
      rw [Matrix.det_of_isUpperTriangular htri]
      simp [T]
    have hBT : B * T = Matrix.of fun r c : Fin (p + 1) =>
        Fin.cases (if c = 0 then (1 : ℝ) else 0)
          (fun i => Fin.cases (w 0 i) (fun j => w j.succ i - w 0 i) c) r := by
      ext r c
      rw [Matrix.mul_apply, Matrix.of_apply]
      by_cases hc0 : c = 0
      · subst hc0
        rw [Finset.sum_eq_single (0 : Fin (p + 1))]
        · refine Fin.cases ?_ (fun i => ?_) r <;> simp [B, T]
        · intro k _ hk0; simp [T, hk0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hc0
        rw [Finset.sum_eq_add (0 : Fin (p + 1)) j.succ (Fin.succ_ne_zero j).symm]
        · refine Fin.cases ?_ (fun i => ?_) r <;>
            simp [B, T, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm, sub_eq_add_neg, add_comm]
        · intro k _ ⟨hk0, hkj⟩; simp [T, hk0, hkj]
        · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro hm; exact absurd (Finset.mem_univ _) hm
    have hBT_det : (B * T).det = (simplexMatrix w).det := by
      rw [hBT, Matrix.det_succ_row_zero]
      rw [Finset.sum_eq_single (0 : Fin (p + 1))]
      · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cases_zero, ↓reduceIte]
        congr 1
      · intro k _ hk0
        simp [hk0]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Matrix.det_mul, hT_det, mul_one] at hBT_det
    exact hBT_det
  rw [← hborder (v ∘ σ), ← hborder v]
  have hsub : (Matrix.of fun r c : Fin (p + 1) =>
        Fin.cases (motive := fun _ => ℝ) (1 : ℝ) (fun i => (v ∘ σ) c i) r) =
      (Matrix.of fun r c : Fin (p + 1) =>
        Fin.cases (motive := fun _ => ℝ) (1 : ℝ) (fun i => v c i) r).submatrix id σ := by
    ext r c; simp [Matrix.submatrix_apply]
  rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Specification of `findMaxSimplex`: when `verts` has length `V`, `(V + 1)^(p + 1) ≤ cap`, and
`maxBits` dominates the determinant bound of every difference matrix from `verts`, `findMaxSimplex`
returns `some vs` iff some `(p + 1)`-tuple of elements of `verts` has nonzero simplex determinant,
and the returned `vs` maximizes `|det (simplexMatrix vs)|` over all `(p + 1)`-tuples in `verts`. -/
theorem findMaxSimplex_spec {maxBits cap p D_v : ℕ} (verts : List (List ℚ))
    (hcap : (verts.length + 1) ^ (p + 1) ≤ cap)
    (hDv : 1 ≤ D_v)
    (hverts : ∀ v ∈ verts, ∃ d : ℕ, 1 ≤ d ∧ d ≤ D_v ∧
      ∀ j : Fin p, ∃ z : ℤ, z.natAbs ≤ D_v ∧ (d : ℚ) * v.getD j.val 0 = (z : ℚ))
    (hbits : (p.factorial * (D_v ^ (2 * p * p) * (2 * D_v ^ (2 * p * p + 1))) ^ p).size ≤
      maxBits) :
    let res := findMaxSimplex maxBits cap p verts
    ((∃ w : Fin (p + 1) → Fin verts.length,
        (simplexMatrix fun (k : Fin (p + 1)) (r : Fin p) =>
          ((verts[w k]).getD r.val 0 : ℝ)).det ≠ 0) ↔ res.isSome) ∧
    ∀ vs, res = some vs →
      vs.length = p + 1 ∧ (∀ v ∈ vs, v ∈ verts) ∧
      (simplexMatrix fun (k : Fin (p + 1)) (r : Fin p) =>
        ((vs.getD k.val []).getD r.val 0 : ℝ)).det ≠ 0 ∧
      ∀ w : Fin (p + 1) → Fin verts.length,
        |(simplexMatrix fun (k : Fin (p + 1)) (r : Fin p) =>
          ((verts[w k]).getD r.val 0 : ℝ)).det| ≤
          |(simplexMatrix fun (k : Fin (p + 1)) (r : Fin p) =>
            ((vs.getD k.val []).getD r.val 0 : ℝ)).det| := by
  -- First prove `ratDet maxBits p (simplexMatList p vs)` is exact whenever `vs` has `p + 1` entries
  -- drawn from `verts`.
  have hdet_exact : ∀ vs : List (List ℚ), vs.length = p + 1 → (∀ v ∈ vs, v ∈ verts) →
      ((ratDet maxBits p (simplexMatList p vs) : ℚ) : ℝ) =
        (simplexMatrix fun (k : Fin (p + 1)) (r : Fin p) =>
          ((vs.getD k.val []).getD r.val 0 : ℝ)).det := by
    intro vs hvslen hvmem
    have hvs_b : ∀ k : Fin (p + 1), ∃ d : ℕ, 1 ≤ d ∧ d ≤ D_v ∧
        ∀ r : Fin p, ∃ z : ℤ, z.natAbs ≤ D_v ∧
          (d : ℚ) * (vs.getD k.val []).getD r.val 0 = (z : ℚ) := by
      intro k
      rw [List.getD_eq_getElem _ _ (hvslen.symm ▸ k.isLt)]
      exact hverts _ (hvmem _ (List.getElem_mem _))
    choose dVec hd1 hdle hdz using hvs_b
    let D₀ : ℕ := ∏ r : Fin p, ∏ c : Fin p, dVec 0 * dVec c.succ
    have hD0_1 : 1 ≤ D₀ := Finset.one_le_prod fun _ _ => Finset.one_le_prod fun c _ =>
      Nat.mul_pos (hd1 0) (hd1 c.succ)
    have hD0_le : D₀ ≤ D_v ^ (2 * p * p) := by
      have h1 : D₀ ≤ ∏ _r : Fin p, ∏ _c : Fin p, D_v ^ 2 := by
        refine Finset.prod_le_prod fun _ _ => Finset.prod_le_prod fun c _ => ?_
        rw [sq]; exact Nat.mul_le_mul (hdle 0) (hdle c.succ)
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_assoc,
        mul_comm, mul_left_comm] using h1
    let B := 2 * D_v ^ (2 * p * p + 1)
    have hB1 : 1 ≤ B := Nat.mul_pos (by decide) (pow_pos hDv _)
    have hmat_rc : ∀ r c : Fin p, ratMatOfList p p (simplexMatList p vs) r c =
        (vs.getD (c.val + 1) []).getD r.val 0 - (vs.getD 0 []).getD r.val 0 := by
      intro r c
      simp only [ratMatOfList_apply, simplexMatList, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range, r.isLt, c.isLt, Option.map_some, Option.getD_some]
    have hM_bound : ∀ r c : Fin p, ∃ z : ℤ, z.natAbs ≤ B ∧
        (D₀ : ℚ) * ratMatOfList p p (simplexMatList p vs) r c = (z : ℚ) := by
      intro r c
      obtain ⟨z1, hz1_le, hz1_eq⟩ := hdz c.succ r
      obtain ⟨z0, hz0_le, hz0_eq⟩ := hdz 0 r
      have hdvd : dVec 0 * dVec c.succ ∣ D₀ :=
        dvd_trans
          (Finset.dvd_prod_of_mem (fun c' : Fin p => dVec 0 * dVec c'.succ) (Finset.mem_univ c))
          (Finset.dvd_prod_of_mem (fun _ : Fin p => ∏ c' : Fin p, dVec 0 * dVec c'.succ)
            (Finset.mem_univ r))
      obtain ⟨q, hq⟩ := hdvd
      let z : ℤ := (q : ℤ) * ((dVec 0 : ℤ) * z1 - (dVec c.succ : ℤ) * z0)
      refine ⟨z, ?_, ?_⟩
      · have hqd0 : q * dVec 0 ≤ D₀ := by
          calc q * dVec 0 ≤ q * dVec 0 * dVec c.succ := Nat.le_mul_of_pos_right _ (hd1 c.succ)
            _ = dVec 0 * dVec c.succ * q := by ring
            _ = D₀ := hq.symm
        have hqdc : q * dVec c.succ ≤ D₀ := by
          calc q * dVec c.succ ≤ q * dVec c.succ * dVec 0 := Nat.le_mul_of_pos_right _ (hd1 0)
            _ = dVec 0 * dVec c.succ * q := by ring
            _ = D₀ := hq.symm
        have hz_eq : z = ((q * dVec 0 : ℕ) : ℤ) * z1 - ((q * dVec c.succ : ℕ) : ℤ) * z0 := by
          dsimp only [z]; push_cast; ring
        calc z.natAbs
            ≤ (((q * dVec 0 : ℕ) : ℤ) * z1).natAbs + (((q * dVec c.succ : ℕ) : ℤ) * z0).natAbs := by
              rw [hz_eq]; exact Int.natAbs_sub_le _ _
          _ = q * dVec 0 * z1.natAbs + q * dVec c.succ * z0.natAbs := by simp [Int.natAbs_mul]
          _ ≤ D₀ * D_v + D₀ * D_v :=
              Nat.add_le_add (Nat.mul_le_mul hqd0 hz1_le) (Nat.mul_le_mul hqdc hz0_le)
          _ ≤ D_v ^ (2 * p * p) * D_v + D_v ^ (2 * p * p) * D_v :=
              Nat.add_le_add (Nat.mul_le_mul_right D_v hD0_le) (Nat.mul_le_mul_right D_v hD0_le)
          _ = B := by dsimp only [B]; rw [pow_succ]; ring
      · rw [hmat_rc r c, hq]
        push_cast [z]
        calc ((dVec 0 : ℚ) * (dVec c.succ : ℚ) * (q : ℚ)) *
              ((vs.getD (c.val + 1) []).getD r.val 0 - (vs.getD 0 []).getD r.val 0)
            = (q : ℚ) * ((dVec 0 : ℚ) *
                ((dVec c.succ : ℚ) * (vs.getD (c.val + 1) []).getD r.val 0) -
                (dVec c.succ : ℚ) * ((dVec 0 : ℚ) * (vs.getD 0 []).getD r.val 0)) := by ring
          _ = (q : ℚ) * ((dVec 0 : ℚ) * (z1 : ℚ) - (dVec c.succ : ℚ) * (z0 : ℚ)) := by
              simp only [Fin.val_succ, Fin.val_zero] at hz1_eq hz0_eq
              rw [hz1_eq, hz0_eq]
    have hdet_eq := ratDet_eq_det (simplexMatList p vs)
      (by simp [simplexMatList]) (fun row hrow => by
        simp only [simplexMatList, List.mem_map, List.mem_range] at hrow
        obtain ⟨_, _, rfl⟩ := hrow; simp)
      hD0_1 hB1 hM_bound
      (le_trans (Nat.size_le_size (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right B hD0_le) p))) hbits)
    rw [hdet_eq]
    have hmap : (Rat.castHom ℝ).mapMatrix (ratMatOfList p p (simplexMatList p vs)) =
        simplexMatrix fun k r => ((vs.getD k.val []).getD r.val 0 : ℝ) := by
      ext r c
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom,
        simplexMatrix_apply, hmat_rc r c]
      push_cast; rfl
    rw [← hmap, ← RingHom.map_det]; rfl
  obtain ⟨_, htuples_sound, htuples_comp⟩ :=
    incrTuplesClamped_spec (m := verts.length) (p := p + 1) hcap
  -- Fold invariant over any prefix `L` of `incrTuplesClamped cap verts.length (p + 1)`:
  have hfold_inv : ∀ (L : List (List ℕ)),
      (∀ idxs ∈ L, idxs.length = p + 1 ∧ ∀ x ∈ idxs, x < verts.length) →
      let best := L.foldl (findMaxSimplexStep maxBits p verts) none
      (best = none → ∀ idxs ∈ L,
        (simplexMatrix (p := p) fun k r =>
          (((idxs.map (verts.getD · [])).getD k.val []).getD r.val 0 : ℝ)).det = 0) ∧
      ∀ bd vs, best = some (bd, vs) →
        vs.length = p + 1 ∧ (∀ v ∈ vs, v ∈ verts) ∧
        (bd : ℝ) = |(simplexMatrix (p := p) fun k r => ((vs.getD k.val []).getD r.val 0 : ℝ)).det| ∧
        0 < bd ∧
        ∀ idxs ∈ L,
          |(simplexMatrix (p := p) fun k r =>
            (((idxs.map (verts.getD · [])).getD k.val []).getD r.val 0 : ℝ)).det| ≤
            (bd : ℝ) := by
    intro L hL
    induction L using List.reverseRecOn with
    | nil =>
      refine ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
    | append_singleton L idxs ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hnone, hsome⟩ := ih fun s hs => hL s (List.mem_append_left _ hs)
      obtain ⟨hilen, hilt⟩ := hL idxs (by simp)
      set prev := L.foldl (findMaxSimplexStep maxBits p verts) none
      set vs := idxs.map (verts.getD · [])
      have hvs_len : vs.length = p + 1 := by simp [vs, hilen]
      have hvs_mem : ∀ v ∈ vs, v ∈ verts := by
        intro v hv; simp only [vs, List.mem_map] at hv
        obtain ⟨x, hx, rfl⟩ := hv
        rw [List.getD_eq_getElem _ _ (hilt x hx)]; exact List.getElem_mem _
      have hraw := hdet_exact vs hvs_len hvs_mem
      set raw := ratDet maxBits p (simplexMatList p vs)
      set d := if raw < 0 then -raw else raw
      have hd_eq : (d : ℝ) =
          |(simplexMatrix (p := p) fun k r => ((vs.getD k.val []).getD r.val 0 : ℝ)).det| := by
        rw [← hraw]; dsimp only [d]; split_ifs with hlt
        · rw [Rat.cast_neg, abs_of_neg (by exact_mod_cast hlt)]
        · rw [abs_of_nonneg (by exact_mod_cast not_lt.mp hlt)]
      have hstep_eq : ∀ prev', findMaxSimplexStep maxBits p verts prev' idxs =
          if 0 < d then
            match prev' with
            | none => some (d, vs)
            | some (bd, _) => if bd < d then some (d, vs) else prev'
          else prev' := fun _ => rfl
      rw [hstep_eq prev]
      by_cases hd0 : 0 < d
      · simp only [hd0, ↓reduceIte]
        cases hprev : prev with
        | none =>
          refine ⟨fun h => by simp at h, fun bd vs' h => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨hvs_len, hvs_mem, hd_eq, hd0, fun s hs => ?_⟩
          simp only [List.mem_append, List.mem_singleton] at hs
          rcases hs with hs | rfl
          · rw [hnone hprev s hs, abs_zero]; exact_mod_cast le_of_lt hd0
          · exact le_of_eq hd_eq.symm
        | some pr =>
          rcases pr with ⟨bd0, vs0⟩
          obtain ⟨h0len, h0mem, h0eq, h0pos, h0max⟩ := hsome bd0 vs0 hprev
          by_cases hlt : bd0 < d
          · simp only [hlt, ↓reduceIte]
            refine ⟨fun h => by simp at h, fun bd vs' h => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            refine ⟨hvs_len, hvs_mem, hd_eq, hd0, fun s hs => ?_⟩
            simp only [List.mem_append, List.mem_singleton] at hs
            rcases hs with hs | rfl
            · exact le_trans (h0max s hs) (by exact_mod_cast le_of_lt hlt)
            · exact le_of_eq hd_eq.symm
          · simp only [hlt, ↓reduceIte]
            refine ⟨fun h => by simp at h, fun bd vs' h => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            refine ⟨h0len, h0mem, h0eq, h0pos, fun s hs => ?_⟩
            simp only [List.mem_append, List.mem_singleton] at hs
            rcases hs with hs | rfl
            · exact h0max s hs
            · rw [← hd_eq]; exact_mod_cast not_lt.mp hlt
      · simp only [hd0, ↓reduceIte]
        have hdet0 :
            (simplexMatrix (p := p) fun k r => ((vs.getD k.val []).getD r.val 0 : ℝ)).det = 0 := by
          have hd_le0 : (d : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hd0
          have hnn :
              0 ≤ |(simplexMatrix (p := p) fun k r => ((vs.getD k.val []).getD r.val 0 : ℝ)).det| :=
            abs_nonneg _
          rw [← hd_eq] at hnn
          exact abs_eq_zero.mp (hd_eq.symm.trans (le_antisymm hd_le0 hnn))
        refine ⟨fun hp s hs => ?_, fun bd vs' hp => ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hs
          rcases hs with hs | rfl
          · exact hnone hp s hs
          · exact hdet0
        · obtain ⟨h0len, h0mem, h0eq, h0pos, h0max⟩ := hsome bd vs' hp
          refine ⟨h0len, h0mem, h0eq, h0pos, fun s hs => ?_⟩
          simp only [List.mem_append, List.mem_singleton] at hs
          rcases hs with hs | rfl
          · exact h0max s hs
          · rw [hdet0, abs_zero]; exact_mod_cast le_of_lt h0pos
  set tuples := incrTuplesClamped cap verts.length (p + 1)
  obtain ⟨hnone, hsome⟩ := hfold_inv tuples fun s hs =>
    let h := htuples_sound s hs; ⟨h.1, h.2.1⟩
  set best := tuples.foldl (findMaxSimplexStep maxBits p verts) none
  -- Helper: any `(p + 1)`-tuple `w` with nonzero simplex determinant is injective, so sorting `w`
  -- yields a member of `tuples` with identical `|det|`.
  have hw_in_tuples : ∀ w : Fin (p + 1) → Fin verts.length,
      (simplexMatrix (p := p) fun k r => ((verts[w k]).getD r.val 0 : ℝ)).det ≠ 0 →
      ∃ idxs ∈ tuples,
        |(simplexMatrix (p := p) fun k r =>
            (((idxs.map (verts.getD · [])).getD k.val []).getD r.val 0 : ℝ)).det| =
          |(simplexMatrix (p := p) fun k r => ((verts[w k]).getD r.val 0 : ℝ)).det| := by
    intro w hw_det
    have hw_inj : Function.Injective w := by
      intro k₁ k₂ heq
      by_contra hne
      let σ : Equiv.Perm (Fin (p + 1)) := Equiv.swap 0 k₁
      let w' := w ∘ σ
      have hdet' :
          (simplexMatrix (p := p) fun k r => ((verts[w' k]).getD r.val 0 : ℝ)).det = 0 := by
        let k₂' := σ.symm k₂
        have hk₂'_ne : k₂' ≠ 0 := by
          intro h0
          have : k₂ = σ 0 := by
            rw [← h0]; exact (Equiv.apply_symm_apply σ k₂).symm
          rw [Equiv.swap_apply_left] at this
          exact hne this.symm
        obtain ⟨c, hc⟩ := Fin.eq_succ_of_ne_zero hk₂'_ne
        have hcol0 : ∀ r : Fin p,
            simplexMatrix (p := p) (fun k r => ((verts[w' k]).getD r.val 0 : ℝ)) r c = 0 := by
          intro r
          have h1 : w' c.succ = w k₂ := by
            dsimp only [w', Function.comp_apply]
            rw [← hc]; dsimp only [k₂']; rw [Equiv.apply_symm_apply]
          have h2 : w' 0 = w k₁ := by
            dsimp only [w', Function.comp_apply, σ]; rw [Equiv.swap_apply_left]
          simp only [simplexMatrix_apply, h1, h2, heq, sub_self]
        exact Matrix.det_eq_zero_of_column_eq_zero c hcol0
      have habs := abs_det_simplexMatrix_perm (p := p)
        (fun k r => ((verts[w k]).getD r.val 0 : ℝ)) σ
      change |(simplexMatrix (p := p) fun k r => ((verts[w' k]).getD r.val 0 : ℝ)).det| = _ at habs
      rw [hdet', abs_zero] at habs
      exact hw_det (abs_eq_zero.mp habs.symm)
    let σ : Equiv.Perm (Fin (p + 1)) := Tuple.sort w
    let w' : Fin (p + 1) → Fin verts.length := w ∘ σ
    have hw'_mono : StrictMono w' :=
      (Tuple.monotone_sort w).strictMono_of_injective (hw_inj.comp σ.injective)
    let idxs := List.ofFn fun i : Fin (p + 1) => (w' i).val
    have hidxs_mem : idxs ∈ tuples := htuples_comp w' hw'_mono
    refine ⟨idxs, hidxs_mem, ?_⟩
    have hfun : (fun k : Fin (p + 1) => fun r : Fin p =>
        (((idxs.map (verts.getD · [])).getD k.val []).getD r.val 0 : ℝ)) =
        fun k r => ((verts[w' k]).getD r.val 0 : ℝ) := by
      funext k r
      rw [List.getD_eq_getElem (l := idxs.map _) _ (by simp [idxs, k.isLt]), List.getElem_map]
      simp only [idxs, List.getElem_ofFn]
      rw [List.getD_eq_getElem (l := verts) _ (w' k).isLt]; rfl
    rw [hfun]
    exact abs_det_simplexMatrix_perm (p := p) (fun k r => ((verts[w k]).getD r.val 0 : ℝ)) σ
  have hres_eq : findMaxSimplex maxBits cap p verts = best.map Prod.snd := rfl
  refine ⟨?_, ?_⟩
  · rw [hres_eq]
    constructor
    · rintro ⟨w, hw_det⟩
      obtain ⟨idxs, hidxs_mem, hidxs_eq⟩ := hw_in_tuples w hw_det
      cases hbest : best with
      | none =>
        have h0 := hnone hbest idxs hidxs_mem
        rw [h0, abs_zero] at hidxs_eq
        exact absurd (abs_eq_zero.mp hidxs_eq.symm) hw_det
      | some pr => simp
    · intro hisSome
      cases hbest : best with
      | none => simp [hbest] at hisSome
      | some pr =>
        rcases pr with ⟨bd, vs⟩
        obtain ⟨hvslen, hvsmem, hbeq, hbpos, _⟩ := hsome bd vs hbest
        have hchoose : ∀ k : Fin (p + 1),
            ∃ idx : Fin verts.length, verts[idx] = vs.getD k.val [] := by
          intro k
          have hm : vs.getD k.val [] ∈ verts := by
            rw [List.getD_eq_getElem _ _ (hvslen.symm ▸ k.isLt)]
            exact hvsmem _ (List.getElem_mem _)
          obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hm
          exact ⟨⟨i, hi⟩, heq⟩
        choose w hw using hchoose
        refine ⟨w, ?_⟩
        have hfun : (fun k : Fin (p + 1) => fun r : Fin p => ((verts[w k]).getD r.val 0 : ℝ)) =
            fun k r => ((vs.getD k.val []).getD r.val 0 : ℝ) := by
          funext k r; rw [hw k]
        rw [hfun]
        intro h0
        rw [h0, abs_zero] at hbeq
        have hposR : (0 : ℝ) < (bd : ℝ) := by exact_mod_cast hbpos
        linarith
  · intro vs hvs
    rw [hres_eq] at hvs
    cases hbest : best with
    | none => simp [hbest] at hvs
    | some pr =>
      rcases pr with ⟨bd, vs'⟩
      simp only [hbest, Option.map_some, Option.some.injEq] at hvs
      subst hvs
      obtain ⟨hvslen, hvsmem, hbeq, hbpos, hmax⟩ := hsome bd vs' hbest
      refine ⟨hvslen, hvsmem, ?_, fun w => ?_⟩
      · intro h0; rw [h0, abs_zero] at hbeq
        have hposR : (0 : ℝ) < (bd : ℝ) := by exact_mod_cast hbpos
        linarith
      · by_cases hw0 :
            (simplexMatrix (p := p) fun k r => ((verts[w k]).getD r.val 0 : ℝ)).det = 0
        · rw [hw0, abs_zero]; exact abs_nonneg _
        · obtain ⟨idxs, hidxs_mem, hidxs_eq⟩ := hw_in_tuples w hw0
          rw [← hidxs_eq, ← hbeq]
          exact hmax idxs hidxs_mem

end

end Papers.arxiv_2312_01804
