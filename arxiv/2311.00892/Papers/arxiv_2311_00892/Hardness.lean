module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cohen-Addad, Chenglin Fan, Suprovat
   Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, Tony Chang Wang, "A PTAS for
   $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals", arXiv:2311.00892,
   https://arxiv.org/abs/2311.00892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00892.Defs
public import Papers.arxiv_2311_00892.RealAlgebraicSolver
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.PCP.Approximation.SetCover.LundYannakakis
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardness of Approximation for $\ell_0$-Low Rank Approximation (`main.tex` §5, `thm:hardness`)

Formalizes Section 5 (`main.tex:1476–1514`): the polynomial-time gap-preserving reduction from
Exact-Yes Set Cover (`ExactGapSetCoverFn`) to $\ell_0$-Low Rank Approximation (`GapL0LRAFn`),
using `CslibFrontier`'s certified polynomial-time Bareiss–Jordan rational linear algebra
(`ratKernelBasis_computableInPolyTime`, `ratSolve_computableInPolyTime`) and Lund–Yannakakis
Label-Cover-to-Set-Cover reduction (`LundYannakakis.lean`):

1. **Reduction construction & polynomial time (`setCoverToL0LRA`,
   `computableInPolyTime_setCoverToL0LRA`)**: builds the `{0, 1}` incidence matrix `A`, computes a
   rational kernel basis `b₁, ..., b_k` and a particular solution `w` to `A w = -1` via
   `ratKernelBasis` and `ratSolve`, and outputs `M ∈ ℚ^{m × ((m + 1)k + 1)}` (or the canonical
   rank-`0` all-ones fallback `J_{m+1}` when `A w = -1` is infeasible).
2. **Completeness & Soundness (`colSpace_eq_ker_of_diffCount_le`, `setCoverToL0LRA_complete`,
   `setCoverToL0LRA_sound`)**: proves Claim `main.tex:1507–1512`, exact-cover completeness
   `M.opt ≤ ℓ`, and unconditional soundness `S.optCoverSize ≤ M.opt` for every coverable `S`.
3. **Logarithmic-gap reduction (`polyTimeReducible_exactGapSetCoverFn_gapL0LRAFn`,
   `gapL0LRA_log_npHard_of_exactGapSetCover_log_npHard`, `exists_l0LRA_log_gap`)**: proves Theorem
   `thm:hardness` from Theorem `thm:set-cover` (`ExactGapSetCoverFn` with `Ω(log n)` gap) and
   constructs per-instance `Ω(log N)`-gap $\ell_0$-LRA instances from low-soundness Label Cover.
4. **Unconditional constant-factor NP-hardness (`setSystemOf_exact_complete`,
   `exactGapSetCover_npHard_const`, `gapL0LRA_npHard_const`, `P_eq_NP_of_l0LRA_approx_const`)**:
   proves that Lund–Yannakakis `setSystemOf` yields an exact set cover in the YES case, establishing
   unconditional NP-hardness of `GapL0LRA c` for every constant `c > 1` on standard Lean axioms.

## Main definitions

* `incidenceTable`: `{0, 1}` rational incidence matrix `A` of a `SetSystem`.
* `setCoverToL0LRA`: polynomial-time reduction `(S, ℓ) ↦ (M, ℓ)` (`main.tex:1497–1502`).

## Main results

* `computableInPolyTime_setCoverToL0LRA`: `Turing.MultiTapeTM.ComputableInPolyTime` certificate.
* `colSpace_eq_ker_of_diffCount_le`: Claim (`main.tex:1507–1512`).
* `setCoverToL0LRA_complete`, `setCoverToL0LRA_sound`: completeness & soundness.
* `polyTimeReducible_exactGapSetCoverFn_gapL0LRAFn`,
  `gapL0LRA_log_npHard_of_exactGapSetCover_log_npHard`: Theorem `thm:hardness` (`main.tex:1480`).
* `setSystemOf_exact_complete`, `exactGapSetCover_npHard_const`, `gapL0LRA_npHard_const`,
  `P_eq_NP_of_l0LRA_approx_const`: unconditional constant-factor NP-hardness.
* `exists_l0LRA_log_gap`: per-instance `Ω(log N)`-gap $\ell_0$-LRA family.
-/

public section

namespace Papers.arxiv_2311_00892

open Finset Matrix Cslib.Complexity Cslib.LinearAlgebra Cslib.PCP Cslib.PCP.Encoded
  Turing.MultiTapeTM
open scoped BigOperators Cslib.LinearAlgebra.RatTable Cslib.LinearAlgebra.LinearSystemInput
  Cslib.LinearAlgebra.LinearSolveResult

private theorem list_getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Construction of the Section 5 reduction (`main.tex:1497–1502`) -/

/-- `{0, 1}` rational incidence matrix `A ∈ ℚ^{|ground| × |sets|}` of a `SetSystem`
(`main.tex:1497`), with `A_{i, j} = 1` iff `S.ground[i] ∈ S.sets[j]`. -/
@[expose] def incidenceTable (S : SetSystem) : RatTable :=
  ⟨S.ground.length, S.sets.length,
    S.ground.map fun u => S.sets.map fun s => if s.contains u then (1 : ℚ) else 0⟩

/-- Entrywise evaluation of `(incidenceTable S).toMatrix`. -/
theorem incidenceTable_toMatrix_apply (S : SetSystem)
    (i : Fin (incidenceTable S).numRows) (j : Fin (incidenceTable S).numCols) :
    (incidenceTable S).toMatrix i j =
      if S.ground[i.val]'i.isLt ∈ S.sets[j.val]'j.isLt then (1 : ℚ) else 0 := by
  have hi : i.val < S.ground.length := i.isLt
  have hj : j.val < S.sets.length := j.isLt
  rw [Cslib.RowTable.toMatrix_apply, Cslib.RowTable.entry]
  change ((S.ground.map fun u => S.sets.map fun s =>
      if s.contains u then (1 : ℚ) else 0).getD i.val []).getD j.val 0 = _
  have hrow : (S.ground.map fun u => S.sets.map fun s =>
      if s.contains u then (1 : ℚ) else 0).getD i.val [] =
      S.sets.map fun s => if s.contains (S.ground[i.val]'hi) then (1 : ℚ) else 0 := by
    rw [list_getD_eq _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
  rw [hrow, list_getD_eq _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    List.contains_eq_mem]
  simp only [decide_eq_true_eq]
  rfl

private def setCoverNoneInst (p : SetSystem × ℕ) : L0LRAInstance :=
  ⟨p.1.sets.length + 1,
    List.replicate (p.1.sets.length + 1) (List.replicate (p.1.sets.length + 1) (1 : ℚ)), 0⟩

private def setCoverSomeInst (p : SetSystem × ℕ) (w : List ℚ) : L0LRAInstance :=
  let basis := ratKernelBasis (incidenceTable p.1)
  let m := p.1.sets.length
  let k := basis.length
  ⟨(m + 1) * k + 1,
    (List.range m).map fun r =>
      (List.replicate (m + 1) (basis.map fun b => b.getD r 0)).flatten ++ [w.getD r 0],
    k⟩

/-- Section 5 reduction `(S, ℓ) ↦ (M, ℓ)` from Exact-Yes Set Cover to $\ell_0$-Low Rank
Approximation (`main.tex:1497–1502`). When `A w = -1` is consistent, `M` is the
`m × ((m + 1)k + 1)` matrix consisting of `m + 1` copies of the kernel basis `b₁, ..., b_k`
followed by `w`, with target rank `k`; otherwise `M` is the `(m + 1) × (m + 1)` all-ones matrix
with target rank `0` (so `M.opt = (m + 1)^2 ≥ m ≥ optCoverSize S`). -/
def setCoverToL0LRA (p : SetSystem × ℕ) : L0LRAInstance × ℕ :=
  ((ratSolve ⟨incidenceTable p.1, List.replicate p.1.ground.length (-1 : ℚ)⟩).solution.elim
    (setCoverNoneInst p) (setCoverSomeInst p), p.2)

/-- `setCoverToL0LRA` preserves the target threshold `ℓ`. -/
theorem setCoverToL0LRA_snd (p : SetSystem × ℕ) : (setCoverToL0LRA p).2 = p.2 := by
  rfl

/-- `setCoverToL0LRA` always produces a well-formed `L0LRAInstance`. -/
theorem setCoverToL0LRA_wellFormed (p : SetSystem × ℕ) :
    (setCoverToL0LRA p).1.WellFormed := by
  unfold setCoverToL0LRA
  dsimp only
  cases hsol : (ratSolve ⟨incidenceTable p.1, List.replicate p.1.ground.length (-1 : ℚ)⟩).solution
  · simp only [Option.elim_none, setCoverNoneInst]
    rw [L0LRAInstance.wellFormed_iff]
    intro r hr
    obtain ⟨_, rfl⟩ := List.mem_replicate.1 hr
    exact List.length_replicate
  · simp only [Option.elim_some, setCoverSomeInst]
    rw [L0LRAInstance.wellFormed_iff]
    intro r hr
    obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hr
    simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul, List.length_map, List.length_singleton]

/-- Upper bound `maxDim ≤ (S.sets.length + 1) ^ 2` on the matrix dimension of `setCoverToL0LRA`. -/
theorem setCoverToL0LRA_maxDim_le (p : SetSystem × ℕ) :
    (setCoverToL0LRA p).1.maxDim ≤ (p.1.sets.length + 1) ^ 2 := by
  have hkLe : (ratKernelBasis (incidenceTable p.1)).length ≤ p.1.sets.length := by
    have hspec := rationalElim_spec (incidenceTable p.1)
    have hlen : (rationalElim (incidenceTable p.1)).kernelBasis.length =
        (incidenceTable p.1).numCols - (rationalElim (incidenceTable p.1)).rank :=
      hspec.2.2.2.2.2.2.2.2.2.2.1
    change (rationalElim (incidenceTable p.1)).kernelBasis.length ≤ p.1.sets.length
    have hnc : (incidenceTable p.1).numCols = p.1.sets.length := rfl
    omega
  rw [L0LRAInstance.maxDim_eq, L0LRAInstance.nRows_eq]
  unfold setCoverToL0LRA
  dsimp only
  cases hsol : (ratSolve ⟨incidenceTable p.1, List.replicate p.1.ground.length (-1 : ℚ)⟩).solution
  · simp only [Option.elim_none, setCoverNoneInst, List.length_replicate, max_self]
    nlinarith
  · simp only [Option.elim_some, setCoverSomeInst, List.length_map, List.length_range]
    refine max_le (by nlinarith) ?_
    nlinarith

/-! ### Polynomial-time computability of `setCoverToL0LRA` -/

private theorem computableInPolyTime_l0LRAInstanceMk {α : Type} {enc : α ↪ List Bool}
    {nCols : α → ℕ} {rows : α → List (List ℚ)} {rank : α → ℕ}
    (hnCols : ComputableInPolyTime nCols enc encNat)
    (hrows : ComputableInPolyTime rows enc (encList (encList encRat)))
    (hrank : ComputableInPolyTime rank enc encNat) :
    ComputableInPolyTime (fun x => L0LRAInstance.mk (nCols x) (rows x) (rank x))
      enc encL0LRAInstance :=
  (ComputableInPolyTime.of_eq (f := fun p : (ℕ × List (List ℚ)) × ℕ =>
      L0LRAInstance.mk p.1.1 p.1.2 p.2) (fun _ => rfl)).comp ((hnCols.prod hrows).prod hrank)

/-- `incidenceTable` is computable in polynomial time on multi-tape Turing machines. -/
theorem computableInPolyTime_incidenceTable :
    ComputableInPolyTime incidenceTable encSetSystem RatTable.enc := by
  unfold incidenceTable
  have hGround : ComputableInPolyTime SetSystem.ground encSetSystem (encList encNat) :=
    computableInPolyTime_setSystemGround
  have hSets : ComputableInPolyTime SetSystem.sets encSetSystem (encList (encList encNat)) :=
    computableInPolyTime_setSystemSets
  have hRows : ComputableInPolyTime
      (fun S : SetSystem => S.ground.map fun u => S.sets.map fun s =>
        if s.contains u then (1 : ℚ) else 0)
      encSetSystem (encList (encList encRat)) := by
    refine ComputableInPolyTime.mapWithInput hGround ?_
    refine ComputableInPolyTime.mapWithInput (hSets.comp (by fun_prop)) ?_
    have hcont : ComputableInPolyTime
        (fun p : (SetSystem × ℕ) × List ℕ => p.2.contains p.1.2)
        (encPair (encPair encSetSystem encNat) (encList encNat)) encBool :=
      ComputableInPolyTime.contains (by fun_prop) (by fun_prop)
    exact hcont.ite (by fun_prop) (by fun_prop)
  have hNumRows : ComputableInPolyTime (fun S : SetSystem => S.ground.length)
      encSetSystem encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hGround
  have hNumCols : ComputableInPolyTime (fun S : SetSystem => S.sets.length)
      encSetSystem encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hSets
  have hMk : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℚ) => (⟨p.1.1, p.1.2, p.2⟩ : RatTable))
      (encPair (encPair encUnary encUnary) (encList (encList encRat))) RatTable.enc := by
    fun_prop
  exact hMk.comp ((hNumRows.prod hNumCols).prod hRows)

private theorem computableInPolyTime_linearSystemMk :
    ComputableInPolyTime
      (fun q : RatTable × List ℚ => (⟨q.1, q.2⟩ : LinearSystemInput))
      (encPair RatTable.enc (encList encRat)) LinearSystemInput.enc := by
  fun_prop

private theorem computableInPolyTime_solveSolution :
    ComputableInPolyTime LinearSolveResult.solution
      LinearSolveResult.enc (encOption (encList encRat)) := by
  fun_prop

private theorem computableInPolyTime_setCoverNoneInst :
    ComputableInPolyTime setCoverNoneInst encSetCover encL0LRAInstance := by
  have hSets : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets)
      encSetCover (encList (encList encNat)) :=
    computableInPolyTime_setSystemSets.comp (by fun_prop)
  have hmU : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets.length)
      encSetCover encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hSets
  have hmB : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets.length)
      encSetCover encNat :=
    ComputableInPolyTime.length_list_binary' hSets
  have hm1U : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets.length + 1)
      encSetCover encUnary :=
    ComputableInPolyTime.unary_add' hmU (by fun_prop)
  have hm1B : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets.length + 1)
      encSetCover encNat :=
    ComputableInPolyTime.binary_add' hmB (by fun_prop)
  have hRow1 : ComputableInPolyTime
      (fun p : SetSystem × ℕ => List.replicate (p.1.sets.length + 1) (1 : ℚ))
      encSetCover (encList encRat) :=
    ComputableInPolyTime.replicate hm1U (by fun_prop)
  have hRows : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        List.replicate (p.1.sets.length + 1) (List.replicate (p.1.sets.length + 1) (1 : ℚ)))
      encSetCover (encList (encList encRat)) :=
    ComputableInPolyTime.replicate hm1U hRow1
  exact computableInPolyTime_l0LRAInstanceMk hm1B hRows (by fun_prop)

private theorem computableInPolyTime_congr {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f g : α → β} (hf : ComputableInPolyTime f encIn encOut)
    (h : ∀ x, f x = g x) : ComputableInPolyTime g encIn encOut :=
  (funext h) ▸ hf

private theorem computableInPolyTime_setCoverSomeRow :
    ComputableInPolyTime
      (fun x : ((SetSystem × ℕ) × List ℚ) × ℕ =>
        (List.replicate (x.1.1.1.sets.length + 1)
          ((ratKernelBasis (incidenceTable x.1.1.1)).map fun b => b.getD x.2 0)).flatten ++
        [x.1.2.getD x.2 0])
      (encPair (encPair encSetCover (encList encRat)) encUnary) (encList encRat) := by
  let encX := encPair (encPair encSetCover (encList encRat)) encUnary
  have hPW : ComputableInPolyTime (fun x : ((SetSystem × ℕ) × List ℚ) × ℕ => x.1)
      encX (encPair encSetCover (encList encRat)) :=
    ComputableInPolyTime.fst (encPair encSetCover (encList encRat)) encUnary
  have hP : ComputableInPolyTime (fun x : ((SetSystem × ℕ) × List ℚ) × ℕ => x.1.1)
      encX encSetCover :=
    (ComputableInPolyTime.fst encSetCover (encList encRat)).comp hPW
  have hS : ComputableInPolyTime (fun x : ((SetSystem × ℕ) × List ℚ) × ℕ => x.1.1.1)
      encX encSetSystem :=
    (ComputableInPolyTime.fst encSetSystem encNat).comp hP
  have hW : ComputableInPolyTime (fun x : ((SetSystem × ℕ) × List ℚ) × ℕ => x.1.2)
      encX (encList encRat) :=
    (ComputableInPolyTime.snd encSetCover (encList encRat)).comp hPW
  have hIdx : ComputableInPolyTime (fun x : ((SetSystem × ℕ) × List ℚ) × ℕ => x.2)
      encX encUnary :=
    ComputableInPolyTime.snd (encPair encSetCover (encList encRat)) encUnary
  have hBasis : ComputableInPolyTime
      (fun x : ((SetSystem × ℕ) × List ℚ) × ℕ => ratKernelBasis (incidenceTable x.1.1.1))
      encX (encList (encList encRat)) :=
    computableInPolyTime_congr
      (ratKernelBasis_computableInPolyTime.comp (computableInPolyTime_incidenceTable.comp hS))
      fun _ => rfl
  have hmU : ComputableInPolyTime
      (fun x : ((SetSystem × ℕ) × List ℚ) × ℕ => x.1.1.1.sets.length)
      encX encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp
      (computableInPolyTime_setSystemSets.comp hS)
  have hm1U : ComputableInPolyTime
      (fun x : ((SetSystem × ℕ) × List ℚ) × ℕ => x.1.1.1.sets.length + 1)
      encX encUnary :=
    ComputableInPolyTime.unary_add' hmU (ComputableInPolyTime.const 1)
  have hBMap : ComputableInPolyTime
      (fun x : ((SetSystem × ℕ) × List ℚ) × ℕ =>
        (ratKernelBasis (incidenceTable x.1.1.1)).map fun b => b.getD x.2 0)
      encX (encList encRat) :=
    ComputableInPolyTime.mapWithInput hBasis
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.snd encX (encList encRat))
        (hIdx.comp (ComputableInPolyTime.fst encX (encList encRat))) 0)
  have hLeft : ComputableInPolyTime
      (fun x : ((SetSystem × ℕ) × List ℚ) × ℕ =>
        (List.replicate (x.1.1.1.sets.length + 1)
          ((ratKernelBasis (incidenceTable x.1.1.1)).map fun b => b.getD x.2 0)).flatten)
      encX (encList encRat) :=
    computableInPolyTime_congr
      ((ComputableInPolyTime.flatten encRat).comp (ComputableInPolyTime.replicate hm1U hBMap))
      fun _ => by simp only [Function.comp_apply]
  have hRight : ComputableInPolyTime
      (fun x : ((SetSystem × ℕ) × List ℚ) × ℕ => [x.1.2.getD x.2 0])
      encX (encList encRat) :=
    computableInPolyTime_congr
      ((ComputableInPolyTime.cons encRat).comp
        ((ComputableInPolyTime.listGetDWithInput hW hIdx 0).prod
          (ComputableInPolyTime.const ([] : List ℚ))))
      fun _ => by simp only [Function.comp_apply]
  exact computableInPolyTime_congr
    ((ComputableInPolyTime.listAppend encRat).comp (hLeft.prod hRight))
    fun _ => by simp only [Function.comp_apply]

private theorem computableInPolyTime_setCoverSomeInst :
    ComputableInPolyTime (fun pw : (SetSystem × ℕ) × List ℚ => setCoverSomeInst pw.1 pw.2)
      (encPair encSetCover (encList encRat)) encL0LRAInstance := by
  have hS : ComputableInPolyTime (fun pw : (SetSystem × ℕ) × List ℚ => pw.1.1)
      (encPair encSetCover (encList encRat)) encSetSystem := by fun_prop
  have hSets : ComputableInPolyTime (fun pw : (SetSystem × ℕ) × List ℚ => pw.1.1.sets)
      (encPair encSetCover (encList encRat)) (encList (encList encNat)) :=
    computableInPolyTime_setSystemSets.comp hS
  have hBasis : ComputableInPolyTime
      (fun pw : (SetSystem × ℕ) × List ℚ => ratKernelBasis (incidenceTable pw.1.1))
      (encPair encSetCover (encList encRat)) (encList (encList encRat)) :=
    ratKernelBasis_computableInPolyTime.comp (computableInPolyTime_incidenceTable.comp hS)
  have hmU : ComputableInPolyTime (fun pw : (SetSystem × ℕ) × List ℚ => pw.1.1.sets.length)
      (encPair encSetCover (encList encRat)) encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hSets
  have hmB : ComputableInPolyTime (fun pw : (SetSystem × ℕ) × List ℚ => pw.1.1.sets.length)
      (encPair encSetCover (encList encRat)) encNat :=
    ComputableInPolyTime.length_list_binary' hSets
  have hkB : ComputableInPolyTime
      (fun pw : (SetSystem × ℕ) × List ℚ => (ratKernelBasis (incidenceTable pw.1.1)).length)
      (encPair encSetCover (encList encRat)) encNat :=
    ComputableInPolyTime.length_list_binary' hBasis
  have hm1B : ComputableInPolyTime (fun pw : (SetSystem × ℕ) × List ℚ => pw.1.1.sets.length + 1)
      (encPair encSetCover (encList encRat)) encNat :=
    ComputableInPolyTime.binary_add' hmB (by fun_prop)
  have hColsB : ComputableInPolyTime
      (fun pw : (SetSystem × ℕ) × List ℚ =>
        (pw.1.1.sets.length + 1) * (ratKernelBasis (incidenceTable pw.1.1)).length + 1)
      (encPair encSetCover (encList encRat)) encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul.comp (hm1B.prod hkB)) (by fun_prop)
  have hRows : ComputableInPolyTime
      (fun pw : (SetSystem × ℕ) × List ℚ =>
        (List.range pw.1.1.sets.length).map fun r =>
          (List.replicate (pw.1.1.sets.length + 1)
            ((ratKernelBasis (incidenceTable pw.1.1)).map fun b => b.getD r 0)).flatten ++
          [pw.2.getD r 0])
      (encPair encSetCover (encList encRat)) (encList (encList encRat)) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hmU)
      computableInPolyTime_setCoverSomeRow
  exact computableInPolyTime_l0LRAInstanceMk hColsB hRows hkB

/-- The Section 5 reduction `setCoverToL0LRA` is computable in polynomial time on multi-tape
Turing machines (`Turing.MultiTapeTM.ComputableInPolyTime`). -/
theorem computableInPolyTime_setCoverToL0LRA :
    ComputableInPolyTime setCoverToL0LRA encSetCover encL0LRA := by
  have hS : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1) encSetCover encSetSystem :=
    ComputableInPolyTime.fst encSetSystem encNat
  have hℓ : ComputableInPolyTime (fun p : SetSystem × ℕ => p.2) encSetCover encNat :=
    ComputableInPolyTime.snd encSetSystem encNat
  have hA : ComputableInPolyTime (fun p : SetSystem × ℕ => incidenceTable p.1)
      encSetCover RatTable.enc :=
    computableInPolyTime_congr (computableInPolyTime_incidenceTable.comp hS) fun _ => rfl
  have hGround : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.ground)
      encSetCover (encList encNat) :=
    computableInPolyTime_congr (computableInPolyTime_setSystemGround.comp hS) fun _ => rfl
  have hGroundLenU : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.ground.length)
      encSetCover encUnary :=
    computableInPolyTime_congr ((ComputableInPolyTime.length_list encNat).comp hGround) fun _ => rfl
  have hNeg1 : ComputableInPolyTime (fun _ : SetSystem × ℕ => (-1 : ℚ)) encSetCover encRat :=
    ComputableInPolyTime.const (-1 : ℚ)
  have hRhs : ComputableInPolyTime
      (fun p : SetSystem × ℕ => List.replicate p.1.ground.length (-1 : ℚ))
      encSetCover (encList encRat) :=
    ComputableInPolyTime.replicate hGroundLenU hNeg1
  have hSys : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        (⟨incidenceTable p.1, List.replicate p.1.ground.length (-1 : ℚ)⟩ : LinearSystemInput))
      encSetCover LinearSystemInput.enc :=
    computableInPolyTime_congr (computableInPolyTime_linearSystemMk.comp (hA.prod hRhs))
      fun _ => by simp only [Function.comp_apply]
  have hSolve : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        ratSolve ⟨incidenceTable p.1, List.replicate p.1.ground.length (-1 : ℚ)⟩)
      encSetCover LinearSolveResult.enc :=
    computableInPolyTime_congr (ratSolve_computableInPolyTime.comp hSys)
      fun _ => by simp only [Function.comp_apply]
  have hSol : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        (ratSolve ⟨incidenceTable p.1, List.replicate p.1.ground.length (-1 : ℚ)⟩).solution)
      encSetCover (encOption (encList encRat)) :=
    computableInPolyTime_congr (computableInPolyTime_solveSolution.comp hSolve)
      fun _ => by simp only [Function.comp_apply]
  have hInst : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        (ratSolve ⟨incidenceTable p.1, List.replicate p.1.ground.length (-1 : ℚ)⟩).solution.elim
          (setCoverNoneInst p) (setCoverSomeInst p))
      encSetCover encL0LRAInstance :=
    ComputableInPolyTime.optionElimWithInput hSol
      computableInPolyTime_setCoverNoneInst computableInPolyTime_setCoverSomeInst
  exact computableInPolyTime_congr (hInst.prod hℓ) fun _ => rfl

/-! ### Completeness and Soundness of `setCoverToL0LRA` (`main.tex:1504–1514`) -/

/-- A `ℚ`-linearly independent family of rational vectors remains `ℝ`-linearly independent after
casting entrywise to `ℝ`. -/
private theorem linearIndependent_real_of_rat {k m : ℕ} (v : Fin k → Fin m → ℚ)
    (hli : LinearIndependent ℚ v) :
    LinearIndependent ℝ (fun i r => (v i r : ℝ)) := by
  let M : Matrix (Fin k) (Fin m) ℚ := Matrix.of v
  let G : Matrix (Fin k) (Fin k) ℚ := M * Mᵀ
  have hdetQ : G.det ≠ 0 := by
    rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨c, hcne, hc0⟩
    have hdot : dotProduct (Mᵀ.mulVec c) (Mᵀ.mulVec c) = 0 := by
      have h1 : dotProduct c (G.mulVec c) = 0 := by rw [hc0, dotProduct_zero]
      have h2 : dotProduct c (G.mulVec c) = dotProduct (Mᵀ.mulVec c) (Mᵀ.mulVec c) := by
        simp only [G, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun a _ => by ring
      linarith
    have hM0 : Mᵀ.mulVec c = 0 := by
      ext t
      have hsum : ∑ s : Fin m, (Mᵀ.mulVec c s) ^ 2 = 0 := by
        simpa only [dotProduct, sq] using hdot
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _).1 hsum t
        (Finset.mem_univ t)
      exact sq_eq_zero_iff.1 hsq
    have hlin : ∑ a : Fin k, c a • v a = 0 := by
      ext t
      have ht := congrFun hM0 t
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using ht
    apply hcne
    ext a
    exact Fintype.linearIndependent_iff.1 hli c hlin a
  rw [linearIndependent_iff_det_gram_ne_zero]
  have hmap : Matrix.of (fun i r => (v i r : ℝ)) * (Matrix.of (fun i r => (v i r : ℝ)))ᵀ =
      (Rat.castHom ℝ).mapMatrix G := by
    ext a b
    simp only [G, M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom, Rat.cast_sum, Rat.cast_mul]
  rw [hmap, ← RingHom.map_det]
  exact Rat.cast_ne_zero.2 hdetQ

/-- Entrywise evaluation of the matrix `M` produced in the consistent (`sol.solution = some w`)
branch of `setCoverToL0LRA`. -/
private theorem setCoverToL0LRA_matrix_apply {S : SetSystem} {ℓ : ℕ} {w : List ℚ}
    (hsol : (ratSolve ⟨incidenceTable S, List.replicate S.ground.length (-1 : ℚ)⟩).solution =
      some w) :
    let basis := ratKernelBasis (incidenceTable S)
    let m := S.sets.length
    let k := basis.length
    let I := (setCoverToL0LRA (S, ℓ)).1
    ∃ (hnR : I.nRows = m) (hnC : I.nCols = (m + 1) * k + 1) (_hrk : I.rank = k),
    (∀ (r : Fin I.nRows) (t : Fin (m + 1)) (a : Fin k),
      I.toRealMatrix r ⟨t.val * k + a.val, by rw [hnC]; nlinarith [t.isLt, a.isLt]⟩ =
        ((basis[a.val]'a.isLt).getD r.val 0 : ℝ)) ∧
    (∀ r : Fin I.nRows,
      I.toRealMatrix r ⟨(m + 1) * k, by rw [hnC]; omega⟩ = (w.getD r.val 0 : ℝ)) := by
  intro basis m k I
  have hIeq : I = ⟨(m + 1) * k + 1,
      (List.range m).map fun r =>
        (List.replicate (m + 1) (basis.map fun b => b.getD r 0)).flatten ++ [w.getD r 0],
      k⟩ := by
    change (setCoverToL0LRA (S, ℓ)).1 = _
    unfold setCoverToL0LRA
    dsimp only
    rw [hsol]
    rfl
  have hrowsEq : I.rows = (List.range m).map fun r =>
      (List.replicate (m + 1) (basis.map fun b => b.getD r 0)).flatten ++ [w.getD r 0] :=
    congrArg L0LRAInstance.rows hIeq
  have hnR : I.nRows = m := by
    rw [L0LRAInstance.nRows_eq, hrowsEq]; simp
  have hnC : I.nCols = (m + 1) * k + 1 := congrArg L0LRAInstance.nCols hIeq
  have hrk : I.rank = k := congrArg L0LRAInstance.rank hIeq
  refine ⟨hnR, hnC, hrk, ?_, ?_⟩
  · intro r t a
    rw [L0LRAInstance.toRealMatrix_apply]
    congr 1
    have hrLt : r.val < m := hnR ▸ r.isLt
    have hRow : I.rows.getD r.val [] =
        (List.replicate (m + 1) (basis.map fun b => b.getD r.val 0)).flatten ++
          [w.getD r.val 0] := by
      rw [hrowsEq, list_getD_eq _ _ (by simp [hrLt]), List.getElem_map, List.getElem_range]
    rw [hRow]
    set L := basis.map fun b => b.getD r.val 0
    have hLlen : L.length = k := by simp [L, k]
    have hFlatLen : (List.replicate (m + 1) L).flatten.length = (m + 1) * k := by
      simp [hLlen]
    have hidxLt : t.val * k + a.val < (List.replicate (m + 1) L).flatten.length := by
      rw [hFlatLen]; nlinarith [t.isLt, a.isLt]
    rw [list_getD_eq _ _ (by rw [List.length_append]; exact Nat.lt_add_right _ hidxLt),
      List.getElem_append_left hidxLt]
    -- Show `(List.replicate n L).flatten[t * L.length + a] = L[a]` by induction on `t`.
    have hrep : ∀ (n t' : ℕ) (ht' : t' < n) (ha : a.val < L.length),
        (List.replicate n L).flatten[t' * L.length + a.val]'(by
          simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
          nlinarith) = L[a.val]'ha := by
      intro n
      induction n with
      | zero => intro _ ht'; omega
      | succ n ih =>
        intro t' ht' ha
        cases t' with
        | zero =>
          simp only [List.replicate_succ, List.flatten_cons, zero_mul, zero_add]
          rw [List.getElem_append_left ha]
        | succ t' =>
          simp only [List.replicate_succ, List.flatten_cons]
          have hge : L.length ≤ (t' + 1) * L.length + a.val := by nlinarith
          rw [List.getElem_append_right hge]
          have hsub : (t' + 1) * L.length + a.val - L.length = t' * L.length + a.val := by
            rw [Nat.add_mul, one_mul]; omega
          simpa only [hsub] using ih t' (by omega) ha
    have hget := hrep (m + 1) t.val t.isLt (hLlen.symm ▸ a.isLt)
    have hEqIdx : t.val * k + a.val = t.val * L.length + a.val := by rw [hLlen]
    calc (List.replicate (m + 1) L).flatten[t.val * k + a.val]
        = (List.replicate (m + 1) L).flatten[t.val * L.length + a.val]'(by
            rw [← hEqIdx]; exact hidxLt) := by congr 1
      _ = L[a.val]'(hLlen.symm ▸ a.isLt) := hget
      _ = (basis[a.val]'a.isLt).getD r.val 0 := by simp [L]
  · intro r
    rw [L0LRAInstance.toRealMatrix_apply]
    congr 1
    have hrLt : r.val < m := hnR ▸ r.isLt
    have hRow : I.rows.getD r.val [] =
        (List.replicate (m + 1) (basis.map fun b => b.getD r.val 0)).flatten ++
          [w.getD r.val 0] := by
      rw [hrowsEq, list_getD_eq _ _ (by simp [hrLt]), List.getElem_map, List.getElem_range]
    rw [hRow]
    set L := basis.map fun b => b.getD r.val 0
    have hFlatLen : (List.replicate (m + 1) L).flatten.length = (m + 1) * k := by
      simp [L, k]
    rw [list_getD_eq _ _ (by simp [hFlatLen]),
      List.getElem_append_right (le_of_eq hFlatLen)]
    simp [hFlatLen]

/-- **Claim (`main.tex:1507–1512`)**: if `M' = U * Wᵀ` is any rank-`≤ k` approximation to `M` with
`l0Error M U W ≤ m`, then every basis vector `b_a` lies in the column space of `M'`, and hence
the column space of `M'` equals `span ℝ (Set.range b)`. -/
theorem colSpace_eq_ker_of_diffCount_le {m k : ℕ}
    (b : Fin k → Fin m → ℝ) (hli : LinearIndependent ℝ b)
    (M : Matrix (Fin m) (Fin ((m + 1) * k + 1)) ℝ)
    (hMcol : ∀ (t : Fin (m + 1)) (a : Fin k) (r : Fin m),
      M r ⟨t.val * k + a.val, by nlinarith [t.isLt, a.isLt]⟩ = b a r)
    (U : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin ((m + 1) * k + 1)) (Fin k) ℝ)
    (herr : l0Error M U W ≤ m) :
    Submodule.span ℝ (Set.range fun j : Fin ((m + 1) * k + 1) => (U * Wᵀ)ᵀ j) =
      Submodule.span ℝ (Set.range b) := by
  classical
  let M' : Matrix (Fin m) (Fin ((m + 1) * k + 1)) ℝ := U * Wᵀ
  let colSp : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range fun j => M'ᵀ j)
  let V : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range b)
  -- Step 1: every `b a` belongs to `colSp`, because `b a` appears in `m + 1` disjoint columns of
  -- `M` while `M` and `M'` differ in at most `m` entries total.
  have hVle : V ≤ colSp := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have hexT : ∃ t : Fin (m + 1),
        ∀ r : Fin m, M' r ⟨t.val * k + a.val, by nlinarith [t.isLt, a.isLt]⟩ = b a r := by
      by_contra hall
      push Not at hall
      let badCol (t : Fin (m + 1)) : Fin m := Classical.choose (hall t)
      have hbad (t : Fin (m + 1)) :
          M' (badCol t) ⟨t.val * k + a.val, by nlinarith [t.isLt, a.isLt]⟩ ≠ b a (badCol t) :=
        Classical.choose_spec (hall t)
      let f : Fin (m + 1) → Fin m × Fin ((m + 1) * k + 1) :=
        fun t => (badCol t, ⟨t.val * k + a.val, by nlinarith [t.isLt, a.isLt]⟩)
      have hinj : Function.Injective f := by
        intro t₁ t₂ heq
        have hcol := congrArg (fun p : Fin m × Fin ((m + 1) * k + 1) => p.2.val) heq
        dsimp only [f] at hcol
        have hkpos : 0 < k := Nat.pos_of_ne_zero (fun hk0 => by subst hk0; exact Fin.elim0 a)
        have hdiv : (k * t₁.val + a.val) / k = (k * t₂.val + a.val) / k := by
          rw [mul_comm k t₁.val, mul_comm k t₂.val]; exact congrArg (· / k) hcol
        rw [Nat.mul_add_div hkpos, Nat.mul_add_div hkpos, Nat.div_eq_of_lt a.isLt] at hdiv
        exact Fin.ext (by omega)
      have hsub : Finset.univ.image f ⊆
          Finset.univ.filter fun p : Fin m × Fin ((m + 1) * k + 1) =>
            M p.1 p.2 ≠ dotProduct (U p.1) (W p.2) := by
        intro p hp
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hp
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [f]
        rw [hMcol t a (badCol t)]
        exact (hbad t).symm
      have hcard : m + 1 ≤ l0Error M U W := by
        rw [l0Error_eq_card_filter]
        calc m + 1 = (Finset.univ : Finset (Fin (m + 1))).card := by simp
          _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ _ := Finset.card_le_card hsub
      omega
    obtain ⟨t, ht⟩ := hexT
    refine Submodule.subset_span ⟨⟨t.val * k + a.val, by nlinarith [t.isLt, a.isLt]⟩, ?_⟩
    ext r
    exact ht r
  -- Step 2: `colSp ≤ range U.mulVecLin`, so `finrank ℝ colSp ≤ k = finrank ℝ V`.
  have hcolLe : colSp ≤ LinearMap.range U.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨W j, ?_⟩
    ext r
    simp only [M', Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.transpose_apply,
      Matrix.mul_apply, dotProduct]
  have hfinV : Module.finrank ℝ V = k := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hli
  have hfinCol : Module.finrank ℝ colSp ≤ k := by
    calc Module.finrank ℝ colSp
        ≤ Module.finrank ℝ (LinearMap.range U.mulVecLin) := Submodule.finrank_mono hcolLe
      _ ≤ Module.finrank ℝ (Fin k → ℝ) := LinearMap.finrank_range_le U.mulVecLin
      _ = k := Module.finrank_fin_fun ℝ
  exact (Submodule.eq_of_le_of_finrank_le hVle (hfinV.symm ▸ hfinCol)).symm

/-- **Completeness (`main.tex:1504`)**: if `S` has an exact set cover of size `≤ ℓ`, then
`(setCoverToL0LRA (S, ℓ)).1.opt ≤ ℓ`. -/
theorem setCoverToL0LRA_complete {S : SetSystem} {ℓ : ℕ}
    {C : Finset (Fin S.sets.length)} (hC : IsExactSetCover S C) (hcard : C.card ≤ ℓ) :
    (setCoverToL0LRA (S, ℓ)).1.opt ≤ ℓ := by
  classical
  let A := incidenceTable S
  let n := S.ground.length
  let m := S.sets.length
  let rhs : List ℚ := List.replicate n (-1 : ℚ)
  let A_ℚ : Matrix (Fin n) (Fin m) ℚ := A.toMatrix
  -- The negated indicator vector `vQ` of `C` solves `A_ℚ *ᵥ vQ = -1` over `ℚ`.
  let vQ : Fin m → ℚ := fun j => if j ∈ C then -1 else 0
  have hvSol : A_ℚ *ᵥ vQ = fun i : Fin n => rhs.getD i.val 0 := by
    ext i
    have hiMem : S.ground[i.val]'i.isLt ∈ S.ground := List.getElem_mem i.isLt
    obtain ⟨j₀, ⟨hj₀C, hj₀Mem⟩, hj₀Uniq⟩ := (isExactSetCover_iff.1 hC) _ hiMem
    have hiLt : i.val < rhs.length := by rw [List.length_replicate]; exact i.isLt
    have hrhs : rhs.getD i.val 0 = -1 := by
      rw [list_getD_eq _ _ hiLt, List.getElem_replicate]
    rw [hrhs, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j₀]
    · have hA0 : A_ℚ i j₀ = if S.ground[i.val]'i.isLt ∈ S.sets[j₀.val]'j₀.isLt then 1 else 0 :=
        incidenceTable_toMatrix_apply S i j₀
      have hj₀Mem' : S.ground[i.val]'i.isLt ∈ S.sets[j₀.val]'j₀.isLt := hj₀Mem
      rw [hA0]
      simp [vQ, hj₀C, hj₀Mem']
    · intro j _ hjne
      have hAj : A_ℚ i j = if S.ground[i.val]'i.isLt ∈ S.sets[j.val]'j.isLt then 1 else 0 :=
        incidenceTable_toMatrix_apply S i j
      rw [hAj]
      by_cases hjC : j ∈ C
      · have hnot : S.ground[i.val]'i.isLt ∉ S.sets[j.val]'j.isLt := fun hmem =>
          hjne (hj₀Uniq j ⟨hjC, hmem⟩)
        simp [vQ, hjC, hnot]
      · simp [vQ, hjC]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- Hence `ratSolve ⟨A, rhs⟩` returns `some w` with `A_ℚ *ᵥ wQ = -1`.
  have hSolveSpec := ratSolve_spec ⟨A, rhs⟩
  have hNeNone : (ratSolve ⟨A, rhs⟩).solution ≠ none := by
    intro hnone
    exact (hSolveSpec.2.1 hnone) ⟨vQ, hvSol⟩
  obtain ⟨w, hwEq⟩ := Option.ne_none_iff_exists'.1 hNeNone
  obtain ⟨_, hwSol⟩ := hSolveSpec.1 w hwEq
  let wQ : Fin m → ℚ := fun j => w.getD j.val 0
  have hwSol' : A_ℚ *ᵥ wQ = fun i : Fin n => rhs.getD i.val 0 := hwSol
  -- Thus `wQ - vQ ∈ ker A_ℚ.mulVecLin = span ℚ (Set.range bQ)`.
  let basis := ratKernelBasis A
  let k := basis.length
  let bQ : Fin k → Fin m → ℚ := fun a r => (basis[a.val]'a.isLt).getD r.val 0
  have hKerSpan : Submodule.span ℚ (Set.range bQ) = LinearMap.ker A_ℚ.mulVecLin :=
    (rationalElim_spec A).2.2.2.2.2.2.2.2.2.2.2.2
  have hDiffMem : wQ - vQ ∈ Submodule.span ℚ (Set.range bQ) := by
    rw [hKerSpan]
    change A_ℚ *ᵥ (wQ - vQ) = 0
    rw [Matrix.mulVec_sub, hwSol', hvSol, sub_self]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hDiffMem
  -- Build rank-`k` factors `(U, W)` for `I = (setCoverToL0LRA (S, ℓ)).1` matching all first
  -- `(m + 1) * k` columns and differing from `w` only at rows `r ∈ C`.
  let I := (setCoverToL0LRA (S, ℓ)).1
  obtain ⟨hnR, hnC, hrk, hMbasis, hMlast⟩ := setCoverToL0LRA_matrix_apply (ℓ := ℓ) hwEq
  change I.nRows = m at hnR
  change I.nCols = (m + 1) * k + 1 at hnC
  change I.rank = k at hrk
  let U : Matrix (Fin I.nRows) (Fin I.rank) ℝ :=
    Matrix.of fun r a => (bQ (Fin.cast hrk a) (Fin.cast hnR r) : ℝ)
  let W : Matrix (Fin I.nCols) (Fin I.rank) ℝ :=
    Matrix.of fun j a =>
      if j.val < (m + 1) * k then
        if a.val = j.val % k then 1 else 0
      else (c (Fin.cast hrk a) : ℝ)
  have herrLe : l0Error I.toRealMatrix U W ≤ C.card := by
    rw [l0Error_eq_card_filter]
    let f : Fin m → Fin I.nRows × Fin I.nCols :=
      fun r => (Fin.cast hnR.symm r, ⟨(m + 1) * k, by omega⟩)
    have hsub : (Finset.univ.filter fun p : Fin I.nRows × Fin I.nCols =>
        I.toRealMatrix p.1 p.2 ≠ dotProduct (U p.1) (W p.2)) ⊆ C.image f := by
      intro ⟨r, j⟩ hp
      have hne := (Finset.mem_filter.1 hp).2
      by_cases hjlt : j.val < (m + 1) * k
      · exfalso
        apply hne
        have hkpos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with hk0 | hkpos
          · rw [hk0, mul_zero] at hjlt; omega
          · exact hkpos
        let t : Fin (m + 1) := ⟨j.val / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        let a₀ : Fin k := ⟨j.val % k, Nat.mod_lt _ hkpos⟩
        have hjEq : j = ⟨t.val * k + a₀.val, by rw [hnC]; nlinarith [t.isLt, a₀.isLt]⟩ := by
          ext; dsimp only [t, a₀]; linarith [Nat.div_add_mod j.val k]
        rw [hjEq]
        have hMb : I.toRealMatrix r
            ⟨t.val * k + a₀.val, by rw [hnC]; nlinarith [t.isLt, a₀.isLt]⟩ =
            ((basis[a₀.val]'a₀.isLt).getD r.val 0 : ℝ) := hMbasis r t a₀
        rw [hMb]
        have hdot : dotProduct (U r) (W ⟨t.val * k + a₀.val, by
            rw [hnC]; nlinarith [t.isLt, a₀.isLt]⟩) =
            ((basis[a₀.val]'a₀.isLt).getD r.val 0 : ℝ) := by
          simp only [dotProduct, U, W, Matrix.of_apply]
          have hlt' : t.val * k + a₀.val < (m + 1) * k := by nlinarith [t.isLt, a₀.isLt]
          have hmod : (t.val * k + a₀.val) % k = a₀.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a₀.isLt]
          rw [Finset.sum_eq_single (Fin.cast hrk.symm a₀)]
          · simp [hlt', hmod, bQ]
          · intro a _ hane
            have hneV : a.val ≠ a₀.val := fun hv => hane (Fin.ext hv)
            simp [hlt', hmod, hneV]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        exact hdot.symm
      · have hjLast : j = ⟨(m + 1) * k, by rw [hnC]; omega⟩ := by
          ext; change j.val = (m + 1) * k; have := j.isLt; omega
        let r' : Fin m := Fin.cast hnR r
        have hrC : r' ∈ C := by
          by_contra hrNot
          apply hne
          rw [hjLast]
          have hMl : I.toRealMatrix r ⟨(m + 1) * k, by rw [hnC]; omega⟩ =
              (w.getD r.val 0 : ℝ) := hMlast r
          rw [hMl]
          have hdot : dotProduct (U r) (W ⟨(m + 1) * k, by rw [hnC]; omega⟩) =
              (w.getD r.val 0 : ℝ) := by
            have hsumQ : ∑ a : Fin k, c a * bQ a r' = wQ r' - vQ r' := by
              have h1 := congrFun hc r'
              simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] using h1
            have hv0 : vQ r' = 0 := by simp [vQ, hrNot]
            rw [hv0, sub_zero] at hsumQ
            have hsumR : (∑ a : Fin k, (bQ a r' : ℝ) * (c a : ℝ)) = (wQ r' : ℝ) := by
              rw [← hsumQ, Rat.cast_sum]
              refine Finset.sum_congr rfl fun a _ => by rw [Rat.cast_mul, mul_comm]
            have hfinEquiv :
                (∑ a : Fin I.rank, U r a * W ⟨(m + 1) * k, by rw [hnC]; omega⟩ a) =
                ∑ a : Fin k, (bQ a r' : ℝ) * (c a : ℝ) := by
              refine Fintype.sum_equiv (finCongr hrk) _ _ fun a => ?_
              simp [U, W, r', finCongr]
            simpa only [dotProduct, wQ, r', Fin.val_cast] using hfinEquiv.trans hsumR
          exact hdot.symm
        exact Finset.mem_image.2 ⟨r', hrC, Prod.ext (Fin.ext rfl) hjLast.symm⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  exact ((L0LRAInstance.opt_eq I) ▸ l0Opt_le_l0Error I.toRealMatrix U W).trans
    (herrLe.trans hcard)

/-- **Soundness (`main.tex:1506–1514`)**: for every coverable set system `S` and threshold `ℓ`,
`S.optCoverSize ≤ (setCoverToL0LRA (S, ℓ)).1.opt`. -/
theorem setCoverToL0LRA_sound {S : SetSystem} {ℓ : ℕ} (hcov : S.Coverable) :
    S.optCoverSize ≤ (setCoverToL0LRA (S, ℓ)).1.opt := by
  classical
  let A := incidenceTable S
  let n := S.ground.length
  let m := S.sets.length
  let rhs : List ℚ := List.replicate n (-1 : ℚ)
  let I := (setCoverToL0LRA (S, ℓ)).1
  have hOptLeM : S.optCoverSize ≤ m := by
    obtain ⟨C, hC, _⟩ := SetSystem.exists_isCover_optCoverSize hcov
    exact (SetSystem.optCoverSize_le hC).trans
      ((Finset.card_le_univ C).trans_eq (by simp [m]))
  cases hsol : (ratSolve ⟨A, rhs⟩).solution with
  | none =>
    -- In the infeasible fallback, `I` is the `(m + 1) × (m + 1)` all-ones matrix with `rank = 0`,
    -- whose `l0Opt` is `(m + 1)^2 ≥ m ≥ S.optCoverSize`.
    have hIeq : I = ⟨m + 1, List.replicate (m + 1) (List.replicate (m + 1) (1 : ℚ)), 0⟩ := by
      change (setCoverToL0LRA (S, ℓ)).1 = _
      unfold setCoverToL0LRA
      dsimp only
      rw [hsol]
      rfl
    have hrowsEq : I.rows = List.replicate (m + 1) (List.replicate (m + 1) (1 : ℚ)) :=
      congrArg L0LRAInstance.rows hIeq
    have hnR : I.nRows = m + 1 := by rw [L0LRAInstance.nRows_eq, hrowsEq]; simp
    have hnC : I.nCols = m + 1 := congrArg L0LRAInstance.nCols hIeq
    have hrk0 : I.rank = 0 := congrArg L0LRAInstance.rank hIeq
    have hOptEq : I.opt = (m + 1) * (m + 1) := by
      rw [L0LRAInstance.opt_eq]
      obtain ⟨U, W, hUW⟩ := exists_l0Error_eq_l0Opt I.toRealMatrix I.rank
      rw [← hUW, l0Error_eq_card_filter]
      have hAll : (Finset.univ.filter fun p : Fin I.nRows × Fin I.nCols =>
          I.toRealMatrix p.1 p.2 ≠ dotProduct (U p.1) (W p.2)) = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro ⟨r, c⟩ _
        have hdot0 : dotProduct (U r) (W c) = 0 := by
          simp only [dotProduct]
          refine Finset.sum_eq_zero fun t _ => ?_
          exact Fin.elim0 (hrk0 ▸ t)
        have h1 : I.toRealMatrix r c = 1 := by
          rw [L0LRAInstance.toRealMatrix_apply]
          have hrLt : r.val < m + 1 := hnR ▸ r.isLt
          have hcLt : c.val < m + 1 := hnC ▸ c.isLt
          have hRow : I.rows.getD r.val [] = List.replicate (m + 1) (1 : ℚ) := by
            rw [hrowsEq, list_getD_eq _ _ (by simp [hrLt]), List.getElem_replicate]
          rw [hRow, list_getD_eq _ _ (by simp [hcLt]), List.getElem_replicate]
          simp
        rw [h1, hdot0]
        norm_num
      rw [hAll, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hnR, hnC]
    change S.optCoverSize ≤ I.opt
    rw [hOptEq]
    nlinarith
  | some w =>
    by_cases hgt : m < I.opt
    · change S.optCoverSize ≤ I.opt; omega
    · push Not at hgt
      obtain ⟨hnR, hnC, hrk, hMbasis, hMlast⟩ := setCoverToL0LRA_matrix_apply (ℓ := ℓ) hsol
      obtain ⟨Uopt, Wopt, hOptEq⟩ := exists_l0Error_eq_l0Opt I.toRealMatrix I.rank
      have hgt' : l0Opt I.toRealMatrix I.rank ≤ m := (L0LRAInstance.opt_eq I) ▸ hgt
      have herrLeM : l0Error I.toRealMatrix Uopt Wopt ≤ m := hOptEq.symm ▸ hgt'
      -- Re-index `(I.toRealMatrix, Uopt, Wopt)` onto `(Fin m, Fin ((m + 1) * k + 1), Fin k)`.
      let basis := ratKernelBasis A
      let k := basis.length
      let eR : Fin m ≃ Fin I.nRows := finCongr hnR.symm
      let eC : Fin ((m + 1) * k + 1) ≃ Fin I.nCols := finCongr hnC.symm
      let eK : Fin k ≃ Fin I.rank := finCongr hrk.symm
      let M : Matrix (Fin m) (Fin ((m + 1) * k + 1)) ℝ :=
        Matrix.of fun r c => I.toRealMatrix (eR r) (eC c)
      let U : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun r a => Uopt (eR r) (eK a)
      let W : Matrix (Fin ((m + 1) * k + 1)) (Fin k) ℝ := Matrix.of fun c a => Wopt (eC c) (eK a)
      have herrM : l0Error M U W = l0Error I.toRealMatrix Uopt Wopt := by
        rw [l0Error_eq_card_filter, l0Error_eq_card_filter]
        refine Finset.card_bij (fun p _ => (eR p.1, eC p.2)) ?_ ?_ ?_
        · intro ⟨r, c⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          have hdot : dotProduct (U r) (W c) = dotProduct (Uopt (eR r)) (Wopt (eC c)) := by
            simpa only [dotProduct, U, W, Matrix.of_apply] using
              Fintype.sum_equiv eK (fun a => Uopt (eR r) (eK a) * Wopt (eC c) (eK a))
                (fun a => Uopt (eR r) a * Wopt (eC c) a) (fun _ => rfl)
          simpa only [M, Matrix.of_apply, hdot] using hp
        · intro p₁ _ p₂ _ h
          exact Prod.ext (eR.injective (Prod.mk.inj h).1) (eC.injective (Prod.mk.inj h).2)
        · intro ⟨r, c⟩ hrc
          refine ⟨(eR.symm r, eC.symm c), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrc ⊢
          have hdot : dotProduct (U (eR.symm r)) (W (eC.symm c)) =
              dotProduct (Uopt r) (Wopt c) := by
            simpa only [dotProduct, U, W, Matrix.of_apply, Equiv.apply_symm_apply] using
              Fintype.sum_equiv eK (fun a => Uopt r (eK a) * Wopt c (eK a))
                (fun a => Uopt r a * Wopt c a) (fun _ => rfl)
          simpa only [M, Matrix.of_apply, Equiv.apply_symm_apply, hdot] using hrc
      -- Apply Claim `colSpace_eq_ker_of_diffCount_le` to deduce `v ∈ span ℝ (Set.range bR)`.
      let bQ : Fin k → Fin m → ℚ := fun a r => (basis[a.val]'a.isLt).getD r.val 0
      let bR : Fin k → Fin m → ℝ := fun a r => (bQ a r : ℝ)
      have hliQ : LinearIndependent ℚ bQ :=
        (rationalElim_spec A).2.2.2.2.2.2.2.2.2.2.2.1
      have hliR : LinearIndependent ℝ bR := linearIndependent_real_of_rat bQ hliQ
      have hColSp := colSpace_eq_ker_of_diffCount_le bR hliR M
        (fun t a r => by
          have hMb := hMbasis (eR r) t a
          change M r ⟨t.val * k + a.val, _⟩ = bR a r
          simpa only [M, Matrix.of_apply, bR, bQ, eR, eC, finCongr, Equiv.coe_fn_mk,
            Fin.cast_mk, Fin.val_cast] using hMb)
        U W (herrM.trans_le herrLeM)
      -- Let `v` be the last column of `U * Wᵀ`; then `v ∈ span ℝ (Set.range bR) ≤ ker A_ℝ`.
      let jLast : Fin ((m + 1) * k + 1) := ⟨(m + 1) * k, Nat.lt_succ_self _⟩
      let v : Fin m → ℝ := (U * Wᵀ)ᵀ jLast
      have hvMem : v ∈ Submodule.span ℝ (Set.range bR) := by
        rw [← hColSp]
        exact Submodule.subset_span ⟨jLast, rfl⟩
      let A_ℚ : Matrix (Fin n) (Fin m) ℚ := A.toMatrix
      let A_ℝ : Matrix (Fin n) (Fin m) ℝ := A_ℚ.map Rat.cast
      have hbKer : ∀ a : Fin k, A_ℝ *ᵥ bR a = 0 := by
        intro a
        have haQ : A_ℚ *ᵥ bQ a = 0 := by
          have hmem : bQ a ∈ LinearMap.ker A.toMatrix.mulVecLin := by
            rw [← (rationalElim_spec A).2.2.2.2.2.2.2.2.2.2.2.2]
            exact Submodule.subset_span ⟨a, rfl⟩
          exact hmem
        ext i
        have hi : (A_ℚ *ᵥ bQ a) i = 0 := congrFun haQ i
        have h1 : (A_ℝ *ᵥ bR a) i = (((A_ℚ *ᵥ bQ a) i : ℚ) : ℝ) := by
          simp only [A_ℝ, bR, Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum,
            Rat.cast_mul]
        rw [h1, hi, Rat.cast_zero]; rfl
      have hvKer : A_ℝ *ᵥ v = 0 := by
        have hle : Submodule.span ℝ (Set.range bR) ≤ LinearMap.ker A_ℝ.mulVecLin := by
          rw [Submodule.span_le]
          rintro _ ⟨a, rfl⟩
          exact hbKer a
        exact hle hvMem
      -- Let `wR r = (w.getD r 0 : ℝ)`; then `A_ℝ *ᵥ (wR - v) = -1`.
      let wQ : Fin m → ℚ := fun r => w.getD r.val 0
      let wR : Fin m → ℝ := fun r => (wQ r : ℝ)
      have hwSolQ : A_ℚ *ᵥ wQ = fun i : Fin n => rhs.getD i.val 0 :=
        ((ratSolve_spec ⟨A, rhs⟩).1 w hsol).2
      have hwSolR : ∀ i : Fin n, (A_ℝ *ᵥ (wR - v)) i = -1 := by
        intro i
        have hiQ : (A_ℚ *ᵥ wQ) i = -1 := by
          have h1 := congrFun hwSolQ i
          rw [list_getD_eq _ _ (by simp [rhs, n, i.isLt]), List.getElem_replicate] at h1
          exact h1
        have hiR : (A_ℝ *ᵥ wR) i = -1 := by
          have h1 : (A_ℝ *ᵥ wR) i = (((A_ℚ *ᵥ wQ) i : ℚ) : ℝ) := by
            simp only [A_ℝ, wR, Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum,
              Rat.cast_mul]
          rw [h1, hiQ]; norm_num
        rw [Matrix.mulVec_sub, Pi.sub_apply, hiR, congrFun hvKer i, Pi.zero_apply, sub_zero]
      -- The support `C := {r | wR r - v r ≠ 0}` is a valid set cover of `S` with `|C| ≤ l0Error`.
      let C : Finset (Fin m) := Finset.univ.filter fun r => wR r - v r ≠ 0
      have hCisCover : S.IsCover C := by
        intro u hu
        obtain ⟨i, hiLt, hiEq⟩ := List.mem_iff_getElem.1 hu
        have hsum : ∑ r : Fin m, A_ℝ ⟨i, hiLt⟩ r * (wR r - v r) = -1 := hwSolR ⟨i, hiLt⟩
        have hex : ∃ r : Fin m, A_ℝ ⟨i, hiLt⟩ r * (wR r - v r) ≠ 0 := by
          by_contra hall
          push Not at hall
          have h0 : ∑ r : Fin m, A_ℝ ⟨i, hiLt⟩ r * (wR r - v r) = 0 :=
            Finset.sum_eq_zero fun r _ => hall r
          linarith
        obtain ⟨r, hrne⟩ := hex
        have hrC : r ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ _, right_ne_zero_of_mul hrne⟩
        have hAne : A_ℝ ⟨i, hiLt⟩ r ≠ 0 := left_ne_zero_of_mul hrne
        have huMem : u ∈ S.sets[r.val]'r.isLt := by
          by_contra hnot
          apply hAne
          have hA0 : A_ℚ ⟨i, hiLt⟩ r = 0 := by
            have h : A_ℚ ⟨i, hiLt⟩ r =
                if S.ground[i]'hiLt ∈ S.sets[r.val]'r.isLt then (1 : ℚ) else 0 :=
              incidenceTable_toMatrix_apply S ⟨i, hiLt⟩ r
            simp only [hiEq, hnot, ↓reduceIte] at h
            exact h
          simp only [A_ℝ, Matrix.map_apply, hA0, Rat.cast_zero]
        exact ⟨r, hrC, huMem⟩
      have hCcard : C.card ≤ l0Error M U W := by
        rw [l0Error_eq_card_filter]
        let g : Fin m → Fin m × Fin ((m + 1) * k + 1) := fun r => (r, jLast)
        have hinj : Function.Injective g := fun _ _ h => (Prod.mk.inj h).1
        calc C.card = (C.image g).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.univ.filter fun p : Fin m × Fin ((m + 1) * k + 1) =>
                M p.1 p.2 ≠ dotProduct (U p.1) (W p.2)).card := Finset.card_le_card fun p hp => by
              obtain ⟨r, hrC, rfl⟩ := Finset.mem_image.1 hp
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              have hM : M r jLast = wR r := by
                have hMl := hMlast (eR r)
                simpa only [M, Matrix.of_apply, eR, eC, finCongr, Equiv.coe_fn_mk, Fin.cast_mk,
                  Fin.val_cast, wR, wQ, jLast] using hMl
              have hvEq : v r = dotProduct (U r) (W jLast) := by
                simp only [v, Matrix.transpose_apply, Matrix.mul_apply, dotProduct]
              rw [hM, ← hvEq]
              exact sub_ne_zero.1 (Finset.mem_filter.1 hrC).2
      calc S.optCoverSize ≤ C.card := SetSystem.optCoverSize_le hCisCover
        _ ≤ l0Error M U W := hCcard
        _ = l0Error I.toRealMatrix Uopt Wopt := herrM
        _ = I.opt := by rw [hOptEq, L0LRAInstance.opt_eq]

/-! ### General gap reduction & Theorem `thm:hardness` (`main.tex:1480–1514`) -/

/-- General gap-preserving polynomial-time reduction from `ExactGapSetCoverFn rSC` to
`GapL0LRAFn rLRA` whenever `rLRA` on the reduced instance is bounded above by `rSC` and strictly
exceeds `1` on NO-instances. -/
theorem polyTimeReducible_exactGapSetCoverFn_gapL0LRAFn
    {rSC : SetSystem → ℝ} {rLRA : L0LRAInstance → ℝ}
    (hle : ∀ S ℓ, (S, ℓ) ∈ (ExactGapSetCoverFn rSC).no →
      rLRA (setCoverToL0LRA (S, ℓ)).1 ≤ rSC S ∧ 1 < rLRA (setCoverToL0LRA (S, ℓ)).1) :
    PromiseProblem.PolyTimeReducible encSetCover encL0LRA
      (ExactGapSetCoverFn rSC) (GapL0LRAFn rLRA) := by
  refine ⟨setCoverToL0LRA, computableInPolyTime_setCoverToL0LRA, ?_, ?_⟩
  · rintro ⟨S, ℓ⟩ hyes
    obtain ⟨C, hC, hcard⟩ := mem_yes_ExactGapSetCoverFn.1 hyes
    exact mem_yes_GapL0LRAFn.2
      ⟨setCoverToL0LRA_wellFormed (S, ℓ), setCoverToL0LRA_complete hC hcard⟩
  · rintro ⟨S, ℓ⟩ hno
    obtain ⟨hcov, hopt, hlt⟩ := mem_no_ExactGapSetCoverFn.1 hno
    obtain ⟨hrLe, hrGt1⟩ := hle S ℓ hno
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
      · simp at hlt
      · exact Nat.cast_pos.2 hpos
    have hsound : (S.optCoverSize : ℝ) ≤ ((setCoverToL0LRA (S, ℓ)).1.opt : ℝ) :=
      Nat.cast_le.2 (setCoverToL0LRA_sound hcov)
    refine mem_no_GapL0LRAFn.2 ⟨setCoverToL0LRA_wellFormed (S, ℓ), ?_, ?_⟩
    · calc rLRA (setCoverToL0LRA (S, ℓ)).1 * (ℓ : ℝ)
          ≤ rSC S * (ℓ : ℝ) := mul_le_mul_of_nonneg_right hrLe hℓpos.le
        _ ≤ (S.optCoverSize : ℝ) := hopt
        _ ≤ ((setCoverToL0LRA (S, ℓ)).1.opt : ℝ) := hsound
    · exact lt_mul_of_one_lt_left hℓpos hrGt1

/-- Constant-factor gap-preserving reduction from `ExactGapSetCover c` to `GapL0LRA c` for every
`c > 1`. -/
theorem polyTimeReducible_exactGapSetCover_gapL0LRA {c : ℝ} (hc : 1 < c) :
    PromiseProblem.PolyTimeReducible encSetCover encL0LRA
      (ExactGapSetCover c) (GapL0LRA c) :=
  polyTimeReducible_exactGapSetCoverFn_gapL0LRAFn fun _ _ _ => ⟨le_rfl, hc⟩

/-- **Theorem `thm:hardness` conditional on Theorem `thm:set-cover` (`main.tex:1480–1514`)**:
given polynomial-size `ExactGapSetCoverFn` NP-hardness with gap `c * Real.log n` (on instances with
`2 ≤ n` and `S.sets.length + 1 ≤ n ^ p`, matching Feige / Dinur–Steurer), `GapL0LRAFn` with
logarithmic gap `c' * Real.log I.maxDim` (`c' = c / (2 * p)`) is `NP`-hard. -/
theorem gapL0LRA_log_npHard_of_exactGapSetCover_log_npHard {c : ℝ} {p : ℕ}
    (hc : 0 < c) (hp : 1 ≤ p)
    (hSetCover : PromiseProblem.NPHard encSetCover
      ((ExactGapSetCoverFn fun S => c * Real.log (S.ground.length : ℝ)).restrict
        {q : SetSystem × ℕ | 2 ≤ q.1.ground.length ∧ q.1.sets.length + 1 ≤ q.1.ground.length ^ p ∧
          1 < (c / (2 * (p : ℝ))) * Real.log ((setCoverToL0LRA q).1.maxDim : ℝ)})) :
    PromiseProblem.NPHard encL0LRA
      (GapL0LRAFn fun I => (c / (2 * (p : ℝ))) * Real.log (I.maxDim : ℝ)) := by
  refine hSetCover.trans ?_
  refine ⟨setCoverToL0LRA, computableInPolyTime_setCoverToL0LRA, ?_, ?_⟩
  · rintro ⟨S, ℓ⟩ ⟨hyes, _⟩
    obtain ⟨C, hC, hcard⟩ := mem_yes_ExactGapSetCoverFn.1 hyes
    exact mem_yes_GapL0LRAFn.2
      ⟨setCoverToL0LRA_wellFormed (S, ℓ), setCoverToL0LRA_complete hC hcard⟩
  · rintro ⟨S, ℓ⟩ ⟨hno, hn2, hmPoly, hrGt1⟩
    obtain ⟨hcov, hopt, hlt⟩ := mem_no_ExactGapSetCoverFn.1 hno
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
      · simp at hlt
      · exact Nat.cast_pos.2 hpos
    have hMaxPos : 0 < (setCoverToL0LRA (S, ℓ)).1.maxDim := by
      by_contra h0
      push Not at h0
      have hEq0 : (setCoverToL0LRA (S, ℓ)).1.maxDim = 0 := Nat.eq_zero_of_le_zero h0
      rw [hEq0, Nat.cast_zero, Real.log_zero, mul_zero] at hrGt1
      linarith
    have hMaxLe : ((setCoverToL0LRA (S, ℓ)).1.maxDim : ℝ) ≤ (S.ground.length : ℝ) ^ (2 * p) := by
      have h1 : (setCoverToL0LRA (S, ℓ)).1.maxDim ≤ (S.sets.length + 1) ^ 2 :=
        setCoverToL0LRA_maxDim_le (S, ℓ)
      have h2 : (S.sets.length + 1) ^ 2 ≤ (S.ground.length ^ p) ^ 2 :=
        Nat.pow_le_pow_left hmPoly 2
      have h3 : (S.ground.length ^ p) ^ 2 = S.ground.length ^ (2 * p) := by
        rw [← pow_mul, mul_comm]
      exact_mod_cast h1.trans (h2.trans_eq h3)
    have hlogLe : Real.log ((setCoverToL0LRA (S, ℓ)).1.maxDim : ℝ) ≤
        (2 * (p : ℝ)) * Real.log (S.ground.length : ℝ) := by
      calc Real.log ((setCoverToL0LRA (S, ℓ)).1.maxDim : ℝ)
          ≤ Real.log ((S.ground.length : ℝ) ^ (2 * p)) :=
            Real.log_le_log (Nat.cast_pos.2 hMaxPos) hMaxLe
        _ = ((2 * p : ℕ) : ℝ) * Real.log (S.ground.length : ℝ) := Real.log_pow _ _
        _ = (2 * (p : ℝ)) * Real.log (S.ground.length : ℝ) := by push_cast; ring
    have hrLe : (c / (2 * (p : ℝ))) * Real.log ((setCoverToL0LRA (S, ℓ)).1.maxDim : ℝ) ≤
        c * Real.log (S.ground.length : ℝ) := by
      have hpPos : (0 : ℝ) < 2 * (p : ℝ) := by positivity
      calc (c / (2 * (p : ℝ))) * Real.log ((setCoverToL0LRA (S, ℓ)).1.maxDim : ℝ)
          ≤ (c / (2 * (p : ℝ))) * ((2 * (p : ℝ)) * Real.log (S.ground.length : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogLe (div_nonneg hc.le hpPos.le)
        _ = c * Real.log (S.ground.length : ℝ) := by
            rw [← mul_assoc, div_mul_cancel₀ _ hpPos.ne']
    have hsound : (S.optCoverSize : ℝ) ≤ ((setCoverToL0LRA (S, ℓ)).1.opt : ℝ) :=
      Nat.cast_le.2 (setCoverToL0LRA_sound hcov)
    refine mem_no_GapL0LRAFn.2 ⟨setCoverToL0LRA_wellFormed (S, ℓ), ?_, ?_⟩
    · calc (c / (2 * (p : ℝ))) * Real.log ((setCoverToL0LRA (S, ℓ)).1.maxDim : ℝ) * (ℓ : ℝ)
          ≤ c * Real.log (S.ground.length : ℝ) * (ℓ : ℝ) :=
            mul_le_mul_of_nonneg_right hrLe hℓpos.le
        _ ≤ (S.optCoverSize : ℝ) := hopt
        _ ≤ ((setCoverToL0LRA (S, ℓ)).1.opt : ℝ) := hsound
    · exact lt_mul_of_one_lt_left hℓpos hrGt1

/-! ### Unconditional exact-YES completeness of Lund–Yannakakis & constant-factor NP-hardness -/

private theorem sum_deg_eq_edges_length {β γ : Type} (g : Graph (β → γ))
    (proj : Edge (β → γ) → ℕ) (V : Finset ℕ) (hV : ∀ d ∈ g.edges, proj d ∈ V) :
    ∑ u ∈ V, g.edges.countP (fun d => decide (proj d = u)) = g.edges.length := by
  have hrec : ∀ (l : List (Edge (β → γ))), (∀ d ∈ l, proj d ∈ V) →
      ∑ u ∈ V, l.countP (fun d => decide (proj d = u)) = l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons d ds ih =>
      intro hmem
      simp only [List.countP_cons, Finset.sum_add_distrib,
        ih fun e he => hmem e (List.mem_cons_of_mem d he), List.length_cons]
      have h1 : ∑ u ∈ V, (if decide (proj d = u) = true then 1 else 0) = 1 := by
        simp [hmem d List.mem_cons_self]
      omega
  exact hrec g.edges hV

/-- **Exact-YES completeness of Lund–Yannakakis `setSystemOf`**: whenever a Label Cover instance `g`
is completely satisfiable (`1 ≤ 1 - unsatVal`), `SetCoverReduction.setSystemOf` admits an **exact**
set cover (`IsExactSetCover`) of cardinality at most `2 * g.edges.length`. -/
theorem setSystemOf_exact_complete {β γ : Type} [DecidableEq γ] [Nonempty β] [Nonempty γ]
    {bs : List β} {gs : List γ} {fallback : γ}
    (hbs_all : ∀ a, a ∈ bs) (hgs_all : ∀ b, b ∈ gs)
    (G : PartitionGadget γ) (g : Graph (β → γ))
    (hsat : 1 ≤ 1 - (g.toGraph projectionEval).unsatVal) :
    ∃ C : Finset (Fin (SetCoverReduction.setSystemOf bs gs fallback G g).sets.length),
      IsExactSetCover (SetCoverReduction.setSystemOf bs gs fallback G g) C ∧
      C.card ≤ 2 * g.edges.length := by
  classical
  open SetCoverReduction in
  have hSat : (g.toGraph projectionEval).Satisfiable :=
    (ConstraintGraph.unsatVal_eq_zero_iff _).1
      (le_antisymm (by linarith) (ConstraintGraph.unsatVal_nonneg _))
  obtain ⟨σL, σR, hsat_edge⟩ := (satisfiable_toGraph_projectionEval_iff g).1 hSat
  let S := setSystemOf bs gs fallback G g
  let Litems := unweightedLeftItems bs g
  let Ritems := unweightedRightItems gs g
  have hlenS : S.sets.length = Litems.length + Ritems.length := by
    simp [S, setSystemOf, Litems, Ritems]
  -- Pick one canonical index in `Litems` for every `(u, r₁)` with `u ∈ leftVertices g, r₁ < degL`.
  have hLeftExists : ∀ (u : ℕ), u ∈ (leftVertices g).toFinset → ∀ (r₁ : ℕ), r₁ < degL g u →
      ∃ k : Fin Litems.length, Litems[k] = (u, r₁, σL u) := fun u hu r₁ hr₁ => by
    have hmem : (u, r₁, σL u) ∈ Litems :=
      List.mem_flatMap.2 ⟨u, List.mem_toFinset.1 hu,
        List.mem_flatMap.2 ⟨r₁, List.mem_range.2 hr₁, List.mem_map.2 ⟨σL u, hbs_all _, rfl⟩⟩⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨⟨k, hk⟩, hget⟩
  have hRightExists : ∀ (v : ℕ), v ∈ (rightVertices g).toFinset → ∀ (r₂ : ℕ), r₂ < degR g v →
      ∃ k : Fin Ritems.length, Ritems[k] = (v, r₂, σR v) := fun v hv r₂ hr₂ => by
    have hmem : (v, r₂, σR v) ∈ Ritems :=
      List.mem_flatMap.2 ⟨v, List.mem_toFinset.1 hv,
        List.mem_flatMap.2 ⟨r₂, List.mem_range.2 hr₂, List.mem_map.2 ⟨σR v, hgs_all _, rfl⟩⟩⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨⟨k, hk⟩, hget⟩
  let idxL (k : Fin Litems.length) : Fin S.sets.length :=
    ⟨k.val, hlenS ▸ Nat.lt_add_right Ritems.length k.isLt⟩
  let idxR (k : Fin Ritems.length) : Fin S.sets.length :=
    ⟨Litems.length + k.val, hlenS ▸ Nat.add_lt_add_left k.isLt Litems.length⟩
  let pickL (ur : Σ u : (leftVertices g).toFinset, Fin (degL g u.1)) : Fin S.sets.length :=
    idxL (Classical.choose (hLeftExists ur.1.1 ur.1.2 ur.2.1 ur.2.2))
  let pickR (vr : Σ v : (rightVertices g).toFinset, Fin (degR g v.1)) : Fin S.sets.length :=
    idxR (Classical.choose (hRightExists vr.1.1 vr.1.2 vr.2.1 vr.2.2))
  let CL : Finset (Fin S.sets.length) := Finset.univ.image pickL
  let CR : Finset (Fin S.sets.length) := Finset.univ.image pickR
  let C : Finset (Fin S.sets.length) := CL ∪ CR
  -- Characterize membership in left and right sets for ground elements.
  have hMemLeft : ∀ (k : Fin Litems.length) {e x r₁ r₂ : ℕ} (he : e < g.edges.length),
      x < G.size → r₂ < degR g (g.edges[e]'he).dst →
      (Nat.pair (Nat.pair e x) (Nat.pair r₁ r₂) ∈ S.sets[idxL k] ↔
        (g.edges[e]'he).src = Litems[k].1 ∧ r₁ = Litems[k].2.1 ∧
          G.mem x ((g.edges[e]'he).constraint Litems[k].2.2) = false) := by
    intro k e x r₁ r₂ he hx hr₂
    have hset : S.sets[idxL k] =
        unweightedLeftSet fallback G g Litems[k].1 Litems[k].2.1 Litems[k].2.2 := by
      let allSets :=
        Litems.map (fun x => unweightedLeftSet fallback G g x.1 x.2.1 x.2.2) ++
        Ritems.map (fun x => unweightedRightSet fallback G g x.1 x.2.1 x.2.2)
      have h1 : S.sets = allSets := rfl
      have hkAll : k.val < allSets.length := by simp [allSets]; omega
      have h2 : S.sets[(idxL k).val]'(idxL k).isLt = allSets[k.val]'hkAll := by
        simp only [h1, idxL]
      rw [show S.sets[idxL k] = S.sets[(idxL k).val]'(idxL k).isLt from rfl, h2]
      dsimp only [allSets]
      rw [List.getElem_append_left (by simp [k.isLt]), List.getElem_map]
      rfl
    rw [hset]
    dsimp only [unweightedLeftSet]
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨e', he', hmem⟩
      rw [list_getD_eq _ _ he'] at hmem
      split_ifs at hmem with hsrc
      · simp only [List.mem_flatMap, List.mem_filter, List.mem_range, Bool.not_eq_true',
          List.mem_map] at hmem
        obtain ⟨x', ⟨_, hx'⟩, r₂', _, hp⟩ := hmem
        obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := by simpa only [Nat.pair_eq_pair] using hp
        exact ⟨hsrc, rfl, hx'⟩
      · cases hmem
    · rintro ⟨hsrc, hr₁, hmem⟩
      refine ⟨e, he, ?_⟩
      simp only [list_getD_eq _ _ he, hsrc, ↓reduceIte]
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, Bool.not_eq_true',
        List.mem_map]
      exact ⟨x, ⟨hx, hmem⟩, r₂, hr₂, by rw [hr₁]⟩
  have hMemRight : ∀ (k : Fin Ritems.length) {e x r₁ r₂ : ℕ} (he : e < g.edges.length),
      x < G.size → r₁ < degL g (g.edges[e]'he).src →
      (Nat.pair (Nat.pair e x) (Nat.pair r₁ r₂) ∈ S.sets[idxR k] ↔
        (g.edges[e]'he).dst = Ritems[k].1 ∧ r₂ = Ritems[k].2.1 ∧
          G.mem x Ritems[k].2.2 = true) := by
    intro k e x r₁ r₂ he hx hr₁
    have hset : S.sets[idxR k] =
        unweightedRightSet fallback G g Ritems[k].1 Ritems[k].2.1 Ritems[k].2.2 := by
      let allSets :=
        Litems.map (fun x => unweightedLeftSet fallback G g x.1 x.2.1 x.2.2) ++
        Ritems.map (fun x => unweightedRightSet fallback G g x.1 x.2.1 x.2.2)
      have h1 : S.sets = allSets := rfl
      have hkAll : Litems.length + k.val < allSets.length := by simp [allSets, k.isLt]
      have h2 : S.sets[(idxR k).val]'(idxR k).isLt = allSets[Litems.length + k.val]'hkAll := by
        simp only [h1, idxR]
      rw [show S.sets[idxR k] = S.sets[(idxR k).val]'(idxR k).isLt from rfl, h2]
      dsimp only [allSets]
      rw [List.getElem_append_right (by simp), List.getElem_map]
      simp
    rw [hset]
    dsimp only [unweightedRightSet]
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨e', he', hmem⟩
      rw [list_getD_eq _ _ he'] at hmem
      split_ifs at hmem with hdst
      · simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map] at hmem
        obtain ⟨x', ⟨_, hx'⟩, r₁', _, hp⟩ := hmem
        obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := by simpa only [Nat.pair_eq_pair] using hp
        exact ⟨hdst, rfl, hx'⟩
      · cases hmem
    · rintro ⟨hdst, hr₂, hmem⟩
      refine ⟨e, he, ?_⟩
      simp only [list_getD_eq _ _ he, hdst, ↓reduceIte]
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map]
      exact ⟨x, ⟨hx, hmem⟩, r₁, hr₁, by rw [hr₂]⟩
  refine ⟨C, ?_, ?_⟩
  · -- Exactness: every ground element `z` belongs to a UNIQUE set in `C`.
    rw [isExactSetCover_iff]
    intro z hz
    dsimp only [S, setSystemOf, unweightedGround] at hz
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hz
    obtain ⟨e, he, x, hx, r₁, hr₁, r₂, hr₂, rfl⟩ := hz
    rw [list_getD_eq _ _ he] at hr₁ hr₂
    have hsrcMem : g.edges[e].src ∈ (leftVertices g).toFinset :=
      List.mem_toFinset.2 (by
        simp only [leftVertices, List.mem_eraseDupsBy_eq, List.mem_map]
        exact ⟨g.edges[e], List.getElem_mem he, rfl⟩)
    have hdstMem : g.edges[e].dst ∈ (rightVertices g).toFinset :=
      List.mem_toFinset.2 (by
        simp only [rightVertices, List.mem_eraseDupsBy_eq, List.mem_map]
        exact ⟨g.edges[e], List.getElem_mem he, rfl⟩)
    have hcon : g.edges[e].constraint (σL g.edges[e].src) = σR g.edges[e].dst :=
      hsat_edge g.edges[e] (List.getElem_mem he)
    let ur₀ : Σ u : (leftVertices g).toFinset, Fin (degL g u.1) :=
      ⟨⟨g.edges[e].src, hsrcMem⟩, ⟨r₁, hr₁⟩⟩
    let vr₀ : Σ v : (rightVertices g).toFinset, Fin (degR g v.1) :=
      ⟨⟨g.edges[e].dst, hdstMem⟩, ⟨r₂, hr₂⟩⟩
    cases hbit : G.mem x (σR g.edges[e].dst)
    · -- `G.mem x (σR dst) = false`: covered ONLY by `pickL ur₀`.
      refine ⟨pickL ur₀, ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        ?_⟩, ?_⟩
      · have hspec := Classical.choose_spec (hLeftExists ur₀.1.1 ur₀.1.2 ur₀.2.1 ur₀.2.2)
        refine (hMemLeft _ he hx hr₂).2 ?_
        rw [hspec]
        exact ⟨rfl, rfl, hcon.symm ▸ hbit⟩
      · rintro i ⟨hiC, hiMem⟩
        rcases Finset.mem_union.1 hiC with hiL | hiR
        · obtain ⟨⟨⟨u, hu⟩, ⟨r₁', hr₁'⟩⟩, -, rfl⟩ := Finset.mem_image.1 hiL
          have hspec := Classical.choose_spec (hLeftExists u hu r₁' hr₁')
          have h1 := (hMemLeft _ he hx hr₂).1 hiMem
          rw [hspec] at h1
          have huEq : u = g.edges[e].src := h1.1.symm
          have hrEq : r₁' = r₁ := h1.2.1.symm
          subst huEq
          subst hrEq
          rfl
        · obtain ⟨vr, -, rfl⟩ := Finset.mem_image.1 hiR
          have hspec := Classical.choose_spec (hRightExists vr.1.1 vr.1.2 vr.2.1 vr.2.2)
          have h1 := (hMemRight _ he hx hr₁).1 hiMem
          rw [hspec] at h1
          have htrue : G.mem x (σR g.edges[e].dst) = true := h1.1 ▸ h1.2.2
          rw [hbit] at htrue
          cases htrue
    · -- `G.mem x (σR dst) = true`: covered ONLY by `pickR vr₀`.
      refine ⟨pickR vr₀, ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        ?_⟩, ?_⟩
      · have hspec := Classical.choose_spec (hRightExists vr₀.1.1 vr₀.1.2 vr₀.2.1 vr₀.2.2)
        refine (hMemRight _ he hx hr₁).2 ?_
        rw [hspec]
        exact ⟨rfl, rfl, hbit⟩
      · rintro i ⟨hiC, hiMem⟩
        rcases Finset.mem_union.1 hiC with hiL | hiR
        · obtain ⟨ur, -, rfl⟩ := Finset.mem_image.1 hiL
          have hspec := Classical.choose_spec (hLeftExists ur.1.1 ur.1.2 ur.2.1 ur.2.2)
          have h1 := (hMemLeft _ he hx hr₂).1 hiMem
          rw [hspec] at h1
          have hfalse : G.mem x (σR g.edges[e].dst) = false := by
            rw [← hcon, h1.1]; exact h1.2.2
          rw [hbit] at hfalse
          cases hfalse
        · obtain ⟨⟨⟨v, hv⟩, ⟨r₂', hr₂'⟩⟩, -, rfl⟩ := Finset.mem_image.1 hiR
          have hspec := Classical.choose_spec (hRightExists v hv r₂' hr₂')
          have h1 := (hMemRight _ he hx hr₁).1 hiMem
          rw [hspec] at h1
          have hvEq : v = g.edges[e].dst := h1.1.symm
          have hrEq : r₂' = r₂ := h1.2.1.symm
          subst hvEq
          subst hrEq
          rfl
  · -- Cardinality bound: `|C| ≤ |CL| + |CR| ≤ ∑ degL + ∑ degR = 2 * g.edges.length`.
    have hCL : CL.card ≤ g.edges.length := by
      calc CL.card ≤ (Finset.univ :
            Finset (Σ u : (leftVertices g).toFinset, Fin (degL g u.1))).card :=
            Finset.card_image_le
        _ = ∑ u : (leftVertices g).toFinset, degL g u.1 := by simp
        _ = ∑ u ∈ (leftVertices g).toFinset, degL g u := Finset.sum_coe_sort _ _
        _ = g.edges.length := sum_deg_eq_edges_length g Edge.src _ fun d hd =>
            List.mem_toFinset.2 (by
              simp only [leftVertices, List.mem_eraseDupsBy_eq, List.mem_map]; exact ⟨d, hd, rfl⟩)
    have hCR : CR.card ≤ g.edges.length := by
      calc CR.card ≤ (Finset.univ :
            Finset (Σ v : (rightVertices g).toFinset, Fin (degR g v.1))).card :=
            Finset.card_image_le
        _ = ∑ v : (rightVertices g).toFinset, degR g v.1 := by simp
        _ = ∑ v ∈ (rightVertices g).toFinset, degR g v := Finset.sum_coe_sort _ _
        _ = g.edges.length := sum_deg_eq_edges_length g Edge.dst _ fun d hd =>
            List.mem_toFinset.2 (by
              simp only [rightVertices, List.mem_eraseDupsBy_eq, List.mem_map]; exact ⟨d, hd, rfl⟩)
    calc C.card ≤ CL.card + CR.card := Finset.card_union_le CL CR
      _ ≤ g.edges.length + g.edges.length := add_le_add hCL hCR
      _ = 2 * g.edges.length := by omega

/-- Gap-preserving polynomial-time reduction from `GapLabelCover` to `ExactGapSetCover r`. -/
theorem polyTimeReducible_GapLabelCover_ExactGapSetCover
    {β γ : Type} [Finite β] [Nonempty β] [Finite γ] [DecidableEq γ] [Nonempty γ]
    (encC : (β → γ) ↪ List Bool) {G : PartitionGadget γ} {t : ℕ} (ht : 0 < t)
    (hsep : G.Separates t) {r s : ℝ} (hr : 1 < r)
    (hs : s < (1 - 2 * r / t) * (4 / (t : ℝ) ^ 2)) :
    PromiseProblem.PolyTimeReducible (Graph.encoding encC) encSetCover
      (GapLabelCover β γ 1 s) (ExactGapSetCover r) := by
  classical
  let _ := Fintype.ofFinite β; let _ := Fintype.ofFinite γ
  have hbs (a : β) : a ∈ Finset.univ.toList := Finset.mem_toList.2 (Finset.mem_univ a)
  have hgs (b : γ) : b ∈ Finset.univ.toList := Finset.mem_toList.2 (Finset.mem_univ b)
  refine ⟨SetCoverReduction.toSetCoverOf Finset.univ.toList Finset.univ.toList
      (Classical.arbitrary γ) G,
    SetCoverReduction.computableInPolyTime_toSetCoverOf encC _ _ _ G, ?_, ?_⟩
  · intro g hg
    exact mem_yes_ExactGapSetCoverFn.2
      (setSystemOf_exact_complete hbs hgs G g (PromiseProblem.mem_yes_gapMax.1 hg))
  · intro g hg
    have hm : 0 < g.edges.length := by
      rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hg
      by_contra h0
      have hemp : g.edges = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (by omega))
      have hsat : (g.toGraph projectionEval).Satisfiable :=
        (satisfiable_toGraph_projectionEval_iff g).2
          ⟨fun _ => Classical.arbitrary β, fun _ => Classical.arbitrary γ,
            fun d hd => by rw [hemp] at hd; cases hd⟩
      have hu : (g.toGraph projectionEval).unsatVal = 0 :=
        (ConstraintGraph.unsatVal_eq_zero_iff _).2 hsat
      linarith [hg.1, hg.2]
    rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hg
    refine mem_no_ExactGapSetCoverFn.2
      ⟨SetCoverReduction.setSystemOf_coverable hbs hgs G g, ?_,
        lt_mul_of_one_lt_left (by exact_mod_cast (by omega : 0 < 2 * g.edges.length)) hr⟩
    by_contra hlt; push Not at hlt; push_cast at hlt
    linarith [SetCoverReduction.setSystemOf_sound hbs hgs ht hsep hm (ρ := r) hlt.le]

/-- **Unconditional constant-factor NP-hardness of `ExactGapSetCover c`** for every `c > 1`. -/
theorem exactGapSetCover_npHard_const {c : ℝ} (hc : 1 < c) :
    PromiseProblem.NPHard encSetCover (ExactGapSetCover c) := by
  let t : ℕ := Nat.ceil (4 * c) + 4
  have ht4 : (4 : ℝ) ≤ t := by exact_mod_cast (Nat.le_add_left 4 _)
  have ht_ge : 4 * c ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 4)
  have hδ1 : (1 : ℝ) / (t : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).2 (by nlinarith)
  have hs : (1 : ℝ) / (t : ℝ) ^ 2 < (1 - 2 * c / t) * (4 / (t : ℝ) ^ 2) := by
    have ht0 : (0 : ℝ) < t := by linarith
    have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 * c / t := by
      have : 2 * c / t ≤ 1 / 2 := by rw [div_le_iff₀ ht0]; linarith
      linarith
    calc (1 : ℝ) / (t : ℝ) ^ 2 < 2 / (t : ℝ) ^ 2 :=
          div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos ht0)
      _ = (1 / 2 : ℝ) * (4 / (t : ℝ) ^ 2) := by ring
      _ ≤ (1 - 2 * c / t) * (4 / (t : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hhalf (by positivity)
  obtain ⟨k, _, hLC⟩ := exists_GapLabelCover_npHard (by positivity : (0 : ℝ) < 1 / t ^ 2) hδ1
  exact hLC.trans <| polyTimeReducible_GapLabelCover_ExactGapSetCover
    (β := Fin k → (Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool)))
    (γ := Fin k → Bool × (Fin 6 → Bool))
    (encPi (encPi (encPair encBool (encPi encBool))))
    (by positivity) (boolCubeGadget_separates _ t) hc hs

/-- **Unconditional constant-factor NP-hardness of $\ell_0$-Low Rank Approximation** (`GapL0LRA c`)
for every constant `c > 1`, proved directly on standard Lean axioms by composing
`exactGapSetCover_npHard_const` with `polyTimeReducible_exactGapSetCover_gapL0LRA`. -/
theorem gapL0LRA_npHard_const {c : ℝ} (hc : 1 < c) :
    PromiseProblem.NPHard encL0LRA (GapL0LRA c) :=
  (exactGapSetCover_npHard_const hc).trans (polyTimeReducible_exactGapSetCover_gapL0LRA hc)

/-- If `P ≠ NP`, `GapL0LRA c` does not lie in `PromiseP` for any constant `c > 1`. -/
theorem gapL0LRA_notMem_PromiseP_const {c : ℝ} (hc : 1 < c) {α : Type} {enc : α ↪ List Bool}
    (hpne : P enc ≠ NP enc) : GapL0LRA c ∉ PromiseP encL0LRA :=
  (gapL0LRA_npHard_const hc).notMem_PromiseP hpne

/-- No polynomial-time constant-factor approximation algorithm exists for $\ell_0$-Low Rank
Approximation (when the rank `k` is part of the input) unless `P = NP`. -/
theorem P_eq_NP_of_l0LRA_approx_const {Alg : L0LRAInstance → ℕ} {c : ℝ}
    (hAlg : ComputableInPolyTime Alg encL0LRAInstance encNat)
    (happrox : ∀ I : L0LRAInstance, I.WellFormed →
      I.opt ≤ Alg I ∧ (Alg I : ℝ) ≤ c * (I.opt : ℝ))
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  by_contra hpne
  let C : ℕ := Nat.ceil (max c 1)
  have hCge : c ≤ (C : ℝ) := (le_max_left c 1).trans (Nat.le_ceil _)
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := (le_max_right c 1).trans (Nat.le_ceil _)
  let r : ℝ := (C : ℝ) + 1
  have hr : 1 < r := by linarith
  apply gapL0LRA_notMem_PromiseP_const hr hpne
  rw [mem_PromiseP_iff]
  refine ⟨fun p : L0LRAInstance × ℕ => decide (Alg p.1 ≤ C * p.2), ?_, ?_, ?_⟩
  · have hA1 : ComputableInPolyTime (fun p : L0LRAInstance × ℕ => Alg p.1) encL0LRA encNat :=
      hAlg.comp (by fun_prop)
    have hCmul : ComputableInPolyTime (fun p : L0LRAInstance × ℕ => C * p.2) encL0LRA encNat :=
      ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const C).prod (by fun_prop))
    have hlt := ComputableInPolyTime.binary_lt' hCmul hA1
    have hnot : ComputableInPolyTime (fun p : L0LRAInstance × ℕ => !decide (C * p.2 < Alg p.1))
        encL0LRA encBool := (by fun_prop : ComputableInPolyTime Bool.not encBool encBool).comp hlt
    have heq : (fun p : L0LRAInstance × ℕ => decide (Alg p.1 ≤ C * p.2)) =
        fun p => !decide (C * p.2 < Alg p.1) := by
      funext p; by_cases h : Alg p.1 ≤ C * p.2
      · simp [h, not_lt.2 h]
      · have hgt : C * p.2 < Alg p.1 := Nat.lt_of_not_le h
        simp [h, hgt]
    rwa [heq]
  · rintro ⟨I, ℓ⟩ hyes
    obtain ⟨hwf, hopt⟩ := mem_yes_GapL0LRAFn.1 hyes
    have hle : (Alg I : ℝ) ≤ (C : ℝ) * (ℓ : ℝ) := by
      calc (Alg I : ℝ) ≤ c * (I.opt : ℝ) := (happrox I hwf).2
        _ ≤ (C : ℝ) * (I.opt : ℝ) := mul_le_mul_of_nonneg_right hCge (Nat.cast_nonneg _)
        _ ≤ (C : ℝ) * (ℓ : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.2 hopt) (by linarith)
    exact decide_eq_true (by exact_mod_cast hle)
  · rintro ⟨I, ℓ⟩ hno
    obtain ⟨hwf, hopt, hlt⟩ := mem_no_GapL0LRAFn.1 hno
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
      · simp at hlt
      · exact Nat.cast_pos.2 hpos
    have hgt : (C : ℝ) * (ℓ : ℝ) < (Alg I : ℝ) := by
      calc (C : ℝ) * (ℓ : ℝ) < ((C : ℝ) + 1) * (ℓ : ℝ) := by nlinarith
        _ ≤ (I.opt : ℝ) := hopt
        _ ≤ (Alg I : ℝ) := Nat.cast_le.2 (happrox I hwf).1
    exact decide_eq_false (not_le.2 (by exact_mod_cast hgt))

/-! ### Per-instance `Ω(log N)`-gap $\ell_0$-LRA family (`exists_setCover_log_gap`) -/

/-- **Per-instance logarithmic gap for $\ell_0$-Low Rank Approximation**: composing
`Cslib.Complexity.exists_setCover_log_gap` with `setSystemOf_exact_complete` and
`setCoverToL0LRA` produces an explicit well-formed `L0LRAInstance` `I` of dimension `≤ (m_S + 1)^2`
with an `Ω(log n_S)` gap between YES (`I.opt ≤ 2 * |E|`) and NO (`c * log n_S * (2 * |E|) ≤ I.opt`)
instances from any Label Cover instance `g` of soundness `≤ 1 / t^2`. -/
theorem exists_l0LRA_log_gap {β γ : Type} [Fintype β] [Nonempty β]
    [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {c : ℝ} (hc0 : 0 < c) (hc : c < 1 / (4 * Real.log 2))
    (g : Graph (β → γ)) (hm : 0 < List.length g.edges)
    {t : ℕ} (ht : logGapThreshold c 3 g.edges.length (Fintype.card γ) ≤ t) :
    4 ≤ t ∧ ∃ G : PartitionGadget γ, G.Separates t ∧
      G.size = 2 ^ t * (t * Nat.clog 2 (2 * Fintype.card γ + 1) + 1) ∧
      let S := SetCoverReduction.setSystemOf Finset.univ.toList Finset.univ.toList
        (Classical.arbitrary γ) G g
      let ℓ := 2 * List.length g.edges
      let I := (setCoverToL0LRA (S, ℓ)).1
      I.WellFormed ∧ I.maxDim ≤ (S.sets.length + 1) ^ 2 ∧
      (1 ≤ 1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) →
        I.opt ≤ ℓ) ∧
      (1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) ≤ 1 / (t : ℝ) ^ 2 →
        c * Real.log (S.ground.length : ℝ) * (ℓ : ℝ) ≤ (I.opt : ℝ) ∧
        (ℓ : ℝ) < c * Real.log (S.ground.length : ℝ) * (ℓ : ℝ)) := by
  obtain ⟨ht4, G, hsep, hGsize, hcov, _, hno⟩ := exists_setCover_log_gap hc0 hc g hm ht
  have hbs (a : β) : a ∈ Finset.univ.toList := Finset.mem_toList.2 (Finset.mem_univ a)
  have hgs (b : γ) : b ∈ Finset.univ.toList := Finset.mem_toList.2 (Finset.mem_univ b)
  refine ⟨ht4, G, hsep, hGsize, setCoverToL0LRA_wellFormed _, setCoverToL0LRA_maxDim_le _, ?_, ?_⟩
  · intro hsat
    obtain ⟨C, hC, hcard⟩ := setSystemOf_exact_complete hbs hgs G g hsat
    exact setCoverToL0LRA_complete hC hcard
  · intro hunsat
    obtain ⟨_, hopt, hlt⟩ := mem_no_GapSetCoverFn.1 (hno hunsat)
    have hsound : ((SetCoverReduction.setSystemOf Finset.univ.toList Finset.univ.toList
        (Classical.arbitrary γ) G g).optCoverSize : ℝ) ≤
        ((setCoverToL0LRA (SetCoverReduction.setSystemOf Finset.univ.toList Finset.univ.toList
          (Classical.arbitrary γ) G g, 2 * g.edges.length)).1.opt : ℝ) :=
      Nat.cast_le.2 (setCoverToL0LRA_sound hcov)
    exact ⟨hopt.trans hsound, hlt⟩

end Papers.arxiv_2311_00892
