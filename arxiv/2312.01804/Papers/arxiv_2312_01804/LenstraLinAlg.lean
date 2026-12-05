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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Rational Linear Algebra and Extended-Euclidean Unimodular Completion for Lenstra ILP

This module defines integer linear inequality systems (`IntLinearSystem`, `ILPFeasible`,
`LPFeasible`, `IsBoundedLP`) and provides two exact, bit-length-bounded algebraic primitives used
by our fixed-dimension bounded ILP solver (`LenstraMath`, `LenstraPolyTime`):

1. **No-swap Gauss-Jordan elimination over `ℚ` (`ratRREF` / `ratRREFClamped`)**, yielding exact
   determinant (`ratDet`), nonsingular linear solve (`ratSolve`), matrix inverse (`ratInv`), and
   nonzero integer nullspace vector (`ratNullVec`), together with a Hadamard / Schur-complement
   bit-length bound guaranteeing that the bit-length clamp never triggers on valid inputs.
2. **Nonnegative extended-Euclidean `2 × 2` Bézout elimination (`euclid2Nat` / `euclid2Int`)**
   and **iterated unimodular completion (`euclidUnimodular`)**, constructing `U, Uinv ∈ GL_p(ℤ)`
   with `U * Uinv = 1`, `h ⬝ᵥ (U c) = g * c_{p-1}`, `g ≠ 0`, and polynomial entry bit-length.
-/

namespace Papers.arxiv_2312_01804

public section

open Turing.MultiTapeTM

/-! ### Integer Linear Systems and Bit-Length Predicates -/

/-- An integer linear inequality system `A x ≤ b` in `numVars` integer variables, where each row
`(a, b)` encodes `∑ j, a[j] * x_j ≤ b` (missing entries default to `0`). -/
@[ext]
structure IntLinearSystem where
  /-- Number of variables `p`. -/
  numVars : ℕ
  /-- List of linear inequality rows `(coeffs, rhs)`. -/
  rows : List (List ℤ × ℤ)
  deriving DecidableEq

/-- Binary-coefficient, unary-dimension encoding of an `IntLinearSystem`. -/
@[expose]
def encIntLinearSystem : IntLinearSystem ↪ List Bool :=
  let e : IntLinearSystem ↪ ℕ × List (List ℤ × ℤ) :=
    ⟨fun s => (s.numVars, s.rows), fun s₁ s₂ h => by
      cases s₁; cases s₂; simp only [Prod.mk.injEq] at h; simp [h.1, h.2]⟩
  e.trans (encPair encUnary (encList (encPair (encList encIntBin) encIntBin)))

/-- Integer feasibility of an `IntLinearSystem`: existence of `x : Fin p → ℤ` satisfying every
inequality `∑ j, a_j * x_j ≤ b`. -/
def ILPFeasible (sys : IntLinearSystem) : Prop :=
  ∃ x : Fin sys.numVars → ℤ,
    ∀ r ∈ sys.rows, (∑ j : Fin sys.numVars, r.1.getD j.val 0 * x j) ≤ r.2

/-- Real (LP relaxation) membership of a point `x : Fin p → ℝ` in the polyhedron of `sys`. -/
def InPolyhedron (sys : IntLinearSystem) (x : Fin sys.numVars → ℝ) : Prop :=
  ∀ r ∈ sys.rows, (∑ j : Fin sys.numVars, (r.1.getD j.val 0 : ℝ) * x j) ≤ (r.2 : ℝ)

/-- Real feasibility (LP relaxation) of an `IntLinearSystem`. -/
def LPFeasible (sys : IntLinearSystem) : Prop :=
  ∃ x : Fin sys.numVars → ℝ, InPolyhedron sys x

/-- Boundedness of the LP relaxation polyhedron of `sys`. -/
def IsBoundedLP (sys : IntLinearSystem) : Prop :=
  ∃ R : ℝ, ∀ x : Fin sys.numVars → ℝ, InPolyhedron sys x → ∀ j : Fin sys.numVars, |x j| ≤ R

theorem ilpFeasible_iff (sys : IntLinearSystem) :
    ILPFeasible sys ↔ ∃ x : Fin sys.numVars → ℤ,
      ∀ r ∈ sys.rows, (∑ j : Fin sys.numVars, r.1.getD j.val 0 * x j) ≤ r.2 :=
  Iff.rfl

theorem inPolyhedron_iff (sys : IntLinearSystem) (x : Fin sys.numVars → ℝ) :
    InPolyhedron sys x ↔
      ∀ r ∈ sys.rows, (∑ j : Fin sys.numVars, (r.1.getD j.val 0 : ℝ) * x j) ≤ (r.2 : ℝ) :=
  Iff.rfl

theorem lpFeasible_iff (sys : IntLinearSystem) :
    LPFeasible sys ↔ ∃ x : Fin sys.numVars → ℝ, InPolyhedron sys x :=
  Iff.rfl

theorem isBoundedLP_iff (sys : IntLinearSystem) :
    IsBoundedLP sys ↔
      ∃ R : ℝ, ∀ x : Fin sys.numVars → ℝ, InPolyhedron sys x → ∀ j : Fin sys.numVars, |x j| ≤ R :=
  Iff.rfl

/-- Boolean size predicate checking that an integer's binary magnitude size is at most `B`. -/
@[expose]
def intSizeOk (B : ℕ) (z : ℤ) : Bool :=
  decide (z.natAbs.size ≤ B)

theorem intSizeOk_eq (B : ℕ) (z : ℤ) : intSizeOk B z = decide (z.natAbs.size ≤ B) := rfl

/-- Boolean size predicate checking that a rational's reduced numerator and denominator sizes are
both at most `B`. -/
@[expose]
def ratSizeOk (B : ℕ) (q : ℚ) : Bool :=
  decide (q.num.natAbs.size ≤ B) && decide (q.den.size ≤ B)

theorem ratSizeOk_eq (B : ℕ) (q : ℚ) :
    ratSizeOk B q = (decide (q.num.natAbs.size ≤ B) && decide (q.den.size ≤ B)) := rfl

/-- Check that every entry of a rational matrix has numerator and denominator size at most `B`. -/
@[expose]
def matRatSizeOk (B : ℕ) (M : List (List ℚ)) : Bool :=
  M.all fun row => row.all (ratSizeOk B)

/-- Check that every entry of an integer matrix has magnitude size at most `B`. -/
@[expose]
def matIntSizeOk (B : ℕ) (M : List (List ℤ)) : Bool :=
  M.all fun row => row.all (intSizeOk B)

/-- Maximum binary size (`Nat.size`) of any integer coefficient or RHS in `sys`, plus `1`. -/
@[expose]
def maxSysBits (sys : IntLinearSystem) : ℕ :=
  sys.rows.foldl (fun acc r =>
    let rowMax := r.1.foldl (fun m z => max m z.natAbs.size) acc
    max rowMax r.2.natAbs.size) 1

theorem one_le_maxSysBits (sys : IntLinearSystem) : 1 ≤ maxSysBits sys := by
  have hfold : ∀ (L : List (List ℤ × ℤ)) (a : ℕ),
      a ≤ L.foldl (fun acc r =>
        max (r.1.foldl (fun m z => max m z.natAbs.size) acc) r.2.natAbs.size) a := by
    intro L
    induction L with
    | nil => intro a; exact le_rfl
    | cons r tl ih =>
      intro a
      have h1 : a ≤ r.1.foldl (fun m z => max m z.natAbs.size) a := by
        clear ih tl
        induction r.1 generalizing a with
        | nil => exact le_rfl
        | cons z zs ihz => exact le_trans (le_max_left _ _) (ihz _)
      exact le_trans (le_trans h1 (le_max_left _ _)) (ih _)
  exact hfold sys.rows 1

theorem entry_size_le_maxSysBits (sys : IntLinearSystem) {r : List ℤ × ℤ} (hr : r ∈ sys.rows) :
    r.2.natAbs.size ≤ maxSysBits sys ∧ ∀ z ∈ r.1, z.natAbs.size ≤ maxSysBits sys := by
  have hfold_mono : ∀ (L : List (List ℤ × ℤ)) {a b : ℕ}, a ≤ b →
      L.foldl (fun acc r =>
        max (r.1.foldl (fun m z => max m z.natAbs.size) acc) r.2.natAbs.size) a ≤
      L.foldl (fun acc r =>
        max (r.1.foldl (fun m z => max m z.natAbs.size) acc) r.2.natAbs.size) b := by
    intro L
    induction L with
    | nil => intro _ _ h; exact h
    | cons x tl ih =>
      intro a b hab
      refine ih (max_le_max_right _ ?_)
      clear ih tl
      induction x.1 generalizing a b with
      | nil => exact hab
      | cons z zs ihz => exact ihz (max_le_max_right _ hab)
  have hfold_ge : ∀ (L : List (List ℤ × ℤ)) (a : ℕ),
      a ≤ L.foldl (fun acc r =>
        max (r.1.foldl (fun m z => max m z.natAbs.size) acc) r.2.natAbs.size) a := by
    intro L
    induction L with
    | nil => intro a; exact le_rfl
    | cons x tl ih =>
      intro a
      have h1 : a ≤ x.1.foldl (fun m z => max m z.natAbs.size) a := by
        clear ih tl
        induction x.1 generalizing a with
        | nil => exact le_rfl
        | cons z zs ihz => exact le_trans (le_max_left _ _) (ihz _)
      exact le_trans (le_trans h1 (le_max_left _ _)) (ih _)
  have hmem_row : ∀ (L : List ℤ) (a : ℕ) (z : ℤ), z ∈ L →
      z.natAbs.size ≤ L.foldl (fun m w => max m w.natAbs.size) a := by
    intro L
    induction L with
    | nil => intro _ _ h; simp at h
    | cons w tl ih =>
      intro a z hz
      rcases List.mem_cons.mp hz with rfl | htl
      · have hge : ∀ (T : List ℤ) (c : ℕ), c ≤ T.foldl (fun m u => max m u.natAbs.size) c := by
          intro T; induction T with
          | nil => intro c; exact le_rfl
          | cons u ts iht => intro c; exact le_trans (le_max_left _ _) (iht _)
        exact le_trans (le_max_right _ _) (hge tl _)
      · exact ih _ z htl
  have hmain : ∀ (L : List (List ℤ × ℤ)) (a : ℕ), r ∈ L →
      r.2.natAbs.size ≤ L.foldl (fun acc x =>
        max (x.1.foldl (fun m z => max m z.natAbs.size) acc) x.2.natAbs.size) a ∧
      ∀ z ∈ r.1, z.natAbs.size ≤ L.foldl (fun acc x =>
        max (x.1.foldl (fun m z => max m z.natAbs.size) acc) x.2.natAbs.size) a := by
    intro L
    induction L with
    | nil => intro _ h; simp at h
    | cons x tl ih =>
      intro a hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨le_trans (le_max_right _ _) (hfold_ge tl _),
          fun z hz => le_trans (le_trans (hmem_row _ a z hz) (le_max_left _ _)) (hfold_ge tl _)⟩
      · exact ih _ htl
  exact hmain sys.rows 1 hr

/-! ### Matrix Conversion and Bit-Size Utilities -/

/-- Interpret a `List (List ℚ)` as an `r × c` rational matrix (missing entries default to `0`). -/
@[expose]
def ratMatOfList (r c : ℕ) (M : List (List ℚ)) : Matrix (Fin r) (Fin c) ℚ :=
  fun i j => (M.getD i.val []).getD j.val 0

theorem ratMatOfList_apply (r c : ℕ) (M : List (List ℚ)) (i : Fin r) (j : Fin c) :
    ratMatOfList r c M i j = (M.getD i.val []).getD j.val 0 := rfl

/-- Interpret a `List (List ℤ)` as an `r × c` integer matrix (missing entries default to `0`). -/
@[expose]
def intMatOfList (r c : ℕ) (M : List (List ℤ)) : Matrix (Fin r) (Fin c) ℤ :=
  fun i j => (M.getD i.val []).getD j.val 0

theorem intMatOfList_apply (r c : ℕ) (M : List (List ℤ)) (i : Fin r) (j : Fin c) :
    intMatOfList r c M i j = (M.getD i.val []).getD j.val 0 := rfl

/-- Interpret a `List ℚ` as a rational vector `Fin p → ℚ`. -/
@[expose]
def ratVecOfList (p : ℕ) (v : List ℚ) : Fin p → ℚ :=
  fun i => v.getD i.val 0

theorem ratVecOfList_apply (p : ℕ) (v : List ℚ) (i : Fin p) :
    ratVecOfList p v i = v.getD i.val 0 := rfl

/-- Interpret a `List ℤ` as an integer vector `Fin p → ℤ`. -/
@[expose]
def intVecOfList (p : ℕ) (v : List ℤ) : Fin p → ℤ :=
  fun i => v.getD i.val 0

theorem intVecOfList_apply (p : ℕ) (v : List ℤ) (i : Fin p) :
    intVecOfList p v i = v.getD i.val 0 := rfl

/-- Elementary factorial bound: `n! ≤ 2 ^ (n * n)`. -/
theorem factorial_le_two_pow_sq (n : ℕ) : n.factorial ≤ 2 ^ (n * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ]
    have h1 : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : n + 1 + n * n ≤ (n + 1) * (n + 1) := by nlinarith
    calc (n + 1) * n.factorial
        ≤ 2 ^ (n + 1) * 2 ^ (n * n) := Nat.mul_le_mul h1 ih
      _ = 2 ^ (n + 1 + n * n) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ((n + 1) * (n + 1)) := Nat.pow_le_pow_right (by omega) h2

/-- Leibniz absolute-value bound for integer matrix determinants: if every entry of an `n × n`
integer matrix `A` has `|A i j| ≤ B`, then `|A.det| ≤ n! * B ^ n`. -/
theorem natAbs_det_le_factorial_mul_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {B : ℕ}
    (hB : ∀ i j, (A i j).natAbs ≤ B) :
    A.det.natAbs ≤ n.factorial * B ^ n := by
  classical
  rw [Matrix.det_apply]
  have hsum_abs : ∀ {ι : Type} (s : Finset ι) (f : ι → ℤ),
      (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
    intro ι s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  have hprod_abs : ∀ {ι : Type} (s : Finset ι) (f : ι → ℤ),
      (∏ x ∈ s, f x).natAbs = ∏ x ∈ s, (f x).natAbs := by
    intro ι s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
  have h1 : (∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) i).natAbs ≤
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) i).natAbs :=
    hsum_abs Finset.univ (fun σ => (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) i)
  refine le_trans h1 ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) i).natAbs ≤ B ^ n := by
    intro σ
    have hmul : ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) i).natAbs =
        ∏ i : Fin n, (A (σ i) i).natAbs := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp [h, hprod_abs]
    rw [hmul]
    calc ∏ i : Fin n, (A (σ i) i).natAbs
        ≤ ∏ _i : Fin n, B := Finset.prod_le_prod fun i _ => hB (σ i) i
      _ = B ^ n := by simp
  calc ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) i).natAbs
      ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := Finset.sum_le_sum fun σ _ => hterm σ
    _ = Fintype.card (Equiv.Perm (Fin n)) * B ^ n := by simp
    _ = n.factorial * B ^ n := by simp [Fintype.card_perm]

/-- If `q : ℚ` satisfies `(d : ℚ) * q = (a : ℚ)` with `d ≠ 0`, then `q.num.natAbs ≤ a.natAbs` and
`q.den ≤ d.natAbs`. -/
theorem rat_num_den_le_of_mul_eq {q : ℚ} {a d : ℤ} (hd : d ≠ 0)
    (heq : (d : ℚ) * q = (a : ℚ)) :
    q.num.natAbs ≤ a.natAbs ∧ q.den ≤ d.natAbs := by
  have hq : q = Rat.divInt a d := by
    rw [Rat.divInt_eq_div]
    have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
    exact (eq_div_iff hdq).mpr (by rw [mul_comm]; exact heq)
  have hmul : q.num * d = a * (q.den : ℤ) := by
    have h1 : ((q.num * d : ℤ) : ℚ) = ((a * (q.den : ℤ) : ℤ) : ℚ) := by
      push_cast
      have hqn : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
      rw [hqn]
      calc q * (q.den : ℚ) * (d : ℚ) = ((d : ℚ) * q) * (q.den : ℚ) := by ring
        _ = (a : ℚ) * (q.den : ℚ) := by rw [heq]
    exact Int.cast_injective h1
  have habs : q.num.natAbs * d.natAbs = a.natAbs * q.den := by
    have := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul] using this
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hden_dvd : q.den ∣ d.natAbs :=
    hcop.symm.dvd_of_dvd_mul_left ⟨a.natAbs, by rw [habs, mul_comm]⟩
  have hden_le : q.den ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hden_dvd
  have hnum_dvd : q.num.natAbs ∣ a.natAbs :=
    hcop.dvd_of_dvd_mul_right ⟨d.natAbs, habs.symm⟩
  have hnum_le : q.num.natAbs ≤ a.natAbs := by
    by_cases ha : a.natAbs = 0
    · have : q.num.natAbs = 0 := by
        have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
        rw [ha, zero_mul] at habs
        exact (Nat.mul_eq_zero.mp habs).resolve_right (Nat.ne_of_gt hpos)
      omega
    · exact Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hnum_dvd
  exact ⟨hnum_le, hden_le⟩

/-! ### No-Swap Gauss-Jordan Elimination over `ℚ` -/

/-- State of no-swap Gauss-Jordan elimination: current rational matrix, list of chosen
`(pivotRow, pivotCol)` pairs, and running product of pivot entries. -/
abbrev RatRREFState := List (List ℚ) × List (ℕ × ℕ) × ℚ

/-- Single column elimination step of no-swap Gauss-Jordan elimination over `ℚ`. -/
@[expose]
def ratRREFColStep (st : RatRREFState) (col : ℕ) : RatRREFState :=
  let mat := st.1
  let pivots := st.2.1
  let detAcc := st.2.2
  match (List.range mat.length).find? fun r =>
      !(pivots.any fun p => p.1 == r) && !decide ((mat.getD r []).getD col 0 = 0) with
  | none => (mat, pivots, 0)
  | some pr =>
    let piv := (mat.getD pr []).getD col 0
    let pRow := (mat.getD pr []).map fun x => x / piv
    let mat' := (List.range mat.length).map fun i =>
      if i == pr then pRow
      else
        let row := mat.getD i []
        let f := row.getD col 0
        (List.range row.length).map fun j => row.getD j 0 - f * pRow.getD j 0
    (mat', pivots ++ [(pr, col)], detAcc * piv)

/-- Clamped column step: performs `ratRREFColStep` only if `mat` and `detAcc` stay within
`maxBits` bit-length; otherwise leaves `st` unchanged. -/
@[expose]
def ratRREFColStepClamped (maxBits : ℕ) (st : RatRREFState) (col : ℕ) : RatRREFState :=
  if matRatSizeOk maxBits st.1 && ratSizeOk maxBits st.2.2 then
    let st' := ratRREFColStep st col
    if matRatSizeOk maxBits st'.1 && ratSizeOk maxBits st'.2.2 then st' else st
  else st

/-- Run no-swap Gauss-Jordan elimination across the first `numCols` columns (unclamped). -/
@[expose]
def ratRREF (numCols : ℕ) (M : List (List ℚ)) : RatRREFState :=
  (List.range numCols).foldl ratRREFColStep (M, [], 1)

/-- Clamped no-swap Gauss-Jordan elimination across the first `numCols` columns. -/
@[expose]
def ratRREFClamped (maxBits numCols : ℕ) (M : List (List ℚ)) : RatRREFState :=
  (List.range numCols).foldl (ratRREFColStepClamped maxBits) (M, [], 1)

/-- Sign `(-1)^(inversions)` of a list of distinct row indices `L : List ℕ` as a rational `±1`. -/
@[expose]
def listPermSign (L : List ℕ) : ℚ :=
  let invs := (List.range L.length).foldl (fun acc a =>
    acc + (List.range L.length).countP fun b =>
      decide (a < b) && decide (L.getD b 0 < L.getD a 0)) 0
  if invs % 2 == 0 then 1 else -1

/-- Determinant of a `p × p` rational matrix via clamped Gauss-Jordan elimination. -/
@[expose]
def ratDet (maxBits p : ℕ) (M : List (List ℚ)) : ℚ :=
  let st := ratRREFClamped maxBits p M
  if st.2.1.length == p then listPermSign (st.2.1.map Prod.fst) * st.2.2 else 0

/-- Solve `M x = b` for a `p × p` rational matrix `M` and length-`p` vector `b`. Returns `some x`
iff `M` is nonsingular. -/
@[expose]
def ratSolve (maxBits p : ℕ) (M : List (List ℚ)) (b : List ℚ) : Option (List ℚ) :=
  let aug := (List.range p).map fun i =>
    ((List.range p).map fun j => (M.getD i []).getD j 0) ++ [b.getD i 0]
  let st := ratRREFClamped maxBits p aug
  if st.2.1.length == p then
    some ((List.range p).map fun col =>
      match st.2.1.find? fun prc => prc.2 == col with
      | some (pr, _) => (st.1.getD pr []).getD p 0
      | none => 0)
  else none

/-- Compute the inverse `M⁻¹` of a `p × p` rational matrix `M`. Returns `some M⁻¹` iff `M` is
nonsingular. -/
@[expose]
def ratInv (maxBits p : ℕ) (M : List (List ℚ)) : Option (List (List ℚ)) :=
  let aug := (List.range p).map fun i =>
    ((List.range p).map fun j => (M.getD i []).getD j 0) ++
    ((List.range p).map fun j => if i == j then (1 : ℚ) else 0)
  let st := ratRREFClamped maxBits p aug
  if st.2.1.length == p then
    some ((List.range p).map fun col =>
      match st.2.1.find? fun prc => prc.2 == col with
      | some (pr, _) => (List.range p).map fun j => (st.1.getD pr []).getD (p + j) 0
      | none => List.replicate p 0)
  else none

/-- Compute a nonzero integer vector `h ∈ ℤ^p \ {0}` in the right kernel of a rational matrix `D`
with `p` columns, returning `some h` whenever `rank D < p`. -/
@[expose]
def ratNullVec (maxBits p : ℕ) (D : List (List ℚ)) : Option (List ℤ) :=
  let rect := D.map fun row => (List.range p).map fun j => row.getD j 0
  let st := ratRREFClamped maxBits p rect
  match (List.range p).find? fun c => !(st.2.1.any fun prc => prc.2 == c) with
  | none => none
  | some c₀ =>
    let w : List ℚ := (List.range p).map fun col =>
      if col == c₀ then 1
      else
        match st.2.1.find? fun prc => prc.2 == col with
        | some (pr, _) => -((st.1.getD pr []).getD c₀ 0)
        | none => 0
    let denProd : ℤ := w.foldl (fun acc q => acc * (q.den : ℤ)) 1
    some (w.map fun q => q.num * (denProd / (q.den : ℤ)))

theorem ratRREFColStep_eq (st : RatRREFState) (col : ℕ) :
    ratRREFColStep st col =
      (let mat := st.1
      let pivots := st.2.1
      let detAcc := st.2.2
      match (List.range mat.length).find? fun r =>
          !(pivots.any fun p => p.1 == r) && !decide ((mat.getD r []).getD col 0 = 0) with
      | none => (mat, pivots, 0)
      | some pr =>
        let piv := (mat.getD pr []).getD col 0
        let pRow := (mat.getD pr []).map fun x => x / piv
        let mat' := (List.range mat.length).map fun i =>
          if i == pr then pRow
          else
            let row := mat.getD i []
            let f := row.getD col 0
            (List.range row.length).map fun j => row.getD j 0 - f * pRow.getD j 0
        (mat', pivots ++ [(pr, col)], detAcc * piv)) := rfl

theorem ratRREFColStepClamped_eq (maxBits : ℕ) (st : RatRREFState) (col : ℕ) :
    ratRREFColStepClamped maxBits st col =
      (if matRatSizeOk maxBits st.1 && ratSizeOk maxBits st.2.2 then
        let st' := ratRREFColStep st col
        if matRatSizeOk maxBits st'.1 && ratSizeOk maxBits st'.2.2 then st' else st
      else st) := rfl

theorem listPermSign_eq (L : List ℕ) :
    listPermSign L =
      (let invs := (List.range L.length).foldl (fun acc a =>
        acc + (List.range L.length).countP fun b =>
          decide (a < b) && decide (L.getD b 0 < L.getD a 0)) 0
      if invs % 2 == 0 then 1 else -1) := rfl

theorem ratDet_eq (maxBits p : ℕ) (M : List (List ℚ)) :
    ratDet maxBits p M =
      (let st := ratRREFClamped maxBits p M
      if st.2.1.length == p then listPermSign (st.2.1.map Prod.fst) * st.2.2 else 0) := rfl

theorem ratSolve_eq (maxBits p : ℕ) (M : List (List ℚ)) (b : List ℚ) :
    ratSolve maxBits p M b =
      (let aug := (List.range p).map fun i =>
        ((List.range p).map fun j => (M.getD i []).getD j 0) ++ [b.getD i 0]
      let st := ratRREFClamped maxBits p aug
      if st.2.1.length == p then
        some ((List.range p).map fun col =>
          match st.2.1.find? fun prc => prc.2 == col with
          | some (pr, _) => (st.1.getD pr []).getD p 0
          | none => 0)
      else none) := rfl

theorem ratInv_eq (maxBits p : ℕ) (M : List (List ℚ)) :
    ratInv maxBits p M =
      (let aug := (List.range p).map fun i =>
        ((List.range p).map fun j => (M.getD i []).getD j 0) ++
        ((List.range p).map fun j => if i == j then (1 : ℚ) else 0)
      let st := ratRREFClamped maxBits p aug
      if st.2.1.length == p then
        some ((List.range p).map fun col =>
          match st.2.1.find? fun prc => prc.2 == col with
          | some (pr, _) => (List.range p).map fun j => (st.1.getD pr []).getD (p + j) 0
          | none => List.replicate p 0)
      else none) := rfl

theorem ratNullVec_eq (maxBits p : ℕ) (D : List (List ℚ)) :
    ratNullVec maxBits p D =
      (let rect := D.map fun row => (List.range p).map fun j => row.getD j 0
      let st := ratRREFClamped maxBits p rect
      match (List.range p).find? fun c => !(st.2.1.any fun prc => prc.2 == c) with
      | none => none
      | some c₀ =>
        let w : List ℚ := (List.range p).map fun col =>
          if col == c₀ then 1
          else
            match st.2.1.find? fun prc => prc.2 == col with
            | some (pr, _) => -((st.1.getD pr []).getD c₀ 0)
            | none => 0
        let denProd : ℤ := w.foldl (fun acc q => acc * (q.den : ℤ)) 1
        some (w.map fun q => q.num * (denProd / (q.den : ℤ)))) := rfl

/-! ### Correctness and Bit-Length Invariant of `ratRREF` -/

/-- Structural invariant maintained by no-swap Gauss-Jordan elimination on an `r × c` rectangular
matrix `M₀` after processing columns `0, ..., k - 1`. -/
structure RREFInv {r c : ℕ} (M₀ : Matrix (Fin r) (Fin c) ℚ) (k : ℕ)
    (st : RatRREFState) : Prop where
  k_le_c : k ≤ c
  row_count : st.1.length = r
  col_count : ∀ row ∈ st.1, row.length = c
  pivots_lt : ∀ p ∈ st.2.1, p.1 < r ∧ p.2 < k
  pivots_rows_nd : (st.2.1.map Prod.fst).Nodup
  pivots_cols_nd : (st.2.1.map Prod.snd).Nodup
  pivots_cols_sorted : (st.2.1.map Prod.snd).Pairwise (· < ·)
  left_mult : ∃ E : (Matrix (Fin r) (Fin r) ℚ)ˣ,
    ratMatOfList r c st.1 = (E : Matrix (Fin r) (Fin r) ℚ) * M₀ ∧
    -- Outside pivot rows `P`, row `i` of `E` equals `e_i` on non-pivot rows!
    (∀ i : Fin r, i.val ∉ st.2.1.map Prod.fst →
      ∀ j : Fin r, j.val ∉ st.2.1.map Prod.fst →
        (E : Matrix (Fin r) (Fin r) ℚ) i j = if i = j then 1 else 0) ∧
    -- Pivot rows of `E` are supported exclusively on pivot rows `P`!
    (∀ i : Fin r, i.val ∈ st.2.1.map Prod.fst →
      ∀ j : Fin r, j.val ∉ st.2.1.map Prod.fst →
        (E : Matrix (Fin r) (Fin r) ℚ) i j = 0) ∧
    -- Determinant tracking:
    (st.2.1.length = k → (E : Matrix (Fin r) (Fin r) ℚ).det * st.2.2 = 1)
  pivot_unit : ∀ p, ∀ hp : p ∈ st.2.1, ∀ i : Fin r,
    ratMatOfList r c st.1 i ⟨p.2, lt_of_lt_of_le (pivots_lt p hp).2 k_le_c⟩ =
      if i.val = p.1 then 1 else 0
  nonpivot_zero : ∀ col : Fin c, col.val < k → col.val ∉ st.2.1.map Prod.snd →
    ∀ i : Fin r, i.val ∉ st.2.1.map Prod.fst → ratMatOfList r c st.1 i col = 0
  det_zero_of_skip : st.2.1.length < k → st.2.2 = 0

private lemma rrefInv_init {r c : ℕ} {M : List (List ℚ)} (hr : M.length = r)
    (hc : ∀ row ∈ M, row.length = c) :
    RREFInv (ratMatOfList r c M) 0 (M, [], 1) where
  k_le_c := Nat.zero_le c
  row_count := hr
  col_count := hc
  pivots_lt := by intro p hp; simp at hp
  pivots_rows_nd := List.nodup_nil
  pivots_cols_nd := List.nodup_nil
  pivots_cols_sorted := List.Pairwise.nil
  left_mult := ⟨1, by simp, fun i _ j _ => by simp [Matrix.one_apply],
    fun _ hi => by simp at hi, fun _ => by simp⟩
  pivot_unit := fun p hp => by simp at hp
  nonpivot_zero := fun col hcol => by omega
  det_zero_of_skip := fun h => by omega

/-- Elementary matrix multiplying row `pr` by `piv⁻¹` and subtracting `f i` times the scaled row
`pr` from every other row `i ≠ pr`. -/
private noncomputable def elimElemMatrix {r : ℕ} (pr : Fin r) (piv : ℚ) (f : Fin r → ℚ) :
    Matrix (Fin r) (Fin r) ℚ :=
  fun i j =>
    if i = pr then if j = pr then piv⁻¹ else 0
    else (if i = j then 1 else 0) - f i * (if j = pr then piv⁻¹ else 0)

private lemma elimElemMatrix_mul_apply {r c : ℕ} (pr : Fin r) (piv : ℚ) (f : Fin r → ℚ)
    (A : Matrix (Fin r) (Fin c) ℚ) (i : Fin r) (j : Fin c) :
    (elimElemMatrix pr piv f * A) i j =
      if i = pr then A pr j / piv
      else A i j - f i * (A pr j / piv) := by
  rw [Matrix.mul_apply]
  by_cases hi : i = pr
  · subst hi
    simp only [elimElemMatrix, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, div_eq_inv_mul]
  · simp only [elimElemMatrix, hi, ↓reduceIte, sub_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul,
      Finset.sum_ite_eq', div_eq_inv_mul]

private lemma elimElemMatrix_det {r : ℕ} (pr : Fin r) (piv : ℚ) (f : Fin r → ℚ) :
    (elimElemMatrix pr piv f).det = piv⁻¹ := by
  classical
  let D : Matrix (Fin r) (Fin r) ℚ :=
    (1 : Matrix (Fin r) (Fin r) ℚ).updateRow pr (piv⁻¹ • (1 : Matrix (Fin r) (Fin r) ℚ) pr)
  let L : Matrix (Fin r) (Fin r) ℚ := fun i j =>
    if i = pr then if j = pr then 1 else 0
    else (if i = j then 1 else 0) - f i * (if j = pr then 1 else 0)
  have hLD : elimElemMatrix pr piv f = L * D := by
    ext i j
    rw [Matrix.mul_apply]
    have hD_col : ∀ l : Fin r, D l j =
        if l = pr then (if j = pr then piv⁻¹ else 0) else (if l = j then 1 else 0) := by
      intro l
      dsimp only [D]
      by_cases hl : l = pr
      · subst hl; simp [Matrix.updateRow_self, Matrix.one_apply, eq_comm]
      · simp [hl, Matrix.one_apply]
    simp_rw [hD_col]
    by_cases hi : i = pr
    · subst hi
      rw [Finset.sum_eq_single i]
      · simp [elimElemMatrix, L]
      · intro l _ hli; simp [L, hli]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [elimElemMatrix, L, hi, ↓reduceIte, sub_mul]
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ l : Fin r, (if i = l then (1 : ℚ) else 0) *
          (if l = pr then (if j = pr then piv⁻¹ else 0) else if l = j then 1 else 0) =
          if i = j then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro l _ hli; simp [Ne.symm hli]
        · intro h; exact absurd (Finset.mem_univ i) h
      have h2 : ∑ l : Fin r, f i * (if l = pr then (1 : ℚ) else 0) *
          (if l = pr then (if j = pr then piv⁻¹ else 0) else if l = j then 1 else 0) =
          f i * if j = pr then piv⁻¹ else 0 := by
        rw [Finset.sum_eq_single pr]
        · simp
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ pr) h
      rw [h1, h2]
  have hdetD : D.det = piv⁻¹ := by
    dsimp only [D]
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, Matrix.det_one, mul_one]
  have hdetL : L.det = 1 := by
    have hgen : ∀ S : Finset (Fin r), pr ∉ S →
        (Matrix.of fun i j : Fin r =>
          if i ∈ S then (if i = j then (1 : ℚ) else 0) - f i * (if j = pr then 1 else 0)
          else if i = j then 1 else 0).det = 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        rw [← Matrix.det_one (n := Fin r) (R := ℚ)]
        congr 1; ext i j; simp [Matrix.one_apply]
      | @insert a S haS ih =>
        intro hpr_not
        have hapr : a ≠ pr := fun h => hpr_not (h ▸ Finset.mem_insert_self _ _)
        have hprS : pr ∉ S := fun h => hpr_not (Finset.mem_insert_of_mem h)
        let M_S : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j =>
          if i ∈ S then (if i = j then 1 else 0) - f i * (if j = pr then 1 else 0)
          else if i = j then 1 else 0
        have heq : (Matrix.of fun i j : Fin r =>
            if i ∈ insert a S then
              (if i = j then (1 : ℚ) else 0) - f i * (if j = pr then 1 else 0)
            else if i = j then 1 else 0) =
            M_S.updateRow a (M_S a + (-f a) • M_S pr) := by
          ext i j
          by_cases hia : i = a
          · subst hia
            simp only [Matrix.of_apply, Finset.mem_insert_self, ↓reduceIte,
              Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M_S, haS, hprS]
            have : (if pr = j then (1 : ℚ) else 0) = if j = pr then 1 else 0 := by
              by_cases h : j = pr
              · subst h; simp
              · simp [h, Ne.symm h]
            rw [this]; ring
          · simp [M_S, hia]
        rw [heq, Matrix.det_updateRow_add_smul_self M_S hapr (-f a)]
        exact ih hprS
    have hL_eq : L = Matrix.of (fun i j : Fin r =>
        if i ∈ Finset.univ.erase pr then
          (if i = j then (1 : ℚ) else 0) - f i * (if j = pr then 1 else 0)
        else if i = j then 1 else 0) := by
      ext i j
      by_cases hi : i = pr
      · subst hi; simp [L, eq_comm]
      · simp [L, hi]
    rw [hL_eq]
    exact hgen (Finset.univ.erase pr) (Finset.notMem_erase pr _)
  rw [hLD, Matrix.det_mul, hdetL, hdetD, one_mul]

private lemma rrefInv_step {r c : ℕ} {M₀ : Matrix (Fin r) (Fin c) ℚ} {k : ℕ}
    {st : RatRREFState} (hk : k < c) (hinv : RREFInv M₀ k st) :
    RREFInv M₀ (k + 1) (ratRREFColStep st k) := by
  classical
  unfold ratRREFColStep
  dsimp only
  cases hfind : (List.range st.1.length).find? (fun rr =>
      !(st.2.1.any fun p => p.1 == rr) && !decide ((st.1.getD rr []).getD k 0 = 0)) with
  | none =>
    obtain ⟨E, hEM, hE_out, hE_piv, hE_det⟩ := hinv.left_mult
    refine
      { k_le_c := hk
        row_count := hinv.row_count
        col_count := hinv.col_count
        pivots_lt := fun p hp =>
          ⟨(hinv.pivots_lt p hp).1, Nat.lt_succ_of_lt (hinv.pivots_lt p hp).2⟩
        pivots_rows_nd := hinv.pivots_rows_nd
        pivots_cols_nd := hinv.pivots_cols_nd
        pivots_cols_sorted := hinv.pivots_cols_sorted
        left_mult := ⟨E, hEM, hE_out, hE_piv, fun hlen => by
          exfalso
          have hle : st.2.1.length ≤ k := by
            have hsub : ∀ x ∈ st.2.1.map Prod.snd, x ∈ List.range k := fun x hx => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
              exact List.mem_range.mpr (hinv.pivots_lt p hp).2
            have hcard : (st.2.1.map Prod.snd).toFinset.card ≤ (List.range k).toFinset.card :=
              Finset.card_le_card fun x hx =>
                List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
            rw [List.toFinset_card_of_nodup hinv.pivots_cols_nd, List.length_map,
              List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hcard
            exact hcard
          have hlen' : st.2.1.length = k + 1 := hlen
          omega⟩
        pivot_unit := hinv.pivot_unit
        nonpivot_zero := fun col hcol hnot i hi => by
          by_cases hlt : col.val < k
          · exact hinv.nonpivot_zero col hlt hnot i hi
          · have hck : col.val = k := by omega
            have hnone := List.find?_eq_none.mp hfind i.val
              (List.mem_range.mpr (hinv.row_count.symm ▸ i.isLt))
            have hnot_any : (st.2.1.any fun p => p.1 == i.val) = false := by
              rw [Bool.eq_false_iff]
              intro htrue
              obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp htrue
              exact hi (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp heq⟩)
            simp only [hnot_any, Bool.not_false, Bool.true_and, Bool.not_eq_true',
              decide_eq_false_iff_not, not_not] at hnone
            change (st.1.getD i.val []).getD col.val 0 = 0
            rw [hck]; exact hnone
        det_zero_of_skip := fun _ => rfl }
  | some pr =>
    have hpr_mem := List.mem_of_find?_eq_some hfind
    have hpr_lt : pr < r := by rw [← hinv.row_count]; exact List.mem_range.mp hpr_mem
    have hpr_spec := List.find?_some hfind
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hpr_spec
    have hpr_not_mem : pr ∉ st.2.1.map Prod.fst := by
      intro hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      have : (st.2.1.any fun q => q.1 == p.1) = true := List.any_eq_true.mpr ⟨p, hp, by simp⟩
      rw [hpr_spec.1] at this; cases this
    set piv := (st.1.getD pr []).getD k 0
    have hpiv : piv ≠ 0 := hpr_spec.2
    set pRow := (st.1.getD pr []).map fun x => x / piv
    set mat' := (List.range st.1.length).map fun i =>
      if i == pr then pRow
      else
        let row := st.1.getD i []
        let f := row.getD k 0
        (List.range row.length).map fun j => row.getD j 0 - f * pRow.getD j 0
    have hpRow_len : pRow.length = c := by
      dsimp only [pRow]
      rw [List.length_map, List.getD_eq_getElem _ _ (hinv.row_count.symm ▸ hpr_lt)]
      exact hinv.col_count _ (List.getElem_mem _)
    have hmat'_len : mat'.length = r := by simp [mat', hinv.row_count]
    have hmat'_col : ∀ row ∈ mat', row.length = c := by
      intro row hrow
      simp only [mat', List.mem_map, List.mem_range] at hrow
      obtain ⟨i, hi, rfl⟩ := hrow
      by_cases hipr : (i == pr) = true
      · simp only [hipr, ↓reduceIte]; exact hpRow_len
      · simp only [hipr, Bool.false_eq_true, ↓reduceIte, List.length_map, List.length_range]
        rw [List.getD_eq_getElem _ _ hi]
        exact hinv.col_count _ (List.getElem_mem hi)
    have hmat'_apply : ∀ (i : Fin r) (j : Fin c),
        ratMatOfList r c mat' i j =
          if i.val = pr then ratMatOfList r c st.1 ⟨pr, hpr_lt⟩ j / piv
          else ratMatOfList r c st.1 i j -
            ratMatOfList r c st.1 i ⟨k, hk⟩ * (ratMatOfList r c st.1 ⟨pr, hpr_lt⟩ j / piv) := by
      intro i j
      dsimp only [ratMatOfList]
      have hi_lt : i.val < st.1.length := hinv.row_count.symm ▸ i.isLt
      rw [List.getD_eq_getElem (l := mat') _ (hmat'_len.symm ▸ i.isLt)]
      dsimp only [mat']
      simp only [List.getElem_map, List.getElem_range]
      have hpRow_j : pRow.getD j.val 0 = (st.1.getD pr []).getD j.val 0 / piv := by
        dsimp only [pRow]
        have hlen_pr : (st.1.getD pr []).length = c := by
          rw [List.getD_eq_getElem _ _ (hinv.row_count.symm ▸ hpr_lt)]
          exact hinv.col_count _ (List.getElem_mem _)
        rw [List.getD_eq_getElem (l := st.1.getD pr [] |>.map fun x => x / piv) _
            (by rw [List.length_map, hlen_pr]; exact j.isLt),
          List.getElem_map,
          List.getD_eq_getElem (l := st.1.getD pr []) _ (hlen_pr.symm ▸ j.isLt)]
      by_cases hipr : i.val = pr
      · simp only [hipr, beq_self_eq_true, ↓reduceIte]; exact hpRow_j
      · have hb : (i.val == pr) = false := beq_eq_false_iff_ne.mpr hipr
        have hlen_i : (st.1.getD i.val []).length = c := by
          rw [List.getD_eq_getElem _ _ hi_lt]; exact hinv.col_count _ (List.getElem_mem _)
        simp only [hb, Bool.false_eq_true, ↓reduceIte, hipr]
        rw [List.getD_eq_getElem _ _
          (by rw [List.length_map, List.length_range, hlen_i]; exact j.isLt)]
        simp only [List.getElem_map, List.getElem_range, hpRow_j]
    let prFin : Fin r := ⟨pr, hpr_lt⟩
    let fvec : Fin r → ℚ := fun i => ratMatOfList r c st.1 i ⟨k, hk⟩
    let E_step := elimElemMatrix prFin piv fvec
    have hE_step_det : E_step.det = piv⁻¹ := elimElemMatrix_det prFin piv fvec
    have hE_step_unit : IsUnit E_step.det :=
      isUnit_iff_ne_zero.mpr (by rw [hE_step_det]; exact inv_ne_zero hpiv)
    let E_step_u : (Matrix (Fin r) (Fin r) ℚ)ˣ :=
      (Matrix.isUnit_iff_isUnit_det E_step).mpr hE_step_unit |>.unit
    have hE_step_val : (E_step_u : Matrix (Fin r) (Fin r) ℚ) = E_step :=
      IsUnit.unit_spec ((Matrix.isUnit_iff_isUnit_det E_step).mpr hE_step_unit)
    have hmat'_eq : ratMatOfList r c mat' = E_step * ratMatOfList r c st.1 := by
      ext i j
      rw [hmat'_apply i j, elimElemMatrix_mul_apply]
      by_cases hi : i = prFin
      · subst hi; simp [prFin]
      · have hval : i.val ≠ pr := fun h => hi (Fin.ext h)
        simp [hi, hval, fvec, prFin]
    obtain ⟨E, hEM, hE_out, hE_piv, hE_det⟩ := hinv.left_mult
    have hk_not_col : k ∉ st.2.1.map Prod.snd := by
      intro hm
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
      have := (hinv.pivots_lt p hp).2; omega
    refine
      { k_le_c := hk
        row_count := hmat'_len
        col_count := hmat'_col
        pivots_lt := fun p hp => by
          rw [List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact ⟨(hinv.pivots_lt p hp).1, Nat.lt_succ_of_lt (hinv.pivots_lt p hp).2⟩
          · exact ⟨hpr_lt, Nat.lt_succ_self k⟩
        pivots_rows_nd := by
          rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hinv.pivots_rows_nd, List.nodup_singleton _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]; intro h; subst h; exact hpr_not_mem ha
        pivots_cols_nd := by
          rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hinv.pivots_cols_nd, List.nodup_singleton _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]; intro h; subst h; exact hk_not_col ha
        pivots_cols_sorted := by
          rw [List.map_append, List.map_singleton, List.pairwise_append]
          refine ⟨hinv.pivots_cols_sorted, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
          exact (hinv.pivots_lt p hp).2
        left_mult := ⟨E_step_u * E, ?_, ?_, ?_, ?_⟩
        pivot_unit := ?_
        nonpivot_zero := ?_
        det_zero_of_skip := ?_ }
    · rw [Units.val_mul, hE_step_val, Matrix.mul_assoc, ← hEM]; exact hmat'_eq
    · intro i hi j hj
      rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, not_or] at hi hj
      rw [Units.val_mul, hE_step_val, Matrix.mul_apply]
      have hipr : i ≠ prFin := fun h => hi.2 (congrArg Fin.val h)
      simp only [E_step, elimElemMatrix, hipr, ↓reduceIte, sub_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul,
        Finset.sum_ite_eq']
      rw [hE_out i hi.1 j hj.1, hE_out prFin hpr_not_mem j hj.1]
      have hjpr : prFin ≠ j := fun h => hj.2 (congrArg Fin.val h.symm)
      simp [hjpr]
    · intro i hi j hj
      rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hi
      rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, not_or] at hj
      rw [Units.val_mul, hE_step_val, Matrix.mul_apply]
      have hjpr : prFin ≠ j := fun h => hj.2 (congrArg Fin.val h.symm)
      rcases hi with hi_old | hi_new
      · have hipr : i ≠ prFin := fun h => hpr_not_mem (by simpa [h, prFin] using hi_old)
        simp only [E_step, elimElemMatrix, hipr, ↓reduceIte, sub_mul, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul,
          Finset.sum_ite_eq']
        rw [hE_piv i hi_old j hj.1, hE_out prFin hpr_not_mem j hj.1]
        simp [hjpr]
      · have hipr : i = prFin := Fin.ext hi_new
        subst hipr
        simp only [E_step, elimElemMatrix, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ]
        rw [hE_out prFin hpr_not_mem j hj.1]
        simp [hjpr]
    · intro hlen
      rw [List.length_append, List.length_singleton] at hlen
      have hlen_old : st.2.1.length = k := by omega
      rw [Units.val_mul, hE_step_val, Matrix.det_mul, hE_step_det]
      have hprev := hE_det hlen_old
      calc piv⁻¹ * (E : Matrix (Fin r) (Fin r) ℚ).det * (st.2.2 * piv)
          = (piv⁻¹ * piv) * ((E : Matrix (Fin r) (Fin r) ℚ).det * st.2.2) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hpiv, hprev, mul_one]
    · intro p hp i
      rw [List.mem_append, List.mem_singleton] at hp
      rw [hmat'_apply]
      rcases hp with hp_old | rfl
      · have hpr_zero : ratMatOfList r c st.1 ⟨pr, hpr_lt⟩ ⟨p.2, by
            have := (hinv.pivots_lt p hp_old).2; omega⟩ = 0 := by
          rw [hinv.pivot_unit p hp_old ⟨pr, hpr_lt⟩]
          have : pr ≠ p.1 := fun h => hpr_not_mem (List.mem_map.mpr ⟨p, hp_old, h.symm⟩)
          simp [this]
        rw [hpr_zero, zero_div, mul_zero, sub_zero]
        by_cases hipr : i.val = pr
        · simp only [hipr, ↓reduceIte]
          have : pr ≠ p.1 := fun h => hpr_not_mem (List.mem_map.mpr ⟨p, hp_old, h.symm⟩)
          simp [this]
        · simp only [hipr, ↓reduceIte]
          exact hinv.pivot_unit p hp_old i
      · dsimp only
        have hself : ratMatOfList r c st.1 ⟨pr, hpr_lt⟩ ⟨k, hk⟩ = piv := rfl
        rw [hself, div_self hpiv]
        by_cases hipr : i.val = pr
        · simp [hipr]
        · simp [hipr]
    · intro col hcol hnot i hi
      rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton,
        not_or] at hnot hi
      have hcol_lt : col.val < k := by omega
      rw [hmat'_apply]
      have h1 : ratMatOfList r c st.1 ⟨pr, hpr_lt⟩ col = 0 :=
        hinv.nonpivot_zero col hcol_lt hnot.1 ⟨pr, hpr_lt⟩ hpr_not_mem
      have h2 : ratMatOfList r c st.1 i col = 0 :=
        hinv.nonpivot_zero col hcol_lt hnot.1 i hi.1
      rw [h1, h2]; simp [hi.2]
    · intro hlt
      dsimp only at hlt ⊢
      rw [List.length_append, List.length_singleton] at hlt
      rw [hinv.det_zero_of_skip (by omega), zero_mul]

/-- Unclamped `ratRREF` preserves `RREFInv` at every prefix `k ≤ numCols`. -/
theorem rrefInv_foldl {r c : ℕ} {M : List (List ℚ)} (hr : M.length = r)
    (hc : ∀ row ∈ M, row.length = c) {k : ℕ} (hk : k ≤ c) :
    RREFInv (ratMatOfList r c M) k ((List.range k).foldl ratRREFColStep (M, [], 1)) := by
  induction k with
  | zero => exact rrefInv_init hr hc
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact rrefInv_step (by omega) (ih (by omega))

/-- Schur-complement / Cramer bit-length bound for EVERY intermediate state of `ratRREF`:
if `M₀` has entries of the form `(A i j : ℚ) / (D₀ : ℚ)` where `A` is an integer matrix with
`|(A i j)| ≤ B` and `D₀ ≥ 1`, then every entry of `st.1` (and `st.2.2`) at step `k` has reduced
numerator and denominator at most `(min r c)! * (D₀ * B) ^ (min r c)`. -/
theorem rrefInv_entry_bound {r c : ℕ} {M₀ : Matrix (Fin r) (Fin c) ℚ} {k : ℕ}
    {st : RatRREFState} (hk : k ≤ c) (hinv : RREFInv M₀ k st)
    {D₀ B : ℕ} (hD₀ : 1 ≤ D₀) (hB : 1 ≤ B)
    (hM₀ : ∀ i j, ∃ z : ℤ, z.natAbs ≤ B ∧ (D₀ : ℚ) * M₀ i j = (z : ℚ)) :
    let m := min r c
    let bound := m.factorial * (D₀ * B) ^ m
    (∀ row ∈ st.1, ∀ q ∈ row, q.num.natAbs ≤ bound ∧ q.den ≤ bound) ∧
    (st.2.2.num.natAbs ≤ bound ∧ st.2.2.den ≤ bound) := by
  classical
  set m := min r c
  set bound := m.factorial * (D₀ * B) ^ m
  obtain ⟨E, hEM, hE_out, hE_piv, hE_det⟩ := hinv.left_mult
  -- Extract the integer matrix `A_Z : Matrix (Fin r) (Fin c) ℤ` with `(D₀ : ℚ) • M₀ = A_Z`.
  choose A_Z hAZ_le hAZ_eq using hM₀
  set s := st.2.1.length
  have hs_le_r : s ≤ r := by
    have hsub : ∀ x ∈ st.2.1.map Prod.fst, x ∈ List.range r := fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (hinv.pivots_lt p hp).1
    have hcard : (st.2.1.map Prod.fst).toFinset.card ≤ (List.range r).toFinset.card :=
      Finset.card_le_card fun x hx =>
        List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
    rw [List.toFinset_card_of_nodup hinv.pivots_rows_nd, List.length_map,
      List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hcard
    exact hcard
  have hs_le_c : s ≤ c := by
    have hsub : ∀ x ∈ st.2.1.map Prod.snd, x ∈ List.range c := fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (lt_of_lt_of_le (hinv.pivots_lt p hp).2 hk)
    have hcard : (st.2.1.map Prod.snd).toFinset.card ≤ (List.range c).toFinset.card :=
      Finset.card_le_card fun x hx =>
        List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
    rw [List.toFinset_card_of_nodup hinv.pivots_cols_nd, List.length_map,
      List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hcard
    exact hcard
  have hs_le_m : s ≤ m := le_min hs_le_r hs_le_c
  -- Pivot row and column maps `π : Fin s → Fin r`, `σ : Fin s → Fin c`.
  let π : Fin s → Fin r := fun a => ⟨(st.2.1[a.val]).1, (hinv.pivots_lt _ (List.getElem_mem _)).1⟩
  let σ : Fin s → Fin c := fun a =>
    ⟨(st.2.1[a.val]).2, lt_of_lt_of_le (hinv.pivots_lt _ (List.getElem_mem _)).2 hk⟩
  have hπ_inj : Function.Injective π := by
    intro a₁ a₂ heq
    have h := (List.nodup_iff_injective_getElem.mp hinv.pivots_rows_nd)
      (a₁ := ⟨a₁.val, by rw [List.length_map]; exact a₁.isLt⟩)
      (a₂ := ⟨a₂.val, by rw [List.length_map]; exact a₂.isLt⟩)
      (by simpa [π] using congrArg Fin.val heq)
    exact Fin.ext (by simpa [Fin.ext_iff] using h)
  -- The `s × s` pivot submatrix `P_M` of `M₀` and its integer scaled version `P_Z = D₀ • P_M`.
  let P_M : Matrix (Fin s) (Fin s) ℚ := fun a b => M₀ (π a) (σ b)
  let P_Z : Matrix (Fin s) (Fin s) ℤ := fun a b => A_Z (π a) (σ b)
  let E_P : Matrix (Fin s) (Fin s) ℚ := fun a b => (E : Matrix (Fin r) (Fin r) ℚ) (π a) (π b)
  -- Show `E_P * P_M = 1`!
  have hEP_mul : E_P * P_M = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcur := congrFun (congrFun hEM (π a)) (σ b)
    rw [Matrix.mul_apply] at hcur
    have hcur_val : ratMatOfList r c st.1 (π a) (σ b) = if a = b then 1 else 0 := by
      have hu := hinv.pivot_unit st.2.1[b.val] (List.getElem_mem _) (π a)
      convert hu using 1
      by_cases hab : a = b
      · subst hab; simp [π]
      · have hne : (π a).val ≠ (st.2.1[b.val]).1 := fun h => hab (hπ_inj (Fin.ext h))
        simp [hab, hne]
    rw [hcur_val] at hcur
    have hsum_on_P : ∀ (g : Fin r → ℚ),
        (∀ l : Fin r, l.val ∉ st.2.1.map Prod.fst → g l = 0) →
        ∑ l : Fin r, g l = ∑ a : Fin s, g (π a) := by
      intro g hg
      rw [← Finset.sum_image (f := g) (g := π) (s := Finset.univ) (fun _ _ _ _ h => hπ_inj h)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => hg l fun hm => hl ?_
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
      exact Finset.mem_image.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, Fin.ext hpeq⟩
    have hsum_eq : ∑ l : Fin r, (E : Matrix (Fin r) (Fin r) ℚ) (π a) l * M₀ l (σ b) =
        ∑ l : Fin s, E_P a l * P_M l b :=
      hsum_on_P (fun l => (E : Matrix (Fin r) (Fin r) ℚ) (π a) l * M₀ l (σ b)) fun l hl => by
        rw [hE_piv (π a) (List.mem_map.mpr ⟨st.2.1[a.val], List.getElem_mem _, rfl⟩) l hl, zero_mul]
    rw [← hsum_eq, ← hcur]
  have hPM_det_ne : P_M.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hEP_mul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact one_ne_zero this.symm
  have hPZ_eq : P_Z.map (Int.castRingHom ℚ) = (D₀ : ℚ) • P_M := by
    ext a b
    exact (hAZ_eq (π a) (σ b)).symm
  have hPZ_det_eq : (P_Z.det : ℚ) = (D₀ : ℚ) ^ s * P_M.det := by
    have h := congrArg Matrix.det hPZ_eq
    change ((Int.castRingHom ℚ).mapMatrix P_Z).det = ((D₀ : ℚ) • P_M).det at h
    rw [← RingHom.map_det (Int.castRingHom ℚ) P_Z, Matrix.det_smul, Fintype.card_fin] at h
    simpa using h
  have hPZ_det_ne : P_Z.det ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hPZ_det_eq
    exact hPM_det_ne ((mul_eq_zero.mp hPZ_det_eq.symm).resolve_left
      (pow_ne_zero s (Nat.cast_ne_zero.mpr (by omega))))
  have hPZ_det_le : P_Z.det.natAbs ≤ s.factorial * B ^ s :=
    natAbs_det_le_factorial_mul_pow P_Z fun a b => hAZ_le (π a) (σ b)
  have hfac_mono : ∀ t ≤ m, t.factorial * (D₀ * B) ^ t ≤ bound := fun t ht => by
    have hDB1 : 1 ≤ D₀ * B := Nat.mul_le_mul hD₀ hB
    exact Nat.mul_le_mul (Nat.factorial_le ht) (Nat.pow_le_pow_right hDB1 ht)
  have hD0_le_DB : ∀ t, B ^ t ≤ (D₀ * B) ^ t := fun t =>
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_left B (by omega)) t
  have hsum_on_P : ∀ (g : Fin r → ℚ),
      (∀ l : Fin r, l.val ∉ st.2.1.map Prod.fst → g l = 0) →
      ∑ l : Fin r, g l = ∑ a : Fin s, g (π a) := by
    intro g hg
    rw [← Finset.sum_image (f := g) (g := π) (s := Finset.univ) (fun _ _ _ _ h => hπ_inj h)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => hg l fun hm => hl ?_
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
    exact Finset.mem_image.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, Fin.ext hpeq⟩
  have h_entry : ∀ (i : Fin r) (j : Fin c),
      let q := ratMatOfList r c st.1 i j
      q.num.natAbs ≤ bound ∧ q.den ≤ bound := by
    intro i j
    set q := ratMatOfList r c st.1 i j
    by_cases hi : i.val ∈ st.2.1.map Prod.fst
    · -- Case 1: `i = π a` is a pivot row. Then `P_M * (col j of cur|_P) = col j of M₀|_P`, so
      -- `det(P_Z) * q = (adj(P_Z) *ᵥ col_Z j) a = det(P_Z.updateCol a (col_Z j))`!
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hi
      obtain ⟨a_val, ha_lt, rfl⟩ := List.mem_iff_getElem.mp hp
      let a : Fin s := ⟨a_val, ha_lt⟩
      have hi_eq : i = π a := Fin.ext hpeq.symm
      subst hi_eq
      have hcur_col : ∀ b : Fin s, ratMatOfList r c st.1 (π b) j =
          ∑ l : Fin s, E_P b l * M₀ (π l) j := by
        intro b
        have h := congrFun (congrFun hEM (π b)) j
        rw [h, Matrix.mul_apply]
        exact hsum_on_P (fun l => (E : Matrix (Fin r) (Fin r) ℚ) (π b) l * M₀ l j) fun l hl => by
          rw [hE_piv (π b) (List.mem_map.mpr ⟨st.2.1[b.val], List.getElem_mem _, rfl⟩) l hl,
            zero_mul]
      -- By `E_P * P_M = 1`, `P_M.adjugate = P_M.det • E_P`!
      have hEP_adj : P_M.det • E_P = P_M.adjugate := by
        calc P_M.det • E_P = E_P * (P_M.det • (1 : Matrix (Fin s) (Fin s) ℚ)) := by
              rw [Matrix.mul_smul, Matrix.mul_one]
          _ = E_P * (P_M * P_M.adjugate) := by rw [Matrix.mul_adjugate]
          _ = (E_P * P_M) * P_M.adjugate := (Matrix.mul_assoc _ _ _).symm
          _ = P_M.adjugate := by rw [hEP_mul, Matrix.one_mul]
      let col_Z : Fin s → ℤ := fun l => A_Z (π l) j
      let numZ : ℤ := (P_Z.updateCol a col_Z).det
      have hnumZ_eq : (P_Z.det : ℚ) * q = (numZ : ℚ) := by
        have h1 : (P_M.det : ℚ) * q = Matrix.cramer P_M (fun l => M₀ (π l) j) a := by
          rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
          dsimp only [q]
          rw [hcur_col a, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          have := congrFun (congrFun hEP_adj a) l
          simp only [Matrix.smul_apply, smul_eq_mul] at this
          rw [← mul_assoc, this]
        have h2 : (P_Z.det : ℚ) * q = (D₀ : ℚ) ^ s * (P_M.det * q) := by
          rw [hPZ_det_eq]; ring
        rw [h2, h1, Matrix.cramer_apply]
        have hmat_eq : (P_Z.updateCol a col_Z).map (Int.castRingHom ℚ) =
            (D₀ : ℚ) • (P_M.updateCol a (fun l => M₀ (π l) j)) := by
          ext x y
          simp only [Matrix.map_apply, eq_intCast, Matrix.smul_apply, smul_eq_mul]
          by_cases hya : y = a
          · subst hya
            simp only [Matrix.updateCol_self, col_Z]
            exact (hAZ_eq (π x) j).symm
          · simp only [Matrix.updateCol_ne hya]
            exact (hAZ_eq (π x) (σ y)).symm
        have hdet_eq := congrArg Matrix.det hmat_eq
        change ((Int.castRingHom ℚ).mapMatrix (P_Z.updateCol a col_Z)).det =
          ((D₀ : ℚ) • (P_M.updateCol a (fun l => M₀ (π l) j))).det at hdet_eq
        rw [← RingHom.map_det (Int.castRingHom ℚ), Matrix.det_smul, Fintype.card_fin] at hdet_eq
        simpa [numZ] using hdet_eq.symm
      have hnumZ_le : numZ.natAbs ≤ s.factorial * B ^ s :=
        natAbs_det_le_factorial_mul_pow _ fun x y => by
          by_cases hya : y = a
          · subst hya; simpa [col_Z] using hAZ_le (π x) j
          · simp only [Matrix.updateCol_ne hya]; exact hAZ_le (π x) (σ y)
      obtain ⟨hn, hd⟩ := rat_num_den_le_of_mul_eq hPZ_det_ne hnumZ_eq
      exact ⟨le_trans hn (le_trans hnumZ_le
            (le_trans (Nat.mul_le_mul_left _ (hD0_le_DB s)) (hfac_mono s hs_le_m))),
        le_trans hd (le_trans hPZ_det_le
            (le_trans (Nat.mul_le_mul_left _ (hD0_le_DB s)) (hfac_mono s hs_le_m)))⟩
    · -- Case 2: `i ∉ P`. Then `s < r`! If `j ∈ Q`, then `q = 0`; otherwise `s < c`, so `s + 1 ≤ m`,
      -- and by `Matrix.det_fromBlocks₁₁`, `det(P_Z) * q = det(M_{P ∪ {i}, Q ∪ {j}}) / D₀`!
      by_cases hj : j.val ∈ st.2.1.map Prod.snd
      · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hj
        have hq0 : q = 0 := by
          have hu := hinv.pivot_unit p hp i
          have hne : i.val ≠ p.1 := fun h => hi (List.mem_map.mpr ⟨p, hp, h.symm⟩)
          have hj_eq : (⟨p.2, by have := (hinv.pivots_lt p hp).2; omega⟩ : Fin c) = j :=
            Fin.ext hpeq
          rw [hj_eq] at hu
          simp [q, hne, hu]
        rw [hq0]
        simp only [Rat.num_ofNat, Int.natAbs_zero, zero_le, Rat.den_ofNat, true_and]
        exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.mul_pos hD₀ hB) _)
      · -- `i ∉ P` and `j ∉ Q`, so `s + 1 ≤ r` and `s + 1 ≤ c`, hence `s + 1 ≤ m`!
        have hs1_le_r : s + 1 ≤ r := by
          have hsub : ∀ x ∈ (i.val :: st.2.1.map Prod.fst), x ∈ List.range r := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_range.mpr i.isLt
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx'
              exact List.mem_range.mpr (hinv.pivots_lt p hp).1
          have hnd : (i.val :: st.2.1.map Prod.fst).Nodup :=
            List.nodup_cons.mpr ⟨hi, hinv.pivots_rows_nd⟩
          have hcard := Finset.card_le_card (s := (i.val :: st.2.1.map Prod.fst).toFinset)
            (t := (List.range r).toFinset) fun x hx =>
              List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
          rw [List.toFinset_card_of_nodup hnd, List.length_cons, List.length_map,
            List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hcard
          exact hcard
        have hs1_le_c : s + 1 ≤ c := by
          have hsub : ∀ x ∈ (j.val :: st.2.1.map Prod.snd), x ∈ List.range c := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_range.mpr j.isLt
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx'
              exact List.mem_range.mpr (lt_of_lt_of_le (hinv.pivots_lt p hp).2 hk)
          have hnd : (j.val :: st.2.1.map Prod.snd).Nodup :=
            List.nodup_cons.mpr ⟨hj, hinv.pivots_cols_nd⟩
          have hcard := Finset.card_le_card (s := (j.val :: st.2.1.map Prod.snd).toFinset)
            (t := (List.range c).toFinset) fun x hx =>
              List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
          rw [List.toFinset_card_of_nodup hnd, List.length_cons, List.length_map,
            List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hcard
          exact hcard
        have hs1_le_m : s + 1 ≤ m := le_min hs1_le_r hs1_le_c
        -- Express row `i` of `E`: `E i l = 0` for `l ∉ P, l ≠ i`, and `E i i = 1`!
        let e_row : Fin s → ℚ := fun a => (E : Matrix (Fin r) (Fin r) ℚ) i (π a)
        have hrow_i : ∀ col : Fin c,
            ratMatOfList r c st.1 i col = M₀ i col + ∑ a : Fin s, e_row a * M₀ (π a) col := by
          intro col
          have h := congrFun (congrFun hEM i) col
          rw [h, Matrix.mul_apply]
          have hsplit : ∑ l : Fin r, (E : Matrix (Fin r) (Fin r) ℚ) i l * M₀ l col =
              (E : Matrix (Fin r) (Fin r) ℚ) i i * M₀ i col +
              ∑ l ∈ Finset.univ.erase i, (E : Matrix (Fin r) (Fin r) ℚ) i l * M₀ l col :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
          rw [hsplit, hE_out i hi i hi]
          simp only [↓reduceIte, one_mul]
          congr 1
          have hsum_er : ∑ l ∈ Finset.univ.erase i, (E : Matrix (Fin r) (Fin r) ℚ) i l * M₀ l col =
              ∑ l : Fin r, if l = i then 0 else (E : Matrix (Fin r) (Fin r) ℚ) i l * M₀ l col := by
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext l; simp [Finset.mem_erase]
          rw [hsum_er]
          rw [hsum_on_P
            (fun l => if l = i then 0 else (E : Matrix (Fin r) (Fin r) ℚ) i l * M₀ l col)
            (fun l hlm => by
              by_cases hli : l = i
              · simp [hli]
              · have hne : i ≠ l := Ne.symm hli
                simp [hli, hE_out i hi l hlm, hne])]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hne : π a ≠ i := fun h =>
            hi (h ▸ List.mem_map.mpr ⟨st.2.1[a.val], List.getElem_mem _, rfl⟩)
          simp [hne, e_row]
        -- For every `b : Fin s`, row `i` vanishes at `σ b`, so `M₀ i (σ b) + e_row * P_M = 0`.
        have he_rel : ∀ b : Fin s, ∑ a : Fin s, e_row a * P_M a b = -M₀ i (σ b) := by
          intro b
          have h0 : ratMatOfList r c st.1 i (σ b) = 0 := by
            have hu := hinv.pivot_unit st.2.1[b.val] (List.getElem_mem _) i
            have hne : i.val ≠ (st.2.1[b.val]).1 := fun h =>
              hi (List.mem_map.mpr ⟨st.2.1[b.val], List.getElem_mem _, h.symm⟩)
            simpa [σ, hne] using hu
          have hr := hrow_i (σ b)
          rw [h0] at hr
          linarith
        -- Apply `Matrix.det_fromBlocks₁₁` to the `(s + 1) × (s + 1)` block matrix!
        let B_blk : Matrix (Fin s) (Fin 1) ℚ := Matrix.of fun a _ => M₀ (π a) j
        let C_blk : Matrix (Fin 1) (Fin s) ℚ := Matrix.of fun _ b => M₀ i (σ b)
        let D_blk : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => M₀ i j
        let _ : Invertible P_M.det := invertibleOfNonzero hPM_det_ne
        let _ : Invertible P_M := Matrix.invertibleOfDetInvertible P_M
        have hinv_eq : ⅟P_M = E_P := by
          calc ⅟P_M = 1 * ⅟P_M := (Matrix.one_mul _).symm
            _ = (E_P * P_M) * ⅟P_M := by rw [hEP_mul]
            _ = E_P * (P_M * ⅟P_M) := Matrix.mul_assoc _ _ _
            _ = E_P := by rw [mul_invOf_self, Matrix.mul_one]
        have hschur := Matrix.det_fromBlocks₁₁ P_M B_blk C_blk D_blk
        have hschur_val : (D_blk - C_blk * ⅟P_M * B_blk) 0 0 = q := by
          rw [hinv_eq]
          change M₀ i j - ∑ a : Fin s, (∑ b : Fin s, M₀ i (σ b) * E_P b a) * M₀ (π a) j = q
          have hce : ∀ a : Fin s, (∑ b : Fin s, M₀ i (σ b) * E_P b a) = -e_row a := by
            intro a
            have hright : P_M * E_P = 1 := by rw [← hinv_eq]; exact mul_invOf_self P_M
            calc ∑ b : Fin s, M₀ i (σ b) * E_P b a
                = ∑ b : Fin s, (-(∑ l : Fin s, e_row l * P_M l b)) * E_P b a := by
                  refine Finset.sum_congr rfl fun b _ => ?_; rw [he_rel b, neg_neg]
              _ = -∑ l : Fin s, e_row l * (∑ b : Fin s, P_M l b * E_P b a) := by
                  simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  congr 1
                  refine Finset.sum_congr rfl fun l _ =>
                    Finset.sum_congr rfl fun b _ => by ring
              _ = -∑ l : Fin s, e_row l * (if l = a then 1 else 0) := by
                  congr 1; refine Finset.sum_congr rfl fun l _ => ?_
                  have := congrFun (congrFun hright l) a
                  rw [Matrix.mul_apply, Matrix.one_apply] at this
                  rw [this]
              _ = -e_row a := by simp
          calc M₀ i j - ∑ a : Fin s, (∑ b : Fin s, M₀ i (σ b) * E_P b a) * M₀ (π a) j
              = M₀ i j - ∑ a : Fin s, (-e_row a) * M₀ (π a) j := by
                congr 1; refine Finset.sum_congr rfl fun a _ => by rw [hce a]
            _ = M₀ i j + ∑ a : Fin s, e_row a * M₀ (π a) j := by
                simp [neg_mul, sub_neg_eq_add]
            _ = q := (hrow_i j).symm
        have hdet1 : (D_blk - C_blk * ⅟P_M * B_blk).det = q := by
          rw [Matrix.det_unique, ← hschur_val]; rfl
        rw [hdet1] at hschur
        let eSum : Fin (s + 1) ≃ Fin s ⊕ Fin 1 := (finSumFinEquiv (m := s) (n := 1)).symm
        let B_Z : Matrix (Fin s) (Fin 1) ℤ := Matrix.of fun a _ => A_Z (π a) j
        let C_Z : Matrix (Fin 1) (Fin s) ℤ := Matrix.of fun _ b => A_Z i (σ b)
        let D_Z : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => A_Z i j
        let K_Z : Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ :=
          Matrix.submatrix (Matrix.fromBlocks P_Z B_Z C_Z D_Z) eSum eSum
        have hKZ_map : K_Z.map (Int.castRingHom ℚ) =
            (D₀ : ℚ) • Matrix.submatrix (Matrix.fromBlocks P_M B_blk C_blk D_blk) eSum eSum := by
          ext x y
          simp only [Matrix.map_apply, eq_intCast, Matrix.smul_apply, smul_eq_mul,
            Matrix.submatrix_apply, K_Z]
          cases hx : eSum x <;> cases hy : eSum y
          · simp only [P_Z, P_M]; exact (hAZ_eq (π _) (σ _)).symm
          · simp only [Matrix.fromBlocks_apply₁₂, B_Z, B_blk, Matrix.of_apply]
            exact (hAZ_eq (π _) j).symm
          · simp only [Matrix.fromBlocks_apply₂₁, C_Z, C_blk, Matrix.of_apply]
            exact (hAZ_eq i (σ _)).symm
          · simp only [Matrix.fromBlocks_apply₂₂, D_Z, D_blk, Matrix.of_apply]
            exact (hAZ_eq i j).symm
        have hKZ_det_eq : ((D₀ : ℤ) * P_Z.det : ℚ) * q = (K_Z.det : ℚ) := by
          have hd := congrArg Matrix.det hKZ_map
          change ((Int.castRingHom ℚ).mapMatrix K_Z).det = _ at hd
          rw [← RingHom.map_det (Int.castRingHom ℚ) K_Z, Matrix.det_smul, Fintype.card_fin] at hd
          rw [Matrix.det_submatrix_equiv_self eSum (Matrix.fromBlocks P_M B_blk C_blk D_blk),
            hschur] at hd
          simp only [eq_intCast] at hd
          have hpow : (D₀ : ℚ) ^ (s + 1) = (D₀ : ℚ) * (D₀ : ℚ) ^ s := by
            rw [pow_succ, mul_comm]
          rw [hpow] at hd
          rw [Int.cast_natCast, hPZ_det_eq]
          linarith
        have hKZ_le : K_Z.det.natAbs ≤ (s + 1).factorial * B ^ (s + 1) :=
          natAbs_det_le_factorial_mul_pow K_Z fun x y => by
            simp only [Matrix.submatrix_apply, K_Z]
            cases hx : eSum x <;> cases hy : eSum y
            · simp only [P_Z]; exact hAZ_le (π _) (σ _)
            · simp only [Matrix.fromBlocks_apply₁₂, B_Z, Matrix.of_apply]; exact hAZ_le (π _) j
            · simp only [Matrix.fromBlocks_apply₂₁, C_Z, Matrix.of_apply]; exact hAZ_le i (σ _)
            · simp only [Matrix.fromBlocks_apply₂₂, D_Z, Matrix.of_apply]; exact hAZ_le i j
        have hden_ne : (D₀ : ℤ) * P_Z.det ≠ 0 :=
          mul_ne_zero (Int.natCast_ne_zero.mpr (by omega)) hPZ_det_ne
        have hden_le : ((D₀ : ℤ) * P_Z.det).natAbs ≤ bound := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          calc D₀ * P_Z.det.natAbs
              ≤ D₀ * (s.factorial * B ^ s) := Nat.mul_le_mul_left D₀ hPZ_det_le
            _ ≤ (s + 1).factorial * (D₀ * B ^ s) := by
                have hfs : s.factorial ≤ (s + 1).factorial := Nat.factorial_le (Nat.le_succ s)
                calc D₀ * (s.factorial * B ^ s) = s.factorial * (D₀ * B ^ s) := by ring
                  _ ≤ (s + 1).factorial * (D₀ * B ^ s) := Nat.mul_le_mul_right _ hfs
            _ ≤ (s + 1).factorial * (D₀ * B) ^ (s + 1) := by
                refine Nat.mul_le_mul_left _ ?_
                calc D₀ * B ^ s ≤ D₀ * (D₀ * B) ^ s := Nat.mul_le_mul_left D₀ (hD0_le_DB s)
                  _ ≤ (D₀ * B) * (D₀ * B) ^ s :=
                      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right D₀ (by omega))
                  _ = (D₀ * B) ^ (s + 1) := by rw [pow_succ, mul_comm]
            _ ≤ bound := hfac_mono (s + 1) hs1_le_m
        obtain ⟨hn, hd⟩ := rat_num_den_le_of_mul_eq hden_ne
          (by simpa only [Int.cast_mul, Int.cast_natCast] using hKZ_det_eq)
        exact ⟨le_trans hn (le_trans hKZ_le
            (le_trans (Nat.mul_le_mul_left _ (hD0_le_DB (s + 1))) (hfac_mono (s + 1) hs1_le_m))),
          le_trans hd hden_le⟩
  refine ⟨fun row hrow q hq => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hi' : i < r := hinv.row_count ▸ hi
    have hj' : j < c := (hinv.col_count _ (List.getElem_mem hi)) ▸ hj
    have hq_eq : (st.1[i])[j] = ratMatOfList r c st.1 ⟨i, hi'⟩ ⟨j, hj'⟩ := by
      dsimp only [ratMatOfList]
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    rw [hq_eq]; exact h_entry ⟨i, hi'⟩ ⟨j, hj'⟩
  · -- Bound `st.2.2`: either `st.2.2 = 0`, or `s = k` and `st.2.2 = det(P_M) = det(P_Z) / D₀^s`!
    by_cases hskip : s < k
    · rw [hinv.det_zero_of_skip hskip]
      simp only [Rat.num_ofNat, Int.natAbs_zero, zero_le, Rat.den_ofNat, true_and]
      exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.mul_pos hD₀ hB) _)
    · have hsk : s = k := by
        have hsub : ∀ x ∈ st.2.1.map Prod.snd, x ∈ List.range k := fun x hx => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          exact List.mem_range.mpr (hinv.pivots_lt p hp).2
        have hcard := Finset.card_le_card (s := (st.2.1.map Prod.snd).toFinset)
          (t := (List.range k).toFinset) fun x hx =>
            List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
        rw [List.toFinset_card_of_nodup hinv.pivots_cols_nd, List.length_map,
          List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hcard
        omega
      -- By `hE_det`, `E.det * st.2.2 = 1`; and `E.det = E_P.det` because outside `P`, `E` is
      -- block-triangular with `1` on the non-pivot block!
      have hE_det_eq : (E : Matrix (Fin r) (Fin r) ℚ).det = E_P.det := by
        let nonP := { i : Fin r // i.val ∉ st.2.1.map Prod.fst }
        have hcard_nonP : Fintype.card (Fin s ⊕ nonP) = Fintype.card (Fin r) := by
          rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
          have hP_eq : (Finset.univ.filter fun i : Fin r => i.val ∈ st.2.1.map Prod.fst) =
              Finset.univ.image π := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hi
              obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hi
              obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
              exact ⟨⟨idx, hidx⟩, Fin.ext hpeq⟩
            · rintro ⟨a, rfl⟩
              exact List.mem_map.mpr ⟨st.2.1[a.val], List.getElem_mem _, rfl⟩
          have hP_card : (Finset.univ.filter fun i : Fin r => i.val ∈ st.2.1.map Prod.fst).card =
              (Finset.univ : Finset (Fin s)).card := by
            rw [hP_eq, Finset.card_image_of_injective _ hπ_inj]
          rw [Finset.card_univ, Fintype.card_fin] at hP_card
          have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
            (p := fun i : Fin r => i.val ∈ st.2.1.map Prod.fst)
          rw [Finset.card_univ, Fintype.card_fin, hP_card] at hsum
          rw [Fintype.card_subtype]; omega
        let equivR : Fin s ⊕ nonP ≃ Fin r :=
          Equiv.ofBijective (Sum.elim π Subtype.val) (by
            rw [Fintype.bijective_iff_injective_and_card]
            refine ⟨fun x y h => ?_, hcard_nonP⟩
            cases x with
            | inl a => cases y with
              | inl b => exact congrArg Sum.inl (hπ_inj h)
              | inr b =>
                dsimp only [Sum.elim] at h
                have hmem : b.1.val ∈ st.2.1.map Prod.fst := by
                  rw [← congrArg Fin.val h]
                  exact List.mem_map.mpr ⟨st.2.1[a.val], List.getElem_mem _, rfl⟩
                exact absurd hmem b.2
            | inr a => cases y with
              | inl b =>
                dsimp only [Sum.elim] at h
                have hmem : a.1.val ∈ st.2.1.map Prod.fst := by
                  rw [congrArg Fin.val h]
                  exact List.mem_map.mpr ⟨st.2.1[b.val], List.getElem_mem _, rfl⟩
                exact absurd hmem a.2
              | inr b => exact congrArg Sum.inr (Subtype.ext h))
        let C_E : Matrix nonP (Fin s) ℚ := fun a b => (E : Matrix (Fin r) (Fin r) ℚ) a.1 (π b)
        have hblk : (E : Matrix (Fin r) (Fin r) ℚ).submatrix equivR equivR =
            Matrix.fromBlocks E_P (0 : Matrix (Fin s) nonP ℚ) C_E (1 : Matrix nonP nonP ℚ) := by
          ext x y
          cases x with
          | inl a => cases y with
            | inl b => rfl
            | inr b =>
              change (E : Matrix (Fin r) (Fin r) ℚ) (π a) b.1 = 0
              exact hE_piv (π a) (List.mem_map.mpr ⟨st.2.1[a.val], List.getElem_mem _, rfl⟩) b.1 b.2
          | inr a => cases y with
            | inl b => rfl
            | inr b =>
              change (E : Matrix (Fin r) (Fin r) ℚ) a.1 b.1 = (1 : Matrix nonP nonP ℚ) a b
              rw [hE_out a.1 a.2 b.1 b.2, Matrix.one_apply]
              by_cases hab : a = b
              · subst hab; simp
              · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
                simp [hab, hne]
        rw [← Matrix.det_submatrix_equiv_self equivR, hblk,
          Matrix.det_fromBlocks_zero₁₂ E_P C_E (1 : Matrix nonP nonP ℚ),
          Matrix.det_one, mul_one]
      have hst_eq : st.2.2 = P_M.det := by
        have h1 := hE_det hsk
        have h2 := congrArg Matrix.det hEP_mul
        rw [Matrix.det_mul, Matrix.det_one] at h2
        rw [hE_det_eq] at h1
        have hEP_ne : E_P.det ≠ 0 := left_ne_zero_of_mul_eq_one h2
        exact mul_left_cancel₀ hEP_ne (h1.trans h2.symm)
      have hmul_eq : ((D₀ : ℤ) ^ s : ℚ) * st.2.2 = (P_Z.det : ℚ) := by
        rw [hst_eq, hPZ_det_eq]; norm_cast
      have hden_ne : (D₀ : ℤ) ^ s ≠ 0 := pow_ne_zero s (Int.natCast_ne_zero.mpr (by omega))
      obtain ⟨hn, hd⟩ := rat_num_den_le_of_mul_eq hden_ne (by simpa using hmul_eq)
      have hDs_le : ((D₀ : ℤ) ^ s).natAbs ≤ bound := by
        rw [Int.natAbs_pow, Int.natAbs_natCast]
        calc D₀ ^ s ≤ (D₀ * B) ^ s :=
              Nat.pow_le_pow_left (Nat.le_mul_of_pos_right D₀ (by omega)) s
          _ ≤ s.factorial * (D₀ * B) ^ s := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
          _ ≤ bound := hfac_mono s hs_le_m
      exact ⟨le_trans hn (le_trans hPZ_det_le
            (le_trans (Nat.mul_le_mul_left _ (hD0_le_DB s)) (hfac_mono s hs_le_m))),
        le_trans hd hDs_le⟩

/-- Whenever `maxBits` dominates `((min r c)! * (D₀ * B)^(min r c)).size`, clamped Gauss-Jordan
elimination agrees identically with unclamped `ratRREF`. -/
theorem ratRREFClamped_eq_ratRREF {r c : ℕ} {M : List (List ℚ)} (hr : M.length = r)
    (hc : ∀ row ∈ M, row.length = c) {numCols : ℕ} (hnc : numCols ≤ c)
    {D₀ B maxBits : ℕ} (hD₀ : 1 ≤ D₀) (hB : 1 ≤ B)
    (hM : ∀ i j, ∃ z : ℤ, z.natAbs ≤ B ∧ (D₀ : ℚ) * ratMatOfList r c M i j = (z : ℚ))
    (hbits : ((min r c).factorial * (D₀ * B) ^ (min r c)).size ≤ maxBits) :
    ratRREFClamped maxBits numCols M = ratRREF numCols M := by
  have hok : ∀ k ≤ c,
      let st := (List.range k).foldl ratRREFColStep (M, [], 1)
      matRatSizeOk maxBits st.1 = true ∧ ratSizeOk maxBits st.2.2 = true := by
    intro k hk
    have hinv := rrefInv_foldl hr hc hk
    obtain ⟨h1, h2⟩ := rrefInv_entry_bound hk hinv hD₀ hB hM
    refine ⟨List.all_eq_true.mpr fun row hrow => List.all_eq_true.mpr fun q hq => ?_, ?_⟩
    · obtain ⟨hn, hd⟩ := h1 row hrow q hq
      simp only [ratSizeOk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨le_trans (Nat.size_le_size hn) hbits, le_trans (Nat.size_le_size hd) hbits⟩
    · simp only [ratSizeOk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨le_trans (Nat.size_le_size h2.1) hbits, le_trans (Nat.size_le_size h2.2) hbits⟩
  have hfold : ∀ k ≤ numCols,
      (List.range k).foldl (ratRREFColStepClamped maxBits) (M, [], 1) =
      (List.range k).foldl ratRREFColStep (M, [], 1) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hcur := hok k (by omega)
      have hnxt := hok (k + 1) (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hnxt
      simp only [ratRREFColStepClamped, hcur.1, hcur.2, Bool.and_self, ↓reduceIte,
        hnxt.1, hnxt.2]
  exact hfold numCols le_rfl


end

end Papers.arxiv_2312_01804
