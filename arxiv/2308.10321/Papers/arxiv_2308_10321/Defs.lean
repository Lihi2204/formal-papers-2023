module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Sonnleitner, "Unlocking Your Bike
   the Easy Way", arXiv:2308.10321 (v1), https://arxiv.org/abs/2308.10321, DOI:
   https://doi.org/10.1080/00029890.2024.2346070. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Ring

/-! # Bike Combination Lock Definitions and Optimization Formulation

Core definitions for the discrete combination-lock rotation problem from Mathias Sonnleitner,
*Unlocking Your Bike the Easy Way* (`arXiv:2308.10321v1`, Section 1–2).

## Main declarations

- `Combination`: lock configurations `Fin n → Fin N` (`eq:combination`).
- `Rotation`, `applyRotation`, `applyRotations`, `IsRotationSeq`: single-step adjacent-dial
  rotations by `±1` modulo `N` and sequential compositions.
- `IntervalMove`, `moveSeqCost`, `moveSeqEval`, `IsFeasibleP1`: aggregated interval-move
  formulation `(P1)` (`eq:P1`).
- `diffComb`, `combToInt`, `extZero`, `fwdDiff`, `intPosPart`, `intNegPart`: modular difference
  combination, boundary-zero extension (`f(0) = f(n + 1) = 0`), forward difference `Δf`, and
  positive/negative parts.
- `posJumps`, `negJumps`, `zeroJumps`, `nonnegJumps`, `sortedPosJumps`, `sortedNegJumps`,
  `pairGain`, `IsDisjointPairSet`, `optimalFormula`: jump sets `Δ_+`, `Δ_-`, `Δ_0`, `Δ^+_0`,
  nonincreasing jump orderings, pairwise gain `G(i^+, i^-)`, and the optimal-value formula
  (`eq:formula`, `eq:G-def`, `eq:pairs`).
- `RepresentsInt`, `intCost`, `RealIntervalMove`, `IsFeasibleRealP1`: integer and real
  interval-representation cost `C(f)` (`eq:budget`).

## Source correspondence

- `eq:combination` (`UnlockingYourBikeTheEasyWay.tex:73`): `Combination`, `Rotation`,
  `applyRotation`.
- `eq:P1` (`UnlockingYourBikeTheEasyWay.tex:101`): `IntervalMove`, `moveSeqCost`, `IsFeasibleP1`.
- `thm:main`, `eq:formula` (`UnlockingYourBikeTheEasyWay.tex:130`): `posJumps`, `negJumps`,
  `sortedPosJumps`, `sortedNegJumps`, `optimalFormula`.
- `eq:budget` (`UnlockingYourBikeTheEasyWay.tex:163`): `RepresentsInt`, `intCost`.
- `eq:pairs`, `eq:G-def` (`UnlockingYourBikeTheEasyWay.tex:360-373`): `IsDisjointPairSet`,
  `pairGain`.
- Remark at `UnlockingYourBikeTheEasyWay.tex:423`: `RealIntervalMove`, `IsFeasibleRealP1`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2308_10321

public section

/-- A combination of a lock with `n` dials each showing digits in `{0, …, N - 1}`. -/
abbrev Combination (n N : ℕ) : Type := Fin n → Fin N

/-- A single rotation step turning the contiguous interval of dials `[a, b]` by `dir ∈ {1, -1}`. -/
@[ext]
structure Rotation (n : ℕ) where
  /-- Leftmost rotated dial index. -/
  a : Fin n
  /-- Rightmost rotated dial index. -/
  b : Fin n
  /-- Ordering of interval endpoints `a ≤ b`. -/
  hab : a ≤ b
  /-- Rotation direction (`1` or `-1`). -/
  dir : ℤ
  /-- Direction lies in `{1, -1}`. -/
  dir_mem : dir = 1 ∨ dir = -1

/-- Indicator function `1_{[a, b]}(i)` taking value `1` on `[a, b]` and `0` outside. -/
def intervalInd {n : ℕ} (a b i : Fin n) : ℤ :=
  if a ≤ i ∧ i ≤ b then 1 else 0

theorem intervalInd_def {n : ℕ} (a b i : Fin n) :
    intervalInd a b i = if a ≤ i ∧ i ≤ b then 1 else 0 := by
  dsimp [intervalInd]

@[simp]
theorem intervalInd_of_mem {n : ℕ} {a b i : Fin n} (ha : a ≤ i) (hb : i ≤ b) :
    intervalInd a b i = 1 := by
  rw [intervalInd_def]
  simp [ha, hb]

@[simp]
theorem intervalInd_of_not_mem {n : ℕ} {a b i : Fin n} (h : ¬(a ≤ i ∧ i ≤ b)) :
    intervalInd a b i = 0 := by
  rw [intervalInd_def]
  simp [h]

theorem intervalInd_nonneg {n : ℕ} (a b i : Fin n) : 0 ≤ intervalInd a b i := by
  rw [intervalInd_def]
  split_ifs <;> omega

theorem intervalInd_le_one {n : ℕ} (a b i : Fin n) : intervalInd a b i ≤ 1 := by
  rw [intervalInd_def]
  split_ifs <;> omega

/-- Apply one rotation step `r` to a combination `f`, reducing each dial modulo `N`. -/
def applyRotation {n N : ℕ} [NeZero N] (r : Rotation n) (f : Combination n N) :
    Combination n N := fun i ↦
  ⟨(((f i : ℤ) + r.dir * intervalInd r.a r.b i).emod N).toNat, by
    have hN : (0 : ℤ) < N := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hmod := Int.emod_nonneg ((f i : ℤ) + r.dir * intervalInd r.a r.b i) (ne_of_gt hN)
    have hlt := Int.emod_lt_of_pos ((f i : ℤ) + r.dir * intervalInd r.a r.b i) hN
    exact (Int.toNat_lt hmod).mpr hlt⟩

@[simp]
theorem applyRotation_val {n N : ℕ} [NeZero N] (r : Rotation n) (f : Combination n N) (i : Fin n) :
    ((applyRotation r f i : ℕ) : ℤ) =
      ((f i : ℤ) + r.dir * intervalInd r.a r.b i).emod N := by
  dsimp [applyRotation]
  have hN : (0 : ℤ) < N := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hmod := Int.emod_nonneg ((f i : ℤ) + r.dir * intervalInd r.a r.b i) (ne_of_gt hN)
  exact Int.toNat_of_nonneg hmod

/-- Apply a list of rotations sequentially from left to right. -/
def applyRotations {n N : ℕ} [NeZero N] (rs : List (Rotation n)) (f : Combination n N) :
    Combination n N :=
  rs.foldl (fun acc r ↦ applyRotation r acc) f

theorem applyRotations_def {n N : ℕ} [NeZero N] (rs : List (Rotation n)) (f : Combination n N) :
    applyRotations rs f = rs.foldl (fun acc r ↦ applyRotation r acc) f := by
  dsimp [applyRotations]

@[simp]
theorem applyRotations_nil {n N : ℕ} [NeZero N] (f : Combination n N) :
    applyRotations [] f = f := by
  rw [applyRotations_def, List.foldl_nil]

@[simp]
theorem applyRotations_cons {n N : ℕ} [NeZero N] (r : Rotation n) (rs : List (Rotation n))
    (f : Combination n N) :
    applyRotations (r :: rs) f = applyRotations rs (applyRotation r f) := by
  rw [applyRotations_def, List.foldl_cons, ← applyRotations_def]

theorem applyRotations_val {n N : ℕ} [NeZero N] (rs : List (Rotation n)) (f : Combination n N)
    (i : Fin n) :
    ((applyRotations rs f i : ℕ) : ℤ) =
      ((f i : ℤ) + (rs.map (fun r ↦ r.dir * intervalInd r.a r.b i)).sum).emod N := by
  induction rs generalizing f with
  | nil =>
    simp only [applyRotations_nil, List.map_nil, List.sum_nil, add_zero]
    exact (Int.emod_eq_of_lt (Nat.cast_nonneg _) (Int.ofNat_lt.mpr (f i).isLt)).symm
  | cons r rs ih =>
    simp only [applyRotations_cons, ih, applyRotation_val, List.map_cons, List.sum_cons]
    calc
      (((f i : ℤ) + r.dir * intervalInd r.a r.b i).emod N +
          (rs.map (fun r ↦ r.dir * intervalInd r.a r.b i)).sum).emod N
        = ((((f i : ℤ) + r.dir * intervalInd r.a r.b i).emod N).emod N +
            ((rs.map (fun r ↦ r.dir * intervalInd r.a r.b i)).sum).emod N).emod N :=
          Int.add_emod _ _ _
      _ = (((f i : ℤ) + r.dir * intervalInd r.a r.b i).emod N +
            ((rs.map (fun r ↦ r.dir * intervalInd r.a r.b i)).sum).emod N).emod N := by
          congr 2
          exact Int.emod_emod _ _
      _ = ((f i : ℤ) + r.dir * intervalInd r.a r.b i +
            (rs.map (fun r ↦ r.dir * intervalInd r.a r.b i)).sum).emod N :=
          (Int.add_emod _ _ _).symm
      _ = ((f i : ℤ) + (r.dir * intervalInd r.a r.b i +
            (rs.map (fun r ↦ r.dir * intervalInd r.a r.b i)).sum)).emod N := by
          rw [add_assoc]

/-- Predicate that a rotation sequence `rs` transforms `fLock` into `fUnlock`. -/
def IsRotationSeq {n N : ℕ} [NeZero N] (fUnlock fLock : Combination n N)
    (rs : List (Rotation n)) : Prop :=
  applyRotations rs fLock = fUnlock

@[simp]
theorem isRotationSeq_iff {n N : ℕ} [NeZero N] (fUnlock fLock : Combination n N)
    (rs : List (Rotation n)) :
    IsRotationSeq fUnlock fLock rs ↔ applyRotations rs fLock = fUnlock := by
  dsimp [IsRotationSeq]
  rfl

/-- Aggregated interval move `(I_j, c_j)` rotating `[a, b]` by net integer count `coeff`. -/
@[ext]
structure IntervalMove (n : ℕ) where
  /-- Leftmost dial index in `[a, b]`. -/
  a : Fin n
  /-- Rightmost dial index in `[a, b]`. -/
  b : Fin n
  /-- Endpoint ordering `a ≤ b`. -/
  hab : a ≤ b
  /-- Net signed number of rotations on `[a, b]`. -/
  coeff : ℤ

/-- Total rotation cost `∑_{j=1}^m |c_j|` of an interval-move list `ms`. -/
def moveSeqCost {n : ℕ} (ms : List (IntervalMove n)) : ℕ :=
  (ms.map (fun t ↦ t.coeff.natAbs)).sum

theorem moveSeqCost_def {n : ℕ} (ms : List (IntervalMove n)) :
    moveSeqCost ms = (ms.map (fun t ↦ t.coeff.natAbs)).sum := by
  dsimp [moveSeqCost]

@[simp]
theorem moveSeqCost_nil {n : ℕ} : moveSeqCost ([] : List (IntervalMove n)) = 0 := by
  rw [moveSeqCost_def, List.map_nil, List.sum_nil]

@[simp]
theorem moveSeqCost_cons {n : ℕ} (t : IntervalMove n) (ms : List (IntervalMove n)) :
    moveSeqCost (t :: ms) = t.coeff.natAbs + moveSeqCost ms := by
  rw [moveSeqCost_def, List.map_cons, List.sum_cons, ← moveSeqCost_def]

@[simp]
theorem moveSeqCost_append {n : ℕ} (ms₁ ms₂ : List (IntervalMove n)) :
    moveSeqCost (ms₁ ++ ms₂) = moveSeqCost ms₁ + moveSeqCost ms₂ := by
  simp [moveSeqCost_def]

/-- Pointwise evaluation `∑_{j=1}^m c_j 1_{[a_j, b_j]}(i)` of an interval-move list `ms`. -/
def moveSeqEval {n : ℕ} (ms : List (IntervalMove n)) (i : Fin n) : ℤ :=
  (ms.map (fun t ↦ t.coeff * intervalInd t.a t.b i)).sum

theorem moveSeqEval_def {n : ℕ} (ms : List (IntervalMove n)) (i : Fin n) :
    moveSeqEval ms i = (ms.map (fun t ↦ t.coeff * intervalInd t.a t.b i)).sum := by
  dsimp [moveSeqEval]

@[simp]
theorem moveSeqEval_nil {n : ℕ} (i : Fin n) :
    moveSeqEval ([] : List (IntervalMove n)) i = 0 := by
  rw [moveSeqEval_def, List.map_nil, List.sum_nil]

@[simp]
theorem moveSeqEval_cons {n : ℕ} (t : IntervalMove n) (ms : List (IntervalMove n)) (i : Fin n) :
    moveSeqEval (t :: ms) i = t.coeff * intervalInd t.a t.b i + moveSeqEval ms i := by
  rw [moveSeqEval_def, List.map_cons, List.sum_cons, ← moveSeqEval_def]

@[simp]
theorem moveSeqEval_append {n : ℕ} (ms₁ ms₂ : List (IntervalMove n)) (i : Fin n) :
    moveSeqEval (ms₁ ++ ms₂) i = moveSeqEval ms₁ i + moveSeqEval ms₂ i := by
  simp [moveSeqEval_def]

/-- Feasibility predicate for Problem `(P1)` (`eq:P1`). -/
def IsFeasibleP1 {n N : ℕ} (fUnlock fLock : Combination n N)
    (ms : List (IntervalMove n)) : Prop :=
  ∀ i : Fin n, ((fUnlock i : ℤ) - ((fLock i : ℤ) + moveSeqEval ms i)).emod N = 0

@[simp]
theorem isFeasibleP1_iff {n N : ℕ} (fUnlock fLock : Combination n N)
    (ms : List (IntervalMove n)) :
    IsFeasibleP1 fUnlock fLock ms ↔
      ∀ i : Fin n, ((fUnlock i : ℤ) - ((fLock i : ℤ) + moveSeqEval ms i)).emod N = 0 := by
  dsimp [IsFeasibleP1]
  rfl

/-- Real-weighted interval move `(I_j, c_j)` with `c_j ∈ ℝ` for the continuous relaxation. -/
@[ext]
structure RealIntervalMove (n : ℕ) where
  /-- Leftmost dial index in `[a, b]`. -/
  a : Fin n
  /-- Rightmost dial index in `[a, b]`. -/
  b : Fin n
  /-- Endpoint ordering `a ≤ b`. -/
  hab : a ≤ b
  /-- Real-valued weight `c_j ∈ ℝ`. -/
  coeff : ℝ

/-- Total `ℓ¹` cost `∑_{j=1}^m |c_j|` of a real-weighted interval-move list. -/
def realMoveSeqCost {n : ℕ} (ms : List (RealIntervalMove n)) : ℝ :=
  (ms.map (fun t ↦ |t.coeff|)).sum

theorem realMoveSeqCost_def {n : ℕ} (ms : List (RealIntervalMove n)) :
    realMoveSeqCost ms = (ms.map (fun t ↦ |t.coeff|)).sum := by
  dsimp [realMoveSeqCost]

/-- Pointwise evaluation `∑_{j=1}^m c_j 1_{[a_j, b_j]}(i)` of a real-weighted move list. -/
def realMoveSeqEval {n : ℕ} (ms : List (RealIntervalMove n)) (i : Fin n) : ℝ :=
  (ms.map (fun t ↦ t.coeff * (intervalInd t.a t.b i : ℝ))).sum

theorem realMoveSeqEval_def {n : ℕ} (ms : List (RealIntervalMove n)) (i : Fin n) :
    realMoveSeqEval ms i = (ms.map (fun t ↦ t.coeff * (intervalInd t.a t.b i : ℝ))).sum := by
  dsimp [realMoveSeqEval]

/-- Feasibility predicate for the real-relaxed problem with `c_j ∈ ℝ`. -/
def IsFeasibleRealP1 {n N : ℕ} (fUnlock fLock : Combination n N)
    (ms : List (RealIntervalMove n)) : Prop :=
  ∃ k : Fin n → ℤ, ∀ i : Fin n,
    ((fUnlock i : ℝ) - (fLock i : ℝ)) + (N : ℝ) * (k i : ℝ) = realMoveSeqEval ms i

@[simp]
theorem isFeasibleRealP1_iff {n N : ℕ} (fUnlock fLock : Combination n N)
    (ms : List (RealIntervalMove n)) :
    IsFeasibleRealP1 fUnlock fLock ms ↔
      ∃ k : Fin n → ℤ, ∀ i : Fin n,
        ((fUnlock i : ℝ) - (fLock i : ℝ)) + (N : ℝ) * (k i : ℝ) = realMoveSeqEval ms i := by
  dsimp [IsFeasibleRealP1]
  rfl

/-- Modular difference combination `f^{\mathrm{diff}}(i) = (f_{\mathrm{unlock}}(i) -
f_{\mathrm{lock}}(i)) \bmod N`. -/
def diffComb {n N : ℕ} [NeZero N] (fUnlock fLock : Combination n N) : Combination n N :=
  fun i ↦
    ⟨(((fUnlock i : ℤ) - (fLock i : ℤ)).emod N).toNat, by
      have hN : (0 : ℤ) < N := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
      have hmod := Int.emod_nonneg ((fUnlock i : ℤ) - (fLock i : ℤ)) (ne_of_gt hN)
      have hlt := Int.emod_lt_of_pos ((fUnlock i : ℤ) - (fLock i : ℤ)) hN
      exact (Int.toNat_lt hmod).mpr hlt⟩

@[simp]
theorem diffComb_val {n N : ℕ} [NeZero N] (fUnlock fLock : Combination n N) (i : Fin n) :
    ((diffComb fUnlock fLock i : ℕ) : ℤ) = ((fUnlock i : ℤ) - (fLock i : ℤ)).emod N := by
  dsimp [diffComb]
  have hN : (0 : ℤ) < N := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hmod := Int.emod_nonneg ((fUnlock i : ℤ) - (fLock i : ℤ)) (ne_of_gt hN)
  exact Int.toNat_of_nonneg hmod

/-- View a combination `Fin n → Fin N` as an integer-valued function `Fin n → ℤ`. -/
def combToInt {n N : ℕ} (f : Combination n N) : Fin n → ℤ :=
  fun i ↦ (f i : ℕ)

@[simp]
theorem combToInt_apply {n N : ℕ} (f : Combination n N) (i : Fin n) :
    combToInt f i = (f i : ℕ) := by
  dsimp [combToInt]

theorem combToInt_nonneg {n N : ℕ} (f : Combination n N) (i : Fin n) :
    0 ≤ combToInt f i := by
  rw [combToInt_apply]
  exact Nat.cast_nonneg _

theorem combToInt_lt {n N : ℕ} (f : Combination n N) (i : Fin n) :
    combToInt f i < N := by
  rw [combToInt_apply]
  exact Int.ofNat_lt.mpr (f i).isLt

/-- Extend `f : Fin n → ℤ` (indexed 1-based on `{1, …, n}`) by `0` on `ℤ \ {1, …, n}`. -/
def extZero (n : ℕ) (f : Fin n → ℤ) (i : ℤ) : ℤ :=
  if h : 1 ≤ i ∧ i ≤ n then f ⟨(i - 1).toNat, by omega⟩ else 0

@[simp]
theorem extZero_zero (n : ℕ) (f : Fin n → ℤ) : extZero n f 0 = 0 := by
  dsimp [extZero]

@[simp]
theorem extZero_succ_last (n : ℕ) (f : Fin n → ℤ) : extZero n f ((n : ℤ) + 1) = 0 := by
  dsimp [extZero]
  rw [dite_eq_right_iff]
  intro h
  omega

theorem extZero_of_lt_one {n : ℕ} (f : Fin n → ℤ) {i : ℤ} (hi : i < 1) :
    extZero n f i = 0 := by
  dsimp [extZero]
  rw [dite_eq_right_iff]
  intro h
  omega

theorem extZero_of_gt {n : ℕ} (f : Fin n → ℤ) {i : ℤ} (hi : (n : ℤ) < i) :
    extZero n f i = 0 := by
  dsimp [extZero]
  rw [dite_eq_right_iff]
  intro h
  omega

@[simp]
theorem extZero_fin {n : ℕ} (f : Fin n → ℤ) (i : Fin n) :
    extZero n f ((i : ℤ) + 1) = f i := by
  dsimp [extZero]
  have hi : 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ n := by omega
  simp only [hi, and_self, ↓reduceDIte]
  congr 1
  ext
  simp

theorem extZero_add {n : ℕ} (f g : Fin n → ℤ) (i : ℤ) :
    extZero n (fun j ↦ f j + g j) i = extZero n f i + extZero n g i := by
  dsimp [extZero]
  split_ifs <;> simp

theorem extZero_sub {n : ℕ} (f g : Fin n → ℤ) (i : ℤ) :
    extZero n (fun j ↦ f j - g j) i = extZero n f i - extZero n g i := by
  dsimp [extZero]
  split_ifs <;> simp

theorem extZero_zsmul {n : ℕ} (c : ℤ) (f : Fin n → ℤ) (i : ℤ) :
    extZero n (fun j ↦ c * f j) i = c * extZero n f i := by
  dsimp [extZero]
  split_ifs <;> simp

/-- Forward difference `Δf(i) = f(i + 1) - f(i)` for `i ∈ {0, …, n}` with `f(0) = f(n + 1) = 0`. -/
def fwdDiff (n : ℕ) (f : Fin n → ℤ) (i : Fin (n + 1)) : ℤ :=
  extZero n f ((i : ℤ) + 1) - extZero n f (i : ℤ)

theorem fwdDiff_def (n : ℕ) (f : Fin n → ℤ) (i : Fin (n + 1)) :
    fwdDiff n f i = extZero n f ((i : ℤ) + 1) - extZero n f (i : ℤ) := by
  dsimp [fwdDiff]

theorem fwdDiff_add (n : ℕ) (f g : Fin n → ℤ) (i : Fin (n + 1)) :
    fwdDiff n (fun j ↦ f j + g j) i = fwdDiff n f i + fwdDiff n g i := by
  simp only [fwdDiff_def, extZero_add]
  omega

theorem fwdDiff_sub (n : ℕ) (f g : Fin n → ℤ) (i : Fin (n + 1)) :
    fwdDiff n (fun j ↦ f j - g j) i = fwdDiff n f i - fwdDiff n g i := by
  simp only [fwdDiff_def, extZero_sub]
  omega

theorem fwdDiff_zsmul (n : ℕ) (c : ℤ) (f : Fin n → ℤ) (i : Fin (n + 1)) :
    fwdDiff n (fun j ↦ c * f j) i = c * fwdDiff n f i := by
  simp only [fwdDiff_def, extZero_zsmul]
  exact (mul_sub c _ _).symm

/-- The forward differences sum to zero: `∑_{i=0}^n Δf(i) = f(n + 1) - f(0) = 0`. -/
theorem sum_fwdDiff_eq_zero (n : ℕ) (f : Fin n → ℤ) :
    ∑ i : Fin (n + 1), fwdDiff n f i = 0 := by
  have htel : ∀ m : ℕ,
      ∑ i ∈ Finset.range m, (extZero n f ((i : ℤ) + 1) - extZero n f (i : ℤ)) =
        extZero n f (m : ℤ) - extZero n f 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      omega
  simp only [fwdDiff_def]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ extZero n f ((i : ℤ) + 1) - extZero n f (i : ℤ))]
  rw [htel (n + 1), extZero_zero]
  push_cast
  rw [extZero_succ_last, sub_zero]

/-- Bound `|Δf(i)| ≤ N - 1` whenever `0 ≤ f(j) < N` for all `j ∈ [n]`. -/
theorem abs_fwdDiff_le {n N : ℕ} [NeZero N] {f : Fin n → ℤ}
    (hf0 : ∀ j, 0 ≤ f j) (hfN : ∀ j, f j < N) (i : Fin (n + 1)) :
    |fwdDiff n f i| ≤ (N : ℤ) - 1 := by
  have hN : (1 : ℤ) ≤ N := Int.ofNat_le.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hbound : ∀ x : ℤ, 0 ≤ extZero n f x ∧ extZero n f x ≤ (N : ℤ) - 1 := by
    intro x
    dsimp [extZero]
    split_ifs with hx
    · have h1 := hf0 ⟨(x - 1).toNat, by omega⟩
      have h2 := hfN ⟨(x - 1).toNat, by omega⟩
      omega
    · omega
  have ha := hbound ((i : ℤ) + 1)
  have hb := hbound (i : ℤ)
  rw [fwdDiff_def, abs_le]
  omega

/-- Positive part `x_+ = max(x, 0)` of an integer as a natural number. -/
def intPosPart (x : ℤ) : ℕ := x.toNat

/-- Negative part `x_- = max(-x, 0)` of an integer as a natural number. -/
def intNegPart (x : ℤ) : ℕ := (-x).toNat

theorem intPosPart_def (x : ℤ) : intPosPart x = x.toNat := by dsimp [intPosPart]

theorem intNegPart_def (x : ℤ) : intNegPart x = (-x).toNat := by dsimp [intNegPart]

@[simp]
theorem intPosPart_of_nonneg {x : ℤ} (hx : 0 ≤ x) : (intPosPart x : ℤ) = x := by
  dsimp [intPosPart]
  exact Int.toNat_of_nonneg hx

@[simp]
theorem intPosPart_of_nonpos {x : ℤ} (hx : x ≤ 0) : intPosPart x = 0 := by
  dsimp [intPosPart]
  exact Int.toNat_eq_zero.mpr hx

@[simp]
theorem intNegPart_of_nonpos {x : ℤ} (hx : x ≤ 0) : (intNegPart x : ℤ) = -x := by
  dsimp [intNegPart]
  exact Int.toNat_of_nonneg (neg_nonneg.mpr hx)

@[simp]
theorem intNegPart_of_nonneg {x : ℤ} (hx : 0 ≤ x) : intNegPart x = 0 := by
  dsimp [intNegPart]
  exact Int.toNat_eq_zero.mpr (neg_nonpos.mpr hx)

theorem intPosPart_sub_intNegPart (x : ℤ) : (intPosPart x : ℤ) - (intNegPart x : ℤ) = x := by
  dsimp [intPosPart, intNegPart]
  omega

theorem intPosPart_add_intNegPart (x : ℤ) : intPosPart x + intNegPart x = x.natAbs := by
  dsimp [intPosPart, intNegPart]
  omega

/-- Set `Δ_+ = {i ∈ [0, n] : Δf(i) > 0}` of upward jump positions. -/
def posJumps (n : ℕ) (f : Fin n → ℤ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i ↦ 0 < fwdDiff n f i)

/-- Set `Δ_- = {i ∈ [0, n] : Δf(i) < 0}` of downward jump positions. -/
def negJumps (n : ℕ) (f : Fin n → ℤ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i ↦ fwdDiff n f i < 0)

/-- Set `Δ_0 = {i ∈ [0, n] : Δf(i) = 0}` of zero-jump positions. -/
def zeroJumps (n : ℕ) (f : Fin n → ℤ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i ↦ fwdDiff n f i = 0)

/-- Set `Δ^+_0 = {i ∈ [0, n] : Δf(i) ≥ 0}` of nonnegative forward differences. -/
def nonnegJumps (n : ℕ) (f : Fin n → ℤ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i ↦ 0 ≤ fwdDiff n f i)

@[simp]
theorem mem_posJumps {n : ℕ} {f : Fin n → ℤ} {i : Fin (n + 1)} :
    i ∈ posJumps n f ↔ 0 < fwdDiff n f i := by
  dsimp [posJumps]
  simp

@[simp]
theorem mem_negJumps {n : ℕ} {f : Fin n → ℤ} {i : Fin (n + 1)} :
    i ∈ negJumps n f ↔ fwdDiff n f i < 0 := by
  dsimp [negJumps]
  simp

@[simp]
theorem mem_zeroJumps {n : ℕ} {f : Fin n → ℤ} {i : Fin (n + 1)} :
    i ∈ zeroJumps n f ↔ fwdDiff n f i = 0 := by
  dsimp [zeroJumps]
  simp

@[simp]
theorem mem_nonnegJumps {n : ℕ} {f : Fin n → ℤ} {i : Fin (n + 1)} :
    i ∈ nonnegJumps n f ↔ 0 ≤ fwdDiff n f i := by
  dsimp [nonnegJumps]
  simp

/-- Enumeration `i_1^+, …, i_{#Δ_+}^+` of `Δ_+` ordered nonincreasingly by `|Δf(i)|`. -/
noncomputable def sortedPosJumps (n : ℕ) (f : Fin n → ℤ) : List (Fin (n + 1)) :=
  (posJumps n f).toList.mergeSort
    (fun i j ↦ decide ((fwdDiff n f j).natAbs ≤ (fwdDiff n f i).natAbs))

/-- Enumeration `i_1^-, …, i_{#Δ_-}^-` of `Δ_-` ordered nonincreasingly by `|Δf(i)|`. -/
noncomputable def sortedNegJumps (n : ℕ) (f : Fin n → ℤ) : List (Fin (n + 1)) :=
  (negJumps n f).toList.mergeSort
    (fun i j ↦ decide ((fwdDiff n f j).natAbs ≤ (fwdDiff n f i).natAbs))

theorem sortedPosJumps_perm (n : ℕ) (f : Fin n → ℤ) :
    (sortedPosJumps n f).Perm (posJumps n f).toList := by
  dsimp [sortedPosJumps]
  exact List.mergeSort_perm _ _

theorem sortedNegJumps_perm (n : ℕ) (f : Fin n → ℤ) :
    (sortedNegJumps n f).Perm (negJumps n f).toList := by
  dsimp [sortedNegJumps]
  exact List.mergeSort_perm _ _

theorem sortedPosJumps_nodup (n : ℕ) (f : Fin n → ℤ) :
    (sortedPosJumps n f).Nodup :=
  (sortedPosJumps_perm n f).nodup_iff.mpr (Finset.nodup_toList _)

theorem sortedNegJumps_nodup (n : ℕ) (f : Fin n → ℤ) :
    (sortedNegJumps n f).Nodup :=
  (sortedNegJumps_perm n f).nodup_iff.mpr (Finset.nodup_toList _)

@[simp]
theorem sortedPosJumps_length (n : ℕ) (f : Fin n → ℤ) :
    (sortedPosJumps n f).length = (posJumps n f).card := by
  rw [(sortedPosJumps_perm n f).length_eq, Finset.length_toList]

@[simp]
theorem sortedNegJumps_length (n : ℕ) (f : Fin n → ℤ) :
    (sortedNegJumps n f).length = (negJumps n f).card := by
  rw [(sortedNegJumps_perm n f).length_eq, Finset.length_toList]

theorem sortedPosJumps_pairwise (n : ℕ) (f : Fin n → ℤ) :
    (sortedPosJumps n f).Pairwise
      (fun i j ↦ (fwdDiff n f j).natAbs ≤ (fwdDiff n f i).natAbs) := by
  dsimp [sortedPosJumps]
  have h := List.pairwise_mergeSort
    (le := fun i j : Fin (n + 1) ↦ decide ((fwdDiff n f j).natAbs ≤ (fwdDiff n f i).natAbs))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (posJumps n f).toList
  exact h.imp (fun {a b} h' ↦ decide_eq_true_eq.mp h')

theorem sortedNegJumps_pairwise (n : ℕ) (f : Fin n → ℤ) :
    (sortedNegJumps n f).Pairwise
      (fun i j ↦ (fwdDiff n f j).natAbs ≤ (fwdDiff n f i).natAbs) := by
  dsimp [sortedNegJumps]
  have h := List.pairwise_mergeSort
    (le := fun i j : Fin (n + 1) ↦ decide ((fwdDiff n f j).natAbs ≤ (fwdDiff n f i).natAbs))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (negJumps n f).toList
  exact h.imp (fun {a b} h' ↦ decide_eq_true_eq.mp h')

/-- Objective gain `G(i^+, i^-)` (`eq:G-def`) from pairing `i^+` and `i^-`. -/
def pairGain {n : ℕ} (N : ℕ) (d : Fin (n + 1) → ℤ) (iPos iNeg : Fin (n + 1)) : ℤ :=
  |d iPos| + |d iNeg| - (|d iPos - (N : ℤ)| + |d iNeg + (N : ℤ)|)

theorem pairGain_def {n : ℕ} (N : ℕ) (d : Fin (n + 1) → ℤ) (iPos iNeg : Fin (n + 1)) :
    pairGain N d iPos iNeg =
      |d iPos| + |d iNeg| - (|d iPos - (N : ℤ)| + |d iNeg + (N : ℤ)|) := by
  dsimp [pairGain]

/-- Condition (`eq:pairs`) that distinct pairs in `P ⊆ [0, n]^2` share no endpoints. -/
def IsDisjointPairSet {n : ℕ} (P : Finset (Fin (n + 1) × Fin (n + 1))) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    Disjoint ({p.1, p.2} : Finset (Fin (n + 1))) {q.1, q.2}

@[simp]
theorem isDisjointPairSet_iff {n : ℕ} (P : Finset (Fin (n + 1) × Fin (n + 1))) :
    IsDisjointPairSet P ↔
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        Disjoint ({p.1, p.2} : Finset (Fin (n + 1))) {q.1, q.2} := by
  dsimp [IsDisjointPairSet]
  rfl

/-- Closed-form optimal number of rotations (`eq:formula` in Theorem 1). -/
noncomputable def optimalFormula {n N : ℕ} [NeZero N] (fUnlock fLock : Combination n N) : ℕ :=
  let g := combToInt (diffComb fUnlock fLock)
  let d := fwdDiff n g
  let ps := sortedPosJumps n g
  let ns := sortedNegJumps n g
  let K := min ps.length ns.length
  (∑ i : Fin (n + 1), (d i).natAbs) / 2 -
    ∑ k ∈ Finset.range K,
      (((d (ps.getD k 0)).natAbs + (d (ns.getD k 0)).natAbs : ℤ) - (N : ℤ)).toNat

theorem optimalFormula_def {n N : ℕ} [NeZero N] (fUnlock fLock : Combination n N) :
    optimalFormula fUnlock fLock =
      let g := combToInt (diffComb fUnlock fLock)
      let d := fwdDiff n g
      let ps := sortedPosJumps n g
      let ns := sortedNegJumps n g
      let K := min ps.length ns.length
      (∑ i : Fin (n + 1), (d i).natAbs) / 2 -
        ∑ k ∈ Finset.range K,
          (((d (ps.getD k 0)).natAbs + (d (ns.getD k 0)).natAbs : ℤ) - (N : ℤ)).toNat := by
  dsimp [optimalFormula]

private theorem sum_range_getD_eq_take {α : Type*} (l : List α) (w : α → ℕ) (x₀ : α)
    {K : ℕ} (hK : K ≤ l.length) :
    ∑ k ∈ Finset.range K, w (l.getD k x₀) = ((l.take K).map w).sum := by
  induction K with
  | zero => simp
  | succ m ih =>
    have hm : m < l.length := Nat.lt_of_succ_le hK
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hK),
      List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    simp [List.getD_eq_getElem?_getD, hm]

private theorem int_toNat_cast_real_eq_max (z : ℤ) :
    ((z.toNat : ℕ) : ℝ) = max (z : ℝ) 0 := by
  cases le_total 0 z with
  | inl hz =>
    have h1 : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
    have h2 : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    rw [← Int.cast_natCast, h1, max_eq_left h2]
  | inr hz =>
    have h1 : z.toNat = 0 := Int.toNat_eq_zero.mpr hz
    have h2 : (z : ℝ) ≤ (0 : ℝ) := by exact_mod_cast hz
    rw [h1, Nat.cast_zero, max_eq_right h2]

/-- Real-valued expression of the closed-form optimal rotation count (`eq:formula`). -/
theorem optimalFormula_cast_real {n N : ℕ} [NeZero N] (fUnlock fLock : Combination n N) :
    ((optimalFormula fUnlock fLock : ℕ) : ℝ) =
      (1 / 2 : ℝ) * ∑ i : Fin (n + 1), |(fwdDiff n (combToInt (diffComb fUnlock fLock)) i : ℝ)| -
        ∑ k ∈ Finset.range
          (min (posJumps n (combToInt (diffComb fUnlock fLock))).card
            (negJumps n (combToInt (diffComb fUnlock fLock))).card),
          max ((|(fwdDiff n (combToInt (diffComb fUnlock fLock))
                ((sortedPosJumps n (combToInt (diffComb fUnlock fLock))).getD k 0) : ℝ)| +
              |(fwdDiff n (combToInt (diffComb fUnlock fLock))
                ((sortedNegJumps n (combToInt (diffComb fUnlock fLock))).getD k 0) : ℝ)|) -
            (N : ℝ)) 0 := by
  dsimp only [optimalFormula]
  set g := combToInt (diffComb fUnlock fLock)
  set ps := sortedPosJumps n g
  set ns := sortedNegJumps n g
  set K := min ps.length ns.length
  have hsum_zero : ∑ i : Fin (n + 1), fwdDiff n g i = 0 := sum_fwdDiff_eq_zero n g
  have h_even : 2 ∣ ∑ i : Fin (n + 1), (fwdDiff n g i).natAbs := by
    have hz : ((∑ i : Fin (n + 1), (fwdDiff n g i).natAbs : ℕ) : ℤ) =
        2 * ∑ i : Fin (n + 1), (intPosPart (fwdDiff n g i) : ℤ) := by
      have h1 : ∀ i : Fin (n + 1), ((fwdDiff n g i).natAbs : ℤ) =
          2 * (intPosPart (fwdDiff n g i) : ℤ) - fwdDiff n g i := by
        intro i
        have hp := intPosPart_sub_intNegPart (fwdDiff n g i)
        have ha := intPosPart_add_intNegPart (fwdDiff n g i)
        omega
      rw [Nat.cast_sum]
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, hsum_zero, sub_zero, ← Finset.mul_sum]
    omega
  have h_gain_le : ∀ k ∈ Finset.range K,
      (((fwdDiff n g (ps.getD k 0)).natAbs +
          (fwdDiff n g (ns.getD k 0)).natAbs : ℤ) - (N : ℤ)).toNat ≤
        (fwdDiff n g (ps.getD k 0)).natAbs := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_ns : k < ns.length := lt_of_lt_of_le hk (min_le_right _ _)
    have hmem_ns : ns.getD k 0 ∈ negJumps n g := by
      rw [← Finset.mem_toList, ← (sortedNegJumps_perm n g).mem_iff]
      have hget : ns.getD k 0 = ns[k] := by simp [List.getD_eq_getElem?_getD, hk_ns]
      rw [hget]
      exact List.getElem_mem hk_ns
    have hd_neg : fwdDiff n g (ns.getD k 0) < 0 := mem_negJumps.mp hmem_ns
    have hd_neg_abs : ((fwdDiff n g (ns.getD k 0)).natAbs : ℤ) ≤ (N : ℤ) - 1 := by
      have hb := abs_fwdDiff_le (n := n) (N := N) (combToInt_nonneg (diffComb fUnlock fLock))
        (combToInt_lt (diffComb fUnlock fLock)) (ns.getD k 0)
      change |fwdDiff n g (ns.getD k 0)| ≤ (N : ℤ) - 1 at hb
      rw [abs_le] at hb
      omega
    omega
  have h_sum_gain_le :
      ∑ k ∈ Finset.range K,
        (((fwdDiff n g (ps.getD k 0)).natAbs +
            (fwdDiff n g (ns.getD k 0)).natAbs : ℤ) - (N : ℤ)).toNat ≤
          (∑ i : Fin (n + 1), (fwdDiff n g i).natAbs) / 2 := by
    have h_pos_sum : (∑ i : Fin (n + 1), (fwdDiff n g i).natAbs) / 2 =
        ∑ i ∈ posJumps n g, (fwdDiff n g i).natAbs := by
      have hz : ((∑ i : Fin (n + 1), (fwdDiff n g i).natAbs : ℕ) : ℤ) =
          2 * ((∑ i ∈ posJumps n g, (fwdDiff n g i).natAbs : ℕ) : ℤ) := by
        have h1 : ∀ i : Fin (n + 1), ((fwdDiff n g i).natAbs : ℤ) =
            2 * (if i ∈ posJumps n g then ((fwdDiff n g i).natAbs : ℤ) else 0) - fwdDiff n g i := by
          intro i
          simp only [mem_posJumps]
          split_ifs with h <;> omega
        rw [Nat.cast_sum, Finset.sum_congr rfl (fun i _ ↦ h1 i),
          Finset.sum_sub_distrib, hsum_zero, sub_zero, ← Finset.mul_sum,
          Finset.sum_ite_mem, Finset.univ_inter, Nat.cast_sum]
      omega
    rw [h_pos_sum]
    have h_perm_sum : ∑ i ∈ posJumps n g, (fwdDiff n g i).natAbs =
        (ps.map (fun i ↦ (fwdDiff n g i).natAbs)).sum := by
      rw [← Finset.sum_map_toList]
      exact ((sortedPosJumps_perm n g).symm.map (fun i ↦ (fwdDiff n g i).natAbs)).sum_eq
    rw [h_perm_sum]
    have hK_ps : K ≤ ps.length := min_le_left _ _
    have h_take : ((ps.take K).map (fun i ↦ (fwdDiff n g i).natAbs)).sum ≤
        (ps.map (fun i ↦ (fwdDiff n g i).natAbs)).sum := by
      conv_rhs => rw [← List.take_append_drop K ps]
      rw [List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
    rw [← sum_range_getD_eq_take ps (fun i ↦ (fwdDiff n g i).natAbs) 0 hK_ps] at h_take
    exact le_trans (Finset.sum_le_sum h_gain_le) h_take
  have hK_eq : K = min (posJumps n g).card (negJumps n g).card := by
    simp only [K, ps, ns, sortedPosJumps_length, sortedNegJumps_length]
  rw [Nat.cast_sub h_sum_gain_le, Nat.cast_div h_even (by norm_num), hK_eq]
  have h_lhs_eq : ((∑ i : Fin (n + 1), (fwdDiff n g i).natAbs : ℕ) : ℝ) / (2 : ℕ) =
      (1 / 2 : ℝ) * ∑ i : Fin (n + 1), |(fwdDiff n g i : ℝ)| := by
    rw [Nat.cast_sum]
    simp only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_ofNat]
    ring
  rw [h_lhs_eq, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [int_toNat_cast_real_eq_max]
  push_cast
  rfl

/-- Predicate that `ms` represents `f : Fin n → ℤ` as `∑_{j=1}^m c_j 1_{[a_j, b_j]}`. -/
def RepresentsInt {n : ℕ} (f : Fin n → ℤ) (ms : List (IntervalMove n)) : Prop :=
  ∀ i : Fin n, f i = moveSeqEval ms i

@[simp]
theorem representsInt_iff {n : ℕ} (f : Fin n → ℤ) (ms : List (IntervalMove n)) :
    RepresentsInt f ms ↔ ∀ i : Fin n, f i = moveSeqEval ms i := by
  dsimp [RepresentsInt]
  rfl

/-- Integer interval-representation cost `C(f)` (`eq:budget`). -/
noncomputable def intCost (n : ℕ) (f : Fin n → ℤ) : ℕ :=
  sInf (Set.range (fun p : { ms : List (IntervalMove n) // RepresentsInt f ms } ↦ moveSeqCost p.1))

/-- Every function `f : Fin n → ℤ` admits a finite interval representation. -/
theorem exists_representsInt (n : ℕ) (f : Fin n → ℤ) :
    ∃ ms : List (IntervalMove n), RepresentsInt f ms := by
  refine ⟨(List.finRange n).map (fun j ↦ ⟨j, j, le_rfl, f j⟩), fun i ↦ ?_⟩
  simp only [moveSeqEval_def, List.map_map, Function.comp_def]
  have h_sum : ((List.finRange n).map (fun j ↦ f j * intervalInd j j i)).sum =
      ∑ j : Fin n, f j * intervalInd j j i := by
    rw [← Fin.sum_univ_def]
  rw [h_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hnot : ¬(j ≤ i ∧ i ≤ j) := fun ⟨h1, h2⟩ ↦ hji (le_antisymm h1 h2)
    simp [hnot]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

theorem intCost_le_of_represents {n : ℕ} {f : Fin n → ℤ} {ms : List (IntervalMove n)}
    (h : RepresentsInt f ms) :
    intCost n f ≤ moveSeqCost ms := by
  dsimp [intCost]
  exact Nat.sInf_le ⟨⟨ms, h⟩, rfl⟩

theorem exists_min_representsInt (n : ℕ) (f : Fin n → ℤ) :
    ∃ ms : List (IntervalMove n), RepresentsInt f ms ∧ moveSeqCost ms = intCost n f := by
  obtain ⟨ms₀, hms₀⟩ := exists_representsInt n f
  dsimp [intCost]
  have hne : (Set.range
      (fun p : { ms : List (IntervalMove n) // RepresentsInt f ms } ↦ moveSeqCost p.1)).Nonempty :=
    ⟨moveSeqCost ms₀, ⟨ms₀, hms₀⟩, rfl⟩
  obtain ⟨⟨ms, hms⟩, hcost⟩ := Nat.sInf_mem hne
  exact ⟨ms, hms, hcost⟩

/-- Predicate that real-weighted moves `ms` represent `f : Fin n → ℝ`. -/
def RepresentsReal {n : ℕ} (f : Fin n → ℝ) (ms : List (RealIntervalMove n)) : Prop :=
  ∀ i : Fin n, f i = realMoveSeqEval ms i

@[simp]
theorem representsReal_iff {n : ℕ} (f : Fin n → ℝ) (ms : List (RealIntervalMove n)) :
    RepresentsReal f ms ↔ ∀ i : Fin n, f i = realMoveSeqEval ms i := by
  dsimp [RepresentsReal]
  rfl

end

end Papers.arxiv_2308_10321
