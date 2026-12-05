module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yossef Musleh, Éric Schost, "Computing the
   Characteristic Polynomial of Endomorphisms of a finite Drinfeld Module using Crystalline
   Cohomology", arXiv:2302.08611, https://arxiv.org/abs/2302.08611. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08611.Algorithms
public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-!
# Theorems 1 & 2: Deterministic Algorithms and Bit Complexity (`Cslib.FreeM`)

This module formalizes **Theorem 1** (`mainresult`, `main.tex:422-433`) and **Theorem 2**
(`mainresult2`, `main.tex:451-459`) of Musleh–Schost as explicit deterministic programs in
`Cslib.FreeM (DrinfeldQuery F L γ r) F[X][X]`:

* `DrinfeldQuery`: inductive query signature capturing the exact Section 3 computational
  primitives (`main.tex:475-563`): one-time Frobenius precomputation, `L`-arithmetic/Frobenius,
  matrix subproduct trees, multi-modulus remainder trees, `W_k`-matrix multiplication,
  unit-lower-triangular block solves, step recurrences, degree-`d` skew right Euclidean division,
  `W_k`-characteristic polynomial, `χ_k` coefficient recovery, and Garai–Papikian constant term.
* `honestOracle`: exact mathematical implementation of every query using the verified constructions
  in `Defs`, `TruncatedCohomology`, and `Algorithms`.
* `BitCostModel` (with concrete inhabited witness `BitCostModel.standard`): Section 3 bit-cost
  weights parameterized by `(ω, λ, fieldCost, frobPrecompCost, skewMulCost)`.
* Four deterministic `FreeM` programs with unconditional correctness (`FreeM.eval`) and exact
  Section 3 bit-complexity bounds (`FreeM.cost`):
  1. `frobCharpolyPrimeProg` (**Theorem 1**, prime-field case `m = n`),
  2. `frobCharpolyGeneralProg` (**Theorem 1**, general case `m ≤ n`),
  3. `endoCharpolyRecurrenceProg` (**Theorem 2**, recurrence + block-triangular/fast-matmul),
  4. `endoCharpolyDivisionProg` (**Theorem 2**, divide-and-conquer right Euclidean division).
-/

public section

open scoped Polynomial
open Cslib

namespace Papers.arxiv_2302_08611

noncomputable section

section QueryModel

universe u

/-- Primitive query signature for the Section 3–5 Drinfeld characteristic polynomial algorithms
over `(F, L, γ, r)`. Every query maps to its exact algebraic response type. -/
inductive DrinfeldQuery (F L : Type u) [Field F] [Fintype F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (γ : F[X] →ₐ[F] L) (r : ℕ) : Type u → Type (u + 1) where
  /-- One-time Frobenius modular-composition precomputation in `L` (`main.tex:518`). -/
  | frobPrecomp : DrinfeldQuery F L γ r PUnit.{u + 1}
  /-- Single Frobenius / elementary field operation in `L` (`main.tex:494-529`). -/
  | fieldFrob (t : ℤ) (c : L) : DrinfeldQuery F L γ r L
  /-- Matrix subproduct tree multiplying `len` degree-1 matrices `mats` in descending order
  (`main.tex:1095-1098`). -/
  | matPolySubprod (len : ℕ) (mats : Fin len → Matrix (Fin r) (Fin r) L[X]) :
      DrinfeldQuery F L γ r (Matrix (Fin r) (Fin r) L[X])
  /-- Multi-modulus remainder tree + Frobenius shifts via Lemma 2 (`main.tex:1115-1126`). -/
  | matModRemainders (k deg : ℕ) (M : Matrix (Fin r) (Fin r) L[X]) (shifts : List ℤ) :
      DrinfeldQuery F L γ r (List (Matrix (Fin r) (Fin r) (TruncRing γ k)))
  /-- Square `r × r` matrix multiplication over `W_k` (`main.tex:1128-1130`). -/
  | matMulWk (k : ℕ) (A B : Matrix (Fin r) (Fin r) (TruncRing γ k)) :
      DrinfeldQuery F L γ r (Matrix (Fin r) (Fin r) (TruncRing γ k))
  /-- Single step of the companion recurrence `A_t * X` over `W_k` (`main.tex:914-929`). -/
  | stepRecWk (k : ℕ) (A X : Matrix (Fin r) (Fin r) (TruncRing γ k)) :
      DrinfeldQuery F L γ r (Matrix (Fin r) (Fin r) (TruncRing γ k))
  /-- Unit-lower-triangular `r × r` block recurrence solve `L Y = U X` over `W_k`
  (Theorem 2 part 1, `main.tex:456`). -/
  | matTriSolveWk (k : ℕ) (Lmat Umat Xmat : Matrix (Fin r) (Fin r) (TruncRing γ k)) :
      DrinfeldQuery F L γ r (Matrix (Fin r) (Fin r) (TruncRing γ k))
  /-- Naive banded product of an `r × (d + r)` matrix with a `(d + r) × r` matrix over `W_k`
  with bandwidth `d + 1` (`main.tex:947-956`). -/
  | bandedMulSmallWk (k d : ℕ)
      (A : Matrix (Fin r) (Fin (d + r)) (TruncRing γ k))
      (B : Matrix (Fin (d + r)) (Fin r) (TruncRing γ k)) :
      DrinfeldQuery F L γ r (Matrix (Fin r) (Fin r) (TruncRing γ k))
  /-- Degree-`deg` right Euclidean division `(q, rem)` in `L{τ}` (`main.tex:538-539, 999-1009`). -/
  | skewRightDivMod (deg : ℕ) (a b : SkewRing F L) :
      DrinfeldQuery F L γ r (SkewRing F L × SkewRing F L)
  /-- Characteristic polynomial `det(Z I - M)` of an `r × r` matrix over `W_k`
  (`main.tex:414-420, 1162-1167`). -/
  | charpolyWkMat (k : ℕ) (M : Matrix (Fin r) (Fin r) (TruncRing γ k)) :
      DrinfeldQuery F L γ r (TruncRing γ k)[X]
  /-- Coefficient-wise `liftModFrakpPow ∘ chiK` recovery (`main.tex:1170-1204`). -/
  | recoverChiK (k : ℕ) (hk : 1 ≤ k) (P : (TruncRing γ k)[X]) :
      DrinfeldQuery F L γ r F[X][X]
  /-- Prime-field Garai–Papikian constant coefficient `a_0` (`main.tex:1206-1210`). -/
  | frobConstantTerm (φ : DrinfeldModule F L γ r) :
      DrinfeldQuery F L γ r F[X]

/-- Descending product of a `Fin len`-indexed family of matrices: `mats (len - 1) * ⋯ * mats 0`. -/
def matDescProd {R : Type*} [Semiring R] {r : ℕ} :
    (len : ℕ) → (Fin len → Matrix (Fin r) (Fin r) R) → Matrix (Fin r) (Fin r) R
  | 0, _ => 1
  | len + 1, mats => mats ⟨len, Nat.lt_succ_self len⟩ *
      matDescProd len (fun i => mats ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

/-- Honest algebraic oracle answering every `DrinfeldQuery` with its exact mathematical value. -/
def honestOracle {F L : Type u} [Field F] [Fintype F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (γ : F[X] →ₐ[F] L) (r : ℕ) :
    {ι : Type u} → DrinfeldQuery F L γ r ι → ι
  | _, .frobPrecomp => PUnit.unit
  | _, .fieldFrob t c => frobZPow F L t c
  | _, .matPolySubprod len mats => matDescProd len mats
  | _, .matModRemainders k _ M shifts =>
      shifts.map fun s =>
        (M.map fun f => polyFrob F L s (f %ₘ polyFrob F L (-s) (crysModulus γ k))).map
          (Ideal.Quotient.mk (crysIdeal γ ^ k))
  | _, .matMulWk _ A B => A * B
  | _, .stepRecWk _ A X => A * X
  | _, .matTriSolveWk _ Lmat Umat Xmat => Lmat.adjugate * (Umat * Xmat)
  | _, .bandedMulSmallWk _ _ A B => A * B
  | _, .skewRightDivMod _ a b => (skewRightDiv a b, skewRightMod a b)
  | _, .charpolyWkMat _ M => M.charpoly
  | _, .recoverChiK k hk P => mapPolyLinear ((liftModFrakpPow γ k).comp (chiK γ k hk)) P
  | _, .frobConstantTerm φ =>
      Polynomial.C ((-1 : F) ^ (Module.finrank F L * (r + 1) + r) *
          (Algebra.norm F (φ.coeff r))⁻¹) *
        frakp F L γ

/-- Section 3 bit-complexity cost model (`main.tex:411-420, 475-563`), parameterized by matrix
multiplication exponent `ω ∈ [2, 3]`, characteristic polynomial exponent `λ ∈ [ω, 3]`, field
operation cost `fieldCost n q` (representing `(n log q)^{1+o(1)}`), Frobenius precomputation cost
`frobPrecompCost n q` (representing `(n log^2 q)^{1+o(1)}`), and super-linear skew-polynomial
multiplication/division cost `skewMulCost d n q` (representing `SM(d, n, q)`). -/
@[ext]
structure BitCostModel where
  /-- Matrix multiplication exponent `ω ∈ [2, 3]` (`main.tex:411-413`). -/
  omega : ℝ
  /-- Ring characteristic polynomial exponent `λ ∈ [ω, 3]` (`main.tex:414-420`). -/
  lam : ℝ
  /-- Bit cost of one arithmetic or Frobenius operation in `L` (`(n log q)^{1+o(1)}`). -/
  fieldCost : ℕ → ℕ → ℝ
  /-- One-time bit cost of Frobenius modular-composition precomputation (`(n log^2 q)^{1+o(1)}`). -/
  frobPrecompCost : ℕ → ℕ → ℝ
  /-- Bit cost `SM(d, n, q)` of degree-`d` multiplication/right division in `L{τ}`. -/
  skewMulCost : ℕ → ℕ → ℕ → ℝ
  /-- `2 ≤ ω`. -/
  two_le_omega : 2 ≤ omega
  /-- `ω ≤ 3`. -/
  omega_le_three : omega ≤ 3
  /-- `ω ≤ λ`. -/
  omega_le_lam : omega ≤ lam
  /-- `λ ≤ 3`. -/
  lam_le_three : lam ≤ 3
  /-- Non-negativity of `fieldCost`. -/
  fieldCost_nonneg : ∀ n q, 0 ≤ fieldCost n q
  /-- Non-negativity of `frobPrecompCost`. -/
  frobPrecompCost_nonneg : ∀ n q, 0 ≤ frobPrecompCost n q
  /-- Non-negativity of `skewMulCost`. -/
  skewMulCost_nonneg : ∀ d n q, 0 ≤ skewMulCost d n q
  /-- Monotonicity of `skewMulCost` in `d`. -/
  skewMulCost_mono : ∀ {a b n q}, a ≤ b → skewMulCost a n q ≤ skewMulCost b n q
  /-- Super-linearity of `SM(d, n, q)` in `d` (`main.tex:540`): `SM(a)/a ≤ SM(b)/b`. -/
  skewMulCost_superlin : ∀ {a b n q}, 0 < a → a ≤ b →
    skewMulCost a n q / (a : ℝ) ≤ skewMulCost b n q / (b : ℝ)

/-- Unconditional concrete non-degenerate witness of `BitCostModel` (schoolbook `ω = λ = 3`). -/
def BitCostModel.standard : BitCostModel where
  omega := 3
  lam := 3
  fieldCost n q := (n : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ)
  frobPrecompCost n q := (n : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ) ^ 2
  skewMulCost d n q := ((d : ℝ) ^ 2) * (n : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ)
  two_le_omega := by norm_num
  omega_le_three := le_rfl
  omega_le_lam := le_rfl
  lam_le_three := le_rfl
  fieldCost_nonneg n q := by positivity
  frobPrecompCost_nonneg n q := by positivity
  skewMulCost_nonneg d n q := by positivity
  skewMulCost_mono {a b n q} hab := by
    have h1 : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    have h2 : (a : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := by nlinarith
    have h3 : 0 ≤ (n : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ) := by positivity
    calc ((a : ℝ) ^ 2) * (n : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ)
        = (a : ℝ) ^ 2 * ((n : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (b : ℝ) ^ 2 * ((n : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 h3
      _ = ((b : ℝ) ^ 2) * (n : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ) := by ring
  skewMulCost_superlin {a b n q} ha hab := by
    have ha' : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le ha hab)
    have h1 : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    have h3 : 0 ≤ (n : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ) := by positivity
    have hsimpA : ((a : ℝ) ^ 2) * (n : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ) / (a : ℝ) =
        (a : ℝ) * ((n : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ)) := by
      field_simp
    have hsimpB : ((b : ℝ) ^ 2) * (n : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ) / (b : ℝ) =
        (b : ℝ) * ((n : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ)) := by
      field_simp
    rw [hsimpA, hsimpB]
    exact mul_le_mul_of_nonneg_right h1 h3

/-- Bit-cost weight function for `DrinfeldQuery` under `M : BitCostModel` (`main.tex:475-563`). -/
def queryBitWeight {F L : Type u} [Field F] [Fintype F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (γ : F[X] →ₐ[F] L) (r : ℕ) (M : BitCostModel) :
    {ι : Type u} → DrinfeldQuery F L γ r ι → ℝ
  | _, .frobPrecomp => M.frobPrecompCost (Module.finrank F L) (Fintype.card F)
  | _, .fieldFrob _ _ => M.fieldCost (Module.finrank F L) (Fintype.card F)
  | _, .matPolySubprod len _ =>
      (r : ℝ) ^ M.omega * (len : ℝ) * M.fieldCost (Module.finrank F L) (Fintype.card F)
  | _, .matModRemainders k deg _ shifts =>
      (r : ℝ) ^ 2 * ((deg : ℝ) + (k : ℝ) * (shifts.length : ℝ)) *
        M.fieldCost (Module.finrank F L) (Fintype.card F)
  | _, .matMulWk k _ _ =>
      (r : ℝ) ^ M.omega * (k : ℝ) * M.fieldCost (Module.finrank F L) (Fintype.card F)
  | _, .stepRecWk k _ _ =>
      (r : ℝ) ^ 2 * (k : ℝ) * M.fieldCost (Module.finrank F L) (Fintype.card F)
  | _, .matTriSolveWk k _ _ _ =>
      (r : ℝ) ^ M.omega * (k : ℝ) * M.fieldCost (Module.finrank F L) (Fintype.card F)
  | _, .bandedMulSmallWk k d _ _ =>
      ((d : ℝ) + 1) * (r : ℝ) ^ 2 * (k : ℝ) * M.fieldCost (Module.finrank F L) (Fintype.card F)
  | _, .skewRightDivMod deg _ _ =>
      M.skewMulCost deg (Module.finrank F L) (Fintype.card F)
  | _, .charpolyWkMat k _ =>
      let exp := if k = 1 then M.omega else M.lam
      (r : ℝ) ^ exp * (k : ℝ) * M.fieldCost (Module.finrank F L) (Fintype.card F)
  | _, .recoverChiK k _ _ =>
      (r : ℝ) * (k : ℝ) * M.fieldCost (Module.finrank F L) (Fintype.card F)
  | _, .frobConstantTerm _ =>
      M.fieldCost (Module.finrank F L) (Fintype.card F)

end QueryModel

section HelperPrograms

universe u

variable {F L : Type u} [Field F] [Fintype F] [Field L] [Algebra F L] [FiniteDimensional F L]
variable {γ : F[X] →ₐ[F] L} {r : ℕ}

/-- Multiply a list of `r × r` matrices over `W_k` from left to right using `matMulWk`. -/
def matMulListProg (k : ℕ) :
    List (Matrix (Fin r) (Fin r) (TruncRing γ k)) →
      FreeM (DrinfeldQuery F L γ r) (Matrix (Fin r) (Fin r) (TruncRing γ k))
  | [] => pure 1
  | M :: rest => do
      let acc ← matMulListProg k rest
      FreeM.lift (.matMulWk k M acc)

theorem eval_matMulListProg (k : ℕ) (ms : List (Matrix (Fin r) (Fin r) (TruncRing γ k))) :
    (matMulListProg (F := F) (L := L) (γ := γ) (r := r) k ms).eval (honestOracle γ r) =
      ms.prod := by
  induction ms with
  | nil => rfl
  | cons M rest ih =>
    simp only [matMulListProg, FreeM.eval_bind, FreeM.eval_lift, ih, List.prod_cons, honestOracle]

theorem cost_matMulListProg (M : BitCostModel) (k : ℕ)
    (ms : List (Matrix (Fin r) (Fin r) (TruncRing γ k))) :
    (matMulListProg (F := F) (L := L) (γ := γ) (r := r) k ms).cost
        (honestOracle γ r) (queryBitWeight γ r M) =
      (ms.length : ℝ) * ((r : ℝ) ^ M.omega * (k : ℝ) *
        M.fieldCost (Module.finrank F L) (Fintype.card F)) := by
  induction ms with
  | nil => simp [matMulListProg]
  | cons A rest ih =>
    simp only [matMulListProg, FreeM.cost_bind, FreeM.cost_lift, ih, queryBitWeight,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- List of descending giant-step Frobenius shifts `[(n₁ - 1) n*, …, n*, 0]`. -/
def giantShifts (nStar : ℕ) : ℕ → List ℤ
  | 0 => []
  | n1 + 1 => ((n1 * nStar : ℕ) : ℤ) :: giantShifts nStar n1

theorem length_giantShifts (nStar n1 : ℕ) :
    (giantShifts nStar n1).length = n1 := by
  induction n1 with
  | zero => rfl
  | succ n1 ih => simp [giantShifts, ih]

theorem matDescProd_shift (φ : DrinfeldModule F L γ r) (start len : ℕ) :
    matDescProd len (fun i : Fin len => matFrob F L ((start + i.1 + 1 : ℕ) : ℤ) (matB φ)) =
      matBShiftProd φ start len := by
  induction len with
  | zero => exact (matBShiftProd_zero φ start).symm
  | succ len ih =>
    simp only [matDescProd, matBShiftProd_succ, ih]

/-- Core BSGS Frobenius matrix program over `W_k` (`main.tex:1135-1156`, corrected line 1149
descending product order and line 1150 monic `det(Z I - Ā)`). -/
def bsgsFrobMatrixProg (φ : DrinfeldModule F L γ r) (k nStar : ℕ) :
    FreeM (DrinfeldQuery F L γ r) (Matrix (Fin r) (Fin r) (TruncRing γ k)) := do
  let _ ← FreeM.lift (.frobPrecomp : DrinfeldQuery F L γ r PUnit.{u + 1})
  let n := Module.finrank F L
  let n1 := n / nStar
  let n0 := n % nStar
  let C ← FreeM.lift (.matPolySubprod nStar
    (fun i : Fin nStar => matFrob F L ((n0 + i.1 + 1 : ℕ) : ℤ) (matB φ)))
  let C0 ← FreeM.lift (.matPolySubprod n0
    (fun i : Fin n0 => matFrob F L ((i.1 + 1 : ℕ) : ℤ) (matB φ)))
  let shifts := giantShifts nStar n1
  let giantMats ← FreeM.lift (.matModRemainders k nStar C shifts)
  let giantProd ← matMulListProg k giantMats
  let C0mod := C0.map (Ideal.Quotient.mk (crysIdeal γ ^ k))
  FreeM.lift (.matMulWk k giantProd C0mod)

theorem eval_bsgsFrobMatrixProg (φ : DrinfeldModule F L γ r) (k nStar : ℕ) :
    (bsgsFrobMatrixProg φ k nStar).eval (honestOracle γ r) =
      bsgsFrobMatrixWk φ k nStar := by
  simp only [bsgsFrobMatrixProg, FreeM.eval_bind, FreeM.eval_lift, honestOracle,
    eval_matMulListProg, matDescProd_shift]
  rw [bsgsFrobMatrixWk_eq]
  have hC0 : (fun i : Fin (Module.finrank F L % nStar) =>
      matFrob F L ((i.1 + 1 : ℕ) : ℤ) (matB φ)) =
      (fun i : Fin (Module.finrank F L % nStar) =>
      matFrob F L ((0 + i.1 + 1 : ℕ) : ℤ) (matB φ)) := by
    funext i; rw [zero_add]
  rw [hC0, matDescProd_shift]
  congr 1
  generalize (Module.finrank F L / nStar) = n1
  generalize (Module.finrank F L % nStar) = n0
  induction n1 with
  | zero => exact (bsgsGiantProdMod_zero φ k nStar n0).symm
  | succ m ih =>
    simp only [giantShifts, List.map_cons, List.prod_cons, bsgsGiantProdMod_succ, ih]

theorem cost_bsgsFrobMatrixProg (φ : DrinfeldModule F L γ r) (M : BitCostModel) (k nStar : ℕ) :
    (bsgsFrobMatrixProg φ k nStar).cost (honestOracle γ r) (queryBitWeight γ r M) =
      M.frobPrecompCost (Module.finrank F L) (Fintype.card F) +
        ((r : ℝ) ^ M.omega * (nStar : ℝ) +
         (r : ℝ) ^ M.omega * ((Module.finrank F L % nStar : ℕ) : ℝ) +
         (r : ℝ) ^ 2 * ((nStar : ℝ) + (k : ℝ) * ((Module.finrank F L / nStar : ℕ) : ℝ)) +
         (((Module.finrank F L / nStar : ℕ) : ℝ) + 1) * (r : ℝ) ^ M.omega * (k : ℝ)) *
          M.fieldCost (Module.finrank F L) (Fintype.card F) := by
  simp only [bsgsFrobMatrixProg, FreeM.cost_bind, FreeM.cost_lift, FreeM.eval_lift,
    cost_matMulListProg, honestOracle, queryBitWeight, List.length_map, length_giantShifts]
  ring

end HelperPrograms

section Theorem1Frobenius

universe u

variable {F L : Type u} [Field F] [Fintype F] [Field L] [Algebra F L] [FiniteDimensional F L]
variable {γ : F[X] →ₐ[F] L} {r : ℕ}

/-- **Theorem 1 (prime-field case)** deterministic `FreeM` algorithm (`main.tex:428, 1135-1156,
1206-1210`): uses precision `k = 1`, BSGS step `n* = ⌊√n⌋ + 1`, `W_1`-characteristic polynomial,
`χ_1` recovery for `a_1, …, a_r`, and the Garai–Papikian formula for `a_0`. -/
def frobCharpolyPrimeProg (φ : DrinfeldModule F L γ r) :
    FreeM (DrinfeldQuery F L γ r) F[X][X] := do
  let nStar := Nat.sqrt (Module.finrank F L) + 1
  let Abar ← bsgsFrobMatrixProg φ 1 nStar
  let P1 ← FreeM.lift (.charpolyWkMat 1 Abar)
  let Prec ← FreeM.lift (.recoverChiK 1 le_rfl P1)
  let a0 ← FreeM.lift (.frobConstantTerm φ)
  return (Prec - Polynomial.C (Prec.coeff 0) + Polynomial.C a0)

/-- Exact correctness of `frobCharpolyPrimeProg` in the prime-field case (`m = n`). -/
theorem eval_frobCharpolyPrimeProg (φ : DrinfeldModule F L γ r) (hprime : IsPrimeField F L γ) :
    (frobCharpolyPrimeProg φ).eval (honestOracle γ r) = drinfeldCharpoly φ (frobEnd φ) := by
  simp only [frobCharpolyPrimeProg, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure,
    eval_bsgsFrobMatrixProg, honestOracle]
  rw [charpoly_bsgsFrobMatrixWk φ 1 _]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  change (mapPolyLinear ((liftModFrakpPow γ 1).comp (chiK γ 1 le_rfl))
      (charpolyWk φ 1 (frobEnd φ)) -
    Polynomial.C ((mapPolyLinear ((liftModFrakpPow γ 1).comp (chiK γ 1 le_rfl))
      (charpolyWk φ 1 (frobEnd φ))).coeff 0) +
    Polynomial.C (Polynomial.C ((-1 : F) ^ (Module.finrank F L * (r + 1) + r) *
      (Algebra.norm F (φ.coeff r))⁻¹) * frakp F L γ)).coeff i =
    (drinfeldCharpoly φ (frobEnd φ)).coeff i
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C]
  cases i with
  | zero =>
    simp only [↓reduceIte, sub_self, zero_add]
    exact (drinfeldCharpoly_frob_coeff_zero_primeField φ hprime).symm
  | succ i' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, add_zero, coeff_mapPolyLinear,
      LinearMap.comp_apply]
    exact recover_frob_primeField_coeff φ hprime (i' + 1) (Nat.succ_pos _)

/-- **Theorem 1 (general case)** deterministic `FreeM` algorithm (`main.tex:430, 839-852,
1076-1156`): uses precision `k = ⌈(n + 1) / m⌉`, BSGS step `n* = ⌊√(n k)⌋ + 1`,
`W_k`-characteristic polynomial, and `χ_k` recovery. -/
def frobCharpolyGeneralProg (φ : DrinfeldModule F L γ r) :
    FreeM (DrinfeldQuery F L γ r) F[X][X] := do
  let n := Module.finrank F L
  let m := (frakp F L γ).natDegree
  let k := truncationPrecision n m
  let hk : 1 ≤ k := one_le_truncationPrecision n m (frakp_natDegree_pos γ)
  let nStar := Nat.sqrt (n * k) + 1
  let Abar ← bsgsFrobMatrixProg φ k nStar
  let Pk ← FreeM.lift (.charpolyWkMat k Abar)
  FreeM.lift (.recoverChiK k hk Pk)

/-- Exact correctness of `frobCharpolyGeneralProg` for every `m ∣ n`. -/
theorem eval_frobCharpolyGeneralProg (φ : DrinfeldModule F L γ r) :
    (frobCharpolyGeneralProg φ).eval (honestOracle γ r) = drinfeldCharpoly φ (frobEnd φ) := by
  simp only [frobCharpolyGeneralProg, FreeM.eval_bind, FreeM.eval_lift,
    eval_bsgsFrobMatrixProg, honestOracle]
  rw [charpoly_bsgsFrobMatrixWk φ _ _]
  have hdeg : skewNatDegree (frobEnd φ).1 = Module.finrank F L := by
    rw [frobEnd_val, skewNatDegree_tau_pow]
  have hcongr : ∀ {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂), k₁ = k₂ →
      mapPolyLinear ((liftModFrakpPow γ k₁).comp (chiK γ k₁ hk₁)) (charpolyWk φ k₁ (frobEnd φ)) =
      mapPolyLinear ((liftModFrakpPow γ k₂).comp (chiK γ k₂ hk₂)) (charpolyWk φ k₂ (frobEnd φ)) :=
    fun _ _ h => by subst h; rfl
  exact (hcongr _ _ (by rw [hdeg])).trans (recover_drinfeldCharpoly φ (frobEnd φ))

private theorem sqrt_succ_le_two_sqrt {a : ℕ} (ha : 1 ≤ a) :
    ((Nat.sqrt a + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (a : ℝ) := by
  have hsq : (Nat.sqrt a : ℝ) ≤ Real.sqrt (a : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le a
  have h1 : (1 : ℝ) ≤ Real.sqrt (a : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast ha
  push_cast
  linarith

private theorem div_sqrt_succ_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((n / (Nat.sqrt (n * k) + 1) : ℕ) : ℝ) * (k : ℝ) ≤ Real.sqrt ((n * k : ℕ) : ℝ) := by
  have hpos : 0 < Nat.sqrt (n * k) + 1 := Nat.succ_pos _
  have hgt : Real.sqrt ((n * k : ℕ) : ℝ) < ((Nat.sqrt (n * k) + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_lt' (Nat.cast_pos.mpr hpos), sq]
    exact_mod_cast Nat.lt_succ_sqrt (n * k)
  have hdiv : ((n / (Nat.sqrt (n * k) + 1) : ℕ) : ℝ) * ((Nat.sqrt (n * k) + 1 : ℕ) : ℝ) ≤
      (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self n (Nat.sqrt (n * k) + 1)
  have hsq_pos : 0 < Real.sqrt ((n * k : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hn hk))
  have hstep : ((n / (Nat.sqrt (n * k) + 1) : ℕ) : ℝ) * Real.sqrt ((n * k : ℕ) : ℝ) ≤
      (n : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (le_of_lt hgt) (Nat.cast_nonneg _)) hdiv
  have hmul : ((n / (Nat.sqrt (n * k) + 1) : ℕ) : ℝ) * (k : ℝ) *
      Real.sqrt ((n * k : ℕ) : ℝ) ≤ Real.sqrt ((n * k : ℕ) : ℝ) * Real.sqrt ((n * k : ℕ) : ℝ) := by
    conv_rhs => rw [Real.mul_self_sqrt (Nat.cast_nonneg _), Nat.cast_mul]
    calc ((n / (Nat.sqrt (n * k) + 1) : ℕ) : ℝ) * (k : ℝ) * Real.sqrt ((n * k : ℕ) : ℝ)
        = (((n / (Nat.sqrt (n * k) + 1) : ℕ) : ℝ) * Real.sqrt ((n * k : ℕ) : ℝ)) * (k : ℝ) := by
          ring
      _ ≤ (n : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_right hmul hsq_pos

private theorem rpow_le_rpow_of_one_le {r : ℕ} (hr : 1 ≤ r) {a b : ℝ} (hab : a ≤ b) :
    (r : ℝ) ^ a ≤ (r : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) hab

/-- **Theorem 1** (`theorem_mainresult`, `main.tex:422-433`):
For any rank-`r` Drinfeld module `φ` over `(L, γ)` (`n = [L : F]`, `m = deg 𝔭`, `q = |F|`) and
any Section 3 bit-cost model `M`:
1. In the prime-field case (`m = n`), `frobCharpolyPrimeProg φ` computes the Frobenius
   characteristic polynomial with bit complexity
   `≤ 12 * (r^ω √n · fieldCost(n, q) + frobPrecompCost(n, q))`
   (i.e. `(r^ω n^{1.5} log q + n log^2 q)^{1+o(1)}`).
2. In the general case (`m ∣ n`), `frobCharpolyGeneralProg φ` computes the Frobenius
   characteristic polynomial with bit complexity
   `≤ 20 * ((r^λ / m + r^ω / √m) * n · fieldCost(n, q) + frobPrecompCost(n, q))`
   (i.e. `((r^λ/m + r^ω/√m) n^2 log q + n log^2 q)^{1+o(1)}`). -/
theorem theorem_mainresult (φ : DrinfeldModule F L γ r) (M : BitCostModel) :
    let n := Module.finrank F L
    let m := (frakp F L γ).natDegree
    let q := Fintype.card F
    (IsPrimeField F L γ →
      (frobCharpolyPrimeProg φ).eval (honestOracle γ r) = drinfeldCharpoly φ (frobEnd φ) ∧
      (frobCharpolyPrimeProg φ).cost (honestOracle γ r) (queryBitWeight γ r M) ≤
        12 * ((r : ℝ) ^ M.omega * Real.sqrt (n : ℝ) * M.fieldCost n q +
          M.frobPrecompCost n q)) ∧
    ((frobCharpolyGeneralProg φ).eval (honestOracle γ r) = drinfeldCharpoly φ (frobEnd φ) ∧
     (frobCharpolyGeneralProg φ).cost (honestOracle γ r) (queryBitWeight γ r M) ≤
       20 * (((r : ℝ) ^ M.lam / (m : ℝ) + (r : ℝ) ^ M.omega / Real.sqrt (m : ℝ)) *
         (n : ℝ) * M.fieldCost n q + M.frobPrecompCost n q)) := by
  intro n m q
  have hn : 1 ≤ n := Module.finrank_pos
  have hm : 1 ≤ m := frakp_natDegree_pos γ
  have hr : 1 ≤ r := φ.rank_pos
  have hfc : 0 ≤ M.fieldCost n q := M.fieldCost_nonneg n q
  have hfp : 0 ≤ M.frobPrecompCost n q := M.frobPrecompCost_nonneg n q
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_om : (1 : ℝ) ≤ (r : ℝ) ^ M.omega := Real.one_le_rpow hr1 (by linarith [M.two_le_omega])
  have hr_2_om : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ M.omega := by
    have h2 : (r : ℝ) ^ (2 : ℝ) = (r : ℝ) ^ 2 := by norm_cast
    rw [← h2]
    exact rpow_le_rpow_of_one_le hr M.two_le_omega
  have hr_1_om : (r : ℝ) ≤ (r : ℝ) ^ M.omega := by
    conv_lhs => rw [← Real.rpow_one (r : ℝ)]
    exact rpow_le_rpow_of_one_le hr (by linarith [M.two_le_omega])
  have hr_om_lam : (r : ℝ) ^ M.omega ≤ (r : ℝ) ^ M.lam := rpow_le_rpow_of_one_le hr M.omega_le_lam
  constructor
  · intro hprime
    refine ⟨eval_frobCharpolyPrimeProg φ hprime, ?_⟩
    simp only [frobCharpolyPrimeProg, FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure,
      cost_bsgsFrobMatrixProg, queryBitWeight, ↓reduceIte, Nat.cast_one, mul_one, add_zero]
    let nStar := Nat.sqrt n + 1
    have hns_le : (nStar : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := sqrt_succ_le_two_sqrt hn
    have hmod_le : ((n % nStar : ℕ) : ℝ) ≤ (nStar : ℝ) := by
      exact_mod_cast le_of_lt (Nat.mod_lt n (Nat.succ_pos _))
    have hdiv_le : ((n / nStar : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h := div_sqrt_succ_le hn le_rfl
      simpa only [mul_one, Nat.cast_one, nStar] using h
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; exact_mod_cast hn
    have hcoeff : (r : ℝ) ^ M.omega * (nStar : ℝ) + (r : ℝ) ^ M.omega * ((n % nStar : ℕ) : ℝ) +
        (r : ℝ) ^ 2 * ((nStar : ℝ) + 1 * ((n / nStar : ℕ) : ℝ)) +
        (((n / nStar : ℕ) : ℝ) + 1) * (r : ℝ) ^ M.omega * 1 +
        (r : ℝ) ^ M.omega + (r : ℝ) + 1 ≤
        12 * ((r : ℝ) ^ M.omega * Real.sqrt (n : ℝ)) := by
      have h1 : (r : ℝ) ^ M.omega * (nStar : ℝ) ≤ 2 * ((r : ℝ) ^ M.omega * Real.sqrt (n : ℝ)) := by
        nlinarith
      have h2 : (r : ℝ) ^ M.omega * ((n % nStar : ℕ) : ℝ) ≤
          2 * ((r : ℝ) ^ M.omega * Real.sqrt (n : ℝ)) := by
        nlinarith
      have h3 : (r : ℝ) ^ 2 * ((nStar : ℝ) + 1 * ((n / nStar : ℕ) : ℝ)) ≤
          3 * ((r : ℝ) ^ M.omega * Real.sqrt (n : ℝ)) := by
        have hsum : (nStar : ℝ) + 1 * ((n / nStar : ℕ) : ℝ) ≤ 3 * Real.sqrt (n : ℝ) := by linarith
        calc (r : ℝ) ^ 2 * ((nStar : ℝ) + 1 * ((n / nStar : ℕ) : ℝ))
            ≤ (r : ℝ) ^ M.omega * (3 * Real.sqrt (n : ℝ)) :=
              mul_le_mul hr_2_om hsum (by positivity) (by linarith)
          _ = 3 * ((r : ℝ) ^ M.omega * Real.sqrt (n : ℝ)) := by ring
      have h4 : (((n / nStar : ℕ) : ℝ) + 1) * (r : ℝ) ^ M.omega * 1 ≤
          2 * ((r : ℝ) ^ M.omega * Real.sqrt (n : ℝ)) := by
        nlinarith
      have h5 : (r : ℝ) ^ M.omega ≤ (r : ℝ) ^ M.omega * Real.sqrt (n : ℝ) := by nlinarith
      have h6 : (r : ℝ) ≤ (r : ℝ) ^ M.omega * Real.sqrt (n : ℝ) := by nlinarith
      have h7 : (1 : ℝ) ≤ (r : ℝ) ^ M.omega * Real.sqrt (n : ℝ) := by nlinarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hfc
    linarith
  · refine ⟨eval_frobCharpolyGeneralProg φ, ?_⟩
    simp only [frobCharpolyGeneralProg, FreeM.cost_bind, FreeM.cost_lift,
      cost_bsgsFrobMatrixProg, queryBitWeight]
    let k := truncationPrecision n m
    have hk : 1 ≤ k := one_le_truncationPrecision n m hm
    have hk_le : (k : ℝ) ≤ 2 * ((n : ℝ) / (m : ℝ)) := by
      have hm_dvd : m ∣ n := frakp_natDegree_dvd_finrank γ
      have hq_pos : 1 ≤ n / m := Nat.div_pos (Nat.le_of_dvd hn hm_dvd) hm
      have hk_nat : k = n / m + 1 := by
        dsimp only [k]
        rw [truncationPrecision_eq, Nat.add_div_right _ hm]
      have hk_le2 : k ≤ 2 * (n / m) := by omega
      have hreal : (k : ℝ) ≤ 2 * ((n / m : ℕ) : ℝ) := by exact_mod_cast hk_le2
      have hdiv_eq : ((n / m : ℕ) : ℝ) = (n : ℝ) / (m : ℝ) := by
        rw [Nat.cast_div hm_dvd (Nat.cast_ne_zero.mpr (by omega))]
      rwa [hdiv_eq] at hreal
    let nStar := Nat.sqrt (n * k) + 1
    have hnk : 1 ≤ n * k := Nat.mul_pos hn hk
    have hns_le : (nStar : ℝ) ≤ 2 * Real.sqrt ((n * k : ℕ) : ℝ) := sqrt_succ_le_two_sqrt hnk
    have hmod_le : ((n % nStar : ℕ) : ℝ) ≤ (nStar : ℝ) := by
      exact_mod_cast le_of_lt (Nat.mod_lt n (Nat.succ_pos _))
    have hdiv_k_le : ((n / nStar : ℕ) : ℝ) * (k : ℝ) ≤ Real.sqrt ((n * k : ℕ) : ℝ) :=
      div_sqrt_succ_le hn hk
    have hsq_nk_le : Real.sqrt ((n * k : ℕ) : ℝ) ≤ 2 * ((n : ℝ) / Real.sqrt (m : ℝ)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hsq_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hm_pos), Nat.cast_mul]
      calc (n : ℝ) * (k : ℝ) ≤ (n : ℝ) * (2 * ((n : ℝ) / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg _)
        _ = 2 * ((n : ℝ) ^ 2 / (m : ℝ)) := by ring
        _ ≤ 4 * ((n : ℝ) ^ 2 / (m : ℝ)) := by
            have : 0 ≤ (n : ℝ) ^ 2 / (m : ℝ) := by positivity
            linarith
        _ = 2 ^ 2 * ((n : ℝ) ^ 2 / (m : ℝ)) := by ring
    have hchar_exp : (r : ℝ) ^ (if k = 1 then M.omega else M.lam) ≤ (r : ℝ) ^ M.lam := by
      split_ifs
      · exact hr_om_lam
      · exact le_rfl
    have hcoeff : (r : ℝ) ^ M.omega * (nStar : ℝ) + (r : ℝ) ^ M.omega * ((n % nStar : ℕ) : ℝ) +
        (r : ℝ) ^ 2 * ((nStar : ℝ) + (k : ℝ) * ((n / nStar : ℕ) : ℝ)) +
        (((n / nStar : ℕ) : ℝ) + 1) * (r : ℝ) ^ M.omega * (k : ℝ) +
        (r : ℝ) ^ (if k = 1 then M.omega else M.lam) * (k : ℝ) + (r : ℝ) * (k : ℝ) ≤
        20 * (((r : ℝ) ^ M.lam / (m : ℝ) + (r : ℝ) ^ M.omega / Real.sqrt (m : ℝ)) * (n : ℝ)) := by
      have hrom_pos : 0 ≤ (r : ℝ) ^ M.omega := by linarith
      have hrlam_pos : 0 ≤ (r : ℝ) ^ M.lam := by linarith
      have hns_bound : (nStar : ℝ) ≤ 4 * ((n : ℝ) / Real.sqrt (m : ℝ)) := by linarith
      have h1 : (r : ℝ) ^ M.omega * (nStar : ℝ) ≤
          4 * ((r : ℝ) ^ M.omega / Real.sqrt (m : ℝ) * (n : ℝ)) := by
        calc (r : ℝ) ^ M.omega * (nStar : ℝ)
            ≤ (r : ℝ) ^ M.omega * (4 * ((n : ℝ) / Real.sqrt (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hns_bound hrom_pos
          _ = 4 * ((r : ℝ) ^ M.omega / Real.sqrt (m : ℝ) * (n : ℝ)) := by ring
      have h2 : (r : ℝ) ^ M.omega * ((n % nStar : ℕ) : ℝ) ≤
          4 * ((r : ℝ) ^ M.omega / Real.sqrt (m : ℝ) * (n : ℝ)) := by
        calc (r : ℝ) ^ M.omega * ((n % nStar : ℕ) : ℝ)
            ≤ (r : ℝ) ^ M.omega * (nStar : ℝ) := mul_le_mul_of_nonneg_left hmod_le hrom_pos
          _ ≤ 4 * ((r : ℝ) ^ M.omega / Real.sqrt (m : ℝ) * (n : ℝ)) := h1
      have h3 : (r : ℝ) ^ 2 * ((nStar : ℝ) + (k : ℝ) * ((n / nStar : ℕ) : ℝ)) ≤
          6 * ((r : ℝ) ^ M.omega / Real.sqrt (m : ℝ) * (n : ℝ)) := by
        have hsum : (nStar : ℝ) + (k : ℝ) * ((n / nStar : ℕ) : ℝ) ≤
            6 * ((n : ℝ) / Real.sqrt (m : ℝ)) := by
          have hdk : (k : ℝ) * ((n / nStar : ℕ) : ℝ) ≤ 2 * ((n : ℝ) / Real.sqrt (m : ℝ)) := by
            linarith [mul_comm (k : ℝ) ((n / nStar : ℕ) : ℝ)]
          linarith
        calc (r : ℝ) ^ 2 * ((nStar : ℝ) + (k : ℝ) * ((n / nStar : ℕ) : ℝ))
            ≤ (r : ℝ) ^ M.omega * (6 * ((n : ℝ) / Real.sqrt (m : ℝ))) :=
              mul_le_mul hr_2_om hsum (by positivity) hrom_pos
          _ = 6 * ((r : ℝ) ^ M.omega / Real.sqrt (m : ℝ) * (n : ℝ)) := by ring
      have h4a : ((n / nStar : ℕ) : ℝ) * (r : ℝ) ^ M.omega * (k : ℝ) ≤
          2 * ((r : ℝ) ^ M.omega / Real.sqrt (m : ℝ) * (n : ℝ)) := by
        calc ((n / nStar : ℕ) : ℝ) * (r : ℝ) ^ M.omega * (k : ℝ)
            = (r : ℝ) ^ M.omega * (((n / nStar : ℕ) : ℝ) * (k : ℝ)) := by ring
          _ ≤ (r : ℝ) ^ M.omega * (2 * ((n : ℝ) / Real.sqrt (m : ℝ))) :=
              mul_le_mul_of_nonneg_left (le_trans hdiv_k_le hsq_nk_le) hrom_pos
          _ = 2 * ((r : ℝ) ^ M.omega / Real.sqrt (m : ℝ) * (n : ℝ)) := by ring
      have h4b : (r : ℝ) ^ M.omega * (k : ℝ) ≤ 2 * ((r : ℝ) ^ M.lam / (m : ℝ) * (n : ℝ)) := by
        calc (r : ℝ) ^ M.omega * (k : ℝ)
            ≤ (r : ℝ) ^ M.lam * (2 * ((n : ℝ) / (m : ℝ))) :=
              mul_le_mul hr_om_lam hk_le (Nat.cast_nonneg _) hrlam_pos
          _ = 2 * ((r : ℝ) ^ M.lam / (m : ℝ) * (n : ℝ)) := by ring
      have h5 : (r : ℝ) ^ (if k = 1 then M.omega else M.lam) * (k : ℝ) ≤
          2 * ((r : ℝ) ^ M.lam / (m : ℝ) * (n : ℝ)) := by
        calc (r : ℝ) ^ (if k = 1 then M.omega else M.lam) * (k : ℝ)
            ≤ (r : ℝ) ^ M.lam * (2 * ((n : ℝ) / (m : ℝ))) :=
              mul_le_mul hchar_exp hk_le (Nat.cast_nonneg _) hrlam_pos
          _ = 2 * ((r : ℝ) ^ M.lam / (m : ℝ) * (n : ℝ)) := by ring
      have h6 : (r : ℝ) * (k : ℝ) ≤ 2 * ((r : ℝ) ^ M.lam / (m : ℝ) * (n : ℝ)) := by
        calc (r : ℝ) * (k : ℝ)
            ≤ (r : ℝ) ^ M.lam * (2 * ((n : ℝ) / (m : ℝ))) :=
              mul_le_mul (le_trans hr_1_om hr_om_lam) hk_le (Nat.cast_nonneg _) hrlam_pos
          _ = 2 * ((r : ℝ) ^ M.lam / (m : ℝ) * (n : ℝ)) := by ring
      have hnonneg_lam : 0 ≤ (r : ℝ) ^ M.lam / (m : ℝ) * (n : ℝ) := by positivity
      have hnonneg_om : 0 ≤ (r : ℝ) ^ M.omega / Real.sqrt (m : ℝ) * (n : ℝ) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hfc
    linarith

end Theorem1Frobenius

section Theorem2GeneralEndomorphism

universe u

variable {F L : Type u} [Field F] [Fintype F] [Field L] [Algebra F L] [FiniteDimensional F L]
variable {γ : F[X] →ₐ[F] L} {r : ℕ}

private theorem truncationPrecision_cast_le (d m : ℕ) (hm : 1 ≤ m) :
    (truncationPrecision d m : ℝ) ≤ ((d : ℝ) + (m : ℝ)) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [le_div_iff₀ hm_pos]
  have hnat : truncationPrecision d m * m ≤ d + m := by
    rw [truncationPrecision_eq]
    exact Nat.div_mul_le_self (d + m) m
  exact_mod_cast hnat

/-! ### Program 2A-0: Degree-0 (Scalar) Endomorphism Fast Path -/

/-- Compute the `r` diagonal Frobenius shifts `u_0^{[1]}, …, u_0^{[r]}` via `fieldFrob`. -/
def diagFrobProg (c : L) : (s : ℕ) → FreeM (DrinfeldQuery F L γ r) (Fin s → L)
  | 0 => pure Fin.elim0
  | s + 1 => do
      let prev ← diagFrobProg c s
      let cur ← FreeM.lift (.fieldFrob ((s + 1 : ℕ) : ℤ) c)
      return fun i => if h : i.1 < s then prev ⟨i.1, h⟩ else cur

theorem eval_diagFrobProg (c : L) (s : ℕ) :
    (diagFrobProg (F := F) (L := L) (γ := γ) (r := r) c s).eval (honestOracle γ r) =
      fun i : Fin s => frobZPow F L ((i.1 + 1 : ℕ) : ℤ) c := by
  induction s with
  | zero => funext i; exact Fin.elim0 i
  | succ s ih =>
    simp only [diagFrobProg, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, ih, honestOracle]
    funext i
    split_ifs with h
    · rfl
    · have hi : i.1 = s := by omega
      rw [hi]

theorem cost_diagFrobProg (M : BitCostModel) (c : L) (s : ℕ) :
    (diagFrobProg (F := F) (L := L) (γ := γ) (r := r) c s).cost
        (honestOracle γ r) (queryBitWeight γ r M) =
      (s : ℝ) * M.fieldCost (Module.finrank F L) (Fintype.card F) := by
  induction s with
  | zero => simp [diagFrobProg]
  | succ s ih =>
    simp only [diagFrobProg, FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure, ih,
      queryBitWeight, Nat.cast_add, Nat.cast_one, add_zero]
    ring

/-- Deterministic program for degree-0 endomorphisms (`u = c ∈ L`), computing the diagonal
endomorphism matrix over `W_1` directly. -/
def endoCharpolyDiagProg (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    FreeM (DrinfeldQuery F L γ r) F[X][X] := do
  let _ ← FreeM.lift (.frobPrecomp : DrinfeldQuery F L γ r PUnit.{u + 1})
  let m := (frakp F L γ).natDegree
  let k := truncationPrecision (skewNatDegree u.1) m
  let hk : 1 ≤ k := one_le_truncationPrecision (skewNatDegree u.1) m (frakp_natDegree_pos γ)
  let vals ← diagFrobProg (F := F) (L := L) (γ := γ) (r := r) (u.1.coeff 0) r
  let matWk : Matrix (Fin r) (Fin r) (TruncRing γ k) :=
    Matrix.of fun l i =>
      if l = i then Ideal.Quotient.mk (crysIdeal γ ^ k) (Polynomial.C (vals i)) else 0
  let Pk ← FreeM.lift (.charpolyWkMat k matWk)
  FreeM.lift (.recoverChiK k hk Pk)

omit [FiniteDimensional F L] in
private theorem charpoly_map_endoMatrix (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ)
    (k : ℕ) :
    ((endoMatrix φ u).map (Ideal.Quotient.mk (crysIdeal γ ^ k))).charpoly =
      charpolyWk φ k u := by
  rw [charpolyWk_eq_map_charpolyLPoly, charpolyLPoly_eq, Matrix.charpoly, Matrix.charpoly]
  change ((endoMatrix φ u).map (Ideal.Quotient.mk (crysIdeal γ ^ k))).charmatrix.det =
    (Polynomial.mapRingHom (Ideal.Quotient.mk (crysIdeal γ ^ k)))
      (endoMatrix φ u).charmatrix.det
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases hij : i = j <;> simp [hij]

theorem eval_endoCharpolyDiagProg (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ)
    (hdeg0 : skewNatDegree u.1 = 0) :
    (endoCharpolyDiagProg φ u).eval (honestOracle γ r) = drinfeldCharpoly φ u := by
  simp only [endoCharpolyDiagProg, FreeM.eval_bind, FreeM.eval_lift, eval_diagFrobProg,
    honestOracle]
  let k := truncationPrecision (skewNatDegree u.1) (frakp F L γ).natDegree
  have hmat : (Matrix.of fun l i : Fin r =>
      if l = i then Ideal.Quotient.mk (crysIdeal γ ^ k)
        (Polynomial.C (frobZPow F L ((i.1 + 1 : ℕ) : ℤ) (u.1.coeff 0)))
      else 0) = (endoMatrix φ u).map (Ideal.Quotient.mk (crysIdeal γ ^ k)) := by
    apply Matrix.ext
    intro l i
    simp only [Matrix.of_apply, Matrix.map_apply, endoMatrix_eq_sum_kappa, hdeg0, zero_add,
      Finset.sum_range_one, map_mul]
    rw [kappa_congr φ (a := i.1 + 1 + 0) (b := i.1 + 1) (by omega) (Nat.succ_pos _) (add_zero _) l,
      kappa_basis]
    by_cases hli : l = i
    · subst hli; simp
    · simp [hli]
  rw [hmat, charpoly_map_endoMatrix]
  exact recover_drinfeldCharpoly φ u

/-! ### Program 2A-1: Step-by-Step Companion Recurrence + Banded Product (`O(d r^2 k)`) -/

/-- Compute `s + 1` successive companion blocks `X_0, …, X_s` over `W_k` via `s` calls to
`stepRecWk`. -/
def stepRecListProg (φ : DrinfeldModule F L γ r) (k : ℕ) :
    (s : ℕ) → FreeM (DrinfeldQuery F L γ r) (Fin (s + 1) → Matrix (Fin r) (Fin r) (TruncRing γ k))
  | 0 => pure (fun _ => (reversalMatrix L[X] r).map (Ideal.Quotient.mk (crysIdeal γ ^ k)))
  | s + 1 => do
      let prev ← stepRecListProg φ k s
      let next ← FreeM.lift (.stepRecWk k
        ((companionMat φ ((s + 1 : ℕ) : ℤ)).map (Ideal.Quotient.mk (crysIdeal γ ^ k)))
        (prev ⟨s, Nat.lt_succ_self s⟩))
      return fun idx => if h : idx.1 < s + 1 then prev ⟨idx.1, h⟩ else next

theorem eval_stepRecListProg (φ : DrinfeldModule F L γ r) (k s : ℕ) :
    (stepRecListProg φ k s).eval (honestOracle γ r) =
      fun idx : Fin (s + 1) =>
        (kappaBlock φ (idx.1 + 1) (Nat.succ_pos _)).map
          (Ideal.Quotient.mk (crysIdeal γ ^ k)) := by
  induction s with
  | zero =>
    funext idx
    simp only [stepRecListProg, FreeM.eval_pure]
    congr 1
    rw [kappaBlock_congr φ (a := idx.1 + 1) (b := 1) (Nat.succ_pos _) le_rfl (by omega),
      kappaBlock_one]
  | succ s ih =>
    simp only [stepRecListProg, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, ih, honestOracle]
    funext idx
    split_ifs with h
    · rfl
    · rw [kappaBlock_congr φ (a := idx.1 + 1) (b := s + 1 + 1) (Nat.succ_pos _) (Nat.succ_pos _)
        (by omega), ← Matrix.map_mul, ← kappaBlock_succ φ (s + 1) (Nat.succ_pos _)]

theorem cost_stepRecListProg (φ : DrinfeldModule F L γ r) (M : BitCostModel) (k s : ℕ) :
    (stepRecListProg φ k s).cost (honestOracle γ r) (queryBitWeight γ r M) =
      (s : ℝ) * ((r : ℝ) ^ 2 * (k : ℝ) * M.fieldCost (Module.finrank F L) (Fintype.card F)) := by
  induction s with
  | zero => simp [stepRecListProg]
  | succ s ih =>
    simp only [stepRecListProg, FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure, ih,
      queryBitWeight, Nat.cast_add, Nat.cast_one, add_zero]
    ring

/-- Deterministic step-by-step recurrence program achieving `O(d r^2 k + r^λ k)` ops in `L`. -/
def endoCharpolyRecStepProg (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    FreeM (DrinfeldQuery F L γ r) F[X][X] := do
  let _ ← FreeM.lift (.frobPrecomp : DrinfeldQuery F L γ r PUnit.{u + 1})
  let d := skewNatDegree u.1
  let m := (frakp F L γ).natDegree
  let k := truncationPrecision d m
  let hk : 1 ≤ k := one_le_truncationPrecision d m (frakp_natDegree_pos γ)
  let blocks ← stepRecListProg φ k d
  let Kmat : Matrix (Fin (d + r)) (Fin r) (TruncRing γ k) :=
    Matrix.of fun t l =>
      if h : t.1 < r then
        blocks ⟨0, Nat.succ_pos d⟩ ⟨r - 1 - t.1, by omega⟩ l
      else
        blocks ⟨t.1 + 1 - r, by omega⟩ ⟨0, φ.rank_pos⟩ l
  let Amat := (endoBandedMat φ u).map (Ideal.Quotient.mk (crysIdeal γ ^ k))
  let Mtrans ← FreeM.lift (.bandedMulSmallWk k d Amat Kmat)
  let Pk ← FreeM.lift (.charpolyWkMat k Mtrans)
  FreeM.lift (.recoverChiK k hk Pk)

omit [FiniteDimensional F L] in
private theorem charpoly_transpose_map_endoMatrix (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ)
    (k : ℕ) :
    (((endoMatrix φ u).transpose).map (Ideal.Quotient.mk (crysIdeal γ ^ k))).charpoly =
      charpolyWk φ k u := by
  have htr : ((endoMatrix φ u).transpose).map (Ideal.Quotient.mk (crysIdeal γ ^ k)) =
      ((endoMatrix φ u).map (Ideal.Quotient.mk (crysIdeal γ ^ k))).transpose := rfl
  rw [htr, Matrix.charpoly_transpose, charpoly_map_endoMatrix]

theorem eval_endoCharpolyRecStepProg (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    (endoCharpolyRecStepProg φ u).eval (honestOracle γ r) = drinfeldCharpoly φ u := by
  simp only [endoCharpolyRecStepProg, FreeM.eval_bind, FreeM.eval_lift, eval_stepRecListProg,
    honestOracle]
  let d := skewNatDegree u.1
  let k := truncationPrecision d (frakp F L γ).natDegree
  have hK : (Matrix.of fun (t : Fin (d + r)) (l : Fin r) =>
      if h : t.1 < r then
        ((kappaBlock φ (0 + 1) (Nat.succ_pos _)).map (Ideal.Quotient.mk (crysIdeal γ ^ k)))
          ⟨r - 1 - t.1, by omega⟩ l
      else
        ((kappaBlock φ (t.1 + 1 - r + 1) (Nat.succ_pos _)).map
          (Ideal.Quotient.mk (crysIdeal γ ^ k))) ⟨0, φ.rank_pos⟩ l) =
      (Matrix.of fun (t : Fin (d + r)) (l : Fin r) =>
        kappa φ (t.1 + 1) (Nat.succ_pos _) l).map (Ideal.Quotient.mk (crysIdeal γ ^ k)) := by
    apply Matrix.ext
    intro t l
    simp only [Matrix.of_apply, Matrix.map_apply]
    split_ifs with h
    · rw [kappaBlock_apply]
      congr 1
      exact kappa_congr φ _ _ (by dsimp only; omega) l
    · rw [kappaBlock_apply]
      congr 1
      exact kappa_congr φ _ _ (by dsimp only; omega) l
  rw [hK, ← Matrix.map_mul, ← endoMatrix_transpose_eq_banded_mul,
    charpoly_transpose_map_endoMatrix]
  exact recover_drinfeldCharpoly φ u

/-! ### Program 2A-2: Block Lower-Triangular `r`-Step Recurrence + Fast MatMul -/

/-- Compute `b + 1` consecutive `r × r` blocks `B_0, …, B_b` of rows `κ_{j r + 1}, …, κ_{j r + r}`
over `W_k` via `b` calls to `matTriSolveWk`. -/
def blockRecListProg (φ : DrinfeldModule F L γ r) (k : ℕ) :
    (b : ℕ) → FreeM (DrinfeldQuery F L γ r) (Fin (b + 1) → Matrix (Fin r) (Fin r) (TruncRing γ k))
  | 0 => pure (fun _ => 1)
  | b + 1 => do
      let prev ← blockRecListProg φ k b
      let t := b * r + 1
      let next ← FreeM.lift (.matTriSolveWk k
        ((blockRecLower φ t).map (Ideal.Quotient.mk (crysIdeal γ ^ k)))
        ((blockRecUpper φ t).map (Ideal.Quotient.mk (crysIdeal γ ^ k)))
        (prev ⟨b, Nat.lt_succ_self b⟩))
      return fun idx => if h : idx.1 < b + 1 then prev ⟨idx.1, h⟩ else next

theorem eval_blockRecListProg (φ : DrinfeldModule F L γ r) (k b : ℕ) :
    (blockRecListProg φ k b).eval (honestOracle γ r) =
      fun idx : Fin (b + 1) =>
        (Matrix.of fun i j : Fin r => kappa φ (idx.1 * r + 1 + i.1) (by omega) j).map
          (Ideal.Quotient.mk (crysIdeal γ ^ k)) := by
  induction b with
  | zero =>
    funext idx
    apply Matrix.ext
    intro i j
    have h0 : idx.1 = 0 := by omega
    simp only [blockRecListProg, FreeM.eval_pure, Matrix.map_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [kappa_congr φ (a := idx.1 * r + 1 + i.1) (b := i.1 + 1) (by omega) (Nat.succ_pos _)
      (by rw [h0]; omega) j, kappa_basis]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  | succ b ih =>
    simp only [blockRecListProg, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, ih,
      honestOracle]
    funext idx
    split_ifs with h
    · rfl
    · have hi : idx.1 = b + 1 := by omega
      let t := b * r + 1
      let mk := Ideal.Quotient.mk (crysIdeal γ ^ k)
      let Lmat := (blockRecLower φ t).map mk
      let Umat := (blockRecUpper φ t).map mk
      let Xmat := (Matrix.of fun i j : Fin r => kappa φ (t + i.1) (by omega) j).map mk
      let Ymat := (Matrix.of fun i j : Fin r => kappa φ (t + r + i.1) (by omega) j).map mk
      have hrec : Lmat * Ymat = Umat * Xmat := by
        dsimp only [Lmat, Umat, Xmat, Ymat]
        rw [← Matrix.map_mul, ← Matrix.map_mul, blockRecurrence_eq φ t (Nat.succ_pos _)]
      have hdet : Lmat.det = 1 := by
        dsimp only [Lmat]
        change (mk.mapMatrix (blockRecLower φ t)).det = 1
        rw [← RingHom.map_det, det_blockRecLower, map_one]
      have hsolve : Lmat.adjugate * (Umat * Xmat) = Ymat := by
        rw [← hrec, ← Matrix.mul_assoc, Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
      have hY : Ymat = (Matrix.of fun i j : Fin r =>
          kappa φ (idx.1 * r + 1 + i.1) (by omega) j).map mk := by
        apply Matrix.ext
        intro i j
        simp only [Ymat, Matrix.map_apply, Matrix.of_apply, t]
        congr 1
        exact kappa_congr φ _ _ (by rw [hi]; ring) j
      exact hsolve.trans hY

theorem cost_blockRecListProg (φ : DrinfeldModule F L γ r) (M : BitCostModel) (k b : ℕ) :
    (blockRecListProg φ k b).cost (honestOracle γ r) (queryBitWeight γ r M) =
      (b : ℝ) * ((r : ℝ) ^ M.omega * (k : ℝ) *
        M.fieldCost (Module.finrank F L) (Fintype.card F)) := by
  induction b with
  | zero => simp [blockRecListProg]
  | succ b ih =>
    simp only [blockRecListProg, FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure, ih,
      queryBitWeight, Nat.cast_add, Nat.cast_one, add_zero]
    ring

/-- Sum `m` square `r × r` matrix products over `W_k` using `m` calls to `matMulWk`. -/
def blockSumMulProg (k : ℕ) :
    (m : ℕ) →
    (Fin m → Matrix (Fin r) (Fin r) (TruncRing γ k)) →
    (Fin m → Matrix (Fin r) (Fin r) (TruncRing γ k)) →
    FreeM (DrinfeldQuery F L γ r) (Matrix (Fin r) (Fin r) (TruncRing γ k))
  | 0, _, _ => pure 0
  | m + 1, A, B => do
      let rest ← blockSumMulProg k m (fun i => A i.castSucc) (fun i => B i.castSucc)
      let term ← FreeM.lift (.matMulWk k (A (Fin.last m)) (B (Fin.last m)))
      return rest + term

theorem eval_blockSumMulProg (k m : ℕ)
    (A B : Fin m → Matrix (Fin r) (Fin r) (TruncRing γ k)) :
    (blockSumMulProg (F := F) (L := L) (γ := γ) (r := r) k m A B).eval (honestOracle γ r) =
      ∑ j : Fin m, A j * B j := by
  induction m with
  | zero => simp [blockSumMulProg]
  | succ m ih =>
    simp only [blockSumMulProg, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, ih,
      honestOracle, Fin.sum_univ_castSucc]

theorem cost_blockSumMulProg (M : BitCostModel) (k m : ℕ)
    (A B : Fin m → Matrix (Fin r) (Fin r) (TruncRing γ k)) :
    (blockSumMulProg (F := F) (L := L) (γ := γ) (r := r) k m A B).cost
        (honestOracle γ r) (queryBitWeight γ r M) =
      (m : ℝ) * ((r : ℝ) ^ M.omega * (k : ℝ) *
        M.fieldCost (Module.finrank F L) (Fintype.card F)) := by
  induction m with
  | zero => simp [blockSumMulProg]
  | succ m ih =>
    simp only [blockSumMulProg, FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure, ih,
      queryBitWeight, Nat.cast_add, Nat.cast_one, add_zero]
    ring

/-- Deterministic block-triangular recurrence + block-matmul program achieving
`O((d + r) r^{ω - 1} k + r^λ k)` ops in `L`. -/
def endoCharpolyRecBlockProg (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    FreeM (DrinfeldQuery F L γ r) F[X][X] := do
  let _ ← FreeM.lift (.frobPrecomp : DrinfeldQuery F L γ r PUnit.{u + 1})
  let d := skewNatDegree u.1
  let m := (frakp F L γ).natDegree
  let k := truncationPrecision d m
  let hk : 1 ≤ k := one_le_truncationPrecision d m (frakp_natDegree_pos γ)
  let b := (d + r - 1) / r
  let Bblocks ← blockRecListProg φ k b
  let Ablocks : Fin (b + 1) → Matrix (Fin r) (Fin r) (TruncRing γ k) :=
    fun j => Matrix.of fun i s =>
      if h : j.1 * r + s.1 < d + r then
        Ideal.Quotient.mk (crysIdeal γ ^ k) (endoBandedMat φ u i ⟨j.1 * r + s.1, h⟩)
      else 0
  let Mtrans ← blockSumMulProg k (b + 1) Ablocks Bblocks
  let Pk ← FreeM.lift (.charpolyWkMat k Mtrans)
  FreeM.lift (.recoverChiK k hk Pk)

theorem eval_endoCharpolyRecBlockProg (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    (endoCharpolyRecBlockProg φ u).eval (honestOracle γ r) = drinfeldCharpoly φ u := by
  simp only [endoCharpolyRecBlockProg, FreeM.eval_bind, FreeM.eval_lift, eval_blockRecListProg,
    eval_blockSumMulProg, honestOracle]
  let d := skewNatDegree u.1
  let k := truncationPrecision d (frakp F L γ).natDegree
  let b := (d + r - 1) / r
  let mk := Ideal.Quotient.mk (crysIdeal γ ^ k)
  have hcov : d + r ≤ (b + 1) * r := by
    have hrem : (d + r - 1) % r < r := Nat.mod_lt _ φ.rank_pos
    have hdiv := Nat.div_add_mod (d + r - 1) r
    have hbm : b * r + (d + r - 1) % r = d + r - 1 := by
      dsimp only [b]; rw [mul_comm]; exact hdiv
    have hr : 1 ≤ r := φ.rank_pos
    have : (b + 1) * r = b * r + r := by ring
    omega
  have hsum_eq : (∑ j : Fin (b + 1),
      (Matrix.of fun i s : Fin r =>
        if h : j.1 * r + s.1 < d + r then mk (endoBandedMat φ u i ⟨j.1 * r + s.1, h⟩) else 0) *
      (Matrix.of fun i l : Fin r => kappa φ (j.1 * r + 1 + i.1) (by omega) l).map mk) =
      ((endoMatrix φ u).transpose).map mk := by
    rw [endoMatrix_transpose_eq_banded_mul, Matrix.map_mul]
    apply Matrix.ext
    intro i l
    rw [Matrix.sum_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
    rw [← Finset.sum_product']
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ)
      (fun p : Fin (b + 1) × Fin r => p.1.1 * r + p.2.1 < d + r)]
    have hzero : (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin (b + 1) × Fin r => ¬(p.1.1 * r + p.2.1 < d + r)),
        (if h : p.1.1 * r + p.2.1 < d + r then
          mk (endoBandedMat φ u i ⟨p.1.1 * r + p.2.1, h⟩) else 0) *
          mk (kappa φ (p.1.1 * r + 1 + p.2.1) (by omega) l)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot := (Finset.mem_filter.mp hp).2
      simp [hnot]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun p hp => ⟨p.1.1 * r + p.2.1, (Finset.mem_filter.mp hp).2⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      have hv : p₁.1.1 * r + p₁.2.1 = p₂.1.1 * r + p₂.2.1 := congrArg Fin.val h
      have hq : p₁.1.1 = p₂.1.1 := by
        have h1 := Nat.div_eq_of_lt_le (by omega : p₁.1.1 * r ≤ p₁.1.1 * r + p₁.2.1)
          (by have := p₁.2.2; nlinarith : p₁.1.1 * r + p₁.2.1 < (p₁.1.1 + 1) * r)
        have h2 := Nat.div_eq_of_lt_le (by omega : p₂.1.1 * r ≤ p₂.1.1 * r + p₂.2.1)
          (by have := p₂.2.2; nlinarith : p₂.1.1 * r + p₂.2.1 < (p₂.1.1 + 1) * r)
        rw [hv] at h1; omega
      have hr : p₁.2.1 = p₂.2.1 := by rw [hq] at hv; omega
      exact Prod.ext (Fin.ext hq) (Fin.ext hr)
    · intro t _
      have hq_lt : t.1 / r < b + 1 := by
        have hlt : t.1 < (b + 1) * r := lt_of_lt_of_le t.2 hcov
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      refine ⟨(⟨t.1 / r, hq_lt⟩, ⟨t.1 % r, Nat.mod_lt t.1 φ.rank_pos⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        have hdm : t.1 / r * r + t.1 % r = t.1 := by
          rw [mul_comm]; exact Nat.div_add_mod t.1 r
        rw [hdm]; exact t.2
      · apply Fin.ext
        dsimp only
        rw [mul_comm]; exact Nat.div_add_mod t.1 r
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      simp only [hlt, ↓reduceDIte]
      congr 2
      exact kappa_congr φ _ _ (by ring) l
  rw [hsum_eq, charpoly_transpose_map_endoMatrix]
  exact recover_drinfeldCharpoly φ u

/-- **Theorem 2 (Algorithm 1)** (`main.tex:456`): selects between the degree-0 diagonal fast path,
step-by-step companion recurrence (`O(d r^2 k)`), and block lower-triangular `r`-step recurrence
(`O((d + r) r^{ω-1} k)`), achieving `min(d r^2, (d + r) r^{ω-1}) (d + m) / m`. -/
def endoCharpolyRecurrenceProg (ω : ℝ) (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    FreeM (DrinfeldQuery F L γ r) F[X][X] :=
  let d := skewNatDegree u.1
  if d = 0 then
    endoCharpolyDiagProg φ u
  else if (d : ℝ) * (r : ℝ) ^ 2 ≤ ((d : ℝ) + (r : ℝ)) * (r : ℝ) ^ (ω - 1) then
    endoCharpolyRecStepProg φ u
  else
    endoCharpolyRecBlockProg φ u

theorem eval_endoCharpolyRecurrenceProg (ω : ℝ) (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    (endoCharpolyRecurrenceProg ω φ u).eval (honestOracle γ r) = drinfeldCharpoly φ u := by
  dsimp only [endoCharpolyRecurrenceProg]
  split_ifs with h0 hle
  · exact eval_endoCharpolyDiagProg φ u h0
  · exact eval_endoCharpolyRecStepProg φ u
  · exact eval_endoCharpolyRecBlockProg φ u

/-! ### Program 2B: Divide-and-Conquer Right Euclidean Division (`main.tex:457, 979-1035`) -/

/-- Recursive `FreeM` program implementing Section 5.2 divide-and-conquer right Euclidean
expansion `dcExpand` (`main.tex:993-1009`). -/
def dcExpandProg (φ : DrinfeldModule F L γ r) (degCap : ℕ) :
    (lvl : ℕ) → SkewRing F L → FreeM (DrinfeldQuery F L γ r) (Fin (2 ^ lvl) → SkewRing F L)
  | 0, f => pure (fun _ => f)
  | lvl + 1, f => do
      let half := 2 ^ lvl
      let divisor := φ.phiX ^ half
      let stepDeg := min degCap (2 ^ (lvl + 1) * r)
      let qr ← FreeM.lift (.skewRightDivMod stepDeg f divisor)
      let remRes ← dcExpandProg φ degCap lvl qr.2
      let qRes ← dcExpandProg φ degCap lvl qr.1
      return fun idx =>
        if h : idx.1 < half then
          remRes ⟨idx.1, h⟩
        else
          qRes ⟨idx.1 - half, by
            have hlt : idx.1 < 2 ^ (lvl + 1) := idx.2
            have h2 : 2 ^ (lvl + 1) = half + half := by dsimp [half]; ring
            omega⟩

theorem eval_dcExpandProg (φ : DrinfeldModule F L γ r) (degCap lvl : ℕ) (f : SkewRing F L) :
    (dcExpandProg φ degCap lvl f).eval (honestOracle γ r) = dcExpand φ lvl f := by
  induction lvl generalizing f with
  | zero =>
    funext i
    simp only [dcExpandProg, FreeM.eval_pure, dcExpand_zero]
  | succ lvl ih =>
    simp only [dcExpandProg, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, ih, honestOracle]
    funext idx
    rw [dcExpand_succ]

theorem cost_dcExpandProg (φ : DrinfeldModule F L γ r) (M : BitCostModel)
    (degCap lvl : ℕ) (f : SkewRing F L) :
    (dcExpandProg φ degCap lvl f).cost (honestOracle γ r) (queryBitWeight γ r M) =
      ∑ j ∈ Finset.range lvl,
        ((2 ^ (lvl - 1 - j) : ℕ) : ℝ) *
          M.skewMulCost (min degCap (2 ^ (j + 1) * r)) (Module.finrank F L) (Fintype.card F) := by
  induction lvl generalizing f with
  | zero => simp [dcExpandProg]
  | succ lvl ih =>
    simp only [dcExpandProg, FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure, ih,
      queryBitWeight, add_zero, Finset.sum_range_succ]
    have htop : (lvl + 1 - 1 - lvl : ℕ) = 0 := by omega
    rw [htop, pow_zero, Nat.cast_one, one_mul, add_comm]
    congr 1
    rw [← two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < lvl := Finset.mem_range.mp hj
    have hexp : lvl + 1 - 1 - j = (lvl - 1 - j) + 1 := by omega
    have h2p : ((2 ^ (lvl + 1 - 1 - j) : ℕ) : ℝ) = 2 * ((2 ^ (lvl - 1 - j) : ℕ) : ℝ) := by
      rw [hexp, pow_succ']
      push_cast
      ring
    rw [h2p, mul_assoc]

/-- Loop over `s` basis columns running `dcExpandProg` for each `τ^{i+1} u`. -/
def dcColsProg (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) (degCap depth : ℕ) :
    (s : ℕ) → (hs : s ≤ r) →
      FreeM (DrinfeldQuery F L γ r) (Fin s → Fin (2 ^ depth) → SkewRing F L)
  | 0, _ => pure Fin.elim0
  | s + 1, hs => do
      let prev ← dcColsProg φ u degCap depth s (by omega)
      let g := leftFactorTau (endoSkewMod φ u (tauBasisElem φ ⟨s, hs⟩)).val
      let col ← dcExpandProg φ degCap depth g
      return fun i => if h : i.1 < s then prev ⟨i.1, h⟩ else col

theorem eval_dcColsProg (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ)
    (degCap depth s : ℕ) (hs : s ≤ r) :
    (dcColsProg φ u degCap depth s hs).eval (honestOracle γ r) =
      fun i : Fin s =>
        dcExpand φ depth
          (leftFactorTau (endoSkewMod φ u (tauBasisElem φ ⟨i.1, by omega⟩)).val) := by
  induction s with
  | zero => funext i; exact Fin.elim0 i
  | succ s ih =>
    simp only [dcColsProg, FreeM.eval_bind, FreeM.eval_pure, ih, eval_dcExpandProg]
    funext i
    split_ifs with h
    · rfl
    · have hfin : (⟨s, hs⟩ : Fin r) = ⟨i.1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]

theorem cost_dcColsProg (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) (M : BitCostModel)
    (degCap depth s : ℕ) (hs : s ≤ r) :
    (dcColsProg φ u degCap depth s hs).cost (honestOracle γ r) (queryBitWeight γ r M) =
      (s : ℝ) * ∑ j ∈ Finset.range depth,
        ((2 ^ (depth - 1 - j) : ℕ) : ℝ) *
          M.skewMulCost (min degCap (2 ^ (j + 1) * r)) (Module.finrank F L) (Fintype.card F) := by
  induction s with
  | zero => simp [dcColsProg]
  | succ s ih =>
    simp only [dcColsProg, FreeM.cost_bind, FreeM.cost_pure, ih, cost_dcExpandProg,
      Nat.cast_add, Nat.cast_one, add_zero]
    ring

/-- **Theorem 2 (Algorithm 2)** (`main.tex:457, 979-1035`): deterministic divide-and-conquer
right Euclidean division algorithm computing `drinfeldCharpoly φ u`. -/
def endoCharpolyDivisionProg (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    FreeM (DrinfeldQuery F L γ r) F[X][X] := do
  let _ ← FreeM.lift (.frobPrecomp : DrinfeldQuery F L γ r PUnit.{u + 1})
  let d := skewNatDegree u.1
  let m := (frakp F L γ).natDegree
  let k := truncationPrecision d m
  let hk : 1 ≤ k := one_le_truncationPrecision d m (frakp_natDegree_pos γ)
  let depth := Nat.clog 2 ((d + r - 1) / r + 1)
  let cols ← dcColsProg φ u (d + r) depth r le_rfl
  let matWk : Matrix (Fin r) (Fin r) (TruncRing γ k) :=
    Matrix.of fun l i =>
      Ideal.Quotient.mk (crysIdeal γ ^ k)
        (∑ t : Fin (2 ^ depth),
          Polynomial.monomial t.1 (frobZPow F L 1 ((cols i t).coeff l.1)))
  let Pk ← FreeM.lift (.charpolyWkMat k matWk)
  FreeM.lift (.recoverChiK k hk Pk)

theorem eval_endoCharpolyDivisionProg (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    (endoCharpolyDivisionProg φ u).eval (honestOracle γ r) = drinfeldCharpoly φ u := by
  simp only [endoCharpolyDivisionProg, FreeM.eval_bind, FreeM.eval_lift, eval_dcColsProg,
    honestOracle]
  let d := skewNatDegree u.1
  let k := truncationPrecision d (frakp F L γ).natDegree
  let depth := Nat.clog 2 ((d + r - 1) / r + 1)
  have hcov : d + r ≤ 2 ^ depth * r := by
    have hpow : (d + r - 1) / r + 1 ≤ 2 ^ depth := Nat.le_pow_clog (by decide) _
    have hdiv := Nat.div_add_mod (d + r - 1) r
    have hrem : (d + r - 1) % r < r := Nat.mod_lt _ φ.rank_pos
    have h1 : d + r ≤ ((d + r - 1) / r + 1) * r := by
      have : ((d + r - 1) / r + 1) * r = r * ((d + r - 1) / r) + r := by ring
      omega
    exact le_trans h1 (Nat.mul_le_mul_right r hpow)
  have hmat : (Matrix.of fun l i : Fin r =>
      Ideal.Quotient.mk (crysIdeal γ ^ k)
        (∑ t : Fin (2 ^ depth), Polynomial.monomial t.1
          (frobZPow F L 1 ((dcExpand φ depth
            (leftFactorTau (endoSkewMod φ u (tauBasisElem φ i)).val) t).coeff l.1)))) =
      (endoMatrix φ u).map (Ideal.Quotient.mk (crysIdeal γ ^ k)) := by
    apply Matrix.ext
    intro l i
    simp only [Matrix.of_apply, Matrix.map_apply, endoMatrix_apply]
    congr 1
    have hdeg : skewNatDegree (leftFactorTau (endoSkewMod φ u (tauBasisElem φ i)).val) <
        2 ^ depth * r := by
      have hval : (endoSkewMod φ u (tauBasisElem φ i)).val = tau ^ (i.1 + 1) * u.1 := by
        rw [endoSkewMod_apply_val, tauBasisElem_val]
      rw [hval]
      have hle := natDegree_leftFactorTau_le (tau ^ (i.1 + 1) * u.1)
      by_cases hu0 : u.1 = 0
      · rw [hu0, mul_zero] at hle ⊢
        rw [skewNatDegree_zero] at hle
        exact lt_of_le_of_lt hle (Nat.mul_pos (Nat.two_pow_pos _) φ.rank_pos)
      · have htp_ne : (tau : SkewRing F L) ^ (i.1 + 1) ≠ 0 := fun h0 => by
          have h1 := congrArg skewNatDegree h0
          rw [skewNatDegree_tau_pow, skewNatDegree_zero] at h1; omega
        have hmul : skewNatDegree (tau ^ (i.1 + 1) * u.1) = i.1 + 1 + d := by
          rw [skew_natDegree_mul htp_ne hu0, skewNatDegree_tau_pow]
        rw [hmul] at hle; have hi : i.1 < r := i.2; omega
    rw [← dcBasisCoords_apply]
    exact congrFun (dcBasisCoords_eq_repr φ depth (endoSkewMod φ u (tauBasisElem φ i)) hdeg) l
  rw [hmat, charpoly_map_endoMatrix]
  exact recover_drinfeldCharpoly φ u

/-- **Theorem 2** (`theorem_mainresult2`, `main.tex:451-459`):
For any rank-`r` Drinfeld module `φ` over `(L, γ)`, any endomorphism `u : DrinfeldEnd φ` of degree
`d = skewNatDegree u.1`, and any Section 3 bit-cost model `M`:
1. `endoCharpolyRecurrenceProg M.omega φ u` computes `drinfeldCharpoly φ u` with bit complexity
   `≤ 5 * (min(d r^2, (d + r) r^{ω-1}) * ((d + m)/m) * fieldCost(n, q)`
   `+ r^λ * ((d + m)/m) * fieldCost(n, q) + frobPrecompCost(n, q))`.
2. `endoCharpolyDivisionProg φ u` computes `drinfeldCharpoly φ u` with bit complexity
   `≤ 2 * (r * (⌈log_2((d + r - 1)/r + 1)⌉ + 1) * SM(d + r, n, q)`
   `+ r^λ * ((d + m)/m) * fieldCost(n, q) + frobPrecompCost(n, q))`. -/
theorem theorem_mainresult2 (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) (M : BitCostModel) :
    let d := skewNatDegree u.1
    let n := Module.finrank F L
    let m := (frakp F L γ).natDegree
    let q := Fintype.card F
    ((endoCharpolyRecurrenceProg M.omega φ u).eval (honestOracle γ r) = drinfeldCharpoly φ u ∧
     (endoCharpolyRecurrenceProg M.omega φ u).cost (honestOracle γ r) (queryBitWeight γ r M) ≤
       5 * (min ((d : ℝ) * (r : ℝ) ^ 2) (((d : ℝ) + (r : ℝ)) * (r : ℝ) ^ (M.omega - 1)) *
             (((d : ℝ) + (m : ℝ)) / (m : ℝ)) * M.fieldCost n q +
           (r : ℝ) ^ M.lam * (((d : ℝ) + (m : ℝ)) / (m : ℝ)) * M.fieldCost n q +
           M.frobPrecompCost n q)) ∧
    ((endoCharpolyDivisionProg φ u).eval (honestOracle γ r) = drinfeldCharpoly φ u ∧
     (endoCharpolyDivisionProg φ u).cost (honestOracle γ r) (queryBitWeight γ r M) ≤
       2 * ((r : ℝ) * ((Nat.clog 2 ((d + r - 1) / r + 1) + 1 : ℕ) : ℝ) *
             M.skewMulCost (d + r) n q +
           (r : ℝ) ^ M.lam * (((d : ℝ) + (m : ℝ)) / (m : ℝ)) * M.fieldCost n q +
           M.frobPrecompCost n q)) := by
  intro d n m q
  have hm : 1 ≤ m := frakp_natDegree_pos γ
  have hr : 1 ≤ r := φ.rank_pos
  have hfc : 0 ≤ M.fieldCost n q := M.fieldCost_nonneg n q
  have hfp : 0 ≤ M.frobPrecompCost n q := M.frobPrecompCost_nonneg n q
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr_1_om : (r : ℝ) ≤ (r : ℝ) ^ M.omega := by
    conv_lhs => rw [← Real.rpow_one (r : ℝ)]
    exact rpow_le_rpow_of_one_le hr (by linarith [M.two_le_omega])
  have hr_om_lam : (r : ℝ) ^ M.omega ≤ (r : ℝ) ^ M.lam := rpow_le_rpow_of_one_le hr M.omega_le_lam
  have hr_1_lam : (r : ℝ) ≤ (r : ℝ) ^ M.lam := le_trans hr_1_om hr_om_lam
  let k := truncationPrecision d m
  have hk_pos : 1 ≤ k := one_le_truncationPrecision d m hm
  have hk_le : (k : ℝ) ≤ ((d : ℝ) + (m : ℝ)) / (m : ℝ) := truncationPrecision_cast_le d m hm
  have hchar_exp : (r : ℝ) ^ (if k = 1 then M.omega else M.lam) ≤ (r : ℝ) ^ M.lam := by
    split_ifs
    · exact hr_om_lam
    · exact le_rfl
  have hchar_rec : (r : ℝ) ^ (if k = 1 then M.omega else M.lam) * (k : ℝ) + (r : ℝ) * (k : ℝ) ≤
      2 * ((r : ℝ) ^ M.lam * (((d : ℝ) + (m : ℝ)) / (m : ℝ))) := by
    have hrlam_nn : 0 ≤ (r : ℝ) ^ M.lam := by positivity
    have h1 : (r : ℝ) ^ (if k = 1 then M.omega else M.lam) * (k : ℝ) ≤
        (r : ℝ) ^ M.lam * (((d : ℝ) + (m : ℝ)) / (m : ℝ)) :=
      mul_le_mul hchar_exp hk_le (Nat.cast_nonneg _) hrlam_nn
    have h2 : (r : ℝ) * (k : ℝ) ≤ (r : ℝ) ^ M.lam * (((d : ℝ) + (m : ℝ)) / (m : ℝ)) :=
      mul_le_mul hr_1_lam hk_le (Nat.cast_nonneg _) hrlam_nn
    linarith
  constructor
  · refine ⟨eval_endoCharpolyRecurrenceProg M.omega φ u, ?_⟩
    dsimp only [endoCharpolyRecurrenceProg]
    split_ifs with hd0 hle
    · -- Branch 0: `d = 0` diagonal fast path.
      simp only [endoCharpolyDiagProg, FreeM.cost_bind, FreeM.cost_lift, cost_diagFrobProg,
        queryBitWeight]
      have hmin_nn : 0 ≤ min ((d : ℝ) * (r : ℝ) ^ 2)
          (((d : ℝ) + (r : ℝ)) * (r : ℝ) ^ (M.omega - 1)) := by
        rw [le_min_iff]; constructor <;> positivity
      have hrk : (r : ℝ) ≤ (r : ℝ) ^ M.lam * (((d : ℝ) + (m : ℝ)) / (m : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        calc (r : ℝ) = (r : ℝ) * 1 := (mul_one _).symm
          _ ≤ (r : ℝ) ^ M.lam * (((d : ℝ) + (m : ℝ)) / (m : ℝ)) :=
              mul_le_mul hr_1_lam (le_trans h1 hk_le) (by norm_num) (by positivity)
      have hcoeff : (r : ℝ) + (r : ℝ) ^ (if k = 1 then M.omega else M.lam) * (k : ℝ) +
          (r : ℝ) * (k : ℝ) ≤
          5 * (min ((d : ℝ) * (r : ℝ) ^ 2) (((d : ℝ) + (r : ℝ)) * (r : ℝ) ^ (M.omega - 1)) *
                (((d : ℝ) + (m : ℝ)) / (m : ℝ)) +
              (r : ℝ) ^ M.lam * (((d : ℝ) + (m : ℝ)) / (m : ℝ))) := by
        have hdm_nn : 0 ≤ ((d : ℝ) + (m : ℝ)) / (m : ℝ) := by positivity
        have hmin_term : 0 ≤ min ((d : ℝ) * (r : ℝ) ^ 2)
            (((d : ℝ) + (r : ℝ)) * (r : ℝ) ^ (M.omega - 1)) * (((d : ℝ) + (m : ℝ)) / (m : ℝ)) :=
          mul_nonneg hmin_nn hdm_nn
        have hrlam_term : 0 ≤ (r : ℝ) ^ M.lam * (((d : ℝ) + (m : ℝ)) / (m : ℝ)) := by positivity
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff hfc
      linarith
    · -- Branch 1: `d ≥ 1` and `d r^2 ≤ (d + r) r^{ω-1}` (step-by-step + banded mul).
      simp only [endoCharpolyRecStepProg, FreeM.cost_bind, FreeM.cost_lift, cost_stepRecListProg,
        queryBitWeight]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
      have hmin_eq : min ((d : ℝ) * (r : ℝ) ^ 2)
          (((d : ℝ) + (r : ℝ)) * (r : ℝ) ^ (M.omega - 1)) = (d : ℝ) * (r : ℝ) ^ 2 :=
        min_eq_left hle
      rw [hmin_eq]
      have hstep : (d : ℝ) * ((r : ℝ) ^ 2 * (k : ℝ)) + ((d : ℝ) + 1) * (r : ℝ) ^ 2 * (k : ℝ) ≤
          3 * ((d : ℝ) * (r : ℝ) ^ 2 * (((d : ℝ) + (m : ℝ)) / (m : ℝ))) := by
        have h1 : ((d : ℝ) + 1) ≤ 2 * (d : ℝ) := by linarith
        have h2 : (d : ℝ) * ((r : ℝ) ^ 2 * (k : ℝ)) + ((d : ℝ) + 1) * (r : ℝ) ^ 2 * (k : ℝ) ≤
            3 * ((d : ℝ) * (r : ℝ) ^ 2) * (k : ℝ) := by
          have hr2k : 0 ≤ (r : ℝ) ^ 2 * (k : ℝ) := by positivity
          nlinarith
        calc (d : ℝ) * ((r : ℝ) ^ 2 * (k : ℝ)) + ((d : ℝ) + 1) * (r : ℝ) ^ 2 * (k : ℝ)
            ≤ 3 * ((d : ℝ) * (r : ℝ) ^ 2) * (k : ℝ) := h2
          _ ≤ 3 * ((d : ℝ) * (r : ℝ) ^ 2) * (((d : ℝ) + (m : ℝ)) / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hk_le (by positivity)
          _ = 3 * ((d : ℝ) * (r : ℝ) ^ 2 * (((d : ℝ) + (m : ℝ)) / (m : ℝ))) := by ring
      have hcoeff : (d : ℝ) * ((r : ℝ) ^ 2 * (k : ℝ)) + ((d : ℝ) + 1) * (r : ℝ) ^ 2 * (k : ℝ) +
          (r : ℝ) ^ (if k = 1 then M.omega else M.lam) * (k : ℝ) + (r : ℝ) * (k : ℝ) ≤
          5 * ((d : ℝ) * (r : ℝ) ^ 2 * (((d : ℝ) + (m : ℝ)) / (m : ℝ)) +
            (r : ℝ) ^ M.lam * (((d : ℝ) + (m : ℝ)) / (m : ℝ))) := by
        have ht1 : 0 ≤ (d : ℝ) * (r : ℝ) ^ 2 * (((d : ℝ) + (m : ℝ)) / (m : ℝ)) := by positivity
        have ht2 : 0 ≤ (r : ℝ) ^ M.lam * (((d : ℝ) + (m : ℝ)) / (m : ℝ)) := by positivity
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff hfc
      linarith
    · -- Branch 2: `(d + r) r^{ω-1} < d r^2` (block-triangular + block-matmul).
      simp only [endoCharpolyRecBlockProg, FreeM.cost_bind, FreeM.cost_lift, cost_blockRecListProg,
        cost_blockSumMulProg, queryBitWeight]
      have hmin_eq : min ((d : ℝ) * (r : ℝ) ^ 2)
          (((d : ℝ) + (r : ℝ)) * (r : ℝ) ^ (M.omega - 1)) =
          ((d : ℝ) + (r : ℝ)) * (r : ℝ) ^ (M.omega - 1) :=
        min_eq_right (le_of_not_ge hle)
      rw [hmin_eq]
      let b := (d + r - 1) / r
      have hbr : ((2 * b + 1 : ℕ) : ℝ) * (r : ℝ) ≤ 3 * ((d : ℝ) + (r : ℝ)) := by
        have h1 : b * r ≤ d + r := by
          dsimp only [b]
          exact le_trans (Nat.div_mul_le_self (d + r - 1) r) (Nat.sub_le _ _)
        have h2 : (2 * b + 1) * r ≤ 3 * (d + r) := by
          have : (2 * b + 1) * r = 2 * (b * r) + r := by ring
          omega
        exact_mod_cast h2
      have hrom_split : (r : ℝ) ^ M.omega = (r : ℝ) * (r : ℝ) ^ (M.omega - 1) := by
        rw [← Real.rpow_one_add' (le_of_lt hr_pos) (by linarith [M.two_le_omega])]
        congr 1; ring
      have hblock : ((b : ℝ) + ((b + 1 : ℕ) : ℝ)) * ((r : ℝ) ^ M.omega * (k : ℝ)) ≤
          3 * (((d : ℝ) + (r : ℝ)) * (r : ℝ) ^ (M.omega - 1) *
            (((d : ℝ) + (m : ℝ)) / (m : ℝ))) := by
        have hsum_b : (b : ℝ) + ((b + 1 : ℕ) : ℝ) = ((2 * b + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hsum_b, hrom_split]
        have hpow_nn : 0 ≤ (r : ℝ) ^ (M.omega - 1) := by positivity
        calc ((2 * b + 1 : ℕ) : ℝ) * ((r : ℝ) * (r : ℝ) ^ (M.omega - 1) * (k : ℝ))
            = (((2 * b + 1 : ℕ) : ℝ) * (r : ℝ)) * (r : ℝ) ^ (M.omega - 1) * (k : ℝ) := by ring
          _ ≤ (3 * ((d : ℝ) + (r : ℝ))) * (r : ℝ) ^ (M.omega - 1) *
              (((d : ℝ) + (m : ℝ)) / (m : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hbr hpow_nn) hk_le
                (Nat.cast_nonneg _) (by positivity)
          _ = 3 * (((d : ℝ) + (r : ℝ)) * (r : ℝ) ^ (M.omega - 1) *
              (((d : ℝ) + (m : ℝ)) / (m : ℝ))) := by ring
      have hcoeff : (b : ℝ) * ((r : ℝ) ^ M.omega * (k : ℝ)) +
          ((b + 1 : ℕ) : ℝ) * ((r : ℝ) ^ M.omega * (k : ℝ)) +
          (r : ℝ) ^ (if k = 1 then M.omega else M.lam) * (k : ℝ) + (r : ℝ) * (k : ℝ) ≤
          5 * (((d : ℝ) + (r : ℝ)) * (r : ℝ) ^ (M.omega - 1) * (((d : ℝ) + (m : ℝ)) / (m : ℝ)) +
            (r : ℝ) ^ M.lam * (((d : ℝ) + (m : ℝ)) / (m : ℝ))) := by
        have ht1 : 0 ≤ ((d : ℝ) + (r : ℝ)) * (r : ℝ) ^ (M.omega - 1) *
            (((d : ℝ) + (m : ℝ)) / (m : ℝ)) := by positivity
        have ht2 : 0 ≤ (r : ℝ) ^ M.lam * (((d : ℝ) + (m : ℝ)) / (m : ℝ)) := by positivity
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff hfc
      linarith
  · -- Algorithm 2: Divide-and-conquer right Euclidean division.
    refine ⟨eval_endoCharpolyDivisionProg φ u, ?_⟩
    simp only [endoCharpolyDivisionProg, FreeM.cost_bind, FreeM.cost_lift, cost_dcColsProg,
      queryBitWeight]
    let depth := Nat.clog 2 ((d + r - 1) / r + 1)
    have hsum_dc : (∑ j ∈ Finset.range depth,
        ((2 ^ (depth - 1 - j) : ℕ) : ℝ) *
          M.skewMulCost (min (d + r) (2 ^ (j + 1) * r)) n q) ≤
        2 * ((depth + 1 : ℕ) : ℝ) * M.skewMulCost (d + r) n q := by
      have hterm : ∀ j ∈ Finset.range depth,
          ((2 ^ (depth - 1 - j) : ℕ) : ℝ) *
            M.skewMulCost (min (d + r) (2 ^ (j + 1) * r)) n q ≤
          2 * M.skewMulCost (d + r) n q := by
        intro j hj
        have hj_lt : j < depth := Finset.mem_range.mp hj
        by_cases htop : j + 1 = depth
        · have hexp : depth - 1 - j = 0 := by omega
          rw [hexp, pow_zero, Nat.cast_one, one_mul]
          have hmono := M.skewMulCost_mono (n := n) (q := q)
            (Nat.min_le_left (d + r) (2 ^ (j + 1) * r))
          linarith [M.skewMulCost_nonneg (d + r) n q]
        · have hclog_lt : 2 ^ (depth - 1) < (d + r - 1) / r + 1 :=
            Nat.pow_pred_clog_lt_self (b := 2) (by
              have hne : (d + r - 1) / r + 1 ≠ 1 := fun h1 => by
                have hd0 : depth = 0 := by dsimp only [depth]; rw [h1]; simp
                omega
              exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Nat.succ_ne_zero _, hne⟩)
          have hle_div : 2 ^ (depth - 1) ≤ (d + r - 1) / r := Nat.le_of_lt_succ hclog_lt
          have hpow_le : 2 ^ (j + 1) ≤ 2 ^ (depth - 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have ha_le : 2 ^ (j + 1) * r ≤ d + r :=
            le_trans (Nat.mul_le_mul_right r (le_trans hpow_le hle_div))
              (le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _))
          rw [Nat.min_eq_right ha_le]
          have ha_pos : 0 < 2 ^ (j + 1) * r := Nat.mul_pos (Nat.two_pow_pos _) hr
          have hsup := M.skewMulCost_superlin (n := n) (q := q) ha_pos ha_le
          have ha_rpos : (0 : ℝ) < ((2 ^ (j + 1) * r : ℕ) : ℝ) := Nat.cast_pos.mpr ha_pos
          have hdr_rpos : (0 : ℝ) < ((d + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsm_le : M.skewMulCost (2 ^ (j + 1) * r) n q ≤
              (((2 ^ (j + 1) * r : ℕ) : ℝ) / ((d + r : ℕ) : ℝ)) * M.skewMulCost (d + r) n q := by
            rw [div_le_div_iff₀ ha_rpos hdr_rpos] at hsup
            rw [div_mul_eq_mul_div, le_div_iff₀ hdr_rpos]; linarith
          have h2pow : 2 ^ (depth - 1 - j) * (2 ^ (j + 1) * r) ≤ 2 * (d + r) := by
            have heq : 2 ^ (depth - 1 - j) * (2 ^ (j + 1) * r) = 2 * (2 ^ (depth - 1) * r) := by
              have hadd : (depth - 1 - j) + (j + 1) = (depth - 1) + 1 := by omega
              rw [← mul_assoc, ← pow_add, hadd, pow_succ']; ring
            have h1 : 2 ^ (depth - 1) * r ≤ d + r :=
              le_trans (Nat.mul_le_mul_right r hle_div)
                (le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _))
            omega
          have h2pow_r : ((2 ^ (depth - 1 - j) : ℕ) : ℝ) * ((2 ^ (j + 1) * r : ℕ) : ℝ) ≤
              2 * ((d + r : ℕ) : ℝ) := by exact_mod_cast h2pow
          calc ((2 ^ (depth - 1 - j) : ℕ) : ℝ) * M.skewMulCost (2 ^ (j + 1) * r) n q
              ≤ ((2 ^ (depth - 1 - j) : ℕ) : ℝ) *
                ((((2 ^ (j + 1) * r : ℕ) : ℝ) / ((d + r : ℕ) : ℝ)) *
                  M.skewMulCost (d + r) n q) :=
                mul_le_mul_of_nonneg_left hsm_le (Nat.cast_nonneg _)
            _ = (((2 ^ (depth - 1 - j) : ℕ) : ℝ) * ((2 ^ (j + 1) * r : ℕ) : ℝ) /
                ((d + r : ℕ) : ℝ)) * M.skewMulCost (d + r) n q := by ring
            _ ≤ ((2 * ((d + r : ℕ) : ℝ)) / ((d + r : ℕ) : ℝ)) * M.skewMulCost (d + r) n q :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right h2pow_r (le_of_lt hdr_rpos))
                  (M.skewMulCost_nonneg (d + r) n q)
            _ = 2 * M.skewMulCost (d + r) n q := by
                rw [mul_div_cancel_right₀ _ (ne_of_gt hdr_rpos)]
      calc (∑ j ∈ Finset.range depth,
              ((2 ^ (depth - 1 - j) : ℕ) : ℝ) *
                M.skewMulCost (min (d + r) (2 ^ (j + 1) * r)) n q)
          ≤ ∑ _j ∈ Finset.range depth, (2 * M.skewMulCost (d + r) n q) := Finset.sum_le_sum hterm
        _ = (depth : ℝ) * (2 * M.skewMulCost (d + r) n q) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((depth + 1 : ℕ) : ℝ) * (2 * M.skewMulCost (d + r) n q) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ depth)
              (by linarith [M.skewMulCost_nonneg (d + r) n q])
        _ = 2 * ((depth + 1 : ℕ) : ℝ) * M.skewMulCost (d + r) n q := by ring
    have hmul_dc : (r : ℝ) * (∑ j ∈ Finset.range depth,
        ((2 ^ (depth - 1 - j) : ℕ) : ℝ) *
          M.skewMulCost (min (d + r) (2 ^ (j + 1) * r)) n q) ≤
        2 * ((r : ℝ) * ((depth + 1 : ℕ) : ℝ) * M.skewMulCost (d + r) n q) := by
      calc (r : ℝ) * _
          ≤ (r : ℝ) * (2 * ((depth + 1 : ℕ) : ℝ) * M.skewMulCost (d + r) n q) :=
            mul_le_mul_of_nonneg_left hsum_dc (Nat.cast_nonneg _)
        _ = 2 * ((r : ℝ) * ((depth + 1 : ℕ) : ℝ) * M.skewMulCost (d + r) n q) := by ring
    linarith [mul_le_mul_of_nonneg_right hchar_rec hfc]

end Theorem2GeneralEndomorphism

end

end Papers.arxiv_2302_08611
