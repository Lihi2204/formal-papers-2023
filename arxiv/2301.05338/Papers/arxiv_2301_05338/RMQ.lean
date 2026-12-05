module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Conte, Nicola Cotumaccio, Travis
   Gagie, Giovanni Manzini, Nicola Prezza, Marinella Sciortino, "Computing matching statistics
   on Wheeler DFAs", arXiv:2301.05338, https://arxiv.org/abs/2301.05338. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05338.RMQParams
public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `2n + o(n)`-Bit RMQ, PSV, and NSV Query Programs and Lemma 5

This module completes **Lemma 5** (`\label{lem:rmq}`, `main.tex:322-328`) of Conte et al.
(`arXiv:2301.05338`) on top of the bit-packed `2n + o(n)`-bit augmentation `rmqAugBits` from
`RMQParams.lean`:

- **Query model**: data-independent `Cslib.FreeM` programs over `RMQQuery w`, where every bit-slice
  read (of width `≤ w = Θ(log n)`), array comparison, and threshold test is structurally counted
  by `Cslib.FreeM.countQueries`.
- **Query (i) (RMQ)**: `rmqProg n i j` answers range minimum queries on `[i, j]` in `≤ 25` queries
  (`O(1)` time).
- **Query (ii) (PSV / NSV)**: `psvProg n t` and `nsvProg n t` use `Cslib.Query.lowerBoundBy` over
  `rmqProg` to find the previous/next strictly smaller entry in `≤ 26 * (Nat.log 2 n + 1)` queries
  (`O(log n)` time).

## Main definitions

- `Papers.arxiv_2301_05338.RMQQuery`, `Papers.arxiv_2301_05338.rmqOracle`
- `Papers.arxiv_2301_05338.rmqProg`, `Papers.arxiv_2301_05338.psvProg`,
  `Papers.arxiv_2301_05338.nsvProg`

## Main results

- `Papers.arxiv_2301_05338.countQueries_rmqProg_le`,
  `Papers.arxiv_2301_05338.countQueries_psvProg_le`,
  `Papers.arxiv_2301_05338.countQueries_nsvProg_le`
- `Papers.arxiv_2301_05338.eval_rmqProg_spec`,
  `Papers.arxiv_2301_05338.eval_psvProg_spec`,
  `Papers.arxiv_2301_05338.eval_nsvProg_spec`
- `Papers.arxiv_2301_05338.lemma_rmq` (Lemma 5)
-/

namespace Papers.arxiv_2301_05338

open Cslib
open Cslib.Query

public section

universe u

/-! ### 1. `FreeM` Query Model, `O(1)` RMQ Program, and `O(log n)` PSV/NSV Programs -/

section QueryModel

/-- Primitive query signature for the bit-augmented RMQ / PSV / NSV data structure with word width
`w`: every bit-slice read of width `≤ w`, array comparison, or threshold test is structurally
counted by `Cslib.FreeM.countQueries`. -/
inductive RMQQuery (w : ℕ) : Type → Type where
  /-- Read a `width`-bit integer (`width ≤ w`) from the augmentation bitstring at bit `offset`. -/
  | readBits (offset width : ℕ) (hwidth : width ≤ w) : RMQQuery w ℕ
  /-- Compare two elements `A[i] ≤ A[j]` of the underlying array `A`. -/
  | cmpArr (i j : ℕ) : RMQQuery w Bool
  /-- Test `A[i] < c` against the query threshold `c`. -/
  | ltThresh (i : ℕ) : RMQQuery w Bool

/-- Oracle answering `RMQQuery (rmqWordWidth n)` from `A : Fin n → α`, its flat bitstring
`rmqAugBits A`, and a threshold `c : α` (ignored by RMQ queries). -/
def rmqOracle {α : Type u} [LinearOrder α] {n : ℕ} (A : Fin n → α) (c : α) :
    {ι : Type} → RMQQuery (rmqWordWidth n) ι → ι
  | _, .readBits offset width _ => readBitsFrom (rmqAugBits A) offset width
  | _, .cmpArr i j =>
      if h : i < n ∧ j < n then decide (A ⟨i, h.1⟩ ≤ A ⟨j, h.2⟩) else false
  | _, .ltThresh i =>
      if h : i < n then decide (A ⟨i, h⟩ < c) else false

/-- `rmqOracle` on `.readBits` reads from `rmqAugBits A`. -/
@[simp]
theorem rmqOracle_readBits {α : Type u} [LinearOrder α] {n : ℕ} (A : Fin n → α) (c : α)
    (offset width : ℕ) (hwidth : width ≤ rmqWordWidth n) :
    rmqOracle A c (.readBits offset width hwidth) = readBitsFrom (rmqAugBits A) offset width := by
  simp [rmqOracle]

/-- `rmqOracle` on `.cmpArr` compares `A[i] ≤ A[j]`. -/
@[simp]
theorem rmqOracle_cmpArr {α : Type u} [LinearOrder α] {n : ℕ} (A : Fin n → α) (c : α)
    (i j : ℕ) :
    rmqOracle A c (.cmpArr i j) =
      if h : i < n ∧ j < n then decide (A ⟨i, h.1⟩ ≤ A ⟨j, h.2⟩) else false := by
  simp [rmqOracle]

/-- `rmqOracle` on `.ltThresh` tests `A[i] < c`. -/
@[simp]
theorem rmqOracle_ltThresh {α : Type u} [LinearOrder α] {n : ℕ} (A : Fin n → α) (c : α)
    (i : ℕ) :
    rmqOracle A c (.ltThresh i) =
      if h : i < n then decide (A ⟨i, h⟩ < c) else false := by
  simp [rmqOracle]

/-- Read `width` bits (`width ≤ w`) via `FreeM.lift`. -/
def askBits {w : ℕ} (offset width : ℕ) (hwidth : width ≤ w) : FreeM (RMQQuery w) ℕ :=
  FreeM.lift (.readBits offset width hwidth)

/-- Compare `A[i] ≤ A[j]` via `FreeM.lift`. -/
def askCmp {w : ℕ} (i j : ℕ) : FreeM (RMQQuery w) Bool :=
  FreeM.lift (.cmpArr i j)

/-- Test `A[i] < c` via `FreeM.lift`. -/
def askLtThresh {w : ℕ} (i : ℕ) : FreeM (RMQQuery w) Bool :=
  FreeM.lift (.ltThresh i)

/-- Conditionally execute `prog` when `cond` holds, otherwise return `fallback` with 0 queries. -/
def optProg {Q : Type → Type} (cond : Bool) (prog : FreeM Q ℕ) (fallback : ℕ) : FreeM Q ℕ :=
  if cond then prog else pure fallback

/-- Pick the smaller of two candidate indices `p, q` using 1 comparison query. -/
def pickMin {w : ℕ} (p q : ℕ) : FreeM (RMQQuery w) ℕ := do
  let le ← askCmp p q
  pure (if le then p else q)

/-- Pick the minimum of a nonempty list of candidate indices using `xs.length` comparisons. -/
def pickMinList {w : ℕ} (p : ℕ) : List ℕ → FreeM (RMQQuery w) ℕ
  | [] => pure p
  | q :: qs => do
    let best ← pickMin p q
    pickMinList best qs

/-- Query the argmin inside micro-block `m` on local range `[l, r]` using 2 `readBits` queries. -/
def microQueryProg (n m l r : ℕ) (hn : rmqSmallThreshold ≤ n) :
    FreeM (RMQQuery (rmqWordWidth n)) ℕ := do
  let b := rmqB n
  let code ← askBits (m * (2 * b)) (2 * b) (two_mul_rmqB_le_wordWidth hn)
  let loc ← askBits (rmqOff2 n + (code * (b * b) + l * b + r) * rmqWidthB n)
    (rmqWidthB n) (rmqWidthB_le_wordWidth hn)
  pure (m * b + loc)

/-- Query the argmin over complete micro-blocks `[m₁, m₂]` inside superblock `s` using 6 `readBits`
queries and 1 `cmpArr` query. -/
def inSuperQueryProg (n s m₁ m₂ : ℕ) (hn : rmqSmallThreshold ≤ n) :
    FreeM (RMQQuery (rmqWordWidth n)) ℕ := do
  let k := rmqK n
  let b := rmqB n
  let lv := sparseLevels k
  let j₁ := m₁ - s * k
  let j₂ := m₂ - s * k
  let t := Nat.log 2 (j₂ - j₁ + 1)
  let base := s * (lv * k)
  let r₁ ← askBits (rmqOff3 n + (base + t * k + j₁) * rmqWidthK n)
    (rmqWidthK n) (rmqWidthK_le_wordWidth hn)
  let r₂ ← askBits (rmqOff3 n + (base + t * k + (j₂ + 1 - 2 ^ t)) * rmqWidthK n)
    (rmqWidthK n) (rmqWidthK_le_wordWidth hn)
  let p₁ ← microQueryProg n (s * k + r₁) 0 (b - 1) hn
  let p₂ ← microQueryProg n (s * k + r₂) 0 (b - 1) hn
  pickMin p₁ p₂

/-- Query the argmin over complete superblocks `[s₁, s₂]` using 2 `readBits` queries and 1 `cmpArr`
query. -/
def topSuperQueryProg (n s₁ s₂ : ℕ) : FreeM (RMQQuery (rmqWordWidth n)) ℕ := do
  let mS := rmqNumSuper n
  let t := Nat.log 2 (s₂ - s₁ + 1)
  let p₁ ← askBits (rmqOff4 n + (t * mS + s₁) * rmqWidthN n)
    (rmqWidthN n) (rmqWidthN_le_wordWidth n)
  let p₂ ← askBits (rmqOff4 n + (t * mS + (s₂ + 1 - 2 ^ t)) * rmqWidthN n)
    (rmqWidthN n) (rmqWidthN_le_wordWidth n)
  pickMin p₁ p₂

/-- Subprogram for the same-superblock, distinct-micro-block branch of `rmqProg`. -/
def rmqSameSuperProg (n i j : ℕ) (hlarge : rmqSmallThreshold ≤ n) :
    FreeM (RMQQuery (rmqWordWidth n)) ℕ := do
  let b := rmqB n
  let mi := i / b
  let mj := j / b
  let si := mi / rmqK n
  let pL ← microQueryProg n mi (i % b) (b - 1) hlarge
  let pR ← microQueryProg n mj 0 (j % b) hlarge
  let pM ← optProg (decide (mi + 1 ≤ mj - 1))
    (inSuperQueryProg n si (mi + 1) (mj - 1) hlarge) pL
  pickMinList pL [pM, pR]

/-- Subprogram for the distinct-superblock branch of `rmqProg`. -/
def rmqDiffSuperProg (n i j : ℕ) (hlarge : rmqSmallThreshold ≤ n) :
    FreeM (RMQQuery (rmqWordWidth n)) ℕ := do
  let b := rmqB n
  let k := rmqK n
  let mi := i / b
  let mj := j / b
  let si := mi / k
  let sj := mj / k
  let pL ← microQueryProg n mi (i % b) (b - 1) hlarge
  let pR ← microQueryProg n mj 0 (j % b) hlarge
  let pLM ← optProg (decide (mi + 1 ≤ (si + 1) * k - 1))
    (inSuperQueryProg n si (mi + 1) ((si + 1) * k - 1) hlarge) pL
  let pRM ← optProg (decide (sj * k ≤ mj - 1))
    (inSuperQueryProg n sj (sj * k) (mj - 1) hlarge) pR
  let pTop ← optProg (decide (si + 1 ≤ sj - 1))
    (topSuperQueryProg n (si + 1) (sj - 1)) pL
  pickMinList pL [pLM, pTop, pRM, pR]

/-- **Data-independent `O(1)`-time RMQ program (Query (i) of Lemma 5)**: given `(n, i, j)`, returns
an argmin index `p ∈ [i, j]` using at most `25` primitive queries. -/
def rmqProg (n i j : ℕ) : FreeM (RMQQuery (rmqWordWidth n)) ℕ :=
  if hn : n < rmqSmallThreshold then
    askBits ((i * n + j) * rmqWidthN n) (rmqWidthN n) (rmqWidthN_le_wordWidth n)
  else
    have hlarge : rmqSmallThreshold ≤ n := Nat.le_of_not_lt hn
    let b := rmqB n
    let k := rmqK n
    if i / b = j / b then
      microQueryProg n (i / b) (i % b) (j % b) hlarge
    else if i / b / k = j / b / k then
      rmqSameSuperProg n i j hlarge
    else
      rmqDiffSuperProg n i j hlarge

/-- **Data-independent `O(log n)`-time PSV program (Query (ii) of Lemma 5)**: finds the largest
`k < min t n` with `A[k] < c` via `Cslib.Query.lowerBoundBy`. -/
def psvProg (n t : ℕ) : FreeM (RMQQuery (rmqWordWidth n)) (Option ℕ) :=
  let hi := min t n
  if hi = 0 then
    pure none
  else do
    let r ← lowerBoundBy (fun m ↦ do
      let idx ← rmqProg n m (hi - 1)
      askLtThresh idx) 0 hi
    pure (if r = 0 then none else some (r - 1))

/-- **Data-independent `O(log n)`-time NSV program (Query (ii) of Lemma 5)**: finds the smallest
`k > t` with `k < n` and `A[k] < c` via `Cslib.Query.lowerBoundBy`. -/
def nsvProg (n t : ℕ) : FreeM (RMQQuery (rmqWordWidth n)) (Option ℕ) :=
  if n ≤ t + 1 then
    pure none
  else do
    let k ← lowerBoundBy (fun m ↦ do
      let idx ← rmqProg n (t + 1) m
      let lt ← askLtThresh idx
      pure (!lt)) (t + 1) n
    pure (if k < n then some k else none)

end QueryModel

/-! ### 2. Correctness and Complexity Proofs for Lemma 5 -/

section Verification

variable {α : Type u} [LinearOrder α]

private theorem countQueries_optProg_le {Q : Type → Type} (oracle : {ι : Type} → Q ι → ι)
    (cond : Bool) (prog : FreeM Q ℕ) (fallback : ℕ) :
    (optProg cond prog fallback).countQueries oracle ≤ prog.countQueries oracle := by
  unfold optProg
  cases cond <;> simp

private theorem countQueries_pickMin {w : ℕ} (oracle : {ι : Type} → RMQQuery w ι → ι) (p q : ℕ) :
    (pickMin p q).countQueries oracle = 1 := by
  simp [pickMin, askCmp]

private theorem countQueries_pickMinList {w : ℕ} (oracle : {ι : Type} → RMQQuery w ι → ι)
    (p : ℕ) (qs : List ℕ) :
    (pickMinList p qs).countQueries oracle = qs.length := by
  induction qs generalizing p with
  | nil => simp [pickMinList]
  | cons q qs ih =>
    simp [pickMinList, countQueries_pickMin, ih, Nat.add_comm]

private theorem countQueries_microQueryProg {n m l r : ℕ} (hn : rmqSmallThreshold ≤ n)
    (oracle : {ι : Type} → RMQQuery (rmqWordWidth n) ι → ι) :
    (microQueryProg n m l r hn).countQueries oracle = 2 := by
  simp [microQueryProg, askBits]

private theorem countQueries_inSuperQueryProg {n s m₁ m₂ : ℕ} (hn : rmqSmallThreshold ≤ n)
    (oracle : {ι : Type} → RMQQuery (rmqWordWidth n) ι → ι) :
    (inSuperQueryProg n s m₁ m₂ hn).countQueries oracle = 7 := by
  simp [inSuperQueryProg, askBits, countQueries_microQueryProg, countQueries_pickMin]

private theorem countQueries_topSuperQueryProg (n s₁ s₂ : ℕ)
    (oracle : {ι : Type} → RMQQuery (rmqWordWidth n) ι → ι) :
    (topSuperQueryProg n s₁ s₂).countQueries oracle = 3 := by
  simp [topSuperQueryProg, askBits, countQueries_pickMin]

private theorem countQueries_rmqSameSuperProg_le (n i j : ℕ) (hlarge : rmqSmallThreshold ≤ n)
    (oracle : {ι : Type} → RMQQuery (rmqWordWidth n) ι → ι) :
    (rmqSameSuperProg n i j hlarge).countQueries oracle ≤ 13 := by
  unfold rmqSameSuperProg
  simp only [FreeM.countQueries_bind, countQueries_microQueryProg, countQueries_pickMinList,
    List.length_cons, List.length_nil]
  have hM := (countQueries_optProg_le oracle
    (decide (i / rmqB n + 1 ≤ j / rmqB n - 1))
    (inSuperQueryProg n (i / rmqB n / rmqK n) (i / rmqB n + 1) (j / rmqB n - 1) hlarge)
    ((microQueryProg n (i / rmqB n) (i % rmqB n) (rmqB n - 1) hlarge).eval oracle)).trans
    (countQueries_inSuperQueryProg hlarge oracle).le
  omega

private theorem countQueries_rmqDiffSuperProg_le (n i j : ℕ) (hlarge : rmqSmallThreshold ≤ n)
    (oracle : {ι : Type} → RMQQuery (rmqWordWidth n) ι → ι) :
    (rmqDiffSuperProg n i j hlarge).countQueries oracle ≤ 25 := by
  unfold rmqDiffSuperProg
  simp only [FreeM.countQueries_bind, countQueries_microQueryProg, countQueries_pickMinList,
    List.length_cons, List.length_nil]
  have c1 := (countQueries_optProg_le oracle
    (decide (i / rmqB n + 1 ≤ (i / rmqB n / rmqK n + 1) * rmqK n - 1))
    (inSuperQueryProg n (i / rmqB n / rmqK n) (i / rmqB n + 1)
      ((i / rmqB n / rmqK n + 1) * rmqK n - 1) hlarge)
    ((microQueryProg n (i / rmqB n) (i % rmqB n) (rmqB n - 1) hlarge).eval oracle)).trans
    (countQueries_inSuperQueryProg hlarge oracle).le
  have c2 := (countQueries_optProg_le oracle
    (decide (j / rmqB n / rmqK n * rmqK n ≤ j / rmqB n - 1))
    (inSuperQueryProg n (j / rmqB n / rmqK n) (j / rmqB n / rmqK n * rmqK n) (j / rmqB n - 1)
      hlarge)
    ((microQueryProg n (j / rmqB n) 0 (j % rmqB n) hlarge).eval oracle)).trans
    (countQueries_inSuperQueryProg hlarge oracle).le
  have c3 := (countQueries_optProg_le oracle
    (decide (i / rmqB n / rmqK n + 1 ≤ j / rmqB n / rmqK n - 1))
    (topSuperQueryProg n (i / rmqB n / rmqK n + 1) (j / rmqB n / rmqK n - 1))
    ((microQueryProg n (i / rmqB n) (i % rmqB n) (rmqB n - 1) hlarge).eval oracle)).trans
    (countQueries_topSuperQueryProg n _ _ oracle).le
  omega

/-- **`O(1)` query-time bound for Query (i) of Lemma 5**: `rmqProg n i j` makes at most `25`
primitive queries against ANY oracle. -/
theorem countQueries_rmqProg_le (n i j : ℕ)
    (oracle : {ι : Type} → RMQQuery (rmqWordWidth n) ι → ι) :
    (rmqProg n i j).countQueries oracle ≤ 25 := by
  unfold rmqProg
  split_ifs with h1
  · simp [askBits]
  · dsimp only
    split_ifs
    · rw [countQueries_microQueryProg]; decide
    · exact (countQueries_rmqSameSuperProg_le n i j (Nat.le_of_not_lt h1) oracle).trans (by decide)
    · exact countQueries_rmqDiffSuperProg_le n i j (Nat.le_of_not_lt h1) oracle

/-- **`O(log n)` query-time bound for PSV (Query (ii) of Lemma 5)**. -/
theorem countQueries_psvProg_le (n t : ℕ)
    (oracle : {ι : Type} → RMQQuery (rmqWordWidth n) ι → ι) :
    (psvProg n t).countQueries oracle ≤ 26 * (Nat.log 2 n + 1) := by
  unfold psvProg
  dsimp only
  split_ifs with h0
  · simp
  · simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
    have hstep : ∀ m, 0 ≤ m → m < min t n →
        (do let idx ← rmqProg n m (min t n - 1); askLtThresh idx).countQueries oracle ≤ 26 := by
      intro m _ _
      simp only [FreeM.countQueries_bind, askLtThresh, FreeM.countQueries_lift]
      have := countQueries_rmqProg_le n m (min t n - 1) oracle
      omega
    have hlb := Cslib.Query.countQueries_lowerBoundBy_le oracle _ hstep
    simp only [Nat.sub_zero] at hlb
    exact hlb.trans (Nat.mul_le_mul_left 26
      (Nat.add_le_add_right (Nat.log_mono_right (min_le_right t n)) 1))

/-- **`O(log n)` query-time bound for NSV (Query (ii) of Lemma 5)**. -/
theorem countQueries_nsvProg_le (n t : ℕ)
    (oracle : {ι : Type} → RMQQuery (rmqWordWidth n) ι → ι) :
    (nsvProg n t).countQueries oracle ≤ 26 * (Nat.log 2 n + 1) := by
  unfold nsvProg
  split_ifs with h0
  · simp
  · simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
    have hstep : ∀ m, t + 1 ≤ m → m < n →
        (do let idx ← rmqProg n (t + 1) m; let lt ← askLtThresh idx; pure (!lt)).countQueries
          oracle ≤ 26 := by
      intro m _ _
      simp only [FreeM.countQueries_bind, askLtThresh, FreeM.countQueries_lift,
        FreeM.countQueries_pure, add_zero]
      have := countQueries_rmqProg_le n (t + 1) m oracle
      omega
    have hlb := Cslib.Query.countQueries_lowerBoundBy_le oracle _ hstep
    exact hlb.trans (Nat.mul_le_mul_left 26
      (Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le n (t + 1))) 1))

private theorem eval_pickMin_spec {n : ℕ} (A : Fin n → α) (c : α) {p q : ℕ}
    (hp : p < n) (hq : q < n) :
    let res := (pickMin p q).eval (rmqOracle A c)
    (res = p ∨ res = q) ∧
    ∀ (hres : res < n), A ⟨res, hres⟩ = min (A ⟨p, hp⟩) (A ⟨q, hq⟩) := by
  simp only [pickMin, askCmp, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, rmqOracle,
    hp, hq, and_self, ↓reduceDIte]
  by_cases hle : A ⟨p, hp⟩ ≤ A ⟨q, hq⟩
  · simp only [hle, decide_true, ↓reduceIte, true_or, true_and]
    intro _
    exact (min_eq_left hle).symm
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, or_true, true_and]
    intro _
    exact (min_eq_right (le_of_not_ge hle)).symm

private theorem eval_pickMinList_spec {n : ℕ} (A : Fin n → α) (c : α) (p : ℕ) (qs : List ℕ)
    (hp : p < n) (hqs : ∀ q ∈ qs, q < n) :
    let res := (pickMinList p qs).eval (rmqOracle A c)
    res ∈ p :: qs ∧
    ∀ (hres : res < n), A ⟨res, hres⟩ ≤ A ⟨p, hp⟩ ∧
      ∀ q (hq : q ∈ qs), A ⟨res, hres⟩ ≤ A ⟨q, hqs q hq⟩ := by
  induction qs generalizing p with
  | nil =>
    simp only [pickMinList, FreeM.eval_pure, List.mem_singleton, true_and, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    intro _; exact le_rfl
  | cons q qs ih =>
    have hq : q < n := hqs q (List.mem_cons_self ..)
    have hqs' : ∀ x ∈ qs, x < n := fun x hx ↦ hqs x (List.mem_cons_of_mem _ hx)
    obtain ⟨hmem_pq, hmin_pq⟩ := eval_pickMin_spec A c hp hq
    set best := (pickMin p q).eval (rmqOracle A c)
    have hbest_lt : best < n := by rcases hmem_pq with h | h <;> omega
    have hbest_eq : A ⟨best, hbest_lt⟩ = min (A ⟨p, hp⟩) (A ⟨q, hq⟩) := hmin_pq hbest_lt
    obtain ⟨hmem_res, hres_le⟩ := ih best hbest_lt hqs'
    simp only [pickMinList, FreeM.eval_bind]
    change (pickMinList best qs).eval (rmqOracle A c) ∈ p :: q :: qs ∧ _
    refine ⟨?_, fun hres ↦ ?_⟩
    · simp only [List.mem_cons] at hmem_res ⊢
      rcases hmem_res with h1 | hrest
      · rw [h1]
        rcases hmem_pq with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr hrest)
    · obtain ⟨hle_best, hle_qs⟩ := hres_le hres
      rw [hbest_eq, le_min_iff] at hle_best
      refine ⟨hle_best.1, fun x hx ↦ ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hle_best.2
      · exact hle_qs x hx'

private theorem eval_microQueryProg {n m l r : ℕ} (A : Fin n → α) (c : α)
    (hn : rmqSmallThreshold ≤ n) (hm : m < rmqNumMicro n) (hl : l < rmqB n) (hr : r < rmqB n) :
    (microQueryProg n m l r hn).eval (rmqOracle A c) =
      m * rmqB n + decodeArgminClamped (rmqB n) (stackCodeNat (microBlockVals A m)) l r := by
  simp only [microQueryProg, askBits, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, rmqOracle]
  rw [readBitsFrom_rmqAugBits_comp1 A hn hm]
  rw [readBitsFrom_rmqAugBits_comp2 A hn (stackCodeNat_lt _) hl hr]

private theorem eval_microQueryProg_spec {n m l r : ℕ} (A : Fin n → α) (c : α)
    (hn : rmqSmallThreshold ≤ n) (hm : m < rmqNumMicro n)
    (hlr : l ≤ r) (hr : r < rmqB n) (hstart : m * rmqB n + l < n) :
    let p := (microQueryProg n m l r hn).eval (rmqOracle A c)
    m * rmqB n + l ≤ p ∧ p ≤ m * rmqB n + r ∧ p < n ∧
      ∀ (hp : p < n) (q : Fin n),
        m * rmqB n + l ≤ q.val → q.val ≤ m * rmqB n + r → A ⟨p, hp⟩ ≤ A q := by
  dsimp only
  rw [eval_microQueryProg A c hn hm (lt_of_le_of_lt hlr hr) hr]
  exact microRangeArgmin_spec A hlr hr hstart

private theorem eval_inSuperQueryProg_spec {n s m₁ m₂ : ℕ} (A : Fin n → α) (c : α)
    (hn : rmqSmallThreshold ≤ n) (hs : s < rmqNumSuper n)
    (hm1_ge : s * rmqK n ≤ m₁) (hm12 : m₁ ≤ m₂) (hm2_lt : m₂ < (s + 1) * rmqK n)
    (hm2_micro : m₂ < rmqNumMicro n) :
    let p := (inSuperQueryProg n s m₁ m₂ hn).eval (rmqOracle A c)
    m₁ * rmqB n ≤ p ∧ p < (m₂ + 1) * rmqB n ∧ p < n ∧
      ∀ (hp : p < n) (q : Fin n),
        m₁ * rmqB n ≤ q.val → q.val < (m₂ + 1) * rmqB n → A ⟨p, hp⟩ ≤ A q := by
  have hb2 := two_le_rmqB hn
  have hk64 := sixtyfour_le_rmqK hn
  have hm2_sub : m₂ - s * rmqK n < rmqK n := by
    have hmul : (s + 1) * rmqK n = s * rmqK n + rmqK n := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hst := sparseTable_query_spec (superMicroVals A s) (l := m₁ - s * rmqK n)
    (r := m₂ - s * rmqK n) (by omega) hm2_sub
  set t := Nat.log 2 (m₂ - s * rmqK n - (m₁ - s * rmqK n) + 1)
  have ht_lt : t < sparseLevels (rmqK n) := hst.1
  have hpow_le : 2 ^ t ≤ m₂ - s * rmqK n - (m₁ - s * rmqK n) + 1 :=
    Nat.pow_log_le_self 2 (by omega)
  have hpow_pos : 0 < 2 ^ t := Nat.two_pow_pos t
  set r₁ := rangeArgmin (superMicroVals A s) (m₁ - s * rmqK n)
    (min (m₁ - s * rmqK n + 2 ^ t - 1) (rmqK n - 1))
  set r₂ := rangeArgmin (superMicroVals A s) (m₂ - s * rmqK n + 1 - 2 ^ t)
    (min (m₂ - s * rmqK n + 1 - 2 ^ t + 2 ^ t - 1) (rmqK n - 1))
  have hr1_range : m₁ - s * rmqK n ≤ r₁ ∧ r₁ ≤ m₂ - s * rmqK n := ⟨hst.2.1, hst.2.2.1⟩
  have hr2_range : m₁ - s * rmqK n ≤ r₂ ∧ r₂ ≤ m₂ - s * rmqK n := ⟨hst.2.2.2.1, hst.2.2.2.2.1⟩
  have hm_r1_lt : s * rmqK n + r₁ < rmqNumMicro n := by omega
  have hm_r2_lt : s * rmqK n + r₂ < rmqNumMicro n := by omega
  have hspec1 := microFullArgmin_spec A hn hm_r1_lt
  have hspec2 := microFullArgmin_spec A hn hm_r2_lt
  have heval_eq : (inSuperQueryProg n s m₁ m₂ hn).eval (rmqOracle A c) =
      (pickMin (microFullArgmin A (s * rmqK n + r₁))
        (microFullArgmin A (s * rmqK n + r₂))).eval (rmqOracle A c) := by
    simp only [inSuperQueryProg, askBits, FreeM.eval_bind, FreeM.eval_lift, rmqOracle]
    have ht_eq : Nat.log 2 (m₂ - s * rmqK n - (m₁ - s * rmqK n) + 1) = t := rfl
    rw [ht_eq]
    rw [readBitsFrom_rmqAugBits_comp3 A hn hs ht_lt (by omega)]
    rw [readBitsFrom_rmqAugBits_comp3 A hn hs ht_lt (by omega)]
    change (do
      let p₁ ← microQueryProg n (s * rmqK n + r₁) 0 (rmqB n - 1) hn
      let p₂ ← microQueryProg n (s * rmqK n + r₂) 0 (rmqB n - 1) hn
      pickMin p₁ p₂).eval (rmqOracle A c) = _
    simp only [FreeM.eval_bind,
      eval_microQueryProg (l := 0) (r := rmqB n - 1) A c hn hm_r1_lt (by omega) (by omega),
      eval_microQueryProg (l := 0) (r := rmqB n - 1) A c hn hm_r2_lt (by omega) (by omega),
      microFullArgmin_eq_decoded]
  dsimp only
  rw [heval_eq]
  obtain ⟨hmem_p, hmin_p⟩ := eval_pickMin_spec A c hspec1.2.2.1 hspec2.2.2.1
  set p := (pickMin (microFullArgmin A (s * rmqK n + r₁))
      (microFullArgmin A (s * rmqK n + r₂))).eval (rmqOracle A c)
  have hp_lt : p < n := by rcases hmem_p with h | h <;> omega
  have hp_bounds : m₁ * rmqB n ≤ p ∧ p < (m₂ + 1) * rmqB n := by
    rcases hmem_p with h | h
    · rw [h]
      exact ⟨le_trans (Nat.mul_le_mul_right (rmqB n) (by omega)) hspec1.1,
        lt_of_lt_of_le hspec1.2.1 (Nat.mul_le_mul_right (rmqB n) (by omega))⟩
    · rw [h]
      exact ⟨le_trans (Nat.mul_le_mul_right (rmqB n) (by omega)) hspec2.1,
        lt_of_lt_of_le hspec2.2.1 (Nat.mul_le_mul_right (rmqB n) (by omega))⟩
  refine ⟨hp_bounds.1, hp_bounds.2, hp_lt, fun hp q hq1 hq2 ↦ ?_⟩
  have hqm_ge : m₁ ≤ q.val / rmqB n := (Nat.le_div_iff_mul_le (by omega)).mpr hq1
  have hqm_le : q.val / rmqB n ≤ m₂ := by
    have : q.val / rmqB n < m₂ + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hq2
    omega
  let j := q.val / rmqB n - s * rmqK n
  have hj_lt : j < rmqK n := by omega
  have hmin_st := hst.2.2.2.2.2 (by omega) (by omega) ⟨j, hj_lt⟩ (by dsimp; omega) (by dsimp; omega)
  have hqm_eq : s * rmqK n + j = q.val / rmqB n := by omega
  have hqm_micro : s * rmqK n + j < rmqNumMicro n := by omega
  have hspec_q := microFullArgmin_spec A hn hqm_micro
  rw [superMicroVals_eq A hm_r1_lt hspec1.2.2.1,
      superMicroVals_eq A hm_r2_lt hspec2.2.2.1,
      superMicroVals_eq A hqm_micro hspec_q.2.2.1,
      ← WithTop.coe_min, WithTop.coe_le_coe] at hmin_st
  have hq_in_block : (s * rmqK n + j) * rmqB n ≤ q.val ∧
      q.val < (s * rmqK n + j + 1) * rmqB n := by
    rw [hqm_eq]
    have hdiv := Nat.div_add_mod q.val (rmqB n)
    have hmod := Nat.mod_lt q.val (by omega : 0 < rmqB n)
    have hcomm : q.val / rmqB n * rmqB n = rmqB n * (q.val / rmqB n) := Nat.mul_comm _ _
    have hmul : (q.val / rmqB n + 1) * rmqB n = rmqB n * (q.val / rmqB n) + rmqB n := by ring
    exact ⟨by omega, by omega⟩
  rw [hmin_p hp]
  exact hmin_st.trans (hspec_q.2.2.2 hspec_q.2.2.1 q hq_in_block.1 hq_in_block.2)

private theorem eval_topSuperQueryProg_spec {n s₁ s₂ : ℕ} (A : Fin n → α) (c : α)
    (hn : rmqSmallThreshold ≤ n) (hs12 : s₁ ≤ s₂) (hs2 : s₂ < rmqNumSuper n) :
    let B := rmqB n * rmqK n
    let p := (topSuperQueryProg n s₁ s₂).eval (rmqOracle A c)
    s₁ * B ≤ p ∧ p < (s₂ + 1) * B ∧ p < n ∧
      ∀ (hp : p < n) (q : Fin n),
        s₁ * B ≤ q.val → q.val < (s₂ + 1) * B → A ⟨p, hp⟩ ≤ A q := by
  have hb2 := two_le_rmqB hn
  have hk64 := sixtyfour_le_rmqK hn
  have hB_pos : 0 < rmqB n * rmqK n := by positivity
  have hst := sparseTable_query_spec (superBlockVals A) hs12 hs2
  set t := Nat.log 2 (s₂ - s₁ + 1)
  have ht_lt : t < sparseLevels (rmqNumSuper n) := hst.1
  have hpow_le : 2 ^ t ≤ s₂ - s₁ + 1 := Nat.pow_log_le_self 2 (by omega)
  have hpow_pos : 0 < 2 ^ t := Nat.two_pow_pos t
  set r₁ := rangeArgmin (superBlockVals A) s₁ (min (s₁ + 2 ^ t - 1) (rmqNumSuper n - 1))
  set r₂ := rangeArgmin (superBlockVals A) (s₂ + 1 - 2 ^ t)
    (min (s₂ + 1 - 2 ^ t + 2 ^ t - 1) (rmqNumSuper n - 1))
  have hr1_range : s₁ ≤ r₁ ∧ r₁ ≤ s₂ := ⟨hst.2.1, hst.2.2.1⟩
  have hr2_range : s₁ ≤ r₂ ∧ r₂ ≤ s₂ := ⟨hst.2.2.2.1, hst.2.2.2.2.1⟩
  have hspec1 := superFullArgmin_spec A hn (lt_of_le_of_lt hr1_range.2 hs2)
  have hspec2 := superFullArgmin_spec A hn (lt_of_le_of_lt hr2_range.2 hs2)
  have heval_eq : (topSuperQueryProg n s₁ s₂).eval (rmqOracle A c) =
      (pickMin (superFullArgmin A r₁) (superFullArgmin A r₂)).eval (rmqOracle A c) := by
    simp only [topSuperQueryProg, askBits, FreeM.eval_bind, FreeM.eval_lift, rmqOracle]
    have ht_eq : Nat.log 2 (s₂ - s₁ + 1) = t := rfl
    rw [ht_eq]
    rw [readBitsFrom_rmqAugBits_comp4 A hn ht_lt (by omega)]
    rw [readBitsFrom_rmqAugBits_comp4 A hn ht_lt (by omega)]
  dsimp only
  rw [heval_eq]
  obtain ⟨hmem_p, hmin_p⟩ := eval_pickMin_spec A c hspec1.2.2.1 hspec2.2.2.1
  set p := (pickMin (superFullArgmin A r₁) (superFullArgmin A r₂)).eval (rmqOracle A c)
  have hp_lt : p < n := by rcases hmem_p with h | h <;> omega
  have hp_bounds : s₁ * (rmqB n * rmqK n) ≤ p ∧ p < (s₂ + 1) * (rmqB n * rmqK n) := by
    rcases hmem_p with h | h
    · rw [h]
      exact ⟨le_trans (Nat.mul_le_mul_right _ hr1_range.1) hspec1.1,
        lt_of_lt_of_le hspec1.2.1 (Nat.mul_le_mul_right _ (by omega))⟩
    · rw [h]
      exact ⟨le_trans (Nat.mul_le_mul_right _ hr2_range.1) hspec2.1,
        lt_of_lt_of_le hspec2.2.1 (Nat.mul_le_mul_right _ (by omega))⟩
  refine ⟨hp_bounds.1, hp_bounds.2, hp_lt, fun hp q hq1 hq2 ↦ ?_⟩
  have hqs_ge : s₁ ≤ q.val / (rmqB n * rmqK n) := (Nat.le_div_iff_mul_le hB_pos).mpr hq1
  have hqs_le : q.val / (rmqB n * rmqK n) ≤ s₂ := by
    have : q.val / (rmqB n * rmqK n) < s₂ + 1 := (Nat.div_lt_iff_lt_mul hB_pos).mpr hq2
    omega
  have hqs_lt : q.val / (rmqB n * rmqK n) < rmqNumSuper n := lt_of_le_of_lt hqs_le hs2
  have hmin_st := hst.2.2.2.2.2 (lt_of_le_of_lt hr1_range.2 hs2) (lt_of_le_of_lt hr2_range.2 hs2)
    ⟨q.val / (rmqB n * rmqK n), hqs_lt⟩ hqs_ge hqs_le
  have hspec_q := superFullArgmin_spec A hn hqs_lt
  rw [superBlockVals_eq A hspec1.2.2.1,
      superBlockVals_eq A hspec2.2.2.1,
      superBlockVals_eq A hspec_q.2.2.1,
      ← WithTop.coe_min, WithTop.coe_le_coe] at hmin_st
  have hq_in : q.val / (rmqB n * rmqK n) * (rmqB n * rmqK n) ≤ q.val ∧
      q.val < (q.val / (rmqB n * rmqK n) + 1) * (rmqB n * rmqK n) := by
    have hdiv := Nat.div_add_mod q.val (rmqB n * rmqK n)
    have hmod := Nat.mod_lt q.val hB_pos
    have hcomm : q.val / (rmqB n * rmqK n) * (rmqB n * rmqK n) =
        (rmqB n * rmqK n) * (q.val / (rmqB n * rmqK n)) := Nat.mul_comm _ _
    have hmul : (q.val / (rmqB n * rmqK n) + 1) * (rmqB n * rmqK n) =
        (rmqB n * rmqK n) * (q.val / (rmqB n * rmqK n)) + rmqB n * rmqK n := by ring
    exact ⟨by omega, by omega⟩
  rw [hmin_p hp]
  exact hmin_st.trans (hspec_q.2.2.2 hspec_q.2.2.1 q hq_in.1 hq_in.2)

private theorem eval_rmqSameSuperProg_spec {n : ℕ} (A : Fin n → α) (c : α) {i j : ℕ}
    (hlarge : rmqSmallThreshold ≤ n) (hij : i ≤ j) (hj : j < n)
    (hmi_lt : i / rmqB n < j / rmqB n) (hsame_s : i / rmqB n / rmqK n = j / rmqB n / rmqK n)
    (hmi_m : i / rmqB n < rmqNumMicro n) (hmj_m : j / rmqB n < rmqNumMicro n)
    (hsi_s : i / rmqB n / rmqK n < rmqNumSuper n) :
    let p := (rmqSameSuperProg n i j hlarge).eval (rmqOracle A c)
    i ≤ p ∧ p ≤ j ∧
      ∀ (hp : p < n) (q : Fin n), i ≤ q.val → q.val ≤ j → A ⟨p, hp⟩ ≤ A q := by
  have hb2 := two_le_rmqB hlarge
  have hk64 := sixtyfour_le_rmqK hlarge
  have hi_eq : i / rmqB n * rmqB n + i % rmqB n = i := by
    have := Nat.div_add_mod i (rmqB n); linarith
  have hj_eq : j / rmqB n * rmqB n + j % rmqB n = j := by
    have := Nat.div_add_mod j (rmqB n); linarith
  have hmi1_mul : (i / rmqB n + 1) * rmqB n = i / rmqB n * rmqB n + rmqB n := by
    rw [Nat.add_mul, Nat.one_mul]
  have hmi1_le_mj : (i / rmqB n + 1) * rmqB n ≤ j / rmqB n * rmqB n :=
    Nat.mul_le_mul_right (rmqB n) hmi_lt
  have hL := eval_microQueryProg_spec A c hlarge hmi_m
    (Nat.le_sub_one_of_lt (Nat.mod_lt i (by omega : 0 < rmqB n))) (by omega) (by omega)
  have hR := eval_microQueryProg_spec A c hlarge hmj_m
    (Nat.zero_le _) (Nat.mod_lt j (by omega : 0 < rmqB n)) (by omega)
  set pL := (microQueryProg n (i / rmqB n) (i % rmqB n) (rmqB n - 1) hlarge).eval (rmqOracle A c)
  set pR := (microQueryProg n (j / rmqB n) 0 (j % rmqB n) hlarge).eval (rmqOracle A c)
  have hpL_range : i ≤ pL ∧ pL < (i / rmqB n + 1) * rmqB n := ⟨by omega, by omega⟩
  have hpR_range : j / rmqB n * rmqB n ≤ pR ∧ pR ≤ j := ⟨by omega, by omega⟩
  set pM := (optProg (decide (i / rmqB n + 1 ≤ j / rmqB n - 1))
    (inSuperQueryProg n (i / rmqB n / rmqK n) (i / rmqB n + 1) (j / rmqB n - 1) hlarge) pL).eval
    (rmqOracle A c)
  have hM_ok : i ≤ pM ∧ pM ≤ j ∧ pM < n ∧
      ∀ (h : pM < n) (q : Fin n), (i / rmqB n + 1) * rmqB n ≤ q.val →
        q.val < j / rmqB n * rmqB n → A ⟨pM, h⟩ ≤ A q := by
    dsimp only [pM, optProg]
    by_cases hmid : i / rmqB n + 1 ≤ j / rmqB n - 1
    · simp only [hmid, decide_true, ↓reduceIte]
      have hmj_pos : 1 ≤ j / rmqB n := Nat.lt_of_le_of_lt (Nat.zero_le _) hmi_lt
      have hM := eval_inSuperQueryProg_spec A c hlarge hsi_s
        (by have := Nat.div_mul_le_self (i / rmqB n) (rmqK n); omega) hmid
        (by
          have h1 : j / rmqB n / rmqK n * rmqK n + j / rmqB n % rmqK n = j / rmqB n := by
            have := Nat.div_add_mod (j / rmqB n) (rmqK n); linarith
          have h2 : j / rmqB n % rmqK n < rmqK n := Nat.mod_lt _ (by omega)
          rw [← hsame_s] at h1
          have h3 : (i / rmqB n / rmqK n + 1) * rmqK n =
              i / rmqB n / rmqK n * rmqK n + rmqK n := by rw [Nat.add_mul, Nat.one_mul]
          omega)
        (by omega)
      have hmj_sub : j / rmqB n - 1 + 1 = j / rmqB n := by omega
      rw [hmj_sub] at hM
      exact ⟨by omega, by omega, hM.2.2.1, hM.2.2.2⟩
    · simp only [hmid, decide_false, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure]
      refine ⟨hpL_range.1, by omega, hL.2.2.1, fun _ q hq1 hq2 ↦ ?_⟩
      have hmj_eq : j / rmqB n = i / rmqB n + 1 := by omega
      rw [hmj_eq] at hq2
      omega
  have heval_eq : (rmqSameSuperProg n i j hlarge).eval (rmqOracle A c) =
      (pickMinList pL [pM, pR]).eval (rmqOracle A c) := by
    simp only [rmqSameSuperProg, FreeM.eval_bind]; rfl
  dsimp only
  rw [heval_eq]
  obtain ⟨hmem, hle_all⟩ := eval_pickMinList_spec A c pL [pM, pR] hL.2.2.1 (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hM_ok.2.2.1
    · exact hR.2.2.1)
  refine ⟨?_, ?_, fun hp q hq1 hq2 ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> rw [h] <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> rw [h] <;> omega
  · obtain ⟨hleL, hleRest⟩ := hle_all hp
    have hleM := hleRest pM (by simp)
    have hleR := hleRest pR (by simp)
    by_cases hqL : q.val < (i / rmqB n + 1) * rmqB n
    · exact hleL.trans (hL.2.2.2 hL.2.2.1 q (by omega) (by omega))
    · by_cases hqM : q.val < j / rmqB n * rmqB n
      · exact hleM.trans (hM_ok.2.2.2 hM_ok.2.2.1 q (by omega) hqM)
      · exact hleR.trans (hR.2.2.2 hR.2.2.1 q (by omega) (by omega))

private theorem eval_rmqDiffSuperProg_spec {n : ℕ} (A : Fin n → α) (c : α) {i j : ℕ}
    (hlarge : rmqSmallThreshold ≤ n) (hij : i ≤ j) (hj : j < n)
    (hsi_lt : i / rmqB n / rmqK n < j / rmqB n / rmqK n)
    (hmi_m : i / rmqB n < rmqNumMicro n) (hmj_m : j / rmqB n < rmqNumMicro n)
    (hsi_s : i / rmqB n / rmqK n < rmqNumSuper n) (hsj_s : j / rmqB n / rmqK n < rmqNumSuper n) :
    let p := (rmqDiffSuperProg n i j hlarge).eval (rmqOracle A c)
    i ≤ p ∧ p ≤ j ∧
      ∀ (hp : p < n) (q : Fin n), i ≤ q.val → q.val ≤ j → A ⟨p, hp⟩ ≤ A q := by
  have hb2 := two_le_rmqB hlarge
  have hk64 := sixtyfour_le_rmqK hlarge
  have hi_eq : i / rmqB n * rmqB n + i % rmqB n = i := by
    have := Nat.div_add_mod i (rmqB n); linarith
  have hj_eq : j / rmqB n * rmqB n + j % rmqB n = j := by
    have := Nat.div_add_mod j (rmqB n); linarith
  have hmi_lt_si1 : i / rmqB n < (i / rmqB n / rmqK n + 1) * rmqK n := by
    have h1 := Nat.div_add_mod (i / rmqB n) (rmqK n)
    have h2 := Nat.mod_lt (i / rmqB n) (by omega : 0 < rmqK n)
    have h3 : (i / rmqB n / rmqK n + 1) * rmqK n =
        i / rmqB n / rmqK n * rmqK n + rmqK n := by rw [Nat.add_mul, Nat.one_mul]
    have h4 : i / rmqB n / rmqK n * rmqK n = rmqK n * (i / rmqB n / rmqK n) := Nat.mul_comm _ _
    omega
  have hsi1_le_sj : (i / rmqB n / rmqK n + 1) * rmqK n ≤ j / rmqB n / rmqK n * rmqK n :=
    Nat.mul_le_mul_right (rmqK n) hsi_lt
  have hsj_le_mj : j / rmqB n / rmqK n * rmqK n ≤ j / rmqB n :=
    Nat.div_mul_le_self (j / rmqB n) (rmqK n)
  have hmi1_le_si1 : (i / rmqB n + 1) * rmqB n ≤ ((i / rmqB n / rmqK n + 1) * rmqK n) * rmqB n :=
    Nat.mul_le_mul_right (rmqB n) hmi_lt_si1
  have hsi1_le_sjb : ((i / rmqB n / rmqK n + 1) * rmqK n) * rmqB n ≤
      (j / rmqB n / rmqK n * rmqK n) * rmqB n :=
    Nat.mul_le_mul_right (rmqB n) hsi1_le_sj
  have hsjb_le_mjb : (j / rmqB n / rmqK n * rmqK n) * rmqB n ≤ j / rmqB n * rmqB n :=
    Nat.mul_le_mul_right (rmqB n) hsj_le_mj
  have hmi1_mul : (i / rmqB n + 1) * rmqB n = i / rmqB n * rmqB n + rmqB n := by
    rw [Nat.add_mul, Nat.one_mul]
  have hsi1_pos : 1 ≤ (i / rmqB n / rmqK n + 1) * rmqK n := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hL := eval_microQueryProg_spec A c hlarge hmi_m
    (Nat.le_sub_one_of_lt (Nat.mod_lt i (by omega : 0 < rmqB n))) (by omega) (by omega)
  have hR := eval_microQueryProg_spec A c hlarge hmj_m
    (Nat.zero_le _) (Nat.mod_lt j (by omega : 0 < rmqB n)) (by omega)
  set pL := (microQueryProg n (i / rmqB n) (i % rmqB n) (rmqB n - 1) hlarge).eval (rmqOracle A c)
  set pR := (microQueryProg n (j / rmqB n) 0 (j % rmqB n) hlarge).eval (rmqOracle A c)
  have hpL_range : i ≤ pL ∧ pL < (i / rmqB n + 1) * rmqB n := ⟨by omega, by omega⟩
  have hpR_range : j / rmqB n * rmqB n ≤ pR ∧ pR ≤ j := ⟨by omega, by omega⟩
  have hsi_end_m : (i / rmqB n / rmqK n + 1) * rmqK n - 1 < rmqNumMicro n := by omega
  set pLM := (optProg (decide (i / rmqB n + 1 ≤ (i / rmqB n / rmqK n + 1) * rmqK n - 1))
    (inSuperQueryProg n (i / rmqB n / rmqK n) (i / rmqB n + 1)
      ((i / rmqB n / rmqK n + 1) * rmqK n - 1) hlarge) pL).eval (rmqOracle A c)
  set pRM := (optProg (decide (j / rmqB n / rmqK n * rmqK n ≤ j / rmqB n - 1))
    (inSuperQueryProg n (j / rmqB n / rmqK n) (j / rmqB n / rmqK n * rmqK n)
      (j / rmqB n - 1) hlarge) pR).eval (rmqOracle A c)
  set pTop := (optProg (decide (i / rmqB n / rmqK n + 1 ≤ j / rmqB n / rmqK n - 1))
    (topSuperQueryProg n (i / rmqB n / rmqK n + 1) (j / rmqB n / rmqK n - 1)) pL).eval
    (rmqOracle A c)
  have hLM_ok : i ≤ pLM ∧ pLM ≤ j ∧ pLM < n ∧
      ∀ (h : pLM < n) (q : Fin n), (i / rmqB n + 1) * rmqB n ≤ q.val →
        q.val < ((i / rmqB n / rmqK n + 1) * rmqK n) * rmqB n → A ⟨pLM, h⟩ ≤ A q := by
    dsimp only [pLM, optProg]
    by_cases hcond : i / rmqB n + 1 ≤ (i / rmqB n / rmqK n + 1) * rmqK n - 1
    · simp only [hcond, decide_true, ↓reduceIte]
      have hsp := eval_inSuperQueryProg_spec A c hlarge hsi_s
        (by have := Nat.div_mul_le_self (i / rmqB n) (rmqK n); omega) hcond (by omega) hsi_end_m
      have hsub1 : (i / rmqB n / rmqK n + 1) * rmqK n - 1 + 1 =
          (i / rmqB n / rmqK n + 1) * rmqK n := by omega
      rw [hsub1] at hsp
      exact ⟨by omega, by omega, hsp.2.2.1, hsp.2.2.2⟩
    · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure]
      refine ⟨hpL_range.1, by omega, hL.2.2.1, fun _ q hq1 hq2 ↦ ?_⟩
      have h1 : (i / rmqB n / rmqK n + 1) * rmqK n ≤ i / rmqB n + 1 := by omega
      have h2 := Nat.mul_le_mul_right (rmqB n) h1
      omega
  have hRM_ok : i ≤ pRM ∧ pRM ≤ j ∧ pRM < n ∧
      ∀ (h : pRM < n) (q : Fin n), (j / rmqB n / rmqK n * rmqK n) * rmqB n ≤ q.val →
        q.val < j / rmqB n * rmqB n → A ⟨pRM, h⟩ ≤ A q := by
    dsimp only [pRM, optProg]
    by_cases hcond : j / rmqB n / rmqK n * rmqK n ≤ j / rmqB n - 1
    · simp only [hcond, decide_true, ↓reduceIte]
      have hsp := eval_inSuperQueryProg_spec A c hlarge hsj_s le_rfl hcond
        (by
          have h1 := Nat.div_add_mod (j / rmqB n) (rmqK n)
          have h2 := Nat.mod_lt (j / rmqB n) (by omega : 0 < rmqK n)
          have h3 : (j / rmqB n / rmqK n + 1) * rmqK n =
              j / rmqB n / rmqK n * rmqK n + rmqK n := by rw [Nat.add_mul, Nat.one_mul]
          have h4 : j / rmqB n / rmqK n * rmqK n = rmqK n * (j / rmqB n / rmqK n) :=
            Nat.mul_comm _ _
          omega)
        (by omega)
      have hsub1 : j / rmqB n - 1 + 1 = j / rmqB n := by omega
      rw [hsub1] at hsp
      exact ⟨by omega, by omega, hsp.2.2.1, hsp.2.2.2⟩
    · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure]
      refine ⟨by omega, hpR_range.2, hR.2.2.1, fun _ q hq1 hq2 ↦ ?_⟩
      have h1 : j / rmqB n ≤ j / rmqB n / rmqK n * rmqK n := by omega
      have h2 := Nat.mul_le_mul_right (rmqB n) h1
      omega
  have hTop_ok : i ≤ pTop ∧ pTop ≤ j ∧ pTop < n ∧
      ∀ (h : pTop < n) (q : Fin n),
        ((i / rmqB n / rmqK n + 1) * rmqK n) * rmqB n ≤ q.val →
        q.val < (j / rmqB n / rmqK n * rmqK n) * rmqB n → A ⟨pTop, h⟩ ≤ A q := by
    dsimp only [pTop, optProg]
    by_cases hcond : i / rmqB n / rmqK n + 1 ≤ j / rmqB n / rmqK n - 1
    · simp only [hcond, decide_true, ↓reduceIte]
      have hsj_pos : 1 ≤ j / rmqB n / rmqK n := Nat.lt_of_le_of_lt (Nat.zero_le _) hsi_lt
      have hsp := eval_topSuperQueryProg_spec A c hlarge hcond (by omega)
      dsimp only at hsp
      have hsub1 : j / rmqB n / rmqK n - 1 + 1 = j / rmqB n / rmqK n := by omega
      rw [hsub1] at hsp
      have hB1 : (i / rmqB n / rmqK n + 1) * (rmqB n * rmqK n) =
          ((i / rmqB n / rmqK n + 1) * rmqK n) * rmqB n := by ring
      have hB2 : j / rmqB n / rmqK n * (rmqB n * rmqK n) =
          (j / rmqB n / rmqK n * rmqK n) * rmqB n := by ring
      rw [hB1, hB2] at hsp
      exact ⟨by omega, by omega, hsp.2.2.1, hsp.2.2.2⟩
    · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure]
      refine ⟨hpL_range.1, by omega, hL.2.2.1, fun _ q hq1 hq2 ↦ ?_⟩
      have h1 : j / rmqB n / rmqK n ≤ i / rmqB n / rmqK n + 1 := by omega
      have h2 := Nat.mul_le_mul_right (rmqB n) (Nat.mul_le_mul_right (rmqK n) h1)
      omega
  have heval_eq : (rmqDiffSuperProg n i j hlarge).eval (rmqOracle A c) =
      (pickMinList pL [pLM, pTop, pRM, pR]).eval (rmqOracle A c) := by
    simp only [rmqDiffSuperProg, FreeM.eval_bind]; rfl
  dsimp only
  rw [heval_eq]
  obtain ⟨hmem, hle_all⟩ := eval_pickMinList_spec A c pL [pLM, pTop, pRM, pR] hL.2.2.1 (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hLM_ok.2.2.1
    · exact hTop_ok.2.2.1
    · exact hRM_ok.2.2.1
    · exact hR.2.2.1)
  refine ⟨?_, ?_, fun hp q hq1 hq2 ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h <;> rw [h] <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h <;> rw [h] <;> omega
  · obtain ⟨hleL, hleRest⟩ := hle_all hp
    have hleLM := hleRest pLM (by simp)
    have hleTop := hleRest pTop (by simp)
    have hleRM := hleRest pRM (by simp)
    have hleR := hleRest pR (by simp)
    by_cases h1 : q.val < (i / rmqB n + 1) * rmqB n
    · exact hleL.trans (hL.2.2.2 hL.2.2.1 q (by omega) (by omega))
    · by_cases h2 : q.val < ((i / rmqB n / rmqK n + 1) * rmqK n) * rmqB n
      · exact hleLM.trans (hLM_ok.2.2.2 hLM_ok.2.2.1 q (by omega) h2)
      · by_cases h3 : q.val < (j / rmqB n / rmqK n * rmqK n) * rmqB n
        · exact hleTop.trans (hTop_ok.2.2.2 hTop_ok.2.2.1 q (by omega) h3)
        · by_cases h4 : q.val < j / rmqB n * rmqB n
          · exact hleRM.trans (hRM_ok.2.2.2 hRM_ok.2.2.1 q (by omega) h4)
          · exact hleR.trans (hR.2.2.2 hR.2.2.1 q (by omega) (by omega))

/-- **Correctness of Query (i) of Lemma 5**: for any `A : Fin n → α` and `0 ≤ i ≤ j < n`,
`p = (rmqProg n i j).eval (rmqOracle A c)` satisfies `i ≤ p ≤ j` and achieves the exact minimum
of `A` on `[i, j]`. -/
theorem eval_rmqProg_spec {n : ℕ} (A : Fin n → α) (c : α) {i j : ℕ}
    (hij : i ≤ j) (hj : j < n) :
    let p := (rmqProg n i j).eval (rmqOracle A c)
    i ≤ p ∧ p ≤ j ∧
      ∀ (hp : p < n) (q : Fin n), i ≤ q.val → q.val ≤ j → A ⟨p, hp⟩ ≤ A q := by
  by_cases hsmall : n < rmqSmallThreshold
  · have heval : (rmqProg n i j).eval (rmqOracle A c) = rangeArgmin A i j := by
      unfold rmqProg
      simp only [hsmall, ↓reduceDIte, askBits, FreeM.eval_lift, rmqOracle]
      exact readBitsFrom_rmqAugBits_small A hsmall hij hj
    dsimp only
    rw [heval]
    exact rangeArgmin_spec A hij hj
  · have hlarge : rmqSmallThreshold ≤ n := Nat.le_of_not_lt hsmall
    have hb2 := two_le_rmqB hlarge
    have hmi_le_mj : i / rmqB n ≤ j / rmqB n := Nat.div_le_div_right hij
    have hmj_micro : j / rmqB n < rmqNumMicro n := div_lt_rmqNumMicro hlarge hj
    have hmi_micro : i / rmqB n < rmqNumMicro n := lt_of_le_of_lt hmi_le_mj hmj_micro
    have hsi_le_sj : i / rmqB n / rmqK n ≤ j / rmqB n / rmqK n := Nat.div_le_div_right hmi_le_mj
    have hsj_super : j / rmqB n / rmqK n < rmqNumSuper n := div_lt_rmqNumSuper hlarge hmj_micro
    have hsi_super : i / rmqB n / rmqK n < rmqNumSuper n := lt_of_le_of_lt hsi_le_sj hsj_super
    dsimp only
    unfold rmqProg
    simp only [hsmall, ↓reduceDIte]
    split_ifs with hsame_m hsame_s
    · have hi_eq : i / rmqB n * rmqB n + i % rmqB n = i := by
        have := Nat.div_add_mod i (rmqB n); linarith
      have hj_eq : i / rmqB n * rmqB n + j % rmqB n = j := by
        have := Nat.div_add_mod j (rmqB n)
        rw [hsame_m]
        linarith
      have hmod_le : i % rmqB n ≤ j % rmqB n := by omega
      have hsp := eval_microQueryProg_spec A c hlarge hmi_micro hmod_le
        (Nat.mod_lt j (by omega)) (by omega)
      refine ⟨by omega, by omega, fun hp q hq1 hq2 ↦ hsp.2.2.2 hp q (by omega) (by omega)⟩
    · exact eval_rmqSameSuperProg_spec A c hlarge hij hj (lt_of_le_of_ne hmi_le_mj hsame_m) hsame_s
        hmi_micro hmj_micro hsi_super
    · exact eval_rmqDiffSuperProg_spec A c hlarge hij hj (lt_of_le_of_ne hsi_le_sj hsame_s)
        hmi_micro hmj_micro hsi_super hsj_super

/-- **Correctness of PSV (Query (ii) of Lemma 5)**: `(psvProg n t).eval (rmqOracle A c)` returns
`some k` iff `k` is the largest index `< min t n` with `A[k] < c`, and `none` iff no such index
exists. -/
theorem eval_psvProg_spec {n : ℕ} (A : Fin n → α) (t : ℕ) (c : α) :
    match (psvProg n t).eval (rmqOracle A c) with
    | none => ∀ (k : Fin n), k.val < t → c ≤ A k
    | some k => ∃ hk : k < n, k < t ∧ A ⟨k, hk⟩ < c ∧
        ∀ (k' : Fin n), k < k'.val → k'.val < t → c ≤ A k' := by
  unfold psvProg
  dsimp only
  set hi := min t n
  by_cases h0 : hi = 0
  · simp only [h0, ↓reduceIte, FreeM.eval_pure]
    intro k hkt
    have : k.val < hi := lt_min hkt k.isLt
    omega
  · simp only [h0, ↓reduceIte, FreeM.eval_bind, Cslib.Query.eval_lowerBoundBy, FreeM.eval_pure]
    let pred : ℕ → Bool := fun m ↦
      (askLtThresh ((rmqProg n m (hi - 1)).eval (rmqOracle A c))).eval (rmqOracle A c)
    have hpred_iff : ∀ m < hi,
        (pred m = true ↔ ∃ (q : Fin n), m ≤ q.val ∧ q.val < hi ∧ A q < c) := by
      intro m hm
      have hsp := eval_rmqProg_spec A c (i := m) (j := hi - 1) (by omega) (by omega)
      set p := (rmqProg n m (hi - 1)).eval (rmqOracle A c)
      have hp_ge : m ≤ p := hsp.1
      have hp_le : p ≤ hi - 1 := hsp.2.1
      have hp_lt : p < n := by omega
      have hpred_eq : pred m = decide (A ⟨p, hp_lt⟩ < c) := by
        simp only [pred, askLtThresh, FreeM.eval_lift, rmqOracle]
        change (if h : p < n then decide (A ⟨p, h⟩ < c) else false) = decide (A ⟨p, hp_lt⟩ < c)
        simp only [hp_lt, ↓reduceDIte]
      rw [hpred_eq, decide_eq_true_eq]
      constructor
      · intro hlt
        exact ⟨⟨p, hp_lt⟩, hp_ge, by dsimp; omega, hlt⟩
      · rintro ⟨q, hq1, hq2, hqlt⟩
        exact lt_of_le_of_lt (hsp.2.2 hp_lt q hq1 (by omega)) hqlt
    have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < hi → pred m' = true → pred m = true := by
      intro m m' _ hmm' hm' htrue
      obtain ⟨q, hq1, hq2, hqlt⟩ := (hpred_iff m' hm').mp htrue
      exact (hpred_iff m (lt_of_le_of_lt hmm' hm')).mpr ⟨q, le_trans hmm' hq1, hq2, hqlt⟩
    obtain ⟨_, hr_le, htrue_lt, hfalse_ge⟩ :=
      Cslib.Algorithms.Lean.lowerBound_spec pred (lo := 0) (hi := hi) hmono
    set r := Cslib.Algorithms.Lean.lowerBound pred 0 hi
    have hr_le_hi : r ≤ hi := by simpa only [Nat.max_eq_right (Nat.zero_le hi)] using hr_le
    change (match (if r = 0 then none else some (r - 1)) with
      | none => ∀ (k : Fin n), k.val < t → c ≤ A k
      | some k => ∃ hk : k < n, k < t ∧ A ⟨k, hk⟩ < c ∧
          ∀ (k' : Fin n), k < k'.val → k'.val < t → c ≤ A k')
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte]
      intro k hkt
      by_contra hlt
      have htrue : pred 0 = true :=
        (hpred_iff 0 (by omega)).mpr ⟨k, Nat.zero_le _, lt_min hkt k.isLt, lt_of_not_ge hlt⟩
      have hfalse : pred 0 = false := hfalse_ge 0 (by omega) (by omega)
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    · simp only [hr0, ↓reduceIte]
      have hrm1_lt : r - 1 < hi := by omega
      have hrm1_lt_n : r - 1 < n := lt_of_lt_of_le hrm1_lt (min_le_right t n)
      have hrm1_lt_t : r - 1 < t := lt_of_lt_of_le hrm1_lt (min_le_left t n)
      have hge_c : ∀ (k' : Fin n), r - 1 < k'.val → k'.val < t → c ≤ A k' := by
        intro k' hk1 hk2
        have hk'_hi : k'.val < hi := lt_min hk2 k'.isLt
        have hk'_ge : r ≤ k'.val := by omega
        by_contra hlt
        have htrue : pred k'.val = true :=
          (hpred_iff k'.val hk'_hi).mpr ⟨k', le_rfl, hk'_hi, lt_of_not_ge hlt⟩
        have hfalse : pred k'.val = false := hfalse_ge k'.val hk'_ge hk'_hi
        rw [htrue] at hfalse
        exact Bool.noConfusion hfalse
      obtain ⟨q, hq1, hq2, hqlt⟩ :=
        (hpred_iff (r - 1) hrm1_lt).mp (htrue_lt (r - 1) (Nat.zero_le _) (by omega))
      have hq_eq : q = ⟨r - 1, hrm1_lt_n⟩ := by
        apply Fin.ext
        rcases eq_or_lt_of_le hq1 with heq | hgt
        · exact heq.symm
        · exact (not_lt_of_ge (hge_c q hgt (lt_of_lt_of_le hq2 (min_le_left t n))) hqlt).elim
      exact ⟨hrm1_lt_n, hrm1_lt_t, hq_eq ▸ hqlt, hge_c⟩

/-- **Correctness of NSV (Query (ii) of Lemma 5)**: `(nsvProg n t).eval (rmqOracle A c)` returns
`some k` iff `k` is the smallest index `> t` (`< n`) with `A[k] < c`, and `none` iff no such index
exists. -/
theorem eval_nsvProg_spec {n : ℕ} (A : Fin n → α) (t : ℕ) (c : α) :
    match (nsvProg n t).eval (rmqOracle A c) with
    | none => ∀ (k : Fin n), t < k.val → c ≤ A k
    | some k => ∃ hk : k < n, t < k ∧ A ⟨k, hk⟩ < c ∧
        ∀ (k' : Fin n), t < k'.val → k'.val < k → c ≤ A k' := by
  unfold nsvProg
  by_cases h0 : n ≤ t + 1
  · simp only [h0, ↓reduceIte, FreeM.eval_pure]
    intro k hkt
    omega
  · simp only [h0, ↓reduceIte, FreeM.eval_bind, Cslib.Query.eval_lowerBoundBy, FreeM.eval_pure]
    let pred : ℕ → Bool := fun m ↦
      !(askLtThresh ((rmqProg n (t + 1) m).eval (rmqOracle A c))).eval (rmqOracle A c)
    have hpred_iff : ∀ m, t + 1 ≤ m → m < n →
        (pred m = true ↔ ∀ (q : Fin n), t + 1 ≤ q.val → q.val ≤ m → c ≤ A q) := by
      intro m hm1 hm2
      have hsp := eval_rmqProg_spec A c (i := t + 1) (j := m) hm1 hm2
      set p := (rmqProg n (t + 1) m).eval (rmqOracle A c)
      have hp_ge : t + 1 ≤ p := hsp.1
      have hp_le : p ≤ m := hsp.2.1
      have hp_lt : p < n := by omega
      have hpred_eq : pred m = !decide (A ⟨p, hp_lt⟩ < c) := by
        simp only [pred, askLtThresh, FreeM.eval_lift, rmqOracle]
        change (!(if h : p < n then decide (A ⟨p, h⟩ < c) else false)) = _
        simp only [hp_lt, ↓reduceDIte]
      rw [hpred_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      constructor
      · intro hge q hq1 hq2
        exact hge.trans (hsp.2.2 hp_lt q hq1 hq2)
      · intro hall
        exact hall ⟨p, hp_lt⟩ hp_ge hp_le
    have hmono : ∀ m m', t + 1 ≤ m → m ≤ m' → m' < n → pred m' = true → pred m = true := by
      intro m m' hm1 hmm' hm' htrue
      have hall := (hpred_iff m' (le_trans hm1 hmm') hm').mp htrue
      exact (hpred_iff m hm1 (lt_of_le_of_lt hmm' hm')).mpr
        fun q hq1 hq2 ↦ hall q hq1 (le_trans hq2 hmm')
    obtain ⟨hk_ge, hk_le, htrue_lt, hfalse_ge⟩ :=
      Cslib.Algorithms.Lean.lowerBound_spec pred (lo := t + 1) (hi := n) hmono
    set k := Cslib.Algorithms.Lean.lowerBound pred (t + 1) n
    change (match (if k < n then some k else none) with
      | none => ∀ (q : Fin n), t < q.val → c ≤ A q
      | some k' => ∃ hk : k' < n, t < k' ∧ A ⟨k', hk⟩ < c ∧
          ∀ (q : Fin n), t < q.val → q.val < k' → c ≤ A q)
    by_cases hkn : k < n
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hkn).elim)]; dsimp only
      have hge_lt : ∀ (k' : Fin n), t < k'.val → k'.val < k → c ≤ A k' := by
        intro k' hk'1 hk'2
        exact ((hpred_iff k'.val (by omega) k'.isLt).mp (htrue_lt k'.val (by omega) hk'2))
          k' (by omega) le_rfl
      have hfalse : pred k = false := hfalse_ge k le_rfl hkn
      have hlt_k : A ⟨k, hkn⟩ < c := by
        by_contra hnot
        have hck : c ≤ A ⟨k, hkn⟩ := le_of_not_gt hnot
        have htrue : pred k = true := (hpred_iff k hk_ge hkn).mpr fun q hq1 hq2 ↦ by
          rcases Nat.lt_or_eq_of_le hq2 with hlt | heq
          · exact hge_lt q (by omega) hlt
          · have : q = ⟨k, hkn⟩ := Fin.ext heq
            rwa [this]
        rw [htrue] at hfalse
        exact Bool.noConfusion hfalse
      exact ⟨hkn, by omega, hlt_k, hge_lt⟩
    · simp only [hkn, ↓reduceIte]
      intro q hqt
      have hqk : q.val < k := by
        have hk_ge_n : n ≤ k := Nat.le_of_not_lt hkn
        exact lt_of_lt_of_le q.isLt hk_ge_n
      exact ((hpred_iff q.val (by omega) q.isLt).mp (htrue_lt q.val (by omega) hqk))
        q (by omega) le_rfl

/-- **Lemma 5 (`\label{lem:rmq}`, `main.tex:322-328`)**: every sequence `A[0..n-1]` over any
linearly ordered alphabet `α` can be augmented with a bitstring of at most `2n + o(n)` bits such
that:
- (i) range minimum queries `A[i..j]` are answered by a data-independent program in `O(1)` (`≤ 25`)
  queries; and
- (ii) previous-smaller-value (`k < t` with `A[k] < c`) and next-smaller-value (`k > t` with
  `A[k] < c`) queries are answered by data-independent programs in `O(log n)`
  (`≤ 26 * (Nat.log 2 n + 1)`) queries. -/
theorem lemma_rmq :
    ∃ (extraBits : ℕ → ℕ) (C₁ C₂ : ℕ),
      (fun n : ℕ ↦ (extraBits n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {α : Type u} [LinearOrder α] {n : ℕ} (A : Fin n → α),
        (rmqAugBits A).length ≤ 2 * n + extraBits n ∧
        (∀ (c : α) (i j : ℕ), i ≤ j → j < n →
          (rmqProg n i j).countQueries (rmqOracle A c) ≤ C₁ ∧
          let p := (rmqProg n i j).eval (rmqOracle A c)
          i ≤ p ∧ p ≤ j ∧
            ∀ (hp : p < n) (q : Fin n), i ≤ q.val → q.val ≤ j → A ⟨p, hp⟩ ≤ A q) ∧
        (∀ (t : ℕ) (c : α),
          (psvProg n t).countQueries (rmqOracle A c) ≤ C₂ * (Nat.log 2 n + 1) ∧
          (match (psvProg n t).eval (rmqOracle A c) with
            | none => ∀ (k : Fin n), k.val < t → c ≤ A k
            | some k => ∃ hk : k < n, k < t ∧ A ⟨k, hk⟩ < c ∧
                ∀ (k' : Fin n), k < k'.val → k'.val < t → c ≤ A k')) ∧
        (∀ (t : ℕ) (c : α),
          (nsvProg n t).countQueries (rmqOracle A c) ≤ C₂ * (Nat.log 2 n + 1) ∧
          (match (nsvProg n t).eval (rmqOracle A c) with
            | none => ∀ (k : Fin n), t < k.val → c ≤ A k
            | some k => ∃ hk : k < n, t < k ∧ A ⟨k, hk⟩ < c ∧
                ∀ (k' : Fin n), t < k'.val → k'.val < k → c ≤ A k')) :=
  ⟨rmqExtraBits, 25, 26, rmqExtraBits_isLittleO, fun {_} _ {n} A ↦
    ⟨length_rmqAugBits_le A,
     fun c i j hij hj ↦ ⟨countQueries_rmqProg_le n i j _, eval_rmqProg_spec A c hij hj⟩,
     fun t c ↦ ⟨countQueries_psvProg_le n t _, eval_psvProg_spec A t c⟩,
     fun t c ↦ ⟨countQueries_nsvProg_le n t _, eval_nsvProg_spec A t c⟩⟩⟩

end Verification

end

end Papers.arxiv_2301_05338
