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

public import Papers.arxiv_2301_05338.MatchingIndex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching Statistics Query Program, Theorem 6, and Concrete Witness

This module completes **Theorem 6** (`main.tex:373-375`) of Conte et al. (`arXiv:2301.05338`) on
top of the `O(|𝒜|)`-word index `WheelerMSIndex 𝒜` (`MatchingIndex.lean`) and the `2n + o(n)`-bit
RMQ/PSV/NSV structure (`RMQ.lean`):

- **Data-independent `Cslib.FreeM` query program (`matchingStatsProg`)**: executes the `2|P|`-step
  Section 4 matching-statistics algorithm using `O(1)` word-RAM primitives (`MSQuery`) answered
  strictly from `WheelerMSIndex 𝒜` and `P`.
- **Time complexity (`countQueries_matchingStatsProg_le`)**: at most
  `224 * (|P| * (log₂ |𝒜| + 1))` queries for every oracle (`O(|P| log |𝒜|)`).
- **Correctness (`eval_matchingStatsProg_spec`) & Theorem 6 (`theorem_matchingStatistics`)**:
  returns exact `IsMatchingStat` triples `(ℓ_i, r_i, s_i)` at every position `0 ≤ i < |P|`.
- **Concrete non-vacuity witness (`exampleWheelerDFA`, `exampleWheelerDFA_witness`)**: a 5-state
  cyclic branching Wheeler DFA over `Fin 2` with self-loops, merging states, and a pattern
  exercising both Case 1 and Case 2.

## Main definitions

- `Papers.arxiv_2301_05338.MSQuery`, `Papers.arxiv_2301_05338.msOracleFromIndex`,
  `Papers.arxiv_2301_05338.forwardSearchProg`, `Papers.arxiv_2301_05338.matchingStatsProg`
- `Papers.arxiv_2301_05338.exampleWheelerDFA`

## Main results

- `Papers.arxiv_2301_05338.countQueries_matchingStatsProg_le`
- `Papers.arxiv_2301_05338.eval_forwardSearchProg_spec`
- `Papers.arxiv_2301_05338.eval_matchingStatsProg_spec`
- `Papers.arxiv_2301_05338.theorem_matchingStatistics` (Theorem 6)
- `Papers.arxiv_2301_05338.exampleWheelerDFA_witness`
-/

namespace Papers.arxiv_2301_05338

open Cslib
open Cslib.Query
open WheelerDFA

public section

universe u v

/-! ### 1. `FreeM` Query Model and Data-Independent Matching Statistics Program -/

section QueryProgram

/-- Functorial lift of a `FreeM` program along a natural transformation of query signatures. -/
def mapFreeM {Q₁ Q₂ : Type → Type} (f : {ι : Type} → Q₁ ι → Q₂ ι) {β : Type}
    (p : FreeM Q₁ β) : FreeM Q₂ β :=
  p.liftM fun q ↦ FreeM.lift (f q)

/-- `FreeM.eval` commutes with `mapFreeM`. -/
theorem eval_mapFreeM {Q₁ Q₂ : Type → Type} (f : {ι : Type} → Q₁ ι → Q₂ ι)
    (oracle : {ι : Type} → Q₂ ι → ι) {β : Type} (p : FreeM Q₁ β) :
    (mapFreeM f p).eval oracle = p.eval (fun q ↦ oracle (f q)) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    unfold mapFreeM
    rw [show (FreeM.lift op).bind cont = FreeM.lift op >>= cont from rfl, FreeM.liftM_lift_bind]
    simp only [FreeM.eval_bind, FreeM.eval_lift]
    exact ih (oracle (f op))

/-- `FreeM.countQueries` is preserved exactly by `mapFreeM`. -/
theorem countQueries_mapFreeM {Q₁ Q₂ : Type → Type} (f : {ι : Type} → Q₁ ι → Q₂ ι)
    (oracle : {ι : Type} → Q₂ ι → ι) {β : Type} (p : FreeM Q₁ β) :
    (mapFreeM f p).countQueries oracle = p.countQueries (fun q ↦ oracle (f q)) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    unfold mapFreeM
    rw [show (FreeM.lift op).bind cont = FreeM.lift op >>= cont from rfl, FreeM.liftM_lift_bind]
    simp only [FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.eval_lift]
    have h := ih (oracle (f op))
    unfold mapFreeM at h
    rw [h]

/-- Primitive `O(1)` word-RAM query signature for Theorem 6 (`main.tex:373-375`):
every query accesses a single word/entry of `WheelerMSIndex` or `P`, or a single `≤ w`-bit slice
of the Lemma 5 RMQ augmentation. -/
inductive MSQuery (w : ℕ) : Type → Type where
  /-- Test `(stateLabel(edgeDst[p]), edgeSrc[p]) <ₗₑₓ (some P[pos], u)`. -/
  | edgeKeyLt (p pos u : ℕ) : MSQuery w Bool
  /-- Test `(stateLabel(edgeDst[p]), edgeSrc[p]) ≤ₗₑₓ (some P[pos], u)`. -/
  | edgeKeyLe (p pos u : ℕ) : MSQuery w Bool
  /-- Read `edgeDst[p]`. -/
  | readEdgeDst (p : ℕ) : MSQuery w ℕ
  /-- Read `minPred[r]`. -/
  | readMinPred (r : ℕ) : MSQuery w ℕ
  /-- Read `maxPred[s]`. -/
  | readMaxPred (s : ℕ) : MSQuery w ℕ
  /-- Read `lcpArr[t]` (encoded in `[0, 2n]`). -/
  | readLcp (t : ℕ) : MSQuery w ℕ
  /-- Read a `width`-bit slice (`width ≤ w`) from the Lemma 5 RMQ bitstring. -/
  | rmqBits (offset width : ℕ) (hwidth : width ≤ w) : MSQuery w ℕ
  /-- Compare `lcpArr[i] ≤ lcpArr[j]`. -/
  | rmqCmp (i j : ℕ) : MSQuery w Bool
  /-- Test `lcpArr[i] < thresh`. -/
  | rmqLt (i thresh : ℕ) : MSQuery w Bool

/-- Lift an `RMQQuery w` into `MSQuery w` with runtime threshold `thresh`. -/
def liftRMQ {w : ℕ} (thresh : ℕ) : {ι : Type} → RMQQuery w ι → MSQuery w ι
  | _, .readBits offset width hwidth => .rmqBits offset width hwidth
  | _, .cmpArr i j => .rmqCmp i j
  | _, .ltThresh i => .rmqLt i thresh

/-- Oracle answering `MSQuery (msWordWidth n)` strictly from the concrete `O(|𝒜|)`-word data
structure `idx : WheelerMSIndex A` and pattern `P : List α`. -/
noncomputable def msOracleFromIndex {α : Type u} {Q : Type v} [LinearOrder α] [LinearOrder Q]
    [Fintype Q] {A : WheelerDFA α Q} (idx : WheelerMSIndex A) (P : List α) :
    {ι : Type} → MSQuery (msWordWidth (Fintype.card Q)) ι → ι
  | _, .edgeKeyLt p pos u =>
      if h : p < A.edgeCount ∧ pos < P.length then
        decide (edgeKeyLt (idx.stateLabelArr (idx.edgeDstArr ⟨p, h.1⟩))
          (idx.edgeSrcArr ⟨p, h.1⟩).val (P[pos]'h.2 : WithBot α) u)
      else false
  | _, .edgeKeyLe p pos u =>
      if h : p < A.edgeCount ∧ pos < P.length then
        decide (edgeKeyLe (idx.stateLabelArr (idx.edgeDstArr ⟨p, h.1⟩))
          (idx.edgeSrcArr ⟨p, h.1⟩).val (P[pos]'h.2 : WithBot α) u)
      else false
  | _, .readEdgeDst p =>
      if h : p < A.edgeCount then (idx.edgeDstArr ⟨p, h⟩).val else 0
  | _, .readMinPred r =>
      if h : r < Fintype.card Q then (idx.minPredArr ⟨r, h⟩).val else 0
  | _, .readMaxPred s =>
      if h : s < Fintype.card Q then (idx.maxPredArr ⟨s, h⟩).val else 0
  | _, .readLcp t =>
      if h : t < 2 * Fintype.card Q - 1 then idx.lcpArr ⟨t, h⟩ else 0
  | _, .rmqBits offset width _ => readBitsFrom idx.rmqBits offset width
  | _, .rmqCmp i j =>
      if h : i < 2 * Fintype.card Q - 1 ∧ j < 2 * Fintype.card Q - 1 then
        decide (idx.lcpArr ⟨i, h.1⟩ ≤ idx.lcpArr ⟨j, h.2⟩)
      else false
  | _, .rmqLt i thresh =>
      if h : i < 2 * Fintype.card Q - 1 then decide (idx.lcpArr ⟨i, h⟩ < thresh) else false

/-- `O(log e)` forward-search program computing the Wheeler interval `T(π · P[pos])` from
`T(π) = [r, s]` via two `Cslib.Query.lowerBoundBy` calls on the sorted edge table. -/
def forwardSearchProg {w : ℕ} (e pos r s : ℕ) : FreeM (MSQuery w) (Option (ℕ × ℕ)) := do
  let pLo ← lowerBoundBy (fun p ↦ FreeM.lift (.edgeKeyLt p pos r)) 0 e
  let pHi ← lowerBoundBy (fun p ↦ FreeM.lift (.edgeKeyLe p pos s)) 0 e
  if pLo < pHi then do
    let r' ← FreeM.lift (.readEdgeDst pLo)
    let s' ← FreeM.lift (.readEdgeDst (pHi - 1))
    pure (some (r', s'))
  else
    pure none

/-- Case 1 left LCP update (`main.tex:343-351`): computes `lcp(min_{r'}, c π^R)`. -/
def case1LeftProg (n r len lcpMin r' : ℕ) : FreeM (MSQuery (msWordWidth n)) ℕ := do
  let k ← FreeM.lift (.readMinPred r')
  if k = r then
    pure (1 + lcpMin)
  else if r < k then
    pure (1 + len)
  else do
    let p ← mapFreeM (liftRMQ 0) (rmqProg (2 * n - 1) (2 * k) (2 * r - 1))
    let v ← FreeM.lift (.readLcp p)
    pure (1 + minEncLCP n v lcpMin)

/-- Case 1 right LCP update (`main.tex:343-351`, symmetric): computes `lcp(max_{s'}, c π^R)`. -/
def case1RightProg (n s len lcpMax s' : ℕ) : FreeM (MSQuery (msWordWidth n)) ℕ := do
  let k' ← FreeM.lift (.readMaxPred s')
  if k' = s then
    pure (1 + lcpMax)
  else if k' < s then
    pure (1 + len)
  else do
    let p ← mapFreeM (liftRMQ 0) (rmqProg (2 * n - 1) (2 * s + 1) (2 * k'))
    let v ← FreeM.lift (.readLcp p)
    pure (1 + minEncLCP n v lcpMax)

/-- Equation (1) (`main.tex:312-316`): computes `|π'| = max(leftExpandLen, rightExpandLen)`. -/
def case2ExpandProg (n r s lcpMin lcpMax : ℕ) : FreeM (MSQuery (msWordWidth n)) ℕ := do
  let vL ← FreeM.lift (.readLcp (2 * r - 1))
  let vR ← FreeM.lift (.readLcp (2 * s + 1))
  let leftL := if 0 < r then minEncLCP n vL lcpMin else 0
  let rightL := if s + 1 < n then minEncLCP n vR lcpMax else 0
  pure (max leftL rightL)

/-- Case 2 left endpoint `r''` (`main.tex:356`) via Lemma 5 PSV query. -/
def case2LeftEndpointProg (n r lcpMin L : ℕ) : FreeM (MSQuery (msWordWidth n)) ℕ :=
  if lcpMin < L then
    pure r
  else do
    let ans ← mapFreeM (liftRMQ (min L (2 * n))) (psvProg (2 * n - 1) (2 * r))
    match ans with
    | none => pure 0
    | some kstar => pure ((kstar + 1) / 2)

/-- Case 2 right endpoint `s''` (`main.tex:356-357`) via Lemma 5 NSV query. -/
def case2RightEndpointProg (n s lcpMax L : ℕ) : FreeM (MSQuery (msWordWidth n)) ℕ :=
  if lcpMax < L then
    pure s
  else do
    let ans ← mapFreeM (liftRMQ (min L (2 * n))) (nsvProg (2 * n - 1) (2 * s))
    match ans with
    | none => pure (n - 1)
    | some kstar => pure (kstar / 2)

/-- Case 2(a)/(b) LCP update (`main.tex:366-367`), shared by both left and right endpoints. -/
def case2LcpUpdateProg (n origIdx newIdx origLcp L : ℕ) : FreeM (MSQuery (msWordWidth n)) ℕ :=
  if newIdx = origIdx then
    pure (min origLcp L)
  else do
    let v ← FreeM.lift (.readLcp (2 * newIdx))
    pure (minEncLCP n v L)

/-- Main matching-statistics loop (Section 4, `main.tex:340-369`) parameterized strictly by
`(n, e, m)` with fuel `2 * m`. -/
def msLoopProg (n e m : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) →
    FreeM (MSQuery (msWordWidth n)) (List (ℕ × ℕ × ℕ))
  | 0, _, _, _, _, _, _, revOut => pure revOut.reverse
  | fuel + 1, i, len, r, s, lcpMin, lcpMax, revOut =>
    if i < m then do
      let fwd ← forwardSearchProg e i r s
      match fwd with
      | some (r', s') => do
        let lcpMin' ← case1LeftProg n r len lcpMin r'
        let lcpMax' ← case1RightProg n s len lcpMax s'
        msLoopProg n e m fuel (i + 1) (len + 1) r' s' lcpMin' lcpMax' ((len + 1, r', s') :: revOut)
      | none =>
        if len = 0 then
          msLoopProg n e m fuel (i + 1) 0 0 (n - 1) 0 0 ((0, 0, n - 1) :: revOut)
        else do
          let L ← case2ExpandProg n r s lcpMin lcpMax
          let r'' ← case2LeftEndpointProg n r lcpMin L
          let s'' ← case2RightEndpointProg n s lcpMax L
          let lcpMin'' ← case2LcpUpdateProg n r r'' lcpMin L
          let lcpMax'' ← case2LcpUpdateProg n s s'' lcpMax L
          msLoopProg n e m fuel i L r'' s'' lcpMin'' lcpMax'' revOut
    else
      pure revOut.reverse

/-- **Data-independent matching statistics program (Theorem 6)**: takes only `(n, e, m)` and returns
the list `[(ℓ_0, r_0, s_0), ..., (ℓ_{m-1}, r_{m-1}, s_{m-1})]` of matching statistics of `P`. -/
def matchingStatsProg (n e m : ℕ) : FreeM (MSQuery (msWordWidth n)) (List (ℕ × ℕ × ℕ)) :=
  msLoopProg n e m (2 * m) 0 0 0 (n - 1) 0 0 []

end QueryProgram

/-! ### 2. Query-Time Complexity Bound (`O(|P| log |𝒜|)`) -/

section TimeComplexity

private theorem countQueries_forwardSearchProg_le {w : ℕ} (e pos r s : ℕ)
    (oracle : {ι : Type} → MSQuery w ι → ι) :
    (forwardSearchProg e pos r s).countQueries oracle ≤ 2 * (Nat.log 2 e + 1) + 2 := by
  unfold forwardSearchProg
  simp only [FreeM.countQueries_bind]
  have h1 : (lowerBoundBy (fun p ↦ FreeM.lift (MSQuery.edgeKeyLt p pos r)) 0 e).countQueries
      oracle ≤ 1 * (Nat.log 2 (e - 0) + 1) :=
    Cslib.Query.countQueries_lowerBoundBy_le oracle _ (fun _ _ _ ↦ by simp)
  have h2 : (lowerBoundBy (fun p ↦ FreeM.lift (MSQuery.edgeKeyLe p pos s)) 0 e).countQueries
      oracle ≤ 1 * (Nat.log 2 (e - 0) + 1) :=
    Cslib.Query.countQueries_lowerBoundBy_le oracle _ (fun _ _ _ ↦ by simp)
  have h3 : (if (lowerBoundBy (fun p ↦ FreeM.lift (MSQuery.edgeKeyLt p pos r)) 0 e).eval oracle <
      (lowerBoundBy (fun p ↦ FreeM.lift (MSQuery.edgeKeyLe p pos s)) 0 e).eval oracle then do
      let r' ← FreeM.lift (MSQuery.readEdgeDst
        ((lowerBoundBy (fun p ↦ FreeM.lift (MSQuery.edgeKeyLt p pos r)) 0 e).eval oracle))
      let s' ← FreeM.lift (MSQuery.readEdgeDst
        ((lowerBoundBy (fun p ↦ FreeM.lift (MSQuery.edgeKeyLe p pos s)) 0 e).eval oracle - 1))
      pure (some (r', s'))
    else pure none).countQueries oracle ≤ 2 := by
    split_ifs <;> simp
  simp only [Nat.sub_zero, one_mul] at h1 h2
  omega

private theorem countQueries_case1LeftProg_le (n r len lcpMin r' : ℕ)
    (oracle : {ι : Type} → MSQuery (msWordWidth n) ι → ι) :
    (case1LeftProg n r len lcpMin r').countQueries oracle ≤ 27 := by
  unfold case1LeftProg
  simp only [FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.eval_lift]
  by_cases h1 : oracle (MSQuery.readMinPred r') = r
  · simp [h1]
  · by_cases h2 : r < oracle (MSQuery.readMinPred r')
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte, FreeM.countQueries_bind, countQueries_mapFreeM,
        FreeM.countQueries_lift, FreeM.countQueries_pure, add_zero]
      have hrmq := countQueries_rmqProg_le (2 * n - 1)
        (2 * oracle (MSQuery.readMinPred r')) (2 * r - 1) (fun q ↦ oracle (liftRMQ 0 q))
      exact Nat.add_le_add_left (Nat.add_le_add_right hrmq 1) 1

private theorem countQueries_case1RightProg_le (n s len lcpMax s' : ℕ)
    (oracle : {ι : Type} → MSQuery (msWordWidth n) ι → ι) :
    (case1RightProg n s len lcpMax s').countQueries oracle ≤ 27 := by
  unfold case1RightProg
  simp only [FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.eval_lift]
  by_cases h1 : oracle (MSQuery.readMaxPred s') = s
  · simp [h1]
  · by_cases h2 : oracle (MSQuery.readMaxPred s') < s
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte, FreeM.countQueries_bind, countQueries_mapFreeM,
        FreeM.countQueries_lift, FreeM.countQueries_pure, add_zero]
      have hrmq := countQueries_rmqProg_le (2 * n - 1)
        (2 * s + 1) (2 * oracle (MSQuery.readMaxPred s')) (fun q ↦ oracle (liftRMQ 0 q))
      exact Nat.add_le_add_left (Nat.add_le_add_right hrmq 1) 1

private theorem countQueries_case2ExpandProg_le (n r s lcpMin lcpMax : ℕ)
    (oracle : {ι : Type} → MSQuery (msWordWidth n) ι → ι) :
    (case2ExpandProg n r s lcpMin lcpMax).countQueries oracle = 2 := by
  simp [case2ExpandProg]

private theorem countQueries_case2LeftEndpointProg_le (n r lcpMin L : ℕ)
    (oracle : {ι : Type} → MSQuery (msWordWidth n) ι → ι) :
    (case2LeftEndpointProg n r lcpMin L).countQueries oracle ≤
      26 * (Nat.log 2 (2 * n - 1) + 1) := by
  unfold case2LeftEndpointProg
  split_ifs
  · simp
  · simp only [FreeM.countQueries_bind, countQueries_mapFreeM]
    have hpsv := countQueries_psvProg_le (2 * n - 1) (2 * r)
      (fun q ↦ oracle (liftRMQ (min L (2 * n)) q))
    have hmatch : FreeM.countQueries oracle (match (mapFreeM (liftRMQ (min L (2 * n)))
        (psvProg (2 * n - 1) (2 * r))).eval oracle with
        | none => (pure 0 : FreeM (MSQuery (msWordWidth n)) ℕ)
        | some kstar => pure ((kstar + 1) / 2)) = 0 := by
      cases (mapFreeM (liftRMQ (min L (2 * n))) (psvProg (2 * n - 1) (2 * r))).eval oracle <;> simp
    rw [hmatch, add_zero]
    exact hpsv

private theorem countQueries_case2RightEndpointProg_le (n s lcpMax L : ℕ)
    (oracle : {ι : Type} → MSQuery (msWordWidth n) ι → ι) :
    (case2RightEndpointProg n s lcpMax L).countQueries oracle ≤
      26 * (Nat.log 2 (2 * n - 1) + 1) := by
  unfold case2RightEndpointProg
  split_ifs
  · simp
  · simp only [FreeM.countQueries_bind, countQueries_mapFreeM]
    have hnsv := countQueries_nsvProg_le (2 * n - 1) (2 * s)
      (fun q ↦ oracle (liftRMQ (min L (2 * n)) q))
    have hmatch : FreeM.countQueries oracle (match (mapFreeM (liftRMQ (min L (2 * n)))
        (nsvProg (2 * n - 1) (2 * s))).eval oracle with
        | none => (pure (n - 1) : FreeM (MSQuery (msWordWidth n)) ℕ)
        | some kstar => pure (kstar / 2)) = 0 := by
      cases (mapFreeM (liftRMQ (min L (2 * n))) (nsvProg (2 * n - 1) (2 * s))).eval oracle <;> simp
    rw [hmatch, add_zero]
    exact hnsv

private theorem countQueries_case2LcpUpdateProg_le (n origIdx newIdx origLcp L : ℕ)
    (oracle : {ι : Type} → MSQuery (msWordWidth n) ι → ι) :
    (case2LcpUpdateProg n origIdx newIdx origLcp L).countQueries oracle ≤ 1 := by
  unfold case2LcpUpdateProg
  split_ifs <;> simp

private theorem log_two_mul_sub_one_le (n e : ℕ) :
    Nat.log 2 (2 * n - 1) + 1 ≤ 2 * (Nat.log 2 (n + e) + 1) := by
  rcases Nat.eq_zero_or_pos (n + e) with h0 | hpos
  · have hn0 : n = 0 := by omega
    have he0 : e = 0 := by omega
    simp [hn0, he0]
  · have hlt : 2 * n - 1 < 2 ^ (Nat.log 2 (n + e) + 2) := by
      have h1 : n + e < 2 ^ (Nat.log 2 (n + e) + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + e)
      have h2 : 2 ^ (Nat.log 2 (n + e) + 2) = 2 * 2 ^ (Nat.log 2 (n + e) + 1) := by
        rw [pow_succ, Nat.mul_comm]
      omega
    have hlog : Nat.log 2 (2 * n - 1) < Nat.log 2 (n + e) + 2 := by
      rcases Nat.eq_zero_or_pos (2 * n - 1) with hz | hp
      · rw [hz]; simp
      · exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hlt
    omega

private theorem countQueries_msLoopProg_le (n e m fuel i len r s lcpMin lcpMax : ℕ)
    (revOut : List (ℕ × ℕ × ℕ))
    (oracle : {ι : Type} → MSQuery (msWordWidth n) ι → ι) :
    (msLoopProg n e m fuel i len r s lcpMin lcpMax revOut).countQueries oracle ≤
      fuel * (112 * (Nat.log 2 (n + e) + 1)) := by
  induction fuel generalizing i len r s lcpMin lcpMax revOut with
  | zero => simp [msLoopProg]
  | succ fuel ih =>
    unfold msLoopProg
    by_cases hi : i < m
    · simp only [hi, ↓reduceIte, FreeM.countQueries_bind]
      have hfwd := countQueries_forwardSearchProg_le e i r s oracle
      have hloge : Nat.log 2 e ≤ Nat.log 2 (n + e) := Nat.log_mono_right (Nat.le_add_left e n)
      have hlog2n := log_two_mul_sub_one_le n e
      have hsucc : (fuel + 1) * (112 * (Nat.log 2 (n + e) + 1)) =
          112 * (Nat.log 2 (n + e) + 1) + fuel * (112 * (Nat.log 2 (n + e) + 1)) := by ring
      cases hres : (forwardSearchProg e i r s).eval oracle with
      | some p =>
        rcases p with ⟨r', s'⟩
        simp only [FreeM.countQueries_bind]
        set lcpMin' := (case1LeftProg n r len lcpMin r').eval oracle
        set lcpMax' := (case1RightProg n s len lcpMax s').eval oracle
        have h1 := countQueries_case1LeftProg_le n r len lcpMin r' oracle
        have h2 := countQueries_case1RightProg_le n s len lcpMax s' oracle
        have h3 := ih (i + 1) (len + 1) r' s' lcpMin' lcpMax' ((len + 1, r', s') :: revOut)
        omega
      | none =>
        by_cases hlen0 : len = 0
        · simp only [hlen0, ↓reduceIte]
          have h3 := ih (i + 1) 0 0 (n - 1) 0 0 ((0, 0, n - 1) :: revOut)
          omega
        · simp only [hlen0, ↓reduceIte, FreeM.countQueries_bind, countQueries_case2ExpandProg_le]
          set L := (case2ExpandProg n r s lcpMin lcpMax).eval oracle
          set r'' := (case2LeftEndpointProg n r lcpMin L).eval oracle
          set s'' := (case2RightEndpointProg n s lcpMax L).eval oracle
          set lcpMin'' := (case2LcpUpdateProg n r r'' lcpMin L).eval oracle
          set lcpMax'' := (case2LcpUpdateProg n s s'' lcpMax L).eval oracle
          have h1 := countQueries_case2LeftEndpointProg_le n r lcpMin L oracle
          have h2 := countQueries_case2RightEndpointProg_le n s lcpMax L oracle
          have h3 := countQueries_case2LcpUpdateProg_le n r r'' lcpMin L oracle
          have h4 := countQueries_case2LcpUpdateProg_le n s s'' lcpMax L oracle
          have h5 := ih i L r'' s'' lcpMin'' lcpMax'' revOut
          omega
    · simp [hi]

/-- **`O(|P| log |𝒜|)` query-time bound for Theorem 6 (`main.tex:374`)**: for ANY oracle,
`matchingStatsProg n e m` performs at most `224 * (m * (Nat.log 2 (n + e) + 1))` queries. -/
theorem countQueries_matchingStatsProg_le (n e m : ℕ)
    (oracle : {ι : Type} → MSQuery (msWordWidth n) ι → ι) :
    (matchingStatsProg n e m).countQueries oracle ≤ 224 * (m * (Nat.log 2 (n + e) + 1)) := by
  unfold matchingStatsProg
  have h := countQueries_msLoopProg_le n e m (2 * m) 0 0 0 (n - 1) 0 0 [] oracle
  have heq : 2 * m * (112 * (Nat.log 2 (n + e) + 1)) = 224 * (m * (Nat.log 2 (n + e) + 1)) := by
    ring
  rwa [heq] at h

end TimeComplexity

/-! ### 3. Functional Correctness and Theorem 6 -/

section Correctness

variable {α : Type u} {Q : Type v} [LinearOrder α] [LinearOrder Q] [Fintype Q]
variable (A : WheelerDFA α Q) (P : List α)

/-- Equivalence between `msOracleFromIndex (buildMSIndex A) P ∘ liftRMQ thresh` and
`rmqOracle A.lcpEnc thresh`. -/
private theorem msOracle_comp_liftRMQ (thresh : ℕ) :
    (fun {ι} (q : RMQQuery (msWordWidth (Fintype.card Q)) ι) ↦
      msOracleFromIndex (buildMSIndex A) P (liftRMQ thresh q)) =
    fun {_} q ↦ rmqOracle A.lcpEnc thresh q := by
  funext _ q
  cases q <;> simp [liftRMQ, msOracleFromIndex]

/-- Exact correctness of `forwardSearchProg`: on `T(π) = [r, s]` and `c = P[pos]`, returns
`some (r', s')` iff `T(π ++ [c])` is nonempty (with `IsReachInterval (π ++ [c]) r' s'`), and `none`
iff `T(π ++ [c]) = ∅`. -/
theorem eval_forwardSearchProg_spec {π : List α} {r s : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) {pos : ℕ} (hpos : pos < P.length) :
    match (forwardSearchProg A.edgeCount pos r.val s.val).eval
        (msOracleFromIndex (buildMSIndex A) P) with
    | none => A.reachSet (π ++ [P[pos]'hpos]) = ∅
    | some (r', s') => ∃ (hr' : r' < Fintype.card Q) (hs' : s' < Fintype.card Q),
        A.IsReachInterval (π ++ [P[pos]'hpos]) ⟨r', hr'⟩ ⟨s', hs'⟩ := by
  set c : α := P[pos]'hpos
  let oracle : {ι : Type} → MSQuery (msWordWidth (Fintype.card Q)) ι → ι :=
    msOracleFromIndex (buildMSIndex A) P
  let predLo : ℕ → Bool := fun p ↦
    if hlt : p < A.edgeCount then
      decide (edgeKeyLt (A.label (A.stateEquiv (A.edgeDst ⟨p, hlt⟩)))
        (A.edgeSrc ⟨p, hlt⟩).val (c : WithBot α) r.val)
    else false
  let predHi : ℕ → Bool := fun p ↦
    if hlt : p < A.edgeCount then
      decide (edgeKeyLe (A.label (A.stateEquiv (A.edgeDst ⟨p, hlt⟩)))
        (A.edgeSrc ⟨p, hlt⟩).val (c : WithBot α) s.val)
    else false
  have hmonoLo : ∀ i j, 0 ≤ i → i ≤ j → j < A.edgeCount → predLo j = true → predLo i = true := by
    intro i j _ hij hj htrue
    have hi : i < A.edgeCount := lt_of_le_of_lt hij hj
    simp only [predLo, hi, hj, ↓reduceDIte, decide_eq_true_eq] at htrue ⊢
    exact A.edgeKeyLt_anti (Fin.mk_le_mk.mpr hij) htrue
  have hmonoHi : ∀ i j, 0 ≤ i → i ≤ j → j < A.edgeCount → predHi j = true → predHi i = true := by
    intro i j _ hij hj htrue
    have hi : i < A.edgeCount := lt_of_le_of_lt hij hj
    simp only [predHi, hi, hj, ↓reduceDIte, decide_eq_true_eq] at htrue ⊢
    exact A.edgeKeyLe_anti (Fin.mk_le_mk.mpr hij) htrue
  obtain ⟨_, hpLo_le, hpLo_true, hpLo_false⟩ :=
    Cslib.Algorithms.Lean.lowerBound_spec predLo (lo := 0) (hi := A.edgeCount) hmonoLo
  obtain ⟨_, hpHi_le, hpHi_true, hpHi_false⟩ :=
    Cslib.Algorithms.Lean.lowerBound_spec predHi (lo := 0) (hi := A.edgeCount) hmonoHi
  set pLo := Cslib.Algorithms.Lean.lowerBound predLo 0 A.edgeCount
  set pHi := Cslib.Algorithms.Lean.lowerBound predHi 0 A.edgeCount
  have hpLo_le_e : pLo ≤ A.edgeCount := by
    simpa only [Nat.max_eq_right (Nat.zero_le _)] using hpLo_le
  have hpHi_le_e : pHi ≤ A.edgeCount := by
    simpa only [Nat.max_eq_right (Nat.zero_le _)] using hpHi_le
  have hmatch_iff : ∀ p : Fin A.edgeCount,
      (pLo ≤ p.val ∧ p.val < pHi) ↔
        (A.label (A.stateEquiv (A.edgeDst p)) = (c : WithBot α) ∧
          r.val ≤ (A.edgeSrc p).val ∧ (A.edgeSrc p).val ≤ s.val) := by
    intro p
    constructor
    · rintro ⟨h1, h2⟩
      have hnotLt : ¬ edgeKeyLt (A.label (A.stateEquiv (A.edgeDst p))) (A.edgeSrc p).val
          (c : WithBot α) r.val := by
        have hf := hpLo_false p.val h1 p.isLt
        simp only [predLo, p.isLt, ↓reduceDIte, decide_eq_false_iff_not] at hf
        exact hf
      have hLe : edgeKeyLe (A.label (A.stateEquiv (A.edgeDst p))) (A.edgeSrc p).val
          (c : WithBot α) s.val := by
        have ht := hpHi_true p.val (Nat.zero_le _) h2
        simp only [predHi, p.isLt, ↓reduceDIte, decide_eq_true_eq] at ht
        exact ht
      rcases hLe with hlab_lt | ⟨hlab_eq, hsrc_le⟩
      · exact (hnotLt (Or.inl hlab_lt)).elim
      · refine ⟨hlab_eq, ?_, hsrc_le⟩
        by_contra hlt_r
        exact hnotLt (Or.inr ⟨hlab_eq, Nat.lt_of_not_ge hlt_r⟩)
    · rintro ⟨hlab_eq, hr_le, hs_le⟩
      constructor
      · by_contra hlt_lo
        have ht := hpLo_true p.val (Nat.zero_le _) (Nat.lt_of_not_ge hlt_lo)
        simp only [predLo, p.isLt, ↓reduceDIte, Fin.eta, decide_eq_true_eq] at ht
        rcases ht with hlt | ⟨_, hlt⟩
        · exact lt_irrefl _ (hlab_eq ▸ hlt)
        · omega
      · by_contra hge_hi
        have hf := hpHi_false p.val (Nat.le_of_not_lt hge_hi) p.isLt
        simp only [predHi, p.isLt, ↓reduceDIte, decide_eq_false_iff_not] at hf
        exact hf (Or.inr ⟨hlab_eq, hs_le⟩)
  have hmem_reach_iff : ∀ v : Fin (Fintype.card Q),
      A.stateEquiv v ∈ A.reachSet (π ++ [c]) ↔
        ∃ p : Fin A.edgeCount, pLo ≤ p.val ∧ p.val < pHi ∧ A.edgeDst p = v := by
    intro v
    rw [reachSet_append_singleton, mem_forwardStep_iff]
    constructor
    · rintro ⟨u, hu_mem, htr⟩
      let uIdx := A.stateEquiv.symm u
      have hu_eq : A.stateEquiv uIdx = u := OrderIso.apply_symm_apply _ _
      have hu_range := (h.mem_iff uIdx).mp (by rwa [hu_eq])
      obtain ⟨p, hp_src, hp_dst⟩ := A.exists_edge_of_tr (hu_eq.symm ▸ htr)
      have hlab : A.label (A.stateEquiv (A.edgeDst p)) = (c : WithBot α) := by
        rw [hp_dst]
        exact A.input_consistent u c (A.stateEquiv v) htr
      obtain ⟨h1, h2⟩ := (hmatch_iff p).mpr ⟨hlab, hp_src ▸ hu_range.1, hp_src ▸ hu_range.2⟩
      exact ⟨p, h1, h2, hp_dst⟩
    · rintro ⟨p, hp1, hp2, hdst⟩
      obtain ⟨hlab, hr_le, hs_le⟩ := (hmatch_iff p).mp ⟨hp1, hp2⟩
      obtain ⟨c', htr⟩ := A.edge_tr p
      have hc' : c' = c := WithBot.coe_injective ((A.input_consistent _ c' _ htr).symm.trans hlab)
      subst hc'
      have hu_mem : A.stateEquiv (A.edgeSrc p) ∈ A.reachSet π :=
        (h.mem_iff (A.edgeSrc p)).mpr ⟨Fin.mk_le_mk.mpr hr_le, Fin.mk_le_mk.mpr hs_le⟩
      exact ⟨A.stateEquiv (A.edgeSrc p), hu_mem, hdst ▸ htr⟩
  have hlo_eval : (lowerBoundBy (Q := MSQuery (msWordWidth (Fintype.card Q)))
      (fun p ↦ FreeM.lift (MSQuery.edgeKeyLt p pos r.val)) 0 A.edgeCount).eval oracle = pLo := by
    rw [Cslib.Query.eval_lowerBoundBy]
    congr 1
    funext p
    simp only [FreeM.eval_lift, oracle, msOracleFromIndex, buildMSIndex_edgeDstArr,
      buildMSIndex_edgeSrcArr, buildMSIndex_stateLabelArr, predLo, hpos, and_true]
    rfl
  have hhi_eval : (lowerBoundBy (Q := MSQuery (msWordWidth (Fintype.card Q)))
      (fun p ↦ FreeM.lift (MSQuery.edgeKeyLe p pos s.val)) 0 A.edgeCount).eval oracle = pHi := by
    rw [Cslib.Query.eval_lowerBoundBy]
    congr 1
    funext p
    simp only [FreeM.eval_lift, oracle, msOracleFromIndex, buildMSIndex_edgeDstArr,
      buildMSIndex_edgeSrcArr, buildMSIndex_stateLabelArr, predHi, hpos, and_true]
    rfl
  have hprog_eval : (forwardSearchProg (w := msWordWidth (Fintype.card Q))
      A.edgeCount pos r.val s.val).eval oracle =
      if hlt : pLo < pHi then
        some ((A.edgeDst ⟨pLo, lt_of_lt_of_le hlt hpHi_le_e⟩).val,
              (A.edgeDst ⟨pHi - 1, by omega⟩).val)
      else none := by
    unfold forwardSearchProg
    simp only [FreeM.eval_bind, hlo_eval, hhi_eval]
    by_cases hlt : pLo < pHi
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure,
        oracle, msOracleFromIndex, buildMSIndex_edgeDstArr, lt_of_lt_of_le hlt hpHi_le_e,
        show pHi - 1 < A.edgeCount by omega]
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, FreeM.eval_pure]
  change (match (forwardSearchProg (w := msWordWidth (Fintype.card Q))
      A.edgeCount pos r.val s.val).eval oracle with
    | none => A.reachSet (π ++ [c]) = ∅
    | some (r', s') => ∃ (hr' : r' < Fintype.card Q) (hs' : s' < Fintype.card Q),
        A.IsReachInterval (π ++ [c]) ⟨r', hr'⟩ ⟨s', hs'⟩)
  rw [hprog_eval]
  by_cases hlt : pLo < pHi
  · simp only [hlt, ↓reduceDIte]
    let p₁ : Fin A.edgeCount := ⟨pLo, lt_of_lt_of_le hlt hpHi_le_e⟩
    let p₂ : Fin A.edgeCount := ⟨pHi - 1, by omega⟩
    refine ⟨(A.edgeDst p₁).isLt, (A.edgeDst p₂).isLt,
      A.edgeDst_mono (Fin.mk_le_mk.mpr (by omega)), fun v ↦ ?_⟩
    constructor
    · intro hv
      obtain ⟨p, hp1, hp2, rfl⟩ := (hmem_reach_iff v).mp hv
      exact ⟨A.edgeDst_mono (Fin.mk_le_mk.mpr hp1),
             A.edgeDst_mono (Fin.mk_le_mk.mpr (by omega))⟩
    · rintro ⟨hv1, hv2⟩
      have h1 : A.stateEquiv (A.edgeDst p₁) ∈ A.reachSet (π ++ [c]) :=
        (hmem_reach_iff _).mpr ⟨p₁, le_rfl, hlt, rfl⟩
      have h2 : A.stateEquiv (A.edgeDst p₂) ∈ A.reachSet (π ++ [c]) :=
        (hmem_reach_iff _).mpr ⟨p₂, by dsimp [p₂]; omega, by dsimp [p₂]; omega, rfl⟩
      exact (A.reachSet_isOrdConnected (π ++ [c])).out h1 h2
        ⟨A.stateEquiv.monotone hv1, A.stateEquiv.monotone hv2⟩
  · simp only [hlt, ↓reduceDIte]
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    have hu' : A.stateEquiv (A.stateEquiv.symm u) ∈ A.reachSet (π ++ [c]) := by simpa using hu
    obtain ⟨p, hp1, hp2, _⟩ := (hmem_reach_iff _).mp hu'
    omega

/-- Range minimum of `lcpEnc` via `rmqProg` recovers `lcpInf (interleavedStr a) (interleavedStr b)`
for any `a < b`. -/
private theorem eval_rmq_lcpEnc_eq_lcpInf {a b : Fin (2 * Fintype.card Q)} (hab : a < b) :
    let p := (mapFreeM (liftRMQ 0) (rmqProg (2 * Fintype.card Q - 1) a.val (b.val - 1))).eval
      (msOracleFromIndex (buildMSIndex A) P)
    ∃ hp : p < 2 * Fintype.card Q - 1,
      A.wheelerLCP ⟨p, hp⟩ = lcpInf (A.interleavedStr a) (A.interleavedStr b) := by
  dsimp only
  rw [eval_mapFreeM, msOracle_comp_liftRMQ]
  have hsp := eval_rmqProg_spec A.lcpEnc 0 (i := a.val) (j := b.val - 1) (by omega) (by omega)
  set p := (rmqProg (2 * Fintype.card Q - 1) a.val (b.val - 1)).eval (rmqOracle A.lcpEnc 0)
  have hp_ge : a.val ≤ p := hsp.1
  have hp_le : p ≤ b.val - 1 := hsp.2.1
  have hp_lt : p < 2 * Fintype.card Q - 1 := by omega
  refine ⟨hp_lt, le_antisymm ?_ ?_⟩
  · rw [A.le_lcpInf_interleavedStr_iff (le_of_lt hab)]
    intro t ht1 ht2
    exact (A.lcpEnc_le_iff ⟨p, hp_lt⟩ t).mp (hsp.2.2 hp_lt t ht1 (by omega))
  · exact (A.le_lcpInf_interleavedStr_iff (le_of_lt hab) _).mp le_rfl ⟨p, hp_lt⟩ hp_ge
      (by dsimp; omega)

/-- Exactness of `case1LeftProg` (`main.tex:343-351`). -/
private theorem eval_case1LeftProg_eq {π : List α} {c : α}
    {r s r' s' : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hc : A.IsReachInterval (π ++ [c]) r' s') :
    (case1LeftProg (Fintype.card Q) r.val π.length
      (lcpPrefix (A.minStr (A.stateEquiv r)) π.reverse) r'.val).eval
      (msOracleFromIndex (buildMSIndex A) P) =
      lcpPrefix (A.minStr (A.stateEquiv r')) (π ++ [c]).reverse := by
  obtain ⟨hks, hstep⟩ := A.case1_left_step h hc
  set k : Fin (Fintype.card Q) := A.stateEquiv.symm (A.minPred (A.stateEquiv r'))
  rw [hstep]
  unfold case1LeftProg
  simp only [FreeM.eval_bind, FreeM.eval_lift, msOracleFromIndex, buildMSIndex_minPredArr,
    r'.isLt, ↓reduceDIte]
  change (if k.val = r.val then pure (1 + lcpPrefix (A.minStr (A.stateEquiv r)) π.reverse)
    else if r.val < k.val then pure (1 + π.length)
    else do
      let p ← mapFreeM (liftRMQ 0) (rmqProg (2 * Fintype.card Q - 1) (2 * k.val) (2 * r.val - 1))
      let v ← FreeM.lift (MSQuery.readLcp p)
      pure (1 + minEncLCP (Fintype.card Q) v
        (lcpPrefix (A.minStr (A.stateEquiv r)) π.reverse))).eval
    (msOracleFromIndex (buildMSIndex A) P) = _
  have hkr_lt_val : ∀ (h1 : ¬ k.val = r.val) (h2 : ¬ r.val < k.val), k.val < r.val := by omega
  by_cases hkr_eq : k.val = r.val
  · simp only [hkr_eq, ↓reduceIte, FreeM.eval_pure]
    have hkr : k = r := Fin.ext hkr_eq
    rw [hkr]
  · by_cases hrk_lt : r.val < k.val
    · simp only [hkr_eq, hrk_lt, ↓reduceIte, FreeM.eval_pure]
      rw [A.case1a_left h (Fin.mk_lt_mk.mpr hrk_lt) hks]
    · simp only [hkr_eq, hrk_lt, ↓reduceIte, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure]
      have hkr_lt : k < r := Fin.mk_lt_mk.mpr (hkr_lt_val hkr_eq hrk_lt)
      have hab : (⟨2 * k.val, by omega⟩ : Fin (2 * Fintype.card Q)) < ⟨2 * r.val, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by have : k.val < r.val := hkr_lt; omega)
      obtain ⟨hp, hrmq⟩ := eval_rmq_lcpEnc_eq_lcpInf A P hab
      have hk_val : (A.stateEquiv.toEquiv.symm (A.minPred (A.stateEquiv r'))).val = k.val := rfl
      set p := (mapFreeM (liftRMQ 0) (rmqProg (2 * Fintype.card Q - 1) (2 * k.val)
        (2 * r.val - 1))).eval (msOracleFromIndex (buildMSIndex A) P)
      have hread : msOracleFromIndex (buildMSIndex A) P (MSQuery.readLcp p) =
          A.lcpEnc ⟨p, hp⟩ := by
        simp only [msOracleFromIndex, buildMSIndex_lcpArr, hp, ↓reduceDIte]
      rw [hread]
      congr 1
      apply Nat.cast_injective (R := ENat)
      rw [A.minEncLCP_lcpEnc_cast ⟨p, hp⟩, hrmq, A.case1b_left h (le_of_lt hkr_lt)]

/-- Exactness of `case1RightProg` (`main.tex:343-351`, symmetric). -/
private theorem eval_case1RightProg_eq {π : List α} {c : α}
    {r s r' s' : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hc : A.IsReachInterval (π ++ [c]) r' s') :
    (case1RightProg (Fintype.card Q) s.val π.length
      (lcpPrefix (A.maxStr (A.stateEquiv s)) π.reverse) s'.val).eval
      (msOracleFromIndex (buildMSIndex A) P) =
      lcpPrefix (A.maxStr (A.stateEquiv s')) (π ++ [c]).reverse := by
  obtain ⟨hrk', hstep⟩ := A.case1_right_step h hc
  set k' : Fin (Fintype.card Q) := A.stateEquiv.symm (A.maxPred (A.stateEquiv s'))
  rw [hstep]
  unfold case1RightProg
  simp only [FreeM.eval_bind, FreeM.eval_lift, msOracleFromIndex, buildMSIndex_maxPredArr,
    s'.isLt, ↓reduceDIte]
  change (if k'.val = s.val then pure (1 + lcpPrefix (A.maxStr (A.stateEquiv s)) π.reverse)
    else if k'.val < s.val then pure (1 + π.length)
    else do
      let p ← mapFreeM (liftRMQ 0)
        (rmqProg (2 * Fintype.card Q - 1) (2 * s.val + 1) (2 * k'.val))
      let v ← FreeM.lift (MSQuery.readLcp p)
      pure (1 + minEncLCP (Fintype.card Q) v
        (lcpPrefix (A.maxStr (A.stateEquiv s)) π.reverse))).eval
    (msOracleFromIndex (buildMSIndex A) P) = _
  have hsk'_lt_val : ∀ (h1 : ¬ k'.val = s.val) (h2 : ¬ k'.val < s.val), s.val < k'.val := by omega
  by_cases hks_eq : k'.val = s.val
  · simp only [hks_eq, ↓reduceIte, FreeM.eval_pure]
    have hks : k' = s := Fin.ext hks_eq
    rw [hks]
  · by_cases hks_lt : k'.val < s.val
    · simp only [hks_eq, hks_lt, ↓reduceIte, FreeM.eval_pure]
      rw [A.case1a_right h hrk' (Fin.mk_lt_mk.mpr hks_lt)]
    · simp only [hks_eq, hks_lt, ↓reduceIte, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure]
      have hsk'_lt : s < k' := Fin.mk_lt_mk.mpr (hsk'_lt_val hks_eq hks_lt)
      have hab : (⟨2 * s.val + 1, by omega⟩ : Fin (2 * Fintype.card Q)) <
          ⟨2 * k'.val + 1, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by have : s.val < k'.val := hsk'_lt; omega)
      obtain ⟨hp, hrmq⟩ := eval_rmq_lcpEnc_eq_lcpInf A P hab
      have hsub : 2 * k'.val + 1 - 1 = 2 * k'.val := by omega
      simp only [hsub] at hp hrmq
      set p := (mapFreeM (liftRMQ 0) (rmqProg (2 * Fintype.card Q - 1) (2 * s.val + 1)
        (2 * k'.val))).eval (msOracleFromIndex (buildMSIndex A) P)
      have hread : msOracleFromIndex (buildMSIndex A) P (MSQuery.readLcp p) =
          A.lcpEnc ⟨p, hp⟩ := by
        simp only [msOracleFromIndex, buildMSIndex_lcpArr, hp, ↓reduceDIte]
      rw [hread]
      congr 1
      apply Nat.cast_injective (R := ENat)
      rw [A.minEncLCP_lcpEnc_cast ⟨p, hp⟩, hrmq, min_comm, A.case1b_right h (le_of_lt hsk'_lt)]

/-- Exactness of `case2ExpandProg`: computes `A.nextSuffixLen π r s`. -/
private theorem eval_case2ExpandProg_eq {π : List α} {r s : Fin (Fintype.card Q)}
    (hr : 0 < r.val) :
    (case2ExpandProg (Fintype.card Q) r.val s.val
      (lcpPrefix (A.minStr (A.stateEquiv r)) π.reverse)
      (lcpPrefix (A.maxStr (A.stateEquiv s)) π.reverse)).eval
      (msOracleFromIndex (buildMSIndex A) P) = A.nextSuffixLen π r s hr := by
  rw [A.nextSuffixLen_eq]
  unfold case2ExpandProg
  simp only [FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, msOracleFromIndex,
    buildMSIndex_lcpArr]
  congr 1
  · have hlt : 2 * r.val - 1 < 2 * Fintype.card Q - 1 := by omega
    simp only [hr, hlt, ↓reduceIte, ↓reduceDIte]
    apply Nat.cast_injective (R := ENat)
    rw [A.minEncLCP_lcpEnc_cast ⟨2 * r.val - 1, hlt⟩, A.coe_leftExpandLen]
  · by_cases hs : s.val + 1 < Fintype.card Q
    · have hlt : 2 * s.val + 1 < 2 * Fintype.card Q - 1 := by omega
      simp only [hs, hlt, ↓reduceIte, ↓reduceDIte]
      apply Nat.cast_injective (R := ENat)
      rw [A.minEncLCP_lcpEnc_cast ⟨2 * s.val + 1, hlt⟩, A.coe_rightExpandLen _ hs, min_comm]
    · simp only [hs, ↓reduceIte, A.rightExpandLen_of_not_lt _ hs]

/-- Exactness of `case2LeftEndpointProg` (`main.tex:356`): returns `r'' ≤ r` such that
`u_q ∈ T(suffixOf π L) ↔ r'' ≤ q` for all `q ≤ r`. -/
private theorem eval_case2LeftEndpointProg_spec {π : List α} {r s : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) {L : ℕ} (hL : L ≤ π.length) :
    let r'' := (case2LeftEndpointProg (Fintype.card Q) r.val
      (lcpPrefix (A.minStr (A.stateEquiv r)) π.reverse) L).eval
      (msOracleFromIndex (buildMSIndex A) P)
    ∃ hr'' : r'' < Fintype.card Q,
      (⟨r'', hr''⟩ : Fin (Fintype.card Q)) ≤ r ∧
      ∀ q : Fin (Fintype.card Q), q ≤ r →
        (A.stateEquiv q ∈ A.reachSet (suffixOf π L) ↔ ⟨r'', hr''⟩ ≤ q) := by
  dsimp only
  unfold case2LeftEndpointProg
  by_cases hlt : lcpPrefix (A.minStr (A.stateEquiv r)) π.reverse < L
  · simp only [hlt, ↓reduceIte, FreeM.eval_pure]
    refine ⟨r.isLt, le_rfl, fun q hqr ↦ ?_⟩
    rcases eq_or_lt_of_le hqr with rfl | hqltr
    · exact ⟨fun _ ↦ le_rfl, fun _ ↦
        A.reachSet_subset_of_suffix (suffixOf_isSuffix π L) ((h.mem_iff q).mpr ⟨le_rfl, h.r_le_s⟩)⟩
    · rw [A.case2_left_mem_iff h hqltr hL]
      have hnot : ¬ (r ≤ q) := not_le_of_gt hqltr
      simp only [hnot, iff_false, not_and]
      intro hge
      omega
  · have hle : L ≤ lcpPrefix (A.minStr (A.stateEquiv r)) π.reverse := Nat.le_of_not_lt hlt
    simp only [hlt, ↓reduceIte, FreeM.eval_bind, eval_mapFreeM, msOracle_comp_liftRMQ]
    have hpsv := eval_psvProg_spec A.lcpEnc (2 * r.val) (min L (2 * Fintype.card Q))
    have hopt : ∀ x : Option ℕ, x = none ∨ ∃ k, x = some k := fun
      | none => Or.inl rfl
      | some k => Or.inr ⟨k, rfl⟩
    rcases hopt ((psvProg (2 * Fintype.card Q - 1) (2 * r.val)).eval
        (rmqOracle A.lcpEnc (min L (2 * Fintype.card Q)))) with hres | ⟨kstar, hres⟩
    · rw [hres] at hpsv
      have heval : FreeM.eval (msOracleFromIndex (buildMSIndex A) P)
          (match (psvProg (2 * Fintype.card Q - 1) (2 * r.val)).eval
            (rmqOracle A.lcpEnc (min L (2 * Fintype.card Q))) with
          | none => pure 0
          | some kstar => pure ((kstar + 1) / 2)) = 0 := by rw [hres]; rfl
      simp only [heval]
      refine ⟨A.card_pos, Fin.mk_le_mk.mpr (Nat.zero_le _), fun q hqr ↦ ?_⟩
      simp only [Fin.le_iff_val_le_val, Nat.zero_le, iff_true]
      rcases eq_or_lt_of_le hqr with rfl | hqltr
      · exact A.reachSet_subset_of_suffix (suffixOf_isSuffix π L)
          ((h.mem_iff q).mpr ⟨le_rfl, h.r_le_s⟩)
      · rw [A.case2_left_mem_iff h hqltr hL]
        refine ⟨hle, fun t _ ht2 ↦ ?_⟩
        by_contra hlt_lcp
        exact not_lt_of_ge (hpsv t ht2) ((A.lcpEnc_lt_min_iff t L).mpr (lt_of_not_ge hlt_lcp))
    · rw [hres] at hpsv
      have heval : FreeM.eval (msOracleFromIndex (buildMSIndex A) P)
          (match (psvProg (2 * Fintype.card Q - 1) (2 * r.val)).eval
            (rmqOracle A.lcpEnc (min L (2 * Fintype.card Q))) with
          | none => pure 0
          | some kstar => pure ((kstar + 1) / 2)) = (kstar + 1) / 2 := by rw [hres]; rfl
      simp only [heval]
      obtain ⟨hk_lt_n, hk_lt_2r, hk_lt_val, hk_ge_after⟩ := hpsv
      have hk_small : A.wheelerLCP ⟨kstar, hk_lt_n⟩ < (L : ENat) :=
        (A.lcpEnc_lt_min_iff ⟨kstar, hk_lt_n⟩ L).mp hk_lt_val
      have hk_max : ∀ t : Fin (2 * Fintype.card Q - 1),
          kstar < t.val → t.val < 2 * r.val → (L : ENat) ≤ A.wheelerLCP t := by
        intro t ht1 ht2
        by_contra hlt_lcp
        exact not_lt_of_ge (hk_ge_after t ht1 ht2)
          ((A.lcpEnc_lt_min_iff t L).mpr (lt_of_not_ge hlt_lcp))
      have hend := A.case2_left_endpoint_of_psv h hL hle hk_lt_2r hk_small hk_max
      exact ⟨by omega, hend.1, hend.2⟩

/-- Exactness of `case2RightEndpointProg` (`main.tex:356-357`, symmetric): returns `s'' ≥ s` such
that `u_q ∈ T(suffixOf π L) ↔ q ≤ s''` for all `q ≥ s`. -/
private theorem eval_case2RightEndpointProg_spec {π : List α} {r s : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) {L : ℕ} (hL : L ≤ π.length) :
    let s'' := (case2RightEndpointProg (Fintype.card Q) s.val
      (lcpPrefix (A.maxStr (A.stateEquiv s)) π.reverse) L).eval
      (msOracleFromIndex (buildMSIndex A) P)
    ∃ hs'' : s'' < Fintype.card Q,
      s ≤ (⟨s'', hs''⟩ : Fin (Fintype.card Q)) ∧
      ∀ q : Fin (Fintype.card Q), s ≤ q →
        (A.stateEquiv q ∈ A.reachSet (suffixOf π L) ↔ q ≤ ⟨s'', hs''⟩) := by
  dsimp only
  unfold case2RightEndpointProg
  by_cases hlt : lcpPrefix (A.maxStr (A.stateEquiv s)) π.reverse < L
  · simp only [hlt, ↓reduceIte, FreeM.eval_pure]
    refine ⟨s.isLt, le_rfl, fun q hsq ↦ ?_⟩
    rcases eq_or_lt_of_le hsq with rfl | hsltq
    · exact ⟨fun _ ↦ le_rfl, fun _ ↦
        A.reachSet_subset_of_suffix (suffixOf_isSuffix π L) ((h.mem_iff s).mpr ⟨h.r_le_s, le_rfl⟩)⟩
    · rw [A.case2_right_mem_iff h hsltq hL]
      have hnot : ¬ (q ≤ s) := not_le_of_gt hsltq
      simp only [hnot, iff_false, not_and]
      intro hge
      omega
  · have hle : L ≤ lcpPrefix (A.maxStr (A.stateEquiv s)) π.reverse := Nat.le_of_not_lt hlt
    simp only [hlt, ↓reduceIte, FreeM.eval_bind, eval_mapFreeM, msOracle_comp_liftRMQ]
    have hnsv := eval_nsvProg_spec A.lcpEnc (2 * s.val) (min L (2 * Fintype.card Q))
    have hopt : ∀ x : Option ℕ, x = none ∨ ∃ k, x = some k := fun
      | none => Or.inl rfl
      | some k => Or.inr ⟨k, rfl⟩
    rcases hopt ((nsvProg (2 * Fintype.card Q - 1) (2 * s.val)).eval
        (rmqOracle A.lcpEnc (min L (2 * Fintype.card Q)))) with hres | ⟨kstar, hres⟩
    · rw [hres] at hnsv
      have heval : FreeM.eval (msOracleFromIndex (buildMSIndex A) P)
          (match (nsvProg (2 * Fintype.card Q - 1) (2 * s.val)).eval
            (rmqOracle A.lcpEnc (min L (2 * Fintype.card Q))) with
          | none => pure (Fintype.card Q - 1)
          | some kstar => pure (kstar / 2)) = Fintype.card Q - 1 := by rw [hres]; rfl
      simp only [heval]
      have hnm1 : Fintype.card Q - 1 < Fintype.card Q := by have := A.card_pos; omega
      refine ⟨hnm1, Fin.mk_le_mk.mpr (by omega), fun q hsq ↦ ?_⟩
      simp only [Fin.le_iff_val_le_val, show q.val ≤ Fintype.card Q - 1 by omega, iff_true]
      rcases eq_or_lt_of_le hsq with rfl | hsltq
      · exact A.reachSet_subset_of_suffix (suffixOf_isSuffix π L)
          ((h.mem_iff s).mpr ⟨h.r_le_s, le_rfl⟩)
      · rw [A.case2_right_mem_iff h hsltq hL]
        refine ⟨hle, fun t ht1 _ ↦ ?_⟩
        by_contra hlt_lcp
        exact not_lt_of_ge (hnsv t (by omega))
          ((A.lcpEnc_lt_min_iff t L).mpr (lt_of_not_ge hlt_lcp))
    · rw [hres] at hnsv
      have heval : FreeM.eval (msOracleFromIndex (buildMSIndex A) P)
          (match (nsvProg (2 * Fintype.card Q - 1) (2 * s.val)).eval
            (rmqOracle A.lcpEnc (min L (2 * Fintype.card Q))) with
          | none => pure (Fintype.card Q - 1)
          | some kstar => pure (kstar / 2)) = kstar / 2 := by rw [hres]; rfl
      simp only [heval]
      obtain ⟨hk_lt_n, hk_gt_2s, hk_lt_val, hk_ge_before⟩ := hnsv
      have hk_small : A.wheelerLCP ⟨kstar, hk_lt_n⟩ < (L : ENat) :=
        (A.lcpEnc_lt_min_iff ⟨kstar, hk_lt_n⟩ L).mp hk_lt_val
      have hk_min : ∀ t : Fin (2 * Fintype.card Q - 1),
          2 * s.val < t.val → t.val < kstar → (L : ENat) ≤ A.wheelerLCP t := by
        intro t ht1 ht2
        by_contra hlt_lcp
        exact not_lt_of_ge (hk_ge_before t ht1 ht2)
          ((A.lcpEnc_lt_min_iff t L).mpr (lt_of_not_ge hlt_lcp))
      have hend := A.case2_right_endpoint_of_nsv h hL hle hk_gt_2s hk_lt_n hk_small hk_min
      exact ⟨by omega, hend.1, hend.2⟩

/-- Exactness of `case2LcpUpdateProg` for the left endpoint (`main.tex:366-367`). -/
private theorem eval_case2LcpUpdateProg_left_eq {π : List α} {r s r'' : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) {L : ℕ} (hL : L ≤ π.length)
    (hr''_le : r'' ≤ r) (hr''_mem : A.stateEquiv r'' ∈ A.reachSet (suffixOf π L)) :
    (case2LcpUpdateProg (Fintype.card Q) r.val r''.val
      (lcpPrefix (A.minStr (A.stateEquiv r)) π.reverse) L).eval
      (msOracleFromIndex (buildMSIndex A) P) =
      lcpPrefix (A.minStr (A.stateEquiv r'')) (suffixOf π L).reverse := by
  unfold case2LcpUpdateProg
  by_cases heq : r''.val = r.val
  · simp only [heq, ↓reduceIte, FreeM.eval_pure]
    have hr_eq : r'' = r := Fin.ext heq
    rw [hr_eq, A.case2a_left r hL]
  · have hlt : r'' < r := lt_of_le_of_ne hr''_le (fun h' ↦ heq (congrArg Fin.val h'))
    have hidx : 2 * r''.val < 2 * Fintype.card Q - 1 := by omega
    simp only [heq, ↓reduceIte, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure,
      msOracleFromIndex, buildMSIndex_lcpArr, hidx, ↓reduceDIte]
    apply Nat.cast_injective (R := ENat)
    rw [A.minEncLCP_lcpEnc_cast ⟨2 * r''.val, hidx⟩, A.case2b_left h hL hlt hr''_mem]

/-- Exactness of `case2LcpUpdateProg` for the right endpoint (`main.tex:366-367`). -/
private theorem eval_case2LcpUpdateProg_right_eq {π : List α} {r s s'' : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) {L : ℕ} (hL : L ≤ π.length)
    (hs_le : s ≤ s'') (hs''_mem : A.stateEquiv s'' ∈ A.reachSet (suffixOf π L)) :
    (case2LcpUpdateProg (Fintype.card Q) s.val s''.val
      (lcpPrefix (A.maxStr (A.stateEquiv s)) π.reverse) L).eval
      (msOracleFromIndex (buildMSIndex A) P) =
      lcpPrefix (A.maxStr (A.stateEquiv s'')) (suffixOf π L).reverse := by
  unfold case2LcpUpdateProg
  by_cases heq : s''.val = s.val
  · simp only [heq, ↓reduceIte, FreeM.eval_pure]
    have hs_eq : s'' = s := Fin.ext heq
    rw [hs_eq, A.case2a_right s hL]
  · have hlt : s < s'' := lt_of_le_of_ne hs_le (fun h' ↦ heq (congrArg Fin.val h').symm)
    have hidx : 2 * s''.val < 2 * Fintype.card Q - 1 := by omega
    simp only [heq, ↓reduceIte, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure,
      msOracleFromIndex, buildMSIndex_lcpArr, hidx, ↓reduceDIte]
    apply Nat.cast_injective (R := ENat)
    rw [A.minEncLCP_lcpEnc_cast ⟨2 * s''.val, hidx⟩, A.case2b_right h hL hlt hs''_mem]

/-- Loop invariant for `msLoopProg` at state `(i, len, r, s, lcpMin, lcpMax, revOut)`. -/
private structure MSLoopInv (i len r s lcpMin lcpMax : ℕ) (revOut : List (ℕ × ℕ × ℕ)) : Prop where
  i_le : i ≤ P.length
  len_le : len ≤ i
  r_lt : r < Fintype.card Q
  s_lt : s < Fintype.card Q
  reach : A.IsReachInterval ((P.take i).drop (i - len)) ⟨r, r_lt⟩ ⟨s, s_lt⟩
  lcpMin_eq : lcpMin = lcpPrefix (A.minStr (A.stateEquiv ⟨r, r_lt⟩))
    ((P.take i).drop (i - len)).reverse
  lcpMax_eq : lcpMax = lcpPrefix (A.maxStr (A.stateEquiv ⟨s, s_lt⟩))
    ((P.take i).drop (i - len)).reverse
  no_longer : ∀ (hi : i < P.length) (ℓ' : ℕ), len < ℓ' → ℓ' ≤ i →
    ¬ A.Occurs (((P.take i).drop (i - ℓ')) ++ [P[i]'hi])
  out_len : revOut.length = i
  out_spec : ∀ (j : ℕ) (hj : j < i),
    let t := revOut.reverse[j]'(by simp [out_len, hj])
    A.IsMatchingStat A.stateEquiv P j t.1 t.2.1 t.2.2

omit [LinearOrder α] in
/-- Appending `P[i]` to the `ℓ`-suffix of `P.take i` yields the `(ℓ + 1)`-suffix of
`P.take (i + 1)`. -/
private theorem take_drop_append_getElem {i ℓ : ℕ} (hi : i < P.length) (hℓ : ℓ ≤ i) :
    ((P.take i).drop (i - ℓ)) ++ [P[i]'hi] = (P.take (i + 1)).drop (i + 1 - (ℓ + 1)) := by
  have htake : P.take (i + 1) = P.take i ++ [P[i]'hi] := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_append, List.length_singleton]; omega
    · intro k hk1 hk2
      simp only [List.length_take] at hk1
      rw [List.getElem_take]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : k < i + 1)) with hlt | rfl
      · rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
        simp [min_eq_left (le_of_lt hi)]
  have hlen : i - ℓ ≤ (P.take i).length := by simp only [List.length_take]; omega
  rw [htake, show i + 1 - (ℓ + 1) = i - ℓ by omega, List.drop_append_of_le_length hlen]

omit [LinearOrder α] in
/-- Taking a suffix of length `L ≤ len` of `(P.take i).drop (i - len)` equals
`(P.take i).drop (i - L)`. -/
private theorem suffixOf_take_drop {i len L : ℕ} (hi : i ≤ P.length) (hlen : len ≤ i)
    (hL : L ≤ len) :
    suffixOf ((P.take i).drop (i - len)) L = (P.take i).drop (i - L) := by
  have hlen_pi : ((P.take i).drop (i - len)).length = len := by
    simp only [List.length_drop, List.length_take]
    omega
  apply List.reverse_injective
  rw [reverse_suffixOf (hlen_pi.symm ▸ hL)]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_reverse, hlen_pi, List.length_drop]
    omega
  · intro k hk1 hk2
    have hkL : k < L := by
      simp only [List.length_take, List.length_reverse, hlen_pi] at hk1
      omega
    simp only [List.getElem_take, List.getElem_reverse, List.getElem_drop, List.length_drop,
      List.length_take]
    congr 1
    omega

/-- Inductive correctness proof of `msLoopProg`: whenever `2 * (P.length - i) + len ≤ fuel` and
`MSLoopInv` holds, the loop terminates at `i = P.length` with exact `IsMatchingStat` at every
position `j < P.length`. -/
private theorem eval_msLoopProg_spec :
    ∀ (fuel i len r s lcpMin lcpMax : ℕ) (revOut : List (ℕ × ℕ × ℕ)),
      2 * (P.length - i) + len ≤ fuel →
      MSLoopInv A P i len r s lcpMin lcpMax revOut →
      let out := (msLoopProg (Fintype.card Q) A.edgeCount P.length
        fuel i len r s lcpMin lcpMax revOut).eval (msOracleFromIndex (buildMSIndex A) P)
      ∃ hlen : out.length = P.length,
        ∀ (j : ℕ) (hj : j < P.length),
          let t := out[j]'(hlen.symm ▸ hj)
          A.IsMatchingStat A.stateEquiv P j t.1 t.2.1 t.2.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro i len r s lcpMin lcpMax revOut hfuel hinv
    have hi_eq : i = P.length := by have := hinv.i_le; omega
    subst hi_eq
    dsimp only [msLoopProg]
    simp only [FreeM.eval_pure]
    exact ⟨by simp [hinv.out_len], hinv.out_spec⟩
  | succ fuel ih =>
    intro i len r s lcpMin lcpMax revOut hfuel hinv
    by_cases hi : i < P.length
    · set π := (P.take i).drop (i - len)
      have hlen_π : π.length = len := by
        simp only [π, List.length_drop, List.length_take]
        have := hinv.len_le; omega
      have hfwd := eval_forwardSearchProg_spec A P hinv.reach hi
      dsimp only
      unfold msLoopProg
      simp only [hi, ↓reduceIte, FreeM.eval_bind]
      have hopt : ∀ x : Option (ℕ × ℕ), x = none ∨ ∃ r' s', x = some (r', s') := fun
        | none => Or.inl rfl
        | some (a, b) => Or.inr ⟨a, b, rfl⟩
      rcases hopt ((forwardSearchProg (w := msWordWidth (Fintype.card Q)) A.edgeCount i r s).eval
          (msOracleFromIndex (buildMSIndex A) P)) with hres | ⟨r', s', hres⟩
      · simp only [hres] at hfwd ⊢
        by_cases hlen0 : len = 0
        · simp only [hlen0, ↓reduceIte]
          have hπ_nil : π = [] := List.eq_nil_of_length_eq_zero (hlen_π.trans hlen0)
          change A.reachSet (π ++ [P[i]'hi]) = ∅ at hfwd
          rw [hπ_nil, List.nil_append] at hfwd
          have hreach0 := A.isReachInterval_nil
          have hstat_i : A.IsMatchingStat A.stateEquiv P i 0 0 (Fintype.card Q - 1) := by
            have hdrop0 : (P.take (i + 1)).drop (i + 1 - 0) = [] := by
              rw [Nat.sub_zero, List.drop_eq_nil_iff]
              simp only [List.length_take]; omega
            refine ⟨Nat.zero_le _, ?_, ?_, Nat.zero_le _, by have := A.card_pos; omega, fun k ↦ ?_⟩
            · rw [hdrop0, A.occurs_iff]
              exact ⟨A.start, by simp⟩
            · intro ℓ' hℓ1 hℓ2 hocc
              rw [A.occurs_iff] at hocc
              have hℓm : ℓ' - 1 ≤ i := by omega
              have hdrop : (P.take (i + 1)).drop (i + 1 - ℓ') =
                  ((P.take i).drop (i - (ℓ' - 1))) ++ [P[i]'hi] := by
                have h := take_drop_append_getElem P hi hℓm
                rw [show ℓ' - 1 + 1 = ℓ' by omega] at h
                exact h.symm
              obtain ⟨u, hu⟩ := hocc
              rw [hdrop] at hu
              have hsub := A.reachSet_subset_of_suffix (List.suffix_append _ [P[i]'hi]) hu
              rw [hfwd] at hsub
              exact hsub
            · rw [hdrop0]
              exact hreach0.mem_iff k
          have hinv' : MSLoopInv A P (i + 1) 0 0 (Fintype.card Q - 1) 0 0
              ((0, 0, Fintype.card Q - 1) :: revOut) := by
            have hdrop_nil : (P.take (i + 1)).drop (i + 1 - 0) = [] := by
              rw [Nat.sub_zero, List.drop_eq_nil_iff]
              simp only [List.length_take]; omega
            refine ⟨by omega, Nat.zero_le _, A.card_pos, by have := A.card_pos; omega,
              by rw [hdrop_nil]; exact hreach0,
              by rw [hdrop_nil, List.reverse_nil, lcpPrefix_nil],
              by rw [hdrop_nil, List.reverse_nil, lcpPrefix_nil],
              fun hi1 ℓ' hℓ1 hℓ2 hocc ↦ ?_,
              by simp [hinv.out_len], fun j hj ↦ ?_⟩
            · rw [A.occurs_iff] at hocc
              obtain ⟨u, hu⟩ := hocc
              rw [reachSet_append_singleton, mem_forwardStep_iff] at hu
              obtain ⟨v, hv, _⟩ := hu
              exact hstat_i.maximal ℓ' hℓ1 hℓ2 ((A.occurs_iff _).mpr ⟨v, hv⟩)
            · simp only [List.reverse_cons]
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
              · have hget : (revOut.reverse ++ [(0, 0, Fintype.card Q - 1)])[j]'(by
                    simp [hinv.out_len]; omega) =
                    revOut.reverse[j]'(by simp [hinv.out_len, hlt]) :=
                  List.getElem_append_left (by simp [hinv.out_len, hlt])
                simpa only [hget] using hinv.out_spec j hlt
              · have hget : (revOut.reverse ++ [(0, 0, Fintype.card Q - 1)])[j]'(by
                    simp [hinv.out_len]) = (0, 0, Fintype.card Q - 1) := by
                  rw [List.getElem_append_right (by simp [hinv.out_len])]
                  simp [hinv.out_len]
                simpa only [hget] using hstat_i
          exact ih (i + 1) 0 0 (Fintype.card Q - 1) 0 0 _ (by omega) hinv'
        · simp only [hlen0, ↓reduceIte, FreeM.eval_bind]
          have hπ_ne : π ≠ [] := fun hnil ↦ hlen0 (by rw [← hlen_π, hnil]; rfl)
          have hr_lt := hinv.r_lt
          have hs_lt := hinv.s_lt
          have hlmin_eq := hinv.lcpMin_eq
          have hlmax_eq := hinv.lcpMax_eq
          have hr_pos : 0 < r := A.pos_r_of_isReachInterval_ne_nil hinv.reach hπ_ne
          have hL_eq : (case2ExpandProg (Fintype.card Q) r s lcpMin lcpMax).eval
              (msOracleFromIndex (buildMSIndex A) P) = A.nextSuffixLen π ⟨r, hr_lt⟩
                ⟨s, hs_lt⟩ hr_pos := by
            have h0 := eval_case2ExpandProg_eq A P (π := π) (r := ⟨r, hr_lt⟩) (s := ⟨s, hs_lt⟩)
              hr_pos
            rw [← hlmin_eq, ← hlmax_eq] at h0
            exact h0
          set L := A.nextSuffixLen π ⟨r, hr_lt⟩ ⟨s, hs_lt⟩ hr_pos
          have hL_lt : L < len := by
            rw [← hlen_π]
            exact A.nextSuffixLen_lt hinv.reach hr_pos
          have hL_le_π : L ≤ π.length := le_of_lt (hlen_π.symm ▸ hL_lt)
          simp only [hL_eq]
          have hr''_spec := eval_case2LeftEndpointProg_spec A P hinv.reach hL_le_π
          have hs''_spec := eval_case2RightEndpointProg_spec A P hinv.reach hL_le_π
          rw [← hlmin_eq] at hr''_spec
          rw [← hlmax_eq] at hs''_spec
          obtain ⟨hr'', hr''_le, hr''_mem_iff⟩ := hr''_spec
          obtain ⟨hs'', hs_le, hs''_mem_iff⟩ := hs''_spec
          set r'' := (case2LeftEndpointProg (Fintype.card Q) r lcpMin L).eval
            (msOracleFromIndex (buildMSIndex A) P)
          set s'' := (case2RightEndpointProg (Fintype.card Q) s lcpMax L).eval
            (msOracleFromIndex (buildMSIndex A) P)
          have hr''_le_s'' : (⟨r'', hr''⟩ : Fin (Fintype.card Q)) ≤ ⟨s'', hs''⟩ :=
            hr''_le.trans (hinv.reach.r_le_s.trans hs_le)
          have hreach_suf : A.IsReachInterval (suffixOf π L) ⟨r'', hr''⟩ ⟨s'', hs''⟩ := by
            refine ⟨hr''_le_s'', fun q ↦ ?_⟩
            by_cases hqr : q ≤ ⟨r, hr_lt⟩
            · rw [hr''_mem_iff q hqr]
              exact ⟨fun h1 ↦ ⟨h1, hqr.trans (hinv.reach.r_le_s.trans hs_le)⟩, fun h1 ↦ h1.1⟩
            · by_cases hsq : ⟨s, hs_lt⟩ ≤ q
              · rw [hs''_mem_iff q hsq]
                exact ⟨fun h1 ↦ ⟨hr''_le.trans (hinv.reach.r_le_s.trans hsq), h1⟩, fun h1 ↦ h1.2⟩
              · have hq_in : A.stateEquiv q ∈ A.reachSet π :=
                  (hinv.reach.mem_iff q).mpr ⟨le_of_not_ge hqr, le_of_not_ge hsq⟩
                have hq_suf := A.reachSet_subset_of_suffix (suffixOf_isSuffix π L) hq_in
                exact ⟨fun _ ↦ ⟨hr''_le.trans (le_of_not_ge hqr), (le_of_not_ge hsq).trans hs_le⟩,
                  fun _ ↦ hq_suf⟩
          have hr''_mem : A.stateEquiv ⟨r'', hr''⟩ ∈ A.reachSet (suffixOf π L) :=
            (hreach_suf.mem_iff ⟨r'', hr''⟩).mpr ⟨le_rfl, hr''_le_s''⟩
          have hs''_mem : A.stateEquiv ⟨s'', hs''⟩ ∈ A.reachSet (suffixOf π L) :=
            (hreach_suf.mem_iff ⟨s'', hs''⟩).mpr ⟨hr''_le_s'', le_rfl⟩
          have hlcpMin'' := eval_case2LcpUpdateProg_left_eq A P hinv.reach hL_le_π hr''_le hr''_mem
          have hlcpMax'' := eval_case2LcpUpdateProg_right_eq A P hinv.reach hL_le_π hs_le hs''_mem
          rw [← hlmin_eq] at hlcpMin''
          rw [← hlmax_eq] at hlcpMax''
          simp only [hlcpMin'', hlcpMax'']
          have hsuf_eq : suffixOf π L = (P.take i).drop (i - L) :=
            suffixOf_take_drop P hinv.i_le hinv.len_le (le_of_lt hL_lt)
          have hinv' : MSLoopInv A P i L r'' s''
              (lcpPrefix (A.minStr (A.stateEquiv ⟨r'', hr''⟩)) (suffixOf π L).reverse)
              (lcpPrefix (A.maxStr (A.stateEquiv ⟨s'', hs''⟩)) (suffixOf π L).reverse) revOut := by
            refine ⟨hinv.i_le, le_trans (le_of_lt hL_lt) hinv.len_le, hr'', hs'',
              hsuf_eq ▸ hreach_suf, by rw [hsuf_eq], by rw [hsuf_eq],
              fun hi' ℓ' hℓ1 hℓ2 hocc ↦ ?_, hinv.out_len, hinv.out_spec⟩
            by_cases hℓ_le : ℓ' ≤ len
            · rw [A.occurs_iff] at hocc
              have hsuf' : (P.take i).drop (i - ℓ') = suffixOf π ℓ' :=
                (suffixOf_take_drop P hinv.i_le hinv.len_le hℓ_le).symm
              have hsame := A.reachSet_suffixOf_eq_of_gt hinv.reach hr_pos
                hℓ1 (hlen_π.symm ▸ hℓ_le)
              obtain ⟨u, hu⟩ := hocc
              rw [hsuf', reachSet_append_singleton, hsame, ← reachSet_append_singleton, hfwd] at hu
              exact hu
            · exact hinv.no_longer hi' ℓ' (Nat.lt_of_not_ge hℓ_le) hℓ2 hocc
          exact ih i L r'' s'' _ _ revOut (by omega) hinv'
      · simp only [hres] at hfwd ⊢
        obtain ⟨hr', hs', hreach'⟩ := hfwd
        have hlcpMin' := eval_case1LeftProg_eq A P hinv.reach hreach'
        have hlcpMax' := eval_case1RightProg_eq A P hinv.reach hreach'
        rw [hlen_π, ← hinv.lcpMin_eq] at hlcpMin'
        rw [hlen_π, ← hinv.lcpMax_eq] at hlcpMax'
        simp only [FreeM.eval_bind, hlcpMin', hlcpMax']
        have hπ'_eq : π ++ [P[i]'hi] = (P.take (i + 1)).drop (i + 1 - (len + 1)) :=
          take_drop_append_getElem P hi hinv.len_le
        have hreach_next : A.IsReachInterval ((P.take (i + 1)).drop (i + 1 - (len + 1)))
            ⟨r', hr'⟩ ⟨s', hs'⟩ := hπ'_eq ▸ hreach'
        have hstat_i : A.IsMatchingStat A.stateEquiv P i (len + 1) r' s' := by
          refine ⟨by have := hinv.len_le; omega, ?_, ?_, hreach_next.r_le_s, hs', fun k ↦ ?_⟩
          · rw [A.occurs_iff]
            exact ⟨A.stateEquiv ⟨r', hr'⟩,
              (hreach_next.mem_iff ⟨r', hr'⟩).mpr ⟨le_rfl, hreach_next.r_le_s⟩⟩
          · intro ℓ' hℓ1 hℓ2
            have hℓm : ℓ' - 1 ≤ i := by omega
            have hdrop : (P.take (i + 1)).drop (i + 1 - ℓ') =
                ((P.take i).drop (i - (ℓ' - 1))) ++ [P[i]'hi] := by
              have h := take_drop_append_getElem P hi hℓm
              rw [show ℓ' - 1 + 1 = ℓ' by omega] at h
              exact h.symm
            rw [hdrop]
            exact hinv.no_longer hi (ℓ' - 1) (by omega) hℓm
          · exact hreach_next.mem_iff k
        have hinv' : MSLoopInv A P (i + 1) (len + 1) r' s'
            (lcpPrefix (A.minStr (A.stateEquiv ⟨r', hr'⟩)) (π ++ [P[i]'hi]).reverse)
            (lcpPrefix (A.maxStr (A.stateEquiv ⟨s', hs'⟩)) (π ++ [P[i]'hi]).reverse)
            ((len + 1, r', s') :: revOut) := by
          refine ⟨by omega, by have := hinv.len_le; omega, hr', hs', hreach_next,
            by rw [hπ'_eq], by rw [hπ'_eq], fun hi1 ℓ' hℓ1 hℓ2 hocc ↦ ?_,
            by simp [hinv.out_len], fun j hj ↦ ?_⟩
          · rw [A.occurs_iff] at hocc
            obtain ⟨u, hu⟩ := hocc
            rw [reachSet_append_singleton, mem_forwardStep_iff] at hu
            obtain ⟨v, hv, _⟩ := hu
            exact hstat_i.maximal ℓ' hℓ1 hℓ2 ((A.occurs_iff _).mpr ⟨v, hv⟩)
          · simp only [List.reverse_cons]
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
            · have hget :
                  (revOut.reverse ++ [(len + 1, r', s')])[j]'(by simp [hinv.out_len]; omega) =
                  revOut.reverse[j]'(by simp [hinv.out_len, hlt]) :=
                List.getElem_append_left (by simp [hinv.out_len, hlt])
              simpa only [hget] using hinv.out_spec j hlt
            · have hget : (revOut.reverse ++ [(len + 1, r', s')])[j]'(by simp [hinv.out_len]) =
                  (len + 1, r', s') := by
                rw [List.getElem_append_right (by simp [hinv.out_len])]
                simp [hinv.out_len]
              simpa only [hget] using hstat_i
        exact ih (i + 1) (len + 1) r' s' _ _ _ (by omega) hinv'
    · have hi_eq : i = P.length := by have := hinv.i_le; omega
      subst hi_eq
      dsimp only
      unfold msLoopProg
      simp only [lt_irrefl, ↓reduceIte, FreeM.eval_pure]
      exact ⟨by simp [hinv.out_len], hinv.out_spec⟩

/-- **Correctness of `matchingStatsProg` (Theorem 6)**: for every finite Wheeler DFA `A` and every
pattern `P`, evaluating `matchingStatsProg` against `msOracleFromIndex (buildMSIndex A) P` returns
a list of length `P.length` whose `i`-th entry is the exact matching statistic `IsMatchingStat` at
position `i`. -/
theorem eval_matchingStatsProg_spec :
    let out := (matchingStatsProg (Fintype.card Q) A.edgeCount P.length).eval
      (msOracleFromIndex (buildMSIndex A) P)
    ∃ hlen : out.length = P.length,
      ∀ (i : ℕ) (hi : i < P.length),
        let t := out[i]'(hlen.symm ▸ hi)
        A.IsMatchingStat A.stateEquiv P i t.1 t.2.1 t.2.2 := by
  unfold matchingStatsProg
  have hinv0 : MSLoopInv A P 0 0 0 (Fintype.card Q - 1) 0 0 [] := by
    refine ⟨Nat.zero_le _, le_rfl, A.card_pos, by have := A.card_pos; omega,
      by simpa using A.isReachInterval_nil,
      by simp [lcpPrefix_nil],
      by simp [lcpPrefix_nil],
      fun _ ℓ' h1 h2 ↦ by omega,
      rfl, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  exact eval_msLoopProg_spec A P (2 * P.length) 0 0 0 (Fintype.card Q - 1) 0 0 [] (by omega) hinv0

/-- **Theorem 6 (`main.tex:373-375`)**: Given any finite Wheeler DFA `𝒜`, there exists a concrete
data structure (`buildMSIndex 𝒜 : WheelerMSIndex 𝒜`) occupying `O(|𝒜|)` words of width
`Θ(log |Q|)` together with a data-independent query program (`matchingStatsProg`) that computes the
exact matching statistics of any pattern `P` in `O(|P| log |𝒜|)` primitive queries. -/
theorem theorem_matchingStatistics :
    ∃ (C_space C_time : ℕ),
      ∀ {α : Type u} {Q : Type v} [LinearOrder α] [LinearOrder Q] [Fintype Q]
        (A : WheelerDFA α Q),
        let idx := buildMSIndex A
        idx.wordCount ≤ C_space * A.dfaSize ∧
        ∀ P : List α,
          let prog := matchingStatsProg (Fintype.card Q) A.edgeCount P.length
          prog.countQueries (msOracleFromIndex idx P) ≤
            C_time * (P.length * (Nat.log 2 A.dfaSize + 1)) ∧
          let out := prog.eval (msOracleFromIndex idx P)
          ∃ hlen : out.length = P.length,
            ∀ (i : ℕ) (hi : i < P.length),
              let t := out[i]'(hlen.symm ▸ hi)
              A.IsMatchingStat A.stateEquiv P i t.1 t.2.1 t.2.2 := by
  obtain ⟨C_space, hspace⟩ := exists_wordCount_linear
  exact ⟨C_space, 224, fun {_} {Q} _ _ _ A ↦
    ⟨hspace A, fun P ↦
      ⟨A.dfaSize_eq.symm ▸
        countQueries_matchingStatsProg_le (Fintype.card Q) A.edgeCount P.length _,
       eval_matchingStatsProg_spec A P⟩⟩⟩

end Correctness

/-! ### 4. Concrete Cyclic Branching Non-Vacuity Witness -/

section Witness

/-- Concrete 5-state cyclic branching transition relation over alphabet `Fin 2` (`0 = 'a'`,
`1 = 'b'`):
- `0 -a-> 1`, `0 -b-> 3`
- `1 -a-> 1` (self-loop), `1 -b-> 3`
- `2 -b-> 4`
- `3 -a-> 2`, `3 -b-> 4`
- `4 -a-> 2` (2-cycle `2 -b-> 4 -a-> 2`) -/
def exampleTr (u : Fin 5) (c : Fin 2) (v : Fin 5) : Prop :=
  (u = 0 ∧ c = 0 ∧ v = 1) ∨ (u = 1 ∧ c = 0 ∧ v = 1) ∨
  (u = 3 ∧ c = 0 ∧ v = 2) ∨ (u = 4 ∧ c = 0 ∧ v = 2) ∨
  (u = 0 ∧ c = 1 ∧ v = 3) ∨ (u = 1 ∧ c = 1 ∧ v = 3) ∨
  (u = 2 ∧ c = 1 ∧ v = 4) ∨ (u = 3 ∧ c = 1 ∧ v = 4)

/-- Concrete `InputConsistentDFA (Fin 2) (Fin 5)` for the 5-state cyclic branching automaton. -/
def exampleInputConsistentDFA : InputConsistentDFA (Fin 2) (Fin 5) where
  lts := ⟨exampleTr⟩
  start := 0
  accept := {1, 2, 4}
  label := fun q ↦ match q with
    | ⟨0, _⟩ => ⊥
    | ⟨1, _⟩ => ((0 : Fin 2) : WithBot (Fin 2))
    | ⟨2, _⟩ => ((0 : Fin 2) : WithBot (Fin 2))
    | ⟨3, _⟩ => ((1 : Fin 2) : WithBot (Fin 2))
    | ⟨4, _⟩ => ((1 : Fin 2) : WithBot (Fin 2))
  det := ⟨by
    intro s μ t₁ t₂ h1 h2
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h2 with ⟨h, _, rfl⟩ | ⟨h, _, rfl⟩ | ⟨h, _, rfl⟩ | ⟨h, _, rfl⟩ |
      ⟨h, _, rfl⟩ | ⟨h, _, rfl⟩ | ⟨h, _, rfl⟩ | ⟨h, _, rfl⟩ <;>
    first | rfl | contradiction⟩
  no_in_start := by
    intro u c htr
    rcases htr with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> contradiction
  reachable := by
    intro q
    fin_cases q
    · exact ⟨[], .refl⟩
    · exact ⟨[0], .stepL (Or.inl ⟨rfl, rfl, rfl⟩) .refl⟩
    · exact ⟨[1, 0], .stepL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
        (.stepL (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) .refl)⟩
    · exact ⟨[1], .stepL
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) .refl⟩
    · exact ⟨[1, 1], .stepL
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
        (.stepL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl, rfl, rfl⟩))))))) .refl)⟩
  label_start := rfl
  input_consistent := by
    intro u c v htr
    rcases htr with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
      ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rfl

/-- Concrete 5-state cyclic branching `WheelerDFA (Fin 2) (Fin 5)`. -/
def exampleWheelerDFA : WheelerDFA (Fin 2) (Fin 5) where
  toInputConsistentDFA := exampleInputConsistentDFA
  isWheeler :=
    { start_le := fun u ↦ Fin.zero_le u
      axiom1 := by
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp_all [exampleInputConsistentDFA]
      axiom2 := by
        intro u' u v' v a h1 h2 huv
        rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases h2 with ⟨rfl, ha, rfl⟩ | ⟨rfl, ha, rfl⟩ | ⟨rfl, ha, rfl⟩ | ⟨rfl, ha, rfl⟩ |
          ⟨rfl, ha, rfl⟩ | ⟨rfl, ha, rfl⟩ | ⟨rfl, ha, rfl⟩ | ⟨rfl, ha, rfl⟩ <;>
        first | decide | contradiction }

/-- Joint non-vacuity witness instantiating `WheelerDFA`, `wheelerLCP`, `lemma_rmq`, and
`theorem_matchingStatistics` on the concrete 5-state cyclic branching DFA `exampleWheelerDFA` and
the pattern `P = [a, a, b, b, b, a]` (which exercises self-loops, merging states, Case 1, and
Case 2). -/
theorem exampleWheelerDFA_witness :
    let A := exampleWheelerDFA
    let P : List (Fin 2) := [0, 0, 1, 1, 1, 0]
    Fintype.card (Fin 5) = 5 ∧
    A.lts.Tr 1 0 1 ∧
    A.lts.Tr 2 1 4 ∧
    A.lts.Tr 4 0 2 ∧
    (let out := (matchingStatsProg (Fintype.card (Fin 5)) A.edgeCount P.length).eval
        (msOracleFromIndex (buildMSIndex A) P)
     ∃ hlen : out.length = 6,
       ∀ (i : ℕ) (hi : i < 6),
         let t := out[i]'(hlen.symm ▸ hi)
         A.IsMatchingStat A.stateEquiv P i t.1 t.2.1 t.2.2) := by
  refine ⟨by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))),
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
    eval_matchingStatsProg_spec exampleWheelerDFA [0, 0, 1, 1, 1, 0]⟩

end Witness

end

end Papers.arxiv_2301_05338
