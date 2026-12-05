module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew N. Palmer, Simone Faro, Stefano
   Scafiti, "Efficient Online String Matching through Linked Weak Factors", arXiv:2310.15711,
   https://arxiv.org/abs/2310.15711. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15711.Preprocessing
public import CslibFrontier.Algorithms.Lean.KMP.Search
import Mathlib.Data.List.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Correctness of Hash Chain (`HC`) and Sentinel Hash Chain (`SHC`) (`arXiv:2310.15711`, §3.3–3.4)

Defines the `HC` and `SHC` online exact string matching algorithms (Fig. 2, `main.tex:287-347`),
proves shift safety, Optimisation 2 ($v = H_v$ pre-verification filter), Optimisation 3 (sentinel
fast-skip termination and in-bounds safety), exact string-matching soundness, completeness, strict
ordering, and equality with `Cslib.Algorithms.Lean.KMP.kmpMatches`, together with compiling
counterexamples for the literal `j - q` off-by-one on Fig. 2 `HC` lines 16–17 and `SHC` lines
20–21.

## Main definitions

* `Papers.arxiv_2310_15711.ScanOutcome`, `hcScanChain`, `hcLoop`, `hcSearch`: the Hash Chain
  (`HC`) algorithm (Fig. 2, with the sharp `j - q + 1` verification index repair).
* `Papers.arxiv_2310_15711.shcFastSkip`, `shcLoop`, `shcSearch`: the Sentinel Hash Chain (`SHC`)
  algorithm (Fig. 2, appending `x` to `y` as a sentinel with the sharp `j - q + 1` repair).
* `Papers.arxiv_2310_15711.hcSearchLiteral`, `shcSearchLiteral`: literal Fig. 2 `j - q`
  variants retained for the Case-1 formalization-note counterexamples.

## Main results

* `Papers.arxiv_2310_15711.no_match_of_filter_eq_zero`,
  `Papers.arxiv_2310_15711.no_match_of_link_eq_zero`: shift safety for empty buckets and
  unlinked adjacent $q$-grams (`main.tex:265, 268, 270`).
* `Papers.arxiv_2310_15711.hcScanChain_spec`,
  `Papers.arxiv_2310_15711.optimisation2_hash_matches_on_occurrence`,
  `Papers.arxiv_2310_15711.optimisation2_prunes_false_positive`: soundness and non-trivial
  pruning witness for Optimisation 2 (`main.tex:378-382`).
* `Papers.arxiv_2310_15711.hcSearch_spec`, `mem_hcSearch_iff`, `pairwise_lt_hcSearch`,
  `nodup_hcSearch`, `hcSearch_eq_kmpMatches`: full exact string-matching correctness of `HC`.
* `Papers.arxiv_2310_15711.shcFastSkip_spec`, `shcSearch_spec`, `mem_shcSearch_iff`,
  `pairwise_lt_shcSearch`, `nodup_shcSearch`, `shcSearch_eq_hcSearch`, `shcSearch_eq_kmpMatches`:
  sentinel termination/in-bounds guarantee and full exact string-matching correctness of `SHC`
  (`main.tex:383-388`).
* `Papers.arxiv_2310_15711.fig2_literal_index_eq_sub_one`,
  `Papers.arxiv_2310_15711.fig2_literal_hc_misses_match`,
  `Papers.arxiv_2310_15711.fig2_literal_shc_misses_match`: Case-1 formalization-note
  counterexamples for the literal `j - q` indexing in Fig. 2 (`main.tex:307-308, 344-345`).
-/

public section

namespace Papers.arxiv_2310_15711

open Cslib.Algorithms.Lean.KMP

/-! ## Searching Phase Definitions: `HC` and `SHC` (Section 3.3–3.4, Fig. 2) -/

/-- Result of the backward chain scan `while j >= i` in `HC` and `SHC` (Fig. 2, `HC` lines
8–14 / `SHC` lines 12–18): either `.broken j'` at the first unlinked preceding $q$-gram ending
at `j'`, or `.completed v` with the final hash value `v`. -/
inductive ScanOutcome where
  /-- The link test `z & LinkHash(v) = 0` failed at ending position `j`. -/
  | broken (j : ℕ)
  /-- The entire window chain passed; `lastHash` is the last computed hash value `v`. -/
  | completed (lastHash : ℕ)
  deriving DecidableEq, Repr

/-- Backward chain scan loop (`while j >= i`, Fig. 2 `HC` lines 8–13 / `SHC` lines 12–17). -/
@[expose] def hcScanChain {A : Type*} (code : A → ℕ) (y : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (i j v : ℕ) (z : BitVec w) : ScanOutcome :=
  if _hq : 1 ≤ q then
    if _h : i ≤ j ∧ q ≤ j then
      let j' := j - q
      let v' := hashPseudocode code y j' q s mask
      if (z &&& linkHash w v') == 0#w then
        .broken j'
      else
        let z' := F.getD v' 0#w
        hcScanChain code y q s mask w F i j' v' z'
    else
      .completed v
  else
    .completed v
termination_by j

/-- Main search loop of `HC` (Fig. 2, `main.tex:290-309`), using the exact window start
`p = jReset + 1 - q` (repairing the off-by-one `j - q` on lines 16–17 of Fig. 2). -/
@[expose] def hcLoop {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) (q w : ℕ) (prep : Preprocessed w) (j : ℕ) : List ℕ :=
  if _hq : 1 ≤ q ∧ q ≤ x.size then
    if _hj : j < y.size then
      let v := hashPseudocode code y j q prep.shift prep.mask
      let z := prep.filter.getD v 0#w
      if z == 0#w then
        hcLoop code x y q w prep (j + x.size - q + 1)
      else
        let i := j + 2 * q - x.size
        match hcScanChain code y q prep.shift prep.mask w prep.filter i j v z with
        | .broken jBroken =>
          let jNext := jBroken + x.size - q + 1
          if _hprog : j < jNext then
            hcLoop code x y q w prep jNext
          else []
        | .completed vEnd =>
          let jReset := i - q
          let p := jReset + 1 - q
          let jNext := jReset + x.size - q + 1
          let rest :=
            if _hprog : j < jNext then
              hcLoop code x y q w prep jNext
            else []
          if vEnd == prep.firstChainHash && y.extract p (p + x.size) == x then
            p :: rest
          else rest
    else []
  else []
termination_by y.size - j

/-- Hash Chain (`HC`) exact string matching algorithm (Fig. 2, `main.tex:287-309`, with repaired
window-start index `j - q + 1` on lines 16–17). -/
@[expose] def hcSearch {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) (q α w : ℕ) : List ℕ :=
  if 1 ≤ q ∧ q ≤ x.size then
    let prep := preprocess code x q α w
    hcLoop code x y q w prep (x.size - 1)
  else []

/-- Literal Fig. 2 `HC` search loop using the verbatim `j - q` verification/output index
(lines 16–17, `main.tex:307-308`) in `ℤ`, kept solely to exhibit the formalization-note
counterexample. -/
@[expose] def hcLoopLiteral {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) (q w : ℕ) (prep : Preprocessed w) (j : ℕ) : List ℤ :=
  if _hq : 1 ≤ q ∧ q ≤ x.size then
    if _hj : j < y.size then
      let v := hashPseudocode code y j q prep.shift prep.mask
      let z := prep.filter.getD v 0#w
      if z == 0#w then
        hcLoopLiteral code x y q w prep (j + x.size - q + 1)
      else
        let i := j + 2 * q - x.size
        match hcScanChain code y q prep.shift prep.mask w prep.filter i j v z with
        | .broken jBroken =>
          let jNext := jBroken + x.size - q + 1
          if _hprog : j < jNext then
            hcLoopLiteral code x y q w prep jNext
          else []
        | .completed vEnd =>
          let jReset := i - q
          let pInt : ℤ := (jReset : ℤ) - (q : ℤ)
          let jNext := jReset + x.size - q + 1
          let rest :=
            if _hprog : j < jNext then
              hcLoopLiteral code x y q w prep jNext
            else []
          if vEnd == prep.firstChainHash then
            if 0 ≤ pInt then
              let p := pInt.toNat
              if y.extract p (p + x.size) == x then pInt :: rest else rest
            else rest
          else rest
    else []
  else []
termination_by y.size - j

/-- Literal Fig. 2 `HC` algorithm with verbatim `j - q` verification/output index
(`main.tex:307-308`). -/
@[expose] def hcSearchLiteral {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) (q α w : ℕ) : List ℤ :=
  if 1 ≤ q ∧ q ≤ x.size then
    let prep := preprocess code x q α w
    hcLoopLiteral code x y q w prep (x.size - 1)
  else []

/-- Fast sentinel skip loop of `SHC` (Fig. 2, lines 6–7, `main.tex:325-326`): advances `j` by
`m - q + 1` while `F[Hash(ySent, j, q, s, F')] = 0`. -/
@[expose] def shcFastSkip {A : Type*} (code : A → ℕ) (ySent : Array A)
    (m q s mask w : ℕ) (F : Array (BitVec w)) (j : ℕ) : ℕ :=
  if _hq : 1 ≤ q ∧ q ≤ m then
    if _hj : j < ySent.size then
      let v := hashPseudocode code ySent j q s mask
      if F.getD v 0#w == 0#w then
        shcFastSkip code ySent m q s mask w F (j + m - q + 1)
      else j
    else j
  else j
termination_by ySent.size - j

/-- Main search loop of `SHC` (Fig. 2, `main.tex:323-346`, with repaired window-start index
`j - q + 1` on lines 20–21). -/
@[expose] def shcLoop {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x ySent : Array A) (n q w : ℕ) (prep : Preprocessed w) (j : ℕ) : List ℕ :=
  if _hq : 1 ≤ q ∧ q ≤ x.size then
    if _hj : j < n then
      let j1 := shcFastSkip code ySent x.size q prep.shift prep.mask w prep.filter j
      if _hj1 : j1 < n then
        let v := hashPseudocode code ySent j1 q prep.shift prep.mask
        let z := prep.filter.getD v 0#w
        let i := j1 + 2 * q - x.size
        match hcScanChain code ySent q prep.shift prep.mask w prep.filter i j1 v z with
        | .broken jBroken =>
          let jNext := jBroken + x.size - q + 1
          if _hprog : j < jNext then
            shcLoop code x ySent n q w prep jNext
          else []
        | .completed vEnd =>
          let jReset := i - q
          let p := jReset + 1 - q
          let jNext := jReset + x.size - q + 1
          let rest :=
            if _hprog : j < jNext then
              shcLoop code x ySent n q w prep jNext
            else []
          if vEnd == prep.firstChainHash && ySent.extract p (p + x.size) == x then
            p :: rest
          else rest
      else []
    else []
  else []
termination_by n - j

/-- Sentinel Hash Chain (`SHC`) exact string matching algorithm (Fig. 2, `main.tex:317-347`,
appending the sentinel pattern `x` to `y` and using the repaired `j - q + 1` index on lines
20–21). -/
@[expose] def shcSearch {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) (q α w : ℕ) : List ℕ :=
  if 1 ≤ q ∧ q ≤ x.size then
    let prep := preprocess code x q α w
    let ySent := y ++ x
    shcLoop code x ySent y.size q w prep (x.size - 1)
  else []

/-- Literal Fig. 2 `SHC` search loop using the verbatim `j - q` verification/output index
(lines 20–21, `main.tex:344-345`) in `ℤ`, for the formalization-note counterexample. -/
@[expose] def shcLoopLiteral {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x ySent : Array A) (n q w : ℕ) (prep : Preprocessed w) (j : ℕ) : List ℤ :=
  if _hq : 1 ≤ q ∧ q ≤ x.size then
    if _hj : j < n then
      let j1 := shcFastSkip code ySent x.size q prep.shift prep.mask w prep.filter j
      if _hj1 : j1 < n then
        let v := hashPseudocode code ySent j1 q prep.shift prep.mask
        let z := prep.filter.getD v 0#w
        let i := j1 + 2 * q - x.size
        match hcScanChain code ySent q prep.shift prep.mask w prep.filter i j1 v z with
        | .broken jBroken =>
          let jNext := jBroken + x.size - q + 1
          if _hprog : j < jNext then
            shcLoopLiteral code x ySent n q w prep jNext
          else []
        | .completed vEnd =>
          let jReset := i - q
          let pInt : ℤ := (jReset : ℤ) - (q : ℤ)
          let jNext := jReset + x.size - q + 1
          let rest :=
            if _hprog : j < jNext then
              shcLoopLiteral code x ySent n q w prep jNext
            else []
          if vEnd == prep.firstChainHash then
            if 0 ≤ pInt then
              let p := pInt.toNat
              if ySent.extract p (p + x.size) == x then pInt :: rest else rest
            else rest
          else rest
      else []
    else []
  else []
termination_by n - j

/-- Literal Fig. 2 `SHC` algorithm with verbatim `j - q` verification/output index
(`main.tex:344-345`). -/
@[expose] def shcSearchLiteral {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) (q α w : ℕ) : List ℤ :=
  if 1 ≤ q ∧ q ≤ x.size then
    let prep := preprocess code x q α w
    let ySent := y ++ x
    shcLoopLiteral code x ySent y.size q w prep (x.size - 1)
  else []

/-! ## Step and Base Equation API for `hcScanChain`, `hcLoop`, `shcFastSkip`, and `shcLoop` -/

/-- Unfolding lemma for `hcScanChain` when the link test fails and the loop breaks. -/
theorem hcScanChain_step_break {A : Type*} (code : A → ℕ) (y : Array A)
    {q s mask w i j v : ℕ} {F : Array (BitVec w)} {z : BitVec w}
    (hq : 1 ≤ q) (hij : i ≤ j) (hqj : q ≤ j)
    (hbrk : (z &&& linkHash w (hashPseudocode code y (j - q) q s mask)) = 0#w) :
    hcScanChain code y q s mask w F i j v z = .broken (j - q) := by
  rw [hcScanChain]
  simp [hq, hij, hqj, hbrk]

/-- Unfolding lemma for `hcScanChain` when the link test succeeds and the loop continues. -/
theorem hcScanChain_step_cont {A : Type*} (code : A → ℕ) (y : Array A)
    {q s mask w i j v : ℕ} {F : Array (BitVec w)} {z : BitVec w}
    (hq : 1 ≤ q) (hij : i ≤ j) (hqj : q ≤ j)
    (hcont : (z &&& linkHash w (hashPseudocode code y (j - q) q s mask)) ≠ 0#w) :
    hcScanChain code y q s mask w F i j v z =
      let v' := hashPseudocode code y (j - q) q s mask
      hcScanChain code y q s mask w F i (j - q) v' (F.getD v' 0#w) := by
  rw [hcScanChain]
  have hbeq : ((z &&& linkHash w (hashPseudocode code y (j - q) q s mask)) == 0#w) = false :=
    beq_false_of_ne hcont
  simp [hq, hij, hqj, hbeq]

/-- Base lemma for `hcScanChain` when `¬ (i ≤ j ∧ q ≤ j)`. -/
theorem hcScanChain_base_of_not {A : Type*} (code : A → ℕ) (y : Array A)
    {q s mask w i j v : ℕ} {F : Array (BitVec w)} {z : BitVec w}
    (hq : 1 ≤ q) (hnot : ¬ (i ≤ j ∧ q ≤ j)) :
    hcScanChain code y q s mask w F i j v z = .completed v := by
  rw [hcScanChain]
  simp [hq, hnot]

/-- Base lemma for `hcScanChain` when `j < i`. -/
theorem hcScanChain_base {A : Type*} (code : A → ℕ) (y : Array A)
    {q s mask w i j v : ℕ} {F : Array (BitVec w)} {z : BitVec w}
    (hq : 1 ≤ q) (hlt : j < i) :
    hcScanChain code y q s mask w F i j v z = .completed v :=
  hcScanChain_base_of_not code y hq (by omega)

/-- Appending a sentinel array `x` to `y` leaves `hcScanChain` unchanged when `j < y.size`. -/
theorem hcScanChain_append_left {A : Type*} (code : A → ℕ) (y x : Array A)
    {q s mask w i : ℕ} (F : Array (BitVec w)) (j v : ℕ) (z : BitVec w) (hj : j < y.size) :
    hcScanChain code (y ++ x) q s mask w F i j v z =
      hcScanChain code y q s mask w F i j v z := by
  induction j using Nat.strongRecOn generalizing v z with
  | ind j ih =>
    rw [hcScanChain, hcScanChain]
    split_ifs with hq hcond
    · dsimp only
      have hlt : j - q < y.size := by omega
      rw [hashPseudocode_append_left code y x hlt]
      split_ifs with hbrk
      · rfl
      · exact ih (j - q) (by omega) _ _ hlt
    · rfl
    · rfl

/-- Base equation for `hcLoop` when `¬ j < y.size`. -/
theorem hcLoop_of_ge {A : Type*} [DecidableEq A] (code : A → ℕ)
    {x y : Array A} {q w j : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hj : ¬ j < y.size)
    (prep : Preprocessed w) :
    hcLoop code x y q w prep j = [] := by
  rw [hcLoop]
  simp [hq, hqm, hj]

/-- Step equation for `hcLoop` when bucket `z = 0#w`. -/
theorem hcLoop_step_zero {A : Type*} [DecidableEq A] (code : A → ℕ)
    {x y : Array A} {q w j : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hj : j < y.size)
    (prep : Preprocessed w)
    (hz : prep.filter.getD (hashPseudocode code y j q prep.shift prep.mask) 0#w = 0#w) :
    hcLoop code x y q w prep j = hcLoop code x y q w prep (j + x.size - q + 1) := by
  rw [hcLoop]
  simp [hq, hqm, hj, hz]

/-- Step equation for `hcLoop` when `z ≠ 0#w` and `hcScanChain` returns `.broken jBroken`. -/
theorem hcLoop_step_broken {A : Type*} [DecidableEq A] (code : A → ℕ)
    {x y : Array A} {q w j jBroken : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hj : j < y.size)
    (prep : Preprocessed w)
    (hz : prep.filter.getD (hashPseudocode code y j q prep.shift prep.mask) 0#w ≠ 0#w)
    (hscan : hcScanChain code y q prep.shift prep.mask w prep.filter (j + 2 * q - x.size) j
        (hashPseudocode code y j q prep.shift prep.mask)
        (prep.filter.getD (hashPseudocode code y j q prep.shift prep.mask) 0#w) =
      .broken jBroken) :
    hcLoop code x y q w prep j =
      if j < jBroken + x.size - q + 1 then
        hcLoop code x y q w prep (jBroken + x.size - q + 1)
      else [] := by
  rw [hcLoop]
  have hbeq : (prep.filter.getD (hashPseudocode code y j q prep.shift prep.mask) 0#w == 0#w) =
      false := beq_false_of_ne hz
  simp only [hq, hqm, and_self, hj, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte, hscan,
    dite_eq_ite]

/-- Step equation for `hcLoop` when `z ≠ 0#w` and `hcScanChain` returns `.completed vEnd`. -/
theorem hcLoop_step_completed {A : Type*} [DecidableEq A] (code : A → ℕ)
    {x y : Array A} {q w j vEnd : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hj : j < y.size)
    (prep : Preprocessed w)
    (hz : prep.filter.getD (hashPseudocode code y j q prep.shift prep.mask) 0#w ≠ 0#w)
    (hscan : hcScanChain code y q prep.shift prep.mask w prep.filter (j + 2 * q - x.size) j
        (hashPseudocode code y j q prep.shift prep.mask)
        (prep.filter.getD (hashPseudocode code y j q prep.shift prep.mask) 0#w) =
      .completed vEnd) :
    hcLoop code x y q w prep j =
      let jReset := j + 2 * q - x.size - q
      let p := jReset + 1 - q
      let jNext := jReset + x.size - q + 1
      let rest := if j < jNext then hcLoop code x y q w prep jNext else []
      if vEnd == prep.firstChainHash && y.extract p (p + x.size) == x then
        p :: rest
      else rest := by
  rw [hcLoop]
  have hbeq : (prep.filter.getD (hashPseudocode code y j q prep.shift prep.mask) 0#w == 0#w) =
      false := beq_false_of_ne hz
  simp only [hq, hqm, and_self, hj, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte, hscan,
    dite_eq_ite]

/-- Characterization of `hcSearch` under valid parameters `1 ≤ q ≤ x.size`. -/
theorem hcSearch_of_valid {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) :
    hcSearch code x y q α w =
      hcLoop code x y q w (preprocess code x q α w) (x.size - 1) := by
  unfold hcSearch
  simp [hq, hqm]

/-- Base equation for `shcFastSkip` when `¬ j < ySent.size`. -/
theorem shcFastSkip_of_ge {A : Type*} (code : A → ℕ) (ySent : Array A)
    {m q s mask w j : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m) (hj : ¬ j < ySent.size)
    (F : Array (BitVec w)) :
    shcFastSkip code ySent m q s mask w F j = j := by
  rw [shcFastSkip]
  simp [hq, hqm, hj]

/-- Step equation for `shcFastSkip` when the current bucket is zero. -/
theorem shcFastSkip_step_zero {A : Type*} (code : A → ℕ) (ySent : Array A)
    {m q s mask w j : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m) (hj : j < ySent.size)
    (F : Array (BitVec w))
    (hz : F.getD (hashPseudocode code ySent j q s mask) 0#w = 0#w) :
    shcFastSkip code ySent m q s mask w F j =
      shcFastSkip code ySent m q s mask w F (j + m - q + 1) := by
  rw [shcFastSkip]
  simp [hq, hqm, hj, hz]

/-- Stop equation for `shcFastSkip` when the current bucket is nonzero. -/
theorem shcFastSkip_step_ne_zero {A : Type*} (code : A → ℕ) (ySent : Array A)
    {m q s mask w j : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m) (hj : j < ySent.size)
    (F : Array (BitVec w))
    (hz : F.getD (hashPseudocode code ySent j q s mask) 0#w ≠ 0#w) :
    shcFastSkip code ySent m q s mask w F j = j := by
  rw [shcFastSkip]
  have hbeq : (F.getD (hashPseudocode code ySent j q s mask) 0#w == 0#w) = false :=
    beq_false_of_ne hz
  simp only [hq, hqm, and_self, hj, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte]

/-- Base equation for `shcLoop` when `¬ j < n`. -/
theorem shcLoop_of_ge {A : Type*} [DecidableEq A] (code : A → ℕ)
    {x ySent : Array A} {n q w j : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hj : ¬ j < n)
    (prep : Preprocessed w) :
    shcLoop code x ySent n q w prep j = [] := by
  rw [shcLoop]
  simp [hq, hqm, hj]

/-- Stop equation for `shcLoop` when the fast sentinel skip lands at `j1 ≥ n`. -/
theorem shcLoop_of_skip_ge {A : Type*} [DecidableEq A] (code : A → ℕ)
    {x ySent : Array A} {n q w j : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hj : j < n)
    (prep : Preprocessed w)
    (hj1 : ¬ shcFastSkip code ySent x.size q prep.shift prep.mask w prep.filter j < n) :
    shcLoop code x ySent n q w prep j = [] := by
  rw [shcLoop]
  simp [hq, hqm, hj, hj1]

/-- Step equation for `shcLoop` when `j1 < n` and `hcScanChain` returns `.broken jBroken`. -/
theorem shcLoop_step_broken {A : Type*} [DecidableEq A] (code : A → ℕ)
    {x ySent : Array A} {n q w j jBroken : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hj : j < n)
    (prep : Preprocessed w)
    (hj1 : shcFastSkip code ySent x.size q prep.shift prep.mask w prep.filter j < n)
    (hscan :
      let j1 := shcFastSkip code ySent x.size q prep.shift prep.mask w prep.filter j
      hcScanChain code ySent q prep.shift prep.mask w prep.filter (j1 + 2 * q - x.size) j1
        (hashPseudocode code ySent j1 q prep.shift prep.mask)
        (prep.filter.getD (hashPseudocode code ySent j1 q prep.shift prep.mask) 0#w) =
      .broken jBroken) :
    shcLoop code x ySent n q w prep j =
      if j < jBroken + x.size - q + 1 then
        shcLoop code x ySent n q w prep (jBroken + x.size - q + 1)
      else [] := by
  rw [shcLoop]
  dsimp only at hscan ⊢
  simp only [hq, hqm, and_self, hj, hj1, ↓reduceDIte, hscan, dite_eq_ite]

/-- Step equation for `shcLoop` when `j1 < n` and `hcScanChain` returns `.completed vEnd`. -/
theorem shcLoop_step_completed {A : Type*} [DecidableEq A] (code : A → ℕ)
    {x ySent : Array A} {n q w j vEnd : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hj : j < n)
    (prep : Preprocessed w)
    (hj1 : shcFastSkip code ySent x.size q prep.shift prep.mask w prep.filter j < n)
    (hscan :
      let j1 := shcFastSkip code ySent x.size q prep.shift prep.mask w prep.filter j
      hcScanChain code ySent q prep.shift prep.mask w prep.filter (j1 + 2 * q - x.size) j1
        (hashPseudocode code ySent j1 q prep.shift prep.mask)
        (prep.filter.getD (hashPseudocode code ySent j1 q prep.shift prep.mask) 0#w) =
      .completed vEnd) :
    shcLoop code x ySent n q w prep j =
      let j1 := shcFastSkip code ySent x.size q prep.shift prep.mask w prep.filter j
      let jReset := j1 + 2 * q - x.size - q
      let p := jReset + 1 - q
      let jNext := jReset + x.size - q + 1
      let rest := if j < jNext then shcLoop code x ySent n q w prep jNext else []
      if vEnd == prep.firstChainHash && ySent.extract p (p + x.size) == x then
        p :: rest
      else rest := by
  rw [shcLoop]
  dsimp only at hscan ⊢
  simp only [hq, hqm, and_self, hj, hj1, ↓reduceDIte, hscan, dite_eq_ite]

/-- Characterization of `shcSearch` under valid parameters `1 ≤ q ≤ x.size`. -/
theorem shcSearch_of_valid {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) :
    shcSearch code x y q α w =
      shcLoop code x (y ++ x) y.size q w (preprocess code x q α w) (x.size - 1) := by
  unfold shcSearch
  simp [hq, hqm]

/-! ## Shift Safety Lemmas (Section 3.3, `main.tex:265, 268, 270`) -/

private theorem extract_sub_of_isMatchAt {A : Type*} {x y : Array A} {s a b : ℕ}
    (hm : IsMatchAt x y s) (hab : a ≤ b) (hb : b ≤ x.size) :
    y.extract (s + a) (s + b) = x.extract a b := by
  rcases hm with ⟨hsle, hext⟩
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    simp only [Array.size_extract] at h1 h2
    rw [Array.getElem_extract, Array.getElem_extract]
    have hget := congrArg (fun arr : Array A ↦ arr[a + i]?) hext
    rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem?_eq_getElem (by omega),
      Array.getElem_extract] at hget
    have heq := Option.some.inj hget
    rw [← heq]
    congr 1
    omega

/-- **Empty-bucket shift safety (`main.tex:268`)**: if the $q$-gram ending at `j` in `y` hashes
to an empty bucket `F[v] = 0`, then no occurrence of `x` in `y` covers position `j`, so every
window start `s` with `j + 1 - x.size ≤ s ≤ j + 1 - q` is ruled out. -/
theorem no_match_of_filter_eq_zero {A : Type*} (code : A → ℕ) {x y : Array A}
    {q α w j s : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w)
    (hj1 : q - 1 ≤ j) (hj2 : j < y.size)
    (hzero : (preprocess code x q α w).filter.getD
        (hashPseudocode code y j q (bitShift α q) (filterMask α)) 0#w = 0#w)
    (hs1 : j + 1 ≤ s + x.size) (hs2 : s + q - 1 ≤ j) :
    ¬ IsMatchAt x y s := by
  intro hm
  have hpx1 : q - 1 ≤ j - s := by omega
  have hpx2 : j - s < x.size := by omega
  have hext : x.extract (j - s + 1 - q) (j - s + 1) = y.extract (j + 1 - q) (j + 1) := by
    have hsub := extract_sub_of_isMatchAt hm (a := j - s + 1 - q) (b := j - s + 1)
      (by omega) (by omega)
    rw [show s + (j - s + 1 - q) = j + 1 - q by omega,
      show s + (j - s + 1) = j + 1 by omega] at hsub
    exact hsub.symm
  have hhash := hashPseudocode_congr_extract code (s := bitShift α q) (α := α)
    (by omega) hpx2 (by omega) hj2 hext
  have hne := preprocess_factor_ne_zero code x (α := α) hq hqm hw hpx1 hpx2
  dsimp only [shift_preprocess, mask_preprocess] at hne
  rw [hhash] at hne
  exact hne hzero

/-- **Unlinked-pair shift safety (`main.tex:265, 270`)**: if the adjacent $q$-grams ending at
`j'` and `j' + q` in `y` fail the link test `F[h(u)] & λ(h(u_p)) = 0`, then no occurrence of `x`
in `y` covers both $q$-grams, so every window start `s` with `j' + q + 1 - x.size ≤ s ≤ j' + 1 - q`
is ruled out. -/
theorem no_match_of_link_eq_zero {A : Type*} (code : A → ℕ) {x y : Array A}
    {q α w j' s : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w)
    (hj1 : q - 1 ≤ j') (hj2 : j' + q < y.size)
    (hzero : ((preprocess code x q α w).filter.getD
        (hashPseudocode code y (j' + q) q (bitShift α q) (filterMask α)) 0#w &&&
        linkHash w (hashPseudocode code y j' q (bitShift α q) (filterMask α))) = 0#w)
    (hs1 : j' + q + 1 ≤ s + x.size) (hs2 : s + q - 1 ≤ j') :
    ¬ IsMatchAt x y s := by
  intro hm
  have hpx1 : 2 * q - 1 ≤ j' + q - s := by omega
  have hpx2 : j' + q - s < x.size := by omega
  have hpx_prev : j' + q - s - q = j' - s := by omega
  have hext2 : x.extract (j' + q - s + 1 - q) (j' + q - s + 1) =
      y.extract (j' + q + 1 - q) (j' + q + 1) := by
    have hsub := extract_sub_of_isMatchAt hm (a := j' + q - s + 1 - q) (b := j' + q - s + 1)
      (by omega) (by omega)
    rw [show s + (j' + q - s + 1 - q) = j' + q + 1 - q by omega,
      show s + (j' + q - s + 1) = j' + q + 1 by omega] at hsub
    exact hsub.symm
  have hext1 : x.extract (j' - s + 1 - q) (j' - s + 1) = y.extract (j' + 1 - q) (j' + 1) := by
    have hsub := extract_sub_of_isMatchAt hm (a := j' - s + 1 - q) (b := j' - s + 1)
      (by omega) (by omega)
    rw [show s + (j' - s + 1 - q) = j' + 1 - q by omega,
      show s + (j' - s + 1) = j' + 1 by omega] at hsub
    exact hsub.symm
  have hhash2 := hashPseudocode_congr_extract code (s := bitShift α q) (α := α)
    (by omega) hpx2 (by omega) hj2 hext2
  have hhash1 := hashPseudocode_congr_extract code (s := bitShift α q) (α := α)
    (by omega) (by omega : j' - s < x.size) (by omega) (by omega : j' < y.size) hext1
  have hne := preprocess_adjacent_link code x (α := α) hq hqm hw hpx1 hpx2
  dsimp only [shift_preprocess, mask_preprocess] at hne
  rw [hpx_prev, hhash2, hhash1] at hne
  exact hne hzero

/-! ## Backward Chain Scan & Optimisation 2 (`main.tex:297-308, 378-382`) -/

/-- Complete specification of `hcScanChain`:
* If it returns `.broken jBroken`, then `i - q ≤ jBroken < j`, and no match of `x` in `y` starts
  in `[j₀ + 1 - x.size, jBroken + 1 - q]`.
* If it returns `.completed vEnd`, then `vEnd` is the hash of the $q$-gram ending at
  `(i - q) + (j - (i - q)) % q`. -/
theorem hcScanChain_spec {A : Type*} (code : A → ℕ) {x y : Array A}
    {q α w j₀ j : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w)
    (hj₀_lo : x.size - 1 ≤ j₀) (hj₀_hi : j₀ < y.size)
    (hj_lo : j₀ + 2 * q - x.size - q ≤ j) (hj_hi : j ≤ j₀) :
    let prep := preprocess code x q α w
    let i := j₀ + 2 * q - x.size
    let v := hashPseudocode code y j q prep.shift prep.mask
    let z := prep.filter.getD v 0#w
    match hcScanChain code y q prep.shift prep.mask w prep.filter i j v z with
    | .broken jBroken =>
      i - q ≤ jBroken ∧ jBroken < j ∧
        ∀ s, j₀ + 1 - x.size ≤ s → s ≤ jBroken + 1 - q → ¬ IsMatchAt x y s
    | .completed vEnd =>
      vEnd = hashPseudocode code y ((i - q) + (j - (i - q)) % q) q prep.shift prep.mask := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro prep i v z
    by_cases hij : i ≤ j
    · have hqj : q ≤ j := by omega
      have hj'_lo : i - q ≤ j - q := by omega
      have hj'_lt : j - q < j := by omega
      let v' := hashPseudocode code y (j - q) q prep.shift prep.mask
      by_cases hbrk : (z &&& linkHash w v') = 0#w
      · rw [hcScanChain_step_break code y hq hij hqj hbrk]
        refine ⟨hj'_lo, hj'_lt, fun s hs1 hs2 ↦ ?_⟩
        have hstep_eq : (j - q) + q = j := by omega
        have hzero : ((preprocess code x q α w).filter.getD
            (hashPseudocode code y ((j - q) + q) q (bitShift α q) (filterMask α)) 0#w &&&
            linkHash w (hashPseudocode code y (j - q) q (bitShift α q) (filterMask α))) = 0#w := by
          simpa only [hstep_eq, z, v, v', prep, shift_preprocess, mask_preprocess] using hbrk
        exact no_match_of_link_eq_zero code hq hqm hw (by omega) (by omega) hzero
          (by omega) (by omega)
      · rw [hcScanChain_step_cont code y hq hij hqj hbrk]
        have hrec := ih (j - q) hj'_lt (by omega) (by omega)
        dsimp only at hrec ⊢
        cases hres : hcScanChain code y q prep.shift prep.mask w prep.filter i (j - q) v'
            (prep.filter.getD v' 0#w) with
        | broken jBroken =>
          rw [hres] at hrec
          exact ⟨hrec.1, lt_trans hrec.2.1 hj'_lt, hrec.2.2⟩
        | completed vEnd =>
          rw [hres] at hrec
          have hmod : (j - q - (i - q)) % q = (j - (i - q)) % q := by
            have hEq : j - (i - q) = (j - q - (i - q)) + q := by omega
            conv_rhs => rw [hEq, Nat.add_mod_right]
          rw [hmod] at hrec
          exact hrec
    · have hlt : j < i := by omega
      rw [hcScanChain_base code y hq hlt]
      have hdiff : j - (i - q) < q := by omega
      rw [Nat.mod_eq_of_lt hdiff, show i - q + (j - (i - q)) = j by omega]

/-- **Optimisation 2 soundness (`main.tex:378-382`)**: if `x` occurs in `y` at window start `p`,
then the backward chain scan from `j₀ = p + x.size - 1` completes without breaking and returns
`vEnd = (preprocess code x q α w).firstChainHash` ($H_v$). -/
theorem optimisation2_hash_matches_on_occurrence {A : Type*} (code : A → ℕ) {x y : Array A}
    {q α w p : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) (hm : IsMatchAt x y p) :
    let prep := preprocess code x q α w
    let j₀ := p + x.size - 1
    let i := j₀ + 2 * q - x.size
    let v := hashPseudocode code y j₀ q prep.shift prep.mask
    let z := prep.filter.getD v 0#w
    hcScanChain code y q prep.shift prep.mask w prep.filter i j₀ v z =
      .completed prep.firstChainHash := by
  intro prep j₀ i v z
  have hspec := hcScanChain_spec code (x := x) (y := y) (q := q) (α := α) (w := w)
    (j₀ := j₀) (j := j₀) hq hqm hw (by omega) (by have := hm.1; omega) (by omega) le_rfl
  dsimp only at hspec
  cases hres : hcScanChain code y q prep.shift prep.mask w prep.filter i j₀ v z with
  | broken jBroken =>
    rw [hres] at hspec
    exfalso
    exact hspec.2.2 p (by omega) (by omega) hm
  | completed vEnd =>
    rw [hres] at hspec
    congr 1
    rw [hspec, firstChainHash_preprocess code x hq hqm]
    have hpos_y : i - q + (j₀ - (i - q)) % q = p + ((q - 1) + (x.size - q) % q) := by
      have hiq : i - q = p + (q - 1) := by omega
      have hdiff : j₀ - (i - q) = x.size - q := by omega
      rw [hdiff, hiq]
      omega
    rw [hpos_y]
    have hpx_end : (q - 1) + (x.size - q) % q < x.size := by
      have hmod_le : (x.size - q) % q ≤ x.size - q := Nat.mod_le _ _
      omega
    have hext : y.extract (p + ((q - 1) + (x.size - q) % q) + 1 - q)
        (p + ((q - 1) + (x.size - q) % q) + 1) =
        x.extract ((q - 1) + (x.size - q) % q + 1 - q)
          ((q - 1) + (x.size - q) % q + 1) := by
      have hsub := extract_sub_of_isMatchAt hm
        (a := (q - 1) + (x.size - q) % q + 1 - q)
        (b := (q - 1) + (x.size - q) % q + 1) (by omega) (by omega)
      rw [show p + ((q - 1) + (x.size - q) % q + 1 - q) =
          p + ((q - 1) + (x.size - q) % q) + 1 - q by omega,
        show p + ((q - 1) + (x.size - q) % q + 1) =
          p + ((q - 1) + (x.size - q) % q) + 1 by omega] at hsub
      exact hsub
    exact hashPseudocode_congr_extract code (s := bitShift α q) (α := α)
      (by omega) (by have := hm.1; omega) (by omega) hpx_end hext

/-- **Optimisation 2 pruning witness (`main.tex:379`)**: on pattern `x = #[0, 2, 1, 2]` and
non-matching window `y = #[1, 2, 1, 2]` (`q = 1, α = 3, w = 8`), the backward chain scan
completes without breaking, yet `vEnd = 1 ≠ 0 = H_v`, rejecting the window without performing
full pattern verification. -/
theorem optimisation2_prunes_false_positive :
    let x : Array ℕ := #[0, 2, 1, 2]
    let y : Array ℕ := #[1, 2, 1, 2]
    let prep := preprocess id x 1 3 8
    let v := hashPseudocode id y 3 1 prep.shift prep.mask
    let z := prep.filter.getD v 0#8
    z ≠ 0#8 ∧
      hcScanChain id y 1 prep.shift prep.mask 8 prep.filter 1 3 v z = .completed 1 ∧
      1 ≠ prep.firstChainHash ∧ ¬ IsMatchAt x y 0 := by
  intro x y prep v z
  have hprep : prep = ⟨#[1#8, 4#8, 3#8, 0#8, 0#8, 0#8, 0#8, 0#8], 3, 7, 0⟩ := by
    have hshift : bitShift 3 1 = 3 := by decide
    have hmask : filterMask 3 = 7 := by decide
    have hmin1 : min (x.size + 1 - 1) 1 = 1 := by decide
    have hmin2 : min (2 * 1 - 1) x.size - (1 - 1) = 1 := by decide
    dsimp only [prep]
    rw [preprocess_eq_mk]
    dsimp only
    rw [hshift, hmask, hmin1, hmin2, preprocessChainsAux_succ]
    dsimp only
    rw [linkChainAux_step id x (by omega) (by decide),
      linkChainAux_step id x (by omega) (by decide),
      linkChainAux_step id x (by omega) (by decide),
      linkChainAux_base id x (by omega) (by decide),
      preprocessChainsAux_zero,
      markFirstQGramsAux_succ, markFirstQGramsAux_zero]
    congr 1 <;> decide
  have hv_eq : v = 2 := by
    simp only [v, hprep, y]
    decide
  have hz_eq : z = 3#8 := by
    simp only [z, hv_eq, hprep]
    decide
  refine ⟨by rw [hz_eq]; decide, ?_, by rw [hprep]; decide, ?_⟩
  · rw [hprep, hv_eq, hz_eq]
    rw [hcScanChain_step_cont id y (by omega) (by omega) (by omega) (by decide)]
    rw [hcScanChain_step_cont id y (by omega) (by omega) (by omega) (by decide)]
    rw [hcScanChain_step_cont id y (by omega) (by omega) (by omega) (by decide)]
    rw [hcScanChain_base id y (by omega) (by omega)]
    congr 1
    decide
  · intro hm
    have h := congrArg (fun a : Array ℕ ↦ a[0]?) hm.2
    simp [x, y] at h

/-! ## Hash Chain (`HC`) Exact String Matching Correctness (`main.tex:261-310`) -/

private theorem hcLoop_spec {A : Type*} [DecidableEq A] (code : A → ℕ)
    {x y : Array A} {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w)
    (j : ℕ) (hjlo : x.size - 1 ≤ j) :
    let prep := preprocess code x q α w
    (∀ s, s ∈ hcLoop code x y q w prep j ↔ j + 1 - x.size ≤ s ∧ IsMatchAt x y s) ∧
      (hcLoop code x y q w prep j).Pairwise (· < ·) := by
  induction hn : y.size - j using Nat.strongRecOn generalizing j with
  | ind d ih =>
    intro prep
    rw [hcLoop]
    simp only [hq, hqm, and_self, ↓reduceDIte]
    by_cases hj : j < y.size
    · simp only [hj, ↓reduceDIte]
      let v := hashPseudocode code y j q prep.shift prep.mask
      let z := prep.filter.getD v 0#w
      by_cases hz : z = 0#w
      · have hbeq : (z == 0#w) = true := beq_iff_eq.mpr hz
        simp only [z, v] at hbeq
        simp only [hbeq, ↓reduceIte]
        have hstep : j < j + x.size - q + 1 := by omega
        obtain ⟨hmem_r, hpw_r⟩ := ih (y.size - (j + x.size - q + 1)) (by omega)
          (j + x.size - q + 1) (by omega) rfl
        refine ⟨fun s ↦ (hmem_r s).trans ?_, hpw_r⟩
        constructor
        · rintro ⟨hs, hm⟩; exact ⟨by omega, hm⟩
        · rintro ⟨hs, hm⟩
          refine ⟨?_, hm⟩
          by_contra hlt
          exact no_match_of_filter_eq_zero code hq hqm hw (by omega) hj hz
            (by omega) (by omega) hm
      · have hbeq : (z == 0#w) = false := beq_false_of_ne hz
        simp only [z, v] at hbeq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        let i := j + 2 * q - x.size
        have hscan := hcScanChain_spec code (x := x) (y := y) (q := q) (α := α) (w := w)
          (j₀ := j) (j := j) hq hqm hw hjlo hj (by omega) le_rfl
        dsimp only at hscan
        cases hres : hcScanChain code y q prep.shift prep.mask w prep.filter i j v z with
        | broken jBroken =>
          rw [hres] at hscan
          have hprog : j < jBroken + x.size - q + 1 := by omega
          simp only [hprog, ↓reduceDIte]
          obtain ⟨hmem_r, hpw_r⟩ := ih (y.size - (jBroken + x.size - q + 1)) (by omega)
            (jBroken + x.size - q + 1) (by omega) rfl
          refine ⟨fun s ↦ (hmem_r s).trans ?_, hpw_r⟩
          constructor
          · rintro ⟨hs, hm⟩; exact ⟨by omega, hm⟩
          · rintro ⟨hs, hm⟩
            refine ⟨?_, hm⟩
            by_contra hlt
            exact hscan.2.2 s hs (by omega) hm
        | completed vEnd =>
          rw [hres] at hscan
          have hprog : j < i - q + x.size - q + 1 := by omega
          have hp_eq : i - q + 1 - q = j + 1 - x.size := by omega
          have hjnext_eq : i - q + x.size - q + 1 = j + 1 := by omega
          dsimp only [i] at hprog hp_eq hjnext_eq
          simp only [hprog, ↓reduceDIte]
          obtain ⟨hmem_r, hpw_r⟩ := ih (y.size - (j + 2 * q - x.size - q + x.size - q + 1))
            (by omega) (j + 2 * q - x.size - q + x.size - q + 1) (by omega) rfl
          have hrest_iff : ∀ s, s ∈ hcLoop code x y q w prep
              (j + 2 * q - x.size - q + x.size - q + 1) ↔
                j + 1 - x.size + 1 ≤ s ∧ IsMatchAt x y s := by
            intro s
            rw [hmem_r s, hjnext_eq]
            constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩)
          rw [hp_eq]
          by_cases hcond : (vEnd == prep.firstChainHash &&
              y.extract (j + 1 - x.size) (j + 1 - x.size + x.size) == x) = true
          · simp only [hcond, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            have hmatch_p : IsMatchAt x y (j + 1 - x.size) := ⟨by omega, hcond.2⟩
            refine ⟨fun s ↦ ?_, ?_⟩
            · simp only [List.mem_cons, hrest_iff]
              constructor
              · rintro (rfl | ⟨h1, h2⟩)
                · exact ⟨le_rfl, hmatch_p⟩
                · exact ⟨by omega, h2⟩
              · rintro ⟨h1, h2⟩
                rcases eq_or_lt_of_le h1 with rfl | hlt
                · exact Or.inl rfl
                · exact Or.inr ⟨by omega, h2⟩
            · rw [List.pairwise_cons]
              refine ⟨fun s hs ↦ ?_, hpw_r⟩
              have h1 := ((hrest_iff s).mp hs).1
              omega
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun s ↦ (hrest_iff s).trans ?_, hpw_r⟩
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
            · rintro ⟨h1, h2⟩
              rcases eq_or_lt_of_le h1 with rfl | hlt
              · exfalso
                apply hcond
                simp only [Bool.and_eq_true, beq_iff_eq]
                have hopt2 := optimisation2_hash_matches_on_occurrence code (α := α) hq hqm hw h2
                have hj_eq : j + 1 - x.size + x.size - 1 = j := by omega
                dsimp only at hopt2
                rw [hj_eq] at hopt2
                have hveq : vEnd = prep.firstChainHash := by
                  have := hres.symm.trans hopt2
                  exact ScanOutcome.completed.inj this
                exact ⟨hveq, h2.2⟩
              · exact ⟨by omega, h2⟩
    · simp only [hj, ↓reduceDIte]
      refine ⟨fun s ↦ ?_, List.Pairwise.nil⟩
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hs hm
      have := hm.1
      omega

/-- **Main Correctness Theorem for Hash Chain (`HC`, Section 3.3, Fig. 2)**:
for any pattern `x`, text `y`, $q$-gram size `1 ≤ q ≤ x.size`, filter size parameter `α`,
and word width `1 ≤ w`, `hcSearch` outputs all exact occurrences `IsMatchAt x y s` in strictly
increasing order. -/
theorem hcSearch_spec {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) :
    (∀ s, s ∈ hcSearch code x y q α w ↔ IsMatchAt x y s) ∧
      (hcSearch code x y q α w).Pairwise (· < ·) := by
  unfold hcSearch
  simp only [hq, hqm, and_self, ↓reduceIte]
  obtain ⟨hmem, hpw⟩ := hcLoop_spec code (y := y) (α := α) hq hqm hw (x.size - 1) le_rfl
  refine ⟨fun s ↦ (hmem s).trans ?_, hpw⟩
  have h0 : x.size - 1 + 1 - x.size = 0 := by omega
  simp [h0]

/-- Soundness and completeness of `hcSearch`: `s ∈ hcSearch code x y q α w ↔ IsMatchAt x y s`. -/
theorem mem_hcSearch_iff {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) (s : ℕ) :
    s ∈ hcSearch code x y q α w ↔ IsMatchAt x y s :=
  (hcSearch_spec code x y hq hqm hw).1 s

/-- `hcSearch` lists match shifts in strictly increasing order. -/
theorem pairwise_lt_hcSearch {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) :
    (hcSearch code x y q α w).Pairwise (· < ·) :=
  (hcSearch_spec code x y hq hqm hw).2

/-- `hcSearch` produces no duplicate match shifts. -/
theorem nodup_hcSearch {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) :
    (hcSearch code x y q α w).Nodup :=
  (pairwise_lt_hcSearch code x y hq hqm hw).imp (fun h ↦ Nat.ne_of_lt h)

/-- `hcSearch` returns the exact same list of match positions as `Cslib`'s canonical KMP matcher
`kmpMatches x y`. -/
theorem hcSearch_eq_kmpMatches {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) :
    hcSearch code x y q α w = kmpMatches x y :=
  (pairwise_lt_hcSearch code x y hq hqm hw).eq_of_mem_iff (pairwise_lt_kmpMatches x y) fun s ↦ by
    rw [mem_hcSearch_iff code x y hq hqm hw, mem_kmpMatches_iff]

/-! ## Sentinel Hash Chain (`SHC`) Termination and Correctness (`main.tex:317-347, 383-388`) -/

/-- **Optimisation 3 Sentinel Fast-Skip Guarantee (`main.tex:383-388`)**:
on `ySent = y ++ x`, starting from any `q - 1 ≤ j < ySent.size`, the unchecked fast skip loop
`shcFastSkip` terminates strictly in-bounds (`j ≤ j1 < ySent.size`) at a nonzero bucket
`F[Hash(ySent, j1)] ≠ 0#w` without skipping any match of `x` in `y`. -/
theorem shcFastSkip_spec {A : Type*} (code : A → ℕ) {x y : Array A}
    {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w)
    (j : ℕ) (hj1 : q - 1 ≤ j) (hj2 : j < (y ++ x).size) :
    let prep := preprocess code x q α w
    let j1 := shcFastSkip code (y ++ x) x.size q prep.shift prep.mask w prep.filter j
    j ≤ j1 ∧ j1 < (y ++ x).size ∧
      prep.filter.getD (hashPseudocode code (y ++ x) j1 q prep.shift prep.mask) 0#w ≠ 0#w ∧
      ∀ s, j + 1 - x.size ≤ s → s + x.size - 1 < j1 → ¬ IsMatchAt x y s := by
  induction hd : (y ++ x).size - j using Nat.strongRecOn generalizing j with
  | ind d ih =>
    intro prep
    rw [shcFastSkip]
    simp only [hq, hqm, and_self, hj2, ↓reduceDIte]
    have hysent : (y ++ x).size = y.size + x.size := Array.size_append
    by_cases hzero :
        prep.filter.getD (hashPseudocode code (y ++ x) j q prep.shift prep.mask) 0#w = 0#w
    · have hlt_sent : j < y.size + q - 1 := by
        by_contra hge
        have hge' : y.size + q - 1 ≤ j := Nat.le_of_not_lt hge
        have hpx1 : q - 1 ≤ j - y.size := by omega
        have hpx2 : j - y.size < x.size := by omega
        have hpos_eq : y.size + (j - y.size) = j := by omega
        have hhash := hashPseudocode_append_right code y x (p := j - y.size) (q := q)
          (s := bitShift α q) (α := α) (by omega) hpx2
        rw [hpos_eq] at hhash
        have hne := preprocess_factor_ne_zero code x (α := α) hq hqm hw hpx1 hpx2
        dsimp only [shift_preprocess, mask_preprocess] at hne
        rw [← hhash] at hne
        exact hne hzero
      have hnext_lt : j + x.size - q + 1 < (y ++ x).size := by omega
      have hbeq : (prep.filter.getD
          (hashPseudocode code (y ++ x) j q prep.shift prep.mask) 0#w == 0#w) = true :=
        beq_iff_eq.mpr hzero
      simp only [hbeq, ↓reduceIte]
      have hrec := ih ((y ++ x).size - (j + x.size - q + 1)) (by omega)
        (j + x.size - q + 1) (by omega) hnext_lt rfl
      dsimp only [prep] at hrec ⊢
      refine ⟨by omega, hrec.2.1, hrec.2.2.1, fun s hs1 hs2 hm ↦ ?_⟩
      by_cases hs_ge : j + x.size - q + 1 + 1 - x.size ≤ s
      · exact hrec.2.2.2 s hs_ge hs2 hm
      · by_cases hjy : j < y.size
        · rw [hashPseudocode_append_left code y x hjy] at hzero
          exact no_match_of_filter_eq_zero code hq hqm hw hj1 hjy hzero
            (by omega) (by omega) hm
        · have := hm.1
          omega
    · have hbeq : (prep.filter.getD
          (hashPseudocode code (y ++ x) j q prep.shift prep.mask) 0#w == 0#w) = false :=
        beq_false_of_ne hzero
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨le_rfl, hj2, hzero, fun s hs1 hs2 ↦ by omega⟩

private theorem extract_append_left {A : Type*} (y x : Array A) {a b : ℕ} (hb : b ≤ y.size) :
    (y ++ x).extract a b = y.extract a b := by
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    simp only [Array.size_extract, Array.size_append] at h1 h2
    rw [Array.getElem_extract, Array.getElem_extract, Array.getElem_append_left (by omega)]

private theorem shcLoop_spec {A : Type*} [DecidableEq A] (code : A → ℕ)
    {x y : Array A} {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w)
    (j : ℕ) (hjlo : x.size - 1 ≤ j) :
    let prep := preprocess code x q α w
    (∀ s, s ∈ shcLoop code x (y ++ x) y.size q w prep j ↔
        j + 1 - x.size ≤ s ∧ IsMatchAt x y s) ∧
      (shcLoop code x (y ++ x) y.size q w prep j).Pairwise (· < ·) := by
  induction hn : y.size - j using Nat.strongRecOn generalizing j with
  | ind d ih =>
    intro prep
    rw [shcLoop]
    simp only [hq, hqm, and_self, ↓reduceDIte]
    by_cases hj : j < y.size
    · simp only [hj, ↓reduceDIte]
      have hsent_lt : j < (y ++ x).size := by simp; omega
      have hskip := shcFastSkip_spec code (x := x) (y := y) (q := q) (α := α) (w := w)
        hq hqm hw j (by omega) hsent_lt
      dsimp only at hskip
      set j1 := shcFastSkip code (y ++ x) x.size q prep.shift prep.mask w prep.filter j
      obtain ⟨hj_le_j1, _, _, hno_before_j1⟩ := hskip
      by_cases hj1 : j1 < y.size
      · simp only [hj1, ↓reduceDIte]
        have hhash_eq : hashPseudocode code (y ++ x) j1 q prep.shift prep.mask =
            hashPseudocode code y j1 q prep.shift prep.mask :=
          hashPseudocode_append_left code y x hj1
        let v := hashPseudocode code (y ++ x) j1 q prep.shift prep.mask
        let z := prep.filter.getD v 0#w
        let i := j1 + 2 * q - x.size
        have hscan_eq : hcScanChain code (y ++ x) q prep.shift prep.mask w prep.filter i j1 v z =
            hcScanChain code y q prep.shift prep.mask w prep.filter i j1
              (hashPseudocode code y j1 q prep.shift prep.mask)
              (prep.filter.getD (hashPseudocode code y j1 q prep.shift prep.mask) 0#w) := by
          simp only [v, z, hhash_eq]
          exact hcScanChain_append_left code y x prep.filter j1 _ _ hj1
        have hscan := hcScanChain_spec code (x := x) (y := y) (q := q) (α := α) (w := w)
          (j₀ := j1) (j := j1) hq hqm hw (by omega) hj1 (by omega) le_rfl
        dsimp only at hscan
        rw [← hscan_eq] at hscan
        cases hres : hcScanChain code (y ++ x) q prep.shift prep.mask w prep.filter i j1 v z with
        | broken jBroken =>
          rw [hres] at hscan
          have hprog : j < jBroken + x.size - q + 1 := by omega
          simp only [hprog, ↓reduceDIte]
          obtain ⟨hmem_r, hpw_r⟩ := ih (y.size - (jBroken + x.size - q + 1)) (by omega)
            (jBroken + x.size - q + 1) (by omega) rfl
          refine ⟨fun s ↦ (hmem_r s).trans ?_, hpw_r⟩
          constructor
          · rintro ⟨hs, hm⟩; exact ⟨by omega, hm⟩
          · rintro ⟨hs, hm⟩
            refine ⟨?_, hm⟩
            by_contra hlt
            by_cases hs_lt : s + x.size - 1 < j1
            · exact hno_before_j1 s hs hs_lt hm
            · exact hscan.2.2 s (by omega) (by omega) hm
        | completed vEnd =>
          rw [hres] at hscan
          have hprog : j < i - q + x.size - q + 1 := by omega
          have hp_eq : i - q + 1 - q = j1 + 1 - x.size := by omega
          have hjnext_eq : i - q + x.size - q + 1 = j1 + 1 := by omega
          dsimp only [i] at hprog hp_eq hjnext_eq
          simp only [hprog, ↓reduceDIte]
          obtain ⟨hmem_r, hpw_r⟩ := ih (y.size - (j1 + 2 * q - x.size - q + x.size - q + 1))
            (by omega) (j1 + 2 * q - x.size - q + x.size - q + 1) (by omega) rfl
          have hrest_iff : ∀ s, s ∈ shcLoop code x (y ++ x) y.size q w prep
              (j1 + 2 * q - x.size - q + x.size - q + 1) ↔
                j1 + 1 - x.size + 1 ≤ s ∧ IsMatchAt x y s := by
            intro s
            rw [hmem_r s, hjnext_eq]
            constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩)
          have hext_eq : (y ++ x).extract (j1 + 2 * q - x.size - q + 1 - q)
              (j1 + 2 * q - x.size - q + 1 - q + x.size) =
              y.extract (j1 + 1 - x.size) (j1 + 1 - x.size + x.size) := by
            rw [hp_eq, extract_append_left y x (by omega)]
          rw [hext_eq]
          by_cases hcond : (vEnd == prep.firstChainHash &&
              y.extract (j1 + 1 - x.size) (j1 + 1 - x.size + x.size) == x) = true
          · simp only [hcond, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            have hmatch_p : IsMatchAt x y (j1 + 1 - x.size) := ⟨by omega, hcond.2⟩
            refine ⟨fun s ↦ ?_, ?_⟩
            · simp only [List.mem_cons, hrest_iff, hp_eq]
              constructor
              · rintro (rfl | ⟨h1, h2⟩)
                · exact ⟨by omega, hmatch_p⟩
                · exact ⟨by omega, h2⟩
              · rintro ⟨h1, h2⟩
                by_cases hlt_j1 : s + x.size - 1 < j1
                · exact absurd h2 (hno_before_j1 s h1 hlt_j1)
                · rcases eq_or_lt_of_le (show j1 + 1 - x.size ≤ s by omega) with rfl | hgt
                  · exact Or.inl rfl
                  · exact Or.inr ⟨by omega, h2⟩
            · rw [List.pairwise_cons]
              refine ⟨fun s hs ↦ ?_, hpw_r⟩
              have h1 := ((hrest_iff s).mp hs).1
              omega
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun s ↦ (hrest_iff s).trans ?_, hpw_r⟩
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
            · rintro ⟨h1, h2⟩
              by_cases hlt_j1 : s + x.size - 1 < j1
              · exact absurd h2 (hno_before_j1 s h1 hlt_j1)
              · rcases eq_or_lt_of_le (show j1 + 1 - x.size ≤ s by omega) with rfl | hgt
                · exfalso
                  apply hcond
                  simp only [Bool.and_eq_true, beq_iff_eq]
                  have hopt2 := optimisation2_hash_matches_on_occurrence code (α := α) hq hqm hw h2
                  have hj_eq : j1 + 1 - x.size + x.size - 1 = j1 := by omega
                  dsimp only at hopt2
                  rw [hj_eq] at hopt2
                  have hres_y := hscan_eq.symm.trans hres
                  have hveq : vEnd = prep.firstChainHash :=
                    ScanOutcome.completed.inj (hres_y.symm.trans hopt2)
                  exact ⟨hveq, h2.2⟩
                · exact ⟨by omega, h2⟩
      · simp only [hj1, ↓reduceDIte]
        refine ⟨fun s ↦ ?_, List.Pairwise.nil⟩
        simp only [List.not_mem_nil, false_iff, not_and]
        intro hs hm
        have := hm.1
        exact hno_before_j1 s hs (by omega) hm
    · simp only [hj, ↓reduceDIte]
      refine ⟨fun s ↦ ?_, List.Pairwise.nil⟩
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hs hm
      have := hm.1
      omega

/-- **Main Correctness Theorem for Sentinel Hash Chain (`SHC`, Section 3.3–3.4, Fig. 2)**:
for any pattern `x`, text `y`, $q$-gram size `1 ≤ q ≤ x.size`, filter size parameter `α`,
and word width `1 ≤ w`, `shcSearch` outputs all exact occurrences `IsMatchAt x y s` in strictly
increasing order. -/
theorem shcSearch_spec {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) :
    (∀ s, s ∈ shcSearch code x y q α w ↔ IsMatchAt x y s) ∧
      (shcSearch code x y q α w).Pairwise (· < ·) := by
  unfold shcSearch
  simp only [hq, hqm, and_self, ↓reduceIte]
  obtain ⟨hmem, hpw⟩ := shcLoop_spec code (y := y) (α := α) hq hqm hw (x.size - 1) le_rfl
  refine ⟨fun s ↦ (hmem s).trans ?_, hpw⟩
  have h0 : x.size - 1 + 1 - x.size = 0 := by omega
  simp [h0]

/-- Soundness and completeness of `shcSearch`: `s ∈ shcSearch code x y q α w ↔ IsMatchAt x y s`. -/
theorem mem_shcSearch_iff {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) (s : ℕ) :
    s ∈ shcSearch code x y q α w ↔ IsMatchAt x y s :=
  (shcSearch_spec code x y hq hqm hw).1 s

/-- `shcSearch` lists match shifts in strictly increasing order. -/
theorem pairwise_lt_shcSearch {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) :
    (shcSearch code x y q α w).Pairwise (· < ·) :=
  (shcSearch_spec code x y hq hqm hw).2

/-- `shcSearch` produces no duplicate match shifts. -/
theorem nodup_shcSearch {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) :
    (shcSearch code x y q α w).Nodup :=
  (pairwise_lt_shcSearch code x y hq hqm hw).imp (fun h ↦ Nat.ne_of_lt h)

/-- `shcSearch` and `hcSearch` produce identical output lists. -/
theorem shcSearch_eq_hcSearch {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) :
    shcSearch code x y q α w = hcSearch code x y q α w :=
  (pairwise_lt_shcSearch code x y hq hqm hw).eq_of_mem_iff
    (pairwise_lt_hcSearch code x y hq hqm hw) fun s ↦ by
      rw [mem_shcSearch_iff code x y hq hqm hw, mem_hcSearch_iff code x y hq hqm hw]

/-- `shcSearch` returns the exact same list of match positions as `Cslib`'s canonical KMP matcher
`kmpMatches x y`. -/
theorem shcSearch_eq_kmpMatches {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) :
    shcSearch code x y q α w = kmpMatches x y := by
  rw [shcSearch_eq_hcSearch code x y hq hqm hw]
  exact hcSearch_eq_kmpMatches code x y hq hqm hw

/-! ## Case-1 Formalization Note Counterexamples (Fig. 2 `j - q` vs `j - q + 1`) -/

/-- Algebraic discrepancy in Fig. 2 `HC` lines 15–17 (`main.tex:306-308`) and `SHC` lines 19–21
(`main.tex:343-345`): for any window starting at `p` (ending at `j₀ = p + m - 1`), setting
`i = j₀ - m + 2q = p + 2q - 1` and `jReset = i - q = p + q - 1` makes
`jReset + m - q + 1 = j₀ + 1` (advancing the window by 1 as stated on `main.tex:272`), whereas
the literal `jReset - q` evaluates to `p - 1` (and `-1` when `p = 0`) rather than
`p = jReset - q + 1`. -/
theorem fig2_literal_index_eq_sub_one (p m q : ℕ) :
    let j₀ : ℤ := (p : ℤ) + (m : ℤ) - 1
    let i : ℤ := j₀ - (m : ℤ) + 2 * (q : ℤ)
    let jReset : ℤ := i - (q : ℤ)
    jReset + (m : ℤ) - (q : ℤ) + 1 = j₀ + 1 ∧
      jReset - (q : ℤ) = (p : ℤ) - 1 ∧
      jReset - (q : ℤ) + 1 = (p : ℤ) := by
  dsimp only
  omega

private theorem preprocess_ex_1_2 :
    preprocess id (#[1, 2] : Array ℕ) 1 3 8 =
      ⟨#[0#8, 1#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8], 3, 7, 1⟩ := by
  have hshift : bitShift 3 1 = 3 := by decide
  have hmask : filterMask 3 = 7 := by decide
  have hmin1 : min ((#[1, 2] : Array ℕ).size + 1 - 1) 1 = 1 := by decide
  have hmin2 : min (2 * 1 - 1) (#[1, 2] : Array ℕ).size - (1 - 1) = 1 := by decide
  rw [preprocess_eq_mk]
  dsimp only
  rw [hshift, hmask, hmin1, hmin2, preprocessChainsAux_succ]
  dsimp only
  rw [linkChainAux_step id #[1, 2] (by omega) (by decide),
    linkChainAux_base id #[1, 2] (by omega) (by decide),
    preprocessChainsAux_zero,
    markFirstQGramsAux_succ, markFirstQGramsAux_zero]
  congr 1

/-- Concrete Case-1 counterexample for literal Fig. 2 `HC` lines 16–17 (`main.tex:307-308`):
on pattern `x = #[1, 2]` and text `y = #[3, 1, 2]` with `q = 1, α = 3, w = 8`, `x` occurs at
index `1`, the repaired `hcSearch` outputs `[1]`, whereas the literal `j - q` indexing in
`hcSearchLiteral` checks `y[0..1] = #[3, 1] ≠ #[1, 2]` and returns `[]`. -/
theorem fig2_literal_hc_misses_match :
    let x : Array ℕ := #[1, 2]
    let y : Array ℕ := #[3, 1, 2]
    IsMatchAt x y 1 ∧
      hcSearch id x y 1 3 8 = [1] ∧
      hcSearchLiteral id x y 1 3 8 = [] := by
  intro x y
  have hmatch : IsMatchAt x y 1 := ⟨by decide, by decide⟩
  have hrep : hcSearch id x y 1 3 8 = [1] := by
    rw [hcSearch_eq_kmpMatches id x y (by omega) (by decide) (by omega)]
    have hspec := fun s ↦ mem_kmpMatches_iff x y s
    have hpw := pairwise_lt_kmpMatches x y
    exact hpw.eq_of_mem_iff (List.pairwise_singleton _ _) fun s ↦ by
      rw [hspec s, List.mem_singleton]
      constructor
      · intro hm
        have hsle : s ≤ 1 := by have := hm.1; simp [x, y] at this; omega
        interval_cases s
        · exfalso
          have h0 := congrArg (fun a : Array ℕ ↦ a[0]?) hm.2
          simp [x, y] at h0
        · rfl
      · rintro rfl; exact hmatch
  refine ⟨hmatch, hrep, ?_⟩
  have hprep : preprocess id x 1 3 8 = ⟨#[0#8, 1#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8], 3, 7, 1⟩ :=
    preprocess_ex_1_2
  unfold hcSearchLiteral
  simp only [show 1 ≤ 1 ∧ 1 ≤ x.size by decide, hprep]
  rw [hcLoopLiteral]
  simp only [show 1 ≤ 1 ∧ 1 ≤ x.size by decide, show x.size - 1 < y.size by decide, ↓reduceDIte]
  have hv1 : hashPseudocode id y (x.size - 1) 1 3 7 = 1 := by decide
  have hz1 : (#[0#8, 1#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8]).getD 1 0#8 = 1#8 := by decide
  rw [hv1, hz1]
  simp only [show (1#8 == 0#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have hi1 : x.size - 1 + 2 * 1 - x.size = 1 := by decide
  have hj1 : x.size - 1 = 1 := by decide
  rw [hi1, hj1]
  rw [hcScanChain_step_break id y (by omega) (by omega) (by omega) (by decide)]
  simp only [show 1 < 1 - 1 + x.size - 1 + 1 by decide, ↓reduceDIte]
  rw [show 1 - 1 + x.size - 1 + 1 = 2 by decide]
  rw [hcLoopLiteral]
  simp only [show 1 ≤ 1 ∧ 1 ≤ x.size by decide, show 2 < y.size by decide, ↓reduceDIte]
  have hv2 : hashPseudocode id y 2 1 3 7 = 2 := by decide
  have hz2 : (#[0#8, 1#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8]).getD 2 0#8 = 2#8 := by decide
  rw [hv2, hz2]
  simp only [show (2#8 == 0#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have hi2 : 2 + 2 * 1 - x.size = 2 := by decide
  rw [hi2]
  rw [hcScanChain_step_cont id y (by omega) (by omega) (by omega) (by decide)]
  rw [hcScanChain_base id y (by omega) (by omega)]
  dsimp only
  have hnext3 : 2 - 1 + x.size - 1 + 1 = 3 := by decide
  simp only [hnext3]
  rw [hcLoopLiteral]
  simp only [show 1 ≤ 1 ∧ 1 ≤ x.size by decide, show ¬ (3 < y.size) by decide, ↓reduceDIte]
  decide

/-- Concrete Case-1 counterexample for literal Fig. 2 `SHC` lines 20–21 (`main.tex:344-345`):
on the same `x = #[1, 2]` and `y = #[3, 1, 2]` with `q = 1, α = 3, w = 8`, repaired `shcSearch`
outputs `[1]` while literal `shcSearchLiteral` outputs `[]`. -/
theorem fig2_literal_shc_misses_match :
    let x : Array ℕ := #[1, 2]
    let y : Array ℕ := #[3, 1, 2]
    IsMatchAt x y 1 ∧
      shcSearch id x y 1 3 8 = [1] ∧
      shcSearchLiteral id x y 1 3 8 = [] := by
  intro x y
  have hmatch : IsMatchAt x y 1 := ⟨by decide, by decide⟩
  have hrep : shcSearch id x y 1 3 8 = [1] := by
    rw [shcSearch_eq_hcSearch id x y (by omega) (by decide) (by omega)]
    exact fig2_literal_hc_misses_match.2.1
  refine ⟨hmatch, hrep, ?_⟩
  have hprep : preprocess id x 1 3 8 = ⟨#[0#8, 1#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8], 3, 7, 1⟩ :=
    preprocess_ex_1_2
  have hysent : y ++ x = #[3, 1, 2, 1, 2] := by decide
  unfold shcSearchLiteral
  simp only [show 1 ≤ 1 ∧ 1 ≤ x.size by decide, hprep, hysent]
  have hskip1 : shcFastSkip id #[3, 1, 2, 1, 2] x.size 1 3 7 8
      #[0#8, 1#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8] (x.size - 1) = 1 := by
    rw [shcFastSkip]
    decide
  have hskip2 : shcFastSkip id #[3, 1, 2, 1, 2] x.size 1 3 7 8
      #[0#8, 1#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8] 2 = 2 := by
    rw [shcFastSkip]
    decide
  rw [shcLoopLiteral]
  simp only [show 1 ≤ 1 ∧ 1 ≤ x.size by decide, show x.size - 1 < y.size by decide,
    ↓reduceDIte, hskip1, show 1 < y.size by decide]
  have hv1 : hashPseudocode id #[3, 1, 2, 1, 2] 1 1 3 7 = 1 := by decide
  have hz1 : (#[0#8, 1#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8]).getD 1 0#8 = 1#8 := by decide
  rw [hv1, hz1, show 1 + 2 * 1 - x.size = 1 by decide]
  rw [hcScanChain_step_break id #[3, 1, 2, 1, 2] (by omega) (by omega) (by omega) (by decide)]
  simp only [show x.size - 1 < 1 - 1 + x.size - 1 + 1 by decide, ↓reduceDIte]
  rw [show 1 - 1 + x.size - 1 + 1 = 2 by decide]
  rw [shcLoopLiteral]
  simp only [show 1 ≤ 1 ∧ 1 ≤ x.size by decide, show 2 < y.size by decide, ↓reduceDIte, hskip2]
  have hv2 : hashPseudocode id #[3, 1, 2, 1, 2] 2 1 3 7 = 2 := by decide
  have hz2 : (#[0#8, 1#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8]).getD 2 0#8 = 2#8 := by decide
  rw [hv2, hz2, show 2 + 2 * 1 - x.size = 2 by decide]
  rw [hcScanChain_step_cont id #[3, 1, 2, 1, 2] (by omega) (by omega) (by omega) (by decide)]
  rw [hcScanChain_base id #[3, 1, 2, 1, 2] (by omega) (by omega)]
  dsimp only
  have hnext3 : 2 - 1 + x.size - 1 + 1 = 3 := by decide
  simp only [hnext3]
  rw [shcLoopLiteral]
  simp only [show 1 ≤ 1 ∧ 1 ≤ x.size by decide, show ¬ (3 < y.size) by decide, ↓reduceDIte]
  decide

/-- Non-degenerate intended-domain witness over a 4-letter DNA alphabet `Fin 4`
(with `q = 3, α = 6, w = 32`), verifying both `hcSearch` and `shcSearch` find exact overlapping
occurrences of a pattern in a DNA text. -/
theorem hc_shc_dna_nonvacuity_witness :
    let x : Array (Fin 4) := #[0, 1, 2, 0, 1]
    let y : Array (Fin 4) := #[3, 0, 1, 2, 0, 1, 2, 0, 1, 3]
    hcSearch Fin.val x y 3 6 32 = [1, 4] ∧
      shcSearch Fin.val x y 3 6 32 = [1, 4] := by
  intro x y
  have hhc : hcSearch Fin.val x y 3 6 32 = [1, 4] := by
    rw [hcSearch_eq_kmpMatches Fin.val x y (by omega) (by decide) (by omega)]
    have hpw := pairwise_lt_kmpMatches x y
    have hpw_rhs : ([1, 4] : List ℕ).Pairwise (· < ·) := by decide
    refine hpw.eq_of_mem_iff hpw_rhs fun s ↦ ?_
    rw [mem_kmpMatches_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hm
      have hsle : s ≤ 5 := by have := hm.1; simp [x, y] at this; omega
      interval_cases s
      · exfalso; have h := congrArg (fun a : Array (Fin 4) ↦ a[0]?) hm.2; simp [x, y] at h
      · exact Or.inl rfl
      · exfalso; have h := congrArg (fun a : Array (Fin 4) ↦ a[0]?) hm.2; simp [x, y] at h
      · exfalso; have h := congrArg (fun a : Array (Fin 4) ↦ a[0]?) hm.2; simp [x, y] at h
      · exact Or.inr rfl
      · exfalso; have h := congrArg (fun a : Array (Fin 4) ↦ a[0]?) hm.2; simp [x, y] at h
    · rintro (rfl | rfl)
      · exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩
  exact ⟨hhc, by rw [shcSearch_eq_hcSearch Fin.val x y (by omega) (by decide) (by omega), hhc]⟩

end Papers.arxiv_2310_15711
