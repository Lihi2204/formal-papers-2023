module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Cantone, Simone Faro, Arianna
   Pavone, Caterina Viola, "Quantum Circuits for Fixed Substring Matching Problems",
   arXiv:2308.11758, https://arxiv.org/abs/2308.11758. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Foundations and Algorithm for Fixed Substring Matching

This module formalizes the combinatorial definitions, lemmas, algorithmic recurrence, sentinel
padding reduction, effective-alphabet compression, and worked examples of Sections 1–3 of
Cantone, Faro, Pavone, and Viola, *Quantum Circuits for Fixed Substring Matching Problems*
(`arXiv:2308.11758`).

## Main definitions

* `Papers.arxiv_2308_11758.SubstrMatch`, `FPM`, `FFM`, `SFSC`: the Fixed Prefix Matching,
  Fixed Factor Matching, and Shared Fixed Substring Checking problems (§1).
* `Papers.arxiv_2308_11758.cyclicShift`: cyclic rightward rotation `x^s` (§2, §4.1).
* `Papers.arxiv_2308_11758.matchVec`: matching substring bit-vectors `λ^i` (§3.1).
* `Papers.arxiv_2308_11758.partialBitSum`, `activeBitPositions`, `powerDecomp`: reverse binary
  representation `d̄[0:i-1]` and power-based string decomposition (§3.1, Eq. (2)).
* `Papers.arxiv_2308_11758.initFPM`, `initFFM`, `initSFSC`, `fsmStep`, `fsmIter`, `fsmAlg`:
  the FSM algorithm and its `D^i` vectors (§3.2, Eqs. (4)–(5), Observation 2, Fig. 3).
* `Papers.arxiv_2308_11758.padSentinelX`, `padSentinelY`, `CircSubstrMatch`: power-of-two
  sentinel padding and circular-substring equivalence (§3).
* `Papers.arxiv_2308_11758.compressX`, `compressY`: effective-alphabet compression to at most
  `2 * n` symbols (Observations 1 & 3).

## Main results

* `Papers.arxiv_2308_11758.matchVec_zero`, `matchVec_succ`: recursive formula Eq. (1)
  (`eq:varphi`).
* `Papers.arxiv_2308_11758.powerDecomp_flatten`: power-based decomposition Eq. (2)
  (`EQ:lemma3`).
* `Papers.arxiv_2308_11758.lemma_bms`: Lemma 1 (`lem:bms`, Eq. (3) `eq:thm`).
* `Papers.arxiv_2308_11758.fsmStep_eq_zeroFillShift`: circular rotation `ROT_{2^i}` on size
  `n + 1` agrees identically with zero-fill right shift `>> 2^i` on `D^{i-1} ∧ λ^i`.
* `Papers.arxiv_2308_11758.fsmIter_spec`, `fsmAlg_fpm`, `fsmAlg_ffm`, `fsmAlg_sfsc`:
  correctness of `D^i` (Eq. (4)) and Algorithm FSM for FPM, FFM, and SFSC (Observation 2).
* `Papers.arxiv_2308_11758.circSubstrMatch_iff_of_sentinel`: sentinel circular equivalence (§3).
* `Papers.arxiv_2308_11758.alphabet_compression_bits_lower_bound`: pigeonhole note for
  Observation 3 showing `2 * n` distinct symbols cannot be injected into `Nat.log 2 n` bits.
-/

public section

namespace Papers.arxiv_2308_11758

universe u

section StringProblems

variable {α : Type u} {n : ℕ}

/-- Two strings `x` and `y` of length `n` have a common substring of length `d` starting at
position `j`: `j + d ≤ n` and `x[j + t] = y[j + t]` for all `t < d`. -/
@[expose] def SubstrMatch (x y : Fin n → α) (j d : ℕ) : Prop :=
  ∃ h : j + d ≤ n, ∀ (t : ℕ) (ht : t < d), x ⟨j + t, by omega⟩ = y ⟨j + t, by omega⟩

/-- Fixed Prefix Matching (FPM, §1): `x[0 .. d - 1] = y[0 .. d - 1]`. -/
@[expose] def FPM (x y : Fin n → α) (d : ℕ) : Prop :=
  SubstrMatch x y 0 d

/-- Fixed Factor Matching (FFM, §1): `x[j .. j + d - 1] = y[j .. j + d - 1]`. -/
@[expose] def FFM (x y : Fin n → α) (j d : ℕ) : Prop :=
  SubstrMatch x y j d

/-- Shared Fixed Substring Checking (SFSC, §1): there exists `j` such that
`x[j .. j + d - 1] = y[j .. j + d - 1]`. -/
@[expose] def SFSC (x y : Fin n → α) (d : ℕ) : Prop :=
  ∃ j, SubstrMatch x y j d

/-- FPM is the `j = 0` specialization of FFM (§1). -/
theorem fpm_iff_ffm_zero (x y : Fin n → α) (d : ℕ) :
    FPM x y d ↔ FFM x y 0 d :=
  Iff.rfl

/-- Empty substrings (`d = 0`) match at every valid index `j ≤ n`. -/
theorem substrMatch_zero_iff (x y : Fin n → α) (j : ℕ) :
    SubstrMatch x y j 0 ↔ j ≤ n := by
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro hj; exact ⟨by omega, fun t ht => absurd ht (Nat.not_lt_zero t)⟩

/-- A length-`(a + b)` match decomposes into a length-`a` match at `j` and a length-`b` match at
`j + a`. -/
theorem substrMatch_add_iff (x y : Fin n → α) (j a b : ℕ) :
    SubstrMatch x y j (a + b) ↔ SubstrMatch x y j a ∧ SubstrMatch x y (j + a) b := by
  constructor
  · rintro ⟨hbd, hm⟩
    refine ⟨⟨by omega, fun t ht => hm t (by omega)⟩, ⟨by omega, fun t ht => ?_⟩⟩
    have h := hm (a + t) (by omega)
    simpa [Nat.add_assoc] using h
  · rintro ⟨⟨ha, hma⟩, ⟨hb, hmb⟩⟩
    refine ⟨by omega, fun t ht => ?_⟩
    by_cases hta : t < a
    · exact hma t hta
    · have h := hmb (t - a) (by omega)
      have heq : j + a + (t - a) = j + t := by omega
      simpa [heq] using h

/-- Cyclic rightward rotation of a string `x` of length `m` by `s` positions (§2, §4.1):
element at position `i` moves to position `(i + s) % m`. -/
def cyclicShift {m : ℕ} (x : Fin m → α) (s : ℕ) : Fin m → α :=
  fun r => x ⟨(r.1 + m - s % m) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt r.2)⟩

/-- Coordinate evaluation of `cyclicShift`. -/
theorem cyclicShift_apply {m : ℕ} (x : Fin m → α) (s : ℕ) (r : Fin m) :
    cyclicShift x s r = x ⟨(r.1 + m - s % m) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt r.2)⟩ := by
  rfl

/-- Cyclic rightward rotation by `s` moves position `i` to `(i + s) % m`. -/
theorem cyclicShift_apply_add_mod {m : ℕ} (x : Fin m → α) (s : ℕ) (i : Fin m) :
    cyclicShift x s ⟨(i.1 + s) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ = x i := by
  unfold cyclicShift
  apply congrArg x
  apply Fin.ext
  dsimp only
  have hm : 0 < m := Nat.zero_lt_of_lt i.2
  have hmodlt : s % m < m := Nat.mod_lt s hm
  have h1 : (i.1 + s) % m + m - s % m = (i.1 + s) % m + (m - s % m) := by omega
  rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : i.1 + s + (m - s % m) = i.1 + (s - s % m) + m := by
    have := Nat.mod_le s m; omega
  rw [h2, Nat.add_mod_right]
  have hdiv : s - s % m = m * (s / m) := by
    have := Nat.div_add_mod s m; omega
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]

/-- Explicit piecewise formula for `cyclicShift` when `s < m`, matching
`x[m - s .. m - 1] · x[0 .. m - s - 1]` (§2). -/
theorem cyclicShift_apply_of_lt {m : ℕ} (x : Fin m → α) {s : ℕ} (hs : s < m) (r : Fin m) :
    cyclicShift x s r =
      if h : r.1 < s then x ⟨m - s + r.1, by omega⟩ else x ⟨r.1 - s, by omega⟩ := by
  unfold cyclicShift
  split_ifs with h
  · apply congrArg x; apply Fin.ext; dsimp only
    rw [Nat.mod_eq_of_lt hs]
    have h1 : r.1 + m - s = m - s + r.1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  · apply congrArg x; apply Fin.ext; dsimp only
    rw [Nat.mod_eq_of_lt hs]
    have h1 : r.1 + m - s = (r.1 - s) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Circular substring matching of length `d` starting at position `j` (`0 ≤ j < n`, §3). -/
def CircSubstrMatch (x y : Fin n → α) (j d : ℕ) : Prop :=
  ∃ hn : 0 < n, j < n ∧
    ∀ t < d,
      x ⟨(j + t) % n, Nat.mod_lt _ hn⟩ = y ⟨(j + t) % n, Nat.mod_lt _ hn⟩

/-- Under the standing sentinel assumption `x[n - 1] ≠ y[n - 1]` (§3), circular matching of
length `d ≥ 1` is equivalent to non-circular matching, and every match satisfies `j < n - d`. -/
theorem circSubstrMatch_iff_of_sentinel {x y : Fin n → α} (hn : 0 < n)
    (hsent : x ⟨n - 1, by omega⟩ ≠ y ⟨n - 1, by omega⟩) {j d : ℕ} (hd : 0 < d) :
    CircSubstrMatch x y j d ↔ SubstrMatch x y j d := by
  constructor
  · rintro ⟨_, hj, hm⟩
    have hlt : j + d < n := by
      by_contra hge
      have ht : n - 1 - j < d := by omega
      have hidx : (j + (n - 1 - j)) % n = n - 1 := by
        rw [show j + (n - 1 - j) = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have h := hm (n - 1 - j) ht
      simp only [hidx] at h
      exact hsent h
    refine ⟨by omega, fun t ht => ?_⟩
    have h := hm t ht
    have hmod : (j + t) % n = j + t := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using h
  · rintro ⟨hbd, hm⟩
    refine ⟨hn, by omega, fun t ht => ?_⟩
    have hmod : (j + t) % n = j + t := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using hm t ht

/-- Under the sentinel assumption `x[n - 1] ≠ y[n - 1]`, any match of length `d ≥ 1` starts at
`j < n - d` (reconciling `0 ≤ j < n - d` in §1 and Lemma 1 with `0 ≤ j ≤ n - d` in §3). -/
theorem substrMatch_lt_sub_of_sentinel {x y : Fin n → α} (hn : 0 < n)
    (hsent : x ⟨n - 1, by omega⟩ ≠ y ⟨n - 1, by omega⟩) {j d : ℕ} (hd : 0 < d)
    (h : SubstrMatch x y j d) : j < n - d := by
  obtain ⟨hbd, hm⟩ := h
  by_contra hge
  have heq : j + d = n := by omega
  have hlast := hm (d - 1) (by omega)
  have hidx : j + (d - 1) = n - 1 := by omega
  simp only [hidx] at hlast
  exact hsent hlast

/-- Smallest power of two strictly greater than `n` (§3 padding length `N = 2^p > n`). -/
def paddedLength (n : ℕ) : ℕ :=
  2 ^ (Nat.log 2 n + 1)

/-- `n < paddedLength n`. -/
theorem lt_paddedLength (n : ℕ) : n < paddedLength n := by
  unfold paddedLength
  exact Nat.lt_pow_succ_log_self (by decide) n

/-- `paddedLength n ≤ 2 * n` for positive `n` (§3). -/
theorem paddedLength_le_two_mul {n : ℕ} (hn : 0 < n) : paddedLength n ≤ 2 * n := by
  unfold paddedLength
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

/-- Padding `x` of length `n` to length `paddedLength n` by appending the sentinel `Sum.inr false`
(`$`, §3). -/
def padSentinelX (x : Fin n → α) : Fin (paddedLength n) → α ⊕ Bool :=
  fun i => if h : i.1 < n then Sum.inl (x ⟨i.1, h⟩) else Sum.inr false

/-- Padding `y` of length `n` to length `paddedLength n` by appending the distinct sentinel
`Sum.inr true` (`%`, §3). -/
def padSentinelY (y : Fin n → α) : Fin (paddedLength n) → α ⊕ Bool :=
  fun i => if h : i.1 < n then Sum.inl (y ⟨i.1, h⟩) else Sum.inr true

/-- The padded strings differ at their final position `paddedLength n - 1`. -/
theorem padSentinel_last_ne (x y : Fin n → α) :
    padSentinelX x ⟨paddedLength n - 1, by have := lt_paddedLength n; omega⟩ ≠
      padSentinelY y ⟨paddedLength n - 1, by have := lt_paddedLength n; omega⟩ := by
  have hlt := lt_paddedLength n
  have hge : ¬ (paddedLength n - 1 < n) := by omega
  simp [padSentinelX, padSentinelY, hge]

/-- Sentinel padding preserves `SubstrMatch` for every `d ≥ 1`. -/
theorem substrMatch_padSentinel_iff (x y : Fin n → α) {j d : ℕ} (hd : 0 < d) :
    SubstrMatch (padSentinelX x) (padSentinelY y) j d ↔ SubstrMatch x y j d := by
  have hlt := lt_paddedLength n
  constructor
  · rintro ⟨hbd, hm⟩
    have hjdn : j + d ≤ n := by
      by_contra hgt
      have hlast := hm (d - 1) (by omega)
      have hge : ¬ (j + (d - 1) < n) := by omega
      simp [padSentinelX, padSentinelY, hge] at hlast
    refine ⟨hjdn, fun t ht => ?_⟩
    have h := hm t ht
    have htn : j + t < n := by omega
    simp only [padSentinelX, padSentinelY, htn, ↓reduceDIte, Sum.inl.injEq] at h
    exact h
  · rintro ⟨hbd, hm⟩
    refine ⟨by omega, fun t ht => ?_⟩
    have htn : j + t < n := by omega
    simp only [padSentinelX, padSentinelY, htn, ↓reduceDIte, Sum.inl.injEq]
    exact hm t ht

/-- Sentinel padding preserves FPM, FFM, and SFSC for every `d ≥ 1`. -/
theorem fsm_padSentinel_iff (x y : Fin n → α) {d : ℕ} (hd : 0 < d) :
    (FPM (padSentinelX x) (padSentinelY y) d ↔ FPM x y d) ∧
    (∀ j, FFM (padSentinelX x) (padSentinelY y) j d ↔ FFM x y j d) ∧
    (SFSC (padSentinelX x) (padSentinelY y) d ↔ SFSC x y d) :=
  ⟨substrMatch_padSentinel_iff x y hd,
    fun _ => substrMatch_padSentinel_iff x y hd,
    exists_congr fun _ => substrMatch_padSentinel_iff x y hd⟩

end StringProblems

section BitDecomposition

/-- Partial sum `d̄[0 : m - 1] = ∑_{k < m} d̄[k] · 2^k = d % 2^m` (§3.1).
With `m = 0` this equals `0`, matching the paper's convention `d̄[0 : -1] = 0`. -/
def partialBitSum (d m : ℕ) : ℕ :=
  d % 2 ^ m

@[simp] theorem partialBitSum_zero (d : ℕ) : partialBitSum d 0 = 0 :=
  Nat.mod_one d

/-- Recurrence for `partialBitSum`: adding bit `m` adds `2^m` iff `d.testBit m = true`. -/
theorem partialBitSum_succ (d m : ℕ) :
    partialBitSum d (m + 1) = partialBitSum d m + if d.testBit m then 2 ^ m else 0 := by
  unfold partialBitSum
  have hmod : d % (2 ^ m * 2) = d % 2 ^ m + 2 ^ m * (d / 2 ^ m % 2) := by
    have h1 := Nat.div_add_mod d (2 ^ m)
    have h2 := Nat.div_add_mod (d / 2 ^ m) 2
    have h3 : d = (2 ^ m * 2) * (d / 2 ^ m / 2) + (d % 2 ^ m + 2 ^ m * (d / 2 ^ m % 2)) := by
      have hmul : 2 ^ m * (2 * (d / 2 ^ m / 2) + d / 2 ^ m % 2) =
          (2 ^ m * 2) * (d / 2 ^ m / 2) + 2 ^ m * (d / 2 ^ m % 2) := by
        rw [Nat.mul_add, Nat.mul_assoc]
      have h1' : 2 ^ m * (2 * (d / 2 ^ m / 2) + d / 2 ^ m % 2) + d % 2 ^ m = d := by
        rw [h2]; exact h1
      linarith
    have hlt : d % 2 ^ m + 2 ^ m * (d / 2 ^ m % 2) < 2 ^ m * 2 := by
      have ha : d % 2 ^ m < 2 ^ m := Nat.mod_lt d (Nat.two_pow_pos m)
      rcases Nat.mod_two_eq_zero_or_one (d / 2 ^ m) with h0 | h1'
      · rw [h0, Nat.mul_zero, Nat.add_zero]; omega
      · rw [h1', Nat.mul_one]; omega
    conv_lhs => rw [h3]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [Nat.pow_succ, hmod, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (d / 2 ^ m) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- `partialBitSum d m` equals the explicit binary partial sum `∑_{k < m} d̄[k] · 2^k` (§3.1). -/
theorem partialBitSum_eq_sum (d m : ℕ) :
    partialBitSum d m = ∑ k ∈ Finset.range m, if d.testBit k then 2 ^ k else 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [partialBitSum_succ, Finset.sum_range_succ, ih]

/-- Once `d < 2^B`, the partial sum equals `d`. -/
theorem partialBitSum_eq_self {d B : ℕ} (h : d < 2 ^ B) : partialBitSum d B = d :=
  Nat.mod_eq_of_lt h

/-- `partialBitSum d m ≤ d`. -/
theorem partialBitSum_le (d m : ℕ) : partialBitSum d m ≤ d :=
  Nat.mod_le d (2 ^ m)

/-- The increasing sequence `S` of bit positions `i` where `d̄[i] = 1` (§3.1). -/
def activeBitPositions (d : ℕ) : List ℕ :=
  (List.range (Nat.log 2 d + 1)).filter fun i => d.testBit i

/-- Membership characterization for `activeBitPositions`. -/
theorem mem_activeBitPositions_iff {d i : ℕ} :
    i ∈ activeBitPositions d ↔ d.testBit i = true := by
  unfold activeBitPositions
  rw [List.mem_filter, List.mem_range]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    by_contra hge
    have hd : d < 2 ^ i := by
      have h1 : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by decide) d
      have h2 : 2 ^ (Nat.log 2 d + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have := Nat.testBit_lt_two_pow hd
    simp [this] at h

/-- The active bit positions are strictly increasing. -/
theorem activeBitPositions_pairwise_lt (d : ℕ) :
    (activeBitPositions d).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private theorem sum_filter_range_pow (d m : ℕ) :
    (((List.range m).filter fun i => d.testBit i).map (2 ^ ·)).sum = partialBitSum d m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      partialBitSum_succ]
    simp only [List.filter_cons, List.filter_nil]
    cases d.testBit m <;> simp

/-- `d = ∑_{i ∈ S} 2^i` (§3.1). -/
theorem sum_activeBitPositions_pow (d : ℕ) :
    ((activeBitPositions d).map (2 ^ ·)).sum = d := by
  unfold activeBitPositions
  rw [sum_filter_range_pow]
  exact partialBitSum_eq_self (Nat.lt_pow_succ_log_self (by decide) d)

/-- The power-based decomposition of a string `w` of length `d` into `|S|` substrings
`w[d̄[0:i-1] .. d̄[0:i] - 1]` for `i ∈ S` (Eq. (2) / `EQ:lemma3`, §3.1). -/
def powerDecomp {α : Type u} (w : List α) : List (List α) :=
  (activeBitPositions w.length).map fun i => (w.drop (partialBitSum w.length i)).take (2 ^ i)

private theorem flatMap_take_range {α : Type u} (w : List α) (m : ℕ) :
    (((List.range m).filter fun i => w.length.testBit i).flatMap fun i =>
      (w.drop (partialBitSum w.length i)).take (2 ^ i)) =
      w.take (partialBitSum w.length m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.flatMap_append, ih, partialBitSum_succ]
    simp only [List.filter_cons, List.filter_nil]
    cases hb : w.length.testBit m
    · simp
    · simp only [↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← List.take_add]

/-- Power-based decomposition identity Eq. (2) (`EQ:lemma3`, §3.1): concatenating the pieces of
`powerDecomp w` recovers `w`. -/
theorem powerDecomp_flatten {α : Type u} (w : List α) : (powerDecomp w).flatten = w := by
  unfold powerDecomp activeBitPositions
  rw [← List.flatMap_def, flatMap_take_range,
    partialBitSum_eq_self (Nat.lt_pow_succ_log_self (by decide) w.length), List.take_length]

/-- Every piece `i ∈ S` in the power-based decomposition of `w` has length `2^i` (§3.1). -/
theorem length_powerDecomp_piece {α : Type u} (w : List α) {i : ℕ}
    (hi : i ∈ activeBitPositions w.length) :
    ((w.drop (partialBitSum w.length i)).take (2 ^ i)).length = 2 ^ i := by
  have hb : w.length.testBit i = true := mem_activeBitPositions_iff.mp hi
  have hle : partialBitSum w.length i + 2 ^ i ≤ w.length := by
    have hsucc := partialBitSum_succ w.length i
    rw [hb, ite_eq_left rfl] at hsucc
    rw [← hsucc]
    exact partialBitSum_le w.length (i + 1)
  simp only [List.length_take, List.length_drop]
  omega

end BitDecomposition

section MatchingVectors

variable {α : Type u} [DecidableEq α] {n : ℕ}

/-- Matching substring bit-vector `λ^i` of size `n` (§3.1): `λ^i[j] = true` iff
`j + 2^i ≤ n` and `x[j .. j + 2^i - 1] = y[j .. j + 2^i - 1]`. -/
def matchVec (x y : Fin n → α) (i : ℕ) : Fin n → Bool :=
  fun j =>
    if h : j.1 + 2 ^ i ≤ n then
      (List.finRange (2 ^ i)).all fun t =>
        decide (x ⟨j.1 + t.1, by omega⟩ = y ⟨j.1 + t.1, by omega⟩)
    else false

/-- Semantic characterization of `matchVec`. -/
theorem matchVec_eq_true_iff (x y : Fin n → α) (i : ℕ) (j : Fin n) :
    matchVec x y i j = true ↔ SubstrMatch x y j.1 (2 ^ i) := by
  unfold matchVec SubstrMatch
  split_ifs with h
  · simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]
    exact ⟨fun hm => ⟨h, fun t ht => hm ⟨t, ht⟩⟩, fun ⟨_, hm⟩ t => hm t.1 t.2⟩
  · simp [h]

/-- Base case of Eq. (1) (`eq:varphi`, §3.1): `λ^0[j] = true ↔ x[j] = y[j]`. -/
theorem matchVec_zero (x y : Fin n → α) (j : Fin n) :
    matchVec x y 0 j = decide (x j = y j) := by
  rw [Bool.eq_iff_iff, matchVec_eq_true_iff, decide_eq_true_eq]
  constructor
  · intro ⟨_, hm⟩
    simpa using hm 0 (by decide)
  · intro hxy
    refine ⟨by omega, fun t ht => ?_⟩
    have ht0 : t = 0 := by omega
    subst ht0
    simpa using hxy

/-- Recursive relation Eq. (1) (`eq:varphi`, §3.1):
`λ^{i+1}[j] = λ^i[j] && (if j + 2^i < n then λ^i[j + 2^i] else false)`. -/
theorem matchVec_succ (x y : Fin n → α) (i : ℕ) (j : Fin n) :
    matchVec x y (i + 1) j =
      (matchVec x y i j &&
        if h : j.1 + 2 ^ i < n then matchVec x y i ⟨j.1 + 2 ^ i, h⟩ else false) := by
  rw [Bool.eq_iff_iff, matchVec_eq_true_iff, Bool.and_eq_true, matchVec_eq_true_iff]
  have hpow : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ, Nat.mul_two]
  rw [hpow, substrMatch_add_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hlt : j.1 + 2 ^ i < n := by
      have hp : 0 < 2 ^ i := Nat.two_pow_pos i
      have := h2.1; omega
    refine ⟨h1, ?_⟩
    rw [dite_eq_left hlt, matchVec_eq_true_iff]
    exact h2
  · rintro ⟨h1, h2⟩
    split_ifs at h2 with hlt
    rw [matchVec_eq_true_iff] at h2
    exact ⟨h1, h2⟩

/-- Auxiliary range-level version of Lemma 1: `x` and `y` agree on `[j, j + d̄[0:m-1])` iff for
every `i < m` with `d̄[i] = 1`, `λ^i[j + d̄[0:i-1]] = 1`. -/
private theorem substrMatch_partialBitSum_iff (x y : Fin n → α) (j d m : ℕ)
    (hjdm : j + partialBitSum d m ≤ n) :
    SubstrMatch x y j (partialBitSum d m) ↔
      ∀ i < m, d.testBit i = true →
        ∃ (h : j + partialBitSum d i < n), matchVec x y i ⟨j + partialBitSum d i, h⟩ = true := by
  induction m with
  | zero =>
    simp only [partialBitSum_zero, substrMatch_zero_iff, Nat.not_lt_zero, IsEmpty.forall_iff,
      implies_true, iff_true]
    exact Nat.le_trans (Nat.le_add_right j 0) (by simpa using hjdm)
  | succ m ih =>
    have hsucc := partialBitSum_succ d m
    cases hb : d.testBit m
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsucc
      rw [hsucc] at hjdm ⊢
      rw [ih hjdm]
      constructor
      · intro h i hi hbi
        have hlt : i < m := by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
          · exact hlt
          · simp [hb] at hbi
        exact h i hlt hbi
      · intro h i hi hbi
        exact h i (Nat.lt_succ_of_lt hi) hbi
    · simp only [hb, ↓reduceIte] at hsucc
      rw [hsucc] at hjdm ⊢
      have hbd1 : j + partialBitSum d m ≤ n :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) j) hjdm
      rw [substrMatch_add_iff, ih hbd1]
      constructor
      · rintro ⟨hprev, hcur⟩ i hi hbi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · exact hprev i hlt hbi
        · have hlt' : j + partialBitSum d i < n := by
            have := Nat.two_pow_pos i; omega
          exact ⟨hlt', (matchVec_eq_true_iff x y i ⟨j + partialBitSum d i, hlt'⟩).mpr hcur⟩
      · intro hall
        refine ⟨fun i hi hbi => hall i (Nat.lt_succ_of_lt hi) hbi, ?_⟩
        obtain ⟨hlt', hm⟩ := hall m (Nat.lt_succ_self m) hb
        exact (matchVec_eq_true_iff x y m ⟨j + partialBitSum d m, hlt'⟩).mp hm

/-- **Lemma 1 (`lem:bms`, Eq. (3) `eq:thm`, §3.1)**: for strings `x, y` of length `n`,
`0 < d ≤ n`, and `j + d ≤ n` (generalizing `0 ≤ j < n - d`), `x[j .. j + d - 1] = y[j .. j + d - 1]`
holds if and only if `λ^i[j + d̄[0:i-1]] = 1` for every `i ∈ S`. -/
theorem lemma_bms (x y : Fin n → α) {j d : ℕ} (hjd : j + d ≤ n) :
    SubstrMatch x y j d ↔
      ∀ i (hi : i ∈ activeBitPositions d),
        matchVec x y i ⟨j + partialBitSum d i, by
          have hb := mem_activeBitPositions_iff.mp hi
          have hsucc := partialBitSum_succ d i
          rw [hb, ite_eq_left rfl] at hsucc
          have hle := partialBitSum_le d (i + 1)
          have hpos := Nat.two_pow_pos i
          omega⟩ = true := by
  let B := Nat.log 2 d + 1
  have hdB : partialBitSum d B = d :=
    partialBitSum_eq_self (Nat.lt_pow_succ_log_self (by decide) d)
  have hmain := substrMatch_partialBitSum_iff x y j d B (by rw [hdB]; exact hjd)
  rw [hdB] at hmain
  rw [hmain]
  constructor
  · intro hall i hi
    have hbi := mem_activeBitPositions_iff.mp hi
    have hiB : i < B := by
      unfold activeBitPositions at hi
      exact List.mem_range.mp (List.mem_filter.mp hi).1
    obtain ⟨_, hm⟩ := hall i hiB hbi
    exact hm
  · intro hall i hiB hbi
    have hi : i ∈ activeBitPositions d := mem_activeBitPositions_iff.mpr hbi
    exact ⟨by
      have hsucc := partialBitSum_succ d i
      rw [hbi, ite_eq_left rfl] at hsucc
      have hle := partialBitSum_le d (i + 1)
      have hpos := Nat.two_pow_pos i
      omega, hall i hi⟩

end MatchingVectors

section AlgorithmFSM

variable {α : Type u} [DecidableEq α] {n : ℕ}

/-- Initial `D^{-1}` vector for FPM: `1 0^n` (Observation 2, §3.2). -/
def initFPM (n : ℕ) : Fin (n + 1) → Bool :=
  fun k => decide (k.1 = 0)

/-- Entry `0` of `initFPM n` is `true`, and every positive entry is `false`. -/
theorem initFPM_apply (n : ℕ) (k : Fin (n + 1)) : initFPM n k = decide (k.1 = 0) := by rfl

/-- Initial `D^{-1}` vector for FFM at position `j`: `0^j 1 0^{n-j}` (Observation 2, §3.2). -/
def initFFM (n j : ℕ) : Fin (n + 1) → Bool :=
  fun k => decide (k.1 = j)

/-- Entry `k` of `initFFM n j` is `true` iff `k.1 = j`. -/
theorem initFFM_apply (n j : ℕ) (k : Fin (n + 1)) : initFFM n j k = decide (k.1 = j) := by rfl

/-- Initial `D^{-1}` vector for SFSC: `1^{n+1}` (Observation 2, §3.2), allowing matches to start
at every position `0 ≤ k ≤ n`. -/
def initSFSC (n : ℕ) : Fin (n + 1) → Bool :=
  fun k => decide (k.1 ≤ n)

/-- Every entry of `initSFSC n` is `true`. -/
theorem initSFSC_apply (n : ℕ) (k : Fin (n + 1)) : initSFSC n k = true := by
  simp [initSFSC, Nat.le_of_lt_succ k.2]

/-- Zero-extended lookup of `matchVec x y i` on `Fin (n + 1)` (position `n` is `false`). -/
def matchVecPad (x y : Fin n → α) (i : ℕ) : Fin (n + 1) → Bool :=
  fun k => if h : k.1 < n then matchVec x y i ⟨k.1, h⟩ else false

/-- For `k < n`, `matchVecPad x y i` agrees with `matchVec x y i`. -/
theorem matchVecPad_of_lt (x y : Fin n → α) (i : ℕ) {k : Fin (n + 1)} (hk : k.1 < n) :
    matchVecPad x y i k = matchVec x y i ⟨k.1, hk⟩ := by
  simp [matchVecPad, hk]

/-- At the sentinel index `n`, `matchVecPad x y i` is `false`. -/
@[simp] theorem matchVecPad_last (x y : Fin n → α) (i : ℕ) :
    matchVecPad x y i ⟨n, Nat.lt_succ_self n⟩ = false := by
  simp [matchVecPad]

/-- One step of Algorithm FSM computing `D^i` from `D^{i-1}` (Eq. (5), Fig. 3, Fig. 7):
if `d̄[i] = 1`, compute `ROT_{2^i}(D^{i-1} ∧ λ^i)` on `Fin (n + 1)`; otherwise keep `D^{i-1}`. -/
def fsmStep (x y : Fin n → α) (d i : ℕ) (Dprev : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  if d.testBit i then
    cyclicShift (fun k => Dprev k && matchVecPad x y i k) (2 ^ i)
  else Dprev

/-- Active-bit branch of `fsmStep`. -/
theorem fsmStep_of_testBit_true (x y : Fin n → α) {d i : ℕ} (hb : d.testBit i = true)
    (Dprev : Fin (n + 1) → Bool) :
    fsmStep x y d i Dprev = cyclicShift (fun k => Dprev k && matchVecPad x y i k) (2 ^ i) := by
  simp [fsmStep, hb]

/-- Inactive-bit branch of `fsmStep`. -/
theorem fsmStep_of_testBit_false (x y : Fin n → α) {d i : ℕ} (hb : d.testBit i = false)
    (Dprev : Fin (n + 1) → Bool) :
    fsmStep x y d i Dprev = Dprev := by
  simp [fsmStep, hb]

/-- Non-circular zero-fill right shift by `s` on `Fin (n + 1)`. -/
def zeroFillRightShift (v : Fin (n + 1) → Bool) (s : ℕ) : Fin (n + 1) → Bool :=
  fun r => if h : s ≤ r.1 then v ⟨r.1 - s, by omega⟩ else false

/-- **Key shift-rotation equivalence**: when `2^i ≤ n`, circular right rotation `ROT_{2^i}` of
`D^{i-1} ∧ λ^i` on `Fin (n + 1)` coincides identically with the non-circular right shift
`(D^{i-1} ∧ λ^i) >> 2^i`, because every position `k > n - 2^i` has `λ^i[k] = 0`. -/
theorem fsmStep_eq_zeroFillShift (x y : Fin n → α) (d i : ℕ) (hpow : 2 ^ i ≤ n)
    (Dprev : Fin (n + 1) → Bool) :
    fsmStep x y d i Dprev =
      if d.testBit i then
        zeroFillRightShift (fun k => Dprev k && matchVecPad x y i k) (2 ^ i)
      else Dprev := by
  unfold fsmStep
  split_ifs with hb
  · funext r
    have hlt : 2 ^ i < n + 1 := by omega
    rw [cyclicShift_apply_of_lt _ hlt r]
    unfold zeroFillRightShift
    by_cases hrs : r.1 < 2 ^ i
    · rw [dite_eq_left hrs, dite_eq_right (by omega)]
      have hbad : matchVecPad x y i ⟨n + 1 - 2 ^ i + r.1, by omega⟩ = false := by
        unfold matchVecPad
        split_ifs with hkn
        · rw [Bool.eq_false_iff]
          intro htrue
          have hm := (matchVec_eq_true_iff x y i ⟨n + 1 - 2 ^ i + r.1, hkn⟩).mp htrue
          have hbd : n + 1 - 2 ^ i + r.1 + 2 ^ i ≤ n := hm.1
          omega
        · rfl
      simp [hbad]
    · rw [dite_eq_right hrs, dite_eq_left (by omega)]
  · rfl

/-- Iterative `D` sequence: `fsmIter x y d init 0 = init` (`D^{-1}`) and
`fsmIter x y d init (k + 1) = D^k`. -/
def fsmIter (x y : Fin n → α) (d : ℕ) (init : Fin (n + 1) → Bool) : ℕ → Fin (n + 1) → Bool
  | 0 => init
  | k + 1 => fsmStep x y d k (fsmIter x y d init k)

/-- Base case of `fsmIter`. -/
@[simp] theorem fsmIter_zero (x y : Fin n → α) (d : ℕ) (init : Fin (n + 1) → Bool) :
    fsmIter x y d init 0 = init := by rfl

/-- Recursive step of `fsmIter`. -/
@[simp] theorem fsmIter_succ (x y : Fin n → α) (d : ℕ) (init : Fin (n + 1) → Bool) (k : ℕ) :
    fsmIter x y d init (k + 1) = fsmStep x y d k (fsmIter x y d init k) := by rfl

/-- **Invariant of the `D^i` vectors (Eq. (4) / `eq:D`, §3.2)**: after `k` iterations (where
every active bit `i < k` satisfies `2^i ≤ n`), `D^{k-1}[r] = 1` iff `r ≥ d̄[0:k-1]`,
`D^{-1}[r - d̄[0:k-1]] = 1`, and `x` and `y` share a length-`d̄[0:k-1]` substring ending at `r`. -/
theorem fsmIter_spec (x y : Fin n → α) (d : ℕ) (init : Fin (n + 1) → Bool) (k : ℕ)
    (hpow : ∀ i < k, d.testBit i = true → 2 ^ i ≤ n) (r : Fin (n + 1)) :
    fsmIter x y d init k r = true ↔
      partialBitSum d k ≤ r.1 ∧
      init ⟨r.1 - partialBitSum d k, by omega⟩ = true ∧
      SubstrMatch x y (r.1 - partialBitSum d k) (partialBitSum d k) := by
  induction k generalizing r with
  | zero =>
    simp [fsmIter, substrMatch_zero_iff, Nat.le_of_lt_succ r.2]
  | succ k ih =>
    have hprev := fun i hi => hpow i (Nat.lt_succ_of_lt hi)
    have hsucc := partialBitSum_succ d k
    cases hb : d.testBit k
    · rw [hb, ite_eq_right (by decide), Nat.add_zero] at hsucc
      simp only [fsmIter, fsmStep, hb, Bool.false_eq_true, ↓reduceIte, hsucc]
      exact ih hprev r
    · have h2k : 2 ^ k ≤ n := hpow k (Nat.lt_succ_self k) hb
      simp only [hb, ↓reduceIte] at hsucc
      rw [fsmIter, fsmStep_eq_zeroFillShift x y d k h2k, ite_eq_left hb]
      unfold zeroFillRightShift
      split_ifs with hrs
      · simp only [Bool.and_eq_true]
        have hrsub : r.1 - 2 ^ k < n + 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2
        rw [ih hprev ⟨r.1 - 2 ^ k, hrsub⟩]
        have hmp : matchVecPad x y k ⟨r.1 - 2 ^ k, hrsub⟩ = true ↔
            SubstrMatch x y (r.1 - 2 ^ k) (2 ^ k) := by
          unfold matchVecPad
          split_ifs with hkn
          · exact matchVec_eq_true_iff x y k ⟨r.1 - 2 ^ k, hkn⟩
          · constructor
            · intro h; simp at h
            · intro h; dsimp only at hkn; have := h.1; have := Nat.two_pow_pos k; omega
        rw [hmp]
        dsimp only
        have hsub : r.1 - 2 ^ k - partialBitSum d k = r.1 - partialBitSum d (k + 1) := by omega
        constructor
        · rintro ⟨⟨h1, hinit, hmatch1⟩, hmatch2⟩
          refine ⟨by omega, ?_, ?_⟩
          · convert hinit using 2; exact Fin.ext (by dsimp only; omega)
          · rw [hsucc, substrMatch_add_iff]
            refine ⟨?_, ?_⟩
            · convert hmatch1 using 1; omega
            · convert hmatch2 using 1; omega
        · rintro ⟨hge, hinit, hmatch⟩
          rw [hsucc, substrMatch_add_iff] at hmatch
          refine ⟨⟨by omega, ?_, ?_⟩, ?_⟩
          · convert hinit using 2; exact Fin.ext (by dsimp only; omega)
          · convert hmatch.1 using 1; omega
          · convert hmatch.2 using 1; omega
      · simp only [false_iff, not_and]
        intro hge
        omega

/-- Full Algorithm FSM (Fig. 3, §3.2): run `B` steps and return the disjunction of all bits of
`D^{B-1}`. -/
def fsmAlg (x y : Fin n → α) (d B : ℕ) (init : Fin (n + 1) → Bool) : Bool :=
  (List.finRange (n + 1)).any (fsmIter x y d init B)

/-- `fsmAlg` returns `true` iff some entry of `D^{B-1}` is `true`. -/
theorem fsmAlg_eq_true_iff (x y : Fin n → α) (d B : ℕ) (init : Fin (n + 1) → Bool) :
    fsmAlg x y d B init = true ↔ ∃ r : Fin (n + 1), fsmIter x y d init B r = true := by
  simp [fsmAlg]

/-- **Correctness of Algorithm FSM (§3.2, Fig. 3)**: for `d < 2^B` and `d ≤ n`,
`fsmAlg x y d B init = true` iff there exists `j` with `init[j] = true` and
`SubstrMatch x y j d`. -/
theorem fsmAlg_correct (x y : Fin n → α) {d B : ℕ} (hdn : d ≤ n) (hdB : d < 2 ^ B)
    (init : Fin (n + 1) → Bool) :
    fsmAlg x y d B init = true ↔
      ∃ j : Fin (n + 1), init j = true ∧ SubstrMatch x y j.1 d := by
  have hpow : ∀ i < B, d.testBit i = true → 2 ^ i ≤ n := by
    intro i _ hbi
    have hsucc := partialBitSum_succ d i
    rw [hbi, ite_eq_left rfl] at hsucc
    have hle := partialBitSum_le d (i + 1)
    omega
  have hsum : partialBitSum d B = d := partialBitSum_eq_self hdB
  unfold fsmAlg
  simp only [List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨hge, hinit, hmatch⟩ := (fsmIter_spec x y d init B hpow r).mp hr
    refine ⟨⟨r.1 - d, by omega⟩, ?_, ?_⟩
    · have hfin : (⟨r.1 - d, by omega⟩ : Fin (n + 1)) =
          ⟨r.1 - partialBitSum d B, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hfin]; exact hinit
    · dsimp only
      rw [← hsum]
      exact hmatch
  · rintro ⟨j, hjinit, hmatch⟩
    have hjd : j.1 + d ≤ n := hmatch.1
    refine ⟨⟨j.1 + d, by omega⟩, (fsmIter_spec x y d init B hpow ⟨j.1 + d, by omega⟩).mpr ?_⟩
    dsimp only
    refine ⟨by omega, ?_, ?_⟩
    · have hfin : (⟨j.1 + d - partialBitSum d B, by omega⟩ : Fin (n + 1)) = j := by
        apply Fin.ext; dsimp only; omega
      rw [hfin]; exact hjinit
    · have hsub : j.1 + d - partialBitSum d B = j.1 := by omega
      rw [hsub, hsum]
      exact hmatch

/-- **Observation 2 (FPM)**: initializing `D^{-1} = 1 0^n` solves Fixed Prefix Matching. -/
theorem fsmAlg_fpm (x y : Fin n → α) {d B : ℕ} (hdn : d ≤ n) (hdB : d < 2 ^ B) :
    fsmAlg x y d B (initFPM n) = true ↔ FPM x y d := by
  rw [fsmAlg_correct x y hdn hdB (initFPM n)]
  constructor
  · rintro ⟨j, hj, hm⟩
    simp only [initFPM, decide_eq_true_eq] at hj
    rw [hj] at hm
    exact hm
  · intro hm
    exact ⟨⟨0, Nat.zero_lt_succ n⟩, by simp [initFPM], hm⟩

/-- **Observation 2 (FFM)**: initializing `D^{-1} = 0^j 1 0^{n-j}` solves Fixed Factor Matching
at position `j ≤ n`. -/
theorem fsmAlg_ffm (x y : Fin n → α) {j d B : ℕ} (hjn : j ≤ n) (hdn : d ≤ n) (hdB : d < 2 ^ B) :
    fsmAlg x y d B (initFFM n j) = true ↔ FFM x y j d := by
  rw [fsmAlg_correct x y hdn hdB (initFFM n j)]
  constructor
  · rintro ⟨k, hk, hm⟩
    simp only [initFFM, decide_eq_true_eq] at hk
    rw [hk] at hm
    exact hm
  · intro hm
    exact ⟨⟨j, by omega⟩, by simp [initFFM], hm⟩

/-- **Observation 2 (SFSC)**: initializing `D^{-1} = 1^{n+1}` solves Shared Fixed Substring
Checking. -/
theorem fsmAlg_sfsc (x y : Fin n → α) {d B : ℕ} (hdn : d ≤ n) (hdB : d < 2 ^ B) :
    fsmAlg x y d B (initSFSC n) = true ↔ SFSC x y d := by
  rw [fsmAlg_correct x y hdn hdB (initSFSC n)]
  constructor
  · rintro ⟨j, _, hm⟩
    exact ⟨j.1, hm⟩
  · rintro ⟨j, hm⟩
    have hj : j ≤ n := by have := hm.1; omega
    exact ⟨⟨j, by omega⟩, initSFSC_apply n _, hm⟩

end AlgorithmFSM

section AlphabetCompression

variable {α : Type u} [DecidableEq α]

/-- List of all characters appearing in `x` followed by those in `y` (length `2 * n`). -/
def combinedChars {n : ℕ} (x y : Fin n → α) : List α :=
  List.ofFn x ++ List.ofFn y

/-- Effective-alphabet index map sending each character appearing in `x` or `y` to its first
occurrence in `combinedChars x y`, bounded by `2 * n` (Observations 1 & 3). -/
def compressChar {n : ℕ} (x y : Fin n → α) (c : α) : ℕ :=
  (combinedChars x y).idxOf c

/-- Every character appearing in `x` or `y` has compressed index `< 2 * n`. -/
theorem compressChar_lt_of_mem {n : ℕ} (x y : Fin n → α) {c : α}
    (hc : c ∈ combinedChars x y) : compressChar x y c < 2 * n := by
  unfold compressChar
  have hlt : (combinedChars x y).idxOf c < (combinedChars x y).length :=
    List.idxOf_lt_length_iff.mpr hc
  have hlen : (combinedChars x y).length = 2 * n := by
    simp [combinedChars, Nat.two_mul]
  omega

/-- Compressed version of `x` over `Fin (2 * n)`. -/
def compressX {n : ℕ} (x y : Fin n → α) : Fin n → Fin (2 * n) :=
  fun i => ⟨compressChar x y (x i),
    compressChar_lt_of_mem x y (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))⟩

/-- Compressed version of `y` over `Fin (2 * n)`. -/
def compressY {n : ℕ} (x y : Fin n → α) : Fin n → Fin (2 * n) :=
  fun i => ⟨compressChar x y (y i),
    compressChar_lt_of_mem x y (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))⟩

/-- Effective-alphabet compression preserves symbol equality between `x` and `y`. -/
theorem compressX_eq_compressY_iff {n : ℕ} (x y : Fin n → α) (i j : Fin n) :
    compressX x y i = compressY x y j ↔ x i = y j := by
  constructor
  · intro h
    have hval : (combinedChars x y).idxOf (x i) = (combinedChars x y).idxOf (y j) :=
      congrArg Fin.val h
    have hmx : x i ∈ combinedChars x y := List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hmy : y j ∈ combinedChars x y := List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    have h1 := List.getElem_idxOf (xs := combinedChars x y) (x := x i)
      (List.idxOf_lt_length_iff.mpr hmx)
    have h2 := List.getElem_idxOf (xs := combinedChars x y) (x := y j)
      (List.idxOf_lt_length_iff.mpr hmy)
    rw [← h1, ← h2]
    congr 1
  · intro h
    ext
    simp [compressX, compressY, compressChar, h]

/-- Effective-alphabet compression preserves `SubstrMatch`, FPM, FFM, and SFSC
(Observations 1 & 3). -/
theorem substrMatch_compress_iff {n : ℕ} (x y : Fin n → α) (j d : ℕ) :
    SubstrMatch (compressX x y) (compressY x y) j d ↔ SubstrMatch x y j d := by
  unfold SubstrMatch
  refine exists_congr fun _ => forall_congr' fun t => forall_congr' fun ht => ?_
  exact compressX_eq_compressY_iff x y ⟨j + t, by omega⟩ ⟨j + t, by omega⟩

/-- Clarifying note for Observation 3 (`main.tex:867`): two strings of length `n ≥ 1` can together
contain `2 * n` distinct symbols, so `Nat.log 2 n` bits (`2 ^ Nat.log 2 n ≤ n < 2 * n`) do not
suffice to injectively encode all distinct characters of `x` and `y` without an extra bit;
`Nat.clog 2 (2 * n)` bits (at most `Nat.log 2 n + 2`) always suffice. -/
theorem alphabet_compression_bits_lower_bound {n : ℕ} (hn : 0 < n) :
    ¬ ∃ f : Fin (2 * n) → (Fin (Nat.log 2 n) → Bool), Function.Injective f := by
  rintro ⟨f, hf⟩
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hcard
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  omega

end AlphabetCompression

section WorkedExamples

/-- First string `x = cgaactta` in Example 1 (§3.1, `main.tex:324-334`). -/
@[expose] def ex1X : Fin 8 → Char := !['c', 'g', 'a', 'a', 'c', 't', 't', 'a']

/-- Second string `y = ctacctta` in Example 1 (§3.1, `main.tex:324-334`). -/
@[expose] def ex1Y : Fin 8 → Char := !['c', 't', 'a', 'c', 'c', 't', 't', 'a']

/-- Verification of `λ^0, λ^1, λ^2, λ^3` in Example 1 (§3.1). -/
theorem example1_matchVec :
    List.ofFn (matchVec ex1X ex1Y 0) =
      [true, false, true, false, true, true, true, true] ∧
    List.ofFn (matchVec ex1X ex1Y 1) =
      [false, false, false, false, true, true, true, false] ∧
    List.ofFn (matchVec ex1X ex1Y 2) =
      [false, false, false, false, true, false, false, false] ∧
    List.ofFn (matchVec ex1X ex1Y 3) =
      [false, false, false, false, false, false, false, false] := by
  decide

/-- Verification of Example 2 (§3.1, `main.tex:352-356`): power-based decompositions of
`"cgaac"` (`d = 5`) and `"cgaacttacgt"` (`d = 11`). -/
theorem example2_powerDecomp :
    activeBitPositions 5 = [0, 2] ∧
    powerDecomp ['c', 'g', 'a', 'a', 'c'] = [['c'], ['g', 'a', 'a', 'c']] ∧
    activeBitPositions 11 = [0, 1, 3] ∧
    powerDecomp ['c', 'g', 'a', 'a', 'c', 't', 't', 'a', 'c', 'g', 't'] =
      [['c'], ['g', 'a'], ['a', 'c', 't', 't', 'a', 'c', 'g', 't']] := by
  decide

/-- First string `x = agccatgccaatgcat` in Example 3 and Fig. 2 (§3.1–§3.2). -/
@[expose] def ex3X : Fin 16 → Char :=
  !['a', 'g', 'c', 'c', 'a', 't', 'g', 'c', 'c', 'a', 'a', 't', 'g', 'c', 'a', 't']

/-- Second string `y = cgcgataccaattcat` in Example 3 and Fig. 2 (§3.1–§3.2). -/
@[expose] def ex3Y : Fin 16 → Char :=
  !['c', 'g', 'c', 'g', 'a', 't', 'a', 'c', 'c', 'a', 'a', 't', 't', 'c', 'a', 't']

/-- Verification of Example 3 and the step-by-step trace of Fig. 2 (`D^0, D^1, D^2` and final
SFSC/FFM/FPM outputs for `d = 5`, `B = 3`). -/
theorem example3_fig2_trace :
    List.ofFn (matchVec ex3X ex3Y 0) =
      [false, true, true, false, true, true, false, true,
       true, true, true, true, false, true, true, true] ∧
    List.ofFn (matchVec ex3X ex3Y 2) =
      [false, false, false, false, false, false, false, true,
       true, false, false, false, false, false, false, false] ∧
    List.ofFn (fsmIter ex3X ex3Y 5 (initSFSC 16) 3) =
      [false, false, false, false, false, false, false, false,
       false, false, false, false, true, false, false, false, false] ∧
    fsmAlg ex3X ex3Y 5 3 (initSFSC 16) = true ∧
    fsmAlg ex3X ex3Y 5 3 (initFFM 16 7) = true ∧
    fsmAlg ex3X ex3Y 5 3 (initFPM 16) = false := by
  decide

end WorkedExamples

end Papers.arxiv_2308_11758
