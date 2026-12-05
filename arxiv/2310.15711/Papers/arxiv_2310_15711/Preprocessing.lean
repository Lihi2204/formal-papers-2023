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

public import Papers.arxiv_2310_15711.Hashing
import Mathlib.Tactic.Linarith

/-!
# Preprocessing Invariants, Weak Recognition, and Optimisation 1 (`arXiv:2310.15711`, §3.1, §3.4)

Defines the extended Bloom filter preprocessing procedure `Preprocessing(x, m, q, α)` (Fig. 1,
`main.tex:227-248`), its unoptimized Eq. (2) variant (`main.tex:152-154`), and the weak factor
recognition language (`main.tex:103`), and establishes exact bit-level invariants, weak
recognition soundness (no false negatives), and Optimisation 1 bit-minimality (`main.tex:371-376`).

## Main definitions

* `Papers.arxiv_2310_15711.Preprocessed`, `preprocessLinks`, `preprocess`, `preprocessUnopt`:
  the extended Bloom filter preprocessing output and algorithms (Fig. 1, Eq. (1)–(2)).
* `Papers.arxiv_2310_15711.WeaklyRecognizesGram`, `WeaklyRecognizesChain`: the weak factor
  recognition predicates induced by the linked hash filter (`main.tex:103`, Section 3.1).

## Main results

* `Papers.arxiv_2310_15711.size_filter_preprocess`: the filter array $F$ has exact length
  $2^\alpha$ ($O(2^\alpha)$ additional space, `main.tex:134, 276`).
* `Papers.arxiv_2310_15711.getLsbD_preprocessLinks_iff`: exact bit characterization of the
  chain-linking stage (Fig. 1, lines 5–12).
* `Papers.arxiv_2310_15711.firstChainHash_preprocess`: $H_v$ equals the hash of the first
  $q$-gram in the chain anchored at $m - 1$, i.e. ending at `(q - 1) + (m - q) % q`
  (`main.tex:242, 379-381`).
* `Papers.arxiv_2310_15711.preprocess_factor_ne_zero`,
  `Papers.arxiv_2310_15711.preprocess_adjacent_link`: every $q$-gram of $x$ has a nonzero bucket
  in $F$ and every adjacent non-overlapping $q$-gram pair $(u_1, u_2)$ of $x$ is linked by
  $\lambda(h(u_1))$ in $F[h(u_2)]$.
* `Papers.arxiv_2310_15711.weakRecognition_gram_of_factor`,
  `Papers.arxiv_2310_15711.weakRecognition_chain_of_factors`,
  `Papers.arxiv_2310_15711.weakRecognition_strict_superset`: weak recognition soundness and
  strict-superset witness (`main.tex:103`).
* `Papers.arxiv_2310_15711.preprocess_and_unopt_eq`,
  `Papers.arxiv_2310_15711.preprocess_ne_zero_iff_unopt`,
  `Papers.arxiv_2310_15711.preprocess_totalBits_le_unopt`,
  `Papers.arxiv_2310_15711.optimisation1_strict_improvement`: Optimisation 1 (`main.tex:371-376`)
  sets a subset of the bits of Eq. (2), preserves all non-empty buckets, reduces total popcount,
  and strictly eliminates false-positive links on concrete patterns.
-/

public section

namespace Papers.arxiv_2310_15711

/-! ## Extended Bloom Filter and Preprocessing Definitions (Section 3.1–3.2, Fig. 1) -/

/-- Bitwise OR update `F[idx] ← F[idx] | mask`, preserving array length. -/
@[expose] def setWordOr {w : ℕ} (F : Array (BitVec w)) (idx : ℕ) (mask : BitVec w) :
    Array (BitVec w) :=
  if h : idx < F.size then
    F.set idx (F[idx] ||| mask) h
  else F

/-- Conditional update `if F[idx] = 0 then F[idx] ← val`, preserving array length (Fig. 1,
lines 16–17). -/
@[expose] def setWordIfZero {w : ℕ} (F : Array (BitVec w)) (idx : ℕ) (val : BitVec w) :
    Array (BitVec w) :=
  if h : idx < F.size then
    if F[idx] == 0#w then F.set idx val h else F
  else F

/-- Output tuple `(F, s, F', H_v)` of `Preprocessing(x, m, q, α)` (Fig. 1, line 18,
`main.tex:247`). -/
@[ext]
structure Preprocessed (w : ℕ) where
  /-- Extended Bloom filter bit-vector $F$ of $2^\alpha$ words of width $w$. -/
  filter : Array (BitVec w)
  /-- Shift amount $s = \lfloor \alpha / q \rfloor$. -/
  shift : ℕ
  /-- Bitmask $F' = 2^\alpha - 1$. -/
  mask : ℕ
  /-- Hash $H_v$ of the first $q$-gram in the chain ending at the end of the pattern. -/
  firstChainHash : ℕ
  deriving DecidableEq

/-- Inner `while j >= q - 1` linking loop of `Preprocessing` (Fig. 1, lines 6–12,
`main.tex:235-241`), linking each adjacent pair of $q$-grams along the chain ending at `pos`
and returning the updated filter together with the last computed hash value. -/
@[expose] def linkChainAux {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (pos v : ℕ) : Array (BitVec w) × ℕ :=
  if _hq : 1 ≤ q then
    if 2 * q - 1 ≤ pos then
      let nextPos := pos - q
      let vNext := hashPseudocode code x nextPos q s mask
      let F' := setWordOr F v (linkHash w vNext)
      linkChainAux code x q s mask w F' nextPos vNext
    else
      (F, v)
  else
    (F, v)
termination_by pos

/-- Outer `for i <- min(m - q + 1, q) to 1` chain-linking loop of `Preprocessing` (Fig. 1,
lines 5–13, `main.tex:234-242`). -/
@[expose] def preprocessChainsAux {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (lastHv : ℕ) : ℕ → Array (BitVec w) × ℕ
  | 0 => (F, lastHv)
  | i + 1 =>
    let pos := x.size - (i + 1)
    let v0 := hashPseudocode code x pos q s mask
    let (F', hv) := linkChainAux code x q s mask w F pos v0
    preprocessChainsAux code x q s mask w F' hv i

/-- Optimized first-$q$ pass of `Preprocessing` (Fig. 1, lines 14–17, `main.tex:243-246`,
Section 3.4 Optimisation 1): sets `F[v] ← 1` only when `F[v] = 0`. -/
@[expose] def markFirstQGramsAux {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (pos : ℕ) : ℕ → Array (BitVec w)
  | 0 => F
  | rem + 1 =>
    let v := hashPseudocode code x pos q s mask
    let F' := setWordIfZero F v 1#w
    markFirstQGramsAux code x q s mask w F' (pos + 1) rem

/-- Unoptimized Eq. (2) first-$q$ pass (`main.tex:152-154`): sets `F[v] ← F[v] | 1`
unconditionally. -/
@[expose] def markFirstQGramsUnoptAux {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (pos : ℕ) : ℕ → Array (BitVec w)
  | 0 => F
  | rem + 1 =>
    let v := hashPseudocode code x pos q s mask
    let F' := setWordOr F v 1#w
    markFirstQGramsUnoptAux code x q s mask w F' (pos + 1) rem

/-- Chain-linking stage (Fig. 1, lines 1–13) returning `(F_links, H_v)`. -/
@[expose] def preprocessLinks {A : Type*} (code : A → ℕ) (x : Array A)
    (q α w : ℕ) : Array (BitVec w) × ℕ :=
  let s := bitShift α q
  let mask := filterMask α
  let F0 := Array.replicate (2 ^ α) (0#w)
  let numChains := min (x.size + 1 - q) q
  preprocessChainsAux code x q s mask w F0 0 numChains

/-- Full `Preprocessing(x, m, q, α)` procedure (Fig. 1, `main.tex:227-248`), including
Optimisation 1 (lines 14–17) and returning $H_v$ for Optimisation 2 (line 13). -/
@[expose] def preprocess {A : Type*} (code : A → ℕ) (x : Array A)
    (q α w : ℕ) : Preprocessed w :=
  let s := bitShift α q
  let mask := filterMask α
  let (F1, hv) := preprocessLinks code x q α w
  let firstCount := min (2 * q - 1) x.size - (q - 1)
  let F2 := markFirstQGramsAux code x q s mask w F1 (q - 1) firstCount
  ⟨F2, s, mask, hv⟩

/-- Unoptimized preprocessing using Eq. (2) (`F[v] ← F[v] | 1`, `main.tex:152-154`) instead of
the conditional `if F[v] = 0 then F[v] ← 1` of Optimisation 1 (`main.tex:371-376`). -/
@[expose] def preprocessUnopt {A : Type*} (code : A → ℕ) (x : Array A)
    (q α w : ℕ) : Preprocessed w :=
  let s := bitShift α q
  let mask := filterMask α
  let (F1, hv) := preprocessLinks code x q α w
  let firstCount := min (2 * q - 1) x.size - (q - 1)
  let F2 := markFirstQGramsUnoptAux code x q s mask w F1 (q - 1) firstCount
  ⟨F2, s, mask, hv⟩

/-- A single $q$-gram `u` is weakly recognized by filter `F` iff its bucket `F[h(u)]` is
nonzero (`main.tex:103`, Section 3.1). -/
@[expose] def WeaklyRecognizesGram {A : Type*} {w : ℕ} (F : Array (BitVec w))
    (code : A → ℕ) (s α : ℕ) (u : List A) : Prop :=
  F.getD (hashRec code s α u) 0#w ≠ 0#w

/-- A sequence of adjacent $q$-grams `u₁, u₂, ..., u_k` (ordered left-to-right) is weakly
recognized by filter `F` iff every adjacent link `(u_t, u_{t+1})` is present in `F` and the
final $q$-gram `u_k` has a nonzero bucket (`main.tex:103`, Section 3.1). -/
@[expose] def WeaklyRecognizesChain {A : Type*} {w : ℕ} (F : Array (BitVec w))
    (code : A → ℕ) (s α : ℕ) : List (List A) → Prop
  | [] => True
  | [u] => WeaklyRecognizesGram F code s α u
  | u₁ :: u₂ :: rest =>
    (F.getD (hashRec code s α u₂) 0#w &&& linkHash w (hashRec code s α u₁)) ≠ 0#w ∧
      WeaklyRecognizesChain F code s α (u₂ :: rest)

/-! ## Array Update and Step Equations -/

/-- `setWordOr` preserves array size. -/
@[simp]
theorem size_setWordOr {w : ℕ} (F : Array (BitVec w)) (idx : ℕ) (mask : BitVec w) :
    (setWordOr F idx mask).size = F.size := by
  unfold setWordOr
  split_ifs <;> simp

/-- `setWordIfZero` preserves array size. -/
@[simp]
theorem size_setWordIfZero {w : ℕ} (F : Array (BitVec w)) (idx : ℕ) (val : BitVec w) :
    (setWordIfZero F idx val).size = F.size := by
  unfold setWordIfZero
  split_ifs <;> simp

/-- Reading an entry after `setWordOr`. -/
theorem getElem_setWordOr {w : ℕ} (F : Array (BitVec w)) (idx : ℕ) (mask : BitVec w)
    (k : ℕ) (hk : k < (setWordOr F idx mask).size) :
    (setWordOr F idx mask)[k]'hk =
      if k = idx then F[k]'(by simpa using hk) ||| mask else F[k]'(by simpa using hk) := by
  have hkF : k < F.size := by simpa using hk
  unfold setWordOr
  by_cases h1 : idx < F.size
  · simp only [h1, ↓reduceDIte]
    by_cases hki : k = idx
    · subst hki; simp
    · simp [Array.getElem_set, hki, Ne.symm hki]
  · simp only [h1, ↓reduceDIte]
    by_cases hki : k = idx
    · exfalso; exact h1 (hki ▸ hkF)
    · simp [hki]

/-- Reading an entry after `setWordIfZero`. -/
theorem getElem_setWordIfZero {w : ℕ} (F : Array (BitVec w)) (idx : ℕ) (val : BitVec w)
    (k : ℕ) (hk : k < (setWordIfZero F idx val).size) :
    (setWordIfZero F idx val)[k]'hk =
      if k = idx ∧ F[k]'(by simpa using hk) = 0#w then val else F[k]'(by simpa using hk) := by
  have hkF : k < F.size := by simpa using hk
  unfold setWordIfZero
  by_cases h1 : idx < F.size
  · by_cases hz : F[idx]'h1 = 0#w
    · simp only [h1, ↓reduceDIte, hz, beq_self_eq_true, ↓reduceIte]
      by_cases hki : k = idx
      · subst hki; simp [hz]
      · simp [Array.getElem_set, hki, Ne.symm hki]
    · have hbeq : (F[idx]'h1 == 0#w) = false := beq_false_of_ne hz
      simp only [h1, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hki : k = idx
      · subst hki; simp [hz]
      · simp [hki]
  · simp only [h1, ↓reduceDIte]
    by_cases hki : k = idx
    · exfalso; exact h1 (hki ▸ hkF)
    · simp [hki]

/-- Step equation for `linkChainAux` when `2 * q - 1 ≤ pos`. -/
theorem linkChainAux_step {A : Type*} (code : A → ℕ) (x : Array A)
    {q s mask w pos : ℕ} (hq : 1 ≤ q) (hstep : 2 * q - 1 ≤ pos)
    (F : Array (BitVec w)) (v : ℕ) :
    linkChainAux code x q s mask w F pos v =
      linkChainAux code x q s mask w
        (setWordOr F v (linkHash w (hashPseudocode code x (pos - q) q s mask)))
        (pos - q) (hashPseudocode code x (pos - q) q s mask) := by
  rw [linkChainAux]
  simp [hq, hstep]

/-- Base equation for `linkChainAux` when `pos < 2 * q - 1`. -/
theorem linkChainAux_base {A : Type*} (code : A → ℕ) (x : Array A)
    {q s mask w pos : ℕ} (hq : 1 ≤ q) (hbase : pos < 2 * q - 1)
    (F : Array (BitVec w)) (v : ℕ) :
    linkChainAux code x q s mask w F pos v = (F, v) := by
  rw [linkChainAux]
  have hnot : ¬ (2 * q - 1 ≤ pos) := by omega
  simp [hq, hnot]

/-- Base equation for `preprocessChainsAux` at `rem = 0`. -/
@[simp]
theorem preprocessChainsAux_zero {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (lastHv : ℕ) :
    preprocessChainsAux code x q s mask w F lastHv 0 = (F, lastHv) := rfl

/-- Step equation for `preprocessChainsAux` at `rem = i + 1`. -/
theorem preprocessChainsAux_succ {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (lastHv i : ℕ) :
    preprocessChainsAux code x q s mask w F lastHv (i + 1) =
      let pos := x.size - (i + 1)
      let v0 := hashPseudocode code x pos q s mask
      let res := linkChainAux code x q s mask w F pos v0
      preprocessChainsAux code x q s mask w res.1 res.2 i := rfl

/-- Base equation for `markFirstQGramsAux` at `rem = 0`. -/
@[simp]
theorem markFirstQGramsAux_zero {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (pos : ℕ) :
    markFirstQGramsAux code x q s mask w F pos 0 = F := rfl

/-- Step equation for `markFirstQGramsAux` at `rem = r + 1`. -/
theorem markFirstQGramsAux_succ {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (pos r : ℕ) :
    markFirstQGramsAux code x q s mask w F pos (r + 1) =
      markFirstQGramsAux code x q s mask w
        (setWordIfZero F (hashPseudocode code x pos q s mask) 1#w) (pos + 1) r := rfl

/-- Explicit stage-composition characterization of `preprocess`. -/
theorem preprocess_eq_mk {A : Type*} (code : A → ℕ) (x : Array A) (q α w : ℕ) :
    preprocess code x q α w =
      let s := bitShift α q
      let mask := filterMask α
      let links := preprocessChainsAux code x q s mask w
        (Array.replicate (2 ^ α) (0#w)) 0 (min (x.size + 1 - q) q)
      let F2 := markFirstQGramsAux code x q s mask w links.1 (q - 1)
        (min (2 * q - 1) x.size - (q - 1))
      ⟨F2, s, mask, links.2⟩ := rfl

/-! ## Filter Array Size Invariants ($O(2^\alpha)$ Space) -/

/-- `linkChainAux` preserves filter array size. -/
@[simp]
theorem size_linkChainAux {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (pos v : ℕ) :
    (linkChainAux code x q s mask w F pos v).1.size = F.size := by
  induction pos using Nat.strongRecOn generalizing F v with
  | ind pos ih =>
    rw [linkChainAux]
    split_ifs with hq hpos
    · rw [ih (pos - q) (by omega), size_setWordOr]
    · rfl
    · rfl

/-- `preprocessChainsAux` preserves filter array size. -/
@[simp]
theorem size_preprocessChainsAux {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (lastHv : ℕ) :
    ∀ rem, (preprocessChainsAux code x q s mask w F lastHv rem).1.size = F.size
  | 0 => rfl
  | rem + 1 => by
    simp only [preprocessChainsAux]
    rw [size_preprocessChainsAux code x q s mask w _ _ rem, size_linkChainAux]

/-- `markFirstQGramsAux` preserves filter array size. -/
@[simp]
theorem size_markFirstQGramsAux {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (pos : ℕ) :
    ∀ rem, (markFirstQGramsAux code x q s mask w F pos rem).size = F.size
  | 0 => rfl
  | rem + 1 => by
    simp only [markFirstQGramsAux]
    rw [size_markFirstQGramsAux code x q s mask w _ (pos + 1) rem, size_setWordIfZero]

/-- `markFirstQGramsUnoptAux` preserves filter array size. -/
@[simp]
theorem size_markFirstQGramsUnoptAux {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (pos : ℕ) :
    ∀ rem, (markFirstQGramsUnoptAux code x q s mask w F pos rem).size = F.size
  | 0 => rfl
  | rem + 1 => by
    simp only [markFirstQGramsUnoptAux]
    rw [size_markFirstQGramsUnoptAux code x q s mask w _ (pos + 1) rem, size_setWordOr]

/-- The filter array returned by `preprocessLinks` has exact length `2 ^ α`. -/
@[simp]
theorem size_preprocessLinks {A : Type*} (code : A → ℕ) (x : Array A) (q α w : ℕ) :
    (preprocessLinks code x q α w).1.size = 2 ^ α := by
  simp [preprocessLinks]

/-- The filter array $F$ returned by `preprocess` has exact length $2^\alpha$ words of width $w$
(`main.tex:134, 276`). -/
@[simp]
theorem size_filter_preprocess {A : Type*} (code : A → ℕ) (x : Array A) (q α w : ℕ) :
    (preprocess code x q α w).filter.size = 2 ^ α := by
  simp [preprocess]

/-- The filter array returned by `preprocessUnopt` has exact length $2^\alpha$. -/
@[simp]
theorem size_filter_preprocessUnopt {A : Type*} (code : A → ℕ) (x : Array A) (q α w : ℕ) :
    (preprocessUnopt code x q α w).filter.size = 2 ^ α := by
  simp [preprocessUnopt]

/-- The shift field of `preprocess` equals `bitShift α q`. -/
@[simp]
theorem shift_preprocess {A : Type*} (code : A → ℕ) (x : Array A) (q α w : ℕ) :
    (preprocess code x q α w).shift = bitShift α q := rfl

/-- The mask field of `preprocess` equals `filterMask α = 2 ^ α - 1`. -/
@[simp]
theorem mask_preprocess {A : Type*} (code : A → ℕ) (x : Array A) (q α w : ℕ) :
    (preprocess code x q α w).mask = filterMask α := rfl

/-! ## Exact Bit Characterization of Chain Linking (Fig. 1, Lines 5–13) -/

private theorem one_bitVec_ne_zero {w : ℕ} (hw : 1 ≤ w) : (1#w : BitVec w) ≠ 0#w := by
  intro h
  have hto := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hto
  have hpow : 1 < 2 ^ w := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw
    omega
  rw [Nat.mod_eq_of_lt hpow] at hto
  omega

private theorem getLsbD_setWordOr {w : ℕ} (F : Array (BitVec w)) (idx : ℕ) (mask : BitVec w)
    (k b : ℕ) (hk : k < F.size) :
    ((setWordOr F idx mask)[k]'(by simpa using hk)).getLsbD b = true ↔
      (F[k]'hk).getLsbD b = true ∨ (k = idx ∧ mask.getLsbD b = true) := by
  rw [getElem_setWordOr]
  split_ifs with hki
  · subst hki
    simp [BitVec.getLsbD_or]
  · simp [hki]

/-- Exact bit characterization of a single chain pass `linkChainAux`: bit `b` at bucket `k` is
set afterwards iff it was already set in `F` or an adjacent pair `(p - q, p)` along
`qGramChainEnds q pos` links into `(k, b)`. -/
theorem getLsbD_linkChainAux_iff {A : Type*} (code : A → ℕ) (x : Array A)
    {q s α w pos : ℕ} (hq : 1 ≤ q) (hw : 1 ≤ w) (hpos : q - 1 ≤ pos)
    (F : Array (BitVec w)) (hF : F.size = 2 ^ α) (k b : ℕ) (hk : k < 2 ^ α) :
    ((linkChainAux code x q s (filterMask α) w F pos
        (hashPseudocode code x pos q s (filterMask α))).1[k]'(by
          rw [size_linkChainAux, hF]; exact hk)).getLsbD b = true ↔
      (F[k]'(hF ▸ hk)).getLsbD b = true ∨
        ∃ p ∈ qGramChainEnds q pos, 2 * q - 1 ≤ p ∧
          hashPseudocode code x p q s (filterMask α) = k ∧
          hashPseudocode code x (p - q) q s (filterMask α) % w = b := by
  induction pos using Nat.strongRecOn generalizing F with
  | ind pos ih =>
    by_cases hstep : 2 * q - 1 ≤ pos
    · simp only [linkChainAux_step code x hq hstep]
      have hF' : (setWordOr F (hashPseudocode code x pos q s (filterMask α))
          (linkHash w (hashPseudocode code x (pos - q) q s (filterMask α)))).size = 2 ^ α := by
        rw [size_setWordOr, hF]
      rw [ih (pos - q) (by omega) (by omega) _ hF']
      rw [getLsbD_setWordOr _ _ _ _ _ (hF ▸ hk), getLsbD_linkHash hw]
      rw [qGramChainEnds_rec hq hstep]
      simp only [decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((hFk | ⟨hk_eq, hb_eq⟩) | ⟨p, hp, hp2, hpk, hpb⟩)
        · exact Or.inl hFk
        · exact Or.inr ⟨pos, Or.inl rfl, hstep, hk_eq.symm, hb_eq.symm⟩
        · exact Or.inr ⟨p, Or.inr hp, hp2, hpk, hpb⟩
      · rintro (hFk | ⟨p, rfl | hp, hp2, hpk, hpb⟩)
        · exact Or.inl (Or.inl hFk)
        · exact Or.inl (Or.inr ⟨hpk.symm, hpb.symm⟩)
        · exact Or.inr ⟨p, hp, hp2, hpk, hpb⟩
    · have hbase : pos < 2 * q - 1 := by omega
      simp only [linkChainAux_base code x hq hbase]
      rw [qGramChainEnds_base hq hpos hbase]
      simp only [List.mem_singleton, exists_eq_left]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨h2, _, _⟩)
        · exact h
        · exact absurd h2 hstep

/-- The second component returned by `linkChainAux` is the hash of the first (leftmost) $q$-gram
in the chain anchored at `pos`, ending at `(q - 1) + (pos - (q - 1)) % q`. -/
theorem snd_linkChainAux {A : Type*} (code : A → ℕ) (x : Array A)
    {q s mask w pos : ℕ} (hq : 1 ≤ q) (hpos : q - 1 ≤ pos) (F : Array (BitVec w)) :
    (linkChainAux code x q s mask w F pos (hashPseudocode code x pos q s mask)).2 =
      hashPseudocode code x ((q - 1) + (pos - (q - 1)) % q) q s mask := by
  induction pos using Nat.strongRecOn generalizing F with
  | ind pos ih =>
    by_cases hstep : 2 * q - 1 ≤ pos
    · rw [linkChainAux_step code x hq hstep]
      rw [ih (pos - q) (by omega) (by omega)]
      have hmod : (pos - q - (q - 1)) % q = (pos - (q - 1)) % q := by
        have hEq : pos - (q - 1) = (pos - q - (q - 1)) + q := by omega
        conv_rhs => rw [hEq, Nat.add_mod_right]
      rw [hmod]
    · have hbase : pos < 2 * q - 1 := by omega
      rw [linkChainAux_base code x hq hbase]
      have hlt : pos - (q - 1) < q := by omega
      rw [Nat.mod_eq_of_lt hlt, show q - 1 + (pos - (q - 1)) = pos by omega]

/-- Exact bit characterization of `preprocessChainsAux` over the final `rem` chains anchored at
`x.size - rem, ..., x.size - 1`. -/
theorem getLsbD_preprocessChainsAux_iff {A : Type*} (code : A → ℕ) (x : Array A)
    {q s α w : ℕ} (hq : 1 ≤ q) (hw : 1 ≤ w)
    (F : Array (BitVec w)) (hF : F.size = 2 ^ α) (lastHv rem : ℕ)
    (hrem : rem ≤ x.size + 1 - q) (hxm : q ≤ x.size) (k b : ℕ) (hk : k < 2 ^ α) :
    ((preprocessChainsAux code x q s (filterMask α) w F lastHv rem).1[k]'(by
        rw [size_preprocessChainsAux, hF]; exact hk)).getLsbD b = true ↔
      (F[k]'(hF ▸ hk)).getLsbD b = true ∨
        ∃ i, 1 ≤ i ∧ i ≤ rem ∧
          ∃ p ∈ qGramChainEnds q (x.size - i), 2 * q - 1 ≤ p ∧
            hashPseudocode code x p q s (filterMask α) = k ∧
            hashPseudocode code x (p - q) q s (filterMask α) % w = b := by
  induction rem generalizing F lastHv with
  | zero =>
    simp only [preprocessChainsAux, Nat.le_zero]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨i, h1, h0, _⟩)
      · exact h
      · omega
  | succ r ih =>
    simp only [preprocessChainsAux]
    have hpos : q - 1 ≤ x.size - (r + 1) := by omega
    have hF' : (linkChainAux code x q s (filterMask α) w F (x.size - (r + 1))
        (hashPseudocode code x (x.size - (r + 1)) q s (filterMask α))).1.size = 2 ^ α := by
      rw [size_linkChainAux, hF]
    rw [ih _ hF' _ (by omega)]
    rw [getLsbD_linkChainAux_iff code x hq hw hpos F hF k b hk]
    constructor
    · rintro ((hFk | ⟨p, hp, hp2, hpk, hpb⟩) | ⟨i, hi1, hir, p, hp, hp2, hpk, hpb⟩)
      · exact Or.inl hFk
      · exact Or.inr ⟨r + 1, by omega, le_rfl, p, hp, hp2, hpk, hpb⟩
      · exact Or.inr ⟨i, hi1, by omega, p, hp, hp2, hpk, hpb⟩
    · rintro (hFk | ⟨i, hi1, hir, p, hp, hp2, hpk, hpb⟩)
      · exact Or.inl (Or.inl hFk)
      · by_cases heq : i = r + 1
        · subst heq
          exact Or.inl (Or.inr ⟨p, hp, hp2, hpk, hpb⟩)
        · exact Or.inr ⟨i, hi1, by omega, p, hp, hp2, hpk, hpb⟩

/-- The second component returned by `preprocessChainsAux` when `1 ≤ rem` is the last hash of
the final chain (`i = 1`, ending at `x.size - 1`). -/
theorem snd_preprocessChainsAux {A : Type*} (code : A → ℕ) (x : Array A)
    {q s mask w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size)
    (F : Array (BitVec w)) (lastHv : ℕ) :
    ∀ rem, 1 ≤ rem →
      (preprocessChainsAux code x q s mask w F lastHv rem).2 =
        hashPseudocode code x ((q - 1) + (x.size - q) % q) q s mask
  | 0, h => by omega
  | 1, _ => by
    simp only [preprocessChainsAux]
    have hpos : q - 1 ≤ x.size - 1 := by omega
    rw [snd_linkChainAux code x hq hpos]
    have hsub : x.size - 1 - (q - 1) = x.size - q := by omega
    rw [hsub]
  | r + 2, _ => by
    rw [preprocessChainsAux]
    exact snd_preprocessChainsAux code x hq hqm _ _ (r + 1) (by omega)

/-- Exact bit characterization of the chain-linking stage `preprocessLinks` (Fig. 1, lines 1–13):
bit `b` of bucket `k < 2 ^ α` is set iff some adjacent non-overlapping $q$-gram pair
`(x[p - 2q + 1 .. p - q], x[p - q + 1 .. p])` in `x` has `h(u₂) = k` and `h(u₁) % w = b`. -/
theorem getLsbD_preprocessLinks_iff {A : Type*} (code : A → ℕ) (x : Array A)
    {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w)
    (k b : ℕ) (hk : k < 2 ^ α) :
    ((preprocessLinks code x q α w).1[k]'(by rw [size_preprocessLinks]; exact hk)).getLsbD b =
        true ↔
      ∃ p, 2 * q - 1 ≤ p ∧ p < x.size ∧
        hashPseudocode code x p q (bitShift α q) (filterMask α) = k ∧
        hashPseudocode code x (p - q) q (bitShift α q) (filterMask α) % w = b := by
  simp only [preprocessLinks]
  have hF0 : (Array.replicate (2 ^ α) (0#w)).size = 2 ^ α := Array.size_replicate
  rw [getLsbD_preprocessChainsAux_iff code x hq hw _ hF0 0 _ (min_le_left _ _) hqm k b hk]
  have hzero : ((Array.replicate (2 ^ α) (0#w))[k]'(by rw [hF0]; exact hk)).getLsbD b = false := by
    simp
  rw [hzero]
  simp only [Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨i, hi1, himin, p, hp, hp2, hpk, hpb⟩
    have hmem := (mem_qGramChainEnds_iff hq _ p).mp hp
    exact ⟨p, hp2, by omega, hpk, hpb⟩
  · rintro ⟨p, hp2, hpx, hpk, hpb⟩
    obtain ⟨i, hi1, himin, hpc⟩ := exists_anchor_of_qGram_pos hq hqm (by omega) hpx
    exact ⟨i, hi1, himin, p, hpc, hp2, hpk, hpb⟩

/-- Exact formula for $H_v = (\mathrm{preprocess}\ \dots).\mathrm{firstChainHash}$
(`main.tex:242, 379-381`): it is the hash of the first $q$-gram in the chain ending at $m - 1$,
namely ending at `(q - 1) + (x.size - q) % q`. -/
theorem firstChainHash_preprocess {A : Type*} (code : A → ℕ) (x : Array A)
    {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) :
    (preprocess code x q α w).firstChainHash =
      hashPseudocode code x ((q - 1) + (x.size - q) % q) q (bitShift α q) (filterMask α) := by
  simp only [preprocess, preprocessLinks]
  exact snd_preprocessChainsAux code x hq hqm _ 0 (min (x.size + 1 - q) q) (by omega)

/-! ## Exact Characterization of First-$q$ Passes (Fig. 1 Lines 14–17 vs Eq. (2)) -/

/-- Exact entry characterization of the optimized first-$q$ pass `markFirstQGramsAux` (Fig. 1,
lines 14–17): already-nonzero buckets are untouched, while zero buckets become `1#w` iff hit by
some position in `[pos, pos + rem)`. -/
theorem getElem_markFirstQGramsAux {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask : ℕ) {w : ℕ} (hw : 1 ≤ w) (F : Array (BitVec w)) (pos rem k : ℕ)
    (hk : k < F.size) :
    (markFirstQGramsAux code x q s mask w F pos rem)[k]'(by
        rw [size_markFirstQGramsAux]; exact hk) =
      if F[k]'hk = 0#w then
        if ∃ p < pos + rem, pos ≤ p ∧ hashPseudocode code x p q s mask = k then 1#w else 0#w
      else F[k]'hk := by
  have h1ne0 : (1#w : BitVec w) ≠ 0#w := one_bitVec_ne_zero hw
  induction rem generalizing F pos with
  | zero =>
    simp only [markFirstQGramsAux, Nat.add_zero]
    split_ifs with h0 hex
    · rcases hex with ⟨p, h1, h2, _⟩; omega
    · exact h0
    · rfl
  | succ r ih =>
    simp only [markFirstQGramsAux]
    have hk' : k < (setWordIfZero F (hashPseudocode code x pos q s mask) 1#w).size := by
      rw [size_setWordIfZero]; exact hk
    rw [ih _ (pos + 1) hk']
    rw [getElem_setWordIfZero]
    by_cases hFk : F[k]'hk = 0#w
    · by_cases hhit : k = hashPseudocode code x pos q s mask
      · subst hhit
        have hex : ∃ p < pos + (r + 1), pos ≤ p ∧
            hashPseudocode code x p q s mask = hashPseudocode code x pos q s mask :=
          ⟨pos, by omega, le_rfl, rfl⟩
        simp [hFk, h1ne0, hex]
      · simp only [hFk, hhit, false_and, ↓reduceIte]
        have heqv : (∃ p < pos + 1 + r, pos + 1 ≤ p ∧ hashPseudocode code x p q s mask = k) ↔
            (∃ p < pos + (r + 1), pos ≤ p ∧ hashPseudocode code x p q s mask = k) := by
          constructor
          · rintro ⟨p, h1, h2, h3⟩; exact ⟨p, by omega, by omega, h3⟩
          · rintro ⟨p, h1, h2, h3⟩
            rcases eq_or_lt_of_le h2 with rfl | hlt
            · exact absurd h3.symm hhit
            · exact ⟨p, by omega, by omega, h3⟩
        simp [heqv]
    · simp [hFk]

/-- Exact entry characterization of the unoptimized Eq. (2) first-$q$ pass
`markFirstQGramsUnoptAux`: ORs `1#w` into bucket `k` iff hit by some position in
`[pos, pos + rem)`. -/
theorem getElem_markFirstQGramsUnoptAux {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask : ℕ) {w : ℕ} (F : Array (BitVec w)) (pos rem k : ℕ) (hk : k < F.size) :
    (markFirstQGramsUnoptAux code x q s mask w F pos rem)[k]'(by
        rw [size_markFirstQGramsUnoptAux]; exact hk) =
      if ∃ p < pos + rem, pos ≤ p ∧ hashPseudocode code x p q s mask = k then
        F[k]'hk ||| 1#w
      else F[k]'hk := by
  induction rem generalizing F pos with
  | zero =>
    simp only [markFirstQGramsUnoptAux, Nat.add_zero]
    split_ifs with hex
    · rcases hex with ⟨p, h1, h2, _⟩; omega
    · rfl
  | succ r ih =>
    simp only [markFirstQGramsUnoptAux]
    have hk' : k < (setWordOr F (hashPseudocode code x pos q s mask) 1#w).size := by
      rw [size_setWordOr]; exact hk
    rw [ih _ (pos + 1) hk', getElem_setWordOr]
    by_cases hhit : k = hashPseudocode code x pos q s mask
    · subst hhit
      have hex : ∃ p < pos + (r + 1), pos ≤ p ∧
          hashPseudocode code x p q s mask = hashPseudocode code x pos q s mask :=
        ⟨pos, by omega, le_rfl, rfl⟩
      simp only [↓reduceIte, hex]
      split_ifs
      · apply BitVec.eq_of_getLsbD_eq
        intro i _
        simp [BitVec.getLsbD_or]
      · rfl
    · have heqv : (∃ p < pos + 1 + r, pos + 1 ≤ p ∧ hashPseudocode code x p q s mask = k) ↔
          (∃ p < pos + (r + 1), pos ≤ p ∧ hashPseudocode code x p q s mask = k) := by
        constructor
        · rintro ⟨p, h1, h2, h3⟩; exact ⟨p, by omega, by omega, h3⟩
        · rintro ⟨p, h1, h2, h3⟩
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact absurd h3.symm hhit
          · exact ⟨p, by omega, by omega, h3⟩
      simp [hhit, heqv]

/-! ## Core Preprocessing Soundness Invariants (Used by `HC` and `SHC`) -/

/-- **Adjacent-link invariant**: for every adjacent non-overlapping $q$-gram pair
`(x[p - 2q + 1 .. p - q], x[p - q + 1 .. p])` in `x` (`2 * q - 1 ≤ p < x.size`), the link bit
$\lambda(h(u_1))$ is set in $F[h(u_2)]$ after `preprocess`. -/
theorem preprocess_adjacent_link {A : Type*} (code : A → ℕ) (x : Array A)
    {q α w p : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w)
    (hp1 : 2 * q - 1 ≤ p) (hp2 : p < x.size) :
    let prep := preprocess code x q α w
    let v₂ := hashPseudocode code x p q prep.shift prep.mask
    let v₁ := hashPseudocode code x (p - q) q prep.shift prep.mask
    (prep.filter.getD v₂ 0#w &&& linkHash w v₁) ≠ 0#w := by
  intro prep v₂ v₁
  have hv₂_lt : v₂ < 2 ^ α := hashPseudocode_lt code x p q (bitShift α q) α
  have hsz : prep.filter.size = 2 ^ α := size_filter_preprocess code x q α w
  have hget : prep.filter.getD v₂ 0#w = prep.filter[v₂]'(hsz ▸ hv₂_lt) := by
    simp [Array.getD, hsz, hv₂_lt]
  rw [hget, and_linkHash_ne_zero_iff hw]
  have hlink_bit :
      ((preprocessLinks code x q α w).1[v₂]'(by rw [size_preprocessLinks]; exact hv₂_lt)).getLsbD
        (v₁ % w) = true := by
    rw [getLsbD_preprocessLinks_iff code x hq hqm hw v₂ (v₁ % w) hv₂_lt]
    exact ⟨p, hp1, hp2, rfl, rfl⟩
  have hlink_ne0 :
      (preprocessLinks code x q α w).1[v₂]'(by rw [size_preprocessLinks]; exact hv₂_lt) ≠ 0#w := by
    intro h0
    have hbit := congrArg (fun t : BitVec w ↦ t.getLsbD (v₁ % w)) h0
    simp only [BitVec.getLsbD_zero] at hbit
    rw [hlink_bit] at hbit
    exact Bool.noConfusion hbit
  have hpres :
      prep.filter[v₂]'(hsz ▸ hv₂_lt) =
        (preprocessLinks code x q α w).1[v₂]'(by rw [size_preprocessLinks]; exact hv₂_lt) := by
    change (markFirstQGramsAux code x q (bitShift α q) (filterMask α) w
      (preprocessLinks code x q α w).1 (q - 1) (min (2 * q - 1) x.size - (q - 1)))[v₂]'(by
        rw [size_markFirstQGramsAux, size_preprocessLinks]; exact hv₂_lt) = _
    rw [getElem_markFirstQGramsAux code x q (bitShift α q) (filterMask α) hw _ _ _ v₂
      (by rw [size_preprocessLinks]; exact hv₂_lt)]
    simp [hlink_ne0]
  rw [hpres]
  exact hlink_bit

/-- **Factor non-emptiness invariant**: every $q$-gram of `x` (`q - 1 ≤ p < x.size`) maps to a
nonzero word in `F` after `preprocess`. -/
theorem preprocess_factor_ne_zero {A : Type*} (code : A → ℕ) (x : Array A)
    {q α w p : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w)
    (hp1 : q - 1 ≤ p) (hp2 : p < x.size) :
    let prep := preprocess code x q α w
    let v := hashPseudocode code x p q prep.shift prep.mask
    prep.filter.getD v 0#w ≠ 0#w := by
  intro prep v
  by_cases hge : 2 * q - 1 ≤ p
  · intro hz
    have hlink := preprocess_adjacent_link code x (α := α) hq hqm hw hge hp2
    dsimp only at hlink
    rw [hz] at hlink
    simp at hlink
  · have hv_lt : v < 2 ^ α := hashPseudocode_lt code x p q (bitShift α q) α
    have hsz : prep.filter.size = 2 ^ α := size_filter_preprocess code x q α w
    have hget : prep.filter.getD v 0#w = prep.filter[v]'(hsz ▸ hv_lt) := by
      simp [Array.getD, hsz, hv_lt]
    rw [hget]
    change (markFirstQGramsAux code x q (bitShift α q) (filterMask α) w
      (preprocessLinks code x q α w).1 (q - 1) (min (2 * q - 1) x.size - (q - 1)))[v]'(by
        rw [size_markFirstQGramsAux, size_preprocessLinks]; exact hv_lt) ≠ 0#w
    rw [getElem_markFirstQGramsAux code x q (bitShift α q) (filterMask α) hw _ _ _ v
      (by rw [size_preprocessLinks]; exact hv_lt)]
    split_ifs with h0 hex
    · exact one_bitVec_ne_zero hw
    · exfalso
      apply hex
      exact ⟨p, by omega, hp1, rfl⟩
    · exact h0

/-! ## Weak Recognition Soundness and Strict-Superset Witness (`main.tex:103`) -/

/-- Every $q$-gram occurring in `x` is weakly recognized by the preprocessed filter `F`
(zero false negatives). -/
theorem weakRecognition_gram_of_factor {A : Type*} (code : A → ℕ) (x : Array A)
    {q α w i : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) (hi : i + q ≤ x.size) :
    WeaklyRecognizesGram (preprocess code x q α w).filter code (bitShift α q) α
      (x.extract i (i + q)).toList := by
  unfold WeaklyRecognizesGram
  have hp1 : q - 1 ≤ i + q - 1 := by omega
  have hp2 : i + q - 1 < x.size := by omega
  have hhash := hashPseudocode_eq_hashRec code x (p := i + q - 1) (q := q)
    (s := bitShift α q) (α := α) (by omega) hp2
  have hstart : i + q - 1 + 1 - q = i := by omega
  have hstop : i + q - 1 + 1 = i + q := by omega
  rw [hstart, hstop] at hhash
  rw [← hhash]
  exact preprocess_factor_ne_zero code x hq hqm hw hp1 hp2

/-- Helper extracting `k` consecutive non-overlapping $q$-grams of `x` starting at `i`. -/
@[expose] def contiguousQGrams {A : Type*} (x : Array A) (q i : ℕ) : ℕ → List (List A)
  | 0 => []
  | k + 1 => (x.extract i (i + q)).toList :: contiguousQGrams x q (i + q) k

/-- Every contiguous chain of adjacent non-overlapping $q$-grams occurring as a factor of `x` is
weakly recognized by the preprocessed filter `F` (`main.tex:103`, Section 3.1). -/
theorem weakRecognition_chain_of_factors {A : Type*} (code : A → ℕ) (x : Array A)
    {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) :
    ∀ k i, i + k * q ≤ x.size →
      WeaklyRecognizesChain (preprocess code x q α w).filter code (bitShift α q) α
        (contiguousQGrams x q i k)
  | 0, _, _ => trivial
  | 1, i, hi => by
    simp only [contiguousQGrams, WeaklyRecognizesChain]
    exact weakRecognition_gram_of_factor code x hq hqm hw (by omega)
  | k + 2, i, hi => by
    simp only [contiguousQGrams, WeaklyRecognizesChain]
    have h2q : 2 * q ≤ (k + 2) * q := Nat.mul_le_mul_right q (by omega)
    have htail : i + q + (k + 1) * q ≤ x.size := by
      have : (k + 2) * q = q + (k + 1) * q := by
        rw [show k + 2 = 1 + (k + 1) by omega, Nat.add_mul, one_mul]
      omega
    refine ⟨?_, weakRecognition_chain_of_factors code x hq hqm hw (k + 1) (i + q) htail⟩
    have hp1 : 2 * q - 1 ≤ i + 2 * q - 1 := by omega
    have hp2 : i + 2 * q - 1 < x.size := by omega
    have hlink := preprocess_adjacent_link code x (α := α) hq hqm hw hp1 hp2
    have h1 := hashPseudocode_eq_hashRec code x (p := i + 2 * q - 1 - q) (q := q)
      (s := bitShift α q) (α := α) (by omega) (by omega)
    have h2 := hashPseudocode_eq_hashRec code x (p := i + 2 * q - 1) (q := q)
      (s := bitShift α q) (α := α) (by omega) hp2
    have hs1 : i + 2 * q - 1 - q + 1 - q = i := by omega
    have he1 : i + 2 * q - 1 - q + 1 = i + q := by omega
    have hs2 : i + 2 * q - 1 + 1 - q = i + q := by omega
    have he2 : i + 2 * q - 1 + 1 = i + q + q := by omega
    rw [hs1, he1] at h1
    rw [hs2, he2] at h2
    simpa only [shift_preprocess, mask_preprocess, h1, h2] using hlink

/-- Weak recognition recognizes a strictly broader language than the exact pattern factors in
general (`main.tex:103`): on pattern `x = #[0, 1]` ($q = 1$, $\alpha = 1$, $w = 4$), the
non-factor `[2]` collides with `[0]` modulo $2^1$ and is weakly recognized despite not occurring
in `x`. -/
theorem weakRecognition_strict_superset :
    let x : Array ℕ := #[0, 1]
    WeaklyRecognizesGram (preprocess id x 1 1 4).filter id (bitShift 1 1) 1 [2] ∧
      ¬ ([2] <:+: x.toList) := by
  constructor
  · have h0 := weakRecognition_gram_of_factor id #[0, 1] (q := 1) (α := 1) (w := 4) (i := 0)
      (by omega) (by decide) (by omega) (by decide)
    have heq : hashRec id (bitShift 1 1) 1 [2] =
        hashRec id (bitShift 1 1) 1 (#[0, 1].extract 0 1).toList := by
      decide
    simpa only [WeaklyRecognizesGram, heq] using h0
  · decide

/-! ## Optimisation 1: Bit-Minimality of Conditional First-$q$ Marking (`main.tex:371-376`) -/

/-- Population count (number of set bits) of a `BitVec w`. -/
@[expose] def bitPopcount {w : ℕ} (v : BitVec w) : ℕ :=
  ((List.range w).filter (fun i ↦ v.getLsbD i)).length

/-- Total number of set bits across all buckets of a filter array `F`. -/
@[expose] def filterTotalBits {w : ℕ} (F : Array (BitVec w)) : ℕ :=
  (F.toList.map bitPopcount).sum

/-- **Optimisation 1 bitwise subset invariant (`main.tex:371-376`)**: every bit set in
`preprocess` (Fig. 1, lines 14–17) is also set in `preprocessUnopt` (Eq. (2)). -/
theorem preprocess_and_unopt_eq {A : Type*} (code : A → ℕ) (x : Array A)
    {q α w k : ℕ} (hw : 1 ≤ w) (hk : k < 2 ^ α) :
    let Fopt := (preprocess code x q α w).filter
    let Funopt := (preprocessUnopt code x q α w).filter
    (Fopt[k]'(by rw [size_filter_preprocess]; exact hk) &&&
      Funopt[k]'(by rw [size_filter_preprocessUnopt]; exact hk)) =
      Fopt[k]'(by rw [size_filter_preprocess]; exact hk) := by
  intro Fopt Funopt
  have hFl : (preprocessLinks code x q α w).1.size = 2 ^ α := size_preprocessLinks code x q α w
  have hopt := getElem_markFirstQGramsAux code x q (bitShift α q) (filterMask α) hw
    (preprocessLinks code x q α w).1 (q - 1) (min (2 * q - 1) x.size - (q - 1)) k (hFl ▸ hk)
  have hunopt := getElem_markFirstQGramsUnoptAux code x q (bitShift α q) (filterMask α)
    (preprocessLinks code x q α w).1 (q - 1) (min (2 * q - 1) x.size - (q - 1)) k (hFl ▸ hk)
  change (markFirstQGramsAux code x q (bitShift α q) (filterMask α) w
      (preprocessLinks code x q α w).1 (q - 1) (min (2 * q - 1) x.size - (q - 1)))[k]'(by
        rw [size_markFirstQGramsAux, hFl]; exact hk) &&&
    (markFirstQGramsUnoptAux code x q (bitShift α q) (filterMask α) w
      (preprocessLinks code x q α w).1 (q - 1) (min (2 * q - 1) x.size - (q - 1)))[k]'(by
        rw [size_markFirstQGramsUnoptAux, hFl]; exact hk) =
    (markFirstQGramsAux code x q (bitShift α q) (filterMask α) w
      (preprocessLinks code x q α w).1 (q - 1) (min (2 * q - 1) x.size - (q - 1)))[k]'(by
        rw [size_markFirstQGramsAux, hFl]; exact hk)
  rw [hopt, hunopt]
  split_ifs with h0 hex
  · apply BitVec.eq_of_getLsbD_eq; intro i _; simp [h0]
  · apply BitVec.eq_of_getLsbD_eq; intro i _; simp
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases ((preprocessLinks code x q α w).1[k]'(hFl ▸ hk)).getLsbD i <;> simp
  · apply BitVec.eq_of_getLsbD_eq; intro i _; simp

/-- **Optimisation 1 non-emptiness preservation (`main.tex:374`)**: `preprocess` and
`preprocessUnopt` have the exact same set of non-empty buckets. -/
theorem preprocess_ne_zero_iff_unopt {A : Type*} (code : A → ℕ) (x : Array A)
    {q α w k : ℕ} (hw : 1 ≤ w) (hk : k < 2 ^ α) :
    (preprocess code x q α w).filter[k]'(by rw [size_filter_preprocess]; exact hk) ≠ 0#w ↔
      (preprocessUnopt code x q α w).filter[k]'(by rw [size_filter_preprocessUnopt]; exact hk) ≠
        0#w := by
  have hFl : (preprocessLinks code x q α w).1.size = 2 ^ α := size_preprocessLinks code x q α w
  have hopt := getElem_markFirstQGramsAux code x q (bitShift α q) (filterMask α) hw
    (preprocessLinks code x q α w).1 (q - 1) (min (2 * q - 1) x.size - (q - 1)) k (hFl ▸ hk)
  have hunopt := getElem_markFirstQGramsUnoptAux code x q (bitShift α q) (filterMask α)
    (preprocessLinks code x q α w).1 (q - 1) (min (2 * q - 1) x.size - (q - 1)) k (hFl ▸ hk)
  change (markFirstQGramsAux code x q (bitShift α q) (filterMask α) w
      (preprocessLinks code x q α w).1 (q - 1) (min (2 * q - 1) x.size - (q - 1)))[k]'(by
        rw [size_markFirstQGramsAux, hFl]; exact hk) ≠ 0#w ↔
    (markFirstQGramsUnoptAux code x q (bitShift α q) (filterMask α) w
      (preprocessLinks code x q α w).1 (q - 1) (min (2 * q - 1) x.size - (q - 1)))[k]'(by
        rw [size_markFirstQGramsUnoptAux, hFl]; exact hk) ≠ 0#w
  rw [hopt, hunopt]
  split_ifs with h0 hex
  · simp [h0]
  · simp [h0]
  · exact ⟨fun _ ↦ or_ne_zero_of_left h0, fun _ ↦ h0⟩
  · rfl

private theorem bitPopcount_le_of_and_eq {w : ℕ} {a b : BitVec w} (h : (a &&& b) = a) :
    bitPopcount a ≤ bitPopcount b := by
  unfold bitPopcount
  have hsub : ∀ l : List ℕ, (l.filter (fun i ↦ a.getLsbD i)).length ≤
      (l.filter (fun i ↦ b.getLsbD i)).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      have himp : a.getLsbD x = true → b.getLsbD x = true := by
        intro ha
        have hbit := congrArg (fun t : BitVec w ↦ t.getLsbD x) h
        simp only [BitVec.getLsbD_and, ha, Bool.true_and] at hbit
        exact hbit
      cases ha : a.getLsbD x
      · cases hb : b.getLsbD x
        · simp [ih]
        · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
      · have hb := himp ha
        simp [hb, ih]
  exact hsub (List.range w)

/-- **Optimisation 1 total-bit minimality (`main.tex:376`)**: the total number of set bits in
`preprocess` is at most that of `preprocessUnopt`. -/
theorem preprocess_totalBits_le_unopt {A : Type*} (code : A → ℕ) (x : Array A)
    {q α w : ℕ} (hw : 1 ≤ w) :
    filterTotalBits (preprocess code x q α w).filter ≤
      filterTotalBits (preprocessUnopt code x q α w).filter := by
  unfold filterTotalBits
  have hlen1 : (preprocess code x q α w).filter.toList.length = 2 ^ α := by
    simp [size_filter_preprocess]
  have hlen2 : (preprocessUnopt code x q α w).filter.toList.length = 2 ^ α := by
    simp [size_filter_preprocessUnopt]
  suffices hsum : ∀ (l₁ l₂ : List (BitVec w)), l₁.length = l₂.length →
      (∀ (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length),
        bitPopcount (l₁[i]'h1) ≤ bitPopcount (l₂[i]'h2)) →
      (l₁.map bitPopcount).sum ≤ (l₂.map bitPopcount).sum by
    apply hsum _ _ (by rw [hlen1, hlen2])
    intro i h1 h2
    have hi : i < 2 ^ α := hlen1 ▸ h1
    simpa only [Array.getElem_toList] using
      bitPopcount_le_of_and_eq (preprocess_and_unopt_eq code x (q := q) hw hi)
  intro l₁ l₂ hlen hle
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.map_cons, List.sum_cons]
      have h0 : bitPopcount a ≤ bitPopcount b := hle 0 (by simp) (by simp)
      have hrest := ih bs (by simpa using hlen)
        (fun i h1 h2 ↦ hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      omega

/-- Every chain weakly recognized by `preprocess` is also weakly recognized by `preprocessUnopt`
(Optimisation 1 never increases false positives). -/
theorem weakRecognition_chain_opt_imp_unopt {A : Type*} (code : A → ℕ) (x : Array A)
    {q α w : ℕ} (hw : 1 ≤ w) (chain : List (List A))
    (h : WeaklyRecognizesChain (preprocess code x q α w).filter code (bitShift α q) α chain) :
    WeaklyRecognizesChain (preprocessUnopt code x q α w).filter code (bitShift α q) α chain := by
  induction chain with
  | nil => trivial
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [WeaklyRecognizesChain, WeaklyRecognizesGram] at h ⊢
      have hlt : hashRec code (bitShift α q) α u < 2 ^ α := hashRec_lt code (bitShift α q) α u
      have hsz1 : (preprocess code x q α w).filter.size = 2 ^ α :=
        size_filter_preprocess code x q α w
      have hsz2 : (preprocessUnopt code x q α w).filter.size = 2 ^ α :=
        size_filter_preprocessUnopt code x q α w
      have hget1 : (preprocess code x q α w).filter.getD (hashRec code (bitShift α q) α u) 0#w =
          (preprocess code x q α w).filter[hashRec code (bitShift α q) α u]'(hsz1 ▸ hlt) := by
        simp [Array.getD, hsz1, hlt]
      have hget2 :
          (preprocessUnopt code x q α w).filter.getD (hashRec code (bitShift α q) α u) 0#w =
          (preprocessUnopt code x q α w).filter[hashRec code (bitShift α q) α u]'(hsz2 ▸ hlt) := by
        simp [Array.getD, hsz2, hlt]
      rw [hget1] at h
      rw [hget2]
      exact (preprocess_ne_zero_iff_unopt code x hw hlt).mp h
    | cons u₂ tl =>
      simp only [WeaklyRecognizesChain] at h ⊢
      refine ⟨?_, ih h.2⟩
      have hlt : hashRec code (bitShift α q) α u₂ < 2 ^ α := hashRec_lt code (bitShift α q) α u₂
      have hsz1 : (preprocess code x q α w).filter.size = 2 ^ α :=
        size_filter_preprocess code x q α w
      have hsz2 : (preprocessUnopt code x q α w).filter.size = 2 ^ α :=
        size_filter_preprocessUnopt code x q α w
      have hget1 : (preprocess code x q α w).filter.getD (hashRec code (bitShift α q) α u₂) 0#w =
          (preprocess code x q α w).filter[hashRec code (bitShift α q) α u₂]'(hsz1 ▸ hlt) := by
        simp [Array.getD, hsz1, hlt]
      have hget2 :
          (preprocessUnopt code x q α w).filter.getD (hashRec code (bitShift α q) α u₂) 0#w =
          (preprocessUnopt code x q α w).filter[hashRec code (bitShift α q) α u₂]'(hsz2 ▸ hlt) := by
        simp [Array.getD, hsz2, hlt]
      have h1 := h.1
      rw [hget1] at h1
      rw [hget2]
      rw [and_linkHash_ne_zero_iff hw] at h1 ⊢
      have hand := preprocess_and_unopt_eq code x (q := q) hw hlt
      have hbit := congrArg (fun t : BitVec w ↦
        t.getLsbD (hashRec code (bitShift α q) α u % w)) hand
      simp only [BitVec.getLsbD_and, h1, Bool.true_and] at hbit
      exact hbit

/-- **Optimisation 1 strict-improvement witness (`main.tex:371-376`)**: on pattern `x = #[1, 2, 1]`
with `q = 1, α = 2, w = 4`, `preprocess` sets strictly fewer bits than `preprocessUnopt` (2 vs 3)
and rejects the non-factor pair `[0, 1]` that `preprocessUnopt` falsely accepts. -/
theorem optimisation1_strict_improvement :
    let x : Array ℕ := #[1, 2, 1]
    filterTotalBits (preprocess id x 1 2 4).filter <
        filterTotalBits (preprocessUnopt id x 1 2 4).filter ∧
      ¬ WeaklyRecognizesChain (preprocess id x 1 2 4).filter id (bitShift 2 1) 2 [[0], [1]] ∧
      WeaklyRecognizesChain (preprocessUnopt id x 1 2 4).filter id (bitShift 2 1) 2 [[0], [1]] := by
  intro x
  have hshift : bitShift 2 1 = 2 := by decide
  have hmask : filterMask 2 = 3 := by decide
  have hlinks : preprocessLinks id x 1 2 4 =
      (#[0#4, 4#4, 2#4, 0#4], 1) := by
    simp only [preprocessLinks, hshift, hmask, x]
    have hmin : min ((#[1, 2, 1] : Array ℕ).size + 1 - 1) 1 = 1 := by decide
    rw [hmin]
    simp only [preprocessChainsAux]
    rw [linkChainAux_step id #[1, 2, 1] (by omega) (by decide)]
    rw [linkChainAux_step id #[1, 2, 1] (by omega) (by decide)]
    rw [linkChainAux_base id #[1, 2, 1] (by omega) (by decide)]
    decide
  have hopt : (preprocess id x 1 2 4).filter = #[0#4, 4#4, 2#4, 0#4] := by
    simp only [preprocess, hlinks, x]
    decide
  have hunopt : (preprocessUnopt id x 1 2 4).filter = #[0#4, 5#4, 2#4, 0#4] := by
    simp only [preprocessUnopt, hlinks, x]
    decide
  rw [hopt, hunopt]
  refine ⟨by decide, ?_, ?_⟩
  · simp only [WeaklyRecognizesChain, WeaklyRecognizesGram]
    decide
  · simp only [WeaklyRecognizesChain, WeaklyRecognizesGram]
    decide

end Papers.arxiv_2310_15711
