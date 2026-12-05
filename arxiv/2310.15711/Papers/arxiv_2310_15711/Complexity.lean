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

public import Papers.arxiv_2310_15711.Search
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Tactic.Linarith

/-!
# Worst-Case Time and Space Complexity of `Preprocessing`, `HC`, and `SHC` (`arXiv:2310.15711`)

Defines `TimeM ℕ`-instrumented implementations (`preprocessT`, `hcSearchPhaseT`, `hcSearchT`,
`shcSearchPhaseT`, `shcSearchT`) charging explicit unit ticks for filter initialization, character
reads, hash masking, bit lookups, verification comparisons, and sentinel copying, verifies exact
return-value equivalence with their pure counterparts, and proves explicit worst-case time and
additional-space bounds matching all complexity claims of the paper (`main.tex:89, 259, 276`).

## Main definitions

* `Papers.arxiv_2310_15711.hashPseudocodeT`, `preprocessT`, `verifyMatchT`, `hcScanChainT`,
  `hcSearchPhaseT`, `hcSearchT`, `shcFastSkipT`, `shcSearchPhaseT`, `shcSearchT`: `TimeM ℕ`-timed
  computations matching `hashPseudocode`, `preprocess`, `hcSearch`, and `shcSearch`.

## Main results

* `Papers.arxiv_2310_15711.ret_preprocessT`, `ret_hcSearchT`, `ret_shcSearchT`: exact
  behavioral equivalence between the `TimeM ℕ`-timed and pure algorithms.
* `Papers.arxiv_2310_15711.time_preprocessT_le`,
  `Papers.arxiv_2310_15711.time_preprocessT_le_linear`: preprocessing takes at most
  `2 ^ α + (m + 1) * (q + 2) ≤ 2 ^ α + 6 * m * q` ticks ($O(m \cdot q)$ hashing work plus
  $O(2^\alpha)$ filter zero-initialization, `main.tex:259`).
* `Papers.arxiv_2310_15711.space_preprocess`: additional filter space is exactly `2 ^ α`
  words of width `w` ($O(2^\alpha)$ additional space, `main.tex:276`).
* `Papers.arxiv_2310_15711.hcSearchPhaseT_spec`,
  `Papers.arxiv_2310_15711.time_hcSearchPhaseT_le_mul`: the `HC` searching phase takes at most
  `(n + 1 - m) * (4 * m) ≤ 4 * n * m` ticks ($O(nm)$ worst-case complexity, `main.tex:89, 276`).
* `Papers.arxiv_2310_15711.time_shcSearchPhaseT_le_mul`: the `SHC` searching phase (including
  the $m$-character sentinel copy and fast skip loop) takes at most `11 * n * m` ticks whenever
  `1 ≤ q ≤ m ≤ n` ($O(nm)$ worst-case complexity, `main.tex:89, 276, 383-388`).
-/

public section

namespace Papers.arxiv_2310_15711

open Cslib.Algorithms.Lean

/-! ## `TimeM ℕ`-Instrumented Definitions (`main.tex:89, 259, 276`) -/

/-- Timed character-by-character hash accumulation: charges 1 tick per character read. -/
@[expose] def hashLoopAuxT {A : Type*} (code : A → ℕ) (x : Array A) (s : ℕ) :
    ℕ → ℕ → ℕ → TimeM ℕ ℕ
  | acc, _, 0 => pure acc
  | acc, pos, rem + 1 => do
    TimeM.tick 1
    let ch := (x[pos]?.map code).getD 0
    hashLoopAuxT code x s ((acc <<< s) + ch) (pos - 1) rem

/-- Timed `Hash(x, p, q, s, F')`: `q` ticks for character reads plus 1 tick for masking. -/
@[expose] def hashPseudocodeT {A : Type*} (code : A → ℕ) (x : Array A)
    (p q s mask : ℕ) : TimeM ℕ ℕ := do
  let raw ← hashLoopAuxT code x s 0 p q
  TimeM.tick 1
  pure (raw &&& mask)

/-- Timed chain-linking inner loop (Fig. 1, lines 8–12): charges `hashPseudocodeT` plus 1 tick
per `LinkHash`/OR filter update. -/
@[expose] def linkChainAuxT {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (pos v : ℕ) :
    TimeM ℕ (Array (BitVec w) × ℕ) :=
  if _hq : 1 ≤ q then
    if 2 * q - 1 ≤ pos then do
      let nextPos := pos - q
      let vNext ← hashPseudocodeT code x nextPos q s mask
      TimeM.tick 1
      let F' := setWordOr F v (linkHash w vNext)
      linkChainAuxT code x q s mask w F' nextPos vNext
    else
      pure (F, v)
  else
    pure (F, v)
termination_by pos

/-- Timed outer chain-linking loop (Fig. 1, lines 5–13). -/
@[expose] def preprocessChainsAuxT {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (lastHv : ℕ) :
    ℕ → TimeM ℕ (Array (BitVec w) × ℕ)
  | 0 => pure (F, lastHv)
  | i + 1 => do
    let pos := x.size - (i + 1)
    let v0 ← hashPseudocodeT code x pos q s mask
    let (F', hv) ← linkChainAuxT code x q s mask w F pos v0
    preprocessChainsAuxT code x q s mask w F' hv i

/-- Timed first-$q$ pass (Fig. 1, lines 14–17). -/
@[expose] def markFirstQGramsAuxT {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (pos : ℕ) :
    ℕ → TimeM ℕ (Array (BitVec w))
  | 0 => pure F
  | rem + 1 => do
    let v ← hashPseudocodeT code x pos q s mask
    TimeM.tick 1
    let F' := setWordIfZero F v 1#w
    markFirstQGramsAuxT code x q s mask w F' (pos + 1) rem

/-- Timed `Preprocessing(x, m, q, α)` (Fig. 1): charges `2 ^ α` ticks for zero-initializing
`F`, plus all chain-linking and first-$q$ hashing/update costs. -/
@[expose] def preprocessT {A : Type*} (code : A → ℕ) (x : Array A)
    (q α w : ℕ) : TimeM ℕ (Preprocessed w) := do
  let s := bitShift α q
  let mask := filterMask α
  TimeM.tick (2 ^ α)
  let F0 := Array.replicate (2 ^ α) (0#w)
  let numChains := min (x.size + 1 - q) q
  let (F1, hv) ← preprocessChainsAuxT code x q s mask w F0 0 numChains
  let firstCount := min (2 * q - 1) x.size - (q - 1)
  let F2 ← markFirstQGramsAuxT code x q s mask w F1 (q - 1) firstCount
  pure ⟨F2, s, mask, hv⟩

/-- Timed naive pattern verification `y[p..p+m-1] = x`, charging 1 tick per character
comparison. -/
@[expose] def verifyMatchAuxT {A : Type*} [DecidableEq A] (x y : Array A) (p : ℕ) :
    ℕ → TimeM ℕ Bool
  | 0 => pure true
  | k + 1 => do
    TimeM.tick 1
    if y[p + k]? == x[k]? then
      verifyMatchAuxT x y p k
    else
      pure false

/-- Timed full pattern verification at window start `p`. -/
@[expose] def verifyMatchT {A : Type*} [DecidableEq A] (x y : Array A) (p : ℕ) :
    TimeM ℕ Bool :=
  verifyMatchAuxT x y p x.size

/-- Timed backward chain scan `hcScanChain`, charging `hashPseudocodeT` plus 1 tick per link
test and bucket lookup. -/
@[expose] def hcScanChainT {A : Type*} (code : A → ℕ) (y : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (i j v : ℕ) (z : BitVec w) :
    TimeM ℕ ScanOutcome :=
  if _hq : 1 ≤ q then
    if _h : i ≤ j ∧ q ≤ j then do
      let j' := j - q
      let v' ← hashPseudocodeT code y j' q s mask
      TimeM.tick 1
      if (z &&& linkHash w v') == 0#w then
        pure (.broken j')
      else
        let z' := F.getD v' 0#w
        hcScanChainT code y q s mask w F i j' v' z'
    else
      pure (.completed v)
  else
    pure (.completed v)
termination_by j

/-- Timed `HC` search loop (Fig. 2, lines 3–18). -/
@[expose] def hcLoopT {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) (q w : ℕ) (prep : Preprocessed w) (j : ℕ) : TimeM ℕ (List ℕ) :=
  if _hq : 1 ≤ q ∧ q ≤ x.size then
    if _hj : j < y.size then do
      let v ← hashPseudocodeT code y j q prep.shift prep.mask
      TimeM.tick 1
      let z := prep.filter.getD v 0#w
      if z == 0#w then
        hcLoopT code x y q w prep (j + x.size - q + 1)
      else
        let i := j + 2 * q - x.size
        let outcome ← hcScanChainT code y q prep.shift prep.mask w prep.filter i j v z
        match outcome with
        | .broken jBroken =>
          let jNext := jBroken + x.size - q + 1
          if _hprog : j < jNext then
            hcLoopT code x y q w prep jNext
          else pure []
        | .completed vEnd => do
          let jReset := i - q
          let p := jReset + 1 - q
          let jNext := jReset + x.size - q + 1
          let isMatch ←
            if vEnd == prep.firstChainHash then
              verifyMatchT x y p
            else pure false
          let rest ←
            if _hprog : j < jNext then
              hcLoopT code x y q w prep jNext
            else pure []
          pure (if isMatch then p :: rest else rest)
    else pure []
  else pure []
termination_by y.size - j

/-- Timed `HC` searching phase (excluding preprocessing), corresponding to the $O(nm)$
searching-phase bound (`main.tex:276`). -/
@[expose] def hcSearchPhaseT {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) (q w : ℕ) (prep : Preprocessed w) : TimeM ℕ (List ℕ) :=
  if 1 ≤ q ∧ q ≤ x.size then
    hcLoopT code x y q w prep (x.size - 1)
  else pure []

/-- Timed end-to-end `HC` algorithm (preprocessing + searching phase). -/
@[expose] def hcSearchT {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) (q α w : ℕ) : TimeM ℕ (List ℕ) :=
  if 1 ≤ q ∧ q ≤ x.size then do
    let prep ← preprocessT code x q α w
    hcSearchPhaseT code x y q w prep
  else pure []

/-- Timed fast sentinel skip loop of `SHC` (Fig. 2, lines 6–7). -/
@[expose] def shcFastSkipT {A : Type*} (code : A → ℕ) (ySent : Array A)
    (m q s mask w : ℕ) (F : Array (BitVec w)) (j : ℕ) : TimeM ℕ ℕ :=
  if _hq : 1 ≤ q ∧ q ≤ m then
    if _hj : j < ySent.size then do
      let v ← hashPseudocodeT code ySent j q s mask
      TimeM.tick 1
      if F.getD v 0#w == 0#w then
        shcFastSkipT code ySent m q s mask w F (j + m - q + 1)
      else pure j
    else pure j
  else pure j
termination_by ySent.size - j

/-- Timed `SHC` search loop (Fig. 2, lines 5–22). -/
@[expose] def shcLoopT {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x ySent : Array A) (n q w : ℕ) (prep : Preprocessed w) (j : ℕ) : TimeM ℕ (List ℕ) :=
  if _hq : 1 ≤ q ∧ q ≤ x.size then
    if _hj : j < n then do
      let j1 ← shcFastSkipT code ySent x.size q prep.shift prep.mask w prep.filter j
      if _hj1 : j1 < n then do
        let v ← hashPseudocodeT code ySent j1 q prep.shift prep.mask
        TimeM.tick 1
        let z := prep.filter.getD v 0#w
        let i := j1 + 2 * q - x.size
        let outcome ← hcScanChainT code ySent q prep.shift prep.mask w prep.filter i j1 v z
        match outcome with
        | .broken jBroken =>
          let jNext := jBroken + x.size - q + 1
          if _hprog : j < jNext then
            shcLoopT code x ySent n q w prep jNext
          else pure []
        | .completed vEnd => do
          let jReset := i - q
          let p := jReset + 1 - q
          let jNext := jReset + x.size - q + 1
          let isMatch ←
            if vEnd == prep.firstChainHash then
              verifyMatchT x ySent p
            else pure false
          let rest ←
            if _hprog : j < jNext then
              shcLoopT code x ySent n q w prep jNext
            else pure []
          pure (if isMatch then p :: rest else rest)
      else pure []
    else pure []
  else pure []
termination_by n - j

/-- Timed `SHC` searching phase (sentinel copy of `x.size` ticks + `shcLoopT`). -/
@[expose] def shcSearchPhaseT {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) (q w : ℕ) (prep : Preprocessed w) : TimeM ℕ (List ℕ) :=
  if 1 ≤ q ∧ q ≤ x.size then do
    TimeM.tick x.size
    let ySent := y ++ x
    shcLoopT code x ySent y.size q w prep (x.size - 1)
  else pure []

/-- Timed end-to-end `SHC` algorithm (preprocessing + sentinel search phase). -/
@[expose] def shcSearchT {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) (q α w : ℕ) : TimeM ℕ (List ℕ) :=
  if 1 ≤ q ∧ q ≤ x.size then do
    let prep ← preprocessT code x q α w
    shcSearchPhaseT code x y q w prep
  else pure []

/-! ## Hashing Cost (`main.tex:259`: $O(q)$ per $q$-gram) -/

/-- `hashLoopAuxT` returns `hashLoopAux` and takes exactly `rem` character-read ticks. -/
theorem hashLoopAuxT_spec {A : Type*} (code : A → ℕ) (x : Array A) (s : ℕ) :
    ∀ (rem acc pos : ℕ),
      (hashLoopAuxT code x s acc pos rem).ret = hashLoopAux code x s acc pos rem ∧
      (hashLoopAuxT code x s acc pos rem).time = rem
  | 0, acc, pos => ⟨rfl, rfl⟩
  | rem + 1, acc, pos => by
    obtain ⟨hret, htime⟩ := hashLoopAuxT_spec code x s rem
      ((acc <<< s) + (x[pos]?.map code).getD 0) (pos - 1)
    refine ⟨?_, ?_⟩
    · rw [hashLoopAux_succ]
      simpa only [hashLoopAuxT, TimeM.ret_bind] using hret
    · simp only [hashLoopAuxT, TimeM.time_bind, TimeM.time_tick, htime]
      omega

/-- `hashPseudocodeT` returns `hashPseudocode` and takes exactly `q + 1` ticks ($O(q)$). -/
theorem hashPseudocodeT_spec {A : Type*} (code : A → ℕ) (x : Array A) (p q s mask : ℕ) :
    (hashPseudocodeT code x p q s mask).ret = hashPseudocode code x p q s mask ∧
    (hashPseudocodeT code x p q s mask).time = q + 1 := by
  obtain ⟨hret, htime⟩ := hashLoopAuxT_spec code x s q 0 p
  refine ⟨?_, ?_⟩
  · rw [hashPseudocode_eq_and]
    simp [hashPseudocodeT, hret]
  · simp [hashPseudocodeT, htime]

/-! ## Preprocessing Time & Space Complexity (`main.tex:259, 276`) -/

/-- `linkChainAuxT` returns `linkChainAux` and takes `((qGramChainEnds q pos).length - 1) * (q + 2)`
ticks along the chain anchored at `pos`. -/
theorem linkChainAuxT_spec {A : Type*} (code : A → ℕ) (x : Array A)
    {q w : ℕ} (s mask : ℕ) (hq : 1 ≤ q) (F : Array (BitVec w)) (pos v : ℕ) (hpos : q - 1 ≤ pos) :
    (linkChainAuxT code x q s mask w F pos v).ret = linkChainAux code x q s mask w F pos v ∧
    (linkChainAuxT code x q s mask w F pos v).time =
      ((qGramChainEnds q pos).length - 1) * (q + 2) := by
  induction pos using Nat.strongRecOn generalizing F v with
  | ind pos ih =>
    rw [linkChainAuxT]
    by_cases hstep : 2 * q - 1 ≤ pos
    · rw [linkChainAux_step code x hq hstep]
      simp only [hq, ↓reduceDIte, hstep, ↓reduceIte]
      obtain ⟨hhr, hht⟩ := hashPseudocodeT_spec code x (pos - q) q s mask
      obtain ⟨hrec_r, hrec_t⟩ := ih (pos - q) (by omega)
        (setWordOr F v (linkHash w (hashPseudocode code x (pos - q) q s mask)))
        (hashPseudocode code x (pos - q) q s mask) (by omega)
      have hlen_rec : (qGramChainEnds q pos).length = (qGramChainEnds q (pos - q)).length + 1 := by
        rw [qGramChainEnds_rec hq hstep, List.length_cons]
      have hlen_pos : 1 ≤ (qGramChainEnds q (pos - q)).length := by
        rw [length_qGramChainEnds hq]
        exact Nat.div_pos (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · simp only [TimeM.ret_bind, hhr]
        exact hrec_r
      · simp only [TimeM.time_bind, TimeM.time_tick, hhr, hht, hrec_t, hlen_rec]
        have hsub1 : (qGramChainEnds q (pos - q)).length + 1 - 1 =
            (qGramChainEnds q (pos - q)).length := by omega
        have hsub2 : (qGramChainEnds q (pos - q)).length =
            ((qGramChainEnds q (pos - q)).length - 1) + 1 := by omega
        rw [hsub1]
        conv_rhs => rw [hsub2, Nat.add_mul, one_mul]
        omega
    · have hbase : pos < 2 * q - 1 := by omega
      rw [linkChainAux_base code x hq hbase]
      simp only [hq, ↓reduceDIte, hstep, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      rw [qGramChainEnds_base hq hpos hbase]
      simp

/-- `preprocessChainsAuxT` returns `preprocessChainsAux` and takes time bounded by the sum of
chain lengths times `q + 2`. -/
theorem preprocessChainsAuxT_spec {A : Type*} (code : A → ℕ) (x : Array A)
    {q w : ℕ} (s mask : ℕ) (hq : 1 ≤ q) (hqm : q ≤ x.size) (F : Array (BitVec w)) (lastHv : ℕ) :
    ∀ rem, rem ≤ x.size + 1 - q →
      (preprocessChainsAuxT code x q s mask w F lastHv rem).ret =
        preprocessChainsAux code x q s mask w F lastHv rem ∧
      (preprocessChainsAuxT code x q s mask w F lastHv rem).time ≤
        (((List.range rem).map (fun t ↦ qGramChainEnds q (x.size - (rem - t)))).flatten.length) *
          (q + 2)
  | 0, _ => by
    simp [preprocessChainsAuxT]
  | r + 1, hrem => by
    have hpos : q - 1 ≤ x.size - (r + 1) := by omega
    obtain ⟨hhr, hht⟩ := hashPseudocodeT_spec code x (x.size - (r + 1)) q s mask
    obtain ⟨hcr, hct⟩ := linkChainAuxT_spec code x s mask hq F (x.size - (r + 1))
      (hashPseudocode code x (x.size - (r + 1)) q s mask) hpos
    obtain ⟨hrr, hrt⟩ := preprocessChainsAuxT_spec code x s mask hq hqm
      (linkChainAux code x q s mask w F (x.size - (r + 1))
        (hashPseudocode code x (x.size - (r + 1)) q s mask)).1
      (linkChainAux code x q s mask w F (x.size - (r + 1))
        (hashPseudocode code x (x.size - (r + 1)) q s mask)).2
      r (by omega)
    refine ⟨?_, ?_⟩
    · rw [preprocessChainsAux_succ]
      simp only [preprocessChainsAuxT, TimeM.ret_bind, hhr, hcr]
      exact hrr
    · simp only [preprocessChainsAuxT, TimeM.time_bind, hhr, hht, hcr, hct]
      have hlen_split :
          ((List.range (r + 1)).map
              (fun t ↦ qGramChainEnds q (x.size - (r + 1 - t)))).flatten.length =
            (qGramChainEnds q (x.size - (r + 1))).length +
            ((List.range r).map (fun t ↦ qGramChainEnds q (x.size - (r - t)))).flatten.length := by
        rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.length_append,
          Nat.sub_zero, List.map_map]
        congr 3
        apply List.map_congr_left
        intro t _
        have : r + 1 - (t + 1) = r - t := by omega
        simp [Function.comp, this]
      have hlen_pos : 1 ≤ (qGramChainEnds q (x.size - (r + 1))).length := by
        rw [length_qGramChainEnds hq]
        exact Nat.div_pos (by omega) (by omega)
      have hchain_le :
          q + 1 + ((qGramChainEnds q (x.size - (r + 1))).length - 1) * (q + 2) ≤
            (qGramChainEnds q (x.size - (r + 1))).length * (q + 2) := by
        have h1 : (qGramChainEnds q (x.size - (r + 1))).length =
            ((qGramChainEnds q (x.size - (r + 1))).length - 1) + 1 := by omega
        conv_rhs => rw [h1, Nat.add_mul, one_mul]
        omega
      rw [hlen_split, Nat.add_mul]
      omega

/-- `markFirstQGramsAuxT` returns `markFirstQGramsAux` and takes `rem * (q + 2)` ticks. -/
theorem markFirstQGramsAuxT_spec {A : Type*} (code : A → ℕ) (x : Array A)
    (q s mask w : ℕ) (F : Array (BitVec w)) (pos : ℕ) :
    ∀ rem,
      (markFirstQGramsAuxT code x q s mask w F pos rem).ret =
        markFirstQGramsAux code x q s mask w F pos rem ∧
      (markFirstQGramsAuxT code x q s mask w F pos rem).time = rem * (q + 2)
  | 0 => by simp [markFirstQGramsAuxT]
  | r + 1 => by
    obtain ⟨hhr, hht⟩ := hashPseudocodeT_spec code x pos q s mask
    obtain ⟨hrr, hrt⟩ := markFirstQGramsAuxT_spec code x q s mask w
      (setWordIfZero F (hashPseudocode code x pos q s mask) 1#w) (pos + 1) r
    refine ⟨?_, ?_⟩
    · rw [markFirstQGramsAux_succ]
      simp only [markFirstQGramsAuxT, TimeM.ret_bind, hhr]
      exact hrr
    · simp only [markFirstQGramsAuxT, TimeM.time_bind, TimeM.time_tick,
        hhr, hht, hrt, Nat.add_mul, one_mul]
      omega

/-- `preprocessT` returns the exact same `Preprocessed` record as `preprocess`. -/
theorem ret_preprocessT {A : Type*} (code : A → ℕ) (x : Array A)
    {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) :
    (preprocessT code x q α w).ret = preprocess code x q α w := by
  obtain ⟨hcr, _⟩ := preprocessChainsAuxT_spec code x (bitShift α q) (filterMask α) hq hqm
    (Array.replicate (2 ^ α) (0#w)) 0 (min (x.size + 1 - q) q) (min_le_left _ _)
  obtain ⟨hmr, _⟩ := markFirstQGramsAuxT_spec code x q (bitShift α q) (filterMask α) w
    (preprocessChainsAux code x q (bitShift α q) (filterMask α) w
      (Array.replicate (2 ^ α) (0#w)) 0 (min (x.size + 1 - q) q)).1
    (q - 1) (min (2 * q - 1) x.size - (q - 1))
  rw [preprocess_eq_mk]
  simp only [preprocessT, TimeM.ret_bind, TimeM.ret_pure, hcr, hmr]

/-- **Preprocessing Time Complexity (`main.tex:259`)**:
`preprocessT` takes at most `2 ^ α + (m + 1) * (q + 2)` ticks (`2 ^ α` for array
zero-initialization plus at most `(m + 1) * (q + 2)` for chain hashing and first-$q$ marking). -/
theorem time_preprocessT_le {A : Type*} (code : A → ℕ) (x : Array A)
    {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) :
    (preprocessT code x q α w).time ≤ 2 ^ α + (x.size + 1) * (q + 2) := by
  obtain ⟨hcr, hct⟩ := preprocessChainsAuxT_spec code x (bitShift α q) (filterMask α) hq hqm
    (Array.replicate (2 ^ α) (0#w)) 0 (min (x.size + 1 - q) q) (min_le_left _ _)
  obtain ⟨_, hmt⟩ := markFirstQGramsAuxT_spec code x q (bitShift α q) (filterMask α) w
    (preprocessChainsAux code x q (bitShift α q) (filterMask α) w
      (Array.replicate (2 ^ α) (0#w)) 0 (min (x.size + 1 - q) q)).1
    (q - 1) (min (2 * q - 1) x.size - (q - 1))
  have hflat := length_flatten_range_qGramChainEnds hq hqm
  rw [hflat] at hct
  have hsum_grams : (x.size + 1 - q) + (min (2 * q - 1) x.size - (q - 1)) ≤ x.size + 1 := by
    omega
  simp only [preprocessT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hcr, hmt]
  have hmul : ((x.size + 1 - q) + (min (2 * q - 1) x.size - (q - 1))) * (q + 2) ≤
      (x.size + 1) * (q + 2) := Nat.mul_le_mul_right (q + 2) hsum_grams
  rw [Nat.add_mul] at hmul
  omega

/-- Explicit $O(2^\alpha + m \cdot q)$ preprocessing time bound (`main.tex:259`). -/
theorem time_preprocessT_le_linear {A : Type*} (code : A → ℕ) (x : Array A)
    {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) :
    (preprocessT code x q α w).time ≤ 2 ^ α + 6 * x.size * q := by
  have h1 := time_preprocessT_le code x (α := α) (w := w) hq hqm
  have hm : 1 ≤ x.size := by omega
  have h2 : (x.size + 1) * (q + 2) ≤ (2 * x.size) * (3 * q) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : (2 * x.size) * (3 * q) = 6 * x.size * q := by
    rw [Nat.mul_assoc, show x.size * (3 * q) = 3 * (x.size * q) by
      rw [← Nat.mul_assoc, Nat.mul_comm x.size 3, Nat.mul_assoc],
      ← Nat.mul_assoc, ← Nat.mul_assoc]
  omega

/-- Additional space of `Preprocessing` and `HC` is $2^\alpha$ words (`main.tex:134, 276`). -/
theorem space_preprocess {A : Type*} (code : A → ℕ) (x : Array A) (q α w : ℕ) :
    (preprocess code x q α w).filter.size = 2 ^ α :=
  size_filter_preprocess code x q α w

/-! ## Pattern Verification & Chain Scan Cost -/

private theorem verifyMatchAuxT_spec {A : Type*} [DecidableEq A] (x y : Array A) (p : ℕ) :
    ∀ (k : ℕ) (_hk : k ≤ x.size) (_hpy : p + x.size ≤ y.size),
      ((verifyMatchAuxT x y p k).ret = true ↔
        ∀ (i : ℕ) (_hi : i < k), y[p + i]'(by omega) = x[i]'(by omega)) ∧
      (verifyMatchAuxT x y p k).time ≤ k
  | 0, _, _ => by
    simp [verifyMatchAuxT]
  | k + 1, hk, hpy => by
    obtain ⟨hrec_r, hrec_t⟩ := verifyMatchAuxT_spec x y p k (by omega) hpy
    have hgy : y[p + k]? = some (y[p + k]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    have hgx : x[k]? = some (x[k]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    simp only [verifyMatchAuxT, hgy, hgx]
    by_cases heq : y[p + k]'(by omega) = x[k]'(by omega)
    · have hbeq : (some (y[p + k]'(by omega)) == some (x[k]'(by omega))) = true := by
        simp [heq]
      simp only [hbeq, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      refine ⟨hrec_r.trans ?_, by omega⟩
      constructor
      · intro hall i hi
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
        · exact heq
        · exact hall i hlt
      · intro hall i hi
        exact hall i (by omega)
    · have hbeq : (some (y[p + k]'(by omega)) == some (x[k]'(by omega))) = false := by
        simp [heq]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
        TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      refine ⟨?_, by omega⟩
      simp only [false_iff, not_forall]
      exact ⟨k, Nat.lt_succ_self k, heq⟩

/-- `verifyMatchT` checks `y.extract p (p + x.size) == x` in at most `x.size` comparisons. -/
theorem verifyMatchT_spec {A : Type*} [DecidableEq A] (x y : Array A) {p : ℕ}
    (hpy : p + x.size ≤ y.size) :
    (verifyMatchT x y p).ret = (y.extract p (p + x.size) == x) ∧
    (verifyMatchT x y p).time ≤ x.size := by
  obtain ⟨hret, htime⟩ := verifyMatchAuxT_spec x y p x.size le_rfl hpy
  refine ⟨?_, htime⟩
  apply Bool.eq_iff_iff.mpr
  rw [verifyMatchT, hret, beq_iff_eq]
  constructor
  · intro hall
    apply Array.ext
    · simp; omega
    · intro i h1 h2
      rw [Array.getElem_extract]
      exact hall i h2
  · intro hext i hi
    have hget := congrArg (fun a : Array A ↦ a[i]?) hext
    rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem?_eq_getElem hi,
      Array.getElem_extract] at hget
    exact Option.some.inj hget

/-- `hcScanChainT` returns `hcScanChain` and runs in at most `3 * (j + q - i)` ticks. -/
theorem hcScanChainT_spec {A : Type*} (code : A → ℕ) (y : Array A)
    {q w : ℕ} (s mask i : ℕ) (hq : 1 ≤ q) (F : Array (BitVec w)) (j v : ℕ) (z : BitVec w) :
    (hcScanChainT code y q s mask w F i j v z).ret =
      hcScanChain code y q s mask w F i j v z ∧
    (hcScanChainT code y q s mask w F i j v z).time ≤ 3 * (j + q - i) := by
  induction j using Nat.strongRecOn generalizing v z with
  | ind j ih =>
    rw [hcScanChainT]
    by_cases hcond : i ≤ j ∧ q ≤ j
    · simp only [hq, hcond.1, hcond.2, and_self, ↓reduceDIte]
      obtain ⟨hhr, hht⟩ := hashPseudocodeT_spec code y (j - q) q s mask
      by_cases hbrk : (z &&& linkHash w (hashPseudocode code y (j - q) q s mask)) = 0#w
      · rw [hcScanChain_step_break code y hq hcond.1 hcond.2 hbrk]
        have hbeq :
            ((z &&& linkHash w (hashPseudocode code y (j - q) q s mask)) == 0#w) = true :=
          beq_iff_eq.mpr hbrk
        refine ⟨?_, ?_⟩
        · simp only [TimeM.ret_bind, hhr, hbeq, ↓reduceIte, TimeM.ret_pure]
        · simp only [TimeM.time_bind, TimeM.time_tick, hhr, hht, hbeq, ↓reduceIte,
            TimeM.time_pure]
          omega
      · rw [hcScanChain_step_cont code y hq hcond.1 hcond.2 hbrk]
        have hbeq :
            ((z &&& linkHash w (hashPseudocode code y (j - q) q s mask)) == 0#w) = false :=
          beq_false_of_ne hbrk
        obtain ⟨hrec_r, hrec_t⟩ := ih (j - q) (by omega)
          (hashPseudocode code y (j - q) q s mask)
          (F.getD (hashPseudocode code y (j - q) q s mask) 0#w)
        refine ⟨?_, ?_⟩
        · simp only [TimeM.ret_bind, hhr, hbeq, Bool.false_eq_true, ↓reduceIte]
          exact hrec_r
        · simp only [TimeM.time_bind, TimeM.time_tick, hhr, hht, hbeq,
            Bool.false_eq_true, ↓reduceIte]
          have hsub : j - q + q - i = j - i := by omega
          rw [hsub] at hrec_t
          omega
    · rw [hcScanChain_base_of_not code y hq hcond]
      simp only [hq, hcond, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨trivial, Nat.zero_le _⟩

/-! ## `HC` Searching Phase Worst-Case $O(nm)$ Bound (`main.tex:89, 276`) -/

private theorem hcLoopT_spec {A : Type*} [DecidableEq A] (code : A → ℕ)
    {x y : Array A} {q w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size)
    (prep : Preprocessed w) (j : ℕ) (hjlo : x.size - 1 ≤ j) :
    (hcLoopT code x y q w prep j).ret = hcLoop code x y q w prep j ∧
    (hcLoopT code x y q w prep j).time ≤ (y.size - j) * (4 * x.size) := by
  induction hd : y.size - j using Nat.strongRecOn generalizing j with
  | ind d ih =>
    subst hd
    rw [hcLoopT]
    simp only [hq, hqm, and_self, ↓reduceDIte]
    by_cases hj : j < y.size
    · simp only [hj, ↓reduceDIte]
      obtain ⟨hhr, hht⟩ := hashPseudocodeT_spec code y j q prep.shift prep.mask
      let v := hashPseudocode code y j q prep.shift prep.mask
      let z := prep.filter.getD v 0#w
      by_cases hz : z = 0#w
      · rw [hcLoop_step_zero code hq hqm hj prep hz]
        have hbeq : (z == 0#w) = true := beq_iff_eq.mpr hz
        obtain ⟨hrr, hrt⟩ := ih (y.size - (j + x.size - q + 1)) (by omega)
          (j + x.size - q + 1) (by omega) rfl
        refine ⟨?_, ?_⟩
        · simp only [TimeM.ret_bind, hhr]
          simp only [z, v] at hbeq
          simp only [hbeq, ↓reduceIte]
          exact hrr
        · simp only [TimeM.time_bind, TimeM.time_tick, hhr, hht]
          simp only [z, v] at hbeq
          simp only [hbeq, ↓reduceIte]
          have hstep : y.size - (j + x.size - q + 1) ≤ y.size - j - 1 := by omega
          have hmul : (y.size - (j + x.size - q + 1)) * (4 * x.size) ≤
              (y.size - j - 1) * (4 * x.size) := Nat.mul_le_mul_right _ hstep
          have hsplit : y.size - j = (y.size - j - 1) + 1 := by omega
          conv_rhs => rw [hsplit, Nat.add_mul, one_mul]
          omega
      · have hbeq : (z == 0#w) = false := beq_false_of_ne hz
        let i := j + 2 * q - x.size
        obtain ⟨hscr, hsct⟩ := hcScanChainT_spec code y prep.shift prep.mask i hq
          prep.filter j v z
        have hscan_bound : (hcScanChainT code y q prep.shift prep.mask w prep.filter i j v z).time ≤
            3 * (x.size - q) := by
          have : j + q - i = x.size - q := by omega
          rwa [this] at hsct
        cases hres : hcScanChain code y q prep.shift prep.mask w prep.filter i j v z with
        | broken jBroken =>
          rw [hcLoop_step_broken code hq hqm hj prep hz hres]
          simp only [i, z, v] at hbeq hscr hres hscan_bound
          by_cases hprog : j < jBroken + x.size - q + 1
          · obtain ⟨hrr, hrt⟩ := ih (y.size - (jBroken + x.size - q + 1)) (by omega)
              (jBroken + x.size - q + 1) (by omega) rfl
            refine ⟨?_, ?_⟩
            · simp only [TimeM.ret_bind, hhr, hbeq, Bool.false_eq_true, ↓reduceIte,
                hscr, hres, hprog, ↓reduceDIte]
              exact hrr
            · simp only [TimeM.time_bind, TimeM.time_tick, hhr, hht, hbeq, Bool.false_eq_true,
                ↓reduceIte, hscr, hres, hprog, ↓reduceDIte]
              have hstep : y.size - (jBroken + x.size - q + 1) ≤ y.size - j - 1 := by omega
              have hmul : (y.size - (jBroken + x.size - q + 1)) * (4 * x.size) ≤
                  (y.size - j - 1) * (4 * x.size) := Nat.mul_le_mul_right _ hstep
              have hsplit : y.size - j = (y.size - j - 1) + 1 := by omega
              conv_rhs => rw [hsplit, Nat.add_mul, one_mul]
              omega
          · refine ⟨?_, ?_⟩
            · simp only [TimeM.ret_bind, hhr, hbeq, Bool.false_eq_true, ↓reduceIte,
                hscr, hres, hprog, ↓reduceDIte, TimeM.ret_pure]
            · simp only [TimeM.time_bind, TimeM.time_tick, hhr, hht, hbeq, Bool.false_eq_true,
                ↓reduceIte, hscr, hres, hprog, ↓reduceDIte, TimeM.time_pure]
              have hsplit : y.size - j = (y.size - j - 1) + 1 := by omega
              conv_rhs => rw [hsplit, Nat.add_mul, one_mul]
              omega
        | completed vEnd =>
          rw [hcLoop_step_completed code hq hqm hj prep hz hres]
          have hprog : j < i - q + x.size - q + 1 := by omega
          have hp_bound : (i - q + 1 - q) + x.size ≤ y.size := by omega
          obtain ⟨hvr, hvt⟩ := verifyMatchT_spec x y hp_bound
          obtain ⟨hrr, hrt⟩ := ih (y.size - (i - q + x.size - q + 1)) (by omega)
            (i - q + x.size - q + 1) (by omega) rfl
          simp only [i, z, v] at hbeq hscr hres hscan_bound hprog hvr hvt hrr hrt
          refine ⟨?_, ?_⟩
          · simp only [TimeM.ret_bind, hhr, hbeq, Bool.false_eq_true, ↓reduceIte,
              hscr, hres, hprog, ↓reduceDIte]
            by_cases hhv : (vEnd == prep.firstChainHash) = true
            · simp only [hhv, ↓reduceIte, Bool.true_and, TimeM.ret_bind, TimeM.ret_pure, hvr, hrr]
            · simp only [hhv, Bool.false_eq_true, ↓reduceIte, Bool.false_and, TimeM.ret_bind,
                TimeM.ret_pure, hrr]
          · simp only [TimeM.time_bind, TimeM.time_tick, hhr, hht, hbeq,
              Bool.false_eq_true, ↓reduceIte, hscr, hres, hprog, ↓reduceDIte]
            have hstep : y.size - (j + 2 * q - x.size - q + x.size - q + 1) ≤ y.size - j - 1 := by
              omega
            have hmul : (y.size - (j + 2 * q - x.size - q + x.size - q + 1)) * (4 * x.size) ≤
                (y.size - j - 1) * (4 * x.size) := Nat.mul_le_mul_right _ hstep
            have hsplit : y.size - j = (y.size - j - 1) + 1 := by omega
            conv_rhs => rw [hsplit, Nat.add_mul, one_mul]
            by_cases hhv : (vEnd == prep.firstChainHash) = true
            · simp only [hhv, ↓reduceIte, TimeM.time_bind, TimeM.time_pure]
              omega
            · simp only [hhv, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind, TimeM.time_pure]
              omega
    · rw [hcLoop_of_ge code hq hqm hj prep]
      simp only [hj, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨trivial, Nat.zero_le _⟩

/-- `hcSearchPhaseT` returns `hcLoop ... (x.size - 1)` and takes at most
`(y.size + 1 - x.size) * (4 * x.size)` ticks (and `0` ticks when `y.size < x.size`). -/
theorem hcSearchPhaseT_spec {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (prep : Preprocessed w) :
    (hcSearchPhaseT code x y q w prep).ret = hcLoop code x y q w prep (x.size - 1) ∧
    (hcSearchPhaseT code x y q w prep).time ≤ (y.size - (x.size - 1)) * (4 * x.size) := by
  unfold hcSearchPhaseT
  simp only [hq, hqm, and_self, ↓reduceIte]
  exact hcLoopT_spec code hq hqm prep (x.size - 1) le_rfl

/-- **Main `HC` Searching Phase Worst-Case Time Bound ($O(nm)$, `main.tex:89, 276`)**:
for any pattern `x` of length `m`, text `y` of length `n`, and `1 ≤ q ≤ m`, the `HC` searching
phase takes at most `4 * n * m` ticks. -/
theorem time_hcSearchPhaseT_le_mul {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (prep : Preprocessed w) :
    (hcSearchPhaseT code x y q w prep).time ≤ 4 * y.size * x.size := by
  have h := (hcSearchPhaseT_spec code x y hq hqm prep).2
  have h1 : (y.size - (x.size - 1)) * (4 * x.size) ≤ y.size * (4 * x.size) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h2 : y.size * (4 * x.size) = 4 * y.size * x.size := by
    rw [← Nat.mul_assoc, Nat.mul_comm y.size 4, Nat.mul_assoc]
  omega

/-- `hcSearchT` returns the exact same list of matches as `hcSearch`. -/
theorem ret_hcSearchT {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) :
    (hcSearchT code x y q α w).ret = hcSearch code x y q α w := by
  rw [hcSearch_of_valid code x y hq hqm]
  unfold hcSearchT
  simp only [hq, hqm, and_self, ↓reduceIte, TimeM.ret_bind, ret_preprocessT code x hq hqm]
  exact (hcSearchPhaseT_spec code x y hq hqm (preprocess code x q α w)).1

/-- Combined end-to-end `HC` time bound: `≤ 2 ^ α + 6 * m * q + 4 * n * m`. -/
theorem time_hcSearchT_le {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) :
    (hcSearchT code x y q α w).time ≤ 2 ^ α + 6 * x.size * q + 4 * y.size * x.size := by
  unfold hcSearchT
  simp only [hq, hqm, and_self, ↓reduceIte, TimeM.time_bind, ret_preprocessT code x hq hqm]
  have hp := time_preprocessT_le_linear code x (α := α) (w := w) hq hqm
  have hs := time_hcSearchPhaseT_le_mul code x y hq hqm (preprocess code x q α w)
  omega

/-! ## `SHC` Searching Phase Worst-Case $O(nm)$ Bound (`main.tex:89, 276, 383-388`) -/

/-- `shcFastSkipT` returns `shcFastSkip`, satisfies `j ≤ ret`, and runs in at most
`(ret - j + 1) * (q + 2)` ticks. -/
theorem shcFastSkipT_spec {A : Type*} (code : A → ℕ) (ySent : Array A)
    {m q w : ℕ} (s mask : ℕ) (hq : 1 ≤ q) (hqm : q ≤ m) (F : Array (BitVec w)) (j : ℕ) :
    let res := shcFastSkipT code ySent m q s mask w F j
    res.ret = shcFastSkip code ySent m q s mask w F j ∧
    j ≤ res.ret ∧
    res.time ≤ (res.ret - j + 1) * (q + 2) := by
  induction hd : ySent.size - j using Nat.strongRecOn generalizing j with
  | ind d ih =>
    subst hd
    intro res
    dsimp only [res]
    rw [shcFastSkipT]
    simp only [hq, hqm, and_self, ↓reduceDIte]
    by_cases hj : j < ySent.size
    · simp only [hj, ↓reduceDIte]
      obtain ⟨hhr, hht⟩ := hashPseudocodeT_spec code ySent j q s mask
      by_cases hz : F.getD (hashPseudocode code ySent j q s mask) 0#w = 0#w
      · rw [shcFastSkip_step_zero code ySent hq hqm hj F hz]
        have hbeq : (F.getD (hashPseudocode code ySent j q s mask) 0#w == 0#w) = true :=
          beq_iff_eq.mpr hz
        obtain ⟨hrr, hle, hrt⟩ := ih (ySent.size - (j + m - q + 1)) (by omega)
          (j + m - q + 1) rfl
        refine ⟨?_, ?_, ?_⟩
        · simp only [TimeM.ret_bind, hhr, hbeq, ↓reduceIte]
          exact hrr
        · simp only [TimeM.ret_bind, hhr, hbeq, ↓reduceIte]
          omega
        · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
            hhr, hht, hbeq, ↓reduceIte]
          have hsub :
              ((shcFastSkipT code ySent m q s mask w F (j + m - q + 1)).ret - (j + m - q + 1) + 1)
                + 1 ≤
                (shcFastSkipT code ySent m q s mask w F (j + m - q + 1)).ret - j + 1 := by
            omega
          have hmul := Nat.mul_le_mul_right (q + 2) hsub
          rw [Nat.add_mul, one_mul] at hmul
          omega
      · rw [shcFastSkip_step_ne_zero code ySent hq hqm hj F hz]
        have hbeq : (F.getD (hashPseudocode code ySent j q s mask) 0#w == 0#w) = false :=
          beq_false_of_ne hz
        refine ⟨?_, ?_, ?_⟩
        · simp only [TimeM.ret_bind, hhr, hbeq, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
        · simp only [TimeM.ret_bind, hhr, hbeq, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure,
            le_rfl]
        · simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
            TimeM.time_pure, hhr, hht, hbeq, Bool.false_eq_true, ↓reduceIte,
            Nat.sub_self, Nat.zero_add, one_mul]
          omega
    · rw [shcFastSkip_of_ge code ySent hq hqm hj F]
      simp only [hj, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨trivial, le_rfl, Nat.zero_le _⟩

private theorem shcLoopT_spec {A : Type*} [DecidableEq A] (code : A → ℕ)
    {x y : Array A} {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w)
    (j : ℕ) (hjlo : x.size - 1 ≤ j) :
    (shcLoopT code x (y ++ x) y.size q w (preprocess code x q α w) j).ret =
      shcLoop code x (y ++ x) y.size q w (preprocess code x q α w) j ∧
    (shcLoopT code x (y ++ x) y.size q w (preprocess code x q α w) j).time ≤
      (y.size - j) * (7 * x.size) + 3 * x.size * x.size := by
  induction hd : y.size - j using Nat.strongRecOn generalizing j with
  | ind d ih =>
    subst hd
    set prep := preprocess code x q α w
    rw [shcLoopT]
    simp only [hq, hqm, and_self, ↓reduceDIte]
    by_cases hj : j < y.size
    · simp only [hj, ↓reduceDIte]
      have hsent_lt : j < (y ++ x).size := by simp; omega
      obtain ⟨hskr, hsk_le, hskt⟩ := shcFastSkipT_spec code (y ++ x)
        prep.shift prep.mask hq hqm prep.filter j
      have hskip_bounds := shcFastSkip_spec code (x := x) (y := y) (q := q) (α := α) (w := w)
        hq hqm hw j (by omega) hsent_lt
      dsimp only at hskip_bounds
      set j1 := shcFastSkip code (y ++ x) x.size q prep.shift prep.mask w prep.filter j
      have hj1_lt_sent : j1 < y.size + x.size := by
        have := hskip_bounds.2.1
        simpa [Array.size_append] using this
      have hq2_le : q + 2 ≤ 3 * x.size := by omega
      have hskt_le : (shcFastSkipT code (y ++ x) x.size q prep.shift prep.mask w prep.filter j).time
          ≤ (j1 - j + 1) * (3 * x.size) := by
        have hmul : (j1 - j + 1) * (q + 2) ≤ (j1 - j + 1) * (3 * x.size) :=
          Nat.mul_le_mul_left _ hq2_le
        rw [hskr] at hskt
        exact le_trans hskt hmul
      by_cases hj1 : j1 < y.size
      · obtain ⟨hhr, hht⟩ := hashPseudocodeT_spec code (y ++ x) j1 q prep.shift prep.mask
        let v := hashPseudocode code (y ++ x) j1 q prep.shift prep.mask
        let z := prep.filter.getD v 0#w
        let i := j1 + 2 * q - x.size
        obtain ⟨hscr, hsct⟩ := hcScanChainT_spec code (y ++ x) prep.shift prep.mask i hq
          prep.filter j1 v z
        have hscan_bound :
            (hcScanChainT code (y ++ x) q prep.shift prep.mask w prep.filter i j1 v z).time ≤
              3 * (x.size - q) := by
          have : j1 + q - i = x.size - q := by omega
          rwa [this] at hsct
        cases hres : hcScanChain code (y ++ x) q prep.shift prep.mask w prep.filter i j1 v z with
        | broken jBroken =>
          rw [shcLoop_step_broken code hq hqm hj prep hj1 hres]
          simp only [i, z, v] at hscr hres hscan_bound
          by_cases hprog : j < jBroken + x.size - q + 1
          · have hj1_le_next : j1 < jBroken + x.size - q + 1 := by
              have hsc := hcScanChain_spec code (x := x) (y := y) (q := q) (α := α) (w := w)
                (j₀ := j1) (j := j1) hq hqm hw (by omega) hj1 (by omega) le_rfl
              dsimp only at hsc
              have hhash_eq : hashPseudocode code (y ++ x) j1 q prep.shift prep.mask =
                  hashPseudocode code y j1 q prep.shift prep.mask :=
                hashPseudocode_append_left code y x hj1
              have hsc_eq : hcScanChain code (y ++ x) q prep.shift prep.mask w prep.filter
                  (j1 + 2 * q - x.size) j1
                  (hashPseudocode code (y ++ x) j1 q prep.shift prep.mask)
                  (prep.filter.getD (hashPseudocode code (y ++ x) j1 q prep.shift prep.mask) 0#w)
                  = hcScanChain code y q prep.shift prep.mask w prep.filter
                      (j1 + 2 * q - x.size) j1
                      (hashPseudocode code y j1 q prep.shift prep.mask)
                      (prep.filter.getD (hashPseudocode code y j1 q prep.shift prep.mask) 0#w) := by
                simp only [hhash_eq]
                exact hcScanChain_append_left code y x prep.filter j1 _ _ hj1
              rw [← hsc_eq, hres] at hsc
              omega
            obtain ⟨hrr, hrt⟩ := ih (y.size - (jBroken + x.size - q + 1)) (by omega)
              (jBroken + x.size - q + 1) (by omega) rfl
            refine ⟨?_, ?_⟩
            · simp only [TimeM.ret_bind, hskr, hj1, ↓reduceDIte, hhr, hscr, hres, hprog,
                ↓reduceIte]
              exact hrr
            · simp only [TimeM.time_bind, TimeM.time_tick, hskr, hj1, ↓reduceDIte, hhr, hht,
                hscr, hres, hprog]
              have hstep : y.size - (jBroken + x.size - q + 1) + (j1 - j + 1) ≤ y.size - j := by
                omega
              have hmul2 : (y.size - (jBroken + x.size - q + 1)) * (7 * x.size) +
                  (j1 - j + 1) * (7 * x.size) ≤ (y.size - j) * (7 * x.size) := by
                rw [← Nat.add_mul]
                exact Nat.mul_le_mul_right _ hstep
              have hrem : (j1 - j + 1) * (3 * x.size) + (q + 1 + 1 + 3 * (x.size - q)) ≤
                  (j1 - j + 1) * (7 * x.size) := by
                have h3 : (j1 - j + 1) * (7 * x.size) =
                    (j1 - j + 1) * (3 * x.size) + (j1 - j + 1) * (4 * x.size) := by
                  rw [← Nat.mul_add, show 3 * x.size + 4 * x.size = 7 * x.size by omega]
                have h4 : 4 * x.size ≤ (j1 - j + 1) * (4 * x.size) :=
                  Nat.le_mul_of_pos_left _ (by omega)
                omega
              omega
          · refine ⟨?_, ?_⟩
            · simp only [TimeM.ret_bind, hskr, hj1, ↓reduceDIte, hhr, hscr, hres, hprog,
                ↓reduceIte, TimeM.ret_pure]
            · simp only [TimeM.time_bind, TimeM.time_tick, hskr, hj1, ↓reduceDIte, hhr, hht,
                hscr, hres, hprog, TimeM.time_pure]
              have hle_ny : j1 - j + 1 ≤ y.size - j := by omega
              have hmul : (j1 - j + 1) * (3 * x.size) + 4 * x.size ≤
                  (y.size - j) * (7 * x.size) := by
                have h1 : (j1 - j + 1) * (3 * x.size) ≤ (y.size - j) * (3 * x.size) :=
                  Nat.mul_le_mul_right _ hle_ny
                have h2 : 4 * x.size ≤ (y.size - j) * (4 * x.size) :=
                  Nat.le_mul_of_pos_left _ (by omega)
                have h3 : (y.size - j) * (3 * x.size) + (y.size - j) * (4 * x.size) =
                    (y.size - j) * (7 * x.size) := by
                  rw [← Nat.mul_add, show 3 * x.size + 4 * x.size = 7 * x.size by omega]
                omega
              omega
        | completed vEnd =>
          rw [shcLoop_step_completed code hq hqm hj prep hj1 hres]
          have hprog : j < i - q + x.size - q + 1 := by omega
          have hp_bound : (i - q + 1 - q) + x.size ≤ (y ++ x).size := by simp; omega
          obtain ⟨hvr, hvt⟩ := verifyMatchT_spec x (y ++ x) hp_bound
          obtain ⟨hrr, hrt⟩ := ih (y.size - (i - q + x.size - q + 1)) (by omega)
            (i - q + x.size - q + 1) (by omega) rfl
          simp only [i, z, v] at hscr hres hscan_bound hprog hvr hvt hrr hrt
          refine ⟨?_, ?_⟩
          · simp only [TimeM.ret_bind, hskr, hj1, ↓reduceDIte, hhr, hscr, hres]
            change (do
                let isMatch ← if vEnd == prep.firstChainHash then
                    verifyMatchT x (y ++ x) (j1 + 2 * q - x.size - q + 1 - q)
                  else pure false
                let rest ← if j < j1 + 2 * q - x.size - q + x.size - q + 1 then
                    shcLoopT code x (y ++ x) y.size q w prep
                      (j1 + 2 * q - x.size - q + x.size - q + 1)
                  else pure []
                pure (if isMatch then (j1 + 2 * q - x.size - q + 1 - q) :: rest else rest)).ret =
              if vEnd == prep.firstChainHash &&
                  (y ++ x).extract (j1 + 2 * q - x.size - q + 1 - q)
                    (j1 + 2 * q - x.size - q + 1 - q + x.size) == x then
                (j1 + 2 * q - x.size - q + 1 - q) ::
                  if j < j1 + 2 * q - x.size - q + x.size - q + 1 then
                    shcLoop code x (y ++ x) y.size q w prep
                      (j1 + 2 * q - x.size - q + x.size - q + 1)
                  else []
              else
                if j < j1 + 2 * q - x.size - q + x.size - q + 1 then
                  shcLoop code x (y ++ x) y.size q w prep
                    (j1 + 2 * q - x.size - q + x.size - q + 1)
                else []
            simp only [hprog, ↓reduceIte]
            by_cases hhv : (vEnd == prep.firstChainHash) = true
            · simp only [hhv, ↓reduceIte, Bool.true_and, TimeM.ret_bind, TimeM.ret_pure, hvr, hrr]
            · simp only [hhv, Bool.false_eq_true, ↓reduceIte, Bool.false_and, TimeM.ret_bind,
                TimeM.ret_pure, hrr]
          · simp only [TimeM.time_bind, TimeM.time_tick, hskr, hj1, ↓reduceDIte,
              hhr, hht, hscr, hres, hprog]
            have hstep : y.size - (j1 + 2 * q - x.size - q + x.size - q + 1) + (j1 - j + 1) ≤
                y.size - j := by
              omega
            have hmul2 : (y.size - (j1 + 2 * q - x.size - q + x.size - q + 1)) * (7 * x.size) +
                (j1 - j + 1) * (7 * x.size) ≤ (y.size - j) * (7 * x.size) := by
              rw [← Nat.add_mul]
              exact Nat.mul_le_mul_right _ hstep
            have hrem : (j1 - j + 1) * (3 * x.size) + (q + 1 + 1 + 3 * (x.size - q) + x.size) ≤
                (j1 - j + 1) * (7 * x.size) := by
              have h3 : (j1 - j + 1) * (7 * x.size) =
                  (j1 - j + 1) * (3 * x.size) + (j1 - j + 1) * (4 * x.size) := by
                rw [← Nat.mul_add, show 3 * x.size + 4 * x.size = 7 * x.size by omega]
              have h4 : 4 * x.size ≤ (j1 - j + 1) * (4 * x.size) :=
                Nat.le_mul_of_pos_left _ (by omega)
              omega
            by_cases hhv : (vEnd == prep.firstChainHash) = true
            · simp only [hhv, ↓reduceIte, TimeM.time_bind, TimeM.time_pure]
              omega
            · simp only [hhv, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind, TimeM.time_pure]
              omega
      · rw [shcLoop_of_skip_ge code hq hqm hj prep hj1]
        refine ⟨?_, ?_⟩
        · simp only [TimeM.ret_bind, hskr, hj1, ↓reduceDIte, TimeM.ret_pure]
        · simp only [TimeM.time_bind, hskr, hj1, ↓reduceDIte, TimeM.time_pure, Nat.add_zero]
          have hdist : j1 - j + 1 ≤ (y.size - j) + x.size := by omega
          have hmul : (j1 - j + 1) * (3 * x.size) ≤ ((y.size - j) + x.size) * (3 * x.size) :=
            Nat.mul_le_mul_right _ hdist
          rw [Nat.add_mul (y.size - j)] at hmul
          have h37 : (y.size - j) * (3 * x.size) ≤ (y.size - j) * (7 * x.size) :=
            Nat.mul_le_mul_left _ (by omega)
          have h3sq : x.size * (3 * x.size) = 3 * x.size * x.size := by
            rw [← Nat.mul_assoc, Nat.mul_comm x.size 3, Nat.mul_assoc]
          omega
    · rw [shcLoop_of_ge code hq hqm hj prep]
      simp only [hj, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨trivial, Nat.zero_le _⟩

/-- `shcSearchPhaseT` returns `shcLoop ... (x.size - 1)` and runs in at most
`x.size + (y.size - (x.size - 1)) * (7 * x.size) + 3 * x.size * x.size` ticks. -/
theorem shcSearchPhaseT_spec {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) :
    let prep := preprocess code x q α w
    (shcSearchPhaseT code x y q w prep).ret =
      shcLoop code x (y ++ x) y.size q w prep (x.size - 1) ∧
    (shcSearchPhaseT code x y q w prep).time ≤
      x.size + (y.size - (x.size - 1)) * (7 * x.size) + 3 * x.size * x.size := by
  intro prep
  unfold shcSearchPhaseT
  simp only [hq, hqm, and_self, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  obtain ⟨hret, htime⟩ :=
    shcLoopT_spec code (x := x) (y := y) (α := α) hq hqm hw (x.size - 1) le_rfl
  dsimp only [prep]
  exact ⟨hret, by omega⟩

/-- **Main `SHC` Searching Phase Worst-Case Time Bound ($O(nm)$, `main.tex:89, 276, 383-388`)**:
whenever `1 ≤ q ≤ m ≤ n` and `1 ≤ w`, the `SHC` searching phase (sentinel copy + fast skip loop
+ backward chain scans + verification) takes at most `11 * n * m` ticks. -/
theorem time_shcSearchPhaseT_le_mul {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hmn : x.size ≤ y.size)
    (hw : 1 ≤ w) :
    (shcSearchPhaseT code x y q w (preprocess code x q α w)).time ≤ 11 * y.size * x.size := by
  have h := (shcSearchPhaseT_spec code x y (α := α) hq hqm hw).2
  have h1 : (y.size - (x.size - 1)) * (7 * x.size) ≤ y.size * (7 * x.size) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h2 : 3 * x.size * x.size ≤ 3 * y.size * x.size := by
    rw [Nat.mul_assoc 3, Nat.mul_assoc 3]
    exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right x.size hmn)
  have h3 : x.size ≤ y.size * x.size := Nat.le_mul_of_pos_left x.size (by omega)
  have h7 : y.size * (7 * x.size) = 7 * y.size * x.size := by
    rw [← Nat.mul_assoc, Nat.mul_comm y.size 7, Nat.mul_assoc]
  linarith

/-- `shcSearchT` returns the exact same list of matches as `shcSearch`. -/
theorem ret_shcSearchT {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hw : 1 ≤ w) :
    (shcSearchT code x y q α w).ret = shcSearch code x y q α w := by
  rw [shcSearch_of_valid code x y hq hqm]
  unfold shcSearchT
  simp only [hq, hqm, and_self, ↓reduceIte, TimeM.ret_bind, ret_preprocessT code x hq hqm]
  exact (shcSearchPhaseT_spec code x y (α := α) hq hqm hw).1

/-- Combined end-to-end `SHC` time bound: `≤ 2 ^ α + 6 * m * q + 11 * n * m` when
`1 ≤ q ≤ m ≤ n`. -/
theorem time_shcSearchT_le {A : Type*} [DecidableEq A] (code : A → ℕ)
    (x y : Array A) {q α w : ℕ} (hq : 1 ≤ q) (hqm : q ≤ x.size) (hmn : x.size ≤ y.size)
    (hw : 1 ≤ w) :
    (shcSearchT code x y q α w).time ≤ 2 ^ α + 6 * x.size * q + 11 * y.size * x.size := by
  unfold shcSearchT
  simp only [hq, hqm, and_self, ↓reduceIte, TimeM.time_bind, ret_preprocessT code x hq hqm]
  have hp := time_preprocessT_le_linear code x (α := α) (w := w) hq hqm
  have hs := time_shcSearchPhaseT_le_mul code x y (α := α) hq hqm hmn hw
  omega

end Papers.arxiv_2310_15711
