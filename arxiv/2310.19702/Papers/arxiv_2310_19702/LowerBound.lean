module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "Rank and Select on Degenerate Strings", arXiv:2310.19702,
   https://arxiv.org/abs/2310.19702. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19702.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Information-Theoretic Space Lower Bound (Theorem 2)

This module formalizes Theorem 2 (`thm:space_lower_bound`, `main.tex:100–102`) and Section 4
(`main.tex:142–155`) of Philip Bille, Inge Li Gørtz, and Tord Stordalen, *"Rank and Select on
Degenerate Strings"* (`arXiv:2310.19702`):

* **Data-structure encoding models**: fixed-width `B`-bit encodings (`SubsetRankStructure`,
  `SubsetSelectStructure`), variable-length `≤ B`-bit encodings (`VarLenSubsetRankStructure`,
  `VarLenSubsetSelectStructure`), variable-length-`n` non-empty-set structures
  (`NoEmptySubsetRankStructure`, `NoEmptySubsetSelectStructure`), and uniform `w`-bit Word-RAM
  families reading `[base, base + words)` (`WordRAMUniformSubsetRankFamily`,
  `WordRAMUniformSubsetSelectFamily`).
* **Unconditional Theorem 2 (`theorem_2_rank_exact`, `theorem_2_select_exact`,
  `theorem_2_noEmpty_rank_exact`, `theorem_2_noEmpty_select_exact`, `theorem_2_wordRAM_rank`,
  `theorem_2_wordRAM_select`, `theorem_2_varLen_rank`, `theorem_2_varLen_select`,
  `theorem_2_asymptotic`)**: restricting to the `σ^N` singleton degenerate strings (`n = N`,
  `|Xᵢ| = 1`, `n₀ = 0`) proves unconditionally for all `N, σ ≥ 1` that any data structure
  supporting `subset-rank` or `subset-select` requires at least `N * log₂ σ` bits (fixed-width /
  Word-RAM) and `N * log₂ σ - 1` bits (variable-length), matching `N log σ - o(N log σ)` for all
  `σ ≥ 2`.
* **Section 4 uniform-block analysis (`section4_uniform_block_bound`,
  `section4_uniform_block_asymptotic`)**: exact cardinality `C(σ, k)^n` of degenerate strings of
  length `n` with `|Xᵢ| = k` (size `N = n k`), the inequality
  `log₂(C(σ, k)^n) ≥ N log₂((σ - k)/k)`, the sharp asymptotic condition `log k = o(log σ)`
  (i.e. `log log N = o(log σ)` for `k = ⌊log₂ N⌋`), and a concrete counterexample
  (`section4_omega_log_counterexample`) showing why `σ = ω(log N)` alone does not make
  `N log₂((σ - log N)/log N) = N log₂ σ - o(N log₂ σ)`.
* **Non-vacuity witnesses (`matrixSubsetRankStructure`, `matrixSubsetSelectStructure`,
  `matrixNoEmptySubsetRankStructure`)**: explicit `n * σ`-bit incidence-matrix structures
  inhabiting every lower-bound carrier unconditionally.
-/

public section

namespace Papers.arxiv_2310_19702

open Finset Filter Asymptotics

/-! ## Data Structure Encoding Models for Lower Bounds -/

/-- A fixed-width `B`-bit data structure supporting `subset-rank` on all degenerate strings of
length `n` and size `N` over `Fin σ`. -/
structure SubsetRankStructure (n N σ B : ℕ) where
  /-- Encodes any degenerate string of length `n` and size `N` over `Fin σ` into `B` bits. -/
  encode : (X : DegenerateString n σ) → X.size = N → Cslib.BitString B
  /-- Answers `subset-rank(i, c)` solely from the `B`-bit representation. -/
  queryRank : Cslib.BitString B → ℕ → Fin σ → ℕ
  /-- Correctness for all valid prefix queries `i ≤ n`. -/
  rank_correct : ∀ (X : DegenerateString n σ) (hN : X.size = N)
    (i : ℕ) (c : Fin σ), i ≤ n → queryRank (encode X hN) i c = X.subsetRank i c

/-- A fixed-width `B`-bit data structure supporting `subset-select` on all degenerate strings of
length `n` and size `N` over `Fin σ`. -/
structure SubsetSelectStructure (n N σ B : ℕ) where
  /-- Encodes any degenerate string of length `n` and size `N` over `Fin σ` into `B` bits. -/
  encode : (X : DegenerateString n σ) → X.size = N → Cslib.BitString B
  /-- Answers `subset-select(i, c)` solely from the `B`-bit representation (returning `0` when
  `i` exceeds the total occurrences of `c`). -/
  querySelect : Cslib.BitString B → ℕ → Fin σ → ℕ
  /-- Correctness for all positive indices `1 ≤ i`. -/
  select_correct : ∀ (X : DegenerateString n σ) (hN : X.size = N)
    (i : ℕ) (c : Fin σ), 1 ≤ i → querySelect (encode X hN) i c = X.subsetSelect i c

/-- A fixed-width `B`-bit data structure supporting `subset-rank` across all lengths `n` for
non-empty-set degenerate strings (`n₀ = 0`) of total size `N` over `Fin σ`. -/
structure NoEmptySubsetRankStructure (N σ B : ℕ) where
  /-- Encodes any non-empty-set degenerate string of size `N` into `B` bits. -/
  encode : (n : ℕ) → (X : DegenerateString n σ) → X.size = N → X.emptyCount = 0 →
    Cslib.BitString B
  /-- Answers `subset-rank(i, c)` solely from the `B`-bit representation. -/
  queryRank : Cslib.BitString B → ℕ → Fin σ → ℕ
  /-- Correctness for all valid prefix queries `i ≤ n`. -/
  rank_correct : ∀ (n : ℕ) (X : DegenerateString n σ) (hN : X.size = N) (h0 : X.emptyCount = 0)
    (i : ℕ) (c : Fin σ), i ≤ n → queryRank (encode n X hN h0) i c = X.subsetRank i c

/-- A fixed-width `B`-bit data structure supporting `subset-select` across all lengths `n` for
non-empty-set degenerate strings (`n₀ = 0`) of total size `N` over `Fin σ`. -/
structure NoEmptySubsetSelectStructure (N σ B : ℕ) where
  /-- Encodes any non-empty-set degenerate string of size `N` into `B` bits. -/
  encode : (n : ℕ) → (X : DegenerateString n σ) → X.size = N → X.emptyCount = 0 →
    Cslib.BitString B
  /-- Answers `subset-select(i, c)` solely from the `B`-bit representation. -/
  querySelect : Cslib.BitString B → ℕ → Fin σ → ℕ
  /-- Correctness for all positive indices `1 ≤ i`. -/
  select_correct : ∀ (n : ℕ) (X : DegenerateString n σ) (hN : X.size = N) (h0 : X.emptyCount = 0)
    (i : ℕ) (c : Fin σ), 1 ≤ i → querySelect (encode n X hN h0) i c = X.subsetSelect i c

/-- A variable-length data structure using at most `B` bits supporting `subset-rank` on all
degenerate strings of length `n` and size `N` over `Fin σ`. -/
structure VarLenSubsetRankStructure (n N σ B : ℕ) where
  /-- Encodes any degenerate string of length `n` and size `N` into a bitstring of length `≤ B`. -/
  encode : (X : DegenerateString n σ) → X.size = N → { s : List Bool // s.length ≤ B }
  /-- Answers `subset-rank(i, c)` solely from the encoded bitstring. -/
  queryRank : { s : List Bool // s.length ≤ B } → ℕ → Fin σ → ℕ
  /-- Correctness for all valid prefix queries `i ≤ n`. -/
  rank_correct : ∀ (X : DegenerateString n σ) (hN : X.size = N)
    (i : ℕ) (c : Fin σ), i ≤ n → queryRank (encode X hN) i c = X.subsetRank i c

/-- A variable-length data structure using at most `B` bits supporting `subset-select` on all
degenerate strings of length `n` and size `N` over `Fin σ`. -/
structure VarLenSubsetSelectStructure (n N σ B : ℕ) where
  /-- Encodes any degenerate string of length `n` and size `N` into a bitstring of length `≤ B`. -/
  encode : (X : DegenerateString n σ) → X.size = N → { s : List Bool // s.length ≤ B }
  /-- Answers `subset-select(i, c)` solely from the encoded bitstring. -/
  querySelect : { s : List Bool // s.length ≤ B } → ℕ → Fin σ → ℕ
  /-- Correctness for all positive indices `1 ≤ i`. -/
  select_correct : ∀ (X : DegenerateString n σ) (hN : X.size = N)
    (i : ℕ) (c : Fin σ), 1 ≤ i → querySelect (encode X hN) i c = X.subsetSelect i c

/-- A uniform `w`-bit Word-RAM `subset-rank` data structure family for all degenerate strings of
length `n` and size `N` over `Fin σ`: a single fixed query program `rankCode` reads only memory
cells in `[base, base + words)`, occupying `words * w` physical bits. -/
structure WordRAMUniformSubsetRankFamily (n N σ w words base : ℕ) where
  /-- Register count (`≥ 3`). -/
  regs : ℕ
  /-- At least three registers for `(i, c, base)`. -/
  three_le_regs : 3 ≤ regs
  /-- Single uniform Word-RAM program shared across all instances of `(n, N, σ)`. -/
  rankCode : Cslib.WordRAM.Code .standard regs
  /-- Instance-specific preprocessed memory image on `[base, base + words)`. -/
  memOf : (X : DegenerateString n σ) → X.size = N → ℕ → ℕ
  /-- Every allocated memory cell holds a valid `w`-bit word. -/
  mem_bounded : ∀ X hN a, base ≤ a → a < base + words →
    Cslib.WordRAM.Fits w (memOf X hN a)
  /-- Frame-independent Word-RAM execution correctness for `subsetRank`. -/
  rank_exec : ∀ X hN (M : ℕ → ℕ), (∀ a, Cslib.WordRAM.Fits w (M a)) →
    (∀ a, base ≤ a → a < base + words → M a = memOf X hN a) →
    ∀ (i : ℕ) (c : Fin σ), i ≤ n →
    ∃ y t, Cslib.WordRAM.Exec w rankCode (queryData three_le_regs i c.val base M) y t ∧
      y.regs ⟨0, by omega⟩ = X.subsetRank i c

/-- A uniform `w`-bit Word-RAM `subset-select` data structure family for all degenerate strings of
length `n` and size `N` over `Fin σ`: a single fixed query program `selectCode` reads only memory
cells in `[base, base + words)`, occupying `words * w` physical bits. -/
structure WordRAMUniformSubsetSelectFamily (n N σ w words base : ℕ) where
  /-- Register count (`≥ 3`). -/
  regs : ℕ
  /-- At least three registers for `(i, c, base)`. -/
  three_le_regs : 3 ≤ regs
  /-- Single uniform Word-RAM program shared across all instances of `(n, N, σ)`. -/
  selectCode : Cslib.WordRAM.Code .standard regs
  /-- Instance-specific preprocessed memory image on `[base, base + words)`. -/
  memOf : (X : DegenerateString n σ) → X.size = N → ℕ → ℕ
  /-- Every allocated memory cell holds a valid `w`-bit word. -/
  mem_bounded : ∀ X hN a, base ≤ a → a < base + words →
    Cslib.WordRAM.Fits w (memOf X hN a)
  /-- Frame-independent Word-RAM execution correctness for `subsetSelect` (returning `0` when
  `i` exceeds `X.subsetRank n c`). -/
  select_exec : ∀ X hN (M : ℕ → ℕ), (∀ a, Cslib.WordRAM.Fits w (M a)) →
    (∀ a, base ≤ a → a < base + words → M a = memOf X hN a) →
    ∀ (i : ℕ) (c : Fin σ), 1 ≤ i →
    ∃ y t, Cslib.WordRAM.Exec w selectCode (queryData three_le_regs i c.val base M) y t ∧
      y.regs ⟨0, by omega⟩ = X.subsetSelect i c

/-! ## Bridging Word-RAM Families to Fixed-Width Bit Encodings -/

private def memBlockToBitString (w words base : ℕ) (M : ℕ → ℕ) : Cslib.BitString (words * w) :=
  fun k ↦
    if _hw : 0 < w then
      (M (base + k.val / w)).testBit (k.val % w)
    else
      false

private def bitStringToMemBlock (w words base : ℕ) (bits : Cslib.BitString (words * w)) :
    ℕ → ℕ :=
  fun a ↦
    if _h : base ≤ a ∧ a < base + words then
      ∑ j ∈ Finset.range w,
        if hlt : (a - base) * w + j < words * w then
          (bits ⟨(a - base) * w + j, hlt⟩).toNat * 2 ^ j
        else 0
    else 0

private theorem sum_range_two_pow_lt (w : ℕ) : ∑ j ∈ Finset.range w, 2 ^ j < 2 ^ w := by
  induction w with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Nat.pow_succ]; omega

private theorem bitStringToMemBlock_bounded (w words base : ℕ)
    (bits : Cslib.BitString (words * w)) (a : ℕ) :
    Cslib.WordRAM.Fits w (bitStringToMemBlock w words base bits a) := by
  unfold Cslib.WordRAM.Fits bitStringToMemBlock
  split_ifs with h
  · have hle : (∑ j ∈ Finset.range w,
        if hlt : (a - base) * w + j < words * w then
          (bits ⟨(a - base) * w + j, hlt⟩).toNat * 2 ^ j
        else 0) ≤ ∑ j ∈ Finset.range w, 2 ^ j := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs
      · cases bits _ <;> simp
      · exact Nat.zero_le _
    exact lt_of_le_of_lt hle (sum_range_two_pow_lt w)
  · exact Nat.two_pow_pos w

private theorem testBit_two_pow_add_of_lt {s k : ℕ} (hs : s < 2 ^ k) (j : ℕ) :
    (2 ^ k + s).testBit j = if j = k then true else s.testBit j := by
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · simp only [Nat.ne_of_lt hjk, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hjk)]
    rw [hpow, Nat.mul_add_div (Nat.two_pow_pos j)]
    have heven : 2 ∣ 2 ^ (k - j) := by
      obtain ⟨m, hm⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
      rw [hm, Nat.pow_succ]
      exact dvd_mul_left 2 _
    obtain ⟨q, hq⟩ := heven
    rw [hq, Nat.mul_comm 2 q, Nat.mul_add_mod_self_right]
  · simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (2 ^ j + s) / 2 ^ j = 1 := by
      rw [Nat.add_div_left _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hs]
    simp [hdiv]
  · simp only [Nat.ne_of_gt hjk, ↓reduceIte]
    have h1 : 2 ^ k + s < 2 ^ j := by
      have h2 : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right Nat.two_pos (by omega)
      rw [Nat.pow_succ] at h2
      omega
    have h2 : s < 2 ^ j := lt_of_lt_of_le hs (Nat.pow_le_pow_right Nat.two_pos (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private theorem testBit_sum_pow (w : ℕ) (f : ℕ → Bool) (j : ℕ) :
    (∑ r ∈ Finset.range w, (f r).toNat * 2 ^ r).testBit j = if j < w then f j else false := by
  induction w with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hlt : ∑ r ∈ Finset.range k, (f r).toNat * 2 ^ r < 2 ^ k := by
      have hle : ∑ r ∈ Finset.range k, (f r).toNat * 2 ^ r ≤ ∑ r ∈ Finset.range k, 2 ^ r := by
        apply Finset.sum_le_sum; intro r _; cases f r <;> simp
      exact lt_of_le_of_lt hle (sum_range_two_pow_lt k)
    cases hfk : f k with
    | false =>
      simp only [Bool.toNat_false, zero_mul, add_zero, ih]
      split_ifs with h1 h2
      · rfl
      · exfalso; omega
      · have : j = k := by omega
        subst this; exact hfk.symm
      · rfl
    | true =>
      simp only [Bool.toNat_true, one_mul]
      rw [Nat.add_comm, testBit_two_pow_add_of_lt hlt]
      by_cases hjk : j = k
      · subst hjk
        simp [hfk]
      · simp only [hjk, ↓reduceIte, ih]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl

private theorem bitStringToMemBlock_memBlockToBitString (w words base : ℕ) (M : ℕ → ℕ)
    (hM : ∀ a, base ≤ a → a < base + words → Cslib.WordRAM.Fits w (M a))
    {a : ℕ} (ha1 : base ≤ a) (ha2 : a < base + words) :
    bitStringToMemBlock w words base (memBlockToBitString w words base M) a = M a := by
  have hfit : M a < 2 ^ w := hM a ha1 ha2
  unfold bitStringToMemBlock
  simp only [ha1, ha2, and_self, ↓reduceDIte]
  have hw_pos : 0 < w ∨ w = 0 := (Nat.eq_zero_or_pos w).symm
  rcases hw_pos with hw | rfl
  · have hsum_eq : (∑ j ∈ Finset.range w,
        if hlt : (a - base) * w + j < words * w then
          (memBlockToBitString w words base M ⟨(a - base) * w + j, hlt⟩).toNat * 2 ^ j
        else 0) =
        ∑ j ∈ Finset.range w, ((M a).testBit j).toNat * 2 ^ j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have hlt : (a - base) * w + j < words * w := by
        have h1 : a - base + 1 ≤ words := by omega
        calc (a - base) * w + j < (a - base) * w + w := by omega
          _ = (a - base + 1) * w := by ring
          _ ≤ words * w := Nat.mul_le_mul_right w h1
      simp only [hlt, ↓reduceDIte]
      unfold memBlockToBitString
      simp only [hw, ↓reduceDIte]
      have hdiv : ((a - base) * w + j) / w = a - base := by
        rw [Nat.mul_comm _ w, Nat.mul_add_div hw, Nat.div_eq_of_lt hj, add_zero]
      have hmod : ((a - base) * w + j) % w = j := by
        rw [Nat.mul_comm _ w, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      rw [hdiv, hmod, Nat.add_sub_of_le ha1]
    rw [hsum_eq]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_sum_pow]
    split_ifs with hj
    · rfl
    · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hfit
        (Nat.pow_le_pow_right Nat.two_pos (by omega)))).symm
  · simp at hfit ⊢; omega

/-- Every uniform `w`-bit Word-RAM `subset-rank` family occupying `words` words induces a
fixed-width `(words * w)`-bit `SubsetRankStructure`. -/
noncomputable def WordRAMUniformSubsetRankFamily.toSubsetRankStructure
    {n N σ w words base : ℕ} (F : WordRAMUniformSubsetRankFamily n N σ w words base) :
    SubsetRankStructure n N σ (words * w) where
  encode X hN := memBlockToBitString w words base (F.memOf X hN)
  queryRank bits i c := by
    classical
    let M := bitStringToMemBlock w words base bits
    let x := queryData F.three_le_regs i c.val base M
    exact if h : ∃ y t, Cslib.WordRAM.Exec w F.rankCode x y t then
      h.choose.regs ⟨0, lt_of_lt_of_le (by omega) F.three_le_regs⟩
    else 0
  rank_correct X hN i c hi := by
    classical
    let bits := memBlockToBitString w words base (F.memOf X hN)
    let M := bitStringToMemBlock w words base bits
    have hMb := bitStringToMemBlock_bounded w words base bits
    have hMagree : ∀ a, base ≤ a → a < base + words → M a = F.memOf X hN a :=
      fun a h1 h2 ↦ bitStringToMemBlock_memBlockToBitString w words base (F.memOf X hN)
        (F.mem_bounded X hN) h1 h2
    obtain ⟨y, t, hex, hreg⟩ := F.rank_exec X hN M hMb hMagree i c hi
    dsimp only
    split_ifs with hex'
    · obtain ⟨t', hex_ch⟩ := hex'.choose_spec
      have hy_eq : hex'.choose = y := (Cslib.WordRAM.Exec.unique hex_ch hex).1
      rw [hy_eq, hreg]
    · exact (hex' ⟨y, t, hex⟩).elim

/-- Every uniform `w`-bit Word-RAM `subset-select` family occupying `words` words induces a
fixed-width `(words * w)`-bit `SubsetSelectStructure`. -/
noncomputable def WordRAMUniformSubsetSelectFamily.toSubsetSelectStructure
    {n N σ w words base : ℕ} (F : WordRAMUniformSubsetSelectFamily n N σ w words base) :
    SubsetSelectStructure n N σ (words * w) where
  encode X hN := memBlockToBitString w words base (F.memOf X hN)
  querySelect bits i c := by
    classical
    let M := bitStringToMemBlock w words base bits
    let x := queryData F.three_le_regs i c.val base M
    exact if h : ∃ y t, Cslib.WordRAM.Exec w F.selectCode x y t then
      h.choose.regs ⟨0, lt_of_lt_of_le (by omega) F.three_le_regs⟩
    else 0
  select_correct X hN i c hi := by
    classical
    let bits := memBlockToBitString w words base (F.memOf X hN)
    let M := bitStringToMemBlock w words base bits
    have hMb := bitStringToMemBlock_bounded w words base bits
    have hMagree : ∀ a, base ≤ a → a < base + words → M a = F.memOf X hN a :=
      fun a h1 h2 ↦ bitStringToMemBlock_memBlockToBitString w words base (F.memOf X hN)
        (F.mem_bounded X hN) h1 h2
    obtain ⟨y, t, hex, hreg⟩ := F.select_exec X hN M hMb hMagree i c hi
    dsimp only
    split_ifs with hex'
    · obtain ⟨t', hex_ch⟩ := hex'.choose_spec
      have hy_eq : hex'.choose = y := (Cslib.WordRAM.Exec.unique hex_ch hex).1
      rw [hy_eq, hreg]
    · exact (hex' ⟨y, t, hex⟩).elim

/-! ## Cardinality Bounds and Pigeonhole Principle -/

/-- The bitstrings of length at most `B` embed into `Fin (2 ^ (B + 1))`. -/
theorem card_listBool_le_len (B : ℕ) :
    Nonempty ({ s : List Bool // s.length ≤ B } ↪ Fin (2 ^ (B + 1))) := by
  let f : { s : List Bool // s.length ≤ B } → ℕ :=
    fun s ↦ 2 ^ s.1.length + (s.1.foldr (fun b acc ↦ b.toNat + 2 * acc) 0)
  have hval_lt : ∀ l : List Bool, l.foldr (fun b acc ↦ b.toNat + 2 * acc) 0 < 2 ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons b t ih =>
      simp only [List.foldr_cons, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega
  have hf_lt : ∀ s : { s : List Bool // s.length ≤ B }, f s < 2 ^ (B + 1) := by
    intro ⟨l, hl⟩
    have h1 := hval_lt l
    have h2 : 2 ^ (l.length + 1) ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right Nat.two_pos (by omega)
    dsimp only [f]
    rw [Nat.pow_succ] at h2
    omega
  have hf_inj : Function.Injective f := by
    intro ⟨l₁, hl1⟩ ⟨l₂, hl2⟩ h
    dsimp only [f] at h
    have hv1 := hval_lt l₁
    have hv2 := hval_lt l₂
    have hlen : l₁.length = l₂.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (l₁.length + 1) ≤ 2 ^ l₂.length :=
          Nat.pow_le_pow_right Nat.two_pos (by omega)
        rw [Nat.pow_succ] at this
        omega
      · have : 2 ^ (l₂.length + 1) ≤ 2 ^ l₁.length :=
          Nat.pow_le_pow_right Nat.two_pos (by omega)
        rw [Nat.pow_succ] at this
        omega
    rw [hlen] at h
    have hfold : l₁.foldr (fun b acc ↦ b.toNat + 2 * acc) 0 =
        l₂.foldr (fun b acc ↦ b.toNat + 2 * acc) 0 := by omega
    apply Subtype.ext
    dsimp only
    clear h hv1 hv2 hl1 hl2
    induction l₁ generalizing l₂ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons b₁ t₁ ih =>
      cases l₂ with
      | nil => simp at hlen
      | cons b₂ t₂ =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.foldr_cons] at hfold
        have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hfold ⊢ <;> omega
        subst hb
        congr 1
        exact ih t₂ hlen (by omega)
  exact ⟨⟨fun s ↦ ⟨f s, hf_lt s⟩, fun s₁ s₂ h ↦ hf_inj (congrArg Fin.val h)⟩⟩

/-- Any injection from a finite class `α` into fixed-width `B`-bit strings enforces
`Fintype.card α ≤ 2 ^ B`. -/
theorem card_le_two_pow_of_inj_bitString {α : Type*} [Fintype α] {B : ℕ}
    (enc : α → Cslib.BitString B) (hinj : Function.Injective enc) :
    Fintype.card α ≤ 2 ^ B := by
  have h1 := Fintype.card_le_of_injective enc hinj
  have h2 : Fintype.card (Cslib.BitString B) = 2 ^ B := by
    change Fintype.card (Fin B → Bool) = 2 ^ B
    simp
  omega

/-- Any injection from a finite class `α` into variable-length bitstrings of length `≤ B` enforces
`Fintype.card α ≤ 2 ^ (B + 1)`. -/
theorem card_le_two_pow_succ_of_inj_varLen {α : Type*} [Fintype α] {B : ℕ}
    (enc : α → { s : List Bool // s.length ≤ B }) (hinj : Function.Injective enc) :
    Fintype.card α ≤ 2 ^ (B + 1) := by
  obtain ⟨e⟩ := card_listBool_le_len B
  have h1 := Fintype.card_le_of_injective (e ∘ enc) (e.injective.comp hinj)
  simpa using h1

/-- Logarithmic consequence: `L ≤ 2 ^ B` with `1 ≤ L` implies `Real.logb 2 L ≤ B`. -/
theorem logb_le_of_le_two_pow {L B : ℕ} (hL : 1 ≤ L) (h : L ≤ 2 ^ B) :
    Real.logb 2 (L : ℝ) ≤ (B : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hcast : (L : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast h
  calc Real.logb 2 (L : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ B) :=
        Real.logb_le_logb_of_le one_lt_two hLpos hcast
    _ = (B : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- Helper factoring the information-theoretic `N log₂ σ ≤ B` lower bound from an injection
`(Fin N → Fin σ) ↪ Cslib.BitString B`. -/
private theorem log_lower_bound_of_inj {N σ B : ℕ} (hσ : 1 ≤ σ)
    (enc : (Fin N → Fin σ) → Cslib.BitString B) (hinj : Function.Injective enc) :
    (N : ℝ) * Real.logb 2 (σ : ℝ) ≤ (B : ℝ) := by
  have hcard : σ ^ N ≤ 2 ^ B := by
    have := card_le_two_pow_of_inj_bitString enc hinj
    simpa using this
  have hlog := logb_le_of_le_two_pow (Nat.one_le_pow N σ hσ) hcard
  have hpow : Real.logb 2 ((σ ^ N : ℕ) : ℝ) = (N : ℝ) * Real.logb 2 (σ : ℝ) := by
    rw [Nat.cast_pow, Real.logb_pow]
  linarith

/-! ## Theorem 2: Unconditional Space Lower Bound (`main.tex:100–102`) -/

/-- **Theorem 2 (exact fixed-width lower bound for `subset-rank`, `main.tex:100–102`)**:
any fixed-width `B`-bit data structure supporting `subset-rank` on degenerate strings of length
`N` and size `N` over `[1, σ]` (`σ ≥ 1`) requires at least `N log₂ σ` bits. -/
theorem theorem_2_rank_exact {N σ B : ℕ} (hσ : 1 ≤ σ) (D : SubsetRankStructure N N σ B) :
    (N : ℝ) * Real.logb 2 (σ : ℝ) ≤ (B : ℝ) := by
  let enc : (Fin N → Fin σ) → Cslib.BitString B :=
    fun S ↦ D.encode (DegenerateString.ofString S) (DegenerateString.size_ofString S)
  refine log_lower_bound_of_inj hσ enc ?_
  intro S₁ S₂ heq
  apply DegenerateString.ofString_injective N σ
  apply DegenerateString.ext_of_subsetRank
  intro i hi c
  rw [← D.rank_correct (DegenerateString.ofString S₁) _ i c hi,
    ← D.rank_correct (DegenerateString.ofString S₂) _ i c hi]
  exact congrFun (congrFun (congrArg D.queryRank heq) i) c

/-- **Theorem 2 (exact fixed-width lower bound for `subset-select`, `main.tex:100–102`)**:
any fixed-width `B`-bit data structure supporting `subset-select` on degenerate strings of length
`N` and size `N` over `[1, σ]` (`σ ≥ 1`) requires at least `N log₂ σ` bits. -/
theorem theorem_2_select_exact {N σ B : ℕ} (hσ : 1 ≤ σ) (D : SubsetSelectStructure N N σ B) :
    (N : ℝ) * Real.logb 2 (σ : ℝ) ≤ (B : ℝ) := by
  let enc : (Fin N → Fin σ) → Cslib.BitString B :=
    fun S ↦ D.encode (DegenerateString.ofString S) (DegenerateString.size_ofString S)
  refine log_lower_bound_of_inj hσ enc ?_
  intro S₁ S₂ heq
  apply DegenerateString.ofString_injective N σ
  apply DegenerateString.ext_of_subsetSelect
  intro i c hi
  rw [← D.select_correct (DegenerateString.ofString S₁) _ i c hi,
    ← D.select_correct (DegenerateString.ofString S₂) _ i c hi]
  exact congrFun (congrFun (congrArg D.querySelect heq) i) c

/-- **Theorem 2 across all lengths for non-empty-set strings (`subset-rank`)**. -/
theorem theorem_2_noEmpty_rank_exact {N σ B : ℕ} (hσ : 1 ≤ σ)
    (D : NoEmptySubsetRankStructure N σ B) :
    (N : ℝ) * Real.logb 2 (σ : ℝ) ≤ (B : ℝ) := by
  let enc : (Fin N → Fin σ) → Cslib.BitString B :=
    fun S ↦ D.encode N (DegenerateString.ofString S)
      (DegenerateString.size_ofString S) (DegenerateString.emptyCount_ofString S)
  refine log_lower_bound_of_inj hσ enc ?_
  intro S₁ S₂ heq
  apply DegenerateString.ofString_injective N σ
  apply DegenerateString.ext_of_subsetRank
  intro i hi c
  rw [← D.rank_correct N (DegenerateString.ofString S₁) _ _ i c hi,
    ← D.rank_correct N (DegenerateString.ofString S₂) _ _ i c hi]
  exact congrFun (congrFun (congrArg D.queryRank heq) i) c

/-- **Theorem 2 across all lengths for non-empty-set strings (`subset-select`)**. -/
theorem theorem_2_noEmpty_select_exact {N σ B : ℕ} (hσ : 1 ≤ σ)
    (D : NoEmptySubsetSelectStructure N σ B) :
    (N : ℝ) * Real.logb 2 (σ : ℝ) ≤ (B : ℝ) := by
  let enc : (Fin N → Fin σ) → Cslib.BitString B :=
    fun S ↦ D.encode N (DegenerateString.ofString S)
      (DegenerateString.size_ofString S) (DegenerateString.emptyCount_ofString S)
  refine log_lower_bound_of_inj hσ enc ?_
  intro S₁ S₂ heq
  apply DegenerateString.ofString_injective N σ
  apply DegenerateString.ext_of_subsetSelect
  intro i c hi
  rw [← D.select_correct N (DegenerateString.ofString S₁) _ _ i c hi,
    ← D.select_correct N (DegenerateString.ofString S₂) _ _ i c hi]
  exact congrFun (congrFun (congrArg D.querySelect heq) i) c

/-- **Theorem 2 on `Cslib.WordRAM` (`subset-rank`)**: any uniform `w`-bit Word-RAM family
occupying `words` words (`words * w` bits) supporting `subset-rank` on degenerate strings of
length `N` and size `N` over `[1, σ]` satisfies `N log₂ σ ≤ words * w`. -/
theorem theorem_2_wordRAM_rank {N σ w words base : ℕ} (hσ : 1 ≤ σ)
    (F : WordRAMUniformSubsetRankFamily N N σ w words base) :
    (N : ℝ) * Real.logb 2 (σ : ℝ) ≤ ((words * w : ℕ) : ℝ) :=
  theorem_2_rank_exact hσ F.toSubsetRankStructure

/-- **Theorem 2 on `Cslib.WordRAM` (`subset-select`)**: any uniform `w`-bit Word-RAM family
occupying `words` words (`words * w` bits) supporting `subset-select` on degenerate strings of
length `N` and size `N` over `[1, σ]` satisfies `N log₂ σ ≤ words * w`. -/
theorem theorem_2_wordRAM_select {N σ w words base : ℕ} (hσ : 1 ≤ σ)
    (F : WordRAMUniformSubsetSelectFamily N N σ w words base) :
    (N : ℝ) * Real.logb 2 (σ : ℝ) ≤ ((words * w : ℕ) : ℝ) :=
  theorem_2_select_exact hσ F.toSubsetSelectStructure

/-- **Theorem 2 (variable-length lower bound for `subset-rank`, `main.tex:100–102`)**:
any variable-length data structure using at most `B` bits supporting `subset-rank` requires at
least `N log₂ σ - 1` bits. -/
theorem theorem_2_varLen_rank {N σ B : ℕ} (hσ : 1 ≤ σ) (D : VarLenSubsetRankStructure N N σ B) :
    (N : ℝ) * Real.logb 2 (σ : ℝ) - 1 ≤ (B : ℝ) := by
  let enc : (Fin N → Fin σ) → { s : List Bool // s.length ≤ B } :=
    fun S ↦ D.encode (DegenerateString.ofString S) (DegenerateString.size_ofString S)
  have hinj : Function.Injective enc := by
    intro S₁ S₂ heq
    apply DegenerateString.ofString_injective N σ
    apply DegenerateString.ext_of_subsetRank
    intro i hi c
    rw [← D.rank_correct (DegenerateString.ofString S₁) _ i c hi,
      ← D.rank_correct (DegenerateString.ofString S₂) _ i c hi]
    exact congrFun (congrFun (congrArg D.queryRank heq) i) c
  have hcard : σ ^ N ≤ 2 ^ (B + 1) := by
    have := card_le_two_pow_succ_of_inj_varLen enc hinj
    simpa using this
  have hlog := logb_le_of_le_two_pow (Nat.one_le_pow N σ hσ) hcard
  push_cast at hlog
  rw [Real.logb_pow] at hlog
  linarith

/-- **Theorem 2 (variable-length lower bound for `subset-select`, `main.tex:100–102`)**:
any variable-length data structure using at most `B` bits supporting `subset-select` requires at
least `N log₂ σ - 1` bits. -/
theorem theorem_2_varLen_select {N σ B : ℕ} (hσ : 1 ≤ σ)
    (D : VarLenSubsetSelectStructure N N σ B) :
    (N : ℝ) * Real.logb 2 (σ : ℝ) - 1 ≤ (B : ℝ) := by
  let enc : (Fin N → Fin σ) → { s : List Bool // s.length ≤ B } :=
    fun S ↦ D.encode (DegenerateString.ofString S) (DegenerateString.size_ofString S)
  have hinj : Function.Injective enc := by
    intro S₁ S₂ heq
    apply DegenerateString.ofString_injective N σ
    apply DegenerateString.ext_of_subsetSelect
    intro i c hi
    rw [← D.select_correct (DegenerateString.ofString S₁) _ i c hi,
      ← D.select_correct (DegenerateString.ofString S₂) _ i c hi]
    exact congrFun (congrFun (congrArg D.querySelect heq) i) c
  have hcard : σ ^ N ≤ 2 ^ (B + 1) := by
    have := card_le_two_pow_succ_of_inj_varLen enc hinj
    simpa using this
  have hlog := logb_le_of_le_two_pow (Nat.one_le_pow N σ hσ) hcard
  push_cast at hlog
  rw [Real.logb_pow] at hlog
  linarith

/-- **Theorem 2 (asymptotic statement, `thm:space_lower_bound`, `main.tex:100–102`)**:
for any alphabet sequence `σ : ℕ → ℕ` with `2 ≤ σ N` and any family of worst-case bit budgets
`B : ℕ → ℕ` supporting either `subset-rank` or `subset-select` (even variable-length), there is a
lower-order term `e = o(N log₂ σ(N))` such that `B(N) ≥ N log₂ σ(N) - e(N)` for all `N`. -/
theorem theorem_2_asymptotic (σ B : ℕ → ℕ) (hσ : ∀ N, 2 ≤ σ N)
    (hDS : ∀ N, Nonempty (VarLenSubsetRankStructure N N (σ N) (B N)) ∨
      Nonempty (VarLenSubsetSelectStructure N N (σ N) (B N))) :
    ∃ e : ℕ → ℝ,
      e =o[atTop] (fun N : ℕ ↦ (N : ℝ) * Real.logb 2 (σ N : ℝ)) ∧
      ∀ N : ℕ, (N : ℝ) * Real.logb 2 (σ N : ℝ) - e N ≤ (B N : ℝ) := by
  refine ⟨fun _ ↦ 1, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    rw [Filter.eventually_atTop]
    refine ⟨⌈1 / c⌉₊ + 1, fun N hN ↦ ?_⟩
    have hlog : 1 ≤ Real.logb 2 (σ N : ℝ) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
        _ ≤ Real.logb 2 (σ N : ℝ) :=
          Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hσ N)
    have hN_ge : 1 / c ≤ (N : ℝ) := by
      have hceil : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
      have h1 : (⌈1 / c⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show ⌈1 / c⌉₊ ≤ N by omega)
      linarith
    have hmul : 1 ≤ c * ((N : ℝ) * Real.logb 2 (σ N : ℝ)) := by
      have h1 : 1 ≤ c * (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left hN_ge hc.le
        rwa [mul_one_div_cancel hc.ne'] at this
      have h2 : c * (N : ℝ) ≤ c * ((N : ℝ) * Real.logb 2 (σ N : ℝ)) := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) hlog
      linarith
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact hmul
  · intro N
    have hσ1 : 1 ≤ σ N := by have := hσ N; omega
    rcases hDS N with hD | hD
    · obtain ⟨D⟩ := hD
      exact theorem_2_varLen_rank hσ1 D
    · obtain ⟨D⟩ := hD
      exact theorem_2_varLen_select hσ1 D

/-! ## Section 4 Uniform-Block Counting Proof & Asymptotic Precision (`main.tex:142–155`) -/

/-- The Section 4 class of degenerate strings `X₁, ..., Xₙ` over `Fin σ` with uniform set size
`|Xᵢ| = k` (total size `N = n * k`). -/
abbrev UniformBlockClass (n k σ : ℕ) : Type :=
  { X : DegenerateString n σ // ∀ i : Fin n, (X i).card = k }

/-- Every degenerate string in `UniformBlockClass n k σ` has size `n * k`. -/
theorem size_of_uniformBlockClass {n k σ : ℕ} (X : UniformBlockClass n k σ) :
    X.1.size = n * k := by
  rw [DegenerateString.size_eq_sum]
  simp [X.2]

/-- Every degenerate string in `UniformBlockClass n k σ` has zero empty sets when `1 ≤ k`. -/
theorem emptyCount_of_uniformBlockClass {n k σ : ℕ} (hk : 1 ≤ k) (X : UniformBlockClass n k σ) :
    X.1.emptyCount = 0 := by
  rw [DegenerateString.emptyCount_eq_zero_iff]
  intro i
  exact Finset.card_pos.mp (by rw [X.2 i]; omega)

/-- Exact cardinality of `UniformBlockClass n k σ`: `C(σ, k) ^ n` (`main.tex:145`). -/
theorem card_uniformBlockClass (n k σ : ℕ) :
    Fintype.card (UniformBlockClass n k σ) = (Nat.choose σ k) ^ n := by
  let e : UniformBlockClass n k σ ≃ (Fin n → { s : Finset (Fin σ) // s.card = k }) :=
    { toFun := fun ⟨X, hX⟩ i ↦ ⟨X i, hX i⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  congr 1
  have hcard : Fintype.card { s : Finset (Fin σ) // s.card = k } =
      (Finset.powersetCard k (Finset.univ : Finset (Fin σ))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨s, hs⟩ ↦ ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard, Finset.card_powersetCard, Finset.card_fin]

/-- Elementary binomial lower bound from Section 4 (`main.tex:149–150`):
for `1 ≤ k ≤ σ`, `((σ - k) / k) ^ k ≤ C(σ, k)`. -/
theorem choose_ge_sub_div_pow {σ k : ℕ} (hk1 : 1 ≤ k) (hkσ : k ≤ σ) :
    (((σ : ℝ) - (k : ℝ)) / (k : ℝ)) ^ k ≤ (Nat.choose σ k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have h1 : (σ - k) ^ k ≤ σ.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    calc (σ - k) ^ k = ∏ _j ∈ Finset.range k, (σ - k) := by simp
      _ ≤ ∏ j ∈ Finset.range k, (σ - j) := by
        apply Finset.prod_le_prod
        intro j hj
        rw [Finset.mem_range] at hj
        omega
  have h2 : Nat.factorial k ≤ k ^ k := Nat.factorial_le_pow k
  have h3 : σ.descFactorial k = Nat.choose σ k * Nat.factorial k :=
    Nat.descFactorial_eq_factorial_mul_choose σ k |>.trans (Nat.mul_comm _ _)
  have h4 : (σ - k) ^ k ≤ Nat.choose σ k * k ^ k := by
    calc (σ - k) ^ k ≤ σ.descFactorial k := h1
      _ = Nat.choose σ k * Nat.factorial k := h3
      _ ≤ Nat.choose σ k * k ^ k := Nat.mul_le_mul_left _ h2
  have h4r : (((σ : ℝ) - (k : ℝ)) ^ k) ≤ (Nat.choose σ k : ℝ) * (k : ℝ) ^ k := by
    have hcast : ((σ - k : ℕ) : ℝ) = (σ : ℝ) - (k : ℝ) := Nat.cast_sub hkσ
    rw [← hcast]
    exact_mod_cast h4
  rw [div_pow, div_le_iff₀ (pow_pos hkpos k)]
  exact h4r

/-- Section 4 uniform-block bit lower bound (`main.tex:149–151`): any fixed-width `B`-bit data
structure supporting `subset-rank` or `subset-select` on length-`n`, size `N = n * k` degenerate
strings over `Fin σ` (`1 ≤ k < σ`) satisfies `n * k * log₂((σ - k) / k) ≤ B`. -/
theorem section4_uniform_block_bound {n k σ B : ℕ} (hk1 : 1 ≤ k) (hkσ : k < σ)
    (hDS : Nonempty (SubsetRankStructure n (n * k) σ B) ∨
      Nonempty (SubsetSelectStructure n (n * k) σ B)) :
    ((n * k : ℕ) : ℝ) * Real.logb 2 (((σ : ℝ) - (k : ℝ)) / (k : ℝ)) ≤ (B : ℝ) := by
  have hcard_le : (Nat.choose σ k) ^ n ≤ 2 ^ B := by
    rw [← card_uniformBlockClass n k σ]
    rcases hDS with hD | hD
    · obtain ⟨D⟩ := hD
      let enc : UniformBlockClass n k σ → Cslib.BitString B :=
        fun X ↦ D.encode X.1 (size_of_uniformBlockClass X)
      have hinj : Function.Injective enc := by
        intro X₁ X₂ heq
        apply Subtype.ext
        apply DegenerateString.ext_of_subsetRank
        intro i hi c
        rw [← D.rank_correct X₁.1 _ i c hi, ← D.rank_correct X₂.1 _ i c hi]
        exact congrFun (congrFun (congrArg D.queryRank heq) i) c
      exact card_le_two_pow_of_inj_bitString enc hinj
    · obtain ⟨D⟩ := hD
      let enc : UniformBlockClass n k σ → Cslib.BitString B :=
        fun X ↦ D.encode X.1 (size_of_uniformBlockClass X)
      have hinj : Function.Injective enc := by
        intro X₁ X₂ heq
        apply Subtype.ext
        apply DegenerateString.ext_of_subsetSelect
        intro i c hi
        rw [← D.select_correct X₁.1 _ i c hi, ← D.select_correct X₂.1 _ i c hi]
        exact congrFun (congrFun (congrArg D.querySelect heq) i) c
      exact card_le_two_pow_of_inj_bitString enc hinj
  have hch_pos : 1 ≤ Nat.choose σ k := Nat.choose_pos (by omega)
  have hlog := logb_le_of_le_two_pow (Nat.one_le_pow n _ hch_pos) hcard_le
  have hbase_pos : (0 : ℝ) < ((σ : ℝ) - (k : ℝ)) / (k : ℝ) := by
    have h1 : (0 : ℝ) < (σ : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (σ : ℝ) := by exact_mod_cast hkσ
      linarith
    have h2 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    exact div_pos h1 h2
  have hbin := choose_ge_sub_div_pow (σ := σ) hk1 (by omega)
  have hpow_le : ((((σ : ℝ) - (k : ℝ)) / (k : ℝ)) ^ k) ^ n ≤ ((Nat.choose σ k : ℝ) ^ n) :=
    pow_le_pow_left₀ (pow_nonneg hbase_pos.le k) hbin n
  have hlog_step : ((n * k : ℕ) : ℝ) * Real.logb 2 (((σ : ℝ) - (k : ℝ)) / (k : ℝ)) ≤
      Real.logb 2 (((Nat.choose σ k) ^ n : ℕ) : ℝ) := by
    have h1 : Real.logb 2 (((((σ : ℝ) - (k : ℝ)) / (k : ℝ)) ^ k) ^ n) ≤
        Real.logb 2 ((Nat.choose σ k : ℝ) ^ n) :=
      Real.logb_le_logb_of_le one_lt_two (pow_pos (pow_pos hbase_pos k) n) hpow_le
    rw [Real.logb_pow, Real.logb_pow] at h1
    rw [Nat.cast_pow, Nat.cast_mul]
    linarith
  linarith

/-- **Sharp asymptotic condition for Section 4 (`main.tex:152`)**:
when `k(N) ≥ 1`, `2 * k(N) ≤ σ(N)` eventually, and `log₂(k(N)) = o(log₂(σ(N)))`
(for `k(N) = ⌊log₂ N⌋`, this is `log log N = o(log σ)`), the Section 4 uniform-block bound
satisfies `N log₂((σ - k)/k) = N log₂ σ - o(N log₂ σ)`. -/
theorem section4_uniform_block_asymptotic (k σ : ℕ → ℕ)
    (hk1 : ∀ᶠ N in atTop, 1 ≤ k N)
    (h2k : ∀ᶠ N in atTop, 2 * k N ≤ σ N)
    (hlog : (fun N : ℕ ↦ Real.logb 2 (k N : ℝ)) =o[atTop] (fun N : ℕ ↦ Real.logb 2 (σ N : ℝ)))
    (hσ_inf : Tendsto (fun N : ℕ ↦ Real.logb 2 (σ N : ℝ)) atTop atTop) :
    (fun N : ℕ ↦ (N : ℝ) * Real.logb 2 (σ N : ℝ) -
        (N : ℝ) * Real.logb 2 (((σ N : ℝ) - (k N : ℝ)) / (k N : ℝ)))
      =o[atTop] (fun N : ℕ ↦ (N : ℝ) * Real.logb 2 (σ N : ℝ)) := by
  rw [Asymptotics.isLittleO_iff] at hlog ⊢
  intro c hc
  have hlog_ev := hlog (c := c / 2) (by positivity)
  have hσ_ev : ∀ᶠ N in atTop, 2 / c ≤ Real.logb 2 (σ N : ℝ) :=
    hσ_inf.eventually_ge_atTop (2 / c)
  filter_upwards [hk1, h2k, hlog_ev, hσ_ev] with N hk1N h2kN hlogN hσN
  have hk_pos : (0 : ℝ) < (k N : ℝ) := by exact_mod_cast hk1N
  have hσ_ge_2k : (2 : ℝ) * (k N : ℝ) ≤ (σ N : ℝ) := by exact_mod_cast h2kN
  have hσ_pos : (0 : ℝ) < (σ N : ℝ) := by linarith
  have hsub_ge : (σ N : ℝ) / 2 ≤ (σ N : ℝ) - (k N : ℝ) := by linarith
  have hsub_pos : (0 : ℝ) < (σ N : ℝ) - (k N : ℝ) := by linarith
  have hsub_le : (σ N : ℝ) - (k N : ℝ) ≤ (σ N : ℝ) := by linarith
  have hlogσ_pos : 0 < Real.logb 2 (σ N : ℝ) := by
    have : (0 : ℝ) < 2 / c := by positivity
    linarith
  have hlogk_nonneg : 0 ≤ Real.logb 2 (k N : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hk1N)
  have hlog_div : Real.logb 2 (((σ N : ℝ) - (k N : ℝ)) / (k N : ℝ)) =
      Real.logb 2 ((σ N : ℝ) - (k N : ℝ)) - Real.logb 2 (k N : ℝ) :=
    Real.logb_div hsub_pos.ne' hk_pos.ne'
  have hlog_sub_ge : Real.logb 2 (σ N : ℝ) - 1 ≤ Real.logb 2 ((σ N : ℝ) - (k N : ℝ)) := by
    have h := Real.logb_le_logb_of_le one_lt_two (by positivity : (0 : ℝ) < (σ N : ℝ) / 2) hsub_ge
    rw [Real.logb_div hσ_pos.ne' (by norm_num), Real.logb_self_eq_one one_lt_two] at h
    exact h
  have hlog_sub_le : Real.logb 2 ((σ N : ℝ) - (k N : ℝ)) ≤ Real.logb 2 (σ N : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two hsub_pos hsub_le
  have hdiff_nonneg : 0 ≤ Real.logb 2 (σ N : ℝ) -
      Real.logb 2 (((σ N : ℝ) - (k N : ℝ)) / (k N : ℝ)) := by
    rw [hlog_div]; linarith
  have hdiff_le : Real.logb 2 (σ N : ℝ) -
      Real.logb 2 (((σ N : ℝ) - (k N : ℝ)) / (k N : ℝ)) ≤
      1 + Real.logb 2 (k N : ℝ) := by
    rw [hlog_div]; linarith
  rw [Real.norm_of_nonneg hlogk_nonneg, Real.norm_of_nonneg hlogσ_pos.le] at hlogN
  have h1_le : 1 ≤ (c / 2) * Real.logb 2 (σ N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hσN (by positivity : 0 ≤ c / 2)
    have hcancel : (c / 2) * (2 / c) = 1 := by field_simp
    linarith
  have hbound : Real.logb 2 (σ N : ℝ) -
      Real.logb 2 (((σ N : ℝ) - (k N : ℝ)) / (k N : ℝ)) ≤
      c * Real.logb 2 (σ N : ℝ) := by linarith
  have hfactor : (N : ℝ) * Real.logb 2 (σ N : ℝ) -
      (N : ℝ) * Real.logb 2 (((σ N : ℝ) - (k N : ℝ)) / (k N : ℝ)) =
      (N : ℝ) * (Real.logb 2 (σ N : ℝ) -
        Real.logb 2 (((σ N : ℝ) - (k N : ℝ)) / (k N : ℝ))) := by ring
  rw [hfactor, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hdiff_nonneg),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hlogσ_pos.le)]
  calc (N : ℝ) * (Real.logb 2 (σ N : ℝ) -
        Real.logb 2 (((σ N : ℝ) - (k N : ℝ)) / (k N : ℝ)))
      ≤ (N : ℝ) * (c * Real.logb 2 (σ N : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg N)
    _ = c * ((N : ℝ) * Real.logb 2 (σ N : ℝ)) := by ring

/-- **Counterexample to the intermediate asymptotic step in Section 4 (`main.tex:143, 152`)**:
for `N(m) = 2 ^ m` and `σ(m) = m ^ 2` (`m ≥ 4`), `log₂ N(m) = m` is an integer,
`σ(m) / log₂ N(m) = m → ∞` (so `σ = ω(log N)` holds), yet
`N log₂((σ - log N) / log N) < (1 / 2) N log₂ σ`, so the remainder is at least
`(1 / 2) N log₂ σ` and fails to be `o(N log₂ σ)`.
Theorem 2 itself remains unconditionally true via `theorem_2_rank_exact` and
`theorem_2_select_exact`. -/
theorem section4_omega_log_counterexample :
    Tendsto (fun m : ℕ ↦ ((m ^ 2 : ℕ) : ℝ) / (m : ℝ)) atTop atTop ∧
    ¬ ((fun m : ℕ ↦ ((2 ^ m : ℕ) : ℝ) * Real.logb 2 ((m ^ 2 : ℕ) : ℝ) -
        ((2 ^ m : ℕ) : ℝ) * Real.logb 2 ((((m ^ 2 : ℕ) : ℝ) - (m : ℝ)) / (m : ℝ)))
      =o[atTop] (fun m : ℕ ↦ ((2 ^ m : ℕ) : ℝ) * Real.logb 2 ((m ^ 2 : ℕ) : ℝ))) := by
  constructor
  · have heq : ∀ᶠ m : ℕ in atTop, ((m ^ 2 : ℕ) : ℝ) / (m : ℝ) = (m : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      push_cast
      field_simp
    exact tendsto_natCast_atTop_atTop.congr' (heq.mono fun _ h ↦ h.symm)
  · intro ho
    rw [Asymptotics.isLittleO_iff] at ho
    have hev := ho (c := 1 / 4) (by norm_num)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    set m := max M 4
    have hm4 : 4 ≤ m := le_max_right M 4
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have hfrac : (((m ^ 2 : ℕ) : ℝ) - (m : ℝ)) / (m : ℝ) = (m : ℝ) - 1 := by
      push_cast
      field_simp
    have hlog_sq : Real.logb 2 ((m ^ 2 : ℕ) : ℝ) = 2 * Real.logb 2 (m : ℝ) := by
      rw [Nat.cast_pow, Real.logb_pow]
      norm_num
    have hlog_lt : Real.logb 2 ((m : ℝ) - 1) ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two (by
        have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
        linarith) (by linarith)
    have hlogm_pos : 0 < Real.logb 2 (m : ℝ) :=
      Real.logb_pos one_lt_two (by
        have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
        linarith)
    have hbound := hM m (le_max_left M 4)
    rw [hfrac, hlog_sq] at hbound
    have hdiff : ((2 ^ m : ℕ) : ℝ) * (2 * Real.logb 2 (m : ℝ)) -
        ((2 ^ m : ℕ) : ℝ) * Real.logb 2 ((m : ℝ) - 1) ≥
        ((2 ^ m : ℕ) : ℝ) * Real.logb 2 (m : ℝ) := by
      nlinarith
    rw [Real.norm_of_nonneg (by nlinarith),
      Real.norm_of_nonneg (by positivity)] at hbound
    nlinarith

/-! ## Explicit Matrix-Representation Non-Vacuity Witnesses (`main.tex:170`) -/

/-- Encode a degenerate string `X : DegenerateString n σ` as its `n * σ`-bit incidence matrix. -/
private def matrixEncode {n σ : ℕ} (X : DegenerateString n σ) : Cslib.BitString (n * σ) :=
  fun k ↦
    if hσ : 0 < σ then
      decide (⟨k.val % σ, Nat.mod_lt _ hσ⟩ ∈ X ⟨k.val / σ, (Nat.div_lt_iff_lt_mul hσ).mpr k.isLt⟩)
    else false

/-- Recover `X` from its `n * σ`-bit incidence matrix. -/
private def matrixDecode {n σ : ℕ} (bits : Cslib.BitString (n * σ)) : DegenerateString n σ :=
  fun i ↦ Finset.univ.filter fun c : Fin σ ↦
    bits ⟨i.val * σ + c.val, by
      calc i.val * σ + c.val < i.val * σ + σ := Nat.add_lt_add_left c.isLt _
        _ = (i.val + 1) * σ := by ring
        _ ≤ n * σ := Nat.mul_le_mul_right σ i.isLt⟩ = true

private theorem matrixDecode_encode {n σ : ℕ} (X : DegenerateString n σ) :
    matrixDecode (matrixEncode X) = X := by
  funext i
  ext c
  have hσ : 0 < σ := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact Fin.elim0 c)
  simp only [matrixDecode, matrixEncode, Finset.mem_filter, Finset.mem_univ, true_and,
    hσ, ↓reduceDIte, decide_eq_true_eq]
  have hdiv : (i.val * σ + c.val) / σ = i.val := by
    rw [Nat.mul_comm _ σ, Nat.mul_add_div hσ, Nat.div_eq_of_lt c.isLt, add_zero]
  have hmod : (i.val * σ + c.val) % σ = c.val := by
    rw [Nat.mul_comm _ σ, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  have h1 : (⟨(i.val * σ + c.val) % σ, Nat.mod_lt _ hσ⟩ : Fin σ) = c := Fin.ext hmod
  have h2 : (⟨(i.val * σ + c.val) / σ, (Nat.div_lt_iff_lt_mul hσ).mpr (by
      calc i.val * σ + c.val < i.val * σ + σ := Nat.add_lt_add_left c.isLt _
        _ = (i.val + 1) * σ := by ring
        _ ≤ n * σ := Nat.mul_le_mul_right σ i.isLt)⟩ : Fin n) = i := Fin.ext hdiv
  rw [h1, h2]

/-- Explicit `n * σ`-bit incidence-matrix `SubsetRankStructure` witnessing non-vacuity for all
`n, N, σ`. -/
def matrixSubsetRankStructure (n N σ : ℕ) : SubsetRankStructure n N σ (n * σ) where
  encode X _ := matrixEncode X
  queryRank bits i c := (matrixDecode bits).subsetRank i c
  rank_correct X _ i c _ := by rw [matrixDecode_encode]

/-- Explicit `n * σ`-bit incidence-matrix `SubsetSelectStructure` witnessing non-vacuity for all
`n, N, σ`. -/
def matrixSubsetSelectStructure (n N σ : ℕ) : SubsetSelectStructure n N σ (n * σ) where
  encode X _ := matrixEncode X
  querySelect bits i c := (matrixDecode bits).subsetSelect i c
  select_correct X _ i c _ := by rw [matrixDecode_encode]

/-- Explicit variable-length `≤ n * σ`-bit `VarLenSubsetRankStructure` witness. -/
def matrixVarLenSubsetRankStructure (n N σ : ℕ) : VarLenSubsetRankStructure n N σ (n * σ) where
  encode X _ := ⟨List.ofFn (matrixEncode X), by simp⟩
  queryRank s i c :=
    (matrixDecode (fun k ↦ s.1.getD k.val false)).subsetRank i c
  rank_correct X _ i c _ := by
    have hfun : (fun k : Fin (n * σ) ↦ (List.ofFn (matrixEncode X)).getD k.val false) =
        matrixEncode X := by
      funext k
      simp [List.getD_eq_getElem?_getD]
    rw [hfun, matrixDecode_encode]

/-- Explicit variable-length `≤ n * σ`-bit `VarLenSubsetSelectStructure` witness. -/
def matrixVarLenSubsetSelectStructure (n N σ : ℕ) :
    VarLenSubsetSelectStructure n N σ (n * σ) where
  encode X _ := ⟨List.ofFn (matrixEncode X), by simp⟩
  querySelect s i c :=
    (matrixDecode (fun k ↦ s.1.getD k.val false)).subsetSelect i c
  select_correct X _ i c _ := by
    have hfun : (fun k : Fin (n * σ) ↦ (List.ofFn (matrixEncode X)).getD k.val false) =
        matrixEncode X := by
      funext k
      simp [List.getD_eq_getElem?_getD]
    rw [hfun, matrixDecode_encode]

/-- Length bound for non-empty-set degenerate strings: `X.emptyCount = 0 → n ≤ X.size`. -/
theorem len_le_size_of_emptyCount_zero {n σ : ℕ} {X : DegenerateString n σ}
    (h0 : X.emptyCount = 0) : n ≤ X.size := by
  have hpos : ∀ i : Fin n, 1 ≤ (X i).card := fun i ↦
    Finset.card_pos.mpr ((X.emptyCount_eq_zero_iff.mp h0) i)
  calc n = ∑ _i : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n, (X i).card := Finset.sum_le_sum fun i _ ↦ hpos i
    _ = X.size := rfl

/-- Explicit `(N * σ)`-bit `NoEmptySubsetRankStructure` witness (padding lengths `n ≤ N` with
trailing empty rows, which never alter `subsetRank i c` for `i ≤ n`). -/
def matrixNoEmptySubsetRankStructure (N σ : ℕ) : NoEmptySubsetRankStructure N σ (N * σ) where
  encode n X hN h0 :=
    let Xpad : DegenerateString N σ :=
      fun i ↦ if h : i.val < n then X ⟨i.val, h⟩ else ∅
    matrixEncode Xpad
  queryRank bits i c := (matrixDecode bits).subsetRank i c
  rank_correct n X hN h0 i c hi := by
    have hnN : n ≤ N := hN ▸ len_le_size_of_emptyCount_zero h0
    rw [matrixDecode_encode]
    rw [DegenerateString.subsetRank_eq_card, DegenerateString.subsetRank_eq_card]
    refine Finset.card_bij (fun j hj ↦ ⟨j.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        omega⟩) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hjn : j.val < n := by omega
      simp only [hjn, ↓reduceDIte] at hj
      exact ⟨hj.1, hj.2⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.isLt, ↓reduceDIte]
      exact hj

private theorem list_eq_of_perm_pairwise_lt_lb {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂)
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t ih =>
    cases l₂ with
    | nil => exact hp.symm.nil_eq.symm
    | cons b u =>
      have h1' := List.pairwise_cons.mp h1
      have h2' := List.pairwise_cons.mp h2
      have hab : a = b := by
        have ha_in : a ∈ b :: u := hp.subset (List.mem_cons_self ..)
        have hb_in : b ∈ a :: t := hp.symm.subset (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha_in with rfl | ha_u
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_t
          · rfl
          · have := h1'.1 b hb_t; have := h2'.1 a ha_u; omega
      subst hab
      exact congrArg (a :: ·) (ih ((List.perm_cons a).mp hp) h1'.2 h2'.2)

/-- Explicit `(N * σ)`-bit `NoEmptySubsetSelectStructure` witness. -/
def matrixNoEmptySubsetSelectStructure (N σ : ℕ) : NoEmptySubsetSelectStructure N σ (N * σ) where
  encode n X hN h0 :=
    let Xpad : DegenerateString N σ :=
      fun i ↦ if h : i.val < n then X ⟨i.val, h⟩ else ∅
    matrixEncode Xpad
  querySelect bits i c := (matrixDecode bits).subsetSelect i c
  select_correct n X hN h0 i c hi := by
    have hnN : n ≤ N := hN ▸ len_le_size_of_emptyCount_zero h0
    rw [matrixDecode_encode]
    let Xpad : DegenerateString N σ :=
      fun j ↦ if h : j.val < n then X ⟨j.val, h⟩ else ∅
    have hpos : bitPositions (fun j : Fin N ↦ decide (c ∈ Xpad j)) true =
        bitPositions (fun j : Fin n ↦ decide (c ∈ X j)) true := by
      have h1 := bitPositions_pairwise_lt (fun j : Fin N ↦ decide (c ∈ Xpad j)) true
      have h2 := bitPositions_pairwise_lt (fun j : Fin n ↦ decide (c ∈ X j)) true
      apply list_eq_of_perm_pairwise_lt_lb _ h1 h2
      refine (List.perm_ext_iff_of_nodup (h1.imp Nat.ne_of_lt) (h2.imp Nat.ne_of_lt)).mpr ?_
      intro p
      rw [mem_bitPositions_iff, mem_bitPositions_iff]
      simp only [decide_eq_true_eq, Xpad]
      constructor
      · rintro ⟨hpN, hc⟩
        by_cases hpn : p < n
        · simp only [hpn, ↓reduceDIte] at hc
          exact ⟨hpn, hc⟩
        · simp only [hpn, ↓reduceDIte] at hc
          exact (Finset.notMem_empty c hc).elim
      · rintro ⟨hpn, hc⟩
        exact ⟨by omega, by simp only [hpn, ↓reduceDIte]; exact hc⟩
    exact DegenerateString.subsetSelect_congr_positions hpos

end Papers.arxiv_2310_19702
