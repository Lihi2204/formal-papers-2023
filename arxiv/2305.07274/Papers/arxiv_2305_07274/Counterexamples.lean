module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Chrisnata, Han Mao Kiah, Van Long
   Phuoc Pham, "Deletion Correcting Codes for Efficient DNA Synthesis", arXiv:2305.07274 (v1),
   https://arxiv.org/abs/2305.07274. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07274.BlockEncoder
public import Papers.arxiv_2305_07274.DirectEncoder
public import Papers.arxiv_2305_07274.SpecialEncoder
public import Papers.arxiv_2305_07274.SystematicEncoder

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples and Algorithmic Witnesses for `arXiv:2305.07274v1`

This module provides machine-checked counterexamples and concrete witnesses on canonical carriers
(`Fin n → Fin 4`, `ZMod n`, `List (Fin 4)`) verifying every formalization note in
`Papers/arxiv-2305.07274/README.md` (`## Formalization Notes`):

1. **Algorithms `\ref{alg:encoder}` and `\ref{alg:decoder}`**
   (`Deletion_Correcting_Codes_arxiv.tex:531, 551–552`): storing ${\rm VT}(\tilde{\bx}) \bmod n$
   instead of ${\rm VT}(\tilde{\bx}) \bmod m$ fails to preserve the $\mathbb{Z}_m$ VT syndrome
   invariant, and swapping $a$ and $b$ in Algorithm `\ref{alg:decoder}` attempts to store a
   $\mathbb{Z}_m$ syndrome ($m = 6$, residue $5$) in a single quaternary symbol
   $c_{m+4} \in \Sigma$.
2. **Algorithm `\ref{alg:constraineddecoder}`** (`Deletion_Correcting_Codes_arxiv.tex:730, 732`):
   at $m = 1, r = 2, n = 8$, boundary insertions and prefix deletions on complemented and
   uncomplemented codewords violate the literal Step 2 and Step 4 marker/complementation tests.
3. **Algorithms `\ref{alg:unranking2}`, `\ref{alg:ranking2}`, and Theorem
   `\ref{thm:directencoder}`** (`Deletion_Correcting_Codes_arxiv.tex:781, 791, 825`): passing rank
   $j$ instead of branch index $k \in \{1, 2, 3, 4\}$ in Step 5 of Algorithm `\ref{alg:unranking2}`,
   returning wildcard $*$ at $\ell = 1$ in Algorithm `\ref{alg:ranking2}`, and the $+ 2$ vs $+ 3$
   redundancy constant at $n = 3, T = 12$.
4. **Sections III-A and III-B (`Deletion_Correcting_Codes_arxiv.tex:521, 538–541, 705, 740–742`)**:
   when $\lceil \log_2 n \rceil$ is odd — including $n = 8, r = 2$ ($\lceil \log_2 8 \rceil = 3$,
   where ${\rm ENC}^\vH$ at $m = 3$ has redundancy $10 > 9 = \lceil \log_2 8 \rceil + 6$ and
   ${\rm ENC}^\vB$ at $m = 1$ has redundancy $14 > 13 = \lceil \log_2 8 \rceil + 10$), $n = 32,
   r = 3$, and the benchmark length $n = 127, r = 4$ — the bit redundancies equal
   $\lceil \log_2 n \rceil + 7$ and $\lceil \log_2 n \rceil + 11$, refuting unconditional
   $\le \lceil \log_2 n \rceil + 6$ and $\le \lceil \log_2 n \rceil + 10$.
5. **Algorithms `\ref{alg:unranking}`, `\ref{alg:constrainedencoderquad}`, and
   `\ref{alg:directencoder}`** (`Deletion_Correcting_Codes_arxiv.tex:633–634, 659, 663–665,
   805–806`): summation-index $A(n - 1, T - k)$ vs $A(n - 1, T - i)$ at $n = 2, T = 5$, exponent
   $2^{\ell - i}$ vs $2^{m - i}$ at $\ell = 1, m = 2$, shorthand $\log_4 n$ vs
   $\lceil \log_4 n \rceil$ at $n = 11$, and 0-based `bitsToNat` vs 1-based unranking domain
   `{1, ..., N}`.
-/

namespace Papers.arxiv_2305_07274

public section

/-- Counterexample to Step 4 of Algorithm `\ref{alg:encoder}` (`mod n` vs `mod m`) and Steps 3–4
of Algorithm `\ref{alg:decoder}` (swapping `a` and `b` so `a = c_{m+4} ∈ Σ` is a single symbol),
satisfying the standing relation `m = n - ⌈log_4 n⌉ - 3` at `m = 6, n = 11` (`⌈log_4 11⌉ = 2`):
1. For `x = (1, 2, 2, 2, 2, 2) ∈ Σ^6`, `VT(x̃) = 15`, so `(15 % 11) % 6 = 4 ≠ 3 = 15 % 6`.
2. For `y = (1, 1, 1, 2, 1, 1) ∈ Σ^6`, `VT(ỹ) % 6 = 5`, which cannot be represented by a single
   quaternary symbol `s : Fin 4` (`s.val < 4`). -/
theorem counterexample_alg_encoder_mod_n_vs_mod_m :
    let x : Fin 6 → Fin 4 := ![0, 1, 1, 1, 1, 1]
    let y : Fin 6 → Fin 4 := ![0, 0, 0, 1, 0, 0]
    binVTSyndrome (auxBinSeq x) = 15 ∧
      (binVTSyndrome (auxBinSeq x) % 11) % 6 ≠ binVTSyndrome (auxBinSeq x) % 6 ∧
      binVTSyndrome (auxBinSeq y) % 6 = 5 ∧
      ¬ (∃ s : Fin 4, s.val = binVTSyndrome (auxBinSeq y) % 6) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · rintro ⟨s, hs⟩
    fin_cases s
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)

/-- Counterexample to Steps 2 and 4 of Algorithm `\ref{alg:constraineddecoder}` (`ℓ = n ± 1`),
satisfying `2m = 2n - 2⌈log_4 n⌉ - 10` at `m = 1, r = 2` (`n = 8`, `⌈log_4 8⌉ = 2`):
1. For `x₁ = ![0, 1]`, `encBSuffixNorm 1 2 (by omega) x₁ = 16` (`5 * (2 + 4) < 2 * 16`, suffix
   complemented), and `c₁ = encB 1 2 (by omega) x₁ = ![1, 2, 1, 2, 3, 0, 0, 0]`:
   - Appending `1` at position `9 = n + 1` (outside the first `m + 3 = 4` positions) yields
     `w₁ = List.ofFn c₁ ++ [1]` of length `9` with `w₁[2] ≠ w₁[3]` (triggering literal Step 2)
     yet `diffWord w₁Vec (Fin.last 8) = 0 ≠ 3` (failing Step 2's `c'_{n+1} = 4` check despite
     suffix complementation).
   - Deleting position `0` (inside the first `m + 1 = 2` positions) yields
     `w_del = (List.ofFn c₁).drop 1` of length `7` with `w_del[1] ≠ w_del[2]` (missing literal
     Step 4's `c_{m+1} = c_{m+2}` trigger).
2. For `x₀ = 0`, `encBSuffixNorm 1 2 (by omega) x₀ = 13` (`¬ (5 * (2 + 4) < 2 * 13)`, suffix
   uncomplemented), and `c₀ = encB 1 2 (by omega) x₀ = ![0, 1, 3, 3, 2, 0, 1, 2]`:
   - Appending `c₀ (Fin.last 7)` at position `9 = n + 1` yields
     `w₀ = List.ofFn c₀ ++ [c₀ (Fin.last 7)]` of length `9` with `diffWord c₀ (Fin.last 7) = 0`
     (`c'_n = 1`) yet `diffWord w₀Vec (Fin.last 8) = 3` (`c'_{n+1} = 4`), falsely triggering
     suffix complementation in Step 2. -/
theorem counterexample_alg_constraineddecoder_boundary_indel :
    let x₁ : Fin 2 → ZMod 2 := ![0, 1]
    let c₁ : Fin 8 → Fin 4 := encB 1 2 (by omega) x₁
    let w₁ : List (Fin 4) := List.ofFn c₁ ++ [1]
    let w₁Vec : Fin 9 → Fin 4 := fun i ↦ w₁[i.val]'(by simp [w₁])
    let w_del : List (Fin 4) := (List.ofFn c₁).drop 1
    let x₀ : Fin 2 → ZMod 2 := 0
    let c₀ : Fin 8 → Fin 4 := encB 1 2 (by omega) x₀
    let w₀ : List (Fin 4) := List.ofFn c₀ ++ [c₀ (Fin.last 7)]
    let w₀Vec : Fin 9 → Fin 4 := fun i ↦ w₀[i.val]'(by simp [w₀])
    encBSuffixNorm 1 2 (by omega) x₁ = 16 ∧
      5 * (2 + 4) < 2 * encBSuffixNorm 1 2 (by omega) x₁ ∧
      w₁.length = 9 ∧
      w₁[2]'(by simp [w₁]) ≠ w₁[3]'(by simp [w₁]) ∧
      diffWord w₁Vec (Fin.last 8) ≠ 3 ∧
      w_del.length = 7 ∧
      w_del[1]'(by simp [w_del]) ≠ w_del[2]'(by simp [w_del]) ∧
      encBSuffixNorm 1 2 (by omega) x₀ = 13 ∧
      ¬ (5 * (2 + 4) < 2 * encBSuffixNorm 1 2 (by omega) x₀) ∧
      w₀.length = 9 ∧
      diffWord c₀ (Fin.last 7) = 0 ∧
      diffWord w₀Vec (Fin.last 8) = 3 := by
  intro x₁ c₁ w₁ w₁Vec w_del x₀ c₀ w₀ w₀Vec
  have hcomp : ∀ a : Fin 4, compSym a = ![3, 2, 1, 0] a := by
    intro a
    rcases compSym_values with ⟨a0, a1, a2, a3⟩
    fin_cases a
    · simp [a0]
    · simp [a1]
    · simp [a2]
    · simp [a3]
  have hy1 : (wordQuatToBits 1).symm x₁ = ![1] := by
    rw [Equiv.symm_apply_eq]
    ext i
    rw [wordQuatToBits_apply]
    fin_cases i
    · simp [x₁, quatToBits_one]
    · simp [x₁, quatToBits_one]
  have h21 : invDiffWord (Fin.snoc (diffWord ![1]) 0) = ![1, 2] := by
    rw [← diffWordEquiv_symm_apply, Equiv.symm_apply_eq]
    ext i
    rw [diffWordEquiv_apply]
    fin_cases i
    · decide
    · decide
  have hif1 :
      (if 5 * (1 + 1) < 2 * wordNorm (Fin.snoc (diffWord ![1]) 0) then
        compWord (Fin.snoc (diffWord ![1]) 0)
      else Fin.snoc (diffWord ![1]) 0) = Fin.snoc (diffWord ![1]) 0 := by
    decide
  have hstep1 : encHStep1 1 2 (by omega) ![1, 2] = ![1, 2, 0, 0, 0, 0, 1] := by
    unfold encHStep1
    rw [encH_def]
    simp only [binVTSyndrome_eq, natToQuatDigits_apply]
    ext i
    fin_cases i
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hraw1 : encBSuffixRaw 1 2 (by omega) x₁ = ![1, 0, 1, 3, 3, 3, 0, 0] := by
    unfold encBSuffixRaw encBPrefixWord
    rw [hy1]
    dsimp only
    rw [hif1, h21, hstep1]
    decide
  have hnorm1 : encBSuffixNorm 1 2 (by omega) x₁ = 16 := by
    unfold encBSuffixNorm
    rw [hraw1]
    decide
  have hc1 : c₁ = ![1, 2, 1, 2, 3, 0, 0, 0] := by
    apply (diffWordEquiv 8).injective
    rw [diffWordEquiv_apply, diffWordEquiv_apply]
    have hd : diffWord ![1, 2, 1, 2, 3, 0, 0, 0] = ![1, 0, 2, 0, 0, 0, 3, 3] := by decide
    rw [hd]
    dsimp only [c₁, encB]
    rw [diffWord_invDiffWord]
    unfold encBDiffWord
    rw [hnorm1, hraw1]
    simp only [hcomp]
    ext i
    fin_cases i
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hy0 : (wordQuatToBits 1).symm x₀ = ![0] := by
    rw [Equiv.symm_apply_eq]
    ext i
    rw [wordQuatToBits_apply]
    fin_cases i
    · simp [x₀, quatToBits_zero]
    · simp [x₀, quatToBits_zero]
  have h20 : invDiffWord (Fin.snoc (diffWord ![0]) 0) = ![0, 1] := by
    rw [← diffWordEquiv_symm_apply, Equiv.symm_apply_eq]
    ext i
    rw [diffWordEquiv_apply]
    fin_cases i
    · decide
    · decide
  have hif0 :
      (if 5 * (1 + 1) < 2 * wordNorm (Fin.snoc (diffWord ![0]) 0) then
        compWord (Fin.snoc (diffWord ![0]) 0)
      else Fin.snoc (diffWord ![0]) 0) = Fin.snoc (diffWord ![0]) 0 := by
    decide
  have hstep0 : encHStep1 1 2 (by omega) ![0, 1] = ![0, 1, 3, 3, 2, 0, 1] := by
    unfold encHStep1
    rw [encH_def]
    simp only [binVTSyndrome_eq, natToQuatDigits_apply]
    ext i
    fin_cases i
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hraw0 : encBSuffixRaw 1 2 (by omega) x₀ = ![0, 0, 1, 3, 2, 1, 0, 0] := by
    unfold encBSuffixRaw encBPrefixWord
    rw [hy0]
    dsimp only
    rw [hif0, h20, hstep0]
    decide
  have hnorm0 : encBSuffixNorm 1 2 (by omega) x₀ = 13 := by
    unfold encBSuffixNorm
    rw [hraw0]
    decide
  have hc0 : c₀ = ![0, 1, 3, 3, 2, 0, 1, 2] := by
    apply (diffWordEquiv 8).injective
    rw [diffWordEquiv_apply, diffWordEquiv_apply]
    have hd : diffWord ![0, 1, 3, 3, 2, 0, 1, 2] = ![0, 0, 1, 3, 2, 1, 0, 0] := by decide
    rw [hd]
    dsimp only [c₀, encB]
    rw [diffWord_invDiffWord]
    unfold encBDiffWord
    rw [hnorm0, hraw0]
    simp only [hcomp]
    ext i
    fin_cases i
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  refine ⟨hnorm1, by omega, by simp [w₁], ?_, ?_, by simp [w_del], ?_, hnorm0, by omega,
    by simp [w₀], ?_, ?_⟩
  · change (List.ofFn c₁ ++ [1])[2] ≠ (List.ofFn c₁ ++ [1])[3]
    rw [hc1]
    decide
  · change diffWord (fun i : Fin 9 ↦ (List.ofFn c₁ ++ [1])[i.val]) (Fin.last 8) ≠ 3
    rw [hc1]
    decide
  · change ((List.ofFn c₁).drop 1)[1] ≠ ((List.ofFn c₁).drop 1)[2]
    rw [hc1]
    decide
  · rw [hc0]
    decide
  · change diffWord (fun i : Fin 9 ↦ (List.ofFn c₀ ++ [c₀ (Fin.last 7)])[i.val])
      (Fin.last 8) = 3
    rw [hc0]
    decide

/-- Counterexample to Step 5 of Algorithm `\ref{alg:unranking2}` (passing rank `j` instead of
branch index `k ∈ {1, 2, 3, 4}`) and Step 1 of Algorithm `\ref{alg:ranking2}` (returning wildcard
`α = *` instead of `1` when `ℓ = 1`):
1. At `n = 4, T = 16, a = 2, b = 0, α = 0`, the non-wildcard bucket
   `(directBucket 4 4 16 2 0 0).card = 6 ≥ 5` reaches Step 5 of Algorithm `\ref{alg:unranking2}`,
   so `j = 5` is a valid input rank in `{1, ..., |W_4(4, 16, 2, 1, 1)|}`, yet `5 ∉ {1, 2, 3, 4}`.
2. Even when `1 ≤ j ≤ 4`, passing `j` instead of `k` in Step 5 fails: inside the non-wildcard
   bucket `directBucket 3 3 12 0 0 3` (of cardinality `3`), the four sub-buckets for
   `i = 0, 1, 2, 3` have cardinalities `0, 1, 1, 1`, so input rank `j = 1` selects the 2nd branch
   (`i = 1`, 1-based `k = 2 ≠ 1`), whereas passing `j` (`0 : Fin 4`, 1-based `1`) recurses into
   the empty sub-bucket `(directSubBucket 3 3 12 0 0 3 0).card = 0`.
3. At `n = 1, T = 4, a = 0, b = 1`, `(directBucketStar 1 4 0 1).card = 1`, so the unique codeword
   `(1)` has rank `1`, whereas `none : Option (Fin 4)` (representing `*`) is not a rank. -/
theorem counterexample_alg_unranking2_and_ranking2 :
    5 ≤ (directBucket 4 4 16 2 0 0).card ∧
      ((directSubBucket 3 3 12 0 0 3 0).card = 0 ∧
        (directSubBucket 3 3 12 0 0 3 1).card = 1 ∧
        (directSubBucket 3 3 12 0 0 3 2).card = 1 ∧
        (directSubBucket 3 3 12 0 0 3 3).card = 1) ∧
      (directBucketStar 1 4 0 1).card = 1 ∧
      rankDirectStar 1 4 0 1 (fun _ ↦ 0) = 1 := by
  have hcard1 : (directBucketStar 1 4 0 1).card = 1 := by
    rw [directBucketStar_def]
    decide
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, hcard1, ?_⟩
  · simp only [directBucket_def, synthesisTime_eq_wordNorm_diffWord]
    decide
  · simp only [directSubBucket_def, directStepCost_def, directSyndromeOffset_def,
      directBucket_def, synthesisTime_eq_wordNorm_diffWord]
    decide
  · simp only [directSubBucket_def, directStepCost_def, directSyndromeOffset_def,
      directBucket_def, synthesisTime_eq_wordNorm_diffWord]
    decide
  · simp only [directSubBucket_def, directStepCost_def, directSyndromeOffset_def,
      directBucket_def, synthesisTime_eq_wordNorm_diffWord]
    decide
  · simp only [directSubBucket_def, directStepCost_def, directSyndromeOffset_def,
      directBucket_def, synthesisTime_eq_wordNorm_diffWord]
    decide
  · have hmem0 : (fun _ : Fin 1 ↦ (0 : Fin 4)) ∈ directBucketStar 1 4 0 1 := by
      rw [mem_directBucketStar_iff, synthesisTime_eq_wordNorm_diffWord]
      decide
    have hmem1 : unrankDirectStar 1 4 0 1 1 ∈ directBucketStar 1 4 0 1 :=
      unrankDirectStar_mem (by omega) 0 1 le_rfl (by omega)
    have heq : unrankDirectStar 1 4 0 1 1 = (fun _ : Fin 1 ↦ (0 : Fin 4)) :=
      Finset.card_le_one.mp (by omega) _ hmem1 _ hmem0
    rw [← heq]
    exact rankDirectStar_unrankDirectStar (by omega) 0 1 le_rfl (by omega)

/-- Counterexample to the `+ 2` redundancy constant in Theorem `\ref{thm:directencoder}`
(`Deletion_Correcting_Codes_arxiv.tex:825`):
For `n = 3, T = 12`, `synthCodeSize 3 12 = 64` (so `Nat.log 2 (synthCodeSize 3 12) = 6`), while
every bucket `tenengoltsVTSynthFinset 3 a b 12` has cardinality at most `6`. Hence for every
`a : ZMod 3`, `b : ZMod 4`, and `m : ℕ` with `2 ^ m ≤ (tenengoltsVTSynthFinset 3 a b 12).card`, we
have `m ≤ 2` and `¬ (codeRedundancy 3 (2 ^ m) ≤ 2 * 3 - ⌊log₂ 64⌋ + log₂ 3 + 2)`. -/
theorem counterexample_thm_directencoder_redundancy_plus_two :
    synthCodeSize 3 12 = 64 ∧
      (∀ (a : ZMod 3) (b : ZMod 4), (tenengoltsVTSynthFinset 3 a b 12).card ≤ 6) ∧
      ∀ (a : ZMod 3) (b : ZMod 4) (m : ℕ),
        2 ^ m ≤ (tenengoltsVTSynthFinset 3 a b 12).card →
        ¬ (codeRedundancy 3 (2 ^ m) ≤
          2 * (3 : ℝ) - (Nat.log 2 (synthCodeSize 3 12) : ℝ) + Real.logb 2 (3 : ℝ) + 2) := by
  have hcard : ∀ (a : ZMod 3) (b : ZMod 4), (tenengoltsVTSynthFinset 3 a b 12).card ≤ 6 := by
    decide
  have hsize : synthCodeSize 3 12 = 64 := by decide
  refine ⟨hsize, hcard, ?_⟩
  intro a b m hm
  rw [not_le]
  have hc6 := hcard a b
  have hm2 : m ≤ 2 := by
    by_contra hgt
    have h8 : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ m)
    norm_num at h8
    omega
  have hlog64 : Nat.log 2 (synthCodeSize 3 12) = 6 := by
    rw [hsize]
    decide
  have hred : codeRedundancy 3 (2 ^ m) = 6 - (m : ℝ) := by
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [codeRedundancy, Nat.cast_pow, h2, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  have hlog3_lt_2 : Real.logb 2 (3 : ℝ) < 2 := by
    calc Real.logb 2 (3 : ℝ)
        < Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
          Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)
            (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (2 : ℕ))
      _ = 2 := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          norm_num
  have hm_real : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
  rw [hlog64, hred]
  push_cast
  linarith

/-- Machine-checked `#8` counterexamples to the unconditional `+ 6` (`${\rm ENC}^\vH$`,
`Deletion_Correcting_Codes_arxiv.tex:521, 538–541`) and `+ 10` (`${\rm ENC}^\vB$`,
`Deletion_Correcting_Codes_arxiv.tex:705, 740–742`) bit-redundancy bounds whenever
`Nat.clog 2 n` is odd:
1. For every `n` with `¬ 2 ∣ Nat.clog 2 n`, `2 * (Nat.clog 4 n + 3) = Nat.clog 2 n + 7` and
   `2 * (Nat.clog 4 n + 5) = Nat.clog 2 n + 11`.
2. At `n = 8, r = 2` (`Nat.clog 2 8 = 3`, `Nat.clog 4 8 = 2`, `¬ 2 ∣ Nat.clog 2 8`):
   - `encH 3 2` (`m = 8 - 2 - 3 = 3`) is a valid systematic single-indel correcting encoder of
     exact bit redundancy `10 = Nat.clog 2 8 + 7`, refuting `≤ Nat.clog 2 8 + 6` (`10 ≤ 9`);
   - `encB 1 2` (`m = 8 - 2 - 5 = 1`, `2 * m = 2`, synthesis time `T = 20 = 2.5 * 8`) is a valid
     single-indel synthesis-constrained encoder of exact bit redundancy `14 = Nat.clog 2 8 + 11`,
     refuting `≤ Nat.clog 2 8 + 10` (`14 ≤ 13`).
3. At the paper's benchmark length `n = 127, r = 4` (`Nat.clog 2 127 = 7`, `Nat.clog 4 127 = 4`):
   - `encH 120 4` has redundancy `14 = Nat.clog 2 127 + 7`, refuting `≤ Nat.clog 2 127 + 6`;
   - `encB 118 4` has redundancy `18 = Nat.clog 2 127 + 11`, refuting `≤ Nat.clog 2 127 + 10`. -/
theorem counterexample_encH_encB_odd_clog :
    (∀ n : ℕ, ¬ 2 ∣ Nat.clog 2 n →
      2 * (Nat.clog 4 n + 3 : ℝ) = (Nat.clog 2 n : ℝ) + 7 ∧
        2 * (Nat.clog 4 n + 5 : ℝ) = (Nat.clog 2 n : ℝ) + 11) ∧
      Nat.clog 2 8 = 3 ∧
      Nat.clog 4 8 = 2 ∧
      ¬ 2 ∣ Nat.clog 2 8 ∧
      IsSystematicSingleIndelEncoder 3 8 (encH 3 2 (by decide)) ∧
      codeRedundancy 8 (Set.range (encH 3 2 (by decide))).ncard = 10 ∧
      ¬ (codeRedundancy 8 (Set.range (encH 3 2 (by decide))).ncard ≤
        (Nat.clog 2 8 : ℝ) + 6) ∧
      IsSingleIndelSynthEncoder 2 8 20 (encB 1 2 (by decide)) ∧
      codeRedundancy 8 (Set.range (encB 1 2 (by decide))).ncard = 14 ∧
      ¬ (codeRedundancy 8 (Set.range (encB 1 2 (by decide))).ncard ≤
        (Nat.clog 2 8 : ℝ) + 10) ∧
      Nat.clog 2 127 = 7 ∧
      Nat.clog 4 127 = 4 ∧
      ¬ (codeRedundancy 127 (Set.range (encH 120 4 (by decide))).ncard ≤
        (Nat.clog 2 127 : ℝ) + 6) ∧
      ¬ (codeRedundancy 127 (Set.range (encB 118 4 (by decide))).ncard ≤
        (Nat.clog 2 127 : ℝ) + 10) := by
  have hodd : ∀ n : ℕ, ¬ 2 ∣ Nat.clog 2 n →
      2 * (Nat.clog 4 n + 3 : ℝ) = (Nat.clog 2 n : ℝ) + 7 ∧
        2 * (Nat.clog 4 n + 5 : ℝ) = (Nat.clog 2 n : ℝ) + 11 := by
    intro n hn
    exact ⟨encH_redundancy_odd_clog hn, encB_redundancy_odd_clog hn⟩
  have h2_8 : Nat.clog 2 8 = 3 := by decide
  have h4_8 : Nat.clog 4 8 = 2 := by decide
  have hndiv8 : ¬ 2 ∣ Nat.clog 2 8 := by decide
  have hencH8 : IsSystematicSingleIndelEncoder 3 8 (encH 3 2 (by decide)) :=
    encH_isSystematicSingleIndelEncoder (m := 3) (r := 2) (by decide) (by decide)
  have hredH8 : codeRedundancy 8 (Set.range (encH 3 2 (by decide))).ncard = 10 := by
    have h := encH_range_redundancy (m := 3) (r := 2) (by decide) (by decide)
    norm_num at h
    exact h
  have hencB8 : IsSingleIndelSynthEncoder 2 8 20 (encB 1 2 (by decide)) :=
    encB_isSingleIndelSynthEncoder (m := 1) (r := 2) (T := 20) (by decide) (by decide) (by decide)
  have hredB8 : codeRedundancy 8 (Set.range (encB 1 2 (by decide))).ncard = 14 := by
    have h := encB_range_redundancy (m := 1) (r := 2) (by decide) (by decide)
    norm_num at h
    exact h
  have h2_127 : Nat.clog 2 127 = 7 := by decide
  have h4_127 : Nat.clog 4 127 = 4 := by decide
  have hredH127 : codeRedundancy 127 (Set.range (encH 120 4 (by decide))).ncard = 14 := by
    have h := encH_range_redundancy (m := 120) (r := 4) (by decide) (by decide)
    norm_num at h
    exact h
  have hredB127 : codeRedundancy 127 (Set.range (encB 118 4 (by decide))).ncard = 18 := by
    have h := encB_range_redundancy (m := 118) (r := 4) (by decide) (by decide)
    norm_num at h
    exact h
  refine ⟨hodd, h2_8, h4_8, hndiv8, hencH8, hredH8, ?_, hencB8, hredB8, ?_,
    h2_127, h4_127, ?_, ?_⟩
  · rw [hredH8, h2_8]
    norm_num
  · rw [hredB8, h2_8]
    norm_num
  · rw [hredH127, h2_127]
    norm_num
  · rw [hredB127, h2_127]
    norm_num

/-- Machine-checked counterexamples and algorithmic witnesses for the index and rounding
normalizations in Algorithms `\ref{alg:unranking}` (`Deletion_Correcting_Codes_arxiv.tex:633–634`),
`\ref{alg:constrainedencoderquad}` (`Deletion_Correcting_Codes_arxiv.tex:659, 663–665`), and
`\ref{alg:directencoder}` (`Deletion_Correcting_Codes_arxiv.tex:805–806`):
1. **Summation index `A(n - 1, T - k)` vs `A(n - 1, T - i)` in `alg:unranking`**: at `n = 2, T = 5`,
   `synthCodeSize 2 5 = 10` so rank `j = 7 ∈ {1, ..., 10}`, yet no `k ∈ {1, 2, 3, 4}` satisfies
   `7 ≤ ∑_{i=1}^k A(1, 5 - k)` (`max_k k * A(1, 5 - k) = 6 < 7`), and at `k = 3`, true prefix sum
   `prefixSynthCodeSize 1 5 3 = 7 ≠ 4 = ∑_{i=1}^2 A(1, 5 - 3)`.
2. **Binary weight `2^{ℓ - i}` vs `2^{m - i}` and shorthand `log_4 n` vs `⌈log_4 n⌉` in
   `alg:constrainedencoderquad`**: for `ℓ = 1` block of length `m = 2` on `b = ![0, 1]`,
   `bitsToNat b = 1`, whereas `∑_{i=1}^2 b_i 2^{ℓ - i} = 1 / 2 ∉ ℤ`; and at `n = 11` (`ℓ = 2,
   k = 3`), `¬ ∃ r : ℕ, 4 ^ r = 11` while `11 - Nat.clog 4 11 - 3 = 2 * 3`.
3. **0-based `bitsToNat` vs 1-based unranking domain `{1, ..., N}` in `alg:constrainedencoderquad`
   and `alg:directencoder`**: for `x₀ = (0 : Fin 1 → ZMod 2)`, `bitsToNat x₀ = 0`, which lies
   outside `Set.Icc 1 (synthCodeSize 3 6)` and `Set.Icc 1 (directBucketStar 2 5 1 1).card` (every
   `rankSynth` / `rankDirectStar` value on nonempty codewords is `≥ 1`), whereas the shifted index
   `bitsToNat x₀ + 1 = 1` lies in both 1-based domains and round-trips cleanly under `encC`/`decC`.
-/
theorem counterexample_alg_unranking_and_zero_based_indexing :
    synthCodeSize 2 5 = 10 ∧
      ¬ (∃ k ∈ Finset.Icc 1 4,
        7 ≤ ∑ _i ∈ Finset.Icc 1 k, synthCodeSize 1 (5 - k)) ∧
      prefixSynthCodeSize 1 5 3 = 7 ∧
      prefixSynthCodeSize 1 5 3 ≠ ∑ _i ∈ Finset.Icc 1 2, synthCodeSize 1 (5 - 3) ∧
      bitsToNat (![0, 1] : Fin 2 → ZMod 2) = 1 ∧
      ((0 : ℚ) * (2 : ℚ) ^ ((1 : ℤ) - 1) + (1 : ℚ) * (2 : ℚ) ^ ((1 : ℤ) - 2) = 1 / 2 ∧
        ¬ ∃ c : ℤ, (c : ℚ) = 1 / 2) ∧
      (¬ ∃ r : ℕ, 4 ^ r = 11) ∧
      11 - Nat.clog 4 11 - 3 = 2 * 3 ∧
      bitsToNat (0 : Fin 1 → ZMod 2) = 0 ∧
      bitsToNat (0 : Fin 1 → ZMod 2) ∉ Set.Icc 1 (synthCodeSize 3 6) ∧
      bitsToNat (0 : Fin 1 → ZMod 2) ∉ Set.Icc 1 (directBucketStar 2 5 1 1).card ∧
      bitsToNat (0 : Fin 1 → ZMod 2) + 1 ∈ Set.Icc 1 (synthCodeSize 3 6) ∧
      bitsToNat (0 : Fin 1 → ZMod 2) + 1 ∈ Set.Icc 1 (directBucketStar 2 5 1 1).card ∧
      decC 1 2 5 1 1 (List.ofFn (encC 1 2 5 1 1 (0 : Fin 1 → ZMod 2))) = 0 := by
  have hsize25 : synthCodeSize 2 5 = 10 := by decide
  have hsize36 : synthCodeSize 3 6 = 20 := example_synthCodeSize_3_6.2.2.2.2
  have hcardStar : (directBucketStar 2 5 1 1).card = 2 := by
    rw [directBucketStar_def]
    decide
  have hbits0 : bitsToNat (0 : Fin 1 → ZMod 2) = 0 := by
    rw [bitsToNat_def]
    decide
  have hbits01 : bitsToNat (![0, 1] : Fin 2 → ZMod 2) = 1 := by
    rw [bitsToNat_def]
    decide
  have hno_pow : ¬ ∃ r : ℕ, 4 ^ r = 11 := by
    rintro ⟨r, hr⟩
    rcases lt_or_ge r 2 with hr2 | hr2
    · interval_cases r
      · omega
      · omega
    · have h16 : 16 ≤ 4 ^ r :=
        le_trans (by decide : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_right (by decide) hr2)
      omega
  have hno_int : ¬ ∃ c : ℤ, (c : ℚ) = 1 / 2 := by
    rintro ⟨c, hc⟩
    have h2 : (2 : ℚ) * (c : ℚ) = 1 := by linarith
    have h2z : 2 * c = 1 := by exact_mod_cast h2
    omega
  refine ⟨hsize25, ?_, by decide, by decide, hbits01, ⟨by norm_num, hno_int⟩, hno_pow,
    by decide, hbits0, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rw [hbits0, hsize36]
    simp
  · rw [hbits0, hcardStar]
    simp
  · rw [hbits0, hsize36]
    simp
  · rw [hbits0, hcardStar]
    simp
  · refine decC_encC (m := 1) (n := 2) (T := 5) (a := 1) (b := 1) (by decide) ?_ 0
      (ofFn_mem_indelBall _)
    decide

end

end Papers.arxiv_2305_07274
