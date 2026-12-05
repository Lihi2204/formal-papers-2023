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

public import «Papers».arxiv_2305_07274.Defs
public import «Papers».arxiv_2305_07274.GeneratingFunction
public import «Papers».arxiv_2305_07274.BinaryCoding

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ranking, Unranking, and Block Encoder ${\rm ENC}^\vA$ for $(n, T, \mathcal{B})$-Synthesis Codes

This module formalizes Section 3.1 of Chrisnata, Kiah, and Pham (`arXiv:2305.07274v1`) under
standard Lean axioms:
1. The polynomial-time recursive unranking map `unrankSynth` (Algorithm `\ref{alg:unranking}`) and
   ranking map `rankSynth` (Algorithm `\ref{alg:ranking}`) realizing a mutual bijection between
   $\{1, \dots, A(n, T)\}$ and $W(n, T)$ for every $n \ge 1$ and $T \ge 0$.
2. Concatenation and block-flattening synthesis-time upper bounds
   $S(\mathbf{u}\mathbf{v}) \le S(\mathbf{u}) + S(\mathbf{v}) + 4$ and
   $S(\by^{(1)} \cdots \by^{(\ell)}) \le \ell B + 4\ell$.
3. The block synthesis-constrained single-indel encoder ${\rm ENC}^\vA$ (`encA`, Algorithm
   `\ref{alg:constrainedencoderquad}`) and decoder ${\rm DEC}^\vA$ (`decA`, Algorithm
   `\ref{alg:decoderA}`), together with Theorem `\ref{thm:generalencoder}` establishing single-indel
   correction, synthesis-time bound $T$, and code redundancy $2n - \ell m$ bits.

## Main declarations

* `prefixSynthCodeSize`, `unrankSynth`, `rankSynth`: prefix-sum bucket table and recursive
  unranking/ranking algorithms on $W(n, T)$.
* `unrankSynth_mem_synthCodeSet`, `rankSynth_mem_Icc`, `rankSynth_unrankSynth`,
  `unrankSynth_rankSynth`, `rankSynth_bijOn`, `unrankSynth_bijOn`:
  mutual inverse bijection between $\{1, \dots, A(n, T)\}$ and $W(n, T)$.
* `synthesisTime_append_le`, `flattenBlocks`, `splitBlocks`, `synthesisTime_flattenBlocks_le`:
  synthesis-time bounds for word concatenation and equal-length block flattening.
* `encA`, `decA`, `decA_encA`, `synthesisTime_encA_le`, `encA_isSingleIndelSynthEncoder`,
  `encA_redundancy`, `encA_redundancy_le`: block encoder ${\rm ENC}^\vA$, decoder ${\rm DEC}^\vA$,
  and Theorem `\ref{thm:generalencoder}`.

## Source correspondence

* `Deletion_Correcting_Codes_arxiv.tex` (Section 3.1, lines
  622–692):
  * Algorithm `\ref{alg:unranking}` (lines 626–637): `prefixSynthCodeSize`, `unrankSynth`,
    `unrankSynth_mem_synthCodeSet`, `unrankSynth_bijOn`.
  * Algorithm `\ref{alg:ranking}` (lines 641–651): `rankSynth`, `rankSynth_mem_Icc`,
    `rankSynth_unrankSynth`, `unrankSynth_rankSynth`, `rankSynth_bijOn`.
  * Block concatenation bound (lines 653, 674): `synthesisTime_append_le`,
    `synthesisTime_flattenBlocks_le`.
  * Algorithm `\ref{alg:constrainedencoderquad}` (lines 657–668), Theorem
    `\ref{thm:generalencoder}` (lines 669–675), and Algorithm `\ref{alg:decoderA}` (lines
    681–692): `encA`, `decA`, `decA_encA`, `synthesisTime_encA_le`,
    `encA_isSingleIndelSynthEncoder`, `encA_redundancy`, `encA_redundancy_le`.

## Formalization notes

See `Papers/arxiv-2305.07274/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2305.07274/Counterexamples.lean`
(`counterexample_alg_unranking_and_zero_based_indexing`) for the documented index and rounding
normalizations in Algorithms `\ref{alg:unranking}` and `\ref{alg:constrainedencoderquad}`:
* Algorithm `\ref{alg:unranking}` lines 633–634 writes $A(n - 1, T - k)$ inside $\sum_{i=1}^k$ and
  $\sum_{i=1}^{k-1}$ in place of $A(n - 1, T - i)$ (matching Algorithm `\ref{alg:ranking}` line
  648).
* Algorithm `\ref{alg:constrainedencoderquad}` lines 659 and 663–665 write $2^{\ell - i}$ in place
  of $2^{m - i}$, write shorthand $\log_4 n$ in place of $\lceil \log_4 n \rceil$, and pass the
  0-based binary value $c^{(t)} \in \{0, \dots, 2^m - 1\}$ directly to 1-based `unrank` (repaired
  via `bitsToNat (splitBits x t) + 1` and `rankSynth ... - 1` in `encA` / `decA`).
-/

@[expose] public section

namespace Papers.arxiv_2305_07274

/-! ### Ranking and unranking on $W(n, T)$ -/

/-- Prefix sum $\sum_{i=1}^{k-1} A(n, T - i)$ for $k \ge 1$ (with $A(n, T - i) = 0$ when
$T < i$), giving the cumulative size of the first $k - 1$ step buckets in $W(n + 1, T)$. -/
def prefixSynthCodeSize (n T k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (k - 1), if i ≤ T then synthCodeSize n (T - i) else 0

theorem prefixSynthCodeSize_def (n T k : ℕ) :
    prefixSynthCodeSize n T k =
      ∑ i ∈ Finset.Icc 1 (k - 1), if i ≤ T then synthCodeSize n (T - i) else 0 :=
  rfl

@[simp]
theorem prefixSynthCodeSize_one (n T : ℕ) : prefixSynthCodeSize n T 1 = 0 := by
  simp [prefixSynthCodeSize_def]

theorem prefixSynthCodeSize_succ {n T k : ℕ} (hk : 1 ≤ k) :
    prefixSynthCodeSize n T (k + 1) =
      prefixSynthCodeSize n T k + (if k ≤ T then synthCodeSize n (T - k) else 0) := by
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [prefixSynthCodeSize_def, Nat.add_sub_cancel, hIcc, Finset.sum_insert hnotmem,
    ← prefixSynthCodeSize_def, Nat.add_comm]

theorem prefixSynthCodeSize_mono {n T k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    prefixSynthCodeSize n T k₁ ≤ prefixSynthCodeSize n T k₂ := by
  rw [prefixSynthCodeSize_def, prefixSynthCodeSize_def]
  refine Finset.sum_le_sum_of_subset ?_
  intro i hi
  simp only [Finset.mem_Icc] at hi ⊢
  omega

theorem prefixSynthCodeSize_five_eq (m T : ℕ) :
    prefixSynthCodeSize (m + 1) T 5 = synthCodeSize (m + 2) T := by
  rw [synthCodeSize_rec (by omega : 2 ≤ m + 2), prefixSynthCodeSize_def]
  rfl

/-- Selects the unique step bucket $k \in \{1, 2, 3, 4\}$ containing the 1-indexed rank `j` in
$W(n + 1, T)$. -/
def unrankBucket (n T j : ℕ) : ℕ :=
  if j ≤ prefixSynthCodeSize n T 2 then 1
  else if j ≤ prefixSynthCodeSize n T 3 then 2
  else if j ≤ prefixSynthCodeSize n T 4 then 3
  else 4

private lemma unrankBucket_spec {n T j : ℕ} (hj1 : 1 ≤ j) (hj5 : j ≤ prefixSynthCodeSize n T 5) :
    let k := unrankBucket n T j
    1 ≤ k ∧ k ≤ 4 ∧ k ≤ T ∧
      1 ≤ j - prefixSynthCodeSize n T k ∧
      j - prefixSynthCodeSize n T k ≤ synthCodeSize n (T - k) := by
  have hp2 : prefixSynthCodeSize n T 2 = if 1 ≤ T then synthCodeSize n (T - 1) else 0 := by
    rw [prefixSynthCodeSize_succ (by omega), prefixSynthCodeSize_one, zero_add]
  have hp3 : prefixSynthCodeSize n T 3 =
      prefixSynthCodeSize n T 2 + (if 2 ≤ T then synthCodeSize n (T - 2) else 0) :=
    prefixSynthCodeSize_succ (by omega)
  have hp4 : prefixSynthCodeSize n T 4 =
      prefixSynthCodeSize n T 3 + (if 3 ≤ T then synthCodeSize n (T - 3) else 0) :=
    prefixSynthCodeSize_succ (by omega)
  have hp5 : prefixSynthCodeSize n T 5 =
      prefixSynthCodeSize n T 4 + (if 4 ≤ T then synthCodeSize n (T - 4) else 0) :=
    prefixSynthCodeSize_succ (by omega)
  dsimp only [unrankBucket]
  split_ifs with h2 h3 h4
  · rw [prefixSynthCodeSize_one]
    rw [hp2] at h2
    by_cases hT : 1 ≤ T
    · simp only [hT, ↓reduceIte] at h2
      exact ⟨le_rfl, by omega, hT, by omega, by omega⟩
    · simp only [hT, ↓reduceIte] at h2
      omega
  · rw [hp3] at h3
    by_cases hT : 2 ≤ T
    · simp only [hT, ↓reduceIte] at h3
      exact ⟨by omega, by omega, hT, by omega, by omega⟩
    · simp only [hT, ↓reduceIte] at h3
      omega
  · rw [hp4] at h4
    by_cases hT : 3 ≤ T
    · simp only [hT, ↓reduceIte] at h4
      exact ⟨by omega, by omega, hT, by omega, by omega⟩
    · simp only [hT, ↓reduceIte] at h4
      omega
  · rw [hp5] at hj5
    by_cases hT : 4 ≤ T
    · simp only [hT, ↓reduceIte] at hj5
      exact ⟨by omega, le_rfl, hT, by omega, by omega⟩
    · simp only [hT, ↓reduceIte] at hj5
      omega

private lemma unrankBucket_eq_of_mem {n T k r : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hkT : k ≤ T)
    (hr1 : 1 ≤ r) (hr2 : r ≤ synthCodeSize n (T - k)) :
    unrankBucket n T (prefixSynthCodeSize n T k + r) = k := by
  have hsucc : prefixSynthCodeSize n T (k + 1) =
      prefixSynthCodeSize n T k + synthCodeSize n (T - k) := by
    rw [prefixSynthCodeSize_succ hk1, ite_eq_left_iff.mpr (fun h ↦ absurd hkT h)]
  have hle_succ : prefixSynthCodeSize n T k + r ≤ prefixSynthCodeSize n T (k + 1) := by
    omega
  have hm12 := prefixSynthCodeSize_mono (n := n) (T := T) (by omega : 1 ≤ 2)
  have hm23 := prefixSynthCodeSize_mono (n := n) (T := T) (by omega : 2 ≤ 3)
  have hm34 := prefixSynthCodeSize_mono (n := n) (T := T) (by omega : 3 ≤ 4)
  have hm45 := prefixSynthCodeSize_mono (n := n) (T := T) (by omega : 4 ≤ 5)
  dsimp only [unrankBucket]
  interval_cases k <;> split_ifs <;> omega

/-- Algorithm `\ref{alg:unranking}`: recursive unranking map returning the `j`-th word (1-indexed)
of $W(n, T)$ for $n \ge 1$ and $1 \le j \le A(n, T)$, defaulting to `0` out of bounds. -/
def unrankSynth : (n T j : ℕ) → Fin n → Fin 4
  | 0, _, _ => fun i ↦ i.elim0
  | 1, T, j =>
    if hj1 : 1 ≤ j then
      if hjT : j ≤ min T 4 then
        fun _ ↦ ⟨j - 1, by omega⟩
      else (0 : Fin 1 → Fin 4)
    else (0 : Fin 1 → Fin 4)
  | m + 2, T, j =>
    let k := unrankBucket (m + 1) T j
    let S := prefixSynthCodeSize (m + 1) T k
    sigmaExt (m + 2) k T (unrankSynth (m + 1) (T - k) (j - S))

@[simp]
theorem unrankSynth_zero (T j : ℕ) : unrankSynth 0 T j = fun i ↦ i.elim0 := rfl

theorem unrankSynth_one (T j : ℕ) :
    unrankSynth 1 T j =
      if hj1 : 1 ≤ j then
        if hjT : j ≤ min T 4 then
          fun _ ↦ ⟨j - 1, by omega⟩
        else (0 : Fin 1 → Fin 4)
      else (0 : Fin 1 → Fin 4) :=
  rfl

theorem unrankSynth_succ_succ (m T j : ℕ) :
    unrankSynth (m + 2) T j =
      let k := unrankBucket (m + 1) T j
      let S := prefixSynthCodeSize (m + 1) T k
      sigmaExt (m + 2) k T (unrankSynth (m + 1) (T - k) (j - S)) :=
  rfl

/-- Algorithm `\ref{alg:ranking}`: recursive ranking map returning the 1-indexed position in
$\{1, \dots, A(n, T)\}$ of a word $\bx \in W(n, T)$ for $n \ge 1$. -/
def rankSynth : (n T : ℕ) → (Fin n → Fin 4) → ℕ
  | 0, _, _ => 0
  | 1, _, x => symVal (x 0)
  | m + 2, T, x =>
    let k := symVal (diffWord x (Fin.last (m + 1)))
    let S := prefixSynthCodeSize (m + 1) T k
    S + rankSynth (m + 1) (T - k) (Fin.init x)

@[simp]
theorem rankSynth_zero (T : ℕ) (x : Fin 0 → Fin 4) : rankSynth 0 T x = 0 := rfl

theorem rankSynth_one (T : ℕ) (x : Fin 1 → Fin 4) : rankSynth 1 T x = symVal (x 0) := rfl

theorem rankSynth_succ_succ (m T : ℕ) (x : Fin (m + 2) → Fin 4) :
    rankSynth (m + 2) T x =
      let k := symVal (diffWord x (Fin.last (m + 1)))
      let S := prefixSynthCodeSize (m + 1) T k
      S + rankSynth (m + 1) (T - k) (Fin.init x) :=
  rfl

/-- Correctness of Algorithm `\ref{alg:unranking}`: for $n \ge 1$ and $1 \le j \le A(n, T)$,
`unrankSynth n T j` lies in $W(n, T)$. -/
theorem unrankSynth_mem_synthCodeSet {n T j : ℕ} (hn : 1 ≤ n) (hj1 : 1 ≤ j)
    (hj2 : j ≤ synthCodeSize n T) :
    unrankSynth n T j ∈ synthCodeSet n T := by
  induction n generalizing T j with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [synthCodeSize_one] at hj2
      rw [unrankSynth_one, synthCodeSet_one, Finset.mem_filter]
      split_ifs
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [symVal_def]
      omega
    | succ m =>
      rw [← prefixSynthCodeSize_five_eq] at hj2
      have hspec := unrankBucket_spec (n := m + 1) (T := T) (j := j) hj1 hj2
      dsimp only at hspec
      rcases hspec with ⟨hk1, hk4, hkT, hj1', hj2'⟩
      rw [unrankSynth_succ_succ]
      dsimp only
      refine mem_synthCodeSet_sigmaExt (by omega) hk1 hk4 hkT ?_
      exact ih (Nat.succ_pos m) hj1' hj2'

private lemma last_step_mem_synthCodeSet_init {m T : ℕ} {x : Fin (m + 2) → Fin 4}
    (hx : x ∈ synthCodeSet (m + 2) T) :
    let k := symVal (diffWord x (Fin.last (m + 1)))
    1 ≤ k ∧ k ≤ 4 ∧ k ≤ T ∧
      Fin.init x ∈ synthCodeSet (m + 1) (T - k) ∧
      sigmaExt (m + 2) k T (Fin.init x) = x := by
  simp only [synthCodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  let k := symVal (diffWord x (Fin.last (m + 1)))
  have hk1 : 1 ≤ k := symVal_pos _
  have hk4 : k ≤ 4 := symVal_le_four _
  have hx_snoc : x = Fin.snoc (Fin.init x) (x (Fin.last (m + 1))) :=
    (Fin.snoc_init_self x).symm
  have hnorm : wordNorm (diffWord x) = wordNorm (diffWord (Fin.init x)) + k := by
    conv_lhs => rw [hx_snoc]
    exact wordNorm_diffWord_snoc (Fin.init x) (x (Fin.last (m + 1)))
  have hkT : k ≤ T := by omega
  have hlast_eq :
      shiftMod4 ((symVal (Fin.init x (Fin.last m)) : ℤ) + (k : ℤ)) =
        x (Fin.last (m + 1)) := by
    have hdiff_last :
        diffWord x (Fin.last (m + 1)) =
          shiftMod4
            ((symVal (x (Fin.last (m + 1))) : ℤ) - (symVal (Fin.init x (Fin.last m)) : ℤ)) := by
      conv_lhs => rw [hx_snoc]
      exact diffWord_snoc_last (Fin.init x) (x (Fin.last (m + 1)))
    dsimp only [k]
    rw [hdiff_last, shiftMod4_symVal_add_shiftMod4]
    have hsub :
        (symVal (Fin.init x (Fin.last m)) : ℤ) +
          ((symVal (x (Fin.last (m + 1))) : ℤ) - (symVal (Fin.init x (Fin.last m)) : ℤ)) =
        (symVal (x (Fin.last (m + 1))) : ℤ) := by
      ring
    rw [hsub, shiftMod4_symVal]
  refine ⟨hk1, hk4, hkT, by omega, ?_⟩
  rw [sigmaExt_eq_snoc, hlast_eq, ← hx_snoc]

/-- Range bound for Algorithm `\ref{alg:ranking}`: for $n \ge 1$ and $\bx \in W(n, T)$,
$1 \le \mathrm{rank}(\bx, n, T) \le A(n, T)$. -/
theorem rankSynth_mem_Icc {n T : ℕ} (hn : 1 ≤ n) {x : Fin n → Fin 4}
    (hx : x ∈ synthCodeSet n T) :
    1 ≤ rankSynth n T x ∧ rankSynth n T x ≤ synthCodeSize n T := by
  induction n generalizing T with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [synthCodeSet_one, Finset.mem_filter] at hx
      rw [rankSynth_one, synthCodeSize_one]
      have hpos := symVal_pos (x 0)
      have hle4 := symVal_le_four (x 0)
      omega
    | succ m =>
      have hstep := last_step_mem_synthCodeSet_init hx
      dsimp only at hstep
      rcases hstep with ⟨hk1, hk4, hkT, hinit, _⟩
      obtain ⟨hr1, hr2⟩ := ih (by omega) hinit
      rw [rankSynth_succ_succ, ← prefixSynthCodeSize_five_eq]
      dsimp only
      set k := symVal (diffWord x (Fin.last (m + 1)))
      have hsucc : prefixSynthCodeSize (m + 1) T (k + 1) =
          prefixSynthCodeSize (m + 1) T k + synthCodeSize (m + 1) (T - k) := by
        rw [prefixSynthCodeSize_succ hk1, ite_eq_left_iff.mpr (fun h ↦ absurd hkT h)]
      have hmono := prefixSynthCodeSize_mono (n := m + 1) (T := T) (by omega : k + 1 ≤ 5)
      omega

private lemma symVal_diffWord_sigmaExt_last {m k T : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (x : Fin (m + 1) → Fin 4) :
    symVal (diffWord (sigmaExt (m + 2) k T x) (Fin.last (m + 1))) = k := by
  rw [sigmaExt_eq_snoc, diffWord_snoc_last, shiftMod4_symVal_shiftMod4_sub]
  have hsub :
      (symVal (x (Fin.last m)) : ℤ) + (k : ℤ) - (symVal (x (Fin.last m)) : ℤ) = (k : ℤ) := by
    ring
  have hmod : ((k : ℤ) - 1) % 4 = (k : ℤ) - 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hsub, symVal_def, shiftMod4_val, hmod]
  omega

/-- Left inverse identity: for $n \ge 1$ and $1 \le j \le A(n, T)$,
$\mathrm{rank}(\mathrm{unrank}(j, n, T), n, T) = j$. -/
theorem rankSynth_unrankSynth {n T j : ℕ} (hn : 1 ≤ n) (hj1 : 1 ≤ j)
    (hj2 : j ≤ synthCodeSize n T) :
    rankSynth n T (unrankSynth n T j) = j := by
  induction n generalizing T j with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [synthCodeSize_one] at hj2
      rw [unrankSynth_one, rankSynth_one, symVal_def]
      split_ifs
      dsimp only
      omega
    | succ m =>
      rw [← prefixSynthCodeSize_five_eq] at hj2
      have hspec := unrankBucket_spec (n := m + 1) (T := T) (j := j) hj1 hj2
      dsimp only at hspec
      rcases hspec with ⟨hk1, hk4, _, hj1', hj2'⟩
      rw [unrankSynth_succ_succ, rankSynth_succ_succ]
      dsimp only
      set k := unrankBucket (m + 1) T j
      set S := prefixSynthCodeSize (m + 1) T k
      have hlast := symVal_diffWord_sigmaExt_last (T := T) hk1 hk4
        (unrankSynth (m + 1) (T - k) (j - S))
      have hinit : Fin.init (sigmaExt (m + 2) k T (unrankSynth (m + 1) (T - k) (j - S))) =
          unrankSynth (m + 1) (T - k) (j - S) := by
        rw [sigmaExt_eq_snoc, Fin.init_snoc]
      rw [hlast, hinit, ih (Nat.succ_pos m) hj1' hj2']
      omega

/-- Right inverse identity: for $n \ge 1$ and $\bx \in W(n, T)$,
$\mathrm{unrank}(\mathrm{rank}(\bx, n, T), n, T) = \bx$. -/
theorem unrankSynth_rankSynth {n T : ℕ} (hn : 1 ≤ n) {x : Fin n → Fin 4}
    (hx : x ∈ synthCodeSet n T) :
    unrankSynth n T (rankSynth n T x) = x := by
  induction n generalizing T with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [synthCodeSet_one, Finset.mem_filter] at hx
      have hpos := symVal_pos (x 0)
      have hle4 := symVal_le_four (x 0)
      rw [rankSynth_one, unrankSynth_one]
      split_ifs <;> try omega
      funext i
      fin_cases i
      ext
      have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
      simp only [symVal_def, h0]
      omega
    | succ m =>
      have hstep := last_step_mem_synthCodeSet_init hx
      dsimp only at hstep
      rcases hstep with ⟨hk1, hk4, hkT, hinit, hsigma⟩
      obtain ⟨hr1, hr2⟩ := rankSynth_mem_Icc (by omega) hinit
      rw [rankSynth_succ_succ, unrankSynth_succ_succ]
      dsimp only
      set k := symVal (diffWord x (Fin.last (m + 1)))
      set S := prefixSynthCodeSize (m + 1) T k
      set r := rankSynth (m + 1) (T - k) (Fin.init x)
      have hbucket : unrankBucket (m + 1) T (S + r) = k :=
        unrankBucket_eq_of_mem hk1 hk4 hkT hr1 hr2
      rw [hbucket]
      have hsub : S + r - S = r := Nat.add_sub_cancel_left S r
      rw [hsub, ih (Nat.succ_pos m) hinit, hsigma]

theorem unrankSynth_injOn {n T : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (unrankSynth n T) (Set.Icc 1 (synthCodeSize n T)) := by
  intro j₁ hj₁ j₂ hj₂ heq
  rw [← rankSynth_unrankSynth hn hj₁.1 hj₁.2, ← rankSynth_unrankSynth hn hj₂.1 hj₂.2, heq]

theorem rankSynth_injOn {n T : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (rankSynth n T) (synthCodeSet n T : Set (Fin n → Fin 4)) := by
  intro x₁ hx₁ x₂ hx₂ heq
  rw [← unrankSynth_rankSynth hn hx₁, ← unrankSynth_rankSynth hn hx₂, heq]

/-- `rankSynth n T` is a bijection from $W(n, T)$ onto $\{1, \dots, A(n, T)\}$ for `1 ≤ n`. -/
theorem rankSynth_bijOn {n T : ℕ} (hn : 1 ≤ n) :
    Set.BijOn (rankSynth n T) (synthCodeSet n T : Set (Fin n → Fin 4))
      (Set.Icc 1 (synthCodeSize n T)) := by
  refine ⟨?_, rankSynth_injOn hn, ?_⟩
  · intro x hx
    exact rankSynth_mem_Icc hn hx
  · intro j hj
    exact ⟨unrankSynth n T j, unrankSynth_mem_synthCodeSet hn hj.1 hj.2,
      rankSynth_unrankSynth hn hj.1 hj.2⟩

/-- `unrankSynth n T` is a bijection from $\{1, \dots, A(n, T)\}$ onto $W(n, T)$ for `1 ≤ n`. -/
theorem unrankSynth_bijOn {n T : ℕ} (hn : 1 ≤ n) :
    Set.BijOn (unrankSynth n T) (Set.Icc 1 (synthCodeSize n T))
      (synthCodeSet n T : Set (Fin n → Fin 4)) := by
  refine ⟨?_, unrankSynth_injOn hn, ?_⟩
  · intro j hj
    exact unrankSynth_mem_synthCodeSet hn hj.1 hj.2
  · intro x hx
    exact ⟨rankSynth n T x, rankSynth_mem_Icc hn hx, unrankSynth_rankSynth hn hx⟩

/-! ### Concatenation and block-flattening synthesis-time bounds -/

private lemma altSym_four_mul_add (q r : ℕ) : altSym (4 * q + r) = altSym r := by
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : 4 * (q + 1) + r = (4 * q + r) + 4 := by omega
    rw [heq, altSym_add_four, ih]

private lemma altSeq_four_mul_add (q T₂ : ℕ) :
    altSeq (4 * q + T₂) = altSeq (4 * q) ++ altSeq T₂ := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [altSeq_def, List.getElem_append, List.getElem_ofFn, List.length_ofFn]
    split_ifs with hlt
    · rfl
    · have heq : i = 4 * q + (i - 4 * q) := by omega
      conv_lhs => rw [heq]
      rw [altSym_four_mul_add]

private lemma list_ofFn_append {k₁ k₂ : ℕ} (u : Fin k₁ → Fin 4) (v : Fin k₂ → Fin 4) :
    List.ofFn (Fin.append u v) = List.ofFn u ++ List.ofFn v := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi1' : i < k₁ + k₂ := by simpa using hi1
    simp only [List.getElem_append, List.getElem_ofFn, List.length_ofFn]
    split_ifs with hlt
    · have hidx : (⟨i, hi1'⟩ : Fin (k₁ + k₂)) = Fin.castAdd k₂ ⟨i, hlt⟩ := rfl
      rw [hidx, Fin.append_left]
    · have hidx : (⟨i, hi1'⟩ : Fin (k₁ + k₂)) = Fin.natAdd k₁ ⟨i - k₁, by omega⟩ := by
        ext
        simp only [Fin.val_natAdd]
        omega
      rw [hidx, Fin.append_right]

/-- Synthesis-time bound for concatenation: for any $\mathbf{u} \in \Sigma^{k_1}$ and
$\mathbf{v} \in \Sigma^{k_2}$, $S(\mathbf{u}\mathbf{v}) \le S(\mathbf{u}) + S(\mathbf{v}) + 4$.
-/
theorem synthesisTime_append_le {k₁ k₂ : ℕ} (u : Fin k₁ → Fin 4) (v : Fin k₂ → Fin 4) :
    synthesisTime (Fin.append u v) ≤ synthesisTime u + synthesisTime v + 4 := by
  set T₁ := synthesisTime u
  set T₂ := synthesisTime v
  set q := T₁ / 4 + 1
  have hu : List.Sublist (List.ofFn u) (altSeq (4 * q)) :=
    ((ofFn_sublist_altSeq_iff_synthesisTime u).mpr le_rfl).trans (altSeq_mono (by omega))
  have hv : List.Sublist (List.ofFn v) (altSeq T₂) :=
    (ofFn_sublist_altSeq_iff_synthesisTime v).mpr le_rfl
  have happ : List.Sublist (List.ofFn (Fin.append u v)) (altSeq (T₁ + T₂ + 4)) := by
    rw [list_ofFn_append]
    refine (hu.append hv).trans ?_
    rw [← altSeq_four_mul_add]
    exact altSeq_mono (by omega)
  exact (ofFn_sublist_altSeq_iff_synthesisTime (Fin.append u v)).mp happ

/-- Flattens $\ell$ quaternary blocks of length $k$ into a single word of length $\ell k$. -/
def flattenBlocks {ℓ k : ℕ} (y : Fin ℓ → (Fin k → Fin 4)) : Fin (ℓ * k) → Fin 4 :=
  fun i ↦
    have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by
      simp [h] at i
      exact i.elim0
    y ⟨i.val / k, (Nat.div_lt_iff_lt_mul hk).mpr i.isLt⟩ ⟨i.val % k, Nat.mod_lt i.val hk⟩

/-- Splits a quaternary word of length $\ell k$ into $\ell$ contiguous blocks of length $k$. -/
def splitBlocks {ℓ k : ℕ} (w : Fin (ℓ * k) → Fin 4) : Fin ℓ → (Fin k → Fin 4) :=
  fun t j ↦
    have hj : t.val * k + j.val < ℓ * k := by
      calc t.val * k + j.val
        _ < t.val * k + k := Nat.add_lt_add_left j.isLt _
        _ = (t.val + 1) * k := (Nat.succ_mul t.val k).symm
        _ ≤ ℓ * k := Nat.mul_le_mul_right k t.isLt
    w ⟨t.val * k + j.val, hj⟩

@[simp]
theorem flattenBlocks_apply {ℓ k : ℕ} (y : Fin ℓ → (Fin k → Fin 4)) (i : Fin (ℓ * k)) :
    flattenBlocks y i =
      let hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by
        simp [h] at i
        exact i.elim0
      y ⟨i.val / k, (Nat.div_lt_iff_lt_mul hk).mpr i.isLt⟩ ⟨i.val % k, Nat.mod_lt i.val hk⟩ :=
  rfl

@[simp]
theorem splitBlocks_apply {ℓ k : ℕ} (w : Fin (ℓ * k) → Fin 4) (t : Fin ℓ) (j : Fin k) :
    splitBlocks w t j =
      w ⟨t.val * k + j.val, by
        calc t.val * k + j.val
          _ < t.val * k + k := Nat.add_lt_add_left j.isLt _
          _ = (t.val + 1) * k := (Nat.succ_mul t.val k).symm
          _ ≤ ℓ * k := Nat.mul_le_mul_right k t.isLt⟩ :=
  rfl

@[simp]
theorem splitBlocks_flattenBlocks {ℓ k : ℕ} (y : Fin ℓ → (Fin k → Fin 4)) :
    splitBlocks (flattenBlocks y) = y := by
  funext t j
  have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by
    simp [h] at j
    exact j.elim0
  simp only [splitBlocks_apply, flattenBlocks_apply]
  have hdiv : (t.val * k + j.val) / k = t.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (t.val * k + j.val) % k = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  exact congrArg₂ y (Fin.ext hdiv) (Fin.ext hmod)

@[simp]
theorem flattenBlocks_splitBlocks {ℓ k : ℕ} (w : Fin (ℓ * k) → Fin 4) :
    flattenBlocks (splitBlocks w) = w := by
  funext i
  simp only [flattenBlocks_apply, splitBlocks_apply]
  refine congrArg w (Fin.ext ?_)
  dsimp only
  rw [Nat.mul_comm, Nat.div_add_mod]

private lemma list_ofFn_flattenBlocks_succ {ℓ k : ℕ} (y : Fin (ℓ + 1) → (Fin k → Fin 4)) :
    List.ofFn (flattenBlocks y) =
      List.ofFn (Fin.append (flattenBlocks (Fin.init y)) (y (Fin.last ℓ))) := by
  rw [list_ofFn_append]
  apply List.ext_getElem
  · simp [Nat.succ_mul]
  · intro i hi1 hi2
    have hi1' : i < (ℓ + 1) * k := by simpa using hi1
    have hk : 0 < k := by
      by_cases hk0 : k = 0
      · simp [hk0] at hi1'
      · omega
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, flattenBlocks_apply]
    split_ifs with hlt
    · have hdiv : i / k < ℓ := (Nat.div_lt_iff_lt_mul hk).mpr hlt
      have hidx : (⟨i / k, (Nat.div_lt_iff_lt_mul hk).mpr hi1'⟩ : Fin (ℓ + 1)) =
          (⟨i / k, hdiv⟩ : Fin ℓ).castSucc := rfl
      rw [hidx]
      rfl
    · have hdiv : i / k = ℓ := by
        have h1 : ℓ ≤ i / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
        have h2 : i / k < ℓ + 1 := (Nat.div_lt_iff_lt_mul hk).mpr hi1'
        omega
      have hmod : i % k = (i - ℓ * k) % k := by
        have heq : i = ℓ * k + (i - ℓ * k) := by omega
        conv_lhs => rw [heq]
        rw [Nat.mul_comm, Nat.mul_add_mod]
      have hmod_lt : i - ℓ * k < k := by
        have : (ℓ + 1) * k = ℓ * k + k := Nat.succ_mul ℓ k
        omega
      have hidx : (⟨i / k, (Nat.div_lt_iff_lt_mul hk).mpr hi1'⟩ : Fin (ℓ + 1)) = Fin.last ℓ := by
        ext
        exact hdiv
      rw [hidx]
      congr 1
      ext
      dsimp only
      rw [hmod, Nat.mod_eq_of_lt hmod_lt]

/-- Block concatenation bound (Section 3.1, line 674): concatenating $\ell$ quaternary blocks of
length $k$, each having synthesis time at most $B$, yields a word of length $\ell k$ with
synthesis time at most $\ell B + 4\ell$. -/
theorem synthesisTime_flattenBlocks_le {ℓ k B : ℕ} (y : Fin ℓ → (Fin k → Fin 4))
    (hy : ∀ t : Fin ℓ, synthesisTime (y t) ≤ B) :
    synthesisTime (flattenBlocks y) ≤ ℓ * B + 4 * ℓ := by
  induction ℓ with
  | zero =>
    have hzero : synthesisTime (flattenBlocks y) = 0 := by
      rw [synthesisTime_eq_wordNorm_diffWord, wordNorm_def]
      simp
    omega
  | succ ℓ ih =>
    have hsub :
        List.Sublist (List.ofFn (flattenBlocks y))
          (altSeq
            (synthesisTime (Fin.append (flattenBlocks (Fin.init y)) (y (Fin.last ℓ))))) := by
      rw [list_ofFn_flattenBlocks_succ]
      exact (ofFn_sublist_altSeq_iff_synthesisTime _).mpr le_rfl
    have htime : synthesisTime (flattenBlocks y) ≤
        synthesisTime (Fin.append (flattenBlocks (Fin.init y)) (y (Fin.last ℓ))) :=
      (ofFn_sublist_altSeq_iff_synthesisTime _).mp hsub
    have happ := synthesisTime_append_le (flattenBlocks (Fin.init y)) (y (Fin.last ℓ))
    have hinit := ih (Fin.init y) fun t ↦ hy t.castSucc
    have hlast := hy (Fin.last ℓ)
    have hmul1 : (ℓ + 1) * B = ℓ * B + B := Nat.succ_mul ℓ B
    have hmul4 : 4 * (ℓ + 1) = 4 * ℓ + 4 := by ring
    omega

/-! ### Block encoder ${\rm ENC}^\vA$ and decoder ${\rm DEC}^\vA$ -/

/-- Flattens $\ell$ binary blocks of length $m$ into a binary word of length $\ell m$. -/
def flattenBits {ℓ m : ℕ} (b : Fin ℓ → (Fin m → ZMod 2)) : Fin (ℓ * m) → ZMod 2 :=
  fun i ↦
    have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by
      simp [h] at i
      exact i.elim0
    b ⟨i.val / m, (Nat.div_lt_iff_lt_mul hm).mpr i.isLt⟩ ⟨i.val % m, Nat.mod_lt i.val hm⟩

/-- Splits a binary word of length $\ell m$ into $\ell$ contiguous binary blocks of length $m$. -/
def splitBits {ℓ m : ℕ} (x : Fin (ℓ * m) → ZMod 2) : Fin ℓ → (Fin m → ZMod 2) :=
  fun t j ↦
    have hj : t.val * m + j.val < ℓ * m := by
      calc t.val * m + j.val
        _ < t.val * m + m := Nat.add_lt_add_left j.isLt _
        _ = (t.val + 1) * m := (Nat.succ_mul t.val m).symm
        _ ≤ ℓ * m := Nat.mul_le_mul_right m t.isLt
    x ⟨t.val * m + j.val, hj⟩

@[simp]
theorem flattenBits_apply {ℓ m : ℕ} (b : Fin ℓ → (Fin m → ZMod 2)) (i : Fin (ℓ * m)) :
    flattenBits b i =
      let hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by
        simp [h] at i
        exact i.elim0
      b ⟨i.val / m, (Nat.div_lt_iff_lt_mul hm).mpr i.isLt⟩ ⟨i.val % m, Nat.mod_lt i.val hm⟩ :=
  rfl

@[simp]
theorem splitBits_apply {ℓ m : ℕ} (x : Fin (ℓ * m) → ZMod 2) (t : Fin ℓ) (j : Fin m) :
    splitBits x t j =
      x ⟨t.val * m + j.val, by
        calc t.val * m + j.val
          _ < t.val * m + m := Nat.add_lt_add_left j.isLt _
          _ = (t.val + 1) * m := (Nat.succ_mul t.val m).symm
          _ ≤ ℓ * m := Nat.mul_le_mul_right m t.isLt⟩ :=
  rfl

@[simp]
theorem splitBits_flattenBits {ℓ m : ℕ} (b : Fin ℓ → (Fin m → ZMod 2)) :
    splitBits (flattenBits b) = b := by
  funext t j
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by
    simp [h] at j
    exact j.elim0
  simp only [splitBits_apply, flattenBits_apply]
  have hdiv : (t.val * m + j.val) / m = t.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (t.val * m + j.val) % m = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  exact congrArg₂ b (Fin.ext hdiv) (Fin.ext hmod)

@[simp]
theorem flattenBits_splitBits {ℓ m : ℕ} (x : Fin (ℓ * m) → ZMod 2) :
    flattenBits (splitBits x) = x := by
  funext i
  simp only [flattenBits_apply, splitBits_apply]
  refine congrArg x (Fin.ext ?_)
  dsimp only
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- Algorithm `\ref{alg:constrainedencoderquad}`: block synthesis-constrained single-indel encoder
${\rm ENC}^\vA$ splitting `x : Fin (ℓ * m) → ZMod 2` into $\ell$ blocks of length $m$, unranking
each block into $W(k, B)$ via `unrankSynth k B (bitsToNat block + 1)`, concatenating the
$\ell$ blocks into `Fin (ℓ * k) → Fin 4`, and applying the outer systematic single-indel encoder
`encH`. -/
def encA (ℓ m k B n : ℕ) (encH : (Fin (ℓ * k) → Fin 4) → (Fin n → Fin 4))
    (x : Fin (ℓ * m) → ZMod 2) : Fin n → Fin 4 :=
  encH (flattenBlocks fun t : Fin ℓ ↦ unrankSynth k B (bitsToNat (splitBits x t) + 1))

theorem encA_def (ℓ m k B n : ℕ) (encH : (Fin (ℓ * k) → Fin 4) → (Fin n → Fin 4))
    (x : Fin (ℓ * m) → ZMod 2) :
    encA ℓ m k B n encH x =
      encH (flattenBlocks fun t : Fin ℓ ↦ unrankSynth k B (bitsToNat (splitBits x t) + 1)) :=
  rfl

/-- Algorithm `\ref{alg:decoderA}`: decoder ${\rm DEC}^\vA$ inverting `encA` from any received word
`c : List (Fin 4)` in the single-indel error ball by running `decH c`, splitting into $\ell$
quaternary blocks of length $k$, ranking each block in $W(k, B)$, and converting `rank - 1` back
to an `m`-bit binary block. -/
def decA (ℓ m k B _n : ℕ) (decH : List (Fin 4) → (Fin (ℓ * k) → Fin 4))
    (c : List (Fin 4)) : Fin (ℓ * m) → ZMod 2 :=
  flattenBits fun t : Fin ℓ ↦ natToBits m (rankSynth k B (splitBlocks (decH c) t) - 1)

theorem decA_def (ℓ m k B n : ℕ) (decH : List (Fin 4) → (Fin (ℓ * k) → Fin 4))
    (c : List (Fin 4)) :
    decA ℓ m k B n decH c =
      flattenBits fun t : Fin ℓ ↦ natToBits m (rankSynth k B (splitBlocks (decH c) t) - 1) :=
  rfl

/-- Single-indel decoding correctness for ${\rm ENC}^\vA$ and ${\rm DEC}^\vA$ (Algorithms
`\ref{alg:constrainedencoderquad}` and `\ref{alg:decoderA}`). -/
theorem decA_encA {ℓ m k B n : ℕ}
    {encH : (Fin (ℓ * k) → Fin 4) → (Fin n → Fin 4)}
    {decH : List (Fin 4) → (Fin (ℓ * k) → Fin 4)}
    (hk : 1 ≤ k) (hm : 2 ^ m ≤ synthCodeSize k B)
    (hdecH : ∀ y : Fin (ℓ * k) → Fin 4, ∀ c ∈ indelBall (encH y), decH c = y)
    (x : Fin (ℓ * m) → ZMod 2) {c : List (Fin 4)}
    (hc : c ∈ indelBall (encA ℓ m k B n encH x)) :
    decA ℓ m k B n decH c = x := by
  let y : Fin (ℓ * k) → Fin 4 :=
    flattenBlocks fun t : Fin ℓ ↦ unrankSynth k B (bitsToNat (splitBits x t) + 1)
  have hy_dec : decH c = y := hdecH y c hc
  rw [decA_def, hy_dec]
  have hblocks :
      (fun t : Fin ℓ ↦ natToBits m (rankSynth k B (splitBlocks y t) - 1)) = splitBits x := by
    ext t
    dsimp only [y]
    rw [splitBlocks_flattenBlocks]
    have hlt := bitsToNat_lt_two_pow (splitBits x t)
    have hj1 : 1 ≤ bitsToNat (splitBits x t) + 1 := by omega
    have hj2 : bitsToNat (splitBits x t) + 1 ≤ synthCodeSize k B := by omega
    rw [rankSynth_unrankSynth hk hj1 hj2, Nat.add_sub_cancel, natToBits_bitsToNat]
  rw [hblocks, flattenBits_splitBits]

/-- Synthesis-time bound for ${\rm ENC}^\vA$ (Theorem `\ref{thm:generalencoder}`): every encoded
word has synthesis time at most $\ell B + 4\ell + 4(n - \ell k) \le T$. -/
theorem synthesisTime_encA_le {ℓ m k B n T : ℕ}
    {encH : (Fin (ℓ * k) → Fin 4) → (Fin n → Fin 4)}
    (hk : 1 ≤ k) (hm : 2 ^ m ≤ synthCodeSize k B)
    (hT : ℓ * B + 4 * ℓ + 4 * (n - ℓ * k) ≤ T)
    (htimeH :
      ∀ y : Fin (ℓ * k) → Fin 4, synthesisTime (encH y) ≤ synthesisTime y + 4 * (n - ℓ * k))
    (x : Fin (ℓ * m) → ZMod 2) :
    synthesisTime (encA ℓ m k B n encH x) ≤ T := by
  let blocks : Fin ℓ → (Fin k → Fin 4) :=
    fun t ↦ unrankSynth k B (bitsToNat (splitBits x t) + 1)
  have hblocks : ∀ t : Fin ℓ, synthesisTime (blocks t) ≤ B := by
    intro t
    have hlt := bitsToNat_lt_two_pow (splitBits x t)
    have hj1 : 1 ≤ bitsToNat (splitBits x t) + 1 := by omega
    have hj2 : bitsToNat (splitBits x t) + 1 ≤ synthCodeSize k B := by omega
    exact mem_synthCodeSet_iff.mp (unrankSynth_mem_synthCodeSet hk hj1 hj2)
  have hflat : synthesisTime (flattenBlocks blocks) ≤ ℓ * B + 4 * ℓ :=
    synthesisTime_flattenBlocks_le blocks hblocks
  have hout :
      synthesisTime (encH (flattenBlocks blocks)) ≤
        synthesisTime (flattenBlocks blocks) + 4 * (n - ℓ * k) :=
    htimeH (flattenBlocks blocks)
  rw [encA_def]
  change synthesisTime (encH (flattenBlocks blocks)) ≤ T
  omega

/-- Theorem `\ref{thm:generalencoder}` (encoder correctness): ${\rm ENC}^\vA$ is a single-indel
correcting synthesis-constrained encoder for parameters `(n, T)`. -/
theorem encA_isSingleIndelSynthEncoder {ℓ m k B n T : ℕ}
    {encH : (Fin (ℓ * k) → Fin 4) → (Fin n → Fin 4)}
    {decH : List (Fin 4) → (Fin (ℓ * k) → Fin 4)}
    (hk : 1 ≤ k) (hm : 2 ^ m ≤ synthCodeSize k B)
    (hT : ℓ * B + 4 * ℓ + 4 * (n - ℓ * k) ≤ T)
    (hdecH : ∀ y : Fin (ℓ * k) → Fin 4, ∀ c ∈ indelBall (encH y), decH c = y)
    (htimeH :
      ∀ y : Fin (ℓ * k) → Fin 4, synthesisTime (encH y) ≤ synthesisTime y + 4 * (n - ℓ * k)) :
    IsSingleIndelSynthEncoder (ℓ * m) n T (encA ℓ m k B n encH) :=
  ⟨⟨decA ℓ m k B n decH, fun x _ hc ↦ decA_encA hk hm hdecH x hc⟩,
    fun x ↦ synthesisTime_encA_le hk hm hT htimeH x⟩

/-- Theorem `\ref{thm:generalencoder}` (induced $(n, T, \mathcal{B})$-synthesis code): the image
of ${\rm ENC}^\vA$ is an $(n, T, \mathcal{B})$-synthesis code. -/
theorem encA_isIndelSynthesisCode {ℓ m k B n T : ℕ}
    {encH : (Fin (ℓ * k) → Fin 4) → (Fin n → Fin 4)}
    {decH : List (Fin 4) → (Fin (ℓ * k) → Fin 4)}
    (hk : 1 ≤ k) (hm : 2 ^ m ≤ synthCodeSize k B)
    (hT : ℓ * B + 4 * ℓ + 4 * (n - ℓ * k) ≤ T)
    (hdecH : ∀ y : Fin (ℓ * k) → Fin 4, ∀ c ∈ indelBall (encH y), decH c = y)
    (htimeH :
      ∀ y : Fin (ℓ * k) → Fin 4, synthesisTime (encH y) ≤ synthesisTime y + 4 * (n - ℓ * k)) :
    IsIndelSynthesisCode n T (Set.range (encA ℓ m k B n encH)) :=
  (encA_isSingleIndelSynthEncoder hk hm hT hdecH htimeH).isIndelSynthesisCode

/-- The codebook of ${\rm ENC}^\vA$ has cardinality $2^{\ell m}$. -/
theorem ncard_range_encA {ℓ m k B n T : ℕ}
    {encH : (Fin (ℓ * k) → Fin 4) → (Fin n → Fin 4)}
    {decH : List (Fin 4) → (Fin (ℓ * k) → Fin 4)}
    (hk : 1 ≤ k) (hm : 2 ^ m ≤ synthCodeSize k B)
    (hT : ℓ * B + 4 * ℓ + 4 * (n - ℓ * k) ≤ T)
    (hdecH : ∀ y : Fin (ℓ * k) → Fin 4, ∀ c ∈ indelBall (encH y), decH c = y)
    (htimeH :
      ∀ y : Fin (ℓ * k) → Fin 4, synthesisTime (encH y) ≤ synthesisTime y + 4 * (n - ℓ * k)) :
    (Set.range (encA ℓ m k B n encH)).ncard = 2 ^ (ℓ * m) := by
  have hinj := (encA_isSingleIndelSynthEncoder hk hm hT hdecH htimeH).injective
  rw [Set.ncard_range_of_injective hinj]
  simp

/-- Theorem `\ref{thm:generalencoder}` (redundancy formula): the redundancy of ${\rm ENC}^\vA$ in
bits is $2n - \ell m$. -/
theorem encA_redundancy {ℓ m k B n T : ℕ}
    {encH : (Fin (ℓ * k) → Fin 4) → (Fin n → Fin 4)}
    {decH : List (Fin 4) → (Fin (ℓ * k) → Fin 4)}
    (hk : 1 ≤ k) (hm : 2 ^ m ≤ synthCodeSize k B)
    (hT : ℓ * B + 4 * ℓ + 4 * (n - ℓ * k) ≤ T)
    (hdecH : ∀ y : Fin (ℓ * k) → Fin 4, ∀ c ∈ indelBall (encH y), decH c = y)
    (htimeH :
      ∀ y : Fin (ℓ * k) → Fin 4, synthesisTime (encH y) ≤ synthesisTime y + 4 * (n - ℓ * k)) :
    codeRedundancy n (Set.range (encA ℓ m k B n encH)).ncard = 2 * (n : ℝ) - (ℓ * m : ℝ) := by
  rw [ncard_range_encA hk hm hT hdecH htimeH, codeRedundancy]
  have hcast : ((2 ^ (ℓ * m) : ℕ) : ℝ) = (2 : ℝ) ^ (ℓ * m) := by norm_cast
  rw [hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  push_cast
  ring

/-- Theorem `\ref{thm:generalencoder}` (concrete parameter specialization): with redundant tail
length $n - \ell k = r + 3$, synthesis slack $\varepsilon = 4(r + \ell + 3)$, per-block budget
$B = \lfloor (T - \varepsilon) / \ell \rfloor$, and $m = \lfloor \log_2 A(k, B) \rfloor$,
${\rm ENC}^\vA$ is a single-indel correcting synthesis-constrained encoder with redundancy
$2n - \ell \lfloor \log_2 A(k, B) \rfloor$ bits. -/
theorem encA_redundancy_le {ℓ k r n T : ℕ}
    {encH : (Fin (ℓ * k) → Fin 4) → (Fin n → Fin 4)}
    {decH : List (Fin 4) → (Fin (ℓ * k) → Fin 4)}
    (hk : 1 ≤ k) (hn : n - ℓ * k = r + 3) (hT : 4 * (r + ℓ + 3) ≤ T)
    (hA : 1 ≤ synthCodeSize k ((T - 4 * (r + ℓ + 3)) / ℓ))
    (hdecH : ∀ y : Fin (ℓ * k) → Fin 4, ∀ c ∈ indelBall (encH y), decH c = y)
    (htimeH :
      ∀ y : Fin (ℓ * k) → Fin 4, synthesisTime (encH y) ≤ synthesisTime y + 4 * (n - ℓ * k)) :
    let ε := 4 * (r + ℓ + 3)
    let B := (T - ε) / ℓ
    let m := Nat.log 2 (synthCodeSize k B)
    IsSingleIndelSynthEncoder (ℓ * m) n T (encA ℓ m k B n encH) ∧
      codeRedundancy n (Set.range (encA ℓ m k B n encH)).ncard = 2 * (n : ℝ) - (ℓ * m : ℝ) := by
  dsimp only
  set ε := 4 * (r + ℓ + 3)
  set B := (T - ε) / ℓ
  set m := Nat.log 2 (synthCodeSize k B)
  have hm : 2 ^ m ≤ synthCodeSize k B := Nat.pow_log_le_self 2 (by omega)
  have hmul : ℓ * B ≤ T - ε := Nat.mul_div_le (T - ε) ℓ
  have hT_bound : ℓ * B + 4 * ℓ + 4 * (n - ℓ * k) ≤ T := by
    omega
  exact ⟨encA_isSingleIndelSynthEncoder hk hm hT_bound hdecH htimeH,
    encA_redundancy hk hm hT_bound hdecH htimeH⟩

end Papers.arxiv_2305_07274
