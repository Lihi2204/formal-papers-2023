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
public import «Papers».arxiv_2305_07274.TenengoltsVT
public import «Papers».arxiv_2305_07274.BinaryCoding

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Direct Ranking/Unranking Encoder and Decoder for Synthesis-Constrained VT Codes

This module formalizes Section 3.3 (`\label{subsec:directencoder}`) of Chrisnata, Kiah, and Pham
(`arXiv:2305.07274v1`), constructing a direct ranking/unranking encoder $\mathrm{ENC}^{\mathcal{C}}$
and decoder $\mathrm{DEC}^{\mathcal{C}}$ mapping binary messages directly into the
synthesis-constrained quaternary Tenengolts code $\mathrm{VT}_n(a, b, T)$:
1. Constrained VT buckets `directBucket n ℓ T a b α` ($W_n(\ell, T, a, b, \alpha)$) and
   `directBucketStar n T a b` ($W_n(n, T, a, b, *) = \mathrm{VT}_n(a, b, T)$), their disjoint
   decomposition `directBucketStar_eq_biUnion`, base case Proposition `\ref{prop:basedirect}`
   (`directBucket_one`), and recursive decomposition `\eqref{eq:recdirect}` (`directBucket_succ` and
   `card_directBucket_succ`).
2. Direct unranking `unrankDirect` / `unrankDirectStar` (Algorithm `\ref{alg:unranking2}`) and
   ranking `rankDirect` / `rankDirectStar` (Algorithm `\ref{alg:ranking2}`) with full round-trip
   mutual inverse proofs (`rankDirect_unrankDirect`, `unrankDirect_rankDirect`,
   `rankDirect_bijOn`, `unrankDirect_bijOn`, `rankDirectStar_unrankDirectStar`,
   `unrankDirectStar_rankDirectStar`, `rankDirectStar_bijOn`, `unrankDirectStar_bijOn`).
3. Direct encoder `encC` (Algorithm `\ref{alg:directencoder}`), direct decoder `decC`
   (Algorithm `\ref{alg:directdecoder}`), and Theorem `\ref{thm:directencoder}`
   (`encC_isSingleIndelSynthEncoder`, `encC_isIndelSynthesisCode`, `exists_encC_redundancy_le`,
   `exists_encC_redundancy_le_with_ncard`, `exists_encC_redundancy_le_of_le`,
   `four_mul_le_synthCodeSize_of_two_point_five`, `encC_witness`).

## Main declarations

* `directBucket`, `directBucketStar`, `directBucketStar_eq_biUnion`, `directBucket_one`,
  `directStepCost`, `directSyndromeOffset`, `directSubBucket`, `directBucket_succ`,
  `card_directBucket_succ`: constrained VT buckets, base cases, and recursive decomposition.
* `unrankDirect`, `rankDirect`, `unrankDirect_mem`, `rankDirect_unrankDirect`,
  `unrankDirect_rankDirect`, `rankDirect_bijOn`, `unrankDirect_bijOn`: recursive unranking and
  ranking bijections on $W_n(\ell, T, a, b, \alpha)$.
* `unrankDirectStar`, `rankDirectStar`, `unrankDirectStar_mem`, `rankDirectStar_bounds_and_unrank`,
  `rankDirectStar_unrankDirectStar`, `unrankDirectStar_rankDirectStar`, `rankDirectStar_bijOn`,
  `unrankDirectStar_bijOn`: top-level unranking and ranking bijections on
  $\mathrm{VT}_n(a, b, T)$.
* `encC`, `decC`, `decC_encC`, `encC_isSingleIndelSynthEncoder`, `encC_isIndelSynthesisCode`,
  `exists_encC_redundancy_le`, `exists_encC_redundancy_le_with_ncard`,
  `exists_encC_redundancy_le_of_le`, `four_mul_le_synthCodeSize_of_two_point_five`,
  `encC_witness`: direct encoder, decoder, redundancy guarantees, and non-degenerate witness.

## Source correspondence

* `Deletion_Correcting_Codes_arxiv.tex`
  (`\label{subsec:directencoder}`):
  * Constrained VT buckets, `\eqref{eq:recdirect}`, Proposition `\ref{prop:basedirect}`
    (lines 755–770): `directBucket`, `directBucketStar`, `directBucketStar_eq_biUnion`,
    `directBucket_one`, `directBucket_succ`, `card_directBucket_succ`.
  * Algorithm `\ref{alg:unranking2}` (lines 772–783): `unrankDirect`, `unrankDirectStar`,
    `unrankDirect_bijOn`, `unrankDirectStar_bijOn`.
  * Algorithm `\ref{alg:ranking2}` (lines 786–795): `rankDirect`, `rankDirectStar`,
    `rankDirect_bijOn`, `rankDirectStar_bijOn`.
  * Algorithm `\ref{alg:directencoder}` (lines 800–808): `encC`.
  * Algorithm `\ref{alg:directdecoder}` (lines 812–821): `decC`.
  * Theorem `\ref{thm:directencoder}` (lines 823–826): `encC_isSingleIndelSynthEncoder`,
    `encC_isIndelSynthesisCode`, `exists_encC_redundancy_le`,
    `exists_encC_redundancy_le_with_ncard`, `exists_encC_redundancy_le_of_le`,
    `four_mul_le_synthCodeSize_of_two_point_five`, `encC_witness`.

## Formalization notes

* In Algorithm `\ref{alg:unranking2}` (line 781), the source writes
  $\mathrm{unrank}(j - S; n, \ell - 1, T - c, a - \mathbbm{1}_{\alpha \ge j}(\ell - 1),
  b - \alpha, j) \circ \alpha$,
  mistakenly writing the rank index $j$ instead of the chosen symbol index $k$ in both the
  indicator $\mathbbm{1}_{\alpha \ge k}(\ell - 1)$ and the recursive symbol parameter; we use $k$.
* In Algorithm `\ref{alg:ranking2}` (line 791), when $\ell = 1$ and $\alpha = *$, the source writes
  `return \alpha`, whereas the return value is the 1-based rank integer `1`.
* In Theorem `\ref{thm:directencoder}` (line 825), the source writes
  $2n - \lfloor \log_2 A(n, T) \rfloor + \log_2 n + 2$ bits of redundancy; accounting for both the
  pigeonhole factor $4n$ and rounding $2^m \le |\mathrm{VT}_n(a, b, T)| < 2^{m+1}$ yields
  $2n - \lfloor \log_2 A(n, T) \rfloor + \log_2 n + 3$ (`exists_encC_redundancy_le`).
-/

public section

namespace Papers.arxiv_2305_07274

/-! ### Constrained VT buckets $W_n(\ell, T, a, b, \alpha)$ and recursion -/

/-- The constrained quaternary VT bucket $W_n(\ell, T, a, b, \alpha)$ of length-$\ell$ quaternary
words ending in $\alpha$ with synthesis time at most $T$, auxiliary binary VT syndrome $a \bmod n$,
and coordinate sum $b \bmod 4$ (for $\ell \ge 1$, and empty for $\ell = 0$). -/
noncomputable def directBucket (n ℓ T : ℕ) (a : ZMod n) (b : ZMod 4) (α : Fin 4) :
    Finset (Fin ℓ → Fin 4) :=
  if hℓ : 1 ≤ ℓ then
    Finset.univ.filter (fun x : Fin ℓ → Fin 4 ↦
      x ⟨ℓ - 1, by omega⟩ = α ∧
        synthesisTime x ≤ T ∧
        (binVTSyndrome (auxBinSeq x) : ZMod n) = a ∧
        (∑ i : Fin ℓ, (symVal (x i) : ZMod 4)) = b)
  else ∅

theorem directBucket_def (n ℓ T : ℕ) (a : ZMod n) (b : ZMod 4) (α : Fin 4) :
    directBucket n ℓ T a b α =
      if hℓ : 1 ≤ ℓ then
        Finset.univ.filter (fun x : Fin ℓ → Fin 4 ↦
          x ⟨ℓ - 1, by omega⟩ = α ∧
            synthesisTime x ≤ T ∧
            (binVTSyndrome (auxBinSeq x) : ZMod n) = a ∧
            (∑ i : Fin ℓ, (symVal (x i) : ZMod 4)) = b)
      else ∅ := by unfold directBucket; rfl

@[simp]
theorem directBucket_zero (n T : ℕ) (a : ZMod n) (b : ZMod 4) (α : Fin 4) :
    directBucket n 0 T a b α = ∅ := by
  simp [directBucket_def]

@[simp]
theorem mem_directBucket_iff {n ℓ T : ℕ} (hℓ : 1 ≤ ℓ) {a : ZMod n} {b : ZMod 4} {α : Fin 4}
    {x : Fin ℓ → Fin 4} :
    x ∈ directBucket n ℓ T a b α ↔
      x ⟨ℓ - 1, by omega⟩ = α ∧
        synthesisTime x ≤ T ∧
        (binVTSyndrome (auxBinSeq x) : ZMod n) = a ∧
        (∑ i : Fin ℓ, (symVal (x i) : ZMod 4)) = b := by
  simp [directBucket_def, hℓ]

/-- The full constrained quaternary VT bucket
$W_n(n, T, a, b, *) = \mathrm{VT}_n(a, b, T)$ as a finite set. -/
def directBucketStar (n T : ℕ) (a : ZMod n) (b : ZMod 4) : Finset (Fin n → Fin 4) :=
  tenengoltsVTSynthFinset n a b T

theorem directBucketStar_def (n T : ℕ) (a : ZMod n) (b : ZMod 4) :
    directBucketStar n T a b = tenengoltsVTSynthFinset n a b T := by unfold directBucketStar; rfl

@[simp]
theorem mem_directBucketStar_iff {n T : ℕ} {a : ZMod n} {b : ZMod 4} {x : Fin n → Fin 4} :
    x ∈ directBucketStar n T a b ↔
      synthesisTime x ≤ T ∧
        (binVTSyndrome (auxBinSeq x) : ZMod n) = a ∧
        (∑ i : Fin n, (symVal (x i) : ZMod 4)) = b := by
  simp only [directBucketStar_def, mem_tenengoltsVTSynthFinset_iff, mem_tenengoltsVTSynth_iff,
    mem_tenengoltsVT_iff]
  tauto

/-- Distinct final symbols $\alpha \neq \beta$ yield pairwise disjoint buckets
$W_n(\ell, T, a, b, \alpha)$ and $W_n(\ell, T, a, b, \beta)$. -/
theorem directBucket_pairwiseDisjoint (n ℓ T : ℕ) (a : ZMod n) (b : ZMod 4) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 4)) (fun α ↦ directBucket n ℓ T a b α) := by
  intro α _ β _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxα hxβ
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp at hxα
  · rw [mem_directBucket_iff hℓ] at hxα hxβ
    exact hne (hxα.1.symm.trans hxβ.1)

/-- Partition $W_n(n, T, a, b, *) = \bigsqcup_{\alpha \in \Sigma} W_n(n, T, a, b, \alpha)$ for
$n \ge 1$. -/
theorem directBucketStar_eq_biUnion {n T : ℕ} (hn : 1 ≤ n) (a : ZMod n) (b : ZMod 4) :
    directBucketStar n T a b = Finset.univ.biUnion (fun α : Fin 4 ↦ directBucket n n T a b α) := by
  ext x
  simp only [mem_directBucketStar_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_directBucket_iff hn]
  constructor
  · rintro ⟨ht, ha, hb⟩
    exact ⟨x ⟨n - 1, by omega⟩, rfl, ht, ha, hb⟩
  · rintro ⟨_, _, ht, ha, hb⟩
    exact ⟨ht, ha, hb⟩

/-- Cardinality decomposition
$|W_n(n, T, a, b, *)| = \sum_{\alpha \in \Sigma} |W_n(n, T, a, b, \alpha)|$ for $n \ge 1$. -/
theorem card_directBucketStar {n T : ℕ} (hn : 1 ≤ n) (a : ZMod n) (b : ZMod 4) :
    (directBucketStar n T a b).card = ∑ α : Fin 4, (directBucket n n T a b α).card := by
  rw [directBucketStar_eq_biUnion hn, Finset.card_biUnion]
  intro α _ β _ hne
  exact directBucket_pairwiseDisjoint n n T a b (Set.mem_univ α) (Set.mem_univ β) hne

/-- Proposition `\ref{prop:basedirect}`: base case $\ell = 1$ of the bucket recursion,
$W_n(1, T, a, b, \alpha) = \{(\alpha)\}$ if $a = 0$, $\alpha \equiv b \pmod 4$, and
$\alpha \le T$, and $\emptyset$ otherwise. -/
theorem directBucket_one (n T : ℕ) (a : ZMod n) (b : ZMod 4) (α : Fin 4) :
    directBucket n 1 T a b α =
      if a = 0 ∧ (symVal α : ZMod 4) = b ∧ symVal α ≤ T then {fun _ : Fin 1 ↦ α} else ∅ := by
  split_ifs with hcond
  · rcases hcond with ⟨rfl, rfl, hT⟩
    ext x
    rw [mem_directBucket_iff (le_refl 1), Finset.mem_singleton]
    constructor
    · rintro ⟨hx0, _, _, _⟩
      ext i
      fin_cases i
      exact congrArg Fin.val hx0
    · rintro rfl
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [synthesisTime_eq_wordNorm_diffWord, wordNorm_def, Fin.sum_univ_one]
        simpa using hT
      · simp [binVTSyndrome_eq]
      · simp
  · ext x
    simp only [mem_directBucket_iff (le_refl 1), Finset.notMem_empty, iff_false]
    rintro ⟨hx0, hT, ha, hb⟩
    apply hcond
    have hx_eq : x = fun _ : Fin 1 ↦ α := by
      ext i
      fin_cases i
      exact congrArg Fin.val hx0
    subst hx_eq
    refine ⟨?_, ?_, ?_⟩
    · simp [binVTSyndrome_eq] at ha
      exact ha.symm
    · simpa using hb
    · rw [synthesisTime_eq_wordNorm_diffWord, wordNorm_def, Fin.sum_univ_one] at hT
      simpa using hT

/-- Synthesis-time step cost $c = \alpha - i \bmod 4 \in \{1, 2, 3, 4\}$ incurred when appending
symbol $\alpha$ after symbol $i$. -/
def directStepCost (i α : Fin 4) : ℕ :=
  symVal (shiftMod4 ((symVal α : ℤ) - (symVal i : ℤ)))

theorem directStepCost_def (i α : Fin 4) :
    directStepCost i α = symVal (shiftMod4 ((symVal α : ℤ) - (symVal i : ℤ))) := by
  unfold directStepCost; rfl

/-- VT syndrome offset $\mathbbm{1}_{\alpha \ge i}(\ell - 1) \pmod n$ contributed by the last
auxiliary bit when appending $\alpha$ after $i$ at word length $\ell$. -/
def directSyndromeOffset (n ℓ : ℕ) (i α : Fin 4) : ZMod n :=
  if i ≤ α then ((ℓ - 1 : ℕ) : ZMod n) else 0

theorem directSyndromeOffset_def (n ℓ : ℕ) (i α : Fin 4) :
    directSyndromeOffset n ℓ i α = if i ≤ α then ((ℓ - 1 : ℕ) : ZMod n) else 0 := by
  unfold directSyndromeOffset; rfl

/-- The $i$-th recursive sub-bucket
$W_n(\ell - 1, T - c, a - \mathbbm{1}_{\alpha \ge i}(\ell - 1), b - \alpha, i)$ (guarded by
$c \le T$). -/
noncomputable def directSubBucket (n ℓ T : ℕ) (a : ZMod n) (b : ZMod 4) (α i : Fin 4) :
    Finset (Fin (ℓ - 1) → Fin 4) :=
  if directStepCost i α ≤ T then
    directBucket n (ℓ - 1) (T - directStepCost i α)
      (a - directSyndromeOffset n ℓ i α) (b - (symVal α : ZMod 4)) i
  else ∅

theorem directSubBucket_def (n ℓ T : ℕ) (a : ZMod n) (b : ZMod 4) (α i : Fin 4) :
    directSubBucket n ℓ T a b α i =
      if directStepCost i α ≤ T then
        directBucket n (ℓ - 1) (T - directStepCost i α)
          (a - directSyndromeOffset n ℓ i α) (b - (symVal α : ZMod 4)) i
      else ∅ := by unfold directSubBucket; rfl

private lemma fin_snoc_injective {m : ℕ} (α : Fin 4) :
    Function.Injective (fun y : Fin (m + 1) → Fin 4 ↦ (Fin.snoc y α : Fin (m + 2) → Fin 4)) := by
  intro y₁ y₂ h
  ext i
  have hi := congrFun h i.castSucc
  simp only [Fin.snoc_castSucc] at hi
  exact congrArg Fin.val hi

private lemma synthesisTime_snoc {m : ℕ} (y : Fin (m + 1) → Fin 4) (α : Fin 4) :
    synthesisTime (Fin.snoc y α) = synthesisTime y + directStepCost (y (Fin.last m)) α := by
  rw [synthesisTime_eq_wordNorm_diffWord, synthesisTime_eq_wordNorm_diffWord,
    wordNorm_diffWord_snoc, directStepCost_def]

private lemma binVTSyndrome_auxBinSeq_snoc {m : ℕ} (y : Fin (m + 1) → Fin 4) (α : Fin 4) :
    binVTSyndrome (auxBinSeq (Fin.snoc y α)) =
      binVTSyndrome (auxBinSeq y) + (if y (Fin.last m) ≤ α then m + 1 else 0) := by
  rw [binVTSyndrome_eq, binVTSyndrome_eq]
  have hcast :
      (∑ k : Fin m, (k.castSucc.val + 1) * (auxBinSeq (Fin.snoc y α) k.castSucc).val) =
        ∑ k : Fin m, (k.val + 1) * (auxBinSeq y k).val := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [auxBinSeq_apply, Fin.val_castSucc]
    have h0 : (Fin.snoc (α := fun _ ↦ Fin 4) y α) ⟨k.val, by omega⟩ = y ⟨k.val, by omega⟩ := by
      have hk : (⟨k.val, by omega⟩ : Fin (m + 2)) =
          (⟨k.val, by omega⟩ : Fin (m + 1)).castSucc := rfl
      rw [hk, Fin.snoc_castSucc]
    have h1 : (Fin.snoc (α := fun _ ↦ Fin 4) y α) ⟨k.val + 1, by omega⟩ =
        y ⟨k.val + 1, by omega⟩ := by
      have hk : (⟨k.val + 1, by omega⟩ : Fin (m + 2)) =
          (⟨k.val + 1, by omega⟩ : Fin (m + 1)).castSucc := rfl
      rw [hk, Fin.snoc_castSucc]
    simp only [h0, h1]
  have hlast :
      ((Fin.last m).val + 1) * (auxBinSeq (Fin.snoc y α) (Fin.last m)).val =
        if y (Fin.last m) ≤ α then m + 1 else 0 := by
    simp only [auxBinSeq_apply, Fin.val_last]
    have h0 : (Fin.snoc (α := fun _ ↦ Fin 4) y α) ⟨m, by omega⟩ = y (Fin.last m) := by
      have hm : (⟨m, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc := rfl
      rw [hm, Fin.snoc_castSucc]
    have h1 : (Fin.snoc (α := fun _ ↦ Fin 4) y α) ⟨m + 1, by omega⟩ = α := by
      have hm : (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
      rw [hm, Fin.snoc_last]
    simp only [h0, h1]
    split_ifs <;> simp [ZMod.val_one]
  calc ∑ j : Fin (m + 1), (j.val + 1) * (auxBinSeq (Fin.snoc y α) j).val
    _ = (∑ k : Fin m, (k.castSucc.val + 1) * (auxBinSeq (Fin.snoc y α) k.castSucc).val) +
          ((Fin.last m).val + 1) * (auxBinSeq (Fin.snoc y α) (Fin.last m)).val :=
        Fin.sum_univ_castSucc _
    _ = (∑ k : Fin m, (k.val + 1) * (auxBinSeq y k).val) +
          if y (Fin.last m) ≤ α then m + 1 else 0 := by
        rw [hcast, hlast]

private lemma sum_symVal_snoc {m : ℕ} (y : Fin (m + 1) → Fin 4) (α : Fin 4) :
    (∑ k : Fin (m + 2), (symVal (Fin.snoc (α := fun _ ↦ Fin 4) y α k) : ZMod 4)) =
      (∑ k : Fin (m + 1), (symVal (y k) : ZMod 4)) + (symVal α : ZMod 4) := by
  conv_lhs => rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Recursion `\eqref{eq:recdirect}` for $\ell = m + 2 \ge 2$: appending $\alpha$ maps the four
sub-buckets $W_n(m + 1, T - c, a - \mathbbm{1}_{\alpha \ge i}(m + 1), b - \alpha, i)$ bijectively
and disjointly onto $W_n(m + 2, T, a, b, \alpha)$. -/
theorem directBucket_succ (n m T : ℕ) (a : ZMod n) (b : ZMod 4) (α : Fin 4) :
    directBucket n (m + 2) T a b α =
      Finset.univ.biUnion (fun i : Fin 4 ↦
        (directSubBucket n (m + 2) T a b α i).image (fun y ↦ Fin.snoc y α)) := by
  ext x
  simp only [mem_directBucket_iff (by omega : 1 ≤ m + 2), Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_image, directSubBucket_def]
  constructor
  · rintro ⟨hx_last, hT, ha, hb⟩
    have hx_init_last : (Fin.init x) (Fin.last m) = (Fin.init x) ⟨m, by omega⟩ := rfl
    have hx_eq : x = Fin.snoc (Fin.init x) α := by
      calc x = Fin.snoc (Fin.init x) (x (Fin.last (m + 1))) := (Fin.snoc_init_self x).symm
        _ = Fin.snoc (Fin.init x) α := by congr 1
    refine ⟨(Fin.init x) ⟨m, by omega⟩, Fin.init x, ?_, hx_eq.symm⟩
    rw [hx_eq, synthesisTime_snoc, hx_init_last] at hT
    rw [hx_eq, binVTSyndrome_auxBinSeq_snoc, hx_init_last] at ha
    rw [hx_eq, sum_symVal_snoc] at hb
    have hc_le : directStepCost ((Fin.init x) ⟨m, by omega⟩) α ≤ T := by omega
    simp only [hc_le, ↓reduceIte, mem_directBucket_iff (by omega : 1 ≤ (m + 2) - 1)]
    refine ⟨rfl, by omega, ?_, eq_sub_of_add_eq hb⟩
    rw [directSyndromeOffset_def]
    have ha_cast :
        (binVTSyndrome (auxBinSeq (Fin.init x)) : ZMod n) +
          (if (Fin.init x) ⟨m, by omega⟩ ≤ α then ((m + 1 : ℕ) : ZMod n) else 0) = a := by
      convert ha using 1
      push_cast
      split_ifs <;> simp
    exact eq_sub_of_add_eq ha_cast
  · rintro ⟨i, y, hy, rfl⟩
    split_ifs at hy with hc_le
    · rw [mem_directBucket_iff (by omega : 1 ≤ (m + 2) - 1)] at hy
      rcases hy with ⟨hy_last, hy_T, hy_a, hy_b⟩
      have hy_last' : y (Fin.last m) = i := hy_last
      have hidx : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
      refine ⟨by rw [hidx, Fin.snoc_last], ?_, ?_, ?_⟩
      · rw [synthesisTime_snoc, hy_last']
        omega
      · rw [directSyndromeOffset_def] at hy_a
        rw [binVTSyndrome_auxBinSeq_snoc, hy_last']
        have hadd : (binVTSyndrome (auxBinSeq y) : ZMod n) +
            (if i ≤ α then ((m + 2 - 1 : ℕ) : ZMod n) else 0) = a :=
          eq_sub_iff_add_eq.mp hy_a
        convert hadd using 1
        push_cast
        split_ifs <;> simp
      · rw [sum_symVal_snoc]
        exact eq_sub_iff_add_eq.mp hy_b
    · simp at hy

/-- Cardinality recurrence for `\eqref{eq:recdirect}`:
$|W_n(m + 2, T, a, b, \alpha)| =
\sum_{i \in \Sigma} |W_n(m + 1, T - c, a - \mathbbm{1}_{\alpha \ge i}(m + 1), b - \alpha, i)|$. -/
theorem card_directBucket_succ (n m T : ℕ) (a : ZMod n) (b : ZMod 4) (α : Fin 4) :
    (directBucket n (m + 2) T a b α).card =
      ∑ i : Fin 4, (directSubBucket n (m + 2) T a b α i).card := by
  rw [directBucket_succ, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.card_image_of_injective _ (fin_snoc_injective α)
  · intro i _ i' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_image] at hx hx'
    rcases hx with ⟨y, hy, rfl⟩
    rcases hx' with ⟨y', hy', h_eq⟩
    have hy_eq : y = y' := (fin_snoc_injective α h_eq).symm
    subst hy_eq
    simp only [directSubBucket_def] at hy hy'
    split_ifs at hy hy' with hc1 hc2
    · rw [mem_directBucket_iff (by omega : 1 ≤ (m + 2) - 1)] at hy hy'
      exact hne (hy.1.symm.trans hy'.1)
    · simp at hy'
    · simp at hy
    · simp at hy

/-! ### Direct unranking and ranking (`Algorithms \ref{alg:unranking2}` and `\ref{alg:ranking2}`) -/

/-- Recursive unranking map `unrankDirect` (Algorithm `\ref{alg:unranking2}` for $\alpha \neq *$):
returns the $j$-th word (1-based) in $W_n(\ell, T, a, b, \alpha)$. -/
noncomputable def unrankDirect (n : ℕ) :
    (ℓ T : ℕ) → ZMod n → ZMod 4 → Fin 4 → ℕ → (Fin ℓ → Fin 4)
  | 0, _, _, _, _, _ => fun i ↦ Fin.elim0 i
  | 1, _, _, _, α, _ => fun _ ↦ α
  | m + 2, T, a, b, α, j =>
    let w0 := (directSubBucket n (m + 2) T a b α 0).card
    let w1 := (directSubBucket n (m + 2) T a b α 1).card
    let w2 := (directSubBucket n (m + 2) T a b α 2).card
    if j ≤ w0 then
      Fin.snoc (unrankDirect n (m + 1) (T - directStepCost 0 α)
        (a - directSyndromeOffset n (m + 2) 0 α) (b - (symVal α : ZMod 4)) 0 j) α
    else if j ≤ w0 + w1 then
      Fin.snoc (unrankDirect n (m + 1) (T - directStepCost 1 α)
        (a - directSyndromeOffset n (m + 2) 1 α) (b - (symVal α : ZMod 4)) 1 (j - w0)) α
    else if j ≤ w0 + w1 + w2 then
      Fin.snoc (unrankDirect n (m + 1) (T - directStepCost 2 α)
        (a - directSyndromeOffset n (m + 2) 2 α) (b - (symVal α : ZMod 4)) 2 (j - (w0 + w1))) α
    else
      Fin.snoc (unrankDirect n (m + 1) (T - directStepCost 3 α)
        (a - directSyndromeOffset n (m + 2) 3 α) (b - (symVal α : ZMod 4)) 3
        (j - (w0 + w1 + w2))) α

@[simp]
theorem unrankDirect_zero (n T : ℕ) (a : ZMod n) (b : ZMod 4) (α : Fin 4) (j : ℕ) :
    unrankDirect n 0 T a b α j = fun i ↦ Fin.elim0 i := by unfold unrankDirect; rfl

@[simp]
theorem unrankDirect_one (n T : ℕ) (a : ZMod n) (b : ZMod 4) (α : Fin 4) (j : ℕ) :
    unrankDirect n 1 T a b α j = fun _ ↦ α := by unfold unrankDirect; rfl

private def fourPrefixOffset (w : Fin 4 → ℕ) : Fin 4 → ℕ
  | 0 => 0
  | 1 => w 0
  | 2 => w 0 + w 1
  | 3 => w 0 + w 1 + w 2

private lemma fourPrefixOffset_zero (w : Fin 4 → ℕ) : fourPrefixOffset w 0 = 0 := rfl
private lemma fourPrefixOffset_one (w : Fin 4 → ℕ) : fourPrefixOffset w 1 = w 0 := rfl
private lemma fourPrefixOffset_two (w : Fin 4 → ℕ) : fourPrefixOffset w 2 = w 0 + w 1 := rfl
private lemma fourPrefixOffset_three (w : Fin 4 → ℕ) :
    fourPrefixOffset w 3 = w 0 + w 1 + w 2 := rfl

private lemma four_branch_select {α : Type*} (w : Fin 4 → ℕ) (f : Fin 4 → ℕ → α)
    (β : Fin 4) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ w β) :
    let j := fourPrefixOffset w β + r
    1 ≤ j ∧ j ≤ w 0 + w 1 + w 2 + w 3 ∧
      (if j ≤ w 0 then f 0 j
       else if j ≤ w 0 + w 1 then f 1 (j - w 0)
       else if j ≤ w 0 + w 1 + w 2 then f 2 (j - (w 0 + w 1))
       else f 3 (j - (w 0 + w 1 + w 2))) = f β r := by
  rcases β with ⟨_ | _ | _ | _ | _, hβlt⟩
  · have h0 : (⟨0, hβlt⟩ : Fin 4) = 0 := Fin.ext rfl
    rw [h0] at hr2 ⊢
    rw [fourPrefixOffset_zero]
    simp only [zero_add, hr2, ↓reduceIte]
    exact ⟨hr1, by omega, trivial⟩
  · have h1 : (⟨0 + 1, hβlt⟩ : Fin 4) = 1 := Fin.ext rfl
    rw [h1] at hr2 ⊢
    rw [fourPrefixOffset_one]
    have hnot0 : ¬ (w 0 + r ≤ w 0) := by omega
    have hle1 : w 0 + r ≤ w 0 + w 1 := by omega
    simp only [hnot0, hle1, ↓reduceIte, Nat.add_sub_cancel_left]
    exact ⟨by omega, by omega, trivial⟩
  · have h2 : (⟨0 + 1 + 1, hβlt⟩ : Fin 4) = 2 := Fin.ext rfl
    rw [h2] at hr2 ⊢
    rw [fourPrefixOffset_two]
    have hnot0 : ¬ ((w 0 + w 1) + r ≤ w 0) := by omega
    have hnot1 : ¬ ((w 0 + w 1) + r ≤ w 0 + w 1) := by omega
    have hle2 : (w 0 + w 1) + r ≤ w 0 + w 1 + w 2 := by omega
    simp only [hnot0, hnot1, hle2, ↓reduceIte, Nat.add_sub_cancel_left]
    exact ⟨by omega, by omega, trivial⟩
  · have h3 : (⟨0 + 1 + 1 + 1, hβlt⟩ : Fin 4) = 3 := Fin.ext rfl
    rw [h3] at hr2 ⊢
    rw [fourPrefixOffset_three]
    have hnot0 : ¬ ((w 0 + w 1 + w 2) + r ≤ w 0) := by omega
    have hnot1 : ¬ ((w 0 + w 1 + w 2) + r ≤ w 0 + w 1) := by omega
    have hnot2 : ¬ ((w 0 + w 1 + w 2) + r ≤ w 0 + w 1 + w 2) := by omega
    simp only [hnot0, hnot1, hnot2, ↓reduceIte, Nat.add_sub_cancel_left]
    exact ⟨by omega, by omega, trivial⟩
  · omega

/-- Recursive ranking map `rankDirect` (Algorithm `\ref{alg:ranking2}` for $\alpha \neq *$):
returns the 1-based rank of $\mathbf{x} \in W_n(\ell, T, a, b, \alpha)$. -/
noncomputable def rankDirect (n : ℕ) :
    (ℓ T : ℕ) → ZMod n → ZMod 4 → Fin 4 → (Fin ℓ → Fin 4) → ℕ
  | 0, _, _, _, _, _ => 0
  | 1, _, _, _, _, _ => 1
  | m + 2, T, a, b, α, x =>
    let β := x ⟨m, by omega⟩
    fourPrefixOffset (fun i ↦ (directSubBucket n (m + 2) T a b α i).card) β +
      rankDirect n (m + 1) (T - directStepCost β α)
        (a - directSyndromeOffset n (m + 2) β α) (b - (symVal α : ZMod 4)) β (Fin.init x)

@[simp]
theorem rankDirect_zero (n T : ℕ) (a : ZMod n) (b : ZMod 4) (α : Fin 4) (x : Fin 0 → Fin 4) :
    rankDirect n 0 T a b α x = 0 := by unfold rankDirect; rfl

@[simp]
theorem rankDirect_one (n T : ℕ) (a : ZMod n) (b : ZMod 4) (α : Fin 4) (x : Fin 1 → Fin 4) :
    rankDirect n 1 T a b α x = 1 := by unfold rankDirect; rfl

private lemma mem_directBucket_of_pos_card_subBucket {n m T : ℕ} {a : ZMod n} {b : ZMod 4}
    {α i : Fin 4} (hpos : 1 ≤ (directSubBucket n (m + 2) T a b α i).card) :
    directStepCost i α ≤ T ∧
      (directSubBucket n (m + 2) T a b α i).card =
        (directBucket n (m + 1) (T - directStepCost i α)
          (a - directSyndromeOffset n (m + 2) i α) (b - (symVal α : ZMod 4)) i).card := by
  simp only [directSubBucket_def] at hpos ⊢
  split_ifs at hpos ⊢ with hc
  · exact ⟨hc, rfl⟩
  · simp at hpos

private lemma snoc_mem_directBucket_of_mem_sub {n m T : ℕ} {a : ZMod n} {b : ZMod 4}
    {α i : Fin 4} {y : Fin (m + 1) → Fin 4} (hc : directStepCost i α ≤ T)
    (hy : y ∈ directBucket n (m + 1) (T - directStepCost i α)
      (a - directSyndromeOffset n (m + 2) i α) (b - (symVal α : ZMod 4)) i) :
    Fin.snoc y α ∈ directBucket n (m + 2) T a b α := by
  rw [directBucket_succ]
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨y, ?_, rfl⟩⟩
  simp only [directSubBucket_def, hc, ↓reduceIte]
  exact hy

private lemma snoc_penultimate {m : ℕ} (y : Fin (m + 1) → Fin 4) (α : Fin 4) :
    (Fin.snoc y α : Fin (m + 2) → Fin 4) ⟨m, by omega⟩ = y (Fin.last m) := by
  have hm : (⟨m, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc := rfl
  rw [hm, Fin.snoc_castSucc]

private lemma init_snoc_word {m : ℕ} (y : Fin (m + 1) → Fin 4) (α : Fin 4) :
    Fin.init (Fin.snoc (α := fun _ ↦ Fin 4) y α) = y := by
  ext i
  simp [Fin.init, Fin.snoc_castSucc]

private lemma unrankDirect_step_aux {n m T : ℕ} {a : ZMod n} {b : ZMod 4} {α k : Fin 4}
    {off j : ℕ}
    (hoff : fourPrefixOffset (fun i ↦ (directSubBucket n (m + 2) T a b α i).card) k = off)
    (hc : directStepCost k α ≤ T)
    {y : Fin (m + 1) → Fin 4}
    (hy : y ∈ directBucket n (m + 1) (T - directStepCost k α)
      (a - directSyndromeOffset n (m + 2) k α) (b - (symVal α : ZMod 4)) k)
    (hrank : rankDirect n (m + 1) (T - directStepCost k α)
      (a - directSyndromeOffset n (m + 2) k α) (b - (symVal α : ZMod 4)) k y = j - off)
    (hle : off ≤ j) :
    Fin.snoc (α := fun _ ↦ Fin 4) y α ∈ directBucket n (m + 2) T a b α ∧
      rankDirect n (m + 2) T a b α (Fin.snoc (α := fun _ ↦ Fin 4) y α) = j := by
  refine ⟨snoc_mem_directBucket_of_mem_sub hc hy, ?_⟩
  unfold rankDirect
  have hlast : (Fin.snoc (α := fun _ ↦ Fin 4) y α) ⟨m, by omega⟩ = k := by
    rw [snoc_penultimate]
    exact ((mem_directBucket_iff (by omega : 1 ≤ m + 1)).mp hy).1
  have hinit := init_snoc_word y α
  simp only [hlast, hinit, hoff]
  omega

/-- Soundness of `unrankDirect` and `rankDirect` for $1 \le \ell$ and
$1 \le j \le |W_n(\ell, T, a, b, \alpha)|$: `unrankDirect` lands in $W_n(\ell, T, a, b, \alpha)$ and
`rankDirect` recovers $j$. -/
theorem unrankDirect_mem_and_rank {n ℓ T : ℕ} (hℓ : 1 ≤ ℓ) (a : ZMod n) (b : ZMod 4) (α : Fin 4)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ (directBucket n ℓ T a b α).card) :
    unrankDirect n ℓ T a b α j ∈ directBucket n ℓ T a b α ∧
      rankDirect n ℓ T a b α (unrankDirect n ℓ T a b α j) = j := by
  induction ℓ generalizing T a b α j with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [directBucket_one] at hj2 ⊢
      split_ifs at hj2 with hcond
      · simp only [Finset.card_singleton] at hj2
        have hj_eq : j = 1 := by omega
        subst hj_eq
        simp [hcond]
      · simp only [Finset.card_empty] at hj2
        omega
    | succ m =>
      change j ≤ (directBucket n (m + 2) T a b α).card at hj2
      rw [card_directBucket_succ, Fin.sum_univ_four] at hj2
      unfold unrankDirect
      dsimp only
      set w0 := (directSubBucket n (m + 2) T a b α 0).card
      set w1 := (directSubBucket n (m + 2) T a b α 1).card
      set w2 := (directSubBucket n (m + 2) T a b α 2).card
      split_ifs with h0 h1 h2
      · obtain ⟨hc, hcard⟩ := mem_directBucket_of_pos_card_subBucket (by omega : 1 ≤ w0)
        obtain ⟨hmem, hrank⟩ := ih (T := T - directStepCost 0 α) (j := j) (by omega)
          (a - directSyndromeOffset n (m + 2) 0 α) (b - (symVal α : ZMod 4)) 0 hj1
          (by rw [← hcard]; omega)
        exact unrankDirect_step_aux (fourPrefixOffset_zero _) hc hmem (by simpa using hrank)
          (Nat.zero_le j)
      · obtain ⟨hc, hcard⟩ := mem_directBucket_of_pos_card_subBucket (by omega : 1 ≤ w1)
        obtain ⟨hmem, hrank⟩ := ih (T := T - directStepCost 1 α) (j := j - w0) (by omega)
          (a - directSyndromeOffset n (m + 2) 1 α) (b - (symVal α : ZMod 4)) 1 (by omega)
          (by rw [← hcard]; omega)
        exact unrankDirect_step_aux (fourPrefixOffset_one _) hc hmem hrank (by omega)
      · obtain ⟨hc, hcard⟩ := mem_directBucket_of_pos_card_subBucket (by omega : 1 ≤ w2)
        obtain ⟨hmem, hrank⟩ := ih (T := T - directStepCost 2 α) (j := j - (w0 + w1)) (by omega)
          (a - directSyndromeOffset n (m + 2) 2 α) (b - (symVal α : ZMod 4)) 2 (by omega)
          (by rw [← hcard]; omega)
        exact unrankDirect_step_aux (fourPrefixOffset_two _) hc hmem hrank (by omega)
      · set w3 := (directSubBucket n (m + 2) T a b α 3).card
        obtain ⟨hc, hcard⟩ := mem_directBucket_of_pos_card_subBucket (by omega : 1 ≤ w3)
        obtain ⟨hmem, hrank⟩ :=
          ih (T := T - directStepCost 3 α) (j := j - (w0 + w1 + w2)) (by omega)
            (a - directSyndromeOffset n (m + 2) 3 α) (b - (symVal α : ZMod 4)) 3 (by omega)
            (by rw [← hcard]; omega)
        exact unrankDirect_step_aux (fourPrefixOffset_three _) hc hmem hrank (by omega)

theorem unrankDirect_mem {n ℓ T : ℕ} (hℓ : 1 ≤ ℓ) (a : ZMod n) (b : ZMod 4) (α : Fin 4)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ (directBucket n ℓ T a b α).card) :
    unrankDirect n ℓ T a b α j ∈ directBucket n ℓ T a b α :=
  (unrankDirect_mem_and_rank hℓ a b α hj1 hj2).1

theorem rankDirect_unrankDirect {n ℓ T : ℕ} (hℓ : 1 ≤ ℓ) (a : ZMod n) (b : ZMod 4) (α : Fin 4)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ (directBucket n ℓ T a b α).card) :
    rankDirect n ℓ T a b α (unrankDirect n ℓ T a b α j) = j :=
  (unrankDirect_mem_and_rank hℓ a b α hj1 hj2).2

/-- Left-inverse and range bounds of `rankDirect` on $W_n(\ell, T, a, b, \alpha)$: for
$\mathbf{x} \in W_n(\ell, T, a, b, \alpha)$ with $\ell \ge 1$, its rank lies in
$\{1, \dots, |W_n(\ell, T, a, b, \alpha)|\}$ and `unrankDirect` recovers $\mathbf{x}$. -/
theorem rankDirect_bounds_and_unrank {n ℓ T : ℕ} (hℓ : 1 ≤ ℓ) (a : ZMod n) (b : ZMod 4) (α : Fin 4)
    {x : Fin ℓ → Fin 4} (hx : x ∈ directBucket n ℓ T a b α) :
    1 ≤ rankDirect n ℓ T a b α x ∧
      rankDirect n ℓ T a b α x ≤ (directBucket n ℓ T a b α).card ∧
      unrankDirect n ℓ T a b α (rankDirect n ℓ T a b α x) = x := by
  induction ℓ generalizing T a b α with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [directBucket_one] at hx ⊢
      split_ifs at hx with hcond
      · rw [Finset.mem_singleton] at hx
        subst hx
        simp [hcond]
      · simp at hx
    | succ m =>
      rw [directBucket_succ, Finset.mem_biUnion] at hx
      rcases hx with ⟨β, _, hx_img⟩
      rw [Finset.mem_image] at hx_img
      rcases hx_img with ⟨y, hy_sub, rfl⟩
      obtain ⟨hc, hcard_sub⟩ :=
        mem_directBucket_of_pos_card_subBucket (Finset.card_pos.mpr ⟨y, hy_sub⟩)
      have hy_mem : y ∈ directBucket n (m + 1) (T - directStepCost β α)
          (a - directSyndromeOffset n (m + 2) β α) (b - (symVal α : ZMod 4)) β := by
        have h' : y ∈ directBucket n (m + 2 - 1) (T - directStepCost β α)
            (a - directSyndromeOffset n (m + 2) β α) (b - (symVal α : ZMod 4)) β := by
          simpa only [directSubBucket_def, hc, ↓reduceIte] using hy_sub
        exact h'
      have hlast : (Fin.snoc (α := fun _ ↦ Fin 4) y α) ⟨m, by omega⟩ = β := by
        rw [snoc_penultimate]
        exact ((mem_directBucket_iff (by omega : 1 ≤ m + 1)).mp hy_mem).1
      have hinit := init_snoc_word y α
      obtain ⟨hr1, hr2, hunr⟩ := ih (T := T - directStepCost β α) (x := y) (by omega)
        (a - directSyndromeOffset n (m + 2) β α) (b - (symVal α : ZMod 4)) β hy_mem
      change _ ∧ _ ≤ (directBucket n (m + 2) T a b α).card ∧ _
      rw [card_directBucket_succ, Fin.sum_univ_four]
      unfold rankDirect unrankDirect
      dsimp only
      simp only [hlast, hinit]
      have hsel := four_branch_select
        (fun i ↦ (directSubBucket n (m + 2) T a b α i).card)
        (fun i k ↦ Fin.snoc (α := fun _ ↦ Fin 4) (unrankDirect n (m + 1) (T - directStepCost i α)
          (a - directSyndromeOffset n (m + 2) i α) (b - (symVal α : ZMod 4)) i k) α)
        β hr1 (by rw [hcard_sub]; exact hr2)
      refine ⟨hsel.1, hsel.2.1, ?_⟩
      rw [hsel.2.2, hunr]

theorem unrankDirect_rankDirect {n ℓ T : ℕ} (hℓ : 1 ≤ ℓ) (a : ZMod n) (b : ZMod 4) (α : Fin 4)
    {x : Fin ℓ → Fin 4} (hx : x ∈ directBucket n ℓ T a b α) :
    unrankDirect n ℓ T a b α (rankDirect n ℓ T a b α x) = x :=
  (rankDirect_bounds_and_unrank hℓ a b α hx).2.2

/-- Recursive ranking `rankDirect` (Algorithm `\ref{alg:ranking2}` for $\alpha \neq *$) is a
bijection from $W_n(\ell, T, a, b, \alpha)$ onto $\{1, \dots, |W_n(\ell, T, a, b, \alpha)|\}$ for
$\ell \ge 1$. -/
theorem rankDirect_bijOn {n ℓ T : ℕ} (hℓ : 1 ≤ ℓ) (a : ZMod n) (b : ZMod 4) (α : Fin 4) :
    Set.BijOn (rankDirect n ℓ T a b α)
      (directBucket n ℓ T a b α : Set (Fin ℓ → Fin 4))
      (Set.Icc 1 (directBucket n ℓ T a b α).card) := by
  refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨hr1, hr2, _⟩ := rankDirect_bounds_and_unrank hℓ a b α hx
    exact ⟨hr1, hr2⟩
  · rw [← unrankDirect_rankDirect hℓ a b α hx₁, ← unrankDirect_rankDirect hℓ a b α hx₂, heq]
  · exact ⟨unrankDirect n ℓ T a b α j, unrankDirect_mem hℓ a b α hj.1 hj.2,
      rankDirect_unrankDirect hℓ a b α hj.1 hj.2⟩

/-- Recursive unranking `unrankDirect` (Algorithm `\ref{alg:unranking2}` for $\alpha \neq *$) is a
bijection from $\{1, \dots, |W_n(\ell, T, a, b, \alpha)|\}$ onto $W_n(\ell, T, a, b, \alpha)$ for
$\ell \ge 1$. -/
theorem unrankDirect_bijOn {n ℓ T : ℕ} (hℓ : 1 ≤ ℓ) (a : ZMod n) (b : ZMod 4) (α : Fin 4) :
    Set.BijOn (unrankDirect n ℓ T a b α)
      (Set.Icc 1 (directBucket n ℓ T a b α).card)
      (directBucket n ℓ T a b α : Set (Fin ℓ → Fin 4)) := by
  refine ⟨fun j hj ↦ unrankDirect_mem hℓ a b α hj.1 hj.2,
    fun j₁ hj₁ j₂ hj₂ heq ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← rankDirect_unrankDirect hℓ a b α hj₁.1 hj₁.2,
      ← rankDirect_unrankDirect hℓ a b α hj₂.1 hj₂.2, heq]
  · obtain ⟨hr1, hr2, hunr⟩ := rankDirect_bounds_and_unrank hℓ a b α hx
    exact ⟨rankDirect n ℓ T a b α x, ⟨hr1, hr2⟩, hunr⟩

/-- Top-level unranking map `unrankDirectStar` (Algorithm `\ref{alg:unranking2}` for $\alpha = *$):
returns the $j$-th codeword (1-based) in $W_n(n, T, a, b, *) = \mathrm{VT}_n(a, b, T)$. -/
noncomputable def unrankDirectStar (n T : ℕ) (a : ZMod n) (b : ZMod 4) (j : ℕ) : Fin n → Fin 4 :=
  let c0 := (directBucket n n T a b 0).card
  let c1 := (directBucket n n T a b 1).card
  let c2 := (directBucket n n T a b 2).card
  if j ≤ c0 then
    unrankDirect n n T a b 0 j
  else if j ≤ c0 + c1 then
    unrankDirect n n T a b 1 (j - c0)
  else if j ≤ c0 + c1 + c2 then
    unrankDirect n n T a b 2 (j - (c0 + c1))
  else
    unrankDirect n n T a b 3 (j - (c0 + c1 + c2))

/-- Top-level ranking map `rankDirectStar` (Algorithm `\ref{alg:ranking2}` for $\alpha = *$):
returns the 1-based rank of $\mathbf{x} \in W_n(n, T, a, b, *) = \mathrm{VT}_n(a, b, T)$ (and `1`
when $n = 0$). -/
noncomputable def rankDirectStar (n T : ℕ) (a : ZMod n) (b : ZMod 4) (x : Fin n → Fin 4) : ℕ :=
  if hn : 1 ≤ n then
    let α := x ⟨n - 1, by omega⟩
    fourPrefixOffset (fun i ↦ (directBucket n n T a b i).card) α +
      rankDirect n n T a b α x
  else 1

private lemma unrankDirectStar_step_aux {n T : ℕ} (hn : 1 ≤ n) (a : ZMod n) (b : ZMod 4)
    (k : Fin 4) {off j : ℕ}
    (hoff : fourPrefixOffset (fun i ↦ (directBucket n n T a b i).card) k = off)
    {y : Fin n → Fin 4} (hmem : y ∈ directBucket n n T a b k)
    (hrank : rankDirect n n T a b k y = j - off) (hle : off ≤ j) :
    y ∈ directBucketStar n T a b ∧ rankDirectStar n T a b y = j := by
  have hlast : y ⟨n - 1, by omega⟩ = k := ((mem_directBucket_iff hn).mp hmem).1
  refine ⟨?_, ?_⟩
  · rw [directBucketStar_eq_biUnion hn]
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hmem⟩
  · simp only [rankDirectStar, hn, ↓reduceDIte, hlast, hoff]
    omega

/-- Soundness of `unrankDirectStar` and `rankDirectStar` for $1 \le n$ and
$1 \le j \le |W_n(n, T, a, b, *)|$. -/
theorem unrankDirectStar_mem_and_rank {n T : ℕ} (hn : 1 ≤ n) (a : ZMod n) (b : ZMod 4)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ (directBucketStar n T a b).card) :
    unrankDirectStar n T a b j ∈ directBucketStar n T a b ∧
      rankDirectStar n T a b (unrankDirectStar n T a b j) = j := by
  rw [card_directBucketStar hn, Fin.sum_univ_four] at hj2
  unfold unrankDirectStar
  dsimp only
  set c0 := (directBucket n n T a b 0).card
  set c1 := (directBucket n n T a b 1).card
  set c2 := (directBucket n n T a b 2).card
  split_ifs with h0 h1 h2
  · obtain ⟨hmem, hrank⟩ := unrankDirect_mem_and_rank (T := T) hn a b 0 hj1 h0
    exact unrankDirectStar_step_aux hn a b 0 (fourPrefixOffset_zero _) hmem (by simpa using hrank)
      (Nat.zero_le j)
  · obtain ⟨hmem, hrank⟩ :=
      unrankDirect_mem_and_rank (T := T) (j := j - c0) hn a b 1 (by omega) (by omega)
    exact unrankDirectStar_step_aux hn a b 1 (fourPrefixOffset_one _) hmem hrank (by omega)
  · obtain ⟨hmem, hrank⟩ :=
      unrankDirect_mem_and_rank (T := T) (j := j - (c0 + c1)) hn a b 2 (by omega) (by omega)
    exact unrankDirectStar_step_aux hn a b 2 (fourPrefixOffset_two _) hmem hrank (by omega)
  · obtain ⟨hmem, hrank⟩ :=
      unrankDirect_mem_and_rank (T := T) (j := j - (c0 + c1 + c2)) hn a b 3 (by omega) (by omega)
    exact unrankDirectStar_step_aux hn a b 3 (fourPrefixOffset_three _) hmem hrank (by omega)

theorem unrankDirectStar_mem {n T : ℕ} (hn : 1 ≤ n) (a : ZMod n) (b : ZMod 4)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ (directBucketStar n T a b).card) :
    unrankDirectStar n T a b j ∈ directBucketStar n T a b :=
  (unrankDirectStar_mem_and_rank hn a b hj1 hj2).1

theorem rankDirectStar_unrankDirectStar {n T : ℕ} (hn : 1 ≤ n) (a : ZMod n) (b : ZMod 4)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ (directBucketStar n T a b).card) :
    rankDirectStar n T a b (unrankDirectStar n T a b j) = j :=
  (unrankDirectStar_mem_and_rank hn a b hj1 hj2).2

/-- Left-inverse and range bounds of `rankDirectStar` on
$W_n(n, T, a, b, *) = \mathrm{VT}_n(a, b, T)$ for $n \ge 1$: for
$\mathbf{x} \in W_n(n, T, a, b, *)$, its rank lies in $\{1, \dots, |W_n(n, T, a, b, *)|\}$ and
`unrankDirectStar` recovers $\mathbf{x}$. -/
theorem rankDirectStar_bounds_and_unrank {n T : ℕ} (hn : 1 ≤ n) (a : ZMod n) (b : ZMod 4)
    {x : Fin n → Fin 4} (hx : x ∈ directBucketStar n T a b) :
    1 ≤ rankDirectStar n T a b x ∧
      rankDirectStar n T a b x ≤ (directBucketStar n T a b).card ∧
      unrankDirectStar n T a b (rankDirectStar n T a b x) = x := by
  have hx_mem : x ∈ directBucket n n T a b (x ⟨n - 1, by omega⟩) := by
    rw [mem_directBucketStar_iff] at hx
    rw [mem_directBucket_iff hn]
    exact ⟨rfl, hx⟩
  obtain ⟨hr1, hr2, hunr⟩ := rankDirect_bounds_and_unrank hn a b (x ⟨n - 1, by omega⟩) hx_mem
  rw [card_directBucketStar hn, Fin.sum_univ_four]
  unfold rankDirectStar unrankDirectStar
  dsimp only
  simp only [hn, ↓reduceDIte]
  have hsel := four_branch_select
    (fun i ↦ (directBucket n n T a b i).card)
    (fun i k ↦ unrankDirect n n T a b i k)
    (x ⟨n - 1, by omega⟩) hr1 hr2
  refine ⟨hsel.1, hsel.2.1, ?_⟩
  rw [hsel.2.2, hunr]

/-- Left-inverse property of `rankDirectStar` and `unrankDirectStar` on
$W_n(n, T, a, b, *) = \mathrm{VT}_n(a, b, T)$ for $n \ge 1$. -/
theorem unrankDirectStar_rankDirectStar {n T : ℕ} (hn : 1 ≤ n) (a : ZMod n) (b : ZMod 4)
    {x : Fin n → Fin 4} (hx : x ∈ directBucketStar n T a b) :
    unrankDirectStar n T a b (rankDirectStar n T a b x) = x :=
  (rankDirectStar_bounds_and_unrank hn a b hx).2.2

/-- Algorithm `\ref{alg:ranking2}` (`rankDirectStar`) is a bijection from
$W_n(n, T, a, b, *) = \mathrm{VT}_n(a, b, T)$ onto $\{1, \dots, |W_n(n, T, a, b, *)|\}$ for
$n \ge 1$. -/
theorem rankDirectStar_bijOn {n T : ℕ} (hn : 1 ≤ n) (a : ZMod n) (b : ZMod 4) :
    Set.BijOn (rankDirectStar n T a b)
      (directBucketStar n T a b : Set (Fin n → Fin 4))
      (Set.Icc 1 (directBucketStar n T a b).card) := by
  refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨hr1, hr2, _⟩ := rankDirectStar_bounds_and_unrank hn a b hx
    exact ⟨hr1, hr2⟩
  · rw [← unrankDirectStar_rankDirectStar hn a b hx₁,
      ← unrankDirectStar_rankDirectStar hn a b hx₂, heq]
  · exact ⟨unrankDirectStar n T a b j, unrankDirectStar_mem hn a b hj.1 hj.2,
      rankDirectStar_unrankDirectStar hn a b hj.1 hj.2⟩

/-- Algorithm `\ref{alg:unranking2}` (`unrankDirectStar`) is a bijection from
$\{1, \dots, |W_n(n, T, a, b, *)|\}$ onto $W_n(n, T, a, b, *) = \mathrm{VT}_n(a, b, T)$ for
$n \ge 1$. -/
theorem unrankDirectStar_bijOn {n T : ℕ} (hn : 1 ≤ n) (a : ZMod n) (b : ZMod 4) :
    Set.BijOn (unrankDirectStar n T a b)
      (Set.Icc 1 (directBucketStar n T a b).card)
      (directBucketStar n T a b : Set (Fin n → Fin 4)) := by
  refine ⟨fun j hj ↦ unrankDirectStar_mem hn a b hj.1 hj.2,
    fun j₁ hj₁ j₂ hj₂ heq ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← rankDirectStar_unrankDirectStar hn a b hj₁.1 hj₁.2,
      ← rankDirectStar_unrankDirectStar hn a b hj₂.1 hj₂.2, heq]
  · obtain ⟨hr1, hr2, hunr⟩ := rankDirectStar_bounds_and_unrank hn a b hx
    exact ⟨rankDirectStar n T a b x, ⟨hr1, hr2⟩, hunr⟩

/-! ### Direct encoder and decoder (`\ref{alg:directencoder}`, `\ref{alg:directdecoder}`,
`\ref{thm:directencoder}`) -/

/-- Algorithm `\ref{alg:directencoder}`: the direct encoder
$\mathrm{ENC}^{\mathcal{C}}(m, \mathbf{x}; n, T, a, b)$ encoding a binary message
$\mathbf{x} \in \{0, 1\}^m$ as the $(\mathrm{bitsToNat}(\mathbf{x}) + 1)$-st codeword of
$\mathrm{VT}_n(a, b, T)$. -/
noncomputable def encC (m n T : ℕ) (a : ZMod n) (b : ZMod 4) (x : Fin m → ZMod 2) :
    Fin n → Fin 4 :=
  unrankDirectStar n T a b (bitsToNat x + 1)

theorem encC_def (m n T : ℕ) (a : ZMod n) (b : ZMod 4) (x : Fin m → ZMod 2) :
    encC m n T a b x = unrankDirectStar n T a b (bitsToNat x + 1) := by
  unfold encC
  rfl

/-- Algorithm `\ref{alg:directdecoder}`: the direct decoder
$\mathrm{DEC}^{\mathcal{C}}(m; n, T, a, b, \mathbf{y})$ recovering an $m$-bit binary message from a
single-indel corrupted received word $\mathbf{y} \in \Sigma^{n*}$ via $\mathrm{DEC}_{a, b}$ and
direct ranking in $W_n(n, T, a, b, *)$. -/
noncomputable def decC (m n T : ℕ) (a : ZMod n) (b : ZMod 4) (y : List (Fin 4)) :
    Fin m → ZMod 2 :=
  natToBits m (rankDirectStar n T a b (tenengoltsDec n a b y) - 1)

theorem decC_def (m n T : ℕ) (a : ZMod n) (b : ZMod 4) (y : List (Fin 4)) :
    decC m n T a b y = natToBits m (rankDirectStar n T a b (tenengoltsDec n a b y) - 1) := by
  unfold decC
  rfl

/-- Every codeword produced by `encC` lies in $\mathrm{VT}_n(a, b, T)$ whenever $1 \le n$ and
$2^m \le |\mathrm{VT}_n(a, b, T)|$. -/
theorem encC_mem_tenengoltsVTSynth {m n T : ℕ} (hn : 1 ≤ n) {a : ZMod n} {b : ZMod 4}
    (hm : 2 ^ m ≤ (tenengoltsVTSynthFinset n a b T).card) (x : Fin m → ZMod 2) :
    encC m n T a b x ∈ tenengoltsVTSynth n a b T := by
  have hlt : bitsToNat x < 2 ^ m := bitsToNat_lt_two_pow x
  have hmem := unrankDirectStar_mem hn a b (j := bitsToNat x + 1) (by omega)
    (by simpa [directBucketStar_def] using (by omega : bitsToNat x + 1 ≤
      (tenengoltsVTSynthFinset n a b T).card))
  rwa [directBucketStar_def, mem_tenengoltsVTSynthFinset_iff] at hmem

/-- Single-indel decoding correctness of `decC` for `encC`: for every message
$\mathbf{x} \in \{0, 1\}^m$ and every received word
$\mathbf{y} \in \mathcal{B}(\mathrm{ENC}^{\mathcal{C}}(\mathbf{x}))$,
$\mathrm{DEC}^{\mathcal{C}}(\mathbf{y}) = \mathbf{x}$. -/
theorem decC_encC {m n T : ℕ} (hn : 1 ≤ n) {a : ZMod n} {b : ZMod 4}
    (hm : 2 ^ m ≤ (tenengoltsVTSynthFinset n a b T).card)
    (x : Fin m → ZMod 2) {y : List (Fin 4)} (hy : y ∈ indelBall (encC m n T a b x)) :
    decC m n T a b y = x := by
  have hx_vt : encC m n T a b x ∈ tenengoltsVT n a b :=
    (encC_mem_tenengoltsVTSynth hn hm x).1
  have hdec : tenengoltsDec n a b y = encC m n T a b x :=
    tenengoltsDec_correct a b hx_vt hy
  have hlt : bitsToNat x < 2 ^ m := bitsToNat_lt_two_pow x
  rw [decC_def, hdec, encC_def, rankDirectStar_unrankDirectStar hn a b (by omega)
    (by simpa [directBucketStar_def] using (by omega : bitsToNat x + 1 ≤
      (tenengoltsVTSynthFinset n a b T).card)),
    Nat.add_sub_cancel, natToBits_bitsToNat]

/-- Theorem `\ref{thm:directencoder}` (Part 1): whenever $1 \le n$ and
$2^m \le |\mathrm{VT}_n(a, b, T)|$, `encC m n T a b` is a single-indel correcting
synthesis-constrained encoder for parameters $(n, T)$. -/
theorem encC_isSingleIndelSynthEncoder {m n T : ℕ} (hn : 1 ≤ n) {a : ZMod n} {b : ZMod 4}
    (hm : 2 ^ m ≤ (tenengoltsVTSynthFinset n a b T).card) :
    IsSingleIndelSynthEncoder m n T (encC m n T a b) :=
  ⟨⟨decC m n T a b, fun x _ hy ↦ decC_encC hn hm x hy⟩,
    fun x ↦ (encC_mem_tenengoltsVTSynth hn hm x).2⟩

/-- Theorem `\ref{thm:directencoder}` (Part 2): the code
$\mathcal{C} = \{\mathrm{ENC}^{\mathcal{C}}(m, \mathbf{x}; n, T, a, b) :
\mathbf{x} \in \{0, 1\}^m\}$ is an $(n, T, \mathcal{B})$-synthesis code of cardinality $2^m$. -/
theorem encC_isIndelSynthesisCode {m n T : ℕ} (hn : 1 ≤ n) {a : ZMod n} {b : ZMod 4}
    (hm : 2 ^ m ≤ (tenengoltsVTSynthFinset n a b T).card) :
    IsIndelSynthesisCode n T (Set.range (encC m n T a b)) ∧
      (Set.range (encC m n T a b)).ncard = 2 ^ m := by
  have henc := encC_isSingleIndelSynthEncoder hn hm
  refine ⟨henc.isIndelSynthesisCode, ?_⟩
  rw [Set.ncard_range_of_injective henc.injective]
  simp

/-- Theorem `\ref{thm:directencoder}` (Part 3): for every $n \ge 1$ and $T$ with
$1 \le A(n, T)$, there exist $a \in \mathbb{Z}_n$, $b \in \mathbb{Z}_4$, and $m \in \mathbb{N}$
with $2^m \le |\mathrm{VT}_n(a, b, T)|$ such that `encC m n T a b` is a single-indel correcting
synthesis-constrained encoder of redundancy at most
$2n - \lfloor \log_2 A(n, T) \rfloor + \log_2 n + 3$ bits. -/
theorem exists_encC_redundancy_le {n T : ℕ} (hn : 1 ≤ n) (hA : 1 ≤ synthCodeSize n T) :
    ∃ (a : ZMod n) (b : ZMod 4) (m : ℕ),
      2 ^ m ≤ (tenengoltsVTSynthFinset n a b T).card ∧
      IsSingleIndelSynthEncoder m n T (encC m n T a b) ∧
      codeRedundancy n (2 ^ m) ≤
        2 * (n : ℝ) - (Nat.log 2 (synthCodeSize n T) : ℝ) + Real.logb 2 (n : ℝ) + 3 := by
  obtain ⟨a, b, hcard⟩ := exists_tenengoltsVTSynth_card_ge hn T
  set C := (tenengoltsVTSynthFinset n a b T).card
  have hC_pos : 1 ≤ C := by
    by_contra h0
    have hC0 : C = 0 := by omega
    rw [hC0, mul_zero] at hcard
    omega
  let m := Nat.log 2 C
  have hm_le : 2 ^ m ≤ C := Nat.pow_log_le_self 2 (by omega : C ≠ 0)
  have hC_lt : C < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) C
  have hA_ne : synthCodeSize n T ≠ 0 := by omega
  have hA_pow : 2 ^ Nat.log 2 (synthCodeSize n T) ≤ synthCodeSize n T :=
    Nat.pow_log_le_self 2 hA_ne
  have hpow_le_nat : 2 ^ Nat.log 2 (synthCodeSize n T) ≤ 8 * n * 2 ^ m := by
    have hpow_succ : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    calc 2 ^ Nat.log 2 (synthCodeSize n T)
      _ ≤ synthCodeSize n T := hA_pow
      _ ≤ 4 * n * C := hcard
      _ ≤ 4 * n * (2 * 2 ^ m) := Nat.mul_le_mul_left (4 * n) (by omega)
      _ = 8 * n * 2 ^ m := by ring
  have hlog_le :
      Real.logb 2 ((2 : ℝ) ^ Nat.log 2 (synthCodeSize n T)) ≤
        Real.logb 2 (8 * (n : ℝ) * ((2 : ℝ) ^ m)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hpow_le_nat)
  have h8 : Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) = 3 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hlog_rhs :
      Real.logb 2 (8 * (n : ℝ) * ((2 : ℝ) ^ m)) = 3 + Real.logb 2 (n : ℝ) + (m : ℝ) := by
    have h8eq : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num) (by positivity),
      h8eq, h8, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  have hlog_lhs :
      Real.logb 2 ((2 : ℝ) ^ Nat.log 2 (synthCodeSize n T)) =
        (Nat.log 2 (synthCodeSize n T) : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  have hred : codeRedundancy n (2 ^ m) = 2 * (n : ℝ) - (m : ℝ) := by
    rw [codeRedundancy, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    ring
  refine ⟨a, b, m, hm_le, encC_isSingleIndelSynthEncoder hn hm_le, ?_⟩
  linarith

/-- Theorem `\ref{thm:directencoder}` (Part 3 with explicit codebook cardinality): for every
$n \ge 1$ and $T$ with $1 \le A(n, T)$, there exist $a \in \mathbb{Z}_n$,
$b \in \mathbb{Z}_4$, and $m \in \mathbb{N}$ with $2^m \le |\mathrm{VT}_n(a, b, T)|$ such
that `encC m n T a b` is a single-indel correcting synthesis-constrained encoder whose range
is an $(n, T, \mathcal{B})$-synthesis code of cardinality $2^m$ and redundancy at most
$2n - \lfloor \log_2 A(n, T) \rfloor + \log_2 n + 3$ bits. -/
theorem exists_encC_redundancy_le_with_ncard {n T : ℕ} (hn : 1 ≤ n)
    (hA : 1 ≤ synthCodeSize n T) :
    ∃ (a : ZMod n) (b : ZMod 4) (m : ℕ),
      2 ^ m ≤ (tenengoltsVTSynthFinset n a b T).card ∧
      IsSingleIndelSynthEncoder m n T (encC m n T a b) ∧
      IsIndelSynthesisCode n T (Set.range (encC m n T a b)) ∧
      (Set.range (encC m n T a b)).ncard = 2 ^ m ∧
      codeRedundancy n (2 ^ m) ≤
        2 * (n : ℝ) - (Nat.log 2 (synthCodeSize n T) : ℝ) + Real.logb 2 (n : ℝ) + 3 ∧
      codeRedundancy n (Set.range (encC m n T a b)).ncard ≤
        2 * (n : ℝ) - (Nat.log 2 (synthCodeSize n T) : ℝ) + Real.logb 2 (n : ℝ) + 3 := by
  obtain ⟨a, b, m, hm, henc, hred⟩ := exists_encC_redundancy_le hn hA
  obtain ⟨hcode, hncard⟩ := encC_isIndelSynthesisCode hn hm
  refine ⟨a, b, m, hm, henc, hcode, hncard, hred, ?_⟩
  rw [hncard]
  exact hred

/-- Theorem `\ref{thm:directencoder}` (all synthesis budgets $n \le T$, including
$n < T \le 4n$): for every $n \ge 1$ and $T \ge n$, there exist $a \in \mathbb{Z}_n$,
$b \in \mathbb{Z}_4$, and $m \in \mathbb{N}$ with $2^m \le |\mathrm{VT}_n(a, b, T)|$ such that
`encC m n T a b` is a single-indel correcting synthesis-constrained encoder whose range is an
$(n, T, \mathcal{B})$-synthesis code of cardinality $2^m$ and redundancy at most
$2n - \lfloor \log_2 A(n, T) \rfloor + \log_2 n + 3$ bits. -/
theorem exists_encC_redundancy_le_of_le {n T : ℕ} (hn : 1 ≤ n) (hT : n ≤ T) :
    ∃ (a : ZMod n) (b : ZMod 4) (m : ℕ),
      2 ^ m ≤ (tenengoltsVTSynthFinset n a b T).card ∧
      IsSingleIndelSynthEncoder m n T (encC m n T a b) ∧
      IsIndelSynthesisCode n T (Set.range (encC m n T a b)) ∧
      (Set.range (encC m n T a b)).ncard = 2 ^ m ∧
      codeRedundancy n (2 ^ m) ≤
        2 * (n : ℝ) - (Nat.log 2 (synthCodeSize n T) : ℝ) + Real.logb 2 (n : ℝ) + 3 ∧
      codeRedundancy n (Set.range (encC m n T a b)).ncard ≤
        2 * (n : ℝ) - (Nat.log 2 (synthCodeSize n T) : ℝ) + Real.logb 2 (n : ℝ) + 3 :=
  exists_encC_redundancy_le_with_ncard hn (one_le_synthCodeSize_of_le hT)

/-- Sufficient condition for $4n \le A(n, T)$: whenever $n \ge 2$ and $5n \le 2T$ (i.e.,
$T \ge 2.5 n$), the halving lower bound $4^n \le 2 A(n, T)$ implies $4n \le A(n, T)$. -/
theorem four_mul_le_synthCodeSize_of_two_point_five {n T : ℕ} (hn : 2 ≤ n)
    (hT : 5 * n ≤ 2 * T) :
    4 * n ≤ synthCodeSize n T := by
  have h8n : 8 * n ≤ 4 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have h16 : 16 ≤ 4 ^ k :=
        le_trans (by decide : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
      have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
      omega
  have hhalf := four_pow_le_two_mul_synthCodeSize hT
  omega

/-- Concrete non-degenerate joint witness for Theorem `\ref{thm:directencoder}` at
`n = 2, T = 5, a = 1, b = 1, m = 1` (satisfying `n < T ≤ 4 * n`, `5 * n ≤ 2 * T`, and
`4 * n ≤ synthCodeSize n T`): `2 ^ 1 ≤ |(tenengoltsVTSynthFinset 2 1 1 5)|`, `encC 1 2 5 1 1`
is a single-indel correcting synthesis-constrained encoder whose range is a
`(2, 5, \mathcal{B})`-synthesis code of cardinality `2 ^ 1`, and its redundancy satisfies the
Theorem `\ref{thm:directencoder}` upper bound. -/
theorem encC_witness :
    4 * 2 ≤ synthCodeSize 2 5 ∧
    2 ^ 1 ≤ (tenengoltsVTSynthFinset 2 1 1 5).card ∧
    IsSingleIndelSynthEncoder 1 2 5 (encC 1 2 5 1 1) ∧
    IsIndelSynthesisCode 2 5 (Set.range (encC 1 2 5 1 1)) ∧
    (Set.range (encC 1 2 5 1 1)).ncard = 2 ^ 1 ∧
    codeRedundancy 2 (Set.range (encC 1 2 5 1 1)).ncard ≤
      2 * (2 : ℝ) - (Nat.log 2 (synthCodeSize 2 5) : ℝ) + Real.logb 2 (2 : ℝ) + 3 := by
  have h4A : 4 * 2 ≤ synthCodeSize 2 5 :=
    four_mul_le_synthCodeSize_of_two_point_five (by omega) (by omega)
  have hm : 2 ^ 1 ≤ (tenengoltsVTSynthFinset 2 1 1 5).card := by decide
  have henc := encC_isSingleIndelSynthEncoder (by omega : 1 ≤ 2) hm
  obtain ⟨hcode, hncard⟩ := encC_isIndelSynthesisCode (by omega : 1 ≤ 2) hm
  have hred : codeRedundancy 2 (Set.range (encC 1 2 5 1 1)).ncard = 3 := by
    rw [hncard, codeRedundancy]
    have hlog2 : Real.logb 2 ((2 ^ 1 : ℕ) : ℝ) = 1 := by simp
    rw [hlog2]
    norm_num
  have hlogA : Nat.log 2 (synthCodeSize 2 5) = 3 := by
    rw [example_synthCodeSize_3_6.2.2.2.1]
    decide
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  refine ⟨h4A, hm, henc, hcode, hncard, ?_⟩
  rw [hred, hlogA, hlog2]
  norm_num

end Papers.arxiv_2305_07274
