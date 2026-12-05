module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Cantone, Simone Faro, Arianna
   Pavone, Caterina Viola, "Longest Common Substring and Longest Palindromic Substring in
   $\tilde{\mathcal{O}}(\sqrt{n})$ Time", arXiv:2309.01250, https://arxiv.org/abs/2309.01250.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01250.QuantumTests
public import Papers.arxiv_2309_01250.NoisyBinSearch
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Quantum LCS & LPS Algorithms and Asymptotic Complexity Bounds

This module combines the concrete elementary-gate quantum tests (`QuantumTests`) with the
one-sided-error noisy backtracking binary search (`NoisyBinSearch`) and sentinel padding
(`Strings`) to prove:

1. **End-to-end correctness (`quantumLCS_correct`, `quantumLPS_correct`)**: for arbitrary strings
   over `w₀`-bit alphabets padded to power-of-two lengths, the concrete quantum LCS and LPS
   algorithms return `lcsLength x y` and `lpsLength x`
   (`= (Cslib.Algorithms.Lean.Palindrome.longestPalindrome x).length`) with probability `≥ 2/3`.
2. **Concrete worst-case query and circuit-depth bounds** (`lcsTrialMaxDepth_ge`,
   `lpsTrialMaxDepth_ge`) directly dominating the `LayeredCircuit.depth` of all phase circuits.
3. **Headline asymptotic bounds (`Asymptotics.IsBigO Filter.atTop`)** matching every claimed
   bound in the Abstract, Section 1, Table 2, Section 3, Section 4, and Section 5 of
   `arXiv:2309.01250`:
   - `ROT`, `SFC`, `FPM`, `U_ψ`, `U_φ`, `U_ρ` circuit depths (`O(log² n)` / `O(log n)`);
   - LCS & LPS oracle queries: `O(√n log n)`;
   - LCS circuit depth: `O(√n log³ n)` (hence `O(√n log⁴ n)` binary and `O(√n log⁵ n)` general);
   - LPS circuit depth: `O(√n log³ n)` binary and `O(√n log⁴ n)` general.
4. **Unconditional non-degenerate joint-hypothesis witnesses** (`quantumLCS_nondegenerate_witness`,
   `quantumLPS_nondegenerate_witness`).
-/

namespace Papers.arxiv_2309_01250

open Cslib.Algorithms.Lean.Palindrome

public section

/-! ### Sentinel-Padded Bit Encodings -/

/-- Bit-vector embedding of an LCS alphabet symbol (`w₀` bits) plus the two sentinels `$` and `%`
into `w₀ + 2` bits. -/
@[expose] def encodeLCSSymbol {w₀ : ℕ} (s : Sum (Fin w₀ → Bool) Bool) : Fin (w₀ + 2) → Bool :=
  fun c ↦
    if h : c.val < w₀ then
      match s with | Sum.inl bits => bits ⟨c.val, h⟩ | Sum.inr _ => false
    else if c.val = w₀ then
      match s with | Sum.inl _ => false | Sum.inr _ => true
    else
      match s with | Sum.inl _ => false | Sum.inr b => b

theorem encodeLCSSymbol_injective {w₀ : ℕ} :
    Function.Injective (encodeLCSSymbol (w₀ := w₀)) := by
  intro a b hab
  have hflag := congrFun hab ⟨w₀, by omega⟩
  simp only [encodeLCSSymbol, lt_irrefl, ↓reduceDIte, ↓reduceIte] at hflag
  cases a with
  | inl fa =>
    cases b with
    | inl fb =>
      congr 1
      funext c
      have hc := congrFun hab ⟨c.val, by omega⟩
      simpa [encodeLCSSymbol, c.isLt] using hc
    | inr _ => simp at hflag
  | inr ba =>
    cases b with
    | inl _ => simp at hflag
    | inr bb =>
      congr 1
      have hlast := congrFun hab ⟨w₀ + 1, by omega⟩
      simpa [encodeLCSSymbol, show ¬ w₀ + 1 < w₀ by omega, show w₀ + 1 ≠ w₀ by omega] using hlast

/-- Bit-encoded sentinel-padded left LCS input string of length `n`. -/
@[expose] def encodePadLCSLeft {w₀ : ℕ} (x : List (Fin w₀ → Bool)) (n : ℕ) :
    Fin n → Fin (w₀ + 2) → Bool :=
  fun k ↦ encodeLCSSymbol (padLCSLeft x n k)

/-- Bit-encoded sentinel-padded right LCS input string of length `n`. -/
@[expose] def encodePadLCSRight {w₀ : ℕ} (y : List (Fin w₀ → Bool)) (n : ℕ) :
    Fin n → Fin (w₀ + 2) → Bool :=
  fun k ↦ encodeLCSSymbol (padLCSRight y n k)

theorem hasCircCommonSubstr_encodePadLCS_iff {w₀ n d : ℕ}
    (x y : List (Fin w₀ → Bool)) (hx : x.length < n) (hy : y.length < n) (hd : d ≤ n) :
    HasCircCommonSubstr (encodePadLCSLeft x n) (encodePadLCSRight y n) d ↔
      HasCommonSubstr x y d := by
  have hn : 0 < n := by omega
  rw [← hasCircCommonSubstr_padLCS_iff hx hy hd, ← exists_psiPred_iff_hasCircCommonSubstr,
    ← exists_psiPred_iff_hasCircCommonSubstr]
  constructor
  · rintro ⟨j, hj⟩
    rw [psiPred_eq_true_iff] at hj
    obtain ⟨i, hi⟩ := hj
    refine ⟨j, (psiPred_eq_true_iff _ _ _ _).mpr ⟨i, (phiPred_eq_true_iff hn _ _ _ _ _).mpr
      fun t ↦ ?_⟩⟩
    exact encodeLCSSymbol_injective ((phiPred_eq_true_iff hn _ _ _ _ _).mp hi t)
  · rintro ⟨j, hj⟩
    rw [psiPred_eq_true_iff] at hj
    obtain ⟨i, hi⟩ := hj
    refine ⟨j, (psiPred_eq_true_iff _ _ _ _).mpr ⟨i, (phiPred_eq_true_iff hn _ _ _ _ _).mpr
      fun t ↦ ?_⟩⟩
    exact congrArg encodeLCSSymbol ((phiPred_eq_true_iff hn _ _ _ _ _).mp hi t)

/-- Bit-vector embedding of an LPS alphabet symbol (`w₀` bits) plus the five sentinels `Fin 5`
into `w₀ + 4` bits. -/
@[expose] def encodeLPSSymbol {w₀ : ℕ} (s : Sum (Fin w₀ → Bool) (Fin 5)) : Fin (w₀ + 4) → Bool :=
  fun c ↦
    if h : c.val < w₀ then
      match s with | Sum.inl bits => bits ⟨c.val, h⟩ | Sum.inr _ => false
    else if c.val = w₀ then
      match s with | Sum.inl _ => false | Sum.inr _ => true
    else
      match s with
      | Sum.inl _ => false
      | Sum.inr k => encodeBits 3 k.val ⟨c.val - (w₀ + 1), by omega⟩

theorem encodeLPSSymbol_injective {w₀ : ℕ} :
    Function.Injective (encodeLPSSymbol (w₀ := w₀)) := by
  intro a b hab
  have hflag := congrFun hab ⟨w₀, by omega⟩
  simp only [encodeLPSSymbol, lt_irrefl, ↓reduceDIte, ↓reduceIte] at hflag
  cases a with
  | inl fa =>
    cases b with
    | inl fb =>
      congr 1
      funext c
      have hc := congrFun hab ⟨c.val, by omega⟩
      simpa [encodeLPSSymbol, c.isLt] using hc
    | inr _ => simp at hflag
  | inr ka =>
    cases b with
    | inl _ => simp at hflag
    | inr kb =>
      congr 1
      have hbits : encodeBits 3 ka.val = encodeBits 3 kb.val := by
        funext t
        have ht := congrFun hab ⟨w₀ + 1 + t.val, by omega⟩
        simpa [encodeLPSSymbol, show ¬ w₀ + 1 + t.val < w₀ by omega,
          show w₀ + 1 + t.val ≠ w₀ by omega, Nat.add_sub_cancel_left] using ht
      have hval := congrArg decodeBits hbits
      rw [decodeBits_encodeBits ka.val (by omega), decodeBits_encodeBits kb.val (by omega)] at hval
      exact Fin.ext hval

/-- Bit-encoded five-sentinel-padded LPS input string of length `n`. -/
@[expose] def encodePadLPS {w₀ : ℕ} (x : List (Fin w₀ → Bool)) (n : ℕ) :
    Fin n → Fin (w₀ + 4) → Bool :=
  fun k ↦ encodeLPSSymbol (padLPS x n k)

theorem hasCircPalSubstr_encodePadLPS_iff {w₀ n d : ℕ}
    (x : List (Fin w₀ → Bool)) (hx : 0 < x.length) (hpad : x.length + 2 ≤ n) (hd : d ≤ n) :
    (∃ i : Fin n, rhoPred (encodePadLPS x n) i.val d = true) ↔ HasPalSubstr x d := by
  rw [← hasCircPalSubstr_padLPS_iff hx hpad hd]
  have hn : 0 < n := by omega
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, (rhoPred_eq_true_iff hn _ _ _).mpr fun t ↦ ?_⟩
    exact encodeLPSSymbol_injective ((rhoPred_eq_true_iff hn _ _ _).mp hi t)
  · rintro ⟨i, hi⟩
    refine ⟨i, (rhoPred_eq_true_iff hn _ _ _).mpr fun t ↦ ?_⟩
    exact congrArg encodeLPSSymbol ((rhoPred_eq_true_iff hn _ _ _).mp hi t)

/-! ### End-to-End Quantum LCS and LPS Correctness Theorems -/

/-- Output probability distribution of the complete end-to-end quantum LCS algorithm on strings
`x, y : List (Fin w₀ → Bool)` padded to power-of-two length `2 ^ p`. -/
noncomputable def quantumLCSOutputProb {w₀ p : ℕ} (hp : 1 ≤ p)
    (x y : List (Fin w₀ → Bool)) (d : ℕ) : ℝ :=
  let q : ℕ → ℝ := fun len ↦
    if len ≤ 2 ^ p then
      lcsAmpAcceptProb hp (by omega : 1 ≤ w₀ + 2)
        (encodePadLCSLeft x (2 ^ p)) (encodePadLCSRight y (2 ^ p)) len
    else 0
  noisyBinSearchOutputProb (2 ^ p) q (3 * Nat.clog 2 (2 ^ p + 1) + 4) d

/-- **End-to-End Quantum LCS Correctness Theorem** (`arXiv:2309.01250`, Sections 3–4):
for any strings `x, y : List (Fin w₀ → Bool)` padded to power-of-two length `2 ^ p`
(`max x.length y.length < 2 ^ p`), running the one-sided-error backtracking binary search driven
by the amplified concrete elementary-gate 3-phase quantum test (`lcsSearchCircuit`,
`lcsVerifyCircuit`, `lcsFinalCheckCircuit`) returns the exact LCS length `lcsLength x y` with
probability `≥ 2 / 3`. -/
theorem quantumLCS_correct {w₀ p : ℕ} (hp : 1 ≤ p) (x y : List (Fin w₀ → Bool))
    (hx : x.length < 2 ^ p) (hy : y.length < 2 ^ p) :
    (2 : ℝ) / 3 ≤ quantumLCSOutputProb hp x y (lcsLength x y) := by
  set q : ℕ → ℝ := fun len ↦
    if len ≤ 2 ^ p then
      lcsAmpAcceptProb hp (by omega : 1 ≤ w₀ + 2)
        (encodePadLCSLeft x (2 ^ p)) (encodePadLCSRight y (2 ^ p)) len
    else 0
  have hopt_le : lcsLength x y ≤ 2 ^ p :=
    (lcsLength_le_min x y).trans (by omega)
  have hq0 : ∀ d, 0 ≤ q d := fun d ↦ by
    dsimp only [q]
    split_ifs with hd
    · exact (lcsAmpAcceptProb_spec hp (by omega) _ _ hd).1
    · exact le_rfl
  have hq1 : ∀ d, q d ≤ 1 := fun d ↦ by
    dsimp only [q]
    split_ifs with hd
    · exact (lcsAmpAcceptProb_spec hp (by omega) _ _ hd).2.1
    · norm_num
  have hfp : ∀ d, lcsLength x y < d → q d = 0 := fun d hgt ↦ by
    dsimp only [q]
    split_ifs with hd
    · refine (lcsAmpAcceptProb_spec hp (by omega) _ _ hd).2.2.1 ?_
      rw [hasCircCommonSubstr_encodePadLCS_iff x y hx hy hd, hasCommonSubstr_iff_le_lcsLength]
      omega
    · rfl
  have htp : ∀ d, d ≤ lcsLength x y → (7 : ℝ) / 8 ≤ q d := fun d hle ↦ by
    have hd : d ≤ 2 ^ p := hle.trans hopt_le
    simp only [q, hd, ↓reduceIte]
    refine (lcsAmpAcceptProb_spec hp (by omega) _ _ hd).2.2.2 ?_
    rw [hasCircCommonSubstr_encodePadLCS_iff x y hx hy hd, hasCommonSubstr_iff_le_lcsLength]
    exact hle
  exact noisyBinSearch_success_ge_two_thirds hopt_le hq0 hq1 hfp htp

/-- Output probability distribution of the complete end-to-end quantum LPS algorithm (with repaired
parity-split noisy binary search) on string `x : List (Fin w₀ → Bool)` padded to `2 ^ p`. -/
noncomputable def quantumLPSOutputProb {w₀ p : ℕ} (hp : 1 ≤ p)
    (x : List (Fin w₀ → Bool)) (d : ℕ) : ℝ :=
  if x.length = 0 then
    if d = 0 then 1 else 0
  else
    let q : ℕ → ℝ := fun len ↦
      if len ≤ 2 ^ p then
        lpsAmpAcceptProb hp (by omega : 1 ≤ w₀ + 4) (encodePadLPS x (2 ^ p)) len
      else 0
    let Ne := 2 ^ p / 2
    let No := (2 ^ p - 1) / 2
    let Te := 3 * Nat.clog 2 (Ne + 1) + 7
    let To := 3 * Nat.clog 2 (No + 1) + 7
    ∑ ke ∈ Finset.range (Ne + 1), ∑ ko ∈ Finset.range (No + 1),
      if max (2 * ke) (2 * ko + 1) = d then
        noisyBinSearchOutputProb Ne (fun k ↦ q (2 * k)) Te ke *
          noisyBinSearchOutputProb No (fun k ↦ q (2 * k + 1)) To ko
      else 0

/-- **End-to-End Quantum LPS Correctness Theorem** (`arXiv:2309.01250`, Section 5, repaired
parity-split search): for any string `x : List (Fin w₀ → Bool)` padded to power-of-two length
`2 ^ p` (`x.length + 2 ≤ 2 ^ p`), running the two independent parity-split noisy backtracking
binary searches driven by the amplified concrete elementary-gate 2-phase quantum test
(`lpsSearchCircuit`, `lpsFinalCheckCircuit`) returns the exact LPS length `lpsLength x`
(`= (Cslib.Algorithms.Lean.Palindrome.longestPalindrome x).length`) with probability `≥ 2 / 3`. -/
theorem quantumLPS_correct {w₀ p : ℕ} (hp : 1 ≤ p) (x : List (Fin w₀ → Bool))
    (hpad : x.length + 2 ≤ 2 ^ p) :
    (2 : ℝ) / 3 ≤ quantumLPSOutputProb hp x (lpsLength x) ∧
      lpsLength x = (longestPalindrome x).length := by
  refine ⟨?_, lpsLength_eq_longestPalindrome_length x⟩
  rcases Nat.eq_zero_or_pos x.length with hx0 | hxpos
  · have hl0 : lpsLength x = 0 := by
      have := (hasPalSubstr_lpsLength x).le_length; omega
    simp only [quantumLPSOutputProb, hx0, ↓reduceIte, hl0]
    norm_num
  · simp only [quantumLPSOutputProb, show x.length ≠ 0 by omega, ↓reduceIte]
    let q : ℕ → ℝ := fun len ↦
      if len ≤ 2 ^ p then
        lpsAmpAcceptProb hp (by omega : 1 ≤ w₀ + 4) (encodePadLPS x (2 ^ p)) len
      else 0
    let Ne := 2 ^ p / 2
    let No := (2 ^ p - 1) / 2
    let Te := 3 * Nat.clog 2 (Ne + 1) + 7
    let To := 3 * Nat.clog 2 (No + 1) + 7
    have hq0 : ∀ len, 0 ≤ q len := fun len ↦ by
      dsimp only [q]
      split_ifs with hd
      · exact (lpsAmpAcceptProb_spec hp (by omega) _ hd).1
      · exact le_rfl
    have hq1 : ∀ len, q len ≤ 1 := fun len ↦ by
      dsimp only [q]
      split_ifs with hd
      · exact (lpsAmpAcceptProb_spec hp (by omega) _ hd).2.1
      · norm_num
    let optE := Nat.findGreatest (fun k ↦ HasPalSubstr x (2 * k)) Ne
    let optO := Nat.findGreatest (fun k ↦ HasPalSubstr x (2 * k + 1)) No
    have hoptE_le : optE ≤ Ne := Nat.findGreatest_le _
    have hoptO_le : optO ≤ No := Nat.findGreatest_le _
    have hspecE : HasPalSubstr x (2 * optE) :=
      Nat.findGreatest_spec (P := fun k ↦ HasPalSubstr x (2 * k)) (Nat.zero_le _)
        (by simpa using hasPalSubstr_zero x)
    have hspecO : HasPalSubstr x (2 * optO + 1) :=
      Nat.findGreatest_spec (P := fun k ↦ HasPalSubstr x (2 * k + 1)) (Nat.zero_le _)
        (by simpa using hasPalSubstr_one hxpos)
    have hiffE : ∀ k, HasPalSubstr x (2 * k) ↔ k ≤ optE := fun k ↦
      ⟨fun hk ↦ Nat.le_findGreatest (P := fun k ↦ HasPalSubstr x (2 * k))
        (by have := hk.le_length; dsimp only [Ne]; omega) hk,
       fun hle ↦ hspecE.mono_same_parity (by omega) (by omega)⟩
    have hiffO : ∀ k, HasPalSubstr x (2 * k + 1) ↔ k ≤ optO := fun k ↦
      ⟨fun hk ↦ Nat.le_findGreatest (P := fun k ↦ HasPalSubstr x (2 * k + 1))
        (by have := hk.le_length; dsimp only [No]; omega) hk,
       fun hle ↦ hspecO.mono_same_parity (by omega) (by omega)⟩
    have hmax_eq : max (2 * optE) (2 * optO + 1) = lpsLength x := by
      apply le_antisymm
      · exact max_le hspecE.le_lpsLength hspecO.le_lpsLength
      · have hl := hasPalSubstr_lpsLength x
        by_cases hev : lpsLength x % 2 = 0
        · have hk : lpsLength x / 2 ≤ optE :=
            (hiffE _).mp (by rwa [show 2 * (lpsLength x / 2) = lpsLength x by omega])
          omega
        · have hk : lpsLength x / 2 ≤ optO :=
            (hiffO _).mp (by rwa [show 2 * (lpsLength x / 2) + 1 = lpsLength x by omega])
          omega
    have hprobE : (5 : ℝ) / 6 ≤ noisyBinSearchOutputProb Ne (fun k ↦ q (2 * k)) Te optE := by
      refine noisyBinSearch_success_ge_five_sixths hoptE_le (fun k ↦ hq0 _) (fun k ↦ hq1 _)
        (fun k hgt ↦ ?_) (fun k hle ↦ ?_)
      · dsimp only [q]
        split_ifs with hd
        · refine (lpsAmpAcceptProb_spec hp (by omega) _ hd).2.2.1 ?_
          rw [hasCircPalSubstr_encodePadLPS_iff x hxpos hpad hd, hiffE]; omega
        · rfl
      · have hd : 2 * k ≤ 2 ^ p := by dsimp only [Ne] at hoptE_le; omega
        simp only [q, hd, ↓reduceIte]
        refine (lpsAmpAcceptProb_spec hp (by omega) _ hd).2.2.2 ?_
        rw [hasCircPalSubstr_encodePadLPS_iff x hxpos hpad hd, hiffE]; exact hle
    have hprobO : (5 : ℝ) / 6 ≤ noisyBinSearchOutputProb No (fun k ↦ q (2 * k + 1)) To optO := by
      refine noisyBinSearch_success_ge_five_sixths hoptO_le (fun k ↦ hq0 _) (fun k ↦ hq1 _)
        (fun k hgt ↦ ?_) (fun k hle ↦ ?_)
      · dsimp only [q]
        split_ifs with hd
        · refine (lpsAmpAcceptProb_spec hp (by omega) _ hd).2.2.1 ?_
          rw [hasCircPalSubstr_encodePadLPS_iff x hxpos hpad hd, hiffO]; omega
        · rfl
      · have hd : 2 * k + 1 ≤ 2 ^ p := by dsimp only [No] at hoptO_le; omega
        simp only [q, hd, ↓reduceIte]
        refine (lpsAmpAcceptProb_spec hp (by omega) _ hd).2.2.2 ?_
        rw [hasCircPalSubstr_encodePadLPS_iff x hxpos hpad hd, hiffO]; exact hle
    let term : ℕ → ℕ → ℝ := fun ke ko ↦
      if max (2 * ke) (2 * ko + 1) = lpsLength x then
        noisyBinSearchOutputProb Ne (fun k ↦ q (2 * k)) Te ke *
          noisyBinSearchOutputProb No (fun k ↦ q (2 * k + 1)) To ko
      else 0
    have hterm_nn : ∀ ke ko : ℕ, 0 ≤ term ke ko := fun ke ko ↦ by
      dsimp only [term]
      split_ifs
      · exact mul_nonneg
          (noisyBinSearchOutputProb_nonneg (fun _ ↦ hq0 _) (fun _ ↦ hq1 _) Te ke)
          (noisyBinSearchOutputProb_nonneg (fun _ ↦ hq0 _) (fun _ ↦ hq1 _) To ko)
      · exact le_rfl
    have hsingle :
        noisyBinSearchOutputProb Ne (fun k ↦ q (2 * k)) Te optE *
          noisyBinSearchOutputProb No (fun k ↦ q (2 * k + 1)) To optO ≤
        ∑ ke ∈ Finset.range (Ne + 1), ∑ ko ∈ Finset.range (No + 1), term ke ko := by
      have h1 : term optE optO ≤ ∑ ko ∈ Finset.range (No + 1), term optE ko :=
        Finset.single_le_sum (fun ko _ ↦ hterm_nn optE ko) (Finset.mem_range.mpr (by omega))
      have h2 : (∑ ko ∈ Finset.range (No + 1), term optE ko) ≤
          ∑ ke ∈ Finset.range (Ne + 1), ∑ ko ∈ Finset.range (No + 1), term ke ko :=
        Finset.single_le_sum (fun ke _ ↦ Finset.sum_nonneg fun ko _ ↦ hterm_nn ke ko)
          (Finset.mem_range.mpr (by omega))
      have heq_t : term optE optO =
          noisyBinSearchOutputProb Ne (fun k ↦ q (2 * k)) Te optE *
            noisyBinSearchOutputProb No (fun k ↦ q (2 * k + 1)) To optO := by
        simp [term, hmax_eq]
      linarith
    change (2 : ℝ) / 3 ≤ ∑ ke ∈ Finset.range (Ne + 1), ∑ ko ∈ Finset.range (No + 1), term ke ko
    nlinarith

/-! ### Worst-Case Resource Counts & Asymptotic Complexity (`Asymptotics.IsBigO`) -/

/-- Worst-case oracle queries in a single 3-phase LCS trial on `2 ^ p`-padded strings. -/
@[expose] def lcsTrialQueries (p : ℕ) : ℕ :=
  2 * Nat.sqrt (2 ^ p) + 1

/-- Worst-case total circuit depth of a single 3-phase LCS trial (`Phase 1 + Phase 2 + Phase 3`)
on `2 ^ p`-padded strings over `w`-bit characters. -/
@[expose] def lcsTrialDepthBound (p w : ℕ) : ℕ :=
  Nat.sqrt (2 ^ p) *
      (88 * p ^ 2 + 16 * p * Nat.clog 2 w + 338 * p + 4 * Nat.clog 2 w + 4 * Nat.clog 2 p + 272) +
    (12 * p ^ 2 + 12 * p * Nat.clog 2 w + 58 * p + 2 * Nat.clog 2 w + 25)

/-- Every execution of the 3 concrete elementary-gate LCS phase circuits (for any BBHT iteration
counts `k₁, k₂ ≤ √(2^p)`) has combined circuit depth at most `lcsTrialDepthBound p w`. -/
theorem lcsTrialDepthBound_ge {p w k₁ k₂ : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (hk₁ : k₁ ≤ Nat.sqrt (2 ^ p)) (hk₂ : k₂ ≤ Nat.sqrt (2 ^ p)) :
    (lcsSearchCircuit hp hw k₁).depth + (lcsVerifyCircuit hp hw k₂).depth +
        (lcsFinalCheckCircuit (p := p) hw).depth ≤
      lcsTrialDepthBound p w := by
  have h1 := depth_lcsSearchCircuit_le hp hw k₁
  have h2 := depth_lcsVerifyCircuit_le hp hw k₂
  have h3 := depth_lcsFinalCheckCircuit_le (p := p) hw
  have hm1 := Nat.mul_le_mul_right
    (76 * p ^ 2 + 4 * p * Nat.clog 2 w + 280 * p + 2 * Nat.clog 2 w + 2 * Nat.clog 2 p + 236) hk₁
  have hm2 := Nat.mul_le_mul_right
    (12 * p ^ 2 + 12 * p * Nat.clog 2 w + 58 * p + 2 * Nat.clog 2 w + 2 * Nat.clog 2 p + 36) hk₂
  dsimp only [lcsTrialDepthBound]
  linarith

/-- Total worst-case oracle queries of the complete quantum LCS algorithm on length-`n` inputs. -/
@[expose] def lcsTotalQueries (n : ℕ) : ℕ :=
  let p := Nat.log 2 n + 1
  noisyBinSearchQueries (3 * Nat.clog 2 (2 ^ p + 1) + 4) * (33 * lcsTrialQueries p)

/-- Total worst-case elementary-gate circuit depth of the complete quantum LCS algorithm on
length-`n` inputs with `w`-bit padded symbols. -/
@[expose] def lcsTotalDepth (n w : ℕ) : ℕ :=
  let p := Nat.log 2 n + 1
  noisyBinSearchQueries (3 * Nat.clog 2 (2 ^ p + 1) + 4) * (33 * lcsTrialDepthBound p w)

/-- Worst-case oracle queries in a single 2-phase LPS trial on `2 ^ p`-padded strings. -/
@[expose] def lpsTrialQueries (p : ℕ) : ℕ :=
  Nat.sqrt (2 ^ p) + 1

/-- Worst-case total circuit depth of a single 2-phase LPS trial (`Phase 1 + Phase 2`) on
`2 ^ p`-padded strings over `w`-bit characters. -/
@[expose] def lpsTrialDepthBound (p w : ℕ) : ℕ :=
  Nat.sqrt (2 ^ p) *
      (8 * p ^ 2 + 8 * p * Nat.clog 2 w + 42 * p + 2 * Nat.clog 2 w + 2 * Nat.clog 2 p + 38) +
    (8 * p ^ 2 + 8 * p * Nat.clog 2 w + 42 * p + 2 * Nat.clog 2 w + 26)

/-- Every execution of the 2 concrete elementary-gate LPS phase circuits (for any BBHT iteration
count `k ≤ √(2^p)`) has combined circuit depth at most `lpsTrialDepthBound p w`. -/
theorem lpsTrialDepthBound_ge {p w k : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (hk : k ≤ Nat.sqrt (2 ^ p)) :
    (lpsSearchCircuit hp hw k).depth + (lpsFinalCheckCircuit (p := p) hw).depth ≤
      lpsTrialDepthBound p w := by
  have h1 := depth_lpsSearchCircuit_le hp hw k
  have h2 := depth_lpsFinalCheckCircuit_le (p := p) hw
  have hm := Nat.mul_le_mul_right
    (8 * p ^ 2 + 8 * p * Nat.clog 2 w + 42 * p + 2 * Nat.clog 2 w + 2 * Nat.clog 2 p + 38) hk
  dsimp only [lpsTrialDepthBound]
  linarith

/-- Total worst-case oracle queries of the complete quantum LPS algorithm (both parity branches) on
length-`n` inputs. -/
@[expose] def lpsTotalQueries (n : ℕ) : ℕ :=
  let p := Nat.log 2 (n + 1) + 1
  (noisyBinSearchQueries (3 * Nat.clog 2 (2 ^ p / 2 + 1) + 7) +
    noisyBinSearchQueries (3 * Nat.clog 2 ((2 ^ p - 1) / 2 + 1) + 7)) *
    (8 * lpsTrialQueries p)

/-- Total worst-case elementary-gate circuit depth of the complete quantum LPS algorithm (both
parity branches) on length-`n` inputs with `w`-bit padded symbols. -/
@[expose] def lpsTotalDepth (n w : ℕ) : ℕ :=
  let p := Nat.log 2 (n + 1) + 1
  (noisyBinSearchQueries (3 * Nat.clog 2 (2 ^ p / 2 + 1) + 7) +
    noisyBinSearchQueries (3 * Nat.clog 2 ((2 ^ p - 1) / 2 + 1) + 7)) *
    (8 * lpsTrialDepthBound p w)

/-! #### Asymptotic Helper Lemmas -/

private theorem log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private theorem one_le_inv_log2_mul_log {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ (Real.log 2)⁻¹ * Real.log (n : ℝ) := by
  have hpos := log_two_pos
  have hle : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  rw [inv_mul_eq_div, one_le_div hpos]
  exact hle

private theorem nat_log_le_div_log2 {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (n : ℝ) := by
  have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  have hpos := log_two_pos
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  exact hlog

private theorem nat_clog_le_four_div_log2 {m : ℕ} (hm : 2 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ 2 * (Real.log 2)⁻¹ * Real.log (m : ℝ) := by
  have h := Nat.clog_le_two_mul_logb (b := 2) (n := m) (by norm_num) hm
  rw [Real.logb, div_eq_mul_inv] at h
  linarith

private theorem nat_clog_add_le_const_log {n : ℕ} (hn : 4 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * (Real.log 2)⁻¹ * Real.log (n : ℝ) ∧
    ((Nat.log 2 (n + 1) + 1 : ℕ) : ℝ) ≤ 3 * (Real.log 2)⁻¹ * Real.log (n : ℝ) ∧
    (Nat.clog 2 (2 ^ (Nat.log 2 n + 1) + 1) : ℝ) ≤ 3 * (Real.log 2)⁻¹ * Real.log (n : ℝ) ∧
    (Nat.clog 2 (2 ^ (Nat.log 2 (n + 1) + 1) + 1) : ℝ) ≤ 4 * (Real.log 2)⁻¹ * Real.log (n : ℝ) ∧
    (Nat.clog 2 (Nat.clog 2 n + 3) : ℝ) ≤ 4 * (Real.log 2)⁻¹ * Real.log (n : ℝ) ∧
    (Nat.clog 2 (Nat.clog 2 n + 5) : ℝ) ≤ 4 * (Real.log 2)⁻¹ * Real.log (n : ℝ) := by
  have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log (n : ℝ) := one_le_inv_log2_mul_log (by omega)
  have hlog : (Nat.log 2 n : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (n : ℝ) :=
    nat_log_le_div_log2 (by omega)
  have hlog_succ : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 := by
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
    have hpow2 : 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) := by
      rw [show Nat.log 2 n + 2 = (Nat.log 2 n + 1) + 1 by omega, pow_succ]; ring
    have h1 : 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.one_le_two_pow
    have hlt2 : n + 1 < 2 ^ (Nat.log 2 n + 2) := by omega
    have := Nat.log_lt_of_lt_pow (by omega : n + 1 ≠ 0) hlt2
    omega
  have hclog_pow : ∀ k : ℕ, Nat.clog 2 (2 ^ k + 1) ≤ k + 1 := fun k ↦ by
    apply Nat.clog_le_of_le_pow
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hclog_le_self : ∀ m : ℕ, Nat.clog 2 m ≤ m := fun m ↦ by
    apply Nat.clog_le_of_le_pow
    exact (Nat.lt_two_pow_self).le
  have hclog_n : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
    apply Nat.clog_le_of_le_pow
    exact (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have hclog_w3 : Nat.clog 2 (Nat.clog 2 n + 3) ≤ Nat.log 2 n + 3 := by
    have hle : Nat.clog 2 n + 3 ≤ 2 ^ (Nat.log 2 n + 3) := by
      have h1' : Nat.log 2 n + 4 ≤ 2 ^ (Nat.log 2 n + 3) := by
        have hlt := Nat.lt_two_pow_self (n := Nat.log 2 n + 3)
        omega
      omega
    exact Nat.clog_le_of_le_pow hle
  have hclog_w5 : Nat.clog 2 (Nat.clog 2 n + 5) ≤ Nat.log 2 n + 3 := by
    have h2n : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hle : Nat.clog 2 n + 5 ≤ 2 ^ (Nat.log 2 n + 3) := by
      have h1' : 2 ^ (Nat.log 2 n + 3) = 8 * 2 ^ Nat.log 2 n := by rw [pow_add]; ring
      have h2' : 4 ≤ 2 ^ Nat.log 2 n := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) h2n
      have h3' : Nat.log 2 n < 2 ^ Nat.log 2 n := Nat.lt_two_pow_self
      omega
    exact Nat.clog_le_of_le_pow hle
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast; linarith
  · have hcast : (Nat.log 2 (n + 1) : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hlog_succ
    push_cast; linarith
  · have hcast : (Nat.clog 2 (2 ^ (Nat.log 2 n + 1) + 1) : ℝ) ≤ (Nat.log 2 n + 2 : ℝ) := by
      have := hclog_pow (Nat.log 2 n + 1); exact_mod_cast this
    linarith
  · have hcast : (Nat.clog 2 (2 ^ (Nat.log 2 (n + 1) + 1) + 1) : ℝ) ≤ (Nat.log 2 n + 3 : ℝ) := by
      have := (hclog_pow (Nat.log 2 (n + 1) + 1)).trans (by omega : Nat.log 2 (n + 1) + 2 ≤
        Nat.log 2 n + 3)
      exact_mod_cast this
    linarith
  · have hcast : (Nat.clog 2 (Nat.clog 2 n + 3) : ℝ) ≤ (Nat.log 2 n + 3 : ℝ) := by
      exact_mod_cast hclog_w3
    linarith
  · have hcast : (Nat.clog 2 (Nat.clog 2 n + 5) : ℝ) ≤ (Nat.log 2 n + 3 : ℝ) := by
      exact_mod_cast hclog_w5
    linarith

private theorem sqrt_pad_le {n : ℕ} (hn : 4 ≤ n) :
    (Nat.sqrt (2 ^ (Nat.log 2 n + 1)) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) ∧
    (Nat.sqrt (2 ^ (Nat.log 2 (n + 1) + 1)) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hle1 : 2 ^ (Nat.log 2 n + 1) ≤ 4 * n := by
    have := two_pow_log_succ_le_two_mul n
    have : max n 1 = n := max_eq_left (by omega)
    omega
  have hle2 : 2 ^ (Nat.log 2 (n + 1) + 1) ≤ 4 * n := by
    have := two_pow_log_succ_le_two_mul (n + 1)
    have : max (n + 1) 1 = n + 1 := max_eq_left (by omega)
    omega
  constructor
  · calc (Nat.sqrt (2 ^ (Nat.log 2 n + 1)) : ℝ)
        ≤ Real.sqrt ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by
          rw [Real.le_sqrt (by positivity) (by positivity), sq]
          exact_mod_cast Nat.sqrt_le _
      _ ≤ Real.sqrt ((4 * n : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hle1)
      _ = 2 * Real.sqrt (n : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · calc (Nat.sqrt (2 ^ (Nat.log 2 (n + 1) + 1)) : ℝ)
        ≤ Real.sqrt ((2 ^ (Nat.log 2 (n + 1) + 1) : ℕ) : ℝ) := by
          rw [Real.le_sqrt (by positivity) (by positivity), sq]
          exact_mod_cast Nat.sqrt_le _
      _ ≤ Real.sqrt ((4 * n : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hle2)
      _ = 2 * Real.sqrt (n : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem isBigO_log_pow_step {f : ℕ → ℝ} {k : ℕ}
    (hf : f =O[Filter.atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ k) :
    f =O[Filter.atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ (k + 1) := by
  rw [Asymptotics.isBigO_iff] at hf ⊢
  obtain ⟨c, hc⟩ := hf
  have hpos := log_two_pos
  refine ⟨max c 0 * (Real.log 2)⁻¹, ?_⟩
  filter_upwards [hc, Filter.eventually_ge_atTop 2] with n hn h2
  have hlog_ge : 1 ≤ (Real.log 2)⁻¹ * Real.log (n : ℝ) := one_le_inv_log2_mul_log h2
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hnorm_k : ‖Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ k‖ =
      Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ k :=
    Real.norm_of_nonneg (by positivity)
  have hnorm_k1 : ‖Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ (k + 1)‖ =
      Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ (k + 1) :=
    Real.norm_of_nonneg (by positivity)
  rw [hnorm_k] at hn
  rw [hnorm_k1, pow_succ]
  calc ‖f n‖ ≤ c * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ k) := hn
    _ ≤ max c 0 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity)
    _ = max c 0 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ k) * 1 := (mul_one _).symm
    _ ≤ max c 0 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ k) *
          ((Real.log 2)⁻¹ * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    _ = max c 0 * (Real.log 2)⁻¹ *
          (Real.sqrt (n : ℝ) * (Real.log (n : ℝ) ^ k * Real.log (n : ℝ))) := by ring

/-! #### Headline `Asymptotics.IsBigO` Complexity Theorems (`main.tex` Abstract, §1, Table 2) -/

/-- **Table 2 (`main.tex:372`) & Section 4 (`main.tex:360`)**: controlled circular shift `ROT` has
circuit depth `O(log² n)` for both binary strings (`w = 2`) and general alphabets (`w = O(log n)`).
-/
theorem rotDepth_isBigO :
    (fun n : ℕ ↦
      let p := Nat.log 2 n + 1
      let w := Nat.clog 2 n + 3
      ((2 * p ^ 2 + 2 * p * Nat.clog 2 w + 8 * p + 2 : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨100 * (Real.log 2)⁻¹ ^ 2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have h1 := one_le_inv_log2_mul_log (by omega : 2 ≤ n)
  have ⟨hp, _, _, _, hcw, _⟩ := nat_clog_add_le_const_log hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast at hp ⊢
  set L := (Real.log 2)⁻¹ * Real.log (n : ℝ)
  set P : ℝ := (Nat.log 2 n : ℝ) + 1
  set W : ℝ := (Nat.clog 2 (Nat.clog 2 n + 3) : ℝ)
  have hL2 : L ^ 2 = (Real.log 2)⁻¹ ^ 2 * Real.log (n : ℝ) ^ 2 := by dsimp [L]; ring
  have hL2_ge : 1 ≤ L ^ 2 := by nlinarith
  have hP_nn : 0 ≤ P := by positivity
  have hW_nn : 0 ≤ W := by positivity
  have hsq : P ^ 2 ≤ 4 * L ^ 2 := by nlinarith
  have hprod : P * W ≤ 8 * L ^ 2 := by nlinarith
  have hP_le : P ≤ 2 * L ^ 2 := by nlinarith
  linarith

/-- **Table 2 (`main.tex:373–374`) & Section 4–5**: our `SFC`, `FPM`, `U_ψ`, `U_φ`, and `U_ρ`
circuits all achieve depth `O(log² n)` (strictly strengthening the paper's `O(log³ n)` binary and
`O(log⁴ n)` general bounds). -/
theorem oraclesDepth_isBigO :
    (fun n : ℕ ↦
      let p := Nat.log 2 n + 1
      let w := Nat.clog 2 n + 3
      ((76 * p ^ 2 + 4 * p * Nat.clog 2 w + 280 * p + 2 * Nat.clog 2 w + 227 : ℕ) : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2000 * (Real.log 2)⁻¹ ^ 2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have h1 := one_le_inv_log2_mul_log (by omega : 2 ≤ n)
  have ⟨hp, _, _, _, hcw, _⟩ := nat_clog_add_le_const_log hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast at hp ⊢
  set L := (Real.log 2)⁻¹ * Real.log (n : ℝ)
  set P : ℝ := (Nat.log 2 n : ℝ) + 1
  set W : ℝ := (Nat.clog 2 (Nat.clog 2 n + 3) : ℝ)
  have hL2 : L ^ 2 = (Real.log 2)⁻¹ ^ 2 * Real.log (n : ℝ) ^ 2 := by dsimp [L]; ring
  have hL2_ge : 1 ≤ L ^ 2 := by nlinarith
  have hP_nn : 0 ≤ P := by positivity
  have hW_nn : 0 ≤ W := by positivity
  have hsq : P ^ 2 ≤ 4 * L ^ 2 := by nlinarith
  have hprod : P * W ≤ 8 * L ^ 2 := by nlinarith
  have hP_le : P ≤ 2 * L ^ 2 := by nlinarith
  have hW_le : W ≤ 4 * L ^ 2 := by nlinarith
  linarith

/-- **Section 3.1 (`main.tex:332`)**: total oracle queries of the quantum LCS algorithm is
`O(√n log n)`. -/
theorem lcsTotalQueries_isBigO :
    (fun n : ℕ ↦ (lcsTotalQueries n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10000 * (Real.log 2)⁻¹, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have h1 := one_le_inv_log2_mul_log (by omega : 2 ≤ n)
  have ⟨_, _, hclog, _, _, _⟩ := nat_clog_add_le_const_log hn
  have hsq := (sqrt_pad_le hn).1
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 1 ≤ n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  simp only [lcsTotalQueries, lcsTrialQueries]
  have hq : (noisyBinSearchQueries (3 * Nat.clog 2 (2 ^ (Nat.log 2 n + 1) + 1) + 4) : ℝ) ≤
      2 * (3 * (Nat.clog 2 (2 ^ (Nat.log 2 n + 1) + 1) : ℝ) + 4) := by
    exact_mod_cast noisyBinSearchQueries_le (3 * Nat.clog 2 (2 ^ (Nat.log 2 n + 1) + 1) + 4)
  push_cast
  set L := (Real.log 2)⁻¹ * Real.log (n : ℝ)
  have hA : (noisyBinSearchQueries (3 * Nat.clog 2 (2 ^ (Nat.log 2 n + 1) + 1) + 4) : ℝ) ≤
      26 * L := by linarith
  have hB : 33 * (2 * (Nat.sqrt (2 ^ (Nat.log 2 n + 1)) : ℝ) + 1) ≤ 165 * Real.sqrt (n : ℝ) := by
    linarith
  have hprod : (noisyBinSearchQueries (3 * Nat.clog 2 (2 ^ (Nat.log 2 n + 1) + 1) + 4) : ℝ) *
      (33 * (2 * (Nat.sqrt (2 ^ (Nat.log 2 n + 1)) : ℝ) + 1)) ≤
      (26 * L) * (165 * Real.sqrt (n : ℝ)) :=
    mul_le_mul hA hB (by positivity) (by linarith)
  have hL_eq : (26 * L) * (165 * Real.sqrt (n : ℝ)) =
      4290 * (Real.log 2)⁻¹ * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by dsimp [L]; ring
  nlinarith

/-- **Strong circuit-depth bound for LCS (binary & general alphabets `w ≤ ⌈log₂ n⌉ + 3`)**:
our concrete elementary-gate LCS implementation achieves total circuit depth `O(√n log³ n)`. -/
theorem lcsTotalDepth_isBigO_log3 :
    (fun n : ℕ ↦ (lcsTotalDepth n (Nat.clog 2 n + 3) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10000000 * (Real.log 2)⁻¹ ^ 3, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have h1 := one_le_inv_log2_mul_log (by omega : 2 ≤ n)
  have ⟨hp, _, hclog, _, hcw, _⟩ := nat_clog_add_le_const_log hn
  have hsq := (sqrt_pad_le hn).1
  have hcp : (Nat.clog 2 (Nat.log 2 n + 1) : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := Nat.log 2 n + 1)).le
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 1 ≤ n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  simp only [lcsTotalDepth, lcsTrialDepthBound]
  have hq : (noisyBinSearchQueries (3 * Nat.clog 2 (2 ^ (Nat.log 2 n + 1) + 1) + 4) : ℝ) ≤
      2 * (3 * (Nat.clog 2 (2 ^ (Nat.log 2 n + 1) + 1) : ℝ) + 4) := by
    exact_mod_cast noisyBinSearchQueries_le (3 * Nat.clog 2 (2 ^ (Nat.log 2 n + 1) + 1) + 4)
  push_cast at hp hcp ⊢
  set L := (Real.log 2)⁻¹ * Real.log (n : ℝ)
  set P : ℝ := (Nat.log 2 n : ℝ) + 1
  set W : ℝ := (Nat.clog 2 (Nat.clog 2 n + 3) : ℝ)
  have hL_nn : 0 ≤ L := by linarith
  have hL2_ge : 1 ≤ L ^ 2 := by nlinarith
  have hP2 : P ^ 2 ≤ 4 * L ^ 2 := by nlinarith
  have hPW : P * W ≤ 8 * L ^ 2 := by nlinarith
  have hP_le : P ≤ 2 * L ^ 2 := by nlinarith
  have hW_le : W ≤ 4 * L ^ 2 := by nlinarith
  have hCP_le : (Nat.clog 2 (Nat.log 2 n + 1) : ℝ) ≤ 2 * L ^ 2 := by linarith
  have hinner1 :
      88 * P ^ 2 + 16 * P * W + 338 * P + 4 * W + 4 * (Nat.clog 2 (Nat.log 2 n + 1) : ℝ) + 272 ≤
        2000 * L ^ 2 := by linarith
  have hinner2 : 12 * P ^ 2 + 12 * P * W + 58 * P + 2 * W + 25 ≤ 500 * L ^ 2 := by linarith
  have htrial :
      (Nat.sqrt (2 ^ (Nat.log 2 n + 1)) : ℝ) *
          (88 * P ^ 2 + 16 * P * W + 338 * P + 4 * W +
            4 * (Nat.clog 2 (Nat.log 2 n + 1) : ℝ) + 272) +
        (12 * P ^ 2 + 12 * P * W + 58 * P + 2 * W + 25) ≤
      4500 * Real.sqrt (n : ℝ) * L ^ 2 := by
    have hm := mul_le_mul hsq hinner1 (by positivity) (by positivity)
    have hL2_le : L ^ 2 ≤ Real.sqrt (n : ℝ) * L ^ 2 := by nlinarith
    linarith
  have hA : (noisyBinSearchQueries (3 * Nat.clog 2 (2 ^ (Nat.log 2 n + 1) + 1) + 4) : ℝ) ≤
      26 * L := by linarith
  have hprod := mul_le_mul hA (mul_le_mul_of_nonneg_left htrial (by norm_num : (0 : ℝ) ≤ 33))
    (by positivity) (by positivity)
  have hL3 : (26 * L) * (33 * (4500 * Real.sqrt (n : ℝ) * L ^ 2)) =
      3861000 * (Real.log 2)⁻¹ ^ 3 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 3) := by
    dsimp [L]; ring
  have hpos_rhs : 0 ≤ (Real.log 2)⁻¹ ^ 3 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 3) := by
    have := log_two_pos; positivity
  linarith

/-- **Abstract, Section 1 (`main.tex:137`), & Section 4 (`main.tex:551`) — Binary LCS**:
total elementary-gate circuit depth on binary strings (`w = 3` bits for `{0, 1, $, %}`) is
`O(√n log⁴ n)` (and even `O(√n log³ n)`). -/
theorem lcsTotalDepth_binary_isBigO_log4 :
    (fun n : ℕ ↦ (lcsTotalDepth n 3 : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 4) := by
  have h3 : (fun n : ℕ ↦ (lcsTotalDepth n 3 : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 3) := by
    refine Asymptotics.IsBigO.trans ?_ lcsTotalDepth_isBigO_log3
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 4] with n _
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    have hmono : lcsTotalDepth n 3 ≤ lcsTotalDepth n (Nat.clog 2 n + 3) := by
      simp only [lcsTotalDepth, lcsTrialDepthBound]
      have hclog : Nat.clog 2 3 ≤ Nat.clog 2 (Nat.clog 2 n + 3) :=
        Nat.clog_mono_right 2 (by omega)
      gcongr
    exact_mod_cast hmono
  exact isBigO_log_pow_step h3

/-- **Abstract (`main.tex:96`), Section 1 (`main.tex:137`), & Section 4 (`main.tex:551`) —
General-Alphabet LCS**: total elementary-gate circuit depth for general alphabets (`|Σ| ≤ n`,
`w = ⌈log₂ n⌉ + 3` bits per padded symbol) is `O(√n log⁵ n)`. -/
theorem lcsTotalDepth_general_isBigO_log5 :
    (fun n : ℕ ↦ (lcsTotalDepth n (Nat.clog 2 n + 3) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 5) :=
  isBigO_log_pow_step (isBigO_log_pow_step lcsTotalDepth_isBigO_log3)

/-- **Section 5 (`main.tex:574`)**: total oracle queries of the quantum LPS algorithm is
`O(√n log n)`. -/
theorem lpsTotalQueries_isBigO :
    (fun n : ℕ ↦ (lpsTotalQueries n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10000 * (Real.log 2)⁻¹, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have h1 := one_le_inv_log2_mul_log (by omega : 2 ≤ n)
  have ⟨_, _, _, hclog, _, _⟩ := nat_clog_add_le_const_log hn
  have hsq := (sqrt_pad_le hn).2
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 1 ≤ n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  simp only [lpsTotalQueries, lpsTrialQueries]
  set p := Nat.log 2 (n + 1) + 1
  have hce : Nat.clog 2 (2 ^ p / 2 + 1) ≤ Nat.clog 2 (2 ^ p + 1) :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.div_le_self _ 2) 1)
  have hco : Nat.clog 2 ((2 ^ p - 1) / 2 + 1) ≤ Nat.clog 2 (2 ^ p + 1) :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right ((Nat.div_le_self _ 2).trans (Nat.sub_le _ 1)) 1)
  have hce' : (Nat.clog 2 (2 ^ p / 2 + 1) : ℝ) ≤ (Nat.clog 2 (2 ^ p + 1) : ℝ) := by
    exact_mod_cast hce
  have hco' : (Nat.clog 2 ((2 ^ p - 1) / 2 + 1) : ℝ) ≤ (Nat.clog 2 (2 ^ p + 1) : ℝ) := by
    exact_mod_cast hco
  have hqe : (noisyBinSearchQueries (3 * Nat.clog 2 (2 ^ p / 2 + 1) + 7) : ℝ) ≤
      2 * (3 * (Nat.clog 2 (2 ^ p / 2 + 1) : ℝ) + 7) := by
    exact_mod_cast noisyBinSearchQueries_le (3 * Nat.clog 2 (2 ^ p / 2 + 1) + 7)
  have hqo : (noisyBinSearchQueries (3 * Nat.clog 2 ((2 ^ p - 1) / 2 + 1) + 7) : ℝ) ≤
      2 * (3 * (Nat.clog 2 ((2 ^ p - 1) / 2 + 1) : ℝ) + 7) := by
    exact_mod_cast noisyBinSearchQueries_le (3 * Nat.clog 2 ((2 ^ p - 1) / 2 + 1) + 7)
  push_cast
  set L := (Real.log 2)⁻¹ * Real.log (n : ℝ)
  have hA : (noisyBinSearchQueries (3 * Nat.clog 2 (2 ^ p / 2 + 1) + 7) : ℝ) +
      (noisyBinSearchQueries (3 * Nat.clog 2 ((2 ^ p - 1) / 2 + 1) + 7) : ℝ) ≤ 76 * L := by
    linarith
  have hB : 8 * ((Nat.sqrt (2 ^ p) : ℝ) + 1) ≤ 24 * Real.sqrt (n : ℝ) := by linarith
  have hprod := mul_le_mul hA hB (by positivity) (by linarith)
  have hL_eq : (76 * L) * (24 * Real.sqrt (n : ℝ)) =
      1824 * (Real.log 2)⁻¹ * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by dsimp [L]; ring
  have hpos_rhs : 0 ≤ (Real.log 2)⁻¹ * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
    have := log_two_pos; positivity
  linarith

/-- **Strong circuit-depth bound for LPS (binary & general alphabets `w ≤ ⌈log₂ n⌉ + 5`)**:
our concrete elementary-gate LPS implementation achieves total circuit depth `O(√n log³ n)`. -/
theorem lpsTotalDepth_isBigO_log3 :
    (fun n : ℕ ↦ (lpsTotalDepth n (Nat.clog 2 n + 5) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10000000 * (Real.log 2)⁻¹ ^ 3, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have h1 := one_le_inv_log2_mul_log (by omega : 2 ≤ n)
  have ⟨_, hp, _, hclog, _, hcw⟩ := nat_clog_add_le_const_log hn
  have hsq := (sqrt_pad_le hn).2
  set p := Nat.log 2 (n + 1) + 1
  have hcp : (Nat.clog 2 p : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := p)).le
  have hce : (Nat.clog 2 (2 ^ p / 2 + 1) : ℝ) ≤ (Nat.clog 2 (2 ^ p + 1) : ℝ) := by
    exact_mod_cast Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.div_le_self _ 2) 1)
  have hco : (Nat.clog 2 ((2 ^ p - 1) / 2 + 1) : ℝ) ≤ (Nat.clog 2 (2 ^ p + 1) : ℝ) := by
    exact_mod_cast Nat.clog_mono_right 2
      (Nat.add_le_add_right ((Nat.div_le_self _ 2).trans (Nat.sub_le _ 1)) 1)
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 1 ≤ n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  simp only [lpsTotalDepth, lpsTrialDepthBound]
  have hqe : (noisyBinSearchQueries (3 * Nat.clog 2 (2 ^ p / 2 + 1) + 7) : ℝ) ≤
      2 * (3 * (Nat.clog 2 (2 ^ p / 2 + 1) : ℝ) + 7) := by
    exact_mod_cast noisyBinSearchQueries_le (3 * Nat.clog 2 (2 ^ p / 2 + 1) + 7)
  have hqo : (noisyBinSearchQueries (3 * Nat.clog 2 ((2 ^ p - 1) / 2 + 1) + 7) : ℝ) ≤
      2 * (3 * (Nat.clog 2 ((2 ^ p - 1) / 2 + 1) : ℝ) + 7) := by
    exact_mod_cast noisyBinSearchQueries_le (3 * Nat.clog 2 ((2 ^ p - 1) / 2 + 1) + 7)
  push_cast at hp hcp ⊢
  set L := (Real.log 2)⁻¹ * Real.log (n : ℝ)
  set P : ℝ := (Nat.log 2 (n + 1) : ℝ) + 1
  set W : ℝ := (Nat.clog 2 (Nat.clog 2 n + 5) : ℝ)
  have hPp : (p : ℝ) = P := by dsimp [p, P]; push_cast; rfl
  rw [hPp] at hp hcp
  have hL_nn : 0 ≤ L := by linarith
  have hL2_ge : 1 ≤ L ^ 2 := by nlinarith
  have hP_nn : 0 ≤ P := by positivity
  have hW_nn : 0 ≤ W := by positivity
  have hP2 : P ^ 2 ≤ 9 * L ^ 2 := by nlinarith
  have hPW : P * W ≤ 12 * L ^ 2 := by nlinarith
  have hP_le : P ≤ 3 * L ^ 2 := by nlinarith
  have hW_le : W ≤ 4 * L ^ 2 := by nlinarith
  have hCP_le : (Nat.clog 2 p : ℝ) ≤ 3 * L ^ 2 := by linarith
  have hinner1 :
      8 * P ^ 2 + 8 * P * W + 42 * P + 2 * W + 2 * (Nat.clog 2 p : ℝ) + 38 ≤
        500 * L ^ 2 := by linarith
  have hinner2 :
      8 * P ^ 2 + 8 * P * W + 42 * P + 2 * W + 26 ≤ 500 * L ^ 2 := by linarith
  have htrial :
      (Nat.sqrt (2 ^ p) : ℝ) *
          (8 * P ^ 2 + 8 * P * W + 42 * P + 2 * W + 2 * (Nat.clog 2 p : ℝ) + 38) +
        (8 * P ^ 2 + 8 * P * W + 42 * P + 2 * W + 26) ≤
      1500 * Real.sqrt (n : ℝ) * L ^ 2 := by
    have hm := mul_le_mul hsq hinner1 (by positivity) (by positivity)
    have hL2_le : L ^ 2 ≤ Real.sqrt (n : ℝ) * L ^ 2 := by nlinarith
    linarith
  have hA : (noisyBinSearchQueries (3 * Nat.clog 2 (2 ^ p / 2 + 1) + 7) : ℝ) +
      (noisyBinSearchQueries (3 * Nat.clog 2 ((2 ^ p - 1) / 2 + 1) + 7) : ℝ) ≤ 76 * L := by
    linarith
  have hprod := mul_le_mul hA (mul_le_mul_of_nonneg_left htrial (by norm_num : (0 : ℝ) ≤ 8))
    (by positivity) (by positivity)
  have hL3 : (76 * L) * (8 * (1500 * Real.sqrt (n : ℝ) * L ^ 2)) =
      912000 * (Real.log 2)⁻¹ ^ 3 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 3) := by
    dsimp [L]; ring
  have hpos_rhs : 0 ≤ (Real.log 2)⁻¹ ^ 3 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 3) := by
    have := log_two_pos; positivity
  linarith

/-- **Section 1 (`main.tex:137`) & Section 5 (`main.tex:576`) — Binary LPS**:
total elementary-gate circuit depth on binary strings (`w = 5` bits for `{0, 1}` + 5 sentinels) is
`O(√n log³ n)`. -/
theorem lpsTotalDepth_binary_isBigO_log3 :
    (fun n : ℕ ↦ (lpsTotalDepth n 5 : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.trans ?_ lpsTotalDepth_isBigO_log3
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 4] with n _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  have hmono : lpsTotalDepth n 5 ≤ lpsTotalDepth n (Nat.clog 2 n + 5) := by
    simp only [lpsTotalDepth, lpsTrialDepthBound]
    have hclog : Nat.clog 2 5 ≤ Nat.clog 2 (Nat.clog 2 n + 5) :=
      Nat.clog_mono_right 2 (by omega)
    gcongr
  exact_mod_cast hmono

/-- **Abstract (`main.tex:96`), Section 1 (`main.tex:137`), & Section 5 (`main.tex:577`) —
General-Alphabet LPS**: total elementary-gate circuit depth for general alphabets (`|Σ| ≤ n`,
`w = ⌈log₂ n⌉ + 5` bits per padded symbol) is `O(√n log⁴ n)`. -/
theorem lpsTotalDepth_general_isBigO_log4 :
    (fun n : ℕ ↦ (lpsTotalDepth n (Nat.clog 2 n + 5) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 4) :=
  isBigO_log_pow_step lpsTotalDepth_isBigO_log3

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate concrete ground witness discharging all hypotheses of `quantumLCS_correct` on
two distinct non-empty binary strings `0110` and `1100` (`lcsLength = 3`, `p = 3`, `n = 8`). -/
theorem quantumLCS_nondegenerate_witness :
    let bit : Bool → Fin 1 → Bool := fun b _ ↦ b
    let x : List (Fin 1 → Bool) := [bit false, bit true, bit true, bit false]
    let y : List (Fin 1 → Bool) := [bit true, bit true, bit false, bit false]
    lcsLength x y = 3 ∧
      (2 : ℝ) / 3 ≤ quantumLCSOutputProb (p := 3) (by omega) x y 3 := by
  let bit : Bool → Fin 1 → Bool := fun b _ ↦ b
  let x : List (Fin 1 → Bool) := [bit false, bit true, bit true, bit false]
  let y : List (Fin 1 → Bool) := [bit true, bit true, bit false, bit false]
  have h3 : HasCommonSubstr x y 3 := by
    rw [hasCommonSubstr_iff_exists_indices]
    refine ⟨1, 0, by decide, by decide, fun t ht ↦ ?_⟩
    match t with | 0 => rfl | 1 => rfl | 2 => rfl
  have h4 : ¬ HasCommonSubstr x y 4 := by
    rw [hasCommonSubstr_iff_exists_indices]
    rintro ⟨i, j, hi, hj, hmatch⟩
    have hi0 : i = 0 := by simp [x] at hi; omega
    have hj0 : j = 0 := by simp [y] at hj; omega
    subst hi0 hj0
    have h0 := hmatch 0 (by omega)
    simp only [x, y, Nat.zero_add] at h0
    have hne : bit false ≠ bit true := fun h ↦ by
      have := congrFun h 0; simp [bit] at this
    exact hne (Option.some.inj h0)
  have hlcs : lcsLength x y = 3 := by
    apply le_antisymm
    · by_contra hgt
      have hge4 : 4 ≤ lcsLength x y := by omega
      exact h4 ((hasCommonSubstr_iff_le_lcsLength x y 4).mpr hge4)
    · exact (hasCommonSubstr_iff_le_lcsLength x y 3).mp h3
  have hprob := quantumLCS_correct (p := 3) (by omega) x y (by decide) (by decide)
  rw [hlcs] at hprob
  exact ⟨hlcs, hprob⟩

/-- Non-degenerate concrete ground witness discharging all hypotheses of `quantumLPS_correct` on
the binary string `0100` (`lpsLength = 3`, `p = 3`, `n = 8`). -/
theorem quantumLPS_nondegenerate_witness :
    let bit : Bool → Fin 1 → Bool := fun b _ ↦ b
    let x : List (Fin 1 → Bool) := [bit false, bit true, bit false, bit false]
    lpsLength x = 3 ∧
      (longestPalindrome x).length = 3 ∧
      (2 : ℝ) / 3 ≤ quantumLPSOutputProb (p := 3) (by omega) x 3 := by
  let bit : Bool → Fin 1 → Bool := fun b _ ↦ b
  let x : List (Fin 1 → Bool) := [bit false, bit true, bit false, bit false]
  have h3 : HasPalSubstr x 3 := by
    rw [hasPalSubstr_iff_exists_indices]
    refine ⟨0, by decide, fun t ht ↦ ?_⟩
    match t with | 0 => rfl | 1 => rfl | 2 => rfl
  have h4 : ¬ HasPalSubstr x 4 := by
    rw [hasPalSubstr_iff_exists_indices]
    rintro ⟨i, hi, hpal⟩
    have hi0 : i = 0 := by simp [x] at hi; omega
    subst hi0
    have h1 := hpal 1 (by omega)
    simp only [x, Nat.zero_add] at h1
    have hne : bit true ≠ bit false := fun h ↦ by
      have := congrFun h 0; simp [bit] at this
    exact hne (Option.some.inj h1)
  have hlps : lpsLength x = 3 := by
    apply le_antisymm
    · have hle : lpsLength x ≤ 4 := (hasPalSubstr_lpsLength x).le_length
      by_contra hgt
      have heq4 : lpsLength x = 4 := by omega
      exact h4 (heq4 ▸ hasPalSubstr_lpsLength x)
    · exact h3.le_lpsLength
  have ⟨hprob, hbridge⟩ := quantumLPS_correct (p := 3) (by omega) x (by decide)
  rw [hlps] at hprob hbridge
  exact ⟨hlps, hbridge.symm, hprob⟩

end

end Papers.arxiv_2309_01250
