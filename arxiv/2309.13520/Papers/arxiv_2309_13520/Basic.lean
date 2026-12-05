module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The prime-counting
   Copeland-Erd\H{o}s constant", arXiv:2309.13520v1, https://arxiv.org/abs/2309.13520v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.SubwordConcentration
public import Papers.arxiv_2309_13520.Interpolation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Prime-Counting Copeland–Erdős Constant: Definitions and Examples

This module formalizes the prime-counting sequence $a(n) = \pi(n)$, the base-$g$ and decimal
prime-counting Copeland–Erdős (PCCE) constants $0.a(1)a(2)\ldots$, their base-$g$ fractional digit
expansions, the first $30$ decimal digits of the PCCE constant, the floor-projection identity
connecting the PCCE constant to the smooth prime-counting interpolation function $f(x)$, the
prime-gap multiplicity of fibers of $\pi(n)$, $1$-indexed prime-gap formulations of Cramér's
conjecture and its conditional Riemann-hypothesis bound, and Szüsz–Volkmann's overlapping subword
example from Sections 1–3 of John M. Campbell, *The prime-counting Copeland–Erdős constant*
(`arXiv:2309.13520v1`).

## Main declarations

- `Papers.arxiv_2309_13520.pcceSeq`, `Papers.arxiv_2309_13520.pcceSeq_def`,
  `Papers.arxiv_2309_13520.pcceSeq_succ_le`, `Papers.arxiv_2309_13520.tendsto_pcceSeq`:
  the prime-counting sequence $a(n) = \pi(n)$, its unit-step growth bound, and its divergence to
  $+\infty$.
- `Papers.arxiv_2309_13520.pcceConstantBase`, `Papers.arxiv_2309_13520.pcceConstant`,
  `Papers.arxiv_2309_13520.pcceConstantBase_mem_Icc`,
  `Papers.arxiv_2309_13520.pcceConstantBase_mem_Ioo`,
  `Papers.arxiv_2309_13520.pcceConstant_mem_Icc`: the base-$g$ and base-$10$ PCCE constants
  $0.a(1)a(2)\ldots \in (0, 1)$.
- `Papers.arxiv_2309_13520.digits_pcceConstantBase`,
  `Papers.arxiv_2309_13520.digits_pcceConstant`,
  `Papers.arxiv_2309_13520.pcceConstant_first_thirty_digits`: identification of the base-$g$
  fractional digits of the PCCE constant with the concatenated digit stream and verification of its
  first $30$ decimal digits.
- `Papers.arxiv_2309_13520.pcceConstantBase_eq_concatSeq_floor_interp`,
  `Papers.arxiv_2309_13520.pcceConstantBase_eq_concatSeq_floor_defaultInterp`: representation of
  the base-$g$ PCCE constant as $\alpha_g(f)$ for the smooth prime-counting interpolation $f$.
- `Papers.arxiv_2309_13520.fiber_pcceSeq_eq_Ico`,
  `Papers.arxiv_2309_13520.ncard_fiber_pcceSeq_eq_gapSeq`,
  `Papers.arxiv_2309_13520.card_Ico_primeSeq_eq_gapSeq`: fiber identity
  $\{n \in \mathbb{N} \mid \pi(n) = m\} = [p_m, p_{m+1})$ and cardinality $g_m = p_{m+1} - p_m$
  for $m \ge 1$.
- `Papers.arxiv_2309_13520.cramersConjecture_iff_gapSeq`,
  `Papers.arxiv_2309_13520.cramerRHPrimeGapBound_iff_gapSeq`: $1$-indexed prime-gap
  characterizations of Cramér's conjecture and Cramér's conditional RH prime-gap bound.
- `Papers.arxiv_2309_13520.overlapCount_szuszVolkmann_example`: Szüsz–Volkmann's overlapping
  subword count of `131` inside `713131051310131` equal to `4`.

## Source correspondence

- `main.tex` (Abstract and Sections 1–3):
  - `eq:generalconcatenate`, `eq:numericalPCCE`: `pcceSeq`, `pcceConstantBase`, `pcceConstant`,
    `pcceConstantBase_mem_Icc`, `pcceConstantBase_mem_Ioo`, `pcceConstant_mem_Icc`,
    `digits_pcceConstantBase`.
  - `eq:notinOEIS`: `pcceConstant_first_thirty_digits`, `pcceConstant_first_thirty_digits_val`.
  - Section 2, Definition 1 & Example 1: `pcceConstantBase_eq_concatSeq_floor_interp`,
    `pcceConstantBase_eq_concatSeq_floor_defaultInterp`.
  - Abstract & Section 2 fiber multiplicity: `fiber_pcceSeq_eq_Ico`, `gapSeq_eq_primeSeq_sub`,
    `ncard_fiber_pcceSeq_eq_gapSeq`, `card_Ico_primeSeq_eq_gapSeq`.
  - Section 2, `eq:mainCramer` & `eq:needsRH`: `cramersConjecture_iff_gapSeq`,
    `cramerRHPrimeGapBound_iff_gapSeq`.
  - Section 3 (Szüsz–Volkmann overlapping-block convention): `overlapCount_szuszVolkmann_example`,
    `overlapCount_szuszVolkmann_digits_example`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology PaperLib

namespace Papers.arxiv_2309_13520

/-! ### 1. The Prime-Counting Sequence and PCCE Constants -/

/-- The integer sequence `a(n) = π(n)` given by the prime-counting function `Nat.primeCounting`,
whose base-`g` digit expansions are concatenated for `n ≥ 1` to form the prime-counting
Copeland–Erdős constant. -/
def pcceSeq : ℕ → ℕ :=
  Nat.primeCounting

/-- Definitional equality for `pcceSeq`. -/
lemma pcceSeq_def : pcceSeq = Nat.primeCounting :=
  rfl

/-- Pointwise evaluation `pcceSeq n = Nat.primeCounting n`. -/
@[simp]
theorem pcceSeq_apply (n : ℕ) : pcceSeq n = Nat.primeCounting n :=
  rfl

/-- `pcceSeq 0 = 0`. -/
theorem pcceSeq_zero : pcceSeq 0 = 0 :=
  Nat.primeCounting_zero

/-- `pcceSeq 1 = 0`. -/
theorem pcceSeq_one : pcceSeq 1 = 0 :=
  Nat.primeCounting_one

/-- `pcceSeq 2 = 1`. -/
theorem pcceSeq_two : pcceSeq 2 = 1 := by
  decide

/-- The prime-counting sequence `pcceSeq` is monotone nondecreasing. -/
theorem monotone_pcceSeq : Monotone pcceSeq :=
  Nat.monotone_primeCounting

/-- Consecutive values of `pcceSeq` increase by at most `1`. -/
theorem pcceSeq_succ_le (n : ℕ) : pcceSeq (n + 1) ≤ pcceSeq n + 1 := by
  rw [pcceSeq_apply, pcceSeq_apply, Nat.primeCounting_eq_primeCounting'_succ,
    Nat.primeCounting_eq_primeCounting'_succ]
  change Nat.count Nat.Prime (n + 1 + 1) ≤ Nat.count Nat.Prime (n + 1) + 1
  rw [Nat.count_succ]
  split_ifs <;> omega

/-- The prime-counting sequence `pcceSeq` diverges to `+∞`. -/
theorem tendsto_pcceSeq : Tendsto pcceSeq atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨Nat.nth Nat.Prime b, fun n hn ↦ ?_⟩
  have hmono := monotone_pcceSeq hn
  have hnth : (Nat.nth Nat.Prime b).primeCounting = b + 1 :=
    Nat.primeCounting_eq_of_mem_Ico (by omega) le_rfl (Nat.nth_prime_lt_nth_prime_succ b)
  rw [pcceSeq_apply, hnth] at hmono
  omega

/-- The base-`g` prime-counting Copeland–Erdős constant `0.a(1)a(2)...` obtained by concatenating
the base-`g` digit expansions of `a(n) = π(n)` for `n ≥ 1`. -/
noncomputable def pcceConstantBase (g : ℕ) [NeZero g] : ℝ :=
  Real.concatSeq g pcceSeq

/-- Definitional equality for `pcceConstantBase`. -/
lemma pcceConstantBase_def (g : ℕ) [NeZero g] :
    pcceConstantBase g = Real.concatSeq g pcceSeq :=
  rfl

/-- For every nonzero base `g`, `pcceConstantBase g` lies in `[0, 1]`. -/
theorem pcceConstantBase_mem_Icc (g : ℕ) [NeZero g] :
    pcceConstantBase g ∈ Set.Icc (0 : ℝ) 1 :=
  Real.concatSeq_mem_Icc g pcceSeq

/-- `0 ≤ pcceConstantBase g` for every nonzero base `g`. -/
theorem pcceConstantBase_nonneg (g : ℕ) [NeZero g] :
    0 ≤ pcceConstantBase g :=
  (pcceConstantBase_mem_Icc g).1

/-- `pcceConstantBase g ≤ 1` for every nonzero base `g`. -/
theorem pcceConstantBase_le_one (g : ℕ) [NeZero g] :
    pcceConstantBase g ≤ 1 :=
  (pcceConstantBase_mem_Icc g).2

/-- The decimal (base-`10`) prime-counting Copeland–Erdős (PCCE) constant
`0.012233444455666677888899999910101111...`. -/
noncomputable def pcceConstant : ℝ :=
  pcceConstantBase 10

/-- Definitional equality for `pcceConstant`. -/
lemma pcceConstant_def : pcceConstant = pcceConstantBase 10 :=
  rfl

/-- The decimal PCCE constant `pcceConstant` lies in `[0, 1]`. -/
theorem pcceConstant_mem_Icc : pcceConstant ∈ Set.Icc (0 : ℝ) 1 :=
  pcceConstantBase_mem_Icc 10

/-- `0 ≤ pcceConstant`. -/
theorem pcceConstant_nonneg : 0 ≤ pcceConstant :=
  pcceConstantBase_nonneg 10

/-- `pcceConstant ≤ 1`. -/
theorem pcceConstant_le_one : pcceConstant ≤ 1 :=
  pcceConstantBase_le_one 10

/-! ### 2. Base-g Digit Stream and the First Thirty Decimal Digits -/

/-- For every base `g ≥ 2`, the base-`g` fractional digit stream
`Real.digits (pcceConstantBase g) g` agrees identically with `Nat.concatSeqDigits g pcceSeq`. -/
theorem digits_pcceConstantBase {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    Real.digits (pcceConstantBase g) g = Nat.concatSeqDigits g pcceSeq := by
  rw [pcceConstantBase_def]
  refine Real.digits_concatSeq hg ?_
  exact Nat.frequently_exists_digit_lt_sub_one_of_tendsto_of_succ_le hg tendsto_pcceSeq
    (Eventually.of_forall pcceSeq_succ_le)

/-- The decimal fractional digit stream of `pcceConstant` agrees identically with
`Nat.concatSeqDigits 10 pcceSeq`. -/
theorem digits_pcceConstant :
    Real.digits pcceConstant 10 = Nat.concatSeqDigits 10 pcceSeq :=
  digits_pcceConstantBase (by norm_num)

private lemma concatSeqDigits_pcceSeq_zero {g : ℕ} [NeZero g] :
    (Nat.concatSeqDigits g pcceSeq 0).val = 0 := by
  have hlen : 0 < (Nat.baseDigits g (pcceSeq 1)).length :=
    Nat.one_le_length_baseDigits g (pcceSeq 1)
  have h0 : Nat.concatBlockStart g pcceSeq 1 + 0 = 0 := by simp
  conv_lhs => rw [← h0]
  rw [Nat.concatSeqDigits_concatBlockStart_add g pcceSeq le_rfl hlen]
  simp [Nat.baseDigits_def]

private lemma concatSeqDigits_pcceSeq_one {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    (Nat.concatSeqDigits g pcceSeq 1).val = 1 := by
  have h0 : Nat.concatBlockStart g pcceSeq 2 = 1 := by
    rw [Nat.concatBlockStart_succ g pcceSeq le_rfl, Nat.concatBlockStart_one, zero_add]
    simp
  have hlen : 0 < (Nat.baseDigits g (pcceSeq 2)).length :=
    Nat.one_le_length_baseDigits g (pcceSeq 2)
  have h1 : Nat.concatBlockStart g pcceSeq 2 + 0 = 1 := by omega
  conv_lhs => rw [← h1]
  rw [Nat.concatSeqDigits_concatBlockStart_add g pcceSeq (by omega) hlen]
  simp only [pcceSeq_two, Nat.baseDigits_def, Nat.digits_of_lt g 1 (by omega) (by omega),
    one_ne_zero, ↓reduceIte, List.reverse_singleton, List.map_singleton, List.getElem_singleton,
    Nat.mod_eq_of_lt (by omega : 1 < g)]

private lemma pcceConstantBase_two_step_expansion {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    pcceConstantBase g =
      ((g : ℝ) ^ 2)⁻¹ +
        ((g : ℝ) ^ 2)⁻¹ * Real.ofDigits (fun i ↦ Nat.concatSeqDigits g pcceSeq (i + 2)) := by
  rw [pcceConstantBase_def, Real.concatSeq_def,
    Real.ofDigits_eq_sum_add_ofDigits (Nat.concatSeqDigits g pcceSeq) 2,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Real.ofDigitsTerm, concatSeqDigits_pcceSeq_zero, concatSeqDigits_pcceSeq_one hg,
    Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add]

/-- For every base `g ≥ 2`, `pcceConstantBase g` is strictly positive. -/
theorem pcceConstantBase_pos {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    0 < pcceConstantBase g := by
  rw [pcceConstantBase_two_step_expansion hg]
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have hterm : 0 < ((g : ℝ) ^ 2)⁻¹ := by positivity
  have htail : 0 ≤ ((g : ℝ) ^ 2)⁻¹ *
      Real.ofDigits (fun i ↦ Nat.concatSeqDigits g pcceSeq (i + 2)) :=
    mul_nonneg (by positivity) (Real.ofDigits_nonneg _)
  linarith

/-- For every base `g ≥ 2`, `pcceConstantBase g` is strictly less than `1`. -/
theorem pcceConstantBase_lt_one {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    pcceConstantBase g < 1 := by
  rw [pcceConstantBase_two_step_expansion hg]
  have htail : ((g : ℝ) ^ 2)⁻¹ *
      Real.ofDigits (fun i ↦ Nat.concatSeqDigits g pcceSeq (i + 2)) ≤ ((g : ℝ) ^ 2)⁻¹ :=
    mul_le_of_le_one_right (by positivity) (Real.ofDigits_le_one _)
  have hg_ge : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hsq_gt : (2 : ℝ) < (g : ℝ) ^ 2 := by nlinarith
  have hinv_lt : ((g : ℝ) ^ 2)⁻¹ < (2 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (by positivity) (by positivity)).mpr hsq_gt
  linarith

/-- For every base `g ≥ 2`, `pcceConstantBase g` lies strictly in `(0, 1)`. -/
theorem pcceConstantBase_mem_Ioo {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    pcceConstantBase g ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨pcceConstantBase_pos hg, pcceConstantBase_lt_one hg⟩

/-- The decimal PCCE constant `pcceConstant` lies strictly in `(0, 1)`. -/
theorem pcceConstant_mem_Ioo : pcceConstant ∈ Set.Ioo (0 : ℝ) 1 :=
  pcceConstantBase_mem_Ioo (by norm_num)

/-- The prefix of length `Nat.concatBlockStart g a M` of `Nat.concatSeqDigits g a` equals the
flattened base-`g` digit expansions of `a 1, a 2, ..., a (M - 1)`. -/
theorem list_ofFn_concatSeqDigits_eq_flatMap {g : ℕ} [NeZero g] (a : ℕ → ℕ) (M : ℕ) :
    (List.ofFn fun i : Fin (Nat.concatBlockStart g a M) ↦ Nat.concatSeqDigits g a i.val) =
      ((List.range M).drop 1).flatMap (fun n ↦ Nat.baseDigits g (a n)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    by_cases hM0 : M = 0
    · subst hM0
      simp
    · have hM1 : 1 ≤ M := by omega
      have hdrop : (List.range (M + 1)).drop 1 = (List.range M).drop 1 ++ [M] := by
        rw [List.range_succ, List.drop_append_of_le_length (by simp; omega)]
      rw [hdrop, List.flatMap_append, List.flatMap_singleton, ← ih]
      apply List.ext_getElem
      · simp [Nat.concatBlockStart_succ g a hM1]
      · intro idx h1 h2
        rw [List.getElem_ofFn]
        by_cases hidx : idx < Nat.concatBlockStart g a M
        · rw [List.getElem_append_left (by simpa using hidx), List.getElem_ofFn]
        · push Not at hidx
          rw [List.getElem_append_right (by simpa using hidx)]
          simp only [List.length_ofFn]
          have hj : idx - Nat.concatBlockStart g a M < (Nat.baseDigits g (a M)).length := by
            simp only [List.length_ofFn, Nat.concatBlockStart_succ g a hM1] at h1
            omega
          have hadd : Nat.concatBlockStart g a M + (idx - Nat.concatBlockStart g a M) = idx :=
            Nat.add_sub_of_le hidx
          conv_lhs => rw [← hadd]
          exact Nat.concatSeqDigits_concatBlockStart_add g a hM1 hj

private lemma concatBlockStart_ten_pcceSeq_thirty :
    Nat.concatBlockStart 10 pcceSeq 30 = 30 := by
  decide

private lemma flatMap_baseDigits_ten_pcceSeq_thirty :
    ((List.range 30).drop 1).flatMap (fun n ↦ Nat.baseDigits 10 (pcceSeq n)) =
      ([0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6,
        7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 1, 0] : List (Fin 10)) := by
  decide

/-- Exact verification of the first `30` decimal digits
`(0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 1, 0)`
of `pcceConstant` (`0.012233444455666677888899999910101111...`). -/
theorem pcceConstant_first_thirty_digits :
    List.ofFn (fun i : Fin 30 ↦ Real.digits pcceConstant 10 i.val) =
      ([0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6,
        7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 1, 0] : List (Fin 10)) := by
  have hprefix := list_ofFn_concatSeqDigits_eq_flatMap (g := 10) pcceSeq 30
  have hlen : Nat.concatBlockStart 10 pcceSeq 30 = 30 := concatBlockStart_ten_pcceSeq_thirty
  have hcast :
      (List.ofFn fun i : Fin 30 ↦ Nat.concatSeqDigits 10 pcceSeq i.val) =
        (List.ofFn fun i : Fin (Nat.concatBlockStart 10 pcceSeq 30) ↦
          Nat.concatSeqDigits 10 pcceSeq i.val) := by
    cases hlen
    rfl
  simp only [digits_pcceConstant]
  rw [hcast, hprefix, flatMap_baseDigits_ten_pcceSeq_thirty]

/-- Natural-number valuation of the first `30` decimal digits of `pcceConstant`. -/
theorem pcceConstant_first_thirty_digits_val :
    List.ofFn (fun i : Fin 30 ↦ (Real.digits pcceConstant 10 i.val).val) =
      [0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6,
       7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 1, 0] := by
  have h := congrArg (List.map Fin.val) pcceConstant_first_thirty_digits
  simpa [List.map_ofFn] using h

/-! ### 3. Smooth Interpolation Projection Representation -/

/-- For every nonzero base `g` and every admissible parameter choice `(eps, delta)` for the smooth
prime-counting interpolation `primeCountingInterp eps delta`, `pcceConstantBase g` coincides with
the concatenated expansion `Real.concatSeq g (fun n ↦ Nat.floor (primeCountingInterp eps delta n))`
(representing `α_g(f)`). -/
theorem pcceConstantBase_eq_concatSeq_floor_interp (g : ℕ) [NeZero g]
    {eps delta : ℕ → ℝ}
    (heps : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
      0 < eps m ∧ eps m < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))))
    (hdelta : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) →
      0 < delta m ∧ delta m < 1) :
    pcceConstantBase g =
      Real.concatSeq g (fun n ↦ Nat.floor (primeCountingInterp eps delta n)) := by
  rw [pcceConstantBase_def]
  congr 1
  ext n
  rw [floor_primeCountingInterp_eq_primeCounting heps hdelta (Nat.cast_nonneg n),
    Nat.floor_natCast, pcceSeq_apply]

/-- Specialization of `pcceConstantBase_eq_concatSeq_floor_interp` to the canonical parameter
sequences `defaultEps` and `defaultDelta`. -/
theorem pcceConstantBase_eq_concatSeq_floor_defaultInterp (g : ℕ) [NeZero g] :
    pcceConstantBase g =
      Real.concatSeq g (fun n ↦ Nat.floor (primeCountingInterp defaultEps defaultDelta n)) :=
  pcceConstantBase_eq_concatSeq_floor_interp g
    (fun m _ hgt ↦ ⟨(defaultEps_spec m).1, (defaultEps_spec m).2 hgt⟩)
    (fun m _ _ ↦ defaultDelta_spec m)

/-- Representation of the decimal PCCE constant `pcceConstant` via the smooth interpolation
function `primeCountingInterp eps delta`. -/
theorem pcceConstant_eq_concatSeq_floor_interp {eps delta : ℕ → ℝ}
    (heps : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
      0 < eps m ∧ eps m < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))))
    (hdelta : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) →
      0 < delta m ∧ delta m < 1) :
    pcceConstant =
      Real.concatSeq 10 (fun n ↦ Nat.floor (primeCountingInterp eps delta n)) :=
  pcceConstantBase_eq_concatSeq_floor_interp 10 heps hdelta

/-! ### 4. Prime-Gap Multiplicity of Fibers and 1-Indexed Cramér Bounds -/

/-- For every `m ≥ 1`, the fiber `{n : ℕ | pcceSeq n = m}` of the prime-counting sequence equals
the half-open prime interval `Set.Ico (primeSeq m) (primeSeq (m + 1))`. -/
theorem fiber_pcceSeq_eq_Ico {m : ℕ} (hm : 1 ≤ m) :
    {n : ℕ | pcceSeq n = m} = Set.Ico (primeSeq m) (primeSeq (m + 1)) := by
  ext n
  simp only [Set.mem_ofPred_eq, pcceSeq_apply, Set.mem_Ico, primeSeq_def, Nat.add_sub_cancel]
  exact Nat.primeCounting_eq_iff_mem_Ico hm

/-- For every `m ≥ 1`, the `1`-indexed prime gap `gapSeq m` equals
`primeSeq (m + 1) - primeSeq m`. -/
theorem gapSeq_eq_primeSeq_sub {m : ℕ} (hm : 1 ≤ m) :
    gapSeq m = primeSeq (m + 1) - primeSeq m := by
  rw [gapSeq_def, primeSeq_def, primeSeq_def, Nat.add_sub_cancel]
  exact (Nat.card_Ico_nth_prime m hm).symm

/-- For every `m ≥ 1`, the number of natural numbers `n` with `π(n) = m` equals the `m`-th prime
gap `gapSeq m = p_{m+1} - p_m`. -/
theorem ncard_fiber_pcceSeq_eq_gapSeq {m : ℕ} (hm : 1 ≤ m) :
    ({n : ℕ | pcceSeq n = m}).ncard = gapSeq m := by
  rw [fiber_pcceSeq_eq_Ico hm, ← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico,
    gapSeq_eq_primeSeq_sub hm]

/-- Finset cardinality form of the prime-gap fiber multiplicity identity for `m ≥ 1`. -/
theorem card_Ico_primeSeq_eq_gapSeq {m : ℕ} (hm : 1 ≤ m) :
    (Finset.Ico (primeSeq m) (primeSeq (m + 1))).card = gapSeq m := by
  rw [Nat.card_Ico, gapSeq_eq_primeSeq_sub hm]

/-- Characterization of Cramér's conjecture (`Nat.CramersConjecture`) in `1`-indexed prime-gap
notation `g_m ≤ C (log p_m)^2` for `m ≥ 2`. -/
theorem cramersConjecture_iff_gapSeq :
    Nat.CramersConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m →
        (gapSeq m : ℝ) ≤ C * (Real.log (primeSeq m : ℝ)) ^ 2 := by
  rw [Nat.cramersConjecture_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hC, hbound⟩
    rw [Nat.hasPrimeGapLogSqBound_iff] at hbound
    refine ⟨C, hC, fun m hm ↦ ?_⟩
    simpa [gapSeq_def, primeSeq_def] using hbound (m - 1) (by omega)
  · rintro ⟨C, hC, hbound⟩
    refine ⟨C, hC, ?_⟩
    rw [Nat.hasPrimeGapLogSqBound_iff]
    intro n hn
    have h := hbound (n + 1) (by omega)
    simpa [gapSeq_def, primeSeq_def] using h

/-- Characterization of Cramér's conditional Riemann-hypothesis prime-gap bound
(`Nat.CramerRHPrimeGapBound`) in `1`-indexed prime-gap notation
`g_m ≤ C sqrt(p_m) log p_m` for `m ≥ 2`. -/
theorem cramerRHPrimeGapBound_iff_gapSeq :
    Nat.CramerRHPrimeGapBound ↔
      ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m →
        (gapSeq m : ℝ) ≤ C * Real.sqrt (primeSeq m : ℝ) * Real.log (primeSeq m : ℝ) := by
  rw [Nat.cramerRHPrimeGapBound_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hC, hbound⟩
    rw [Nat.hasRHPrimeGapBound_iff] at hbound
    refine ⟨C, hC, fun m hm ↦ ?_⟩
    simpa [gapSeq_def, primeSeq_def] using hbound (m - 1) (by omega)
  · rintro ⟨C, hC, hbound⟩
    refine ⟨C, hC, ?_⟩
    rw [Nat.hasRHPrimeGapBound_iff]
    intro n hn
    have h := hbound (n + 1) (by omega)
    simpa [gapSeq_def, primeSeq_def] using h

/-! ### 5. Overlapping Subword Counting Example -/

/-- Szüsz–Volkmann's overlapping-subword example: the pattern `[1, 3, 1]` occurs `4` times (with
overlaps allowed) inside `[7, 1, 3, 1, 3, 1, 0, 5, 1, 3, 1, 0, 1, 3, 1]`. -/
theorem overlapCount_szuszVolkmann_example :
    List.overlapCount [1, 3, 1] [7, 1, 3, 1, 3, 1, 0, 5, 1, 3, 1, 0, 1, 3, 1] = 4 := by
  decide

/-- Base-`10` digit-list form of Szüsz–Volkmann's overlapping-subword example. -/
theorem overlapCount_szuszVolkmann_digits_example :
    List.overlapCount ([1, 3, 1] : List (Fin 10))
      [7, 1, 3, 1, 3, 1, 0, 5, 1, 3, 1, 0, 1, 3, 1] = 4 := by
  decide

end Papers.arxiv_2309_13520
