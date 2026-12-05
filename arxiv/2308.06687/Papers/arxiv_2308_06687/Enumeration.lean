module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shibsankar Das, Adrish Banerjee, and Zilong Liu, "Root Cross Z-Complementary Pairs with Large ZCZ
Width", arXiv:2308.06687 (v1), https://arxiv.org/abs/2308.06687v1, published in 2022 IEEE
International Symposium on Information Theory (ISIT), Espoo, Finland, 2022, pp. 522-527,
https://doi.org/10.1109/ISIT50566.2022.9834651. Original paper copyright (c) 2022-2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2308_06687.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Enumeration, Partition Sensitivity, and Distinctness of RCZCPs (`arXiv:2308.06687v1`)

This module formalizes Section IV ("Enumeration for the Constructed RCZCPs of Sequence Lengths
$2^{n-1}+2^{\nu+1}$ from Algorithm 1", including Eqs. (14)–(16), Remark 3, and Table I) and
Remark 2 of Shibsankar Das, Adrish Banerjee, and Zilong Liu, *"Root Cross $Z$-Complementary Pairs
with Large ZCZ Width"* (`arXiv:2308.06687v1`), under standard Lean axioms, together with
truncated-sequence distinctness, coefficient-periodicity, and binary family-collapse analyses.

## Main declarations

* `Papers.arxiv_2308_06687.enumFormulaAlg1`, `Papers.arxiv_2308_06687.enumFormulaHuang`,
  `Papers.arxiv_2308_06687.enumFormulaAdhikary`,
  `Papers.arxiv_2308_06687.stirlingSecond_two_eq`,
  `Papers.arxiv_2308_06687.enumFormulaHuang_le_enumFormulaAlg1`,
  `Papers.arxiv_2308_06687.enumFormulaAlg1_remark3`,
  `Papers.arxiv_2308_06687.enumFormulaAdhikary_remark3`,
  `Papers.arxiv_2308_06687.enumFormulaHuang_remark3`,
  `Papers.arxiv_2308_06687.table1_n4_nu0`–`table1_n5_nu2`: Section IV enumeration formulas,
  closed-form $S(n; 2) = 2^{n-1} - 1$, Remark 3 evaluations, and Table I parameters.
* `Papers.arxiv_2308_06687.rczcpF_ne_rczcpG`,
  `Papers.arxiv_2308_06687.rczcpF_ne_of_bipartition_ne`,
  `Papers.arxiv_2308_06687.rczcpF_eq_of_k1_eq_k2`,
  `Papers.arxiv_2308_06687.rczcpG_eq_of_k1_eq_k2`,
  `Papers.arxiv_2308_06687.rczcpModulus_div_cast_ne`,
  `Papers.arxiv_2308_06687.rczcpF_eq_of_mod_two_eq`,
  `Papers.arxiv_2308_06687.rczcpG_eq_of_mod_two_eq`,
  `Papers.arxiv_2308_06687.rczcpF_add_two_c0`, `Papers.arxiv_2308_06687.rczcpF_add_two_c`,
  `Papers.arxiv_2308_06687.gbfTruncSeq_rczcpF_add_two_c0`,
  `Papers.arxiv_2308_06687.gbfTruncSeq_rczcpF_add_two_c`,
  `Papers.arxiv_2308_06687.gbfTruncSeq_rczcpF_ne_rczcpG`,
  `Papers.arxiv_2308_06687.gbfTruncSeq_rczcpF_ne_of_bipartition_ne`,
  `Papers.arxiv_2308_06687.gbfTruncSeq_rczcpF_ne_of_bipartition_ne_modulus`,
  `Papers.arxiv_2308_06687.gbfTruncSeq_rczcpF_eq_of_k1_eq_k2`,
  `Papers.arxiv_2308_06687.gbfTruncSeq_rczcpG_eq_of_k1_eq_k2`: GBF-level and
  truncated-sequence-level distinctness, Remark 2 boundary analysis, and mod-2 periodicity.
* `Papers.arxiv_2308_06687.bipartitionEquivFinset`,
  `Papers.arxiv_2308_06687.card_bipartition`,
  `Papers.arxiv_2308_06687.card_proper_bipartition`,
  `Papers.arxiv_2308_06687.prefixPermEquiv`,
  `Papers.arxiv_2308_06687.card_prefixPerm`: exact combinatorial counts of ordered
  bipartitions ($2^n$), proper bipartitions ($2 \cdot S(n; 2)$), and prefix-preserving
  permutations ($\nu! (n - \nu - 2)!$).
* `Papers.arxiv_2308_06687.rczcp_two_mem_huang_family`,
  `Papers.arxiv_2308_06687.card_alg1_binary_n5_le`,
  `Papers.arxiv_2308_06687.card_alg1_binary_n5_lt_enumFormulaAlg1`,
  `Papers.arxiv_2308_06687.card_alg1_binary_lt_enumFormulaAlg1`,
  `Papers.arxiv_2308_06687.card_alg1_proper_lt_enumFormulaAlg1`: $q = 2$ collapse into
  Huang's binary family and general refutations of Eq. (14) and Remark 3 for all $n \ge 4$.

## Source correspondence

* Section III-A, Remark 2 (lines 288–290) -> `rczcpF_ne_of_bipartition_ne`,
  `rczcpModulus_div_cast_ne`, `gbfTruncSeq_rczcpF_ne_of_bipartition_ne`,
  `gbfTruncSeq_rczcpF_ne_of_bipartition_ne_modulus`, `rczcpF_eq_of_k1_eq_k2`,
  `rczcpG_eq_of_k1_eq_k2`, `gbfTruncSeq_rczcpF_eq_of_k1_eq_k2`, `gbfTruncSeq_rczcpG_eq_of_k1_eq_k2`
* Section IV (`\label{Enume:propo:th1}`, lines 302–369,
  Eqs. `\label{total:const:seq:pro:alg:2}`–`\label{total:const:seq:Avik}`, Remark 3, Table I
  `\label{table:enumerate:previous:RCZCPs}`) -> `enumFormulaAlg1`, `enumFormulaAlg1_factor_eq`,
  `enumFormulaHuang`, `enumFormulaHuang_factor_eq`, `pos_stirlingSecond_two`,
  `stirlingSecond_two_eq`, `enumFormulaHuang_le_enumFormulaAlg1`, `enumFormulaAdhikary`,
  `enumFormulaAdhikary_factor_eq`, `stirlingSecond_four_two`, `stirlingSecond_five_two`,
  `enumFormulaAlg1_remark3`, `enumFormulaAdhikary_remark3`, `enumFormulaHuang_remark3`,
  `table1_n4_nu0`, `table1_n4_nu1`, `table1_n5_nu0`, `table1_n5_nu1`, `table1_n5_nu2`,
  `rczcpF_ne_rczcpG`, `gbfTruncSeq_rczcpF_ne_rczcpG`, `rczcpF_eq_of_mod_two_eq`,
  `rczcpG_eq_of_mod_two_eq`, `rczcpF_add_two_c0`, `rczcpF_add_two_c`,
  `gbfTruncSeq_rczcpF_add_two_c0`, `gbfTruncSeq_rczcpF_add_two_c`,
  `bipartitionEquivFinset`, `card_bipartition`, `card_proper_bipartition`,
  `prefixPermEquiv`, `card_prefixPerm`, `rczcp_two_mem_huang_family`,
  `card_alg1_binary_n5_le`, `card_alg1_binary_n5_lt_enumFormulaAlg1`,
  `card_alg1_binary_lt_enumFormulaAlg1`, `card_alg1_proper_lt_enumFormulaAlg1`
-/

public section

namespace Papers.arxiv_2308_06687

open PaperLib.InformationTheory

/-! ## Section 1: Section IV Enumeration Formulas, Remark 3, and Table I -/

/-- Section IV, Eq. (14) (`\label{total:const:seq:pro:alg:2}`, lines 307–310): the paper's
enumeration formula
$$N(n, q, P, \nu) = S(n; 2) \cdot (n - \nu - 2)! \cdot q^n$$
for the number of sequences parameterized by Algorithm 1. -/
def enumFormulaAlg1 (n q ν : ℕ) : ℕ :=
  Nat.stirlingSecond n 2 * (n - ν - 2).factorial * q ^ n

/-- Definitional expansion of `enumFormulaAlg1`. -/
@[simp, grind =]
theorem enumFormulaAlg1_def (n q ν : ℕ) :
    enumFormulaAlg1 n q ν = Nat.stirlingSecond n 2 * (n - ν - 2).factorial * q ^ n := by rfl

/-- Equivalence of the two lines of Eq. (14) (`\label{total:const:seq:pro:alg:2}`, lines 308–309)
whenever $n - \nu - 2 \ge 2$ (so $2 \mid (n - \nu - 2)!$). -/
theorem enumFormulaAlg1_factor_eq {n q ν : ℕ} (h : ν + 4 ≤ n) :
    Nat.stirlingSecond n 2 * ((n - ν - 2).factorial / 2) * q ^ n * 2 =
      enumFormulaAlg1 n q ν := by
  rw [enumFormulaAlg1_def]
  have hdvd : 2 ∣ (n - ν - 2).factorial := Nat.dvd_factorial (by decide) (by omega)
  have hdiv : ((n - ν - 2).factorial / 2) * 2 = (n - ν - 2).factorial := Nat.div_mul_cancel hdvd
  calc Nat.stirlingSecond n 2 * ((n - ν - 2).factorial / 2) * q ^ n * 2
    _ = Nat.stirlingSecond n 2 * (((n - ν - 2).factorial / 2) * 2) * q ^ n := by ring
    _ = Nat.stirlingSecond n 2 * (n - ν - 2).factorial * q ^ n := by rw [hdiv]

/-- Section IV, Eq. (15) (`\label{total:const:seq:Hunag}`, lines 314–317): enumeration formula
$$N(n, 2, \nu) = (n - \nu - 2)! \cdot 2^n$$
for the number of binary sequences constructed by Lemma 1 (Huang et al. 2021). -/
def enumFormulaHuang (n ν : ℕ) : ℕ :=
  (n - ν - 2).factorial * 2 ^ n

/-- Definitional expansion of `enumFormulaHuang`. -/
@[simp, grind =]
theorem enumFormulaHuang_def (n ν : ℕ) :
    enumFormulaHuang n ν = (n - ν - 2).factorial * 2 ^ n := by rfl

/-- Equivalence of the two expressions in Eq. (15) (`\label{total:const:seq:Hunag}`, lines 315–316)
whenever $n - \nu - 2 \ge 2$. -/
theorem enumFormulaHuang_factor_eq {n ν : ℕ} (h : ν + 4 ≤ n) :
    ((n - ν - 2).factorial / 2) * 2 ^ n * 2 = enumFormulaHuang n ν := by
  rw [enumFormulaHuang_def]
  have hdvd : 2 ∣ (n - ν - 2).factorial := Nat.dvd_factorial (by decide) (by omega)
  have hdiv : ((n - ν - 2).factorial / 2) * 2 = (n - ν - 2).factorial := Nat.div_mul_cancel hdvd
  calc ((n - ν - 2).factorial / 2) * 2 ^ n * 2
    _ = (((n - ν - 2).factorial / 2) * 2) * 2 ^ n := by ring
    _ = (n - ν - 2).factorial * 2 ^ n := by rw [hdiv]

/-- For every $n \ge 2$, the Stirling number of the second kind satisfies $S(n; 2) \ge 1$
(Section IV, line 319). -/
theorem pos_stirlingSecond_two {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ Nat.stirlingSecond n 2 := by
  rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : 2 + (k + 1) = (2 + k) + 1 := by omega
    have hrec : Nat.stirlingSecond ((2 + k) + 1) 2 =
        2 * Nat.stirlingSecond (2 + k) 2 + Nat.stirlingSecond (2 + k) 1 :=
      Nat.stirlingSecond_succ_succ (2 + k) 1
    rw [hstep, hrec]
    omega

/-- Closed-form formula for the two-block Stirling numbers of the second kind: for every $n \ge 1$,
$S(n; 2) = 2^{n-1} - 1$. -/
theorem stirlingSecond_two_eq {n : ℕ} (hn : 1 ≤ n) :
    Nat.stirlingSecond n 2 = 2 ^ (n - 1) - 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hrec : Nat.stirlingSecond ((k + 1) + 1) 2 =
        2 * Nat.stirlingSecond (k + 1) 2 + Nat.stirlingSecond (k + 1) 1 :=
      Nat.stirlingSecond_succ_succ (k + 1) 1
    have h1 : Nat.stirlingSecond (k + 1) 1 = 1 := Nat.stirlingSecond_one_right k
    have hih : Nat.stirlingSecond (k + 1) 2 = 2 ^ k - 1 := ih (by omega)
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    rw [hrec, h1, hih]
    simp only [Nat.add_one_sub_one]
    rw [hpow_succ]
    omega

/-- Section IV, line 319: for $n \ge 2$ and $q \ge 2$,
$N(n, q, P, \nu) \ge N(n, 2, \nu)$ since $S(n; 2) \ge 1$. -/
theorem enumFormulaHuang_le_enumFormulaAlg1 {n q ν : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) :
    enumFormulaHuang n ν ≤ enumFormulaAlg1 n q ν := by
  rw [enumFormulaHuang_def, enumFormulaAlg1_def]
  have hS : 1 ≤ Nat.stirlingSecond n 2 := pos_stirlingSecond_two hn
  have hqpow : 2 ^ n ≤ q ^ n := Nat.pow_le_pow_left hq n
  calc (n - ν - 2).factorial * 2 ^ n
    _ = 1 * (n - ν - 2).factorial * 2 ^ n := by ring
    _ ≤ Nat.stirlingSecond n 2 * (n - ν - 2).factorial * q ^ n :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hS) hqpow

/-- Section IV, Eq. (16) (`\label{total:const:seq:Avik}`, lines 321–323): enumeration formula
$$N(n, q) = (n - 2)! \cdot q^{2(n - 2)}$$
for the number of sequences arising from Adhikary et al. (2020), Theorem 1. -/
def enumFormulaAdhikary (n q : ℕ) : ℕ :=
  (n - 2).factorial * q ^ (2 * (n - 2))

/-- Definitional expansion of `enumFormulaAdhikary`. -/
@[simp, grind =]
theorem enumFormulaAdhikary_def (n q : ℕ) :
    enumFormulaAdhikary n q = (n - 2).factorial * q ^ (2 * (n - 2)) := by rfl

/-- Equivalence of the two expressions in Eq. (16) (`\label{total:const:seq:Avik}`, line 322)
for $n \ge 4$. -/
theorem enumFormulaAdhikary_factor_eq {n q : ℕ} (hn : 4 ≤ n) :
    ((n - 2).factorial / 2) * q ^ (2 * (n - 2)) * 2 = enumFormulaAdhikary n q := by
  rw [enumFormulaAdhikary_def]
  have hdvd : 2 ∣ (n - 2).factorial := Nat.dvd_factorial (by decide) (by omega)
  have hdiv : ((n - 2).factorial / 2) * 2 = (n - 2).factorial := Nat.div_mul_cancel hdvd
  calc ((n - 2).factorial / 2) * q ^ (2 * (n - 2)) * 2
    _ = (((n - 2).factorial / 2) * 2) * q ^ (2 * (n - 2)) := by ring
    _ = (n - 2).factorial * q ^ (2 * (n - 2)) := by rw [hdiv]

/-- Footnote 1 (line 305) and Table I (line 342): $S(4; 2) = 7$. -/
theorem stirlingSecond_four_two : Nat.stirlingSecond 4 2 = 7 := by decide

/-- Remark 3 (line 325) and Table I (line 358): $S(5; 2) = 15$. -/
theorem stirlingSecond_five_two : Nat.stirlingSecond 5 2 = 15 := by decide

/-- Remark 3 (line 325): for $n = 5, \nu = 0, q = 2$, Eq. (14) evaluates to
$N(5, 2, P, 0) = 15 \cdot 3! \cdot 2^5 = 2880$. -/
theorem enumFormulaAlg1_remark3 : enumFormulaAlg1 5 2 0 = 2880 := by decide

/-- Remark 3 (line 325): for $n = 5, q = 2$, Eq. (16) (Adhikary et al. 2020, Theorem 1) evaluates
to $N(5, 2) = 3! \cdot 2^6 = 384$. -/
theorem enumFormulaAdhikary_remark3 : enumFormulaAdhikary 5 2 = 384 := by decide

/-- Remark 3 (line 325): for $n = 5, \nu = 0$, Eq. (15) (Huang et al. 2021) evaluates to
$N(5, 2, 0) = 3! \cdot 2^5 = 192$. -/
theorem enumFormulaHuang_remark3 : enumFormulaHuang 5 0 = 192 := by decide

/-- Table I (`\label{table:enumerate:previous:RCZCPs}`, lines 338, 342, 346): for $n = 4, \nu = 0$,
the sequence length is $N = 10$ and the maximum ZCZ width $Z = 2$ achieves
$\mathrm{CZC}_{\mathrm{ratio}} = 2/5$. -/
theorem table1_n4_nu0 :
    rczcpSeqLen 4 0 = 10 ∧ czcRatio (rczcpSeqLen 4 0) (2 ^ (4 - 3) + 2 ^ 0 - 1) = 2 / 5 := by
  rw [rczcpSeqLen_def, czcRatio_eq]
  norm_num

/-- Table I (`\label{table:enumerate:previous:RCZCPs}`, lines 340, 344, 348): for $n = 4, \nu = 1$,
the sequence length is $N = 12$ and the maximum ZCZ width $Z = 3$ achieves exact ratio
$\mathrm{CZC}_{\mathrm{ratio}} = 1/2 < 2/3$. -/
theorem table1_n4_nu1 :
    rczcpSeqLen 4 1 = 12 ∧ czcRatio (rczcpSeqLen 4 1) (2 ^ (4 - 3) + 2 ^ 1 - 1) = 1 / 2 ∧
      czcRatio (rczcpSeqLen 4 1) (2 ^ (4 - 3) + 2 ^ 1 - 1) < 2 / 3 := by
  rw [rczcpSeqLen_def, czcRatio_eq]
  norm_num

/-- Table I (`\label{table:enumerate:previous:RCZCPs}`, lines 350, 356, 362): for $n = 5, \nu = 0$,
the sequence length is $N = 18$ and the maximum ZCZ width $Z = 4$ achieves
$\mathrm{CZC}_{\mathrm{ratio}} = 4/9$. -/
theorem table1_n5_nu0 :
    rczcpSeqLen 5 0 = 18 ∧ czcRatio (rczcpSeqLen 5 0) (2 ^ (5 - 3) + 2 ^ 0 - 1) = 4 / 9 := by
  rw [rczcpSeqLen_def, czcRatio_eq]
  norm_num

/-- Table I (`\label{table:enumerate:previous:RCZCPs}`, lines 352, 358, 364): for $n = 5, \nu = 1$,
the sequence length is $N = 20$ and the maximum ZCZ width $Z = 5$ achieves
$\mathrm{CZC}_{\mathrm{ratio}} = 1/2$. -/
theorem table1_n5_nu1 :
    rczcpSeqLen 5 1 = 20 ∧ czcRatio (rczcpSeqLen 5 1) (2 ^ (5 - 3) + 2 ^ 1 - 1) = 1 / 2 := by
  rw [rczcpSeqLen_def, czcRatio_eq]
  norm_num

/-- Table I (`\label{table:enumerate:previous:RCZCPs}`, lines 354, 360, 366): for $n = 5, \nu = 2$,
the sequence length is $N = 24$ and the maximum ZCZ width $Z = 7$ achieves exact ratio
$\mathrm{CZC}_{\mathrm{ratio}} = 7/12 < 2/3$. -/
theorem table1_n5_nu2 :
    rczcpSeqLen 5 2 = 24 ∧ czcRatio (rczcpSeqLen 5 2) (2 ^ (5 - 3) + 2 ^ 2 - 1) = 7 / 12 ∧
      czcRatio (rczcpSeqLen 5 2) (2 ^ (5 - 3) + 2 ^ 2 - 1) < 2 / 3 := by
  rw [rczcpSeqLen_def, czcRatio_eq]
  norm_num

/-! ## Section 2: Remark 2, Truncated-Sequence Distinctness, and Periodicity Analysis -/

/-- For an even integer $q \ge 2$, the residue class $(q / 2 : \mathbb{Z}_q)$ is non-zero. -/
theorem half_natCast_ne_zero {q : ℕ} (hq : 2 ≤ q) (heven : Even q) :
    ((q / 2 : ℕ) : ZMod q) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have hpos : 0 < q / 2 := Nat.div_pos hq (by decide)
  have hle : q ≤ q / 2 := Nat.le_of_dvd hpos h
  rcases heven with ⟨k, rfl⟩
  omega

/-- Section IV (line 305): for any $n \ge 4$ and even $q \ge 2$, the two constructed GBFs $f_P$ and
$g_P$ are distinct ($f_P \ne g_P$), because they differ by $q / 2 \not\equiv 0 \pmod q$ at every
point $x \in \mathbb{Z}_2^n$ with $x_n = 1$. -/
theorem rczcpF_ne_rczcpG {n q : ℕ} (hn : 4 ≤ n) (hq : 2 ≤ q) (heven : Even q)
    (k₁ k₂ : ℕ) (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) :
    rczcpF hn k₁ k₂ P π c c₀ ≠ rczcpG hn k₁ k₂ P π c c₀ := by
  intro h
  let x : Fin n → ZMod 2 := fun _ ↦ 1
  have hx := congr_fun h x
  have hrel := rczcpG_eq_rczcpF_add hn k₁ k₂ P π c c₀ x
  have hval : (x ⟨n - 1, by omega⟩).val = 1 := rfl
  rw [← hx, hval, Nat.cast_one, mul_one] at hrel
  have hzero : ((q / 2 : ℕ) : ZMod q) = 0 := by
    calc ((q / 2 : ℕ) : ZMod q)
      _ = (rczcpF hn k₁ k₂ P π c c₀ x + ((q / 2 : ℕ) : ZMod q)) -
            rczcpF hn k₁ k₂ P π c c₀ x := by ring
      _ = rczcpF hn k₁ k₂ P π c c₀ x - rczcpF hn k₁ k₂ P π c c₀ x := by rw [← hrel]
      _ = 0 := sub_self _
  exact half_natCast_ne_zero hq heven hzero

private theorem rczcpF_sub_rczcpF_bipartition {n q : ℕ} (hn : 4 ≤ n) (k₁ k₂ : ℕ)
    (P P' : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) (x : Fin n → ZMod 2) :
    rczcpF hn k₁ k₂ P π c c₀ x - rczcpF hn k₁ k₂ P' π c c₀ x =
      (((q / k₁ : ℕ) : ZMod q) * (∑ i ∈ P.part1, ((x i).val : ZMod q)) +
        ((q / k₂ : ℕ) : ZMod q) * (∑ j ∈ P.part2, ((x j).val : ZMod q))) -
      (((q / k₁ : ℕ) : ZMod q) * (∑ i ∈ P'.part1, ((x i).val : ZMod q)) +
        ((q / k₂ : ℕ) : ZMod q) * (∑ j ∈ P'.part2, ((x j).val : ZMod q))) := by
  rw [rczcpF_def, rczcpF_def]
  ring

private theorem val_ite_one_zero (q : ℕ) {α : Type*} [DecidableEq α] (i m : α) :
    (((if i = m then (1 : ZMod 2) else 0).val : ℕ) : ZMod q) = if i = m then 1 else 0 := by
  split_ifs
  · exact Nat.cast_one
  · exact Nat.cast_zero

/-- **Repaired Remark 2** (Section III-A, lines 288–290): for fixed $(\pi, c, c_0)$, if the two
phase weights $(q / k_1 : \mathbb{Z}_q)$ and $(q / k_2 : \mathbb{Z}_q)$ are distinct in
$\mathbb{Z}_q$, then any two distinct ordered bipartitions $P \ne P'$ produce distinct GBFs
$f_P \ne f_{P'}$. -/
theorem rczcpF_ne_of_bipartition_ne {n q : ℕ} (hn : 4 ≤ n) {k₁ k₂ : ℕ}
    (hk : ((q / k₁ : ℕ) : ZMod q) ≠ ((q / k₂ : ℕ) : ZMod q))
    {P P' : Bipartition n} (hP : P ≠ P')
    (π : Equiv.Perm (Fin (n - 2))) (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) :
    rczcpF hn k₁ k₂ P π c c₀ ≠ rczcpF hn k₁ k₂ P' π c c₀ := by
  intro hfg
  have hpart1 : P.part1 ≠ P'.part1 := fun h ↦ hP (Bipartition.ext_part1 h)
  have hex : ∃ m : Fin n, (m ∈ P.part1 ∧ m ∉ P'.part1) ∨ (m ∉ P.part1 ∧ m ∈ P'.part1) := by
    by_contra hno
    apply hpart1
    ext m
    exact ⟨fun hm ↦ Classical.byContradiction fun hm' ↦ hno ⟨m, Or.inl ⟨hm, hm'⟩⟩,
      fun hm' ↦ Classical.byContradiction fun hm ↦ hno ⟨m, Or.inr ⟨hm, hm'⟩⟩⟩
  rcases hex with ⟨m, ⟨hmP, hmP'⟩ | ⟨hmP, hmP'⟩⟩
  · let e : Fin n → ZMod 2 := fun i ↦ if i = m then 1 else 0
    have hsub : rczcpF hn k₁ k₂ P π c c₀ e - rczcpF hn k₁ k₂ P' π c c₀ e = 0 :=
      sub_eq_zero.mpr (congr_fun hfg e)
    rw [rczcpF_sub_rczcpF_bipartition] at hsub
    have hm2 : m ∉ P.part2 := (P.mem_part2_iff m).not.mpr (not_not.mpr hmP)
    have hm2' : m ∈ P'.part2 := (P'.mem_part2_iff m).mpr hmP'
    have heval : ∀ S : Finset (Fin n),
        (∑ i ∈ S, ((e i).val : ZMod q)) = if m ∈ S then 1 else 0 := fun S ↦ by
      simp only [e, val_ite_one_zero, Finset.sum_ite_eq']
    simp only [heval, hmP, hm2, hmP', hm2', ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      sub_eq_zero] at hsub
    exact hk hsub
  · let e : Fin n → ZMod 2 := fun i ↦ if i = m then 1 else 0
    have hsub : rczcpF hn k₁ k₂ P π c c₀ e - rczcpF hn k₁ k₂ P' π c c₀ e = 0 :=
      sub_eq_zero.mpr (congr_fun hfg e)
    rw [rczcpF_sub_rczcpF_bipartition] at hsub
    have hm2 : m ∈ P.part2 := (P.mem_part2_iff m).mpr hmP
    have hm2' : m ∉ P'.part2 := (P'.mem_part2_iff m).not.mpr (not_not.mpr hmP')
    have heval : ∀ S : Finset (Fin n),
        (∑ i ∈ S, ((e i).val : ZMod q)) = if m ∈ S then 1 else 0 := fun S ↦ by
      simp only [e, val_ite_one_zero, Finset.sum_ite_eq']
    simp only [heval, hmP, hm2, hmP', hm2', ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      sub_eq_zero] at hsub
    exact hk hsub.symm

/-- **Counterexample to unqualified Remark 2 when $k_1 = k_2$** (such as $k_1 = k_2 = 1, q = 2$ in
Section III-B, lines 295–299, and Remark 3, line 325): when $k_1 = k_2 = k$, the constructed GBF
$f_P$ is completely independent of the bipartition $P$. -/
theorem rczcpF_eq_of_k1_eq_k2 {n q : ℕ} (hn : 4 ≤ n) (k : ℕ)
    (P P' : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) :
    rczcpF hn k k P π c c₀ = rczcpF hn k k P' π c c₀ := by
  ext x
  rw [← sub_eq_zero, rczcpF_sub_rczcpF_bipartition]
  have hsumP :
      (∑ i ∈ P.part1, ((x i).val : ZMod q)) + (∑ j ∈ P.part2, ((x j).val : ZMod q)) =
        ∑ i : Fin n, ((x i).val : ZMod q) := by
    rw [← Finset.sum_union P.disjoint, P.union_eq]
  have hsumP' :
      (∑ i ∈ P'.part1, ((x i).val : ZMod q)) + (∑ j ∈ P'.part2, ((x j).val : ZMod q)) =
        ∑ i : Fin n, ((x i).val : ZMod q) := by
    rw [← Finset.sum_union P'.disjoint, P'.union_eq]
  calc (((q / k : ℕ) : ZMod q) * (∑ i ∈ P.part1, ((x i).val : ZMod q)) +
        ((q / k : ℕ) : ZMod q) * (∑ j ∈ P.part2, ((x j).val : ZMod q))) -
      (((q / k : ℕ) : ZMod q) * (∑ i ∈ P'.part1, ((x i).val : ZMod q)) +
        ((q / k : ℕ) : ZMod q) * (∑ j ∈ P'.part2, ((x j).val : ZMod q)))
    _ = ((q / k : ℕ) : ZMod q) *
          ((∑ i ∈ P.part1, ((x i).val : ZMod q)) + (∑ j ∈ P.part2, ((x j).val : ZMod q))) -
        ((q / k : ℕ) : ZMod q) *
          ((∑ i ∈ P'.part1, ((x i).val : ZMod q)) + (∑ j ∈ P'.part2, ((x j).val : ZMod q))) := by
      ring
    _ = 0 := by rw [hsumP, hsumP', sub_self]

/-- **Counterexample to unqualified Remark 2 when $k_1 = k_2$** for the companion GBF $g_P$:
when $k_1 = k_2 = k$, $g_P$ is completely independent of the bipartition $P$. -/
theorem rczcpG_eq_of_k1_eq_k2 {n q : ℕ} (hn : 4 ≤ n) (k : ℕ)
    (P P' : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) :
    rczcpG hn k k P π c c₀ = rczcpG hn k k P' π c c₀ := by
  ext x
  rw [rczcpG_eq_rczcpF_add, rczcpG_eq_rczcpF_add, rczcpF_eq_of_k1_eq_k2 hn k P P' π c c₀]

/-- For distinct positive root orders $k_1 \ne k_2$ with canonical modulus
$q = \mathrm{lcm}(2, k_1, k_2)$, the two phase weights $(q / k_1 : \mathbb{Z}_q)$ and
$(q / k_2 : \mathbb{Z}_q)$ are distinct in $\mathbb{Z}_q$. -/
theorem rczcpModulus_div_cast_ne {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hne : k₁ ≠ k₂) :
    ((rczcpModulus k₁ k₂ / k₁ : ℕ) : ZMod (rczcpModulus k₁ k₂)) ≠
      ((rczcpModulus k₁ k₂ / k₂ : ℕ) : ZMod (rczcpModulus k₁ k₂)) := by
  intro h
  set q := rczcpModulus k₁ k₂
  have hqpos : 0 < q := rczcpModulus_pos hk₁ hk₂
  have : NeZero q := ⟨Nat.ne_of_gt hqpos⟩
  have hdvd1 : k₁ ∣ q := dvd_rczcpModulus_left k₁ k₂
  have hdvd2 : k₂ ∣ q := dvd_rczcpModulus_right k₁ k₂
  have hq1_pos : 0 < q / k₁ := Nat.div_pos (Nat.le_of_dvd hqpos hdvd1) hk₁
  have hq2_pos : 0 < q / k₂ := Nat.div_pos (Nat.le_of_dvd hqpos hdvd2) hk₂
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  by_cases hk1 : k₁ = 1
  · have hmod1 : (q / k₁) % q = 0 := by
      rw [hk1, Nat.div_one, Nat.mod_self]
    have hlt2 : q / k₂ < q := Nat.div_lt_self hqpos (by omega)
    rw [hmod1, Nat.mod_eq_of_lt hlt2] at hval
    omega
  · have hlt1 : q / k₁ < q := Nat.div_lt_self hqpos (by omega)
    by_cases hk2 : k₂ = 1
    · have hmod2 : (q / k₂) % q = 0 := by
        rw [hk2, Nat.div_one, Nat.mod_self]
      rw [Nat.mod_eq_of_lt hlt1, hmod2] at hval
      omega
    · have hlt2 : q / k₂ < q := Nat.div_lt_self hqpos (by omega)
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
      have hmul : (q / k₁) * k₁ = (q / k₁) * k₂ := by
        calc (q / k₁) * k₁ = q := Nat.div_mul_cancel hdvd1
          _ = (q / k₂) * k₂ := (Nat.div_mul_cancel hdvd2).symm
          _ = (q / k₁) * k₂ := by rw [hval]
      exact hne (Nat.eq_of_mul_eq_mul_left hq1_pos hmul)

private theorem half_natCast_mul_eq_of_val_mod_two {q : ℕ} (heven : Even q) {a b : ZMod q}
    (h : a.val % 2 = b.val % 2) :
    ((q / 2 : ℕ) : ZMod q) * a = ((q / 2 : ℕ) : ZMod q) * b := by
  by_cases hq0 : q = 0
  · subst hq0
    simp
  · have : NeZero q := ⟨hq0⟩
    have h2 : (2 : ZMod q) * ((q / 2 : ℕ) : ZMod q) = 0 := two_mul_half_natCast_eq_zero heven
    have hrep : ∀ z : ZMod q,
        ((q / 2 : ℕ) : ZMod q) * z = ((q / 2 : ℕ) : ZMod q) * ((z.val % 2 : ℕ) : ZMod q) := by
      intro z
      have hz : z = 2 * ((z.val / 2 : ℕ) : ZMod q) + ((z.val % 2 : ℕ) : ZMod q) := by
        calc z = (z.val : ZMod q) := (ZMod.natCast_zmod_val z).symm
          _ = ((2 * (z.val / 2) + z.val % 2 : ℕ) : ZMod q) := by rw [Nat.div_add_mod]
          _ = 2 * ((z.val / 2 : ℕ) : ZMod q) + ((z.val % 2 : ℕ) : ZMod q) := by
            push_cast
            ring
      conv_lhs => rw [hz]
      calc ((q / 2 : ℕ) : ZMod q) *
            (2 * ((z.val / 2 : ℕ) : ZMod q) + ((z.val % 2 : ℕ) : ZMod q))
        _ = ((2 : ZMod q) * ((q / 2 : ℕ) : ZMod q)) * ((z.val / 2 : ℕ) : ZMod q) +
              ((q / 2 : ℕ) : ZMod q) * ((z.val % 2 : ℕ) : ZMod q) := by ring
        _ = ((q / 2 : ℕ) : ZMod q) * ((z.val % 2 : ℕ) : ZMod q) := by
          rw [h2, zero_mul, zero_add]
    rw [hrep a, hrep b, h]

/-- **Mod-2 equivalence of linear coefficients** (Section IV): for even $q$, the constructed
GBF $f_P$ depends on the linear coefficients $(c, c_0)$ only through their parities
$(c_i.\mathrm{val} \bmod 2, c_0.\mathrm{val} \bmod 2)$. -/
theorem rczcpF_eq_of_mod_two_eq {n q : ℕ} (hn : 4 ≤ n) (heven : Even q) (k₁ k₂ : ℕ)
    (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    {c c' : Fin (n - 1) → ZMod q} {c₀ c₀' : ZMod q}
    (hc : ∀ i : Fin (n - 1), (c i).val % 2 = (c' i).val % 2)
    (hc₀ : c₀.val % 2 = c₀'.val % 2) :
    rczcpF hn k₁ k₂ P π c c₀ = rczcpF hn k₁ k₂ P π c' c₀' := by
  ext x
  rw [rczcpF_def, rczcpF_def, huangGBF_def, huangGBF_def]
  have hc₀_eq : ((q / 2 : ℕ) : ZMod q) * c₀ = ((q / 2 : ℕ) : ZMod q) * c₀' :=
    half_natCast_mul_eq_of_val_mod_two heven hc₀
  have hsum_eq :
      ((q / 2 : ℕ) : ZMod q) * (∑ i : Fin (n - 1), c i * ((x ⟨i.val, by omega⟩).val : ZMod q)) =
        ((q / 2 : ℕ) : ZMod q) *
          (∑ i : Fin (n - 1), c' i * ((x ⟨i.val, by omega⟩).val : ZMod q)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hci := half_natCast_mul_eq_of_val_mod_two heven (hc i)
    calc ((q / 2 : ℕ) : ZMod q) * (c i * ((x ⟨i.val, by omega⟩).val : ZMod q))
      _ = (((q / 2 : ℕ) : ZMod q) * c i) * ((x ⟨i.val, by omega⟩).val : ZMod q) := by ring
      _ = (((q / 2 : ℕ) : ZMod q) * c' i) * ((x ⟨i.val, by omega⟩).val : ZMod q) := by rw [hci]
      _ = ((q / 2 : ℕ) : ZMod q) * (c' i * ((x ⟨i.val, by omega⟩).val : ZMod q)) := by ring
  simp only [mul_add]
  rw [hsum_eq, hc₀_eq]

/-- **Mod-2 equivalence of linear coefficients** for the companion GBF $g_P$ (Section IV): for
even $q$, $g_P$ depends on $(c, c_0)$ only through $(c_i.\mathrm{val} \bmod 2,
c_0.\mathrm{val} \bmod 2)$. -/
theorem rczcpG_eq_of_mod_two_eq {n q : ℕ} (hn : 4 ≤ n) (heven : Even q) (k₁ k₂ : ℕ)
    (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    {c c' : Fin (n - 1) → ZMod q} {c₀ c₀' : ZMod q}
    (hc : ∀ i : Fin (n - 1), (c i).val % 2 = (c' i).val % 2)
    (hc₀ : c₀.val % 2 = c₀'.val % 2) :
    rczcpG hn k₁ k₂ P π c c₀ = rczcpG hn k₁ k₂ P π c' c₀' := by
  ext x
  rw [rczcpG_eq_rczcpF_add, rczcpG_eq_rczcpF_add, rczcpF_eq_of_mod_two_eq hn heven k₁ k₂ P π hc hc₀]

/-- **Coefficient periodicity in Section IV** (lines 305–310): for even $q$, shifting the constant
term $c_0 \in \mathbb{Z}_q$ by $2$ leaves $f_P$ unchanged because $f(x)$ is multiplied by $q / 2$
and $2 \cdot (q / 2) = 0$ in $\mathbb{Z}_q$. -/
theorem rczcpF_add_two_c0 {n q : ℕ} (hn : 4 ≤ n) (heven : Even q) (k₁ k₂ : ℕ)
    (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) :
    rczcpF hn k₁ k₂ P π c (c₀ + 2) = rczcpF hn k₁ k₂ P π c c₀ := by
  ext x
  have h2 : (2 : ZMod q) * ((q / 2 : ℕ) : ZMod q) = 0 := two_mul_half_natCast_eq_zero heven
  rw [rczcpF_def, rczcpF_def]
  have hdiff : ((q / 2 : ℕ) : ZMod q) * huangGBF hn π c (c₀ + 2) x =
      ((q / 2 : ℕ) : ZMod q) * huangGBF hn π c c₀ x := by
    rw [huangGBF_def, huangGBF_def]
    calc ((q / 2 : ℕ) : ZMod q) *
          (huangQuadMod hn π x +
            (∑ i : Fin (n - 1), c i * ((x ⟨i.val, by omega⟩).val : ZMod q)) + (c₀ + 2))
      _ = ((q / 2 : ℕ) : ZMod q) *
            (huangQuadMod hn π x +
              (∑ i : Fin (n - 1), c i * ((x ⟨i.val, by omega⟩).val : ZMod q)) + c₀) +
            (2 : ZMod q) * ((q / 2 : ℕ) : ZMod q) := by ring
      _ = _ := by rw [h2, add_zero]
  rw [hdiff]

/-- **Coefficient periodicity in Section IV** (lines 305–310): for even $q$, shifting any linear
coefficient $c_{i_0} \in \mathbb{Z}_q$ by $2$ leaves $f_P$ unchanged. -/
theorem rczcpF_add_two_c {n q : ℕ} (hn : 4 ≤ n) (heven : Even q) (k₁ k₂ : ℕ)
    (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) (i₀ : Fin (n - 1)) :
    rczcpF hn k₁ k₂ P π (Function.update c i₀ (c i₀ + 2)) c₀ =
      rczcpF hn k₁ k₂ P π c c₀ := by
  ext x
  have h2 : (2 : ZMod q) * ((q / 2 : ℕ) : ZMod q) = 0 := two_mul_half_natCast_eq_zero heven
  have hsum :
      (∑ i : Fin (n - 1),
        Function.update c i₀ (c i₀ + 2) i * ((x ⟨i.val, by omega⟩).val : ZMod q)) =
      (∑ i : Fin (n - 1), c i * ((x ⟨i.val, by omega⟩).val : ZMod q)) +
        2 * ((x ⟨i₀.val, by omega⟩).val : ZMod q) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ (fun i ↦ c i * ((x ⟨i.val, by omega⟩).val : ZMod q))
        (Finset.mem_univ i₀)]
    have hrest :
        (∑ i ∈ Finset.univ.erase i₀,
          Function.update c i₀ (c i₀ + 2) i * ((x ⟨i.val, by omega⟩).val : ZMod q)) =
        ∑ i ∈ Finset.univ.erase i₀, c i * ((x ⟨i.val, by omega⟩).val : ZMod q) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [Function.update_self, hrest]
    ring
  rw [rczcpF_def, rczcpF_def]
  have hdiff : ((q / 2 : ℕ) : ZMod q) * huangGBF hn π (Function.update c i₀ (c i₀ + 2)) c₀ x =
      ((q / 2 : ℕ) : ZMod q) * huangGBF hn π c c₀ x := by
    rw [huangGBF_def, huangGBF_def, hsum]
    calc ((q / 2 : ℕ) : ZMod q) *
          (huangQuadMod hn π x +
            ((∑ i : Fin (n - 1), c i * ((x ⟨i.val, by omega⟩).val : ZMod q)) +
              2 * ((x ⟨i₀.val, by omega⟩).val : ZMod q)) + c₀)
      _ = ((q / 2 : ℕ) : ZMod q) *
            (huangQuadMod hn π x +
              (∑ i : Fin (n - 1), c i * ((x ⟨i.val, by omega⟩).val : ZMod q)) + c₀) +
            ((2 : ZMod q) * ((q / 2 : ℕ) : ZMod q)) * ((x ⟨i₀.val, by omega⟩).val : ZMod q) := by
        ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  rw [hdiff]

/-- **Truncated-sequence coefficient periodicity** (Section IV): for even $q$, shifting $c_0$ by
$2$ leaves the truncated sequence $\mathbf{f}_P^{(L)}$ unchanged. -/
theorem gbfTruncSeq_rczcpF_add_two_c0 {n q ν : ℕ} (hn : 4 ≤ n) (heven : Even q)
    (hν : ν ≤ n - 3) (k₁ k₂ : ℕ) (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) :
    gbfTruncSeq (rczcpF hn k₁ k₂ P π c (c₀ + 2)) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν) =
      gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν) := by
  rw [rczcpF_add_two_c0 hn heven]

/-- **Truncated-sequence coefficient periodicity** (Section IV): for even $q$, shifting any
linear coefficient $c_{i_0}$ by $2$ leaves the truncated sequence $\mathbf{f}_P^{(L)}$
unchanged. -/
theorem gbfTruncSeq_rczcpF_add_two_c {n q ν : ℕ} (hn : 4 ≤ n) (heven : Even q)
    (hν : ν ≤ n - 3) (k₁ k₂ : ℕ) (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) (i₀ : Fin (n - 1)) :
    gbfTruncSeq (rczcpF hn k₁ k₂ P π (Function.update c i₀ (c i₀ + 2)) c₀)
        (rczcpTruncLen n ν) (two_mul_rczcpTruncLen_le hn hν) =
      gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν) := by
  rw [rczcpF_add_two_c hn heven]

/-- **Truncated-sequence distinctness of paired outputs** (Section IV, line 305): for $n \ge 4$,
even $q \ge 2$, and $\nu \le n - 3$, the truncated sequences $\mathbf{f}_P^{(L)}$ and
$\mathbf{g}_P^{(L)}$ are distinct (they differ by $q / 2 \not\equiv 0 \pmod q$ at raw index
$2^{n-1} \in [L, 2^n - L - 1]$). -/
theorem gbfTruncSeq_rczcpF_ne_rczcpG {n q ν : ℕ} (hn : 4 ≤ n) (hq : 2 ≤ q) (heven : Even q)
    (hν : ν ≤ n - 3) (k₁ k₂ : ℕ) (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) :
    gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν) ≠
      gbfTruncSeq (rczcpG hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν) := by
  intro h
  set L := rczcpTruncLen n ν
  have hX : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    have : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ]
    ring
  have h4X : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have : n = (n - 2) + 2 := by omega
    conv_lhs => rw [this, Nat.pow_add]
    ring
  have hL_lt : L < 2 ^ (n - 2) := by
    have hYpos : 0 < 2 ^ ν := by positivity
    have hYle : 2 ^ ν ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [L]
    rw [rczcpTruncLen_def]
    omega
  have hidx_lt : 2 ^ (n - 1) - L < 2 ^ n - 2 * L := by omega
  let idx : Fin (2 ^ n - 2 * L) := ⟨2 ^ (n - 1) - L, hidx_lt⟩
  have hraw : idx.val + rczcpTruncLen n ν = 2 ^ (n - 1) :=
    Nat.sub_add_cancel (by omega : L ≤ 2 ^ (n - 1))
  have hev := congr_fun h idx
  simp only [gbfTruncSeq_apply, hraw] at hev
  have hrel := rczcpG_eq_rczcpF_add hn k₁ k₂ P π c c₀ (binVec n (2 ^ (n - 1)))
  have hbit : (binVec n (2 ^ (n - 1)) ⟨n - 1, by omega⟩).val = 1 := by
    rw [binVec_val, Nat.div_self (by positivity)]
  rw [← hev, hbit, Nat.cast_one, mul_one] at hrel
  have hzero : ((q / 2 : ℕ) : ZMod q) = 0 := by
    calc ((q / 2 : ℕ) : ZMod q)
      _ = (rczcpF hn k₁ k₂ P π c c₀ (binVec n (2 ^ (n - 1))) + ((q / 2 : ℕ) : ZMod q)) -
            rczcpF hn k₁ k₂ P π c c₀ (binVec n (2 ^ (n - 1))) := by ring
      _ = rczcpF hn k₁ k₂ P π c c₀ (binVec n (2 ^ (n - 1))) -
            rczcpF hn k₁ k₂ P π c c₀ (binVec n (2 ^ (n - 1))) := by rw [← hrel]
      _ = 0 := sub_self _
  exact half_natCast_ne_zero hq heven hzero

private theorem binVec_two_pow_val {n : ℕ} (r i : Fin n) :
    (binVec n (2 ^ r.val) i).val = if i = r then 1 else 0 := by
  let d : Fin n → Fin 2 := fun k ↦ if k = r then 1 else 0
  have hsum : ((littleEndianBitEquiv n).symm d).val = 2 ^ r.val := by
    rw [littleEndianBitEquiv_symm_val]
    have hterm : ∀ k : Fin n, 2 ^ k.val * (d k).val = if k = r then 2 ^ r.val else 0 := by
      intro k
      by_cases hkr : k = r
      · subst hkr; simp [d]
      · simp [d, hkr]
    simp [hterm]
  rw [binVec_val_eq_littleEndianBit_val, ← hsum]
  have hbit : littleEndianBit n ((littleEndianBitEquiv n).symm d).val = d := by
    rw [← littleEndianBitEquiv_apply]
    exact (littleEndianBitEquiv n).apply_symm_apply d
  rw [hbit]
  by_cases hir : i = r <;> simp [d, hir]

private theorem binVec_two_pow_add_val {n : ℕ} {r s : Fin n} (hrs : r ≠ s) (i : Fin n) :
    (binVec n (2 ^ r.val + 2 ^ s.val) i).val = if i = r ∨ i = s then 1 else 0 := by
  let d : Fin n → Fin 2 := fun k ↦ if k = r ∨ k = s then 1 else 0
  have hsum : ((littleEndianBitEquiv n).symm d).val = 2 ^ r.val + 2 ^ s.val := by
    rw [littleEndianBitEquiv_symm_val]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hs_mem : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩
    rw [← Finset.add_sum_erase _ _ hs_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase r).erase s, 2 ^ k.val * (d k).val = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hks : k ≠ s := (Finset.mem_erase.mp hk).1
      have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [d, hkr, hks]
    rw [hrest, add_zero]
    simp [d]
  rw [binVec_val_eq_littleEndianBit_val, ← hsum]
  have hbit : littleEndianBit n ((littleEndianBitEquiv n).symm d).val = d := by
    rw [← littleEndianBitEquiv_apply]
    exact (littleEndianBitEquiv n).apply_symm_apply d
  rw [hbit]
  by_cases hi : i = r ∨ i = s <;> simp [d, hi]

private theorem sum_binVec_two_pow_sub {n q : ℕ} {r s : Fin n} (hrs : r ≠ s)
    (S : Finset (Fin n)) :
    (∑ i ∈ S, ((binVec n (2 ^ r.val + 2 ^ s.val) i).val : ZMod q)) -
        (∑ i ∈ S, ((binVec n (2 ^ r.val) i).val : ZMod q)) =
      if s ∈ S then 1 else 0 := by
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin n,
      ((binVec n (2 ^ r.val + 2 ^ s.val) i).val : ZMod q) -
          ((binVec n (2 ^ r.val) i).val : ZMod q) =
        if i = s then 1 else 0 := by
    intro i
    rw [binVec_two_pow_add_val hrs i, binVec_two_pow_val r i]
    by_cases hir : i = r
    · subst hir
      simp [hrs]
    · by_cases his : i = s
      · subst his
        simp [hir]
      · simp [hir, his]
  simp only [hterm, Finset.sum_ite_eq']

/-- **Truncated-sequence partition distinctness** (strengthened Remark 2): for $n \ge 4$,
$\nu \le n - 3$, and distinct phase weights $(q / k_1 : \mathbb{Z}_q) \ne (q / k_2 : \mathbb{Z}_q)$,
distinct ordered bipartitions $P \ne P'$ produce distinct truncated sequences
$\mathbf{f}_P^{(L)} \ne \mathbf{f}_{P'}^{(L)}$. -/
theorem gbfTruncSeq_rczcpF_ne_of_bipartition_ne {n q ν : ℕ} (hn : 4 ≤ n) (hν : ν ≤ n - 3)
    {k₁ k₂ : ℕ} (hk : ((q / k₁ : ℕ) : ZMod q) ≠ ((q / k₂ : ℕ) : ZMod q))
    {P P' : Bipartition n} (hP : P ≠ P') (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) :
    gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν) ≠
      gbfTruncSeq (rczcpF hn k₁ k₂ P' π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν) := by
  intro hfg
  have hpart1 : P.part1 ≠ P'.part1 := fun h ↦ hP (Bipartition.ext_part1 h)
  have hex : ∃ s : Fin n, (s ∈ P.part1 ∧ s ∉ P'.part1) ∨ (s ∉ P.part1 ∧ s ∈ P'.part1) := by
    by_contra hno
    apply hpart1
    ext s
    exact ⟨fun hs ↦ Classical.byContradiction fun hs' ↦ hno ⟨s, Or.inl ⟨hs, hs'⟩⟩,
      fun hs' ↦ Classical.byContradiction fun hs ↦ hno ⟨s, Or.inr ⟨hs, hs'⟩⟩⟩
  rcases hex with ⟨s, hs_diff⟩
  set L := rczcpTruncLen n ν
  have h2X : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    have : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ]
    ring
  have h4X : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have : n = (n - 2) + 2 := by omega
    conv_lhs => rw [this, Nat.pow_add]
    ring
  have hL_lt : L < 2 ^ (n - 2) := by
    have hYpos : 0 < 2 ^ ν := by positivity
    have hYle : 2 ^ ν ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [L]
    rw [rczcpTruncLen_def]
    omega
  have hpair : ∃ r : Fin n, r ≠ s ∧ L ≤ 2 ^ r.val ∧ 2 ^ r.val + 2 ^ s.val + L < 2 ^ n := by
    by_cases hs_eq : s.val = n - 2
    · refine ⟨⟨n - 1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        by dsimp; omega, ?_⟩
      dsimp
      rw [hs_eq]
      omega
    · refine ⟨⟨n - 2, by omega⟩, fun h ↦ hs_eq (congrArg Fin.val h).symm, by dsimp; omega, ?_⟩
      have hs_le : 2 ^ s.val ≤ 2 ^ (n - 1) :=
        Nat.pow_le_pow_right (by decide) (by have := s.isLt; omega)
      dsimp
      omega
  rcases hpair with ⟨r, hrs, ha_ge, hb_lt⟩
  have h2s_pos : 0 < 2 ^ s.val := by positivity
  let ia : Fin (2 ^ n - 2 * L) := ⟨2 ^ r.val - L, by omega⟩
  let ib : Fin (2 ^ n - 2 * L) := ⟨2 ^ r.val + 2 ^ s.val - L, by omega⟩
  have hia : ia.val + rczcpTruncLen n ν = 2 ^ r.val := Nat.sub_add_cancel ha_ge
  have hib : ib.val + rczcpTruncLen n ν = 2 ^ r.val + 2 ^ s.val :=
    Nat.sub_add_cancel (by omega : L ≤ 2 ^ r.val + 2 ^ s.val)
  have ha_eq := congr_fun hfg ia
  have hb_eq := congr_fun hfg ib
  simp only [gbfTruncSeq_apply, hia] at ha_eq
  simp only [gbfTruncSeq_apply, hib] at hb_eq
  have hsub : (rczcpF hn k₁ k₂ P π c c₀ (binVec n (2 ^ r.val + 2 ^ s.val)) -
        rczcpF hn k₁ k₂ P' π c c₀ (binVec n (2 ^ r.val + 2 ^ s.val))) -
      (rczcpF hn k₁ k₂ P π c c₀ (binVec n (2 ^ r.val)) -
        rczcpF hn k₁ k₂ P' π c c₀ (binVec n (2 ^ r.val))) = 0 := by
    rw [ha_eq, hb_eq, sub_self, sub_self, sub_self]
  rw [rczcpF_sub_rczcpF_bipartition, rczcpF_sub_rczcpF_bipartition] at hsub
  have hrearr :
      (((q / k₁ : ℕ) : ZMod q) *
          ((∑ i ∈ P.part1, ((binVec n (2 ^ r.val + 2 ^ s.val) i).val : ZMod q)) -
            (∑ i ∈ P.part1, ((binVec n (2 ^ r.val) i).val : ZMod q))) +
        ((q / k₂ : ℕ) : ZMod q) *
          ((∑ j ∈ P.part2, ((binVec n (2 ^ r.val + 2 ^ s.val) j).val : ZMod q)) -
            (∑ j ∈ P.part2, ((binVec n (2 ^ r.val) j).val : ZMod q)))) -
      (((q / k₁ : ℕ) : ZMod q) *
          ((∑ i ∈ P'.part1, ((binVec n (2 ^ r.val + 2 ^ s.val) i).val : ZMod q)) -
            (∑ i ∈ P'.part1, ((binVec n (2 ^ r.val) i).val : ZMod q))) +
        ((q / k₂ : ℕ) : ZMod q) *
          ((∑ j ∈ P'.part2, ((binVec n (2 ^ r.val + 2 ^ s.val) j).val : ZMod q)) -
            (∑ j ∈ P'.part2, ((binVec n (2 ^ r.val) j).val : ZMod q)))) = 0 := by
    rw [← hsub]
    ring
  simp only [sum_binVec_two_pow_sub hrs] at hrearr
  rcases hs_diff with ⟨hsP, hsP'⟩ | ⟨hsP, hsP'⟩
  · have hs2 : s ∉ P.part2 := (P.mem_part2_iff s).not.mpr (not_not.mpr hsP)
    have hs2' : s ∈ P'.part2 := (P'.mem_part2_iff s).mpr hsP'
    simp only [hsP, hs2, hsP', hs2', ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      sub_eq_zero] at hrearr
    exact hk hrearr
  · have hs2 : s ∈ P.part2 := (P.mem_part2_iff s).mpr hsP
    have hs2' : s ∉ P'.part2 := (P'.mem_part2_iff s).not.mpr (not_not.mpr hsP')
    simp only [hsP, hs2, hsP', hs2', ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      sub_eq_zero] at hrearr
    exact hk hrearr.symm

/-- **Truncated-sequence partition distinctness** (Section III-A, Remark 2) for the canonical
modulus $q = \mathrm{lcm}(2, k_1, k_2)$ whenever $0 < k_1, 0 < k_2$, and $k_1 \ne k_2$: distinct
ordered bipartitions $P \ne P'$ produce distinct truncated sequences
$\mathbf{f}_P^{(L)} \ne \mathbf{f}_{P'}^{(L)}$. -/
theorem gbfTruncSeq_rczcpF_ne_of_bipartition_ne_modulus {n ν k₁ k₂ : ℕ} (hn : 4 ≤ n)
    (hν : ν ≤ n - 3) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hne : k₁ ≠ k₂)
    {P P' : Bipartition n} (hP : P ≠ P') (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod (rczcpModulus k₁ k₂)) (c₀ : ZMod (rczcpModulus k₁ k₂)) :
    gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν) ≠
      gbfTruncSeq (rczcpF hn k₁ k₂ P' π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν) :=
  gbfTruncSeq_rczcpF_ne_of_bipartition_ne hn hν (rczcpModulus_div_cast_ne hk₁ hk₂ hne) hP π c c₀

/-- **Truncated-sequence counterexample to unqualified Remark 2 when $k_1 = k_2$**: for $f_P$,
when $k_1 = k_2 = k$, any two bipartitions $P, P'$ yield the exact same truncated sequence
$\mathbf{f}_P^{(L)} = \mathbf{f}_{P'}^{(L)}$. -/
theorem gbfTruncSeq_rczcpF_eq_of_k1_eq_k2 {n q ν : ℕ} (hn : 4 ≤ n) (hν : ν ≤ n - 3) (k : ℕ)
    (P P' : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) :
    gbfTruncSeq (rczcpF hn k k P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν) =
      gbfTruncSeq (rczcpF hn k k P' π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν) := by
  rw [rczcpF_eq_of_k1_eq_k2 hn k P P' π c c₀]

/-- **Truncated-sequence counterexample to unqualified Remark 2 when $k_1 = k_2$**: for $g_P$,
when $k_1 = k_2 = k$, any two bipartitions $P, P'$ yield the exact same truncated sequence
$\mathbf{g}_P^{(L)} = \mathbf{g}_{P'}^{(L)}$. -/
theorem gbfTruncSeq_rczcpG_eq_of_k1_eq_k2 {n q ν : ℕ} (hn : 4 ≤ n) (hν : ν ≤ n - 3) (k : ℕ)
    (P P' : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) :
    gbfTruncSeq (rczcpG hn k k P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν) =
      gbfTruncSeq (rczcpG hn k k P' π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν) := by
  rw [rczcpG_eq_of_k1_eq_k2 hn k P P' π c c₀]

/-! ## Section 3: Exact Combinatorics of Bipartitions and Prefix Permutations -/

/-- Canonical equivalence between ordered bipartitions `Bipartition n` and subsets
`Finset (Fin n)` sending $P \mapsto P.\mathrm{part1}$. -/
def bipartitionEquivFinset (n : ℕ) : Bipartition n ≃ Finset (Fin n) where
  toFun P := P.part1
  invFun S :=
    { part1 := S
      part2 := Finset.univ \ S
      disjoint := Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1
      union_eq := Finset.union_sdiff_of_subset (Finset.subset_univ S) }
  left_inv _ := Bipartition.ext_part1 rfl
  right_inv _ := rfl

/-- Forward evaluation of `bipartitionEquivFinset`. -/
@[simp]
theorem bipartitionEquivFinset_apply {n : ℕ} (P : Bipartition n) :
    bipartitionEquivFinset n P = P.part1 := by
  unfold bipartitionEquivFinset
  rfl

/-- First block of `(bipartitionEquivFinset n).symm S`. -/
@[simp]
theorem bipartitionEquivFinset_symm_part1 {n : ℕ} (S : Finset (Fin n)) :
    ((bipartitionEquivFinset n).symm S).part1 = S := by
  unfold bipartitionEquivFinset
  rfl

/-- Second block of `(bipartitionEquivFinset n).symm S`. -/
@[simp]
theorem bipartitionEquivFinset_symm_part2 {n : ℕ} (S : Finset (Fin n)) :
    ((bipartitionEquivFinset n).symm S).part2 = Finset.univ \ S := by
  unfold bipartitionEquivFinset
  rfl

/-- Scoped `Fintype` instance on `Bipartition n` transported from `Finset (Fin n)`. -/
scoped instance instFintypeBipartition (n : ℕ) : Fintype (Bipartition n) :=
  Fintype.ofEquiv (Finset (Fin n)) (bipartitionEquivFinset n).symm

/-- Scoped `DecidablePred` instance for `Bipartition.IsProper`. -/
scoped instance instDecidablePredBipartitionIsProper (n : ℕ) :
    DecidablePred (fun P : Bipartition n ↦ P.IsProper) :=
  fun P ↦ decidable_of_iff (P.part1.Nonempty ∧ P.part2.Nonempty) (Bipartition.isProper_iff P).symm

/-- Total number of ordered bipartitions of `Fin n`: `Fintype.card (Bipartition n) = 2 ^ n`. -/
theorem card_bipartition (n : ℕ) : Fintype.card (Bipartition n) = 2 ^ n := by
  rw [Fintype.card_congr (bipartitionEquivFinset n), Fintype.card_finset, Fintype.card_fin]

private def improperBipartitionEquivBool {n : ℕ} (hn : 1 ≤ n) :
    {P : Bipartition n // ¬ P.IsProper} ≃ Bool where
  toFun P := decide (P.1.part1 = ∅)
  invFun b :=
    if b then
      ⟨(bipartitionEquivFinset n).symm ∅, by
        rw [Bipartition.isProper_iff, bipartitionEquivFinset_symm_part1]
        rintro ⟨h1, _⟩
        exact Finset.not_nonempty_empty h1⟩
    else
      ⟨(bipartitionEquivFinset n).symm Finset.univ, by
        rw [Bipartition.isProper_iff, bipartitionEquivFinset_symm_part2, Finset.sdiff_self]
        rintro ⟨_, h2⟩
        exact Finset.not_nonempty_empty h2⟩
  left_inv := by
    rintro ⟨P, hP⟩
    by_cases h1 : P.part1 = ∅
    · simp only [h1, decide_true, ↓reduceIte]
      exact Subtype.ext (Bipartition.ext_part1 h1.symm)
    · have h1ne : P.part1.Nonempty := Finset.nonempty_iff_ne_empty.mpr h1
      have h2e : P.part2 = ∅ := by
        by_contra h2
        exact hP ((Bipartition.isProper_iff P).mpr ⟨h1ne, Finset.nonempty_iff_ne_empty.mpr h2⟩)
      have huniv : P.part1 = Finset.univ := by
        have h := P.union_eq
        rw [h2e, Finset.union_empty] at h
        exact h
      simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Subtype.ext (Bipartition.ext_part1 huniv.symm)
  right_inv b := by
    cases b
    · have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      simp [hne]
    · simp

/-- Exact count of ordered proper bipartitions of `Fin n`: for every $n \ge 1$,
$\#\{P : \mathrm{Bipartition}\ n \mid P.\mathrm{IsProper}\} = 2 \cdot S(n; 2)$. -/
theorem card_proper_bipartition {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card {P : Bipartition n // P.IsProper} = 2 * Nat.stirlingSecond n 2 := by
  have hsum :
      Fintype.card {P : Bipartition n // P.IsProper} +
          Fintype.card {P : Bipartition n // ¬ P.IsProper} =
        Fintype.card (Bipartition n) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl fun P : Bipartition n ↦ P.IsProper)
  have himproper : Fintype.card {P : Bipartition n // ¬ P.IsProper} = 2 := by
    rw [Fintype.card_congr (improperBipartitionEquivBool hn), Fintype.card_bool]
  have htot : Fintype.card (Bipartition n) = 2 ^ n := card_bipartition n
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have h : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h, Nat.pow_succ]
    ring
  rw [stirlingSecond_two_eq hn]
  rw [htot, himproper, hpow] at hsum
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  omega

/-- Scoped `DecidablePred` instance for `IsPrefixPerm`. -/
scoped instance instDecidablePredIsPrefixPerm (m ν : ℕ) :
    DecidablePred (IsPrefixPerm (m := m) ν) :=
  fun π ↦ decidable_of_iff (∀ i : Fin m, i.val < ν → (π i).val < ν) (isPrefixPerm_iff ν π).symm

private theorem isPrefixPerm_symm {m ν : ℕ} {π : Equiv.Perm (Fin m)} (hπ : IsPrefixPerm ν π) :
    IsPrefixPerm ν π.symm := by
  rw [isPrefixPerm_iff]
  intro i hi
  by_contra hge
  have h := le_apply_of_isPrefixPerm hπ (Nat.not_lt.mp hge)
  rw [π.apply_symm_apply] at h
  omega

private def splitFinEquiv {m ν : ℕ} (hν : ν ≤ m) : Fin ν ⊕ Fin (m - ν) ≃ Fin m where
  toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨ν + j.val, by omega⟩)
  invFun k := if hk : k.val < ν then Sum.inl ⟨k.val, hk⟩ else Sum.inr ⟨k.val - ν, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr j => simp [show ¬ ν + j.val < ν by omega]
  right_inv k := by
    by_cases hk : k.val < ν
    · simp [hk]
    · simp only [hk, ↓reduceDIte, Sum.elim_inr]
      exact Fin.ext (by dsimp; omega)

private theorem splitFinEquiv_symm_of_lt {m ν : ℕ} (hν : ν ≤ m) {k : Fin m} (hk : k.val < ν) :
    (splitFinEquiv hν).symm k = Sum.inl ⟨k.val, hk⟩ :=
  (splitFinEquiv hν).symm_apply_eq.mpr rfl

private theorem splitFinEquiv_symm_of_ge {m ν : ℕ} (hν : ν ≤ m) {k : Fin m} (hk : ν ≤ k.val) :
    (splitFinEquiv hν).symm k = Sum.inr ⟨k.val - ν, by omega⟩ :=
  (splitFinEquiv hν).symm_apply_eq.mpr (Fin.ext (by dsimp [splitFinEquiv]; omega))

/-- Equivalence decomposing prefix-preserving permutations `{π : Equiv.Perm (Fin m) //
IsPrefixPerm ν π}` into `Equiv.Perm (Fin ν) × Equiv.Perm (Fin (m - ν))` for $\nu \le m$. -/
def prefixPermEquiv {m ν : ℕ} (hν : ν ≤ m) :
    {π : Equiv.Perm (Fin m) // IsPrefixPerm ν π} ≃
      Equiv.Perm (Fin ν) × Equiv.Perm (Fin (m - ν)) where
  toFun π :=
    ( { toFun := fun i ↦ ⟨(π.1 ⟨i.val, by omega⟩).val, (isPrefixPerm_iff ν π.1).mp π.2 _ i.isLt⟩
        invFun := fun i ↦
          ⟨(π.1.symm ⟨i.val, by omega⟩).val,
            (isPrefixPerm_iff ν π.1.symm).mp (isPrefixPerm_symm π.2) _ i.isLt⟩
        left_inv := fun i ↦ Fin.ext (by dsimp; rw [π.1.symm_apply_apply])
        right_inv := fun i ↦ Fin.ext (by dsimp; rw [π.1.apply_symm_apply]) },
      { toFun := fun j ↦
          ⟨(π.1 ⟨ν + j.val, by omega⟩).val - ν, (by
            have hj := j.isLt
            have hπ := (π.1 ⟨ν + j.val, by omega⟩).isLt
            omega)⟩
        invFun := fun j ↦
          ⟨(π.1.symm ⟨ν + j.val, by omega⟩).val - ν, (by
            have hj := j.isLt
            have hπ := (π.1.symm ⟨ν + j.val, by omega⟩).isLt
            omega)⟩
        left_inv := fun j ↦ Fin.ext (by
          dsimp
          have hge := le_apply_of_isPrefixPerm π.2 (j := ⟨ν + j.val, by omega⟩) (by dsimp; omega)
          rw [show (⟨ν + ((π.1 ⟨ν + j.val, by omega⟩).val - ν), by omega⟩ : Fin m) =
            π.1 ⟨ν + j.val, by omega⟩ from Fin.ext (by dsimp; omega), π.1.symm_apply_apply]
          dsimp; omega)
        right_inv := fun j ↦ Fin.ext (by
          dsimp
          have hge := le_apply_of_isPrefixPerm (isPrefixPerm_symm π.2)
            (j := ⟨ν + j.val, by omega⟩) (by dsimp; omega)
          rw [show (⟨ν + ((π.1.symm ⟨ν + j.val, by omega⟩).val - ν), by omega⟩ : Fin m) =
            π.1.symm ⟨ν + j.val, by omega⟩ from Fin.ext (by dsimp; omega), π.1.apply_symm_apply]
          dsimp; omega) } )
  invFun p :=
    ⟨(splitFinEquiv hν).symm.trans ((Equiv.sumCongr p.1 p.2).trans (splitFinEquiv hν)),
      (isPrefixPerm_iff ν _).mpr fun i hi ↦ by
        rw [Equiv.trans_apply, Equiv.trans_apply, splitFinEquiv_symm_of_lt hν hi]
        simp [splitFinEquiv]⟩
  left_inv := by
    rintro ⟨π, hπ⟩
    refine Subtype.ext (Equiv.ext fun k ↦ ?_)
    by_cases hk : k.val < ν
    · rw [Equiv.trans_apply, Equiv.trans_apply, splitFinEquiv_symm_of_lt hν hk]
      simp [splitFinEquiv]
    · have hge : ν ≤ k.val := Nat.not_lt.mp hk
      have hge' : ν ≤ (π k).val := le_apply_of_isPrefixPerm hπ hge
      rw [Equiv.trans_apply, Equiv.trans_apply, splitFinEquiv_symm_of_ge hν hge,
        Equiv.sumCongr_apply, Sum.map_inr]
      apply Fin.ext
      have hval : (π ⟨ν + (k.val - ν), by omega⟩).val = (π k).val :=
        congrArg (fun t ↦ (π t).val) (Fin.ext (by dsimp; omega) :
          (⟨ν + (k.val - ν), by omega⟩ : Fin m) = k)
      dsimp [splitFinEquiv]; omega
  right_inv := by
    rintro ⟨σ₁, σ₂⟩
    refine Prod.ext (Equiv.ext fun i ↦ Fin.ext ?_) (Equiv.ext fun j ↦ Fin.ext ?_)
    · change ((splitFinEquiv hν) ((Equiv.sumCongr σ₁ σ₂)
        ((splitFinEquiv hν).symm ⟨i.val, by omega⟩))).val = (σ₁ i).val
      rw [splitFinEquiv_symm_of_lt hν i.isLt, Equiv.sumCongr_apply, Sum.map_inl]
      dsimp [splitFinEquiv]
    · change ((splitFinEquiv hν) ((Equiv.sumCongr σ₁ σ₂)
        ((splitFinEquiv hν).symm ⟨ν + j.val, by omega⟩))).val - ν = (σ₂ j).val
      rw [splitFinEquiv_symm_of_ge hν (by dsimp; omega), Equiv.sumCongr_apply, Sum.map_inr,
        show (⟨ν + j.val - ν, by omega⟩ : Fin (m - ν)) = j from Fin.ext (by dsimp; omega)]
      dsimp [splitFinEquiv]; omega

/-- Evaluation of the prefix component of `prefixPermEquiv`. -/
@[simp]
theorem prefixPermEquiv_apply_fst {m ν : ℕ} (hν : ν ≤ m)
    (π : {π : Equiv.Perm (Fin m) // IsPrefixPerm ν π}) (i : Fin ν) :
    ((prefixPermEquiv hν π).1 i).val = (π.1 ⟨i.val, by omega⟩).val := by
  unfold prefixPermEquiv
  rfl

/-- Evaluation of the suffix component of `prefixPermEquiv`. -/
@[simp]
theorem prefixPermEquiv_apply_snd {m ν : ℕ} (hν : ν ≤ m)
    (π : {π : Equiv.Perm (Fin m) // IsPrefixPerm ν π}) (j : Fin (m - ν)) :
    ((prefixPermEquiv hν π).2 j).val = (π.1 ⟨ν + j.val, by omega⟩).val - ν := by
  unfold prefixPermEquiv
  rfl

/-- Exact cardinality of prefix-preserving permutations in $S_{n-2}$ (Section IV): for
$\nu \le n - 2$, $\#\{\pi \in S_{n-2} \mid \mathrm{IsPrefixPerm}\ \nu\ \pi\} =
\nu! (n - \nu - 2)!$. -/
theorem card_prefixPerm {n ν : ℕ} (hν : ν ≤ n - 2) :
    Fintype.card {π : Equiv.Perm (Fin (n - 2)) // IsPrefixPerm ν π} =
      ν.factorial * (n - ν - 2).factorial := by
  rw [Fintype.card_congr (prefixPermEquiv hν), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Nat.sub_right_comm]

/-! ## Section 4: Binary ($q = 2$) Collapse and General Section IV Refutations -/

/-- **Binary ($q = 2$) family collapse**: for any $n \ge 4$, $k_1, k_2 \in \mathbb{N}$, bipartition
$P$, permutation $\pi$, and binary linear coefficients $(c, c_0)$, the pair $(f_P, g_P)$ over
$\mathbb{Z}_2$ coincides (up to swapping the two sequences) with a Huang et al. binary pair
$(f', g')$ using the same permutation $\pi$ and constant term $c_0$. -/
theorem rczcp_two_mem_huang_family {n : ℕ} (hn : 4 ≤ n) (k₁ k₂ : ℕ)
    (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod 2) (c₀ : ZMod 2) :
    ∃ c' : Fin (n - 1) → ZMod 2,
      (rczcpF (q := 2) hn k₁ k₂ P π c c₀ = huangGBF hn π c' c₀ ∧
        rczcpG (q := 2) hn k₁ k₂ P π c c₀ = huangCompanionGBF hn π c' c₀) ∨
      (rczcpF (q := 2) hn k₁ k₂ P π c c₀ = huangCompanionGBF hn π c' c₀ ∧
        rczcpG (q := 2) hn k₁ k₂ P π c c₀ = huangGBF hn π c' c₀) := by
  let a : Fin n → ZMod 2 := fun i ↦
    if i ∈ P.part1 then ((2 / k₁ : ℕ) : ZMod 2) else ((2 / k₂ : ℕ) : ZMod 2)
  let c' : Fin (n - 1) → ZMod 2 := fun i ↦ c i + a ⟨i.val, by omega⟩
  have hpart : ∀ x : Fin n → ZMod 2,
      ((2 / k₁ : ℕ) : ZMod 2) * (∑ i ∈ P.part1, ((x i).val : ZMod 2)) +
          ((2 / k₂ : ℕ) : ZMod 2) * (∑ j ∈ P.part2, ((x j).val : ZMod 2)) =
        ∑ i : Fin n, a i * ((x i).val : ZMod 2) := by
    intro x
    rw [Finset.mul_sum, Finset.mul_sum]
    have h1 : (∑ i ∈ P.part1, ((2 / k₁ : ℕ) : ZMod 2) * ((x i).val : ZMod 2)) =
        ∑ i ∈ P.part1, a i * ((x i).val : ZMod 2) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [a, hi]
    have h2 : (∑ j ∈ P.part2, ((2 / k₂ : ℕ) : ZMod 2) * ((x j).val : ZMod 2)) =
        ∑ j ∈ P.part2, a j * ((x j).val : ZMod 2) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hnot : j ∉ P.part1 := (P.mem_part2_iff j).mp hj
        simp [a, hnot]
    rw [h1, h2, ← Finset.sum_union P.disjoint, P.union_eq]
  have hsplit : ∀ x : Fin n → ZMod 2,
      (∑ i : Fin n, a i * ((x i).val : ZMod 2)) =
        (∑ i : Fin (n - 1), a ⟨i.val, by omega⟩ * ((x ⟨i.val, by omega⟩).val : ZMod 2)) +
          a ⟨n - 1, by omega⟩ * ((x ⟨n - 1, by omega⟩).val : ZMod 2) := by
    intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)), add_comm]
    congr 1
    refine Finset.sum_nbij'
      (fun j : Fin n ↦ (⟨j.val % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)))
      (fun i : Fin (n - 1) ↦ (⟨i.val, by omega⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩)
      (fun j hj ↦ by
        have hjne : j ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
        have hjlt : j.val < n - 1 := by
          have := j.isLt
          have : j.val ≠ n - 1 := fun h ↦ hjne (Fin.ext h)
          omega
        exact Fin.ext (Nat.mod_eq_of_lt hjlt))
      (fun i _ ↦ Fin.ext (Nat.mod_eq_of_lt i.isLt)) ?_
    intro j hj
    have hjne : j ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
    have hjlt : j.val < n - 1 := by
      have := j.isLt
      have : j.val ≠ n - 1 := fun h ↦ hjne (Fin.ext h)
      omega
    have hmod : j.val % (n - 1) = j.val := Nat.mod_eq_of_lt hjlt
    have hfin : (⟨j.val % (n - 1), by omega⟩ : Fin n) = j := Fin.ext hmod
    rw [hfin]
  have hF_eq : ∀ x : Fin n → ZMod 2,
      rczcpF (q := 2) hn k₁ k₂ P π c c₀ x =
        huangGBF hn π c' c₀ x + a ⟨n - 1, by omega⟩ * ((x ⟨n - 1, by omega⟩).val : ZMod 2) := by
    intro x
    rw [rczcpF_def, add_assoc, hpart x, hsplit x, huangGBF_def, huangGBF_def]
    have hlin : (∑ i : Fin (n - 1), c' i * ((x ⟨i.val, by omega⟩).val : ZMod 2)) =
        (∑ i : Fin (n - 1), c i * ((x ⟨i.val, by omega⟩).val : ZMod 2)) +
          ∑ i : Fin (n - 1), a ⟨i.val, by omega⟩ * ((x ⟨i.val, by omega⟩).val : ZMod 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c']; ring
    have hhalf : ((2 / 2 : ℕ) : ZMod 2) = 1 := rfl
    rw [hlin, hhalf, one_mul]
    ring
  have hG_eq : ∀ x : Fin n → ZMod 2,
      rczcpG (q := 2) hn k₁ k₂ P π c c₀ x =
        rczcpF (q := 2) hn k₁ k₂ P π c c₀ x + ((x ⟨n - 1, by omega⟩).val : ZMod 2) := by
    intro x
    rw [rczcpG_eq_rczcpF_add]
    have hhalf : ((2 / 2 : ℕ) : ZMod 2) = 1 := rfl
    rw [hhalf, one_mul]
  refine ⟨c', ?_⟩
  have hcases : a ⟨n - 1, by omega⟩ = 0 ∨ a ⟨n - 1, by omega⟩ = 1 := by
    generalize a ⟨n - 1, by omega⟩ = v
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases with h0 | h1
  · refine Or.inl ⟨?_, ?_⟩
    · ext x
      rw [hF_eq x, h0, zero_mul, add_zero]
    · ext x
      rw [hG_eq x, hF_eq x, h0, zero_mul, add_zero, huangCompanionGBF_def]
  · refine Or.inr ⟨?_, ?_⟩
    · ext x
      rw [hF_eq x, h1, one_mul, huangCompanionGBF_def]
    · ext x
      rw [hG_eq x, hF_eq x, h1, one_mul]
      have htwo : ∀ y : ZMod 2, y + y = 0 := fun y ↦ by fin_cases y <;> rfl
      rw [add_assoc, htwo, add_zero]

/-- **Refutation of Remark 3's binary sequence count** (Section IV, line 325): for $n = 5$,
$\nu = 0$, $q = 2$, any finite set $S$ of binary length-$18$ sequences generated by Algorithm 1
(across all $(k_1, k_2)$ with $\mathrm{lcm}(2, k_1, k_2) = 2$, all bipartitions $P$, all
permutations $\pi \in S_3$, and all binary coefficients $c, c_0$) satisfies $|S| \le 384$ (and
strictly less than Remark 3's claimed count $N(5, 2, P, 0) = 2880$). -/
theorem card_alg1_binary_n5_le (S : Finset (Fin 18 → ZMod 2))
    (hS : ∀ s ∈ S, ∃ (k₁ k₂ : ℕ) (P : Bipartition 5) (π : Equiv.Perm (Fin 3))
      (c : Fin 4 → ZMod 2) (c₀ : ZMod 2),
      rczcpModulus k₁ k₂ = 2 ∧
      (s = gbfTruncSeq (rczcpF (q := 2) (by decide : 4 ≤ 5) k₁ k₂ P π c c₀)
            (rczcpTruncLen 5 0) (two_mul_rczcpTruncLen_le (by decide) (by decide)) ∨
        s = gbfTruncSeq (rczcpG (q := 2) (by decide : 4 ≤ 5) k₁ k₂ P π c c₀)
            (rczcpTruncLen 5 0) (two_mul_rczcpTruncLen_le (by decide) (by decide)))) :
    S.card ≤ 384 := by
  let T := Equiv.Perm (Fin 3) × (Fin 4 → ZMod 2) × ZMod 2 × Bool
  let φ : T → (Fin 18 → ZMod 2) := fun ⟨π, c', c₀, b⟩ ↦
    if b then
      gbfTruncSeq (huangGBF (by decide : 4 ≤ 5) π c' c₀)
        (rczcpTruncLen 5 0) (two_mul_rczcpTruncLen_le (by decide) (by decide))
    else
      gbfTruncSeq (huangCompanionGBF (by decide : 4 ≤ 5) π c' c₀)
        (rczcpTruncLen 5 0) (two_mul_rczcpTruncLen_le (by decide) (by decide))
  have hsub : S ⊆ Finset.univ.image φ := by
    intro s hs
    rcases hS s hs with ⟨k₁, k₂, P, π, c, c₀, _, hsF | hsG⟩
    · rcases rczcp_two_mem_huang_family (by decide : 4 ≤ 5) k₁ k₂ P π c c₀ with
        ⟨c', ⟨hF, _⟩ | ⟨hF, _⟩⟩
      · exact Finset.mem_image.mpr ⟨(π, c', c₀, true), Finset.mem_univ _, by simp [φ, hsF, hF]⟩
      · exact Finset.mem_image.mpr ⟨(π, c', c₀, false), Finset.mem_univ _, by simp [φ, hsF, hF]⟩
    · rcases rczcp_two_mem_huang_family (by decide : 4 ≤ 5) k₁ k₂ P π c c₀ with
        ⟨c', ⟨_, hG⟩ | ⟨_, hG⟩⟩
      · exact Finset.mem_image.mpr ⟨(π, c', c₀, false), Finset.mem_univ _, by simp [φ, hsG, hG]⟩
      · exact Finset.mem_image.mpr ⟨(π, c', c₀, true), Finset.mem_univ _, by simp [φ, hsG, hG]⟩
  calc S.card
    _ ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset T).card := Finset.card_image_le
    _ = Fintype.card T := Finset.card_univ
    _ = 384 := by
      dsimp [T]
      simp [Fintype.card_prod, Fintype.card_perm, ZMod.card, Nat.factorial]

/-- **Refutation of Remark 3's binary sequence count** (Section IV): for $n = 5, \nu = 0, q = 2$,
any finite set $S$ of binary length-$18$ sequences generated by Algorithm 1 satisfies
$|S| < N(5, 2, P, 0) = 2880$. -/
theorem card_alg1_binary_n5_lt_enumFormulaAlg1 (S : Finset (Fin 18 → ZMod 2))
    (hS : ∀ s ∈ S, ∃ (k₁ k₂ : ℕ) (P : Bipartition 5) (π : Equiv.Perm (Fin 3))
      (c : Fin 4 → ZMod 2) (c₀ : ZMod 2),
      rczcpModulus k₁ k₂ = 2 ∧
      (s = gbfTruncSeq (rczcpF (q := 2) (by decide : 4 ≤ 5) k₁ k₂ P π c c₀)
            (rczcpTruncLen 5 0) (two_mul_rczcpTruncLen_le (by decide) (by decide)) ∨
        s = gbfTruncSeq (rczcpG (q := 2) (by decide : 4 ≤ 5) k₁ k₂ P π c c₀)
            (rczcpTruncLen 5 0) (two_mul_rczcpTruncLen_le (by decide) (by decide)))) :
    S.card < enumFormulaAlg1 5 2 0 := by
  have hle := card_alg1_binary_n5_le S hS
  rw [enumFormulaAlg1_remark3]
  omega

private theorem card_alg1_two_le {n : ℕ} (hn : 4 ≤ n)
    (S : Finset (Fin (2 ^ n - 2 * rczcpTruncLen n 0) → ZMod 2))
    (hS : ∀ s ∈ S, ∃ (k₁ k₂ : ℕ) (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
      (c : Fin (n - 1) → ZMod 2) (c₀ : ZMod 2),
      s = gbfTruncSeq (rczcpF (q := 2) hn k₁ k₂ P π c c₀)
            (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _)) ∨
        s = gbfTruncSeq (rczcpG (q := 2) hn k₁ k₂ P π c c₀)
            (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _))) :
    S.card ≤ (n - 2).factorial * 2 ^ (n + 1) := by
  let T := Equiv.Perm (Fin (n - 2)) × (Fin (n - 1) → ZMod 2) × ZMod 2 × Bool
  let φ : T → (Fin (2 ^ n - 2 * rczcpTruncLen n 0) → ZMod 2) := fun ⟨π, c', c₀, b⟩ ↦
    if b then
      gbfTruncSeq (huangGBF hn π c' c₀)
        (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _))
    else
      gbfTruncSeq (huangCompanionGBF hn π c' c₀)
        (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _))
  have hsub : S ⊆ Finset.univ.image φ := by
    intro s hs
    rcases hS s hs with ⟨k₁, k₂, P, π, c, c₀, hsF | hsG⟩
    · rcases rczcp_two_mem_huang_family hn k₁ k₂ P π c c₀ with ⟨c', ⟨hF, _⟩ | ⟨hF, _⟩⟩
      · exact Finset.mem_image.mpr ⟨(π, c', c₀, true), Finset.mem_univ _, by simp [φ, hsF, hF]⟩
      · exact Finset.mem_image.mpr ⟨(π, c', c₀, false), Finset.mem_univ _, by simp [φ, hsF, hF]⟩
    · rcases rczcp_two_mem_huang_family hn k₁ k₂ P π c c₀ with ⟨c', ⟨_, hG⟩ | ⟨_, hG⟩⟩
      · exact Finset.mem_image.mpr ⟨(π, c', c₀, false), Finset.mem_univ _, by simp [φ, hsG, hG]⟩
      · exact Finset.mem_image.mpr ⟨(π, c', c₀, true), Finset.mem_univ _, by simp [φ, hsG, hG]⟩
  have hpow : 2 ^ (n - 1) * (2 * 2) = 2 ^ (n + 1) := by
    have h : n + 1 = (n - 1) + 2 := by omega
    rw [h, Nat.pow_add]
  calc S.card
    _ ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset T).card := Finset.card_image_le
    _ = Fintype.card T := Finset.card_univ
    _ = (n - 2).factorial * (2 ^ (n - 1) * (2 * 2)) := by
      dsimp [T]
      simp [Fintype.card_prod, Fintype.card_perm, ZMod.card]
    _ = (n - 2).factorial * 2 ^ (n + 1) := by rw [hpow]

/-- **General refutation of Section IV Eq. (14) and Remark 3 for $q = 2$**: for every $n \ge 4$
and $\nu = 0$, any finite set $S$ of binary sequences generated by Algorithm 1 satisfies
$|S| \le (n - 2)! \cdot 2^{n+1} < N(n, 2, P, 0) = S(n; 2) \cdot (n - 2)! \cdot 2^n$. -/
theorem card_alg1_binary_lt_enumFormulaAlg1 {n : ℕ} (hn : 4 ≤ n)
    (S : Finset (Fin (2 ^ n - 2 * rczcpTruncLen n 0) → ZMod 2))
    (hS : ∀ s ∈ S, ∃ (k₁ k₂ : ℕ) (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
      (c : Fin (n - 1) → ZMod 2) (c₀ : ZMod 2),
      rczcpModulus k₁ k₂ = 2 ∧
      (s = gbfTruncSeq (rczcpF (q := 2) hn k₁ k₂ P π c c₀)
            (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _)) ∨
        s = gbfTruncSeq (rczcpG (q := 2) hn k₁ k₂ P π c c₀)
            (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _)))) :
    S.card ≤ (n - 2).factorial * 2 ^ (n + 1) ∧ S.card < enumFormulaAlg1 n 2 0 := by
  have hle := card_alg1_two_le hn S fun s hs ↦ by
    rcases hS s hs with ⟨k₁, k₂, P, π, c, c₀, _, h⟩; exact ⟨k₁, k₂, P, π, c, c₀, h⟩
  refine ⟨hle, ?_⟩
  rw [enumFormulaAlg1_def]
  have hS_ge : 7 ≤ Nat.stirlingSecond n 2 := by
    rw [stirlingSecond_two_eq (by omega)]
    have hpow : 2 ^ 3 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpos : 0 < (n - 2).factorial * 2 ^ n := Nat.mul_pos (Nat.factorial_pos _) (by positivity)
  have h2pow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
  calc S.card
    _ ≤ (n - 2).factorial * 2 ^ (n + 1) := hle
    _ = 2 * ((n - 2).factorial * 2 ^ n) := by rw [h2pow]; ring
    _ < 7 * ((n - 2).factorial * 2 ^ n) := Nat.mul_lt_mul_of_pos_right (by decide) hpos
    _ ≤ Nat.stirlingSecond n 2 * ((n - 2).factorial * 2 ^ n) := Nat.mul_le_mul_right _ hS_ge
    _ = Nat.stirlingSecond n 2 * (n - 2).factorial * 2 ^ n := by ring

private theorem card_alg1_proper_aux {n q : ℕ} (hn : 4 ≤ n) (hqpos : 0 < q) (heven : Even q)
    (k₁ k₂ : ℕ) (S : Finset (Fin (2 ^ n - 2 * rczcpTruncLen n 0) → ZMod q))
    (hS : ∀ s ∈ S, ∃ (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
      (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q),
      P.IsProper ∧
      (s = gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀)
            (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _)) ∨
        s = gbfTruncSeq (rczcpG hn k₁ k₂ P π c c₀)
            (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _)))) :
    S.card ≤ 2 * Nat.stirlingSecond n 2 * (n - 2).factorial * 2 ^ (n + 1) ∧
      S.card < enumFormulaAlg1 n q 0 := by
  have hq_cases : q = 2 ∨ 4 ≤ q := by
    rcases heven with ⟨m, rfl⟩
    omega
  rcases hq_cases with rfl | hq4
  · have hle2 : S.card ≤ (n - 2).factorial * 2 ^ (n + 1) :=
      card_alg1_two_le hn S fun s hs ↦ by
        rcases hS s hs with ⟨P, π, c, c₀, _, h⟩
        exact ⟨k₁, k₂, P, π, c, c₀, h⟩
    have hS_ge : 7 ≤ Nat.stirlingSecond n 2 := by
      rw [stirlingSecond_two_eq (by omega)]
      have hpow : 2 ^ 3 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hS_pos : 1 ≤ 2 * Nat.stirlingSecond n 2 := by omega
    have hle : S.card ≤ 2 * Nat.stirlingSecond n 2 * (n - 2).factorial * 2 ^ (n + 1) := by
      calc S.card
        _ ≤ 1 * ((n - 2).factorial * 2 ^ (n + 1)) := by rw [one_mul]; exact hle2
        _ ≤ (2 * Nat.stirlingSecond n 2) * ((n - 2).factorial * 2 ^ (n + 1)) :=
          Nat.mul_le_mul_right _ hS_pos
        _ = 2 * Nat.stirlingSecond n 2 * (n - 2).factorial * 2 ^ (n + 1) := by ring
    refine ⟨hle, ?_⟩
    rw [enumFormulaAlg1_def]
    have hpos : 0 < (n - 2).factorial * 2 ^ n :=
      Nat.mul_pos (Nat.factorial_pos _) (by positivity)
    have h2pow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
    calc S.card
      _ ≤ (n - 2).factorial * 2 ^ (n + 1) := hle2
      _ = 2 * ((n - 2).factorial * 2 ^ n) := by rw [h2pow]; ring
      _ < 7 * ((n - 2).factorial * 2 ^ n) := Nat.mul_lt_mul_of_pos_right (by decide) hpos
      _ ≤ Nat.stirlingSecond n 2 * ((n - 2).factorial * 2 ^ n) :=
        Nat.mul_le_mul_right _ hS_ge
      _ = Nat.stirlingSecond n 2 * (n - 2).factorial * 2 ^ n := by ring
  · let T := {P : Bipartition n // P.IsProper} × Equiv.Perm (Fin (n - 2)) ×
      (Fin (n - 1) → ZMod 2) × ZMod 2 × Bool
    let φ : T → (Fin (2 ^ n - 2 * rczcpTruncLen n 0) → ZMod q) := fun ⟨P, π, b, b₀, side⟩ ↦
      let c : Fin (n - 1) → ZMod q := fun i ↦ ((b i).val : ZMod q)
      let c₀ : ZMod q := ((b₀.val : ℕ) : ZMod q)
      if side then
        gbfTruncSeq (rczcpF hn k₁ k₂ P.1 π c c₀)
          (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _))
      else
        gbfTruncSeq (rczcpG hn k₁ k₂ P.1 π c c₀)
          (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _))
    have hsub : S ⊆ Finset.univ.image φ := by
      intro s hs
      rcases hS s hs with ⟨P, π, c, c₀, hP, hsFG⟩
      let b : Fin (n - 1) → ZMod 2 := fun i ↦ ((c i).val : ZMod 2)
      let b₀ : ZMod 2 := ((c₀.val : ℕ) : ZMod 2)
      let c' : Fin (n - 1) → ZMod q := fun i ↦ ((b i).val : ZMod q)
      let c₀' : ZMod q := ((b₀.val : ℕ) : ZMod q)
      have hc : ∀ i : Fin (n - 1), (c i).val % 2 = (c' i).val % 2 := fun i ↦ by
        have hlt : (b i).val < q := lt_of_lt_of_le (ZMod.val_lt (b i)) (by omega)
        dsimp only [c']
        rw [ZMod.val_natCast_of_lt hlt]
        dsimp only [b]
        rw [ZMod.val_natCast, Nat.mod_mod]
      have hc₀ : c₀.val % 2 = c₀'.val % 2 := by
        have hlt : b₀.val < q := lt_of_lt_of_le (ZMod.val_lt b₀) (by omega)
        dsimp only [c₀']
        rw [ZMod.val_natCast_of_lt hlt]
        dsimp only [b₀]
        rw [ZMod.val_natCast, Nat.mod_mod]
      rcases hsFG with hsF | hsG
      · have hF := rczcpF_eq_of_mod_two_eq hn heven k₁ k₂ P π hc hc₀
        refine Finset.mem_image.mpr ⟨(⟨P, hP⟩, π, b, b₀, true), Finset.mem_univ _, ?_⟩
        simp [φ, c', c₀', hsF, hF]
      · have hG := rczcpG_eq_of_mod_two_eq hn heven k₁ k₂ P π hc hc₀
        refine Finset.mem_image.mpr ⟨(⟨P, hP⟩, π, b, b₀, false), Finset.mem_univ _, ?_⟩
        simp [φ, c', c₀', hsG, hG]
    have hpow : 2 ^ (n - 1) * (2 * 2) = 2 ^ (n + 1) := by
      have h : n + 1 = (n - 1) + 2 := by omega
      rw [h, Nat.pow_add]
    have hle : S.card ≤ 2 * Nat.stirlingSecond n 2 * (n - 2).factorial * 2 ^ (n + 1) := by
      calc S.card
        _ ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset T).card := Finset.card_image_le
        _ = Fintype.card T := Finset.card_univ
        _ = Fintype.card {P : Bipartition n // P.IsProper} *
              ((n - 2).factorial * (2 ^ (n - 1) * (2 * 2))) := by
          dsimp [T]
          simp [Fintype.card_prod, Fintype.card_perm, ZMod.card]
        _ = (2 * Nat.stirlingSecond n 2) * ((n - 2).factorial * 2 ^ (n + 1)) := by
          rw [card_proper_bipartition (by omega), hpow]
        _ = 2 * Nat.stirlingSecond n 2 * (n - 2).factorial * 2 ^ (n + 1) := by ring
    refine ⟨hle, ?_⟩
    rw [enumFormulaAlg1_def]
    have hS_pos : 0 < Nat.stirlingSecond n 2 := pos_stirlingSecond_two (by omega)
    have hfac_pos : 0 < (n - 2).factorial := Nat.factorial_pos _
    have hcoef_pos : 0 < Nat.stirlingSecond n 2 * (n - 2).factorial :=
      Nat.mul_pos hS_pos hfac_pos
    have h2pow_eq : 2 * (2 * 2 ^ n) = 2 ^ (n + 2) := by
      have h : n + 2 = n + 1 + 1 := by omega
      rw [h, Nat.pow_succ', Nat.pow_succ']
    have h4pow_eq : 4 ^ n = 2 ^ (2 * n) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul]
    have hlt_pow : 2 ^ (n + 2) < 4 ^ n := by
      rw [h4pow_eq]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hle_qpow : 4 ^ n ≤ q ^ n := Nat.pow_le_pow_left hq4 n
    calc S.card
      _ ≤ 2 * Nat.stirlingSecond n 2 * (n - 2).factorial * 2 ^ (n + 1) := hle
      _ = Nat.stirlingSecond n 2 * (n - 2).factorial * (2 * (2 * 2 ^ n)) := by
        rw [Nat.pow_succ']
        ring
      _ = Nat.stirlingSecond n 2 * (n - 2).factorial * 2 ^ (n + 2) := by rw [h2pow_eq]
      _ < Nat.stirlingSecond n 2 * (n - 2).factorial * 4 ^ n :=
        Nat.mul_lt_mul_of_pos_left hlt_pow hcoef_pos
      _ ≤ Nat.stirlingSecond n 2 * (n - 2).factorial * q ^ n :=
        Nat.mul_le_mul_left _ hle_qpow

/-- **General refutation of Section IV Eq. (14) for all even moduli $q = \mathrm{lcm}(2, k_1, k_2)$
and proper bipartitions**: for every $n \ge 4$, $k_1, k_2 > 0$, and $\nu = 0$, any finite set $S$
of sequences generated by Algorithm 1 using proper bipartitions satisfies
$|S| \le 2 \cdot S(n; 2) \cdot (n - 2)! \cdot 2^{n+1} < N(n, q, P, 0)$. -/
theorem card_alg1_proper_lt_enumFormulaAlg1 {n k₁ k₂ : ℕ} (hn : 4 ≤ n)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (S : Finset (Fin (2 ^ n - 2 * rczcpTruncLen n 0) → ZMod (rczcpModulus k₁ k₂)))
    (hS : ∀ s ∈ S, ∃ (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
      (c : Fin (n - 1) → ZMod (rczcpModulus k₁ k₂)) (c₀ : ZMod (rczcpModulus k₁ k₂)),
      P.IsProper ∧
      (s = gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀)
            (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _)) ∨
        s = gbfTruncSeq (rczcpG hn k₁ k₂ P π c c₀)
            (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _)))) :
    S.card ≤ 2 * Nat.stirlingSecond n 2 * (n - 2).factorial * 2 ^ (n + 1) ∧
      S.card < enumFormulaAlg1 n (rczcpModulus k₁ k₂) 0 :=
  card_alg1_proper_aux hn (rczcpModulus_pos hk₁ hk₂) (even_rczcpModulus k₁ k₂) k₁ k₂ S hS

/-- **Negated-cardinality refutation of Section IV Eq. (14) and Remark 3 for $q = 2$**: for
every $n \ge 4$ and $\nu = 0$, no finite set $S$ of binary sequences generated by Algorithm 1
has cardinality equal to $N(n, 2, P, 0)$. -/
theorem not_card_alg1_binary_eq_enumFormulaAlg1 {n : ℕ} (hn : 4 ≤ n)
    (S : Finset (Fin (2 ^ n - 2 * rczcpTruncLen n 0) → ZMod 2))
    (hS : ∀ s ∈ S, ∃ (k₁ k₂ : ℕ) (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
      (c : Fin (n - 1) → ZMod 2) (c₀ : ZMod 2),
      rczcpModulus k₁ k₂ = 2 ∧
      (s = gbfTruncSeq (rczcpF (q := 2) hn k₁ k₂ P π c c₀)
            (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _)) ∨
        s = gbfTruncSeq (rczcpG (q := 2) hn k₁ k₂ P π c c₀)
            (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _)))) :
    ¬ S.card = enumFormulaAlg1 n 2 0 :=
  Nat.ne_of_lt (card_alg1_binary_lt_enumFormulaAlg1 hn S hS).2

/-- **Negated-cardinality refutation of Section IV Eq. (14) for all even canonical moduli**:
for every $n \ge 4$, $k_1, k_2 > 0$, and $\nu = 0$, no finite set $S$ of sequences generated by
Algorithm 1 using proper bipartitions has cardinality equal to $N(n, q, P, 0)$. -/
theorem not_card_alg1_eq_enumFormulaAlg1 {n k₁ k₂ : ℕ} (hn : 4 ≤ n)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (S : Finset (Fin (2 ^ n - 2 * rczcpTruncLen n 0) → ZMod (rczcpModulus k₁ k₂)))
    (hS : ∀ s ∈ S, ∃ (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
      (c : Fin (n - 1) → ZMod (rczcpModulus k₁ k₂)) (c₀ : ZMod (rczcpModulus k₁ k₂)),
      P.IsProper ∧
      (s = gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀)
            (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _)) ∨
        s = gbfTruncSeq (rczcpG hn k₁ k₂ P π c c₀)
            (rczcpTruncLen n 0) (two_mul_rczcpTruncLen_le hn (Nat.zero_le _)))) :
    ¬ S.card = enumFormulaAlg1 n (rczcpModulus k₁ k₂) 0 :=
  Nat.ne_of_lt (card_alg1_proper_lt_enumFormulaAlg1 hn hk₁ hk₂ S hS).2

/-- **Negated-universal refutation of unqualified Remark 2**: under all Algorithm 1 hypotheses
(including `IsPrefixPerm ν π` and unordered-partition distinctness `P ≠ P'` and
`P.part1 ≠ P'.part2`), distinct proper partitions can still yield the exact same RCZCP pair. -/
theorem not_forall_gbfTruncSeq_ne_of_bipartition_ne :
    ¬ ∀ (n : ℕ) (hn : 4 ≤ n) (k₁ k₂ : ℕ), 0 < k₁ → 0 < k₂ →
      ∀ (P P' : Bipartition n), P.IsProper → P'.IsProper → P ≠ P' → P.part1 ≠ P'.part2 →
      ∀ (ν : ℕ) (hν : ν ≤ n - 3) (π : Equiv.Perm (Fin (n - 2))), IsPrefixPerm ν π →
      ∀ (c : Fin (n - 1) → ZMod (rczcpModulus k₁ k₂)) (c₀ : ZMod (rczcpModulus k₁ k₂)),
      (gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν) (two_mul_rczcpTruncLen_le hn hν),
       gbfTruncSeq (rczcpG hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν) (two_mul_rczcpTruncLen_le hn hν))
      ≠ (gbfTruncSeq (rczcpF hn k₁ k₂ P' π c c₀) (rczcpTruncLen n ν)
          (two_mul_rczcpTruncLen_le hn hν),
        gbfTruncSeq (rczcpG hn k₁ k₂ P' π c c₀) (rczcpTruncLen n ν)
          (two_mul_rczcpTruncLen_le hn hν)) := by
  intro hall
  let P : Bipartition 4 := ⟨{0}, {1, 2, 3}, by decide, by decide⟩
  let P' : Bipartition 4 := ⟨{1}, {0, 2, 3}, by decide, by decide⟩
  have hne : P ≠ P' := fun h ↦ absurd (by decide : (0 : Fin 4) ∈ P.part1) (by rw [h]; decide)
  exact hall 4 (by decide) 1 1 (by decide) (by decide) P P'
    (by rw [Bipartition.isProper_iff]; decide) (by rw [Bipartition.isProper_iff]; decide)
    hne (by decide) 0 (by decide) 1 (isPrefixPerm_zero 1) 0 0
    (Prod.ext (gbfTruncSeq_rczcpF_eq_of_k1_eq_k2 (by decide) (by decide) 1 P P' 1 0 0)
      (gbfTruncSeq_rczcpG_eq_of_k1_eq_k2 (by decide) (by decide) 1 P P' 1 0 0))

end Papers.arxiv_2308_06687
