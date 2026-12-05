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

public import Papers.arxiv_2308_06687.Pairing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Construction of Root Cross $Z$-Complementary Pairs (`arXiv:2308.06687v1`)

This module formalizes Lemma 1 (Section II-B), Algorithm 1 (Section III-A), maximum ZCZ width and
asymptotic $\mathrm{CZC}_{\mathrm{ratio}} \to 2/3$, a non-vacuity witness for Definition 3
(`IsPerfectCZCP`), the Section III-B special case $k_1 = k_2 = 1$, Appendix Lemma 2 with its
orbit-invariance repair and counterexample, and Table I realizability from Shibsankar Das, Adrish
Banerjee, and Zilong Liu, *"Root Cross $Z$-Complementary Pairs with Large ZCZ Width"*
(`arXiv:2308.06687v1`), under standard Lean axioms on canonical `InformationTheory` carriers.

## Main declarations

* `Papers.arxiv_2308_06687.huang_lemma_isCrossZComplementaryPair`,
  `Papers.arxiv_2308_06687.huang_lemma_isCrossZComplementaryPair_of_zero_or_image`,
  `Papers.arxiv_2308_06687.huang_lemma_isCrossZComplementaryPair_seqLen`: Section II-B,
  Lemma 1.
* `Papers.arxiv_2308_06687.rczcpF_eq_genRCZCPF`,
  `Papers.arxiv_2308_06687.rczcpG_eq_genRCZCPG`,
  `Papers.arxiv_2308_06687.psiQ_gbfSeq_rczcpF`,
  `Papers.arxiv_2308_06687.psiQ_gbfSeq_rczcpG`,
  `Papers.arxiv_2308_06687.rczcp_algorithm1_isCrossZComplementaryPair`,
  `Papers.arxiv_2308_06687.rczcp_algorithm1_isCrossZComplementaryPair_modulus`,
  `Papers.arxiv_2308_06687.rczcp_algorithm1_isCrossZComplementaryPair_seqLen`,
  `Papers.arxiv_2308_06687.rczcp_algorithm1_isCrossZComplementaryPair_of_zero_or_image`,
  `Papers.arxiv_2308_06687.rczcp_algorithm1_isCrossZComplementaryPair_modulus_of_zero_or_image`:
  Section III-A, Algorithm 1.
* `Papers.arxiv_2308_06687.rczcpZCZWidth_le_max`,
  `Papers.arxiv_2308_06687.rczcpZCZWidth_eq_max`,
  `Papers.arxiv_2308_06687.zczMax_rczcpSeqLen_max`,
  `Papers.arxiv_2308_06687.czcRatio_rczcpSeqLen_max`,
  `Papers.arxiv_2308_06687.czcRatio_rczcpSeqLen_max_lt`,
  `Papers.arxiv_2308_06687.tendsto_czcRatio_rczcpSeqLen_max`: maximum ZCZ width and asymptotic
  $\mathrm{CZC}_{\mathrm{ratio}} \to 2/3$.
* `Papers.arxiv_2308_06687.isPerfectCZCP_len4`,
  `Papers.arxiv_2308_06687.exists_isPerfectCZCP`: non-vacuity of Definition 3 (`IsPerfectCZCP`).
* `Papers.arxiv_2308_06687.rczcpModulus_one_one`,
  `Papers.arxiv_2308_06687.rczcpF_one_one_eq_huangGBF`,
  `Papers.arxiv_2308_06687.rczcpG_one_one_eq_huangCompanionGBF`,
  `Papers.arxiv_2308_06687.psiQ_rczcpF_one_one`,
  `Papers.arxiv_2308_06687.psiQ_rczcpG_one_one`,
  `Papers.arxiv_2308_06687.gbfTruncSeq_rczcpF_one_one`,
  `Papers.arxiv_2308_06687.gbfTruncSeq_rczcpG_one_one`: Section III-B special case
  $k_1 = k_2 = 1$.
* `Papers.arxiv_2308_06687.rootPhaseDiff`,
  `Papers.arxiv_2308_06687.rootPhaseDiff_eq_of_bitDiff_eq`,
  `Papers.arxiv_2308_06687.aacf_sum_rczcp_eq_on_zcz`,
  `Papers.arxiv_2308_06687.accf_sum_rczcp_eq_on_zcz`,
  `Papers.arxiv_2308_06687.lemma2CounterexamplePart`,
  `Papers.arxiv_2308_06687.not_forall_rootPhaseDiff_const_example1`: Appendix Lemma 2, ZCZ
  identities, and counterexample to global constancy.
* `Papers.arxiv_2308_06687.table1_rczcp_realizable`: realizability of every `RCZCPs` entry in
  Table I.

## Source correspondence

* Section II-B, Lemma 1 (`\label{Huang:Lemma:CZCP}`, Eq. `\label{Huang:equ:CZCP}`) ->
  `huangGBF_eq_genRCZCPF`, `huangCompanionGBF_eq_genRCZCPG`,
  `huang_lemma_isCrossZComplementaryPair`,
  `huang_lemma_isCrossZComplementaryPair_of_zero_or_image`,
  `huang_lemma_isCrossZComplementaryPair_seqLen`
* Section III-A, Algorithm 1 (`\label{th:1:rczcp}`, Steps 1–7) -> `rczcpF_eq_genRCZCPF`,
  `rczcpG_eq_genRCZCPG`, `psiQ_gbfSeq_rczcpF`, `psiQ_gbfSeq_rczcpG`,
  `rczcp_algorithm1_isCrossZComplementaryPair`,
  `rczcp_algorithm1_isCrossZComplementaryPair_modulus`,
  `rczcp_algorithm1_isCrossZComplementaryPair_seqLen`,
  `rczcp_algorithm1_isCrossZComplementaryPair_of_zero_or_image`,
  `rczcp_algorithm1_isCrossZComplementaryPair_modulus_of_zero_or_image`
* Section III-A, lines 232–233 -> `rczcpZCZWidth_le_max`, `apply_last_of_isPrefixPerm`,
  `rczcpZCZWidth_eq_max`, `zczMax_rczcpSeqLen_max`, `czcRatio_rczcpSeqLen_max`,
  `czcRatio_rczcpSeqLen_max_lt`, `tendsto_czcRatio_rczcpSeqLen_max`
* Section II-A, Definition 3 -> `isPerfectCZCP_len4`,
  `exists_isPerfectCZCP`
* Section III-B, Eq. `\label{cons:seq:alg:2:special}` -> `rczcpModulus_one_one`,
  `rczcpF_one_one_eq_huangGBF`, `rczcpG_one_one_eq_huangCompanionGBF`, `psiQ_rczcpF_one_one`,
  `psiQ_rczcpG_one_one`, `gbfTruncSeq_rczcpF_one_one`, `gbfTruncSeq_rczcpG_one_one`
* Appendix Lemma 2 (`\label{lemm:th:1}`, Eqs. `\label{identity:alg:2}`) -> `rootPhaseDiff`,
  `rootPhaseDiff_eq_of_bitDiff_eq`, `aacf_sum_rczcp_eq_on_zcz`, `accf_sum_rczcp_eq_on_zcz`,
  `lemma2CounterexamplePart`, `not_forall_rootPhaseDiff_const_example1`
* Section IV, Table I -> `table1_rczcp_realizable`
-/

public section

namespace Papers.arxiv_2308_06687

open PaperLib.InformationTheory

/-! ## Section 1: Lemma 1 -/

/-- Extension of a length-$(n - 1)$ coefficient vector $c : \mathrm{Fin}\ (n - 1) \to \mathbb{Z}_q$
to $\mathrm{Fin}\ n \to \mathbb{Z}_q$ by padding the last coordinate $n - 1$ with $0$. -/
def huangLinearCoeff {n q : ℕ} (c : Fin (n - 1) → ZMod q) (i : Fin n) : ZMod q :=
  if h : i.val < n - 1 then c ⟨i.val, h⟩ else 0

/-- Evaluation of `huangLinearCoeff`. -/
@[simp, grind =]
theorem huangLinearCoeff_apply {n q : ℕ} (c : Fin (n - 1) → ZMod q) (i : Fin n) :
    huangLinearCoeff c i = if h : i.val < n - 1 then c ⟨i.val, h⟩ else 0 := by rfl

private theorem sum_fin_pred_eq_sum_huangLinearCoeff {n q : ℕ} (hn : 4 ≤ n)
    (c : Fin (n - 1) → ZMod q) (x : Fin n → ZMod 2) :
    (∑ i : Fin (n - 1), c i * ((x ⟨i.val, by omega⟩).val : ZMod q)) =
      ∑ i : Fin n, huangLinearCoeff c i * ((x i).val : ZMod q) := by
  have hfilter :
      (∑ i : Fin n, huangLinearCoeff c i * ((x i).val : ZMod q)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - 1),
          huangLinearCoeff c i * ((x i).val : ZMod q) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [huangLinearCoeff_apply]
    split_ifs <;> [rfl; rw [zero_mul]]
  rw [hfilter]
  refine Finset.sum_nbij' (fun i : Fin (n - 1) ↦ (⟨i.val, by omega⟩ : Fin n))
    (fun i : Fin n ↦ (⟨i.val % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)))
    (fun i _ ↦ by simp [i.isLt]) (fun _ _ ↦ Finset.mem_univ _)
    (fun i _ ↦ Fin.ext (Nat.mod_eq_of_lt i.isLt))
    (fun i hi ↦ Fin.ext (Nat.mod_eq_of_lt (Finset.mem_filter.mp hi).2)) ?_
  intro i _; rw [huangLinearCoeff_apply]; dsimp
  split_ifs with h <;> [rfl; exact absurd i.isLt h]

/-- At $q = 2$, `huangGBF` coincides with `genRCZCPF` with linear coefficients
`huangLinearCoeff c`. -/
theorem huangGBF_eq_genRCZCPF {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod 2) (c₀ : ZMod 2) :
    huangGBF hn π c c₀ = genRCZCPF hn 2 π (huangLinearCoeff c) c₀ := by
  ext x
  rw [huangGBF_def, genRCZCPF_apply, huangQuadMod_two_eq,
    sum_fin_pred_eq_sum_huangLinearCoeff hn c x, ZMod.natCast_zmod_val]
  have h1 : ((2 / 2 : ℕ) : ZMod 2) = 1 := rfl
  rw [h1, one_mul]

/-- At $q = 2$, `huangCompanionGBF` coincides with `genRCZCPG` with linear coefficients
`huangLinearCoeff c`. -/
theorem huangCompanionGBF_eq_genRCZCPG {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod 2) (c₀ : ZMod 2) :
    huangCompanionGBF hn π c c₀ = genRCZCPG hn 2 π (huangLinearCoeff c) c₀ := by
  ext x
  rw [huangCompanionGBF_def, genRCZCPG_apply, huangGBF_eq_genRCZCPF]
  have h1 : ((2 / 2 : ℕ) : ZMod 2) = 1 := rfl
  rw [h1, one_mul]

/-- Lemma 1 (`\label{Huang:Lemma:CZCP}`, Section II-B, Eq. `\label{Huang:equ:CZCP}`): for any
$n \ge 4$, $\nu \le n - 3$, prefix-preserving permutation $\pi$ of $\{1, \dots, n - 2\}$, and
$c_k, c_0 \in \mathbb{Z}_2$, the truncated binary sequence pair
$(\mathbf{f}^{(L)}, (\mathbf{f} + \mathbf{x}_n)^{(L)})$ with $L = 2^{n-2} - 2^\nu$ forms a binary
$(2^{n-1} + 2^{\nu+1}, 2^{\pi(\nu+1)-1} + 2^\nu - 1)$-CZCP. -/
theorem huang_lemma_isCrossZComplementaryPair {n : ℕ} (hn : 4 ≤ n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2))) (hπ : IsPrefixPerm ν π)
    (c : Fin (n - 1) → ZMod 2) (c₀ : ZMod 2) :
    IsCrossZComplementaryPair (2 ^ n - 2 * rczcpTruncLen n ν) (rczcpZCZWidth hn ν hν π)
      (psiQ (by decide : 0 < 2) (gbfTruncSeq (huangGBF hn π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν)))
      (psiQ (by decide : 0 < 2) (gbfTruncSeq (huangCompanionGBF hn π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν))) := by
  rw [huangGBF_eq_genRCZCPF, huangCompanionGBF_eq_genRCZCPG]
  exact isCrossZComplementaryPair_genRCZCP hn (by decide) (by decide) ν hν π hπ
    (huangLinearCoeff c) c₀

/-- Lemma 1 stated with the explicit disjunctive prefix condition
$\nu = 0 \lor \{\pi(1), \dots, \pi(\nu)\} = \{1, \dots, \nu\}$. -/
theorem huang_lemma_isCrossZComplementaryPair_of_zero_or_image {n : ℕ} (hn : 4 ≤ n) (ν : ℕ)
    (hν : ν ≤ n - 3) (π : Equiv.Perm (Fin (n - 2)))
    (hπ : ν = 0 ∨
      Finset.image π (Finset.univ.filter fun i : Fin (n - 2) ↦ i.val < ν) =
        Finset.univ.filter fun i : Fin (n - 2) ↦ i.val < ν)
    (c : Fin (n - 1) → ZMod 2) (c₀ : ZMod 2) :
    IsCrossZComplementaryPair (2 ^ n - 2 * rczcpTruncLen n ν) (rczcpZCZWidth hn ν hν π)
      (psiQ (by decide : 0 < 2) (gbfTruncSeq (huangGBF hn π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν)))
      (psiQ (by decide : 0 < 2) (gbfTruncSeq (huangCompanionGBF hn π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν))) := by
  rcases hπ with rfl | himg
  · exact huang_lemma_isCrossZComplementaryPair hn 0 hν π (isPrefixPerm_zero π) c c₀
  · exact huang_lemma_isCrossZComplementaryPair hn ν hν π
      ((isPrefixPerm_iff_image_eq ν π).mpr himg) c c₀

/-- Lemma 1 with the sequence length explicitly transported to
$N = \mathrm{rczcpSeqLen}\ n\ \nu = 2^{n-1} + 2^{\nu+1}$ via
`two_pow_sub_two_mul_rczcpTruncLen`. -/
theorem huang_lemma_isCrossZComplementaryPair_seqLen {n : ℕ} (hn : 4 ≤ n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2))) (hπ : IsPrefixPerm ν π)
    (c : Fin (n - 1) → ZMod 2) (c₀ : ZMod 2) :
    IsCrossZComplementaryPair (rczcpSeqLen n ν) (rczcpZCZWidth hn ν hν π)
      (psiQ (by decide : 0 < 2)
        (gbfTruncSeq (huangGBF hn π c c₀) (rczcpTruncLen n ν)
            (two_mul_rczcpTruncLen_le hn hν) ∘
          Fin.cast (two_pow_sub_two_mul_rczcpTruncLen hn hν).symm))
      (psiQ (by decide : 0 < 2)
        (gbfTruncSeq (huangCompanionGBF hn π c c₀) (rczcpTruncLen n ν)
            (two_mul_rczcpTruncLen_le hn hν) ∘
          Fin.cast (two_pow_sub_two_mul_rczcpTruncLen hn hν).symm)) := by
  rw [isCrossZComplementaryPair_def]
  have hbase := (isCrossZComplementaryPair_def _ _ _ _).mp
    (huang_lemma_isCrossZComplementaryPair hn ν hν π hπ c c₀)
  refine (isCrossZComplementarySet_congr rfl (two_pow_sub_two_mul_rczcpTruncLen hn hν) rfl
    ?_).mp hbase
  intro i j
  fin_cases i
  · change psiQ _ _ j = psiQ _ _ _
    rw [psiQ_apply, psiQ_apply]; rfl
  · change psiQ _ _ j = psiQ _ _ _
    rw [psiQ_apply, psiQ_apply]; rfl

/-! ## Section 2: Algorithm 1 (`\label{th:1:rczcp}`, Steps 1–7) -/

/-- Combined linear coefficient vector $d \in \mathbb{Z}_q^n$ of Algorithm 1 (`rczcpF`, `rczcpG`),
summing the scaled linear coefficients $\frac{q}{2} c_i$ with the two partition root weights
$\frac{q}{k_1} \mathbf{1}_{R_{k_1}}(i)$ and $\frac{q}{k_2} \mathbf{1}_{R_{k_2}}(i)$. -/
def rczcpLinearCoeff {n q : ℕ} (k₁ k₂ : ℕ) (P : Bipartition n)
    (c : Fin (n - 1) → ZMod q) (i : Fin n) : ZMod q :=
  ((q / 2 : ℕ) : ZMod q) * huangLinearCoeff c i +
    (if i ∈ P.part1 then ((q / k₁ : ℕ) : ZMod q) else 0) +
    (if i ∈ P.part2 then ((q / k₂ : ℕ) : ZMod q) else 0)

/-- Evaluation of `rczcpLinearCoeff`. -/
@[simp, grind =]
theorem rczcpLinearCoeff_apply {n q : ℕ} (k₁ k₂ : ℕ) (P : Bipartition n)
    (c : Fin (n - 1) → ZMod q) (i : Fin n) :
    rczcpLinearCoeff k₁ k₂ P c i =
      ((q / 2 : ℕ) : ZMod q) * huangLinearCoeff c i +
        (if i ∈ P.part1 then ((q / k₁ : ℕ) : ZMod q) else 0) +
        (if i ∈ P.part2 then ((q / k₂ : ℕ) : ZMod q) else 0) := by rfl

private theorem mul_sum_part_eq_sum_ite {n q : ℕ} (s : Finset (Fin n)) (w : ZMod q)
    (x : Fin n → ZMod 2) :
    w * (∑ i ∈ s, ((x i).val : ZMod q)) =
      ∑ i : Fin n, (if i ∈ s then w else 0) * ((x i).val : ZMod q) := by
  have hs : s = Finset.univ.filter (fun i : Fin n ↦ i ∈ s) := by ext i; simp
  conv_lhs => rw [hs, Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring

/-- For any even modulus $q$, the first constructed GBF `rczcpF` of Algorithm 1 is an instance of
`genRCZCPF` (using `half_mul_huangQuadMod_eq` to reduce the scaled quadratic core modulo $2$). -/
theorem rczcpF_eq_genRCZCPF {n q : ℕ} (hn : 4 ≤ n) (heven : Even q) (k₁ k₂ : ℕ)
    (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2))) (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) :
    rczcpF hn k₁ k₂ P π c c₀ =
      genRCZCPF hn q π (rczcpLinearCoeff k₁ k₂ P c) (((q / 2 : ℕ) : ZMod q) * c₀) := by
  ext x
  rw [rczcpF_def, huangGBF_def, genRCZCPF_apply, sum_fin_pred_eq_sum_huangLinearCoeff hn c x]
  have hquad := half_mul_huangQuadMod_eq (q := q) hn heven π x
  have hlin :
      ((q / 2 : ℕ) : ZMod q) * (∑ i : Fin n, huangLinearCoeff c i * ((x i).val : ZMod q)) +
        ((q / k₁ : ℕ) : ZMod q) * (∑ i ∈ P.part1, ((x i).val : ZMod q)) +
        ((q / k₂ : ℕ) : ZMod q) * (∑ j ∈ P.part2, ((x j).val : ZMod q)) =
        ∑ i : Fin n, rczcpLinearCoeff k₁ k₂ P c i * ((x i).val : ZMod q) := by
    rw [Finset.mul_sum, mul_sum_part_eq_sum_ite P.part1, mul_sum_part_eq_sum_ite P.part2,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [rczcpLinearCoeff_apply]; ring
  linear_combination hquad + hlin

/-- For any even modulus $q$, the second constructed GBF `rczcpG` of Algorithm 1 is an instance of
`genRCZCPG`. -/
theorem rczcpG_eq_genRCZCPG {n q : ℕ} (hn : 4 ≤ n) (heven : Even q) (k₁ k₂ : ℕ)
    (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2))) (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) :
    rczcpG hn k₁ k₂ P π c c₀ =
      genRCZCPG hn q π (rczcpLinearCoeff k₁ k₂ P c) (((q / 2 : ℕ) : ZMod q) * c₀) := by
  ext x
  rw [rczcpG_eq_rczcpF_add, genRCZCPG_apply, rczcpF_eq_genRCZCPF hn heven]

private theorem rootOfUnity_part_sum {n q k : ℕ} (hq : 0 < q) (hk : 0 < k) (hdvd : k ∣ q)
    (s : Finset (Fin n)) (x : Fin n → ZMod 2) :
    rootOfUnity q hq (((q / k : ℕ) : ZMod q) * (∑ i ∈ s, ((x i).val : ZMod q))) =
      (rootOfUnity k hk 1) ^ (∑ i ∈ s, (x i).val) := by
  set m : ℕ := ∑ i ∈ s, (x i).val
  have hcast : (∑ i ∈ s, ((x i).val : ZMod q)) = ((m : ℤ) : ZMod q) := by
    simp [m]
  rw [hcast, rootOfUnity_mul_div hk hq hdvd (m : ℤ), Int.cast_natCast,
    ← mul_one (m : ZMod k), rootOfUnity_natCast_mul hk m 1]

/-- Algorithm 1, Step 5 complex phase factorization for $\psi_q(\mathbf{f}_P)$:
$$\psi_q(\mathbf{f}_P)_{idx} = \omega_q^{\frac{q}{2} f(\mathbf{u}_{idx})}
  \alpha_1^{\sum_{i \in R_{k_1}} u_{idx,i}} \alpha_2^{\sum_{j \in R_{k_2}} u_{idx,j}}$$
where $\alpha_1 = \omega_{k_1} = \mathrm{rootOfUnity}\ k_1\ h_{k_1}\ 1$ and
$\alpha_2 = \omega_{k_2} = \mathrm{rootOfUnity}\ k_2\ h_{k_2}\ 1$. -/
theorem psiQ_gbfSeq_rczcpF {n q k₁ k₂ : ℕ} (hn : 4 ≤ n) (hq : 0 < q)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hdvd₁ : k₁ ∣ q) (hdvd₂ : k₂ ∣ q)
    (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) (idx : Fin (2 ^ n)) :
    psiQ hq (gbfSeq (rczcpF hn k₁ k₂ P π c c₀)) idx =
      rootOfUnity q hq (((q / 2 : ℕ) : ZMod q) * huangGBF hn π c c₀ (binVec n idx.val)) *
        (rootOfUnity k₁ hk₁ 1) ^ (∑ i ∈ P.part1, (binVec n idx.val i).val) *
        (rootOfUnity k₂ hk₂ 1) ^ (∑ j ∈ P.part2, (binVec n idx.val j).val) := by
  rw [psiQ_apply, gbfSeq_apply, rczcpF_def, rootOfUnity_add, rootOfUnity_add,
    rootOfUnity_part_sum hq hk₁ hdvd₁, rootOfUnity_part_sum hq hk₂ hdvd₂]

/-- Algorithm 1, Step 5 complex phase factorization for $\psi_q(\mathbf{g}_P)$:
$$\psi_q(\mathbf{g}_P)_{idx} = \omega_q^{\frac{q}{2} g(\mathbf{u}_{idx})}
  \alpha_1^{\sum_{i \in R_{k_1}} u_{idx,i}} \alpha_2^{\sum_{j \in R_{k_2}} u_{idx,j}}.$$ -/
theorem psiQ_gbfSeq_rczcpG {n q k₁ k₂ : ℕ} (hn : 4 ≤ n) (hq : 0 < q)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hdvd₁ : k₁ ∣ q) (hdvd₂ : k₂ ∣ q)
    (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) (idx : Fin (2 ^ n)) :
    psiQ hq (gbfSeq (rczcpG hn k₁ k₂ P π c c₀)) idx =
      rootOfUnity q hq (((q / 2 : ℕ) : ZMod q) * huangCompanionGBF hn π c c₀ (binVec n idx.val)) *
        (rootOfUnity k₁ hk₁ 1) ^ (∑ i ∈ P.part1, (binVec n idx.val i).val) *
        (rootOfUnity k₂ hk₂ 1) ^ (∑ j ∈ P.part2, (binVec n idx.val j).val) := by
  rw [psiQ_apply, gbfSeq_apply, rczcpG_def, rootOfUnity_add, rootOfUnity_add,
    rootOfUnity_part_sum hq hk₁ hdvd₁, rootOfUnity_part_sum hq hk₂ hdvd₂]

/-- Algorithm 1 (`\label{th:1:rczcp}`, Step 7): for any $n \ge 4$, even modulus $q > 0$,
$k_1, k_2 \in \mathbb{N}$, bipartition $P = (R_{k_1}, R_{k_2})$ of $\{1, \dots, n\}$,
$\nu \le n - 3$, prefix-preserving permutation $\pi$ of $\{1, \dots, n - 2\}$, and
$c_i, c_0 \in \mathbb{Z}_q$, the truncated modulated sequence pair
$(\psi_q(\mathbf{f}_P^{(L)}), \psi_q(\mathbf{g}_P^{(L)}))$ with $L = 2^{n-2} - 2^\nu$ forms a
$q$-ary $(2^{n-1} + 2^{\nu+1}, 2^{\pi(\nu+1)-1} + 2^\nu - 1)$-CZCP. -/
theorem rczcp_algorithm1_isCrossZComplementaryPair {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q)
    (heven : Even q) (k₁ k₂ : ℕ) (P : Bipartition n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2))) (hπ : IsPrefixPerm ν π)
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) :
    IsCrossZComplementaryPair (2 ^ n - 2 * rczcpTruncLen n ν) (rczcpZCZWidth hn ν hν π)
      (psiQ hq (gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν)))
      (psiQ hq (gbfTruncSeq (rczcpG hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν))) := by
  rw [rczcpF_eq_genRCZCPF hn heven, rczcpG_eq_genRCZCPG hn heven]
  exact isCrossZComplementaryPair_genRCZCP hn hq heven ν hν π hπ (rczcpLinearCoeff k₁ k₂ P c)
    (((q / 2 : ℕ) : ZMod q) * c₀)

/-- Algorithm 1 specialized to the canonical modulus
$q = \mathrm{lcm}(2, k_1, k_2)$ for positive integers $k_1, k_2 > 0$. -/
theorem rczcp_algorithm1_isCrossZComplementaryPair_modulus {n k₁ k₂ : ℕ} (hn : 4 ≤ n)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (P : Bipartition n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2))) (hπ : IsPrefixPerm ν π)
    (c : Fin (n - 1) → ZMod (rczcpModulus k₁ k₂)) (c₀ : ZMod (rczcpModulus k₁ k₂)) :
    IsCrossZComplementaryPair (2 ^ n - 2 * rczcpTruncLen n ν) (rczcpZCZWidth hn ν hν π)
      (psiQ (rczcpModulus_pos hk₁ hk₂) (gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν)))
      (psiQ (rczcpModulus_pos hk₁ hk₂) (gbfTruncSeq (rczcpG hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν))) :=
  rczcp_algorithm1_isCrossZComplementaryPair hn (rczcpModulus_pos hk₁ hk₂)
    (even_rczcpModulus k₁ k₂) k₁ k₂ P ν hν π hπ c c₀

/-- Algorithm 1 with the sequence length explicitly transported to
$N = \mathrm{rczcpSeqLen}\ n\ \nu = 2^{n-1} + 2^{\nu+1}$ via
`two_pow_sub_two_mul_rczcpTruncLen`. -/
theorem rczcp_algorithm1_isCrossZComplementaryPair_seqLen {n k₁ k₂ : ℕ} (hn : 4 ≤ n)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (P : Bipartition n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2))) (hπ : IsPrefixPerm ν π)
    (c : Fin (n - 1) → ZMod (rczcpModulus k₁ k₂)) (c₀ : ZMod (rczcpModulus k₁ k₂)) :
    IsCrossZComplementaryPair (rczcpSeqLen n ν) (rczcpZCZWidth hn ν hν π)
      (psiQ (rczcpModulus_pos hk₁ hk₂)
        (gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
            (two_mul_rczcpTruncLen_le hn hν) ∘
          Fin.cast (two_pow_sub_two_mul_rczcpTruncLen hn hν).symm))
      (psiQ (rczcpModulus_pos hk₁ hk₂)
        (gbfTruncSeq (rczcpG hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
            (two_mul_rczcpTruncLen_le hn hν) ∘
          Fin.cast (two_pow_sub_two_mul_rczcpTruncLen hn hν).symm)) := by
  rw [isCrossZComplementaryPair_def]
  have hbase := (isCrossZComplementaryPair_def _ _ _ _).mp
    (rczcp_algorithm1_isCrossZComplementaryPair_modulus hn hk₁ hk₂ P ν hν π hπ c c₀)
  refine (isCrossZComplementarySet_congr rfl (two_pow_sub_two_mul_rczcpTruncLen hn hν) rfl
    ?_).mp hbase
  intro i j
  fin_cases i
  · change psiQ _ _ j = psiQ _ _ _
    rw [psiQ_apply, psiQ_apply]; rfl
  · change psiQ _ _ j = psiQ _ _ _
    rw [psiQ_apply, psiQ_apply]; rfl

/-- Algorithm 1 stated with the explicit Step 6 disjunction
$\nu = 0 \lor \{\pi(1), \dots, \pi(\nu)\} = \{1, \dots, \nu\}$. -/
theorem rczcp_algorithm1_isCrossZComplementaryPair_of_zero_or_image {n q : ℕ} (hn : 4 ≤ n)
    (hq : 0 < q) (heven : Even q) (k₁ k₂ : ℕ) (P : Bipartition n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2)))
    (hπ : ν = 0 ∨
      Finset.image π (Finset.univ.filter fun i : Fin (n - 2) ↦ i.val < ν) =
        Finset.univ.filter fun i : Fin (n - 2) ↦ i.val < ν)
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) :
    IsCrossZComplementaryPair (2 ^ n - 2 * rczcpTruncLen n ν) (rczcpZCZWidth hn ν hν π)
      (psiQ hq (gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν)))
      (psiQ hq (gbfTruncSeq (rczcpG hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν))) := by
  rcases hπ with rfl | himg
  · exact rczcp_algorithm1_isCrossZComplementaryPair hn hq heven k₁ k₂ P 0 hν π
      (isPrefixPerm_zero π) c c₀
  · exact rczcp_algorithm1_isCrossZComplementaryPair hn hq heven k₁ k₂ P ν hν π
      ((isPrefixPerm_iff_image_eq ν π).mpr himg) c c₀

/-- Algorithm 1 specialized to the canonical modulus
$q = \mathrm{lcm}(2, k_1, k_2)$ for $k_1, k_2 > 0$ with the explicit Step 6 disjunction
$\nu = 0 \lor \{\pi(1), \dots, \pi(\nu)\} = \{1, \dots, \nu\}$. -/
theorem rczcp_algorithm1_isCrossZComplementaryPair_modulus_of_zero_or_image {n k₁ k₂ : ℕ}
    (hn : 4 ≤ n) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (P : Bipartition n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2)))
    (hπ : ν = 0 ∨
      Finset.image π (Finset.univ.filter fun i : Fin (n - 2) ↦ i.val < ν) =
        Finset.univ.filter fun i : Fin (n - 2) ↦ i.val < ν)
    (c : Fin (n - 1) → ZMod (rczcpModulus k₁ k₂)) (c₀ : ZMod (rczcpModulus k₁ k₂)) :
    IsCrossZComplementaryPair (2 ^ n - 2 * rczcpTruncLen n ν) (rczcpZCZWidth hn ν hν π)
      (psiQ (rczcpModulus_pos hk₁ hk₂) (gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν)))
      (psiQ (rczcpModulus_pos hk₁ hk₂) (gbfTruncSeq (rczcpG hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν))) :=
  rczcp_algorithm1_isCrossZComplementaryPair_of_zero_or_image hn (rczcpModulus_pos hk₁ hk₂)
    (even_rczcpModulus k₁ k₂) k₁ k₂ P ν hν π hπ c c₀

/-! ## Section 3: Maximum ZCZ Width and Asymptotic $\mathrm{CZC}_{\mathrm{ratio}} \to 2/3$ -/

/-- For any $\nu \le n - 3$ and $\pi \in S_{n-2}$, the achievable ZCZ width satisfies
$Z \le 2^{n-2} - 1$. -/
theorem rczcpZCZWidth_le_max {n : ℕ} (hn : 4 ≤ n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2))) : rczcpZCZWidth hn ν hν π ≤ 2 ^ (n - 2) - 1 := by
  have h := rczcpZCZWidth_lt_two_pow hn ν hν π
  omega

/-- Every permutation $\pi \in S_{n-2}$ satisfying `IsPrefixPerm (n - 3) π` fixes the last index
$n - 3$ ($\pi(\nu + 1) = n - 2$ in 1-indexed notation). -/
theorem apply_last_of_isPrefixPerm {n : ℕ} (hn : 4 ≤ n)
    {π : Equiv.Perm (Fin (n - 2))} (hπ : IsPrefixPerm (n - 3) π) :
    (π ⟨n - 3, by omega⟩).val = n - 3 := by
  have hge := le_apply_of_isPrefixPerm hπ (j := ⟨n - 3, by omega⟩) (le_refl _)
  have hlt := (π ⟨n - 3, by omega⟩).isLt
  omega

/-- When $\nu = n - 3$ and $\pi$ satisfies `IsPrefixPerm (n - 3) π`, the ZCZ width achieves its
maximum value $Z = 2^{n-3} + 2^{n-3} - 1 = 2^{n-2} - 1$. -/
theorem rczcpZCZWidth_eq_max {n : ℕ} (hn : 4 ≤ n)
    (π : Equiv.Perm (Fin (n - 2))) (hπ : IsPrefixPerm (n - 3) π) :
    rczcpZCZWidth hn (n - 3) (le_refl _) π = 2 ^ (n - 2) - 1 := by
  rw [rczcpZCZWidth_def, apply_last_of_isPrefixPerm hn hπ]
  have hpow : 2 ^ (n - 2) = 2 ^ (n - 3) + 2 ^ (n - 3) := by
    have h : n - 2 = (n - 3) + 1 := by omega
    (conv_lhs => rw [h, Nat.pow_succ]); ring
  omega

/-- For $\nu = n - 3$, the theoretical maximum ZCZ width is
$Z_{\max} = N / 2 = 2^{n-2} + 2^{n-3}$. -/
theorem zczMax_rczcpSeqLen_max {n : ℕ} (hn : 4 ≤ n) :
    zczMax (rczcpSeqLen n (n - 3)) = (2 : ℚ) ^ (n - 2) + (2 : ℚ) ^ (n - 3) := by
  rw [zczMax_def, rczcpSeqLen_def]
  have h1 : n - 1 = (n - 3) + 1 + 1 := by omega
  have h3 : n - 2 = (n - 3) + 1 := by omega
  push_cast; rw [h1, h3, pow_succ, pow_succ]; ring

/-- For $\nu = n - 3$ and maximum ZCZ width $Z = 2^{n-2} - 1$, the cross $Z$-complementary ratio
is $\mathrm{CZC}_{\mathrm{ratio}} = \frac{2}{3} - \frac{1}{3 \cdot 2^{n-3}}$. -/
theorem czcRatio_rczcpSeqLen_max {n : ℕ} (hn : 4 ≤ n) :
    czcRatio (rczcpSeqLen n (n - 3)) (2 ^ (n - 2) - 1) =
      (2 : ℚ) / 3 - 1 / (3 * (2 : ℚ) ^ (n - 3)) := by
  rw [czcRatio_def, zczMax_rczcpSeqLen_max hn]
  have hpos : (1 : ℕ) ≤ 2 ^ (n - 2) := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have h3 : n - 2 = (n - 3) + 1 := by omega
  rw [h3, pow_succ]
  have hne : (2 : ℚ) ^ (n - 3) ≠ 0 := by positivity
  field_simp [hne]; ring

/-- For every $n \ge 4$, the achieved cross $Z$-complementary ratio at $\nu = n - 3$ is strictly
below $2/3$. -/
theorem czcRatio_rczcpSeqLen_max_lt {n : ℕ} (hn : 4 ≤ n) :
    czcRatio (rczcpSeqLen n (n - 3)) (2 ^ (n - 2) - 1) < 2 / 3 := by
  rw [czcRatio_rczcpSeqLen_max hn]
  have hpos : (0 : ℚ) < 1 / (3 * (2 : ℚ) ^ (n - 3)) := by positivity
  linarith

/-- Asymptotic convergence of the maximum cross $Z$-complementary ratio to $2/3$ as
$n \to \infty$. -/
theorem tendsto_czcRatio_rczcpSeqLen_max :
    Filter.Tendsto (fun n ↦ (czcRatio (rczcpSeqLen n (n - 3)) (2 ^ (n - 2) - 1) : ℝ))
      Filter.atTop (nhds ((2 : ℝ) / 3)) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n - 3)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_sub_atTop_nat 3)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / 3 - (1 / 3) * ((1 : ℝ) / 2) ^ (n - 3))
      Filter.atTop (nhds ((2 : ℝ) / 3)) := by
    have h := (tendsto_const_nhds (x := ((2 : ℝ) / 3))).sub
      ((tendsto_const_nhds (x := ((1 : ℝ) / 3))).mul hpow)
    simpa only [mul_zero, sub_zero] using h
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  rw [czcRatio_rczcpSeqLen_max hn]
  push_cast
  have h2 : ((2 : ℝ) ^ (n - 3)) ≠ 0 := by positivity
  rw [one_div_pow]
  field_simp [h2]

/-! ## Section 4: Non-Vacuity Witness for Definition 3 (`IsPerfectCZCP`) -/

private theorem rootOfUnity_two_one : rootOfUnity 2 (by decide) 1 = -1 := by
  have h := rootOfUnity_intCast (q := 2) (by decide) 1
  rw [Int.cast_one] at h
  rw [h]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_pi_mul_I]

/-- Concrete length-$4$ binary perfect $(4, 2)$-CZCP witness
$\mathbf{x} = (0, 0, 0, 1)$, $\mathbf{y} = (0, 0, 1, 0)$ over $\mathbb{Z}_2$ (modulating to
$[1, 1, 1, -1]$ and $[1, 1, -1, 1]$), achieving $Z = N / 2 = 2$ and
$\mathrm{CZC}_{\mathrm{ratio}} = 1$. -/
theorem isPerfectCZCP_len4 :
    IsPerfectCZCP (by decide : 0 < 2) 2
      (![0, 0, 0, 1] : Fin 4 → ZMod 2) (![0, 0, 1, 0] : Fin 4 → ZMod 2) := by
  rw [isPerfectCZCP_iff]
  refine ⟨?_, by decide, ⟨2, rfl⟩, rfl⟩
  rw [isCrossZComplementaryPair_psiQ_iff_nat (by decide : 0 < 2) (by decide : 2 ≤ 4)]
  have hneg1 : rootOfUnity 2 (by decide) (-1) = -1 := by
    rw [show (-1 : ZMod 2) = 1 by decide]
    exact rootOfUnity_two_one
  constructor
  · intro τ hτ
    have hcases : τ = 1 ∨ τ = 2 ∨ τ = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [zmodAutoCorr_def, zmodAutoCorr_def, zmodCrossCorr_of_nonneg_fin _ _ _ (by decide),
        zmodCrossCorr_of_nonneg_fin _ _ _ (by decide)]
      simp only [Nat.reduceSub, Fin.sum_univ_three]
      norm_num [rootOfUnity_zero, rootOfUnity_two_one, hneg1]
    · rw [zmodAutoCorr_def, zmodAutoCorr_def, zmodCrossCorr_of_nonneg_fin _ _ _ (by decide),
        zmodCrossCorr_of_nonneg_fin _ _ _ (by decide)]
      simp only [Nat.reduceSub, Fin.sum_univ_two]
      norm_num [rootOfUnity_zero, rootOfUnity_two_one, hneg1]
    · rw [zmodAutoCorr_def, zmodAutoCorr_def, zmodCrossCorr_of_nonneg_fin _ _ _ (by decide),
        zmodCrossCorr_of_nonneg_fin _ _ _ (by decide)]
      simp only [Nat.reduceSub, Fin.sum_univ_one]
      norm_num [rootOfUnity_zero, rootOfUnity_two_one, hneg1]
  · intro τ hτ
    have hcases : τ = 2 ∨ τ = 3 := by omega
    rcases hcases with rfl | rfl
    · rw [zmodCrossCorr_of_nonneg_fin _ _ _ (by decide),
        zmodCrossCorr_of_nonneg_fin _ _ _ (by decide)]
      simp only [Nat.reduceSub, Fin.sum_univ_two]
      norm_num [rootOfUnity_zero, rootOfUnity_two_one, hneg1]
    · rw [zmodCrossCorr_of_nonneg_fin _ _ _ (by decide),
        zmodCrossCorr_of_nonneg_fin _ _ _ (by decide)]
      simp only [Nat.reduceSub, Fin.sum_univ_one]
      norm_num [rootOfUnity_zero, rootOfUnity_two_one, hneg1]

/-- Non-vacuity of Definition 3 (`IsPerfectCZCP`): there exists a genuine $q$-ary perfect
$(N, Z)$-CZCP achieving $\mathrm{CZC}_{\mathrm{ratio}} = 1$. -/
theorem exists_isPerfectCZCP :
    ∃ (q N Z : ℕ) (hq : 0 < q) (x y : Fin N → ZMod q),
      IsPerfectCZCP hq Z x y ∧ czcRatio N Z = 1 :=
  ⟨2, 4, 2, by decide, ![0, 0, 0, 1], ![0, 0, 1, 0],
    isPerfectCZCP_len4, czcRatio_eq_one_of_isPerfectCZCP isPerfectCZCP_len4⟩

/-! ## Section 5: Section III-B Special Case $k_1 = k_2 = 1$ -/

/-- For $k_1 = k_2 = 1$, the Algorithm 1 modulus is $q = \mathrm{lcm}(2, 1, 1) = 2$. -/
theorem rczcpModulus_one_one : rczcpModulus 1 1 = 2 := by decide

/-- Section III-B special case $k_1 = k_2 = 1$, $q = 2$: `rczcpF` reduces to Huang et al.'s binary
Boolean function `huangGBF`. -/
theorem rczcpF_one_one_eq_huangGBF {n : ℕ} (hn : 4 ≤ n) (P : Bipartition n)
    (π : Equiv.Perm (Fin (n - 2))) (c : Fin (n - 1) → ZMod 2) (c₀ : ZMod 2) :
    rczcpF hn 1 1 P π c c₀ = huangGBF hn π c c₀ := by
  ext x; rw [rczcpF_def]
  have h1 : ((2 / 2 : ℕ) : ZMod 2) = 1 := rfl; have h0 : ((2 / 1 : ℕ) : ZMod 2) = 0 := rfl
  rw [h1, h0, one_mul, zero_mul, zero_mul, add_zero, add_zero]

/-- Section III-B special case $k_1 = k_2 = 1$, $q = 2$: `rczcpG` reduces to Huang et al.'s
companion binary Boolean function `huangCompanionGBF`. -/
theorem rczcpG_one_one_eq_huangCompanionGBF {n : ℕ} (hn : 4 ≤ n) (P : Bipartition n)
    (π : Equiv.Perm (Fin (n - 2))) (c : Fin (n - 1) → ZMod 2) (c₀ : ZMod 2) :
    rczcpG hn 1 1 P π c c₀ = huangCompanionGBF hn π c c₀ := by
  ext x; rw [rczcpG_def]
  have h1 : ((2 / 2 : ℕ) : ZMod 2) = 1 := rfl; have h0 : ((2 / 1 : ℕ) : ZMod 2) = 0 := rfl
  rw [h1, h0, one_mul, zero_mul, zero_mul, add_zero, add_zero]

/-- Section III-B, Eq. `\label{cons:seq:alg:2:special}` (first identity): for $k_1 = k_2 = 1$
($q = 2$), $\psi_2(\mathbf{f}_P) = \psi_2(\mathbf{f})$. -/
theorem psiQ_rczcpF_one_one {n : ℕ} (hn : 4 ≤ n) (P : Bipartition n)
    (π : Equiv.Perm (Fin (n - 2))) (c : Fin (n - 1) → ZMod 2) (c₀ : ZMod 2) :
    psiQ (by decide : 0 < 2) (gbfSeq (rczcpF hn 1 1 P π c c₀)) =
      psiQ (by decide : 0 < 2) (gbfSeq (huangGBF hn π c c₀)) := by
  rw [rczcpF_one_one_eq_huangGBF]

/-- Section III-B, Eq. `\label{cons:seq:alg:2:special}` (second identity): for $k_1 = k_2 = 1$
($q = 2$), $\psi_2(\mathbf{g}_P) = \psi_2(\mathbf{g})$. -/
theorem psiQ_rczcpG_one_one {n : ℕ} (hn : 4 ≤ n) (P : Bipartition n)
    (π : Equiv.Perm (Fin (n - 2))) (c : Fin (n - 1) → ZMod 2) (c₀ : ZMod 2) :
    psiQ (by decide : 0 < 2) (gbfSeq (rczcpG hn 1 1 P π c c₀)) =
      psiQ (by decide : 0 < 2) (gbfSeq (huangCompanionGBF hn π c c₀)) := by
  rw [rczcpG_one_one_eq_huangCompanionGBF]

/-- Section III-B special case $k_1 = k_2 = 1$, $q = 2$ on truncated sequences:
$\mathbf{f}_P^{(L)} = \mathbf{f}^{(L)}$. -/
theorem gbfTruncSeq_rczcpF_one_one {n : ℕ} (hn : 4 ≤ n) (P : Bipartition n)
    (π : Equiv.Perm (Fin (n - 2))) (c : Fin (n - 1) → ZMod 2) (c₀ : ZMod 2)
    (L : ℕ) (hL : 2 * L ≤ 2 ^ n) :
    gbfTruncSeq (rczcpF hn 1 1 P π c c₀) L hL = gbfTruncSeq (huangGBF hn π c c₀) L hL := by
  rw [rczcpF_one_one_eq_huangGBF]

/-- Section III-B special case $k_1 = k_2 = 1$, $q = 2$ on truncated sequences:
$\mathbf{g}_P^{(L)} = \mathbf{g}^{(L)}$. -/
theorem gbfTruncSeq_rczcpG_one_one {n : ℕ} (hn : 4 ≤ n) (P : Bipartition n)
    (π : Equiv.Perm (Fin (n - 2))) (c : Fin (n - 1) → ZMod 2) (c₀ : ZMod 2)
    (L : ℕ) (hL : 2 * L ≤ 2 ^ n) :
    gbfTruncSeq (rczcpG hn 1 1 P π c c₀) L hL =
      gbfTruncSeq (huangCompanionGBF hn π c c₀) L hL := by
  rw [rczcpG_one_one_eq_huangCompanionGBF]

/-! ## Section 6: Appendix Lemma 2, ZCZ Identities, and Counterexample -/

/-- The rational root-of-unity phase difference expression from Appendix Lemma 2
(`\label{lemm:th:1}`, Eq. `\label{identity:alg:2}`):
$\frac{2}{k_1} \sum_{i \in R_{k_1}} (x_i - y_i) + \frac{2}{k_2} \sum_{j \in R_{k_2}} (x_j - y_j)$.
-/
def rootPhaseDiff {n : ℕ} (k₁ k₂ : ℕ) (P : Bipartition n) (x y : Fin n → ZMod 2) : ℚ :=
  (2 / (k₁ : ℚ)) * (∑ i ∈ P.part1, (((x i).val : ℚ) - ((y i).val : ℚ))) +
    (2 / (k₂ : ℚ)) * (∑ j ∈ P.part2, (((x j).val : ℚ) - ((y j).val : ℚ)))

/-- Evaluation of `rootPhaseDiff`. -/
@[simp, grind =]
theorem rootPhaseDiff_apply {n : ℕ} (k₁ k₂ : ℕ) (P : Bipartition n) (x y : Fin n → ZMod 2) :
    rootPhaseDiff k₁ k₂ P x y =
      (2 / (k₁ : ℚ)) * (∑ i ∈ P.part1, (((x i).val : ℚ) - ((y i).val : ℚ))) +
        (2 / (k₂ : ℚ)) * (∑ j ∈ P.part2, (((x j).val : ℚ) - ((y j).val : ℚ))) := by rfl

/-- Repaired orbit-invariance form of Appendix Lemma 2: whenever two pairs
of binary vectors $(x', y')$ and $(x, y)$ have identical coordinatewise bit differences
$x'_i - y'_i = x_i - y_i$ in $\mathbb{Z}$ (as holds for every paired orbit $\{x, \phi(x)\}$ of
the Golay–Huang pairing involution), their root phase differences coincide. -/
theorem rootPhaseDiff_eq_of_bitDiff_eq {n : ℕ} (k₁ k₂ : ℕ) (P : Bipartition n)
    {x y x' y' : Fin n → ZMod 2}
    (hdiff : ∀ i : Fin n,
      ((x' i).val : ℤ) - ((y' i).val : ℤ) = ((x i).val : ℤ) - ((y i).val : ℤ)) :
    rootPhaseDiff k₁ k₂ P x' y' = rootPhaseDiff k₁ k₂ P x y := by
  have hQ : ∀ i : Fin n,
      ((x' i).val : ℚ) - ((y' i).val : ℚ) = ((x i).val : ℚ) - ((y i).val : ℚ) :=
    fun i ↦ by exact_mod_cast hdiff i
  simp only [rootPhaseDiff_apply, hQ]

/-- Appendix Eq. `\label{C1:aacf:sum:alg:2}` on the zero-correlation zone
$|\tau| \in \mathcal{T}_1 \cup \mathcal{T}_2$: both the $q$-ary RCZCP AACF sum and the binary
seed AACF sum vanish, so the identity holds on the zero-correlation zone for any $w \in \mathbb{C}$.
-/
theorem aacf_sum_rczcp_eq_on_zcz {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q) (heven : Even q)
    (k₁ k₂ : ℕ) (P : Bipartition n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2))) (hπ : IsPrefixPerm ν π)
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q)
    (cBin : Fin (n - 1) → ZMod 2) (c₀Bin : ZMod 2) (w : ℂ) {τ : ℤ}
    (hτ : |τ| ∈ frontZCZ (rczcpZCZWidth hn ν hν π) ∪
      tailZCZ (2 ^ n - 2 * rczcpTruncLen n ν) (rczcpZCZWidth hn ν hν π)) :
    zmodAutoCorr hq (gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν)) τ +
      zmodAutoCorr hq (gbfTruncSeq (rczcpG hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν)) τ =
      w * (zmodAutoCorr (by decide : 0 < 2) (gbfTruncSeq (huangGBF hn π cBin c₀Bin)
          (rczcpTruncLen n ν) (two_mul_rczcpTruncLen_le hn hν)) τ +
        zmodAutoCorr (by decide : 0 < 2) (gbfTruncSeq (huangCompanionGBF hn π cBin c₀Bin)
          (rczcpTruncLen n ν) (two_mul_rczcpTruncLen_le hn hν)) τ) := by
  have h1 := ((isCrossZComplementaryPair_psiQ_iff hq _ _).mp
    (rczcp_algorithm1_isCrossZComplementaryPair hn hq heven k₁ k₂ P ν hν π hπ c c₀)).1 τ hτ
  have h2 := ((isCrossZComplementaryPair_psiQ_iff (by decide : 0 < 2) _ _).mp
    (huang_lemma_isCrossZComplementaryPair hn ν hν π hπ cBin c₀Bin)).1 τ hτ
  rw [h1, h2, mul_zero]

/-- Appendix Eq. `\label{accf:sum:cross:alg:2}` on the tail zero-correlation zone
$|\tau| \in \mathcal{T}_2$: both the $q$-ary RCZCP ACCF sum and the binary seed ACCF sum vanish,
so the identity holds on $\mathcal{T}_2$ for any phase factor $w \in \mathbb{C}$. -/
theorem accf_sum_rczcp_eq_on_zcz {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q) (heven : Even q)
    (k₁ k₂ : ℕ) (P : Bipartition n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2))) (hπ : IsPrefixPerm ν π)
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q)
    (cBin : Fin (n - 1) → ZMod 2) (c₀Bin : ZMod 2) (w : ℂ) {τ : ℤ}
    (hτ : |τ| ∈ tailZCZ (2 ^ n - 2 * rczcpTruncLen n ν) (rczcpZCZWidth hn ν hν π)) :
    zmodCrossCorr hq
        (gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
          (two_mul_rczcpTruncLen_le hn hν))
        (gbfTruncSeq (rczcpG hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
          (two_mul_rczcpTruncLen_le hn hν)) τ +
      zmodCrossCorr hq
        (gbfTruncSeq (rczcpG hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
          (two_mul_rczcpTruncLen_le hn hν))
        (gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
          (two_mul_rczcpTruncLen_le hn hν)) τ =
      w * (zmodCrossCorr (by decide : 0 < 2)
          (gbfTruncSeq (huangGBF hn π cBin c₀Bin) (rczcpTruncLen n ν)
            (two_mul_rczcpTruncLen_le hn hν))
          (gbfTruncSeq (huangCompanionGBF hn π cBin c₀Bin) (rczcpTruncLen n ν)
            (two_mul_rczcpTruncLen_le hn hν)) τ +
        zmodCrossCorr (by decide : 0 < 2)
          (gbfTruncSeq (huangCompanionGBF hn π cBin c₀Bin) (rczcpTruncLen n ν)
            (two_mul_rczcpTruncLen_le hn hν))
          (gbfTruncSeq (huangGBF hn π cBin c₀Bin) (rczcpTruncLen n ν)
            (two_mul_rczcpTruncLen_le hn hν)) τ) := by
  have h1 := ((isCrossZComplementaryPair_psiQ_iff hq _ _).mp
    (rczcp_algorithm1_isCrossZComplementaryPair hn hq heven k₁ k₂ P ν hν π hπ c c₀)).2 τ hτ
  have h2 := ((isCrossZComplementaryPair_psiQ_iff (by decide : 0 < 2) _ _).mp
    (huang_lemma_isCrossZComplementaryPair hn ν hν π hπ cBin c₀Bin)).2 τ hτ
  rw [h1, h2, mul_zero]

/-- The 2-block partition $P = (\{0, 3\}, \{1, 2, 4\})$ of $\mathrm{Fin}\ 5$ from Section III-A,
Example 1, used to witness the non-constancy of Appendix
Lemma 2 across distinct active $x$. -/
def lemma2CounterexamplePart : Bipartition 5 where
  part1 := {0, 3}
  part2 := {1, 2, 4}
  disjoint := by decide
  union_eq := by decide

/-- Counterexample to the literal global-constancy statement of Appendix Lemma 2
(`\label{lemm:th:1}`, Eq. `\label{identity:alg:2}`): on the Example 1 parameters
($n = 5, \nu = 1, L = 6, k_1 = 2, k_2 = 3, R_2 = \{1, 4\}, R_3 = \{2, 3, 5\}$) at shift
$\tau = 1 \in \mathcal{T}_1$, the root phase difference evaluates to $-1$ at $x = 6$ ($y = 7$) and
to $4 / 3$ at $x = 7$ ($y = 8$), so there does not exist a single constant $c \in \mathbb{Q}$
independent of $x \in [L, 2^n - L - 1 - \tau]$ satisfying the identity for all active $x$. -/
theorem not_forall_rootPhaseDiff_const_example1 :
    rootPhaseDiff 2 3 lemma2CounterexamplePart (binVec 5 6) (binVec 5 7) = -1 ∧
      rootPhaseDiff 2 3 lemma2CounterexamplePart (binVec 5 7) (binVec 5 8) = 4 / 3 ∧
      ¬ ∃ c : ℚ, ∀ x ∈ Finset.Ico (rczcpTruncLen 5 1) (2 ^ 5 - rczcpTruncLen 5 1 - 1),
        rootPhaseDiff 2 3 lemma2CounterexamplePart (binVec 5 x) (binVec 5 (x + 1)) = c := by
  have h6 : rootPhaseDiff 2 3 lemma2CounterexamplePart (binVec 5 6) (binVec 5 7) = -1 := by
    rw [rootPhaseDiff_apply]; dsimp [lemma2CounterexamplePart]
    rw [Finset.sum_pair (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [binVec_val]; norm_num
  have h7 : rootPhaseDiff 2 3 lemma2CounterexamplePart (binVec 5 7) (binVec 5 8) = 4 / 3 := by
    rw [rootPhaseDiff_apply]; dsimp [lemma2CounterexamplePart]
    rw [Finset.sum_pair (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [binVec_val]; norm_num
  refine ⟨h6, h7, fun ⟨c, hc⟩ ↦ ?_⟩
  have hc6 := hc 6 (by decide); have hc7 := hc 7 (by decide); linarith

/-! ## Section 7: Table I Realizability -/

private def properBipartition {n : ℕ} (hn : 4 ≤ n) : Bipartition n where
  part1 := {⟨0, by omega⟩}
  part2 := Finset.univ.erase ⟨0, by omega⟩
  disjoint := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
  union_eq := by rw [Finset.singleton_union, Finset.insert_erase (Finset.mem_univ _)]

private theorem properBipartition_isProper {n : ℕ} (hn : 4 ≤ n) :
    (properBipartition hn).IsProper := by
  rw [Bipartition.isProper_iff]
  refine ⟨⟨⟨0, by omega⟩, Finset.mem_singleton_self _⟩,
    ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), Finset.mem_univ _⟩⟩⟩

private def maxWidthPerm {n : ℕ} (hn : 4 ≤ n) (ν : ℕ) (hν : ν ≤ n - 3) :
    Equiv.Perm (Fin (n - 2)) :=
  Equiv.swap ⟨ν, by omega⟩ ⟨n - 3, by omega⟩

private theorem maxWidthPerm_isPrefixPerm {n : ℕ} (hn : 4 ≤ n) (ν : ℕ) (hν : ν ≤ n - 3) :
    IsPrefixPerm ν (maxWidthPerm hn ν hν) := by
  rw [isPrefixPerm_iff]
  intro i hi
  have hne1 : i ≠ ⟨ν, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  have hne2 : i ≠ ⟨n - 3, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  have happly : maxWidthPerm hn ν hν i = i := Equiv.swap_apply_of_ne_of_ne hne1 hne2
  rw [happly]
  exact hi

private theorem rczcpZCZWidth_maxWidthPerm {n : ℕ} (hn : 4 ≤ n) (ν : ℕ) (hν : ν ≤ n - 3) :
    rczcpZCZWidth hn ν hν (maxWidthPerm hn ν hν) = 2 ^ (n - 3) + 2 ^ ν - 1 := by
  rw [rczcpZCZWidth_def, maxWidthPerm, Equiv.swap_apply_left]

private theorem table1_witness_of_eq {n ν q k₁ k₂ : ℕ} (hn : 4 ≤ n) (hν : ν ≤ n - 3)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hq : 0 < q) (hm : rczcpModulus k₁ k₂ = q) :
    ∃ (k₁' k₂' : ℕ) (hq' : 0 < q) (hn' : 4 ≤ n) (hν' : ν ≤ n - 3)
      (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
      (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q)
      (x y : Fin (rczcpSeqLen n ν) → ZMod q),
      0 < k₁' ∧ 0 < k₂' ∧ rczcpModulus k₁' k₂' = q ∧ P.IsProper ∧ IsPrefixPerm ν π ∧
        x = gbfTruncSeq (rczcpF hn' k₁' k₂' P π c c₀) (rczcpTruncLen n ν)
            (two_mul_rczcpTruncLen_le hn' hν') ∘
          Fin.cast (two_pow_sub_two_mul_rczcpTruncLen hn' hν').symm ∧
        y = gbfTruncSeq (rczcpG hn' k₁' k₂' P π c c₀) (rczcpTruncLen n ν)
            (two_mul_rczcpTruncLen_le hn' hν') ∘
          Fin.cast (two_pow_sub_two_mul_rczcpTruncLen hn' hν').symm ∧
        IsCrossZComplementaryPair (rczcpSeqLen n ν) (2 ^ (n - 3) + 2 ^ ν - 1)
          (psiQ hq' x) (psiQ hq' y) := by
  subst hm
  refine ⟨k₁, k₂, hq, hn, hν, properBipartition hn, maxWidthPerm hn ν hν, 0, 0,
    _, _, hk₁, hk₂, rfl, properBipartition_isProper hn,
    maxWidthPerm_isPrefixPerm hn ν hν, rfl, rfl, ?_⟩
  rw [← rczcpZCZWidth_maxWidthPerm hn ν hν]
  exact rczcp_algorithm1_isCrossZComplementaryPair_seqLen hn hk₁ hk₂ (properBipartition hn)
    ν hν (maxWidthPerm hn ν hν) (maxWidthPerm_isPrefixPerm hn ν hν) 0 0

/-- Table I realizability: for every listed pair
$(n, \nu) \in \{(4, 0), (4, 1), (5, 0), (5, 1), (5, 2)\}$ and alphabet size $q \in \{2, 4, 6\}$,
Algorithm 1 (`rczcp_algorithm1_isCrossZComplementaryPair_seqLen`) yields a proper bipartition $P$,
a prefix-preserving permutation $\pi \in S_{n-2}$, positive integers $k_1, k_2$ with
$\mathrm{lcm}(2, k_1, k_2) = q$, and a $q$-ary $(N, Z)$-RCZCP $(x, y)$ of length
$N = 2^{n-1} + 2^{\nu+1}$ and ZCZ width $Z = 2^{n-3} + 2^\nu - 1$. -/
theorem table1_rczcp_realizable :
    ∀ n ν, (n, ν) ∈ ([(4, 0), (4, 1), (5, 0), (5, 1), (5, 2)] : List (ℕ × ℕ)) →
      ∀ q ∈ ([2, 4, 6] : List ℕ),
        ∃ (k₁ k₂ : ℕ) (hq : 0 < q) (hn : 4 ≤ n) (hν : ν ≤ n - 3)
          (P : Bipartition n) (π : Equiv.Perm (Fin (n - 2)))
          (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q)
          (x y : Fin (rczcpSeqLen n ν) → ZMod q),
          0 < k₁ ∧ 0 < k₂ ∧ rczcpModulus k₁ k₂ = q ∧ P.IsProper ∧ IsPrefixPerm ν π ∧
            x = gbfTruncSeq (rczcpF hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
                (two_mul_rczcpTruncLen_le hn hν) ∘
              Fin.cast (two_pow_sub_two_mul_rczcpTruncLen hn hν).symm ∧
            y = gbfTruncSeq (rczcpG hn k₁ k₂ P π c c₀) (rczcpTruncLen n ν)
                (two_mul_rczcpTruncLen_le hn hν) ∘
              Fin.cast (two_pow_sub_two_mul_rczcpTruncLen hn hν).symm ∧
            IsCrossZComplementaryPair (rczcpSeqLen n ν) (2 ^ (n - 3) + 2 ^ ν - 1)
              (psiQ hq x) (psiQ hq y) := by
  intro n ν hnv q hq
  have hnν : 4 ≤ n ∧ ν ≤ n - 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hnv
    rcases hnv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact table1_witness_of_eq hnν.1 hnν.2 (by decide) (by decide) (by decide)
      (by decide : rczcpModulus 1 1 = 2)
  · exact table1_witness_of_eq hnν.1 hnν.2 (by decide) (by decide) (by decide)
      (by decide : rczcpModulus 2 4 = 4)
  · exact table1_witness_of_eq hnν.1 hnν.2 (by decide) (by decide) (by decide)
      (by decide : rczcpModulus 2 3 = 6)

end Papers.arxiv_2308_06687
