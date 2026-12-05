module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen,
   "The lower bound of weighted representation function", arXiv:2306.16025 (v1),
   https://arxiv.org/abs/2306.16025. Original paper copyright (c) 2023 Shi-Qiang Chen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2306_16025.Lemmas

/-!
# Logarithmic Lower Bound for the Weighted Representation Function

This module formalizes the logarithmic lower bound $R_{1, k}(A, n) \gg \log n$ and divergence
$R_{1, k}(A, n) \to \infty$ for subsets $A \subseteq \mathbb{N}$ whose $(1, k)$-weighted
representation function agrees eventually with that of $\mathbb{N} \setminus A$:

1. **$k$-adic scaling and Euclidean decomposition (`Papers.arxiv_2306_16025.pow_log_mul_le_and_lt`,
   `Papers.arxiv_2306_16025.log_div_pow_add_one_add_eq`,
   `Papers.arxiv_2306_16025.le_div_and_div_le_of_pow_mul_le_and_lt`,
   `Papers.arxiv_2306_16025.log_div_pow_add_one_lt_of_odd_lt`)**: for $k \ge 2$, threshold
   $T \ge 1$, and odd index $j$ with $(k^j + 1) T \le n$, choosing
   $i = \lfloor \log_k (n / ((k^j + 1) T)) \rfloor$ gives
   $k^i (k^j + 1) T \le n < k^{i + 1} (k^j + 1) T$, forces
   $i + j \in \{\lfloor \log_k (n / T) \rfloor, \lfloor \log_k (n / T) \rfloor - 1\}$, yields
   $n = k^i (k^j + 1) t + r$ with $T \le t \le k T - 1$ and $r < k^i (k^j + 1)$, and ensures strict
   reversal $i_2 < i_1$ whenever $j_1 < j_2$ are odd.
2. **Small-remainder sumset intervals and pairwise disjointness
   (`Papers.arxiv_2306_16025.Icc_pow_mul_add_subset_add_mul_or_compl`,
   `Papers.arxiv_2306_16025.one_le_weightedRepCount_of_mod_le`,
   `Papers.arxiv_2306_16025.disjoint_Icc_pow_mul_div_of_odd_lt`)**: when
   $r \le k^{i + j} + k^i - k - 1$, the whole shifted block
   $[k^i (k^j + 1) t, k^i (k^j + 1) t + (k^{i + j} + k^i - k - 1)]$ lies inside $A + k A$ or
   $A^c + k A^c$, and the first-coordinate intervals $[k^i t, k^i t + k^i - 1]$ are pairwise
   disjoint across distinct odd $j$ even as $t$ varies with $j$.
3. **Large-remainder positivity, overlap witness, and multiplicity bound
   (`Papers.arxiv_2306_16025.one_le_weightedRepCount_of_le_mod_add`,
   `Papers.arxiv_2306_16025.yangChenSet_two_case_two_overlap_witness`,
   `Papers.arxiv_2306_16025.sub_le_log_mul_add_one_of_le_mod_add`)**: single-$j$ positivity when
   $k^i (k^j + 1) \le r + k$, a concrete overlap example on `Papers.arxiv_2306_16025.yangChenSet 2`
   at $n = 36863$ for $j_1 = 1$ and $j_2 = 3$, and the coprimality bound
   $j_2 - j_1 \le \lfloor \log_k (k T) \rfloor + 1$ limiting the number of odd indices entering the
   large-remainder regime to at most $\lfloor \log_k (k T) \rfloor + 2$.
4. **Asymptotic logarithmic lower bound and concrete instantiations
   (`Papers.arxiv_2306_16025.natLog_sub_le_two_mul_weightedRepCount`,
   `Papers.arxiv_2306_16025.exists_pos_mul_log_le_weightedRepCount`,
   `Papers.arxiv_2306_16025.isBigO_log_weightedRepCount`,
   `Papers.arxiv_2306_16025.tendsto_weightedRepCount_atTop`,
   `Papers.arxiv_2306_16025.eventually_one_le_weightedRepCount`)**: explicit discrete `Nat.log`
   lower bound, eventual `Real.log` and `Asymptotics.IsBigO` bounds
   $R_{1, k}(A, n) \gg \log n$, divergence to infinity, and concrete specializations to
   `Papers.arxiv_2306_16025.yangChenSet k`.

## Main declarations

- `Papers.arxiv_2306_16025.pow_log_mul_le_and_lt`,
  `Papers.arxiv_2306_16025.log_div_pow_add_one_add_eq`,
  `Papers.arxiv_2306_16025.le_div_and_div_le_of_pow_mul_le_and_lt`,
  `Papers.arxiv_2306_16025.log_div_pow_add_one_lt_of_odd_lt`: Section 3 $k$-adic exponent
  selection, sum-of-exponents dichotomy, Euclidean quotient/remainder bounds, and strict
  monotonicity of $j \mapsto i(j)$ on odd indices.
- `Papers.arxiv_2306_16025.Icc_pow_mul_add_subset_add_mul_or_compl`,
  `Papers.arxiv_2306_16025.one_le_weightedRepCount_of_mod_le`,
  `Papers.arxiv_2306_16025.disjoint_Icc_pow_mul_div_of_odd_lt`: Case 1 dilated-sumset interval
  dichotomy, single-$j$ representation positivity, and pairwise disjointness across distinct odd
  indices.
- `Papers.arxiv_2306_16025.one_le_weightedRepCount_of_le_mod_add`,
  `Papers.arxiv_2306_16025.yangChenSet_two_case_two_overlap_witness`,
  `Papers.arxiv_2306_16025.sub_le_log_mul_add_one_of_le_mod_add`: Case 2 single-$j$ representation
  positivity, concrete Case 2 block-overlap witness at $k = 2, n = 36863$, and Case 2 index-gap
  bound.
- `Papers.arxiv_2306_16025.natLog_sub_le_two_mul_weightedRepCount`,
  `Papers.arxiv_2306_16025.exists_pos_mul_log_le_weightedRepCount`,
  `Papers.arxiv_2306_16025.isBigO_log_weightedRepCount`,
  `Papers.arxiv_2306_16025.tendsto_weightedRepCount_atTop`,
  `Papers.arxiv_2306_16025.eventually_one_le_weightedRepCount`: logarithmic lower bound
  $R_{1, k}(A, n) \gg \log n$ and divergence $R_{1, k}(A, n) \to \infty$.
- `Papers.arxiv_2306_16025.yangChenSet_exists_pos_mul_log_le_weightedRepCount`,
  `Papers.arxiv_2306_16025.yangChenSet_isBigO_log_weightedRepCount`,
  `Papers.arxiv_2306_16025.yangChenSet_tendsto_weightedRepCount_atTop`: non-vacuous instantiations
  on `Papers.arxiv_2306_16025.yangChenSet k` for all $k \ge 2$.

## Source correspondence

Corresponds to Section 1 (`Problem 1`, `Theorem A`, `Theorem 1.1`) and Section 3 of `main.tex`
(`arXiv:2306.16025v1`):

- Section 1 (`line 71`, Problem 1): `Papers.arxiv_2306_16025.eventually_one_le_weightedRepCount`,
  `Papers.arxiv_2306_16025.tendsto_weightedRepCount_atTop`
- Section 1 (`line 74`, Theorem A): `Papers.arxiv_2306_16025.tendsto_weightedRepCount_atTop`,
  `Papers.arxiv_2306_16025.yangChenSet_tendsto_weightedRepCount_atTop`
- Section 1 (`line 79`, Theorem 1.1):
  `Papers.arxiv_2306_16025.exists_pos_mul_log_le_weightedRepCount`,
  `Papers.arxiv_2306_16025.isBigO_log_weightedRepCount`,
  `Papers.arxiv_2306_16025.natLog_sub_le_two_mul_weightedRepCount`,
  `Papers.arxiv_2306_16025.yangChenSet_exists_pos_mul_log_le_weightedRepCount`,
  `Papers.arxiv_2306_16025.yangChenSet_isBigO_log_weightedRepCount`
- Section 3 (`lines 164–172`, equation `(3.1)`): `Papers.arxiv_2306_16025.pow_log_mul_le_and_lt`,
  `Papers.arxiv_2306_16025.log_div_pow_add_one_add_eq`,
  `Papers.arxiv_2306_16025.le_div_and_div_le_of_pow_mul_le_and_lt`
- Section 3 (`lines 174–192`, equations `(3.2)`–`(3.4)`):
  `Papers.arxiv_2306_16025.Icc_pow_mul_add_subset_add_mul_or_compl`,
  `Papers.arxiv_2306_16025.one_le_weightedRepCount_of_mod_le`,
  `Papers.arxiv_2306_16025.log_div_pow_add_one_lt_of_odd_lt`,
  `Papers.arxiv_2306_16025.disjoint_Icc_pow_mul_div_of_odd_lt`
- Section 3 (`lines 193–218`, equations `(3.5)`–`(3.9)`):
  `Papers.arxiv_2306_16025.one_le_weightedRepCount_of_le_mod_add`,
  `Papers.arxiv_2306_16025.yangChenSet_two_case_two_overlap_witness`,
  `Papers.arxiv_2306_16025.sub_le_log_mul_add_one_of_le_mod_add`
-/

@[expose] public section

open scoped Pointwise Asymptotics

namespace Papers.arxiv_2306_16025

open Set

/-! ### 1. $k$-adic scaling and Euclidean decomposition -/

section ScalingDecomposition

/-- For `2 ≤ k`, `1 ≤ T`, and `(k ^ j + 1) * T ≤ n`, the exponent
`i = Nat.log k (n / ((k ^ j + 1) * T))` satisfies
`k ^ i * (k ^ j + 1) * T ≤ n < k ^ (i + 1) * (k ^ j + 1) * T`. -/
theorem pow_log_mul_le_and_lt {k j T n : ℕ} (hk : 2 ≤ k) (hT : 1 ≤ T)
    (hn : (k ^ j + 1) * T ≤ n) :
    k ^ Nat.log k (n / ((k ^ j + 1) * T)) * (k ^ j + 1) * T ≤ n ∧
      n < k ^ (Nat.log k (n / ((k ^ j + 1) * T)) + 1) * (k ^ j + 1) * T := by
  set M := (k ^ j + 1) * T
  have hM_pos : 0 < M := Nat.mul_pos (by positivity) hT
  have hq_pos : 0 < n / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by simpa [one_mul] using hn)
  have hle : k ^ Nat.log k (n / M) ≤ n / M := Nat.pow_log_le_self k (by omega)
  have hlt : n / M < k ^ (Nat.log k (n / M) + 1) := Nat.lt_pow_succ_log_self (by omega) (n / M)
  refine ⟨?_, ?_⟩
  · calc
      k ^ Nat.log k (n / M) * (k ^ j + 1) * T
        = k ^ Nat.log k (n / M) * M := by ring
      _ ≤ (n / M) * M := Nat.mul_le_mul_right M hle
      _ ≤ n := Nat.div_mul_le_self n M
  · have hn_lt : n < k ^ (Nat.log k (n / M) + 1) * M := (Nat.div_lt_iff_lt_mul hM_pos).mp hlt
    simpa [M, mul_assoc] using hn_lt

/-- For `2 ≤ k`, `1 ≤ T`, and `(k ^ j + 1) * T ≤ n`, the sum
`Nat.log k (n / ((k ^ j + 1) * T)) + j` equals either `Nat.log k (n / T)` or
`Nat.log k (n / T) - 1`. -/
theorem log_div_pow_add_one_add_eq {k j T n : ℕ} (hk : 2 ≤ k) (hT : 1 ≤ T)
    (hn : (k ^ j + 1) * T ≤ n) :
    Nat.log k (n / ((k ^ j + 1) * T)) + j = Nat.log k (n / T) ∨
      Nat.log k (n / ((k ^ j + 1) * T)) + j = Nat.log k (n / T) - 1 := by
  set i := Nat.log k (n / ((k ^ j + 1) * T))
  set L := Nat.log k (n / T)
  obtain ⟨hlo, hhi⟩ := pow_log_mul_le_and_lt hk hT hn
  have hpow_le_div : k ^ (i + j) ≤ n / T := by
    refine (Nat.le_div_iff_mul_le hT).mpr ?_
    have h1 : k ^ (i + j) * T ≤ k ^ i * (k ^ j + 1) * T := by
      rw [pow_add]
      exact Nat.mul_le_mul_right T (Nat.mul_le_mul_left (k ^ i) (Nat.le_succ (k ^ j)))
    exact le_trans h1 hlo
  have hij_le : i + j ≤ L := Nat.le_log_of_pow_le (by omega) hpow_le_div
  have hnT_ne : n / T ≠ 0 := by
    have h1 : 1 ≤ k ^ j + 1 := by omega
    have h2 : 1 ≤ n / T := (Nat.le_div_iff_mul_le hT).mpr (le_trans (by nlinarith) hn)
    omega
  have hL_pow : k ^ L ≤ n / T := Nat.pow_log_le_self k hnT_ne
  have hdiv_lt : n / T < k ^ (i + 1) * (k ^ j + 1) := by
    have hmul : (n / T) * T < k ^ (i + 1) * (k ^ j + 1) * T :=
      lt_of_le_of_lt (Nat.div_mul_le_self n T) hhi
    exact lt_of_mul_lt_mul_right hmul (Nat.zero_le T)
  have hkj_le : k ^ j + 1 ≤ k ^ (j + 1) := by
    have h1 : 1 ≤ k ^ j := Nat.one_le_pow j k (by omega)
    have h2 : 2 * k ^ j ≤ k * k ^ j := Nat.mul_le_mul_right (k ^ j) hk
    rw [pow_succ']
    omega
  have hL_lt_pow : k ^ L < k ^ (i + j + 2) := by
    calc
      k ^ L ≤ n / T := hL_pow
      _ < k ^ (i + 1) * (k ^ j + 1) := hdiv_lt
      _ ≤ k ^ (i + 1) * k ^ (j + 1) := Nat.mul_le_mul_left _ hkj_le
      _ = k ^ (i + j + 2) := by rw [← pow_add]; ring_nf
  have hL_lt : L < i + j + 2 := (Nat.pow_lt_pow_iff_right (by omega : 1 < k)).mp hL_lt_pow
  omega

/-- Euclidean decomposition bounds when `k ^ i * (k ^ j + 1) * T ≤ n` and
`n < k ^ (i + 1) * (k ^ j + 1) * T`: setting `t = n / (k ^ i * (k ^ j + 1))` and
`r = n % (k ^ i * (k ^ j + 1))`, one has `T ≤ t ≤ k * T - 1`, `r < k ^ i * (k ^ j + 1)`, and
`n = k ^ i * (k ^ j + 1) * t + r`. -/
theorem le_div_and_div_le_of_pow_mul_le_and_lt {k i j T n : ℕ} (hT : 1 ≤ T)
    (hlo : k ^ i * (k ^ j + 1) * T ≤ n) (hhi : n < k ^ (i + 1) * (k ^ j + 1) * T) :
    T ≤ n / (k ^ i * (k ^ j + 1)) ∧
      n / (k ^ i * (k ^ j + 1)) ≤ k * T - 1 ∧
      n % (k ^ i * (k ^ j + 1)) < k ^ i * (k ^ j + 1) ∧
      n = k ^ i * (k ^ j + 1) * (n / (k ^ i * (k ^ j + 1))) + n % (k ^ i * (k ^ j + 1)) := by
  set D := k ^ i * (k ^ j + 1)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    simp only [zero_pow (Nat.succ_ne_zero i), zero_mul] at hhi
    omega
  have hD_pos : 0 < D := Nat.mul_pos (Nat.one_le_pow i k hk_pos) (by positivity)
  have ht_ge : T ≤ n / D :=
    (Nat.le_div_iff_mul_le hD_pos).mpr (by simpa [D, mul_comm, mul_left_comm, mul_assoc] using hlo)
  have ht_lt : n / D < k * T := by
    refine (Nat.div_lt_iff_lt_mul hD_pos).mpr ?_
    have hrew : k * T * D = k ^ (i + 1) * (k ^ j + 1) * T := by
      dsimp only [D]
      rw [pow_succ']
      ring
    rwa [hrew]
  exact ⟨ht_ge, by omega, Nat.mod_lt n hD_pos, (Nat.div_add_mod n D).symm⟩

/-- For `2 ≤ k`, `1 ≤ T`, and odd indices `j₁ < j₂` with `(k ^ j₂ + 1) * T ≤ n`, the associated
exponents `i_m = Nat.log k (n / ((k ^ j_m + 1) * T))` satisfy strict inequality `i₂ < i₁`. -/
theorem log_div_pow_add_one_lt_of_odd_lt {k j₁ j₂ T n : ℕ} (hk : 2 ≤ k) (hT : 1 ≤ T)
    (hj₁ : Odd j₁) (hj₂ : Odd j₂) (hlt : j₁ < j₂) (hn₂ : (k ^ j₂ + 1) * T ≤ n) :
    Nat.log k (n / ((k ^ j₂ + 1) * T)) < Nat.log k (n / ((k ^ j₁ + 1) * T)) := by
  have hj_gap : j₁ + 2 ≤ j₂ := by
    rcases hj₁ with ⟨a, rfl⟩
    rcases hj₂ with ⟨b, rfl⟩
    omega
  have hn₁ : (k ^ j₁ + 1) * T ≤ n := by
    refine le_trans (Nat.mul_le_mul_right T (Nat.add_le_add_right ?_ 1)) hn₂
    exact Nat.pow_le_pow_right (by omega) hlt.le
  have h₁ := log_div_pow_add_one_add_eq hk hT hn₁
  have h₂ := log_div_pow_add_one_add_eq hk hT hn₂
  omega

private lemma pow_add_one_mul_le_of_le_half_log {k j T n : ℕ} (hk : 2 ≤ k)
    (hL : 2 ≤ Nat.log k (n / T)) (hj : j ≤ Nat.log k (n / T) / 2) :
    (k ^ j + 1) * T ≤ n := by
  have hnT_ne : n / T ≠ 0 := by
    intro h0
    rw [h0, Nat.log_zero_right] at hL
    omega
  set L := Nat.log k (n / T)
  have hpowL : k ^ L ≤ n / T := Nat.pow_log_le_self k hnT_ne
  have hj1 : j + 1 ≤ L := by omega
  have hkj : k ^ j + 1 ≤ k ^ L := by
    calc
      k ^ j + 1 ≤ 2 * k ^ j := by
        have : 1 ≤ k ^ j := Nat.one_le_pow j k (by omega)
        omega
      _ ≤ k * k ^ j := Nat.mul_le_mul_right (k ^ j) hk
      _ = k ^ (j + 1) := (pow_succ' k j).symm
      _ ≤ k ^ L := Nat.pow_le_pow_right (by omega) hj1
  calc
    (k ^ j + 1) * T ≤ k ^ L * T := Nat.mul_le_mul_right T hkj
    _ ≤ (n / T) * T := Nat.mul_le_mul_right T hpowL
    _ ≤ n := Nat.div_mul_le_self n T

private lemma n₀_le_of_pow_add_one_mul_le {k n₀ j n : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j)
    (hn : (k ^ j + 1) * ((n₀ + k) / k + 1) ≤ n) :
    n₀ ≤ n := by
  set T := (n₀ + k) / k + 1
  have hdiv : k * ((n₀ + k) / k) + (n₀ + k) % k = n₀ + k := Nat.div_add_mod (n₀ + k) k
  have hmod : (n₀ + k) % k < k := Nat.mod_lt (n₀ + k) (by omega)
  have hkT : n₀ < k * T := by
    have hmul : k * T = k * ((n₀ + k) / k) + k := by
      dsimp only [T]
      ring
    omega
  have hkj : k ≤ k ^ j + 1 := le_trans (by simpa using Nat.pow_le_pow_right (by omega) hj)
    (Nat.le_succ (k ^ j))
  exact le_trans hkT.le (le_trans (Nat.mul_le_mul_right T hkj) hn)

end ScalingDecomposition

/-! ### 2. Case 1 sumset interval dichotomy, positivity, and pairwise disjointness -/

section CaseOne

private def caseOneFst (k i j t r : ℕ) : ℕ :=
  k ^ i * t + (r - k * min (r / k) (k ^ (i + j - 1) - 1))

private def caseOneSnd (k i j t r : ℕ) : ℕ :=
  k ^ (i + j - 1) * t + min (r / k) (k ^ (i + j - 1) - 1)

private lemma caseOneFst_mem_and_snd_mem_and_sum {k i j t r : ℕ} (hk : 2 ≤ k) (hi : 1 ≤ i)
    (hj : 1 ≤ j) (hr : r ≤ k ^ (i + j) + k ^ i - k - 1) :
    caseOneFst k i j t r ∈ Set.Icc (k ^ i * t) (k ^ i * t + k ^ i - 1) ∧
      caseOneSnd k i j t r ∈
        Set.Icc (k ^ (i + j - 1) * t) (k ^ (i + j - 1) * t + k ^ (i + j - 1) - 1) ∧
      caseOneFst k i j t r + k * caseOneSnd k i j t r = k ^ i * (k ^ j + 1) * t + r := by
  set Q := k ^ (i + j - 1) - 1
  set q := min (r / k) Q
  have hpow_i : k ≤ k ^ i := by simpa using Nat.pow_le_pow_right (by omega) hi
  have hpow_ij1_pos : 1 ≤ k ^ (i + j - 1) := Nat.one_le_pow (i + j - 1) k (by omega)
  have hk_mul_pow : k * k ^ (i + j - 1) = k ^ (i + j) := by
    rw [← pow_succ', show i + j - 1 + 1 = i + j by omega]
  have hkQ : k * Q + k = k ^ (i + j) := by
    calc
      k * Q + k = k * (Q + 1) := by ring
      _ = k * k ^ (i + j - 1) := by rw [show Q + 1 = k ^ (i + j - 1) by omega]
      _ = k ^ (i + j) := hk_mul_pow
  have hkq_le_r : k * q ≤ r :=
    le_trans (Nat.mul_le_mul_left k (min_le_left (r / k) Q)) (Nat.mul_div_le r k)
  have hv_lt : r - k * q < k ^ i := by
    rcases le_total (r / k) Q with hle | hge
    · have hq_eq : q = r / k := min_eq_left hle
      have hdiv : k * (r / k) + r % k = r := Nat.div_add_mod r k
      have hmod : r % k < k := Nat.mod_lt r (by omega)
      rw [hq_eq]
      omega
    · have hq_eq : q = Q := min_eq_right hge
      rw [hq_eq]
      omega
  have hq_le : q ≤ k ^ (i + j - 1) - 1 := min_le_right (r / k) Q
  refine ⟨⟨Nat.le_add_right _ _, ?_⟩, ⟨Nat.le_add_right _ _, ?_⟩, ?_⟩
  · change k ^ i * t + (r - k * q) ≤ k ^ i * t + k ^ i - 1
    omega
  · change k ^ (i + j - 1) * t + q ≤ k ^ (i + j - 1) * t + k ^ (i + j - 1) - 1
    omega
  · change (k ^ i * t + (r - k * q)) + k * (k ^ (i + j - 1) * t + q) =
      k ^ i * (k ^ j + 1) * t + r
    have hbase : k ^ i * t + k * (k ^ (i + j - 1) * t) = k ^ i * (k ^ j + 1) * t := by
      calc
        k ^ i * t + k * (k ^ (i + j - 1) * t)
          = k ^ i * t + (k * k ^ (i + j - 1)) * t := by ring
        _ = k ^ i * t + k ^ (i + j) * t := by rw [hk_mul_pow]
        _ = k ^ i * (k ^ j + 1) * t := by rw [pow_add]; ring
    have hmul_q : k * (k ^ (i + j - 1) * t + q) = k * (k ^ (i + j - 1) * t) + k * q := by ring
    rw [hmul_q]
    omega

/-- If `2 ≤ k`, `weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m` holds for all `m ≥ n₀`,
`t ≥ (n₀ + k) / k + 1`, `1 ≤ i`, and `j` is odd, then the shifted interval
`Set.Icc (k ^ i * (k ^ j + 1) * t) (k ^ i * (k ^ j + 1) * t + (k ^ (i + j) + k ^ i - k - 1))`
is contained wholly in `A + (k * ·) '' A` or wholly in `Aᶜ + (k * ·) '' Aᶜ`. -/
theorem Icc_pow_mul_add_subset_add_mul_or_compl {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {t : ℕ} (ht : (n₀ + k) / k + 1 ≤ t) {i : ℕ} (hi : 1 ≤ i) {j : ℕ} (hj : Odd j) :
    Set.Icc (k ^ i * (k ^ j + 1) * t)
        (k ^ i * (k ^ j + 1) * t + (k ^ (i + j) + k ^ i - k - 1)) ⊆ A + (k * ·) '' A ∨
      Set.Icc (k ^ i * (k ^ j + 1) * t)
        (k ^ i * (k ^ j + 1) * t + (k ^ (i + j) + k ^ i - k - 1)) ⊆ Aᶜ + (k * ·) '' Aᶜ := by
  have hj1 : 1 ≤ j := by rcases hj with ⟨c, rfl⟩; omega
  rcases union_Icc_pow_mul_subset_or_subset_compl hk hA ht i hj with hsub | hsub
  · refine Or.inl fun m ⟨hm₁, hm₂⟩ ↦ ?_
    obtain ⟨ha₁, ha₂, hsum⟩ := caseOneFst_mem_and_snd_mem_and_sum hk hi hj1 (t := t)
      (r := m - k ^ i * (k ^ j + 1) * t) (by omega)
    refine Set.mem_add.mpr ⟨caseOneFst k i j t (m - k ^ i * (k ^ j + 1) * t),
      hsub (Or.inr ha₁), k * caseOneSnd k i j t (m - k ^ i * (k ^ j + 1) * t),
      ⟨caseOneSnd k i j t (m - k ^ i * (k ^ j + 1) * t), hsub (Or.inl ha₂), rfl⟩, ?_⟩
    omega
  · refine Or.inr fun m ⟨hm₁, hm₂⟩ ↦ ?_
    obtain ⟨ha₁, ha₂, hsum⟩ := caseOneFst_mem_and_snd_mem_and_sum hk hi hj1 (t := t)
      (r := m - k ^ i * (k ^ j + 1) * t) (by omega)
    refine Set.mem_add.mpr ⟨caseOneFst k i j t (m - k ^ i * (k ^ j + 1) * t),
      hsub (Or.inr ha₁), k * caseOneSnd k i j t (m - k ^ i * (k ^ j + 1) * t),
      ⟨caseOneSnd k i j t (m - k ^ i * (k ^ j + 1) * t), hsub (Or.inl ha₂), rfl⟩, ?_⟩
    omega

/-- Single-`j` positivity in Case 1: if `2 ≤ k`, eventual `(1, k)` complement balance holds from
`n₀`, `j` is odd with `(k ^ j + 1) * T ≤ n` (`T = (n₀ + k) / k + 1`), `1 ≤ i`, and the remainder
`r = n % (k ^ i * (k ^ j + 1))` satisfies `r ≤ k ^ (i + j) + k ^ i - k - 1`, then
`1 ≤ weightedRepCount A 1 k n`. -/
theorem one_le_weightedRepCount_of_mod_le {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {j n : ℕ} (hj : Odd j)
    (hn : (k ^ j + 1) * ((n₀ + k) / k + 1) ≤ n)
    (hi : 1 ≤ Nat.log k (n / ((k ^ j + 1) * ((n₀ + k) / k + 1))))
    (hr : n % (k ^ Nat.log k (n / ((k ^ j + 1) * ((n₀ + k) / k + 1))) * (k ^ j + 1)) ≤
      k ^ (Nat.log k (n / ((k ^ j + 1) * ((n₀ + k) / k + 1))) + j) +
        k ^ Nat.log k (n / ((k ^ j + 1) * ((n₀ + k) / k + 1))) - k - 1) :
    1 ≤ weightedRepCount A 1 k n := by
  set T := (n₀ + k) / k + 1
  set i := Nat.log k (n / ((k ^ j + 1) * T))
  have hj1 : 1 ≤ j := by rcases hj with ⟨c, rfl⟩; omega
  have hT1 : 1 ≤ T := Nat.le_add_left 1 _
  obtain ⟨hlo, hhi⟩ := pow_log_mul_le_and_lt hk hT1 hn
  change k ^ i * (k ^ j + 1) * T ≤ n at hlo
  change n < k ^ (i + 1) * (k ^ j + 1) * T at hhi
  obtain ⟨ht_ge, _, _, hn_eq⟩ := le_div_and_div_le_of_pow_mul_le_and_lt hT1 hlo hhi
  set t := n / (k ^ i * (k ^ j + 1))
  set r := n % (k ^ i * (k ^ j + 1))
  have hn_mem : n ∈ Set.Icc (k ^ i * (k ^ j + 1) * t)
      (k ^ i * (k ^ j + 1) * t + (k ^ (i + j) + k ^ i - k - 1)) := ⟨by omega, by omega⟩
  have hk1 : 1 ≤ k := by omega
  rcases Icc_pow_mul_add_subset_add_mul_or_compl hk hA ht_ge hi hj with hsub | hsub
  · exact (weightedRepCount_one_pos_iff hk1).mpr (hsub hn_mem)
  · have hpos : 0 < weightedRepCount Aᶜ 1 k n :=
      (weightedRepCount_one_pos_iff hk1).mpr (hsub hn_mem)
    rw [← hA n (n₀_le_of_pow_add_one_mul_le hk hj1 hn)] at hpos
    exact hpos

private lemma pow_mul_succ_div_lt_of_odd_lt {k j₁ j₂ T n : ℕ} (hk : 2 ≤ k) (hT : 2 ≤ T)
    (hj₁ : Odd j₁) (hj₂ : Odd j₂) (hlt : j₁ < j₂) (hn₂ : (k ^ j₂ + 1) * T ≤ n) :
    let i₁ := Nat.log k (n / ((k ^ j₁ + 1) * T))
    let i₂ := Nat.log k (n / ((k ^ j₂ + 1) * T))
    k ^ i₂ * (n / (k ^ i₂ * (k ^ j₂ + 1)) + 1) <
      k ^ i₁ * (n / (k ^ i₁ * (k ^ j₁ + 1))) := by
  intro i₁ i₂
  have hj₁_pos : 1 ≤ j₁ := by rcases hj₁ with ⟨a, rfl⟩; omega
  have hj_gap : j₁ + 2 ≤ j₂ := by
    rcases hj₁ with ⟨a, rfl⟩
    rcases hj₂ with ⟨b, rfl⟩
    omega
  have hn₁ : (k ^ j₁ + 1) * T ≤ n := by
    refine le_trans (Nat.mul_le_mul_right T (Nat.add_le_add_right ?_ 1)) hn₂
    exact Nat.pow_le_pow_right (by omega) hlt.le
  have hT1 : 1 ≤ T := by omega
  obtain ⟨hlo₁, hhi₁⟩ := pow_log_mul_le_and_lt hk hT1 hn₁
  change k ^ i₁ * (k ^ j₁ + 1) * T ≤ n at hlo₁
  change n < k ^ (i₁ + 1) * (k ^ j₁ + 1) * T at hhi₁
  obtain ⟨hlo₂, hhi₂⟩ := pow_log_mul_le_and_lt hk hT1 hn₂
  change k ^ i₂ * (k ^ j₂ + 1) * T ≤ n at hlo₂
  change n < k ^ (i₂ + 1) * (k ^ j₂ + 1) * T at hhi₂
  obtain ⟨ht₁_ge, _, hr₁_lt, hn_eq₁⟩ := le_div_and_div_le_of_pow_mul_le_and_lt hT1 hlo₁ hhi₁
  obtain ⟨ht₂_ge, _, _, hn_eq₂⟩ := le_div_and_div_le_of_pow_mul_le_and_lt hT1 hlo₂ hhi₂
  set t₁ := n / (k ^ i₁ * (k ^ j₁ + 1))
  set t₂ := n / (k ^ i₂ * (k ^ j₂ + 1))
  have ht₁_two : 2 ≤ t₁ := le_trans hT ht₁_ge
  have ht₂_two : 2 ≤ t₂ := le_trans hT ht₂_ge
  have hthree : 3 * (k ^ j₁ + 1) ≤ k ^ j₂ + 1 := by
    have hkj₁ : 2 ≤ k ^ j₁ := le_trans hk (by simpa using Nat.pow_le_pow_right (by omega) hj₁_pos)
    have hk2 : 4 ≤ k ^ 2 := by nlinarith
    have hpow2 : k ^ j₁ * 4 ≤ k ^ j₂ := by
      calc
        k ^ j₁ * 4 ≤ k ^ j₁ * k ^ 2 := Nat.mul_le_mul_left (k ^ j₁) hk2
        _ = k ^ (j₁ + 2) := (pow_add k j₁ 2).symm
        _ ≤ k ^ j₂ := Nat.pow_le_pow_right (by omega) hj_gap
    omega
  have hle_n : 2 * (k ^ i₂ * (t₂ + 1)) * (k ^ j₁ + 1) ≤ n := by
    have ht₂_mul : k ^ i₂ * (k ^ j₂ + 1) * t₂ ≤ n := by omega
    have h23 : 2 * (t₂ + 1) ≤ 3 * t₂ := by omega
    have h3 : 3 * (2 * (k ^ i₂ * (t₂ + 1)) * (k ^ j₁ + 1)) ≤ 3 * n := by
      calc
        3 * (2 * (k ^ i₂ * (t₂ + 1)) * (k ^ j₁ + 1))
          = 2 * (k ^ i₂ * (t₂ + 1)) * (3 * (k ^ j₁ + 1)) := by ring
        _ ≤ 2 * (k ^ i₂ * (t₂ + 1)) * (k ^ j₂ + 1) := Nat.mul_le_mul_left _ hthree
        _ = k ^ i₂ * (k ^ j₂ + 1) * (2 * (t₂ + 1)) := by ring
        _ ≤ k ^ i₂ * (k ^ j₂ + 1) * (3 * t₂) := Nat.mul_le_mul_left _ h23
        _ = 3 * (k ^ i₂ * (k ^ j₂ + 1) * t₂) := by ring
        _ ≤ 3 * n := Nat.mul_le_mul_left 3 ht₂_mul
    omega
  have hn_lt : n < 2 * (k ^ i₁ * t₁) * (k ^ j₁ + 1) := by
    have hdiv_lt : n < k ^ i₁ * (k ^ j₁ + 1) * (t₁ + 1) := by
      have : k ^ i₁ * (k ^ j₁ + 1) * (t₁ + 1) =
          k ^ i₁ * (k ^ j₁ + 1) * t₁ + k ^ i₁ * (k ^ j₁ + 1) := by ring
      omega
    have ht₁_lt : t₁ + 1 < 2 * t₁ := by omega
    have hD₁_pos : 0 < k ^ i₁ * (k ^ j₁ + 1) :=
      Nat.mul_pos (Nat.one_le_pow i₁ k (by omega)) (by positivity)
    calc
      n < k ^ i₁ * (k ^ j₁ + 1) * (t₁ + 1) := hdiv_lt
      _ < k ^ i₁ * (k ^ j₁ + 1) * (2 * t₁) := Nat.mul_lt_mul_of_pos_left ht₁_lt hD₁_pos
      _ = 2 * (k ^ i₁ * t₁) * (k ^ j₁ + 1) := by ring
  have hlt_mul : 2 * (k ^ i₂ * (t₂ + 1)) * (k ^ j₁ + 1) <
      2 * (k ^ i₁ * t₁) * (k ^ j₁ + 1) := lt_of_le_of_lt hle_n hn_lt
  have hlt2 : 2 * (k ^ i₂ * (t₂ + 1)) < 2 * (k ^ i₁ * t₁) :=
    lt_of_mul_lt_mul_right hlt_mul (Nat.zero_le _)
  omega

/-- Pairwise disjointness of Case 1 first-coordinate blocks across distinct odd indices: for
`2 ≤ k`, `2 ≤ T`, and odd `j₁ < j₂` with `(k ^ j₂ + 1) * T ≤ n`, the blocks
`[k ^ i₁ * t₁, k ^ i₁ * t₁ + k ^ i₁ - 1]` and `[k ^ i₂ * t₂, k ^ i₂ * t₂ + k ^ i₂ - 1]` are
disjoint. -/
theorem disjoint_Icc_pow_mul_div_of_odd_lt {k j₁ j₂ T n : ℕ} (hk : 2 ≤ k) (hT : 2 ≤ T)
    (hj₁ : Odd j₁) (hj₂ : Odd j₂) (hlt : j₁ < j₂) (hn₂ : (k ^ j₂ + 1) * T ≤ n) :
    Disjoint
      (Set.Icc
        (k ^ Nat.log k (n / ((k ^ j₁ + 1) * T)) *
          (n / (k ^ Nat.log k (n / ((k ^ j₁ + 1) * T)) * (k ^ j₁ + 1))))
        (k ^ Nat.log k (n / ((k ^ j₁ + 1) * T)) *
          (n / (k ^ Nat.log k (n / ((k ^ j₁ + 1) * T)) * (k ^ j₁ + 1))) +
          k ^ Nat.log k (n / ((k ^ j₁ + 1) * T)) - 1))
      (Set.Icc
        (k ^ Nat.log k (n / ((k ^ j₂ + 1) * T)) *
          (n / (k ^ Nat.log k (n / ((k ^ j₂ + 1) * T)) * (k ^ j₂ + 1))))
        (k ^ Nat.log k (n / ((k ^ j₂ + 1) * T)) *
          (n / (k ^ Nat.log k (n / ((k ^ j₂ + 1) * T)) * (k ^ j₂ + 1))) +
          k ^ Nat.log k (n / ((k ^ j₂ + 1) * T)) - 1)) := by
  have hsep := pow_mul_succ_div_lt_of_odd_lt hk hT hj₁ hj₂ hlt hn₂
  dsimp only at hsep
  set i₂ := Nat.log k (n / ((k ^ j₂ + 1) * T))
  set t₂ := n / (k ^ i₂ * (k ^ j₂ + 1))
  have hpow₂ : 1 ≤ k ^ i₂ := Nat.one_le_pow i₂ k (by omega)
  have hmul₂ : k ^ i₂ * (t₂ + 1) = k ^ i₂ * t₂ + k ^ i₂ := by ring
  refine Set.disjoint_left.mpr fun x ⟨hx₁, _⟩ ⟨_, hy₂⟩ ↦ ?_
  omega

end CaseOne

/-! ### 3. Case 2 positivity, overlap witness, and multiplicity bound -/

section CaseTwo

/-- Single-`j` positivity in Case 2: if `2 ≤ k`, eventual `(1, k)` complement balance holds from
`n₀`, `1 ≤ j`, `(k ^ j + 1) * T ≤ n` (`T = (n₀ + k) / k + 1`), `k ^ 2 * T + k + 1 ≤ k ^ i`, and
`k ^ i * (k ^ j + 1) ≤ r + k`, then `1 ≤ weightedRepCount A 1 k n`. -/
theorem one_le_weightedRepCount_of_le_mod_add {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {j n : ℕ} (hj : 1 ≤ j)
    (hn : (k ^ j + 1) * ((n₀ + k) / k + 1) ≤ n)
    (hi : k ^ 2 * ((n₀ + k) / k + 1) + k + 1 ≤
      k ^ Nat.log k (n / ((k ^ j + 1) * ((n₀ + k) / k + 1))))
    (hr : k ^ Nat.log k (n / ((k ^ j + 1) * ((n₀ + k) / k + 1))) * (k ^ j + 1) ≤
      n % (k ^ Nat.log k (n / ((k ^ j + 1) * ((n₀ + k) / k + 1))) * (k ^ j + 1)) + k) :
    1 ≤ weightedRepCount A 1 k n := by
  set T := (n₀ + k) / k + 1
  set i := Nat.log k (n / ((k ^ j + 1) * T))
  have hT1 : 1 ≤ T := Nat.le_add_left 1 _
  obtain ⟨hlo, hhi⟩ := pow_log_mul_le_and_lt hk hT1 hn
  change k ^ i * (k ^ j + 1) * T ≤ n at hlo
  change n < k ^ (i + 1) * (k ^ j + 1) * T at hhi
  obtain ⟨ht_ge, _, hr_lt, hn_eq⟩ := le_div_and_div_le_of_pow_mul_le_and_lt hT1 hlo hhi
  set t := n / (k ^ i * (k ^ j + 1))
  set r := n % (k ^ i * (k ^ j + 1))
  set m := (k ^ j + 1) * t + k ^ j
  have hm_ge : (n₀ + k) / k + 1 ≤ m := by
    have : t ≤ m := le_trans (Nat.le_mul_of_pos_left t (by positivity)) (Nat.le_add_right _ _)
    exact le_trans ht_ge this
  obtain ⟨a, ha_le, hsub⟩ :=
    exists_le_and_insert_Icc_subset_or_subset_compl hk hA (le_rfl : (n₀ + k) / k + 1 ≤ T) hm_ge i
  have hka_le : k * a ≤ k ^ 2 * T := by
    calc
      k * a ≤ k * (k * T) := Nat.mul_le_mul_left k ha_le
      _ = k ^ 2 * T := by ring
  have hkm : k ^ i * m = k ^ i * (k ^ j + 1) * t + k ^ i * k ^ j := by
    dsimp only [m]
    ring
  have hD_split : k ^ i * (k ^ j + 1) = k ^ i * k ^ j + k ^ i := by ring
  have hn_sub_mem : n - k * a ∈ Set.Icc (k ^ i * m) (k ^ i * m + k ^ i - 1) := by
    refine ⟨?_, ?_⟩ <;> omega
  have hka_le_n : k * a ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  rcases hsub with hA_sub | hAc_sub
  · exact (weightedRepCount_pos_iff_exists le_rfl hk1).mpr
      ⟨n - k * a, hA_sub (Set.mem_insert_of_mem a hn_sub_mem),
        a, hA_sub (Set.mem_insert a _), by omega⟩
  · have hpos : 0 < weightedRepCount Aᶜ 1 k n :=
      (weightedRepCount_pos_iff_exists le_rfl hk1).mpr
        ⟨n - k * a, hAc_sub (Set.mem_insert_of_mem a hn_sub_mem),
          a, hAc_sub (Set.mem_insert a _), by omega⟩
    rw [← hA n (n₀_le_of_pow_add_one_mul_le hk hj hn)] at hpos
    exact hpos

/-- Concrete Case 2 overlap witness on `yangChenSet 2` at `k = 2`, `n₀ = 1` (`T = 2`), and
`n = 36863`: both distinct odd indices `j₁ = 1` (`i₁ = 12`) and `j₂ = 3` (`i₂ = 10`) satisfy
`j ≤ Nat.log 2 (36863 / 2) / 2 = 7` and enter Case 2 simultaneously, while the `j₂ = 3` Case 2
block `[35840, 36863]` is nested inside the `j₁ = 1` Case 2 block `[32768, 36863]` and hence not
disjoint from it. -/
theorem yangChenSet_two_case_two_overlap_witness :
    (∀ m ≥ 1, weightedRepCount (yangChenSet 2) 1 2 m =
      weightedRepCount (yangChenSet 2)ᶜ 1 2 m) ∧
    Nat.log 2 (36863 / ((1 + 2) / 2 + 1)) = 14 ∧
    Nat.log 2 (36863 / ((2 ^ 1 + 1) * 2)) = 12 ∧
    2 ^ 12 * (2 ^ 1 + 1) ≤ 36863 % (2 ^ 12 * (2 ^ 1 + 1)) + 2 ∧
    Nat.log 2 (36863 / ((2 ^ 3 + 1) * 2)) = 10 ∧
    2 ^ 10 * (2 ^ 3 + 1) ≤ 36863 % (2 ^ 10 * (2 ^ 3 + 1)) + 2 ∧
    Set.Icc (2 ^ 10 * ((2 ^ 3 + 1) * (36863 / (2 ^ 10 * (2 ^ 3 + 1))) + 2 ^ 3))
        (2 ^ 10 * ((2 ^ 3 + 1) * (36863 / (2 ^ 10 * (2 ^ 3 + 1))) + 2 ^ 3) + 2 ^ 10 - 1) ⊆
      Set.Icc (2 ^ 12 * ((2 ^ 1 + 1) * (36863 / (2 ^ 12 * (2 ^ 1 + 1))) + 2 ^ 1))
        (2 ^ 12 * ((2 ^ 1 + 1) * (36863 / (2 ^ 12 * (2 ^ 1 + 1))) + 2 ^ 1) + 2 ^ 12 - 1) ∧
    ¬ Disjoint
      (Set.Icc (2 ^ 12 * ((2 ^ 1 + 1) * (36863 / (2 ^ 12 * (2 ^ 1 + 1))) + 2 ^ 1))
        (2 ^ 12 * ((2 ^ 1 + 1) * (36863 / (2 ^ 12 * (2 ^ 1 + 1))) + 2 ^ 1) + 2 ^ 12 - 1))
      (Set.Icc (2 ^ 10 * ((2 ^ 3 + 1) * (36863 / (2 ^ 10 * (2 ^ 3 + 1))) + 2 ^ 3))
        (2 ^ 10 * ((2 ^ 3 + 1) * (36863 / (2 ^ 10 * (2 ^ 3 + 1))) + 2 ^ 3) + 2 ^ 10 - 1)) := by
  refine ⟨fun _ hm ↦ yangChenSet_weightedRepCount_eq_compl le_rfl hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_antisymm
      (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)))
      (Nat.le_log_of_pow_le (by norm_num) (by norm_num))
  · exact le_antisymm
      (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)))
      (Nat.le_log_of_pow_le (by norm_num) (by norm_num))
  · norm_num
  · exact le_antisymm
      (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)))
      (Nat.le_log_of_pow_le (by norm_num) (by norm_num))
  · norm_num
  · intro x ⟨hx₁, hx₂⟩
    exact ⟨by omega, by omega⟩
  · rw [Set.not_disjoint_iff]
    exact ⟨36863, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

private lemma coprime_pow_add_one {k j d : ℕ} (hj : 1 ≤ j) :
    Nat.Coprime (k ^ d) (k ^ j + 1) := by
  refine Nat.Coprime.pow_left d ?_
  rw [Nat.Coprime]
  have hdvd_k : Nat.gcd k (k ^ j + 1) ∣ k := Nat.gcd_dvd_left k (k ^ j + 1)
  have hdvd_pow : Nat.gcd k (k ^ j + 1) ∣ k ^ j :=
    dvd_trans hdvd_k (dvd_pow_self k (by omega))
  have hdvd_succ : Nat.gcd k (k ^ j + 1) ∣ k ^ j + 1 := Nat.gcd_dvd_right k (k ^ j + 1)
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hdvd_pow).mp hdvd_succ)

/-- Sharp Case 2 index-gap bound: if `2 ≤ k`, `1 ≤ T`, `4 ≤ Nat.log k (n / T)`, and two odd
indices `j₁ < j₂ ≤ Nat.log k (n / T) / 2` both enter Case 2 for `n`, then
`j₂ - j₁ ≤ Nat.log k (k * T) + 1`. -/
theorem sub_le_log_mul_add_one_of_le_mod_add {k j₁ j₂ T n : ℕ} (hk : 2 ≤ k) (hT : 1 ≤ T)
    (hL : 4 ≤ Nat.log k (n / T)) (hj₁ : Odd j₁) (hj₂ : Odd j₂) (hlt : j₁ < j₂)
    (hj₂_le : j₂ ≤ Nat.log k (n / T) / 2)
    (hr₁ : k ^ Nat.log k (n / ((k ^ j₁ + 1) * T)) * (k ^ j₁ + 1) ≤
      n % (k ^ Nat.log k (n / ((k ^ j₁ + 1) * T)) * (k ^ j₁ + 1)) + k)
    (hr₂ : k ^ Nat.log k (n / ((k ^ j₂ + 1) * T)) * (k ^ j₂ + 1) ≤
      n % (k ^ Nat.log k (n / ((k ^ j₂ + 1) * T)) * (k ^ j₂ + 1)) + k) :
    j₂ - j₁ ≤ Nat.log k (k * T) + 1 := by
  set L := Nat.log k (n / T)
  have hn₂ : (k ^ j₂ + 1) * T ≤ n :=
    pow_add_one_mul_le_of_le_half_log hk (by omega) hj₂_le
  have hn₁ : (k ^ j₁ + 1) * T ≤ n :=
    pow_add_one_mul_le_of_le_half_log hk (by omega) (le_trans hlt.le hj₂_le)
  set i₁ := Nat.log k (n / ((k ^ j₁ + 1) * T))
  set i₂ := Nat.log k (n / ((k ^ j₂ + 1) * T))
  have hi_lt : i₂ < i₁ := log_div_pow_add_one_lt_of_odd_lt hk hT hj₁ hj₂ hlt hn₂
  have hij₁ := log_div_pow_add_one_add_eq hk hT hn₁
  have hij₂ := log_div_pow_add_one_add_eq hk hT hn₂
  have hi₂_pos : 1 ≤ i₂ := by omega
  obtain ⟨hlo₁, hhi₁⟩ := pow_log_mul_le_and_lt hk hT hn₁
  change k ^ i₁ * (k ^ j₁ + 1) * T ≤ n at hlo₁
  change n < k ^ (i₁ + 1) * (k ^ j₁ + 1) * T at hhi₁
  obtain ⟨hlo₂, hhi₂⟩ := pow_log_mul_le_and_lt hk hT hn₂
  change k ^ i₂ * (k ^ j₂ + 1) * T ≤ n at hlo₂
  change n < k ^ (i₂ + 1) * (k ^ j₂ + 1) * T at hhi₂
  obtain ⟨_, _, hr₁_lt, hn_eq₁⟩ := le_div_and_div_le_of_pow_mul_le_and_lt hT hlo₁ hhi₁
  obtain ⟨_, ht₂_le, hr₂_lt, hn_eq₂⟩ := le_div_and_div_le_of_pow_mul_le_and_lt hT hlo₂ hhi₂
  set D₁ := k ^ i₁ * (k ^ j₁ + 1)
  set D₂ := k ^ i₂ * (k ^ j₂ + 1)
  set t₁ := n / D₁
  set t₂ := n / D₂
  set c₁ := D₁ - n % D₁ with hc₁_def
  set c₂ := D₂ - n % D₂ with hc₂_def
  have hc₁_bounds : 1 ≤ c₁ ∧ c₁ ≤ k := ⟨by omega, by omega⟩
  have hc₂_bounds : 1 ≤ c₂ ∧ c₂ ≤ k := ⟨by omega, by omega⟩
  set u₁ := k ^ (i₁ - i₂) * ((k ^ j₁ + 1) * (t₁ + 1))
  set u₂ := (k ^ j₂ + 1) * (t₂ + 1)
  have hpow_i₁ : k ^ i₁ = k ^ i₂ * k ^ (i₁ - i₂) := by
    rw [← pow_add, Nat.add_sub_of_le hi_lt.le]
  have hnc₁ : n + c₁ = k ^ i₂ * u₁ := by
    have h1 : n + c₁ = D₁ * (t₁ + 1) := by
      have : D₁ * (t₁ + 1) = D₁ * t₁ + D₁ := by ring
      omega
    rw [h1]
    dsimp only [D₁, u₁]
    rw [hpow_i₁]
    ring
  have hnc₂ : n + c₂ = k ^ i₂ * u₂ := by
    have h1 : n + c₂ = D₂ * (t₂ + 1) := by
      have : D₂ * (t₂ + 1) = D₂ * t₂ + D₂ := by ring
      omega
    rw [h1]
    exact mul_assoc (k ^ i₂) (k ^ j₂ + 1) (t₂ + 1)
  have hk_le_pow : k ≤ k ^ i₂ := by simpa using Nat.pow_le_pow_right (by omega) hi₂_pos
  have hc_eq : c₁ = c₂ := by
    rcases lt_trichotomy u₁ u₂ with hu | hu | hu
    · have hgap : k ^ i₂ * (u₁ + 1) ≤ k ^ i₂ * u₂ := Nat.mul_le_mul_left _ hu
      have hmul_add : k ^ i₂ * (u₁ + 1) = k ^ i₂ * u₁ + k ^ i₂ := by ring
      omega
    · rw [hu] at hnc₁
      omega
    · have hgap : k ^ i₂ * (u₂ + 1) ≤ k ^ i₂ * u₁ := Nat.mul_le_mul_left _ hu
      have hmul_add : k ^ i₂ * (u₂ + 1) = k ^ i₂ * u₂ + k ^ i₂ := by ring
      omega
  have hmul_eq : k ^ (i₁ - i₂) * ((k ^ j₁ + 1) * (t₁ + 1)) = (k ^ j₂ + 1) * (t₂ + 1) := by
    have heq : k ^ i₂ * u₁ = k ^ i₂ * u₂ := by
      rw [← hnc₁, hc_eq, hnc₂]
    exact Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow i₂ k (by omega)) heq
  have hj₂_pos : 1 ≤ j₂ := by rcases hj₂ with ⟨b, rfl⟩; omega
  have hdvd_prod : k ^ (i₁ - i₂) ∣ (k ^ j₂ + 1) * (t₂ + 1) := ⟨_, hmul_eq.symm⟩
  have hdvd_t₂ : k ^ (i₁ - i₂) ∣ t₂ + 1 :=
    (coprime_pow_add_one hj₂_pos).dvd_of_dvd_mul_left hdvd_prod
  have hpow_le : k ^ (i₁ - i₂) ≤ k * T :=
    le_trans (Nat.le_of_dvd (by omega) hdvd_t₂) (by omega)
  have hdiff_le : i₁ - i₂ ≤ Nat.log k (k * T) := Nat.le_log_of_pow_le (by omega) hpow_le
  omega

end CaseTwo

/-! ### 4. Logarithmic lower bound, divergence to infinity, and Yang–Chen instantiations -/

section MainLowerBound

private def oddHalfFinset (L : ℕ) : Finset ℕ :=
  (Finset.range ((L / 2 + 1) / 2)).image (fun m ↦ 2 * m + 1)

private lemma card_oddHalfFinset (L : ℕ) :
    (oddHalfFinset L).card = (L / 2 + 1) / 2 := by
  dsimp only [oddHalfFinset]
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]

private lemma odd_and_le_of_mem_oddHalfFinset {L j : ℕ} (hj : j ∈ oddHalfFinset L) :
    Odd j ∧ j ≤ L / 2 := by
  dsimp only [oddHalfFinset] at hj
  rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
  rw [Finset.mem_range] at hm
  exact ⟨⟨m, rfl⟩, by omega⟩

private def isCaseTwoIdx (k T n j : ℕ) : Prop :=
  let i := Nat.log k (n / ((k ^ j + 1) * T))
  k ^ i * (k ^ j + 1) ≤ n % (k ^ i * (k ^ j + 1)) + k

private def caseOneSolPair (k T n j : ℕ) : ℕ × ℕ :=
  let i := Nat.log k (n / ((k ^ j + 1) * T))
  let D := k ^ i * (k ^ j + 1)
  (caseOneFst k i j (n / D) (n % D), caseOneSnd k i j (n / D) (n % D))

private lemma card_filter_isCaseTwoIdx_le {k T n : ℕ} (hk : 2 ≤ k) (hT : 1 ≤ T)
    (hL : 4 ≤ Nat.log k (n / T)) [DecidablePred (isCaseTwoIdx k T n)] :
    ((oddHalfFinset (Nat.log k (n / T))).filter (isCaseTwoIdx k T n)).card ≤
      Nat.log k (k * T) + 2 := by
  set S₂ := (oddHalfFinset (Nat.log k (n / T))).filter (isCaseTwoIdx k T n)
  by_cases hne : S₂.Nonempty
  · set j₀ := S₂.min' hne
    have hj₀_mem : j₀ ∈ S₂ := Finset.min'_mem S₂ hne
    obtain ⟨hj₀_odd_mem, hj₀_case⟩ := Finset.mem_filter.mp hj₀_mem
    obtain ⟨hj₀_odd, _⟩ := odd_and_le_of_mem_oddHalfFinset hj₀_odd_mem
    have hsub : S₂ ⊆ Finset.Icc j₀ (j₀ + (Nat.log k (k * T) + 1)) := by
      intro j hj
      have hj₀_le : j₀ ≤ j := Finset.min'_le S₂ j hj
      refine Finset.mem_Icc.mpr ⟨hj₀_le, ?_⟩
      rcases eq_or_lt_of_le hj₀_le with rfl | hlt
      · omega
      · obtain ⟨hj_odd_mem, hj_case⟩ := Finset.mem_filter.mp hj
        obtain ⟨hj_odd, hj_le⟩ := odd_and_le_of_mem_oddHalfFinset hj_odd_mem
        have hgap := sub_le_log_mul_add_one_of_le_mod_add hk hT hL hj₀_odd hj_odd hlt hj_le
          hj₀_case hj_case
        omega
    have hcard : (Finset.Icc j₀ (j₀ + (Nat.log k (k * T) + 1))).card =
        Nat.log k (k * T) + 2 := by
      rw [Nat.card_Icc]
      omega
    exact le_trans (Finset.card_le_card hsub) hcard.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

private lemma caseOneSolPair_spec {k n₀ n j : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    (hL : 4 ≤ Nat.log k (n / ((n₀ + k) / k + 1)))
    (hj_mem : j ∈ oddHalfFinset (Nat.log k (n / ((n₀ + k) / k + 1))))
    (hnot_c2 : ¬ isCaseTwoIdx k ((n₀ + k) / k + 1) n j) :
    let T := (n₀ + k) / k + 1
    let i := Nat.log k (n / ((k ^ j + 1) * T))
    let p := caseOneSolPair k T n j
    p.1 ∈ Set.Icc (k ^ i * (n / (k ^ i * (k ^ j + 1))))
        (k ^ i * (n / (k ^ i * (k ^ j + 1))) + k ^ i - 1) ∧
      1 * p.1 + k * p.2 = n ∧
      ((p.1 ∈ A ∧ p.2 ∈ A) ∨ (p.1 ∈ Aᶜ ∧ p.2 ∈ Aᶜ)) := by
  set T := (n₀ + k) / k + 1
  obtain ⟨hj_odd, hj_le⟩ := odd_and_le_of_mem_oddHalfFinset hj_mem
  have hj1 : 1 ≤ j := by rcases hj_odd with ⟨c, rfl⟩; omega
  have hT1 : 1 ≤ T := Nat.le_add_left 1 _
  have hn : (k ^ j + 1) * T ≤ n := pow_add_one_mul_le_of_le_half_log hk (by omega) hj_le
  set i := Nat.log k (n / ((k ^ j + 1) * T))
  have hij := log_div_pow_add_one_add_eq hk hT1 hn
  have hi1 : 1 ≤ i := by omega
  obtain ⟨hlo, hhi⟩ := pow_log_mul_le_and_lt hk hT1 hn
  change k ^ i * (k ^ j + 1) * T ≤ n at hlo
  change n < k ^ (i + 1) * (k ^ j + 1) * T at hhi
  obtain ⟨ht_ge, _, _, hn_eq⟩ := le_div_and_div_le_of_pow_mul_le_and_lt hT1 hlo hhi
  set D := k ^ i * (k ^ j + 1)
  have hD_eq : D = k ^ (i + j) + k ^ i := by
    dsimp only [D]
    rw [pow_add]
    ring
  change ¬ (D ≤ n % D + k) at hnot_c2
  have hr_le : n % D ≤ k ^ (i + j) + k ^ i - k - 1 := by omega
  obtain ⟨ha₁, ha₂, hsum⟩ :=
    caseOneFst_mem_and_snd_mem_and_sum hk hi1 hj1 (t := n / D) hr_le
  refine ⟨ha₁, ?_, ?_⟩
  · change 1 * caseOneFst k i j (n / D) (n % D) + k * caseOneSnd k i j (n / D) (n % D) = n
    rw [one_mul, hsum]
    exact hn_eq.symm
  · rcases union_Icc_pow_mul_subset_or_subset_compl hk hA ht_ge i hj_odd with hsub | hsub
    · exact Or.inl ⟨hsub (Or.inr ha₁), hsub (Or.inl ha₂)⟩
    · exact Or.inr ⟨hsub (Or.inr ha₁), hsub (Or.inl ha₂)⟩

private lemma injOn_caseOneSolPair {k T n : ℕ} (hk : 2 ≤ k) (hT : 2 ≤ T)
    (hL : 4 ≤ Nat.log k (n / T))
    {j₁ j₂ : ℕ} (hj₁_mem : j₁ ∈ oddHalfFinset (Nat.log k (n / T)))
    (hj₂_mem : j₂ ∈ oddHalfFinset (Nat.log k (n / T)))
    (hnot₁ : ¬ isCaseTwoIdx k T n j₁) (hnot₂ : ¬ isCaseTwoIdx k T n j₂)
    (heq : caseOneSolPair k T n j₁ = caseOneSolPair k T n j₂) :
    j₁ = j₂ := by
  obtain ⟨hj₁_odd, hj₁_le⟩ := odd_and_le_of_mem_oddHalfFinset hj₁_mem
  obtain ⟨hj₂_odd, hj₂_le⟩ := odd_and_le_of_mem_oddHalfFinset hj₂_mem
  have hT1 : 1 ≤ T := by omega
  have hn₁ := pow_add_one_mul_le_of_le_half_log hk (by omega) hj₁_le
  have hn₂ := pow_add_one_mul_le_of_le_half_log hk (by omega) hj₂_le
  have hmem_fst : ∀ {j : ℕ}, Odd j → j ≤ Nat.log k (n / T) / 2 → ¬ isCaseTwoIdx k T n j →
      (caseOneSolPair k T n j).1 ∈ Set.Icc
        (k ^ Nat.log k (n / ((k ^ j + 1) * T)) *
          (n / (k ^ Nat.log k (n / ((k ^ j + 1) * T)) * (k ^ j + 1))))
        (k ^ Nat.log k (n / ((k ^ j + 1) * T)) *
          (n / (k ^ Nat.log k (n / ((k ^ j + 1) * T)) * (k ^ j + 1))) +
          k ^ Nat.log k (n / ((k ^ j + 1) * T)) - 1) := by
    intro j hjo hjl hnc
    have hj_pos : 1 ≤ j := by rcases hjo with ⟨c, rfl⟩; omega
    have hnj := pow_add_one_mul_le_of_le_half_log hk (by omega) hjl
    have hij := log_div_pow_add_one_add_eq hk hT1 hnj
    set ij := Nat.log k (n / ((k ^ j + 1) * T))
    have hij_pos : 1 ≤ ij := by omega
    change ¬ (k ^ ij * (k ^ j + 1) ≤ n % (k ^ ij * (k ^ j + 1)) + k) at hnc
    have hDj : k ^ ij * (k ^ j + 1) = k ^ (ij + j) + k ^ ij := by rw [pow_add]; ring
    have hrj : n % (k ^ ij * (k ^ j + 1)) ≤ k ^ (ij + j) + k ^ ij - k - 1 := by omega
    exact (caseOneFst_mem_and_snd_mem_and_sum hk hij_pos hj_pos hrj).1
  have hfst₁ := hmem_fst hj₁_odd hj₁_le hnot₁
  have hfst₂ := hmem_fst hj₂_odd hj₂_le hnot₂
  have hfst_eq : (caseOneSolPair k T n j₁).1 = (caseOneSolPair k T n j₂).1 :=
    congrArg Prod.fst heq
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exfalso
    have hdisj := disjoint_Icc_pow_mul_div_of_odd_lt hk hT hj₁_odd hj₂_odd hlt hn₂
    exact Set.disjoint_left.mp hdisj hfst₁ (hfst_eq ▸ hfst₂)
  · rfl
  · exfalso
    have hdisj := disjoint_Icc_pow_mul_div_of_odd_lt hk hT hj₂_odd hj₁_odd hgt hn₁
    exact Set.disjoint_left.mp hdisj hfst₂ (hfst_eq.symm ▸ hfst₁)

/-- Explicit discrete logarithmic lower bound: if `2 ≤ k`,
`weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m` for all `m ≥ n₀`, `n₀ ≤ n`, and
`4 ≤ Nat.log k (n / T)` with `T = (n₀ + k) / k + 1`, then
`Nat.log k (n / T) / 4 - (Nat.log k (k * T) + 2) ≤ 2 * weightedRepCount A 1 k n`. -/
theorem natLog_sub_le_two_mul_weightedRepCount {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m) {n : ℕ}
    (hn₀ : n₀ ≤ n) (hL : 4 ≤ Nat.log k (n / ((n₀ + k) / k + 1))) :
    Nat.log k (n / ((n₀ + k) / k + 1)) / 4 -
        (Nat.log k (k * ((n₀ + k) / k + 1)) + 2) ≤
      2 * weightedRepCount A 1 k n := by
  classical
  set T := (n₀ + k) / k + 1 with hT_def
  set L := Nat.log k (n / T)
  have hT2 : 2 ≤ T := by
    have : 1 ≤ (n₀ + k) / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  set J := oddHalfFinset L
  set S₂ := J.filter (isCaseTwoIdx k T n)
  set S₁ := J.filter (fun j ↦ ¬ isCaseTwoIdx k T n j)
  have hJ_split : J.card = S₂.card + S₁.card :=
    (Finset.card_filter_add_card_filter_not (isCaseTwoIdx k T n)).symm
  have hJ_ge : L / 4 ≤ J.card := by
    rw [card_oddHalfFinset]
    omega
  have hS₂_le : S₂.card ≤ Nat.log k (k * T) + 2 :=
    card_filter_isCaseTwoIdx_le hk (by omega) hL
  set f := caseOneSolPair k T n
  set S₁A := S₁.filter (fun j ↦ (f j).1 ∈ A ∧ (f j).2 ∈ A)
  set S₁Ac := S₁.filter (fun j ↦ ¬ ((f j).1 ∈ A ∧ (f j).2 ∈ A))
  have hS₁_split : S₁.card = S₁A.card + S₁Ac.card :=
    (Finset.card_filter_add_card_filter_not (fun j ↦ (f j).1 ∈ A ∧ (f j).2 ∈ A)).symm
  have hinj_S₁ : ∀ j₁ ∈ S₁, ∀ j₂ ∈ S₁, f j₁ = f j₂ → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    obtain ⟨hj₁J, hnot₁⟩ := Finset.mem_filter.mp hj₁
    obtain ⟨hj₂J, hnot₂⟩ := Finset.mem_filter.mp hj₂
    exact injOn_caseOneSolPair hk hT2 hL hj₁J hj₂J hnot₁ hnot₂ heq
  have hk1 : 1 ≤ k := by omega
  have hcard_A : S₁A.card ≤ weightedRepCount A 1 k n := by
    have himg : (S₁A.image f).card = S₁A.card :=
      Finset.card_image_of_injOn fun x hx y hy hxy ↦
        hinj_S₁ x (Finset.mem_of_mem_filter x hx) y (Finset.mem_of_mem_filter y hy) hxy
    rw [← himg]
    refine card_le_weightedRepCount le_rfl hk1 fun p hp ↦ ?_
    rcases Finset.mem_image.mp hp with ⟨j, hjA, rfl⟩
    obtain ⟨hjS₁, hpA⟩ := Finset.mem_filter.mp hjA
    obtain ⟨hjJ, hnot_c2⟩ := Finset.mem_filter.mp hjS₁
    obtain ⟨_, hsum, _⟩ := caseOneSolPair_spec hk hA hL hjJ hnot_c2
    exact ⟨hpA.1, hpA.2, hsum⟩
  have hcard_Ac : S₁Ac.card ≤ weightedRepCount Aᶜ 1 k n := by
    have himg : (S₁Ac.image f).card = S₁Ac.card :=
      Finset.card_image_of_injOn fun x hx y hy hxy ↦
        hinj_S₁ x (Finset.mem_of_mem_filter x hx) y (Finset.mem_of_mem_filter y hy) hxy
    rw [← himg]
    refine card_le_weightedRepCount le_rfl hk1 fun p hp ↦ ?_
    rcases Finset.mem_image.mp hp with ⟨j, hjAc, rfl⟩
    obtain ⟨hjS₁, hnotA⟩ := Finset.mem_filter.mp hjAc
    obtain ⟨hjJ, hnot_c2⟩ := Finset.mem_filter.mp hjS₁
    obtain ⟨_, hsum, hmem⟩ := caseOneSolPair_spec hk hA hL hjJ hnot_c2
    rcases hmem with hA_both | hAc_both
    · exact (hnotA hA_both).elim
    · exact ⟨hAc_both.1, hAc_both.2, hsum⟩
  have hbal : weightedRepCount A 1 k n = weightedRepCount Aᶜ 1 k n := hA n hn₀
  omega

/-- If `1 < k` and `weightedRepCount A 1 k n = weightedRepCount Aᶜ 1 k n` holds for all `n ≥ n₀`,
then `weightedRepCount A 1 k n → ∞` as `n → ∞`. -/
theorem tendsto_weightedRepCount_atTop {k n₀ : ℕ} (hk : 1 < k) {A : Set ℕ}
    (hA : ∀ n ≥ n₀, weightedRepCount A 1 k n = weightedRepCount Aᶜ 1 k n) :
    Filter.Tendsto (weightedRepCount A 1 k) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  set T := (n₀ + k) / k + 1
  set C₀ := Nat.log k (k * T) + 2 with hC₀_def
  set M := max 4 (4 * (2 * b + C₀))
  refine ⟨max n₀ (T * k ^ M), fun n hn ↦ ?_⟩
  have hn₀ : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hpow_le : k ^ M ≤ n / T :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _ : 0 < T)).mpr
      (by simpa [mul_comm] using le_trans (le_max_right _ _) hn)
  have hM_le : M ≤ Nat.log k (n / T) := Nat.le_log_of_pow_le hk hpow_le
  have hL4 : 4 ≤ Nat.log k (n / T) := le_trans (le_max_left _ _) hM_le
  have hL_big : 4 * (2 * b + C₀) ≤ Nat.log k (n / T) := le_trans (le_max_right _ _) hM_le
  have hmain := natLog_sub_le_two_mul_weightedRepCount (Nat.succ_le_of_lt hk) hA hn₀ hL4
  change Nat.log k (n / T) / 4 - C₀ ≤ 2 * weightedRepCount A 1 k n at hmain
  omega

/-- If `2 ≤ k` and `weightedRepCount A 1 k n = weightedRepCount Aᶜ 1 k n` holds for all `n ≥ n₀`,
then `1 ≤ weightedRepCount A 1 k n` holds for all sufficiently large `n`. -/
theorem eventually_one_le_weightedRepCount {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ n ≥ n₀, weightedRepCount A 1 k n = weightedRepCount Aᶜ 1 k n) :
    ∀ᶠ n in Filter.atTop, 1 ≤ weightedRepCount A 1 k n :=
  (tendsto_weightedRepCount_atTop hk hA).eventually_ge_atTop 1

/-- Logarithmic lower bound for `(1, k)`-balanced partitions: if `2 ≤ k` and
`weightedRepCount A 1 k n = weightedRepCount Aᶜ 1 k n` holds for all `n ≥ n₀`, then there exist a
constant `c > 0` and a threshold `N ≥ 2` such that
`c * Real.log n ≤ weightedRepCount A 1 k n` for all `n ≥ N`. -/
theorem exists_pos_mul_log_le_weightedRepCount {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ n ≥ n₀, weightedRepCount A 1 k n = weightedRepCount Aᶜ 1 k n) :
    ∃ c > (0 : ℝ), ∃ N ≥ (2 : ℕ), ∀ n ≥ N,
      c * Real.log (n : ℝ) ≤ (weightedRepCount A 1 k n : ℝ) := by
  set T := (n₀ + k) / k + 1
  set C₀ := Nat.log k (k * T) + 2 with hC₀_def
  set M := 8 * (C₀ + 1) with hM_def
  set N := max 2 (max n₀ (max (T * T) (T * k ^ M)))
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
  refine ⟨1 / (32 * Real.log (k : ℝ)), by positivity, N, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_tail : max n₀ (max (T * T) (T * k ^ M)) ≤ n := le_trans (le_max_right _ _) hn
  have hn₀ : n₀ ≤ n := le_trans (le_max_left _ _) hn_tail
  have hTT_le : T * T ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_tail)
  have hTkM_le : T * k ^ M ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_tail)
  set L := Nat.log k (n / T)
  have hT_pos : 0 < T := Nat.succ_pos _
  have hM_le_L : M ≤ L :=
    Nat.le_log_of_pow_le (by omega)
      ((Nat.le_div_iff_mul_le hT_pos).mpr (by simpa [mul_comm] using hTkM_le))
  have hL4 : 4 ≤ L := by omega
  have hdisc := natLog_sub_le_two_mul_weightedRepCount hk hA hn₀ hL4
  change L / 4 - C₀ ≤ 2 * weightedRepCount A 1 k n at hdisc
  have hL1_le_rep : L + 1 ≤ 16 * weightedRepCount A 1 k n := by omega
  have hdiv_lt : n / T < k ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) (n / T)
  have hT_le_pow : T ≤ k ^ (L + 1) :=
    le_trans ((Nat.le_div_iff_mul_le hT_pos).mpr hTT_le) hdiv_lt.le
  have hn_le_T_pow : n ≤ T * k ^ (L + 1) := by
    have hdiv_mod : T * (n / T) + n % T = n := Nat.div_add_mod n T
    have hmod_lt : n % T < T := Nat.mod_lt n hT_pos
    have h1 : n / T + 1 ≤ k ^ (L + 1) := hdiv_lt
    have h2 : T * (n / T + 1) ≤ T * k ^ (L + 1) := Nat.mul_le_mul_left T h1
    have h3 : T * (n / T + 1) = T * (n / T) + T := by ring
    omega
  have hn_le_pow2 : n ≤ k ^ (2 * (L + 1)) := by
    calc
      n ≤ T * k ^ (L + 1) := hn_le_T_pow
      _ ≤ k ^ (L + 1) * k ^ (L + 1) := Nat.mul_le_mul_right _ hT_le_pow
      _ = k ^ (2 * (L + 1)) := by rw [← pow_add]; ring_nf
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_le : Real.log (n : ℝ) ≤ (2 * (L + 1) : ℕ) * Real.log (k : ℝ) := by
    have hpow_cast : (n : ℝ) ≤ (k : ℝ) ^ (2 * (L + 1)) := by exact_mod_cast hn_le_pow2
    simpa [Real.log_pow] using Real.log_le_log hn_real_pos hpow_cast
  have h2L_le : ((2 * (L + 1) : ℕ) : ℝ) ≤ 32 * (weightedRepCount A 1 k n : ℝ) := by
    exact_mod_cast (show 2 * (L + 1) ≤ 32 * weightedRepCount A 1 k n by omega)
  have hlog_le_rep :
      Real.log (n : ℝ) ≤ 32 * Real.log (k : ℝ) * (weightedRepCount A 1 k n : ℝ) := by
    calc
      Real.log (n : ℝ) ≤ ((2 * (L + 1) : ℕ) : ℝ) * Real.log (k : ℝ) := hlog_le
      _ ≤ (32 * (weightedRepCount A 1 k n : ℝ)) * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_right h2L_le hlogk_pos.le
      _ = 32 * Real.log (k : ℝ) * (weightedRepCount A 1 k n : ℝ) := by ring
  have h32_pos : 0 < 32 * Real.log (k : ℝ) := by positivity
  calc
    1 / (32 * Real.log (k : ℝ)) * Real.log (n : ℝ)
      ≤ 1 / (32 * Real.log (k : ℝ)) *
          (32 * Real.log (k : ℝ) * (weightedRepCount A 1 k n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le_rep (by positivity)
    _ = (weightedRepCount A 1 k n : ℝ) := by field_simp [h32_pos.ne']

/-- Asymptotic `IsBigO` formulation of `R_{1, k}(A, n) ≫ log n`: if `2 ≤ k` and
`weightedRepCount A 1 k n = weightedRepCount Aᶜ 1 k n` holds for all `n ≥ n₀`, then
`Real.log n = O(weightedRepCount A 1 k n)` as `n → ∞`. -/
theorem isBigO_log_weightedRepCount {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ n ≥ n₀, weightedRepCount A 1 k n = weightedRepCount Aᶜ 1 k n) :
    (fun n : ℕ ↦ Real.log (n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (weightedRepCount A 1 k n : ℝ) := by
  obtain ⟨c, hc_pos, N, hN2, hbound⟩ := exists_pos_mul_log_le_weightedRepCount hk hA
  refine Asymptotics.IsBigO.of_bound (1 / c) ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ N) hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hrep_nn : 0 ≤ (weightedRepCount A 1 k n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrep_nn]
  have h := hbound n hn
  calc
    Real.log (n : ℝ) = (1 / c) * (c * Real.log (n : ℝ)) := by field_simp [hc_pos.ne']
    _ ≤ (1 / c) * (weightedRepCount A 1 k n : ℝ) :=
      mul_le_mul_of_nonneg_left h (by positivity)

/-- Concrete instantiation on `yangChenSet k`: for every `2 ≤ k`, there exist `c > 0` and
`N ≥ 2` such that `c * Real.log n ≤ weightedRepCount (yangChenSet k) 1 k n` for all `n ≥ N`. -/
theorem yangChenSet_exists_pos_mul_log_le_weightedRepCount {k : ℕ} (hk : 2 ≤ k) :
    ∃ c > (0 : ℝ), ∃ N ≥ (2 : ℕ), ∀ n ≥ N,
      c * Real.log (n : ℝ) ≤ (weightedRepCount (yangChenSet k) 1 k n : ℝ) :=
  exists_pos_mul_log_le_weightedRepCount hk fun _ hn ↦ yangChenSet_weightedRepCount_eq_compl hk hn

/-- Concrete `IsBigO` instantiation on `yangChenSet k`: for every `2 ≤ k`,
`Real.log n = O(weightedRepCount (yangChenSet k) 1 k n)` as `n → ∞`. -/
theorem yangChenSet_isBigO_log_weightedRepCount {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦ Real.log (n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (weightedRepCount (yangChenSet k) 1 k n : ℝ) :=
  isBigO_log_weightedRepCount hk fun _ hn ↦ yangChenSet_weightedRepCount_eq_compl hk hn

/-- Concrete divergence instantiation on `yangChenSet k`: for every `2 ≤ k`,
`weightedRepCount (yangChenSet k) 1 k n → ∞` as `n → ∞`. -/
theorem yangChenSet_tendsto_weightedRepCount_atTop {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto (weightedRepCount (yangChenSet k) 1 k) Filter.atTop Filter.atTop :=
  tendsto_weightedRepCount_atTop hk fun _ hn ↦ yangChenSet_weightedRepCount_eq_compl hk hn

end MainLowerBound

end Papers.arxiv_2306_16025
