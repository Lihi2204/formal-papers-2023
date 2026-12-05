module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bairrington, "Bonded Trajectories
   of the $3x+\gamma$ Problem", arXiv:2310.07071 (v1), https://arxiv.org/abs/2310.07071.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07071.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Trajectory Identities, Integral Loop Formulas, and Boundedness for $3x+\gamma$

This module formalizes the Chapter 1 and Chapter 2 propositions of `arXiv:2310.07071v1` under
standard Lean axioms: the odd-step indexing and telescoping zero-gap relations, the even-to-odd
trajectory reduction, the closed-form iterate formula for $C_\gamma^N(n)$, the Integral Loop
Formula, cyclic shift invariance along integral loops, loop existence for bounded trajectories,
and concrete counterexamples witnessing the two Chapter 2 statement discrepancies.

## Main declarations

- `Papers.arxiv_2310_07071.oddIndex_zero_of_odd`,
  `Papers.arxiv_2310_07071.leadingZeros_of_odd`,
  `Papers.arxiv_2310_07071.leadingZeros_eq_oddIndex_zero`,
  `Papers.arxiv_2310_07071.even_to_odd_reduction`,
  `Papers.arxiv_2310_07071.zeroGap_even_reduction_last`,
  `Papers.arxiv_2310_07071.loopGapVec_even_reduction`: leading zeros $m_0$, initial odd index
  $i_0$, and reduction $n = 2^{m_0} \tilde{n}$ to an odd iterate $\tilde{n}$ preserving all
  post-odd zero-gaps $m_1, \dots, m_\nu$.
- `Papers.arxiv_2310_07071.zeroGap_eq_oddIndex_sub`,
  `Papers.arxiv_2310_07071.zeroGap_oneCount_eq_sub`,
  `Papers.arxiv_2310_07071.zeroGap_telescope`,
  `Papers.arxiv_2310_07071.leadingZeros_add_sum_loopGapVec_eq_zeroCount`,
  `Papers.arxiv_2310_07071.sum_loopGapVec_eq_zeroCount`: telescoping gap formulas and $\rho$.
- `Papers.arxiv_2310_07071.collatzGamma_iterate_formula_nat`,
  `Papers.arxiv_2310_07071.collatzGamma_iterate_formula_int`,
  `Papers.arxiv_2310_07071.collatzGamma_iterate_formula_general`,
  `Papers.arxiv_2310_07071.collatzGamma_iterate_formula`: closed-form formulas for
  $C_\gamma^N(n)$.
- `Papers.arxiv_2310_07071.oneCount_pos_of_startsIntegralLoopOfLength`,
  `Papers.arxiv_2310_07071.three_pow_lt_two_pow_of_startsIntegralLoopOfLength`,
  `Papers.arxiv_2310_07071.zeroCount_pos_of_startsIntegralLoopOfLength`,
  `Papers.arxiv_2310_07071.three_le_of_startsIntegralLoopOfLength`,
  `Papers.arxiv_2310_07071.two_pow_loopGapVec_mul_integralLoopVec_succ`,
  `Papers.arxiv_2310_07071.startsIntegralLoopOfLength_iterate`,
  `Papers.arxiv_2310_07071.oneCount_iterate_of_loop`,
  `Papers.arxiv_2310_07071.zeroCount_iterate_of_loop`,
  `Papers.arxiv_2310_07071.integralLoopVec_oddIndex_shift`,
  `Papers.arxiv_2310_07071.loopGapVec_oddIndex_shift`: structural bounds, step recurrences,
  and cyclic shift invariance for integral loops.
- `Papers.arxiv_2310_07071.integral_loop_formula_int`,
  `Papers.arxiv_2310_07071.integral_loop_formula`,
  `Papers.arxiv_2310_07071.integral_loop_formula_succ`: the Integral Loop Formula over
  $\mathbb{Z}$ and $\mathbb{R}$.
- `Papers.arxiv_2310_07071.exists_startsIntegralLoop_of_isBoundedTrajectory`,
  `Papers.arxiv_2310_07071.exists_startsIntegralLoopOfLength_of_isBoundedTrajectory`: bounded
  trajectories of positive integers enter integral loops of positive minimal length.
- `Papers.arxiv_2310_07071.example_traj_7_1`,
  `Papers.arxiv_2310_07071.errata_charTrajLiteral_counterexample`,
  `Papers.arxiv_2310_07071.errata_tt_Cg_oneCount_zero_counterexample`: worked trajectory example
  for $\gamma = 1, n = 7$ and counterexamples for `\label{D}` and `\label{tt_Cg}`.

## Source correspondence

- `Thesis_wo_USTC.tex` (`arXiv:2310.07071v1`):
  - `L257`, `L919-922`: `exists_startsIntegralLoop_of_isBoundedTrajectory`.
  - `\label{AAA}` (`L293-305`), `\label{integral_loop_formula}` (`L887-899`):
    `even_to_odd_reduction`, `integral_loop_formula_succ`, `integral_loop_formula`,
    `integral_loop_formula_int`.
  - `\label{tt_Cg}` (`L768-778`, Eq. `\label{tilde_n}`): `collatzGamma_iterate_formula_general`,
    `collatzGamma_iterate_formula`, `collatzGamma_iterate_formula_nat`.
  - `\label{index_seq}` (`L932-934`), `\label{telescope}` (`L953-961`, Eq. `\label{a_s}`):
    `oddIndex_zero_of_odd`, `zeroGap_eq_oddIndex_sub`, `zeroGap_oneCount_eq_sub`,
    `zeroGap_telescope`, `sum_loopGapVec_eq_zeroCount`.

## Formalization Notes

1. Definition `\label{D}` (`L740`) writes
   $\chi_\gamma^{k+1}(n) = \chi_\gamma \circ C_\gamma^{k+1}(n)$ instead of
   $\chi_\gamma \circ C_\gamma^k(n)$; `errata_charTrajLiteral_counterexample` shows that the
   literal formula falsifies the Integral Loop Formula on $\gamma = 1, n = 1, N = 2$.
2. Proposition `\label{tt_Cg}` (`L776`, Eq. `\label{tilde_n}`) separates $3^{\nu-1}$ from
   $\sum_{r=0}^{\nu-1} 3^{\nu-1-r} 2^{\sum_{j=1}^r m_j}$, requiring $\nu \ge 1$; for $\nu = 0$
   ($\gamma = 1, n = 2, N = 1$), `errata_tt_Cg_oneCount_zero_counterexample` proves $4/3 \ne 1$,
   whereas `collatzGamma_iterate_formula_general` holds unconditionally for all $\nu \ge 0$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2310_07071

/-! ### Leading Zeros, Indexing Sequence, and Telescoping Zero-Gaps -/

private lemma charTraj_add (γ n i k : ℕ) :
    charTraj γ n (i + k) = charTraj γ ((collatzGamma γ)^[k] n) i := by
  rw [charTraj_def, charTraj_def, Function.iterate_add_apply]

private lemma mem_oneIndicesFinset_iff_exists_oddIndex {γ n len i : ℕ} :
    i ∈ oneIndicesFinset γ n len ↔
      ∃ j : Fin (oneCount γ n len), oddIndex γ n len j = i := by
  rw [← Finset.mem_coe,
    ← Finset.range_orderEmbOfFin (oneIndicesFinset γ n len) (oneCount_def γ n len).symm,
    Set.mem_range]
  simp only [oddIndex_def]

private lemma oddIndex_lt_iff {γ n len : ℕ} {a b : Fin (oneCount γ n len)} :
    oddIndex γ n len a < oddIndex γ n len b ↔ a.val < b.val :=
  (oddIndex_strictMono γ n len).lt_iff_lt.trans Fin.lt_def

private lemma oddIndex_le_iff {γ n len : ℕ} {a b : Fin (oneCount γ n len)} :
    oddIndex γ n len a ≤ oddIndex γ n len b ↔ a.val ≤ b.val :=
  (oddIndex_strictMono γ n len).le_iff_le.trans Fin.le_def

private lemma charTraj_eq_zero_of_not_mem_oneIndicesFinset {γ n len i : ℕ}
    (hi : i < len) (hnot : i ∉ oneIndicesFinset γ n len) : charTraj γ n i = 0 := by
  rcases charTraj_zero_or_one γ n i with h0 | h1
  · exact h0
  · exact absurd (mem_oneIndicesFinset.mpr ⟨hi, h1⟩) hnot

private lemma charTraj_eq_zero_of_lt_oddIndex_zero {γ n len i : ℕ}
    (hν : 0 < oneCount γ n len) (hi : i < oddIndex γ n len ⟨0, hν⟩) :
    charTraj γ n i = 0 := by
  refine charTraj_eq_zero_of_not_mem_oneIndicesFinset
    (lt_trans hi (oddIndex_lt_len γ n len ⟨0, hν⟩)) (fun hmem ↦ ?_)
  obtain ⟨j, rfl⟩ := mem_oneIndicesFinset_iff_exists_oddIndex.mp hmem
  have hle : oddIndex γ n len ⟨0, hν⟩ ≤ oddIndex γ n len j := oddIndex_le_iff.mpr (Nat.zero_le _)
  omega

/-- If $n$ is odd and the prefix has at least one odd term, the initial odd index $i_0$ is $0$. -/
theorem oddIndex_zero_of_odd {γ n len : ℕ} (hn : Odd n) (hν : 0 < oneCount γ n len) :
    oddIndex γ n len ⟨0, hν⟩ = 0 := by
  by_contra hne
  have h0 := charTraj_eq_zero_of_lt_oddIndex_zero hν (Nat.pos_of_ne_zero hne)
  have h1 := (charTraj_eq_one_iff γ n 0).mpr hn
  omega

/-- If $n$ is odd, the count $m_0$ of leading zeros in any prefix is $0$. -/
theorem leadingZeros_of_odd {γ n len : ℕ} (hn : Odd n) : leadingZeros γ n len = 0 := by
  rw [leadingZeros_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hall
  have h0 := hall 0 (Nat.zero_le i)
  have h1 := (charTraj_eq_one_iff γ n 0).mpr hn
  omega

/-- When $\nu > 0$, the leading-zero count $m_0$ equals the first odd-step index $i_0$. -/
theorem leadingZeros_eq_oddIndex_zero {γ n len : ℕ} (hν : 0 < oneCount γ n len) :
    leadingZeros γ n len = oddIndex γ n len ⟨0, hν⟩ := by
  rw [leadingZeros_def]
  have hset : (Finset.range len).filter (fun i ↦ ∀ k ≤ i, charTraj γ n k = 0) =
      Finset.range (oddIndex γ n len ⟨0, hν⟩) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun hi ↦ ⟨lt_trans hi (oddIndex_lt_len γ n len ⟨0, hν⟩),
      fun k hk ↦ charTraj_eq_zero_of_lt_oddIndex_zero hν (by omega)⟩⟩
    by_contra hge
    have h0 := hall (oddIndex γ n len ⟨0, hν⟩) (by omega)
    have h1 := charTraj_oddIndex γ n len ⟨0, hν⟩
    omega
  rw [hset, Finset.card_range]

/-- For $1 \le j < \nu$, the $j$-th zero-gap satisfies $m_j = i_j - i_{j-1} - 1$. -/
theorem zeroGap_eq_oddIndex_sub {γ n N j : ℕ} (hj1 : 1 ≤ j) (hj : j < oneCount γ n N) :
    zeroGap γ n N j = oddIndex γ n N ⟨j, hj⟩ - oddIndex γ n N ⟨j - 1, by omega⟩ - 1 := by
  have hj0 : j ≠ 0 := by omega
  rw [zeroGap_def]; simp only [hj0, hj, ↓reduceIte, ↓reduceDIte]
  have hfilt : (Finset.Ioo (oddIndex γ n N ⟨j - 1, by omega⟩)
        (oddIndex γ n N ⟨j, hj⟩)).filter (fun i ↦ charTraj γ n i = 0) =
      Finset.Ioo (oddIndex γ n N ⟨j - 1, by omega⟩) (oddIndex γ n N ⟨j, hj⟩) := by
    rw [Finset.filter_eq_self]; intro i hi; rw [Finset.mem_Ioo] at hi
    refine charTraj_eq_zero_of_not_mem_oneIndicesFinset
      (lt_trans hi.2 (oddIndex_lt_len γ n N ⟨j, hj⟩)) (fun hmem ↦ ?_)
    obtain ⟨k, rfl⟩ := mem_oneIndicesFinset_iff_exists_oddIndex.mp hmem
    have hk1 := oddIndex_lt_iff.mp hi.1
    have hk2 := oddIndex_lt_iff.mp hi.2
    simp only at hk1 hk2; omega
  rw [hfilt, Nat.card_Ioo]

/-- When $\nu > 0$, the trailing zero-gap satisfies $m_\nu = N - 1 - i_{\nu - 1}$. -/
theorem zeroGap_oneCount_eq_sub {γ n N : ℕ} (hν : 0 < oneCount γ n N) :
    zeroGap γ n N (oneCount γ n N) =
      N - 1 - oddIndex γ n N ⟨oneCount γ n N - 1, by omega⟩ := by
  have hj0 : oneCount γ n N ≠ 0 := by omega
  rw [zeroGap_def]; simp only [hj0, lt_irrefl, hν, and_self, ↓reduceIte, ↓reduceDIte]
  have hfilt : (Finset.Ico (oddIndex γ n N ⟨oneCount γ n N - 1, by omega⟩ + 1) N).filter
        (fun i ↦ charTraj γ n i = 0) =
      Finset.Ico (oddIndex γ n N ⟨oneCount γ n N - 1, by omega⟩ + 1) N := by
    rw [Finset.filter_eq_self]; intro i hi; rw [Finset.mem_Ico] at hi
    refine charTraj_eq_zero_of_not_mem_oneIndicesFinset hi.2 (fun hmem ↦ ?_)
    obtain ⟨k, rfl⟩ := mem_oneIndicesFinset_iff_exists_oddIndex.mp hmem
    have hk := oddIndex_lt_iff.mp (show oddIndex γ n N ⟨oneCount γ n N - 1, by omega⟩ <
      oddIndex γ n N k by omega)
    simp only at hk; omega
  rw [hfilt, Nat.card_Ico]; omega

/-- Partition of $\rho$ into leading zeros $m_0$ and post-odd zero-gaps $(m_1, \dots, m_\nu)$
whenever $\nu > 0$. -/
theorem leadingZeros_add_sum_loopGapVec_eq_zeroCount {γ n len : ℕ}
    (hν : 0 < oneCount γ n len) :
    leadingZeros γ n len + ∑ j : Fin (oneCount γ n len), loopGapVec γ n len j =
      zeroCount γ n len := by
  let g : ℕ → ℤ := fun k ↦
    if hk : k < oneCount γ n len then (oddIndex γ n len ⟨k, hk⟩ : ℤ) else (len : ℤ)
  have hstep : ∀ r ∈ Finset.range (oneCount γ n len),
      g (r + 1) - g r = (zeroGap γ n len (r + 1) : ℤ) + 1 := by
    intro r hr; rw [Finset.mem_range] at hr
    by_cases hr1 : r + 1 < oneCount γ n len
    · simp only [g, hr, hr1, ↓reduceDIte]
      have hgap := zeroGap_eq_oddIndex_sub (γ := γ) (n := n) (N := len) (j := r + 1) (by omega) hr1
      have hmono : oddIndex γ n len ⟨r, hr⟩ < oddIndex γ n len ⟨r + 1, hr1⟩ :=
        oddIndex_lt_iff.mpr (by simp)
      have hidx : (⟨r + 1 - 1, by omega⟩ : Fin (oneCount γ n len)) = ⟨r, hr⟩ := by ext; simp
      rw [hidx] at hgap; omega
    · have hreq : r + 1 = oneCount γ n len := by omega
      simp only [g, hr, hr1, ↓reduceDIte]
      have hgap := zeroGap_oneCount_eq_sub (γ := γ) (n := n) (N := len) hν
      have hlt := oddIndex_lt_len γ n len ⟨oneCount γ n len - 1, by omega⟩
      have hidx : (⟨r, hr⟩ : Fin (oneCount γ n len)) = ⟨oneCount γ n len - 1, by omega⟩ := by
        ext; simp; omega
      rw [hidx, hreq, hgap]; omega
  have hsum := Finset.sum_range_sub g (oneCount γ n len)
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib] at hsum
  simp only [g, hν, lt_irrefl, ↓reduceDIte, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hsum
  have hfin : ∑ j : Fin (oneCount γ n len), loopGapVec γ n len j =
      ∑ r ∈ Finset.range (oneCount γ n len), zeroGap γ n len (r + 1) := by
    simp only [loopGapVec_apply]
    exact Fin.sum_univ_eq_sum_range (fun r ↦ zeroGap γ n len (r + 1)) (oneCount γ n len)
  have hcast : (∑ r ∈ Finset.range (oneCount γ n len), (zeroGap γ n len (r + 1) : ℤ)) =
      ((∑ j : Fin (oneCount γ n len), loopGapVec γ n len j : ℕ) : ℤ) := by
    rw [hfin, Nat.cast_sum]
  rw [hcast] at hsum
  have hm0 := leadingZeros_eq_oddIndex_zero hν
  have hpart := zeroCount_add_oneCount γ n len
  omega

/-- For an odd starting integer $n$, the sum of the $\nu$ post-odd zero-gaps equals $\rho$. -/
theorem sum_loopGapVec_eq_zeroCount {γ n len : ℕ} (hn : Odd n) :
    ∑ j : Fin (oneCount γ n len), loopGapVec γ n len j = zeroCount γ n len := by
  rcases Nat.eq_zero_or_pos (oneCount γ n len) with h0 | hν
  · rcases Nat.eq_zero_or_pos len with rfl | hlen
    · have hp := zeroCount_add_oneCount γ n 0
      simp [show zeroCount γ n 0 = 0 by omega, h0]
    · exfalso
      have hpos : 0 < oneCount γ n len := by
        rw [oneCount_def]
        exact Finset.card_pos.mpr ⟨0, mem_oneIndicesFinset.mpr
          ⟨hlen, (charTraj_eq_one_iff γ n 0).mpr hn⟩⟩
      omega
  · have h := leadingZeros_add_sum_loopGapVec_eq_zeroCount hν
    rw [leadingZeros_of_odd hn, zero_add] at h; exact h

private lemma two_pow_mul_iterate_of_charTraj_eq_zero {γ x m : ℕ}
    (h : ∀ k < m, charTraj γ x k = 0) :
    2 ^ m * (collatzGamma γ)^[m] x = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : Even ((collatzGamma γ)^[m] x) :=
      (charTraj_eq_zero_iff γ x m).mp (h m (Nat.lt_succ_self m))
    rw [Function.iterate_succ_apply', collatzGamma_of_even γ hm, pow_succ, mul_assoc]
    obtain ⟨q, hq⟩ := hm
    rw [show 2 * (((collatzGamma γ)^[m] x) / 2) = (collatzGamma γ)^[m] x by omega]
    exact ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk))

/-- Even-to-odd prefix reduction: after $m_0 = \mathrm{leadingZeros}(\gamma, n, \mathrm{len})$
halving steps, $\tilde{n} = C_\gamma^{m_0}(n)$ is odd, satisfies $n = 2^{m_0} \tilde{n}$,
preserves $\nu$ and all interior zero-gaps $m_1, \dots, m_{\nu-1}$, and reduces $\rho$ by $m_0$. -/
theorem even_to_odd_reduction {γ n len : ℕ} (hν : 0 < oneCount γ n len) :
    leadingZeros γ n len < len ∧
    Odd ((collatzGamma γ)^[leadingZeros γ n len] n) ∧
    n = 2 ^ leadingZeros γ n len * (collatzGamma γ)^[leadingZeros γ n len] n ∧
    oneCount γ ((collatzGamma γ)^[leadingZeros γ n len] n) (len - leadingZeros γ n len) =
      oneCount γ n len ∧
    zeroCount γ ((collatzGamma γ)^[leadingZeros γ n len] n) (len - leadingZeros γ n len) =
      zeroCount γ n len - leadingZeros γ n len ∧
    (∀ j : ℕ, 1 ≤ j → j < oneCount γ n len →
      zeroGap γ n len j =
        zeroGap γ ((collatzGamma γ)^[leadingZeros γ n len] n) (len - leadingZeros γ n len) j) := by
  set m₀ := leadingZeros γ n len
  set n' := (collatzGamma γ)^[m₀] n
  have hm₀_eq : m₀ = oddIndex γ n len ⟨0, hν⟩ := leadingZeros_eq_oddIndex_zero hν
  have hm₀_lt : m₀ < len := hm₀_eq ▸ oddIndex_lt_len γ n len ⟨0, hν⟩
  have hn'_odd : Odd n' := by
    dsimp only [n']; rw [hm₀_eq]; exact odd_iterate_oddIndex γ n len ⟨0, hν⟩
  have hn_eq : n = 2 ^ m₀ * n' :=
    (two_pow_mul_iterate_of_charTraj_eq_zero
      (fun k hk ↦ charTraj_eq_zero_of_lt_oddIndex_zero hν (hm₀_eq ▸ hk))).symm
  have hset : oneIndicesFinset γ n len =
      (oneIndicesFinset γ n' (len - m₀)).map (addRightEmbedding m₀) := by
    ext i; simp only [mem_oneIndicesFinset, Finset.mem_map, addRightEmbedding_apply]
    refine ⟨fun ⟨hi_lt, hi_one⟩ ↦ ?_, fun ⟨k, ⟨hk_lt, hk_one⟩, hi_eq⟩ ↦
      ⟨by omega, by rw [← hi_eq, charTraj_add γ n k m₀]; exact hk_one⟩⟩
    have hm₀_le : m₀ ≤ i := by
      by_contra hlt
      have h0 := charTraj_eq_zero_of_lt_oddIndex_zero hν
        (show i < oddIndex γ n len ⟨0, hν⟩ by omega)
      omega
    refine ⟨i - m₀, ⟨by omega, ?_⟩, by omega⟩
    rw [← charTraj_add γ n (i - m₀) m₀, Nat.sub_add_cancel hm₀_le]; exact hi_one
  have hone : oneCount γ n' (len - m₀) = oneCount γ n len := by
    rw [oneCount_def γ n len, hset, Finset.card_map, ← oneCount_def]
  have hzero : zeroCount γ n' (len - m₀) = zeroCount γ n len - m₀ := by
    have hp1 := zeroCount_add_oneCount γ n len
    have hp2 := zeroCount_add_oneCount γ n' (len - m₀)
    omega
  let f : Fin (oneCount γ n len) → ℕ :=
    fun j ↦ oddIndex γ n' (len - m₀) (j.cast hone.symm) + m₀
  have hf_mem : ∀ j, f j ∈ oneIndicesFinset γ n len := fun j ↦ by
    rw [hset, Finset.mem_map]
    exact ⟨oddIndex γ n' (len - m₀) (j.cast hone.symm),
      mem_oneIndicesFinset.mpr ⟨oddIndex_lt_len _ _ _ _, charTraj_oddIndex _ _ _ _⟩, rfl⟩
  have hf_mono : StrictMono f := fun a b hab ↦
    Nat.add_lt_add_right ((oddIndex_strictMono γ n' (len - m₀)) (by simpa using hab)) m₀
  have huniq := Finset.orderEmbOfFin_unique (oneCount_def γ n len).symm hf_mem hf_mono
  have hodd_shift : ∀ j : Fin (oneCount γ n len), oddIndex γ n len j = f j := fun j ↦ by
    rw [oddIndex_def]; exact (congrFun huniq j).symm
  refine ⟨hm₀_lt, hn'_odd, hn_eq, hone, hzero, fun j hj1 hjlt ↦ ?_⟩
  have hjlt' : j < oneCount γ n' (len - m₀) := hone ▸ hjlt
  rw [zeroGap_eq_oddIndex_sub hj1 hjlt, zeroGap_eq_oddIndex_sub hj1 hjlt',
    hodd_shift ⟨j, hjlt⟩, hodd_shift ⟨j - 1, by omega⟩]
  simp only [f, Fin.cast_mk]; omega

/-- Even-to-odd prefix reduction preserves the final trailing zero-gap $m_\nu$, completing item
(2) of `\label{tt_Cg}` and `\label{integral_loop_formula}`. -/
theorem zeroGap_even_reduction_last {γ n len : ℕ} (hν : 0 < oneCount γ n len) :
    zeroGap γ n len (oneCount γ n len) =
      zeroGap γ ((collatzGamma γ)^[leadingZeros γ n len] n) (len - leadingZeros γ n len)
        (oneCount γ ((collatzGamma γ)^[leadingZeros γ n len] n) (len - leadingZeros γ n len)) := by
  set m₀ := leadingZeros γ n len
  set n' := (collatzGamma γ)^[m₀] n
  obtain ⟨hm₀_lt, _, _, hone, _, _⟩ := even_to_odd_reduction hν
  have hm₀_lt' : m₀ < len := hm₀_lt
  have hone' : oneCount γ n' (len - m₀) = oneCount γ n len := hone
  have hν' : 0 < oneCount γ n' (len - m₀) := hone' ▸ hν
  have hm₀_eq : m₀ = oddIndex γ n len ⟨0, hν⟩ := leadingZeros_eq_oddIndex_zero hν
  have hset : oneIndicesFinset γ n len =
      (oneIndicesFinset γ n' (len - m₀)).map (addRightEmbedding m₀) := by
    ext i; simp only [mem_oneIndicesFinset, Finset.mem_map, addRightEmbedding_apply]
    refine ⟨fun ⟨hi_lt, hi_one⟩ ↦ ?_, fun ⟨k, ⟨hk_lt, hk_one⟩, hi_eq⟩ ↦
      ⟨by omega, by rw [← hi_eq, charTraj_add γ n k m₀]; exact hk_one⟩⟩
    have hm₀_le : m₀ ≤ i := by
      by_contra hlt
      have h0 := charTraj_eq_zero_of_lt_oddIndex_zero hν
        (show i < oddIndex γ n len ⟨0, hν⟩ by omega)
      omega
    refine ⟨i - m₀, ⟨by omega, ?_⟩, by omega⟩
    rw [← charTraj_add γ n (i - m₀) m₀, Nat.sub_add_cancel hm₀_le]; exact hi_one
  let f : Fin (oneCount γ n len) → ℕ :=
    fun j ↦ oddIndex γ n' (len - m₀) (j.cast hone'.symm) + m₀
  have hf_mem : ∀ j, f j ∈ oneIndicesFinset γ n len := fun j ↦ by
    rw [hset, Finset.mem_map]
    exact ⟨oddIndex γ n' (len - m₀) (j.cast hone'.symm),
      mem_oneIndicesFinset.mpr ⟨oddIndex_lt_len _ _ _ _, charTraj_oddIndex _ _ _ _⟩, rfl⟩
  have hf_mono : StrictMono f := fun a b hab ↦
    Nat.add_lt_add_right ((oddIndex_strictMono γ n' (len - m₀)) (by simpa using hab)) m₀
  have huniq := Finset.orderEmbOfFin_unique (oneCount_def γ n len).symm hf_mem hf_mono
  have hodd_last : oddIndex γ n len ⟨oneCount γ n len - 1, by omega⟩ =
      oddIndex γ n' (len - m₀) ⟨oneCount γ n' (len - m₀) - 1, by omega⟩ + m₀ := by
    have h1 : oddIndex γ n len ⟨oneCount γ n len - 1, by omega⟩ =
        f ⟨oneCount γ n len - 1, by omega⟩ := by
      rw [oddIndex_def]; exact (congrFun huniq _).symm
    rw [h1]
    simp only [f]
    have hcast : (⟨oneCount γ n len - 1, by omega⟩ : Fin (oneCount γ n len)).cast hone'.symm =
        ⟨oneCount γ n' (len - m₀) - 1, by omega⟩ := by
      ext; simp [hone']
    rw [hcast]
  have hlt_last' := oddIndex_lt_len γ n' (len - m₀) ⟨oneCount γ n' (len - m₀) - 1, by omega⟩
  rw [zeroGap_oneCount_eq_sub hν, zeroGap_oneCount_eq_sub hν', hodd_last]
  omega

/-- Even-to-odd prefix reduction preserves all post-odd zero-gaps $m_1, \dots, m_\nu$ in
`loopGapVec`. -/
theorem loopGapVec_even_reduction {γ n len : ℕ} (hν : 0 < oneCount γ n len)
    (j : Fin (oneCount γ n len)) :
    loopGapVec γ n len j =
      loopGapVec γ ((collatzGamma γ)^[leadingZeros γ n len] n) (len - leadingZeros γ n len)
        (j.cast (even_to_odd_reduction hν).2.2.2.1.symm) := by
  have hone := (even_to_odd_reduction hν).2.2.2.1
  have hinterior := (even_to_odd_reduction hν).2.2.2.2.2
  simp only [loopGapVec_apply, Fin.val_cast]
  rcases Nat.lt_or_ge (j.val + 1) (oneCount γ n len) with hjlt | hjge
  · exact hinterior (j.val + 1) (by omega) hjlt
  · have hjeq : j.val + 1 = oneCount γ n len := by omega
    rw [hjeq, zeroGap_even_reduction_last hν, hone]

/-! ### Closed-Form Iterate Formula for $C_\gamma^N(n)$ -/

private lemma zeroIndicesFinset_succ (γ n N : ℕ) :
    zeroIndicesFinset γ n (N + 1) =
      if charTraj γ n N = 0 then insert N (zeroIndicesFinset γ n N)
      else zeroIndicesFinset γ n N := by
  simp [zeroIndicesFinset_def, Finset.range_add_one, Finset.filter_insert]

private lemma oneIndicesFinset_succ (γ n N : ℕ) :
    oneIndicesFinset γ n (N + 1) =
      if charTraj γ n N = 1 then insert N (oneIndicesFinset γ n N)
      else oneIndicesFinset γ n N := by
  simp [oneIndicesFinset_def, Finset.range_add_one, Finset.filter_insert]

/-- Cleared natural-number form of the $N$-step iterate formula for $C_\gamma^N(n)$, valid
unconditionally for all $\gamma, n, N \in \mathbb{N}$ including $\nu = 0$. -/
theorem collatzGamma_iterate_formula_nat (γ n N : ℕ) :
    2 ^ zeroCount γ n N * (collatzGamma γ)^[N] n =
      3 ^ oneCount γ n N * n +
        γ * 2 ^ leadingZeros γ n N *
          ∑ r ∈ Finset.range (oneCount γ n N),
            3 ^ (oneCount γ n N - 1 - r) *
              2 ^ (∑ j ∈ Finset.Icc 1 r, zeroGap γ n N j) := by
  induction N with
  | zero =>
    have hp := zeroCount_add_oneCount γ n 0
    simp [show zeroCount γ n 0 = 0 by omega, show oneCount γ n 0 = 0 by omega]
  | succ N ih =>
    rcases Nat.even_or_odd ((collatzGamma γ)^[N] n) with heven | hodd
    · have hct0 : charTraj γ n N = 0 := (charTraj_eq_zero_iff γ n N).mpr heven
      have hct_ne1 : charTraj γ n N ≠ 1 := by omega
      have hz_succ : zeroCount γ n (N + 1) = zeroCount γ n N + 1 := by
        rw [zeroCount_def, zeroIndicesFinset_succ]; simp only [hct0, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp [mem_zeroIndicesFinset]), ← zeroCount_def]
      have ho_set : oneIndicesFinset γ n (N + 1) = oneIndicesFinset γ n N := by
        rw [oneIndicesFinset_succ]; simp [hct_ne1]
      have ho_succ : oneCount γ n (N + 1) = oneCount γ n N := by
        rw [oneCount_def, ho_set, ← oneCount_def]
      let f : Fin (oneCount γ n (N + 1)) → ℕ := fun j ↦ oddIndex γ n N (j.cast ho_succ)
      have hf_mem : ∀ j, f j ∈ oneIndicesFinset γ n (N + 1) := fun j ↦ by
        rw [ho_set]
        exact mem_oneIndicesFinset.mpr ⟨oddIndex_lt_len _ _ _ _, charTraj_oddIndex _ _ _ _⟩
      have hf_mono : StrictMono f := fun a b hab ↦
        (oddIndex_strictMono γ n N) (by simpa using hab)
      have huniq := Finset.orderEmbOfFin_unique (oneCount_def γ n (N + 1)).symm hf_mem hf_mono
      have hodd_eq : ∀ j : Fin (oneCount γ n (N + 1)), oddIndex γ n (N + 1) j = f j := fun j ↦ by
        rw [oddIndex_def]; exact (congrFun huniq j).symm
      have hlhs : 2 ^ zeroCount γ n (N + 1) * (collatzGamma γ)^[N + 1] n =
          2 ^ zeroCount γ n N * (collatzGamma γ)^[N] n := by
        rw [hz_succ, Function.iterate_succ_apply', collatzGamma_of_even γ heven, pow_succ,
          mul_assoc]
        obtain ⟨q, hq⟩ := heven
        rw [show 2 * (((collatzGamma γ)^[N] n) / 2) = (collatzGamma γ)^[N] n by omega]
      rw [hlhs, ih, ho_succ]
      rcases Nat.eq_zero_or_pos (oneCount γ n N) with hν0 | hν
      · simp [hν0]
      · have hm0 : leadingZeros γ n (N + 1) = leadingZeros γ n N := by
          rw [leadingZeros_eq_oddIndex_zero (ho_succ ▸ hν), leadingZeros_eq_oddIndex_zero hν,
            hodd_eq ⟨0, ho_succ ▸ hν⟩]; rfl
        have hsum_eq : ∑ r ∈ Finset.range (oneCount γ n N),
              3 ^ (oneCount γ n N - 1 - r) * 2 ^ (∑ j ∈ Finset.Icc 1 r, zeroGap γ n N j) =
            ∑ r ∈ Finset.range (oneCount γ n N),
              3 ^ (oneCount γ n N - 1 - r) * 2 ^ (∑ j ∈ Finset.Icc 1 r, zeroGap γ n (N + 1) j) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          have hinner : ∑ j ∈ Finset.Icc 1 r, zeroGap γ n N j =
              ∑ j ∈ Finset.Icc 1 r, zeroGap γ n (N + 1) j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_Icc] at hj
            have hjlt : j < oneCount γ n N := by omega
            have hjlt' : j < oneCount γ n (N + 1) := ho_succ ▸ hjlt
            rw [zeroGap_eq_oddIndex_sub hj.1 hjlt, zeroGap_eq_oddIndex_sub hj.1 hjlt',
              hodd_eq ⟨j, hjlt'⟩, hodd_eq ⟨j - 1, by omega⟩]; rfl
          rw [hinner]
        rw [hm0, hsum_eq]
    · have hct1 : charTraj γ n N = 1 := (charTraj_eq_one_iff γ n N).mpr hodd
      have hct_ne0 : charTraj γ n N ≠ 0 := by omega
      have hz_succ : zeroCount γ n (N + 1) = zeroCount γ n N := by
        rw [zeroCount_def, zeroIndicesFinset_succ]; simp [hct_ne0, ← zeroCount_def]
      have ho_set : oneIndicesFinset γ n (N + 1) = insert N (oneIndicesFinset γ n N) := by
        rw [oneIndicesFinset_succ]; simp [hct1]
      have ho_succ : oneCount γ n (N + 1) = oneCount γ n N + 1 := by
        rw [oneCount_def, ho_set,
          Finset.card_insert_of_notMem (by simp [mem_oneIndicesFinset]), ← oneCount_def]
      let f : Fin (oneCount γ n (N + 1)) → ℕ := fun j ↦
        if hj : j.val < oneCount γ n N then oddIndex γ n N ⟨j.val, hj⟩ else N
      have hf_mem : ∀ j, f j ∈ oneIndicesFinset γ n (N + 1) := fun j ↦ by
        rw [ho_set, Finset.mem_insert]
        by_cases hj : j.val < oneCount γ n N
        · simp only [f, hj, ↓reduceDIte]
          exact Or.inr (mem_oneIndicesFinset.mpr
            ⟨oddIndex_lt_len _ _ _ _, charTraj_oddIndex _ _ _ _⟩)
        · simp [f, hj]
      have hf_mono : StrictMono f := fun a b hab ↦ by
        by_cases hb : b.val < oneCount γ n N
        · have ha : a.val < oneCount γ n N := lt_trans hab hb
          simp only [f, ha, hb, ↓reduceDIte]; exact (oddIndex_strictMono γ n N) hab
        · have ha : a.val < oneCount γ n N := by omega
          simp only [f, ha, hb, ↓reduceDIte]; exact oddIndex_lt_len γ n N ⟨a.val, ha⟩
      have huniq := Finset.orderEmbOfFin_unique (oneCount_def γ n (N + 1)).symm hf_mem hf_mono
      have hodd_eq : ∀ j : Fin (oneCount γ n (N + 1)), oddIndex γ n (N + 1) j = f j := fun j ↦ by
        rw [oddIndex_def]; exact (congrFun huniq j).symm
      rw [hz_succ, Function.iterate_succ_apply', collatzGamma_of_odd γ hodd,
        show 2 ^ zeroCount γ n N * (3 * (collatzGamma γ)^[N] n + γ) =
          3 * (2 ^ zeroCount γ n N * (collatzGamma γ)^[N] n) + γ * 2 ^ zeroCount γ n N by ring,
        ih, ho_succ]
      rcases Nat.eq_zero_or_pos (oneCount γ n N) with hν0 | hν
      · have hp := zeroCount_add_oneCount γ n N
        have hzN : zeroCount γ n N = N := by omega
        have hm0 : leadingZeros γ n (N + 1) = N := by
          rw [leadingZeros_eq_oddIndex_zero (by omega), hodd_eq ⟨0, by omega⟩]; simp [f, hν0]
        simp [hν0, hzN, hm0]
      · have hm0 : leadingZeros γ n (N + 1) = leadingZeros γ n N := by
          rw [leadingZeros_eq_oddIndex_zero (by omega), leadingZeros_eq_oddIndex_zero hν,
            hodd_eq ⟨0, by omega⟩]; simp [f, hν]
        have hgap_eq : ∀ j ∈ Finset.Icc 1 (oneCount γ n N),
            zeroGap γ n (N + 1) j = zeroGap γ n N j := by
          intro j hj; rw [Finset.mem_Icc] at hj
          have hjlt' : j < oneCount γ n (N + 1) := by omega
          rw [zeroGap_eq_oddIndex_sub hj.1 hjlt']
          rcases eq_or_lt_of_le hj.2 with rfl | hjlt
          · rw [zeroGap_oneCount_eq_sub hν, hodd_eq ⟨oneCount γ n N, hjlt'⟩,
              hodd_eq ⟨oneCount γ n N - 1, by omega⟩]
            have hlt_sub : oneCount γ n N - 1 < oneCount γ n N := by omega
            simp only [f, lt_irrefl, hlt_sub, ↓reduceDIte]; omega
          · rw [zeroGap_eq_oddIndex_sub hj.1 hjlt, hodd_eq ⟨j, hjlt'⟩,
              hodd_eq ⟨j - 1, by omega⟩]
            have hlt_sub : j - 1 < oneCount γ n N := by omega
            simp only [f, hjlt, hlt_sub, ↓reduceDIte]
        have hsum_gaps : leadingZeros γ n N +
            ∑ j ∈ Finset.Icc 1 (oneCount γ n N), zeroGap γ n (N + 1) j = zeroCount γ n N := by
          rw [Finset.sum_congr rfl hgap_eq, ← leadingZeros_add_sum_loopGapVec_eq_zeroCount hν]
          congr 1
          have h1 : Finset.Icc 1 (oneCount γ n N) = Finset.Ico 1 (oneCount γ n N + 1) := rfl
          have h2 := Fin.sum_univ_eq_sum_range (fun r ↦ zeroGap γ n N (r + 1)) (oneCount γ n N)
          rw [h1, Finset.sum_Ico_eq_sum_range]
          simp only [loopGapVec_apply]; rw [h2, Nat.add_sub_cancel]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [Nat.add_comm]
        rw [hm0, Finset.sum_range_succ]
        have hterm_prev : ∑ x ∈ Finset.range (oneCount γ n N),
              3 ^ (oneCount γ n N + 1 - 1 - x) *
                2 ^ (∑ j ∈ Finset.Icc 1 x, zeroGap γ n (N + 1) j) =
            3 * ∑ x ∈ Finset.range (oneCount γ n N),
              3 ^ (oneCount γ n N - 1 - x) *
                2 ^ (∑ j ∈ Finset.Icc 1 x, zeroGap γ n N j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          have hexp : oneCount γ n N + 1 - 1 - r = (oneCount γ n N - 1 - r) + 1 := by omega
          have hsub : ∑ j ∈ Finset.Icc 1 r, zeroGap γ n (N + 1) j =
              ∑ j ∈ Finset.Icc 1 r, zeroGap γ n N j :=
            Finset.sum_congr rfl fun j hj ↦ hgap_eq j
              (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2
                (Nat.le_of_lt hr)⟩)
          rw [hexp, pow_succ', hsub, mul_assoc]
        have hpow2 : 2 ^ leadingZeros γ n N *
            2 ^ (∑ j ∈ Finset.Icc 1 (oneCount γ n N), zeroGap γ n (N + 1) j) =
              2 ^ zeroCount γ n N := by rw [← pow_add, hsum_gaps]
        rw [hterm_prev, show 3 ^ (oneCount γ n N + 1 - 1 - oneCount γ n N) = 1 by simp,
          one_mul, pow_succ']
        calc 3 * (3 ^ oneCount γ n N * n + γ * 2 ^ leadingZeros γ n N *
                ∑ r ∈ Finset.range (oneCount γ n N),
                  3 ^ (oneCount γ n N - 1 - r) * 2 ^ ∑ j ∈ Finset.Icc 1 r, zeroGap γ n N j) +
              γ * 2 ^ zeroCount γ n N
          _ = 3 * 3 ^ oneCount γ n N * n + γ * 2 ^ leadingZeros γ n N *
                (3 * ∑ x ∈ Finset.range (oneCount γ n N),
                  3 ^ (oneCount γ n N - 1 - x) * 2 ^ ∑ j ∈ Finset.Icc 1 x, zeroGap γ n N j) +
              γ * (2 ^ leadingZeros γ n N *
                2 ^ ∑ j ∈ Finset.Icc 1 (oneCount γ n N), zeroGap γ n (N + 1) j) := by
              rw [hpow2]; ring
          _ = _ := by ring

/-- Cleared integer form of the $N$-step iterate formula for $C_\gamma^N(n)$. -/
theorem collatzGamma_iterate_formula_int (γ n N : ℕ) :
    (2 : ℤ) ^ zeroCount γ n N * ((collatzGamma γ)^[N] n : ℤ) =
      (3 : ℤ) ^ oneCount γ n N * (n : ℤ) +
        (γ : ℤ) * (2 : ℤ) ^ leadingZeros γ n N *
          ∑ r ∈ Finset.range (oneCount γ n N),
            (3 : ℤ) ^ (oneCount γ n N - 1 - r) *
              (2 : ℤ) ^ (∑ j ∈ Finset.Icc 1 r, zeroGap γ n N j) := by
  exact_mod_cast collatzGamma_iterate_formula_nat γ n N

/-- Closed-form formula over $\mathbb{R}$ for $C_\gamma^N(n)$, valid unconditionally for all
$\nu = \mathrm{oneCount}(\gamma, n, N) \ge 0$. -/
theorem collatzGamma_iterate_formula_general (γ n N : ℕ) :
    ((collatzGamma γ)^[N] n : ℝ) =
      ((3 : ℝ) ^ oneCount γ n N * (n : ℝ) +
        (γ : ℝ) * (2 : ℝ) ^ leadingZeros γ n N *
          ∑ r ∈ Finset.range (oneCount γ n N),
            (3 : ℝ) ^ (oneCount γ n N - 1 - r) *
              (2 : ℝ) ^ (∑ j ∈ Finset.Icc 1 r, zeroGap γ n N j)) /
        (2 : ℝ) ^ zeroCount γ n N := by
  rw [eq_div_iff (by positivity : (2 : ℝ) ^ zeroCount γ n N ≠ 0), mul_comm]
  exact_mod_cast collatzGamma_iterate_formula_nat γ n N

/-- Closed-form formula over $\mathbb{R}$ for $C_\gamma^N(n)$ in split
$3^{\nu-1} + \sum_{r=1}^{\nu-1}$ form when $\nu = \mathrm{oneCount}(\gamma, n, N) > 0$. -/
theorem collatzGamma_iterate_formula {γ n N : ℕ} (hν : 0 < oneCount γ n N) :
    ((collatzGamma γ)^[N] n : ℝ) =
      ((3 : ℝ) ^ oneCount γ n N * (n : ℝ) +
        (γ : ℝ) * (2 : ℝ) ^ leadingZeros γ n N *
          ((3 : ℝ) ^ (oneCount γ n N - 1) +
            ∑ r ∈ Finset.Ico 1 (oneCount γ n N),
              (3 : ℝ) ^ (oneCount γ n N - 1 - r) *
                (2 : ℝ) ^ (∑ j ∈ Finset.Icc 1 r, zeroGap γ n N j))) /
        (2 : ℝ) ^ zeroCount γ n N := by
  rw [collatzGamma_iterate_formula_general γ n N]
  have hsplit : Finset.range (oneCount γ n N) = insert 0 (Finset.Ico 1 (oneCount γ n N)) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

/-! ### Structural Properties and Cyclic Shift Invariance of Integral Loops -/

/-- Any integral loop starting at a positive integer $n$ has $\nu > 0$. -/
theorem oneCount_pos_of_startsIntegralLoopOfLength {γ n N : ℕ} (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n N) : 0 < oneCount γ n N := by
  by_contra h0
  have hν0 : oneCount γ n N = 0 := by omega
  obtain ⟨hN, hper, _⟩ := (startsIntegralLoopOfLength_iff γ n N).mp hloop
  have hp := zeroCount_add_oneCount γ n N
  have hform := collatzGamma_iterate_formula_nat γ n N
  rw [hper, show zeroCount γ n N = N by omega, hν0] at hform
  simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at hform
  have hpow : 2 ≤ 2 ^ N := by simpa using Nat.pow_le_pow_right (by omega) hN
  nlinarith

/-- Along any integral loop of a positive integer $n$ with odd $\gamma$, $3^\nu < 2^\rho$. -/
theorem three_pow_lt_two_pow_of_startsIntegralLoopOfLength {γ n N : ℕ} (hγ : Odd γ) (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    3 ^ oneCount γ n N < 2 ^ zeroCount γ n N := by
  have hν := oneCount_pos_of_startsIntegralLoopOfLength hn hloop
  obtain ⟨_, hper, _⟩ := (startsIntegralLoopOfLength_iff γ n N).mp hloop
  have hform := collatzGamma_iterate_formula_nat γ n N
  rw [hper] at hform
  have hγ_pos : 0 < γ := by obtain ⟨k, rfl⟩ := hγ; omega
  have hsum_pos : 0 < ∑ r ∈ Finset.range (oneCount γ n N),
      3 ^ (oneCount γ n N - 1 - r) * 2 ^ (∑ j ∈ Finset.Icc 1 r, zeroGap γ n N j) := by
    have hle := Finset.single_le_sum
      (f := fun r ↦ 3 ^ (oneCount γ n N - 1 - r) * 2 ^ (∑ j ∈ Finset.Icc 1 r, zeroGap γ n N j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hν)
    have h0_pos : 0 < 3 ^ (oneCount γ n N - 1 - 0) *
        2 ^ (∑ j ∈ Finset.Icc 1 0, zeroGap γ n N j) := by positivity
    omega
  have hterm_pos := Nat.mul_pos (Nat.mul_pos hγ_pos (by positivity : 0 < 2 ^ leadingZeros γ n N))
    hsum_pos
  exact (Nat.mul_lt_mul_right hn).mp (by omega : 3 ^ oneCount γ n N * n < 2 ^ zeroCount γ n N * n)

/-- Along any integral loop of a positive integer $n$ with odd $\gamma$, $\rho > 0$. -/
theorem zeroCount_pos_of_startsIntegralLoopOfLength {γ n N : ℕ} (hγ : Odd γ) (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n N) : 0 < zeroCount γ n N := by
  have hlt := three_pow_lt_two_pow_of_startsIntegralLoopOfLength hγ hn hloop
  by_contra h0
  rw [show zeroCount γ n N = 0 by omega, pow_zero] at hlt
  have hge : 1 ≤ 3 ^ oneCount γ n N := Nat.one_le_pow _ _ (by omega)
  omega

/-- Every integral loop of a positive integer $n$ for odd $\gamma$ has minimal period $N \ge 3$. -/
theorem three_le_of_startsIntegralLoopOfLength {γ n N : ℕ} (hγ : Odd γ) (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n N) : 3 ≤ N := by
  have hν := oneCount_pos_of_startsIntegralLoopOfLength hn hloop
  have hlt := three_pow_lt_two_pow_of_startsIntegralLoopOfLength hγ hn hloop
  have h3 : 3 ≤ 3 ^ oneCount γ n N := by simpa using Nat.pow_le_pow_right (by omega : 0 < 3) hν
  have hρ : 2 ≤ zeroCount γ n N := by
    by_contra hlt2; interval_cases zeroCount γ n N <;> omega
  have hp := zeroCount_add_oneCount γ n N
  omega

/-- Telescoping zero-gap system for an odd integer $n$ starting an integral loop of length $N$:
$m_j = i_j - i_{j-1} - 1$ for $1 \le j \le \nu - 1$ and $m_\nu = N - 1 - i_{\nu - 1}$. -/
theorem zeroGap_telescope {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hN : StartsIntegralLoopOfLength γ n N) :
    (∀ j : ℕ, 1 ≤ j → ∀ hj : j < oneCount γ n N,
      zeroGap γ n N j = oddIndex γ n N ⟨j, hj⟩ - oddIndex γ n N ⟨j - 1, by omega⟩ - 1) ∧
    zeroGap γ n N (oneCount γ n N) =
      N - 1 - oddIndex γ n N ⟨oneCount γ n N - 1,
        Nat.sub_lt (by
          have hN_pos : 0 < N := lt_of_lt_of_le (by decide : 0 < 3)
            (three_le_of_startsIntegralLoopOfLength hγ hn.pos hN)
          rw [oneCount_def]
          exact Finset.card_pos.mpr ⟨0, mem_oneIndicesFinset.mpr
            ⟨hN_pos, (charTraj_eq_one_iff γ n 0).mpr hn⟩⟩) Nat.one_pos⟩ :=
  ⟨fun _ hj1 hj ↦ zeroGap_eq_oddIndex_sub hj1 hj,
    zeroGap_oneCount_eq_sub (oneCount_pos_of_startsIntegralLoopOfLength hn.pos hN)⟩

/-- Step recurrence relating consecutive entries of the integral loop vector $[n]$:
$2^{m_{j+1}} [n]_{(j+1) \bmod \nu} = 3 [n]_j + \gamma$. -/
theorem two_pow_loopGapVec_mul_integralLoopVec_succ {γ n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) (j : Fin (oneCount γ n N)) :
    (2 : ℤ) ^ loopGapVec γ n N j *
        integralLoopVec γ n N ⟨(j.val + 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩ =
      3 * integralLoopVec γ n N j + (γ : ℤ) := by
  have hstep1 : (collatzGamma γ)^[oddIndex γ n N j + 1] n =
      3 * (collatzGamma γ)^[oddIndex γ n N j] n + γ := by
    rw [Function.iterate_succ_apply', collatzGamma_of_odd γ (odd_iterate_oddIndex γ n N j)]
  by_cases hj : j.val + 1 < oneCount γ n N
  · have hm_eq : loopGapVec γ n N j = oddIndex γ n N ⟨j.val + 1, hj⟩ - oddIndex γ n N j - 1 := by
      rw [loopGapVec_apply, zeroGap_eq_oddIndex_sub (by omega) hj]
      have hfin : (⟨j.val + 1 - 1, by omega⟩ : Fin (oneCount γ n N)) = j := by ext; simp
      rw [hfin]
    have hlt_idx : oddIndex γ n N j < oddIndex γ n N ⟨j.val + 1, hj⟩ :=
      oddIndex_lt_iff.mpr (Nat.lt_succ_self j.val)
    have hsum_idx : loopGapVec γ n N j + (oddIndex γ n N j + 1) =
        oddIndex γ n N ⟨j.val + 1, hj⟩ := by omega
    have hzeros : ∀ k < loopGapVec γ n N j,
        charTraj γ ((collatzGamma γ)^[oddIndex γ n N j + 1] n) k = 0 := fun k hk ↦ by
      rw [← charTraj_add γ n k (oddIndex γ n N j + 1)]
      refine charTraj_eq_zero_of_not_mem_oneIndicesFinset
        (lt_trans (by omega) (oddIndex_lt_len γ n N ⟨j.val + 1, hj⟩)) (fun hmem ↦ ?_)
      obtain ⟨r, hr⟩ := mem_oneIndicesFinset_iff_exists_oddIndex.mp hmem
      have hr1 := oddIndex_lt_iff.mp (show oddIndex γ n N j < oddIndex γ n N r by omega)
      have hr2 := oddIndex_lt_iff.mp
        (show oddIndex γ n N r < oddIndex γ n N ⟨j.val + 1, hj⟩ by omega)
      simp only at hr1 hr2; omega
    have hpow := two_pow_mul_iterate_of_charTraj_eq_zero hzeros
    rw [← Function.iterate_add_apply, hsum_idx, hstep1] at hpow
    have hidx_eq : (⟨(j.val + 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩ :
        Fin (oneCount γ n N)) = ⟨j.val + 1, hj⟩ := by ext; exact Nat.mod_eq_of_lt hj
    rw [hidx_eq, integralLoopVec_apply, integralLoopVec_apply]; exact_mod_cast hpow
  · have hj_eq : j.val + 1 = oneCount γ n N := by omega
    have hm_eq : loopGapVec γ n N j = N - 1 - oddIndex γ n N j := by
      have h := zeroGap_oneCount_eq_sub (γ := γ) (n := n) (N := N) (Fin.pos j)
      have hfin : (⟨oneCount γ n N - 1, by omega⟩ : Fin (oneCount γ n N)) = j := by
        ext; simp; omega
      rw [loopGapVec_apply, hj_eq, h, hfin]
    have hlt_N := oddIndex_lt_len γ n N j
    have hsum_N : loopGapVec γ n N j + (oddIndex γ n N j + 1) = N := by omega
    have hzeros : ∀ k < loopGapVec γ n N j,
        charTraj γ ((collatzGamma γ)^[oddIndex γ n N j + 1] n) k = 0 := fun k hk ↦ by
      rw [← charTraj_add γ n k (oddIndex γ n N j + 1)]
      refine charTraj_eq_zero_of_not_mem_oneIndicesFinset
        (show k + (oddIndex γ n N j + 1) < N by omega) (fun hmem ↦ ?_)
      obtain ⟨r, hr⟩ := mem_oneIndicesFinset_iff_exists_oddIndex.mp hmem
      have hr1 := oddIndex_lt_iff.mp (show oddIndex γ n N j < oddIndex γ n N r by omega)
      have := r.isLt; omega
    have hpow := two_pow_mul_iterate_of_charTraj_eq_zero hzeros
    obtain ⟨_, hper, _⟩ := (startsIntegralLoopOfLength_iff γ n N).mp hloop
    rw [← Function.iterate_add_apply, hsum_N, hper, hstep1] at hpow
    have hidx_eq : (⟨(j.val + 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩ :
        Fin (oneCount γ n N)) = ⟨0, Fin.pos j⟩ := by ext; simp [hj_eq]
    rw [hidx_eq, integralLoopVec_apply, oddIndex_zero_of_odd hn (Fin.pos j),
      Function.iterate_zero_apply, integralLoopVec_apply]
    exact_mod_cast hpow

private lemma iterate_mul_period {γ n N : ℕ} (hper : (collatzGamma γ)^[N] n = n) (q : ℕ) :
    (collatzGamma γ)^[q * N] n = n := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]

private lemma charTraj_mod_period {γ n N : ℕ} (hper : (collatzGamma γ)^[N] n = n) (a : ℕ) :
    charTraj γ n a = charTraj γ n (a % N) := by
  rw [charTraj_def, charTraj_def]
  conv_lhs => rw [← Nat.mod_add_div a N, mul_comm N (a / N), Function.iterate_add_apply,
    iterate_mul_period hper]

/-- Every iterate $C_\gamma^k(n)$ along an integral loop of minimal period $N$ also starts an
integral loop of minimal period $N$. -/
theorem startsIntegralLoopOfLength_iterate {γ n N : ℕ}
    (hloop : StartsIntegralLoopOfLength γ n N) (k : ℕ) :
    StartsIntegralLoopOfLength γ ((collatzGamma γ)^[k] n) N := by
  obtain ⟨hN, hper, hmin⟩ := (startsIntegralLoopOfLength_iff γ n N).mp hloop
  rw [startsIntegralLoopOfLength_iff]
  refine ⟨hN, ?_, fun i hi hlt heq ↦ ?_⟩
  · rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
  · let m := (k + 1) * N - k
    have hm_add : m + k = (k + 1) * N := by
      have h1 : k * 1 ≤ (k + 1) * N := Nat.mul_le_mul (Nat.le_succ k) hN; omega
    have hback : (collatzGamma γ)^[m] ((collatzGamma γ)^[k] n) = n := by
      rw [← Function.iterate_add_apply, hm_add, iterate_mul_period hper]
    refine hmin i hi hlt ?_
    calc (collatzGamma γ)^[i] n
      _ = (collatzGamma γ)^[i] ((collatzGamma γ)^[m] ((collatzGamma γ)^[k] n)) := by rw [hback]
      _ = (collatzGamma γ)^[m] ((collatzGamma γ)^[i] ((collatzGamma γ)^[k] n)) := by
          rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
      _ = n := by rw [heq, hback]

/-- Shifting the basepoint along an integral loop of period $N$ preserves $\nu$. -/
theorem oneCount_iterate_of_loop {γ n N : ℕ} (hloop : StartsIntegralLoopOfLength γ n N)
    (k : ℕ) : oneCount γ ((collatzGamma γ)^[k] n) N = oneCount γ n N := by
  obtain ⟨hN, hper, _⟩ := (startsIntegralLoopOfLength_iff γ n N).mp hloop
  have : NeZero N := ⟨hN.ne'⟩
  have hcard : ∀ m : ℕ, oneCount γ m N =
      ((Finset.univ : Finset (Fin N)).filter (fun i : Fin N ↦ charTraj γ m i.val = 1)).card := by
    intro m; rw [oneCount_def, oneIndicesFinset_def]
    have hr : Finset.range N = (Finset.univ : Finset (Fin N)).map Fin.valEmbedding := by
      ext x; simp only [Finset.mem_range, Finset.mem_map, Finset.mem_univ,
        Fin.valEmbedding_apply, true_and]
      exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
    rw [hr, Finset.filter_map, Finset.card_map]; rfl
  rw [hcard, hcard]
  let δ : Fin N := ⟨k % N, Nat.mod_lt k hN⟩
  have hshift : ∀ i : Fin N, charTraj γ ((collatzGamma γ)^[k] n) i.val =
      charTraj γ n (i + δ).val := fun i ↦ by
    have hval : (i + δ).val = (i.val + k) % N := by simp [δ, Fin.val_add, Nat.add_mod]
    rw [hval, ← charTraj_mod_period hper, charTraj_add]
  refine Finset.card_bij (fun (i : Fin N) _ ↦ i + δ)
    (fun i hi ↦ by rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hshift i ▸ hi.2⟩)
    (fun a _ b _ hab ↦ add_right_cancel hab)
    (fun b hb ↦ ⟨b - δ, ?_, sub_add_cancel b δ⟩)
  rw [Finset.mem_filter] at hb ⊢
  exact ⟨Finset.mem_univ _, by rw [hshift, sub_add_cancel]; exact hb.2⟩

/-- Shifting the basepoint along an integral loop of period $N$ preserves $\rho$. -/
theorem zeroCount_iterate_of_loop {γ n N : ℕ} (hloop : StartsIntegralLoopOfLength γ n N)
    (k : ℕ) : zeroCount γ ((collatzGamma γ)^[k] n) N = zeroCount γ n N := by
  have hp1 := zeroCount_add_oneCount γ ((collatzGamma γ)^[k] n) N
  have hp2 := zeroCount_add_oneCount γ n N
  have ho := oneCount_iterate_of_loop hloop k
  omega

private lemma oddIndex_oddIndex_shift {γ n N : ℕ}
    (hloop : StartsIntegralLoopOfLength γ n N) (j : Fin (oneCount γ n N))
    (r : Fin (oneCount γ ((collatzGamma γ)^[oddIndex γ n N j] n) N)) :
    oddIndex γ ((collatzGamma γ)^[oddIndex γ n N j] n) N r =
      if hr : j.val + r.val < oneCount γ n N then
        oddIndex γ n N ⟨j.val + r.val, hr⟩ - oddIndex γ n N j
      else
        N + oddIndex γ n N ⟨j.val + r.val - oneCount γ n N, by
          have := oneCount_iterate_of_loop hloop (oddIndex γ n N j); omega⟩ -
          oddIndex γ n N j := by
  have hν_eq := oneCount_iterate_of_loop hloop (oddIndex γ n N j)
  have hij_lt := oddIndex_lt_len γ n N j
  obtain ⟨_, hper, _⟩ := (startsIntegralLoopOfLength_iff γ n N).mp hloop
  let g : Fin (oneCount γ ((collatzGamma γ)^[oddIndex γ n N j] n) N) → ℕ := fun s ↦
    if hs : j.val + s.val < oneCount γ n N then
      oddIndex γ n N ⟨j.val + s.val, hs⟩ - oddIndex γ n N j
    else
      N + oddIndex γ n N ⟨j.val + s.val - oneCount γ n N, by omega⟩ - oddIndex γ n N j
  have hg_mem : ∀ s, g s ∈ oneIndicesFinset γ ((collatzGamma γ)^[oddIndex γ n N j] n) N := by
    intro s; rw [mem_oneIndicesFinset]
    by_cases hs : j.val + s.val < oneCount γ n N
    · simp only [g, hs, ↓reduceDIte]
      have hle : oddIndex γ n N j ≤ oddIndex γ n N ⟨j.val + s.val, hs⟩ :=
        oddIndex_le_iff.mpr (Nat.le_add_right j.val s.val)
      have hlt := oddIndex_lt_len γ n N ⟨j.val + s.val, hs⟩
      refine ⟨by omega, ?_⟩
      rw [← charTraj_add, Nat.sub_add_cancel hle]; exact charTraj_oddIndex _ _ _ _
    · simp only [g, hs, ↓reduceDIte]
      have hlt_ij : oddIndex γ n N ⟨j.val + s.val - oneCount γ n N, by omega⟩ <
          oddIndex γ n N j := oddIndex_lt_iff.mpr (by simp; omega)
      refine ⟨by omega, ?_⟩
      have hadd : N + oddIndex γ n N ⟨j.val + s.val - oneCount γ n N, by omega⟩ -
          oddIndex γ n N j + oddIndex γ n N j =
          oddIndex γ n N ⟨j.val + s.val - oneCount γ n N, by omega⟩ + 1 * N := by omega
      rw [← charTraj_add, hadd, charTraj_def, Function.iterate_add_apply,
        iterate_mul_period hper, ← charTraj_def]
      exact charTraj_oddIndex _ _ _ _
  have hg_mono : StrictMono g := fun a b hab ↦ by
    have hab_val : a.val < b.val := Fin.lt_def.mp hab
    by_cases hb : j.val + b.val < oneCount γ n N
    · have ha : j.val + a.val < oneCount γ n N := by omega
      simp only [g, ha, hb, ↓reduceDIte]
      have hle : oddIndex γ n N j ≤ oddIndex γ n N ⟨j.val + a.val, ha⟩ :=
        oddIndex_le_iff.mpr (Nat.le_add_right j.val a.val)
      have hlt : oddIndex γ n N ⟨j.val + a.val, ha⟩ < oddIndex γ n N ⟨j.val + b.val, hb⟩ :=
        oddIndex_lt_iff.mpr (by simp; omega)
      omega
    · by_cases ha : j.val + a.val < oneCount γ n N
      · simp only [g, ha, hb, ↓reduceDIte]
        have hlt_a := oddIndex_lt_len γ n N ⟨j.val + a.val, ha⟩
        have hle_a : oddIndex γ n N j ≤ oddIndex γ n N ⟨j.val + a.val, ha⟩ :=
          oddIndex_le_iff.mpr (Nat.le_add_right j.val a.val)
        omega
      · simp only [g, ha, hb, ↓reduceDIte]
        have hlt : oddIndex γ n N ⟨j.val + a.val - oneCount γ n N, by omega⟩ <
            oddIndex γ n N ⟨j.val + b.val - oneCount γ n N, by omega⟩ :=
          oddIndex_lt_iff.mpr (by simp; omega)
        omega
  have huniq := Finset.orderEmbOfFin_unique
    (oneCount_def γ ((collatzGamma γ)^[oddIndex γ n N j] n) N).symm hg_mem hg_mono
  rw [oddIndex_def]
  exact (congrFun huniq r).symm

/-- Advancing to the $j$-th odd iterate $n_j = C_\gamma^{i_j}(n)$ cyclically shifts the integral
loop vector $[n]$ by $j$ positions. -/
theorem integralLoopVec_oddIndex_shift {γ n N : ℕ}
    (hloop : StartsIntegralLoopOfLength γ n N) (j : Fin (oneCount γ n N))
    (r : Fin (oneCount γ ((collatzGamma γ)^[oddIndex γ n N j] n) N)) :
    integralLoopVec γ ((collatzGamma γ)^[oddIndex γ n N j] n) N r =
      integralLoopVec γ n N ⟨(j.val + r.val) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩ := by
  have hν_eq := oneCount_iterate_of_loop hloop (oddIndex γ n N j)
  obtain ⟨_, hper, _⟩ := (startsIntegralLoopOfLength_iff γ n N).mp hloop
  rw [integralLoopVec_apply, integralLoopVec_apply, oddIndex_oddIndex_shift hloop j r]
  by_cases hs : j.val + r.val < oneCount γ n N
  · simp only [hs, ↓reduceDIte]
    have hle : oddIndex γ n N j ≤ oddIndex γ n N ⟨j.val + r.val, hs⟩ :=
      oddIndex_le_iff.mpr (Nat.le_add_right j.val r.val)
    have hmod : (⟨(j.val + r.val) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩ :
        Fin (oneCount γ n N)) = ⟨j.val + r.val, hs⟩ := by ext; exact Nat.mod_eq_of_lt hs
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hmod]
  · simp only [hs, ↓reduceDIte]
    have hij_lt := oddIndex_lt_len γ n N j
    have hadd : N + oddIndex γ n N ⟨j.val + r.val - oneCount γ n N, by omega⟩ -
        oddIndex γ n N j + oddIndex γ n N j =
        oddIndex γ n N ⟨j.val + r.val - oneCount γ n N, by omega⟩ + N := by omega
    have hmod_val : (j.val + r.val) % oneCount γ n N = j.val + r.val - oneCount γ n N := by
      have := r.isLt
      conv_lhs => rw [show j.val + r.val = (j.val + r.val - oneCount γ n N) + oneCount γ n N by
        omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmod : (⟨(j.val + r.val) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩ :
        Fin (oneCount γ n N)) = ⟨j.val + r.val - oneCount γ n N, by omega⟩ := by
      ext; exact hmod_val
    rw [← Function.iterate_add_apply, hadd, Function.iterate_add_apply, hper, hmod]

/-- Advancing to the $j$-th odd iterate $n_j = C_\gamma^{i_j}(n)$ of an integral loop started by an
odd integer $n$ cyclically shifts the zero-gap vector `loopGapVec` by $j$ positions. -/
theorem loopGapVec_oddIndex_shift {γ n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) (j : Fin (oneCount γ n N))
    (r : Fin (oneCount γ ((collatzGamma γ)^[oddIndex γ n N j] n) N)) :
    loopGapVec γ ((collatzGamma γ)^[oddIndex γ n N j] n) N r =
      loopGapVec γ n N ⟨(j.val + r.val) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩ := by
  have hodd_j := odd_iterate_oddIndex γ n N j
  have hloop_j := startsIntegralLoopOfLength_iterate hloop (oddIndex γ n N j)
  have hν_eq := oneCount_iterate_of_loop hloop (oddIndex γ n N j)
  let k : Fin (oneCount γ n N) := ⟨(j.val + r.val) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩
  have hrec1 := two_pow_loopGapVec_mul_integralLoopVec_succ hodd_j hloop_j r
  have hrec2 := two_pow_loopGapVec_mul_integralLoopVec_succ hn hloop k
  rw [integralLoopVec_oddIndex_shift hloop j r,
    integralLoopVec_oddIndex_shift hloop j ⟨(r.val + 1) % _, Nat.mod_lt _ (Fin.pos r)⟩] at hrec1
  have hidx : (⟨(j.val + (r.val + 1) % oneCount γ ((collatzGamma γ)^[oddIndex γ n N j] n) N) %
        oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩ : Fin (oneCount γ n N)) =
      ⟨(k.val + 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos k)⟩ := by
    ext; simp only [k, hν_eq, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  rw [hidx] at hrec1
  have hy_pos : 0 < integralLoopVec γ n N
      ⟨(k.val + 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos k)⟩ := by
    rw [integralLoopVec_apply]
    exact_mod_cast collatzGamma_iterate_pos hn.pos _
  have hpow_int : (2 : ℤ) ^ loopGapVec γ ((collatzGamma γ)^[oddIndex γ n N j] n) N r =
      (2 : ℤ) ^ loopGapVec γ n N k :=
    mul_right_cancel₀ (ne_of_gt hy_pos) (hrec1.trans hrec2.symm)
  have hpow_nat : 2 ^ loopGapVec γ ((collatzGamma γ)^[oddIndex γ n N j] n) N r =
      2 ^ loopGapVec γ n N k := by exact_mod_cast hpow_int
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpow_nat

/-! ### The Integral Loop Formula and Bounded Trajectories -/

/-- Cleared integer form of the Integral Loop Formula for an integral loop of minimal length $L$. -/
theorem integral_loop_formula_int {γ n L : ℕ} (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n L) :
    (n : ℤ) * ((2 : ℤ) ^ zeroCount γ n L - (3 : ℤ) ^ oneCount γ n L) =
      (γ : ℤ) * (2 : ℤ) ^ leadingZeros γ n L *
        ((3 : ℤ) ^ (oneCount γ n L - 1) +
          ∑ r ∈ Finset.Ico 1 (oneCount γ n L),
            (3 : ℤ) ^ (oneCount γ n L - 1 - r) *
              (2 : ℤ) ^ (∑ j ∈ Finset.Icc 1 r, zeroGap γ n L j)) := by
  have hν := oneCount_pos_of_startsIntegralLoopOfLength hn hloop
  obtain ⟨_, hper, _⟩ := (startsIntegralLoopOfLength_iff γ n L).mp hloop
  have hform := collatzGamma_iterate_formula_int γ n L
  rw [hper] at hform
  have hsplit : Finset.range (oneCount γ n L) = insert 0 (Finset.Ico 1 (oneCount γ n L)) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hform
  simp only [Nat.sub_zero, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, pow_zero,
    mul_one] at hform
  linarith

/-- The Integral Loop Formula over $\mathbb{R}$ parameterized by the loop length $L$. -/
theorem integral_loop_formula {γ n L : ℕ} (hγ : Odd γ) (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n L) :
    (n : ℝ) =
      ((γ : ℝ) * (2 : ℝ) ^ leadingZeros γ n L *
        ((3 : ℝ) ^ (oneCount γ n L - 1) +
          ∑ r ∈ Finset.Ico 1 (oneCount γ n L),
            (3 : ℝ) ^ (oneCount γ n L - 1 - r) *
              (2 : ℝ) ^ (∑ j ∈ Finset.Icc 1 r, zeroGap γ n L j))) /
        ((2 : ℝ) ^ zeroCount γ n L - (3 : ℝ) ^ oneCount γ n L) := by
  have hlt : (3 : ℝ) ^ oneCount γ n L < (2 : ℝ) ^ zeroCount γ n L := by
    exact_mod_cast three_pow_lt_two_pow_of_startsIntegralLoopOfLength hγ hn hloop
  rw [eq_div_iff (sub_ne_zero_of_ne (ne_of_gt hlt))]
  exact_mod_cast integral_loop_formula_int hn hloop

/-- The Integral Loop Formula over $\mathbb{R}$ parameterized by $N + 1$ when $N$ is minimal
such that $C_\gamma^{N+1}(n) = n$. -/
theorem integral_loop_formula_succ {γ n N : ℕ} (hγ : Odd γ) (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n (N + 1)) :
    (n : ℝ) =
      ((γ : ℝ) * (2 : ℝ) ^ leadingZeros γ n (N + 1) *
        ((3 : ℝ) ^ (oneCount γ n (N + 1) - 1) +
          ∑ r ∈ Finset.Ico 1 (oneCount γ n (N + 1)),
            (3 : ℝ) ^ (oneCount γ n (N + 1) - 1 - r) *
              (2 : ℝ) ^ (∑ j ∈ Finset.Icc 1 r, zeroGap γ n (N + 1) j))) /
        ((2 : ℝ) ^ zeroCount γ n (N + 1) - (3 : ℝ) ^ oneCount γ n (N + 1)) :=
  integral_loop_formula hγ hn hloop

/-- Every bounded trajectory of a positive integer $n$ under $C_\gamma$ eventually enters an
integral loop at a positive iterate $C_\gamma^k(n)$. -/
theorem exists_startsIntegralLoop_of_isBoundedTrajectory {γ n : ℕ} (hn : 0 < n)
    (hbdd : IsBoundedTrajectory γ n) :
    ∃ k : ℕ, 0 < (collatzGamma γ)^[k] n ∧ StartsIntegralLoop γ ((collatzGamma γ)^[k] n) := by
  obtain ⟨Ω, _, hlt⟩ := (isBoundedTrajectory_iff γ n).mp hbdd
  let f : Fin (Ω + 1) → Fin Ω := fun j ↦
    ⟨(collatzGamma γ)^[j.val + 1] n, hlt (j.val + 1) (Nat.succ_pos j.val)⟩
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hval_eq : (collatzGamma γ)^[a.val + 1] n = (collatzGamma γ)^[b.val + 1] n :=
    congrArg Fin.val hfab
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt_ab | hgt_ab
  · refine ⟨a.val + 1, collatzGamma_iterate_pos hn (a.val + 1), ?_⟩
    rw [startsIntegralLoop_iff]
    refine ⟨b.val - a.val, by omega, ?_⟩
    rw [← Function.iterate_add_apply, show b.val - a.val + (a.val + 1) = b.val + 1 by omega,
      hval_eq]
  · refine ⟨b.val + 1, collatzGamma_iterate_pos hn (b.val + 1), ?_⟩
    rw [startsIntegralLoop_iff]
    refine ⟨a.val - b.val, by omega, ?_⟩
    rw [← Function.iterate_add_apply, show a.val - b.val + (b.val + 1) = a.val + 1 by omega,
      ← hval_eq]

/-- Every bounded trajectory of a positive integer $n$ under $C_\gamma$ eventually enters an
integral loop of positive minimal length $N$ at a positive iterate $C_\gamma^k(n)$
(`Thesis_wo_USTC.tex`, `L257`). -/
theorem exists_startsIntegralLoopOfLength_of_isBoundedTrajectory {γ n : ℕ} (hn : 0 < n)
    (hbdd : IsBoundedTrajectory γ n) :
    ∃ k N : ℕ, 0 < N ∧ 0 < (collatzGamma γ)^[k] n ∧
      StartsIntegralLoopOfLength γ ((collatzGamma γ)^[k] n) N := by
  obtain ⟨k, hk_pos, hloop⟩ := exists_startsIntegralLoop_of_isBoundedTrajectory hn hbdd
  have hlen := startsIntegralLoopOfLength_integralLoopLength hloop
  exact ⟨k, integralLoopLength hloop, ((startsIntegralLoopOfLength_iff _ _ _).mp hlen).1,
    hk_pos, hlen⟩

/-! ### Worked Examples and Source Discrepancy Counterexamples -/

/-- Worked example (`Thesis_wo_USTC.tex`, `L273-279`): the first eight terms of the trajectory
and characteristic trajectory induced by $\gamma = 1$ and $n = 7$ are
`[7, 22, 11, 34, 17, 52, 26, 13]` and `[1, 0, 1, 0, 1, 0, 0, 1]`. -/
theorem example_traj_7_1 :
    List.map (trajectory 1 7) (List.range 8) = [7, 22, 11, 34, 17, 52, 26, 13] ∧
    List.map (charTrajectory 1 7) (List.range 8) = [1, 0, 1, 0, 1, 0, 0, 1] := by
  have h1 : collatzGamma 1 7 = 22 := by rw [collatzGamma_of_odd 1 (by decide : Odd 7)]
  have h2 : collatzGamma 1 22 = 11 := by rw [collatzGamma_of_even 1 (by decide : Even 22)]
  have h3 : collatzGamma 1 11 = 34 := by rw [collatzGamma_of_odd 1 (by decide : Odd 11)]
  have h4 : collatzGamma 1 34 = 17 := by rw [collatzGamma_of_even 1 (by decide : Even 34)]
  have h5 : collatzGamma 1 17 = 52 := by rw [collatzGamma_of_odd 1 (by decide : Odd 17)]
  have h6 : collatzGamma 1 52 = 26 := by rw [collatzGamma_of_even 1 (by decide : Even 52)]
  have h7 : collatzGamma 1 26 = 13 := by rw [collatzGamma_of_even 1 (by decide : Even 26)]
  have ht0 : trajectory 1 7 0 = 7 := by rw [trajectory_apply, Function.iterate_zero_apply]
  have ht1 : trajectory 1 7 1 = 22 := by rw [trajectory_apply, Function.iterate_one, h1]
  have ht2 : trajectory 1 7 2 = 11 := by
    rw [trajectory_apply, Function.iterate_succ_apply', Function.iterate_one, h1, h2]
  have ht3 : trajectory 1 7 3 = 34 := by
    rw [trajectory_apply, Function.iterate_succ_apply', ← trajectory_apply, ht2, h3]
  have ht4 : trajectory 1 7 4 = 17 := by
    rw [trajectory_apply, Function.iterate_succ_apply', ← trajectory_apply, ht3, h4]
  have ht5 : trajectory 1 7 5 = 52 := by
    rw [trajectory_apply, Function.iterate_succ_apply', ← trajectory_apply, ht4, h5]
  have ht6 : trajectory 1 7 6 = 26 := by
    rw [trajectory_apply, Function.iterate_succ_apply', ← trajectory_apply, ht5, h6]
  have ht7 : trajectory 1 7 7 = 13 := by
    rw [trajectory_apply, Function.iterate_succ_apply', ← trajectory_apply, ht6, h7]
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  refine ⟨?_, ?_⟩
  · rw [hr8]
    simp only [List.map_cons, List.map_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  · rw [hr8]
    simp only [List.map_cons, List.map_nil, charTrajectory_apply, charTraj_def, ← trajectory_apply,
      ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]

/-- Counterexample for the literal unshifted recurrence `charTrajLiteral` in Definition
`\label{D}`: on $\gamma = 1, n = 1, N = 2$ ($C_1^3(1) = 1$), `charTrajLiteral 1 1` produces
$[1, 0, 1]$ on $\{0, 1, 2\}$ ($\nu_{\mathrm{lit}} = 2, \rho_{\mathrm{lit}} = 1, m_0 = 0,
m_1 = 1$), for which the Integral Loop Formula evaluates to $-5/7 \ne 1$, and at
$n = 7, \gamma = 1$, `charTrajLiteral 1 7 1 = 1` disagrees with $C_1^1(7) \bmod 2 = 0$. -/
theorem errata_charTrajLiteral_counterexample :
    let ν := ((Finset.range 3).filter (fun i ↦ charTrajLiteral 1 1 i = 1)).card
    let ρ := ((Finset.range 3).filter (fun i ↦ charTrajLiteral 1 1 i = 0)).card
    let m₀ := ((Finset.range 3).filter (fun i ↦ ∀ k ≤ i, charTrajLiteral 1 1 k = 0)).card
    let m₁ := ((Finset.Ioo 0 2).filter (fun i ↦ charTrajLiteral 1 1 i = 0)).card
    Odd (1 : ℕ) ∧
    StartsIntegralLoopOfLength 1 1 (2 + 1) ∧
    List.map (charTrajLiteral 1 1) [0, 1, 2] = [1, 0, 1] ∧
    ν = 2 ∧
    ρ = 1 ∧
    m₀ = 0 ∧
    m₁ = 1 ∧
    ((1 : ℝ) * (2 : ℝ) ^ m₀ * ((3 : ℝ) ^ (ν - 1) + (2 : ℝ) ^ m₁)) /
        ((2 : ℝ) ^ ρ - (3 : ℝ) ^ ν) ≠ (1 : ℝ) ∧
    charTrajLiteral 1 7 1 ≠ (collatzGamma 1)^[1] 7 % 2 := by
  have h1 : collatzGamma 1 1 = 4 := by rw [collatzGamma_of_odd 1 (by decide : Odd 1)]
  have h2 : collatzGamma 1 4 = 2 := by rw [collatzGamma_of_even 1 (by decide : Even 4)]
  have h3 : collatzGamma 1 2 = 1 := by rw [collatzGamma_of_even 1 (by decide : Even 2)]
  have h7_1 : collatzGamma 1 7 = 22 := by rw [collatzGamma_of_odd 1 (by decide : Odd 7)]
  have h7_2 : collatzGamma 1 22 = 11 := by rw [collatzGamma_of_even 1 (by decide : Even 22)]
  have hloop : StartsIntegralLoopOfLength 1 1 (2 + 1) := by
    rw [startsIntegralLoopOfLength_iff]
    refine ⟨by omega, ?_, fun i hi hlt ↦ ?_⟩
    · change collatzGamma 1 (collatzGamma 1 (collatzGamma 1 1)) = 1; rw [h1, h2, h3]
    · interval_cases i
      · change collatzGamma 1 1 ≠ 1; omega
      · change collatzGamma 1 (collatzGamma 1 1) ≠ 1; rw [h1, h2]; omega
  have hl0 : charTrajLiteral 1 1 0 = 1 := by simp [charTrajLiteral_zero]
  have hl1 : charTrajLiteral 1 1 1 = 0 := by
    rw [charTrajLiteral_succ, chiStep_apply]
    change collatzGamma 1 (collatzGamma 1 1) % 2 = 0; rw [h1, h2]
  have hl2 : charTrajLiteral 1 1 2 = 1 := by
    rw [charTrajLiteral_succ, chiStep_apply]
    change collatzGamma 1 (collatzGamma 1 (collatzGamma 1 1)) % 2 = 1; rw [h1, h2, h3]
  have hr3 : Finset.range 3 = {0, 1, 2} := by decide
  have hlist : List.map (charTrajLiteral 1 1) [0, 1, 2] = [1, 0, 1] := by
    change [charTrajLiteral 1 1 0, charTrajLiteral 1 1 1, charTrajLiteral 1 1 2] = [1, 0, 1]
    rw [hl0, hl1, hl2]
  have hν : ((Finset.range 3).filter (fun i ↦ charTrajLiteral 1 1 i = 1)).card = 2 := by
    simp only [hr3, Finset.filter_insert, Finset.filter_singleton, hl0, hl1, hl2]; decide
  have hρ : ((Finset.range 3).filter (fun i ↦ charTrajLiteral 1 1 i = 0)).card = 1 := by
    simp only [hr3, Finset.filter_insert, Finset.filter_singleton, hl0, hl1, hl2]; decide
  have hm₀ : ((Finset.range 3).filter (fun i ↦ ∀ k ≤ i, charTrajLiteral 1 1 k = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hall; have := hall 0 (Nat.zero_le i); omega
  have hm₁ : ((Finset.Ioo 0 2).filter (fun i ↦ charTrajLiteral 1 1 i = 0)).card = 1 := by
    rw [show Finset.Ioo 0 2 = {1} by decide, Finset.filter_singleton,
      ite_eq_left_iff.mpr fun h ↦ absurd hl1 h]
    rfl
  have h7_lit : charTrajLiteral 1 7 1 ≠ (collatzGamma 1)^[1] 7 % 2 := by
    rw [charTrajLiteral_succ, chiStep_apply]
    change collatzGamma 1 (collatzGamma 1 7) % 2 ≠ collatzGamma 1 7 % 2
    rw [h7_1, h7_2]; decide
  refine ⟨⟨0, rfl⟩, hloop, hlist, hν, hρ, hm₀, hm₁, ?_, h7_lit⟩
  rw [hν, hρ, hm₀, hm₁]; norm_num

/-- Counterexample showing that separating out the $3^{\nu-1}$ summand in Eq. `\label{tilde_n}`
requires $\nu \ge 1$: for $\gamma = 1, n = 2, N = 1$, we have $\nu = 0, \rho = 1, m_0 = 1$, and
$C_1^1(2) = 1$, whereas the formula with $3^{\nu - 1} = 3^{-1}$ evaluates to $4/3 \ne 1$. -/
theorem errata_tt_Cg_oneCount_zero_counterexample :
    Odd (1 : ℕ) ∧
    oneCount 1 2 1 = 0 ∧
    zeroCount 1 2 1 = 1 ∧
    leadingZeros 1 2 1 = 1 ∧
    (collatzGamma 1)^[1] 2 = 1 ∧
    ((3 : ℝ) ^ (0 : ℕ) * (2 : ℝ) + (1 : ℝ) * (2 : ℝ) ^ 1 * ((3 : ℝ) ^ (-1 : ℤ) + 0)) /
        (2 : ℝ) ^ 1 ≠ ((collatzGamma 1)^[1] 2 : ℝ) := by
  have hstep : (collatzGamma 1)^[1] 2 = 1 := by
    change collatzGamma 1 2 = 1; rw [collatzGamma_of_even 1 (by decide : Even 2)]
  have hct0 : charTraj 1 2 0 = 0 := by simp [charTraj_zero]
  have hr1 : Finset.range 1 = {0} := rfl
  have hone : oneCount 1 2 1 = 0 := by
    rw [oneCount_def, oneIndicesFinset_def, hr1]; simp [hct0]
  have hzero : zeroCount 1 2 1 = 1 := by
    have hp := zeroCount_add_oneCount 1 2 1; omega
  have hm0 : leadingZeros 1 2 1 = 1 := by
    rw [leadingZeros_def, hr1]
    have hf : ({0} : Finset ℕ).filter (fun i ↦ ∀ k ≤ i, charTraj 1 2 k = 0) = {0} := by
      rw [Finset.filter_eq_self]; intro i hi k hk
      rw [Finset.mem_singleton] at hi; rw [show k = 0 by omega, hct0]
    rw [hf]; rfl
  refine ⟨⟨0, rfl⟩, hone, hzero, hm0, hstep, ?_⟩
  rw [hstep]; norm_num

end Papers.arxiv_2310_07071
