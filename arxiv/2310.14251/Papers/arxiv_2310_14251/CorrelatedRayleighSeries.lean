module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Zheng, Tuo Wu, Xiazhi Lai, Cunhua
   Pan, Maged Elkashlan, Kai-Kit Wong, "FAS-assisted NOMA Short-Packet Communication Systems",
   arXiv:2310.14251 (v1), https://arxiv.org/abs/2310.14251. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Combinatorial Series Structure of the Multivariate Correlated Rayleigh Joint CDF

This module formalizes the combinatorial indexing, exponent arrays, phase-orthogonality factor,
termwise summands, and finite triangular partial sums for the multivariate correlated Rayleigh
joint cumulative distribution function (CDF) series expansion in Lemma 1 and Appendix A (eqs.
(27)–(30) and (45)) of Zheng et al., *FAS-assisted NOMA Short-Packet Communication Systems*
(`arXiv:2310.14251v1`).

## Main declarations

* `pairToIndex1`, `indexToPair1`, `pairEquivFinT`: 1-based and 0-based bijections between ordered
  port pairs `{(m, n) | m < n}` and `Fin (N * (N - 1) / 2)`.
* `upperTriExponentMatrix`, `sBar`, `phaseMatrix`, `phaseBalance`, `phaseIntegralFactor`:
  combinatorial exponent arrays and the Fourier phase-orthogonality factor.
* `cdfPairFactor`, `cdfRadialFactor`, `cdfSeriesTerm`, `cdfPartialSum`: termwise factors and
  finite triangular partial sums of the multivariate correlated Rayleigh joint CDF series.
* `antitoneSimplexFinset`, `nestedMonotoneSum`, `cdfPartialSum_eq_nestedMonotoneSum`: equality
  between `cdfPartialSum` and the nested triangular sum over antitone tuples
  `s₀ ≥ s₁ ≥ ... ≥ s_T ≥ 0` with `s_t^* = s_t - s_{t+1}`.

## Source correspondence

* Lemma 1 (eqs. (27)–(30)) and Appendix A (eq. (45)) of `CL2023-FAS-URLLC-v2.tex`
  (`arXiv:2310.14251v1`): combinatorial structure and triangular partial sums of the joint
  correlated Rayleigh CDF series.

## Formalization notes

* In `indexToPair1`, the source condition $\sum_{i=1}^{m'} (N - i) > t$ is repaired to
  $\sum_{i=1}^{m'} (N - i) \ge t$ (otherwise boundary indices such as $t = N - 1$ give $m = 2$,
  $n = 2$, violating $m < n$, and $t = T$ admits no $m'$), and the inverse coordinate is
  parenthesized as $t + m(m+1)/2 - (m-1)N$ to avoid natural-number underflow.
* In `cdfPairFactor`, the denominator $\det(\mathbf{J})$ is repaired to $\det(\mathbf{J})^{s_t^*}$.
* In `phaseIntegralFactor`, the spurious factor $(1/2)^{\sum_{t=1}^T s_t^*}$ is removed.
* In `cdfPartialSum` / `nestedMonotoneSum`, the final nested summation upper bound $s_T$ in
  $\sum_{s_T=0}^{s_T}$ is repaired to $s_{T-1}$ (with $s_1 \le s_0$).
-/

namespace Papers.arxiv_2310_14251

public section

open scoped BigOperators Matrix Real

/-! ### Pair indexing between `m < n` and `1, ..., N(N-1)/2` -/

/-- The 1-based linear index of an ordered pair `(m, n)` among pairs `1 ≤ m < n ≤ N`, given by
`n + (m - 1) * N - m * (m + 1) / 2`. -/
def pairToIndex1 (N m n : ℕ) : ℕ :=
  n + (m - 1) * N - m * (m + 1) / 2

/-- Unfolding lemma for `pairToIndex1`. -/
theorem pairToIndex1_def (N m n : ℕ) :
    pairToIndex1 N m n = n + (m - 1) * N - m * (m + 1) / 2 := by rfl

private lemma two_mul_tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

private lemma tri_succ (k : ℕ) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  apply Nat.mul_left_cancel (by omega : 0 < 2)
  have h1 : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := by
    simpa [add_assoc] using two_mul_tri (k + 1)
  have h2 := two_mul_tri k
  linarith

private lemma tri_le_mul {k N : ℕ} (hk : k + 1 ≤ N) : k * (k + 1) / 2 ≤ k * N :=
  (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left k hk)

private lemma sum_Icc_one_sub {N k : ℕ} (hk : k ≤ N) :
    ∑ i ∈ Finset.Icc 1 k, (N - i) = k * N - k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkN : k ≤ N := Nat.le_of_succ_le hk
    rw [Finset.sum_Icc_succ_top (by omega), ih hkN, tri_succ]
    set P := k * N
    set Q := k * (k + 1) / 2
    have hQP : Q ≤ P := tri_le_mul hk
    have hmul : (k + 1) * N = P + N := by ring
    rw [hmul]
    omega

/-- For `1 ≤ m < n ≤ N`, `pairToIndex1 N m n` equals the row-prefix sum
`∑ i ∈ Finset.Icc 1 (m - 1), (N - i)` plus the column offset `n - m`. -/
theorem pairToIndex1_eq_sum_add {N m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hn : n ≤ N) :
    pairToIndex1 N m n = (∑ i ∈ Finset.Icc 1 (m - 1), (N - i)) + (n - m) := by
  have hmN : m - 1 ≤ N := by omega
  rw [pairToIndex1_def, sum_Icc_one_sub hmN, Nat.sub_add_cancel hm]
  have htri : m * (m + 1) / 2 = (m - 1) * m / 2 + m := by
    have h := tri_succ (m - 1)
    rwa [Nat.sub_add_cancel hm, show m - 1 + 2 = m + 1 by omega] at h
  have hle : (m - 1) * m / 2 ≤ (m - 1) * N := by
    have h := tri_le_mul (k := m - 1) (N := N) (by omega)
    rwa [Nat.sub_add_cancel hm] at h
  set P := (m - 1) * N
  set Q := (m - 1) * m / 2
  rw [htri]
  omega

/-- For `1 ≤ m < n ≤ N`, `pairToIndex1 N m n` is at least `1`. -/
theorem pairToIndex1_pos {N m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hn : n ≤ N) :
    1 ≤ pairToIndex1 N m n := by
  rw [pairToIndex1_eq_sum_add hm hmn hn]
  omega

/-- For `1 ≤ m < n ≤ N`, `pairToIndex1 N m n` is at most `N * (N - 1) / 2`. -/
theorem pairToIndex1_le {N m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hn : n ≤ N) :
    pairToIndex1 N m n ≤ N * (N - 1) / 2 := by
  rw [pairToIndex1_eq_sum_add hm hmn hn]
  have hsum : (∑ i ∈ Finset.Icc 1 (m - 1), (N - i)) + (N - m) =
      ∑ i ∈ Finset.Icc 1 m, (N - i) := by
    conv_rhs => rw [← Nat.sub_add_cancel hm, Finset.sum_Icc_succ_top (by omega)]
    rw [Nat.sub_add_cancel hm]
  have hmN : m ≤ N := hmn.le.trans hn
  have hle : (∑ i ∈ Finset.Icc 1 (m - 1), (N - i)) + (n - m) ≤
      ∑ i ∈ Finset.Icc 1 m, (N - i) := by
    rw [← hsum]
    omega
  refine hle.trans ?_
  have hmono : ∑ i ∈ Finset.Icc 1 m, (N - i) ≤ ∑ i ∈ Finset.Icc 1 (N - 1), (N - i) := by
    by_cases hlast : m = N
    · subst hlast
      conv_lhs => rw [← Nat.sub_add_cancel hm, Finset.sum_Icc_succ_top (by omega)]
      rw [Nat.sub_add_cancel hm, Nat.sub_self, add_zero]
    · exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
  refine hmono.trans_eq ?_
  rw [sum_Icc_one_sub (Nat.sub_le N 1)]
  have hN1 : 1 ≤ N := hm.trans hmn.le |>.trans hn
  have hsub : N - 1 + 1 = N := Nat.sub_add_cancel hN1
  have hmul : (N - 1) * N = N * (N - 1) := mul_comm _ _
  have h2 : 2 * (N * (N - 1) / 2) = N * (N - 1) := by
    have := two_mul_tri (N - 1)
    rwa [hsub, hmul] at this
  have htri : (N - 1) * N / 2 ≤ (N - 1) * N := Nat.div_le_self _ 2
  rw [hsub, hmul]
  omega

/-- The repaired inverse of `pairToIndex1`: given a 1-based index `t`, `indexToPair1 N t` finds
the minimal `m' ∈ Finset.Icc 1 N` satisfying `t ≤ ∑ i ∈ Finset.Icc 1 m', (N - i)` and returns
`(m', t + m' * (m' + 1) / 2 - (m' - 1) * N)`. Outside the valid range it returns `(0, 0)`. -/
def indexToPair1 (N t : ℕ) : ℕ × ℕ :=
  if h : ∃ m' ∈ Finset.Icc 1 N, t ≤ ∑ i ∈ Finset.Icc 1 m', (N - i) then
    let S := (Finset.Icc 1 N).filter fun m' ↦ t ≤ ∑ i ∈ Finset.Icc 1 m', (N - i)
    let m := S.min' (by
      rcases h with ⟨m', hm', ht⟩
      exact ⟨m', Finset.mem_filter.mpr ⟨hm', ht⟩⟩)
    (m, t + m * (m + 1) / 2 - (m - 1) * N)
  else (0, 0)

/-- Unfolding lemma for `indexToPair1`. -/
theorem indexToPair1_def (N t : ℕ) :
    indexToPair1 N t =
      if h : ∃ m' ∈ Finset.Icc 1 N, t ≤ ∑ i ∈ Finset.Icc 1 m', (N - i) then
        let S := (Finset.Icc 1 N).filter fun m' ↦ t ≤ ∑ i ∈ Finset.Icc 1 m', (N - i)
        let m := S.min' (by
          rcases h with ⟨m', hm', ht⟩
          exact ⟨m', Finset.mem_filter.mpr ⟨hm', ht⟩⟩)
        (m, t + m * (m + 1) / 2 - (m - 1) * N)
      else (0, 0) := by rfl

/-- Left-inverse property: `indexToPair1` recovers `(m, n)` from `pairToIndex1 N m n` whenever
`1 ≤ m < n ≤ N`. -/
theorem indexToPair1_pairToIndex1 {N m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hn : n ≤ N) :
    indexToPair1 N (pairToIndex1 N m n) = (m, n) := by
  set t := pairToIndex1 N m n
  have ht_eq : t = (∑ i ∈ Finset.Icc 1 (m - 1), (N - i)) + (n - m) :=
    pairToIndex1_eq_sum_add hm hmn hn
  have hmN : m ≤ N := hmn.le.trans hn
  have hsum_m : (∑ i ∈ Finset.Icc 1 (m - 1), (N - i)) + (N - m) =
      ∑ i ∈ Finset.Icc 1 m, (N - i) := by
    conv_rhs => rw [← Nat.sub_add_cancel hm, Finset.sum_Icc_succ_top (by omega)]
    rw [Nat.sub_add_cancel hm]
  have ht_le_m : t ≤ ∑ i ∈ Finset.Icc 1 m, (N - i) := by
    rw [ht_eq, ← hsum_m]
    omega
  have hex : ∃ m' ∈ Finset.Icc 1 N, t ≤ ∑ i ∈ Finset.Icc 1 m', (N - i) :=
    ⟨m, Finset.mem_Icc.mpr ⟨hm, hmN⟩, ht_le_m⟩
  rw [indexToPair1_def, dite_eq_left hex]
  dsimp only
  set S := (Finset.Icc 1 N).filter fun m' ↦ t ≤ ∑ i ∈ Finset.Icc 1 m', (N - i)
  have hne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hmN⟩, ht_le_m⟩⟩
  have hmin_eq : S.min' hne = m := by
    refine le_antisymm (Finset.min'_le S m (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm, hmN⟩, ht_le_m⟩)) ?_
    by_contra hlt
    push Not at hlt
    have hmem := Finset.min'_mem S hne
    rw [Finset.mem_filter] at hmem
    have hsub : ∑ i ∈ Finset.Icc 1 (S.min' hne), (N - i) ≤
        ∑ i ∈ Finset.Icc 1 (m - 1), (N - i) :=
      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
    omega
  rw [hmin_eq]
  refine Prod.ext rfl ?_
  dsimp only
  have htri : m * (m + 1) / 2 = (m - 1) * m / 2 + m := by
    have h := tri_succ (m - 1)
    rwa [Nat.sub_add_cancel hm, show m - 1 + 2 = m + 1 by omega] at h
  have h1 : (m - 1) * m / 2 ≤ (m - 1) * N := by
    have h := tri_le_mul (k := m - 1) (N := N) (by omega)
    rwa [Nat.sub_add_cancel hm] at h
  dsimp [t]
  rw [pairToIndex1_def]
  set P := (m - 1) * N
  set Q := (m - 1) * m / 2
  rw [htri]
  omega

/-- Right-inverse property: for `1 ≤ t ≤ N * (N - 1) / 2`, `indexToPair1 N t` produces a valid
ordered pair `(m, n)` with `1 ≤ m < n ≤ N` satisfying `pairToIndex1 N m n = t`. -/
theorem pairToIndex1_indexToPair1 {N t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ N * (N - 1) / 2) :
    1 ≤ (indexToPair1 N t).1 ∧ (indexToPair1 N t).1 < (indexToPair1 N t).2 ∧
      (indexToPair1 N t).2 ≤ N ∧
      pairToIndex1 N (indexToPair1 N t).1 (indexToPair1 N t).2 = t := by
  have hTpos : 1 ≤ N * (N - 1) / 2 := ht1.trans ht2
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    have : N = 0 ∨ N = 1 := by omega
    rcases this with rfl | rfl
    · simp at hTpos
    · simp at hTpos
  have hsum_top : ∑ i ∈ Finset.Icc 1 (N - 1), (N - i) = N * (N - 1) / 2 := by
    rw [sum_Icc_one_sub (Nat.sub_le N 1)]
    have hsub : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
    have hmul : (N - 1) * N = N * (N - 1) := mul_comm _ _
    have h2 : 2 * (N * (N - 1) / 2) = N * (N - 1) := by
      have := two_mul_tri (N - 1)
      rwa [hsub, hmul] at this
    rw [hsub, hmul]
    omega
  have hex : ∃ m' ∈ Finset.Icc 1 N, t ≤ ∑ i ∈ Finset.Icc 1 m', (N - i) :=
    ⟨N - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ht2.trans_eq hsum_top.symm⟩
  rw [indexToPair1_def, dite_eq_left hex]
  dsimp only
  set S := (Finset.Icc 1 N).filter fun m' ↦ t ≤ ∑ i ∈ Finset.Icc 1 m', (N - i)
  have hne : S.Nonempty :=
    ⟨N - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      ht2.trans_eq hsum_top.symm⟩⟩
  set m := S.min' hne
  have hm_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_mem.1).1
  have hm_top : m ≤ N - 1 := Finset.min'_le S (N - 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ht2.trans_eq hsum_top.symm⟩)
  have hlt_prev : ∑ i ∈ Finset.Icc 1 (m - 1), (N - i) < t := by
    by_cases hm_eq : m = 1
    · rw [hm_eq]
      simp
      omega
    · have hnot : m - 1 ∉ S := fun h ↦ by
        have := Finset.min'_le S (m - 1) h
        omega
      rw [Finset.mem_filter, Finset.mem_Icc] at hnot
      push Not at hnot
      exact hnot ⟨by omega, by omega⟩
  have hm_le_sum : t ≤ ∑ i ∈ Finset.Icc 1 m, (N - i) := hm_mem.2
  have hsum_m : (∑ i ∈ Finset.Icc 1 (m - 1), (N - i)) + (N - m) =
      ∑ i ∈ Finset.Icc 1 m, (N - i) := by
    conv_rhs => rw [← Nat.sub_add_cancel hm1, Finset.sum_Icc_succ_top (by omega)]
    rw [Nat.sub_add_cancel hm1]
  have hsub_prev := sum_Icc_one_sub (by omega : m - 1 ≤ N)
  have htri : m * (m + 1) / 2 = (m - 1) * m / 2 + m := by
    have h := tri_succ (m - 1)
    rwa [Nat.sub_add_cancel hm1, show m - 1 + 2 = m + 1 by omega] at h
  have hle_tri : (m - 1) * m / 2 ≤ (m - 1) * N := by
    have h := tri_le_mul (k := m - 1) (N := N) (by omega)
    rwa [Nat.sub_add_cancel hm1] at h
  set P := (m - 1) * N
  set Q := (m - 1) * m / 2
  set n := t + m * (m + 1) / 2 - (m - 1) * N
  have hn_def : n = t + (Q + m) - P := by simp [n, htri, P, Q]
  have hsub_prev' : ∑ i ∈ Finset.Icc 1 (m - 1), (N - i) = P - Q := by
    simpa [P, Q, Nat.sub_add_cancel hm1] using hsub_prev
  have hn_gt : m < n := by omega
  have hn_le : n ≤ N := by omega
  refine ⟨hm1, hn_gt, hn_le, ?_⟩
  rw [pairToIndex1_def, htri]
  omega

/-- The equivalence between ordered pairs `{p : Fin N × Fin N // p.1 < p.2}` and
`Fin (N * (N - 1) / 2)`, constructed from `pairToIndex1` and `indexToPair1`. -/
def pairEquivFinT (N : ℕ) : {p : Fin N × Fin N // p.1 < p.2} ≃ Fin (N * (N - 1) / 2) where
  toFun p :=
    ⟨pairToIndex1 N (p.1.1.val + 1) (p.1.2.val + 1) - 1, by
      have hm : 1 ≤ p.1.1.val + 1 := Nat.succ_pos _
      have hmn : p.1.1.val + 1 < p.1.2.val + 1 := Nat.succ_lt_succ p.2
      have hn : p.1.2.val + 1 ≤ N := p.1.2.isLt
      have hpos := pairToIndex1_pos hm hmn hn
      have hle := pairToIndex1_le hm hmn hn
      omega⟩
  invFun t :=
    let q := indexToPair1 N (t.val + 1)
    have hq := pairToIndex1_indexToPair1 (by omega : 1 ≤ t.val + 1) t.isLt
    have hq1 : 1 ≤ q.1 := hq.1
    have hq12 : q.1 < q.2 := hq.2.1
    have hq2 : q.2 ≤ N := hq.2.2.1
    ⟨(⟨q.1 - 1, by omega⟩, ⟨q.2 - 1, by omega⟩), by
      change q.1 - 1 < q.2 - 1
      omega⟩
  left_inv p := by
    have hm : 1 ≤ p.1.1.val + 1 := Nat.succ_pos _
    have hmn : p.1.1.val + 1 < p.1.2.val + 1 := Nat.succ_lt_succ p.2
    have hn : p.1.2.val + 1 ≤ N := p.1.2.isLt
    have hpos := pairToIndex1_pos hm hmn hn
    have heq : pairToIndex1 N (p.1.1.val + 1) (p.1.2.val + 1) - 1 + 1 =
        pairToIndex1 N (p.1.1.val + 1) (p.1.2.val + 1) := Nat.sub_add_cancel hpos
    ext
    · simp [heq, indexToPair1_pairToIndex1 hm hmn hn]
    · simp [heq, indexToPair1_pairToIndex1 hm hmn hn]
  right_inv t := by
    have hq := pairToIndex1_indexToPair1 (by omega : 1 ≤ t.val + 1) t.isLt
    ext
    dsimp
    have h1 : (indexToPair1 N (t.val + 1)).1 - 1 + 1 = (indexToPair1 N (t.val + 1)).1 :=
      Nat.sub_add_cancel hq.1
    have h2 : (indexToPair1 N (t.val + 1)).2 - 1 + 1 = (indexToPair1 N (t.val + 1)).2 :=
      Nat.sub_add_cancel (le_trans hq.1 hq.2.1.le)
    rw [h1, h2, hq.2.2.2]
    omega

/-- The underlying `ℕ` value of `pairEquivFinT N p`. -/
@[simp, grind =]
theorem pairEquivFinT_apply_val (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2}) :
    (pairEquivFinT N p).val = pairToIndex1 N (p.1.1.val + 1) (p.1.2.val + 1) - 1 := by rfl

/-! ### Combinatorial exponent matrices, phase integrals, and series terms -/

/-- Upper-triangular matrix `S^*` carrying the pair exponents `sStar` above the diagonal. -/
def upperTriExponentMatrix {N : ℕ} (sStar : Fin (N * (N - 1) / 2) → ℕ) :
    Matrix (Fin N) (Fin N) ℕ :=
  Matrix.of fun m n ↦ if h : m < n then sStar (pairEquivFinT N ⟨(m, n), h⟩) else 0

/-- Unfolding lemma for `upperTriExponentMatrix`. -/
theorem upperTriExponentMatrix_def {N : ℕ} (sStar : Fin (N * (N - 1) / 2) → ℕ) :
    upperTriExponentMatrix sStar =
      Matrix.of fun m n ↦ if h : m < n then sStar (pairEquivFinT N ⟨(m, n), h⟩) else 0 := by rfl

@[simp, grind =]
theorem upperTriExponentMatrix_apply_lt {N : ℕ} (sStar : Fin (N * (N - 1) / 2) → ℕ)
    {m n : Fin N} (h : m < n) :
    upperTriExponentMatrix sStar m n = sStar (pairEquivFinT N ⟨(m, n), h⟩) := by
  rw [upperTriExponentMatrix_def, Matrix.of_apply, dite_eq_left h]

@[simp, grind =]
theorem upperTriExponentMatrix_apply_le {N : ℕ} (sStar : Fin (N * (N - 1) / 2) → ℕ)
    {m n : Fin N} (h : n ≤ m) :
    upperTriExponentMatrix sStar m n = 0 := by
  rw [upperTriExponentMatrix_def, Matrix.of_apply, dite_eq_right (not_lt.mpr h)]

/-- The radial exponent `sBar sStar n` for port `n`, combining all pair exponents incident to `n`
plus `1` from the polar Jacobian. -/
def sBar {N : ℕ} (sStar : Fin (N * (N - 1) / 2) → ℕ) (n : Fin N) : ℕ :=
  ∑ i, upperTriExponentMatrix sStar n i +
    ∑ i with i < n, upperTriExponentMatrix sStar i n + 1

/-- Unfolding lemma for `sBar`. -/
theorem sBar_def {N : ℕ} (sStar : Fin (N * (N - 1) / 2) → ℕ) (n : Fin N) :
    sBar sStar n = ∑ i, upperTriExponentMatrix sStar n i +
      ∑ i with i < n, upperTriExponentMatrix sStar i n + 1 := by rfl

/-- `sBar sStar n` is always at least `1`. -/
theorem sBar_pos {N : ℕ} (sStar : Fin (N * (N - 1) / 2) → ℕ) (n : Fin N) :
    1 ≤ sBar sStar n := by
  rw [sBar_def]
  omega

/-- Upper-triangular integer phase matrix `G` with entries `2 * v t - sStar t` for `m < n`. -/
def phaseMatrix {N : ℕ} (sStar v : Fin (N * (N - 1) / 2) → ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun m n ↦
    if h : m < n then
      let t := pairEquivFinT N ⟨(m, n), h⟩
      2 * (v t : ℤ) - (sStar t : ℤ)
    else 0

/-- Unfolding lemma for `phaseMatrix`. -/
theorem phaseMatrix_def {N : ℕ} (sStar v : Fin (N * (N - 1) / 2) → ℕ) :
    phaseMatrix sStar v = Matrix.of fun m n ↦
      if h : m < n then
        let t := pairEquivFinT N ⟨(m, n), h⟩
        2 * (v t : ℤ) - (sStar t : ℤ)
      else 0 := by rfl

@[simp, grind =]
theorem phaseMatrix_apply_lt {N : ℕ} (sStar v : Fin (N * (N - 1) / 2) → ℕ)
    {m n : Fin N} (h : m < n) :
    phaseMatrix sStar v m n =
      2 * (v (pairEquivFinT N ⟨(m, n), h⟩) : ℤ) - (sStar (pairEquivFinT N ⟨(m, n), h⟩) : ℤ) := by
  rw [phaseMatrix_def, Matrix.of_apply, dite_eq_left h]

@[simp, grind =]
theorem phaseMatrix_apply_le {N : ℕ} (sStar v : Fin (N * (N - 1) / 2) → ℕ)
    {m n : Fin N} (h : n ≤ m) :
    phaseMatrix sStar v m n = 0 := by
  rw [phaseMatrix_def, Matrix.of_apply, dite_eq_right (not_lt.mpr h)]

/-- The net Fourier character exponent `Δᵢ` for angle `θᵢ` in the phase integral. -/
def phaseBalance {N : ℕ} (sStar v : Fin (N * (N - 1) / 2) → ℕ) (i : Fin N) : ℤ :=
  ∑ n, phaseMatrix sStar v i n - ∑ n, phaseMatrix sStar v n i - phaseMatrix sStar v i i

/-- Unfolding lemma for `phaseBalance`. -/
theorem phaseBalance_def {N : ℕ} (sStar v : Fin (N * (N - 1) / 2) → ℕ) (i : Fin N) :
    phaseBalance sStar v i =
      ∑ n, phaseMatrix sStar v i n - ∑ n, phaseMatrix sStar v n i -
        phaseMatrix sStar v i i := by rfl

private lemma prod_pair_eq_prod_ite {N : ℕ} {M : Type*} [CommMonoid M]
    (f : {p : Fin N × Fin N // p.1 < p.2} → M) :
    (∏ p : {p : Fin N × Fin N // p.1 < p.2}, f p) =
      ∏ p : Fin N × Fin N, if h : p.1 < p.2 then f ⟨p, h⟩ else 1 := by
  classical
  have h1 : (∏ p : Fin N × Fin N, if h : p.1 < p.2 then f ⟨p, h⟩ else 1) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        if h : p.1 < p.2 then f ⟨p, h⟩ else 1 := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Fin N × Fin N ↦ p.1 < p.2)]
    have hfalse : (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1 < p.2),
        if h : p.1 < p.2 then f ⟨p, h⟩ else 1) = 1 :=
      Finset.prod_eq_one fun p hp ↦ dite_eq_right (Finset.mem_filter.mp hp).2
    rw [hfalse, mul_one]
  rw [h1]
  refine Finset.prod_bij (fun p _ ↦ p.1)
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
    (fun p _ ↦ by rw [dite_eq_left p.2])

/-- Rewrite a sum over strictly ordered pairs `{p : Fin N × Fin N // p.1 < p.2}` as a sum over all
pairs `Fin N × Fin N` guarded by `p.1 < p.2`. -/
theorem sum_pair_eq_sum_ite {N : ℕ} {M : Type*} [AddCommMonoid M]
    (f : {p : Fin N × Fin N // p.1 < p.2} → M) :
    (∑ p : {p : Fin N × Fin N // p.1 < p.2}, f p) =
      ∑ p : Fin N × Fin N, if h : p.1 < p.2 then f ⟨p, h⟩ else 0 := by
  classical
  have h1 : (∑ p : Fin N × Fin N, if h : p.1 < p.2 then f ⟨p, h⟩ else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        if h : p.1 < p.2 then f ⟨p, h⟩ else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin N × Fin N ↦ p.1 < p.2)]
    have hfalse : (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1 < p.2),
        if h : p.1 < p.2 then f ⟨p, h⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ dite_eq_right (Finset.mem_filter.mp hp).2
    rw [hfalse, add_zero]
  rw [h1]
  refine Finset.sum_bij (fun p _ ↦ p.1)
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
    (fun p _ ↦ by rw [dite_eq_left p.2])

/-- Combine the polar Jacobian factor `∏ n, ρ n` with the pairwise radial powers
`∏ t, ρ p.1 ^ sStar t * ρ p.2 ^ sStar t` into `∏ n, ρ n ^ sBar sStar n`. -/
theorem prod_rho_mul_prod_pair {N : ℕ} (ρ : Fin N → ℝ)
    (sStar : Fin (N * (N - 1) / 2) → ℕ) :
    (∏ n : Fin N, ρ n) *
        (∏ t : Fin (N * (N - 1) / 2),
          let p := ((pairEquivFinT N).symm t).1
          ρ p.1 ^ sStar t * ρ p.2 ^ sStar t) =
      ∏ n : Fin N, ρ n ^ sBar sStar n := by
  have hsplit :
      (∏ t : Fin (N * (N - 1) / 2),
          let p := ((pairEquivFinT N).symm t).1
          ρ p.1 ^ sStar t * ρ p.2 ^ sStar t) =
        (∏ t : Fin (N * (N - 1) / 2), ρ ((pairEquivFinT N).symm t).1.1 ^ sStar t) *
        (∏ t : Fin (N * (N - 1) / 2), ρ ((pairEquivFinT N).symm t).1.2 ^ sStar t) :=
    Finset.prod_mul_distrib
  have hleft :
      (∏ t : Fin (N * (N - 1) / 2), ρ ((pairEquivFinT N).symm t).1.1 ^ sStar t) =
        ∏ n : Fin N, ρ n ^ ∑ i, upperTriExponentMatrix sStar n i := by
    rw [← Equiv.prod_comp (pairEquivFinT N)
      (fun t ↦ ρ ((pairEquivFinT N).symm t).1.1 ^ sStar t)]
    simp_rw [Equiv.symm_apply_apply]
    rw [prod_pair_eq_prod_ite (fun p ↦ ρ p.1.1 ^ sStar (pairEquivFinT N p))]
    have hite :
        (∏ p : Fin N × Fin N,
            if h : p.1 < p.2 then ρ p.1 ^ sStar (pairEquivFinT N ⟨p, h⟩) else 1) =
          ∏ n : Fin N, ∏ i : Fin N, ρ n ^ upperTriExponentMatrix sStar n i := by
      rw [← Fintype.prod_prod_type']
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      by_cases h : p.1 < p.2
      · rw [dite_eq_left h, upperTriExponentMatrix_apply_lt sStar h]
      · rw [dite_eq_right h, upperTriExponentMatrix_apply_le sStar (not_lt.mp h), pow_zero]
    rw [hite]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum]
  have hright :
      (∏ t : Fin (N * (N - 1) / 2), ρ ((pairEquivFinT N).symm t).1.2 ^ sStar t) =
        ∏ n : Fin N, ρ n ^ ∑ i with i < n, upperTriExponentMatrix sStar i n := by
    rw [← Equiv.prod_comp (pairEquivFinT N)
      (fun t ↦ ρ ((pairEquivFinT N).symm t).1.2 ^ sStar t)]
    simp_rw [Equiv.symm_apply_apply]
    rw [prod_pair_eq_prod_ite (fun p ↦ ρ p.1.2 ^ sStar (pairEquivFinT N p))]
    have hite :
        (∏ p : Fin N × Fin N,
            if h : p.1 < p.2 then ρ p.2 ^ sStar (pairEquivFinT N ⟨p, h⟩) else 1) =
          ∏ n : Fin N, ∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < n),
            ρ n ^ upperTriExponentMatrix sStar i n := by
      rw [Fintype.prod_prod_type_right]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N ↦ i < n)]
      have hfalse :
          (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ i < n),
              if h : i < n then ρ n ^ sStar (pairEquivFinT N ⟨(i, n), h⟩) else 1) = 1 :=
        Finset.prod_eq_one fun i hi ↦ dite_eq_right (Finset.mem_filter.mp hi).2
      rw [hfalse, mul_one]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n := (Finset.mem_filter.mp hi).2
      rw [dite_eq_left hi_lt, upperTriExponentMatrix_apply_lt sStar hi_lt]
    rw [hite]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hsplit, hleft, hright, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [sBar_def, pow_add, pow_add, pow_one]
  ring

/-- Rearrange the phase-balance linear combination `∑ i, phaseBalance sStar w i * θ i` into a sum
over ordered pairs `t`. -/
theorem sum_phaseBalance_mul {N : ℕ} (θ : Fin N → ℝ)
    (sStar w : Fin (N * (N - 1) / 2) → ℕ) :
    ∑ i : Fin N, (phaseBalance sStar w i : ℝ) * θ i =
      ∑ t : Fin (N * (N - 1) / 2),
        let p := ((pairEquivFinT N).symm t).1
        ((2 * (w t : ℤ) - (sStar t : ℤ) : ℤ) : ℝ) * (θ p.1 - θ p.2) := by
  have hbal (i : Fin N) :
      (phaseBalance sStar w i : ℝ) =
        ∑ n, (phaseMatrix sStar w i n : ℝ) - ∑ n, (phaseMatrix sStar w n i : ℝ) := by
    rw [phaseBalance_def, phaseMatrix_apply_le sStar w le_rfl, sub_zero]
    push_cast
    rfl
  simp_rw [hbal, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i n ↦ (phaseMatrix sStar w n i : ℝ) * θ i)]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  rw [← Fintype.sum_prod_type' (fun i n ↦ (phaseMatrix sStar w i n : ℝ) * (θ i - θ n))]
  rw [← Equiv.sum_comp (pairEquivFinT N)
    (fun t ↦
      let p := ((pairEquivFinT N).symm t).1
      ((2 * (w t : ℤ) - (sStar t : ℤ) : ℤ) : ℝ) * (θ p.1 - θ p.2))]
  simp_rw [Equiv.symm_apply_apply]
  rw [sum_pair_eq_sum_ite]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : p.1 < p.2
  · rw [dite_eq_left h, phaseMatrix_apply_lt sStar w h]
  · rw [dite_eq_right h, phaseMatrix_apply_le sStar w (not_lt.mp h), Int.cast_zero, zero_mul]

noncomputable section

/-- The phase integral factor `g(s^*)` (repaired without the spurious `(1/2) ^ ∑ s^*`). -/
def phaseIntegralFactor {N : ℕ} (sStar : Fin (N * (N - 1) / 2) → ℕ) : ℝ :=
  (2 * Real.pi) ^ N *
    ∑ v : (t : Fin (N * (N - 1) / 2)) → Fin (sStar t + 1),
      (∏ t, (Nat.choose (sStar t) (v t : ℕ) : ℝ)) *
        ∏ i : Fin N, (if phaseBalance sStar (fun t ↦ (v t : ℕ)) i = 0 then (1 : ℝ) else 0)

/-- Unfolding lemma for `phaseIntegralFactor`. -/
theorem phaseIntegralFactor_def {N : ℕ} (sStar : Fin (N * (N - 1) / 2) → ℕ) :
    phaseIntegralFactor sStar = (2 * Real.pi) ^ N *
      ∑ v : (t : Fin (N * (N - 1) / 2)) → Fin (sStar t + 1),
        (∏ t, (Nat.choose (sStar t) (v t : ℕ) : ℝ)) *
          ∏ i : Fin N,
            (if phaseBalance sStar (fun t ↦ (v t : ℕ)) i = 0 then (1 : ℝ) else 0) := by rfl

/-- The off-diagonal pair factor `P_t` (repaired with denominator `(sStar t)! * D ^ (sStar t)`). -/
def cdfPairFactor {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (sStar : Fin (N * (N - 1) / 2) → ℕ) (t : Fin (N * (N - 1) / 2)) : ℝ :=
  let D := J.det
  let K := J.adjugate
  let p := ((pairEquivFinT N).symm t).1
  (-(K p.1 p.2)) ^ sStar t / ((sStar t).factorial * D ^ sStar t)

/-- Unfolding lemma for `cdfPairFactor`. -/
theorem cdfPairFactor_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (sStar : Fin (N * (N - 1) / 2) → ℕ) (t : Fin (N * (N - 1) / 2)) :
    cdfPairFactor J sStar t =
      let D := J.det
      let K := J.adjugate
      let p := ((pairEquivFinT N).symm t).1
      (-(K p.1 p.2)) ^ sStar t / ((sStar t).factorial * D ^ sStar t) := by rfl

/-- The radial Gamma-difference factor `P_n` for port `n` and threshold `r n`. -/
def cdfRadialFactor {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ)
    (sStar : Fin (N * (N - 1) / 2) → ℕ) (n : Fin N) : ℝ :=
  let D := J.det
  let K := J.adjugate
  let sb := sBar sStar n
  (1 / 2) * (K n n / D) ^ (-((sb : ℝ) + 1) / 2) *
    (Real.Gamma ((1 + (sb : ℝ)) / 2) -
      Real.upperIncompleteGamma ((1 + (sb : ℝ)) / 2) (K n n * r n ^ 2 / D))

/-- Unfolding lemma for `cdfRadialFactor`. -/
theorem cdfRadialFactor_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ)
    (sStar : Fin (N * (N - 1) / 2) → ℕ) (n : Fin N) :
    cdfRadialFactor J r sStar n =
      let D := J.det
      let K := J.adjugate
      let sb := sBar sStar n
      (1 / 2) * (K n n / D) ^ (-((sb : ℝ) + 1) / 2) *
        (Real.Gamma ((1 + (sb : ℝ)) / 2) -
          Real.upperIncompleteGamma ((1 + (sb : ℝ)) / 2) (K n n * r n ^ 2 / D)) := by rfl

/-- The `sStar`-th term of the multivariate correlated Rayleigh joint CDF series. -/
def cdfSeriesTerm {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ)
    (sStar : Fin (N * (N - 1) / 2) → ℕ) : ℝ :=
  (phaseIntegralFactor sStar / (Real.pi ^ N * J.det)) *
    (∏ t, cdfPairFactor J sStar t) * (∏ n, cdfRadialFactor J r sStar n)

/-- Unfolding lemma for `cdfSeriesTerm`. -/
theorem cdfSeriesTerm_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ)
    (sStar : Fin (N * (N - 1) / 2) → ℕ) :
    cdfSeriesTerm J r sStar =
      (phaseIntegralFactor sStar / (Real.pi ^ N * J.det)) *
        (∏ t, cdfPairFactor J sStar t) * (∏ n, cdfRadialFactor J r sStar n) := by rfl

/-- The finite set of difference tuples `sStar : Fin T → ℕ` satisfying `∑ t, sStar t ≤ s₀`. -/
def boundedExponentFinset (T s₀ : ℕ) : Finset (Fin T → ℕ) :=
  (Fintype.piFinset fun _ : Fin T ↦ Finset.range (s₀ + 1)).filter fun sStar ↦ ∑ t, sStar t ≤ s₀

theorem mem_boundedExponentFinset {T s₀ : ℕ} {sStar : Fin T → ℕ} :
    sStar ∈ boundedExponentFinset T s₀ ↔ ∑ t, sStar t ≤ s₀ := by
  rw [boundedExponentFinset, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨fun t ↦ Finset.mem_range.mpr ?_, h⟩
    exact Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)).trans h)

/-- The `s₀`-th partial sum of the joint Rayleigh CDF series over all `sStar` with
`∑ t, sStar t ≤ s₀`. -/
def cdfPartialSum {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) (s₀ : ℕ) : ℝ :=
  ∑ sStar ∈ boundedExponentFinset (N * (N - 1) / 2) s₀, cdfSeriesTerm J r sStar

/-- Unfolding lemma for `cdfPartialSum`. -/
theorem cdfPartialSum_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) (s₀ : ℕ) :
    cdfPartialSum J r s₀ =
      ∑ sStar ∈ boundedExponentFinset (N * (N - 1) / 2) s₀, cdfSeriesTerm J r sStar := by rfl

/-- The finite set of antitone tuples `s : Fin (T + 1) → ℕ` bounded by `s₀` with terminal
coordinate `s (Fin.last T) = 0`. -/
def antitoneSimplexFinset (T s₀ : ℕ) : Finset (Fin (T + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (T + 1) ↦ Finset.range (s₀ + 1)).filter
    fun s ↦ Antitone s ∧ s (Fin.last T) = 0

theorem mem_antitoneSimplexFinset {T s₀ : ℕ} {s : Fin (T + 1) → ℕ} :
    s ∈ antitoneSimplexFinset T s₀ ↔ Antitone s ∧ s (Fin.last T) = 0 ∧ s 0 ≤ s₀ := by
  rw [antitoneSimplexFinset, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨h.2.1, h.2.2, Nat.lt_succ_iff.mp (Finset.mem_range.mp (h.1 0))⟩
  · intro h
    refine ⟨fun j ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ((h.1 (Fin.zero_le j)).trans h.2.2)),
      h.1, h.2.1⟩

/-- The recursive nested triangular sum `∑_{s₁=0}^{s₀} ∑_{s₂=0}^{s₁} ⋯ ∑_{s_T=0}^{s_{T-1}}`. -/
def nestedMonotoneSum : {T : ℕ} → ((Fin (T + 1) → ℕ) → ℝ) → ℕ → ℝ
  | 0, g, _ => g (fun _ ↦ 0)
  | _ + 1, g, bound =>
      ∑ sHead ∈ Finset.range (bound + 1),
        nestedMonotoneSum (fun sRest ↦ g (Fin.cons sHead sRest)) sHead

private lemma antitone_cons_iff {T : ℕ} (sHead : ℕ) (sRest : Fin (T + 1) → ℕ) :
    Antitone (Fin.cons sHead sRest : Fin (T + 2) → ℕ) ↔ Antitone sRest ∧ sRest 0 ≤ sHead := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · simpa using h (Fin.succ_le_succ_iff.mpr hij)
    · simpa using h (Fin.zero_le (Fin.succ 0))
  · rintro ⟨hanti, h0⟩ i j hij
    refine Fin.cases (fun j hij ↦ ?_) (fun i j hij ↦ ?_) i j hij
    · refine Fin.cases (fun _ ↦ le_rfl) (fun j _ ↦ (hanti (Fin.zero_le j)).trans h0) j hij
    · refine Fin.cases (fun hij ↦ absurd hij (Fin.succ_pos i).not_ge) (fun j hij ↦ ?_) j hij
      exact hanti (Fin.succ_le_succ_iff.mp hij)

private lemma nestedMonotoneSum_eq_sum_antitoneSimplexFinset {T : ℕ} :
    ∀ (g : (Fin (T + 1) → ℕ) → ℝ) (s₀ : ℕ),
      nestedMonotoneSum g s₀ = ∑ s ∈ antitoneSimplexFinset T s₀, g s := by
  induction T with
  | zero =>
    intro g s₀
    have hset : antitoneSimplexFinset 0 s₀ = {fun _ ↦ 0} := by
      ext s
      rw [mem_antitoneSimplexFinset, Finset.mem_singleton]
      constructor
      · intro h
        funext i
        rw [Fin.fin_one_eq_zero i]
        exact h.2.1
      · intro h
        subst h
        exact ⟨antitone_const, rfl, Nat.zero_le _⟩
    rw [hset, Finset.sum_singleton]
    rfl
  | succ T ih =>
    intro g s₀
    rw [nestedMonotoneSum]
    simp_rw [ih]
    have hsigma :
        (∑ sHead ∈ Finset.range (s₀ + 1),
            ∑ sRest ∈ antitoneSimplexFinset T sHead, g (Fin.cons sHead sRest)) =
          ∑ p ∈ (Finset.range (s₀ + 1)).sigma (fun sHead ↦ antitoneSimplexFinset T sHead),
            g (Fin.cons p.1 p.2) :=
      (Finset.sum_sigma (Finset.range (s₀ + 1)) (fun sHead ↦ antitoneSimplexFinset T sHead)
        (fun p ↦ g (Fin.cons p.1 p.2))).symm
    rw [hsigma]
    refine Finset.sum_bij
      (fun (p : Σ _ : ℕ, Fin (T + 1) → ℕ) _ ↦ Fin.cons (α := fun _ ↦ ℕ) p.1 p.2)
      ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_range, mem_antitoneSimplexFinset] at hp
      rw [mem_antitoneSimplexFinset]
      refine ⟨(antitone_cons_iff p.1 p.2).mpr ⟨hp.2.1, hp.2.2.2⟩, ?_, Nat.lt_succ_iff.mp hp.1⟩
      change Fin.cons (α := fun _ ↦ ℕ) p.1 p.2 (Fin.last T).succ = 0
      simpa using hp.2.2.1
    · intro p₁ _ p₂ _ h
      have h0 : p₁.1 = p₂.1 := by simpa using congrArg (fun f ↦ f 0) h
      have htail : p₁.2 = p₂.2 := by
        funext i
        simpa using congrArg (fun f ↦ f i.succ) h
      exact Sigma.ext h0 (heq_of_eq htail)
    · intro s hs
      rw [mem_antitoneSimplexFinset] at hs
      have hcons := (antitone_cons_iff (s 0) (Fin.tail s)).mp (by simpa using hs.1)
      refine ⟨⟨s 0, Fin.tail s⟩, ?_, Fin.cons_self_tail s⟩
      rw [Finset.mem_sigma, Finset.mem_range, mem_antitoneSimplexFinset]
      refine ⟨Nat.lt_succ_of_le hs.2.2, hcons.1, ?_, hcons.2⟩
      change s (Fin.last T).succ = 0
      simpa using hs.2.1

private lemma sum_tail_diffs_eq {T : ℕ} :
    ∀ (s : Fin (T + 1) → ℕ) (_ : Antitone s) (j : Fin (T + 1)),
      (∑ t : Fin T with j.val ≤ t.val, (s t.castSucc - s t.succ)) = s j - s (Fin.last T) := by
  induction T with
  | zero =>
    intro s _ j
    rw [Fin.fin_one_eq_zero j, Fin.last_zero]
    simp
  | succ T ih =>
    intro s hs j
    have htail : Antitone (Fin.tail s) := fun a b hab ↦ hs (Fin.succ_le_succ_iff.mpr hab)
    refine Fin.cases ?_ ?_ j
    · have hfilt0 :
          (∑ x : Fin (T + 1) with (0 : Fin (T + 2)).val ≤ x.val, (s x.castSucc - s x.succ)) =
            ∑ x : Fin (T + 1), (s x.castSucc - s x.succ) :=
        Finset.sum_filter_of_ne fun x _ ↦ by simp
      rw [hfilt0, Fin.sum_univ_succ]
      have ih0 := ih (Fin.tail s) htail 0
      have hfilt0' :
          (∑ x : Fin T with (0 : Fin (T + 1)).val ≤ x.val,
              (Fin.tail s x.castSucc - Fin.tail s x.succ)) =
            ∑ x : Fin T, (s x.succ.castSucc - s x.succ.succ) := by
        rw [Finset.sum_filter_of_ne fun x _ ↦ by simp]
        rfl
      rw [hfilt0'] at ih0
      have hcongr :
          (∑ x : Fin T, (s (Fin.castSucc x.succ) - s x.succ.succ)) =
            ∑ x : Fin T, (s x.succ.castSucc - s x.succ.succ) :=
        Finset.sum_congr rfl fun x _ ↦ by rfl
      rw [hcongr, ih0]
      have h10 : s 1 ≤ s 0 := hs (Fin.zero_le 1)
      have hlast : s (Fin.last (T + 1)) ≤ s 1 := hs (Fin.le_last _)
      change (s 0 - s 1) + (s 1 - s (Fin.last (T + 1))) = s 0 - s (Fin.last (T + 1))
      omega
    · intro j'
      have hstep :
          (∑ t : Fin (T + 1) with j'.succ.val ≤ t.val, (s t.castSucc - s t.succ)) =
            ∑ t : Fin T with j'.val ≤ t.val, (Fin.tail s t.castSucc - Fin.tail s t.succ) := by
        rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
        have h0 : ¬ j'.succ.val ≤ (0 : Fin (T + 1)).val := by simp
        rw [ite_eq_right h0, zero_add]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp [Fin.tail]
      rw [hstep, ih (Fin.tail s) htail j']
      rfl

/-- `cdfPartialSum` equals the nested triangular sum over antitone tuples `s₀ ≥ s₁ ≥ ... ≥ s_T ≥ 0`
with `s_t^* = s_t - s_{t+1}` and `s_{T+1} = 0`. -/
theorem cdfPartialSum_eq_nestedMonotoneSum {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (r : Fin N → ℝ) (s₀ : ℕ) :
    cdfPartialSum J r s₀ =
      nestedMonotoneSum
        (fun s ↦ cdfSeriesTerm J r (fun t ↦ s t.castSucc - s t.succ)) s₀ := by
  set T := N * (N - 1) / 2
  rw [cdfPartialSum_def, nestedMonotoneSum_eq_sum_antitoneSimplexFinset]
  symm
  refine Finset.sum_bij (fun s _ t ↦ s t.castSucc - s t.succ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro s hs
    rw [mem_antitoneSimplexFinset] at hs
    rw [mem_boundedExponentFinset]
    have h0 := sum_tail_diffs_eq s hs.1 0
    have hfilt : (∑ t : Fin T with (0 : Fin (T + 1)).val ≤ t.val, (s t.castSucc - s t.succ)) =
        ∑ t : Fin T, (s t.castSucc - s t.succ) :=
      Finset.sum_filter_of_ne fun t _ ↦ by simp
    rw [hfilt, hs.2.1, Nat.sub_zero] at h0
    exact h0.le.trans hs.2.2
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [mem_antitoneSimplexFinset] at hs₁ hs₂
    funext j
    have h1 := sum_tail_diffs_eq s₁ hs₁.1 j
    have h2 := sum_tail_diffs_eq s₂ hs₂.1 j
    rw [hs₁.2.1, Nat.sub_zero] at h1
    rw [hs₂.2.1, Nat.sub_zero] at h2
    rw [← h1, ← h2]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact congrFun heq t
  · intro sStar hsStar
    rw [mem_boundedExponentFinset] at hsStar
    let s : Fin (T + 1) → ℕ := fun j ↦ ∑ t : Fin T with j.val ≤ t.val, sStar t
    refine ⟨s, ?_, ?_⟩
    · rw [mem_antitoneSimplexFinset]
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        refine Finset.sum_le_sum_of_subset ?_
        intro t ht
        rw [Finset.mem_filter] at ht ⊢
        exact ⟨ht.1, Nat.le_trans hij ht.2⟩
      · change ∑ t : Fin T with (Fin.last T).val ≤ t.val, sStar t = 0
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        rw [Finset.mem_filter] at ht
        exfalso
        exact absurd ht.2 (Nat.not_le_of_gt t.isLt)
      · change ∑ t : Fin T with (0 : Fin (T + 1)).val ≤ t.val, sStar t ≤ s₀
        rwa [Finset.sum_filter_of_ne fun t _ ↦ by simp]
    · funext t
      change (∑ u : Fin T with t.castSucc.val ≤ u.val, sStar u) -
          (∑ u : Fin T with t.succ.val ≤ u.val, sStar u) = sStar t
      have hsplit :
          Finset.univ.filter (fun u : Fin T ↦ t.castSucc.val ≤ u.val) =
            insert t (Finset.univ.filter fun u : Fin T ↦ t.succ.val ≤ u.val) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_castSucc, Fin.val_succ]
        omega
      have hnot : t ∉ Finset.univ.filter (fun u : Fin T ↦ t.succ.val ≤ u.val) := by
        simp
      rw [hsplit, Finset.sum_insert hnot]
      exact Nat.add_sub_cancel _ _

end

end

end Papers.arxiv_2310_14251
