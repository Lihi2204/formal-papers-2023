module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae san Kim, Hye Kyung Kim, Taekyun Kim,
   "New approach to $\lambda$-stirling numbers", arXiv:2308.09486,
   https://arxiv.org/abs/2308.09486. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09486.PartialFractions

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Partial Fractions, Inverse-Factorial Series, and Generating Functions for $r$-Stirling Numbers

Formalization of Equations (31)–(33), Theorem 8 (`eq34`), Corollary 9, and Remark 10 of Kim, Kim,
and Kim, *New approach to $\lambda$-Stirling numbers* (`arXiv:2308.09486v1`, Section 3): partial
fraction expansion of $((x + r)(x + r + \lambda)\cdots(x + r + k\lambda))^{-1}$, punctured
residue limits, inverse-factorial Laurent expansions for $\lambda$-analogues of $r$-Stirling
numbers of both kinds, and ordinary and exponential generating functions of
$\genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda}$.

## Main declarations

- `inv_lambdaAscFactorial_add_succ_eq_sum_partialFraction`,
  `tendsto_partialFraction_add_residue`: Equations (31)–(32), partial fraction decomposition and
  punctured residue limit at $x = -r - m\lambda$.
- `inv_lambdaAscFactorial_add_succ_hasSum`, `inv_lambdaAscFactorial_add_succ_hasSum_shift`,
  `inv_lambdaAscFactorial_add_succ_eq_tsum`: Equation (33) and Theorem 8 (`eq34`), expansion of
  $\langle x + r \rangle_{k+1, \lambda}^{-1}$ in powers of $x^{-1}$.
- `sum_range_lambdaRStirlingFirst_div_lambdaAscFactorial`,
  `inv_pow_succ_hasSum_lambdaRStirlingFirst`, `inv_pow_succ_hasSum_lambdaRStirlingFirst_shift`,
  `inv_pow_succ_eq_tsum_lambdaRStirlingFirst`,
  `inv_pow_succ_hasSum_lambdaRStirlingFirst_lambdaBinom`: Corollary 9, exact telescoping partial
  sums and convergent expansions of $x^{-(k+1)}$ in reciprocals of shifted rising factorials and
  $\lambda$-binomial coefficients.
- `ogf_lambdaRStirlingSecond_hasSum`, `egf_lambdaRStirlingSecond_hasSum`,
  `real_egf_lambdaRStirlingSecond_hasSum`: Remark 10, ordinary and exponential generating
  functions of $\genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.09486v1`, Section 3):

- `\label{eq31}`–`\label{eq32}`: `inv_lambdaAscFactorial_add_succ_eq_sum_partialFraction`,
  `tendsto_partialFraction_add_residue`.
- `\label{eq33}` and Theorem 8: `inv_lambdaAscFactorial_add_succ_hasSum`,
  `inv_lambdaAscFactorial_add_succ_hasSum_shift`, `inv_lambdaAscFactorial_add_succ_eq_tsum`.
- Corollary 9: `sum_range_lambdaRStirlingFirst_div_lambdaAscFactorial`,
  `inv_pow_succ_hasSum_lambdaRStirlingFirst`, `inv_pow_succ_hasSum_lambdaRStirlingFirst_shift`,
  `inv_pow_succ_eq_tsum_lambdaRStirlingFirst`,
  `inv_pow_succ_hasSum_lambdaRStirlingFirst_lambdaBinom`.
- Remark 10: `ogf_lambdaRStirlingSecond_hasSum`, `egf_lambdaRStirlingSecond_hasSum`,
  `real_egf_lambdaRStirlingSecond_hasSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09486

open Finset Filter Topology

/-! ### Equations (31)–(32): Shifted partial fractions and residue limits -/

section ShiftedPartialFractions

/-- **Equation (31)**: Shifted partial fraction decomposition
$\frac{1}{(x + r)(x + r + \lambda)\cdots(x + r + k\lambda)} =
\sum_{l=0}^{k} \frac{(-1)^l}{\lambda^k k!} \binom{k}{l} \frac{1}{x + r + l\lambda}$
for $\lambda \ne 0$ and $x + r + l\lambda \ne 0$ ($0 \le l \le k$). -/
theorem inv_lambdaAscFactorial_add_succ_eq_sum_partialFraction
    {K : Type*} [Field K] [CharZero K]
    {lam x : K} (hlam : lam ≠ 0) (r k : ℕ)
    (hx : ∀ l ∈ Finset.range (k + 1), x + (r : K) + (l : K) * lam ≠ 0) :
    1 / lambdaAscFactorial lam (x + (r : K)) (k + 1) =
      ∑ l ∈ Finset.range (k + 1),
        partialFractionCoeff lam k l * (1 / (x + (r : K) + (l : K) * lam)) :=
  inv_lambdaAscFactorial_succ_eq_sum_partialFraction hlam k hx

/-- **Equation (32)**: Punctured residue limit
$\lim_{x \to -r - m\lambda}
\frac{x + r + m\lambda}{(x + r)(x + r + \lambda)\cdots(x + r + k\lambda)} =
K_{m, \lambda}$ for $0 \le m \le k$ and $\lambda \ne 0$. -/
theorem tendsto_partialFraction_add_residue
    {𝕜 : Type*} [NormedField 𝕜] [CharZero 𝕜]
    {lam : 𝕜} (hlam : lam ≠ 0) (r : ℕ) {k m : ℕ} (hmk : m ≤ k) :
    Tendsto
      (fun x : 𝕜 ↦ (x + (r : 𝕜) + (m : 𝕜) * lam) / lambdaAscFactorial lam (x + (r : 𝕜)) (k + 1))
      (𝓝[≠] (-(r : 𝕜) - (m : 𝕜) * lam)) (𝓝 (partialFractionCoeff lam k m)) := by
  have hshift : Tendsto (fun x : 𝕜 ↦ x + (r : 𝕜))
      (𝓝[≠] (-(r : 𝕜) - (m : 𝕜) * lam)) (𝓝[≠] (-(m : 𝕜) * lam)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun x : 𝕜 ↦ x + (r : 𝕜)) (-(r : 𝕜) - (m : 𝕜) * lam) :=
        continuousAt_id.add continuousAt_const
      have heval : -(r : 𝕜) - (m : 𝕜) * lam + (r : 𝕜) = -(m : 𝕜) * lam := by ring
      exact (heval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ -(r : 𝕜) - (m : 𝕜) * lam)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h0
      exact hx (by linear_combination h0)
  exact (tendsto_partialFraction_residue hlam hmk).comp hshift

end ShiftedPartialFractions

/-! ### Equation (33) and Theorem 8: Inverse-factorial series for $r$-Stirling numbers -/

section TheoremEight

variable {𝕜 : Type*} [NormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
private lemma norm_natCast_le_self (m : ℕ) : ‖(m : 𝕜)‖ ≤ (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le (m : 𝕜) 1).trans (by rw [norm_one]; linarith)

omit [CharZero 𝕜] in
private lemma summable_add_pow_mul_norm_pow
    {q : 𝕜} (hq : ‖q‖ < 1) (k j : ℕ) :
    Summable (fun m : ℕ ↦ (((m + k : ℕ) : ℝ) ^ j) * ‖q‖ ^ m) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine (hasSum_single (0 : ℕ) fun m (hm : m ≠ 0) ↦ ?_).summable
    simp [zero_pow hm]
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ j * ‖q‖ ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one j (by simpa using hq)
    have hshift : Summable (fun m : ℕ ↦ ((m + k : ℕ) : ℝ) ^ j * ‖q‖ ^ (m + k)) :=
      (summable_nat_add_iff k).mpr hbase
    have hscaled := hshift.mul_left (‖q‖ ^ k)⁻¹
    refine hscaled.congr fun m ↦ ?_
    rw [pow_add]
    field_simp [pow_ne_zero k hq_pos.ne']

omit [CharZero 𝕜] in
private lemma hasSum_choose_mul_pow_of_norm_lt_one
    {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum (fun m : ℕ ↦ (((m + k).choose k : 𝕜) * q ^ m)) ((1 - q)⁻¹ ^ (k + 1)) := by
  have h1q : (1 : 𝕜) - q ≠ 0 := by
    intro h0
    have hq1 : q = 1 := by linear_combination -h0
    rw [hq1, norm_one] at hq
    exact lt_irrefl _ hq
  have hnorm_sum : ∀ j : ℕ, Summable (fun m : ℕ ↦ ‖(((m + j).choose j : 𝕜) * q ^ m)‖) := by
    intro j
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_add_pow_mul_norm_pow hq j j)
    rw [norm_mul, norm_pow]
    have hch : (((m + j).choose j : ℕ) : ℝ) ≤ ((m + j : ℕ) : ℝ) ^ j := by
      exact_mod_cast Nat.choose_le_pow (m + j) j
    exact mul_le_mul_of_nonneg_right ((norm_natCast_le_self _).trans hch) (by positivity)
  rw [hasSum_iff_tendsto_nat_of_summable_norm (hnorm_sum k)]
  induction k with
  | zero =>
    have hg := (hasSum_iff_tendsto_nat_of_summable_norm (hnorm_sum 0)).mp
      (by simpa using hasSum_geometric_of_norm_lt_one hq)
    simpa using hg
  | succ k ih =>
    have htele : ∀ N : ℕ,
        (1 - q) * (∑ m ∈ Finset.range N, (((m + (k + 1)).choose (k + 1) : 𝕜) * q ^ m)) =
          (∑ m ∈ Finset.range N, (((m + k).choose k : 𝕜) * q ^ m)) -
            (((N + k).choose (k + 1) : 𝕜) * q ^ N) := by
      intro N
      induction N with
      | zero =>
        simp
      | succ N ihN =>
        rw [Finset.sum_range_succ, mul_add, ihN, Finset.sum_range_succ]
        have hpas : (((N + k + 1).choose (k + 1) : 𝕜)) =
            (((N + k).choose k : 𝕜)) + (((N + k).choose (k + 1) : 𝕜)) := by
          rw [Nat.choose_succ_succ, Nat.cast_add]
        have hidx1 : N + (k + 1) = N + k + 1 := by omega
        have hidx2 : N + 1 + k = N + k + 1 := by omega
        rw [hidx1, hidx2, hpas, pow_succ]
        ring
    have hrem : Tendsto (fun N : ℕ ↦ (((N + k).choose (k + 1) : 𝕜) * q ^ N)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        (summable_add_pow_mul_norm_pow hq k (k + 1)).tendsto_atTop_zero
      rw [norm_mul, norm_pow]
      have hch : (((N + k).choose (k + 1) : ℕ) : ℝ) ≤ ((N + k : ℕ) : ℝ) ^ (k + 1) := by
        exact_mod_cast Nat.choose_le_pow (N + k) (k + 1)
      exact mul_le_mul_of_nonneg_right ((norm_natCast_le_self _).trans hch) (by positivity)
    have hrew : (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (((m + (k + 1)).choose (k + 1) : 𝕜) * q ^ m)) =
        fun N : ℕ ↦ (1 - q)⁻¹ *
          ((∑ m ∈ Finset.range N, (((m + k).choose k : 𝕜) * q ^ m)) -
            (((N + k).choose (k + 1) : 𝕜) * q ^ N)) := by
      ext N
      rw [← htele N, inv_mul_cancel_left₀ h1q]
    rw [hrew]
    have hlim : Tendsto (fun N : ℕ ↦ (1 - q)⁻¹ *
        ((∑ m ∈ Finset.range N, (((m + k).choose k : 𝕜) * q ^ m)) -
          (((N + k).choose (k + 1) : 𝕜) * q ^ N)))
        atTop (𝓝 ((1 - q)⁻¹ * ((1 - q)⁻¹ ^ (k + 1) - 0))) :=
      tendsto_const_nhds.mul (ih.sub hrem)
    simpa [sub_zero, pow_succ'] using hlim

/-- **Equation (33) and Theorem 8** (`eq34`): For $r, k \ge 0$ and
$\|x\| > r + k \|\lambda\|$,
$\frac{1}{(x + r)(x + r + \lambda)\cdots(x + r + k\lambda)} =
\sum_{n=k}^{\infty} (-1)^{n - k} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda}
\left(\frac{1}{x}\right)^{n + 1}$. -/
theorem inv_lambdaAscFactorial_add_succ_hasSum
    {lam x : 𝕜} (r k : ℕ) (hx : (r : ℝ) + (k : ℝ) * ‖lam‖ < ‖x‖) :
    HasSum
      (fun n : ℕ ↦ (-1 : 𝕜) ^ (n - k) * lambdaRStirlingSecond lam r n k * (1 / x) ^ (n + 1))
      (1 / lambdaAscFactorial lam (x + (r : 𝕜)) (k + 1)) := by
  have hx_pos : 0 < ‖x‖ :=
    lt_of_le_of_lt
      (add_nonneg (Nat.cast_nonneg r) (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg lam))) hx
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
  by_cases hlam : lam = 0
  · subst hlam
    have hrx : (r : ℝ) < ‖x‖ := by simpa using hx
    have hxr_ne : x + (r : 𝕜) ≠ 0 := by
      intro h0
      have heq : x = -(r : 𝕜) := eq_neg_of_add_eq_zero_left h0
      have hnorm : ‖(r : 𝕜)‖ < ‖x‖ := lt_of_le_of_lt (norm_natCast_le_self r) hrx
      rw [heq, norm_neg] at hnorm
      exact lt_irrefl _ hnorm
    have hq : ‖-((r : 𝕜) / x)‖ < 1 := by
      rw [norm_neg, norm_div, div_lt_one hx_pos]
      exact lt_of_le_of_lt (norm_natCast_le_self r) hrx
    have hbase := (hasSum_choose_mul_pow_of_norm_lt_one hq k).mul_left ((1 / x) ^ (k + 1))
    have hval : (1 / x) ^ (k + 1) * (1 - -((r : 𝕜) / x))⁻¹ ^ (k + 1) =
        1 / lambdaAscFactorial (0 : 𝕜) (x + (r : 𝕜)) (k + 1) := by
      rw [lambdaAscFactorial_zero_left, ← mul_pow, ← one_div_pow]
      congr 1
      have hden : (1 : 𝕜) - -((r : 𝕜) / x) = (x + (r : 𝕜)) / x := by
        field_simp [hx_ne]
        ring
      rw [hden, inv_div]
      field_simp [hx_ne, hxr_ne]
    rw [hval] at hbase
    refine (Function.Injective.hasSum_iff (g := fun m : ℕ ↦ m + k)
      (fun _ _ h ↦ Nat.add_right_cancel h) fun n hn ↦ ?_).mp ?_
    · have hnk : n < k := by
        by_contra hge
        push Not at hge
        exact hn ⟨n - k, Nat.sub_add_cancel hge⟩
      simp [lambdaRStirlingSecond_eq_zero_of_lt (0 : 𝕜) r hnk]
    · refine hbase.congr_fun fun m ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Nat.add_sub_cancel, lambdaRStirlingSecond_zero_left, Nat.add_sub_cancel,
        show m + k + 1 = (k + 1) + m by omega, pow_add, ← neg_div,
        neg_eq_neg_one_mul (r : 𝕜), div_pow (-1 * (r : 𝕜)), mul_pow, one_div_pow]
      ring
  · have hxl_ne : ∀ l ∈ Finset.range (k + 1), x + (r : 𝕜) + (l : 𝕜) * lam ≠ 0 := by
      intro l hl
      have hlk : (l : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
      have hnorm : ‖(r : 𝕜) + (l : 𝕜) * lam‖ < ‖x‖ := by
        calc ‖(r : 𝕜) + (l : 𝕜) * lam‖
          _ ≤ ‖(r : 𝕜)‖ + ‖(l : 𝕜) * lam‖ := norm_add_le _ _
          _ = ‖(r : 𝕜)‖ + ‖(l : 𝕜)‖ * ‖lam‖ := by rw [norm_mul]
          _ ≤ (r : ℝ) + (k : ℝ) * ‖lam‖ :=
              add_le_add (norm_natCast_le_self r)
                (mul_le_mul_of_nonneg_right ((norm_natCast_le_self l).trans hlk) (norm_nonneg lam))
          _ < ‖x‖ := hx
      intro h0
      have heq : x = -((r : 𝕜) + (l : 𝕜) * lam) := by linear_combination h0
      rw [heq, norm_neg] at hnorm
      exact lt_irrefl _ hnorm
    have hgeom : ∀ l ∈ Finset.range (k + 1),
        HasSum (fun n : ℕ ↦
          partialFractionCoeff lam k l *
            ((-1 : 𝕜) ^ n * ((r : 𝕜) + (l : 𝕜) * lam) ^ n * (1 / x) ^ (n + 1)))
          (partialFractionCoeff lam k l * (1 / (x + (r : 𝕜) + (l : 𝕜) * lam))) := by
      intro l hl
      have hlk : (l : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
      have hr : ‖-(((r : 𝕜) + (l : 𝕜) * lam) / x)‖ < 1 := by
        rw [norm_neg, norm_div, div_lt_one hx_pos]
        calc ‖(r : 𝕜) + (l : 𝕜) * lam‖
          _ ≤ ‖(r : 𝕜)‖ + ‖(l : 𝕜) * lam‖ := norm_add_le _ _
          _ = ‖(r : 𝕜)‖ + ‖(l : 𝕜)‖ * ‖lam‖ := by rw [norm_mul]
          _ ≤ (r : ℝ) + (k : ℝ) * ‖lam‖ :=
              add_le_add (norm_natCast_le_self r)
                (mul_le_mul_of_nonneg_right ((norm_natCast_le_self l).trans hlk) (norm_nonneg lam))
          _ < ‖x‖ := hx
      have hg := (hasSum_geometric_of_norm_lt_one hr).mul_left
        (partialFractionCoeff lam k l * (1 / x))
      have hval : partialFractionCoeff lam k l * (1 / x) *
            (1 - -(((r : 𝕜) + (l : 𝕜) * lam) / x))⁻¹ =
          partialFractionCoeff lam k l * (1 / (x + (r : 𝕜) + (l : 𝕜) * lam)) := by
        have hxl := hxl_ne l hl
        have hden : (1 : 𝕜) - -(((r : 𝕜) + (l : 𝕜) * lam) / x) =
            (x + (r : 𝕜) + (l : 𝕜) * lam) / x := by
          field_simp [hx_ne]
          ring
        rw [hden, inv_div]
        field_simp [hx_ne, hxl]
      rw [hval] at hg
      refine hg.congr_fun fun n ↦ ?_
      rw [← neg_div, neg_eq_neg_one_mul ((r : 𝕜) + (l : 𝕜) * lam),
        div_pow (-1 * ((r : 𝕜) + (l : 𝕜) * lam)), mul_pow, one_div_pow, pow_succ']
      ring
    have hsum := hasSum_sum hgeom
    rw [← inv_lambdaAscFactorial_add_succ_eq_sum_partialFraction hlam r k hxl_ne] at hsum
    refine hsum.congr_fun fun n ↦ ?_
    have hfac_ne : (k.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hpow_ne : lam ^ k ≠ 0 := pow_ne_zero k hlam
    have halt :
        (∑ l ∈ Finset.range (k + 1),
          (k.choose l : 𝕜) * (-1 : 𝕜) ^ (k - l) * ((r : 𝕜) + (l : 𝕜) * lam) ^ n) =
        lam ^ k * (k.factorial : 𝕜) * lambdaRStirlingSecond lam r n k := by
      rw [pow_mul_factorial_mul_lambdaRStirlingSecond_eq_alternating_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [add_comm (r : 𝕜)]
    rcases lt_or_ge n k with hnk | hkn
    · have hst0 : lambdaRStirlingSecond lam r n k = 0 :=
        lambdaRStirlingSecond_eq_zero_of_lt lam r hnk
      rw [hst0, mul_zero] at halt
      rw [hst0, mul_zero, zero_mul]
      have hrearr :
          (∑ l ∈ Finset.range (k + 1),
            partialFractionCoeff lam k l *
              ((-1 : 𝕜) ^ n * ((r : 𝕜) + (l : 𝕜) * lam) ^ n * (1 / x) ^ (n + 1))) =
          ((-1 : 𝕜) ^ (n + k) / (lam ^ k * (k.factorial : 𝕜)) * (1 / x) ^ (n + 1)) *
            (∑ l ∈ Finset.range (k + 1),
              (k.choose l : 𝕜) * (-1 : 𝕜) ^ (k - l) * ((r : 𝕜) + (l : 𝕜) * lam) ^ n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hev : (-1 : 𝕜) ^ (2 * (k - l)) = 1 := by rw [pow_mul]; norm_num
        have hsign : (-1 : 𝕜) ^ l * (-1 : 𝕜) ^ n = (-1 : 𝕜) ^ (n + k) * (-1 : 𝕜) ^ (k - l) := by
          calc (-1 : 𝕜) ^ l * (-1 : 𝕜) ^ n = (-1 : 𝕜) ^ (l + n) := (pow_add _ _ _).symm
            _ = (-1 : 𝕜) ^ (l + n) * (-1 : 𝕜) ^ (2 * (k - l)) := by rw [hev, mul_one]
            _ = (-1 : 𝕜) ^ ((l + n) + 2 * (k - l)) := (pow_add _ _ _).symm
            _ = (-1 : 𝕜) ^ (n + k + (k - l)) := by congr 1; omega
            _ = (-1 : 𝕜) ^ (n + k) * (-1 : 𝕜) ^ (k - l) := pow_add _ _ _
        simp only [partialFractionCoeff_def]
        calc 1 / lam ^ k * ((-1 : 𝕜) ^ l / (k.factorial : 𝕜)) * (k.choose l : 𝕜) *
              ((-1 : 𝕜) ^ n * ((r : 𝕜) + (l : 𝕜) * lam) ^ n * (1 / x) ^ (n + 1))
          _ = (((-1 : 𝕜) ^ l * (-1 : 𝕜) ^ n) / (lam ^ k * (k.factorial : 𝕜)) *
                (1 / x) ^ (n + 1)) * ((k.choose l : 𝕜) * ((r : 𝕜) + (l : 𝕜) * lam) ^ n) := by
              ring
          _ = ((-1 : 𝕜) ^ (n + k) / (lam ^ k * (k.factorial : 𝕜)) * (1 / x) ^ (n + 1)) *
                ((k.choose l : 𝕜) * (-1 : 𝕜) ^ (k - l) * ((r : 𝕜) + (l : 𝕜) * lam) ^ n) := by
              rw [hsign]; ring
      rw [hrearr, halt, mul_zero]
    · have hrearr :
          (∑ l ∈ Finset.range (k + 1),
            partialFractionCoeff lam k l *
              ((-1 : 𝕜) ^ n * ((r : 𝕜) + (l : 𝕜) * lam) ^ n * (1 / x) ^ (n + 1))) =
          ((-1 : 𝕜) ^ (n - k) / (lam ^ k * (k.factorial : 𝕜)) * (1 / x) ^ (n + 1)) *
            (∑ l ∈ Finset.range (k + 1),
              (k.choose l : 𝕜) * (-1 : 𝕜) ^ (k - l) * ((r : 𝕜) + (l : 𝕜) * lam) ^ n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hev : (-1 : 𝕜) ^ (2 * l) = 1 := by rw [pow_mul]; norm_num
        have hsign : (-1 : 𝕜) ^ l * (-1 : 𝕜) ^ n = (-1 : 𝕜) ^ (n - k) * (-1 : 𝕜) ^ (k - l) := by
          calc (-1 : 𝕜) ^ l * (-1 : 𝕜) ^ n = (-1 : 𝕜) ^ (l + n) := (pow_add _ _ _).symm
            _ = (-1 : 𝕜) ^ ((n - l) + 2 * l) := by congr 1; omega
            _ = (-1 : 𝕜) ^ (n - l) := by rw [pow_add, hev, mul_one]
            _ = (-1 : 𝕜) ^ ((n - k) + (k - l)) := by congr 1; omega
            _ = (-1 : 𝕜) ^ (n - k) * (-1 : 𝕜) ^ (k - l) := pow_add _ _ _
        simp only [partialFractionCoeff_def]
        calc 1 / lam ^ k * ((-1 : 𝕜) ^ l / (k.factorial : 𝕜)) * (k.choose l : 𝕜) *
              ((-1 : 𝕜) ^ n * ((r : 𝕜) + (l : 𝕜) * lam) ^ n * (1 / x) ^ (n + 1))
          _ = (((-1 : 𝕜) ^ l * (-1 : 𝕜) ^ n) / (lam ^ k * (k.factorial : 𝕜)) *
                (1 / x) ^ (n + 1)) * ((k.choose l : 𝕜) * ((r : 𝕜) + (l : 𝕜) * lam) ^ n) := by
              ring
          _ = ((-1 : 𝕜) ^ (n - k) / (lam ^ k * (k.factorial : 𝕜)) * (1 / x) ^ (n + 1)) *
                ((k.choose l : 𝕜) * (-1 : 𝕜) ^ (k - l) * ((r : 𝕜) + (l : 𝕜) * lam) ^ n) := by
              rw [hsign]; ring
      rw [hrearr, halt]
      field_simp [hfac_ne, hpow_ne]

/-- **Theorem 8** (`eq34`, shifted form $\sum_{m=0}^\infty$ starting at $n = k$). -/
theorem inv_lambdaAscFactorial_add_succ_hasSum_shift
    {lam x : 𝕜} (r k : ℕ) (hx : (r : ℝ) + (k : ℝ) * ‖lam‖ < ‖x‖) :
    HasSum
      (fun m : ℕ ↦
        (-1 : 𝕜) ^ m * lambdaRStirlingSecond lam r (m + k) k * (1 / x) ^ (m + k + 1))
      (1 / lambdaAscFactorial lam (x + (r : 𝕜)) (k + 1)) := by
  have h := (Function.Injective.hasSum_iff (g := fun m : ℕ ↦ m + k)
    (fun _ _ h ↦ Nat.add_right_cancel h) fun n hn ↦ ?_).mpr
    (inv_lambdaAscFactorial_add_succ_hasSum r k hx)
  · refine h.congr_fun fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Nat.add_sub_cancel]
  · have hnk : n < k := by
      by_contra hge
      push Not at hge
      exact hn ⟨n - k, Nat.sub_add_cancel hge⟩
    simp [lambdaRStirlingSecond_eq_zero_of_lt lam r hnk]

/-- **Theorem 8** (`eq34`, `tsum` form). -/
theorem inv_lambdaAscFactorial_add_succ_eq_tsum
    {lam x : 𝕜} (r k : ℕ) (hx : (r : ℝ) + (k : ℝ) * ‖lam‖ < ‖x‖) :
    1 / lambdaAscFactorial lam (x + (r : 𝕜)) (k + 1) =
      ∑' n : ℕ, (-1 : 𝕜) ^ (n - k) * lambdaRStirlingSecond lam r n k * (1 / x) ^ (n + 1) :=
  (inv_lambdaAscFactorial_add_succ_hasSum r k hx).tsum_eq.symm

end TheoremEight

/-! ### Corollary 9: Inverse rising-factorial series for first-kind $r$-Stirling numbers -/

section CorollaryNine

/-- Exact algebraic telescoping partial-sum identity for Corollary 9 over any field $K$:
for $N \ge k$, $x \ne 0$, and $x + r + j\lambda \ne 0$ ($0 \le j \le N$),
$\sum_{n=k}^{N} \genfrac{[}{]}{0pt}{}{n + r}{k + r}_{r, \lambda}
\frac{1}{\langle x + r \rangle_{n+1, \lambda}} =
\frac{1}{x^{k+1}} -
\frac{1}{x^{k+1} \langle x + r \rangle_{N+1, \lambda}}
\sum_{j=0}^{k} \genfrac{[}{]}{0pt}{}{N + 1 + r}{j + r}_{r, \lambda} x^j$. -/
theorem sum_range_lambdaRStirlingFirst_div_lambdaAscFactorial
    {K : Type*} [Field K] (lam x : K) (hx0 : x ≠ 0) (r : ℕ) {k N : ℕ} (hkN : k ≤ N)
    (hx : ∀ j ∈ Finset.range (N + 1), x + (r : K) + (j : K) * lam ≠ 0) :
    (∑ n ∈ Finset.Icc k N,
      lambdaRStirlingFirst lam r n k / lambdaAscFactorial lam (x + (r : K)) (n + 1)) =
    (1 / x) ^ (k + 1) -
      (∑ j ∈ Finset.range (k + 1), lambdaRStirlingFirst lam r (N + 1) j * x ^ j) /
        (x ^ (k + 1) * lambdaAscFactorial lam (x + (r : K)) (N + 1)) := by
  induction N, hkN using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, lambdaRStirlingFirst_self]
    have hasc : lambdaAscFactorial lam (x + (r : K)) (k + 1) =
        (∑ j ∈ Finset.range (k + 1), lambdaRStirlingFirst lam r (k + 1) j * x ^ j) +
          x ^ (k + 1) := by
      rw [lambdaAscFactorial_add_eq_sum_lambdaRStirlingFirst, Finset.sum_range_succ,
        lambdaRStirlingFirst_self, one_mul]
    have hasc_ne : lambdaAscFactorial lam (x + (r : K)) (k + 1) ≠ 0 := by
      rw [lambdaAscFactorial_def]
      exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ hx j hj
    rw [hasc, one_div_pow]
    have hasc_ne' :
        (∑ j ∈ Finset.range (k + 1), lambdaRStirlingFirst lam r (k + 1) j * x ^ j) +
          x ^ (k + 1) ≠ 0 := hasc ▸ hasc_ne
    field_simp [hx0, hasc_ne']
    ring
  | succ N hkN ih =>
    have hx_prev : ∀ j ∈ Finset.range (N + 1), x + (r : K) + (j : K) * lam ≠ 0 := fun j hj ↦
      hx j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have hxN1 : x + (r : K) + ((N + 1 : ℕ) : K) * lam ≠ 0 :=
      hx (N + 1) (Finset.mem_range.mpr (Nat.lt_succ_self (N + 1)))
    have hascN1_ne : lambdaAscFactorial lam (x + (r : K)) (N + 1) ≠ 0 := by
      rw [lambdaAscFactorial_def]
      exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ hx_prev j hj
    have hIcc : Finset.Icc k (N + 1) = insert (N + 1) (Finset.Icc k N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih hx_prev,
      lambdaAscFactorial_succ lam (x + (r : K)) (N + 1)]
    have hrec_sum :
        (∑ j ∈ Finset.range (k + 1), lambdaRStirlingFirst lam r (N + 2) j * x ^ j) =
        (x + (r : K) + ((N + 1 : ℕ) : K) * lam) *
            (∑ j ∈ Finset.range (k + 1), lambdaRStirlingFirst lam r (N + 1) j * x ^ j) -
          lambdaRStirlingFirst lam r (N + 1) k * x ^ (k + 1) := by
      rw [Finset.sum_range_succ' (fun j ↦ lambdaRStirlingFirst lam r (N + 2) j * x ^ j) k,
        Finset.mul_sum]
      have hstep : ∀ j ∈ Finset.range (k + 1),
          (x + (r : K) + ((N + 1 : ℕ) : K) * lam) *
              (lambdaRStirlingFirst lam r (N + 1) j * x ^ j) =
            lambdaRStirlingFirst lam r (N + 1) j * x ^ (j + 1) +
              ((r : K) + ((N + 1 : ℕ) : K) * lam) *
                lambdaRStirlingFirst lam r (N + 1) j * x ^ j := fun j _ ↦ by
        rw [pow_succ]; ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
        Finset.sum_range_succ' (fun j ↦ ((r : K) + ((N + 1 : ℕ) : K) * lam) *
          lambdaRStirlingFirst lam r (N + 1) j * x ^ j) k,
        Finset.sum_range_succ (fun j ↦ lambdaRStirlingFirst lam r (N + 1) j * x ^ (j + 1)) k]
      have h0 : lambdaRStirlingFirst lam r (N + 2) 0 * x ^ 0 =
          ((r : K) + ((N + 1 : ℕ) : K) * lam) * lambdaRStirlingFirst lam r (N + 1) 0 * x ^ 0 := by
        simp only [lambdaRStirlingFirst_zero_right, pow_zero, mul_one, lambdaAscFactorial_succ]
        ring
      have hinner :
          (∑ j ∈ Finset.range k,
            (lambdaRStirlingFirst lam r (N + 1) j * x ^ (j + 1) +
              ((r : K) + ((N + 1 : ℕ) : K) * lam) *
                lambdaRStirlingFirst lam r (N + 1) (j + 1) * x ^ (j + 1))) =
          ∑ j ∈ Finset.range k, lambdaRStirlingFirst lam r (N + 2) (j + 1) * x ^ (j + 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hrec := lambdaRStirlingFirst_succ_succ lam r (N + 1) j
        rw [hrec]
        ring
      rw [h0, ← hinner, Finset.sum_add_distrib]
      ring
    rw [hrec_sum]
    field_simp [hx0, hascN1_ne, hxN1]
    ring

/-- For $\lambda \ge 0$, every $\lambda$-$r$-Stirling number of the first kind is nonnegative. -/
theorem lambdaRStirlingFirst_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (r n j : ℕ) :
    0 ≤ lambdaRStirlingFirst lam r n j := by
  induction n generalizing j with
  | zero =>
    rw [lambdaRStirlingFirst_zero_nth]
    split_ifs <;> norm_num
  | succ n ih =>
    cases j with
    | zero =>
      rw [lambdaRStirlingFirst_zero_right, lambdaAscFactorial_def]
      exact Finset.prod_nonneg fun i _ ↦ by positivity
    | succ j =>
      rw [lambdaRStirlingFirst_succ_succ]
      exact add_nonneg (ih j) (mul_nonneg (by positivity) (ih (j + 1)))

private lemma tendsto_sum_lambdaRStirlingFirst_div_lambdaAscFactorial_zero
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) (r k : ℕ) :
    Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range (k + 1), lambdaRStirlingFirst lam r (N + 1) j * x ^ j) /
        lambdaAscFactorial lam (x + (r : ℝ)) (N + 1))
      atTop (𝓝 0) := by
  let H : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.range (N + 1), (1 : ℝ) / ((i + 1 : ℕ) : ℝ)
  have hH_tendsto : Tendsto H atTop atTop := by
    have h0 : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, (1 : ℝ) / ((i + 1 : ℕ) : ℝ))
        atTop atTop := by
      simpa [Nat.cast_add, Nat.cast_one] using Real.tendsto_sum_range_one_div_nat_succ_atTop
    exact (tendsto_add_atTop_iff_nat 1).mpr h0
  let c : ℝ := (x / 2) / (x + (r : ℝ) + lam)
  have hc : 0 < c := by positivity
  have hbound : ∀ N : ℕ, k ≤ N →
      0 ≤ (∑ j ∈ Finset.range (k + 1), lambdaRStirlingFirst lam r (N + 1) j * x ^ j) /
            lambdaAscFactorial lam (x + (r : ℝ)) (N + 1) ∧
      (∑ j ∈ Finset.range (k + 1), lambdaRStirlingFirst lam r (N + 1) j * x ^ j) /
            lambdaAscFactorial lam (x + (r : ℝ)) (N + 1) ≤
        (2 : ℝ) ^ k * Real.exp (-c * H N) := by
    intro N hkN
    have hasc_pos : 0 < lambdaAscFactorial lam (x + (r : ℝ)) (N + 1) := by
      rw [lambdaAscFactorial_def]
      exact Finset.prod_pos fun i _ ↦ by positivity
    have hst_nn : ∀ j : ℕ, 0 ≤ lambdaRStirlingFirst lam r (N + 1) j := fun j ↦
      lambdaRStirlingFirst_nonneg hlam.le r (N + 1) j
    refine ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hst_nn j) (by positivity))
      hasc_pos.le, ?_⟩
    have hnum_le :
        (∑ j ∈ Finset.range (k + 1), lambdaRStirlingFirst lam r (N + 1) j * x ^ j) ≤
          (2 : ℝ) ^ k * lambdaAscFactorial lam (x / 2 + (r : ℝ)) (N + 1) := by
      rw [lambdaAscFactorial_add_eq_sum_lambdaRStirlingFirst, Finset.mul_sum]
      calc ∑ j ∈ Finset.range (k + 1), lambdaRStirlingFirst lam r (N + 1) j * x ^ j
        _ ≤ ∑ j ∈ Finset.range (k + 1),
              (2 : ℝ) ^ k * (lambdaRStirlingFirst lam r (N + 1) j * (x / 2) ^ j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hxpow : x ^ j = (2 : ℝ) ^ j * (x / 2) ^ j := by
              rw [← mul_pow]; congr 1; ring
            have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjk
            rw [hxpow]
            calc lambdaRStirlingFirst lam r (N + 1) j * ((2 : ℝ) ^ j * (x / 2) ^ j)
              _ = (2 : ℝ) ^ j * (lambdaRStirlingFirst lam r (N + 1) j * (x / 2) ^ j) := by ring
              _ ≤ (2 : ℝ) ^ k * (lambdaRStirlingFirst lam r (N + 1) j * (x / 2) ^ j) :=
                  mul_le_mul_of_nonneg_right h2le (mul_nonneg (hst_nn j) (by positivity))
        _ ≤ ∑ j ∈ Finset.range (N + 2),
              (2 : ℝ) ^ k * (lambdaRStirlingFirst lam r (N + 1) j * (x / 2) ^ j) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega : k + 1 ≤ N + 2))
              fun j _ _ ↦ mul_nonneg (by positivity) (mul_nonneg (hst_nn j) (by positivity))
    have hratio_le :
        lambdaAscFactorial lam (x / 2 + (r : ℝ)) (N + 1) /
            lambdaAscFactorial lam (x + (r : ℝ)) (N + 1) ≤
          Real.exp (-c * H N) := by
      rw [lambdaAscFactorial_def, lambdaAscFactorial_def, ← Finset.prod_div_distrib]
      have hprod_le : ∀ n : ℕ,
          ∏ i ∈ Finset.range n, (x / 2 + (r : ℝ) + (i : ℝ) * lam) / (x + (r : ℝ) + (i : ℝ) * lam) ≤
            ∏ i ∈ Finset.range n, Real.exp (-(c / ((i + 1 : ℕ) : ℝ))) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          have hfac :
              (x / 2 + (r : ℝ) + (n : ℝ) * lam) / (x + (r : ℝ) + (n : ℝ) * lam) ≤
                Real.exp (-(c / ((n + 1 : ℕ) : ℝ))) := by
            have hden : 0 < x + (r : ℝ) + (n : ℝ) * lam := by positivity
            have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have hden_le :
                x + (r : ℝ) + (n : ℝ) * lam ≤ (x + (r : ℝ) + lam) * ((n + 1 : ℕ) : ℝ) := by
              push_cast; nlinarith
            have hfrac_ge :
                c / ((n + 1 : ℕ) : ℝ) ≤ (x / 2) / (x + (r : ℝ) + (n : ℝ) * lam) := by
              dsimp only [c]
              rw [div_div, div_le_div_iff₀ (by positivity) hden]
              nlinarith
            have heq : (x / 2 + (r : ℝ) + (n : ℝ) * lam) / (x + (r : ℝ) + (n : ℝ) * lam) =
                1 - (x / 2) / (x + (r : ℝ) + (n : ℝ) * lam) := by
              field_simp [hden.ne']; ring
            rw [heq]
            have hexp := Real.add_one_le_exp (-(c / ((n + 1 : ℕ) : ℝ)))
            linarith
          exact mul_le_mul ih hfac (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
      calc ∏ i ∈ Finset.range (N + 1),
              (x / 2 + (r : ℝ) + (i : ℝ) * lam) / (x + (r : ℝ) + (i : ℝ) * lam)
        _ ≤ ∏ i ∈ Finset.range (N + 1), Real.exp (-(c / ((i + 1 : ℕ) : ℝ))) := hprod_le (N + 1)
        _ = Real.exp (∑ i ∈ Finset.range (N + 1), -(c / ((i + 1 : ℕ) : ℝ))) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp (-c * H N) := by
            congr 1
            dsimp only [H]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc (∑ j ∈ Finset.range (k + 1), lambdaRStirlingFirst lam r (N + 1) j * x ^ j) /
            lambdaAscFactorial lam (x + (r : ℝ)) (N + 1)
      _ ≤ ((2 : ℝ) ^ k * lambdaAscFactorial lam (x / 2 + (r : ℝ)) (N + 1)) /
            lambdaAscFactorial lam (x + (r : ℝ)) (N + 1) :=
          div_le_div_of_nonneg_right hnum_le hasc_pos.le
      _ = (2 : ℝ) ^ k *
            (lambdaAscFactorial lam (x / 2 + (r : ℝ)) (N + 1) /
              lambdaAscFactorial lam (x + (r : ℝ)) (N + 1)) := by ring
      _ ≤ (2 : ℝ) ^ k * Real.exp (-c * H N) :=
          mul_le_mul_of_nonneg_left hratio_le (by positivity)
  have hlim_aux : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ k * Real.exp (-c * H N)) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ ↦ Real.exp (-c * H N)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun N : ℕ ↦ -c * H N) atTop atBot := by
        simp_rw [neg_mul]
        exact Filter.tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc hH_tendsto)
      exact Real.tendsto_exp_atBot.comp hneg
    simpa using tendsto_const_nhds.mul ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_aux
    (eventually_atTop.mpr ⟨k, fun N hN ↦ (hbound N hN).1⟩)
    (eventually_atTop.mpr ⟨k, fun N hN ↦ (hbound N hN).2⟩)

/-- **Corollary 9** (first equality): For $r, k \ge 0$ and $\lambda, x > 0$,
$\left(\frac{1}{x}\right)^{k + 1} =
\sum_{n=k}^{\infty} \genfrac{[}{]}{0pt}{}{n + r}{k + r}_{r, \lambda}
\frac{1}{(x + r)(x + r + \lambda)\cdots(x + r + n\lambda)}$. -/
theorem inv_pow_succ_hasSum_lambdaRStirlingFirst
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) (r k : ℕ) :
    HasSum
      (fun n : ℕ ↦ lambdaRStirlingFirst lam r n k / lambdaAscFactorial lam (x + (r : ℝ)) (n + 1))
      ((1 / x) ^ (k + 1)) := by
  have hnonneg : ∀ n : ℕ,
      0 ≤ lambdaRStirlingFirst lam r n k / lambdaAscFactorial lam (x + (r : ℝ)) (n + 1) := by
    intro n
    have hnum : 0 ≤ lambdaRStirlingFirst lam r n k := lambdaRStirlingFirst_nonneg hlam.le r n k
    have hden : 0 < lambdaAscFactorial lam (x + (r : ℝ)) (n + 1) := by
      rw [lambdaAscFactorial_def]
      exact Finset.prod_pos fun j _ ↦ by positivity
    exact div_nonneg hnum hden.le
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hrem_tendsto :
      Tendsto (fun N : ℕ ↦
        (∑ j ∈ Finset.range (k + 1), lambdaRStirlingFirst lam r (N + 1) j * x ^ j) /
          (x ^ (k + 1) * lambdaAscFactorial lam (x + (r : ℝ)) (N + 1)))
        atTop (𝓝 0) := by
    have hrew :
        (fun N : ℕ ↦
          (∑ j ∈ Finset.range (k + 1), lambdaRStirlingFirst lam r (N + 1) j * x ^ j) /
            (x ^ (k + 1) * lambdaAscFactorial lam (x + (r : ℝ)) (N + 1))) =
        fun N : ℕ ↦ (1 / x ^ (k + 1)) *
          ((∑ j ∈ Finset.range (k + 1), lambdaRStirlingFirst lam r (N + 1) j * x ^ j) /
            lambdaAscFactorial lam (x + (r : ℝ)) (N + 1)) := by
      ext N; ring
    rw [hrew]
    simpa using tendsto_const_nhds.mul
      (tendsto_sum_lambdaRStirlingFirst_div_lambdaAscFactorial_zero hlam hx r k)
  have htendsto :
      Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1),
        lambdaRStirlingFirst lam r i k / lambdaAscFactorial lam (x + (r : ℝ)) (i + 1))
        atTop (𝓝 ((1 / x) ^ (k + 1))) := by
    have hcongr :
        (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1),
          lambdaRStirlingFirst lam r i k / lambdaAscFactorial lam (x + (r : ℝ)) (i + 1)) =ᶠ[atTop]
        fun N : ℕ ↦ (1 / x) ^ (k + 1) -
          (∑ j ∈ Finset.range (k + 1), lambdaRStirlingFirst lam r (N + 1) j * x ^ j) /
            (x ^ (k + 1) * lambdaAscFactorial lam (x + (r : ℝ)) (N + 1)) := by
      refine eventually_atTop.mpr ⟨k, fun N hkN ↦ ?_⟩
      dsimp only
      have hx_ne : ∀ j ∈ Finset.range (N + 1), x + (r : ℝ) + (j : ℝ) * lam ≠ 0 :=
        fun j _ ↦ by positivity
      rw [← sum_range_lambdaRStirlingFirst_div_lambdaAscFactorial lam x hx.ne' r hkN hx_ne]
      symm
      refine Finset.sum_subset
        (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2))
        (fun i hi hnot ↦ ?_)
      have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hik : i < k := by
        rw [Finset.mem_Icc, not_and_or] at hnot
        rcases hnot with h1 | h2
        · exact Nat.lt_of_not_ge h1
        · exact absurd hiN h2
      simp [lambdaRStirlingFirst_eq_zero_of_lt lam r hik]
    rw [tendsto_congr' hcongr]
    simpa using tendsto_const_nhds.sub hrem_tendsto
  exact (tendsto_add_atTop_iff_nat 1).mp htendsto

/-- **Corollary 9** (shifted form $\sum_{m=0}^\infty$ starting at $n = k$). -/
theorem inv_pow_succ_hasSum_lambdaRStirlingFirst_shift
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) (r k : ℕ) :
    HasSum
      (fun m : ℕ ↦
        lambdaRStirlingFirst lam r (m + k) k / lambdaAscFactorial lam (x + (r : ℝ)) (m + k + 1))
      ((1 / x) ^ (k + 1)) := by
  refine (Function.Injective.hasSum_iff (g := fun m : ℕ ↦ m + k)
    (fun _ _ h ↦ Nat.add_right_cancel h) fun n hn ↦ ?_).mpr
    (inv_pow_succ_hasSum_lambdaRStirlingFirst hlam hx r k)
  have hnk : n < k := by
    by_contra hge
    push Not at hge
    exact hn ⟨n - k, Nat.sub_add_cancel hge⟩
  simp [lambdaRStirlingFirst_eq_zero_of_lt lam r hnk]

/-- **Corollary 9** (`tsum` form). -/
theorem inv_pow_succ_eq_tsum_lambdaRStirlingFirst
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) (r k : ℕ) :
    (1 / x) ^ (k + 1) =
      ∑' n : ℕ, lambdaRStirlingFirst lam r n k / lambdaAscFactorial lam (x + (r : ℝ)) (n + 1) :=
  (inv_pow_succ_hasSum_lambdaRStirlingFirst hlam hx r k).tsum_eq.symm

/-- **Corollary 9** (second equality, $\lambda$-binomial form): For $r, k \ge 0$ and
$\lambda, x > 0$,
$\left(\frac{1}{x}\right)^{k + 1} =
\sum_{n=k}^{\infty} \genfrac{[}{]}{0pt}{}{n + r}{k + r}_{r, \lambda}
\frac{1}{n!\, \binom{x + r + (n - 1)\lambda}{n}_\lambda (x + r + n\lambda)}$. -/
theorem inv_pow_succ_hasSum_lambdaRStirlingFirst_lambdaBinom
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) (r k : ℕ) :
    HasSum
      (fun n : ℕ ↦
        lambdaRStirlingFirst lam r n k /
          ((n.factorial : ℝ) * lambdaBinom lam (x + (r : ℝ) + ((n : ℝ) - 1) * lam) n *
            (x + (r : ℝ) + (n : ℝ) * lam)))
      ((1 / x) ^ (k + 1)) := by
  refine (inv_pow_succ_hasSum_lambdaRStirlingFirst hlam hx r k).congr_fun fun n ↦ ?_
  have hasc : lambdaAscFactorial lam (x + (r : ℝ)) (n + 1) =
      (n.factorial : ℝ) * lambdaBinom lam (x + (r : ℝ) + ((n : ℝ) - 1) * lam) n *
        (x + (r : ℝ) + (n : ℝ) * lam) := by
    rw [lambdaAscFactorial_succ, factorial_mul_lambdaBinom]
    congr 1
    cases n with
    | zero =>
      simp
    | succ n =>
      rw [lambdaAscFactorial_def, degenerateDescFactorial_def,
        ← Finset.prod_range_reflect (fun j ↦ x + (r : ℝ) + (j : ℝ) * lam) (n + 1)]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
      have hsub : ((n + 1 - 1 - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
        rw [show n + 1 - 1 - j = n - j by omega, Nat.cast_sub hjn]
      rw [hcast, hsub]
      ring
  rw [hasc]

end CorollaryNine

/-! ### Remark 10: Ordinary and exponential generating functions for $r$-Stirling numbers -/

section RemarkTen

/-- **Remark 10** (ordinary generating function): For $r, k \ge 0$ and
$(r + k \|\lambda\|) \|x\| < 1$,
$\frac{x^k}{(1 - rx)(1 - (r + \lambda)x)\cdots(1 - (r + k\lambda)x)} =
\sum_{n=k}^{\infty} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda} x^n$. -/
theorem ogf_lambdaRStirlingSecond_hasSum
    {𝕜 : Type*} [NormedField 𝕜] [CharZero 𝕜]
    {lam x : 𝕜} (r k : ℕ) (hx : ((r : ℝ) + (k : ℝ) * ‖lam‖) * ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ lambdaRStirlingSecond lam r n k * x ^ n)
      (x ^ k / ∏ j ∈ Finset.range (k + 1), (1 - ((r : 𝕜) + (j : 𝕜) * lam) * x)) := by
  by_cases hx0 : x = 0
  · subst hx0
    cases k with
    | zero =>
      refine (hasSum_single (0 : ℕ) fun n (hn : n ≠ 0) ↦ by simp [hn]).trans_eq ?_
      simp
    | succ k =>
      have hzero :
          (fun n : ℕ ↦ lambdaRStirlingSecond lam r n (k + 1) * (0 : 𝕜) ^ n) = fun _ ↦ 0 := by
        ext n
        cases n with
        | zero => simp [lambdaRStirlingSecond_eq_zero_of_lt lam r (Nat.zero_lt_succ k)]
        | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
      rw [hzero, zero_pow (Nat.succ_ne_zero k), zero_div]
      exact hasSum_zero
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hinv_gt : (r : ℝ) + (k : ℝ) * ‖lam‖ < ‖-x⁻¹‖ := by
      rw [norm_neg, norm_inv, ← one_div, lt_div_iff₀ hx_pos]
      exact hx
    have hthm8 := (inv_lambdaAscFactorial_add_succ_hasSum (lam := lam) (x := -x⁻¹) r k hinv_gt)
      |>.mul_left ((-1 : 𝕜) ^ (k + 1) * x⁻¹)
    have hprod_eq :
        (-1 : 𝕜) ^ (k + 1) * x⁻¹ * (1 / lambdaAscFactorial lam (-x⁻¹ + (r : 𝕜)) (k + 1)) =
          x ^ k / ∏ j ∈ Finset.range (k + 1), (1 - ((r : 𝕜) + (j : 𝕜) * lam) * x) := by
      have hfac :
          lambdaAscFactorial lam (-x⁻¹ + (r : 𝕜)) (k + 1) =
            (-1 : 𝕜) ^ (k + 1) * (x⁻¹) ^ (k + 1) *
              ∏ j ∈ Finset.range (k + 1), (1 - ((r : 𝕜) + (j : 𝕜) * lam) * x) := by
        rw [lambdaAscFactorial_def]
        have hterm :
            ∏ j ∈ Finset.range (k + 1), (-x⁻¹ + (r : 𝕜) + (j : 𝕜) * lam) =
              ∏ j ∈ Finset.range (k + 1), ((-x⁻¹) * (1 - ((r : 𝕜) + (j : 𝕜) * lam) * x)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          field_simp [hx0]
          ring
        rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          neg_eq_neg_one_mul x⁻¹, mul_pow]
      have hsign_ne : (-1 : 𝕜) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (by norm_num)
      have hxinv_ne : (x⁻¹) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (inv_ne_zero hx0)
      have hpowx : (x⁻¹) ^ (k + 1) * x ^ (k + 1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
      rw [hfac, one_div, mul_inv, mul_inv]
      calc (-1 : 𝕜) ^ (k + 1) * x⁻¹ *
            ((((-1 : 𝕜) ^ (k + 1))⁻¹ * ((x⁻¹) ^ (k + 1))⁻¹) *
              (∏ j ∈ Finset.range (k + 1), (1 - ((r : 𝕜) + (j : 𝕜) * lam) * x))⁻¹)
        _ = ((-1 : 𝕜) ^ (k + 1) * ((-1 : 𝕜) ^ (k + 1))⁻¹) *
              (x⁻¹ * ((x⁻¹) ^ (k + 1))⁻¹) *
              (∏ j ∈ Finset.range (k + 1), (1 - ((r : 𝕜) + (j : 𝕜) * lam) * x))⁻¹ := by ring
        _ = (x⁻¹ * (((x⁻¹) ^ (k + 1))⁻¹ * ((x⁻¹) ^ (k + 1) * x ^ (k + 1)))) *
              (∏ j ∈ Finset.range (k + 1), (1 - ((r : 𝕜) + (j : 𝕜) * lam) * x))⁻¹ := by
            rw [mul_inv_cancel₀ hsign_ne, one_mul, hpowx, mul_one]
        _ = (x⁻¹ * ((((x⁻¹) ^ (k + 1))⁻¹ * (x⁻¹) ^ (k + 1)) * (x * x ^ k))) *
              (∏ j ∈ Finset.range (k + 1), (1 - ((r : 𝕜) + (j : 𝕜) * lam) * x))⁻¹ := by
            rw [pow_succ']; ring
        _ = ((x⁻¹ * x) * x ^ k) *
              (∏ j ∈ Finset.range (k + 1), (1 - ((r : 𝕜) + (j : 𝕜) * lam) * x))⁻¹ := by
            rw [inv_mul_cancel₀ hxinv_ne, one_mul]; ring
        _ = x ^ k / ∏ j ∈ Finset.range (k + 1), (1 - ((r : 𝕜) + (j : 𝕜) * lam) * x) := by
            rw [inv_mul_cancel₀ hx0, one_mul, div_eq_mul_inv]
    rw [hprod_eq] at hthm8
    refine hthm8.congr_fun fun n ↦ ?_
    rcases lt_or_ge n k with hnk | hkn
    · simp [lambdaRStirlingSecond_eq_zero_of_lt lam r hnk]
    · have hone_div : (1 : 𝕜) / (-x⁻¹) = -x := by
        rw [one_div, inv_neg, inv_inv]
      rw [hone_div, neg_eq_neg_one_mul x, mul_pow, pow_succ' x n]
      have hsign : (-1 : 𝕜) ^ (k + 1) * (-1 : 𝕜) ^ (n - k) * (-1 : 𝕜) ^ (n + 1) = 1 := by
        calc (-1 : 𝕜) ^ (k + 1) * (-1 : 𝕜) ^ (n - k) * (-1 : 𝕜) ^ (n + 1)
          _ = (-1 : 𝕜) ^ ((k + 1) + (n - k) + (n + 1)) := by rw [← pow_add, ← pow_add]
          _ = (-1 : 𝕜) ^ (2 * (n + 1)) := by congr 1; omega
          _ = 1 := by rw [pow_mul]; norm_num
      symm
      calc (-1 : 𝕜) ^ (k + 1) * x⁻¹ *
            ((-1 : 𝕜) ^ (n - k) * lambdaRStirlingSecond lam r n k *
              ((-1 : 𝕜) ^ (n + 1) * (x * x ^ n)))
        _ = ((-1 : 𝕜) ^ (k + 1) * (-1 : 𝕜) ^ (n - k) * (-1 : 𝕜) ^ (n + 1)) *
              (x⁻¹ * x) * (lambdaRStirlingSecond lam r n k * x ^ n) := by ring
        _ = lambdaRStirlingSecond lam r n k * x ^ n := by
            rw [hsign, inv_mul_cancel₀ hx0, one_mul, one_mul]

/-- **Remark 10** (complex exponential generating function): For $r, k \ge 0$ and $\lambda \ne 0$,
$\frac{1}{\lambda^k k!} (e^{\lambda t} - 1)^k e^{rt} =
\sum_{n=k}^{\infty} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda} \frac{t^n}{n!}$. -/
theorem egf_lambdaRStirlingSecond_hasSum
    {lam : ℂ} (hlam : lam ≠ 0) (r k : ℕ) (t : ℂ) :
    HasSum (fun n : ℕ ↦ lambdaRStirlingSecond lam r n k * t ^ n / (n.factorial : ℂ))
      ((Complex.exp (lam * t) - 1) ^ k * Complex.exp ((r : ℂ) * t) /
        (lam ^ k * (k.factorial : ℂ))) := by
  let f : ℕ → ℂ := fun m ↦ lambdaStirlingSecond lam m k * t ^ m / (m.factorial : ℂ)
  let g : ℕ → ℂ := fun j ↦ ((r : ℂ) * t) ^ j / (j.factorial : ℂ)
  have hf : HasSum f ((Complex.exp (lam * t) - 1) ^ k / (lam ^ k * (k.factorial : ℂ))) :=
    egf_lambdaStirlingSecond_hasSum hlam k t
  have hg : HasSum g (Complex.exp ((r : ℂ) * t)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * t)
  have hf_norm : Summable (fun m : ℕ ↦ ‖f m‖) := by
    have hreal := (real_egf_lambdaStirlingSecond_hasSum (norm_pos_iff.mpr hlam).ne' k ‖t‖).summable
    refine hreal.congr fun m ↦ ?_
    dsimp only [f]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, lambdaStirlingSecond_def,
      lambdaStirlingSecond_def, norm_mul, norm_pow, Complex.norm_natCast]
  have hg_norm : Summable (fun j : ℕ ↦ ‖g j‖) := by
    have hreal := Real.summable_pow_div_factorial ‖(r : ℂ) * t‖
    refine hreal.congr fun j ↦ ?_
    dsimp only [g]
    rw [norm_div, norm_pow, Complex.norm_natCast]
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf.tsum_eq, hg.tsum_eq, div_mul_eq_mul_div] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  dsimp only [f, g]
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hterm :
      ∑ m ∈ Finset.range (n + 1),
          lambdaStirlingSecond lam m k * t ^ m / (m.factorial : ℂ) *
            (((r : ℂ) * t) ^ (n - m) / ((n - m).factorial : ℂ)) =
        (∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℂ) * lambdaStirlingSecond lam m k * (r : ℂ) ^ (n - m)) *
          t ^ n / (n.factorial : ℂ) := by
    rw [mul_div_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnm_ne : ((n - m).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
    have hchoose : (n.choose m : ℂ) * (m.factorial : ℂ) * ((n - m).factorial : ℂ) =
        (n.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
    have htpow : t ^ m * t ^ (n - m) = t ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    rw [mul_pow]
    field_simp [hn_ne, hm_ne, hnm_ne]
    rw [← hchoose, ← htpow]
    ring
  rw [hterm]
  congr 2
  rw [lambdaRStirlingSecond_def]
  symm
  calc ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℂ) * lambdaStirlingSecond lam m k * (r : ℂ) ^ (n - m)
    _ = ∑ m ∈ Finset.Icc k n,
          (n.choose m : ℂ) * lambdaStirlingSecond lam m k * (r : ℂ) ^ (n - m) := by
        symm
        refine Finset.sum_subset (s₁ := Finset.Icc k n) (s₂ := Finset.range (n + 1))
          (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2))
          (fun m hm hnot ↦ ?_)
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hmk : m < k := by
          rw [Finset.mem_Icc, not_and_or] at hnot
          rcases hnot with h1 | h2
          · exact Nat.lt_of_not_ge h1
          · exact absurd hmn h2
        simp [lambdaStirlingSecond_eq_zero_of_lt lam hmk]
    _ = ∑ m ∈ Finset.Icc k n,
          (n.choose m : ℂ) * (Nat.stirlingSecond m k : ℂ) * (r : ℂ) ^ (n - m) * lam ^ (m - k) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [lambdaStirlingSecond_def]
        ring

/-- **Remark 10** (real exponential generating function): For $r, k \ge 0$ and $\lambda \ne 0$,
$\frac{1}{\lambda^k k!} (e^{\lambda t} - 1)^k e^{rt} =
\sum_{n=k}^{\infty} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda} \frac{t^n}{n!}$. -/
theorem real_egf_lambdaRStirlingSecond_hasSum
    {lam : ℝ} (hlam : lam ≠ 0) (r k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ lambdaRStirlingSecond lam r n k * t ^ n / (n.factorial : ℝ))
      ((Real.exp (lam * t) - 1) ^ k * Real.exp ((r : ℝ) * t) /
        (lam ^ k * (k.factorial : ℝ))) := by
  have hC := Complex.hasSum_re
    (egf_lambdaRStirlingSecond_hasSum (Complex.ofReal_ne_zero.mpr hlam) r k (t : ℂ))
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : lambdaRStirlingSecond (lam : ℂ) r n k * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((lambdaRStirlingSecond lam r n k * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ)) := by
      simp only [lambdaRStirlingSecond_def]
      push_cast
      rfl
    rw [hterm, Complex.ofReal_re]
  · have hlim :
        (Complex.exp ((lam : ℂ) * (t : ℂ)) - 1) ^ k * Complex.exp ((r : ℂ) * (t : ℂ)) /
          ((lam : ℂ) ^ k * (k.factorial : ℂ)) =
        ((((Real.exp (lam * t) - 1) ^ k * Real.exp ((r : ℝ) * t) /
          (lam ^ k * (k.factorial : ℝ)) : ℝ) : ℂ)) := by
      have hrt : ((r : ℂ) * (t : ℂ)) = (((r : ℝ) * t : ℝ) : ℂ) := by push_cast; rfl
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, hrt, ← Complex.ofReal_exp]
      push_cast
      rfl
    rw [hlim, Complex.ofReal_re]

end RemarkTen

end Papers.arxiv_2308_09486
