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
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Inverse Rising-Factorial Series for First-Kind $\lambda$-Stirling Numbers

Formalization of Corollary 4 (`eq18-1`) and Equations (28)–(30) of Kim, Kim, and Kim,
*New approach to $\lambda$-Stirling numbers* (`arXiv:2308.09486v1`, Section 2): exact telescoping
partial sums, asymptotic decay of the $\lambda$-Stirling remainder, and convergent expansions of
$x^{-(k+1)}$, $x^{-k}$, and $(x - \lambda)^{-k}$ in reciprocals of generalized rising factorials.

## Main declarations

- `sum_range_lambdaStirlingFirst_div_lambdaAscFactorial`: exact algebraic telescoping identity for
  finite partial sums of $\genfrac{[}{]}{0pt}{}{n}{k}_\lambda / \langle x \rangle_{n+1, \lambda}$.
- `inv_pow_succ_hasSum_lambdaStirlingFirst`, `inv_pow_succ_hasSum_lambdaStirlingFirst_shift`,
  `inv_pow_succ_hasSum_degenerateStirlingFirst`, `inv_pow_succ_eq_tsum_lambdaStirlingFirst`:
  Corollary 4 (`eq18-1`), generating function of the unsigned $\lambda$-Stirling numbers of the
  first kind in terms of reciprocals of generalized rising factorials.
- `inv_pow_hasSum_lambdaStirlingFirst`, `inv_sub_pow_hasSum_lambdaStirlingFirst`,
  `inv_sub_hasSum_lambdaStirlingFirst_one`, `inv_sub_hasSum_lambdaBinom`: Equations (28)–(30).

## Source correspondence

Source file: `main.tex` (`arXiv:2308.09486v1`, Section 2):

- Corollary 4: `sum_range_lambdaStirlingFirst_div_lambdaAscFactorial`,
  `inv_pow_succ_hasSum_lambdaStirlingFirst`, `inv_pow_succ_hasSum_lambdaStirlingFirst_shift`,
  `inv_pow_succ_hasSum_degenerateStirlingFirst`, `inv_pow_succ_eq_tsum_lambdaStirlingFirst`.
- `\label{eq28}`–`\label{eq30}`: `inv_pow_hasSum_lambdaStirlingFirst`,
  `inv_sub_pow_hasSum_lambdaStirlingFirst`, `inv_sub_hasSum_lambdaStirlingFirst_one`,
  `inv_sub_hasSum_lambdaBinom`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_09486

open Finset Filter Topology

section CorollaryFourAndEquations

/-- Exact algebraic telescoping partial-sum identity for Corollary 4 (`eq18-1`) over any field $K$:
for $N \ge k$ and $x + j\lambda \ne 0$ ($0 \le j \le N$),
$\sum_{n=k}^{N} \genfrac{[}{]}{0pt}{}{n}{k}_\lambda \frac{1}{\langle x \rangle_{n+1, \lambda}} =
\frac{1}{x^{k+1}} -
\frac{1}{x^{k+1} \langle x \rangle_{N+1, \lambda}}
\sum_{j=0}^{k} \genfrac{[}{]}{0pt}{}{N+1}{j}_\lambda x^j$. -/
theorem sum_range_lambdaStirlingFirst_div_lambdaAscFactorial
    {K : Type*} [Field K] (lam x : K) {k N : ℕ} (hkN : k ≤ N)
    (hx : ∀ j ∈ Finset.range (N + 1), x + (j : K) * lam ≠ 0) :
    (∑ n ∈ Finset.Icc k N,
      lambdaStirlingFirst lam n k / lambdaAscFactorial lam x (n + 1)) =
    (1 / x) ^ (k + 1) -
      (∑ j ∈ Finset.range (k + 1), lambdaStirlingFirst lam (N + 1) j * x ^ j) /
        (x ^ (k + 1) * lambdaAscFactorial lam x (N + 1)) := by
  have hx0 : x ≠ 0 := by
    simpa using hx 0 (Finset.mem_range.mpr (Nat.zero_lt_succ N))
  induction N, hkN using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, lambdaStirlingFirst_self]
    have hasc : lambdaAscFactorial lam x (k + 1) =
        (∑ j ∈ Finset.range (k + 1), lambdaStirlingFirst lam (k + 1) j * x ^ j) + x ^ (k + 1) := by
      rw [lambdaAscFactorial_eq_sum_lambdaStirlingFirst, Finset.sum_range_succ,
        lambdaStirlingFirst_self, one_mul]
    have hasc_ne : lambdaAscFactorial lam x (k + 1) ≠ 0 := by
      rw [lambdaAscFactorial_def]
      exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ hx j hj
    rw [hasc, one_div_pow]
    have hasc_ne' : (∑ j ∈ Finset.range (k + 1), lambdaStirlingFirst lam (k + 1) j * x ^ j) +
        x ^ (k + 1) ≠ 0 := hasc ▸ hasc_ne
    field_simp [hx0, hasc_ne']
    ring
  | succ N hkN ih =>
    have hx_prev : ∀ j ∈ Finset.range (N + 1), x + (j : K) * lam ≠ 0 := fun j hj ↦
      hx j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have hxN1 : x + ((N + 1 : ℕ) : K) * lam ≠ 0 :=
      hx (N + 1) (Finset.mem_range.mpr (Nat.lt_succ_self (N + 1)))
    have hascN1_ne : lambdaAscFactorial lam x (N + 1) ≠ 0 := by
      rw [lambdaAscFactorial_def]
      exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ hx_prev j hj
    have hIcc : Finset.Icc k (N + 1) = insert (N + 1) (Finset.Icc k N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih hx_prev, lambdaAscFactorial_succ lam x (N + 1)]
    have hrec_sum :
        (∑ j ∈ Finset.range (k + 1), lambdaStirlingFirst lam (N + 2) j * x ^ j) =
        (x + ((N + 1 : ℕ) : K) * lam) *
            (∑ j ∈ Finset.range (k + 1), lambdaStirlingFirst lam (N + 1) j * x ^ j) -
          lambdaStirlingFirst lam (N + 1) k * x ^ (k + 1) := by
      rw [Finset.sum_range_succ' (fun j ↦ lambdaStirlingFirst lam (N + 2) j * x ^ j) k,
        lambdaStirlingFirst_succ_zero, zero_mul, add_zero, Finset.mul_sum]
      have hstep : ∀ j ∈ Finset.range (k + 1),
          (x + ((N + 1 : ℕ) : K) * lam) * (lambdaStirlingFirst lam (N + 1) j * x ^ j) =
            lambdaStirlingFirst lam (N + 1) j * x ^ (j + 1) +
              ((N + 1 : ℕ) : K) * lam * lambdaStirlingFirst lam (N + 1) j * x ^ j := fun j _ ↦ by
        rw [pow_succ]; ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
        Finset.sum_range_succ' (fun j ↦ ((N + 1 : ℕ) : K) * lam *
          lambdaStirlingFirst lam (N + 1) j * x ^ j) k,
        lambdaStirlingFirst_succ_zero, mul_zero, zero_mul, add_zero,
        Finset.sum_range_succ (fun j ↦ lambdaStirlingFirst lam (N + 1) j * x ^ (j + 1)) k,
        add_right_comm _ (lambdaStirlingFirst lam (N + 1) k * x ^ (k + 1)),
        ← Finset.sum_add_distrib]
      have hinner :
          (∑ j ∈ Finset.range k,
            (lambdaStirlingFirst lam (N + 1) j * x ^ (j + 1) +
              ((N + 1 : ℕ) : K) * lam * lambdaStirlingFirst lam (N + 1) (j + 1) *
                x ^ (j + 1))) =
          ∑ j ∈ Finset.range k, lambdaStirlingFirst lam (N + 2) (j + 1) * x ^ (j + 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hrec := lambdaStirlingFirst_succ_succ lam (N + 1) j
        rw [hrec]
        ring
      rw [hinner]
      ring
    rw [hrec_sum]
    field_simp [hx0, hascN1_ne, hxN1]
    ring

private lemma tendsto_sum_lambdaStirlingFirst_div_lambdaAscFactorial_zero
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) (k : ℕ) :
    Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range (k + 1), lambdaStirlingFirst lam (N + 1) j * x ^ j) /
        lambdaAscFactorial lam x (N + 1))
      atTop (𝓝 0) := by
  let H : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.range (N + 1), (1 : ℝ) / ((i + 1 : ℕ) : ℝ)
  have hH_tendsto : Tendsto H atTop atTop := by
    have h0 : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, (1 : ℝ) / ((i + 1 : ℕ) : ℝ))
        atTop atTop := by
      simpa [Nat.cast_add, Nat.cast_one] using Real.tendsto_sum_range_one_div_nat_succ_atTop
    exact (tendsto_add_atTop_iff_nat 1).mpr h0
  let c : ℝ := (x / 2) / (x + lam)
  have hc : 0 < c := by positivity
  have hbound : ∀ N : ℕ, k ≤ N →
      0 ≤ (∑ j ∈ Finset.range (k + 1), lambdaStirlingFirst lam (N + 1) j * x ^ j) /
            lambdaAscFactorial lam x (N + 1) ∧
      (∑ j ∈ Finset.range (k + 1), lambdaStirlingFirst lam (N + 1) j * x ^ j) /
            lambdaAscFactorial lam x (N + 1) ≤
        (2 : ℝ) ^ k * Real.exp (-c * H N) := by
    intro N hkN
    have hasc_pos : 0 < lambdaAscFactorial lam x (N + 1) := by
      rw [lambdaAscFactorial_def]
      exact Finset.prod_pos fun i _ ↦ by positivity
    have hst_nn : ∀ j : ℕ, 0 ≤ lambdaStirlingFirst lam (N + 1) j := fun j ↦ by
      rw [lambdaStirlingFirst_def]; positivity
    refine ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hst_nn j) (by positivity))
      hasc_pos.le, ?_⟩
    have hnum_le :
        (∑ j ∈ Finset.range (k + 1), lambdaStirlingFirst lam (N + 1) j * x ^ j) ≤
          (2 : ℝ) ^ k * lambdaAscFactorial lam (x / 2) (N + 1) := by
      rw [lambdaAscFactorial_eq_sum_lambdaStirlingFirst, Finset.mul_sum]
      calc ∑ j ∈ Finset.range (k + 1), lambdaStirlingFirst lam (N + 1) j * x ^ j
        _ ≤ ∑ j ∈ Finset.range (k + 1),
              (2 : ℝ) ^ k * (lambdaStirlingFirst lam (N + 1) j * (x / 2) ^ j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hxpow : x ^ j = (2 : ℝ) ^ j * (x / 2) ^ j := by
              rw [← mul_pow]; congr 1; ring
            have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjk
            rw [hxpow]
            calc lambdaStirlingFirst lam (N + 1) j * ((2 : ℝ) ^ j * (x / 2) ^ j)
              _ = (2 : ℝ) ^ j * (lambdaStirlingFirst lam (N + 1) j * (x / 2) ^ j) := by ring
              _ ≤ (2 : ℝ) ^ k * (lambdaStirlingFirst lam (N + 1) j * (x / 2) ^ j) :=
                  mul_le_mul_of_nonneg_right h2le (mul_nonneg (hst_nn j) (by positivity))
        _ ≤ ∑ j ∈ Finset.range (N + 2),
              (2 : ℝ) ^ k * (lambdaStirlingFirst lam (N + 1) j * (x / 2) ^ j) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega : k + 1 ≤ N + 2))
              fun j _ _ ↦ mul_nonneg (by positivity) (mul_nonneg (hst_nn j) (by positivity))
    have hratio_le :
        lambdaAscFactorial lam (x / 2) (N + 1) / lambdaAscFactorial lam x (N + 1) ≤
          Real.exp (-c * H N) := by
      rw [lambdaAscFactorial_def, lambdaAscFactorial_def, ← Finset.prod_div_distrib]
      have hprod_le : ∀ n : ℕ,
          ∏ i ∈ Finset.range n, (x / 2 + (i : ℝ) * lam) / (x + (i : ℝ) * lam) ≤
            ∏ i ∈ Finset.range n, Real.exp (-(c / ((i + 1 : ℕ) : ℝ))) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          have hfac :
              (x / 2 + (n : ℝ) * lam) / (x + (n : ℝ) * lam) ≤
                Real.exp (-(c / ((n + 1 : ℕ) : ℝ))) := by
            have hden : 0 < x + (n : ℝ) * lam := by positivity
            have hden_le : x + (n : ℝ) * lam ≤ (x + lam) * ((n + 1 : ℕ) : ℝ) := by
              push_cast; nlinarith
            have hfrac_ge : c / ((n + 1 : ℕ) : ℝ) ≤ (x / 2) / (x + (n : ℝ) * lam) := by
              dsimp only [c]
              rw [div_div, div_le_div_iff₀ (by positivity) hden]
              nlinarith
            have heq : (x / 2 + (n : ℝ) * lam) / (x + (n : ℝ) * lam) =
                1 - (x / 2) / (x + (n : ℝ) * lam) := by
              field_simp [hden.ne']; ring
            rw [heq]
            have hexp := Real.add_one_le_exp (-(c / ((n + 1 : ℕ) : ℝ)))
            linarith
          exact mul_le_mul ih hfac (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
      calc ∏ i ∈ Finset.range (N + 1), (x / 2 + (i : ℝ) * lam) / (x + (i : ℝ) * lam)
        _ ≤ ∏ i ∈ Finset.range (N + 1), Real.exp (-(c / ((i + 1 : ℕ) : ℝ))) := hprod_le (N + 1)
        _ = Real.exp (∑ i ∈ Finset.range (N + 1), -(c / ((i + 1 : ℕ) : ℝ))) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp (-c * H N) := by
            congr 1
            dsimp only [H]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc (∑ j ∈ Finset.range (k + 1), lambdaStirlingFirst lam (N + 1) j * x ^ j) /
            lambdaAscFactorial lam x (N + 1)
      _ ≤ ((2 : ℝ) ^ k * lambdaAscFactorial lam (x / 2) (N + 1)) /
            lambdaAscFactorial lam x (N + 1) :=
          div_le_div_of_nonneg_right hnum_le hasc_pos.le
      _ = (2 : ℝ) ^ k *
            (lambdaAscFactorial lam (x / 2) (N + 1) / lambdaAscFactorial lam x (N + 1)) := by ring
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

/-- **Corollary 4** (`eq18-1`): For $k \ge 0$ and $\lambda, x > 0$,
$\left(\frac{1}{x}\right)^{k + 1} =
\sum_{n=k}^{\infty} \genfrac{[}{]}{0pt}{}{n}{k}_\lambda
\frac{1}{x(x + \lambda)\cdots(x + n\lambda)}$. -/
theorem inv_pow_succ_hasSum_lambdaStirlingFirst
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) (k : ℕ) :
    HasSum (fun n : ℕ ↦ lambdaStirlingFirst lam n k / lambdaAscFactorial lam x (n + 1))
      ((1 / x) ^ (k + 1)) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ lambdaStirlingFirst lam n k / lambdaAscFactorial lam x (n + 1) := by
    intro n
    have hnum : 0 ≤ lambdaStirlingFirst lam n k := by rw [lambdaStirlingFirst_def]; positivity
    have hden : 0 < lambdaAscFactorial lam x (n + 1) := by
      rw [lambdaAscFactorial_def]; exact Finset.prod_pos fun j _ ↦ by positivity
    exact div_nonneg hnum hden.le
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hrem_tendsto :
      Tendsto (fun N : ℕ ↦
        (∑ j ∈ Finset.range (k + 1), lambdaStirlingFirst lam (N + 1) j * x ^ j) /
          (x ^ (k + 1) * lambdaAscFactorial lam x (N + 1)))
        atTop (𝓝 0) := by
    have hrew :
        (fun N : ℕ ↦
          (∑ j ∈ Finset.range (k + 1), lambdaStirlingFirst lam (N + 1) j * x ^ j) /
            (x ^ (k + 1) * lambdaAscFactorial lam x (N + 1))) =
        fun N : ℕ ↦ (1 / x ^ (k + 1)) *
          ((∑ j ∈ Finset.range (k + 1), lambdaStirlingFirst lam (N + 1) j * x ^ j) /
            lambdaAscFactorial lam x (N + 1)) := by
      ext N; ring
    rw [hrew]
    simpa using tendsto_const_nhds.mul
      (tendsto_sum_lambdaStirlingFirst_div_lambdaAscFactorial_zero hlam hx k)
  have htendsto :
      Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1),
        lambdaStirlingFirst lam i k / lambdaAscFactorial lam x (i + 1))
        atTop (𝓝 ((1 / x) ^ (k + 1))) := by
    have hcongr :
        (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1),
          lambdaStirlingFirst lam i k / lambdaAscFactorial lam x (i + 1)) =ᶠ[atTop]
        fun N : ℕ ↦ (1 / x) ^ (k + 1) -
          (∑ j ∈ Finset.range (k + 1), lambdaStirlingFirst lam (N + 1) j * x ^ j) /
            (x ^ (k + 1) * lambdaAscFactorial lam x (N + 1)) := by
      refine eventually_atTop.mpr ⟨k, fun N hkN ↦ ?_⟩
      dsimp only
      have hx_ne : ∀ j ∈ Finset.range (N + 1), x + (j : ℝ) * lam ≠ 0 := fun j _ ↦ by positivity
      rw [← sum_range_lambdaStirlingFirst_div_lambdaAscFactorial lam x hkN hx_ne]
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
      simp [lambdaStirlingFirst_eq_zero_of_lt lam hik]
    rw [tendsto_congr' hcongr]
    simpa using tendsto_const_nhds.sub hrem_tendsto
  exact (tendsto_add_atTop_iff_nat 1).mp htendsto

/-- **Corollary 4** (`eq18-1`, shifted form $\sum_{m=0}^\infty$ starting at $n = k$). -/
theorem inv_pow_succ_hasSum_lambdaStirlingFirst_shift
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) (k : ℕ) :
    HasSum (fun m : ℕ ↦
      lambdaStirlingFirst lam (m + k) k / lambdaAscFactorial lam x (m + k + 1))
      ((1 / x) ^ (k + 1)) := by
  refine (Function.Injective.hasSum_iff (g := fun m : ℕ ↦ m + k)
    (fun _ _ h ↦ Nat.add_right_cancel h) fun n hn ↦ ?_).mpr
    (inv_pow_succ_hasSum_lambdaStirlingFirst hlam hx k)
  have hnk : n < k := by
    by_contra hge
    push Not at hge
    exact hn ⟨n - k, Nat.sub_add_cancel hge⟩
  simp [lambdaStirlingFirst_eq_zero_of_lt lam hnk]

/-- **Corollary 4** (`eq18-1`, signed degenerate Stirling form):
$\left(\frac{1}{x}\right)^{k + 1} =
\sum_{n=k}^{\infty} (-1)^{n - k} S_{1, \lambda}(n, k)
\frac{1}{x(x + \lambda)\cdots(x + n\lambda)}$. -/
theorem inv_pow_succ_hasSum_degenerateStirlingFirst
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) (k : ℕ) :
    HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ (n - k) * degenerateStirlingFirst lam n k / lambdaAscFactorial lam x (n + 1))
      ((1 / x) ^ (k + 1)) := by
  refine (inv_pow_succ_hasSum_lambdaStirlingFirst hlam hx k).congr_fun fun n ↦ ?_
  rw [lambdaStirlingFirst_eq_neg_one_pow_mul_degenerateStirlingFirst]

/-- **Corollary 4** (`eq18-1`, `tsum` form). -/
theorem inv_pow_succ_eq_tsum_lambdaStirlingFirst
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) (k : ℕ) :
    (1 / x) ^ (k + 1) =
      ∑' n : ℕ, lambdaStirlingFirst lam n k / lambdaAscFactorial lam x (n + 1) :=
  (inv_pow_succ_hasSum_lambdaStirlingFirst hlam hx k).tsum_eq.symm

/-- **Equation (28)**: For $k \ge 0$ and $\lambda, x > 0$,
$\left(\frac{1}{x}\right)^k =
\sum_{n=k}^{\infty} \genfrac{[}{]}{0pt}{}{n}{k}_\lambda
\frac{1}{(x + \lambda)(x + 2\lambda)\cdots(x + n\lambda)}$. -/
theorem inv_pow_hasSum_lambdaStirlingFirst
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) (k : ℕ) :
    HasSum (fun n : ℕ ↦
      lambdaStirlingFirst lam n k / lambdaAscFactorial lam (x + lam) n)
      ((1 / x) ^ k) := by
  have h := (inv_pow_succ_hasSum_lambdaStirlingFirst hlam hx k).mul_left x
  have hlhs : x * (1 / x) ^ (k + 1) = (1 / x) ^ k := by
    rw [pow_succ']
    field_simp [hx.ne']
  rw [hlhs] at h
  refine h.congr_fun fun n ↦ ?_
  have hasc : lambdaAscFactorial lam x (n + 1) = x * lambdaAscFactorial lam (x + lam) n := by
    rw [lambdaAscFactorial_def, Finset.prod_range_succ', Nat.cast_zero, zero_mul, add_zero,
      lambdaAscFactorial_def, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast; ring
  rw [hasc]
  field_simp [hx.ne']

/-- **Equation (29)**: For $k \ge 1$, $\lambda > 0$, and $x > \lambda$,
$\left(\frac{1}{x - \lambda}\right)^k =
\sum_{n=k-1}^{\infty} \genfrac{[}{]}{0pt}{}{n + 1}{k}_\lambda
\frac{1}{x(x + \lambda)\cdots(x + n\lambda)}$. -/
theorem inv_sub_pow_hasSum_lambdaStirlingFirst
    {lam x : ℝ} (hlam : 0 < lam) (hx : lam < x) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦
      lambdaStirlingFirst lam (n + 1) k / lambdaAscFactorial lam x (n + 1))
      ((1 / (x - lam)) ^ k) := by
  have hx_sub : 0 < x - lam := sub_pos.mpr hx
  have h := (Function.Injective.hasSum_iff (g := fun n : ℕ ↦ n + 1)
    (fun _ _ h ↦ Nat.add_right_cancel h) fun n hn ↦ ?_).mpr
    (inv_pow_hasSum_lambdaStirlingFirst hlam hx_sub k)
  · rw [sub_add_cancel] at h
    exact h
  · have hn0 : n = 0 := by
      by_contra hne
      exact hn ⟨n - 1, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hne)⟩
    subst hn0
    cases k with
    | zero => omega
    | succ m => simp [lambdaStirlingFirst_zero_succ]

/-- **Equation (30)** (first equality, $k = 1$): For $\lambda > 0$ and $x > \lambda$,
$\frac{1}{x - \lambda} =
\sum_{n=0}^{\infty} \frac{\lambda^n n!}{x(x + \lambda)\cdots(x + n\lambda)}$. -/
theorem inv_sub_hasSum_lambdaStirlingFirst_one
    {lam x : ℝ} (hlam : 0 < lam) (hx : lam < x) :
    HasSum (fun n : ℕ ↦
      (lam ^ n * (n.factorial : ℝ)) / lambdaAscFactorial lam x (n + 1))
      (1 / (x - lam)) := by
  have h := inv_sub_pow_hasSum_lambdaStirlingFirst hlam hx le_rfl
  rw [pow_one] at h
  refine h.congr_fun fun n ↦ ?_
  rw [lambdaStirlingFirst_succ_one, mul_comm (n.factorial : ℝ) (lam ^ n)]

/-- **Equation (30)** (second equality, $\lambda$-binomial form): For $\lambda > 0$ and
$x > \lambda$,
$\frac{1}{x - \lambda} =
\sum_{n=0}^{\infty} \frac{\lambda^n}{\binom{x + (n - 1)\lambda}{n}_\lambda (x + n\lambda)}$. -/
theorem inv_sub_hasSum_lambdaBinom
    {lam x : ℝ} (hlam : 0 < lam) (hx : lam < x) :
    HasSum (fun n : ℕ ↦
      lam ^ n / (lambdaBinom lam (x + ((n : ℝ) - 1) * lam) n * (x + (n : ℝ) * lam)))
      (1 / (x - lam)) := by
  refine (inv_sub_hasSum_lambdaStirlingFirst_one hlam hx).congr_fun fun n ↦ ?_
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hasc : lambdaAscFactorial lam x (n + 1) =
      (n.factorial : ℝ) * lambdaBinom lam (x + ((n : ℝ) - 1) * lam) n * (x + (n : ℝ) * lam) := by
    rw [lambdaAscFactorial_succ, factorial_mul_lambdaBinom]
    congr 1
    cases n with
    | zero =>
      simp
    | succ n =>
      rw [lambdaAscFactorial_def, degenerateDescFactorial_def,
        ← Finset.prod_range_reflect (fun k ↦ x + (k : ℝ) * lam) (n + 1)]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
      have hsub : ((n + 1 - 1 - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
        rw [show n + 1 - 1 - k = n - k by omega, Nat.cast_sub hkn]
      rw [hcast, hsub]
      ring
  rw [hasc]
  field_simp [hfac_ne]

end CorollaryFourAndEquations

end Papers.arxiv_2308_09486
