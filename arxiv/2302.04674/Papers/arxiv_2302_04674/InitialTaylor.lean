module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiheng Wei, Linlin Zhao, Xuan Zhao, Jinde
   Cao, "On some analytic properties of nabla tempered fractional calculus", arXiv:2302.04674
   (v1), https://arxiv.org/abs/2302.04674. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04674.ContinuityLimits
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Initial-Instant Nabla Taylor Formulas, Mixed Compositions, and Taylor Series

This module formalizes the mixed Riemann--Liouville and Caputo fractional composition identities,
initial-instant Taylor rearrangements, integer-order Grünwald--Letnikov truncation relations,
finite nabla Taylor formulas at the initial instant, and infinite nabla Taylor series expansions
for `w`-tempered nabla differences and fractional operators from Sections 3.1 and 3.2 of Yiheng
Wei, Linlin Zhao, Xuan Zhao, and Jinde Cao, *"On some analytic properties of nabla tempered
fractional calculus"* (`arXiv:2302.04674v1`).

## Main declarations

* `Papers.arxiv_2302_04674.temperedCaputoNabla_sub_temperedRLNabla`,
  `Papers.arxiv_2302_04674.temperedCaputoNabla_temperedRLNabla_sub`,
  `Papers.arxiv_2302_04674.temperedRLNabla_sub_temperedCaputoNabla_eq_grunwald`,
  `Papers.arxiv_2302_04674.temperedRLNabla_sub_temperedCaputoNabla`,
  `Papers.arxiv_2302_04674.temperedRLNabla_temperedCaputoNabla_sub_eq_grunwald`,
  `Papers.arxiv_2302_04674.temperedRLNabla_temperedCaputoNabla_sub`: mixed Riemann--Liouville
  and Caputo fractional composition laws of complementary orders `β` and `n - β`, with boundary
  counterexamples `errata_mixed_rl_caputo_first_counterexample` and
  `errata_mixed_rl_caputo_second_counterexample`.
* `Papers.arxiv_2302_04674.tempered_initial_taylor_caputo_raySum`,
  `Papers.arxiv_2302_04674.tempered_initial_taylor_int_raySum`,
  `Papers.arxiv_2302_04674.temperedNablaDiff_initial_taylor_caputo_raySum`,
  `Papers.arxiv_2302_04674.temperedGrunwaldNabla_natCast_eq_temperedNablaDiff_sub`,
  `Papers.arxiv_2302_04674.errata_eq3_16_sign_and_cutoff_counterexample`: initial-instant
  Taylor rearrangements and exact integer-order truncation relation.
* `Papers.arxiv_2302_04674.nablaTaylor_initial_ray`,
  `Papers.arxiv_2302_04674.nablaTaylor_initial_formula`,
  `Papers.arxiv_2302_04674.temperedNablaDiff_initial_taylor`,
  `Papers.arxiv_2302_04674.errata_theorem3_7_eq3_36_gamma_factorial_counterexample`,
  `Papers.arxiv_2302_04674.temperedGrunwaldNabla_initial_taylor`,
  `Papers.arxiv_2302_04674.temperedRLNabla_initial_taylor`,
  `Papers.arxiv_2302_04674.temperedCaputoNabla_initial_taylor`,
  `Papers.arxiv_2302_04674.tempered_initial_taylor_formulas`: finite initial-instant nabla
  Taylor formulas for untempered and `w`-tempered operators.
* `Papers.arxiv_2302_04674.hasSum_nablaTaylor_of_mem_discreteGrid`,
  `Papers.arxiv_2302_04674.hasSum_temperedNablaDiff`,
  `Papers.arxiv_2302_04674.temperedNablaDiff_eq_tsum`,
  `Papers.arxiv_2302_04674.hasSum_temperedGrunwaldNabla`,
  `Papers.arxiv_2302_04674.temperedGrunwaldNabla_eq_tsum`,
  `Papers.arxiv_2302_04674.hasSum_temperedRLNabla`,
  `Papers.arxiv_2302_04674.temperedRLNabla_eq_tsum`,
  `Papers.arxiv_2302_04674.hasSum_temperedCaputoNabla`,
  `Papers.arxiv_2302_04674.temperedCaputoNabla_eq_tsum`,
  `Papers.arxiv_2302_04674.hasSum_tempered_nablaTaylor_zero`,
  `Papers.arxiv_2302_04674.eq_tsum_tempered_nablaTaylor_zero`,
  `Papers.arxiv_2302_04674.errata_theorem3_8_unweighted_analytic_counterexample`: infinite
  nabla Taylor series representations (`HasSum` and `tsum`) on `discreteGrid a` and for
  `w`-tempered and untempered fractional operators.

## Source correspondence

* `TEquation.tex` (`arXiv:2302.04674v1`):
  - Mixed compositions after `\label{Theorem3.2}` (lines 447--455):
    `temperedRLNabla_sub_temperedCaputoNabla_eq_grunwald`,
    `temperedRLNabla_sub_temperedCaputoNabla`,
    `temperedRLNabla_temperedCaputoNabla_sub_eq_grunwald`,
    `temperedRLNabla_temperedCaputoNabla_sub`,
    `temperedCaputoNabla_sub_temperedRLNabla`, `temperedCaputoNabla_temperedRLNabla_sub`.
  - `\label{Eq3.14}`--`\label{Eq3.16}` (lines 458--488): `tempered_initial_taylor_caputo_raySum`,
    `tempered_initial_taylor_int_raySum`, `temperedNablaDiff_initial_taylor_caputo_raySum`,
    `temperedGrunwaldNabla_natCast_eq_temperedNablaDiff_sub`.
  - `\label{Lemma3.1}`, `\label{Eq3.35}` (lines 624--631): `nablaTaylor_initial_ray`,
    `nablaTaylor_initial_formula`.
  - `\label{Theorem3.7}`, `\label{Eq3.36}`--`\label{Eq3.39}` (lines 632--730):
    `temperedNablaDiff_initial_taylor`, `temperedGrunwaldNabla_initial_taylor`,
    `temperedRLNabla_initial_taylor`, `temperedCaputoNabla_initial_taylor`,
    `tempered_initial_taylor_formulas`.
  - `\label{Theorem3.8}`, `\label{Eq3.48}`--`\label{Eq3.52}` (lines 742--768):
    `hasSum_nablaTaylor_of_mem_discreteGrid`, `hasSum_temperedNablaDiff`,
    `temperedNablaDiff_eq_tsum`, `hasSum_temperedGrunwaldNabla`, `temperedGrunwaldNabla_eq_tsum`,
    `hasSum_temperedRLNabla`, `temperedRLNabla_eq_tsum`, `hasSum_temperedCaputoNabla`,
    `temperedCaputoNabla_eq_tsum`, `hasSum_tempered_nablaTaylor_zero`,
    `eq_tsum_tempered_nablaTaylor_zero`, `hasSum_iter_backwardDiff_untempered`,
    `iter_backwardDiff_eq_tsum_untempered`, `hasSum_grunwaldNabla_untempered`,
    `grunwaldNabla_eq_tsum_untempered`, `hasSum_nablaRLDiff_untempered`,
    `nablaRLDiff_eq_tsum_untempered`, `hasSum_nablaCaputoDiff_untempered`,
    `nablaCaputoDiff_eq_tsum_untempered`.

## Formalization Notes

* Mixed compositions (`TEquation.tex`, lines 450--451): the 3rd and 4th identities hold across
  `\mathbb{N}_{a+1}`, whereas the 1st equals `{}_a^{\mathrm{G}}\nabla_k^{n-m,w} \nabla^{m,w} x(k)`
  (matching `\nabla^{n,w} x(k)` on `\mathbb{N}_{a+(n-m)+1}`, hence on `\mathbb{N}_{a+1}` when
  `m = n`) and the 2nd equals `{}_a^{\mathrm{G}}\nabla_k^{m-1,w} \nabla^{n-m+1,w} x(k)` (matching
  `\nabla^{n,w} x(k)` on `\mathbb{N}_{a+m}`, hence on `\mathbb{N}_{a+1}` when `m = 1`); see
  `errata_mixed_rl_caputo_first_counterexample` and `errata_mixed_rl_caputo_second_counterexample`.
* `\label{Eq3.16}` (`TEquation.tex`, lines 479--485): the tail sum from `i = k - a` to `n` enters
  with a minus sign and cutoff `k < a + n + 1` rather than `+` and `k < a + n`; see
  `errata_eq3_16_sign_and_cutoff_counterexample`.
* `\label{Theorem3.7}`, `\label{Eq3.36}` (`TEquation.tex`, line 636): the remainder denominator is
  `(K - n)!` (as derived in lines 680--691) rather than `\Gamma(K - n)!`; see
  `errata_theorem3_7_eq3_36_gamma_factorial_counterexample`.
* `\label{Theorem3.8}`, `\label{Eq3.48}`--`\label{Eq3.51}` (`TEquation.tex`, lines 742--759): the
  proof expands `z(k) = w(k) x(k)` at `k = a`, requiring `HasNablaTaylorSeriesAt a (w * x)` (and
  `w a ≠ 0`), reducing to `HasNablaTaylorSeriesAt a x` when `w = 1`; see
  `errata_theorem3_8_unweighted_analytic_counterexample`.
-/

public section

namespace Papers.arxiv_2302_04674

open DiscreteFractional Polynomial

/-! ### Algebraic and interval-sum helpers -/

private lemma weight_ratio_mul {wa wk c d : ℝ} (hwa : wa ≠ 0) :
    wk⁻¹ * (c * d) = c * (wa / wk) * (wa⁻¹ * d) := by
  have h : wa * wa⁻¹ = 1 := mul_inv_cancel₀ hwa
  rw [div_eq_mul_inv]
  linear_combination -c * wk⁻¹ * d * h

private lemma sum_range_split_Icc {m n : ℕ} (h : m ≤ n + 1) (F : ℕ → ℝ) :
    (∑ i ∈ Finset.range (n + 1), F i) =
      (∑ i ∈ Finset.range m, F i) + ∑ i ∈ Finset.Icc m n, F i := by
  have hunion : Finset.range (n + 1) = Finset.range m ∪ Finset.Icc m n := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Icc m n) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2; simp only [Finset.mem_range, Finset.mem_Icc] at hi1 hi2; omega
  rw [hunion, Finset.sum_union hdisj]

private lemma sum_Ico_eq_sum_range_shift (m n : ℕ) (F : ℕ → ℝ) :
    (∑ i ∈ Finset.Ico m n, F i) = ∑ s ∈ Finset.range (n - m), F (m + s) := by
  refine Finset.sum_nbij' (fun i ↦ i - m) (fun s ↦ m + s) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range]; omega
  · intro s hs; simp only [Finset.mem_range] at hs; simp only [Finset.mem_Ico]; omega
  · intro i hi; simp only [Finset.mem_Ico] at hi; omega
  · intro _ _; omega
  · intro i hi; simp only [Finset.mem_Ico] at hi; congr 1; omega

private lemma sum_Icc_eq_sum_range_shift {m K : ℕ} (h : m ≤ K) (F : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc m K, F i) = ∑ s ∈ Finset.range (K - m + 1), F (m + s) := by
  have hIcc : Finset.Icc m K = Finset.Ico m (K + 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, sum_Ico_eq_sum_range_shift, show K + 1 - m = K - m + 1 by omega]

/-! ### Mixed Riemann--Liouville and Caputo compositions and truncation relation -/

private lemma sub_mem_Ioo_nat_sub_add_one {m n : ℕ} {β : ℝ} (hmn : m ≤ n)
    (hβ : β ∈ Set.Ioo ((m : ℝ) - 1) (m : ℝ)) :
    1 ≤ n - m + 1 ∧
      (n : ℝ) - β ∈ Set.Ioo (((n - m + 1 : ℕ) : ℝ) - 1) ((n - m + 1 : ℕ) : ℝ) := by
  refine ⟨by omega, ?_⟩
  have hcast : ((n - m + 1 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hmn, Nat.cast_one]
  rw [Set.mem_Ioo, hcast]
  exact ⟨by linarith [hβ.2], by linarith [hβ.1]⟩

private lemma temperedCaputoNabla_temperedRLNabla_general {a γ δ k : ℝ} {p q : ℕ}
    (hp : 1 ≤ p) (hγ : γ ∈ Set.Ioo ((p : ℝ) - 1) (p : ℝ))
    (hq : 1 ≤ q) (hδ : δ ∈ Set.Ioo ((q : ℝ) - 1) (q : ℝ))
    {w : ℝ → ℝ} (hw : ∀ r ∈ discreteRay (a + 1), w r ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedCaputoNabla a δ w (temperedRLNabla a γ w x) k =
      temperedGrunwaldNabla a (δ + γ) w x k := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  let z : ℝ → ℝ := fun r ↦ w r * x r
  have hrl_grid : ∀ s ∈ discreteGrid a,
      w s * temperedRLNabla a γ w x s = grunwaldNabla a γ z s := by
    intro s hs
    have hrl_eq : nablaRLDiff a γ z s = grunwaldNabla a γ z s := by
      rw [nablaRLDiff_eq_iter_backwardDiff_grunwaldNabla hp hγ hs,
        iter_backwardDiff_grunwaldNabla p z hs]
      rw [show (p : ℝ) + (γ - (p : ℝ)) = γ by ring]
    rcases mem_discreteRay_succ_or_le_of_mem_discreteGrid hs with hs' | hle
    · rw [temperedRLNabla_def, mul_inv_cancel_left₀ (hw s hs'), hrl_eq]
    · rw [temperedRLNabla_def, hrl_eq, grunwaldNabla_of_le hle]; ring
  rw [temperedCaputoNabla_def, temperedGrunwaldNabla_def,
    nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff hq hδ hk_grid]
  congr 1
  have hcongr :
      grunwaldNabla a (δ - (q : ℝ))
          ((backwardDiff (1 : ℝ))^[q] (fun m ↦ w m * temperedRLNabla a γ w x m)) k =
        grunwaldNabla a (δ - (q : ℝ)) (grunwaldNabla a ((q : ℝ) + γ) z) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    have hj_grid : j ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hj
    rw [← iter_backwardDiff_grunwaldNabla q z hj_grid,
      backwardDiff_iter_eq_sum_range_ring, backwardDiff_iter_eq_sum_range_ring]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrl_grid _ (by simpa using sub_natCast_mem_discreteGrid hj_grid i)]
  rw [hcongr, grunwaldNabla_comp hk_grid, show δ - (q : ℝ) + ((q : ℝ) + γ) = δ + γ by ring]

private lemma temperedRLNabla_temperedCaputoNabla_general {a γ δ k : ℝ} {p q : ℕ}
    (hp : 1 ≤ p) (hγ : γ ∈ Set.Ioo ((p : ℝ) - 1) (p : ℝ))
    (hq : 1 ≤ q) (hδ : δ ∈ Set.Ioo ((q : ℝ) - 1) (q : ℝ))
    {w : ℝ → ℝ} (hw : ∀ r ∈ discreteRay (a + 1), w r ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedRLNabla a δ w (temperedCaputoNabla a γ w x) k =
      temperedGrunwaldNabla a (δ + γ - (p : ℝ)) w (temperedNablaDiff p w x) k := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  rw [temperedRLNabla_eq_temperedGrunwaldNabla hq hδ hk, temperedGrunwaldNabla_def,
    temperedGrunwaldNabla_def]
  congr 1
  have h1 :
      grunwaldNabla a δ (fun m ↦ w m * temperedCaputoNabla a γ w x m) k =
        grunwaldNabla a δ
          (grunwaldNabla a (γ - (p : ℝ))
            ((backwardDiff (1 : ℝ))^[p] (fun r ↦ w r * x r))) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    rw [temperedCaputoNabla_def, mul_inv_cancel_left₀ (hw j hj),
      nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff hp hγ
        (discreteRay_succ_subset_discreteGrid a hj)]
  have h2 :
      grunwaldNabla a (δ + γ - (p : ℝ)) (fun m ↦ w m * temperedNablaDiff p w x m) k =
        grunwaldNabla a (δ + γ - (p : ℝ))
          ((backwardDiff (1 : ℝ))^[p] (fun r ↦ w r * x r)) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    rw [temperedNablaDiff_def, mul_inv_cancel_left₀ (hw j hj)]
  rw [h1, h2, grunwaldNabla_comp hk_grid, show δ + (γ - (p : ℝ)) = δ + γ - (p : ℝ) by ring]

/-- Composing `temperedCaputoNabla` of order `n - β` after `temperedRLNabla` of order `β` with
`1 ≤ m ≤ n` and `β ∈ (m - 1, m)` yields `temperedGrunwaldNabla` of integer order `n` on all of
`discreteRay (a + 1)`. -/
theorem temperedCaputoNabla_sub_temperedRLNabla {a β k : ℝ} {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) (hβ : β ∈ Set.Ioo ((m : ℝ) - 1) (m : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ r ∈ discreteRay (a + 1), w r ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedCaputoNabla a ((n : ℝ) - β) w (temperedRLNabla a β w x) k =
      temperedGrunwaldNabla a (n : ℝ) w x k := by
  rcases sub_mem_Ioo_nat_sub_add_one hmn hβ with ⟨hq, hδ⟩
  rw [temperedCaputoNabla_temperedRLNabla_general hm hβ hq hδ hw hk, sub_add_cancel]

/-- Composing `temperedCaputoNabla` of order `β` after `temperedRLNabla` of order `n - β` with
`1 ≤ m ≤ n` and `β ∈ (m - 1, m)` yields `temperedGrunwaldNabla` of integer order `n` on all of
`discreteRay (a + 1)`. -/
theorem temperedCaputoNabla_temperedRLNabla_sub {a β k : ℝ} {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) (hβ : β ∈ Set.Ioo ((m : ℝ) - 1) (m : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ r ∈ discreteRay (a + 1), w r ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedCaputoNabla a β w (temperedRLNabla a ((n : ℝ) - β) w x) k =
      temperedGrunwaldNabla a (n : ℝ) w x k := by
  rcases sub_mem_Ioo_nat_sub_add_one hmn hβ with ⟨hp, hγ⟩
  rw [temperedCaputoNabla_temperedRLNabla_general hp hγ hm hβ hw hk, add_sub_cancel]

/-- On all of `discreteRay (a + 1)`, composing `temperedRLNabla` of order `n - β` after
`temperedCaputoNabla` of order `β` (`1 ≤ m ≤ n`, `β ∈ (m - 1, m)`) equals
`temperedGrunwaldNabla` of integer order `n - m` applied to `temperedNablaDiff m w x`. -/
theorem temperedRLNabla_sub_temperedCaputoNabla_eq_grunwald {a β k : ℝ} {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) (hβ : β ∈ Set.Ioo ((m : ℝ) - 1) (m : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ r ∈ discreteRay (a + 1), w r ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedRLNabla a ((n : ℝ) - β) w (temperedCaputoNabla a β w x) k =
      temperedGrunwaldNabla a ((n - m : ℕ) : ℝ) w (temperedNablaDiff m w x) k := by
  rcases sub_mem_Ioo_nat_sub_add_one hmn hβ with ⟨hq, hδ⟩
  rw [temperedRLNabla_temperedCaputoNabla_general hm hβ hq hδ hw hk]
  have hexp : (n : ℝ) - β + β - (m : ℝ) = ((n - m : ℕ) : ℝ) := by rw [Nat.cast_sub hmn]; ring
  rw [hexp]

/-- Whenever `k ∈ discreteRay (a + (n - m) + 1)` (in particular on `discreteRay (a + 1)` when
`m = n`), composing `temperedRLNabla` of order `n - β` after `temperedCaputoNabla` of order `β`
coincides with `temperedNablaDiff n w x k`. -/
theorem temperedRLNabla_sub_temperedCaputoNabla {a β k : ℝ} {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) (hβ : β ∈ Set.Ioo ((m : ℝ) - 1) (m : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ r ∈ discreteRay (a + 1), w r ≠ 0)
    (hk : k ∈ discreteRay (a + ((n - m : ℕ) : ℝ) + 1)) (x : ℝ → ℝ) :
    temperedRLNabla a ((n : ℝ) - β) w (temperedCaputoNabla a β w x) k =
      temperedNablaDiff n w x k := by
  have hk1 : k ∈ discreteRay (a + 1) := by
    have hshift : a + ((n - m : ℕ) : ℝ) + 1 = (a + 1) + ((n - m : ℕ) : ℝ) := by ring
    rw [hshift] at hk
    exact discreteRay_add_natCast_subset (a + 1) (n - m) hk
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk1
  rw [temperedRLNabla_sub_temperedCaputoNabla_eq_grunwald hm hmn hβ hw hk1,
    temperedGrunwaldNabla_def, temperedNablaDiff_def]
  congr 1
  have hcongr :
      grunwaldNabla a ((n - m : ℕ) : ℝ) (fun r ↦ w r * temperedNablaDiff m w x r) k =
        grunwaldNabla a ((n - m : ℕ) : ℝ)
          ((backwardDiff (1 : ℝ))^[m] (fun s ↦ w s * x s)) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    rw [temperedNablaDiff_def, mul_inv_cancel_left₀ (hw j hj)]
  rw [hcongr, grunwaldNabla_natCast_eq_iter_backwardDiff (n - m) hk,
    ← Function.iterate_add_apply, Nat.sub_add_cancel hmn]

/-- On all of `discreteRay (a + 1)`, composing `temperedRLNabla` of order `β` after
`temperedCaputoNabla` of order `n - β` (`1 ≤ m ≤ n`, `β ∈ (m - 1, m)`) equals
`temperedGrunwaldNabla` of order `m - 1` applied to `temperedNablaDiff (n - m + 1) w x`. -/
theorem temperedRLNabla_temperedCaputoNabla_sub_eq_grunwald {a β k : ℝ} {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) (hβ : β ∈ Set.Ioo ((m : ℝ) - 1) (m : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ r ∈ discreteRay (a + 1), w r ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedRLNabla a β w (temperedCaputoNabla a ((n : ℝ) - β) w x) k =
      temperedGrunwaldNabla a ((m - 1 : ℕ) : ℝ) w (temperedNablaDiff (n - m + 1) w x) k := by
  rcases sub_mem_Ioo_nat_sub_add_one hmn hβ with ⟨hp, hγ⟩
  rw [temperedRLNabla_temperedCaputoNabla_general hp hγ hm hβ hw hk]
  have hexp : β + ((n : ℝ) - β) - ((n - m + 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hmn, Nat.cast_sub hm, Nat.cast_one]; ring
  rw [hexp]

/-- Whenever `k ∈ discreteRay (a + m)` (in particular on `discreteRay (a + 1)` when `m = 1`),
composing `temperedRLNabla` of order `β` after `temperedCaputoNabla` of order `n - β` coincides
with `temperedNablaDiff n w x k`. -/
theorem temperedRLNabla_temperedCaputoNabla_sub {a β k : ℝ} {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) (hβ : β ∈ Set.Ioo ((m : ℝ) - 1) (m : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ r ∈ discreteRay (a + 1), w r ≠ 0) (hk : k ∈ discreteRay (a + (m : ℝ)))
    (x : ℝ → ℝ) :
    temperedRLNabla a β w (temperedCaputoNabla a ((n : ℝ) - β) w x) k =
      temperedNablaDiff n w x k := by
  have hk_pred : k ∈ discreteRay (a + ((m - 1 : ℕ) : ℝ) + 1) := by
    have hshift : a + ((m - 1 : ℕ) : ℝ) + 1 = a + (m : ℝ) := by
      rw [Nat.cast_sub hm, Nat.cast_one]; ring
    rwa [hshift]
  have hk1 : k ∈ discreteRay (a + 1) := by
    have hshift : a + ((m - 1 : ℕ) : ℝ) + 1 = (a + 1) + ((m - 1 : ℕ) : ℝ) := by ring
    rw [hshift] at hk_pred
    exact discreteRay_add_natCast_subset (a + 1) (m - 1) hk_pred
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk1
  rw [temperedRLNabla_temperedCaputoNabla_sub_eq_grunwald hm hmn hβ hw hk1,
    temperedGrunwaldNabla_def, temperedNablaDiff_def]
  congr 1
  have hcongr :
      grunwaldNabla a ((m - 1 : ℕ) : ℝ)
          (fun r ↦ w r * temperedNablaDiff (n - m + 1) w x r) k =
        grunwaldNabla a ((m - 1 : ℕ) : ℝ)
          ((backwardDiff (1 : ℝ))^[n - m + 1] (fun s ↦ w s * x s)) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    rw [temperedNablaDiff_def, mul_inv_cancel_left₀ (hw j hj)]
  rw [hcongr, grunwaldNabla_natCast_eq_iter_backwardDiff (m - 1) hk_pred,
    ← Function.iterate_add_apply, show m - 1 + (n - m + 1) = n by omega]

/-- Counterexample (`m = 1`, `n = 2`, `β = 1 / 2`, `a = 0`, `w = 1`, `k = 1`,
`x(t) = if t = -1 then 1 else 0`) showing that `temperedRLNabla 0 (2 - 1 / 2) w
(temperedCaputoNabla 0 (1 / 2) w x) 1 = 0 ≠ 1 = temperedNablaDiff 2 w x 1`. -/
theorem errata_mixed_rl_caputo_first_counterexample :
    let w : ℝ → ℝ := fun _ ↦ 1
    let x : ℝ → ℝ := fun t ↦ if t = -1 then 1 else 0
    1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ) ∧
      (∀ r ∈ discreteRay (0 + 1), w r ≠ 0) ∧ (1 : ℝ) ∈ discreteRay (0 + 1) ∧
      temperedRLNabla 0 (((2 : ℕ) : ℝ) - 1 / 2) w (temperedCaputoNabla 0 (1 / 2) w x) 1 ≠
        temperedNablaDiff 2 w x 1 := by
  intro w x
  have hβ : (1 / 2 : ℝ) ∈ Set.Ioo (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ) := by
    rw [Set.mem_Ioo]; norm_num
  have hw : ∀ r ∈ discreteRay (0 + 1), w r ≠ 0 := fun _ _ ↦ one_ne_zero
  have hk : (1 : ℝ) ∈ discreteRay (0 + 1) := ⟨0, by norm_num⟩
  refine ⟨le_refl 1, by omega, hβ, hw, hk, ?_⟩
  rw [temperedRLNabla_sub_temperedCaputoNabla_eq_grunwald (le_refl 1) (by omega) hβ hw hk]
  have hlhs : temperedGrunwaldNabla 0 ((2 - 1 : ℕ) : ℝ) w (temperedNablaDiff 1 w x) 1 = 0 := by
    rw [temperedGrunwaldNabla_def, show (1 : ℝ) = 0 + 1 + ((0 : ℕ) : ℝ) by norm_num,
      grunwaldNabla_add_one_add_natCast, Finset.sum_range_one]
    simp only [w, x, temperedNablaDiff_def, Function.iterate_one, backwardDiff_apply]; norm_num
  have hrhs : temperedNablaDiff 2 w x 1 = 1 := by
    simp only [w, x, temperedNablaDiff_def, Function.iterate_succ_apply',
      Function.iterate_zero_apply, backwardDiff_apply]; norm_num
  rw [hlhs, hrhs]; norm_num

/-- Counterexample (`m = 2`, `n = 2`, `β = 3 / 2`, `a = 0`, `w = 1`, `k = 1`,
`x(t) = if t = -1 then 1 else 0`) showing that `temperedRLNabla 0 (3 / 2) w
(temperedCaputoNabla 0 (2 - 3 / 2) w x) 1 = 0 ≠ 1 = temperedNablaDiff 2 w x 1`. -/
theorem errata_mixed_rl_caputo_second_counterexample :
    let w : ℝ → ℝ := fun _ ↦ 1
    let x : ℝ → ℝ := fun t ↦ if t = -1 then 1 else 0
    1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 2 ∧
      (3 / 2 : ℝ) ∈ Set.Ioo (((2 : ℕ) : ℝ) - 1) ((2 : ℕ) : ℝ) ∧
      (∀ r ∈ discreteRay (0 + 1), w r ≠ 0) ∧ (1 : ℝ) ∈ discreteRay (0 + 1) ∧
      temperedRLNabla 0 (3 / 2) w (temperedCaputoNabla 0 (((2 : ℕ) : ℝ) - 3 / 2) w x) 1 ≠
        temperedNablaDiff 2 w x 1 := by
  intro w x
  have hβ : (3 / 2 : ℝ) ∈ Set.Ioo (((2 : ℕ) : ℝ) - 1) ((2 : ℕ) : ℝ) := by
    rw [Set.mem_Ioo]; norm_num
  have hw : ∀ r ∈ discreteRay (0 + 1), w r ≠ 0 := fun _ _ ↦ one_ne_zero
  have hk : (1 : ℝ) ∈ discreteRay (0 + 1) := ⟨0, by norm_num⟩
  refine ⟨by omega, le_refl 2, hβ, hw, hk, ?_⟩
  rw [temperedRLNabla_temperedCaputoNabla_sub_eq_grunwald (by omega) (le_refl 2) hβ hw hk]
  have hlhs :
      temperedGrunwaldNabla 0 ((2 - 1 : ℕ) : ℝ) w (temperedNablaDiff (2 - 2 + 1) w x) 1 = 0 := by
    rw [temperedGrunwaldNabla_def, show (1 : ℝ) = 0 + 1 + ((0 : ℕ) : ℝ) by norm_num,
      grunwaldNabla_add_one_add_natCast, Finset.sum_range_one]
    simp only [w, x, temperedNablaDiff_def, Nat.sub_self, zero_add, Function.iterate_one,
      backwardDiff_apply]; norm_num
  have hrhs : temperedNablaDiff 2 w x 1 = 1 := by
    simp only [w, x, temperedNablaDiff_def, Function.iterate_succ_apply',
      Function.iterate_zero_apply, backwardDiff_apply]; norm_num
  rw [hlhs, hrhs]; norm_num

/-- Initial-instant Taylor representation of `x k` on `discreteRay (a + 1)` with fractional
Caputo `raySum` remainder (`1 ≤ n`, `α ∈ (n - 1, n)`). -/
theorem tempered_initial_taylor_caputo_raySum {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    x k =
      (∑ i ∈ Finset.range n,
        Real.risingPow (k - a) (i : ℝ) / (i.factorial : ℝ) *
          (w a / w k) * temperedNablaDiff i w x a) +
        raySum (a + 1) k (fun j ↦
          Real.risingPow (k - j + 1) (α - 1) / Real.Gamma α *
            (w j / w k) * temperedCaputoNabla a α w x j) := by
  have hrel := temperedGrunwaldNabla_neg_temperedCaputoNabla hn hα hw hwa hk x
  have hpos : 0 < α := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hα.1]
  have hgam : Real.Gamma (- -α) ≠ 0 := by rw [neg_neg]; exact (Real.Gamma_pos_of_pos hpos).ne'
  rw [temperedGrunwaldNabla_def, grunwaldNabla_eq_raySum_risingPow hgam hk,
    ← raySum_const_mul] at hrel
  have hray :
      raySum (a + 1) k (fun j ↦ (w k)⁻¹ * (Real.risingPow (k - j + 1) (- -α - 1) /
        Real.Gamma (- -α) * (w j * temperedCaputoNabla a α w x j))) =
      raySum (a + 1) k (fun j ↦ Real.risingPow (k - j + 1) (α - 1) / Real.Gamma α *
        (w j / w k) * temperedCaputoNabla a α w x j) :=
    raySum_congr fun _ _ _ ↦ by rw [neg_neg, div_eq_mul_inv]; ring
  rw [hray] at hrel; linarith

/-- Initial-instant Taylor representation of `x k` on `discreteRay (a + 1)` with integer-order
`raySum` remainder (`1 ≤ n`). -/
theorem tempered_initial_taylor_int_raySum {a k : ℝ} {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    x k =
      (∑ i ∈ Finset.range n,
        Real.risingPow (k - a) (i : ℝ) / (i.factorial : ℝ) *
          (w a / w k) * temperedNablaDiff i w x a) +
        raySum (a + 1) k (fun j ↦
          Real.risingPow (k - j + 1) ((n : ℝ) - 1) / Real.Gamma (n : ℝ) *
            (w j / w k) * temperedNablaDiff n w x j) := by
  let z : ℝ → ℝ := fun m ↦ w m * x m
  have htay := congrArg ((w k)⁻¹ * ·) (nablaTaylor_initial_grunwald n hk z)
  rw [inv_mul_cancel_left₀ (hw k hk), mul_add, Finset.mul_sum] at htay
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, hkm⟩
  have hgam_ka : Real.Gamma (k - a) ≠ 0 := by
    rw [show k - a = (m : ℝ) + 1 by linarith, Real.Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hgam_n : Real.Gamma (- -(n : ℝ)) ≠ 0 := by
    rw [neg_neg]; exact (Real.Gamma_pos_of_pos (by exact_mod_cast hn)).ne'
  rw [htay]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ascPochhammer_eval_eq_risingPow hgam_ka i, temperedNablaDiff_def, weight_ratio_mul hwa]
  · rw [grunwaldNabla_eq_raySum_risingPow hgam_n hk, ← raySum_const_mul]
    refine raySum_congr fun j hj _ ↦ ?_
    rw [neg_neg, temperedNablaDiff_def, weight_ratio_mul (hw j hj)]

/-- Higher-difference initial Taylor representation of `temperedNablaDiff m w x k` on
`discreteRay (a + 1)` when `m < n` and `α ∈ (n - 1, n)`, with fractional Caputo remainder of
order `α - m`. -/
theorem temperedNablaDiff_initial_taylor_caputo_raySum {a α k : ℝ} {m n : ℕ} (hmn : m < n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ}
    (hw : ∀ r ∈ discreteRay (a + 1), w r ≠ 0) (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedNablaDiff m w x k =
      (∑ i ∈ Finset.Ico m n,
        (ascPochhammer ℝ (i - m)).eval (k - a) / ((i - m).factorial : ℝ) *
          (w a / w k) * temperedNablaDiff i w x a) +
        raySum (a + 1) k (fun j ↦
          Real.risingPow (k - j + 1) (α - (m : ℝ) - 1) / Real.Gamma (α - (m : ℝ)) *
            (w j / w k) * temperedCaputoNabla a α w x j) := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  have hn : 1 ≤ n := by omega
  let z : ℝ → ℝ := fun r ↦ w r * x r
  rw [temperedNablaDiff_def]
  change (w k)⁻¹ * (backwardDiff (1 : ℝ))^[m] z k = _
  rw [nablaTaylor_initial_grunwald (n - m) hk ((backwardDiff (1 : ℝ))^[m] z),
    mul_add, Finset.mul_sum, sum_Ico_eq_sum_range_shift]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show m + s - m = s by omega, ← Function.iterate_add_apply, add_comm s m,
      temperedNablaDiff_def, weight_ratio_mul hwa]
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn.le]
    have hcomp :
        grunwaldNabla a (-((n - m : ℕ) : ℝ)) ((backwardDiff (1 : ℝ))^[n] z) k =
          grunwaldNabla a (-(α - (m : ℝ)))
            (fun j ↦ w j * temperedCaputoNabla a α w x j) k := by
      have hcongr :
          grunwaldNabla a (-(α - (m : ℝ)))
              (fun j ↦ w j * temperedCaputoNabla a α w x j) k =
            grunwaldNabla a (-(α - (m : ℝ)))
              (grunwaldNabla a (α - (n : ℝ)) ((backwardDiff (1 : ℝ))^[n] z)) k := by
        refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
        rw [temperedCaputoNabla_def, mul_inv_cancel_left₀ (hw j hj),
          nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff hn hα
            (discreteRay_succ_subset_discreteGrid a hj)]
      rw [hcongr, grunwaldNabla_comp hk_grid,
        show -(α - (m : ℝ)) + (α - (n : ℝ)) = -((n - m : ℕ) : ℝ) by rw [Nat.cast_sub hmn.le]; ring]
    have hpos : 0 < α - (m : ℝ) := by
      have hcast : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      push_cast at hcast; linarith [hα.1]
    have hgam : Real.Gamma (- -(α - (m : ℝ))) ≠ 0 := by
      rw [neg_neg]; exact (Real.Gamma_pos_of_pos hpos).ne'
    rw [hcomp, grunwaldNabla_eq_raySum_risingPow hgam hk, ← raySum_const_mul]
    exact raySum_congr fun _ _ _ ↦ by rw [neg_neg, div_eq_mul_inv]; ring

private lemma grunwaldNabla_natCast_eq_iter_backwardDiff_sub (n : ℕ) {a k : ℝ}
    (hk : k ∈ discreteRay (a + 1)) (z : ℝ → ℝ) :
    grunwaldNabla a (n : ℝ) z k =
      (backwardDiff (1 : ℝ))^[n] z k -
        if k < a + (n : ℝ) + 1 then
          ∑ i ∈ Finset.Icc (Nat.floor (k - a)) n,
            (-1 : ℝ) ^ i * (n.choose i : ℝ) * z (k - (i : ℝ))
        else 0 := by
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨r, rfl⟩
  rw [grunwaldNabla_add_one_add_natCast, backwardDiff_iter_eq_sum_range_ring]
  have hbd :
      (∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ j * (n.choose j : ℝ) * z (a + 1 + (r : ℝ) - (j : ℝ) * 1)) =
      ∑ i ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ i * (n.choose i : ℝ) * z (a + 1 + (r : ℝ) - (i : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [mul_one]
  have hgw :
      (∑ i ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ i * Ring.choose (n : ℝ) i * z (a + 1 + (r : ℝ) - (i : ℝ))) =
      ∑ i ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ i * (n.choose i : ℝ) * z (a + 1 + (r : ℝ) - (i : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [Ring.choose_natCast]
  rw [hbd, hgw]
  split_ifs with hlt
  · have hrn : r < n := by exact_mod_cast (show (r : ℝ) < (n : ℝ) by linarith)
    have hfloor : Nat.floor (a + 1 + (r : ℝ) - a) = r + 1 := by
      rw [show a + 1 + (r : ℝ) - a = ((r + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    rw [hfloor, sum_range_split_Icc (by omega : r + 1 ≤ n + 1)]; ring
  · rw [sub_zero]
    have hnr : n ≤ r := by exact_mod_cast (show (n : ℝ) ≤ (r : ℝ) by linarith)
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
    simp only [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega : n < i)]; simp

/-- `w`-tempered integer-order truncation relation on `discreteRay (a + 1)`:
`temperedGrunwaldNabla a n w x k` equals `temperedNablaDiff n w x k` minus the weighted boundary
tail over `i ∈ [⌊k - a⌋₊, n]` whenever `k < a + n + 1` and `w k ≠ 0`. -/
theorem temperedGrunwaldNabla_natCast_eq_temperedNablaDiff_sub (n : ℕ) {a k : ℝ} {w : ℝ → ℝ}
    (hwk : w k ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedGrunwaldNabla a (n : ℝ) w x k =
      temperedNablaDiff n w x k -
        if k < a + (n : ℝ) + 1 then
          ∑ i ∈ Finset.Icc (Nat.floor (k - a)) n,
            (-1 : ℝ) ^ i * (n.choose i : ℝ) * (w (k - (i : ℝ)) / w k) * x (k - (i : ℝ))
        else 0 := by
  apply mul_left_cancel₀ hwk
  rw [temperedGrunwaldNabla_def, mul_sub, temperedNablaDiff_def, mul_inv_cancel_left₀ hwk,
    mul_inv_cancel_left₀ hwk, grunwaldNabla_natCast_eq_iter_backwardDiff_sub n hk]
  congr 1
  split_ifs
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw_div : w k * (w (k - (i : ℝ)) / w k) = w (k - (i : ℝ)) := mul_div_cancel₀ _ hwk
    linear_combination (-1 : ℝ) ^ i * (n.choose i : ℝ) * x (k - (i : ℝ)) * hw_div.symm
  · ring

/-- Counterexample (`a = 0`, `n = 1`, `k = 1`, `w = 1`, `x(0) = 1`, `x(1) = 0`) showing that
neither the cutoff `k < a + n` nor a `+` sign before the truncation tail agrees with
`temperedGrunwaldNabla 0 1 w x 1`. -/
theorem errata_eq3_16_sign_and_cutoff_counterexample :
    let w : ℝ → ℝ := fun _ ↦ 1
    let x : ℝ → ℝ := fun t ↦ if t = 0 then 1 else 0
    1 ≤ (1 : ℕ) ∧ (1 : ℝ) ∈ discreteRay (0 + 1) ∧ w 1 ≠ 0 ∧
      temperedGrunwaldNabla 0 ((1 : ℕ) : ℝ) w x 1 ≠
        temperedNablaDiff 1 w x 1 +
          (if (1 : ℝ) < 0 + ((1 : ℕ) : ℝ) then
            ∑ i ∈ Finset.Icc (Nat.floor ((1 : ℝ) - 0)) 1,
              (-1 : ℝ) ^ i * ((1 : ℕ).choose i : ℝ) * (w (1 - (i : ℝ)) / w 1) * x (1 - (i : ℝ))
          else 0) ∧
      temperedGrunwaldNabla 0 ((1 : ℕ) : ℝ) w x 1 ≠
        temperedNablaDiff 1 w x 1 +
          (if (1 : ℝ) < 0 + ((1 : ℕ) : ℝ) + 1 then
            ∑ i ∈ Finset.Icc (Nat.floor ((1 : ℝ) - 0)) 1,
              (-1 : ℝ) ^ i * ((1 : ℕ).choose i : ℝ) * (w (1 - (i : ℝ)) / w 1) * x (1 - (i : ℝ))
          else 0) := by
  intro w x
  have hlhs : temperedGrunwaldNabla 0 ((1 : ℕ) : ℝ) w x 1 = 0 := by
    rw [temperedGrunwaldNabla_def, show (1 : ℝ) = 0 + 1 + ((0 : ℕ) : ℝ) by norm_num,
      grunwaldNabla_add_one_add_natCast, Finset.sum_range_one]
    simp [w, x]
  have hdiff : temperedNablaDiff 1 w x 1 = -1 := by
    simp only [w, x, temperedNablaDiff_def, Function.iterate_one, backwardDiff_apply]; norm_num
  refine ⟨le_refl 1, ⟨0, by norm_num⟩, one_ne_zero, ?_, ?_⟩
  · rw [hlhs, hdiff]; norm_num
  · rw [hlhs, hdiff, show Nat.floor ((1 : ℝ) - 0) = 1 by norm_num]
    simp only [Finset.Icc_self, Finset.sum_singleton, w, x]; norm_num

/-! ### Untempered initial-instant nabla Taylor formula -/

private lemma grunwaldNabla_neg_succ_eq_raySum_ascPochhammer (K : ℕ) {a k : ℝ}
    (hk : k ∈ discreteRay a) (y : ℝ → ℝ) :
    grunwaldNabla a (-((K + 1 : ℕ) : ℝ)) y k =
      raySum (a + 1) k
        (fun j ↦ (ascPochhammer ℝ K).eval (k - j + 1) / (K.factorial : ℝ) * y j) := by
  rcases (mem_discreteRay_iff a k).mp hk with ⟨m, rfl⟩
  cases m with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    rw [grunwaldNabla_of_le (le_refl a), raySum_of_lt (by linarith)]
  | succ r =>
    have hk' : a + ((r + 1 : ℕ) : ℝ) ∈ discreteRay (a + 1) := ⟨r, by push_cast; ring⟩
    have hcastK : - -((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    have hgam : Real.Gamma (- -((K + 1 : ℕ) : ℝ)) ≠ 0 := by
      rw [hcastK, Real.Gamma_nat_eq_factorial]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
    rw [grunwaldNabla_eq_raySum_risingPow hgam hk']
    refine raySum_congr fun j hj hj_le ↦ ?_
    rcases (mem_discreteRay_iff (a + 1) j).mp hj with ⟨s, rfl⟩
    have hsr : s ≤ r := by
      exact_mod_cast (show (s : ℝ) ≤ (r : ℝ) by push_cast at hj_le; linarith)
    have hgam_arg : Real.Gamma (a + ((r + 1 : ℕ) : ℝ) - (a + 1 + (s : ℝ)) + 1) ≠ 0 := by
      rw [show a + ((r + 1 : ℕ) : ℝ) - (a + 1 + (s : ℝ)) + 1 = ((r - s : ℕ) : ℝ) + 1 by
        rw [Nat.cast_sub hsr]; push_cast; ring, Real.Gamma_nat_eq_factorial]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - s))
    rw [show - -((K + 1 : ℕ) : ℝ) - 1 = (K : ℝ) by push_cast; ring, hcastK,
      Real.Gamma_nat_eq_factorial, ascPochhammer_eval_eq_risingPow hgam_arg K]

/-- Untempered finite nabla Taylor formula expanded at the initial instant `a` for every
`k ∈ discreteRay a` and truncation order `K : ℕ`. -/
theorem nablaTaylor_initial_ray (K : ℕ) {a k : ℝ} (hk : k ∈ discreteRay a) (x : ℝ → ℝ) :
    x k =
      (∑ i ∈ Finset.range (K + 1),
        (ascPochhammer ℝ i).eval (k - a) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] x a) +
        raySum (a + 1) k (fun j ↦
          (ascPochhammer ℝ K).eval (k - j + 1) / (K.factorial : ℝ) *
            (backwardDiff (1 : ℝ))^[K + 1] x j) := by
  rw [nablaTaylor_initial_grunwald_succ K hk x,
    grunwaldNabla_neg_succ_eq_raySum_ascPochhammer K hk]

/-- Untempered finite nabla Taylor formula expanded at the initial instant `a` for every
`k ∈ discreteInterval a b` and truncation order `K : ℕ`. -/
theorem nablaTaylor_initial_formula (K : ℕ) {a b k : ℝ} (hk : k ∈ discreteInterval a b)
    (x : ℝ → ℝ) :
    x k =
      (∑ i ∈ Finset.range (K + 1),
        (ascPochhammer ℝ i).eval (k - a) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] x a) +
        raySum (a + 1) k (fun j ↦
          (ascPochhammer ℝ K).eval (k - j + 1) / (K.factorial : ℝ) *
            (backwardDiff (1 : ℝ))^[K + 1] x j) :=
  nablaTaylor_initial_ray K (mem_discreteInterval_iff.mp hk).1 x

/-! ### Initial-instant nabla Taylor formulas for tempered operators -/

/-- Initial-instant nabla Taylor expansion of `temperedNablaDiff n w x k` on
`discreteRay (a + 1)` for `n ≤ K`, with factorial remainder denominator `(K - n)!`. -/
theorem temperedNablaDiff_initial_taylor {a k : ℝ} {n K : ℕ} (hnK : n ≤ K) {w : ℝ → ℝ}
    (hwa : w a ≠ 0) (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedNablaDiff n w x k =
      (∑ i ∈ Finset.Icc n K,
        (ascPochhammer ℝ (i - n)).eval (k - a) / ((i - n).factorial : ℝ) *
          (w a / w k) * temperedNablaDiff i w x a) +
        raySum (a + 1) k (fun j ↦
          (ascPochhammer ℝ (K - n)).eval (k - j + 1) / ((K - n).factorial : ℝ) *
            (w j / w k) * temperedNablaDiff (K + 1) w x j) := by
  let z : ℝ → ℝ := fun m ↦ w m * x m
  rw [temperedNablaDiff_def]
  change (w k)⁻¹ * (backwardDiff (1 : ℝ))^[n] z k = _
  rw [nablaTaylor_initial_ray (K - n) (discreteRay_add_one_subset a hk)
    ((backwardDiff (1 : ℝ))^[n] z), mul_add, Finset.mul_sum, sum_Icc_eq_sum_range_shift hnK]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show n + s - n = s by omega, ← Function.iterate_add_apply, add_comm s n,
      temperedNablaDiff_def, weight_ratio_mul hwa]
  · rw [← Function.iterate_add_apply, show K - n + 1 + n = K + 1 by omega, ← raySum_const_mul]
    refine raySum_congr fun j hj _ ↦ ?_
    rw [temperedNablaDiff_def, weight_ratio_mul (hw j hj)]

/-- Counterexample (`a = 0`, `n = 1`, `K = 3`, `w = 1`, `k = 1`, `x(t) = if t = 1 then 1 else 0`)
showing that replacing `(K - n)!` by `Real.Gamma ((K - n).factorial)` in the remainder of the
`temperedNablaDiff` initial Taylor formula yields `2` rather than `1`. -/
theorem errata_theorem3_7_eq3_36_gamma_factorial_counterexample :
    let w : ℝ → ℝ := fun _ ↦ 1
    let x : ℝ → ℝ := fun t ↦ if t = 1 then 1 else 0
    1 ≤ (1 : ℕ) ∧ (1 : ℕ) < 3 ∧ w 0 ≠ 0 ∧ (∀ m ∈ discreteRay (0 + 1), w m ≠ 0) ∧
      (1 : ℝ) ∈ discreteRay (0 + 1) ∧
      temperedNablaDiff 1 w x 1 ≠
        (∑ i ∈ Finset.Icc 1 3,
          (ascPochhammer ℝ (i - 1)).eval ((1 : ℝ) - 0) / (((i - 1).factorial : ℝ)) *
            (w 0 / w 1) * temperedNablaDiff i w x 0) +
          raySum (0 + 1) 1 (fun j ↦
            (ascPochhammer ℝ (3 - 1)).eval ((1 : ℝ) - j + 1) /
              Real.Gamma (((3 - 1).factorial : ℝ)) *
              (w j / w 1) * temperedNablaDiff (3 + 1) w x j) := by
  intro w x
  refine ⟨le_refl 1, by omega, one_ne_zero, fun _ _ ↦ one_ne_zero, ⟨0, by norm_num⟩, ?_⟩
  have hz0 : ∀ i : ℕ, temperedNablaDiff i w x 0 = 0 := by
    intro i
    rw [temperedNablaDiff_def, backwardDiff_iter_eq_sum_range_ring]
    simp only [w, one_mul, inv_one]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hx0 : x ((0 : ℝ) - (j : ℝ) * 1) = 0 := by
      simp only [x, ite_eq_right_iff]
      intro h; linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [hx0, mul_zero]
  have hsum0 :
      (∑ i ∈ Finset.Icc 1 3,
        (ascPochhammer ℝ (i - 1)).eval ((1 : ℝ) - 0) / (((i - 1).factorial : ℝ)) *
          (w 0 / w 1) * temperedNablaDiff i w x 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hz0 i, mul_zero]
  have hlhs : temperedNablaDiff 1 w x 1 = 1 := by
    simp only [w, x, temperedNablaDiff_def, Function.iterate_one, backwardDiff_apply]; norm_num
  have hd4 : temperedNablaDiff 4 w x 1 = 1 := by
    rw [temperedNablaDiff_def, backwardDiff_iter_eq_sum_range_ring]
    simp only [w, one_mul, inv_one]
    rw [Finset.sum_range_succ']
    have htail :
        (∑ k ∈ Finset.range 4, (-1 : ℝ) ^ (k + 1) * ((4 : ℕ).choose (k + 1) : ℝ) *
          x ((1 : ℝ) - ((k + 1 : ℕ) : ℝ) * 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hx0 : x ((1 : ℝ) - ((k + 1 : ℕ) : ℝ) * 1) = 0 := by
        simp only [x, ite_eq_right_iff]
        intro h; push_cast at h; linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [hx0, mul_zero]
    rw [htail]; simp [x]
  have hgam2 : Real.Gamma (((3 - 1 : ℕ).factorial : ℝ)) = 1 := by
    rw [show ((3 - 1 : ℕ).factorial : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]; norm_num
  have hp2 : (ascPochhammer ℝ 2).eval (1 : ℝ) = 2 := by
    rw [ascPochhammer_succ_right, ascPochhammer_one, eval_mul, eval_add, eval_X, eval_natCast]
    norm_num
  rw [hlhs, hsum0, zero_add, show (0 + 1 : ℝ) = 1 by ring, raySum_self, hgam2,
    show 3 - 1 = 2 from rfl, show 3 + 1 = 4 from rfl, show (1 : ℝ) - 1 + 1 = 1 by ring, hp2, hd4]
  simp only [w]; norm_num

/-- Initial-instant nabla Taylor expansion of `temperedGrunwaldNabla a α w x k` on
`discreteRay (a + 1)` for `α ∉ posInts` and truncation order `K : ℕ`. -/
theorem temperedGrunwaldNabla_initial_taylor {a α k : ℝ} (hα : α ∉ posInts) (K : ℕ) {w : ℝ → ℝ}
    (hwa : w a ≠ 0) (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedGrunwaldNabla a α w x k =
      (∑ i ∈ Finset.range (K + 1),
        Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
          (w a / w k) * temperedNablaDiff i w x a) +
        raySum (a + 1) k (fun j ↦
          Real.risingPow (k - j + 1) ((K : ℝ) - α) / Real.Gamma ((K : ℝ) - α + 1) *
            (w j / w k) * temperedNablaDiff (K + 1) w x j) := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  let z : ℝ → ℝ := fun m ↦ w m * x m
  have htay :
      grunwaldNabla a α z k =
        grunwaldNabla a α
          (fun j ↦ (∑ i ∈ Finset.range (K + 1),
            (ascPochhammer ℝ i).eval (j - a) / (i.factorial : ℝ) *
              (backwardDiff (1 : ℝ))^[i] z a) +
            grunwaldNabla a (-((K + 1 : ℕ) : ℝ)) ((backwardDiff (1 : ℝ))^[K + 1] z) j) k :=
    grunwaldNabla_congr hk_grid fun j hj _ ↦ nablaTaylor_initial_grunwald (K + 1) hj z
  rw [temperedGrunwaldNabla_def]
  change (w k)⁻¹ * grunwaldNabla a α z k = _
  rw [htay, grunwaldNabla_add, grunwaldNabla_finset_sum, grunwaldNabla_comp hk_grid, mul_add,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul :
        (fun j ↦ (ascPochhammer ℝ i).eval (j - a) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] z a) =
        fun j ↦ (backwardDiff (1 : ℝ))^[i] z a *
          ((ascPochhammer ℝ i).eval (j - a) / (i.factorial : ℝ)) := by ext j; ring
    rw [hmul, grunwaldNabla_const_mul,
      grunwaldNabla_ascPochhammer_div_factorial hk i
        (gamma_sub_add_one_ne_zero_of_notMem_posInts hα i),
      mul_comm ((backwardDiff (1 : ℝ))^[i] z a), temperedNablaDiff_def, weight_ratio_mul hwa]
  · have hexp : -(α + -((K + 1 : ℕ) : ℝ)) = (K : ℝ) - α + 1 := by push_cast; ring
    have hgamK : Real.Gamma (-(α + -((K + 1 : ℕ) : ℝ))) ≠ 0 := by
      rw [hexp]; exact gamma_sub_add_one_ne_zero_of_notMem_posInts hα K
    rw [grunwaldNabla_eq_raySum_risingPow hgamK hk, ← raySum_const_mul]
    refine raySum_congr fun j hj _ ↦ ?_
    rw [show -(α + -((K + 1 : ℕ) : ℝ)) - 1 = (K : ℝ) - α by push_cast; ring, hexp,
      temperedNablaDiff_def, weight_ratio_mul (hw j hj)]

/-- Initial-instant nabla Taylor expansion of `temperedRLNabla a α w x k` on
`discreteRay (a + 1)` for `1 ≤ n`, `α ∈ (n - 1, n)`, and truncation order `K : ℕ`. -/
theorem temperedRLNabla_initial_taylor {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (K : ℕ) {w : ℝ → ℝ}
    (hwa : w a ≠ 0) (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedRLNabla a α w x k =
      (∑ i ∈ Finset.range (K + 1),
        Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
          (w a / w k) * temperedNablaDiff i w x a) +
        raySum (a + 1) k (fun j ↦
          Real.risingPow (k - j + 1) ((K : ℝ) - α) / Real.Gamma ((K : ℝ) - α + 1) *
            (w j / w k) * temperedNablaDiff (K + 1) w x j) := by
  rw [temperedRLNabla_eq_temperedGrunwaldNabla hn hα hk]
  exact temperedGrunwaldNabla_initial_taylor (notMem_posInts_of_mem_Ioo hα) K hwa hw hk x

/-- Initial-instant nabla Taylor expansion of `temperedCaputoNabla a α w x k` on
`discreteRay (a + 1)` for `1 ≤ n`, `n ≤ K`, and `α ∈ (n - 1, n)`. -/
theorem temperedCaputoNabla_initial_taylor {a α k : ℝ} {n K : ℕ} (hn : 1 ≤ n) (hnK : n ≤ K)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ}
    (hwa : w a ≠ 0) (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedCaputoNabla a α w x k =
      (∑ i ∈ Finset.Icc n K,
        Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
          (w a / w k) * temperedNablaDiff i w x a) +
        raySum (a + 1) k (fun j ↦
          Real.risingPow (k - j + 1) ((K : ℝ) - α) / Real.Gamma ((K : ℝ) - α + 1) *
            (w j / w k) * temperedNablaDiff (K + 1) w x j) := by
  have hrl := temperedRLNabla_initial_taylor hn hα K hwa hw hk x
  rw [temperedRLNabla_eq_temperedCaputoNabla_add hn hα hwa hk,
    sum_range_split_Icc (by omega : n ≤ K + 1)] at hrl
  linarith

/-- Combined initial-instant nabla Taylor formulas across `temperedNablaDiff`,
`temperedGrunwaldNabla`, `temperedRLNabla`, and `temperedCaputoNabla` for `1 ≤ n < K` and
`α ∈ (n - 1, n)`. -/
theorem tempered_initial_taylor_formulas {a α k : ℝ} {n K : ℕ} (hn : 1 ≤ n) (hnK : n < K)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w : ℝ → ℝ}
    (hwa : w a ≠ 0) (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    temperedNablaDiff n w x k =
      (∑ i ∈ Finset.Icc n K,
        (ascPochhammer ℝ (i - n)).eval (k - a) / ((i - n).factorial : ℝ) *
          (w a / w k) * temperedNablaDiff i w x a) +
        raySum (a + 1) k (fun j ↦
          (ascPochhammer ℝ (K - n)).eval (k - j + 1) / ((K - n).factorial : ℝ) *
            (w j / w k) * temperedNablaDiff (K + 1) w x j) ∧
    temperedGrunwaldNabla a α w x k =
      (∑ i ∈ Finset.range (K + 1),
        Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
          (w a / w k) * temperedNablaDiff i w x a) +
        raySum (a + 1) k (fun j ↦
          Real.risingPow (k - j + 1) ((K : ℝ) - α) / Real.Gamma ((K : ℝ) - α + 1) *
            (w j / w k) * temperedNablaDiff (K + 1) w x j) ∧
    temperedRLNabla a α w x k =
      (∑ i ∈ Finset.range (K + 1),
        Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
          (w a / w k) * temperedNablaDiff i w x a) +
        raySum (a + 1) k (fun j ↦
          Real.risingPow (k - j + 1) ((K : ℝ) - α) / Real.Gamma ((K : ℝ) - α + 1) *
            (w j / w k) * temperedNablaDiff (K + 1) w x j) ∧
    temperedCaputoNabla a α w x k =
      (∑ i ∈ Finset.Icc n K,
        Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
          (w a / w k) * temperedNablaDiff i w x a) +
        raySum (a + 1) k (fun j ↦
          Real.risingPow (k - j + 1) ((K : ℝ) - α) / Real.Gamma ((K : ℝ) - α + 1) *
            (w j / w k) * temperedNablaDiff (K + 1) w x j) :=
  ⟨temperedNablaDiff_initial_taylor hnK.le hwa hw hk x,
    temperedGrunwaldNabla_initial_taylor (notMem_posInts_of_mem_Ioo hα) K hwa hw hk x,
    temperedRLNabla_initial_taylor hn hα K hwa hw hk x,
    temperedCaputoNabla_initial_taylor hn hnK.le hα hwa hw hk x⟩

/-! ### Infinite nabla Taylor series at the initial instant -/

private lemma eval_ascPochhammer_neg (x : ℝ) (i : ℕ) :
    (ascPochhammer ℝ i).eval (-x) = (-1 : ℝ) ^ i * (descPochhammer ℝ i).eval x := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [ascPochhammer_succ_right, descPochhammer_succ_right, eval_mul, eval_add,
      eval_sub, eval_X, eval_natCast, ih, pow_succ]
    ring

private lemma eval_ascPochhammer_neg_nat_div_fact (r i : ℕ) :
    (ascPochhammer ℝ i).eval (-(r : ℝ)) / (i.factorial : ℝ) =
      (-1 : ℝ) ^ i * (r.choose i : ℝ) := by
  rw [eval_ascPochhammer_neg, mul_div_assoc,
    ← ringChoose_eq_eval_descPochhammer_div_factorial, Ring.choose_natCast]

private lemma sum_alternating_choose_backwardDiff (r : ℕ) (a : ℝ) (z : ℝ → ℝ) :
    (∑ i ∈ Finset.range (r + 1),
      (-1 : ℝ) ^ i * (r.choose i : ℝ) * (backwardDiff (1 : ℝ))^[i] z a) =
      z (a - (r : ℝ)) := by
  induction r generalizing z with
  | zero => simp
  | succ r ih =>
    have ih1 := ih z
    have ih2 := ih (backwardDiff (1 : ℝ) z)
    rw [backwardDiff_apply, show a - (r : ℝ) - 1 = a - ((r + 1 : ℕ) : ℝ) by push_cast; ring] at ih2
    rw [Finset.sum_range_succ']
    have hsplit :
        (∑ k ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ (k + 1) * ((r + 1).choose (k + 1) : ℝ) *
            (backwardDiff (1 : ℝ))^[k + 1] z a) =
        (∑ k ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ (k + 1) * (r.choose (k + 1) : ℝ) * (backwardDiff (1 : ℝ))^[k + 1] z a) +
        ∑ k ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ (k + 1) * (r.choose k : ℝ) * (backwardDiff (1 : ℝ))^[k + 1] z a := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    have hfirst :
        (-1 : ℝ) ^ 0 * ((r + 1).choose 0 : ℝ) * (backwardDiff (1 : ℝ))^[0] z a +
          (∑ k ∈ Finset.range (r + 1),
            (-1 : ℝ) ^ (k + 1) * (r.choose (k + 1) : ℝ) *
              (backwardDiff (1 : ℝ))^[k + 1] z a) = z (a - (r : ℝ)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      rw [← ih1, Finset.sum_range_succ']; simp [add_comm]
    have hsecond :
        (∑ k ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ (k + 1) * (r.choose k : ℝ) * (backwardDiff (1 : ℝ))^[k + 1] z a) =
          -(z (a - (r : ℝ)) - z (a - ((r + 1 : ℕ) : ℝ))) := by
      rw [← ih2, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ, Function.iterate_succ_apply]; ring
    linarith [hsplit, hfirst, hsecond]

/-- If `HasNablaTaylorSeriesAt a z` holds, then the nabla Taylor series at `a` converges to `z j`
at every point `j ∈ discreteGrid a` (extending convergence from `discreteRay a` to past grid
points `a - r` via finite binomial termination). -/
theorem hasSum_nablaTaylor_of_mem_discreteGrid {a j : ℝ} {z : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a z) (hj : j ∈ discreteGrid a) :
    HasSum
      (fun i : ℕ ↦
        (ascPochhammer ℝ i).eval (j - a) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] z a)
      (z j) := by
  rcases mem_discreteGrid_iff.mp hj with ⟨m, rfl⟩
  by_cases hm : 0 ≤ m
  · have hmem : a + (m : ℝ) ∈ discreteRay a :=
      ⟨m.toNat, by
        dsimp only
        rw [show ((m.toNat : ℕ) : ℝ) = (m : ℝ) from mod_cast Int.toNat_of_nonneg hm]⟩
    exact (hasNablaTaylorSeriesAt_iff a z).mp hz _ hmem
  · push Not at hm
    let r : ℕ := (-m).toNat
    have hr : (m : ℝ) = -(r : ℝ) := by
      have hm' : ((r : ℕ) : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have hcast : (r : ℝ) = -(m : ℝ) := by exact_mod_cast hm'
      linarith
    rw [show a + (m : ℝ) - a = -(r : ℝ) by linarith, show a + (m : ℝ) = a - (r : ℝ) by linarith,
      ← sum_alternating_choose_backwardDiff r a z]
    have hfun :
        (fun i : ℕ ↦ (ascPochhammer ℝ i).eval (-(r : ℝ)) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] z a) =
        fun i : ℕ ↦ (-1 : ℝ) ^ i * (r.choose i : ℝ) * (backwardDiff (1 : ℝ))^[i] z a := by
      ext i; rw [eval_ascPochhammer_neg_nat_div_fact]
    rw [hfun]
    refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
    simp only [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega : r < i)]; simp

private lemma backwardDiff_taylorMonomial (a : ℝ) (s : ℕ) :
    backwardDiff (1 : ℝ)
        (fun j ↦ (ascPochhammer ℝ (s + 1)).eval (j - a) / ((s + 1).factorial : ℝ)) =
      fun j ↦ (ascPochhammer ℝ s).eval (j - a) / (s.factorial : ℝ) := by
  ext j
  have hright :
      (ascPochhammer ℝ (s + 1)).eval (j - a) =
        (ascPochhammer ℝ s).eval (j - a) * (j - a + (s : ℝ)) := by
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
  have hleft :
      (ascPochhammer ℝ (s + 1)).eval (j - 1 - a) =
        (j - 1 - a) * (ascPochhammer ℝ s).eval (j - a) := by
    rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
      show j - 1 - a + 1 = j - a by ring]
  rw [backwardDiff_apply, hright, hleft, Nat.factorial_succ, Nat.cast_mul,
    show ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 by push_cast; ring]
  have hs_ne : ((s : ℝ) + 1) ≠ 0 := by positivity
  calc
    (ascPochhammer ℝ s).eval (j - a) * (j - a + (s : ℝ)) / (((s : ℝ) + 1) * (s.factorial : ℝ)) -
      (j - 1 - a) * (ascPochhammer ℝ s).eval (j - a) / (((s : ℝ) + 1) * (s.factorial : ℝ)) =
      (((s : ℝ) + 1) * (ascPochhammer ℝ s).eval (j - a)) /
        (((s : ℝ) + 1) * (s.factorial : ℝ)) := by ring
    _ = (ascPochhammer ℝ s).eval (j - a) / (s.factorial : ℝ) := mul_div_mul_left _ _ hs_ne

private lemma iter_backwardDiff_taylorMonomial_eq_zero {i n : ℕ} (hi : i < n) (a : ℝ) :
    (backwardDiff (1 : ℝ))^[n]
        (fun j ↦ (ascPochhammer ℝ i).eval (j - a) / (i.factorial : ℝ)) = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [Function.iterate_succ_apply,
        show (fun j : ℝ ↦ (ascPochhammer ℝ 0).eval (j - a) / ((0 : ℕ).factorial : ℝ)) =
          fun _ ↦ (1 : ℝ) by ext; simp,
        backwardDiff_const, backwardDiff_iter_zero]
    | succ s =>
      rw [Function.iterate_succ_apply, backwardDiff_taylorMonomial]
      exact ih (by omega)

private lemma iter_backwardDiff_taylorMonomial_add (s n : ℕ) (a : ℝ) :
    (backwardDiff (1 : ℝ))^[n]
        (fun j ↦ (ascPochhammer ℝ (s + n)).eval (j - a) / ((s + n).factorial : ℝ)) =
      fun j ↦ (ascPochhammer ℝ s).eval (j - a) / (s.factorial : ℝ) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [show s + (n + 1) = (s + 1) + n by omega, Function.iterate_succ_apply', ih (s + 1),
      backwardDiff_taylorMonomial]

/-- Infinite initial-instant nabla Taylor `HasSum` expansion for `temperedNablaDiff n w x k` on
`discreteRay (a + 1)` whenever `w * x` has a nabla Taylor series at `a` and `w a ≠ 0`. -/
theorem hasSum_temperedNablaDiff (n : ℕ) {a k : ℝ} {w x : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a (fun m ↦ w m * x m)) (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) :
    HasSum
      (fun s : ℕ ↦
        (ascPochhammer ℝ s).eval (k - a) / (s.factorial : ℝ) *
          (w a / w k) * temperedNablaDiff (s + n) w x a)
      (temperedNablaDiff n w x k) := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  let z : ℝ → ℝ := fun m ↦ w m * x m
  let P : ℕ → ℝ → ℝ := fun i j ↦ (ascPochhammer ℝ i).eval (j - a) / (i.factorial : ℝ)
  have hfin :
      HasSum
        (fun i : ℕ ↦ ∑ r ∈ Finset.range (n + 1), (-1 : ℝ) ^ r * (n.choose r : ℝ) *
          (P i (k - (r : ℝ) * 1) * (backwardDiff (1 : ℝ))^[i] z a))
        (∑ r ∈ Finset.range (n + 1), (-1 : ℝ) ^ r * (n.choose r : ℝ) * z (k - (r : ℝ) * 1)) :=
    hasSum_sum fun r _ ↦ (hasSum_nablaTaylor_of_mem_discreteGrid hz
      (by simpa using sub_natCast_mem_discreteGrid hk_grid r)).mul_left _
  rw [← backwardDiff_iter_eq_sum_range_ring] at hfin
  have hterm :
      (fun i : ℕ ↦ ∑ r ∈ Finset.range (n + 1), (-1 : ℝ) ^ r * (n.choose r : ℝ) *
        (P i (k - (r : ℝ) * 1) * (backwardDiff (1 : ℝ))^[i] z a)) =
      fun i : ℕ ↦ (backwardDiff (1 : ℝ))^[n] (P i) k * (backwardDiff (1 : ℝ))^[i] z a := by
    ext i
    rw [backwardDiff_iter_eq_sum_range_ring 1 (P i) n k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hterm] at hfin
  have hmul := hfin.mul_left (w k)⁻¹
  rw [← temperedNablaDiff_def] at hmul
  have hzero :
      (∑ i ∈ Finset.range n,
        (w k)⁻¹ * ((backwardDiff (1 : ℝ))^[n] (P i) k * (backwardDiff (1 : ℝ))^[i] z a)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [iter_backwardDiff_taylorMonomial_eq_zero (Finset.mem_range.mp hi) a]; simp
  have hshift :
      HasSum (fun s : ℕ ↦ (w k)⁻¹ *
        ((backwardDiff (1 : ℝ))^[n] (P (s + n)) k * (backwardDiff (1 : ℝ))^[s + n] z a))
        (temperedNablaDiff n w x k) := by
    simpa only [hzero, sub_zero] using (hasSum_nat_add_iff' n).mpr hmul
  refine hshift.congr_fun fun s ↦ ?_
  dsimp only [P]
  rw [iter_backwardDiff_taylorMonomial_add s n a, temperedNablaDiff_def, ← weight_ratio_mul hwa]

/-- `tsum` form of the infinite initial-instant nabla Taylor series for
`temperedNablaDiff n w x k` on `discreteRay (a + 1)`. -/
theorem temperedNablaDiff_eq_tsum (n : ℕ) {a k : ℝ} {w x : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a (fun m ↦ w m * x m)) (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) :
    temperedNablaDiff n w x k =
      ∑' s : ℕ, (ascPochhammer ℝ s).eval (k - a) / (s.factorial : ℝ) *
        (w a / w k) * temperedNablaDiff (s + n) w x a :=
  (hasSum_temperedNablaDiff n hz hwa hk).tsum_eq.symm

/-- Infinite initial-instant nabla Taylor `HasSum` expansion for `temperedGrunwaldNabla a α w x k`
on `discreteRay (a + 1)` whenever `α ∉ posInts`, `w * x` has a nabla Taylor series at `a`, and
`w a ≠ 0`. -/
theorem hasSum_temperedGrunwaldNabla {a α k : ℝ} (hα : α ∉ posInts) {w x : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a (fun m ↦ w m * x m)) (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) :
    HasSum
      (fun i : ℕ ↦
        Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
          (w a / w k) * temperedNablaDiff i w x a)
      (temperedGrunwaldNabla a α w x k) := by
  let z : ℝ → ℝ := fun m ↦ w m * x m
  let P : ℕ → ℝ → ℝ := fun i j ↦ (ascPochhammer ℝ i).eval (j - a) / (i.factorial : ℝ)
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  have hk' : a + 1 + (m : ℝ) ∈ discreteRay (a + 1) := ⟨m, rfl⟩
  have hk_grid : a + 1 + (m : ℝ) ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk'
  have hfin :
      HasSum
        (fun i : ℕ ↦ ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * Ring.choose α r *
          (P i (a + 1 + (m : ℝ) - (r : ℝ)) * (backwardDiff (1 : ℝ))^[i] z a))
        (∑ r ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ r * Ring.choose α r * z (a + 1 + (m : ℝ) - (r : ℝ))) :=
    hasSum_sum fun r _ ↦ (hasSum_nablaTaylor_of_mem_discreteGrid hz
      (sub_natCast_mem_discreteGrid hk_grid r)).mul_left _
  rw [← grunwaldNabla_add_one_add_natCast] at hfin
  have hterm :
      (fun i : ℕ ↦ ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * Ring.choose α r *
        (P i (a + 1 + (m : ℝ) - (r : ℝ)) * (backwardDiff (1 : ℝ))^[i] z a)) =
      fun i : ℕ ↦ grunwaldNabla a α (P i) (a + 1 + (m : ℝ)) * (backwardDiff (1 : ℝ))^[i] z a := by
    ext i; rw [grunwaldNabla_add_one_add_natCast, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hterm] at hfin
  have hmul := hfin.mul_left (w (a + 1 + (m : ℝ)))⁻¹
  rw [← temperedGrunwaldNabla_def] at hmul
  refine hmul.congr_fun fun i ↦ ?_
  dsimp only [P]
  rw [grunwaldNabla_ascPochhammer_div_factorial hk' i
    (gamma_sub_add_one_ne_zero_of_notMem_posInts hα i), temperedNablaDiff_def,
    ← weight_ratio_mul hwa]

/-- `tsum` form of the infinite initial-instant nabla Taylor series for
`temperedGrunwaldNabla a α w x k` on `discreteRay (a + 1)` with `α ∉ posInts`. -/
theorem temperedGrunwaldNabla_eq_tsum {a α k : ℝ} (hα : α ∉ posInts) {w x : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a (fun m ↦ w m * x m)) (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) :
    temperedGrunwaldNabla a α w x k =
      ∑' i : ℕ, Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
        (w a / w k) * temperedNablaDiff i w x a :=
  (hasSum_temperedGrunwaldNabla hα hz hwa hk).tsum_eq.symm

/-- Infinite initial-instant nabla Taylor `HasSum` expansion for `temperedRLNabla a α w x k` on
`discreteRay (a + 1)` for `1 ≤ n` and `α ∈ (n - 1, n)`. -/
theorem hasSum_temperedRLNabla {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w x : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a (fun m ↦ w m * x m)) (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) :
    HasSum
      (fun i : ℕ ↦
        Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
          (w a / w k) * temperedNablaDiff i w x a)
      (temperedRLNabla a α w x k) := by
  rw [temperedRLNabla_eq_temperedGrunwaldNabla hn hα hk]
  exact hasSum_temperedGrunwaldNabla (notMem_posInts_of_mem_Ioo hα) hz hwa hk

/-- `tsum` form of the infinite initial-instant nabla Taylor series for
`temperedRLNabla a α w x k` on `discreteRay (a + 1)`. -/
theorem temperedRLNabla_eq_tsum {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w x : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a (fun m ↦ w m * x m)) (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) :
    temperedRLNabla a α w x k =
      ∑' i : ℕ, Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
        (w a / w k) * temperedNablaDiff i w x a :=
  (hasSum_temperedRLNabla hn hα hz hwa hk).tsum_eq.symm

/-- Infinite initial-instant nabla Taylor `HasSum` expansion for `temperedCaputoNabla a α w x k`
on `discreteRay (a + 1)` for `1 ≤ n` and `α ∈ (n - 1, n)`, indexed by `s ↦ s + n`. -/
theorem hasSum_temperedCaputoNabla {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w x : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a (fun m ↦ w m * x m)) (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) :
    HasSum
      (fun s : ℕ ↦
        Real.risingPow (k - a) (((s + n : ℕ) : ℝ) - α) /
          Real.Gamma (((s + n : ℕ) : ℝ) - α + 1) *
          (w a / w k) * temperedNablaDiff (s + n) w x a)
      (temperedCaputoNabla a α w x k) := by
  have hrl := hasSum_temperedRLNabla hn hα hz hwa hk
  rw [temperedRLNabla_eq_temperedCaputoNabla_add hn hα hwa hk] at hrl
  simpa only [add_sub_cancel_right] using (hasSum_nat_add_iff' n).mpr hrl

/-- `tsum` form of the infinite initial-instant nabla Taylor series for
`temperedCaputoNabla a α w x k` on `discreteRay (a + 1)`. -/
theorem temperedCaputoNabla_eq_tsum {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {w x : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a (fun m ↦ w m * x m)) (hwa : w a ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) :
    temperedCaputoNabla a α w x k =
      ∑' s : ℕ, Real.risingPow (k - a) (((s + n : ℕ) : ℝ) - α) /
        Real.Gamma (((s + n : ℕ) : ℝ) - α + 1) *
        (w a / w k) * temperedNablaDiff (s + n) w x a :=
  (hasSum_temperedCaputoNabla hn hα hz hwa hk).tsum_eq.symm

/-- Zero-order specialization (`α = 0`): if `w * x` has a nabla Taylor series at `a`, `w a ≠ 0`,
and `w k ≠ 0`, then `x k` expands as a `w`-tempered nabla Taylor `HasSum` series on
`discreteRay (a + 1)`. -/
theorem hasSum_tempered_nablaTaylor_zero {a k : ℝ} {w x : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a (fun m ↦ w m * x m)) (hwa : w a ≠ 0) (hwk : w k ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) :
    HasSum
      (fun i : ℕ ↦
        (ascPochhammer ℝ i).eval (k - a) / (i.factorial : ℝ) *
          (w a / w k) * temperedNablaDiff i w x a)
      (x k) := by
  have hbase :=
    ((hasNablaTaylorSeriesAt_iff a _).mp hz k (discreteRay_add_one_subset a hk)).mul_left (w k)⁻¹
  rw [inv_mul_cancel_left₀ hwk] at hbase
  refine hbase.congr_fun fun i ↦ ?_
  rw [temperedNablaDiff_def, ← weight_ratio_mul hwa]

/-- `tsum` form of the zero-order `w`-tempered nabla Taylor series expansion of `x k` on
`discreteRay (a + 1)`. -/
theorem eq_tsum_tempered_nablaTaylor_zero {a k : ℝ} {w x : ℝ → ℝ}
    (hz : HasNablaTaylorSeriesAt a (fun m ↦ w m * x m)) (hwa : w a ≠ 0) (hwk : w k ≠ 0)
    (hk : k ∈ discreteRay (a + 1)) :
    x k =
      ∑' i : ℕ, (ascPochhammer ℝ i).eval (k - a) / (i.factorial : ℝ) *
        (w a / w k) * temperedNablaDiff i w x a :=
  (hasSum_tempered_nablaTaylor_zero hz hwa hwk hk).tsum_eq.symm

/-! ### Untempered specializations under unweighted Taylor analyticity -/

/-- Untempered `HasSum` nabla Taylor series for `(backwardDiff 1)^[n] x k` on
`discreteRay (a + 1)` under `HasNablaTaylorSeriesAt a x`. -/
theorem hasSum_iter_backwardDiff_untempered (n : ℕ) {a k : ℝ} {x : ℝ → ℝ}
    (hx : HasNablaTaylorSeriesAt a x) (hk : k ∈ discreteRay (a + 1)) :
    HasSum (fun s : ℕ ↦ (ascPochhammer ℝ s).eval (k - a) / (s.factorial : ℝ) *
      (backwardDiff (1 : ℝ))^[s + n] x a) ((backwardDiff (1 : ℝ))^[n] x k) := by
  have hx1 : HasNablaTaylorSeriesAt a (fun m ↦ (1 : ℝ) * x m) := by simpa using hx
  simpa [temperedNablaDiff_def] using hasSum_temperedNablaDiff n hx1 one_ne_zero hk

/-- Untempered `tsum` nabla Taylor series for `(backwardDiff 1)^[n] x k` on `discreteRay (a + 1)`.
-/
theorem iter_backwardDiff_eq_tsum_untempered (n : ℕ) {a k : ℝ} {x : ℝ → ℝ}
    (hx : HasNablaTaylorSeriesAt a x) (hk : k ∈ discreteRay (a + 1)) :
    (backwardDiff (1 : ℝ))^[n] x k =
      ∑' s : ℕ, (ascPochhammer ℝ s).eval (k - a) / (s.factorial : ℝ) *
        (backwardDiff (1 : ℝ))^[s + n] x a :=
  (hasSum_iter_backwardDiff_untempered n hx hk).tsum_eq.symm

/-- Untempered `HasSum` nabla Taylor series for `grunwaldNabla a α x k` on `discreteRay (a + 1)`
with `α ∉ posInts` under `HasNablaTaylorSeriesAt a x`. -/
theorem hasSum_grunwaldNabla_untempered {a α k : ℝ} (hα : α ∉ posInts) {x : ℝ → ℝ}
    (hx : HasNablaTaylorSeriesAt a x) (hk : k ∈ discreteRay (a + 1)) :
    HasSum (fun i : ℕ ↦ Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
      (backwardDiff (1 : ℝ))^[i] x a) (grunwaldNabla a α x k) := by
  have hx1 : HasNablaTaylorSeriesAt a (fun m ↦ (1 : ℝ) * x m) := by simpa using hx
  simpa [temperedGrunwaldNabla_def, temperedNablaDiff_def] using
    hasSum_temperedGrunwaldNabla hα hx1 one_ne_zero hk

/-- Untempered `tsum` nabla Taylor series for `grunwaldNabla a α x k` on `discreteRay (a + 1)`
with `α ∉ posInts`. -/
theorem grunwaldNabla_eq_tsum_untempered {a α k : ℝ} (hα : α ∉ posInts) {x : ℝ → ℝ}
    (hx : HasNablaTaylorSeriesAt a x) (hk : k ∈ discreteRay (a + 1)) :
    grunwaldNabla a α x k =
      ∑' i : ℕ, Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
        (backwardDiff (1 : ℝ))^[i] x a :=
  (hasSum_grunwaldNabla_untempered hα hx hk).tsum_eq.symm

/-- Untempered `HasSum` nabla Taylor series for `nablaRLDiff a α x k` on `discreteRay (a + 1)` for
`1 ≤ n` and `α ∈ (n - 1, n)` under `HasNablaTaylorSeriesAt a x`. -/
theorem hasSum_nablaRLDiff_untempered {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {x : ℝ → ℝ}
    (hx : HasNablaTaylorSeriesAt a x) (hk : k ∈ discreteRay (a + 1)) :
    HasSum (fun i : ℕ ↦ Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
      (backwardDiff (1 : ℝ))^[i] x a) (nablaRLDiff a α x k) := by
  have hx1 : HasNablaTaylorSeriesAt a (fun m ↦ (1 : ℝ) * x m) := by simpa using hx
  simpa [temperedRLNabla_def, temperedNablaDiff_def] using
    hasSum_temperedRLNabla hn hα hx1 one_ne_zero hk

/-- Untempered `tsum` nabla Taylor series for `nablaRLDiff a α x k` on `discreteRay (a + 1)` for
`1 ≤ n` and `α ∈ (n - 1, n)`. -/
theorem nablaRLDiff_eq_tsum_untempered {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {x : ℝ → ℝ}
    (hx : HasNablaTaylorSeriesAt a x) (hk : k ∈ discreteRay (a + 1)) :
    nablaRLDiff a α x k =
      ∑' i : ℕ, Real.risingPow (k - a) ((i : ℝ) - α) / Real.Gamma ((i : ℝ) - α + 1) *
        (backwardDiff (1 : ℝ))^[i] x a :=
  (hasSum_nablaRLDiff_untempered hn hα hx hk).tsum_eq.symm

/-- Untempered `HasSum` nabla Taylor series for `nablaCaputoDiff a α x k` on
`discreteRay (a + 1)` for `1 ≤ n` and `α ∈ (n - 1, n)` under `HasNablaTaylorSeriesAt a x`. -/
theorem hasSum_nablaCaputoDiff_untempered {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {x : ℝ → ℝ}
    (hx : HasNablaTaylorSeriesAt a x) (hk : k ∈ discreteRay (a + 1)) :
    HasSum (fun s : ℕ ↦ Real.risingPow (k - a) (((s + n : ℕ) : ℝ) - α) /
      Real.Gamma (((s + n : ℕ) : ℝ) - α + 1) *
      (backwardDiff (1 : ℝ))^[s + n] x a) (nablaCaputoDiff a α x k) := by
  have hx1 : HasNablaTaylorSeriesAt a (fun m ↦ (1 : ℝ) * x m) := by simpa using hx
  simpa [temperedCaputoNabla_def, temperedNablaDiff_def] using
    hasSum_temperedCaputoNabla hn hα hx1 one_ne_zero hk

/-- Untempered `tsum` nabla Taylor series for `nablaCaputoDiff a α x k` on `discreteRay (a + 1)`
for `1 ≤ n` and `α ∈ (n - 1, n)`. -/
theorem nablaCaputoDiff_eq_tsum_untempered {a α k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) {x : ℝ → ℝ}
    (hx : HasNablaTaylorSeriesAt a x) (hk : k ∈ discreteRay (a + 1)) :
    nablaCaputoDiff a α x k =
      ∑' s : ℕ, Real.risingPow (k - a) (((s + n : ℕ) : ℝ) - α) /
        Real.Gamma (((s + n : ℕ) : ℝ) - α + 1) * (backwardDiff (1 : ℝ))^[s + n] x a :=
  (hasSum_nablaCaputoDiff_untempered hn hα hx hk).tsum_eq.symm

/-- Counterexample (`a = 0`, `x = 1`, `w(t) = 1` for `t ≤ 0` and `2` for `t > 0`, `k = 1`,
`n = 1`, `α = 1 / 2`) showing that unweighted `HasNablaTaylorSeriesAt 0 x` with everywhere
nonzero `w` does not suffice for the `w`-tempered nabla Taylor series formulas: all four series
converge, to `0` (`≠ 1 / 2`) for `temperedNablaDiff` and `temperedCaputoNabla`, and to `1 / 2`
(`≠ 1`) for `temperedGrunwaldNabla` and `temperedRLNabla`. -/
theorem errata_theorem3_8_unweighted_analytic_counterexample :
    let x : ℝ → ℝ := fun _ ↦ 1
    let w : ℝ → ℝ := fun t ↦ if t ≤ 0 then 1 else 2
    HasNablaTaylorSeriesAt 0 x ∧ (∀ t : ℝ, w t ≠ 0) ∧ 1 ≤ (1 : ℕ) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ) ∧
      (1 / 2 : ℝ) ∉ posInts ∧ (1 : ℝ) ∈ discreteRay (0 + 1) ∧
      HasSum (fun s : ℕ ↦ (ascPochhammer ℝ s).eval ((1 : ℝ) - 0) / (s.factorial : ℝ) *
        (w 0 / w 1) * temperedNablaDiff (s + 1) w x 0) 0 ∧
      temperedNablaDiff 1 w x 1 = 1 / 2 ∧
      HasSum (fun i : ℕ ↦ Real.risingPow ((1 : ℝ) - 0) ((i : ℝ) - 1 / 2) /
        Real.Gamma ((i : ℝ) - 1 / 2 + 1) * (w 0 / w 1) * temperedNablaDiff i w x 0) (1 / 2) ∧
      temperedGrunwaldNabla 0 (1 / 2) w x 1 = 1 ∧
      temperedRLNabla 0 (1 / 2) w x 1 = 1 ∧
      HasSum (fun s : ℕ ↦ Real.risingPow ((1 : ℝ) - 0) (((s + 1 : ℕ) : ℝ) - 1 / 2) /
        Real.Gamma (((s + 1 : ℕ) : ℝ) - 1 / 2 + 1) *
        (w 0 / w 1) * temperedNablaDiff (s + 1) w x 0) 0 ∧
      temperedCaputoNabla 0 (1 / 2) w x 1 = 1 / 2 := by
  intro x w
  have hx : HasNablaTaylorSeriesAt 0 x := by
    rw [hasNablaTaylorSeriesAt_iff]; intro k _
    have h0 :
        (fun i : ℕ ↦ (ascPochhammer ℝ i).eval (k - 0) / (i.factorial : ℝ) *
          (backwardDiff (1 : ℝ))^[i] x 0) = fun i : ℕ ↦ if i = 0 then (1 : ℝ) else 0 := by
      ext i; cases i with
      | zero => simp [x]
      | succ s => simp [x, backwardDiff_iter_succ_const]
    rw [h0]; simpa [x] using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  have hw : ∀ t : ℝ, w t ≠ 0 := fun t ↦ by by_cases ht : t ≤ 0 <;> simp [w, ht]
  have hIoo : (1 / 2 : ℝ) ∈ Set.Ioo (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ) := by
    rw [Set.mem_Ioo]; norm_num
  have hk : (1 : ℝ) ∈ discreteRay (0 + 1) := ⟨0, by norm_num⟩
  have hd_succ : ∀ s : ℕ, temperedNablaDiff (s + 1) w x 0 = 0 := by
    intro s; rw [temperedNablaDiff_def]
    have heq :
        (backwardDiff (1 : ℝ))^[s + 1] (fun m ↦ w m * x m) 0 =
          (backwardDiff (1 : ℝ))^[s + 1] (fun _ ↦ (1 : ℝ)) 0 := by
      rw [backwardDiff_iter_eq_sum_range_ring, backwardDiff_iter_eq_sum_range_ring]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [w, x]
    rw [heq, backwardDiff_iter_succ_const]; simp
  have hd0 : temperedNablaDiff 0 w x 0 = 1 := by rw [temperedNablaDiff_zero (hw 0) x]
  have hs1 : HasSum (fun s : ℕ ↦ (ascPochhammer ℝ s).eval ((1 : ℝ) - 0) / (s.factorial : ℝ) *
      (w 0 / w 1) * temperedNablaDiff (s + 1) w x 0) 0 := by
    rw [show (fun s : ℕ ↦ (ascPochhammer ℝ s).eval ((1 : ℝ) - 0) / (s.factorial : ℝ) *
      (w 0 / w 1) * temperedNablaDiff (s + 1) w x 0) = fun _ ↦ 0 by ext s; rw [hd_succ s, mul_zero]]
    exact hasSum_zero
  have hdiff1 : temperedNablaDiff 1 w x 1 = 1 / 2 := by
    simp only [w, x, temperedNablaDiff_def, Function.iterate_one, backwardDiff_apply]; norm_num
  have hs2 : HasSum (fun i : ℕ ↦ Real.risingPow ((1 : ℝ) - 0) ((i : ℝ) - 1 / 2) /
      Real.Gamma ((i : ℝ) - 1 / 2 + 1) * (w 0 / w 1) * temperedNablaDiff i w x 0) (1 / 2) := by
    have hfun : (fun i : ℕ ↦ Real.risingPow ((1 : ℝ) - 0) ((i : ℝ) - 1 / 2) /
        Real.Gamma ((i : ℝ) - 1 / 2 + 1) * (w 0 / w 1) * temperedNablaDiff i w x 0) =
        fun i : ℕ ↦ if i = 0 then (1 / 2 : ℝ) else 0 := by
      ext i; cases i with
      | zero =>
        have hg : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
        rw [hd0, Real.risingPow_def, show (1 : ℝ) - 0 + (((0 : ℕ) : ℝ) - 1 / 2) = 1 / 2 by norm_num,
          show (1 : ℝ) - 0 = 1 by ring, show ((0 : ℕ) : ℝ) - 1 / 2 + 1 = 1 / 2 by norm_num,
          Real.Gamma_one, div_one, div_self hg]
        simp only [w, ↓reduceIte]; norm_num
      | succ s => rw [hd_succ s, mul_zero]; simp
    rw [hfun]; exact hasSum_ite_eq (0 : ℕ) (1 / 2 : ℝ)
  have h1 : (1 : ℝ) = 0 + 1 + ((0 : ℕ) : ℝ) := by norm_num
  have hgw1 : temperedGrunwaldNabla 0 (1 / 2) w x 1 = 1 := by
    rw [temperedGrunwaldNabla_def, h1, grunwaldNabla_add_one_add_natCast, Finset.sum_range_one]
    simp only [w, x, pow_zero, Ring.choose_zero_right]; norm_num
  have hrl1 : temperedRLNabla 0 (1 / 2) w x 1 = 1 := by
    rw [temperedRLNabla_eq_temperedGrunwaldNabla (le_refl 1) hIoo hk, hgw1]
  have hs4 : HasSum (fun s : ℕ ↦ Real.risingPow ((1 : ℝ) - 0) (((s + 1 : ℕ) : ℝ) - 1 / 2) /
      Real.Gamma (((s + 1 : ℕ) : ℝ) - 1 / 2 + 1) *
      (w 0 / w 1) * temperedNablaDiff (s + 1) w x 0) 0 := by
    rw [show (fun s : ℕ ↦ Real.risingPow ((1 : ℝ) - 0) (((s + 1 : ℕ) : ℝ) - 1 / 2) /
      Real.Gamma (((s + 1 : ℕ) : ℝ) - 1 / 2 + 1) *
      (w 0 / w 1) * temperedNablaDiff (s + 1) w x 0) = fun _ ↦ 0 by ext s; rw [hd_succ s, mul_zero]]
    exact hasSum_zero
  have hcap1 : temperedCaputoNabla 0 (1 / 2) w x 1 = 1 / 2 := by
    rw [temperedCaputoNabla_def, nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff (le_refl 1)
      hIoo (discreteRay_succ_subset_discreteGrid 0 hk), h1, grunwaldNabla_add_one_add_natCast,
      Finset.sum_range_one]
    simp only [w, x, pow_zero, Ring.choose_zero_right, Function.iterate_one, backwardDiff_apply]
    norm_num
  exact ⟨hx, hw, le_refl 1, hIoo, notMem_posInts_of_mem_Ioo hIoo, hk, hs1, hdiff1, hs2, hgw1,
    hrl1, hs4, hcap1⟩

end Papers.arxiv_2302_04674
