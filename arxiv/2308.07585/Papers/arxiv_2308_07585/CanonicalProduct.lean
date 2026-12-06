/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Generalized Fourier
   quasicrystals and almost periodic sets", arXiv:2308.07585v1,
   https://arxiv.org/abs/2308.07585. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2308_07585.Structure

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Entireness, Exponential Type, and Logarithmic Derivative of the Canonical Product

Formalization of the analytic properties of the canonical infinite product
$$f(z) = \left(1 - \frac{z}{a_0}\right)\prod_{n \ge 1} \left(1 - \frac{z}{a_n}\right)
  \left(1 - \frac{z}{a_{-n}}\right)$$
associated to a monotone Krein–Levin almost periodic multiset `A = {a_n}_{n ∈ ℤ} ⊂ ℝ` (`0 ∉ A`)
from Section 3 (Equations (9), (10), (11)) of S. Yu. Favorov,
*"Generalized Fourier quasicrystals and almost periodic sets"* (`arXiv:2308.07585v1`):

1. **Pointwise multipliability (`multipliable_canonicalProductTerm`)**:
   using `a_n = n / d + φ(n)` (`theorem1_bounded_perturbation`), the paired factors satisfy
   `‖canonicalProductTerm a z n - 1‖ = O(n⁻²)` locally uniformly on `ℂ`.
2. **Entireness (`differentiable_canonicalProduct`)**:
   uniform convergence of partial products on every disk `Metric.ball (0 : ℂ) R` yields
   `Differentiable ℂ (canonicalProduct a)`.
3. **Zero set and vanishing orders (`canonicalProduct_eq_zero_iff`,
   `canonicalProduct_ne_zero_of_not_mem`, `canonicalProduct_analyticOrderAt`)**:
   `canonicalProduct a z = 0` if and only if `z = (a_n : ℂ)` for some `n ∈ ℤ`, and at every
   `x ∈ ℝ` the analytic vanishing order equals `multisetCount a {x}`.
4. **Exponential type (`canonicalProduct_exponential_type`)**:
   splitting the product at `N(z) = ⌈2 d ‖z‖⌉₊ + N₀` yields `‖canonicalProduct a z‖ ≤ C₁ e^{C₂ ‖z‖}`
   for all `z ∈ ℂ`.
5. **Logarithmic derivative series (`canonicalProduct_logDeriv`)**:
   for all `z ∈ ℂ \ {a_n : n ∈ ℤ}`,
   `deriv (canonicalProduct a) z / canonicalProduct a z` equals
   `(z - a_0)⁻¹ + ∑'_{n ≥ 0} ((z - a_{n+1})⁻¹ + (z - a_{-(n+1)})⁻¹)`.

## Main declarations

* `Papers.arxiv_2308_07585.multipliable_canonicalProductTerm`.
* `Papers.arxiv_2308_07585.differentiable_canonicalProduct`.
* `Papers.arxiv_2308_07585.canonicalProduct_eq_zero_iff`,
  `Papers.arxiv_2308_07585.canonicalProduct_ne_zero_of_not_mem`,
  `Papers.arxiv_2308_07585.canonicalProduct_analyticOrderAt`.
* `Papers.arxiv_2308_07585.canonicalProduct_exponential_type`.
* `Papers.arxiv_2308_07585.canonicalProduct_logDeriv`.

## Source correspondence

* `main.tex` (`arXiv:2308.07585v1`, Section 3, Equations (9)–(11), `main.tex:345,369,373`):
  entireness, exponential type, zero-set multiplicities, and logarithmic derivative expansion of
  `f(z)`.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2308_07585

/-! ### Local Summability and Tail Bounds for Canonical Product Factors -/

private lemma canonicalProductTerm_sub_one_eq {a : ℤ → ℝ} (hzero : ∀ n : ℤ, a n ≠ 0)
    (z : ℂ) (n : ℕ) :
    canonicalProductTerm a z n - 1 =
      (z ^ 2 - z * (((a ((n : ℤ) + 1) + a (-((n : ℤ) + 1)) : ℝ) : ℂ))) /
        ((a ((n : ℤ) + 1) : ℂ) * (a (-((n : ℤ) + 1)) : ℂ)) := by
  have h1 : (a ((n : ℤ) + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hzero _)
  have h2 : (a (-((n : ℤ) + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hzero _)
  simp only [canonicalProductTerm_def]
  push_cast
  field_simp [h1, h2]
  ring

private lemma canonicalProductTerm_sub_one_explicit_bound {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0) :
    ∃ (d M : ℝ), 0 < d ∧ d = multisetDensity a ∧ 0 ≤ M ∧
      (∀ m : ℤ, |a m - (m : ℝ) / d| ≤ M) ∧
      ∀ (n : ℕ) (z : ℂ), 2 * d * (M + 1) ≤ ((n + 1 : ℕ) : ℝ) →
        ‖canonicalProductTerm a z n - 1‖ ≤
          4 * d ^ 2 * (‖z‖ ^ 2 + 2 * M * ‖z‖) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨d, hd, hd_eq⟩ : ∃ d : ℝ, 0 < d ∧ d = multisetDensity a :=
    ⟨multisetDensity a, multisetDensity_pos ha, rfl⟩
  obtain ⟨M, hM0, hM_raw⟩ := theorem1_bounded_perturbation ha hmono
  have hM : ∀ m : ℤ, |a m - (m : ℝ) / d| ≤ M := by rwa [hd_eq]
  refine ⟨d, M, hd, hd_eq, hM0, hM, fun n z hk ↦ ?_⟩
  let φ : ℤ → ℝ := fun m ↦ a m - (m : ℝ) / d
  let k : ℝ := ((n + 1 : ℕ) : ℝ)
  have hkpos : 0 < k := by positivity
  have hkd : M + 1 ≤ k / (2 * d) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hk_half : k / (2 * d) + k / (2 * d) = k / d := by field_simp [hd.ne']; ring
  have hφ1 : -M ≤ φ ((n : ℤ) + 1) ∧ φ ((n : ℤ) + 1) ≤ M := abs_le.1 (hM ((n : ℤ) + 1))
  have hφ2 : -M ≤ φ (-((n : ℤ) + 1)) ∧ φ (-((n : ℤ) + 1)) ≤ M := abs_le.1 (hM (-((n : ℤ) + 1)))
  have ha1_eq : a ((n : ℤ) + 1) = k / d + φ ((n : ℤ) + 1) := by
    dsimp only [φ, k]; push_cast; ring
  have ha2_eq : a (-((n : ℤ) + 1)) = -(k / d) + φ (-((n : ℤ) + 1)) := by
    dsimp only [φ, k]; push_cast; ring
  have ha1_low : k / (2 * d) ≤ |a ((n : ℤ) + 1)| :=
    (by linarith : k / (2 * d) ≤ a ((n : ℤ) + 1)).trans (le_abs_self _)
  have ha2_low : k / (2 * d) ≤ |a (-((n : ℤ) + 1))| := by
    have : a (-((n : ℤ) + 1)) ≤ -(k / (2 * d)) := by linarith
    linarith [neg_le_abs (a (-((n : ℤ) + 1)))]
  have hsum_φ : a ((n : ℤ) + 1) + a (-((n : ℤ) + 1)) =
      φ ((n : ℤ) + 1) + φ (-((n : ℤ) + 1)) := by linarith
  have hnum_le :
      ‖z ^ 2 - z * (((a ((n : ℤ) + 1) + a (-((n : ℤ) + 1)) : ℝ) : ℂ))‖ ≤
        ‖z‖ ^ 2 + 2 * M * ‖z‖ := by
    rw [hsum_φ]
    calc ‖z ^ 2 - z * (((φ ((n : ℤ) + 1) + φ (-((n : ℤ) + 1)) : ℝ) : ℂ))‖
        ≤ ‖z ^ 2‖ + ‖z * (((φ ((n : ℤ) + 1) + φ (-((n : ℤ) + 1)) : ℝ) : ℂ))‖ :=
          norm_sub_le _ _
      _ = ‖z‖ ^ 2 + ‖z‖ * |φ ((n : ℤ) + 1) + φ (-((n : ℤ) + 1))| := by
          rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖z‖ ^ 2 + ‖z‖ * (|φ ((n : ℤ) + 1)| + |φ (-((n : ℤ) + 1))|) := by
          gcongr
          exact abs_add_le _ _
      _ ≤ ‖z‖ ^ 2 + ‖z‖ * (M + M) := by
          gcongr
          · exact hM ((n : ℤ) + 1)
          · exact hM (-((n : ℤ) + 1))
      _ = ‖z‖ ^ 2 + 2 * M * ‖z‖ := by ring
  have hden_ge : k ^ 2 / (4 * d ^ 2) ≤
      ‖(a ((n : ℤ) + 1) : ℂ) * (a (-((n : ℤ) + 1)) : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc k ^ 2 / (4 * d ^ 2) = (k / (2 * d)) * (k / (2 * d)) := by ring
      _ ≤ |a ((n : ℤ) + 1)| * |a (-((n : ℤ) + 1))| :=
          mul_le_mul ha1_low ha2_low (by positivity) (abs_nonneg _)
  rw [canonicalProductTerm_sub_one_eq hzero, norm_div]
  calc ‖z ^ 2 - z * (((a ((n : ℤ) + 1) + a (-((n : ℤ) + 1)) : ℝ) : ℂ))‖ /
        ‖(a ((n : ℤ) + 1) : ℂ) * (a (-((n : ℤ) + 1)) : ℂ)‖
      ≤ (‖z‖ ^ 2 + 2 * M * ‖z‖) / (k ^ 2 / (4 * d ^ 2)) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = 4 * d ^ 2 * (‖z‖ ^ 2 + 2 * M * ‖z‖) / k ^ 2 := by
        field_simp [hd.ne', hkpos.ne']

private lemma canonicalProductTerm_locally_summable {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        ‖canonicalProductTerm a z n - 1‖ ≤ u n := by
  obtain ⟨d, M, hd, _, hM0, _, hbound⟩ := canonicalProductTerm_sub_one_explicit_bound ha hmono hzero
  let C : ℝ := 4 * d ^ 2 * (R ^ 2 + 2 * M * R)
  have hC : 0 ≤ C := by positivity
  refine ⟨fun n : ℕ ↦ C / ((n + 1 : ℕ) : ℝ) ^ 2, ?_, ?_⟩
  · have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 one_lt_two
    simpa only [mul_one_div] using ((summable_nat_add_iff 1).2 hbase).mul_left C
  · rw [Filter.eventually_atTop]
    refine ⟨⌈2 * d * (M + 1)⌉₊, fun n hn z hz ↦ ?_⟩
    have hzR : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hk : 2 * d * (M + 1) ≤ ((n + 1 : ℕ) : ℝ) := by
      have hfl := Nat.le_ceil (2 * d * (M + 1))
      have hle : (⌈2 * d * (M + 1)⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      push_cast
      linarith
    calc ‖canonicalProductTerm a z n - 1‖
        ≤ 4 * d ^ 2 * (‖z‖ ^ 2 + 2 * M * ‖z‖) / ((n + 1 : ℕ) : ℝ) ^ 2 := hbound n z hk
      _ ≤ C / ((n + 1 : ℕ) : ℝ) ^ 2 := by
          dsimp only [C]
          gcongr

private lemma multipliable_canonicalProductTerm_shift {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (z : ℂ) (N : ℕ) :
    Multipliable (fun n : ℕ ↦ canonicalProductTerm a z (n + N)) := by
  obtain ⟨u, hu, hle⟩ := canonicalProductTerm_locally_summable ha hmono hzero
    (by positivity : 0 < ‖z‖ + 1)
  have hz : z ∈ Metric.closedBall (0 : ℂ) (‖z‖ + 1) := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hsum : Summable (fun n : ℕ ↦ ‖canonicalProductTerm a z (n + N) - 1‖) := by
    refine Summable.of_norm_bounded_eventually (g := fun n ↦ u (n + N))
      ((summable_nat_add_iff N).2 hu) ?_
    rw [Nat.cofinite_eq_atTop]
    rw [Filter.eventually_atTop] at hle ⊢
    obtain ⟨M₁, hM₁⟩ := hle
    exact ⟨M₁, fun n hn ↦ by
      simpa only [Real.norm_eq_abs, abs_norm] using hM₁ (n + N) (by omega) z hz⟩
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum

private lemma tprod_canonicalProductTerm_split {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (z : ℂ) (N : ℕ) :
    (∏' n : ℕ, canonicalProductTerm a z n) =
      (∏ n ∈ Finset.range N, canonicalProductTerm a z n) *
        ∏' n : ℕ, canonicalProductTerm a z (n + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmN1 : Multipliable (fun n : ℕ ↦ canonicalProductTerm a z (n + 1 + N)) := by
      convert multipliable_canonicalProductTerm_shift ha hmono hzero z (N + 1) using 3
      ring
    rw [ih, Finset.prod_range_succ, mul_assoc]
    congr 1
    simpa only [zero_add, add_assoc, add_comm 1 N] using
      tprod_eq_zero_mul' (f := fun n : ℕ ↦ canonicalProductTerm a z (n + N)) hmN1

private lemma differentiable_canonicalProductTerm (a : ℤ → ℝ) (n : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ canonicalProductTerm a z n) := by
  simp only [canonicalProductTerm_def]
  fun_prop

private lemma canonicalProductTerm_eq_zero_iff {a : ℤ → ℝ} (hzero : ∀ n : ℤ, a n ≠ 0)
    (z : ℂ) (n : ℕ) :
    canonicalProductTerm a z n = 0 ↔
      z = (a ((n : ℤ) + 1) : ℂ) ∨ z = (a (-((n : ℤ) + 1)) : ℂ) := by
  have h1 : (a ((n : ℤ) + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hzero _)
  have h2 : (a (-((n : ℤ) + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hzero _)
  simp only [canonicalProductTerm_def, mul_eq_zero, sub_eq_zero]
  rw [eq_comm (a := (1 : ℂ)), div_eq_one_iff_eq h1,
    eq_comm (a := (1 : ℂ)), div_eq_one_iff_eq h2]

/-! ### Pointwise Multipliability and Entireness -/

public section

/-- **Pointwise convergence of the canonical product (Equation (9)):** for every monotone almost
periodic multiset `a : ℤ → ℝ` with `0 ∉ A` and every `z : ℂ`, the sequence of symmetric pair
factors `n ↦ (1 - z / a_{n+1})(1 - z / a_{-(n+1)})` is multipliable. -/
theorem multipliable_canonicalProductTerm {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0) (z : ℂ) :
    Multipliable (canonicalProductTerm a z) := by
  obtain ⟨u, hu, hle⟩ := canonicalProductTerm_locally_summable ha hmono hzero
    (by positivity : 0 < ‖z‖ + 1)
  have hz : z ∈ Metric.closedBall (0 : ℂ) (‖z‖ + 1) := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hsum : Summable (fun n : ℕ ↦ ‖canonicalProductTerm a z n - 1‖) := by
    refine Summable.of_norm_bounded_eventually (g := u) hu ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hle] with n hn
    simpa only [Real.norm_eq_abs, abs_norm] using hn z hz
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum

end

private lemma hasProdLocallyUniformlyOn_of_locally_summable {f : ℕ → ℂ → ℂ}
    (hf : ∀ n : ℕ, Differentiable ℂ (f n))
    (hbound : ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f n z - 1‖ ≤ u n) :
    HasProdLocallyUniformlyOn f (fun z ↦ ∏' n : ℕ, f n z) Set.univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKR : K ⊆ Metric.closedBall (0 : ℂ) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨u, hu, hle⟩ := hbound R hR_pos
  have hhp := Summable.hasProdUniformlyOn_nat_one_add (f := fun n z ↦ f n z - 1) hK hu
    (by filter_upwards [hle] with n hn z hz using hn z (hKR hz))
    (fun n ↦ ((hf n).continuous.sub continuous_const).continuousOn)
  simpa only [add_sub_cancel] using hhp

private lemma differentiable_tprod_of_locally_summable {f : ℕ → ℂ → ℂ}
    (hf : ∀ n : ℕ, Differentiable ℂ (f n))
    (hbound : ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f n z - 1‖ ≤ u n) :
    Differentiable ℂ (fun z : ℂ ↦ ∏' n : ℕ, f n z) := by
  have hlu := hasProdLocallyUniformlyOn_of_locally_summable hf hbound
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hlu
  have hfin_diff : ∀ s : Finset ℕ, DifferentiableOn ℂ (fun z : ℂ ↦ ∏ n ∈ s, f n z) Set.univ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact differentiableOn_const 1
    | @insert m s hm ih =>
      have heq : (fun z : ℂ ↦ ∏ n ∈ insert m s, f n z) = fun z : ℂ ↦ f m z * ∏ n ∈ s, f n z :=
        funext fun z ↦ Finset.prod_insert hm
      rw [heq]
      exact (hf m).differentiableOn.mul ih
  have hdiffOn : DifferentiableOn ℂ (fun z : ℂ ↦ ∏' n : ℕ, f n z) Set.univ :=
    hlu.differentiableOn (Eventually.of_forall hfin_diff) isOpen_univ
  exact differentiableOn_univ.1 hdiffOn

public section

/-- **Entireness of the canonical product (Equation (9)):** for every monotone almost periodic
multiset `a : ℤ → ℝ` with `0 ∉ A`, the canonical infinite product `canonicalProduct a` is complex
differentiable everywhere on `ℂ`. -/
theorem differentiable_canonicalProduct {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0) :
    Differentiable ℂ (canonicalProduct a) := by
  have hhead : Differentiable ℂ (fun z : ℂ ↦ 1 - z / (a 0 : ℂ)) := by fun_prop
  have htail : Differentiable ℂ (fun z : ℂ ↦ ∏' n : ℕ, canonicalProductTerm a z n) :=
    differentiable_tprod_of_locally_summable (differentiable_canonicalProductTerm a)
      fun _ hR ↦ canonicalProductTerm_locally_summable ha hmono hzero hR
  have heq : canonicalProduct a =
      fun z : ℂ ↦ (1 - z / (a 0 : ℂ)) * ∏' n : ℕ, canonicalProductTerm a z n :=
    funext fun z ↦ canonicalProduct_def a z
  rw [heq]
  exact hhead.mul htail

end

/-! ### Zero Set and Analytic Vanishing Multiplicities -/

private lemma tprod_canonicalProductTerm_eq_zero_iff {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0) (z : ℂ) :
    (∏' n : ℕ, canonicalProductTerm a z n) = 0 ↔ ∃ n : ℕ, canonicalProductTerm a z n = 0 := by
  constructor
  · intro hprod0
    by_contra hall
    push Not at hall
    obtain ⟨u, hu, hle⟩ := canonicalProductTerm_locally_summable ha hmono hzero
      (by positivity : 0 < ‖z‖ + 1)
    have hz : z ∈ Metric.closedBall (0 : ℂ) (‖z‖ + 1) := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hsum : Summable (fun n : ℕ ↦ ‖canonicalProductTerm a z n - 1‖) := by
      refine Summable.of_norm_bounded_eventually (g := u) hu ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [hle] with n hn
      simpa only [Real.norm_eq_abs, abs_norm] using hn z hz
    have hnz : (∏' n : ℕ, (1 + (canonicalProductTerm a z n - 1))) ≠ 0 :=
      tprod_one_add_ne_zero_of_summable
        (fun n ↦ by simpa only [add_sub_cancel] using hall n) hsum
    simp only [add_sub_cancel] at hnz
    exact hnz hprod0
  · rintro ⟨k, hk⟩
    rw [tprod_canonicalProductTerm_split ha hmono hzero z (k + 1)]
    have hfp : (∏ i ∈ Finset.range (k + 1), canonicalProductTerm a z i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_self k)) hk
    rw [hfp, zero_mul]

public section

/-- **Zero-set characterization of `canonicalProduct a`:** `canonicalProduct a z = 0` if and only
if `z = (a n : ℂ)` for some `n : ℤ`. -/
theorem canonicalProduct_eq_zero_iff {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0) (z : ℂ) :
    canonicalProduct a z = 0 ↔ ∃ n : ℤ, z = (a n : ℂ) := by
  have ha0 : (a 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hzero 0)
  rw [canonicalProduct_def, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℂ)),
    div_eq_one_iff_eq ha0, tprod_canonicalProductTerm_eq_zero_iff ha hmono hzero z]
  simp only [canonicalProductTerm_eq_zero_iff hzero]
  constructor
  · rintro (h0 | ⟨n, hpos | hneg⟩)
    · exact ⟨0, h0⟩
    · exact ⟨(n : ℤ) + 1, hpos⟩
    · exact ⟨-((n : ℤ) + 1), hneg⟩
  · rintro ⟨m, hm⟩
    cases m with
    | ofNat k =>
      cases k with
      | zero => exact Or.inl hm
      | succ n =>
        refine Or.inr ⟨n, Or.inl ?_⟩
        simpa only [Int.ofNat_eq_natCast, Nat.cast_succ] using hm
    | negSucc n =>
      refine Or.inr ⟨n, Or.inr ?_⟩
      have hcast : Int.negSucc n = -((n : ℤ) + 1) := by omega
      rwa [hcast] at hm

/-- **Nonvanishing outside the multiset `A`:** if `z ≠ (a n : ℂ)` for all `n : ℤ`, then
`canonicalProduct a z ≠ 0`. -/
theorem canonicalProduct_ne_zero_of_not_mem {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0) {z : ℂ} (hz : ∀ n : ℤ, z ≠ (a n : ℂ)) :
    canonicalProduct a z ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := (canonicalProduct_eq_zero_iff ha hmono hzero z).1 h0
  exact hz n hn

end

private lemma prefix_prod_eq_Icc (a : ℤ → ℝ) (z : ℂ) (N : ℕ) :
    (1 - z / (a 0 : ℂ)) * ∏ n ∈ Finset.range N, canonicalProductTerm a z n =
      ∏ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - z / (a k : ℂ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N : ℤ) + 1) (insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : ((N : ℤ) + 1) ∉ insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : (-((N : ℤ) + 1)) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.prod_range_succ, ← mul_assoc, ih, hsplit, Finset.prod_insert hnot1,
      Finset.prod_insert hnot2, canonicalProductTerm_def]
    ring

private lemma differentiable_finset_one_sub_div (a : ℤ → ℝ) (s : Finset ℤ) :
    Differentiable ℂ (fun z : ℂ ↦ ∏ k ∈ s, (1 - z / (a k : ℂ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have heq : (fun z : ℂ ↦ ∏ i ∈ insert k s, (1 - z / (a i : ℂ))) =
        fun z : ℂ ↦ (1 - z / (a k : ℂ)) * ∏ i ∈ s, (1 - z / (a i : ℂ)) :=
      funext fun z ↦ Finset.prod_insert hk
    rw [heq]
    exact (by fun_prop : Differentiable ℂ (fun z : ℂ ↦ 1 - z / (a k : ℂ))).mul ih

private lemma analyticOrderAt_one_sub_div_eq_one {c : ℂ} (hc : c ≠ 0) :
    analyticOrderAt (fun z : ℂ ↦ 1 - z / c) c = 1 := by
  have han : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z / c) c := by fun_prop
  refine han.analyticOrderAt_eq_natCast.2 ⟨fun _ ↦ -c⁻¹, by fun_prop, by simp [hc], ?_⟩
  refine Eventually.of_forall fun z ↦ ?_
  simp only [pow_one, smul_eq_mul]
  field_simp [hc]
  ring

private lemma analyticOrderAt_finset_one_sub_div {a : ℤ → ℝ} (hzero : ∀ n : ℤ, a n ≠ 0)
    (s : Finset ℤ) (x : ℝ) :
    analyticOrderAt (fun z : ℂ ↦ ∏ k ∈ s, (1 - z / (a k : ℂ))) (x : ℂ) =
      ((s.filter fun k ↦ a k = x).card : ℕ∞) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    exact (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.2 one_ne_zero
  | @insert k s hk ih =>
    have heq : (fun z : ℂ ↦ ∏ i ∈ insert k s, (1 - z / (a i : ℂ))) =
        (fun z : ℂ ↦ 1 - z / (a k : ℂ)) * (fun z : ℂ ↦ ∏ i ∈ s, (1 - z / (a i : ℂ))) :=
      funext fun z ↦ Finset.prod_insert hk
    have han1 : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z / (a k : ℂ)) (x : ℂ) := by fun_prop
    have han2 : AnalyticAt ℂ (fun z : ℂ ↦ ∏ i ∈ s, (1 - z / (a i : ℂ))) (x : ℂ) :=
      (differentiable_finset_one_sub_div a s).analyticAt (x : ℂ)
    rw [heq, analyticOrderAt_mul han1 han2, ih, Finset.filter_insert]
    split_ifs with hkx
    · have hak : (a k : ℂ) = (x : ℂ) := congrArg Complex.ofReal hkx
      have hord1 : analyticOrderAt (fun z : ℂ ↦ 1 - z / (a k : ℂ)) (x : ℂ) = 1 := by
        rw [← hak]
        exact analyticOrderAt_one_sub_div_eq_one (Complex.ofReal_ne_zero.2 (hzero k))
      rw [hord1, Finset.card_insert_of_notMem (by simp [hk]), Nat.cast_add, Nat.cast_one, add_comm]
    · have hne : (1 - (x : ℂ) / (a k : ℂ)) ≠ 0 := by
        intro h0
        have hak : (a k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hzero k)
        have hxeq : (x : ℂ) = (a k : ℂ) := (div_eq_one_iff_eq hak).1 (sub_eq_zero.1 h0).symm
        exact hkx (Complex.ofReal_injective hxeq).symm
      rw [han1.analyticOrderAt_eq_zero.2 hne, zero_add]

private lemma differentiable_tprod_shift {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0) (N : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ ∏' n : ℕ, canonicalProductTerm a z (n + N)) := by
  refine differentiable_tprod_of_locally_summable
    (fun n ↦ differentiable_canonicalProductTerm a (n + N)) fun R hR ↦ ?_
  obtain ⟨u, hu, hle⟩ := canonicalProductTerm_locally_summable ha hmono hzero hR
  refine ⟨fun n : ℕ ↦ u (n + N), (summable_nat_add_iff N).2 hu, ?_⟩
  rw [Filter.eventually_atTop] at hle ⊢
  obtain ⟨M₁, hM₁⟩ := hle
  exact ⟨M₁, fun n hn z hz ↦ hM₁ (n + N) (by omega) z hz⟩

public section

/-- **Analytic vanishing multiplicity at real points:** for every `x : ℝ`, the analytic order of
vanishing `analyticOrderAt (canonicalProduct a) (x : ℂ)` equals the multiset multiplicity
`multisetCount a {x}` of `x` in `A`. -/
theorem canonicalProduct_analyticOrderAt {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0) (x : ℝ) :
    analyticOrderAt (canonicalProduct a) (x : ℂ) = (multisetCount a {x} : ℕ∞) := by
  classical
  have hfin : {n : ℤ | a n ∈ ({x} : Set ℝ)}.Finite :=
    ha.1.finite_preimage_of_subset_Icc (Icc_self x).symm.subset
  let S₀ : Finset ℤ := hfin.toFinset
  let N : ℕ := S₀.sup fun n ↦ n.natAbs
  have hS₀_sub : S₀ ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro n hn
    have hle : n.natAbs ≤ N := Finset.le_sup (f := fun k : ℤ ↦ k.natAbs) hn
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  let P : ℂ → ℂ := fun z ↦ ∏ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - z / (a k : ℂ))
  let T : ℂ → ℂ := fun z ↦ ∏' n : ℕ, canonicalProductTerm a z (n + N)
  have hsplit : canonicalProduct a = P * T := by
    ext z
    rw [Pi.mul_apply, canonicalProduct_def, tprod_canonicalProductTerm_split ha hmono hzero z N,
      ← mul_assoc, prefix_prod_eq_Icc]
  have hT_an : AnalyticAt ℂ T (x : ℂ) :=
    (differentiable_tprod_shift ha hmono hzero N).analyticAt (x : ℂ)
  have hT_ne : T (x : ℂ) ≠ 0 := by
    obtain ⟨u, hu, hle⟩ := canonicalProductTerm_locally_summable ha hmono hzero
      (by positivity : 0 < ‖(x : ℂ)‖ + 1)
    have hx_ball : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) (‖(x : ℂ)‖ + 1) := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hsum : Summable (fun n : ℕ ↦ ‖canonicalProductTerm a (x : ℂ) (n + N) - 1‖) := by
      have hu' : Summable (fun n : ℕ ↦ u (n + N)) := (summable_nat_add_iff N).2 hu
      refine Summable.of_norm_bounded_eventually (g := fun n ↦ u (n + N)) hu' ?_
      rw [Nat.cofinite_eq_atTop]
      rw [Filter.eventually_atTop] at hle ⊢
      obtain ⟨M₁, hM₁⟩ := hle
      exact ⟨M₁, fun n hn ↦ by
        simpa only [Real.norm_eq_abs, abs_norm] using hM₁ (n + N) (by omega) (x : ℂ) hx_ball⟩
    have hterm_ne : ∀ n : ℕ, canonicalProductTerm a (x : ℂ) (n + N) ≠ 0 := by
      intro n h0
      rw [canonicalProductTerm_eq_zero_iff hzero] at h0
      rcases h0 with hpos | hneg
      · have hmem : ((n + N : ℕ) : ℤ) + 1 ∈ S₀ := by
          simp only [S₀, Set.Finite.mem_toFinset, Set.mem_singleton_iff]
          exact Complex.ofReal_injective hpos.symm
        have habs := Finset.mem_Icc.1 (hS₀_sub hmem)
        omega
      · have hmem : -(((n + N : ℕ) : ℤ) + 1) ∈ S₀ := by
          simp only [S₀, Set.Finite.mem_toFinset, Set.mem_singleton_iff]
          exact Complex.ofReal_injective hneg.symm
        have habs := Finset.mem_Icc.1 (hS₀_sub hmem)
        omega
    have hnz : (∏' n : ℕ, (1 + (canonicalProductTerm a (x : ℂ) (n + N) - 1))) ≠ 0 :=
      tprod_one_add_ne_zero_of_summable
        (fun n ↦ by simpa only [add_sub_cancel] using hterm_ne n) hsum
    simpa only [T, add_sub_cancel] using hnz
  have hP_an : AnalyticAt ℂ P (x : ℂ) :=
    (differentiable_finset_one_sub_div a _).analyticAt (x : ℂ)
  have hfilter_eq : (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun k ↦ a k = x) = S₀ := by
    ext k
    simp only [Finset.mem_filter, S₀, Set.Finite.mem_toFinset, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun hk ↦ ⟨hS₀_sub (by
      simpa only [S₀, Set.Finite.mem_toFinset, Set.mem_singleton_iff] using hk), hk⟩⟩
  rw [hsplit, analyticOrderAt_mul hP_an hT_an, hT_an.analyticOrderAt_eq_zero.2 hT_ne, add_zero,
    analyticOrderAt_finset_one_sub_div hzero, hfilter_eq, multisetCount_def,
    ← Set.ncard_coe_finset]
  congr 1
  congr 1
  ext k
  simp [S₀]

end

/-! ### Exponential Type Upper Bound -/

private lemma choose_prod_formula (N K : ℕ) :
    ∏ j ∈ Finset.range N, (1 + (K : ℝ) / ((j + 1 : ℕ) : ℝ)) = ((N + K).choose N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hrec : (N + K + 1).choose (N + 1) * (N + 1) = (N + K + 1) * (N + K).choose N :=
      (Nat.add_one_mul_choose_eq (n := N + K) (k := N)).symm
    have hrecR : (((N + K + 1).choose (N + 1) : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) =
        ((N + K + 1 : ℕ) : ℝ) * (((N + K).choose N : ℕ) : ℝ) := by
      exact_mod_cast hrec
    have heq : 1 + (K : ℝ) / ((N + 1 : ℕ) : ℝ) =
        ((N + K + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hN1.ne']
      ring
    rw [heq, mul_comm (((N + K).choose N : ℕ) : ℝ), div_mul_eq_mul_div, ← hrecR,
      mul_div_cancel_right₀ _ hN1.ne']
    congr 2
    omega

private lemma choose_prod_le_exp (N K : ℕ) :
    ∏ j ∈ Finset.range N, (1 + (K : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ Real.exp ((N : ℝ) + (K : ℝ)) := by
  rw [choose_prod_formula]
  have hch : (((N + K).choose N : ℕ) : ℝ) ≤ (2 : ℝ) ^ (N + K) := by
    exact_mod_cast Nat.choose_le_two_pow (N + K) N
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (((N + K).choose N : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (N + K) := hch
    _ ≤ (Real.exp 1) ^ (N + K) := pow_le_pow_left₀ (by norm_num) h2 (N + K)
    _ = Real.exp ((N : ℝ) + (K : ℝ)) := by
        rw [← Real.exp_nat_mul]
        push_cast
        rw [mul_one]

private lemma tsum_inv_sq_shift_le (N : ℕ) (hN : 1 ≤ N) :
    (∑' n : ℕ, (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  have hsumm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ 2) := by
    have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 one_lt_two
    refine ((summable_nat_add_iff (N + 1)).2 hbase).congr fun n ↦ ?_
    congr 2
  refine hsumm.tsum_le_of_sum_le fun s ↦ ?_
  let M : ℕ := s.sup id + 1
  have hs_sub : s ⊆ Finset.range M := fun n hn ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  calc ∑ n ∈ s, (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ 2
      ≤ ∑ n ∈ Finset.range M, (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ by positivity
    _ ≤ ∑ n ∈ Finset.range M, (1 / ((n + N : ℕ) : ℝ) - 1 / ((n + N + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hnN : (0 : ℝ) < ((n + N : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
        have hnN1 : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
        have hdiff : 1 / ((n + N : ℕ) : ℝ) - 1 / ((n + N + 1 : ℕ) : ℝ) =
            1 / (((n + N : ℕ) : ℝ) * ((n + N + 1 : ℕ) : ℝ)) := by
          field_simp [hnN.ne', hnN1.ne']
          push_cast
          ring
        rw [hdiff]
        refine one_div_le_one_div_of_le (mul_pos hnN hnN1) ?_
        rw [sq]
        refine mul_le_mul_of_nonneg_right ?_ hnN1.le
        exact_mod_cast Nat.le_succ (n + N)
    _ = 1 / (N : ℝ) - 1 / ((M + N : ℕ) : ℝ) := by
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
    _ ≤ 1 / (N : ℝ) := sub_le_self _ (by positivity)

private lemma tail_tprod_norm_le {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    {d M : ℝ} (hd : 0 < d) (hM0 : 0 ≤ M)
    (hbound : ∀ (n : ℕ) (z : ℂ), 2 * d * (M + 1) ≤ ((n + 1 : ℕ) : ℝ) →
      ‖canonicalProductTerm a z n - 1‖ ≤
        4 * d ^ 2 * (‖z‖ ^ 2 + 2 * M * ‖z‖) / ((n + 1 : ℕ) : ℝ) ^ 2)
    (z : ℂ) (N : ℕ) (hN1 : 1 ≤ N)
    (hNM : 2 * d * (M + 1) ≤ (N : ℝ)) (hNz : 2 * d * ‖z‖ ≤ (N : ℝ)) :
    ‖∏' n : ℕ, canonicalProductTerm a z (n + N)‖ ≤
      Real.exp ((2 * d + 8 * d ^ 2 * M) * ‖z‖) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨C, hC, hC_eq⟩ : ∃ C : ℝ, 0 ≤ C ∧ C = 4 * d ^ 2 * (‖z‖ ^ 2 + 2 * M * ‖z‖) :=
    ⟨_, by positivity, rfl⟩
  have hu_sum : Summable (fun n : ℕ ↦ C / ((n + N + 1 : ℕ) : ℝ) ^ 2) := by
    have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 one_lt_two
    refine (((summable_nat_add_iff (N + 1)).2 hbase).mul_left C).congr fun n ↦ ?_
    rw [mul_one_div]
    congr 2
  let g : ℕ → ℂ := fun n ↦ canonicalProductTerm a z (n + N)
  have hm_shift : Multipliable g :=
    multipliable_canonicalProductTerm_shift ha hmono hzero z N
  have hnorm_le : ∀ n : ℕ,
      ‖g n‖ ≤ Real.exp (C / ((n + N + 1 : ℕ) : ℝ) ^ 2) := by
    intro n
    have hk : 2 * d * (M + 1) ≤ ((n + N + 1 : ℕ) : ℝ) := by
      have h1 : (N : ℝ) ≤ ((n + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ n + N + 1)
      linarith
    have hsub : ‖g n - 1‖ ≤ C / ((n + N + 1 : ℕ) : ℝ) ^ 2 := by
      rw [hC_eq]
      exact hbound (n + N) z hk
    have htri : ‖g n‖ ≤ ‖g n - 1‖ + 1 := by
      simpa only [add_sub_cancel, norm_one, add_comm] using norm_add_le (1 : ℂ) (g n - 1)
    exact (htri.trans (add_le_add_left hsub 1)).trans (Real.add_one_le_exp _)
  have htend_norm : Tendsto (fun s : Finset ℕ ↦ ∏ n ∈ s, ‖g n‖) atTop (𝓝 ‖∏' n : ℕ, g n‖) := by
    have ht1 := hm_shift.hasProd.norm
    refine ht1.congr fun s ↦ ?_
    simp only [norm_prod]
  have htprod_le : ‖∏' n : ℕ, g n‖ ≤
      Real.exp (∑' n : ℕ, C / ((n + N + 1 : ℕ) : ℝ) ^ 2) := by
    refine le_of_tendsto' htend_norm fun s ↦ ?_
    calc ∏ n ∈ s, ‖g n‖
        ≤ ∏ n ∈ s, Real.exp (C / ((n + N + 1 : ℕ) : ℝ) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun n _ ↦ hnorm_le n
      _ = Real.exp (∑ n ∈ s, C / ((n + N + 1 : ℕ) : ℝ) ^ 2) := (Real.exp_sum s _).symm
      _ ≤ Real.exp (∑' n : ℕ, C / ((n + N + 1 : ℕ) : ℝ) ^ 2) :=
          Real.exp_le_exp.2 (hu_sum.sum_le_tsum s fun _ _ ↦ by positivity)
  have htsum_u : (∑' n : ℕ, C / ((n + N + 1 : ℕ) : ℝ) ^ 2) ≤ C * (1 / (N : ℝ)) := by
    have heq : (∑' n : ℕ, C / ((n + N + 1 : ℕ) : ℝ) ^ 2) =
        C * ∑' n : ℕ, (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← tsum_mul_left]
      congr 1
      ext n
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (tsum_inv_sq_shift_le N hN1) hC
  have hsq_le : ‖z‖ ^ 2 / (N : ℝ) ≤ ‖z‖ / (2 * d) := by
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
    · rw [← hz0]; simp
    · rw [div_le_div_iff₀ hNpos (by positivity)]
      calc ‖z‖ ^ 2 * (2 * d) = ‖z‖ * (2 * d * ‖z‖) := by ring
        _ ≤ ‖z‖ * (N : ℝ) := mul_le_mul_of_nonneg_left hNz hzpos.le
  have hlin_le : 2 * M * ‖z‖ / (N : ℝ) ≤ 2 * M * ‖z‖ :=
    div_le_self (by positivity) (by exact_mod_cast hN1 : (1 : ℝ) ≤ (N : ℝ))
  have hexp_bound : C * (1 / (N : ℝ)) ≤ (2 * d + 8 * d ^ 2 * M) * ‖z‖ := by
    have heq : C * (1 / (N : ℝ)) = 4 * d ^ 2 * (‖z‖ ^ 2 / (N : ℝ) + 2 * M * ‖z‖ / (N : ℝ)) := by
      rw [hC_eq]; ring
    rw [heq]
    calc 4 * d ^ 2 * (‖z‖ ^ 2 / (N : ℝ) + 2 * M * ‖z‖ / (N : ℝ))
        ≤ 4 * d ^ 2 * (‖z‖ / (2 * d) + 2 * M * ‖z‖) := by gcongr
      _ = (2 * d + 8 * d ^ 2 * M) * ‖z‖ := by field_simp [hd.ne']; ring
  exact htprod_le.trans (Real.exp_le_exp.2 (htsum_u.trans hexp_bound))

private lemma head_prod_norm_le {a : ℤ → ℝ} (hzero : ∀ n : ℤ, a n ≠ 0)
    {d M : ℝ} (hd : 0 < d) (hM : ∀ m : ℤ, |a m - (m : ℝ) / d| ≤ M)
    {m₀ K : ℕ} (hm₀_bound : 2 * d * (M + 1) ≤ (m₀ : ℝ))
    (z : ℂ) (hKz : 2 * d * ‖z‖ ≤ (K : ℝ)) :
    ‖∏ k ∈ Finset.Icc (-((K + m₀ : ℕ) : ℤ)) ((K + m₀ : ℕ) : ℤ), (1 - z / (a k : ℂ))‖ ≤
      Real.exp (2 * (((K + m₀ : ℕ) : ℝ) + (K : ℝ))) *
        Real.exp ((∑ k ∈ Finset.Icc (-(m₀ : ℤ)) (m₀ : ℤ), |a k|⁻¹) * ‖z‖) := by
  let N : ℕ := K + m₀
  let S_in : Finset ℤ := Finset.Icc (-(m₀ : ℤ)) (m₀ : ℤ)
  let S_out : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ) \ S_in
  have hS_in_sub : S_in ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
    Finset.Icc_subset_Icc (by omega) (by omega)
  have hhead_split :
      ‖∏ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - z / (a k : ℂ))‖ =
        (∏ k ∈ S_out, ‖1 - z / (a k : ℂ)‖) * (∏ k ∈ S_in, ‖1 - z / (a k : ℂ)‖) := by
    rw [← Finset.prod_sdiff hS_in_sub, norm_mul, norm_prod, norm_prod]
  have hSin_le : (∏ k ∈ S_in, ‖1 - z / (a k : ℂ)‖) ≤
      Real.exp ((∑ k ∈ S_in, |a k|⁻¹) * ‖z‖) := by
    calc ∏ k ∈ S_in, ‖1 - z / (a k : ℂ)‖
        ≤ ∏ k ∈ S_in, Real.exp (|a k|⁻¹ * ‖z‖) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
          have htri : ‖1 - z / (a k : ℂ)‖ ≤ |a k|⁻¹ * ‖z‖ + 1 := by
            calc ‖1 - z / (a k : ℂ)‖
                ≤ ‖(1 : ℂ)‖ + ‖z / (a k : ℂ)‖ := norm_sub_le _ _
              _ = |a k|⁻¹ * ‖z‖ + 1 := by
                  rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul,
                    add_comm]
          exact htri.trans (Real.add_one_le_exp _)
      _ = Real.exp (∑ k ∈ S_in, |a k|⁻¹ * ‖z‖) := (Real.exp_sum S_in _).symm
      _ = Real.exp ((∑ k ∈ S_in, |a k|⁻¹) * ‖z‖) := by rw [← Finset.sum_mul]
  let g : ℕ → ℝ := fun j ↦ 1 + (K : ℝ) / ((j + 1 : ℕ) : ℝ)
  have hg_ge1 : ∀ j : ℕ, 1 ≤ g j := fun j ↦ by
    dsimp only [g]
    have hnonneg : (0 : ℝ) ≤ (K : ℝ) / ((j + 1 : ℕ) : ℝ) :=
      div_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg (j + 1))
    linarith
  have hfactor_le : ∀ k ∈ S_out, ‖1 - z / (a k : ℂ)‖ ≤ g (k.natAbs - 1) := by
    intro k hk
    obtain ⟨_, hknot⟩ := Finset.mem_sdiff.1 hk
    simp only [S_in, Finset.mem_Icc, not_and_or, not_le] at hknot
    have hk_gt_m₀ : m₀ < k.natAbs := by omega
    have hk_sub : k.natAbs - 1 + 1 = k.natAbs := by omega
    have hk_nat_pos : (0 : ℝ) < (k.natAbs : ℝ) := Nat.cast_pos.2 (by omega)
    have habs_k : |(k : ℝ)| = (k.natAbs : ℝ) := by
      cases k with
      | ofNat m => simp
      | negSucc m =>
        simp only [Int.natAbs_negSucc, Int.cast_negSucc]
        rw [abs_neg, abs_of_nonneg (by positivity)]
    have hkd : M + 1 ≤ (k.natAbs : ℝ) / (2 * d) := by
      rw [le_div_iff₀ (by positivity)]
      have hm₀_le : (m₀ : ℝ) ≤ (k.natAbs : ℝ) := Nat.cast_le.2 hk_gt_m₀.le
      linarith
    have hak_low : (k.natAbs : ℝ) / (2 * d) ≤ |a k| := by
      have hφ := abs_le.1 (hM k)
      have hk_half : (k.natAbs : ℝ) / (2 * d) + (k.natAbs : ℝ) / (2 * d) =
          (k.natAbs : ℝ) / d := by field_simp [hd.ne']; ring
      rcases lt_or_ge (k : ℝ) 0 with hkneg | hkpos
      · have hk_eq : (k : ℝ) = -(k.natAbs : ℝ) := by
          rw [← habs_k, abs_of_neg hkneg, neg_neg]
        have h1 : a k ≤ -((k.natAbs : ℝ) / (2 * d)) := by
          have : (k : ℝ) / d = -((k.natAbs : ℝ) / d) := by rw [hk_eq]; ring
          linarith
        linarith [neg_le_abs (a k)]
      · have hk_eq : (k : ℝ) = (k.natAbs : ℝ) := by rw [← habs_k, abs_of_nonneg hkpos]
        have h1 : (k.natAbs : ℝ) / (2 * d) ≤ a k := by
          have : (k : ℝ) / d = (k.natAbs : ℝ) / d := by rw [hk_eq]
          linarith
        exact h1.trans (le_abs_self _)
    have hak_pos : 0 < |a k| := abs_pos.2 (hzero k)
    have htri : ‖1 - z / (a k : ℂ)‖ ≤ 1 + ‖z‖ / |a k| := by
      calc ‖1 - z / (a k : ℂ)‖
          ≤ ‖(1 : ℂ)‖ + ‖z / (a k : ℂ)‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ / |a k| := by
            rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hdiv1 : ‖z‖ / |a k| ≤ ‖z‖ / ((k.natAbs : ℝ) / (2 * d)) :=
      div_le_div_of_nonneg_left (norm_nonneg z) (by positivity) hak_low
    have hdiv2 : ‖z‖ / ((k.natAbs : ℝ) / (2 * d)) ≤ (K : ℝ) / (k.natAbs : ℝ) := by
      have heq : ‖z‖ / ((k.natAbs : ℝ) / (2 * d)) = (2 * d * ‖z‖) / (k.natAbs : ℝ) := by
        field_simp [hd.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right hKz hk_nat_pos.le
    dsimp only [g]
    rw [hk_sub]
    linarith
  let P_pos : Finset ℤ := Finset.Ioc 0 (N : ℤ)
  let P_neg : Finset ℤ := Finset.Ico (-(N : ℤ)) 0
  have hSout_sub : S_out ⊆ P_pos ∪ P_neg := by
    intro k hk
    obtain ⟨hkN, hknot⟩ := Finset.mem_sdiff.1 hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hkN
    simp only [S_in, Finset.mem_Icc, not_and_or, not_le] at hknot
    simp only [Finset.mem_union, P_pos, P_neg, Finset.mem_Ioc, Finset.mem_Ico]
    omega
  have hpos_prod : (∏ k ∈ P_pos, g (k.natAbs - 1)) = ∏ j ∈ Finset.range N, g j := by
    refine Finset.prod_bij (fun k _ ↦ k.natAbs - 1) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro k hk; obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.1 hk; exact Finset.mem_range.2 (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      obtain ⟨h1a, _⟩ := Finset.mem_Ioc.1 hk₁; obtain ⟨h2a, _⟩ := Finset.mem_Ioc.1 hk₂; omega
    · intro j hj; have hjN := Finset.mem_range.1 hj
      exact ⟨(j : ℤ) + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
  have hneg_prod : (∏ k ∈ P_neg, g (k.natAbs - 1)) = ∏ j ∈ Finset.range N, g j := by
    refine Finset.prod_bij (fun k _ ↦ k.natAbs - 1) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro k hk; obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk; exact Finset.mem_range.2 (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      obtain ⟨_, h1b⟩ := Finset.mem_Ico.1 hk₁; obtain ⟨_, h2b⟩ := Finset.mem_Ico.1 hk₂; omega
    · intro j hj; have hjN := Finset.mem_range.1 hj
      exact ⟨-((j : ℤ) + 1), Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint P_pos P_neg := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨h1, _⟩ := Finset.mem_Ioc.1 hk1; obtain ⟨_, h2⟩ := Finset.mem_Ico.1 hk2; omega
  have hSout_le : (∏ k ∈ S_out, ‖1 - z / (a k : ℂ)‖) ≤ Real.exp (2 * ((N : ℝ) + (K : ℝ))) := by
    calc ∏ k ∈ S_out, ‖1 - z / (a k : ℂ)‖
        ≤ ∏ k ∈ S_out, g (k.natAbs - 1) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfactor_le
      _ ≤ ∏ k ∈ P_pos ∪ P_neg, g (k.natAbs - 1) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hSout_sub
            (fun _ _ ↦ norm_nonneg _ |>.trans (hfactor_le _ ‹_›))
            (fun k _ _ ↦ hg_ge1 _)
      _ = (∏ j ∈ Finset.range N, g j) * (∏ j ∈ Finset.range N, g j) := by
          rw [Finset.prod_union hdisj, hpos_prod, hneg_prod]
      _ ≤ Real.exp ((N : ℝ) + (K : ℝ)) * Real.exp ((N : ℝ) + (K : ℝ)) :=
          mul_le_mul (choose_prod_le_exp N K) (choose_prod_le_exp N K) (by positivity)
            (Real.exp_nonneg _)
      _ = Real.exp (2 * ((N : ℝ) + (K : ℝ))) := by
          rw [← Real.exp_add]; ring_nf
  change ‖∏ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - z / (a k : ℂ))‖ ≤
    Real.exp (2 * ((N : ℝ) + (K : ℝ))) * Real.exp ((∑ k ∈ S_in, |a k|⁻¹) * ‖z‖)
  rw [hhead_split]
  exact mul_le_mul hSout_le hSin_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (Real.exp_nonneg _)

public section

/-- **Exponential type of the canonical product (Equation (9)):** for every monotone almost periodic
multiset `a : ℤ → ℝ` with `0 ∉ A`, there exist constants `C₁, C₂ ≥ 0` such that
`‖canonicalProduct a z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖)` for all `z : ℂ`. -/
theorem canonicalProduct_exponential_type {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ z : ℂ, ‖canonicalProduct a z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖) := by
  obtain ⟨d, M, hd, _, hM0, hM, hbound⟩ :=
    canonicalProductTerm_sub_one_explicit_bound ha hmono hzero
  let m₀ : ℕ := ⌈2 * d * (M + 1)⌉₊ + 1
  have hm₀1 : 1 ≤ m₀ := by omega
  have hm₀_bound : 2 * d * (M + 1) ≤ (m₀ : ℝ) := by
    have hfl := Nat.le_ceil (2 * d * (M + 1))
    have hcast : (m₀ : ℝ) = (⌈2 * d * (M + 1)⌉₊ : ℝ) + 1 := by simp [m₀]
    linarith
  let C_in : ℝ := ∑ k ∈ Finset.Icc (-(m₀ : ℤ)) (m₀ : ℤ), |a k|⁻¹
  have hC_in : 0 ≤ C_in := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.2 (abs_nonneg _)
  let C₁ : ℝ := Real.exp (2 * (m₀ : ℝ) + 4)
  let C₂ : ℝ := C_in + 8 * d + (2 * d + 8 * d ^ 2 * M)
  refine ⟨C₁, C₂, Real.exp_nonneg _, by positivity, fun z ↦ ?_⟩
  let K : ℕ := ⌈2 * d * ‖z‖⌉₊
  let N : ℕ := K + m₀
  have hN1 : 1 ≤ N := by omega
  have hNM : 2 * d * (M + 1) ≤ (N : ℝ) :=
    hm₀_bound.trans (Nat.cast_le.2 (Nat.le_add_left m₀ K))
  have hNz : 2 * d * ‖z‖ ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_add_right K m₀))
  have hsplit : canonicalProduct a z =
      (∏ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - z / (a k : ℂ))) *
        ∏' n : ℕ, canonicalProductTerm a z (n + N) := by
    rw [canonicalProduct_def, tprod_canonicalProductTerm_split ha hmono hzero z N,
      ← mul_assoc, prefix_prod_eq_Icc]
  have hhead := head_prod_norm_le hzero hd hM hm₀_bound z (Nat.le_ceil _)
  have htail := tail_tprod_norm_le ha hmono hzero hd hM0 hbound z N hN1 hNM hNz
  have hNK_bound : 2 * ((N : ℝ) + (K : ℝ)) ≤ 2 * (m₀ : ℝ) + 4 + 8 * d * ‖z‖ := by
    have hK_lt : (K : ℝ) ≤ 2 * d * ‖z‖ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hN_cast : (N : ℝ) = (K : ℝ) + (m₀ : ℝ) := by simp [N]
    linarith
  rw [hsplit, norm_mul]
  calc ‖∏ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - z / (a k : ℂ))‖ *
        ‖∏' n : ℕ, canonicalProductTerm a z (n + N)‖
      ≤ (Real.exp (2 * ((N : ℝ) + (K : ℝ))) * Real.exp (C_in * ‖z‖)) *
          Real.exp ((2 * d + 8 * d ^ 2 * M) * ‖z‖) :=
        mul_le_mul hhead htail (norm_nonneg _) (by positivity)
    _ ≤ (Real.exp (2 * (m₀ : ℝ) + 4 + 8 * d * ‖z‖) * Real.exp (C_in * ‖z‖)) *
          Real.exp ((2 * d + 8 * d ^ 2 * M) * ‖z‖) := by gcongr
    _ = C₁ * Real.exp (C₂ * ‖z‖) := by
        dsimp only [C₁, C₂]
        rw [Real.exp_add (2 * (m₀ : ℝ) + 4) (8 * d * ‖z‖), mul_assoc, mul_assoc,
          ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

end

/-! ### Logarithmic Derivative Expansion -/

private lemma logDeriv_one_sub_div {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ c) :
    logDeriv (fun w : ℂ ↦ 1 - w / c) z = (z - c)⁻¹ := by
  have hderiv : deriv (fun w : ℂ ↦ 1 - w / c) z = -c⁻¹ := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w / c) (0 - 1 / c) z :=
      (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).div_const c)
    rw [h1.deriv]
    ring
  rw [logDeriv_apply, hderiv]
  have hne : 1 - z / c ≠ 0 := by
    intro h0
    exact hz ((div_eq_one_iff_eq hc).1 (sub_eq_zero.1 h0).symm)
  field_simp [hc, hne]
  ring

private lemma logDeriv_canonicalProductTerm {a : ℤ → ℝ} (hzero : ∀ n : ℤ, a n ≠ 0)
    {z : ℂ} (hz : ∀ n : ℤ, z ≠ (a n : ℂ)) (n : ℕ) :
    logDeriv (fun w : ℂ ↦ canonicalProductTerm a w n) z =
      (z - (a ((n : ℤ) + 1) : ℂ))⁻¹ + (z - (a (-((n : ℤ) + 1)) : ℂ))⁻¹ := by
  have ha1 : (a ((n : ℤ) + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hzero _)
  have ha2 : (a (-((n : ℤ) + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hzero _)
  have hf1 : (1 - z / (a ((n : ℤ) + 1) : ℂ)) ≠ 0 := by
    intro h0
    exact hz ((n : ℤ) + 1) ((div_eq_one_iff_eq ha1).1 (sub_eq_zero.1 h0).symm)
  have hf2 : (1 - z / (a (-((n : ℤ) + 1)) : ℂ)) ≠ 0 := by
    intro h0
    exact hz (-((n : ℤ) + 1)) ((div_eq_one_iff_eq ha2).1 (sub_eq_zero.1 h0).symm)
  have heq : (fun w : ℂ ↦ canonicalProductTerm a w n) =
      (fun w : ℂ ↦ 1 - w / (a ((n : ℤ) + 1) : ℂ)) *
        (fun w : ℂ ↦ 1 - w / (a (-((n : ℤ) + 1)) : ℂ)) := rfl
  rw [heq, logDeriv_mul z hf1 hf2 (by fun_prop) (by fun_prop),
    logDeriv_one_sub_div ha1 (hz _), logDeriv_one_sub_div ha2 (hz _)]

public section

/-- **Logarithmic derivative of the canonical product (Equations (10), (11)):** for every
monotone almost periodic multiset `a : ℤ → ℝ` with `0 ∉ A` and every `z : ℂ` outside `A`,
`deriv (canonicalProduct a) z / canonicalProduct a z` equals
`(z - a_0)⁻¹ + ∑'_{n ≥ 0} ((z - a_{n+1})⁻¹ + (z - a_{-(n+1)})⁻¹)`. -/
theorem canonicalProduct_logDeriv {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0) {z : ℂ} (hz : ∀ n : ℤ, z ≠ (a n : ℂ)) :
    deriv (canonicalProduct a) z / canonicalProduct a z =
      (z - (a 0 : ℂ))⁻¹ +
        ∑' n : ℕ, ((z - (a ((n : ℤ) + 1) : ℂ))⁻¹ + (z - (a (-((n : ℤ) + 1)) : ℂ))⁻¹) := by
  have ha0 : (a 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hzero 0)
  have hhead_ne : (1 - z / (a 0 : ℂ)) ≠ 0 := by
    intro h0
    exact hz 0 ((div_eq_one_iff_eq ha0).1 (sub_eq_zero.1 h0).symm)
  have htail_ne : (∏' n : ℕ, canonicalProductTerm a z n) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := (tprod_canonicalProductTerm_eq_zero_iff ha hmono hzero z).1 h0
    rw [canonicalProductTerm_eq_zero_iff hzero] at hn
    rcases hn with hpos | hneg
    · exact hz ((n : ℤ) + 1) hpos
    · exact hz (-((n : ℤ) + 1)) hneg
  have hterm_ne : ∀ n : ℕ, canonicalProductTerm a z n ≠ 0 := by
    intro n hn
    rw [canonicalProductTerm_eq_zero_iff hzero] at hn
    rcases hn with hpos | hneg
    · exact hz ((n : ℤ) + 1) hpos
    · exact hz (-((n : ℤ) + 1)) hneg
  have hsum : Summable (fun n : ℕ ↦ logDeriv (fun w : ℂ ↦ canonicalProductTerm a w n) z) := by
    refine (corollary1_symm_summable ha hmono hz).congr fun n ↦ ?_
    exact (logDeriv_canonicalProductTerm hzero hz n).symm
  have hm_loc : MultipliableLocallyUniformlyOn (fun n w ↦ canonicalProductTerm a w n) Set.univ :=
    ⟨_, hasProdLocallyUniformlyOn_of_locally_summable (differentiable_canonicalProductTerm a)
      fun _ hR ↦ canonicalProductTerm_locally_summable ha hmono hzero hR⟩
  have hprod_eq : canonicalProduct a =
      (fun w : ℂ ↦ 1 - w / (a 0 : ℂ)) * (fun w : ℂ ↦ ∏' n : ℕ, canonicalProductTerm a w n) :=
    funext fun w ↦ canonicalProduct_def a w
  rw [← logDeriv_apply, hprod_eq,
    logDeriv_mul z hhead_ne htail_ne (by fun_prop)
      ((differentiable_tprod_of_locally_summable (differentiable_canonicalProductTerm a)
        fun _ hR ↦ canonicalProductTerm_locally_summable ha hmono hzero hR) z),
    logDeriv_one_sub_div ha0 (hz 0),
    logDeriv_tprod_eq_tsum isOpen_univ (Set.mem_univ z) hterm_ne
      (fun n ↦ (differentiable_canonicalProductTerm a n).differentiableOn) hsum hm_loc htail_ne]
  congr 1
  refine tsum_congr fun n ↦ ?_
  exact logDeriv_canonicalProductTerm hzero hz n

end

end Papers.arxiv_2308_07585
