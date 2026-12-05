module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Serdyuk, Tetiana Stepaniuk,
   "Uniform approximations by Fourier sums on the sets of convolutions of periodic functions of
   high smoothness", arXiv:2301.02017, https://arxiv.org/abs/2301.02017. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02017.MainTheorems

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Kolmogorov–Nikolskii Asymptotics for Analytic and Entire Function Classes

This module formalizes Section 3 of
`arXiv:2301.02017`, deriving uniform remainder estimates and asymptotic equalities for the
Kolmogorov–Nikolskii constant `kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β)` on classes
of analytic and entire periodic functions:

* Ratio-test summability `dAlembertClass.summable_nat_mul` and membership of generalized Poisson
  sequences `generalizedPoissonSeq_mem_dAlembertClass_zero` (`r > 1`),
  `generalizedPoissonSeq_one_mem_dAlembertClass` (`r = 1`).
* Corollary 1 (`cor1_uniform`, `dAlembertClass_zero_tail_tendsto`, `cor1_asymptotic`, `cor1`):
  uniform estimate `\eqref{f12}` and asymptotic equality as `n → ∞` for `ψ ∈ dAlembertClass 0`.
* Corollary `cor01` (`generalizedPoisson_tail_bound`, `cor01`): explicit exponential remainder
  estimate `\eqref{f41}` for `generalizedPoissonUnitBall α r β` (`r > 1`, `α > 0`).
* Corollary 2 (`cor2`): exact formula `\eqref{f31}` for classical Poisson unit-ball classes
  `generalizedPoissonUnitBall α 1 β` (`α > 0`).
* Stepanets–Serdyuk (2000) Lemma 1 (`stepanets_serdyuk_lemma1`), tail approximation
  (`dAlembert_tail_approx`), and Corollary `corDq` (`\eqref{Estimate_corDq}`) via `dAlembertEps`.

## Source correspondence

* `main.tex` (`arXiv:2301.02017`, Section 3,
  , , , ,
  , , , , ).

## Formalization Notes

None (line 885 prose writes `e^{-\alpha k^{-r}}` and line 864 writes `k = 1` instead of
`k = n + 1` in display notation; the formal statements follow the consistent expressions
`e^{-\alpha k^r}` of `\eqref{f41}` and `\sum_{k=n+1}^\infty k\psi(k)` of `\eqref{f12}`).
-/

namespace Papers.arxiv_2301_02017

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Finset Real

public section

local instance instFactTwoPiPosAnalyticClasses : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. d'Alembert Condition, Ratio Test, and Generalized Poisson Sequences -/

private lemma rpow_add_one_sub_ge {r x : ℝ} (hr : 1 < r) (hx : 0 ≤ x) :
    r * x ^ (r - 1) ≤ (x + 1) ^ r - x ^ r := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (Set.Icc x (x + 1)) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo x (x + 1), HasDerivAt (fun u : ℝ ↦ u ^ r) (r * t ^ (r - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (p := r) (Or.inl (lt_of_le_of_lt hx ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ r)
    (fun t ↦ r * t ^ (r - 1)) (by linarith) hcont hderiv
  have hpow : x ^ (r - 1) ≤ c ^ (r - 1) := Real.rpow_le_rpow hx hc.1.le (sub_nonneg.mpr hr.le)
  have hdiff : ((x + 1) ^ r - x ^ r) / (x + 1 - x) = (x + 1) ^ r - x ^ r := by ring
  rw [hdiff] at hslope
  calc r * x ^ (r - 1) ≤ r * c ^ (r - 1) := mul_le_mul_of_nonneg_left hpow (by linarith)
    _ = (x + 1) ^ r - x ^ r := hslope

/-- Any `ψ ∈ dAlembertClass q` with `0 ≤ q < 1` satisfies `Summable fun k : ℕ ↦ (k : ℝ) * ψ k`. -/
theorem dAlembertClass.summable_nat_mul {ψ : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hψ : ψ ∈ dAlembertClass q) : Summable fun k : ℕ ↦ (k : ℝ) * ψ k := by
  obtain ⟨hpos, hlim⟩ := (mem_dAlembertClass_iff q ψ).mp hψ
  let r : ℝ := (q + 1) / 2
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hqr : q < r := by dsimp only [r]; linarith
  have hnat_ratio : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    push_cast; field_simp [hk0]
  have hmul_lim :
      Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) * ψ (k + 1)) / ((k : ℝ) * ψ k)) atTop (𝓝 q) := by
    have hprod := hnat_ratio.mul hlim
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    ring
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hmul_lim.eventually_le_const hqr)
  let N : ℕ := max N0 1
  have hstep : ∀ k : ℕ, N ≤ k → ((k + 1 : ℕ) : ℝ) * ψ (k + 1) ≤ r * ((k : ℝ) * ψ k) := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans (le_max_right N0 1) hk
    exact (div_le_iff₀ (mul_pos (by exact_mod_cast hk1) (hpos k hk1))).mp
      (hN0 k (le_trans (le_max_left N0 1) hk))
  have hgeom : ∀ m : ℕ, ((m + N : ℕ) : ℝ) * ψ (m + N) ≤ ((N : ℝ) * ψ N) * r ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hstep (m + N) (Nat.le_add_left N m)
      have h2 : m + 1 + N = m + N + 1 := by omega
      rw [h2]
      calc ((m + N + 1 : ℕ) : ℝ) * ψ (m + N + 1) ≤ r * (((m + N : ℕ) : ℝ) * ψ (m + N)) := h1
        _ ≤ r * (((N : ℝ) * ψ N) * r ^ m) := mul_le_mul_of_nonneg_left ih hr0
        _ = ((N : ℝ) * ψ N) * r ^ (m + 1) := by rw [pow_succ]; ring
  have hshift : Summable fun m : ℕ ↦ ((m + N : ℕ) : ℝ) * ψ (m + N) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (Nat.cast_nonneg _) (hpos (m + N) (by omega)).le)
      hgeom ((summable_geometric_of_lt_one hr0 hr1).mul_left ((N : ℝ) * ψ N))
  exact (summable_nat_add_iff N).mp hshift

/-- Generalized Poisson sequence `generalizedPoissonSeq α r` lies in `dAlembertClass 0` for
`0 < α` and `1 < r`. -/
theorem generalizedPoissonSeq_mem_dAlembertClass_zero {α r : ℝ} (hα : 0 < α) (hr : 1 < r) :
    generalizedPoissonSeq α r ∈ dAlembertClass 0 := by
  rw [mem_dAlembertClass_iff]
  refine ⟨fun k _ ↦ by rw [generalizedPoissonSeq_apply]; exact Real.exp_pos _, ?_⟩
  have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (r - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hr)).comp tendsto_natCast_atTop_atTop
  have hexp_lim : Tendsto (fun k : ℕ ↦ Real.exp (-α * r * (k : ℝ) ^ (r - 1))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun k : ℕ ↦ -(α * r * (k : ℝ) ^ (r - 1))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp <|
        (hpow.const_mul_atTop (mul_pos hα (by linarith))).congr fun k ↦ by ring
    exact Real.tendsto_exp_atBot.comp (hneg.congr fun k ↦ by ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_lim
    (fun k ↦ by rw [generalizedPoissonSeq_apply, generalizedPoissonSeq_apply]; positivity)
    (fun k ↦ ?_)
  rw [generalizedPoissonSeq_apply, generalizedPoissonSeq_apply, ← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have hmvt := rpow_add_one_sub_ge hr (Nat.cast_nonneg k)
  push_cast
  nlinarith

/-- For every real parameter `α`, `generalizedPoissonSeq α 1` lies in
`dAlembertClass (Real.exp (-α))` (with `Real.exp (-α) < 1` when `0 < α`). -/
theorem generalizedPoissonSeq_one_mem_dAlembertClass (α : ℝ) :
    generalizedPoissonSeq α 1 ∈ dAlembertClass (Real.exp (-α)) := by
  rw [mem_dAlembertClass_iff]
  refine ⟨fun k _ ↦ by rw [generalizedPoissonSeq_apply]; exact Real.exp_pos _, ?_⟩
  have hconst : (fun k : ℕ ↦
      generalizedPoissonSeq α 1 (k + 1) / generalizedPoissonSeq α 1 k) =
      fun _ ↦ Real.exp (-α) := by
    ext k
    rw [generalizedPoissonSeq_apply, generalizedPoissonSeq_apply, ← Real.exp_sub]
    congr 1; push_cast; simp only [Real.rpow_one]; ring
  rw [hconst]
  exact tendsto_const_nhds

/-! ### 2. Corollary 1: Uniform Estimate and Asymptotics for $\mathcal{D}_0$ -/

/-- Uniform estimate `\eqref{f12}` (first part of Corollary `\ref{cor1}`): for `ψ ≥ 0` with
`Summable (k * ψ k)`, `β : ℝ`, and `1 ≤ n`,
`kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β) =
  (1 / π) * ψ n + (C / n) * ∑' k, (k + n + 1) * ψ (k + n + 1)` with `-1 ≤ C ≤ 1 / π`. -/
theorem cor1_uniform {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, (-1 ≤ C ∧ C ≤ 1 / Real.pi) ∧
      kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β) =
        (1 / Real.pi) * ψ n +
          (C / (n : ℝ)) * ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * ψ (k + n + 1) := by
  obtain ⟨Θ₂, ⟨hΘlo, hΘhi⟩, hthm1⟩ := theorem1 hnonneg hsum β hn
  have hψ : Summable ψ := summable_of_nat_mul_summable hnonneg hsum
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let A₁ : ℝ := ∑' k : ℕ, ψ (k + (n + 1))
  let B₁ : ℝ := ∑' k : ℕ, (k : ℝ) * ψ (k + n)
  let T₁ : ℝ := ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * ψ (k + n + 1)
  have hA₁_nn : 0 ≤ A₁ := tsum_nonneg fun k ↦ hnonneg (k + (n + 1)) (by omega)
  have hB₁_nn : 0 ≤ B₁ := tsum_nonneg fun k ↦ by
    by_cases hk : k = 0 <;> [simp [hk]; exact mul_nonneg (Nat.cast_nonneg k) (hnonneg _ (by omega))]
  have hsA₁ : Summable fun k : ℕ ↦ ψ (k + (n + 1)) := (summable_nat_add_iff (n + 1)).mpr hψ
  have hsB₁ : Summable fun k : ℕ ↦ (k : ℝ) * ψ (k + n) :=
    summable_mul_shift_of_nat_mul_summable hnonneg hsum n
  have hB₁_shift : B₁ = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ψ (k + (n + 1)) := by
    dsimp only [B₁]
    rw [hsB₁.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add]
    exact tsum_congr fun k ↦ by simp [Nat.add_assoc, Nat.add_comm 1 n]
  have hT₁_eq : T₁ = (n : ℝ) * A₁ + B₁ := by
    have hs1 : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ψ (k + (n + 1)) :=
      ((summable_nat_add_iff 1).mpr hsB₁).congr fun k ↦ by simp [Nat.add_assoc, Nat.add_comm 1 n]
    have hsplit : (fun k : ℕ ↦ ((k + n + 1 : ℕ) : ℝ) * ψ (k + n + 1)) =
        fun k : ℕ ↦ (n : ℝ) * ψ (k + (n + 1)) + ((k + 1 : ℕ) : ℝ) * ψ (k + (n + 1)) := by
      ext k; rw [show k + n + 1 = k + (n + 1) by omega]; push_cast; ring
    dsimp only [T₁]
    rw [hsplit, (hsA₁.mul_left (n : ℝ)).tsum_add hs1, tsum_mul_left, ← hB₁_shift]
  have hkn_split : kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β) =
      (1 / Real.pi) * ψ n + ((1 / Real.pi) * A₁ + (Θ₂ / (n : ℝ)) * B₁) := by
    rw [hthm1, tsum_psi_add_one hψ n]
    ring
  have hT₁_nn : 0 ≤ T₁ := by rw [hT₁_eq]; positivity
  by_cases hT₁0 : T₁ = 0
  · have hA₁0 : A₁ = 0 := by nlinarith
    have hB₁0 : B₁ = 0 := by nlinarith
    have hsum0 : (∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * ψ (k + n + 1)) = 0 := hT₁0
    refine ⟨0, ⟨by norm_num, by positivity⟩, ?_⟩
    rw [hkn_split, hA₁0, hB₁0, hsum0]; ring
  · have hT₁_pos : 0 < T₁ := lt_of_le_of_ne hT₁_nn (Ne.symm hT₁0)
    let num : ℝ := (1 / Real.pi) * ((n : ℝ) * A₁) + Θ₂ * B₁
    refine ⟨num / T₁, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hT₁_pos]
      have h1 : -B₁ ≤ Θ₂ * B₁ := by nlinarith
      have h2 : 0 ≤ (n : ℝ) * A₁ := mul_nonneg hn_pos.le hA₁_nn
      have h3 : 0 ≤ (1 / Real.pi) * ((n : ℝ) * A₁) := mul_nonneg (by positivity) h2
      dsimp only [num]; rw [hT₁_eq]; linarith
    · rw [div_le_iff₀ hT₁_pos]
      have h1 : Θ₂ * B₁ ≤ (1 / Real.pi) * B₁ :=
        mul_le_mul_of_nonneg_right (hΘhi.trans (by positivity)) hB₁_nn
      dsimp only [num]; rw [hT₁_eq]; nlinarith
    · rw [hkn_split]; congr 1
      change (1 / Real.pi) * A₁ + (Θ₂ / (n : ℝ)) * B₁ = (num / T₁ / (n : ℝ)) * T₁
      dsimp only [num]; field_simp [hT₁_pos.ne', hn_pos.ne']

/-- Asymptotic tail bound `\eqref{f12_111}`: for `ψ ∈ dAlembertClass 0`,
`(1 / n) * ∑' k, (k + n + 1) * ψ (k + n + 1) = o(ψ n)` as `n → ∞`. -/
theorem dAlembertClass_zero_tail_tendsto {ψ : ℕ → ℝ} (hψ : ψ ∈ dAlembertClass 0) :
    Tendsto (fun n : ℕ ↦
      ((1 / (n : ℝ)) * ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * ψ (k + n + 1)) / ψ n)
      atTop (𝓝 0) := by
  obtain ⟨hpos, hlim⟩ := (mem_dAlembertClass_iff 0 ψ).mp hψ
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  have hgeom : Summable fun m : ℕ ↦ ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by
    have h1 : Summable fun m : ℕ ↦ (m : ℝ) * (1 / 2 : ℝ) ^ m := by
      simpa using
        (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).summable
    have h2 : Summable fun m : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ m :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 2
    simpa [add_mul] using h1.add h2
  let K : ℝ := ∑' m : ℕ, ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m
  have hbound : ∀ᶠ n : ℕ in atTop,
      ((1 / (n : ℝ)) * ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * ψ (k + n + 1)) / ψ n ≤
        K * (ψ (n + 1) / ψ n) := by
    refine eventually_atTop.mpr ⟨max N0 1, fun (n : ℕ) hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right N0 1) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hψn_pos : 0 < ψ n := hpos n hn1
    have hψ_step : ∀ m : ℕ, ψ (m + n + 1) ≤ (1 / 2 : ℝ) ^ m * ψ (n + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hden : 0 < ψ (m + n + 1) := hpos _ (by omega)
        have hle := hN0 (m + n + 1) (by omega)
        rw [show m + n + 1 + 1 = m + 1 + n + 1 by omega] at hle
        have hrat : ψ (m + 1 + n + 1) ≤ (1 / 2 : ℝ) * ψ (m + n + 1) := (div_le_iff₀ hden).mp hle
        calc ψ (m + 1 + n + 1) ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * ψ (n + 1)) := by linarith
          _ = (1 / 2 : ℝ) ^ (m + 1) * ψ (n + 1) := by rw [pow_succ]; ring
    have hterm_le : ∀ m : ℕ, ((m + n + 1 : ℕ) : ℝ) * ψ (m + n + 1) ≤
        (n : ℝ) * (((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m) * ψ (n + 1) := by
      intro m
      have hcoeff : ((m + n + 1 : ℕ) : ℝ) ≤ (n : ℝ) * ((m : ℝ) + 2) := by
        have hnm : m ≤ n * m := Nat.le_mul_of_pos_left m hn1
        have hnat : m + n + 1 ≤ n * (m + 2) := by
          calc m + n + 1 ≤ n * m + n + n := by omega
            _ = n * (m + 2) := by ring
        exact_mod_cast hnat
      calc ((m + n + 1 : ℕ) : ℝ) * ψ (m + n + 1)
          ≤ ((n : ℝ) * ((m : ℝ) + 2)) * ((1 / 2 : ℝ) ^ m * ψ (n + 1)) :=
            mul_le_mul hcoeff (hψ_step m) (hpos _ (by omega)).le (by positivity)
        _ = (n : ℝ) * (((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m) * ψ (n + 1) := by ring
    have hsum_k : Summable fun m : ℕ ↦ ((m + n + 1 : ℕ) : ℝ) * ψ (m + n + 1) :=
      ((summable_nat_add_iff (n + 1)).mpr (dAlembertClass.summable_nat_mul le_rfl zero_lt_one
        hψ)).congr fun m ↦ by simp [Nat.add_assoc]
    have htsum_le :
        ∑' m : ℕ, ((m + n + 1 : ℕ) : ℝ) * ψ (m + n + 1) ≤ (n : ℝ) * K * ψ (n + 1) :=
      (hsum_k.tsum_le_tsum hterm_le ((hgeom.mul_left (n : ℝ)).mul_right (ψ (n + 1)))).trans_eq
        (by rw [tsum_mul_right, tsum_mul_left])
    calc ((1 / (n : ℝ)) * ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * ψ (k + n + 1)) / ψ n
        ≤ ((1 / (n : ℝ)) * ((n : ℝ) * K * ψ (n + 1))) / ψ n := by gcongr
      _ = K * (ψ (n + 1) / ψ n) := by field_simp [hn_pos.ne', hψn_pos.ne']
  have hzero_le : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) ≤ ((1 / (n : ℝ)) * ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * ψ (k + n + 1)) / ψ n :=
    eventually_atTop.mpr ⟨(1 : ℕ), fun (n : ℕ) hn ↦ div_nonneg (mul_nonneg (by positivity)
      (tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hpos _ (by omega)).le))
      (hpos n hn).le⟩
  have hrhs_lim : Tendsto (fun n : ℕ ↦ K * (ψ (n + 1) / ψ n)) atTop (𝓝 0) := by
    simpa using hlim.const_mul K
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim hzero_le hbound

/-- Asymptotic equality of Corollary `\ref{cor1}`: when `ψ ∈ dAlembertClass 0`,
`Real.pi * kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β) / ψ n → 1` as `n → ∞`. -/
theorem cor1_asymptotic {ψ : ℕ → ℝ} (hψ : ψ ∈ dAlembertClass 0) (β : ℝ) :
    Tendsto (fun n : ℕ ↦ (Real.pi * kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β)) / ψ n)
      atTop (𝓝 1) := by
  have hpos := ((mem_dAlembertClass_iff 0 ψ).mp hψ).1
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k := fun k hk ↦ (hpos k hk).le
  have hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k :=
    dAlembertClass.summable_nat_mul le_rfl zero_lt_one hψ
  let err : ℕ → ℝ := fun n ↦
    ((1 / (n : ℝ)) * ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * ψ (k + n + 1)) / ψ n
  have hdiff_bound : ∀ᶠ n : ℕ in atTop,
      |(Real.pi * kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β)) / ψ n - 1| ≤
        Real.pi * err n := by
    refine eventually_atTop.mpr ⟨(1 : ℕ), fun (n : ℕ) hn ↦ ?_⟩
    obtain ⟨C, ⟨hClo, hChi⟩, hkn⟩ := cor1_uniform hnonneg hsum β hn
    have hCabs : |C| ≤ 1 := abs_le.mpr ⟨hClo, hChi.trans ((div_le_one Real.pi_pos).mpr
      (Real.two_le_pi.trans' (by norm_num)))⟩
    have hψn_pos : 0 < ψ n := hpos n hn
    have heq : (Real.pi * kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β)) / ψ n - 1 =
        Real.pi * C * err n := by
      rw [hkn]; dsimp only [err]; field_simp [Real.pi_ne_zero, hψn_pos.ne']; ring
    have herr_nn : 0 ≤ err n := div_nonneg (mul_nonneg (by positivity)
      (tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hnonneg _ (by omega)))) hψn_pos.le
    rw [heq, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg herr_nn]
    calc Real.pi * |C| * err n ≤ Real.pi * 1 * err n := by gcongr
      _ = Real.pi * err n := by ring
  have hpi_err : Tendsto (fun n : ℕ ↦ Real.pi * err n) atTop (𝓝 0) := by
    have h0 := (dAlembertClass_zero_tail_tendsto hψ).const_mul Real.pi
    rw [mul_zero] at h0
    exact h0
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      (Real.pi * kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β)) / ψ n - 1) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simpa only [Real.norm_eq_abs] using
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpi_err
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hdiff_bound
  simpa using hdiff_zero.add (tendsto_const_nhds (x := (1 : ℝ)))

/-- **Corollary 1** (, `\eqref{f12}`): uniform remainder estimate for nonnegative
`ψ` with `∑ k ψ(k) < ∞`, together with asymptotic equality when `ψ ∈ dAlembertClass 0`. -/
theorem cor1 {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) (β : ℝ) :
    (∀ {n : ℕ}, 1 ≤ n →
      ∃ C : ℝ, (-1 ≤ C ∧ C ≤ 1 / Real.pi) ∧
        kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β) =
          (1 / Real.pi) * ψ n +
            (C / (n : ℝ)) * ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * ψ (k + n + 1)) ∧
    (ψ ∈ dAlembertClass 0 →
      Tendsto (fun n : ℕ ↦
        (Real.pi * kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β)) / ψ n)
        atTop (𝓝 1)) :=
  ⟨fun hn ↦ cor1_uniform hnonneg hsum β hn, fun hψ ↦ cor1_asymptotic hψ β⟩

/-! ### 3. Corollary `cor01`: Exponential Tail Bound for $C^{\alpha, r}_{\beta, 1}$ ($r > 1$) -/

private lemma generalizedPoisson_antitoneOn {α r N : ℝ} (hα : 0 < α) (hr : 1 < r)
    (hN_pos : 0 < N) (hcond : 3 ≤ α * r * N ^ r) :
    AntitoneOn (fun t : ℝ ↦ t * Real.exp (-α * t ^ r)) (Set.Ici N) := by
  let g : ℝ → ℝ := fun t ↦ t * Real.exp (-α * t ^ r)
  let g' : ℝ → ℝ := fun t ↦ (1 - α * r * t ^ r) * Real.exp (-α * t ^ r)
  have hcont : ContinuousOn g (Set.Ici N) :=
    (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))))).continuousOn
  have hderiv : ∀ t ∈ interior (Set.Ici N), HasDerivWithinAt g (g' t) (interior (Set.Ici N)) t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := hN_pos.trans ht
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u ^ r))
        ((-α * (r * t ^ (r - 1))) * Real.exp (-α * t ^ r)) t := by
      simpa [mul_comm] using ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul (-α)).exp
    refine ((hasDerivAt_id t).mul hexp).hasDerivWithinAt.congr_deriv ?_
    have htr : t * t ^ (r - 1) = t ^ r := by
      calc t * t ^ (r - 1) = t ^ (1 : ℝ) * t ^ (r - 1) := by rw [Real.rpow_one]
        _ = t ^ (1 + (r - 1)) := (Real.rpow_add ht_pos 1 (r - 1)).symm
        _ = t ^ r := by ring_nf
    dsimp only [g']
    calc 1 * Real.exp (-α * t ^ r) + t * ((-α * (r * t ^ (r - 1))) * Real.exp (-α * t ^ r))
        = (1 - α * r * (t * t ^ (r - 1))) * Real.exp (-α * t ^ r) := by ring
      _ = (1 - α * r * t ^ r) * Real.exp (-α * t ^ r) := by rw [htr]
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici N) hcont hderiv fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have htr : N ^ r ≤ t ^ r := Real.rpow_le_rpow hN_pos.le ht.le (by linarith)
  have h3 : 3 ≤ α * r * t ^ r := hcond.trans (by gcongr)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le

private lemma generalizedPoisson_intervalIntegral_le {α r N R : ℝ} (hα : 0 < α) (hr : 1 < r)
    (hN_pos : 0 < N) (hNR : N ≤ R) (hcond : 3 ≤ α * r * N ^ r) :
    ∫ t in N..R, t * Real.exp (-α * t ^ r) ≤
      (3 * Real.exp (-α * N ^ r)) / (α * r * N ^ (r - 2)) := by
  let g : ℝ → ℝ := fun t ↦ t * Real.exp (-α * t ^ r)
  let u : ℝ → ℝ := fun t ↦ t ^ 2
  let u' : ℝ → ℝ := fun t ↦ 2 * t
  let v : ℝ → ℝ := fun t ↦ -Real.exp (-α * t ^ r)
  let v' : ℝ → ℝ := fun t ↦ α * r * t ^ (r - 1) * Real.exp (-α * t ^ r)
  have hu : ∀ x ∈ Set.uIcc N R, HasDerivAt u (u' x) x := fun x _ ↦ by
    simpa [u, u'] using hasDerivAt_pow 2 x
  have hv : ∀ x ∈ Set.uIcc N R, HasDerivAt v (v' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hNR] at hx
    have hx_pos : 0 < x := hN_pos.trans_le hx.1
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t ^ r))
        ((-α * (r * x ^ (r - 1))) * Real.exp (-α * x ^ r)) x := by
      simpa [mul_comm] using ((Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).const_mul (-α)).exp
    convert hexp.neg using 1
    dsimp only [v']; ring
  have hu'_int : IntervalIntegrable u' volume N R :=
    (continuous_const.mul continuous_id).intervalIntegrable N R
  have hv'_int : IntervalIntegrable v' volume N R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hNR]
    exact (continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : x ∈ Set.Icc N R) ↦
      Or.inl (hN_pos.trans_le hx.1).ne')).mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have huxvx_eq : (∫ x in N..R, u' x * v x) = -2 * ∫ x in N..R, g x := by
    rw [show (fun x : ℝ ↦ u' x * v x) = fun x : ℝ ↦ (-2) * g x from by ext x; simp [u', v, g]; ring]
    exact intervalIntegral.integral_const_mul _ _
  have huv_R : u R * v R ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) (neg_nonpos.mpr (Real.exp_pos _).le)
  have hibp_bound : ∫ x in N..R, u x * v' x ≤
      N ^ 2 * Real.exp (-α * N ^ r) + 2 * ∫ x in N..R, g x := by
    rw [hibp, huxvx_eq]; dsimp only [u, v] at huv_R ⊢; linarith
  have hg_int : IntervalIntegrable g volume N R :=
    (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))))).intervalIntegrable N R
  have hden_pos : 0 < α * r * N ^ r := by positivity
  have hpt : ∀ x ∈ Set.Icc N R, g x ≤ (1 / (α * r * N ^ r)) * (u x * v' x) := by
    intro x hx
    have hx_pos : 0 < x := hN_pos.trans_le hx.1
    have hxr : N ^ r ≤ x ^ r := Real.rpow_le_rpow hN_pos.le hx.1 (by linarith)
    have haxr_pos : 0 < α * r * x ^ r := by positivity
    have hxr_split : x * x ^ (r - 1) = x ^ r := by
      calc x * x ^ (r - 1) = x ^ (1 : ℝ) * x ^ (r - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (r - 1)) := (Real.rpow_add hx_pos 1 (r - 1)).symm
        _ = x ^ r := by ring_nf
    have heq : g x = (1 / (α * r * x ^ r)) * (u x * v' x) := by
      dsimp only [g, u, v']
      have hsq : x ^ 2 * (α * r * x ^ (r - 1) * Real.exp (-α * x ^ r)) =
          (α * r * (x * x ^ (r - 1))) * (x * Real.exp (-α * x ^ r)) := by ring
      rw [hsq, hxr_split]; field_simp [haxr_pos.ne']
    rw [heq]
    refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hden_pos (by gcongr)) ?_
    exact mul_nonneg (sq_nonneg x) (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg hx_pos.le _)) (Real.exp_pos _).le)
  have huv_int : IntervalIntegrable (fun x ↦ u x * v' x) volume N R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hNR]
    exact (continuousOn_pow 2).mul
      ((continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : x ∈ Set.Icc N R) ↦
        Or.inl (hN_pos.trans_le hx.1).ne')).mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))).continuousOn)
  have hint_step : ∫ x in N..R, g x ≤
      (1 / (α * r * N ^ r)) * (N ^ 2 * Real.exp (-α * N ^ r) + 2 * ∫ x in N..R, g x) :=
    (intervalIntegral.integral_mono_on hNR hg_int (huv_int.const_mul _) hpt).trans_eq
      (intervalIntegral.integral_const_mul _ _) |>.trans
      (mul_le_mul_of_nonneg_left hibp_bound (by positivity))
  have hsub_pos : 0 < α * r * N ^ r - 2 := by linarith
  have hmul_back : (α * r * N ^ r - 2) * ∫ x in N..R, g x ≤ N ^ 2 * Real.exp (-α * N ^ r) := by
    have hmul := mul_le_mul_of_nonneg_left hint_step hden_pos.le
    rw [show α * r * N ^ r * ((1 / (α * r * N ^ r)) *
        (N ^ 2 * Real.exp (-α * N ^ r) + 2 * ∫ x in N..R, g x)) =
        N ^ 2 * Real.exp (-α * N ^ r) + 2 * ∫ x in N..R, g x by field_simp [hden_pos.ne']] at hmul
    linarith
  have hdiv_step : ∫ x in N..R, g x ≤ (N ^ 2 * Real.exp (-α * N ^ r)) / (α * r * N ^ r - 2) :=
    (le_div_iff₀ hsub_pos).mpr (by linarith)
  have hN_split : N ^ r = N ^ 2 * N ^ (r - 2) := by
    calc N ^ r = N ^ ((2 : ℝ) + (r - 2)) := by ring_nf
      _ = N ^ (2 : ℝ) * N ^ (r - 2) := Real.rpow_add hN_pos 2 (r - 2)
      _ = N ^ 2 * N ^ (r - 2) := by norm_cast
  have hrat_le : (N ^ 2 * Real.exp (-α * N ^ r)) / (α * r * N ^ r - 2) ≤
      (3 * Real.exp (-α * N ^ r)) / (α * r * N ^ (r - 2)) := by
    rw [div_le_div_iff₀ hsub_pos (by positivity)]
    have hlhs : N ^ 2 * Real.exp (-α * N ^ r) * (α * r * N ^ (r - 2)) =
        Real.exp (-α * N ^ r) * (α * r * (N ^ 2 * N ^ (r - 2))) := by ring
    rw [hlhs, ← hN_split]
    nlinarith [Real.exp_pos (-α * N ^ r)]
  exact hdiv_step.trans hrat_le

/-- Reusable exponential tail bound `\eqref{f47}` for generalized Poisson sequences
(`r > 1`, `α > 0`, `1 ≤ n`, `(3 / (α * r)) ^ (1 / r) - 1 ≤ n`). -/
theorem generalizedPoisson_tail_bound {α r : ℝ} (hα : 0 < α) (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n)
    (hbound : (3 / (α * r)) ^ (1 / r) - 1 ≤ (n : ℝ)) :
    (1 / (n : ℝ)) *
        ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * generalizedPoissonSeq α r (k + n + 1) ≤
      3 * Real.exp (-α * (n : ℝ) ^ r) * Real.exp (-α * r * (n : ℝ) ^ (r - 1)) *
        (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2))) := by
  have hr_pos : 0 < r := by linarith
  have hcond : 3 ≤ α * r * ((n : ℝ) + 1) ^ r := by
    have h2 : ((3 / (α * r)) ^ (1 / r)) ^ r ≤ ((n : ℝ) + 1) ^ r :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) (by linarith) hr_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne', Real.rpow_one,
      div_le_iff₀ (mul_pos hα hr_pos)] at h2
    linarith
  let N : ℕ := n + 1
  have hN_cast : (N : ℝ) = (n : ℝ) + 1 := by push_cast [N]; ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcondN : 3 ≤ α * r * (N : ℝ) ^ r := hN_cast ▸ hcond
  let g : ℝ → ℝ := fun t ↦ t * Real.exp (-α * t ^ r)
  have hanti : AntitoneOn g (Set.Ici (N : ℝ)) :=
    generalizedPoisson_antitoneOn hα hr hN_pos hcondN
  have hpartial : ∀ M : ℕ, ∑ k ∈ Finset.range (M + 1), g (k + N : ℕ) ≤
      g (N : ℝ) + (3 * Real.exp (-α * (N : ℝ) ^ r)) / (α * r * (N : ℝ) ^ (r - 2)) := by
    intro M
    have hsplit : ∑ k ∈ Finset.range (M + 1), g (k + N : ℕ) =
        g (N : ℝ) + ∑ k ∈ Finset.range M, g ((N : ℝ) + ↑(k + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [zero_add, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by congr 1; push_cast; ring
    have hsum_int := (hanti.mono Set.Icc_subset_Ici_self).sum_le_integral (x₀ := (N : ℝ)) (a := M)
    have hint_le := generalizedPoisson_intervalIntegral_le hα hr hN_pos
      (le_add_of_nonneg_right (Nat.cast_nonneg M)) hcondN
    linarith
  have hsummable_all : Summable fun k : ℕ ↦ (k : ℝ) * generalizedPoissonSeq α r k :=
    dAlembertClass.summable_nat_mul le_rfl zero_lt_one
      (generalizedPoissonSeq_mem_dAlembertClass_zero hα hr)
  have hsummable_tail : Summable fun k : ℕ ↦ g (k + N : ℕ) :=
    ((summable_nat_add_iff N).mpr hsummable_all).congr fun k ↦ by
      dsimp only [g]; rw [generalizedPoissonSeq_apply]
  have htsum_eq :
      ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * generalizedPoissonSeq α r (k + n + 1) =
        ∑' k : ℕ, g (k + N : ℕ) :=
    tsum_congr fun k ↦ by
      dsimp only [g]; rw [generalizedPoissonSeq_apply, show k + n + 1 = k + N by omega]
  have htsum_le : ∑' k : ℕ, g (k + N : ℕ) ≤
      g (N : ℝ) + (3 * Real.exp (-α * (N : ℝ) ^ r)) / (α * r * (N : ℝ) ^ (r - 2)) :=
    le_of_tendsto (hsummable_tail.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall hpartial)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hN_div_n : (N : ℝ) / (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hn_pos, hN_cast]; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have h3_div_n : 3 / (n : ℝ) ≤ 3 := div_le_self (by norm_num) (by exact_mod_cast hn)
  have hmvt : r * (n : ℝ) ^ (r - 1) ≤ (N : ℝ) ^ r - (n : ℝ) ^ r := by
    rw [hN_cast]; exact rpow_add_one_sub_ge hr (Nat.cast_nonneg n)
  have hexp_split : Real.exp (-α * (N : ℝ) ^ r) ≤
      Real.exp (-α * (n : ℝ) ^ r) * Real.exp (-α * r * (n : ℝ) ^ (r - 1)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hcomb : (1 / (n : ℝ)) * ∑' k : ℕ, g (k + N : ℕ) ≤
      3 * Real.exp (-α * (N : ℝ) ^ r) * (1 + 1 / (α * r * (N : ℝ) ^ (r - 2))) := by
    have hmul := mul_le_mul_of_nonneg_left htsum_le (by positivity : 0 ≤ 1 / (n : ℝ))
    have hden_pos : 0 < α * r * (N : ℝ) ^ (r - 2) := by positivity
    have h1 : (1 / (n : ℝ)) * (g (N : ℝ) +
        (3 * Real.exp (-α * (N : ℝ) ^ r)) / (α * r * (N : ℝ) ^ (r - 2))) =
        ((N : ℝ) / (n : ℝ)) * Real.exp (-α * (N : ℝ) ^ r) +
          (3 / (n : ℝ)) * (Real.exp (-α * (N : ℝ) ^ r) / (α * r * (N : ℝ) ^ (r - 2))) := by
      dsimp only [g]; ring
    have h2 : ((N : ℝ) / (n : ℝ)) * Real.exp (-α * (N : ℝ) ^ r) +
        (3 / (n : ℝ)) * (Real.exp (-α * (N : ℝ) ^ r) / (α * r * (N : ℝ) ^ (r - 2))) ≤
        3 * Real.exp (-α * (N : ℝ) ^ r) * (1 + 1 / (α * r * (N : ℝ) ^ (r - 2))) := by
      have hA : ((N : ℝ) / (n : ℝ)) * Real.exp (-α * (N : ℝ) ^ r) ≤
          3 * Real.exp (-α * (N : ℝ) ^ r) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have hB : (3 / (n : ℝ)) * (Real.exp (-α * (N : ℝ) ^ r) / (α * r * (N : ℝ) ^ (r - 2))) ≤
          3 * (Real.exp (-α * (N : ℝ) ^ r) / (α * r * (N : ℝ) ^ (r - 2))) :=
        mul_le_mul_of_nonneg_right h3_div_n (by positivity)
      calc ((N : ℝ) / (n : ℝ)) * Real.exp (-α * (N : ℝ) ^ r) +
            (3 / (n : ℝ)) * (Real.exp (-α * (N : ℝ) ^ r) / (α * r * (N : ℝ) ^ (r - 2)))
          ≤ 3 * Real.exp (-α * (N : ℝ) ^ r) +
              3 * (Real.exp (-α * (N : ℝ) ^ r) / (α * r * (N : ℝ) ^ (r - 2))) :=
            add_le_add hA hB
        _ = 3 * Real.exp (-α * (N : ℝ) ^ r) * (1 + 1 / (α * r * (N : ℝ) ^ (r - 2))) := by ring
    linarith
  rw [htsum_eq]
  calc (1 / (n : ℝ)) * ∑' k : ℕ, g (k + N : ℕ)
      ≤ 3 * Real.exp (-α * (N : ℝ) ^ r) * (1 + 1 / (α * r * (N : ℝ) ^ (r - 2))) := hcomb
    _ ≤ 3 * (Real.exp (-α * (n : ℝ) ^ r) * Real.exp (-α * r * (n : ℝ) ^ (r - 1))) *
          (1 + 1 / (α * r * (N : ℝ) ^ (r - 2))) := by gcongr
    _ = 3 * Real.exp (-α * (n : ℝ) ^ r) * Real.exp (-α * r * (n : ℝ) ^ (r - 1)) *
          (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2))) := by rw [hN_cast]; ring

/-- **Corollary `cor01`** (, `\eqref{f41}`): for `r > 1`, `α > 0`, `β ∈ ℝ`, and
`n ≥ max 1 ((3 / (α * r)) ^ (1 / r) - 1)`,
`kolmogorovNikolskyFourier n (generalizedPoissonUnitBall α r β) =
  exp (-α n^r) * (1 / π + C * exp (-α r n^(r - 1)) * (1 + 1 / (α r (n + 1)^(r - 2))))`
with `|C| ≤ 3`. -/
theorem cor01 {α r : ℝ} (hα : 0 < α) (hr : 1 < r) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hbound : (3 / (α * r)) ^ (1 / r) - 1 ≤ (n : ℝ)) :
    ∃ C : ℝ, |C| ≤ 3 ∧
      kolmogorovNikolskyFourier n (generalizedPoissonUnitBall α r β) =
        Real.exp (-α * (n : ℝ) ^ r) *
          (1 / Real.pi + C * Real.exp (-α * r * (n : ℝ) ^ (r - 1)) *
            (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2)))) := by
  have hmem := generalizedPoissonSeq_mem_dAlembertClass_zero hα hr
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ generalizedPoissonSeq α r k := fun k _ ↦ by
    rw [generalizedPoissonSeq_apply]; exact (Real.exp_pos _).le
  have hsum := dAlembertClass.summable_nat_mul le_rfl zero_lt_one hmem
  obtain ⟨C₀, ⟨hClo, hChi⟩, hcor⟩ := cor1_uniform hnonneg hsum β hn
  have hC₀ : |C₀| ≤ 1 := abs_le.mpr ⟨hClo, hChi.trans ((div_le_one Real.pi_pos).mpr
    (Real.two_le_pi.trans' (by norm_num)))⟩
  let E₁ : ℝ := Real.exp (-α * (n : ℝ) ^ r)
  let E₂ : ℝ := Real.exp (-α * r * (n : ℝ) ^ (r - 1)) *
    (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2)))
  let T : ℝ := (1 / (n : ℝ)) *
    ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * generalizedPoissonSeq α r (k + n + 1)
  have hE₁_pos : 0 < E₁ := Real.exp_pos _
  have hE₂_pos : 0 < E₂ := by
    dsimp only [E₂]
    have hpow_pos : 0 < ((n : ℝ) + 1) ^ (r - 2) := Real.rpow_pos_of_pos (by positivity) _
    exact mul_pos (Real.exp_pos _) (by positivity)
  have hT_nn : 0 ≤ T := mul_nonneg (by positivity) (tsum_nonneg fun k ↦
    mul_nonneg (Nat.cast_nonneg _) (hnonneg _ (by omega)))
  have hT_le : T ≤ 3 * E₁ * E₂ := by
    simpa [T, E₁, E₂, mul_assoc] using generalizedPoisson_tail_bound hα hr hn hbound
  refine ⟨C₀ * (T / (E₁ * E₂)), ?_, ?_⟩
  · have hdiv_le : |T / (E₁ * E₂)| ≤ 3 := by
      rw [abs_of_nonneg (div_nonneg hT_nn (mul_pos hE₁_pos hE₂_pos).le),
        div_le_iff₀ (mul_pos hE₁_pos hE₂_pos)]
      linarith
    rw [abs_mul]
    calc |C₀| * |T / (E₁ * E₂)| ≤ 1 * 3 := mul_le_mul hC₀ hdiv_le (abs_nonneg _) zero_le_one
      _ = 3 := one_mul 3
  · rw [generalizedPoissonUnitBall_def, hcor, generalizedPoissonSeq_apply]
    have hC₀_eq : (C₀ / (n : ℝ)) *
        ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * generalizedPoissonSeq α r (k + n + 1) = C₀ * T := by
      dsimp only [T]; ring
    rw [hC₀_eq]
    calc (1 / Real.pi) * Real.exp (-α * (n : ℝ) ^ r) + C₀ * T
        = (1 / Real.pi) * E₁ + C₀ * T := rfl
      _ = E₁ * (1 / Real.pi + C₀ * (T / (E₁ * E₂)) * E₂) := by
          field_simp [hE₁_pos.ne', hE₂_pos.ne']
      _ = Real.exp (-α * (n : ℝ) ^ r) *
            (1 / Real.pi + C₀ * (T / (E₁ * E₂)) * Real.exp (-α * r * (n : ℝ) ^ (r - 1)) *
              (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2)))) := by
          dsimp only [E₁, E₂]; ring

/-! ### 4. Corollary 2: Exact Formula for Classical Poisson Classes ($r = 1$) -/

/-- **Corollary 2** (, `\eqref{f31}`): for `α > 0`, `β ∈ ℝ`, and `1 ≤ n`,
`kolmogorovNikolskyFourier n (generalizedPoissonUnitBall α 1 β) =
  exp (-α n) * (1 / (π * (1 - exp (-α))) + (Θ / n) * (exp (-α) / (1 - exp (-α)) ^ 2))`
with `-1 ≤ Θ ≤ 0`. -/
theorem cor2 {α : ℝ} (hα : 0 < α) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ Θ : ℝ, (-1 ≤ Θ ∧ Θ ≤ 0) ∧
      kolmogorovNikolskyFourier n (generalizedPoissonUnitBall α 1 β) =
        Real.exp (-α * (n : ℝ)) *
          (1 / (Real.pi * (1 - Real.exp (-α))) +
            (Θ / (n : ℝ)) * (Real.exp (-α) / (1 - Real.exp (-α)) ^ 2)) := by
  let q : ℝ := Real.exp (-α)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq0]
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ generalizedPoissonSeq α 1 k := fun k _ ↦ by
    rw [generalizedPoissonSeq_apply]; exact (Real.exp_pos _).le
  have hsum := dAlembertClass.summable_nat_mul hq0.le hq1
    (generalizedPoissonSeq_one_mem_dAlembertClass α)
  obtain ⟨Θ, hΘ, hthm1⟩ := theorem1 hnonneg hsum β hn
  have hseq : ∀ k : ℕ, generalizedPoissonSeq α 1 k = q ^ k := fun k ↦ by
    rw [generalizedPoissonSeq_apply, Real.rpow_one]
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hgeom : (∑' k : ℕ, generalizedPoissonSeq α 1 (k + n)) = q ^ n * (1 - q)⁻¹ := by
    rw [show (fun k : ℕ ↦ generalizedPoissonSeq α 1 (k + n)) = fun k : ℕ ↦ q ^ n * q ^ k from
      funext fun k ↦ by rw [hseq (k + n), pow_add, mul_comm]]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
  have hmul_geom :
      (∑' k : ℕ, (k : ℝ) * generalizedPoissonSeq α 1 (k + n)) = q ^ n * (q / (1 - q) ^ 2) := by
    rw [show (fun k : ℕ ↦ (k : ℝ) * generalizedPoissonSeq α 1 (k + n)) =
        fun k : ℕ ↦ q ^ n * ((k : ℝ) * q ^ k) from
      funext fun k ↦ by rw [hseq (k + n), pow_add]; ring]
    rw [tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hq_norm]
  refine ⟨Θ, hΘ, ?_⟩
  rw [generalizedPoissonUnitBall_def, hthm1, hgeom, hmul_geom]
  have hqn : Real.exp (-α * (n : ℝ)) = q ^ n := by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hqn]
  change (1 / Real.pi) * (q ^ n * (1 - q)⁻¹) + (Θ / (n : ℝ)) * (q ^ n * (q / (1 - q) ^ 2)) =
    q ^ n * (1 / (Real.pi * (1 - q)) + (Θ / (n : ℝ)) * (q / (1 - q) ^ 2))
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  field_simp [Real.pi_ne_zero, h1q]

/-! ### 5. Stepanets–Serdyuk (2000) Lemma 1 and Corollary `corDq` ($0 < q < 1$) -/

/-- Tail ratio deviation $\varepsilon_n(\psi, q) = \sup_{k \ge n} |\psi(k + 1) / \psi(k) - q|$. -/
def dAlembertEps (ψ : ℕ → ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  ⨆ k : ℕ, |ψ (n + k + 1) / ψ (n + k) - q|

/-- Definitional formula for `dAlembertEps`. -/
theorem dAlembertEps_def (ψ : ℕ → ℝ) (q : ℝ) (n : ℕ) :
    dAlembertEps ψ q n = ⨆ k : ℕ, |ψ (n + k + 1) / ψ (n + k) - q| := by rfl

/-- Nonnegativity of `dAlembertEps`. -/
theorem dAlembertEps_nonneg (ψ : ℕ → ℝ) (q : ℝ) (n : ℕ) : 0 ≤ dAlembertEps ψ q n := by
  rw [dAlembertEps_def]
  exact Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Ratio deviations `|ψ (n + k + 1) / ψ (n + k) - q|` are bounded above for `ψ ∈ dAlembertClass q`.
-/
theorem dAlembertClass.bddAbove_ratio_sub {ψ : ℕ → ℝ} {q : ℝ} (hψ : ψ ∈ dAlembertClass q)
    (n : ℕ) : BddAbove (Set.range fun k : ℕ ↦ |ψ (n + k + 1) / ψ (n + k) - q|) := by
  have hlim := ((mem_dAlembertClass_iff q ψ).mp hψ).2
  have hshift : Tendsto (fun k : ℕ ↦ ψ (n + k + 1) / ψ (n + k)) atTop (𝓝 q) :=
    (hlim.comp (tendsto_add_atTop_nat n)).congr fun k ↦ by simp [Nat.add_comm k n, Nat.add_assoc]
  exact (by simpa [sub_self] using (hshift.sub_const q).abs :
    Tendsto (fun k : ℕ ↦ |ψ (n + k + 1) / ψ (n + k) - q|) atTop (𝓝 0)).bddAbove_range

/-- **Stepanets–Serdyuk (2000) Lemma 1** (`\eqref{Sum_psi_Dq}`, `\eqref{Estimate_r_n_corDq}`):
if `ψ` is positive on `n ≤ k`, `0 < q < 1`, ratio deviations are bounded above, and
`δ := dAlembertEps ψ q n < (1 - q) / 2`, then
`∑' m, ψ (m + n) = ψ n * (1 / (1 - q) + r)` with
`|r| ≤ δ / ((1 - q - δ) * (1 - q)) ≤ 2 * δ / (1 - q) ^ 2`. -/
theorem stepanets_serdyuk_lemma1 {ψ : ℕ → ℝ} {q : ℝ} {n : ℕ}
    (hpos : ∀ k : ℕ, n ≤ k → 0 < ψ k) (hq0 : 0 < q) (hq1 : q < 1)
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ |ψ (n + k + 1) / ψ (n + k) - q|))
    (hδ : dAlembertEps ψ q n < (1 - q) / 2) :
    ∃ r : ℝ,
      (∑' m : ℕ, ψ (m + n)) = ψ n * (1 / (1 - q) + r) ∧
      |r| ≤ dAlembertEps ψ q n / ((1 - q - dAlembertEps ψ q n) * (1 - q)) ∧
      dAlembertEps ψ q n / ((1 - q - dAlembertEps ψ q n) * (1 - q)) ≤
        2 * dAlembertEps ψ q n / (1 - q) ^ 2 := by
  let δ : ℝ := dAlembertEps ψ q n
  have hδ_nn : 0 ≤ δ := dAlembertEps_nonneg ψ q n
  have hqd_lt : q + δ < 1 := by dsimp only [δ] at hδ ⊢; linarith
  have hqd_nn : 0 ≤ q + δ := by linarith
  let p : ℕ → ℝ := fun k ↦ ψ (n + k + 1) / ψ (n + k)
  let P : ℕ → ℝ := fun m ↦ ∏ k ∈ Finset.range m, p k
  have hp_diff : ∀ k : ℕ, |p k - q| ≤ δ := fun k ↦ by
    dsimp only [p, δ]; rw [dAlembertEps_def]; exact le_ciSup hbdd k
  have hp_nn : ∀ k : ℕ, 0 ≤ p k := fun k ↦
    (div_pos (hpos (n + k + 1) (by omega)) (hpos (n + k) (by omega))).le
  have hP_nn : ∀ m : ℕ, 0 ≤ P m := fun m ↦ Finset.prod_nonneg fun k _ ↦ hp_nn k
  have hP_le : ∀ m : ℕ, P m ≤ (q + δ) ^ m := by
    intro m; induction m with
    | zero => simp [P]
    | succ m ih =>
      have hpm : p m ≤ q + δ := by linarith [(abs_le.mp (hp_diff m)).2]
      calc P (m + 1) = P m * p m := Finset.prod_range_succ p m
        _ ≤ (q + δ) ^ m * (q + δ) := mul_le_mul ih hpm (hp_nn m) (pow_nonneg hqd_nn m)
        _ = (q + δ) ^ (m + 1) := (pow_succ (q + δ) m).symm
  have hP_sub : ∀ m : ℕ, |P m - q ^ m| ≤ (q + δ) ^ m - q ^ m := by
    intro m; induction m with
    | zero => simp [P]
    | succ m ih =>
      have hrec : P (m + 1) - q ^ (m + 1) = (P m - q ^ m) * q + P m * (p m - q) := by
        dsimp only [P]
        rw [Finset.prod_range_succ, pow_succ]
        ring
      rw [hrec]
      calc |(P m - q ^ m) * q + P m * (p m - q)|
          ≤ |P m - q ^ m| * q + P m * |p m - q| := by
            grw [abs_add_le, abs_mul, abs_mul, abs_of_nonneg hq0.le, abs_of_nonneg (hP_nn m)]
        _ ≤ ((q + δ) ^ m - q ^ m) * q + (q + δ) ^ m * δ :=
            add_le_add (mul_le_mul_of_nonneg_right ih hq0.le)
              (mul_le_mul (hP_le m) (hp_diff m) (abs_nonneg _) (pow_nonneg hqd_nn m))
        _ = (q + δ) ^ (m + 1) - q ^ (m + 1) := by rw [pow_succ, pow_succ]; ring
  have hψ_prod : ∀ m : ℕ, ψ (m + n) = ψ n * P m := by
    intro m; induction m with
    | zero => simp [P]
    | succ m ih =>
      have hden : ψ (n + m) ≠ 0 := (hpos (n + m) (by omega)).ne'
      rw [show m + 1 + n = n + m + 1 by omega]
      dsimp only [P]
      rw [Finset.prod_range_succ]
      calc ψ (n + m + 1) = ψ (n + m) * p m := by dsimp only [p]; field_simp [hden]
        _ = ψ n * ((∏ k ∈ Finset.range m, p k) * p m) := by
            rw [show n + m = m + n by omega, ih]; ring
  have hs_qd : Summable fun m : ℕ ↦ (q + δ) ^ m := summable_geometric_of_lt_one hqd_nn hqd_lt
  have hs_q : Summable fun m : ℕ ↦ q ^ m := summable_geometric_of_lt_one hq0.le hq1
  have hs_diff : Summable fun m : ℕ ↦ (q + δ) ^ m - q ^ m := hs_qd.sub hs_q
  have hs_abs : Summable fun m : ℕ ↦ |P m - q ^ m| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hP_sub hs_diff
  have hs_P : Summable P := by
    rw [show P = fun m ↦ (P m - q ^ m) + q ^ m from funext fun m ↦ by ring]
    exact hs_abs.of_abs.add hs_q
  let r : ℝ := ∑' m : ℕ, (P m - q ^ m)
  refine ⟨r, ?_, ?_, ?_⟩
  · have hP_tsum : ∑' m : ℕ, P m = 1 / (1 - q) + r := by
      have h1 : (∑' m : ℕ, P m) - ∑' m : ℕ, q ^ m = r := (hs_P.tsum_sub hs_q).symm
      rw [tsum_geometric_of_lt_one hq0.le hq1, ← one_div] at h1
      linarith
    rw [show ∑' m : ℕ, ψ (m + n) = ψ n * ∑' m : ℕ, P m by simp_rw [hψ_prod, tsum_mul_left], hP_tsum]
  · have hs_norm : Summable fun m : ℕ ↦ ‖P m - q ^ m‖ := by
      simpa only [Real.norm_eq_abs] using hs_abs
    have h1 : |r| ≤ ∑' m : ℕ, |P m - q ^ m| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_norm
    have h2 := hs_abs.tsum_le_tsum hP_sub hs_diff
    have h3 : ∑' m : ℕ, ((q + δ) ^ m - q ^ m) = δ / ((1 - q - δ) * (1 - q)) := by
      rw [hs_qd.tsum_sub hs_q, tsum_geometric_of_lt_one hqd_nn hqd_lt,
        tsum_geometric_of_lt_one hq0.le hq1]
      have h1q : 1 - q ≠ 0 := by linarith
      have h1qd : 1 - q - δ ≠ 0 := by linarith
      rw [show 1 - (q + δ) = 1 - q - δ by ring]
      field_simp [h1q, h1qd]; ring
    exact (h1.trans h2).trans_eq h3
  · have h1q : 0 < 1 - q := by linarith
    have hhalf : (1 - q) / 2 < 1 - q - δ := by dsimp only [δ] at hδ ⊢; linarith
    rw [div_le_div_iff₀ (mul_pos (by linarith) h1q) (sq_pos_of_pos h1q)]
    calc δ * (1 - q) ^ 2 = 2 * δ * (((1 - q) / 2) * (1 - q)) := by ring
      _ ≤ 2 * δ * ((1 - q - δ) * (1 - q)) := by gcongr

private lemma dAlembertEps_nat_mul_le {ψ : ℕ → ℝ} {q : ℝ} (hψ : ψ ∈ dAlembertClass q)
    (hq1 : q < 1) {n : ℕ} (hn : 1 ≤ n)
    (hcond : 1 / (n : ℝ) + dAlembertEps ψ q n < (1 - q) / 2) :
    BddAbove (Set.range fun k : ℕ ↦
        |((n + 1 + k + 1 : ℕ) : ℝ) * ψ (n + 1 + k + 1) /
          (((n + 1 + k : ℕ) : ℝ) * ψ (n + 1 + k)) - q|) ∧
      dAlembertEps (fun k : ℕ ↦ (k : ℝ) * ψ k) q (n + 1) ≤
        dAlembertEps ψ q n + 1 / (n : ℝ) := by
  have hpos := ((mem_dAlembertClass_iff q ψ).mp hψ).1
  have hbdd := dAlembertClass.bddAbove_ratio_sub hψ n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ k : ℕ,
      |((n + 1 + k + 1 : ℕ) : ℝ) * ψ (n + 1 + k + 1) /
        (((n + 1 + k : ℕ) : ℝ) * ψ (n + 1 + k)) - q| ≤
      dAlembertEps ψ q n + 1 / (n : ℝ) := by
    intro k
    have hk_pos : (0 : ℝ) < ((n + 1 + k : ℕ) : ℝ) := by positivity
    have hψ_pos : 0 < ψ (n + 1 + k) := hpos _ (by omega)
    have hrat_diff : |ψ (n + 1 + k + 1) / ψ (n + 1 + k) - q| ≤ dAlembertEps ψ q n := by
      rw [show n + 1 + k = n + (k + 1) by omega, dAlembertEps_def]
      exact le_ciSup hbdd (k + 1)
    have hrat_le_one : |ψ (n + 1 + k + 1) / ψ (n + 1 + k)| ≤ 1 := by
      have h1 := (abs_le.mp hrat_diff).2
      have hinv : 0 < 1 / (n : ℝ) := by positivity
      rw [abs_of_pos (div_pos (hpos _ (by omega)) hψ_pos)]
      linarith
    have hsplit : ((n + 1 + k + 1 : ℕ) : ℝ) * ψ (n + 1 + k + 1) /
        (((n + 1 + k : ℕ) : ℝ) * ψ (n + 1 + k)) - q =
        (ψ (n + 1 + k + 1) / ψ (n + 1 + k) - q) +
          (1 / ((n + 1 + k : ℕ) : ℝ)) * (ψ (n + 1 + k + 1) / ψ (n + 1 + k)) := by
      rw [show ((n + 1 + k + 1 : ℕ) : ℝ) = ((n + 1 + k : ℕ) : ℝ) + 1 by push_cast; ring]
      field_simp [hk_pos.ne', hψ_pos.ne']; ring
    have hinv_le : 1 / ((n + 1 + k : ℕ) : ℝ) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le hn_pos (by exact_mod_cast (by omega : n ≤ n + 1 + k))
    rw [hsplit]
    calc |(ψ (n + 1 + k + 1) / ψ (n + 1 + k) - q) +
            (1 / ((n + 1 + k : ℕ) : ℝ)) * (ψ (n + 1 + k + 1) / ψ (n + 1 + k))|
        ≤ |ψ (n + 1 + k + 1) / ψ (n + 1 + k) - q| +
            (1 / ((n + 1 + k : ℕ) : ℝ)) * |ψ (n + 1 + k + 1) / ψ (n + 1 + k)| := by
          grw [abs_add_le, abs_mul, abs_of_pos (one_div_pos.mpr hk_pos)]
      _ ≤ dAlembertEps ψ q n + (1 / (n : ℝ)) * 1 :=
          add_le_add hrat_diff (mul_le_mul hinv_le hrat_le_one (abs_nonneg _) (by positivity))
      _ = dAlembertEps ψ q n + 1 / (n : ℝ) := by ring
  refine ⟨⟨dAlembertEps ψ q n + 1 / (n : ℝ), ?_⟩, ?_⟩
  · rintro _ ⟨k, rfl⟩; exact hterm k
  · rw [dAlembertEps_def]; exact ciSup_le hterm

/-- Reusable tail approximation for `ψ ∈ dAlembertClass q` (`0 < q < 1`, `1 ≤ n`,
`1 / n + dAlembertEps ψ q n < (1 - q) / 2`), bounding both
`|(1 / π) * ∑' k, ψ (k + n) - ψ n / (π * (1 - q))|` and `(1 / n) * ∑' k, k * ψ (k + n)` by
explicit multiples of `ψ n * (q / (n * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2)`. -/
theorem dAlembert_tail_approx {ψ : ℕ → ℝ} {q : ℝ} (hψ : ψ ∈ dAlembertClass q) (hq0 : 0 < q)
    (hq1 : q < 1) {n : ℕ} (hn : 1 ≤ n)
    (hcond : 1 / (n : ℝ) + dAlembertEps ψ q n < (1 - q) / 2) :
    |(1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) - ψ n / (Real.pi * (1 - q))| ≤
        1 * (ψ n * (q / ((n : ℝ) * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2)) ∧
      (1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n)) ≤
        11 * (ψ n * (q / ((n : ℝ) * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2)) := by
  have hpos := ((mem_dAlembertClass_iff q ψ).mp hψ).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1q_pos : 0 < 1 - q := by linarith
  have hδ_lt : dAlembertEps ψ q n < (1 - q) / 2 := by linarith [show 0 < 1 / (n : ℝ) by positivity]
  have hbdd_n := dAlembertClass.bddAbove_ratio_sub hψ n
  obtain ⟨rn, hrn_eq, hrn_b1, hrn_b2⟩ :=
    stepanets_serdyuk_lemma1 (fun k hk ↦ hpos k (hn.trans hk)) hq0 hq1 hbdd_n hδ_lt
  have hmain : |(1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) - ψ n / (Real.pi * (1 - q))| ≤
      1 * (ψ n * (q / ((n : ℝ) * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2)) := by
    have hψn_nn : 0 ≤ ψ n := (hpos n hn).le
    have heq : (1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) - ψ n / (Real.pi * (1 - q)) =
        (ψ n * rn) / Real.pi := by
      rw [hrn_eq]; field_simp [Real.pi_ne_zero, h1q_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos Real.pi_pos, abs_mul, abs_of_nonneg hψn_nn]
    have hpi2 : (2 : ℝ) / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
    have hq_nn : 0 ≤ q / ((n : ℝ) * (1 - q) ^ 2) := by positivity
    calc ψ n * |rn| / Real.pi
        ≤ ψ n * (2 * dAlembertEps ψ q n / (1 - q) ^ 2) / Real.pi := by
          gcongr; exact hrn_b1.trans hrn_b2
      _ = (2 / Real.pi) * (ψ n * (dAlembertEps ψ q n / (1 - q) ^ 2)) := by ring
      _ ≤ 1 * (ψ n * (dAlembertEps ψ q n / (1 - q) ^ 2)) := by
          gcongr; exact mul_nonneg hψn_nn (div_nonneg (dAlembertEps_nonneg _ _ _) (sq_nonneg _))
      _ ≤ 1 * (ψ n * (q / ((n : ℝ) * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2)) := by
          gcongr; linarith
  have hδ1_le : dAlembertEps ψ q (n + 1) ≤ dAlembertEps ψ q n := by
    rw [dAlembertEps_def, dAlembertEps_def]
    exact ciSup_le fun k ↦ by
      rw [show n + 1 + k = n + (k + 1) by omega]; exact le_ciSup hbdd_n (k + 1)
  obtain ⟨r1, hr1_eq, hr1_b1, hr1_b2⟩ :=
    stepanets_serdyuk_lemma1 (fun k hk ↦ hpos k (by omega)) hq0 hq1
      (dAlembertClass.bddAbove_ratio_sub hψ (n + 1)) (hδ1_le.trans_lt hδ_lt)
  let ψ1 : ℕ → ℝ := fun k ↦ (k : ℝ) * ψ k
  obtain ⟨hbdd_star, hδ_star_le⟩ := dAlembertEps_nat_mul_le hψ hq1 hn hcond
  obtain ⟨r1s, hr1s_eq, hr1s_b1, hr1s_b2⟩ :=
    stepanets_serdyuk_lemma1 (ψ := ψ1) (n := n + 1)
      (fun k hk ↦ mul_pos (by exact_mod_cast (by omega : 1 ≤ k)) (hpos k (by omega)))
      hq0 hq1 hbdd_star (by dsimp only [ψ1]; linarith)
  have hsum_all : Summable ψ1 := dAlembertClass.summable_nat_mul hq0.le hq1 hψ
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k := fun k hk ↦ (hpos k hk).le
  have hrem_split : (1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n)) =
      (1 / (n : ℝ)) * (∑' m : ℕ, ψ1 (m + (n + 1))) - ∑' m : ℕ, ψ (m + (n + 1)) := by
    have hsB := summable_mul_shift_of_nat_mul_summable hnonneg hsum_all n
    have hs1 : Summable fun m : ℕ ↦ ψ1 (m + (n + 1)) := (summable_nat_add_iff (n + 1)).mpr hsum_all
    have hs0 : Summable fun m : ℕ ↦ ψ (m + (n + 1)) :=
      (summable_nat_add_iff (n + 1)).mpr (summable_of_nat_mul_summable hnonneg hsum_all)
    have hshift : (∑' k : ℕ, (k : ℝ) * ψ (k + n)) =
        ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ψ (m + (n + 1)) := by
      rw [hsB.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add]
      exact tsum_congr fun m ↦ by simp [Nat.add_assoc, Nat.add_comm 1 n]
    have hdiff_fn : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ψ (m + (n + 1))) =
        fun m : ℕ ↦ ψ1 (m + (n + 1)) - (n : ℝ) * ψ (m + (n + 1)) := by
      ext m; dsimp only [ψ1]; push_cast; ring
    rw [hshift, hdiff_fn, hs1.tsum_sub (hs0.mul_left (n : ℝ)), tsum_mul_left]
    field_simp [hn_pos.ne']
  have hr1_abs : |r1| ≤ 2 * dAlembertEps ψ q n / (1 - q) ^ 2 :=
    (hr1_b1.trans hr1_b2).trans (by gcongr)
  have hr1s_abs : |r1s| ≤ 2 * (dAlembertEps ψ q n + 1 / (n : ℝ)) / (1 - q) ^ 2 :=
    (hr1s_b1.trans hr1s_b2).trans (by gcongr)
  have hrem_eq : (1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n)) =
      ψ (n + 1) * (1 / ((n : ℝ) * (1 - q)) + ((n + 1 : ℝ) / (n : ℝ)) * r1s - r1) := by
    rw [hrem_split, hr1s_eq, hr1_eq]; dsimp only [ψ1]; push_cast
    field_simp [hn_pos.ne', h1q_pos.ne']; ring
  have hinner_abs : |1 / ((n : ℝ) * (1 - q)) + ((n + 1 : ℝ) / (n : ℝ)) * r1s - r1| ≤
      5 / ((n : ℝ) * (1 - q) ^ 2) + 6 * dAlembertEps ψ q n / (1 - q) ^ 2 := by
    have hratio_le2 : (n + 1 : ℝ) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hn_pos]; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    have hfirst : |1 / ((n : ℝ) * (1 - q))| ≤ 1 / ((n : ℝ) * (1 - q) ^ 2) := by
      rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq_le : (1 - q) ^ 2 ≤ 1 - q := by
        nlinarith [show 0 < 1 - q by linarith, show 1 - q < 1 by linarith [hq0]]
      calc 1 * ((n : ℝ) * (1 - q) ^ 2) = (n : ℝ) * (1 - q) ^ 2 := one_mul _
        _ ≤ (n : ℝ) * (1 - q) := mul_le_mul_of_nonneg_left hsq_le hn_pos.le
        _ = 1 * ((n : ℝ) * (1 - q)) := (one_mul _).symm
    have hsecond : |((n + 1 : ℝ) / (n : ℝ)) * r1s| ≤
        4 * dAlembertEps ψ q n / (1 - q) ^ 2 + 4 / ((n : ℝ) * (1 - q) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ((n + 1 : ℝ) / (n : ℝ)) * |r1s|
          ≤ 2 * (2 * (dAlembertEps ψ q n + 1 / (n : ℝ)) / (1 - q) ^ 2) :=
            mul_le_mul hratio_le2 hr1s_abs (abs_nonneg _) (by positivity)
        _ = 4 * dAlembertEps ψ q n / (1 - q) ^ 2 + 4 / ((n : ℝ) * (1 - q) ^ 2) := by
            field_simp [hn_pos.ne', h1q_pos.ne']; ring
    calc |1 / ((n : ℝ) * (1 - q)) + ((n + 1 : ℝ) / (n : ℝ)) * r1s - r1|
        ≤ |1 / ((n : ℝ) * (1 - q)) + ((n + 1 : ℝ) / (n : ℝ)) * r1s| + |r1| := abs_sub _ _
      _ ≤ (|1 / ((n : ℝ) * (1 - q))| + |((n + 1 : ℝ) / (n : ℝ)) * r1s|) + |r1| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 1 / ((n : ℝ) * (1 - q) ^ 2) +
            (4 * dAlembertEps ψ q n / (1 - q) ^ 2 + 4 / ((n : ℝ) * (1 - q) ^ 2)) +
            2 * dAlembertEps ψ q n / (1 - q) ^ 2 := add_le_add (add_le_add hfirst hsecond) hr1_abs
      _ = 5 / ((n : ℝ) * (1 - q) ^ 2) + 6 * dAlembertEps ψ q n / (1 - q) ^ 2 := by ring
  have hψ_step : ψ (n + 1) ≤ (q + dAlembertEps ψ q n) * ψ n := by
    have h0 : |ψ (n + 0 + 1) / ψ (n + 0) - q| ≤ dAlembertEps ψ q n := by
      rw [dAlembertEps_def]; exact le_ciSup hbdd_n 0
    have h0' : |ψ (n + 1) / ψ n - q| ≤ dAlembertEps ψ q n := by simpa using h0
    have h1 : ψ (n + 1) / ψ n ≤ q + dAlembertEps ψ q n := by linarith [(abs_le.mp h0').2]
    exact (div_le_iff₀ (hpos n hn)).mp h1
  have hrem_bound : (1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n)) ≤
      11 * (ψ n * (q / ((n : ℝ) * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2)) := by
    have hqd_le1 : q + dAlembertEps ψ q n ≤ 1 := by linarith
    have hinv_le1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)
    have hqd_nn : 0 ≤ q + dAlembertEps ψ q n := by linarith [dAlembertEps_nonneg ψ q n]
    have hd_nn : 0 ≤ dAlembertEps ψ q n / (1 - q) ^ 2 :=
      div_nonneg (dAlembertEps_nonneg _ _ _) (sq_nonneg _)
    have hq_nn : 0 ≤ q / ((n : ℝ) * (1 - q) ^ 2) := by positivity
    have hstep1 : 5 * (1 / (n : ℝ)) * (dAlembertEps ψ q n / (1 - q) ^ 2) ≤
        5 * (dAlembertEps ψ q n / (1 - q) ^ 2) := by
      calc 5 * (1 / (n : ℝ)) * (dAlembertEps ψ q n / (1 - q) ^ 2)
          ≤ 5 * 1 * (dAlembertEps ψ q n / (1 - q) ^ 2) := by gcongr
        _ = 5 * (dAlembertEps ψ q n / (1 - q) ^ 2) := by ring
    have hstep2 : (q + dAlembertEps ψ q n) * (6 * dAlembertEps ψ q n / (1 - q) ^ 2) ≤
        6 * (dAlembertEps ψ q n / (1 - q) ^ 2) := by
      calc (q + dAlembertEps ψ q n) * (6 * dAlembertEps ψ q n / (1 - q) ^ 2)
          ≤ 1 * (6 * dAlembertEps ψ q n / (1 - q) ^ 2) := by
            gcongr; exact div_nonneg (mul_nonneg (by norm_num) (dAlembertEps_nonneg _ _ _))
              (sq_nonneg _)
        _ = 6 * (dAlembertEps ψ q n / (1 - q) ^ 2) := by ring
    calc (1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n))
        ≤ |(1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n))| := le_abs_self _
      _ = ψ (n + 1) * |1 / ((n : ℝ) * (1 - q)) + ((n + 1 : ℝ) / (n : ℝ)) * r1s - r1| := by
          rw [hrem_eq, abs_mul, abs_of_pos (hpos (n + 1) (by omega))]
      _ ≤ ((q + dAlembertEps ψ q n) * ψ n) *
            (5 / ((n : ℝ) * (1 - q) ^ 2) + 6 * dAlembertEps ψ q n / (1 - q) ^ 2) :=
          mul_le_mul hψ_step hinner_abs (abs_nonneg _) (mul_nonneg hqd_nn (hpos n hn).le)
      _ = ψ n * (5 * (q / ((n : ℝ) * (1 - q) ^ 2)) +
            5 * (1 / (n : ℝ)) * (dAlembertEps ψ q n / (1 - q) ^ 2) +
            (q + dAlembertEps ψ q n) * (6 * dAlembertEps ψ q n / (1 - q) ^ 2)) := by
          field_simp [hn_pos.ne', h1q_pos.ne']
      _ ≤ ψ n * (5 * (q / ((n : ℝ) * (1 - q) ^ 2)) +
            5 * (dAlembertEps ψ q n / (1 - q) ^ 2) +
            6 * (dAlembertEps ψ q n / (1 - q) ^ 2)) := by
          gcongr; exact (hpos n hn).le
      _ ≤ 11 * (ψ n * (q / ((n : ℝ) * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2)) := by
          nlinarith [(hpos n hn).le]
  exact ⟨hmain, hrem_bound⟩

/-- **Corollary `corDq`** (, `\eqref{Estimate_corDq}`): for `ψ ∈ dAlembertClass q`
with `0 < q < 1`, `β ∈ ℝ`, and `1 ≤ n` satisfying `1 / n + dAlembertEps ψ q n < (1 - q) / 2`,
`kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β) =
  ψ n * (1 / (π * (1 - q)) + C * (q / (n * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2))`
with `|C| ≤ 14`. -/
theorem corDq {ψ : ℕ → ℝ} {q : ℝ} (hψ : ψ ∈ dAlembertClass q) (hq0 : 0 < q) (hq1 : q < 1)
    (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hcond : 1 / (n : ℝ) + dAlembertEps ψ q n < (1 - q) / 2) :
    ∃ C : ℝ, |C| ≤ 14 ∧
      kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β) =
        ψ n * (1 / (Real.pi * (1 - q)) +
          C * (q / ((n : ℝ) * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2)) := by
  have hpos := ((mem_dAlembertClass_iff q ψ).mp hψ).1
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k := fun k hk ↦ (hpos k hk).le
  have hsum := dAlembertClass.summable_nat_mul hq0.le hq1 hψ
  obtain ⟨Θ₂, ⟨hΘlo, hΘhi⟩, hthm1⟩ := theorem1 hnonneg hsum β hn
  obtain ⟨hmain, hrem⟩ := dAlembert_tail_approx hψ hq0 hq1 hn hcond
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1q_pos : 0 < 1 - q := by linarith
  have hψn_pos : 0 < ψ n := hpos n hn
  let errTerm : ℝ := q / ((n : ℝ) * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2
  have herr_pos : 0 < errTerm := by
    have hq_pos : 0 < q / ((n : ℝ) * (1 - q) ^ 2) := by positivity
    have hd_nn : 0 ≤ dAlembertEps ψ q n / (1 - q) ^ 2 :=
      div_nonneg (dAlembertEps_nonneg _ _ _) (sq_nonneg _)
    linarith
  let E : ℝ := ψ n * errTerm
  have hE_pos : 0 < E := mul_pos hψn_pos herr_pos
  have hΘabs : |Θ₂| ≤ 1 := abs_le.mpr ⟨hΘlo, hΘhi.trans zero_le_one⟩
  have hdiff_le :
      |kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β) - ψ n / (Real.pi * (1 - q))| ≤
        14 * E := by
    have hsplit : kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β) - ψ n / (Real.pi * (1 - q)) =
        ((1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) - ψ n / (Real.pi * (1 - q))) +
          Θ₂ * ((1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n))) := by
      rw [hthm1]; ring
    have hrem_nn : 0 ≤ (1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n)) :=
      mul_nonneg (by positivity) (tsum_nonneg fun k ↦ by
        by_cases hk : k = 0 <;> [simp [hk]; exact mul_nonneg (Nat.cast_nonneg k)
          (hnonneg _ (by omega))])
    rw [hsplit]
    calc |((1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) - ψ n / (Real.pi * (1 - q))) +
            Θ₂ * ((1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n)))|
        ≤ |(1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) - ψ n / (Real.pi * (1 - q))| +
            |Θ₂| * ((1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n))) := by
          grw [abs_add_le, abs_mul, abs_of_nonneg hrem_nn]
      _ ≤ 1 * E + 1 * (11 * E) := add_le_add hmain (mul_le_mul hΘabs hrem hrem_nn zero_le_one)
      _ ≤ 14 * E := by linarith
  let C : ℝ := (kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β) -
    ψ n / (Real.pi * (1 - q))) / E
  refine ⟨C, ?_, ?_⟩
  · dsimp only [C]; rw [abs_div, abs_of_pos hE_pos, div_le_iff₀ hE_pos]; exact hdiff_le
  · have hC : C * E = kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β) -
        ψ n / (Real.pi * (1 - q)) := div_mul_cancel₀ _ hE_pos.ne'
    calc kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β)
        = ψ n / (Real.pi * (1 - q)) + C * E := by linarith
      _ = ψ n * (1 / (Real.pi * (1 - q)) +
            C * (q / ((n : ℝ) * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2)) := by
          dsimp only [E, errTerm]; ring

end

end

end Papers.arxiv_2301_02017
