module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Capaldo, Antonio Di Crescenzo,
   Alessandra Meoli, "Cumulative Information Generating Function and Generalized Gini
   Functions", arXiv:2307.14290 (v2), https://arxiv.org/abs/2307.14290v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Papers.arxiv_2307_14290.Defs
public import Papers.arxiv_2307_14290.Distributions
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Connections with Systems Reliability

Formalization of order-statistic cumulative information generating measures and multi-component
stress-strength reliability systems under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_14290.cdf_map_orderStatistic_last`,
  `Papers.arxiv_2307_14290.survivalFun_map_orderStatistic_zero`: CDF of the sample maximum
  $X_{(n:n)}$ and survival function of the sample minimum $X_{(1:n)}$.
- `Papers.arxiv_2307_14290.cumInfoGen_map_orderStatistic_last`,
  `Papers.arxiv_2307_14290.cumResInfoGen_map_orderStatistic_zero`: Remark 4.1 identities
  $H_{X_{(n:n)}}(\alpha) = H_X(n\alpha)$ and $K_{X_{(1:n)}}(\beta) = K_X(n\beta)$.
- `Papers.arxiv_2307_14290.cigf_map_orderStatistic_last_hasSum`,
  `Papers.arxiv_2307_14290.cigf_map_orderStatistic_zero_hasSum`: Proposition 4.1 series
  representations of $G_{X_{(n:n)}}(\alpha,\beta)$ and $G_{X_{(1:n)}}(\alpha,\beta)$.
- `Papers.arxiv_2307_14290.cigf_map_orderStatistic_hasSum_cumInfoGen`,
  `Papers.arxiv_2307_14290.cigf_map_orderStatistic_hasSum_cumResInfoGen`,
  `Papers.arxiv_2307_14290.integral_map_orderStatistic_eq_sum_cigf`,
  `Papers.arxiv_2307_14290.integral_map_orderStatistic_zero_eq_cumResInfoGen`: Remark 4.2
  series representations and expectations for $k$-out-of-$n$ systems.
- `Papers.arxiv_2307_14290.stressStrengthReliability`,
  `Papers.arxiv_2307_14290.stressStrengthReliability_eq_measureReal`,
  `Papers.arxiv_2307_14290.stressStrengthReliability_same_law`,
  `Papers.arxiv_2307_14290.stressStrengthReliability_uniform`,
  `Papers.arxiv_2307_14290.stressStrengthReliability_uniform_succ`,
  `Papers.arxiv_2307_14290.stressStrengthReliability_power`: multi-component stress-strength
  reliability $R_{k,n}$ (Proposition 4.2 and related identities).

## Source correspondence

Formalizes Section 4 (`\label{section connections}`, lines 1022–1201) of
`paper_arXiv.tex` (`arXiv:2307.14290v2`):
- Eqs. `\eqref{CDF of maximum order statistic}`, `\eqref{SF of minimum order statistic}`:
  `cdf_map_orderStatistic_last`, `survivalFun_map_orderStatistic_zero`.
- Remark 4.1: `cumInfoGen_map_orderStatistic_last`, `cumResInfoGen_map_orderStatistic_zero`.
- Proposition 4.1 (`\label{prop G of minimum and maximum order statistcs}`,
  Eqs. `\eqref{G for maximum order statistic}`, `\eqref{G for minimum order statistic}`):
  `cigf_map_orderStatistic_last_hasSum`, `cigf_map_orderStatistic_zero_hasSum`.
- Remark 4.2: `cigf_map_orderStatistic_hasSum_cumInfoGen`,
  `cigf_map_orderStatistic_hasSum_cumResInfoGen`, `integral_map_orderStatistic_eq_sum_cigf`,
  `integral_map_orderStatistic_zero_eq_cumResInfoGen`.
- Subsection 4.1 (`\label{section-Stress-strength}`, Eqs. `\eqref{eq:Rkn}`, `\eqref{eq:linRkn}`,
  `\eqref{eq:powerRkn}`, Proposition 4.2 `\label{prop:Rkn}`):
  `stressStrengthReliability`, `stressStrengthReliability_zero`,
  `stressStrengthReliability_eq_measureReal`, `stressStrengthReliability_same_law`,
  `stressStrengthReliability_uniform`, `stressStrengthReliability_uniform_succ`,
  `stressStrengthReliability_power`, `stressStrengthReliability_power_one`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2307_14290

/-! ### Order statistics and marginal cumulative information generating measures -/

section OrderStatistics

/-- Survival function of the `k`-th order statistic (`0`-indexed) of `n` i.i.d. random
variables with common law `μ`:
$\overline{F}_{(k+1:n)}(t) = \sum_{j=0}^{k} \binom{n}{j} [F(t)]^j [1 - F(t)]^{n-j}$. -/
theorem survivalFun_map_orderStatistic_pi {n : ℕ} (k : Fin n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (t : ℝ) :
    survivalFun ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)) t =
      ∑ j ∈ Finset.range ((k : ℕ) + 1),
        (n.choose j : ℝ) * cdf μ t ^ j * (1 - cdf μ t) ^ (n - j) := by
  have hbinom : ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * cdf μ t ^ j * (1 - cdf μ t) ^ (n - j) = 1 := by
    have hpow := add_pow (cdf μ t) (1 - cdf μ t) n
    rw [add_sub_cancel, one_pow] at hpow
    have hrew : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * cdf μ t ^ j * (1 - cdf μ t) ^ (n - j) =
        ∑ m ∈ Finset.range (n + 1), cdf μ t ^ m * (1 - cdf μ t) ^ (n - m) * (n.choose m : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew, ← hpow]
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun j ↦ (n.choose j : ℝ) * cdf μ t ^ j * (1 - cdf μ t) ^ (n - j))
    (show (k : ℕ) + 1 ≤ n + 1 by omega)
  have hIco : Finset.Ico ((k : ℕ) + 1) (n + 1) = Finset.Icc ((k : ℕ) + 1) n := by
    ext j; simp
  rw [hIco, hbinom] at hsplit
  rw [survivalFun_def, TauCeti.Probability.cdf_map_orderStatistic_pi]
  linarith

/-- Cumulative distribution function of the sample maximum $X_{(n:n)}$ of `n > 0` i.i.d.
random variables with common law `μ`: $F_{(n:n)}(t) = [F(t)]^n$. -/
theorem cdf_map_orderStatistic_last {n : ℕ} (hn : 0 < n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (t : ℝ) :
    cdf ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) t =
      cdf μ t ^ n := by
  rw [TauCeti.Probability.cdf_map_orderStatistic_pi]
  dsimp only
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hsub]
  simp

/-- Survival function of the sample minimum $X_{(1:n)}$ of `n > 0` i.i.d. random variables
with common law `μ`: $\overline{F}_{(1:n)}(t) = [\overline{F}(t)]^n$. -/
theorem survivalFun_map_orderStatistic_zero {n : ℕ} (hn : 0 < n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (t : ℝ) :
    survivalFun ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic ⟨0, hn⟩)) t =
      survivalFun μ t ^ n := by
  rw [survivalFun_map_orderStatistic_pi, survivalFun_def]
  simp

/-- The active support interval of every order statistic of an i.i.d. sample with common
probability law `μ` coincides with `supportInterval μ`. -/
theorem supportInterval_map_orderStatistic_pi {n : ℕ} (k : Fin n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    supportInterval ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)) =
      supportInterval μ := by
  ext t
  simp only [mem_supportInterval_iff, TauCeti.Probability.cdf_map_orderStatistic_pi,
    survivalFun_map_orderStatistic_pi]
  constructor
  · rintro ⟨hc, hs⟩
    refine ⟨?_, ?_⟩
    · by_contra hle
      have h0 : cdf μ t = 0 := le_antisymm (not_lt.mp hle) (cdf_nonneg μ t)
      have hsum0 : ∑ j ∈ Finset.Icc ((k : ℕ) + 1) n,
          (n.choose j : ℝ) * cdf μ t ^ j * (1 - cdf μ t) ^ (n - j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj1 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
          simp [h0, zero_pow hj1]
      linarith
    · by_contra hle
      have h1 : 1 - cdf μ t = 0 := by
        rw [← survivalFun_def]; exact le_antisymm (not_lt.mp hle) (survivalFun_nonneg μ t)
      have hsum0 : ∑ j ∈ Finset.range ((k : ℕ) + 1),
          (n.choose j : ℝ) * cdf μ t ^ j * (1 - cdf μ t) ^ (n - j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjlt : j < n := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj)
            (Nat.succ_le_of_lt k.isLt)
          have hsub0 : n - j ≠ 0 := by omega
          simp [h1, zero_pow hsub0]
      linarith
  · rintro ⟨hc, hs⟩
    have h1c : 0 < 1 - cdf μ t := by rw [← survivalFun_def]; exact hs
    refine ⟨?_, ?_⟩
    · refine Finset.sum_pos (fun j hj ↦ ?_) ⟨n, Finset.mem_Icc.mpr
        ⟨Nat.succ_le_of_lt k.isLt, le_rfl⟩⟩
      exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Finset.mem_Icc.mp hj).2))
        (pow_pos hc j)) (pow_pos h1c (n - j))
    · refine Finset.sum_pos (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      have hjn : j ≤ n := le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) k.isLt.le
      exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hjn)) (pow_pos hc j))
        (pow_pos h1c (n - j))

/-- Remark 4.1(i): For the sample maximum $X_{(n:n)}$ of `n > 0` i.i.d. components with law `μ`,
$H_{X_{(n:n)}}(\alpha) = H_X(n\alpha)$. -/
theorem cumInfoGen_map_orderStatistic_last {n : ℕ} (hn : 0 < n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (α : ℝ) :
    cumInfoGen ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) α =
      cumInfoGen μ ((n : ℝ) * α) := by
  rw [cumInfoGen_eq_integral, cumInfoGen_eq_integral, supportInterval_map_orderStatistic_pi]
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
  rw [cdf_map_orderStatistic_last hn μ x, ← Real.rpow_natCast, ← Real.rpow_mul (cdf_nonneg μ x)]

/-- Remark 4.1(ii): For the sample minimum $X_{(1:n)}$ of `n > 0` i.i.d. components with law `μ`,
$K_{X_{(1:n)}}(\beta) = K_X(n\beta)$. -/
theorem cumResInfoGen_map_orderStatistic_zero {n : ℕ} (hn : 0 < n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (β : ℝ) :
    cumResInfoGen ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic ⟨0, hn⟩)) β =
      cumResInfoGen μ ((n : ℝ) * β) := by
  rw [cumResInfoGen_eq_integral, cumResInfoGen_eq_integral, supportInterval_map_orderStatistic_pi]
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
  rw [survivalFun_map_orderStatistic_zero hn μ x, ← Real.rpow_natCast,
    ← Real.rpow_mul (survivalFun_nonneg μ x)]

end OrderStatistics

/-! ### CIGF series expansions and expectations for order statistics -/

section OrderStatisticSeries

private lemma tail_sign_nonneg (β : ℝ) :
    let N : ℕ := Nat.ceil |β|
    let s : ℝ := if (-1 : ℝ) ^ N * Ring.choose β N ≥ 0 then 1 else -1
    ∀ k : ℕ, 0 ≤ s * ((-1 : ℝ) ^ (N + k) * Ring.choose β (N + k)) := by
  intro N s k
  induction k with
  | zero =>
    simp only [Nat.add_zero, s]
    split_ifs with h <;> linarith
  | succ k ih =>
    have hβ : β ≤ (N + k : ℝ) := by
      have := (abs_le.mp (Nat.le_ceil |β|)).2
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hstep :
        s * ((-1 : ℝ) ^ (N + (k + 1)) * Ring.choose β (N + (k + 1))) =
          (s * ((-1 : ℝ) ^ (N + k) * Ring.choose β (N + k))) *
            (((N + k : ℝ) - β) / ((N + k : ℝ) + 1)) := by
      rw [← Nat.add_assoc, pow_succ, ringChoose_succ]
      push_cast
      ring
    rw [hstep]
    exact mul_nonneg ih (div_nonneg (sub_nonneg.mpr hβ) (by positivity))

private lemma summable_abs_ringChoose_mul_pow (β : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Summable (fun i : ℕ ↦ |Ring.choose β i| * u ^ i) ∧
      ∑' i : ℕ, |Ring.choose β i| * u ^ i ≤
        (1 - u) ^ β + 2 * ∑ m ∈ Finset.range (Nat.ceil |β|), |Ring.choose β m| := by
  set N : ℕ := Nat.ceil |β|
  set s : ℝ := if (-1 : ℝ) ^ N * Ring.choose β N ≥ 0 then 1 else -1
  have hs_abs : |s| = 1 := by simp only [s]; split_ifs <;> norm_num
  have habs_u : |u| < 1 := by rw [abs_of_nonneg hu0]; exact hu1
  let g : ℕ → ℝ := fun m ↦ s * ((-1 : ℝ) ^ m * Ring.choose β m * u ^ m)
  have hsum_all : HasSum g ((s * (1 - u) ^ β - ∑ m ∈ Finset.range N, g m) +
      ∑ m ∈ Finset.range N, g m) := by
    rw [sub_add_cancel]
    exact (hasSum_ringChoose_one_sub β habs_u).mul_left s
  have hsum_tail := (hasSum_nat_add_iff N).mpr hsum_all
  have htail_eq : ∀ k : ℕ, |Ring.choose β (k + N)| * u ^ (k + N) = g (k + N) := fun k ↦ by
    have hnn := tail_sign_nonneg β k
    have habs_term : |Ring.choose β (N + k)| =
        s * ((-1 : ℝ) ^ (N + k) * Ring.choose β (N + k)) := by
      rw [← abs_of_nonneg hnn, abs_mul, abs_mul, hs_abs, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, one_mul]
    dsimp only [g]
    rw [Nat.add_comm k N, habs_term]
    ring
  have htail_hasSum : HasSum (fun k : ℕ ↦ |Ring.choose β (k + N)| * u ^ (k + N))
      (s * (1 - u) ^ β - ∑ m ∈ Finset.range N, g m) :=
    hsum_tail.congr_fun htail_eq
  have hsumm : Summable (fun i : ℕ ↦ |Ring.choose β i| * u ^ i) :=
    (summable_nat_add_iff N).mp htail_hasSum.summable
  refine ⟨hsumm, ?_⟩
  rw [← hsumm.sum_add_tsum_nat_add N, htail_hasSum.tsum_eq]
  have hpos : 0 ≤ (1 - u) ^ β := Real.rpow_nonneg (sub_nonneg.mpr hu1.le) β
  have head_le : ∑ m ∈ Finset.range N, |Ring.choose β m| * u ^ m ≤
      ∑ m ∈ Finset.range N, |Ring.choose β m| :=
    Finset.sum_le_sum fun m _ ↦ mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu0 hu1.le)
  have hbound : s * (1 - u) ^ β - ∑ m ∈ Finset.range N, g m ≤
      (1 - u) ^ β + ∑ m ∈ Finset.range N, |Ring.choose β m| := by
    have habs_sum :
        |∑ m ∈ Finset.range N, g m| ≤ ∑ m ∈ Finset.range N, |Ring.choose β m| * u ^ m := by
      calc |∑ m ∈ Finset.range N, g m|
          ≤ ∑ m ∈ Finset.range N, |g m| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m ∈ Finset.range N, |Ring.choose β m| * u ^ m := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp only [g]
          rw [abs_mul, abs_mul, abs_mul, hs_abs, one_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, abs_of_nonneg (pow_nonneg hu0 m)]
    calc s * (1 - u) ^ β - ∑ m ∈ Finset.range N, g m
        ≤ |s * (1 - u) ^ β - ∑ m ∈ Finset.range N, g m| := le_abs_self _
      _ ≤ |s * (1 - u) ^ β| + |∑ m ∈ Finset.range N, g m| := abs_sub _ _
      _ = (1 - u) ^ β + |∑ m ∈ Finset.range N, g m| := by
        rw [abs_mul, hs_abs, one_mul, abs_of_nonneg hpos]
      _ ≤ (1 - u) ^ β + ∑ m ∈ Finset.range N, |Ring.choose β m| := by linarith
  linarith

/-- Remark 4.2 (first series): For any `k`-th order statistic $X_{(k+1:n)}$ (`0`-indexed
`k : Fin n`) and $(\alpha, \beta) \in D_{X_{(k+1:n)}}$ with $(\alpha, 0) \in D_{X_{(k+1:n)}}$,
$G_{X_{(k+1:n)}}(\alpha, \beta) =
\sum_{i=0}^\infty (-1)^i \binom{\beta}{i} H_{X_{(k+1:n)}}(i+\alpha)$. -/
theorem cigf_map_orderStatistic_hasSum_cumInfoGen {n : ℕ} (k : Fin n) (μ : Measure ℝ)
    {α β : ℝ}
    (hH : (α, 0) ∈ cigfDomain ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)))
    (hG : (α, β) ∈ cigfDomain ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k))) :
    HasSum (fun i : ℕ ↦ (-1 : ℝ) ^ i * Ring.choose β i *
        cumInfoGen ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)) ((i : ℝ) + α))
      (cigf ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)) α β) := by
  set ν := (Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)
  let f : ℕ → ℝ → ℝ := fun i x ↦ (-1 : ℝ) ^ i * Ring.choose β i * cdf ν x ^ ((i : ℝ) + α)
  let bound : ℕ → ℝ → ℝ := fun i x ↦ |Ring.choose β i| * cdf ν x ^ ((i : ℝ) + α)
  let C : ℝ := 2 * ∑ m ∈ Finset.range (Nat.ceil |β|), |Ring.choose β m|
  let dom : ℝ → ℝ := fun x ↦ cdf ν x ^ α * survivalFun ν x ^ β + C * cdf ν x ^ α
  have hmeas : ∀ i : ℕ, AEStronglyMeasurable (f i) (volume.restrict (supportInterval ν)) := fun i ↦
    ((measurable_const.mul ((monotone_cdf ν).measurable.pow_const _)).aestronglyMeasurable).restrict
  have hdom : ∀ i : ℕ, ∀ᵐ x ∂volume.restrict (supportInterval ν), ‖f i x‖ ≤ bound i x := by
    intro i
    filter_upwards [ae_restrict_mem (measurableSet_supportInterval ν)] with x hx
    have hc := cdf_mem_Ioo_of_mem_supportInterval hx
    dsimp only [f, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Real.rpow_nonneg hc.1.le _)]
  have hsumm : ∀ᵐ x ∂volume.restrict (supportInterval ν), Summable fun i ↦ bound i x := by
    filter_upwards [ae_restrict_mem (measurableSet_supportInterval ν)] with x hx
    have hc := cdf_mem_Ioo_of_mem_supportInterval hx
    have hs := (summable_abs_ringChoose_mul_pow β hc.1.le hc.2).1.mul_left (cdf ν x ^ α)
    refine hs.congr fun i ↦ ?_
    dsimp only [bound]
    rw [Real.rpow_add hc.1, Real.rpow_natCast]
    ring
  have hdom_int : IntegrableOn dom (supportInterval ν) := by
    rw [mem_cigfDomain_iff] at hH hG
    have hH' : IntegrableOn (fun x ↦ cdf ν x ^ α) (supportInterval ν) := by simpa using hH
    exact hG.add (hH'.const_mul C)
  have hbound_int : Integrable (fun x ↦ ∑' i, bound i x) (volume.restrict (supportInterval ν)) := by
    refine hdom_int.mono' ?_ ?_
    · refine AEStronglyMeasurable.tsum fun i ↦ ?_
      exact ((measurable_const.mul
        ((monotone_cdf ν).measurable.pow_const _)).aestronglyMeasurable).restrict
    · filter_upwards [ae_restrict_mem (measurableSet_supportInterval ν)] with x hx
      have hc := cdf_mem_Ioo_of_mem_supportInterval hx
      have htsum_eq : (∑' i, bound i x) =
          cdf ν x ^ α * ∑' i, |Ring.choose β i| * cdf ν x ^ i := by
        rw [← tsum_mul_left]
        congr 1; ext i
        dsimp only [bound]
        rw [Real.rpow_add hc.1, Real.rpow_natCast]
        ring
      rw [Real.norm_of_nonneg (tsum_nonneg fun i ↦ mul_nonneg (abs_nonneg _)
        (Real.rpow_nonneg hc.1.le _)), htsum_eq]
      calc cdf ν x ^ α * ∑' i, |Ring.choose β i| * cdf ν x ^ i
          ≤ cdf ν x ^ α * ((1 - cdf ν x) ^ β + C) :=
            mul_le_mul_of_nonneg_left (summable_abs_ringChoose_mul_pow β hc.1.le hc.2).2
              (Real.rpow_nonneg hc.1.le α)
        _ = dom x := by dsimp only [dom]; rw [survivalFun_def]; ring
  have hpt : ∀ᵐ x ∂volume.restrict (supportInterval ν),
      HasSum (fun i ↦ f i x) (cdf ν x ^ α * survivalFun ν x ^ β) := by
    filter_upwards [ae_restrict_mem (measurableSet_supportInterval ν)] with x hx
    have hc := cdf_mem_Ioo_of_mem_supportInterval hx
    have h1 := (hasSum_ringChoose_one_sub β
      (by rw [abs_of_pos hc.1]; exact hc.2)).mul_left (cdf ν x ^ α)
    rw [← survivalFun_def] at h1
    refine h1.congr_fun fun i ↦ ?_
    dsimp only [f]
    rw [Real.rpow_add hc.1, Real.rpow_natCast]
    ring
  rw [cigf_def]
  exact (hasSum_integral_of_dominated_convergence bound hmeas hdom hsumm hbound_int hpt).congr_fun
    fun i ↦ by rw [cumInfoGen_eq_integral, ← integral_const_mul]

/-- Remark 4.2 (second series): For any `k`-th order statistic $X_{(k+1:n)}$ (`0`-indexed
`k : Fin n`) and $(\alpha, \beta) \in D_{X_{(k+1:n)}}$ with $(0, \beta) \in D_{X_{(k+1:n)}}$,
$G_{X_{(k+1:n)}}(\alpha, \beta) =
\sum_{j=0}^\infty (-1)^j \binom{\alpha}{j} K_{X_{(k+1:n)}}(j+\beta)$. -/
theorem cigf_map_orderStatistic_hasSum_cumResInfoGen {n : ℕ} (k : Fin n) (μ : Measure ℝ)
    {α β : ℝ}
    (hK : (0, β) ∈ cigfDomain ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)))
    (hG : (α, β) ∈ cigfDomain ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k))) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose α j *
        cumResInfoGen ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k))
          ((j : ℝ) + β))
      (cigf ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)) α β) := by
  set ν := (Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)
  let f : ℕ → ℝ → ℝ := fun j x ↦ (-1 : ℝ) ^ j * Ring.choose α j * survivalFun ν x ^ ((j : ℝ) + β)
  let bound : ℕ → ℝ → ℝ := fun j x ↦ |Ring.choose α j| * survivalFun ν x ^ ((j : ℝ) + β)
  let C : ℝ := 2 * ∑ m ∈ Finset.range (Nat.ceil |α|), |Ring.choose α m|
  let dom : ℝ → ℝ := fun x ↦ cdf ν x ^ α * survivalFun ν x ^ β + C * survivalFun ν x ^ β
  have hmeas : ∀ j : ℕ, AEStronglyMeasurable (f j) (volume.restrict (supportInterval ν)) := fun j ↦
    ((measurable_const.mul ((measurable_survivalFun ν).pow_const _)).aestronglyMeasurable).restrict
  have hdom : ∀ j : ℕ, ∀ᵐ x ∂volume.restrict (supportInterval ν), ‖f j x‖ ≤ bound j x := by
    intro j
    filter_upwards [ae_restrict_mem (measurableSet_supportInterval ν)] with x hx
    have hs := survivalFun_mem_Ioo_of_mem_supportInterval hx
    dsimp only [f, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
  have hsumm : ∀ᵐ x ∂volume.restrict (supportInterval ν), Summable fun j ↦ bound j x := by
    filter_upwards [ae_restrict_mem (measurableSet_supportInterval ν)] with x hx
    have hs := survivalFun_mem_Ioo_of_mem_supportInterval hx
    have h1 := (summable_abs_ringChoose_mul_pow α hs.1.le hs.2).1.mul_left (survivalFun ν x ^ β)
    refine h1.congr fun j ↦ ?_
    dsimp only [bound]
    rw [Real.rpow_add hs.1, Real.rpow_natCast]
    ring
  have hdom_int : IntegrableOn dom (supportInterval ν) := by
    rw [mem_cigfDomain_iff] at hK hG
    have hK' : IntegrableOn (fun x ↦ survivalFun ν x ^ β) (supportInterval ν) := by simpa using hK
    exact hG.add (hK'.const_mul C)
  have hbound_int : Integrable (fun x ↦ ∑' j, bound j x) (volume.restrict (supportInterval ν)) := by
    refine hdom_int.mono' ?_ ?_
    · refine AEStronglyMeasurable.tsum fun j ↦ ?_
      exact ((measurable_const.mul
        ((measurable_survivalFun ν).pow_const _)).aestronglyMeasurable).restrict
    · filter_upwards [ae_restrict_mem (measurableSet_supportInterval ν)] with x hx
      have hs := survivalFun_mem_Ioo_of_mem_supportInterval hx
      have htsum_eq : (∑' j, bound j x) =
          survivalFun ν x ^ β * ∑' j, |Ring.choose α j| * survivalFun ν x ^ j := by
        rw [← tsum_mul_left]
        congr 1; ext j
        dsimp only [bound]
        rw [Real.rpow_add hs.1, Real.rpow_natCast]
        ring
      rw [Real.norm_of_nonneg (tsum_nonneg fun j ↦ mul_nonneg (abs_nonneg _)
        (Real.rpow_nonneg hs.1.le _)), htsum_eq]
      calc survivalFun ν x ^ β * ∑' j, |Ring.choose α j| * survivalFun ν x ^ j
          ≤ survivalFun ν x ^ β * ((1 - survivalFun ν x) ^ α + C) :=
            mul_le_mul_of_nonneg_left (summable_abs_ringChoose_mul_pow α hs.1.le hs.2).2
              (Real.rpow_nonneg hs.1.le β)
        _ = dom x := by
          have h1s : 1 - survivalFun ν x = cdf ν x := by rw [survivalFun_def]; ring
          rw [h1s]; ring
  have hpt : ∀ᵐ x ∂volume.restrict (supportInterval ν),
      HasSum (fun j ↦ f j x) (cdf ν x ^ α * survivalFun ν x ^ β) := by
    filter_upwards [ae_restrict_mem (measurableSet_supportInterval ν)] with x hx
    have hs := survivalFun_mem_Ioo_of_mem_supportInterval hx
    have h1 := (hasSum_ringChoose_one_sub α
      (by rw [abs_of_pos hs.1]; exact hs.2)).mul_left (survivalFun ν x ^ β)
    have h1s : 1 - survivalFun ν x = cdf ν x := by rw [survivalFun_def]; ring
    rw [h1s, mul_comm (survivalFun ν x ^ β)] at h1
    refine h1.congr_fun fun j ↦ ?_
    dsimp only [f]
    rw [Real.rpow_add hs.1, Real.rpow_natCast]
    ring
  rw [cigf_def]
  exact (hasSum_integral_of_dominated_convergence bound hmeas hdom hsumm hbound_int hpt).congr_fun
    fun j ↦ by rw [cumResInfoGen_eq_integral, ← integral_const_mul]

/-- Proposition 4.1(i) (`\label{prop G of minimum and maximum order statistcs}`,
Eq. `\eqref{G for maximum order statistic}`):
$G_{X_{(n:n)}}(\alpha, \beta) = \sum_{i=0}^\infty (-1)^i \binom{\beta}{i} H_X(n(i + \alpha))$. -/
theorem cigf_map_orderStatistic_last_hasSum {n : ℕ} (hn : 0 < n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {α β : ℝ}
    (hH : ((n : ℝ) * α, 0) ∈ cigfDomain μ)
    (hG : (α, β) ∈ cigfDomain ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))) :
    HasSum (fun i : ℕ ↦ (-1 : ℝ) ^ i * Ring.choose β i * cumInfoGen μ ((n : ℝ) * ((i : ℝ) + α)))
      (cigf ((Measure.pi fun _ : Fin n ↦ μ).map
        (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) α β) := by
  let kMax : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hH' : (α, 0) ∈ cigfDomain ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic kMax)) := by
    rw [mem_cigfDomain_iff] at hH ⊢
    rw [supportInterval_map_orderStatistic_pi]
    refine hH.congr_fun (fun x _ ↦ ?_) (measurableSet_supportInterval μ)
    simp only [Real.rpow_zero, mul_one]
    rw [cdf_map_orderStatistic_last hn μ x, ← Real.rpow_natCast, ← Real.rpow_mul (cdf_nonneg μ x)]
  exact (cigf_map_orderStatistic_hasSum_cumInfoGen kMax μ hH' hG).congr_fun fun i ↦ by
    rw [cumInfoGen_map_orderStatistic_last hn μ]

/-- Proposition 4.1(ii) (`\label{prop G of minimum and maximum order statistcs}`,
Eq. `\eqref{G for minimum order statistic}`):
$G_{X_{(1:n)}}(\alpha, \beta) = \sum_{j=0}^\infty (-1)^j \binom{\alpha}{j} K_X(n(j + \beta))$. -/
theorem cigf_map_orderStatistic_zero_hasSum {n : ℕ} (hn : 0 < n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {α β : ℝ}
    (hK : (0, (n : ℝ) * β) ∈ cigfDomain μ)
    (hG : (α, β) ∈ cigfDomain ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic ⟨0, hn⟩))) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose α j * cumResInfoGen μ ((n : ℝ) * ((j : ℝ) + β)))
      (cigf ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic ⟨0, hn⟩)) α β) := by
  let kMin : Fin n := ⟨0, hn⟩
  have hK' : (0, β) ∈ cigfDomain ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic kMin)) := by
    rw [mem_cigfDomain_iff] at hK ⊢
    rw [supportInterval_map_orderStatistic_pi]
    refine hK.congr_fun (fun x _ ↦ ?_) (measurableSet_supportInterval μ)
    simp only [Real.rpow_zero, one_mul]
    rw [survivalFun_map_orderStatistic_zero hn μ x, ← Real.rpow_natCast,
      ← Real.rpow_mul (survivalFun_nonneg μ x)]
  exact (cigf_map_orderStatistic_hasSum_cumResInfoGen kMin μ hK' hG).congr_fun fun j ↦ by
    rw [cumResInfoGen_map_orderStatistic_zero hn μ]

/-- Remark 4.2 (expectation of the `k`-th order statistic, `1 ≤ k ≤ n`): for nonnegative i.i.d.
random lifetimes supported on `(0, r)` with finite expectation,
$\mathbb{E}[X_{(k:n)}] = \sum_{j=0}^{k-1} \binom{n}{j} G_X(j, n - j)$. -/
theorem integral_map_orderStatistic_eq_sum_cigf {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    (hl : ∀ x, 0 < x → 0 < cdf μ x) (hint : Integrable id μ) :
    ∫ x, x ∂((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic ⟨k - 1, by omega⟩)) =
      ∑ j ∈ Finset.range k, (n.choose j : ℝ) * cigf μ (j : ℝ) ((n - j : ℕ) : ℝ) := by
  let kf : Fin n := ⟨k - 1, by omega⟩
  set ν := (Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic kf)
  have hmeas_os : Measurable (TauCeti.orderStatistic kf : (Fin n → ℝ) → ℝ) :=
    TauCeti.measurable_orderStatistic kf
  have hν_nonneg : ν (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmeas_os measurableSet_Iio]
    refine measure_mono_null (t := ⋃ i : Fin n, {z : Fin n → ℝ | z i < 0})
      (fun z hz ↦ ?_) (measure_iUnion_null fun i : Fin n ↦ ?_)
    · simp only [Set.mem_preimage, Set.mem_Iio, TauCeti.orderStatistic_def] at hz
      exact Set.mem_iUnion.mpr ⟨Tuple.sort z kf, hz⟩
    · have hproj : (Measure.pi fun _ : Fin n ↦ μ).map (fun z : Fin n → ℝ ↦ z i) = μ :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
      rw [← h0]
      conv_rhs => rw [← hproj]
      rw [Measure.map_apply (measurable_pi_apply i) measurableSet_Iio]
      rfl
  have hν_int : Integrable id ν := by
    rw [integrable_map_measure aestronglyMeasurable_id hmeas_os.aemeasurable]
    have hdom : Integrable (fun z : Fin n → ℝ ↦ ∑ i : Fin n, ‖z i‖)
        (Measure.pi fun _ : Fin n ↦ μ) := by
      have h_ind : ∀ s : Finset (Fin n),
          Integrable (fun z : Fin n → ℝ ↦ ∑ i ∈ s, ‖z i‖) (Measure.pi fun _ : Fin n ↦ μ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) a
          have hint_a : Integrable (fun z : Fin n → ℝ ↦ z a) (Measure.pi fun _ : Fin n ↦ μ) :=
            (hmp.integrable_comp hint.aestronglyMeasurable).mpr hint
          exact hint_a.norm.add ih
      exact h_ind Finset.univ
    refine hdom.mono' hmeas_os.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Function.comp_apply, id_eq, TauCeti.orderStatistic_def]
    exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (z i)) (Finset.mem_univ (Tuple.sort z kf))
  rw [← ProbabilityTheory.integral_survivalFun_Ioi_zero_eq_integral hν_nonneg hν_int]
  have hsupp_sub : supportInterval μ ⊆ Set.Ici 0 := fun x hx ↦ by
    rw [mem_supportInterval_iff] at hx
    by_contra hlt
    have hcdf0 : cdf μ x = 0 := by
      rw [cdf_eq_real, measureReal_def,
        measure_mono_null (Set.Iic_subset_Iio.mpr (not_le.mp hlt)) h0, ENNReal.toReal_zero]
    linarith [hx.1]
  have hdiff1 : volume (supportInterval μ \ Set.Ioi (0 : ℝ)) = 0 :=
    measure_mono_null (fun x hx ↦ Set.mem_singleton_iff.mpr
      (le_antisymm (not_lt.mp hx.2) (hsupp_sub hx.1))) Real.volume_singleton
  have hdiff2 : ∀ x ∈ Set.Ioi (0 : ℝ) \ supportInterval μ, survivalFun ν x = 0 := by
    intro x hx
    have hpos : 0 < cdf μ x := hl x hx.1
    have hnot : ¬(0 < cdf μ x ∧ 0 < survivalFun μ x) := by
      simpa [mem_supportInterval_iff] using hx.2
    push Not at hnot
    have h1c : 1 - cdf μ x = 0 := by
      rw [← survivalFun_def]; exact le_antisymm (hnot hpos) (survivalFun_nonneg μ x)
    dsimp only [ν]
    rw [survivalFun_map_orderStatistic_pi]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt : j < n := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj)
      (Nat.succ_le_of_lt kf.isLt)
    have hsub0 : n - j ≠ 0 := by omega
    simp [h1c, zero_pow hsub0]
  have h2 : (Set.Ioi (0 : ℝ) ∩ supportInterval μ : Set ℝ) =ᵐ[volume] supportInterval μ := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    have hsymm : {x | ¬(x ∈ Set.Ioi (0 : ℝ) ∩ supportInterval μ ↔ x ∈ supportInterval μ)} =
        supportInterval μ \ Set.Ioi (0 : ℝ) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    rw [hsymm]; exact hdiff1
  have h_int_eq : ∫ x in Set.Ioi (0 : ℝ), survivalFun ν x =
      ∫ x in supportInterval μ, survivalFun ν x := by
    have h1 : ∫ x in Set.Ioi (0 : ℝ), survivalFun ν x =
        ∫ x in Set.Ioi (0 : ℝ) ∩ supportInterval μ, survivalFun ν x := by
      rw [← integral_indicator measurableSet_Ioi,
        ← integral_indicator (measurableSet_Ioi.inter (measurableSet_supportInterval μ))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hxi : x ∈ Set.Ioi (0 : ℝ)
      · by_cases hxs : x ∈ supportInterval μ
        · simp [hxi, hxs]
        · simp [hxi, hxs, hdiff2 x ⟨hxi, hxs⟩]
      · simp [hxi]
    rw [h1, setIntegral_congr_set h2]
  rw [h_int_eq]
  have h_sf_supp : IntegrableOn (survivalFun μ) (supportInterval μ) :=
    ((ProbabilityTheory.integrableOn_survivalFun_Ioi_zero hint).mono_set
      Set.inter_subset_left).congr_set_ae h2.symm
  have hint_terms : ∀ j ∈ Finset.range k,
      IntegrableOn
        (fun x ↦ (n.choose j : ℝ) *
          (cdf μ x ^ (j : ℝ) * survivalFun μ x ^ ((n - j : ℕ) : ℝ)))
        (supportInterval μ) := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    refine (h_sf_supp.mono' ?_ ?_).const_mul _
    · exact (((monotone_cdf μ).measurable.pow_const _).mul
        ((measurable_survivalFun μ).pow_const _)).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem (measurableSet_supportInterval μ)] with x _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (cdf_nonneg μ x) _)
        (Real.rpow_nonneg (survivalFun_nonneg μ x) _)), Real.rpow_natCast, Real.rpow_natCast]
      calc cdf μ x ^ j * survivalFun μ x ^ (n - j)
          ≤ 1 * survivalFun μ x :=
            mul_le_mul (pow_le_one₀ (cdf_nonneg μ x) (cdf_le_one μ x))
              (pow_le_of_le_one (survivalFun_nonneg μ x) (survivalFun_le_one μ x) (by omega))
              (pow_nonneg (survivalFun_nonneg μ x) _) zero_le_one
        _ = survivalFun μ x := one_mul _
  have hcongr : EqOn (survivalFun ν)
      (fun x ↦ ∑ j ∈ Finset.range k,
        (n.choose j : ℝ) * (cdf μ x ^ (j : ℝ) * survivalFun μ x ^ ((n - j : ℕ) : ℝ)))
      (supportInterval μ) := by
    intro x _
    dsimp only [ν]
    rw [survivalFun_map_orderStatistic_pi, Nat.sub_add_cancel hk1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_natCast, Real.rpow_natCast, survivalFun_def]; ring
  rw [setIntegral_congr_fun (measurableSet_supportInterval μ) hcongr]
  have h_sum_int : ∀ s : Finset ℕ,
      (∀ j ∈ s, IntegrableOn
        (fun x ↦ (n.choose j : ℝ) * (cdf μ x ^ (j : ℝ) * survivalFun μ x ^ ((n - j : ℕ) : ℝ)))
        (supportInterval μ)) →
      IntegrableOn (fun x ↦ ∑ j ∈ s,
        (n.choose j : ℝ) * (cdf μ x ^ (j : ℝ) * survivalFun μ x ^ ((n - j : ℕ) : ℝ)))
        (supportInterval μ) ∧
      ∫ x in supportInterval μ, ∑ j ∈ s,
        (n.choose j : ℝ) * (cdf μ x ^ (j : ℝ) * survivalFun μ x ^ ((n - j : ℕ) : ℝ)) =
      ∑ j ∈ s, ∫ x in supportInterval μ,
        (n.choose j : ℝ) * (cdf μ x ^ (j : ℝ) * survivalFun μ x ^ ((n - j : ℕ) : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      intro hs
      have h_ih := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
      have ha_int := hs a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add h_ih.1, by rw [integral_add ha_int h_ih.1, h_ih.2]⟩
  rw [(h_sum_int (Finset.range k) hint_terms).2]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, cigf_def]

/-- Remark 4.2 specialization at $k = 1$: for `n > 0` i.i.d. nonnegative lifetimes supported on
`(0, r)` with finite expectation, $\mathbb{E}[X_{(1:n)}] = K_X(n)$. -/
theorem integral_map_orderStatistic_zero_eq_cumResInfoGen {n : ℕ} (hn : 0 < n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    (hl : ∀ x, 0 < x → 0 < cdf μ x) (hint : Integrable id μ) :
    ∫ x, x ∂((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic ⟨0, hn⟩)) =
      cumResInfoGen μ (n : ℝ) := by
  have h := integral_map_orderStatistic_eq_sum_cigf (k := 1) le_rfl hn μ h0 hl hint
  simp only [Nat.sub_self, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.cast_one, one_mul, Nat.cast_zero, Nat.sub_zero] at h
  rw [h, cumResInfoGen_def]

end OrderStatisticSeries

/-! ### Multi-component stress-strength reliability -/

section StressStrength

/-- Reliability $R_{k,n}$ of a $k$-out-of-$n$ multi-component stress-strength system with i.i.d.
component strength distribution `μ` and independent stress distribution `ν` (Eq. `\eqref{eq:Rkn}`):
$R_{k,n} = \sum_{j=k}^{n} \binom{n}{j} \int_{-\infty}^{+\infty}
[\overline{F}(t)]^j [F(t)]^{n-j}\,\mathrm{d}F_T(t)$. -/
noncomputable def stressStrengthReliability (k n : ℕ) (μ ν : Measure ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc k n,
    (n.choose j : ℝ) * ∫ t, survivalFun μ t ^ j * cdf μ t ^ (n - j) ∂ν

/-- Definitional expansion of `stressStrengthReliability`. -/
theorem stressStrengthReliability_def (k n : ℕ) (μ ν : Measure ℝ) :
    stressStrengthReliability k n μ ν =
      ∑ j ∈ Finset.Icc k n,
        (n.choose j : ℝ) * ∫ t, survivalFun μ t ^ j * cdf μ t ^ (n - j) ∂ν := by rfl

/-- Boundary case $R_{0,n} = 1$ (Eq. `\eqref{eq:Rkn}`). -/
theorem stressStrengthReliability_zero (n : ℕ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    stressStrengthReliability 0 n μ ν = 1 := by
  have hIcc : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext j; simp
  rw [stressStrengthReliability_def, hIcc]
  have hint : ∀ j ∈ Finset.range (n + 1),
      Integrable (fun t ↦ (n.choose j : ℝ) * (survivalFun μ t ^ j * cdf μ t ^ (n - j))) ν := by
    intro j _
    refine Integrable.of_bound ?_ (n.choose j : ℝ) (Filter.Eventually.of_forall fun t ↦ ?_)
    · exact (measurable_const.mul (((measurable_survivalFun μ).pow_const j).mul
        ((monotone_cdf μ).measurable.pow_const (n - j)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg (survivalFun_nonneg μ t) _) (pow_nonneg (cdf_nonneg μ t) _)))]
      have hprod1 : survivalFun μ t ^ j * cdf μ t ^ (n - j) ≤ 1 := by
        calc survivalFun μ t ^ j * cdf μ t ^ (n - j)
            ≤ 1 * cdf μ t ^ (n - j) :=
              mul_le_mul_of_nonneg_right
                (pow_le_one₀ (survivalFun_nonneg μ t) (survivalFun_le_one μ t))
                (pow_nonneg (cdf_nonneg μ t) _)
          _ = cdf μ t ^ (n - j) := one_mul _
          _ ≤ 1 := pow_le_one₀ (cdf_nonneg μ t) (cdf_le_one μ t)
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hprod1
  have hsum_eq :
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ∫ t, survivalFun μ t ^ j * cdf μ t ^ (n - j) ∂ν =
      ∫ t, ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (survivalFun μ t ^ j * cdf μ t ^ (n - j)) ∂ν := by
    have h_ind : ∀ s : Finset ℕ,
        (∀ j ∈ s, Integrable (fun t ↦
          (n.choose j : ℝ) * (survivalFun μ t ^ j * cdf μ t ^ (n - j))) ν) →
        Integrable (fun t ↦ ∑ j ∈ s,
          (n.choose j : ℝ) * (survivalFun μ t ^ j * cdf μ t ^ (n - j))) ν ∧
        ∫ t, ∑ j ∈ s, (n.choose j : ℝ) * (survivalFun μ t ^ j * cdf μ t ^ (n - j)) ∂ν =
        ∑ j ∈ s, ∫ t, (n.choose j : ℝ) * (survivalFun μ t ^ j * cdf μ t ^ (n - j)) ∂ν := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨by simp, by simp⟩
      | @insert a s ha ih =>
        intro hs
        have h_ih := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
        have ha_int := hs a (Finset.mem_insert_self a s)
        simp_rw [Finset.sum_insert ha]
        exact ⟨ha_int.add h_ih.1, by rw [integral_add ha_int h_ih.1, h_ih.2]⟩
    rw [(h_ind (Finset.range (n + 1)) hint).2]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
  rw [hsum_eq]
  have hpt : ∀ t : ℝ, ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * (survivalFun μ t ^ j * cdf μ t ^ (n - j)) = 1 := fun t ↦ by
    simp_rw [survivalFun_def]
    have hpow := add_pow (1 - cdf μ t) (cdf μ t) n
    rw [sub_add_cancel, one_pow] at hpow
    have hrew : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((1 - cdf μ t) ^ j * cdf μ t ^ (n - j)) =
        ∑ m ∈ Finset.range (n + 1), (1 - cdf μ t) ^ m * cdf μ t ^ (n - m) * (n.choose m : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew, ← hpow]
  simp [hpt]

/-- Probabilistic interpretation of $R_{k,n}$ (Eq. `\eqref{eq:Rkn}`): on the product space of
i.i.d. strengths $(X_1, \dots, X_n) \sim \mu^{\otimes n}$ and independent stress $T \sim \nu$,
$R_{k,n} = \mathbb{P}[\#\{i : X_i > T\} \ge k]$. -/
theorem stressStrengthReliability_eq_measureReal (k n : ℕ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((Measure.pi fun _ : Fin n ↦ μ).prod ν).real
      {z : (Fin n → ℝ) × ℝ | k ≤ (Finset.univ.filter fun i ↦ z.2 < z.1 i).card} =
      stressStrengthReliability k n μ ν := by
  let S : Set ((Fin n → ℝ) × ℝ) := {z | k ≤ (Finset.univ.filter fun i ↦ z.2 < z.1 i).card}
  have hmeas_card : Measurable (fun z : (Fin n → ℝ) × ℝ ↦
      (Finset.univ.filter fun i ↦ z.2 < z.1 i).card) := by
    have heq : (fun z : (Fin n → ℝ) × ℝ ↦ (Finset.univ.filter fun i ↦ z.2 < z.1 i).card) =
        fun z ↦ ∑ i : Fin n, if z.2 < z.1 i then 1 else 0 := by
      ext z; rw [Finset.card_filter]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
      (measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst))
      measurable_const measurable_const
  have hmeas_S : MeasurableSet S := measurableSet_le measurable_const hmeas_card
  rw [measureReal_def, Measure.prod_apply_symm hmeas_S]
  have hpi_fiber : ∀ t : ℝ,
      (Measure.pi fun _ : Fin n ↦ μ) ((fun x : Fin n → ℝ ↦ (x, t)) ⁻¹' S) =
        ∑ j ∈ Finset.Icc k n, ENNReal.ofReal ((n.choose j : ℝ) *
          (survivalFun μ t ^ j * cdf μ t ^ (n - j))) := by
    intro t
    let cell : Finset (Fin n) → Set (Fin n → ℝ) := fun s ↦
      Set.pi Set.univ fun i ↦ if i ∈ s then Set.Ioi t else Set.Iic t
    have hdisj : PairwiseDisjoint
        (Finset.univ.filter fun s : Finset (Fin n) ↦ k ≤ s.card) cell := by
      intro s₁ _ s₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      apply hne; ext i
      have h1 := hx1 i (Set.mem_univ i)
      have h2 := hx2 i (Set.mem_univ i)
      by_cases hi1 : i ∈ s₁ <;> by_cases hi2 : i ∈ s₂
      · simp [hi1, hi2]
      · simp only [hi1, ↓reduceIte, Set.mem_Ioi, hi2, Set.mem_Iic] at h1 h2; linarith
      · simp only [hi1, ↓reduceIte, Set.mem_Iic, hi2, Set.mem_Ioi] at h1 h2; linarith
      · simp [hi1, hi2]
    have hunion : ((fun x : Fin n → ℝ ↦ (x, t)) ⁻¹' S) =
        ⋃ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ k ≤ s.card), cell s := by
      ext x
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_iUnion, exists_prop]
      constructor
      · intro hx
        refine ⟨Finset.univ.filter fun i ↦ t < x i, hx, fun i _ ↦ ?_⟩
        by_cases hi : t < x i <;> simp [hi, not_lt.mp]
      · rintro ⟨s, hs, hxs⟩
        have heq : (Finset.univ.filter fun i ↦ t < x i) = s := by
          ext i
          have hi := hxs i (Set.mem_univ i)
          by_cases his : i ∈ s
          · simp only [his, ↓reduceIte, Set.mem_Ioi] at hi; simp [his, hi]
          · simp only [his, ↓reduceIte, Set.mem_Iic] at hi; simp [his, not_lt.mpr hi]
        rw [heq]; exact hs
    have hmeas_cell : ∀ s : Finset (Fin n), MeasurableSet (cell s) := fun s ↦
      MeasurableSet.univ_pi fun i ↦ by split_ifs <;> measurability
    rw [hunion, measure_biUnion_finset hdisj (fun s _ ↦ hmeas_cell s)]
    have hcell_val : ∀ s : Finset (Fin n),
        (Measure.pi fun _ : Fin n ↦ μ) (cell s) =
          ENNReal.ofReal (survivalFun μ t ^ s.card * cdf μ t ^ (n - s.card)) := by
      intro s
      rw [Measure.pi_pi]
      have hprod : ∏ i : Fin n, μ (if i ∈ s then Set.Ioi t else Set.Iic t) =
          (∏ i ∈ s, μ (Set.Ioi t)) * (∏ i ∈ Finset.univ \ s, μ (Set.Iic t)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ s), mul_comm]
        congr 1
        · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
        · exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
      have hsf_coe : μ (Set.Ioi t) = ENNReal.ofReal (survivalFun μ t) := by
        rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top μ _)]
      have hcdf_coe : μ (Set.Iic t) = ENNReal.ofReal (cdf μ t) := by
        rw [cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_sdiff,
        Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hsf_coe, hcdf_coe,
        ← ENNReal.ofReal_pow (survivalFun_nonneg μ t), ← ENNReal.ofReal_pow (cdf_nonneg μ t),
        ← ENNReal.ofReal_mul (pow_nonneg (survivalFun_nonneg μ t) _)]
    simp_rw [hcell_val]
    have hgroup := Finset.sum_fiberwise_of_maps_to
      (g := Finset.card) (t := Finset.Icc k n)
      (s := Finset.univ.filter fun s : Finset (Fin n) ↦ k ≤ s.card)
      (fun s hs ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hs).2,
        le_trans (Finset.card_le_univ s) (by simp)⟩)
      (fun s ↦ ENNReal.ofReal (survivalFun μ t ^ s.card * cdf μ t ^ (n - s.card)))
    rw [← hgroup]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hcard_eq : (Finset.univ.filter fun s : Finset (Fin n) ↦
        k ≤ s.card ∧ s.card = j).card = n.choose j := by
      have heq_f : (Finset.univ.filter fun s : Finset (Fin n) ↦ k ≤ s.card ∧ s.card = j) =
          Finset.powersetCard j Finset.univ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ]
        exact ⟨fun h ↦ h.2, fun hj_eq ↦ ⟨hj_eq ▸ (Finset.mem_Icc.mp hj).1, hj_eq⟩⟩
      rw [heq_f, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hconst : ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ k ≤ s.card ∧ s.card = j),
        ENNReal.ofReal (survivalFun μ t ^ s.card * cdf μ t ^ (n - s.card)) =
        ∑ _ ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ k ≤ s.card ∧ s.card = j),
        ENNReal.ofReal (survivalFun μ t ^ j * cdf μ t ^ (n - j)) :=
      Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2.2]
    rw [Finset.filter_filter, hconst, Finset.sum_const, hcard_eq, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hlint_eq : ∫⁻ t, (Measure.pi fun _ : Fin n ↦ μ) ((fun x : Fin n → ℝ ↦ (x, t)) ⁻¹' S) ∂ν =
      ∑ j ∈ Finset.Icc k n, ENNReal.ofReal ((n.choose j : ℝ) *
        ∫ t, survivalFun μ t ^ j * cdf μ t ^ (n - j) ∂ν) := by
    simp_rw [hpi_fiber]
    have h_ind : ∀ s : Finset ℕ,
        ∫⁻ t, ∑ j ∈ s, ENNReal.ofReal ((n.choose j : ℝ) *
          (survivalFun μ t ^ j * cdf μ t ^ (n - j))) ∂ν =
        ∑ j ∈ s, ∫⁻ t, ENNReal.ofReal ((n.choose j : ℝ) *
          (survivalFun μ t ^ j * cdf μ t ^ (n - j))) ∂ν := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hma : Measurable fun t : ℝ ↦
            ENNReal.ofReal ((n.choose a : ℝ) * (survivalFun μ t ^ a * cdf μ t ^ (n - a))) :=
          Measurable.ennreal_ofReal (measurable_const.mul
            (((measurable_survivalFun μ).pow_const a).mul
              ((monotone_cdf μ).measurable.pow_const (n - a))))
        rw [lintegral_add_left hma, ih]
    rw [h_ind]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnn : ∀ t : ℝ, 0 ≤ (n.choose j : ℝ) * (survivalFun μ t ^ j * cdf μ t ^ (n - j)) :=
      fun t ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg (survivalFun_nonneg μ t) _) (pow_nonneg (cdf_nonneg μ t) _))
    have hint_j : Integrable (fun t ↦ (n.choose j : ℝ) *
        (survivalFun μ t ^ j * cdf μ t ^ (n - j))) ν := by
      refine Integrable.of_bound ?_ (n.choose j : ℝ) (Filter.Eventually.of_forall fun t ↦ ?_)
      · exact (measurable_const.mul (((measurable_survivalFun μ).pow_const j).mul
          ((monotone_cdf μ).measurable.pow_const (n - j)))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (hnn t)]
        have hprod1 : survivalFun μ t ^ j * cdf μ t ^ (n - j) ≤ 1 := by
          calc survivalFun μ t ^ j * cdf μ t ^ (n - j)
              ≤ 1 * cdf μ t ^ (n - j) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_one₀ (survivalFun_nonneg μ t) (survivalFun_le_one μ t))
                  (pow_nonneg (cdf_nonneg μ t) _)
            _ = cdf μ t ^ (n - j) := one_mul _
            _ ≤ 1 := pow_le_one₀ (cdf_nonneg μ t) (cdf_le_one μ t)
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) hprod1
    rw [← ofReal_integral_eq_lintegral_ofReal hint_j (Filter.Eventually.of_forall hnn),
      integral_const_mul]
  rw [hlint_eq, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), stressStrengthReliability_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _)
    (integral_nonneg fun t ↦ mul_nonneg (pow_nonneg (survivalFun_nonneg μ t) _)
      (pow_nonneg (cdf_nonneg μ t) _)))]

/-- Identically distributed stress and strength (Eq. `\eqref{eq:linRkn}`): when $T$ has the same
continuous distribution `μ` as each component strength $X_i$ and $0 \le k \le n$,
$R_{k,n} = 1 - \frac{k}{n + 1}$. -/
theorem stressStrengthReliability_same_law {k n : ℕ} (hk : k ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    stressStrengthReliability k n μ μ = 1 - (k : ℝ) / ((n : ℝ) + 1) := by
  rw [stressStrengthReliability_def]
  have hmap := MeasureTheory.Measure.cdf_map_eq_volume_restrict μ
  have hterm : ∀ j ∈ Finset.Icc k n,
      (n.choose j : ℝ) * ∫ t, survivalFun μ t ^ j * cdf μ t ^ (n - j) ∂μ =
        ((n : ℝ) + 1)⁻¹ := by
    intro j hj
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hint_eq : ∫ t, survivalFun μ t ^ j * cdf μ t ^ (n - j) ∂μ =
        ∫ u in (0 : ℝ)..1, u ^ (((n - j : ℕ) : ℝ) + 1 - 1) * (1 - u) ^ ((j : ℝ) + 1 - 1) := by
      have h1 : ∫ t, survivalFun μ t ^ j * cdf μ t ^ (n - j) ∂μ =
          ∫ u, (1 - u) ^ j * u ^ (n - j) ∂(Measure.map (cdf μ) μ) := by
        rw [integral_map (f := fun u : ℝ ↦ (1 - u) ^ j * u ^ (n - j))
          (monotone_cdf μ).measurable.aemeasurable
          (((measurable_const.sub measurable_id).pow_const j).mul
            (measurable_id.pow_const (n - j))).aestronglyMeasurable]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        simp [survivalFun_def]
      rw [h1, hmap, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le zero_le_one]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [add_sub_cancel_right, Real.rpow_natCast]; ring
    rw [hint_eq, TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by positivity)]
    dsimp only [ProbabilityTheory.beta]
    have hΓ_mj : Real.Gamma (((n - j : ℕ) : ℝ) + 1) = ((n - j).factorial : ℝ) :=
      Real.Gamma_nat_eq_factorial (n - j)
    have hΓ_j : Real.Gamma ((j : ℝ) + 1) = (j.factorial : ℝ) := Real.Gamma_nat_eq_factorial j
    have hΓ_n1 : Real.Gamma (((n - j : ℕ) : ℝ) + 1 + ((j : ℝ) + 1)) =
        ((n + 1).factorial : ℝ) := by
      have harg : ((n - j : ℕ) : ℝ) + 1 + ((j : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) + 1 := by
        have hnat : (n - j) + j = n := Nat.sub_add_cancel hjn
        calc ((n - j : ℕ) : ℝ) + 1 + ((j : ℝ) + 1)
            = (((n - j) + j : ℕ) : ℝ) + 1 + 1 := by push_cast; ring
          _ = ((n + 1 : ℕ) : ℝ) + 1 := by rw [hnat]; push_cast; ring
      rw [harg, Real.Gamma_nat_eq_factorial]
    rw [hΓ_mj, hΓ_j, hΓ_n1]
    have hchoose : (n.choose j : ℝ) * (((n - j).factorial : ℝ) * (j.factorial : ℝ)) =
        (n.factorial : ℝ) := by
      have hnat : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
      linarith [show (n.choose j : ℝ) * (((n - j).factorial : ℝ) * (j.factorial : ℝ)) =
        (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) by ring]
    have hfact_succ : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    calc (n.choose j : ℝ) * ((((n - j).factorial : ℝ) * (j.factorial : ℝ)) /
          ((n + 1).factorial : ℝ))
        = ((n.choose j : ℝ) * (((n - j).factorial : ℝ) * (j.factorial : ℝ))) /
            ((n + 1).factorial : ℝ) := by ring
      _ = (n.factorial : ℝ) / (((n : ℝ) + 1) * (n.factorial : ℝ)) := by rw [hchoose, hfact_succ]
      _ = ((n : ℝ) + 1)⁻¹ := by field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hcard : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - (k : ℝ) := by
    rw [Nat.cast_sub (Nat.le_succ_of_le hk)]; push_cast; ring
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hcard]; field_simp

/-- Proposition 4.2: when the component strengths $X_1, \dots, X_n$ have
finite support interval `(l, r)` (`l < r`) and the stress $T$ is uniformly distributed on `(l, r)`,
$R_{k,n} = \frac{1}{r - l} \sum_{j=k}^{n} \binom{n}{j} G_X(n - j, j)$. -/
theorem stressStrengthReliability_uniform {l r : ℝ} (hlr : l < r) (k n : ℕ) {μ : Measure ℝ}
    (hsupp : supportInterval μ =ᵐ[volume] Set.Ioo l r) :
    stressStrengthReliability k n μ (TauCeti.Probability.uniformMeasure l r) =
      (r - l)⁻¹ * ∑ j ∈ Finset.Icc k n, (n.choose j : ℝ) * cigf μ ((n - j : ℕ) : ℝ) (j : ℝ) := by
  rw [stressStrengthReliability_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.Probability.integral_uniformMeasure hlr.le, smul_eq_mul,
    intervalIntegral.integral_of_le hlr.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_set hsupp.symm, cigf_def]
  have hcongr : EqOn (fun t ↦ survivalFun μ t ^ j * cdf μ t ^ (n - j))
      (fun t ↦ cdf μ t ^ ((n - j : ℕ) : ℝ) * survivalFun μ t ^ (j : ℝ)) (supportInterval μ) :=
    fun t _ ↦ by
      dsimp only
      rw [← Real.rpow_natCast (cdf μ t), ← Real.rpow_natCast (survivalFun μ t), mul_comm]
  rw [setIntegral_congr_fun (measurableSet_supportInterval μ) hcongr]
  ring

/-- Iterative recurrence for $R_{k,n}$ under uniform stress on `(l, r)`:
$R_{k+1,n} = R_{k,n} - \frac{1}{r - l} \binom{n}{k} G_X(n - k, k)$ for $0 \le k < n$. -/
theorem stressStrengthReliability_uniform_succ {l r : ℝ} (hlr : l < r) {k n : ℕ} (hkn : k < n)
    {μ : Measure ℝ} (hsupp : supportInterval μ =ᵐ[volume] Set.Ioo l r) :
    stressStrengthReliability (k + 1) n μ (TauCeti.Probability.uniformMeasure l r) =
      stressStrengthReliability k n μ (TauCeti.Probability.uniformMeasure l r) -
        (r - l)⁻¹ * (n.choose k : ℝ) * cigf μ ((n - k : ℕ) : ℝ) (k : ℝ) := by
  rw [stressStrengthReliability_uniform hlr (k + 1) n hsupp,
    stressStrengthReliability_uniform hlr k n hsupp]
  have hsplit : ∑ j ∈ Finset.Icc k n, (n.choose j : ℝ) * cigf μ ((n - j : ℕ) : ℝ) (j : ℝ) =
      (n.choose k : ℝ) * cigf μ ((n - k : ℕ) : ℝ) (k : ℝ) +
        ∑ j ∈ Finset.Icc (k + 1) n, (n.choose j : ℝ) * cigf μ ((n - j : ℕ) : ℝ) (j : ℝ) := by
    rw [← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc, ← Nat.succ_eq_add_one]
    exact Finset.sum_eq_sum_Ico_succ_bot
      (f := fun j ↦ (n.choose j : ℝ) * cigf μ ((n - j : ℕ) : ℝ) (j : ℝ)) (Nat.lt_succ_of_lt hkn)
  rw [hsplit]; ring

/-- Multi-component stress-strength reliability for Power$(\theta)$ component strengths
(`ProbabilityTheory.betaMeasure θ 1`, a probability measure by
`ProbabilityTheory.isProbabilityMeasureBeta hθ one_pos`) and $\mathrm{Uniform}(0, 1)$ stress
(Eq. `\eqref{eq:powerRkn}`): for $\theta > 0$ and $0 \le k \le n$,
$R_{k,n} = \frac{\Gamma(n + 1)\,\Gamma(n - k + 1 + \frac{1}{\theta})}
{\Gamma(n + 1 + \frac{1}{\theta})\,\Gamma(n - k + 1)}$. -/
theorem stressStrengthReliability_power {θ : ℝ} (hθ : 0 < θ) {k n : ℕ} (hk : k ≤ n) :
    stressStrengthReliability k n (ProbabilityTheory.betaMeasure θ 1)
        (TauCeti.Probability.uniformMeasure 0 1) =
      (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) - (k : ℝ) + 1 + θ⁻¹)) /
        (Real.Gamma ((n : ℝ) + 1 + θ⁻¹) * Real.Gamma ((n : ℝ) - (k : ℝ) + 1)) := by
  have hsupp : supportInterval (ProbabilityTheory.betaMeasure θ 1) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun _ ↦ by rw [supportInterval_powerMeasure hθ]
  rw [stressStrengthReliability_uniform zero_lt_one k n hsupp, sub_zero, inv_one, one_mul]
  let T : ℕ → ℝ := fun j ↦
    (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n - j : ℕ) + 1 + θ⁻¹)) /
      (Real.Gamma ((n : ℝ) + 1 + θ⁻¹) * Real.Gamma ((n - j : ℕ) + 1))
  have hterm : ∀ j ≤ n,
      (n.choose j : ℝ) *
          cigf (ProbabilityTheory.betaMeasure θ 1) ((n - j : ℕ) : ℝ) (j : ℝ) =
        (n.choose j : ℝ) * θ⁻¹ *
          ProbabilityTheory.beta (((n - j : ℕ) : ℝ) + θ⁻¹) ((j : ℝ) + 1) := by
    intro j _
    have h1 : -(1 / θ) < ((n - j : ℕ) : ℝ) :=
      lt_of_lt_of_le (neg_lt_zero.mpr (one_div_pos.mpr hθ)) (Nat.cast_nonneg _)
    have h2 : (-1 : ℝ) < (j : ℝ) :=
      lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
    rw [cigf_powerMeasure hθ h1 h2, one_div]
    ring
  have hTn :
      (n.choose n : ℝ) *
          cigf (ProbabilityTheory.betaMeasure θ 1) ((n - n : ℕ) : ℝ) (n : ℝ) = T n := by
    rw [hterm n le_rfl]
    dsimp only [ProbabilityTheory.beta, T]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.cast_zero, zero_add]
    have hΓ : Real.Gamma (1 + θ⁻¹) = θ⁻¹ * Real.Gamma θ⁻¹ := by
      rw [add_comm, Real.Gamma_add_one (inv_ne_zero hθ.ne')]
    have hcomm : θ⁻¹ + ((n : ℝ) + 1) = (n : ℝ) + 1 + θ⁻¹ := by ring
    rw [hΓ, hcomm, Real.Gamma_one, mul_one]; ring
  have hdiff : ∀ j < n,
      (n.choose j : ℝ) *
          cigf (ProbabilityTheory.betaMeasure θ 1) ((n - j : ℕ) : ℝ) (j : ℝ) =
        T j - T (j + 1) := by
    intro j hjn
    rw [hterm j hjn.le]
    dsimp only [ProbabilityTheory.beta, T]
    have hab : ((n - j : ℕ) : ℝ) + θ⁻¹ + ((j : ℝ) + 1) = (n : ℝ) + 1 + θ⁻¹ := by
      have hnat : (n - j) + j = n := Nat.sub_add_cancel hjn.le
      calc ((n - j : ℕ) : ℝ) + θ⁻¹ + ((j : ℝ) + 1)
          = (((n - j) + j : ℕ) : ℝ) + 1 + θ⁻¹ := by push_cast; ring
        _ = (n : ℝ) + 1 + θ⁻¹ := by rw [hnat]
    have hsub_succ : ((n - j : ℕ) : ℝ) = ((n - (j + 1) : ℕ) : ℝ) + 1 := by
      have : n - j = (n - (j + 1)) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    have hchoose : (n.choose j : ℝ) * (((n - j).factorial : ℝ) * (j.factorial : ℝ)) =
        (n.factorial : ℝ) := by
      have hnat : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn.le
      linarith [show (n.choose j : ℝ) * (((n - j).factorial : ℝ) * (j.factorial : ℝ)) =
        (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) by ring]
    have hΓ_n : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
    have hΓ_j : Real.Gamma ((j : ℝ) + 1) = (j.factorial : ℝ) := Real.Gamma_nat_eq_factorial j
    have hΓ_mj : Real.Gamma (((n - j : ℕ) : ℝ) + 1) = ((n - j).factorial : ℝ) :=
      Real.Gamma_nat_eq_factorial (n - j)
    have hΓ1 : Real.Gamma (((n - j : ℕ) : ℝ) + 1 + θ⁻¹) =
        (((n - j : ℕ) : ℝ) + θ⁻¹) * Real.Gamma (((n - j : ℕ) : ℝ) + θ⁻¹) := by
      have : ((n - j : ℕ) : ℝ) + 1 + θ⁻¹ = (((n - j : ℕ) : ℝ) + θ⁻¹) + 1 := by ring
      rw [this, Real.Gamma_add_one (by positivity)]
    have hmj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by
      have : 1 ≤ n - j := by omega
      positivity
    have hΓ2 : Real.Gamma (((n - j : ℕ) : ℝ) + 1) =
        ((n - j : ℕ) : ℝ) * Real.Gamma ((n - j : ℕ) : ℝ) := Real.Gamma_add_one hmj_pos.ne'
    have hΓ_den1 : Real.Gamma ((n : ℝ) + 1 + θ⁻¹) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hΓ_den2 : Real.Gamma ((n - j : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hmj_pos).ne'
    have hΓ_den3 : Real.Gamma (((n - j : ℕ) : ℝ) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hmj_ne : ((n - j : ℕ) : ℝ) ≠ 0 := hmj_pos.ne'
    have hθ_ne : θ ≠ 0 := hθ.ne'
    have hrew1 : ((n - (j + 1) : ℕ) : ℝ) + 1 + θ⁻¹ = ((n - j : ℕ) : ℝ) + θ⁻¹ := by linarith
    have hrew2 : ((n - (j + 1) : ℕ) : ℝ) + 1 = ((n - j : ℕ) : ℝ) := by linarith
    rw [hab]
    calc (n.choose j : ℝ) * θ⁻¹ *
          (Real.Gamma (((n - j : ℕ) : ℝ) + θ⁻¹) * Real.Gamma ((j : ℝ) + 1) /
            Real.Gamma ((n : ℝ) + 1 + θ⁻¹))
        = θ⁻¹ * (((n.choose j : ℝ) * (((n - j).factorial : ℝ) * (j.factorial : ℝ))) *
            Real.Gamma (((n - j : ℕ) : ℝ) + θ⁻¹)) /
            (Real.Gamma ((n : ℝ) + 1 + θ⁻¹) * ((n - j).factorial : ℝ)) := by
          rw [hΓ_j]
          have : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp
      _ = θ⁻¹ * (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (((n - j : ℕ) : ℝ) + θ⁻¹)) /
            (Real.Gamma ((n : ℝ) + 1 + θ⁻¹) * Real.Gamma (((n - j : ℕ) : ℝ) + 1)) := by
          rw [hchoose, ← hΓ_n, ← hΓ_mj]
      _ = (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (((n - j : ℕ) : ℝ) + 1 + θ⁻¹)) /
            (Real.Gamma ((n : ℝ) + 1 + θ⁻¹) * Real.Gamma (((n - j : ℕ) : ℝ) + 1)) -
          (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (((n - (j + 1) : ℕ) : ℝ) + 1 + θ⁻¹)) /
            (Real.Gamma ((n : ℝ) + 1 + θ⁻¹) * Real.Gamma (((n - (j + 1) : ℕ) : ℝ) + 1)) := by
          rw [hrew1, hrew2, hΓ1, hΓ2]; field_simp; ring
  have hsum : ∀ m k, k + m = n →
      ∑ j ∈ Finset.Icc k n,
        (n.choose j : ℝ) * cigf (ProbabilityTheory.betaMeasure θ 1) ((n - j : ℕ) : ℝ) (j : ℝ) =
        T k := by
    intro m
    induction m with
    | zero =>
      intro k hkm
      have hkn : k = n := by omega
      subst hkn
      simp only [Finset.Icc_self, Finset.sum_singleton]
      exact hTn
    | succ m ih =>
      intro k hkm
      have hsplit : Finset.Icc k n = insert k (Finset.Icc (k + 1) n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih (k + 1) (by omega), hdiff k (by omega),
        sub_add_cancel]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [hsum m k hm.symm]
  dsimp only [T]
  rw [Nat.cast_sub hk]

/-- Reduction of Eq. `\eqref{eq:powerRkn}` at $\theta = 1$ (standard uniform strengths,
`ProbabilityTheory.betaMeasure 1 1`, a probability measure by
`ProbabilityTheory.isProbabilityMeasureBeta one_pos one_pos`) to
Eq. `\eqref{eq:linRkn}`: $R_{k,n} = 1 - \frac{k}{n + 1}$. -/
theorem stressStrengthReliability_power_one {k n : ℕ} (hk : k ≤ n) :
    stressStrengthReliability k n (ProbabilityTheory.betaMeasure 1 1)
        (TauCeti.Probability.uniformMeasure 0 1) =
      1 - (k : ℝ) / ((n : ℝ) + 1) := by
  rw [stressStrengthReliability_power zero_lt_one hk, inv_one]
  have hΓ1 : Real.Gamma ((n : ℝ) + 1 + 1) = ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) :=
    Real.Gamma_add_one (by positivity)
  have hΓ2 : Real.Gamma ((n : ℝ) - (k : ℝ) + 1 + 1) =
      ((n : ℝ) - (k : ℝ) + 1) * Real.Gamma ((n : ℝ) - (k : ℝ) + 1) :=
    Real.Gamma_add_one (by have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk; linarith)
  have hden1 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hden2 : Real.Gamma ((n : ℝ) - (k : ℝ) + 1) ≠ 0 := by
    have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hΓ1, hΓ2]; field_simp; ring

end StressStrength

end Papers.arxiv_2307_14290
