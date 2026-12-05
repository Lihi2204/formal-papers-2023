module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lev B. Klebanov, Yulia V. Kuvaeva,
   "Heavy-tailed probability distributions in social sciences", arXiv:2301.09393 (v1),
   https://arxiv.org/abs/2301.09393v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2301_09393.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.CharFun
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Capital Distribution Models: Geometric and Fractional-Geometric Random Horizons

This module formalizes Section 2, Theorems 2.1 and 2.2, of
Lev B. Klebanov and Yulia V. Kuvaeva,
*Heavy-tailed probability distributions in social sciences* (`arXiv:2301.09393v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2301_09393.shiftedGeometricMeasure`: 1-shifted geometric distribution
  `(ProbabilityTheory.geometricMeasure p).map (· + 1)` on `{1, 2, ...}` (`main.tex:124`),
  paired with `ProbabilityTheory.HasLaw` and `TauCeti.Probability.pgf`.
- `Papers.arxiv_2301_09393.theorem_2_1_pos`, `Papers.arxiv_2301_09393.theorem_2_1_neg`,
  `Papers.arxiv_2301_09393.theorem_2_1`: **Theorem 2.1 (`\label{th1}`, `main.tex:129-137`)**,
  establishing Pareto(1, 1/a) limiting distributions for `a = 𝔼[log X_0] > 0` (`x ≥ 1`) and
  power-law `x^{-(1/a)}` limits for `a < 0` (`0 < x ≤ 1`), together with
  `Papers.arxiv_2301_09393.theorem_2_1_neg_literal_counterexample` noting the exponent sign
  normalization (`1 / (-a) = -(1 / a) > 0`).
- `Papers.arxiv_2301_09393.HasFractionalGeomPGF`: stopping distribution with fractional-geometric
  probability generating function `p^{1/m} z / (1 - (1 - p) z^m)^{1/m}` (`main.tex:142-143`),
  characteristic function `HasFractionalGeomPGF.charFun_mul`, and weak limit
  `HasFractionalGeomPGF.tendstoInDistribution_mul` (`p * N_p → Gamma(1/m, 1/m)` as `p → 0`).
- `Papers.arxiv_2301_09393.theorem_2_2`: **Theorem 2.2 (`\label{th2}`, `main.tex:150-157`)**,
  proving the corrected log-gamma limiting integral
  `∫_{1}^{x} (b^{1/m} Γ(1/m) u^{1 + 1/b} (log u)^{1 - 1/m})^{-1} du` (`b = m * a`) deduced in
  `main.tex:155-156`.
- `Papers.arxiv_2301_09393.theorem_2_2_literal_counterexample`: explicit counterexample (`m = 1`,
  `a = 2`, `b = 2`, `x = e`) showing that the literal display formula in `main.tex:151` (which
  writes `u^{1 + 1/m}` instead of `u^{1 + 1/b}`) does not equal the true limiting distribution.

## Source correspondence

- `main.tex` (`\label{sec2}`, lines 122–157).

## Formalization Notes

See `README.md#formalization-notes` (Theorem 2.2 display exponent `u^{1 + 1/m}` vs.
`u^{1 + 1/b}`).
-/

public section

namespace Papers.arxiv_2301_09393

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

section ComplexPGF

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Complex-variable probability generating function series expansion on the closed unit disk:
for `‖w‖ ≤ 1`, `∫ ω, w ^ N ω ∂P = ∑' k : ℕ, (P.real {ω | N ω = k} : ℂ) * w ^ k`. -/
theorem complex_pgf_eq_tsum {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → ℕ} (hN : Measurable N) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∫ ω, w ^ (N ω) ∂P = ∑' k : ℕ, (P.real {ω | N ω = k} : ℂ) * w ^ k := by
  have hint : Integrable (fun ω ↦ w ^ (N ω)) P := by
    refine Integrable.of_bound (hN.const_pow w).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun ω ↦ by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg w) hw
  have h_cover : (⋃ k : ℕ, {ω | N ω = k}) = Set.univ := by
    ext ω
    simp
  have h_disj : Pairwise fun k₁ k₂ : ℕ ↦ Disjoint {ω | N ω = k₁} {ω | N ω = k₂} := by
    intro k₁ k₂ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have h_tsum := integral_iUnion (fun k ↦ hN (measurableSet_singleton k)) h_disj hint.integrableOn
  have h_cover' : (⋃ n : ℕ, N ⁻¹' {n}) = Set.univ := h_cover
  rw [h_cover', setIntegral_univ] at h_tsum
  rw [h_tsum]
  congr 1 with k
  have h_set_eq : Set.EqOn (fun ω ↦ w ^ (N ω)) (fun _ ↦ w ^ k) {ω | N ω = k} := by
    intro ω (hω : N ω = k)
    simp [hω]
  rw [setIntegral_congr_fun (hN (measurableSet_singleton k)) h_set_eq, setIntegral_const,
    Complex.real_smul]
  rfl

/-- Summability of the real probability mass function `k ↦ P.real {ω | N ω = k}` of an
`ℕ`-valued random variable. -/
theorem summable_measureReal_eq_nat {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → ℕ} (hN : Measurable N) :
    Summable (fun k : ℕ ↦ P.real {ω | N ω = k}) := by
  have h_disj : Pairwise fun k₁ k₂ : ℕ ↦ Disjoint {ω | N ω = k₁} {ω | N ω = k₂} := by
    intro k₁ k₂ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have h_eq : (fun k : ℕ ↦ ∫ _ in {ω | N ω = k}, (1 : ℝ) ∂P) =
      fun k : ℕ ↦ P.real {ω | N ω = k} := by
    ext k
    rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one]
  rw [← h_eq]
  exact (hasSum_integral_iUnion (fun k ↦ hN (measurableSet_singleton k)) h_disj
    (integrable_const (1 : ℝ)).integrableOn).summable

/-- Characteristic function of `p * N` expressed via the probability generating function power
series at `w = Complex.exp (Complex.I * t * p)`. -/
theorem charFun_mul_eq_tsum {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → ℕ} (hN : Measurable N) (p t : ℝ) :
    charFun (P.map (fun ω ↦ p * (N ω : ℝ))) t =
      ∑' k : ℕ, (P.real {ω | N ω = k} : ℂ) * (Complex.exp (Complex.I * t * p)) ^ k := by
  have hmeas : Measurable (fun ω ↦ p * (N ω : ℝ)) :=
    measurable_const.mul ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hN)
  rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop)]
  have hfun : (fun ω ↦ Complex.exp ((t : ℂ) * ((p * (N ω : ℝ) : ℝ) : ℂ) * Complex.I)) =
      fun ω ↦ (Complex.exp (Complex.I * t * p)) ^ (N ω) := by
    ext ω
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hfun]
  have hw : ‖Complex.exp (Complex.I * (t : ℂ) * (p : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have hre : (Complex.I * (t : ℂ) * (p : ℂ)).re = 0 := by
      simp [mul_assoc]
    simp [hre]
  exact complex_pgf_eq_tsum hN hw

/-- Pointwise convergence of characteristic functions along `𝓝[Δ] 0` implies convergence in
distribution of `p * N_p` to `μ₀` via Lévy's continuity theorem (`TendstoInDistribution`). -/
theorem tendstoInDistribution_mul_of_tendsto_charFun {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {Δ : Set ℝ} {N : ℝ → Ω → ℕ}
    (hN : ∀ p, Measurable (N p))
    (hcf : ∀ t : ℝ, Tendsto (fun p ↦ charFun (P.map (fun ω ↦ p * (N p ω : ℝ))) t)
      (𝓝[Δ] 0) (𝓝 (charFun μ₀ t))) :
    TendstoInDistribution (fun p ω ↦ p * (N p ω : ℝ)) (𝓝[Δ] 0) id (fun _ ↦ P) μ₀ where
  forall_aemeasurable p :=
    (measurable_const.mul ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hN p))).aemeasurable
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    refine Filter.tendsto_of_seq_tendsto fun u hu ↦ ?_
    have hprob : ∀ p : ℝ, IsProbabilityMeasure (P.map (fun ω ↦ p * (N p ω : ℝ))) := fun p ↦
      ⟨by
        have hm : Measurable (fun ω ↦ p * (N p ω : ℝ)) :=
          measurable_const.mul ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hN p))
        rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hprob_id : IsProbabilityMeasure (μ₀.map id) := by
      rw [Measure.map_id]
      infer_instance
    have hseq : ∀ t : ℝ, Tendsto
        (fun n ↦ charFun ((⟨P.map (fun ω ↦ u n * (N (u n) ω : ℝ)), hprob (u n)⟩ :
          ProbabilityMeasure ℝ) : Measure ℝ) t)
        atTop (𝓝 (charFun ((⟨μ₀.map id, hprob_id⟩ : ProbabilityMeasure ℝ) : Measure ℝ) t)) := by
      intro t
      dsimp only
      rw [Measure.map_id]
      exact (hcf t).comp hu
    exact ProbabilityMeasure.tendsto_of_tendsto_charFun hseq

/-- If `p * N_p` converges in distribution along `𝓝[Δ] 0` to an atomless measure `μ₀`
concentrated on `(0, ∞)`, then `N_p → ∞` in probability along `𝓝[Δ] 0`. -/
theorem tendsto_measureReal_le_atTop_of_tendstoInDistribution {P : Measure Ω}
    [IsProbabilityMeasure P] {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] (hμ₀_pos : μ₀ (Set.Iic 0) = 0)
    {Δ : Set ℝ} (hΔ : Δ ⊆ Set.Ioo 0 1) {N : ℝ → Ω → ℕ}
    (htend : TendstoInDistribution (fun p ω ↦ p * (N p ω : ℝ)) (𝓝[Δ] 0) id (fun _ ↦ P) μ₀)
    (M : ℕ) :
    Tendsto (fun p ↦ P.real {ω | N p ω ≤ M}) (𝓝[Δ] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_iic_tendsto : Tendsto (fun n : ℕ ↦ μ₀ (Set.Iic (1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (μ₀ (⋂ n : ℕ, Set.Iic (1 / ((n : ℝ) + 1))))) := by
    refine tendsto_measure_iInter_atTop (fun n ↦ measurableSet_Iic.nullMeasurableSet) ?_
      ⟨0, measure_ne_top μ₀ _⟩
    intro i j hij
    refine Set.Iic_subset_Iic.mpr ?_
    gcongr
  have h_inter_eq : (⋂ n : ℕ, Set.Iic (1 / ((n : ℝ) + 1))) = Set.Iic (0 : ℝ) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Iic]
    refine ⟨fun hx ↦ ?_, fun hx n ↦ hx.trans (by positivity)⟩
    by_contra! hxpos
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / x)
    have h1 : 1 / ((n : ℝ) + 1) < x := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : 1 < x * (n : ℝ) := by linarith [(div_lt_iff₀ hxpos).mp hn]
      nlinarith
    exact not_lt_of_ge (hx n) h1
  rw [h_inter_eq, hμ₀_pos] at h_iic_tendsto
  have h_real_tendsto : Tendsto (fun n : ℕ ↦ μ₀.real (Set.Iic (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_iic_tendsto
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp h_real_tendsto) (ε / 2) (half_pos hε)
  let δ : ℝ := 1 / ((K : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hμ₀_δ : μ₀.real (Set.Iic δ) < ε / 2 := by
    have h0 := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h0
    exact h0
  have : NullSingletonClass (μ₀.map id) := by
    rw [Measure.map_id]
    infer_instance
  have h_unif := (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    htend.forall_aemeasurable htend.aemeasurable_limit).mp htend
  have h_le_δ : Tendsto (fun p ↦ P.real {ω | p * (N p ω : ℝ) ≤ δ}) (𝓝[Δ] 0)
      (𝓝 (μ₀.real {x : ℝ | x ≤ δ})) := by
    rw [Metric.tendsto_nhds] at h_unif ⊢
    intro η hη
    filter_upwards [h_unif η hη] with p hp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sSup_nonneg _)] at hp
    · have hmem : |P.real {ω | p * (N p ω : ℝ) ≤ δ} - μ₀.real {x : ℝ | x ≤ δ}| ≤
          sSup (Set.range fun x : ℝ ↦
            |P.real {ω | p * (N p ω : ℝ) ≤ x} - μ₀.real {y : ℝ | y ≤ x}|) :=
        le_csSup (bddAbove_range_abs_measureReal_le_sub P μ₀ (fun ω ↦ p * (N p ω : ℝ)) id)
          ⟨δ, rfl⟩
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hmem hp
    · rintro _ ⟨x, rfl⟩
      exact abs_nonneg _
  have h_tend_mul : Tendsto (fun p : ℝ ↦ p * (M : ℝ)) (𝓝[Δ] 0) (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ ↦ p * (M : ℝ)) (𝓝[Δ] 0) (𝓝 ((0 : ℝ) * (M : ℝ))) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (M : ℝ)
    rwa [zero_mul] at h1
  filter_upwards [self_mem_nhdsWithin,
    Metric.tendsto_nhds.mp h_tend_mul δ hδ_pos,
    Metric.tendsto_nhds.mp h_le_δ (ε / 2) (half_pos hε)] with p hpΔ hp_mul hp_δ
  have hp_pos : 0 < p := (hΔ hpΔ).1
  have hpM_le : p * (M : ℝ) ≤ δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hp_mul
    exact hp_mul.le
  have h_sub : {ω | N p ω ≤ M} ⊆ {ω | p * (N p ω : ℝ) ≤ δ} := by
    intro ω (hω : N p ω ≤ M)
    have hω' : (N p ω : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hω
    calc
      p * (N p ω : ℝ) ≤ p * (M : ℝ) := mul_le_mul_of_nonneg_left hω' hp_pos.le
      _ ≤ δ := hpM_le
  have h_le_bound : P.real {ω | p * (N p ω : ℝ) ≤ δ} < ε := by
    have h1 := (abs_lt.mp (by simpa [Real.dist_eq] using hp_δ)).2
    change μ₀.real {x : ℝ | x ≤ δ} < ε / 2 at hμ₀_δ
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact lt_of_le_of_lt (measureReal_mono h_sub) h_le_bound

/-- Unified Slutsky and log-CDF transfer theorem for random products `Z_p = ∏_{j < ν_p} X_j^p`:
if the characteristic function of `p * ν_p` converges along `𝓝[Δ] 0` to that of an atomless
measure `μ₀` concentrated on `(0, ∞)`, and `a = 𝔼[log X_0] ≠ 0`, then
`P {Z_p < x} → μ₀ {u | u * a < log x}` for every `x > 0`. -/
theorem tendsto_measureReal_randomProduct_lt_of_scale_tendsto {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {ν_X : Measure ℝ} (hX : IsPositiveIIDSeq X ν_X P)
    {Δ : Set ℝ} {ν : ℝ → Ω → ℕ} (hν : IsRandomHorizonFamily X Δ ν P)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
    (hμ₀_pos : μ₀ (Set.Iic 0) = 0)
    (hcf : ∀ t : ℝ, Tendsto (fun p ↦ charFun (P.map (fun ω ↦ p * (ν p ω : ℝ))) t)
      (𝓝[Δ] 0) (𝓝 (charFun μ₀ t)))
    (ha : ∫ ω, Real.log (X 0 ω) ∂P ≠ 0) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun p ↦ P.real {ω | randomProduct X (ν p) p ω < x}) (𝓝[Δ] 0)
      (𝓝 (μ₀.real {u : ℝ | u * (∫ ω, Real.log (X 0 ω) ∂P) < Real.log x})) := by
  classical
  have : IsProbabilityMeasure P := hX.1.isProbabilityMeasure_left
  have : NeBot (𝓝[Δ] 0) := hν.2.1
  let a : ℝ := ∫ ω, Real.log (X 0 ω) ∂P
  let ν' : ℝ → Ω → ℕ := fun p ω ↦ if p ∈ Δ then ν p ω else 1
  have hν'_meas : ∀ p, Measurable (ν' p) := by
    intro p
    dsimp only [ν']
    split_ifs with hp
    · exact (hν.2.2 p hp).1
    · exact measurable_const
  have hν'_eq : ∀ p ∈ Δ, ν' p = ν p := fun p hp ↦ by
    funext ω
    simp [ν', hp]
  have hcf' : ∀ t : ℝ, Tendsto (fun p ↦ charFun (P.map (fun ω ↦ p * (ν' p ω : ℝ))) t)
      (𝓝[Δ] 0) (𝓝 (charFun μ₀ t)) := by
    intro t
    refine (hcf t).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    simp [hν'_eq p hp]
  have htend' : TendstoInDistribution (fun p ω ↦ p * (ν' p ω : ℝ)) (𝓝[Δ] 0) id (fun _ ↦ P) μ₀ :=
    tendstoInDistribution_mul_of_tendsto_charFun hν'_meas hcf'
  have hν'_atTop : ∀ M : ℕ, Tendsto (fun p ↦ P.real {ω | ν' p ω ≤ M}) (𝓝[Δ] 0) (𝓝 0) :=
    tendsto_measureReal_le_atTop_of_tendstoInDistribution hμ₀_pos hν.1 htend'
  have hY_meas : ∀ j, AEMeasurable (fun ω ↦ Real.log (X j ω)) P := fun j ↦
    (Real.measurable_log.comp (hX.1.measurable j)).aemeasurable
  let V : ℝ → Ω → ℝ := fun p ω ↦
    (∑ j ∈ Finset.range (ν' p ω), Real.log (X j ω)) / (ν' p ω : ℝ)
  have hV_inMeas : TendstoInMeasure P V (𝓝[Δ] 0) (fun _ ↦ a) :=
    tendstoInMeasure_randomIndex_avg hY_meas hX.log_strong_law hν'_atTop
  have hV_meas : ∀ p, AEMeasurable (V p) P := by
    intro p
    have hsum : Measurable (fun ω ↦ ∑ j ∈ Finset.range (ν' p ω), Real.log (X j ω)) :=
      measurable_eval_nat (fun k ↦ Finset.measurable_sum _ fun j _ ↦
        Real.measurable_log.comp (hX.1.measurable j)) (hν'_meas p)
    exact (hsum.div ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hν'_meas p))).aemeasurable
  have hV_dist : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun p ↦ P.real {ω | ε ≤ dist (V p ω) a}) (𝓝[Δ] 0) (𝓝 0) := by
    intro ε hε
    have h_enorm := (tendstoInMeasure_iff_measureReal_eNorm.mp hV_inMeas) (ENNReal.ofReal ε)
      (ENNReal.ofReal_pos.mpr hε) ENNReal.ofReal_ne_top
    refine h_enorm.congr fun p ↦ ?_
    congr 1 with ω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)
  have h_prod : TendstoInDistribution (fun p ω ↦ (p * (ν' p ω : ℝ)) * V p ω) (𝓝[Δ] 0)
      (fun u : ℝ ↦ u * a) (fun _ ↦ P) μ₀ :=
    htend'.continuous_comp_prodMk_of_tendsto_measure_dist_ge continuous_mul hV_meas hV_dist
  have h_log_tend : TendstoInDistribution
      (fun p ω ↦ Real.log (randomProduct X (ν' p) p ω)) (𝓝[Δ] 0)
      (fun u : ℝ ↦ u * a) (fun _ ↦ P) μ₀ := by
    refine
      { forall_aemeasurable := fun p ↦
          (Real.measurable_log.comp
            (measurable_randomProduct (fun j ↦ hX.1.measurable j) (hν'_meas p) p)).aemeasurable
        aemeasurable_limit := (measurable_id.mul_const a).aemeasurable
        tendsto := ?_ }
    refine h_prod.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have h_fn_eq : (fun ω ↦ Real.log (randomProduct X (ν' p) p ω)) =
        fun ω ↦ (p * (ν' p ω : ℝ)) * V p ω := by
      ext ω
      have h1 : 1 ≤ ν' p ω := by
        rw [hν'_eq p hp]
        exact (hν.2.2 p hp).2.2.1 ω
      have hne : (ν' p ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [log_randomProduct hX.2.1]
      dsimp only [V]
      field_simp [hne]
    simp_rw [h_fn_eq]
    rfl
  have : NullSingletonClass (μ₀.map (fun u : ℝ ↦ u * a)) := by
    refine ⟨fun y ↦ ?_⟩
    rw [Measure.map_apply (measurable_mul_const a) (measurableSet_singleton y)]
    refine measure_mono_null (fun u (hu : u * a = y) ↦ ?_) (measure_singleton (y / a))
    simp only [Set.mem_singleton_iff]
    exact eq_div_of_mul_eq ha hu
  have h_lim := tendsto_measureReal_randomProduct_lt_of_log_tendsto hX.2.1
    (fun p ↦ (Real.measurable_log.comp
      (measurable_randomProduct (fun j ↦ hX.1.measurable j) (hν'_meas p) p)).aemeasurable)
    (Z := fun u : ℝ ↦ u * a) (measurable_id.mul_const a).aemeasurable h_log_tend hx
  refine h_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  simp [hν'_eq p hp]

end ComplexPGF

section GeometricFamily

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 1-shifted geometric distribution on `{1, 2, ...}` (`main.tex:124`), obtained by pushing
forward Mathlib's `ProbabilityTheory.geometricMeasure p` (which is supported on `{0, 1, ...}` with
PMF `(1 - p) ^ k * p`) under `k ↦ k + 1`. -/
@[expose]
noncomputable def shiftedGeometricMeasure (p : unitInterval) : Measure ℕ :=
  (ProbabilityTheory.geometricMeasure p).map (· + 1)

/-- Definition unfolding lemma for `shiftedGeometricMeasure`. -/
theorem shiftedGeometricMeasure_def (p : unitInterval) :
    shiftedGeometricMeasure p = (ProbabilityTheory.geometricMeasure p).map (· + 1) :=
  rfl

/-- `shiftedGeometricMeasure p` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_shiftedGeometricMeasure (p : unitInterval) :
    IsProbabilityMeasure (shiftedGeometricMeasure p) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Singleton masses of `shiftedGeometricMeasure p` for `p ≠ 0`:
`(shiftedGeometricMeasure p).real {0} = 0` and
`(shiftedGeometricMeasure p).real {k} = p * (1 - p) ^ (k - 1)` for `k ≥ 1` (`main.tex:124`). -/
theorem shiftedGeometricMeasure_real_singleton {p : unitInterval} (hp : p ≠ 0) (k : ℕ) :
    (shiftedGeometricMeasure p).real {k} =
      if k = 0 then 0 else (p : ℝ) * (1 - (p : ℝ)) ^ (k - 1) := by
  rw [shiftedGeometricMeasure_def, Measure.real,
    Measure.map_apply (by fun_prop) (measurableSet_singleton k)]
  cases k with
  | zero =>
    have hpre : ((· + 1) ⁻¹' ({0} : Set ℕ)) = ∅ := by ext n; simp
    simp [hpre]
  | succ n =>
    have hpre : ((· + 1) ⁻¹' ({n + 1} : Set ℕ)) = {n} := by ext m; simp
    rw [hpre, ← Measure.real, ProbabilityTheory.geometricMeasure_real_singleton hp n]
    simp [mul_comm]

/-- Complex probability generating function of `HasLaw N (shiftedGeometricMeasure p) P` on
`‖w‖ ≤ 1`: `∑' k, P {N = k} * w ^ k = p * w / (1 - (1 - p) * w)`. -/
theorem HasLaw.shiftedGeometric_complex_pgf_eq {P : Measure Ω}
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {N : Ω → ℕ} (h : HasLaw N (shiftedGeometricMeasure p) P) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∑' k : ℕ, (P.real {ω | N ω = k} : ℂ) * w ^ k =
      ((p : ℝ) : ℂ) * w / (1 - (1 - ((p : ℝ) : ℂ)) * w) := by
  have hp_ne : p ≠ 0 := fun h0 ↦ hp0.ne' (congrArg Subtype.val h0)
  have h1p_nonneg : 0 ≤ 1 - (p : ℝ) := by linarith
  have hpmf : ∀ k : ℕ, P.real {ω | N ω = k} = (shiftedGeometricMeasure p).real {k} := fun k ↦ by
    have hev : {ω | N ω = k} = N ⁻¹' {k} := rfl
    rw [hev, Measure.real, Measure.real, ← h.map_eq,
      Measure.map_apply_of_aemeasurable h.aemeasurable (measurableSet_singleton k)]
  have hnorm_r : ‖(1 - ((p : ℝ) : ℂ)) * w‖ < 1 := by
    rw [norm_mul]
    have hnorm1p : ‖(1 - ((p : ℝ) : ℂ))‖ = 1 - (p : ℝ) := by
      have hcast : (1 - ((p : ℝ) : ℂ)) = ((1 - (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg h1p_nonneg]
    rw [hnorm1p]
    calc
      (1 - (p : ℝ)) * ‖w‖ ≤ (1 - (p : ℝ)) * 1 := mul_le_mul_of_nonneg_left hw h1p_nonneg
      _ < 1 := by linarith
  have h_summable : Summable (fun k : ℕ ↦ (P.real {ω | N ω = k} : ℂ) * w ^ k) := by
    have h_shift : Summable (fun n : ℕ ↦ (P.real {ω | N ω = n + 1} : ℂ) * w ^ (n + 1)) := by
      have h_eq : (fun n : ℕ ↦ (P.real {ω | N ω = n + 1} : ℂ) * w ^ (n + 1)) =
          fun n : ℕ ↦ (((p : ℝ) : ℂ) * w) * ((1 - ((p : ℝ) : ℂ)) * w) ^ n := by
        ext n
        rw [hpmf (n + 1), shiftedGeometricMeasure_real_singleton hp_ne (n + 1)]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          pow_succ, mul_pow]
        push_cast
        ring
      rw [h_eq]
      exact (summable_geometric_of_norm_lt_one hnorm_r).mul_left _
    exact (summable_nat_add_iff 1).mp h_shift
  rw [h_summable.tsum_eq_zero_add]
  have h0_zero : P.real {ω | N ω = 0} = 0 := by
    rw [hpmf 0, shiftedGeometricMeasure_real_singleton hp_ne 0]
    simp
  rw [h0_zero, Complex.ofReal_zero, zero_mul, zero_add]
  have h_eq : (fun n : ℕ ↦ (P.real {ω | N ω = n + 1} : ℂ) * w ^ (n + 1)) =
      fun n : ℕ ↦ (((p : ℝ) : ℂ) * w) * ((1 - ((p : ℝ) : ℂ)) * w) ^ n := by
    ext n
    rw [hpmf (n + 1), shiftedGeometricMeasure_real_singleton hp_ne (n + 1)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      pow_succ, mul_pow]
    push_cast
    ring
  simp_rw [h_eq]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm_r, div_eq_mul_inv]

/-- Real probability generating function of `shiftedGeometricMeasure p` (`main.tex:124`):
`TauCeti.Probability.pgf N P z = p * z / (1 - (1 - p) * z)` for `|z| ≤ 1`. -/
theorem HasLaw.shiftedGeometric_pgf {P : Measure Ω}
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {N : Ω → ℕ} (h : HasLaw N (shiftedGeometricMeasure p) P)
    {z : ℝ} (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf N P z = (p : ℝ) * z / (1 - (1 - (p : ℝ)) * z) := by
  have hp_ne : p ≠ 0 := fun h0 ↦ hp0.ne' (congrArg Subtype.val h0)
  have h1p_nonneg : 0 ≤ 1 - (p : ℝ) := by linarith
  have hlt : |(1 - (p : ℝ)) * z| < 1 := by
    rw [abs_mul, abs_of_nonneg h1p_nonneg]
    calc
      (1 - (p : ℝ)) * |z| ≤ (1 - (p : ℝ)) * 1 := mul_le_mul_of_nonneg_left hz h1p_nonneg
      _ < 1 := by linarith
  rw [TauCeti.Probability.HasLaw.pgf_eq h z, shiftedGeometricMeasure_def,
    TauCeti.Probability.pgf_map (by fun_prop)]
  have h_eq : TauCeti.Probability.pgf (· + 1) (ProbabilityTheory.geometricMeasure p) z =
      z * TauCeti.Probability.pgf id (ProbabilityTheory.geometricMeasure p) z := by
    rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def, ← integral_const_mul]
    congr 1 with k
    simp [pow_succ, mul_comm]
  rw [h_eq, TauCeti.Probability.pgf_geometricMeasure hp_ne hlt]
  ring

/-- Characteristic function of `(p : ℝ) * N` for `HasLaw N (shiftedGeometricMeasure p) P`:
`φ_{p N}(t) = p * exp(i t p) / (1 - (1 - p) * exp(i t p))`. -/
theorem HasLaw.shiftedGeometric_charFun_mul {P : Measure Ω}
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {N : Ω → ℕ} (h : HasLaw N (shiftedGeometricMeasure p) P) (t : ℝ) :
    charFun (P.map (fun ω ↦ (p : ℝ) * (N ω : ℝ))) t =
      ((p : ℝ) : ℂ) * Complex.exp (Complex.I * t * (p : ℝ)) /
        (1 - (1 - ((p : ℝ) : ℂ)) * Complex.exp (Complex.I * t * (p : ℝ))) := by
  have hmap : P.map (fun ω ↦ (p : ℝ) * (N ω : ℝ)) =
      (shiftedGeometricMeasure p).map (fun k : ℕ ↦ (p : ℝ) * ((id k : ℕ) : ℝ)) := by
    change Measure.map ((fun k : ℕ ↦ (p : ℝ) * (k : ℝ)) ∘ N) P = _
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) h.aemeasurable, h.map_eq]
    rfl
  rw [hmap, charFun_mul_eq_tsum measurable_id (p : ℝ) t]
  have hw : ‖Complex.exp (Complex.I * (t : ℂ) * ((p : ℝ) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have hre : (Complex.I * (t : ℂ) * ((p : ℝ) : ℂ)).re = 0 := by simp [mul_assoc]
    simp [hre]
  exact HasLaw.shiftedGeometric_complex_pgf_eq hp0 hp1 HasLaw.id hw

private lemma tendsto_mul_exp_div_one_sub_mul_exp {Δ : Set ℝ} (hΔ : Δ ⊆ Set.Ioo 0 1) (c : ℝ) :
    Tendsto (fun p : ℝ ↦ (p : ℂ) * Complex.exp (Complex.I * c * p) /
      (1 - (1 - (p : ℂ)) * Complex.exp (Complex.I * c * p)))
      (𝓝[Δ] 0) (𝓝 ((1 - Complex.I * c)⁻¹)) := by
  let w : ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * (c : ℂ) * (p : ℂ))
  have hw_deriv : HasDerivAt w (Complex.I * (c : ℂ)) 0 := by
    have h1 : HasDerivAt (fun p : ℝ ↦ Complex.I * (c : ℂ) * (p : ℂ)) (Complex.I * (c : ℂ)) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (Complex.I * (c : ℂ))
    simpa [w] using h1.cexp
  have hw_cont : Tendsto w (𝓝[Δ] 0) (𝓝 1) := by
    have h0 : w 0 = 1 := by simp [w]
    rw [← h0]
    exact hw_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun p : ℝ ↦ (1 - w p) / (p : ℂ)) (𝓝[Δ] 0)
      (𝓝 (-(Complex.I * (c : ℂ)))) := by
    have h_sl := hw_deriv.tendsto_slope_zero
    simp only [zero_add] at h_sl
    have h_sl' : Tendsto (fun p : ℝ ↦ (p : ℝ)⁻¹ • (w p - w 0)) (𝓝[Δ] 0)
        (𝓝 (Complex.I * (c : ℂ))) :=
      h_sl.mono_left (nhdsWithin_mono 0 fun p hp ↦ (hΔ hp).1.ne')
    refine (h_sl'.neg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΔ hp).1.ne'
    simp only [w, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.real_smul,
      Complex.ofReal_inv]
    field_simp [hp_ne]
    ring
  have hdenom : Tendsto (fun p : ℝ ↦ (1 - w p) / (p : ℂ) + w p) (𝓝[Δ] 0)
      (𝓝 (1 - Complex.I * (c : ℂ))) := by
    convert hslope.add hw_cont using 2
    ring
  have hdenom_ne : 1 - Complex.I * (c : ℂ) ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    simp at hre
  have hquot : Tendsto (fun p : ℝ ↦ w p / ((1 - w p) / (p : ℂ) + w p)) (𝓝[Δ] 0)
      (𝓝 (1 / (1 - Complex.I * (c : ℂ)))) :=
    hw_cont.div hdenom hdenom_ne
  rw [one_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΔ hp).1.ne'
  dsimp only [w]
  field_simp [hp_ne]
  ring

/-- Pointwise characteristic function convergence of `p * N_p` to `expMeasure 1` along `𝓝[Δ] 0`
for shifted geometric horizons `N_p ~ shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one p)`. -/
theorem tendsto_charFun_mul_shiftedGeometric {P : Measure Ω}
    {Δ : Set ℝ} (hΔ : Δ ⊆ Set.Ioo 0 1) {N : ℝ → Ω → ℕ}
    (hN_geom : ∀ p ∈ Δ, HasLaw (N p) (shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one p)) P)
    (t : ℝ) :
    Tendsto (fun p ↦ charFun (P.map (fun ω ↦ p * (N p ω : ℝ))) t)
      (𝓝[Δ] 0) (𝓝 (charFun (expMeasure 1) t)) := by
  rw [TauCeti.Probability.charFun_expMeasure zero_lt_one t]
  have hlim := tendsto_mul_exp_div_one_sub_mul_exp hΔ t
  rw [Complex.ofReal_one, one_div]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp_eq : (Set.projIcc (0 : ℝ) 1 zero_le_one p : ℝ) = p :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨(hΔ hp).1.le, (hΔ hp).2.le⟩)
  have hcf := HasLaw.shiftedGeometric_charFun_mul
    (hp_eq.symm ▸ (hΔ hp).1) (hp_eq.symm ▸ (hΔ hp).2) (hN_geom p hp) t
  rw [hp_eq] at hcf
  exact hcf.symm

/-- Convergence in distribution of `p * N_p` to `expMeasure 1` as `p → 0` along `𝓝[Δ] 0`. -/
theorem tendstoInDistribution_mul_shiftedGeometric {P : Measure Ω} [IsProbabilityMeasure P]
    {Δ : Set ℝ} (hΔ : Δ ⊆ Set.Ioo 0 1) {N : ℝ → Ω → ℕ}
    (hN_meas : ∀ p, Measurable (N p))
    (hN_geom : ∀ p ∈ Δ, HasLaw (N p) (shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one p)) P) :
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    TendstoInDistribution (fun p ω ↦ p * (N p ω : ℝ)) (𝓝[Δ] 0) id (fun _ ↦ P)
      (expMeasure 1) := by
  intro _
  exact tendstoInDistribution_mul_of_tendsto_charFun hN_meas fun t ↦
    tendsto_charFun_mul_shiftedGeometric hΔ hN_geom t

/-- Closed-form Pareto CDF on `[1, ∞)` matching Theorem 2.1 (`\label{th1}`, `main.tex:133`). -/
theorem cdf_paretoMeasure_one_of_one_le {α x : ℝ} (hα : 0 < α) (hx : 1 ≤ x) :
    cdf (paretoMeasure 1 α) x = 1 - x ^ (-α) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα x, ite_eq_right (not_lt.mpr hx),
    one_div, Real.inv_rpow hx0.le, Real.rpow_neg hx0.le]

/-- **Theorem 2.1, positive-drift case (`\label{th1}`, `main.tex:133`)**: when `a = 𝔼[log X_0] > 0`
and `ν_p` has shifted geometric distribution `shiftedGeometricMeasure`, for every `x ≥ 1`,
`lim_{p → 0} P {Z_p < x} = 1 - x^{-(1 / a)} = cdf (paretoMeasure 1 (1 / a)) x`. -/
theorem theorem_2_1_pos {P : Measure Ω} {X : ℕ → Ω → ℝ} {ν_X : Measure ℝ}
    (hX : IsPositiveIIDSeq X ν_X P) {Δ : Set ℝ} {ν : ℝ → Ω → ℕ}
    (hν : IsRandomHorizonFamily X Δ ν P)
    (hgeom : ∀ p ∈ Δ, HasLaw (ν p) (shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one p)) P)
    (ha : 0 < ∫ ω, Real.log (X 0 ω) ∂P) {x : ℝ} (hx : 1 ≤ x) :
    Tendsto (fun p ↦ P.real {ω | randomProduct X (ν p) p ω < x}) (𝓝[Δ] 0)
      (𝓝 (1 - x ^ (-(1 / ∫ ω, Real.log (X 0 ω) ∂P)))) := by
  have : IsProbabilityMeasure P := hX.1.isProbabilityMeasure_left
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hexp_pos : (expMeasure 1) (Set.Iic 0) = 0 := by
    have hreal : (expMeasure 1).real (Set.Iic 0) = 0 := by
      rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one 0, ite_eq_left le_rfl]
      simp
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top _ _)
  let a : ℝ := ∫ ω, Real.log (X 0 ω) ∂P
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlim := tendsto_measureReal_randomProduct_lt_of_scale_tendsto hX hν hexp_pos
    (fun t ↦ tendsto_charFun_mul_shiftedGeometric hν.1 hgeom t)
    ha.ne' hx0
  have h_set : {u : ℝ | u * a < Real.log x} = Set.Iio (Real.log x / a) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    exact (lt_div_iff₀ ha).symm
  have h_cdf : (expMeasure 1).real {u : ℝ | u * a < Real.log x} = 1 - x ^ (-(1 / a)) := by
    have h_union : Set.Iic (Real.log x / a) = Set.Iio (Real.log x / a) ∪ {Real.log x / a} :=
      Set.Iio_union_right.symm
    have h_disj : Disjoint (Set.Iio (Real.log x / a)) {Real.log x / a} :=
      Set.disjoint_singleton_right.mpr (lt_irrefl _)
    have h_meas_eq : (expMeasure 1) (Set.Iio (Real.log x / a)) =
        (expMeasure 1) (Set.Iic (Real.log x / a)) := by
      rw [h_union, measure_union h_disj (measurableSet_singleton _), measure_singleton, add_zero]
    rw [h_set, Measure.real, h_meas_eq, ← Measure.real, ← cdf_eq_real,
      cdf_expMeasure_eq zero_lt_one (Real.log x / a),
      ite_eq_left (div_nonneg (Real.log_nonneg hx) ha.le)]
    have hexp : -(1 * (Real.log x / a)) = Real.log x * (-(1 / a)) := by ring
    rw [hexp, ← Real.rpow_def_of_pos hx0]
  rwa [h_cdf] at hlim

/-- **Theorem 2.1, negative-drift case (`\label{th1}`, `main.tex:136`)**: when `a = 𝔼[log X_0] < 0`
and `ν_p` has shifted geometric distribution `shiftedGeometricMeasure`, for every `0 < x ≤ 1`,
`lim_{p → 0} P {Z_p < x} = x^{-(1 / a)}`. -/
theorem theorem_2_1_neg {P : Measure Ω} {X : ℕ → Ω → ℝ} {ν_X : Measure ℝ}
    (hX : IsPositiveIIDSeq X ν_X P) {Δ : Set ℝ} {ν : ℝ → Ω → ℕ}
    (hν : IsRandomHorizonFamily X Δ ν P)
    (hgeom : ∀ p ∈ Δ, HasLaw (ν p) (shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one p)) P)
    (ha : ∫ ω, Real.log (X 0 ω) ∂P < 0) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Tendsto (fun p ↦ P.real {ω | randomProduct X (ν p) p ω < x}) (𝓝[Δ] 0)
      (𝓝 (x ^ (-(1 / ∫ ω, Real.log (X 0 ω) ∂P)))) := by
  have : IsProbabilityMeasure P := hX.1.isProbabilityMeasure_left
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hexp_pos : (expMeasure 1) (Set.Iic 0) = 0 := by
    have hreal : (expMeasure 1).real (Set.Iic 0) = 0 := by
      rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one 0, ite_eq_left le_rfl]
      simp
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top _ _)
  let a : ℝ := ∫ ω, Real.log (X 0 ω) ∂P
  have hlim := tendsto_measureReal_randomProduct_lt_of_scale_tendsto hX hν hexp_pos
    (fun t ↦ tendsto_charFun_mul_shiftedGeometric hν.1 hgeom t)
    ha.ne hx0
  have h_set : {u : ℝ | u * a < Real.log x} = Set.Ioi (Real.log x / a) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    exact (div_lt_iff_of_neg ha).symm
  have h_tail : (expMeasure 1).real {u : ℝ | u * a < Real.log x} = x ^ (-(1 / a)) := by
    have hdiv_nonneg : 0 ≤ Real.log x / a :=
      div_nonneg_iff.mpr (Or.inr ⟨Real.log_nonpos hx0.le hx1, ha.le⟩)
    rw [h_set, TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one (Real.log x / a),
      ite_eq_left hdiv_nonneg]
    have hexp : -(1 * (Real.log x / a)) = Real.log x * (-(1 / a)) := by ring
    rw [hexp, ← Real.rpow_def_of_pos hx0]
  rwa [h_tail] at hlim

/-- **Theorem 2.1 (`\label{th1}`, `main.tex:129-137`)**: Pareto and reflected power limits for
shifted geometric stopping when `a = 𝔼[log X_0] ≠ 0`. -/
theorem theorem_2_1 {P : Measure Ω} {X : ℕ → Ω → ℝ} {ν_X : Measure ℝ}
    (hX : IsPositiveIIDSeq X ν_X P) {Δ : Set ℝ} {ν : ℝ → Ω → ℕ}
    (hν : IsRandomHorizonFamily X Δ ν P)
    (hgeom : ∀ p ∈ Δ, HasLaw (ν p) (shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one p)) P) :
    (0 < ∫ ω, Real.log (X 0 ω) ∂P →
      ∀ x : ℝ, 1 ≤ x →
        Tendsto (fun p ↦ P.real {ω | randomProduct X (ν p) p ω < x}) (𝓝[Δ] 0)
          (𝓝 (1 - x ^ (-(1 / ∫ ω, Real.log (X 0 ω) ∂P))))) ∧
    (∫ ω, Real.log (X 0 ω) ∂P < 0 →
      ∀ x : ℝ, 0 < x → x ≤ 1 →
        Tendsto (fun p ↦ P.real {ω | randomProduct X (ν p) p ω < x}) (𝓝[Δ] 0)
          (𝓝 (x ^ (-(1 / ∫ ω, Real.log (X 0 ω) ∂P))))) :=
  ⟨fun ha _ hx ↦ theorem_2_1_pos hX hν hgeom ha hx,
   fun ha _ hx0 hx1 ↦ theorem_2_1_neg hX hν hgeom ha hx0 hx1⟩

/-- Sign-typo counterexample for `main.tex:136`: when `a < 0` and `0 < x < 1`, the literal
expression `x ^ (1 / a)` satisfies `1 < x ^ (1 / a)`, so it cannot be the limit of probabilities
`P.real {ω | randomProduct X (ν p) p ω < x}` along `𝓝[Δ] 0` whenever `ClusterPt 0 (𝓟 Δ)`. -/
theorem theorem_2_1_neg_literal_counterexample {P : Measure Ω} [IsProbabilityMeasure P]
    {Δ : Set ℝ} (hΔ : ClusterPt 0 (𝓟 Δ)) (X : ℕ → Ω → ℝ) (ν : ℝ → Ω → ℕ)
    {a x : ℝ} (ha : a < 0) (hx0 : 0 < x) (hx1 : x < 1) :
    1 < x ^ (1 / a) ∧
      ¬ Tendsto (fun p ↦ P.real {ω | randomProduct X (ν p) p ω < x}) (𝓝[Δ] 0)
          (𝓝 (x ^ (1 / a))) := by
  have h_gt_one : 1 < x ^ (1 / a) := by
    rw [Real.rpow_def_of_pos hx0, Real.one_lt_exp_iff]
    exact mul_pos_of_neg_of_neg (Real.log_neg hx0 hx1) (one_div_neg.mpr ha)
  refine ⟨h_gt_one, fun htend ↦ ?_⟩
  have : NeBot (𝓝[Δ] 0) := hΔ
  have hle : x ^ (1 / a) ≤ 1 :=
    le_of_tendsto' htend fun _ ↦ measureReal_le_one
  linarith

end GeometricFamily

section FractionalGeometricFamily

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Fractional-geometric probability generating function (`main.tex:142-143`):
`G_N(z) = p^{1/m} z / (1 - (1 - p) z^m)^{1/m}` for `0 < p < 1`, `1 ≤ m`, and `|z| ≤ 1`. -/
def HasFractionalGeomPGF (p : ℝ) (m : ℕ) (N : Ω → ℕ) (P : Measure Ω) : Prop :=
  0 < p ∧ p < 1 ∧ 1 ≤ m ∧ ∀ z : ℝ, |z| ≤ 1 →
    TauCeti.Probability.pgf N P z =
      p ^ (1 / (m : ℝ)) * z / (1 - (1 - p) * z ^ m) ^ (1 / (m : ℝ))

/-- Unfolding characterization of `HasFractionalGeomPGF`. -/
@[simp]
theorem hasFractionalGeomPGF_iff {p : ℝ} {m : ℕ} {N : Ω → ℕ} {P : Measure Ω} :
    HasFractionalGeomPGF p m N P ↔
      0 < p ∧ p < 1 ∧ 1 ≤ m ∧ ∀ z : ℝ, |z| ≤ 1 →
        TauCeti.Probability.pgf N P z =
          p ^ (1 / (m : ℝ)) * z / (1 - (1 - p) * z ^ m) ^ (1 / (m : ℝ)) :=
  Iff.rfl

/-- Every random variable with law `shiftedGeometricMeasure p` satisfies
`HasFractionalGeomPGF (p : ℝ) 1 N P`. -/
theorem HasLaw.shiftedGeometric_hasFractionalGeomPGF_one {P : Measure Ω}
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {N : Ω → ℕ} (h : HasLaw N (shiftedGeometricMeasure p) P) :
    HasFractionalGeomPGF (p : ℝ) 1 N P := by
  refine ⟨hp0, hp1, le_rfl, fun z hz ↦ ?_⟩
  simp only [Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, Real.rpow_one, pow_one]
  exact HasLaw.shiftedGeometric_pgf hp0 hp1 h hz

private lemma re_one_sub_mul_pow_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 < (1 - (1 - (p : ℂ)) * z ^ m).re := by
  have h1p : 0 ≤ 1 - p := by linarith
  have hnorm : ‖(1 - (p : ℂ)) * z ^ m‖ ≤ 1 - p := by
    rw [norm_mul, norm_pow]
    have hnorm1p : ‖(1 - (p : ℂ))‖ = 1 - p := by
      have hcast : (1 - (p : ℂ)) = ((1 - p : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg h1p]
    rw [hnorm1p]
    calc
      (1 - p) * ‖z‖ ^ m ≤ (1 - p) * 1 ^ m := by
        gcongr
      _ = 1 - p := by simp
  have hre_le : ((1 - (p : ℂ)) * z ^ m).re ≤ 1 - p :=
    (Complex.re_le_norm _).trans hnorm
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- Analytic continuation of the fractional-geometric PGF from `[-1, 1]` to the closed complex
unit disk `‖z‖ ≤ 1`. -/
theorem HasFractionalGeomPGF.complex_pgf_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ} {m : ℕ} {N : Ω → ℕ} (h : HasFractionalGeomPGF p m N P) (hN : Measurable N)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∑' k : ℕ, (P.real {ω | N ω = k} : ℂ) * z ^ k =
      Complex.cpow (p : ℂ) (1 / (m : ℂ)) * z /
        Complex.cpow (1 - (1 - (p : ℂ)) * z ^ m) (1 / (m : ℂ)) := by
  obtain ⟨hp0, hp1, hm1, hpgf⟩ := h
  let a : ℕ → ℝ := fun k ↦ P.real {ω | N ω = k}
  have ha_nonneg : ∀ k, 0 ≤ a k := fun _ ↦ measureReal_nonneg
  have ha_summable : Summable a := summable_measureReal_eq_nat hN
  let f : ℂ → ℂ := fun w ↦ ∑' k : ℕ, (a k : ℂ) * w ^ k
  let c : ℂ := 1 / (m : ℂ)
  let D : ℂ → ℂ := fun w ↦ 1 - (1 - (p : ℂ)) * w ^ m
  let g : ℂ → ℂ := fun w ↦ Complex.cpow (p : ℂ) c * w / Complex.cpow (D w) c
  have hD_slit : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, D w ∈ Complex.slitPlane := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (re_one_sub_mul_pow_pos hp0 hp1 m hw))
  have hD_cpow_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Complex.cpow (D w) c ≠ 0 := by
    intro w hw
    have hslit := hD_slit w hw
    have hD_ne : D w ≠ 0 := Complex.slitPlane_ne_zero hslit
    change (D w) ^ c ≠ 0
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h0 ↦ hD_ne h0.1
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    refine Complex.differentiableOn_tsum_of_summable_norm ha_summable
      (fun k ↦ ((differentiable_id.pow k).const_mul _).differentiableOn)
      Metric.isOpen_ball fun k w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_nonneg k), norm_pow]
    exact mul_le_of_le_one_right (ha_nonneg k) (pow_le_one₀ (norm_nonneg w) hw.le)
  have hf_cont : ContinuousOn f (Metric.closedBall 0 1) := by
    refine (tendstoUniformlyOn_tsum (u := a) ha_summable fun k w hw ↦ ?_).continuousOn
      ((Eventually.of_forall fun s : Finset ℕ ↦
        (by fun_prop : Continuous fun w : ℂ ↦ ∑ k ∈ s, (a k : ℂ) * w ^ k).continuousOn).frequently)
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_nonneg k), norm_pow]
    exact mul_le_of_le_one_right (ha_nonneg k) (pow_le_one₀ (norm_nonneg w) hw)
  have hD_diff : Differentiable ℂ D := by
    unfold D
    fun_prop
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    refine (differentiable_const _ |>.mul differentiable_id).differentiableOn.div ?_ ?_
    · intro w hw
      exact (hD_diff w).differentiableWithinAt.cpow_const
        (hD_slit w (Metric.ball_subset_closedBall hw))
    · intro w hw
      exact hD_cpow_ne w (Metric.ball_subset_closedBall hw)
  have hg_cont : ContinuousOn g (Metric.closedBall 0 1) := by
    refine (continuous_const.mul continuous_id).continuousOn.div ?_ hD_cpow_ne
    exact hD_diff.continuous.continuousOn.cpow_const fun w hw ↦
      Complex.mem_slitPlane_iff.mp (hD_slit w hw)
  have h_real_eq : ∀ x : ℝ, 0 < x → x < 1 → f (x : ℂ) = g (x : ℂ) := by
    intro x hx0 hx1
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hx1.le⟩
    have hw_norm : ‖(x : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hx_abs
    have hf_val : f (x : ℂ) = ((TauCeti.Probability.pgf N P x : ℝ) : ℂ) := by
      dsimp only [f, a]
      rw [← complex_pgf_eq_tsum hN hw_norm, TauCeti.Probability.pgf_def]
      have h_eq : (fun ω ↦ (x : ℂ) ^ N ω) = fun ω ↦ ((x ^ N ω : ℝ) : ℂ) := by
        ext ω; simp
      rw [h_eq]
      exact integral_ofReal (𝕜 := ℂ) (f := fun ω ↦ x ^ N ω)
    have hD_val : 0 ≤ 1 - (1 - p) * x ^ m := by
      have h1p : 0 ≤ 1 - p := by linarith
      have hxm : x ^ m ≤ 1 := pow_le_one₀ hx0.le hx1.le
      nlinarith
    have hg_val : g (x : ℂ) =
        ((p ^ (1 / (m : ℝ)) * x / (1 - (1 - p) * x ^ m) ^ (1 / (m : ℝ)) : ℝ) : ℂ) := by
      dsimp only [g, D, c]
      have hp_cpow : Complex.cpow (p : ℂ) (1 / (m : ℂ)) = ((p ^ (1 / (m : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hp0.le]
        push_cast
        rfl
      have hD_cpow : Complex.cpow (1 - (1 - (p : ℂ)) * (x : ℂ) ^ m) (1 / (m : ℂ)) =
          (((1 - (1 - p) * x ^ m) ^ (1 / (m : ℝ)) : ℝ) : ℂ) := by
        have hcast : 1 - (1 - (p : ℂ)) * (x : ℂ) ^ m = ((1 - (1 - p) * x ^ m : ℝ) : ℂ) := by
          push_cast
          rfl
        rw [hcast, Complex.ofReal_cpow hD_val]
        push_cast
        rfl
      rw [hp_cpow, hD_cpow]
      push_cast
      rfl
    rw [hf_val, hg_val, hpgf x hx_abs]
  have h_ball_eq : Set.EqOn f g (Metric.ball 0 1) := by
    refine (hf_diff.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_mem_closure
      (hg_diff.analyticOnNhd Metric.isOpen_ball) (convex_ball (0 : ℂ) 1).isPreconnected
      (z₀ := ((1 / 2 : ℝ) : ℂ)) (by simp; norm_num) ?_
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ ((1 / 2 + 1 / ((n : ℝ) + 4) : ℝ) : ℂ), fun n ↦ ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · dsimp only [Set.mem_ofPred_eq]
        refine h_real_eq _ (by positivity) ?_
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h4 : (1 : ℝ) / ((n : ℝ) + 4) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      · simp only [Set.mem_singleton_iff, Complex.ofReal_inj]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
        linarith
    · have h_shift : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) atTop (𝓝 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 3)
        refine hcomp.congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        push_cast
        ring
      have h_tend_real := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h_shift
      rw [add_zero] at h_tend_real
      exact (Complex.continuous_ofReal.tendsto (1 / 2)).comp h_tend_real
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  let seq : ℕ → ℂ := fun n ↦ (((n : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * z
  have hseq_ball : ∀ n : ℕ, seq n ∈ Metric.ball (0 : ℂ) 1 := by
    intro n
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [seq]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hn1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc
      (n : ℝ) / ((n : ℝ) + 1) * ‖z‖ ≤ (n : ℝ) / ((n : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ < 1 := by linarith
  have hseq_tend : Tendsto seq atTop (𝓝 z) := by
    have h_ratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by
        intro n
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
        ring
      simp_rw [h1]
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [sub_zero] at hsub
    simpa [seq] using ((Complex.continuous_ofReal.tendsto 1).comp h_ratio).mul tendsto_const_nhds
  exact tendsto_nhds_unique
    ((hf_cont.continuousWithinAt hz_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
        (Eventually.of_forall fun n ↦ Metric.ball_subset_closedBall (hseq_ball n))))
    (((hg_cont.continuousWithinAt hz_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
        (Eventually.of_forall fun n ↦ Metric.ball_subset_closedBall (hseq_ball n)))).congr
      fun n ↦ (h_ball_eq (hseq_ball n)).symm)

/-- Characteristic function of `p * N` for a fractional-geometric random variable:
`φ_{p N}(t) = p^{1/m} * exp(i t p) / (1 - (1 - p) * exp(i m t p))^{1/m}`. -/
theorem HasFractionalGeomPGF.charFun_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ} {m : ℕ} {N : Ω → ℕ} (h : HasFractionalGeomPGF p m N P) (hN : Measurable N)
    (t : ℝ) :
    charFun (P.map (fun ω ↦ p * (N ω : ℝ))) t =
      Complex.cpow (p : ℂ) (1 / (m : ℂ)) * Complex.exp (Complex.I * t * p) /
        Complex.cpow (1 - (1 - (p : ℂ)) * Complex.exp (Complex.I * (m : ℂ) * t * p))
          (1 / (m : ℂ)) := by
  rw [charFun_mul_eq_tsum hN p t]
  have hw : ‖Complex.exp (Complex.I * (t : ℂ) * (p : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have hre : (Complex.I * (t : ℂ) * (p : ℂ)).re = 0 := by simp [mul_assoc]
    simp [hre]
  rw [h.complex_pgf_eq hN hw]
  have hpow : (Complex.exp (Complex.I * (t : ℂ) * (p : ℂ))) ^ m =
      Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) * (p : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hpow]

/-- Pointwise characteristic function convergence of `p * N_p` to `gammaMeasure (1 / m) (1 / m)`
along `𝓝[Δ] 0`. -/
theorem HasFractionalGeomPGF.tendsto_charFun_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {Δ : Set ℝ} (hΔ : Δ ⊆ Set.Ioo 0 1) {m : ℕ} (hm : 1 ≤ m) {N : ℝ → Ω → ℕ}
    (hN_meas : ∀ p ∈ Δ, Measurable (N p))
    (hN_fg : ∀ p ∈ Δ, HasFractionalGeomPGF p m (N p) P) (t : ℝ) :
    Tendsto (fun p ↦ charFun (P.map (fun ω ↦ p * (N p ω : ℝ))) t)
      (𝓝[Δ] 0) (𝓝 (charFun (gammaMeasure (1 / (m : ℝ)) (1 / (m : ℝ))) t)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h_alpha_pos : 0 < 1 / (m : ℝ) := one_div_pos.mpr hm_pos
  rw [TauCeti.Probability.charFun_gammaMeasure h_alpha_pos h_alpha_pos t]
  let w : ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * (t : ℂ) * (p : ℂ))
  let E : ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * (((m : ℝ) * t : ℝ) : ℂ) * (p : ℂ))
  let D : ℝ → ℂ := fun p ↦ 1 - (1 - (p : ℂ)) * E p
  let c : ℂ := 1 / (m : ℂ)
  have hw_tend : Tendsto w (𝓝[Δ] 0) (𝓝 1) := by
    have hcont : Continuous w := by unfold w; fun_prop
    have h0 : w 0 = 1 := by simp [w]
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hE_tend : Tendsto E (𝓝[Δ] 0) (𝓝 1) := by
    have hcont : Continuous E := by unfold E; fun_prop
    have h0 : E 0 = 1 := by simp [E]
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hQ_tend : Tendsto (fun p : ℝ ↦ (p : ℂ) / D p) (𝓝[Δ] 0)
      (𝓝 ((1 - Complex.I * (((m : ℝ) * t : ℝ) : ℂ))⁻¹)) := by
    have hbase := tendsto_mul_exp_div_one_sub_mul_exp hΔ ((m : ℝ) * t)
    have h_div := hbase.div hE_tend one_ne_zero
    rw [div_one] at h_div
    refine h_div.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p _
    have hexp_ne : E p ≠ 0 := Complex.exp_ne_zero _
    change (p : ℂ) * E p / (1 - (1 - (p : ℂ)) * E p) / E p = (p : ℂ) / (1 - (1 - (p : ℂ)) * E p)
    rw [div_div, mul_div_mul_right _ _ hexp_ne]
  have h_lim_slit : (1 - Complex.I * (((m : ℝ) * t : ℝ) : ℂ))⁻¹ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    rw [Complex.inv_re]
    have hre : (1 - Complex.I * (((m : ℝ) * t : ℝ) : ℂ)).re = 1 := by simp
    have hnorm_pos : 0 < Complex.normSq (1 - Complex.I * (((m : ℝ) * t : ℝ) : ℂ)) := by
      rw [Complex.normSq_pos]
      intro h0
      have := congrArg Complex.re h0
      simp at this
    rw [hre]
    exact div_pos zero_lt_one hnorm_pos
  have h_cpow_tend : Tendsto (fun p : ℝ ↦ Complex.cpow ((p : ℂ) / D p) c) (𝓝[Δ] 0)
      (𝓝 (Complex.cpow ((1 - Complex.I * (((m : ℝ) * t : ℝ) : ℂ))⁻¹) c)) :=
    (continuousAt_cpow_const h_lim_slit).tendsto.comp hQ_tend
  have h_prod_tend : Tendsto (fun p : ℝ ↦ Complex.cpow ((p : ℂ) / D p) c * w p) (𝓝[Δ] 0)
      (𝓝 (Complex.cpow ((1 - Complex.I * (((m : ℝ) * t : ℝ) : ℂ))⁻¹) c * 1)) :=
    h_cpow_tend.mul hw_tend
  have h_rhs_eq : Complex.cpow ((1 - Complex.I * (((m : ℝ) * t : ℝ) : ℂ))⁻¹) c * 1 =
      (1 - Complex.I * (t : ℂ) / ((1 / (m : ℝ) : ℝ) : ℂ)) ^ (-((1 / (m : ℝ) : ℝ) : ℂ)) := by
    rw [mul_one]
    have hbase_eq : (1 - Complex.I * (t : ℂ) / ((1 / (m : ℝ) : ℝ) : ℂ)) =
        1 - Complex.I * (((m : ℝ) * t : ℝ) : ℂ) := by
      push_cast
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm_ne]
    rw [hbase_eq]
    have hz_re : 0 < (1 - Complex.I * (((m : ℝ) * t : ℝ) : ℂ)).re := by simp
    have hz_ne : 1 - Complex.I * (((m : ℝ) * t : ℝ) : ℂ) ≠ 0 := by
      intro h0
      rw [h0] at hz_re
      simp at hz_re
    have harg_ne : (1 - Complex.I * (((m : ℝ) * t : ℝ) : ℂ)).arg ≠ Real.pi := by
      intro harg
      have hre := (Complex.arg_eq_pi_iff.mp harg).1
      linarith
    change ((1 - Complex.I * (((m : ℝ) * t : ℝ) : ℂ))⁻¹) ^ c = _
    rw [Complex.cpow_def_of_ne_zero (inv_ne_zero hz_ne),
      Complex.cpow_def_of_ne_zero hz_ne,
      Complex.log_inv (1 - Complex.I * (((m : ℝ) * t : ℝ) : ℂ)) harg_ne]
    congr 1
    dsimp only [c]
    push_cast
    ring
  rw [← h_rhs_eq]
  refine h_prod_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [(hN_fg p hp).charFun_mul (hN_meas p hp) t]
  have hp_pos : 0 < p := (hΔ hp).1
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
  have hE_eq : E p = Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) * (p : ℂ)) := by
    dsimp only [E]
    congr 1
    push_cast
    ring
  have hD_re : 0 < (D p).re := by
    dsimp only [D]
    rw [hE_eq]
    have hw_m : ‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) * (p : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre : (Complex.I * (m : ℂ) * (t : ℂ) * (p : ℂ)).re = 0 := by simp [mul_assoc]
      simp [hre]
    simpa using re_one_sub_mul_pow_pos (hΔ hp).1 (hΔ hp).2 1 (by simpa using hw_m)
  have hD_ne : D p ≠ 0 := by
    intro h0
    rw [h0] at hD_re
    simp at hD_re
  have hD_arg_ne : (D p).arg ≠ Real.pi := by
    intro harg
    have hre := (Complex.arg_eq_pi_iff.mp harg).1
    linarith
  have hD_inv_cpow : Complex.cpow ((D p)⁻¹) c = (Complex.cpow (D p) c)⁻¹ := by
    change ((D p)⁻¹) ^ c = ((D p) ^ c)⁻¹
    rw [Complex.cpow_def_of_ne_zero (inv_ne_zero hD_ne),
      Complex.cpow_def_of_ne_zero hD_ne, Complex.log_inv (D p) hD_arg_ne, neg_mul, Complex.exp_neg]
  have hmul_cpow : Complex.cpow ((p : ℂ) * (D p)⁻¹) c =
      Complex.cpow (p : ℂ) c * Complex.cpow ((D p)⁻¹) c := by
    change ((p : ℂ) * (D p)⁻¹) ^ c = (p : ℂ) ^ c * ((D p)⁻¹) ^ c
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hp_ne (inv_ne_zero hD_ne)),
      Complex.cpow_def_of_ne_zero hp_ne, Complex.cpow_def_of_ne_zero (inv_ne_zero hD_ne),
      Complex.log_ofReal_mul hp_pos (inv_ne_zero hD_ne), Complex.ofReal_log hp_pos.le,
      add_mul, Complex.exp_add]
  dsimp only [w]
  rw [div_eq_mul_inv, hmul_cpow, hD_inv_cpow]
  dsimp only [c, D]
  rw [hE_eq]
  ring

/-- Convergence in distribution of `p * N_p` to `gammaMeasure (1 / m) (1 / m)` as `p → 0`
along `𝓝[Δ] 0`. -/
theorem HasFractionalGeomPGF.tendstoInDistribution_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {Δ : Set ℝ} (hΔ : Δ ⊆ Set.Ioo 0 1) {m : ℕ} (hm : 1 ≤ m) {N : ℝ → Ω → ℕ}
    (hN_meas : ∀ p, Measurable (N p))
    (hN_fg : ∀ p ∈ Δ, HasFractionalGeomPGF p m (N p) P) :
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h_alpha_pos : 0 < 1 / (m : ℝ) := one_div_pos.mpr hm_pos
    have : IsProbabilityMeasure (gammaMeasure (1 / (m : ℝ)) (1 / (m : ℝ))) :=
      isProbabilityMeasure_gammaMeasure h_alpha_pos h_alpha_pos
    TendstoInDistribution (fun p ω ↦ p * (N p ω : ℝ)) (𝓝[Δ] 0) id (fun _ ↦ P)
      (gammaMeasure (1 / (m : ℝ)) (1 / (m : ℝ))) := by
  intro hm_pos h_alpha_pos _
  exact tendstoInDistribution_mul_of_tendsto_charFun hN_meas fun t ↦
    HasFractionalGeomPGF.tendsto_charFun_mul hΔ hm (fun p _ ↦ hN_meas p) hN_fg t

/-- **Theorem 2.2 (`\label{th2}`, `main.tex:150-157`, repaired)**: when `1 ≤ m`,
`a = 𝔼[log X_0] > 0`, `b = m * a`, and `ν_p` has fractional-geometric PGF
`p^{1/m} z / (1 - (1 - p) z^m)^{1/m}`, for every `x ≥ 1`,
`lim_{p → 0} P {Z_p < x} = ∫_{1}^{x} 1 / (b^{1/m} Γ(1/m) u^{1 + 1/b} (log u)^{1 - 1/m}) du`. -/
theorem theorem_2_2 {P : Measure Ω} {X : ℕ → Ω → ℝ} {ν_X : Measure ℝ}
    (hX : IsPositiveIIDSeq X ν_X P) {Δ : Set ℝ} {ν : ℝ → Ω → ℕ}
    (hν : IsRandomHorizonFamily X Δ ν P) {m : ℕ} (hm : 1 ≤ m)
    (hfg : ∀ p ∈ Δ, HasFractionalGeomPGF p m (ν p) P)
    (ha : 0 < ∫ ω, Real.log (X 0 ω) ∂P) {x : ℝ} (hx : 1 ≤ x) :
    let a : ℝ := ∫ ω, Real.log (X 0 ω) ∂P
    let b : ℝ := (m : ℝ) * a
    Tendsto (fun p ↦ P.real {ω | randomProduct X (ν p) p ω < x}) (𝓝[Δ] 0)
      (𝓝 (∫ u in Set.Ioc 1 x,
        1 / (b ^ (1 / (m : ℝ)) * Real.Gamma (1 / (m : ℝ)) *
          u ^ (1 + 1 / b) * (Real.log u) ^ (1 - 1 / (m : ℝ))))) := by
  intro a b
  have : IsProbabilityMeasure P := hX.1.isProbabilityMeasure_left
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h_alpha_pos : 0 < 1 / (m : ℝ) := one_div_pos.mpr hm_pos
  have hb_pos : 0 < b := mul_pos hm_pos ha
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  let γ : Measure ℝ := gammaMeasure (1 / (m : ℝ)) (1 / (m : ℝ))
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure h_alpha_pos h_alpha_pos
  have hγ_pos : γ (Set.Iic 0) = 0 := by
    rw [← Set.compl_Ioi]
    exact ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure (1 / (m : ℝ)) (1 / (m : ℝ)))
  have hlim := tendsto_measureReal_randomProduct_lt_of_scale_tendsto hX hν hγ_pos
    (fun t ↦ HasFractionalGeomPGF.tendsto_charFun_mul hν.1 hm (fun p hp ↦ (hν.2.2 p hp).1) hfg t)
    ha.ne' hx0
  let L : ℝ := Real.log x / a
  have hL_nonneg : 0 ≤ L := div_nonneg (Real.log_nonneg hx) ha.le
  have h_set : {u : ℝ | u * a < Real.log x} = Set.Iio L := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Iio, L]
    exact (lt_div_iff₀ ha).symm
  have hγ_Iio : γ.real (Set.Iio L) = ∫ y in Set.Ioc 0 L,
      gammaPDFReal (1 / (m : ℝ)) (1 / (m : ℝ)) y := by
    have h_union : Set.Iic L = Set.Iio L ∪ {L} := Set.Iio_union_right.symm
    have h_disj : Disjoint (Set.Iio L) {L} := Set.disjoint_singleton_right.mpr (lt_irrefl L)
    have h_eq1 : γ (Set.Iio L) = γ (Set.Iic L) := by
      rw [h_union, measure_union h_disj (measurableSet_singleton L), measure_singleton, add_zero]
    have h_eq2 : γ (Set.Iic L) = γ (Set.Ioc 0 L) := by
      have h_split : Set.Iic L = Set.Iic 0 ∪ Set.Ioc 0 L :=
        (Set.Iic_union_Ioc_eq_Iic hL_nonneg).symm
      have h_disj2 : Disjoint (Set.Iic 0) (Set.Ioc 0 L) := Set.Iic_disjoint_Ioc le_rfl
      rw [h_split, measure_union h_disj2 measurableSet_Ioc, hγ_pos, zero_add]
    rw [Measure.real, h_eq1, ← Measure.real, ← cdf_eq_real,
      cdf_gammaMeasure_eq_integral h_alpha_pos h_alpha_pos L]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Iic.nullMeasurableSet
      Set.Ioc_subset_Iic_self ?_
    filter_upwards [volume.ae_ne 0] with y hy0 (hy : y ∈ Set.Iic L \ Set.Ioc 0 L)
    have hy_neg : y < 0 := by
      by_contra! hy_nonneg
      exact hy.2 ⟨lt_of_le_of_ne hy_nonneg (Ne.symm hy0), hy.1⟩
    rw [gammaPDFReal, ite_eq_right (not_le.mpr hy_neg)]
  have h_subst : (∫ y in Set.Ioc 0 L, gammaPDFReal (1 / (m : ℝ)) (1 / (m : ℝ)) y) =
      ∫ u in Set.Ioc 1 x,
        1 / (b ^ (1 / (m : ℝ)) * Real.Gamma (1 / (m : ℝ)) *
          u ^ (1 + 1 / b) * (Real.log u) ^ (1 - 1 / (m : ℝ))) := by
    rw [← intervalIntegral.integral_of_le hL_nonneg, ← intervalIntegral.integral_of_le hx]
    have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := 1) (b := x)
      (f := fun u : ℝ ↦ Real.log u / a)
      (f' := fun u : ℝ ↦ 1 / (a * u))
      (g := gammaPDFReal (1 / (m : ℝ)) (1 / (m : ℝ)))
      (by
        rw [Set.uIcc_of_le hx]
        refine (Real.continuousOn_log.mono fun u hu ↦ ?_).div_const a
        exact Set.mem_compl_singleton_iff.mpr (zero_lt_one.trans_le hu.1).ne')
      (by
        rw [min_eq_left hx, max_eq_right hx]
        intro u hu
        have hu0 : u ≠ 0 := (zero_lt_one.trans hu.1).ne'
        convert (Real.hasDerivAt_log hu0).div_const a using 1
        field_simp [ha.ne', hu0])
      (by
        rw [min_eq_left hx, max_eq_right hx]
        intro u hu
        have hu_pos : 0 < u := zero_lt_one.trans hu.1
        positivity)
    have hf1 : Real.log 1 / a = 0 := by simp
    have hfx : Real.log x / a = L := rfl
    rw [hf1, hfx] at hcov
    rw [← hcov]
    simp_rw [intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hu1 : 1 < u := hu.1
    have hu_pos : 0 < u := zero_lt_one.trans hu1
    have hlogu_pos : 0 < Real.log u := Real.log_pos hu1
    have hy_nonneg : 0 ≤ Real.log u / a := div_nonneg hlogu_pos.le ha.le
    dsimp only [Function.comp_apply]
    rw [gammaPDFReal, ite_eq_left hy_nonneg]
    let α : ℝ := 1 / (m : ℝ)
    have h_exp : Real.exp (-(α * (Real.log u / a))) * (1 / u) = (u ^ (1 + 1 / b))⁻¹ := by
      have harg : -(α * (Real.log u / a)) = Real.log u * (-(1 / b)) := by
        dsimp only [α, b]
        field_simp [hm_pos.ne', ha.ne']
      rw [harg, ← Real.rpow_def_of_pos hu_pos, Real.rpow_neg hu_pos.le, one_div u, ← mul_inv]
      congr 1
      calc
        u ^ (1 / b) * u = u ^ (1 / b) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = u ^ (1 / b + 1) := by rw [← Real.rpow_add hu_pos]
        _ = u ^ (1 + 1 / b) := by ring_nf
    have h_pow_log : (Real.log u / a) ^ (α - 1) =
        ((Real.log u) ^ (1 - α))⁻¹ * (a ^ (α - 1))⁻¹ := by
      rw [Real.div_rpow hlogu_pos.le ha.le, div_eq_mul_inv]
      congr 1
      have hsub : α - 1 = -(1 - α) := by ring
      rw [hsub, Real.rpow_neg hlogu_pos.le]
    have h_pow_b : α ^ α * (a ^ (α - 1))⁻¹ * (1 / a) = (b ^ α)⁻¹ := by
      have ha_comb : (a ^ (α - 1))⁻¹ * (1 / a) = (a ^ α)⁻¹ := by
        rw [one_div, ← mul_inv]
        congr 1
        calc
          a ^ (α - 1) * a = a ^ (α - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = a ^ (α - 1 + 1) := by rw [← Real.rpow_add ha]
          _ = a ^ α := by ring_nf
      rw [mul_assoc, ha_comb]
      dsimp only [α, b]
      rw [one_div, Real.inv_rpow hm_pos.le, ← mul_inv, ← Real.mul_rpow hm_pos.le ha.le]
    rw [h_pow_log]
    have h1au : 1 / (a * u) = (1 / a) * (1 / u) := by ring
    calc
      α ^ α / Real.Gamma α * (((Real.log u) ^ (1 - α))⁻¹ * (a ^ (α - 1))⁻¹) *
          Real.exp (-(α * (Real.log u / a))) * (1 / (a * u))
        = (α ^ α * (a ^ (α - 1))⁻¹ * (1 / a)) *
            ((Real.Gamma α)⁻¹ * ((Real.log u) ^ (1 - α))⁻¹ *
              (Real.exp (-(α * (Real.log u / a))) * (1 / u))) := by
          rw [h1au]
          ring
      _ = (b ^ α)⁻¹ *
            ((Real.Gamma α)⁻¹ * ((Real.log u) ^ (1 - α))⁻¹ * (u ^ (1 + 1 / b))⁻¹) := by
          rw [h_pow_b, h_exp]
      _ = 1 / (b ^ α * Real.Gamma α * u ^ (1 + 1 / b) * (Real.log u) ^ (1 - α)) := by
          simp only [one_div, mul_inv_rev]
          ring
  rwa [h_set, hγ_Iio, h_subst] at hlim

/-- Explicit probability-space counterexample to the literal integrand printed in `main.tex:151`
(Theorem 2.2): for `m = 1`, `a = 2`, `b = m * a = 2`, `x = Real.exp 1`, with deterministic
`X_j ≡ Real.exp 2` and `ν_p ~ Geom_1(p)` on `(ℝ, volume.restrict (Set.Ioc 0 1))`, the true limit
`1 - (Real.exp 1) ^ (-(1 / (2 : ℝ)))` differs strictly from the literal integral
`∫ u in Set.Ioc 1 (Real.exp 1),`
`  1 / (b ^ (1 / 1) * Γ(1 / 1) * u ^ (1 + 1 / 1) * (log u) ^ (1 - 1 / 1))`.
-/
theorem theorem_2_2_literal_counterexample :
    let P : Measure ℝ := volume.restrict (Set.Ioc 0 1)
    let X : ℕ → ℝ → ℝ := fun _ _ ↦ Real.exp 2
    let ν : ℝ → ℝ → ℕ := fun p ω ↦ ⌊Real.log ω / Real.log (1 - p)⌋₊ + 1
    let a : ℝ := ∫ ω, Real.log (X 0 ω) ∂P
    let b : ℝ := (1 : ℕ) * a
    IsPositiveIIDSeq X (Measure.dirac (Real.exp 2)) P ∧
      IsRandomHorizonFamily X (Set.Ioo 0 1) ν P ∧
      (∀ p ∈ Set.Ioo 0 1, HasFractionalGeomPGF p 1 (ν p) P) ∧
      a = 2 ∧
      Tendsto (fun p ↦ P.real {ω | randomProduct X (ν p) p ω < Real.exp 1})
        (𝓝[Set.Ioo 0 1] 0) (𝓝 (1 - (Real.exp 1) ^ (-(1 / (2 : ℝ))))) ∧
      (1 - (Real.exp 1) ^ (-(1 / (2 : ℝ)))) ≠
        ∫ u in Set.Ioc 1 (Real.exp 1),
          1 / (b ^ (1 / (1 : ℝ)) * Real.Gamma (1 / (1 : ℝ)) *
            u ^ (1 + 1 / (1 : ℝ)) * (Real.log u) ^ (1 - 1 / (1 : ℝ))) := by
  intro P X ν a b
  have hP_univ : P Set.univ = 1 := by
    simp [P, Real.volume_Ioc]
  have : IsProbabilityMeasure P := ⟨hP_univ⟩
  have ha_eq : a = 2 := by
    dsimp only [a, X]
    simp only [Real.log_exp, integral_const, probReal_univ, one_smul]
  have hb_eq : b = 2 := by
    dsimp only [b]
    rw [ha_eq]
    norm_num
  have hX_indep : iIndepFun X P := by
    rw [iIndepFun_iff]
    intro s E hE
    have hE_dich : ∀ i ∈ s, E i = Set.univ ∨ E i = ∅ := by
      intro i hi
      rcases hE i hi with ⟨S, _, hSi⟩
      rw [← hSi]
      by_cases hmem : Real.exp 2 ∈ S
      · left; ext ω; simp [X, hmem]
      · right; ext ω; simp [X, hmem]
    by_cases h : ∀ i ∈ s, E i = Set.univ
    · have h_inter : (⋂ i ∈ s, E i) = Set.univ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_univ, iff_true]
        intro i hi
        rw [h i hi]
        trivial
      rw [h_inter, hP_univ]
      symm
      exact Finset.prod_eq_one fun i hi ↦ by rw [h i hi, hP_univ]
    · push Not at h
      obtain ⟨i₀, hi₀, hnot⟩ := h
      have hi₀_empty : E i₀ = ∅ := (hE_dich i₀ hi₀).resolve_left hnot
      have h_inter : (⋂ i ∈ s, E i) = ∅ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
        intro hall
        have := hall i₀ hi₀
        rw [hi₀_empty] at this
        exact this
      rw [h_inter, measure_empty]
      symm
      exact Finset.prod_eq_zero hi₀ (by rw [hi₀_empty, measure_empty])
  have hX_iid : IsIIDSample X (Measure.dirac (Real.exp 2)) P := by
    rw [isIIDSample_iff]
    refine ⟨hX_indep, fun _ ↦ measurable_const, fun _ ↦ ?_⟩
    rw [Measure.map_const, hP_univ, one_smul]
  have hX : IsPositiveIIDSeq X (Measure.dirac (Real.exp 2)) P :=
    ⟨hX_iid, fun _ _ ↦ Real.exp_pos 2,
      by simp only [X, Real.log_exp]; exact integrable_const (2 : ℝ)⟩
  have h_event : ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
      {ω | ν p ω = k} ∩ Set.Ioc 0 1 = Set.Ioc ((1 - p) ^ k) ((1 - p) ^ (k - 1)) := by
    intro p hp k hk
    have h1p0 : 0 < 1 - p := by linarith [hp.2]
    have h1p1 : 1 - p < 1 := by linarith [hp.1]
    have hlog1p : Real.log (1 - p) < 0 := Real.log_neg h1p0 h1p1
    have hsub : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, ν]
    refine ⟨fun ⟨hνk, hω0, hω1⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    · have hlogω_le : Real.log ω ≤ 0 := Real.log_nonpos hω0.le hω1
      have hdiv_nonneg : 0 ≤ Real.log ω / Real.log (1 - p) :=
        div_nonneg_iff.mpr (Or.inr ⟨hlogω_le, hlog1p.le⟩)
      have hfl : ⌊Real.log ω / Real.log (1 - p)⌋₊ = k - 1 := by omega
      rw [Nat.floor_eq_iff hdiv_nonneg, hsub] at hfl
      have hlt_log : (k : ℝ) * Real.log (1 - p) < Real.log ω :=
        (div_lt_iff_of_neg hlog1p).mp hfl.2
      have hle_log : Real.log ω ≤ ((k - 1 : ℕ) : ℝ) * Real.log (1 - p) :=
        (le_div_iff_of_neg hlog1p).mp hfl.1
      refine ⟨?_, ?_⟩
      · have hexp := Real.exp_lt_exp.mpr hlt_log
        rwa [Real.exp_nat_mul, Real.exp_log h1p0, Real.exp_log hω0] at hexp
      · have hexp := Real.exp_le_exp.mpr hle_log
        rwa [Real.exp_nat_mul, Real.exp_log h1p0, Real.exp_log hω0] at hexp
    · have hω0 : 0 < ω := (pow_pos h1p0 k).trans hlo
      have hω1 : ω ≤ 1 := hhi.trans (pow_le_one₀ h1p0.le h1p1.le)
      have hlogω_le : Real.log ω ≤ 0 := Real.log_nonpos hω0.le hω1
      have hdiv_nonneg : 0 ≤ Real.log ω / Real.log (1 - p) :=
        div_nonneg_iff.mpr (Or.inr ⟨hlogω_le, hlog1p.le⟩)
      have hlt_log : (k : ℝ) * Real.log (1 - p) < Real.log ω := by
        have h1 := Real.log_lt_log (pow_pos h1p0 k) hlo
        rwa [Real.log_pow] at h1
      have hle_log : Real.log ω ≤ ((k - 1 : ℕ) : ℝ) * Real.log (1 - p) := by
        have h1 := Real.log_le_log hω0 hhi
        rwa [Real.log_pow] at h1
      have hfl : ⌊Real.log ω / Real.log (1 - p)⌋₊ = k - 1 := by
        rw [Nat.floor_eq_iff hdiv_nonneg, hsub]
        exact ⟨(le_div_iff_of_neg hlog1p).mpr hle_log, (div_lt_iff_of_neg hlog1p).mpr hlt_log⟩
      refine ⟨by omega, hω0, hω1⟩
  have hν_meas : ∀ p : ℝ, Measurable (ν p) := fun p ↦
    ((Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp
      (Real.measurable_log.div_const _)).add_const 1
  have hpmf_nu : ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
      P.real {ω | ν p ω = k} = p * (1 - p) ^ (k - 1) := by
    intro p hp k hk
    have h1p0 : 0 < 1 - p := by linarith [hp.2]
    have h1p1 : 1 - p < 1 := by linarith [hp.1]
    have hle : (1 - p) ^ k ≤ (1 - p) ^ (k - 1) :=
      pow_le_pow_of_le_one h1p0.le h1p1.le (Nat.sub_le k 1)
    change ((volume.restrict (Set.Ioc 0 1)) (ν p ⁻¹' {k})).toReal = p * (1 - p) ^ (k - 1)
    rw [Measure.restrict_apply (hν_meas p (measurableSet_singleton k))]
    change (volume ({ω | ν p ω = k} ∩ Set.Ioc 0 1)).toReal = p * (1 - p) ^ (k - 1)
    rw [h_event p hp k hk, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
    cases k with
    | zero => omega
    | succ n =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have hgeom : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      HasLaw (ν p) (shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one p)) P := by
    intro p hp
    have hp_eq : (Set.projIcc (0 : ℝ) 1 zero_le_one p : ℝ) = p :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hp.1.le, hp.2.le⟩)
    have hp_ne : Set.projIcc (0 : ℝ) 1 zero_le_one p ≠ 0 := fun h0 ↦
      hp.1.ne' (hp_eq ▸ congrArg Subtype.val h0)
    refine ⟨(hν_meas p).aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
    have hprob1 : IsProbabilityMeasure (P.map (ν p)) :=
      (Measure.isProbabilityMeasure_map_iff (hν_meas p).aemeasurable).mpr inferInstance
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map (ν p)) {k}),
      ← ENNReal.ofReal_toReal (measure_ne_top (shiftedGeometricMeasure _) {k}),
      ← Measure.real, ← Measure.real, Measure.real,
      Measure.map_apply (hν_meas p) (measurableSet_singleton k),
      shiftedGeometricMeasure_real_singleton hp_ne k, hp_eq]
    cases k with
    | zero =>
      have h0 : ν p ⁻¹' {0} = ∅ := by ext ω; simp [ν]
      simp [h0]
    | succ n => exact congrArg ENNReal.ofReal (hpmf_nu p hp (n + 1) (by omega))
  have h_cluster : ClusterPt (0 : ℝ) (𝓟 (Set.Ioo 0 1)) := by
    rw [clusterPt_principal_iff]
    intro U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨min (δ / 2) (1 / 2), hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · exact ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
  have hν : IsRandomHorizonFamily X (Set.Ioo 0 1) ν P := by
    refine ⟨Set.Subset.rfl, h_cluster, fun p hp ↦ ?_⟩
    have h1p0 : 0 < 1 - p := by linarith [hp.2]
    have h1p1 : 1 - p < 1 := by linarith [hp.1]
    have hnorm : ‖1 - p‖ < 1 := by rw [Real.norm_of_nonneg h1p0.le]; exact h1p1
    have h_disj : Pairwise fun k₁ k₂ : ℕ ↦ Disjoint {ω | ν p ω = k₁} {ω | ν p ω = k₂} := by
      intro k₁ k₂ hne
      exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have h_cover : (⋃ k : ℕ, {ω | ν p ω = k}) = Set.univ := by ext ω; simp
    have h_cover' : (⋃ n : ℕ, ν p ⁻¹' {n}) = Set.univ := h_cover
    have h_sum_real : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (p * (1 - p) ^ n)) (1 / p) := by
      have hgeom_sum := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
      have hgeom_sum0 := hasSum_geometric_of_norm_lt_one hnorm
      have hcomb := (hgeom_sum.add hgeom_sum0).mul_left p
      have h1sub : p * ((1 - p) / p ^ 2 + p⁻¹) = 1 / p := by field_simp [hp.1.ne']; ring
      have h1sub' : 1 - (1 - p) = p := by ring
      rw [h1sub', h1sub] at hcomb
      refine hcomb.congr_fun fun n ↦ ?_
      push_cast; ring
    have h_lint : ∫⁻ ω, ‖(ν p ω : ℝ)‖ₑ ∂P < ⊤ := by
      have h_eq_lint : ∫⁻ ω, ‖(ν p ω : ℝ)‖ₑ ∂P =
          ∑' k : ℕ, ∫⁻ ω in {ω | ν p ω = k}, ‖(ν p ω : ℝ)‖ₑ ∂P := by
        have := lintegral_iUnion (μ := P) (fun k ↦ hν_meas p (measurableSet_singleton k)) h_disj
          (fun ω ↦ ‖(ν p ω : ℝ)‖ₑ)
        rwa [h_cover', setLIntegral_univ] at this
      rw [h_eq_lint]
      have h_term : ∀ k : ℕ, ∫⁻ ω in {ω | ν p ω = k}, ‖(ν p ω : ℝ)‖ₑ ∂P =
          ENNReal.ofReal ((k : ℝ) * P.real {ω | ν p ω = k}) := by
        intro k
        have h_congr : Set.EqOn (fun ω ↦ ‖(ν p ω : ℝ)‖ₑ) (fun _ ↦ ENNReal.ofReal (k : ℝ))
            (ν p ⁻¹' {k}) := fun ω (hω : ν p ω = k) ↦ by simp [hω]
        change ∫⁻ ω in ν p ⁻¹' {k}, ‖(ν p ω : ℝ)‖ₑ ∂P =
          ENNReal.ofReal ((k : ℝ) * P.real (ν p ⁻¹' {k}))
        rw [setLIntegral_congr_fun (hν_meas p (measurableSet_singleton k)) h_congr,
          setLIntegral_const, Measure.real,
          ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_toReal (measure_ne_top P _)]
      simp_rw [h_term]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) ?_]
      · exact ENNReal.ofReal_lt_top
      · rw [← summable_nat_add_iff 1]
        have h_shift : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * P.real {ω | ν p ω = n + 1}) =
            fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (p * (1 - p) ^ n) := by
          ext n; rw [hpmf_nu p hp (n + 1) (by omega), Nat.add_sub_cancel]
        rw [h_shift]; exact h_sum_real.summable
    have hint : Integrable (fun ω ↦ (ν p ω : ℝ)) P :=
      ⟨((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hν_meas p)).aestronglyMeasurable, h_lint⟩
    refine ⟨hν_meas p, indepFun_const_right (ν p) (fun _ : ℕ ↦ Real.exp 2),
      fun ω ↦ Nat.le_add_left 1 _, hint, ?_⟩
    have h_int_tsum := integral_iUnion (fun k ↦ hν_meas p (measurableSet_singleton k))
      h_disj hint.integrableOn
    have h_int_summable : Summable (fun k : ℕ ↦ ∫ ω in ν p ⁻¹' {k}, (ν p ω : ℝ) ∂P) :=
      (hasSum_integral_iUnion (fun k ↦ hν_meas p (measurableSet_singleton k))
        h_disj hint.integrableOn).summable
    rw [h_cover', setIntegral_univ] at h_int_tsum
    rw [h_int_tsum, h_int_summable.tsum_eq_zero_add]
    have h0_empty : ν p ⁻¹' {0} = ∅ := by ext ω; simp [ν]
    have h0_int : ∫ ω in ν p ⁻¹' {0}, (ν p ω : ℝ) ∂P = 0 := by rw [h0_empty, setIntegral_empty]
    rw [h0_int, zero_add]
    have h_term_eq : (fun n : ℕ ↦ ∫ ω in ν p ⁻¹' {n + 1}, (ν p ω : ℝ) ∂P) =
        fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (p * (1 - p) ^ n) := by
      ext n
      have h_set_eq : Set.EqOn (fun ω ↦ (ν p ω : ℝ)) (fun _ ↦ ((n + 1 : ℕ) : ℝ))
          {ω | ν p ω = n + 1} := fun ω (hω : ν p ω = n + 1) ↦ by simp [hω]
      rw [setIntegral_congr_fun (hν_meas p (measurableSet_singleton (n + 1))) h_set_eq,
        setIntegral_const, Measure.real, smul_eq_mul]
      change P.real {ω | ν p ω = n + 1} * ((n + 1 : ℕ) : ℝ) = _
      rw [hpmf_nu p hp (n + 1) (by omega), Nat.add_sub_cancel]; ring
    rw [h_term_eq]; exact h_sum_real.tsum_eq
  have hfg1 : ∀ p ∈ Set.Ioo (0 : ℝ) 1, HasFractionalGeomPGF p 1 (ν p) P := by
    intro p hp
    have hp_eq : (Set.projIcc (0 : ℝ) 1 zero_le_one p : ℝ) = p :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hp.1.le, hp.2.le⟩)
    have h := HasLaw.shiftedGeometric_hasFractionalGeomPGF_one
      (hp_eq.symm ▸ hp.1) (hp_eq.symm ▸ hp.2) (hgeom p hp)
    rwa [hp_eq] at h
  have ha_pos : 0 < ∫ ω, Real.log (X 0 ω) ∂P := by change 0 < a; rw [ha_eq]; norm_num
  have h_tend := theorem_2_2 hX hν le_rfl hfg1 ha_pos (Real.one_le_exp zero_le_one)
  dsimp only [a, b] at h_tend ⊢
  simp only [Nat.cast_one] at h_tend ⊢
  have h_rhs_simpl : (∫ u in Set.Ioc 1 (Real.exp 1),
      1 / (((1 : ℝ) * ∫ ω, Real.log (X 0 ω) ∂P) ^ (1 / (1 : ℝ)) * Real.Gamma (1 / (1 : ℝ)) *
        u ^ (1 + 1 / ((1 : ℝ) * ∫ ω, Real.log (X 0 ω) ∂P)) *
        (Real.log u) ^ (1 - 1 / (1 : ℝ)))) =
      1 - (Real.exp 1) ^ (-(1 / (2 : ℝ))) := by
    have h_true := theorem_2_1_pos hX hν hgeom ha_pos (Real.one_le_exp zero_le_one)
    change Tendsto (fun p ↦ P.real {ω | randomProduct X (ν p) p ω < Real.exp 1})
      (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (1 - (Real.exp 1) ^ (-(1 / a)))) at h_true
    rw [ha_eq] at h_true
    have : NeBot (𝓝[Set.Ioo (0 : ℝ) 1] 0) := h_cluster
    exact tendsto_nhds_unique h_tend h_true
  rw [h_rhs_simpl] at h_tend
  have hb_eq' : (1 : ℝ) * ∫ ω, Real.log (X 0 ω) ∂P = 2 := by
    change (1 : ℝ) * a = 2; rw [ha_eq]; norm_num
  have h_lit_val : (∫ u in Set.Ioc 1 (Real.exp 1),
      1 / (((1 : ℝ) * ∫ ω, Real.log (X 0 ω) ∂P) ^ (1 / (1 : ℝ)) * Real.Gamma (1 / (1 : ℝ)) *
        u ^ (1 + 1 / (1 : ℝ)) * (Real.log u) ^ (1 - 1 / (1 : ℝ)))) =
      (1 / 2) * (1 - (Real.exp 1) ^ (-(1 : ℝ))) := by
    rw [← intervalIntegral.integral_of_le (Real.one_le_exp zero_le_one)]
    have h_eq_fn : ∀ u ∈ Set.uIoc 1 (Real.exp 1),
        1 / (((1 : ℝ) * ∫ ω, Real.log (X 0 ω) ∂P) ^ (1 / (1 : ℝ)) * Real.Gamma (1 / (1 : ℝ)) *
          u ^ (1 + 1 / (1 : ℝ)) * (Real.log u) ^ (1 - 1 / (1 : ℝ))) =
        (1 / 2) * u ^ (-(2 : ℝ)) := by
      intro u hu
      rw [Set.uIoc_of_le (Real.one_le_exp zero_le_one)] at hu
      have hu_pos : 0 < u := zero_lt_one.trans hu.1
      rw [hb_eq']
      simp only [ne_eq, one_ne_zero, not_false_eq_true, div_self, Real.rpow_one,
        Real.Gamma_one, mul_one, sub_self, Real.rpow_zero]
      have hpow2 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [hpow2, Real.rpow_neg hu_pos.le, one_div, mul_inv]; ring
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ h_eq_fn),
      intervalIntegral.integral_const_mul]
    have hzero : (0 : ℝ) ∉ Set.uIcc 1 (Real.exp 1) := by
      rw [Set.uIcc_of_le (Real.one_le_exp zero_le_one)]
      intro hmem; linarith [hmem.1]
    rw [integral_rpow (Or.inr ⟨by norm_num, hzero⟩)]; norm_num; ring
  refine ⟨hX, hν, hfg1, ha_eq, h_tend, ?_⟩
  rw [h_lit_val]
  let t : ℝ := Real.exp (-(1 / 2))
  have ht_pos : 0 < t := Real.exp_pos _
  have ht_lt : t < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hp1 : (Real.exp 1) ^ (-(1 / (2 : ℝ))) = t := by
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  have hp2 : (Real.exp 1) ^ (-(1 : ℝ)) = t * t := by
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
    have h_add : -(1 : ℝ) = -(1 / 2) + -(1 / 2) := by ring
    rw [h_add, Real.exp_add]
  rw [hp1, hp2]; nlinarith

end FractionalGeometricFamily

end Papers.arxiv_2301_09393

end
