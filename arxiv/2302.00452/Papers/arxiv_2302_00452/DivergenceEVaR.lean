/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Ding, "f-Betas and Portfolio
   Optimization with f-Divergence induced Risk Measures", arXiv:2302.00452 (v3),
   https://arxiv.org/abs/2302.00452. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00452.DivergenceFamilies
public import PaperLib.Probability.Decision.DivergenceAttainment
public import PaperLib.Probability.Decision.DivergenceOrliczDuality
public import PaperLib.Probability.Decision.DivergenceSpectral
public import PaperLib.Probability.Decision.DivergenceSpectralCoherence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Section 2 Properties, Characterizing Equations, and Entropic Value-at-Risk (EVaR)

This module formalizes Section 2 properties of $f$-divergence induced risk measures: law
invariance and unboundedness on $L^1(P)$ (`main_revised.tex:81`), Dommel--Pichler characterizing
equations (`\eqref{chEq}`, `main_revised.tex:187-196`), and Entropic Value-at-Risk (`\eqref{EVaR}`,
`main_revised.tex:168-173`) of Rui Ding, *"f-Betas and Portfolio Optimization with f-Divergence
induced Risk Measures"* (`arXiv:2302.00452v3`).

## Main declarations

* `Papers.arxiv_2302_00452.fDivRisk_eq_of_map_eq`, `fDivRisk_eq_of_identDistrib`: law invariance
  of `fDivRisk` across probability spaces (`main_revised.tex:81`).
* `Papers.arxiv_2302_00452.exists_integrable_fDivRisk_klGen_eq_top`: concrete $L^1(P)$ random
  variable with `fDivRisk P klGen δ X = ⊤` for every `δ : ℝ` (`main_revised.tex:81`).
* `Papers.arxiv_2302_00452.characterizingEq_optimal_dual_primal`: full `\eqref{chEq}`
  primal--dual optimality package deriving `ZStar ∈ fDivDensityBall P φ δ` and the chain
  `fDivRisk = sup_{Z ∈ M_{φ,δ}} E[XZ] = E[XZ*] = t*(δ + μ* + E[ψ(X/t* - μ*)])`.
* `Papers.arxiv_2302_00452.evarRisk`: domain-guarded EVaR $\mathrm{EVaR}_{1-\alpha}(X)$ for
  $\alpha \in (0, 1]$ phrased via `ProbabilityTheory.entropicRisk`.
* `Papers.arxiv_2302_00452.evarRisk_eq_fDivRisk_klGen`: equivalence with `fDivRisk P klGen
  (-Real.log α) X` for unbounded MGF-finite integrable losses.
* `Papers.arxiv_2302_00452.evarRisk_eq_iSup_klDiv`: KL distributionally robust representation
  `\eqref{EVaR}` $\mathrm{EVaR}_{1-\alpha}(X) = \sup_{D_{\mathrm{KL}}(Q \| P) \le -\ln\alpha}
  \mathbb{E}_Q[X]$.
* `Papers.arxiv_2302_00452.evarRisk_gaussianReal`: closed-form Gaussian EVaR
  $\mu + \sigma \sqrt{-2 \ln \alpha}$.
* `Papers.arxiv_2302_00452.evarRisk_uniformMeasure`, `evarRisk_uniformMeasure_mem_Icc`,
  `evarRisk_uniformMeasure_one`: normalized variational reduction, sharp range `[(a+b)/2, b]`,
  and exact $\alpha = 1$ mean reduction for `TauCeti.Probability.uniformMeasure a b`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_00452

/-! ### Section 2 L81 & Eq. \eqref{chEq}: Law Invariance, Unboundedness, and Optimality -/

/-- **Law invariance** of $f$-divergence induced risk measures (`main_revised.tex` L81): whenever
two measurable loss random variables `X` under `P` and `Y` under `Q` have identical pushforward
distributions (`P.map X = Q.map Y`), `fDivRisk P φ δ X = fDivRisk Q φ δ Y`. -/
theorem fDivRisk_eq_of_map_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {Q : Measure Ω₂} (φ : ℝ → EReal) (δ : ℝ)
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (hmap : P.map X = Q.map Y) :
    fDivRisk P φ δ X = fDivRisk Q φ δ Y := by
  have h1 := fDivRisk_comp_measurable hX φ δ (c := id) measurable_id.aestronglyMeasurable
  have h2 := fDivRisk_comp_measurable hY φ δ (c := id) measurable_id.aestronglyMeasurable
  rw [hmap] at h1
  simpa only [Function.id_comp] using h1.symm.trans h2

/-- **Law invariance (`IdentDistrib`)** (`main_revised.tex` L81): identically distributed loss
random variables `IdentDistrib X Y P Q` have equal `fDivRisk`. -/
theorem fDivRisk_eq_of_identDistrib {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {Q : Measure Ω₂} (φ : ℝ → EReal) (δ : ℝ)
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hXY : IdentDistrib X Y P Q) :
    fDivRisk P φ δ X = fDivRisk Q φ δ Y :=
  fDivRisk_eq_of_map_eq φ δ hXY.aemeasurable_fst hXY.aemeasurable_snd hXY.map_eq

private noncomputable def geomHalfPMF : PMF ℕ :=
  ⟨fun n ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1), by
    have htsum : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
      simp only [pow_succ']
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric (2⁻¹ : ℝ≥0∞)]
      have hadd : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
        simpa only [← two_mul] using ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
        ENNReal.sub_eq_of_eq_add (by norm_num) hadd.symm
      rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    exact htsum ▸ (CompleteLattice.summable (f := fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1))).hasSum⟩

/-- **Unboundedness on $L^1(P)$ (`main_revised.tex` L81)**: there exists a probability measure `P`
on `ℕ` (`geomHalfPMF.toMeasure`) and an integrable loss `X : ℕ → ℝ` (`n ↦ (3/2)^n`) whose KL-induced
risk satisfies `fDivRisk P klGen δ X = ⊤` for every `δ : ℝ`. -/
theorem exists_integrable_fDivRisk_klGen_eq_top :
    ∃ (P : Measure ℕ) (_ : IsProbabilityMeasure P) (X : ℕ → ℝ),
      Integrable X P ∧ ∀ δ : ℝ, fDivRisk P klGen δ X = ⊤ := by
  let P : Measure ℕ := geomHalfPMF.toMeasure
  let X : ℕ → ℝ := fun n ↦ (3 / 2 : ℝ) ^ n
  have hP_sing (n : ℕ) : P {n} = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
    change geomHalfPMF.toMeasure {n} = (2⁻¹ : ℝ≥0∞) ^ (n + 1)
    rw [PMF.toMeasure_apply_singleton geomHalfPMF n (measurableSet_singleton n)]
    rfl
  have hX_meas : AEStronglyMeasurable X P := (measurable_of_countable X).aestronglyMeasurable
  have hX_fin : HasFiniteIntegral X P := by
    rw [HasFiniteIntegral, lintegral_countable']
    have hterm (n : ℕ) :
        ‖X n‖ₑ * P {n} = ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (3 / 4)) ^ n := by
      have hXn_nn : 0 ≤ X n := pow_nonneg (by norm_num) n
      rw [hP_sing n, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hXn_nn,
        show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp [ENNReal.ofReal_inv_of_pos],
        ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      dsimp [X]
      rw [pow_succ', mul_left_comm, ← mul_pow]
      norm_num
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric (ENNReal.ofReal (3 / 4))]
    have hlt1 : ENNReal.ofReal (3 / 4 : ℝ) < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
    have hne0 : (1 : ℝ≥0∞) - ENNReal.ofReal (3 / 4) ≠ 0 := (tsub_pos_of_lt hlt1).ne'
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hne0))
  refine ⟨P, inferInstance, X, ⟨hX_meas, hX_fin⟩, fun δ ↦ ?_⟩
  rw [fDivRisk_def]
  have hobj : ∀ (t : {t : ℝ // 0 < t}) (μ : ℝ), fDivRiskObj P klGen δ X t.1 μ = ⊤ := by
    intro ⟨t, ht⟩ μ
    rw [fDivRiskObj_of_integrable klGen δ ⟨hX_meas, hX_fin⟩ t μ]
    have hlint : ∫⁻ n, divConjugateExcess klGen (X n / t - μ) ∂P = ⊤ := by
      rw [lintegral_countable']
      by_contra hne
      have htend : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp htend) (2 * t * (|μ| + 1)))
      let c : ℝ≥0∞ := ENNReal.ofReal (1 / (16 * t ^ 2))
      have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
      obtain ⟨K, hK⟩ := ENNReal.exists_nat_mul_gt hc_pos.ne' hne
      have hterm_ge : ∀ n ∈ Finset.Ico N (N + K),
          c ≤ divConjugateExcess klGen (X n / t - μ) * P {n} := fun n hn ↦ by
        have hnN : N ≤ n := (Finset.mem_Ico.mp hn).1
        have hXn : 2 * t * (|μ| + 1) ≤ X n := hN n hnN
        set u : ℝ := X n / t - μ - 1
        have hu_lower : X n / (2 * t) ≤ u := by
          have hsub1 : |μ| + 1 ≤ X n / (2 * t) := (le_div_iff₀ (by positivity)).mpr (by linarith)
          have hmu : μ + 1 ≤ |μ| + 1 := by linarith [le_abs_self μ]
          dsimp [u]
          have hhalf : X n / t - X n / (2 * t) = X n / (2 * t) := by
            field_simp [ht.ne']; ring
          linarith
        have hu_nn : 0 ≤ u :=
          (div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) n) (by positivity)).trans hu_lower
        have hexp := Real.sum_le_exp_of_nonneg hu_nn 3
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero] at hexp
        norm_num [Nat.factorial] at hexp
        have hexcess_ge : 1 / (8 * t ^ 2) * (9 / 4 : ℝ) ^ n ≤
            Real.exp (X n / t - μ - 1) - (X n / t - μ) := by
          have hsq1 : (X n / (2 * t)) ^ 2 ≤ u ^ 2 :=
            pow_le_pow_left₀
              (div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) n) (by positivity)) hu_lower 2
          have hsq2 : (X n / (2 * t)) ^ 2 / 2 = 1 / (8 * t ^ 2) * (9 / 4 : ℝ) ^ n := by
            dsimp [X]
            rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul]
            norm_num
            ring
          have hexp_sub : u ^ 2 / 2 ≤ Real.exp (X n / t - μ - 1) - (X n / t - μ) := by
            dsimp [u] at hexp ⊢; linarith
          linarith
        have hmul_ge : 1 / (16 * t ^ 2) ≤
            (Real.exp (X n / t - μ - 1) - (X n / t - μ)) * (1 / 2 : ℝ) ^ (n + 1) := by
          have hpow1 : (1 : ℝ) ≤ (9 / 8 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          have hpow2 : (9 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n + 1) = 1 / 2 * (9 / 8 : ℝ) ^ n := by
            rw [pow_succ', ← mul_assoc, mul_comm ((9 / 4 : ℝ) ^ n) (1 / 2), mul_assoc, ← mul_pow]
            norm_num
          have hp_nn : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := pow_nonneg (by norm_num) _
          have hm := mul_le_mul_of_nonneg_right hexcess_ge hp_nn
          have hconst : 1 / (16 * t ^ 2) ≤ 1 / (8 * t ^ 2) * (1 / 2 * (9 / 8 : ℝ) ^ n) := by
            have hc_nn : 0 ≤ 1 / (16 * t ^ 2) := by positivity
            have : 1 / (8 * t ^ 2) * (1 / 2 * (9 / 8 : ℝ) ^ n) =
                1 / (16 * t ^ 2) * (9 / 8 : ℝ) ^ n := by ring
            rw [this]
            exact le_mul_of_one_le_right hc_nn hpow1
          calc 1 / (16 * t ^ 2)
              ≤ 1 / (8 * t ^ 2) * (1 / 2 * (9 / 8 : ℝ) ^ n) := hconst
            _ = 1 / (8 * t ^ 2) * (9 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n + 1) := by
                rw [← hpow2, mul_assoc]
            _ ≤ (Real.exp (X n / t - μ - 1) - (X n / t - μ)) * (1 / 2 : ℝ) ^ (n + 1) := hm
        rw [divConjugateExcess_eq_ofReal (divConjugate_klGen (X n / t - μ)), hP_sing n,
          show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp [ENNReal.ofReal_inv_of_pos],
          ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul (by linarith [div_nonneg (sq_nonneg u) (by norm_num : (0 : ℝ) ≤ 2),
            show 1 / (8 * t ^ 2) * (9 / 4 : ℝ) ^ n ≥ 0 by positivity])]
        exact ENNReal.ofReal_le_ofReal hmul_ge
      have hsum_ge : (K : ℝ≥0∞) * c ≤
          ∑' n, divConjugateExcess klGen (X n / t - μ) * P {n} :=
        calc (K : ℝ≥0∞) * c
            = ∑ _n ∈ Finset.Ico N (N + K), c := by
              rw [Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul]
          _ ≤ ∑ n ∈ Finset.Ico N (N + K), divConjugateExcess klGen (X n / t - μ) * P {n} :=
              Finset.sum_le_sum hterm_ge
          _ ≤ ∑' n, divConjugateExcess klGen (X n / t - μ) * P {n} := sum_le_tsum _
      exact absurd (hK.trans_le hsum_ge) (lt_irrefl _)
    rw [hlint, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne', EReal.coe_ennreal_top,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  simp_rw [hobj]
  simp

/-- **Characterizing Equations (`\eqref{chEq}`, `main_revised.tex` L187--L196)**: for $X \in
L^\psi(P)$ (`MemDivOrlicz P φ X`) under a proper LSC convex divergence generator $\phi$ with
$\phi(z) = \infty$ for $z < 0$ and $\phi(1) = 0$, if `(tStar, μStar)` with `0 < tStar` and
`ZStar` satisfy `E[ZStar] = 1`, `E[φ(ZStar)] = δ`, and `ZStar ω = ψ'(X ω / tStar - μStar)` a.e.,
then `ZStar ∈ fDivDensityBall P φ δ`, `(tStar, μStar)` attains the primal infimum, and
`fDivRisk P φ δ X = sup_{Z ∈ M_{φ,δ}} E[XZ] = E[XZ*] = t*(δ + μ* + E[ψ(X/t* - μ*)])`. -/
theorem characterizingEq_optimal_dual_primal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0)
    {δ : ℝ} {X ZStar : Ω → ℝ} (hX_orlicz : MemDivOrlicz P φ X)
    (hZ : Integrable ZStar P) (hZ_one : ∫ ω, ZStar ω ∂P = 1)
    (hφZ_top : ∀ᵐ ω ∂P, φ (ZStar ω) ≠ ⊤)
    (hφZ_int : Integrable (fun ω ↦ (φ (ZStar ω)).toReal) P)
    (hφZ_eq : ∫ ω, (φ (ZStar ω)).toReal ∂P = δ)
    {tStar : ℝ} (htStar : 0 < tStar) (μStar : ℝ)
    (hψ_top : ∀ᵐ ω ∂P, divConjugate φ (X ω / tStar - μStar) ≠ ⊤)
    (hψ_deriv : ∀ᵐ ω ∂P,
      HasDerivAt (fun y ↦ (divConjugate φ y).toReal) (ZStar ω) (X ω / tStar - μStar)) :
    ZStar ∈ fDivDensityBall P φ δ ∧
      fDivRisk P φ δ X =
        ⨆ (Z : Ω → ℝ) (_ : Z ∈ fDivDensityBall P φ δ), ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal) ∧
      (⨆ (Z : Ω → ℝ) (_ : Z ∈ fDivDensityBall P φ δ), ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal)) =
        ((∫ ω, X ω * ZStar ω ∂P : ℝ) : EReal) ∧
      ((∫ ω, X ω * ZStar ω ∂P : ℝ) : EReal) =
        ((tStar * (δ + μStar + ∫ ω, (divConjugate φ (X ω / tStar - μStar)).toReal ∂P) : ℝ) :
          EReal) ∧
      fDivRisk P φ δ X = fDivRiskObj P φ δ X tStar μStar := by
  have hZ_nn : ∀ᵐ ω ∂P, 0 ≤ ZStar ω := by
    filter_upwards [hφZ_top] with ω hω
    by_contra hlt
    exact hω (hneg (ZStar ω) (not_le.mp hlt))
  have hZ_ball : ZStar ∈ fDivDensityBall P φ δ :=
    mem_fDivDensityBall_iff.mpr ⟨hZ, hZ_nn, hZ_one, hφZ_top, hφZ_int, hφZ_eq.le⟩
  have hX : Integrable X P := hX_orlicz.integrable h1
  have hXZ : Integrable (fun ω ↦ X ω * ZStar ω) P :=
    integrable_mul_of_memDivOrlicz_of_mem_fDivDensityBall hbot h1 hX_orlicz hZ_ball
  have hdual := fDivRisk_eq_dual_of_characterizingEq hconv hlsc hbot h1 hX hZ hXZ hZ_one hφZ_top
    hφZ_int hφZ_eq htStar μStar hψ_top hψ_deriv
  have hprimal := fDivRisk_eq_primal_formula_of_characterizingEq hconv hlsc hbot h1 hX hZ hXZ
    hZ_one hφZ_top hφZ_int hφZ_eq htStar μStar hψ_top hψ_deriv
  have hsup_le : (⨆ (Z : Ω → ℝ) (_ : Z ∈ fDivDensityBall P φ δ),
      ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal)) ≤ fDivRisk P φ δ X :=
    iSup₂_le fun Z hZ_mem ↦
      integral_mul_le_fDivRisk_of_mem_fDivDensityBall hbot h1 δ hX_orlicz hZ_mem
  have hle_sup : ((∫ ω, X ω * ZStar ω ∂P : ℝ) : EReal) ≤
      ⨆ (Z : Ω → ℝ) (_ : Z ∈ fDivDensityBall P φ δ), ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal) :=
    le_iSup₂_of_le ZStar hZ_ball le_rfl
  have hsup_eq : (⨆ (Z : Ω → ℝ) (_ : Z ∈ fDivDensityBall P φ δ),
      ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal)) = ((∫ ω, X ω * ZStar ω ∂P : ℝ) : EReal) :=
    le_antisymm (hsup_le.trans hdual.1.le) hle_sup
  exact ⟨hZ_ball, hdual.1.trans hsup_eq.symm, hsup_eq, hdual.1.symm.trans hprimal, hdual.2⟩

/-! ### Section 2 Eq. \eqref{EVaR}: Entropic Value-at-Risk Definition and Primal--Dual Bridges -/

/-- **Entropic Value-at-Risk** ($\mathrm{EVaR}_{1-\alpha}(X)$) for confidence level
$1 - \alpha \in [0, 1)$ ($\alpha \in (0, 1]$), defined in terms of `ProbabilityTheory.entropicRisk`
as $\inf_{t > 0} (\mathrm{entropicRisk}_P(t, X) - t^{-1} \ln \alpha)$ (`⊤` outside `(0, 1]`). -/
noncomputable def evarRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (X : Ω → ℝ) : EReal :=
  if 0 < α ∧ α ≤ 1 then
    ⨅ t : {t : ℝ // 0 < t}, ((entropicRisk P t.1 X - t.1⁻¹ * Real.log α : ℝ) : EReal)
  else ⊤

/-- Definitional equality for `evarRisk`. -/
lemma evarRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    evarRisk P α X =
      if 0 < α ∧ α ≤ 1 then
        ⨅ t : {t : ℝ // 0 < t}, ((entropicRisk P t.1 X - t.1⁻¹ * Real.log α : ℝ) : EReal)
      else ⊤ := by rfl

/-- Outside the confidence domain `0 < α ∧ α ≤ 1`, `evarRisk` evaluates to `⊤`. -/
theorem evarRisk_of_not_mem_Ioc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {α : ℝ}
    (hα : ¬ (0 < α ∧ α ≤ 1)) (X : Ω → ℝ) : evarRisk P α X = ⊤ := by
  rw [evarRisk_def, ite_eq_right hα]

/-- Variational `entropicRisk` formula for `evarRisk` on `0 < α ≤ 1`. -/
theorem evarRisk_eq_iInf_entropicRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (X : Ω → ℝ) :
    evarRisk P α X =
      ⨅ t : {t : ℝ // 0 < t}, ((entropicRisk P t.1 X - t.1⁻¹ * Real.log α : ℝ) : EReal) := by
  rw [evarRisk_def, ite_eq_left ⟨hα0, hα1⟩]

/-- Variational exponential-moment formula for `evarRisk` on `0 < α ≤ 1`. -/
theorem evarRisk_eq_iInf_mgf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (X : Ω → ℝ) :
    evarRisk P α X =
      ⨅ t : {t : ℝ // 0 < t},
        (((t.1⁻¹ * (Real.log (∫ ω, Real.exp (t.1 * X ω) ∂P) - Real.log α) : ℝ) : EReal)) := by
  rw [evarRisk_eq_iInf_entropicRisk P hα0 hα1 X]
  refine iInf_congr fun t ↦ ?_
  rw [entropicRisk_apply, EReal.coe_eq_coe_iff]
  ring

/-- Every loss with finite positive and negative unit exponential moments belongs to the
KL-divergence Orlicz space `MemDivOrlicz P klGen X`. -/
theorem memDivOrlicz_klGen_of_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hm : AEStronglyMeasurable X P)
    (hpos : Integrable (fun ω ↦ Real.exp (X ω)) P)
    (hneg : Integrable (fun ω ↦ Real.exp (-X ω)) P) :
    MemDivOrlicz P klGen X := by
  rw [memDivOrlicz_iff]
  refine ⟨hm, 1, zero_lt_one, ae_of_all _ fun ω ↦ by simp [divConjugate_klGen], ?_⟩
  have heq : (fun ω ↦ (divConjugate klGen (1 * |X ω|)).toReal) =
      fun ω ↦ Real.exp (-1) * Real.exp |X ω| := by
    ext ω
    rw [divConjugate_klGen, EReal.toReal_coe, one_mul, sub_eq_neg_add, Real.exp_add]
  rw [heq]
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-1) * Real.exp |x|) := by fun_prop
  have hm_dom : AEStronglyMeasurable (fun ω ↦ Real.exp (-1) * Real.exp |X ω|) P :=
    hcont.comp_aestronglyMeasurable hm
  refine ((hpos.add hneg).const_mul (Real.exp (-1))).mono' hm_dom (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rcases abs_choice (X ω) with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (Real.exp_pos _).le
  · exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Exact equality between `klGen` and the canonical convex extension `fDivExtension` of
`t ↦ t * Real.log t`. -/
theorem klGen_eq_fDivExtension :
    klGen = fDivExtension (fun t ↦ t * Real.log t) := by
  funext z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [klGen_apply, ite_eq_left hz, fDivExtension_of_neg _ hz]
  · rw [klGen_apply, ite_eq_right (lt_irrefl _), zero_mul, EReal.coe_zero, fDivExtension_zero]
    rw [fDivAtZero_def]
    have hcont : ContinuousAt (fun t : ℝ ↦ ((t * Real.log t : ℝ) : EReal)) 0 :=
      (continuous_coe_real_ereal.comp Real.continuous_mul_log).continuousAt
    have htend :
        Tendsto (fun t : ℝ ↦ ((t * Real.log t : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (0 : EReal)) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact htend.limUnder_eq.symm
  · rw [klGen_apply, ite_eq_right hz.not_gt, fDivExtension_of_pos _ hz]

/-- Exact identification of `evarRisk P α X` with `fDivRisk P klGen (-Real.log α) X` for
$\alpha \in (0, 1]$ and any integrable loss $X$ having finite positive exponential moments
$\mathbb{E}_P[e^{s X}] < \infty$ for all $s > 0$ (including unbounded losses). -/
theorem evarRisk_eq_fDivRisk_klGen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {X : Ω → ℝ}
    (hX_int : Integrable X P)
    (hmgf : ∀ s : ℝ, 0 < s → Integrable (fun ω ↦ Real.exp (s * X ω)) P) :
    evarRisk P α X = fDivRisk P klGen (-Real.log α) X := by
  have hexp_pos : ∀ s : ℝ, 0 < s → 0 < ∫ ω, Real.exp (s * X ω) ∂P := fun s hs ↦
    integral_exp_pos (hmgf s hs)
  refine le_antisymm ?_ ?_
  · rw [evarRisk_eq_iInf_mgf P hα0 hα1 X, fDivRisk_def, le_iInf₂_iff]
    intro ⟨t, ht⟩ μ
    have htinv : 0 < t⁻¹ := inv_pos.mpr ht
    have hψ_top : ∀ᵐ ω ∂P, divConjugate klGen (X ω / t - μ) ≠ ⊤ :=
      ae_of_all _ fun ω ↦ by simp [divConjugate_klGen]
    have hψ_int : Integrable (fun ω ↦ (divConjugate klGen (X ω / t - μ)).toReal) P := by
      have heq : (fun ω ↦ (divConjugate klGen (X ω / t - μ)).toReal) =
          fun ω ↦ Real.exp (-μ - 1) * Real.exp (t⁻¹ * X ω) := by
        ext ω; rw [divConjugate_klGen, EReal.toReal_coe, ← Real.exp_add]; congr 1; ring
      rw [heq]; exact (hmgf t⁻¹ htinv).const_mul _
    rw [fDivRiskObj_eq_mul_add_integral (by simp [klGen_apply]) (-Real.log α) hX_int ht μ
      hψ_top hψ_int]
    have hint_eq : ∫ ω, (divConjugate klGen (X ω / t - μ)).toReal ∂P =
        Real.exp (-μ - 1) * ∫ ω, Real.exp (t⁻¹ * X ω) ∂P := by
      have heq : (fun ω ↦ (divConjugate klGen (X ω / t - μ)).toReal) =
          fun ω ↦ Real.exp (-μ - 1) * Real.exp (t⁻¹ * X ω) := by
        ext ω; rw [divConjugate_klGen, EReal.toReal_coe, ← Real.exp_add]; congr 1; ring
      rw [heq, integral_const_mul]
    rw [hint_eq]
    set s : {s : ℝ // 0 < s} := ⟨t⁻¹, htinv⟩
    refine iInf_le_of_le s ?_
    rw [EReal.coe_le_coe_iff]
    set I := ∫ ω, Real.exp (t⁻¹ * X ω) ∂P
    have hI : 0 < I := hexp_pos t⁻¹ htinv
    have hlog := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos (-μ - 1)) hI)
    rw [Real.log_mul (Real.exp_pos _).ne' hI.ne', Real.log_exp] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog ht.le
    simp only [s, inv_inv]
    linarith
  · rw [evarRisk_eq_iInf_mgf P hα0 hα1 X, le_iInf_iff]
    intro ⟨s, hs⟩
    set t := s⁻¹
    have ht : 0 < t := inv_pos.mpr hs
    set I := ∫ ω, Real.exp (s * X ω) ∂P
    have hI : 0 < I := hexp_pos s hs
    set μ := Real.log I - 1
    have hψ_top : ∀ᵐ ω ∂P, divConjugate klGen (X ω / t - μ) ≠ ⊤ :=
      ae_of_all _ fun ω ↦ by simp [divConjugate_klGen]
    have hheq : (fun ω ↦ (divConjugate klGen (X ω / t - μ)).toReal) =
        fun ω ↦ I⁻¹ * Real.exp (s * X ω) := by
      ext ω
      rw [divConjugate_klGen, EReal.toReal_coe]
      dsimp [t, μ]
      have : X ω / s⁻¹ - (Real.log I - 1) - 1 = -Real.log I + s * X ω := by
        rw [div_inv_eq_mul]; ring
      rw [this, Real.exp_add, Real.exp_neg, Real.exp_log hI]
    have hψ_int : Integrable (fun ω ↦ (divConjugate klGen (X ω / t - μ)).toReal) P := by
      rw [hheq]; exact (hmgf s hs).const_mul _
    refine (fDivRisk_le_obj P klGen (-Real.log α) X ht μ).trans ?_
    rw [fDivRiskObj_eq_mul_add_integral (by simp [klGen_apply]) (-Real.log α) hX_int ht μ
      hψ_top hψ_int, EReal.coe_le_coe_iff, hheq, integral_const_mul,
      show ∫ ω, Real.exp (s * X ω) ∂P = I from rfl, inv_mul_cancel₀ hI.ne']
    dsimp [t, μ]
    linarith

/-- **KL Distributionally Robust Representation `\eqref{EVaR}`**: for $\alpha \in (0, 1]$ and any
measurable loss $X$ having finite exponential moments $\mathbb{E}_P[e^{s X}] < \infty$ for all
$s \in \mathbb{R}$,
$\mathrm{EVaR}_{1-\alpha}(X) = \sup_{Q : D_{\mathrm{KL}}(Q \| P) \le -\ln \alpha}
\mathbb{E}_Q[X]$. -/
theorem evarRisk_eq_iSup_klDiv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {X : Ω → ℝ}
    (hm : AEStronglyMeasurable X P)
    (hmgf : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * X ω)) P) :
    evarRisk P α X =
      ⨆ (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
        (_ : InformationTheory.klDiv Q P ≤ ENNReal.ofReal (-Real.log α)),
        ((∫ ω, X ω ∂Q : ℝ) : EReal) := by
  have hOrlicz : MemDivOrlicz P klGen X :=
    memDivOrlicz_klGen_of_mgf hm (by simpa only [one_mul] using hmgf 1)
      (by simpa only [neg_one_mul] using hmgf (-1))
  have hX_int : Integrable X P := hOrlicz.integrable (by simp [klGen_apply])
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ t * Real.log t) :=
    Real.convexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have hf1 : (1 : ℝ) * Real.log 1 = 0 := by simp
  have hδ : 0 ≤ -Real.log α := neg_nonneg.mpr (Real.log_nonpos hα0.le hα1)
  rw [evarRisk_eq_fDivRisk_klGen P hα0 hα1 hX_int (fun s _ ↦ hmgf s), klGen_eq_fDivExtension,
    fDivRisk_eq_iSup_fDiv_le hconv hf1 hδ (klGen_eq_fDivExtension ▸ hOrlicz)]
  simp_rw [fDiv_mul_log]

/-- Bounded-loss convenience corollary for `\eqref{EVaR}`: every bounded measurable loss satisfies
$\mathrm{EVaR}_{1-\alpha}(X) = \sup_{Q : D_{\mathrm{KL}}(Q \| P) \le -\ln \alpha}
\mathbb{E}_Q[X]$ for $\alpha \in (0, 1]$. -/
theorem evarRisk_eq_iSup_klDiv_of_bdd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) :
    evarRisk P α X =
      ⨆ (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
        (_ : InformationTheory.klDiv Q P ≤ ENNReal.ofReal (-Real.log α)),
        ((∫ ω, X ω ∂Q : ℝ) : EReal) := by
  rcases hX_bdd with ⟨M, hM⟩
  refine evarRisk_eq_iSup_klDiv P hα0 hα1 hX_meas.aestronglyMeasurable fun s ↦ ?_
  refine Integrable.of_bound (by fun_prop) (Real.exp (|s| * M)) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM ω) (abs_nonneg s)))

/-! ### Section 2 L172: Analytical Gaussian and Uniform EVaR Formulas -/

/-- **Analytical Gaussian EVaR Formula**: if $X \sim \mathcal{N}(\mu, \sigma^2)$ under $P$
(`HasLaw X (gaussianReal μ ⟨σ^2, sq_nonneg σ⟩) P`) with $\sigma \ge 0$ and $\alpha \in (0, 1]$,
then $\mathrm{EVaR}_{1-\alpha}(X) = \mu + \sigma \sqrt{-2 \ln \alpha}$. -/
theorem evarRisk_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ α : ℝ} (hσ : 0 ≤ σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    evarRisk P α X = ((μ + σ * Real.sqrt (-2 * Real.log α) : ℝ) : EReal) := by
  have hmgf (t : ℝ) : ∫ ω, Real.exp (t * X ω) ∂P = Real.exp (μ * t + σ ^ 2 * t ^ 2 / 2) := by
    have h := ProbabilityTheory.mgf_gaussianReal hX t
    rw [ProbabilityTheory.mgf] at h
    exact h
  have hlog_nonpos : Real.log α ≤ 0 := Real.log_nonpos hα0.le hα1
  have h2log_nn : 0 ≤ -2 * Real.log α := by linarith
  rw [evarRisk_eq_iInf_mgf P hα0 hα1 X]
  refine le_antisymm ?_ ?_
  · rcases hσ.eq_or_lt with rfl | hσ_pos
    · rw [zero_mul, add_zero]
      refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
      rcases eq_or_ne c ⊤ with rfl | hc_top
      · exact le_top
      · have hc_bot : c ≠ ⊥ := (lt_of_le_of_lt bot_le hc).ne'
        set b := c.toReal
        have hb_eq : (b : EReal) = c := EReal.coe_toReal hc_top hc_bot
        rw [← hb_eq, EReal.coe_lt_coe_iff] at hc
        set ε := b - μ
        have hε : 0 < ε := sub_pos.mpr hc
        set tVal := max 1 ((-Real.log α + 1) / ε)
        have ht_pos : 0 < tVal := by positivity
        refine (iInf_le _ ⟨tVal, ht_pos⟩).trans ?_
        rw [hmgf tVal, Real.log_exp, ← hb_eq, EReal.coe_le_coe_iff]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
          add_zero]
        have h1 : tVal⁻¹ * (μ * tVal - Real.log α) = μ + (-Real.log α) / tVal := by
          field_simp [ht_pos.ne']; ring
        rw [h1]
        have ht_ge : (-Real.log α + 1) / ε ≤ tVal := le_max_right _ _
        have hm := mul_le_mul_of_nonneg_left ht_ge hε.le
        rw [mul_div_cancel₀ _ hε.ne'] at hm
        have hdiv_lt : (-Real.log α) / tVal < ε :=
          (div_lt_iff₀ ht_pos).mpr (by linarith)
        dsimp [ε] at hdiv_lt; linarith
    · rcases hα1.eq_or_lt with rfl | hα_lt1
      · simp only [Real.log_one, mul_zero, Real.sqrt_zero, add_zero, sub_zero]
        refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
        rcases eq_or_ne c ⊤ with rfl | hc_top
        · exact le_top
        · have hc_bot : c ≠ ⊥ := (lt_of_le_of_lt bot_le hc).ne'
          set b := c.toReal
          have hb_eq : (b : EReal) = c := EReal.coe_toReal hc_top hc_bot
          rw [← hb_eq, EReal.coe_lt_coe_iff] at hc
          set ε := b - μ
          have hε : 0 < ε := sub_pos.mpr hc
          set tVal := ε / σ ^ 2
          have ht_pos : 0 < tVal := div_pos hε (sq_pos_of_pos hσ_pos)
          refine (iInf_le _ ⟨tVal, ht_pos⟩).trans ?_
          rw [hmgf tVal, Real.log_exp, ← hb_eq, EReal.coe_le_coe_iff]
          have hval : tVal⁻¹ * (μ * tVal + σ ^ 2 * tVal ^ 2 / 2) = μ + ε / 2 := by
            dsimp [tVal]; field_simp [ht_pos.ne', hσ_pos.ne']
          rw [hval]; dsimp [ε]; linarith
      · have hlog_neg : Real.log α < 0 := Real.log_neg hα0 hα_lt1
        have hroot_pos : 0 < Real.sqrt (-2 * Real.log α) := Real.sqrt_pos.mpr (by linarith)
        set tStar := Real.sqrt (-2 * Real.log α) / σ
        have ht_pos : 0 < tStar := div_pos hroot_pos hσ_pos
        refine (iInf_le _ ⟨tStar, ht_pos⟩).trans_eq ?_
        rw [hmgf tStar, Real.log_exp]
        congr 1
        set R := Real.sqrt (-2 * Real.log α)
        have hsq : R ^ 2 = -2 * Real.log α := Real.sq_sqrt h2log_nn
        dsimp [tStar]
        change (R / σ)⁻¹ * (μ * (R / σ) + σ ^ 2 * (R / σ) ^ 2 / 2 - Real.log α) = μ + σ * R
        field_simp [hroot_pos.ne', hσ_pos.ne']
        nlinarith [hsq]
  · rw [le_iInf_iff]
    intro ⟨t, ht⟩
    rw [hmgf t, Real.log_exp, EReal.coe_le_coe_iff]
    have hexpand : t⁻¹ * (μ * t + σ ^ 2 * t ^ 2 / 2 - Real.log α) =
        μ + (σ ^ 2 * t / 2 + (-Real.log α) / t) := by
      field_simp [ht.ne']; ring
    rw [hexpand]
    set R := Real.sqrt (-2 * Real.log α)
    have hsq : R ^ 2 = -2 * Real.log α := Real.sq_sqrt h2log_nn
    have hdiff : σ ^ 2 * t / 2 + (-Real.log α) / t - σ * R = (σ * t - R) ^ 2 / (2 * t) := by
      field_simp [ht.ne']; nlinarith [hsq]
    have hnn : 0 ≤ (σ * t - R) ^ 2 / (2 * t) := div_nonneg (sq_nonneg _) (by positivity)
    linarith

private lemma exp_sub_neg_exp_ge_two_mul {u : ℝ} (hu : 0 ≤ u) :
    2 * u ≤ Real.exp u - Real.exp (-u) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  have hderiv : ∀ x : ℝ, HasDerivAt g (Real.exp x + Real.exp (-x) - 2) x := fun x ↦ by
    have h1 := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      HasDerivAt.comp x (Real.hasDerivAt_exp (-x)) (hasDerivAt_neg x)
    have h3 : HasDerivAt (fun y : ℝ ↦ 2 * y) (2 * 1) x :=
      (hasDerivAt_id x).const_mul (2 : ℝ)
    convert (h1.sub h2).sub h3 using 1; ring
  have hmono : Monotone g := monotone_of_deriv_nonneg (fun x ↦ (hderiv x).differentiableAt)
    fun x ↦ by
      rw [(hderiv x).deriv]
      have hid : Real.exp x + Real.exp (-x) - 2 = (Real.exp x - 1) ^ 2 * Real.exp (-x) := by
        have hm : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
        calc Real.exp x + Real.exp (-x) - 2
            = Real.exp x * 1 - 2 * 1 + Real.exp (-x) := by ring
          _ = Real.exp x * (Real.exp x * Real.exp (-x)) - 2 * (Real.exp x * Real.exp (-x)) +
                Real.exp (-x) := by rw [hm]
          _ = (Real.exp x - 1) ^ 2 * Real.exp (-x) := by ring
      rw [hid]
      exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have h0 : g 0 ≤ g u := hmono hu
  dsimp [g] at h0
  simp only [neg_zero, Real.exp_zero, sub_self, mul_zero] at h0
  linarith

private lemma exp_sub_one_div_pos {s : ℝ} (hs : 0 < s) : 0 < (Real.exp s - 1) / s :=
  div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)) hs

private lemma half_mul_le_log_exp_sub_one_div {s : ℝ} (hs : 0 < s) :
    s / 2 ≤ Real.log ((Real.exp s - 1) / s) := by
  have hsinh := exp_sub_neg_exp_ge_two_mul (by positivity : 0 ≤ s / 2)
  have hmul : s * Real.exp (s / 2) ≤ Real.exp s - 1 := by
    have hm := mul_le_mul_of_nonneg_right hsinh (Real.exp_pos (s / 2)).le
    have h1 : Real.exp (s / 2) * Real.exp (s / 2) = Real.exp s := by
      rw [← Real.exp_add, add_halves]
    have h2 : Real.exp (-(s / 2)) * Real.exp (s / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  have hdiv : Real.exp (s / 2) ≤ (Real.exp s - 1) / s := (le_div_iff₀ hs).mpr (by linarith)
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hdiv

/-- **Analytic Uniform EVaR Formula**: if $X \sim \mathrm{Uniform}(a, b)$ (`a < b`) under $P$,
then for every $\alpha \in (0, 1]$,
$\mathrm{EVaR}_{1-\alpha}(X) = \inf_{s > 0} \bigl(a + (b - a)\,s^{-1}
(\ln\frac{e^s - 1}{s} - \ln\alpha)\bigr)$, agreeing with `a + (b - a) * evarRisk (uniformMeasure
0 1) α id`. -/
theorem evarRisk_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b α : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hX : HasLaw X (TauCeti.Probability.uniformMeasure a b) P) :
    evarRisk P α X =
      ⨅ s : {s : ℝ // 0 < s},
        (((a + (b - a) * (s.1⁻¹ * (Real.log ((Real.exp s.1 - 1) / s.1) - Real.log α)) :
          ℝ) : EReal)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmgf_eq (t : ℝ) (ht : t ≠ 0) :
      ∫ ω, Real.exp (t * X ω) ∂P =
        (Real.exp (t * b) - Real.exp (t * a)) / ((b - a) * t) := by
    have hcont : Continuous (fun x : ℝ ↦ Real.exp (t * x)) := by fun_prop
    have heq : ∫ ω, Real.exp (t * X ω) ∂P =
        ∫ x, Real.exp (t * x) ∂(P.map X) :=
      (integral_map hX.aemeasurable hcont.aestronglyMeasurable).symm
    rw [heq, hX.map_eq]
    simpa only [ProbabilityTheory.mgf, id_eq] using
      TauCeti.Probability.mgf_id_uniformMeasure hab ht
  have hterm (s : ℝ) (hs : 0 < s) :
      ((s / (b - a))⁻¹ * (Real.log (∫ ω, Real.exp ((s / (b - a)) * X ω) ∂P) - Real.log α)) =
        a + (b - a) * (s⁻¹ * (Real.log ((Real.exp s - 1) / s) - Real.log α)) := by
    have ht_pos : 0 < s / (b - a) := div_pos hs hba
    rw [hmgf_eq (s / (b - a)) ht_pos.ne']
    have hsplit : (Real.exp (s / (b - a) * b) - Real.exp (s / (b - a) * a)) /
        ((b - a) * (s / (b - a))) =
        Real.exp (s / (b - a) * a) * ((Real.exp s - 1) / s) := by
      have hexp : Real.exp (s / (b - a) * b) = Real.exp (s / (b - a) * a) * Real.exp s := by
        rw [← Real.exp_add]; congr 1; field_simp [hba.ne']; ring
      rw [hexp, mul_div_cancel₀ _ hba.ne']
      ring
    rw [hsplit, Real.log_mul (Real.exp_pos _).ne' (exp_sub_one_div_pos hs).ne', Real.log_exp]
    field_simp [hs.ne', hba.ne']
    ring
  rw [evarRisk_eq_iInf_mgf P hα0 hα1 X]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun s ↦ ?_
    refine (iInf_le _ ⟨s.1 / (b - a), div_pos s.2 hba⟩).trans_eq ?_
    rw [hterm s.1 s.2]
  · refine le_iInf fun t ↦ ?_
    refine (iInf_le _ (⟨t.1 * (b - a), mul_pos t.2 hba⟩ : {s : ℝ // 0 < s})).trans_eq ?_
    dsimp only
    rw [EReal.coe_eq_coe_iff]
    have heq := (hterm (t.1 * (b - a)) (mul_pos t.2 hba)).symm
    rwa [mul_div_cancel_right₀ _ hba.ne'] at heq

/-- For $X \sim \mathrm{Uniform}(a, b)$ (`a < b`) and $\alpha \in (0, 1]$, `evarRisk P α X` is a
finite real number lying in the interval `[(a + b) / 2, b]`. -/
theorem evarRisk_uniformMeasure_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b α : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hX : HasLaw X (TauCeti.Probability.uniformMeasure a b) P) :
    ∃ r : ℝ, evarRisk P α X = (r : EReal) ∧ r ∈ Set.Icc ((a + b) / 2) b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hlog_np : Real.log α ≤ 0 := Real.log_nonpos hα0.le hα1
  rw [evarRisk_uniformMeasure hab hα0 hα1 hX]
  set S : EReal := ⨅ s : {s : ℝ // 0 < s},
    (((a + (b - a) * (s.1⁻¹ * (Real.log ((Real.exp s.1 - 1) / s.1) - Real.log α)) : ℝ) :
      EReal))
  have hlb : (((a + b) / 2 : ℝ) : EReal) ≤ S := by
    refine le_iInf fun ⟨s, hs⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
    have hlog_ge : s / 2 ≤ Real.log ((Real.exp s - 1) / s) := half_mul_le_log_exp_sub_one_div hs
    have hfrac : 1 / 2 ≤ s⁻¹ * (Real.log ((Real.exp s - 1) / s) - Real.log α) := by
      have hm : s⁻¹ * (s / 2) ≤ s⁻¹ * (Real.log ((Real.exp s - 1) / s) - Real.log α) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hs).le
      rwa [← mul_div_assoc, inv_mul_cancel₀ hs.ne'] at hm
    nlinarith
  have hub : S ≤ (b : EReal) := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    rcases eq_or_ne c ⊤ with rfl | hc_top
    · exact le_top
    · have hc_bot : c ≠ ⊥ := (lt_of_le_of_lt bot_le hc).ne'
      set y := c.toReal
      have hy_eq : (y : EReal) = c := EReal.coe_toReal hc_top hc_bot
      rw [← hy_eq, EReal.coe_lt_coe_iff] at hc
      set ε := y - b
      have hε : 0 < ε := sub_pos.mpr hc
      set s := max 1 (((b - a) * (-Real.log α + 1)) / ε)
      have hs : 0 < s := by positivity
      refine (iInf_le _ ⟨s, hs⟩).trans ?_
      rw [← hy_eq, EReal.coe_le_coe_iff]
      have hexp_le : (Real.exp s - 1) / s ≤ Real.exp s := by
        have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
        have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos s).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
        exact (div_le_iff₀ hs).mpr (by linarith)
      have hlog_le : Real.log ((Real.exp s - 1) / s) ≤ s := by
        simpa only [Real.log_exp] using Real.log_le_log (exp_sub_one_div_pos hs) hexp_le
      have hfrac : s⁻¹ * (Real.log ((Real.exp s - 1) / s) - Real.log α) ≤
          1 + (-Real.log α) / s := by
        calc s⁻¹ * (Real.log ((Real.exp s - 1) / s) - Real.log α)
            ≤ s⁻¹ * (s - Real.log α) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hs).le
          _ = 1 + (-Real.log α) / s := by field_simp [hs.ne']; ring
      have hs_ge : ((b - a) * (-Real.log α + 1)) / ε ≤ s := le_max_right _ _
      have hm := mul_le_mul_of_nonneg_left hs_ge hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at hm
      have hdiv_lt : (b - a) * ((-Real.log α) / s) < ε := by
        have hnum_lt : (b - a) * (-Real.log α) < ε * s := by nlinarith
        calc (b - a) * ((-Real.log α) / s) = ((b - a) * (-Real.log α)) / s := by ring
          _ < ε := (div_lt_iff₀ hs).mpr hnum_lt
      nlinarith
  have hS_bot : S ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _) hlb).ne'
  have hS_top : S ≠ ⊤ := (lt_of_le_of_lt hub (EReal.coe_lt_top _)).ne
  refine ⟨S.toReal, (EReal.coe_toReal hS_top hS_bot).symm, ?_, ?_⟩
  · rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hS_top hS_bot]
  · rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hS_top hS_bot]

/-- At the risk-neutral confidence boundary $\alpha = 1$, EVaR of $X \sim \mathrm{Uniform}(a, b)$
(`a < b`) equals the uniform mean `(a + b) / 2`. -/
theorem evarRisk_uniformMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} (hab : a < b)
    (hX : HasLaw X (TauCeti.Probability.uniformMeasure a b) P) :
    evarRisk P 1 X = (((a + b) / 2 : ℝ) : EReal) := by
  obtain ⟨r, hr_eq, hr_mem⟩ := evarRisk_uniformMeasure_mem_Icc hab zero_lt_one le_rfl hX
  rw [hr_eq, EReal.coe_eq_coe_iff]
  refine le_antisymm ?_ hr_mem.1
  have hba : 0 < b - a := sub_pos.mpr hab
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set s := min (1 : ℝ) (ε / (2 * (b - a)))
  have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hε (by positivity))
  have hs_le1 : s ≤ 1 := min_le_left _ _
  have hbnd := Real.exp_bound' hs_pos.le hs_le1 (n := 3) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    at hbnd
  norm_num [Nat.factorial] at hbnd
  have hs3 : s ^ 3 * (4 / 18 : ℝ) ≤ s ^ 3 := by
    have : 0 ≤ s ^ 3 := pow_nonneg hs_pos.le 3
    linarith
  have hexp_ub : (Real.exp s - 1) / s ≤ Real.exp (s / 2 + s ^ 2) := by
    have h1 : (Real.exp s - 1) / s ≤ 1 + s / 2 + s ^ 2 := by
      rw [div_le_iff₀ hs_pos]; nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp (s / 2 + s ^ 2)])
  have hlog_ub : s⁻¹ * Real.log ((Real.exp s - 1) / s) ≤ 1 / 2 + s := by
    have hlog := Real.log_le_log (exp_sub_one_div_pos hs_pos) hexp_ub
    rw [Real.log_exp] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hs_pos).le
    calc s⁻¹ * Real.log ((Real.exp s - 1) / s) ≤ s⁻¹ * (s / 2 + s ^ 2) := hm
      _ = 1 / 2 + s := by field_simp [hs_pos.ne']
  have hle_iInf : (r : EReal) ≤
      (((a + (b - a) * (s⁻¹ * (Real.log ((Real.exp s - 1) / s) - Real.log 1)) : ℝ) : EReal)) := by
    rw [← hr_eq, evarRisk_uniformMeasure hab zero_lt_one le_rfl hX]
    exact iInf_le _ (⟨s, hs_pos⟩ : {u : ℝ // 0 < u})
  rw [EReal.coe_le_coe_iff, Real.log_one, sub_zero] at hle_iInf
  have hs_eps : (b - a) * s ≤ ε / 2 := by
    have hs_min : s ≤ ε / (2 * (b - a)) := min_le_right _ _
    have hm := mul_le_mul_of_nonneg_left hs_min hba.le
    calc (b - a) * s ≤ (b - a) * (ε / (2 * (b - a))) := hm
      _ = ε / 2 := by field_simp [hba.ne']
  nlinarith

/-! ### Section 2 Recalls: Coherence, Radius Scaling, Duality, Attainment, and Kusuoka Form -/

/-- Section 2 Fenchel--Young inequality $x y \le \phi(x) + \psi(y)$ (`main_revised.tex` L73). -/
theorem fenchelYoung_divConjugate {φ : ℝ → EReal} {x y : ℝ} (hx : φ x ≠ ⊥)
    (hy : divConjugate φ y ≠ ⊥) : ((x * y : ℝ) : EReal) ≤ φ x + divConjugate φ y :=
  mul_le_add_divConjugate hx hy

/-- Section 2 expectation lower bound $\mathbb{E}[X] \le \rho_{\phi,\delta}(X)$ (`main_revised.tex`
L81). -/
theorem integral_le_fDivRisk_paper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (φ : ℝ → EReal) {δ : ℝ} (hδ : 0 ≤ δ) {X : Ω → ℝ} (hX : Integrable X P) :
    ((∫ ω, X ω ∂P : ℝ) : EReal) ≤ fDivRisk P φ δ X :=
  integral_le_fDivRisk P φ hδ hX

/-- Section 2 linear generator shift invariance $\rho_{\tilde{\phi},\delta}(X) =
\rho_{\phi,\delta}(X)$ (`main_revised.tex` L81). -/
theorem fDivRisk_add_linear_invariant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (φ : ℝ → EReal) (C δ : ℝ) (X : Ω → ℝ) :
    fDivRisk P (fun z ↦ φ z + ((C * (z - 1) : ℝ) : EReal)) δ X = fDivRisk P φ δ X :=
  fDivRisk_add_linear_eq P φ C δ X

/-- Section 2 Artzner--Delbaen--Eber--Heath coherence on bounded continuous losses
(`main_revised.tex` L144--L154). -/
theorem fDivRisk_coherent_bcf {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsCoherentRiskMeasure (BoundedContinuousFunction.const Ω (1 : ℝ)) (bcfFDivRisk P φ δ) :=
  isCoherentRiskMeasure_bcfFDivRisk hconv hlsc hbot hneg h1 hδ

/-- Section 2 coherence on $L^\infty(P)$ (`main_revised.tex` L144--L154). -/
theorem fDivRisk_coherent_lInfty {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsCoherentRiskMeasure (Lp.const ∞ P (1 : ℝ)) (lInftyFDivRisk P φ δ) :=
  isCoherentRiskMeasure_lInftyFDivRisk hconv hlsc hbot hneg h1 hδ

/-- Section 2 confidence-radius monotonicity $\rho_{\phi,\delta_1}(X) \le \rho_{\phi,\delta_2}(X)$
(`main_revised.tex` L154--L155). -/
theorem fDivRisk_mono_delta_paper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (φ : ℝ → EReal) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (X : Ω → ℝ) :
    fDivRisk P φ δ₁ X ≤ fDivRisk P φ δ₂ X :=
  fDivRisk_mono_delta P φ hδ X

/-- Section 2 confidence-radius scaling bound $\rho_{\phi,\delta_2}(X) \le \frac{\delta_2}{\delta_1}
\rho_{\phi,\delta_1}(X)$ for $X \ge 0$ (`main_revised.tex` L156). -/
theorem fDivRisk_le_div_mul_of_nonneg_paper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (φ : ℝ → EReal) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) {X : Ω → ℝ}
    (hX_int : Integrable X P) (hX : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    fDivRisk P φ δ₂ X ≤ ((δ₂ / δ₁ : ℝ) : EReal) * fDivRisk P φ δ₁ X :=
  fDivRisk_le_div_mul_of_nonneg P φ hδ₁ hδ hX_int hX

/-- Section 2 dual representation `\eqref{f_risk_dual}` on Orlicz space $L^\psi(P)$
(`main_revised.tex` L160). -/
theorem fDivRisk_dual_orlicz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0)
    (hor : (∃ z₁ < 1, φ z₁ ≠ ⊤) ∨ (∀ z > 1, φ z = ⊤))
    {δ : ℝ} (hδ : 0 ≤ δ) {X : Ω → ℝ} (hX : MemDivOrlicz P φ X) :
    fDivRisk P φ δ X =
      ⨆ Z ∈ fDivDensityBall P φ δ, ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal) :=
  fDivRisk_eq_iSup_density_of_memDivOrlicz hconv hlsc hbot hneg h1 hor hδ hX

/-- Section 2 measure-ball dual representation `\eqref{f_risk_dual2}` (`main_revised.tex` L165). -/
theorem fDivRisk_dual_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) {X : Ω → ℝ} (hX : MemDivOrlicz P (fDivExtension f) X) :
    fDivRisk P (fDivExtension f) δ X =
      ⨆ (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
        (_ : InformationTheory.fDiv f Q P ≤ ENNReal.ofReal δ),
        ((∫ ω, X ω ∂Q : ℝ) : EReal) :=
  fDivRisk_eq_iSup_fDiv_le hf hf1 hδ hX

/-- Section 2 primal attainment under $\mathbb{P}(X = \mathrm{ess\,sup}\,X) < 1 - \bar{\alpha}$
(`main_revised.tex` L168). -/
theorem fDivRisk_primal_attainment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) (hfin_pos : ∀ z > 0, φ z ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) {X : Ω → ℝ} (hX : Integrable X P) {M : ℝ}
    (hM_ub : ∀ᵐ ω ∂P, X ω ≤ M)
    (hM_supp : ∀ ε > 0, 0 < P {ω | M - ε < X ω})
    (hpM : P.real {ω | M ≤ X ω} < 1 - maxDualThreshold φ δ) :
    ∃ tStar μStar : ℝ, 0 < tStar ∧
      IsMinOn (fun p : ℝ × ℝ ↦ fDivRiskObj P φ δ X p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)
        (tStar, μStar) ∧
      fDivRisk P φ δ X = fDivRiskObj P φ δ X tStar μStar :=
  exists_isMin_fDivRiskObj_of_prob_essSup_lt hconv hlsc hbot hneg h1 hfin_pos hδ hX hM_ub hM_supp
    hpM

/-- Section 2 Kusuoka / spectral representation `\eqref{kusuoka}` (`main_revised.tex` L176). -/
theorem fDivRisk_kusuoka_spectral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0)
    (hor : (∃ z₁ < 1, φ z₁ ≠ ⊤) ∨ (∀ z > 1, φ z = ⊤))
    {δ : ℝ} (hδ : 0 ≤ δ) {X : Ω → ℝ} (hX : MemDivOrlicz P φ X) :
    fDivRisk P φ δ X =
      ⨆ σ ∈ spectralBall φ δ, ((spectralRiskMeasure σ (P.map X) : ℝ) : EReal) :=
  fDivRisk_eq_iSup_spectralRiskMeasure hconv hlsc hbot hneg h1 hor hδ hX

/-- Section 2 $\mathrm{CVaR}_\alpha(X) \le \rho_{\phi,\delta}(X)$ domination bound
(`main_revised.tex` L182). -/
theorem cvar_le_fDivRisk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → EReal} (h1 : φ 1 = 0) (hbot : ∀ z, φ z ≠ ⊥)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {δ : ℝ}
    (hcond : (α : EReal) * φ 0 + ((1 - α : ℝ) : EReal) * φ (1 - α)⁻¹ ≤ (δ : EReal))
    {X : Ω → ℝ} (hX : Integrable X P) :
    ((rvExpectedShortfall P α X : ℝ) : EReal) ≤ fDivRisk P φ δ X :=
  rvExpectedShortfall_le_fDivRisk h1 hbot hα hcond hX

end Papers.arxiv_2302_00452
