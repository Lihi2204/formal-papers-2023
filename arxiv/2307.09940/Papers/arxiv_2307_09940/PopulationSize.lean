module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Does genetic diversity help survival?", arXiv:2307.09940,
   https://arxiv.org/abs/2307.09940. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09940.Model
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Population Size Dichotomy and Uniform Logarithmic Growth

This module formalizes Section 2 and Section 2.1 of Fontes, Machado, and Schinazi,
*Does genetic diversity help survival?* (`arXiv:2307.09940`,
`main.tex`).

For the population model with death probabilities $c_k \stackrel{\mathrm{i.i.d.}}{\sim} \mu$ on
$(0, 1)$ and conditional survival times $G_k \mid c_k \sim \mathrm{Geom}_1(c_k)$, we establish:
1. Survival tail probabilities $\mathbb{P}(G_k \ge k) = \mathbb{E}[(1 - C)^{k - 1}]$ and the
   exact expected dual population size $\mathbb{E}[|\tilde{A}_n|] = 1 + \mathbb{E}[(1 - (1 - C)^n)
   / C]$, converging by monotone convergence to $1 + \mathbb{E}[1 / C]$.
2. **Theorem 1** (`main.tex` lines 71–75):
   - When $\mathbb{E}[1 / C] < +\infty$ (`Integrable (fun x : ℝ ↦ 1 / x) μ`), $(|\tilde{A}_n|)$
     converges almost surely to an $\mathbb{N}$-valued limit $M$, and $(|A_n|)$ converges in
     distribution to $M$ (`tendstoInDistribution_aliveSet_card_of_integrable_inv`).
   - When $\mathbb{E}[1 / C] = +\infty$ (`¬ Integrable (fun x : ℝ ↦ 1 / x) μ`), the Second
     Borel–Cantelli lemma implies $|\tilde{A}_n| \to +\infty$ almost surely
     (`ae_tendsto_reversedAliveSet_card_atTop`), so $|A_n| \to +\infty$ in probability
     (`tendsto_probReal_aliveSet_card_le_zero`,
     `tendstoInMeasure_aliveSet_card_atTop_of_not_integrable_inv`).
3. **Section 2.1 and Repaired Theorem 2** (`main.tex` lines 110–135):
   - When $C \sim \mathrm{Unif}(0, a)$ for $0 < a < 1$, we prove the exact formula for
     $\mathbb{E}[|A_n|]$ (`integral_aliveSet_card_uniform`), its asymptotic equivalence
     $\mathbb{E}[|A_n|] / ((1 / a) \ln n) \to 1$ (`tendsto_integral_aliveSet_card_div_uniform`),
     the variance bound $\mathrm{Var}(|A_n|) \le \frac{1}{a} \sum_{k=1}^n \frac{1}{k}$
     (`variance_aliveSet_card_uniform_le`), and convergence in probability
     $|A_n| / ((1 / a) \ln n) \to 1$ (`tendstoInMeasure_aliveSet_card_div_uniform`).

## Main declarations

* `Papers.arxiv_2307_09940.prob_le_survival_eq` and `probReal_le_survival_eq`: survival tail
  probabilities $\mathbb{P}(G_k \ge k)$ for $k \ge 1$.
* `Papers.arxiv_2307_09940.lintegral_reversedAliveSet_card` and
  `tendsto_lintegral_reversedAliveSet_card`: exact expectation and monotone limit of
  $|\tilde{A}_n|$.
* `Papers.arxiv_2307_09940.tendstoInDistribution_aliveSet_card_of_integrable_inv`: Theorem 1,
  Part 1 ($\mathbb{E}[1 / C] < +\infty$).
* `Papers.arxiv_2307_09940.ae_tendsto_reversedAliveSet_card_atTop`,
  `tendsto_probReal_aliveSet_card_le_zero`, and
  `tendstoInMeasure_aliveSet_card_atTop_of_not_integrable_inv`: Theorem 1, Part 2
  ($\mathbb{E}[1 / C] = +\infty$).
* `Papers.arxiv_2307_09940.integral_aliveSet_card_uniform`,
  `tendsto_integral_aliveSet_card_div_uniform`, `variance_aliveSet_card_uniform_le`, and
  `tendstoInMeasure_aliveSet_card_div_uniform`: Section 2.1 uniform $(0, a)$ expectation,
  variance bound, and Repaired Theorem 2.

## Source correspondence

* Section 2 (`main.tex` lines 71–105): `prob_le_survival_eq`, `probReal_le_survival_eq`,
  `lintegral_reversedAliveSet_card`, `tendsto_lintegral_reversedAliveSet_card`,
  `tendstoInDistribution_aliveSet_card_of_integrable_inv`,
  `ae_tendsto_reversedAliveSet_card_atTop`, `tendsto_probReal_aliveSet_card_le_zero`,
  `tendstoInMeasure_aliveSet_card_atTop_of_not_integrable_inv`.
* Section 2.1 (`main.tex` lines 110–135): `integral_aliveSet_card_uniform`,
  `tendsto_integral_aliveSet_card_div_uniform`, `variance_aliveSet_card_uniform_le`,
  `tendstoInMeasure_aliveSet_card_div_uniform`.

## Formalization Notes

* In Section 2.1 (`main.tex` lines 122, 127, 133, 134), the source text writes the rescaling
  denominator in Theorem 2 as $a \ln n$ instead of $(1 / a) \ln n$, despite having shown on line
  119 that $\mathbb{E}[|A_n|] \sim \frac{1}{a} \ln n$. For $a \in (0, 1)$,
  $|A_n| / ((1 / a) \ln n) \to 1$ in probability (`tendstoInMeasure_aliveSet_card_div_uniform`),
  so $|A_n| / (a \ln n) \to 1 / a^2 \ne 1$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2307_09940

/-! ### Survival tail probabilities and expectation of dual population size -/

private lemma ae_mem_Ioo_of_measure_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1) :
    ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  change μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0
  rw [prob_compl_eq_one_sub measurableSet_Ioo, hμ, tsub_self]

private lemma nullMeasurableSet_le_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → ℕ} (hG : AEMeasurable G P) (m : ℕ) :
    NullMeasurableSet {ω | m ≤ G ω} P :=
  hG.nullMeasurableSet_preimage (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | m ≤ k})

private lemma prob_le_survival_at_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : Ω → ℝ} {G : Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    {m : ℕ} (hm : 1 ≤ m)
    (hc : HasLaw c μ P)
    (hG : HasCondDistrib G c shiftedGeometricKernel P) :
    P {ω | m ≤ G ω} = ∫⁻ x, ENNReal.ofReal ((1 - x) ^ (m - 1)) ∂μ := by
  have hpair : HasLaw (fun ω ↦ (c ω, G ω)) (μ ⊗ₘ shiftedGeometricKernel) P :=
    hc.prodMk_of_hasCondDistrib hG
  have hset_eq : {q : ℝ × ℕ | m ≤ q.2} = Set.univ ×ˢ {j : ℕ | m ≤ j} := by
    ext ⟨x, j⟩
    simp
  have hmeas : MeasurableSet {q : ℝ × ℕ | m ≤ q.2} :=
    measurableSet_le measurable_const measurable_snd
  have hprob : P {ω | m ≤ G ω} =
      ∫⁻ x, shiftedGeometricKernel x {j : ℕ | m ≤ j} ∂μ := by
    rw [hpair.measure_eq hmeas, hset_eq,
      Measure.compProd_apply_prod MeasurableSet.univ MeasurableSet.of_discrete, setLIntegral_univ]
  rw [hprob]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_of_measure_eq_one hμ] with x hx
  have hIci : {j : ℕ | m ≤ j} = {j : ℕ | (m - 1) + 1 ≤ j} := by
    ext j
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hIci, shiftedGeometricKernel_Ici_succ hx.1 hx.2.le (m - 1)]

private lemma probReal_le_survival_at_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : Ω → ℝ} {G : Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    {m : ℕ} (hm : 1 ≤ m)
    (hc : HasLaw c μ P)
    (hG : HasCondDistrib G c shiftedGeometricKernel P) :
    P.real {ω | m ≤ G ω} = ∫ x, (1 - x) ^ (m - 1) ∂μ := by
  rw [measureReal_def, prob_le_survival_at_eq hμ hm hc hG, ← integral_eq_lintegral_of_nonneg_ae]
  · filter_upwards [ae_mem_Ioo_of_measure_eq_one hμ] with x hx
    exact pow_nonneg (sub_nonneg.mpr hx.2.le) _
  · exact Continuous.aestronglyMeasurable (by fun_prop)

/-- Survival tail probability $\mathbb{P}(G_k \ge k) = \int \mathrm{ofReal}((1 - x)^{k - 1})\,d\mu$
for $k \ge 1$ when $c_k \sim \mu$ is supported on $(0, 1)$ and $G_k \mid c_k$ is
shifted-geometric. -/
theorem prob_le_survival_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    {k : ℕ} (hk : 1 ≤ k)
    (hc : HasLaw (c k) μ P)
    (hG : HasCondDistrib (G k) (c k) shiftedGeometricKernel P) :
    P {ω | k ≤ G k ω} = ∫⁻ x, ENNReal.ofReal ((1 - x) ^ (k - 1)) ∂μ :=
  prob_le_survival_at_eq hμ hk hc hG

/-- Real-valued survival tail probability $\mathbb{P}(G_k \ge k) = \int (1 - x)^{k - 1}\,d\mu$
for $k \ge 1$ when $c_k \sim \mu$ is supported on $(0, 1)$ and $G_k \mid c_k$ is
shifted-geometric. -/
theorem probReal_le_survival_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    {k : ℕ} (hk : 1 ≤ k)
    (hc : HasLaw (c k) μ P)
    (hG : HasCondDistrib (G k) (c k) shiftedGeometricKernel P) :
    P.real {ω | k ≤ G k ω} = ∫ x, (1 - x) ^ (k - 1) ∂μ :=
  probReal_le_survival_at_eq hμ hk hc hG

private lemma lintegral_ite_le_eq_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℕ} (hG : AEMeasurable G P) (k : ℕ) :
    ∫⁻ ω, (if k ≤ G ω then (1 : ℝ≥0∞) else 0) ∂P = P {ω | k ≤ G ω} := by
  have hnull := nullMeasurableSet_le_of_aemeasurable hG k
  have hind : (fun ω ↦ if k ≤ G ω then (1 : ℝ≥0∞) else 0) =
      {ω | k ≤ G ω}.indicator (fun _ ↦ 1) := by
    ext ω
    simp [Set.indicator_apply]
  rw [hind, lintegral_indicator₀ hnull, setLIntegral_one]

/-- Extended non-negative expectation of $|\tilde{A}_n|$:
$\mathbb{E}[|\tilde{A}_n|] = 1 +
\int \mathrm{ofReal}\!\left(\frac{1 - (1 - x)^n}{x}\right)d\mu(x)$. -/
theorem lintegral_reversedAliveSet_card
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hc : ∀ k, HasLaw (c k) μ P)
    (hG : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    (n : ℕ) :
    ∫⁻ ω, ((reversedAliveSet c G n ω).card : ℝ≥0∞) ∂P =
      1 + ∫⁻ x, ENNReal.ofReal ((1 - (1 - x) ^ n) / x) ∂μ := by
  simp_rw [reversedAliveSet_card_eq, Nat.cast_add, Nat.cast_one, Nat.cast_sum, apply_ite Nat.cast,
    Nat.cast_one, Nat.cast_zero]
  rw [lintegral_add_left measurable_const]
  simp only [lintegral_one, measure_univ]
  congr 1
  have hae_meas : ∀ k ∈ Finset.Icc 1 n,
      AEMeasurable (fun ω ↦ if k ≤ G k ω then (1 : ℝ≥0∞) else 0) P := fun k _ ↦ by
    have hnull := nullMeasurableSet_le_of_aemeasurable (hG k).aemeasurable_snd k
    have hind : (fun ω ↦ if k ≤ G k ω then (1 : ℝ≥0∞) else 0) =
        {ω | k ≤ G k ω}.indicator (fun _ ↦ 1) := by
      ext ω
      simp [Set.indicator_apply]
    rw [hind]
    exact aemeasurable_const.indicator₀ hnull
  rw [lintegral_finsetSum' _ hae_meas]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      ∫⁻ ω, (if k ≤ G k ω then (1 : ℝ≥0∞) else 0) ∂P =
        ∫⁻ x, ENNReal.ofReal ((1 - x) ^ (k - 1)) ∂μ := fun k hk ↦ by
    rw [lintegral_ite_le_eq_measure (hG k).aemeasurable_snd k]
    exact prob_le_survival_eq hμ (Finset.mem_Icc.mp hk).1 (hc k) (hG k)
  rw [Finset.sum_congr rfl hterm, ← lintegral_finsetSum _ (fun k _ ↦ by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_of_measure_eq_one hμ] with x hx
  have hnn : ∀ k ∈ Finset.Icc 1 n, 0 ≤ (1 - x) ^ (k - 1) :=
    fun k _ ↦ pow_nonneg (sub_nonneg.mpr hx.2.le) _
  rw [← ENNReal.ofReal_sum_of_nonneg hnn]
  congr 1
  have hIco : Finset.Icc 1 n = Finset.Ico 1 (1 + n) := by
    rw [add_comm, Finset.Ico_add_one_right_eq_Icc]
  rw [hIco, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hsub : ∀ k : ℕ, (1 - x) ^ (1 + k - 1) = (1 - x) ^ k := fun k ↦ by
    congr 1
    omega
  simp_rw [hsub]
  rw [geom_sum_eq (by linarith [hx.1] : (1 - x) ≠ 1) n]
  ring

/-- Monotone convergence of $\mathbb{E}[|\tilde{A}_n|]$ to $1 + \int \frac{1}{x}\,d\mu(x)$. -/
theorem tendsto_lintegral_reversedAliveSet_card
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hc : ∀ k, HasLaw (c k) μ P)
    (hG : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P) :
    Tendsto (fun n ↦ ∫⁻ ω, ((reversedAliveSet c G n ω).card : ℝ≥0∞) ∂P)
      atTop (𝓝 (1 + ∫⁻ x, ENNReal.ofReal (1 / x) ∂μ)) := by
  simp_rw [lintegral_reversedAliveSet_card hμ hc hG]
  refine tendsto_const_nhds.add ?_
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ by fun_prop) ?_ ?_
  · filter_upwards [ae_mem_Ioo_of_measure_eq_one hμ] with x hx m n hmn
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hx.1.le)
    exact sub_le_sub_left
      (pow_le_pow_of_le_one (by linarith [hx.2]) (by linarith [hx.1]) hmn) 1
  · filter_upwards [ae_mem_Ioo_of_measure_eq_one hμ] with x hx
    have hpow : Tendsto (fun n : ℕ ↦ (1 - x) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hx.2]) (by linarith [hx.1])
    have hdiv : Tendsto (fun n : ℕ ↦ (1 - (1 - x) ^ n) / x) atTop (𝓝 ((1 - 0) / x)) :=
      (tendsto_const_nhds.sub hpow).div_const x
    rw [sub_zero] at hdiv
    exact (ENNReal.continuous_ofReal.tendsto (1 / x)).comp hdiv

/-! ### Theorem 1: Population size dichotomy -/

/-- **Theorem 1, Part 1**: If $\mathbb{E}[1 / C] < +\infty$, then $(|\tilde{A}_n|)$ converges
almost surely to an $\mathbb{N}$-valued limit $M$, and $(|A_n|)$ converges in distribution to
$M$. -/
theorem tendstoInDistribution_aliveSet_card_of_integrable_inv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    (h_int : Integrable (fun x : ℝ ↦ 1 / x) μ) :
    ∃ M : Ω → ℕ, Measurable M ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ (reversedAliveSet c G n ω).card) atTop (𝓝 (M ω))) ∧
      TendstoInDistribution (fun n ω ↦ (aliveSet c G n ω).card) atTop M (fun _ ↦ P) P := by
  let L : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, ((reversedAliveSet c G n ω).card : ℝ≥0∞)
  let M : Ω → ℕ := fun ω ↦ Nat.floor (L ω).toReal
  have hL_meas : Measurable L := Measurable.iSup fun n ↦
    (Measurable.of_discrete (f := Nat.cast)).comp (measurable_reversedAliveSet_card c hG_meas n)
  have hM_meas : Measurable M :=
    Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp hL_meas)
  have hmono_seq : Monotone (fun n ω ↦ ((reversedAliveSet c G n ω).card : ℝ≥0∞)) :=
    fun m n hmn ω ↦ Nat.cast_le.mpr (monotone_reversedAliveSet_card c G ω hmn)
  have hmono_int : Monotone (fun n ↦ ∫⁻ ω, ((reversedAliveSet c G n ω).card : ℝ≥0∞) ∂P) :=
    fun m n hmn ↦ lintegral_mono (hmono_seq hmn)
  have h_meas_seq : ∀ n, Measurable (fun ω ↦ ((reversedAliveSet c G n ω).card : ℝ≥0∞)) :=
    fun n ↦ (Measurable.of_discrete (f := Nat.cast)).comp
      (measurable_reversedAliveSet_card c hG_meas n)
  have hL_int : ∫⁻ ω, L ω ∂P = 1 + ∫⁻ x, ENNReal.ofReal (1 / x) ∂μ := by
    dsimp only [L]
    rw [lintegral_iSup h_meas_seq hmono_seq]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_int)
      (tendsto_lintegral_reversedAliveSet_card hμ hc_law hG_cond)
  have hinv_lt : ∫⁻ x, ENNReal.ofReal (1 / x) ∂μ < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) h_int.2
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hL_lt : ∫⁻ ω, L ω ∂P < ⊤ := by
    rw [hL_int]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hinv_lt⟩
  have hae_lt : ∀ᵐ ω ∂P, L ω < ⊤ := ae_lt_top hL_meas hL_lt.ne
  have hae_tendsto :
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ (reversedAliveSet c G n ω).card) atTop (𝓝 (M ω)) := by
    filter_upwards [hae_lt] with ω hLω
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hLω.ne
    have hbound : ∀ n : ℕ, (reversedAliveSet c G n ω).card < K := fun n ↦
      Nat.cast_lt.mp
        (lt_of_le_of_lt (le_iSup (fun m ↦ ((reversedAliveSet c G m ω).card : ℝ≥0∞)) n) hK)
    let S : Set ℕ := Set.range (fun n ↦ (reversedAliveSet c G n ω).card)
    have hS_ne : S.Nonempty := ⟨_, 0, rfl⟩
    have hS_bdd : BddAbove S := ⟨K, by rintro _ ⟨n, rfl⟩; exact (hbound n).le⟩
    let k₀ : ℕ := sSup S
    obtain ⟨N, hN⟩ := Nat.sSup_mem hS_ne hS_bdd
    have hk₀ : (reversedAliveSet c G N ω).card = k₀ := hN
    have hle : ∀ n : ℕ, (reversedAliveSet c G n ω).card ≤ k₀ :=
      fun n ↦ le_csSup hS_bdd ⟨n, rfl⟩
    have hev : ∀ n ≥ N, (reversedAliveSet c G n ω).card = k₀ := fun n hn ↦ by
      refine le_antisymm (hle n) ?_
      rw [← hk₀]
      exact monotone_reversedAliveSet_card c G ω hn
    have hL_eq : L ω = (k₀ : ℝ≥0∞) := by
      refine le_antisymm ?_ ?_
      · exact iSup_le fun n ↦ Nat.cast_le.mpr (hle n)
      · rw [← hk₀]
        exact le_iSup (fun n ↦ ((reversedAliveSet c G n ω).card : ℝ≥0∞)) N
    have hM_eq : M ω = k₀ := by
      simp [M, hL_eq]
    rw [hM_eq]
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (hev n hn).symm⟩)
  have h_rev :
      TendstoInDistribution (fun n ω ↦ (reversedAliveSet c G n ω).card) atTop M (fun _ ↦ P) P :=
    tendstoInDistribution_of_ae_tendsto
      (fun n ↦ (measurable_reversedAliveSet_card c hG_meas n).aemeasurable)
      hM_meas.aemeasurable hae_tendsto
  refine ⟨M, hM_meas, hae_tendsto, ?_⟩
  refine ⟨fun n ↦ (measurable_aliveSet_card c hG_meas n).aemeasurable, hM_meas.aemeasurable, ?_⟩
  have h_map_eq :
      (fun n ↦ (⟨P.map (fun ω ↦ (aliveSet c G n ω).card), inferInstance⟩ : ProbabilityMeasure ℕ)) =
      fun n ↦ ⟨P.map (fun ω ↦ (reversedAliveSet c G n ω).card), inferInstance⟩ := by
    ext1 n
    exact Subtype.ext
      (identDistrib_aliveSet_card_reversedAliveSet_card
        hc_meas hG_meas hindep hc_law hG_cond n).map_eq
  rw [h_map_eq]
  exact h_rev.tendsto

private lemma tsum_prob_le_survival_eq_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    (h_not_int : ¬ Integrable (fun x : ℝ ↦ 1 / x) μ) :
    (∑' k : ℕ, P {ω | k ≤ G k ω}) = ∞ := by
  have h_hasFin : ¬ HasFiniteIntegral (fun x : ℝ ↦ 1 / x) μ := by
    intro hfin
    exact h_not_int ⟨(measurable_const.div measurable_id).aestronglyMeasurable, hfin⟩
  rw [HasFiniteIntegral, not_lt, top_le_iff] at h_hasFin
  have h_lint_inv : ∫⁻ x, ENNReal.ofReal (1 / x) ∂μ = ∞ := by
    have h_ae : (fun x : ℝ ↦ ENNReal.ofReal (1 / x)) =ᵐ[μ] fun x : ℝ ↦ ‖(1 : ℝ) / x‖ₑ := by
      filter_upwards [ae_mem_Ioo_of_measure_eq_one hμ] with x hx
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (one_div_pos.mpr hx.1)]
    rw [lintegral_congr_ae h_ae, h_hasFin]
  have h_tsum_succ : (∑' m : ℕ, P {ω | m + 1 ≤ G (m + 1) ω}) = ∞ := by
    have hterm : ∀ m : ℕ,
        P {ω | m + 1 ≤ G (m + 1) ω} = ∫⁻ x, ENNReal.ofReal ((1 - x) ^ m) ∂μ := fun m ↦ by
      have hp := prob_le_survival_eq hμ (Nat.le_add_left 1 m) (hc_law (m + 1)) (hG_cond (m + 1))
      rwa [Nat.add_sub_cancel] at hp
    have h_meas : ∀ m : ℕ, AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal ((1 - x) ^ m)) μ :=
      fun m ↦ (ENNReal.measurable_ofReal.comp
        ((measurable_const.sub measurable_id).pow_const m)).aemeasurable
    have h_sum_eq : (∑' m : ℕ, P {ω | m + 1 ≤ G (m + 1) ω}) =
        ∫⁻ x, ∑' m : ℕ, ENNReal.ofReal ((1 - x) ^ m) ∂μ := by
      rw [tsum_congr hterm, lintegral_tsum h_meas]
    rw [h_sum_eq]
    have hgeom : (fun x : ℝ ↦ ∑' m : ℕ, ENNReal.ofReal ((1 - x) ^ m)) =ᵐ[μ]
        fun x : ℝ ↦ ENNReal.ofReal (1 / x) := by
      filter_upwards [ae_mem_Ioo_of_measure_eq_one hμ] with x hx
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
      calc ∑' m : ℕ, ENNReal.ofReal ((1 - x) ^ m)
          = ∑' m : ℕ, (ENNReal.ofReal (1 - x)) ^ m :=
            tsum_congr fun m ↦ ENNReal.ofReal_pow h1x m
        _ = (1 - ENNReal.ofReal (1 - x))⁻¹ := ENNReal.tsum_geometric _
        _ = (ENNReal.ofReal x)⁻¹ := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 h1x, sub_sub_cancel]
        _ = ENNReal.ofReal (1 / x) := by
            rw [← ENNReal.ofReal_inv_of_pos hx.1, one_div]
    rw [lintegral_congr_ae hgeom, h_lint_inv]
  refine top_unique ?_
  rw [← h_tsum_succ, ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n ↦ le_iSup_of_le (n + 1) ?_
  rw [Finset.sum_range_succ']
  exact le_self_add

/-- **Theorem 1, Part 2 (almost sure divergence of $|\tilde{A}_n|$)**: If
$\mathbb{E}[1 / C] = +\infty$, then $|\tilde{A}_n| \to +\infty$ almost surely. -/
theorem ae_tendsto_reversedAliveSet_card_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    (h_not_int : ¬ Integrable (fun x : ℝ ↦ 1 / x) μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (reversedAliveSet c G n ω).card) atTop atTop := by
  let s : ℕ → Set Ω := fun k ↦ {ω | k ≤ G k ω}
  have hsm : ∀ k, MeasurableSet (s k) := fun k ↦ measurableSet_le measurable_const (hG_meas k)
  have hs : iIndepSet s P := by
    refine (iIndepSet_iff_meas_biInter hsm).mpr fun t ↦ hindep.meas_biInter fun i _ ↦ ?_
    refine ⟨Set.univ ×ˢ {m : ℕ | i ≤ m}, MeasurableSet.univ.prod MeasurableSet.of_discrete, ?_⟩
    ext ω
    simp [s]
  have hsum : (∑' k : ℕ, P (s k)) = ∞ :=
    tsum_prob_le_survival_eq_top hμ hc_law hG_cond h_not_int
  have hbc : P (limsup s atTop) = 1 := measure_limsup_eq_one hsm hs hsum
  have hls_meas : MeasurableSet (limsup s atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
    exact MeasurableSet.iInter fun n ↦
      MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hsm i
  have hae_ls : ∀ᵐ ω ∂P, ω ∈ limsup s atTop := by
    rw [ae_iff]
    change P (limsup s atTop)ᶜ = 0
    rw [prob_compl_eq_one_sub hls_meas, hbc, tsub_self]
  filter_upwards [hae_ls] with ω hω
  rw [limsup_eq_iInf_iSup_of_nat] at hω
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    exists_prop] at hω
  have h_unbounded : ∀ K : ℕ, ∃ N : ℕ, K ≤ (reversedAliveSet c G N ω).card := by
    intro K
    induction K with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ K ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨i, hiN, hiG⟩ := hω (N + 1)
      refine ⟨i, ?_⟩
      have hsub : reversedAliveSet c G N ω ⊆ reversedAliveSet c G i ω := by
        intro ⟨k, x⟩ hk
        rw [mem_reversedAliveSet_iff] at hk ⊢
        exact ⟨by omega, hk.2⟩
      have hnotmem : (i, c i ω) ∉ reversedAliveSet c G N ω := by
        rw [mem_reversedAliveSet_iff]
        omega
      have hmem : (i, c i ω) ∈ reversedAliveSet c G i ω := by
        rw [mem_reversedAliveSet_iff]
        exact ⟨le_rfl, hiG, rfl⟩
      have hcard := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hmem, hsub⟩)
      rw [Finset.card_insert_of_notMem hnotmem] at hcard
      omega
  refine tendsto_atTop_atTop.mpr fun K ↦ ?_
  obtain ⟨N, hN⟩ := h_unbounded K
  exact ⟨N, fun n hn ↦ hN.trans (monotone_reversedAliveSet_card c G ω hn)⟩

/-- **Theorem 1, Part 2 ($\mathbb{N}$-threshold tail decay)**: If $\mathbb{E}[1 / C] = +\infty$,
then $\mathbb{P}(|A_n| \le K) \to 0$ as $n \to \infty$ for every $K \in \mathbb{N}$. -/
theorem tendsto_probReal_aliveSet_card_le_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    (h_not_int : ¬ Integrable (fun x : ℝ ↦ 1 / x) μ) :
    ∀ K : ℕ, Tendsto (fun n ↦ P.real {ω | (aliveSet c G n ω).card ≤ K}) atTop (𝓝 0) := by
  intro K
  have hid : ∀ n : ℕ,
      P {ω | (aliveSet c G n ω).card ≤ K} =
        P {ω | (reversedAliveSet c G n ω).card ≤ K} := fun n ↦
    (identDistrib_aliveSet_card_reversedAliveSet_card
      hc_meas hG_meas hindep hc_law hG_cond n).measure_mem_eq
      (MeasurableSet.of_discrete : MeasurableSet {m : ℕ | m ≤ K})
  simp_rw [measureReal_def, hid]
  let E : ℕ → Set Ω := fun n ↦ {ω | (reversedAliveSet c G n ω).card ≤ K}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    measurableSet_le (measurable_reversedAliveSet_card c hG_meas n) measurable_const
  have hE_anti : Antitone E := fun m n hmn ω (hω : (reversedAliveSet c G n ω).card ≤ K) ↦
    (monotone_reversedAliveSet_card c G ω hmn).trans hω
  have h_ae_div :=
    ae_tendsto_reversedAliveSet_card_atTop hμ hG_meas hindep hc_law hG_cond h_not_int
  have h_inter_zero : P (⋂ n : ℕ, E n) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) h_ae_div
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, E] at hω
    intro h_tend
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp h_tend (K + 1)
    have h1 := hN N le_rfl
    have h2 := hω N
    omega
  have h_tend_enn : Tendsto (fun n ↦ P (E n)) atTop (𝓝 0) := by
    rw [← h_inter_zero]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top P _⟩
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_tend_enn

/-- **Theorem 1, Part 2**: If $\mathbb{E}[1 / C] = +\infty$, then $|A_n| \to +\infty$ in
probability: $\mathbb{P}(|A_n| \le K) \to 0$ as $n \to \infty$ for every $K \in \mathbb{R}$. -/
theorem tendstoInMeasure_aliveSet_card_atTop_of_not_integrable_inv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    (h_not_int : ¬ Integrable (fun x : ℝ ↦ 1 / x) μ) :
    ∀ K : ℝ, Tendsto (fun n ↦ P.real {ω | ((aliveSet c G n ω).card : ℝ) ≤ K}) atTop (𝓝 0) := by
  intro K
  let N : ℕ := Nat.floor (max K 0)
  have hN := tendsto_probReal_aliveSet_card_le_zero
    hμ hc_meas hG_meas hindep hc_law hG_cond h_not_int N
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hN
    (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
  exact Nat.le_floor (le_trans hω (le_max_left K 0))

/-! ### Section 2.1: Uniform $(0, a)$ expectation, variance bound, and Repaired Theorem 2 -/

private lemma uniformMeasure_zero_a_Ioo_zero_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    TauCeti.Probability.uniformMeasure 0 a (Set.Ioo (0 : ℝ) 1) = 1 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioc 0 a = Set.Ioc 0 a := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, lt_of_le_of_lt h.2 ha1⟩, h⟩⟩
  rw [hinter, Real.volume_Ioc, sub_zero]
  exact ENNReal.inv_mul_cancel (by simpa using ha0) ENNReal.ofReal_ne_top

private lemma integral_one_sub_pow_uniform {a : ℝ} (ha0 : 0 < a) (m : ℕ) :
    ∫ x, (1 - x) ^ m ∂TauCeti.Probability.uniformMeasure 0 a =
      (1 - (1 - a) ^ (m + 1)) / (((m + 1 : ℕ) : ℝ) * a) := by
  rw [TauCeti.Probability.integral_uniformMeasure ha0.le, sub_zero, smul_eq_mul,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ m) 1, sub_zero, integral_pow,
    one_pow]
  have ha_ne : a ≠ 0 := ha0.ne'
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  push_cast
  field_simp

private lemma probReal_sub_le_survival_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hμ : μ = TauCeti.Probability.uniformMeasure 0 a)
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    {n k : ℕ} (hk : k ∈ Finset.range n) :
    P.real {ω | n - k ≤ G k ω} = (1 - (1 - a) ^ (n - k)) / (((n - k : ℕ) : ℝ) * a) := by
  subst hμ
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 a) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure ha0
  have hkn : k < n := Finset.mem_range.mp hk
  have h1 : 1 ≤ n - k := Nat.sub_pos_of_lt hkn
  rw [probReal_le_survival_at_eq (uniformMeasure_zero_a_Ioo_zero_one ha0 ha1) h1
    (hc_law k) (hG_cond k), integral_one_sub_pow_uniform ha0 (n - k - 1)]
  have hsub : n - k - 1 + 1 = n - k := Nat.sub_add_cancel h1
  rw [hsub]

private lemma sum_range_sub_eq_sum_Icc {f : ℕ → ℝ} (n : ℕ) :
    ∑ k ∈ Finset.range n, f (n - k) = ∑ j ∈ Finset.Icc 1 n, f j := by
  have hIco : Finset.Icc 1 n = Finset.Ico 1 (1 + n) := by
    rw [add_comm, Finset.Ico_add_one_right_eq_Icc]
  rw [hIco, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  congr 1
  omega

/-- Exact expectation of the population size $|A_n|$ under $C \sim \mathrm{Unif}(0, a)$ for
$a \in (0, 1)$:
$\mathbb{E}[|A_n|] = 1 + \frac{1}{a}\sum_{k=1}^n \frac{1}{k}
- \frac{1}{a}\sum_{k=1}^n \frac{(1 - a)^k}{k}$. -/
theorem integral_aliveSet_card_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hμ : μ = TauCeti.Probability.uniformMeasure 0 a)
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    (n : ℕ) :
    ∫ ω, ((aliveSet c G n ω).card : ℝ) ∂P =
      1 + (1 / a) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k -
        (1 / a) * ∑ k ∈ Finset.Icc 1 n, (1 - a) ^ k / k := by
  have hcard : (fun ω ↦ ((aliveSet c G n ω).card : ℝ)) =
      fun ω ↦ (∑ k ∈ Finset.range n, if n - k ≤ G k ω then (1 : ℝ) else 0) + 1 := by
    ext ω
    rw [aliveSet_card_eq, Finset.sum_range_succ, Nat.sub_self]
    simp
  have hint_ind : ∀ k : ℕ,
      Integrable (fun ω ↦ if n - k ≤ G k ω then (1 : ℝ) else 0) P := fun k ↦ by
    have hae : AEMeasurable (fun ω ↦ if n - k ≤ G k ω then (1 : ℝ) else 0) P :=
      (Measurable.of_discrete (f := fun m : ℕ ↦
        if n - k ≤ m then (1 : ℝ) else 0)).comp_aemeasurable (hG_cond k).aemeasurable_snd
    refine Integrable.of_bound hae.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
    split_ifs <;> norm_num
  have hint_sum :
      Integrable (fun ω ↦ ∑ k ∈ Finset.range n, if n - k ≤ G k ω then (1 : ℝ) else 0) P :=
    MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_ind k
  rw [hcard, integral_add hint_sum (integrable_const 1),
    MeasureTheory.integral_finsetSum _ (fun k _ ↦ hint_ind k)]
  simp only [integral_const, smul_eq_mul, mul_one, Measure.real_def, measure_univ,
    ENNReal.toReal_one]
  have hterm : ∀ k ∈ Finset.range n,
      (∫ ω, (if n - k ≤ G k ω then (1 : ℝ) else 0) ∂P) =
        (1 - (1 - a) ^ (n - k)) / (((n - k : ℕ) : ℝ) * a) := fun k hk ↦ by
    have hnull := nullMeasurableSet_le_of_aemeasurable (hG_cond k).aemeasurable_snd (n - k)
    have hind : (fun ω ↦ if n - k ≤ G k ω then (1 : ℝ) else 0) =
        {ω | n - k ≤ G k ω}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp [Set.indicator_apply]
    rw [hind, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]
    exact probReal_sub_le_survival_uniform ha0 ha1 hμ hc_law hG_cond hk
  rw [Finset.sum_congr rfl hterm,
    sum_range_sub_eq_sum_Icc (f := fun j : ℕ ↦ (1 - (1 - a) ^ j) / ((j : ℝ) * a))]
  have hsplit : (∑ k ∈ Finset.Icc 1 n, (1 - (1 - a) ^ k) / ((k : ℝ) * a)) =
      (1 / a) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k -
        (1 / a) * ∑ k ∈ Finset.Icc 1 n, (1 - a) ^ k / k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsplit]
  ring

private lemma tendsto_harmonic_div_log :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) / Real.log n) atTop (𝓝 1) := by
  have h_log : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_inv_log : Tendsto (fun n : ℕ ↦ 1 / Real.log n + 1) atTop (𝓝 1) := by
    convert (tendsto_const_nhds.div_atTop h_log).add (tendsto_const_nhds (x := (1 : ℝ))) using 1
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_inv_log ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h1 : Real.log n ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
      have hharm : (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
        simp [harmonic_eq_sum_Icc, one_div]
      rw [← hharm]
      exact le_trans (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n))
        (log_add_one_le_harmonic n)
    have hdiv := (div_le_div_iff_of_pos_right hlog_pos).mpr h1
    rwa [div_self hlog_pos.ne'] at hdiv
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h2 : ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ 1 + Real.log n := by
      have hharm : (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
        simp [harmonic_eq_sum_Icc, one_div]
      rw [← hharm]
      exact harmonic_le_one_add_log n
    have hdiv : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) / Real.log n ≤ (1 + Real.log n) / Real.log n :=
      (div_le_div_iff_of_pos_right hlog_pos).mpr h2
    have h_eq : (1 + Real.log n) / Real.log n = 1 / Real.log n + 1 := by
      field_simp
    rwa [h_eq] at hdiv

/-- Asymptotic growth $\mathbb{E}[|A_n|] / ((1 / a) \ln n) \to 1$ as $n \to \infty$ when
$C \sim \mathrm{Unif}(0, a)$ for $a \in (0, 1)$. -/
theorem tendsto_integral_aliveSet_card_div_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hμ : μ = TauCeti.Probability.uniformMeasure 0 a)
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P) :
    Tendsto (fun n ↦ (∫ ω, ((aliveSet c G n ω).card : ℝ) ∂P) / ((1 / a) * Real.log n))
      atTop (𝓝 1) := by
  simp_rw [integral_aliveSet_card_uniform ha0 ha1 hμ hc_law hG_cond]
  have h_log : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_denom : Tendsto (fun n : ℕ ↦ (1 / a) * Real.log n) atTop atTop :=
    h_log.const_mul_atTop (by positivity)
  have h_t1 : Tendsto (fun n : ℕ ↦ 1 / ((1 / a) * Real.log n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h_denom
  have h_t3 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (1 - a) ^ k / k) / Real.log n)
      atTop (𝓝 0) := by
    have h_upper : Tendsto (fun n : ℕ ↦ (1 / a) / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h_log
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      refine div_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) hlog_pos.le
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr ha1.le) k) (Nat.cast_nonneg k)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      refine (div_le_div_iff_of_pos_right hlog_pos).mpr ?_
      calc ∑ k ∈ Finset.Icc 1 n, (1 - a) ^ k / k
          ≤ ∑ k ∈ Finset.Icc 1 n, (1 - a) ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
            exact div_le_self (pow_nonneg (sub_nonneg.mpr ha1.le) k) hk1
        _ ≤ ∑ k ∈ Finset.range (n + 1), (1 - a) ^ k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦
              pow_nonneg (sub_nonneg.mpr ha1.le) k)
            intro k hk
            rw [Finset.mem_Icc] at hk
            rw [Finset.mem_range]
            omega
        _ = ((1 - a) ^ (n + 1) - 1) / ((1 - a) - 1) :=
            geom_sum_eq (by linarith : (1 - a) ≠ 1) (n + 1)
        _ ≤ 1 / a := by
            have hpow_nn : 0 ≤ (1 - a) ^ (n + 1) := pow_nonneg (sub_nonneg.mpr ha1.le) _
            have heq : ((1 - a) ^ (n + 1) - 1) / ((1 - a) - 1) = (1 - (1 - a) ^ (n + 1)) / a := by
              ring
            rw [heq]
            exact div_le_div_of_nonneg_right (sub_le_self 1 hpow_nn) ha0.le
  have h_comb :
      Tendsto (fun n : ℕ ↦
        1 / ((1 / a) * Real.log n) +
          (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) / Real.log n -
          (∑ k ∈ Finset.Icc 1 n, (1 - a) ^ k / k) / Real.log n) atTop (𝓝 (0 + 1 - 0)) :=
    (h_t1.add tendsto_harmonic_div_log).sub h_t3
  rw [zero_add, sub_zero] at h_comb
  refine h_comb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have ha_ne : a ≠ 0 := ha0.ne'
  have hlog_ne : Real.log n ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  field_simp

private lemma memLp_two_aliveSet_card
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : ℕ → Ω → ℝ) {G : ℕ → Ω → ℕ}
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    (n : ℕ) :
    MemLp (fun ω ↦ ((aliveSet c G n ω).card : ℝ)) 2 P := by
  have hae : AEMeasurable (fun ω ↦ ((aliveSet c G n ω).card : ℝ)) P := by
    simp_rw [aliveSet_card_eq, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
    refine Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_
    exact (Measurable.of_discrete (f := fun m : ℕ ↦
      if n - k ≤ m then (1 : ℝ) else 0)).comp_aemeasurable (hG_cond k).aemeasurable_snd
  refine MemLp.of_bound hae.aestronglyMeasurable ((n : ℝ) + 1) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), aliveSet_card_eq, Nat.cast_sum]
  calc ∑ k ∈ Finset.range (n + 1), ((if n - k ≤ G k ω then 1 else 0 : ℕ) : ℝ)
      ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs <;> norm_num
    _ = (n : ℝ) + 1 := by simp

/-- Variance bound $\mathrm{Var}(|A_n|) \le \frac{1}{a}\sum_{k=1}^n \frac{1}{k}$ under
$C \sim \mathrm{Unif}(0, a)$ for $a \in (0, 1)$. -/
theorem variance_aliveSet_card_uniform_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hμ : μ = TauCeti.Probability.uniformMeasure 0 a)
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    (n : ℕ) :
    variance (fun ω ↦ ((aliveSet c G n ω).card : ℝ)) P ≤
      (1 / a) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ if n - k ≤ G k ω then 1 else 0
  have hY_meas : ∀ k, AEMeasurable (Y k) P := fun k ↦
    (Measurable.of_discrete (f := fun m : ℕ ↦
      if n - k ≤ m then (1 : ℝ) else 0)).comp_aemeasurable (hG_cond k).aemeasurable_snd
  have hcard : (fun ω ↦ ((aliveSet c G n ω).card : ℝ)) =
      fun ω ↦ (∑ k ∈ Finset.range n, Y k ω) + 1 := by
    ext ω
    rw [aliveSet_card_eq, Finset.sum_range_succ, Nat.sub_self]
    simp [Y]
  have hsum_ae : AEStronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω) P :=
    (Finset.aemeasurable_fun_sum _ fun k _ ↦ hY_meas k).aestronglyMeasurable
  rw [hcard, variance_add_const hsum_ae 1]
  have hY_indep : iIndepFun Y P := by
    refine hindep.comp (fun k (p : ℝ × ℕ) ↦ if n - k ≤ p.2 then (1 : ℝ) else 0) fun k ↦ ?_
    exact Measurable.ite (measurableSet_le measurable_const measurable_snd)
      measurable_const measurable_const
  have hY_lp : ∀ k ∈ Finset.range n, MemLp (Y k) 2 P := fun k _ ↦ by
    refine MemLp.of_bound (hY_meas k).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
    dsimp only [Y]
    split_ifs <;> norm_num
  have hvar_sum :
      variance (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω) P =
        ∑ k ∈ Finset.range n, variance (Y k) P := by
    have hfn : (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω) = ∑ k ∈ Finset.range n, Y k := by
      ext ω
      simp
    rw [hfn]
    exact IndepFun.variance_sum hY_lp fun i _ j _ hij ↦ hY_indep.indepFun hij
  rw [hvar_sum]
  have hterm : ∀ k ∈ Finset.range n, variance (Y k) P ≤ (1 / a) * (1 / ((n - k : ℕ) : ℝ)) := by
    intro k hk
    have hsq : Y k ^ 2 = Y k := by
      ext ω
      dsimp only [Pi.pow_apply, Y]
      split_ifs <;> norm_num
    have hle : variance (Y k) P ≤ P[Y k] := by
      calc variance (Y k) P ≤ P[Y k ^ 2] :=
            variance_le_expectation_sq (hY_meas k).aestronglyMeasurable
        _ = P[Y k] := by rw [hsq]
    have hnull := nullMeasurableSet_le_of_aemeasurable (hG_cond k).aemeasurable_snd (n - k)
    have hind : Y k = {ω | n - k ≤ G k ω}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp [Y, Set.indicator_apply]
    have hexp : P[Y k] = (1 - (1 - a) ^ (n - k)) / (((n - k : ℕ) : ℝ) * a) := by
      rw [hind, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]
      exact probReal_sub_le_survival_uniform ha0 ha1 hμ hc_law hG_cond hk
    refine hle.trans ?_
    rw [hexp]
    have hpow_nn : 0 ≤ (1 - a) ^ (n - k) := pow_nonneg (sub_nonneg.mpr ha1.le) _
    have hkn : k < n := Finset.mem_range.mp hk
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
    calc (1 - (1 - a) ^ (n - k)) / (((n - k : ℕ) : ℝ) * a)
        ≤ 1 / (((n - k : ℕ) : ℝ) * a) :=
          div_le_div_of_nonneg_right (sub_le_self 1 hpow_nn) (mul_pos hnk_pos ha0).le
      _ = (1 / a) * (1 / ((n - k : ℕ) : ℝ)) := by ring
  calc ∑ k ∈ Finset.range n, variance (Y k) P
      ≤ ∑ k ∈ Finset.range n, (1 / a) * (1 / ((n - k : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (1 / a) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
        rw [sum_range_sub_eq_sum_Icc (f := fun j : ℕ ↦ (1 / a) * (1 / (j : ℝ))),
          ← Finset.mul_sum]

/-- **Repaired Theorem 2**: When $C \sim \mathrm{Unif}(0, a)$ for $a \in (0, 1)$,
$|A_n| / ((1 / a) \ln n)$ converges in probability to $1$ as $n \to \infty$. -/
theorem tendstoInMeasure_aliveSet_card_div_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hμ : μ = TauCeti.Probability.uniformMeasure 0 a)
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P) :
    TendstoInMeasure P
      (fun n ω ↦ ((aliveSet c G n ω).card : ℝ) / ((1 / a) * Real.log n))
      atTop (fun _ ↦ (1 : ℝ)) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let X : ℕ → Ω → ℝ := fun n ω ↦ ((aliveSet c G n ω).card : ℝ)
  let d : ℕ → ℝ := fun n ↦ (1 / a) * Real.log n
  have hexp_tend : Tendsto (fun n ↦ (∫ ω, X n ω ∂P) / d n) atTop (𝓝 1) :=
    tendsto_integral_aliveSet_card_div_uniform ha0 ha1 hμ hc_law hG_cond
  have hexp_close : ∀ᶠ n in atTop, |(∫ ω, X n ω ∂P) / d n - 1| ≤ ε / 2 := by
    have hsub1 : Tendsto (fun n ↦ (∫ ω, X n ω ∂P) / d n - 1) atTop (𝓝 0) := by
      convert hexp_tend.sub_const 1 using 1
      norm_num
    have hnorm : Tendsto (fun n ↦ ‖(∫ ω, X n ω ∂P) / d n - 1‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hsub1
    simp_rw [Real.norm_eq_abs] at hnorm
    exact (hnorm.eventually (gt_mem_nhds (half_pos hε))).mono fun _ hn ↦ hn.le
  have h_bound : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((4 * a / ε ^ 2) *
        (((∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) / Real.log n) / Real.log n))) atTop (𝓝 0) := by
    have h_log : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h_ratio : Tendsto (fun n : ℕ ↦
        (4 * a / ε ^ 2) *
          (((∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) / Real.log n) / Real.log n))
        atTop (𝓝 0) := by
      simpa using (tendsto_harmonic_div_log.div_atTop h_log).const_mul (4 * a / ε ^ 2)
    simpa using ENNReal.tendsto_ofReal h_ratio
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_bound
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 2, hexp_close] with n hn h_close
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hd_pos : 0 < d n := mul_pos (one_div_pos.mpr ha0) hlog_pos
  have hc_pos : 0 < (ε / 2) * d n := mul_pos (half_pos hε) hd_pos
  have hsub : {ω | ε ≤ ‖X n ω / d n - 1‖} ⊆
      {ω | (ε / 2) * d n ≤ |X n ω - ∫ ω', X n ω' ∂P|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
    rw [Set.mem_ofPred_eq]
    have htri : ε ≤ |X n ω / d n - (∫ ω', X n ω' ∂P) / d n| + |(∫ ω', X n ω' ∂P) / d n - 1| :=
      hω.trans (abs_sub_le _ _ _)
    have hdiv_le : ε / 2 ≤ |X n ω / d n - (∫ ω', X n ω' ∂P) / d n| := by linarith
    have hsub_div :
        |X n ω / d n - (∫ ω', X n ω' ∂P) / d n| = |X n ω - ∫ ω', X n ω' ∂P| / d n := by
      rw [← sub_div, abs_div, abs_of_pos hd_pos]
    rw [hsub_div, le_div_iff₀ hd_pos] at hdiv_le
    exact hdiv_le
  have hcheb : P {ω | (ε / 2) * d n ≤ |X n ω - ∫ ω', X n ω' ∂P|} ≤
      ENNReal.ofReal (variance (X n) P / ((ε / 2) * d n) ^ 2) :=
    meas_ge_le_variance_div_sq (memLp_two_aliveSet_card c hG_cond n) hc_pos
  refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  have hvar := variance_aliveSet_card_uniform_le ha0 ha1 hμ hindep hc_law hG_cond n
  have hden_pos : 0 < ((ε / 2) * d n) ^ 2 := sq_pos_of_pos hc_pos
  have hdiv_var : variance (X n) P / ((ε / 2) * d n) ^ 2 ≤
      ((1 / a) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) / ((ε / 2) * d n) ^ 2 :=
    div_le_div_of_nonneg_right hvar hden_pos.le
  refine hdiv_var.trans_eq ?_
  dsimp only [d]
  have ha_ne : a ≠ 0 := ha0.ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  have hlog_ne : Real.log n ≠ 0 := hlog_pos.ne'
  field_simp
  norm_num

end Papers.arxiv_2307_09940
