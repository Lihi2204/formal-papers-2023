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

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.ClusterPt
public import Papers.arxiv_2307_09940.Model

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Unique Accumulation Point of Surviving Genetic Markers

This module formalizes Section 4.1 of Fontes, Machado, and Schinazi,
*Does genetic diversity help survival?* (`arXiv:2307.09940`,
`main.tex`), establishing that when $\mathbb{E}[1/C] = +\infty$,
the genetic markers $\{c_k : k \ge 0 \text{ and } G_k \ge k\}$ of long-lived individuals in the
limiting point process $\tilde{A}_\infty$ have a unique accumulation point at $0$ almost surely.

## Main declarations

* `prob_le_survival_and_ge_marker`: exact tail formula
  $\mathbb{P}(G_i \ge i,\, c_i \ge b) = \int_{[b, \infty)} (1 - x)^{i - 1}\,d\mu(x)$ for $i \ge 1$.
* `tsum_prob_le_survival_and_ge_marker_le` and `tsum_prob_le_survival_and_ge_marker_ne_top`:
  summability bound $\sum_{i=1}^\infty \mathbb{P}(G_i \ge i,\, c_i \ge b) \le 1/b < \infty$.
* `ae_eventually_lt_of_le_survival`: for every $b > 0$, almost surely there exists $n$
  such that $c_i < b$ whenever $i \ge n$ and $G_i \ge i$.
* `ae_frequently_le_survival`: when $\mathbb{E}[1/C] = +\infty$, almost surely $G_k \ge k$ holds
  for infinitely many $k$.
* `ae_tendsto_marker_along_survival`: almost surely $c_i \to 0$ along indices $i$ satisfying
  $G_i \ge i$.
* `ae_accPt_limitMarkerSet_eq_singleton_zero`: almost surely the set of accumulation points of
  `limitMarkerSet c G ω` is equal to `{0}`.
* `ae_locallyFinite_limitPointMeasure_slab`: almost surely every horizontal slab
  $\mathbb{N} \times [b, \infty)$ with $b > 0$ contains only finitely many points of
  $\tilde{A}_\infty$.
* `exists_intendedDomain_accumulationPoint`: intended-domain non-vacuity witness on
  `CanonicalOmega` for $C \sim \mathrm{Unif}(0, 1/2)$.

## Source correspondence

* Section 4.1 (`main.tex` lines 189–192 & 198–212), Lemma 4:
  `prob_le_survival_and_ge_marker`, `tsum_prob_le_survival_and_ge_marker_le`, and
  `ae_eventually_lt_of_le_survival`.
* Section 4.1 (`main.tex` lines 179–182 & 195–196), Theorem 3:
  `ae_frequently_le_survival`, `ae_tendsto_marker_along_survival`,
  `ae_accPt_limitMarkerSet_eq_singleton_zero`, and `ae_locallyFinite_limitPointMeasure_slab`.
  The age-indexed distributional identity $\hat{A}_n \stackrel{\mathrm{d}}{=} \tilde{A}_n$ and
  population-size identity $|A_n| \stackrel{\mathrm{d}}{=} |\tilde{A}_n|$ referenced in lines
  184–185 are established in `Papers.arxiv_2307_09940.Model`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2307_09940

private lemma ae_mem_Ioo_of_measure_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1) :
    ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  have hcompl : {x : ℝ | x ∉ Set.Ioo (0 : ℝ) 1} = (Set.Ioo (0 : ℝ) 1)ᶜ := rfl
  rw [hcompl, measure_compl measurableSet_Ioo (measure_ne_top μ _), hμ, measure_univ, tsub_self]

private lemma tsum_ofReal_one_sub_pow {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' i : ℕ, ENNReal.ofReal ((1 - x) ^ i) = ENNReal.ofReal (1 / x) := by
  have hnonneg : ∀ i : ℕ, 0 ≤ (1 - x) ^ i := fun i ↦ pow_nonneg (sub_nonneg.mpr hx.2.le) i
  have hsum : Summable (fun i : ℕ ↦ (1 - x) ^ i) :=
    summable_geometric_of_lt_one (sub_nonneg.mpr hx.2.le) (sub_lt_self 1 hx.1)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum,
    tsum_geometric_of_lt_one (sub_nonneg.mpr hx.2.le) (sub_lt_self 1 hx.1),
    sub_sub_cancel, one_div]

private lemma measurable_ofReal_one_sub_pow (i : ℕ) :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal ((1 - x) ^ i)) :=
  ENNReal.continuous_ofReal.measurable.comp
    ((continuous_const.sub continuous_id).pow i).measurable

private lemma ae_forall_mem_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {c : ℕ → Ω → ℝ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hc_meas : ∀ k, Measurable (c k))
    (hc_law : ∀ k, HasLaw (c k) μ P) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, c k ω ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ae_all_iff.2 fun k ↦ ?_
  rw [ae_iff]
  have hpre : {ω : Ω | c k ω ∉ Set.Ioo (0 : ℝ) 1} = (c k ⁻¹' Set.Ioo (0 : ℝ) 1)ᶜ := rfl
  have hmeas_pre : MeasurableSet (c k ⁻¹' Set.Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.preimage (hc_meas k)
  have hprob : P (c k ⁻¹' Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [← Measure.map_apply (hc_meas k) measurableSet_Ioo, (hc_law k).map_eq, hμ]
  rw [hpre, measure_compl hmeas_pre (measure_ne_top P _), hprob, measure_univ, tsub_self]

/-! ### Lemma 4: Survival tail bound and eventual upper bound on surviving markers -/

/-- Exact joint probability $\mathbb{P}(G_i \ge i,\, c_i \ge b)$ for $i \ge 1$ and
$b \in \mathbb{R}$, expressed as $\int_{[b, \infty)} (1 - x)^{i - 1}\,d\mu(x)$. -/
theorem prob_le_survival_and_ge_marker
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    {i : ℕ} (hc_law : HasLaw (c i) μ P)
    (hG_cond : HasCondDistrib (G i) (c i) shiftedGeometricKernel P)
    (hi : 1 ≤ i) (b : ℝ) :
    P {ω | i ≤ G i ω ∧ b ≤ c i ω} =
      ∫⁻ x in Set.Ici b, ENNReal.ofReal ((1 - x) ^ (i - 1)) ∂μ := by
  have hμ_prob : IsProbabilityMeasure μ := hc_law.isProbabilityMeasure_iff.1 ‹_›
  have hpair := hasLaw_pair (c := fun _ ↦ c i) (G := fun _ ↦ G i)
    (fun _ ↦ hc_law) (fun _ ↦ hG_cond) i
  let E : Set (ℝ × ℕ) := Set.Ici b ×ˢ Set.Ici i
  have hE : MeasurableSet E := measurableSet_Ici.prod measurableSet_Ici
  have hpre : {ω : Ω | i ≤ G i ω ∧ b ≤ c i ω} = (fun ω ↦ (c i ω, G i ω)) ⁻¹' E := by
    ext ω
    simp [E, and_comm]
  rw [hpre, ← Measure.map_apply_of_aemeasurable hpair.aemeasurable hE, hpair.map_eq,
    Measure.compProd_apply_prod measurableSet_Ici measurableSet_Ici]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_mem_Ioo_of_measure_eq_one hμ)] with x hx
  have hset : Set.Ici i = {m : ℕ | (i - 1) + 1 ≤ m} := by
    ext m
    simp only [Set.mem_Ici, Set.mem_ofPred_eq]
    omega
  rw [hset, shiftedGeometricKernel_Ici_succ hx.1 hx.2.le (i - 1)]

/-- Summability bound $\sum_{i=1}^\infty \mathbb{P}(G_i \ge i,\, c_i \ge b) \le \frac{1}{b}$ for
any threshold $b > 0$. -/
theorem tsum_prob_le_survival_and_ge_marker_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    {b : ℝ} (hb : 0 < b) :
    ∑' i : ℕ, P {ω | (i + 1) ≤ G (i + 1) ω ∧ b ≤ c (i + 1) ω} ≤ ENNReal.ofReal (1 / b) := by
  have hμ_prob : IsProbabilityMeasure μ := (hc_law 0).isProbabilityMeasure_iff.1 ‹_›
  have hterm : ∀ i : ℕ,
      P {ω | (i + 1) ≤ G (i + 1) ω ∧ b ≤ c (i + 1) ω} =
        ∫⁻ x in Set.Ici b, ENNReal.ofReal ((1 - x) ^ i) ∂μ := by
    intro i
    simpa using prob_le_survival_and_ge_marker hμ (hc_law (i + 1)) (hG_cond (i + 1))
      (Nat.le_add_left 1 i) b
  simp_rw [hterm]
  rw [← lintegral_tsum (fun i ↦ (measurable_ofReal_one_sub_pow i).aemeasurable)]
  have hmono :
      ∫⁻ x in Set.Ici b, ∑' i : ℕ, ENNReal.ofReal ((1 - x) ^ i) ∂μ ≤
        ∫⁻ _ in Set.Ici b, ENNReal.ofReal (1 / b) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_mem_Ioo_of_measure_eq_one hμ),
      ae_restrict_mem measurableSet_Ici] with x hx hxb
    rw [tsum_ofReal_one_sub_pow hx]
    exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hb hxb)
  refine hmono.trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  calc
    ENNReal.ofReal (1 / b) * μ (Set.Ici b)
        ≤ ENNReal.ofReal (1 / b) * μ Set.univ := by
      gcongr
      exact Set.subset_univ _
    _ = ENNReal.ofReal (1 / b) := by simp

/-- Finiteness of $\sum_{i=1}^\infty \mathbb{P}(G_i \ge i,\, c_i \ge b)$ for any threshold $b > 0$.
-/
theorem tsum_prob_le_survival_and_ge_marker_ne_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    {b : ℝ} (hb : 0 < b) :
    ∑' i : ℕ, P {ω | (i + 1) ≤ G (i + 1) ω ∧ b ≤ c (i + 1) ω} ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (tsum_prob_le_survival_and_ge_marker_le hμ hc_law hG_cond hb)

/-- For any $b > 0$, almost surely there exists $n \in \mathbb{N}$ such that every
individual $i \ge n$ surviving at least $i$ steps has genetic marker $c_i < b$. -/
theorem ae_eventually_lt_of_le_survival
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    {b : ℝ} (hb0 : 0 < b) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, ∀ i : ℕ, n ≤ i → i ≤ G i ω → c i ω < b := by
  let E : ℕ → Set Ω := fun i ↦ {ω | (i + 1) ≤ G (i + 1) ω ∧ b ≤ c (i + 1) ω}
  have hlimsup_zero : P (Filter.limsup E Filter.atTop) = 0 :=
    MeasureTheory.measure_limsup_atTop_eq_zero
      (tsum_prob_le_survival_and_ge_marker_ne_top hμ hc_law hG_cond hb0)
  have hae : ∀ᵐ ω ∂P, ω ∉ Filter.limsup E Filter.atTop := by
    rw [ae_iff]
    have hset : {ω : Ω | ¬ (ω ∉ Filter.limsup E Filter.atTop)} = Filter.limsup E Filter.atTop := by
      ext ω
      simp
    rw [hset, hlimsup_zero]
  filter_upwards [hae] with ω hω
  simp only [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
    Set.mem_iInter, Set.mem_iUnion, exists_prop] at hω
  push Not at hω
  rcases hω with ⟨m, hm⟩
  refine ⟨m + 1, fun i hi hiG ↦ ?_⟩
  have hnot := hm (i - 1) (by omega)
  have hsucc : (i - 1) + 1 = i := by omega
  simp only [E, Set.mem_ofPred_eq, hsucc, not_and, not_le] at hnot
  exact hnot hiG

/-! ### Theorem 3: Infinitely many survivors and unique accumulation point at 0 -/

private lemma prob_le_survival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    {i : ℕ} (hc_law : HasLaw (c i) μ P)
    (hG_cond : HasCondDistrib (G i) (c i) shiftedGeometricKernel P)
    (hi : 1 ≤ i) :
    P {ω | i ≤ G i ω} = ∫⁻ x, ENNReal.ofReal ((1 - x) ^ (i - 1)) ∂μ := by
  have hμ_prob : IsProbabilityMeasure μ := hc_law.isProbabilityMeasure_iff.1 ‹_›
  have hpair := hasLaw_pair (c := fun _ ↦ c i) (G := fun _ ↦ G i)
    (fun _ ↦ hc_law) (fun _ ↦ hG_cond) i
  let E : Set (ℝ × ℕ) := Set.univ ×ˢ Set.Ici i
  have hE : MeasurableSet E := MeasurableSet.univ.prod measurableSet_Ici
  have hpre : {ω : Ω | i ≤ G i ω} = (fun ω ↦ (c i ω, G i ω)) ⁻¹' E := by
    ext ω
    simp [E]
  rw [hpre, ← Measure.map_apply_of_aemeasurable hpair.aemeasurable hE, hpair.map_eq,
    Measure.compProd_apply_prod MeasurableSet.univ measurableSet_Ici, Measure.restrict_univ]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_of_measure_eq_one hμ] with x hx
  have hset : Set.Ici i = {m : ℕ | (i - 1) + 1 ≤ m} := by
    ext m
    simp only [Set.mem_Ici, Set.mem_ofPred_eq]
    omega
  rw [hset, shiftedGeometricKernel_Ici_succ hx.1 hx.2.le (i - 1)]

private lemma ae_forall_eventually_lt_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P) :
    ∀ᵐ ω ∂P, ∀ m : ℕ,
      ∃ n : ℕ, ∀ i : ℕ, n ≤ i → i ≤ G i ω → c i ω < 1 / (m + 2 : ℝ) := by
  refine ae_all_iff.2 fun m ↦ ?_
  have hm0 : (0 : ℝ) < 1 / (m + 2 : ℝ) := one_div_pos.mpr (by positivity)
  exact ae_eventually_lt_of_le_survival hμ hc_law hG_cond hm0

/-- When $\mathbb{E}[1/C] = +\infty$, almost surely $G_k \ge k$ holds for infinitely many
$k \in \mathbb{N}$. -/
theorem ae_frequently_le_survival
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    (h_not_int : ¬ Integrable (fun x : ℝ ↦ 1 / x) μ) :
    ∀ᵐ ω ∂P, ∃ᶠ k in Filter.atTop, k ≤ G k ω := by
  have hP_prob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hμ_prob : IsProbabilityMeasure μ := (hc_law 0).isProbabilityMeasure_iff.1 hP_prob
  let E : ℕ → Set Ω := fun k ↦ {ω | (k + 1) ≤ G (k + 1) ω}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    measurableSet_le measurable_const (hG_meas (k + 1))
  have hindep1 : iIndepFun (fun k ω ↦ (c (k + 1) ω, G (k + 1) ω)) P :=
    hindep.precomp (fun a b h ↦ Nat.succ.inj h)
  have hE_indep : iIndepSet E P := by
    rw [iIndepSet_iff]
    intro s f hf
    refine hindep1.meas_biInter fun k hk ↦ ?_
    refine MeasurableSpace.generateFrom_le ?_ (f k) (hf k hk)
    rintro t rfl
    exact ⟨Set.univ ×ˢ Set.Ici (k + 1), MeasurableSet.univ.prod measurableSet_Ici,
      by ext ω; simp [E]⟩
  have hterm : ∀ k : ℕ, P (E k) = ∫⁻ x, ENNReal.ofReal ((1 - x) ^ k) ∂μ := by
    intro k
    simpa [E] using prob_le_survival hμ (hc_law (k + 1)) (hG_cond (k + 1)) (Nat.le_add_left 1 k)
  have hsum_eq : ∑' k : ℕ, P (E k) = ∫⁻ x, ENNReal.ofReal (1 / x) ∂μ := by
    simp_rw [hterm]
    rw [← lintegral_tsum (fun k ↦ (measurable_ofReal_one_sub_pow k).aemeasurable)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_measure_eq_one hμ] with x hx
    exact tsum_ofReal_one_sub_pow hx
  have haesm : AEStronglyMeasurable (fun x : ℝ ↦ 1 / x) μ :=
    (measurable_const.div measurable_id).aestronglyMeasurable
  have h_not_fin : ¬ HasFiniteIntegral (fun x : ℝ ↦ 1 / x) μ :=
    fun hfin ↦ h_not_int ⟨haesm, hfin⟩
  have henorm_top : (∫⁻ x : ℝ, ‖1 / x‖ₑ ∂μ) = ⊤ :=
    top_le_iff.1 (not_lt.1 h_not_fin)
  have hofReal_eq_enorm : (∫⁻ x : ℝ, ENNReal.ofReal (1 / x) ∂μ) = ∫⁻ x : ℝ, ‖1 / x‖ₑ ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_measure_eq_one hμ] with x hx
    exact (Real.eNorm_of_nonneg (one_div_pos.mpr hx.1).le).symm
  have hsum_top : (∑' k : ℕ, P (E k)) = ⊤ :=
    hsum_eq.trans (hofReal_eq_enorm.trans henorm_top)
  have hlimsup_one : P (Filter.limsup E Filter.atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one hE_meas hE_indep hsum_top
  have hlimsup_meas : MeasurableSet (Filter.limsup E Filter.atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun _ ↦ hE_meas k
  have hae_limsup : ∀ᵐ ω ∂P, ω ∈ Filter.limsup E Filter.atTop := by
    rw [ae_iff]
    have hcompl : {ω : Ω | ω ∉ Filter.limsup E Filter.atTop} = (Filter.limsup E Filter.atTop)ᶜ :=
      rfl
    rw [hcompl, measure_compl hlimsup_meas (measure_ne_top P _),
      hlimsup_one, measure_univ, tsub_self]
  filter_upwards [hae_limsup] with ω hω
  simp only [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
    Set.mem_iInter, Set.mem_iUnion, exists_prop] at hω
  rw [Filter.frequently_atTop]
  intro N
  rcases hω N with ⟨k, hkN, hkE⟩
  exact ⟨k + 1, by omega, hkE⟩

/-- Almost surely, along the surviving indices $i$ satisfying $G_i \ge i$, the genetic markers
$c_i$ converge to $0$. -/
theorem ae_tendsto_marker_along_survival
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hc_meas : ∀ k, Measurable (c k))
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ n : ℕ, ∀ i : ℕ, n ≤ i → i ≤ G i ω → |c i ω| < ε := by
  have hae_mem := ae_forall_mem_Ioo hμ hc_meas hc_law
  have hae_lt := ae_forall_eventually_lt_inv hμ hc_law hG_cond
  filter_upwards [hae_mem, hae_lt] with ω hω_mem hω_lt ε hε
  rcases exists_nat_one_div_lt hε with ⟨m, hm⟩
  rcases hω_lt m with ⟨n, hn⟩
  refine ⟨n, fun i hni hiG ↦ ?_⟩
  rw [abs_of_pos (hω_mem i).1]
  have hlt1 : (1 : ℝ) / (m + 2 : ℝ) < 1 / (m + 1 : ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact (hn i hni hiG).trans (hlt1.trans hm)

/-- When $\mathbb{E}[1/C] = +\infty$, almost surely the random set `limitMarkerSet c G ω` of
surviving genetic markers has $0$ as its unique accumulation point. -/
theorem ae_accPt_limitMarkerSet_eq_singleton_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    (h_not_int : ¬ Integrable (fun x : ℝ ↦ 1 / x) μ) :
    ∀ᵐ ω ∂P, {x : ℝ | AccPt x (Filter.principal (limitMarkerSet c G ω))} = {0} := by
  have hP_prob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hae_mem := ae_forall_mem_Ioo hμ hc_meas hc_law
  have hae_freq := ae_frequently_le_survival hμ hG_meas hindep hc_law hG_cond h_not_int
  have hae_tend := ae_tendsto_marker_along_survival hμ hc_meas hc_law hG_cond
  filter_upwards [hae_mem, hae_freq, hae_tend] with ω hω_mem hω_freq hω_tend
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hx0
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · rw [accPt_iff_nhds] at hx
      rcases hx (Set.Iio 0) (isOpen_Iio.mem_nhds hx_neg) with ⟨y, ⟨hy_neg, hy_mem⟩, _⟩
      rw [mem_limitMarkerSet_iff] at hy_mem
      rcases hy_mem with ⟨k, _, rfl⟩
      exact absurd (hω_mem k).1 (not_lt.mpr hy_neg.le)
    · exact hx0 rfl
    · rcases hω_tend (x / 2) (half_pos hx_pos) with ⟨n, hn⟩
      let S : Set ℝ := Set.Ioi (x / 2) ∩ limitMarkerSet c G ω
      have hS_sub : S ⊆ ((Finset.range n).image (fun k ↦ c k ω) : Set ℝ) := by
        intro y ⟨hy_gt, hy_mem⟩
        rw [mem_limitMarkerSet_iff] at hy_mem
        rcases hy_mem with ⟨k, hkG, rfl⟩
        have hkn : k < n := by
          by_contra hnk
          have hlt := hn k (not_lt.mp hnk) hkG
          rw [abs_of_pos (hω_mem k).1] at hlt
          exact absurd hlt (not_lt.mpr hy_gt.le)
        exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hkn))
      have hS_fin : S.Finite := (Finset.finite_toSet _).subset hS_sub
      let F : Set ℝ := S \ {x}
      have hF_closed : IsClosed F := (hS_fin.subset Set.sdiff_subset).isClosed
      have hxF : x ∉ F := by simp [F]
      have hU : Set.Ioi (x / 2) ∩ Fᶜ ∈ 𝓝 x :=
        Filter.inter_mem (Ioi_mem_nhds (half_lt_self hx_pos)) (hF_closed.compl_mem_nhds hxF)
      rw [accPt_iff_nhds] at hx
      rcases hx (Set.Ioi (x / 2) ∩ Fᶜ) hU with ⟨y, ⟨⟨hy_gt, hy_notF⟩, hy_mem⟩, hyx⟩
      exact hy_notF ⟨⟨hy_gt, hy_mem⟩, hyx⟩
  · rintro rfl
    rw [accPt_iff_nhds]
    intro U hU
    rcases Metric.mem_nhds_iff.1 hU with ⟨ε, hε, hball⟩
    rcases hω_tend ε hε with ⟨n, hn⟩
    rcases Filter.frequently_atTop.1 hω_freq n with ⟨k, hkn, hkG⟩
    refine ⟨c k ω, ⟨hball ?_, (mem_limitMarkerSet_iff c G ω (c k ω)).2 ⟨k, hkG, rfl⟩⟩,
      ne_of_gt (hω_mem k).1⟩
    simpa [Real.dist_eq] using hn k hkn hkG

/-- Almost surely, for every threshold $b > 0$, only finitely many surviving pairs $(k, c_k)$
with $G_k \ge k$ satisfy $c_k \ge b$. -/
theorem ae_locallyFinite_limitPointMeasure_slab
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P) :
    ∀ᵐ ω ∂P, ∀ {b : ℝ}, 0 < b →
      {p : ℕ × ℝ | p.1 ≤ G p.1 ω ∧ c p.1 ω = p.2 ∧ b ≤ p.2}.Finite := by
  have hae_lt := ae_forall_eventually_lt_inv hμ hc_law hG_cond
  filter_upwards [hae_lt] with ω hω_lt b hb
  rcases exists_nat_one_div_lt hb with ⟨m, hm⟩
  rcases hω_lt m with ⟨n, hn⟩
  refine (Finset.finite_toSet ((Finset.range n).image (fun k ↦ (k, c k ω)))).subset ?_
  rintro ⟨k, y⟩ ⟨hkG, hy, hbk⟩
  dsimp only at hkG hy hbk
  subst hy
  have hkn : k < n := by
    by_contra hnk
    have hlt1 : (1 : ℝ) / (m + 2 : ℝ) < 1 / (m + 1 : ℝ) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hlt := (hn k (not_lt.mp hnk) hkG).trans (hlt1.trans hm)
    exact absurd hlt (not_lt.mpr hbk)
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hkn))

/-! ### Intended-domain non-vacuity witness -/

private lemma not_integrable_inv_uniformMeasure_zero_half :
    ¬ Integrable (fun x : ℝ ↦ 1 / x) (TauCeti.Probability.uniformMeasure 0 (1 / 2)) := by
  intro hint
  rw [TauCeti.Probability.uniformMeasure_eq_smul] at hint
  have hne : (ENNReal.ofReal (1 / 2 - 0))⁻¹ ≠ 0 := by simp
  have htop : (ENNReal.ofReal (1 / 2 - 0))⁻¹ ≠ ⊤ := by simp
  have hIoc : IntegrableOn (fun x : ℝ ↦ 1 / x) (Set.Ioc 0 (1 / 2)) :=
    (integrable_smul_measure hne htop).1 hint
  have hbound : ∀ n : ℕ, (n : ℝ) * Real.log 2 ≤ ∫ x in Set.Ioc 0 (1 / 2), 1 / x := by
    intro n
    let a : ℝ := 1 / (2 ^ (n + 1) : ℝ)
    have ha_pos : 0 < a := by positivity
    have ha_le : a ≤ 1 / 2 := by
      have hpow : (2 : ℝ) ≤ 2 ^ (n + 1) := by
        exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero n) 2
      exact one_div_le_one_div_of_le (by norm_num) hpow
    have hsub : Set.Ioc a (1 / 2) ⊆ Set.Ioc 0 (1 / 2) :=
      Set.Ioc_subset_Ioc_left ha_pos.le
    have hnonneg : ∀ x ∈ Set.Ioc 0 (1 / 2), 0 ≤ (1 : ℝ) / x := fun x hx ↦
      (one_div_pos.mpr hx.1).le
    have hle : ∫ x in Set.Ioc a (1 / 2), 1 / x ≤ ∫ x in Set.Ioc 0 (1 / 2), 1 / x :=
      setIntegral_mono_set hIoc (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg)
        (Filter.Eventually.of_forall fun _ hx ↦ hsub hx)
    rw [← intervalIntegral.integral_of_le ha_le,
      integral_one_div_of_pos ha_pos (by norm_num)] at hle
    have hdiv : (1 / 2 : ℝ) / a = (2 : ℝ) ^ n := by
      dsimp only [a]
      field_simp
      ring
    rw [hdiv, Real.log_pow] at hle
    exact hle
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases exists_nat_gt ((∫ x in Set.Ioc 0 (1 / 2), 1 / x) / Real.log 2) with ⟨N, hN⟩
  have hlt : ∫ x in Set.Ioc 0 (1 / 2), 1 / x < (N : ℝ) * Real.log 2 :=
    (div_lt_iff₀ hlog_pos).1 hN
  exact absurd (hbound N) (not_le.mpr hlt)

/-- Intended-domain non-vacuity witness: on `CanonicalOmega` with marker distribution
`C ~ \mathrm{Unif}(0, 1/2)`, all hypotheses of `ae_accPt_limitMarkerSet_eq_singleton_zero` hold,
and the surviving genetic markers accumulate almost surely uniquely at `0`. -/
theorem exists_intendedDomain_accumulationPoint :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ),
      μ (Set.Ioo (0 : ℝ) 1) = 1 ∧
      (∀ k, Measurable (c k)) ∧
      (∀ k, Measurable (G k)) ∧
      iIndepFun (fun k ω ↦ (c k ω, G k ω)) P ∧
      (∀ k, HasLaw (c k) μ P) ∧
      (∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P) ∧
      ¬ Integrable (fun x : ℝ ↦ 1 / x) μ ∧
      (∀ᵐ ω ∂P, {x : ℝ | AccPt x (Filter.principal (limitMarkerSet c G ω))} = {0}) := by
  let μ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 (1 / 2)
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hμ₀_Ioo : μ₀ (Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioc 0 (1 / 2) = Set.Ioc 0 (1 / 2) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun ⟨hx0, hx1⟩ ↦ ⟨⟨hx0, by linarith⟩, ⟨hx0, hx1⟩⟩⟩
    rw [hinter, Real.volume_Ioc]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  have h_not_int : ¬ Integrable (fun x : ℝ ↦ 1 / x) μ₀ :=
    not_integrable_inv_uniformMeasure_zero_half
  have hacc := ae_accPt_limitMarkerSet_eq_singleton_zero
    hμ₀_Ioo measurable_canonicalMarker measurable_canonicalSurvival
    (iIndepFun_canonical μ₀) (hasLaw_canonicalMarker μ₀)
    (hasCondDistrib_canonicalSurvival μ₀) h_not_int
  exact ⟨CanonicalOmega, inferInstance, canonicalMeasure μ₀,
    isProbabilityMeasure_canonicalMeasure μ₀, μ₀, hμ₀_prob,
    canonicalMarker, canonicalSurvival, hμ₀_Ioo,
    measurable_canonicalMarker, measurable_canonicalSurvival,
    iIndepFun_canonical μ₀, hasLaw_canonicalMarker μ₀,
    hasCondDistrib_canonicalSurvival μ₀, h_not_int, hacc⟩

end Papers.arxiv_2307_09940
