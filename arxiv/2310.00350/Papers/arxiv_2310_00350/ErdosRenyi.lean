module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.ErdosRenyi.Components
public import Papers.arxiv_2310_00350.ErdosRenyi.Moments
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Papers.arxiv_2310_00350.ErdosRenyi.Asymptotics
import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Connectivity Thresholds for $G^{(k)}(n, p)$ and $G(n, p)$

This module completes the formalization of Section 6.1 and Appendix A of Bobrowski–Skraba
(`arXiv:2310.00350v1`) for the Erdős–Rényi random graph $G(n, p)$, building on the deterministic
component-counting infrastructure in `Papers.arxiv_2310_00350.ErdosRenyi.Components`, the exact
first/second moment and Cayley spanning-tree bounds in
`Papers.arxiv_2310_00350.ErdosRenyi.Moments`, and the asymptotic moment estimates in
`Papers.arxiv_2310_00350.ErdosRenyi.Asymptotics`.

## Main declarations

- `Papers.arxiv_2310_00350.tendsto_erdosRenyi_kCluster_connected_one`:
  **Theorem 6.2 (`thm:pt_er`), 1-branch** — when
  $\Lambda = np = \frac{1}{k}(\log n + (k - 1)\log\log n) + w(n)$ with $w(n) \to \infty$ and
  $w(n) = o(\log\log n)$, $\mathbb{P}(G^{(k)}(n, p) \text{ is connected}) \to 1$.
- `Papers.arxiv_2310_00350.tendsto_erdosRenyi_kCluster_connected_zero`:
  **Theorem 6.2 (`thm:pt_er`), 0-branch** — when
  $\Lambda = np = \frac{1}{k}(\log n + (k - 1)\log\log n) - w(n)$ with $w(n) \to \infty$ and
  $w(n) = o(\log\log n)$, $\mathbb{P}(G^{(k)}(n, p) \text{ is connected}) \to 0$.
- `Papers.arxiv_2310_00350.erdosRenyiMeasure_real_connected_mono`:
  stochastic monotonicity of $\mathbb{P}(G(n, p) \text{ is connected})$ in $p \in [0, 1]$.
- `Papers.arxiv_2310_00350.tendsto_erdosRenyi_connected_one`,
  `Papers.arxiv_2310_00350.tendsto_erdosRenyi_connected_zero`:
  **Theorem 6.1 (`thm:rg_conn`, $G(n, p)$ half)** — sharp connectivity threshold at
  $\Lambda = \log n \pm w(n)$ for arbitrary $w(n) \to \infty$, obtained by specializing
  Theorem 6.2 to $k = 1$ and extending to arbitrary $w(n) \to \infty$ via monotone coupling.

## Source correspondence

- `main.tex` Section 6.1 (`thm:rg_conn`, lines 479–485):
  `tendsto_erdosRenyi_connected_one`, `tendsto_erdosRenyi_connected_zero`.
- `main.tex` Section 6.1 (`thm:pt_er`, lines 496–503) and Appendix A (lines 598–647):
  `tendsto_erdosRenyi_kCluster_connected_one`, `tendsto_erdosRenyi_kCluster_connected_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Topology

section ConnectivityThresholds

/-! ### Finite-graph measurability, integrability, and Markov helpers -/

private lemma measurableSet_sg {V : Type*} [Finite V] (s : Set (SimpleGraph V)) :
    MeasurableSet s := by
  change MeasurableSet[inferInstance] s
  rw [measurableSpace_simpleGraph_eq_top]
  trivial

private lemma integrable_sg {V : Type*} [Finite V] {μ : Measure (SimpleGraph V)}
    [IsFiniteMeasure μ] (f : SimpleGraph V → ℝ) : Integrable f μ := by
  have _ : MeasurableSingletonClass (SimpleGraph V) := ⟨fun _ ↦ measurableSet_sg _⟩
  exact Integrable.of_finite

private lemma integral_finset_sum_sg {V ι : Type*} [Finite V]
    {μ : Measure (SimpleGraph V)} [IsFiniteMeasure μ] (s : Finset ι)
    (f : ι → SimpleGraph V → ℝ) :
    ∫ G, (∑ i ∈ s, f i G) ∂μ = ∑ i ∈ s, ∫ G, f i G ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (integrable_sg _) (integrable_sg _), ih]

private lemma markov_nat_ge (n : ℕ) (p : unitInterval) (N : SimpleGraph (Fin n) → ℕ)
    {a : ℝ} (ha : 0 < a) :
    (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | a ≤ (N G : ℝ)} ≤
      (∫ G, (N G : ℝ) ∂erdosRenyiMeasure (Fin n) p) / a := by
  let μ := erdosRenyiMeasure (Fin n) p
  let S : Set (SimpleGraph (Fin n)) := {G | a ≤ (N G : ℝ)}
  rw [le_div_iff₀ ha, mul_comm]
  have h1 : a * μ.real S = ∫ G, S.indicator (fun _ ↦ a) G ∂μ := by
    rw [integral_indicator (measurableSet_sg S), setIntegral_const, smul_eq_mul, mul_comm]
  rw [h1]
  refine integral_mono (integrable_sg _) (integrable_sg _) fun G ↦ ?_
  by_cases hG : G ∈ S
  · simp only [Set.indicator_of_mem hG]
    exact hG
  · simp only [Set.indicator_of_notMem hG]
    exact Nat.cast_nonneg _

private lemma tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop

private lemma tendsto_pow_log_mul_rpow_neg_atTop (m : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-α)) atTop (𝓝 0) := by
  have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) α hα).comp
    tendsto_log_nat_atTop
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with n hn1 hlog
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  simp only [Function.comp_apply]
  rw [Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm (-α)]

private lemma tendsto_log_log_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).comp
    tendsto_log_log_nat_atTop
  refine h0.congr' ?_
  filter_upwards [tendsto_log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hlog
  simp only [Function.comp_apply, Real.rpow_one, neg_mul, one_mul, Real.exp_neg,
    Real.exp_log hlog, div_eq_mul_inv]

/-! ### Theorem 6.2 (`thm:pt_er`): $k$-cluster connectivity threshold for $G^{(k)}(n, p)$ -/

/-- **Theorem 6.2 (`thm:pt_er`), 1-branch**: for `k ≥ 1`, if $w(n) \to \infty$ with
$w(n) = o(\log\log n)$ and eventually
$n p_n = \frac{1}{k}(\log n + (k - 1)\log\log n) + w(n)$, then
$\mathbb{P}(G^{(k)}(n, p_n) \text{ is connected}) \to 1$. -/
theorem tendsto_erdosRenyi_kCluster_connected_one {k : ℕ} (hk : 1 ≤ k)
    {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop)
    (hw_o : Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) =
        (1 / (k : ℝ)) * (Real.log (n : ℝ) + ((k : ℝ) - 1) * Real.log (Real.log (n : ℝ))) + w n) :
    Tendsto (fun n : ℕ ↦
      (erdosRenyiMeasure (Fin n) (p n)).real {G | (G.kClusterSubgraph k).Connected})
      atTop (𝓝 1) := by
  have hEk_zero : Tendsto (fun n : ℕ ↦
      ∫ G, (numComponentsOfSize G k : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)) atTop (𝓝 0) := by
    obtain ⟨C, hC_pos, hC_ev⟩ := eventually_expected_k_le hk hw_o hp
    have hexp_zero : Tendsto (fun n : ℕ ↦ C * Real.exp (-(k : ℝ) * w n)) atTop (𝓝 0) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hneg : Tendsto (fun n : ℕ ↦ -(k : ℝ) * w n) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (hw_top.const_mul_atTop hk_pos)).congr fun n ↦ by
          simp [neg_mul]
      simpa using (tendsto_const_nhds (x := C)).mul (Real.tendsto_exp_atBot.comp hneg)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      hC_ev hexp_zero
  have hmid := tendsto_sum_mid_expected hk hw_o hp
  have hsmall := tendsto_sum_small_expected_div hk hw_o hp
  have hbad_zero : Tendsto (fun n : ℕ ↦
      (erdosRenyiMeasure (Fin n) (p n)).real {G | ¬ (G.kClusterSubgraph k).Connected})
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa using (hEk_zero.add hmid).add hsmall)
    filter_upwards [eventually_ge_atTop (max 1 (2 * k))] with n hn
    have hn1 : 1 ≤ n := le_of_max_le_left hn
    have h2k : 2 * k ≤ n := le_of_max_le_right hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let μ := erdosRenyiMeasure (Fin n) (p n)
    let Bad₁ : Set (SimpleGraph (Fin n)) :=
      ⋃ j ∈ Finset.Icc k (n / 2), {G | 1 ≤ (numComponentsOfSize G j : ℝ)}
    let Bad₂ : Set (SimpleGraph (Fin n)) :=
      {G | (n : ℝ) ≤ ((∑ j ∈ Finset.Icc 1 (k - 1), j * numComponentsOfSize G j : ℕ) : ℝ)}
    have hsub : {G : SimpleGraph (Fin n) | ¬ (G.kClusterSubgraph k).Connected} ⊆ Bad₁ ∪ Bad₂ := by
      intro G hG
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      apply hG
      refine kClusterSubgraph_connected_of_no_mid_of_small_lt G hk (by simpa using h2k) ?_ ?_
      · intro j hj
        by_contra hne
        apply hnot.1
        refine Set.mem_biUnion (by simpa using hj) ?_
        have : 1 ≤ numComponentsOfSize G j := Nat.pos_of_ne_zero hne
        exact_mod_cast this
      · have hlt : ((∑ j ∈ Finset.Icc 1 (k - 1), j * numComponentsOfSize G j : ℕ) : ℝ) < (n : ℝ) :=
          lt_of_not_ge hnot.2
        have hlt' : ∑ j ∈ Finset.Icc 1 (k - 1), j * numComponentsOfSize G j < n := by
          exact_mod_cast hlt
        simpa using hlt'
    have hB1 : μ.real Bad₁ ≤
        (∫ G, (numComponentsOfSize G k : ℝ) ∂μ) +
          ∑ j ∈ Finset.Icc (k + 1) (n / 2), ∫ G, (numComponentsOfSize G j : ℝ) ∂μ := by
      have hsplit : Finset.Icc k (n / 2) = insert k (Finset.Icc (k + 1) (n / 2)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      calc μ.real Bad₁
          ≤ ∑ j ∈ Finset.Icc k (n / 2), μ.real {G | 1 ≤ (numComponentsOfSize G j : ℝ)} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ j ∈ Finset.Icc k (n / 2), ∫ G, (numComponentsOfSize G j : ℝ) ∂μ :=
            Finset.sum_le_sum fun j _ ↦ (by
              simpa using markov_nat_ge n (p n) (fun G ↦ numComponentsOfSize G j) zero_lt_one)
        _ = (∫ G, (numComponentsOfSize G k : ℝ) ∂μ) +
              ∑ j ∈ Finset.Icc (k + 1) (n / 2), ∫ G, (numComponentsOfSize G j : ℝ) ∂μ := by
            rw [hsplit, Finset.sum_insert (by simp)]
    have hB2 : μ.real Bad₂ ≤
        (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℝ) * ∫ G, (numComponentsOfSize G j : ℝ) ∂μ) /
          (n : ℝ) := by
      have hmk := markov_nat_ge n (p n)
        (fun G ↦ ∑ j ∈ Finset.Icc 1 (k - 1), j * numComponentsOfSize G j) hn_pos
      have hint_eq :
          ∫ G, ((∑ j ∈ Finset.Icc 1 (k - 1), j * numComponentsOfSize G j : ℕ) : ℝ) ∂μ =
            ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℝ) * ∫ G, (numComponentsOfSize G j : ℝ) ∂μ := by
        simp_rw [Nat.cast_sum, Nat.cast_mul]
        rw [integral_finset_sum_sg]
        exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      rwa [hint_eq] at hmk
    calc μ.real {G | ¬ (G.kClusterSubgraph k).Connected}
        ≤ μ.real (Bad₁ ∪ Bad₂) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ μ.real Bad₁ + μ.real Bad₂ := measureReal_union_le Bad₁ Bad₂
      _ ≤ ((∫ G, (numComponentsOfSize G k : ℝ) ∂μ) +
            ∑ j ∈ Finset.Icc (k + 1) (n / 2), ∫ G, (numComponentsOfSize G j : ℝ) ∂μ) +
          (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℝ) * ∫ G, (numComponentsOfSize G j : ℝ) ∂μ) /
            (n : ℝ) := add_le_add hB1 hB2
  have h1sub : Tendsto (fun n : ℕ ↦
      1 - (erdosRenyiMeasure (Fin n) (p n)).real {G | ¬ (G.kClusterSubgraph k).Connected})
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad_zero
  refine h1sub.congr fun n ↦ ?_
  have hcompl : {G : SimpleGraph (Fin n) | ¬ (G.kClusterSubgraph k).Connected} =
      {G : SimpleGraph (Fin n) | (G.kClusterSubgraph k).Connected}ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_sg _)]
  ring

/-- **Theorem 6.2 (`thm:pt_er`), 0-branch**: for `k ≥ 1`, if $w(n) \to \infty$ with
$w(n) = o(\log\log n)$ and eventually
$n p_n = \frac{1}{k}(\log n + (k - 1)\log\log n) - w(n)$, then
$\mathbb{P}(G^{(k)}(n, p_n) \text{ is connected}) \to 0$. -/
theorem tendsto_erdosRenyi_kCluster_connected_zero {k : ℕ} (hk : 1 ≤ k)
    {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop)
    (hw_o : Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) =
        (1 / (k : ℝ)) * (Real.log (n : ℝ) + ((k : ℝ) - 1) * Real.log (Real.log (n : ℝ))) - w n) :
    Tendsto (fun n : ℕ ↦
      (erdosRenyiMeasure (Fin n) (p n)).real {G | (G.kClusterSubgraph k).Connected})
      atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun n ↦ -w n
  have hu_o : Tendsto (fun n : ℕ ↦ u n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) := by
    simpa [u, neg_div] using hw_o.neg
  have hp' : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) =
        (1 / (k : ℝ)) * (Real.log (n : ℝ) + ((k : ℝ) - 1) * Real.log (Real.log (n : ℝ))) + u n := by
    filter_upwards [hp] with n hn; simp only [u]; linarith
  have hEk_top : Tendsto (fun n : ℕ ↦
      ∫ G, (numComponentsOfSize G k : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)) atTop atTop := by
    obtain ⟨c, hc_pos, hc_ev⟩ := eventually_le_expected_k hk hu_o hp'
    have hexp_top : Tendsto (fun n : ℕ ↦ c * Real.exp (-(k : ℝ) * u n)) atTop atTop := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hpos : Tendsto (fun n : ℕ ↦ -(k : ℝ) * u n) atTop atTop := by
        simpa [u] using hw_top.const_mul_atTop hk_pos
      exact (Real.tendsto_exp_atTop.comp hpos).const_mul_atTop hc_pos
    exact tendsto_atTop_mono' atTop hc_ev hexp_top
  have hlim_p := tendsto_p_zero_of_lambda hk hu_o hp'
  have hNk_zero : Tendsto (fun n : ℕ ↦
      (erdosRenyiMeasure (Fin n) (p n)).real {G | numComponentsOfSize G k = 0}) atTop (𝓝 0) := by
    have hbound_zero : Tendsto (fun n : ℕ ↦
        (∫ G, (numComponentsOfSize G k : ℝ) ∂erdosRenyiMeasure (Fin n) (p n))⁻¹ +
          ((1 - (p n : ℝ)) ^ (-(k ^ 2 : ℤ)) - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦
          (∫ G, (numComponentsOfSize G k : ℝ) ∂erdosRenyiMeasure (Fin n) (p n))⁻¹) atTop (𝓝 0) :=
        hEk_top.inv_tendsto_atTop
      have h2 : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) ^ (-(k ^ 2 : ℤ)) - 1) atTop (𝓝 0) := by
        have h1p : Tendsto (fun n : ℕ ↦ 1 - (p n : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_p
        have hpow : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) ^ (-(k ^ 2 : ℤ))) atTop (𝓝 1) := by
          simpa using h1p.zpow₀ (-(k ^ 2 : ℤ)) (Or.inl one_ne_zero)
        simpa using hpow.sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound_zero
    filter_upwards [hlim_p.eventually (Iio_mem_nhds zero_lt_one),
      hEk_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hplt hEpos
    exact erdosRenyiMeasure_real_numComponentsOfSize_eq_zero_le n k hplt hEpos
  have hEk_div_n : Tendsto (fun n : ℕ ↦
      ((k : ℝ) * ∫ G, (numComponentsOfSize G k : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)) / (n : ℝ))
      atTop (𝓝 0) := by
    obtain ⟨C, hC_pos, hC_ev⟩ := eventually_expected_k_le hk hu_o hp'
    have hlog_div : Tendsto (fun n : ℕ ↦
        ((k : ℝ) * C) * (Real.log (n : ℝ) * (n : ℝ) ^ (-1 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (k : ℝ) * C)).mul
        (tendsto_pow_log_mul_rpow_neg_atTop 1 zero_lt_one)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg
      (mul_nonneg (Nat.cast_nonneg k) (integral_nonneg fun _ ↦ Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) ?_ hlog_div
    have hkw_o : Tendsto (fun n : ℕ ↦ (k : ℝ) * (w n / Real.log (Real.log (n : ℝ))))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (k : ℝ))).mul hw_o
    filter_upwards [hC_ev, eventually_ge_atTop 1,
      tendsto_log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      tendsto_log_log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      hkw_o.eventually (Iic_mem_nhds zero_lt_one)] with n hCn hn1 hlog hloglog hkw1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hkw_le : (k : ℝ) * w n ≤ Real.log (Real.log (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hkw1 hloglog.le
      have : (k : ℝ) * (w n / Real.log (Real.log (n : ℝ))) * Real.log (Real.log (n : ℝ)) =
          (k : ℝ) * w n := by field_simp [hloglog.ne']
      linarith
    have hexp_le : Real.exp (-(k : ℝ) * u n) ≤ Real.log (n : ℝ) := by
      calc Real.exp (-(k : ℝ) * u n) = Real.exp ((k : ℝ) * w n) := by simp [u]
        _ ≤ Real.exp (Real.log (Real.log (n : ℝ))) := Real.exp_le_exp.mpr hkw_le
        _ = Real.log (n : ℝ) := Real.exp_log hlog
    rw [Real.rpow_neg_one, div_eq_mul_inv]
    calc (k : ℝ) * (∫ G, (numComponentsOfSize G k : ℝ) ∂erdosRenyiMeasure (Fin n) (p n)) *
            (n : ℝ)⁻¹
        ≤ (k : ℝ) * (C * Real.exp (-(k : ℝ) * u n)) * (n : ℝ)⁻¹ := by gcongr
      _ ≤ (k : ℝ) * (C * Real.log (n : ℝ)) * (n : ℝ)⁻¹ := by gcongr
      _ = (k : ℝ) * C * (Real.log (n : ℝ) * (n : ℝ)⁻¹) := by ring
  have hmid := tendsto_sum_mid_expected hk hu_o hp'
  have hsmall := tendsto_sum_small_expected_div hk hu_o hp'
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using ((hNk_zero.add hmid).add hsmall).add hEk_div_n)
  filter_upwards [eventually_ge_atTop (max 1 (2 * k))] with n hn
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have h2k : 2 * k ≤ n := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let μ := erdosRenyiMeasure (Fin n) (p n)
  let Bad₀ : Set (SimpleGraph (Fin n)) := {G | numComponentsOfSize G k = 0}
  let Bad₁ : Set (SimpleGraph (Fin n)) :=
    ⋃ j ∈ Finset.Icc (k + 1) (n / 2), {G | 1 ≤ (numComponentsOfSize G j : ℝ)}
  let Bad₂ : Set (SimpleGraph (Fin n)) :=
    {G | (n : ℝ) ≤
      (((∑ j ∈ Finset.Icc 1 (k - 1), j * numComponentsOfSize G j) +
        k * numComponentsOfSize G k : ℕ) : ℝ)}
  have hsub : {G : SimpleGraph (Fin n) | (G.kClusterSubgraph k).Connected} ⊆
      Bad₀ ∪ Bad₁ ∪ Bad₂ := by
    intro G hG
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    refine not_kClusterSubgraph_connected_of_pos_of_small_lt G hk (by simpa using h2k) ?_ ?_ hG
    · exact Nat.pos_of_ne_zero hnot.1.1
    · have hmid0 : ∀ j ∈ Finset.Icc (k + 1) (n / 2), numComponentsOfSize G j = 0 := by
        intro j hj
        by_contra hne
        apply hnot.1.2
        refine Set.mem_biUnion hj ?_
        have : 1 ≤ numComponentsOfSize G j := Nat.pos_of_ne_zero hne
        exact_mod_cast this
      have hsplit : Finset.Icc 1 (n / 2) =
          Finset.Icc 1 (k - 1) ∪ {k} ∪ Finset.Icc (k + 1) (n / 2) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      have hd1 : Disjoint (Finset.Icc 1 (k - 1)) ({k} : Finset ℕ) := by
        rw [Finset.disjoint_right]; intro j hj h1
        have := Finset.mem_singleton.mp hj; have := Finset.mem_Icc.mp h1; omega
      have hd2 : Disjoint (Finset.Icc 1 (k - 1) ∪ {k}) (Finset.Icc (k + 1) (n / 2)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hj1 hj2; omega
      have hlt :
          (((∑ j ∈ Finset.Icc 1 (k - 1), j * numComponentsOfSize G j) +
            k * numComponentsOfSize G k : ℕ) : ℝ) < (n : ℝ) := lt_of_not_ge hnot.2
      have hlt' : (∑ j ∈ Finset.Icc 1 (k - 1), j * numComponentsOfSize G j) +
          k * numComponentsOfSize G k < n := by exact_mod_cast hlt
      have hmid_mul : ∑ j ∈ Finset.Icc (k + 1) (n / 2), j * numComponentsOfSize G j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hmid0 j hj, mul_zero]
      rw [Fintype.card_fin, hsplit, Finset.sum_union hd2, Finset.sum_union hd1,
        Finset.sum_singleton, hmid_mul, add_zero]
      exact hlt'
  have hB1 : μ.real Bad₁ ≤
      ∑ j ∈ Finset.Icc (k + 1) (n / 2), ∫ G, (numComponentsOfSize G j : ℝ) ∂μ := by
    calc μ.real Bad₁
        ≤ ∑ j ∈ Finset.Icc (k + 1) (n / 2), μ.real {G | 1 ≤ (numComponentsOfSize G j : ℝ)} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.Icc (k + 1) (n / 2), ∫ G, (numComponentsOfSize G j : ℝ) ∂μ :=
          Finset.sum_le_sum fun j _ ↦ (by
            simpa using markov_nat_ge n (p n) (fun G ↦ numComponentsOfSize G j) zero_lt_one)
  have hB2 : μ.real Bad₂ ≤
      (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℝ) * ∫ G, (numComponentsOfSize G j : ℝ) ∂μ) / (n : ℝ) +
        ((k : ℝ) * ∫ G, (numComponentsOfSize G k : ℝ) ∂μ) / (n : ℝ) := by
    have hmk := markov_nat_ge n (p n)
      (fun G ↦ (∑ j ∈ Finset.Icc 1 (k - 1), j * numComponentsOfSize G j) +
        k * numComponentsOfSize G k) hn_pos
    have hint_eq :
        ∫ G, (((∑ j ∈ Finset.Icc 1 (k - 1), j * numComponentsOfSize G j) +
            k * numComponentsOfSize G k : ℕ) : ℝ) ∂μ =
          (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℝ) * ∫ G, (numComponentsOfSize G j : ℝ) ∂μ) +
            (k : ℝ) * ∫ G, (numComponentsOfSize G k : ℝ) ∂μ := by
      simp_rw [Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
      rw [integral_add (integrable_sg _) (integrable_sg _), integral_finset_sum_sg,
        integral_const_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    rw [hint_eq, add_div] at hmk
    exact hmk
  calc μ.real {G | (G.kClusterSubgraph k).Connected}
      ≤ μ.real (Bad₀ ∪ Bad₁ ∪ Bad₂) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μ.real (Bad₀ ∪ Bad₁) + μ.real Bad₂ := measureReal_union_le _ _
    _ ≤ (μ.real Bad₀ + μ.real Bad₁) + μ.real Bad₂ :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ (μ.real Bad₀ + ∑ j ∈ Finset.Icc (k + 1) (n / 2), ∫ G, (numComponentsOfSize G j : ℝ) ∂μ) +
          ((∑ j ∈ Finset.Icc 1 (k - 1), (j : ℝ) * ∫ G, (numComponentsOfSize G j : ℝ) ∂μ) /
            (n : ℝ) + ((k : ℝ) * ∫ G, (numComponentsOfSize G k : ℝ) ∂μ) / (n : ℝ)) :=
        add_le_add (add_le_add le_rfl hB1) hB2
    _ = μ.real Bad₀ + ∑ j ∈ Finset.Icc (k + 1) (n / 2), ∫ G, (numComponentsOfSize G j : ℝ) ∂μ +
          (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℝ) * ∫ G, (numComponentsOfSize G j : ℝ) ∂μ) /
            (n : ℝ) + ((k : ℝ) * ∫ G, (numComponentsOfSize G k : ℝ) ∂μ) / (n : ℝ) := by ring

/-! ### Theorem 6.1 (`thm:rg_conn`, $G(n, p)$ half): Classical Erdős–Rényi connectivity threshold -/

/-- Stochastic monotonicity of graph connectivity under `ProbabilityTheory.erdosRenyiMeasure`:
if $p \le q$, then $\mathbb{P}(G(n, p) \text{ is connected}) \le
\mathbb{P}(G(n, q) \text{ is connected})$. -/
theorem erdosRenyiMeasure_real_connected_mono (n : ℕ) {p q : unitInterval} (hpq : p ≤ q) :
    (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | G.Connected} ≤
      (erdosRenyiMeasure (Fin n) q).real {G : SimpleGraph (Fin n) | G.Connected} := by
  rw [erdosRenyiMeasure_real_apply, erdosRenyiMeasure_real_apply]
  refine bernoulliHomMeasure_real_mono_of_isUpperSet hpq ?_ ?_
  · intro ω₁ ω₂ hle hconn
    have hgraph : edgeBoolEquiv (Fin n) ω₁ ≤ edgeBoolEquiv (Fin n) ω₂ := fun u v huv ↦ by
      rcases (edgeBoolEquiv_adj (Fin n) ω₁ u v).mp huv with ⟨hne, h1⟩
      exact (edgeBoolEquiv_adj (Fin n) ω₂ u v).mpr ⟨hne, Bool.le_iff_imp.mp (hle _) h1⟩
    exact hconn.mono hgraph
  · rw [measurableSpace_pi_bool_eq_top]; trivial

private lemma tendsto_sqrt_log_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (Real.log (n : ℝ)))) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  refine (h1.comp tendsto_log_log_nat_atTop).congr fun n ↦ ?_
  exact (Real.sqrt_eq_rpow _).symm

private lemma tendsto_min_sqrt_log_log_atTop {w : ℕ → ℝ} (hw : Tendsto w atTop atTop) :
    Tendsto (fun n : ℕ ↦ min (w n) (Real.sqrt (Real.log (Real.log (n : ℝ))))) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hw M
  obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp tendsto_sqrt_log_log_atTop M
  exact ⟨max N₁ N₂, fun n hn ↦ le_min (hN₁ n (le_of_max_le_left hn))
    (hN₂ n (le_of_max_le_right hn))⟩

private lemma tendsto_min_sqrt_log_log_o {w : ℕ → ℝ} (hw : Tendsto w atTop atTop) :
    Tendsto (fun n : ℕ ↦
      min (w n) (Real.sqrt (Real.log (Real.log (n : ℝ)))) / Real.log (Real.log (n : ℝ)))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt (Real.log (Real.log (n : ℝ))))⁻¹) atTop (𝓝 0) :=
    tendsto_sqrt_log_log_atTop.inv_tendsto_atTop
  refine squeeze_zero' ?_ ?_ hinv
  · filter_upwards [hw.eventually (eventually_ge_atTop (0 : ℝ)),
      tendsto_log_log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hw0 hll
    exact div_nonneg (le_min hw0 (Real.sqrt_nonneg _)) hll.le
  · filter_upwards [tendsto_log_log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hll
    have hsq : Real.sqrt (Real.log (Real.log (n : ℝ))) *
        Real.sqrt (Real.log (Real.log (n : ℝ))) = Real.log (Real.log (n : ℝ)) :=
      Real.mul_self_sqrt hll.le
    have hsqrt_pos : 0 < Real.sqrt (Real.log (Real.log (n : ℝ))) := Real.sqrt_pos.mpr hll
    calc min (w n) (Real.sqrt (Real.log (Real.log (n : ℝ)))) / Real.log (Real.log (n : ℝ))
        ≤ Real.sqrt (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right (min_le_right _ _) hll.le
      _ = (Real.sqrt (Real.log (Real.log (n : ℝ))))⁻¹ := by
          conv_lhs => rhs; rw [← hsq]
          rw [div_mul_eq_div_div, div_self hsqrt_pos.ne', one_div]

private def clampUnit (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

private lemma coe_clampUnit_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (clampUnit x : ℝ) = x := by
  simp [clampUnit, min_eq_right h1, max_eq_right h0]

/-- **Theorem 6.1 (`thm:rg_conn`), $G(n, p)$ 1-branch**: for any $w(n) \to \infty$, if eventually
$n p_n = \log n + w(n)$, then $\mathbb{P}(G(n, p_n) \text{ is connected}) \to 1$. -/
theorem tendsto_erdosRenyi_connected_one {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n : ℝ) = Real.log (n : ℝ) + w n) :
    Tendsto (fun n : ℕ ↦
      (erdosRenyiMeasure (Fin n) (p n)).real {G : SimpleGraph (Fin n) | G.Connected})
      atTop (𝓝 1) := by
  let w' : ℕ → ℝ := fun n ↦ min (w n) (Real.sqrt (Real.log (Real.log (n : ℝ))))
  let p' : ℕ → unitInterval := fun n ↦ clampUnit ((Real.log (n : ℝ) + w' n) / (n : ℝ))
  have hw'_top := tendsto_min_sqrt_log_log_atTop hw_top
  have hw'_o := tendsto_min_sqrt_log_log_o hw_top
  have hlog_div : Tendsto (fun n : ℕ ↦ 2 * Real.log (n : ℝ) * (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_pow_log_mul_rpow_neg_atTop 1 zero_lt_one)
  have hp'_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p' n : ℝ) =
        (1 / (1 : ℝ)) * (Real.log (n : ℝ) + ((1 : ℝ) - 1) * Real.log (Real.log (n : ℝ))) +
          w' n := by
    filter_upwards [eventually_ge_atTop 1,
      tendsto_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (0 : ℝ)),
      hw'_top.eventually (eventually_ge_atTop (0 : ℝ)),
      tendsto_log_log_div_log.eventually (Iic_mem_nhds zero_lt_one),
      hlog_div.eventually (Iic_mem_nhds zero_lt_one)]
      with n hn1 hlog1 hll0 hw'0 hll_le h2log_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hw'_le_log : w' n ≤ Real.log (n : ℝ) := by
      have hll_log : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
        have := (div_le_iff₀ hlog_pos).mp hll_le; linarith
      have hsqrt_le : Real.sqrt (Real.log (Real.log (n : ℝ))) ≤ Real.log (n : ℝ) := by
        have hsq : Real.sqrt (Real.log (Real.log (n : ℝ))) ^ 2 ≤ Real.log (n : ℝ) ^ 2 := by
          rw [Real.sq_sqrt hll0]; nlinarith
        exact le_of_pow_le_pow_left₀ (by decide) hlog_pos.le hsq
      exact (min_le_right _ _).trans hsqrt_le
    have h0 : 0 ≤ (Real.log (n : ℝ) + w' n) / (n : ℝ) := div_nonneg (by linarith) hn_pos.le
    have h1 : (Real.log (n : ℝ) + w' n) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      rw [Real.rpow_neg_one] at h2log_le
      have hmul := mul_le_mul_of_nonneg_right h2log_le hn_pos.le
      have hsimpl : 2 * Real.log (n : ℝ) * (n : ℝ)⁻¹ * (n : ℝ) = 2 * Real.log (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    have hcoe : (p' n : ℝ) = (Real.log (n : ℝ) + w' n) / (n : ℝ) := coe_clampUnit_of_mem h0 h1
    rw [hcoe]
    field_simp [hn_pos.ne']
    ring
  have hp'_lim : Tendsto (fun n : ℕ ↦
      (erdosRenyiMeasure (Fin n) (p' n)).real {G : SimpleGraph (Fin n) | G.Connected})
      atTop (𝓝 1) := by
    have h1 := tendsto_erdosRenyi_kCluster_connected_one (k := 1) le_rfl hw'_top hw'_o (by
      simpa using hp'_eq)
    refine h1.congr fun n ↦ ?_
    congr 1; ext G; exact kClusterSubgraph_one_connected_iff G
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp'_lim tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop 1, hp, hp'_eq] with n hn1 hpn hp'n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hle : p' n ≤ p n := by
    change (p' n : ℝ) ≤ (p n : ℝ)
    have hmul : (n : ℝ) * (p' n : ℝ) ≤ (n : ℝ) * (p n : ℝ) := by
      have : w' n ≤ w n := min_le_left _ _
      linarith
    exact le_of_mul_le_mul_left hmul hn_pos
  exact erdosRenyiMeasure_real_connected_mono n hle

/-- **Theorem 6.1 (`thm:rg_conn`), $G(n, p)$ 0-branch**: for any $w(n) \to \infty$, if eventually
$n p_n = \log n - w(n)$, then $\mathbb{P}(G(n, p_n) \text{ is connected}) \to 0$. -/
theorem tendsto_erdosRenyi_connected_zero {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n : ℝ) = Real.log (n : ℝ) - w n) :
    Tendsto (fun n : ℕ ↦
      (erdosRenyiMeasure (Fin n) (p n)).real {G : SimpleGraph (Fin n) | G.Connected})
      atTop (𝓝 0) := by
  let w' : ℕ → ℝ := fun n ↦ min (w n) (Real.sqrt (Real.log (Real.log (n : ℝ))))
  let p' : ℕ → unitInterval := fun n ↦ clampUnit ((Real.log (n : ℝ) - w' n) / (n : ℝ))
  have hw'_top := tendsto_min_sqrt_log_log_atTop hw_top
  have hw'_o := tendsto_min_sqrt_log_log_o hw_top
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_mul_rpow_neg_atTop 1 zero_lt_one
  have hp'_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p' n : ℝ) =
        (1 / (1 : ℝ)) * (Real.log (n : ℝ) + ((1 : ℝ) - 1) * Real.log (Real.log (n : ℝ))) -
          w' n := by
    filter_upwards [eventually_ge_atTop 1,
      tendsto_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (0 : ℝ)),
      hw'_top.eventually (eventually_ge_atTop (0 : ℝ)),
      tendsto_log_log_div_log.eventually (Iic_mem_nhds zero_lt_one),
      hlog_div.eventually (Iic_mem_nhds zero_lt_one)]
      with n hn1 hlog1 hll0 hw'0 hll_le hlog_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hw'_le_log : w' n ≤ Real.log (n : ℝ) := by
      have hll_log : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
        have := (div_le_iff₀ hlog_pos).mp hll_le; linarith
      have hsqrt_le : Real.sqrt (Real.log (Real.log (n : ℝ))) ≤ Real.log (n : ℝ) := by
        have hsq : Real.sqrt (Real.log (Real.log (n : ℝ))) ^ 2 ≤ Real.log (n : ℝ) ^ 2 := by
          rw [Real.sq_sqrt hll0]; nlinarith
        exact le_of_pow_le_pow_left₀ (by decide) hlog_pos.le hsq
      exact (min_le_right _ _).trans hsqrt_le
    have h0 : 0 ≤ (Real.log (n : ℝ) - w' n) / (n : ℝ) := div_nonneg (by linarith) hn_pos.le
    have h1 : (Real.log (n : ℝ) - w' n) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      rw [Real.rpow_neg_one] at hlog_le
      have hmul := mul_le_mul_of_nonneg_right hlog_le hn_pos.le
      have hsimpl : Real.log (n : ℝ) * (n : ℝ)⁻¹ * (n : ℝ) = Real.log (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    have hcoe : (p' n : ℝ) = (Real.log (n : ℝ) - w' n) / (n : ℝ) := coe_clampUnit_of_mem h0 h1
    rw [hcoe]
    field_simp [hn_pos.ne']
    ring
  have hp'_lim : Tendsto (fun n : ℕ ↦
      (erdosRenyiMeasure (Fin n) (p' n)).real {G : SimpleGraph (Fin n) | G.Connected})
      atTop (𝓝 0) := by
    have h0 := tendsto_erdosRenyi_kCluster_connected_zero (k := 1) le_rfl hw'_top hw'_o (by
      simpa using hp'_eq)
    refine h0.congr fun n ↦ ?_
    congr 1; ext G; exact kClusterSubgraph_one_connected_iff G
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hp'_lim
  filter_upwards [eventually_ge_atTop 1, hp, hp'_eq] with n hn1 hpn hp'n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hle : p n ≤ p' n := by
    change (p n : ℝ) ≤ (p' n : ℝ)
    have hmul : (n : ℝ) * (p n : ℝ) ≤ (n : ℝ) * (p' n : ℝ) := by
      have : w' n ≤ w n := min_le_left _ _
      linarith
    exact le_of_mul_le_mul_left hmul hn_pos
  exact erdosRenyiMeasure_real_connected_mono n hle

end ConnectivityThresholds

end Papers.arxiv_2310_00350
