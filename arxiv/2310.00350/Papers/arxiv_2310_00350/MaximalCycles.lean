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

public import Papers.arxiv_2310_00350.MaximalCycles.UpperBound
public import Papers.arxiv_2310_00350.MaximalCycles.LowerBound

/-!
# Maximal Cycles in $k$-Cluster Persistence on the Flat Torus (Theorem 6.6)

This module re-exports the maximal multiplicative persistence `torusKClusterMaxPi`
($\Pi^{(k)}_{\max}$), its Borel measurability `measurable_torusKClusterMaxPi`, and the upper and
lower scaling bounds from `MaximalCycles.UpperBound` and `MaximalCycles.LowerBound`, and combines
them into **Theorem 6.6** (`main.tex:567–573`, Appendix B `main.tex:662–714`) of Bobrowski–Skraba
(`arXiv:2310.00350v1`):

For every dimension $d \ge 1$, cluster size $k \ge 2$, and $\varepsilon > 0$,
$$
  \lim_{n \to \infty} \mathbb{P}\!\left(
    n^{\frac{1}{d(k-1)} - \varepsilon} \le \Pi^{(k)}_{\max} \le n^{\frac{1}{d(k-1)} + \varepsilon}
  \right) = 1
$$
under the rate-$n$ homogeneous Poisson point process on the $d$-dimensional flat torus
$\mathbb{T}^d$.

## Main declarations

- `Papers.arxiv_2310_00350.torusKClusterMaxPi`,
  `Papers.arxiv_2310_00350.measurable_torusKClusterMaxPi`:
  re-exported from `MaximalCycles.UpperBound`.
- `Papers.arxiv_2310_00350.tendsto_torusKClusterMaxPi_upper`,
  `Papers.arxiv_2310_00350.tendsto_torusKClusterMaxPi_lower`:
  upper- and lower-bound halves of Theorem 6.6.
- `Papers.arxiv_2310_00350.tendsto_torusKClusterMaxPi_scaling`:
  headline **Theorem 6.6** combining the upper and lower bounds.

## Source correspondence

- `main.tex` Section 6.3 (`Maximal Cycles`, lines 555–576) and Appendix B (lines 662–714):
  Theorem 6.6 (`tendsto_torusKClusterMaxPi_scaling`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Dynamics Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

section Theorem66

/-- **Theorem 6.6 (Maximal $\pi$-value scaling)** (`main.tex:567–573`, Appendix B
`main.tex:662–714`): under the rate-$n$ homogeneous Poisson point process on `FlatTorus d`, for
every $d \ge 1$, $k \ge 2$, and $\varepsilon > 0$,
$$\lim_{n \to \infty} \mathbb{P}\!\left(n^{\frac{1}{d(k-1)} - \varepsilon} \le \Pi^{(k)}_{\max}
  \le n^{\frac{1}{d(k-1)} + \varepsilon}\right) = 1.$$ -/
theorem tendsto_torusKClusterMaxPi_scaling {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | (n : ℝ) ^ (1 / ((d : ℝ) * ((k : ℝ) - 1)) - ε) ≤ torusKClusterMaxPi d k ω ∧
          torusKClusterMaxPi d k ω ≤ (n : ℝ) ^ (1 / ((d : ℝ) * ((k : ℝ) - 1)) + ε)})
      atTop (𝓝 1) := by
  have hlo := tendsto_torusKClusterMaxPi_lower hd hk hε
  have hhi := tendsto_torusKClusterMaxPi_upper hd hk hε
  have hcomb : Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | (n : ℝ) ^ (1 / ((d : ℝ) * ((k : ℝ) - 1)) - ε) ≤ torusKClusterMaxPi d k ω} +
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | torusKClusterMaxPi d k ω ≤ (n : ℝ) ^ (1 / ((d : ℝ) * ((k : ℝ) - 1)) + ε)} - 1)
      atTop (𝓝 1) := by
    simpa using (hlo.add hhi).sub_const 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcomb tendsto_const_nhds
    (Eventually.of_forall fun n ↦ ?_)
    (Eventually.of_forall fun n ↦ by
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d))))
  let μ := poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)
  let A : Set (PointConfig (FlatTorus d)) :=
    {ω | (n : ℝ) ^ (1 / ((d : ℝ) * ((k : ℝ) - 1)) - ε) ≤ torusKClusterMaxPi d k ω}
  let B : Set (PointConfig (FlatTorus d)) :=
    {ω | torusKClusterMaxPi d k ω ≤ (n : ℝ) ^ (1 / ((d : ℝ) * ((k : ℝ) - 1)) + ε)}
  have hAm : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_torusKClusterMaxPi d k)
  have hBm : MeasurableSet B :=
    measurableSet_le (measurable_torusKClusterMaxPi d k) measurable_const
  have hunion : μ.real (A ∩ B)ᶜ ≤ μ.real Aᶜ + μ.real Bᶜ := by
    rw [compl_inter]
    exact measureReal_union_le Aᶜ Bᶜ
  rw [probReal_compl_eq_one_sub (hAm.inter hBm), probReal_compl_eq_one_sub hAm,
    probReal_compl_eq_one_sub hBm] at hunion
  change μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B)
  linarith

end Theorem66

end Papers.arxiv_2310_00350
