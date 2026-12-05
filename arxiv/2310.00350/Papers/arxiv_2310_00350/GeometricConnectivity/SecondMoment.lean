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

public import Papers.arxiv_2310_00350.GeometricConnectivity.ComponentMoments
public import PaperLib.Probability.StochasticGeometry.ClusterConnectivityConjecture

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.SpecialFunctions.Exp.Negative

/-!
# Second-Moment Component Bounds, Proposition 6.3, and Subcritical Disconnection on $\mathbb{T}^d$

This module establishes the second factorial moment upper bound for the number $N_k$ of connected
components of size $k$ in the Poisson random geometric graph $G(n, r)$ on the flat torus
$\mathbb{T}^d$, proves Proposition 6.3 (`prop:N_k`, both branches, for all $d \ge 1, k \ge 1$),
proves the 0-branch of Conjecture 6.4 for all $d \ge 1, k \ge 1$, and proves the 0-branch of
Theorem 6.1 (`thm:rg_conn`) for $G(n, r)$ in all dimensions $d \ge 1$ and for arbitrary
$w(n) \to \infty$ (without requiring $w(n) = o(\log\log n)$).

## Main declarations

- `Papers.arxiv_2310_00350.probReal_nat_le_of_factorial_second_moment`: Chebyshev tail bound for
  an $\mathbb{N}$-valued random variable from its first and second factorial moments.
- `Papers.arxiv_2310_00350.torusKClusterGraph_connected_iff_kClusterSubgraph`,
  `Papers.arxiv_2310_00350.not_kClusterSubgraph_connected_of_two_le_torusNumComponents`:
  deterministic bridges between `torusKClusterGraph`, `SimpleGraph.kClusterSubgraph`, and
  `torusNumComponents`.
- `Papers.arxiv_2310_00350.lintegral_torusNumComponents_mul_pred_le`: Mecke second factorial
  moment decomposition into disjoint and overlapping $r$-neighborhoods.
- `Papers.arxiv_2310_00350.tendsto_torusNumComponents_eq_zero_one`,
  `Papers.arxiv_2310_00350.tendsto_torusNumComponents_two_le_one`,
  `Papers.arxiv_2310_00350.tendsto_torusNumComponents_eq_zero_zero`: Proposition 6.3 (`prop:N_k`).
- `Papers.arxiv_2310_00350.tendsto_torus_kCluster_connected_zero`: Conjecture 6.4 0-branch.
- `Papers.arxiv_2310_00350.tendsto_torus_connected_zero`: Theorem 6.1 (`thm:rg_conn`) 0-branch
  for $G(n, r)$.

## Source correspondence

- `main.tex` Section 6.1 (`thm:rg_conn`, lines 479–485; `prop:N_k`, lines 508–515; Conjecture 6.4,
  lines 520–526) and Appendix A (lines 649–660).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section SecondMomentGeneral

/-- Chebyshev lower-tail inequality for a measurable `ℕ`-valued random variable `N` expressed in
terms of its first moment `m₁ = 𝔼[N]` and second factorial moment `m₂ = 𝔼[N (N - 1)]`. -/
theorem probReal_nat_le_of_factorial_second_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → ℕ} (hNm : Measurable N)
    (h1_top : ∫⁻ ω, (N ω : ℝ≥0∞) ∂P ≠ ⊤)
    (h2_top : ∫⁻ ω, ((N ω * (N ω - 1) : ℕ) : ℝ≥0∞) ∂P ≠ ⊤)
    {a : ℝ} (ha : a < (∫⁻ ω, (N ω : ℝ≥0∞) ∂P).toReal) :
    let m₁ := (∫⁻ ω, (N ω : ℝ≥0∞) ∂P).toReal
    let m₂ := (∫⁻ ω, ((N ω * (N ω - 1) : ℕ) : ℝ≥0∞) ∂P).toReal
    P.real {ω | (N ω : ℝ) ≤ a} ≤ (m₂ - m₁ ^ 2 + m₁) / (m₁ - a) ^ 2 := by
  intro m₁ m₂
  have h1_int : Integrable (fun ω ↦ (N ω : ℝ)) P := by
    refine ⟨(measurable_from_top.comp hNm).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun ω ↦ ‖(N ω : ℝ)‖ₑ) = fun ω ↦ (N ω : ℝ≥0∞) := by
      funext ω; rw [Real.eNorm_eq_ofReal (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hnorm]; exact h1_top.lt_top
  have hsq_eq (ω : Ω) : (N ω : ℝ) ^ 2 = ((N ω * (N ω - 1) : ℕ) : ℝ) + (N ω : ℝ) := by
    have hnat : N ω * N ω = N ω * (N ω - 1) + N ω := by
      cases h : N ω with
      | zero => simp
      | succ k => simp [Nat.mul_succ, Nat.add_comm]
    simpa [sq, Nat.cast_mul, Nat.cast_add] using congrArg (Nat.cast : ℕ → ℝ) hnat
  have h2_int : Integrable (fun ω ↦ ((N ω * (N ω - 1) : ℕ) : ℝ)) P := by
    refine ⟨(measurable_from_top.comp (hNm.mul (hNm.sub measurable_const))).aestronglyMeasurable,
      ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun ω ↦ ‖((N ω * (N ω - 1) : ℕ) : ℝ)‖ₑ) =
        fun ω ↦ ((N ω * (N ω - 1) : ℕ) : ℝ≥0∞) := by
      funext ω; rw [Real.eNorm_eq_ofReal (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hnorm]; exact h2_top.lt_top
  have hsq_int : Integrable (fun ω ↦ (N ω : ℝ) ^ 2) P := by
    have heq : (fun ω ↦ (N ω : ℝ) ^ 2) = fun ω ↦ ((N ω * (N ω - 1) : ℕ) : ℝ) + (N ω : ℝ) :=
      funext hsq_eq
    rw [heq]; exact h2_int.add h1_int
  have hE1 : ∫ ω, (N ω : ℝ) ∂P = m₁ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)
      h1_int.aestronglyMeasurable]
    simp only [m₁, ENNReal.ofReal_natCast]
  have hE2 : ∫ ω, ((N ω * (N ω - 1) : ℕ) : ℝ) ∂P = m₂ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)
      h2_int.aestronglyMeasurable]
    simp only [m₂, ENNReal.ofReal_natCast]
  have hEsq : ∫ ω, (N ω : ℝ) ^ 2 ∂P = m₂ + m₁ := by
    simp_rw [hsq_eq]; rw [integral_add h2_int h1_int, hE2, hE1]
  have hsub_int : Integrable (fun ω ↦ (N ω : ℝ) ^ 2 - (2 * m₁) * (N ω : ℝ)) P :=
    hsq_int.sub (h1_int.const_mul (2 * m₁))
  have hvar_eq : ∫ ω, ((N ω : ℝ) - m₁) ^ 2 ∂P = m₂ - m₁ ^ 2 + m₁ := by
    have hexp : (fun ω ↦ ((N ω : ℝ) - m₁) ^ 2) =
        fun ω ↦ ((N ω : ℝ) ^ 2 - (2 * m₁) * (N ω : ℝ)) + m₁ ^ 2 := funext fun ω ↦ by ring
    rw [hexp, integral_add hsub_int (integrable_const (m₁ ^ 2)),
      integral_sub hsq_int (h1_int.const_mul (2 * m₁)), integral_const_mul, integral_const,
      probReal_univ, one_smul, hEsq, hE1]
    ring
  have hS_meas : MeasurableSet {ω : Ω | (N ω : ℝ) ≤ a} :=
    measurableSet_le (measurable_from_top.comp hNm) measurable_const
  have hvar_int : Integrable (fun ω ↦ ((N ω : ℝ) - m₁) ^ 2) P := by
    have hexp : (fun ω ↦ ((N ω : ℝ) - m₁) ^ 2) =
        fun ω ↦ ((N ω : ℝ) ^ 2 - (2 * m₁) * (N ω : ℝ)) + m₁ ^ 2 := funext fun ω ↦ by ring
    rw [hexp]; exact hsub_int.add (integrable_const (m₁ ^ 2))
  have hmarkov : (m₁ - a) ^ 2 * P.real {ω | (N ω : ℝ) ≤ a} ≤ m₂ - m₁ ^ 2 + m₁ := by
    rw [← hvar_eq]
    calc (m₁ - a) ^ 2 * P.real {ω | (N ω : ℝ) ≤ a}
        = ∫ ω, {ω : Ω | (N ω : ℝ) ≤ a}.indicator (fun _ ↦ (m₁ - a) ^ 2) ω ∂P := by
          rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, ((N ω : ℝ) - m₁) ^ 2 ∂P :=
          integral_mono ((integrable_const _).indicator hS_meas) hvar_int fun ω ↦ by
            by_cases hω : (N ω : ℝ) ≤ a
            · rw [indicator_of_mem hω]; nlinarith
            · rw [indicator_of_notMem hω]; exact sq_nonneg _
  exact (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ha))).mpr (by linarith)

/-- Equivalence between `SimpleGraph.kClusterSubgraph` connectivity on `gilbertConfigGraph` and
connectivity of the $k$-cluster filtration sublevel graph `torusKClusterGraph`. -/
theorem torusKClusterGraph_connected_iff_kClusterSubgraph {d : ℕ} (r : ℝ≥0) (k : ℕ)
    (ω : PointConfig (FlatTorus d)) :
    ((gilbertConfigGraph (r : ℝ) ω).kClusterSubgraph k).Connected ↔
      (torusKClusterGraph r k ω).Connected := by
  rw [SimpleGraph.kClusterSubgraph_connected_iff_ncard_eq_one, torusKClusterGraph_connected_iff]

/-- If `gilbertConfigGraph r ω` has at least two connected components of size `k`, then its
`k`-cluster subgraph is disconnected. -/
theorem not_kClusterSubgraph_connected_of_two_le_torusNumComponents {d : ℕ} {r : ℝ} {k : ℕ}
    {ω : PointConfig (FlatTorus d)} (h2 : 2 ≤ torusNumComponents r k ω) :
    ¬ ((gilbertConfigGraph r ω).kClusterSubgraph k).Connected := by
  rw [SimpleGraph.kClusterSubgraph_connected_iff_ncard_eq_one]
  rw [torusNumComponents_def] at h2
  have _ : Finite ω.pts := (torusConfig_pts_finite ω).to_subtype
  have _ : Finite (gilbertConfigGraph r ω).ConnectedComponent :=
    Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  have hsub : {C : (gilbertConfigGraph r ω).ConnectedComponent | C.supp.ncard = k} ⊆
      {C : (gilbertConfigGraph r ω).ConnectedComponent | k ≤ C.supp.ncard} :=
    fun _ hC ↦ le_of_eq hC.symm
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

end SecondMomentGeneral

section SecondMomentBound

private lemma lintegral_torusNumComponents_lt_top {d : ℕ} (hd : 1 ≤ d) (r : ℝ) (k : ℕ) (n : ℝ≥0) :
    ∫⁻ ω, (torusNumComponents r k ω : ℝ≥0∞)
        ∂poissonConfigMeasure n (flatTorusHaarMeasure d) ≠ ⊤ := by
  rw [lintegral_torusNumComponents hd r k n]
  have hle : ∫⁻ x : Fin k → FlatTorus d,
      {x : Fin k → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected}.indicator
        (fun x ↦ (ENNReal.expNeg
          ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) r)) : ℝ≥0∞)) x
      ∂Measure.pi (fun _ : Fin k ↦ flatTorusHaarMeasure d) ≤ 1 := by
    calc _ ≤ ∫⁻ _ : Fin k → FlatTorus d, (1 : ℝ≥0∞)
              ∂Measure.pi (fun _ : Fin k ↦ flatTorusHaarMeasure d) := lintegral_mono fun x ↦ by
            by_cases hx : (SimpleGraph.geometricGraph x r).Connected
            · rw [indicator_of_mem hx]; exact ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
            · rw [indicator_of_notMem hx]; exact zero_le
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  have hfin : ((n : ℝ≥0∞) ^ k / (Nat.factorial k : ℝ≥0∞)) < ⊤ :=
    ENNReal.div_lt_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  exact ((mul_le_of_le_one_right zero_le hle).trans_lt hfin).ne

private lemma lintegral_torusNumComponents_mul_pred_lt_top {d : ℕ} (hd : 1 ≤ d) (r : ℝ) (k : ℕ)
    (n : ℝ≥0) :
    ∫⁻ ω, ((torusNumComponents r k ω * (torusNumComponents r k ω - 1) : ℕ) : ℝ≥0∞)
        ∂poissonConfigMeasure n (flatTorusHaarMeasure d) ≠ ⊤ := by
  rw [lintegral_torusNumComponents_mul_pred hd r k n]
  have hle : ∫⁻ p : (Fin k → FlatTorus d) × (Fin k → FlatTorus d),
      {p : (Fin k → FlatTorus d) × (Fin k → FlatTorus d) |
        (SimpleGraph.geometricGraph p.1 r).Connected ∧
        (SimpleGraph.geometricGraph p.2 r).Connected ∧
        ∀ i j : Fin k, r < dist (p.1 i) (p.2 j)}.indicator
        (fun p ↦ (ENNReal.expNeg ((n : ℝ≥0∞) * flatTorusHaarMeasure d
          ((⋃ i, Metric.closedBall (p.1 i) r) ∪
            (⋃ j, Metric.closedBall (p.2 j) r))) : ℝ≥0∞)) p
      ∂((Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d).prod
        (Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d)) ≤ 1 := by
    calc _ ≤ ∫⁻ _ : (Fin k → FlatTorus d) × (Fin k → FlatTorus d), (1 : ℝ≥0∞)
              ∂((Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d).prod
                (Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d)) := lintegral_mono fun p ↦ by
            by_cases hp : (SimpleGraph.geometricGraph p.1 r).Connected ∧
                (SimpleGraph.geometricGraph p.2 r).Connected ∧
                ∀ i j : Fin k, r < dist (p.1 i) (p.2 j)
            · rw [indicator_of_mem hp]; exact ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
            · rw [indicator_of_notMem hp]; exact zero_le
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  have hfin : ((n : ℝ≥0∞) ^ (2 * k) / ((Nat.factorial k : ℝ≥0∞) ^ 2)) < ⊤ :=
    ENNReal.div_lt_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
  exact ((mul_le_of_le_one_right zero_le hle).trans_lt hfin).ne

private lemma two_balls_union_torus_volume_lower_bound {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hRr : R + r < 1 / 2) {x₀ y₀ : FlatTorus d} (hgt : r < dist x₀ y₀) (hle : dist x₀ y₀ ≤ R) :
    ENNReal.ofReal ((1 + (1 / 2 : ℝ) ^ d) * r ^ d * unitBallVolume d) ≤
      flatTorusHaarMeasure d (Metric.closedBall x₀ r ∪ Metric.closedBall y₀ r) := by
  have hy_mem : y₀ - x₀ ∈ Metric.closedBall (0 : FlatTorus d) R := by
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]; exact hle
  have himg_ball : flatTorusQuotient d '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R =
      Metric.closedBall (0 : FlatTorus d) R := by
    simpa [map_zero] using image_flatTorusQuotient_closedBall d 0 R
  rcases himg_ball.symm ▸ hy_mem with ⟨w, hwR, hwq⟩
  have hw_norm : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hwR
  have hy₀_eq : x₀ + flatTorusQuotient d w = y₀ := by rw [hwq, add_sub_cancel]
  have hw_gt : r < dist (0 : EuclideanSpace ℝ (Fin d)) w := by
    calc r < dist x₀ y₀ := hgt
      _ = dist (0 : FlatTorus d) (y₀ - x₀) := by rw [dist_zero_left, ← dist_eq_norm, dist_comm]
      _ = dist (flatTorusQuotient d 0) (flatTorusQuotient d w) := by rw [map_zero, hwq]
      _ ≤ dist (0 : EuclideanSpace ℝ (Fin d)) w := dist_flatTorusQuotient_le d 0 w
  let A : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 r ∪ Metric.closedBall w r
  have hA_sub : A ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
    intro z hz; rw [Metric.mem_ball, dist_zero_right]
    rcases hz with hz0 | hzw
    · have h1 : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz0
      have hR0 : 0 ≤ R := (hr.trans hgt).le.trans hle; linarith
    · have h1 : ‖z - w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hzw
      have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa [sub_add_cancel] using norm_add_le (z - w) w
      linarith
  have himgA : (x₀ + ·) '' (flatTorusQuotient d '' A) =
      Metric.closedBall x₀ r ∪ Metric.closedBall y₀ r := by
    rw [image_union, image_union, image_flatTorusQuotient_closedBall,
      image_flatTorusQuotient_closedBall, map_zero]
    congr 1
    · ext z; simp only [mem_image, Metric.mem_closedBall]
      refine ⟨fun ⟨u, hu, huz⟩ ↦ by rw [← huz]; simpa [dist_eq_norm] using hu,
        fun hz ↦ ⟨-x₀ + z, ?_, add_neg_cancel_left x₀ z⟩⟩
      simpa [dist_eq_norm, sub_eq_add_neg, add_comm] using hz
    · ext z; simp only [mem_image, Metric.mem_closedBall, ← hy₀_eq]
      refine ⟨fun ⟨u, hu, huz⟩ ↦ by rw [← huz, dist_add_left]; exact hu,
        fun hz ↦ ⟨-x₀ + z, ?_, add_neg_cancel_left x₀ z⟩⟩
      have : dist (-x₀ + z) (flatTorusQuotient d w) = dist z (x₀ + flatTorusQuotient d w) := by
        rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
      rwa [this]
  rw [← himgA, flatTorusHaarMeasure_image_add_left,
    flatTorusHaarMeasure_image_flatTorusQuotient
      (measurableSet_closedBall.union measurableSet_closedBall) hA_sub]
  exact two_balls_union_volume_lower_bound hr hw_gt

private lemma measurable_pi_closedBall_indicator {d m : ℕ} (R : ℝ) :
    Measurable fun q : FlatTorus d × (Fin m → FlatTorus d) ↦
      (Set.univ.pi fun _ : Fin m ↦ Metric.closedBall q.1 R).indicator
        (1 : (Fin m → FlatTorus d) → ℝ≥0∞) q.2 := by
  let S : Set (FlatTorus d × (Fin m → FlatTorus d)) :=
    ⋂ i : Fin m, {q | dist (q.2 i) q.1 ≤ R}
  have hSm : MeasurableSet S := MeasurableSet.iInter fun i ↦
    measurableSet_le (((continuous_apply i).comp continuous_snd).dist continuous_fst).measurable
      measurable_const
  have heq : (fun q : FlatTorus d × (Fin m → FlatTorus d) ↦
      (Set.univ.pi fun _ : Fin m ↦ Metric.closedBall q.1 R).indicator
        (1 : (Fin m → FlatTorus d) → ℝ≥0∞) q.2) = S.indicator 1 := by
    funext q
    by_cases hq : ∀ i : Fin m, dist (q.2 i) q.1 ≤ R
    · rw [indicator_of_mem (fun i _ ↦ Metric.mem_closedBall.mpr (hq i)),
        indicator_of_mem (mem_iInter.mpr hq)]; rfl
    · rw [indicator_of_notMem (show q.2 ∉ Set.univ.pi (fun _ : Fin m ↦ Metric.closedBall q.1 R)
          from fun h ↦ hq fun i ↦ Metric.mem_closedBall.mp (h i (mem_univ i))),
        indicator_of_notMem (show q ∉ S from fun h ↦ hq (by simpa [S] using h))]
  rw [heq]; exact measurable_one.indicator hSm

/-- **Second factorial moment upper bound** for connected components of size `k` on `FlatTorus d`:
splitting pairs `(x, y)` into disjoint (`∀ i j, 2 * r < dist (x i) (y j)`) and overlapping
(`∃ i j, dist (x i) (y j) ≤ 2 * r`) `r`-neighborhoods yields
`𝔼[N_k (N_k - 1)] ≤ (𝔼[N_k])^2 + ((2k)^{d(2k-1)} / (k!)^2) * n * Λ^{2k-1} * e^{-(1+2^{-d}) Λ}`
whenever `0 ≤ r` and `(2 * k + 1) * r < 1 / 2`. -/
theorem lintegral_torusNumComponents_mul_pred_le {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {n : ℝ≥0} {r : ℝ} (hr0 : 0 ≤ r) (hkr : (2 * (k : ℝ) + 1) * r < 1 / 2) :
    ∫⁻ ω, ((torusNumComponents r k ω * (torusNumComponents r k ω - 1) : ℕ) : ℝ≥0∞)
        ∂poissonConfigMeasure n (flatTorusHaarMeasure d) ≤
      (∫⁻ ω, (torusNumComponents r k ω : ℝ≥0∞)
          ∂poissonConfigMeasure n (flatTorusHaarMeasure d)) ^ 2 +
        ENNReal.ofReal
          (((2 * (k : ℝ)) ^ (d * (2 * k - 1)) / ((Nat.factorial k : ℝ) ^ 2)) *
            (n : ℝ) * ((n : ℝ) * unitBallVolume d * r ^ d) ^ (2 * k - 1) *
            Real.exp (-((1 + (1 / 2 : ℝ) ^ d) *
              ((n : ℝ) * unitBallVolume d * r ^ d)))) := by
  let μk : Measure (Fin k → FlatTorus d) := Measure.pi fun _ : Fin k ↦ flatTorusHaarMeasure d
  let F : (Fin k → FlatTorus d) → ℝ≥0∞ :=
    {x : Fin k → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected}.indicator
      (fun x ↦ (ENNReal.expNeg
        ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) r)) : ℝ≥0∞))
  have hFm : Measurable F := measurable_expNeg_torusUnionClosedBall d k r n
  let E_pair : Set ((Fin k → FlatTorus d) × (Fin k → FlatTorus d)) :=
    {p | (SimpleGraph.geometricGraph p.1 r).Connected ∧
      (SimpleGraph.geometricGraph p.2 r).Connected ∧
      ∀ i j : Fin k, r < dist (p.1 i) (p.2 j)}
  let H : (Fin k → FlatTorus d) × (Fin k → FlatTorus d) → ℝ≥0∞ :=
    E_pair.indicator fun p ↦ (ENNReal.expNeg ((n : ℝ≥0∞) * flatTorusHaarMeasure d
      ((⋃ i, Metric.closedBall (p.1 i) r) ∪ (⋃ j, Metric.closedBall (p.2 j) r))) : ℝ≥0∞)
  let E_ov : Set ((Fin k → FlatTorus d) × (Fin k → FlatTorus d)) :=
    {p | p ∈ E_pair ∧ ∃ i j : Fin k, dist (p.1 i) (p.2 j) ≤ 2 * r}
  have hH_le (p : (Fin k → FlatTorus d) × (Fin k → FlatTorus d)) :
      H p ≤ F p.1 * F p.2 + E_ov.indicator H p := by
    by_cases hp : p ∈ E_pair
    · by_cases hov : ∃ i j : Fin k, dist (p.1 i) (p.2 j) ≤ 2 * r
      · rw [indicator_of_mem (⟨hp, hov⟩ : p ∈ E_ov)]; exact le_add_self
      · push Not at hov
        have hdisj : Disjoint (⋃ i : Fin k, Metric.closedBall (p.1 i) r)
            (⋃ j : Fin k, Metric.closedBall (p.2 j) r) := by
          rw [Set.disjoint_left]; intro z hz1 hz2
          rcases mem_iUnion.mp hz1 with ⟨i, hi⟩; rcases mem_iUnion.mp hz2 with ⟨j, hj⟩
          have h1 : dist (p.1 i) z ≤ r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hi
          linarith [dist_triangle (p.1 i) z (p.2 j), Metric.mem_closedBall.mp hj, hov i j]
        have hvol_add := measure_union (μ := flatTorusHaarMeasure d) hdisj
          (MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall)
        have hHp : H p = F p.1 * F p.2 := by
          dsimp only [H, F]
          rw [indicator_of_mem hp, indicator_of_mem hp.1, indicator_of_mem hp.2.1,
            hvol_add, mul_add, ENNReal.expNeg_add, ENNReal.coe_mul]
        rw [hHp]; exact le_self_add
    · dsimp only [H]
      rw [indicator_of_notMem hp, indicator_of_notMem (fun h : p ∈ E_ov ↦ hp h.1)]
      exact zero_le
  have hFprod_meas : Measurable fun p : (Fin k → FlatTorus d) × (Fin k → FlatTorus d) ↦
      F p.1 * F p.2 := (hFm.comp measurable_fst).mul (hFm.comp measurable_snd)
  have hprod_eq : ∫⁻ p, F p.1 * F p.2 ∂(μk.prod μk) = (∫⁻ x, F x ∂μk) ^ 2 := by
    rw [MeasureTheory.lintegral_prod (fun p ↦ F p.1 * F p.2) hFprod_meas.aemeasurable]
    simp_rw [lintegral_const_mul _ hFm, lintegral_mul_const _ hFm, sq]
  have hov_bound : ∫⁻ p, E_ov.indicator H p ∂(μk.prod μk) ≤
      ENNReal.ofReal ((((2 * (k : ℝ) * r) ^ d * unitBallVolume d) ^ (2 * k - 1)) *
        Real.exp (-((1 + (1 / 2 : ℝ) ^ d) * ((n : ℝ) * unitBallVolume d * r ^ d)))) := by
    rcases hr0.eq_or_lt with rfl | hr
    · have hov_empty : E_ov = ∅ := by
        ext p; simp only [E_ov, E_pair, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
          not_exists, not_le]
        rintro ⟨_, _, hsep⟩ i j; simpa using hsep i j
      rw [hov_empty, indicator_empty, lintegral_zero]; exact zero_le
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
      set R : ℝ := 2 * ((m + 1 : ℕ) : ℝ) * r
      have hR0 : 0 ≤ R := by positivity
      have hRr : R + r < 1 / 2 := by dsimp only [R]; linarith
      set Λ : ℝ := (n : ℝ) * unitBallVolume d * r ^ d
      set c_exp : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((1 + (1 / 2 : ℝ) ^ d) * Λ)))
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ FlatTorus d) 0
      let eProd := e.symm.prodCongr (MeasurableEquiv.refl (Fin (m + 1) → FlatTorus d))
      let μ_split := ((flatTorusHaarMeasure d).prod
        (Measure.pi fun _ : Fin m ↦ flatTorusHaarMeasure d)).prod μk
      have hmp_prod : MeasurePreserving eProd μ_split (μk.prod μk) :=
        ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) 0).symm e
          ).prod (MeasurePreserving.id μk)
      let G : FlatTorus d → (Fin m → FlatTorus d) → (Fin (m + 1) → FlatTorus d) → ℝ≥0∞ :=
        fun x₀ x' y ↦
          (Set.univ.pi fun _ : Fin m ↦ Metric.closedBall x₀ R).indicator
            (1 : (Fin m → FlatTorus d) → ℝ≥0∞) x' *
          (Set.univ.pi fun _ : Fin (m + 1) ↦ Metric.closedBall x₀ R).indicator
            (1 : (Fin (m + 1) → FlatTorus d) → ℝ≥0∞) y * c_exp
      let G_prod : ((FlatTorus d × (Fin m → FlatTorus d)) × (Fin (m + 1) → FlatTorus d)) → ℝ≥0∞ :=
        fun q ↦ G q.1.1 q.1.2 q.2
      have hG_meas : Measurable G_prod :=
        (((measurable_pi_closedBall_indicator (d := d) (m := m) R).comp measurable_fst).mul
          ((measurable_pi_closedBall_indicator (d := d) (m := m + 1) R).comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul measurable_const
      have hpt_ov (x₀ : FlatTorus d) (x' : Fin m → FlatTorus d) (y : Fin (m + 1) → FlatTorus d) :
          E_ov.indicator H (Fin.cons (α := fun _ ↦ FlatTorus d) x₀ x', y) ≤ G x₀ x' y := by
        let x_full : Fin (m + 1) → FlatTorus d := Fin.cons x₀ x'
        by_cases hmem : (x_full, y) ∈ E_ov
        · rcases hmem with ⟨⟨hc1, hc2, hsep⟩, ⟨i₀, j₀, hij₀⟩⟩
          have hx'_in : x' ∈ Set.univ.pi fun _ : Fin m ↦ Metric.closedBall x₀ R := fun l _ ↦ by
            rw [Metric.mem_closedBall]
            have h1 : dist (x' l) x₀ ≤ (m : ℝ) * r := by
              simpa [x_full] using dist_le_pred_mul_of_geometricGraph_connected hr.le hc1 l.succ 0
            have : (m : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
            dsimp only [R]; nlinarith
          have hy_in : y ∈ Set.univ.pi fun _ : Fin (m + 1) ↦ Metric.closedBall x₀ R := fun j _ ↦ by
            rw [Metric.mem_closedBall]
            have h1 : dist (y j) (y j₀) ≤ (m : ℝ) * r := by
              simpa using dist_le_pred_mul_of_geometricGraph_connected hr.le hc2 j j₀
            have h2 : dist (x_full i₀) x₀ ≤ (m : ℝ) * r := by
              simpa [x_full] using dist_le_pred_mul_of_geometricGraph_connected hr.le hc1 i₀ 0
            have htri : dist (y j) x₀ ≤ dist (y j) (y j₀) + dist (y j₀) (x_full i₀) +
                dist (x_full i₀) x₀ := by
              linarith [dist_triangle (y j) (x_full i₀) x₀, dist_triangle (y j) (y j₀) (x_full i₀)]
            rw [dist_comm (y j₀)] at htri
            dsimp only [R]; push_cast; linarith
          have hvol_lb : ENNReal.ofReal ((1 + (1 / 2 : ℝ) ^ d) * r ^ d * unitBallVolume d) ≤
              flatTorusHaarMeasure d
                ((⋃ i, Metric.closedBall (x_full i) r) ∪ (⋃ j, Metric.closedBall (y j) r)) := by
            have hsub : Metric.closedBall x₀ r ∪ Metric.closedBall (y 0) r ⊆
                (⋃ i, Metric.closedBall (x_full i) r) ∪ (⋃ j, Metric.closedBall (y j) r) :=
              union_subset_union (subset_iUnion_of_subset 0 (by simp [x_full]))
                (subset_iUnion_of_subset 0 (by simp))
            have hgt0 : r < dist x₀ (y 0) := by simpa [x_full] using hsep 0 0
            have hle0 : dist x₀ (y 0) ≤ R := by
              rw [dist_comm]; exact Metric.mem_closedBall.mp (hy_in 0 (mem_univ 0))
            exact (two_balls_union_torus_volume_lower_bound hr hRr hgt0 hle0).trans
              (measure_mono hsub)
          have hmul_lb : ENNReal.ofReal ((1 + (1 / 2 : ℝ) ^ d) * Λ) ≤
              (n : ℝ≥0∞) * flatTorusHaarMeasure d
                ((⋃ i, Metric.closedBall (x_full i) r) ∪ (⋃ j, Metric.closedBall (y j) r)) := by
            have h1 := mul_le_mul_right hvol_lb (n : ℝ≥0∞)
            refine le_trans (le_of_eq ?_) h1
            rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
              ← ENNReal.ofReal_mul (NNReal.coe_nonneg n)]
            congr 1; dsimp only [Λ]; ring
          have hexp_le : (ENNReal.expNeg ((n : ℝ≥0∞) * flatTorusHaarMeasure d
              ((⋃ i, Metric.closedBall (x_full i) r) ∪ (⋃ j, Metric.closedBall (y j) r))) :
              ℝ≥0∞) ≤ c_exp := by
            dsimp only [c_exp]
            rw [← expNeg_ofReal_eq (mul_nonneg (by positivity)
              (mul_nonneg (mul_nonneg (NNReal.coe_nonneg n) (unitBallVolume_nonneg d))
                (pow_nonneg hr.le d)))]
            exact ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg hmul_lb)
          change E_ov.indicator H (x_full, y) ≤ G x₀ x' y
          rw [indicator_of_mem (⟨⟨hc1, hc2, hsep⟩, ⟨i₀, j₀, hij₀⟩⟩ : (x_full, y) ∈ E_ov)]
          dsimp only [H, G]
          rw [indicator_of_mem (⟨hc1, hc2, hsep⟩ : (x_full, y) ∈ E_pair),
            indicator_of_mem hx'_in, indicator_of_mem hy_in]
          simpa using hexp_le
        · change E_ov.indicator H (x_full, y) ≤ G x₀ x' y
          rw [indicator_of_notMem hmem]; exact zero_le
      have hG_int : ∫⁻ q, G_prod q ∂μ_split ≤
          ENNReal.ofReal ((R ^ d * unitBallVolume d) ^ (2 * m + 1) *
            Real.exp (-((1 + (1 / 2 : ℝ) ^ d) * Λ))) := by
        rw [MeasureTheory.lintegral_prod _ hG_meas.aemeasurable,
          MeasureTheory.lintegral_prod _ hG_meas.lintegral_prod_right'.aemeasurable]
        have hslice (x₀ : FlatTorus d) :
            ∫⁻ x' : Fin m → FlatTorus d,
              ∫⁻ y : Fin (m + 1) → FlatTorus d, G x₀ x' y ∂μk
              ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d) ≤
            ENNReal.ofReal ((R ^ d * unitBallVolume d) ^ (2 * m + 1) *
              Real.exp (-((1 + (1 / 2 : ℝ) ^ d) * Λ))) := by
          have hmeas_y : Measurable fun y : Fin (m + 1) → FlatTorus d ↦
              (Set.univ.pi fun _ : Fin (m + 1) ↦ Metric.closedBall x₀ R).indicator
                (1 : (Fin (m + 1) → FlatTorus d) → ℝ≥0∞) y :=
            measurable_one.indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall)
          have hmeas_x' : Measurable fun x' : Fin m → FlatTorus d ↦
              (Set.univ.pi fun _ : Fin m ↦ Metric.closedBall x₀ R).indicator
                (1 : (Fin m → FlatTorus d) → ℝ≥0∞) x' :=
            measurable_one.indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall)
          have hy_int (x' : Fin m → FlatTorus d) :
              ∫⁻ y : Fin (m + 1) → FlatTorus d, G x₀ x' y ∂μk =
                (Set.univ.pi fun _ : Fin m ↦ Metric.closedBall x₀ R).indicator
                  (1 : (Fin m → FlatTorus d) → ℝ≥0∞) x' *
                  ((flatTorusHaarMeasure d (Metric.closedBall x₀ R)) ^ (m + 1) * c_exp) := by
            simp_rw [G, mul_assoc]
            rw [lintegral_const_mul _
                (show Measurable (fun y ↦ _ * c_exp) from hmeas_y.mul measurable_const),
              lintegral_mul_const _ hmeas_y,
              lintegral_indicator_one (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall),
              Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          simp_rw [hy_int]
          rw [lintegral_mul_const _ hmeas_x',
            lintegral_indicator_one (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall),
            Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← mul_assoc, ← pow_add, show m + (m + 1) = 2 * m + 1 by omega]
          have hball := flatTorusHaarMeasure_closedBall_le x₀ hR0
          calc (flatTorusHaarMeasure d (Metric.closedBall x₀ R)) ^ (2 * m + 1) * c_exp
              ≤ (ENNReal.ofReal (R ^ d * unitBallVolume d)) ^ (2 * m + 1) * c_exp := by gcongr
            _ = ENNReal.ofReal ((R ^ d * unitBallVolume d) ^ (2 * m + 1) *
                  Real.exp (-((1 + (1 / 2 : ℝ) ^ d) * Λ))) := by
                dsimp only [c_exp]
                rw [← ENNReal.ofReal_pow (mul_nonneg (pow_nonneg hR0 d) (unitBallVolume_nonneg d)),
                  ← ENNReal.ofReal_mul (pow_nonneg
                    (mul_nonneg (pow_nonneg hR0 d) (unitBallVolume_nonneg d)) _)]
        calc _ ≤ ∫⁻ _ : FlatTorus d,
                  ENNReal.ofReal ((R ^ d * unitBallVolume d) ^ (2 * m + 1) *
                    Real.exp (-((1 + (1 / 2 : ℝ) ^ d) * Λ))) ∂flatTorusHaarMeasure d :=
                lintegral_mono hslice
          _ = ENNReal.ofReal ((R ^ d * unitBallVolume d) ^ (2 * m + 1) *
                Real.exp (-((1 + (1 / 2 : ℝ) ^ d) * Λ))) := by
                rw [lintegral_const, measure_univ, mul_one]
      have heq_sub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [heq_sub, ← hmp_prod.lintegral_comp_emb eProd.measurableEmbedding]
      refine (lintegral_mono fun ⟨⟨x₀, x'⟩, y⟩ ↦ ?_).trans hG_int
      have hcons : e.symm (x₀, x') = Fin.cons (α := fun _ ↦ FlatTorus d) x₀ x' := by
        ext i
        change Fin.insertNth (α := fun _ ↦ FlatTorus d) 0 x₀ x' i =
          Fin.cons (α := fun _ ↦ FlatTorus d) x₀ x' i
        simp
      change E_ov.indicator H (e.symm (x₀, x'), y) ≤ G x₀ x' y
      rw [hcons]; exact hpt_ov x₀ x' y
  have hmain_int : ∫⁻ p, H p ∂(μk.prod μk) ≤
      (∫⁻ x, F x ∂μk) ^ 2 +
        ENNReal.ofReal ((((2 * (k : ℝ) * r) ^ d * unitBallVolume d) ^ (2 * k - 1)) *
          Real.exp (-((1 + (1 / 2 : ℝ) ^ d) * ((n : ℝ) * unitBallVolume d * r ^ d)))) := by
    calc ∫⁻ p, H p ∂(μk.prod μk)
        ≤ ∫⁻ p, (F p.1 * F p.2 + E_ov.indicator H p) ∂(μk.prod μk) := lintegral_mono hH_le
      _ = ∫⁻ p, F p.1 * F p.2 ∂(μk.prod μk) + ∫⁻ p, E_ov.indicator H p ∂(μk.prod μk) :=
          lintegral_add_left hFprod_meas _
      _ ≤ (∫⁻ x, F x ∂μk) ^ 2 +
            ENNReal.ofReal ((((2 * (k : ℝ) * r) ^ d * unitBallVolume d) ^ (2 * k - 1)) *
              Real.exp (-((1 + (1 / 2 : ℝ) ^ d) * ((n : ℝ) * unitBallVolume d * r ^ d)))) := by
          rw [hprod_eq]; gcongr
  rw [lintegral_torusNumComponents_mul_pred hd r k n, lintegral_torusNumComponents hd r k n]
  have hmul : ((n : ℝ≥0∞) ^ (2 * k) / ((Nat.factorial k : ℝ≥0∞) ^ 2)) *
        ∫⁻ p, H p ∂(μk.prod μk) ≤
      ((n : ℝ≥0∞) ^ (2 * k) / ((Nat.factorial k : ℝ≥0∞) ^ 2)) *
        ((∫⁻ x, F x ∂μk) ^ 2 +
          ENNReal.ofReal ((((2 * (k : ℝ) * r) ^ d * unitBallVolume d) ^ (2 * k - 1)) *
            Real.exp (-((1 + (1 / 2 : ℝ) ^ d) * ((n : ℝ) * unitBallVolume d * r ^ d))))) := by
    gcongr
  refine hmul.trans (le_of_eq ?_)
  rw [mul_add]
  congr 1
  · conv_rhs =>
      rw [mul_pow, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← pow_mul, mul_comm k 2]
    rw [div_eq_mul_inv]
  · have hpref : ((n : ℝ≥0∞) ^ (2 * k) / ((Nat.factorial k : ℝ≥0∞) ^ 2)) =
        ENNReal.ofReal ((n : ℝ) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (NNReal.coe_nonneg n),
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hpref, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h2k_pow : (n : ℝ) ^ (2 * k) = (n : ℝ) ^ (2 * k - 1) * (n : ℝ) := by
      conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
    have hpow2k : ((2 * (k : ℝ) * r) ^ d * unitBallVolume d) ^ (2 * k - 1) =
        (2 * (k : ℝ)) ^ (d * (2 * k - 1)) * ((r ^ d) ^ (2 * k - 1) *
          (unitBallVolume d) ^ (2 * k - 1)) := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
    rw [h2k_pow, hpow2k]
    have hfac : (Nat.factorial k : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hfac]
    rw [mul_pow, mul_pow]; ring

end SecondMomentBound

section AsymptoticConnectivity

private lemma tendsto_log_nat_atTop_sm :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_nat_atTop_sm :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop_sm

private lemma exp_sub_mul_div_nat_le_rpow_neg {n : ℕ} (hn : 1 ≤ n) {α Λ : ℝ}
    (hα1 : α ≤ 1) (hΛ : Λ ≤ Real.log (n : ℝ)) :
    Real.exp ((1 - α) * Λ) / (n : ℝ) ≤ (n : ℝ) ^ (-α) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hle : Real.exp ((1 - α) * Λ) ≤ Real.exp ((1 - α) * Real.log (n : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΛ (by linarith))
  have hrpow : Real.exp ((1 - α) * Real.log (n : ℝ)) / (n : ℝ) = (n : ℝ) ^ (-α) := by
    rw [Real.rpow_def_of_pos hn_pos, div_eq_mul_inv,
      show (n : ℝ)⁻¹ = Real.exp (-Real.log (n : ℝ)) from by
        rw [Real.exp_neg, Real.exp_log hn_pos], ← Real.exp_add]
    congr 1; ring
  rw [← hrpow]
  exact div_le_div_of_nonneg_right hle hn_pos.le

/-- **Proposition 6.3 (`prop:N_k`), 1-branch** (`main.tex:508–515`, App. A `649–660`):
for all `d ≥ 1` and `k ≥ 1`, if $w(n) \to \infty$ with $w(n) = o(\log\log n)$ and eventually
$n \omega_d r_n^d = \log n - (d - 1)(k - 1) \log\log n + w(n)$, then
$\mathbb{P}(N_k = 0) \to 1$. -/
theorem tendsto_torusNumComponents_eq_zero_one {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop)
    (hw_o : Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {r : ℕ → ℝ≥0}
    (hr : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
        Real.log (n : ℝ) - ((d : ℝ) - 1) * ((k : ℝ) - 1) *
          Real.log (Real.log (n : ℝ)) + w n) :
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | torusNumComponents (r n : ℝ) k ω = 0})
      atTop (𝓝 1) := by
  set c : ℝ := ((d : ℝ) - 1) * ((k : ℝ) - 1)
  have hc_eq : c = (((d - 1) * (k - 1) : ℕ) : ℝ) := by
    simp only [c, Nat.cast_mul, Nat.cast_sub hd, Nat.cast_sub hk, Nat.cast_one]
  obtain ⟨hlam_div, hr_zero, hlam_ge2, hr_pos⟩ :=
    eventually_lambda_and_radius_bounds hd c hw_o hr
  obtain ⟨C, hC_pos, hC_ub⟩ := lintegral_torusNumComponents_le hd hk
  have hbad_zero : Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | 1 ≤ torusNumComponents (r n : ℝ) k ω}) atTop (𝓝 0) := by
    have hexp_zero : Tendsto (fun n : ℕ ↦
        C * (2 : ℝ) ^ ((d - 1) * (k - 1)) * Real.exp (-w n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C * (2 : ℝ) ^ ((d - 1) * (k - 1)))).mul
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hw_top))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hexp_zero
    filter_upwards [hr, hlam_div.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hr_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * (k : ℝ)))),
      hlam_ge2, hr_pos, eventually_ge_atTop 1,
      tendsto_log_nat_atTop_sm.eventually (eventually_gt_atTop (0 : ℝ))]
      with n hrn hdiv hrsmall hlam2 hrp hn1 hlog
    set P := poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)
    set Λ : ℝ := (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d
    have hkr : (k : ℝ) * (r n : ℝ) < 1 / 4 := by
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ))).mp hrsmall; linarith
    have hmarkov : P {ω | 1 ≤ torusNumComponents (r n : ℝ) k ω} ≤
        ∫⁻ ω, (torusNumComponents (r n : ℝ) k ω : ℝ≥0∞) ∂P := by
      have h1 := mul_meas_ge_le_lintegral (μ := P)
        (f := fun ω ↦ (torusNumComponents (r n : ℝ) k ω : ℝ≥0∞))
        (measurable_from_top.comp (measurable_torusNumComponents d (r n : ℝ) k)) (1 : ℝ≥0∞)
      simpa only [one_mul, Nat.one_le_cast] using h1
    have hEn_ub := hC_ub (n := (n : ℝ≥0)) hrp hkr (by linarith : 1 ≤ Λ)
    have hreal_ub : P.real {ω | 1 ≤ torusNumComponents (r n : ℝ) k ω} ≤
        C * (n : ℝ) / Λ ^ ((d - 1) * (k - 1)) * Real.exp (-Λ) := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity :
        0 ≤ C * (n : ℝ) / Λ ^ ((d - 1) * (k - 1)) * Real.exp (-Λ))]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmarkov.trans hEn_ub)
    have hΛ_ge : Real.log (n : ℝ) / 2 ≤ Λ := by
      have := (le_div_iff₀ hlog).mp hdiv; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnex : (n : ℝ) * Real.exp (-Λ) =
        (Real.log (n : ℝ)) ^ ((d - 1) * (k - 1)) * Real.exp (-w n) := by
      have hΛeq : -Λ = -Real.log (n : ℝ) + c * Real.log (Real.log (n : ℝ)) - w n := by
        dsimp only [Λ, c]; linarith
      rw [hΛeq, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hn_pos,
        ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, hc_eq,
        show ((((d - 1) * (k - 1) : ℕ) : ℝ)) * Real.log (Real.log (n : ℝ)) =
            Real.log ((Real.log (n : ℝ)) ^ ((d - 1) * (k - 1))) from
          (Real.log_pow (Real.log (n : ℝ)) _).symm,
        Real.exp_log (pow_pos hlog _)]
    have hpow_le : (Real.log (n : ℝ)) ^ ((d - 1) * (k - 1)) / Λ ^ ((d - 1) * (k - 1)) ≤
        (2 : ℝ) ^ ((d - 1) * (k - 1)) := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (div_nonneg hlog.le (by linarith))
        ((div_le_iff₀ (by linarith)).mpr (by linarith)) _
    calc P.real {ω | 1 ≤ torusNumComponents (r n : ℝ) k ω}
        ≤ C * (n : ℝ) / Λ ^ ((d - 1) * (k - 1)) * Real.exp (-Λ) := hreal_ub
      _ = C * ((Real.log (n : ℝ)) ^ ((d - 1) * (k - 1)) / Λ ^ ((d - 1) * (k - 1))) *
            Real.exp (-w n) := by
          rw [show C * (n : ℝ) / Λ ^ ((d - 1) * (k - 1)) * Real.exp (-Λ) =
              C * ((n : ℝ) * Real.exp (-Λ)) / Λ ^ ((d - 1) * (k - 1)) by ring, hnex]; ring
      _ ≤ C * (2 : ℝ) ^ ((d - 1) * (k - 1)) * Real.exp (-w n) := by gcongr
  have h1sub : Tendsto (fun n : ℕ ↦
      1 - (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | 1 ≤ torusNumComponents (r n : ℝ) k ω}) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad_zero
  refine h1sub.congr fun n ↦ ?_
  have hcompl : {ω : PointConfig (FlatTorus d) | 1 ≤ torusNumComponents (r n : ℝ) k ω} =
      {ω : PointConfig (FlatTorus d) | torusNumComponents (r n : ℝ) k ω = 0}ᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff]; omega
  have hmeas0 : MeasurableSet
      {ω : PointConfig (FlatTorus d) | torusNumComponents (r n : ℝ) k ω = 0} :=
    (measurable_torusNumComponents d (r n : ℝ) k) (measurableSet_singleton 0)
  rw [hcompl, probReal_compl_eq_one_sub hmeas0]; ring

/-- **Proposition 6.3 (`prop:N_k`), strong 0-branch**: for all `d ≥ 1` and `k ≥ 1`, if
$w(n) \to \infty$ with $w(n) = o(\log\log n)$ and eventually
$n \omega_d r_n^d = \log n - (d - 1)(k - 1) \log\log n - w(n)$, then
$\mathbb{P}(N_k \ge 2) \to 1$. -/
theorem tendsto_torusNumComponents_two_le_one {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop)
    (hw_o : Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {r : ℕ → ℝ≥0}
    (hr : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
        Real.log (n : ℝ) - ((d : ℝ) - 1) * ((k : ℝ) - 1) *
          Real.log (Real.log (n : ℝ)) - w n) :
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | 2 ≤ torusNumComponents (r n : ℝ) k ω})
      atTop (𝓝 1) := by
  set c : ℝ := ((d : ℝ) - 1) * ((k : ℝ) - 1)
  have hc_eq : c = (((d - 1) * (k - 1) : ℕ) : ℝ) := by
    simp only [c, Nat.cast_mul, Nat.cast_sub hd, Nat.cast_sub hk, Nat.cast_one]
  let u : ℕ → ℝ := fun n ↦ -w n
  have hu_o : Tendsto (fun n : ℕ ↦ u n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) := by
    simpa [u, neg_div] using hw_o.neg
  have hr' : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
        Real.log (n : ℝ) - c * Real.log (Real.log (n : ℝ)) + u n := by
    filter_upwards [hr] with n hn; simp only [c, u]; linarith
  obtain ⟨hlam_div, hr_zero, hlam_ge2, hr_pos⟩ :=
    eventually_lambda_and_radius_bounds hd c hu_o hr'
  set c_low : ℝ := Real.exp (-(2 : ℝ) ^ d) / (Nat.factorial k : ℝ)
  have hc_low_pos : 0 < c_low := by positivity
  set C_ov : ℝ := (2 * (k : ℝ)) ^ (d * (2 * k - 1)) / ((Nat.factorial k : ℝ) ^ 2)
  set M_deg : ℕ := 2 * k - 1 + 2 * ((d - 1) * (k - 1))
  set α_exp : ℝ := (1 / 2 : ℝ) ^ d
  have hα_pos : 0 < α_exp := by positivity
  have hbad_zero : Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | (torusNumComponents (r n : ℝ) k ω : ℝ) ≤ 1}) atTop (𝓝 0) := by
    let upper (n : ℕ) : ℝ :=
      4 * ((C_ov / c_low ^ 2) * ((Real.log (n : ℝ)) ^ M_deg * (n : ℝ) ^ (-α_exp)) +
        ((2 : ℝ) ^ ((d - 1) * (k - 1)) / c_low) * Real.exp (-w n))
    have hupper_zero : Tendsto upper atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦
          (C_ov / c_low ^ 2) * ((Real.log (n : ℝ)) ^ M_deg * (n : ℝ) ^ (-α_exp))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := C_ov / c_low ^ 2)).mul
          (tendsto_pow_log_mul_rpow_neg_geom M_deg hα_pos)
      have h2 : Tendsto (fun n : ℕ ↦
          ((2 : ℝ) ^ ((d - 1) * (k - 1)) / c_low) * Real.exp (-w n)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ ((d - 1) * (k - 1)) / c_low)).mul
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hw_top))
      simpa [upper] using (tendsto_const_nhds (x := (4 : ℝ))).mul (h1.add h2)
    have hlb_top : Tendsto (fun n : ℕ ↦
        (c_low / (2 : ℝ) ^ ((d - 1) * (k - 1))) * Real.exp (w n)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp hw_top).const_mul_atTop (by positivity)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper_zero
    filter_upwards [hr, hlam_div.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hr_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * (2 * (k : ℝ) + 1)))),
      hlam_ge2, hr_pos, hw_top.eventually (eventually_ge_atTop (0 : ℝ)),
      hlb_top.eventually (eventually_ge_atTop (2 : ℝ)),
      eventually_ge_atTop 1,
      tendsto_log_nat_atTop_sm.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_log_log_nat_atTop_sm.eventually (eventually_ge_atTop (0 : ℝ))]
      with n hrn hdiv hrsmall hlam2 hrp hw0 hlb2 hn1 hlog1 hll0
    set P := poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)
    set Λ : ℝ := (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d
    have h2k1_r : (2 * (k : ℝ) + 1) * (r n : ℝ) < 1 / 2 := by
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (2 * (k : ℝ) + 1))).mp hrsmall
      linarith
    have hkr : (k : ℝ) * (r n : ℝ) < 1 / 4 := by
      have : (k : ℝ) * (r n : ℝ) ≤ (2 * (k : ℝ) + 1) * (r n : ℝ) / 2 := by nlinarith [hrp.le]
      linarith
    have h1_top := lintegral_torusNumComponents_lt_top hd (r n : ℝ) k (n : ℝ≥0)
    have h2_top := lintegral_torusNumComponents_mul_pred_lt_top hd (r n : ℝ) k (n : ℝ≥0)
    set m₁ : ℝ := (∫⁻ ω, (torusNumComponents (r n : ℝ) k ω : ℝ≥0∞) ∂P).toReal
    set m₂ : ℝ := (∫⁻ ω, ((torusNumComponents (r n : ℝ) k ω *
        (torusNumComponents (r n : ℝ) k ω - 1) : ℕ) : ℝ≥0∞) ∂P).toReal
    set L₁ : ℝ := c_low * (n : ℝ) / Λ ^ ((d - 1) * (k - 1)) * Real.exp (-Λ)
    have hL₁_pos : 0 < L₁ := by positivity
    have hm₁_ge_L₁ : L₁ ≤ m₁ := by
      have hge := lintegral_torusNumComponents_ge (n := (n : ℝ≥0)) hd hk hrp hkr hlam2
      rw [← ENNReal.toReal_ofReal hL₁_pos.le]
      exact ENNReal.toReal_mono h1_top hge
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hnex : (n : ℝ) * Real.exp (-Λ) =
        (Real.log (n : ℝ)) ^ ((d - 1) * (k - 1)) * Real.exp (w n) := by
      have hΛeq : -Λ = -Real.log (n : ℝ) + c * Real.log (Real.log (n : ℝ)) + w n := by
        dsimp only [Λ, c]; linarith
      rw [hΛeq, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hn_pos,
        ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, hc_eq,
        show ((((d - 1) * (k - 1) : ℕ) : ℝ)) * Real.log (Real.log (n : ℝ)) =
            Real.log ((Real.log (n : ℝ)) ^ ((d - 1) * (k - 1))) from
          (Real.log_pow (Real.log (n : ℝ)) _).symm,
        Real.exp_log (pow_pos hlog_pos _)]
    have hL₁_ge : (c_low / (2 : ℝ) ^ ((d - 1) * (k - 1))) * Real.exp (w n) ≤ L₁ := by
      have hpow_le : Λ ^ ((d - 1) * (k - 1)) ≤
          (2 : ℝ) ^ ((d - 1) * (k - 1)) * (Real.log (n : ℝ)) ^ ((d - 1) * (k - 1)) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) ((div_le_iff₀ hlog_pos).mp hdiv) _
      have hL₁_eq : L₁ = c_low * ((Real.log (n : ℝ)) ^ ((d - 1) * (k - 1)) /
          Λ ^ ((d - 1) * (k - 1))) * Real.exp (w n) := by
        dsimp only [L₁]
        rw [show c_low * (n : ℝ) / Λ ^ ((d - 1) * (k - 1)) * Real.exp (-Λ) =
            c_low * ((n : ℝ) * Real.exp (-Λ)) / Λ ^ ((d - 1) * (k - 1)) by ring, hnex]; ring
      rw [hL₁_eq]
      have hratio : 1 / (2 : ℝ) ^ ((d - 1) * (k - 1)) ≤
          (Real.log (n : ℝ)) ^ ((d - 1) * (k - 1)) / Λ ^ ((d - 1) * (k - 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc (c_low / (2 : ℝ) ^ ((d - 1) * (k - 1))) * Real.exp (w n)
          = c_low * (1 / (2 : ℝ) ^ ((d - 1) * (k - 1))) * Real.exp (w n) := by ring
        _ ≤ _ := by gcongr
    have hm₁_ge2 : 2 ≤ m₁ := hlb2.trans (hL₁_ge.trans hm₁_ge_L₁)
    set R_ov : ℝ := C_ov * (n : ℝ) * Λ ^ (2 * k - 1) * Real.exp (-((1 + α_exp) * Λ))
    have hR_ov_nn : 0 ≤ R_ov := by positivity
    have hm₂_le : m₂ ≤ m₁ ^ 2 + R_ov := by
      have h2le := lintegral_torusNumComponents_mul_pred_le (n := (n : ℝ≥0)) hd hk
        (NNReal.coe_nonneg (r n)) h2k1_r
      simp only [NNReal.coe_natCast] at h2le
      have hto := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top h1_top, ENNReal.ofReal_ne_top⟩) h2le
      rw [ENNReal.toReal_add (ENNReal.pow_ne_top h1_top) ENNReal.ofReal_ne_top,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hR_ov_nn] at hto
      exact hto
    have hcheb := probReal_nat_le_of_factorial_second_moment
      (measurable_torusNumComponents d (r n : ℝ) k) h1_top h2_top (by linarith : (1 : ℝ) < m₁)
    have hpos_m1 : 0 < m₁ := by linarith
    have hstep1 : P.real {ω | (torusNumComponents (r n : ℝ) k ω : ℝ) ≤ 1} ≤
        4 * (R_ov / m₁ ^ 2 + 1 / m₁) := by
      calc P.real {ω | (torusNumComponents (r n : ℝ) k ω : ℝ) ≤ 1}
          ≤ (m₂ - m₁ ^ 2 + m₁) / (m₁ - 1) ^ 2 := hcheb
        _ ≤ (R_ov + m₁) / (m₁ - 1) ^ 2 := by gcongr; linarith
        _ ≤ (R_ov + m₁) / (m₁ / 2) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        _ = 4 * (R_ov / m₁ ^ 2 + 1 / m₁) := by field_simp [hpos_m1.ne']; ring
    have hR_div : R_ov / m₁ ^ 2 ≤
        (C_ov / c_low ^ 2) * ((Real.log (n : ℝ)) ^ M_deg * (n : ℝ) ^ (-α_exp)) := by
      have h1 : R_ov / m₁ ^ 2 ≤ R_ov / L₁ ^ 2 :=
        div_le_div_of_nonneg_left hR_ov_nn (sq_pos_of_pos hL₁_pos)
          (by nlinarith [hL₁_pos.le, hm₁_ge_L₁])
      have hΛ_le_log : Λ ≤ Real.log (n : ℝ) := by
        have hc_nn : 0 ≤ c := by rw [hc_eq]; exact Nat.cast_nonneg _
        have : 0 ≤ c * Real.log (Real.log (n : ℝ)) := mul_nonneg hc_nn hll0
        dsimp only [Λ, c]; linarith
      have hratio_eq : R_ov / L₁ ^ 2 =
          (C_ov / c_low ^ 2) * (Λ ^ M_deg * (Real.exp ((1 - α_exp) * Λ) / (n : ℝ))) := by
        dsimp only [R_ov, L₁]
        have hexp_comb : Real.exp (-((1 + α_exp) * Λ)) / (Real.exp (-Λ)) ^ 2 =
            Real.exp ((1 - α_exp) * Λ) := by
          rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring
        have hM_eq : Λ ^ (2 * k - 1) * (Λ ^ ((d - 1) * (k - 1))) ^ 2 = Λ ^ M_deg := by
          rw [← pow_mul, ← pow_add]; congr 1; dsimp only [M_deg]; ring
        have hL_ne : Λ ^ ((d - 1) * (k - 1)) ≠ 0 := pow_ne_zero _ (by linarith)
        have he_ne : Real.exp (-Λ) ≠ 0 := (Real.exp_pos _).ne'
        rw [← hexp_comb, ← hM_eq]; field_simp [hc_low_pos.ne', hn_pos.ne', hL_ne, he_ne]
      refine h1.trans ?_
      rw [hratio_eq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (by linarith) hΛ_le_log M_deg)
          (exp_sub_mul_div_nat_le_rpow_neg hn1 (pow_le_one₀ (by norm_num) (by norm_num)) hΛ_le_log)
          (by positivity) (by positivity)) (by positivity)
    have hinv_le : 1 / m₁ ≤ ((2 : ℝ) ^ ((d - 1) * (k - 1)) / c_low) * Real.exp (-w n) := by
      have hpos_l : 0 < (c_low / (2 : ℝ) ^ ((d - 1) * (k - 1))) * Real.exp (w n) := by positivity
      calc 1 / m₁ ≤ 1 / ((c_low / (2 : ℝ) ^ ((d - 1) * (k - 1))) * Real.exp (w n)) :=
            one_div_le_one_div_of_le hpos_l (hL₁_ge.trans hm₁_ge_L₁)
        _ = ((2 : ℝ) ^ ((d - 1) * (k - 1)) / c_low) * Real.exp (-w n) := by
            rw [Real.exp_neg]; field_simp [hc_low_pos.ne', (Real.exp_pos (w n)).ne']
    exact hstep1.trans (by dsimp only [upper]; linarith)
  have h1sub : Tendsto (fun n : ℕ ↦
      1 - (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | (torusNumComponents (r n : ℝ) k ω : ℝ) ≤ 1}) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad_zero
  refine h1sub.congr fun n ↦ ?_
  have hcompl : {ω : PointConfig (FlatTorus d) | (torusNumComponents (r n : ℝ) k ω : ℝ) ≤ 1} =
      {ω : PointConfig (FlatTorus d) | 2 ≤ torusNumComponents (r n : ℝ) k ω}ᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
    have hnat : (torusNumComponents (r n : ℝ) k ω : ℝ) ≤ 1 ↔
        torusNumComponents (r n : ℝ) k ω ≤ 1 := by exact_mod_cast Iff.rfl
    rw [hnat]; omega
  have hmeas2 : MeasurableSet
      {ω : PointConfig (FlatTorus d) | 2 ≤ torusNumComponents (r n : ℝ) k ω} :=
    measurableSet_le measurable_const (measurable_torusNumComponents d (r n : ℝ) k)
  rw [hcompl, probReal_compl_eq_one_sub hmeas2]; ring

/-- **Proposition 6.3 (`prop:N_k`), 0-branch** (`main.tex:508–515`, App. A `649–660`):
for all `d ≥ 1` and `k ≥ 1`, if $w(n) \to \infty$ with $w(n) = o(\log\log n)$ and eventually
$n \omega_d r_n^d = \log n - (d - 1)(k - 1) \log\log n - w(n)$, then
$\mathbb{P}(N_k = 0) \to 0$. -/
theorem tendsto_torusNumComponents_eq_zero_zero {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop)
    (hw_o : Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {r : ℕ → ℝ≥0}
    (hr : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
        Real.log (n : ℝ) - ((d : ℝ) - 1) * ((k : ℝ) - 1) *
          Real.log (Real.log (n : ℝ)) - w n) :
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | torusNumComponents (r n : ℝ) k ω = 0})
      atTop (𝓝 0) := by
  have h1sub : Tendsto (fun n : ℕ ↦
      1 - (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | 2 ≤ torusNumComponents (r n : ℝ) k ω}) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_torusNumComponents_two_le_one hd hk hw_top hw_o hr)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) h1sub
  have hmeas2 : MeasurableSet
      {ω : PointConfig (FlatTorus d) | 2 ≤ torusNumComponents (r n : ℝ) k ω} :=
    measurableSet_le measurable_const (measurable_torusNumComponents d (r n : ℝ) k)
  rw [← probReal_compl_eq_one_sub hmeas2]
  exact measureReal_mono (fun ω h0 h2 ↦ by simp only [mem_ofPred_eq] at h0 h2; omega)
    (measure_ne_top _ _)

/-- **Conjecture 6.4, 0-branch** (`main.tex:517–526`): for ALL `d ≥ 1` and `k ≥ 1`, if
$w(n) \to \infty$ with $w(n) = o(\log\log n)$ and eventually
$n \omega_d r_n^d = \log n - (d - 1)(k - 1) \log\log n - w(n)$, then
$\mathbb{P}(G^{(k)}(n, r_n) \text{ is connected}) \to 0$. -/
theorem tendsto_torus_kCluster_connected_zero {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop)
    (hw_o : Tendsto (fun n : ℕ ↦ w n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {r : ℕ → ℝ≥0}
    (hr : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
        Real.log (n : ℝ) - ((d : ℝ) - 1) * ((k : ℝ) - 1) *
          Real.log (Real.log (n : ℝ)) - w n) :
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | ((gilbertConfigGraph (r n : ℝ) ω).kClusterSubgraph k).Connected})
      atTop (𝓝 0) := by
  have h1sub : Tendsto (fun n : ℕ ↦
      1 - (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | 2 ≤ torusNumComponents (r n : ℝ) k ω}) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_torusNumComponents_two_le_one hd hk hw_top hw_o hr)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) h1sub
  have hmeas2 : MeasurableSet
      {ω : PointConfig (FlatTorus d) | 2 ≤ torusNumComponents (r n : ℝ) k ω} :=
    measurableSet_le measurable_const (measurable_torusNumComponents d (r n : ℝ) k)
  rw [← probReal_compl_eq_one_sub hmeas2]
  exact measureReal_mono
    (fun ω hconn h2 ↦ not_kClusterSubgraph_connected_of_two_le_torusNumComponents h2 hconn)
    (measure_ne_top _ _)

/-- **Theorem 6.1 (`thm:rg_conn`), $G(n, r)$ 0-branch** (`main.tex:479–485`): for ALL `d ≥ 1` and
ANY $w(n) \to \infty$ (without requiring $w(n) = o(\log\log n)$), if eventually
$n \omega_d r_n^d = \log n - w(n)$, then $\mathbb{P}(G(n, r_n) \text{ is connected}) \to 0$. -/
theorem tendsto_torus_connected_zero {d : ℕ} (hd : 1 ≤ d)
    {w : ℕ → ℝ} (hw_top : Tendsto w atTop atTop)
    {r : ℕ → ℝ≥0}
    (hr : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d = Real.log (n : ℝ) - w n) :
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | (gilbertConfigGraph (r n : ℝ) ω).Connected})
      atTop (𝓝 0) := by
  have hrd_zero : Tendsto (fun n : ℕ ↦ (r n : ℝ) ^ d) atTop (𝓝 0) := by
    have hlog_n : Tendsto (fun n : ℕ ↦
        (1 / unitBallVolume d) * (Real.log (n : ℝ) * (n : ℝ) ^ (-1 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_log_mul_rpow_neg_geom 1 zero_lt_one)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ pow_nonneg (NNReal.coe_nonneg (r n)) d)
      ?_ hlog_n
    filter_upwards [hr, hw_top.eventually (eventually_ge_atTop (0 : ℝ)), eventually_ge_atTop 1]
      with n hrn hw0 hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hω_pos : 0 < unitBallVolume d := unitBallVolume_pos d
    rw [Real.rpow_neg_one]
    have hmul : (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d ≤
        (n : ℝ) * unitBallVolume d *
          (1 / unitBallVolume d * (Real.log (n : ℝ) * (n : ℝ)⁻¹)) := by
      have hsimp : (n : ℝ) * unitBallVolume d *
          (1 / unitBallVolume d * (Real.log (n : ℝ) * (n : ℝ)⁻¹)) = Real.log (n : ℝ) := by
        field_simp [hn_pos.ne', hω_pos.ne']
      linarith
    exact le_of_mul_le_mul_left hmul (mul_pos hn_pos hω_pos)
  have hr_zero : Tendsto (fun n : ℕ ↦ (r n : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hrd_zero ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hrd_zero (ε ^ d) (pow_pos hε d)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : (r n : ℝ) ^ d < ε ^ d := by
      have h1 := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (NNReal.coe_nonneg (r n)) d)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg (r n))]
    by_contra hge
    exact not_lt.mpr (pow_le_pow_left₀ hε.le (not_lt.mp hge) d) hlt
  set α_exp : ℝ := (1 / 2 : ℝ) ^ d
  have hα_pos : 0 < α_exp := by positivity
  let upper (n : ℕ) : ℝ :=
    4 * ((2 : ℝ) ^ d * (Real.log (n : ℝ) * (n : ℝ) ^ (-α_exp)) + Real.exp (-w n))
  have hupper_zero : Tendsto upper atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦
        (2 : ℝ) ^ d * (Real.log (n : ℝ) * (n : ℝ) ^ (-α_exp))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ d)).mul
        (tendsto_pow_log_mul_rpow_neg_geom 1 hα_pos)
    have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-w n)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hw_top)
    simpa [upper] using (tendsto_const_nhds (x := (4 : ℝ))).mul (h1.add h2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper_zero
  filter_upwards [hr, hr_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)),
    hw_top.eventually (eventually_ge_atTop (1 : ℝ)), eventually_ge_atTop 1]
    with n hrn hrsmall hw1 hn1
  set P := poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)
  set Λ : ℝ := (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d
  have hΛ_nn : 0 ≤ Λ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (unitBallVolume_nonneg d))
      (pow_nonneg (NNReal.coe_nonneg (r n)) d)
  have hΛ_le : Λ ≤ Real.log (n : ℝ) := by dsimp only [Λ]; linarith
  have h3r : (2 * ((1 : ℕ) : ℝ) + 1) * (r n : ℝ) < 1 / 2 := by push_cast; linarith
  have h1_top := lintegral_torusNumComponents_lt_top hd (r n : ℝ) 1 (n : ℝ≥0)
  have h2_top := lintegral_torusNumComponents_mul_pred_lt_top hd (r n : ℝ) 1 (n : ℝ≥0)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm₁_eq : (∫⁻ ω, (torusNumComponents (r n : ℝ) 1 ω : ℝ≥0∞) ∂P).toReal = Real.exp (w n) := by
    rw [lintegral_torusNumComponents_one hd (NNReal.coe_nonneg (r n)) (by linarith) (n : ℝ≥0),
      ENNReal.toReal_ofReal (by positivity)]
    have hΛeq : -Λ = -Real.log (n : ℝ) + w n := by dsimp only [Λ]; linarith
    change (n : ℝ) * Real.exp (-Λ) = Real.exp (w n)
    rw [hΛeq, Real.exp_add, Real.exp_neg, Real.exp_log hn_pos, ← mul_assoc,
      mul_inv_cancel₀ hn_pos.ne', one_mul]
  set m₁ : ℝ := (∫⁻ ω, (torusNumComponents (r n : ℝ) 1 ω : ℝ≥0∞) ∂P).toReal
  set m₂ : ℝ := (∫⁻ ω, ((torusNumComponents (r n : ℝ) 1 ω *
      (torusNumComponents (r n : ℝ) 1 ω - 1) : ℕ) : ℝ≥0∞) ∂P).toReal
  have hm₁_ge2 : 2 ≤ m₁ := by
    rw [hm₁_eq]; linarith [Real.add_one_le_exp (w n)]
  set R_ov : ℝ := (2 : ℝ) ^ d * (n : ℝ) * Λ * Real.exp (-((1 + α_exp) * Λ))
  have hR_ov_nn : 0 ≤ R_ov := by positivity
  have hm₂_le : m₂ ≤ m₁ ^ 2 + R_ov := by
    have h2le := lintegral_torusNumComponents_mul_pred_le (n := (n : ℝ≥0)) hd le_rfl
      (NNReal.coe_nonneg (r n)) h3r
    simp only [NNReal.coe_natCast] at h2le
    have hR_eq : (((2 * ((1 : ℕ) : ℝ)) ^ (d * (2 * 1 - 1)) / ((Nat.factorial 1 : ℝ) ^ 2)) *
        (n : ℝ) * Λ ^ (2 * 1 - 1) * Real.exp (-((1 + α_exp) * Λ))) = R_ov := by simp [R_ov]
    rw [hR_eq] at h2le
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top h1_top, ENNReal.ofReal_ne_top⟩) h2le
    rw [ENNReal.toReal_add (ENNReal.pow_ne_top h1_top) ENNReal.ofReal_ne_top,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR_ov_nn] at hto
    exact hto
  have hsub : {ω : PointConfig (FlatTorus d) | (gilbertConfigGraph (r n : ℝ) ω).Connected} ⊆
      {ω : PointConfig (FlatTorus d) | (torusNumComponents (r n : ℝ) 1 ω : ℝ) ≤ 1} := by
    intro ω hconn; by_contra hgt
    have h1 : (1 : ℝ) < (torusNumComponents (r n : ℝ) 1 ω : ℝ) := not_le.mp hgt
    have h2 : 2 ≤ torusNumComponents (r n : ℝ) 1 ω := by
      have : 1 < torusNumComponents (r n : ℝ) 1 ω := by exact_mod_cast h1
      omega
    have _ : Finite ω.pts := (torusConfig_pts_finite ω).to_subtype
    exact not_kClusterSubgraph_connected_of_two_le_torusNumComponents h2
      ((SimpleGraph.kClusterSubgraph_one_connected_iff _).mpr hconn)
  have hcheb := probReal_nat_le_of_factorial_second_moment
    (measurable_torusNumComponents d (r n : ℝ) 1) h1_top h2_top (by linarith : (1 : ℝ) < m₁)
  have hm₁_pos : 0 < m₁ := by linarith
  have hstep1 : P.real {ω | (gilbertConfigGraph (r n : ℝ) ω).Connected} ≤
      4 * (R_ov / m₁ ^ 2 + 1 / m₁) := by
    calc P.real {ω | (gilbertConfigGraph (r n : ℝ) ω).Connected}
        ≤ P.real {ω | (torusNumComponents (r n : ℝ) 1 ω : ℝ) ≤ 1} :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (m₂ - m₁ ^ 2 + m₁) / (m₁ - 1) ^ 2 := hcheb
      _ ≤ (R_ov + m₁) / (m₁ - 1) ^ 2 := by gcongr; linarith
      _ ≤ (R_ov + m₁) / (m₁ / 2) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      _ = 4 * (R_ov / m₁ ^ 2 + 1 / m₁) := by field_simp [hm₁_pos.ne']; ring
  have hR_div : R_ov / m₁ ^ 2 ≤ (2 : ℝ) ^ d * (Real.log (n : ℝ) * (n : ℝ) ^ (-α_exp)) := by
    have hm1_alt : m₁ = (n : ℝ) * Real.exp (-Λ) := by
      rw [hm₁_eq]
      have hΛeq : -Λ = -Real.log (n : ℝ) + w n := by dsimp only [Λ]; linarith
      rw [hΛeq, Real.exp_add, Real.exp_neg, Real.exp_log hn_pos, ← mul_assoc,
        mul_inv_cancel₀ hn_pos.ne', one_mul]
    have hratio_eq : R_ov / m₁ ^ 2 =
        (2 : ℝ) ^ d * (Λ * (Real.exp ((1 - α_exp) * Λ) / (n : ℝ))) := by
      rw [hm1_alt]; dsimp only [R_ov]
      have hexp_comb : Real.exp (-((1 + α_exp) * Λ)) / (Real.exp (-Λ)) ^ 2 =
          Real.exp ((1 - α_exp) * Λ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring
      have he_ne : Real.exp (-Λ) ≠ 0 := (Real.exp_pos _).ne'
      rw [← hexp_comb]; field_simp [hn_pos.ne', he_ne]
    rw [hratio_eq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hΛ_le
        (exp_sub_mul_div_nat_le_rpow_neg hn1 (pow_le_one₀ (by norm_num) (by norm_num)) hΛ_le)
        (by positivity) (by linarith)) (by positivity)
  have hinv_eq : 1 / m₁ = Real.exp (-w n) := by rw [hm₁_eq, Real.exp_neg, one_div]
  exact hstep1.trans (by dsimp only [upper]; rw [hinv_eq]; linarith)

end AsymptoticConnectivity

end Papers.arxiv_2310_00350
