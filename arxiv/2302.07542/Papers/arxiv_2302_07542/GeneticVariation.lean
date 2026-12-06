module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingemar Kaj, Carina F. Mugal, Rebekka
   Müller, "A Wright-Fisher graph model and the impact of directional selection on genetic
   variation", arXiv:2302.07542, https://arxiv.org/abs/2302.07542. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07542.AlleleFrequencySpectra

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Multi-Locus Extension, Neutral Summary Statistics, and Variation Upper Bounds

This module formalizes Section 3.3 (multi-locus extension `sec:multiple_loci`), Section 4.1
(neutral summary statistics `lst:summary_statistics_neutral`), and Theorem 2 part 1
(`thm:upper_bound` 1) together with the pair-symmetrized selection remainder nonnegativity of
Kaj, Mugal, and Müller (`arXiv:2302.07542`).

## Main declarations

* `Papers.arxiv_2302_07542.siteBoundaryMutationRate`,
  `Papers.arxiv_2302_07542.avgBoundaryMutationRate`,
  `Papers.arxiv_2302_07542.minVertexMutationRate_le_avgBoundaryMutationRate`,
  `Papers.arxiv_2302_07542.avgBoundaryMutationRate_le_maxVertexMutationRate`,
  `Papers.arxiv_2302_07542.effectiveMutationRate`,
  `Papers.arxiv_2302_07542.multiLocusApproxMean`: multi-locus scaled boundary and effective
  mutation rates, vertex bounds (`eq:thetamax`), and steady-state functional expectation
  (`sec:multiple_loci`).
* `Papers.arxiv_2302_07542.samplePolymorphicProb`,
  `Papers.arxiv_2302_07542.integral_samplePolymorphicProb_div_id`,
  `Papers.arxiv_2302_07542.pairwiseDiversityKernel`,
  `Papers.arxiv_2302_07542.pairwiseDiversityKernel_eq_binomial_sum`,
  `Papers.arxiv_2302_07542.integral_pairwiseDiversityKernel_div_id`,
  `Papers.arxiv_2302_07542.effectiveMutationRate_neutral_eq`,
  `Papers.arxiv_2302_07542.multiLocusApproxMean_neutral_boundary_eq`,
  `Papers.arxiv_2302_07542.multiLocusApproxMean_neutral_polymorphic_eq`,
  `Papers.arxiv_2302_07542.neutral_geneticDiversity_eq`: neutral summary statistic kernels and
  multi-locus bridges (`lst:summary_statistics_neutral`).
* `Papers.arxiv_2302_07542.one_le_siteApproxNorm`,
  `Papers.arxiv_2302_07542.one_le_siteApproxNorm_of_scaledFixationFactor_le`,
  `Papers.arxiv_2302_07542.theorem_two_part_one_of_siteApproxNorm_ge_one`,
  `Papers.arxiv_2302_07542.theorem_two_part_one`,
  `Papers.arxiv_2302_07542.edgeSelectionRemainder_nonneg`,
  `Papers.arxiv_2302_07542.single_site_approx_integral_eq`: Theorem 2 part 1 (`thm:upper_bound` 1)
  and pair-symmetrized remainder nonnegativity for Theorem 2 part 2.
-/

public section

namespace Papers.arxiv_2302_07542

open MeasureTheory Set Finset

section MultiLocus

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Per-locus mutation rate $\lambda_{uv} = \theta_{uv} / L$ for $L$ independent loci
(Section 3.3, line 700). -/
@[expose] noncomputable def locusMutationRate (theta : V → V → ℝ) (L : ℕ) (u v : V) : ℝ :=
  theta u v / (L : ℝ)

omit [Fintype V] [DecidableEq V] in
lemma locusMutationRate_def (theta : V → V → ℝ) (L : ℕ) (u v : V) :
    locusMutationRate theta L u v = theta u v / (L : ℝ) := rfl

omit [DecidableEq V] in
/-- Multi-locus detailed balance flow relation
$\eta_v^j \theta_{vu} = \eta_u^j \theta_{uv} e^{2\gamma_{uv}^j}$ for $L > 0$. -/
theorem reverse_theta_mul_eq {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    (j : Fin L) {u v : V} (huv : u ≠ v) :
    eta j v * theta v u = eta j u * theta u v * Real.exp (2 * gamma j u v) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h1 := (hdb j).reverse_mul_eq (hanti j) huv
  rw [locusMutationRate_def, locusMutationRate_def] at h1
  exact (div_left_inj₀ hLpos.ne').mp (by convert h1 using 1 <;> ring)

/-- Total sequence-wide mutation intensity $\theta_u = \sum_{v \ne u} \theta_{uv}$ from type $u$
(Section 3.3, line 700). -/
@[expose] def totalLocusMutationRate (theta : V → V → ℝ) (u : V) : ℝ :=
  ∑ v ∈ Finset.univ.erase u, theta u v

lemma totalLocusMutationRate_def (theta : V → V → ℝ) (u : V) :
    totalLocusMutationRate theta u = ∑ v ∈ Finset.univ.erase u, theta u v := rfl

/-- Single-site total boundary mutation rate $\widehat{\theta}^j = \sum_{u \in \mathcal{V}}
\eta_u^j \theta_u$ (`eq:thetahat`). -/
@[expose] def siteBoundaryMutationRate {L : ℕ} (theta : V → V → ℝ) (eta : Fin L → V → ℝ)
    (j : Fin L) : ℝ :=
  ∑ u : V, eta j u * totalLocusMutationRate theta u

lemma siteBoundaryMutationRate_def {L : ℕ} (theta : V → V → ℝ) (eta : Fin L → V → ℝ)
    (j : Fin L) :
    siteBoundaryMutationRate theta eta j = ∑ u : V, eta j u * totalLocusMutationRate theta u := rfl

/-- Average boundary mutation rate $\widehat{\theta} = \frac{1}{L} \sum_{j=1}^L \widehat{\theta}^j$
across $L$ loci (`eq:thetahat`). -/
@[expose] noncomputable def avgBoundaryMutationRate {L : ℕ} (theta : V → V → ℝ)
    (eta : Fin L → V → ℝ) : ℝ :=
  (1 / (L : ℝ)) * ∑ j : Fin L, siteBoundaryMutationRate theta eta j

lemma avgBoundaryMutationRate_def {L : ℕ} (theta : V → V → ℝ) (eta : Fin L → V → ℝ) :
    avgBoundaryMutationRate theta eta =
      (1 / (L : ℝ)) * ∑ j : Fin L, siteBoundaryMutationRate theta eta j := rfl

/-- Minimum total vertex mutation rate $\theta_{\min} = \min_{u \in \mathcal{V}} \theta_u$
(`eq:thetamax`). -/
@[expose] def minVertexMutationRate [Nonempty V] (theta : V → V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (totalLocusMutationRate theta)

lemma minVertexMutationRate_def [Nonempty V] (theta : V → V → ℝ) :
    minVertexMutationRate theta =
      Finset.univ.inf' Finset.univ_nonempty (totalLocusMutationRate theta) := rfl

/-- Maximum total vertex mutation rate $\theta_{\max} = \max_{u \in \mathcal{V}} \theta_u$
(`eq:thetamax`). -/
@[expose] def maxVertexMutationRate [Nonempty V] (theta : V → V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (totalLocusMutationRate theta)

lemma maxVertexMutationRate_def [Nonempty V] (theta : V → V → ℝ) :
    maxVertexMutationRate theta =
      Finset.univ.sup' Finset.univ_nonempty (totalLocusMutationRate theta) := rfl

lemma minVertexMutationRate_le_siteBoundaryMutationRate [Nonempty V] {L : ℕ}
    (theta : V → V → ℝ) {eta : Fin L → V → ℝ}
    (hnonneg : ∀ j u, 0 ≤ eta j u) (hsum : ∀ j, ∑ u, eta j u = 1) (j : Fin L) :
    minVertexMutationRate theta ≤ siteBoundaryMutationRate theta eta j := by
  calc minVertexMutationRate theta
        = (∑ u : V, eta j u) * minVertexMutationRate theta := by rw [hsum j, one_mul]
    _ = ∑ u : V, eta j u * minVertexMutationRate theta := Finset.sum_mul _ _ _
    _ ≤ ∑ u : V, eta j u * totalLocusMutationRate theta u :=
        Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ u)) (hnonneg j u)

lemma siteBoundaryMutationRate_le_maxVertexMutationRate [Nonempty V] {L : ℕ}
    (theta : V → V → ℝ) {eta : Fin L → V → ℝ}
    (hnonneg : ∀ j u, 0 ≤ eta j u) (hsum : ∀ j, ∑ u, eta j u = 1) (j : Fin L) :
    siteBoundaryMutationRate theta eta j ≤ maxVertexMutationRate theta := by
  calc siteBoundaryMutationRate theta eta j
        ≤ ∑ u : V, eta j u * maxVertexMutationRate theta :=
          Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ u)) (hnonneg j u)
    _ = (∑ u : V, eta j u) * maxVertexMutationRate theta := (Finset.sum_mul _ _ _).symm
    _ = maxVertexMutationRate theta := by rw [hsum j, one_mul]

/-- Lower bound $\theta_{\min} \le \widehat{\theta}$ on the average boundary mutation rate
(`eq:thetamax`, line 708). -/
theorem minVertexMutationRate_le_avgBoundaryMutationRate [Nonempty V] {L : ℕ} (hL : 0 < L)
    (theta : V → V → ℝ) {eta : Fin L → V → ℝ}
    (hnonneg : ∀ j u, 0 ≤ eta j u) (hsum : ∀ j, ∑ u, eta j u = 1) :
    minVertexMutationRate theta ≤ avgBoundaryMutationRate theta eta := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  unfold avgBoundaryMutationRate
  have hsum_le : (L : ℝ) * minVertexMutationRate theta ≤
      ∑ j : Fin L, siteBoundaryMutationRate theta eta j := by
    calc (L : ℝ) * minVertexMutationRate theta
          = ∑ _ : Fin L, minVertexMutationRate theta := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin L, siteBoundaryMutationRate theta eta j :=
          Finset.sum_le_sum fun j _ ↦
            minVertexMutationRate_le_siteBoundaryMutationRate theta hnonneg hsum j
  calc minVertexMutationRate theta
        = (1 / (L : ℝ)) * ((L : ℝ) * minVertexMutationRate theta) := by
          rw [← mul_assoc, one_div_mul_cancel hLpos.ne', one_mul]
    _ ≤ (1 / (L : ℝ)) * ∑ j : Fin L, siteBoundaryMutationRate theta eta j :=
          mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hLpos.le)

/-- Upper bound $\widehat{\theta} \le \theta_{\max}$ on the average boundary mutation rate
(`eq:thetamax`, line 708). -/
theorem avgBoundaryMutationRate_le_maxVertexMutationRate [Nonempty V] {L : ℕ} (hL : 0 < L)
    (theta : V → V → ℝ) {eta : Fin L → V → ℝ}
    (hnonneg : ∀ j u, 0 ≤ eta j u) (hsum : ∀ j, ∑ u, eta j u = 1) :
    avgBoundaryMutationRate theta eta ≤ maxVertexMutationRate theta := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  unfold avgBoundaryMutationRate
  have hsum_le : ∑ j : Fin L, siteBoundaryMutationRate theta eta j ≤
      (L : ℝ) * maxVertexMutationRate theta := by
    calc ∑ j : Fin L, siteBoundaryMutationRate theta eta j
          ≤ ∑ _ : Fin L, maxVertexMutationRate theta :=
            Finset.sum_le_sum fun j _ ↦
              siteBoundaryMutationRate_le_maxVertexMutationRate theta hnonneg hsum j
      _ = (L : ℝ) * maxVertexMutationRate theta := by simp [Finset.sum_const, nsmul_eq_mul]
  calc (1 / (L : ℝ)) * ∑ j : Fin L, siteBoundaryMutationRate theta eta j
        ≤ (1 / (L : ℝ)) * ((L : ℝ) * maxVertexMutationRate theta) :=
          mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hLpos.le)
    _ = maxVertexMutationRate theta := by
          rw [← mul_assoc, one_div_mul_cancel hLpos.ne', one_mul]

/-- Single-site large-$N$ normalization constant $\Omega_N^j$ (Section 3.3, line 717). -/
@[expose] noncomputable def siteApproxNorm {L : ℕ} (theta : V → V → ℝ) (gamma : Fin L → V → V → ℝ)
    (eta : Fin L → V → ℝ) (N : ℝ) (j : Fin L) : ℝ :=
  approxNorm (locusMutationRate theta L) (gamma j) (eta j) N

lemma siteApproxNorm_def {L : ℕ} (theta : V → V → ℝ) (gamma : Fin L → V → V → ℝ)
    (eta : Fin L → V → ℝ) (N : ℝ) (j : Fin L) :
    siteApproxNorm theta gamma eta N j =
      approxNorm (locusMutationRate theta L) (gamma j) (eta j) N := rfl

/-- Site-averaged monomorphic stationary probability
$\widehat{\mu}_u = \frac{1}{L} \sum_{j=1}^L \frac{\eta_u^j}{\Omega_N^j}$ (`eq:thetahateff`). -/
@[expose] noncomputable def avgMonomorphicProb {L : ℕ} (theta : V → V → ℝ)
    (gamma : Fin L → V → V → ℝ) (eta : Fin L → V → ℝ) (N : ℝ) (u : V) : ℝ :=
  (1 / (L : ℝ)) * ∑ j : Fin L, eta j u / siteApproxNorm theta gamma eta N j

/-- Effective mutation rate $\widehat{\theta}_{\mathrm{eff}} =
\sum_{u \in \mathcal{V}} \widehat{\mu}_u \theta_u$ weighted by the average monomorphic
probability (`eq:thetahateff`). -/
@[expose] noncomputable def effectiveMutationRate {L : ℕ} (theta : V → V → ℝ)
    (gamma : Fin L → V → V → ℝ) (eta : Fin L → V → ℝ) (N : ℝ) : ℝ :=
  ∑ u : V, avgMonomorphicProb theta gamma eta N u * totalLocusMutationRate theta u

/-- Equivalent site-wise representation
$\widehat{\theta}_{\mathrm{eff}} = \frac{1}{L} \sum_{j=1}^L \frac{\widehat{\theta}^j}{\Omega_N^j}$
(line 936). -/
theorem effectiveMutationRate_eq_avg {L : ℕ} (theta : V → V → ℝ)
    (gamma : Fin L → V → V → ℝ) (eta : Fin L → V → ℝ) (N : ℝ) :
    effectiveMutationRate theta gamma eta N =
      (1 / (L : ℝ)) * ∑ j : Fin L,
        siteBoundaryMutationRate theta eta j / siteApproxNorm theta gamma eta N j := by
  unfold effectiveMutationRate avgMonomorphicProb siteBoundaryMutationRate
  simp_rw [Finset.mul_sum, Finset.sum_mul, div_mul_eq_mul_div, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ by ring

/-- Homogeneous mutation predicate: the total outgoing mutation rate $\theta_u = \theta$ is
identical for every vertex $u \in \mathcal{V}$ (Section 3.3, line 719). -/
@[expose] def IsHomogeneousMutation (theta : V → V → ℝ) (thetaVal : ℝ) : Prop :=
  ∀ u : V, totalLocusMutationRate theta u = thetaVal

theorem avgBoundaryMutationRate_of_homogeneous {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {thetaVal : ℝ} (hhom : IsHomogeneousMutation theta thetaVal)
    {eta : Fin L → V → ℝ} (hsum : ∀ j, ∑ u, eta j u = 1) :
    avgBoundaryMutationRate theta eta = thetaVal := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  unfold IsHomogeneousMutation at hhom
  unfold avgBoundaryMutationRate siteBoundaryMutationRate
  simp only [hhom, ← Finset.sum_mul, hsum, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hLpos.ne']

theorem effectiveMutationRate_of_homogeneous {L : ℕ}
    {theta : V → V → ℝ} {thetaVal : ℝ} (hhom : IsHomogeneousMutation theta thetaVal)
    (gamma : Fin L → V → V → ℝ) {eta : Fin L → V → ℝ} (hsum : ∀ j, ∑ u, eta j u = 1) (N : ℝ) :
    effectiveMutationRate theta gamma eta N =
      ((1 / (L : ℝ)) * ∑ j : Fin L, 1 / siteApproxNorm theta gamma eta N j) * thetaVal := by
  rw [effectiveMutationRate_eq_avg]
  unfold IsHomogeneousMutation at hhom
  unfold siteBoundaryMutationRate
  simp only [hhom, ← Finset.sum_mul, hsum, one_mul]
  simp_rw [div_eq_mul_inv, one_mul]
  rw [← Finset.mul_sum]; ring

/-- Multi-locus steady-state expectation $\mathbb{E}_N \langle \mathcal{X}_\infty, f \rangle$
under the large-$N$ approximate stationary distribution (`eq:mean_steadystate`). -/
@[expose] noncomputable def multiLocusApproxMean {L : ℕ} (theta : V → V → ℝ)
    (gamma : Fin L → V → V → ℝ) (eta : Fin L → V → ℝ) (N : ℝ)
    (f : V → V → ℝ → ℝ) : ℝ :=
  ∑ j : Fin L,
    (∑ u : V, f u u 0 * approxBoundaryProb (eta j) (siteApproxNorm theta gamma eta N j) u +
      ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        ∫ y in (0 : ℝ)..1,
          f u v y * approxInteriorDensity (locusMutationRate theta L) (gamma j) (eta j)
            (siteApproxNorm theta gamma eta N j) N u v y)

lemma multiLocusApproxMean_def {L : ℕ} (theta : V → V → ℝ)
    (gamma : Fin L → V → V → ℝ) (eta : Fin L → V → ℝ) (N : ℝ)
    (f : V → V → ℝ → ℝ) :
    multiLocusApproxMean theta gamma eta N f =
      ∑ j : Fin L,
        (∑ u : V, f u u 0 * approxBoundaryProb (eta j) (siteApproxNorm theta gamma eta N j) u +
          ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            ∫ y in (0 : ℝ)..1,
              f u v y * approxInteriorDensity (locusMutationRate theta L) (gamma j) (eta j)
                (siteApproxNorm theta gamma eta N j) N u v y) := rfl

end MultiLocus

section NeutralSummaryStatistics

/-- Neutral average effective mutation rate $\widehat{\theta}_{\mathrm{eff}}^{\,0} =
\frac{\widehat{\theta}^{\,0}}{1 + 2 L^{-1}(1 + \ln N)\widehat{\theta}^{\,0}}$
(`lst:summary_statistics_neutral` i)). -/
@[expose] noncomputable def neutralAvgEffectiveMutationRate (theta0 N : ℝ) (L : ℕ) : ℝ :=
  theta0 / (1 + 2 * (1 + Real.log N) * theta0 / (L : ℝ))

/-- Expected number of monomorphic sites $L / \Omega_N$ under neutral evolution
(`lst:summary_statistics_neutral` iii)). -/
noncomputable def neutralBoundarySites (theta0 N : ℝ) (L : ℕ) : ℝ :=
  (L : ℝ) / (1 + 2 * (1 + Real.log N) * theta0 / (L : ℝ))

/-- Expected number of polymorphic sites $L - L / \Omega_N =
2(1 + \ln N)\widehat{\theta}_{\mathrm{eff}}^{\,0}$ under neutral evolution
(`lst:summary_statistics_neutral` iv)). -/
noncomputable def neutralPolymorphicSites (theta0 N : ℝ) (L : ℕ) : ℝ :=
  2 * (1 + Real.log N) * neutralAvgEffectiveMutationRate theta0 N L

theorem neutralBoundarySites_add_polymorphicSites {theta0 N : ℝ} {L : ℕ} (hL : 0 < L)
    (hden : 1 + 2 * (1 + Real.log N) * theta0 / (L : ℝ) ≠ 0) :
    neutralBoundarySites theta0 N L + neutralPolymorphicSites theta0 N L = (L : ℝ) := by
  have hLne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  have hden' : (L : ℝ) + 2 * (1 + Real.log N) * theta0 ≠ 0 := fun h ↦ hden <| by
    have hd : ((L : ℝ) + 2 * (1 + Real.log N) * theta0) / (L : ℝ) = 0 := by rw [h, zero_div]
    rwa [add_div, div_self hLne] at hd
  unfold neutralBoundarySites neutralPolymorphicSites neutralAvgEffectiveMutationRate
  field_simp [hLne, hden']

/-- Sample polymorphism probability kernel $g_m(y) = 1 - y^m - (1 - y)^m$ for a sample of size $m$
(`lst:summary_statistics_neutral` v)). -/
@[expose] def samplePolymorphicProb (m : ℕ) (y : ℝ) : ℝ :=
  1 - y ^ m - (1 - y) ^ m

lemma samplePolymorphicProb_def (m : ℕ) (y : ℝ) :
    samplePolymorphicProb m y = 1 - y ^ m - (1 - y) ^ m := rfl

/-- Binomial expansion $g_m(y) = \sum_{k=1}^{m-1} \binom{m}{k} y^k (1 - y)^{m - k}$ for $m \ge 1$
(`lst:summary_statistics_neutral` v)). -/
theorem samplePolymorphicProb_eq_binomial_sum {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    samplePolymorphicProb m y =
      ∑ k ∈ Finset.Ico 1 m, (Nat.choose m k : ℝ) * y ^ k * (1 - y) ^ (m - k) := by
  have hpow : (1 : ℝ) = ∑ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℝ) * y ^ k * (1 - y) ^ (m - k) := by
    have h1 := (Commute.all y (1 - y)).add_pow m
    simp only [add_sub_cancel, one_pow] at h1
    exact h1.trans (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [Finset.sum_range_succ, hrange, Finset.sum_insert (by simp)] at hpow
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_zero_right, Nat.sub_zero] at hpow
  unfold samplePolymorphicProb; linarith

/-- Watterson harmonic integral $\int_0^1 y^{-1} g_m(y)\,dy = \sum_{k=1}^{m-1} \frac{1}{k}$
for all $m \ge 1$ (`lst:summary_statistics_neutral` v)). -/
theorem integral_samplePolymorphicProb_div_id :
    ∀ {m : ℕ}, 1 ≤ m →
      (∫ y in (0 : ℝ)..1, samplePolymorphicProb m y / y) =
        ∑ k ∈ Finset.Ico 1 m, (1 : ℝ) / (k : ℝ)
  | 0, hm => by omega
  | 1, _ => by simp [samplePolymorphicProb]
  | m + 2, _ => by
    have ih := integral_samplePolymorphicProb_div_id (m := m + 1) (by omega)
    have hae_diff : ∀ᵐ (y : ℝ) ∂volume, y ∈ uIoc 0 1 →
        samplePolymorphicProb (m + 2) y / y =
          samplePolymorphicProb (m + 1) y / y +
            ((y ^ m - y ^ (m + 1)) + (1 - y) ^ (m + 1)) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy0 _
      have hy : y ≠ 0 := hy0
      unfold samplePolymorphicProb
      have h1 : 1 - y ^ (m + 2) - (1 - y) ^ (m + 2) =
          (1 - y ^ (m + 1) - (1 - y) ^ (m + 1)) +
            y * ((y ^ m - y ^ (m + 1)) + (1 - y) ^ (m + 1)) := by
        rw [pow_succ y (m + 1), pow_succ (1 - y) (m + 1)]; ring
      rw [h1, add_div, mul_div_cancel_left₀ _ hy]
    have hint_diff : IntervalIntegrable
        (fun y : ℝ ↦ (y ^ m - y ^ (m + 1)) + (1 - y) ^ (m + 1)) volume 0 1 :=
      (((continuous_pow m).sub (continuous_pow (m + 1))).add
        ((continuous_const.sub continuous_id).pow (m + 1))).intervalIntegrable 0 1
    have hint_prev : IntervalIntegrable
        (fun y : ℝ ↦ samplePolymorphicProb (m + 1) y / y) volume 0 1 := by
      have hint_sum : IntervalIntegrable
          (fun y : ℝ ↦ ∑ k ∈ Finset.Ico 1 (m + 1),
            (Nat.choose (m + 1) k : ℝ) * y ^ (k - 1) * (1 - y) ^ ((m + 1) - k)) volume 0 1 := by
        refine Finset.induction_on (Finset.Ico 1 (m + 1)) (by simp) fun k s hks ihs ↦ ?_
        simp only [Finset.sum_insert hks]
        exact (((continuous_const.mul (continuous_pow _)).mul
          ((continuous_const.sub continuous_id).pow _)).intervalIntegrable 0 1).add ihs
      refine hint_sum.congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy0
      have hy : y ≠ 0 := hy0
      rw [samplePolymorphicProb_eq_binomial_sum (by omega : 1 ≤ m + 1), Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hk).1
      rw [Nat.add_sub_cancel_left, add_comm 1 d, pow_succ y d]; field_simp [hy]
    have heval_diff :
        (∫ y in (0 : ℝ)..1, ((y ^ m - y ^ (m + 1)) + (1 - y) ^ (m + 1))) =
          1 / ((m + 1 : ℕ) : ℝ) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun y : ℝ ↦ y ^ (m + 1)) (1 : ℝ) (a := 0) (b := 1)
      norm_num at hcomp
      have h1 : IntervalIntegrable (fun y : ℝ ↦ y ^ m - y ^ (m + 1)) volume 0 1 :=
        (by fun_prop : Continuous fun y : ℝ ↦ y ^ m - y ^ (m + 1)).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (m + 1)) volume 0 1 :=
        (by fun_prop : Continuous fun y : ℝ ↦ (1 - y) ^ (m + 1)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_sub
          ((continuous_pow m).intervalIntegrable 0 1)
          ((continuous_pow (m + 1)).intervalIntegrable 0 1),
        hcomp, integral_pow, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _), one_pow, sub_zero]; push_cast; ring
    have hico : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [intervalIntegral.integral_congr_ae hae_diff,
      intervalIntegral.integral_add hint_prev hint_diff, ih, heval_diff, hico,
      Finset.sum_insert (by simp), add_comm]

/-- Pairwise nucleotide diversity kernel $h_m(y) = 2 y (1 - y)$
(`lst:summary_statistics_neutral` vi)). -/
@[expose] def pairwiseDiversityKernel (y : ℝ) : ℝ :=
  2 * y * (1 - y)

lemma pairwiseDiversityKernel_def (y : ℝ) :
    pairwiseDiversityKernel y = 2 * y * (1 - y) := rfl

private lemma choose_two_mul_binomial (m k : ℕ) (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) :
    k * (m - k) * Nat.choose m k = 2 * Nat.choose m 2 * Nat.choose (m - 2) (k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
  have hj_le : j ≤ n := by omega
  rw [Nat.add_sub_cancel_left, show 2 + n - (1 + j) =
    n + 1 - j by omega, add_comm 2 n, add_comm 1 j]
  have h1 : (j + 1) * (n + 2).choose (j + 1) = (n + 2).choose j * (n + 2 - j) := by
    rw [mul_comm]; exact Nat.choose_succ_right_eq (n + 2) j
  have h2 := Nat.choose_mul_succ_eq (n + 1) j
  have h3 := Nat.choose_mul_succ_eq n j
  have h4 : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
    rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega]
    obtain ⟨q, hq⟩ : Even ((n + 2) * (n + 1)) := by
      rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + 1) * (r + r + 1), by ring⟩
      · exact ⟨(2 * r + 3) * (r + 1), by ring⟩
    rw [hq, ← two_mul, Nat.mul_div_cancel_left _ zero_lt_two]
  calc (j + 1) * (n + 1 - j) * (n + 2).choose (j + 1)
      = ((j + 1) * (n + 2).choose (j + 1)) * (n + 1 - j) := by ring
    _ = ((n + 1).choose j * (n + 2)) * (n + 1 - j) := by rw [h1, ← h2]
    _ = (n + 2) * ((n + 1).choose j * (n + 1 - j)) := by ring
    _ = ((n + 2) * (n + 1)) * n.choose j := by rw [← h3]; ring
    _ = 2 * (n + 2).choose 2 * n.choose j := by rw [h4]

/-- Binomial identity for the pairwise nucleotide diversity kernel
$\binom{m}{2}^{-1} \sum_{k=1}^{m-1} k(m - k) \binom{m}{k} y^k (1 - y)^{m - k} = 2 y (1 - y)$
for all $m \ge 2$ (`lst:summary_statistics_neutral` vi), line 844). -/
theorem pairwiseDiversityKernel_eq_binomial_sum {m : ℕ} (hm : 2 ≤ m) (y : ℝ) :
    ((Nat.choose m 2 : ℝ)⁻¹) *
      ∑ k ∈ Finset.Ico 1 m,
        (k : ℝ) * ((m - k : ℕ) : ℝ) * (Nat.choose m k : ℝ) * y ^ k * (1 - y) ^ (m - k) =
      pairwiseDiversityKernel y := by
  have hc2_pos : (0 : ℝ) < Nat.choose m 2 := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hsum_eq :
      (∑ k ∈ Finset.Ico 1 m,
        (k : ℝ) * ((m - k : ℕ) : ℝ) * (Nat.choose m k : ℝ) * y ^ k * (1 - y) ^ (m - k)) =
      2 * (Nat.choose m 2 : ℝ) * y * (1 - y) *
        ∑ j ∈ Finset.range (m - 1),
          (Nat.choose (m - 2) j : ℝ) * y ^ j * (1 - y) ^ ((m - 2) - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun j hj ↦ by
        simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by
        obtain ⟨hk1, hkm⟩ := Finset.mem_Ico.mp hk
        have hnat : (k : ℝ) * ((m - k : ℕ) : ℝ) * (Nat.choose m k : ℝ) =
            2 * (Nat.choose m 2 : ℝ) * (Nat.choose (m - 2) (k - 1) : ℝ) := by
          exact_mod_cast choose_two_mul_binomial m k hm hk1 hkm
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
        have hj_le : j ≤ m - 2 := by omega
        rw [hnat, show 1 + j - 1 = j by omega, show m - (1 + j) = (m - 2 - j) + 1 by omega,
          add_comm 1 j, pow_succ y j, pow_succ (1 - y) (m - 2 - j)]; ring)
  have hbinom :
      (∑ j ∈ Finset.range (m - 1),
        (Nat.choose (m - 2) j : ℝ) * y ^ j * (1 - y) ^ ((m - 2) - j)) = 1 := by
    rw [show m - 1 = (m - 2) + 1 by omega]
    have h1 := (Commute.all y (1 - y)).add_pow (m - 2)
    simp only [add_sub_cancel, one_pow] at h1
    exact (Finset.sum_congr rfl fun j _ ↦ by ring).trans h1.symm
  rw [hsum_eq, hbinom, mul_one, pairwiseDiversityKernel_def]
  field_simp [hc2_pos.ne']

/-- Nucleotide diversity integral $\int_0^1 y^{-1} h_m(y)\,dy = 1$
(`lst:summary_statistics_neutral` vi)). -/
theorem integral_pairwiseDiversityKernel_div_id :
    (∫ y in (0 : ℝ)..1, pairwiseDiversityKernel y / y) = 1 := by
  have heq : (∫ y in (0 : ℝ)..1, pairwiseDiversityKernel y / y) =
      ∫ y in (0 : ℝ)..1, ((2 : ℝ) - 2 * y) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy0 _
    have hy0' : y ≠ 0 := hy0
    unfold pairwiseDiversityKernel; field_simp [hy0']
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun y : ℝ ↦ 2 * y) volume 0 1 :=
    (by fun_prop : Continuous fun y : ℝ ↦ 2 * y).intervalIntegrable 0 1
  rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- Continuous extension of the edge selection kernel $\frac{1 - e^{-2\gamma(1-y)}}{2\gamma(1-y)}$
with value $1$ at $\gamma = 0$ and at the right endpoint $y = 1$. -/
@[expose] noncomputable def edgeSelectionKernelExt (g y : ℝ) : ℝ :=
  if g = 0 then 1
  else if y = 1 then 1
  else (1 - Real.exp (-2 * g * (1 - y))) / (2 * g * (1 - y))

lemma edgeSelectionKernelExt_def (g y : ℝ) :
    edgeSelectionKernelExt g y =
      if g = 0 then 1
      else if y = 1 then 1
      else (1 - Real.exp (-2 * g * (1 - y))) / (2 * g * (1 - y)) := rfl

lemma edgeSelectionKernelExt_eq_of_ne_one {g y : ℝ} (hy : y ≠ 1) :
    edgeSelectionKernelExt g y = edgeSelectionKernel g y := by
  rw [edgeSelectionKernelExt_def, edgeSelectionKernel_def]
  by_cases hg : g = 0 <;> simp [hg, hy]

open Filter Topology in
lemma continuous_edgeSelectionKernelExt (g : ℝ) :
    Continuous (edgeSelectionKernelExt g) := by
  by_cases hg : g = 0
  · subst hg
    have h0 : edgeSelectionKernelExt 0 = fun _ : ℝ ↦ (1 : ℝ) := by
      ext y; simp [edgeSelectionKernelExt]
    rw [h0]; exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 1
    · subst hy
      have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * g * t)) (-2 * g) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 * g)).exp
      have hsub_tendsto : Filter.Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[≠] 1) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hsub_cont : Continuous (fun s : ℝ ↦ (1 : ℝ) - s) :=
            continuous_const.sub continuous_id
          simpa using (hsub_cont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact sub_ne_zero.mpr (Ne.symm hs)
      have hcomp := ((hasDerivAt_iff_tendsto_slope.mp hderiv).comp hsub_tendsto).const_mul
        (-1 / (2 * g))
      have h2g : 2 * g ≠ 0 := mul_ne_zero two_ne_zero hg
      rw [show (-1 / (2 * g)) * (-2 * g) = 1 by field_simp [h2g]] at hcomp
      rw [ContinuousAt, show edgeSelectionKernelExt g 1 = 1 by simp [edgeSelectionKernelExt, hg],
        Metric.tendsto_nhds]
      rw [Metric.tendsto_nhdsWithin_nhds] at hcomp
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := hcomp ε hε
      filter_upwards [Metric.ball_mem_nhds 1 hδ] with s hs
      by_cases hs1 : s = 1
      · subst hs1; simp [edgeSelectionKernelExt, hg, hε]
      · have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
        have hstep := hball hs1 hs
        simp only [Function.comp_apply, slope_def_field, mul_zero, Real.exp_zero, sub_zero] at hstep
        simp only [edgeSelectionKernelExt, hg, hs1, ↓reduceIte]
        convert hstep using 2; field_simp [h2g, h1s]; ring
    · have hev : ∀ᶠ (s : ℝ) in 𝓝 y,
          edgeSelectionKernelExt g s =
            (1 - Real.exp (-2 * g * (1 - s))) / (2 * g * (1 - s)) := by
        filter_upwards [eventually_ne_nhds hy] with s hs; simp [edgeSelectionKernelExt, hg, hs]
      rw [ContinuousAt, tendsto_congr' hev]
      simp only [edgeSelectionKernelExt, hg, hy, ↓reduceIte]
      refine ContinuousAt.div ?_ ?_
        (mul_ne_zero (mul_ne_zero two_ne_zero hg) (sub_ne_zero.mpr (Ne.symm hy)))
      · exact (continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).continuousAt
      · exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt

lemma single_site_approx_integral_eq {V : Type*} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 0 < L)
    (theta : V → V → ℝ) (gamma : Fin L → V → V → ℝ) (eta : Fin L → V → ℝ)
    {N : ℝ} (hN : 1 < N) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 (1 / N))
    (hf_div_int : IntervalIntegrable (fun y : ℝ ↦ f y / y) volume (1 / N) 1)
    (j : Fin L) {u v : V} (huv : u ≠ v) :
    (∫ y in (0 : ℝ)..1,
      f y * approxInteriorDensity (locusMutationRate theta L) (gamma j) (eta j)
        (siteApproxNorm theta gamma eta N j) N u v y) =
      (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
        ((N - scaledFixationFactor (gamma j u v)) * (∫ y in (0 : ℝ)..(1 / N), f y) +
          ∫ y in (1 / N)..1,
            (f y / y) * (scaledFixationFactor (gamma j u v) *
              edgeSelectionKernel (gamma j u v) y)) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hNpos : 0 < N := by linarith
  have h1N_pos : 0 < 1 / N := one_div_pos.mpr hNpos
  have h1N_lt1 : 1 / N < 1 := (div_lt_one hNpos).mpr hN
  set c := 2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)
  have hc_eq :
      2 * eta j u * locusMutationRate theta L u v / siteApproxNorm theta gamma eta N j = c := by
    unfold locusMutationRate; simp only [c]; field_simp [hLpos.ne']
  have hae1 : ∀ᵐ (y : ℝ) ∂volume, y ∈ uIoc 0 (1 / N) →
      (c * (N - scaledFixationFactor (gamma j u v))) * f y =
        f y * approxInteriorDensity (locusMutationRate theta L) (gamma j) (eta j)
          (siteApproxNorm theta gamma eta N j) N u v y := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 / N))] with y hy1N hy
    rw [uIoc_of_le h1N_pos.le] at hy
    have hy_lt1N : y < 1 / N := lt_of_le_of_ne hy.2 hy1N
    have hnot_gt : ¬(1 / N < y ∧ y < 1) := fun h ↦ by linarith [h.1]
    simp only [approxInteriorDensity_def, huv, ↓reduceIte, hnot_gt, hy.1, hy_lt1N,
      and_self, hc_eq]; ring
  have hcont2 : ContinuousOn
      (fun y : ℝ ↦ c * (scaledFixationFactor (gamma j u v) *
        edgeSelectionKernelExt (gamma j u v) y)) (uIcc (1 / N) 1) :=
    (continuous_const.mul (continuous_const.mul
      (continuous_edgeSelectionKernelExt (gamma j u v)))).continuousOn
  have hae2 : ∀ᵐ (y : ℝ) ∂volume, y ∈ uIoc (1 / N) 1 →
      (f y / y) * (c * (scaledFixationFactor (gamma j u v) *
        edgeSelectionKernelExt (gamma j u v) y)) =
        f y * approxInteriorDensity (locusMutationRate theta L) (gamma j) (eta j)
          (siteApproxNorm theta gamma eta N j) N u v y := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy1 hy
    rw [uIoc_of_le h1N_lt1.le] at hy
    have hy_lt1 : y < 1 := lt_of_le_of_ne hy.2 hy1
    have hy0 : y ≠ 0 := (h1N_pos.trans hy.1).ne'
    simp only [approxInteriorDensity_def, huv, ↓reduceIte, hy.1, hy_lt1, and_self, hc_eq,
      scaledInteriorKernel_eq_mul_edgeSelectionKernel (gamma j u v) hy0,
      edgeSelectionKernelExt_eq_of_ne_one hy1]; ring
  have hae2' : ∀ᵐ (y : ℝ) ∂volume, y ∈ uIoc (1 / N) 1 →
      (f y / y) * (c * (scaledFixationFactor (gamma j u v) *
        edgeSelectionKernelExt (gamma j u v) y)) =
        c * ((f y / y) * (scaledFixationFactor (gamma j u v) *
          edgeSelectionKernel (gamma j u v) y)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy1 _
    rw [edgeSelectionKernelExt_eq_of_ne_one hy1]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hf_int.const_mul (c * (N - scaledFixationFactor (gamma j u v)))).congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr hae1))
        ((hf_div_int.mul_continuousOn hcont2).congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr hae2)),
    ← intervalIntegral.integral_congr_ae hae1, ← intervalIntegral.integral_congr_ae hae2,
    intervalIntegral.integral_congr_ae hae2', intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

section NeutralBridges

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-site neutral normalization constant $\Omega_N^j = 1 + 2(1 + \ln N)\widehat{\theta}^j / L$
(`eq:mean_steadystate_neutral`, line 760). -/
theorem siteApproxNorm_neutral_eq {L : ℕ}
    (theta : V → V → ℝ) {gamma : Fin L → V → V → ℝ} (eta : Fin L → V → ℝ)
    (hneut : ∀ j u v, u ≠ v → gamma j u v = 0) (N : ℝ) (j : Fin L) :
    siteApproxNorm theta gamma eta N j =
      1 + 2 * (1 + Real.log N) * siteBoundaryMutationRate theta eta j / (L : ℝ) := by
  rw [siteApproxNorm_def, approxNorm_neutral (locusMutationRate theta L) (gamma j) (eta j) N
    (hneut j)]
  simp only [siteBoundaryMutationRate_def, totalLocusMutationRate_def, totalMutationRate_def,
    locusMutationRate_def]
  simp_rw [← Finset.sum_div, ← mul_div_assoc, ← Finset.sum_div]; ring

/-- Neutral average effective mutation rate $\widehat{\theta}_{\mathrm{eff}} =
\widehat{\theta}_{\mathrm{eff}}^{\,0}$ (`lst:summary_statistics_neutral` i), line 775). -/
theorem effectiveMutationRate_neutral_eq {L : ℕ} (hL : 0 < L)
    (theta : V → V → ℝ) {gamma : Fin L → V → V → ℝ} (eta : Fin L → V → ℝ)
    (hneut : ∀ j u v, u ≠ v → gamma j u v = 0)
    {theta0 : ℝ} (hsite : ∀ j, siteBoundaryMutationRate theta eta j = theta0) (N : ℝ) :
    effectiveMutationRate theta gamma eta N = neutralAvgEffectiveMutationRate theta0 N L := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [effectiveMutationRate_eq_avg]
  simp only [siteApproxNorm_neutral_eq theta eta hneut N, hsite, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold neutralAvgEffectiveMutationRate; field_simp [hLpos.ne']

/-- Expected number of neutral monomorphic sites $\mathbb{E}_N \langle \mathcal{X}_\infty,
f^\partial \rangle = L / \Omega_N$ (`lst:summary_statistics_neutral` iii), line 799). -/
theorem multiLocusApproxMean_neutral_boundary_eq {L : ℕ}
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (hneut : ∀ j u v, u ≠ v → gamma j u v = 0)
    (hsum : ∀ j, ∑ u, eta j u = 1)
    {theta0 : ℝ} (hsite : ∀ j, siteBoundaryMutationRate theta eta j = theta0) (N : ℝ) :
    multiLocusApproxMean theta gamma eta N (fun u v _ ↦ if u = v then (1 : ℝ) else 0) =
      neutralBoundarySites theta0 N L := by
  rw [multiLocusApproxMean_def]
  have hterm : ∀ j : Fin L,
      (∑ u : V, (if u = u then (1 : ℝ) else 0) *
          approxBoundaryProb (eta j) (siteApproxNorm theta gamma eta N j) u +
        ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          ∫ y in (0 : ℝ)..1,
            (if u = v then (1 : ℝ) else 0) *
              approxInteriorDensity (locusMutationRate theta L) (gamma j) (eta j)
                (siteApproxNorm theta gamma eta N j) N u v y) =
      1 / (1 + 2 * (1 + Real.log N) * theta0 / (L : ℝ)) := by
    intro j
    have hpoly0 :
        (∑ u : V, ∑ v ∈ Finset.univ.erase u,
          ∫ y in (0 : ℝ)..1,
            (if u = v then (1 : ℝ) else 0) *
              approxInteriorDensity (locusMutationRate theta L) (gamma j) (eta j)
                (siteApproxNorm theta gamma eta N j) N u v y) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v hv ↦ by
        simp [(Finset.ne_of_mem_erase hv).symm]
    rw [hpoly0, add_zero]
    simp only [↓reduceIte, one_mul, approxBoundaryProb_def, ← Finset.sum_div, hsum j,
      siteApproxNorm_neutral_eq theta eta hneut N, hsite j]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    neutralBoundarySites, mul_one_div]

private lemma multiLocusApproxMean_neutral_edge_eq {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (hneut : ∀ j u v, u ≠ v → gamma j u v = 0)
    {theta0 : ℝ} (hsite : ∀ j, siteBoundaryMutationRate theta eta j = theta0)
    {N : ℝ} (hN : 1 < N) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 (1 / N))
    (hf_div_int : IntervalIntegrable (fun y : ℝ ↦ f y / y) volume (1 / N) 1) :
    multiLocusApproxMean theta gamma eta N (fun u v y ↦ if u = v then 0 else f y) =
      2 * ((N - 1) * (∫ y in (0 : ℝ)..(1 / N), f y) + ∫ y in (1 / N)..1, f y / y) *
        neutralAvgEffectiveMutationRate theta0 N L := by
  set I := (N - 1) * (∫ y in (0 : ℝ)..(1 / N), f y) + ∫ y in (1 / N)..1, f y / y
  rw [multiLocusApproxMean_def]
  have hsite_sum : ∀ j : Fin L,
      (∑ u : V, (if u = u then (0 : ℝ) else f 0) *
          approxBoundaryProb (eta j) (siteApproxNorm theta gamma eta N j) u +
        ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          ∫ y in (0 : ℝ)..1,
            (if u = v then (0 : ℝ) else f y) *
              approxInteriorDensity (locusMutationRate theta L) (gamma j) (eta j)
                (siteApproxNorm theta gamma eta N j) N u v y) =
      (2 * I) * ((1 / (L : ℝ)) *
        (siteBoundaryMutationRate theta eta j / siteApproxNorm theta gamma eta N j)) := by
    intro j
    have heach : ∀ u : V, ∀ v ∈ Finset.univ.erase u,
        (∫ y in (0 : ℝ)..1,
          (if u = v then (0 : ℝ) else f y) *
            approxInteriorDensity (locusMutationRate theta L) (gamma j) (eta j)
              (siteApproxNorm theta gamma eta N j) N u v y) =
        (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) * I := by
      intro u v hv
      have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
      simp only [huv, ↓reduceIte]
      have hinner :
          (∫ y in (1 / N)..1, (f y / y) * (1 * edgeSelectionKernel 0 y)) =
            ∫ y in (1 / N)..1, f y / y :=
        intervalIntegral.integral_congr fun y _ ↦ by simp [edgeSelectionKernel_def]
      rw [single_site_approx_integral_eq hL theta gamma eta hN hf_int hf_div_int j huv,
        hneut j u v huv, scaledFixationFactor_zero, hinner]
    simp only [↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦ heach u v hv]
    simp_rw [← Finset.sum_mul]
    unfold siteBoundaryMutationRate totalLocusMutationRate
    have hcoeff :
        (∑ u : V, ∑ v ∈ Finset.univ.erase u,
          2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) =
        (2 / (L : ℝ)) *
          (∑ u : V, eta j u * ∑ v ∈ Finset.univ.erase u, theta u v) /
            siteApproxNorm theta gamma eta N j := by
      simp_rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hcoeff]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hsite_sum j]
  simp_rw [← Finset.mul_sum]
  rw [← effectiveMutationRate_eq_avg, effectiveMutationRate_neutral_eq hL theta eta hneut hsite N]

/-- Exact neutral polymorphic site count under the approximating density
$\mathbb{E}_N \langle \mathcal{X}_\infty, f^\circ \rangle =
2(1 - 1/N + \ln N)\widehat{\theta}_{\mathrm{eff}}^{\,0}$ for $1 < N$
(`lst:summary_statistics_neutral` iv), line 810). -/
theorem multiLocusApproxMean_neutral_polymorphic_eq {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (hneut : ∀ j u v, u ≠ v → gamma j u v = 0)
    {theta0 : ℝ} (hsite : ∀ j, siteBoundaryMutationRate theta eta j = theta0)
    {N : ℝ} (hN : 1 < N) :
    multiLocusApproxMean theta gamma eta N (fun u v _ ↦ if u = v then (0 : ℝ) else 1) =
      2 * (1 - 1 / N + Real.log N) * neutralAvgEffectiveMutationRate theta0 N L := by
  have hNpos : 0 < N := by linarith
  have hdiv_ii : IntervalIntegrable (fun y : ℝ ↦ (1 : ℝ) / y) volume (1 / N) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ((div_lt_one hNpos).mpr hN).le]
    exact (continuousOn_const.div continuousOn_id fun y hy ↦ by
      dsimp only [id_eq]; linarith [hy.1, one_div_pos.mpr hNpos]).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [multiLocusApproxMean_neutral_edge_eq hL hneut hsite hN intervalIntegrable_const hdiv_ii]
  have hi2 : (∫ y in (1 / N)..1, (1 : ℝ) / y) = Real.log N := by
    simp only [one_div]; rw [integral_inv_of_pos (inv_pos.mpr hNpos) zero_lt_one]; simp
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, hi2]
  rw [show (N - 1) * (1 / N) = 1 - 1 / N by field_simp [hNpos.ne']]

/-- Comparison between the exact neutral polymorphic site expectation and the asymptotic formula
$2(1 + \ln N)\widehat{\theta}_{\mathrm{eff}}^{\,0}$ (`lst:summary_statistics_neutral` iv),
line 810), exhibiting the $O(1 / N)$ small-frequency correction
$-(2 / N)\widehat{\theta}_{\mathrm{eff}}^{\,0}$ from $(N - 1)\int_0^{1/N} 1\,dy = 1 - 1/N$. -/
theorem multiLocusApproxMean_neutral_polymorphic_sub_eq {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (hneut : ∀ j u v, u ≠ v → gamma j u v = 0)
    {theta0 : ℝ} (hsite : ∀ j, siteBoundaryMutationRate theta eta j = theta0)
    {N : ℝ} (hN : 1 < N) :
    multiLocusApproxMean theta gamma eta N (fun u v _ ↦ if u = v then (0 : ℝ) else 1) =
      neutralPolymorphicSites theta0 N L -
        (2 / N) * neutralAvgEffectiveMutationRate theta0 N L := by
  rw [multiLocusApproxMean_neutral_polymorphic_eq hL hneut hsite hN, neutralPolymorphicSites]
  ring

/-- Exact finite-$N$ neutral pairwise nucleotide diversity per site
$\pi = \mathbb{E}_N \langle \mathcal{X}_\infty, h_m \rangle / L =
2(1 - 1/N - 2/(3N^2) + 2/(3N^3))\widehat{\theta}_{\mathrm{eff}}^{\,0} / L$ for $1 < N$
(`lst:summary_statistics_neutral` vi), line 850, retaining the $O(1/N)$ small-frequency
integral suppressed in `eq:mean_steadystate_neutral`). -/
theorem neutral_geneticDiversity_eq {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (hneut : ∀ j u v, u ≠ v → gamma j u v = 0)
    {theta0 : ℝ} (hsite : ∀ j, siteBoundaryMutationRate theta eta j = theta0)
    {N : ℝ} (hN : 1 < N) :
    multiLocusApproxMean theta gamma eta N
        (fun u v y ↦ if u = v then (0 : ℝ) else pairwiseDiversityKernel y) / (L : ℝ) =
      2 * (1 - 1 / N - 2 / (3 * N ^ 2) + 2 / (3 * N ^ 3)) *
        neutralAvgEffectiveMutationRate theta0 N L / (L : ℝ) := by
  have hNpos : 0 < N := by linarith
  have h1N_pos : 0 < 1 / N := one_div_pos.mpr hNpos
  have hf_cont : Continuous pairwiseDiversityKernel :=
    (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)
  have hdiv_ii :
      IntervalIntegrable (fun y : ℝ ↦ pairwiseDiversityKernel y / y) volume (1 / N) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ((div_lt_one hNpos).mpr hN).le]
    exact (hf_cont.continuousOn.div continuousOn_id fun y hy ↦ by
      dsimp only [id_eq]; linarith [hy.1, h1N_pos]).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [multiLocusApproxMean_neutral_edge_eq hL hneut hsite hN
    (hf_cont.intervalIntegrable 0 (1 / N)) hdiv_ii]
  have hi1 : (∫ y in (0 : ℝ)..(1 / N), pairwiseDiversityKernel y) =
      1 / N ^ 2 - 2 / (3 * N ^ 3) := by
    have h1 : IntervalIntegrable (fun y : ℝ ↦ 2 * y) volume 0 (1 / N) :=
      (by fun_prop : Continuous fun y : ℝ ↦ 2 * y).intervalIntegrable 0 (1 / N)
    have h2 : IntervalIntegrable (fun y : ℝ ↦ 2 * y ^ 2) volume 0 (1 / N) :=
      (by fun_prop : Continuous fun y : ℝ ↦ 2 * y ^ 2).intervalIntegrable 0 (1 / N)
    rw [intervalIntegral.integral_congr fun y _ ↦ (by unfold pairwiseDiversityKernel; ring :
          pairwiseDiversityKernel y = 2 * y - 2 * y ^ 2),
      intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num; field_simp [hNpos.ne']
  have hi2 : (∫ y in (1 / N)..1, pairwiseDiversityKernel y / y) = 1 - 2 / N + 1 / N ^ 2 := by
    have hrew : (∫ y in (1 / N)..1, pairwiseDiversityKernel y / y) =
        ∫ y in (1 / N)..1, ((2 : ℝ) - 2 * y) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le ((div_lt_one hNpos).mpr hN).le] at hy
      have hy0 : y ≠ 0 := by linarith [hy.1, h1N_pos]
      unfold pairwiseDiversityKernel; field_simp [hy0]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) volume (1 / N) 1 :=
      continuous_const.intervalIntegrable (1 / N) 1
    have h2 : IntervalIntegrable (fun y : ℝ ↦ 2 * y) volume (1 / N) 1 :=
      (by fun_prop : Continuous fun y : ℝ ↦ 2 * y).intervalIntegrable (1 / N) 1
    rw [hrew, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num; field_simp [hNpos.ne']; ring
  rw [hi1, hi2, show (N - 1) * (1 / N ^ 2 - 2 / (3 * N ^ 3)) + (1 - 2 / N + 1 / N ^ 2) =
    1 - 1 / N - 2 / (3 * N ^ 2) + 2 / (3 * N ^ 3) by field_simp [hNpos.ne']; ring]

/-- Asymptotic ($\mathcal{R}_N$-suppressed) neutral pairwise nucleotide diversity per site
$\pi = 2 \widehat{\theta}_{\mathrm{eff}}^{\,0} / L$ (`lst:summary_statistics_neutral` vi),
line 850). -/
theorem neutral_asymptotic_geneticDiversity_eq {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (hneut : ∀ j u v, u ≠ v → gamma j u v = 0)
    {theta0 : ℝ} (hsite : ∀ j, siteBoundaryMutationRate theta eta j = theta0) (N : ℝ) :
    2 * effectiveMutationRate theta gamma eta N *
        (∫ y in (0 : ℝ)..1, pairwiseDiversityKernel y / y) / (L : ℝ) =
      2 * neutralAvgEffectiveMutationRate theta0 N L / (L : ℝ) := by
  rw [effectiveMutationRate_neutral_eq hL theta eta hneut hsite N,
    integral_pairwiseDiversityKernel_div_id, mul_one]

end NeutralBridges

end NeutralSummaryStatistics

section SelectionUpperBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Upper bound $\Omega_N^j \le 1 + \frac{2 \widehat{\theta}^j (1 + \ln N)}{L}$ on the single-site
approximate normalization constant, valid for all $N > 0$ (proof of Theorem 2, line 931). -/
theorem siteApproxNorm_le {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    (N : ℝ) (j : Fin L) :
    siteApproxNorm theta gamma eta N j ≤
      1 + 2 * siteBoundaryMutationRate theta eta j * (1 + Real.log N) / (L : ℝ) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h0 := sum_jumpWeight_mul_selectionSkewIntegral_nonpos
    (fun u v ↦ div_nonneg (htheta u v) hLpos.le) (hanti j) (hdb j)
  have heq :
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        eta j u * (theta u v / (L : ℝ)) * selectionSkewIntegral (gamma j u v)) =
      (1 / (L : ℝ)) * ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        eta j u * theta u v * selectionSkewIntegral (gamma j u v) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  rw [heq] at h0
  have hpair_nonpos := nonpos_of_mul_nonpos_right h0 (one_div_pos.mpr hLpos)
  have hsplit :
      siteApproxNorm theta gamma eta N j =
        1 + 2 * siteBoundaryMutationRate theta eta j * (1 + Real.log N) / (L : ℝ) +
          (2 / (L : ℝ)) * ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            eta j u * theta u v * selectionSkewIntegral (gamma j u v) := by
    unfold siteApproxNorm siteBoundaryMutationRate totalLocusMutationRate locusMutationRate
    rw [approxNorm_def]
    have h1 :
        (∑ u : V, ∑ v ∈ Finset.univ.erase u,
          eta j u * (theta u v / (L : ℝ)) *
            (1 + Real.log N + selectionSkewIntegral (gamma j u v))) =
        ((1 + Real.log N) / (L : ℝ)) *
            (∑ u : V, eta j u * ∑ v ∈ Finset.univ.erase u, theta u v) +
          (1 / (L : ℝ)) *
            (∑ u : V, ∑ v ∈ Finset.univ.erase u,
              eta j u * theta u v * selectionSkewIntegral (gamma j u v)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    rw [h1]; ring
  rw [hsplit]
  linarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_two hLpos.le) hpair_nonpos]

/-- Lower bound $1 \le \Omega_N^j$ in the large-$N$ regime where $|\gamma_{uv}^j| \le 1 + \ln N$
for all $u \ne v$ (proof of Theorem 2, line 931). -/
theorem one_le_siteApproxNorm {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    (j : Fin L) {N : ℝ} (hN : ∀ u v, u ≠ v → |gamma j u v| ≤ 1 + Real.log N) :
    1 ≤ siteApproxNorm theta gamma eta N j := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  unfold siteApproxNorm
  rw [approxNorm_def]
  have hsum_nn : 0 ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      eta j u * locusMutationRate theta L u v *
        (1 + Real.log N + selectionSkewIntegral (gamma j u v)) := by
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_
    refine mul_nonneg (mul_nonneg ((hdb j).1 u) (div_nonneg (htheta u v) hLpos.le)) ?_
    linarith [(abs_le.mp (abs_selectionSkewIntegral_le_abs (gamma j u v))).1,
      hN u v (Finset.ne_of_mem_erase hv).symm]
  linarith

/-- Lower bound $1 \le \Omega_N^j$ in the large-$N$ regime where $N \ge 1$ and
$\omega_{\gamma_{uv}^j} \le N$ for all $u \ne v$ (proof of Theorem 2, line 931). -/
theorem one_le_siteApproxNorm_of_scaledFixationFactor_le {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    (j : Fin L) {N : ℝ} (hN1 : 1 ≤ N)
    (hN_omega : ∀ u v, u ≠ v → scaledFixationFactor (gamma j u v) ≤ N) :
    1 ≤ siteApproxNorm theta gamma eta N j := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  unfold siteApproxNorm
  rw [approxNorm_def]
  have hsum_nn : 0 ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      eta j u * locusMutationRate theta L u v *
        (1 + Real.log N + selectionSkewIntegral (gamma j u v)) := by
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    refine mul_nonneg (mul_nonneg ((hdb j).1 u) (div_nonneg (htheta u v) hLpos.le)) ?_
    have hK := abs_selectionSkewIntegral_le_one_add_log_of_scaledFixationFactor_le
      hN1 (hN_omega u v huv) (by rw [← hanti j v u]; exact hN_omega v u huv.symm)
    linarith [(abs_le.mp hK).1]
  linarith

/-- Two-sided bounds $1 \le \Omega_N^j \le 1 + \frac{2 \widehat{\theta}^j (1 + \ln N)}{L}$ on the
single-site approximate normalization constant (proof of Theorem 2, line 931). -/
theorem siteApproxNorm_bounds {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    (j : Fin L) {N : ℝ} (hN : ∀ u v, u ≠ v → |gamma j u v| ≤ 1 + Real.log N) :
    1 ≤ siteApproxNorm theta gamma eta N j ∧
      siteApproxNorm theta gamma eta N j ≤
        1 + 2 * siteBoundaryMutationRate theta eta j * (1 + Real.log N) / (L : ℝ) :=
  ⟨one_le_siteApproxNorm hL htheta hdb j hN, siteApproxNorm_le hL htheta hanti hdb N j⟩

/-- Theorem 2, part 1 (`thm:upper_bound` 1), lines 865–870) assuming $1 \le \Omega_N^j$ for all
loci $j$:
$$\frac{\theta_{\min}}{1 + 2 L^{-1} (1 + \ln N) \theta_{\min}} \le \widehat{\theta}_{\mathrm{eff}}
\le \widehat{\theta} \le \theta_{\max}.$$ -/
theorem theorem_two_part_one_of_siteApproxNorm_ge_one [Nonempty V] {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {N : ℝ} (hN1 : 1 ≤ N)
    (hOmega : ∀ j, 1 ≤ siteApproxNorm theta gamma eta N j) :
    minVertexMutationRate theta /
        (1 + 2 * (1 + Real.log N) * minVertexMutationRate theta / (L : ℝ)) ≤
      effectiveMutationRate theta gamma eta N ∧
    effectiveMutationRate theta gamma eta N ≤ avgBoundaryMutationRate theta eta ∧
    avgBoundaryMutationRate theta eta ≤ maxVertexMutationRate theta := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hsum : ∀ j, ∑ u, eta j u = 1 := fun j ↦ (hdb j).2.1
  have htheta_u_nn : ∀ u : V, 0 ≤ totalLocusMutationRate theta u := fun u ↦
    Finset.sum_nonneg fun v _ ↦ htheta u v
  have hmin_nn : 0 ≤ minVertexMutationRate theta :=
    (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun u _ ↦ htheta_u_nn u
  have hsite_nn : ∀ j : Fin L, 0 ≤ siteBoundaryMutationRate theta eta j := fun j ↦
    Finset.sum_nonneg fun u _ ↦ mul_nonneg ((hdb j).1 u) (htheta_u_nn u)
  have hsite_min : ∀ j : Fin L,
      minVertexMutationRate theta ≤ siteBoundaryMutationRate theta eta j := fun j ↦
    minVertexMutationRate_le_siteBoundaryMutationRate theta (fun j' u ↦ (hdb j').1 u) hsum j
  refine ⟨?_, ?_,
    avgBoundaryMutationRate_le_maxVertexMutationRate hL theta (fun j u ↦ (hdb j).1 u) hsum⟩
  · rw [effectiveMutationRate_eq_avg]
    set a := 2 * (1 + Real.log N) / (L : ℝ)
    have ha_nn : 0 ≤ a :=
      div_nonneg (mul_nonneg zero_le_two (by linarith [Real.log_nonneg hN1])) hLpos.le
    have hden_min_pos : 0 < 1 + a * minVertexMutationRate theta := by nlinarith
    have hterm : ∀ j : Fin L,
        minVertexMutationRate theta / (1 + a * minVertexMutationRate theta) ≤
          siteBoundaryMutationRate theta eta j / siteApproxNorm theta gamma eta N j := by
      intro j
      have hOm_ge1 := hOmega j
      have hOm_le : siteApproxNorm theta gamma eta N j ≤
          1 + a * siteBoundaryMutationRate theta eta j := by
        simpa [a, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using
          siteApproxNorm_le hL htheta hanti hdb N j
      have hden_j_pos : 0 < 1 + a * siteBoundaryMutationRate theta eta j := by
        nlinarith [hsite_min j]
      refine le_trans ?_ (div_le_div_of_nonneg_left (hsite_nn j) (by linarith) hOm_le)
      rw [div_le_div_iff₀ hden_min_pos hden_j_pos]; nlinarith [hsite_min j]
    have hsum_le :
        (L : ℝ) * (minVertexMutationRate theta / (1 + a * minVertexMutationRate theta)) ≤
          ∑ j : Fin L,
            siteBoundaryMutationRate theta eta j / siteApproxNorm theta gamma eta N j := by
      calc (L : ℝ) * (minVertexMutationRate theta / (1 + a * minVertexMutationRate theta))
            = ∑ _ : Fin L,
                minVertexMutationRate theta / (1 + a * minVertexMutationRate theta) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j : Fin L,
              siteBoundaryMutationRate theta eta j / siteApproxNorm theta gamma eta N j :=
            Finset.sum_le_sum fun j _ ↦ hterm j
    have hmul := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hLpos.le)
    have hcancel : (1 / (L : ℝ)) * ((L : ℝ) *
        (minVertexMutationRate theta / (1 + a * minVertexMutationRate theta))) =
        minVertexMutationRate theta /
          (1 + 2 * (1 + Real.log N) * minVertexMutationRate theta / (L : ℝ)) := by
      rw [← mul_assoc, one_div_mul_cancel hLpos.ne', one_mul,
        show a * minVertexMutationRate theta =
          2 * (1 + Real.log N) * minVertexMutationRate theta / (L : ℝ) by simp only [a]; ring]
    linarith
  · rw [effectiveMutationRate_eq_avg]
    unfold avgBoundaryMutationRate
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ div_le_self (hsite_nn j) (hOmega j))
      (one_div_nonneg.mpr hLpos.le)

/-- Theorem 2, part 1 (`thm:upper_bound` 1), lines 865–870): in the large-$N$ regime where
$1 \le N$ and $|\gamma_{uv}^j| \le 1 + \ln N$, the effective mutation rate satisfies
$$\frac{\theta_{\min}}{1 + 2 L^{-1} (1 + \ln N) \theta_{\min}} \le \widehat{\theta}_{\mathrm{eff}}
\le \widehat{\theta} \le \theta_{\max}.$$ -/
theorem theorem_two_part_one [Nonempty V] {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {N : ℝ} (hN1 : 1 ≤ N)
    (hN : ∀ j u v, u ≠ v → |gamma j u v| ≤ 1 + Real.log N) :
    minVertexMutationRate theta /
        (1 + 2 * (1 + Real.log N) * minVertexMutationRate theta / (L : ℝ)) ≤
      effectiveMutationRate theta gamma eta N ∧
    effectiveMutationRate theta gamma eta N ≤ avgBoundaryMutationRate theta eta ∧
    avgBoundaryMutationRate theta eta ≤ maxVertexMutationRate theta :=
  theorem_two_part_one_of_siteApproxNorm_ge_one hL htheta hanti hdb hN1
    fun j ↦ one_le_siteApproxNorm hL htheta hdb j (hN j)

private lemma sinh_div_mono {b a : ℝ} (hb : 0 < b) (hba : b < a) :
    (Real.exp b - Real.exp (-b)) / b ≤ (Real.exp a - Real.exp (-a)) / a := by
  have hd1 : deriv (fun t : ℝ ↦ Real.exp t - Real.exp (-t)) =
      fun t : ℝ ↦ Real.exp t + Real.exp (-t) := by
    ext t
    simpa [sub_eq_add_neg] using ((hasDerivAt_id t).exp.fun_sub (hasDerivAt_id t).neg.exp).deriv
  have hd2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp t + Real.exp (-t))
      (Real.exp x - Real.exp (-x)) x := fun x ↦ by
    simpa [sub_eq_add_neg] using (hasDerivAt_id x).exp.fun_add (hasDerivAt_id x).neg.exp
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ Real.exp t - Real.exp (-t)) := by
    refine convexOn_of_deriv2_nonneg (convex_Ici 0)
      ((Real.continuous_exp.comp continuous_id).sub
        (Real.continuous_exp.comp continuous_neg)).continuousOn
      (fun x _ ↦ ((hasDerivAt_id x).exp.sub
        (hasDerivAt_id x).neg.exp).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ by rw [hd1]; exact (hd2 x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hd1, (hd2 x).deriv]
    have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact hx.le
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  simpa only [Real.exp_zero, neg_zero, sub_self, sub_zero] using
    hconv.secant_mono_aux2 (x := (0 : ℝ)) (y := b) (z := a)
      (le_refl 0) (hb.trans hba).le hb hba

/-- Pair-symmetrized remainder nonnegativity
$R_{uv}^j(y) = \omega_\gamma^{-1} - J_\gamma(y) + \omega_{-\gamma}^{-1} - J_{-\gamma}(y) \ge 0$
for all $\gamma \in \mathbb{R}$ and $0 < y < 1$ (proof of Theorem 2, lines 1027–1035). -/
theorem edgeSelectionRemainder_nonneg (gamma : ℝ) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 ≤ (1 - scaledFixationFactor gamma * edgeSelectionKernel gamma y) +
      Real.exp (2 * gamma) *
        (1 - scaledFixationFactor (-gamma) * edgeSelectionKernel (-gamma) y) := by
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  by_cases hg : gamma = 0
  · simp [hg, scaledFixationFactor_zero, edgeSelectionKernel_def]
  · have hng : -gamma ≠ 0 := neg_ne_zero.mpr hg
    have h2g : 2 * gamma ≠ 0 := mul_ne_zero two_ne_zero hg
    have h2ng : 2 * -gamma ≠ 0 := mul_ne_zero two_ne_zero hng
    have h2g1y : 2 * gamma * (1 - y) ≠ 0 := mul_ne_zero h2g h1y.ne'
    have h2ng1y : 2 * -gamma * (1 - y) ≠ 0 := mul_ne_zero h2ng h1y.ne'
    simp only [edgeSelectionKernel_def, hg, hng, ↓reduceIte]
    rw [scaledFixationFactor_of_ne_zero hg, scaledFixationFactor_of_ne_zero hng]
    have hid :
        (1 - 2 * gamma / (1 - Real.exp (-2 * gamma)) *
            ((1 - Real.exp (-2 * gamma * (1 - y))) / (2 * gamma * (1 - y)))) +
          Real.exp (2 * gamma) *
            (1 - 2 * -gamma / (1 - Real.exp (-2 * -gamma)) *
              ((1 - Real.exp (-2 * -gamma * (1 - y))) / (2 * -gamma * (1 - y)))) =
        scaledFixationFactor gamma *
          ((Real.exp (2 * gamma) - Real.exp (-2 * gamma)) / (2 * gamma) -
            (Real.exp (2 * gamma * (1 - y)) - Real.exp (-2 * gamma * (1 - y))) /
              (2 * gamma * (1 - y))) := by
      rw [scaledFixationFactor_of_ne_zero hg]
      set E := Real.exp (-2 * gamma)
      set Ey := Real.exp (-2 * gamma * (1 - y))
      have hE_pos : 0 < E := Real.exp_pos _
      have hEy_pos : 0 < Ey := Real.exp_pos _
      have hE_inv : Real.exp (2 * gamma) = E⁻¹ := by simp [E, Real.exp_neg]
      have hEy_inv : Real.exp (2 * gamma * (1 - y)) = Ey⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have hE_neg : Real.exp (-2 * -gamma) = E⁻¹ := by rw [← hE_inv]; congr 1; ring
      have hEy_neg : Real.exp (-2 * -gamma * (1 - y)) = Ey⁻¹ := by rw [← hEy_inv]; congr 1; ring
      have hden1 : 1 - E ≠ 0 := fun heq ↦ h2g (by
        linarith [Real.exp_injective (by linarith [Real.exp_zero] : E = Real.exp 0)])
      have hden2' : 1 - E⁻¹ = -(E⁻¹ * (1 - E)) := by field_simp [hE_pos.ne']; ring
      rw [hE_neg, hEy_neg, hE_inv, hEy_inv, hden2']
      field_simp [hden1, hE_pos.ne', hEy_pos.ne', h2g, h2ng, h2g1y, h2ng1y]; ring
    rw [hid]
    refine mul_nonneg (scaledFixationFactor_pos gamma).le (sub_nonneg.mpr ?_)
    set a := |2 * gamma|
    set b := |2 * gamma| * (1 - y)
    have ha_pos : 0 < a := abs_pos.mpr h2g
    have hmono := sinh_div_mono (mul_pos ha_pos h1y) (by nlinarith : b < a)
    have h_eq_a : (Real.exp a - Real.exp (-a)) / a =
        (Real.exp (2 * gamma) - Real.exp (-2 * gamma)) / (2 * gamma) := by
      rcases lt_trichotomy (2 * gamma) 0 with hlt | heq | hgt
      · rw [show a = -(2 * gamma) from abs_of_neg hlt]; field_simp [h2g]; ring
      · exact absurd heq h2g
      · rw [show a = 2 * gamma from abs_of_pos hgt, neg_mul]
    have h_eq_b : (Real.exp b - Real.exp (-b)) / b =
        (Real.exp (2 * gamma * (1 - y)) - Real.exp (-2 * gamma * (1 - y))) /
          (2 * gamma * (1 - y)) := by
      rcases lt_trichotomy (2 * gamma) 0 with hlt | heq | hgt
      · rw [show b = -(2 * gamma * (1 - y)) by simp only [b, abs_of_neg hlt]; ring]
        field_simp [h2g1y]; ring
      · exact absurd heq h2g
      · rw [show b = 2 * gamma * (1 - y) by simp only [b, abs_of_pos hgt]]; congr 3; ring
    linarith

end SelectionUpperBounds

end Papers.arxiv_2302_07542
