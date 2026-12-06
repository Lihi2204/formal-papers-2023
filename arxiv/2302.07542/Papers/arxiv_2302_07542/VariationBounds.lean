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

public import Papers.arxiv_2302_07542.GeneticVariation

import Mathlib.Basic.Real.Basic

/-!
# Selection Upper Bounds and Concrete Genetic Variation Measures

This module formalizes Theorem 2 part 2 (`thm:upper_bound` 2, `eq:frequency_only` and
`eq:f_integrable`), Corollary 2 (`cor:equal_mutation_rates`), and Section 4.2 (bounds and exact
representations for the number of polymorphic sites, segregating sites in a sample, and pairwise
nucleotide diversity $\pi$) of Kaj, Mugal, and Müller (`arXiv:2302.07542`).

## Main declarations

* `Papers.arxiv_2302_07542.theorem_two_part_two_symmetric_edge_finite_N`,
  `Papers.arxiv_2302_07542.theorem_two_part_two_symmetric_edge_integrable`,
  `Papers.arxiv_2302_07542.theorem_two_part_two_finite_N`,
  `Papers.arxiv_2302_07542.theorem_two_part_two_integrable`: Theorem 2 part 2 (`thm:upper_bound`
  2), bounding $\mathbb{E}_N \langle \mathcal{X}_\infty, f \rangle$ by
  $2\widehat{\theta}_{\mathrm{eff}}$ and $2\widehat{\theta}$ times the neutral frequency functional,
  including the symmetric-edge generalization $f_{uv}(y) = f_{vu}(y)$ (`manuscript.tex` lines
  1045–1050).
* `Papers.arxiv_2302_07542.corollary_two_equal_mutation_rates`: Corollary 2
  (`cor:equal_mutation_rates`), showing selection-independent upper bounds under homogeneous
  mutation rates $\theta_u = \theta$.
* `Papers.arxiv_2302_07542.expectedPolymorphicSites`,
  `Papers.arxiv_2302_07542.expectedPolymorphicSites_eq_pair_sum`,
  `Papers.arxiv_2302_07542.expectedPolymorphicSites_le`: exact pair-sum formula
  (`manuscript.tex` line 1094) and upper bound
  $\sum_{j=1}^L \frac{\Omega_N^j - 1}{\Omega_N^j} \le 2\widehat{\theta}_{\mathrm{eff}}(1 + \ln N)$
  (`eq:upper_bound_nmb_segr_sites`).
* `Papers.arxiv_2302_07542.sampleSegregatingSites_le`: sample segregating-site bound
  $S_{N,L}^m \le 2\widehat{\theta}_{\mathrm{eff}} \sum_{k=1}^{m-1} 1/k$
  (`eq:upper_bound_segr_sites_sample`).
* `Papers.arxiv_2302_07542.geneticDiversity`,
  `Papers.arxiv_2302_07542.geneticDiversity_le`,
  `Papers.arxiv_2302_07542.asymptoticMultiLocusMean`,
  `Papers.arxiv_2302_07542.asymptoticMultiLocusMean_eq_pair_sum`,
  `Papers.arxiv_2302_07542.asymptoticGeneticDiversity`,
  `Papers.arxiv_2302_07542.asymptoticGeneticDiversity_eq_sum`: genetic diversity bound
  $\pi \le 2\widehat{\theta}_{\mathrm{eff}} / L$ and exact pair-sum representations (Section 4.2,
  lines 1069–1087).
* `Papers.arxiv_2302_07542.theorem_two_part_two_finite_N_counterexample_all`,
  `Papers.arxiv_2302_07542.theorem_two_part_two_finite_N_counterexample`: finite-$N$
  counterexample for all $N > 1$ (and at $N = 2$) showing the literal asymptotic bound
  (`eq:frequency_only`) can fail when $f(0+) = 0$ and $f > 0$ on $(0, 1/N)$.
-/

public section

namespace Papers.arxiv_2302_07542

open MeasureTheory Set Finset

section SelectionUpperBoundsPartTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma avgMonomorphicProb_eq {L : ℕ} (theta : V → V → ℝ)
    (gamma : Fin L → V → V → ℝ) (eta : Fin L → V → ℝ) (N : ℝ) (u : V) :
    avgMonomorphicProb theta gamma eta N u =
      (1 / (L : ℝ)) * ∑ j : Fin L, eta j u / siteApproxNorm theta gamma eta N j := rfl

private lemma effectiveMutationRate_eq {L : ℕ} (theta : V → V → ℝ)
    (gamma : Fin L → V → V → ℝ) (eta : Fin L → V → ℝ) (N : ℝ) :
    effectiveMutationRate theta gamma eta N =
      ∑ u : V, avgMonomorphicProb theta gamma eta N u * totalLocusMutationRate theta u := rfl

/-- Theorem 2, part 2, symmetric-edge finite-$N$ generalization (`manuscript.tex` lines
1045–1050): for any symmetric nonnegative edge functional $f_{uv}(y) = f_{vu}(y) \ge 0$ on
$[0, 1]$ with boundary value $0$,
$$0 \le \mathbb{E}_N \langle \mathcal{X}_\infty, f \rangle \le
2 \sum_{u \ne v} \widehat{\mu}_u \theta_{uv}
\left\{ N \int_0^{1/N} f_{uv}(y)\,dy + \int_{1/N}^1 \frac{f_{uv}(y)}{y}\,dy \right\}.$$ -/
theorem theorem_two_part_two_symmetric_edge_finite_N {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {N : ℝ} (hN : 1 < N)
    (hN_omega : ∀ j u v, u ≠ v → scaledFixationFactor (gamma j u v) ≤ N)
    {f : V → V → ℝ → ℝ}
    (hf_symm : ∀ u v y, u ≠ v → f u v y = f v u y)
    (hf_nn : ∀ u v, u ≠ v → ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f u v y)
    (hf_int : ∀ u v, u ≠ v → IntervalIntegrable (f u v) volume 0 (1 / N))
    (hf_div_int : ∀ u v, u ≠ v → IntervalIntegrable (fun y : ℝ ↦ f u v y / y) volume (1 / N) 1) :
    let F_edge : V → V → ℝ → ℝ := fun u v y ↦ if u = v then 0 else f u v y
    let coeff : V → V → ℝ := fun u v ↦
      (N * ∫ y in (0 : ℝ)..(1 / N), f u v y) + ∫ y in (1 / N)..1, f u v y / y
    0 ≤ multiLocusApproxMean theta gamma eta N F_edge ∧
      multiLocusApproxMean theta gamma eta N F_edge ≤
        2 * ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          avgMonomorphicProb theta gamma eta N u * theta u v * coeff u v := by
  intro F_edge coeff
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hNpos : 0 < N := by linarith
  have h1N_pos : 0 < 1 / N := one_div_pos.mpr hNpos
  have h1N_lt1 : 1 / N < 1 := (div_lt_one hNpos).mpr hN
  have hOmega_ge1 : ∀ j : Fin L, 1 ≤ siteApproxNorm theta gamma eta N j := fun j ↦
    one_le_siteApproxNorm_of_scaledFixationFactor_le hL htheta hanti hdb j hN.le (hN_omega j)
  have hOmega_pos : ∀ j : Fin L, 0 < siteApproxNorm theta gamma eta N j := fun j ↦
    by linarith [hOmega_ge1 j]
  have hint_f_nn : ∀ u v, u ≠ v → 0 ≤ ∫ y in (0 : ℝ)..(1 / N), f u v y := by
    intro u v huv
    rw [intervalIntegral.integral_of_le h1N_pos.le]
    refine setIntegral_nonneg measurableSet_Ioc fun y hy ↦
      hf_nn u v huv y ⟨hy.1.le, hy.2.trans h1N_lt1.le⟩
  have hmean_eq :
      multiLocusApproxMean theta gamma eta N F_edge =
        ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
            ((N - scaledFixationFactor (gamma j u v)) * (∫ y in (0 : ℝ)..(1 / N), f u v y) +
              ∫ y in (1 / N)..1,
                (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                  edgeSelectionKernel (gamma j u v) y)) := by
    rw [multiLocusApproxMean_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hb0 : ∑ u : V,
        F_edge u u 0 * approxBoundaryProb (eta j) (siteApproxNorm theta gamma eta N j) u = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      simp [F_edge]
    rw [hb0, zero_add]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    have hfun : (fun y : ℝ ↦ F_edge u v y *
        approxInteriorDensity (locusMutationRate theta L) (gamma j) (eta j)
          (siteApproxNorm theta gamma eta N j) N u v y) =
        (fun y : ℝ ↦ f u v y *
        approxInteriorDensity (locusMutationRate theta L) (gamma j) (eta j)
          (siteApproxNorm theta gamma eta N j) N u v y) := by
      ext y; simp [F_edge, huv]
    rw [hfun]
    exact single_site_approx_integral_eq hL theta gamma eta hN
      (hf_int u v huv) (hf_div_int u v huv) j huv
  refine ⟨?_, ?_⟩
  · rw [multiLocusApproxMean_def]
    refine Finset.sum_nonneg fun j _ ↦ add_nonneg ?_ ?_
    · refine Finset.sum_nonneg fun u _ ↦ ?_
      simp [F_edge]
    · refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_
      have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_nonneg measurableSet_Ioc fun y hy ↦ ?_
      have hf_y : 0 ≤ F_edge u v y := by
        simp only [F_edge, huv, ↓reduceIte]
        exact hf_nn u v huv y ⟨hy.1.le, hy.2⟩
      refine mul_nonneg hf_y ?_
      rw [approxInteriorDensity_def]
      simp only [huv, ↓reduceIte]
      have hc_nn : 0 ≤ 2 * eta j u * locusMutationRate theta L u v /
          siteApproxNorm theta gamma eta N j := by
        rw [locusMutationRate_def]
        exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two ((hdb j).1 u))
          (div_nonneg (htheta u v) hLpos.le)) (hOmega_pos j).le
      refine mul_nonneg hc_nn ?_
      split_ifs with h1 h2
      · rw [scaledInteriorKernel_def]
        by_cases hg : gamma j u v = 0
        · simp only [hg, ↓reduceIte]
          exact one_div_nonneg.mpr (h1N_pos.trans h1.1).le
        · simp only [hg, ↓reduceIte]
          have h1y : 0 < 1 - y := sub_pos.mpr h1.2
          have hy0 : 0 < y := h1N_pos.trans h1.1
          rcases lt_trichotomy (gamma j u v) 0 with hlt | h0 | hgt
          · exact div_nonneg_of_nonpos
              (mul_nonpos_of_nonneg_of_nonpos (scaledFixationFactor_pos _).le
                (sub_nonpos.mpr (Real.one_le_exp (by nlinarith))))
              (mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy0.le) h1y.le)
          · exact absurd h0 hg
          · exact div_nonneg
              (mul_nonneg (scaledFixationFactor_pos _).le
                (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))))
              (mul_nonneg (mul_nonneg (by linarith) hy0.le) h1y.le)
      · exact sub_nonneg.mpr (hN_omega j u v huv)
      · exact le_rfl
  · rw [hmean_eq]
    have hsite_step : ∀ j : Fin L,
        (∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
            ((N - scaledFixationFactor (gamma j u v)) * (∫ y in (0 : ℝ)..(1 / N), f u v y) +
              ∫ y in (1 / N)..1,
                (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                  edgeSelectionKernel (gamma j u v) y))) ≤
        (2 / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          ∑ u : V, ∑ v ∈ Finset.univ.erase u, eta j u * theta u v * coeff u v := by
      intro j
      have hfactor_pos : 0 < 2 / ((L : ℝ) * siteApproxNorm theta gamma eta N j) :=
        div_pos zero_lt_two (mul_pos hLpos (hOmega_pos j))
      have hrewrite :
          (∑ u : V, ∑ v ∈ Finset.univ.erase u,
            (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
              ((N - scaledFixationFactor (gamma j u v)) * (∫ y in (0 : ℝ)..(1 / N), f u v y) +
                ∫ y in (1 / N)..1,
                  (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                    edgeSelectionKernel (gamma j u v) y))) =
          (2 / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
            ∑ u : V, ∑ v ∈ Finset.univ.erase u,
              eta j u * theta u v *
                ((N - scaledFixationFactor (gamma j u v)) * (∫ y in (0 : ℝ)..(1 / N), f u v y) +
                  ∫ y in (1 / N)..1,
                    (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                      edgeSelectionKernel (gamma j u v) y)) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hrewrite]
      refine mul_le_mul_of_nonneg_left ?_ hfactor_pos.le
      have hpart1 :
          (∑ u : V, ∑ v ∈ Finset.univ.erase u,
            eta j u * theta u v *
              ((N - scaledFixationFactor (gamma j u v)) * (∫ y in (0 : ℝ)..(1 / N), f u v y))) ≤
          ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            eta j u * theta u v * (N * (∫ y in (0 : ℝ)..(1 / N), f u v y)) := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦ ?_
        have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith [scaledFixationFactor_pos (gamma j u v)])
            (hint_f_nn u v huv))
          (mul_nonneg ((hdb j).1 u) (htheta u v))
      have hpart2 :
          (∑ u : V, ∑ v ∈ Finset.univ.erase u,
            eta j u * theta u v *
              ∫ y in (1 / N)..1,
                (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                  edgeSelectionKernel (gamma j u v) y)) ≤
          ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            eta j u * theta u v * ∫ y in (1 / N)..1, f u v y / y := by
        have hswap_lhs :
            (∑ u : V, ∑ v ∈ Finset.univ.erase u,
              eta j v * theta v u *
                ∫ y in (1 / N)..1,
                  (f v u y / y) * (scaledFixationFactor (gamma j v u) *
                    edgeSelectionKernel (gamma j v u) y)) =
            ∑ u : V, ∑ v ∈ Finset.univ.erase u,
              eta j u * theta u v *
                ∫ y in (1 / N)..1,
                  (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                    edgeSelectionKernel (gamma j u v) y) := by
          simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_comm
        have hswap_rhs :
            (∑ u : V, ∑ v ∈ Finset.univ.erase u,
              eta j v * theta v u * ∫ y in (1 / N)..1, f v u y / y) =
            ∑ u : V, ∑ v ∈ Finset.univ.erase u,
              eta j u * theta u v * ∫ y in (1 / N)..1, f u v y / y := by
          simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_comm
        suffices h2 :
            (∑ u : V, ∑ v ∈ Finset.univ.erase u,
              eta j u * theta u v *
                ∫ y in (1 / N)..1,
                  (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                    edgeSelectionKernel (gamma j u v) y)) +
            (∑ u : V, ∑ v ∈ Finset.univ.erase u,
              eta j v * theta v u *
                ∫ y in (1 / N)..1,
                  (f v u y / y) * (scaledFixationFactor (gamma j v u) *
                    edgeSelectionKernel (gamma j v u) y)) ≤
            (∑ u : V, ∑ v ∈ Finset.univ.erase u,
              eta j u * theta u v * ∫ y in (1 / N)..1, f u v y / y) +
            (∑ u : V, ∑ v ∈ Finset.univ.erase u,
              eta j v * theta v u * ∫ y in (1 / N)..1, f v u y / y) by
          linarith [two_mul (∑ u : V, ∑ v ∈ Finset.univ.erase u,
            eta j u * theta u v *
              ∫ y in (1 / N)..1,
                (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                  edgeSelectionKernel (gamma j u v) y)),
            two_mul (∑ u : V, ∑ v ∈ Finset.univ.erase u,
              eta j u * theta u v * ∫ y in (1 / N)..1, f u v y / y),
            hswap_lhs, hswap_rhs]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
        have hγ : gamma j v u = -gamma j u v := hanti j v u
        have hηv : eta j v * theta v u = eta j u * theta u v * Real.exp (2 * gamma j u v) :=
          reverse_theta_mul_eq hL hanti hdb j huv
        have hf_vu : ∀ y : ℝ, f v u y = f u v y := fun y ↦ hf_symm v u y huv.symm
        simp_rw [hf_vu, hηv, hγ]
        have hi1 : IntervalIntegrable
            (fun y : ℝ ↦ (f u v y / y) * (scaledFixationFactor (gamma j u v) *
              edgeSelectionKernel (gamma j u v) y)) volume (1 / N) 1 := by
          have hcont : ContinuousOn
              (fun y : ℝ ↦ scaledFixationFactor (gamma j u v) *
                edgeSelectionKernelExt (gamma j u v) y) (Set.uIcc (1 / N) 1) :=
            ((continuous_const (y := scaledFixationFactor (gamma j u v))).mul
              (continuous_edgeSelectionKernelExt (gamma j u v))).continuousOn
          refine ((hf_div_int u v huv).mul_continuousOn hcont).congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy1
          rw [edgeSelectionKernelExt_eq_of_ne_one hy1]
        have hi2 : IntervalIntegrable
            (fun y : ℝ ↦ Real.exp (2 * gamma j u v) *
              ((f u v y / y) * (scaledFixationFactor (-gamma j u v) *
                edgeSelectionKernel (-gamma j u v) y))) volume (1 / N) 1 := by
          have hcont : ContinuousOn
              (fun y : ℝ ↦ scaledFixationFactor (-gamma j u v) *
                edgeSelectionKernelExt (-gamma j u v) y) (Set.uIcc (1 / N) 1) :=
            ((continuous_const (y := scaledFixationFactor (-gamma j u v))).mul
              (continuous_edgeSelectionKernelExt (-gamma j u v))).continuousOn
          refine (((hf_div_int u v huv).mul_continuousOn hcont).const_mul
            (Real.exp (2 * gamma j u v))).congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy1
          rw [edgeSelectionKernelExt_eq_of_ne_one hy1]
        calc
          (eta j u * theta u v *
                ∫ y in (1 / N)..1,
                  (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                    edgeSelectionKernel (gamma j u v) y)) +
              eta j u * theta u v * Real.exp (2 * gamma j u v) *
                ∫ y in (1 / N)..1,
                  (f u v y / y) * (scaledFixationFactor (-gamma j u v) *
                    edgeSelectionKernel (-gamma j u v) y)
              = (eta j u * theta u v) *
                  ∫ y in (1 / N)..1,
                    (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                      edgeSelectionKernel (gamma j u v) y +
                      Real.exp (2 * gamma j u v) *
                        (scaledFixationFactor (-gamma j u v) *
                          edgeSelectionKernel (-gamma j u v) y)) := by
                rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
                  ← intervalIntegral.integral_const_mul]
                simp_rw [mul_assoc (eta j u * theta u v)]
                rw [← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
                refine intervalIntegral.integral_congr (μ := volume) fun y _ ↦ by ring
          _ ≤ (eta j u * theta u v) *
                ∫ y in (1 / N)..1, (f u v y / y) * (1 + Real.exp (2 * gamma j u v)) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ((hdb j).1 u) (htheta u v))
              rw [intervalIntegral.integral_of_le h1N_lt1.le,
                intervalIntegral.integral_of_le h1N_lt1.le,
                ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
              have hi_lhs : IntegrableOn
                  (fun y : ℝ ↦ (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                    edgeSelectionKernel (gamma j u v) y +
                    Real.exp (2 * gamma j u v) *
                      (scaledFixationFactor (-gamma j u v) *
                        edgeSelectionKernel (-gamma j u v) y))) (Ioo (1 / N) 1) := by
                have h1 : IntervalIntegrable
                    (fun y : ℝ ↦ (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                      edgeSelectionKernelExt (gamma j u v) y)) volume (1 / N) 1 :=
                  (hf_div_int u v huv).mul_continuousOn
                    ((continuous_const (y := scaledFixationFactor (gamma j u v))).mul
                      (continuous_edgeSelectionKernelExt (gamma j u v))).continuousOn
                have h2 : IntervalIntegrable
                    (fun y : ℝ ↦ (f u v y / y) * (scaledFixationFactor (-gamma j u v) *
                      edgeSelectionKernelExt (-gamma j u v) y)) volume (1 / N) 1 :=
                  (hf_div_int u v huv).mul_continuousOn
                    ((continuous_const (y := scaledFixationFactor (-gamma j u v))).mul
                      (continuous_edgeSelectionKernelExt (-gamma j u v))).continuousOn
                have hsum_int : IntegrableOn
                    (fun y : ℝ ↦ (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                      edgeSelectionKernelExt (gamma j u v) y) +
                      Real.exp (2 * gamma j u v) *
                        ((f u v y / y) * (scaledFixationFactor (-gamma j u v) *
                          edgeSelectionKernelExt (-gamma j u v) y))) (Ioo (1 / N) 1) :=
                  ((h1.add (h2.const_mul _)).1).mono_set Ioo_subset_Ioc_self
                refine hsum_int.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
                dsimp only
                have hy1 : y ≠ 1 := hy.2.ne
                rw [edgeSelectionKernelExt_eq_of_ne_one hy1,
                  edgeSelectionKernelExt_eq_of_ne_one hy1]; ring
              have hi_rhs : IntegrableOn
                  (fun y : ℝ ↦ (f u v y / y) * (1 + Real.exp (2 * gamma j u v)))
                  (Ioo (1 / N) 1) :=
                (((hf_div_int u v huv).mul_const _).1).mono_set Ioo_subset_Ioc_self
              refine setIntegral_mono_on hi_lhs hi_rhs measurableSet_Ioo fun y hy ↦ ?_
              have hy0 : 0 < y := h1N_pos.trans hy.1
              have hrem := edgeSelectionRemainder_nonneg (gamma j u v) hy0 hy.2
              have hfy_nn : 0 ≤ f u v y / y :=
                div_nonneg (hf_nn u v huv y ⟨hy0.le, hy.2.le⟩) hy0.le
              nlinarith
          _ = (eta j u * theta u v * ∫ y in (1 / N)..1, f u v y / y) +
                eta j u * theta u v * Real.exp (2 * gamma j u v) *
                  ∫ y in (1 / N)..1, f u v y / y := by
              rw [intervalIntegral.integral_mul_const]
              ring
      have hsplit_l :
          (∑ u : V, ∑ v ∈ Finset.univ.erase u,
            eta j u * theta u v *
              ((N - scaledFixationFactor (gamma j u v)) * (∫ y in (0 : ℝ)..(1 / N), f u v y) +
                ∫ y in (1 / N)..1,
                  (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                    edgeSelectionKernel (gamma j u v) y))) =
          (∑ u : V, ∑ v ∈ Finset.univ.erase u,
            eta j u * theta u v *
              ((N - scaledFixationFactor (gamma j u v)) * (∫ y in (0 : ℝ)..(1 / N), f u v y))) +
            ∑ u : V, ∑ v ∈ Finset.univ.erase u,
              eta j u * theta u v *
                ∫ y in (1 / N)..1,
                  (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                    edgeSelectionKernel (gamma j u v) y) := by
        simp_rw [mul_add, ← Finset.sum_add_distrib]
      have hsplit_r :
          (∑ u : V, ∑ v ∈ Finset.univ.erase u, eta j u * theta u v * coeff u v) =
          (∑ u : V, ∑ v ∈ Finset.univ.erase u,
            eta j u * theta u v * (N * (∫ y in (0 : ℝ)..(1 / N), f u v y))) +
            ∑ u : V, ∑ v ∈ Finset.univ.erase u,
              eta j u * theta u v * ∫ y in (1 / N)..1, f u v y / y := by
        have hexp : ∀ u v, eta j u * theta u v * coeff u v =
            eta j u * theta u v * (N * (∫ y in (0 : ℝ)..(1 / N), f u v y)) +
              eta j u * theta u v * ∫ y in (1 / N)..1, f u v y / y := fun u v ↦ by
          simp only [coeff]; ring
        simp_rw [hexp, Finset.sum_add_distrib]
      rw [hsplit_l, hsplit_r]
      exact add_le_add hpart1 hpart2
    calc
      ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
            ((N - scaledFixationFactor (gamma j u v)) * (∫ y in (0 : ℝ)..(1 / N), f u v y) +
              ∫ y in (1 / N)..1,
                (f u v y / y) * (scaledFixationFactor (gamma j u v) *
                  edgeSelectionKernel (gamma j u v) y))
          ≤ ∑ j : Fin L, (2 / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
              ∑ u : V, ∑ v ∈ Finset.univ.erase u, eta j u * theta u v * coeff u v :=
            Finset.sum_le_sum fun j _ ↦ hsite_step j
      _ = 2 * ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            avgMonomorphicProb theta gamma eta N u * theta u v * coeff u v := by
            simp_rw [avgMonomorphicProb_eq, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Theorem 2, part 2, symmetric-edge integrable generalization (`manuscript.tex` lines
1045–1050): when $f_{uv}(y) = f_{vu}(y) \ge 0$ and $\int_0^1 y^{-1} f_{uv}(y)\,dy < \infty$ for
all $u \ne v$,
$$0 \le \mathbb{E}_N \langle \mathcal{X}_\infty, f \rangle \le
2 \sum_{u \ne v} \widehat{\mu}_u \theta_{uv} \int_0^1 \frac{f_{uv}(y)}{y}\,dy.$$ -/
theorem theorem_two_part_two_symmetric_edge_integrable {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {N : ℝ} (hN : 1 < N)
    (hN_omega : ∀ j u v, u ≠ v → scaledFixationFactor (gamma j u v) ≤ N)
    {f : V → V → ℝ → ℝ}
    (hf_symm : ∀ u v y, u ≠ v → f u v y = f v u y)
    (hf_nn : ∀ u v, u ≠ v → ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f u v y)
    (hf_int : ∀ u v, u ≠ v → IntervalIntegrable (f u v) volume 0 (1 / N))
    (hf_div_full : ∀ u v, u ≠ v → IntervalIntegrable (fun y : ℝ ↦ f u v y / y) volume 0 1) :
    let F_edge : V → V → ℝ → ℝ := fun u v y ↦ if u = v then 0 else f u v y
    0 ≤ multiLocusApproxMean theta gamma eta N F_edge ∧
      multiLocusApproxMean theta gamma eta N F_edge ≤
        2 * ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          avgMonomorphicProb theta gamma eta N u * theta u v *
            (∫ y in (0 : ℝ)..1, f u v y / y) := by
  intro F_edge
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hNpos : 0 < N := by linarith
  have h1N_pos : 0 < 1 / N := one_div_pos.mpr hNpos
  have h1N_lt1 : 1 / N < 1 := (div_lt_one hNpos).mpr hN
  have hf_div_1 : ∀ u v, u ≠ v →
      IntervalIntegrable (fun y : ℝ ↦ f u v y / y) volume 0 (1 / N) := fun u v huv ↦
    (hf_div_full u v huv).mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le h1N_pos.le]
      exact Icc_subset_Icc_right h1N_lt1.le)
  have hf_div_2 : ∀ u v, u ≠ v →
      IntervalIntegrable (fun y : ℝ ↦ f u v y / y) volume (1 / N) 1 := fun u v huv ↦
    (hf_div_full u v huv).mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le h1N_lt1.le]
      exact Icc_subset_Icc_left h1N_pos.le)
  have hfin := theorem_two_part_two_symmetric_edge_finite_N hL htheta hanti hdb hN hN_omega
    hf_symm hf_nn hf_int hf_div_2
  have hOmega_pos : ∀ j : Fin L, 0 < siteApproxNorm theta gamma eta N j := fun j ↦ by
    linarith [one_le_siteApproxNorm_of_scaledFixationFactor_le hL htheta hanti hdb j hN.le
      (hN_omega j)]
  have hmu_nn : ∀ u : V, 0 ≤ avgMonomorphicProb theta gamma eta N u := fun u ↦ by
    rw [avgMonomorphicProb_eq]
    exact mul_nonneg (one_div_nonneg.mpr hLpos.le)
      (Finset.sum_nonneg fun j _ ↦ div_nonneg ((hdb j).1 u) (hOmega_pos j).le)
  have hcoeff_le : ∀ u v, u ≠ v →
      (N * ∫ y in (0 : ℝ)..(1 / N), f u v y) + ∫ y in (1 / N)..1, f u v y / y ≤
        ∫ y in (0 : ℝ)..1, f u v y / y := by
    intro u v huv
    have hsmall_le : N * (∫ y in (0 : ℝ)..(1 / N), f u v y) ≤
        ∫ y in (0 : ℝ)..(1 / N), f u v y / y := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le h1N_pos.le,
        intervalIntegral.integral_of_le h1N_pos.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_mono_on (((hf_int u v huv).const_mul N).1.mono_set Ioo_subset_Ioc_self)
        ((hf_div_1 u v huv).1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo fun y hy ↦ ?_
      have hy0 : 0 < y := hy.1
      have hNy : N * y ≤ 1 := (le_div_iff₀' hNpos).mp hy.2.le
      rw [le_div_iff₀ hy0]
      have hfy_nn : 0 ≤ f u v y := hf_nn u v huv y ⟨hy0.le, hy.2.le.trans h1N_lt1.le⟩
      nlinarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_div_1 u v huv) (hf_div_2 u v huv)]
    linarith
  refine ⟨hfin.1, hfin.2.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)⟩
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦ ?_
  have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
  exact mul_le_mul_of_nonneg_left (hcoeff_le u v huv) (mul_nonneg (hmu_nn u) (htheta u v))

/-- Theorem 2, part 2 (`thm:upper_bound` 2, `eq:frequency_only`, finite-$N$ exact bound): for any
nonnegative frequency functional $f$ on $[0, 1]$ with $f(0) = 0$,
$$0 \le \mathbb{E}_N \langle \mathcal{X}_\infty, f \rangle \le
2 \widehat{\theta}_{\mathrm{eff}} \left\{ N \int_0^{1/N} f(y)\,dy +
\int_{1/N}^1 \frac{f(y)}{y}\,dy \right\} \le
2 \widehat{\theta} \left\{ N \int_0^{1/N} f(y)\,dy +
\int_{1/N}^1 \frac{f(y)}{y}\,dy \right\}.$$ -/
theorem theorem_two_part_two_finite_N {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {N : ℝ} (hN : 1 < N)
    (hN_omega : ∀ j u v, u ≠ v → scaledFixationFactor (gamma j u v) ≤ N)
    {f : ℝ → ℝ} (hf_nn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f y)
    (hf_int : IntervalIntegrable f volume 0 (1 / N))
    (hf_div_int : IntervalIntegrable (fun y : ℝ ↦ f y / y) volume (1 / N) 1) :
    let F_edge : V → V → ℝ → ℝ := fun u v y ↦ if u = v then 0 else f y
    let coeff := (N * ∫ y in (0 : ℝ)..(1 / N), f y) + ∫ y in (1 / N)..1, f y / y
    0 ≤ multiLocusApproxMean theta gamma eta N F_edge ∧
      multiLocusApproxMean theta gamma eta N F_edge ≤
        2 * effectiveMutationRate theta gamma eta N * coeff ∧
      2 * effectiveMutationRate theta gamma eta N * coeff ≤
        2 * avgBoundaryMutationRate theta eta * coeff := by
  intro F_edge coeff
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hNpos : 0 < N := by linarith
  have h1N_pos : 0 < 1 / N := one_div_pos.mpr hNpos
  have h1N_lt1 : 1 / N < 1 := (div_lt_one hNpos).mpr hN
  have hsymm := theorem_two_part_two_symmetric_edge_finite_N hL htheta hanti hdb hN hN_omega
    (f := fun _ _ y ↦ f y) (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ hf_nn)
    (fun _ _ _ ↦ hf_int) (fun _ _ _ ↦ hf_div_int)
  have hsum_eq :
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        avgMonomorphicProb theta gamma eta N u * theta u v * coeff) =
      effectiveMutationRate theta gamma eta N * coeff := by
    rw [effectiveMutationRate_eq]
    simp_rw [totalLocusMutationRate_def, Finset.mul_sum, Finset.sum_mul]
  have hOmega_ge1 : ∀ j : Fin L, 1 ≤ siteApproxNorm theta gamma eta N j := fun j ↦
    one_le_siteApproxNorm_of_scaledFixationFactor_le hL htheta hanti hdb j hN.le (hN_omega j)
  have hsite_nn : ∀ j : Fin L, 0 ≤ siteBoundaryMutationRate theta eta j := fun j ↦
    Finset.sum_nonneg fun u _ ↦
      mul_nonneg ((hdb j).1 u) (Finset.sum_nonneg fun v _ ↦ htheta u v)
  have heff_le : effectiveMutationRate theta gamma eta N ≤ avgBoundaryMutationRate theta eta := by
    rw [effectiveMutationRate_eq_avg, avgBoundaryMutationRate_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ div_le_self (hsite_nn j) (hOmega_ge1 j))
      (one_div_nonneg.mpr hLpos.le)
  have hcoeff_nn : 0 ≤ coeff := by
    have h1 : 0 ≤ ∫ y in (0 : ℝ)..(1 / N), f y := by
      rw [intervalIntegral.integral_of_le h1N_pos.le]
      exact setIntegral_nonneg measurableSet_Ioc fun y hy ↦ hf_nn y ⟨hy.1.le, hy.2.trans h1N_lt1.le⟩
    have h2 : 0 ≤ ∫ y in (1 / N)..1, f y / y := by
      rw [intervalIntegral.integral_of_le h1N_lt1.le]
      exact setIntegral_nonneg measurableSet_Ioc fun y hy ↦
        div_nonneg (hf_nn y ⟨h1N_pos.le.trans hy.1.le, hy.2⟩) (h1N_pos.trans hy.1).le
    exact add_nonneg (mul_nonneg hNpos.le h1) h2
  refine ⟨hsymm.1, ?_, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left heff_le zero_le_two) hcoeff_nn⟩
  calc multiLocusApproxMean theta gamma eta N F_edge
      ≤ 2 * ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          avgMonomorphicProb theta gamma eta N u * theta u v * coeff := hsymm.2
    _ = 2 * effectiveMutationRate theta gamma eta N * coeff := by
          rw [hsum_eq]; ring

/-- Theorem 2, part 2 (`thm:upper_bound` 2, `eq:f_integrable`): when $\int_0^1 y^{-1} f(y)\,dy
< \infty$,
$$0 \le \mathbb{E}_N \langle \mathcal{X}_\infty, f \rangle \le
2 \widehat{\theta}_{\mathrm{eff}} \int_0^1 \frac{f(y)}{y}\,dy \le
2 \widehat{\theta} \int_0^1 \frac{f(y)}{y}\,dy.$$ -/
theorem theorem_two_part_two_integrable {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {N : ℝ} (hN : 1 < N)
    (hN_omega : ∀ j u v, u ≠ v → scaledFixationFactor (gamma j u v) ≤ N)
    {f : ℝ → ℝ} (hf_nn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f y)
    (hf_int : IntervalIntegrable f volume 0 (1 / N))
    (hf_div_full : IntervalIntegrable (fun y : ℝ ↦ f y / y) volume 0 1) :
    let F_edge : V → V → ℝ → ℝ := fun u v y ↦ if u = v then 0 else f y
    0 ≤ multiLocusApproxMean theta gamma eta N F_edge ∧
      multiLocusApproxMean theta gamma eta N F_edge ≤
        2 * effectiveMutationRate theta gamma eta N * (∫ y in (0 : ℝ)..1, f y / y) ∧
      2 * effectiveMutationRate theta gamma eta N * (∫ y in (0 : ℝ)..1, f y / y) ≤
        2 * avgBoundaryMutationRate theta eta * (∫ y in (0 : ℝ)..1, f y / y) := by
  intro F_edge
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hNpos : 0 < N := by linarith
  have h1N_pos : 0 < 1 / N := one_div_pos.mpr hNpos
  have h1N_lt1 : 1 / N < 1 := (div_lt_one hNpos).mpr hN
  have hf_div_1 : IntervalIntegrable (fun y : ℝ ↦ f y / y) volume 0 (1 / N) :=
    hf_div_full.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le h1N_pos.le]
      exact Icc_subset_Icc_right h1N_lt1.le)
  have hf_div_2 : IntervalIntegrable (fun y : ℝ ↦ f y / y) volume (1 / N) 1 :=
    hf_div_full.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le h1N_lt1.le]
      exact Icc_subset_Icc_left h1N_pos.le)
  have hfin := theorem_two_part_two_finite_N hL htheta hanti hdb hN hN_omega
    hf_nn hf_int hf_div_2
  have hsmall_le : N * (∫ y in (0 : ℝ)..(1 / N), f y) ≤ ∫ y in (0 : ℝ)..(1 / N), f y / y := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le h1N_pos.le,
      intervalIntegral.integral_of_le h1N_pos.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on ((hf_int.const_mul N).1.mono_set Ioo_subset_Ioc_self)
      (hf_div_1.1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo fun y hy ↦ ?_
    have hy0 : 0 < y := hy.1
    have hNy : N * y ≤ 1 := (le_div_iff₀' hNpos).mp hy.2.le
    rw [le_div_iff₀ hy0]
    have hfy_nn : 0 ≤ f y := hf_nn y ⟨hy0.le, hy.2.le.trans h1N_lt1.le⟩
    nlinarith
  have hcoeff_le :
      (N * (∫ y in (0 : ℝ)..(1 / N), f y) + ∫ y in (1 / N)..1, f y / y) ≤
        ∫ y in (0 : ℝ)..1, f y / y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hf_div_1 hf_div_2]
    linarith
  have hint_full_nn : 0 ≤ ∫ y in (0 : ℝ)..1, f y / y := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_nonneg measurableSet_Ioc fun y hy ↦
      div_nonneg (hf_nn y ⟨hy.1.le, hy.2⟩) hy.1.le
  have hsite_nn : ∀ j : Fin L, 0 ≤ siteBoundaryMutationRate theta eta j := fun j ↦
    Finset.sum_nonneg fun u _ ↦
      mul_nonneg ((hdb j).1 u) (Finset.sum_nonneg fun v _ ↦ htheta u v)
  have hOmega_ge1 : ∀ j : Fin L, 1 ≤ siteApproxNorm theta gamma eta N j := fun j ↦
    one_le_siteApproxNorm_of_scaledFixationFactor_le hL htheta hanti hdb j hN.le (hN_omega j)
  have heff_nn : 0 ≤ effectiveMutationRate theta gamma eta N := by
    rw [effectiveMutationRate_eq_avg]
    refine mul_nonneg (one_div_nonneg.mpr hLpos.le) (Finset.sum_nonneg fun j _ ↦ ?_)
    have hOmega_pos : 0 < siteApproxNorm theta gamma eta N j := by linarith [hOmega_ge1 j]
    exact div_nonneg (hsite_nn j) hOmega_pos.le
  have heff_le : effectiveMutationRate theta gamma eta N ≤ avgBoundaryMutationRate theta eta := by
    rw [effectiveMutationRate_eq_avg, avgBoundaryMutationRate_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ div_le_self (hsite_nn j) (hOmega_ge1 j))
      (one_div_nonneg.mpr hLpos.le)
  refine ⟨hfin.1, ?_, ?_⟩
  · exact hfin.2.1.trans (mul_le_mul_of_nonneg_left hcoeff_le (mul_nonneg zero_le_two heff_nn))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left heff_le zero_le_two) hint_full_nn

/-- Corollary 2 (`cor:equal_mutation_rates`, lines 891–913): under homogeneous mutation rates
$\theta_u = \theta$ for all $u \in \mathcal{V}$, the selection-independent upper bounds coincide
with the neutral bounds with constant $\theta$. The finite-$N$ bound holds without requiring
$\int_0^1 y^{-1} f(y)\,dy < \infty$ (covering e.g. $f = 1$ on $(0, 1]$), while the full $[0, 1]$
integrable bound follows under `IntervalIntegrable (fun y ↦ f y / y) volume 0 1`. -/
theorem corollary_two_equal_mutation_rates [Nonempty V] {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {thetaVal : ℝ} (hhom : IsHomogeneousMutation theta thetaVal)
    {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {N : ℝ} (hN : 1 < N)
    (hN_omega : ∀ j u v, u ≠ v → scaledFixationFactor (gamma j u v) ≤ N)
    {f : ℝ → ℝ} (hf_nn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f y)
    (hf_int : IntervalIntegrable f volume 0 (1 / N))
    (hf_div_int : IntervalIntegrable (fun y : ℝ ↦ f y / y) volume (1 / N) 1) :
    let F_edge : V → V → ℝ → ℝ := fun u v y ↦ if u = v then 0 else f y
    avgBoundaryMutationRate theta eta = thetaVal ∧
      thetaVal / (1 + 2 * (1 + Real.log N) * thetaVal / (L : ℝ)) ≤
        effectiveMutationRate theta gamma eta N ∧
      effectiveMutationRate theta gamma eta N ≤ thetaVal ∧
      multiLocusApproxMean theta gamma eta N F_edge ≤
        2 * thetaVal *
          ((N * ∫ y in (0 : ℝ)..(1 / N), f y) + ∫ y in (1 / N)..1, f y / y) ∧
      (IntervalIntegrable (fun y : ℝ ↦ f y / y) volume 0 1 →
        multiLocusApproxMean theta gamma eta N F_edge ≤
          2 * thetaVal * (∫ y in (0 : ℝ)..1, f y / y)) := by
  intro F_edge
  have hsum : ∀ j, ∑ u, eta j u = 1 := fun j ↦ (hdb j).2.1
  have havg := avgBoundaryMutationRate_of_homogeneous hL hhom hsum
  have hfn : totalLocusMutationRate theta = fun _ ↦ thetaVal := funext hhom
  have hmin : minVertexMutationRate theta = thetaVal := by
    rw [minVertexMutationRate_def, hfn]
    exact Finset.inf'_const Finset.univ_nonempty thetaVal
  have hmax : maxVertexMutationRate theta = thetaVal := by
    rw [maxVertexMutationRate_def, hfn]
    exact Finset.sup'_const Finset.univ_nonempty thetaVal
  have hp1 := theorem_two_part_one_of_siteApproxNorm_ge_one hL htheta hanti hdb hN.le fun j ↦
    one_le_siteApproxNorm_of_scaledFixationFactor_le hL htheta hanti hdb j hN.le (hN_omega j)
  rw [hmin, hmax, havg] at hp1
  have hfin := theorem_two_part_two_finite_N hL htheta hanti hdb hN hN_omega
    hf_nn hf_int hf_div_int
  rw [havg] at hfin
  refine ⟨havg, hp1.1, hp1.2.1, hfin.2.1.trans hfin.2.2, fun hf_div_full ↦ ?_⟩
  have hint := theorem_two_part_two_integrable hL htheta hanti hdb hN hN_omega
    hf_nn hf_int hf_div_full
  rw [havg] at hint
  exact hint.2.1.trans hint.2.2

end SelectionUpperBoundsPartTwo

section ConcreteVariationMeasures

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expected number of polymorphic sites $\sum_{j=1}^L \frac{\Omega_N^j - 1}{\Omega_N^j}$ in a
sequence of length $L$ (Section 4.2, line 1093). -/
@[expose] noncomputable def expectedPolymorphicSites {L : ℕ} (theta : V → V → ℝ)
    (gamma : Fin L → V → V → ℝ) (eta : Fin L → V → ℝ) (N : ℝ) : ℝ :=
  ∑ j : Fin L, (siteApproxNorm theta gamma eta N j - 1) / siteApproxNorm theta gamma eta N j

lemma expectedPolymorphicSites_def {L : ℕ} (theta : V → V → ℝ)
    (gamma : Fin L → V → V → ℝ) (eta : Fin L → V → ℝ) (N : ℝ) :
    expectedPolymorphicSites theta gamma eta N =
      ∑ j : Fin L, (siteApproxNorm theta gamma eta N j - 1) / siteApproxNorm theta gamma eta N j :=
  rfl

private lemma neutralAvgEffectiveMutationRate_eq (theta0 N : ℝ) (L : ℕ) :
    neutralAvgEffectiveMutationRate theta0 N L =
      theta0 / (1 + 2 * (1 + Real.log N) * theta0 / (L : ℝ)) := rfl

/-- Upper bound $\mathbb{E}_N \langle \mathcal{X}_\infty, f^\circ \rangle \le
2 \widehat{\theta}_{\mathrm{eff}} (1 + \ln N)$ on the expected number of segregating sites
under selection (`eq:upper_bound_nmb_segr_sites`). -/
theorem polymorphicSitesMean_le {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {N : ℝ} (hN : 1 < N)
    (hN_omega : ∀ j u v, u ≠ v → scaledFixationFactor (gamma j u v) ≤ N) :
    multiLocusApproxMean theta gamma eta N (fun u v _ ↦ if u = v then 0 else 1) ≤
      2 * effectiveMutationRate theta gamma eta N * (1 + Real.log N) := by
  have hNpos : 0 < N := by linarith
  have h1N_pos : 0 < 1 / N := one_div_pos.mpr hNpos
  have h1N_lt1 : 1 / N < 1 := (div_lt_one hNpos).mpr hN
  let f0 : ℝ → ℝ := fun y ↦ if y = 0 then 0 else 1
  have hae_one : f0 =ᵐ[volume] fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy0
    have hy0' : y ≠ 0 := hy0
    simp [f0, hy0']
  have hf0_int : IntervalIntegrable f0 volume 0 (1 / N) :=
    (intervalIntegrable_const (c := (1 : ℝ))).congr_ae (ae_restrict_of_ae hae_one.symm)
  have hf0_div_int : IntervalIntegrable (fun y : ℝ ↦ f0 y / y) volume (1 / N) 1 := by
    have h1 : IntervalIntegrable (fun y : ℝ ↦ (1 : ℝ) / y) volume (1 / N) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le h1N_lt1.le]
      refine continuousOn_const.div continuousOn_id fun y hy ↦ ?_
      linarith [hy.1]
    refine h1.congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy0
    have hy0' : y ≠ 0 := hy0
    simp [f0, hy0']
  have hbound := theorem_two_part_two_finite_N hL htheta hanti hdb hN hN_omega
    (f := f0) (fun y _ ↦ by dsimp [f0]; split_ifs <;> norm_num)
    hf0_int hf0_div_int
  have hmean_eq :
      multiLocusApproxMean theta gamma eta N (fun u v _ ↦ if u = v then 0 else 1) =
        multiLocusApproxMean theta gamma eta N (fun u v y ↦ if u = v then 0 else f0 y) := by
    rw [multiLocusApproxMean_def, multiLocusApproxMean_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun u _ ↦ by simp)
      (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_)
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy0 _
    have hy0' : y ≠ 0 := hy0
    simp [f0, huv, hy0']
  have hint_f0 : (∫ y in (0 : ℝ)..(1 / N), f0 y) = 1 / N := by
    rw [intervalIntegral.integral_congr_ae (hae_one.mono fun _ h _ ↦ h),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  have hint_div : (∫ y in (1 / N)..1, f0 y / y) = Real.log N := by
    have hae : ∀ᵐ (y : ℝ) ∂volume, y ∈ uIoc (1 / N) 1 → f0 y / y = 1 / y := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy0 _
      have hy0' : y ≠ 0 := hy0
      simp [f0, hy0']
    rw [intervalIntegral.integral_congr_ae hae,
      integral_one_div_of_pos h1N_pos zero_lt_one,
      one_div_one_div]
  have hcoeff :
      (N * ∫ y in (0 : ℝ)..(1 / N), f0 y) + ∫ y in (1 / N)..1, f0 y / y =
        1 + Real.log N := by
    rw [hint_f0, hint_div, mul_one_div_cancel hNpos.ne']
  rw [hmean_eq]
  rw [hcoeff] at hbound
  exact hbound.2.1

/-- Pair-sum representation of the expected number of polymorphic sites (`manuscript.tex` line
1094):
$$\sum_{j=1}^L \frac{\Omega_N^j - 1}{\Omega_N^j} = \sum_{j=1}^L
\frac{\sum_{u \ne v} \eta_u^j \theta_{uv}
\{(1 + \ln N + K_{\gamma_{uv}^j}) + e^{2\gamma_{uv}^j}(1 + \ln N - K_{\gamma_{uv}^j})\}}
{L + \sum_{u \ne v} \eta_u^j \theta_{uv}
\{(1 + \ln N + K_{\gamma_{uv}^j}) + e^{2\gamma_{uv}^j}(1 + \ln N - K_{\gamma_{uv}^j})\}}.$$ -/
theorem expectedPolymorphicSites_eq_pair_sum {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    (N : ℝ) :
    expectedPolymorphicSites theta gamma eta N =
      ∑ j : Fin L,
        (∑ u : V, ∑ v ∈ Finset.univ.erase u,
          eta j u * theta u v *
            ((1 + Real.log N + selectionSkewIntegral (gamma j u v)) +
              Real.exp (2 * gamma j u v) *
                (1 + Real.log N - selectionSkewIntegral (gamma j u v)))) /
        ((L : ℝ) + ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          eta j u * theta u v *
            ((1 + Real.log N + selectionSkewIntegral (gamma j u v)) +
              Real.exp (2 * gamma j u v) *
                (1 + Real.log N - selectionSkewIntegral (gamma j u v)))) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [expectedPolymorphicSites_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set S : ℝ := ∑ u : V, ∑ v ∈ Finset.univ.erase u,
    eta j u * theta u v *
      ((1 + Real.log N + selectionSkewIntegral (gamma j u v)) +
        Real.exp (2 * gamma j u v) *
          (1 + Real.log N - selectionSkewIntegral (gamma j u v)))
  have hswap :
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        eta j v * theta v u * (1 + Real.log N + selectionSkewIntegral (gamma j v u))) =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        eta j u * theta u v * (1 + Real.log N + selectionSkewIntegral (gamma j u v)) := by
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_comm
  have hS_eq :
      2 * ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        eta j u * locusMutationRate theta L u v *
          (1 + Real.log N + selectionSkewIntegral (gamma j u v)) = S / (L : ℝ) := by
    have hdouble :
        2 * ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          eta j u * locusMutationRate theta L u v *
            (1 + Real.log N + selectionSkewIntegral (gamma j u v)) =
        ((∑ u : V, ∑ v ∈ Finset.univ.erase u,
            eta j u * theta u v * (1 + Real.log N + selectionSkewIntegral (gamma j u v))) +
          ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            eta j v * theta v u * (1 + Real.log N + selectionSkewIntegral (gamma j v u))) /
          (L : ℝ) := by
      rw [hswap, ← two_mul]
      simp_rw [Finset.mul_sum, Finset.sum_div, locusMutationRate_def]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hdouble, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    rw [reverse_theta_mul_eq hL hanti hdb j huv, hanti j v u, selectionSkewIntegral_neg]
    ring
  have hOmega_sub : siteApproxNorm theta gamma eta N j - 1 = S / (L : ℝ) := by
    rw [siteApproxNorm_def, approxNorm_def, add_sub_cancel_left]
    exact hS_eq
  have hOmega_eq : siteApproxNorm theta gamma eta N j = ((L : ℝ) + S) / (L : ℝ) := by
    calc siteApproxNorm theta gamma eta N j
        = 1 + (siteApproxNorm theta gamma eta N j - 1) := by ring
      _ = (L : ℝ) / (L : ℝ) + S / (L : ℝ) := by rw [div_self hLpos.ne', hOmega_sub]
      _ = ((L : ℝ) + S) / (L : ℝ) := (add_div _ _ _).symm
  rw [hOmega_sub, hOmega_eq]
  field_simp [hLpos.ne']

/-- Upper bound $\sum_{j=1}^L \frac{\Omega_N^j - 1}{\Omega_N^j} \le
2 \widehat{\theta}_{\mathrm{eff}} (1 + \ln N)$ on the expected number of segregating sites
under selection (`eq:upper_bound_nmb_segr_sites`). -/
theorem expectedPolymorphicSites_le {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {N : ℝ} (hOmega_pos : ∀ j, 0 < siteApproxNorm theta gamma eta N j) :
    expectedPolymorphicSites theta gamma eta N ≤
      2 * effectiveMutationRate theta gamma eta N * (1 + Real.log N) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [expectedPolymorphicSites_def]
  simp only [effectiveMutationRate_eq_avg, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hOmega_pos_j : 0 < siteApproxNorm theta gamma eta N j := hOmega_pos j
  have hOmega_le := siteApproxNorm_le hL htheta hanti hdb N j
  have hnum : siteApproxNorm theta gamma eta N j - 1 ≤
      2 * siteBoundaryMutationRate theta eta j * (1 + Real.log N) / (L : ℝ) := by linarith
  calc
    (siteApproxNorm theta gamma eta N j - 1) / siteApproxNorm theta gamma eta N j
        ≤ (2 * siteBoundaryMutationRate theta eta j * (1 + Real.log N) / (L : ℝ)) /
            siteApproxNorm theta gamma eta N j :=
          div_le_div_of_nonneg_right hnum hOmega_pos_j.le
    _ = 2 * ((1 / (L : ℝ)) *
          (siteBoundaryMutationRate theta eta j / siteApproxNorm theta gamma eta N j)) *
          (1 + Real.log N) := by
          field_simp [hLpos.ne', hOmega_pos_j.ne']

/-- Upper bound $S_{N, L}^m = \mathbb{E}_N \langle \mathcal{X}_\infty, g_m \rangle \le
2 \widehat{\theta}_{\mathrm{eff}} \sum_{k=1}^{m-1} \frac{1}{k}$ on the expected number of
segregating sites in a sample of size $m \ge 1$ (`eq:upper_bound_segr_sites_sample`). -/
theorem sampleSegregatingSites_le {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {N : ℝ} (hN : 1 < N)
    (hN_omega : ∀ j u v, u ≠ v → scaledFixationFactor (gamma j u v) ≤ N)
    {m : ℕ} (hm : 1 ≤ m) :
    multiLocusApproxMean theta gamma eta N
        (fun u v y ↦ if u = v then 0 else samplePolymorphicProb m y) ≤
      2 * effectiveMutationRate theta gamma eta N *
        ∑ k ∈ Finset.Ico 1 m, (1 : ℝ) / (k : ℝ) := by
  have hf_nn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ samplePolymorphicProb m y := by
    intro y hy
    rw [samplePolymorphicProb_eq_binomial_sum hm]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy.1 _))
      (pow_nonneg (sub_nonneg.mpr hy.2) _)
  have hf_cont : Continuous (samplePolymorphicProb m) :=
    (continuous_const.sub (continuous_pow m)).sub
      ((continuous_const.sub continuous_id).pow m)
  have hf_div_full : IntervalIntegrable
      (fun y : ℝ ↦ samplePolymorphicProb m y / y) volume 0 1 := by
    have hpoly : ∀ y ≠ (0 : ℝ), samplePolymorphicProb m y / y =
        ∑ k ∈ Finset.Ico 1 m,
          (Nat.choose m k : ℝ) * y ^ (k - 1) * (1 - y) ^ (m - k) := by
      intro y hy
      rw [samplePolymorphicProb_eq_binomial_sum hm, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
      rw [Nat.add_sub_cancel_left, add_comm 1 d, pow_succ y d]
      field_simp [hy]
    have hint_sum : IntervalIntegrable
        (fun y : ℝ ↦ ∑ k ∈ Finset.Ico 1 m,
          (Nat.choose m k : ℝ) * y ^ (k - 1) * (1 - y) ^ (m - k)) volume 0 1 := by
      refine Finset.induction_on (Finset.Ico 1 m) ?_ ?_
      · simp
      · intro k s hks ihs
        simp only [Finset.sum_insert hks]
        have hterm : IntervalIntegrable
            (fun y : ℝ ↦ (Nat.choose m k : ℝ) * y ^ (k - 1) * (1 - y) ^ (m - k))
            volume 0 1 :=
          ((continuous_const.mul (continuous_pow _)).mul
            ((continuous_const.sub continuous_id).pow _)).intervalIntegrable 0 1
        exact hterm.add ihs
    refine hint_sum.congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy0
    exact (hpoly y hy0).symm
  have hbound := theorem_two_part_two_integrable hL htheta hanti hdb hN hN_omega
    hf_nn (hf_cont.intervalIntegrable 0 (1 / N)) hf_div_full
  rw [integral_samplePolymorphicProb_div_id hm] at hbound
  exact hbound.2.1

/-- Expected pairwise nucleotide diversity $\pi = \mathbb{E}_N \langle \mathcal{X}_\infty, h_m
\rangle / L$ per site with $h_m(y) = 2 y (1 - y)$ (Section 4.2, line 1084). -/
@[expose] noncomputable def geneticDiversity {L : ℕ} (theta : V → V → ℝ)
    (gamma : Fin L → V → V → ℝ) (eta : Fin L → V → ℝ) (N : ℝ) : ℝ :=
  multiLocusApproxMean theta gamma eta N
    (fun u v y ↦ if u = v then 0 else pairwiseDiversityKernel y) / (L : ℝ)

/-- Upper bound $\pi \le 2 \widehat{\theta}_{\mathrm{eff}} / L$ on genetic diversity under
arbitrary directional selection (Section 4.2, line 1069). -/
theorem geneticDiversity_le {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {N : ℝ} (hN : 1 < N)
    (hN_omega : ∀ j u v, u ≠ v → scaledFixationFactor (gamma j u v) ≤ N) :
    geneticDiversity theta gamma eta N ≤
      2 * effectiveMutationRate theta gamma eta N / (L : ℝ) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hf_nn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ pairwiseDiversityKernel y := fun y hy ↦ by
    rw [pairwiseDiversityKernel_def]
    exact mul_nonneg (mul_nonneg zero_le_two hy.1) (sub_nonneg.mpr hy.2)
  have hf_cont : Continuous pairwiseDiversityKernel :=
    (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)
  have hf_div_full : IntervalIntegrable
      (fun y : ℝ ↦ pairwiseDiversityKernel y / y) volume 0 1 := by
    have hint : IntervalIntegrable (fun y : ℝ ↦ 2 - 2 * y) volume 0 1 :=
      (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    refine hint.congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy0
    have hy0' : y ≠ 0 := hy0
    rw [pairwiseDiversityKernel_def, mul_div_assoc, mul_assoc, mul_div_cancel₀ _ hy0']
    ring
  have hbound := theorem_two_part_two_integrable hL htheta hanti hdb hN hN_omega
    hf_nn (hf_cont.intervalIntegrable 0 (1 / N)) hf_div_full
  rw [integral_pairwiseDiversityKernel_div_id, mul_one] at hbound
  unfold geneticDiversity
  exact div_le_div_of_nonneg_right hbound.2.1 hLpos.le

/-- Asymptotic continuous-kernel expectation on $(0, 1)$ used for integrable polymorphic
functionals in Section 4.2 (line 1076):
$$\mathbb{E}_N^{\mathrm{asymp}} \langle \mathcal{X}_\infty, f \rangle =
\sum_{j=1}^L \sum_{u \ne v} \frac{2\eta_u^j \theta_{uv}}{L \Omega_N^j}
\int_0^1 \frac{f(y)}{y} \omega_{\gamma_{uv}^j} J_{uv}^j(y)\,dy.$$ -/
@[expose] noncomputable def asymptoticMultiLocusMean {L : ℕ} (theta : V → V → ℝ)
    (gamma : Fin L → V → V → ℝ) (eta : Fin L → V → ℝ) (N : ℝ)
    (f : ℝ → ℝ) : ℝ :=
  ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
    (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
      ∫ y in (0 : ℝ)..1,
        (f y / y) * (scaledFixationFactor (gamma j u v) *
          edgeSelectionKernel (gamma j u v) y)

/-- Pair-symmetrized representation of $\mathbb{E}_N^{\mathrm{asymp}} \langle \mathcal{X}_\infty,
f \rangle$ (Section 4.2, lines 1076–1079):
$$\mathbb{E}_N^{\mathrm{asymp}} \langle \mathcal{X}_\infty, f \rangle =
\sum_{j=1}^L \sum_{u \ne v} \frac{\eta_u^j \theta_{uv} \omega_{\gamma_{uv}^j}}{L \Omega_N^j}
\int_0^1 \frac{f(y)}{y(1 - y)}
\frac{e^{2\gamma_{uv}^j(1 - y)} - e^{-2\gamma_{uv}^j(1 - y)}}{2\gamma_{uv}^j}\,dy.$$ -/
theorem asymptoticMultiLocusMean_eq_pair_sum {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    (N : ℝ) {f : ℝ → ℝ}
    (hf_div_full : IntervalIntegrable (fun y : ℝ ↦ f y / y) volume 0 1) :
    asymptoticMultiLocusMean theta gamma eta N f =
      ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (eta j u * theta u v * scaledFixationFactor (gamma j u v) /
          ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          ∫ y in (0 : ℝ)..1,
            (f y / (y * (1 - y))) *
              (if gamma j u v = 0 then 2 * (1 - y)
               else (Real.exp (2 * gamma j u v * (1 - y)) -
                 Real.exp (-2 * gamma j u v * (1 - y))) / (2 * gamma j u v)) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  unfold asymptoticMultiLocusMean
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hswap :
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          ∫ y in (0 : ℝ)..1,
            (f y / y) * (scaledFixationFactor (gamma j v u) *
              edgeSelectionKernel (gamma j v u) y)) =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          ∫ y in (0 : ℝ)..1,
            (f y / y) * (scaledFixationFactor (gamma j u v) *
              edgeSelectionKernel (gamma j u v) y) := by
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_comm
  have hdouble :
      2 * (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          ∫ y in (0 : ℝ)..1,
            (f y / y) * (scaledFixationFactor (gamma j u v) *
              edgeSelectionKernel (gamma j u v) y)) =
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          ∫ y in (0 : ℝ)..1,
            (f y / y) * (scaledFixationFactor (gamma j u v) *
              edgeSelectionKernel (gamma j u v) y)) +
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          ∫ y in (0 : ℝ)..1,
            (f y / y) * (scaledFixationFactor (gamma j v u) *
              edgeSelectionKernel (gamma j v u) y)) := by
    rw [two_mul, hswap]
  suffices hpair :
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          ∫ y in (0 : ℝ)..1,
            (f y / y) * (scaledFixationFactor (gamma j u v) *
              edgeSelectionKernel (gamma j u v) y)) +
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          ∫ y in (0 : ℝ)..1,
            (f y / y) * (scaledFixationFactor (gamma j v u) *
              edgeSelectionKernel (gamma j v u) y)) =
      2 * (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (eta j u * theta u v * scaledFixationFactor (gamma j u v) /
          ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          ∫ y in (0 : ℝ)..1,
            (f y / (y * (1 - y))) *
              (if gamma j u v = 0 then 2 * (1 - y)
               else (Real.exp (2 * gamma j u v * (1 - y)) -
                 Real.exp (-2 * gamma j u v * (1 - y))) / (2 * gamma j u v))) by
    linarith [hdouble, hpair]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
  have hbal := (hdb j).2.2 u v huv
  have hγ : gamma j v u = -gamma j u v := hanti j v u
  have hηv : eta j v * theta v u * scaledFixationFactor (gamma j v u) =
      eta j u * theta u v * scaledFixationFactor (gamma j u v) := by
    rw [locusMutationRate_def, locusMutationRate_def] at hbal
    have h4 : (eta j v * theta v u * scaledFixationFactor (gamma j v u)) / (L : ℝ) =
        (eta j u * theta u v * scaledFixationFactor (gamma j u v)) / (L : ℝ) := by
      convert hbal using 1 <;> ring
    exact (div_left_inj₀ hLpos.ne').mp h4
  have hcoeff_eq :
      (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
        scaledFixationFactor (gamma j v u) =
      2 * (eta j u * theta u v * scaledFixationFactor (gamma j u v) /
        ((L : ℝ) * siteApproxNorm theta gamma eta N j)) := by
    calc
      (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          scaledFixationFactor (gamma j v u)
          = 2 * (eta j v * theta v u * scaledFixationFactor (gamma j v u)) /
              ((L : ℝ) * siteApproxNorm theta gamma eta N j) := by ring
      _ = 2 * (eta j u * theta u v * scaledFixationFactor (gamma j u v)) /
              ((L : ℝ) * siteApproxNorm theta gamma eta N j) := by rw [hηv]
      _ = 2 * (eta j u * theta u v * scaledFixationFactor (gamma j u v) /
              ((L : ℝ) * siteApproxNorm theta gamma eta N j)) := by ring
  have hi1_full : IntervalIntegrable
      (fun y : ℝ ↦ (f y / y) * (scaledFixationFactor (gamma j u v) *
        edgeSelectionKernel (gamma j u v) y)) volume 0 1 := by
    refine (hf_div_full.mul_continuousOn
      ((continuous_const (y := scaledFixationFactor (gamma j u v))).mul
        (continuous_edgeSelectionKernelExt (gamma j u v))).continuousOn).congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy1
    exact congr_arg _ (congr_arg _ (edgeSelectionKernelExt_eq_of_ne_one hy1))
  have hi2_full : IntervalIntegrable
      (fun y : ℝ ↦ (f y / y) * (scaledFixationFactor (gamma j v u) *
        edgeSelectionKernel (gamma j v u) y)) volume 0 1 := by
    refine (hf_div_full.mul_continuousOn
      ((continuous_const (y := scaledFixationFactor (gamma j v u))).mul
        (continuous_edgeSelectionKernelExt (gamma j v u))).continuousOn).congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy1
    exact congr_arg _ (congr_arg _ (edgeSelectionKernelExt_eq_of_ne_one hy1))
  have hrhs_assoc :
      2 * ((eta j u * theta u v * scaledFixationFactor (gamma j u v) /
        ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
        ∫ y in (0 : ℝ)..1,
          (f y / (y * (1 - y))) *
            (if gamma j u v = 0 then 2 * (1 - y)
             else (Real.exp (2 * gamma j u v * (1 - y)) -
               Real.exp (-2 * gamma j u v * (1 - y))) / (2 * gamma j u v))) =
      (2 * (eta j u * theta u v * scaledFixationFactor (gamma j u v) /
        ((L : ℝ) * siteApproxNorm theta gamma eta N j))) *
        ∫ y in (0 : ℝ)..1,
          (f y / (y * (1 - y))) *
            (if gamma j u v = 0 then 2 * (1 - y)
             else (Real.exp (2 * gamma j u v * (1 - y)) -
               Real.exp (-2 * gamma j u v * (1 - y))) / (2 * gamma j u v)) := by ring
  rw [hrhs_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi1_full.const_mul _) (hi2_full.const_mul _)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
    compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy0 hy1 _
  have hy0' : y ≠ 0 := hy0
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have hterm1 :
      (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
        ((f y / y) * (scaledFixationFactor (gamma j u v) *
          edgeSelectionKernel (gamma j u v) y)) =
      (2 * (eta j u * theta u v * scaledFixationFactor (gamma j u v) /
        ((L : ℝ) * siteApproxNorm theta gamma eta N j))) *
        ((f y / y) * edgeSelectionKernel (gamma j u v) y) := by ring
  have hterm2 :
      (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
        ((f y / y) * (scaledFixationFactor (gamma j v u) *
          edgeSelectionKernel (gamma j v u) y)) =
      (2 * (eta j u * theta u v * scaledFixationFactor (gamma j u v) /
        ((L : ℝ) * siteApproxNorm theta gamma eta N j))) *
        ((f y / y) * edgeSelectionKernel (gamma j v u) y) := by
    calc
      (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          ((f y / y) * (scaledFixationFactor (gamma j v u) *
            edgeSelectionKernel (gamma j v u) y))
          = ((2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
              scaledFixationFactor (gamma j v u)) *
              ((f y / y) * edgeSelectionKernel (gamma j v u) y) := by ring
      _ = (2 * (eta j u * theta u v * scaledFixationFactor (gamma j u v) /
            ((L : ℝ) * siteApproxNorm theta gamma eta N j))) *
            ((f y / y) * edgeSelectionKernel (gamma j v u) y) := by rw [hcoeff_eq]
  rw [hterm1, hterm2, ← mul_add]
  congr 1
  rw [hγ]
  by_cases hg : gamma j u v = 0
  · simp only [hg, neg_zero, edgeSelectionKernel_def, ↓reduceIte]
    field_simp [hy0', h1y]; ring
  · have hng : -gamma j u v ≠ 0 := neg_ne_zero.mpr hg
    have h2g : 2 * gamma j u v ≠ 0 := mul_ne_zero two_ne_zero hg
    have h2ng : 2 * -gamma j u v ≠ 0 := mul_ne_zero two_ne_zero hng
    simp only [edgeSelectionKernel_def, hg, hng, ↓reduceIte]
    field_simp [hy0', h1y, h2g, h2ng]; ring

/-- Asymptotic genetic diversity $\pi^{\mathrm{asymp}} = \mathbb{E}_N^{\mathrm{asymp}}
\langle \mathcal{X}_\infty, h_m \rangle / L$ per site (Section 4.2, line 1084). -/
@[expose] noncomputable def asymptoticGeneticDiversity {L : ℕ} (theta : V → V → ℝ)
    (gamma : Fin L → V → V → ℝ) (eta : Fin L → V → ℝ) (N : ℝ) : ℝ :=
  asymptoticMultiLocusMean theta gamma eta N pairwiseDiversityKernel / (L : ℝ)

/-- Closed-form pair-sum formula for asymptotic genetic diversity (Section 4.2, lines 1085–1086):
$$\pi^{\mathrm{asymp}} = \sum_{u \ne v} \frac{\theta_{uv}}{L} \frac{1}{L} \sum_{j=1}^L
\frac{2}{\Omega_N^j} \frac{\eta_u^j}{\omega_{\gamma_{vu}^j}}.$$ -/
theorem asymptoticGeneticDiversity_eq_sum {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    (N : ℝ) :
    asymptoticGeneticDiversity theta gamma eta N =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (theta u v / (L : ℝ)) *
          ((1 / (L : ℝ)) * ∑ j : Fin L,
            (2 / siteApproxNorm theta gamma eta N j) *
              (eta j u / scaledFixationFactor (gamma j v u))) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hf_div_full : IntervalIntegrable
      (fun y : ℝ ↦ pairwiseDiversityKernel y / y) volume 0 1 := by
    have hint : IntervalIntegrable (fun y : ℝ ↦ 2 - 2 * y) volume 0 1 :=
      (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    refine hint.congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy0
    have hy0' : y ≠ 0 := hy0
    rw [pairwiseDiversityKernel_def]; field_simp [hy0']
  unfold asymptoticGeneticDiversity
  rw [asymptoticMultiLocusMean_eq_pair_sum hL hanti hdb N hf_div_full]
  have hint_eval : ∀ (g : ℝ),
      (∫ y in (0 : ℝ)..1,
        (pairwiseDiversityKernel y / (y * (1 - y))) *
          (if g = 0 then 2 * (1 - y)
           else (Real.exp (2 * g * (1 - y)) - Real.exp (-2 * g * (1 - y))) / (2 * g))) =
      2 / (scaledFixationFactor g * scaledFixationFactor (-g)) := by
    intro g
    by_cases hg : g = 0
    · subst hg
      simp only [↓reduceIte, scaledFixationFactor_zero, neg_zero, mul_one, div_one]
      have hae : ∀ᵐ (y : ℝ) ∂volume, y ∈ uIoc 0 1 →
          (pairwiseDiversityKernel y / (y * (1 - y))) * (2 * (1 - y)) = 4 * (1 - y) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
          compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy0 hy1 _
        have hy0' : y ≠ 0 := hy0
        have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
        rw [pairwiseDiversityKernel_def]; field_simp [hy0', h1y]; ring
      rw [intervalIntegral.integral_congr_ae hae]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ -2 * (1 - s) ^ 2)
        (fun t _ ↦ by
          have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
            simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
          have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) ^ 1 * (-1)) t :=
            h1.fun_pow 2
          have h3 : HasDerivAt (fun s : ℝ ↦ (-2) * (1 - s) ^ 2)
              ((-2) * (2 * (1 - t) ^ 1 * (-1))) t :=
            h2.const_mul (-2)
          have hval : (-2) * (2 * (1 - t) ^ 1 * (-1)) = 4 * (1 - t) := by ring
          rwa [hval] at h3)
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1)
      calc
        (∫ y in (0 : ℝ)..1, 4 * (1 - y))
            = -2 * (1 - 1) ^ 2 - -2 * (1 - 0) ^ 2 := hftc
        _ = 2 := by norm_num
    · have hng : -g ≠ 0 := neg_ne_zero.mpr hg
      have h2g : 2 * g ≠ 0 := mul_ne_zero two_ne_zero hg
      have h2ng : 2 * -g ≠ 0 := mul_ne_zero two_ne_zero hng
      simp only [hg, ↓reduceIte]
      have hae : ∀ᵐ (y : ℝ) ∂volume, y ∈ uIoc 0 1 →
          (pairwiseDiversityKernel y / (y * (1 - y))) *
            ((Real.exp (2 * g * (1 - y)) - Real.exp (-2 * g * (1 - y))) / (2 * g)) =
          (Real.exp (2 * g * (1 - y)) - Real.exp (-2 * g * (1 - y))) / g := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
          compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy0 hy1 _
        have hy0' : y ≠ 0 := hy0
        have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
        rw [pairwiseDiversityKernel_def]; field_simp [hy0', h1y, h2g]
      rw [intervalIntegral.integral_congr_ae hae]
      have hcont : Continuous
          (fun y : ℝ ↦ (Real.exp (2 * g * (1 - y)) - Real.exp (-2 * g * (1 - y))) / g) :=
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).sub
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).div_const g
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦
          -(Real.exp (2 * g * (1 - s)) + Real.exp (-2 * g * (1 - s))) / (2 * g ^ 2))
        (fun t _ ↦ by
          have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
            simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
          have h1 : HasDerivAt (fun s : ℝ ↦ 2 * g * (1 - s)) (-2 * g) t := by
            convert hsub.const_mul (2 * g) using 1; ring
          have h2 : HasDerivAt (fun s : ℝ ↦ -2 * g * (1 - s)) (2 * g) t := by
            convert hsub.const_mul (-2 * g) using 1; ring
          have h3 := (h1.exp.fun_add h2.exp).neg.div_const (2 * g ^ 2)
          convert h3 using 1; field_simp [h2g, hg]; ring)
        (hcont.intervalIntegrable 0 1)
      rw [hftc]
      simp only [sub_self, sub_zero, mul_one, mul_zero, Real.exp_zero,
        scaledFixationFactor_of_ne_zero hg, scaledFixationFactor_of_ne_zero hng]
      have hden1 : 1 - Real.exp (-2 * g) ≠ 0 := by
        intro heq
        have hexp : Real.exp (-2 * g) = Real.exp 0 := by linarith [Real.exp_zero]
        exact hg (by linarith [Real.exp_injective hexp])
      have hden2 : 1 - Real.exp (-2 * -g) ≠ 0 := by
        intro heq
        have hexp : Real.exp (-2 * -g) = Real.exp 0 := by linarith [Real.exp_zero]
        exact hng (by linarith [Real.exp_injective hexp])
      have hexp_inv' : Real.exp (2 * g) * Real.exp (-(2 * g)) = 1 := by
        rw [← Real.exp_add]; simp
      have hneg_exp : -2 * -g = 2 * g := by ring
      rw [hneg_exp]
      field_simp [hden1, hden2, h2g, hg]
      linear_combination hexp_inv'
  simp_rw [hint_eval, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hanti j v u]
  have hw_ne : scaledFixationFactor (gamma j u v) ≠ 0 :=
    scaledFixationFactor_ne_zero (gamma j u v)
  have hnw_ne : scaledFixationFactor (-gamma j u v) ≠ 0 :=
    scaledFixationFactor_ne_zero (-gamma j u v)
  field_simp [hLpos.ne', hw_ne, hnw_ne]

/-- Concrete finite-$N$ counterexample to the literal asymptotic bound (`eq:frequency_only`,
line 874) when $f(0+) = 0$ and $f > 0$ on $(0, 1/N)$, for every $N > 1$: on a neutral two-type
graph (`Bool`, $L = 1$, $\theta_{uv} = 1$, $\gamma = 0$, $\eta = (1/2, 1/2)$) with
$f(y) = 2y(1 - y)$ (so $f(0) = f(0+) = 0$), the exact expectation
$\mathbb{E}_N \langle \mathcal{X}_\infty, f \rangle$ strictly exceeds
$2 \widehat{\theta}_{\mathrm{eff}} (f(0+) + \int_{1/N}^1 y^{-1} f(y)\,dy)$. -/
theorem theorem_two_part_two_finite_N_counterexample_all {N : ℝ} (hN : 1 < N) :
    let theta : Bool → Bool → ℝ := fun a b ↦ if a = b then 0 else 1
    let gamma : Fin 1 → Bool → Bool → ℝ := fun _ _ _ ↦ 0
    let eta : Fin 1 → Bool → ℝ := fun _ _ ↦ 1 / 2
    let F_edge : Bool → Bool → ℝ → ℝ := fun a b y ↦ if a = b then 0 else pairwiseDiversityKernel y
    IsIrreducibleReversibleMutation theta ∧
      IsScaledBoundaryDetailedBalance (locusMutationRate theta 1) (gamma 0) (eta 0) ∧
      pairwiseDiversityKernel 0 = 0 ∧
      2 * effectiveMutationRate theta gamma eta N *
          (0 + ∫ y in (1 / N)..1, pairwiseDiversityKernel y / y) <
        multiLocusApproxMean theta gamma eta N F_edge := by
  intro theta gamma eta F_edge
  have hNpos : 0 < N := by linarith
  have hirr : IsIrreducibleReversibleMutation theta := by
    refine ⟨fun a ↦ by simp [theta],
      fun a b ↦ by by_cases h : a = b <;> simp [theta, h],
      fun a ↦ by cases a <;> simp [totalMutationRate_def, theta],
      fun a b hab ↦ by simp [theta, hab, hab.symm],
      fun a b ↦ ?_⟩
    cases a <;> cases b
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨by decide, by simp [theta]⟩
    · exact Relation.ReflTransGen.single ⟨by decide, by simp [theta]⟩
    · exact Relation.ReflTransGen.refl
  have hdb : IsScaledBoundaryDetailedBalance (locusMutationRate theta 1) (gamma 0) (eta 0) := by
    refine ⟨fun _ ↦ by norm_num, by simp [eta], fun a b hab ↦ ?_⟩
    cases a <;> cases b <;> simp [locusMutationRate_def, theta, gamma, eta] at hab ⊢
  have hneut : ∀ j u v, u ≠ v → gamma j u v = 0 := fun _ _ _ _ ↦ rfl
  have hsite : ∀ j : Fin 1, siteBoundaryMutationRate theta eta j = 1 := fun _ ↦ by
    simp [siteBoundaryMutationRate_def, totalLocusMutationRate_def, eta, theta]
    norm_num
  have heff : effectiveMutationRate theta gamma eta N = neutralAvgEffectiveMutationRate 1 N 1 :=
    effectiveMutationRate_neutral_eq Nat.zero_lt_one theta eta hneut hsite N
  have heff_pos : 0 < effectiveMutationRate theta gamma eta N := by
    rw [heff, neutralAvgEffectiveMutationRate_eq]
    have hlog : 0 < Real.log N := Real.log_pos hN
    positivity
  have hmean : multiLocusApproxMean theta gamma eta N F_edge =
      2 * (1 - 1 / N - 2 / (3 * N ^ 2) + 2 / (3 * N ^ 3)) *
        effectiveMutationRate theta gamma eta N := by
    have hdiv := neutral_geneticDiversity_eq Nat.zero_lt_one hneut hsite hN
    rw [← heff] at hdiv
    simpa only [F_edge, Nat.cast_one, div_one] using hdiv
  have hint_half_1 : (∫ y in (1 / N)..1, pairwiseDiversityKernel y / y) =
      1 - 2 / N + 1 / N ^ 2 := by
    have hae : (fun y : ℝ ↦ pairwiseDiversityKernel y / y) =ᵐ[volume] (fun y : ℝ ↦ 2 - 2 * y) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy0
      have hy0' : y ≠ 0 := hy0
      rw [pairwiseDiversityKernel_def]; field_simp [hy0']
    rw [intervalIntegral.integral_congr_ae (hae.mono fun _ h _ ↦ h)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ 2 * s - s ^ 2)
      (fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
          simpa using (hasDerivAt_id t).const_mul 2
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t)
        simpa using h1.fun_sub h2)
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable (1 / N) 1)
    calc
      (∫ y in (1 / N)..1, (2 - 2 * y))
          = (2 * 1 - 1 ^ 2) - (2 * (1 / N) - (1 / N) ^ 2) := hftc
      _ = 1 - 2 / N + 1 / N ^ 2 := by field_simp [hNpos.ne']; ring
  refine ⟨hirr, hdb, by simp [pairwiseDiversityKernel_def], ?_⟩
  rw [hmean, hint_half_1]
  have hdiff :
      2 * (1 - 1 / N - 2 / (3 * N ^ 2) + 2 / (3 * N ^ 3)) *
          effectiveMutationRate theta gamma eta N -
        2 * effectiveMutationRate theta gamma eta N * (0 + (1 - 2 / N + 1 / N ^ 2)) =
      2 * effectiveMutationRate theta gamma eta N * ((N - 1) * (3 * N - 2) / (3 * N ^ 3)) := by
    field_simp [hNpos.ne']
    ring
  have hN_sub : 0 < N - 1 := by linarith
  have h3N_sub : 0 < 3 * N - 2 := by linarith
  have hdiff_pos :
      0 < 2 * effectiveMutationRate theta gamma eta N *
        ((N - 1) * (3 * N - 2) / (3 * N ^ 3)) := by
    positivity
  linarith

/-- Concrete finite-$N$ counterexample at $N = 2$ to the literal asymptotic bound
(`eq:frequency_only`, line 874) when $f(0+) = 0$ and $f > 0$ on $(0, 1/N)$. -/
theorem theorem_two_part_two_finite_N_counterexample :
    let theta : Bool → Bool → ℝ := fun a b ↦ if a = b then 0 else 1
    let gamma : Fin 1 → Bool → Bool → ℝ := fun _ _ _ ↦ 0
    let eta : Fin 1 → Bool → ℝ := fun _ _ ↦ 1 / 2
    let F_edge : Bool → Bool → ℝ → ℝ := fun a b y ↦ if a = b then 0 else pairwiseDiversityKernel y
    IsIrreducibleReversibleMutation theta ∧
      IsScaledBoundaryDetailedBalance (locusMutationRate theta 1) (gamma 0) (eta 0) ∧
      pairwiseDiversityKernel 0 = 0 ∧
      2 * effectiveMutationRate theta gamma eta 2 *
          (0 + ∫ y in ((1 : ℝ) / 2)..1, pairwiseDiversityKernel y / y) <
        multiLocusApproxMean theta gamma eta 2 F_edge :=
  theorem_two_part_two_finite_N_counterexample_all one_lt_two

end ConcreteVariationMeasures

end Papers.arxiv_2302_07542
