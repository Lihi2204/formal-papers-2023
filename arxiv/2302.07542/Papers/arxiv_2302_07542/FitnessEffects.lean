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

public import Papers.arxiv_2302_07542.MutationSelectionBias
import Mathlib.Analysis.Convex.Deriv

/-!
# Distribution of Fitness Effects and Joint Multi-Locus Witness

This module formalizes Section 5.2 (`sec:DFE`, Proposition 2 `prop:DFE`) of Kaj, Mugal, and
Müller (`arXiv:2302.07542`) together with a concrete four-nucleotide, two-locus intended-domain
consistency witness:

1. **Novel-mutation DFE $H_{\mathrm{dfe}}$ (`prop:DFE`, parts (i)–(iii))**: point-mass exponential
   skew $H_{\mathrm{dfe}}(-\gamma_0) - H_{\mathrm{dfe}}(-\gamma_0-) = e^{2\gamma_0}
   (H_{\mathrm{dfe}}(\gamma_0) - H_{\mathrm{dfe}}(\gamma_0-))$ for $\gamma_0 < 0$, nonpositive
   mean load $\widehat{\gamma} \le 0$, and beneficial mutation mass $1 - H_{\mathrm{dfe}}(0) < 1/2$.
2. **Polymorphic DFE $H_{\mathrm{pdfe}}$ (`eq:Kg_inequality_plus` and `prop:DFE`,
   parts (i)–(iii))**: upper bound
   $K_\gamma \le \frac{1 - e^{-2\gamma}}{1 + e^{-2\gamma}}(1 + \ln N)$ for
   $N \ge \max(2, 4C^2)$ (strict when $\gamma > 0$), point-mass skew, nonpositive
   polymorphic selection load $\widehat{\gamma}_{\mathrm{pdfe}} \le 0$, and beneficial polymorphic
   mass $1 - H_{\mathrm{pdfe}}(0) < 1/2$.
3. **Concrete four-nucleotide witness (`fourNucleotide_joint_witness`)**: joint verification of
   irreducibility, reversibility, anti-symmetric fitness-landscape selection, finite-$x$ and
   scaled boundary detailed balance, stationary normalization, large-$N$ bounds ($C = 1$,
   $N = 100$), positive effective mutation rate, and positive polymorphic mass on a
   non-degenerate four-allele (`Fin 4`), two-locus (`L = 2`) graph.

## Main declarations

* `Papers.arxiv_2302_07542.dfeCdf`, `Papers.arxiv_2302_07542.dfePointMass`,
  `Papers.arxiv_2302_07542.dfeMeanLoad`, `Papers.arxiv_2302_07542.prop_two_dfe_part_one`,
  `Papers.arxiv_2302_07542.prop_two_dfe_part_two`,
  `Papers.arxiv_2302_07542.prop_two_dfe_part_three`: Proposition 2 (`prop:DFE`) for novel
  mutations $H_{\mathrm{dfe}}$.
* `Papers.arxiv_2302_07542.pdfeCdf`, `Papers.arxiv_2302_07542.pdfePointMass`,
  `Papers.arxiv_2302_07542.pdfeMeanLoad`,
  `Papers.arxiv_2302_07542.selectionSkewIntegral_le_tanh_mul_one_add_log`,
  `Papers.arxiv_2302_07542.one_add_log_add_selectionSkewIntegral_pos_of_abs_le`,
  `Papers.arxiv_2302_07542.one_le_siteApproxNorm_of_abs_le_and_four_sq_le`,
  `Papers.arxiv_2302_07542.prop_two_pdfe_part_one`,
  `Papers.arxiv_2302_07542.prop_two_pdfe_part_two`,
  `Papers.arxiv_2302_07542.prop_two_pdfe_part_three`: Proposition 2 (`prop:DFE`) for
  segregating polymorphisms $H_{\mathrm{pdfe}}$.
* `Papers.arxiv_2302_07542.fourNucleotide_joint_witness`: joint intended-domain consistency
  theorem on a four-nucleotide, two-locus Wright-Fisher graph.
-/

@[expose] public section

namespace Papers.arxiv_2302_07542

open MeasureTheory Set Finset

section DistributionOfFitnessEffects

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma edge_reverse_data {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {N : ℝ} (hOmega_pos : ∀ j, 0 < siteApproxNorm theta gamma eta N j)
    (j : Fin L) {u v : V} (hv : v ∈ Finset.univ.erase u) :
    u ≠ v ∧ gamma j v u = -gamma j u v ∧
      eta j v * theta v u = eta j u * theta u v * Real.exp (2 * gamma j u v) ∧
      0 < siteApproxNorm theta gamma eta N j := by
  have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
  exact ⟨huv, hanti j v u, reverse_theta_mul_eq hL hanti hdb j huv, hOmega_pos j⟩

/-- Cumulative distribution function $H_{\mathrm{dfe}}(\gamma)$ of fitness effects of novel
mutations (`sec:DFE`, line 1236). -/
noncomputable def dfeCdf {L : ℕ} (theta : V → V → ℝ) (gamma : Fin L → V → V → ℝ)
    (eta : Fin L → V → ℝ) (N g : ℝ) : ℝ :=
  (effectiveMutationRate theta gamma eta N)⁻¹ * (1 / (L : ℝ)) *
    ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      (eta j u / siteApproxNorm theta gamma eta N j) * theta u v *
        (if gamma j u v ≤ g then 1 else 0)

/-- Point mass $H_{\mathrm{dfe}}(\gamma_0) - H_{\mathrm{dfe}}(\gamma_0-)$ at selection
coefficient $\gamma_0 \in \mathbb{R}$ (`prop:DFE` i)). -/
noncomputable def dfePointMass {L : ℕ} (theta : V → V → ℝ) (gamma : Fin L → V → V → ℝ)
    (eta : Fin L → V → ℝ) (N g0 : ℝ) : ℝ :=
  (effectiveMutationRate theta gamma eta N)⁻¹ * (1 / (L : ℝ)) *
    ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      (eta j u / siteApproxNorm theta gamma eta N j) * theta u v *
        (if gamma j u v = g0 then 1 else 0)

/-- Mean selection load $\widehat{\gamma} = \widehat{\theta}_{\mathrm{eff}}^{-1} \frac{1}{L}
\sum_{j=1}^L \sum_{u \ne v} \frac{\eta_u^j}{\Omega_N^j} \theta_{uv} \gamma_{uv}^j$ of novel
mutations (`prop:DFE` ii), line 1252). -/
noncomputable def dfeMeanLoad {L : ℕ} (theta : V → V → ℝ) (gamma : Fin L → V → V → ℝ)
    (eta : Fin L → V → ℝ) (N : ℝ) : ℝ :=
  (effectiveMutationRate theta gamma eta N)⁻¹ * (1 / (L : ℝ)) *
    ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      (eta j u / siteApproxNorm theta gamma eta N j) * theta u v * gamma j u v

/-- **Proposition 2 (`prop:DFE`), part (i) for $H_{\mathrm{dfe}}$**: for every negative
selection coefficient $\gamma_0 < 0$, the point mass at $-\gamma_0 > 0$ equals
$e^{2\gamma_0}$ times the point mass at $\gamma_0$, and hence is at most the point mass at
$\gamma_0$. -/
theorem prop_two_dfe_part_one {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {N : ℝ} (hOmega_pos : ∀ j, 0 < siteApproxNorm theta gamma eta N j)
    {g0 : ℝ} (hg0 : g0 < 0) :
    dfePointMass theta gamma eta N (-g0) =
      Real.exp (2 * g0) * dfePointMass theta gamma eta N g0 ∧
    dfePointMass theta gamma eta N (-g0) ≤ dfePointMass theta gamma eta N g0 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hpos_eq :
      dfePointMass theta gamma eta N (-g0) =
        Real.exp (2 * g0) * dfePointMass theta gamma eta N g0 := by
    unfold dfePointMass
    have hswap :
        (∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (eta j u / siteApproxNorm theta gamma eta N j) * theta u v *
            (if gamma j u v = -g0 then (1 : ℝ) else 0)) =
        ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (eta j v / siteApproxNorm theta gamma eta N j) * theta v u *
            (if gamma j v u = -g0 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_comm
    rw [hswap, mul_left_comm (Real.exp (2 * g0))]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    have hγ : gamma j v u = -gamma j u v := hanti j v u
    have hηv := reverse_theta_mul_eq hL hanti hdb j huv
    rw [hγ]
    by_cases hmatch : gamma j u v = g0
    · simp only [hmatch, ↓reduceIte, mul_one]
      have hrewrite :
          (eta j v / siteApproxNorm theta gamma eta N j) * theta v u =
          (eta j v * theta v u) / siteApproxNorm theta gamma eta N j := by ring
      rw [hrewrite, hηv, hmatch]; ring
    · have hmatch' : ¬(-gamma j u v = -g0) := fun h ↦ hmatch (by linarith)
      simp [hmatch, hmatch']
  refine ⟨hpos_eq, ?_⟩
  rw [hpos_eq]
  have hmass_nn : 0 ≤ dfePointMass theta gamma eta N g0 := by
    unfold dfePointMass
    have heff_nn : 0 ≤ effectiveMutationRate theta gamma eta N := by
      rw [effectiveMutationRate_eq_avg]
      refine mul_nonneg (one_div_nonneg.mpr hLpos.le) (Finset.sum_nonneg fun j _ ↦ ?_)
      exact div_nonneg (Finset.sum_nonneg fun u _ ↦
        mul_nonneg ((hdb j).1 u) (Finset.sum_nonneg fun v _ ↦ htheta u v)) (hOmega_pos j).le
    refine mul_nonneg (mul_nonneg (inv_nonneg.mpr heff_nn) (one_div_nonneg.mpr hLpos.le)) ?_
    refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
    refine mul_nonneg (mul_nonneg (div_nonneg ((hdb j).1 u) (hOmega_pos j).le) (htheta u v)) ?_
    split_ifs <;> norm_num
  have hexp_le : Real.exp (2 * g0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith

/-- **Proposition 2 (`prop:DFE`), part (ii) for $H_{\mathrm{dfe}}$**: the equilibrium mean
selection load $\widehat{\gamma} \le 0$ is deleterious (nonpositive). -/
theorem prop_two_dfe_part_two {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {N : ℝ} (hOmega_pos : ∀ j, 0 < siteApproxNorm theta gamma eta N j) :
    dfeMeanLoad theta gamma eta N ≤ 0 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  unfold dfeMeanLoad
  have heff_nn : 0 ≤ effectiveMutationRate theta gamma eta N := by
    rw [effectiveMutationRate_eq_avg]
    refine mul_nonneg (one_div_nonneg.mpr hLpos.le) (Finset.sum_nonneg fun j _ ↦ ?_)
    exact div_nonneg (Finset.sum_nonneg fun u _ ↦
      mul_nonneg ((hdb j).1 u) (Finset.sum_nonneg fun v _ ↦ htheta u v)) (hOmega_pos j).le
  refine mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (inv_nonneg.mpr heff_nn) (one_div_nonneg.mpr hLpos.le)) ?_
  refine Finset.sum_nonpos fun j _ ↦ ?_
  have hswap :
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (eta j v / siteApproxNorm theta gamma eta N j) * theta v u * gamma j v u) =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (eta j u / siteApproxNorm theta gamma eta N j) * theta u v * gamma j u v := by
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_comm
  suffices h2 :
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        ((eta j u / siteApproxNorm theta gamma eta N j) * theta u v * gamma j u v +
          (eta j v / siteApproxNorm theta gamma eta N j) * theta v u * gamma j v u)) ≤ 0 by
    have hdouble :
        2 * (∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (eta j u / siteApproxNorm theta gamma eta N j) * theta u v * gamma j u v) =
        ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          ((eta j u / siteApproxNorm theta gamma eta N j) * theta u v * gamma j u v +
            (eta j v / siteApproxNorm theta gamma eta N j) * theta v u * gamma j v u) := by
      conv_lhs => rw [two_mul]; arg 2; rw [← hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
    linarith
  refine Finset.sum_nonpos fun u _ ↦ Finset.sum_nonpos fun v hv ↦ ?_
  obtain ⟨_, hγ, hηv, hOmega_pos_j⟩ := edge_reverse_data hL hanti hdb hOmega_pos j hv
  have hrewrite :
      (eta j u / siteApproxNorm theta gamma eta N j) * theta u v * gamma j u v +
        (eta j v / siteApproxNorm theta gamma eta N j) * theta v u * gamma j v u =
      ((eta j u * theta u v) / siteApproxNorm theta gamma eta N j) *
        (gamma j u v * (1 - Real.exp (2 * gamma j u v))) := by
    rw [hγ]
    have h1 : (eta j v / siteApproxNorm theta gamma eta N j) * theta v u =
        (eta j v * theta v u) / siteApproxNorm theta gamma eta N j := by ring
    rw [h1, hηv]; ring
  rw [hrewrite]
  refine mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (mul_nonneg ((hdb j).1 u) (htheta u v)) hOmega_pos_j.le) ?_
  rcases le_total 0 (gamma j u v) with hg | hg
  · exact mul_nonpos_of_nonneg_of_nonpos hg (sub_nonpos.mpr (Real.one_le_exp (by linarith)))
  · exact mul_nonpos_of_nonpos_of_nonneg hg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))

/-- **Proposition 2 (`prop:DFE`), part (iii) for $H_{\mathrm{dfe}}$**: the total equilibrium
probability weight on beneficial mutations ($1 - H_{\mathrm{dfe}}(0)$) is strictly less than
$1/2$ whenever $\widehat{\theta}_{\mathrm{eff}} > 0$. -/
theorem prop_two_dfe_part_three {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {N : ℝ} (hOmega_pos : ∀ j, 0 < siteApproxNorm theta gamma eta N j)
    (heff_pos : 0 < effectiveMutationRate theta gamma eta N) :
    1 - dfeCdf theta gamma eta N 0 < 1 / 2 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have htot :
      (effectiveMutationRate theta gamma eta N)⁻¹ * (1 / (L : ℝ)) *
        (∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (eta j u / siteApproxNorm theta gamma eta N j) * theta u v) = 1 := by
    rw [effectiveMutationRate_eq_avg]
    have hsum :
        (∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (eta j u / siteApproxNorm theta gamma eta N j) * theta u v) =
        ∑ j : Fin L, siteBoundaryMutationRate theta eta j / siteApproxNorm theta gamma eta N j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [siteBoundaryMutationRate_def]
      simp_rw [totalLocusMutationRate_def, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hsum]
    have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
    have havg_ne :
        ((1 / (L : ℝ)) * ∑ j : Fin L,
          siteBoundaryMutationRate theta eta j / siteApproxNorm theta gamma eta N j) ≠ 0 := by
      rw [← effectiveMutationRate_eq_avg]; exact heff_pos.ne'
    have hsum_ne :
        (∑ j : Fin L,
          siteBoundaryMutationRate theta eta j / siteApproxNorm theta gamma eta N j) ≠ 0 :=
      right_ne_zero_of_mul havg_ne
    field_simp [hLne, hsum_ne]
  have hpos_part :
      1 - dfeCdf theta gamma eta N 0 =
        (effectiveMutationRate theta gamma eta N)⁻¹ * (1 / (L : ℝ)) *
          ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            (eta j u / siteApproxNorm theta gamma eta N j) * theta u v *
              (if 0 < gamma j u v then 1 else 0) := by
    conv_lhs => rw [← htot]
    unfold dfeCdf
    rw [← mul_sub ((effectiveMutationRate theta gamma eta N)⁻¹ * (1 / (L : ℝ)))]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with h1 h2 h3 <;> linarith
  have hneg_part_le :
      (effectiveMutationRate theta gamma eta N)⁻¹ * (1 / (L : ℝ)) *
        (∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (eta j u / siteApproxNorm theta gamma eta N j) * theta u v *
            (if gamma j u v < 0 then 1 else 0)) ≤
      dfeCdf theta gamma eta N 0 := by
    unfold dfeCdf
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (inv_nonneg.mpr heff_pos.le) (one_div_nonneg.mpr hLpos.le))
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (div_nonneg ((hdb j).1 u) (hOmega_pos j).le) (htheta u v))
    split_ifs with h1 h2 <;> linarith
  by_cases hpos_zero : 1 - dfeCdf theta gamma eta N 0 = 0
  · linarith
  · have hpos_gt0 : 0 < 1 - dfeCdf theta gamma eta N 0 := by
      rw [hpos_part]
      refine mul_pos (mul_pos (inv_pos.mpr heff_pos) (one_div_pos.mpr hLpos)) ?_
      by_contra hle
      push Not at hle
      have hge0 : 0 ≤ ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (eta j u / siteApproxNorm theta gamma eta N j) * theta u v *
            (if 0 < gamma j u v then 1 else 0) := by
        refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun u _ ↦
          Finset.sum_nonneg fun v _ ↦ ?_
        refine mul_nonneg (mul_nonneg (div_nonneg ((hdb j).1 u) (hOmega_pos j).le) (htheta u v)) ?_
        split_ifs <;> norm_num
      have heq0 : (∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (eta j u / siteApproxNorm theta gamma eta N j) * theta u v *
            (if 0 < gamma j u v then 1 else 0)) = 0 := le_antisymm hle hge0
      exact hpos_zero (by rw [hpos_part, heq0, mul_zero])
    have hex_term : ∃ j : Fin L, ∃ u : V, ∃ v ∈ Finset.univ.erase u,
        0 < (eta j u / siteApproxNorm theta gamma eta N j) * theta u v *
          (if 0 < gamma j u v then 1 else 0) := by
      by_contra! hall
      have hle0 : (∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (eta j u / siteApproxNorm theta gamma eta N j) * theta u v *
            (if 0 < gamma j u v then 1 else 0)) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun u _ ↦ Finset.sum_nonpos fun v hv ↦
          hall j u v hv
      have hnonpos : 1 - dfeCdf theta gamma eta N 0 ≤ 0 := by
        rw [hpos_part]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (inv_nonneg.mpr heff_pos.le) (one_div_nonneg.mpr hLpos.le)) hle0
      linarith
    obtain ⟨j₀, u₀, v₀, hv₀, hterm_pos⟩ := hex_term
    have hstep_le : ∀ j : Fin L, ∀ u : V, ∀ v ∈ Finset.univ.erase u,
        (eta j u / siteApproxNorm theta gamma eta N j) * theta u v *
          (if 0 < gamma j u v then 1 else 0) ≤
        (eta j v / siteApproxNorm theta gamma eta N j) * theta v u *
          (if gamma j v u < 0 then 1 else 0) := by
      intro j u v hv
      obtain ⟨_, hγ, hηv, hOmega_pos_j⟩ := edge_reverse_data hL hanti hdb hOmega_pos j hv
      rw [hγ]
      by_cases hg : 0 < gamma j u v
      · have hneg : -gamma j u v < 0 := by linarith
        simp only [hg, hneg, ↓reduceIte, mul_one]
        have hrewrite :
            (eta j v / siteApproxNorm theta gamma eta N j) * theta v u =
            ((eta j u / siteApproxNorm theta gamma eta N j) * theta u v) *
              Real.exp (2 * gamma j u v) := by
          have h1 : (eta j v / siteApproxNorm theta gamma eta N j) * theta v u =
              (eta j v * theta v u) / siteApproxNorm theta gamma eta N j := by ring
          rw [h1, hηv]; ring
        rw [hrewrite]
        exact le_mul_of_one_le_right
          (mul_nonneg (div_nonneg ((hdb j).1 u) hOmega_pos_j.le) (htheta u v))
          (Real.one_le_exp (by linarith))
      · have hnot : ¬(-gamma j u v < 0) := by linarith
        simp [hg, hnot]
    have hstrict_neg :
        (∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (eta j u / siteApproxNorm theta gamma eta N j) * theta u v *
            (if 0 < gamma j u v then 1 else 0)) <
        ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (eta j u / siteApproxNorm theta gamma eta N j) * theta u v *
            (if gamma j u v < 0 then 1 else 0) := by
      have hswap :
          (∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            (eta j v / siteApproxNorm theta gamma eta N j) * theta v u *
              (if gamma j v u < 0 then (1 : ℝ) else 0)) =
          ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            (eta j u / siteApproxNorm theta gamma eta N j) * theta u v *
              (if gamma j u v < 0 then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_comm
      rw [← hswap]
      refine Finset.sum_lt_sum (fun j _ ↦ Finset.sum_le_sum fun u _ ↦
        Finset.sum_le_sum fun v hv ↦ hstep_le j u v hv) ?_
      refine ⟨j₀, Finset.mem_univ j₀, Finset.sum_lt_sum (fun u _ ↦
        Finset.sum_le_sum fun v hv ↦ hstep_le j₀ u v hv) ?_⟩
      refine ⟨u₀, Finset.mem_univ u₀, Finset.sum_lt_sum (fun v hv ↦ hstep_le j₀ u₀ v hv) ?_⟩
      refine ⟨v₀, hv₀, ?_⟩
      have huv₀ : u₀ ≠ v₀ := (Finset.ne_of_mem_erase hv₀).symm
      have hg₀ : 0 < gamma j₀ u₀ v₀ := by
        by_contra hle
        simp [hle] at hterm_pos
      have hneg₀ : -gamma j₀ u₀ v₀ < 0 := by linarith
      have hγ : gamma j₀ v₀ u₀ = -gamma j₀ u₀ v₀ := hanti j₀ v₀ u₀
      have hηv := reverse_theta_mul_eq hL hanti hdb j₀ huv₀
      simp only [hg₀, ↓reduceIte, mul_one] at hterm_pos ⊢
      rw [hγ]
      simp only [hneg₀, ↓reduceIte, mul_one]
      have hrewrite :
          (eta j₀ v₀ / siteApproxNorm theta gamma eta N j₀) * theta v₀ u₀ =
          ((eta j₀ u₀ / siteApproxNorm theta gamma eta N j₀) * theta u₀ v₀) *
            Real.exp (2 * gamma j₀ u₀ v₀) := by
        have h1 : (eta j₀ v₀ / siteApproxNorm theta gamma eta N j₀) * theta v₀ u₀ =
            (eta j₀ v₀ * theta v₀ u₀) / siteApproxNorm theta gamma eta N j₀ := by ring
        rw [h1, hηv]; ring
      rw [hrewrite]
      nlinarith [Real.one_lt_exp_iff.mpr (show 0 < 2 * gamma j₀ u₀ v₀ by linarith)]
    have hlt_cdf : 1 - dfeCdf theta gamma eta N 0 < dfeCdf theta gamma eta N 0 := by
      have hmul := mul_lt_mul_of_pos_left hstrict_neg
        (mul_pos (inv_pos.mpr heff_pos) (one_div_pos.mpr hLpos))
      rw [← hpos_part] at hmul
      exact hmul.trans_le hneg_part_le
    linarith

private lemma tanh_secant_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - Real.exp (-2)) / (1 + Real.exp (-2))) * t ≤
      (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)) := by
  let f : ℝ → ℝ := fun s ↦ (1 - Real.exp (-2 * s)) / (1 + Real.exp (-2 * s))
  let f' : ℝ → ℝ := fun s ↦ 4 * Real.exp (-2 * s) / (1 + Real.exp (-2 * s)) ^ 2
  let f'' : ℝ → ℝ := fun s ↦
    -8 * Real.exp (-2 * s) * (1 - Real.exp (-2 * s)) / (1 + Real.exp (-2 * s)) ^ 3
  have hf_cont : ContinuousOn f (Set.Ici (0 : ℝ)) := by
    refine ContinuousOn.div ?_ ?_ fun s _ ↦ by positivity
    · exact (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    · exact (continuous_const.add
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hf1 : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt f (f' s) (interior (Set.Ici (0 : ℝ))) s := by
    intro s _
    refine HasDerivAt.hasDerivWithinAt ?_
    have h1 : HasDerivAt (fun v : ℝ ↦ 1 - Real.exp (-2 * v)) (2 * Real.exp (-2 * s)) s := by
      convert ((hasDerivAt_id s).const_mul (-2)).exp.const_sub 1 using 1
      · ext v; rfl
      · simp; ring
    have h2 : HasDerivAt (fun v : ℝ ↦ 1 + Real.exp (-2 * v)) (-2 * Real.exp (-2 * s)) s := by
      convert ((hasDerivAt_id s).const_mul (-2)).exp.const_add 1 using 1
      · ext v; rfl
      · simp; ring
    convert h1.div h2 (by positivity) using 1
    dsimp [f']; ring
  have hf2 : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt f' (f'' s) (interior (Set.Ici (0 : ℝ))) s := by
    intro s _
    refine HasDerivAt.hasDerivWithinAt ?_
    have h1 : HasDerivAt (fun v : ℝ ↦ 4 * Real.exp (-2 * v)) (-8 * Real.exp (-2 * s)) s := by
      convert ((hasDerivAt_id s).const_mul (-2)).exp.const_mul 4 using 1
      · ext v; rfl
      · simp; ring
    have h2 : HasDerivAt (fun v : ℝ ↦ (1 + Real.exp (-2 * v)) ^ 2)
        (2 * (1 + Real.exp (-2 * s)) * (-2 * Real.exp (-2 * s))) s := by
      have h := ((hasDerivAt_id s).const_mul (-2)).exp.const_add 1
      convert (hasDerivAt_pow 2 (1 + Real.exp (-2 * s))).comp s h using 1
      · ext v; rfl
      · simp only [id_eq]; ring
    have hden_sq : (1 + Real.exp (-2 * s)) ^ 2 ≠ 0 := by positivity
    convert h1.div h2 hden_sq using 1
    dsimp [f'']; field_simp [hden_sq]; ring
  have hf2_np : ∀ s ∈ interior (Set.Ici (0 : ℝ)), f'' s ≤ 0 := by
    intro s hs
    rw [interior_Ici] at hs
    have hs0 : 0 < s := hs
    have hexp_le : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnum_np : -8 * Real.exp (-2 * s) * (1 - Real.exp (-2 * s)) ≤ 0 := by
      nlinarith [Real.exp_pos (-2 * s)]
    exact div_nonpos_of_nonpos_of_nonneg hnum_np (by positivity)
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0) hf_cont hf1 hf2 hf2_np
  have hineq := hconc.2 (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (0 : ℝ) ∈ Set.Ici 0 by norm_num)
    ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1_eq : f 1 = (1 - Real.exp (-2)) / (1 + Real.exp (-2)) := by simp [f]
  have harg : t • (1 : ℝ) + (1 - t) • (0 : ℝ) = t := by simp
  rw [hf0, hf1_eq, harg, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, mul_comm] at hineq
  exact hineq

/-- Strict form of `eq:Kg_inequality_plus` for $\gamma > 0$: for $0 < \gamma \le C$ and
$N \ge \max(2, 4 C^2)$,
$$K_\gamma < \frac{1 - e^{-2\gamma}}{1 + e^{-2\gamma}} (1 + \ln N).$$ -/
theorem selectionSkewIntegral_lt_tanh_mul_one_add_log {g C N : ℝ}
    (hg0 : 0 < g) (hgC : g ≤ C) (hN2 : 2 ≤ N) (hN4C : 4 * C ^ 2 ≤ N) :
    selectionSkewIntegral g <
      ((1 - Real.exp (-2 * g)) / (1 + Real.exp (-2 * g))) * (1 + Real.log N) := by
  have hden_pos : 0 < 1 + Real.exp (-2 * g) := by positivity
  have hexp2_gt : 7 < Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlog2_gt : 1 / 2 < Real.log 2 := by
    rw [div_lt_iff₀ zero_lt_two, ← Real.exp_lt_exp]
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp (Real.log 2 * 2) = 4 := by
      rw [mul_two, Real.exp_add, Real.exp_log zero_lt_two]; norm_num
    linarith
  have htanh1_gt : 3 / 4 < (1 - Real.exp (-2)) / (1 + Real.exp (-2)) := by
    have hexp_neg2 : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [hexp_neg2, div_lt_div_iff₀ (by norm_num) (by positivity)]
    have hinv : (Real.exp 2)⁻¹ < (7 : ℝ)⁻¹ :=
      (inv_lt_inv₀ (Real.exp_pos 2) (show (0 : ℝ) < 7 by norm_num)).mpr hexp2_gt
    have hinv7 : (Real.exp 2)⁻¹ * 7 < 1 := by
      have h := mul_lt_mul_of_pos_right hinv (show (0 : ℝ) < 7 by norm_num)
      rwa [inv_mul_cancel₀ (by norm_num)] at h
    linarith
  rcases le_or_gt g 1 with hg1 | hg1
  · have hK := selectionSkewIntegral_le_self hg0.le
    have ht := tanh_secant_bound ⟨hg0.le, hg1⟩
    have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log zero_lt_two hN2
    have htanh_pos : 0 < (1 - Real.exp (-2 * g)) / (1 + Real.exp (-2 * g)) :=
      div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) hden_pos
    nlinarith
  · have hK := selectionSkewIntegral_le_eulerMascheroni_add_log hg1.le
    have hC_ge1 : 1 < C := lt_of_lt_of_le hg1 hgC
    have hlog_le : Real.log (2 * g) ≤ Real.log (2 * C) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlogN_ge : Real.log (4 * C ^ 2) ≤ Real.log N :=
      Real.log_le_log (by positivity) hN4C
    have hlog4C2 : Real.log (4 * C ^ 2) = 2 * Real.log (2 * C) := by
      have hsq : 4 * C ^ 2 = (2 * C) ^ 2 := by ring
      rw [hsq, Real.log_pow]; norm_num
    have hmono_tanh : (1 - Real.exp (-2)) / (1 + Real.exp (-2)) ≤
        (1 - Real.exp (-2 * g)) / (1 + Real.exp (-2 * g)) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have hexp_le : Real.exp (-2 * g) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have heul := Real.eulerMascheroniConstant_lt_two_thirds
    have hlog2C_pos : 1 / 2 < Real.log (2 * C) :=
      lt_of_lt_of_le hlog2_gt (Real.log_le_log zero_lt_two (by linarith))
    have htanh_gt : 3 / 4 < (1 - Real.exp (-2 * g)) / (1 + Real.exp (-2 * g)) :=
      lt_of_lt_of_le htanh1_gt hmono_tanh
    nlinarith

/-- Key inequality (`eq:Kg_inequality_plus`, lines 1338–1358): for $0 \le \gamma \le C$ and
$N \ge \max(2, 4 C^2)$,
$$K_\gamma \le \frac{1 - e^{-2\gamma}}{1 + e^{-2\gamma}} (1 + \ln N).$$ -/
theorem selectionSkewIntegral_le_tanh_mul_one_add_log {g C N : ℝ}
    (hg0 : 0 ≤ g) (hgC : g ≤ C) (hN2 : 2 ≤ N) (hN4C : 4 * C ^ 2 ≤ N) :
    selectionSkewIntegral g ≤
      ((1 - Real.exp (-2 * g)) / (1 + Real.exp (-2 * g))) * (1 + Real.log N) := by
  rcases eq_or_lt_of_le hg0 with rfl | hgpos
  · simp
  · exact (selectionSkewIntegral_lt_tanh_mul_one_add_log hgpos hgC hN2 hN4C).le

/-- Signed form $\gamma K_\gamma \le \gamma \frac{1 - e^{-2\gamma}}{1 + e^{-2\gamma}}
(1 + \ln N)$ valid for all $|\gamma| \le C$ and $N \ge \max(2, 4 C^2)$
(`eq:Kg_inequality` and `eq:Kg_inequality_plus`, line 1371). -/
theorem gamma_mul_selectionSkewIntegral_le {g C N : ℝ}
    (hgC : |g| ≤ C) (hN2 : 2 ≤ N) (hN4C : 4 * C ^ 2 ≤ N) :
    g * selectionSkewIntegral g ≤
      g * ((1 - Real.exp (-2 * g)) / (1 + Real.exp (-2 * g))) * (1 + Real.log N) := by
  rcases le_total 0 g with hg0 | hg0
  · rw [abs_of_nonneg hg0] at hgC
    have hbound := selectionSkewIntegral_le_tanh_mul_one_add_log hg0 hgC hN2 hN4C
    nlinarith
  · have hng0 : 0 ≤ -g := neg_nonneg.mpr hg0
    have hngC : -g ≤ C := by rwa [abs_of_nonpos hg0] at hgC
    have hbound := selectionSkewIntegral_le_tanh_mul_one_add_log hng0 hngC hN2 hN4C
    rw [selectionSkewIntegral_neg] at hbound
    have hneg_tanh :
        ((1 - Real.exp (-2 * -g)) / (1 + Real.exp (-2 * -g))) =
        -((1 - Real.exp (-2 * g)) / (1 + Real.exp (-2 * g))) := by
      have hneg : -2 * -g = 2 * g := by ring
      rw [hneg, show -2 * g = -(2 * g) by ring, Real.exp_neg (2 * g)]
      have hpos : 0 < Real.exp (2 * g) := Real.exp_pos (2 * g)
      field_simp [hpos.ne']
      ring
    rw [hneg_tanh] at hbound
    nlinarith

/-- Positivity $1 + \ln N + K_\gamma > 0$ for all $|\gamma| \le C$ and $N \ge \max(2, 4 C^2)$
(`eq:Kg_inequality_plus`). -/
theorem one_add_log_add_selectionSkewIntegral_pos_of_abs_le {g C N : ℝ}
    (hgC : |g| ≤ C) (hN2 : 2 ≤ N) (hN4C : 4 * C ^ 2 ≤ N) :
    0 < 1 + Real.log N + selectionSkewIntegral g := by
  have hbound := selectionSkewIntegral_le_tanh_mul_one_add_log (abs_nonneg g) hgC hN2 hN4C
  have hden_pos : 0 < 1 + Real.exp (-2 * |g|) := by positivity
  have htanh_lt : (1 - Real.exp (-2 * |g|)) / (1 + Real.exp (-2 * |g|)) < 1 := by
    rw [div_lt_one hden_pos]; linarith [Real.exp_pos (-2 * |g|)]
  have hlog_pos : 0 < 1 + Real.log N := by
    linarith [Real.log_nonneg (by linarith : 1 ≤ N)]
  have hK_lt : selectionSkewIntegral |g| < 1 + Real.log N := by
    calc selectionSkewIntegral |g|
        ≤ ((1 - Real.exp (-2 * |g|)) / (1 + Real.exp (-2 * |g|))) * (1 + Real.log N) := hbound
      _ < 1 * (1 + Real.log N) := mul_lt_mul_of_pos_right htanh_lt hlog_pos
      _ = 1 + Real.log N := one_mul _
  have habs_eq : |selectionSkewIntegral g| = selectionSkewIntegral |g| := by
    rcases le_total 0 g with hg | hg
    · simp only [abs_of_nonneg hg, abs_of_nonneg (selectionSkewIntegral_nonneg hg)]
    · simp only [abs_of_nonpos hg, abs_of_nonpos (selectionSkewIntegral_nonpos hg),
        selectionSkewIntegral_neg]
  have hK_abs_lt : |selectionSkewIntegral g| < 1 + Real.log N := habs_eq ▸ hK_lt
  linarith [(abs_lt.mp hK_abs_lt).1]

/-- Lower bound $1 \le \Omega_N^j$ for all loci $j$ in the large-$N$ regime
$N \ge \max(2, 4 C^2)$ with $|\gamma_{uv}^j| \le C$. -/
theorem one_le_siteApproxNorm_of_abs_le_and_four_sq_le {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {C N : ℝ} (hN2 : 2 ≤ N) (hN4C : 4 * C ^ 2 ≤ N)
    (hgammaC : ∀ j u v, u ≠ v → |gamma j u v| ≤ C) :
    ∀ j : Fin L, 1 ≤ siteApproxNorm theta gamma eta N j := by
  intro j
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [siteApproxNorm_def, approxNorm_def]
  have hsum_nn : 0 ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      eta j u * locusMutationRate theta L u v *
        (1 + Real.log N + selectionSkewIntegral (gamma j u v)) := by
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    rw [locusMutationRate_def]
    refine mul_nonneg (mul_nonneg ((hdb j).1 u) (div_nonneg (htheta u v) hLpos.le)) ?_
    exact (one_add_log_add_selectionSkewIntegral_pos_of_abs_le
      (hgammaC j u v huv) hN2 hN4C).le
  linarith

/-- Total polymorphic probability mass $\widetilde{H}_{\mathrm{pdfe}}(\infty) =
\frac{1}{L} \sum_{j=1}^L \frac{\Omega_N^j - 1}{\Omega_N^j}$ (`def:Hgamma`, line 1311). -/
noncomputable def pdfeTotalMass {L : ℕ} (theta : V → V → ℝ) (gamma : Fin L → V → V → ℝ)
    (eta : Fin L → V → ℝ) (N : ℝ) : ℝ :=
  (1 / (L : ℝ)) * expectedPolymorphicSites theta gamma eta N

/-- Improper cumulative distribution $\widetilde{H}_{\mathrm{pdfe}}(\gamma)$ of selection
coefficients among segregating polymorphisms (`def:Hgamma`, line 1303). -/
noncomputable def pdfeImproperCdf {L : ℕ} (theta : V → V → ℝ) (gamma : Fin L → V → V → ℝ)
    (eta : Fin L → V → ℝ) (N g : ℝ) : ℝ :=
  (1 / (L : ℝ)) * ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
    (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
      (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
      (if gamma j u v ≤ g then 1 else 0)

/-- Proper cumulative distribution $H_{\mathrm{pdfe}}(\gamma) =
\widetilde{H}_{\mathrm{pdfe}}(\gamma) / \widetilde{H}_{\mathrm{pdfe}}(\infty)$ conditioned on
polymorphic sites (`sec:DFE`, line 1313). -/
noncomputable def pdfeCdf {L : ℕ} (theta : V → V → ℝ) (gamma : Fin L → V → V → ℝ)
    (eta : Fin L → V → ℝ) (N g : ℝ) : ℝ :=
  pdfeImproperCdf theta gamma eta N g / pdfeTotalMass theta gamma eta N

/-- Point mass $H_{\mathrm{pdfe}}(\gamma_0) - H_{\mathrm{pdfe}}(\gamma_0-)$ at selection
coefficient $\gamma_0 \in \mathbb{R}$ (`prop:DFE` i) for $H_{\mathrm{pdfe}}$). -/
noncomputable def pdfePointMass {L : ℕ} (theta : V → V → ℝ) (gamma : Fin L → V → V → ℝ)
    (eta : Fin L → V → ℝ) (N g0 : ℝ) : ℝ :=
  (pdfeTotalMass theta gamma eta N)⁻¹ * (1 / (L : ℝ)) *
    ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
        (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
        (if gamma j u v = g0 then 1 else 0)

/-- Mean selection load $\widehat{\gamma}_{\mathrm{pdfe}}$ among segregating polymorphisms
(`prop:DFE` ii) for $H_{\mathrm{pdfe}}$, line 1362). -/
noncomputable def pdfeMeanLoad {L : ℕ} (theta : V → V → ℝ) (gamma : Fin L → V → V → ℝ)
    (eta : Fin L → V → ℝ) (N : ℝ) : ℝ :=
  (pdfeTotalMass theta gamma eta N)⁻¹ * (1 / (L : ℝ)) *
    ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
        (1 + Real.log N + selectionSkewIntegral (gamma j u v)) * gamma j u v

/-- **Proposition 2 (`prop:DFE`), part (i) for $H_{\mathrm{pdfe}}$**: in the large-$N$ regime
($N \ge \max(2, 4 C^2)$ with $|\gamma_{uv}^j| \le C$), for every negative selection coefficient
$\gamma_0 < 0$,
$H_{\mathrm{pdfe}}(-\gamma_0) - H_{\mathrm{pdfe}}(-\gamma_0-) \le
H_{\mathrm{pdfe}}(\gamma_0) - H_{\mathrm{pdfe}}(\gamma_0-)$. -/
theorem prop_two_pdfe_part_one {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {C N : ℝ} (hN2 : 2 ≤ N) (hN4C : 4 * C ^ 2 ≤ N)
    (hgammaC : ∀ j u v, u ≠ v → |gamma j u v| ≤ C)
    (htot_pos : 0 < pdfeTotalMass theta gamma eta N)
    {g0 : ℝ} (hg0 : g0 < 0) :
    pdfePointMass theta gamma eta N (-g0) ≤ pdfePointMass theta gamma eta N g0 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hOmega_pos : ∀ j : Fin L, 0 < siteApproxNorm theta gamma eta N j := fun j ↦ by
    linarith [one_le_siteApproxNorm_of_abs_le_and_four_sq_le hL htheta hdb hN2 hN4C hgammaC j]
  unfold pdfePointMass
  have hswap :
      (∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
          (if gamma j u v = -g0 then (1 : ℝ) else 0)) =
      ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          (1 + Real.log N + selectionSkewIntegral (gamma j v u)) *
          (if gamma j v u = -g0 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_comm
  rw [hswap]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (inv_nonneg.mpr htot_pos.le) (one_div_nonneg.mpr hLpos.le))
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦ ?_
  obtain ⟨huv, hγ, hηv, hOmega_pos_j⟩ := edge_reverse_data hL hanti hdb hOmega_pos j hv
  rw [hγ, selectionSkewIntegral_neg]
  by_cases hmatch : gamma j u v = g0
  · simp only [hmatch, ↓reduceIte, mul_one]
    have hng0 : 0 ≤ -g0 := by linarith
    have hg0C : |g0| ≤ C := hmatch ▸ hgammaC j u v huv
    have hngC : -g0 ≤ C := by rwa [abs_of_nonpos hg0.le] at hg0C
    have hK := selectionSkewIntegral_le_tanh_mul_one_add_log hng0 hngC hN2 hN4C
    rw [selectionSkewIntegral_neg] at hK
    have hneg_tanh :
        ((1 - Real.exp (-2 * -g0)) / (1 + Real.exp (-2 * -g0))) =
        -((Real.exp (2 * g0) - 1) / (Real.exp (2 * g0) + 1)) := by
      have hneg : -2 * -g0 = 2 * g0 := by ring
      rw [hneg]
      have hd1 : 1 + Real.exp (2 * g0) ≠ 0 := by positivity
      have hd2 : Real.exp (2 * g0) + 1 ≠ 0 := by positivity
      field_simp [hd1, hd2]
      ring
    rw [hneg_tanh] at hK
    have hden_pos : 0 < Real.exp (2 * g0) + 1 := by positivity
    rw [neg_mul, le_neg, div_mul_eq_mul_div, div_le_iff₀ hden_pos] at hK
    have hcore : (1 + Real.log N - selectionSkewIntegral g0) * Real.exp (2 * g0) ≤
        1 + Real.log N + selectionSkewIntegral g0 := by
      nlinarith [Real.exp_pos (2 * g0)]
    have hrewrite :
        (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          (1 + Real.log N + -selectionSkewIntegral g0) =
        (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          ((1 + Real.log N - selectionSkewIntegral g0) * Real.exp (2 * g0)) := by
      have h1 : 2 * eta j v * theta v u = 2 * (eta j v * theta v u) := by ring
      rw [h1, hηv, hmatch]; ring
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_left hcore
      (div_nonneg (mul_nonneg (mul_nonneg zero_le_two ((hdb j).1 u)) (htheta u v))
        (mul_nonneg hLpos.le hOmega_pos_j.le))
  · have hmatch' : ¬(-gamma j u v = -g0) := fun h ↦ hmatch (by linarith)
    simp [hmatch, hmatch']

/-- **Proposition 2 (`prop:DFE`), part (ii) for $H_{\mathrm{pdfe}}$**: in the large-$N$ regime
($N \ge \max(2, 4 C^2)$ with $|\gamma_{uv}^j| \le C$), the equilibrium mean selection load
$\widehat{\gamma}_{\mathrm{pdfe}} \le 0$ among segregating polymorphisms is nonpositive
(`prop:DFE` ii), line 1374). -/
theorem prop_two_pdfe_part_two {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {C N : ℝ} (hN2 : 2 ≤ N) (hN4C : 4 * C ^ 2 ≤ N)
    (hgammaC : ∀ j u v, u ≠ v → |gamma j u v| ≤ C)
    (htot_pos : 0 < pdfeTotalMass theta gamma eta N) :
    pdfeMeanLoad theta gamma eta N ≤ 0 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hOmega_pos : ∀ j : Fin L, 0 < siteApproxNorm theta gamma eta N j := fun j ↦ by
    linarith [one_le_siteApproxNorm_of_abs_le_and_four_sq_le hL htheta hdb hN2 hN4C hgammaC j]
  unfold pdfeMeanLoad
  refine mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (inv_nonneg.mpr htot_pos.le) (one_div_nonneg.mpr hLpos.le)) ?_
  refine Finset.sum_nonpos fun j _ ↦ ?_
  have hswap :
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          (1 + Real.log N + selectionSkewIntegral (gamma j v u)) * gamma j v u) =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          (1 + Real.log N + selectionSkewIntegral (gamma j u v)) * gamma j u v := by
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_comm
  suffices h2 :
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        ((2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          (1 + Real.log N + selectionSkewIntegral (gamma j u v)) * gamma j u v +
        (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          (1 + Real.log N + selectionSkewIntegral (gamma j v u)) * gamma j v u)) ≤ 0 by
    have hdouble :
        2 * (∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
            (1 + Real.log N + selectionSkewIntegral (gamma j u v)) * gamma j u v) =
        ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          ((2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
            (1 + Real.log N + selectionSkewIntegral (gamma j u v)) * gamma j u v +
          (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
            (1 + Real.log N + selectionSkewIntegral (gamma j v u)) * gamma j v u) := by
      conv_lhs => rw [two_mul]; arg 2; rw [← hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
    linarith
  refine Finset.sum_nonpos fun u _ ↦ Finset.sum_nonpos fun v hv ↦ ?_
  obtain ⟨huv, hγ, hηv, hOmega_pos_j⟩ := edge_reverse_data hL hanti hdb hOmega_pos j hv
  rw [hγ, selectionSkewIntegral_neg]
  have hrewrite :
      (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
        (1 + Real.log N + selectionSkewIntegral (gamma j u v)) * gamma j u v +
      (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
        (1 + Real.log N + -selectionSkewIntegral (gamma j u v)) * -gamma j u v =
      (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
        ((1 + Real.log N + selectionSkewIntegral (gamma j u v)) * gamma j u v -
          (1 + Real.log N - selectionSkewIntegral (gamma j u v)) *
            Real.exp (2 * gamma j u v) * gamma j u v) := by
    have h1 : 2 * eta j v * theta v u = 2 * (eta j v * theta v u) := by ring
    rw [h1, hηv]; ring
  rw [hrewrite]
  refine mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (mul_nonneg (mul_nonneg zero_le_two ((hdb j).1 u)) (htheta u v))
      (mul_nonneg hLpos.le hOmega_pos_j.le)) ?_
  set g := gamma j u v
  have hK := gamma_mul_selectionSkewIntegral_le (hgammaC j u v huv) hN2 hN4C
  have hden_pos : 0 < 1 + Real.exp (-2 * g) := by positivity
  have hexp_inv : Real.exp (2 * g) * Real.exp (-2 * g) = 1 := by
    rw [← Real.exp_add]; simp
  have hclear :
      g * selectionSkewIntegral g * (1 + Real.exp (-2 * g)) ≤
      g * (1 - Real.exp (-2 * g)) * (1 + Real.log N) := by
    have h1 := mul_le_mul_of_nonneg_right hK hden_pos.le
    have h2 : g * ((1 - Real.exp (-2 * g)) / (1 + Real.exp (-2 * g))) * (1 + Real.log N) *
        (1 + Real.exp (-2 * g)) =
        g * (1 - Real.exp (-2 * g)) * (1 + Real.log N) := by
      field_simp [hden_pos.ne']
    linarith
  have hmul_exp :
      ((1 + Real.log N + selectionSkewIntegral g) * g -
        (1 + Real.log N - selectionSkewIntegral g) * Real.exp (2 * g) * g) *
        Real.exp (-2 * g) =
      g * selectionSkewIntegral g * (1 + Real.exp (-2 * g)) -
        g * (1 - Real.exp (-2 * g)) * (1 + Real.log N) := by
    calc
      ((1 + Real.log N + selectionSkewIntegral g) * g -
          (1 + Real.log N - selectionSkewIntegral g) * Real.exp (2 * g) * g) *
          Real.exp (-2 * g)
          = (1 + Real.log N + selectionSkewIntegral g) * g * Real.exp (-2 * g) -
              (1 + Real.log N - selectionSkewIntegral g) * g *
                (Real.exp (2 * g) * Real.exp (-2 * g)) := by ring
      _ = (1 + Real.log N + selectionSkewIntegral g) * g * Real.exp (-2 * g) -
            (1 + Real.log N - selectionSkewIntegral g) * g * 1 := by rw [hexp_inv]
      _ = g * selectionSkewIntegral g * (1 + Real.exp (-2 * g)) -
            g * (1 - Real.exp (-2 * g)) * (1 + Real.log N) := by ring
  exact nonpos_of_mul_nonpos_left (by linarith) (Real.exp_pos (-2 * g))

/-- **Proposition 2 (`prop:DFE`), part (iii) for $H_{\mathrm{pdfe}}$**: in the large-$N$ regime
($N \ge \max(2, 4 C^2)$ with $|\gamma_{uv}^j| \le C$) and $\widetilde{H}_{\mathrm{pdfe}}(\infty) >
0$,
the total polymorphic probability weight on beneficial mutations satisfies
$1 - H_{\mathrm{pdfe}}(0) < 1/2$. -/
theorem prop_two_pdfe_part_three {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {gamma : Fin L → V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, 0 ≤ theta u v)
    (hanti : ∀ j, IsAntisymmetricSelection (gamma j))
    (hdb : ∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta L) (gamma j) (eta j))
    {C N : ℝ} (hN2 : 2 ≤ N) (hN4C : 4 * C ^ 2 ≤ N)
    (hgammaC : ∀ j u v, u ≠ v → |gamma j u v| ≤ C)
    (htot_pos : 0 < pdfeTotalMass theta gamma eta N) :
    1 - pdfeCdf theta gamma eta N 0 < 1 / 2 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hOmega_pos : ∀ j : Fin L, 0 < siteApproxNorm theta gamma eta N j := fun j ↦ by
    linarith [one_le_siteApproxNorm_of_abs_le_and_four_sq_le hL htheta hdb hN2 hN4C hgammaC j]
  have hfull_eq :
      (1 / (L : ℝ)) * (∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          (1 + Real.log N + selectionSkewIntegral (gamma j u v))) =
      pdfeTotalMass theta gamma eta N := by
    unfold pdfeTotalMass
    rw [expectedPolymorphicSites_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [siteApproxNorm_def, approxNorm_def]
    simp_rw [locusMutationRate_def, Finset.mul_sum]
    rw [add_sub_cancel_left, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    field_simp [hLpos.ne', (hOmega_pos j).ne']
  have hpos_part :
      1 - pdfeCdf theta gamma eta N 0 =
        (pdfeTotalMass theta gamma eta N)⁻¹ * (1 / (L : ℝ)) *
          ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
              (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
              (if 0 < gamma j u v then 1 else 0) := by
    unfold pdfeCdf pdfeImproperCdf
    rw [div_eq_inv_mul]
    have hinv : (pdfeTotalMass theta gamma eta N)⁻¹ * pdfeTotalMass theta gamma eta N = 1 :=
      inv_mul_cancel₀ htot_pos.ne'
    calc
      1 - (pdfeTotalMass theta gamma eta N)⁻¹ *
          ((1 / (L : ℝ)) * ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
              (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
              (if gamma j u v ≤ 0 then 1 else 0))
          = (pdfeTotalMass theta gamma eta N)⁻¹ * pdfeTotalMass theta gamma eta N -
              (pdfeTotalMass theta gamma eta N)⁻¹ *
                ((1 / (L : ℝ)) * ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
                  (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
                    (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
                    (if gamma j u v ≤ 0 then 1 else 0)) := by rw [hinv]
      _ = (pdfeTotalMass theta gamma eta N)⁻¹ *
            ((1 / (L : ℝ)) * ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
              (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
                (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
                (if 0 < gamma j u v then 1 else 0)) := by
            rw [← mul_sub]
            congr 1
            rw [← hfull_eq, ← mul_sub]
            congr 1
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs with h1 h2 <;> linarith
      _ = (pdfeTotalMass theta gamma eta N)⁻¹ * (1 / (L : ℝ)) *
            ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
              (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
                (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
                (if 0 < gamma j u v then 1 else 0) := by ring
  have hterm_nn : ∀ j : Fin L, ∀ u : V, ∀ v ∈ Finset.univ.erase u,
      0 ≤ (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
        (1 + Real.log N + selectionSkewIntegral (gamma j u v)) := by
    intro j u v hv
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    refine mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg zero_le_two ((hdb j).1 u)) (htheta u v))
        (mul_nonneg hLpos.le (hOmega_pos j).le)) ?_
    exact (one_add_log_add_selectionSkewIntegral_pos_of_abs_le
      (hgammaC j u v huv) hN2 hN4C).le
  have hneg_part_le :
      (pdfeTotalMass theta gamma eta N)⁻¹ * (1 / (L : ℝ)) *
        (∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
            (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
            (if gamma j u v < 0 then 1 else 0)) ≤
      pdfeCdf theta gamma eta N 0 := by
    rw [pdfeCdf, div_eq_inv_mul _ (pdfeTotalMass theta gamma eta N),
      mul_assoc (pdfeTotalMass theta gamma eta N)⁻¹]
    unfold pdfeImproperCdf
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr htot_pos.le)
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hLpos.le)
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hterm_nn j u v hv)
    split_ifs with h1 h2 <;> linarith
  by_cases hpos_zero : 1 - pdfeCdf theta gamma eta N 0 = 0
  · linarith
  · have hpos_gt0 : 0 < 1 - pdfeCdf theta gamma eta N 0 := by
      rw [hpos_part]
      refine mul_pos (mul_pos (inv_pos.mpr htot_pos) (one_div_pos.mpr hLpos)) ?_
      by_contra hle
      push Not at hle
      have hge0 : 0 ≤ ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
            (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
            (if 0 < gamma j u v then 1 else 0) := by
        refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun u _ ↦
          Finset.sum_nonneg fun v hv ↦ ?_
        refine mul_nonneg (hterm_nn j u v hv) ?_
        split_ifs <;> norm_num
      have heq0 : (∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
            (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
            (if 0 < gamma j u v then 1 else 0)) = 0 := le_antisymm hle hge0
      exact hpos_zero (by rw [hpos_part, heq0, mul_zero])
    have hex_term : ∃ j : Fin L, ∃ u : V, ∃ v ∈ Finset.univ.erase u,
        0 < (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
          (if 0 < gamma j u v then 1 else 0) := by
      by_contra! hall
      have hle0 : (∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
            (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
            (if 0 < gamma j u v then 1 else 0)) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun u _ ↦ Finset.sum_nonpos fun v hv ↦
          hall j u v hv
      have hnonpos : 1 - pdfeCdf theta gamma eta N 0 ≤ 0 := by
        rw [hpos_part]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (inv_nonneg.mpr htot_pos.le) (one_div_nonneg.mpr hLpos.le)) hle0
      linarith
    obtain ⟨j₀, u₀, v₀, hv₀, hterm_pos⟩ := hex_term
    have hstep_le : ∀ j : Fin L, ∀ u : V, ∀ v ∈ Finset.univ.erase u,
        (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
          (if 0 < gamma j u v then 1 else 0) ≤
        (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
          (1 + Real.log N + selectionSkewIntegral (gamma j v u)) *
          (if gamma j v u < 0 then 1 else 0) := by
      intro j u v hv
      obtain ⟨huv, hγ, hηv, hOmega_pos_j⟩ := edge_reverse_data hL hanti hdb hOmega_pos j hv
      rw [hγ, selectionSkewIntegral_neg]
      by_cases hg : 0 < gamma j u v
      · have hneg : -gamma j u v < 0 := by linarith
        simp only [hg, hneg, ↓reduceIte, mul_one]
        have hK := selectionSkewIntegral_le_tanh_mul_one_add_log hg.le (by
          have h := hgammaC j u v huv; rwa [abs_of_pos hg] at h) hN2 hN4C
        have hden_pos : 0 < 1 + Real.exp (-2 * gamma j u v) := by positivity
        have hexp_inv : Real.exp (2 * gamma j u v) * Real.exp (-2 * gamma j u v) = 1 := by
          rw [← Real.exp_add]; simp
        have hclear :
            selectionSkewIntegral (gamma j u v) * (1 + Real.exp (-2 * gamma j u v)) ≤
            (1 - Real.exp (-2 * gamma j u v)) * (1 + Real.log N) := by
          have h1 := mul_le_mul_of_nonneg_right hK hden_pos.le
          have h2 : ((1 - Real.exp (-2 * gamma j u v)) / (1 + Real.exp (-2 * gamma j u v))) *
              (1 + Real.log N) * (1 + Real.exp (-2 * gamma j u v)) =
              (1 - Real.exp (-2 * gamma j u v)) * (1 + Real.log N) := by
            field_simp [hden_pos.ne']
          linarith
        have hcore :
            1 + Real.log N + selectionSkewIntegral (gamma j u v) ≤
              (1 + Real.log N - selectionSkewIntegral (gamma j u v)) *
                Real.exp (2 * gamma j u v) := by
          have hmul :
              ((1 + Real.log N - selectionSkewIntegral (gamma j u v)) *
                Real.exp (2 * gamma j u v) -
                (1 + Real.log N + selectionSkewIntegral (gamma j u v))) *
                Real.exp (-2 * gamma j u v) =
              (1 - Real.exp (-2 * gamma j u v)) * (1 + Real.log N) -
                selectionSkewIntegral (gamma j u v) * (1 + Real.exp (-2 * gamma j u v)) := by
            calc
              ((1 + Real.log N - selectionSkewIntegral (gamma j u v)) *
                  Real.exp (2 * gamma j u v) -
                  (1 + Real.log N + selectionSkewIntegral (gamma j u v))) *
                  Real.exp (-2 * gamma j u v)
                  = (1 + Real.log N - selectionSkewIntegral (gamma j u v)) *
                      (Real.exp (2 * gamma j u v) * Real.exp (-2 * gamma j u v)) -
                      (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
                        Real.exp (-2 * gamma j u v) := by ring
              _ = (1 + Real.log N - selectionSkewIntegral (gamma j u v)) * 1 -
                    (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
                      Real.exp (-2 * gamma j u v) := by rw [hexp_inv]
              _ = (1 - Real.exp (-2 * gamma j u v)) * (1 + Real.log N) -
                    selectionSkewIntegral (gamma j u v) * (1 + Real.exp (-2 * gamma j u v)) := by
                  ring
          have hnn : 0 ≤ (1 + Real.log N - selectionSkewIntegral (gamma j u v)) *
              Real.exp (2 * gamma j u v) -
              (1 + Real.log N + selectionSkewIntegral (gamma j u v)) :=
            nonneg_of_mul_nonneg_left (by linarith) (Real.exp_pos _)
          linarith
        have hrewrite :
            (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
              (1 + Real.log N + -selectionSkewIntegral (gamma j u v)) =
            (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
              ((1 + Real.log N - selectionSkewIntegral (gamma j u v)) *
                Real.exp (2 * gamma j u v)) := by
          have h1 : 2 * eta j v * theta v u = 2 * (eta j v * theta v u) := by ring
          rw [h1, hηv]; ring
        rw [hrewrite]
        exact mul_le_mul_of_nonneg_left hcore
          (div_nonneg (mul_nonneg (mul_nonneg zero_le_two ((hdb j).1 u)) (htheta u v))
            (mul_nonneg hLpos.le hOmega_pos_j.le))
      · have hnot : ¬(-gamma j u v < 0) := by linarith
        simp [hg, hnot]
    have hstep_lt :
        (2 * eta j₀ u₀ * theta u₀ v₀ / ((L : ℝ) * siteApproxNorm theta gamma eta N j₀)) *
          (1 + Real.log N + selectionSkewIntegral (gamma j₀ u₀ v₀)) *
          (if 0 < gamma j₀ u₀ v₀ then 1 else 0) <
        (2 * eta j₀ v₀ * theta v₀ u₀ / ((L : ℝ) * siteApproxNorm theta gamma eta N j₀)) *
          (1 + Real.log N + selectionSkewIntegral (gamma j₀ v₀ u₀)) *
          (if gamma j₀ v₀ u₀ < 0 then 1 else 0) := by
      have huv₀ : u₀ ≠ v₀ := (Finset.ne_of_mem_erase hv₀).symm
      have hg₀ : 0 < gamma j₀ u₀ v₀ := by
        by_contra hle
        simp [hle] at hterm_pos
      have hneg₀ : -gamma j₀ u₀ v₀ < 0 := by linarith
      have hγ : gamma j₀ v₀ u₀ = -gamma j₀ u₀ v₀ := hanti j₀ v₀ u₀
      have hηv := reverse_theta_mul_eq hL hanti hdb j₀ huv₀
      simp only [hg₀, ↓reduceIte, mul_one] at hterm_pos ⊢
      rw [hγ, selectionSkewIntegral_neg]
      simp only [hneg₀, ↓reduceIte, mul_one]
      have hK := selectionSkewIntegral_lt_tanh_mul_one_add_log hg₀ (by
        have h := hgammaC j₀ u₀ v₀ huv₀; rwa [abs_of_pos hg₀] at h) hN2 hN4C
      have hden_pos : 0 < 1 + Real.exp (-2 * gamma j₀ u₀ v₀) := by positivity
      have hexp_inv : Real.exp (2 * gamma j₀ u₀ v₀) * Real.exp (-2 * gamma j₀ u₀ v₀) = 1 := by
        rw [← Real.exp_add]; simp
      have hclear :
          selectionSkewIntegral (gamma j₀ u₀ v₀) * (1 + Real.exp (-2 * gamma j₀ u₀ v₀)) <
          (1 - Real.exp (-2 * gamma j₀ u₀ v₀)) * (1 + Real.log N) := by
        have h1 := mul_lt_mul_of_pos_right hK hden_pos
        have h2 : ((1 - Real.exp (-2 * gamma j₀ u₀ v₀)) / (1 + Real.exp (-2 * gamma j₀ u₀ v₀))) *
            (1 + Real.log N) * (1 + Real.exp (-2 * gamma j₀ u₀ v₀)) =
            (1 - Real.exp (-2 * gamma j₀ u₀ v₀)) * (1 + Real.log N) := by
          field_simp [hden_pos.ne']
        linarith
      have hstrict_core :
          1 + Real.log N + selectionSkewIntegral (gamma j₀ u₀ v₀) <
            (1 + Real.log N - selectionSkewIntegral (gamma j₀ u₀ v₀)) *
              Real.exp (2 * gamma j₀ u₀ v₀) := by
        have hmul :
            ((1 + Real.log N - selectionSkewIntegral (gamma j₀ u₀ v₀)) *
              Real.exp (2 * gamma j₀ u₀ v₀) -
              (1 + Real.log N + selectionSkewIntegral (gamma j₀ u₀ v₀))) *
              Real.exp (-2 * gamma j₀ u₀ v₀) =
            (1 - Real.exp (-2 * gamma j₀ u₀ v₀)) * (1 + Real.log N) -
              selectionSkewIntegral (gamma j₀ u₀ v₀) * (1 + Real.exp (-2 * gamma j₀ u₀ v₀)) := by
          calc
            ((1 + Real.log N - selectionSkewIntegral (gamma j₀ u₀ v₀)) *
                Real.exp (2 * gamma j₀ u₀ v₀) -
                (1 + Real.log N + selectionSkewIntegral (gamma j₀ u₀ v₀))) *
                Real.exp (-2 * gamma j₀ u₀ v₀)
                = (1 + Real.log N - selectionSkewIntegral (gamma j₀ u₀ v₀)) *
                    (Real.exp (2 * gamma j₀ u₀ v₀) * Real.exp (-2 * gamma j₀ u₀ v₀)) -
                    (1 + Real.log N + selectionSkewIntegral (gamma j₀ u₀ v₀)) *
                      Real.exp (-2 * gamma j₀ u₀ v₀) := by ring
            _ = (1 + Real.log N - selectionSkewIntegral (gamma j₀ u₀ v₀)) * 1 -
                  (1 + Real.log N + selectionSkewIntegral (gamma j₀ u₀ v₀)) *
                    Real.exp (-2 * gamma j₀ u₀ v₀) := by rw [hexp_inv]
            _ = (1 - Real.exp (-2 * gamma j₀ u₀ v₀)) * (1 + Real.log N) -
                  selectionSkewIntegral (gamma j₀ u₀ v₀) *
                    (1 + Real.exp (-2 * gamma j₀ u₀ v₀)) := by ring
        have hpos : 0 < (1 + Real.log N - selectionSkewIntegral (gamma j₀ u₀ v₀)) *
            Real.exp (2 * gamma j₀ u₀ v₀) -
            (1 + Real.log N + selectionSkewIntegral (gamma j₀ u₀ v₀)) :=
          pos_of_mul_pos_left (by linarith) (Real.exp_pos _).le
        linarith
      have hc_pos :
          0 < 2 * eta j₀ u₀ * theta u₀ v₀ / ((L : ℝ) * siteApproxNorm theta gamma eta N j₀) := by
        by_contra hle
        push Not at hle
        have hpos_fac :
            0 ≤ 1 + Real.log N + selectionSkewIntegral (gamma j₀ u₀ v₀) :=
          (one_add_log_add_selectionSkewIntegral_pos_of_abs_le
            (hgammaC j₀ u₀ v₀ huv₀) hN2 hN4C).le
        nlinarith
      have hrewrite :
          (2 * eta j₀ v₀ * theta v₀ u₀ / ((L : ℝ) * siteApproxNorm theta gamma eta N j₀)) *
            (1 + Real.log N + -selectionSkewIntegral (gamma j₀ u₀ v₀)) =
          (2 * eta j₀ u₀ * theta u₀ v₀ / ((L : ℝ) * siteApproxNorm theta gamma eta N j₀)) *
            ((1 + Real.log N - selectionSkewIntegral (gamma j₀ u₀ v₀)) *
              Real.exp (2 * gamma j₀ u₀ v₀)) := by
        have h1 : 2 * eta j₀ v₀ * theta v₀ u₀ = 2 * (eta j₀ v₀ * theta v₀ u₀) := by ring
        rw [h1, hηv]; ring
      rw [hrewrite]
      exact mul_lt_mul_of_pos_left hstrict_core hc_pos
    have hstrict_neg :
        (∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
            (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
            (if 0 < gamma j u v then 1 else 0)) <
        ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
            (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
            (if gamma j u v < 0 then 1 else 0) := by
      have hswap :
          (∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            (2 * eta j v * theta v u / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
              (1 + Real.log N + selectionSkewIntegral (gamma j v u)) *
              (if gamma j v u < 0 then (1 : ℝ) else 0)) =
          ∑ j : Fin L, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            (2 * eta j u * theta u v / ((L : ℝ) * siteApproxNorm theta gamma eta N j)) *
              (1 + Real.log N + selectionSkewIntegral (gamma j u v)) *
              (if gamma j u v < 0 then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_comm
      rw [← hswap]
      refine Finset.sum_lt_sum (fun j _ ↦ Finset.sum_le_sum fun u _ ↦
        Finset.sum_le_sum fun v hv ↦ hstep_le j u v hv) ?_
      refine ⟨j₀, Finset.mem_univ j₀, Finset.sum_lt_sum (fun u _ ↦
        Finset.sum_le_sum fun v hv ↦ hstep_le j₀ u v hv) ?_⟩
      refine ⟨u₀, Finset.mem_univ u₀, Finset.sum_lt_sum (fun v hv ↦ hstep_le j₀ u₀ v hv) ?_⟩
      exact ⟨v₀, hv₀, hstep_lt⟩
    have hlt_cdf : 1 - pdfeCdf theta gamma eta N 0 < pdfeCdf theta gamma eta N 0 := by
      have hmul := mul_lt_mul_of_pos_left hstrict_neg
        (mul_pos (inv_pos.mpr htot_pos) (one_div_pos.mpr hLpos))
      rw [← hpos_part] at hmul
      exact hmul.trans_le hneg_part_le
    linarith

end DistributionOfFitnessEffects

section FourNucleotideWitness

/-- Symmetric positive mutation rate matrix on four nucleotides `Fin 4` (`0 = A`, `1 = C`,
`2 = G`, `3 = T`) with distinct transition/transversion rates $\theta_{uv} > 0$ ($u \ne v$). -/
def fourNucleotideMutation (u v : Fin 4) : ℝ :=
  if u = v then 0 else if (u.1 + v.1) % 2 = 0 then 2 else 1

/-- Fitness landscape across two loci (`L = 2`) on four nucleotides `Fin 4`, modeling weak/strong
base preference (`F_0 = (0, 1, 1, 0)`) at locus 0 and heterogeneous fitness at locus 1. -/
noncomputable def fourNucleotideFitness (j : Fin 2) (u : Fin 4) : ℝ :=
  if j = 0 then (if u = 1 ∨ u = 2 then 1 else 0)
  else (u.1 : ℝ) / 4

/-- Concrete non-degenerate intended-domain witness (`Fin 4` nucleotides, `L = 2` loci, `N = 100`,
$C = 1$): verifies joint consistency of irreducibility and reversibility of the mutation graph,
anti-symmetry of fitness-induced selection, existence and positivity of both scaled and finite-$x$
boundary detailed-balance measures $\eta$ and $\eta^x$, total stationary mass $1$, the large-$N$
regimes $|\gamma_{uv}^j| \le 1$, $N \ge \max(2, 4C^2)$, $\omega_{\gamma_{uv}^j} \le N$, and
$1 \le \Omega_N^j$, and strict positivity of $\widehat{\theta}_{\mathrm{eff}}$ and
$\widetilde{H}_{\mathrm{pdfe}}(\infty)$. -/
theorem fourNucleotide_joint_witness :
    let theta := fourNucleotideMutation
    let gamma : Fin 2 → Fin 4 → Fin 4 → ℝ := fun j ↦ fitnessSelection (fourNucleotideFitness j)
    let eta : Fin 2 → Fin 4 → ℝ := fun j u ↦
      Real.exp (2 * fourNucleotideFitness j u) /
        ∑ w : Fin 4, Real.exp (2 * fourNucleotideFitness j w)
    IsIrreducibleReversibleMutation theta ∧
      (mutationSimpleGraph theta (fun u v _ ↦ by
        simp [theta, fourNucleotideMutation, eq_comm, Nat.add_comm])).Connected ∧
      (∀ j, IsAntisymmetricSelection (gamma j)) ∧
      (∀ j, IsScaledBoundaryDetailedBalance (locusMutationRate theta 2) (gamma j) (eta j)) ∧
      (∀ j, ∑ u : Fin 4, eta j u = 1) ∧
      (∀ j u v, u ≠ v → |gamma j u v| ≤ 1) ∧
      ((2 : ℝ) ≤ 100 ∧ 4 * (1 : ℝ) ^ 2 ≤ 100) ∧
      (∀ j u v, u ≠ v → scaledFixationFactor (gamma j u v) ≤ 100) ∧
      (∀ j, 1 ≤ siteApproxNorm theta gamma eta 100 j) ∧
      0 < effectiveMutationRate theta gamma eta 100 ∧
      0 < pdfeTotalMass theta gamma eta 100 ∧
      (∃ etaX : Fin 4 → ℝ,
        IsBoundaryDetailedBalance (locusMutationRate theta 2) (gamma 0) (1 / 100) etaX ∧
          (∀ u, 0 < etaX u)) := by
  intro theta gamma eta
  have htheta_pos : ∀ u v : Fin 4, u ≠ v → 0 < theta u v := by
    intro u v huv
    simp only [theta, fourNucleotideMutation, huv, ↓reduceIte]
    split_ifs <;> norm_num
  have htheta_symm : ∀ u v : Fin 4, theta u v = theta v u := by
    intro u v
    by_cases huv : u = v
    · subst huv; rfl
    · simp [theta, fourNucleotideMutation, huv, Ne.symm huv, Nat.add_comm]
  have hirr : IsIrreducibleReversibleMutation theta := by
    refine ⟨fun u ↦ by simp [theta, fourNucleotideMutation],
      fun u v ↦ by
        by_cases huv : u = v
        · subst huv; simp [theta, fourNucleotideMutation]
        · exact (htheta_pos u v huv).le,
      fun u ↦ ?_,
      fun u v huv ↦ ⟨fun _ ↦ htheta_pos v u huv.symm, fun _ ↦ htheta_pos u v huv⟩,
      fun u v ↦ ?_⟩
    · have hv : ∃ v : Fin 4, u ≠ v := ⟨⟨(u.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩, by
        fin_cases u <;> decide⟩
      obtain ⟨v, huv⟩ := hv
      rw [totalMutationRate_def]
      exact Finset.sum_pos' (fun w _ ↦ by
        by_cases huw : u = w
        · subst huw; simp [theta, fourNucleotideMutation]
        · exact (htheta_pos u w huw).le)
        ⟨v, Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩, htheta_pos u v huv⟩
    · by_cases huv : u = v
      · subst huv; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨huv, htheta_pos u v huv⟩
  have hlam_symm : ∀ u v : Fin 4, locusMutationRate theta 2 u v = locusMutationRate theta 2 v u :=
    fun u v ↦ by rw [locusMutationRate_def, locusMutationRate_def, htheta_symm u v]
  have hdb : ∀ j : Fin 2,
      IsScaledBoundaryDetailedBalance (locusMutationRate theta 2) (gamma j) (eta j) :=
    fun j ↦ IsScaledBoundaryDetailedBalance.exists_of_fitnessLandscape hlam_symm
      (fourNucleotideFitness j)
  have hsum : ∀ j : Fin 2, ∑ u : Fin 4, eta j u = 1 := fun j ↦ (hdb j).2.1
  have hF_bounds : ∀ j : Fin 2, ∀ w : Fin 4,
      0 ≤ fourNucleotideFitness j w ∧ fourNucleotideFitness j w ≤ 1 := by
    intro j w
    fin_cases j <;> fin_cases w <;> simp [fourNucleotideFitness] <;> norm_num
  have hg_le : ∀ j : Fin 2, ∀ u v : Fin 4, u ≠ v → |gamma j u v| ≤ 1 := by
    intro j u v _
    rw [show gamma j u v = fourNucleotideFitness j v - fourNucleotideFitness j u from
      fitnessSelection_def _ _ _]
    have hu := hF_bounds j u
    have hv := hF_bounds j v
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have h_omega_exp : ∀ {g : ℝ}, 0 ≤ g → scaledFixationFactor g ≤ Real.exp (2 * g) := by
    intro g hg
    rcases eq_or_lt_of_le hg with rfl | hgpos
    · simp
    · rw [scaledFixationFactor_of_ne_zero hgpos.ne']
      have hden_pos : 0 < 1 - Real.exp (-2 * g) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      rw [div_le_iff₀ hden_pos]
      have hexp_mul : Real.exp (2 * g) * (1 - Real.exp (-2 * g)) = Real.exp (2 * g) - 1 := by
        rw [mul_sub, mul_one, ← Real.exp_add]; simp
      rw [hexp_mul]
      linarith [Real.add_one_le_exp (2 * g)]
  have h_omega_le : ∀ j : Fin 2, ∀ u v : Fin 4,
      u ≠ v → scaledFixationFactor (gamma j u v) ≤ 100 := by
    intro j u v huv
    have hg1 := hg_le j u v huv
    rcases le_total 0 (gamma j u v) with hg0 | hg0
    · have h1 : scaledFixationFactor (gamma j u v) ≤ Real.exp 2 :=
        (h_omega_exp hg0).trans (Real.exp_le_exp.mpr (by linarith [abs_of_nonneg hg0]))
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have hexp1 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos 1]
    · have hneg := scaledFixationFactor_neg (-gamma j u v)
      rw [neg_neg, show -2 * -gamma j u v = 2 * gamma j u v by ring] at hneg
      have h1 := h_omega_exp (neg_nonneg.mpr hg0)
      have hexp_inv : Real.exp (2 * gamma j u v) * Real.exp (2 * -gamma j u v) = 1 := by
        rw [← Real.exp_add]; simp
      have h2 : Real.exp (2 * gamma j u v) * scaledFixationFactor (-gamma j u v) ≤ 1 := by
        calc Real.exp (2 * gamma j u v) * scaledFixationFactor (-gamma j u v)
            ≤ Real.exp (2 * gamma j u v) * Real.exp (2 * -gamma j u v) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = 1 := hexp_inv
      linarith
  have hOmega_ge1 : ∀ j : Fin 2, 1 ≤ siteApproxNorm theta gamma eta 100 j :=
    one_le_siteApproxNorm_of_abs_le_and_four_sq_le (by decide) hirr.nonneg hdb
      (by norm_num) (by norm_num) hg_le
  have heff_pos : 0 < effectiveMutationRate theta gamma eta 100 := by
    rw [effectiveMutationRate_eq_avg]
    refine mul_pos (by norm_num) (Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty)
    refine div_pos ?_ (by linarith [hOmega_ge1 j])
    rw [siteBoundaryMutationRate_def]
    simp_rw [totalLocusMutationRate_def]
    have hZ : 0 < ∑ w : Fin 4, Real.exp (2 * fourNucleotideFitness j w) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    refine Finset.sum_pos (fun u _ ↦ ?_) Finset.univ_nonempty
    refine mul_pos (div_pos (Real.exp_pos _) hZ) ?_
    have hv : ∃ v : Fin 4, u ≠ v := ⟨⟨(u.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩, by
      fin_cases u <;> decide⟩
    obtain ⟨v, huv⟩ := hv
    exact Finset.sum_pos' (fun w _ ↦ by
      by_cases huw : u = w
      · subst huw; simp [theta, fourNucleotideMutation]
      · exact (htheta_pos u w huw).le)
      ⟨v, Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩, htheta_pos u v huv⟩
  have hOmega_gt1 : ∀ j : Fin 2, 1 < siteApproxNorm theta gamma eta 100 j := by
    intro j
    rw [siteApproxNorm_def, approxNorm_def]
    simp_rw [locusMutationRate_def]
    have hterm_pos : ∀ u : Fin 4, ∀ v ∈ Finset.univ.erase u,
        0 < eta j u * (theta u v / (2 : ℕ)) *
          (1 + Real.log 100 + selectionSkewIntegral (gamma j u v)) := by
      intro u v hv
      have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
      have heta_pos : 0 < eta j u := div_pos (Real.exp_pos _)
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
      have hfac_pos := one_add_log_add_selectionSkewIntegral_pos_of_abs_le (N := 100)
        (hg_le j u v huv) (by norm_num) (by norm_num)
      exact mul_pos (mul_pos heta_pos (div_pos (htheta_pos u v huv) zero_lt_two)) hfac_pos
    have hsum_pos : 0 < ∑ u : Fin 4, ∑ v ∈ Finset.univ.erase u,
        eta j u * (theta u v / (2 : ℕ)) *
          (1 + Real.log 100 + selectionSkewIntegral (gamma j u v)) := by
      refine Finset.sum_pos (fun u _ ↦ Finset.sum_pos (fun v hv ↦ hterm_pos u v hv) ?_)
        Finset.univ_nonempty
      have hv : ∃ v : Fin 4, v ≠ u := ⟨⟨(u.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩, by
        fin_cases u <;> decide⟩
      obtain ⟨v, hvu⟩ := hv
      exact ⟨v, Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩⟩
    linarith
  have hpdfe_pos : 0 < pdfeTotalMass theta gamma eta 100 := by
    unfold pdfeTotalMass
    rw [expectedPolymorphicSites_def]
    refine mul_pos (by norm_num) (Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty)
    exact div_pos (sub_pos.mpr (hOmega_gt1 j)) (by linarith [hOmega_ge1 j])
  have hirr_locus : IsIrreducibleReversibleMutation (locusMutationRate theta 2) := by
    have h2pos : (0 : ℝ) < (2 : ℕ) := by norm_num
    refine ⟨fun u ↦ by rw [locusMutationRate_def, hirr.diag_zero u, zero_div],
      fun u v ↦ by rw [locusMutationRate_def]; exact div_nonneg (hirr.nonneg u v) h2pos.le,
      fun u ↦ ?_,
      fun u v huv ↦ ?_,
      fun u v ↦ by
        by_cases huv : u = v
        · subst huv; exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single
            ⟨huv, by rw [locusMutationRate_def]; exact div_pos (htheta_pos u v huv) h2pos⟩⟩
    · rw [totalMutationRate_def]
      simp_rw [locusMutationRate_def, ← Finset.sum_div]
      exact div_pos (by simpa [totalMutationRate_def] using hirr.essential u) h2pos
    · rw [locusMutationRate_def, locusMutationRate_def,
        div_pos_iff_of_pos_right h2pos, div_pos_iff_of_pos_right h2pos]
      exact hirr.reversible u v huv
  have hx100 : (1 / 100 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdbX : IsBoundaryDetailedBalance (locusMutationRate theta 2) (gamma 0) (1 / 100)
      (fun u ↦ Real.exp (2 * fourNucleotideFitness 0 u * (1 - 1 / 100)) /
        ∑ w : Fin 4, Real.exp (2 * fourNucleotideFitness 0 w * (1 - 1 / 100))) :=
    IsBoundaryDetailedBalance.exists_of_fitnessLandscape hlam_symm
      (fourNucleotideFitness 0) hx100
  have hetaX_pos : ∀ u : Fin 4, 0 <
      Real.exp (2 * fourNucleotideFitness 0 u * (1 - 1 / 100)) /
        ∑ w : Fin 4, Real.exp (2 * fourNucleotideFitness 0 w * (1 - 1 / 100)) :=
    hdbX.pos_of_irreducible hirr_locus hx100
  exact ⟨hirr, hirr.connected_mutationSimpleGraph,
    fun j ↦ isAntisymmetricSelection_fitnessSelection (fourNucleotideFitness j),
    hdb, hsum, hg_le, ⟨by norm_num, by norm_num⟩, h_omega_le, hOmega_ge1, heff_pos,
    hpdfe_pos, ⟨_, hdbX, hetaX_pos⟩⟩

end FourNucleotideWitness

end Papers.arxiv_2302_07542
