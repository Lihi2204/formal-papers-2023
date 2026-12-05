module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Li, Tianjiao Feng, Xiudeng Zheng,
   Sabin Lessard, Yi Tao, "Noise-induced stochastic Nash equilibrium", arXiv:2310.16501 (v1),
   https://arxiv.org/abs/2310.16501v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16501.StrongEquilibrium

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stochastic Nash Equilibrium: Case 2 Existence and Bifurcation Theorems

Existence of strong stochastic Nash equilibria (strong SNE) and stochastically evolutionarily
stable strategies (SES) across all regimes of Case 2 in `arXiv:2310.16501v1`:
- Case 2(i): unconditional existence when no weak SNE exists (`exists_isStrongSNE_of_no_weakSNE`);
- Case 2(ii) with $D > 0$: existence on each side of an interior weak SNE and at boundary weak
  SNE (`exists_isStrongSNE_left_of_D_pos`, `exists_isStrongSNE_right_of_D_pos`,
  `exists_two_isStrongSNE_of_D_pos`, `exists_one_isStrongSNE_of_D_pos_boundary`);
- Case 2(ii) with $D = 0$: third-order bifurcation existence under $G > 0$ or $H < 0$
  (`exists_isStrongSNE_of_D_zero_left`, `exists_isStrongSNE_of_D_zero_right`);
- Unconditional existence of at least one SNE (`exists_isSNE`).
-/

namespace Papers.arxiv_2310_16501

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

public section

section ExistenceTheorems

variable {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
  {A : Ω → PayoffMatrix2} {lo hi : ℝ}

/-- Case 2(i): If $\mathbb{P}((\mathbf{A}\mathbf{v})_1 = (\mathbf{A}\mathbf{v})_2) < 1$ for
all $v \in [0, 1]$, then there exists at least one strong SNE $x^* \in [0, 1]$ (which is
necessarily SES). -/
theorem exists_isStrongSNE_of_no_weakSNE (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi)
    (hprob : ∀ v ∈ Set.Icc (0 : ℝ) 1, ℙ {ω | strategyDiff (A ω) v = 0} < 1) :
    ∃ xStar ∈ Set.Icc (0 : ℝ) 1, IsStrongSNE ℙ A xStar ∧ IsSES ℙ A xStar := by
  have hcont : ContinuousOn (fun v ↦ bestReplyPhi ℙ A v - v) (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_bestReplyPhi_of_ne ℙ hAm hAb Set.Subset.rfl hprob).sub continuousOn_id
  have h0 : 0 ≤ bestReplyPhi ℙ A 0 - 0 := by
    have hp := bestReplyPhi_mem_Icc ℙ hAm hAb ⟨le_rfl, zero_le_one⟩ (hprob 0 ⟨le_rfl, zero_le_one⟩)
    linarith [hp.1]
  have h1 : bestReplyPhi ℙ A 1 - 1 ≤ 0 := by
    have hp := bestReplyPhi_mem_Icc ℙ hAm hAb ⟨zero_le_one, le_rfl⟩ (hprob 1 ⟨zero_le_one, le_rfl⟩)
    linarith [hp.2]
  have hmem : (0 : ℝ) ∈ Set.Icc (bestReplyPhi ℙ A 1 - 1) (bestReplyPhi ℙ A 0 - 0) := ⟨h1, h0⟩
  obtain ⟨vStar, hvStar, hroot⟩ :=
    intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont hmem
  have hfix : bestReplyPhi ℙ A vStar = vStar := sub_eq_zero.mp hroot
  have hs : IsStrongSNE ℙ A vStar :=
    (bestReplyPhi_fixed_iff_isStrongSNE ℙ hAm hAb hvStar (hprob vStar hvStar)).mp hfix
  exact ⟨vStar, hvStar, hs, hs.isSES⟩

private lemma dQdu_eq_zero_at_weakSNE (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {u vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) :
    dQdu ℙ A u vHat = 0 := by
  have hae := (prob_strategyDiff_eq_one_iff_ae ℙ hAm vHat).mp
    ((isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hvHat.mem_Icc).mp hvHat)
  rw [dQdu_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with ω hω
  change strategyDiff (A ω) vHat / strategyPayoff (A ω) u vHat = 0
  rw [hω, zero_div]

private lemma dQdu_neg_near_weakSNE_left (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {vHat : ℝ}
    (hvHat : IsWeakSNE ℙ A vHat) (hpos : 0 < vHat) (hD : 0 < stabilityIndexD ℙ A) :
    ∃ ε > 0, ε ≤ vHat ∧ ∀ v ∈ Set.Ioo (vHat - ε) vHat, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      dQdu ℙ A u v < 0 := by
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hderiv : HasDerivAt (fun v ↦ dQdu ℙ A 0 v) (stabilityIndexD ℙ A) vHat := by
    rw [← dFdv_at_weakSNE ℙ hAm hAb hvHat]
    exact hasDerivAt_dQdu_right ℙ hAm hAb h0_icc hvHat.mem_Icc
  have hval0 : dQdu ℙ A 0 vHat = 0 := dQdu_eq_zero_at_weakSNE ℙ hAm hAb hvHat
  have hlim : Filter.Tendsto (fun v ↦ (dQdu ℙ A 0 v - 0) / (v - vHat))
      (nhdsWithin vHat {vHat}ᶜ) (nhds (stabilityIndexD ℙ A)) := by
    have ht := hderiv.tendsto_slope_zero
    have hfn : (fun t ↦ t⁻¹ * (dQdu ℙ A 0 (vHat + t) - dQdu ℙ A 0 vHat)) =
        (fun t ↦ (dQdu ℙ A 0 (vHat + t) - 0) / t) := by
      ext t; rw [hval0]; ring
    rw [← hval0]
    have hcomp : Filter.Tendsto (fun v ↦ slope (fun y ↦ dQdu ℙ A 0 y) vHat v)
        (nhdsWithin vHat {vHat}ᶜ) (nhds (stabilityIndexD ℙ A)) := by
      rw [hasDerivAt_iff_tendsto_slope] at hderiv
      exact hderiv
    refine hcomp.congr fun v ↦ ?_
    simp [slope_def_field, hval0]
  have hev : ∀ᶠ v in nhdsWithin vHat {vHat}ᶜ,
      0 < (dQdu ℙ A 0 v - 0) / (v - vHat) := hlim.eventually (Ioi_mem_nhds hD)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨min (δ / 2) vHat, lt_min (half_pos hδ) hpos, min_le_right _ _, ?_⟩
  intro v hv u hu
  have hdist : dist v vHat < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith [hv.2])]
    linarith [hv.1, min_le_left (δ / 2) vHat]
  have hne : v ≠ vHat := ne_of_lt hv.2
  have hslope : 0 < dQdu ℙ A 0 v / (v - vHat) := by simpa using hball hdist hne
  have hneg0 : dQdu ℙ A 0 v < 0 := by
    have hvneg : v - vHat < 0 := sub_neg.mpr hv.2
    exact (div_pos_iff.mp hslope).elim
      (fun h ↦ absurd hvneg (not_lt.mpr (le_of_lt h.2))) (fun h ↦ h.1)
  have hle : dQdu ℙ A u v ≤ dQdu ℙ A 0 v := by
    by_cases hu0 : u = 0
    · subst hu0; exact le_rfl
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hv_icc : v ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hv.1, min_le_right (δ / 2) vHat], le_trans (le_of_lt hv.2) hvHat.mem_Icc.2⟩
      by_cases hweak : ℙ {ω | strategyDiff (A ω) v = 0} = 1
      · have hwv : IsWeakSNE ℙ A v :=
          (isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hv_icc).mpr hweak
        rw [dQdu_eq_zero_at_weakSNE ℙ hAm hAb hwv, dQdu_eq_zero_at_weakSNE ℙ hAm hAb hwv]
      · exact le_of_lt (strictAntiOn_dQdu ℙ hAm hAb hv_icc
          (lt_of_le_of_ne prob_le_one hweak) h0_icc hu hu_pos)
  linarith

private lemma dQdu_pos_near_weakSNE_right (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {vHat : ℝ}
    (hvHat : IsWeakSNE ℙ A vHat) (hlt1 : vHat < 1) (hD : 0 < stabilityIndexD ℙ A) :
    ∃ ε > 0, vHat + ε ≤ 1 ∧ ∀ v ∈ Set.Ioo vHat (vHat + ε), ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 < dQdu ℙ A u v := by
  have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hderiv : HasDerivAt (fun v ↦ dQdu ℙ A 1 v) (stabilityIndexD ℙ A) vHat := by
    rw [← dFdv_at_weakSNE ℙ hAm hAb hvHat]
    exact hasDerivAt_dQdu_right ℙ hAm hAb h1_icc hvHat.mem_Icc
  have hval0 : dQdu ℙ A 1 vHat = 0 := dQdu_eq_zero_at_weakSNE ℙ hAm hAb hvHat
  have hlim : Filter.Tendsto (fun v ↦ (dQdu ℙ A 1 v - 0) / (v - vHat))
      (nhdsWithin vHat {vHat}ᶜ) (nhds (stabilityIndexD ℙ A)) := by
    have hcomp := (hasDerivAt_iff_tendsto_slope).mp hderiv
    refine hcomp.congr fun v ↦ ?_
    simp [slope_def_field, hval0]
  have hev : ∀ᶠ v in nhdsWithin vHat {vHat}ᶜ,
      0 < (dQdu ℙ A 1 v - 0) / (v - vHat) := hlim.eventually (Ioi_mem_nhds hD)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨min (δ / 2) (1 - vHat), lt_min (half_pos hδ) (sub_pos.mpr hlt1),
    by linarith [min_le_right (δ / 2) (1 - vHat)], ?_⟩
  intro v hv u hu
  have hdist : dist v vHat < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hv.1])]
    linarith [hv.2, min_le_left (δ / 2) (1 - vHat)]
  have hne : v ≠ vHat := ne_of_gt hv.1
  have hslope : 0 < dQdu ℙ A 1 v / (v - vHat) := by simpa using hball hdist hne
  have hpos1 : 0 < dQdu ℙ A 1 v := by
    have hvpos : 0 < v - vHat := sub_pos.mpr hv.1
    exact (div_pos_iff_of_pos_right hvpos).mp hslope
  have hle : dQdu ℙ A 1 v ≤ dQdu ℙ A u v := by
    by_cases hu1 : u = 1
    · subst hu1; exact le_rfl
    · have hu_lt1 : u < 1 := lt_of_le_of_ne hu.2 hu1
      have hv_icc : v ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans hvHat.mem_Icc.1 (le_of_lt hv.1),
          by linarith [hv.2, min_le_right (δ / 2) (1 - vHat)]⟩
      by_cases hweak : ℙ {ω | strategyDiff (A ω) v = 0} = 1
      · have hwv : IsWeakSNE ℙ A v :=
          (isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hv_icc).mpr hweak
        rw [dQdu_eq_zero_at_weakSNE ℙ hAm hAb hwv, dQdu_eq_zero_at_weakSNE ℙ hAm hAb hwv]
      · exact le_of_lt (strictAntiOn_dQdu ℙ hAm hAb hv_icc
          (lt_of_le_of_ne prob_le_one hweak) hu h1_icc hu_lt1)
  linarith

private lemma prob_lt_one_of_ne_weakSNE (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi)
    (hnondeg : ℙ {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} < 1)
    {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hne : v ≠ vHat) :
    ℙ {ω | strategyDiff (A ω) v = 0} < 1 := by
  by_contra hge
  have hp1 : ℙ {ω | strategyDiff (A ω) v = 0} = 1 := le_antisymm prob_le_one (not_lt.mp hge)
  have hw : IsWeakSNE ℙ A v :=
    (isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hv).mpr hp1
  exact hne (weakSNE_unique ℙ hAm hAb hnondeg hw hvHat)

/-- Case 2(ii), $D > 0$, $\hat{v} > 0$: existence of a strong SNE $v^*_1 \in [0, \hat{v})$. -/
theorem exists_isStrongSNE_left_of_D_pos (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi)
    (hnondeg : ℙ {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} < 1)
    {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) (hpos : 0 < vHat)
    (hD : 0 < stabilityIndexD ℙ A) :
    ∃ vStar ∈ Set.Ico (0 : ℝ) vHat, IsStrongSNE ℙ A vStar ∧ IsSES ℙ A vStar := by
  obtain ⟨ε, hε, hεv, hneg⟩ := dQdu_neg_near_weakSNE_left ℙ hAm hAb hvHat hpos hD
  set v₁ := vHat - ε / 2
  have hv₁_mem : v₁ ∈ Set.Ioo (vHat - ε) vHat := ⟨by dsimp [v₁]; linarith, by dsimp [v₁]; linarith⟩
  have hv₁_pos : 0 < v₁ := by dsimp [v₁]; linarith
  have hv₁_icc : v₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_of_lt hv₁_pos, le_trans (le_of_lt hv₁_mem.2) hvHat.mem_Icc.2⟩
  have hprob₁ : ℙ {ω | strategyDiff (A ω) v₁ = 0} < 1 :=
    prob_lt_one_of_ne_weakSNE ℙ hAm hAb hnondeg hvHat hv₁_icc (ne_of_lt hv₁_mem.2)
  have hphi₁ : bestReplyPhi ℙ A v₁ = 0 :=
    (bestReplyPhi_eq_zero_iff ℙ hAm hAb hv₁_icc hprob₁).mpr
      (le_of_lt (hneg v₁ hv₁_mem 0 ⟨le_rfl, zero_le_one⟩))
  have hS : Set.Icc (0 : ℝ) v₁ ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc_right hv₁_icc.2
  have hprobS : ∀ v ∈ Set.Icc (0 : ℝ) v₁, ℙ {ω | strategyDiff (A ω) v = 0} < 1 := by
    intro v hv
    exact prob_lt_one_of_ne_weakSNE ℙ hAm hAb hnondeg hvHat (hS hv) (by linarith [hv.2, hv₁_mem.2])
  have hcont : ContinuousOn (fun v ↦ bestReplyPhi ℙ A v - v) (Set.Icc (0 : ℝ) v₁) :=
    (continuousOn_bestReplyPhi_of_ne ℙ hAm hAb hS hprobS).sub continuousOn_id
  have h0 : 0 ≤ bestReplyPhi ℙ A 0 - 0 := by
    have hp := bestReplyPhi_mem_Icc ℙ hAm hAb ⟨le_rfl, zero_le_one⟩
      (hprobS 0 ⟨le_rfl, le_of_lt hv₁_pos⟩)
    linarith [hp.1]
  have h1 : bestReplyPhi ℙ A v₁ - v₁ ≤ 0 := by linarith
  obtain ⟨vStar, hvStar, hroot⟩ :=
    intermediate_value_Icc' (le_of_lt hv₁_pos) hcont ⟨h1, h0⟩
  have hvStar_icc : vStar ∈ Set.Icc (0 : ℝ) 1 := hS hvStar
  have hfix : bestReplyPhi ℙ A vStar = vStar := sub_eq_zero.mp hroot
  have hs : IsStrongSNE ℙ A vStar :=
    (bestReplyPhi_fixed_iff_isStrongSNE ℙ hAm hAb hvStar_icc (hprobS vStar hvStar)).mp hfix
  exact ⟨vStar, ⟨hvStar.1, lt_of_le_of_lt hvStar.2 hv₁_mem.2⟩, hs, hs.isSES⟩

/-- Case 2(ii), $D > 0$, $\hat{v} < 1$: existence of a strong SNE $v^*_2 \in (\hat{v}, 1]$. -/
theorem exists_isStrongSNE_right_of_D_pos (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi)
    (hnondeg : ℙ {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} < 1)
    {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) (hlt1 : vHat < 1)
    (hD : 0 < stabilityIndexD ℙ A) :
    ∃ vStar ∈ Set.Ioc vHat 1, IsStrongSNE ℙ A vStar ∧ IsSES ℙ A vStar := by
  obtain ⟨ε, hε, hε1, hposd⟩ := dQdu_pos_near_weakSNE_right ℙ hAm hAb hvHat hlt1 hD
  set v₂ := vHat + ε / 2
  have hv₂_mem : v₂ ∈ Set.Ioo vHat (vHat + ε) := ⟨by dsimp [v₂]; linarith, by dsimp [v₂]; linarith⟩
  have hv₂_lt1 : v₂ < 1 := by dsimp [v₂]; linarith
  have hv₂_icc : v₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans hvHat.mem_Icc.1 (le_of_lt hv₂_mem.1), le_of_lt hv₂_lt1⟩
  have hprob₂ : ℙ {ω | strategyDiff (A ω) v₂ = 0} < 1 :=
    prob_lt_one_of_ne_weakSNE ℙ hAm hAb hnondeg hvHat hv₂_icc (ne_of_gt hv₂_mem.1)
  have hphi₂ : bestReplyPhi ℙ A v₂ = 1 :=
    (bestReplyPhi_eq_one_iff ℙ hAm hAb hv₂_icc hprob₂).mpr
      (le_of_lt (hposd v₂ hv₂_mem 1 ⟨zero_le_one, le_rfl⟩))
  have hS : Set.Icc v₂ 1 ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc_left hv₂_icc.1
  have hprobS : ∀ v ∈ Set.Icc v₂ 1, ℙ {ω | strategyDiff (A ω) v = 0} < 1 := by
    intro v hv
    exact prob_lt_one_of_ne_weakSNE ℙ hAm hAb hnondeg hvHat (hS hv) (by linarith [hv.1, hv₂_mem.1])
  have hcont : ContinuousOn (fun v ↦ bestReplyPhi ℙ A v - v) (Set.Icc v₂ 1) :=
    (continuousOn_bestReplyPhi_of_ne ℙ hAm hAb hS hprobS).sub continuousOn_id
  have h0 : 0 ≤ bestReplyPhi ℙ A v₂ - v₂ := by linarith
  have h1 : bestReplyPhi ℙ A 1 - 1 ≤ 0 := by
    have hp := bestReplyPhi_mem_Icc ℙ hAm hAb ⟨zero_le_one, le_rfl⟩
      (hprobS 1 ⟨le_of_lt hv₂_lt1, le_rfl⟩)
    linarith [hp.2]
  obtain ⟨vStar, hvStar, hroot⟩ :=
    intermediate_value_Icc' (le_of_lt hv₂_lt1) hcont ⟨h1, h0⟩
  have hvStar_icc : vStar ∈ Set.Icc (0 : ℝ) 1 := hS hvStar
  have hfix : bestReplyPhi ℙ A vStar = vStar := sub_eq_zero.mp hroot
  have hs : IsStrongSNE ℙ A vStar :=
    (bestReplyPhi_fixed_iff_isStrongSNE ℙ hAm hAb hvStar_icc (hprobS vStar hvStar)).mp hfix
  exact ⟨vStar, ⟨lt_of_lt_of_le hv₂_mem.1 hvStar.1, hvStar.2⟩, hs, hs.isSES⟩

/-- Case 2(ii), $D > 0$, $\hat{v} \in (0, 1)$: coexistence of the non-SES weak SNE $\hat{v}$
with at least two strong SNE $v^*_1 < \hat{v} < v^*_2$ (which are both SES). -/
theorem exists_two_isStrongSNE_of_D_pos (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi)
    (hnondeg : ℙ {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} < 1)
    {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) (hvHat_int : vHat ∈ Set.Ioo (0 : ℝ) 1)
    (hD : 0 < stabilityIndexD ℙ A) :
    ¬ IsSES ℙ A vHat ∧
      ∃ v₁ ∈ Set.Ico (0 : ℝ) vHat, ∃ v₂ ∈ Set.Ioc vHat 1,
        v₁ < vHat ∧ vHat < v₂ ∧
        IsStrongSNE ℙ A v₁ ∧ IsSES ℙ A v₁ ∧
        IsStrongSNE ℙ A v₂ ∧ IsSES ℙ A v₂ := by
  have hnses : ¬ IsSES ℙ A vHat := by
    rw [isSES_of_isWeakSNE_iff_D_neg ℙ hAm hAb hvHat]
    linarith
  obtain ⟨v₁, hv₁, hs₁, hses₁⟩ :=
    exists_isStrongSNE_left_of_D_pos ℙ hAm hAb hnondeg hvHat hvHat_int.1 hD
  obtain ⟨v₂, hv₂, hs₂, hses₂⟩ :=
    exists_isStrongSNE_right_of_D_pos ℙ hAm hAb hnondeg hvHat hvHat_int.2 hD
  exact ⟨hnses, v₁, hv₁, v₂, hv₂, hv₁.2, hv₂.1, hs₁, hses₁, hs₂, hses₂⟩

/-- Case 2(ii), $D > 0$, $\hat{v} \in \{0, 1\}$: existence of at least one strong SNE distinct
from $\hat{v}$. -/
theorem exists_one_isStrongSNE_of_D_pos_boundary (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi)
    (hnondeg : ℙ {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} < 1)
    {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) (hbnd : vHat = 0 ∨ vHat = 1)
    (hD : 0 < stabilityIndexD ℙ A) :
    ¬ IsSES ℙ A vHat ∧
      ∃ vStar ∈ Set.Icc (0 : ℝ) 1, vStar ≠ vHat ∧ IsStrongSNE ℙ A vStar ∧ IsSES ℙ A vStar := by
  have hnses : ¬ IsSES ℙ A vHat := by
    rw [isSES_of_isWeakSNE_iff_D_neg ℙ hAm hAb hvHat]
    linarith
  refine ⟨hnses, ?_⟩
  rcases hbnd with rfl | rfl
  · obtain ⟨vStar, hvStar, hs, hses⟩ :=
      exists_isStrongSNE_right_of_D_pos ℙ hAm hAb hnondeg hvHat zero_lt_one hD
    exact ⟨vStar, ⟨le_of_lt hvStar.1, hvStar.2⟩, ne_of_gt hvStar.1, hs, hses⟩
  · obtain ⟨vStar, hvStar, hs, hses⟩ :=
      exists_isStrongSNE_left_of_D_pos ℙ hAm hAb hnondeg hvHat zero_lt_one hD
    exact ⟨vStar, ⟨hvStar.1, le_of_lt hvStar.2⟩, ne_of_lt hvStar.2, hs, hses⟩

private lemma second_order_sign_near_weakSNE (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi)
    {vHat u : ℝ} (hvHat : IsWeakSNE ℙ A vHat) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hD : stabilityIndexD ℙ A = 0) :
    (d2Fdv2 ℙ A u vHat < 0 → ∃ δ > 0, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      v ≠ vHat → |v - vHat| < δ → dQdu ℙ A u v < 0) ∧
    (0 < d2Fdv2 ℙ A u vHat → ∃ δ > 0, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      v ≠ vHat → |v - vHat| < δ → 0 < dQdu ℙ A u v) := by
  have hval0 : dQdu ℙ A u vHat = 0 := dQdu_eq_zero_at_weakSNE ℙ hAm hAb hvHat
  have hdF0 : dFdv ℙ A u vHat = 0 := by
    rw [dFdv_at_weakSNE ℙ hAm hAb hvHat, hD]
  have hF_deriv : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ dQdu ℙ A u t) (dFdv ℙ A u v) v :=
    fun v hv ↦ hasDerivAt_dQdu_right ℙ hAm hAb hu hv
  have hF'_deriv : HasDerivAt (fun t ↦ dFdv ℙ A u t) (d2Fdv2 ℙ A u vHat) vHat :=
    hasDerivAt_dFdv_right ℙ hAm hAb hu hvHat.mem_Icc
  have hsign_dF :
      (d2Fdv2 ℙ A u vHat < 0 → ∃ δ > 0, ∀ v ∈ Set.Icc (0 : ℝ) 1, v ≠ vHat → |v - vHat| < δ →
        (v < vHat → 0 < dFdv ℙ A u v) ∧ (vHat < v → dFdv ℙ A u v < 0)) ∧
      (0 < d2Fdv2 ℙ A u vHat → ∃ δ > 0, ∀ v ∈ Set.Icc (0 : ℝ) 1, v ≠ vHat → |v - vHat| < δ →
        (v < vHat → dFdv ℙ A u v < 0) ∧ (vHat < v → 0 < dFdv ℙ A u v)) := by
    have hlim : Filter.Tendsto (fun v ↦ (dFdv ℙ A u v - 0) / (v - vHat))
        (nhdsWithin vHat {vHat}ᶜ) (nhds (d2Fdv2 ℙ A u vHat)) := by
      have hcomp := (hasDerivAt_iff_tendsto_slope).mp hF'_deriv
      refine hcomp.congr fun v ↦ ?_
      simp [slope_def_field, hdF0]
    constructor
    · intro hneg2
      have hev := hlim.eventually (Iio_mem_nhds hneg2)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      refine ⟨δ, hδ, fun v _ hne hdist ↦ ?_⟩
      have hslope : dFdv ℙ A u v / (v - vHat) < 0 := by
        simpa using hball hdist hne
      constructor
      · intro hlt
        exact (div_neg_iff.mp hslope).elim (fun h ↦ h.1)
          (fun h ↦ absurd (sub_neg.mpr hlt) (not_lt.mpr (le_of_lt h.2)))
      · intro hgt
        exact (div_neg_iff.mp hslope).elim
          (fun h ↦ absurd (sub_pos.mpr hgt) (not_lt.mpr (le_of_lt h.2))) (fun h ↦ h.1)
    · intro hpos2
      have hev := hlim.eventually (Ioi_mem_nhds hpos2)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      refine ⟨δ, hδ, fun v _ hne hdist ↦ ?_⟩
      have hslope : 0 < dFdv ℙ A u v / (v - vHat) := by
        simpa using hball hdist hne
      constructor
      · intro hlt
        exact (div_pos_iff.mp hslope).elim
          (fun h ↦ absurd (sub_neg.mpr hlt) (not_lt.mpr (le_of_lt h.2))) (fun h ↦ h.1)
      · intro hgt
        exact (div_pos_iff.mp hslope).elim (fun h ↦ h.1)
          (fun h ↦ absurd (sub_pos.mpr hgt) (not_lt.mpr (le_of_lt h.2)))
  constructor
  · intro hneg2
    obtain ⟨δ, hδ, hdFsign⟩ := hsign_dF.1 hneg2
    refine ⟨δ, hδ, fun v hv hne hdist ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcont : ContinuousOn (fun t ↦ dQdu ℙ A u t) (Set.Icc v vHat) :=
        (continuousOn_dQdu_right ℙ hAm hAb hu).mono (Set.Icc_subset_Icc hv.1 hvHat.mem_Icc.2)
      have hdiff : DifferentiableOn ℝ (fun t ↦ dQdu ℙ A u t) (Set.Ioo v vHat) := by
        intro t ht
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans hv.1 (le_of_lt ht.1), le_trans (le_of_lt ht.2) hvHat.mem_Icc.2⟩
        exact (hF_deriv t ht').differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t ↦ dQdu ℙ A u t) hlt hcont hdiff
      have hc' : c ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans hv.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hvHat.mem_Icc.2⟩
      rw [(hF_deriv c hc').deriv] at hslope
      have hcdist : |c - vHat| < δ := by
        rw [abs_of_neg (sub_neg.mpr hc.2)]
        rw [abs_of_neg (sub_neg.mpr hlt)] at hdist
        linarith [hc.1]
      have hdFc := (hdFsign c hc' (ne_of_lt hc.2) hcdist).1 hc.2
      rw [hval0] at hslope
      have hsub : 0 < (0 - dQdu ℙ A u v) / (vHat - v) := by
        rw [← hslope]; exact hdFc
      have hden : 0 < vHat - v := sub_pos.mpr hlt
      linarith [(div_pos_iff_of_pos_right hden).mp hsub]
    · have hcont : ContinuousOn (fun t ↦ dQdu ℙ A u t) (Set.Icc vHat v) :=
        (continuousOn_dQdu_right ℙ hAm hAb hu).mono (Set.Icc_subset_Icc hvHat.mem_Icc.1 hv.2)
      have hdiff : DifferentiableOn ℝ (fun t ↦ dQdu ℙ A u t) (Set.Ioo vHat v) := by
        intro t ht
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans hvHat.mem_Icc.1 (le_of_lt ht.1), le_trans (le_of_lt ht.2) hv.2⟩
        exact (hF_deriv t ht').differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t ↦ dQdu ℙ A u t) hgt hcont hdiff
      have hc' : c ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans hvHat.mem_Icc.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hv.2⟩
      rw [(hF_deriv c hc').deriv] at hslope
      have hcdist : |c - vHat| < δ := by
        rw [abs_of_pos (sub_pos.mpr hc.1)]
        rw [abs_of_pos (sub_pos.mpr hgt)] at hdist
        linarith [hc.2]
      have hdFc := (hdFsign c hc' (ne_of_gt hc.1) hcdist).2 hc.1
      rw [hval0] at hslope
      have hsub : (dQdu ℙ A u v - 0) / (v - vHat) < 0 := by
        rw [← hslope]; exact hdFc
      have hden : 0 < v - vHat := sub_pos.mpr hgt
      have hnum : dQdu ℙ A u v - 0 < 0 := (div_neg_iff.mp hsub).elim
        (fun h ↦ absurd hden (not_lt.mpr (le_of_lt h.2))) (fun h ↦ h.1)
      linarith
  · intro hpos2
    obtain ⟨δ, hδ, hdFsign⟩ := hsign_dF.2 hpos2
    refine ⟨δ, hδ, fun v hv hne hdist ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcont : ContinuousOn (fun t ↦ dQdu ℙ A u t) (Set.Icc v vHat) :=
        (continuousOn_dQdu_right ℙ hAm hAb hu).mono (Set.Icc_subset_Icc hv.1 hvHat.mem_Icc.2)
      have hdiff : DifferentiableOn ℝ (fun t ↦ dQdu ℙ A u t) (Set.Ioo v vHat) := by
        intro t ht
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans hv.1 (le_of_lt ht.1), le_trans (le_of_lt ht.2) hvHat.mem_Icc.2⟩
        exact (hF_deriv t ht').differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t ↦ dQdu ℙ A u t) hlt hcont hdiff
      have hc' : c ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans hv.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hvHat.mem_Icc.2⟩
      rw [(hF_deriv c hc').deriv] at hslope
      have hcdist : |c - vHat| < δ := by
        rw [abs_of_neg (sub_neg.mpr hc.2)]
        rw [abs_of_neg (sub_neg.mpr hlt)] at hdist
        linarith [hc.1]
      have hdFc := (hdFsign c hc' (ne_of_lt hc.2) hcdist).1 hc.2
      rw [hval0] at hslope
      have hsub : (0 - dQdu ℙ A u v) / (vHat - v) < 0 := by
        rw [← hslope]; exact hdFc
      have hden : 0 < vHat - v := sub_pos.mpr hlt
      have hnum : 0 - dQdu ℙ A u v < 0 := (div_neg_iff.mp hsub).elim
        (fun h ↦ absurd hden (not_lt.mpr (le_of_lt h.2))) (fun h ↦ h.1)
      linarith
    · have hcont : ContinuousOn (fun t ↦ dQdu ℙ A u t) (Set.Icc vHat v) :=
        (continuousOn_dQdu_right ℙ hAm hAb hu).mono (Set.Icc_subset_Icc hvHat.mem_Icc.1 hv.2)
      have hdiff : DifferentiableOn ℝ (fun t ↦ dQdu ℙ A u t) (Set.Ioo vHat v) := by
        intro t ht
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans hvHat.mem_Icc.1 (le_of_lt ht.1), le_trans (le_of_lt ht.2) hv.2⟩
        exact (hF_deriv t ht').differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t ↦ dQdu ℙ A u t) hgt hcont hdiff
      have hc' : c ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans hvHat.mem_Icc.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hv.2⟩
      rw [(hF_deriv c hc').deriv] at hslope
      have hcdist : |c - vHat| < δ := by
        rw [abs_of_pos (sub_pos.mpr hc.1)]
        rw [abs_of_pos (sub_pos.mpr hgt)] at hdist
        linarith [hc.2]
      have hdFc := (hdFsign c hc' (ne_of_gt hc.1) hcdist).2 hc.1
      rw [hval0] at hslope
      have hsub : 0 < (dQdu ℙ A u v - 0) / (v - vHat) := by
        rw [← hslope]; exact hdFc
      have hden : 0 < v - vHat := sub_pos.mpr hgt
      linarith [(div_pos_iff_of_pos_right hden).mp hsub]

/-- Case 2(ii), $D = 0$ (lines 639–653, Eq. A25): as $v \to \hat{v}$ with $v \ne \hat{v}$,
the best-reply map $\phi(v)$ converges to $0$ when $\hat{u} \le 0$ ($0 \le H < G$), to $1$
when $\hat{u} \ge 1$ ($H < G \le 0$), and to $\hat{u}$ when $\hat{u} \in (0, 1)$ ($G > 0 > H$). -/
theorem bestReplyPhi_near_weakSNE_of_D_zero (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi)
    (hnondeg : ℙ {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} < 1)
    {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) (hD : stabilityIndexD ℙ A = 0) :
    ∃ limPhi ∈ Set.Icc (0 : ℝ) 1,
      ((criticalThresholdU ℙ A ≤ 0 ∧ limPhi = 0) ∨
        (1 ≤ criticalThresholdU ℙ A ∧ limPhi = 1) ∨
        (criticalThresholdU ℙ A ∈ Set.Ioo (0 : ℝ) 1 ∧ limPhi = criticalThresholdU ℙ A)) ∧
      Filter.Tendsto (bestReplyPhi ℙ A) (nhdsWithin vHat (Set.Icc (0 : ℝ) 1 \ {vHat}))
        (nhds limPhi) := by
  have hGHpos := (thirdOrderIndexG_sub_H ℙ hAm hAb hnondeg hvHat).2
  have hu_eq := criticalThresholdU_eq_H_div_H_sub_G ℙ hAm hAb hnondeg hvHat
  set G := thirdOrderIndexG ℙ A
  set H := thirdOrderIndexH ℙ A
  set uHat := criticalThresholdU ℙ A
  have hGHneg : H - G < 0 := by linarith
  by_cases hH0 : 0 ≤ H
  · have hu_nonpos : uHat ≤ 0 := by
      rw [hu_eq]
      exact div_nonpos_iff.mpr (Or.inl ⟨hH0, le_of_lt hGHneg⟩)
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, Or.inl ⟨hu_nonpos, rfl⟩, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set u₀ := min (ε / 2) 1
    have hu₀_pos : 0 < u₀ := lt_min (half_pos hε) zero_lt_one
    have hu₀_icc : u₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu₀_pos, min_le_right _ _⟩
    have hd2 : d2Fdv2 ℙ A u₀ vHat < 0 := by
      rw [d2Fdv2_at_weakSNE ℙ hAm hAb hvHat u₀]
      have hcomb : 0 < u₀ * G + (1 - u₀) * H := by
        nlinarith [hu₀_pos, hu₀_icc.2]
      linarith
    obtain ⟨δ, hδ, hsign⟩ := (second_order_sign_near_weakSNE ℙ hAm hAb hvHat hu₀_icc hD).1 hd2
    refine ⟨δ, hδ, fun v hv hdist ↦ ?_⟩
    have hprob := prob_lt_one_of_ne_weakSNE ℙ hAm hAb hnondeg hvHat hv.1 hv.2
    have hneg_u₀ : dQdu ℙ A u₀ v < 0 := hsign v hv.1 hv.2 hdist
    have hphi_lt : bestReplyPhi ℙ A v < u₀ := by
      by_contra hge
      push Not at hge
      rcases lt_or_eq_of_le hge with hgt | heq
      · have hpos := dQdu_gt_zero_at_bestReplyPhi_of_gt ℙ hAm hAb hv.1 hu₀_icc hprob hgt
        linarith
      · have hphi_icc := bestReplyPhi_mem_Icc ℙ hAm hAb hv.1 hprob
        have hcond := (bestReplyPhi_eq_iff ℙ hAm hAb hphi_icc hv.1 hprob).mp rfl
        rw [← heq] at hcond
        rcases hcond with ⟨h0, _⟩ | ⟨h1, hd⟩ | ⟨_, hd⟩
        · linarith
        · rw [h1] at hneg_u₀
          linarith
        · linarith
    have hphi_icc := bestReplyPhi_mem_Icc ℙ hAm hAb hv.1 hprob
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hphi_icc.1]
    linarith [min_le_left (ε / 2) 1]
  · push Not at hH0
    by_cases hG0 : G ≤ 0
    · have hu_ge1 : 1 ≤ uHat := by
        rw [hu_eq, le_div_iff_of_neg hGHneg]
        linarith
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inr (Or.inl ⟨hu_ge1, rfl⟩), ?_⟩
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      set u₀ := max (1 - ε / 2) 0
      have hu₀_lt1 : u₀ < 1 := max_lt (by linarith) zero_lt_one
      have hu₀_icc : u₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_right _ _, le_of_lt hu₀_lt1⟩
      have hd2 : 0 < d2Fdv2 ℙ A u₀ vHat := by
        rw [d2Fdv2_at_weakSNE ℙ hAm hAb hvHat u₀]
        have h1u : 0 < 1 - u₀ := sub_pos.mpr hu₀_lt1
        have hcomb : u₀ * G + (1 - u₀) * H < 0 := by
          nlinarith [hu₀_icc.1, h1u]
        linarith
      obtain ⟨δ, hδ, hsign⟩ := (second_order_sign_near_weakSNE ℙ hAm hAb hvHat hu₀_icc hD).2 hd2
      refine ⟨δ, hδ, fun v hv hdist ↦ ?_⟩
      have hprob := prob_lt_one_of_ne_weakSNE ℙ hAm hAb hnondeg hvHat hv.1 hv.2
      have hpos_u₀ : 0 < dQdu ℙ A u₀ v := hsign v hv.1 hv.2 hdist
      have hphi_gt : u₀ < bestReplyPhi ℙ A v := by
        by_contra hle
        push Not at hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · have hneg := dQdu_eq_zero_at_bestReplyPhi_of_lt ℙ hAm hAb hv.1 hu₀_icc hprob hlt
          linarith
        · have hphi_icc := bestReplyPhi_mem_Icc ℙ hAm hAb hv.1 hprob
          have hcond := (bestReplyPhi_eq_iff ℙ hAm hAb hphi_icc hv.1 hprob).mp rfl
          rw [heq] at hcond
          rcases hcond with ⟨h0, hd⟩ | ⟨h1, _⟩ | ⟨_, hd⟩
          · rw [h0] at hpos_u₀
            linarith
          · linarith
          · linarith
      have hphi_icc := bestReplyPhi_mem_Icc ℙ hAm hAb hv.1 hprob
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hphi_icc.2)]
      linarith [le_max_left (1 - ε / 2) 0]
    · push Not at hG0
      have hu_oo : uHat ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [hu_eq]
        constructor
        · exact div_pos_of_neg_of_neg hH0 hGHneg
        · rw [div_lt_one_of_neg hGHneg]
          linarith
      refine ⟨uHat, ⟨le_of_lt hu_oo.1, le_of_lt hu_oo.2⟩, Or.inr (Or.inr ⟨hu_oo, rfl⟩), ?_⟩
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      set u_left := max (uHat - ε / 2) (uHat / 2)
      set u_right := min (uHat + ε / 2) ((uHat + 1) / 2)
      have hu_left_lt : u_left < uHat := max_lt (by linarith) (by linarith [hu_oo.1])
      have hu_left_icc : u_left ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (by linarith [hu_oo.1]) (le_max_right _ _),
          le_trans (le_of_lt hu_left_lt) (le_of_lt hu_oo.2)⟩
      have hu_right_gt : uHat < u_right := lt_min (by linarith) (by linarith [hu_oo.2])
      have hu_right_icc : u_right ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (le_of_lt hu_oo.1) (le_of_lt hu_right_gt),
          le_trans (min_le_right _ _) (by linarith [hu_oo.2])⟩
      have hlin_eq : uHat * G + (1 - uHat) * H = 0 := by
        rw [hu_eq]
        have hne : H - G ≠ 0 := ne_of_lt hGHneg
        field_simp
        ring
      have hd2_left : 0 < d2Fdv2 ℙ A u_left vHat := by
        rw [d2Fdv2_at_weakSNE ℙ hAm hAb hvHat u_left]
        have hdiff : u_left * G + (1 - u_left) * H =
            (u_left - uHat) * (G - H) := by linarith
        rw [hdiff]
        have hneg_prod : (u_left - uHat) * (G - H) < 0 :=
          mul_neg_of_neg_of_pos (sub_neg.mpr hu_left_lt) hGHpos
        linarith
      have hd2_right : d2Fdv2 ℙ A u_right vHat < 0 := by
        rw [d2Fdv2_at_weakSNE ℙ hAm hAb hvHat u_right]
        have hdiff : u_right * G + (1 - u_right) * H =
            (u_right - uHat) * (G - H) := by linarith
        rw [hdiff]
        have hpos_prod : 0 < (u_right - uHat) * (G - H) :=
          mul_pos (sub_pos.mpr hu_right_gt) hGHpos
        linarith
      obtain ⟨δ₁, hδ₁, hsign_left⟩ :=
        (second_order_sign_near_weakSNE ℙ hAm hAb hvHat hu_left_icc hD).2 hd2_left
      obtain ⟨δ₂, hδ₂, hsign_right⟩ :=
        (second_order_sign_near_weakSNE ℙ hAm hAb hvHat hu_right_icc hD).1 hd2_right
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hdist ↦ ?_⟩
      have hprob := prob_lt_one_of_ne_weakSNE ℙ hAm hAb hnondeg hvHat hv.1 hv.2
      have hpos_l : 0 < dQdu ℙ A u_left v :=
        hsign_left v hv.1 hv.2 (lt_of_lt_of_le hdist (min_le_left _ _))
      have hneg_r : dQdu ℙ A u_right v < 0 :=
        hsign_right v hv.1 hv.2 (lt_of_lt_of_le hdist (min_le_right _ _))
      have hphi_gt : u_left < bestReplyPhi ℙ A v := by
        by_contra hle
        push Not at hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact absurd (dQdu_eq_zero_at_bestReplyPhi_of_lt ℙ hAm hAb hv.1 hu_left_icc hprob hlt)
            (not_lt.mpr (le_of_lt hpos_l))
        · have hphi_icc := bestReplyPhi_mem_Icc ℙ hAm hAb hv.1 hprob
          have hcond := (bestReplyPhi_eq_iff ℙ hAm hAb hphi_icc hv.1 hprob).mp rfl
          rw [heq] at hcond
          rcases hcond with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hd⟩
          · linarith [hu_oo.1, le_max_right (uHat - ε / 2) (uHat / 2)]
          · linarith [hu_oo.2]
          · linarith
      have hphi_lt : bestReplyPhi ℙ A v < u_right := by
        by_contra hge
        push Not at hge
        rcases lt_or_eq_of_le hge with hgt | heq
        · exact absurd (dQdu_gt_zero_at_bestReplyPhi_of_gt ℙ hAm hAb hv.1 hu_right_icc hprob hgt)
            (not_lt.mpr (le_of_lt hneg_r))
        · have hphi_icc := bestReplyPhi_mem_Icc ℙ hAm hAb hv.1 hprob
          have hcond := (bestReplyPhi_eq_iff ℙ hAm hAb hphi_icc hv.1 hprob).mp rfl
          rw [← heq] at hcond
          rcases hcond with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hd⟩
          · linarith [hu_oo.1]
          · linarith [hu_oo.2, min_le_right (uHat + ε / 2) ((uHat + 1) / 2)]
          · linarith
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_left (uHat - ε / 2) (uHat / 2)],
        by linarith [min_le_left (uHat + ε / 2) ((uHat + 1) / 2)]⟩

/-- Case 2(ii), $D = 0$, $\hat{v} > \max(0, \hat{u})$: existence of a strong SNE
$v^*_1 \in [0, \hat{v})$. -/
theorem exists_isStrongSNE_of_D_zero_left (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi)
    (hnondeg : ℙ {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} < 1)
    {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) (hD : stabilityIndexD ℙ A = 0)
    (hcond : max 0 (criticalThresholdU ℙ A) < vHat) :
    ∃ vStar ∈ Set.Ico (0 : ℝ) vHat, IsStrongSNE ℙ A vStar ∧ IsSES ℙ A vStar := by
  obtain ⟨limPhi, hlim_icc, hlim_eq, hlim⟩ :=
    bestReplyPhi_near_weakSNE_of_D_zero ℙ hAm hAb hnondeg hvHat hD
  have hlim_lt : limPhi < vHat := by
    rcases hlim_eq with ⟨_, rfl⟩ | ⟨h1, rfl⟩ | ⟨_, rfl⟩
    · exact lt_of_le_of_lt (le_max_left _ _) hcond
    · linarith [hvHat.mem_Icc.2, lt_of_le_of_lt (le_max_left _ _) hcond,
        lt_of_le_of_lt (le_max_right _ _) hcond]
    · exact lt_of_le_of_lt (le_max_right _ _) hcond
  have hvHat_pos : 0 < vHat := lt_of_le_of_lt (le_max_left _ _) hcond
  have hev : ∀ᶠ v in nhdsWithin vHat (Set.Icc (0 : ℝ) 1 \ {vHat}),
      bestReplyPhi ℙ A v - v < 0 := by
    have hsub : Filter.Tendsto (fun v ↦ bestReplyPhi ℙ A v - v)
        (nhdsWithin vHat (Set.Icc (0 : ℝ) 1 \ {vHat})) (nhds (limPhi - vHat)) :=
      hlim.sub (continuousWithinAt_id)
    exact hsub.eventually (Iio_mem_nhds (sub_neg.mpr hlim_lt))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set v₁ := max (vHat / 2) (vHat - δ / 2)
  have hv₁_pos : 0 < v₁ := lt_of_lt_of_le (half_pos hvHat_pos) (le_max_left _ _)
  have hv₁_lt : v₁ < vHat := max_lt (by linarith) (by linarith)
  have hv₁_icc : v₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_of_lt hv₁_pos, le_trans (le_of_lt hv₁_lt) hvHat.mem_Icc.2⟩
  have hdist : dist v₁ vHat < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hv₁_lt)]
    linarith [le_max_right (vHat / 2) (vHat - δ / 2)]
  have hneg₁ : bestReplyPhi ℙ A v₁ - v₁ < 0 := hball hdist ⟨hv₁_icc, ne_of_lt hv₁_lt⟩
  have hS : Set.Icc (0 : ℝ) v₁ ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc_right hv₁_icc.2
  have hprobS : ∀ v ∈ Set.Icc (0 : ℝ) v₁, ℙ {ω | strategyDiff (A ω) v = 0} < 1 := by
    intro v hv
    exact prob_lt_one_of_ne_weakSNE ℙ hAm hAb hnondeg hvHat (hS hv) (by linarith [hv.2, hv₁_lt])
  have hcont : ContinuousOn (fun v ↦ bestReplyPhi ℙ A v - v) (Set.Icc (0 : ℝ) v₁) :=
    (continuousOn_bestReplyPhi_of_ne ℙ hAm hAb hS hprobS).sub continuousOn_id
  have h0 : 0 ≤ bestReplyPhi ℙ A 0 - 0 := by
    have hp := bestReplyPhi_mem_Icc ℙ hAm hAb ⟨le_rfl, zero_le_one⟩
      (hprobS 0 ⟨le_rfl, le_of_lt hv₁_pos⟩)
    linarith [hp.1]
  obtain ⟨vStar, hvStar, hroot⟩ :=
    intermediate_value_Icc' (le_of_lt hv₁_pos) hcont ⟨le_of_lt hneg₁, h0⟩
  have hvStar_icc : vStar ∈ Set.Icc (0 : ℝ) 1 := hS hvStar
  have hfix : bestReplyPhi ℙ A vStar = vStar := sub_eq_zero.mp hroot
  have hs : IsStrongSNE ℙ A vStar :=
    (bestReplyPhi_fixed_iff_isStrongSNE ℙ hAm hAb hvStar_icc (hprobS vStar hvStar)).mp hfix
  exact ⟨vStar, ⟨hvStar.1, lt_of_le_of_lt hvStar.2 hv₁_lt⟩, hs, hs.isSES⟩

/-- Case 2(ii), $D = 0$, $\hat{v} < \min(1, \hat{u})$: existence of a strong SNE
$v^*_2 \in (\hat{v}, 1]$. -/
theorem exists_isStrongSNE_of_D_zero_right (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi)
    (hnondeg : ℙ {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} < 1)
    {vHat : ℝ} (hvHat : IsWeakSNE ℙ A vHat) (hD : stabilityIndexD ℙ A = 0)
    (hcond : vHat < min 1 (criticalThresholdU ℙ A)) :
    ∃ vStar ∈ Set.Ioc vHat 1, IsStrongSNE ℙ A vStar ∧ IsSES ℙ A vStar := by
  obtain ⟨limPhi, hlim_icc, hlim_eq, hlim⟩ :=
    bestReplyPhi_near_weakSNE_of_D_zero ℙ hAm hAb hnondeg hvHat hD
  have hlt_lim : vHat < limPhi := by
    rcases hlim_eq with ⟨h0, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · linarith [hvHat.mem_Icc.1, lt_of_lt_of_le hcond (min_le_right _ _)]
    · exact lt_of_lt_of_le hcond (min_le_left _ _)
    · exact lt_of_lt_of_le hcond (min_le_right _ _)
  have hvHat_lt1 : vHat < 1 := lt_of_lt_of_le hcond (min_le_left _ _)
  have hev : ∀ᶠ v in nhdsWithin vHat (Set.Icc (0 : ℝ) 1 \ {vHat}),
      0 < bestReplyPhi ℙ A v - v := by
    have hsub : Filter.Tendsto (fun v ↦ bestReplyPhi ℙ A v - v)
        (nhdsWithin vHat (Set.Icc (0 : ℝ) 1 \ {vHat})) (nhds (limPhi - vHat)) :=
      hlim.sub (continuousWithinAt_id)
    exact hsub.eventually (Ioi_mem_nhds (sub_pos.mpr hlt_lim))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set v₂ := min ((vHat + 1) / 2) (vHat + δ / 2)
  have hv₂_lt1 : v₂ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hv₂_gt : vHat < v₂ := lt_min (by linarith) (by linarith)
  have hv₂_icc : v₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans hvHat.mem_Icc.1 (le_of_lt hv₂_gt), le_of_lt hv₂_lt1⟩
  have hdist : dist v₂ vHat < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hv₂_gt)]
    linarith [min_le_right ((vHat + 1) / 2) (vHat + δ / 2)]
  have hpos₂ : 0 < bestReplyPhi ℙ A v₂ - v₂ := hball hdist ⟨hv₂_icc, ne_of_gt hv₂_gt⟩
  have hS : Set.Icc v₂ 1 ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc_left hv₂_icc.1
  have hprobS : ∀ v ∈ Set.Icc v₂ 1, ℙ {ω | strategyDiff (A ω) v = 0} < 1 := by
    intro v hv
    exact prob_lt_one_of_ne_weakSNE ℙ hAm hAb hnondeg hvHat (hS hv) (by linarith [hv.1, hv₂_gt])
  have hcont : ContinuousOn (fun v ↦ bestReplyPhi ℙ A v - v) (Set.Icc v₂ 1) :=
    (continuousOn_bestReplyPhi_of_ne ℙ hAm hAb hS hprobS).sub continuousOn_id
  have h1 : bestReplyPhi ℙ A 1 - 1 ≤ 0 := by
    have hp := bestReplyPhi_mem_Icc ℙ hAm hAb ⟨zero_le_one, le_rfl⟩
      (hprobS 1 ⟨le_of_lt hv₂_lt1, le_rfl⟩)
    linarith [hp.2]
  obtain ⟨vStar, hvStar, hroot⟩ :=
    intermediate_value_Icc' (le_of_lt hv₂_lt1) hcont ⟨h1, le_of_lt hpos₂⟩
  have hvStar_icc : vStar ∈ Set.Icc (0 : ℝ) 1 := hS hvStar
  have hfix : bestReplyPhi ℙ A vStar = vStar := sub_eq_zero.mp hroot
  have hs : IsStrongSNE ℙ A vStar :=
    (bestReplyPhi_fixed_iff_isStrongSNE ℙ hAm hAb hvStar_icc (hprobS vStar hvStar)).mp hfix
  exact ⟨vStar, ⟨lt_of_lt_of_le hv₂_gt hvStar.1, hvStar.2⟩, hs, hs.isSES⟩

/-- Unconditional existence of at least one stochastic Nash equilibrium (Conclusion item (i)):
for any measurable, uniformly bounded positive random payoff matrix, at least one SNE exists
(either a weak SNE or a strong SNE). -/
theorem exists_isSNE (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi) :
    ∃ xStar ∈ Set.Icc (0 : ℝ) 1, IsSNE ℙ A xStar := by
  by_cases hweak : ∃ vHat ∈ Set.Icc (0 : ℝ) 1, ℙ {ω | strategyDiff (A ω) vHat = 0} = 1
  · obtain ⟨vHat, hvHat, hprob⟩ := hweak
    have hw : IsWeakSNE ℙ A vHat :=
      (isWeakSNE_iff_ae_strategyDiff_eq_zero ℙ hAm hAb hvHat).mpr hprob
    exact ⟨vHat, hvHat, hw.isSNE⟩
  · push Not at hweak
    have hprob : ∀ v ∈ Set.Icc (0 : ℝ) 1, ℙ {ω | strategyDiff (A ω) v = 0} < 1 :=
      fun v hv ↦ lt_of_le_of_ne prob_le_one (hweak v hv)
    obtain ⟨xStar, hxStar, hs, _⟩ := exists_isStrongSNE_of_no_weakSNE ℙ hAm hAb hprob
    exact ⟨xStar, hxStar, hs.isSNE⟩

end ExistenceTheorems

end

end Papers.arxiv_2310_16501
