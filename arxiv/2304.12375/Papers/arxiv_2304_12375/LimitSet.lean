module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena E. Berdysheva, Nira Dyn, Elza Farkhi,
   Alona Mokhov, "The pointwise limit of metric integral operators approximating set-valued
   functions", arXiv:2304.12375, https://arxiv.org/abs/2304.12375. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12375.OneSidedSelections

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Characterization of the Limit Set $A_F(x)$

This module formalizes Section 4 and Appendices A–C of Berdysheva, Dyn, Farkhi, and Mokhov,
establishing the exact characterization of the pointwise limit set
$$A_F(x) = \left\{\frac{1}{2}(s(x-) + s(x+)) : s \in \mathcal{S}(F)\right\}$$
for set-valued functions $F \in \mathcal{F}[a, b]$:

- Continuity case (`remark_limitSet_eq_of_continuous`, `remark_prop1_of_continuous`,
  `lemma_cont_implies_prop2`) and equivalent Kuratowski upper-limit formulation of Property 2
  (`remark_prop2_iff_limsup`).
- First inclusion $\frac{1}{2} F(\xi-) \oplus \frac{1}{2} F(\xi+) \subseteq A_F(\xi)$ under
  Property 2 (`prop_firstInclusion`).
- Second inclusion $A_F(\xi) \subseteq \frac{1}{2} F(\xi-) \oplus \frac{1}{2} F(\xi+)$ under
  Properties 1 and 2 (`propos_secondInclusion`).
- Main theorem $A_F(x) = \frac{1}{2} F(x-) \oplus \frac{1}{2} F(x+)$ (`theorem_mainResult`).

## Main declarations

- `Papers.«arxiv-2304.12375».remark_limitSet_eq_of_continuous`,
  `Papers.«arxiv-2304.12375».remark_prop1_of_continuous`,
  `Papers.«arxiv-2304.12375».remark_prop2_iff_limsup`,
  `Papers.«arxiv-2304.12375».lemma_cont_implies_prop2`
- `Papers.«arxiv-2304.12375».prop_firstInclusion`,
  `Papers.«arxiv-2304.12375».propos_secondInclusion`,
  `Papers.«arxiv-2304.12375».theorem_mainResult`

## Source correspondence

- `main.tex` (`arXiv:2304.12375`):
  - Remark (`\label{Remark_LimitSet=F}`): `remark_limitSet_eq_of_continuous`
  - Remark (`\label{Remark_Prop1}`): `remark_prop1_of_continuous`
  - Remark (`\label{Remark_Prop2}`): `remark_prop2_iff_limsup`
  - Lemma (`\label{Lemma_ContImpliesProp2}`): `lemma_cont_implies_prop2`
  - Theorem (`\label{Theorem_MainResult}`): `theorem_mainResult`
  - Proposition (`\label{Prop_FirstInclusion}`): `prop_firstInclusion`
  - Proposition (`\label{Propos_SecondInclusion}`): `propos_secondInclusion`
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_12375

/-! ### Continuity Remarks, Property 2 Equivalences, and `Lemma_ContImpliesProp2` -/

section ContinuityAndProperties

variable {E : Type*} [NormedAddCommGroup E]

/-- At a continuity point $x \in (a, b)$ of $F \in \mathcal{F}[a, b]$, every metric selection is
continuous at $x$, and $A_F(x) = F(x) = \frac{1}{2} F(x-) \oplus \frac{1}{2} F(x+)$
(`Remark_LimitSet=F`). -/
theorem remark_limitSet_eq_of_continuous [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℝ → NonemptyCompacts E} {a b x : ℝ}
    (hF : IsInClassF F a b) (hx : x ∈ Ioo a b) (hcont : ContinuousAt F x) :
    limitSet F a b x = (F x : Set E) ∧
      (F x : Set E) = metricLinearComb2 (1 / 2 : ℝ) (1 / 2 : ℝ)
        (leftLimOn F x) (rightLimOn F x) := by
  have hleft_eq : leftLimOn F x = F x :=
    tendsto_nhds_unique (tendsto_nhds_limUnder ⟨F x, hcont.tendsto.mono_left nhdsWithin_le_nhds⟩)
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hright_eq : rightLimOn F x = F x :=
    tendsto_nhds_unique (tendsto_nhds_limUnder ⟨F x, hcont.tendsto.mono_left nhdsWithin_le_nhds⟩)
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hcomb_eq : metricLinearComb2 (1 / 2 : ℝ) (1 / 2 : ℝ)
      (leftLimOn F x) (rightLimOn F x) = (F x : Set E) := by
    rw [hleft_eq, hright_eq]
    ext y
    simp only [mem_metricLinearComb2_iff]
    constructor
    · rintro ⟨a1, a2, hp, rfl⟩
      obtain ⟨ha1, ha2, hproj⟩ := mem_metricPairs_iff.mp hp
      have haeq : a1 = a2 := by
        rcases hproj with h1 | h2
        · have hinf0 : Metric.infDist a2 (F x : Set E) = 0 := Metric.infDist_zero_of_mem ha2
          exact (dist_eq_zero.mp ((mem_metricProj_iff.mp h1).2.trans hinf0)).symm
        · have hinf0 : Metric.infDist a1 (F x : Set E) = 0 := Metric.infDist_zero_of_mem ha1
          exact dist_eq_zero.mp ((mem_metricProj_iff.mp h2).2.trans hinf0)
      subst haeq
      have hhalf : (1 / 2 : ℝ) • a1 + (1 / 2 : ℝ) • a1 = a1 := by
        rw [← add_smul]; norm_num
      rwa [hhalf]
    · intro hy
      refine ⟨y, y, mem_metricPairs_iff.mpr ⟨hy, hy, Or.inl (mem_metricProj_iff.mpr ⟨hy, ?_⟩)⟩, ?_⟩
      · rw [dist_self, Metric.infDist_zero_of_mem hy]
      · rw [← add_smul]; norm_num
  refine ⟨?_, hcomb_eq.symm⟩
  have hv_cont : ContinuousAt (varFunc F a b) x := by
    have hL := (result_oneSidedCont_iff_varFunc_left hF.2.1 ⟨hx.1, hx.2.le⟩).mp
      hcont.continuousWithinAt
    have hR := (result_oneSidedCont_iff_varFunc_right hF.2.1 ⟨hx.1.le, hx.2⟩).mp
      hcont.continuousWithinAt
    rw [← continuousWithinAt_univ, ← Iic_union_Ici]
    exact hL.union hR
  have hs_cont : ∀ s, IsMetricSelection F a b s → ContinuousAt s x := by
    intro s hs
    rw [Metric.continuousAt_iff]
    intro eps heps
    obtain ⟨delta1, hdelta1_pos, hdelta1⟩ :=
      Metric.continuousAt_iff.mp hv_cont (eps / 4) (by positivity)
    let delta0 := delta1 / 2
    have hdelta0_pos : 0 < delta0 := by dsimp [delta0]; positivity
    refine ⟨min (delta0 / 2) (min (x - a) (b - x)),
      lt_min (by positivity) (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)), fun t ht ↦ ?_⟩
    have ht_half : dist t x < delta0 / 2 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht_ab : t ∈ Icc a b := by
      have h1 : dist t x < x - a :=
        lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : dist t x < b - x :=
        lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
      rw [Real.dist_eq, abs_lt] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hx_ab : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
    have ht_win : t ∈ Icc (x - delta0 / 2) (x + delta0 / 2) ∩ Icc a b := by
      rw [Real.dist_eq, abs_lt] at ht_half
      exact ⟨⟨by linarith, by linarith⟩, ht_ab⟩
    have hx_win : x ∈ Icc (x - delta0 / 2) (x + delta0 / 2) ∩ Icc a b :=
      ⟨⟨by linarith, by linarith⟩, hx_ab⟩
    have hbdd_s : BddAbove {d : ℝ |
        ∃ x1 ∈ Icc (x - delta0 / 2) (x + delta0 / 2) ∩ Icc a b,
        ∃ x2 ∈ Icc (x - delta0 / 2) (x + delta0 / 2) ∩ Icc a b, dist (s x1) (s x2) = d} := by
      refine ⟨2 * totalVar s a b, ?_⟩
      rintro _ ⟨x1, hx1, x2, hx2, rfl⟩
      have hs_bv := (result_metrSel_inheritVariation hF hs).1
      calc
        dist (s x1) (s x2) ≤ dist (s x1) (s a) + dist (s a) (s x2) := dist_triangle _ _ _
        _ ≤ totalVar s a b + totalVar s a b := by
          rw [dist_comm (s x1), totalVar_def, dist_edist, dist_edist]
          exact add_le_add
            (ENNReal.toReal_mono hs_bv
              (eVariationOn.edist_le _ ⟨le_rfl, hF.1.le⟩ ⟨hx1.2.1, hx1.2.2⟩))
            (ENNReal.toReal_mono hs_bv
              (eVariationOn.edist_le _ ⟨le_rfl, hF.1.le⟩ ⟨hx2.2.1, hx2.2.2⟩))
        _ = 2 * totalVar s a b := by ring
    have hle_mod_s : dist (s t) (s x) ≤ localMod s a b x delta0 :=
      le_csSup hbdd_s ⟨t, ht_win, x, hx_win, rfl⟩
    have hmod_le := result_locModuli_le_varFunc hF hs hx_ab hdelta0_pos
    have hv_mod_le : localMod (varFunc F a b) a b x (2 * delta0) ≤ eps / 2 := by
      apply csSup_le
      · refine ⟨0, x, ⟨⟨by linarith, by linarith⟩, hx_ab⟩,
          x, ⟨⟨by linarith, by linarith⟩, hx_ab⟩, dist_self _⟩
      · rintro _ ⟨x1, hx1, x2, hx2, rfl⟩
        have hx1_dist : dist x1 x < delta1 := by
          rw [Real.dist_eq, abs_lt]
          have hlo : x - delta1 / 2 ≤ x1 := by
            have h := hx1.1.1; dsimp [delta0] at h; linarith
          have hhi : x1 ≤ x + delta1 / 2 := by
            have h := hx1.1.2; dsimp [delta0] at h; linarith
          exact ⟨by linarith, by linarith⟩
        have hx2_dist : dist x2 x < delta1 := by
          rw [Real.dist_eq, abs_lt]
          have hlo : x - delta1 / 2 ≤ x2 := by
            have h := hx2.1.1; dsimp [delta0] at h; linarith
          have hhi : x2 ≤ x + delta1 / 2 := by
            have h := hx2.1.2; dsimp [delta0] at h; linarith
          exact ⟨by linarith, by linarith⟩
        have hsum : dist (varFunc F a b x1) (varFunc F a b x) +
            dist (varFunc F a b x2) (varFunc F a b x) < eps / 2 := by
          linarith [hdelta1 hx1_dist, hdelta1 hx2_dist]
        calc
          dist (varFunc F a b x1) (varFunc F a b x2) ≤
              dist (varFunc F a b x1) (varFunc F a b x) +
                dist (varFunc F a b x) (varFunc F a b x2) := dist_triangle _ _ _
          _ = dist (varFunc F a b x1) (varFunc F a b x) +
                dist (varFunc F a b x2) (varFunc F a b x) := by rw [dist_comm (varFunc F a b x)]
          _ ≤ eps / 2 := hsum.le
    linarith
  have hlim_eq : limitSet F a b x =
      {y | ∃ s : ℝ → E, IsMetricSelection F a b s ∧ s x = y} := by
    ext y
    simp only [mem_limitSet_iff, mem_ofPred_eq]
    refine ⟨fun ⟨s, hs, hsy⟩ ↦ ⟨s, hs, ?_⟩, fun ⟨s, hs, hsy⟩ ↦ ⟨s, hs, ?_⟩⟩
    · have hsc := hs_cont s hs
      have hL : leftLimOn s x = s x :=
        tendsto_nhds_unique (tendsto_nhds_limUnder ⟨s x, hsc.tendsto.mono_left nhdsWithin_le_nhds⟩)
          (hsc.tendsto.mono_left nhdsWithin_le_nhds)
      have hR : rightLimOn s x = s x :=
        tendsto_nhds_unique (tendsto_nhds_limUnder ⟨s x, hsc.tendsto.mono_left nhdsWithin_le_nhds⟩)
          (hsc.tendsto.mono_left nhdsWithin_le_nhds)
      rw [hL, hR, ← two_smul ℝ (s x), smul_smul] at hsy
      norm_num at hsy
      exact hsy
    · have hsc := hs_cont s hs
      have hL : leftLimOn s x = s x :=
        tendsto_nhds_unique (tendsto_nhds_limUnder ⟨s x, hsc.tendsto.mono_left nhdsWithin_le_nhds⟩)
          (hsc.tendsto.mono_left nhdsWithin_le_nhds)
      have hR : rightLimOn s x = s x :=
        tendsto_nhds_unique (tendsto_nhds_limUnder ⟨s x, hsc.tendsto.mono_left nhdsWithin_le_nhds⟩)
          (hsc.tendsto.mono_left nhdsWithin_le_nhds)
      rw [hL, hR, ← two_smul ℝ (s x), smul_smul]
      norm_num
      exact hsy
  rw [hlim_eq, ← corol_repres_F hF ⟨hx.1.le, hx.2.le⟩]

/-- At a continuity point $\xi \in (a, b)$ of $F$, Property 1 holds automatically
(`Remark_Prop1` (ii)). -/
theorem remark_prop1_of_continuous {F : ℝ → NonemptyCompacts E} {xi : ℝ}
    (hcont : ContinuousAt F xi) : HasProperty1 F xi := by
  have hL : leftLimOn F xi = F xi :=
    tendsto_nhds_unique (tendsto_nhds_limUnder ⟨F xi, hcont.tendsto.mono_left nhdsWithin_le_nhds⟩)
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hR : rightLimOn F xi = F xi :=
    tendsto_nhds_unique (tendsto_nhds_limUnder ⟨F xi, hcont.tendsto.mono_left nhdsWithin_le_nhds⟩)
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hasProperty1_iff, hL, hR, union_self]

/-- Equivalent Kuratowski upper-limit characterization of Property 2 (`Remark_Prop2`):
Property 2 holds iff $\Pi(F(\xi-), F(\xi+)) \subseteq \limsup_{(x, z) \to (\xi-, \xi+)}
\Pi(F(x), F(z))$, and since the reverse inclusion holds for every $F \in \mathcal{F}[a, b]$,
Property 2 implies $\limsup_{(x, z) \to (\xi-, \xi+)} \Pi(F(x), F(z)) = \Pi(F(\xi-), F(\xi+))$. -/
theorem remark_prop2_iff_limsup [CompleteSpace E] {F : ℝ → NonemptyCompacts E} {a b xi : ℝ} :
    (HasProperty2 F a b xi ↔
      metricPairs ((leftLimOn F xi : NonemptyCompacts E) : Set E)
          ((rightLimOn F xi : NonemptyCompacts E) : Set E) ⊆
        kuratowskiPairLimsup F a b xi) ∧
    (IsInClassF F a b → xi ∈ Ioo a b →
      kuratowskiPairLimsup F a b xi ⊆
        metricPairs ((leftLimOn F xi : NonemptyCompacts E) : Set E)
          ((rightLimOn F xi : NonemptyCompacts E) : Set E)) ∧
    (IsInClassF F a b → xi ∈ Ioo a b → HasProperty2 F a b xi →
      kuratowskiPairLimsup F a b xi =
        metricPairs ((leftLimOn F xi : NonemptyCompacts E) : Set E)
          ((rightLimOn F xi : NonemptyCompacts E) : Set E)) := by
  have hiff : HasProperty2 F a b xi ↔
      metricPairs ((leftLimOn F xi : NonemptyCompacts E) : Set E)
          ((rightLimOn F xi : NonemptyCompacts E) : Set E) ⊆
        kuratowskiPairLimsup F a b xi :=
    Iff.rfl
  have hrev : IsInClassF F a b → xi ∈ Ioo a b →
      kuratowskiPairLimsup F a b xi ⊆
        metricPairs ((leftLimOn F xi : NonemptyCompacts E) : Set E)
          ((rightLimOn F xi : NonemptyCompacts E) : Set E) := by
    intro hF hxi ⟨y1, y2⟩ hp
    obtain ⟨xm, xp, ym, yp, hmem, hxm, hxp, hym, hyp⟩ := mem_kuratowskiPairLimsup_iff.mp hp
    have hxm_nhds : Tendsto xm atTop (𝓝[<] xi) :=
      tendsto_nhdsWithin_iff.mpr ⟨hxm, Eventually.of_forall fun n ↦ (hmem n).1.2⟩
    have hxp_nhds : Tendsto xp atTop (𝓝[>] xi) :=
      tendsto_nhdsWithin_iff.mpr ⟨hxp, Eventually.of_forall fun n ↦ (hmem n).2.1.1⟩
    have hFm : Tendsto (fun n ↦ F (xm n)) atTop (𝓝 (leftLimOn F xi)) :=
      (tendsto_leftLimOn hF.2.1 ⟨hxi.1, hxi.2.le⟩).comp hxm_nhds
    have hFp : Tendsto (fun n ↦ F (xp n)) atTop (𝓝 (rightLimOn F xi)) :=
      (tendsto_rightLimOn hF.2.1 ⟨hxi.1.le, hxi.2⟩).comp hxp_nhds
    exact lemma_limit_of_mp_is_mp hFm hFp (fun n ↦ (hmem n).2.2) hym hyp
  exact ⟨hiff, hrev, fun hF hxi h2 ↦ Subset.antisymm (hrev hF hxi) (hiff.mp h2)⟩

/-- Continuity of $F \in \mathcal{F}[a, b]$ at $\xi \in (a, b)$ implies Property 2 at $\xi$
(`Lemma_ContImpliesProp2`). -/
theorem lemma_cont_implies_prop2 {F : ℝ → NonemptyCompacts E} {a b xi : ℝ}
    (_hF : IsInClassF F a b) (hxi : xi ∈ Ioo a b) (hcont : ContinuousAt F xi) :
    HasProperty2 F a b xi := by
  have hL : leftLimOn F xi = F xi :=
    tendsto_nhds_unique (tendsto_nhds_limUnder ⟨F xi, hcont.tendsto.mono_left nhdsWithin_le_nhds⟩)
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hR : rightLimOn F xi = F xi :=
    tendsto_nhds_unique (tendsto_nhds_limUnder ⟨F xi, hcont.tendsto.mono_left nhdsWithin_le_nhds⟩)
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hasProperty2_iff, hL, hR]
  rintro ⟨y1, y2⟩ hp
  obtain ⟨hy1, hy2, hproj⟩ := mem_metricPairs_iff.mp hp
  have hy_eq : y1 = y2 := by
    rcases hproj with h1 | h2
    · have hinf0 : Metric.infDist y2 (F xi : Set E) = 0 := Metric.infDist_zero_of_mem hy2
      exact (dist_eq_zero.mp ((mem_metricProj_iff.mp h1).2.trans hinf0)).symm
    · have hinf0 : Metric.infDist y1 (F xi : Set E) = 0 := Metric.infDist_zero_of_mem hy1
      exact dist_eq_zero.mp ((mem_metricProj_iff.mp h2).2.trans hinf0)
  subst hy_eq
  let xm : ℕ → ℝ := fun n ↦ max a (xi - (xi - a) / ((n : ℝ) + 2))
  let xp : ℕ → ℝ := fun n ↦ min b (xi + (b - xi) / ((n : ℝ) + 2))
  let ym : ℕ → E := fun n ↦ (nonempty_metricProj (F (xm n)) y1).choose
  let yp : ℕ → E := fun n ↦ (nonempty_metricProj (F (xp n)) (ym n)).choose
  have hxm_lt : ∀ n, xm n < xi := fun n ↦
    max_lt hxi.1 (sub_lt_self xi (div_pos (sub_pos.mpr hxi.1) (by positivity)))
  have hxp_gt : ∀ n, xi < xp n := fun n ↦
    lt_min hxi.2 (lt_add_of_pos_right xi (div_pos (sub_pos.mpr hxi.2) (by positivity)))
  have hxm_lim : Tendsto xm atTop (𝓝 xi) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (xi - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hsub : Tendsto (fun n : ℕ ↦ xi - (xi - a) / ((n : ℝ) + 2)) atTop (𝓝 xi) := by
      simpa [sub_zero] using (tendsto_const_nhds (x := xi)).sub hdiv
    have hmax := (tendsto_const_nhds (x := a)).max hsub
    rwa [max_eq_right hxi.1.le] at hmax
  have hxp_lim : Tendsto xp atTop (𝓝 xi) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (b - xi) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hadd : Tendsto (fun n : ℕ ↦ xi + (b - xi) / ((n : ℝ) + 2)) atTop (𝓝 xi) := by
      simpa [add_zero] using (tendsto_const_nhds (x := xi)).add hdiv
    have hmin := (tendsto_const_nhds (x := b)).min hadd
    rwa [min_eq_right hxi.2.le] at hmin
  have hym_proj : ∀ n, ym n ∈ metricProj (F (xm n) : Set E) y1 := fun n ↦
    (nonempty_metricProj (F (xm n)) y1).choose_spec
  have hyp_proj : ∀ n, yp n ∈ metricProj (F (xp n) : Set E) (ym n) := fun n ↦
    (nonempty_metricProj (F (xp n)) (ym n)).choose_spec
  have hym_lim : Tendsto ym atTop (𝓝 y1) := by
    rw [Metric.tendsto_atTop]
    intro eps heps
    have hFm_dist : Tendsto (fun n ↦ dist (F (xm n)) (F xi)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (hcont.tendsto.comp hxm_lim)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hFm_dist eps heps
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : dist (ym n) y1 ≤ dist (F (xm n)) (F xi) := by
      rw [TopologicalSpace.NonemptyCompacts.dist_eq]
      exact dist_le_hausdorffDist_of_mem_metricPairs
        (A := F (xm n)) (B := F xi) (p := (ym n, y1))
        ((mem_metricPairs_iff (A := (F (xm n) : Set E)) (B := (F xi : Set E))).mpr
          ⟨(mem_metricProj_iff.mp (hym_proj n)).1, hy1, Or.inl (hym_proj n)⟩)
    have hNk := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hNk
    exact hle.trans_lt hNk
  have hyp_lim : Tendsto yp atTop (𝓝 y1) := by
    rw [Metric.tendsto_atTop]
    intro eps heps
    have hFm_dist : Tendsto (fun n ↦ dist (F (xm n)) (F xi)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (hcont.tendsto.comp hxm_lim)
    have hFp_dist : Tendsto (fun n ↦ dist (F (xp n)) (F xi)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (hcont.tendsto.comp hxp_lim)
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hFm_dist (eps / 3) (by positivity)
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hFp_dist (eps / 3) (by positivity)
    refine ⟨max N1 N2, fun n hn ↦ ?_⟩
    have h1 : dist (ym n) y1 ≤ dist (F (xm n)) (F xi) := by
      rw [TopologicalSpace.NonemptyCompacts.dist_eq]
      exact dist_le_hausdorffDist_of_mem_metricPairs
        (A := F (xm n)) (B := F xi) (p := (ym n, y1))
        ((mem_metricPairs_iff (A := (F (xm n) : Set E)) (B := (F xi : Set E))).mpr
          ⟨(mem_metricProj_iff.mp (hym_proj n)).1, hy1, Or.inl (hym_proj n)⟩)
    have h2 : dist (yp n) (ym n) ≤ dist (F (xp n)) (F (xm n)) := by
      rw [TopologicalSpace.NonemptyCompacts.dist_eq]
      exact dist_le_hausdorffDist_of_mem_metricPairs
        (A := F (xp n)) (B := F (xm n)) (p := (yp n, ym n))
        ((mem_metricPairs_iff (A := (F (xp n) : Set E)) (B := (F (xm n) : Set E))).mpr
          ⟨(mem_metricProj_iff.mp (hyp_proj n)).1,
            (mem_metricProj_iff.mp (hym_proj n)).1, Or.inl (hyp_proj n)⟩)
    have htri : dist (yp n) y1 ≤ dist (F (xp n)) (F xi) + 2 * dist (F (xm n)) (F xi) := by
      calc
        dist (yp n) y1 ≤ dist (yp n) (ym n) + dist (ym n) y1 := dist_triangle _ _ _
        _ ≤ dist (F (xp n)) (F (xm n)) + dist (F (xm n)) (F xi) := add_le_add h2 h1
        _ ≤ (dist (F (xp n)) (F xi) + dist (F xi) (F (xm n))) + dist (F (xm n)) (F xi) :=
          add_le_add (dist_triangle _ _ _) le_rfl
        _ = dist (F (xp n)) (F xi) + 2 * dist (F (xm n)) (F xi) := by
          rw [dist_comm (F xi) (F (xm n))]; ring
    have hNk1 := hN1 n ((le_max_left _ _).trans hn)
    have hNk2 := hN2 n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hNk1 hNk2
    linarith
  refine ⟨xm, xp, ym, yp, fun n ↦ ⟨⟨le_max_left _ _, hxm_lt n⟩, ⟨hxp_gt n, min_le_left _ _⟩, ?_⟩,
    hxm_lim, hxp_lim, hym_lim, hyp_lim⟩
  exact mem_metricPairs_iff.mpr ⟨(mem_metricProj_iff.mp (hym_proj n)).1,
    (mem_metricProj_iff.mp (hyp_proj n)).1, Or.inr (hyp_proj n)⟩

end ContinuityAndProperties

/-! ### Helper Lemmas and Straddling Partitions for Section 4 Inclusions -/

section MainProofHelpers

variable {E : Type*} [NormedAddCommGroup E]

/-- If chain functions $c_k = c_{\chi_k, \phi_k}$ of $F \in \mathcal{F}[a, b]$ converge pointwise on
$[a, b]$ to a metric selection $s$ and have nodes $x_{j_k} > \xi$ with $x_{j_k} \to \xi$ and
$\phi_k(j_k) \to y^+$, then $s(\xi+) = y^+$. -/
private lemma rightLimOn_eq_of_chain_nodes [CompleteSpace E]
    {F : ℝ → NonemptyCompacts E} {a b xi : ℝ}
    (hF : IsInClassF F a b) (hxi : xi ∈ Ioo a b)
    {s : ℝ → E} (hs : IsMetricSelection F a b s)
    {chi : ℕ → Partition a b} {phi : ∀ k, Fin ((chi k).n + 1) → E}
    (hchain : ∀ k, isMetricChain (fun i ↦ F ((chi k).pts i)) (phi k))
    (hconv : ∀ x ∈ Icc a b, Tendsto (fun k ↦ chainFunc (chi k) (phi k) x) atTop (𝓝 (s x)))
    {jR : ∀ k, Fin ((chi k).n + 1)}
    (hjR_gt : ∀ k, xi < (chi k).pts (jR k))
    (hjR_lim : Tendsto (fun k ↦ (chi k).pts (jR k)) atTop (𝓝 xi))
    {yR : E} (hyR_lim : Tendsto (fun k ↦ phi k (jR k)) atTop (𝓝 yR)) :
    rightLimOn s xi = yR := by
  have hs_bv : BoundedVariationOn s (Icc a b) := (result_metrSel_inheritVariation hF hs).1
  refine eq_of_forall_dist_le fun eps heps ↦ ?_
  have hv_bv : BoundedVariationOn (varFunc F a b) (Icc a b) :=
    boundedVariationOn_varFunc hF.2.1 hF.1.le
  have hq_lim := tendsto_rightQuasiMod_zero hv_bv ⟨hxi.1.le, hxi.2⟩
  obtain ⟨delta1, hdelta1_pos, hdelta1⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hq_lim (eps / 4) (by positivity)
  have hs_lim := tendsto_rightLimOn hs_bv ⟨hxi.1.le, hxi.2⟩
  obtain ⟨delta2, hdelta2_pos, hdelta2⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hs_lim (eps / 4) (by positivity)
  let delta := min (delta1 / 2) (min (delta2 / 2) ((b - xi) / 2))
  have hdelta_pos : 0 < delta :=
    lt_min (by positivity) (lt_min (by positivity) (by linarith [hxi.2]))
  let beta := xi + delta
  have hbeta_gt : xi < beta := lt_add_of_pos_right xi hdelta_pos
  have hbeta_lt_b : beta < b := by
    dsimp [beta, delta]
    linarith [min_le_right (delta1 / 2) (min (delta2 / 2) ((b - xi) / 2)),
      min_le_right (delta2 / 2) ((b - xi) / 2), hxi.2]
  have hbeta_ab : beta ∈ Icc a b := ⟨hxi.1.le.trans hbeta_gt.le, hbeta_lt_b.le⟩
  have hs_beta : dist (s beta) (rightLimOn s xi) < eps / 4 := by
    apply hdelta2 hbeta_gt
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hdelta_pos]
    dsimp [delta]
    linarith [min_le_right (delta1 / 2) (min (delta2 / 2) ((b - xi) / 2)),
      min_le_left (delta2 / 2) ((b - xi) / 2)]
  have hq_beta : rightQuasiMod (varFunc F a b) a b xi (beta - xi) < eps / 4 := by
    have hdiff : beta - xi = delta := add_sub_cancel_left xi delta
    rw [hdiff]
    have hlt_d1 : delta < delta1 := by
      dsimp [delta]; linarith [min_le_left (delta1 / 2) (min (delta2 / 2) ((b - xi) / 2))]
    have hq_dist := hdelta1 hdelta_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hdelta_pos]; exact hlt_d1)
    have hq_nonneg : 0 ≤ rightQuasiMod (varFunc F a b) a b xi delta := by
      have hbdd : BddAbove {d : ℝ | ∃ x ∈ Ioc xi (xi + delta) ∩ Icc a b,
          dist (rightLimOn (varFunc F a b) xi) (varFunc F a b x) = d} := by
        refine ⟨|rightLimOn (varFunc F a b) xi| + totalVar F a b, ?_⟩
        rintro _ ⟨x, hxmem, rfl⟩
        have hv_nonneg : 0 ≤ varFunc F a b x := by
          rw [varFunc_def, variationOnFromTo.eq_of_le _ _ hxmem.2.1]; exact ENNReal.toReal_nonneg
        have hv_le : varFunc F a b x ≤ totalVar F a b := by
          rw [varFunc_def, totalVar_def, variationOnFromTo.eq_of_le _ _ hxmem.2.1]
          exact ENNReal.toReal_mono hF.2.1 (eVariationOn.mono _ inter_subset_left)
        have habs := abs_sub (rightLimOn (varFunc F a b) xi) (varFunc F a b x)
        rw [abs_of_nonneg hv_nonneg] at habs
        rw [Real.dist_eq]
        linarith
      exact dist_nonneg.trans (le_csSup hbdd ⟨beta, ⟨⟨hbeta_gt, le_rfl⟩, hbeta_ab⟩, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hq_nonneg] at hq_dist
    exact hq_dist
  have hev_xj : ∀ᶠ k in atTop, (chi k).pts (jR k) < beta :=
    hjR_lim (Iio_mem_nhds hbeta_gt)
  have hev_c : ∀ᶠ k in atTop, dist (chainFunc (chi k) (phi k) beta) (s beta) < eps / 4 :=
    (hconv beta hbeta_ab) (Metric.ball_mem_nhds (s beta) (by positivity))
  have hev_y : ∀ᶠ k in atTop, dist (phi k (jR k)) yR < eps / 4 :=
    hyR_lim (Metric.ball_mem_nhds yR (by positivity))
  obtain ⟨k, hxj_lt, hc_dist, hy_dist⟩ := (hev_xj.and (hev_c.and hev_y)).exists
  have hck_bv : BoundedVariationOn (chainFunc (chi k) (phi k)) (Icc a b) := by
    have h0 := (chi k).left_eq
    have hn := (chi k).right_eq
    have hstep := eVariationOn_chainFunc_Icc_le (chi k) (hchain k) (Nat.zero_le (chi k).n) le_rfl
    change eVariationOn (chainFunc (chi k) (phi k))
        (Icc ((chi k).pts 0) ((chi k).pts (Fin.last (chi k).n))) ≤
      eVariationOn F (Icc ((chi k).pts 0) ((chi k).pts (Fin.last (chi k).n))) at hstep
    rw [h0, hn] at hstep
    exact ne_top_of_le_ne_top hF.2.1 hstep
  have hdist_chain : dist (chainFunc (chi k) (phi k) beta) (phi k (jR k)) ≤
      rightQuasiMod (varFunc F a b) a b xi (beta - xi) := by
    have h1 : dist (chainFunc (chi k) (phi k) beta) (phi k (jR k)) ≤
        totalVar (chainFunc (chi k) (phi k)) ((chi k).pts (jR k)) beta := by
      rw [dist_comm, ← chainFunc_pts (chi k) (phi k) (jR k), totalVar_def, dist_edist]
      exact ENNReal.toReal_mono
        (hck_bv.mono (Icc_subset_Icc (hxi.1.le.trans (hjR_gt k).le) hbeta_lt_b.le))
        (eVariationOn.edist_le _ ⟨le_rfl, hxj_lt.le⟩ ⟨hxj_lt.le, le_rfl⟩)
    exact h1.trans (lemma_var_chain_right hF (chi k) (hchain k) hxi.1.le (hjR_gt k)
      hxj_lt.le hbeta_lt_b.le)
  calc
    dist (rightLimOn s xi) yR ≤
        dist (rightLimOn s xi) (s beta) +
          (dist (s beta) (chainFunc (chi k) (phi k) beta) +
            (dist (chainFunc (chi k) (phi k) beta) (phi k (jR k)) + dist (phi k (jR k)) yR)) :=
      (dist_triangle _ _ _).trans
        (add_le_add le_rfl ((dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))))
    _ ≤ eps / 4 + (eps / 4 + (eps / 4 + eps / 4)) := by
      rw [dist_comm (rightLimOn s xi) (s beta), dist_comm (s beta) (chainFunc (chi k) (phi k) beta)]
      linarith
    _ = eps := by ring

/-- Symmetric left-sided version: if chain functions $c_k = c_{\chi_k, \phi_k}$ of $F$ converge
pointwise on $[a, b]$ to a metric selection $s$ with $\lvert \chi_k \rvert \to 0$ and have nodes
$x_{j_k} < \xi$ with $x_{j_k} \to \xi$ and $\phi_k(j_k) \to y^-$, then $s(\xi-) = y^-$. -/
private lemma leftLimOn_eq_of_chain_nodes [CompleteSpace E]
    {F : ℝ → NonemptyCompacts E} {a b xi : ℝ}
    (hF : IsInClassF F a b) (hxi : xi ∈ Ioo a b)
    {s : ℝ → E} (hs : IsMetricSelection F a b s)
    {chi : ℕ → Partition a b} {phi : ∀ k, Fin ((chi k).n + 1) → E}
    (hchain : ∀ k, isMetricChain (fun i ↦ F ((chi k).pts i)) (phi k))
    (hmesh : Tendsto (fun k ↦ mesh (chi k)) atTop (𝓝 0))
    (hconv : ∀ x ∈ Icc a b, Tendsto (fun k ↦ chainFunc (chi k) (phi k) x) atTop (𝓝 (s x)))
    {jL : ∀ k, Fin ((chi k).n + 1)}
    (hjL_lt : ∀ k, (chi k).pts (jL k) < xi)
    (hjL_lim : Tendsto (fun k ↦ (chi k).pts (jL k)) atTop (𝓝 xi))
    {yL : E} (hyL_lim : Tendsto (fun k ↦ phi k (jL k)) atTop (𝓝 yL)) :
    leftLimOn s xi = yL := by
  have hs_bv : BoundedVariationOn s (Icc a b) := (result_metrSel_inheritVariation hF hs).1
  refine eq_of_forall_dist_le fun eps heps ↦ ?_
  have hv_bv : BoundedVariationOn (varFunc F a b) (Icc a b) :=
    boundedVariationOn_varFunc hF.2.1 hF.1.le
  have hq_lim := tendsto_leftQuasiMod_zero hv_bv ⟨hxi.1, hxi.2.le⟩
  obtain ⟨delta1, hdelta1_pos, hdelta1⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hq_lim (eps / 4) (by positivity)
  have hs_lim := tendsto_leftLimOn hs_bv ⟨hxi.1, hxi.2.le⟩
  obtain ⟨delta2, hdelta2_pos, hdelta2⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hs_lim (eps / 4) (by positivity)
  let delta := min (delta1 / 3) (min (delta2 / 2) ((xi - a) / 2))
  have hdelta_pos : 0 < delta :=
    lt_min (by positivity) (lt_min (by positivity) (by linarith [hxi.1]))
  let alpha := xi - delta
  have halpha_lt : alpha < xi := sub_lt_self xi hdelta_pos
  have ha_lt_alpha : a < alpha := by
    dsimp [alpha, delta]
    linarith [min_le_right (delta1 / 3) (min (delta2 / 2) ((xi - a) / 2)),
      min_le_right (delta2 / 2) ((xi - a) / 2), hxi.1]
  have halpha_ab : alpha ∈ Icc a b := ⟨ha_lt_alpha.le, halpha_lt.le.trans hxi.2.le⟩
  have hs_alpha : dist (s alpha) (leftLimOn s xi) < eps / 4 := by
    apply hdelta2 halpha_lt
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr halpha_lt), neg_sub]
    have : xi - alpha = delta := sub_sub_cancel xi delta
    rw [this]
    dsimp [delta]
    linarith [min_le_right (delta1 / 3) (min (delta2 / 2) ((xi - a) / 2)),
      min_le_left (delta2 / 2) ((xi - a) / 2)]
  have hev_xj : ∀ᶠ k in atTop, alpha < (chi k).pts (jL k) :=
    hjL_lim (Ioi_mem_nhds halpha_lt)
  have hev_mesh : ∀ᶠ k in atTop, mesh (chi k) < delta := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hmesh delta hdelta_pos)] with k hk
    have hmesh_nonneg : 0 ≤ mesh (chi k) :=
      le_trans (sub_nonneg.mpr ((chi k).strictMono.monotone (Fin.castSucc_le_succ _)))
        (Finset.le_sup' (fun i : Fin (chi k).n ↦ (chi k).pts i.succ - (chi k).pts i.castSucc)
          (Finset.mem_univ ⟨0, (chi k).n_pos⟩))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hmesh_nonneg] at hk
  have hev_c : ∀ᶠ k in atTop, dist (chainFunc (chi k) (phi k) alpha) (s alpha) < eps / 4 :=
    (hconv alpha halpha_ab) (Metric.ball_mem_nhds (s alpha) (by positivity))
  have hev_y : ∀ᶠ k in atTop, dist (phi k (jL k)) yL < eps / 4 :=
    hyL_lim (Metric.ball_mem_nhds yL (by positivity))
  obtain ⟨k, halpha_lt_xj, hmk, hc_dist, hy_dist⟩ :=
    (hev_xj.and (hev_mesh.and (hev_c.and hev_y))).exists
  have hck_bv : BoundedVariationOn (chainFunc (chi k) (phi k)) (Icc a b) := by
    have h0 := (chi k).left_eq
    have hn := (chi k).right_eq
    have hstep := eVariationOn_chainFunc_Icc_le (chi k) (hchain k) (Nat.zero_le (chi k).n) le_rfl
    change eVariationOn (chainFunc (chi k) (phi k))
        (Icc ((chi k).pts 0) ((chi k).pts (Fin.last (chi k).n))) ≤
      eVariationOn F (Icc ((chi k).pts 0) ((chi k).pts (Fin.last (chi k).n))) at hstep
    rw [h0, hn] at hstep
    exact ne_top_of_le_ne_top hF.2.1 hstep
  have hdist_chain : dist (chainFunc (chi k) (phi k) alpha) (phi k (jL k)) ≤
      leftQuasiMod (varFunc F a b) a b xi (xi - alpha + mesh (chi k)) := by
    have h1 : dist (chainFunc (chi k) (phi k) alpha) (phi k (jL k)) ≤
        totalVar (chainFunc (chi k) (phi k)) alpha ((chi k).pts (jL k)) := by
      rw [← chainFunc_pts (chi k) (phi k) (jL k), totalVar_def, dist_edist]
      exact ENNReal.toReal_mono
        (hck_bv.mono (Icc_subset_Icc ha_lt_alpha.le ((hjL_lt k).le.trans hxi.2.le)))
        (eVariationOn.edist_le _ ⟨le_rfl, halpha_lt_xj.le⟩ ⟨halpha_lt_xj.le, le_rfl⟩)
    exact h1.trans (lemma_var_chain_left hF (chi k) (hchain k) ha_lt_alpha.le halpha_lt_xj.le
      (hjL_lt k) hxi.2.le)
  have hq_lt : leftQuasiMod (varFunc F a b) a b xi (xi - alpha + mesh (chi k)) < eps / 4 := by
    have hpos_arg : 0 < xi - alpha + mesh (chi k) := by
      have : 0 ≤ mesh (chi k) :=
        le_trans (sub_nonneg.mpr ((chi k).strictMono.monotone (Fin.castSucc_le_succ _)))
          (Finset.le_sup' (fun i : Fin (chi k).n ↦ (chi k).pts i.succ - (chi k).pts i.castSucc)
            (Finset.mem_univ ⟨0, (chi k).n_pos⟩))
      linarith
    have hlt_d1 : xi - alpha + mesh (chi k) < delta1 := by
      have hdiff : xi - alpha = delta := sub_sub_cancel xi delta
      dsimp [delta] at hdiff hmk ⊢
      linarith [min_le_left (delta1 / 3) (min (delta2 / 2) ((xi - a) / 2))]
    have hq_dist := hdelta1 hpos_arg (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos_arg]; exact hlt_d1)
    have hq_nonneg : 0 ≤ leftQuasiMod (varFunc F a b) a b xi (xi - alpha + mesh (chi k)) := by
      have hbdd : BddAbove {d : ℝ |
          ∃ x ∈ Ico (xi - (xi - alpha + mesh (chi k))) xi ∩ Icc a b,
          dist (leftLimOn (varFunc F a b) xi) (varFunc F a b x) = d} := by
        refine ⟨|leftLimOn (varFunc F a b) xi| + totalVar F a b, ?_⟩
        rintro _ ⟨x, hxmem, rfl⟩
        have hv_nonneg : 0 ≤ varFunc F a b x := by
          rw [varFunc_def, variationOnFromTo.eq_of_le _ _ hxmem.2.1]; exact ENNReal.toReal_nonneg
        have hv_le : varFunc F a b x ≤ totalVar F a b := by
          rw [varFunc_def, totalVar_def, variationOnFromTo.eq_of_le _ _ hxmem.2.1]
          exact ENNReal.toReal_mono hF.2.1 (eVariationOn.mono _ inter_subset_left)
        have habs := abs_sub (leftLimOn (varFunc F a b) xi) (varFunc F a b x)
        rw [abs_of_nonneg hv_nonneg] at habs
        rw [Real.dist_eq]
        linarith
      have h0_nonneg : 0 ≤ mesh (chi k) :=
        le_trans (sub_nonneg.mpr ((chi k).strictMono.monotone (Fin.castSucc_le_succ _)))
          (Finset.le_sup' (fun i : Fin (chi k).n ↦ (chi k).pts i.succ - (chi k).pts i.castSucc)
            (Finset.mem_univ ⟨0, (chi k).n_pos⟩))
      exact dist_nonneg.trans
        (le_csSup hbdd ⟨alpha, ⟨⟨by linarith, halpha_lt⟩, halpha_ab⟩, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hq_nonneg] at hq_dist
    exact hq_dist
  calc
    dist (leftLimOn s xi) yL ≤
        dist (leftLimOn s xi) (s alpha) +
          (dist (s alpha) (chainFunc (chi k) (phi k) alpha) +
            (dist (chainFunc (chi k) (phi k) alpha) (phi k (jL k)) + dist (phi k (jL k)) yL)) :=
      (dist_triangle _ _ _).trans
        (add_le_add le_rfl ((dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))))
    _ ≤ eps / 4 + (eps / 4 + (eps / 4 + eps / 4)) := by
      rw [dist_comm (leftLimOn s xi) (s alpha),
        dist_comm (s alpha) (chainFunc (chi k) (phi k) alpha)]
      linarith
    _ = eps := by ring

/-- Partition of $[a, b]$ having two adjacent grid nodes $x_{j^-} = x^-$ and $x_{j^+} = x^+$
($j^+ = j^- + 1$) with $a < x^- < x^+ < b$, and $k + 1$ uniform subintervals on each
nondegenerate outer segment $[a, x^-]$ and $[x^+, b]$. -/
private def straddlePartition (a b xm xp : ℝ) (haxm : a < xm) (hmxp : xm < xp) (hxpb : xp < b)
    (k : ℕ) : Partition a b where
  n := (k + 1) + 1 + (k + 1)
  n_pos := by omega
  pts i :=
    if i.1 ≤ k + 1 then
      a + (i.1 : ℝ) * ((xm - a) / (k + 1 : ℝ))
    else
      xp + ((i.1 - (k + 2) : ℕ) : ℝ) * ((b - xp) / (k + 1 : ℝ))
  strictMono i j hij := by
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    have hmidL : a + (k + 1 : ℝ) * ((xm - a) / (k + 1 : ℝ)) = xm := by
      rw [mul_div_cancel₀ _ hk]; ring
    by_cases hj : j.1 ≤ k + 1
    · have hi : i.1 ≤ k + 1 := (Nat.lt_of_lt_of_le hij hj).le
      simp only [ite_eq_left hi, ite_eq_left hj]
      exact add_lt_add_right
        (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (div_pos (sub_pos.mpr haxm) (by positivity)))
        a
    · by_cases hi : i.1 ≤ k + 1
      · simp only [ite_eq_left hi, ite_eq_right hj]
        have hi_cast : (i.1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast hi
        have hle : a + (i.1 : ℝ) * ((xm - a) / (k + 1 : ℝ)) ≤ xm :=
          (add_le_add_right
            (mul_le_mul_of_nonneg_right hi_cast
              (div_nonneg (sub_nonneg.mpr haxm.le) (by positivity)))
            a).trans_eq hmidL
        have hge : xp ≤ xp + ((j.1 - (k + 2) : ℕ) : ℝ) * ((b - xp) / (k + 1 : ℝ)) :=
          le_add_of_nonneg_right
            (mul_nonneg (Nat.cast_nonneg _)
              (div_nonneg (sub_nonneg.mpr hxpb.le) (by positivity)))
        linarith
      · simp only [ite_eq_right hi, ite_eq_right hj]
        have hsub : i.1 - (k + 2) < j.1 - (k + 2) := by omega
        exact add_lt_add_right
          (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hsub)
            (div_pos (sub_pos.mpr hxpb) (by positivity)))
          xp
  left_eq := by simp
  right_eq := by
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    have hgt : ¬ ((k + 1) + 1 + (k + 1) ≤ k + 1) := by omega
    simp only [Fin.val_last, ite_eq_right hgt]
    have hsub : ((k + 1) + 1 + (k + 1) - (k + 2) : ℕ) = k + 1 := by omega
    rw [hsub]
    push_cast
    rw [mul_div_cancel₀ _ hk]
    ring

private lemma pts_straddlePartition_left (a b xm xp : ℝ) (haxm : a < xm) (hmxp : xm < xp)
    (hxpb : xp < b) (k : ℕ) :
    (straddlePartition a b xm xp haxm hmxp hxpb k).pts
        ⟨k + 1, by dsimp [straddlePartition]; omega⟩ = xm := by
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  dsimp [straddlePartition]
  rw [ite_eq_left (le_refl (k + 1))]
  push_cast
  rw [mul_div_cancel₀ _ hk]
  ring

private lemma pts_straddlePartition_right (a b xm xp : ℝ) (haxm : a < xm) (hmxp : xm < xp)
    (hxpb : xp < b) (k : ℕ) :
    (straddlePartition a b xm xp haxm hmxp hxpb k).pts
        ⟨k + 2, by dsimp [straddlePartition]; omega⟩ = xp := by
  dsimp [straddlePartition]
  rw [ite_eq_right (by omega)]
  simp

private lemma mesh_straddlePartition_le (a b xm xp : ℝ) (haxm : a < xm) (hmxp : xm < xp)
    (hxpb : xp < b) (k : ℕ) :
    mesh (straddlePartition a b xm xp haxm hmxp hxpb k) ≤
      max ((b - a) / (k + 1 : ℝ)) (xp - xm) := by
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  have hmidL : a + ((k : ℝ) + 1) * ((xm - a) / ((k : ℝ) + 1)) = xm := by
    rw [mul_div_cancel₀ _ hk]; ring
  rw [mesh_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  dsimp [straddlePartition]
  by_cases hi1 : i.1 + 1 ≤ k + 1
  · have hi0 : i.1 ≤ k + 1 := by omega
    simp only [ite_eq_left hi1, ite_eq_left hi0, Nat.cast_add, Nat.cast_one]
    have hdiff : (a + ((i.1 : ℝ) + 1) * ((xm - a) / ((k : ℝ) + 1))) -
        (a + (i.1 : ℝ) * ((xm - a) / ((k : ℝ) + 1))) = (xm - a) / ((k : ℝ) + 1) := by ring
    rw [hdiff]
    exact le_trans (div_le_div_of_nonneg_right (by linarith) (by positivity)) (le_max_left _ _)
  · by_cases hi0 : i.1 ≤ k + 1
    · have hieq : i.1 = k + 1 := by omega
      simp only [hieq]
      rw [ite_eq_right (by omega), ite_eq_left (le_refl _)]
      have hsub : (k + 1 + 1 - (k + 2) : ℕ) = 0 := by omega
      rw [hsub]
      push_cast
      rw [zero_mul, add_zero, hmidL]
      exact le_max_right _ _
    · simp only [ite_eq_right hi1, ite_eq_right hi0]
      have hsub : ((i.1 + 1 - (k + 2) : ℕ) : ℝ) = ((i.1 - (k + 2) : ℕ) : ℝ) + 1 := by
        have : i.1 + 1 - (k + 2) = (i.1 - (k + 2)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      rw [hsub]
      have hdiff : (xp + (((i.1 - (k + 2) : ℕ) : ℝ) + 1) * ((b - xp) / (k + 1 : ℝ))) -
          (xp + ((i.1 - (k + 2) : ℕ) : ℝ) * ((b - xp) / (k + 1 : ℝ))) =
          (b - xp) / (k + 1 : ℝ) := by ring
      rw [hdiff]
      exact le_trans (div_le_div_of_nonneg_right (by linarith) (by positivity)) (le_max_left _ _)

/-- Existence of a metric chain on `straddlePartition` taking prescribed values `ym` at `k + 1`
and `yp` at `k + 2` whenever `(ym, yp) ∈ metricPairs (F xm) (F xp)`. -/
private lemma exists_straddleChain {F : ℝ → NonemptyCompacts E} {a b xm xp : ℝ}
    (haxm : a < xm) (hmxp : xm < xp) (hxpb : xp < b) (k : ℕ) {ym yp : E}
    (hpair : (ym, yp) ∈ metricPairs (F xm : Set E) (F xp : Set E)) :
    ∃ phi : Fin ((straddlePartition a b xm xp haxm hmxp hxpb k).n + 1) → E,
      isMetricChain (fun i ↦ F ((straddlePartition a b xm xp haxm hmxp hxpb k).pts i)) phi ∧
      phi ⟨k + 1, by dsimp [straddlePartition]; omega⟩ = ym ∧
      phi ⟨k + 2, by dsimp [straddlePartition]; omega⟩ = yp := by
  let chi := straddlePartition a b xm xp haxm hmxp hxpb k
  let jL : Fin (chi.n + 1) := ⟨k + 1, by dsimp [chi, straddlePartition]; omega⟩
  let jR : Fin (chi.n + 1) := ⟨k + 2, by dsimp [chi, straddlePartition]; omega⟩
  have hjL_pt : chi.pts jL = xm := pts_straddlePartition_left a b xm xp haxm hmxp hxpb k
  have hjR_pt : chi.pts jR = xp := pts_straddlePartition_right a b xm xp haxm hmxp hxpb k
  obtain ⟨phiL, hchainL, hphiL_j⟩ := exists_metricChain_through
    (fun i ↦ F (chi.pts i)) jL (hjL_pt ▸ (mem_metricPairs_iff.mp hpair).1)
  obtain ⟨phiR, hchainR, hphiR_j⟩ := exists_metricChain_through
    (fun i ↦ F (chi.pts i)) jR (hjR_pt ▸ (mem_metricPairs_iff.mp hpair).2.1)
  let phi : Fin (chi.n + 1) → E := fun i ↦ if i.1 ≤ k + 1 then phiL i else phiR i
  refine ⟨phi, isMetricChain_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_, ?_⟩
  · dsimp [phi]
    split_ifs
    · exact (isMetricChain_iff.mp hchainL).1 i
    · exact (isMetricChain_iff.mp hchainR).1 i
  · dsimp [phi]
    by_cases hi1 : i.1 + 1 ≤ k + 1
    · have hi0 : i.1 ≤ k + 1 := by omega
      rw [ite_eq_left hi0, ite_eq_left hi1]
      exact (isMetricChain_iff.mp hchainL).2 i
    · by_cases hi0 : i.1 ≤ k + 1
      · have hieq : i.1 = k + 1 := by omega
        rw [ite_eq_left hi0, ite_eq_right hi1]
        have hcs : i.castSucc = jL := Fin.ext hieq
        have hsc : i.succ = jR := Fin.ext (by simp only [Fin.val_succ, hieq]; rfl)
        rw [hcs, hsc, hphiL_j, hphiR_j, hjL_pt, hjR_pt]
        exact hpair
      · rw [ite_eq_right hi0, ite_eq_right hi1]
        exact (isMetricChain_iff.mp hchainR).2 i
  · dsimp [phi, jL]
    rw [ite_eq_left (le_refl _)]
    exact hphiL_j
  · dsimp [phi, jR]
    rw [ite_eq_right (by omega)]
    exact hphiR_j

end MainProofHelpers

/-! ### Main Inclusions and Characterization Theorem (`Theorem_MainResult`) -/

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- First inclusion (`Prop_FirstInclusion`): if $F \in \mathcal{F}[a, b]$ satisfies Property 2 at
$\xi \in (a, b)$, then $\frac{1}{2} F(\xi-) \oplus \frac{1}{2} F(\xi+) \subseteq A_F(\xi)$. -/
theorem prop_firstInclusion {F : ℝ → NonemptyCompacts E} {a b xi : ℝ}
    (hF : IsInClassF F a b) (hxi : xi ∈ Ioo a b) (hprop2 : HasProperty2 F a b xi) :
    metricLinearComb2 (1 / 2 : ℝ) (1 / 2 : ℝ)
      (leftLimOn F xi) (rightLimOn F xi) ⊆ limitSet F a b xi := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro z hz
  obtain ⟨yL, yR, hyLR, rfl⟩ := mem_metricLinearComb2_iff.mp hz
  obtain ⟨xm₀, xp₀, ym₀, yp₀, hmem₀, hxm₀_lim, hxp₀_lim, hym₀_lim, hyp₀_lim⟩ :=
    (hasProperty2_iff.mp hprop2) (yL, yR) hyLR
  have hev_strict : ∀ᶠ k in atTop, a < xm₀ k ∧ xp₀ k < b :=
    Filter.Eventually.and (hxm₀_lim (Ioi_mem_nhds hxi.1)) (hxp₀_lim (Iio_mem_nhds hxi.2))
  obtain ⟨φ, hφ_mono, hφ_strict⟩ := Filter.extraction_of_frequently_atTop hev_strict.frequently
  let xm : ℕ → ℝ := fun k ↦ xm₀ (φ k)
  let xp : ℕ → ℝ := fun k ↦ xp₀ (φ k)
  let ym : ℕ → E := fun k ↦ ym₀ (φ k)
  let yp : ℕ → E := fun k ↦ yp₀ (φ k)
  have hmem := fun k ↦ hmem₀ (φ k)
  have hxm_lim := hxm₀_lim.comp hφ_mono.tendsto_atTop
  have hxp_lim := hxp₀_lim.comp hφ_mono.tendsto_atTop
  have hym_lim := hym₀_lim.comp hφ_mono.tendsto_atTop
  have hyp_lim := hyp₀_lim.comp hφ_mono.tendsto_atTop
  let chi : ℕ → Partition a b := fun k ↦
    straddlePartition a b (xm k) (xp k) (hφ_strict k).1 ((hmem k).1.2.trans (hmem k).2.1.1)
      (hφ_strict k).2 k
  have hchain_ex : ∀ k, ∃ phi : Fin ((chi k).n + 1) → E,
      isMetricChain (fun i ↦ F ((chi k).pts i)) phi ∧
      phi ⟨k + 1, by dsimp [chi, straddlePartition]; omega⟩ = ym k ∧
      phi ⟨k + 2, by dsimp [chi, straddlePartition]; omega⟩ = yp k := fun k ↦
    exists_straddleChain (hφ_strict k).1 ((hmem k).1.2.trans (hmem k).2.1.1)
      (hφ_strict k).2 k (hmem k).2.2
  choose phi hchain hphiL hphiR using hchain_ex
  have hmesh_lim : Tendsto (fun k ↦ mesh (chi k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ ?_)
      (g := fun k : ℕ ↦ max ((b - a) / ((k : ℝ) + 1)) (xp k - xm k)) (fun k ↦ ?_) ?_
    · exact le_trans (sub_nonneg.mpr ((chi k).strictMono.monotone (Fin.castSucc_le_succ _)))
        (Finset.le_sup' (fun i : Fin (chi k).n ↦ (chi k).pts i.succ - (chi k).pts i.castSucc)
          (Finset.mem_univ ⟨0, (chi k).n_pos⟩))
    · exact mesh_straddlePartition_le a b (xm k) (xp k)
        (hφ_strict k).1 ((hmem k).1.2.trans (hmem k).2.1.1) (hφ_strict k).2 k
    · have h1 : Tendsto (fun k : ℕ ↦ (b - a) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun k : ℕ ↦ xp k - xm k) atTop (𝓝 0) := by
        simpa [sub_self] using hxp_lim.sub hxm_lim
      simpa [max_self] using h1.max h2
  let c : ℕ → ℝ → E := fun k ↦ chainFunc (chi k) (phi k)
  have hbound_a : ∀ k, ‖c k a‖ ≤ setNorm (F a) := by
    intro k
    have h0 := (chi k).left_eq
    have ha_eq : c k a = phi k 0 := by
      calc
        c k a = chainFunc (chi k) (phi k) ((chi k).pts 0) := by rw [h0]
        _ = phi k 0 := chainFunc_pts (chi k) (phi k) 0
    rw [ha_eq, setNorm_def]
    have hmem_a : phi k 0 ∈ (F a : Set E) := by
      have hm := (isMetricChain_iff.mp (hchain k)).1 0
      rwa [h0] at hm
    have hfin : Metric.hausdorffEDist (F a : Set E) {0} ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (F a).nonempty (singleton_nonempty 0) (F a).isCompact.isBounded
        isCompact_singleton.isBounded
    calc
      ‖phi k 0‖ = dist (phi k 0) 0 := (dist_zero_right _).symm
      _ = Metric.infDist (phi k 0) {0} := Metric.infDist_singleton.symm
      _ ≤ Metric.hausdorffDist (F a : Set E) {0} :=
        Metric.infDist_le_hausdorffDist_of_mem hmem_a hfin
  obtain ⟨V, hV⟩ := WithTop.ne_top_iff_exists.mp hF.2.1
  have hevar_le : ∀ k, eVariationOn (c k) (Icc a b) ≤ V := by
    intro k
    have h0 := (chi k).left_eq
    have hn := (chi k).right_eq
    have hstep := eVariationOn_chainFunc_Icc_le (chi k) (hchain k) (Nat.zero_le (chi k).n) le_rfl
    change eVariationOn (c k) (Icc ((chi k).pts 0) ((chi k).pts (Fin.last (chi k).n))) ≤
      eVariationOn F (Icc ((chi k).pts 0) ((chi k).pts (Fin.last (chi k).n))) at hstep
    rw [h0, hn, ← hV] at hstep
    exact hstep
  obtain ⟨ψ, s, hψ_mono, -, hconv, -, -⟩ :=
    BoundedVariationOn.exists_subseq_tendsto_Icc hbound_a hevar_le
  have hs_met : IsMetricSelection F a b s :=
    tendsto_chainFunc_isMetricSelection hF (fun m ↦ hchain (ψ m))
      (hmesh_lim.comp hψ_mono.tendsto_atTop) hconv
  let jL : ∀ m, Fin ((chi (ψ m)).n + 1) := fun m ↦
    ⟨ψ m + 1, by dsimp [chi, straddlePartition]; omega⟩
  let jR : ∀ m, Fin ((chi (ψ m)).n + 1) := fun m ↦
    ⟨ψ m + 2, by dsimp [chi, straddlePartition]; omega⟩
  have hjL_pt : ∀ m, (chi (ψ m)).pts (jL m) = xm (ψ m) := fun m ↦
    pts_straddlePartition_left a b (xm (ψ m)) (xp (ψ m))
      (hφ_strict (ψ m)).1 ((hmem (ψ m)).1.2.trans (hmem (ψ m)).2.1.1) (hφ_strict (ψ m)).2 (ψ m)
  have hjR_pt : ∀ m, (chi (ψ m)).pts (jR m) = xp (ψ m) := fun m ↦
    pts_straddlePartition_right a b (xm (ψ m)) (xp (ψ m))
      (hφ_strict (ψ m)).1 ((hmem (ψ m)).1.2.trans (hmem (ψ m)).2.1.1) (hφ_strict (ψ m)).2 (ψ m)
  have hs_leftLim : leftLimOn s xi = yL :=
    leftLimOn_eq_of_chain_nodes hF hxi hs_met (fun m ↦ hchain (ψ m))
      (hmesh_lim.comp hψ_mono.tendsto_atTop) hconv
      (fun m ↦ (hjL_pt m).symm ▸ (hmem (ψ m)).1.2)
      ((hxm_lim.comp hψ_mono.tendsto_atTop).congr fun m ↦ (hjL_pt m).symm)
      ((hym_lim.comp hψ_mono.tendsto_atTop).congr fun m ↦ (hphiL (ψ m)).symm)
  have hs_rightLim : rightLimOn s xi = yR :=
    rightLimOn_eq_of_chain_nodes hF hxi hs_met (fun m ↦ hchain (ψ m)) hconv
      (fun m ↦ (hjR_pt m).symm ▸ (hmem (ψ m)).2.1.1)
      ((hxp_lim.comp hψ_mono.tendsto_atTop).congr fun m ↦ (hjR_pt m).symm)
      ((hyp_lim.comp hψ_mono.tendsto_atTop).congr fun m ↦ (hphiR (ψ m)).symm)
  exact mem_limitSet_iff.mpr ⟨s, hs_met, by rw [hs_leftLim, hs_rightLim, smul_add]⟩

/-- Second inclusion (`Propos_SecondInclusion`): if $F \in \mathcal{F}[a, b]$ satisfies Property 1
and Property 2 at $\xi \in (a, b)$, then
$A_F(\xi) \subseteq \frac{1}{2} F(\xi-) \oplus \frac{1}{2} F(\xi+)$. -/
theorem propos_secondInclusion {F : ℝ → NonemptyCompacts E} {a b xi : ℝ}
    (hF : IsInClassF F a b) (hxi : xi ∈ Ioo a b)
    (hprop1 : HasProperty1 F xi) (_hprop2 : HasProperty2 F a b xi) :
    limitSet F a b xi ⊆
      metricLinearComb2 (1 / 2 : ℝ) (1 / 2 : ℝ)
        (leftLimOn F xi) (rightLimOn F xi) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro z hz
  obtain ⟨s, hs, rfl⟩ := mem_limitSet_iff.mp hz
  refine mem_metricLinearComb2_iff.mpr ⟨leftLimOn s xi, rightLimOn s xi, ?_, (smul_add _ _ _).symm⟩
  obtain ⟨-, chi, phi, hchain, hmesh, hconv⟩ := isMetricSelection_iff.mp hs
  by_cases hfreq_not : ∃ᶠ n in atTop, xi ∉ Set.range (chi n).pts
  · obtain ⟨ψ1, hψ1_mono, hψ1_not⟩ := Filter.extraction_of_frequently_atTop hfreq_not
    have hex_m : ∀ k, ∃ m : Fin (chi (ψ1 k)).n,
        xi ∈ Ico ((chi (ψ1 k)).pts m.castSucc) ((chi (ψ1 k)).pts m.succ) := fun k ↦
      exists_subinterval_of_mem_Ico (chi (ψ1 k)) hxi.1.le hxi.2
    choose m hm using hex_m
    let xm : ℕ → ℝ := fun k ↦ (chi (ψ1 k)).pts (m k).castSucc
    let xp : ℕ → ℝ := fun k ↦ (chi (ψ1 k)).pts (m k).succ
    let ym : ℕ → E := fun k ↦ phi (ψ1 k) (m k).castSucc
    let yp : ℕ → E := fun k ↦ phi (ψ1 k) (m k).succ
    have hxm_lt : ∀ k, xm k < xi := fun k ↦
      lt_of_le_of_ne (hm k).1 fun heq ↦ hψ1_not k ⟨(m k).castSucc, heq⟩
    have hxm_ge_a : ∀ k, a ≤ xm k := fun k ↦ by
      have h0 := (chi (ψ1 k)).strictMono.monotone (Fin.zero_le (m k).castSucc)
      rwa [(chi (ψ1 k)).left_eq] at h0
    have hxp_le_b : ∀ k, xp k ≤ b := fun k ↦ by
      have h1 := (chi (ψ1 k)).strictMono.monotone (Fin.le_last (m k).succ)
      rwa [(chi (ψ1 k)).right_eq] at h1
    have hxm_lim : Tendsto xm atTop (𝓝 xi) := by
      rw [Metric.tendsto_atTop]
      intro eps heps
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hmesh.comp hψ1_mono.tendsto_atTop) eps heps
      refine ⟨N, fun k hk ↦ ?_⟩
      have hstep : xp k - xm k ≤ mesh (chi (ψ1 k)) :=
        Finset.le_sup'
          (fun i : Fin (chi (ψ1 k)).n ↦ (chi (ψ1 k)).pts i.succ - (chi (ψ1 k)).pts i.castSucc)
          (Finset.mem_univ (m k))
      have hmesh_nonneg : 0 ≤ mesh (chi (ψ1 k)) :=
        le_trans
          (sub_nonneg.mpr ((chi (ψ1 k)).strictMono.monotone (Fin.castSucc_le_succ _)))
          (Finset.le_sup'
            (fun i : Fin (chi (ψ1 k)).n ↦ (chi (ψ1 k)).pts i.succ - (chi (ψ1 k)).pts i.castSucc)
            (Finset.mem_univ ⟨0, (chi (ψ1 k)).n_pos⟩))
      have hNk := hN k hk
      dsimp only [Function.comp] at hNk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hmesh_nonneg] at hNk
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hxm_lt k)), neg_sub]
      linarith [(hm k).2]
    have hxp_lim : Tendsto xp atTop (𝓝 xi) := by
      rw [Metric.tendsto_atTop]
      intro eps heps
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hmesh.comp hψ1_mono.tendsto_atTop) eps heps
      refine ⟨N, fun k hk ↦ ?_⟩
      have hstep : xp k - xm k ≤ mesh (chi (ψ1 k)) :=
        Finset.le_sup'
          (fun i : Fin (chi (ψ1 k)).n ↦ (chi (ψ1 k)).pts i.succ - (chi (ψ1 k)).pts i.castSucc)
          (Finset.mem_univ (m k))
      have hmesh_nonneg : 0 ≤ mesh (chi (ψ1 k)) :=
        le_trans
          (sub_nonneg.mpr ((chi (ψ1 k)).strictMono.monotone (Fin.castSucc_le_succ _)))
          (Finset.le_sup'
            (fun i : Fin (chi (ψ1 k)).n ↦ (chi (ψ1 k)).pts i.succ - (chi (ψ1 k)).pts i.castSucc)
            (Finset.mem_univ ⟨0, (chi (ψ1 k)).n_pos⟩))
      have hNk := hN k hk
      dsimp only [Function.comp] at hNk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hmesh_nonneg] at hNk
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hm k).2)]
      linarith [(hm k).1]
    obtain ⟨pL, -, θ1, hθ1_mono, hθ1_lim⟩ :=
      hF.2.2.tendsto_subseq (x := fun k ↦ (xm k, ym k)) fun k ↦
        mem_svfGraph_iff.mpr ⟨⟨hxm_ge_a k, (hxm_lt k).le.trans hxi.2.le⟩,
          (isMetricChain_iff.mp (hchain (ψ1 k))).1 (m k).castSucc⟩
    obtain ⟨pR, -, θ2, hθ2_mono, hθ2_lim⟩ :=
      hF.2.2.tendsto_subseq (x := fun r ↦ (xp (θ1 r), yp (θ1 r))) fun r ↦
        mem_svfGraph_iff.mpr ⟨⟨hxi.1.le.trans (hm (θ1 r)).2.le, hxp_le_b (θ1 r)⟩,
          (isMetricChain_iff.mp (hchain (ψ1 (θ1 r)))).1 (m (θ1 r)).succ⟩
    let θ : ℕ → ℕ := fun r ↦ θ1 (θ2 r)
    have hθ_mono : StrictMono θ := hθ1_mono.comp hθ2_mono
    have hym_lim : Tendsto (fun r ↦ ym (θ r)) atTop (𝓝 pL.2) :=
      (continuous_snd.continuousAt.tendsto.comp hθ1_lim).comp hθ2_mono.tendsto_atTop
    have hyp_lim : Tendsto (fun r ↦ yp (θ r)) atTop (𝓝 pR.2) :=
      continuous_snd.continuousAt.tendsto.comp hθ2_lim
    have hFm_lim : Tendsto (fun r ↦ F (xm (θ r))) atTop (𝓝 (leftLimOn F xi)) :=
      (tendsto_leftLimOn hF.2.1 ⟨hxi.1, hxi.2.le⟩).comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨hxm_lim.comp hθ_mono.tendsto_atTop, Eventually.of_forall fun r ↦ hxm_lt (θ r)⟩)
    have hFp_lim : Tendsto (fun r ↦ F (xp (θ r))) atTop (𝓝 (rightLimOn F xi)) :=
      (tendsto_rightLimOn hF.2.1 ⟨hxi.1.le, hxi.2⟩).comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨hxp_lim.comp hθ_mono.tendsto_atTop, Eventually.of_forall fun r ↦ (hm (θ r)).2⟩)
    have hmp_lim : (pL.2, pR.2) ∈
        metricPairs ((leftLimOn F xi : NonemptyCompacts E) : Set E)
          ((rightLimOn F xi : NonemptyCompacts E) : Set E) :=
      lemma_limit_of_mp_is_mp hFm_lim hFp_lim
        (fun r ↦ (isMetricChain_iff.mp (hchain (ψ1 (θ r)))).2 (m (θ r))) hym_lim hyp_lim
    have hs_L : leftLimOn s xi = pL.2 :=
      leftLimOn_eq_of_chain_nodes hF hxi hs (fun r ↦ hchain (ψ1 (θ r)))
        (hmesh.comp (hψ1_mono.comp hθ_mono).tendsto_atTop)
        (fun x hx ↦ (hconv x hx).comp (hψ1_mono.comp hθ_mono).tendsto_atTop)
        (fun r ↦ hxm_lt (θ r)) (hxm_lim.comp hθ_mono.tendsto_atTop) hym_lim
    have hs_R : rightLimOn s xi = pR.2 :=
      rightLimOn_eq_of_chain_nodes hF hxi hs (fun r ↦ hchain (ψ1 (θ r)))
        (fun x hx ↦ (hconv x hx).comp (hψ1_mono.comp hθ_mono).tendsto_atTop)
        (fun r ↦ (hm (θ r)).2) (hxp_lim.comp hθ_mono.tendsto_atTop) hyp_lim
    rwa [hs_L, hs_R]
  · rw [Filter.not_frequently] at hfreq_not
    have hev_in : ∀ᶠ n in atTop, xi ∈ Set.range (chi n).pts := by
      filter_upwards [hfreq_not] with n hn
      exact not_not.mp hn
    obtain ⟨ψ1, hψ1_mono, hψ1_in⟩ :=
      Filter.extraction_of_frequently_atTop hev_in.frequently
    choose j0 hj0 using hψ1_in
    have hj0_pos : ∀ k, 0 < (j0 k).1 := by
      intro k
      by_contra h0
      have hjeq : j0 k = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
      have hpt := hj0 k
      rw [hjeq, (chi (ψ1 k)).left_eq] at hpt
      linarith [hxi.1]
    have hj0_lt : ∀ k, (j0 k).1 < (chi (ψ1 k)).n := by
      intro k
      by_contra hge
      have hjeq : j0 k = Fin.last (chi (ψ1 k)).n := by
        ext
        simp only [Fin.val_last]
        have := (j0 k).isLt
        omega
      have hpt := hj0 k
      rw [hjeq, (chi (ψ1 k)).right_eq] at hpt
      linarith [hxi.2]
    let jL : ∀ k, Fin ((chi (ψ1 k)).n + 1) := fun k ↦
      ⟨(j0 k).1 - 1, by have := hj0_lt k; omega⟩
    let jR : ∀ k, Fin ((chi (ψ1 k)).n + 1) := fun k ↦
      ⟨(j0 k).1 + 1, by have := hj0_lt k; omega⟩
    let xm : ℕ → ℝ := fun k ↦ (chi (ψ1 k)).pts (jL k)
    let xp : ℕ → ℝ := fun k ↦ (chi (ψ1 k)).pts (jR k)
    let ym : ℕ → E := fun k ↦ phi (ψ1 k) (jL k)
    let yc : ℕ → E := fun k ↦ phi (ψ1 k) (j0 k)
    let yp : ℕ → E := fun k ↦ phi (ψ1 k) (jR k)
    have hxm_lt : ∀ k, xm k < xi := fun k ↦ by
      rw [← hj0 k]
      exact (chi (ψ1 k)).strictMono (Fin.mk_lt_mk.mpr (by have := hj0_pos k; omega))
    have hxp_gt : ∀ k, xi < xp k := fun k ↦ by
      rw [← hj0 k]
      exact (chi (ψ1 k)).strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hxm_ge_a : ∀ k, a ≤ xm k := fun k ↦ by
      have h0 := (chi (ψ1 k)).strictMono.monotone (Fin.zero_le (jL k))
      rwa [(chi (ψ1 k)).left_eq] at h0
    have hxp_le_b : ∀ k, xp k ≤ b := fun k ↦ by
      have h1 := (chi (ψ1 k)).strictMono.monotone (Fin.le_last (jR k))
      rwa [(chi (ψ1 k)).right_eq] at h1
    have hxm_lim : Tendsto xm atTop (𝓝 xi) := by
      rw [Metric.tendsto_atTop]
      intro eps heps
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hmesh.comp hψ1_mono.tendsto_atTop) eps heps
      refine ⟨N, fun k hk ↦ ?_⟩
      let idx : Fin (chi (ψ1 k)).n := ⟨(j0 k).1 - 1, by have := hj0_lt k; omega⟩
      have hstep : xi - xm k ≤ mesh (chi (ψ1 k)) := by
        have h1 : idx.castSucc = jL k := rfl
        have h2 : idx.succ = j0 k := Fin.ext (by dsimp [idx]; have := hj0_pos k; omega)
        have hle := Finset.le_sup'
          (fun i : Fin (chi (ψ1 k)).n ↦ (chi (ψ1 k)).pts i.succ - (chi (ψ1 k)).pts i.castSucc)
          (Finset.mem_univ idx)
        rw [h1, h2, hj0 k] at hle
        exact hle
      have hmesh_nonneg : 0 ≤ mesh (chi (ψ1 k)) :=
        le_trans
          (sub_nonneg.mpr ((chi (ψ1 k)).strictMono.monotone (Fin.castSucc_le_succ _)))
          (Finset.le_sup'
            (fun i : Fin (chi (ψ1 k)).n ↦ (chi (ψ1 k)).pts i.succ - (chi (ψ1 k)).pts i.castSucc)
            (Finset.mem_univ ⟨0, (chi (ψ1 k)).n_pos⟩))
      have hNk := hN k hk
      dsimp only [Function.comp] at hNk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hmesh_nonneg] at hNk
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hxm_lt k)), neg_sub]
      linarith
    have hxp_lim : Tendsto xp atTop (𝓝 xi) := by
      rw [Metric.tendsto_atTop]
      intro eps heps
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hmesh.comp hψ1_mono.tendsto_atTop) eps heps
      refine ⟨N, fun k hk ↦ ?_⟩
      let idx : Fin (chi (ψ1 k)).n := ⟨(j0 k).1, hj0_lt k⟩
      have hstep : xp k - xi ≤ mesh (chi (ψ1 k)) := by
        have h1 : idx.castSucc = j0 k := rfl
        have h2 : idx.succ = jR k := Fin.ext rfl
        have hle := Finset.le_sup'
          (fun i : Fin (chi (ψ1 k)).n ↦ (chi (ψ1 k)).pts i.succ - (chi (ψ1 k)).pts i.castSucc)
          (Finset.mem_univ idx)
        rw [h1, h2, hj0 k] at hle
        exact hle
      have hmesh_nonneg : 0 ≤ mesh (chi (ψ1 k)) :=
        le_trans
          (sub_nonneg.mpr ((chi (ψ1 k)).strictMono.monotone (Fin.castSucc_le_succ _)))
          (Finset.le_sup'
            (fun i : Fin (chi (ψ1 k)).n ↦ (chi (ψ1 k)).pts i.succ - (chi (ψ1 k)).pts i.castSucc)
            (Finset.mem_univ ⟨0, (chi (ψ1 k)).n_pos⟩))
      have hNk := hN k hk
      dsimp only [Function.comp] at hNk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hmesh_nonneg] at hNk
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hxp_gt k))]
      linarith
    have hyc_lim : Tendsto yc atTop (𝓝 (s xi)) := by
      have hlim := (hconv xi ⟨hxi.1.le, hxi.2.le⟩).comp hψ1_mono.tendsto_atTop
      have heq : (fun k ↦ chainFunc (chi (ψ1 k)) (phi (ψ1 k)) xi) = yc := by
        ext k
        dsimp [yc]
        rw [← hj0 k, chainFunc_pts]
      rwa [Function.comp_def, heq] at hlim
    have hpairL : ∀ k, (ym k, yc k) ∈ metricPairs (F (xm k) : Set E) (F xi : Set E) := by
      intro k
      let idx : Fin (chi (ψ1 k)).n := ⟨(j0 k).1 - 1, by have := hj0_lt k; omega⟩
      have h1 : idx.castSucc = jL k := rfl
      have h2 : idx.succ = j0 k := Fin.ext (by dsimp [idx]; have := hj0_pos k; omega)
      have hp := (isMetricChain_iff.mp (hchain (ψ1 k))).2 idx
      rw [h1, h2, hj0 k] at hp
      exact hp
    have hpairR : ∀ k, (yc k, yp k) ∈ metricPairs (F xi : Set E) (F (xp k) : Set E) := by
      intro k
      let idx : Fin (chi (ψ1 k)).n := ⟨(j0 k).1, hj0_lt k⟩
      have h1 : idx.castSucc = j0 k := rfl
      have h2 : idx.succ = jR k := Fin.ext rfl
      have hp := (isMetricChain_iff.mp (hchain (ψ1 k))).2 idx
      rw [h1, h2, hj0 k] at hp
      exact hp
    have hsplit_2 :
        (∃ᶠ k in atTop, yc k ∈ ((leftLimOn F xi : NonemptyCompacts E) : Set E)) ∨
        (∃ᶠ k in atTop, yc k ∈ ((rightLimOn F xi : NonemptyCompacts E) : Set E)) := by
      rw [← Filter.frequently_or_distrib]
      refine Frequently.of_forall fun k ↦ ?_
      have hmem : yc k ∈ (F xi : Set E) := (mem_metricPairs_iff.mp (hpairR k)).1
      rw [hasProperty1_iff.mp hprop1] at hmem
      exact hmem
    rcases hsplit_2 with hfreqL | hfreqR
    · -- Subcase (2a): infinitely many `yc k ∈ F(xi-)`
      obtain ⟨θ1, hθ1_mono, hθ1_mem⟩ := Filter.extraction_of_frequently_atTop hfreqL
      obtain ⟨pR, -, θ2, hθ2_mono, hθ2_lim⟩ :=
        hF.2.2.tendsto_subseq (x := fun r ↦ (xp (θ1 r), yp (θ1 r))) fun r ↦
          mem_svfGraph_iff.mpr ⟨⟨hxi.1.le.trans (hxp_gt (θ1 r)).le, hxp_le_b (θ1 r)⟩,
            (mem_metricPairs_iff.mp (hpairR (θ1 r))).2.1⟩
      let θ : ℕ → ℕ := fun r ↦ θ1 (θ2 r)
      have hθ_mono : StrictMono θ := hθ1_mono.comp hθ2_mono
      have hyp_lim : Tendsto (fun r ↦ yp (θ r)) atTop (𝓝 pR.2) :=
        continuous_snd.continuousAt.tendsto.comp hθ2_lim
      have hFp_lim : Tendsto (fun r ↦ F (xp (θ r))) atTop (𝓝 (rightLimOn F xi)) :=
        (tendsto_rightLimOn hF.2.1 ⟨hxi.1.le, hxi.2⟩).comp
          (tendsto_nhdsWithin_iff.mpr
            ⟨hxp_lim.comp hθ_mono.tendsto_atTop, Eventually.of_forall fun r ↦ hxp_gt (θ r)⟩)
      have hpair_R_sub : ∀ r, (yc (θ r), yp (θ r)) ∈
          metricPairs ((leftLimOn F xi : NonemptyCompacts E) : Set E)
            (F (xp (θ r)) : Set E) := fun r ↦
        lemma_help ((result_right_left_limits_in_F hF).1 xi ⟨hxi.1, hxi.2.le⟩)
          (hpairR (θ r)) (hθ1_mem (θ2 r))
      have hmp_lim : (s xi, pR.2) ∈
          metricPairs ((leftLimOn F xi : NonemptyCompacts E) : Set E)
            ((rightLimOn F xi : NonemptyCompacts E) : Set E) :=
        lemma_limit_of_mp_is_mp tendsto_const_nhds hFp_lim hpair_R_sub
          (hyc_lim.comp hθ_mono.tendsto_atTop) hyp_lim
      have hs_R : rightLimOn s xi = pR.2 :=
        rightLimOn_eq_of_chain_nodes hF hxi hs (fun r ↦ hchain (ψ1 (θ r)))
          (fun x hx ↦ (hconv x hx).comp (hψ1_mono.comp hθ_mono).tendsto_atTop)
          (fun r ↦ hxp_gt (θ r)) (hxp_lim.comp hθ_mono.tendsto_atTop) hyp_lim
      have hym_lim : Tendsto (fun r ↦ ym (θ r)) atTop (𝓝 (s xi)) := by
        have hFm_lim : Tendsto (fun r ↦ F (xm (θ r))) atTop (𝓝 (leftLimOn F xi)) :=
          (tendsto_leftLimOn hF.2.1 ⟨hxi.1, hxi.2.le⟩).comp
            (tendsto_nhdsWithin_iff.mpr
              ⟨hxm_lim.comp hθ_mono.tendsto_atTop, Eventually.of_forall fun r ↦ hxm_lt (θ r)⟩)
        have hdiff_lim : Tendsto (fun r ↦ dist (ym (θ r)) (yc (θ r))) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ ↦ dist_nonneg) (fun r ↦ ?_)
            (tendsto_iff_dist_tendsto_zero.mp hFm_lim)
          have hp_swap : (yc (θ r), ym (θ r)) ∈
              metricPairs (F xi : Set E) (F (xm (θ r)) : Set E) := by
            obtain ⟨ha, hb, hor⟩ := mem_metricPairs_iff.mp (hpairL (θ r))
            exact mem_metricPairs_iff.mpr ⟨hb, ha, hor.symm⟩
          have hp_limL := lemma_help
            ((result_right_left_limits_in_F hF).1 xi ⟨hxi.1, hxi.2.le⟩)
            hp_swap (hθ1_mem (θ2 r))
          rw [dist_comm, TopologicalSpace.NonemptyCompacts.dist_eq, Metric.hausdorffDist_comm]
          exact dist_le_hausdorffDist_of_mem_metricPairs hp_limL
        rw [Metric.tendsto_atTop] at hdiff_lim ⊢
        intro eps heps
        have hyc_sub := Metric.tendsto_atTop.mp
          (hyc_lim.comp hθ_mono.tendsto_atTop) (eps / 2) (by positivity)
        obtain ⟨N1, hN1⟩ := hdiff_lim (eps / 2) (by positivity)
        obtain ⟨N2, hN2⟩ := hyc_sub
        refine ⟨max N1 N2, fun r hr ↦ ?_⟩
        have h1 := hN1 r ((le_max_left _ _).trans hr)
        have h2 := hN2 r ((le_max_right _ _).trans hr)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
        calc
          dist (ym (θ r)) (s xi) ≤ dist (ym (θ r)) (yc (θ r)) + dist (yc (θ r)) (s xi) :=
            dist_triangle _ _ _
          _ < eps / 2 + eps / 2 := add_lt_add h1 h2
          _ = eps := by ring
      have hs_L : leftLimOn s xi = s xi :=
        leftLimOn_eq_of_chain_nodes hF hxi hs (fun r ↦ hchain (ψ1 (θ r)))
          (hmesh.comp (hψ1_mono.comp hθ_mono).tendsto_atTop)
          (fun x hx ↦ (hconv x hx).comp (hψ1_mono.comp hθ_mono).tendsto_atTop)
          (fun r ↦ hxm_lt (θ r)) (hxm_lim.comp hθ_mono.tendsto_atTop) hym_lim
      rwa [hs_L, hs_R]
    · -- Subcase (2b): infinitely many `yc k ∈ F(xi+)`
      obtain ⟨θ1, hθ1_mono, hθ1_mem⟩ := Filter.extraction_of_frequently_atTop hfreqR
      obtain ⟨pL, -, θ2, hθ2_mono, hθ2_lim⟩ :=
        hF.2.2.tendsto_subseq (x := fun r ↦ (xm (θ1 r), ym (θ1 r))) fun r ↦
          mem_svfGraph_iff.mpr ⟨⟨hxm_ge_a (θ1 r), (hxm_lt (θ1 r)).le.trans hxi.2.le⟩,
            (mem_metricPairs_iff.mp (hpairL (θ1 r))).1⟩
      let θ : ℕ → ℕ := fun r ↦ θ1 (θ2 r)
      have hθ_mono : StrictMono θ := hθ1_mono.comp hθ2_mono
      have hym_lim : Tendsto (fun r ↦ ym (θ r)) atTop (𝓝 pL.2) :=
        continuous_snd.continuousAt.tendsto.comp hθ2_lim
      have hFm_lim : Tendsto (fun r ↦ F (xm (θ r))) atTop (𝓝 (leftLimOn F xi)) :=
        (tendsto_leftLimOn hF.2.1 ⟨hxi.1, hxi.2.le⟩).comp
          (tendsto_nhdsWithin_iff.mpr
            ⟨hxm_lim.comp hθ_mono.tendsto_atTop, Eventually.of_forall fun r ↦ hxm_lt (θ r)⟩)
      have hpair_L_sub : ∀ r, (ym (θ r), yc (θ r)) ∈
          metricPairs (F (xm (θ r)) : Set E)
            ((rightLimOn F xi : NonemptyCompacts E) : Set E) := by
        intro r
        have hp_swap : (yc (θ r), ym (θ r)) ∈
            metricPairs (F xi : Set E) (F (xm (θ r)) : Set E) := by
          obtain ⟨ha, hb, hor⟩ := mem_metricPairs_iff.mp (hpairL (θ r))
          exact mem_metricPairs_iff.mpr ⟨hb, ha, hor.symm⟩
        have hp_sub := lemma_help
          ((result_right_left_limits_in_F hF).2 xi ⟨hxi.1.le, hxi.2⟩)
          hp_swap (hθ1_mem (θ2 r))
        obtain ⟨ha, hb, hor⟩ := mem_metricPairs_iff.mp hp_sub
        exact mem_metricPairs_iff.mpr ⟨hb, ha, hor.symm⟩
      have hmp_lim : (pL.2, s xi) ∈
          metricPairs ((leftLimOn F xi : NonemptyCompacts E) : Set E)
            ((rightLimOn F xi : NonemptyCompacts E) : Set E) :=
        lemma_limit_of_mp_is_mp hFm_lim tendsto_const_nhds hpair_L_sub
          hym_lim (hyc_lim.comp hθ_mono.tendsto_atTop)
      have hs_L : leftLimOn s xi = pL.2 :=
        leftLimOn_eq_of_chain_nodes hF hxi hs (fun r ↦ hchain (ψ1 (θ r)))
          (hmesh.comp (hψ1_mono.comp hθ_mono).tendsto_atTop)
          (fun x hx ↦ (hconv x hx).comp (hψ1_mono.comp hθ_mono).tendsto_atTop)
          (fun r ↦ hxm_lt (θ r)) (hxm_lim.comp hθ_mono.tendsto_atTop) hym_lim
      have hyp_lim : Tendsto (fun r ↦ yp (θ r)) atTop (𝓝 (s xi)) := by
        have hFp_lim : Tendsto (fun r ↦ F (xp (θ r))) atTop (𝓝 (rightLimOn F xi)) :=
          (tendsto_rightLimOn hF.2.1 ⟨hxi.1.le, hxi.2⟩).comp
            (tendsto_nhdsWithin_iff.mpr
              ⟨hxp_lim.comp hθ_mono.tendsto_atTop, Eventually.of_forall fun r ↦ hxp_gt (θ r)⟩)
        have hdiff_lim : Tendsto (fun r ↦ dist (yp (θ r)) (yc (θ r))) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ ↦ dist_nonneg) (fun r ↦ ?_)
            (tendsto_iff_dist_tendsto_zero.mp hFp_lim)
          have hp_limR := lemma_help
            ((result_right_left_limits_in_F hF).2 xi ⟨hxi.1.le, hxi.2⟩)
            (hpairR (θ r)) (hθ1_mem (θ2 r))
          rw [dist_comm, TopologicalSpace.NonemptyCompacts.dist_eq, Metric.hausdorffDist_comm]
          exact dist_le_hausdorffDist_of_mem_metricPairs hp_limR
        rw [Metric.tendsto_atTop] at hdiff_lim ⊢
        intro eps heps
        have hyc_sub := Metric.tendsto_atTop.mp
          (hyc_lim.comp hθ_mono.tendsto_atTop) (eps / 2) (by positivity)
        obtain ⟨N1, hN1⟩ := hdiff_lim (eps / 2) (by positivity)
        obtain ⟨N2, hN2⟩ := hyc_sub
        refine ⟨max N1 N2, fun r hr ↦ ?_⟩
        have h1 := hN1 r ((le_max_left _ _).trans hr)
        have h2 := hN2 r ((le_max_right _ _).trans hr)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
        calc
          dist (yp (θ r)) (s xi) ≤ dist (yp (θ r)) (yc (θ r)) + dist (yc (θ r)) (s xi) :=
            dist_triangle _ _ _
          _ < eps / 2 + eps / 2 := add_lt_add h1 h2
          _ = eps := by ring
      have hs_R : rightLimOn s xi = s xi :=
        rightLimOn_eq_of_chain_nodes hF hxi hs (fun r ↦ hchain (ψ1 (θ r)))
          (fun x hx ↦ (hconv x hx).comp (hψ1_mono.comp hθ_mono).tendsto_atTop)
          (fun r ↦ hxp_gt (θ r)) (hxp_lim.comp hθ_mono.tendsto_atTop) hyp_lim
      rwa [hs_L, hs_R]

/-- Main characterization theorem (`Theorem_MainResult`): if $F \in \mathcal{F}[a, b]$ satisfies
Property 1 and Property 2 at $x \in (a, b)$, then
$$A_F(x) = \frac{1}{2} F(x-) \oplus \frac{1}{2} F(x+).$$ -/
theorem theorem_mainResult {F : ℝ → NonemptyCompacts E} {a b x : ℝ}
    (hF : IsInClassF F a b) (hx : x ∈ Ioo a b)
    (hprop1 : HasProperty1 F x) (hprop2 : HasProperty2 F a b x) :
    limitSet F a b x =
      metricLinearComb2 (1 / 2 : ℝ) (1 / 2 : ℝ)
        (leftLimOn F x) (rightLimOn F x) :=
  Subset.antisymm (propos_secondInclusion hF hx hprop1 hprop2)
    (prop_firstInclusion hF hx hprop2)

end MainTheorem

end Papers.arxiv_2304_12375
