module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey,
   "Connectivity of random graphs after centrality-based vertex removal", arXiv:2303.16596,
   https://arxiv.org/abs/2303.16596, DOI: https://doi.org/10.1017/jpr.2023.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16596.TopBottomRemoval

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Critical Removal Thresholds for Top and Bottom Degree Removal

Repaired critical removal thresholds $\bar{\alpha}_c$ and $\underline{\alpha}_c$ for top and
bottom degree vertex removal, sharp supercriticality/subcriticality equivalences, criticality
$\nu = 1$, exact values on `PMF.pure 3`, and the counterexample refuting the literal
$\inf\{\alpha > 0 : \nu > 1\}$ formulas from Remco van der Hofstad and Manish Pandey,
*Connectivity of random graphs after centrality-based vertex removal* (`arXiv:2303.16596v1`),
proved under standard Lean axioms.

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`): Corollary A.3 (lines 327–396).

## Formalization notes

- Corollary A.3 (`new.tex` lines 328–332) defines $\bar{\alpha}_c$ and $\underline{\alpha}_c$ as
  $\inf\{\alpha > 0 : \nu_{\boldsymbol{r}(\alpha)} > 1\}$, which evaluates to $0$ whenever
  $\nu > 1$ (`erratum_crit_sInf_eq_zero`), contradicting $\alpha \ge \bar{\alpha}_c$ giving no
  giant (`erratum_crit_sInf_pure3` at $\alpha = 1/4$ on `PMF.pure 3`). The true thresholds are
  `barAlphaCrit p` and `underAlphaCrit p`, defined as $\sup\{\alpha \in (0, 1) : \nu > 1\}$.
-/

public section

namespace Papers.arxiv_2303_16596

open Filter Topology ProbabilityTheory.ConfigurationModel
open scoped BigOperators ENNReal NNReal

/-! ### 1. Repaired Critical Thresholds $\bar{\alpha}_c$ and $\underline{\alpha}_c$ -/

/-- Repaired critical removal threshold
$\bar{\alpha}_c = \sup\{\alpha \in (0, 1) : \nu_{\bar{\boldsymbol{r}}(\alpha)} > 1\}$
for top-degree vertex removal (with `sSup ∅ = 0` when $\nu \le 1$). -/
noncomputable def barAlphaCrit (p : PMF ℕ) : ℝ :=
  sSup {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ≥0∞) < nuENNReal p (topRemovalSeq p α)}

theorem barAlphaCrit_def (p : PMF ℕ) :
    barAlphaCrit p =
      sSup {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ≥0∞) < nuENNReal p (topRemovalSeq p α)} := by
  unfold barAlphaCrit; rfl

/-- Repaired critical removal threshold
$\underline{\alpha}_c = \sup\{\alpha \in (0, 1) : \nu_{\underline{\boldsymbol{r}}(\alpha)} > 1\}$
for bottom-degree vertex removal (with `sSup ∅ = 0` when $\nu \le 1$). -/
noncomputable def underAlphaCrit (p : PMF ℕ) : ℝ :=
  sSup {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ≥0∞) < nuENNReal p (bottomRemovalSeq p α)}

theorem underAlphaCrit_def (p : PMF ℕ) :
    underAlphaCrit p =
      sSup {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ≥0∞) < nuENNReal p (bottomRemovalSeq p α)} := by
  unfold underAlphaCrit; rfl

private lemma sSup_Ioo_nonneg (P : ℝ → Prop) : 0 ≤ sSup {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧ P α} := by
  by_cases hne : ({α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧ P α}).Nonempty
  · obtain ⟨α, hα⟩ := hne
    exact hα.1.1.le.trans (le_csSup ⟨1, fun _ h ↦ h.1.2.le⟩ hα)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

theorem barAlphaCrit_nonneg (p : PMF ℕ) : 0 ≤ barAlphaCrit p := by
  rw [barAlphaCrit_def]; exact sSup_Ioo_nonneg _

theorem underAlphaCrit_nonneg (p : PMF ℕ) : 0 ≤ underAlphaCrit p := by
  rw [underAlphaCrit_def]; exact sSup_Ioo_nonneg _

theorem barAlphaCrit_le_underAlphaCrit {p : PMF ℕ} (hp0 : p 0 = 0) :
    barAlphaCrit p ≤ underAlphaCrit p := by
  rw [barAlphaCrit_def, underAlphaCrit_def]
  by_cases hne :
      ({α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ≥0∞) < nuENNReal p (topRemovalSeq p α)}).Nonempty
  · refine csSup_le hne fun α hα ↦ le_csSup ⟨1, fun _ h ↦ h.1.2.le⟩ ⟨hα.1, ?_⟩
    exact hα.2.trans_le (nuENNReal_le_of_stochDomAlpha
      (isAlphaSeq_topRemovalSeq hp0 hα.1).isRemovalSeq
      (isAlphaSeq_bottomRemovalSeq hp0 hα.1).isRemovalSeq
      (bottomRemovalSeq_stochDom_le hp0 (isAlphaSeq_topRemovalSeq hp0 hα.1)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty, ← underAlphaCrit_def]
    exact underAlphaCrit_nonneg p

private lemma sSup_lt_one_of_tendsto_zero {f : ℝ → ℝ≥0∞} {g : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Set.Ioo 0 1))
    (hfg : ∀ α ∈ Set.Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) < f α ↔ 1 < g α)
    (hg_lim : Tendsto g (𝓝[<] 1) (𝓝 0)) :
    sSup {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ≥0∞) < f α} < 1 := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hg_lim.eventually (gt_mem_nhds zero_lt_one))
  let b : ℝ := max (1 / 2) ((u + 1) / 2)
  have hu1 : u < 1 := hu
  have hb : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [b]; positivity, by
    dsimp [b]; exact max_lt (by norm_num) (by linarith)⟩
  have hbu : b ∈ Set.Ioo u 1 := ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hb.2⟩
  have hfb : f b ≤ 1 := by
    rw [← not_lt, hfg b hb, not_lt]; exact (hsub hbu : g b < 1).le
  by_cases hne : ({α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ≥0∞) < f α}).Nonempty
  · refine (csSup_le hne fun α hα ↦ ?_).trans_lt hb.2
    by_contra hba; rw [not_le] at hba
    exact not_lt_of_ge ((hf_anti hb hα.1 hba.le).trans hfb) hα.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact zero_lt_one

private lemma alpha_lt_sSup_iff {f : ℝ → ℝ≥0∞} {g : ℝ → ℝ} {α : ℝ}
    (hf_anti : AntitoneOn f (Set.Ioo 0 1)) (hg_cont : ContinuousOn g (Set.Ioo 0 1))
    (hfg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) < f x ↔ 1 < g x)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α < sSup {β : ℝ | β ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ≥0∞) < f β} ↔ (1 : ℝ≥0∞) < f α := by
  constructor
  · intro hlt
    by_cases hne : ({β : ℝ | β ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ≥0∞) < f β}).Nonempty
    · have hb : BddAbove {β : ℝ | β ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ≥0∞) < f β} :=
        ⟨1, fun _ h ↦ h.1.2.le⟩
      obtain ⟨β, hβ, hαβ⟩ := (lt_csSup_iff hb hne).mp hlt
      exact hβ.2.trans_le (hf_anti hα hβ.1 hαβ.le)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty] at hlt; linarith [hα.1]
  · intro hnu
    have hcont : ContinuousAt g α := (hg_cont α hα).continuousAt (isOpen_Ioo.mem_nhds hα)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp
      (hcont.eventually (lt_mem_nhds ((hfg α hα).mp hnu)))
    let β : ℝ := min ((α + 1) / 2) (α + δ / 2)
    have hαβ : α < β := lt_min (by linarith [hα.2]) (by linarith)
    have hβ : β ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hα.1.trans hαβ, (min_le_left _ _).trans_lt (by linarith [hα.2])⟩
    have hdist : dist β α < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hαβ)]
      linarith [min_le_right ((α + 1) / 2) (α + δ / 2)]
    exact hαβ.trans_le (le_csSup ⟨1, fun _ h ↦ h.1.2.le⟩ ⟨hβ, (hfg β hβ).mpr (hδ hdist)⟩)

private lemma val_at_sSup_eq_one {f : ℝ → ℝ≥0∞} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioo 0 1))
    (hfg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) < f x ↔ 1 < g x)
    (hiff : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      x < sSup {β : ℝ | β ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ≥0∞) < f β} ↔ (1 : ℝ≥0∞) < f x)
    (hpos : 0 < sSup {β : ℝ | β ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ≥0∞) < f β})
    (hlt1 : sSup {β : ℝ | β ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ≥0∞) < f β} < 1) :
    g (sSup {β : ℝ | β ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ≥0∞) < f β}) = 1 := by
  let c := sSup {β : ℝ | β ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 : ℝ≥0∞) < f β}
  have hc : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hpos, hlt1⟩
  have hle : g c ≤ 1 := by
    rw [← not_lt, ← hfg c hc, ← hiff c hc]; exact lt_irrefl c
  refine le_antisymm hle ?_; by_contra hlt; rw [not_le] at hlt
  have hcont : ContinuousAt g c := (hg_cont c hc).continuousAt (isOpen_Ioo.mem_nhds hc)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp (hcont.eventually (gt_mem_nhds hlt))
  let a : ℝ := max (c / 2) (c - δ / 2)
  have ha_lt : a < c := max_lt (by linarith [hc.1]) (by linarith)
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by linarith [hc.1]) (le_max_left _ _), ha_lt.trans hc.2⟩
  have hdist : dist a c < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_lt)]; linarith [le_max_right (c / 2) (c - δ / 2)]
  exact not_le_of_gt ((hiff a ha).mp ha_lt)
    (le_of_not_gt (by rw [hfg a ha]; exact not_lt_of_gt (hδ hdist)))

theorem barAlphaCrit_lt_one {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) : barAlphaCrit p < 1 := by
  rw [barAlphaCrit_def]
  exact sSup_lt_one_of_tendsto_zero (nuENNReal_topRemovalSeq_anti hp0)
    (fun _ h ↦ one_lt_nuENNReal_topRemovalSeq_iff hp0 hmean h)
    (tendsto_nuReal_topRemovalSeq_one_left hp0)

theorem barAlphaCrit_pos {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hnu : (1 : ℝ≥0∞) < nuOrigENNReal p) : 0 < barAlphaCrit p := by
  have hm := pmfMean_pos hp0 hmean
  rw [nuOrigENNReal_def, nuENNReal_def, tsum_ennreal_mul_pmf_eq_ofReal_pmfMean hmean] at hnu
  have hlt_tsum : ENNReal.ofReal (pmfMean p) <
      ∑' j : ℕ, ENNReal.ofReal ((j : ℝ) * ((j : ℝ) - 1) * (1 - 0)) * p j := by
    simpa [one_mul] using (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hm).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp hnu
  rw [ENNReal.tsum_eq_iSup_nat] at hlt_tsum
  obtain ⟨N, hN⟩ := lt_iSup_iff.mp hlt_tsum
  have hc_nn (j : ℕ) : 0 ≤ (j : ℝ) * ((j : ℝ) - 1) := by
    simpa using nu_coef_nonneg isRemovalSeq_zero j
  have hfin_eq : ∑ j ∈ Finset.range N, ENNReal.ofReal ((j : ℝ) * ((j : ℝ) - 1) * (1 - 0)) * p j =
      ENNReal.ofReal (∑ j ∈ Finset.range N, (j : ℝ) * ((j : ℝ) - 1) * (p j).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hc_nn j) ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ENNReal.ofReal ((j : ℝ) * ((j : ℝ) - 1) * (1 - 0)) * p j
        = ENNReal.ofReal ((j : ℝ) * ((j : ℝ) - 1)) * ENNReal.ofReal (p j).toReal := by
            rw [sub_zero, mul_one, ENNReal.ofReal_toReal (p.apply_ne_top j)]
      _ = ENNReal.ofReal ((j : ℝ) * ((j : ℝ) - 1) * (p j).toReal) :=
            (ENNReal.ofReal_mul (hc_nn j)).symm
  rw [hfin_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hm.le] at hN
  let Δ : ℝ := (∑ j ∈ Finset.range N, (j : ℝ) * ((j : ℝ) - 1) * (p j).toReal) - pmfMean p
  have hΔ : 0 < Δ := sub_pos.mpr hN
  let α : ℝ := min (1 / 2) (Δ / (2 * ((N : ℝ) ^ 2 + 1)))
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hα_bound : (N : ℝ) ^ 2 * α < Δ := by
    have h1 : α ≤ Δ / (2 * ((N : ℝ) ^ 2 + 1)) := min_le_right _ _
    have h2 : (N : ℝ) ^ 2 * α ≤ (N : ℝ) ^ 2 * (Δ / (2 * ((N : ℝ) ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have hden : 0 < 2 * ((N : ℝ) ^ 2 + 1) := by positivity
    have h3 : (N : ℝ) ^ 2 * (Δ / (2 * ((N : ℝ) ^ 2 + 1))) < Δ := by
      rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
    exact h2.trans_lt h3
  let r := topRemovalSeq p α
  have hr_alpha := isAlphaSeq_topRemovalSeq hp0 hα
  have hr := hr_alpha.isRemovalSeq
  have hrem_sum : ∑ j ∈ Finset.range N, (j : ℝ) * ((j : ℝ) - 1) * ((p j).toReal * r j) ≤
      (N : ℝ) ^ 2 * α := by
    have h1 : ∑ j ∈ Finset.range N, (j : ℝ) * ((j : ℝ) - 1) * ((p j).toReal * r j) ≤
        ∑ j ∈ Finset.range N, (N : ℝ) ^ 2 * ((p j).toReal * r j) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hpr_nn : 0 ≤ (p j).toReal * r j := by
        rcases eq_or_ne j 0 with rfl | hj0; · simp [hp0]
        · exact mul_nonneg ENNReal.toReal_nonneg (hr.nonneg (Nat.one_le_iff_ne_zero.mpr hj0))
      exact mul_le_mul_of_nonneg_right (by nlinarith) hpr_nn
    have h2 : ∑ j ∈ Finset.range N, (p j).toReal * r j ≤ α := by
      rw [← hr_alpha.expectedRemoval_eq, expectedRemoval_def]
      exact (summable_expectedRemoval hp0 hr).sum_le_tsum (Finset.range N) fun j _ ↦ by
        rcases eq_or_ne j 0 with rfl | hj0; · simp [hp0]
        · exact mul_nonneg ENNReal.toReal_nonneg (hr.nonneg (Nat.one_le_iff_ne_zero.mpr hj0))
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hs_r : Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * (1 - r j) * (p j).toReal) :=
    summable_nu_term_of_eventually_eq_one <| by
      filter_upwards [eventually_gt_atTop (topAlphaQuantile p α)] with j hj
      exact topRemovalSeq_apply_gt hj
  have hfin_lt : pmfMean p <
      ∑ j ∈ Finset.range N, (j : ℝ) * ((j : ℝ) - 1) * (1 - r j) * (p j).toReal := by
    have hsplit : ∑ j ∈ Finset.range N, (j : ℝ) * ((j : ℝ) - 1) * (1 - r j) * (p j).toReal =
        (∑ j ∈ Finset.range N, (j : ℝ) * ((j : ℝ) - 1) * (p j).toReal) -
          ∑ j ∈ Finset.range N, (j : ℝ) * ((j : ℝ) - 1) * ((p j).toReal * r j) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp [Δ] at hα_bound; linarith
  have hnu_r : (1 : ℝ≥0∞) < nuENNReal p r := by
    rw [one_lt_nuENNReal_topRemovalSeq_iff hp0 hmean hα, nuReal_def, lt_div_iff₀ hm, one_mul]
    exact hfin_lt.trans_le (hs_r.sum_le_tsum (Finset.range N) fun j _ ↦
      mul_nonneg (nu_coef_nonneg hr j) ENNReal.toReal_nonneg)
  rw [barAlphaCrit_def]
  exact hα.1.trans_le (le_csSup ⟨1, fun _ h ↦ h.1.2.le⟩ ⟨hα, hnu_r⟩)

theorem underAlphaCrit_pos {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hnu : (1 : ℝ≥0∞) < nuOrigENNReal p) : 0 < underAlphaCrit p :=
  (barAlphaCrit_pos hp0 hmean hnu).trans_le (barAlphaCrit_le_underAlphaCrit hp0)

theorem underAlphaCrit_eq_one_of_not_summable_sq {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h2 : ¬ Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal)) :
    underAlphaCrit p = 1 := by
  have hset : {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 : ℝ≥0∞) < nuENNReal p (bottomRemovalSeq p α)} = Set.Ioo 0 1 := by
    ext α; refine ⟨fun h ↦ h.1, fun hα ↦ ⟨hα, ?_⟩⟩
    rw [nuENNReal_bottomRemovalSeq_eq_top_of_not_summable_sq hp0 hmean hα h2]
    exact ENNReal.one_lt_top
  rw [underAlphaCrit_def, hset, csSup_Ioo zero_lt_one]

theorem underAlphaCrit_lt_one_of_summable_sq {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal)) : underAlphaCrit p < 1 := by
  rw [underAlphaCrit_def]
  exact sSup_lt_one_of_tendsto_zero (nuENNReal_bottomRemovalSeq_anti hp0)
    (fun _ h ↦ one_lt_nuENNReal_iff_of_secondMoment hp0 hmean
      (isAlphaSeq_bottomRemovalSeq hp0 h).isRemovalSeq h2)
    (tendsto_nuReal_bottomRemovalSeq_one_left hp0 hmean h2)

/-- Supercriticality threshold equivalence for top $\alpha$-removal:
$\alpha < \bar{\alpha}_c \iff \nu_{\bar{\boldsymbol{r}}(\alpha)} > 1$ for all
$\alpha \in (0, 1)$. -/
theorem alpha_lt_barAlphaCrit_iff {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α < barAlphaCrit p ↔ (1 : ℝ≥0∞) < nuENNReal p (topRemovalSeq p α) := by
  rw [barAlphaCrit_def]
  exact alpha_lt_sSup_iff (nuENNReal_topRemovalSeq_anti hp0)
    (continuousOn_nuReal_topRemovalSeq hp0 hmean)
    (fun _ h ↦ one_lt_nuENNReal_topRemovalSeq_iff hp0 hmean h) hα

/-- Subcriticality/criticality threshold equivalence for top $\alpha$-removal:
$\bar{\alpha}_c \le \alpha \iff \nu_{\bar{\boldsymbol{r}}(\alpha)} \le 1$ for all
$\alpha \in (0, 1)$. -/
theorem barAlphaCrit_le_iff {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    barAlphaCrit p ≤ α ↔ nuENNReal p (topRemovalSeq p α) ≤ 1 := by
  rw [← not_lt, ← not_lt]; exact (alpha_lt_barAlphaCrit_iff hp0 hmean hα).not

/-- Supercriticality threshold equivalence for bottom $\alpha$-removal:
$\alpha < \underline{\alpha}_c \iff \nu_{\underline{\boldsymbol{r}}(\alpha)} > 1$ for all
$\alpha \in (0, 1)$. -/
theorem alpha_lt_underAlphaCrit_iff {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α < underAlphaCrit p ↔ (1 : ℝ≥0∞) < nuENNReal p (bottomRemovalSeq p α) := by
  by_cases h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal)
  · rw [underAlphaCrit_def]
    exact alpha_lt_sSup_iff (nuENNReal_bottomRemovalSeq_anti hp0)
      (continuousOn_nuReal_bottomRemovalSeq hp0 hmean h2)
      (fun _ h ↦ one_lt_nuENNReal_iff_of_secondMoment hp0 hmean
        (isAlphaSeq_bottomRemovalSeq hp0 h).isRemovalSeq h2) hα
  · rw [underAlphaCrit_eq_one_of_not_summable_sq hp0 hmean h2,
      nuENNReal_bottomRemovalSeq_eq_top_of_not_summable_sq hp0 hmean hα h2]
    exact ⟨fun _ ↦ ENNReal.one_lt_top, fun _ ↦ hα.2⟩

/-- Subcriticality/criticality threshold equivalence for bottom $\alpha$-removal:
$\underline{\alpha}_c \le \alpha \iff \nu_{\underline{\boldsymbol{r}}(\alpha)} \le 1$ for all
$\alpha \in (0, 1)$. -/
theorem underAlphaCrit_le_iff {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    underAlphaCrit p ≤ α ↔ nuENNReal p (bottomRemovalSeq p α) ≤ 1 := by
  rw [← not_lt, ← not_lt]; exact (alpha_lt_underAlphaCrit_iff hp0 hmean hα).not

theorem nuReal_topRemovalSeq_barAlphaCrit {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hnu : (1 : ℝ≥0∞) < nuOrigENNReal p) :
    nuReal p (topRemovalSeq p (barAlphaCrit p)) = 1 := by
  rw [barAlphaCrit_def]
  exact val_at_sSup_eq_one (continuousOn_nuReal_topRemovalSeq hp0 hmean)
    (fun _ h ↦ one_lt_nuENNReal_topRemovalSeq_iff hp0 hmean h)
    (fun _ h ↦ by rw [← barAlphaCrit_def]; exact alpha_lt_barAlphaCrit_iff hp0 hmean h)
    (barAlphaCrit_pos hp0 hmean hnu) (barAlphaCrit_lt_one hp0 hmean)

theorem nuENNReal_topRemovalSeq_barAlphaCrit {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hnu : (1 : ℝ≥0∞) < nuOrigENNReal p) :
    nuENNReal p (topRemovalSeq p (barAlphaCrit p)) = 1 := by
  have hmem : barAlphaCrit p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨barAlphaCrit_pos hp0 hmean hnu, barAlphaCrit_lt_one hp0 hmean⟩
  rw [nuENNReal_eq_ofReal_nuReal hp0 hmean (isAlphaSeq_topRemovalSeq hp0 hmem).isRemovalSeq
    (summable_nu_term_of_eventually_eq_one <| by
      filter_upwards [eventually_gt_atTop (topAlphaQuantile p (barAlphaCrit p))] with j hj
      exact topRemovalSeq_apply_gt hj),
    nuReal_topRemovalSeq_barAlphaCrit hp0 hmean hnu, ENNReal.ofReal_one]

theorem nuReal_bottomRemovalSeq_underAlphaCrit {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hnu : (1 : ℝ≥0∞) < nuOrigENNReal p)
    (h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal)) :
    nuReal p (bottomRemovalSeq p (underAlphaCrit p)) = 1 := by
  rw [underAlphaCrit_def]
  exact val_at_sSup_eq_one (continuousOn_nuReal_bottomRemovalSeq hp0 hmean h2)
    (fun _ h ↦ one_lt_nuENNReal_iff_of_secondMoment hp0 hmean
      (isAlphaSeq_bottomRemovalSeq hp0 h).isRemovalSeq h2)
    (fun _ h ↦ by rw [← underAlphaCrit_def]; exact alpha_lt_underAlphaCrit_iff hp0 hmean h)
    (underAlphaCrit_pos hp0 hmean hnu) (underAlphaCrit_lt_one_of_summable_sq hp0 hmean h2)

theorem nuENNReal_bottomRemovalSeq_underAlphaCrit {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hnu : (1 : ℝ≥0∞) < nuOrigENNReal p)
    (h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal)) :
    nuENNReal p (bottomRemovalSeq p (underAlphaCrit p)) = 1 := by
  have hmem : underAlphaCrit p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨underAlphaCrit_pos hp0 hmean hnu, underAlphaCrit_lt_one_of_summable_sq hp0 hmean h2⟩
  rw [nuENNReal_eq_ofReal_nuReal hp0 hmean (isAlphaSeq_bottomRemovalSeq hp0 hmem).isRemovalSeq
    (summable_nu_term_of_secondMoment (isAlphaSeq_bottomRemovalSeq hp0 hmem).isRemovalSeq h2),
    nuReal_bottomRemovalSeq_underAlphaCrit hp0 hmean hnu h2, ENNReal.ofReal_one]

private lemma pure3_setup :
    (PMF.pure 3 : PMF ℕ) 0 = 0 ∧
      Summable (fun j : ℕ ↦ (j : ℝ) * ((PMF.pure 3 : PMF ℕ) j).toReal) ∧
      Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * ((PMF.pure 3 : PMF ℕ) j).toReal) ∧
      pmfMean (PMF.pure 3) = 3 := by
  let p : PMF ℕ := PMF.pure 3
  have hp0 : p 0 = 0 := PMF.pure_apply_of_ne 3 0 (by decide)
  have hsum : ∀ f : ℕ → ℝ, Summable (fun j : ℕ ↦ f j * (p j).toReal) := fun f ↦
    summable_of_ne_finset_zero (s := {3}) fun j hj ↦ by
      simp at hj; simp [p, PMF.pure_apply_of_ne 3 j hj]
  have hdm : pmfMean p = 3 := by
    rw [pmfMean_def, tsum_eq_single 3 fun j hj ↦ by simp [p, PMF.pure_apply_of_ne 3 j hj]]
    simp [p]
  exact ⟨hp0, hsum _, hsum _, hdm⟩

theorem barAlphaCrit_pure3 : barAlphaCrit (PMF.pure 3) = 1 / 2 := by
  obtain ⟨hp0, hmean, _, hdm⟩ := pure3_setup; let p : PMF ℕ := PMF.pure 3
  have hp3 : (p 3).toReal = 1 := by simp [p]
  have hle3 : probLe p 3 = 1 := by
    rw [probLe_def, Finset.sum_eq_single 3 (fun j _ hj ↦ by
      simp [p, PMF.pure_apply_of_ne 3 j hj]) (by simp)]
    exact hp3
  have hlt3 : probLt p 3 = 0 := by rw [← add_right_cancel_iff (a := (p 3).toReal),
    ← probLe_eq_probLt_add, hle3, hp3, zero_add]
  have hnu_iff {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
      (1 : ℝ≥0∞) < nuENNReal p (topRemovalSeq p α) ↔ α < 1 / 2 := by
    have hk3 : topAlphaQuantile p α = 3 :=
      (topAlphaQuantile_unique hp0 hα (by rw [probGt_def, hle3, sub_self]; exact hα.1)
        (by rw [probGe_def, hlt3, sub_zero]; exact hα.2.le)).symm
    have hr3 : topRemovalSeq p α 3 = α := by
      rw [← hk3, topRemovalSeq_apply_eq, hk3, probGt_def, hle3, hp3]; ring
    rw [one_lt_nuENNReal_topRemovalSeq_iff hp0 hmean hα, nuReal_def, hdm,
      tsum_eq_single 3 fun j hj ↦ by simp [PMF.pure_apply_of_ne 3 j hj], hp3, hr3]
    norm_num; constructor <;> intro h <;> linarith
  have hset : {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 : ℝ≥0∞) < nuENNReal p (topRemovalSeq p α)} = Set.Ioo 0 (1 / 2) := by
    ext α; exact ⟨fun ⟨hα, hnu⟩ ↦ ⟨hα.1, (hnu_iff hα).mp hnu⟩,
      fun ⟨h0, h1⟩ ↦ ⟨⟨h0, by linarith⟩, (hnu_iff ⟨h0, by linarith⟩).mpr h1⟩⟩
  rw [barAlphaCrit_def, hset, csSup_Ioo (by norm_num)]

theorem underAlphaCrit_pure3 : underAlphaCrit (PMF.pure 3) = 1 / 2 := by
  obtain ⟨hp0, hmean, h2, hdm⟩ := pure3_setup; let p : PMF ℕ := PMF.pure 3
  have hp3 : (p 3).toReal = 1 := by simp [p]
  have hle3 : probLe p 3 = 1 := by
    rw [probLe_def, Finset.sum_eq_single 3 (fun j _ hj ↦ by
      simp [p, PMF.pure_apply_of_ne 3 j hj]) (by simp)]
    exact hp3
  have hlt3 : probLt p 3 = 0 := by rw [← add_right_cancel_iff (a := (p 3).toReal),
    ← probLe_eq_probLt_add, hle3, hp3, zero_add]
  have hnu_iff {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
      (1 : ℝ≥0∞) < nuENNReal p (bottomRemovalSeq p α) ↔ α < 1 / 2 := by
    have hl3 : bottomAlphaQuantile p α = 3 :=
      (bottomAlphaQuantile_unique hp0 hα (by rw [hlt3]; exact hα.1)
        (by rw [hle3]; exact hα.2.le)).symm
    have hr3 : bottomRemovalSeq p α 3 = α := by
      rw [← hl3, bottomRemovalSeq_apply_eq, hl3, hlt3, hp3]; ring
    rw [one_lt_nuENNReal_iff_of_secondMoment hp0 hmean
      (isAlphaSeq_bottomRemovalSeq hp0 hα).isRemovalSeq h2, nuReal_def, hdm,
      tsum_eq_single 3 fun j hj ↦ by simp [PMF.pure_apply_of_ne 3 j hj], hp3, hr3]
    norm_num; constructor <;> intro h <;> linarith
  have hset : {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 : ℝ≥0∞) < nuENNReal p (bottomRemovalSeq p α)} = Set.Ioo 0 (1 / 2) := by
    ext α; exact ⟨fun ⟨hα, hnu⟩ ↦ ⟨hα.1, (hnu_iff hα).mp hnu⟩,
      fun ⟨h0, h1⟩ ↦ ⟨⟨h0, by linarith⟩, (hnu_iff ⟨h0, by linarith⟩).mpr h1⟩⟩
  rw [underAlphaCrit_def, hset, csSup_Ioo (by norm_num)]

/-! ### 2. Erratum 4: Literal `sInf` Thresholds Evaluate to Zero -/

private lemma sInf_eq_zero_of_Ioo_subset {S : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ α ∈ S, 0 ≤ α) (hsub : Set.Ioo (0 : ℝ) δ ⊆ S) : sInf S = 0 := by
  refine le_antisymm ?_ (le_csInf ⟨δ / 2, hsub ⟨half_pos hδ, half_lt_self hδ⟩⟩ hlow)
  by_contra hpos; rw [not_le] at hpos
  let x : ℝ := min (sInf S / 2) (δ / 2)
  have hx_le := csInf_le ⟨0, hlow⟩ (hsub ⟨lt_min (half_pos hpos) (half_pos hδ),
    (min_le_right _ _).trans_lt (half_lt_self hδ)⟩)
  linarith [min_le_left (sInf S / 2) (δ / 2)]

private lemma nuReal_topRemovalSeq_lt_iff_literal {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 < nuReal p (topRemovalSeq p α) ↔
      pmfMean p + (topAlphaQuantile p α : ℝ) * ((topAlphaQuantile p α : ℝ) - 1) *
        (α - probGt p (topAlphaQuantile p α)) <
      ∑' j : ℕ, if j ≤ topAlphaQuantile p α then
        (j : ℝ) * ((j : ℝ) - 1) * (p j).toReal else 0 := by
  let k := topAlphaQuantile p α
  have hpk := (topAlphaQuantile_spec hp0 hα).2.2.2
  have hterm (j : ℕ) : (j : ℝ) * ((j : ℝ) - 1) * (1 - topRemovalSeq p α j) * (p j).toReal =
      (if j ≤ k then (j : ℝ) * ((j : ℝ) - 1) * (p j).toReal else 0) -
        (if j = k then (k : ℝ) * ((k : ℝ) - 1) * (α - probGt p k) else 0) := by
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · rw [topRemovalSeq_apply_lt hjk]; simp [hjk.le, hjk.ne]
    · rw [topRemovalSeq_apply_eq]; simp only [le_rfl, ↓reduceIte]; field_simp [hpk.ne']; ring
    · rw [topRemovalSeq_apply_gt hjk]; simp [not_le.mpr hjk, hjk.ne']
  have hs1 : Summable (fun j : ℕ ↦ if j ≤ k then (j : ℝ) * ((j : ℝ) - 1) * (p j).toReal else 0) :=
    summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; simp [show ¬ j ≤ k by omega]
  have hs2 : Summable (fun j : ℕ ↦ if j = k then
      (k : ℝ) * ((k : ℝ) - 1) * (α - probGt p k) else 0) :=
    summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by simp at hj; simp [hj]
  rw [nuReal_def, one_lt_div (pmfMean_pos hp0 hmean), tsum_congr hterm, hs1.tsum_sub hs2,
    tsum_ite_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma nuReal_bottomRemovalSeq_lt_iff_literal {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal)) :
    1 < nuReal p (bottomRemovalSeq p α) ↔
      pmfMean p + (bottomAlphaQuantile p α : ℝ) * ((bottomAlphaQuantile p α : ℝ) - 1) *
        (α - probLt p (bottomAlphaQuantile p α)) <
      ∑' j : ℕ, if bottomAlphaQuantile p α ≤ j then
        (j : ℝ) * ((j : ℝ) - 1) * (p j).toReal else 0 := by
  let l := bottomAlphaQuantile p α
  have hpl := (bottomAlphaQuantile_spec hp0 hα).2.2.2
  have hterm (j : ℕ) : (j : ℝ) * ((j : ℝ) - 1) * (1 - bottomRemovalSeq p α j) * (p j).toReal =
      (if l ≤ j then (j : ℝ) * ((j : ℝ) - 1) * (p j).toReal else 0) -
        (if j = l then (l : ℝ) * ((l : ℝ) - 1) * (α - probLt p l) else 0) := by
    rcases lt_trichotomy j l with hjl | rfl | hjl
    · rw [bottomRemovalSeq_apply_lt hjl]; simp [not_le.mpr hjl, hjl.ne]
    · rw [bottomRemovalSeq_apply_eq]; simp only [le_rfl, ↓reduceIte]; field_simp [hpl.ne']; ring
    · rw [bottomRemovalSeq_apply_gt hjl]; simp [hjl.le, hjl.ne']
  have hs_orig : Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * (p j).toReal) :=
    (h2.sub hmean).congr fun j ↦ by ring
  have hs1 : Summable (fun j : ℕ ↦ if l ≤ j then (j : ℝ) * ((j : ℝ) - 1) * (p j).toReal else 0) :=
    Summable.of_nonneg_of_le (fun j ↦ by
      split_ifs <;> [exact mul_nonneg (by simpa using nu_coef_nonneg isRemovalSeq_zero j)
        ENNReal.toReal_nonneg; exact le_rfl]) (fun j ↦ by
      split_ifs <;> [exact le_rfl; exact mul_nonneg
        (by simpa using nu_coef_nonneg isRemovalSeq_zero j) ENNReal.toReal_nonneg]) hs_orig
  have hs2 : Summable (fun j : ℕ ↦ if j = l then
      (l : ℝ) * ((l : ℝ) - 1) * (α - probLt p l) else 0) :=
    summable_of_ne_finset_zero (s := {l}) fun j hj ↦ by simp at hj; simp [hj]
  rw [nuReal_def, one_lt_div (pmfMean_pos hp0 hmean), tsum_congr hterm, hs1.tsum_sub hs2,
    tsum_ite_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Erratum 4 (universal collapse of literal `sInf` thresholds)**: whenever `1 < nuOrigENNReal p`,
both literal paper `sInf {α : ℝ | 0 < α ∧ ...}` sets equal `0`. -/
theorem erratum_crit_sInf_eq_zero {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hnu : (1 : ℝ≥0∞) < nuOrigENNReal p) :
    sInf {α : ℝ | 0 < α ∧ (1 : ℝ≥0∞) < nuENNReal p (topRemovalSeq p α)} = 0 ∧
      sInf {α : ℝ | 0 < α ∧ (1 : ℝ≥0∞) < nuENNReal p (bottomRemovalSeq p α)} = 0 := by
  have hbar := barAlphaCrit_pos hp0 hmean hnu
  have hbar1 := barAlphaCrit_lt_one hp0 hmean
  refine ⟨sInf_eq_zero_of_Ioo_subset hbar (fun _ h ↦ h.1.le) fun α hα ↦ ⟨hα.1, ?_⟩,
    sInf_eq_zero_of_Ioo_subset hbar (fun _ h ↦ h.1.le) fun α hα ↦ ⟨hα.1, ?_⟩⟩
  · exact (alpha_lt_barAlphaCrit_iff hp0 hmean ⟨hα.1, hα.2.trans hbar1⟩).mp hα.2
  · exact (alpha_lt_underAlphaCrit_iff hp0 hmean ⟨hα.1, hα.2.trans hbar1⟩).mp
      (hα.2.trans_le (barAlphaCrit_le_underAlphaCrit hp0))

/-- **Erratum 4 (literal indicator form)**: under finite second moment, the literal
`new.tex` lines 330–331
$\inf\{\alpha > 0 : \mathbb{E}[D(D-1)\mathbf{1}\{D \le k_\alpha\}] > \cdots\}$ and
$\inf\{\alpha > 0 : \mathbb{E}[D(D-1)\mathbf{1}\{D \ge l_\alpha\}] > \cdots\}$ formulas both
evaluate to `0` whenever `1 < nuOrigENNReal p`. -/
theorem erratum_crit_sInf_literal_eq_zero {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hnu : (1 : ℝ≥0∞) < nuOrigENNReal p)
    (h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal)) :
    sInf {α : ℝ | 0 < α ∧
      pmfMean p + (topAlphaQuantile p α : ℝ) * ((topAlphaQuantile p α : ℝ) - 1) *
        (α - probGt p (topAlphaQuantile p α)) <
      ∑' j : ℕ, if j ≤ topAlphaQuantile p α then
        (j : ℝ) * ((j : ℝ) - 1) * (p j).toReal else 0} = 0 ∧
    sInf {α : ℝ | 0 < α ∧
      pmfMean p + (bottomAlphaQuantile p α : ℝ) * ((bottomAlphaQuantile p α : ℝ) - 1) *
        (α - probLt p (bottomAlphaQuantile p α)) <
      ∑' j : ℕ, if bottomAlphaQuantile p α ≤ j then
        (j : ℝ) * ((j : ℝ) - 1) * (p j).toReal else 0} = 0 := by
  have hbar := barAlphaCrit_pos hp0 hmean hnu
  have hbar1 := barAlphaCrit_lt_one hp0 hmean
  refine ⟨sInf_eq_zero_of_Ioo_subset hbar (fun _ h ↦ h.1.le) fun α hα ↦ ⟨hα.1, ?_⟩,
    sInf_eq_zero_of_Ioo_subset hbar (fun _ h ↦ h.1.le) fun α hα ↦ ⟨hα.1, ?_⟩⟩
  · have hα1 : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1, hα.2.trans hbar1⟩
    rw [← nuReal_topRemovalSeq_lt_iff_literal hp0 hmean hα1,
      ← one_lt_nuENNReal_topRemovalSeq_iff hp0 hmean hα1]
    exact (alpha_lt_barAlphaCrit_iff hp0 hmean hα1).mp hα.2
  · have hα1 : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1, hα.2.trans hbar1⟩
    rw [← nuReal_bottomRemovalSeq_lt_iff_literal hp0 hmean hα1 h2,
      ← one_lt_nuENNReal_iff_of_secondMoment hp0 hmean
        (isAlphaSeq_bottomRemovalSeq hp0 hα1).isRemovalSeq h2]
    exact (alpha_lt_underAlphaCrit_iff hp0 hmean hα1).mp
      (hα.2.trans_le (barAlphaCrit_le_underAlphaCrit hp0))

/-- **Erratum 4 (`PMF.pure 3` witness at `α = 1 / 4`)**: `barAlphaCrit (PMF.pure 3) = 1 / 2` and
`underAlphaCrit (PMF.pure 3) = 1 / 2`, whereas both literal `sInf` expressions equal `0 ≤ 1 / 4`
even though `1 < nuENNReal` and `0 < giantVertexProp` at `α = 1 / 4` for both top and bottom
removal. -/
theorem erratum_crit_sInf_pure3 :
    let p : PMF ℕ := PMF.pure 3
    let α : ℝ := 1 / 4
    p 0 = 0 ∧ Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal) ∧ (1 : ℝ≥0∞) < nuOrigENNReal p ∧
      barAlphaCrit p = 1 / 2 ∧ underAlphaCrit p = 1 / 2 ∧
      sInf {β : ℝ | 0 < β ∧ (1 : ℝ≥0∞) < nuENNReal p (topRemovalSeq p β)} = 0 ∧
      sInf {β : ℝ | 0 < β ∧ (1 : ℝ≥0∞) < nuENNReal p (bottomRemovalSeq p β)} = 0 ∧
      sInf {β : ℝ | 0 < β ∧ (1 : ℝ≥0∞) < nuENNReal p (topRemovalSeq p β)} ≤ α ∧
      sInf {β : ℝ | 0 < β ∧ (1 : ℝ≥0∞) < nuENNReal p (bottomRemovalSeq p β)} ≤ α ∧
      (1 : ℝ≥0∞) < nuENNReal p (topRemovalSeq p α) ∧
      (1 : ℝ≥0∞) < nuENNReal p (bottomRemovalSeq p α) ∧
      0 < giantVertexProp p (topRemovalSeq p α) ∧
      0 < giantVertexProp p (bottomRemovalSeq p α) := by
  obtain ⟨hp0, hmean, _, hdm⟩ := pure3_setup; let p : PMF ℕ := PMF.pure 3; let α : ℝ := 1 / 4
  have hnu0 : (1 : ℝ≥0∞) < nuOrigENNReal p := by
    rw [nuOrigENNReal_def, one_lt_nuENNReal_iff_of_secondMoment hp0 hmean isRemovalSeq_zero
      pure3_setup.2.2.1, nuReal_def, hdm,
      tsum_eq_single 3 fun j hj ↦ by simp [PMF.pure_apply_of_ne 3 j hj]]
    simp; norm_num
  obtain ⟨hs_top, hs_bot⟩ := erratum_crit_sInf_eq_zero hp0 hmean hnu0
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [α]; constructor <;> norm_num
  have hbar := barAlphaCrit_pure3; have hunder := underAlphaCrit_pure3
  have hnu_top : (1 : ℝ≥0∞) < nuENNReal p (topRemovalSeq p α) :=
    (alpha_lt_barAlphaCrit_iff hp0 hmean hα).mp (by rw [hbar]; dsimp [α]; norm_num)
  have hnu_bot : (1 : ℝ≥0∞) < nuENNReal p (bottomRemovalSeq p α) :=
    (alpha_lt_underAlphaCrit_iff hp0 hmean hα).mp (by rw [hunder]; dsimp [α]; norm_num)
  exact ⟨hp0, hmean, hnu0, hbar, hunder, hs_top, hs_bot, by rw [hs_top]; norm_num,
    by rw [hs_bot]; norm_num, hnu_top, hnu_bot,
    ((isAlphaSeq_topRemovalSeq hp0 hα).giantVertexProp_pos_iff hp0 hmean).mpr hnu_top,
    ((isAlphaSeq_bottomRemovalSeq hp0 hα).giantVertexProp_pos_iff hp0 hmean).mpr hnu_bot⟩

end Papers.arxiv_2303_16596

end
