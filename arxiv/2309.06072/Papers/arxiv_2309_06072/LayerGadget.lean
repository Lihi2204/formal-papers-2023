module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lech Duraj, Ross J. Kang, Hoang La, Jonathan Narboni, Filip Pokrývka, Clément Rambaud, and
Amadeus Reinald, "The χ-binding function of d-directional segment graphs", arXiv:2309.06072,
https://arxiv.org/abs/2309.06072v1 (published in Discrete & Computational Geometry, 2025,
https://doi.org/10.1007/s00454-025-00737-2). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2309_06072.CopyConfig

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Pillar-Covering Invariant and Layer Gadgets

This module develops the geometric building blocks used inside each inductive step
$\mathcal{H}_{i-1} \mapsto \mathcal{H}_i$ of the even-$\omega$ lower bound:
1. The pillar-covering invariant `PillaredConfig.PillarsCover` for copied configurations
   $\mathcal{C}^{(k)}$ and their positive square homotheties.
2. The new slope $\gamma$ (`layerSlope`), defined as the minimum probe aspect ratio of
   $\mathcal{H}$ divided by $4t$, and the vertical partition of each probe $Q$ into $4t$
   equal-height horizontal layers `layerRect`.
3. For each layer $L_j(Q)$ ($1 \le j \le 4t - 1$), the collinear pair of slope-$\gamma$ segments
   $D_1^j, D_2^j$ meeting at a single shared endpoint and the pair of new probes
   $P_{D_1^j}, P_{D_2^j}$ strictly inside $L_j(Q)$ (`LayerGadget`, `mkLayerGadget`).

## Main declarations

* `Papers.arxiv_2309_06072.PillaredConfig.PillarsCover`,
  `Papers.arxiv_2309_06072.copyPillared_pillarsCover`,
  `Papers.arxiv_2309_06072.PillaredConfig.PillarsCover.scaledCopy`: every segment hitting a probe
  of
  $\mathcal{C}^{(k)}$ (or a scaled copy thereof) intersects that probe inside a single pillar.
* `Papers.arxiv_2309_06072.minProbeAspectRatio`, `Papers.arxiv_2309_06072.layerSlope`,
  `Papers.arxiv_2309_06072.layerRect`: the new
  slope $\gamma$ and the $4t$ equal-height horizontal layers of a probe.
* `Papers.arxiv_2309_06072.LayerGadget`, `Papers.arxiv_2309_06072.mkLayerGadget`: the segments
  $D_1^j, D_2^j$ and probes
  $P_{D_1^j}, P_{D_2^j}$ inside layer $L_j(Q)$, together with all crossing, disjointness, slope,
  and root properties.
* `Papers.arxiv_2309_06072.witnessConfig`,
  `Papers.arxiv_2309_06072.witnessConfig_copyConfig_two_nonvacuous`: concrete
  non-degenerate witness configuration demonstrating joint satisfiability of `copyConfig` and
  `PillarsCover`.

## Source correspondence

Formalizes the layer decomposition and diagonal segment/probe gadgets inside Section 3 of Duraj,
Kang, La, Narboni, Pokrývka, Rambaud, and
Reinald, *The $\chi$-binding function of $d$-directional segment graphs* (`arXiv:2309.06072`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06072

open SimpleGraph

/-! ### Pillar-covering invariant for copied configurations -/

section PillarsCover

lemma scaledCopy_probe_subset_parent_rect {C : SegmentConfig} {R P : Rect2D}
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (hRP : R.toSet ⊆ P.toSet) (hPx : P.xMax = 1)
    {P' : Rect2D} (hP' : P' ∈ (C.scaledCopy R hRsq hRsub).probes) :
    P'.toSet ⊆ P.toSet ∧ R.xMin ≤ P'.xMin ∧ R.yMin ≤ P'.yMin ∧ P'.yMax ≤ R.yMax := by
  obtain ⟨Q, hQ, hle, rfl⟩ := SegmentConfig.mem_scaledCopy_probes.mp hP'
  have hQb := Rect2D.bounds_of_subset_unitSquare (C.probes_subset Q hQ)
  have hRP1 : P.xMin ≤ R.xMin :=
    ((Rect2D.mem_toSet_iff P _).mp (hRP ((Rect2D.mem_toSet_iff R (R.xMin, R.yMin)).mpr
      ⟨le_rfl, R.hx.le, le_rfl, R.hy.le⟩))).1
  have hRP3 : P.yMin ≤ R.yMin :=
    ((Rect2D.mem_toSet_iff P _).mp (hRP ((Rect2D.mem_toSet_iff R (R.xMin, R.yMin)).mpr
      ⟨le_rfl, R.hx.le, le_rfl, R.hy.le⟩))).2.2.1
  have hRP4 : R.yMax ≤ P.yMax :=
    ((Rect2D.mem_toSet_iff P _).mp (hRP ((Rect2D.mem_toSet_iff R (R.xMin, R.yMax)).mpr
      ⟨le_rfl, R.hx.le, R.hy.le, le_rfl⟩))).2.2.2
  have hw := R.width_pos; have hh := R.height_pos
  have hx1 : R.xMin ≤ ((R.scaleRect Q).rightExtension hle).xMin := by
    simp only [Rect2D.rightExtension_xMin, Rect2D.scaleRect_xMin]; nlinarith [hQb.1]
  have hy1 : R.yMin ≤ ((R.scaleRect Q).rightExtension hle).yMin := by
    simp only [Rect2D.rightExtension_yMin, Rect2D.scaleRect_yMin]; nlinarith [hQb.2.2.1]
  have hy2 : ((R.scaleRect Q).rightExtension hle).yMax ≤ R.yMax := by
    simp only [Rect2D.rightExtension_yMax, Rect2D.scaleRect_yMax]
    have hRy : R.yMin + R.height * 1 = R.yMax := by rw [Rect2D.height_def]; ring
    nlinarith [hQb.2.2.2]
  refine ⟨fun p hp ↦ ?_, hx1, hy1, hy2⟩
  rw [Rect2D.mem_toSet_iff] at hp ⊢
  simp only [Rect2D.rightExtension_xMax] at hp
  exact ⟨hRP1.trans (hx1.trans hp.1), hp.2.1.trans hPx.ge, hRP3.trans (hy1.trans hp.2.2.1),
    (hp.2.2.2.trans hy2).trans hRP4⟩

/-- `PillarsCover` is preserved under positive square homotheties `PillaredConfig.scaledCopy`. -/
lemma PillaredConfig.PillarsCover.scaledCopy {k : ℕ} {Pcfg : PillaredConfig k}
    (hcov : Pcfg.PillarsCover) (R : Rect2D) (hRsq : R.IsSquare)
    (hRsub : R.toSet ⊆ unitSquare.toSet) :
    (Pcfg.scaledCopy R hRsq hRsub).PillarsCover := by
  intro Q' hQ' S' hS'
  rw [mem_hittingSegments, PillaredConfig.scaledCopy_config] at hS'
  rw [PillaredConfig.scaledCopy_config] at hQ'
  obtain ⟨hS'm, p, hpS', hpQ'⟩ := hS'
  obtain ⟨S, hS, rfl⟩ := SegmentConfig.mem_scaledCopy_segments.mp hS'm
  obtain ⟨hle, heq⟩ := scaledPreimageProbe_spec hRsq hRsub Q' hQ'
  set Q := (scaledPreimageProbe hRsq hRsub Q' hQ').1
  set hQ := (scaledPreimageProbe hRsq hRsub Q' hQ').2
  have hinter_eq : (R.scaleSegment S).toSet ∩ Q'.toSet =
      R.homothety '' (S.toSet ∩ Q.toSet) := by
    rw [← heq, Set.image_inter R.homothety_injective, ← R.toSet_scaleSegment, ← R.toSet_scaleRect]
    apply Set.Subset.antisymm
    · intro q ⟨hqS, hqExt⟩
      refine ⟨hqS, ?_⟩
      have hqR :=
        R.scaleSegment_subset_of_subset_unitSquare S (Pcfg.config.segments_subset S hS) hqS
      rw [Rect2D.mem_toSet_iff] at hqExt hqR ⊢
      exact ⟨hqExt.1, (Rect2D.scaleRect_xMax_of_probe (Pcfg.config.probes_isProbe Q hQ).1).symm ▸
        hqR.2.1, hqExt.2.2.1, hqExt.2.2.2⟩
    · exact Set.inter_subset_inter_right _ (Rect2D.subset_rightExtension _ _)
  have hne : (S.toSet ∩ Q.toSet).Nonempty := by
    have hp' : p ∈ R.homothety '' (S.toSet ∩ Q.toSet) := hinter_eq ▸ ⟨hpS', hpQ'⟩
    exact Set.image_nonempty.mp ⟨p, hp'⟩
  obtain ⟨j, hj⟩ := hcov Q hQ S (mem_hittingSegments.mpr ⟨hS, hne⟩)
  refine ⟨j, ?_⟩
  rw [hinter_eq]
  change R.homothety '' (S.toSet ∩ Q.toSet) ⊆ (R.scaleRect (Pcfg.pillars Q hQ j)).toSet
  rw [R.toSet_scaleRect]
  exact Set.image_mono hj

lemma PillaredConfig.pillars_xMin_antitone {k : ℕ} (Pcfg : PillaredConfig k)
    {Q : Rect2D} (hQ : Q ∈ Pcfg.config.probes) {a b : Fin k} (hab : a ≤ b) :
    (Pcfg.pillars Q hQ b).xMin ≤ (Pcfg.pillars Q hQ a).xMin := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact ((Pcfg.pillars Q hQ b).hx.trans (Pcfg.pillars_strict_order Q hQ hlt)).le

lemma PillaredConfig.pillars_xMax_antitone {k : ℕ} (Pcfg : PillaredConfig k)
    {Q : Rect2D} (hQ : Q ∈ Pcfg.config.probes) {a b : Fin k} (hab : a ≤ b) :
    (Pcfg.pillars Q hQ b).xMax ≤ (Pcfg.pillars Q hQ a).xMax := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact ((Pcfg.pillars_strict_order Q hQ hlt).trans (Pcfg.pillars Q hQ a).hx).le

lemma PillaredConfig.PillarsCover.no_segment_between {k : ℕ} {Pcfg : PillaredConfig k}
    (hcov : Pcfg.PillarsCover) {Q : Rect2D} (hQ : Q ∈ Pcfg.config.probes)
    {a b : Fin k} (hab : b.val = a.val + 1)
    {p : ℝ × ℝ} (hpQ : p ∈ Q.toSet)
    (hleft : (Pcfg.pillars Q hQ b).xMax < p.1) (hright : p.1 < (Pcfg.pillars Q hQ a).xMin) :
    ∀ S ∈ Pcfg.config.segments, p ∉ S.toSet := by
  intro S hS hpS
  obtain ⟨m, hm⟩ := hcov Q hQ S (mem_hittingSegments.mpr ⟨hS, ⟨p, hpS, hpQ⟩⟩)
  have hpm := (Rect2D.mem_toSet_iff _ p).mp (hm ⟨hpS, hpQ⟩)
  by_cases hma : m ≤ a
  · have := Pcfg.pillars_xMin_antitone hQ hma
    linarith [hpm.1]
  · have hbm : b ≤ m := by
      rw [Fin.le_iff_val_le_val]
      rw [Fin.le_iff_val_le_val] at hma
      omega
    have := Pcfg.pillars_xMax_antitone hQ hbm
    linarith [hpm.2.1]

end PillarsCover

/-! ### Slope $\gamma$ and horizontal layer decomposition -/

section Layers

/-- The minimum aspect ratio over all probes of a configuration `C` with nonempty probe set. -/
noncomputable def minProbeAspectRatio (C : SegmentConfig) (hne : C.probes.Nonempty) : ℝ := by
  classical exact (C.probes.image Rect2D.aspectRatio).min' (hne.image _)

lemma minProbeAspectRatio_pos (C : SegmentConfig) (hne : C.probes.Nonempty) :
    0 < minProbeAspectRatio C hne := by
  classical
  obtain ⟨P, hP, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image Rect2D.aspectRatio))
  change 0 < (C.probes.image Rect2D.aspectRatio).min' (hne.image _)
  rw [← heq]
  exact P.aspectRatio_pos

lemma minProbeAspectRatio_le {C : SegmentConfig} (hne : C.probes.Nonempty)
    {Q : Rect2D} (hQ : Q ∈ C.probes) :
    minProbeAspectRatio C hne ≤ Q.aspectRatio := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hQ)

/-- The new slope $\gamma$ for the $d$-th step: the minimum aspect ratio of all probes in `C`,
divided by $4t$. -/
noncomputable def layerSlope (C : SegmentConfig) (hne : C.probes.Nonempty) (t : ℕ) : ℝ :=
  minProbeAspectRatio C hne / (4 * t : ℝ)

lemma layerSlope_pos (C : SegmentConfig) (hne : C.probes.Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    0 < layerSlope C hne t := by
  have htR : (0 : ℝ) < (4 * t : ℝ) := by positivity
  exact div_pos (minProbeAspectRatio_pos C hne) htR

lemma layerSlope_mul_scaleRect_width_le {C : SegmentConfig} (hne : C.probes.Nonempty)
    {t : ℕ} (ht : 1 ≤ t) {R : Rect2D} (hRsq : R.IsSquare) {Q₀ : Rect2D} (hQ₀ : Q₀ ∈ C.probes) :
    layerSlope C hne t * (R.scaleRect Q₀).width ≤ (R.scaleRect Q₀).height / (4 * t : ℝ) := by
  have htR : (0 : ℝ) < (4 * t : ℝ) := by positivity
  have hw : 0 < (R.scaleRect Q₀).width := (R.scaleRect Q₀).width_pos
  have hmin : minProbeAspectRatio C hne ≤ (R.scaleRect Q₀).aspectRatio := by
    rw [R.aspectRatio_scaleRect_of_isSquare hRsq Q₀]
    exact minProbeAspectRatio_le hne hQ₀
  have hmul : minProbeAspectRatio C hne * (R.scaleRect Q₀).width ≤ (R.scaleRect Q₀).height := by
    have := mul_le_mul_of_nonneg_right hmin hw.le
    rwa [Rect2D.aspectRatio_def, div_mul_cancel₀ _ hw.ne'] at this
  rw [layerSlope, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hmul htR.le

/-- The `j`-th horizontal layer `L_j(Q)` (counted from the top, `j = 0` at the top) obtained by
partitioning `Q` vertically into `4 * t` equal-height rectangles. -/
noncomputable def layerRect (Q : Rect2D) {t : ℕ} (ht : 1 ≤ t) (j : Fin (4 * t)) : Rect2D where
  xMin := Q.xMin
  xMax := Q.xMax
  yMin := Q.yMax - ((j.val + 1 : ℕ) : ℝ) * (Q.height / (4 * t : ℝ))
  yMax := Q.yMax - (j.val : ℝ) * (Q.height / (4 * t : ℝ))
  hx := Q.hx
  hy := by
    have hstep : 0 < Q.height / (4 * t : ℝ) := div_pos Q.height_pos (by positivity)
    push_cast
    linarith

@[simp] lemma layerRect_xMin (Q : Rect2D) {t : ℕ} (ht : 1 ≤ t) (j : Fin (4 * t)) :
    (layerRect Q ht j).xMin = Q.xMin := rfl

@[simp] lemma layerRect_xMax (Q : Rect2D) {t : ℕ} (ht : 1 ≤ t) (j : Fin (4 * t)) :
    (layerRect Q ht j).xMax = Q.xMax := rfl

lemma layerRect_height (Q : Rect2D) {t : ℕ} (ht : 1 ≤ t) (j : Fin (4 * t)) :
    (layerRect Q ht j).height = Q.height / (4 * t : ℝ) := by
  rw [Rect2D.height_def]
  simp only [layerRect]
  push_cast
  ring

lemma layerRect_yMin_ge (Q : Rect2D) {t : ℕ} (ht : 1 ≤ t) (j : Fin (4 * t)) :
    Q.yMin ≤ (layerRect Q ht j).yMin := by
  have hstep : 0 < Q.height / (4 * t : ℝ) := div_pos Q.height_pos (by positivity)
  have hjle : ((j.val + 1 : ℕ) : ℝ) ≤ (4 * t : ℝ) := by exact_mod_cast j.isLt
  have hmul : ((j.val + 1 : ℕ) : ℝ) * (Q.height / (4 * t : ℝ)) ≤ Q.height := by
    have h4t : (4 * t : ℝ) ≠ 0 := by positivity
    calc ((j.val + 1 : ℕ) : ℝ) * (Q.height / (4 * t : ℝ))
        ≤ (4 * t : ℝ) * (Q.height / (4 * t : ℝ)) := mul_le_mul_of_nonneg_right hjle hstep.le
      _ = Q.height := mul_div_cancel₀ _ h4t
  change Q.yMin ≤ Q.yMax - ((j.val + 1 : ℕ) : ℝ) * (Q.height / (4 * t : ℝ))
  rw [Rect2D.height_def] at hmul ⊢
  linarith

lemma layerRect_yMax_le (Q : Rect2D) {t : ℕ} (ht : 1 ≤ t) (j : Fin (4 * t)) :
    (layerRect Q ht j).yMax ≤ Q.yMax := by
  have hstep : 0 ≤ Q.height / (4 * t : ℝ) := (div_pos Q.height_pos (by positivity)).le
  have hj : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have hmul : 0 ≤ (j.val : ℝ) * (Q.height / (4 * t : ℝ)) := mul_nonneg hj hstep
  simp only [layerRect]
  linarith

lemma layerRect_subset (Q : Rect2D) {t : ℕ} (ht : 1 ≤ t) (j : Fin (4 * t)) :
    (layerRect Q ht j).toSet ⊆ Q.toSet := by
  intro p hp
  rw [Rect2D.mem_toSet_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, (layerRect_yMin_ge Q ht j).trans hp.2.2.1,
    hp.2.2.2.trans (layerRect_yMax_le Q ht j)⟩

lemma layerRect_yMax_le_yMin_of_lt (Q : Rect2D) {t : ℕ} (ht : 1 ≤ t)
    {j₁ j₂ : Fin (4 * t)} (hlt : j₁ < j₂) :
    (layerRect Q ht j₂).yMax ≤ (layerRect Q ht j₁).yMin := by
  have hstep : 0 ≤ Q.height / (4 * t : ℝ) := (div_pos Q.height_pos (by positivity)).le
  have hj : ((j₁.val + 1 : ℕ) : ℝ) ≤ (j₂.val : ℝ) := by exact_mod_cast hlt
  have hmul := mul_le_mul_of_nonneg_right hj hstep
  simp only [layerRect]
  linarith

end Layers

/-! ### Diagonal segments and probes inside a layer -/

section LayerGadget

/-- The diagonal segments `seg1` ($D_1^j$) and `seg2` ($D_2^j$) and new probes `probe1`
($P_{D_1^j}$) and `probe2` ($P_{D_2^j}$) placed inside layer `j` (`1 ≤ j.val`) of a probe `Q`
of a scaled copy of `H`, together with their defining coordinates. -/
structure LayerGadget where
  /-- Left endpoint $x$-coordinate of `seg1`. -/
  xL : ℝ
  /-- Shared endpoint $x$-coordinate of `seg1` and `seg2`. -/
  xSplit : ℝ
  /-- Right endpoint $x$-coordinate of `seg2`. -/
  xR : ℝ
  /-- First diagonal segment $D_1^j$ (slope $\gamma$, spanning $[x_L, x_{\mathrm{split}}]$). -/
  seg1 : PlaneSegment
  /-- Second diagonal segment $D_2^j$ (slope $\gamma$, spanning $[x_{\mathrm{split}}, x_R]$). -/
  seg2 : PlaneSegment
  /-- First new probe $P_{D_1^j}$ crossed vertically by `seg1` and pillars $I_0^Q, \dots, I_j^Q$. -/
  probe1 : Rect2D
  /-- Second new probe $P_{D_2^j}$ crossed vertically by `seg2` and pillars
  $I_0^Q, \dots, I_{j-1}^Q$. -/
  probe2 : Rect2D
  /-- Root cutoff for `probe1`. -/
  root1 : ℝ
  /-- Root cutoff for `probe2`. -/
  root2 : ℝ

/-- Construct the layer gadget inside layer `j` (`1 ≤ j.val`) of a probe `Q` of
`H.scaledCopy R hRsq hRsub`. -/
noncomputable def mkLayerGadget {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHne : H.config.probes.Nonempty)
    (R : Rect2D) (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (Q : Rect2D) (hQ : Q ∈ (H.scaledCopy R hRsq hRsub).config.probes)
    (j : Fin (4 * t)) (hj : 1 ≤ j.val) : LayerGadget :=
  let HP := H.scaledCopy R hRsq hRsub
  let γ := layerSlope H.config hHne t
  let iPrev : Fin (4 * t + 1) := ⟨j.val - 1, by omega⟩
  let iCur : Fin (4 * t + 1) := ⟨j.val, by omega⟩
  let iNext : Fin (4 * t + 1) := ⟨j.val + 1, by omega⟩
  let iLast : Fin (4 * t + 1) := ⟨4 * t, by omega⟩
  let rQ := HP.rootRight Q hQ
  let xL := (rQ + (HP.pillars Q hQ iLast).xMin) / 2
  let g1 := (HP.pillars Q hQ iNext).xMax
  let xSplit := (g1 + (HP.pillars Q hQ iCur).xMin) / 2
  let g2 := (HP.pillars Q hQ iCur).xMax
  let xR := (g2 + (HP.pillars Q hQ iPrev).xMin) / 2
  let L := layerRect Q ht j
  let yOf : ℝ → ℝ := fun x ↦ L.yMin + (L.height - γ * (xR - xL)) / 2 + γ * (x - xL)
  let x1Min := (3 * g1 + xSplit) / 4
  let a1 := (g1 + xSplit) / 2
  let b1 := (g1 + 3 * xSplit) / 4
  let x2Min := (3 * g2 + xR) / 4
  let a2 := (g2 + xR) / 2
  let b2 := (g2 + 3 * xR) / 4
  have hγpos : 0 < γ := layerSlope_pos H.config hHne ht
  have hg1_lt_cur : g1 < (HP.pillars Q hQ iCur).xMin :=
    HP.pillars_strict_order Q hQ (show iCur < iNext by simp [Fin.lt_def, iCur, iNext])
  have hg2_lt_prev : g2 < (HP.pillars Q hQ iPrev).xMin :=
    HP.pillars_strict_order Q hQ (show iPrev < iCur by simp [Fin.lt_def, iPrev, iCur]; omega)
  have hprev_le : (HP.pillars Q hQ iPrev).xMax ≤ 1 := HP.pillars_xMax_le Q hQ iPrev
  have hprev_lt : (HP.pillars Q hQ iPrev).xMin < 1 := (HP.pillars Q hQ iPrev).hx.trans_le hprev_le
  have hcur_lt : (HP.pillars Q hQ iCur).xMin < 1 :=
    ((HP.pillars Q hQ iCur).hx.trans hg2_lt_prev).trans hprev_lt
  { xL := xL
    xSplit := xSplit
    xR := xR
    seg1 := ⟨(xL, yOf xL), (xSplit, yOf xSplit)⟩
    seg2 := ⟨(xSplit, yOf xSplit), (xR, yOf xR)⟩
    probe1 :=
      { xMin := x1Min
        xMax := 1
        yMin := yOf a1
        yMax := yOf b1
        hx := by dsimp only [x1Min, xSplit]; linarith [hg1_lt_cur, hcur_lt]
        hy := by
          dsimp only [yOf, a1, b1, xSplit]
          nlinarith [hg1_lt_cur] }
    probe2 :=
      { xMin := x2Min
        xMax := 1
        yMin := yOf a2
        yMax := yOf b2
        hx := by dsimp only [x2Min, xR]; linarith [hg2_lt_prev, hprev_lt]
        hy := by
          dsimp only [yOf, a2, b2, xR]
          nlinarith [hg2_lt_prev] }
    root1 := (x1Min + a1) / 2
    root2 := (x2Min + a2) / 2 }

lemma mkLayerGadget_coords {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHne : H.config.probes.Nonempty)
    (R : Rect2D) (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (Q : Rect2D) (hQ : Q ∈ (H.scaledCopy R hRsq hRsub).config.probes)
    (j : Fin (4 * t)) (hj : 1 ≤ j.val) :
    Q.xMin < (H.scaledCopy R hRsq hRsub).rootRight Q hQ ∧
      (H.scaledCopy R hRsq hRsub).rootRight Q hQ <
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL <
        ((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨4 * t, by omega⟩).xMin ∧
      ((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val + 1, by omega⟩).xMax <
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xSplit ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xSplit <
        ((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val, by omega⟩).xMin ∧
      ((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val, by omega⟩).xMax <
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR <
        ((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val - 1, by omega⟩).xMin ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR < R.xMax ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL <
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xSplit ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xSplit <
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR ∧
      layerSlope H.config hHne t *
        ((mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR -
          (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL) <
        (layerRect Q ht j).height := by
  set HP := H.scaledCopy R hRsq hRsub
  set G := mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj
  set γ := layerSlope H.config hHne t
  set L := layerRect Q ht j
  set iPrev : Fin (4 * t + 1) := ⟨j.val - 1, by omega⟩
  set iCur : Fin (4 * t + 1) := ⟨j.val, by omega⟩
  set iNext : Fin (4 * t + 1) := ⟨j.val + 1, by omega⟩
  set iLast : Fin (4 * t + 1) := ⟨4 * t, by omega⟩
  have h1 : Q.xMin < HP.rootRight Q hQ := HP.rootRight_gt_xMin Q hQ
  have h2 : HP.rootRight Q hQ < (HP.pillars Q hQ iLast).xMin :=
    HP.rootRight_lt_pillars_xMin Q hQ iLast
  have h3 : (HP.pillars Q hQ iNext).xMax < (HP.pillars Q hQ iCur).xMin :=
    HP.pillars_strict_order Q hQ (show iCur < iNext by simp [Fin.lt_def, iCur, iNext])
  have h4 : (HP.pillars Q hQ iCur).xMax < (HP.pillars Q hQ iPrev).xMin :=
    HP.pillars_strict_order Q hQ (show iPrev < iCur by simp [Fin.lt_def, iPrev, iCur]; omega)
  have h5 : (HP.pillars Q hQ iPrev).xMax ≤ R.xMax :=
    H.scaledCopy_pillars_xMax_le_xMax R hRsq hRsub hQ iPrev
  have h6 : (HP.pillars Q hQ iLast).xMin < (HP.pillars Q hQ iNext).xMax := by
    have hle : iNext ≤ iLast := by simp [Fin.le_iff_val_le_val, iNext, iLast]
    exact (HP.pillars Q hQ iLast).hx.trans_le (HP.pillars_xMax_antitone hQ hle)
  have h7 : (HP.pillars Q hQ iCur).xMin < (HP.pillars Q hQ iCur).xMax := (HP.pillars Q hQ iCur).hx
  have h8 : (HP.pillars Q hQ iPrev).xMin < (HP.pillars Q hQ iPrev).xMax :=
    (HP.pillars Q hQ iPrev).hx
  have hxL : G.xL = (HP.rootRight Q hQ + (HP.pillars Q hQ iLast).xMin) / 2 := rfl
  have hxS : G.xSplit = ((HP.pillars Q hQ iNext).xMax + (HP.pillars Q hQ iCur).xMin) / 2 := rfl
  have hxR : G.xR = ((HP.pillars Q hQ iCur).xMax + (HP.pillars Q hQ iPrev).xMin) / 2 := rfl
  have hγpos : 0 < γ := layerSlope_pos H.config hHne ht
  obtain ⟨hle, heq⟩ := scaledPreimageProbe_spec hRsq hRsub Q hQ
  set Q₀ := (scaledPreimageProbe hRsq hRsub Q hQ).1
  set hQ₀ := (scaledPreimageProbe hRsq hRsub Q hQ).2
  have hQmin : Q.xMin = (R.scaleRect Q₀).xMin :=
    (congrArg Rect2D.xMin heq).symm.trans (Rect2D.rightExtension_xMin _ _)
  have hQh : Q.height = (R.scaleRect Q₀).height := by
    rw [Rect2D.height_def, Rect2D.height_def,
      (congrArg Rect2D.yMax heq).symm.trans (Rect2D.rightExtension_yMax _ _),
      (congrArg Rect2D.yMin heq).symm.trans (Rect2D.rightExtension_yMin _ _)]
  have hQmax : (R.scaleRect Q₀).xMax = R.xMax :=
    Rect2D.scaleRect_xMax_of_probe (H.config.probes_isProbe Q₀ hQ₀).1
  have hdx : G.xR - G.xL < (R.scaleRect Q₀).width := by
    rw [Rect2D.width_def, hQmax, ← hQmin]
    linarith
  have hslope_lt : γ * (G.xR - G.xL) < L.height := by
    calc γ * (G.xR - G.xL)
        < γ * (R.scaleRect Q₀).width := mul_lt_mul_of_pos_left hdx hγpos
      _ ≤ (R.scaleRect Q₀).height / (4 * t : ℝ) :=
          layerSlope_mul_scaleRect_width_le hHne ht hRsq hQ₀
      _ = L.height := by rw [← hQh, layerRect_height]
  refine ⟨h1, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, hslope_lt⟩

/-- Characterization of points on a non-vertical segment along `y = c + γ * (x - x₀)`. -/
private lemma mem_affine_segment_iff {x₀ x₁ x₂ c γ : ℝ} (h12 : x₁ < x₂) (p : ℝ × ℝ) :
    p ∈ (PlaneSegment.mk (x₁, c + γ * (x₁ - x₀)) (x₂, c + γ * (x₂ - x₀))).toSet ↔
      x₁ ≤ p.1 ∧ p.1 ≤ x₂ ∧ p.2 = c + γ * (p.1 - x₀) := by
  rw [PlaneSegment.mem_toSet_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2], by ring⟩
  · rintro ⟨h1, h2, hy⟩
    have hdx : 0 < x₂ - x₁ := sub_pos.mpr h12
    refine ⟨(p.1 - x₁) / (x₂ - x₁),
      ⟨div_nonneg (by linarith) hdx.le, (div_le_one hdx).mpr (by linarith)⟩, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp [hdx.ne']; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hy]
      field_simp [hdx.ne']; ring

private lemma slope_affine_segment {x₀ x₁ x₂ c γ : ℝ} (h12 : x₁ < x₂) :
    (PlaneSegment.mk (x₁, c + γ * (x₁ - x₀)) (x₂, c + γ * (x₂ - x₀))).slope = some γ := by
  rw [PlaneSegment.slope_eq_some h12.ne, Option.some.injEq]
  have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
  dsimp only
  field_simp
  ring

lemma mkLayerGadget_seg_mem_iff {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHne : H.config.probes.Nonempty)
    (R : Rect2D) (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (Q : Rect2D) (hQ : Q ∈ (H.scaledCopy R hRsq hRsub).config.probes)
    (j : Fin (4 * t)) (hj : 1 ≤ j.val) :
    (∀ p, p ∈ (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg1.toSet ↔
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL ≤ p.1 ∧
        p.1 ≤ (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xSplit ∧
        p.2 = (layerRect Q ht j).yMin +
          ((layerRect Q ht j).height - layerSlope H.config hHne t *
            ((mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR -
              (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL)) / 2 +
          layerSlope H.config hHne t *
            (p.1 - (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL)) ∧
    (∀ p, p ∈ (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg2.toSet ↔
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xSplit ≤ p.1 ∧
        p.1 ≤ (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR ∧
        p.2 = (layerRect Q ht j).yMin +
          ((layerRect Q ht j).height - layerSlope H.config hHne t *
            ((mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR -
              (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL)) / 2 +
          layerSlope H.config hHne t *
            (p.1 - (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL)) := by
  have hc := mkLayerGadget_coords ht H hHne R hRsq hRsub Q hQ j hj
  exact ⟨fun p ↦ mem_affine_segment_iff hc.2.2.2.2.2.2.2.2.1 p,
    fun p ↦ mem_affine_segment_iff hc.2.2.2.2.2.2.2.2.2.1 p⟩

lemma mkLayerGadget_slopes {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHne : H.config.probes.Nonempty)
    (R : Rect2D) (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (Q : Rect2D) (hQ : Q ∈ (H.scaledCopy R hRsq hRsub).config.probes)
    (j : Fin (4 * t)) (hj : 1 ≤ j.val) :
    (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg1.slope =
        some (layerSlope H.config hHne t) ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg2.slope =
        some (layerSlope H.config hHne t) := by
  have hc := mkLayerGadget_coords ht H hHne R hRsq hRsub Q hQ j hj
  exact ⟨slope_affine_segment hc.2.2.2.2.2.2.2.2.1,
    slope_affine_segment hc.2.2.2.2.2.2.2.2.2.1⟩

lemma mkLayerGadget_segs_ne_and_inter {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHne : H.config.probes.Nonempty)
    (R : Rect2D) (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (Q : Rect2D) (hQ : Q ∈ (H.scaledCopy R hRsq hRsub).config.probes)
    (j : Fin (4 * t)) (hj : 1 ≤ j.val) :
    (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg1 ≠
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg2 ∧
      ((mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg1.toSet ∩
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg2.toSet).Nonempty := by
  have hc := mkLayerGadget_coords ht H hHne R hRsq hRsub Q hQ j hj
  constructor
  · intro h
    have hfst : (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg1.fst.1 =
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg2.fst.1 :=
      congrArg (fun S ↦ S.fst.1) h
    exact hc.2.2.2.2.2.2.2.2.1.ne hfst
  · exact ⟨(mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg1.snd,
      PlaneSegment.snd_mem_toSet _, PlaneSegment.fst_mem_toSet _⟩

lemma mkLayerGadget_segs_interior {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHne : H.config.probes.Nonempty)
    (R : Rect2D) (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (Q : Rect2D) (hQ : Q ∈ (H.scaledCopy R hRsq hRsub).config.probes)
    (j : Fin (4 * t)) (hj : 1 ≤ j.val) :
    (∀ p ∈ (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg1.toSet,
      Q.xMin < p.1 ∧ p.1 < R.xMax ∧
        (layerRect Q ht j).yMin < p.2 ∧ p.2 < (layerRect Q ht j).yMax) ∧
    (∀ p ∈ (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg2.toSet,
      Q.xMin < p.1 ∧ p.1 < R.xMax ∧
        (layerRect Q ht j).yMin < p.2 ∧ p.2 < (layerRect Q ht j).yMax) ∧
    (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg1.toSet ⊆ (layerRect Q ht j).toSet ∧
    (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg2.toSet ⊆ (layerRect Q ht j).toSet ∧
    (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg1.toSet ⊆ R.toSet ∧
    (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg2.toSet ⊆ R.toSet := by
  have hc := mkLayerGadget_coords ht H hHne R hRsq hRsub Q hQ j hj
  have hm := mkLayerGadget_seg_mem_iff ht H hHne R hRsq hRsub Q hQ j hj
  have hγpos : 0 < layerSlope H.config hHne t := layerSlope_pos H.config hHne ht
  obtain ⟨hle, heq⟩ := scaledPreimageProbe_spec hRsq hRsub Q hQ
  set Q₀ := (scaledPreimageProbe hRsq hRsub Q hQ).1
  set hQ₀ := (scaledPreimageProbe hRsq hRsub Q hQ).2
  have hQb := Rect2D.bounds_of_subset_unitSquare (H.config.probes_subset Q₀ hQ₀)
  have hRxmin : R.xMin ≤ Q.xMin := by
    rw [(congrArg Rect2D.xMin heq).symm.trans (Rect2D.rightExtension_xMin _ _),
      Rect2D.scaleRect_xMin]
    nlinarith [R.width_pos, hQb.1]
  have hRymin : R.yMin ≤ Q.yMin := by
    rw [(congrArg Rect2D.yMin heq).symm.trans (Rect2D.rightExtension_yMin _ _),
      Rect2D.scaleRect_yMin]
    nlinarith [R.height_pos, hQb.2.2.1]
  have hRymax : Q.yMax ≤ R.yMax := by
    rw [(congrArg Rect2D.yMax heq).symm.trans (Rect2D.rightExtension_yMax _ _),
      Rect2D.scaleRect_yMax]
    have hRy : R.yMin + R.height * 1 = R.yMax := by
      change R.yMin + (R.yMax - R.yMin) * 1 = R.yMax; ring
    nlinarith [R.height_pos, hQb.2.2.2]
  have hLmin := layerRect_yMin_ge Q ht j
  have hLmax := layerRect_yMax_le Q ht j
  have hRx : R.xMax ≤ 1 := (Rect2D.bounds_of_subset_unitSquare hRsub).2.1
  have hQx : Q.xMax = 1 := ((H.scaledCopy R hRsq hRsub).config.probes_isProbe Q hQ).1
  have h1 : ∀ p ∈ (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg1.toSet,
      Q.xMin < p.1 ∧ p.1 < R.xMax ∧
        (layerRect Q ht j).yMin < p.2 ∧ p.2 < (layerRect Q ht j).yMax := by
    intro p hp
    obtain ⟨hxl, hxs, hy⟩ := (hm.1 p).mp hp
    have hht : (layerRect Q ht j).height = (layerRect Q ht j).yMax - (layerRect Q ht j).yMin := rfl
    refine ⟨by linarith [hc.1, hc.2.1], by linarith [hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1],
      ?_, ?_⟩
    · nlinarith [hc.2.2.2.2.2.2.2.2.2.2]
    · nlinarith [hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2]
  have h2 : ∀ p ∈ (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg2.toSet,
      Q.xMin < p.1 ∧ p.1 < R.xMax ∧
        (layerRect Q ht j).yMin < p.2 ∧ p.2 < (layerRect Q ht j).yMax := by
    intro p hp
    obtain ⟨hxs, hxr, hy⟩ := (hm.2 p).mp hp
    have hht : (layerRect Q ht j).height = (layerRect Q ht j).yMax - (layerRect Q ht j).yMin := rfl
    refine ⟨by linarith [hc.1, hc.2.1, hc.2.2.2.2.2.2.2.2.1],
      by linarith [hc.2.2.2.2.2.2.2.1], ?_, ?_⟩
    · nlinarith [hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2]
    · nlinarith [hc.2.2.2.2.2.2.2.2.2.2]
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨a, b, c, d⟩ := h1 p hp
    rw [Rect2D.mem_toSet_iff, layerRect_xMin, layerRect_xMax, hQx]
    exact ⟨a.le, b.le.trans hRx, c.le, d.le⟩
  · intro p hp; obtain ⟨a, b, c, d⟩ := h2 p hp
    rw [Rect2D.mem_toSet_iff, layerRect_xMin, layerRect_xMax, hQx]
    exact ⟨a.le, b.le.trans hRx, c.le, d.le⟩
  · intro p hp; obtain ⟨a, b, c, d⟩ := h1 p hp
    rw [Rect2D.mem_toSet_iff]
    exact ⟨hRxmin.trans a.le, b.le, hRymin.trans (hLmin.trans c.le),
      (d.le.trans hLmax).trans hRymax⟩
  · intro p hp; obtain ⟨a, b, c, d⟩ := h2 p hp
    rw [Rect2D.mem_toSet_iff]
    exact ⟨hRxmin.trans a.le, b.le, hRymin.trans (hLmin.trans c.le),
      (d.le.trans hLmax).trans hRymax⟩

lemma mkLayerGadget_crossesHorizontally {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHne : H.config.probes.Nonempty)
    (R : Rect2D) (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (Q : Rect2D) (hQ : Q ∈ (H.scaledCopy R hRsq hRsub).config.probes)
    (j : Fin (4 * t)) (hj : 1 ≤ j.val) :
    (∀ m : Fin (4 * t + 1), j.val < m.val →
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg1.CrossesHorizontally
        ((H.scaledCopy R hRsq hRsub).pillars Q hQ m)) ∧
    (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg2.CrossesHorizontally
      ((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val, by omega⟩) := by
  set HP := H.scaledCopy R hRsq hRsub
  set G := mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj
  have hc := mkLayerGadget_coords ht H hHne R hRsq hRsub Q hQ j hj
  have hm := mkLayerGadget_seg_mem_iff ht H hHne R hRsq hRsub Q hQ j hj
  have hint := mkLayerGadget_segs_interior ht H hHne R hRsq hRsub Q hQ j hj
  have hLmin := layerRect_yMin_ge Q ht j
  have hLmax := layerRect_yMax_le Q ht j
  set γ := layerSlope H.config hHne t
  set L := layerRect Q ht j
  set yOf : ℝ → ℝ := fun x ↦ L.yMin + (L.height - γ * (G.xR - G.xL)) / 2 + γ * (x - G.xL)
  constructor
  · intro m hjm
    have hmi_next : (⟨j.val + 1, by omega⟩ : Fin (4 * t + 1)) ≤ m := by
      simp [Fin.le_iff_val_le_val]; omega
    have hmi_last : m ≤ ⟨4 * t, by omega⟩ := by
      simp [Fin.le_iff_val_le_val]; omega
    have hx1 : G.xL ≤ (HP.pillars Q hQ m).xMin :=
      hc.2.2.1.le.trans (HP.pillars_xMin_antitone hQ hmi_last)
    have hx2 : (HP.pillars Q hQ m).xMax ≤ G.xSplit :=
      (HP.pillars_xMax_antitone hQ hmi_next).trans hc.2.2.2.1.le
    have hx12 : (HP.pillars Q hQ m).xMin ≤ (HP.pillars Q hQ m).xMax := (HP.pillars Q hQ m).hx.le
    have hp1 : ((HP.pillars Q hQ m).xMin, yOf (HP.pillars Q hQ m).xMin) ∈ G.seg1.toSet :=
      (hm.1 _).mpr ⟨hx1, hx12.trans hx2, rfl⟩
    have hp2 : ((HP.pillars Q hQ m).xMax, yOf (HP.pillars Q hQ m).xMax) ∈ G.seg1.toSet :=
      (hm.1 _).mpr ⟨hx1.trans hx12, hx2, rfl⟩
    have hb1 := hint.1 _ hp1
    have hb2 := hint.1 _ hp2
    refine ⟨⟨_, hp1, (Rect2D.mem_leftSide_iff _ _).mpr ⟨rfl, ?_, ?_⟩⟩,
      ⟨_, hp2, (Rect2D.mem_rightSide_iff _ _).mpr ⟨rfl, ?_, ?_⟩⟩⟩
    · rw [HP.pillars_yMin]; exact hLmin.trans hb1.2.2.1.le
    · rw [HP.pillars_yMax]; exact hb1.2.2.2.le.trans hLmax
    · rw [HP.pillars_yMin]; exact hLmin.trans hb2.2.2.1.le
    · rw [HP.pillars_yMax]; exact hb2.2.2.2.le.trans hLmax
  · set iCur : Fin (4 * t + 1) := ⟨j.val, by omega⟩
    have hx1 : G.xSplit ≤ (HP.pillars Q hQ iCur).xMin := hc.2.2.2.2.1.le
    have hx2 : (HP.pillars Q hQ iCur).xMax ≤ G.xR := hc.2.2.2.2.2.1.le
    have hx12 : (HP.pillars Q hQ iCur).xMin ≤ (HP.pillars Q hQ iCur).xMax :=
      (HP.pillars Q hQ iCur).hx.le
    have hp1 : ((HP.pillars Q hQ iCur).xMin, yOf (HP.pillars Q hQ iCur).xMin) ∈ G.seg2.toSet :=
      (hm.2 _).mpr ⟨hx1, hx12.trans hx2, rfl⟩
    have hp2 : ((HP.pillars Q hQ iCur).xMax, yOf (HP.pillars Q hQ iCur).xMax) ∈ G.seg2.toSet :=
      (hm.2 _).mpr ⟨hx1.trans hx12, hx2, rfl⟩
    have hb1 := hint.2.1 _ hp1
    have hb2 := hint.2.1 _ hp2
    refine ⟨⟨_, hp1, (Rect2D.mem_leftSide_iff _ _).mpr ⟨rfl, ?_, ?_⟩⟩,
      ⟨_, hp2, (Rect2D.mem_rightSide_iff _ _).mpr ⟨rfl, ?_, ?_⟩⟩⟩
    · rw [HP.pillars_yMin]; exact hLmin.trans hb1.2.2.1.le
    · rw [HP.pillars_yMax]; exact hb1.2.2.2.le.trans hLmax
    · rw [HP.pillars_yMin]; exact hLmin.trans hb2.2.2.1.le
    · rw [HP.pillars_yMax]; exact hb2.2.2.2.le.trans hLmax

lemma mkLayerGadget_pillar_of_inter_seg {t : ℕ} (ht : 1 ≤ t)
    {H : PillaredConfig (4 * t + 1)} (hHcov : H.PillarsCover) (hHne : H.config.probes.Nonempty)
    (R : Rect2D) (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (Q : Rect2D) (hQ : Q ∈ (H.scaledCopy R hRsq hRsub).config.probes)
    (j : Fin (4 * t)) (hj : 1 ≤ j.val) :
    (∀ S ∈ (H.scaledCopy R hRsq hRsub).config.segments,
      (S.toSet ∩ (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg1.toSet).Nonempty →
      ∃ m : Fin (4 * t + 1), j.val < m.val ∧
        S.toSet ∩ Q.toSet ⊆ ((H.scaledCopy R hRsq hRsub).pillars Q hQ m).toSet) ∧
    (∀ S ∈ (H.scaledCopy R hRsq hRsub).config.segments,
      (S.toSet ∩ (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg2.toSet).Nonempty →
      S.toSet ∩ Q.toSet ⊆ ((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val, by omega⟩).toSet) := by
  set HP := H.scaledCopy R hRsq hRsub
  set G := mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj
  have hc := mkLayerGadget_coords ht H hHne R hRsq hRsub Q hQ j hj
  have hm := mkLayerGadget_seg_mem_iff ht H hHne R hRsq hRsub Q hQ j hj
  have hint := mkLayerGadget_segs_interior ht H hHne R hRsq hRsub Q hQ j hj
  have hcov : HP.PillarsCover := hHcov.scaledCopy R hRsq hRsub
  constructor
  · intro S hS ⟨p, hpS, hp1⟩
    have hpQ : p ∈ Q.toSet := layerRect_subset Q ht j (hint.2.2.1 hp1)
    obtain ⟨m, hm_sub⟩ := hcov Q hQ S (mem_hittingSegments.mpr ⟨hS, ⟨p, hpS, hpQ⟩⟩)
    have hpm := (Rect2D.mem_toSet_iff _ p).mp (hm_sub ⟨hpS, hpQ⟩)
    have hp1_x := ((hm.1 p).mp hp1).2.1
    have hjm : j.val < m.val := by
      by_contra hle
      have hma : m ≤ ⟨j.val, by omega⟩ := by simp [Fin.le_iff_val_le_val]; omega
      have := HP.pillars_xMin_antitone hQ hma
      linarith [hc.2.2.2.2.1, hpm.1]
    exact ⟨m, hjm, hm_sub⟩
  · intro S hS ⟨p, hpS, hp2⟩
    have hpQ : p ∈ Q.toSet := layerRect_subset Q ht j (hint.2.2.2.1 hp2)
    obtain ⟨m, hm_sub⟩ := hcov Q hQ S (mem_hittingSegments.mpr ⟨hS, ⟨p, hpS, hpQ⟩⟩)
    have hpm := (Rect2D.mem_toSet_iff _ p).mp (hm_sub ⟨hpS, hpQ⟩)
    obtain ⟨hp2_l, hp2_r, _⟩ := (hm.2 p).mp hp2
    have hmeq : m = ⟨j.val, by omega⟩ := by
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : m.val < j.val := hlt
        have hle : m ≤ ⟨j.val - 1, by omega⟩ := by simp [Fin.le_iff_val_le_val]; omega
        have := HP.pillars_xMin_antitone hQ hle
        linarith [hc.2.2.2.2.2.2.1, hpm.1]
      · have hgt' : j.val < m.val := hgt
        have hle : (⟨j.val + 1, by omega⟩ : Fin (4 * t + 1)) ≤ m := by
          simp [Fin.le_iff_val_le_val]; omega
        have := HP.pillars_xMax_antitone hQ hle
        linarith [hc.2.2.2.1, hpm.2.1]
    exact hmeq ▸ hm_sub

private lemma mkLayerGadget_probe_fields {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHne : H.config.probes.Nonempty)
    (R : Rect2D) (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (Q : Rect2D) (hQ : Q ∈ (H.scaledCopy R hRsq hRsub).config.probes)
    (j : Fin (4 * t)) (hj : 1 ≤ j.val) :
    (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe1.xMin =
        (3 * ((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val + 1, by omega⟩).xMax +
          (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xSplit) / 4 ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe1.xMax = 1 ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe1.yMin =
        (layerRect Q ht j).yMin +
          ((layerRect Q ht j).height - layerSlope H.config hHne t *
            ((mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR -
              (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL)) / 2 +
          layerSlope H.config hHne t *
            ((((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val + 1, by omega⟩).xMax +
              (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xSplit) / 2 -
              (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL) ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe1.yMax =
        (layerRect Q ht j).yMin +
          ((layerRect Q ht j).height - layerSlope H.config hHne t *
            ((mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR -
              (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL)) / 2 +
          layerSlope H.config hHne t *
            ((((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val + 1, by omega⟩).xMax +
              3 * (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xSplit) / 4 -
              (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL) ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).root1 =
        ((3 * ((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val + 1, by omega⟩).xMax +
          (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xSplit) / 4 +
          (((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val + 1, by omega⟩).xMax +
            (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xSplit) / 2) / 2 ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe2.xMin =
        (3 * ((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val, by omega⟩).xMax +
          (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR) / 4 ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe2.xMax = 1 ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe2.yMin =
        (layerRect Q ht j).yMin +
          ((layerRect Q ht j).height - layerSlope H.config hHne t *
            ((mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR -
              (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL)) / 2 +
          layerSlope H.config hHne t *
            ((((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val, by omega⟩).xMax +
              (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR) / 2 -
              (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL) ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe2.yMax =
        (layerRect Q ht j).yMin +
          ((layerRect Q ht j).height - layerSlope H.config hHne t *
            ((mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR -
              (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL)) / 2 +
          layerSlope H.config hHne t *
            ((((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val, by omega⟩).xMax +
              3 * (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR) / 4 -
              (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL) ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).root2 =
        ((3 * ((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val, by omega⟩).xMax +
          (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR) / 4 +
          (((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val, by omega⟩).xMax +
            (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR) / 2) / 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma mkLayerGadget_probes_geom {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHne : H.config.probes.Nonempty)
    (R : Rect2D) (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (Q : Rect2D) (hQ : Q ∈ (H.scaledCopy R hRsq hRsub).config.probes)
    (j : Fin (4 * t)) (hj : 1 ≤ j.val) :
    (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe1.xMax = 1 ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe2.xMax = 1 ∧
      (layerRect Q ht j).yMin <
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe1.yMin ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe1.yMax <
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe2.yMin ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe2.yMax <
        (layerRect Q ht j).yMax ∧
      ((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val + 1, by omega⟩).xMax <
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe1.xMin ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe1.xMin <
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).root1 ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).root1 <
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xSplit ∧
      ((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val, by omega⟩).xMax <
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe2.xMin ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe2.xMin <
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).root2 ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).root2 <
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe1.toSet ⊆
        (layerRect Q ht j).toSet ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe2.toSet ⊆
        (layerRect Q ht j).toSet ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg1.CrossesVertically
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe1 ∧
      Disjoint (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg2.toSet
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe1.toSet ∧
      (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg2.CrossesVertically
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe2 ∧
      Disjoint (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg1.toSet
        (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe2.toSet := by
  have hc := mkLayerGadget_coords ht H hHne R hRsq hRsub Q hQ j hj
  have hm := mkLayerGadget_seg_mem_iff ht H hHne R hRsq hRsub Q hQ j hj
  obtain ⟨hp1x0, hp1x1, hp1y0, hp1y1, hrt1, hp2x0, hp2x1, hp2y0, hp2y1, hrt2⟩ :=
    mkLayerGadget_probe_fields ht H hHne R hRsq hRsub Q hQ j hj
  set HP := H.scaledCopy R hRsq hRsub
  set G := mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj
  set L := layerRect Q ht j
  set γ := layerSlope H.config hHne t
  have hγpos : 0 < γ := layerSlope_pos H.config hHne ht
  have hQx : Q.xMax = 1 := (HP.config.probes_isProbe Q hQ).1
  have hRx : R.xMax ≤ 1 := (Rect2D.bounds_of_subset_unitSquare hRsub).2.1
  set g1 := (HP.pillars Q hQ ⟨j.val + 1, by omega⟩).xMax
  set g2 := (HP.pillars Q hQ ⟨j.val, by omega⟩).xMax
  have hg1_lt : g1 < G.xSplit := hc.2.2.2.1
  have hg2_lt : g2 < G.xR := hc.2.2.2.2.2.1
  have hcur_hx : (HP.pillars Q hQ ⟨j.val, by omega⟩).xMin < g2 :=
    (HP.pillars Q hQ ⟨j.val, by omega⟩).hx
  have hLht : L.height = L.yMax - L.yMin := rfl
  have hle_last : (⟨j.val + 1, by omega⟩ : Fin (4 * t + 1)) ≤ ⟨4 * t, by omega⟩ := by
    simp [Fin.le_iff_val_le_val]
  have hp_last_le : (HP.pillars Q hQ ⟨4 * t, by omega⟩).xMax ≤ g1 :=
    HP.pillars_xMax_antitone hQ hle_last
  have hp_last_hx := (HP.pillars Q hQ ⟨4 * t, by omega⟩).hx
  have hxLa1 : G.xL < (g1 + G.xSplit) / 2 := by
    linarith [hc.2.2.1, hp_last_hx, hp_last_le, hg1_lt]
  have hb1_lt_a2 : (g1 + 3 * G.xSplit) / 4 < (g2 + G.xR) / 2 := by
    linarith [hc.2.2.2.1, hc.2.2.2.2.1, hcur_hx, hg2_lt]
  have hb2_lt : (g2 + 3 * G.xR) / 4 < G.xR := by linarith [hg2_lt]
  have hp1_ymin : L.yMin < G.probe1.yMin := by
    have hm1 : 0 < γ * ((g1 + G.xSplit) / 2 - G.xL) :=
      mul_pos hγpos (sub_pos.mpr hxLa1)
    rw [hp1y0]; linarith [hc.2.2.2.2.2.2.2.2.2.2, hm1]
  have hp1_lt_p2 : G.probe1.yMax < G.probe2.yMin := by
    have hm2 : γ * ((g1 + 3 * G.xSplit) / 4 - G.xL) < γ * ((g2 + G.xR) / 2 - G.xL) :=
      mul_lt_mul_of_pos_left (by linarith [hb1_lt_a2]) hγpos
    rw [hp1y1, hp2y0]; linarith [hm2]
  have hp2_ymax : G.probe2.yMax < L.yMax := by
    have hm3 : γ * ((g2 + 3 * G.xR) / 4 - G.xL) < γ * (G.xR - G.xL) :=
      mul_lt_mul_of_pos_left (by linarith [hb2_lt]) hγpos
    rw [hp2y1]; linarith [hc.2.2.2.2.2.2.2.2.2.2, hm3, hLht]
  have hQmin_lt_p1 : Q.xMin < G.probe1.xMin := by
    rw [hp1x0]; linarith [hc.1, hc.2.1, hc.2.2.1, hp_last_hx, hp_last_le, hg1_lt]
  have hQmin_lt_p2 : Q.xMin < G.probe2.xMin := by
    rw [hp2x0]; linarith [hc.1, hc.2.1, hc.2.2.1, hp_last_hx, hp_last_le, hg1_lt,
      hc.2.2.2.2.1, hcur_hx, hg2_lt]
  have hp1_sub : G.probe1.toSet ⊆ L.toSet := by
    intro p hp; rw [Rect2D.mem_toSet_iff] at hp ⊢
    rw [hp1x1] at hp
    have hLx0 : L.xMin = Q.xMin := rfl
    have hLx1 : L.xMax = 1 := hQx
    rw [hLx0, hLx1]
    exact ⟨hQmin_lt_p1.le.trans hp.1, hp.2.1, hp1_ymin.le.trans hp.2.2.1,
      hp.2.2.2.trans (hp1_lt_p2.trans (G.probe2.hy.trans hp2_ymax)).le⟩
  have hp2_sub : G.probe2.toSet ⊆ L.toSet := by
    intro p hp; rw [Rect2D.mem_toSet_iff] at hp ⊢
    rw [hp2x1] at hp
    have hLx0 : L.xMin = Q.xMin := rfl
    have hLx1 : L.xMax = 1 := hQx
    rw [hLx0, hLx1]
    exact ⟨hQmin_lt_p2.le.trans hp.1, hp.2.1,
      (hp1_ymin.trans (G.probe1.hy.trans hp1_lt_p2)).le.trans hp.2.2.1,
      hp.2.2.2.trans hp2_ymax.le⟩
  have hcv1 : G.seg1.CrossesVertically G.probe1 := by
    refine ⟨⟨((g1 + G.xSplit) / 2, G.probe1.yMin),
      (hm.1 _).mpr ⟨hxLa1.le, by linarith [hg1_lt], hp1y0⟩,
      (Rect2D.mem_bottomSide_iff _ _).mpr ⟨by rw [hp1x0]; linarith [hg1_lt],
        by rw [hp1x1]; linarith [hg1_lt, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1], rfl⟩⟩,
      ⟨((g1 + 3 * G.xSplit) / 4, G.probe1.yMax),
      (hm.1 _).mpr ⟨by linarith [hxLa1, hg1_lt], by linarith [hg1_lt], hp1y1⟩,
      (Rect2D.mem_topSide_iff _ _).mpr ⟨by rw [hp1x0]; linarith [hg1_lt],
        by rw [hp1x1]; linarith [hg1_lt, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1], rfl⟩⟩⟩
  have hdisj21 : Disjoint G.seg2.toSet G.probe1.toSet := by
    rw [Set.disjoint_left]
    intro p hp2 hp1
    obtain ⟨hxs, _, hy⟩ := (hm.2 p).mp hp2
    have hp1y : p.2 ≤ G.probe1.yMax := ((Rect2D.mem_toSet_iff _ p).mp hp1).2.2.2
    have hlt_mul : γ * ((g1 + 3 * G.xSplit) / 4 - G.xL) < γ * (p.1 - G.xL) :=
      mul_lt_mul_of_pos_left (by linarith [hg1_lt, hxs]) hγpos
    rw [hp1y1] at hp1y
    linarith [hy, hp1y, hlt_mul]
  have hcv2 : G.seg2.CrossesVertically G.probe2 := by
    have hxs_lt : G.xSplit < (g2 + G.xR) / 2 := by linarith [hc.2.2.2.2.1, hcur_hx, hg2_lt]
    refine ⟨⟨((g2 + G.xR) / 2, G.probe2.yMin),
      (hm.2 _).mpr ⟨hxs_lt.le, by linarith [hg2_lt], hp2y0⟩,
      (Rect2D.mem_bottomSide_iff _ _).mpr ⟨by rw [hp2x0]; linarith [hg2_lt],
        by rw [hp2x1]; linarith [hg2_lt, hc.2.2.2.2.2.2.2.1], rfl⟩⟩,
      ⟨((g2 + 3 * G.xR) / 4, G.probe2.yMax),
      (hm.2 _).mpr ⟨by linarith [hxs_lt, hg2_lt], by linarith [hg2_lt], hp2y1⟩,
      (Rect2D.mem_topSide_iff _ _).mpr ⟨by rw [hp2x0]; linarith [hg2_lt],
        by rw [hp2x1]; linarith [hg2_lt, hc.2.2.2.2.2.2.2.1], rfl⟩⟩⟩
  have hdisj12 : Disjoint G.seg1.toSet G.probe2.toSet := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, hxs, hy⟩ := (hm.1 p).mp hp1
    have hp2y : G.probe2.yMin ≤ p.2 := ((Rect2D.mem_toSet_iff _ p).mp hp2).2.2.1
    have hxs_lt : G.xSplit < (g2 + G.xR) / 2 := by linarith [hc.2.2.2.2.1, hcur_hx, hg2_lt]
    have hlt_mul : γ * (p.1 - G.xL) < γ * ((g2 + G.xR) / 2 - G.xL) :=
      mul_lt_mul_of_pos_left (by linarith [hxs, hxs_lt]) hγpos
    rw [hp2y0] at hp2y
    linarith [hy, hp2y, hlt_mul]
  exact ⟨hp1x1, hp2x1, hp1_ymin, hp1_lt_p2, hp2_ymax,
    by rw [hp1x0]; linarith [hg1_lt],
    by rw [hp1x0, hrt1]; linarith [hg1_lt],
    by rw [hrt1]; linarith [hg1_lt],
    by rw [hp2x0]; linarith [hg2_lt],
    by rw [hp2x0, hrt2]; linarith [hg2_lt],
    by rw [hrt2]; linarith [hg2_lt],
    hp1_sub, hp2_sub, hcv1, hdisj21, hcv2, hdisj12⟩

lemma mkLayerGadget_roots_disjoint_segs {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHne : H.config.probes.Nonempty)
    (R : Rect2D) (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (Q : Rect2D) (hQ : Q ∈ (H.scaledCopy R hRsq hRsub).config.probes)
    (j : Fin (4 * t)) (hj : 1 ≤ j.val) :
    Disjoint (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg1.toSet
        (Set.Icc (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe1.xMin
          (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).root1 ×ˢ
          Set.Icc (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe1.yMin
            (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe1.yMax) ∧
      Disjoint (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).seg2.toSet
        (Set.Icc (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe2.xMin
          (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).root2 ×ˢ
          Set.Icc (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe2.yMin
            (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).probe2.yMax) := by
  have hc := mkLayerGadget_coords ht H hHne R hRsq hRsub Q hQ j hj
  have hm := mkLayerGadget_seg_mem_iff ht H hHne R hRsq hRsub Q hQ j hj
  obtain ⟨_, _, hp1y0, _, hrt1, _, _, hp2y0, _, hrt2⟩ :=
    mkLayerGadget_probe_fields ht H hHne R hRsq hRsub Q hQ j hj
  have hγpos : 0 < layerSlope H.config hHne t := layerSlope_pos H.config hHne ht
  constructor
  · rw [Set.disjoint_left]
    intro p hp1 hpR
    obtain ⟨_, _, hy⟩ := (hm.1 p).mp hp1
    rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc, hrt1, hp1y0] at hpR
    have hlt_mul := mul_lt_mul_of_pos_left
      (show p.1 - (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL <
          (((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val + 1, by omega⟩).xMax +
            (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xSplit) / 2 -
            (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL by
        linarith [hc.2.2.2.1, hpR.1.2]) hγpos
    linarith [hy, hpR.2.1, hlt_mul]
  · rw [Set.disjoint_left]
    intro p hp2 hpR
    obtain ⟨_, _, hy⟩ := (hm.2 p).mp hp2
    rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc, hrt2, hp2y0] at hpR
    have hlt_mul := mul_lt_mul_of_pos_left
      (show p.1 - (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL <
          (((H.scaledCopy R hRsq hRsub).pillars Q hQ ⟨j.val, by omega⟩).xMax +
            (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xR) / 2 -
            (mkLayerGadget ht H hHne R hRsq hRsub Q hQ j hj).xL by
        linarith [hc.2.2.2.2.2.1, hpR.1.2]) hγpos
    linarith [hy, hpR.2.1, hlt_mul]

end LayerGadget

/-! ### Non-degenerate intended-domain witness -/

section Witness

/-- A concrete `1`-segment configuration in the unit square with a single probe `unitSquare` and
a non-degenerate root `[0, 1 / 2] × [0, 1]`. -/
noncomputable def witnessConfig : SegmentConfig where
  segments := {⟨(3 / 4, 0), (3 / 4, 1)⟩}
  probes := {unitSquare}
  segments_subset := by
    intro S hS p hp
    rw [Finset.mem_singleton] at hS; subst hS
    rw [PlaneSegment.mem_toSet_iff] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    rw [Rect2D.mem_toSet_iff]
    simp only [unitSquare_xMin, unitSquare_xMax, unitSquare_yMin, unitSquare_yMax,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hmid : (1 - t) * (3 / 4 : ℝ) + t * (3 / 4) = 3 / 4 := by ring
    exact ⟨by linarith, by linarith, by linarith [ht.1], by linarith [ht.2]⟩
  probes_subset := by simp
  probes_pairwise_disjoint := by simp
  probes_isProbe := by
    intro P hP
    rw [Finset.mem_singleton] at hP; subst hP
    refine ⟨rfl, ?_, ?_⟩
    · intro S hS
      rw [mem_hittingSegments, Finset.mem_singleton] at hS
      rcases hS.1 with rfl
      refine ⟨⟨(3 / 4, 0), PlaneSegment.fst_mem_toSet _, by simp; norm_num⟩,
        ⟨(3 / 4, 1), PlaneSegment.snd_mem_toSet _, by simp; norm_num⟩⟩
    · intro S₁ hS₁ S₂ hS₂ hne
      rw [Finset.mem_coe, mem_hittingSegments, Finset.mem_singleton] at hS₁ hS₂
      exact (hne (hS₁.1.trans hS₂.1.symm)).elim

/-- Every probe of `witnessConfig` admits a root at `1 / 2`. -/
lemma witnessConfig_hasRoot :
    ∀ P ∈ witnessConfig.probes, HasRoot witnessConfig.segments P := by
  intro P hP
  dsimp [witnessConfig] at hP
  rw [Finset.mem_singleton] at hP; subst hP
  refine ⟨1 / 2, by norm_num, by norm_num, fun S hS ↦ ?_⟩
  dsimp [witnessConfig] at hS
  rw [Finset.mem_singleton] at hS; subst hS
  rw [Set.disjoint_left]
  intro p hpS hpR
  rw [PlaneSegment.mem_toSet_iff] at hpS
  obtain ⟨t, _, rfl⟩ := hpS
  rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hpR
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hpR
  linarith [hpR.1.2]

/-- On the concrete `1`-segment configuration `witnessConfig`, `copyConfig witnessConfig ... 2`
is triangle-free, has slope number at most `1`, has nonempty probes, satisfies `PillarsCover`,
and every `1`-fold colouring uses at least `1` colour on both pillars of some probe. -/
theorem witnessConfig_copyConfig_two_nonvacuous :
    let C2 := witnessConfig.copyConfig witnessConfig_hasRoot 2
    C2.graph.CliqueFree 3 ∧
      C2.slopeNumber ≤ 1 ∧
      C2.probes.Nonempty ∧
      (witnessConfig.copyPillared witnessConfig_hasRoot 1).PillarsCover ∧
      ∀ φ : TFoldColoring C2.graph 1 (Fin 1),
        ∃ (P' : Rect2D) (hP' : P' ∈ C2.probes),
          ∀ j : Fin 2,
            1 ≤ (φ.colorsOn (C2.hittingSub
              (witnessConfig.copyPillars witnessConfig_hasRoot 2 P' hP' j))).card := by
  have hcf : witnessConfig.graph.CliqueFree 3 := by
    intro s hs
    have hcard : s.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ ↦ Subtype.ext (by
      have hx := x.2; have hy := y.2
      dsimp [witnessConfig] at hx hy; simp only [Finset.mem_singleton] at hx hy
      exact hx.trans hy.symm)
    linarith [hs.card_eq]
  have hsl : witnessConfig.slopeNumber ≤ 1 := by
    classical
    change (witnessConfig.segments.image PlaneSegment.slope).card ≤ 1
    dsimp [witnessConfig]; simp
  have hprobe : ∀ ψ : TFoldColoring witnessConfig.graph 1 (Fin 1),
      ∃ P ∈ witnessConfig.probes, 1 ≤ (ψ.colorsOn (witnessConfig.hittingSub P)).card := by
    intro ψ
    refine ⟨unitSquare, by simp [witnessConfig], ?_⟩
    let v : witnessConfig.segments := ⟨⟨(3 / 4, 0), (3 / 4, 1)⟩, by simp [witnessConfig]⟩
    have hv : v ∈ witnessConfig.hittingSub unitSquare := by
      rw [SegmentConfig.mem_hittingSub]
      exact ⟨(3 / 4, 0), PlaneSegment.fst_mem_toSet _, by simp; norm_num⟩
    have hsub : ψ v ⊆ ψ.colorsOn (witnessConfig.hittingSub unitSquare) := fun c hc ↦
      TFoldColoring.mem_colorsOn.mpr ⟨v, hv, hc⟩
    simpa [ψ.card_eq] using Finset.card_le_card hsub
  refine ⟨witnessConfig.copyConfig_cliqueFree_three witnessConfig_hasRoot 2 hcf,
    (witnessConfig.copyConfig_slopeNumber_le witnessConfig_hasRoot 2).trans hsl,
    witnessConfig.copyConfig_probes_nonempty witnessConfig_hasRoot 2
      ⟨unitSquare, by simp [witnessConfig]⟩,
    copyPillared_pillarsCover witnessConfig witnessConfig_hasRoot 1,
    fun φ ↦ witnessConfig.exists_probe_forall_pillar_card_colorsOn_ge
      witnessConfig_hasRoot (by omega) hprobe φ⟩

end Witness

end Papers.arxiv_2309_06072
