module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lech Duraj, Ross J. Kang, Hoang La, Jonathan Narboni, Filip Pokrývka, Clément Rambaud, and
Amadeus Reinald, "The χ-binding function of d-directional segment graphs", arXiv:2309.06072,
https://arxiv.org/abs/2309.06072v2 (published in Discrete & Computational Geometry, 2025,
https://doi.org/10.1007/s00454-025-00737-2). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2309_06072.LayerGadget

import Mathlib.Tactic.Linarith

/-!
# Layered Extension Step for the Even-$\omega$ Construction

This module assembles the one-step configuration extension $\mathcal{H}_{i-1} \mapsto
\mathcal{H}_i$ (`layerStepConfig`) from the layer gadgets of `LayerGadget.lean`, inserting a
scaled copy of $\mathcal{H}$ into the root of every probe of $\mathcal{H}_{i-1}$ and populating
each probe of each scaled copy with its top layer $L_0(Q)$ and layer gadgets $D_1^j, D_2^j$,
$P_{D_1^j}, P_{D_2^j}$ ($1 \le j \le 4t - 1$).

## Main declarations

* `Papers.arxiv_2309_06072.layerStepSquare`, `Papers.arxiv_2309_06072.layerStepBranch`,
  `Papers.arxiv_2309_06072.layerStepGadget`:
  root square, scaled copy $\mathcal{H}_P$, and layer gadgets for each probe of $\mathcal{H}_{i-1}$.
* `Papers.arxiv_2309_06072.layerStepConfig`: the extended segment configuration $\mathcal{H}_i$.
* `Papers.arxiv_2309_06072.layerStepConfig_probes_nonempty`,
  `Papers.arxiv_2309_06072.layerStepConfig_slopes_subset`,
  `Papers.arxiv_2309_06072.layerStepConfig_hasRoot`,
  `Papers.arxiv_2309_06072.layerStepConfig_cliqueFree_three`:
  preservation of probe nonemptiness, slope set $\Gamma \cup \{\gamma\}$, root existence, and
  triangle-freeness.

## Source correspondence

Formalizes the inductive configuration step $\mathcal{H}_{i-1} \mapsto \mathcal{H}_i$ inside
Section 3 of Duraj, Kang, La, Narboni, Pokrývka,
Rambaud, and Reinald, *The $\chi$-binding function of $d$-directional segment graphs*
(`arXiv:2309.06072`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06072

open SimpleGraph

/-! ### Complete one-step configuration $\mathcal{H}_{i-1} \mapsto \mathcal{H}_i$ -/

section LayerStep

/-- The root cutoff chosen strictly inside `(P.xMin, 1)` for a probe `P` of `Hprev`. -/
noncomputable def layerStepRoot (Hprev : SegmentConfig)
    (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P)
    (P : Rect2D) (hP : P ∈ Hprev.probes) : ℝ :=
  baseRootCut Hprev hprevRoot P hP

/-- The square placed inside the root of probe `P ∈ Hprev.probes`. -/
noncomputable def layerStepSquare (Hprev : SegmentConfig)
    (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P)
    (P : Rect2D) (hP : P ∈ Hprev.probes) : Rect2D :=
  squareInStrip P.xMin (layerStepRoot Hprev hprevRoot P hP) P.yMin P.yMax
    (baseRootCut_spec Hprev hprevRoot P hP).1 P.hy

lemma layerStepSquare_isSquare (Hprev : SegmentConfig)
    (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P)
    (P : Rect2D) (hP : P ∈ Hprev.probes) :
    (layerStepSquare Hprev hprevRoot P hP).IsSquare :=
  squareInStrip_isSquare _ _ _ _ _ _

lemma layerStepSquare_subset_root (Hprev : SegmentConfig)
    (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P)
    (P : Rect2D) (hP : P ∈ Hprev.probes) :
    (layerStepSquare Hprev hprevRoot P hP).toSet ⊆
      Set.Icc P.xMin (layerStepRoot Hprev hprevRoot P hP) ×ˢ Set.Icc P.yMin P.yMax :=
  squareInStrip_subset _ _ _ _ _ _

lemma layerStepSquare_subset_probe (Hprev : SegmentConfig)
    (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P)
    (P : Rect2D) (hP : P ∈ Hprev.probes) :
    (layerStepSquare Hprev hprevRoot P hP).toSet ⊆ P.toSet :=
  squareInStrip_subset_of_rect (baseRootCut_spec Hprev hprevRoot P hP).1
    (baseRootCut_spec Hprev hprevRoot P hP).2.2.2.1

lemma layerStepSquare_subset_unitSquare (Hprev : SegmentConfig)
    (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P)
    (P : Rect2D) (hP : P ∈ Hprev.probes) :
    (layerStepSquare Hprev hprevRoot P hP).toSet ⊆ unitSquare.toSet :=
  (layerStepSquare_subset_probe Hprev hprevRoot P hP).trans (Hprev.probes_subset P hP)

/-- The scaled copy `H_P` of `H` placed inside the root square of `P ∈ Hprev.probes`. -/
noncomputable def layerStepBranch {t : ℕ} (H : PillaredConfig (4 * t + 1))
    (Hprev : SegmentConfig) (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P)
    (P : Rect2D) (hP : P ∈ Hprev.probes) : PillaredConfig (4 * t + 1) :=
  H.scaledCopy (layerStepSquare Hprev hprevRoot P hP)
    (layerStepSquare_isSquare Hprev hprevRoot P hP)
    (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP)

/-- The layer gadget inside layer `j` (`1 ≤ j.val`) of probe `Q` of
`layerStepBranch H Hprev ... P`. -/
noncomputable def layerStepGadget {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHne : H.config.probes.Nonempty)
    (Hprev : SegmentConfig) (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P)
    (P : Rect2D) (hP : P ∈ Hprev.probes)
    (Q : Rect2D) (hQ : Q ∈ (layerStepBranch H Hprev hprevRoot P hP).config.probes)
    (j : Fin (4 * t)) (hj : 1 ≤ j.val) : LayerGadget :=
  mkLayerGadget ht H hHne (layerStepSquare Hprev hprevRoot P hP)
    (layerStepSquare_isSquare Hprev hprevRoot P hP)
    (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP) Q hQ j hj

/-- All new diagonal segments added inside a single probe `Q` of `layerStepBranch`. -/
noncomputable def probeDiagSegments {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHne : H.config.probes.Nonempty)
    (Hprev : SegmentConfig) (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P)
    (P : Rect2D) (hP : P ∈ Hprev.probes)
    (Q : Rect2D) (hQ : Q ∈ (layerStepBranch H Hprev hprevRoot P hP).config.probes) :
    Finset PlaneSegment := by
  classical
  exact (Finset.univ : Finset (Fin (4 * t))).biUnion fun j ↦
    if hj : 1 ≤ j.val then
      let G := layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj
      {G.seg1, G.seg2}
    else ∅

/-- All new probes created inside a single probe `Q` of `layerStepBranch`: the top layer `L_0(Q)`
together with `P_{D_1^j}` and `P_{D_2^j}` for `1 ≤ j < 4 * t`. -/
noncomputable def probeNewProbes {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHne : H.config.probes.Nonempty)
    (Hprev : SegmentConfig) (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P)
    (P : Rect2D) (hP : P ∈ Hprev.probes)
    (Q : Rect2D) (hQ : Q ∈ (layerStepBranch H Hprev hprevRoot P hP).config.probes) :
    Finset Rect2D := by
  classical
  exact insert (layerRect Q ht ⟨0, by omega⟩)
    ((Finset.univ : Finset (Fin (4 * t))).biUnion fun j ↦
      if hj : 1 ≤ j.val then
        let G := layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj
        {G.probe1, G.probe2}
      else ∅)

private lemma mem_probeDiagSegments {t : ℕ} {ht : 1 ≤ t}
    {H : PillaredConfig (4 * t + 1)} {hHne : H.config.probes.Nonempty}
    {Hprev : SegmentConfig} {hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P}
    {P : Rect2D} {hP : P ∈ Hprev.probes}
    {Q : Rect2D} {hQ : Q ∈ (layerStepBranch H Hprev hprevRoot P hP).config.probes}
    {S : PlaneSegment} :
    S ∈ probeDiagSegments ht H hHne Hprev hprevRoot P hP Q hQ ↔
      ∃ (j : Fin (4 * t)) (hj : 1 ≤ j.val),
        S = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj).seg1 ∨
        S = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj).seg2 := by
  classical
  simp only [probeDiagSegments, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hjS⟩
    by_cases hj : 1 ≤ j.val
    · simp only [hj, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hjS
      exact ⟨j, hj, hjS⟩
    · simp [hj] at hjS
  · rintro ⟨j, hj, h⟩
    refine ⟨j, ?_⟩
    simp only [hj, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
    exact h

private lemma mem_probeNewProbes {t : ℕ} {ht : 1 ≤ t}
    {H : PillaredConfig (4 * t + 1)} {hHne : H.config.probes.Nonempty}
    {Hprev : SegmentConfig} {hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P}
    {P : Rect2D} {hP : P ∈ Hprev.probes}
    {Q : Rect2D} {hQ : Q ∈ (layerStepBranch H Hprev hprevRoot P hP).config.probes}
    {P' : Rect2D} :
    P' ∈ probeNewProbes ht H hHne Hprev hprevRoot P hP Q hQ ↔
      P' = layerRect Q ht ⟨0, by omega⟩ ∨
        ∃ (j : Fin (4 * t)) (hj : 1 ≤ j.val),
          P' = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj).probe1 ∨
          P' = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj).probe2 := by
  classical
  simp only [probeNewProbes, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨j, hjP⟩
    by_cases hj : 1 ≤ j.val
    · simp only [hj, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hjP
      exact ⟨j, hj, hjP⟩
    · simp [hj] at hjP
  · rintro ⟨j, hj, h⟩
    refine ⟨j, ?_⟩
    simp only [hj, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
    exact h

/-- All segments of the one-step extended configuration. -/
noncomputable def layerStepSegments {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHne : H.config.probes.Nonempty)
    (Hprev : SegmentConfig) (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P) :
    Finset PlaneSegment := by
  classical
  exact Hprev.segments ∪
    Hprev.probes.attach.biUnion fun P ↦
      (layerStepBranch H Hprev hprevRoot P.1 P.2).config.segments ∪
        (layerStepBranch H Hprev hprevRoot P.1 P.2).config.probes.attach.biUnion fun Q ↦
          probeDiagSegments ht H hHne Hprev hprevRoot P.1 P.2 Q.1 Q.2

/-- All probes of the one-step extended configuration. -/
noncomputable def layerStepProbes {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHne : H.config.probes.Nonempty)
    (Hprev : SegmentConfig) (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P) :
    Finset Rect2D := by
  classical
  exact Hprev.probes.attach.biUnion fun P ↦
    (layerStepBranch H Hprev hprevRoot P.1 P.2).config.probes.attach.biUnion fun Q ↦
      probeNewProbes ht H hHne Hprev hprevRoot P.1 P.2 Q.1 Q.2

lemma mem_layerStepSegments {t : ℕ} {ht : 1 ≤ t}
    {H : PillaredConfig (4 * t + 1)} {hHne : H.config.probes.Nonempty}
    {Hprev : SegmentConfig} {hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P}
    {S : PlaneSegment} :
    S ∈ layerStepSegments ht H hHne Hprev hprevRoot ↔
      S ∈ Hprev.segments ∨
        ∃ (P : Rect2D) (hP : P ∈ Hprev.probes),
          S ∈ (layerStepBranch H Hprev hprevRoot P hP).config.segments ∨
            ∃ (Q : Rect2D) (hQ : Q ∈ (layerStepBranch H Hprev hprevRoot P hP).config.probes)
              (j : Fin (4 * t)) (hj : 1 ≤ j.val),
              S = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj).seg1 ∨
              S = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj).seg2 := by
  classical
  simp only [layerStepSegments, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, true_and,
    Subtype.exists, mem_probeDiagSegments]

lemma mem_layerStepProbes {t : ℕ} {ht : 1 ≤ t}
    {H : PillaredConfig (4 * t + 1)} {hHne : H.config.probes.Nonempty}
    {Hprev : SegmentConfig} {hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P}
    {P' : Rect2D} :
    P' ∈ layerStepProbes ht H hHne Hprev hprevRoot ↔
      ∃ (P : Rect2D) (hP : P ∈ Hprev.probes)
        (Q : Rect2D) (hQ : Q ∈ (layerStepBranch H Hprev hprevRoot P hP).config.probes),
        P' = layerRect Q ht ⟨0, by omega⟩ ∨
          ∃ (j : Fin (4 * t)) (hj : 1 ≤ j.val),
            P' = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj).probe1 ∨
            P' = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj).probe2 := by
  classical
  simp only [layerStepProbes, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
    mem_probeNewProbes]

private lemma branch_seg_subset_R {t : ℕ} {ht : 1 ≤ t}
    {H : PillaredConfig (4 * t + 1)} {hHne : H.config.probes.Nonempty}
    {Hprev : SegmentConfig} {hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P}
    {P : Rect2D} {hP : P ∈ Hprev.probes} {S : PlaneSegment}
    (hS : S ∈ (layerStepBranch H Hprev hprevRoot P hP).config.segments ∨
      ∃ (Q : Rect2D) (hQ : Q ∈ (layerStepBranch H Hprev hprevRoot P hP).config.probes)
        (j : Fin (4 * t)) (hj : 1 ≤ j.val),
        S = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj).seg1 ∨
        S = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj).seg2) :
    S.toSet ⊆ (layerStepSquare Hprev hprevRoot P hP).toSet := by
  rcases hS with hS | ⟨Q, hQ, j, hj, rfl | rfl⟩
  · exact H.config.scaledCopy_segments_subset_R (layerStepSquare Hprev hprevRoot P hP)
      (layerStepSquare_isSquare Hprev hprevRoot P hP)
      (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP) S hS
  · exact (mkLayerGadget_segs_interior ht H hHne _ _ _ Q hQ j hj).2.2.2.2.1
  · exact (mkLayerGadget_segs_interior ht H hHne _ _ _ Q hQ j hj).2.2.2.2.2

lemma branch_probe_subset_P {t : ℕ}
    {H : PillaredConfig (4 * t + 1)}
    {Hprev : SegmentConfig} {hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P}
    {P : Rect2D} {hP : P ∈ Hprev.probes}
    {Q : Rect2D} (hQ : Q ∈ (layerStepBranch H Hprev hprevRoot P hP).config.probes) :
    Q.toSet ⊆ P.toSet :=
  (scaledCopy_probe_subset_parent_rect (layerStepSquare_isSquare Hprev hprevRoot P hP)
    (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP)
    (layerStepSquare_subset_probe Hprev hprevRoot P hP)
    (Hprev.probes_isProbe P hP).1 hQ).1

private lemma newProbe_subset_Q {t : ℕ} {ht : 1 ≤ t}
    {H : PillaredConfig (4 * t + 1)} {hHne : H.config.probes.Nonempty}
    {Hprev : SegmentConfig} {hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P}
    {P : Rect2D} {hP : P ∈ Hprev.probes}
    {Q : Rect2D} {hQ : Q ∈ (layerStepBranch H Hprev hprevRoot P hP).config.probes}
    {P' : Rect2D} (hP' : P' ∈ probeNewProbes ht H hHne Hprev hprevRoot P hP Q hQ) :
    P'.toSet ⊆ Q.toSet := by
  rcases mem_probeNewProbes.mp hP' with rfl | ⟨j, hj, rfl | rfl⟩
  · exact layerRect_subset Q ht _
  · exact (mkLayerGadget_probes_geom ht H hHne _ _ _ Q hQ j hj).2.2.2.2.2.2.2.2.2.2.2.1.trans
      (layerRect_subset Q ht j)
  · exact (mkLayerGadget_probes_geom ht H hHne _ _ _ Q hQ j hj).2.2.2.2.2.2.2.2.2.2.2.2.1.trans
      (layerRect_subset Q ht j)

private lemma newProbes_disjoint_same_Q {t : ℕ} {ht : 1 ≤ t}
    {H : PillaredConfig (4 * t + 1)} {hHne : H.config.probes.Nonempty}
    {Hprev : SegmentConfig} {hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P}
    {P : Rect2D} {hP : P ∈ Hprev.probes}
    {Q : Rect2D} {hQ : Q ∈ (layerStepBranch H Hprev hprevRoot P hP).config.probes}
    {P₁ P₂ : Rect2D}
    (h1 : P₁ ∈ probeNewProbes ht H hHne Hprev hprevRoot P hP Q hQ)
    (h2 : P₂ ∈ probeNewProbes ht H hHne Hprev hprevRoot P hP Q hQ)
    (hne : P₁ ≠ P₂) :
    Disjoint P₁.toSet P₂.toSet := by
  have disj_of_y : ∀ {A B : Rect2D}, A.yMax < B.yMin → Disjoint A.toSet B.toSet := by
    intro A B hlt
    rw [Set.disjoint_left]
    intro p hpA hpB
    rw [Rect2D.mem_toSet_iff] at hpA hpB
    linarith [hpA.2.2.2, hpB.2.2.1]
  have gprop : ∀ (j : Fin (4 * t)) (hj : 1 ≤ j.val),
      let G := layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj
      (layerRect Q ht j).yMin < G.probe1.yMin ∧
        G.probe1.yMax < G.probe2.yMin ∧
        G.probe2.yMax < (layerRect Q ht j).yMax := fun j hj ↦ by
    have hg := mkLayerGadget_probes_geom ht H hHne (layerStepSquare Hprev hprevRoot P hP)
      (layerStepSquare_isSquare Hprev hprevRoot P hP)
      (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP) Q hQ j hj
    exact ⟨hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1⟩
  rcases mem_probeNewProbes.mp h1 with rfl | ⟨j₁, hj₁, rfl | rfl⟩ <;>
    rcases mem_probeNewProbes.mp h2 with rfl | ⟨j₂, hj₂, rfl | rfl⟩
  · exact (hne rfl).elim
  · have hlt : (⟨0, by omega⟩ : Fin (4 * t)) < j₂ := by simp [Fin.lt_def]; omega
    have h0 := layerRect_yMax_le_yMin_of_lt Q ht hlt
    have hg := gprop j₂ hj₂
    exact (disj_of_y ((hg.2.1.trans
      ((layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j₂ hj₂).probe2.hy.trans
        hg.2.2)).trans_le h0)).symm
  · have hlt : (⟨0, by omega⟩ : Fin (4 * t)) < j₂ := by simp [Fin.lt_def]; omega
    have h0 := layerRect_yMax_le_yMin_of_lt Q ht hlt
    exact (disj_of_y ((gprop j₂ hj₂).2.2.trans_le h0)).symm
  · have hlt : (⟨0, by omega⟩ : Fin (4 * t)) < j₁ := by simp [Fin.lt_def]; omega
    have h0 := layerRect_yMax_le_yMin_of_lt Q ht hlt
    have hg := gprop j₁ hj₁
    exact disj_of_y ((hg.2.1.trans
      ((layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j₁ hj₁).probe2.hy.trans
        hg.2.2)).trans_le h0)
  · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have h0 := layerRect_yMax_le_yMin_of_lt Q ht hlt
      have hg1 := gprop j₁ hj₁; have hg2 := gprop j₂ hj₂
      exact (disj_of_y (((hg2.2.1.trans
        ((layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j₂ hj₂).probe2.hy.trans
          hg2.2.2)).trans_le h0).trans hg1.1)).symm
    · exact (hne rfl).elim
    · have h0 := layerRect_yMax_le_yMin_of_lt Q ht hgt
      have hg1 := gprop j₁ hj₁; have hg2 := gprop j₂ hj₂
      exact disj_of_y (((hg1.2.1.trans
        ((layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j₁ hj₁).probe2.hy.trans
          hg1.2.2)).trans_le h0).trans hg2.1)
  · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have h0 := layerRect_yMax_le_yMin_of_lt Q ht hlt
      have hg1 := gprop j₁ hj₁; have hg2 := gprop j₂ hj₂
      exact (disj_of_y ((hg2.2.2.trans_le h0).trans hg1.1)).symm
    · exact disj_of_y (gprop j₁ hj₁).2.1
    · have h0 := layerRect_yMax_le_yMin_of_lt Q ht hgt
      have hg1 := gprop j₁ hj₁; have hg2 := gprop j₂ hj₂
      exact disj_of_y (((hg1.2.1.trans
        ((layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j₁ hj₁).probe2.hy.trans
          hg1.2.2)).trans_le h0).trans (hg2.1.trans
            ((layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j₂ hj₂).probe1.hy.trans hg2.2.1)))
  · have hlt : (⟨0, by omega⟩ : Fin (4 * t)) < j₁ := by simp [Fin.lt_def]; omega
    have h0 := layerRect_yMax_le_yMin_of_lt Q ht hlt
    exact disj_of_y ((gprop j₁ hj₁).2.2.trans_le h0)
  · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have h0 := layerRect_yMax_le_yMin_of_lt Q ht hlt
      have hg1 := gprop j₁ hj₁; have hg2 := gprop j₂ hj₂
      exact (disj_of_y (((hg2.2.1.trans
        ((layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j₂ hj₂).probe2.hy.trans
          hg2.2.2)).trans_le h0).trans (hg1.1.trans
            ((layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j₁ hj₁).probe1.hy.trans
              hg1.2.1)))).symm
    · exact (disj_of_y (gprop j₁ hj₁).2.1).symm
    · have h0 := layerRect_yMax_le_yMin_of_lt Q ht hgt
      have hg1 := gprop j₁ hj₁; have hg2 := gprop j₂ hj₂
      exact disj_of_y ((hg1.2.2.trans_le h0).trans hg2.1)
  · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have h0 := layerRect_yMax_le_yMin_of_lt Q ht hlt
      have hg1 := gprop j₁ hj₁; have hg2 := gprop j₂ hj₂
      exact (disj_of_y ((hg2.2.2.trans_le h0).trans (hg1.1.trans
        ((layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j₁ hj₁).probe1.hy.trans
          hg1.2.1)))).symm
    · exact (hne rfl).elim
    · have h0 := layerRect_yMax_le_yMin_of_lt Q ht hgt
      have hg1 := gprop j₁ hj₁; have hg2 := gprop j₂ hj₂
      exact disj_of_y ((hg1.2.2.trans_le h0).trans (hg2.1.trans
        ((layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j₂ hj₂).probe1.hy.trans hg2.2.1)))

private lemma prev_seg_crosses_subprobe {Hprev : SegmentConfig}
    (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P)
    {P P' : Rect2D} (hP : P ∈ Hprev.probes) (hP'sub : P'.toSet ⊆ P.toSet)
    (hP'x : P'.xMax = 1) (hP'min : P'.xMin < layerStepRoot Hprev hprevRoot P hP)
    {S : PlaneSegment} (hS : S ∈ Hprev.segments) (hne : (S.toSet ∩ P'.toSet).Nonempty) :
    S.CrossesVertically P' := by
  obtain ⟨p, hpS, hpP'⟩ := hne
  have hcvP : S.CrossesVertically P :=
    (Hprev.probes_isProbe P hP).2.1 S (mem_hittingSegments.mpr ⟨hS, ⟨p, hpS, hP'sub hpP'⟩⟩)
  have hsp := baseRootCut_spec Hprev hprevRoot P hP
  have hP'_y : P.yMin ≤ P'.yMin ∧ P'.yMax ≤ P.yMax := by
    have h1 := ((Rect2D.mem_toSet_iff P _).mp
      (hP'sub ((Rect2D.mem_toSet_iff P' (P'.xMin, P'.yMin)).mpr
        ⟨le_rfl, P'.hx.le, le_rfl, P'.hy.le⟩))).2.2.1
    have h2 := ((Rect2D.mem_toSet_iff P _).mp
      (hP'sub ((Rect2D.mem_toSet_iff P' (P'.xMin, P'.yMax)).mpr
        ⟨le_rfl, P'.hx.le, P'.hy.le, le_rfl⟩))).2.2.2
    exact ⟨h1, h2⟩
  let Pmid : Rect2D :=
    { xMin := P'.xMin
      xMax := 1
      yMin := P.yMin
      yMax := P.yMax
      hx := hP'x ▸ P'.hx
      hy := P.hy }
  have hcv_mid : S.CrossesVertically Pmid := by
    refine hcvP.of_inter_subset rfl rfl fun q ⟨hqS, hqP⟩ ↦ ?_
    rw [Rect2D.mem_toSet_iff] at hqP ⊢
    have hdisj := Set.disjoint_left.mp (hsp.2.2.2.2 S hS) hqS
    have hlt_r : layerStepRoot Hprev hprevRoot P hP < q.1 := by
      by_contra hle
      exact hdisj ⟨⟨hqP.1, not_lt.mp hle⟩, ⟨hqP.2.2.1, hqP.2.2.2⟩⟩
    exact ⟨hP'min.le.trans hlt_r.le,
      hqP.2.1.trans (Hprev.probes_isProbe P hP).1.le, hqP.2.2.1, hqP.2.2.2⟩
  exact hcv_mid.of_x_wide_y_narrow le_rfl hP'x.ge hP'_y.1 hP'_y.2

private lemma diag_disjoint_layer_of_ne {t : ℕ} {ht : 1 ≤ t}
    {H : PillaredConfig (4 * t + 1)} {hHne : H.config.probes.Nonempty}
    {Hprev : SegmentConfig} {hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P}
    {P : Rect2D} {hP : P ∈ Hprev.probes}
    {Q : Rect2D} {hQ : Q ∈ (layerStepBranch H Hprev hprevRoot P hP).config.probes}
    {j₁ j₂ : Fin (4 * t)} (hj₂ : 1 ≤ j₂.val) (hne : j₁ ≠ j₂) :
    let G₂ := layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j₂ hj₂
    Disjoint G₂.seg1.toSet (layerRect Q ht j₁).toSet ∧
      Disjoint G₂.seg2.toSet (layerRect Q ht j₁).toSet := by
  intro G₂
  have hint := mkLayerGadget_segs_interior ht H hHne _ _ _ Q hQ j₂ hj₂
  have haux : ∀ {A : Set (ℝ × ℝ)},
      (∀ p ∈ A, (layerRect Q ht j₂).yMin < p.2 ∧ p.2 < (layerRect Q ht j₂).yMax) →
      Disjoint A (layerRect Q ht j₁).toSet := by
    intro A hA
    rw [Set.disjoint_left]
    intro p hpA hpL
    obtain ⟨hlo, hhi⟩ := hA p hpA
    rw [Rect2D.mem_toSet_iff] at hpL
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := layerRect_yMax_le_yMin_of_lt Q ht hlt
      linarith [hpL.2.2.1]
    · have := layerRect_yMax_le_yMin_of_lt Q ht hgt
      linarith [hpL.2.2.2]
  exact ⟨haux fun p hp ↦ (hint.1 p hp).2.2, haux fun p hp ↦ (hint.2.1 p hp).2.2⟩

/-- The extended configuration $\mathcal{H}_i$ built from $\mathcal{H}_{i-1}$ and the
$(4t+1)$-pillared configuration $\mathcal{H}$. -/
noncomputable def layerStepConfig {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHcov : H.PillarsCover) (hHne : H.config.probes.Nonempty)
    (Hprev : SegmentConfig) (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P) :
    SegmentConfig where
  segments := layerStepSegments ht H hHne Hprev hprevRoot
  probes := layerStepProbes ht H hHne Hprev hprevRoot
  segments_subset := by
    intro S hS
    rcases mem_layerStepSegments.mp hS with hS | ⟨P, hP, hSP⟩
    · exact Hprev.segments_subset S hS
    · exact (branch_seg_subset_R hSP).trans (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP)
  probes_subset := by
    intro P' hP'
    obtain ⟨P, hP, Q, hQ, hQ'⟩ := mem_layerStepProbes.mp hP'
    have hmem : P' ∈ probeNewProbes ht H hHne Hprev hprevRoot P hP Q hQ :=
      mem_probeNewProbes.mpr hQ'
    exact ((newProbe_subset_Q hmem).trans (branch_probe_subset_P hQ)).trans
      (Hprev.probes_subset P hP)
  probes_pairwise_disjoint := by
    intro P₁ hP₁ P₂ hP₂ hne
    obtain ⟨Pa, hPa, Qa, hQa, h1⟩ := mem_layerStepProbes.mp hP₁
    obtain ⟨Pb, hPb, Qb, hQb, h2⟩ := mem_layerStepProbes.mp hP₂
    have h1m : P₁ ∈ probeNewProbes ht H hHne Hprev hprevRoot Pa hPa Qa hQa :=
      mem_probeNewProbes.mpr h1
    have h2m : P₂ ∈ probeNewProbes ht H hHne Hprev hprevRoot Pb hPb Qb hQb :=
      mem_probeNewProbes.mpr h2
    by_cases hPeq : Pa = Pb
    · subst hPeq
      by_cases hQeq : Qa = Qb
      · subst hQeq
        exact newProbes_disjoint_same_Q h1m h2m hne
      · exact ((layerStepBranch H Hprev hprevRoot Pa hPa).config.probes_pairwise_disjoint
          hQa hQb hQeq).mono (newProbe_subset_Q h1m) (newProbe_subset_Q h2m)
    · exact (Hprev.probes_pairwise_disjoint hPa hPb hPeq).mono
        ((newProbe_subset_Q h1m).trans (branch_probe_subset_P hQa))
        ((newProbe_subset_Q h2m).trans (branch_probe_subset_P hQb))
  probes_isProbe := by
    intro P' hP'
    obtain ⟨P, hP, Q, hQ, hcase⟩ := mem_layerStepProbes.mp hP'
    set HP := layerStepBranch H Hprev hprevRoot P hP
    set R := layerStepSquare Hprev hprevRoot P hP
    have hP'm : P' ∈ probeNewProbes ht H hHne Hprev hprevRoot P hP Q hQ :=
      mem_probeNewProbes.mpr hcase
    have hP'subQ : P'.toSet ⊆ Q.toSet := newProbe_subset_Q hP'm
    have hQsubP : Q.toSet ⊆ P.toSet := branch_probe_subset_P hQ
    have hP'subP : P'.toSet ⊆ P.toSet := hP'subQ.trans hQsubP
    have hRx_lt_r : R.xMax < layerStepRoot Hprev hprevRoot P hP :=
      squareInStrip_xMax_lt _ _ _ _ _ _
    have hHprev_disj_R : ∀ S ∈ Hprev.segments, Disjoint S.toSet R.toSet := fun S hS ↦
      ((baseRootCut_spec Hprev hprevRoot P hP).2.2.2.2 S hS).mono_right
        (layerStepSquare_subset_root Hprev hprevRoot P hP)
    -- Every segment hitting `P'` belongs to `Hprev`, `HP`, or `probeDiagSegments` at `(P, Q)`.
    have hseg_class : ∀ {S}, S ∈ layerStepSegments ht H hHne Hprev hprevRoot →
        (S.toSet ∩ P'.toSet).Nonempty →
        S ∈ Hprev.segments ∨ S ∈ HP.config.segments ∨
          ∃ (j' : Fin (4 * t)) (hj' : 1 ≤ j'.val),
            S = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j' hj').seg1 ∨
            S = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j' hj').seg2 := by
      intro S hS ⟨p, hpS, hpP'⟩
      rcases mem_layerStepSegments.mp hS with hS | ⟨P₀, hP₀, hSP₀⟩
      · exact Or.inl hS
      · have hPeq : P₀ = P := by
          by_contra hne
          have hpP₀ : p ∈ P₀.toSet :=
            (layerStepSquare_subset_probe Hprev hprevRoot P₀ hP₀) (branch_seg_subset_R hSP₀ hpS)
          exact Set.disjoint_left.mp (Hprev.probes_pairwise_disjoint hP₀ hP hne) hpP₀ (hP'subP hpP')
        subst hPeq
        rcases hSP₀ with hSHP | ⟨Q₀, hQ₀, j', hj', hSdiag⟩
        · exact Or.inr (Or.inl hSHP)
        · have hQeq : Q₀ = Q := by
            by_contra hne
            have hint0 := mkLayerGadget_segs_interior ht H hHne _ _ _ Q₀ hQ₀ j' hj'
            have hpQ₀ : p ∈ Q₀.toSet := by
              rcases hSdiag with rfl | rfl
              · exact layerRect_subset Q₀ ht j' (hint0.2.2.1 hpS)
              · exact layerRect_subset Q₀ ht j' (hint0.2.2.2.1 hpS)
            exact Set.disjoint_left.mp (HP.config.probes_pairwise_disjoint hQ₀ hQ hne)
              hpQ₀ (hP'subQ hpP')
          subst hQeq
          exact Or.inr (Or.inr ⟨j', hj', hSdiag⟩)
    rcases hcase with rfl | ⟨j, hj, rfl | rfl⟩
    · -- Case 1: top layer `L_0(Q)`
      have hQx : Q.xMax = 1 := (HP.config.probes_isProbe Q hQ).1
      have hL0min : (layerRect Q ht ⟨0, by omega⟩).xMin < layerStepRoot Hprev hprevRoot P hP := by
        rw [layerRect_xMin]
        exact ((HP.rootRight_gt_xMin Q hQ).trans
          (H.scaledCopy_rootRight_lt_xMax (by omega) _ _ _ hQ)).trans hRx_lt_r
      have hno_diag : ∀ (j' : Fin (4 * t)) (hj' : 1 ≤ j'.val),
          Disjoint (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j' hj').seg1.toSet
              (layerRect Q ht ⟨0, by omega⟩).toSet ∧
          Disjoint (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j' hj').seg2.toSet
              (layerRect Q ht ⟨0, by omega⟩).toSet := fun j' hj' ↦
        diag_disjoint_layer_of_ne hj' (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      refine ⟨by rw [layerRect_xMax, hQx], ?_, ?_⟩
      · intro S hS
        rw [mem_hittingSegments] at hS
        rcases hseg_class hS.1 hS.2 with hSold | hSHP | ⟨j', hj', rfl | rfl⟩
        · exact prev_seg_crosses_subprobe hprevRoot hP hP'subP (by rw [layerRect_xMax, hQx])
            hL0min hSold hS.2
        · obtain ⟨p, hpS, hpL⟩ := hS.2
          have hcvQ := (HP.config.probes_isProbe Q hQ).2.1 S
            (mem_hittingSegments.mpr ⟨hSHP, ⟨p, hpS, hP'subQ hpL⟩⟩)
          exact hcvQ.of_x_wide_y_narrow (by simp) (by simp)
            (layerRect_yMin_ge Q ht _) (layerRect_yMax_le Q ht _)
        · exact (Set.not_disjoint_iff.mpr hS.2 (hno_diag j' hj').1).elim
        · exact (Set.not_disjoint_iff.mpr hS.2 (hno_diag j' hj').2).elim
      · intro S₁ hS₁ S₂ hS₂ hne
        rw [Finset.mem_coe, mem_hittingSegments] at hS₁ hS₂
        have hcls : ∀ {S}, S ∈ layerStepSegments ht H hHne Hprev hprevRoot →
            (S.toSet ∩ (layerRect Q ht ⟨0, by omega⟩).toSet).Nonempty →
            S ∈ Hprev.segments ∨ S ∈ HP.config.segments := by
          intro S hS hhit
          rcases hseg_class hS hhit with h | h | ⟨j', hj', rfl | rfl⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact (Set.not_disjoint_iff.mpr hhit (hno_diag j' hj').1).elim
          · exact (Set.not_disjoint_iff.mpr hhit (hno_diag j' hj').2).elim
        rcases hcls hS₁.1 hS₁.2 with h1 | h1 <;> rcases hcls hS₂.1 hS₂.2 with h2 | h2
        · obtain ⟨p₁, hp₁S, hp₁⟩ := hS₁.2; obtain ⟨p₂, hp₂S, hp₂⟩ := hS₂.2
          exact (Hprev.probes_isProbe P hP).2.2
            (mem_hittingSegments.mpr ⟨h1, ⟨p₁, hp₁S, hP'subP hp₁⟩⟩)
            (mem_hittingSegments.mpr ⟨h2, ⟨p₂, hp₂S, hP'subP hp₂⟩⟩) hne
        · exact (hHprev_disj_R S₁ h1).mono_right
            (H.config.scaledCopy_segments_subset_R R
              (layerStepSquare_isSquare Hprev hprevRoot P hP)
              (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP) S₂ h2)
        · exact ((hHprev_disj_R S₂ h2).mono_right
            (H.config.scaledCopy_segments_subset_R R
              (layerStepSquare_isSquare Hprev hprevRoot P hP)
              (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP) S₁ h1)).symm
        · obtain ⟨p₁, hp₁S, hp₁⟩ := hS₁.2; obtain ⟨p₂, hp₂S, hp₂⟩ := hS₂.2
          exact (HP.config.probes_isProbe Q hQ).2.2
            (mem_hittingSegments.mpr ⟨h1, ⟨p₁, hp₁S, hP'subQ hp₁⟩⟩)
            (mem_hittingSegments.mpr ⟨h2, ⟨p₂, hp₂S, hP'subQ hp₂⟩⟩) hne
    · -- Case 2: `probe1` of layer `j`
      set G := layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj
      have hRsq := layerStepSquare_isSquare Hprev hprevRoot P hP
      have hRsub := layerStepSquare_subset_unitSquare Hprev hprevRoot P hP
      have hg := mkLayerGadget_probes_geom ht H hHne R hRsq hRsub Q hQ j hj
      have hc := mkLayerGadget_coords ht H hHne R hRsq hRsub Q hQ j hj
      have hcovHP : HP.PillarsCover := hHcov.scaledCopy R hRsq hRsub
      have hp1_subL : G.probe1.toSet ⊆ (layerRect Q ht j).toSet := hg.2.2.2.2.2.2.2.2.2.2.2.1
      have hp1_min_lt_r : G.probe1.xMin < layerStepRoot Hprev hprevRoot P hP :=
        ((hg.2.2.2.2.2.2.1.trans hg.2.2.2.2.2.2.2.1).trans
          (hc.2.2.2.2.2.2.2.2.2.1.trans hc.2.2.2.2.2.2.2.1)).trans hRx_lt_r
      have hcls1 : ∀ {S}, S ∈ layerStepSegments ht H hHne Hprev hprevRoot →
          (S.toSet ∩ G.probe1.toSet).Nonempty →
          S ∈ Hprev.segments ∨ S ∈ HP.config.segments ∨ S = G.seg1 := by
        intro S hS hhit
        rcases hseg_class hS hhit with h | h | ⟨j', hj', rfl | rfl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · by_cases hjeq : j = j'
          · subst hjeq; exact Or.inr (Or.inr rfl)
          · exfalso
            exact Set.not_disjoint_iff.mpr hhit
              ((diag_disjoint_layer_of_ne hj' hjeq).1.mono_right hp1_subL)
        · by_cases hjeq : j = j'
          · subst hjeq
            exact (Set.not_disjoint_iff.mpr hhit hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).elim
          · exfalso
            exact Set.not_disjoint_iff.mpr hhit
              ((diag_disjoint_layer_of_ne hj' hjeq).2.mono_right hp1_subL)
      have hHP_pillar1 : ∀ {S}, S ∈ HP.config.segments → (S.toSet ∩ G.probe1.toSet).Nonempty →
          ∃ m : Fin (4 * t + 1), m.val ≤ j.val ∧
            S.toSet ∩ Q.toSet ⊆ (HP.pillars Q hQ m).toSet := by
        intro S hS ⟨p, hpS, hp1⟩
        have hpQ : p ∈ Q.toSet := hP'subQ hp1
        obtain ⟨m, hm⟩ := hcovHP Q hQ S (mem_hittingSegments.mpr ⟨hS, ⟨p, hpS, hpQ⟩⟩)
        have hpm := (Rect2D.mem_toSet_iff _ p).mp (hm ⟨hpS, hpQ⟩)
        have hpx : G.probe1.xMin ≤ p.1 := ((Rect2D.mem_toSet_iff _ p).mp hp1).1
        have hmj : m.val ≤ j.val := by
          by_contra hgt
          have hle : (⟨j.val + 1, by omega⟩ : Fin (4 * t + 1)) ≤ m := by
            simp [Fin.le_iff_val_le_val]; omega
          have hanti := HP.pillars_xMax_antitone hQ hle
          have hlt_x : (HP.pillars Q hQ ⟨j.val + 1, by omega⟩).xMax < G.probe1.xMin :=
            hg.2.2.2.2.2.1
          linarith [hpm.2.1]
        exact ⟨m, hmj, hm⟩
      refine ⟨hg.1, ?_, ?_⟩
      · intro S hS
        rw [mem_hittingSegments] at hS
        rcases hcls1 hS.1 hS.2 with hSold | hSHP | rfl
        · exact prev_seg_crosses_subprobe hprevRoot hP hP'subP hg.1 hp1_min_lt_r hSold hS.2
        · obtain ⟨m, hmj, hm⟩ := hHP_pillar1 hSHP hS.2
          obtain ⟨p, hpS, hp1⟩ := hS.2
          have hcvM := HP.pillars_crossVertically Q hQ m S
            (mem_hittingSegments.mpr ⟨hSHP, ⟨p, hpS, hm ⟨hpS, hP'subQ hp1⟩⟩⟩)
          have hle_cur : m ≤ ⟨j.val, by omega⟩ := by simp [Fin.le_iff_val_le_val]; omega
          have hx1 : G.probe1.xMin ≤ (HP.pillars Q hQ m).xMin :=
            ((hg.2.2.2.2.2.2.1.trans hg.2.2.2.2.2.2.2.1).trans hc.2.2.2.2.1).le.trans
              (HP.pillars_xMin_antitone hQ hle_cur)
          have hx2 : (HP.pillars Q hQ m).xMax ≤ G.probe1.xMax :=
            (HP.pillars_xMax_le Q hQ m).trans hg.1.ge
          have hy1 : (HP.pillars Q hQ m).yMin ≤ G.probe1.yMin := by
            rw [HP.pillars_yMin]
            exact (layerRect_yMin_ge Q ht j).trans hg.2.2.1.le
          have hy2 : G.probe1.yMax ≤ (HP.pillars Q hQ m).yMax := by
            rw [HP.pillars_yMax]
            exact ((hg.2.2.2.1.trans (G.probe2.hy.trans hg.2.2.2.2.1)).le).trans
              (layerRect_yMax_le Q ht j)
          exact hcvM.of_x_wide_y_narrow hx1 hx2 hy1 hy2
        · exact hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · intro S₁ hS₁ S₂ hS₂ hne
        rw [Finset.mem_coe, mem_hittingSegments] at hS₁ hS₂
        have hdisj_seg1_HP : ∀ {S}, S ∈ HP.config.segments →
            (S.toSet ∩ G.probe1.toSet).Nonempty → Disjoint S.toSet G.seg1.toSet := by
          intro S hS hhit
          obtain ⟨m, hmj, hm⟩ := hHP_pillar1 hS hhit
          rw [Set.disjoint_left]
          intro p hpS hp1
          obtain ⟨m', hjm', hm'⟩ :=
            (mkLayerGadget_pillar_of_inter_seg ht hHcov hHne R hRsq hRsub Q hQ j hj).1
              S hS ⟨p, hpS, hp1⟩
          have hpQ : p ∈ Q.toSet :=
            layerRect_subset Q ht j
              ((mkLayerGadget_segs_interior ht H hHne R hRsq hRsub Q hQ j hj).2.2.1 hp1)
          have hne_m : m ≠ m' := fun h ↦ by subst h; omega
          exact Set.disjoint_left.mp (HP.pillars_disjoint hQ hne_m) (hm ⟨hpS, hpQ⟩) (hm' ⟨hpS, hpQ⟩)
        have hseg1_subR : G.seg1.toSet ⊆ R.toSet :=
          (mkLayerGadget_segs_interior ht H hHne R hRsq hRsub Q hQ j hj).2.2.2.2.1
        rcases hcls1 hS₁.1 hS₁.2 with h1 | h1 | rfl <;>
          rcases hcls1 hS₂.1 hS₂.2 with h2 | h2 | rfl
        · obtain ⟨p₁, hp₁S, hp₁⟩ := hS₁.2; obtain ⟨p₂, hp₂S, hp₂⟩ := hS₂.2
          exact (Hprev.probes_isProbe P hP).2.2
            (mem_hittingSegments.mpr ⟨h1, ⟨p₁, hp₁S, hP'subP hp₁⟩⟩)
            (mem_hittingSegments.mpr ⟨h2, ⟨p₂, hp₂S, hP'subP hp₂⟩⟩) hne
        · exact (hHprev_disj_R S₁ h1).mono_right
            (H.config.scaledCopy_segments_subset_R R hRsq hRsub S₂ h2)
        · exact (hHprev_disj_R S₁ h1).mono_right hseg1_subR
        · exact ((hHprev_disj_R S₂ h2).mono_right
            (H.config.scaledCopy_segments_subset_R R hRsq hRsub S₁ h1)).symm
        · obtain ⟨p₁, hp₁S, hp₁⟩ := hS₁.2; obtain ⟨p₂, hp₂S, hp₂⟩ := hS₂.2
          exact (HP.config.probes_isProbe Q hQ).2.2
            (mem_hittingSegments.mpr ⟨h1, ⟨p₁, hp₁S, hP'subQ hp₁⟩⟩)
            (mem_hittingSegments.mpr ⟨h2, ⟨p₂, hp₂S, hP'subQ hp₂⟩⟩) hne
        · exact hdisj_seg1_HP h1 hS₁.2
        · exact ((hHprev_disj_R S₂ h2).mono_right hseg1_subR).symm
        · exact (hdisj_seg1_HP h2 hS₂.2).symm
        · exact (hne rfl).elim
    · -- Case 3: `probe2` of layer `j`
      set G := layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj
      have hRsq := layerStepSquare_isSquare Hprev hprevRoot P hP
      have hRsub := layerStepSquare_subset_unitSquare Hprev hprevRoot P hP
      have hg := mkLayerGadget_probes_geom ht H hHne R hRsq hRsub Q hQ j hj
      have hc := mkLayerGadget_coords ht H hHne R hRsq hRsub Q hQ j hj
      have hcovHP : HP.PillarsCover := hHcov.scaledCopy R hRsq hRsub
      have hp2_subL : G.probe2.toSet ⊆ (layerRect Q ht j).toSet := hg.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hp2_min_lt_r : G.probe2.xMin < layerStepRoot Hprev hprevRoot P hP :=
        ((hg.2.2.2.2.2.2.2.2.2.1.trans hg.2.2.2.2.2.2.2.2.2.2.1).trans
          hc.2.2.2.2.2.2.2.1).trans hRx_lt_r
      have hcls2 : ∀ {S}, S ∈ layerStepSegments ht H hHne Hprev hprevRoot →
          (S.toSet ∩ G.probe2.toSet).Nonempty →
          S ∈ Hprev.segments ∨ S ∈ HP.config.segments ∨ S = G.seg2 := by
        intro S hS hhit
        rcases hseg_class hS hhit with h | h | ⟨j', hj', rfl | rfl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · by_cases hjeq : j = j'
          · subst hjeq
            exact (Set.not_disjoint_iff.mpr hhit hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).elim
          · exfalso
            exact Set.not_disjoint_iff.mpr hhit
              ((diag_disjoint_layer_of_ne hj' hjeq).1.mono_right hp2_subL)
        · by_cases hjeq : j = j'
          · subst hjeq; exact Or.inr (Or.inr rfl)
          · exfalso
            exact Set.not_disjoint_iff.mpr hhit
              ((diag_disjoint_layer_of_ne hj' hjeq).2.mono_right hp2_subL)
      have hHP_pillar2 : ∀ {S}, S ∈ HP.config.segments → (S.toSet ∩ G.probe2.toSet).Nonempty →
          ∃ m : Fin (4 * t + 1), m.val < j.val ∧
            S.toSet ∩ Q.toSet ⊆ (HP.pillars Q hQ m).toSet := by
        intro S hS ⟨p, hpS, hp2⟩
        have hpQ : p ∈ Q.toSet := hP'subQ hp2
        obtain ⟨m, hm⟩ := hcovHP Q hQ S (mem_hittingSegments.mpr ⟨hS, ⟨p, hpS, hpQ⟩⟩)
        have hpm := (Rect2D.mem_toSet_iff _ p).mp (hm ⟨hpS, hpQ⟩)
        have hpx : G.probe2.xMin ≤ p.1 := ((Rect2D.mem_toSet_iff _ p).mp hp2).1
        have hmj : m.val < j.val := by
          by_contra hge
          have hle : (⟨j.val, by omega⟩ : Fin (4 * t + 1)) ≤ m := by
            simp [Fin.le_iff_val_le_val]; omega
          have hanti := HP.pillars_xMax_antitone hQ hle
          have hlt_x : (HP.pillars Q hQ ⟨j.val, by omega⟩).xMax < G.probe2.xMin :=
            hg.2.2.2.2.2.2.2.2.1
          linarith [hpm.2.1]
        exact ⟨m, hmj, hm⟩
      refine ⟨hg.2.1, ?_, ?_⟩
      · intro S hS
        rw [mem_hittingSegments] at hS
        rcases hcls2 hS.1 hS.2 with hSold | hSHP | rfl
        · exact prev_seg_crosses_subprobe hprevRoot hP hP'subP hg.2.1 hp2_min_lt_r hSold hS.2
        · obtain ⟨m, hmj, hm⟩ := hHP_pillar2 hSHP hS.2
          obtain ⟨p, hpS, hp2⟩ := hS.2
          have hcvM := HP.pillars_crossVertically Q hQ m S
            (mem_hittingSegments.mpr ⟨hSHP, ⟨p, hpS, hm ⟨hpS, hP'subQ hp2⟩⟩⟩)
          have hle_prev : m ≤ ⟨j.val - 1, by omega⟩ := by simp [Fin.le_iff_val_le_val]; omega
          have hx1 : G.probe2.xMin ≤ (HP.pillars Q hQ m).xMin :=
            ((hg.2.2.2.2.2.2.2.2.2.1.trans hg.2.2.2.2.2.2.2.2.2.2.1).trans
              hc.2.2.2.2.2.2.1).le.trans (HP.pillars_xMin_antitone hQ hle_prev)
          have hx2 : (HP.pillars Q hQ m).xMax ≤ G.probe2.xMax :=
            (HP.pillars_xMax_le Q hQ m).trans hg.2.1.ge
          have hy1 : (HP.pillars Q hQ m).yMin ≤ G.probe2.yMin := by
            rw [HP.pillars_yMin]
            exact (layerRect_yMin_ge Q ht j).trans
              (hg.2.2.1.trans (G.probe1.hy.trans hg.2.2.2.1)).le
          have hy2 : G.probe2.yMax ≤ (HP.pillars Q hQ m).yMax := by
            rw [HP.pillars_yMax]
            exact hg.2.2.2.2.1.le.trans (layerRect_yMax_le Q ht j)
          exact hcvM.of_x_wide_y_narrow hx1 hx2 hy1 hy2
        · exact hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · intro S₁ hS₁ S₂ hS₂ hne
        rw [Finset.mem_coe, mem_hittingSegments] at hS₁ hS₂
        have hdisj_seg2_HP : ∀ {S}, S ∈ HP.config.segments →
            (S.toSet ∩ G.probe2.toSet).Nonempty → Disjoint S.toSet G.seg2.toSet := by
          intro S hS hhit
          obtain ⟨m, hmj, hm⟩ := hHP_pillar2 hS hhit
          rw [Set.disjoint_left]
          intro p hpS hp2
          have hm' := (mkLayerGadget_pillar_of_inter_seg ht hHcov hHne R hRsq hRsub Q hQ j hj).2
            S hS ⟨p, hpS, hp2⟩
          have hpQ : p ∈ Q.toSet :=
            layerRect_subset Q ht j
              ((mkLayerGadget_segs_interior ht H hHne R hRsq hRsub Q hQ j hj).2.2.2.1 hp2)
          have hne_m : m ≠ ⟨j.val, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          exact Set.disjoint_left.mp (HP.pillars_disjoint hQ hne_m) (hm ⟨hpS, hpQ⟩) (hm' ⟨hpS, hpQ⟩)
        have hseg2_subR : G.seg2.toSet ⊆ R.toSet :=
          (mkLayerGadget_segs_interior ht H hHne R hRsq hRsub Q hQ j hj).2.2.2.2.2
        rcases hcls2 hS₁.1 hS₁.2 with h1 | h1 | rfl <;>
          rcases hcls2 hS₂.1 hS₂.2 with h2 | h2 | rfl
        · obtain ⟨p₁, hp₁S, hp₁⟩ := hS₁.2; obtain ⟨p₂, hp₂S, hp₂⟩ := hS₂.2
          exact (Hprev.probes_isProbe P hP).2.2
            (mem_hittingSegments.mpr ⟨h1, ⟨p₁, hp₁S, hP'subP hp₁⟩⟩)
            (mem_hittingSegments.mpr ⟨h2, ⟨p₂, hp₂S, hP'subP hp₂⟩⟩) hne
        · exact (hHprev_disj_R S₁ h1).mono_right
            (H.config.scaledCopy_segments_subset_R R hRsq hRsub S₂ h2)
        · exact (hHprev_disj_R S₁ h1).mono_right hseg2_subR
        · exact ((hHprev_disj_R S₂ h2).mono_right
            (H.config.scaledCopy_segments_subset_R R hRsq hRsub S₁ h1)).symm
        · obtain ⟨p₁, hp₁S, hp₁⟩ := hS₁.2; obtain ⟨p₂, hp₂S, hp₂⟩ := hS₂.2
          exact (HP.config.probes_isProbe Q hQ).2.2
            (mem_hittingSegments.mpr ⟨h1, ⟨p₁, hp₁S, hP'subQ hp₁⟩⟩)
            (mem_hittingSegments.mpr ⟨h2, ⟨p₂, hp₂S, hP'subQ hp₂⟩⟩) hne
        · exact hdisj_seg2_HP h1 hS₁.2
        · exact ((hHprev_disj_R S₂ h2).mono_right hseg2_subR).symm
        · exact (hdisj_seg2_HP h2 hS₂.2).symm
        · exact (hne rfl).elim

lemma layerStepConfig_probes_nonempty {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHcov : H.PillarsCover) (hHne : H.config.probes.Nonempty)
    (Hprev : SegmentConfig) (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P)
    (hprevNe : Hprev.probes.Nonempty) :
    (layerStepConfig ht H hHcov hHne Hprev hprevRoot).probes.Nonempty := by
  obtain ⟨P, hP⟩ := hprevNe
  obtain ⟨Q, hQ⟩ := H.config.scaledCopy_probes_nonempty
    (layerStepSquare Hprev hprevRoot P hP)
    (layerStepSquare_isSquare Hprev hprevRoot P hP)
    (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP) hHne
  exact ⟨layerRect Q ht ⟨0, by omega⟩,
    mem_layerStepProbes.mpr ⟨P, hP, Q, hQ, Or.inl rfl⟩⟩

lemma layerStepConfig_slopes_subset {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHcov : H.PillarsCover) (hHne : H.config.probes.Nonempty)
    (Hprev : SegmentConfig) (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P)
    {Γ : Finset (Option ℝ)}
    (hHsl : ∀ S ∈ H.config.segments, S.slope ∈ Γ)
    (hPsl : ∀ S ∈ Hprev.segments, S.slope ∈ insert (some (layerSlope H.config hHne t)) Γ) :
    ∀ S ∈ (layerStepConfig ht H hHcov hHne Hprev hprevRoot).segments,
      S.slope ∈ insert (some (layerSlope H.config hHne t)) Γ := by
  intro S hS
  rcases mem_layerStepSegments.mp hS with hSold | ⟨P, hP, hSHP | ⟨Q, hQ, j, hj, rfl | rfl⟩⟩
  · exact hPsl S hSold
  · obtain ⟨S₀, hS₀, heq⟩ := (H.config.scaledCopy_slopes_eq
      (layerStepSquare Hprev hprevRoot P hP)
      (layerStepSquare_isSquare Hprev hprevRoot P hP)
      (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP) S.slope).mp ⟨S, hSHP, rfl⟩
    exact Finset.mem_insert_of_mem (heq ▸ hHsl S₀ hS₀)
  · have hsl := (mkLayerGadget_slopes ht H hHne
      (layerStepSquare Hprev hprevRoot P hP)
      (layerStepSquare_isSquare Hprev hprevRoot P hP)
      (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP) Q hQ j hj).1
    change (mkLayerGadget ht H hHne (layerStepSquare Hprev hprevRoot P hP)
      (layerStepSquare_isSquare Hprev hprevRoot P hP)
      (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP) Q hQ j hj).seg1.slope ∈ _
    rw [hsl]
    exact Finset.mem_insert_self _ _
  · have hsl := (mkLayerGadget_slopes ht H hHne
      (layerStepSquare Hprev hprevRoot P hP)
      (layerStepSquare_isSquare Hprev hprevRoot P hP)
      (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP) Q hQ j hj).2
    change (mkLayerGadget ht H hHne (layerStepSquare Hprev hprevRoot P hP)
      (layerStepSquare_isSquare Hprev hprevRoot P hP)
      (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP) Q hQ j hj).seg2.slope ∈ _
    rw [hsl]
    exact Finset.mem_insert_self _ _

lemma layerStepConfig_hasRoot {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHcov : H.PillarsCover) (hHne : H.config.probes.Nonempty)
    (Hprev : SegmentConfig) (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P) :
    ∀ P' ∈ (layerStepConfig ht H hHcov hHne Hprev hprevRoot).probes,
      HasRoot (layerStepConfig ht H hHcov hHne Hprev hprevRoot).segments P' := by
  intro P' hP'
  obtain ⟨P, hP, Q, hQ, hcase⟩ := mem_layerStepProbes.mp hP'
  set HP := layerStepBranch H Hprev hprevRoot P hP
  set R := layerStepSquare Hprev hprevRoot P hP
  have hRsq := layerStepSquare_isSquare Hprev hprevRoot P hP
  have hRsub := layerStepSquare_subset_unitSquare Hprev hprevRoot P hP
  have hQsubP : Q.toSet ⊆ P.toSet := branch_probe_subset_P hQ
  have hRroot : R.toSet ⊆
      Set.Icc P.xMin (layerStepRoot Hprev hprevRoot P hP) ×ˢ Set.Icc P.yMin P.yMax :=
    layerStepSquare_subset_root Hprev hprevRoot P hP
  have hHprev_disj_R : ∀ S ∈ Hprev.segments, Disjoint S.toSet R.toSet := fun S hS ↦
    ((baseRootCut_spec Hprev hprevRoot P hP).2.2.2.2 S hS).mono_right hRroot
  have hQ_R_bounds : R.xMin ≤ Q.xMin ∧ R.yMin ≤ Q.yMin ∧ Q.yMax ≤ R.yMax := by
    have hsub := scaledCopy_probe_subset_parent_rect hRsq hRsub
      (layerStepSquare_subset_probe Hprev hprevRoot P hP) (Hprev.probes_isProbe P hP).1 hQ
    exact ⟨hsub.2.1, hsub.2.2.1, hsub.2.2.2⟩
  have hbox_disj_other : ∀ {P₀ : Rect2D} (hP₀ : P₀ ∈ Hprev.probes), P₀ ≠ P →
      ∀ {B : Set (ℝ × ℝ)}, B ⊆ P.toSet →
      ∀ {S : PlaneSegment},
        (S ∈ (layerStepBranch H Hprev hprevRoot P₀ hP₀).config.segments ∨
          ∃ (Q₀ : Rect2D) (hQ₀ : Q₀ ∈ (layerStepBranch H Hprev hprevRoot P₀ hP₀).config.probes)
            (j₀ : Fin (4 * t)) (hj₀ : 1 ≤ j₀.val),
            S = (layerStepGadget ht H hHne Hprev hprevRoot P₀ hP₀ Q₀ hQ₀ j₀ hj₀).seg1 ∨
            S = (layerStepGadget ht H hHne Hprev hprevRoot P₀ hP₀ Q₀ hQ₀ j₀ hj₀).seg2) →
        Disjoint S.toSet B := by
    intro P₀ hP₀ hne B hBP S hS
    exact (Hprev.probes_pairwise_disjoint hP₀ hP hne).mono
      ((branch_seg_subset_R hS).trans (layerStepSquare_subset_probe Hprev hprevRoot P₀ hP₀)) hBP
  have hbox_disj_other_Q : ∀ {Q₀ : Rect2D} (hQ₀ : Q₀ ∈ HP.config.probes), Q₀ ≠ Q →
      ∀ {B : Set (ℝ × ℝ)}, B ⊆ Q.toSet →
      ∀ {j₀ : Fin (4 * t)} (hj₀ : 1 ≤ j₀.val) {S : PlaneSegment},
        (S = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q₀ hQ₀ j₀ hj₀).seg1 ∨
         S = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q₀ hQ₀ j₀ hj₀).seg2) →
        Disjoint S.toSet B := by
    intro Q₀ hQ₀ hne B hBQ j₀ hj₀ S hS
    have hint0 := mkLayerGadget_segs_interior ht H hHne R hRsq hRsub Q₀ hQ₀ j₀ hj₀
    have hSQ₀ : S.toSet ⊆ Q₀.toSet := by
      rcases hS with rfl | rfl
      · exact hint0.2.2.1.trans (layerRect_subset Q₀ ht j₀)
      · exact hint0.2.2.2.1.trans (layerRect_subset Q₀ ht j₀)
    exact (HP.config.probes_pairwise_disjoint hQ₀ hQ hne).mono hSQ₀ hBQ
  rcases hcase with rfl | ⟨j, hj, rfl | rfl⟩
  · -- Top layer `L_0(Q)`: use `HP.rootRight Q hQ`
    set L0 := layerRect Q ht ⟨0, by omega⟩
    have hrt := HP.rootRight_isRoot Q hQ
    have hrt_lt_R : HP.rootRight Q hQ < R.xMax :=
      H.scaledCopy_rootRight_lt_xMax (by omega) R hRsq hRsub hQ
    refine ⟨HP.rootRight Q hQ, hrt.1, hrt.2.1, fun S hS ↦ ?_⟩
    set box := Set.Icc L0.xMin (HP.rootRight Q hQ) ×ˢ Set.Icc L0.yMin L0.yMax
    have hbox_sub_L0 : box ⊆ L0.toSet := fun p hp ↦ by
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hp
      rw [Rect2D.mem_toSet_iff]
      exact ⟨hp.1.1, hp.1.2.trans hrt.2.1, hp.2.1, hp.2.2⟩
    have hbox_sub_Q : box ⊆ Q.toSet := hbox_sub_L0.trans (layerRect_subset Q ht _)
    have hbox_sub_R : box ⊆ R.toSet := fun p hp ↦ by
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hp
      rw [Rect2D.mem_toSet_iff]
      exact ⟨hQ_R_bounds.1.trans hp.1.1, hp.1.2.trans hrt_lt_R.le,
        hQ_R_bounds.2.1.trans ((layerRect_yMin_ge Q ht _).trans hp.2.1),
        (hp.2.2.trans (layerRect_yMax_le Q ht _)).trans hQ_R_bounds.2.2⟩
    rcases mem_layerStepSegments.mp hS with hSold | ⟨P₀, hP₀, hSP₀⟩
    · exact (hHprev_disj_R S hSold).mono_right hbox_sub_R
    · by_cases hPeq : P₀ = P
      · subst hPeq
        rcases hSP₀ with hSHP | ⟨Q₀, hQ₀, j₀, hj₀, hSdiag⟩
        · exact (hrt.2.2 S hSHP).mono_right
            (Set.prod_mono Set.Subset.rfl
              (Set.Icc_subset_Icc (layerRect_yMin_ge Q ht _) (layerRect_yMax_le Q ht _)))
        · by_cases hQeq : Q₀ = Q
          · subst hQeq
            have hd := diag_disjoint_layer_of_ne (ht := ht) (H := H) (hHne := hHne)
              (Hprev := Hprev) (hprevRoot := hprevRoot) (hP := hP) (hQ := hQ)
              (j₁ := ⟨0, by omega⟩) hj₀
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            rcases hSdiag with rfl | rfl
            · exact hd.1.mono_right hbox_sub_L0
            · exact hd.2.mono_right hbox_sub_L0
          · exact hbox_disj_other_Q hQ₀ hQeq hbox_sub_Q hj₀ hSdiag
      · exact hbox_disj_other hP₀ hPeq (hbox_sub_Q.trans hQsubP) hSP₀
  · -- `probe1` of layer `j`: use `G.root1`
    set G := layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj
    have hg := mkLayerGadget_probes_geom ht H hHne R hRsq hRsub Q hQ j hj
    have hc := mkLayerGadget_coords ht H hHne R hRsq hRsub Q hQ j hj
    have hcovHP : HP.PillarsCover := hHcov.scaledCopy R hRsq hRsub
    have hRx : R.xMax ≤ 1 := (Rect2D.bounds_of_subset_unitSquare hRsub).2.1
    have hrt_le : G.root1 ≤ G.probe1.xMax :=
      ((hg.2.2.2.2.2.2.2.1.trans
        (hc.2.2.2.2.2.2.2.2.2.1.trans hc.2.2.2.2.2.2.2.1)).le.trans hRx).trans hg.1.symm.le
    refine ⟨G.root1, hg.2.2.2.2.2.2.1, hrt_le, fun S hS ↦ ?_⟩
    set box := Set.Icc G.probe1.xMin G.root1 ×ˢ Set.Icc G.probe1.yMin G.probe1.yMax
    have hbox_sub_p1 : box ⊆ G.probe1.toSet := fun p hp ↦ by
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hp
      rw [Rect2D.mem_toSet_iff]
      exact ⟨hp.1.1, hp.1.2.trans hrt_le, hp.2.1, hp.2.2⟩
    have hbox_sub_L : box ⊆ (layerRect Q ht j).toSet :=
      hbox_sub_p1.trans hg.2.2.2.2.2.2.2.2.2.2.2.1
    have hbox_sub_Q : box ⊆ Q.toSet := hbox_sub_L.trans (layerRect_subset Q ht j)
    have hbox_sub_R : box ⊆ R.toSet := fun p hp ↦ by
      have hpQ := (Rect2D.mem_toSet_iff Q p).mp (hbox_sub_Q hp)
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hp
      rw [Rect2D.mem_toSet_iff]
      exact ⟨hQ_R_bounds.1.trans hpQ.1,
        (hp.1.2.trans (hg.2.2.2.2.2.2.2.1.trans
          (hc.2.2.2.2.2.2.2.2.2.1.trans hc.2.2.2.2.2.2.2.1)).le),
        hQ_R_bounds.2.1.trans hpQ.2.2.1, hpQ.2.2.2.trans hQ_R_bounds.2.2⟩
    rcases mem_layerStepSegments.mp hS with hSold | ⟨P₀, hP₀, hSP₀⟩
    · exact (hHprev_disj_R S hSold).mono_right hbox_sub_R
    · by_cases hPeq : P₀ = P
      · subst hPeq
        rcases hSP₀ with hSHP | ⟨Q₀, hQ₀, j₀, hj₀, hSdiag⟩
        · rw [Set.disjoint_left]
          intro p hpS hpbox
          have hpQ : p ∈ Q.toSet := hbox_sub_Q hpbox
          rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hpbox
          exact hcovHP.no_segment_between hQ (a := ⟨j.val, by omega⟩) (b := ⟨j.val + 1, by omega⟩)
            rfl hpQ (hg.2.2.2.2.2.1.trans_le hpbox.1.1)
            ((hpbox.1.2.trans_lt hg.2.2.2.2.2.2.2.1).trans hc.2.2.2.2.1) S hSHP hpS
        · by_cases hQeq : Q = Q₀
          · subst hQeq
            by_cases hjeq : j = j₀
            · subst hjeq
              rcases hSdiag with rfl | rfl
              · exact (mkLayerGadget_roots_disjoint_segs ht H hHne R hRsq hRsub Q hQ j hj).1
              · exact hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono_right hbox_sub_p1
            · have hd := diag_disjoint_layer_of_ne (ht := ht) (H := H) (hHne := hHne)
                (Hprev := Hprev) (hprevRoot := hprevRoot) (hP := hP) (hQ := hQ) hj₀ hjeq
              rcases hSdiag with rfl | rfl
              · exact hd.1.mono_right hbox_sub_L
              · exact hd.2.mono_right hbox_sub_L
          · exact hbox_disj_other_Q hQ₀ (Ne.symm hQeq) hbox_sub_Q hj₀ hSdiag
      · exact hbox_disj_other hP₀ hPeq (hbox_sub_Q.trans hQsubP) hSP₀
  · -- `probe2` of layer `j`: use `G.root2`
    set G := layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj
    have hg := mkLayerGadget_probes_geom ht H hHne R hRsq hRsub Q hQ j hj
    have hc := mkLayerGadget_coords ht H hHne R hRsq hRsub Q hQ j hj
    have hcovHP : HP.PillarsCover := hHcov.scaledCopy R hRsq hRsub
    have hRx : R.xMax ≤ 1 := (Rect2D.bounds_of_subset_unitSquare hRsub).2.1
    have hrt_le : G.root2 ≤ G.probe2.xMax :=
      ((hg.2.2.2.2.2.2.2.2.2.2.1.trans hc.2.2.2.2.2.2.2.1).le.trans hRx).trans hg.2.1.symm.le
    refine ⟨G.root2, hg.2.2.2.2.2.2.2.2.2.1, hrt_le, fun S hS ↦ ?_⟩
    set box := Set.Icc G.probe2.xMin G.root2 ×ˢ Set.Icc G.probe2.yMin G.probe2.yMax
    have hbox_sub_p2 : box ⊆ G.probe2.toSet := fun p hp ↦ by
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hp
      rw [Rect2D.mem_toSet_iff]
      exact ⟨hp.1.1, hp.1.2.trans hrt_le, hp.2.1, hp.2.2⟩
    have hbox_sub_L : box ⊆ (layerRect Q ht j).toSet :=
      hbox_sub_p2.trans hg.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hbox_sub_Q : box ⊆ Q.toSet := hbox_sub_L.trans (layerRect_subset Q ht j)
    have hbox_sub_R : box ⊆ R.toSet := fun p hp ↦ by
      have hpQ := (Rect2D.mem_toSet_iff Q p).mp (hbox_sub_Q hp)
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hp
      rw [Rect2D.mem_toSet_iff]
      exact ⟨hQ_R_bounds.1.trans hpQ.1,
        (hp.1.2.trans (hg.2.2.2.2.2.2.2.2.2.2.1.trans hc.2.2.2.2.2.2.2.1).le),
        hQ_R_bounds.2.1.trans hpQ.2.2.1, hpQ.2.2.2.trans hQ_R_bounds.2.2⟩
    rcases mem_layerStepSegments.mp hS with hSold | ⟨P₀, hP₀, hSP₀⟩
    · exact (hHprev_disj_R S hSold).mono_right hbox_sub_R
    · by_cases hPeq : P₀ = P
      · subst hPeq
        rcases hSP₀ with hSHP | ⟨Q₀, hQ₀, j₀, hj₀, hSdiag⟩
        · rw [Set.disjoint_left]
          intro p hpS hpbox
          have hpQ : p ∈ Q.toSet := hbox_sub_Q hpbox
          rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hpbox
          exact hcovHP.no_segment_between hQ (a := ⟨j.val - 1, by omega⟩) (b := ⟨j.val, by omega⟩)
            (by dsimp; omega) hpQ (hg.2.2.2.2.2.2.2.2.1.trans_le hpbox.1.1)
            ((hpbox.1.2.trans_lt hg.2.2.2.2.2.2.2.2.2.2.1).trans hc.2.2.2.2.2.2.1) S hSHP hpS
        · by_cases hQeq : Q = Q₀
          · subst hQeq
            by_cases hjeq : j = j₀
            · subst hjeq
              rcases hSdiag with rfl | rfl
              · exact hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.mono_right hbox_sub_p2
              · exact (mkLayerGadget_roots_disjoint_segs ht H hHne R hRsq hRsub Q hQ j hj).2
            · have hd := diag_disjoint_layer_of_ne (ht := ht) (H := H) (hHne := hHne)
                (Hprev := Hprev) (hprevRoot := hprevRoot) (hP := hP) (hQ := hQ) hj₀ hjeq
              rcases hSdiag with rfl | rfl
              · exact hd.1.mono_right hbox_sub_L
              · exact hd.2.mono_right hbox_sub_L
          · exact hbox_disj_other_Q hQ₀ (Ne.symm hQeq) hbox_sub_Q hj₀ hSdiag
      · exact hbox_disj_other hP₀ hPeq (hbox_sub_Q.trans hQsubP) hSP₀

private lemma isClique3_of_adj {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    G.IsClique ({a, b, c} : Set V) := by
  intro u hu v hv huv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact (huv rfl).elim
  · exact hab
  · exact hac
  · exact hab.symm
  · exact (huv rfl).elim
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact (huv rfl).elim

lemma layerStepConfig_cliqueFree_three {t : ℕ} (ht : 1 ≤ t)
    (H : PillaredConfig (4 * t + 1)) (hHcov : H.PillarsCover) (hHne : H.config.probes.Nonempty)
    (Hprev : SegmentConfig) (hprevRoot : ∀ P ∈ Hprev.probes, HasRoot Hprev.segments P)
    (hHcf : H.config.graph.CliqueFree 3) (hPcf : Hprev.graph.CliqueFree 3) :
    (layerStepConfig ht H hHcov hHne Hprev hprevRoot).graph.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hcl := hs.isClique
  have ha_m : a ∈ ({a, b, c} : Finset _) := by simp
  have hb_m : b ∈ ({a, b, c} : Finset _) := by simp
  have hc_m : c ∈ ({a, b, c} : Finset _) := by simp
  have hadj_ab : (a.1.toSet ∩ b.1.toSet).Nonempty :=
    (segmentIntersectionGraph_adj.mp (hcl ha_m hb_m hab)).2
  have hadj_ac : (a.1.toSet ∩ c.1.toSet).Nonempty :=
    (segmentIntersectionGraph_adj.mp (hcl ha_m hc_m hac)).2
  have hadj_bc : (b.1.toSet ∩ c.1.toSet).Nonempty :=
    (segmentIntersectionGraph_adj.mp (hcl hb_m hc_m hbc)).2
  have contra_in_sub : ∀ {Csub : SegmentConfig} (hcf : Csub.graph.CliqueFree 3)
      (ha : a.1 ∈ Csub.segments) (hb : b.1 ∈ Csub.segments) (hc : c.1 ∈ Csub.segments),
      False := by
    intro Csub hcf ha hb hc
    let a' : Csub.segments := ⟨a.1, ha⟩
    let b' : Csub.segments := ⟨b.1, hb⟩
    let c' : Csub.segments := ⟨c.1, hc⟩
    have hab' : a' ≠ b' := fun h ↦ hab (Subtype.ext (congrArg Subtype.val h : a'.1 = b'.1))
    have hac' : a' ≠ c' := fun h ↦ hac (Subtype.ext (congrArg Subtype.val h : a'.1 = c'.1))
    have hbc' : b' ≠ c' := fun h ↦ hbc (Subtype.ext (congrArg Subtype.val h : b'.1 = c'.1))
    refine hcf {a', b', c'} ⟨?_, Finset.card_eq_three.mpr ⟨a', b', c', hab', hac', hbc', rfl⟩⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      isClique3_of_adj (G := Csub.graph)
        (by change _ ≠ _ ∧ _; exact ⟨hab', hadj_ab⟩)
        (by change _ ≠ _ ∧ _; exact ⟨hac', hadj_ac⟩)
        (by change _ ≠ _ ∧ _; exact ⟨hbc', hadj_bc⟩)
  -- Helper: any diagonal segment cannot lie in a triangle with two intersecting neighbors.
  have diag_no_tri : ∀ {P : Rect2D} (hP : P ∈ Hprev.probes)
      {Q : Rect2D} (hQ : Q ∈ (layerStepBranch H Hprev hprevRoot P hP).config.probes)
      {j : Fin (4 * t)} (hj : 1 ≤ j.val)
      {u v w : (layerStepConfig ht H hHcov hHne Hprev hprevRoot).segments},
      (u.1 = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj).seg1 ∨
       u.1 = (layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj).seg2) →
      u ≠ v → u ≠ w → v ≠ w →
      (u.1.toSet ∩ v.1.toSet).Nonempty →
      (u.1.toSet ∩ w.1.toSet).Nonempty →
      (v.1.toSet ∩ w.1.toSet).Nonempty → False := by
    intro P hP Q hQ j hj u v w hu huv huw hvw h_uv h_uw h_vw
    set HP := layerStepBranch H Hprev hprevRoot P hP
    set R := layerStepSquare Hprev hprevRoot P hP
    have hRsq := layerStepSquare_isSquare Hprev hprevRoot P hP
    have hRsub := layerStepSquare_subset_unitSquare Hprev hprevRoot P hP
    set G := layerStepGadget ht H hHne Hprev hprevRoot P hP Q hQ j hj
    have hint := mkLayerGadget_segs_interior ht H hHne R hRsq hRsub Q hQ j hj
    have huL : u.1.toSet ⊆ (layerRect Q ht j).toSet := by
      rcases hu with h | h <;> rw [h]
      · exact hint.2.2.1
      · exact hint.2.2.2.1
    have huQ : u.1.toSet ⊆ Q.toSet := huL.trans (layerRect_subset Q ht j)
    have huR : u.1.toSet ⊆ R.toSet := by
      rcases hu with h | h <;> rw [h]
      · exact hint.2.2.2.2.1
      · exact hint.2.2.2.2.2
    have hnb : ∀ {x : (layerStepConfig ht H hHcov hHne Hprev hprevRoot).segments},
        u ≠ x → (u.1.toSet ∩ x.1.toSet).Nonempty →
        x.1 ∈ HP.config.segments ∨
          (u.1 = G.seg1 ∧ x.1 = G.seg2) ∨ (u.1 = G.seg2 ∧ x.1 = G.seg1) := by
      intro x hux ⟨p, hpu, hpx⟩
      rcases mem_layerStepSegments.mp x.2 with hxold | ⟨P₀, hP₀, hxP₀⟩
      · exfalso
        exact Set.disjoint_left.mp
          (((baseRootCut_spec Hprev hprevRoot P hP).2.2.2.2 x.1 hxold).mono_right
            (layerStepSquare_subset_root Hprev hprevRoot P hP)) hpx (huR hpu)
      · have hPeq : P₀ = P := by
          by_contra hne
          have hpP₀ : p ∈ P₀.toSet :=
            (layerStepSquare_subset_probe Hprev hprevRoot P₀ hP₀) (branch_seg_subset_R hxP₀ hpx)
          have hpP : p ∈ P.toSet := (layerStepSquare_subset_probe Hprev hprevRoot P hP) (huR hpu)
          exact Set.disjoint_left.mp (Hprev.probes_pairwise_disjoint hP₀ hP hne) hpP₀ hpP
        subst hPeq
        rcases hxP₀ with hxHP | ⟨Q₀, hQ₀, j₀, hj₀, hxdiag⟩
        · exact Or.inl hxHP
        · have hQeq : Q₀ = Q := by
            by_contra hne
            have hint0 := mkLayerGadget_segs_interior ht H hHne R hRsq hRsub Q₀ hQ₀ j₀ hj₀
            have hpQ₀ : p ∈ Q₀.toSet := by
              rcases hxdiag with h | h <;> rw [h] at hpx
              · exact layerRect_subset Q₀ ht j₀ (hint0.2.2.1 hpx)
              · exact layerRect_subset Q₀ ht j₀ (hint0.2.2.2.1 hpx)
            exact Set.disjoint_left.mp (HP.config.probes_pairwise_disjoint hQ₀ hQ hne)
              hpQ₀ (huQ hpu)
          subst hQeq
          have hjeq : j = j₀ := by
            by_contra hne
            have hd := diag_disjoint_layer_of_ne (ht := ht) (H := H) (hHne := hHne)
              (Hprev := Hprev) (hprevRoot := hprevRoot) (hP := hP) (hQ := hQ) hj₀ hne
            rcases hxdiag with h | h <;> rw [h] at hpx
            · exact Set.disjoint_left.mp hd.1 hpx (huL hpu)
            · exact Set.disjoint_left.mp hd.2 hpx (huL hpu)
          subst hjeq
          rcases hu with hu1 | hu2 <;> rcases hxdiag with hx1 | hx2
          · exact (hux (Subtype.ext (hu1.trans hx1.symm))).elim
          · exact Or.inr (Or.inl ⟨hu1, hx2⟩)
          · exact Or.inr (Or.inr ⟨hu2, hx1⟩)
          · exact (hux (Subtype.ext (hu2.trans hx2.symm))).elim
    have hnot_both_seg : ∀ {S : PlaneSegment}, S ∈ HP.config.segments →
        (S.toSet ∩ G.seg1.toSet).Nonempty → (S.toSet ∩ G.seg2.toSet).Nonempty → False := by
      intro S hS h1 ⟨p, hpS, hp2⟩
      obtain ⟨m, hjm, hm⟩ :=
        (mkLayerGadget_pillar_of_inter_seg ht hHcov hHne R hRsq hRsub Q hQ j hj).1 S hS h1
      have hm2 :=
        (mkLayerGadget_pillar_of_inter_seg ht hHcov hHne R hRsq hRsub Q hQ j hj).2
          S hS ⟨p, hpS, hp2⟩
      have hpQ : p ∈ Q.toSet := layerRect_subset Q ht j (hint.2.2.2.1 hp2)
      have hne_m : m ≠ ⟨j.val, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      exact Set.disjoint_left.mp (HP.pillars_disjoint hQ hne_m) (hm ⟨hpS, hpQ⟩) (hm2 ⟨hpS, hpQ⟩)
    rcases hnb huv h_uv with hvHP | ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩ <;>
      rcases hnb huw h_uw with hwHP | ⟨hu1', hw2⟩ | ⟨hu2', hw1⟩
    · obtain ⟨pv, hpuv, hpv⟩ := h_uv
      obtain ⟨pw, hpuw, hpw⟩ := h_uw
      have hdisj := (HP.config.probes_isProbe Q hQ).2.2
        (mem_hittingSegments.mpr ⟨hvHP, ⟨pv, hpv, huQ hpuv⟩⟩)
        (mem_hittingSegments.mpr ⟨hwHP, ⟨pw, hpw, huQ hpuw⟩⟩)
        (fun h ↦ hvw (Subtype.ext h))
      exact Set.not_disjoint_iff.mpr h_vw hdisj
    · exact hnot_both_seg hvHP (Set.inter_comm _ _ ▸ (hu1' ▸ h_uv)) (hw2 ▸ h_vw)
    · exact hnot_both_seg hvHP (hw1 ▸ h_vw) (Set.inter_comm _ _ ▸ (hu2' ▸ h_uv))
    · exact hnot_both_seg hwHP (Set.inter_comm _ _ ▸ (hu1 ▸ h_uw))
        (Set.inter_comm _ _ ▸ (hv2 ▸ h_vw))
    · exact hvw (Subtype.ext (hv2.trans hw2.symm))
    · exact (mkLayerGadget_segs_ne_and_inter ht H hHne R
        (layerStepSquare_isSquare Hprev hprevRoot P hP)
        (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP) Q hQ j hj).1
        (hu1.symm.trans hu2')
    · exact hnot_both_seg hwHP (Set.inter_comm _ _ ▸ (hv1 ▸ h_vw))
        (Set.inter_comm _ _ ▸ (hu2 ▸ h_uw))
    · exact (mkLayerGadget_segs_ne_and_inter ht H hHne R
        (layerStepSquare_isSquare Hprev hprevRoot P hP)
        (layerStepSquare_subset_unitSquare Hprev hprevRoot P hP) Q hQ j hj).1
        (hu1'.symm.trans hu2)
    · exact hvw (Subtype.ext (hv1.trans hw1.symm))
  -- Now classify the three vertices `a, b, c`.
  rcases mem_layerStepSegments.mp a.2 with ha_old | ⟨Pa, hPa, ha_HP | ⟨Qa, hQa, ja, hja, ha_d⟩⟩
  · -- `a ∈ Hprev`: all neighbors must lie in `Hprev`.
    have hnb_old : ∀ {x : (layerStepConfig ht H hHcov hHne Hprev hprevRoot).segments},
        (a.1.toSet ∩ x.1.toSet).Nonempty → x.1 ∈ Hprev.segments := by
      intro x ⟨p, hpa, hpx⟩
      rcases mem_layerStepSegments.mp x.2 with hxold | ⟨P₀, hP₀, hxP₀⟩
      · exact hxold
      · exfalso
        exact Set.disjoint_left.mp
          (((baseRootCut_spec Hprev hprevRoot P₀ hP₀).2.2.2.2 a.1 ha_old).mono_right
            (layerStepSquare_subset_root Hprev hprevRoot P₀ hP₀))
          hpa (branch_seg_subset_R hxP₀ hpx)
    exact contra_in_sub hPcf ha_old (hnb_old hadj_ab) (hnb_old hadj_ac)
  · -- `a ∈ HP`: check `b` and `c`.
    have hRa_sq := layerStepSquare_isSquare Hprev hprevRoot Pa hPa
    have hRa_sub := layerStepSquare_subset_unitSquare Hprev hprevRoot Pa hPa
    rcases mem_layerStepSegments.mp b.2 with hb_old | ⟨Pb, hPb, hb_HP | ⟨Qb, hQb, jb, hjb, hb_d⟩⟩
    · obtain ⟨p, hpa, hpb⟩ := hadj_ab
      exact Set.disjoint_left.mp
        (((baseRootCut_spec Hprev hprevRoot Pa hPa).2.2.2.2 b.1 hb_old).mono_right
          (layerStepSquare_subset_root Hprev hprevRoot Pa hPa))
        hpb (H.config.scaledCopy_segments_subset_R _ hRa_sq hRa_sub a.1 ha_HP hpa)
    · have hPab : Pa = Pb := by
        by_contra hne
        obtain ⟨p, hpa, hpb⟩ := hadj_ab
        exact Set.disjoint_left.mp (Hprev.probes_pairwise_disjoint hPa hPb hne)
          ((layerStepSquare_subset_probe Hprev hprevRoot Pa hPa)
            (H.config.scaledCopy_segments_subset_R _ hRa_sq hRa_sub a.1 ha_HP hpa))
          ((layerStepSquare_subset_probe Hprev hprevRoot Pb hPb)
            (H.config.scaledCopy_segments_subset_R _
              (layerStepSquare_isSquare Hprev hprevRoot Pb hPb)
              (layerStepSquare_subset_unitSquare Hprev hprevRoot Pb hPb) b.1 hb_HP hpb))
      subst hPab
      rcases mem_layerStepSegments.mp c.2 with hc_old | ⟨Pc, hPc, hc_HP | ⟨Qc, hQc, jc, hjc, hc_d⟩⟩
      · obtain ⟨p, hpa, hpc⟩ := hadj_ac
        exact Set.disjoint_left.mp
          (((baseRootCut_spec Hprev hprevRoot Pa hPa).2.2.2.2 c.1 hc_old).mono_right
            (layerStepSquare_subset_root Hprev hprevRoot Pa hPa))
          hpc (H.config.scaledCopy_segments_subset_R _ hRa_sq hRa_sub a.1 ha_HP hpa)
      · have hPac : Pa = Pc := by
          by_contra hne
          obtain ⟨p, hpa, hpc⟩ := hadj_ac
          exact Set.disjoint_left.mp (Hprev.probes_pairwise_disjoint hPa hPc hne)
            ((layerStepSquare_subset_probe Hprev hprevRoot Pa hPa)
              (H.config.scaledCopy_segments_subset_R _ hRa_sq hRa_sub a.1 ha_HP hpa))
            ((layerStepSquare_subset_probe Hprev hprevRoot Pc hPc)
              (H.config.scaledCopy_segments_subset_R _
                (layerStepSquare_isSquare Hprev hprevRoot Pc hPc)
                (layerStepSquare_subset_unitSquare Hprev hprevRoot Pc hPc) c.1 hc_HP hpc))
        subst hPac
        exact contra_in_sub (H.config.scaledCopy_cliqueFree_three _ hRa_sq hRa_sub hHcf)
          ha_HP hb_HP hc_HP
      · exact diag_no_tri hPc hQc hjc hc_d hac.symm hbc.symm hab
          (Set.inter_comm _ _ ▸ hadj_ac) (Set.inter_comm _ _ ▸ hadj_bc) hadj_ab
    · exact diag_no_tri hPb hQb hjb hb_d hab.symm hbc hac
        (Set.inter_comm _ _ ▸ hadj_ab) hadj_bc hadj_ac
  · exact diag_no_tri hPa hQa hja ha_d hab hac hbc hadj_ab hadj_ac hadj_bc

end LayerStep

end Papers.arxiv_2309_06072
