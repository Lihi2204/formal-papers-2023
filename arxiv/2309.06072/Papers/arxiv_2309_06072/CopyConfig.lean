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

public import Papers.arxiv_2309_06072.Defs

import Mathlib.Tactic.Linarith

/-!
# Copying Configurations and the Pillar Lemma

This module formalizes the configuration-copying operation $\mathcal{C}^{(k)}$, the ordered
pillar decomposition $I_0^P, \dots, I_{k-1}^P$ inside each probe $P$ to the right of a root, the
transport of pillared configurations under positive homotheties, and the pillar colouring lower
bound.

## Main declarations

* `Papers.arxiv_2309_06072.squareInStrip`: deterministic construction of a square strictly inside
  the
  horizontal open interior `(a, b) × [yMin, yMax]` of a rectangular strip.
* `Papers.arxiv_2309_06072.PillaredConfig`: a segment configuration equipped at every probe `P`
  with a root
  cutoff `rootRight` and `k` disjoint vertical-height pillars ordered strictly from right (`0`) to
  left (`k - 1`) to the right of `rootRight`.
* `Papers.arxiv_2309_06072.PillaredConfig.scaledCopy`: transport of a pillared configuration under
  a square
  homothety `SegmentConfig.scaledCopy`.
* `Papers.arxiv_2309_06072.SegmentConfig.copyPillared` and
  `Papers.arxiv_2309_06072.SegmentConfig.copyConfig`: inductive
  construction of $\mathcal{C}^{(k)}$ together with its canonical pillars
  `SegmentConfig.copyPillars`, preserving triangle-freeness, slope bounds, probe nonemptiness,
  and existence of roots.
* `Papers.arxiv_2309_06072.SegmentConfig.exists_probe_forall_pillar_card_colorsOn_ge`: every
  $t$-fold
  colouring of $\mathcal{C}^{(k)}$ admits a probe whose $k$ pillars each receive at least `s`
  colours, assuming every $t$-fold colouring of $\mathcal{C}$ uses at least `s` colours on some
  probe.

## Source correspondence

Formalizes Section 2.4 ( and ) of Duraj, Kang,
La, Narboni, Pokrývka, Rambaud, and Reinald, *The $\chi$-binding function of $d$-directional
segment graphs* (`arXiv:2309.06072`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06072

open SimpleGraph

/-! ### Square-in-strip construction -/

section SquareInStrip

/-- A square strictly inside `(a, b) × [yMin, yMax]` with bottom edge along `y = yMin`. -/
noncomputable def squareInStrip (a b yMin yMax : ℝ) (hab : a < b) (hy : yMin < yMax) : Rect2D :=
  let s := min ((b - a) / 3) ((yMax - yMin) / 2)
  have hs : 0 < s := lt_min (by linarith) (by linarith)
  { xMin := a + s
    xMax := a + 2 * s
    yMin := yMin
    yMax := yMin + s
    hx := by linarith
    hy := by linarith }

@[simp]
lemma squareInStrip_yMin (a b yMin yMax : ℝ) (hab : a < b) (hy : yMin < yMax) :
    (squareInStrip a b yMin yMax hab hy).yMin = yMin := rfl

lemma squareInStrip_isSquare (a b yMin yMax : ℝ) (hab : a < b) (hy : yMin < yMax) :
    (squareInStrip a b yMin yMax hab hy).IsSquare :=
  show (squareInStrip a b yMin yMax hab hy).xMax - (squareInStrip a b yMin yMax hab hy).xMin =
      (squareInStrip a b yMin yMax hab hy).yMax - (squareInStrip a b yMin yMax hab hy).yMin by
    dsimp [squareInStrip]
    ring

lemma lt_squareInStrip_xMin (a b yMin yMax : ℝ) (hab : a < b) (hy : yMin < yMax) :
    a < (squareInStrip a b yMin yMax hab hy).xMin := by
  dsimp [squareInStrip]
  have hs : 0 < min ((b - a) / 3) ((yMax - yMin) / 2) := lt_min (by linarith) (by linarith)
  linarith

lemma squareInStrip_xMax_lt (a b yMin yMax : ℝ) (hab : a < b) (hy : yMin < yMax) :
    (squareInStrip a b yMin yMax hab hy).xMax < b := by
  dsimp [squareInStrip]
  have hs : min ((b - a) / 3) ((yMax - yMin) / 2) ≤ (b - a) / 3 := min_le_left _ _
  linarith

lemma squareInStrip_yMax_le (a b yMin yMax : ℝ) (hab : a < b) (hy : yMin < yMax) :
    (squareInStrip a b yMin yMax hab hy).yMax ≤ yMax := by
  dsimp [squareInStrip]
  have hs : min ((b - a) / 3) ((yMax - yMin) / 2) ≤ (yMax - yMin) / 2 := min_le_right _ _
  linarith

lemma squareInStrip_subset (a b yMin yMax : ℝ) (hab : a < b) (hy : yMin < yMax) :
    (squareInStrip a b yMin yMax hab hy).toSet ⊆ Set.Icc a b ×ˢ Set.Icc yMin yMax := by
  intro p hp
  rw [Rect2D.mem_toSet_iff] at hp
  have h1 := lt_squareInStrip_xMin a b yMin yMax hab hy
  have h2 := squareInStrip_xMax_lt a b yMin yMax hab hy
  have h3 := squareInStrip_yMax_le a b yMin yMax hab hy
  rw [squareInStrip_yMin] at hp
  exact ⟨⟨by linarith [hp.1], by linarith [hp.2.1]⟩, ⟨hp.2.2.1, by linarith [hp.2.2.2]⟩⟩

lemma squareInStrip_subset_of_rect {P : Rect2D} {r : ℝ} (hxr : P.xMin < r) (hrx : r ≤ P.xMax) :
    (squareInStrip P.xMin r P.yMin P.yMax hxr P.hy).toSet ⊆ P.toSet := by
  intro p hp
  have hsub := squareInStrip_subset P.xMin r P.yMin P.yMax hxr P.hy hp
  rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hsub
  rw [Rect2D.mem_toSet_iff]
  exact ⟨hsub.1.1, hsub.1.2.trans hrx, hsub.2.1, hsub.2.2⟩

end SquareInStrip

/-! ### Pillared configurations and scaled transport -/

section PillaredConfig

/-- A segment configuration equipped at every probe `P` with a root cutoff `rootRight P hP` and
`k` pillars `pillars P hP 0, ..., pillars P hP (k - 1)` of the same vertical span as `P`, ordered
strictly from right (`0`) to left (`k - 1`) to the right of `rootRight P hP`. -/
structure PillaredConfig (k : ℕ) where
  /-- The underlying segment configuration. -/
  config : SegmentConfig
  /-- Right endpoint `r` of a root `[P.xMin, r] × [P.yMin, P.yMax]` of `P`. -/
  rootRight : ∀ P ∈ config.probes, ℝ
  /-- The `k` ordered pillars of `P`, indexed from right (`0`) to left (`k - 1`). -/
  pillars : ∀ P ∈ config.probes, Fin k → Rect2D
  /-- The root cutoff lies strictly to the right of `P.xMin`. -/
  rootRight_gt_xMin : ∀ P (hP : P ∈ config.probes), P.xMin < rootRight P hP
  /-- The sub-rectangle `[P.xMin, rootRight P hP] × [P.yMin, P.yMax]` is a root of `P`. -/
  rootRight_isRoot : ∀ P (hP : P ∈ config.probes), IsRoot config.segments P (rootRight P hP)
  /-- Every pillar shares the bottom coordinate of `P`. -/
  pillars_yMin : ∀ P (hP : P ∈ config.probes) (j : Fin k), (pillars P hP j).yMin = P.yMin
  /-- Every pillar shares the top coordinate of `P`. -/
  pillars_yMax : ∀ P (hP : P ∈ config.probes) (j : Fin k), (pillars P hP j).yMax = P.yMax
  /-- Every pillar lies strictly to the right of `rootRight P hP`. -/
  rootRight_lt_pillars_xMin : ∀ P (hP : P ∈ config.probes) (j : Fin k),
    rootRight P hP < (pillars P hP j).xMin
  /-- Every pillar lies inside `x ≤ 1`. -/
  pillars_xMax_le : ∀ P (hP : P ∈ config.probes) (j : Fin k), (pillars P hP j).xMax ≤ 1
  /-- Pillars are strictly ordered from right (`0`) to left (`k - 1`) with positive gaps. -/
  pillars_strict_order : ∀ P (hP : P ∈ config.probes) ⦃a b : Fin k⦄,
    a < b → (pillars P hP b).xMax < (pillars P hP a).xMin
  /-- Every segment meeting a pillar crosses that pillar vertically. -/
  pillars_crossVertically : ∀ P (hP : P ∈ config.probes) (j : Fin k) S,
    S ∈ hittingSegments config.segments (pillars P hP j) →
      S.CrossesVertically (pillars P hP j)

lemma PillaredConfig.pillars_subset_probe {k : ℕ} (Pcfg : PillaredConfig k)
    {P : Rect2D} (hP : P ∈ Pcfg.config.probes) (j : Fin k) :
    (Pcfg.pillars P hP j).toSet ⊆ P.toSet := by
  intro p hp
  rw [Rect2D.mem_toSet_iff] at hp ⊢
  have hx0 : P.xMin < (Pcfg.pillars P hP j).xMin :=
    (Pcfg.rootRight_gt_xMin P hP).trans (Pcfg.rootRight_lt_pillars_xMin P hP j)
  have hx1 : (Pcfg.pillars P hP j).xMax ≤ P.xMax :=
    (Pcfg.pillars_xMax_le P hP j).trans (Pcfg.config.probes_isProbe P hP).1.ge
  rw [Pcfg.pillars_yMin P hP j, Pcfg.pillars_yMax P hP j] at hp
  exact ⟨hx0.le.trans hp.1, hp.2.1.trans hx1, hp.2.2.1, hp.2.2.2⟩

lemma PillaredConfig.pillars_disjoint {k : ℕ} (Pcfg : PillaredConfig k)
    {P : Rect2D} (hP : P ∈ Pcfg.config.probes) {a b : Fin k} (hab : a ≠ b) :
    Disjoint (Pcfg.pillars P hP a).toSet (Pcfg.pillars P hP b).toSet := by
  rw [Set.disjoint_left]
  intro p hpa hpb
  rw [Rect2D.mem_toSet_iff] at hpa hpb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have := Pcfg.pillars_strict_order P hP hlt
    linarith [hpa.1, hpb.2.1]
  · have := Pcfg.pillars_strict_order P hP hgt
    linarith [hpb.1, hpa.2.1]

lemma PillaredConfig.root_disjoint_pillar {k : ℕ} (Pcfg : PillaredConfig k)
    {P : Rect2D} (hP : P ∈ Pcfg.config.probes) (j : Fin k) :
    Disjoint (Set.Icc P.xMin (Pcfg.rootRight P hP) ×ˢ Set.Icc P.yMin P.yMax)
      (Pcfg.pillars P hP j).toSet := by
  rw [Set.disjoint_left]
  intro p hpr hpi
  rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hpr
  rw [Rect2D.mem_toSet_iff] at hpi
  have := Pcfg.rootRight_lt_pillars_xMin P hP j
  linarith [hpr.1.2, hpi.1]

lemma PillaredConfig.rootRight_le_one {k : ℕ} (Pcfg : PillaredConfig k)
    {P : Rect2D} (hP : P ∈ Pcfg.config.probes) :
    Pcfg.rootRight P hP ≤ 1 :=
  (Pcfg.rootRight_isRoot P hP).2.1.trans (Pcfg.config.probes_isProbe P hP).1.le

private lemma disjoint_yIcc_of_probes_disjoint {P₁ P₂ : Rect2D}
    (h1 : P₁.xMax = 1) (h2 : P₂.xMax = 1) (hd : Disjoint P₁.toSet P₂.toSet) :
    Disjoint (Set.Icc P₁.yMin P₁.yMax) (Set.Icc P₂.yMin P₂.yMax) := by
  rw [Set.disjoint_left] at hd ⊢
  intro y hy1 hy2
  exact hd ((Rect2D.mem_toSet_iff P₁ (1, y)).mpr ⟨h1 ▸ P₁.hx.le, h1.ge, hy1.1, hy1.2⟩)
    ((Rect2D.mem_toSet_iff P₂ (1, y)).mpr ⟨h2 ▸ P₂.hx.le, h2.ge, hy2.1, hy2.2⟩)

private lemma scaledCopy_probe_eq_of_rightExtension_eq {C : SegmentConfig} {R : Rect2D}
    {Q₁ Q₂ : Rect2D} (hQ₁ : Q₁ ∈ C.probes) (hQ₂ : Q₂ ∈ C.probes)
    {hle₁ : (R.scaleRect Q₁).xMax ≤ 1} {hle₂ : (R.scaleRect Q₂).xMax ≤ 1}
    (heq : (R.scaleRect Q₁).rightExtension hle₁ = (R.scaleRect Q₂).rightExtension hle₂) :
    Q₁ = Q₂ := by
  by_contra hne
  have hdy := disjoint_yIcc_of_probes_disjoint (C.probes_isProbe Q₁ hQ₁).1
    (C.probes_isProbe Q₂ hQ₂).1 (C.probes_pairwise_disjoint hQ₁ hQ₂ hne)
  have hymin : ((R.scaleRect Q₁).rightExtension hle₁).yMin =
      ((R.scaleRect Q₂).rightExtension hle₂).yMin := congrArg Rect2D.yMin heq
  simp only [Rect2D.rightExtension_yMin, Rect2D.scaleRect_yMin] at hymin
  have hq : Q₁.yMin = Q₂.yMin :=
    mul_left_cancel₀ R.height_pos.ne' (add_left_cancel hymin)
  exact Set.disjoint_left.mp hdy ⟨le_rfl, Q₁.hy.le⟩ ⟨hq ▸ le_rfl, hq ▸ Q₂.hy.le⟩

/-- Canonical preimage probe in `C.probes` of a probe in `(C.scaledCopy R hRsq hRsub).probes`. -/
noncomputable def scaledPreimageProbe {C : SegmentConfig} {R : Rect2D}
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (P' : Rect2D) (hP' : P' ∈ (C.scaledCopy R hRsq hRsub).probes) :
    {Q : Rect2D // Q ∈ C.probes} :=
  let h := SegmentConfig.mem_scaledCopy_probes.mp hP'
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

lemma scaledPreimageProbe_spec {C : SegmentConfig} {R : Rect2D}
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (P' : Rect2D) (hP' : P' ∈ (C.scaledCopy R hRsq hRsub).probes) :
    ∃ hle : (R.scaleRect (scaledPreimageProbe hRsq hRsub P' hP').1).xMax ≤ 1,
      (R.scaleRect (scaledPreimageProbe hRsq hRsub P' hP').1).rightExtension hle = P' :=
  (Classical.choose_spec (SegmentConfig.mem_scaledCopy_probes.mp hP')).2

lemma scaledPreimageProbe_eq {C : SegmentConfig} {R : Rect2D}
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    {Q : Rect2D} (hQ : Q ∈ C.probes) {hle : (R.scaleRect Q).xMax ≤ 1}
    {P' : Rect2D} (hP' : P' ∈ (C.scaledCopy R hRsq hRsub).probes)
    (heq : (R.scaleRect Q).rightExtension hle = P') :
    (scaledPreimageProbe hRsq hRsub P' hP').1 = Q := by
  obtain ⟨hle', heq'⟩ := scaledPreimageProbe_spec hRsq hRsub P' hP'
  exact scaledCopy_probe_eq_of_rightExtension_eq (scaledPreimageProbe hRsq hRsub P' hP').2 hQ
    (heq'.trans heq.symm)

/-- Transport a pillared configuration under a square homothety `SegmentConfig.scaledCopy`. -/
noncomputable def PillaredConfig.scaledCopy {k : ℕ} (Pcfg : PillaredConfig k) (R : Rect2D)
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet) : PillaredConfig k where
  config := Pcfg.config.scaledCopy R hRsq hRsub
  rootRight Q' hQ' :=
    let Q := scaledPreimageProbe hRsq hRsub Q' hQ'
    R.xMin + R.width * Pcfg.rootRight Q.1 Q.2
  pillars Q' hQ' j :=
    let Q := scaledPreimageProbe hRsq hRsub Q' hQ'
    R.scaleRect (Pcfg.pillars Q.1 Q.2 j)
  rootRight_gt_xMin Q' hQ' := by
    obtain ⟨hle, heq⟩ := scaledPreimageProbe_spec hRsq hRsub Q' hQ'
    have hlt := Pcfg.rootRight_gt_xMin (scaledPreimageProbe hRsq hRsub Q' hQ').1
      (scaledPreimageProbe hRsq hRsub Q' hQ').2
    have hxmin : Q'.xMin = R.xMin + R.width * (scaledPreimageProbe hRsq hRsub Q' hQ').1.xMin :=
      (congrArg Rect2D.xMin heq).symm.trans (Rect2D.rightExtension_xMin _ _)
    rw [hxmin]
    have hw := R.width_pos
    nlinarith
  rootRight_isRoot Q' hQ' := by
    obtain ⟨hle, heq⟩ := scaledPreimageProbe_spec hRsq hRsub Q' hQ'
    set Q := (scaledPreimageProbe hRsq hRsub Q' hQ').1
    set hQ := (scaledPreimageProbe hRsq hRsub Q' hQ').2
    set rQ := Pcfg.rootRight Q hQ
    have hr_root := Pcfg.rootRight_isRoot Q hQ
    have hr_lt := hr_root.1
    have hQx : Q.xMax = 1 := (Pcfg.config.probes_isProbe Q hQ).1
    have hrx : rQ ≤ 1 := hr_root.2.1.trans hQx.le
    have hqxmin : Q'.xMin = R.xMin + R.width * Q.xMin :=
      (congrArg Rect2D.xMin heq).symm.trans (Rect2D.rightExtension_xMin _ _)
    have hqymin : Q'.yMin = R.yMin + R.height * Q.yMin :=
      (congrArg Rect2D.yMin heq).symm.trans (Rect2D.rightExtension_yMin _ _)
    have hqymax : Q'.yMax = R.yMin + R.height * Q.yMax :=
      (congrArg Rect2D.yMax heq).symm.trans (Rect2D.rightExtension_yMax _ _)
    have hqxmax : Q'.xMax = 1 :=
      (congrArg Rect2D.xMax heq).symm.trans (Rect2D.rightExtension_xMax _ _)
    have hRxmax : R.xMin + R.width * 1 = R.xMax := by
      change R.xMin + (R.xMax - R.xMin) * 1 = R.xMax; ring
    have hw := R.width_pos
    have hlt : Q'.xMin < R.xMin + R.width * rQ := by rw [hqxmin]; nlinarith
    have hle1 : R.xMin + R.width * rQ ≤ Q'.xMax := by
      rw [hqxmax]
      have hRx : R.xMax ≤ 1 := (Rect2D.bounds_of_subset_unitSquare hRsub).2.1
      nlinarith
    refine ⟨hlt, hle1, fun S' hS' ↦ ?_⟩
    obtain ⟨S, hS, rfl⟩ := SegmentConfig.mem_scaledCopy_segments.mp hS'
    rw [Set.disjoint_left]
    intro p hpS hpR
    rw [R.toSet_scaleSegment, Set.mem_image] at hpS
    obtain ⟨q, hqS, rfl⟩ := hpS
    rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hpR
    have hq_in : q ∈ Set.Icc Q.xMin rQ ×ˢ Set.Icc Q.yMin Q.yMax := by
      rw [hqxmin, hqymin, hqymax] at hpR
      dsimp only at hpR
      have hh := R.height_pos
      have hfst : R.xMin + R.width * Q.xMin ≤ R.xMin + R.width * q.1 ∧
          R.xMin + R.width * q.1 ≤ R.xMin + R.width * rQ := hpR.1
      have hsnd : R.yMin + R.height * Q.yMin ≤ R.yMin + R.height * q.2 ∧
          R.yMin + R.height * q.2 ≤ R.yMin + R.height * Q.yMax := hpR.2
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    exact Set.disjoint_left.mp (hr_root.2.2 S hS) hqS hq_in
  pillars_yMin Q' hQ' j := by
    obtain ⟨_, heq⟩ := scaledPreimageProbe_spec hRsq hRsub Q' hQ'
    have hq : Q'.yMin = R.yMin + R.height * (scaledPreimageProbe hRsq hRsub Q' hQ').1.yMin :=
      (congrArg Rect2D.yMin heq).symm.trans (Rect2D.rightExtension_yMin _ _)
    rw [hq, Rect2D.scaleRect_yMin, Pcfg.pillars_yMin]
  pillars_yMax Q' hQ' j := by
    obtain ⟨_, heq⟩ := scaledPreimageProbe_spec hRsq hRsub Q' hQ'
    have hq : Q'.yMax = R.yMin + R.height * (scaledPreimageProbe hRsq hRsub Q' hQ').1.yMax :=
      (congrArg Rect2D.yMax heq).symm.trans (Rect2D.rightExtension_yMax _ _)
    rw [hq, Rect2D.scaleRect_yMax, Pcfg.pillars_yMax]
  rootRight_lt_pillars_xMin Q' hQ' j := by
    dsimp only; rw [Rect2D.scaleRect_xMin]
    have := Pcfg.rootRight_lt_pillars_xMin (scaledPreimageProbe hRsq hRsub Q' hQ').1
      (scaledPreimageProbe hRsq hRsub Q' hQ').2 j
    nlinarith [R.width_pos]
  pillars_xMax_le Q' hQ' j := by
    dsimp only; rw [Rect2D.scaleRect_xMax]
    have h1 := Pcfg.pillars_xMax_le (scaledPreimageProbe hRsq hRsub Q' hQ').1
      (scaledPreimageProbe hRsq hRsub Q' hQ').2 j
    have hRx : R.xMax ≤ 1 := (Rect2D.bounds_of_subset_unitSquare hRsub).2.1
    have hRxmax : R.xMin + R.width * 1 = R.xMax := by
      change R.xMin + (R.xMax - R.xMin) * 1 = R.xMax; ring
    nlinarith [R.width_pos]
  pillars_strict_order Q' hQ' a b hab := by
    dsimp only; rw [Rect2D.scaleRect_xMax, Rect2D.scaleRect_xMin]
    have := Pcfg.pillars_strict_order (scaledPreimageProbe hRsq hRsub Q' hQ').1
      (scaledPreimageProbe hRsq hRsub Q' hQ').2 hab
    nlinarith [R.width_pos]
  pillars_crossVertically Q' hQ' j S' hS' := by
    rw [mem_hittingSegments] at hS'
    obtain ⟨hS'mem, hne⟩ := hS'
    obtain ⟨S, hS, rfl⟩ := SegmentConfig.mem_scaledCopy_segments.mp hS'mem
    dsimp only at hne ⊢
    rw [R.toSet_scaleSegment, R.toSet_scaleRect, ← Set.image_inter R.homothety_injective,
      Set.image_nonempty] at hne
    have hcv := Pcfg.pillars_crossVertically (scaledPreimageProbe hRsq hRsub Q' hQ').1
      (scaledPreimageProbe hRsq hRsub Q' hQ').2 j S (mem_hittingSegments.mpr ⟨hS, hne⟩)
    exact (R.scaleSegment_crossesVertically_iff _ S).mpr hcv

@[simp]
lemma PillaredConfig.scaledCopy_config {k : ℕ} (Pcfg : PillaredConfig k) (R : Rect2D)
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet) :
    (Pcfg.scaledCopy R hRsq hRsub).config = Pcfg.config.scaledCopy R hRsq hRsub := rfl

lemma PillaredConfig.scaledCopy_pillars_eq {k : ℕ} (Pcfg : PillaredConfig k) {R : Rect2D}
    (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    {Q₀ : Rect2D} (hQ₀ : Q₀ ∈ Pcfg.config.probes) {hle : (R.scaleRect Q₀).xMax ≤ 1}
    {Q' : Rect2D} (hQ' : Q' ∈ (Pcfg.scaledCopy R hRsq hRsub).config.probes)
    (heq : (R.scaleRect Q₀).rightExtension hle = Q') (j : Fin k) :
    (Pcfg.scaledCopy R hRsq hRsub).pillars Q' hQ' j = R.scaleRect (Pcfg.pillars Q₀ hQ₀ j) := by
  have hpre := scaledPreimageProbe_eq hRsq hRsub hQ₀ hQ' heq
  dsimp only [PillaredConfig.scaledCopy]
  exact congrArg (fun x : {P // P ∈ Pcfg.config.probes} ↦ R.scaleRect (Pcfg.pillars x.1 x.2 j))
    (Subtype.ext hpre : scaledPreimageProbe hRsq hRsub Q' hQ' = ⟨Q₀, hQ₀⟩)

lemma PillaredConfig.scaledCopy_rootRight_lt_xMax {k : ℕ} (hk : 1 ≤ k) (Pcfg : PillaredConfig k)
    (R : Rect2D) (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    {Q' : Rect2D} (hQ' : Q' ∈ (Pcfg.scaledCopy R hRsq hRsub).config.probes) :
    (Pcfg.scaledCopy R hRsq hRsub).rootRight Q' hQ' < R.xMax := by
  dsimp only [PillaredConfig.scaledCopy]
  set Q := scaledPreimageProbe hRsq hRsub Q' hQ'
  set j0 : Fin k := ⟨0, hk⟩
  have hlt1 := Pcfg.rootRight_lt_pillars_xMin Q.1 Q.2 j0
  have hlt2 := (Pcfg.pillars Q.1 Q.2 j0).hx
  have hle3 := Pcfg.pillars_xMax_le Q.1 Q.2 j0
  have hRxmax : R.xMin + R.width * 1 = R.xMax := by
    change R.xMin + (R.xMax - R.xMin) * 1 = R.xMax; ring
  have hw := R.width_pos
  nlinarith

lemma PillaredConfig.scaledCopy_pillars_xMax_le_xMax {k : ℕ} (Pcfg : PillaredConfig k)
    (R : Rect2D) (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    {Q' : Rect2D} (hQ' : Q' ∈ (Pcfg.scaledCopy R hRsq hRsub).config.probes) (j : Fin k) :
    ((Pcfg.scaledCopy R hRsq hRsub).pillars Q' hQ' j).xMax ≤ R.xMax := by
  dsimp only [PillaredConfig.scaledCopy]
  rw [Rect2D.scaleRect_xMax]
  have hle := Pcfg.pillars_xMax_le (scaledPreimageProbe hRsq hRsub Q' hQ').1
    (scaledPreimageProbe hRsq hRsub Q' hQ').2 j
  have hRxmax : R.xMin + R.width * 1 = R.xMax := by
    change R.xMin + (R.xMax - R.xMin) * 1 = R.xMax; ring
  have hw := R.width_pos
  nlinarith

end PillaredConfig

/-! ### Base and inductive copying steps -/

section CopySteps

/-- Chosen root cutoff `c'` strictly between `P.xMin` and `1` for a probe `P` of `C`. -/
noncomputable def baseRootCut (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P)
    (P : Rect2D) (hP : P ∈ C.probes) : ℝ :=
  Classical.choose ((hroot P hP).exists_lt_one (C.probes_isProbe P hP).1)

lemma baseRootCut_spec (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P)
    (P : Rect2D) (hP : P ∈ C.probes) :
    P.xMin < baseRootCut C hroot P hP ∧
      baseRootCut C hroot P hP < 1 ∧
      IsRoot C.segments P (baseRootCut C hroot P hP) :=
  Classical.choose_spec ((hroot P hP).exists_lt_one (C.probes_isProbe P hP).1)

/-- The right sub-rectangle `[c', 1] × [P.yMin, P.yMax]` of a probe `P` starting at `c' < 1`. -/
def rightSubRect (P : Rect2D) (c' : ℝ) (hc' : c' < 1) : Rect2D where
  xMin := c'
  xMax := 1
  yMin := P.yMin
  yMax := P.yMax
  hx := hc'
  hy := P.hy

private lemma crossesVertically_rightSubRect {𝒮 : Finset PlaneSegment} (P : Rect2D)
    {c' : ℝ} (hc' : c' < 1) (hroot : IsRoot 𝒮 P c') (hx : P.xMax = 1)
    {S : PlaneSegment} (hS : S ∈ 𝒮) (hcv : S.CrossesVertically P) :
    S.CrossesVertically (rightSubRect P c' hc') := by
  refine hcv.of_inter_subset rfl rfl fun p ⟨hpS, hpP⟩ ↦ ?_
  rw [Rect2D.mem_toSet_iff] at hpP ⊢
  have hdisj := Set.disjoint_left.mp (hroot.2.2 S hS) hpS
  have hc_lt : c' < p.1 := by
    by_contra hle
    exact hdisj ⟨⟨hpP.1, not_lt.mp hle⟩, ⟨hpP.2.2.1, hpP.2.2.2⟩⟩
  exact ⟨hc_lt.le, hpP.2.1.trans hx.le, hpP.2.2.1, hpP.2.2.2⟩

/-- The `1`-pillared configuration `C^{(1)} = C` with each probe's single pillar `I₀^P` given by
the right sub-rectangle of `P` to the right of `baseRootCut`. -/
noncomputable def basePillaredConfig (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) : PillaredConfig 1 where
  config := C
  rootRight P hP := (P.xMin + baseRootCut C hroot P hP) / 2
  pillars P hP _ :=
    rightSubRect P (baseRootCut C hroot P hP) (baseRootCut_spec C hroot P hP).2.1
  rootRight_gt_xMin P hP := by
    have := (baseRootCut_spec C hroot P hP).1
    linarith
  rootRight_isRoot P hP := by
    have hsp := baseRootCut_spec C hroot P hP
    have hPx : P.xMax = 1 := (C.probes_isProbe P hP).1
    refine ⟨by linarith [hsp.1], by linarith [hsp.2.1, hPx], fun S hS ↦ ?_⟩
    exact (hsp.2.2.2.2 S hS).mono_right
      (Set.prod_mono (Set.Icc_subset_Icc_right (by linarith [hsp.1])) Set.Subset.rfl)
  pillars_yMin _ _ _ := rfl
  pillars_yMax _ _ _ := rfl
  rootRight_lt_pillars_xMin P hP _ := by
    have := (baseRootCut_spec C hroot P hP).1
    dsimp only [rightSubRect]
    linarith
  pillars_xMax_le _ _ _ := le_rfl
  pillars_strict_order _ _ a b hab := absurd hab (by omega)
  pillars_crossVertically P hP _ S hS := by
    rw [mem_hittingSegments] at hS
    obtain ⟨hSm, p, hpS, hpI⟩ := hS
    have hsp := baseRootCut_spec C hroot P hP
    have hPx : P.xMax = 1 := (C.probes_isProbe P hP).1
    have hpP : p ∈ P.toSet := by
      rw [Rect2D.mem_toSet_iff] at hpI ⊢
      dsimp only [rightSubRect] at hpI
      exact ⟨hsp.1.le.trans hpI.1, hpI.2.1.trans hPx.ge, hpI.2.2.1, hpI.2.2.2⟩
    have hcv := (C.probes_isProbe P hP).2.1 S (mem_hittingSegments.mpr ⟨hSm, ⟨p, hpS, hpP⟩⟩)
    exact crossesVertically_rightSubRect P hsp.2.1 hsp.2.2 hPx hSm hcv

@[simp]
lemma basePillaredConfig_config (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) :
    (basePillaredConfig C hroot).config = C := rfl

@[simp]
lemma basePillaredConfig_pillars (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P)
    (P : Rect2D) (hP : P ∈ C.probes) (j : Fin 1) :
    (basePillaredConfig C hroot).pillars P hP j =
      rightSubRect P (baseRootCut C hroot P hP) (baseRootCut_spec C hroot P hP).2.1 := rfl

lemma basePillaredConfig_exists_probe_forall_pillar_card_colorsOn_ge
    {C : SegmentConfig} (hroot : ∀ P ∈ C.probes, HasRoot C.segments P)
    {t s : ℕ} {α : Type*}
    (hC : ∀ ψ : TFoldColoring C.graph t α,
      ∃ P ∈ C.probes, s ≤ (ψ.colorsOn (C.hittingSub P)).card)
    (φ : TFoldColoring (basePillaredConfig C hroot).config.graph t α) :
    ∃ (P : Rect2D) (hP : P ∈ (basePillaredConfig C hroot).config.probes),
      ∀ j : Fin 1,
        s ≤ (φ.colorsOn ((basePillaredConfig C hroot).config.hittingSub
          ((basePillaredConfig C hroot).pillars P hP j))).card := by
  let φ' : TFoldColoring C.graph t α :=
    ⟨fun v ↦ φ v, fun v ↦ φ.card_eq v, fun _ _ h ↦ φ.disjoint_of_adj h⟩
  obtain ⟨P, hP, hcard⟩ := hC φ'
  refine ⟨P, hP, fun j ↦ hcard.trans (Finset.card_le_card fun c hc ↦ ?_)⟩
  rw [TFoldColoring.mem_colorsOn] at hc ⊢
  obtain ⟨v, hv, hcv⟩ := hc
  rw [SegmentConfig.mem_hittingSub] at hv
  refine ⟨⟨v.1, v.2⟩, ?_, hcv⟩
  rw [SegmentConfig.mem_hittingSub]
  have hsp := baseRootCut_spec C hroot P hP
  have hcv := (C.probes_isProbe P hP).2.1 v.1 (mem_hittingSegments.mpr ⟨v.2, hv⟩)
  exact (crossesVertically_rightSubRect P hsp.2.1 hsp.2.2 (C.probes_isProbe P hP).1
    v.2 hcv).inter_nonempty

/-- Restrict the vertical span of a rectangle `I` to `[y₀, y₁]`. -/
def restrictYRect (I : Rect2D) (y₀ y₁ : ℝ) (hy : y₀ < y₁) : Rect2D where
  xMin := I.xMin
  xMax := I.xMax
  yMin := y₀
  yMax := y₁
  hx := I.hx
  hy := hy

@[simp] lemma restrictYRect_xMin (I : Rect2D) (y₀ y₁ : ℝ) (hy : y₀ < y₁) :
    (restrictYRect I y₀ y₁ hy).xMin = I.xMin := rfl
@[simp] lemma restrictYRect_xMax (I : Rect2D) (y₀ y₁ : ℝ) (hy : y₀ < y₁) :
    (restrictYRect I y₀ y₁ hy).xMax = I.xMax := rfl
@[simp] lemma restrictYRect_yMin (I : Rect2D) (y₀ y₁ : ℝ) (hy : y₀ < y₁) :
    (restrictYRect I y₀ y₁ hy).yMin = y₀ := rfl
@[simp] lemma restrictYRect_yMax (I : Rect2D) (y₀ y₁ : ℝ) (hy : y₀ < y₁) :
    (restrictYRect I y₀ y₁ hy).yMax = y₁ := rfl

private lemma rect_y_bounds_of_subset {P' P : Rect2D} (hsub : P'.toSet ⊆ P.toSet) :
    P.yMin ≤ P'.yMin ∧ P'.yMax ≤ P.yMax := by
  have hp1 : (P'.xMin, P'.yMin) ∈ P'.toSet :=
    (Rect2D.mem_toSet_iff P' (P'.xMin, P'.yMin)).mpr ⟨le_rfl, P'.hx.le, le_rfl, P'.hy.le⟩
  have hp2 : (P'.xMin, P'.yMax) ∈ P'.toSet :=
    (Rect2D.mem_toSet_iff P' (P'.xMin, P'.yMax)).mpr ⟨le_rfl, P'.hx.le, P'.hy.le, le_rfl⟩
  exact ⟨((Rect2D.mem_toSet_iff P _).mp (hsub hp1)).2.2.1,
    ((Rect2D.mem_toSet_iff P _).mp (hsub hp2)).2.2.2⟩

/-- The square placed strictly inside the root `(P.xMin, Ck.rootRight P hP) × [P.yMin, P.yMax]`
of a probe `P` of `Ck`. -/
noncomputable def stepSquare {k : ℕ} (Ck : PillaredConfig k)
    (P : Rect2D) (hP : P ∈ Ck.config.probes) : Rect2D :=
  squareInStrip P.xMin (Ck.rootRight P hP) P.yMin P.yMax (Ck.rootRight_gt_xMin P hP) P.hy

lemma stepSquare_isSquare {k : ℕ} (Ck : PillaredConfig k)
    (P : Rect2D) (hP : P ∈ Ck.config.probes) :
    (stepSquare Ck P hP).IsSquare :=
  squareInStrip_isSquare _ _ _ _ _ _

lemma stepSquare_xMax_lt_rootRight {k : ℕ} (Ck : PillaredConfig k)
    (P : Rect2D) (hP : P ∈ Ck.config.probes) :
    (stepSquare Ck P hP).xMax < Ck.rootRight P hP :=
  squareInStrip_xMax_lt _ _ _ _ _ _

lemma lt_stepSquare_xMin {k : ℕ} (Ck : PillaredConfig k)
    (P : Rect2D) (hP : P ∈ Ck.config.probes) :
    P.xMin < (stepSquare Ck P hP).xMin :=
  lt_squareInStrip_xMin _ _ _ _ _ _

lemma stepSquare_subset_root {k : ℕ} (Ck : PillaredConfig k)
    (P : Rect2D) (hP : P ∈ Ck.config.probes) :
    (stepSquare Ck P hP).toSet ⊆
      Set.Icc P.xMin (Ck.rootRight P hP) ×ˢ Set.Icc P.yMin P.yMax :=
  squareInStrip_subset _ _ _ _ _ _

lemma stepSquare_subset_probe {k : ℕ} (Ck : PillaredConfig k)
    (P : Rect2D) (hP : P ∈ Ck.config.probes) :
    (stepSquare Ck P hP).toSet ⊆ P.toSet :=
  squareInStrip_subset_of_rect (Ck.rootRight_gt_xMin P hP) (Ck.rootRight_isRoot P hP).2.1

lemma stepSquare_subset_unitSquare {k : ℕ} (Ck : PillaredConfig k)
    (P : Rect2D) (hP : P ∈ Ck.config.probes) :
    (stepSquare Ck P hP).toSet ⊆ unitSquare.toSet :=
  (stepSquare_subset_probe Ck P hP).trans (Ck.config.probes_subset P hP)

/-- The scaled copy of `C` placed inside the root square `stepSquare Ck P hP` of probe `P`. -/
noncomputable def stepBranch (C : SegmentConfig) {k : ℕ} (Ck : PillaredConfig k)
    (P : Rect2D) (hP : P ∈ Ck.config.probes) : SegmentConfig :=
  C.scaledCopy (stepSquare Ck P hP) (stepSquare_isSquare Ck P hP)
    (stepSquare_subset_unitSquare Ck P hP)

private lemma stepBranch_probe_subset_parent (C : SegmentConfig) {k : ℕ} (Ck : PillaredConfig k)
    {P : Rect2D} (hP : P ∈ Ck.config.probes) {P' : Rect2D}
    (hP' : P' ∈ (stepBranch C Ck P hP).probes) :
    P'.toSet ⊆ P.toSet ∧
      P.xMin < P'.xMin ∧
      (stepSquare Ck P hP).xMin ≤ P'.xMin ∧
      P'.xMin < (stepSquare Ck P hP).xMax ∧
      P'.xMax = 1 ∧
      (stepSquare Ck P hP).yMin ≤ P'.yMin ∧
      P'.yMax ≤ (stepSquare Ck P hP).yMax := by
  obtain ⟨Q, hQ, hle, rfl⟩ := SegmentConfig.mem_scaledCopy_probes.mp hP'
  have hQb := Rect2D.bounds_of_subset_unitSquare (C.probes_subset Q hQ)
  set R := stepSquare Ck P hP
  have hR1 : P.yMin ≤ R.yMin := (rect_y_bounds_of_subset (stepSquare_subset_probe Ck P hP)).1
  have hR2 : R.yMax ≤ P.yMax := (rect_y_bounds_of_subset (stepSquare_subset_probe Ck P hP)).2
  have hw := R.width_pos; have hh := R.height_pos
  have hxmin_le : R.xMin ≤ ((R.scaleRect Q).rightExtension hle).xMin := by
    simp only [Rect2D.rightExtension_xMin, Rect2D.scaleRect_xMin]; nlinarith [hQb.1]
  have hxmin_lt_Rmax : ((R.scaleRect Q).rightExtension hle).xMin < R.xMax := by
    simp only [Rect2D.rightExtension_xMin, Rect2D.scaleRect_xMin]
    have hQlt : Q.xMin < 1 := (C.probes_isProbe Q hQ).1 ▸ Q.hx
    have hRx : R.xMin + R.width * 1 = R.xMax := by
      change R.xMin + (R.xMax - R.xMin) * 1 = R.xMax; ring
    nlinarith
  have hymin_le : R.yMin ≤ ((R.scaleRect Q).rightExtension hle).yMin := by
    simp only [Rect2D.rightExtension_yMin, Rect2D.scaleRect_yMin]; nlinarith [hQb.2.2.1]
  have hymax_le : ((R.scaleRect Q).rightExtension hle).yMax ≤ R.yMax := by
    simp only [Rect2D.rightExtension_yMax, Rect2D.scaleRect_yMax]
    have hRy : R.yMin + R.height * 1 = R.yMax := by
      change R.yMin + (R.yMax - R.yMin) * 1 = R.yMax; ring
    nlinarith [hQb.2.2.2]
  have hlt_xmin : P.xMin < ((R.scaleRect Q).rightExtension hle).xMin :=
    (lt_stepSquare_xMin Ck P hP).trans_le hxmin_le
  refine ⟨fun p hp ↦ ?_, hlt_xmin, hxmin_le, hxmin_lt_Rmax, rfl, hymin_le, hymax_le⟩
  rw [Rect2D.mem_toSet_iff] at hp ⊢
  simp only [Rect2D.rightExtension_xMax] at hp
  exact ⟨hlt_xmin.le.trans hp.1, hp.2.1.trans (Ck.config.probes_isProbe P hP).1.ge,
    hR1.trans (hymin_le.trans hp.2.2.1), (hp.2.2.2.trans hymax_le).trans hR2⟩

private lemma stepBranch_segments_disjoint_old (C : SegmentConfig) {k : ℕ} (Ck : PillaredConfig k)
    {P : Rect2D} (hP : P ∈ Ck.config.probes) {S₁ S₂ : PlaneSegment}
    (hS₁ : S₁ ∈ Ck.config.segments) (hS₂ : S₂ ∈ (stepBranch C Ck P hP).segments) :
    Disjoint S₁.toSet S₂.toSet := by
  have hS₂_sub : S₂.toSet ⊆ Set.Icc P.xMin (Ck.rootRight P hP) ×ˢ Set.Icc P.yMin P.yMax :=
    (C.scaledCopy_segments_subset_R _ _ _ S₂ hS₂).trans (stepSquare_subset_root Ck P hP)
  exact ((Ck.rootRight_isRoot P hP).2.2 S₁ hS₁).mono_right hS₂_sub

private lemma stepBranch_segments_disjoint_branches (C : SegmentConfig) {k : ℕ}
    (Ck : PillaredConfig k) {P₁ P₂ : Rect2D} (hP₁ : P₁ ∈ Ck.config.probes)
    (hP₂ : P₂ ∈ Ck.config.probes) (hne : P₁ ≠ P₂) {S₁ S₂ : PlaneSegment}
    (hS₁ : S₁ ∈ (stepBranch C Ck P₁ hP₁).segments)
    (hS₂ : S₂ ∈ (stepBranch C Ck P₂ hP₂).segments) :
    Disjoint S₁.toSet S₂.toSet := by
  have h1 : S₁.toSet ⊆ P₁.toSet :=
    (C.scaledCopy_segments_subset_R _ _ _ S₁ hS₁).trans (stepSquare_subset_probe Ck P₁ hP₁)
  have h2 : S₂.toSet ⊆ P₂.toSet :=
    (C.scaledCopy_segments_subset_R _ _ _ S₂ hS₂).trans (stepSquare_subset_probe Ck P₂ hP₂)
  exact (Ck.config.probes_pairwise_disjoint hP₁ hP₂ hne).mono h1 h2

private lemma stepBranch_probes_disjoint (C : SegmentConfig) {k : ℕ} (Ck : PillaredConfig k)
    {P₁ P₂ : Rect2D} (hP₁ : P₁ ∈ Ck.config.probes) (hP₂ : P₂ ∈ Ck.config.probes)
    (hne : P₁ ≠ P₂) {P₁' P₂' : Rect2D}
    (hP₁' : P₁' ∈ (stepBranch C Ck P₁ hP₁).probes)
    (hP₂' : P₂' ∈ (stepBranch C Ck P₂ hP₂).probes) :
    Disjoint P₁'.toSet P₂'.toSet :=
  (Ck.config.probes_pairwise_disjoint hP₁ hP₂ hne).mono
    (stepBranch_probe_subset_parent C Ck hP₁ hP₁').1
    (stepBranch_probe_subset_parent C Ck hP₂ hP₂').1

private lemma stepBranch_probe_eq_of_mem_both (C : SegmentConfig) {k : ℕ} (Ck : PillaredConfig k)
    {P₁ P₂ : Rect2D} (hP₁ : P₁ ∈ Ck.config.probes) (hP₂ : P₂ ∈ Ck.config.probes)
    {P' : Rect2D} (h1 : P' ∈ (stepBranch C Ck P₁ hP₁).probes)
    (h2 : P' ∈ (stepBranch C Ck P₂ hP₂).probes) : P₁ = P₂ := by
  by_contra hne
  have hd := stepBranch_probes_disjoint C Ck hP₁ hP₂ hne h1 h2
  have hp : (P'.xMin, P'.yMin) ∈ P'.toSet :=
    (Rect2D.mem_toSet_iff P' (P'.xMin, P'.yMin)).mpr ⟨le_rfl, P'.hx.le, le_rfl, P'.hy.le⟩
  exact Set.disjoint_left.mp hd hp hp

/-- One-step configuration extension `stepConfig C Ck` obtained by placing an `R_P`-scaled copy
of `C` into each probe root of `Ck`. -/
noncomputable def stepConfig (C : SegmentConfig) {k : ℕ} (Ck : PillaredConfig k) :
    SegmentConfig where
  segments := by
    classical
    exact Ck.config.segments ∪
      Ck.config.probes.attach.biUnion fun P ↦ (stepBranch C Ck P.1 P.2).segments
  probes := by
    classical
    exact Ck.config.probes.attach.biUnion fun P ↦ (stepBranch C Ck P.1 P.2).probes
  segments_subset := by
    classical
    intro S hS
    rcases Finset.mem_union.mp hS with hS | hS
    · exact Ck.config.segments_subset S hS
    · obtain ⟨⟨P, hP⟩, _, hSP⟩ := Finset.mem_biUnion.mp hS
      exact (stepBranch C Ck P hP).segments_subset S hSP
  probes_subset := by
    classical
    intro P' hP'
    obtain ⟨⟨P, hP⟩, _, hP'P⟩ := Finset.mem_biUnion.mp hP'
    exact (stepBranch C Ck P hP).probes_subset P' hP'P
  probes_pairwise_disjoint := by
    classical
    intro P₁' hP₁' P₂' hP₂' hne
    rw [Finset.mem_coe, Finset.mem_biUnion] at hP₁' hP₂'
    obtain ⟨⟨P₁, hP₁⟩, _, h1⟩ := hP₁'
    obtain ⟨⟨P₂, hP₂⟩, _, h2⟩ := hP₂'
    by_cases heq : P₁ = P₂
    · subst heq
      exact (stepBranch C Ck P₁ hP₁).probes_pairwise_disjoint h1 h2 hne
    · exact stepBranch_probes_disjoint C Ck hP₁ hP₂ heq h1 h2
  probes_isProbe := by
    classical
    intro P' hP'
    obtain ⟨⟨P, hP⟩, _, hP'P⟩ := Finset.mem_biUnion.mp hP'
    have hP'_sub := stepBranch_probe_subset_parent C Ck hP hP'P
    have hbranch_probe := (stepBranch C Ck P hP).probes_isProbe P' hP'P
    have hstep_seg_mem : ∀ {S}, S ∈ (Ck.config.segments ∪
        Ck.config.probes.attach.biUnion fun Q ↦ (stepBranch C Ck Q.1 Q.2).segments) →
        (S.toSet ∩ P'.toSet).Nonempty →
        S ∈ Ck.config.segments ∨ S ∈ (stepBranch C Ck P hP).segments := by
      intro S hS hne
      rcases Finset.mem_union.mp hS with hS | hS
      · exact Or.inl hS
      · obtain ⟨⟨Q, hQ⟩, _, hSQ⟩ := Finset.mem_biUnion.mp hS
        by_cases heq : Q = P
        · subst heq; exact Or.inr hSQ
        · exfalso
          obtain ⟨p, hpS, hpP'⟩ := hne
          have hpQ : p ∈ Q.toSet :=
            (stepSquare_subset_probe Ck Q hQ)
              (C.scaledCopy_segments_subset_R _ _ _ S hSQ hpS)
          exact Set.disjoint_left.mp (Ck.config.probes_pairwise_disjoint hQ hP heq)
            hpQ (hP'_sub.1 hpP')
    refine ⟨hbranch_probe.1, ?_, ?_⟩
    · intro S hS
      rw [mem_hittingSegments] at hS
      obtain ⟨hSm, hne⟩ := hS
      rcases hstep_seg_mem hSm hne with hSold | hSnew
      · obtain ⟨p, hpS, hpP'⟩ := hne
        have hcvP : S.CrossesVertically P :=
          (Ck.config.probes_isProbe P hP).2.1 S
            (mem_hittingSegments.mpr ⟨hSold, ⟨p, hpS, hP'_sub.1 hpP'⟩⟩)
        have hP'x_lt_r : P'.xMin < Ck.rootRight P hP :=
          hP'_sub.2.2.2.1.trans (stepSquare_xMax_lt_rootRight Ck P hP)
        have hP'_y := rect_y_bounds_of_subset hP'_sub.1
        let Pmid : Rect2D :=
          { xMin := P'.xMin
            xMax := 1
            yMin := P.yMin
            yMax := P.yMax
            hx := hbranch_probe.1 ▸ P'.hx
            hy := P.hy }
        have hcv_mid : S.CrossesVertically Pmid := by
          refine hcvP.of_inter_subset rfl rfl fun q ⟨hqS, hqP⟩ ↦ ?_
          rw [Rect2D.mem_toSet_iff] at hqP ⊢
          have hdisj := Set.disjoint_left.mp ((Ck.rootRight_isRoot P hP).2.2 S hSold) hqS
          have hlt_r : Ck.rootRight P hP < q.1 := by
            by_contra hle
            exact hdisj ⟨⟨hqP.1, not_lt.mp hle⟩, ⟨hqP.2.2.1, hqP.2.2.2⟩⟩
          exact ⟨hP'x_lt_r.le.trans hlt_r.le,
            hqP.2.1.trans (Ck.config.probes_isProbe P hP).1.le, hqP.2.2.1, hqP.2.2.2⟩
        exact hcv_mid.of_x_wide_y_narrow le_rfl hbranch_probe.1.ge hP'_y.1 hP'_y.2
      · exact hbranch_probe.2.1 S (mem_hittingSegments.mpr ⟨hSnew, hne⟩)
    · intro S₁ hS₁ S₂ hS₂ hne
      rw [Finset.mem_coe, mem_hittingSegments] at hS₁ hS₂
      rcases hstep_seg_mem hS₁.1 hS₁.2 with h1 | h1 <;>
        rcases hstep_seg_mem hS₂.1 hS₂.2 with h2 | h2
      · obtain ⟨p₁, hp₁S, hp₁P'⟩ := hS₁.2
        obtain ⟨p₂, hp₂S, hp₂P'⟩ := hS₂.2
        exact (Ck.config.probes_isProbe P hP).2.2
          (mem_hittingSegments.mpr ⟨h1, ⟨p₁, hp₁S, hP'_sub.1 hp₁P'⟩⟩)
          (mem_hittingSegments.mpr ⟨h2, ⟨p₂, hp₂S, hP'_sub.1 hp₂P'⟩⟩) hne
      · exact stepBranch_segments_disjoint_old C Ck hP h1 h2
      · exact (stepBranch_segments_disjoint_old C Ck hP h2 h1).symm
      · exact hbranch_probe.2.2 (mem_hittingSegments.mpr ⟨h1, hS₁.2⟩)
          (mem_hittingSegments.mpr ⟨h2, hS₂.2⟩) hne

lemma mem_stepConfig_segments {C : SegmentConfig} {k : ℕ} {Ck : PillaredConfig k}
    {S : PlaneSegment} :
    S ∈ (stepConfig C Ck).segments ↔
      S ∈ Ck.config.segments ∨
        ∃ (P : Rect2D) (hP : P ∈ Ck.config.probes), S ∈ (stepBranch C Ck P hP).segments := by
  classical
  change S ∈ Ck.config.segments ∪
      Ck.config.probes.attach.biUnion (fun P ↦ (stepBranch C Ck P.1 P.2).segments) ↔ _
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]

lemma mem_stepConfig_probes {C : SegmentConfig} {k : ℕ} {Ck : PillaredConfig k}
    {P' : Rect2D} :
    P' ∈ (stepConfig C Ck).probes ↔
      ∃ (P : Rect2D) (hP : P ∈ Ck.config.probes), P' ∈ (stepBranch C Ck P hP).probes := by
  classical
  change P' ∈ Ck.config.probes.attach.biUnion (fun P ↦ (stepBranch C Ck P.1 P.2).probes) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]

/-- The unique parent probe `P ∈ Ck.config.probes` containing a probe `P'` of `stepConfig C Ck`. -/
noncomputable def stepParentProbe (C : SegmentConfig) {k : ℕ} (Ck : PillaredConfig k)
    (P' : Rect2D) (hP' : P' ∈ (stepConfig C Ck).probes) :
    {P : Rect2D // P ∈ Ck.config.probes} :=
  let h := mem_stepConfig_probes.mp hP'
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩

lemma stepParentProbe_mem (C : SegmentConfig) {k : ℕ} (Ck : PillaredConfig k)
    (P' : Rect2D) (hP' : P' ∈ (stepConfig C Ck).probes) :
    P' ∈ (stepBranch C Ck (stepParentProbe C Ck P' hP').1
      (stepParentProbe C Ck P' hP').2).probes :=
  Classical.choose_spec (Classical.choose_spec (mem_stepConfig_probes.mp hP'))

lemma stepParentProbe_eq (C : SegmentConfig) {k : ℕ} (Ck : PillaredConfig k)
    {P : Rect2D} (hP : P ∈ Ck.config.probes) {P' : Rect2D}
    (hP' : P' ∈ (stepConfig C Ck).probes) (hmem : P' ∈ (stepBranch C Ck P hP).probes) :
    (stepParentProbe C Ck P' hP').1 = P :=
  stepBranch_probe_eq_of_mem_both C Ck (stepParentProbe C Ck P' hP').2 hP
    (stepParentProbe_mem C Ck P' hP') hmem

/-- Chosen root cutoff `c'` inside `(P'.xMin, (stepSquare Ck P hP).xMax)` for a new probe `P'`
of `stepConfig C Ck`. -/
noncomputable def stepRootCut (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P)
    {k : ℕ} (Ck : PillaredConfig k) (P' : Rect2D) (hP' : P' ∈ (stepConfig C Ck).probes) : ℝ :=
  let P := stepParentProbe C Ck P' hP'
  Classical.choose (C.scaledCopy_exists_root_lt_xMax (stepSquare Ck P.1 P.2)
    (stepSquare_isSquare Ck P.1 P.2) (stepSquare_subset_unitSquare Ck P.1 P.2)
    hroot P' (stepParentProbe_mem C Ck P' hP'))

lemma stepRootCut_spec (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P)
    {k : ℕ} (Ck : PillaredConfig k) (P' : Rect2D) (hP' : P' ∈ (stepConfig C Ck).probes) :
    let P := stepParentProbe C Ck P' hP'
    P'.xMin < stepRootCut C hroot Ck P' hP' ∧
      stepRootCut C hroot Ck P' hP' < (stepSquare Ck P.1 P.2).xMax ∧
      IsRoot (stepBranch C Ck P.1 P.2).segments P' (stepRootCut C hroot Ck P' hP') :=
  Classical.choose_spec (C.scaledCopy_exists_root_lt_xMax _ _ _ hroot P'
    (stepParentProbe_mem C Ck P' hP'))

/-- The `(k + 1)`-pillared configuration obtained by placing scaled copies of `C` in the probe
roots of `Ck`. -/
noncomputable def stepPillaredConfig (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P)
    {k : ℕ} (Ck : PillaredConfig k) : PillaredConfig (k + 1) where
  config := stepConfig C Ck
  rootRight P' hP' := (P'.xMin + stepRootCut C hroot Ck P' hP') / 2
  pillars P' hP' :=
    let P := stepParentProbe C Ck P' hP'
    Fin.snoc
      (fun i : Fin k ↦ restrictYRect (Ck.pillars P.1 P.2 i) P'.yMin P'.yMax P'.hy)
      { xMin := stepRootCut C hroot Ck P' hP'
        xMax := (stepSquare Ck P.1 P.2).xMax
        yMin := P'.yMin
        yMax := P'.yMax
        hx := (stepRootCut_spec C hroot Ck P' hP').2.1
        hy := P'.hy }
  rootRight_gt_xMin P' hP' := by
    have := (stepRootCut_spec C hroot Ck P' hP').1
    linarith
  rootRight_isRoot P' hP' := by
    set P := stepParentProbe C Ck P' hP'
    have hsp := stepRootCut_spec C hroot Ck P' hP'
    have hP'_sub := stepBranch_probe_subset_parent C Ck P.2 (stepParentProbe_mem C Ck P' hP')
    have hP'x : P'.xMax = 1 := hP'_sub.2.2.2.2.1
    have hRle : (stepSquare Ck P.1 P.2).xMax ≤ 1 :=
      (stepSquare_xMax_lt_rootRight Ck P.1 P.2).le.trans (Ck.rootRight_le_one P.2)
    have hr1 : P'.xMin < (P'.xMin + stepRootCut C hroot Ck P' hP') / 2 := by linarith [hsp.1]
    have hr2 : (P'.xMin + stepRootCut C hroot Ck P' hP') / 2 ≤ P'.xMax := by
      linarith [hsp.2.1, hRle, hP'x]
    refine ⟨hr1, hr2, fun S hS ↦ ?_⟩
    rw [mem_stepConfig_segments] at hS
    have hbox_sub_R :
        Set.Icc P'.xMin ((P'.xMin + stepRootCut C hroot Ck P' hP') / 2) ×ˢ
            Set.Icc P'.yMin P'.yMax ⊆
          (stepSquare Ck P.1 P.2).toSet := by
      intro p hp
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hp
      rw [Rect2D.mem_toSet_iff]
      exact ⟨hP'_sub.2.2.1.trans hp.1.1, by linarith [hp.1.2, hsp.2.1],
        hP'_sub.2.2.2.2.2.1.trans hp.2.1, hp.2.2.trans hP'_sub.2.2.2.2.2.2⟩
    rcases hS with hSold | ⟨Q, hQ, hSQ⟩
    · have hR_root := stepSquare_subset_root Ck P.1 P.2
      exact ((Ck.rootRight_isRoot P.1 P.2).2.2 S hSold).mono_right (hbox_sub_R.trans hR_root)
    · by_cases heq : Q = P.1
      · subst heq
        exact (hsp.2.2.2.2 S hSQ).mono_right
          (Set.prod_mono (Set.Icc_subset_Icc_right (by linarith [hsp.1])) Set.Subset.rfl)
      · have hS_sub : S.toSet ⊆ Q.toSet :=
          (C.scaledCopy_segments_subset_R _ _ _ S hSQ).trans (stepSquare_subset_probe Ck Q hQ)
        have hbox_sub_P : Set.Icc P'.xMin ((P'.xMin + stepRootCut C hroot Ck P' hP') / 2) ×ˢ
            Set.Icc P'.yMin P'.yMax ⊆ P.1.toSet :=
          hbox_sub_R.trans (stepSquare_subset_probe Ck P.1 P.2)
        exact (Ck.config.probes_pairwise_disjoint hQ P.2 heq).mono hS_sub hbox_sub_P
  pillars_yMin _ _ j := by induction j using Fin.lastCases <;> simp
  pillars_yMax _ _ j := by induction j using Fin.lastCases <;> simp
  rootRight_lt_pillars_xMin P' hP' j := by
    set P := stepParentProbe C Ck P' hP'
    have hsp := stepRootCut_spec C hroot Ck P' hP'
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      linarith [hsp.1]
    | cast i =>
      simp only [Fin.snoc_castSucc, restrictYRect_xMin]
      have h1 : (P'.xMin + stepRootCut C hroot Ck P' hP') / 2 < (stepSquare Ck P.1 P.2).xMax := by
        linarith [hsp.1, hsp.2.1]
      have h2 := stepSquare_xMax_lt_rootRight Ck P.1 P.2
      have h3 := Ck.rootRight_lt_pillars_xMin P.1 P.2 i
      linarith
  pillars_xMax_le P' hP' j := by
    set P := stepParentProbe C Ck P' hP'
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact (stepSquare_xMax_lt_rootRight Ck P.1 P.2).le.trans (Ck.rootRight_le_one P.2)
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact Ck.pillars_xMax_le P.1 P.2 i
  pillars_strict_order P' hP' a b hab := by
    set P := stepParentProbe C Ck P' hP'
    cases b using Fin.lastCases with
    | last =>
      cases a using Fin.lastCases with
      | last => exact (lt_irrefl _ hab).elim
      | cast i =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact (stepSquare_xMax_lt_rootRight Ck P.1 P.2).trans
          (Ck.rootRight_lt_pillars_xMin P.1 P.2 i)
    | cast b' =>
      cases a using Fin.lastCases with
      | last =>
        exfalso
        have hlt : b'.val < k := b'.isLt
        rw [Fin.lt_def] at hab
        change k < b'.val at hab
        omega
      | cast a' =>
        simp only [Fin.snoc_castSucc]
        exact Ck.pillars_strict_order P.1 P.2 (Fin.castSucc_lt_castSucc_iff.mp hab)
  pillars_crossVertically P' hP' j S hS := by
    set P := stepParentProbe C Ck P' hP'
    have hP'_mem := stepParentProbe_mem C Ck P' hP'
    have hP'_sub := stepBranch_probe_subset_parent C Ck P.2 hP'_mem
    rw [mem_hittingSegments] at hS
    obtain ⟨hSm, p, hpS, hpI⟩ := hS
    rw [mem_stepConfig_segments] at hSm
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last] at hpI ⊢
      have hpR : p ∈ (stepSquare Ck P.1 P.2).toSet := by
        rw [Rect2D.mem_toSet_iff] at hpI ⊢
        have hsp := stepRootCut_spec C hroot Ck P' hP'
        exact ⟨hP'_sub.2.2.1.trans (hsp.1.le.trans hpI.1), hpI.2.1,
          hP'_sub.2.2.2.2.2.1.trans hpI.2.2.1, hpI.2.2.2.trans hP'_sub.2.2.2.2.2.2⟩
      have hSbranch : S ∈ (stepBranch C Ck P.1 P.2).segments := by
        rcases hSm with hSold | ⟨Q, hQ, hSQ⟩
        · exfalso
          exact Set.disjoint_left.mp ((Ck.rootRight_isRoot P.1 P.2).2.2 S hSold) hpS
            (stepSquare_subset_root Ck P.1 P.2 hpR)
        · by_cases heq : Q = P.1
          · subst heq; exact hSQ
          · exfalso
            have hpQ : p ∈ Q.toSet :=
              (stepSquare_subset_probe Ck Q hQ) (C.scaledCopy_segments_subset_R _ _ _ S hSQ hpS)
            exact Set.disjoint_left.mp (Ck.config.probes_pairwise_disjoint hQ P.2 heq) hpQ
              (stepSquare_subset_probe Ck P.1 P.2 hpR)
      have hpP' : p ∈ P'.toSet := by
        rw [Rect2D.mem_toSet_iff] at hpI ⊢
        have hsp := stepRootCut_spec C hroot Ck P' hP'
        have hRle : (stepSquare Ck P.1 P.2).xMax ≤ 1 :=
          (stepSquare_xMax_lt_rootRight Ck P.1 P.2).le.trans (Ck.rootRight_le_one P.2)
        exact ⟨hsp.1.le.trans hpI.1, hpI.2.1.trans (hRle.trans hP'_sub.2.2.2.2.1.ge),
          hpI.2.2.1, hpI.2.2.2⟩
      have hcvP' : S.CrossesVertically P' :=
        ((stepBranch C Ck P.1 P.2).probes_isProbe P' hP'_mem).2.1 S
          (mem_hittingSegments.mpr ⟨hSbranch, ⟨p, hpS, hpP'⟩⟩)
      have hsp := stepRootCut_spec C hroot Ck P' hP'
      refine hcvP'.of_inter_subset rfl rfl fun q ⟨hqS, hqP'⟩ ↦ ?_
      rw [Rect2D.mem_toSet_iff] at hqP' ⊢
      have hqR : q ∈ (stepSquare Ck P.1 P.2).toSet :=
        C.scaledCopy_segments_subset_R _ _ _ S hSbranch hqS
      rw [Rect2D.mem_toSet_iff] at hqR
      have hdisj := Set.disjoint_left.mp (hsp.2.2.2.2 S hSbranch) hqS
      have hlt_cut : stepRootCut C hroot Ck P' hP' < q.1 := by
        by_contra hle
        exact hdisj ⟨⟨hqP'.1, not_lt.mp hle⟩, ⟨hqP'.2.2.1, hqP'.2.2.2⟩⟩
      exact ⟨hlt_cut.le, hqR.2.1, hqP'.2.2.1, hqP'.2.2.2⟩
    | cast i =>
      simp only [Fin.snoc_castSucc] at hpI ⊢
      rw [Rect2D.mem_toSet_iff] at hpI
      rw [restrictYRect_xMin, restrictYRect_xMax, restrictYRect_yMin, restrictYRect_yMax] at hpI
      have hpIold : p ∈ (Ck.pillars P.1 P.2 i).toSet := by
        rw [Rect2D.mem_toSet_iff]
        have hP'_y := rect_y_bounds_of_subset hP'_sub.1
        rw [Ck.pillars_yMin P.1 P.2 i, Ck.pillars_yMax P.1 P.2 i]
        exact ⟨hpI.1, hpI.2.1, hP'_y.1.trans hpI.2.2.1, hpI.2.2.2.trans hP'_y.2⟩
      have hSold : S ∈ Ck.config.segments := by
        rcases hSm with hSold | ⟨Q, hQ, hSQ⟩
        · exact hSold
        · exfalso
          by_cases heq : Q = P.1
          · subst heq
            have hpR := C.scaledCopy_segments_subset_R _ _ _ S hSQ hpS
            rw [Rect2D.mem_toSet_iff] at hpR
            have h1 := stepSquare_xMax_lt_rootRight Ck P.1 P.2
            have h2 := Ck.rootRight_lt_pillars_xMin P.1 P.2 i
            linarith [hpR.2.1, hpI.1]
          · have hpQ : p ∈ Q.toSet :=
              (stepSquare_subset_probe Ck Q hQ) (C.scaledCopy_segments_subset_R _ _ _ S hSQ hpS)
            have hpP := Ck.pillars_subset_probe P.2 i hpIold
            exact Set.disjoint_left.mp (Ck.config.probes_pairwise_disjoint hQ P.2 heq) hpQ hpP
      have hcv_old := Ck.pillars_crossVertically P.1 P.2 i S
        (mem_hittingSegments.mpr ⟨hSold, ⟨p, hpS, hpIold⟩⟩)
      have hP'_y := rect_y_bounds_of_subset hP'_sub.1
      exact hcv_old.of_x_wide_y_narrow le_rfl le_rfl
        (by simpa [Ck.pillars_yMin] using hP'_y.1)
        (by simpa [Ck.pillars_yMax] using hP'_y.2)

lemma stepPillaredConfig_slopes_subset {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) {k : ℕ} (Ck : PillaredConfig k)
    (hCk : ∀ S ∈ Ck.config.segments, ∃ S₀ ∈ C.segments, S.slope = S₀.slope) :
    ∀ S ∈ (stepPillaredConfig C hroot Ck).config.segments,
      ∃ S₀ ∈ C.segments, S.slope = S₀.slope := by
  intro S hS
  change S ∈ (stepConfig C Ck).segments at hS
  rw [mem_stepConfig_segments] at hS
  rcases hS with hS | ⟨P, hP, hSP⟩
  · exact hCk S hS
  · obtain ⟨S₀, hS₀, heq⟩ := (C.scaledCopy_slopes_eq (stepSquare Ck P hP)
      (stepSquare_isSquare Ck P hP) (stepSquare_subset_unitSquare Ck P hP) S.slope).mp
      ⟨S, hSP, rfl⟩
    exact ⟨S₀, hS₀, heq.symm⟩

private lemma isClique_three_of_adj {V : Type*} {G : SimpleGraph V} {a b c : V}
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

lemma stepPillaredConfig_cliqueFree_three {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) {k : ℕ} (Ck : PillaredConfig k)
    (hCk : Ck.config.graph.CliqueFree 3) (hC : C.graph.CliqueFree 3) :
    (stepPillaredConfig C hroot Ck).config.graph.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hcl := hs.isClique
  have ha_mem : a ∈ ({a, b, c} : Finset _) := by simp
  have hb_mem : b ∈ ({a, b, c} : Finset _) := by simp
  have hc_mem : c ∈ ({a, b, c} : Finset _) := by simp
  have hadj_ab : (a.1.toSet ∩ b.1.toSet).Nonempty :=
    (segmentIntersectionGraph_adj.mp (hcl ha_mem hb_mem hab)).2
  have hadj_ac : (a.1.toSet ∩ c.1.toSet).Nonempty :=
    (segmentIntersectionGraph_adj.mp (hcl ha_mem hc_mem hac)).2
  have hadj_bc : (b.1.toSet ∩ c.1.toSet).Nonempty :=
    (segmentIntersectionGraph_adj.mp (hcl hb_mem hc_mem hbc)).2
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
    refine hcf {a', b', c'}
      ⟨?_, Finset.card_eq_three.mpr ⟨a', b', c', hab', hac', hbc', rfl⟩⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      isClique_three_of_adj (G := Csub.graph)
      (by change _ ≠ _ ∧ _; exact ⟨hab', hadj_ab⟩)
      (by change _ ≠ _ ∧ _; exact ⟨hac', hadj_ac⟩)
      (by change _ ≠ _ ∧ _; exact ⟨hbc', hadj_bc⟩)
  rcases mem_stepConfig_segments.mp a.2 with ha_old | ⟨P, hP, ha_new⟩
  · have hmem_old : ∀ {x : (stepConfig C Ck).segments},
        (a.1.toSet ∩ x.1.toSet).Nonempty → x.1 ∈ Ck.config.segments := by
      intro x hx
      rcases mem_stepConfig_segments.mp x.2 with hx_old | ⟨Q, hQ, hx_new⟩
      · exact hx_old
      · exfalso
        obtain ⟨p, hpa, hpx⟩ := hx
        exact Set.disjoint_left.mp (stepBranch_segments_disjoint_old C Ck hQ ha_old hx_new)
          hpa hpx
    exact contra_in_sub hCk ha_old (hmem_old hadj_ab) (hmem_old hadj_ac)
  · have hmem_new : ∀ {x : (stepConfig C Ck).segments},
        (a.1.toSet ∩ x.1.toSet).Nonempty → x.1 ∈ (stepBranch C Ck P hP).segments := by
      intro x hx
      rcases mem_stepConfig_segments.mp x.2 with hx_old | ⟨Q, hQ, hx_new⟩
      · exfalso
        obtain ⟨p, hpa, hpx⟩ := hx
        exact Set.disjoint_left.mp (stepBranch_segments_disjoint_old C Ck hP hx_old ha_new)
          hpx hpa
      · by_cases heq : Q = P
        · subst heq; exact hx_new
        · exfalso
          obtain ⟨p, hpa, hpx⟩ := hx
          exact Set.disjoint_left.mp
            (stepBranch_segments_disjoint_branches C Ck hP hQ (Ne.symm heq) ha_new hx_new)
            hpa hpx
    exact contra_in_sub (C.scaledCopy_cliqueFree_three _ _ _ hC)
      ha_new (hmem_new hadj_ab) (hmem_new hadj_ac)

lemma stepPillaredConfig_probes_nonempty {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) {k : ℕ} (Ck : PillaredConfig k)
    (hCk : Ck.config.probes.Nonempty) (hC : C.probes.Nonempty) :
    (stepPillaredConfig C hroot Ck).config.probes.Nonempty := by
  obtain ⟨P, hP⟩ := hCk
  obtain ⟨P', hP'⟩ := C.scaledCopy_probes_nonempty (stepSquare Ck P hP)
    (stepSquare_isSquare Ck P hP) (stepSquare_subset_unitSquare Ck P hP) hC
  exact ⟨P', mem_stepConfig_probes.mpr ⟨P, hP, hP'⟩⟩

lemma stepPillaredConfig_exists_probe_forall_pillar_card_colorsOn_ge
    {C : SegmentConfig} (hroot : ∀ P ∈ C.probes, HasRoot C.segments P)
    {k t s : ℕ} {Ck : PillaredConfig k} {α : Type*}
    (hCk : ∀ ψ : TFoldColoring Ck.config.graph t α,
      ∃ (P : Rect2D) (hP : P ∈ Ck.config.probes),
        ∀ j : Fin k, s ≤ (ψ.colorsOn (Ck.config.hittingSub (Ck.pillars P hP j))).card)
    (hC : ∀ ψ : TFoldColoring C.graph t α,
      ∃ P ∈ C.probes, s ≤ (ψ.colorsOn (C.hittingSub P)).card)
    (φ : TFoldColoring (stepPillaredConfig C hroot Ck).config.graph t α) :
    ∃ (P' : Rect2D) (hP' : P' ∈ (stepPillaredConfig C hroot Ck).config.probes),
      ∀ j : Fin (k + 1),
        s ≤ (φ.colorsOn ((stepPillaredConfig C hroot Ck).config.hittingSub
          ((stepPillaredConfig C hroot Ck).pillars P' hP' j))).card := by
  let incOld : Ck.config.graph →g (stepPillaredConfig C hroot Ck).config.graph :=
    { toFun := fun v ↦ ⟨v.1, mem_stepConfig_segments.mpr (Or.inl v.2)⟩
      map_rel' := fun {u v} huv ↦ by
        change u ≠ v ∧ (u.1.toSet ∩ v.1.toSet).Nonempty at huv
        change _ ≠ _ ∧ _
        exact ⟨fun h ↦ huv.1 (Subtype.ext (by
          have : (⟨u.1, mem_stepConfig_segments.mpr (Or.inl u.2)⟩ :
              (stepPillaredConfig C hroot Ck).config.segments).1 =
            (⟨v.1, mem_stepConfig_segments.mpr (Or.inl v.2)⟩ :
              (stepPillaredConfig C hroot Ck).config.segments).1 := congrArg Subtype.val h
          exact this)), huv.2⟩ }
  obtain ⟨P, hP, hcard_old⟩ := hCk (φ.comap incOld)
  let R := stepSquare Ck P hP
  let fBranch : C.graph →g (stepPillaredConfig C hroot Ck).config.graph :=
    { toFun := fun v ↦ ⟨R.scaleSegment v.1, mem_stepConfig_segments.mpr
        (Or.inr ⟨P, hP, SegmentConfig.mem_scaledCopy_segments.mpr ⟨v.1, v.2, rfl⟩⟩)⟩
      map_rel' := fun {u v} huv ↦ by
        change u ≠ v ∧ (u.1.toSet ∩ v.1.toSet).Nonempty at huv
        change _ ≠ _ ∧ _
        refine ⟨fun h ↦ huv.1 (Subtype.ext (R.scaleSegment_injective (by
          have : (⟨R.scaleSegment u.1, _⟩ :
              (stepPillaredConfig C hroot Ck).config.segments).1 =
            (⟨R.scaleSegment v.1, _⟩ :
              (stepPillaredConfig C hroot Ck).config.segments).1 := congrArg Subtype.val h
          exact this))), (R.scaleSegment_inter_nonempty_iff u.1 v.1).mpr huv.2⟩ }
  obtain ⟨Q, hQ, hcard_new⟩ := hC (φ.comap fBranch)
  have hle : (R.scaleRect Q).xMax ≤ 1 :=
    (Rect2D.scaleRect_xMax_of_probe (C.probes_isProbe Q hQ).1).le.trans
      (Rect2D.bounds_of_subset_unitSquare (stepSquare_subset_unitSquare Ck P hP)).2.1
  let P' := (R.scaleRect Q).rightExtension hle
  have hP'branch : P' ∈ (stepBranch C Ck P hP).probes :=
    SegmentConfig.mem_scaledCopy_probes.mpr ⟨Q, hQ, hle, rfl⟩
  have hP' : P' ∈ (stepPillaredConfig C hroot Ck).config.probes :=
    mem_stepConfig_probes.mpr ⟨P, hP, hP'branch⟩
  have hpar : stepParentProbe C Ck P' hP' = ⟨P, hP⟩ :=
    Subtype.ext (stepParentProbe_eq C Ck hP hP' hP'branch)
  refine ⟨P', hP', fun j ↦ ?_⟩
  induction j using Fin.lastCases with
  | last =>
    refine hcard_new.trans (Finset.card_le_card fun c hc ↦ ?_)
    rw [TFoldColoring.mem_colorsOn] at hc ⊢
    obtain ⟨v, hv, hcv⟩ := hc
    rw [SegmentConfig.mem_hittingSub] at hv
    refine ⟨fBranch v, ?_, hcv⟩
    rw [SegmentConfig.mem_hittingSub]
    have hSbranch : R.scaleSegment v.1 ∈ (stepBranch C Ck P hP).segments :=
      SegmentConfig.mem_scaledCopy_segments.mpr ⟨v.1, v.2, rfl⟩
    have hcvP' : (R.scaleSegment v.1).CrossesVertically P' :=
      ((stepBranch C Ck P hP).probes_isProbe P' hP'branch).2.1 _
        (mem_hittingSegments.mpr
          ⟨hSbranch, (C.scaledCopy_inter_rightExtension_iff v.2 hQ hle).mpr hv⟩)
    refine PlaneSegment.CrossesVertically.inter_nonempty ?_
    dsimp only [stepPillaredConfig]; rw [Fin.snoc_last]
    refine hcvP'.of_inter_subset rfl rfl fun q ⟨hqS, hqP'⟩ ↦ ?_
    rw [Rect2D.mem_toSet_iff] at hqP' ⊢
    have hqR := C.scaledCopy_segments_subset_R R (stepSquare_isSquare Ck P hP)
      (stepSquare_subset_unitSquare Ck P hP) _ hSbranch hqS
    rw [Rect2D.mem_toSet_iff] at hqR
    have hroot_branch : IsRoot (stepBranch C Ck P hP).segments P'
        (stepRootCut C hroot Ck P' hP') := by
      simpa [hpar] using (stepRootCut_spec C hroot Ck P' hP').2.2
    have hdisj := Set.disjoint_left.mp (hroot_branch.2.2 _ hSbranch) hqS
    have hlt_cut : stepRootCut C hroot Ck P' hP' < q.1 := by
      by_contra hle_cut; exact hdisj ⟨⟨hqP'.1, not_lt.mp hle_cut⟩, ⟨hqP'.2.2.1, hqP'.2.2.2⟩⟩
    exact ⟨hlt_cut.le, by simpa [hpar] using hqR.2.1, hqP'.2.2.1, hqP'.2.2.2⟩
  | cast i =>
    refine (hcard_old i).trans (Finset.card_le_card fun c hc ↦ ?_)
    rw [TFoldColoring.mem_colorsOn] at hc ⊢
    obtain ⟨v, hv, hcv⟩ := hc
    rw [SegmentConfig.mem_hittingSub] at hv
    refine ⟨incOld v, ?_, hcv⟩
    rw [SegmentConfig.mem_hittingSub]
    have hcv_old := Ck.pillars_crossVertically P hP i v.1 (mem_hittingSegments.mpr ⟨v.2, hv⟩)
    have hP'_y := rect_y_bounds_of_subset (stepBranch_probe_subset_parent C Ck hP hP'branch).1
    refine PlaneSegment.CrossesVertically.inter_nonempty ?_
    dsimp only [stepPillaredConfig]; rw [Fin.snoc_castSucc]
    exact hcv_old.of_x_wide_y_narrow (by simp [hpar]) (by simp [hpar])
      (by simpa [Ck.pillars_yMin] using hP'_y.1) (by simpa [Ck.pillars_yMax] using hP'_y.2)

end CopySteps

/-! ### Configuration copying `C^{(k)}` and the Pillar Lemma -/

section CopyConfig

/-- The `(m + 1)`-pillared configuration `C^{(m+1)}` built inductively from `C`. -/
noncomputable def SegmentConfig.copyPillared (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) : (m : ℕ) → PillaredConfig (m + 1)
  | 0 => basePillaredConfig C hroot
  | m + 1 => stepPillaredConfig C hroot (C.copyPillared hroot m)

/-- The `k`-fold copied configuration `\mathcal{C}^{(k)}` for `k ≥ 1` (with `k = 0` returning
`C`). -/
noncomputable def SegmentConfig.copyConfig (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) : ℕ → SegmentConfig
  | 0 => C
  | m + 1 => (C.copyPillared hroot m).config

/-- The `k` ordered pillars `I₀^P, ..., I_{k-1}^P` of a probe `P` in `C.copyConfig hroot k`,
indexed from right (`0`) to left (`k - 1`). -/
noncomputable def SegmentConfig.copyPillars (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) :
    (k : ℕ) → ∀ P ∈ (C.copyConfig hroot k).probes, Fin k → Rect2D
  | 0, _, _, j => Fin.elim0 j
  | m + 1, P, hP, j => (C.copyPillared hroot m).pillars P hP j

lemma SegmentConfig.copyConfig_one (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) :
    C.copyConfig hroot 1 = C := rfl

lemma SegmentConfig.copyPillared_config (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) (m : ℕ) :
    (C.copyPillared hroot m).config = C.copyConfig hroot (m + 1) := rfl

lemma SegmentConfig.copyPillared_pillars (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) (m : ℕ) :
    (C.copyPillared hroot m).pillars = C.copyPillars hroot (m + 1) := rfl

/-- A pillared configuration satisfies `PillarsCover` if every segment intersecting a probe `P`
has its intersection with `P` contained in a single pillar of `P`. -/
def PillaredConfig.PillarsCover {k : ℕ} (Pcfg : PillaredConfig k) : Prop :=
  ∀ (P : Rect2D) (hP : P ∈ Pcfg.config.probes) (S : PlaneSegment),
    S ∈ hittingSegments Pcfg.config.segments P →
      ∃ j : Fin k, S.toSet ∩ P.toSet ⊆ (Pcfg.pillars P hP j).toSet

private lemma basePillaredConfig_pillarsCover (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) :
    (basePillaredConfig C hroot).PillarsCover := by
  intro P hP S hS
  rw [mem_hittingSegments] at hS
  refine ⟨0, fun q ⟨hqS, hqP⟩ ↦ ?_⟩
  rw [Rect2D.mem_toSet_iff] at hqP ⊢
  have hsp := baseRootCut_spec C hroot P hP
  have hPx : P.xMax = 1 := (C.probes_isProbe P hP).1
  have hdisj := Set.disjoint_left.mp (hsp.2.2.2.2 S hS.1) hqS
  have hlt : baseRootCut C hroot P hP < q.1 := by
    by_contra hle
    exact hdisj ⟨⟨hqP.1, not_lt.mp hle⟩, ⟨hqP.2.2.1, hqP.2.2.2⟩⟩
  change baseRootCut C hroot P hP ≤ q.1 ∧ q.1 ≤ 1 ∧ P.yMin ≤ q.2 ∧ q.2 ≤ P.yMax
  exact ⟨hlt.le, hqP.2.1.trans hPx.le, hqP.2.2.1, hqP.2.2.2⟩

private lemma stepPillaredConfig_pillarsCover (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) {k : ℕ} {Ck : PillaredConfig k}
    (hcov : Ck.PillarsCover) :
    (stepPillaredConfig C hroot Ck).PillarsCover := by
  intro P' hP' S hS
  rw [mem_hittingSegments] at hS
  obtain ⟨hSm, p, hpS, hpP'⟩ := hS
  set P := stepParentProbe C Ck P' hP'
  have hP'_mem := stepParentProbe_mem C Ck P' hP'
  have hP'_sub : P'.toSet ⊆ P.1.toSet :=
    (stepBranch_probe_subset_parent C Ck P.2 hP'_mem).1
  rw [show (stepPillaredConfig C hroot Ck).config = stepConfig C Ck from rfl,
    mem_stepConfig_segments] at hSm
  rcases hSm with hSold | ⟨Q, hQ, hSQ⟩
  · obtain ⟨i, hi⟩ := hcov P.1 P.2 S (mem_hittingSegments.mpr ⟨hSold, ⟨p, hpS, hP'_sub hpP'⟩⟩)
    refine ⟨i.castSucc, fun q ⟨hqS, hqP'⟩ ↦ ?_⟩
    have hqI := hi ⟨hqS, hP'_sub hqP'⟩
    rw [Rect2D.mem_toSet_iff] at hqI hqP' ⊢
    dsimp only [stepPillaredConfig]
    rw [Fin.snoc_castSucc, restrictYRect_xMin, restrictYRect_xMax, restrictYRect_yMin,
      restrictYRect_yMax]
    exact ⟨hqI.1, hqI.2.1, hqP'.2.2.1, hqP'.2.2.2⟩
  · have hQP : Q = P.1 := by
      by_contra hne
      have hpQ : p ∈ Q.toSet :=
        (stepSquare_subset_probe Ck Q hQ) (C.scaledCopy_segments_subset_R _ _ _ S hSQ hpS)
      exact Set.disjoint_left.mp (Ck.config.probes_pairwise_disjoint hQ P.2 hne) hpQ (hP'_sub hpP')
    subst hQP
    refine ⟨Fin.last k, fun q ⟨hqS, hqP'⟩ ↦ ?_⟩
    have hsp := stepRootCut_spec C hroot Ck P' hP'
    have hqR : q ∈ (stepSquare Ck P.1 P.2).toSet :=
      C.scaledCopy_segments_subset_R _ _ _ S hSQ hqS
    rw [Rect2D.mem_toSet_iff] at hqP' hqR ⊢
    have hdisj := Set.disjoint_left.mp (hsp.2.2.2.2 S hSQ) hqS
    have hlt : stepRootCut C hroot Ck P' hP' < q.1 := by
      by_contra hle
      exact hdisj ⟨⟨hqP'.1, not_lt.mp hle⟩, ⟨hqP'.2.2.1, hqP'.2.2.2⟩⟩
    dsimp only [stepPillaredConfig]
    rw [Fin.snoc_last]
    exact ⟨hlt.le, hqR.2.1, hqP'.2.2.1, hqP'.2.2.2⟩

/-- Every copied configuration `C.copyPillared hroot m` satisfies `PillarsCover`. -/
lemma copyPillared_pillarsCover (C : SegmentConfig)
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) (m : ℕ) :
    (C.copyPillared hroot m).PillarsCover := by
  induction m with
  | zero => exact basePillaredConfig_pillarsCover C hroot
  | succ m ih => exact stepPillaredConfig_pillarsCover C hroot ih

lemma SegmentConfig.copyConfig_slopes_subset {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) (k : ℕ) :
    ∀ S ∈ (C.copyConfig hroot k).segments, ∃ S₀ ∈ C.segments, S.slope = S₀.slope := by
  cases k with
  | zero => exact fun S hS ↦ ⟨S, hS, rfl⟩
  | succ m =>
    induction m with
    | zero => exact fun S hS ↦ ⟨S, hS, rfl⟩
    | succ m ih => exact stepPillaredConfig_slopes_subset hroot (C.copyPillared hroot m) ih

lemma SegmentConfig.copyConfig_slopeNumber_le {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) (k : ℕ) :
    (C.copyConfig hroot k).slopeNumber ≤ C.slopeNumber := by
  classical
  refine Finset.card_le_card fun s hs ↦ ?_
  rw [Finset.mem_image] at hs ⊢
  obtain ⟨S, hS, rfl⟩ := hs
  obtain ⟨S₀, hS₀, heq⟩ := C.copyConfig_slopes_subset hroot k S hS
  exact ⟨S₀, hS₀, heq.symm⟩

lemma SegmentConfig.copyConfig_cliqueFree_three {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) (k : ℕ)
    (hC : C.graph.CliqueFree 3) :
    (C.copyConfig hroot k).graph.CliqueFree 3 := by
  cases k with
  | zero => exact hC
  | succ m =>
    induction m with
    | zero => exact hC
    | succ m ih => exact stepPillaredConfig_cliqueFree_three hroot (C.copyPillared hroot m) ih hC

lemma SegmentConfig.copyConfig_probes_nonempty {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) (k : ℕ)
    (hC : C.probes.Nonempty) :
    (C.copyConfig hroot k).probes.Nonempty := by
  cases k with
  | zero => exact hC
  | succ m =>
    induction m with
    | zero => exact hC
    | succ m ih => exact stepPillaredConfig_probes_nonempty hroot (C.copyPillared hroot m) ih hC

lemma SegmentConfig.copyConfig_hasRoot {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) (k : ℕ) :
    ∀ P ∈ (C.copyConfig hroot k).probes, HasRoot (C.copyConfig hroot k).segments P := by
  cases k with
  | zero => exact hroot
  | succ m =>
    exact fun P hP ↦
      ⟨(C.copyPillared hroot m).rootRight P hP, (C.copyPillared hroot m).rootRight_isRoot P hP⟩

lemma SegmentConfig.exists_rootRight_lt_copyPillars {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) {k : ℕ}
    {P : Rect2D} (hP : P ∈ (C.copyConfig hroot k).probes) :
    ∃ r : ℝ, P.xMin < r ∧ IsRoot (C.copyConfig hroot k).segments P r ∧
      ∀ j : Fin k, r < (C.copyPillars hroot k P hP j).xMin := by
  cases k with
  | zero => obtain ⟨r, hr⟩ := hroot P hP; exact ⟨r, hr.1, hr, fun j ↦ Fin.elim0 j⟩
  | succ m =>
    exact ⟨(C.copyPillared hroot m).rootRight P hP, (C.copyPillared hroot m).rootRight_gt_xMin P hP,
      (C.copyPillared hroot m).rootRight_isRoot P hP,
      (C.copyPillared hroot m).rootRight_lt_pillars_xMin P hP⟩

lemma SegmentConfig.copyPillars_yMin {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) {k : ℕ}
    {P : Rect2D} (hP : P ∈ (C.copyConfig hroot k).probes) (j : Fin k) :
    (C.copyPillars hroot k P hP j).yMin = P.yMin := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ m => exact (C.copyPillared hroot m).pillars_yMin P hP j

lemma SegmentConfig.copyPillars_yMax {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) {k : ℕ}
    {P : Rect2D} (hP : P ∈ (C.copyConfig hroot k).probes) (j : Fin k) :
    (C.copyPillars hroot k P hP j).yMax = P.yMax := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ m => exact (C.copyPillared hroot m).pillars_yMax P hP j

lemma SegmentConfig.copyPillars_xMax_le {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) {k : ℕ}
    {P : Rect2D} (hP : P ∈ (C.copyConfig hroot k).probes) (j : Fin k) :
    (C.copyPillars hroot k P hP j).xMax ≤ 1 := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ m => exact (C.copyPillared hroot m).pillars_xMax_le P hP j

lemma SegmentConfig.copyPillars_strict_order {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) {k : ℕ}
    {P : Rect2D} (hP : P ∈ (C.copyConfig hroot k).probes) {a b : Fin k} (hab : a < b) :
    (C.copyPillars hroot k P hP b).xMax < (C.copyPillars hroot k P hP a).xMin := by
  cases k with
  | zero => exact Fin.elim0 a
  | succ m => exact (C.copyPillared hroot m).pillars_strict_order P hP hab

lemma SegmentConfig.copyPillars_crossVertically {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) {k : ℕ}
    {P : Rect2D} (hP : P ∈ (C.copyConfig hroot k).probes) (j : Fin k) {S : PlaneSegment}
    (hS : S ∈ hittingSegments (C.copyConfig hroot k).segments (C.copyPillars hroot k P hP j)) :
    S.CrossesVertically (C.copyPillars hroot k P hP j) := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ m => exact (C.copyPillared hroot m).pillars_crossVertically P hP j S hS

lemma SegmentConfig.copyPillars_subset_probe {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) {k : ℕ}
    {P : Rect2D} (hP : P ∈ (C.copyConfig hroot k).probes) (j : Fin k) :
    (C.copyPillars hroot k P hP j).toSet ⊆ P.toSet := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ m => exact (C.copyPillared hroot m).pillars_subset_probe hP j

lemma SegmentConfig.copyPillars_disjoint {C : SegmentConfig}
    (hroot : ∀ P ∈ C.probes, HasRoot C.segments P) {k : ℕ}
    {P : Rect2D} (hP : P ∈ (C.copyConfig hroot k).probes) {a b : Fin k} (hab : a ≠ b) :
    Disjoint (C.copyPillars hroot k P hP a).toSet (C.copyPillars hroot k P hP b).toSet := by
  cases k with
  | zero => exact Fin.elim0 a
  | succ m => exact (C.copyPillared hroot m).pillars_disjoint hP hab

/-- If every $t$-fold colouring of `C.graph` uses at least `s` colours on some probe of `C`,
then for every positive integer `k` and every $t$-fold colouring `φ` of
`(C.copyConfig hroot k).graph`, there exists a probe `P'` of `C.copyConfig hroot k` such that
every pillar of `P'` receives at least `s` colours under `φ`. -/
theorem SegmentConfig.exists_probe_forall_pillar_card_colorsOn_ge
    {C : SegmentConfig} (hroot : ∀ P ∈ C.probes, HasRoot C.segments P)
    {t s k : ℕ} (hk : 1 ≤ k) {α : Type*}
    (hC : ∀ ψ : TFoldColoring C.graph t α,
      ∃ P ∈ C.probes, s ≤ (ψ.colorsOn (C.hittingSub P)).card)
    (φ : TFoldColoring (C.copyConfig hroot k).graph t α) :
    ∃ (P' : Rect2D) (hP' : P' ∈ (C.copyConfig hroot k).probes),
      ∀ j : Fin k,
        s ≤ (φ.colorsOn ((C.copyConfig hroot k).hittingSub
          (C.copyPillars hroot k P' hP' j))).card := by
  cases k with
  | zero => omega
  | succ m =>
    induction m with
    | zero => exact basePillaredConfig_exists_probe_forall_pillar_card_colorsOn_ge hroot hC φ
    | succ m ih =>
      exact stepPillaredConfig_exists_probe_forall_pillar_card_colorsOn_ge hroot
        (ih (Nat.succ_pos _)) hC φ

/-- Transport of the pillar colour-count lower bound across a positive square homothety
`PillaredConfig.scaledCopy`. -/
theorem PillaredConfig.exists_probe_forall_pillar_card_colorsOn_ge_scaledCopy
    {k t s : ℕ} {Pcfg : PillaredConfig k} {α : Type*}
    (R : Rect2D) (hRsq : R.IsSquare) (hRsub : R.toSet ⊆ unitSquare.toSet)
    (hPcfg : ∀ ψ : TFoldColoring Pcfg.config.graph t α,
      ∃ (P : Rect2D) (hP : P ∈ Pcfg.config.probes),
        ∀ j : Fin k, s ≤ (ψ.colorsOn (Pcfg.config.hittingSub (Pcfg.pillars P hP j))).card)
    (φ : TFoldColoring (Pcfg.scaledCopy R hRsq hRsub).config.graph t α) :
    ∃ (Q' : Rect2D) (hQ' : Q' ∈ (Pcfg.scaledCopy R hRsq hRsub).config.probes),
      ∀ j : Fin k,
        s ≤ (φ.colorsOn ((Pcfg.scaledCopy R hRsq hRsub).config.hittingSub
          ((Pcfg.scaledCopy R hRsq hRsub).pillars Q' hQ' j))).card := by
  let e : Pcfg.config.graph ≃g (Pcfg.scaledCopy R hRsq hRsub).config.graph :=
    Pcfg.config.scaledCopyGraphIso R hRsq hRsub
  obtain ⟨Q₀, hQ₀, hcard⟩ := hPcfg (φ.comap e.toHom)
  have hle : (R.scaleRect Q₀).xMax ≤ 1 :=
    (Rect2D.scaleRect_xMax_of_probe (Pcfg.config.probes_isProbe Q₀ hQ₀).1).le.trans
      (Rect2D.bounds_of_subset_unitSquare hRsub).2.1
  let Q' := (R.scaleRect Q₀).rightExtension hle
  have hQ' : Q' ∈ (Pcfg.scaledCopy R hRsq hRsub).config.probes :=
    (SegmentConfig.mem_scaledCopy_probes (C := Pcfg.config) (hRsq := hRsq) (hRsub := hRsub)).mpr
      ⟨Q₀, hQ₀, hle, rfl⟩
  refine ⟨Q', hQ', fun j ↦ (hcard j).trans (Finset.card_le_card fun c hc ↦ ?_)⟩
  rw [TFoldColoring.mem_colorsOn] at hc ⊢
  obtain ⟨v, hv, hcv⟩ := hc
  rw [SegmentConfig.mem_hittingSub] at hv
  refine ⟨e v, ?_, hcv⟩
  rw [SegmentConfig.mem_hittingSub, Pcfg.scaledCopy_pillars_eq hRsq hRsub hQ₀ hQ' rfl j]
  change ((R.scaleSegment v.1).toSet ∩ (R.scaleRect (Pcfg.pillars Q₀ hQ₀ j)).toSet).Nonempty
  rw [R.toSet_scaleSegment, R.toSet_scaleRect, ← Set.image_inter R.homothety_injective,
    Set.image_nonempty]
  exact hv

end CopyConfig

end Papers.arxiv_2309_06072

