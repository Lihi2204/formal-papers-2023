module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Balcerzak, Lubica Hola, Dusan Holy,
   "Properties of equi-Baire 1 and equi-Lebesgue families of functions", arXiv:2304.07824,
   https://arxiv.org/abs/2304.07824v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.VitaliSet
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2304_07824.BaireCharacterizations

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cliquishness, Equi-Cliquishness, Equicontinuity Points, and Counterexamples

This module formalizes Section 6 of Marek Balcerzak, Ľubica Holá, and Dušan Holý,
*Properties of equi-Baire 1 and equi-Lebesgue families of functions* (`arXiv:2304.07824`,
`main.tex`, L505–604).

## Main declarations

- `Papers.arxiv_2304_07824.isCliquish_of_hasLebesgueProperty`: maps with the Lebesgue property
  on a Baire space are cliquish (`Proposition h22`).
- `Papers.arxiv_2304_07824.isCliquish_of_isBaireOne_of_separable`: Baire-class-1 maps from a
  Baire space into a separable pseudometric space are cliquish (`Proposition h2`).
- `Papers.arxiv_2304_07824.isCliquish_iff_dense_continuousAt`: Ewert's characterization of
  cliquish maps on Baire spaces via dense sets of continuity points (`[E]`).
- `Papers.arxiv_2304_07824.equicontinuityPoints_eq_iInter_equicontinuityOpenSet`,
  `Papers.arxiv_2304_07824.isGδ_equicontinuityPoints`,
  `Papers.arxiv_2304_07824.isAlmostEquicontinuous_of_dense_equicontinuityPoints`,
  `Papers.arxiv_2304_07824.isEquiCliquish_of_isAlmostEquicontinuous`,
  `Papers.arxiv_2304_07824.dense_isGδ_equicontinuityPoints_of_isAlmostEquicontinuous`:
  $G_\delta$ structure of equicontinuity points (`[FHT, Lemma 3.2]`) and two-way bridge to
  almost equicontinuity.
- `Papers.arxiv_2304_07824.dense_isGδ_mem_residual_equicontinuityPoints_of_isEquiCliquish`:
  equicontinuity points of an equi-cliquish family on a Baire space form a dense $G_\delta$
  (hence residual) set (`Proposition new`).
- `Papers.arxiv_2304_07824.isEquiCliquish_of_isEquiLebesgue`: equi-Lebesgue families on a Baire
  space are equi-cliquish (`Proposition h11`).
- `Papers.arxiv_2304_07824.dense_isGδ_equicontinuityPoints_of_isEquiLebesgue`,
  `Papers.arxiv_2304_07824.dense_isGδ_equicontinuityPoints_of_isEquiBaireOne_of_separable`:
  residuality of equicontinuity points for equi-Lebesgue and separable-domain equi-Baire 1
  families (`Corollary hl30`).
- `Papers.arxiv_2304_07824.sinInvUnit`,
  `Papers.arxiv_2304_07824.isEquiBaireOne_singleton_sinInvUnit`,
  `Papers.arxiv_2304_07824.not_equicontinuousAt_zero_sinInvUnit`: the topologist's sine curve
  on `[0, 1]` as an equi-Baire 1 singleton not equicontinuous at `0` (`Example 1`).
- `Papers.arxiv_2304_07824.isCliquishAt_of_isQuasiContinuousAt`,
  `Papers.arxiv_2304_07824.isCliquish_of_isQuasiContinuous`,
  `Papers.arxiv_2304_07824.dense_isGδ_continuousAt_of_isQuasiContinuous`,
  `exists_isQuasiContinuous_dense_gdelta_not_nullMeasurable_not_isBaireOne`:
  generic continuity of quasicontinuous maps and Marcus's construction of a quasicontinuous map on
  `[0, 1]` with dense $G_\delta$ continuity points that is neither Lebesgue measurable
  (`NullMeasurable`) nor Baire class 1 (`Example 2`).

## Source correspondence

- `main.tex` (Section 6, L505–604):
  - `Proposition \ref{h2}` (`main.tex:519-522`): `isCliquish_of_isBaireOne_of_separable`.
  - `Proposition \ref{h22}` (`main.tex:526-529`): `isCliquish_of_hasLebesgueProperty`.
  - Ewert `[E]` (`main.tex:531`): `isCliquish_iff_dense_continuousAt`.
  - Lemma `[FHT, Lemma 3.2]` (`main.tex:546-559`):
    `equicontinuityPoints_eq_iInter_equicontinuityOpenSet`, `isGδ_equicontinuityPoints`,
    `isAlmostEquicontinuous_of_dense_equicontinuityPoints`,
    `isEquiCliquish_of_isAlmostEquicontinuous`,
    `dense_isGδ_equicontinuityPoints_of_isAlmostEquicontinuous`.
  - `Proposition \ref{new}` (`main.tex:561-564`):
    `dense_isGδ_mem_residual_equicontinuityPoints_of_isEquiCliquish`.
  - `Proposition \ref{h11}` (`main.tex:570-572`): `isEquiCliquish_of_isEquiLebesgue`.
  - `Corollary \ref{hl30}` (`main.tex:580-585`):
    `dense_isGδ_equicontinuityPoints_of_isEquiLebesgue`,
    `dense_isGδ_equicontinuityPoints_of_isEquiBaireOne_of_separable`.
  - `Example 1` (`main.tex:593-595`): `sinInvUnit`,
    `isEquiBaireOne_singleton_sinInvUnit`, `not_equicontinuousAt_zero_sinInvUnit`.
  - `Example 2` (`main.tex:600-603`): `isCliquishAt_of_isQuasiContinuousAt`,
    `isCliquish_of_isQuasiContinuous`, `dense_isGδ_continuousAt_of_isQuasiContinuous`,
    `exists_isQuasiContinuous_dense_gdelta_not_nullMeasurable_not_isBaireOne`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open PaperLib
open scoped ENNReal

namespace Papers.arxiv_2304_07824

section Cliquishness

/-- Every map `f : X → Y` from a Baire space `X` into a pseudometric space `Y` with the Lebesgue
property is cliquish. -/
theorem isCliquish_of_hasLebesgueProperty {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : HasLebesgueProperty f) : IsCliquish f := by
  refine isCliquish_iff.mpr fun x ↦ isCliquishAt_iff.mpr fun ε hε U hUo hxU ↦ ?_
  obtain ⟨C, hCc, hcov, hdist⟩ :=
    hasLebesgueProperty_iff_forall_dist_le.mp hf (ε / 2) (half_pos hε)
  have : BaireSpace U := hUo.baireSpace
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let F : ℕ → Set U := fun i ↦ ((↑) : U → X) ⁻¹' C i
  have hFc (i : ℕ) : IsClosed (F i) := (hCc i).preimage continuous_subtype_val
  have hFcov : (⋃ i : ℕ, F i) = Set.univ := by
    ext u
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true, F]
    exact mem_iUnion.mp (hcov.ge (mem_univ u.1))
  have hex : ∃ i : ℕ, (interior (F i)).Nonempty := by
    by_contra! hall
    have hmeagre : IsMeagre (Set.univ : Set U) := by
      rw [← hFcov]
      exact isMeagre_iUnion fun i ↦ ((hFc i).isNowhereDense_iff.mpr (hall i)).isMeagre
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty hmeagre
  obtain ⟨i, u₀, hu₀⟩ := hex
  obtain ⟨W, hWo, hW_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := F i))
  refine ⟨W ∩ U, hWo.inter hUo, ⟨u₀.1, by rw [← hW_eq] at hu₀; exact hu₀, u₀.2⟩,
    inter_subset_right, fun p hp q hq ↦ ?_⟩
  have hpF : (⟨p, hp.2⟩ : U) ∈ interior (F i) := by
    rw [← hW_eq]; exact hp.1
  have hqF : (⟨q, hq.2⟩ : U) ∈ interior (F i) := by
    rw [← hW_eq]; exact hq.1
  have hpC : (⟨p, hp.2⟩ : U) ∈ F i := interior_subset hpF
  have hqC : (⟨q, hq.2⟩ : U) ∈ F i := interior_subset hqF
  exact (hdist i p hpC q hqC).trans_lt (half_lt_self hε)

/-- Every Baire-class-1 map `f : X → Y` from a Baire space `X` into a separable pseudometric
space `Y` is cliquish. -/
theorem isCliquish_of_isBaireOne_of_separable {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [PseudoMetricSpace Y] [SeparableSpace Y] {f : X → Y} (hf : Descriptive.IsBaireOne f) :
    IsCliquish f :=
  isCliquish_of_hasLebesgueProperty (hasLebesgueProperty_of_isBaireOne_of_separable hf)

/-- **Ewert's characterization of cliquishness**: on a Baire space `X`, a map `f : X → Y` into a
pseudometric space `Y` is cliquish if and only if its set of continuity points is dense in `X`. -/
theorem isCliquish_iff_dense_continuousAt {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [PseudoMetricSpace Y] {f : X → Y} :
    IsCliquish f ↔ Dense {x : X | ContinuousAt f x} := by
  refine ⟨fun hf ↦ ?_, fun hd ↦ isCliquish_iff.mpr fun x ↦ isCliquishAt_iff.mpr ?_⟩
  · let O : ℕ → Set X := fun n ↦
      equicontinuityOpenSet ({f} : Set (X → Y)) (1 / ((n : ℝ) + 1))
    have hO_open (n : ℕ) : IsOpen (O n) := isOpen_equicontinuityOpenSet _ _
    have hO_dense (n : ℕ) : Dense (O n) := by
      refine dense_iff_inter_open.mpr fun U hUo ⟨x, hxU⟩ ↦ ?_
      obtain ⟨G, hGo, ⟨g₀, hg₀⟩, hGU, hdiam⟩ :=
        isCliquishAt_iff_ediam_le.mp ((isCliquish_iff.mp hf) x)
          (1 / (2 * ((n : ℝ) + 1))) (by positivity) U (hUo.mem_nhds hxU)
      refine ⟨g₀, hGU hg₀, mem_equicontinuityOpenSet_iff.mpr ⟨G, hGo, hg₀, ?_⟩⟩
      rintro _ rfl
      have hlt : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by gcongr; linarith
      exact hdiam.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt)
    have hres : (⋂ n : ℕ, O n) ∈ residual X :=
      countable_iInter_mem.mpr fun n ↦ residual_of_dense_open (hO_open n) (hO_dense n)
    refine (dense_of_mem_residual hres).mono fun x hx ↦ ?_
    change ContinuousAt f x
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨U, hUo, hxU, hdiam⟩ := mem_equicontinuityOpenSet_iff.mp (mem_iInter.mp hx n)
    refine Filter.eventually_of_mem (hUo.mem_nhds hxU) fun y hyU ↦ ?_
    have hed : edist (f y) (f x) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hyU) (mem_image_of_mem f hxU)).trans_lt
        (hdiam f rfl)
    rw [edist_dist] at hed
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed).trans hn
  · intro ε hε U hUo hxU
    obtain ⟨z, hzU, hzcont⟩ := dense_iff_inter_open.mp hd U hUo ⟨x, hxU⟩
    change ContinuousAt f z at hzcont
    obtain ⟨W, hWsub, hWo, hzW⟩ :=
      mem_nhds_iff.mp
        (tendsto_nhds.mp hzcont (ball (f z) (ε / 2)) isOpen_ball (mem_ball_self (half_pos hε)))
    refine ⟨U ∩ W, hUo.inter hWo, ⟨z, hzU, hzW⟩, inter_subset_left, fun p hp q hq ↦ ?_⟩
    have hpz : dist (f p) (f z) < ε / 2 := mem_ball.mp (hWsub hp.2)
    have hqz : dist (f q) (f z) < ε / 2 := mem_ball.mp (hWsub hq.2)
    linarith [dist_triangle_right (f p) (f q) (f z)]

end Cliquishness

section EquicontinuityPointsAndEquiCliquish

private lemma equicontinuousAt_iff_dist {ι X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {F : ι → X → Y} {x : X} :
    EquicontinuousAt F x ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, ∀ i : ι, dist (F i y) (F i x) < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h u hu ↦ ?_⟩
  · filter_upwards [h _ (Metric.dist_mem_uniformity hε)] with y hy i
    rw [dist_comm]
    exact hy i
  · obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hu
    filter_upwards [h ε hε] with y hy i
    exact hsub (by rw [dist_comm]; exact hy i)

private lemma equicontinuousAt_singleton_iff {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {x : X} :
    ({f} : Set (X → Y)).EquicontinuousAt x ↔ ContinuousAt f x := by
  rw [Set.EquicontinuousAt, equicontinuousAt_iff_dist]
  refine ⟨fun h ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · filter_upwards [h ε hε] with y hy using hy ⟨f, rfl⟩
  · filter_upwards [Metric.tendsto_nhds.mp h ε hε] with y hy g
    have hgf : g.1 = f := mem_singleton_iff.mp g.2
    rw [hgf]
    exact hy

/-- The set `equicontinuityPoints ℱ` of equicontinuity points of a family `ℱ : Set (X → Y)` equals
the countable intersection `⋂ n : ℕ, equicontinuityOpenSet ℱ (1 / (n + 1))`. -/
theorem equicontinuityPoints_eq_iInter_equicontinuityOpenSet {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] (ℱ : Set (X → Y)) :
    equicontinuityPoints ℱ = ⋂ n : ℕ, equicontinuityOpenSet ℱ (1 / ((n : ℝ) + 1)) := by
  ext x
  simp only [mem_equicontinuityPoints_iff, Set.EquicontinuousAt, equicontinuousAt_iff_dist,
    mem_iInter, mem_equicontinuityOpenSet_iff]
  refine ⟨fun hx n ↦ ?_, fun h ε hε ↦ ?_⟩
  · have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨U, hUnhds, hUdist⟩ :=
      Filter.eventually_iff_exists_mem.mp (hx (1 / (4 * ((n : ℝ) + 1))) (by positivity))
    obtain ⟨W, hWU, hWo, hxW⟩ := _root_.mem_nhds_iff.mp hUnhds
    refine ⟨W, hWo, hxW, fun f hf ↦ ?_⟩
    have hle : Metric.ediam (f '' W) ≤ ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1))) := by
      refine (ediam_le_ofReal_iff (by positivity)).mpr ?_
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
      have h1 : dist (f y₁) (f x) < 1 / (4 * ((n : ℝ) + 1)) :=
        hUdist y₁ (hWU hy₁) ⟨f, hf⟩
      have h2 : dist (f y₂) (f x) < 1 / (4 * ((n : ℝ) + 1)) :=
        hUdist y₂ (hWU hy₂) ⟨f, hf⟩
      have hsum : 1 / (4 * ((n : ℝ) + 1)) + 1 / (4 * ((n : ℝ) + 1)) =
          1 / (2 * ((n : ℝ) + 1)) := by field_simp; ring
      linarith [dist_triangle_right (f y₁) (f y₂) (f x)]
    have hlt : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by gcongr; linarith
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hlt)
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨U, hUo, hxU, hdiam⟩ := h n
    refine Filter.eventually_of_mem (hUo.mem_nhds hxU) fun y hy g ↦ ?_
    have hed : edist (g.1 y) (g.1 x) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      (Metric.edist_le_ediam_of_mem (mem_image_of_mem g.1 hy)
        (mem_image_of_mem g.1 hxU)).trans_lt (hdiam g.1 g.2)
    rw [edist_dist] at hed
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed).trans hn

/-- For any family `ℱ : Set (X → Y)` from a topological space into a pseudometric space,
`equicontinuityPoints ℱ` is a $G_\delta$ set. -/
theorem isGδ_equicontinuityPoints {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) : IsGδ (equicontinuityPoints ℱ) := by
  rw [equicontinuityPoints_eq_iInter_equicontinuityOpenSet]
  exact IsGδ.iInter_of_isOpen fun n ↦ isOpen_equicontinuityOpenSet ℱ _

/-- If `equicontinuityPoints ((↑) '' G)` is dense in `X`, then `G : Set C(X, M)` is almost
equicontinuous. -/
theorem isAlmostEquicontinuous_of_dense_equicontinuityPoints {X M : Type*} [TopologicalSpace X]
    [UniformSpace M] {G : Set C(X, M)} (hd : Dense (equicontinuityPoints ((↑) '' G))) :
    IsAlmostEquicontinuous G := by
  refine isAlmostEquicontinuous_iff.mpr ⟨equicontinuityPoints ((↑) '' G), hd, fun x hx ↦ ?_⟩
  rw [mem_equicontinuityPoints_iff] at hx
  have hsub : EquicontinuousAt (fun (g : G) (y : X) ↦ g.1 y) x :=
    hx.comp (fun g : G ↦ ⟨g.1, mem_image_of_mem _ g.2⟩)
  exact hsub.equicontinuousWithinAt _

/-- Every almost equicontinuous family `G : Set C(X, M)` of continuous maps into a pseudometric
space is equi-cliquish. -/
theorem isEquiCliquish_of_isAlmostEquicontinuous {X M : Type*} [TopologicalSpace X]
    [PseudoMetricSpace M] {G : Set C(X, M)} (hG : IsAlmostEquicontinuous G) :
    IsEquiCliquish (((↑) : C(X, M) → X → M) '' G) := by
  obtain ⟨D, hD, heqD⟩ := isAlmostEquicontinuous_iff.mp hG
  refine isEquiCliquish_iff.mpr fun x ↦ isEquiCliquishAt_iff_isOpen.mpr fun ε hε U hUo hxU ↦ ?_
  obtain ⟨d, hdU, hdD⟩ := dense_iff_inter_open.mp hD U hUo ⟨x, hxU⟩
  have heqd : EquicontinuousWithinAt (fun (g : G) (y : X) ↦ g.1 y) D d := heqD d hdD
  rw [EquicontinuousWithinAt] at heqd
  have hmem : ∀ᶠ y in 𝓝[D] d, ∀ g : G, dist (g.1 y) (g.1 d) < ε / 4 := by
    filter_upwards [heqd _ (Metric.dist_mem_uniformity (by positivity : 0 < ε / 4))] with y hy g
    rw [dist_comm]
    exact hy g
  obtain ⟨V₀, hV₀sub, hV₀o, hdV₀⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmem)
  let V : Set X := U ∩ V₀
  have hVo : IsOpen V := hUo.inter hV₀o
  have hdV : d ∈ V := ⟨hdU, hdV₀⟩
  refine ⟨V, hVo, ⟨d, hdV⟩, inter_subset_left, ?_⟩
  rintro _ ⟨g, hgG, rfl⟩
  refine (ediam_le_ofReal_iff hε.le).mpr ?_
  rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
  have hbound {y : X} (hy : y ∈ V) : dist (g y) (g d) ≤ ε / 4 := by
    have hy_cl : y ∈ closure (V ∩ D) := _root_.mem_closure_iff.mpr fun W hWo hyW ↦ by
      obtain ⟨z, ⟨hzW, hzV⟩, hzD⟩ :=
        dense_iff_inter_open.mp hD (W ∩ V) (hWo.inter hVo) ⟨y, hyW, hy⟩
      exact ⟨z, hzW, hzV, hzD⟩
    have hcont : Continuous fun z : X ↦ dist (g z) (g d) :=
      g.continuous.dist continuous_const
    refine (isClosed_le hcont continuous_const).closure_subset_iff.mpr ?_ hy_cl
    rintro z ⟨hzV, hzD⟩
    exact (hV₀sub hzV.2 hzD ⟨g, hgG⟩).le
  linarith [dist_triangle_right (g y₁) (g y₂) (g d), hbound hy₁, hbound hy₂]

/-- If `ℱ : Set (X → Y)` is an equi-cliquish family of functions from a Baire space `X` into a
pseudometric space `Y`, then `equicontinuityPoints ℱ` is dense, $G_\delta$, and residual in `X`.
-/
theorem dense_isGδ_mem_residual_equicontinuityPoints_of_isEquiCliquish {X Y : Type*}
    [TopologicalSpace X] [BaireSpace X] [PseudoMetricSpace Y] {ℱ : Set (X → Y)}
    (hℱ : IsEquiCliquish ℱ) :
    Dense (equicontinuityPoints ℱ) ∧ IsGδ (equicontinuityPoints ℱ) ∧
      equicontinuityPoints ℱ ∈ residual X := by
  have hdense_open (ε : ℝ) (hε : 0 < ε) : Dense (equicontinuityOpenSet ℱ ε) := by
    refine dense_iff_inter_open.mpr fun U hUo ⟨x, hxU⟩ ↦ ?_
    obtain ⟨G, hGo, ⟨g₀, hg₀⟩, hGU, hdiam⟩ :=
      isEquiCliquishAt_iff_isOpen.mp ((isEquiCliquish_iff.mp hℱ) x) (ε / 2) (half_pos hε)
        U hUo hxU
    refine ⟨g₀, hGU hg₀, mem_equicontinuityOpenSet_iff.mpr ⟨G, hGo, hg₀, fun f hf ↦ ?_⟩⟩
    exact (hdiam f hf).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  have hres : equicontinuityPoints ℱ ∈ residual X := by
    rw [equicontinuityPoints_eq_iInter_equicontinuityOpenSet]
    exact countable_iInter_mem.mpr fun n ↦
      residual_of_dense_open (isOpen_equicontinuityOpenSet ℱ _) (hdense_open _ (by positivity))
  exact ⟨dense_of_mem_residual hres, isGδ_equicontinuityPoints ℱ, hres⟩

/-- On a Baire space `X`, any almost equicontinuous family `G : Set C(X, M)` into a pseudometric
space `M` has dense $G_\delta$ (and residual) equicontinuity points. -/
theorem dense_isGδ_equicontinuityPoints_of_isAlmostEquicontinuous {X M : Type*}
    [TopologicalSpace X] [BaireSpace X] [PseudoMetricSpace M] {G : Set C(X, M)}
    (hG : IsAlmostEquicontinuous G) :
    Dense (equicontinuityPoints (((↑) : C(X, M) → X → M) '' G)) ∧
      IsGδ (equicontinuityPoints (((↑) : C(X, M) → X → M) '' G)) ∧
      equicontinuityPoints (((↑) : C(X, M) → X → M) '' G) ∈ residual X :=
  dense_isGδ_mem_residual_equicontinuityPoints_of_isEquiCliquish
    (isEquiCliquish_of_isAlmostEquicontinuous hG)

/-- Every equi-Lebesgue family `ℱ : Set (X → Y)` on a Baire space `X` is equi-cliquish. -/
theorem isEquiCliquish_of_isEquiLebesgue {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [PseudoMetricSpace Y] {ℱ : Set (X → Y)} (hℱ : IsEquiLebesgue ℱ) : IsEquiCliquish ℱ := by
  refine isEquiCliquish_iff.mpr fun x ↦ isEquiCliquishAt_iff_isOpen.mpr fun ε hε U hUo hxU ↦ ?_
  obtain ⟨C, hCc, hcov, hdiam⟩ := isEquiLebesgue_iff.mp hℱ ε hε
  have : BaireSpace U := hUo.baireSpace
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let F : ℕ → Set U := fun i ↦ ((↑) : U → X) ⁻¹' C i
  have hFc (i : ℕ) : IsClosed (F i) := (hCc i).preimage continuous_subtype_val
  have hFcov : (⋃ i : ℕ, F i) = Set.univ := by
    ext u
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true, F]
    exact mem_iUnion.mp (hcov.ge (mem_univ u.1))
  have hex : ∃ i : ℕ, (interior (F i)).Nonempty := by
    by_contra! hall
    have hmeagre : IsMeagre (Set.univ : Set U) := by
      rw [← hFcov]
      exact isMeagre_iUnion fun i ↦ ((hFc i).isNowhereDense_iff.mpr (hall i)).isMeagre
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty hmeagre
  obtain ⟨i, u₀, hu₀⟩ := hex
  obtain ⟨W, hWo, hW_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := F i))
  have hsub : W ∩ U ⊆ C i := fun p hp ↦ by
    have hpF : (⟨p, hp.2⟩ : U) ∈ interior (F i) := by rw [← hW_eq]; exact hp.1
    have hpC : (⟨p, hp.2⟩ : U) ∈ F i := interior_subset hpF
    exact hpC
  refine ⟨W ∩ U, hWo.inter hUo, ⟨u₀.1, by rw [← hW_eq] at hu₀; exact hu₀, u₀.2⟩,
    inter_subset_right, fun f hf ↦ ?_⟩
  exact (Metric.ediam_mono (image_mono hsub)).trans (hdiam i f hf)

/-- For every equi-Lebesgue family `ℱ : Set (X → Y)` on a Baire space `X`, `equicontinuityPoints ℱ`
is dense, $G_\delta$, and residual in `X`. -/
theorem dense_isGδ_equicontinuityPoints_of_isEquiLebesgue {X Y : Type*} [TopologicalSpace X]
    [BaireSpace X] [PseudoMetricSpace Y] {ℱ : Set (X → Y)} (hℱ : IsEquiLebesgue ℱ) :
    Dense (equicontinuityPoints ℱ) ∧ IsGδ (equicontinuityPoints ℱ) ∧
      equicontinuityPoints ℱ ∈ residual X :=
  dense_isGδ_mem_residual_equicontinuityPoints_of_isEquiCliquish
    (isEquiCliquish_of_isEquiLebesgue hℱ)

/-- For every equi-Baire 1 family `ℱ : Set (X → Y)` on a separable Baire pseudometric space `X`,
`equicontinuityPoints ℱ` is dense, $G_\delta$, and residual in `X`. -/
theorem dense_isGδ_equicontinuityPoints_of_isEquiBaireOne_of_separable {X Y : Type*}
    [PseudoMetricSpace X] [BaireSpace X] [SeparableSpace X] [PseudoMetricSpace Y]
    {ℱ : Set (X → Y)} (hℱ : IsEquiBaireOne ℱ) :
    Dense (equicontinuityPoints ℱ) ∧ IsGδ (equicontinuityPoints ℱ) ∧
      equicontinuityPoints ℱ ∈ residual X :=
  dense_isGδ_equicontinuityPoints_of_isEquiLebesgue
    (isEquiLebesgue_of_isEquiBaireOne_of_separable hℱ)

end EquicontinuityPointsAndEquiCliquish

section Example1TopologistsSine

/-- Topologist's sine function `f : [0, 1] → ℝ` defined by `f(0) = 0` and `f(x) = sin(1/x)` for
`x ≠ 0`. -/
@[expose] noncomputable def sinInvUnit (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  if x.1 = 0 then 0 else Real.sin (1 / x.1)

/-- Definitional unfolding of `sinInvUnit`. -/
theorem sinInvUnit_def (x : Set.Icc (0 : ℝ) 1) :
    sinInvUnit x = if x.1 = 0 then 0 else Real.sin (1 / x.1) :=
  rfl

/-- Evaluation of `sinInvUnit` at `0`. -/
@[simp, grind =]
theorem sinInvUnit_zero : sinInvUnit 0 = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `sinInvUnit` away from `0`. -/
@[simp, grind =]
theorem sinInvUnit_of_ne_zero {x : Set.Icc (0 : ℝ) 1} (hx : x.1 ≠ 0) :
    sinInvUnit x = Real.sin (1 / x.1) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- The singleton `{sinInvUnit}` on `[0, 1]` is equi-Baire 1. -/
theorem isEquiBaireOne_singleton_sinInvUnit :
    IsEquiBaireOne ({sinInvUnit} : Set (Set.Icc (0 : ℝ) 1 → ℝ)) := by
  have hb1 : Descriptive.IsBaireOne sinInvUnit := by
    refine Descriptive.isBaireOne_iff.mpr fun V hVo ↦ ?_
    let U : Set (Set.Icc (0 : ℝ) 1) := {x | x.1 ≠ 0}
    have hUo : IsOpen U := isOpen_ne.preimage continuous_subtype_val
    have hcontU : ContinuousOn sinInvUnit U := by
      have hg : ContinuousOn (fun x : Set.Icc (0 : ℝ) 1 ↦ Real.sin (1 / x.1)) U :=
        Real.continuous_sin.comp_continuousOn
          (continuousOn_const.div continuous_subtype_val.continuousOn fun _ hx ↦ hx)
      exact hg.congr fun x hx ↦ sinInvUnit_of_ne_zero hx
    have hopen_inter : IsOpen (U ∩ sinInvUnit ⁻¹' V) :=
      hcontU.isOpen_inter_preimage hUo hVo
    by_cases h0 : (0 : ℝ) ∈ V
    · have heq : sinInvUnit ⁻¹' V =
          ({⟨0, left_mem_Icc.mpr zero_le_one⟩} : Set (Set.Icc (0 : ℝ) 1)) ∪
            (U ∩ sinInvUnit ⁻¹' V) := by
        ext x
        refine ⟨fun hxV ↦ ?_, fun hxV ↦ ?_⟩
        · by_cases hx : x.1 = 0
          · exact Or.inl (Subtype.ext hx)
          · exact Or.inr ⟨hx, hxV⟩
        · rcases hxV with rfl | ⟨_, hxV⟩
          · simp [sinInvUnit_zero, h0]
          · exact hxV
      rw [heq]
      have hsing : Descriptive.IsBoldfaceSigma0 2
          ({⟨0, left_mem_Icc.mpr zero_le_one⟩} : Set (Set.Icc (0 : ℝ) 1)) :=
        Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr
          ⟨fun _ ↦ {⟨0, left_mem_Icc.mpr zero_le_one⟩}, fun _ ↦ isClosed_singleton,
            (Set.iUnion_const _).symm⟩
      exact hsing.union hopen_inter.isBoldfaceSigma0_two
    · have heq : sinInvUnit ⁻¹' V = U ∩ sinInvUnit ⁻¹' V := by
        ext x
        refine ⟨fun hxV ↦ ⟨fun hx ↦ ?_, hxV⟩, fun h ↦ h.2⟩
        have hx0 : x = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hx
        rw [hx0] at hxV
        simp [sinInvUnit_zero, h0] at hxV
      rw [heq]
      exact hopen_inter.isBoldfaceSigma0_two
  exact isEquiBaireOne_singleton_iff.mpr
    (hasLTZProperty_of_isBaireOne_of_separable hb1)

/-- The singleton `{sinInvUnit}` is not equicontinuous at `0`. -/
theorem not_equicontinuousAt_zero_sinInvUnit :
    ¬ ({sinInvUnit} : Set (Set.Icc (0 : ℝ) 1 → ℝ)).EquicontinuousAt
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
  intro heq
  have hcont : ContinuousAt sinInvUnit ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
    equicontinuousAt_singleton_iff.mp heq
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by positivity)
  have hmin : 0 < min δ 1 := lt_min hδpos zero_lt_one
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * Real.pi * min δ 1))
  set denom : ℝ := 2 * Real.pi * ((n : ℝ) + 1) + Real.pi / 2
  have hdenom_gt : 1 / min δ 1 < denom := by
    have hmul : 1 / min δ 1 < 2 * Real.pi * (n : ℝ) := by
      have h1 : 1 / min δ 1 = 2 * Real.pi * (1 / (2 * Real.pi * min δ 1)) := by
        field_simp
      rw [h1]
      exact mul_lt_mul_of_pos_left hn (by positivity)
    dsimp only [denom]
    nlinarith
  have hdenom_pos : 0 < denom := (one_div_pos.mpr hmin).trans hdenom_gt
  set t : ℝ := 1 / denom
  have ht_pos : 0 < t := one_div_pos.mpr hdenom_pos
  have ht_lt_min : t < min δ 1 := by
    rw [one_div_lt hdenom_pos hmin]
    exact hdenom_gt
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ht_pos.le, (ht_lt_min.trans_le (min_le_right _ _)).le⟩
  have hdist_lt : dist (⟨t, ht_mem⟩ : Set.Icc (0 : ℝ) 1)
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ht_lt_min.trans_le (min_le_left _ _)
  have hsin : sinInvUnit ⟨t, ht_mem⟩ = 1 := by
    rw [sinInvUnit_of_ne_zero ht_pos.ne']
    have hinv : 1 / t = Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      simp only [t, denom, one_div_one_div, Nat.cast_add, Nat.cast_one]
      ring
    rw [hinv, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hbad := hδ hdist_lt
  simp [hsin, sinInvUnit_zero] at hbad
  linarith

end Example1TopologistsSine

section Example2QuasiContinuousMarcus

/-- Every point of quasicontinuity into a pseudometric space is a point of cliquishness. -/
theorem isCliquishAt_of_isQuasiContinuousAt {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {x : X} (hf : IsQuasiContinuousAt f x) :
    IsCliquishAt f x := by
  refine isCliquishAt_iff.mpr fun ε hε U hUo hxU ↦ ?_
  obtain ⟨G, hGo, hGne, hGU, hGV⟩ :=
    isQuasiContinuousAt_iff.mp hf U hUo hxU
      (Metric.ball (f x) (ε / 2)) isOpen_ball (mem_ball_self (half_pos hε))
  refine ⟨G, hGo, hGne, hGU, fun p hp q hq ↦ ?_⟩
  have hp' : dist (f p) (f x) < ε / 2 := mem_ball.mp (hGV (mem_image_of_mem f hp))
  have hq' : dist (f q) (f x) < ε / 2 := mem_ball.mp (hGV (mem_image_of_mem f hq))
  linarith [dist_triangle_right (f p) (f q) (f x)]

/-- Every quasicontinuous map into a pseudometric space is cliquish. -/
theorem isCliquish_of_isQuasiContinuous {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : IsQuasiContinuous f) : IsCliquish f :=
  isCliquish_iff.mpr fun x ↦ isCliquishAt_of_isQuasiContinuousAt (isQuasiContinuous_iff.mp hf x)

/-- Every quasicontinuous map from a Baire space into a pseudometric space is continuous at every
point of a dense $G_\delta$ subset. -/
theorem dense_isGδ_continuousAt_of_isQuasiContinuous {X Y : Type*} [TopologicalSpace X]
    [BaireSpace X] [PseudoMetricSpace Y] {f : X → Y} (hf : IsQuasiContinuous f) :
    Dense {x : X | ContinuousAt f x} ∧ IsGδ {x : X | ContinuousAt f x} := by
  refine ⟨isCliquish_iff_dense_continuousAt.mp (isCliquish_of_isQuasiContinuous hf), ?_⟩
  have heq : {x : X | ContinuousAt f x} = equicontinuityPoints ({f} : Set (X → Y)) := by
    ext x
    simp [equicontinuousAt_singleton_iff]
  rw [heq]
  exact isGδ_equicontinuityPoints ({f} : Set (X → Y))

/-- **Marcus's quasicontinuous non-measurable example**: there exists a quasicontinuous function
`f : [0, 1] → ℝ` whose continuity points form a dense $G_\delta$ set, yet `f` is neither Lebesgue
measurable (`NullMeasurable f volume`), Borel measurable (`Measurable f`), nor Baire class 1
(`Descriptive.IsBaireOne f`). -/
theorem exists_isQuasiContinuous_dense_gdelta_not_nullMeasurable_not_isBaireOne :
    ∃ f : Set.Icc (0 : ℝ) 1 → ℝ,
      IsQuasiContinuous f ∧
      Dense {x : Set.Icc (0 : ℝ) 1 | ContinuousAt f x} ∧
      IsGδ {x : Set.Icc (0 : ℝ) 1 | ContinuousAt f x} ∧
      ¬ NullMeasurable f volume ∧
      ¬ Measurable f ∧
      ¬ Descriptive.IsBaireOne f := by
  classical
  obtain ⟨q, hq_surj⟩ := exists_surjective_nat ℚ
  let r : ℕ → ℝ := fun n ↦
    min (1 / (8 * (2 : ℝ) ^ n)) (min (q n : ℝ) (1 - (q n : ℝ)))
  let J : ℕ → Set ℝ := fun n ↦
    if (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then Metric.ball (q n : ℝ) (r n) else ∅
  have hJo (n : ℕ) : IsOpen (J n) := by
    dsimp only [J]; split_ifs; exacts [isOpen_ball, isOpen_empty]
  have hJ_sub (n : ℕ) : J n ⊆ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [J]
    split_ifs with hqn
    · intro y hy
      rw [mem_ball, Real.dist_eq, abs_lt] at hy
      have hr1 : r n ≤ (q n : ℝ) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hr2 : r n ≤ 1 - (q n : ℝ) :=
        (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    · exact empty_subset _
  let U : Set ℝ := ⋃ n : ℕ, J n
  have hUo : IsOpen U := isOpen_iUnion hJo
  have hU_sub_Ioo : U ⊆ Set.Ioo (0 : ℝ) 1 := iUnion_subset hJ_sub
  have hU_sub_Icc : U ⊆ Set.Icc (0 : ℝ) 1 := hU_sub_Ioo.trans Ioo_subset_Icc_self
  have hrat_mem_U {a : ℚ} (ha : (a : ℝ) ∈ Set.Ioo (0 : ℝ) 1) : (a : ℝ) ∈ U := by
    obtain ⟨n, rfl⟩ := hq_surj a
    refine mem_iUnion.mpr ⟨n, ?_⟩
    dsimp only [J]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h]
    refine mem_ball_self (lt_min (by positivity) (lt_min ha.1 ?_))
    linarith [ha.2]
  have hIcc_sub_closure_U : Set.Icc (0 : ℝ) 1 ⊆ closure U := by
    intro x hx
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    have hlt : max (0 : ℝ) (x - ε) < min (1 : ℝ) (x + ε) := by
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨zero_lt_one, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
    obtain ⟨y, hy1, hy2⟩ := exists_between hlt
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hy2
    have haIoo : (a : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(le_max_left _ _).trans_lt (hy1.trans ha1), ha2.trans_le (min_le_left _ _)⟩
    refine ⟨(a : ℝ), hrat_mem_U haIoo, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 : x - ε < (a : ℝ) := (le_max_right _ _).trans_lt (hy1.trans ha1)
    have h2 : (a : ℝ) < x + ε := ha2.trans_le (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hU_vol : volume U ≤ ENNReal.ofReal (1 / 2) := by
    have hJ_vol (n : ℕ) : volume (J n) ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) := by
      dsimp only [J]
      split_ifs with hqn
      · rw [Real.volume_ball]
        refine ENNReal.ofReal_le_ofReal ?_
        have hr : r n ≤ 1 / (8 * (2 : ℝ) ^ n) := min_le_left _ _
        have hpow : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := one_div_pow 2 n
        have halg : 2 * (1 / (8 * (2 : ℝ) ^ n)) = (1 / 4 : ℝ) * (1 / (2 : ℝ) ^ n) := by ring
        rw [hpow, ← halg]
        linarith
      · simp
    calc volume U ≤ ∑' n : ℕ, volume (J n) := measure_iUnion_le J
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) :=
          tsum_le_tsum hJ_vol
      _ = ENNReal.ofReal (∑' n : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _)]
      _ = ENNReal.ofReal (1 / 2) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
          norm_num
  let K : Set ℝ := Set.Icc (0 : ℝ) 1 \ U
  have hKc : IsClosed K := isClosed_Icc.sdiff hUo
  have hK_sub : K ⊆ Set.Icc (0 : ℝ) 1 := sdiff_subset
  have hKU_union : K ∪ U = Set.Icc (0 : ℝ) 1 := sdiff_union_of_subset hU_sub_Icc
  have hKU_disj : Disjoint K U := disjoint_sdiff_self_left
  have hK_vol_pos : 0 < volume K := by
    have h1 : volume (Set.Icc (0 : ℝ) 1) = volume K + volume U := by
      rw [← hKU_union, measure_union hKU_disj hUo.measurableSet]
    rw [Real.volume_Icc, sub_zero] at h1
    by_contra! hK0
    rw [nonpos_iff_eq_zero] at hK0
    rw [hK0, zero_add] at h1
    have hle : ENNReal.ofReal 1 ≤ ENNReal.ofReal (1 / 2) := by rw [h1]; exact hU_vol
    have hle' : (1 : ℝ) ≤ 1 / 2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle
    linarith
  have hK_ne : K.Nonempty := nonempty_of_measure_ne_zero hK_vol_pos.ne'
  have hex_q₀ : ∃ q₀ : ℚ, 0 < volume (K ∩ (· + (q₀ : ℝ)) '' Descriptive.vitaliSetIco) := by
    by_contra! hall
    simp only [nonpos_iff_eq_zero] at hall
    have hcov : K = ⋃ q₀ : ℚ, (K ∩ (· + (q₀ : ℝ)) '' Descriptive.vitaliSetIco) := by
      rw [← inter_iUnion, Descriptive.isVitaliSet_vitaliSetIco.iUnion_image_add_rat, inter_univ]
    have hK0 : volume K = 0 := by
      rw [hcov, measure_iUnion_null_iff]
      exact hall
    exact hK_vol_pos.ne' hK0
  obtain ⟨q₀, hP_pos⟩ := hex_q₀
  let P : Set ℝ := K ∩ (· + (q₀ : ℝ)) '' Descriptive.vitaliSetIco
  have hPK : P ⊆ K := inter_subset_left
  have hP_vit : Descriptive.IsPartialVitaliSet P :=
    (Descriptive.isVitaliSet_vitaliSetIco.isPartialVitaliSet.image_add_right
      (q₀ : ℝ)).mono inter_subset_right
  have hP_not_nullMeas : ¬ NullMeasurableSet P volume :=
    hP_vit.not_nullMeasurableSet_of_volume_pos hP_pos
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦
    if (x : ℝ) ∈ K then (if (x : ℝ) ∈ P then 1 else 0)
    else (1 + Real.sin (1 / Metric.infDist (x : ℝ) K)) / 2
  have hcont_U : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ U → ContinuousAt f x := by
    intro x hxU
    have hx_notK : (x : ℝ) ∉ K := Set.disjoint_right.mp hKU_disj hxU
    let g : Set.Icc (0 : ℝ) 1 → ℝ := fun y ↦
      (1 + Real.sin (1 / Metric.infDist (y : ℝ) K)) / 2
    have hinf_ne : Metric.infDist (x : ℝ) K ≠ 0 := by
      rwa [ne_eq, ← hKc.mem_iff_infDist_zero hK_ne]
    have hcont_g : ContinuousAt g x := by
      have hinf_cont : Continuous fun y : Set.Icc (0 : ℝ) 1 ↦ Metric.infDist (y : ℝ) K :=
        (Metric.continuous_infDist_pt K).comp continuous_subtype_val
      exact ((continuousAt_const.add
        (Real.continuous_sin.continuousAt.comp
          (continuousAt_const.div hinf_cont.continuousAt hinf_ne))).div_const 2)
    refine hcont_g.congr ?_
    refine Filter.eventually_of_mem ((hUo.preimage continuous_subtype_val).mem_nhds hxU) ?_
    intro y hyU
    have hy_notK : (y : ℝ) ∉ K := Set.disjoint_right.mp hKU_disj hyU
    simp [f, g, hy_notK]
  have hqc : IsQuasiContinuous f := by
    refine isQuasiContinuous_iff.mpr fun x ↦
      isQuasiContinuousAt_iff.mpr fun W hWo hxW V hVo hfxV ↦ ?_
    by_cases hxU : (x : ℝ) ∈ U
    · exact isQuasiContinuousAt_iff.mp
        (isQuasiContinuousAt_of_continuousAt (hcont_U x hxU)) W hWo hxW V hVo hfxV
    · have hxK : (x : ℝ) ∈ K := ⟨x.2, hxU⟩
      obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hWo x hxW
      obtain ⟨u, huU, hux⟩ := Metric.mem_closure_iff.mp (hIcc_sub_closure_U x.2) (r / 2)
        (half_pos hrpos)
      have hu_notK : u ∉ K := Set.disjoint_right.mp hKU_disj huU
      have hdu_pos : 0 < Metric.infDist u K := by
        refine lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm ?_)
        rwa [ne_eq, ← hKc.mem_iff_infDist_zero hK_ne]
      have hdx_zero : Metric.infDist (x : ℝ) K = 0 :=
        Metric.infDist_zero_of_mem hxK
      have hex_val (c : ℝ) (hc : c = 1 ∨ c = -1) :
          ∃ s ∈ Set.Ioo (0 : ℝ) (Metric.infDist u K), Real.sin (1 / s) = c := by
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * Real.pi * Metric.infDist u K))
        have hmul : 1 / Metric.infDist u K < 2 * Real.pi * (n : ℝ) := by
          have h1 : 1 / Metric.infDist u K =
              2 * Real.pi * (1 / (2 * Real.pi * Metric.infDist u K)) := by field_simp
          rw [h1]
          exact mul_lt_mul_of_pos_left hn (by positivity)
        rcases hc with rfl | rfl
        · set denom : ℝ := 2 * Real.pi * ((n : ℝ) + 1) + Real.pi / 2
          have hgt : 1 / Metric.infDist u K < denom := by dsimp only [denom]; nlinarith
          have hdp : 0 < denom := (one_div_pos.mpr hdu_pos).trans hgt
          refine ⟨1 / denom, ⟨one_div_pos.mpr hdp, (one_div_lt hdp hdu_pos).mpr hgt⟩, ?_⟩
          have hinv : 1 / (1 / denom) = Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
            simp only [denom, one_div_one_div, Nat.cast_add, Nat.cast_one]; ring
          rw [hinv, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
        · set denom : ℝ := 2 * Real.pi * ((n : ℝ) + 1) + 3 * Real.pi / 2
          have hgt : 1 / Metric.infDist u K < denom := by dsimp only [denom]; nlinarith
          have hdp : 0 < denom := (one_div_pos.mpr hdu_pos).trans hgt
          refine ⟨1 / denom, ⟨one_div_pos.mpr hdp, (one_div_lt hdp hdu_pos).mpr hgt⟩, ?_⟩
          have hinv : 1 / (1 / denom) =
              -(Real.pi / 2) + ((n + 2 : ℕ) : ℝ) * (2 * Real.pi) := by
            simp only [denom, one_div_one_div, Nat.cast_add, Nat.cast_ofNat]
            ring
          rw [hinv, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
      have hc_ex : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ (1 + c) / 2 = f x := by
        by_cases hxP : (x : ℝ) ∈ P
        · exact ⟨1, Or.inl rfl, by simp [f, hxK, hxP]⟩
        · exact ⟨-1, Or.inr rfl, by simp [f, hxK, hxP]⟩
      obtain ⟨c, hc1, hcfx⟩ := hc_ex
      obtain ⟨s, hsIoo, hsin_s⟩ := hex_val c hc1
      have hex_t : ∃ t ∈ Set.Icc (min u (x : ℝ)) (max u (x : ℝ)),
          Metric.infDist t K = s := by
        rcases le_total u (x : ℝ) with hux_le | hxu_le
        · rw [min_eq_left hux_le, max_eq_right hux_le]
          have hs_mem : s ∈ Set.Icc (Metric.infDist (x : ℝ) K) (Metric.infDist u K) :=
            ⟨by rw [hdx_zero]; exact hsIoo.1.le, hsIoo.2.le⟩
          exact intermediate_value_Icc' hux_le (Metric.continuous_infDist_pt K).continuousOn hs_mem
        · rw [min_eq_right hxu_le, max_eq_left hxu_le]
          have hs_mem : s ∈ Set.Icc (Metric.infDist (x : ℝ) K) (Metric.infDist u K) :=
            ⟨by rw [hdx_zero]; exact hsIoo.1.le, hsIoo.2.le⟩
          exact intermediate_value_Icc hxu_le (Metric.continuous_infDist_pt K).continuousOn hs_mem
      obtain ⟨t, htS, hdt⟩ := hex_t
      have ht_notK : t ∉ K := fun htK ↦ hsIoo.1.ne' (hdt ▸ Metric.infDist_zero_of_mem htK)
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(le_min (hU_sub_Icc huU).1 x.2.1).trans htS.1,
         htS.2.trans (max_le (hU_sub_Icc huU).2 x.2.2)⟩
      have ht_U : t ∈ U := by
        have := hKU_union ▸ ht_Icc
        exact this.elim (fun h ↦ (ht_notK h).elim) id
      have ht_W : (⟨t, ht_Icc⟩ : Set.Icc (0 : ℝ) 1) ∈ W := by
        apply hrball
        rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        rw [Real.dist_eq, abs_lt] at hux
        have h1 : (x : ℝ) - r / 2 ≤ min u (x : ℝ) := le_min (by linarith) (by linarith)
        have h2 : max u (x : ℝ) ≤ (x : ℝ) + r / 2 := max_le (by linarith) (by linarith)
        exact ⟨by linarith [htS.1], by linarith [htS.2]⟩
      have hft_eq : f ⟨t, ht_Icc⟩ = f x := by
        simp only [f, ht_notK, ↓reduceIte, hdt, hsin_s, hcfx]
      exact isQuasiContinuousAt_iff.mp
        (isQuasiContinuousAt_of_continuousAt (hcont_U ⟨t, ht_Icc⟩ ht_U))
        W hWo ht_W V hVo (hft_eq ▸ hfxV)
  obtain ⟨hdense_cont, hgδ_cont⟩ := dense_isGδ_continuousAt_of_isQuasiContinuous hqc
  have hnot_nullMeas : ¬ NullMeasurable f volume := by
    intro hnm
    have hpre : NullMeasurableSet (f ⁻¹' ({1} : Set ℝ)) (volume : Measure (Set.Icc (0 : ℝ) 1)) :=
      hnm (measurableSet_singleton 1)
    have himg : NullMeasurableSet (((↑) : Set.Icc (0 : ℝ) 1 → ℝ) '' (f ⁻¹' {1})) volume :=
      Measure.NullMeasurableSet.image ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) volume Subtype.val_injective
        (fun s hs ↦ ((MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
          hs).nullMeasurableSet) hpre
    have hP_eq : P = (((↑) : Set.Icc (0 : ℝ) 1 → ℝ) '' (f ⁻¹' {1})) ∩ K := by
      ext y
      simp only [mem_inter_iff, mem_image, mem_preimage, mem_singleton_iff]
      refine ⟨fun hyP ↦ ⟨⟨⟨y, hK_sub (hPK hyP)⟩, ?_, rfl⟩, hPK hyP⟩, ?_⟩
      · simp [f, hPK hyP, hyP]
      · rintro ⟨⟨x, hfx, rfl⟩, hxK⟩
        simp only [f, hxK, ↓reduceIte] at hfx
        split_ifs at hfx with hxP
        · exact hxP
        · norm_num at hfx
    exact hP_not_nullMeas (hP_eq ▸ himg.inter hKc.measurableSet.nullMeasurableSet)
  have hnot_meas : ¬ Measurable f := fun hm ↦ hnot_nullMeas hm.nullMeasurable
  have hnot_b1 : ¬ Descriptive.IsBaireOne f := by
    intro hb1
    apply hnot_meas
    refine measurable_of_isOpen fun V hVo ↦ ?_
    obtain ⟨F, hFc, hFeq⟩ := Descriptive.isBaireOne_iff_exists_isClosed_iUnion.mp hb1 V hVo
    rw [hFeq]
    exact MeasurableSet.iUnion fun n ↦ (hFc n).measurableSet
  exact ⟨f, hqc, hdense_cont, hgδ_cont, hnot_nullMeas, hnot_meas, hnot_b1⟩

end Example2QuasiContinuousMarcus

end Papers.arxiv_2304_07824
