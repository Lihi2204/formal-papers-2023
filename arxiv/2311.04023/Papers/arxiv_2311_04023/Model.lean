module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Jacob, "Only long edges can erase
   the subcritical annulus-crossing phase of weight-dependent random connection models",
   arXiv:2311.04023, https://arxiv.org/abs/2311.04023. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.StochasticGeometry.BooleanPercolation.Subcritical
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Generalized and Classical Weight-Dependent Random Connection Models

Canonical probability space and model structures for generalized and classical weight-dependent
random connection models (WDRCMs) on $\mathbb{R}^d \times (0, 1)$, following Section 2 of
Emmanuel Jacob, *Only long edges can erase the subcritical annulus-crossing phase of
weight-dependent random connection models* (`arXiv:2311.04023`).

## Main declarations

- `Papers.arxiv_2311_04023.MarkedPoint`, `Papers.arxiv_2311_04023.MarkedConfig`,
  `Papers.arxiv_2311_04023.EdgeUniforms`, `Papers.arxiv_2311_04023.WDRCMSample`:
  marked point configurations on `EuclideanSpace ℝ (Fin d) × ℝ` paired with countable-index
  i.i.d. edge-uniform variables on `Sym2 (ℕ × ℕ)`.
- `Papers.arxiv_2311_04023.markedLebesgueMeasure`,
  `Papers.arxiv_2311_04023.edgeUniformMeasure`, `Papers.arxiv_2311_04023.wdrcmMeasure`:
  canonical Poisson marked vertex law and joint probability measure $\mathbb{P}_\lambda$.
- `Papers.arxiv_2311_04023.shellIndex`, `Papers.arxiv_2311_04023.shellRank`,
  `Papers.arxiv_2311_04023.indexOfPt`, `Papers.arxiv_2311_04023.ptOfShellRank`,
  `Papers.arxiv_2311_04023.selPt`: measurable shell-rank vertex indexing.
- `Papers.arxiv_2311_04023.GeneralizedWDRCM`, `Papers.arxiv_2311_04023.connectionGraph`,
  `Papers.arxiv_2311_04023.IsMonotone`, `Papers.arxiv_2311_04023.ClassicalWDRCM`,
  `Papers.arxiv_2311_04023.ClassicalWDRCM.toGeneralizedWDRCM`: model structures, random
  connection graph $\mathcal{G}^\lambda$, and monotonicity hypothesis.

## Source correspondence

- `Existence_of_subcritical_phase_dichotomy_arxiv_V2.tex`
  (Section 2, `arXiv:2311.04023v3`):
  - Marked Poisson vertex set $\mathcal{X}$ on $\mathbb{R}^d \times (0, 1)$ with intensity
    $\lambda$: `MarkedPoint`, `MarkedConfig`, `markedLebesgueMeasure`, `wdrcmMeasure`.
  - Connection probability functional $\mathbf{p}(\mathbf{x}, \mathbf{y}, \mathcal{X} \setminus
    \{\mathbf{x}, \mathbf{y}\})$ and integrable profile $\varphi_\lambda$: `GeneralizedWDRCM`,
    `connectionGraph`.
  - Monotonicity hypothesis: `IsMonotone`.
  - Classical weight-dependent random connection model: `ClassicalWDRCM`,
    `ClassicalWDRCM.toGeneralizedWDRCM`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_04023

/-! ### 1. Marked point space, edge-uniform sample space, and joint Poisson measure -/

/-- A marked point $\mathbf{x} = (x, u_x)$ in $\mathbb{R}^d \times \mathbb{R}$, with spatial
position $x \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$ and real mark $u_x$. -/
abbrev MarkedPoint (d : ℕ) : Type := EuclideanSpace ℝ (Fin d) × ℝ

/-- Locally finite simple configurations of marked points on $\mathbb{R}^d \times \mathbb{R}$. -/
abbrev MarkedConfig (d : ℕ) : Type := PointConfig (MarkedPoint d)

/-- Countably indexed edge-uniform variables $U_{\{(k_1, i_1), (k_2, i_2)\}} \in \mathbb{R}$
used to sample conditional independent edge indicators. -/
abbrev EdgeUniforms : Type := Sym2 (ℕ × ℕ) → ℝ

/-- Joint sample space for a weight-dependent random connection model: a marked vertex
configuration $\xi$ together with independent edge-uniform variables $U$. -/
abbrev WDRCMSample (d : ℕ) : Type := MarkedConfig d × EdgeUniforms

/-- Canonical reference measure $\mathrm{d}x \otimes \mathrm{d}u|_{(0, 1)}$ on
$\mathbb{R}^d \times \mathbb{R}$. -/
def markedLebesgueMeasure (d : ℕ) : Measure (MarkedPoint d) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).prod
    ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))

/-- Definitional expansion of `markedLebesgueMeasure`. -/
theorem markedLebesgueMeasure_def (d : ℕ) :
    markedLebesgueMeasure d =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := (rfl)

/-- `markedLebesgueMeasure d` is $\sigma$-finite. -/
instance instSigmaFiniteMarkedLebesgueMeasure (d : ℕ) : SigmaFinite (markedLebesgueMeasure d) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  rw [markedLebesgueMeasure_def]
  infer_instance

/-- `markedLebesgueMeasure d` is locally finite on `EuclideanSpace ℝ (Fin d) × ℝ`. -/
instance instIsLocallyFiniteMeasureMarkedLebesgueMeasure (d : ℕ) :
    IsLocallyFiniteMeasure (markedLebesgueMeasure d) := by
  refine ⟨fun p ↦ ?_⟩
  refine ⟨Metric.ball p 1, Metric.ball_mem_nhds p zero_lt_one, ?_⟩
  have hsub : Metric.ball p 1 ⊆
      Metric.closedBall p.1 1 ×ˢ Metric.closedBall p.2 1 := by
    intro q hq
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
    exact ⟨Metric.mem_closedBall.mpr hq.1.le, Metric.mem_closedBall.mpr hq.2.le⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [markedLebesgueMeasure_def, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_closedBall_lt_top
    ((Measure.restrict_le_self _).trans_lt measure_closedBall_lt_top)

/-- `markedLebesgueMeasure d` assigns zero mass to singletons. -/
instance instNullSingletonClassMarkedLebesgueMeasure (d : ℕ) :
    NullSingletonClass (markedLebesgueMeasure d) := by
  refine ⟨fun p ↦ ?_⟩
  rw [markedLebesgueMeasure_def, ← singleton_prod_singleton, Measure.prod_prod]
  simp

/-- Product probability law of i.i.d. $\mathrm{Uniform}(0, 1)$ edge variables on
`Sym2 (ℕ × ℕ)`. -/
def edgeUniformMeasure : Measure EdgeUniforms :=
  Measure.infinitePi fun _ : Sym2 (ℕ × ℕ) ↦ (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)

/-- Definitional expansion of `edgeUniformMeasure`. -/
theorem edgeUniformMeasure_def :
    edgeUniformMeasure =
      Measure.infinitePi fun _ : Sym2 (ℕ × ℕ) ↦ (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) :=
  (rfl)

/-- Each marginal factor of `edgeUniformMeasure` is a probability measure. -/
scoped instance instIsProbabilityMeasureUnitUniform :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

/-- `edgeUniformMeasure` is a probability measure. -/
instance instIsProbabilityMeasureEdgeUniformMeasure :
    IsProbabilityMeasure edgeUniformMeasure := by
  rw [edgeUniformMeasure_def]
  infer_instance

/-- Joint probability law $\mathbb{P}_\lambda$ of the marked Poisson vertex configuration of
intensity $\lambda \in \mathbb{R}_{\ge 0}$ and independent edge-uniform variables. -/
def wdrcmMeasure (d : ℕ) (lam : ℝ≥0) : Measure (WDRCMSample d) :=
  (poissonConfigMeasure lam (markedLebesgueMeasure d)).prod edgeUniformMeasure

/-- Definitional expansion of `wdrcmMeasure`. -/
theorem wdrcmMeasure_def (d : ℕ) (lam : ℝ≥0) :
    wdrcmMeasure d lam =
      (poissonConfigMeasure lam (markedLebesgueMeasure d)).prod edgeUniformMeasure := (rfl)

/-- `wdrcmMeasure d lam` is a probability measure for every `d` and `lam`. -/
instance instIsProbabilityMeasureWDRCMMeasure (d : ℕ) (lam : ℝ≥0) :
    IsProbabilityMeasure (wdrcmMeasure d lam) := by
  rw [wdrcmMeasure_def]
  infer_instance

/-! ### 2. Shell-rank vertex indexing and measurability -/

/-- Concentric shell partition $A_k = \overline{B}(0, k) \setminus
\bigcup_{j < k} \overline{B}(0, j)$ of `MarkedPoint d`. -/
def markedShell (d k : ℕ) : Set (MarkedPoint d) :=
  disjointed (fun n : ℕ ↦ Metric.closedBall (0 : MarkedPoint d) n) k

/-- Definitional expansion of `markedShell`. -/
theorem markedShell_def (d k : ℕ) :
    markedShell d k = disjointed (fun n : ℕ ↦ Metric.closedBall (0 : MarkedPoint d) n) k := (rfl)

/-- Each concentric shell `markedShell d k` is Borel measurable. -/
theorem measurableSet_markedShell (d k : ℕ) : MeasurableSet (markedShell d k) :=
  MeasurableSet.disjointed (fun _ ↦ measurableSet_closedBall) k

/-- Each concentric shell `markedShell d k` is bounded. -/
theorem isBounded_markedShell (d k : ℕ) : IsBounded (markedShell d k) :=
  Metric.isBounded_closedBall.subset (disjointed_subset _ k)

/-- Concentric shells are pairwise disjoint. -/
theorem pairwise_disjoint_markedShell (d : ℕ) : Pairwise (Disjoint on markedShell d) :=
  disjoint_disjointed _

/-- Concentric shells cover all of `MarkedPoint d`. -/
theorem iUnion_markedShell (d : ℕ) : ⋃ k : ℕ, markedShell d k = univ := by
  simp_rw [markedShell_def]
  rw [iUnion_disjointed]
  ext p
  obtain ⟨k, hk⟩ := exists_nat_ge (dist p 0)
  exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_iUnion.mpr ⟨k, Metric.mem_closedBall.mpr hk⟩⟩

/-- Unique shell index $k \in \mathbb{N}$ such that $x \in \mathrm{markedShell}\ d\ k$. -/
def shellIndex {d : ℕ} (x : MarkedPoint d) : ℕ := by
  classical
  exact Nat.find (mem_iUnion.mp ((iUnion_markedShell d).symm ▸ mem_univ x))

/-- Every point belongs to its assigned `shellIndex`. -/
theorem mem_markedShell_shellIndex {d : ℕ} (x : MarkedPoint d) :
    x ∈ markedShell d (shellIndex x) := by
  classical
  exact Nat.find_spec (mem_iUnion.mp ((iUnion_markedShell d).symm ▸ mem_univ x))

/-- Uniqueness of the shell index: if $x \in \mathrm{markedShell}\ d\ k$, then `shellIndex x = k`.
-/
theorem shellIndex_eq_of_mem {d k : ℕ} {x : MarkedPoint d} (hx : x ∈ markedShell d k) :
    shellIndex x = k := by
  by_contra hne
  exact (pairwise_disjoint_markedShell d hne).le_bot ⟨mem_markedShell_shellIndex x, hx⟩

/-- Rank of $x \in \xi.\mathrm{pts}$ within its concentric shell `shellIndex x`, induced by the
injective Borel embedding `embeddingReal (MarkedPoint d)`. -/
def shellRank {d : ℕ} (ξ : MarkedConfig d) (x : MarkedPoint d) : ℕ :=
  (ξ.pts ∩ markedShell d (shellIndex x) ∩
    {y : MarkedPoint d |
      embeddingReal (MarkedPoint d) y < embeddingReal (MarkedPoint d) x}).ncard

/-- Definitional expansion of `shellRank`. -/
theorem shellRank_def {d : ℕ} (ξ : MarkedConfig d) (x : MarkedPoint d) :
    shellRank ξ x =
      (ξ.pts ∩ markedShell d (shellIndex x) ∩
        {y : MarkedPoint d |
          embeddingReal (MarkedPoint d) y < embeddingReal (MarkedPoint d) x}).ncard := (rfl)

/-- Canonical countable index $(k, i) \in \mathbb{N} \times \mathbb{N}$ of a point
$x \in \xi.\mathrm{pts}$. -/
def indexOfPt {d : ℕ} (ξ : MarkedConfig d) (x : MarkedPoint d) : ℕ × ℕ :=
  (shellIndex x, shellRank ξ x)

/-- Definitional expansion of `indexOfPt`. -/
theorem indexOfPt_def {d : ℕ} (ξ : MarkedConfig d) (x : MarkedPoint d) :
    indexOfPt ξ x = (shellIndex x, shellRank ξ x) := (rfl)

/-- First coordinate of `indexOfPt`. -/
@[simp]
theorem indexOfPt_fst {d : ℕ} (ξ : MarkedConfig d) (x : MarkedPoint d) :
    (indexOfPt ξ x).1 = shellIndex x := (rfl)

/-- Second coordinate of `indexOfPt`. -/
@[simp]
theorem indexOfPt_snd {d : ℕ} (ξ : MarkedConfig d) (x : MarkedPoint d) :
    (indexOfPt ξ x).2 = shellRank ξ x := (rfl)

/-- Injectivity of `indexOfPt ξ` on `ξ.pts`. -/
theorem injOn_indexOfPt {d : ℕ} (ξ : MarkedConfig d) : Set.InjOn (indexOfPt ξ) ξ.pts := by
  intro x hx y hy heq
  have hk : shellIndex x = shellIndex y := congrArg Prod.fst heq
  have hr : shellRank ξ x = shellRank ξ y := congrArg Prod.snd heq
  have hfin : (ξ.pts ∩ markedShell d (shellIndex x)).Finite :=
    ξ.finite_inter (isBounded_markedShell d (shellIndex x))
  let f := embeddingReal (MarkedPoint d)
  have hf_inj : Injective f := (measurableEmbedding_embeddingReal (MarkedPoint d)).injective
  by_contra hne
  rcases lt_trichotomy (f x) (f y) with hlt | heqf | hgt
  · have hsub : ξ.pts ∩ markedShell d (shellIndex x) ∩ {z | f z < f x} ⊂
        ξ.pts ∩ markedShell d (shellIndex y) ∩ {z | f z < f y} := by
      refine ⟨fun z ⟨hz, hzx⟩ ↦ ⟨hk ▸ hz, hzx.trans hlt⟩, fun hsup ↦ ?_⟩
      have hxmem : x ∈ ξ.pts ∩ markedShell d (shellIndex y) ∩ {z | f z < f y} :=
        ⟨⟨hx, hk ▸ mem_markedShell_shellIndex x⟩, hlt⟩
      exact lt_irrefl (f x) (hsup hxmem).2
    have hlt_card := Set.ncard_lt_ncard hsub
      (hfin.subset (hk ▸ inter_subset_left))
    exact hlt_card.ne hr
  · exact hne (hf_inj heqf)
  · have hsub : ξ.pts ∩ markedShell d (shellIndex y) ∩ {z | f z < f y} ⊂
        ξ.pts ∩ markedShell d (shellIndex x) ∩ {z | f z < f x} := by
      refine ⟨fun z ⟨hz, hzy⟩ ↦ ⟨hk.symm ▸ hz, hzy.trans hgt⟩, fun hsup ↦ ?_⟩
      have hymem : y ∈ ξ.pts ∩ markedShell d (shellIndex x) ∩ {z | f z < f x} :=
        ⟨⟨hy, hk.symm ▸ mem_markedShell_shellIndex y⟩, hgt⟩
      exact lt_irrefl (f y) (hsup hymem).2
    have hlt_card := Set.ncard_lt_ncard hsub (hfin.subset inter_subset_left)
    exact hlt_card.ne hr.symm

/-- Inverse lookup `ptOfShellRank d (k, i) ξ`: returns `some x` if `x ∈ ξ.pts` has
`indexOfPt ξ x = (k, i)`, and `none` otherwise. -/
def ptOfShellRank (d : ℕ) (idx : ℕ × ℕ) (ξ : MarkedConfig d) : Option (MarkedPoint d) := by
  classical
  exact if h : ∃ x ∈ ξ.pts, indexOfPt ξ x = idx then some h.choose else none

/-- Specification of `ptOfShellRank` when an element with index `idx` exists in `ξ.pts`. -/
theorem ptOfShellRank_eq_some_iff {d : ℕ} {idx : ℕ × ℕ} {ξ : MarkedConfig d}
    {x : MarkedPoint d} :
    ptOfShellRank d idx ξ = some x ↔ x ∈ ξ.pts ∧ indexOfPt ξ x = idx := by
  classical
  dsimp only [ptOfShellRank]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · rintro ⟨hx, hidx⟩
      exact injOn_indexOfPt ξ h.choose_spec.1 hx (h.choose_spec.2.trans hidx.symm)
  · simp only [false_iff, not_and]
    intro hx hidx
    exact h ⟨x, hx, hidx⟩

/-- Round-trip recovery `ptOfShellRank d (indexOfPt ξ x) ξ = some x` for `x ∈ ξ.pts`. -/
@[simp]
theorem ptOfShellRank_indexOfPt {d : ℕ} {ξ : MarkedConfig d} {x : MarkedPoint d}
    (hx : x ∈ ξ.pts) : ptOfShellRank d (indexOfPt ξ x) ξ = some x :=
  ptOfShellRank_eq_some_iff.mpr ⟨hx, rfl⟩

/-- `ptOfShellRank` returns `none` iff no point in `ξ.pts` has index `idx`. -/
theorem ptOfShellRank_eq_none_iff {d : ℕ} {idx : ℕ × ℕ} {ξ : MarkedConfig d} :
    ptOfShellRank d idx ξ = none ↔ ∀ x ∈ ξ.pts, indexOfPt ξ x ≠ idx := by
  classical
  dsimp only [ptOfShellRank]
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    rcases h with ⟨x, hx, hidx⟩
    exact ⟨x, hx, hidx⟩
  · simp only [true_iff]
    intro x hx hidx
    exact h ⟨x, hx, hidx⟩

/-- `ptOfShellRank d idx ξ` is `some` iff there exists `x ∈ ξ.pts` with `indexOfPt ξ x = idx`. -/
theorem isSome_ptOfShellRank_iff {d : ℕ} {idx : ℕ × ℕ} {ξ : MarkedConfig d} :
    (ptOfShellRank d idx ξ).isSome ↔ ∃ x ∈ ξ.pts, indexOfPt ξ x = idx := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun _ ↦ ptOfShellRank_eq_some_iff

/-- Cardinality characterization of `shellRank`: `x ∈ ξ.pts ∩ markedShell d k` has
`shellRank ξ x = i` iff there exist rationals `q₁ < q₂` isolating `embeddingReal (MarkedPoint d) x`
with `i` points below `q₁` and `i + 1` points below `q₂`. -/
private lemma mem_shell_and_rank_eq_iff_rat {d k i : ℕ} {ξ : MarkedConfig d}
    {O : Set (MarkedPoint d)} :
    (∃ x ∈ ξ.pts ∩ markedShell d k ∩ O, shellRank ξ x = i) ↔
      ∃ q : ℚ × ℚ, q.1 < q.2 ∧
        (ξ.pts ∩ markedShell d k ∩
          (embeddingReal (MarkedPoint d)) ⁻¹' Iic (q.1 : ℝ)).ncard = i ∧
        (ξ.pts ∩ markedShell d k ∩
          (embeddingReal (MarkedPoint d)) ⁻¹' Iic (q.2 : ℝ)).ncard = i + 1 ∧
        (ξ.pts ∩ markedShell d k ∩ O ∩
          (embeddingReal (MarkedPoint d)) ⁻¹' Ioc (q.1 : ℝ) (q.2 : ℝ)).ncard = 1 := by
  let f := embeddingReal (MarkedPoint d)
  have hf_inj : Injective f := (measurableEmbedding_embeddingReal (MarkedPoint d)).injective
  let S_k := ξ.pts ∩ markedShell d k
  have hS_fin : S_k.Finite := ξ.finite_inter (isBounded_markedShell d k)
  constructor
  · rintro ⟨x, ⟨⟨hx, hxk⟩, hxO⟩, hrank⟩
    have hxk_idx : shellIndex x = k := shellIndex_eq_of_mem hxk
    have hrank' : (S_k ∩ {y | f y < f x}).ncard = i := by
      simpa [S_k, shellRank, hxk_idx] using hrank
    let below :=
      (hS_fin.subset (inter_subset_left (t := {y | f y < f x}))).toFinset.image f
    let above :=
      (hS_fin.subset (inter_subset_left (t := {y | f x < f y}))).toFinset.image f
    have hq1_ex : ∃ q₁ : ℚ, (∀ r ∈ below, r < (q₁ : ℝ)) ∧ (q₁ : ℝ) < f x := by
      by_cases hb : below.Nonempty
      · obtain ⟨q₁, hq₁⟩ := exists_rat_btwn (Finset.max'_lt_iff below hb |>.mpr fun r hr ↦ by
          rcases Finset.mem_image.mp hr with ⟨y, hy, rfl⟩
          exact (Finite.mem_toFinset _).mp hy |>.2)
        exact ⟨q₁, fun r hr ↦ (Finset.le_max' below r hr).trans_lt hq₁.1, hq₁.2⟩
      · obtain ⟨q₁, hq₁⟩ := exists_rat_lt (f x)
        exact ⟨q₁, fun r hr ↦ False.elim (hb ⟨r, hr⟩), hq₁⟩
    have hq2_ex : ∃ q₂ : ℚ, f x < (q₂ : ℝ) ∧ ∀ r ∈ above, (q₂ : ℝ) < r := by
      by_cases ha : above.Nonempty
      · obtain ⟨q₂, hq₂⟩ := exists_rat_btwn (Finset.lt_min'_iff above ha |>.mpr fun r hr ↦ by
          rcases Finset.mem_image.mp hr with ⟨y, hy, rfl⟩
          exact (Finite.mem_toFinset _).mp hy |>.2)
        exact ⟨q₂, hq₂.1, fun r hr ↦ hq₂.2.trans_le (Finset.min'_le above r hr)⟩
      · obtain ⟨q₂, hq₂⟩ := exists_rat_gt (f x)
        exact ⟨q₂, hq₂, fun r hr ↦ False.elim (ha ⟨r, hr⟩)⟩
    obtain ⟨q₁, hq₁_hi, hq₁_lt⟩ := hq1_ex
    obtain ⟨q₂, hq₂_gt, hq₂_lo⟩ := hq2_ex
    refine ⟨(q₁, q₂), Rat.cast_lt.mp (hq₁_lt.trans hq₂_gt), ?_, ?_, ?_⟩
    · have hset1 : S_k ∩ f ⁻¹' Iic (q₁ : ℝ) = S_k ∩ {y | f y < f x} := by
        ext y; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq]
        refine ⟨fun ⟨hy, hle⟩ ↦ ⟨hy, hle.trans_lt hq₁_lt⟩, fun ⟨hy, hlt⟩ ↦ ⟨hy, ?_⟩⟩
        exact (hq₁_hi (f y)
          (Finset.mem_image.mpr ⟨y, (Finite.mem_toFinset _).mpr ⟨hy, hlt⟩, rfl⟩)).le
      simpa [S_k, f, hset1] using hrank'
    · have hset2 : S_k ∩ f ⁻¹' Iic (q₂ : ℝ) = insert x (S_k ∩ {y | f y < f x}) := by
        ext y; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_insert_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨hy, hle⟩
          rcases lt_trichotomy (f y) (f x) with hlt | heq | hgt
          · exact Or.inr ⟨hy, hlt⟩
          · exact Or.inl (hf_inj heq)
          · exfalso
            have hab : f y ∈ above :=
              Finset.mem_image.mpr ⟨y, (Finite.mem_toFinset _).mpr ⟨hy, hgt⟩, rfl⟩
            exact not_lt_of_ge hle (hq₂_lo (f y) hab)
        · rintro (rfl | ⟨hy, hlt⟩)
          · exact ⟨⟨hx, hxk⟩, hq₂_gt.le⟩
          · exact ⟨hy, (hlt.trans hq₂_gt).le⟩
      have hx_not : x ∉ S_k ∩ {y | f y < f x} := fun h ↦ lt_irrefl (f x) h.2
      rw [show ξ.pts ∩ markedShell d k ∩ f ⁻¹' Iic (q₂ : ℝ) = S_k ∩ f ⁻¹' Iic (q₂ : ℝ) from rfl,
        hset2, Set.ncard_insert_of_notMem hx_not (hS_fin.subset inter_subset_left), hrank']
    · have hset3 : S_k ∩ O ∩ f ⁻¹' Ioc (q₁ : ℝ) (q₂ : ℝ) = {x} := by
        ext y; simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_singleton_iff]
        constructor
        · rintro ⟨⟨hy, _⟩, hgt1, hle2⟩
          rcases lt_trichotomy (f y) (f x) with hlt | heq | hgt
          · exfalso
            have hbel : f y ∈ below :=
              Finset.mem_image.mpr ⟨y, (Finite.mem_toFinset _).mpr ⟨hy, hlt⟩, rfl⟩
            exact not_lt_of_ge (hq₁_hi (f y) hbel).le hgt1
          · exact hf_inj heq
          · exfalso
            have hab : f y ∈ above :=
              Finset.mem_image.mpr ⟨y, (Finite.mem_toFinset _).mpr ⟨hy, hgt⟩, rfl⟩
            exact not_lt_of_ge hle2 (hq₂_lo (f y) hab)
        · rintro rfl; exact ⟨⟨⟨hx, hxk⟩, hxO⟩, hq₁_lt, hq₂_gt.le⟩
      rw [show ξ.pts ∩ markedShell d k ∩ O ∩ f ⁻¹' Ioc (q₁ : ℝ) (q₂ : ℝ) =
        S_k ∩ O ∩ f ⁻¹' Ioc (q₁ : ℝ) (q₂ : ℝ) from rfl, hset3, Set.ncard_singleton]
  · rintro ⟨⟨q₁, q₂⟩, hq12, hc1, hc2, hc3⟩
    have hq12' : (q₁ : ℝ) < (q₂ : ℝ) := Rat.cast_lt.mpr hq12
    have hsub_ioc : S_k ∩ O ∩ f ⁻¹' Ioc (q₁ : ℝ) (q₂ : ℝ) ⊆
        S_k ∩ f ⁻¹' Ioc (q₁ : ℝ) (q₂ : ℝ) :=
      fun _ h ↦ ⟨h.1.1, h.2⟩
    have hsplit : S_k ∩ f ⁻¹' Iic (q₂ : ℝ) =
        (S_k ∩ f ⁻¹' Iic (q₁ : ℝ)) ∪ (S_k ∩ f ⁻¹' Ioc (q₁ : ℝ) (q₂ : ℝ)) := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_union, mem_Ioc]
      constructor
      · rintro ⟨hy, hle2⟩
        rcases le_or_gt (f y) (q₁ : ℝ) with hle1 | hgt1
        · exact Or.inl ⟨hy, hle1⟩
        · exact Or.inr ⟨hy, hgt1, hle2⟩
      · rintro (⟨hy, hle1⟩ | ⟨hy, _, hle2⟩)
        · exact ⟨hy, hle1.trans hq12'.le⟩
        · exact ⟨hy, hle2⟩
    have hdisj_ioc : Disjoint (S_k ∩ f ⁻¹' Iic (q₁ : ℝ))
        (S_k ∩ f ⁻¹' Ioc (q₁ : ℝ) (q₂ : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2.1
    have hcard_union := Set.ncard_union_eq hdisj_ioc
      (hS_fin.subset inter_subset_left) (hS_fin.subset inter_subset_left)
    rw [← hsplit] at hcard_union
    have hc1' : (S_k ∩ f ⁻¹' Iic (q₁ : ℝ)).ncard = i := hc1
    have hc2' : (S_k ∩ f ⁻¹' Iic (q₂ : ℝ)).ncard = i + 1 := hc2
    have hioc_card : (S_k ∩ f ⁻¹' Ioc (q₁ : ℝ) (q₂ : ℝ)).ncard = 1 := by
      rw [hc1', hc2'] at hcard_union; omega
    have hc3' : (S_k ∩ O ∩ f ⁻¹' Ioc (q₁ : ℝ) (q₂ : ℝ)).ncard = 1 := hc3
    obtain ⟨x, hx_mem⟩ :=
      (Set.ncard_pos (hS_fin.subset (hsub_ioc.trans inter_subset_left))).mp (by omega)
    refine ⟨x, hx_mem.1, ?_⟩
    have hxk_idx : shellIndex x = k := shellIndex_eq_of_mem hx_mem.1.1.2
    have hbelow_eq : S_k ∩ {y | f y < f x} = S_k ∩ f ⁻¹' Iic (q₁ : ℝ) := by
      ext y; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨hy, hlt⟩
        by_contra hgt1
        push Not at hgt1
        have hy_ioc : y ∈ S_k ∩ f ⁻¹' Ioc (q₁ : ℝ) (q₂ : ℝ) :=
          ⟨hy, hgt1 hy, hlt.le.trans hx_mem.2.2⟩
        have hy_eq : y = x :=
          (Set.ncard_le_one (hS_fin.subset inter_subset_left)).mp (by omega)
            y hy_ioc x (hsub_ioc hx_mem)
        exact lt_irrefl (f x) (hy_eq ▸ hlt)
      · rintro ⟨hy, hle1⟩
        exact ⟨hy, hle1.trans_lt hx_mem.2.1⟩
    rw [shellRank_def, hxk_idx]
    change (S_k ∩ {y | f y < f x}).ncard = i
    rw [hbelow_eq, hc1']

/-- Borel measurability of `ptOfShellRank d idx : MarkedConfig d → Option (MarkedPoint d)`. -/
theorem measurable_ptOfShellRank (d : ℕ) (idx : ℕ × ℕ) :
    Measurable (ptOfShellRank d idx) := by
  let f := embeddingReal (MarkedPoint d)
  have hf_meas : Measurable f := (measurableEmbedding_embeddingReal (MarkedPoint d)).measurable
  have hpre_meas : ∀ {O : Set (MarkedPoint d)}, MeasurableSet O →
      MeasurableSet ((ptOfShellRank d idx) ⁻¹' (some '' O)) := by
    intro O hO
    have heq : (ptOfShellRank d idx) ⁻¹' (some '' O) =
        ⋃ (q : ℚ × ℚ) (_ : q.1 < q.2),
          {ξ : MarkedConfig d |
            (ξ.pts ∩ markedShell d idx.1 ∩ f ⁻¹' Iic (q.1 : ℝ)).ncard = idx.2} ∩
          {ξ : MarkedConfig d |
            (ξ.pts ∩ markedShell d idx.1 ∩ f ⁻¹' Iic (q.2 : ℝ)).ncard = idx.2 + 1} ∩
          {ξ : MarkedConfig d |
            (ξ.pts ∩ markedShell d idx.1 ∩ O ∩ f ⁻¹' Ioc (q.1 : ℝ) (q.2 : ℝ)).ncard = 1} := by
      ext ξ
      simp only [mem_preimage, mem_image, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨x, hxO, hpt⟩
        obtain ⟨hxξ, hidx⟩ := ptOfShellRank_eq_some_iff.mp hpt.symm
        have hxk : shellIndex x = idx.1 := congrArg Prod.fst hidx
        have hxr : shellRank ξ x = idx.2 := congrArg Prod.snd hidx
        obtain ⟨⟨q₁, q₂⟩, hq12, hc1, hc2, hc3⟩ :=
          (mem_shell_and_rank_eq_iff_rat (d := d) (k := idx.1) (i := idx.2) (ξ := ξ)
            (O := O)).mp ⟨x, ⟨⟨hxξ, hxk ▸ mem_markedShell_shellIndex x⟩, hxO⟩, hxr⟩
        exact ⟨(q₁, q₂), hq12, ⟨hc1, hc2⟩, hc3⟩
      · rintro ⟨⟨q₁, q₂⟩, hq12, ⟨hc1, hc2⟩, hc3⟩
        obtain ⟨x, ⟨⟨hxξ, hxk⟩, hxO⟩, hxr⟩ :=
          (mem_shell_and_rank_eq_iff_rat (d := d) (k := idx.1) (i := idx.2) (ξ := ξ)
            (O := O)).mpr ⟨(q₁, q₂), hq12, hc1, hc2, hc3⟩
        refine ⟨x, hxO, (ptOfShellRank_eq_some_iff.mpr ⟨hxξ, ?_⟩).symm⟩
        exact Prod.ext (shellIndex_eq_of_mem hxk) hxr
    rw [heq]
    refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_
    have hb1 : IsBounded (markedShell d idx.1 ∩ f ⁻¹' Iic (q.1 : ℝ)) :=
      (isBounded_markedShell d idx.1).subset inter_subset_left
    have hm1 : MeasurableSet (markedShell d idx.1 ∩ f ⁻¹' Iic (q.1 : ℝ)) :=
      (measurableSet_markedShell d idx.1).inter (measurableSet_Iic.preimage hf_meas)
    have hb2 : IsBounded (markedShell d idx.1 ∩ f ⁻¹' Iic (q.2 : ℝ)) :=
      (isBounded_markedShell d idx.1).subset inter_subset_left
    have hm2 : MeasurableSet (markedShell d idx.1 ∩ f ⁻¹' Iic (q.2 : ℝ)) :=
      (measurableSet_markedShell d idx.1).inter (measurableSet_Iic.preimage hf_meas)
    have hb3 : IsBounded (markedShell d idx.1 ∩ O ∩ f ⁻¹' Ioc (q.1 : ℝ) (q.2 : ℝ)) :=
      (isBounded_markedShell d idx.1).subset (inter_subset_left.trans inter_subset_left)
    have hm3 : MeasurableSet (markedShell d idx.1 ∩ O ∩ f ⁻¹' Ioc (q.1 : ℝ) (q.2 : ℝ)) :=
      ((measurableSet_markedShell d idx.1).inter hO).inter
        (measurableSet_Ioc.preimage hf_meas)
    have h_inter1 : ∀ ξ : MarkedConfig d,
        ξ.pts ∩ markedShell d idx.1 ∩ f ⁻¹' Iic (q.1 : ℝ) =
        ξ.pts ∩ (markedShell d idx.1 ∩ f ⁻¹' Iic (q.1 : ℝ)) := fun _ ↦ inter_assoc _ _ _
    have h_inter2 : ∀ ξ : MarkedConfig d,
        ξ.pts ∩ markedShell d idx.1 ∩ f ⁻¹' Iic (q.2 : ℝ) =
        ξ.pts ∩ (markedShell d idx.1 ∩ f ⁻¹' Iic (q.2 : ℝ)) := fun _ ↦ inter_assoc _ _ _
    have h_inter3 : ∀ ξ : MarkedConfig d,
        ξ.pts ∩ markedShell d idx.1 ∩ O ∩ f ⁻¹' Ioc (q.1 : ℝ) (q.2 : ℝ) =
        ξ.pts ∩ (markedShell d idx.1 ∩ O ∩ f ⁻¹' Ioc (q.1 : ℝ) (q.2 : ℝ)) := fun _ ↦ by
      simp only [inter_assoc]
    simp_rw [h_inter1, h_inter2, h_inter3]
    exact ((measurable_ncard_inter_of_isBounded hb1 hm1 (measurableSet_singleton idx.2)).inter
      (measurable_ncard_inter_of_isBounded hb2 hm2 (measurableSet_singleton (idx.2 + 1)))).inter
      (measurable_ncard_inter_of_isBounded hb3 hm3 (measurableSet_singleton 1))
  have hpre_none : MeasurableSet ((ptOfShellRank d idx) ⁻¹' {none}) := by
    have heq : (ptOfShellRank d idx) ⁻¹' {none} =
        ((ptOfShellRank d idx) ⁻¹' (some '' univ))ᶜ := by
      ext ξ
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_image, mem_univ, true_and]
      cases ptOfShellRank d idx ξ <;> simp
    rw [heq]
    exact (hpre_meas MeasurableSet.univ).compl
  intro s hs
  have hs_some : MeasurableSet (some ⁻¹' s) := Option.measurable_some hs
  by_cases hnone : (none : Option (MarkedPoint d)) ∈ s
  · have hs_eq : s = {none} ∪ some '' (some ⁻¹' s) := by
      ext o; cases o <;> simp [hnone]
    rw [hs_eq, preimage_union]
    exact hpre_none.union (hpre_meas hs_some)
  · have hs_eq : s = some '' (some ⁻¹' s) := by
      ext o; cases o <;> simp [hnone]
    rw [hs_eq]
    exact hpre_meas hs_some

/-- Measurability of the indicator set `{ξ | (ptOfShellRank d idx ξ).isSome}`. -/
theorem measurableSet_isSome_ptOfShellRank (d : ℕ) (idx : ℕ × ℕ) :
    MeasurableSet {ξ : MarkedConfig d | (ptOfShellRank d idx ξ).isSome} := by
  have heq : {ξ : MarkedConfig d | (ptOfShellRank d idx ξ).isSome} =
      (ptOfShellRank d idx) ⁻¹' {none}ᶜ := by
    ext ξ; simp [Option.isSome_iff_ne_none]
  rw [heq]
  exact Option.measurableSet_none.compl.preimage (measurable_ptOfShellRank d idx)

/-- Measurable point selector `selPt d idx ξ : MarkedPoint d` returning the unique point of
`ξ.pts` at index `idx` when present and `0` otherwise. -/
def selPt (d : ℕ) (idx : ℕ × ℕ) (ξ : MarkedConfig d) : MarkedPoint d :=
  (ptOfShellRank d idx ξ).getD 0

/-- Definitional expansion of `selPt`. -/
theorem selPt_def (d : ℕ) (idx : ℕ × ℕ) (ξ : MarkedConfig d) :
    selPt d idx ξ = (ptOfShellRank d idx ξ).getD 0 := (rfl)

/-- `selPt d idx` is Borel measurable. -/
theorem measurable_selPt (d : ℕ) (idx : ℕ × ℕ) : Measurable (selPt d idx) := by
  have hgetD : (fun o : Option (MarkedPoint d) ↦ o.getD 0) =
      fun o ↦ o.elim (0 : MarkedPoint d) id := by
    funext o; cases o <;> rfl
  rw [show selPt d idx = (fun o : Option (MarkedPoint d) ↦ o.getD 0) ∘ ptOfShellRank d idx from
      rfl, hgetD]
  exact (Option.measurable_elim (0 : MarkedPoint d) measurable_id).comp
    (measurable_ptOfShellRank d idx)

/-- When `ptOfShellRank d idx ξ = some x`, `selPt d idx ξ = x`. -/
theorem selPt_of_ptOfShellRank_eq_some {d : ℕ} {idx : ℕ × ℕ} {ξ : MarkedConfig d}
    {x : MarkedPoint d} (h : ptOfShellRank d idx ξ = some x) : selPt d idx ξ = x := by
  simp [selPt_def, h]

/-! ### 3. Spatial shifts, WDRCM structures, and connection graph -/

/-- Translation of a marked point $\mathbf{x} = (x, u_x)$ by a spatial vector
$v \in \mathbb{R}^d$. -/
def shiftMarkedPoint {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (x : MarkedPoint d) :
    MarkedPoint d :=
  (x.1 + v, x.2)

/-- Definitional expansion of `shiftMarkedPoint`. -/
theorem shiftMarkedPoint_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (x : MarkedPoint d) :
    shiftMarkedPoint v x = (x.1 + v, x.2) := (rfl)

/-- First coordinate of `shiftMarkedPoint`. -/
@[simp]
theorem shiftMarkedPoint_fst {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (x : MarkedPoint d) :
    (shiftMarkedPoint v x).1 = x.1 + v := (rfl)

/-- Second coordinate of `shiftMarkedPoint`. -/
@[simp]
theorem shiftMarkedPoint_snd {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (x : MarkedPoint d) :
    (shiftMarkedPoint v x).2 = x.2 := (rfl)

/-- Injectivity of `shiftMarkedPoint v`. -/
theorem shiftMarkedPoint_injective {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Injective (shiftMarkedPoint v : MarkedPoint d → MarkedPoint d) :=
  (add_left_injective v).prodMap injective_id

/-- Spatial translation of a marked point configuration by $v \in \mathbb{R}^d$. -/
def shiftMarkedConfig {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (ξ : MarkedConfig d) :
    MarkedConfig d :=
  ξ.translate (v, (0 : ℝ))

/-- Definitional expansion of `shiftMarkedConfig`. -/
theorem shiftMarkedConfig_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (ξ : MarkedConfig d) :
    shiftMarkedConfig v ξ = ξ.translate (v, (0 : ℝ)) := (rfl)

/-- Underlying point set of `shiftMarkedConfig v ξ`. -/
@[simp]
theorem pts_shiftMarkedConfig {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (ξ : MarkedConfig d) :
    (shiftMarkedConfig v ξ).pts = shiftMarkedPoint v '' ξ.pts := by
  ext ⟨y, u⟩
  simp only [shiftMarkedConfig_def, PointConfig.pts_translate, mem_image, shiftMarkedPoint_def,
    Prod.exists, Prod.mk_add_mk, add_zero]

/-- Generalized Weight-Dependent Random Connection Model (GWDRCM) on
$\mathbb{R}^d \times (0, 1)$ (Section 2 of `arXiv:2311.04023v3`). -/
structure GeneralizedWDRCM (d : ℕ) where
  /-- Edge connection probability functional $\mathbf{p}(\mathbf{x}, \mathbf{y}, \eta) \in [0, 1]$.
  -/
  p : MarkedPoint d → MarkedPoint d → MarkedConfig d → ℝ
  /-- Joint Borel measurability of $\mathbf{p}$. -/
  measurable_p : Measurable (fun q : MarkedPoint d × MarkedPoint d × MarkedConfig d ↦
    p q.1 q.2.1 q.2.2)
  /-- Nonnegativity $\mathbf{p}(\mathbf{x}, \mathbf{y}, \eta) \ge 0$. -/
  p_nonneg : ∀ x y η, 0 ≤ p x y η
  /-- Upper bound $\mathbf{p}(\mathbf{x}, \mathbf{y}, \eta) \le 1$. -/
  p_le_one : ∀ x y η, p x y η ≤ 1
  /-- Symmetry $\mathbf{p}(\mathbf{x}, \mathbf{y}, \eta) =
  \mathbf{p}(\mathbf{y}, \mathbf{x}, \eta)$. -/
  p_symm : ∀ x y η, p x y η = p y x η
  /-- Spatial translation invariance of $\mathbf{p}$. -/
  p_translate : ∀ (v : EuclideanSpace ℝ (Fin d)) (x y : MarkedPoint d) (η : MarkedConfig d),
    p (shiftMarkedPoint v x) (shiftMarkedPoint v y) (shiftMarkedConfig v η) = p x y η
  /-- Spatial rotation invariance of $\mathbf{p}$ under $SO(d)$ linear isometries. -/
  p_isometry : ∀ (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
    LinearMap.det L.toLinearMap = 1 →
    ∀ (x y : MarkedPoint d) (η : MarkedConfig d) (η' : MarkedConfig d),
    η'.pts = (fun z : MarkedPoint d ↦ (L z.1, z.2)) '' η.pts →
    p (L x.1, x.2) (L y.1, y.2) η' = p x y η
  /-- Integrable expected profile $\varphi_\lambda(s, t, r)$ for each intensity $\lambda > 0$. -/
  exists_profile : ∀ {lam : ℝ≥0}, 0 < lam →
    ∃ phi : ℝ → ℝ → ℝ → ℝ,
      Measurable (fun q : ℝ × ℝ × ℝ ↦ phi q.1 q.2.1 q.2.2) ∧
      (∀ s t r, 0 ≤ phi s t r ∧ phi s t r ≤ 1) ∧
      (∀ s t r, phi s t r = phi t s r) ∧
      (∀ s t, s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 →
        AntitoneOn (phi s t) (Ioi (0 : ℝ))) ∧
      (∀ x y : MarkedPoint d, x.2 ∈ Ioo (0 : ℝ) 1 → y.2 ∈ Ioo (0 : ℝ) 1 → x.1 ≠ y.1 →
        ∫ ξ : MarkedConfig d, p x y ξ ∂poissonConfigMeasure lam (markedLebesgueMeasure d) =
          phi x.2 y.2 (dist x.1 y.1)) ∧
      Integrable (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        phi q.1.1 q.1.2 ‖q.2‖)
        (((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) |>.prod
          ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))).prod volume)

/-- The random connection graph $\mathcal{G}(\xi, U)$ on `ξ.pts` induced by a model `M` and
edge-uniform variables $U$: distinct vertices $\mathbf{x}, \mathbf{y} \in \xi.\mathrm{pts}$ are
adjacent iff $U(\{\mathrm{idx}_\xi(\mathbf{x}), \mathrm{idx}_\xi(\mathbf{y})\}) <
M.\mathbf{p}(\mathbf{x}, \mathbf{y}, \xi \setminus \{\mathbf{x}, \mathbf{y}\})$. -/
def connectionGraph {d : ℕ} (M : GeneralizedWDRCM d) (ω : WDRCMSample d) :
    SimpleGraph ω.1.pts where
  Adj x y := x ≠ y ∧
    ω.2 s(indexOfPt ω.1 x.1, indexOfPt ω.1 y.1) <
      M.p x.1 y.1 (ω.1.eraseSet {x.1, y.1})
  symm := ⟨fun x y h ↦ ⟨h.1.symm, by
    rw [Sym2.eq_swap, show ({y.1, x.1} : Set (MarkedPoint d)) = {x.1, y.1} from pair_comm y.1 x.1,
      M.p_symm y.1 x.1]
    exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `connectionGraph`. -/
@[simp]
theorem connectionGraph_adj_iff {d : ℕ} (M : GeneralizedWDRCM d) (ω : WDRCMSample d)
    (x y : ω.1.pts) :
    (connectionGraph M ω).Adj x y ↔
      x ≠ y ∧ ω.2 s(indexOfPt ω.1 x.1, indexOfPt ω.1 y.1) <
        M.p x.1 y.1 (ω.1.eraseSet {x.1, y.1}) := Iff.rfl

/-- Monotonicity hypothesis (Section 2 of `arXiv:2311.04023v3`): adding vertices to the ambient
configuration cannot decrease connection probabilities between existing vertices. -/
def IsMonotone {d : ℕ} (M : GeneralizedWDRCM d) : Prop :=
  ∀ (x y : MarkedPoint d) (η₁ η₂ : MarkedConfig d),
    η₁.pts ⊆ η₂.pts → M.p x y η₁ ≤ M.p x y η₂

/-- Characterization of `IsMonotone`. -/
theorem isMonotone_iff {d : ℕ} (M : GeneralizedWDRCM d) :
    IsMonotone M ↔ ∀ (x y : MarkedPoint d) (η₁ η₂ : MarkedConfig d),
      η₁.pts ⊆ η₂.pts → M.p x y η₁ ≤ M.p x y η₂ := Iff.rfl

/-- Classical Weight-Dependent Random Connection Model (Section 2 of `arXiv:2311.04023v3`):
connection probabilities $\varphi(u_x, u_y, |x - y|)$ depend only on the marks and spatial
distance of the two endpoints, independently of $\lambda$ and surrounding vertices. -/
structure ClassicalWDRCM (d : ℕ) where
  /-- Profile function $\varphi(s, t, r) \in [0, 1]$. -/
  phi : ℝ → ℝ → ℝ → ℝ
  /-- Joint Borel measurability of $\varphi$. -/
  measurable_phi : Measurable (fun q : ℝ × ℝ × ℝ ↦ phi q.1 q.2.1 q.2.2)
  /-- Nonnegativity $\varphi(s, t, r) \ge 0$. -/
  phi_nonneg : ∀ s t r, 0 ≤ phi s t r
  /-- Upper bound $\varphi(s, t, r) \le 1$. -/
  phi_le_one : ∀ s t r, phi s t r ≤ 1
  /-- Symmetry $\varphi(s, t, r) = \varphi(t, s, r)$. -/
  phi_symm : ∀ s t r, phi s t r = phi t s r
  /-- Non-increasingness in distance $r > 0$. -/
  phi_antitone : ∀ s t, s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 →
    AntitoneOn (phi s t) (Ioi (0 : ℝ))
  /-- Finite mean degree integrability condition. -/
  integrable_phi : Integrable (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
    phi q.1.1 q.1.2 ‖q.2‖)
    (((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) |>.prod
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))).prod volume)

/-- View a `ClassicalWDRCM d` as a `GeneralizedWDRCM d` with $\mathbf{p}(\mathbf{x}, \mathbf{y},
\eta) = \varphi(u_x, u_y, |x - y|)$. -/
def ClassicalWDRCM.toGeneralizedWDRCM {d : ℕ} (C : ClassicalWDRCM d) : GeneralizedWDRCM d where
  p x y _ := C.phi x.2 y.2 (dist x.1 y.1)
  measurable_p := C.measurable_phi.comp
    ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_fst.comp measurable_fst).dist
          (measurable_fst.comp (measurable_fst.comp measurable_snd)))))
  p_nonneg x y _ := C.phi_nonneg x.2 y.2 (dist x.1 y.1)
  p_le_one x y _ := C.phi_le_one x.2 y.2 (dist x.1 y.1)
  p_symm x y _ := by rw [C.phi_symm, dist_comm]
  p_translate v x y _ := by simp [dist_add_right]
  p_isometry L _ x y _ _ _ := by simp [L.dist_map]
  exists_profile _ :=
    ⟨C.phi, C.measurable_phi, fun s t r ↦ ⟨C.phi_nonneg s t r, C.phi_le_one s t r⟩,
      C.phi_symm, C.phi_antitone, fun x y _ _ _ ↦ by
        rw [integral_const, probReal_univ, one_smul], C.integrable_phi⟩

/-- Evaluation of `(ClassicalWDRCM.toGeneralizedWDRCM C).p`. -/
@[simp]
theorem ClassicalWDRCM.toGeneralizedWDRCM_p {d : ℕ} (C : ClassicalWDRCM d)
    (x y : MarkedPoint d) (η : MarkedConfig d) :
    C.toGeneralizedWDRCM.p x y η = C.phi x.2 y.2 (dist x.1 y.1) := (rfl)

end Papers.arxiv_2311_04023
