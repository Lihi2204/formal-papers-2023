module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Implicit augmented
   Lagrangian and generalized optimization", arXiv:2302.00363, https://arxiv.org/abs/2302.00363v2,
   DOI: https://doi.org/10.23952/jano.6.2024.2.08. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ParametricMinimization
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2302_00363.Defs

import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff

/-!
# Stationarity for Parametric Optimization ($\Upsilon$-Stationarity)

This module formalizes Section 3.2 of De Marchi (2024): parametric $\Upsilon$-stationarity and
certificate pairs associated with a marginal value function $p(x) := \inf_{z \in F} P(x, z)$ and
oracle $\mathbf{O}(x) := \arg\min_{z \in F} P(x, z)$, together with Proposition 3.2 (approximate
M-stationarity of $p$ implies approximate $\Upsilon$-stationarity) and Proposition 3.3 (any
approximate $\Upsilon$-stationary pair is approximately M-stationary for the joint objective $P$).

## Main declarations

- `Papers.arxiv_2302_00363.upsilonFiber`,
  `Papers.arxiv_2302_00363.innerParamSubdiffSet_eq_biUnion_upsilonFiber`,
  `Papers.arxiv_2302_00363.isClosed_upsilonFiber`.
- `Papers.arxiv_2302_00363.IsUpsilonStationary`,
  `Papers.arxiv_2302_00363.IsApproxUpsilonStationary`,
  `Papers.arxiv_2302_00363.isApproxUpsilonStationary_zero_iff`.
- `Papers.arxiv_2302_00363.IsUpsilonPair`,
  `Papers.arxiv_2302_00363.IsApproxUpsilonPair`,
  `Papers.arxiv_2302_00363.isApproxUpsilonPair_zero_iff`,
  `Papers.arxiv_2302_00363.infDist_innerParamSubdiffSet_le_upsilonFiber`,
  `Papers.arxiv_2302_00363.IsApproxUpsilonPair.isApproxUpsilonStationary`,
  `Papers.arxiv_2302_00363.IsApproxUpsilonStationary.exists_isApproxUpsilonPair`.
- `Papers.arxiv_2302_00363.infDist_innerParamSubdiffSet_le`,
  `Papers.arxiv_2302_00363.IsApproxMStationary.isApproxUpsilonStationary`,
  `Papers.arxiv_2302_00363.IsMStationary.isUpsilonStationary`,
  `Papers.arxiv_2302_00363.IsApproxUpsilonPair.isApproxMStationary`,
  `Papers.arxiv_2302_00363.IsUpsilonPair.isMStationary`.

## Source correspondence

Anchored to `arXiv:2302.00363v2` (`TeX/Text/UpsilonStationarity.tex`):

- , , ,
  , :
  `upsilonFiber`, `innerParamSubdiffSet_eq_biUnion_upsilonFiber`, `IsUpsilonStationary`,
  `IsApproxUpsilonStationary`, `isApproxUpsilonStationary_zero_iff`, `IsUpsilonPair`,
  `IsApproxUpsilonPair`, `isApproxUpsilonPair_zero_iff`,
  `infDist_innerParamSubdiffSet_le_upsilonFiber`,
  `IsApproxUpsilonPair.isApproxUpsilonStationary`,
  `IsApproxUpsilonStationary.exists_isApproxUpsilonPair`, `infDist_innerParamSubdiffSet_le`.
- : `IsApproxMStationary.isApproxUpsilonStationary`,
  `IsMStationary.isUpsilonStationary`.
- : `IsApproxUpsilonPair.isApproxMStationary`,
  `IsUpsilonPair.isMStationary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00363

open Filter Set VariationalAnalysis
open scoped Topology RealInnerProductSpace

section BasicDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial subdifferential fiber $\{v \in E \mid (v, 0) \in \partial P(x, z)\}$ associated with
a parameter $x \in E$ and slack point $z \in F$. -/
def upsilonFiber (P : E × F → EReal) (x : E) (z : F) : Set E :=
  {v : E | (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ E F) ∈ limitingSubdiff P (x, z)}

/-- Definitional unfolding of `upsilonFiber`. -/
theorem upsilonFiber_def (P : E × F → EReal) (x : E) (z : F) :
    upsilonFiber P x z =
      {v : E | (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ E F) ∈
        limitingSubdiff P (x, z)} := by rfl

@[simp, grind =]
theorem mem_upsilonFiber_iff {P : E × F → EReal} {x : E} {z : F} {v : E} :
    v ∈ upsilonFiber P x z ↔
      (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ E F) ∈ limitingSubdiff P (x, z) := by rfl

/-- Decomposition
$\Upsilon(x) = \bigcup_{z \in \mathbf{O}(x)} \{v \mid (v, 0) \in \partial P(x, z)\}$
of `innerParamSubdiffSet` into `upsilonFiber`s over `paramArgmin`. -/
theorem innerParamSubdiffSet_eq_biUnion_upsilonFiber (P : E × F → EReal) (x : E) :
    innerParamSubdiffSet P x = ⋃ z ∈ paramArgmin P x, upsilonFiber P x z := by
  ext v
  simp only [mem_innerParamSubdiffSet_iff, Set.mem_iUnion, exists_prop, mem_upsilonFiber_iff]

/-- Every `upsilonFiber P x z` is closed in $E$. -/
theorem isClosed_upsilonFiber (P : E × F → EReal) (x : E) (z : F) :
    IsClosed (upsilonFiber P x z) := by
  have hc_fst : Continuous (fun ζ : E →L[ℝ] ℝ ↦ ζ.comp (ContinuousLinearMap.fst ℝ E F)) :=
    ((ContinuousLinearMap.compL ℝ (E × F) E ℝ).flip (ContinuousLinearMap.fst ℝ E F)).continuous
  exact (isClosed_limitingSubdiff P (x, z)).preimage (hc_fst.comp (innerSL ℝ).continuous)

/-- For $z \in \mathbf{O}(x)$, the fiber `upsilonFiber P x z` is contained in $\Upsilon(x)$. -/
theorem upsilonFiber_subset_innerParamSubdiffSet {P : E × F → EReal} {x : E} {z : F}
    (hz : z ∈ paramArgmin P x) :
    upsilonFiber P x z ⊆ innerParamSubdiffSet P x :=
  fun _ hv ↦ mem_innerParamSubdiffSet_iff.2 ⟨z, hz, hv⟩

/-- A point $x^\ast \in \mathrm{dom}\,p$ is *$\Upsilon$-stationary* relative to
$p(x) := \inf_z P(x, z)$ if $0 \in \Upsilon(x^\ast)$. -/
def IsUpsilonStationary (P : E × F → EReal) (xStar : E) : Prop :=
  paramValue P xStar < ⊤ ∧ (0 : E) ∈ innerParamSubdiffSet P xStar

/-- Definitional unfolding of `IsUpsilonStationary`. -/
theorem isUpsilonStationary_def (P : E × F → EReal) (xStar : E) :
    IsUpsilonStationary P xStar =
      (paramValue P xStar < ⊤ ∧ (0 : E) ∈ innerParamSubdiffSet P xStar) := by rfl

@[simp, grind =]
theorem isUpsilonStationary_iff {P : E × F → EReal} {xStar : E} :
    IsUpsilonStationary P xStar ↔
      paramValue P xStar < ⊤ ∧ (0 : E) ∈ innerParamSubdiffSet P xStar := by rfl

/-- Given $\varepsilon \in \mathbb{R}$, a point $x^\ast \in \mathrm{dom}\,p$ is
*$\varepsilon$-$\Upsilon$-stationary* relative to $p(x) := \inf_z P(x, z)$ if $\Upsilon(x^\ast)$ is
nonempty and $\mathrm{dist}(0, \Upsilon(x^\ast)) \le \varepsilon$. -/
def IsApproxUpsilonStationary (P : E × F → EReal) (ε : ℝ) (xStar : E) : Prop :=
  paramValue P xStar < ⊤ ∧
    (innerParamSubdiffSet P xStar).Nonempty ∧
    Metric.infDist (0 : E) (innerParamSubdiffSet P xStar) ≤ ε

/-- Definitional unfolding of `IsApproxUpsilonStationary`. -/
theorem isApproxUpsilonStationary_def (P : E × F → EReal) (ε : ℝ) (xStar : E) :
    IsApproxUpsilonStationary P ε xStar =
      (paramValue P xStar < ⊤ ∧
        (innerParamSubdiffSet P xStar).Nonempty ∧
        Metric.infDist (0 : E) (innerParamSubdiffSet P xStar) ≤ ε) := by rfl

@[simp, grind =]
theorem isApproxUpsilonStationary_iff {P : E × F → EReal} {ε : ℝ} {xStar : E} :
    IsApproxUpsilonStationary P ε xStar ↔
      paramValue P xStar < ⊤ ∧
        (innerParamSubdiffSet P xStar).Nonempty ∧
        Metric.infDist (0 : E) (innerParamSubdiffSet P xStar) ≤ ε := by rfl

/-- A pair $(x^\ast, z^\ast) \in E \times F$ is an exact *$\Upsilon$-stationary pair* for $P$ if
$z^\ast \in \mathbf{O}(x^\ast)$ and $(0, 0) \in \partial P(x^\ast, z^\ast)$. -/
def IsUpsilonPair (P : E × F → EReal) (xStar : E) (zStar : F) : Prop :=
  zStar ∈ paramArgmin P xStar ∧ (0 : E) ∈ upsilonFiber P xStar zStar

/-- Definitional unfolding of `IsUpsilonPair`. -/
theorem isUpsilonPair_def (P : E × F → EReal) (xStar : E) (zStar : F) :
    IsUpsilonPair P xStar zStar =
      (zStar ∈ paramArgmin P xStar ∧ (0 : E) ∈ upsilonFiber P xStar zStar) := by rfl

@[simp, grind =]
theorem isUpsilonPair_iff {P : E × F → EReal} {xStar : E} {zStar : F} :
    IsUpsilonPair P xStar zStar ↔
      zStar ∈ paramArgmin P xStar ∧ (0 : E) ∈ upsilonFiber P xStar zStar := by rfl

/-- A point $x^\ast$ is $\Upsilon$-stationary if and only if it admits an exact
$\Upsilon$-stationary pair $(x^\ast, z^\ast)$. -/
theorem isUpsilonStationary_iff_exists_isUpsilonPair {P : E × F → EReal} {xStar : E} :
    IsUpsilonStationary P xStar ↔ ∃ zStar : F, IsUpsilonPair P xStar zStar := by
  rw [isUpsilonStationary_iff, mem_innerParamSubdiffSet_iff]
  refine ⟨fun ⟨_, zStar, hz, h0⟩ ↦ ⟨zStar, isUpsilonPair_iff.2 ⟨hz, h0⟩⟩, ?_⟩
  rintro ⟨zStar, hp⟩
  rw [isUpsilonPair_iff, mem_upsilonFiber_iff] at hp
  exact ⟨lt_top_iff_ne_top.2 (paramValue_ne_top_of_mem_paramArgmin hp.1), zStar, hp.1, hp.2⟩

/-- Given $\varepsilon \in \mathbb{R}$, a pair $(x^\ast, z^\ast) \in E \times F$ is an
*$\varepsilon$-$\Upsilon$-stationary pair* (certificate pair) relative to $p(x) := \inf_z P(x, z)$
if $z^\ast \in \mathbf{O}(x^\ast)$, the fiber `upsilonFiber P xStar zStar` is nonempty, and
$\mathrm{dist}(0, \mathrm{upsilonFiber}\,P\,x^\ast\,z^\ast) \le \varepsilon$. -/
def IsApproxUpsilonPair (P : E × F → EReal) (ε : ℝ) (xStar : E) (zStar : F) : Prop :=
  zStar ∈ paramArgmin P xStar ∧
    (upsilonFiber P xStar zStar).Nonempty ∧
    Metric.infDist (0 : E) (upsilonFiber P xStar zStar) ≤ ε

/-- Definitional unfolding of `IsApproxUpsilonPair`. -/
theorem isApproxUpsilonPair_def (P : E × F → EReal) (ε : ℝ) (xStar : E) (zStar : F) :
    IsApproxUpsilonPair P ε xStar zStar =
      (zStar ∈ paramArgmin P xStar ∧
        (upsilonFiber P xStar zStar).Nonempty ∧
        Metric.infDist (0 : E) (upsilonFiber P xStar zStar) ≤ ε) := by rfl

@[simp, grind =]
theorem isApproxUpsilonPair_iff {P : E × F → EReal} {ε : ℝ} {xStar : E} {zStar : F} :
    IsApproxUpsilonPair P ε xStar zStar ↔
      zStar ∈ paramArgmin P xStar ∧
        (upsilonFiber P xStar zStar).Nonempty ∧
        Metric.infDist (0 : E) (upsilonFiber P xStar zStar) ≤ ε := by rfl

/-- $0$-$\Upsilon$-stationarity of a pair $(x^\ast, z^\ast)$ coincides with exact
$\Upsilon$-stationarity of $(x^\ast, z^\ast)$, by closedness of `upsilonFiber`. -/
theorem isApproxUpsilonPair_zero_iff {P : E × F → EReal} {xStar : E} {zStar : F} :
    IsApproxUpsilonPair P 0 xStar zStar ↔ IsUpsilonPair P xStar zStar := by
  rw [isApproxUpsilonPair_iff, isUpsilonPair_iff]
  refine ⟨fun ⟨hz, hne, hle⟩ ↦ ⟨hz, ?_⟩,
    fun ⟨hz, h0⟩ ↦ ⟨hz, ⟨0, h0⟩, by simp [Metric.infDist_zero_of_mem h0]⟩⟩
  exact ((isClosed_upsilonFiber P xStar zStar).mem_iff_infDist_zero hne).2
    (le_antisymm hle Metric.infDist_nonneg)

/-- Certificate upper bound: for any $z^\ast \in \mathbf{O}(x^\ast)$ with nonempty fiber,
$\mathrm{dist}(0, \Upsilon(x^\ast)) \le \mathrm{dist}(0, \mathrm{upsilonFiber}\,P\,x^\ast\,z^\ast)$.
-/
theorem infDist_innerParamSubdiffSet_le_upsilonFiber {P : E × F → EReal} {xStar : E} {zStar : F}
    (hz : zStar ∈ paramArgmin P xStar) (hne : (upsilonFiber P xStar zStar).Nonempty) :
    Metric.infDist (0 : E) (innerParamSubdiffSet P xStar) ≤
      Metric.infDist (0 : E) (upsilonFiber P xStar zStar) :=
  Metric.infDist_le_infDist_of_subset (upsilonFiber_subset_innerParamSubdiffSet hz) hne

/-- Any $\varepsilon$-$\Upsilon$-stationary pair $(x^\ast, z^\ast)$ certifies
$\varepsilon$-$\Upsilon$-stationarity of $x^\ast$. -/
theorem IsApproxUpsilonPair.isApproxUpsilonStationary {P : E × F → EReal} {ε : ℝ}
    {xStar : E} {zStar : F} (h : IsApproxUpsilonPair P ε xStar zStar) :
    IsApproxUpsilonStationary P ε xStar := by
  rw [isApproxUpsilonPair_iff] at h
  rcases h with ⟨hz, hne, hle⟩
  rw [isApproxUpsilonStationary_iff]
  exact ⟨lt_top_iff_ne_top.2 (paramValue_ne_top_of_mem_paramArgmin hz),
    Set.Nonempty.mono (upsilonFiber_subset_innerParamSubdiffSet hz) hne,
    (infDist_innerParamSubdiffSet_le_upsilonFiber hz hne).trans hle⟩

/-- Any exact $\Upsilon$-stationary pair $(x^\ast, z^\ast)$ certifies $\Upsilon$-stationarity of
$x^\ast$. -/
theorem IsUpsilonPair.isUpsilonStationary {P : E × F → EReal} {xStar : E} {zStar : F}
    (h : IsUpsilonPair P xStar zStar) : IsUpsilonStationary P xStar :=
  isUpsilonStationary_iff_exists_isUpsilonPair.2 ⟨zStar, h⟩

end BasicDefs

section RegularityAndComparison

/-- Under lower semicontinuity and local uniform level-boundedness of $P$ in a finite-dimensional
decision space $F$, $0$-$\Upsilon$-stationarity coincides with $\Upsilon$-stationarity. -/
theorem isApproxUpsilonStationary_zero_iff
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : E × F → EReal} (hlsc : LowerSemicontinuous P) (hlb : IsLevelBoundedLocallyUniformly P)
    {xStar : E} :
    IsApproxUpsilonStationary P 0 xStar ↔ IsUpsilonStationary P xStar := by
  rw [isApproxUpsilonStationary_iff, isUpsilonStationary_iff]
  refine ⟨fun ⟨hdom, hne, hle⟩ ↦ ⟨hdom, ?_⟩,
    fun ⟨hdom, h0⟩ ↦ ⟨hdom, ⟨0, h0⟩, by simp [Metric.infDist_zero_of_mem h0]⟩⟩
  exact ((isClosed_innerParamSubdiffSet hlsc hlb xStar).mem_iff_infDist_zero hne).2
    (le_antisymm hle Metric.infDist_nonneg)

/-- Existence of a certificate pair: when $E$ and $F$ are finite-dimensional and $P$ is lower
semicontinuous and locally uniformly level-bounded, every $\varepsilon$-$\Upsilon$-stationary
point $x^\ast$ admits a certificate $z^\ast \in \mathbf{O}(x^\ast)$ such that $(x^\ast, z^\ast)$
is an $\varepsilon$-$\Upsilon$-stationary pair attaining $\mathrm{dist}(0, \Upsilon(x^\ast))$. -/
theorem IsApproxUpsilonStationary.exists_isApproxUpsilonPair
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : E × F → EReal} (hlsc : LowerSemicontinuous P) (hlb : IsLevelBoundedLocallyUniformly P)
    {ε : ℝ} {xStar : E} (h : IsApproxUpsilonStationary P ε xStar) :
    ∃ zStar : F, IsApproxUpsilonPair P ε xStar zStar ∧
      Metric.infDist (0 : E) (upsilonFiber P xStar zStar) =
        Metric.infDist (0 : E) (innerParamSubdiffSet P xStar) := by
  rw [isApproxUpsilonStationary_iff] at h
  rcases h with ⟨-, hne, hle⟩
  obtain ⟨vMin, hvMin, hdist⟩ :=
    (isClosed_innerParamSubdiffSet hlsc hlb xStar).exists_infDist_eq_dist hne (0 : E)
  obtain ⟨zStar, hzStar, hvFiber⟩ := mem_innerParamSubdiffSet_iff.1 hvMin
  have hfib_ne : (upsilonFiber P xStar zStar).Nonempty := ⟨vMin, hvFiber⟩
  have hfib_le : Metric.infDist (0 : E) (upsilonFiber P xStar zStar) ≤
      Metric.infDist (0 : E) (innerParamSubdiffSet P xStar) := by
    rw [hdist]
    exact Metric.infDist_le_dist_of_mem hvFiber
  have heq : Metric.infDist (0 : E) (upsilonFiber P xStar zStar) =
      Metric.infDist (0 : E) (innerParamSubdiffSet P xStar) :=
    le_antisymm hfib_le (infDist_innerParamSubdiffSet_le_upsilonFiber hzStar hfib_ne)
  exact ⟨zStar, isApproxUpsilonPair_iff.2 ⟨hzStar, hfib_ne, heq.le.trans hle⟩, heq⟩

/-- Parametric subdifferential distance lower bound: when $\partial p(\bar{x})$ is nonempty,
$\mathrm{dist}(0, \Upsilon(\bar{x})) \le \mathrm{dist}(0, \partial p(\bar{x}))$. -/
theorem infDist_innerParamSubdiffSet_le
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : E × F → EReal} (hbot : ∀ q, P q ≠ ⊥) (hlsc : LowerSemicontinuous P)
    (hlb : IsLevelBoundedLocallyUniformly P) {xBar : E}
    (hne : (innerLimitingSubdiff (paramValue P) xBar).Nonempty) :
    Metric.infDist (0 : E) (innerParamSubdiffSet P xBar) ≤
      Metric.infDist (0 : E) (innerLimitingSubdiff (paramValue P) xBar) :=
  Metric.infDist_le_infDist_of_subset
    (innerLimitingSubdiff_paramValue_subset hbot hlsc hlb xBar) hne

/-- For a proper-from-below, lower semicontinuous, locally uniformly level-bounded bivariate
objective $P$, any $\varepsilon$-M-stationary point of $p(x) := \inf_z P(x, z)$ is
$\varepsilon$-$\Upsilon$-stationary. -/
theorem IsApproxMStationary.isApproxUpsilonStationary
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : E × F → EReal} (hbot : ∀ q, P q ≠ ⊥) (hlsc : LowerSemicontinuous P)
    (hlb : IsLevelBoundedLocallyUniformly P) {ε : ℝ} {xStar : E}
    (h : IsApproxMStationary (paramValue P) ε xStar) :
    IsApproxUpsilonStationary P ε xStar := by
  rw [isApproxMStationary_iff] at h
  rcases h with ⟨hne, hle⟩
  rcases hne with ⟨v₀, hv₀⟩
  have hne' : (innerLimitingSubdiff (paramValue P) xStar).Nonempty := ⟨v₀, hv₀⟩
  have hlt_top : paramValue P xStar < ⊤ :=
    lt_top_iff_ne_top.2 (ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hv₀))
  have hsub := innerLimitingSubdiff_paramValue_subset hbot hlsc hlb xStar
  rw [isApproxUpsilonStationary_iff]
  exact ⟨hlt_top, Set.Nonempty.mono hsub hne',
    (infDist_innerParamSubdiffSet_le hbot hlsc hlb hne').trans hle⟩

/-- Any M-stationary point of $p(x) := \inf_z P(x, z)$ for a proper-from-below, lower
semicontinuous, locally uniformly level-bounded bivariate objective $P$ is $\Upsilon$-stationary.
-/
theorem IsMStationary.isUpsilonStationary
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : E × F → EReal} (hbot : ∀ q, P q ≠ ⊥) (hlsc : LowerSemicontinuous P)
    (hlb : IsLevelBoundedLocallyUniformly P) {xStar : E}
    (h : IsMStationary (paramValue P) xStar) :
    IsUpsilonStationary P xStar := by
  rw [isMStationary_iff] at h
  have hlt_top : paramValue P xStar < ⊤ :=
    lt_top_iff_ne_top.2 (ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 h))
  exact isUpsilonStationary_iff.2
    ⟨hlt_top, innerLimitingSubdiff_paramValue_subset hbot hlsc hlb xStar h⟩

private lemma toLp_zero_snd_mem_innerLimitingSubdiff_iff
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : E × F → EReal} {x : E} {z : F} {v : E} :
    WithLp.toLp 2 (v, (0 : F)) ∈
        innerLimitingSubdiff (fun q : WithLp 2 (E × F) ↦ P q.ofLp) (WithLp.toLp 2 (x, z)) ↔
      v ∈ upsilonFiber P x z := by
  rw [mem_innerLimitingSubdiff_iff, mem_upsilonFiber_iff]
  let e : WithLp 2 (E × F) ≃L[ℝ] E × F := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  have hfun : (fun q : WithLp 2 (E × F) ↦ P q.ofLp) = P ∘ e := rfl
  have hlin : innerSL ℝ (WithLp.toLp 2 (v, (0 : F))) =
      ((innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ E F)).comp
        (e : WithLp 2 (E × F) →L[ℝ] E × F) := by
    ext q
    simp [e, WithLp.prod_inner_apply]
  rw [hfun, hlin, mem_limitingSubdiff_comp_continuousLinearEquiv e]
  rfl

private lemma norm_toLp_zero_snd
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (v : E) :
    ‖WithLp.toLp 2 (v, (0 : F))‖ = ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 (v, (0 : F))‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Any $\varepsilon$-$\Upsilon$-stationary pair $(x^\ast, z^\ast)$ associated with
$p(x) := \inf_z P(x, z)$ is $\varepsilon$-M-stationary for the bivariate minimization of $P$ on the
Hilbert product `WithLp 2 (E × F)`. -/
theorem IsApproxUpsilonPair.isApproxMStationary
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : E × F → EReal} {ε : ℝ} {xStar : E} {zStar : F}
    (h : IsApproxUpsilonPair P ε xStar zStar) :
    IsApproxMStationary (fun q : WithLp 2 (E × F) ↦ P q.ofLp) ε
      (WithLp.toLp 2 (xStar, zStar)) := by
  rw [isApproxUpsilonPair_iff] at h
  rcases h with ⟨-, ⟨v₀, hv₀⟩, hle⟩
  let S := innerLimitingSubdiff (fun q : WithLp 2 (E × F) ↦ P q.ofLp)
    (WithLp.toLp 2 (xStar, zStar))
  have hS_ne : S.Nonempty := ⟨WithLp.toLp 2 (v₀, 0),
    toLp_zero_snd_mem_innerLimitingSubdiff_iff.2 hv₀⟩
  have hdist_le : Metric.infDist (0 : WithLp 2 (E × F)) S ≤
      Metric.infDist (0 : E) (upsilonFiber P xStar zStar) := by
    refine (Metric.le_infDist ⟨v₀, hv₀⟩).2 fun v hv ↦ ?_
    have hw : WithLp.toLp 2 (v, (0 : F)) ∈ S :=
      toLp_zero_snd_mem_innerLimitingSubdiff_iff.2 hv
    calc Metric.infDist (0 : WithLp 2 (E × F)) S
        ≤ dist (0 : WithLp 2 (E × F)) (WithLp.toLp 2 (v, (0 : F))) :=
          Metric.infDist_le_dist_of_mem hw
      _ = dist (0 : E) v := by
          rw [dist_zero_left, dist_zero_left, norm_toLp_zero_snd]
  exact isApproxMStationary_iff.2 ⟨hS_ne, hdist_le.trans hle⟩

/-- Any exact $\Upsilon$-stationary pair $(x^\ast, z^\ast)$ is M-stationary for the bivariate
minimization of $P$ on `WithLp 2 (E × F)`. -/
theorem IsUpsilonPair.isMStationary
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : E × F → EReal} {xStar : E} {zStar : F}
    (h : IsUpsilonPair P xStar zStar) :
    IsMStationary (fun q : WithLp 2 (E × F) ↦ P q.ofLp) (WithLp.toLp 2 (xStar, zStar)) :=
  isApproxMStationary_zero_iff.1
    ((isApproxUpsilonPair_zero_iff.2 h).isApproxMStationary)

end RegularityAndComparison

end Papers.arxiv_2302_00363
