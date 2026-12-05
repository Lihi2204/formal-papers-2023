module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huajian Jiang, Xiaojun Cui, "Metric
   viscosity solutions and distance-like functions on the Wasserstein space", arXiv:2311.10618,
   https://arxiv.org/abs/2311.10618, DOI: https://doi.org/10.1016/j.difgeo.2026.102387. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.MetricViscosity.Slope
public import PaperLib.Geometry.Metric.Busemann
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
public import TauCeti.Topology.MetricSpace.Length

/-!
# Core Definitions for Metric Viscosity Solutions and Distance-Like Functions

Core paper-faithful definitions, `@[simp]`/`_def`/`_iff` API lemmas, and totalization bridges
for Huajian Jiang and Xiaojun Cui (arXiv:2311.10618).

## Main definitions

- `ennrealLocalSlopeOn`, `localSlopeOn`, `ennrealGlobalSlopeOn`, `globalSlopeOn`: local and global
  metric slopes on an open subset `Ω ⊂ Y`.
- `IsMetricViscositySolutionOn`, `IsMetricViscositySolution`, `LocallyLipschitzWithOneOn`: metric
  viscosity solutions of the eikonal equation `|∇u|(y) = 1`.
- `IsInfinityDivergingSets`, `IsDlCFunction`, `IsDlGFunction`: `dl_C`-functions and
  `dl_G`-functions on unbounded metric spaces.
- `IsRectifiableOn`, `IsRegularCurveOn`, `IsRay`, `IsUnitSpeedRay`, `IsUnitSpeedGeodesic`:
  rectifiable curves, regular curves, rays, and unit-speed geodesics.
- `IsEpsNegativeGradientCurveOn`, `IsNegativeGradientCurveOn`, `IsNegativeGradientRay`,
  `IsUnitSpeedNegativeGradientRay`, `IsStrongMetricViscositySolutionOn`: negative gradient curves
  and strong metric viscosity solutions.
- `deltaGe`: the `δ`-slope partial order `x ⪰_δ y` used in the Zorn's Lemma argument.
- `SatisfiesCSCondition`, `SatisfiesRelCompactCSCondition`, `SatisfiesClosedSetCSCondition`,
  `IsUnitSpeedCorayTo`, `IsCorayTo`: `(CS)` conditions and co-rays.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_10618

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-- Extended lower local slope `|∂u|(y) = limsup_{x ≠ y, x → y} (u y - u x)⁺ / d(y, x)`. -/
def ennrealLowerLocalSlope {Y : Type*} [PseudoMetricSpace Y] (u : Y → ℝ) (y : Y) : ℝ≥0∞ :=
  limsup (fun x ↦ ENNReal.ofReal (u y - u x) / edist y x) (𝓝[≠] y)

/-- Definitional unfolding of `ennrealLowerLocalSlope`. -/
theorem ennrealLowerLocalSlope_def {Y : Type*} [PseudoMetricSpace Y] (u : Y → ℝ) (y : Y) :
    ennrealLowerLocalSlope u y =
      limsup (fun x ↦ ENNReal.ofReal (u y - u x) / edist y x) (𝓝[≠] y) := rfl

/-- Real-valued lower local slope at `y`. -/
def lowerLocalSlope {Y : Type*} [PseudoMetricSpace Y] (u : Y → ℝ) (y : Y) : ℝ :=
  (ennrealLowerLocalSlope u y).toReal

/-- Definitional unfolding of `lowerLocalSlope`. -/
theorem lowerLocalSlope_def {Y : Type*} [PseudoMetricSpace Y] (u : Y → ℝ) (y : Y) :
    lowerLocalSlope u y = (ennrealLowerLocalSlope u y).toReal := rfl

/-! ### Local and Global Slopes, Metric Viscosity Solutions -/

section Slopes

variable {Y : Type*} [PseudoMetricSpace Y]

/-- Extended local slope `|∂u|(y) = limsup_{x ∈ Ω \ {y}, x → y} (u y - u x)⁺ / d(y, x)`. -/
def ennrealLocalSlopeOn (u : Y → ℝ) (Ω : Set Y) (y : Y) : ℝ≥0∞ :=
  limsup (fun x ↦ ENNReal.ofReal (u y - u x) / edist y x) (𝓝[Ω \ {y}] y)

/-- Real-valued local slope on `Ω` at `y`. -/
def localSlopeOn (u : Y → ℝ) (Ω : Set Y) (y : Y) : ℝ :=
  (ennrealLocalSlopeOn u Ω y).toReal

/-- Extended global slope `l_u(y) = sup_{x ∈ Ω \ {y}} (u y - u x)⁺ / d(y, x)`. -/
def ennrealGlobalSlopeOn (u : Y → ℝ) (Ω : Set Y) (y : Y) : ℝ≥0∞ :=
  ⨆ x ∈ Ω \ {y}, ENNReal.ofReal (u y - u x) / edist y x

/-- Real-valued global slope `l_u(y)` on `Ω`. -/
def globalSlopeOn (u : Y → ℝ) (Ω : Set Y) (y : Y) : ℝ :=
  (ennrealGlobalSlopeOn u Ω y).toReal

/-- Definitional unfolding of `ennrealLocalSlopeOn`. -/
theorem ennrealLocalSlopeOn_def (u : Y → ℝ) (Ω : Set Y) (y : Y) :
    ennrealLocalSlopeOn u Ω y =
      limsup (fun x ↦ ENNReal.ofReal (u y - u x) / edist y x) (𝓝[Ω \ {y}] y) := rfl

/-- Definitional unfolding of `localSlopeOn`. -/
theorem localSlopeOn_def (u : Y → ℝ) (Ω : Set Y) (y : Y) :
    localSlopeOn u Ω y = (ennrealLocalSlopeOn u Ω y).toReal := rfl

/-- Definitional unfolding of `ennrealGlobalSlopeOn`. -/
theorem ennrealGlobalSlopeOn_def (u : Y → ℝ) (Ω : Set Y) (y : Y) :
    ennrealGlobalSlopeOn u Ω y = ⨆ x ∈ Ω \ {y}, ENNReal.ofReal (u y - u x) / edist y x := rfl

/-- Definitional unfolding of `globalSlopeOn`. -/
theorem globalSlopeOn_def (u : Y → ℝ) (Ω : Set Y) (y : Y) :
    globalSlopeOn u Ω y = (ennrealGlobalSlopeOn u Ω y).toReal := rfl

@[simp]
theorem localSlopeOn_eq_one_iff {u : Y → ℝ} {Ω : Set Y} {y : Y} :
    localSlopeOn u Ω y = 1 ↔ ennrealLocalSlopeOn u Ω y = 1 := by
  rw [localSlopeOn_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ENNReal.toReal_one]⟩
  have hne : ennrealLocalSlopeOn u Ω y ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at h
    exact zero_ne_one h
  rw [← ENNReal.ofReal_toReal hne, h, ENNReal.ofReal_one]

@[simp]
theorem globalSlopeOn_eq_one_iff {u : Y → ℝ} {Ω : Set Y} {y : Y} :
    globalSlopeOn u Ω y = 1 ↔ ennrealGlobalSlopeOn u Ω y = 1 := by
  rw [globalSlopeOn_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ENNReal.toReal_one]⟩
  have hne : ennrealGlobalSlopeOn u Ω y ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at h
    exact zero_ne_one h
  rw [← ENNReal.ofReal_toReal hne, h, ENNReal.ofReal_one]

theorem ennrealLocalSlopeOn_eq_ennrealLowerLocalSlope {u : Y → ℝ} {Ω : Set Y}
    (hΩ : IsOpen Ω) {y : Y} (hy : y ∈ Ω) :
    ennrealLocalSlopeOn u Ω y = ennrealLowerLocalSlope u y := by
  rw [ennrealLocalSlopeOn_def, ennrealLowerLocalSlope_def]
  have hnhds : 𝓝[Ω \ {y}] y = 𝓝[≠] y := by
    rw [Set.sdiff_eq, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds hy))]
  rw [hnhds]

theorem localSlopeOn_eq_lowerLocalSlope {u : Y → ℝ} {Ω : Set Y}
    (hΩ : IsOpen Ω) {y : Y} (hy : y ∈ Ω) :
    localSlopeOn u Ω y = lowerLocalSlope u y := by
  rw [localSlopeOn_def, lowerLocalSlope_def,
    ennrealLocalSlopeOn_eq_ennrealLowerLocalSlope hΩ hy]

theorem ennrealLocalSlopeOn_le_ennrealGlobalSlopeOn (u : Y → ℝ) (Ω : Set Y) (y : Y) :
    ennrealLocalSlopeOn u Ω y ≤ ennrealGlobalSlopeOn u Ω y := by
  rw [ennrealLocalSlopeOn_def, ennrealGlobalSlopeOn_def]
  refine limsup_le_of_le (h := ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact le_biSup (fun x ↦ ENNReal.ofReal (u y - u x) / edist y x) hx

theorem ennrealLocalSlopeOn_add_const (u : Y → ℝ) (c : ℝ) (Ω : Set Y) (y : Y) :
    ennrealLocalSlopeOn (fun x ↦ u x + c) Ω y = ennrealLocalSlopeOn u Ω y := by
  simp only [ennrealLocalSlopeOn_def, add_sub_add_right_eq_sub]

theorem ennrealGlobalSlopeOn_add_const (u : Y → ℝ) (c : ℝ) (Ω : Set Y) (y : Y) :
    ennrealGlobalSlopeOn (fun x ↦ u x + c) Ω y = ennrealGlobalSlopeOn u Ω y := by
  simp only [ennrealGlobalSlopeOn_def, add_sub_add_right_eq_sub]

/-- Metric viscosity solution of `|∇u|(y) = 1` on `Ω` (Definition 1.1). -/
def IsMetricViscositySolutionOn (u : Y → ℝ) (Ω : Set Y) : Prop :=
  LocallyLipschitzOn Ω u ∧ ∀ y ∈ Ω, ennrealLocalSlopeOn u Ω y = 1

/-- Definitional unfolding of `IsMetricViscositySolutionOn`. -/
theorem isMetricViscositySolutionOn_def (u : Y → ℝ) (Ω : Set Y) :
    IsMetricViscositySolutionOn u Ω =
      (LocallyLipschitzOn Ω u ∧ ∀ y ∈ Ω, ennrealLocalSlopeOn u Ω y = 1) := rfl

/-- Metric viscosity solution on the entire space `Y`. -/
def IsMetricViscositySolution (u : Y → ℝ) : Prop :=
  IsMetricViscositySolutionOn u Set.univ

/-- Definitional unfolding of `IsMetricViscositySolution`. -/
theorem isMetricViscositySolution_def (u : Y → ℝ) :
    IsMetricViscositySolution u = IsMetricViscositySolutionOn u Set.univ := rfl

theorem IsMetricViscositySolutionOn.continuousOn {u : Y → ℝ} {Ω : Set Y}
    (hu : IsMetricViscositySolutionOn u Ω) : ContinuousOn u Ω :=
  hu.1.continuousOn

theorem IsMetricViscositySolutionOn.add_const {u : Y → ℝ} {Ω : Set Y}
    (hu : IsMetricViscositySolutionOn u Ω) (c : ℝ) :
    IsMetricViscositySolutionOn (fun y ↦ u y + c) Ω := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨K, U, hU, hlip⟩ := hu.1 hy
    refine ⟨K, U, hU, fun a ha b hb ↦ ?_⟩
    simpa [edist_dist, Real.dist_eq] using hlip ha hb
  · rw [ennrealLocalSlopeOn_add_const]
    exact hu.2 y hy

/-- Local 1-Lipschitz continuity on `Ω` (`LipschitzOnWith 1` on a ball around each point). -/
def LocallyLipschitzWithOneOn (u : Y → ℝ) (Ω : Set Y) : Prop :=
  ContinuousOn u Ω ∧
    ∀ y ∈ Ω, ∃ r > 0, Metric.ball y r ⊆ Ω ∧ LipschitzOnWith 1 u (Metric.ball y r)

theorem locallyLipschitzWithOneOn_def (u : Y → ℝ) (Ω : Set Y) :
    LocallyLipschitzWithOneOn u Ω = (ContinuousOn u Ω ∧
      ∀ y ∈ Ω, ∃ r > 0, Metric.ball y r ⊆ Ω ∧ LipschitzOnWith 1 u (Metric.ball y r)) := rfl

theorem LocallyLipschitzWithOneOn.locallyLipschitzOn {u : Y → ℝ} {Ω : Set Y}
    (hu : LocallyLipschitzWithOneOn u Ω) : LocallyLipschitzOn Ω u := by
  intro y hy
  obtain ⟨r, hr, _, hlip⟩ := hu.2 y hy
  exact ⟨1, Metric.ball y r, nhdsWithin_le_nhds (Metric.ball_mem_nhds y hr), hlip⟩

/-- A `1`-Lipschitz function on an open set `Ω` is locally `1`-Lipschitz on `Ω`. -/
theorem locallyLipschitzWithOneOn_of_lipschitzOnWith {u : Y → ℝ} {Ω : Set Y}
    (hΩ : IsOpen Ω) (hu : LipschitzOnWith 1 u Ω) : LocallyLipschitzWithOneOn u Ω := by
  refine ⟨hu.continuousOn, fun y hy ↦ ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hΩ y hy
  exact ⟨r, hr, hsub, hu.mono hsub⟩

/-- A `1`-Lipschitz function on a neighborhood `U ∈ 𝓝[Ω] y` has local slope at most `1` at `y`. -/
theorem ennrealLocalSlopeOn_le_of_lipschitzOnWith {u : Y → ℝ} {Ω U : Set Y} {y : Y}
    (hu : LipschitzOnWith 1 u U) (hU : U ∈ 𝓝[Ω] y) (hy : y ∈ U) :
    ennrealLocalSlopeOn u Ω y ≤ 1 := by
  rw [ennrealLocalSlopeOn_def]
  refine limsup_le_of_le (h := ?_)
  filter_upwards [nhdsWithin_mono y Set.sdiff_subset hU] with x hx
  have hed : ENNReal.ofReal (u y - u x) ≤ edist (u y) (u x) := by
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  refine ENNReal.div_le_of_le_mul ?_
  simpa only [one_mul] using hed.trans (by simpa using hu hy hx)

/-- A `1`-Lipschitz function on `Ω` has global slope at most `1` at every point of `Ω`. -/
theorem ennrealGlobalSlopeOn_le_of_lipschitzOnWith {u : Y → ℝ} {Ω : Set Y} {y : Y}
    (hu : LipschitzOnWith 1 u Ω) (hy : y ∈ Ω) :
    ennrealGlobalSlopeOn u Ω y ≤ 1 := by
  rw [ennrealGlobalSlopeOn_def]
  refine iSup₂_le fun x hx ↦ ENNReal.div_le_of_le_mul ?_
  have hed : ENNReal.ofReal (u y - u x) ≤ edist (u y) (u x) := by
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  simpa only [one_mul] using hed.trans (by simpa using hu hy hx.1)

end Slopes

/-! ### Distance-Like Functions (`dl_C` and `dl_G`) -/

section DistanceLike

variable {Y : Type*} [MetricSpace Y]

/-- A sequence of nonempty closed sets whose distance from every basepoint diverges to `∞`. -/
def IsInfinityDivergingSets (H : ℕ → Set Y) : Prop :=
  (∀ n, (H n).Nonempty) ∧ (∀ n, IsClosed (H n)) ∧
    ∀ y₀ : Y, Tendsto (fun n ↦ Metric.infDist y₀ (H n)) atTop atTop

theorem isInfinityDivergingSets_def (H : ℕ → Set Y) :
    IsInfinityDivergingSets H = ((∀ n, (H n).Nonempty) ∧ (∀ n, IsClosed (H n)) ∧
      ∀ y₀ : Y, Tendsto (fun n ↦ Metric.infDist y₀ (H n)) atTop atTop) := rfl

theorem isInfinityDivergingSets_iff_exists {H : ℕ → Set Y} [hY : Nonempty Y] :
    IsInfinityDivergingSets H ↔ (∀ n, (H n).Nonempty) ∧ (∀ n, IsClosed (H n)) ∧
      ∃ y₀ : Y, Tendsto (fun n ↦ Metric.infDist y₀ (H n)) atTop atTop := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, hY.some, h.2.2 _⟩, fun ⟨hne, hcl, y₀, hy₀⟩ ↦
    ⟨hne, hcl, fun y₁ ↦ ?_⟩⟩
  rw [tendsto_atTop_atTop] at hy₀ ⊢
  intro b
  obtain ⟨N, hN⟩ := hy₀ (b + dist y₀ y₁)
  refine ⟨N, fun n hn ↦ ?_⟩
  have htri : Metric.infDist y₀ (H n) ≤ Metric.infDist y₁ (H n) + dist y₀ y₁ :=
    Metric.infDist_le_infDist_add_dist (x := y₀) (y := y₁) (s := H n)
  linarith [hN n hn]

/-- A `dl_C`-function on `(Y, d)` (Definition 1.2). -/
def IsDlCFunction (u : Y → ℝ) : Prop :=
  ∃ (H : ℕ → Set Y) (c : ℕ → ℝ), IsInfinityDivergingSets H ∧
    ∀ y : Y, Tendsto (fun n ↦ Metric.infDist y (H n) - c n) atTop (𝓝 (u y))

theorem isDlCFunction_def (u : Y → ℝ) :
    IsDlCFunction u = (∃ (H : ℕ → Set Y) (c : ℕ → ℝ), IsInfinityDivergingSets H ∧
      ∀ y : Y, Tendsto (fun n ↦ Metric.infDist y (H n) - c n) atTop (𝓝 (u y))) := rfl

/-- A `dl_G`-function on `(Y, d)`, encoding `d(y, ∅) = ∞` via `Metric.infEDist` (Def. 1.3). -/
def IsDlGFunction (u : Y → ℝ) : Prop :=
  ∀ y : Y, ∀ c : ℝ, c < u y → ENNReal.ofReal (u y - c) = Metric.infEDist y {x | u x ≤ c}

theorem isDlGFunction_def (u : Y → ℝ) :
    IsDlGFunction u = (∀ y : Y, ∀ c : ℝ, c < u y →
      ENNReal.ofReal (u y - c) = Metric.infEDist y {x | u x ≤ c}) := rfl

theorem isDlGFunction_iff {u : Y → ℝ} :
    IsDlGFunction u ↔ ∀ y : Y, ∀ c : ℝ, c < u y →
      {x | u x ≤ c}.Nonempty ∧ u y = c + Metric.infDist y {x | u x ≤ c} := by
  constructor <;> intro h y c hc
  · have hEq := h y c hc
    have hne_top : Metric.infEDist y {x | u x ≤ c} ≠ ⊤ := by
      rw [← hEq]; exact ENNReal.ofReal_ne_top
    have hne : {x | u x ≤ c}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.1 hempty, Metric.infEDist_empty] at hne_top
      exact hne_top rfl
    refine ⟨hne, ?_⟩
    have htoReal := congrArg ENNReal.toReal hEq
    rw [ENNReal.toReal_ofReal (sub_pos.2 hc).le] at htoReal
    rw [Metric.infDist, ← htoReal]
    ring
  · obtain ⟨hne, hu⟩ := h y c hc
    have hinf : ENNReal.ofReal (u y - c) = ENNReal.ofReal (Metric.infDist y {x | u x ≤ c}) := by
      congr 1; linarith
    rw [hinf, Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hne)]

theorem IsDlCFunction.lipschitzWith_one {u : Y → ℝ} (hu : IsDlCFunction u) :
    LipschitzWith 1 u := by
  obtain ⟨H, c, -, hlim⟩ := hu
  refine LipschitzWith.of_le_add fun x y ↦ ?_
  have hle : ∀ n : ℕ, Metric.infDist x (H n) - c n ≤
      (Metric.infDist y (H n) - c n) + dist x y :=
    fun n ↦ by linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := H n)]
  exact le_of_tendsto_of_tendsto (hlim x) ((hlim y).add tendsto_const_nhds)
    (Eventually.of_forall hle)

theorem IsDlGFunction.lipschitzWith_one {u : Y → ℝ} (hu : IsDlGFunction u) :
    LipschitzWith 1 u := by
  refine LipschitzWith.of_le_add fun x y ↦ ?_
  by_cases hxy : u x ≤ u y
  · linarith [dist_nonneg (x := x) (y := y)]
  · push Not at hxy
    have hx := (isDlGFunction_iff.1 hu x (u y) hxy).2
    have hle : Metric.infDist x {z | u z ≤ u y} ≤ dist x y :=
      Metric.infDist_le_dist_of_mem (le_rfl : u y ≤ u y)
    linarith

end DistanceLike

/-! ### Curves, Regular Curves, Rays, Unit-Speed Geodesics, Negative Gradient Curves -/

section Curves

variable {Y : Type*} [PseudoMetricSpace Y]

/-- A curve `γ : ℝ → Y` is rectifiable on `I` if `eVariationOn γ [a, b] < ∞` on `[a, b] ⊆ I`. -/
def IsRectifiableOn (γ : ℝ → Y) (I : Set ℝ) : Prop :=
  ∀ a b : ℝ, Icc a b ⊆ I → BoundedVariationOn γ (Icc a b)

/-- A regular curve on a non-degenerate interval `I` (Definition 2.1). -/
def IsRegularCurveOn (γ : ℝ → Y) (I : Set ℝ) : Prop :=
  I.OrdConnected ∧ I.Nontrivial ∧ ContinuousOn γ I ∧ IsRectifiableOn γ I ∧
    ∀ᵐ t ∂(MeasureTheory.volume.restrict I), TauCeti.metricDerivative γ t ≠ 0

theorem isRectifiableOn_def (γ : ℝ → Y) (I : Set ℝ) :
    IsRectifiableOn γ I = (∀ a b : ℝ, Icc a b ⊆ I → BoundedVariationOn γ (Icc a b)) := rfl

theorem isRegularCurveOn_def (γ : ℝ → Y) (I : Set ℝ) :
    IsRegularCurveOn γ I = (I.OrdConnected ∧ I.Nontrivial ∧ ContinuousOn γ I ∧
      IsRectifiableOn γ I ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict I), TauCeti.metricDerivative γ t ≠ 0) := rfl

theorem IsRegularCurveOn.continuousOn {γ : ℝ → Y} {I : Set ℝ} (h : IsRegularCurveOn γ I) :
    ContinuousOn γ I := h.2.2.1

/-- Constant-speed ray `γ : [0, ∞) → Y` (Definition 2.2). -/
def IsRay (γ : ℝ → Y) : Prop :=
  IsRegularCurveOn γ (Ici 0) ∧
    ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), dist (γ s) (γ t) = |s - t| * dist (γ 0) (γ 1)

theorem isRay_def (γ : ℝ → Y) :
    IsRay γ = (IsRegularCurveOn γ (Ici 0) ∧ ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      dist (γ s) (γ t) = |s - t| * dist (γ 0) (γ 1)) := rfl

theorem isRay_iff_pos_dist {γ : ℝ → Y} :
    IsRay γ ↔ 0 < dist (γ 0) (γ 1) ∧
      ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → dist (γ s) (γ t) = |s - t| * dist (γ 0) (γ 1) := by
  constructor
  · rintro ⟨⟨_, _, _, _, hae⟩, hdist⟩
    refine ⟨?_, hdist⟩
    by_contra hnpos
    have h0 : dist (γ 0) (γ 1) = 0 := le_antisymm (not_lt.1 hnpos) dist_nonneg
    have hconst : ∀ t ∈ Ioi (0 : ℝ), TauCeti.metricDerivative γ t = 0 := by
      intro t ht
      refine TauCeti.metricDerivative_eq_of_tendsto (Tendsto.congr' ?_ tendsto_const_nhds)
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht)] with s _ hsmem
      rw [edist_dist, hdist s hsmem.le t ht.le, h0, mul_zero, ENNReal.ofReal_zero, ENNReal.zero_div]
    have hnull : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ici (0 : ℝ))), t ∉ Ioi (0 : ℝ) := by
      filter_upwards [hae] with t ht hmem
      exact ht (hconst t hmem)
    rw [ae_restrict_iff' measurableSet_Ici, ae_iff] at hnull
    have hzero : MeasureTheory.volume (Ioc (0 : ℝ) 1) = 0 :=
      measure_mono_null (fun t ht ↦ by simp [ht.1.le, ht.1]) hnull
    simp at hzero
  · rintro ⟨hpos, hdist⟩
    let k : ℝ≥0 := ⟨dist (γ 0) (γ 1), dist_nonneg⟩
    have hlip : LipschitzOnWith k γ (Ici 0) :=
      LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
        rw [hdist s hs t ht, Real.dist_eq, mul_comm]; rfl
    refine ⟨⟨ordConnected_Ici, ?_, hlip.continuousOn, fun a b hab ↦ ?_, ?_⟩, hdist⟩
    · exact ⟨0, mem_Ici.2 le_rfl, 1, mem_Ici.2 zero_le_one, zero_ne_one⟩
    · have hb : eVariationOn γ (Icc a b) ≤ ↑k * eVariationOn id (Icc a b) :=
        (hlip.mono hab).comp_eVariationOn_le (mapsTo_id _)
      have hid : eVariationOn (id : ℝ → ℝ) (Icc a b) ≠ ⊤ := by
        rw [eVariationOn_id_Icc]; exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hid) hb
    · have hIoi : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ici 0)), t ∈ Ioi (0 : ℝ) := by
        rw [ae_restrict_iff' measurableSet_Ici]
        filter_upwards [volume.ae_ne (0 : ℝ)] with t ht0 ht
        exact lt_of_le_of_ne ht ht0.symm
      filter_upwards [hIoi] with t ht
      have ht_val : TauCeti.metricDerivative γ t = ENNReal.ofReal (dist (γ 0) (γ 1)) := by
        refine TauCeti.metricDerivative_eq_of_tendsto (Tendsto.congr' ?_ tendsto_const_nhds)
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht)] with s hne hs
        have hst : 0 < dist s t := dist_pos.2 hne
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_div_of_pos hst,
          Real.dist_eq, hdist s hs.le t ht.le, mul_div_cancel_left₀ _ (abs_sub_pos.2 hne).ne']
      rw [ht_val]
      exact (ENNReal.ofReal_pos.2 hpos).ne'

/-- Unit-speed ray (`k_γ = 1`). -/
def IsUnitSpeedRay (γ : ℝ → Y) : Prop :=
  IsRay γ ∧ dist (γ 0) (γ 1) = 1

theorem isUnitSpeedRay_def (γ : ℝ → Y) :
    IsUnitSpeedRay γ = (IsRay γ ∧ dist (γ 0) (γ 1) = 1) := rfl

theorem isUnitSpeedRay_iff_isIsometricRay {γ : ℝ → Y} :
    IsUnitSpeedRay γ ↔ Metric.IsIsometricRay γ := by
  rw [Metric.isIsometricRay_iff]
  constructor
  · rintro ⟨hray, hk⟩ s hs t ht
    rw [(isRay_iff_pos_dist.1 hray).2 s hs t ht, hk, mul_one]
  · intro h
    have h01 : dist (γ 0) (γ 1) = 1 := by simpa using h le_rfl zero_le_one
    refine ⟨isRay_iff_pos_dist.2 ⟨by linarith, fun s hs t ht ↦ ?_⟩, h01⟩
    rw [h hs ht, h01, mul_one]

/-- A unit-speed geodesic segment from `x` to `y` parameterized on `[0, dist x y]`. -/
def IsUnitSpeedGeodesic (γ : ℝ → Y) (x y : Y) : Prop :=
  γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|

theorem isUnitSpeedGeodesic_def (γ : ℝ → Y) (x y : Y) :
    IsUnitSpeedGeodesic γ x y = (γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|) := rfl

theorem IsUnitSpeedGeodesic.dist_source_apply {γ : ℝ → Y} {x y : Y}
    (h : IsUnitSpeedGeodesic γ x y) {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) :
    dist x (γ t) = t := by
  have ht0 := h.2.2 0 (left_mem_Icc.2 dist_nonneg) t ht
  rwa [h.1, zero_sub, abs_neg, abs_of_nonneg ht.1] at ht0

theorem IsUnitSpeedGeodesic.isGeodesicSegment {γ : ℝ → Y} {x y : Y}
    (h : IsUnitSpeedGeodesic γ x y) :
    TauCeti.IsGeodesicSegment (fun t ↦ γ (t * dist x y)) x y where
  source := by simp [h.1]
  target := by simp [h.2.1]
  dist_eq s hs t ht := by
    have hmul {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : r * dist x y ∈ Icc 0 (dist x y) :=
      ⟨mul_nonneg hr.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg hr.2⟩
    rw [h.2.2 _ (hmul hs) _ (hmul ht), ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]

theorem isUnitSpeedGeodesic_of_isGeodesicSegment {Z : Type*} [MetricSpace Z] {γ : ℝ → Z}
    {x y : Z} (h : TauCeti.IsGeodesicSegment γ x y) :
    IsUnitSpeedGeodesic (fun t ↦ γ (t / dist x y)) x y := by
  refine ⟨by simp [h.source], ?_, fun s hs t ht ↦ ?_⟩
  · by_cases hxy : dist x y = 0
    · dsimp only
      rw [hxy, zero_div, h.source, dist_eq_zero.1 hxy]
    · simp [div_self hxy, h.target]
  · by_cases hxy : dist x y = 0
    · have hs0 : s = 0 := le_antisymm (by linarith [hs.2]) hs.1
      have ht0 : t = 0 := le_antisymm (by linarith [ht.2]) ht.1
      simp [hs0, ht0]
    · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
      have hdiv {r : ℝ} (hr : r ∈ Icc 0 (dist x y)) : r / dist x y ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hr.1 dist_nonneg, (div_le_one hpos).2 hr.2⟩
      rw [h.dist_eq _ (hdiv hs) _ (hdiv ht), ← sub_div, abs_div, abs_of_pos hpos,
        div_mul_cancel₀ _ hxy]

/-- An `ε`-negative gradient curve `γ : [0, r] → Ω` of `u` (Section 1). -/
def IsEpsNegativeGradientCurveOn (u : Y → ℝ) (Ω : Set Y) (ε : ℝ) (γ : ℝ → Y) (r : ℝ) : Prop :=
  0 < r ∧ MapsTo γ (Icc 0 r) Ω ∧ IsRegularCurveOn γ (Icc 0 r) ∧
    ∀ t₁ ∈ Icc 0 r, ∀ t₂ ∈ Icc 0 r, t₁ ≤ t₂ → dist (γ t₁) (γ t₂) - ε ≤ u (γ t₁) - u (γ t₂)

theorem isEpsNegativeGradientCurveOn_def (u : Y → ℝ) (Ω : Set Y) (ε : ℝ) (γ : ℝ → Y) (r : ℝ) :
    IsEpsNegativeGradientCurveOn u Ω ε γ r = (0 < r ∧ MapsTo γ (Icc 0 r) Ω ∧
      IsRegularCurveOn γ (Icc 0 r) ∧ ∀ t₁ ∈ Icc 0 r, ∀ t₂ ∈ Icc 0 r, t₁ ≤ t₂ →
        dist (γ t₁) (γ t₂) - ε ≤ u (γ t₁) - u (γ t₂)) := rfl

/-- A negative gradient curve `γ : I → Y` of `u` (Definition 2.3). -/
def IsNegativeGradientCurveOn (u : Y → ℝ) (γ : ℝ → Y) (I : Set ℝ) : Prop :=
  IsRegularCurveOn γ I ∧
    ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≤ t₂ → u (γ t₁) - u (γ t₂) = dist (γ t₂) (γ t₁)

theorem isNegativeGradientCurveOn_def (u : Y → ℝ) (γ : ℝ → Y) (I : Set ℝ) :
    IsNegativeGradientCurveOn u γ I = (IsRegularCurveOn γ I ∧
      ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≤ t₂ → u (γ t₁) - u (γ t₂) = dist (γ t₂) (γ t₁)) := rfl

/-- A negative gradient ray of `u` (Definition 2.3). -/
def IsNegativeGradientRay (u : Y → ℝ) (γ : ℝ → Y) : Prop :=
  IsRay γ ∧
    ∀ t₁ ∈ Ici (0 : ℝ), ∀ t₂ ∈ Ici (0 : ℝ), t₁ ≤ t₂ → u (γ t₁) - u (γ t₂) = dist (γ t₂) (γ t₁)

theorem isNegativeGradientRay_def (u : Y → ℝ) (γ : ℝ → Y) :
    IsNegativeGradientRay u γ = (IsRay γ ∧ ∀ t₁ ∈ Ici (0 : ℝ), ∀ t₂ ∈ Ici (0 : ℝ), t₁ ≤ t₂ →
      u (γ t₁) - u (γ t₂) = dist (γ t₂) (γ t₁)) := rfl

/-- A unit-speed negative gradient ray of `u`. -/
def IsUnitSpeedNegativeGradientRay (u : Y → ℝ) (γ : ℝ → Y) : Prop :=
  IsUnitSpeedRay γ ∧
    ∀ t₁ ∈ Ici (0 : ℝ), ∀ t₂ ∈ Ici (0 : ℝ), t₁ ≤ t₂ → u (γ t₁) - u (γ t₂) = dist (γ t₂) (γ t₁)

theorem isUnitSpeedNegativeGradientRay_def (u : Y → ℝ) (γ : ℝ → Y) :
    IsUnitSpeedNegativeGradientRay u γ = (IsUnitSpeedRay γ ∧ ∀ t₁ ∈ Ici (0 : ℝ),
      ∀ t₂ ∈ Ici (0 : ℝ), t₁ ≤ t₂ → u (γ t₁) - u (γ t₂) = dist (γ t₂) (γ t₁)) := rfl

theorem IsUnitSpeedNegativeGradientRay.isNegativeGradientRay {u : Y → ℝ} {γ : ℝ → Y}
    (h : IsUnitSpeedNegativeGradientRay u γ) : IsNegativeGradientRay u γ :=
  ⟨h.1.1, h.2⟩

theorem IsUnitSpeedNegativeGradientRay.sub_eq {u : Y → ℝ} {γ : ℝ → Y}
    (h : IsUnitSpeedNegativeGradientRay u γ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hle : t₁ ≤ t₂) : u (γ t₁) - u (γ t₂) = t₂ - t₁ := by
  have hiso := Metric.isIsometricRay_iff.1 (isUnitSpeedRay_iff_isIsometricRay.1 h.1)
  rw [h.2 t₁ ht₁ t₂ ht₂ hle, hiso ht₂ ht₁, abs_of_nonneg (sub_nonneg.2 hle)]

/-- Strong metric viscosity solution on `Ω` (Section 1). -/
def IsStrongMetricViscositySolutionOn (u : Y → ℝ) (Ω : Set Y) : Prop :=
  IsMetricViscositySolutionOn u Ω ∧
    ∀ y ∈ Ω, ∃ r > 0, ∃ γ : ℝ → Y,
      γ 0 = y ∧ MapsTo γ (Icc 0 r) Ω ∧ IsNegativeGradientCurveOn u γ (Icc 0 r)

theorem isStrongMetricViscositySolutionOn_def (u : Y → ℝ) (Ω : Set Y) :
    IsStrongMetricViscositySolutionOn u Ω = (IsMetricViscositySolutionOn u Ω ∧
      ∀ y ∈ Ω, ∃ r > 0, ∃ γ : ℝ → Y,
        γ 0 = y ∧ MapsTo γ (Icc 0 r) Ω ∧ IsNegativeGradientCurveOn u γ (Icc 0 r)) := rfl

/-- Strong metric viscosity solution on the entire space `Y`. -/
def IsStrongMetricViscositySolution (u : Y → ℝ) : Prop :=
  IsStrongMetricViscositySolutionOn u Set.univ

theorem isStrongMetricViscositySolution_def (u : Y → ℝ) :
    IsStrongMetricViscositySolution u = IsStrongMetricViscositySolutionOn u Set.univ := rfl

end Curves

/-! ### Slope Partial Order `⪰_δ` -/

section DeltaOrder

variable {Y : Type*}

/-- The slope partial order `x ⪰_δ y` meaning `u(x) - u(y) ≥ δ * d(x, y)` (Section 3). -/
def deltaGe [PseudoMetricSpace Y] (u : Y → ℝ) (δ : ℝ) (x y : Y) : Prop :=
  δ * dist x y ≤ u x - u y

theorem deltaGe_def [PseudoMetricSpace Y] (u : Y → ℝ) (δ : ℝ) (x y : Y) :
    deltaGe u δ x y = (δ * dist x y ≤ u x - u y) := rfl

theorem deltaGe_refl [PseudoMetricSpace Y] (u : Y → ℝ) (δ : ℝ) (x : Y) :
    deltaGe u δ x x := by
  simp [deltaGe]

theorem deltaGe_trans [PseudoMetricSpace Y] {u : Y → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) {x y z : Y}
    (hxy : deltaGe u δ x y) (hyz : deltaGe u δ y z) : deltaGe u δ x z := by
  rw [deltaGe_def] at hxy hyz ⊢
  have htri : δ * dist x z ≤ δ * dist x y + δ * dist y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle x y z) hδ
  linarith

theorem deltaGe_antisymm [MetricSpace Y] {u : Y → ℝ} {δ : ℝ} (hδ : 0 < δ) {x y : Y}
    (hxy : deltaGe u δ x y) (hyx : deltaGe u δ y x) : x = y := by
  rw [deltaGe_def] at hxy hyx
  rw [dist_comm] at hyx
  have h0 : δ * dist x y ≤ 0 := by linarith
  have hdist0 : dist x y = 0 := le_antisymm (nonpos_of_mul_nonpos_right h0 hδ) dist_nonneg
  exact dist_eq_zero.1 hdist0

end DeltaOrder

/-! ### `(CS)` Conditions and Co-rays -/

section CSAndCoray

variable {Y : Type*} [PseudoMetricSpace Y]

/-- The `(CS)` condition (existence of a convergent subsequence on `∂B_σ(y₀)`) (Definition 1.6). -/
def SatisfiesCSCondition (y : ℕ → Y) : Prop :=
  ∃ (σ : ℝ) (y₀ : Y) (μ : ℕ → ℝ → Y),
    0 < σ ∧ Tendsto (fun n ↦ dist y₀ (y n)) atTop atTop ∧
      (∀ n, IsUnitSpeedGeodesic (μ n) y₀ (y n)) ∧
      (∀ᶠ n in atTop, σ ≤ dist y₀ (y n)) ∧
      ∃ (z : Y) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k ↦ μ (φ k) σ) atTop (𝓝 z)

theorem satisfiesCSCondition_def (y : ℕ → Y) :
    SatisfiesCSCondition y = (∃ (σ : ℝ) (y₀ : Y) (μ : ℕ → ℝ → Y),
      0 < σ ∧ Tendsto (fun n ↦ dist y₀ (y n)) atTop atTop ∧
        (∀ n, IsUnitSpeedGeodesic (μ n) y₀ (y n)) ∧
        (∀ᶠ n in atTop, σ ≤ dist y₀ (y n)) ∧
        ∃ (z : Y) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k ↦ μ (φ k) σ) atTop (𝓝 z)) := rfl

/-- Strong (relative compactness) reading of the `(CS)` condition. -/
def SatisfiesRelCompactCSCondition (y : ℕ → Y) : Prop :=
  ∃ (σ : ℝ) (y₀ : Y) (μ : ℕ → ℝ → Y),
    0 < σ ∧ Tendsto (fun n ↦ dist y₀ (y n)) atTop atTop ∧
      (∀ n, IsUnitSpeedGeodesic (μ n) y₀ (y n)) ∧
      (∀ᶠ n in atTop, σ ≤ dist y₀ (y n)) ∧
      IsCompact (closure (Set.range fun n : {n : ℕ // σ ≤ dist y₀ (y n)} ↦ μ n.1 σ))

theorem satisfiesRelCompactCSCondition_def (y : ℕ → Y) :
    SatisfiesRelCompactCSCondition y = (∃ (σ : ℝ) (y₀ : Y) (μ : ℕ → ℝ → Y),
      0 < σ ∧ Tendsto (fun n ↦ dist y₀ (y n)) atTop atTop ∧
        (∀ n, IsUnitSpeedGeodesic (μ n) y₀ (y n)) ∧
        (∀ᶠ n in atTop, σ ≤ dist y₀ (y n)) ∧
        IsCompact (closure (Set.range fun n : {n : ℕ // σ ≤ dist y₀ (y n)} ↦ μ n.1 σ))) := rfl

theorem SatisfiesRelCompactCSCondition.satisfiesCSCondition {y : ℕ → Y}
    (h : SatisfiesRelCompactCSCondition y) : SatisfiesCSCondition y := by
  obtain ⟨σ, y₀, μ, hσ, hdiv, hμ, hge, hcomp⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hge
  let seq : ℕ → Y := fun k ↦ μ (N + k) σ
  have hmem : ∀ k,
      seq k ∈ closure (Set.range fun n : {n : ℕ // σ ≤ dist y₀ (y n)} ↦ μ n.1 σ) :=
    fun k ↦ subset_closure ⟨⟨N + k, hN (N + k) (Nat.le_add_right N k)⟩, rfl⟩
  obtain ⟨z, _, ψ, hψ, hlim⟩ := hcomp.tendsto_subseq hmem
  refine ⟨σ, y₀, μ, hσ, hdiv, hμ, hge, z, fun k ↦ N + ψ k, fun a b hab ↦ ?_, hlim⟩
  exact Nat.add_lt_add_left (hψ hab) N

/-- The `(CS)` condition for a sequence of closed sets `H_n` (Definition 1.7). -/
def SatisfiesClosedSetCSCondition {Z : Type*} [MetricSpace Z] (H : ℕ → Set Z) : Prop :=
  IsInfinityDivergingSets H ∧
    ∀ y : Z, ∃ z : ℕ → Z, (∀ n, z n ∈ H n) ∧
      Tendsto (fun n ↦ Metric.infDist y (H n) - dist y (z n)) atTop (𝓝 0) ∧
      SatisfiesCSCondition z

theorem satisfiesClosedSetCSCondition_def {Z : Type*} [MetricSpace Z] (H : ℕ → Set Z) :
    SatisfiesClosedSetCSCondition H = (IsInfinityDivergingSets H ∧
      ∀ y : Z, ∃ z : ℕ → Z, (∀ n, z n ∈ H n) ∧
        Tendsto (fun n ↦ Metric.infDist y (H n) - dist y (z n)) atTop (𝓝 0) ∧
        SatisfiesCSCondition z) := rfl

/-- Unit-speed co-ray from `y₀` to `{y_n}` (Section 4). -/
def IsUnitSpeedCorayTo (y₀ : Y) (y : ℕ → Y) (γ : ℝ → Y) : Prop :=
  IsUnitSpeedRay γ ∧ γ 0 = y₀ ∧
    ∃ (φ : ℕ → ℕ) (μ : ℕ → ℝ → Y),
      StrictMono φ ∧ Tendsto (fun k ↦ dist y₀ (y (φ k))) atTop atTop ∧
      (∀ k, IsUnitSpeedGeodesic (μ k) y₀ (y (φ k))) ∧
      ∀ t ∈ Ici (0 : ℝ), Tendsto (fun k ↦ μ k t) atTop (𝓝 (γ t))

theorem isUnitSpeedCorayTo_def (y₀ : Y) (y : ℕ → Y) (γ : ℝ → Y) :
    IsUnitSpeedCorayTo y₀ y γ = (IsUnitSpeedRay γ ∧ γ 0 = y₀ ∧
      ∃ (φ : ℕ → ℕ) (μ : ℕ → ℝ → Y),
        StrictMono φ ∧ Tendsto (fun k ↦ dist y₀ (y (φ k))) atTop atTop ∧
        (∀ k, IsUnitSpeedGeodesic (μ k) y₀ (y (φ k))) ∧
        ∀ t ∈ Ici (0 : ℝ), Tendsto (fun k ↦ μ k t) atTop (𝓝 (γ t))) := rfl

/-- General constant-speed co-ray from `y₀` to `{y_n}` (Definition, Section 4). -/
def IsCorayTo (y₀ : Y) (y : ℕ → Y) (γ : ℝ → Y) : Prop :=
  IsRay γ ∧ γ 0 = y₀ ∧
    ∃ (φ : ℕ → ℕ) (μ : ℕ → ℝ → Y),
      StrictMono φ ∧ Tendsto (fun k ↦ dist y₀ (y (φ k))) atTop atTop ∧
      (∀ k, IsUnitSpeedGeodesic (μ k) y₀ (y (φ k))) ∧
      ∀ t ∈ Ici (0 : ℝ), Tendsto (fun k ↦ μ k (t * dist (γ 0) (γ 1))) atTop (𝓝 (γ t))

theorem isCorayTo_def (y₀ : Y) (y : ℕ → Y) (γ : ℝ → Y) :
    IsCorayTo y₀ y γ = (IsRay γ ∧ γ 0 = y₀ ∧
      ∃ (φ : ℕ → ℕ) (μ : ℕ → ℝ → Y),
        StrictMono φ ∧ Tendsto (fun k ↦ dist y₀ (y (φ k))) atTop atTop ∧
        (∀ k, IsUnitSpeedGeodesic (μ k) y₀ (y (φ k))) ∧
        ∀ t ∈ Ici (0 : ℝ), Tendsto (fun k ↦ μ k (t * dist (γ 0) (γ 1))) atTop (𝓝 (γ t))) := rfl

theorem IsUnitSpeedCorayTo.isCorayTo {y₀ : Y} {y : ℕ → Y} {γ : ℝ → Y}
    (h : IsUnitSpeedCorayTo y₀ y γ) : IsCorayTo y₀ y γ := by
  refine ⟨h.1.1, h.2.1, ?_⟩
  obtain ⟨φ, μ, hφ, hdiv, hμ, hlim⟩ := h.2.2
  refine ⟨φ, μ, hφ, hdiv, hμ, fun t ht ↦ ?_⟩
  simpa [h.1.2] using hlim t ht

theorem isCorayTo_iff_exists_unitSpeedCorayTo {y₀ : Y} {y : ℕ → Y} :
    (∃ γ, IsCorayTo y₀ y γ) ↔ ∃ γ, IsUnitSpeedCorayTo y₀ y γ := by
  refine ⟨?_, fun ⟨γ, h⟩ ↦ ⟨γ, h.isCorayTo⟩⟩
  rintro ⟨γ, hray, h0, φ, μ, hφ, hdiv, hμ, hlim⟩
  let c : ℝ := dist (γ 0) (γ 1)
  have hc : 0 < c := (isRay_iff_pos_dist.1 hray).1
  let γ₁ : ℝ → Y := fun t ↦ γ (t / c)
  have hiso : IsUnitSpeedRay γ₁ := isUnitSpeedRay_iff_isIsometricRay.2 <| by
    rw [Metric.isIsometricRay_iff]
    intro s hs t ht
    have hst := (isRay_iff_pos_dist.1 hray).2 (s / c) (div_nonneg hs hc.le)
      (t / c) (div_nonneg ht hc.le)
    change dist (γ (s / c)) (γ (t / c)) = |s - t|
    rw [hst, ← sub_div, abs_div, abs_of_pos hc, div_mul_cancel₀ _ hc.ne']
  refine ⟨γ₁, hiso, by simp [γ₁, h0], φ, μ, hφ, hdiv, hμ, fun t ht ↦ ?_⟩
  have hlim' := hlim (t / c) (div_nonneg ht hc.le)
  rwa [div_mul_cancel₀ _ hc.ne'] at hlim'

end CSAndCoray

end Papers.arxiv_2311_10618
