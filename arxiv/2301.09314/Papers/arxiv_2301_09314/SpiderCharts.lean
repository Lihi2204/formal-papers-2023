module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Khimshiashvili, Dirk Siersma, "Hooke
   and Coulomn Energy of Tripod Spiders", arXiv:2301.09314 (v1),
   https://arxiv.org/abs/2301.09314. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09314.SpiderChartCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Interior, 1-Leg Fold, and Rotated Coordinate Charts (`arXiv:2301.09314v1`)

This module constructs the explicit $C^\infty$ algebraic interior chart (`interiorChart`), 1-leg
fold chart (`foldLeg1Chart`), and cyclic $C_3$ pullback (`rotateChart`) on `SpiderConfiguration`,
together with their ambient $C^\infty$ inverse formulas, Jacobian determinant signs at interior
configurations, and interior-point density in chart targets.

## Main declarations

- `Papers.arxiv_2301_09314.IsInteriorConfig`, `Papers.arxiv_2301_09314.crossSignBool`,
  `Papers.arxiv_2301_09314.orientSign`: interior-configuration predicate and sign characters.
- `Papers.arxiv_2301_09314.rotateChart`: cyclic $C_3$ pullback of a chart.
- `Papers.arxiv_2301_09314.interiorChart`, `Papers.arxiv_2301_09314.foldLeg1Chart`: algebraic
  $C^\infty$ interior and 1-leg fold charts, with source/target/forward equations and ambient
  inverse smoothness, determinant sign, and interior-density theorems.

## Source correspondence

- Section 2.5 (`Spider3Leg_Jan12.tex`, lines 226–265): local smooth manifold charts on the 3-leg
  spider configuration space $\mathcal{C}$ at interior and fold boundary points.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2301_09314

section ChartHelpers

private lemma plane_inner_eq (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_planeBasisVec0 : ‖planeBasisVec0‖ = 1 := by
  have hsq : ‖planeBasisVec0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, plane_inner_eq]; simp
  nlinarith [norm_nonneg planeBasisVec0]

private lemma plane_eq_coord_smul (v : Plane) :
    v = v 0 • planeBasisVec0 + v 1 • planeBasisVec1 := by
  ext i
  fin_cases i <;> simp

private lemma planarCross_eq_proj (u v : Plane) :
    EuclideanGeometry.planarCross u v = proj0CLM u * proj1CLM v - proj1CLM u * proj0CLM v := by
  simp [EuclideanGeometry.planarCross_def]

private lemma continuous_planarCross {α : Type*} [TopologicalSpace α] {f g : α → Plane}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ EuclideanGeometry.planarCross (f x) (g x) := by
  have h : (fun x ↦ EuclideanGeometry.planarCross (f x) (g x)) =
      fun x ↦ proj0CLM (f x) * proj1CLM (g x) - proj1CLM (f x) * proj0CLM (g x) :=
    funext fun x ↦ planarCross_eq_proj (f x) (g x)
  rw [h]
  fun_prop

private lemma continuous_circleArcPoint (A u : Plane) (a : ℝ) :
    Continuous (circleArcPoint A u a) := by
  have h : circleArcPoint A u a =
      fun y : ℝ ↦ A + Real.sqrt (a ^ 2 - y ^ 2) • u + y • EuclideanGeometry.rot90 u :=
    funext fun y ↦ circleArcPoint_def A u a y
  rw [h]
  fun_prop

private lemma continuousOn_circleInter_center {c₁ : Plane} (r₁ r₂ s : ℝ) {X : Plane → Plane}
    {U : Set Plane} (hcX : ContinuousOn X U) (hne : ∀ y ∈ U, c₁ ≠ X y) :
    ContinuousOn (fun z ↦ circleInterSigned c₁ (X z) r₁ r₂ s) U :=
  (continuousOn_circleInterSigned r₁ r₂ s).comp (continuousOn_const.prodMk hcX)
    fun y hy ↦ hne y hy

private lemma contDiffAt_circleInter_center {c₁ : Plane} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (s : ℝ) {X : Plane → Plane} {y : Plane} (hcX : ContDiffAt ℝ ∞ X y)
    (hlo : |r₁ - r₂| < dist (X y) c₁) (hhi : dist (X y) c₁ < r₁ + r₂) :
    ContDiffAt ℝ ∞ (fun z ↦ circleInterSigned c₁ (X z) r₁ r₂ s) y := by
  rw [dist_comm] at hlo hhi
  exact (contDiffAt_circleInterSigned hr₁ hr₂ s hlo hhi).comp y (contDiffAt_const.prodMk hcX)

/-- A configuration `(X, P, Q, R)` is strictly interior when all three leg triangles are
nondegenerate (`planarCross ≠ 0`). -/
def IsInteriorConfig {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) : Prop :=
  EuclideanGeometry.planarCross (c.X - A) (c.P - A) ≠ 0 ∧
  EuclideanGeometry.planarCross (c.X - B) (c.Q - B) ≠ 0 ∧
  EuclideanGeometry.planarCross (c.X - C) (c.R - C) ≠ 0

theorem isInteriorConfig_iff {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    {c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃} :
    IsInteriorConfig c ↔
      EuclideanGeometry.planarCross (c.X - A) (c.P - A) ≠ 0 ∧
      EuclideanGeometry.planarCross (c.X - B) (c.Q - B) ≠ 0 ∧
      EuclideanGeometry.planarCross (c.X - C) (c.R - C) ≠ 0 := by
  rfl

theorem isInteriorConfig_rotateConfig {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    {c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃} :
    IsInteriorConfig (rotateConfig c) ↔ IsInteriorConfig c := by
  simp only [IsInteriorConfig, rotateConfig_X, rotateConfig_P, rotateConfig_Q, rotateConfig_R]
  tauto

/-- Canonical `Bool` sign indicator of `x : ℝ`: `true` when `x < 0` (`-1`), `false` when
`0 ≤ x` (`+1`). -/
noncomputable def crossSignBool (x : ℝ) : Bool := by
  classical
  exact decide (x < 0)

theorem crossSignBool_eq_of_pos {s : Bool} {x : ℝ} (h : 0 < signBool s * x) :
    crossSignBool x = s := by
  classical
  cases s <;> by_cases hx : x < 0 <;> simp_all [crossSignBool]
  linarith

/-- Product of the three leg-triangle orientation signs on `SpiderConfiguration`. -/
noncomputable def orientSign {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) : ℝ :=
  signBool (crossSignBool (EuclideanGeometry.planarCross (c.X - A) (c.P - A))) *
  signBool (crossSignBool (EuclideanGeometry.planarCross (c.X - B) (c.Q - B))) *
  signBool (crossSignBool (EuclideanGeometry.planarCross (c.X - C) (c.R - C)))

theorem orientSign_def {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    orientSign c =
      signBool (crossSignBool (EuclideanGeometry.planarCross (c.X - A) (c.P - A))) *
      signBool (crossSignBool (EuclideanGeometry.planarCross (c.X - B) (c.Q - B))) *
      signBool (crossSignBool (EuclideanGeometry.planarCross (c.X - C) (c.R - C))) := by rfl

theorem orientSign_rotateConfig {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    orientSign (rotateConfig c) = orientSign c := by
  simp only [orientSign, rotateConfig_X, rotateConfig_P, rotateConfig_Q, rotateConfig_R]
  ring

theorem mul_crossSignBool_pos {x : ℝ} (hx : x ≠ 0) :
    0 < signBool (crossSignBool x) * x := by
  classical
  by_cases h : x < 0
  · simp [crossSignBool, h]
  · have hpos : 0 < x := lt_of_le_of_ne (not_lt.mp h) hx.symm
    simp [crossSignBool, h, hpos]

end ChartHelpers

section RotateChart

/-- Triple cyclic leg rotation returns the original spider configuration. -/
@[simp]
theorem rotateConfig_cube {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    rotateConfig (rotateConfig (rotateConfig c)) = c := by
  cases c; ext <;> simp

/-- Cyclic $C_3$ leg-rotation pull-back of a chart on `SpiderConfiguration`. -/
def rotateChart {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (e : OpenPartialHomeomorph (SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁) Plane) :
    OpenPartialHomeomorph (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) Plane where
  toFun c := e (rotateConfig c)
  invFun y := rotateConfig (rotateConfig (e.symm y))
  source := rotateConfig ⁻¹' e.source
  target := e.target
  map_source' _ hc := e.map_source hc
  map_target' y hy := by
    change rotateConfig (rotateConfig (rotateConfig (e.symm y))) ∈ e.source
    rw [rotateConfig_cube]
    exact e.map_target hy
  left_inv' c hc := by
    show rotateConfig (rotateConfig (e.symm (e (rotateConfig c)))) = c
    rw [e.left_inv hc, rotateConfig_cube]
  right_inv' y hy := by
    show e (rotateConfig (rotateConfig (rotateConfig (e.symm y)))) = y
    rw [rotateConfig_cube]
    exact e.right_inv hy
  open_source := e.open_source.preimage continuous_rotateConfig
  open_target := e.open_target
  continuousOn_toFun := e.continuousOn.comp continuous_rotateConfig.continuousOn fun _ hc ↦ hc
  continuousOn_invFun :=
    (continuous_rotateConfig.comp continuous_rotateConfig).comp_continuousOn e.continuousOn_symm

@[simp]
theorem rotateChart_source {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (e : OpenPartialHomeomorph (SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁) Plane) :
    (rotateChart e).source = rotateConfig ⁻¹' e.source := by
  rfl

@[simp]
theorem rotateChart_target {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (e : OpenPartialHomeomorph (SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁) Plane) :
    (rotateChart e).target = e.target := by
  rfl

@[simp]
theorem rotateChart_apply {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (e : OpenPartialHomeomorph (SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁) Plane)
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    rotateChart e c = e (rotateConfig c) := by rfl

@[simp]
theorem rotateChart_symm_apply {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (e : OpenPartialHomeomorph (SpiderConfiguration B C A a₂ b₂ a₃ b₃ a₁ b₁) Plane)
    (y : Plane) :
    (rotateChart e).symm y = rotateConfig (rotateConfig (e.symm y)) := by
  rfl

end RotateChart

section InteriorCharts

/-- Ambient 4-tuple inverse of `interiorChart`. -/
noncomputable def interiorAmb (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (s₁ s₂ s₃ : Bool) (y : Plane) : Plane × Plane × Plane × Plane :=
  let X := orientReflect (xor s₁ (xor s₂ s₃)) y
  (X, circleInterSigned A X a₁ b₁ (signBool s₁),
    circleInterSigned B X a₂ b₂ (signBool s₂),
    circleInterSigned C X a₃ b₃ (signBool s₃))

theorem interiorAmb_def (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (s₁ s₂ s₃ : Bool) (y : Plane) :
    interiorAmb A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃ y =
      let X := orientReflect (xor s₁ (xor s₂ s₃)) y
      (X, circleInterSigned A X a₁ b₁ (signBool s₁),
        circleInterSigned B X a₂ b₂ (signBool s₂),
        circleInterSigned C X a₃ b₃ (signBool s₃)) := by
  rfl

/-- Target coordinate domain of `interiorChart`. -/
def interiorTarget (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (s₁ s₂ s₃ : Bool) : Set Plane :=
  { y | let X := orientReflect (xor s₁ (xor s₂ s₃)) y
        |a₁ - b₁| < dist X A ∧ dist X A < a₁ + b₁ ∧
        |a₂ - b₂| < dist X B ∧ dist X B < a₂ + b₂ ∧
        |a₃ - b₃| < dist X C ∧ dist X C < a₃ + b₃ }

/-- Explicit inverse map of `interiorChart`. -/
noncomputable def interiorChartInv (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] (y : Plane) :
    SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ := by
  classical
  exact if hy : y ∈ interiorTarget A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃ then
    let X := orientReflect (xor s₁ (xor s₂ s₃)) y
    have h1l := hy.1; have h1h := hy.2.1; have h2l := hy.2.2.1; have h2h := hy.2.2.2.1
    have h3l := hy.2.2.2.2.1; have h3h := hy.2.2.2.2.2
    have hA := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (dist_comm _ A ▸ h1l))
    have hB := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (dist_comm _ B ▸ h2l))
    have hC := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (dist_comm _ C ▸ h3l))
    ⟨X, circleInterSigned A X a₁ b₁ (signBool s₁),
      circleInterSigned B X a₂ b₂ (signBool s₂),
      circleInterSigned C X a₃ b₃ (signBool s₃),
      dist_circleInterSigned_left hA ha₁ hb₁ (dist_comm _ A ▸ h1l).le (dist_comm _ A ▸ h1h).le,
      by rw [dist_comm]
         exact dist_circleInterSigned_right hA ha₁ hb₁
           (dist_comm _ A ▸ h1l).le (dist_comm _ A ▸ h1h).le,
      dist_circleInterSigned_left hB ha₂ hb₂ (dist_comm _ B ▸ h2l).le (dist_comm _ B ▸ h2h).le,
      by rw [dist_comm]
         exact dist_circleInterSigned_right hB ha₂ hb₂
           (dist_comm _ B ▸ h2l).le (dist_comm _ B ▸ h2h).le,
      dist_circleInterSigned_left hC ha₃ hb₃ (dist_comm _ C ▸ h3l).le (dist_comm _ C ▸ h3h).le,
      by rw [dist_comm]
         exact dist_circleInterSigned_right hC ha₃ hb₃
           (dist_comm _ C ▸ h3l).le (dist_comm _ C ▸ h3h).le⟩
  else Classical.arbitrary _

theorem interiorChartInv_toProd_of_mem (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ interiorTarget A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃) :
    (interiorChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ y).toProd =
      interiorAmb A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃ y := by
  simp only [interiorChartInv, dite_eq_left hy, SpiderConfiguration.toProd_def, interiorAmb_def]

theorem interiorChartInv_X_of_mem (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ interiorTarget A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃) :
    (interiorChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ y).X =
      orientReflect (xor s₁ (xor s₂ s₃)) y := by
  simp only [interiorChartInv, dite_eq_left hy]

theorem interiorChartInv_P_of_mem (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ interiorTarget A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃) :
    (interiorChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ y).P =
      circleInterSigned A (orientReflect (xor s₁ (xor s₂ s₃)) y) a₁ b₁ (signBool s₁) := by
  simp only [interiorChartInv, dite_eq_left hy]

theorem interiorChartInv_Q_of_mem (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ interiorTarget A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃) :
    (interiorChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ y).Q =
      circleInterSigned B (orientReflect (xor s₁ (xor s₂ s₃)) y) a₂ b₂ (signBool s₂) := by
  simp only [interiorChartInv, dite_eq_left hy]

theorem interiorChartInv_R_of_mem (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ interiorTarget A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃) :
    (interiorChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ y).R =
      circleInterSigned C (orientReflect (xor s₁ (xor s₂ s₃)) y) a₃ b₃ (signBool s₃) := by
  simp only [interiorChartInv, dite_eq_left hy]

/-- Algebraic $C^\infty$ interior chart around a configuration with leg signs `s₁, s₂, s₃`. -/
noncomputable def interiorChart (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    OpenPartialHomeomorph (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) Plane :=
  let flip := xor s₁ (xor s₂ s₃)
  let amb := interiorAmb A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃
  let target := interiorTarget A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃
  let source : Set (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
    { c | 0 < signBool s₁ * EuclideanGeometry.planarCross (c.X - A) (c.P - A) ∧
          0 < signBool s₂ * EuclideanGeometry.planarCross (c.X - B) (c.Q - B) ∧
          0 < signBool s₃ * EuclideanGeometry.planarCross (c.X - C) (c.R - C) }
  have hXcont : Continuous (fun y ↦ orientReflect flip y) := by
    rw [show (fun y ↦ orientReflect flip y) = orientReflectCLM flip from
      funext fun y ↦ (orientReflectCLM_apply flip y).symm]
    exact (orientReflectCLM flip).continuous
  have hX : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦ c.X) := by
    simp only [← spiderProj_def]
    exact continuous_spiderProj
  have htarget : IsOpen target := by
    have h1 : IsOpen { y : Plane |
        |a₁ - b₁| < dist (orientReflect flip y) A ∧ dist (orientReflect flip y) A < a₁ + b₁ } :=
      (isOpen_lt continuous_const (hXcont.dist continuous_const)).inter
        (isOpen_lt (hXcont.dist continuous_const) continuous_const)
    have h2 : IsOpen { y : Plane |
        |a₂ - b₂| < dist (orientReflect flip y) B ∧ dist (orientReflect flip y) B < a₂ + b₂ } :=
      (isOpen_lt continuous_const (hXcont.dist continuous_const)).inter
        (isOpen_lt (hXcont.dist continuous_const) continuous_const)
    have h3 : IsOpen { y : Plane |
        |a₃ - b₃| < dist (orientReflect flip y) C ∧ dist (orientReflect flip y) C < a₃ + b₃ } :=
      (isOpen_lt continuous_const (hXcont.dist continuous_const)).inter
        (isOpen_lt (hXcont.dist continuous_const) continuous_const)
    simpa only [target, interiorTarget, Set.ofPred_and, Set.inter_assoc] using
      h1.inter (h2.inter h3)
  have hsource : IsOpen source := by
    have hc1 : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦
        EuclideanGeometry.planarCross (c.X - A) (c.P - A)) :=
      continuous_planarCross (hX.sub continuous_const) (continuous_spiderP.sub continuous_const)
    have hc2 : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦
        EuclideanGeometry.planarCross (c.X - B) (c.Q - B)) :=
      continuous_planarCross (hX.sub continuous_const) (continuous_spiderQ.sub continuous_const)
    have hc3 : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦
        EuclideanGeometry.planarCross (c.X - C) (c.R - C)) :=
      continuous_planarCross (hX.sub continuous_const) (continuous_spiderR.sub continuous_const)
    have h1 : IsOpen { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ |
        0 < signBool s₁ * EuclideanGeometry.planarCross (c.X - A) (c.P - A) } :=
      isOpen_lt continuous_const (continuous_const.mul hc1)
    have h2 : IsOpen { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ |
        0 < signBool s₂ * EuclideanGeometry.planarCross (c.X - B) (c.Q - B) } :=
      isOpen_lt continuous_const (continuous_const.mul hc2)
    have h3 : IsOpen { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ |
        0 < signBool s₃ * EuclideanGeometry.planarCross (c.X - C) (c.R - C) } :=
      isOpen_lt continuous_const (continuous_const.mul hc3)
    have heq : source =
        { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ |
          0 < signBool s₁ * EuclideanGeometry.planarCross (c.X - A) (c.P - A) } ∩
        ({ c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ |
          0 < signBool s₂ * EuclideanGeometry.planarCross (c.X - B) (c.Q - B) } ∩
        { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ |
          0 < signBool s₃ * EuclideanGeometry.planarCross (c.X - C) (c.R - C) }) := by
      ext c; simp [source, Set.mem_inter_iff]
    rw [heq]
    exact h1.inter (h2.inter h3)
  have hamb_cont : ContinuousOn amb target :=
    hXcont.continuousOn.prodMk
      ((continuousOn_circleInter_center a₁ b₁ _ hXcont.continuousOn fun y hy ↦
        dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (dist_comm _ A ▸ hy.1))).prodMk
      ((continuousOn_circleInter_center a₂ b₂ _ hXcont.continuousOn fun y hy ↦
        dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (dist_comm _ B ▸ hy.2.2.1))).prodMk
      (continuousOn_circleInter_center a₃ b₃ _ hXcont.continuousOn fun y hy ↦
        dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (dist_comm _ C ▸ hy.2.2.2.2.1)))))
  have hmap : ∀ c ∈ source, orientReflect flip c.X ∈ target := by
    rintro c ⟨hc1, hc2, hc3⟩
    have h1 := annulus_strict_of_planarCross_ne_zero c.dist_P_A c.dist_X_P fun hz ↦ by
      rw [hz, mul_zero] at hc1; exact lt_irrefl 0 hc1
    have h2 := annulus_strict_of_planarCross_ne_zero c.dist_Q_B c.dist_X_Q fun hz ↦ by
      rw [hz, mul_zero] at hc2; exact lt_irrefl 0 hc2
    have h3 := annulus_strict_of_planarCross_ne_zero c.dist_R_C c.dist_X_R fun hz ↦ by
      rw [hz, mul_zero] at hc3; exact lt_irrefl 0 hc3
    dsimp only [flip]
    simp only [target, interiorTarget, Set.mem_ofPred_eq, orientReflect_orientReflect]
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  { toFun := fun c ↦ orientReflect flip c.X
    invFun := interiorChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃
    source := source
    target := target
    map_source' := hmap
    map_target' := by
      intro y hy
      have hy' := hy
      simp only [target, interiorTarget, Set.mem_ofPred_eq] at hy'
      rcases hy' with ⟨h1l, h1h, h2l, h2h, h3l, h3h⟩
      rw [dist_comm _ A] at h1l h1h; rw [dist_comm _ B] at h2l h2h; rw [dist_comm _ C] at h3l h3h
      simp only [source, Set.mem_ofPred_eq,
        interiorChartInv_X_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy,
        interiorChartInv_P_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy,
        interiorChartInv_Q_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy,
        interiorChartInv_R_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy]
      exact ⟨planarCross_circleInterSigned_pos_of_strict (signBool_ne_zero s₁) ha₁ hb₁ h1l h1h,
        planarCross_circleInterSigned_pos_of_strict (signBool_ne_zero s₂) ha₂ hb₂ h2l h2h,
        planarCross_circleInterSigned_pos_of_strict (signBool_ne_zero s₃) ha₃ hb₃ h3l h3h⟩
    left_inv' := by
      intro c hc
      have hy := hmap c hc
      have hy' := hy
      dsimp only [flip] at hy' ⊢
      simp only [target, interiorTarget, Set.mem_ofPred_eq, orientReflect_orientReflect] at hy'
      have hA : A ≠ c.X := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (dist_comm c.X A ▸ hy'.1))
      have hB : B ≠ c.X :=
        dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (dist_comm c.X B ▸ hy'.2.2.1))
      have hC : C ≠ c.X :=
        dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (dist_comm c.X C ▸ hy'.2.2.2.2.1))
      refine SpiderConfiguration.ext ?_ ?_ ?_ ?_
      · rw [interiorChartInv_X_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy,
          orientReflect_orientReflect]
      · rw [interiorChartInv_P_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy,
          orientReflect_orientReflect]
        exact (eq_circleInterSigned_of_dist_eq hA c.dist_P_A
          (dist_comm c.P c.X ▸ c.dist_X_P) hc.1).symm
      · rw [interiorChartInv_Q_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy,
          orientReflect_orientReflect]
        exact (eq_circleInterSigned_of_dist_eq hB c.dist_Q_B
          (dist_comm c.Q c.X ▸ c.dist_X_Q) hc.2.1).symm
      · rw [interiorChartInv_R_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy,
          orientReflect_orientReflect]
        exact (eq_circleInterSigned_of_dist_eq hC c.dist_R_C
          (dist_comm c.R c.X ▸ c.dist_X_R) hc.2.2).symm
    right_inv' := by
      intro y hy
      rw [interiorChartInv_X_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy]
      dsimp only [flip]
      rw [orientReflect_orientReflect]
    open_source := hsource
    open_target := htarget
    continuousOn_toFun := (hXcont.comp hX).continuousOn
    continuousOn_invFun := by
      rw [SpiderConfiguration.isInducing_toProd.continuousOn_iff]
      refine hamb_cont.congr fun y hy ↦ ?_
      exact interiorChartInv_toProd_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy }

@[simp]
theorem interiorChart_source (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    (interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃).source =
      { c | 0 < signBool s₁ * EuclideanGeometry.planarCross (c.X - A) (c.P - A) ∧
            0 < signBool s₂ * EuclideanGeometry.planarCross (c.X - B) (c.Q - B) ∧
            0 < signBool s₃ * EuclideanGeometry.planarCross (c.X - C) (c.R - C) } := by
  rfl

@[simp]
theorem interiorChart_target (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    (interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃).target =
      { y | let flip := xor s₁ (xor s₂ s₃)
            |a₁ - b₁| < dist (orientReflect flip y) A ∧
            dist (orientReflect flip y) A < a₁ + b₁ ∧
            |a₂ - b₂| < dist (orientReflect flip y) B ∧
            dist (orientReflect flip y) B < a₂ + b₂ ∧
            |a₃ - b₃| < dist (orientReflect flip y) C ∧
            dist (orientReflect flip y) C < a₃ + b₃ } := by
  rfl

@[simp]
theorem interiorChart_apply (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ c =
      orientReflect (xor s₁ (xor s₂ s₃)) c.X := by rfl

theorem interiorChart_symm_toProd (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ (interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃).target) :
    ((interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃).symm y).toProd =
      interiorAmb A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃ y := by
  exact interiorChartInv_toProd_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy

theorem interiorChart_symm_X (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ (interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃).target) :
    ((interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃).symm y).X =
      orientReflect (xor s₁ (xor s₂ s₃)) y := by
  simpa [SpiderConfiguration.toProd_def, interiorAmb_def] using
    congrArg Prod.fst (interiorChart_symm_toProd A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ hy)

theorem interiorChart_contDiff_fwd (s₁ s₂ s₃ : Bool) :
    ContDiff ℝ ∞ (fun p : Plane × Plane × Plane × Plane ↦
      orientReflectCLM (xor s₁ (xor s₂ s₃)) p.1) :=
  (orientReflectCLM (xor s₁ (xor s₂ s₃))).contDiff.comp contDiff_fst

theorem interiorChart_eq_fwd (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃ c =
      orientReflectCLM (xor s₁ (xor s₂ s₃)) c.toProd.1 := by
  simp [SpiderConfiguration.toProd_def]

theorem interiorChart_contDiffOn_amb (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    ContDiffOn ℝ ∞ (interiorAmb A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃)
      (interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃).target := by
  intro y hy
  simp only [interiorChart_target, Set.mem_ofPred_eq] at hy
  have hcX : ContDiffAt ℝ ∞ (fun z ↦ orientReflect (xor s₁ (xor s₂ s₃)) z) y :=
    (contDiff_orientReflect _).contDiffAt
  have hfun : interiorAmb A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃ =
      fun z ↦ (orientReflect (xor s₁ (xor s₂ s₃)) z,
        circleInterSigned A (orientReflect (xor s₁ (xor s₂ s₃)) z) a₁ b₁ (signBool s₁),
        circleInterSigned B (orientReflect (xor s₁ (xor s₂ s₃)) z) a₂ b₂ (signBool s₂),
        circleInterSigned C (orientReflect (xor s₁ (xor s₂ s₃)) z) a₃ b₃ (signBool s₃)) :=
    funext fun z ↦ interiorAmb_def A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃ z
  rw [hfun]
  rcases hy with ⟨h1l, h1h, h2l, h2h, h3l, h3h⟩
  exact (hcX.prodMk ((contDiffAt_circleInter_center ha₁ hb₁ _ hcX h1l h1h).prodMk
    ((contDiffAt_circleInter_center ha₂ hb₂ _ hcX h2l h2h).prodMk
      (contDiffAt_circleInter_center ha₃ hb₃ _ hcX h3l h3h)))).contDiffWithinAt

theorem interiorChart_det_pos (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ (interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃).target) :
    0 < orientSign ((interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃).symm y) *
      LinearMap.det (fderiv ℝ
        (fun z ↦ (interiorAmb A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃ z).1) y :
          Plane →ₗ[ℝ] Plane) := by
  have hm := (interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃).map_target hy
  simp only [interiorChart_source, Set.mem_ofPred_eq] at hm
  have hos :
      orientSign ((interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃).symm y) =
        signBool (xor s₁ (xor s₂ s₃)) := by
    simp only [orientSign, crossSignBool_eq_of_pos hm.1, crossSignBool_eq_of_pos hm.2.1,
      crossSignBool_eq_of_pos hm.2.2, signBool_xor, mul_assoc]
  have hf : (fun z ↦ (interiorAmb A B C a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ s₃ z).1) =
      orientReflectCLM (xor s₁ (xor s₂ s₃)) :=
    funext fun z ↦ by simp [interiorAmb_def]
  rw [hos, hf, (orientReflectCLM (xor s₁ (xor s₂ s₃))).fderiv, det_orientReflectCLM, ← sq,
    signBool_sq]
  norm_num

theorem interiorChart_dense_interior (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (s₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ (interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃).target)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ y' ∈ (interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃).target ∩ Metric.ball y δ,
      IsInteriorConfig ((interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃).symm y') := by
  refine ⟨y, ⟨hy, Metric.mem_ball_self hδ⟩, ?_⟩
  have hm := (interiorChart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ s₁ s₂ s₃).map_target hy
  simp only [interiorChart_source, Set.mem_ofPred_eq] at hm
  exact ⟨fun hz ↦ by have h := hm.1; rw [hz, mul_zero] at h; exact lt_irrefl 0 h,
    fun hz ↦ by have h := hm.2.1; rw [hz, mul_zero] at h; exact lt_irrefl 0 h,
    fun hz ↦ by have h := hm.2.2; rw [hz, mul_zero] at h; exact lt_irrefl 0 h⟩

end InteriorCharts

section FoldCharts

private lemma fold_dense_cross_ne_zero (A u₁ : Plane) {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (hu₁ : ‖u₁‖ = 1) (ε₁ flip : Bool) (y : Plane) {δ : ℝ} (hδ : 0 < δ)
    (hy : ∀ t ∈ ({0, δ / 2, δ / 3} : Set ℝ), |y 0 + t| < a₁ ∧ |orientReflect flip y 1| < b₁) :
    ∃ t ∈ ({0, δ / 2, δ / 3} : Set ℝ),
      EuclideanGeometry.planarCross
        (foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ flip (y + t • planeBasisVec0) - A)
        (foldP A u₁ a₁ flip (y + t • planeBasisVec0) - A) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsq : ∀ t ∈ ({0, δ / 2, δ / 3} : Set ℝ),
      (b₁ * (y 0 + t)) ^ 2 = a₁ ^ 2 * (orientReflect flip y 1) ^ 2 := by
    intro t ht
    have hcr0 := hall t ht
    obtain ⟨hzt0, hzt1⟩ := hy t ht
    set y' := y + t • planeBasisVec0
    set z₀ := orientReflect flip y' 0
    set z₁ := orientReflect flip y' 1
    set s₁ := Real.sqrt (a₁ ^ 2 - z₀ ^ 2)
    set s₂ := Real.sqrt (b₁ ^ 2 - z₁ ^ 2)
    have hz₀ : z₀ = y 0 + t := by simp [z₀, y']
    have hz₁ : z₁ = orientReflect flip y 1 := by simp [z₁, y']
    have hPA : foldP A u₁ a₁ flip y' - A = s₁ • u₁ + z₀ • EuclideanGeometry.rot90 u₁ := by
      simp [foldP_def, circleArcPoint_def, s₁, z₀, add_assoc]
    have hXP : foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ flip y' - foldP A u₁ a₁ flip y' =
        signBool ε₁ • (s₂ • u₁ + z₁ • EuclideanGeometry.rot90 u₁) := by
      simp only [foldProj_def, foldP_def, circleArcPoint_def, s₂, z₁,
        EuclideanGeometry.rot90_smul]
      module
    have hcr : EuclideanGeometry.planarCross
        (foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ flip y' - A) (foldP A u₁ a₁ flip y' - A) =
        signBool ε₁ * (s₂ * z₀ - s₁ * z₁) := by
      rw [show foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ flip y' - A =
          (foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ flip y' - foldP A u₁ a₁ flip y') +
            (foldP A u₁ a₁ flip y' - A) by abel,
        EuclideanGeometry.planarCross_add_left, EuclideanGeometry.planarCross_self, add_zero,
        hXP, hPA]
      simp only [EuclideanGeometry.planarCross_add_left, EuclideanGeometry.planarCross_add_right,
        EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_right,
        EuclideanGeometry.planarCross_self, EuclideanGeometry.planarCross_self_rot90, hu₁, one_pow,
        EuclideanGeometry.planarCross_antisymm (EuclideanGeometry.rot90 u₁) u₁]
      ring
    rw [hcr] at hcr0
    have hs_eq : s₂ * z₀ = s₁ * z₁ := sub_eq_zero.mp ((mul_eq_zero.mp hcr0).resolve_left
      (signBool_ne_zero ε₁))
    have h1n : 0 ≤ a₁ ^ 2 - z₀ ^ 2 := by
      rw [hz₀]; have : (y 0 + t) ^ 2 ≤ a₁ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (y 0 + t)]
      linarith
    have h2n : 0 ≤ b₁ ^ 2 - z₁ ^ 2 := by
      rw [hz₁]
      have : orientReflect flip y 1 ^ 2 ≤ b₁ ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (orientReflect flip y 1)]
      linarith
    have hsq' : s₂ ^ 2 * z₀ ^ 2 = s₁ ^ 2 * z₁ ^ 2 := by
      linear_combination (s₂ * z₀ + s₁ * z₁) * hs_eq
    rw [Real.sq_sqrt h1n, Real.sq_sqrt h2n, hz₀, hz₁] at hsq'
    linarith
  have hx1 := hsq 0 (by simp)
  have hx2 := hsq (δ / 2) (by simp)
  have hx3 := hsq (δ / 3) (by simp)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx1.trans hx2.symm) with h | h
  · have : δ = 0 := by nlinarith
    linarith
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx1.trans hx3.symm) with h' | h' <;>
    · have : δ = 0 := by nlinarith
      linarith

private lemma coord0_basis_combo (x y : ℝ) :
    (x • planeBasisVec0 + y • planeBasisVec1) 0 = x := by
  simp

private lemma coord1_basis_combo (x y : ℝ) :
    (x • planeBasisVec0 + y • planeBasisVec1) 1 = y := by
  simp

/-- Ambient 4-tuple inverse of `foldLeg1Chart`. -/
noncomputable def foldAmb (A B C u₁ : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (ε₁ s₂ s₃ : Bool) (y : Plane) : Plane × Plane × Plane × Plane :=
  let flip := !(xor s₂ s₃)
  let P := foldP A u₁ a₁ flip y
  let X := foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ flip y
  (X, P, circleInterSigned B X a₂ b₂ (signBool s₂), circleInterSigned C X a₃ b₃ (signBool s₃))

theorem foldAmb_def (A B C u₁ : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (ε₁ s₂ s₃ : Bool) (y : Plane) :
    foldAmb A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃ y =
      let flip := !(xor s₂ s₃)
      let P := foldP A u₁ a₁ flip y
      let X := foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ flip y
      (X, P, circleInterSigned B X a₂ b₂ (signBool s₂),
        circleInterSigned C X a₃ b₃ (signBool s₃)) := by
  rfl

/-- Target coordinate domain of `foldLeg1Chart`. -/
noncomputable def foldTarget (A B C u₁ : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (ε₁ s₂ s₃ : Bool) : Set Plane :=
  let flip := !(xor s₂ s₃)
  { y | |orientReflect flip y 0| < a₁ ∧ |orientReflect flip y 1| < b₁ ∧
        |a₂ - b₂| < dist (foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ flip y) B ∧
        dist (foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ flip y) B < a₂ + b₂ ∧
        |a₃ - b₃| < dist (foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ flip y) C ∧
        dist (foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ flip y) C < a₃ + b₃ }

/-- Source domain of `foldLeg1Chart`. -/
def foldSource (A B C u₁ : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (ε₁ s₂ s₃ : Bool) : Set (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
  { c | 0 < ⟪c.P - A, u₁⟫ ∧ 0 < ⟪c.X - c.P, signBool ε₁ • u₁⟫ ∧
        0 < signBool s₂ * EuclideanGeometry.planarCross (c.X - B) (c.Q - B) ∧
        0 < signBool s₃ * EuclideanGeometry.planarCross (c.X - C) (c.R - C) }

theorem foldAmb_mem (A B C u₁ : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool) {y : Plane}
    (hy : y ∈ foldTarget A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃) :
    let flip := !(xor s₂ s₃)
    let P := foldP A u₁ a₁ flip y
    let X := foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ flip y
    dist P A = a₁ ∧ dist X P = b₁ ∧
    dist (circleInterSigned B X a₂ b₂ (signBool s₂)) B = a₂ ∧
    dist X (circleInterSigned B X a₂ b₂ (signBool s₂)) = b₂ ∧
    dist (circleInterSigned C X a₃ b₃ (signBool s₃)) C = a₃ ∧
    dist X (circleInterSigned C X a₃ b₃ (signBool s₃)) = b₃ := by
  simp only [foldTarget, Set.mem_ofPred_eq] at hy
  rcases hy with ⟨hy0, hy1, h2l, h2h, h3l, h3h⟩
  rw [dist_comm _ B] at h2l h2h; rw [dist_comm _ C] at h3l h3h
  have hB := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h2l)
  have hC := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h3l)
  have hu₂ : ‖signBool ε₁ • u₁‖ = 1 := by
    have hsb : |signBool ε₁| = 1 := by cases ε₁ <;> norm_num
    rw [norm_smul, Real.norm_eq_abs, hsb, hu₁, mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [foldP_def] using dist_circleArcPoint hu₁ ha₁ hy0.le
  · simpa only [foldProj_def] using dist_circleArcPoint hu₂ hb₁ hy1.le
  · exact dist_circleInterSigned_left hB ha₂ hb₂ h2l.le h2h.le
  · rw [dist_comm]; exact dist_circleInterSigned_right hB ha₂ hb₂ h2l.le h2h.le
  · exact dist_circleInterSigned_left hC ha₃ hb₃ h3l.le h3h.le
  · rw [dist_comm]; exact dist_circleInterSigned_right hC ha₃ hb₃ h3l.le h3h.le

/-- Explicit inverse map of `foldLeg1Chart`. -/
noncomputable def foldLeg1ChartInv (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] (y : Plane) :
    SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ := by
  classical
  exact if hy : y ∈ foldTarget A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃ then
    let flip := !(xor s₂ s₃)
    let P := foldP A u₁ a₁ flip y
    let X := foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ flip y
    have h := foldAmb_mem A B C u₁ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ hu₁ ε₁ s₂ s₃ hy
    ⟨X, P, circleInterSigned B X a₂ b₂ (signBool s₂),
      circleInterSigned C X a₃ b₃ (signBool s₃),
      h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  else Classical.arbitrary _

theorem foldLeg1ChartInv_toProd_of_mem (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ foldTarget A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃) :
    (foldLeg1ChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ y).toProd =
      foldAmb A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃ y := by
  simp only [foldLeg1ChartInv, dite_eq_left hy, SpiderConfiguration.toProd_def, foldAmb_def]

theorem foldLeg1ChartInv_X_of_mem (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ foldTarget A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃) :
    (foldLeg1ChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ y).X =
      foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ (!(xor s₂ s₃)) y := by
  simp only [foldLeg1ChartInv, dite_eq_left hy]

theorem foldLeg1ChartInv_P_of_mem (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ foldTarget A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃) :
    (foldLeg1ChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ y).P =
      foldP A u₁ a₁ (!(xor s₂ s₃)) y := by
  simp only [foldLeg1ChartInv, dite_eq_left hy]

theorem foldLeg1ChartInv_Q_of_mem (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ foldTarget A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃) :
    (foldLeg1ChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ y).Q =
      circleInterSigned B (foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ (!(xor s₂ s₃)) y)
        a₂ b₂ (signBool s₂) := by
  simp only [foldLeg1ChartInv, dite_eq_left hy]

theorem foldLeg1ChartInv_R_of_mem (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ foldTarget A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃) :
    (foldLeg1ChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ y).R =
      circleInterSigned C (foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ (!(xor s₂ s₃)) y)
        a₃ b₃ (signBool s₃) := by
  simp only [foldLeg1ChartInv, dite_eq_left hy]

/-- Algebraic $C^\infty$ 1-leg fold chart around a configuration on the leg-1 boundary circle. -/
noncomputable def foldLeg1Chart (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    OpenPartialHomeomorph (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) Plane :=
  let flip := !(xor s₂ s₃)
  let u₂ := signBool ε₁ • u₁
  let amb := foldAmb A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃
  let target := foldTarget A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃
  let source := foldSource A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃
  have hu₂ : ‖u₂‖ = 1 := by
    have hsb : |signBool ε₁| = 1 := by cases ε₁ <;> norm_num
    rw [norm_smul, Real.norm_eq_abs, hsb, hu₁, mul_one]
  have hX : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦ c.X) := by
    simp only [← spiderProj_def]
    exact continuous_spiderProj
  have hXcont : Continuous (foldProj A u₁ u₂ a₁ b₁ flip) := by
    have heq : foldProj A u₁ u₂ a₁ b₁ flip =
        (circleArcPoint A u₁ a₁ ∘ (proj0CLM.comp (orientReflectCLM flip))) +
        (circleArcPoint 0 u₂ b₁ ∘ (proj1CLM.comp (orientReflectCLM flip))) :=
      funext fun y ↦ by simp [foldProj_eq_add]
    rw [heq]
    exact ((continuous_circleArcPoint A u₁ a₁).comp
      (proj0CLM.comp (orientReflectCLM flip)).continuous).add
      ((continuous_circleArcPoint 0 u₂ b₁).comp
        (proj1CLM.comp (orientReflectCLM flip)).continuous)
  have hPcont : Continuous (foldP A u₁ a₁ flip) := by
    have heq : foldP A u₁ a₁ flip =
        circleArcPoint A u₁ a₁ ∘ (proj0CLM.comp (orientReflectCLM flip)) :=
      funext fun y ↦ by simp [foldP_def]
    rw [heq]
    exact (continuous_circleArcPoint A u₁ a₁).comp
      (proj0CLM.comp (orientReflectCLM flip)).continuous
  have htarget : IsOpen target := by
    have hc0 : Continuous (fun y : Plane ↦ |orientReflect flip y 0|) := by
      simpa only [← proj0CLM_apply, ← orientReflectCLM_apply,
        ← ContinuousLinearMap.comp_apply] using
        (proj0CLM.comp (orientReflectCLM flip)).continuous.abs
    have hc1 : Continuous (fun y : Plane ↦ |orientReflect flip y 1|) := by
      simpa only [← proj1CLM_apply, ← orientReflectCLM_apply,
        ← ContinuousLinearMap.comp_apply] using
        (proj1CLM.comp (orientReflectCLM flip)).continuous.abs
    have h0 : IsOpen { y : Plane | |orientReflect flip y 0| < a₁ } :=
      isOpen_lt hc0 continuous_const
    have h1 : IsOpen { y : Plane | |orientReflect flip y 1| < b₁ } :=
      isOpen_lt hc1 continuous_const
    have h2 : IsOpen { y : Plane |
        |a₂ - b₂| < dist (foldProj A u₁ u₂ a₁ b₁ flip y) B ∧
        dist (foldProj A u₁ u₂ a₁ b₁ flip y) B < a₂ + b₂ } :=
      (isOpen_lt continuous_const (hXcont.dist continuous_const)).inter
        (isOpen_lt (hXcont.dist continuous_const) continuous_const)
    have h3 : IsOpen { y : Plane |
        |a₃ - b₃| < dist (foldProj A u₁ u₂ a₁ b₁ flip y) C ∧
        dist (foldProj A u₁ u₂ a₁ b₁ flip y) C < a₃ + b₃ } :=
      (isOpen_lt continuous_const (hXcont.dist continuous_const)).inter
        (isOpen_lt (hXcont.dist continuous_const) continuous_const)
    dsimp only [flip, u₂] at h0 h1 h2 h3
    simpa only [target, foldTarget, Set.ofPred_and, Set.inter_assoc] using
      h0.inter (h1.inter (h2.inter h3))
  have hsource : IsOpen source := by
    have hc0 : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦
        ⟪c.P - A, u₁⟫) := (continuous_spiderP.sub continuous_const).inner continuous_const
    have hc1 : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦
        ⟪c.X - c.P, u₂⟫) := (hX.sub continuous_spiderP).inner continuous_const
    have h0 : IsOpen { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ | 0 < ⟪c.P - A, u₁⟫ } :=
      isOpen_lt continuous_const hc0
    have h1 : IsOpen { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ | 0 < ⟪c.X - c.P, u₂⟫ } :=
      isOpen_lt continuous_const hc1
    have h2 : IsOpen { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ |
        0 < signBool s₂ * EuclideanGeometry.planarCross (c.X - B) (c.Q - B) } :=
      isOpen_lt continuous_const (continuous_const.mul
        (continuous_planarCross (hX.sub continuous_const)
          (continuous_spiderQ.sub continuous_const)))
    have h3 : IsOpen { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ |
        0 < signBool s₃ * EuclideanGeometry.planarCross (c.X - C) (c.R - C) } :=
      isOpen_lt continuous_const (continuous_const.mul
        (continuous_planarCross (hX.sub continuous_const)
          (continuous_spiderR.sub continuous_const)))
    dsimp only [u₂] at h1
    simpa only [source, foldSource, Set.ofPred_and, Set.inter_assoc] using
      h0.inter (h1.inter (h2.inter h3))
  have htoFun : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦
      orientReflect flip (⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
        ⟪c.X - c.P, EuclideanGeometry.rot90 u₂⟫ • planeBasisVec1)) := by
    have hc0 : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦
        ⟪c.P - A, EuclideanGeometry.rot90 u₁⟫) :=
      (continuous_spiderP.sub continuous_const).inner continuous_const
    have hc1 : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦
        ⟪c.X - c.P, EuclideanGeometry.rot90 u₂⟫) :=
      (hX.sub continuous_spiderP).inner continuous_const
    have hrf : Continuous (fun y : Plane ↦ orientReflect flip y) := by
      rw [show (fun y ↦ orientReflect flip y) = orientReflectCLM flip from
        funext fun y ↦ (orientReflectCLM_apply flip y).symm]
      exact (orientReflectCLM flip).continuous
    exact hrf.comp ((hc0.smul continuous_const).add (hc1.smul continuous_const))
  have hamb_cont : ContinuousOn amb target :=
    hXcont.continuousOn.prodMk (hPcont.continuousOn.prodMk
      ((continuousOn_circleInter_center a₂ b₂ _ hXcont.continuousOn fun y hy ↦
        dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (dist_comm _ B ▸ hy.2.2.1))).prodMk
      (continuousOn_circleInter_center a₃ b₃ _ hXcont.continuousOn fun y hy ↦
        dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (dist_comm _ C ▸ hy.2.2.2.2.1)))))
  have hmap_coords : ∀ c ∈ source,
      |⟪c.P - A, EuclideanGeometry.rot90 u₁⟫| < a₁ ∧
      |⟪c.X - c.P, EuclideanGeometry.rot90 u₂⟫| < b₁ := by
    rintro c ⟨hc0, hc1, -⟩
    have hPsq := EuclideanGeometry.norm_sq_eq_inner_sq_add_inner_rot90_sq hu₁ (c.P - A)
    rw [← dist_eq_norm, c.dist_P_A] at hPsq
    have hXsq := EuclideanGeometry.norm_sq_eq_inner_sq_add_inner_rot90_sq hu₂ (c.X - c.P)
    rw [← dist_eq_norm, c.dist_X_P] at hXsq
    have h0sq : ⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ ^ 2 < a₁ ^ 2 := by
      nlinarith [sq_pos_of_pos hc0]
    have h1sq : ⟪c.X - c.P, EuclideanGeometry.rot90 u₂⟫ ^ 2 < b₁ ^ 2 := by
      nlinarith [sq_pos_of_pos hc1]
    exact ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩
  have hPQX : ∀ c ∈ source,
      let y := orientReflect flip (⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
        ⟪c.X - c.P, EuclideanGeometry.rot90 u₂⟫ • planeBasisVec1)
      foldP A u₁ a₁ flip y = c.P ∧ foldProj A u₁ u₂ a₁ b₁ flip y = c.X ∧ y ∈ target := by
    intro c hc
    obtain ⟨h0, h1⟩ := hmap_coords c hc
    have hPeq : foldP A u₁ a₁ flip (orientReflect flip
        (⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
          ⟪c.X - c.P, EuclideanGeometry.rot90 u₂⟫ • planeBasisVec1)) = c.P := by
      simp only [foldP_def, orientReflect_orientReflect, coord0_basis_combo]
      exact (eq_circleArcPoint_of_dist_eq hu₁ c.dist_P_A hc.1).symm
    have hXeq : foldProj A u₁ u₂ a₁ b₁ flip (orientReflect flip
        (⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
          ⟪c.X - c.P, EuclideanGeometry.rot90 u₂⟫ • planeBasisVec1)) = c.X := by
      simp only [foldProj_def, hPeq, orientReflect_orientReflect, coord1_basis_combo]
      exact (eq_circleArcPoint_of_dist_eq hu₂ c.dist_X_P hc.2.1).symm
    have h2 := annulus_strict_of_planarCross_ne_zero c.dist_Q_B c.dist_X_Q fun hz ↦ by
      have h := hc.2.2.1; rw [hz, mul_zero] at h; exact lt_irrefl 0 h
    have h3 := annulus_strict_of_planarCross_ne_zero c.dist_R_C c.dist_X_R fun hz ↦ by
      have h := hc.2.2.2; rw [hz, mul_zero] at h; exact lt_irrefl 0 h
    refine ⟨hPeq, hXeq, ?_⟩
    dsimp only [flip, u₂] at hXeq h0 h1 ⊢
    simp only [target, foldTarget, Set.mem_ofPred_eq, orientReflect_orientReflect,
      coord0_basis_combo, coord1_basis_combo, hXeq]
    exact ⟨h0, h1, h2.1, h2.2, h3.1, h3.2⟩
  { toFun := fun c ↦ orientReflect flip
      (⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
        ⟪c.X - c.P, EuclideanGeometry.rot90 u₂⟫ • planeBasisVec1)
    invFun := foldLeg1ChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃
    source := source
    target := target
    map_source' := fun c hc ↦ (hPQX c hc).2.2
    map_target' := by
      intro y hy
      have hy' := hy
      simp only [target, foldTarget, Set.mem_ofPred_eq] at hy'
      rcases hy' with ⟨hy0, hy1, h2l, h2h, h3l, h3h⟩
      rw [dist_comm _ B] at h2l h2h; rw [dist_comm _ C] at h3l h3h
      simp only [source, foldSource, Set.mem_ofPred_eq,
        foldLeg1ChartInv_X_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy,
        foldLeg1ChartInv_P_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy,
        foldLeg1ChartInv_Q_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy,
        foldLeg1ChartInv_R_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy]
      have hPu : 0 < ⟪foldP A u₁ a₁ flip y - A, u₁⟫ := by
        rw [foldP_def, inner_circleArcPoint_sub hu₁]
        exact Real.sqrt_pos.mpr (by
          have : orientReflect flip y 0 ^ 2 < a₁ ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (orientReflect flip y 0)]
          linarith)
      have hXu : 0 < ⟪foldProj A u₁ u₂ a₁ b₁ flip y - foldP A u₁ a₁ flip y, u₂⟫ := by
        rw [foldProj_def, inner_circleArcPoint_sub hu₂]
        exact Real.sqrt_pos.mpr (by
          have : orientReflect flip y 1 ^ 2 < b₁ ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (orientReflect flip y 1)]
          linarith)
      dsimp only [flip, u₂] at hPu hXu
      exact ⟨hPu, hXu,
        planarCross_circleInterSigned_pos_of_strict (signBool_ne_zero s₂) ha₂ hb₂ h2l h2h,
        planarCross_circleInterSigned_pos_of_strict (signBool_ne_zero s₃) ha₃ hb₃ h3l h3h⟩
    left_inv' := by
      intro c hc
      obtain ⟨hPeq, hXeq, hy⟩ := hPQX c hc
      have hy' := hy
      simp only [target, foldTarget, Set.mem_ofPred_eq] at hy'
      dsimp only [flip, u₂] at hPeq hXeq
      rw [hXeq] at hy'
      have hB : B ≠ c.X :=
        dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (dist_comm c.X B ▸ hy'.2.2.1))
      have hC : C ≠ c.X :=
        dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (dist_comm c.X C ▸ hy'.2.2.2.2.1))
      refine SpiderConfiguration.ext ?_ ?_ ?_ ?_
      · rw [foldLeg1ChartInv_X_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy, hXeq]
      · rw [foldLeg1ChartInv_P_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy, hPeq]
      · rw [foldLeg1ChartInv_Q_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy, hXeq]
        exact (eq_circleInterSigned_of_dist_eq hB c.dist_Q_B
          (dist_comm c.Q c.X ▸ c.dist_X_Q) hc.2.2.1).symm
      · rw [foldLeg1ChartInv_R_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy, hXeq]
        exact (eq_circleInterSigned_of_dist_eq hC c.dist_R_C
          (dist_comm c.R c.X ▸ c.dist_X_R) hc.2.2.2).symm
    right_inv' := by
      intro y hy
      rw [foldLeg1ChartInv_X_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy,
        foldLeg1ChartInv_P_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy]
      dsimp only [flip, u₂] at hu₂ ⊢
      simp only [foldProj_def, foldP_def, inner_circleArcPoint_rot90 hu₁,
        inner_circleArcPoint_rot90 hu₂]
      rw [← plane_eq_coord_smul (orientReflect (!(xor s₂ s₃)) y), orientReflect_orientReflect]
    open_source := hsource
    open_target := htarget
    continuousOn_toFun := htoFun.continuousOn
    continuousOn_invFun := by
      rw [SpiderConfiguration.isInducing_toProd.continuousOn_iff]
      refine hamb_cont.congr fun y hy ↦ ?_
      exact foldLeg1ChartInv_toProd_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy }

@[simp]
theorem foldLeg1Chart_source (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    (foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).source =
      { c | 0 < ⟪c.P - A, u₁⟫ ∧ 0 < ⟪c.X - c.P, signBool ε₁ • u₁⟫ ∧
            0 < signBool s₂ * EuclideanGeometry.planarCross (c.X - B) (c.Q - B) ∧
            0 < signBool s₃ * EuclideanGeometry.planarCross (c.X - C) (c.R - C) } := by
  rfl

@[simp]
theorem foldLeg1Chart_target (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    (foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).target =
      { y | let flip := !(xor s₂ s₃)
            let X := foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ flip y
            |orientReflect flip y 0| < a₁ ∧ |orientReflect flip y 1| < b₁ ∧
            |a₂ - b₂| < dist X B ∧ dist X B < a₂ + b₂ ∧
            |a₃ - b₃| < dist X C ∧ dist X C < a₃ + b₃ } := by
  rfl

@[simp]
theorem foldLeg1Chart_apply (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ c =
      orientReflect (!(xor s₂ s₃))
        (⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
          ⟪c.X - c.P, EuclideanGeometry.rot90 (signBool ε₁ • u₁)⟫ • planeBasisVec1) := by rfl

theorem foldLeg1Chart_symm_toProd (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ (foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).target) :
    ((foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).symm y).toProd =
      foldAmb A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃ y := by
  exact foldLeg1ChartInv_toProd_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy

theorem foldLeg1Chart_symm_X (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ (foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).target) :
    ((foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).symm y).X =
      foldProj A u₁ (signBool ε₁ • u₁) a₁ b₁ (!(xor s₂ s₃)) y := by
  simpa [SpiderConfiguration.toProd_def, foldAmb_def] using congrArg Prod.fst
    (foldLeg1Chart_symm_toProd A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy)

theorem foldLeg1Chart_contDiff_fwd (A u₁ : Plane) (ε₁ s₂ s₃ : Bool) :
    ContDiff ℝ ∞ (fun p : Plane × Plane × Plane × Plane ↦ orientReflectCLM (!(xor s₂ s₃))
      (⟪p.2.1 - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
        ⟪p.1 - p.2.1, EuclideanGeometry.rot90 (signBool ε₁ • u₁)⟫ • planeBasisVec1)) := by
  have hc0 : ContDiff ℝ ∞ (fun p : Plane × Plane × Plane × Plane ↦
      ⟪p.2.1 - A, EuclideanGeometry.rot90 u₁⟫) :=
    ((contDiff_fst.comp contDiff_snd).sub contDiff_const).inner ℝ contDiff_const
  have hc1 : ContDiff ℝ ∞ (fun p : Plane × Plane × Plane × Plane ↦
      ⟪p.1 - p.2.1, EuclideanGeometry.rot90 (signBool ε₁ • u₁)⟫) :=
    (contDiff_fst.sub (contDiff_fst.comp contDiff_snd)).inner ℝ contDiff_const
  exact (orientReflectCLM (!(xor s₂ s₃))).contDiff.comp
    ((hc0.smul contDiff_const).add (hc1.smul contDiff_const))

theorem foldLeg1Chart_eq_fwd (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ c =
      orientReflectCLM (!(xor s₂ s₃))
        (⟪c.toProd.2.1 - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
          ⟪c.toProd.1 - c.toProd.2.1,
            EuclideanGeometry.rot90 (signBool ε₁ • u₁)⟫ • planeBasisVec1) := by
  simp [SpiderConfiguration.toProd_def]

theorem foldLeg1Chart_contDiffOn_amb (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    ContDiffOn ℝ ∞ (foldAmb A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃)
      (foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).target := by
  intro y hy
  simp only [foldLeg1Chart_target, Set.mem_ofPred_eq] at hy
  rcases hy with ⟨hy0, hy1, h2l, h2h, h3l, h3h⟩
  let flip := !(xor s₂ s₃)
  let u₂ := signBool ε₁ • u₁
  have hcP : ContDiffAt ℝ ∞ (foldP A u₁ a₁ flip) y := by
    have hfp : foldP A u₁ a₁ flip = cornerP A u₁ a₁ flip :=
      funext fun z ↦ by simp only [foldP_def, cornerP_def]
    rw [hfp]
    exact contDiffAt_cornerP A u₁ flip hy0
  have hcX : ContDiffAt ℝ ∞ (foldProj A u₁ u₂ a₁ b₁ flip) y := by
    have heq : foldProj A u₁ u₂ a₁ b₁ flip = fun z ↦ foldP A u₁ a₁ flip z +
        circleArcPoint 0 u₂ b₁ ((proj1CLM.comp (orientReflectCLM flip)) z) :=
      funext fun z ↦ by
        rw [foldProj_eq_add, ← foldP_def]
        simp only [ContinuousLinearMap.comp_apply, proj1CLM_apply, orientReflectCLM_apply]
    rw [heq]
    exact hcP.add (contDiffAt_circleArc_coord 0 u₂ _ (by simpa [flip] using hy1))
  have hfun : foldAmb A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃ =
      fun z ↦ (foldProj A u₁ u₂ a₁ b₁ flip z, foldP A u₁ a₁ flip z,
        circleInterSigned B (foldProj A u₁ u₂ a₁ b₁ flip z) a₂ b₂ (signBool s₂),
        circleInterSigned C (foldProj A u₁ u₂ a₁ b₁ flip z) a₃ b₃ (signBool s₃)) :=
    funext fun z ↦ foldAmb_def A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃ z
  rw [hfun]
  exact (hcX.prodMk (hcP.prodMk ((contDiffAt_circleInter_center ha₂ hb₂ _ hcX h2l h2h).prodMk
    (contDiffAt_circleInter_center ha₃ hb₃ _ hcX h3l h3h)))).contDiffWithinAt

theorem foldLeg1Chart_det_pos (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ (foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).target)
    (hint : IsInteriorConfig
      ((foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).symm y)) :
    0 < orientSign ((foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).symm y) *
      LinearMap.det (fderiv ℝ
        (fun z ↦ (foldAmb A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃ z).1) y :
          Plane →ₗ[ℝ] Plane) := by
  have hy' := hy
  simp only [foldLeg1Chart_target, Set.mem_ofPred_eq] at hy'
  rcases hy' with ⟨hy0, hy1, -⟩
  have hm := (foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).map_target hy
  simp only [foldLeg1Chart_source, Set.mem_ofPred_eq] at hm
  have hos :
      orientSign ((foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).symm y) =
        signBool (crossSignBool (EuclideanGeometry.planarCross
          (((foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).symm y).X - A)
          (((foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).symm y).P - A))) *
          (signBool s₂ * signBool s₃) := by
    simp only [orientSign, crossSignBool_eq_of_pos hm.2.2.1, crossSignBool_eq_of_pos hm.2.2.2,
      mul_assoc]
  let flip := !(xor s₂ s₃)
  let u₂ := signBool ε₁ • u₁
  have hdet := det_fderiv_foldProj A u₁ ha₁ hb₁ hu₁ ε₁ flip hy0 hy1
  have hfl : -(signBool flip) = signBool s₂ * signBool s₃ := by simp [flip, signBool_not]
  have htp := foldLeg1Chart_symm_toProd A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy
  have hsymmX :
      ((foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).symm y).X =
        foldProj A u₁ u₂ a₁ b₁ flip y := by
    simpa [SpiderConfiguration.toProd_def, foldAmb_def] using congrArg Prod.fst htp
  have hsymmP :
      ((foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).symm y).P =
        foldP A u₁ a₁ flip y := by
    simpa [SpiderConfiguration.toProd_def, foldAmb_def] using congrArg (fun p ↦ p.2.1) htp
  have hf : (fun z ↦ (foldAmb A B C u₁ a₁ b₁ a₂ b₂ a₃ b₃ ε₁ s₂ s₃ z).1) =
      foldProj A u₁ u₂ a₁ b₁ flip :=
    funext fun z ↦ by simp [foldAmb_def, u₂, flip]
  rw [hos, hf, hdet, hfl, ← hsymmX, ← hsymmP]
  have hs1 : 0 < Real.sqrt (a₁ ^ 2 - orientReflect flip y 0 ^ 2) := Real.sqrt_pos.mpr (by
    have : orientReflect flip y 0 ^ 2 < a₁ ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (orientReflect flip y 0)]
    linarith)
  have hs2 : 0 < Real.sqrt (b₁ ^ 2 - orientReflect flip y 1 ^ 2) := Real.sqrt_pos.mpr (by
    have : orientReflect flip y 1 ^ 2 < b₁ ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (orientReflect flip y 1)]
    linarith)
  have hpos1 := mul_crossSignBool_pos hint.1
  have hsb23 : (signBool s₂ * signBool s₃) * (signBool s₂ * signBool s₃) = 1 := by
    have := signBool_sq s₂; have := signBool_sq s₃; nlinarith
  set cr1 := EuclideanGeometry.planarCross
    (((foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).symm y).X - A)
    (((foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).symm y).P - A)
  have hnum : 0 < (signBool (crossSignBool cr1) * (signBool s₂ * signBool s₃)) *
      ((signBool s₂ * signBool s₃) * cr1) := by
    rw [show (signBool (crossSignBool cr1) * (signBool s₂ * signBool s₃)) *
        ((signBool s₂ * signBool s₃) * cr1) =
        (signBool (crossSignBool cr1) * cr1) *
          ((signBool s₂ * signBool s₃) * (signBool s₂ * signBool s₃)) by ring,
      hsb23, mul_one]
    exact hpos1
  have heq : (signBool (crossSignBool cr1) * (signBool s₂ * signBool s₃)) *
        ((signBool s₂ * signBool s₃) * cr1 /
          (Real.sqrt (a₁ ^ 2 - orientReflect flip y 0 ^ 2) *
            Real.sqrt (b₁ ^ 2 - orientReflect flip y 1 ^ 2))) =
      ((signBool (crossSignBool cr1) * (signBool s₂ * signBool s₃)) *
        ((signBool s₂ * signBool s₃) * cr1)) /
          (Real.sqrt (a₁ ^ 2 - orientReflect flip y 0 ^ 2) *
            Real.sqrt (b₁ ^ 2 - orientReflect flip y 1 ^ 2)) := by ring
  rw [heq]
  exact div_pos hnum (mul_pos hs1 hs2)

theorem foldLeg1Chart_dense_interior (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (ε₁ s₂ s₃ : Bool)
    [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ (foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).target)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ y' ∈ (foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).target ∩
        Metric.ball y δ,
      IsInteriorConfig ((foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).symm y') := by
  let flip := !(xor s₂ s₃)
  let u₂ := signBool ε₁ • u₁
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).open_target y hy
  let δ₁ := min δ ε
  have hδ₁ : 0 < δ₁ := lt_min hδ hε
  have hsub : ∀ t ∈ ({0, δ₁ / 2, δ₁ / 3} : Set ℝ),
      y + t • planeBasisVec0 ∈
        (foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).target := by
    intro t ht
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      norm_planeBasisVec0, mul_one]
    rcases ht with rfl | rfl | rfl
    · simpa using hε
    · rw [abs_of_pos (half_pos hδ₁)]
      exact lt_of_lt_of_le (half_lt_self hδ₁) (min_le_right δ ε)
    · rw [abs_of_pos (div_pos hδ₁ three_pos)]
      exact lt_of_lt_of_le (by linarith) (min_le_right δ ε)
  obtain ⟨t, ht, hcr1⟩ := fold_dense_cross_ne_zero A u₁ ha₁ hb₁ hu₁ ε₁ flip y hδ₁ fun t ht ↦ by
    have hmem := hsub t ht
    simp only [foldLeg1Chart_target, Set.mem_ofPred_eq] at hmem
    refine ⟨?_, ?_⟩
    · simpa using hmem.1
    · simpa [flip] using hmem.2.1
  let y' := y + t • planeBasisVec0
  have hy' : y' ∈ (foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).target := hsub t ht
  have hy'b : y' ∈ Metric.ball y δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      norm_planeBasisVec0, mul_one]
    rcases ht with rfl | rfl | rfl
    · simpa using hδ
    · rw [abs_of_pos (half_pos hδ₁)]
      exact lt_of_lt_of_le (half_lt_self hδ₁) (min_le_left δ ε)
    · rw [abs_of_pos (div_pos hδ₁ three_pos)]
      exact lt_of_lt_of_le (by linarith) (min_le_left δ ε)
  refine ⟨y', ⟨hy', hy'b⟩, ?_⟩
  have hm := (foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).map_target hy'
  simp only [foldLeg1Chart_source, Set.mem_ofPred_eq] at hm
  have htp := foldLeg1Chart_symm_toProd A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃ hy'
  have hXeq :
      ((foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).symm y').X =
        foldProj A u₁ u₂ a₁ b₁ flip y' := by
    simpa [SpiderConfiguration.toProd_def, foldAmb_def] using congrArg Prod.fst htp
  have hPeq :
      ((foldLeg1Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ ε₁ s₂ s₃).symm y').P =
        foldP A u₁ a₁ flip y' := by
    simpa [SpiderConfiguration.toProd_def, foldAmb_def] using congrArg (fun p ↦ p.2.1) htp
  refine ⟨?_, fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rw [hXeq, hPeq]; exact hcr1
  · have h := hm.2.2.1; rw [hz, mul_zero] at h; exact lt_irrefl 0 h
  · have h := hm.2.2.2; rw [hz, mul_zero] at h; exact lt_irrefl 0 h

end FoldCharts

end Papers.arxiv_2301_09314
