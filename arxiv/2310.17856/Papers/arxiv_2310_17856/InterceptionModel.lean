module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Akter, M. M. Rizvi, M. Forkan, "A new
   mathematical model and algorithm for the optimal path to intercept a moving target",
   arXiv:2310.17856, https://arxiv.org/abs/2310.17856. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17856.ControlFormulation
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Dubins Concatenated Path Integration and Nonlinear Programming Interception Model

Formalization of the closed-form ODE integration for circular and straight-line Dubins segments,
the concatenated `LRS + S_T` (`LS + S_T` and `RS + S_T`) trajectory geometry, the finite-dimensional
nonlinear programming (NLP) formulation for moving-target interception, objective equivalence
between minimum total path length and minimum interception time, and existence of feasible
interception trajectories whenever pursuer speed exceeds target speed in `arXiv:2310.17856`.

## Main declarations

* `Papers.arxiv_2310_17856.dubinsArcX`, `Papers.arxiv_2310_17856.dubinsArcY`,
  `Papers.arxiv_2310_17856.dubinsArc_isTrajectory`, and
  `Papers.arxiv_2310_17856.dubinsArc_unique`: exact closed-form integration and uniqueness of
  constant-curvature circular turning arcs.
* `Papers.arxiv_2310_17856.dubinsStraightX`, `Papers.arxiv_2310_17856.dubinsStraightY`,
  `Papers.arxiv_2310_17856.dubinsStraight_isTrajectory`, and
  `Papers.arxiv_2310_17856.dubinsStraight_unique`: exact closed-form integration and uniqueness
  of zero-curvature straight-line pursuer segments.
* `Papers.arxiv_2310_17856.pursuerEndX`, `Papers.arxiv_2310_17856.pursuerEndY`, and
  `Papers.arxiv_2310_17856.pursuerEndPos`: endpoint formulas for the concatenated left-arc,
  right-arc, and straight-line Dubins path.
* `Papers.arxiv_2310_17856.InterceptionProblem`, `Papers.arxiv_2310_17856.PathLengths`,
  `Papers.arxiv_2310_17856.InterceptionProblem.IsFeasible`, and
  `Papers.arxiv_2310_17856.InterceptionProblem.IsOptimal`: the nonlinear programming model for
  moving-target interception.
* `Papers.arxiv_2310_17856.isFeasible_iff_coincidence_and_equal_time`: equivalence between NLP
  feasibility and planar interception at equal travel time.
* `Papers.arxiv_2310_17856.isOptimal_iff_min_pursuerLength_and_duration`: equivalence of
  minimizing total path length, pursuer path length, and interception time.
* `Papers.arxiv_2310_17856.exists_isLSFeasible_of_lt_speed` and
  `Papers.arxiv_2310_17856.exists_isRSFeasible_of_lt_speed`: existence of both `LS + S_T` and
  `RS + S_T` feasible interception solutions whenever `0 < vT < vP`.

## Source correspondence

* Section 3: geometric decomposition into `LS + S_T` and `RS + S_T` paths.
* Section 4: integration of circular and straight sub-paths, terminal
  position equations, equal-time constraint, and NLP formulation.
* Section 6 Remark 6.1: equivalence between minimizing combined path length and interception time.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_17856

/-- Closed-form `x`-coordinate along a constant-curvature Dubins circular arc with curvature
`u ≠ 0` and speed `vP` starting from `(x₀, θ₀)` at time `t₀`. -/
noncomputable def dubinsArcX (x₀ θ₀ u vP t₀ t : ℝ) : ℝ :=
  x₀ + (Real.sin (θ₀ + u * vP * (t - t₀)) - Real.sin θ₀) / u

/-- Definitional unfolding of `dubinsArcX`. -/
theorem dubinsArcX_def (x₀ θ₀ u vP t₀ t : ℝ) :
    dubinsArcX x₀ θ₀ u vP t₀ t =
      x₀ + (Real.sin (θ₀ + u * vP * (t - t₀)) - Real.sin θ₀) / u :=
  rfl

/-- Closed-form `y`-coordinate along a constant-curvature Dubins circular arc with curvature
`u ≠ 0` and speed `vP` starting from `(y₀, θ₀)` at time `t₀`. -/
noncomputable def dubinsArcY (y₀ θ₀ u vP t₀ t : ℝ) : ℝ :=
  y₀ - (Real.cos (θ₀ + u * vP * (t - t₀)) - Real.cos θ₀) / u

/-- Definitional unfolding of `dubinsArcY`. -/
theorem dubinsArcY_def (y₀ θ₀ u vP t₀ t : ℝ) :
    dubinsArcY y₀ θ₀ u vP t₀ t =
      y₀ - (Real.cos (θ₀ + u * vP * (t - t₀)) - Real.cos θ₀) / u :=
  rfl

/-- Closed-form `x`-coordinate along a straight-line Dubins segment (`u = 0`) with heading `θ₀`
and speed `vP` starting from `x₀` at time `t₀`. -/
noncomputable def dubinsStraightX (x₀ θ₀ vP t₀ t : ℝ) : ℝ :=
  x₀ + vP * Real.cos θ₀ * (t - t₀)

/-- Definitional unfolding of `dubinsStraightX`. -/
theorem dubinsStraightX_def (x₀ θ₀ vP t₀ t : ℝ) :
    dubinsStraightX x₀ θ₀ vP t₀ t = x₀ + vP * Real.cos θ₀ * (t - t₀) :=
  rfl

/-- Closed-form `y`-coordinate along a straight-line Dubins segment (`u = 0`) with heading `θ₀`
and speed `vP` starting from `y₀` at time `t₀`. -/
noncomputable def dubinsStraightY (y₀ θ₀ vP t₀ t : ℝ) : ℝ :=
  y₀ + vP * Real.sin θ₀ * (t - t₀)

/-- Definitional unfolding of `dubinsStraightY`. -/
theorem dubinsStraightY_def (y₀ θ₀ vP t₀ t : ℝ) :
    dubinsStraightY y₀ θ₀ vP t₀ t = y₀ + vP * Real.sin θ₀ * (t - t₀) :=
  rfl

/-- The closed-form circular arc functions `(dubinsArcX, dubinsArcY, θ₀ + u * vP * (t - t₀))`
solve the Dubins pursuer ODEs for any constant nonzero control `u` with `|u| ≤ a`. -/
theorem dubinsArc_isTrajectory {vP a x₀ y₀ θ₀ u t₀ tf : ℝ} (hu₀ : u ≠ 0) (hua : |u| ≤ a) :
    IsDubinsPursuerTrajectory vP a x₀ y₀ θ₀ t₀ tf
      (fun _ ↦ u)
      (dubinsArcX x₀ θ₀ u vP t₀)
      (dubinsArcY y₀ θ₀ u vP t₀)
      (fun t ↦ θ₀ + u * vP * (t - t₀)) := by
  rw [isDubinsPursuerTrajectory_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dubinsArcX]
  · simp [dubinsArcY]
  · simp
  · intro t _
    have hθ : HasDerivAt (fun s ↦ θ₀ + u * vP * (s - t₀)) (u * vP) t := by
      simpa using (((hasDerivAt_id t).sub_const t₀).const_mul (u * vP)).const_add θ₀
    have hsin : HasDerivAt (fun s ↦ Real.sin (θ₀ + u * vP * (s - t₀)))
        (Real.cos (θ₀ + u * vP * (t - t₀)) * (u * vP)) t :=
      (Real.hasDerivAt_sin _).comp t hθ
    have hcos : HasDerivAt (fun s ↦ Real.cos (θ₀ + u * vP * (s - t₀)))
        (-Real.sin (θ₀ + u * vP * (t - t₀)) * (u * vP)) t :=
      (Real.hasDerivAt_cos _).comp t hθ
    refine ⟨?_, ?_, hθ, hua⟩
    · have hx := ((hsin.sub_const (Real.sin θ₀)).div_const u).const_add x₀
      have hdx : Real.cos (θ₀ + u * vP * (t - t₀)) * (u * vP) / u =
          vP * Real.cos (θ₀ + u * vP * (t - t₀)) := by
        field_simp [hu₀]
      rw [hdx] at hx
      exact hx
    · have hy := ((hcos.sub_const (Real.cos θ₀)).div_const u).const_sub y₀
      have hdy : -(-Real.sin (θ₀ + u * vP * (t - t₀)) * (u * vP) / u) =
          vP * Real.sin (θ₀ + u * vP * (t - t₀)) := by
        field_simp [hu₀]
      rw [hdy] at hy
      exact hy

/-- Uniqueness of constant-nonzero-control Dubins trajectories on `[t₀, tf]`. -/
theorem dubinsArc_unique {vP a x₀ y₀ θ₀ u t₀ tf : ℝ} {xP yP θP : ℝ → ℝ}
    (hu₀ : u ≠ 0) (htraj : IsDubinsPursuerTrajectory vP a x₀ y₀ θ₀ t₀ tf (fun _ ↦ u) xP yP θP)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    θP t = θ₀ + u * vP * (t - t₀) ∧
      xP t = dubinsArcX x₀ θ₀ u vP t₀ t ∧
      yP t = dubinsArcY y₀ θ₀ u vP t₀ t := by
  rw [isDubinsPursuerTrajectory_iff] at htraj
  obtain ⟨hx₀, hy₀, hθ₀, hode⟩ := htraj
  have hdθ : ∀ s ∈ Set.Icc t₀ tf, HasDerivAt (fun r ↦ θP r - (θ₀ + u * vP * (r - t₀))) 0 s := by
    intro s hs
    have hlin : HasDerivAt (fun r ↦ θ₀ + u * vP * (r - t₀)) (u * vP) s := by
      simpa using (((hasDerivAt_id s).sub_const t₀).const_mul (u * vP)).const_add θ₀
    convert (hode s hs).2.2.1.sub hlin using 1
    ring
  have hθ_eq : ∀ s ∈ Set.Icc t₀ tf, θP s = θ₀ + u * vP * (s - t₀) := by
    intro s hs
    have hc := eq_of_hasDerivAt_zero_on_Icc hdθ hs
    simp only [sub_self, mul_zero, add_zero, hθ₀] at hc
    linarith
  have hdx : ∀ s ∈ Set.Icc t₀ tf, HasDerivAt (fun r ↦ xP r - dubinsArcX x₀ θ₀ u vP t₀ r) 0 s := by
    intro s hs
    have h1 := (hode s hs).1
    rw [hθ_eq s hs] at h1
    have h2 := dubinsArc_isTrajectory (vP := vP) (a := |u|) (x₀ := x₀) (y₀ := y₀) (θ₀ := θ₀)
      (t₀ := t₀) (tf := tf) hu₀ le_rfl
    rw [isDubinsPursuerTrajectory_iff] at h2
    convert h1.sub (h2.2.2.2 s hs).1 using 1
    ring
  have hdy : ∀ s ∈ Set.Icc t₀ tf, HasDerivAt (fun r ↦ yP r - dubinsArcY y₀ θ₀ u vP t₀ r) 0 s := by
    intro s hs
    have h1 := (hode s hs).2.1
    rw [hθ_eq s hs] at h1
    have h2 := dubinsArc_isTrajectory (vP := vP) (a := |u|) (x₀ := x₀) (y₀ := y₀) (θ₀ := θ₀)
      (t₀ := t₀) (tf := tf) hu₀ le_rfl
    rw [isDubinsPursuerTrajectory_iff] at h2
    convert h1.sub (h2.2.2.2 s hs).2.1 using 1
    ring
  have hcx := eq_of_hasDerivAt_zero_on_Icc hdx ht
  have hcy := eq_of_hasDerivAt_zero_on_Icc hdy ht
  simp only [dubinsArcX, dubinsArcY, sub_self, mul_zero, add_zero, zero_div, sub_zero, hx₀,
    hy₀] at hcx hcy
  simp only [dubinsArcX, dubinsArcY]
  exact ⟨hθ_eq t ht, by linarith, by linarith⟩

/-- The closed-form straight-line functions `(dubinsStraightX, dubinsStraightY, fun _ ↦ θ₀)`
solve the Dubins pursuer ODEs for zero control `u = 0` whenever `0 ≤ a`. -/
theorem dubinsStraight_isTrajectory {vP a x₀ y₀ θ₀ t₀ tf : ℝ} (ha : 0 ≤ a) :
    IsDubinsPursuerTrajectory vP a x₀ y₀ θ₀ t₀ tf
      (fun _ ↦ 0)
      (dubinsStraightX x₀ θ₀ vP t₀)
      (dubinsStraightY y₀ θ₀ vP t₀)
      (fun _ ↦ θ₀) := by
  rw [isDubinsPursuerTrajectory_iff]
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp [dubinsStraightX]
  · simp [dubinsStraightY]
  · intro t _
    refine ⟨?_, ?_, ?_, by simpa using ha⟩
    · have hx := (((hasDerivAt_id t).sub_const t₀).const_mul (vP * Real.cos θ₀)).const_add x₀
      rw [mul_one] at hx
      exact hx
    · have hy := (((hasDerivAt_id t).sub_const t₀).const_mul (vP * Real.sin θ₀)).const_add y₀
      rw [mul_one] at hy
      exact hy
    · simpa using hasDerivAt_const t θ₀

/-- Uniqueness of zero-control straight-line Dubins trajectories on `[t₀, tf]`. -/
theorem dubinsStraight_unique {vP a x₀ y₀ θ₀ t₀ tf : ℝ} {xP yP θP : ℝ → ℝ}
    (htraj : IsDubinsPursuerTrajectory vP a x₀ y₀ θ₀ t₀ tf (fun _ ↦ 0) xP yP θP)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    θP t = θ₀ ∧
      xP t = dubinsStraightX x₀ θ₀ vP t₀ t ∧
      yP t = dubinsStraightY y₀ θ₀ vP t₀ t := by
  rw [isDubinsPursuerTrajectory_iff] at htraj
  obtain ⟨hx₀, hy₀, hθ₀, hode⟩ := htraj
  have hθ_eq : ∀ s ∈ Set.Icc t₀ tf, θP s = θ₀ := by
    intro s hs
    have hc := eq_of_hasDerivAt_zero_on_Icc (fun r hr ↦ by simpa using (hode r hr).2.2.1) hs
    rwa [hθ₀] at hc
  have htarget : IsTargetTrajectory vP θ₀ x₀ y₀ t₀ tf xP yP := by
    rw [isTargetTrajectory_iff]
    refine ⟨hx₀, hy₀, fun s hs ↦ ?_⟩
    have h1 := (hode s hs).1
    have h2 := (hode s hs).2.1
    rw [hθ_eq s hs] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨hx, hy⟩ := targetTrajectory_eq htarget ht
  exact ⟨hθ_eq t ht, hx, hy⟩

/-- Heading angle `θ_{P_1} = θ_{P_0} + a * ξ₁` after a left-turn circular arc of length `ξ₁`. -/
def thetaP1 (θP₀ a ξ₁ : ℝ) : ℝ :=
  θP₀ + a * ξ₁

/-- Definitional unfolding of `thetaP1`. -/
theorem thetaP1_def (θP₀ a ξ₁ : ℝ) :
    thetaP1 θP₀ a ξ₁ = θP₀ + a * ξ₁ :=
  rfl

/-- Heading angle `θ_{P_2} = θ_{P_1} - a * ξ₂` after a left-turn arc of length `ξ₁` followed by
a right-turn circular arc of length `ξ₂`. -/
def thetaP2 (θP₀ a ξ₁ ξ₂ : ℝ) : ℝ :=
  thetaP1 θP₀ a ξ₁ - a * ξ₂

/-- Definitional unfolding of `thetaP2`. -/
theorem thetaP2_def (θP₀ a ξ₁ ξ₂ : ℝ) :
    thetaP2 θP₀ a ξ₁ ξ₂ = thetaP1 θP₀ a ξ₁ - a * ξ₂ :=
  rfl

/-- Terminal `x`-coordinate of the concatenated `LRS` pursuer path with curvature `a`, left-arc
length `ξ₁`, right-arc length `ξ₂`, and straight-segment length `ξ₃`. -/
noncomputable def pursuerEndX (xP₀ θP₀ a ξ₁ ξ₂ ξ₃ : ℝ) : ℝ :=
  xP₀ + (1 / a) * (-Real.sin θP₀ + 2 * Real.sin (thetaP1 θP₀ a ξ₁) -
    Real.sin (thetaP2 θP₀ a ξ₁ ξ₂)) + ξ₃ * Real.cos (thetaP2 θP₀ a ξ₁ ξ₂)

/-- Definitional unfolding of `pursuerEndX`. -/
theorem pursuerEndX_def (xP₀ θP₀ a ξ₁ ξ₂ ξ₃ : ℝ) :
    pursuerEndX xP₀ θP₀ a ξ₁ ξ₂ ξ₃ =
      xP₀ + (1 / a) * (-Real.sin θP₀ + 2 * Real.sin (thetaP1 θP₀ a ξ₁) -
        Real.sin (thetaP2 θP₀ a ξ₁ ξ₂)) + ξ₃ * Real.cos (thetaP2 θP₀ a ξ₁ ξ₂) :=
  rfl

/-- Terminal `y`-coordinate of the concatenated `LRS` pursuer path with curvature `a`, left-arc
length `ξ₁`, right-arc length `ξ₂`, and straight-segment length `ξ₃`. -/
noncomputable def pursuerEndY (yP₀ θP₀ a ξ₁ ξ₂ ξ₃ : ℝ) : ℝ :=
  yP₀ + (1 / a) * (Real.cos θP₀ - 2 * Real.cos (thetaP1 θP₀ a ξ₁) +
    Real.cos (thetaP2 θP₀ a ξ₁ ξ₂)) + ξ₃ * Real.sin (thetaP2 θP₀ a ξ₁ ξ₂)

/-- Definitional unfolding of `pursuerEndY`. -/
theorem pursuerEndY_def (yP₀ θP₀ a ξ₁ ξ₂ ξ₃ : ℝ) :
    pursuerEndY yP₀ θP₀ a ξ₁ ξ₂ ξ₃ =
      yP₀ + (1 / a) * (Real.cos θP₀ - 2 * Real.cos (thetaP1 θP₀ a ξ₁) +
        Real.cos (thetaP2 θP₀ a ξ₁ ξ₂)) + ξ₃ * Real.sin (thetaP2 θP₀ a ξ₁ ξ₂) :=
  rfl

/-- Terminal planar position of the concatenated `LRS` pursuer path in `EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def pursuerEndPos (xP₀ yP₀ θP₀ a ξ₁ ξ₂ ξ₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (pursuerEndX xP₀ θP₀ a ξ₁ ξ₂ ξ₃) (pursuerEndY yP₀ θP₀ a ξ₁ ξ₂ ξ₃)

/-- Definitional unfolding of `pursuerEndPos`. -/
theorem pursuerEndPos_def (xP₀ yP₀ θP₀ a ξ₁ ξ₂ ξ₃ : ℝ) :
    pursuerEndPos xP₀ yP₀ θP₀ a ξ₁ ξ₂ ξ₃ =
      planeVec (pursuerEndX xP₀ θP₀ a ξ₁ ξ₂ ξ₃) (pursuerEndY yP₀ θP₀ a ξ₁ ξ₂ ξ₃) :=
  rfl

/-- Composing a left circular arc (`u = a`, duration `ξ₁ / vP`), a right circular arc (`u = -a`,
duration `ξ₂ / vP`), and a straight segment (`u = 0`, duration `ξ₃ / vP`) yields the exact
closed-form terminal coordinates `(pursuerEndX, pursuerEndY)`. -/
theorem pursuerEnd_from_segments {xP₀ yP₀ θP₀ a vP ξ₁ ξ₂ ξ₃ : ℝ} (ha : a ≠ 0) (hvP : vP ≠ 0) :
    let x₁ := dubinsArcX xP₀ θP₀ a vP 0 (ξ₁ / vP)
    let y₁ := dubinsArcY yP₀ θP₀ a vP 0 (ξ₁ / vP)
    let θ₁ := thetaP1 θP₀ a ξ₁
    let x₂ := dubinsArcX x₁ θ₁ (-a) vP (ξ₁ / vP) ((ξ₁ + ξ₂) / vP)
    let y₂ := dubinsArcY y₁ θ₁ (-a) vP (ξ₁ / vP) ((ξ₁ + ξ₂) / vP)
    let θ₂ := thetaP2 θP₀ a ξ₁ ξ₂
    dubinsStraightX x₂ θ₂ vP ((ξ₁ + ξ₂) / vP) ((ξ₁ + ξ₂ + ξ₃) / vP) =
      pursuerEndX xP₀ θP₀ a ξ₁ ξ₂ ξ₃ ∧
    dubinsStraightY y₂ θ₂ vP ((ξ₁ + ξ₂) / vP) ((ξ₁ + ξ₂ + ξ₃) / vP) =
      pursuerEndY yP₀ θP₀ a ξ₁ ξ₂ ξ₃ := by
  dsimp only
  have hθ₁ : θP₀ + a * vP * (ξ₁ / vP - 0) = thetaP1 θP₀ a ξ₁ := by
    simp only [thetaP1, sub_zero]
    field_simp [hvP]
  have hθ₂ : thetaP1 θP₀ a ξ₁ + -a * vP * ((ξ₁ + ξ₂) / vP - ξ₁ / vP) = thetaP2 θP₀ a ξ₁ ξ₂ := by
    simp only [thetaP2, thetaP1]
    have hdt : (ξ₁ + ξ₂) / vP - ξ₁ / vP = ξ₂ / vP := by ring
    rw [hdt]
    field_simp [hvP]
    ring
  have hdt₃ : vP * ((ξ₁ + ξ₂ + ξ₃) / vP - (ξ₁ + ξ₂) / vP) = ξ₃ := by
    have hdt : (ξ₁ + ξ₂ + ξ₃) / vP - (ξ₁ + ξ₂) / vP = ξ₃ / vP := by ring
    rw [hdt]
    field_simp [hvP]
  simp only [dubinsArcX, dubinsArcY, dubinsStraightX, dubinsStraightY, hθ₁, hθ₂]
  constructor
  · calc
      xP₀ + (Real.sin (thetaP1 θP₀ a ξ₁) - Real.sin θP₀) / a +
          (Real.sin (thetaP2 θP₀ a ξ₁ ξ₂) - Real.sin (thetaP1 θP₀ a ξ₁)) / (-a) +
          vP * Real.cos (thetaP2 θP₀ a ξ₁ ξ₂) * ((ξ₁ + ξ₂ + ξ₃) / vP - (ξ₁ + ξ₂) / vP)
        = xP₀ + (Real.sin (thetaP1 θP₀ a ξ₁) - Real.sin θP₀) / a +
            (Real.sin (thetaP2 θP₀ a ξ₁ ξ₂) - Real.sin (thetaP1 θP₀ a ξ₁)) / (-a) +
            Real.cos (thetaP2 θP₀ a ξ₁ ξ₂) *
              (vP * ((ξ₁ + ξ₂ + ξ₃) / vP - (ξ₁ + ξ₂) / vP)) := by ring
      _ = pursuerEndX xP₀ θP₀ a ξ₁ ξ₂ ξ₃ := by
            rw [hdt₃]
            simp only [pursuerEndX]
            field_simp [ha]
            ring
  · calc
      yP₀ - (Real.cos (thetaP1 θP₀ a ξ₁) - Real.cos θP₀) / a -
          (Real.cos (thetaP2 θP₀ a ξ₁ ξ₂) - Real.cos (thetaP1 θP₀ a ξ₁)) / (-a) +
          vP * Real.sin (thetaP2 θP₀ a ξ₁ ξ₂) * ((ξ₁ + ξ₂ + ξ₃) / vP - (ξ₁ + ξ₂) / vP)
        = yP₀ - (Real.cos (thetaP1 θP₀ a ξ₁) - Real.cos θP₀) / a -
            (Real.cos (thetaP2 θP₀ a ξ₁ ξ₂) - Real.cos (thetaP1 θP₀ a ξ₁)) / (-a) +
            Real.sin (thetaP2 θP₀ a ξ₁ ξ₂) *
              (vP * ((ξ₁ + ξ₂ + ξ₃) / vP - (ξ₁ + ξ₂) / vP)) := by ring
      _ = pursuerEndY yP₀ θP₀ a ξ₁ ξ₂ ξ₃ := by
            rw [hdt₃]
            simp only [pursuerEndY]
            field_simp [ha]
            ring

/-- Specialization of `pursuerEndX` and `pursuerEndY` to an `LS` path (`ξ₂ = 0`). -/
theorem pursuerEnd_ls (xP₀ yP₀ θP₀ a ξ₁ ξ₃ : ℝ) :
    pursuerEndX xP₀ θP₀ a ξ₁ 0 ξ₃ =
      xP₀ + (1 / a) * (Real.sin (θP₀ + a * ξ₁) - Real.sin θP₀) + ξ₃ * Real.cos (θP₀ + a * ξ₁) ∧
    pursuerEndY yP₀ θP₀ a ξ₁ 0 ξ₃ =
      yP₀ - (1 / a) * (Real.cos (θP₀ + a * ξ₁) - Real.cos θP₀) + ξ₃ * Real.sin (θP₀ + a * ξ₁) := by
  simp only [pursuerEndX, pursuerEndY, thetaP2, thetaP1, mul_zero, sub_zero]
  constructor <;> ring

/-- Specialization of `pursuerEndX` and `pursuerEndY` to an `RS` path (`ξ₁ = 0`). -/
theorem pursuerEnd_rs (xP₀ yP₀ θP₀ a ξ₂ ξ₃ : ℝ) :
    pursuerEndX xP₀ θP₀ a 0 ξ₂ ξ₃ =
      xP₀ - (1 / a) * (Real.sin (θP₀ - a * ξ₂) - Real.sin θP₀) + ξ₃ * Real.cos (θP₀ - a * ξ₂) ∧
    pursuerEndY yP₀ θP₀ a 0 ξ₂ ξ₃ =
      yP₀ + (1 / a) * (Real.cos (θP₀ - a * ξ₂) - Real.cos θP₀) + ξ₃ * Real.sin (θP₀ - a * ξ₂) := by
  simp only [pursuerEndX, pursuerEndY, thetaP2, thetaP1, mul_zero, add_zero]
  constructor <;> ring

/-- Terminal `x`-coordinate of the target after traveling distance `ξ₄` at heading `θT`. -/
noncomputable def targetEndX (xT₀ θT ξ₄ : ℝ) : ℝ :=
  xT₀ + ξ₄ * Real.cos θT

/-- Definitional unfolding of `targetEndX`. -/
theorem targetEndX_def (xT₀ θT ξ₄ : ℝ) :
    targetEndX xT₀ θT ξ₄ = xT₀ + ξ₄ * Real.cos θT :=
  rfl

/-- Terminal `y`-coordinate of the target after traveling distance `ξ₄` at heading `θT`. -/
noncomputable def targetEndY (yT₀ θT ξ₄ : ℝ) : ℝ :=
  yT₀ + ξ₄ * Real.sin θT

/-- Definitional unfolding of `targetEndY`. -/
theorem targetEndY_def (yT₀ θT ξ₄ : ℝ) :
    targetEndY yT₀ θT ξ₄ = yT₀ + ξ₄ * Real.sin θT :=
  rfl

/-- Terminal planar position of the target in `EuclideanSpace ℝ (Fin 2)` after traveling
distance `ξ₄`. -/
noncomputable def targetEndPos (xT₀ yT₀ θT ξ₄ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (targetEndX xT₀ θT ξ₄) (targetEndY yT₀ θT ξ₄)

/-- Definitional unfolding of `targetEndPos`. -/
theorem targetEndPos_def (xT₀ yT₀ θT ξ₄ : ℝ) :
    targetEndPos xT₀ yT₀ θT ξ₄ =
      planeVec (targetEndX xT₀ θT ξ₄) (targetEndY yT₀ θT ξ₄) :=
  rfl

/-- Parameters of a planar Dubins moving-target interception problem: pursuer initial pose
`(xP₀, yP₀, θP₀)`, target initial pose `(xT₀, yT₀, θT)`, pursuer speed `vP`, target speed `vT`,
and maximum pursuer curvature `a = 1 / R`. -/
@[ext]
structure InterceptionProblem where
  /-- Initial `x`-coordinate of the pursuer. -/
  xP₀ : ℝ
  /-- Initial `y`-coordinate of the pursuer. -/
  yP₀ : ℝ
  /-- Initial heading angle of the pursuer. -/
  θP₀ : ℝ
  /-- Initial `x`-coordinate of the target. -/
  xT₀ : ℝ
  /-- Initial `y`-coordinate of the target. -/
  yT₀ : ℝ
  /-- Constant heading angle of the target. -/
  θT : ℝ
  /-- Constant linear speed of the pursuer. -/
  vP : ℝ
  /-- Constant linear speed of the target. -/
  vT : ℝ
  /-- Maximum curvature `1 / R` of the pursuer. -/
  a : ℝ

/-- Decision variables `ξ = (ξ₁, ξ₂, ξ₃, ξ₄)` of the nonlinear programming interception model,
representing left-turn arc length `ξ₁`, right-turn arc length `ξ₂`, pursuer straight-line length
`ξ₃`, and target straight-line distance `ξ₄`. -/
@[ext]
structure PathLengths where
  /-- Length `ξ₁` of the pursuer's left-turn circular arc. -/
  leftArc : ℝ
  /-- Length `ξ₂` of the pursuer's right-turn circular arc. -/
  rightArc : ℝ
  /-- Length `ξ₃` of the pursuer's straight-line segment. -/
  straight : ℝ
  /-- Distance `ξ₄` traveled by the target along its straight trajectory. -/
  target : ℝ

/-- Combined total distance `f(ξ) = ξ₁ + ξ₂ + ξ₃ + ξ₄` traveled by pursuer and target. -/
def PathLengths.totalLength (ξ : PathLengths) : ℝ :=
  ξ.leftArc + ξ.rightArc + ξ.straight + ξ.target

/-- Definitional unfolding of `PathLengths.totalLength`. -/
theorem PathLengths.totalLength_def (ξ : PathLengths) :
    ξ.totalLength = ξ.leftArc + ξ.rightArc + ξ.straight + ξ.target :=
  rfl

/-- Total path length `ξ₁ + ξ₂ + ξ₃` traveled by the pursuer alone. -/
def PathLengths.pursuerLength (ξ : PathLengths) : ℝ :=
  ξ.leftArc + ξ.rightArc + ξ.straight

/-- Definitional unfolding of `PathLengths.pursuerLength`. -/
theorem PathLengths.pursuerLength_def (ξ : PathLengths) :
    ξ.pursuerLength = ξ.leftArc + ξ.rightArc + ξ.straight :=
  rfl

/-- Interception duration `ξ₄ / vT` along the target trajectory. -/
noncomputable def InterceptionProblem.interceptionDuration
    (prob : InterceptionProblem) (ξ : PathLengths) : ℝ :=
  ξ.target / prob.vT

/-- Definitional unfolding of `InterceptionProblem.interceptionDuration`. -/
theorem InterceptionProblem.interceptionDuration_def
    (prob : InterceptionProblem) (ξ : PathLengths) :
    prob.interceptionDuration ξ = ξ.target / prob.vT :=
  rfl

/-- Horizontal interception constraint residual in the nonlinear programming model. -/
noncomputable def InterceptionProblem.constraintX
    (prob : InterceptionProblem) (ξ : PathLengths) : ℝ :=
  prob.xP₀ - prob.xT₀ +
    (1 / prob.a) * (-Real.sin prob.θP₀ +
      2 * Real.sin (thetaP1 prob.θP₀ prob.a ξ.leftArc) -
      Real.sin (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc)) +
    ξ.straight * Real.cos (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc) -
    ξ.target * Real.cos prob.θT

/-- Definitional unfolding of `InterceptionProblem.constraintX`. -/
theorem InterceptionProblem.constraintX_def
    (prob : InterceptionProblem) (ξ : PathLengths) :
    prob.constraintX ξ =
      prob.xP₀ - prob.xT₀ +
        (1 / prob.a) * (-Real.sin prob.θP₀ +
          2 * Real.sin (thetaP1 prob.θP₀ prob.a ξ.leftArc) -
          Real.sin (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc)) +
        ξ.straight * Real.cos (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc) -
        ξ.target * Real.cos prob.θT :=
  rfl

/-- Vertical interception constraint residual in the nonlinear programming model. -/
noncomputable def InterceptionProblem.constraintY
    (prob : InterceptionProblem) (ξ : PathLengths) : ℝ :=
  prob.yP₀ - prob.yT₀ +
    (1 / prob.a) * (Real.cos prob.θP₀ -
      2 * Real.cos (thetaP1 prob.θP₀ prob.a ξ.leftArc) +
      Real.cos (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc)) +
    ξ.straight * Real.sin (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc) -
    ξ.target * Real.sin prob.θT

/-- Definitional unfolding of `InterceptionProblem.constraintY`. -/
theorem InterceptionProblem.constraintY_def
    (prob : InterceptionProblem) (ξ : PathLengths) :
    prob.constraintY ξ =
      prob.yP₀ - prob.yT₀ +
        (1 / prob.a) * (Real.cos prob.θP₀ -
          2 * Real.cos (thetaP1 prob.θP₀ prob.a ξ.leftArc) +
          Real.cos (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc)) +
        ξ.straight * Real.sin (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc) -
        ξ.target * Real.sin prob.θT :=
  rfl

/-- Equal-travel-time constraint residual `vT * (ξ₁ + ξ₂ + ξ₃) - vP * ξ₄`. -/
def InterceptionProblem.timeSyncResidual (prob : InterceptionProblem) (ξ : PathLengths) : ℝ :=
  prob.vT * ξ.pursuerLength - prob.vP * ξ.target

/-- Definitional unfolding of `InterceptionProblem.timeSyncResidual`. -/
theorem InterceptionProblem.timeSyncResidual_def
    (prob : InterceptionProblem) (ξ : PathLengths) :
    prob.timeSyncResidual ξ = prob.vT * ξ.pursuerLength - prob.vP * ξ.target :=
  rfl

/-- Feasibility predicate for the nonlinear programming moving-target interception model. -/
def InterceptionProblem.IsFeasible (prob : InterceptionProblem) (ξ : PathLengths) : Prop :=
  prob.constraintX ξ = 0 ∧
  prob.constraintY ξ = 0 ∧
  prob.timeSyncResidual ξ = 0 ∧
  0 ≤ ξ.leftArc ∧ 0 ≤ ξ.rightArc ∧ 0 ≤ ξ.straight ∧ 0 ≤ ξ.target

/-- Unfolding characterization of `InterceptionProblem.IsFeasible`. -/
@[simp]
theorem InterceptionProblem.isFeasible_iff (prob : InterceptionProblem) (ξ : PathLengths) :
    prob.IsFeasible ξ ↔
      prob.constraintX ξ = 0 ∧
      prob.constraintY ξ = 0 ∧
      prob.timeSyncResidual ξ = 0 ∧
      0 ≤ ξ.leftArc ∧ 0 ≤ ξ.rightArc ∧ 0 ≤ ξ.straight ∧ 0 ≤ ξ.target :=
  Iff.rfl

/-- Feasibility restricted to `LS + S_T` paths (`ξ₂ = 0`). -/
def InterceptionProblem.IsLSFeasible (prob : InterceptionProblem) (ξ : PathLengths) : Prop :=
  prob.IsFeasible ξ ∧ ξ.rightArc = 0

/-- Unfolding characterization of `InterceptionProblem.IsLSFeasible`. -/
@[simp]
theorem InterceptionProblem.isLSFeasible_iff (prob : InterceptionProblem) (ξ : PathLengths) :
    prob.IsLSFeasible ξ ↔ prob.IsFeasible ξ ∧ ξ.rightArc = 0 :=
  Iff.rfl

/-- Feasibility restricted to `RS + S_T` paths (`ξ₁ = 0`). -/
def InterceptionProblem.IsRSFeasible (prob : InterceptionProblem) (ξ : PathLengths) : Prop :=
  prob.IsFeasible ξ ∧ ξ.leftArc = 0

/-- Unfolding characterization of `InterceptionProblem.IsRSFeasible`. -/
@[simp]
theorem InterceptionProblem.isRSFeasible_iff (prob : InterceptionProblem) (ξ : PathLengths) :
    prob.IsRSFeasible ξ ↔ prob.IsFeasible ξ ∧ ξ.leftArc = 0 :=
  Iff.rfl

/-- Global optimality predicate for the nonlinear programming interception model: `ξ` is feasible
and minimizes `PathLengths.totalLength` over all feasible `PathLengths`. -/
def InterceptionProblem.IsOptimal (prob : InterceptionProblem) (ξ : PathLengths) : Prop :=
  prob.IsFeasible ξ ∧ IsMinOn PathLengths.totalLength {η | prob.IsFeasible η} ξ

/-- Unfolding characterization of `InterceptionProblem.IsOptimal`. -/
@[simp]
theorem InterceptionProblem.isOptimal_iff (prob : InterceptionProblem) (ξ : PathLengths) :
    prob.IsOptimal ξ ↔
      prob.IsFeasible ξ ∧ IsMinOn PathLengths.totalLength {η | prob.IsFeasible η} ξ :=
  Iff.rfl

/-- Equivalence between NLP feasibility and planar coincidence of pursuer and target terminal
positions at equal travel time (`ξ.pursuerLength / prob.vP = ξ.target / prob.vT`) when
`prob.vP ≠ 0` and `prob.vT ≠ 0`. -/
theorem isFeasible_iff_coincidence_and_equal_time (prob : InterceptionProblem) (ξ : PathLengths)
    (hvP : prob.vP ≠ 0) (hvT : prob.vT ≠ 0) :
    prob.IsFeasible ξ ↔
      pursuerEndPos prob.xP₀ prob.yP₀ prob.θP₀ prob.a ξ.leftArc ξ.rightArc ξ.straight =
        targetEndPos prob.xT₀ prob.yT₀ prob.θT ξ.target ∧
      ξ.pursuerLength / prob.vP = ξ.target / prob.vT ∧
      0 ≤ ξ.leftArc ∧ 0 ≤ ξ.rightArc ∧ 0 ≤ ξ.straight ∧ 0 ≤ ξ.target := by
  simp only [InterceptionProblem.IsFeasible, InterceptionProblem.constraintX,
    InterceptionProblem.constraintY, InterceptionProblem.timeSyncResidual,
    pursuerEndPos, targetEndPos, pursuerEndX, pursuerEndY, targetEndX, targetEndY]
  have hvec :
      planeVec (prob.xP₀ + (1 / prob.a) * (-Real.sin prob.θP₀ +
        2 * Real.sin (thetaP1 prob.θP₀ prob.a ξ.leftArc) -
        Real.sin (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc)) +
        ξ.straight * Real.cos (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc))
        (prob.yP₀ + (1 / prob.a) * (Real.cos prob.θP₀ -
        2 * Real.cos (thetaP1 prob.θP₀ prob.a ξ.leftArc) +
        Real.cos (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc)) +
        ξ.straight * Real.sin (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc)) =
      planeVec (prob.xT₀ + ξ.target * Real.cos prob.θT)
        (prob.yT₀ + ξ.target * Real.sin prob.θT) ↔
      (prob.xP₀ - prob.xT₀ + (1 / prob.a) * (-Real.sin prob.θP₀ +
        2 * Real.sin (thetaP1 prob.θP₀ prob.a ξ.leftArc) -
        Real.sin (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc)) +
        ξ.straight * Real.cos (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc) -
        ξ.target * Real.cos prob.θT = 0) ∧
      (prob.yP₀ - prob.yT₀ + (1 / prob.a) * (Real.cos prob.θP₀ -
        2 * Real.cos (thetaP1 prob.θP₀ prob.a ξ.leftArc) +
        Real.cos (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc)) +
        ξ.straight * Real.sin (thetaP2 prob.θP₀ prob.a ξ.leftArc ξ.rightArc) -
        ξ.target * Real.sin prob.θT = 0) := by
    constructor
    · intro h
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
      simp only [planeVec_zero, planeVec_one] at h0 h1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx, hy⟩
      rw [one_div] at hx hy
      ext i
      fin_cases i
      · simp; linarith
      · simp; linarith
  have htime : prob.vT * ξ.pursuerLength - prob.vP * ξ.target = 0 ↔
      ξ.pursuerLength / prob.vP = ξ.target / prob.vT := by
    rw [sub_eq_zero, div_eq_div_iff hvP hvT]
    constructor <;> intro h <;> linarith
  rw [hvec, htime]
  tauto

/-- For any feasible solution `ξ` of a problem with `vP ≠ 0` and `vT ≠ 0`, the combined total
path length `totalLength ξ` is proportional to the pursuer path length `pursuerLength ξ` and to
the interception duration `interceptionDuration prob ξ`. -/
theorem totalLength_proportional_of_isFeasible {prob : InterceptionProblem} {ξ : PathLengths}
    (hvP : prob.vP ≠ 0) (hvT : prob.vT ≠ 0) (hfeas : prob.IsFeasible ξ) :
    ξ.totalLength = (1 + prob.vT / prob.vP) * ξ.pursuerLength ∧
    ξ.totalLength = (prob.vP + prob.vT) * prob.interceptionDuration ξ := by
  obtain ⟨_, _, hsync, _⟩ := hfeas
  simp only [InterceptionProblem.timeSyncResidual] at hsync
  have htarget : ξ.target = (prob.vT / prob.vP) * ξ.pursuerLength := by
    field_simp [hvP]
    linarith
  have hpursuer : ξ.pursuerLength = (prob.vP / prob.vT) * ξ.target := by
    field_simp [hvT]
    linarith
  refine ⟨?_, ?_⟩
  · calc
      ξ.totalLength = ξ.pursuerLength + ξ.target := by
        simp only [PathLengths.totalLength, PathLengths.pursuerLength]
      _ = ξ.pursuerLength + (prob.vT / prob.vP) * ξ.pursuerLength := by rw [htarget]
      _ = (1 + prob.vT / prob.vP) * ξ.pursuerLength := by ring
  · calc
      ξ.totalLength = ξ.pursuerLength + ξ.target := by
        simp only [PathLengths.totalLength, PathLengths.pursuerLength]
      _ = (prob.vP / prob.vT) * ξ.target + ξ.target := by rw [hpursuer]
      _ = (prob.vP + prob.vT) * (ξ.target / prob.vT) := by field_simp [hvT]
      _ = (prob.vP + prob.vT) * prob.interceptionDuration ξ := rfl

/-- Minimizing combined path length `totalLength` over the feasible set is equivalent to
minimizing pursuer path length `pursuerLength` and equivalent to minimizing interception
duration `interceptionDuration` whenever `0 < prob.vP` and `0 < prob.vT`. -/
theorem isOptimal_iff_min_pursuerLength_and_duration (prob : InterceptionProblem) (ξ : PathLengths)
    (hvP : 0 < prob.vP) (hvT : 0 < prob.vT) :
    (prob.IsOptimal ξ ↔
      prob.IsFeasible ξ ∧ IsMinOn PathLengths.pursuerLength {η | prob.IsFeasible η} ξ) ∧
    (prob.IsOptimal ξ ↔
      prob.IsFeasible ξ ∧ IsMinOn prob.interceptionDuration {η | prob.IsFeasible η} ξ) := by
  have hc1 : 0 < 1 + prob.vT / prob.vP := by positivity
  have hc2 : 0 < prob.vP + prob.vT := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨hξ, hmin⟩
    refine ⟨hξ, fun η hη ↦ ?_⟩
    have hle : ξ.totalLength ≤ η.totalLength := hmin hη
    rw [(totalLength_proportional_of_isFeasible hvP.ne' hvT.ne' hξ).1,
      (totalLength_proportional_of_isFeasible hvP.ne' hvT.ne' hη).1] at hle
    exact le_of_mul_le_mul_left hle hc1
  · rintro ⟨hξ, hmin⟩
    refine ⟨hξ, fun η hη ↦ ?_⟩
    have hle : ξ.pursuerLength ≤ η.pursuerLength := hmin hη
    change ξ.totalLength ≤ η.totalLength
    rw [(totalLength_proportional_of_isFeasible hvP.ne' hvT.ne' hξ).1,
      (totalLength_proportional_of_isFeasible hvP.ne' hvT.ne' hη).1]
    exact mul_le_mul_of_nonneg_left hle hc1.le
  · rintro ⟨hξ, hmin⟩
    refine ⟨hξ, fun η hη ↦ ?_⟩
    have hle : ξ.totalLength ≤ η.totalLength := hmin hη
    rw [(totalLength_proportional_of_isFeasible hvP.ne' hvT.ne' hξ).2,
      (totalLength_proportional_of_isFeasible hvP.ne' hvT.ne' hη).2] at hle
    exact le_of_mul_le_mul_left hle hc2
  · rintro ⟨hξ, hmin⟩
    refine ⟨hξ, fun η hη ↦ ?_⟩
    have hle : prob.interceptionDuration ξ ≤ prob.interceptionDuration η := hmin hη
    change ξ.totalLength ≤ η.totalLength
    rw [(totalLength_proportional_of_isFeasible hvP.ne' hvT.ne' hξ).2,
      (totalLength_proportional_of_isFeasible hvP.ne' hvT.ne' hη).2]
    exact mul_le_mul_of_nonneg_left hle hc2.le

/-- Helper: positive root `s ≥ 0` solving `(Δx + r * s * cos θT)^2 + (Δy + r * s * sin θT)^2 = s^2`
when `0 ≤ r < 1`. -/
private noncomputable def radialCatchupRoot (Δx Δy θT r : ℝ) : ℝ :=
  let b := r * (Δx * Real.cos θT + Δy * Real.sin θT)
  let c := Δx ^ 2 + Δy ^ 2
  let α := 1 - r ^ 2
  (b + √(b ^ 2 + α * c)) / α

private theorem radialCatchupRoot_nonneg {Δx Δy θT r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ radialCatchupRoot Δx Δy θT r := by
  dsimp only [radialCatchupRoot]
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  refine div_nonneg ?_ hα.le
  have hc : 0 ≤ Δx ^ 2 + Δy ^ 2 := by positivity
  have habs : |r * (Δx * Real.cos θT + Δy * Real.sin θT)| ≤
      √((r * (Δx * Real.cos θT + Δy * Real.sin θT)) ^ 2 + (1 - r ^ 2) * (Δx ^ 2 + Δy ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith [neg_abs_le (r * (Δx * Real.cos θT + Δy * Real.sin θT))]

private theorem radialCatchupRoot_spec {Δx Δy θT r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let s := radialCatchupRoot Δx Δy θT r
    (Δx + r * s * Real.cos θT) ^ 2 + (Δy + r * s * Real.sin θT) ^ 2 = s ^ 2 := by
  dsimp only [radialCatchupRoot]
  set b := r * (Δx * Real.cos θT + Δy * Real.sin θT)
  set c := Δx ^ 2 + Δy ^ 2
  set α := 1 - r ^ 2
  have hα : 0 < α := by dsimp only [α]; nlinarith
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hdisc : 0 ≤ b ^ 2 + α * c := by positivity
  set s := (b + √(b ^ 2 + α * c)) / α
  have hroot : α * s ^ 2 - 2 * b * s - c = 0 := by
    have hsq_rt : √(b ^ 2 + α * c) ^ 2 = b ^ 2 + α * c := Real.sq_sqrt hdisc
    calc
      α * ((b + √(b ^ 2 + α * c)) / α) ^ 2 - 2 * b * ((b + √(b ^ 2 + α * c)) / α) - c
        = ((b + √(b ^ 2 + α * c)) ^ 2 - 2 * b * (b + √(b ^ 2 + α * c)) - α * c) / α := by
          field_simp [hα.ne']
      _ = (√(b ^ 2 + α * c) ^ 2 - (b ^ 2 + α * c)) / α := by ring
      _ = 0 := by rw [hsq_rt, sub_self, zero_div]
  have hcs : Real.cos θT ^ 2 + Real.sin θT ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hexp : (Δx + r * s * Real.cos θT) ^ 2 + (Δy + r * s * Real.sin θT) ^ 2 - s ^ 2 =
      -(α * s ^ 2 - 2 * b * s - c) := by
    dsimp only [α, b, c]
    calc
      (Δx + r * s * Real.cos θT) ^ 2 + (Δy + r * s * Real.sin θT) ^ 2 - s ^ 2
        = Δx ^ 2 + Δy ^ 2 + 2 * (r * (Δx * Real.cos θT + Δy * Real.sin θT)) * s +
            r ^ 2 * s ^ 2 * (Real.cos θT ^ 2 + Real.sin θT ^ 2) - s ^ 2 := by ring
      _ = -((1 - r ^ 2) * s ^ 2 - 2 * (r * (Δx * Real.cos θT + Δy * Real.sin θT)) * s -
            (Δx ^ 2 + Δy ^ 2)) := by rw [hcs]; ring
  linarith

private theorem continuous_radialCatchupRoot {Δx Δy : ℝ → ℝ} {θT r : ℝ}
    (hΔx : Continuous Δx) (hΔy : Continuous Δy) :
    Continuous (fun ψ ↦ radialCatchupRoot (Δx ψ) (Δy ψ) θT r) := by
  unfold radialCatchupRoot
  fun_prop

/-- Shared single-turn (`σ = 1` for left turn, `σ = -1` for right turn) straight-line
interception existence lemma when `0 < prob.a` and `0 < prob.vT < prob.vP`. -/
private theorem exists_singleTurn_interception (prob : InterceptionProblem) (σ : ℝ)
    (hσ : σ ^ 2 = 1) (ha : 0 < prob.a) (hvT : 0 < prob.vT) (hspeed : prob.vT < prob.vP) :
    ∃ ξTurn ≥ 0, ∃ ξStraight ≥ 0, ∃ ξTarget ≥ 0,
      prob.xP₀ + (σ / prob.a) * (Real.sin (prob.θP₀ + σ * (prob.a * ξTurn)) - Real.sin prob.θP₀) +
        ξStraight * Real.cos (prob.θP₀ + σ * (prob.a * ξTurn)) =
        prob.xT₀ + ξTarget * Real.cos prob.θT ∧
      prob.yP₀ - (σ / prob.a) * (Real.cos (prob.θP₀ + σ * (prob.a * ξTurn)) - Real.cos prob.θP₀) +
        ξStraight * Real.sin (prob.θP₀ + σ * (prob.a * ξTurn)) =
        prob.yT₀ + ξTarget * Real.sin prob.θT ∧
      prob.vT * (ξTurn + ξStraight) - prob.vP * ξTarget = 0 := by
  have hvP : 0 < prob.vP := hvT.trans hspeed
  have hr_pos : 0 < prob.vT / prob.vP := div_pos hvT hvP
  have hr_lt : prob.vT / prob.vP < 1 := (div_lt_one hvP).2 hspeed
  have hσ_cases : σ = 1 ∨ σ = -1 := sq_eq_one_iff.1 hσ
  have hσ_abs : |σ| = 1 := by rcases hσ_cases with rfl | rfl <;> norm_num
  let arcX : ℝ → ℝ := fun ψ ↦
    prob.xP₀ + (σ / prob.a) * (Real.sin (prob.θP₀ + σ * ψ) - Real.sin prob.θP₀)
  let arcY : ℝ → ℝ := fun ψ ↦
    prob.yP₀ - (σ / prob.a) * (Real.cos (prob.θP₀ + σ * ψ) - Real.cos prob.θP₀)
  let Δx₀ : ℝ → ℝ := fun ψ ↦
    prob.xT₀ + (prob.vT / prob.vP) * (ψ / prob.a) * Real.cos prob.θT - arcX ψ
  let Δy₀ : ℝ → ℝ := fun ψ ↦
    prob.yT₀ + (prob.vT / prob.vP) * (ψ / prob.a) * Real.sin prob.θT - arcY ψ
  let sCont : ℝ → ℝ := fun ψ ↦ radialCatchupRoot (Δx₀ ψ) (Δy₀ ψ) prob.θT (prob.vT / prob.vP)
  have hsCont_cont : Continuous sCont :=
    continuous_radialCatchupRoot (by unfold Δx₀ arcX; fun_prop) (by unfold Δy₀ arcY; fun_prop)
  have hsCont_nonneg : ∀ ψ : ℝ, 0 ≤ sCont ψ := fun ψ ↦
    radialCatchupRoot_nonneg hr_pos.le hr_lt
  let dxFun : ℝ → ℝ := fun ψ ↦
    prob.xT₀ + (prob.vT / prob.vP) * (ψ / prob.a + sCont ψ) * Real.cos prob.θT - arcX ψ
  let dyFun : ℝ → ℝ := fun ψ ↦
    prob.yT₀ + (prob.vT / prob.vP) * (ψ / prob.a + sCont ψ) * Real.sin prob.θT - arcY ψ
  have hsCont_quad : ∀ ψ : ℝ, dxFun ψ ^ 2 + dyFun ψ ^ 2 = sCont ψ ^ 2 := by
    intro ψ
    have hsp := radialCatchupRoot_spec (Δx := Δx₀ ψ) (Δy := Δy₀ ψ) (θT := prob.θT)
      hr_pos.le hr_lt
    have hx : dxFun ψ = Δx₀ ψ + (prob.vT / prob.vP) * sCont ψ * Real.cos prob.θT := by
      dsimp only [dxFun, Δx₀, sCont]; ring
    have hy : dyFun ψ = Δy₀ ψ + (prob.vT / prob.vP) * sCont ψ * Real.sin prob.θT := by
      dsimp only [dyFun, Δy₀, sCont]; ring
    rw [hx, hy]
    exact hsp
  let hcross : ℝ → ℝ := fun ψ ↦
    Real.sin (prob.θP₀ + σ * ψ) * dxFun ψ - Real.cos (prob.θP₀ + σ * ψ) * dyFun ψ
  let hdot : ℝ → ℝ := fun ψ ↦
    Real.cos (prob.θP₀ + σ * ψ) * dxFun ψ + Real.sin (prob.θP₀ + σ * ψ) * dyFun ψ
  have hcross_cont : Continuous hcross := by
    unfold hcross dxFun dyFun arcX arcY
    fun_prop
  have hpyth : ∀ ψ : ℝ, hdot ψ ^ 2 + hcross ψ ^ 2 = sCont ψ ^ 2 := by
    intro ψ
    have hq := hsCont_quad ψ
    calc
      hdot ψ ^ 2 + hcross ψ ^ 2
        = (Real.cos (prob.θP₀ + σ * ψ) ^ 2 + Real.sin (prob.θP₀ + σ * ψ) ^ 2) *
            (dxFun ψ ^ 2 + dyFun ψ ^ 2) := by dsimp only [hdot, hcross]; ring
      _ = 1 * sCont ψ ^ 2 := by rw [Real.cos_sq_add_sin_sq, hq]
      _ = sCont ψ ^ 2 := one_mul _
  let C₀ : ℝ := |prob.xT₀ - prob.xP₀| + |prob.yT₀ - prob.yP₀| + 4 / prob.a
  have hpar_bound : ∀ ψ : ℝ,
      (prob.vT / prob.vP) * (ψ / prob.a) - C₀ ≤
        dxFun ψ * Real.cos prob.θT + dyFun ψ * Real.sin prob.θT := by
    intro ψ
    have hsin_le : |Real.sin (prob.θP₀ + σ * ψ) - Real.sin prob.θP₀| ≤ 2 := by
      have h1 := abs_sub (Real.sin (prob.θP₀ + σ * ψ)) (Real.sin prob.θP₀)
      have h2 := Real.abs_sin_le_one (prob.θP₀ + σ * ψ)
      have h3 := Real.abs_sin_le_one prob.θP₀
      linarith
    have hcos_le : |Real.cos (prob.θP₀ + σ * ψ) - Real.cos prob.θP₀| ≤ 2 := by
      have h1 := abs_sub (Real.cos (prob.θP₀ + σ * ψ)) (Real.cos prob.θP₀)
      have h2 := Real.abs_cos_le_one (prob.θP₀ + σ * ψ)
      have h3 := Real.abs_cos_le_one prob.θP₀
      linarith
    have hax : |arcX ψ - prob.xP₀| ≤ 2 / prob.a := by
      have heq : |arcX ψ - prob.xP₀| =
          (1 / prob.a) * |Real.sin (prob.θP₀ + σ * ψ) - Real.sin prob.θP₀| := by
        have hsub : arcX ψ - prob.xP₀ =
            (σ / prob.a) * (Real.sin (prob.θP₀ + σ * ψ) - Real.sin prob.θP₀) := by
          dsimp only [arcX]; ring
        rw [hsub, abs_mul, abs_div, hσ_abs, abs_of_pos ha]
      have hmul : (1 / prob.a) * |Real.sin (prob.θP₀ + σ * ψ) - Real.sin prob.θP₀| ≤
          (1 / prob.a) * 2 :=
        mul_le_mul_of_nonneg_left hsin_le (by positivity)
      linarith [show (1 / prob.a) * 2 = 2 / prob.a by ring]
    have hay : |arcY ψ - prob.yP₀| ≤ 2 / prob.a := by
      have heq : |arcY ψ - prob.yP₀| =
          (1 / prob.a) * |Real.cos (prob.θP₀ + σ * ψ) - Real.cos prob.θP₀| := by
        have hsub : arcY ψ - prob.yP₀ =
            -((σ / prob.a) * (Real.cos (prob.θP₀ + σ * ψ) - Real.cos prob.θP₀)) := by
          dsimp only [arcY]; ring
        rw [hsub, abs_neg, abs_mul, abs_div, hσ_abs, abs_of_pos ha]
      have hmul : (1 / prob.a) * |Real.cos (prob.θP₀ + σ * ψ) - Real.cos prob.θP₀| ≤
          (1 / prob.a) * 2 :=
        mul_le_mul_of_nonneg_left hcos_le (by positivity)
      linarith [show (1 / prob.a) * 2 = 2 / prob.a by ring]
    have hdiffx : |prob.xT₀ - arcX ψ| ≤ |prob.xT₀ - prob.xP₀| + 2 / prob.a := by
      have : prob.xT₀ - arcX ψ = (prob.xT₀ - prob.xP₀) - (arcX ψ - prob.xP₀) := by ring
      rw [this]
      linarith [abs_sub (prob.xT₀ - prob.xP₀) (arcX ψ - prob.xP₀)]
    have hdiffy : |prob.yT₀ - arcY ψ| ≤ |prob.yT₀ - prob.yP₀| + 2 / prob.a := by
      have : prob.yT₀ - arcY ψ = (prob.yT₀ - prob.yP₀) - (arcY ψ - prob.yP₀) := by ring
      rw [this]
      linarith [abs_sub (prob.yT₀ - prob.yP₀) (arcY ψ - prob.yP₀)]
    have hx_term :
        -(|prob.xT₀ - prob.xP₀| + 2 / prob.a) ≤ (prob.xT₀ - arcX ψ) * Real.cos prob.θT := by
      have habs :
          |(prob.xT₀ - arcX ψ) * Real.cos prob.θT| ≤ |prob.xT₀ - prob.xP₀| + 2 / prob.a := by
        rw [abs_mul]
        calc
          |prob.xT₀ - arcX ψ| * |Real.cos prob.θT|
            ≤ |prob.xT₀ - arcX ψ| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one prob.θT) (abs_nonneg _)
          _ = |prob.xT₀ - arcX ψ| := mul_one _
          _ ≤ |prob.xT₀ - prob.xP₀| + 2 / prob.a := hdiffx
      linarith [neg_abs_le ((prob.xT₀ - arcX ψ) * Real.cos prob.θT)]
    have hy_term :
        -(|prob.yT₀ - prob.yP₀| + 2 / prob.a) ≤ (prob.yT₀ - arcY ψ) * Real.sin prob.θT := by
      have habs :
          |(prob.yT₀ - arcY ψ) * Real.sin prob.θT| ≤ |prob.yT₀ - prob.yP₀| + 2 / prob.a := by
        rw [abs_mul]
        calc
          |prob.yT₀ - arcY ψ| * |Real.sin prob.θT|
            ≤ |prob.yT₀ - arcY ψ| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one prob.θT) (abs_nonneg _)
          _ = |prob.yT₀ - arcY ψ| := mul_one _
          _ ≤ |prob.yT₀ - prob.yP₀| + 2 / prob.a := hdiffy
      linarith [neg_abs_le ((prob.yT₀ - arcY ψ) * Real.sin prob.θT)]
    have hcs : Real.cos prob.θT ^ 2 + Real.sin prob.θT ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hs_nonneg : 0 ≤ (prob.vT / prob.vP) * sCont ψ := mul_nonneg hr_pos.le (hsCont_nonneg ψ)
    have hdecomp : dxFun ψ * Real.cos prob.θT + dyFun ψ * Real.sin prob.θT =
        (prob.xT₀ - arcX ψ) * Real.cos prob.θT + (prob.yT₀ - arcY ψ) * Real.sin prob.θT +
          (prob.vT / prob.vP) * (ψ / prob.a) + (prob.vT / prob.vP) * sCont ψ := by
      dsimp only [dxFun, dyFun]
      calc
        (prob.xT₀ + (prob.vT / prob.vP) * (ψ / prob.a + sCont ψ) * Real.cos prob.θT - arcX ψ) *
              Real.cos prob.θT +
            (prob.yT₀ + (prob.vT / prob.vP) * (ψ / prob.a + sCont ψ) * Real.sin prob.θT - arcY ψ) *
              Real.sin prob.θT
          = (prob.xT₀ - arcX ψ) * Real.cos prob.θT + (prob.yT₀ - arcY ψ) * Real.sin prob.θT +
              (prob.vT / prob.vP) * (ψ / prob.a + sCont ψ) *
                (Real.cos prob.θT ^ 2 + Real.sin prob.θT ^ 2) := by ring
        _ = (prob.xT₀ - arcX ψ) * Real.cos prob.θT + (prob.yT₀ - arcY ψ) * Real.sin prob.θT +
              (prob.vT / prob.vP) * (ψ / prob.a) + (prob.vT / prob.vP) * sCont ψ := by
            rw [hcs]; ring
    dsimp only [C₀]
    linarith [show 2 / prob.a + 2 / prob.a = 4 / prob.a by ring]
  let baseAngle : ℝ := σ * (prob.θT - σ * (Real.pi / 2) - prob.θP₀)
  let boundΨ : ℝ := max 0 ((C₀ + 1) * prob.a / (prob.vT / prob.vP))
  obtain ⟨k, hk⟩ := exists_int_gt ((boundΨ - baseAngle) / (2 * Real.pi))
  have h2pi : 0 < 2 * Real.pi := by positivity
  let ψ₁ : ℝ := baseAngle + 2 * Real.pi * (k : ℝ)
  have hψ₁_ge_bound : boundΨ ≤ ψ₁ := by
    have hmul : boundΨ - baseAngle < 2 * Real.pi * (k : ℝ) := by
      have := (div_lt_iff₀ h2pi).1 hk
      linarith
    dsimp only [ψ₁]
    linarith
  have hψ₁_nonneg : 0 ≤ ψ₁ := (le_max_left _ _).trans hψ₁_ge_bound
  have hpar_pos :
      ∀ ψ : ℝ, ψ₁ ≤ ψ → 1 ≤ dxFun ψ * Real.cos prob.θT + dyFun ψ * Real.sin prob.θT := by
    intro ψ hψ
    have h1 : (C₀ + 1) * prob.a / (prob.vT / prob.vP) ≤ ψ :=
      ((le_max_right _ _).trans hψ₁_ge_bound).trans hψ
    have h2 : C₀ + 1 ≤ (prob.vT / prob.vP) * (ψ / prob.a) := by
      have hmul : (C₀ + 1) * prob.a ≤ ψ * (prob.vT / prob.vP) := (div_le_iff₀ hr_pos).1 h1
      have hdiv : C₀ + 1 ≤ (ψ * (prob.vT / prob.vP)) / prob.a := (le_div_iff₀ ha).2 hmul
      linarith [show (prob.vT / prob.vP) * (ψ / prob.a) =
        (ψ * (prob.vT / prob.vP)) / prob.a by ring]
    linarith [hpar_bound ψ]
  have hangle_shift : ∀ δ : ℝ,
      prob.θP₀ + σ * (ψ₁ + δ) = prob.θT + σ * (δ - Real.pi / 2) + 2 * Real.pi * (σ * (k : ℝ)) := by
    intro δ
    dsimp only [ψ₁, baseAngle]
    rcases hσ_cases with rfl | rfl <;> ring
  have hperiod : ∀ θ : ℝ,
      Real.sin (θ + 2 * Real.pi * (σ * (k : ℝ))) = Real.sin θ ∧
      Real.cos (θ + 2 * Real.pi * (σ * (k : ℝ))) = Real.cos θ := by
    intro θ
    rcases hσ_cases with rfl | rfl
    · simp only [one_mul]
      have heq : θ + 2 * Real.pi * (k : ℝ) = θ + (k : ℝ) * (2 * Real.pi) := by ring
      rw [heq]
      exact ⟨Real.sin_add_int_mul_two_pi θ k, Real.cos_add_int_mul_two_pi θ k⟩
    · simp only [neg_one_mul]
      have heq : θ + 2 * Real.pi * -(k : ℝ) = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [heq]
      exact ⟨Real.sin_add_int_mul_two_pi θ (-k), Real.cos_add_int_mul_two_pi θ (-k)⟩
  have hcross_ψ₁ :
      hcross ψ₁ = -σ * (dxFun ψ₁ * Real.cos prob.θT + dyFun ψ₁ * Real.sin prob.θT) := by
    have hang := hangle_shift 0
    rw [add_zero] at hang
    have hp := hperiod (prob.θT + σ * (0 - Real.pi / 2))
    dsimp only [hcross]
    rw [hang, hp.1, hp.2]
    rcases hσ_cases with rfl | rfl
    · have hs : Real.sin (prob.θT + 1 * (0 - Real.pi / 2)) = -Real.cos prob.θT := by
        have : prob.θT + 1 * (0 - Real.pi / 2) = prob.θT - Real.pi / 2 := by ring
        rw [this, Real.sin_sub_pi_div_two]
      have hc : Real.cos (prob.θT + 1 * (0 - Real.pi / 2)) = Real.sin prob.θT := by
        have : prob.θT + 1 * (0 - Real.pi / 2) = prob.θT - Real.pi / 2 := by ring
        rw [this, Real.cos_sub_pi_div_two]
      rw [hs, hc]; ring
    · have hs : Real.sin (prob.θT + -1 * (0 - Real.pi / 2)) = Real.cos prob.θT := by
        have : prob.θT + -1 * (0 - Real.pi / 2) = prob.θT + Real.pi / 2 := by ring
        rw [this, Real.sin_add_pi_div_two]
      have hc : Real.cos (prob.θT + -1 * (0 - Real.pi / 2)) = -Real.sin prob.θT := by
        have : prob.θT + -1 * (0 - Real.pi / 2) = prob.θT + Real.pi / 2 := by ring
        rw [this, Real.cos_add_pi_div_two]
      rw [hs, hc]; ring
  have hcross_ψ₂ : hcross (ψ₁ + Real.pi) =
      σ * (dxFun (ψ₁ + Real.pi) * Real.cos prob.θT + dyFun (ψ₁ + Real.pi) * Real.sin prob.θT) := by
    have hang := hangle_shift Real.pi
    have hp := hperiod (prob.θT + σ * (Real.pi - Real.pi / 2))
    dsimp only [hcross]
    rw [hang, hp.1, hp.2]
    rcases hσ_cases with rfl | rfl
    · have hs : Real.sin (prob.θT + 1 * (Real.pi - Real.pi / 2)) = Real.cos prob.θT := by
        have : prob.θT + 1 * (Real.pi - Real.pi / 2) = prob.θT + Real.pi / 2 := by ring
        rw [this, Real.sin_add_pi_div_two]
      have hc : Real.cos (prob.θT + 1 * (Real.pi - Real.pi / 2)) = -Real.sin prob.θT := by
        have : prob.θT + 1 * (Real.pi - Real.pi / 2) = prob.θT + Real.pi / 2 := by ring
        rw [this, Real.cos_add_pi_div_two]
      rw [hs, hc]; ring
    · have hs : Real.sin (prob.θT + -1 * (Real.pi - Real.pi / 2)) = -Real.cos prob.θT := by
        have : prob.θT + -1 * (Real.pi - Real.pi / 2) = prob.θT - Real.pi / 2 := by ring
        rw [this, Real.sin_sub_pi_div_two]
      have hc : Real.cos (prob.θT + -1 * (Real.pi - Real.pi / 2)) = Real.sin prob.θT := by
        have : prob.θT + -1 * (Real.pi - Real.pi / 2) = prob.θT - Real.pi / 2 := by ring
        rw [this, Real.cos_sub_pi_div_two]
      rw [hs, hc]; ring
  have hψ₁_le_ψ₂ : ψ₁ ≤ ψ₁ + Real.pi := by linarith [Real.pi_pos]
  have hp1 : 1 ≤ dxFun ψ₁ * Real.cos prob.θT + dyFun ψ₁ * Real.sin prob.θT :=
    hpar_pos ψ₁ le_rfl
  have hp2 :
      1 ≤ dxFun (ψ₁ + Real.pi) * Real.cos prob.θT + dyFun (ψ₁ + Real.pi) * Real.sin prob.θT :=
    hpar_pos (ψ₁ + Real.pi) hψ₁_le_ψ₂
  obtain ⟨ψstar, hψstar_mem, hcross_zero⟩ :
      ∃ ψstar ∈ Set.Icc ψ₁ (ψ₁ + Real.pi), hcross ψstar = 0 := by
    rcases hσ_cases with rfl | rfl
    · have hlo : hcross ψ₁ ≤ 0 := by rw [hcross_ψ₁]; linarith
      have hhi : 0 ≤ hcross (ψ₁ + Real.pi) := by rw [hcross_ψ₂]; linarith
      exact intermediate_value_Icc hψ₁_le_ψ₂ hcross_cont.continuousOn ⟨hlo, hhi⟩
    · have hhi : 0 ≤ hcross ψ₁ := by rw [hcross_ψ₁]; linarith
      have hlo : hcross (ψ₁ + Real.pi) ≤ 0 := by rw [hcross_ψ₂]; linarith
      exact intermediate_value_Icc' hψ₁_le_ψ₂ hcross_cont.continuousOn ⟨hlo, hhi⟩
  let δstar : ℝ := ψstar - ψ₁
  have hδstar_mem : δstar ∈ Set.Icc 0 Real.pi :=
    ⟨sub_nonneg.2 hψstar_mem.1, sub_le_iff_le_add'.2 hψstar_mem.2⟩
  have hcos_rel : Real.cos (prob.θP₀ + σ * ψstar - prob.θT) = Real.sin δstar := by
    have hang : prob.θP₀ + σ * ψstar - prob.θT =
        σ * (δstar - Real.pi / 2) + 2 * Real.pi * (σ * (k : ℝ)) := by
      have : ψstar = ψ₁ + δstar := by dsimp only [δstar]; ring
      rw [this, hangle_shift δstar]
      ring
    rw [hang, (hperiod (σ * (δstar - Real.pi / 2))).2]
    rcases hσ_cases with rfl | rfl
    · simp only [one_mul, Real.cos_sub_pi_div_two]
    · simp only [neg_one_mul, Real.cos_neg, Real.cos_sub_pi_div_two]
  have hsin_δ_nonneg : 0 ≤ Real.sin δstar := Real.sin_nonneg_of_mem_Icc hδstar_mem
  have hpar_star : 1 ≤ dxFun ψstar * Real.cos prob.θT + dyFun ψstar * Real.sin prob.θT :=
    hpar_pos ψstar hψstar_mem.1
  have hdot_nonneg : 0 ≤ hdot ψstar := by
    have hcs := Real.cos_sq_add_sin_sq (prob.θP₀ + σ * ψstar)
    have hid : Real.cos (prob.θP₀ + σ * ψstar - prob.θT) * hdot ψstar +
        Real.sin (prob.θP₀ + σ * ψstar - prob.θT) * hcross ψstar =
        dxFun ψstar * Real.cos prob.θT + dyFun ψstar * Real.sin prob.θT := by
      rw [Real.cos_sub, Real.sin_sub]
      dsimp only [hdot, hcross]
      calc
        (Real.cos (prob.θP₀ + σ * ψstar) * Real.cos prob.θT +
            Real.sin (prob.θP₀ + σ * ψstar) * Real.sin prob.θT) *
          (Real.cos (prob.θP₀ + σ * ψstar) * dxFun ψstar +
            Real.sin (prob.θP₀ + σ * ψstar) * dyFun ψstar) +
        (Real.sin (prob.θP₀ + σ * ψstar) * Real.cos prob.θT -
            Real.cos (prob.θP₀ + σ * ψstar) * Real.sin prob.θT) *
          (Real.sin (prob.θP₀ + σ * ψstar) * dxFun ψstar -
            Real.cos (prob.θP₀ + σ * ψstar) * dyFun ψstar)
          = (Real.cos (prob.θP₀ + σ * ψstar) ^ 2 + Real.sin (prob.θP₀ + σ * ψstar) ^ 2) *
              (dxFun ψstar * Real.cos prob.θT + dyFun ψstar * Real.sin prob.θT) := by ring
        _ = dxFun ψstar * Real.cos prob.θT + dyFun ψstar * Real.sin prob.θT := by
            rw [hcs, one_mul]
    rw [hcross_zero, mul_zero, add_zero, hcos_rel] at hid
    by_contra hneg
    push Not at hneg
    have hle : Real.sin δstar * hdot ψstar ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hsin_δ_nonneg hneg.le
    linarith
  have hdot_eq : hdot ψstar = sCont ψstar := by
    have hpy := hpyth ψstar
    rw [hcross_zero] at hpy
    have hsq : hdot ψstar ^ 2 = sCont ψstar ^ 2 := by linarith
    have habs : |hdot ψstar| = |sCont ψstar| := (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq
    rwa [abs_of_nonneg hdot_nonneg, abs_of_nonneg (hsCont_nonneg ψstar)] at habs
  have hdx_eq : dxFun ψstar = sCont ψstar * Real.cos (prob.θP₀ + σ * ψstar) := by
    set αstar := prob.θP₀ + σ * ψstar
    have hid : Real.cos αstar * hdot ψstar + Real.sin αstar * hcross ψstar = dxFun ψstar := by
      have hcs := Real.cos_sq_add_sin_sq αstar
      dsimp only [hdot, hcross]
      calc
        Real.cos αstar * (Real.cos αstar * dxFun ψstar + Real.sin αstar * dyFun ψstar) +
            Real.sin αstar * (Real.sin αstar * dxFun ψstar - Real.cos αstar * dyFun ψstar)
          = (Real.cos αstar ^ 2 + Real.sin αstar ^ 2) * dxFun ψstar := by ring
        _ = dxFun ψstar := by rw [hcs, one_mul]
    rw [hdot_eq, hcross_zero, mul_zero, add_zero, mul_comm] at hid
    exact hid.symm
  have hdy_eq : dyFun ψstar = sCont ψstar * Real.sin (prob.θP₀ + σ * ψstar) := by
    set αstar := prob.θP₀ + σ * ψstar
    have hid : Real.sin αstar * hdot ψstar - Real.cos αstar * hcross ψstar = dyFun ψstar := by
      have hcs := Real.cos_sq_add_sin_sq αstar
      dsimp only [hdot, hcross]
      calc
        Real.sin αstar * (Real.cos αstar * dxFun ψstar + Real.sin αstar * dyFun ψstar) -
            Real.cos αstar * (Real.sin αstar * dxFun ψstar - Real.cos αstar * dyFun ψstar)
          = (Real.cos αstar ^ 2 + Real.sin αstar ^ 2) * dyFun ψstar := by ring
        _ = dyFun ψstar := by rw [hcs, one_mul]
    rw [hdot_eq, hcross_zero, mul_zero, sub_zero, mul_comm] at hid
    exact hid.symm
  let ξTurn : ℝ := ψstar / prob.a
  let ξStraight : ℝ := sCont ψstar
  let ξTarget : ℝ := (prob.vT / prob.vP) * (ξTurn + ξStraight)
  have hξTurn_nonneg : 0 ≤ ξTurn := div_nonneg (hψ₁_nonneg.trans hψstar_mem.1) ha.le
  have hξStraight_nonneg : 0 ≤ ξStraight := hsCont_nonneg ψstar
  have hξTarget_nonneg : 0 ≤ ξTarget :=
    mul_nonneg hr_pos.le (add_nonneg hξTurn_nonneg hξStraight_nonneg)
  have haξ : prob.a * ξTurn = ψstar := mul_div_cancel₀ _ ha.ne'
  refine ⟨ξTurn, hξTurn_nonneg, ξStraight, hξStraight_nonneg, ξTarget, hξTarget_nonneg, ?_, ?_, ?_⟩
  · rw [haξ]
    have hx_eval : prob.xT₀ + ξTarget * Real.cos prob.θT - arcX ψstar = dxFun ψstar := rfl
    rw [hdx_eq] at hx_eval
    dsimp only [arcX] at hx_eval
    linarith
  · rw [haξ]
    have hy_eval : prob.yT₀ + ξTarget * Real.sin prob.θT - arcY ψstar = dyFun ψstar := rfl
    rw [hdy_eq] at hy_eval
    dsimp only [arcY] at hy_eval
    linarith
  · dsimp only [ξTarget]
    field_simp [hvP.ne']
    ring

/-- Existence of a feasible `LS + S_T` interception path (`ξ₂ = 0`) whenever `0 < prob.a` and
`0 < prob.vT < prob.vP`. -/
theorem exists_isLSFeasible_of_lt_speed (prob : InterceptionProblem)
    (ha : 0 < prob.a) (hvT : 0 < prob.vT) (hspeed : prob.vT < prob.vP) :
    ∃ ξ : PathLengths, prob.IsLSFeasible ξ := by
  obtain ⟨ξ₁, hξ₁, ξ₃, hξ₃, ξ₄, hξ₄, hx, hy, hsync⟩ :=
    exists_singleTurn_interception prob 1 (by norm_num) ha hvT hspeed
  refine ⟨⟨ξ₁, 0, ξ₃, ξ₄⟩, ⟨?_, ?_, ?_, hξ₁, le_rfl, hξ₃, hξ₄⟩, rfl⟩
  · simp only [InterceptionProblem.constraintX, thetaP2, thetaP1, mul_zero, sub_zero]
    simp only [one_mul] at hx
    linarith
  · simp only [InterceptionProblem.constraintY, thetaP2, thetaP1, mul_zero, sub_zero]
    simp only [one_mul] at hy
    linarith
  · simpa [InterceptionProblem.timeSyncResidual, PathLengths.pursuerLength] using hsync

/-- Existence of a feasible `RS + S_T` interception path (`ξ₁ = 0`) whenever `0 < prob.a` and
`0 < prob.vT < prob.vP`. -/
theorem exists_isRSFeasible_of_lt_speed (prob : InterceptionProblem)
    (ha : 0 < prob.a) (hvT : 0 < prob.vT) (hspeed : prob.vT < prob.vP) :
    ∃ ξ : PathLengths, prob.IsRSFeasible ξ := by
  obtain ⟨ξ₂, hξ₂, ξ₃, hξ₃, ξ₄, hξ₄, hx, hy, hsync⟩ :=
    exists_singleTurn_interception prob (-1) (by norm_num) ha hvT hspeed
  refine ⟨⟨0, ξ₂, ξ₃, ξ₄⟩, ⟨?_, ?_, ?_, le_rfl, hξ₂, hξ₃, hξ₄⟩, rfl⟩
  · simp only [InterceptionProblem.constraintX, thetaP2, thetaP1, mul_zero, add_zero]
    have hx' : prob.xP₀ - (1 / prob.a) * (Real.sin (prob.θP₀ - prob.a * ξ₂) - Real.sin prob.θP₀) +
        ξ₃ * Real.cos (prob.θP₀ - prob.a * ξ₂) = prob.xT₀ + ξ₄ * Real.cos prob.θT := by
      have h1 : prob.θP₀ + -1 * (prob.a * ξ₂) = prob.θP₀ - prob.a * ξ₂ := by ring
      rw [h1] at hx
      linarith [show -1 / prob.a * (Real.sin (prob.θP₀ - prob.a * ξ₂) - Real.sin prob.θP₀) =
        -((1 / prob.a) * (Real.sin (prob.θP₀ - prob.a * ξ₂) - Real.sin prob.θP₀)) by ring]
    linarith
  · simp only [InterceptionProblem.constraintY, thetaP2, thetaP1, mul_zero, add_zero]
    have hy' : prob.yP₀ + (1 / prob.a) * (Real.cos (prob.θP₀ - prob.a * ξ₂) - Real.cos prob.θP₀) +
        ξ₃ * Real.sin (prob.θP₀ - prob.a * ξ₂) = prob.yT₀ + ξ₄ * Real.sin prob.θT := by
      have h1 : prob.θP₀ + -1 * (prob.a * ξ₂) = prob.θP₀ - prob.a * ξ₂ := by ring
      rw [h1] at hy
      linarith [show -1 / prob.a * (Real.cos (prob.θP₀ - prob.a * ξ₂) - Real.cos prob.θP₀) =
        -((1 / prob.a) * (Real.cos (prob.θP₀ - prob.a * ξ₂) - Real.cos prob.θP₀)) by ring]
    linarith
  · simpa [InterceptionProblem.timeSyncResidual, PathLengths.pursuerLength] using hsync

end Papers.arxiv_2310_17856
