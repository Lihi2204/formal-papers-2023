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

public import Papers.arxiv_2310_17856.InterceptionModel

/-!
# Turning Circle Geometry, Minimum Turn-Radius Exclusion, and Discrete Path Grid

Formalization of the pursuer's left and right minimum turning circles, radial-tangent
orthogonality, the minimum turn-radius interception exclusion property, and the uniform discrete
grid trajectory generation algorithm in `arXiv:2310.17856`.

## Main declarations

* `Papers.arxiv_2310_17856.leftTurnCenter` and `Papers.arxiv_2310_17856.rightTurnCenter`:
  centers of the left and right turning circles of radius `R` at initial pose `(xP₀, yP₀, θP₀)`.
* `Papers.arxiv_2310_17856.norm_dubinsLeftArc_sub_leftTurnCenter`,
  `Papers.arxiv_2310_17856.norm_dubinsRightArc_sub_rightTurnCenter`,
  `Papers.arxiv_2310_17856.inner_dubinsLeftArc_sub_leftTurnCenter_unitTangent`, and
  `Papers.arxiv_2310_17856.inner_dubinsRightArc_sub_rightTurnCenter_unitTangent`: circle-radius
  invariance `R = 1 / a` and radial-tangent orthogonality along left and right Dubins arcs.
* `Papers.arxiv_2310_17856.tangentRay_norm_sq_eq`,
  `Papers.arxiv_2310_17856.tangentRay_length_eq_sqrt`,
  `Papers.arxiv_2310_17856.no_interception_inside_left_turning_circle`, and
  `Papers.arxiv_2310_17856.no_interception_inside_right_turning_circle`: Pythagorean distance
  identity along tangent exit rays and non-interception strictly inside the turning circles.
* `Papers.arxiv_2310_17856.gridArcLength`,
  `Papers.arxiv_2310_17856.dubinsLeftArc_periodic_circumference`,
  `Papers.arxiv_2310_17856.dubinsRightArc_periodic_circumference`, `targetGridPoint`,
  `leftTurnGridPoint`, `rightTurnGridPoint`, and `straightGridPoint`: uniform grid
  discretization of `[0, 2πR]`, full-revolution periodicity, and discrete trajectory sequences.

## Source correspondence

* Section 5 (`\label{algorithm_target}`, Proposition `\label{turnradi}`, Algorithm
  `\label{algorithm}`): turning-circle centers, non-interception inside the minimum turning
  circle, and discrete trajectory simulation grid.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_17856

/-! ### Left and right turning circle centers and arc invariance -/

/-- Center `(xP₀ - R sin θP₀, yP₀ + R cos θP₀)` of the pursuer's left-turning circle of radius `R`
at initial pose `(xP₀, yP₀, θP₀)`. -/
@[expose] noncomputable def leftTurnCenter (xP₀ yP₀ θP₀ R : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (xP₀ - R * Real.sin θP₀) (yP₀ + R * Real.cos θP₀)

/-- Definitional unfolding of `leftTurnCenter`. -/
theorem leftTurnCenter_def (xP₀ yP₀ θP₀ R : ℝ) :
    leftTurnCenter xP₀ yP₀ θP₀ R =
      planeVec (xP₀ - R * Real.sin θP₀) (yP₀ + R * Real.cos θP₀) :=
  rfl

/-- Horizontal coordinate of `leftTurnCenter`. -/
@[simp]
theorem leftTurnCenter_zero (xP₀ yP₀ θP₀ R : ℝ) :
    leftTurnCenter xP₀ yP₀ θP₀ R 0 = xP₀ - R * Real.sin θP₀ := by
  simp [leftTurnCenter]

/-- Vertical coordinate of `leftTurnCenter`. -/
@[simp]
theorem leftTurnCenter_one (xP₀ yP₀ θP₀ R : ℝ) :
    leftTurnCenter xP₀ yP₀ θP₀ R 1 = yP₀ + R * Real.cos θP₀ := by
  simp [leftTurnCenter]

/-- Center `(xP₀ + R sin θP₀, yP₀ - R cos θP₀)` of the pursuer's right-turning circle of radius `R`
at initial pose `(xP₀, yP₀, θP₀)`. -/
@[expose] noncomputable def rightTurnCenter (xP₀ yP₀ θP₀ R : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (xP₀ + R * Real.sin θP₀) (yP₀ - R * Real.cos θP₀)

/-- Definitional unfolding of `rightTurnCenter`. -/
theorem rightTurnCenter_def (xP₀ yP₀ θP₀ R : ℝ) :
    rightTurnCenter xP₀ yP₀ θP₀ R =
      planeVec (xP₀ + R * Real.sin θP₀) (yP₀ - R * Real.cos θP₀) :=
  rfl

/-- Horizontal coordinate of `rightTurnCenter`. -/
@[simp]
theorem rightTurnCenter_zero (xP₀ yP₀ θP₀ R : ℝ) :
    rightTurnCenter xP₀ yP₀ θP₀ R 0 = xP₀ + R * Real.sin θP₀ := by
  simp [rightTurnCenter]

/-- Vertical coordinate of `rightTurnCenter`. -/
@[simp]
theorem rightTurnCenter_one (xP₀ yP₀ θP₀ R : ℝ) :
    rightTurnCenter xP₀ yP₀ θP₀ R 1 = yP₀ - R * Real.cos θP₀ := by
  simp [rightTurnCenter]

/-- Radial offset vector from `leftTurnCenter xP₀ yP₀ θP₀ (1 / a)` to any point on the left
turning circle parameterized by heading angle `θ`. -/
theorem leftTurnCircle_sub_center (xP₀ yP₀ θP₀ θ a : ℝ) :
    planeVec (xP₀ + (1 / a) * (Real.sin θ - Real.sin θP₀))
      (yP₀ - (1 / a) * (Real.cos θ - Real.cos θP₀)) -
      leftTurnCenter xP₀ yP₀ θP₀ (1 / a) =
    planeVec ((1 / a) * Real.sin θ) (-(1 / a) * Real.cos θ) := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Every point on the left turning circle parameterized by heading `θ` lies at Euclidean
distance `1 / a` from `leftTurnCenter xP₀ yP₀ θP₀ (1 / a)` whenever `0 < a`. -/
theorem leftTurnCircle_dist_eq {a : ℝ} (ha : 0 < a) (xP₀ yP₀ θP₀ θ : ℝ) :
    ‖planeVec (xP₀ + (1 / a) * (Real.sin θ - Real.sin θP₀))
      (yP₀ - (1 / a) * (Real.cos θ - Real.cos θP₀)) -
      leftTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ = 1 / a := by
  rw [leftTurnCircle_sub_center, norm_planeVec]
  have hsq : ((1 / a) * Real.sin θ) ^ 2 + (-(1 / a) * Real.cos θ) ^ 2 = (1 / a) ^ 2 := by
    calc
      ((1 / a) * Real.sin θ) ^ 2 + (-(1 / a) * Real.cos θ) ^ 2
        = (1 / a) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = (1 / a) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = (1 / a) ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- At every heading `θ`, the radial vector from `leftTurnCenter` to the left turning circle is
orthogonal to `unitTangent θ`. -/
theorem leftTurnCircle_inner_unitTangent (xP₀ yP₀ θP₀ θ a : ℝ) :
    inner ℝ
      (planeVec (xP₀ + (1 / a) * (Real.sin θ - Real.sin θP₀))
        (yP₀ - (1 / a) * (Real.cos θ - Real.cos θP₀)) -
        leftTurnCenter xP₀ yP₀ θP₀ (1 / a))
      (unitTangent θ) = 0 := by
  rw [leftTurnCircle_sub_center, unitTangent_def, inner_planeVec]
  ring

/-- Radial offset vector from `rightTurnCenter xP₀ yP₀ θP₀ (1 / a)` to any point on the right
turning circle parameterized by heading angle `θ`. -/
theorem rightTurnCircle_sub_center (xP₀ yP₀ θP₀ θ a : ℝ) :
    planeVec (xP₀ - (1 / a) * (Real.sin θ - Real.sin θP₀))
      (yP₀ + (1 / a) * (Real.cos θ - Real.cos θP₀)) -
      rightTurnCenter xP₀ yP₀ θP₀ (1 / a) =
    planeVec (-(1 / a) * Real.sin θ) ((1 / a) * Real.cos θ) := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Every point on the right turning circle parameterized by heading `θ` lies at Euclidean
distance `1 / a` from `rightTurnCenter xP₀ yP₀ θP₀ (1 / a)` whenever `0 < a`. -/
theorem rightTurnCircle_dist_eq {a : ℝ} (ha : 0 < a) (xP₀ yP₀ θP₀ θ : ℝ) :
    ‖planeVec (xP₀ - (1 / a) * (Real.sin θ - Real.sin θP₀))
      (yP₀ + (1 / a) * (Real.cos θ - Real.cos θP₀)) -
      rightTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ = 1 / a := by
  rw [rightTurnCircle_sub_center, norm_planeVec]
  have hsq : (-(1 / a) * Real.sin θ) ^ 2 + ((1 / a) * Real.cos θ) ^ 2 = (1 / a) ^ 2 := by
    calc
      (-(1 / a) * Real.sin θ) ^ 2 + ((1 / a) * Real.cos θ) ^ 2
        = (1 / a) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = (1 / a) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = (1 / a) ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- At every heading `θ`, the radial vector from `rightTurnCenter` to the right turning circle is
orthogonal to `unitTangent θ`. -/
theorem rightTurnCircle_inner_unitTangent (xP₀ yP₀ θP₀ θ a : ℝ) :
    inner ℝ
      (planeVec (xP₀ - (1 / a) * (Real.sin θ - Real.sin θP₀))
        (yP₀ + (1 / a) * (Real.cos θ - Real.cos θP₀)) -
        rightTurnCenter xP₀ yP₀ θP₀ (1 / a))
      (unitTangent θ) = 0 := by
  rw [rightTurnCircle_sub_center, unitTangent_def, inner_planeVec]
  ring

/-- The initial pursuer position `planeVec xP₀ yP₀` lies at Euclidean distance `1 / a` from
`leftTurnCenter xP₀ yP₀ θP₀ (1 / a)` whenever `0 < a`. -/
theorem norm_initialPos_sub_leftTurnCenter {a : ℝ} (ha : 0 < a) (xP₀ yP₀ θP₀ : ℝ) :
    ‖planeVec xP₀ yP₀ - leftTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ = 1 / a := by
  have h := leftTurnCircle_dist_eq ha xP₀ yP₀ θP₀ θP₀
  simpa using h

/-- The initial pursuer position `planeVec xP₀ yP₀` lies at Euclidean distance `1 / a` from
`rightTurnCenter xP₀ yP₀ θP₀ (1 / a)` whenever `0 < a`. -/
theorem norm_initialPos_sub_rightTurnCenter {a : ℝ} (ha : 0 < a) (xP₀ yP₀ θP₀ : ℝ) :
    ‖planeVec xP₀ yP₀ - rightTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ = 1 / a := by
  have h := rightTurnCircle_dist_eq ha xP₀ yP₀ θP₀ θP₀
  simpa using h

/-- Every point along the closed-form left circular arc `(dubinsArcX, dubinsArcY)` with curvature
`a > 0` lies at Euclidean distance `1 / a` from `leftTurnCenter xP₀ yP₀ θP₀ (1 / a)`. -/
theorem norm_dubinsLeftArc_sub_leftTurnCenter {a : ℝ} (ha : 0 < a)
    (xP₀ yP₀ θP₀ vP t₀ t : ℝ) :
    ‖planeVec (dubinsArcX xP₀ θP₀ a vP t₀ t) (dubinsArcY yP₀ θP₀ a vP t₀ t) -
      leftTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ = 1 / a := by
  have h := leftTurnCircle_dist_eq ha xP₀ yP₀ θP₀ (θP₀ + a * vP * (t - t₀))
  have hpt : planeVec (dubinsArcX xP₀ θP₀ a vP t₀ t) (dubinsArcY yP₀ θP₀ a vP t₀ t) =
      planeVec (xP₀ + (1 / a) * (Real.sin (θP₀ + a * vP * (t - t₀)) - Real.sin θP₀))
        (yP₀ - (1 / a) * (Real.cos (θP₀ + a * vP * (t - t₀)) - Real.cos θP₀)) := by
    rw [dubinsArcX_def, dubinsArcY_def]
    congr 1 <;> ring
  rwa [hpt]

/-- Along the closed-form left circular arc with curvature `a`, the radial vector from
`leftTurnCenter` is orthogonal to `unitTangent (θP₀ + a * vP * (t - t₀))`. -/
theorem inner_dubinsLeftArc_sub_leftTurnCenter_unitTangent
    (xP₀ yP₀ θP₀ a vP t₀ t : ℝ) :
    inner ℝ
      (planeVec (dubinsArcX xP₀ θP₀ a vP t₀ t) (dubinsArcY yP₀ θP₀ a vP t₀ t) -
        leftTurnCenter xP₀ yP₀ θP₀ (1 / a))
      (unitTangent (θP₀ + a * vP * (t - t₀))) = 0 := by
  have h := leftTurnCircle_inner_unitTangent xP₀ yP₀ θP₀ (θP₀ + a * vP * (t - t₀)) a
  have hpt : planeVec (dubinsArcX xP₀ θP₀ a vP t₀ t) (dubinsArcY yP₀ θP₀ a vP t₀ t) =
      planeVec (xP₀ + (1 / a) * (Real.sin (θP₀ + a * vP * (t - t₀)) - Real.sin θP₀))
        (yP₀ - (1 / a) * (Real.cos (θP₀ + a * vP * (t - t₀)) - Real.cos θP₀)) := by
    rw [dubinsArcX_def, dubinsArcY_def]
    congr 1 <;> ring
  rwa [hpt]

/-- Every point along the closed-form right circular arc `(dubinsArcX, dubinsArcY)` with curvature
`-a` (`a > 0`) lies at Euclidean distance `1 / a` from `rightTurnCenter xP₀ yP₀ θP₀ (1 / a)`. -/
theorem norm_dubinsRightArc_sub_rightTurnCenter {a : ℝ} (ha : 0 < a)
    (xP₀ yP₀ θP₀ vP t₀ t : ℝ) :
    ‖planeVec (dubinsArcX xP₀ θP₀ (-a) vP t₀ t) (dubinsArcY yP₀ θP₀ (-a) vP t₀ t) -
      rightTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ = 1 / a := by
  have h := rightTurnCircle_dist_eq ha xP₀ yP₀ θP₀ (θP₀ + (-a) * vP * (t - t₀))
  have hpt : planeVec (dubinsArcX xP₀ θP₀ (-a) vP t₀ t) (dubinsArcY yP₀ θP₀ (-a) vP t₀ t) =
      planeVec (xP₀ - (1 / a) * (Real.sin (θP₀ + (-a) * vP * (t - t₀)) - Real.sin θP₀))
        (yP₀ + (1 / a) * (Real.cos (θP₀ + (-a) * vP * (t - t₀)) - Real.cos θP₀)) := by
    rw [dubinsArcX_def, dubinsArcY_def]
    congr 1 <;> ring
  rwa [hpt]

/-- Along the closed-form right circular arc with curvature `-a`, the radial vector from
`rightTurnCenter` is orthogonal to `unitTangent (θP₀ + (-a) * vP * (t - t₀))`. -/
theorem inner_dubinsRightArc_sub_rightTurnCenter_unitTangent
    (xP₀ yP₀ θP₀ a vP t₀ t : ℝ) :
    inner ℝ
      (planeVec (dubinsArcX xP₀ θP₀ (-a) vP t₀ t) (dubinsArcY yP₀ θP₀ (-a) vP t₀ t) -
        rightTurnCenter xP₀ yP₀ θP₀ (1 / a))
      (unitTangent (θP₀ + (-a) * vP * (t - t₀))) = 0 := by
  have h := rightTurnCircle_inner_unitTangent xP₀ yP₀ θP₀ (θP₀ + (-a) * vP * (t - t₀)) a
  have hpt : planeVec (dubinsArcX xP₀ θP₀ (-a) vP t₀ t) (dubinsArcY yP₀ θP₀ (-a) vP t₀ t) =
      planeVec (xP₀ - (1 / a) * (Real.sin (θP₀ + (-a) * vP * (t - t₀)) - Real.sin θP₀))
        (yP₀ + (1 / a) * (Real.cos (θP₀ + (-a) * vP * (t - t₀)) - Real.cos θP₀)) := by
    rw [dubinsArcX_def, dubinsArcY_def]
    congr 1 <;> ring
  rwa [hpt]

/-! ### Minimum turn-radius interception exclusion -/

/-- Euclidean Pythagorean identity along a tangent exit ray `E + s • u` from a circle with center
`C` when `inner ℝ (E - C) u = 0` and `‖u‖ = 1`. -/
theorem tangentRay_norm_sq_eq {C E u : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (horth : inner ℝ (E - C) u = 0) (hu : ‖u‖ = 1) :
    ‖(E + s • u) - C‖ ^ 2 = ‖E - C‖ ^ 2 + s ^ 2 := by
  have hvec : (E + s • u) - C = (E - C) + s • u := by abel
  rw [hvec, norm_add_sq_real, inner_smul_right, horth, mul_zero, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]

/-- Closed-form tangent segment length `s = √(‖(E + s • u) - C‖ ^ 2 - ‖E - C‖ ^ 2)` for `0 ≤ s`
when `inner ℝ (E - C) u = 0` and `‖u‖ = 1`. -/
theorem tangentRay_length_eq_sqrt {C E u : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (horth : inner ℝ (E - C) u = 0) (hu : ‖u‖ = 1) (hs : 0 ≤ s) :
    s = √(‖(E + s • u) - C‖ ^ 2 - ‖E - C‖ ^ 2) := by
  rw [tangentRay_norm_sq_eq horth hu, add_sub_cancel_left, Real.sqrt_sq hs]

/-- Any point `targetPos` strictly inside the open disk `{p | ‖p - C‖ < ‖E - C‖}` has
`‖targetPos - C‖ ^ 2 < ‖E - C‖ ^ 2 + s ^ 2` for every `s : ℝ` and cannot lie on the tangent ray
`E + s • u`. -/
theorem tangentRay_no_interior_interception {C E u targetPos : EuclideanSpace ℝ (Fin 2)}
    (horth : inner ℝ (E - C) u = 0) (hu : ‖u‖ = 1)
    (hinside : ‖targetPos - C‖ < ‖E - C‖) (s : ℝ) :
    ‖targetPos - C‖ ^ 2 < ‖E - C‖ ^ 2 + s ^ 2 ∧ E + s • u ≠ targetPos := by
  have hsq_lt : ‖targetPos - C‖ ^ 2 < ‖E - C‖ ^ 2 :=
    sq_lt_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  have hstrict : ‖targetPos - C‖ ^ 2 < ‖E - C‖ ^ 2 + s ^ 2 := by
    linarith [sq_nonneg s]
  refine ⟨hstrict, ?_⟩
  intro heq
  rw [← heq, tangentRay_norm_sq_eq horth hu] at hstrict
  exact lt_irrefl _ hstrict

/-- Pythagorean distance identity and closed-form tangent length along any straight-line exit ray
from the left turning circle of radius `R = 1 / a` (`0 < a`). -/
theorem leftTangentRay_pythagoras {a : ℝ} (ha : 0 < a) (xP₀ yP₀ θP₀ θ ξ₃ : ℝ) :
    let E := planeVec (xP₀ + (1 / a) * (Real.sin θ - Real.sin θP₀))
      (yP₀ - (1 / a) * (Real.cos θ - Real.cos θP₀))
    let C := leftTurnCenter xP₀ yP₀ θP₀ (1 / a)
    ‖(E + ξ₃ • unitTangent θ) - C‖ ^ 2 = (1 / a) ^ 2 + ξ₃ ^ 2 ∧
    (0 ≤ ξ₃ → ξ₃ = √(‖(E + ξ₃ • unitTangent θ) - C‖ ^ 2 - (1 / a) ^ 2)) := by
  intro E C
  have hrad : ‖E - C‖ = 1 / a := leftTurnCircle_dist_eq ha xP₀ yP₀ θP₀ θ
  have horth : inner ℝ (E - C) (unitTangent θ) = 0 :=
    leftTurnCircle_inner_unitTangent xP₀ yP₀ θP₀ θ a
  refine ⟨?_, ?_⟩
  · rw [tangentRay_norm_sq_eq horth (norm_unitTangent θ), hrad]
  · intro hξ₃
    exact (tangentRay_length_eq_sqrt horth (norm_unitTangent θ) hξ₃).trans (by rw [hrad])

/-- No target point strictly inside the open left turning disk (`‖targetPos - C‖ < 1 / a`) can be
intercepted along any left-turn tangent exit ray. -/
theorem no_leftTangentRay_interception_inside_circle {a : ℝ} (ha : 0 < a)
    (xP₀ yP₀ θP₀ : ℝ) {targetPos : EuclideanSpace ℝ (Fin 2)}
    (hinside : ‖targetPos - leftTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ < 1 / a) (θ ξ₃ : ℝ) :
    let E := planeVec (xP₀ + (1 / a) * (Real.sin θ - Real.sin θP₀))
      (yP₀ - (1 / a) * (Real.cos θ - Real.cos θP₀))
    ‖targetPos - leftTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ ^ 2 < (1 / a) ^ 2 + ξ₃ ^ 2 ∧
    E + ξ₃ • unitTangent θ ≠ targetPos := by
  intro E
  have hrad : ‖E - leftTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ = 1 / a :=
    leftTurnCircle_dist_eq ha xP₀ yP₀ θP₀ θ
  have horth : inner ℝ (E - leftTurnCenter xP₀ yP₀ θP₀ (1 / a)) (unitTangent θ) = 0 :=
    leftTurnCircle_inner_unitTangent xP₀ yP₀ θP₀ θ a
  have hinside' : ‖targetPos - leftTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ <
      ‖E - leftTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ := by
    rwa [hrad]
  have h := tangentRay_no_interior_interception horth (norm_unitTangent θ) hinside' ξ₃
  rwa [hrad] at h

/-- Pythagorean distance identity and closed-form tangent length along any straight-line exit ray
from the right turning circle of radius `R = 1 / a` (`0 < a`). -/
theorem rightTangentRay_pythagoras {a : ℝ} (ha : 0 < a) (xP₀ yP₀ θP₀ θ ξ₃ : ℝ) :
    let E := planeVec (xP₀ - (1 / a) * (Real.sin θ - Real.sin θP₀))
      (yP₀ + (1 / a) * (Real.cos θ - Real.cos θP₀))
    let C := rightTurnCenter xP₀ yP₀ θP₀ (1 / a)
    ‖(E + ξ₃ • unitTangent θ) - C‖ ^ 2 = (1 / a) ^ 2 + ξ₃ ^ 2 ∧
    (0 ≤ ξ₃ → ξ₃ = √(‖(E + ξ₃ • unitTangent θ) - C‖ ^ 2 - (1 / a) ^ 2)) := by
  intro E C
  have hrad : ‖E - C‖ = 1 / a := rightTurnCircle_dist_eq ha xP₀ yP₀ θP₀ θ
  have horth : inner ℝ (E - C) (unitTangent θ) = 0 :=
    rightTurnCircle_inner_unitTangent xP₀ yP₀ θP₀ θ a
  refine ⟨?_, ?_⟩
  · rw [tangentRay_norm_sq_eq horth (norm_unitTangent θ), hrad]
  · intro hξ₃
    exact (tangentRay_length_eq_sqrt horth (norm_unitTangent θ) hξ₃).trans (by rw [hrad])

/-- No target point strictly inside the open right turning disk (`‖targetPos - C‖ < 1 / a`) can
be intercepted along any right-turn tangent exit ray. -/
theorem no_rightTangentRay_interception_inside_circle {a : ℝ} (ha : 0 < a)
    (xP₀ yP₀ θP₀ : ℝ) {targetPos : EuclideanSpace ℝ (Fin 2)}
    (hinside : ‖targetPos - rightTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ < 1 / a) (θ ξ₃ : ℝ) :
    let E := planeVec (xP₀ - (1 / a) * (Real.sin θ - Real.sin θP₀))
      (yP₀ + (1 / a) * (Real.cos θ - Real.cos θP₀))
    ‖targetPos - rightTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ ^ 2 < (1 / a) ^ 2 + ξ₃ ^ 2 ∧
    E + ξ₃ • unitTangent θ ≠ targetPos := by
  intro E
  have hrad : ‖E - rightTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ = 1 / a :=
    rightTurnCircle_dist_eq ha xP₀ yP₀ θP₀ θ
  have horth : inner ℝ (E - rightTurnCenter xP₀ yP₀ θP₀ (1 / a)) (unitTangent θ) = 0 :=
    rightTurnCircle_inner_unitTangent xP₀ yP₀ θP₀ θ a
  have hinside' : ‖targetPos - rightTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ <
      ‖E - rightTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ := by
    rwa [hrad]
  have h := tangentRay_no_interior_interception horth (norm_unitTangent θ) hinside' ξ₃
  rwa [hrad] at h

/-- For any `LS + S_T` feasible interception solution `ξ` (`0 < prob.a`, `0 < prob.vP`,
`0 < prob.vT`), the interception point `I` satisfies
`(1 / prob.a) ^ 2 + ξ.straight ^ 2 = ‖I - C‖ ^ 2` and `1 / prob.a ≤ ‖I - C‖` (with strict
inequality when `0 < ξ.straight`), so interception cannot occur strictly inside the open left
turning circle. -/
theorem no_interception_inside_left_turning_circle {prob : InterceptionProblem} {ξ : PathLengths}
    (ha : 0 < prob.a) (hvP : 0 < prob.vP) (hvT : 0 < prob.vT)
    (hfeas : prob.IsLSFeasible ξ) :
    let I := targetEndPos prob.xT₀ prob.yT₀ prob.θT ξ.target
    let C := leftTurnCenter prob.xP₀ prob.yP₀ prob.θP₀ (1 / prob.a)
    (1 / prob.a) ^ 2 + ξ.straight ^ 2 = ‖I - C‖ ^ 2 ∧
    1 / prob.a ≤ ‖I - C‖ ∧
    (0 < ξ.straight → 1 / prob.a < ‖I - C‖) := by
  intro I C
  rw [InterceptionProblem.isLSFeasible_iff] at hfeas
  obtain ⟨hf, hξ₂⟩ := hfeas
  obtain ⟨hcoinc, _⟩ :=
    (isFeasible_iff_coincidence_and_equal_time prob ξ hvP.ne' hvT.ne').1 hf
  let θ₁ := prob.θP₀ + prob.a * ξ.leftArc
  let E := planeVec (prob.xP₀ + (1 / prob.a) * (Real.sin θ₁ - Real.sin prob.θP₀))
    (prob.yP₀ - (1 / prob.a) * (Real.cos θ₁ - Real.cos prob.θP₀))
  have hI_eq : I = E + ξ.straight • unitTangent θ₁ := by
    have hls := pursuerEnd_ls prob.xP₀ prob.yP₀ prob.θP₀ prob.a ξ.leftArc ξ.straight
    dsimp only [I]
    rw [← hcoinc, hξ₂, pursuerEndPos_def, hls.1, hls.2]
    ext i
    fin_cases i <;> simp [E, θ₁]
  have hpyth : ‖I - C‖ ^ 2 = (1 / prob.a) ^ 2 + ξ.straight ^ 2 := by
    rw [hI_eq]
    exact (leftTangentRay_pythagoras ha prob.xP₀ prob.yP₀ prob.θP₀ θ₁ ξ.straight).1
  have hR_nonneg : 0 ≤ 1 / prob.a := by positivity
  have hI_nonneg : 0 ≤ ‖I - C‖ := norm_nonneg _
  refine ⟨hpyth.symm, ?_, ?_⟩
  · have hsq_le : (1 / prob.a) ^ 2 ≤ ‖I - C‖ ^ 2 := by linarith [sq_nonneg ξ.straight]
    nlinarith
  · intro hξ₃
    have hsq_lt : (1 / prob.a) ^ 2 < ‖I - C‖ ^ 2 := by nlinarith
    nlinarith

/-- For any `RS + S_T` feasible interception solution `ξ` (`0 < prob.a`, `0 < prob.vP`,
`0 < prob.vT`), the interception point `I` satisfies
`(1 / prob.a) ^ 2 + ξ.straight ^ 2 = ‖I - C‖ ^ 2` and `1 / prob.a ≤ ‖I - C‖` (with strict
inequality when `0 < ξ.straight`), so interception cannot occur strictly inside the open right
turning circle. -/
theorem no_interception_inside_right_turning_circle {prob : InterceptionProblem} {ξ : PathLengths}
    (ha : 0 < prob.a) (hvP : 0 < prob.vP) (hvT : 0 < prob.vT)
    (hfeas : prob.IsRSFeasible ξ) :
    let I := targetEndPos prob.xT₀ prob.yT₀ prob.θT ξ.target
    let C := rightTurnCenter prob.xP₀ prob.yP₀ prob.θP₀ (1 / prob.a)
    (1 / prob.a) ^ 2 + ξ.straight ^ 2 = ‖I - C‖ ^ 2 ∧
    1 / prob.a ≤ ‖I - C‖ ∧
    (0 < ξ.straight → 1 / prob.a < ‖I - C‖) := by
  intro I C
  rw [InterceptionProblem.isRSFeasible_iff] at hfeas
  obtain ⟨hf, hξ₁⟩ := hfeas
  obtain ⟨hcoinc, _⟩ :=
    (isFeasible_iff_coincidence_and_equal_time prob ξ hvP.ne' hvT.ne').1 hf
  let θ₂ := prob.θP₀ - prob.a * ξ.rightArc
  let E := planeVec (prob.xP₀ - (1 / prob.a) * (Real.sin θ₂ - Real.sin prob.θP₀))
    (prob.yP₀ + (1 / prob.a) * (Real.cos θ₂ - Real.cos prob.θP₀))
  have hI_eq : I = E + ξ.straight • unitTangent θ₂ := by
    have hrs := pursuerEnd_rs prob.xP₀ prob.yP₀ prob.θP₀ prob.a ξ.rightArc ξ.straight
    dsimp only [I]
    rw [← hcoinc, hξ₁, pursuerEndPos_def, hrs.1, hrs.2]
    ext i
    fin_cases i <;> simp [E, θ₂]
  have hpyth : ‖I - C‖ ^ 2 = (1 / prob.a) ^ 2 + ξ.straight ^ 2 := by
    rw [hI_eq]
    exact (rightTangentRay_pythagoras ha prob.xP₀ prob.yP₀ prob.θP₀ θ₂ ξ.straight).1
  have hR_nonneg : 0 ≤ 1 / prob.a := by positivity
  have hI_nonneg : 0 ≤ ‖I - C‖ := norm_nonneg _
  refine ⟨hpyth.symm, ?_, ?_⟩
  · have hsq_le : (1 / prob.a) ^ 2 ≤ ‖I - C‖ ^ 2 := by linarith [sq_nonneg ξ.straight]
    nlinarith
  · intro hξ₃
    have hsq_lt : (1 / prob.a) ^ 2 < ‖I - C‖ ^ 2 := by nlinarith
    nlinarith

/-! ### Uniform turning-circle grid discretization, periodicity, and discrete path sequences -/

/-- Uniform grid discretization `k * (2πR / N)` of the circumference interval `[0, 2πR]` into `N`
equal sub-intervals. -/
@[expose] noncomputable def gridArcLength (R : ℝ) (N k : ℕ) : ℝ :=
  (k : ℝ) * ((2 * Real.pi * R) / (N : ℝ))

/-- Definitional unfolding of `gridArcLength`. -/
theorem gridArcLength_def (R : ℝ) (N k : ℕ) :
    gridArcLength R N k = (k : ℝ) * ((2 * Real.pi * R) / (N : ℝ)) :=
  rfl

/-- At grid index `k = 0`, `gridArcLength R N 0 = 0`. -/
@[simp]
theorem gridArcLength_zero (R : ℝ) (N : ℕ) : gridArcLength R N 0 = 0 := by
  simp [gridArcLength]

/-- Step recurrence `gridArcLength R N (k + 1) = gridArcLength R N k + 2πR / N`. -/
theorem gridArcLength_succ (R : ℝ) (N k : ℕ) :
    gridArcLength R N (k + 1) = gridArcLength R N k + (2 * Real.pi * R) / (N : ℝ) := by
  simp only [gridArcLength, Nat.cast_add, Nat.cast_one]
  ring

/-- At terminal grid index `k = N` (`N ≠ 0`), `gridArcLength R N N` equals the full circumference
`2πR`. -/
theorem gridArcLength_self {R : ℝ} {N : ℕ} (hN : N ≠ 0) :
    gridArcLength R N N = 2 * Real.pi * R := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [gridArcLength]
  field_simp [hN']

/-- Monotonicity of `gridArcLength R N` in the grid index `k` whenever `0 ≤ R`. -/
theorem gridArcLength_mono {R : ℝ} (hR : 0 ≤ R) (N : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    gridArcLength R N k₁ ≤ gridArcLength R N k₂ := by
  simp only [gridArcLength]
  have hstep : 0 ≤ (2 * Real.pi * R) / (N : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hstep

/-- Non-negativity `0 ≤ gridArcLength R N k` whenever `0 ≤ R`. -/
theorem gridArcLength_nonneg {R : ℝ} (hR : 0 ≤ R) (N k : ℕ) :
    0 ≤ gridArcLength R N k := by
  simpa using gridArcLength_mono hR N (Nat.zero_le k)

/-- Upper bound `gridArcLength R N k ≤ 2πR` for every `k ≤ N` whenever `0 ≤ R`. -/
theorem gridArcLength_le_circumference {R : ℝ} (hR : 0 ≤ R) {N k : ℕ} (hk : k ≤ N) :
    gridArcLength R N k ≤ 2 * Real.pi * R := by
  by_cases hN : N = 0
  · subst hN
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp only [gridArcLength_zero]
    positivity
  · calc
      gridArcLength R N k ≤ gridArcLength R N N := gridArcLength_mono hR N hk
      _ = 2 * Real.pi * R := gridArcLength_self hN

/-- Every grid point at arc length `gridArcLength (1 / a) N k` along the left circular arc (`0 < a`)
lies at Euclidean distance `1 / a` from `leftTurnCenter xP₀ yP₀ θP₀ (1 / a)`. -/
theorem norm_leftGridArc_sub_leftTurnCenter {a : ℝ} (ha : 0 < a)
    (xP₀ yP₀ θP₀ : ℝ) (N k : ℕ) :
    ‖planeVec (dubinsArcX xP₀ θP₀ a 1 0 (gridArcLength (1 / a) N k))
      (dubinsArcY yP₀ θP₀ a 1 0 (gridArcLength (1 / a) N k)) -
      leftTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ = 1 / a :=
  norm_dubinsLeftArc_sub_leftTurnCenter ha xP₀ yP₀ θP₀ 1 0 (gridArcLength (1 / a) N k)

/-- Every grid point at arc length `gridArcLength (1 / a) N k` along the right circular arc
(`0 < a`) lies at Euclidean distance `1 / a` from `rightTurnCenter xP₀ yP₀ θP₀ (1 / a)`. -/
theorem norm_rightGridArc_sub_rightTurnCenter {a : ℝ} (ha : 0 < a)
    (xP₀ yP₀ θP₀ : ℝ) (N k : ℕ) :
    ‖planeVec (dubinsArcX xP₀ θP₀ (-a) 1 0 (gridArcLength (1 / a) N k))
      (dubinsArcY yP₀ θP₀ (-a) 1 0 (gridArcLength (1 / a) N k)) -
      rightTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ = 1 / a :=
  norm_dubinsRightArc_sub_rightTurnCenter ha xP₀ yP₀ θP₀ 1 0 (gridArcLength (1 / a) N k)

/-- Full-revolution periodicity (`2πR = 2π / a`, `a ≠ 0`, `vP ≠ 0`) of heading angle (mod `2π`)
and planar coordinates along a left circular Dubins arc. -/
theorem dubinsLeftArc_periodic_circumference {a vP : ℝ} (ha : a ≠ 0) (hvP : vP ≠ 0)
    (xP₀ yP₀ θP₀ s : ℝ) :
    let circ := 2 * Real.pi * (1 / a)
    θP₀ + a * vP * ((s + circ) / vP - 0) = (θP₀ + a * vP * (s / vP - 0)) + 2 * Real.pi ∧
    dubinsArcX xP₀ θP₀ a vP 0 ((s + circ) / vP) = dubinsArcX xP₀ θP₀ a vP 0 (s / vP) ∧
    dubinsArcY yP₀ θP₀ a vP 0 ((s + circ) / vP) = dubinsArcY yP₀ θP₀ a vP 0 (s / vP) := by
  intro circ
  have hang : θP₀ + a * vP * ((s + circ) / vP - 0) =
      (θP₀ + a * vP * (s / vP - 0)) + 2 * Real.pi := by
    dsimp only [circ]
    field_simp [ha, hvP]
    ring
  refine ⟨hang, ?_, ?_⟩
  · rw [dubinsArcX_def, dubinsArcX_def, hang, Real.sin_add_two_pi]
  · rw [dubinsArcY_def, dubinsArcY_def, hang, Real.cos_add_two_pi]

/-- Full-revolution periodicity (`2πR = 2π / a`, `a ≠ 0`, `vP ≠ 0`) of heading angle (mod `2π`)
and planar coordinates along a right circular Dubins arc. -/
theorem dubinsRightArc_periodic_circumference {a vP : ℝ} (ha : a ≠ 0) (hvP : vP ≠ 0)
    (xP₀ yP₀ θP₀ s : ℝ) :
    let circ := 2 * Real.pi * (1 / a)
    θP₀ + (-a) * vP * ((s + circ) / vP - 0) =
      (θP₀ + (-a) * vP * (s / vP - 0)) - 2 * Real.pi ∧
    dubinsArcX xP₀ θP₀ (-a) vP 0 ((s + circ) / vP) = dubinsArcX xP₀ θP₀ (-a) vP 0 (s / vP) ∧
    dubinsArcY yP₀ θP₀ (-a) vP 0 ((s + circ) / vP) = dubinsArcY yP₀ θP₀ (-a) vP 0 (s / vP) := by
  intro circ
  have hang : θP₀ + (-a) * vP * ((s + circ) / vP - 0) =
      (θP₀ + (-a) * vP * (s / vP - 0)) - 2 * Real.pi := by
    dsimp only [circ]
    field_simp [ha, hvP]
    ring
  refine ⟨hang, ?_, ?_⟩
  · rw [dubinsArcX_def, dubinsArcX_def, hang, Real.sin_sub_two_pi]
  · rw [dubinsArcY_def, dubinsArcY_def, hang, Real.cos_sub_two_pi]

/-- `j`-th discrete simulation timestamp `t₀ + j * ((tf - t₀) / k)` along the target trajectory. -/
@[expose] noncomputable def targetGridTime (t₀ tf : ℝ) (k j : ℕ) : ℝ :=
  t₀ + (j : ℝ) * ((tf - t₀) / (k : ℝ))

/-- Definitional unfolding of `targetGridTime`. -/
theorem targetGridTime_def (t₀ tf : ℝ) (k j : ℕ) :
    targetGridTime t₀ tf k j = t₀ + (j : ℝ) * ((tf - t₀) / (k : ℝ)) :=
  rfl

/-- Initial timestamp `targetGridTime t₀ tf k 0 = t₀`. -/
@[simp]
theorem targetGridTime_zero (t₀ tf : ℝ) (k : ℕ) : targetGridTime t₀ tf k 0 = t₀ := by
  simp [targetGridTime]

/-- Step recurrence `targetGridTime t₀ tf k (j + 1) = targetGridTime t₀ tf k j + (tf - t₀) / k`. -/
theorem targetGridTime_succ (t₀ tf : ℝ) (k j : ℕ) :
    targetGridTime t₀ tf k (j + 1) = targetGridTime t₀ tf k j + (tf - t₀) / (k : ℝ) := by
  simp only [targetGridTime, Nat.cast_add, Nat.cast_one]
  ring

/-- Terminal timestamp `targetGridTime t₀ tf k k = tf` whenever `k ≠ 0`. -/
theorem targetGridTime_self {t₀ tf : ℝ} {k : ℕ} (hk : k ≠ 0) :
    targetGridTime t₀ tf k k = tf := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  simp only [targetGridTime]
  field_simp [hk']
  ring

/-- `j`-th discrete planar position along the target's constant-velocity straight trajectory. -/
@[expose] noncomputable def targetGridPoint (xT₀ yT₀ θT vT t₀ tf : ℝ) (k j : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  let t := targetGridTime t₀ tf k j
  planeVec (xT₀ + vT * Real.cos θT * (t - t₀)) (yT₀ + vT * Real.sin θT * (t - t₀))

/-- Definitional unfolding of `targetGridPoint`. -/
theorem targetGridPoint_def (xT₀ yT₀ θT vT t₀ tf : ℝ) (k j : ℕ) :
    targetGridPoint xT₀ yT₀ θT vT t₀ tf k j =
      planeVec (xT₀ + vT * Real.cos θT * (targetGridTime t₀ tf k j - t₀))
        (yT₀ + vT * Real.sin θT * (targetGridTime t₀ tf k j - t₀)) :=
  rfl

/-- Initial target grid point `targetGridPoint xT₀ yT₀ θT vT t₀ tf k 0 = planeVec xT₀ yT₀`. -/
@[simp]
theorem targetGridPoint_zero (xT₀ yT₀ θT vT t₀ tf : ℝ) (k : ℕ) :
    targetGridPoint xT₀ yT₀ θT vT t₀ tf k 0 = planeVec xT₀ yT₀ := by
  simp [targetGridPoint]

/-- Terminal target grid point at `tf = ξ₄ / vT` (`t₀ = 0`, `vT ≠ 0`, `k ≠ 0`) coincides with
`targetEndPos xT₀ yT₀ θT ξ₄`. -/
theorem targetGridPoint_end_eq_targetEndPos {xT₀ yT₀ θT vT ξ₄ : ℝ} {k : ℕ}
    (hvT : vT ≠ 0) (hk : k ≠ 0) :
    targetGridPoint xT₀ yT₀ θT vT 0 (ξ₄ / vT) k k = targetEndPos xT₀ yT₀ θT ξ₄ := by
  rw [targetGridPoint_def, targetGridTime_self hk, targetEndPos_def, targetEndX_def,
    targetEndY_def]
  congr 1 <;> (simp only [sub_zero]; field_simp [hvT])

/-- `i`-th discrete heading angle `θP₀ + i * ((θP₁ - θP₀) / m)` along the left circular arc. -/
@[expose] noncomputable def leftTurnGridAngle (θP₀ θP₁ : ℝ) (m i : ℕ) : ℝ :=
  θP₀ + (i : ℝ) * ((θP₁ - θP₀) / (m : ℝ))

/-- Definitional unfolding of `leftTurnGridAngle`. -/
theorem leftTurnGridAngle_def (θP₀ θP₁ : ℝ) (m i : ℕ) :
    leftTurnGridAngle θP₀ θP₁ m i = θP₀ + (i : ℝ) * ((θP₁ - θP₀) / (m : ℝ)) :=
  rfl

/-- Initial left-turn grid angle `leftTurnGridAngle θP₀ θP₁ m 0 = θP₀`. -/
@[simp]
theorem leftTurnGridAngle_zero (θP₀ θP₁ : ℝ) (m : ℕ) :
    leftTurnGridAngle θP₀ θP₁ m 0 = θP₀ := by
  simp [leftTurnGridAngle]

/-- Step recurrence for `leftTurnGridAngle`. -/
theorem leftTurnGridAngle_succ (θP₀ θP₁ : ℝ) (m i : ℕ) :
    leftTurnGridAngle θP₀ θP₁ m (i + 1) =
      leftTurnGridAngle θP₀ θP₁ m i + (θP₁ - θP₀) / (m : ℝ) := by
  simp only [leftTurnGridAngle, Nat.cast_add, Nat.cast_one]
  ring

/-- Terminal left-turn grid angle `leftTurnGridAngle θP₀ θP₁ m m = θP₁` whenever `m ≠ 0`. -/
theorem leftTurnGridAngle_self {θP₀ θP₁ : ℝ} {m : ℕ} (hm : m ≠ 0) :
    leftTurnGridAngle θP₀ θP₁ m m = θP₁ := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  simp only [leftTurnGridAngle]
  field_simp [hm']
  ring

/-- `i`-th discrete planar point along the pursuer's left circular turning arc. -/
@[expose] noncomputable def leftTurnGridPoint (xP₀ yP₀ θP₀ θP₁ a : ℝ) (m i : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  let θ := leftTurnGridAngle θP₀ θP₁ m i
  planeVec (xP₀ + (Real.sin θ - Real.sin θP₀) / a) (yP₀ - (Real.cos θ - Real.cos θP₀) / a)

/-- Definitional unfolding of `leftTurnGridPoint`. -/
theorem leftTurnGridPoint_def (xP₀ yP₀ θP₀ θP₁ a : ℝ) (m i : ℕ) :
    leftTurnGridPoint xP₀ yP₀ θP₀ θP₁ a m i =
      planeVec (xP₀ + (Real.sin (leftTurnGridAngle θP₀ θP₁ m i) - Real.sin θP₀) / a)
        (yP₀ - (Real.cos (leftTurnGridAngle θP₀ θP₁ m i) - Real.cos θP₀) / a) :=
  rfl

/-- Initial left-turn grid point `leftTurnGridPoint xP₀ yP₀ θP₀ θP₁ a m 0 = planeVec xP₀ yP₀`. -/
@[simp]
theorem leftTurnGridPoint_zero (xP₀ yP₀ θP₀ θP₁ a : ℝ) (m : ℕ) :
    leftTurnGridPoint xP₀ yP₀ θP₀ θP₁ a m 0 = planeVec xP₀ yP₀ := by
  simp [leftTurnGridPoint]

/-- Every discrete left-turn grid point lies at Euclidean distance `1 / a` from
`leftTurnCenter xP₀ yP₀ θP₀ (1 / a)` whenever `0 < a`. -/
theorem norm_leftTurnGridPoint_sub_leftTurnCenter {a : ℝ} (ha : 0 < a)
    (xP₀ yP₀ θP₀ θP₁ : ℝ) (m i : ℕ) :
    ‖leftTurnGridPoint xP₀ yP₀ θP₀ θP₁ a m i - leftTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ = 1 / a := by
  have h := leftTurnCircle_dist_eq ha xP₀ yP₀ θP₀ (leftTurnGridAngle θP₀ θP₁ m i)
  have hpt : leftTurnGridPoint xP₀ yP₀ θP₀ θP₁ a m i =
      planeVec (xP₀ + (1 / a) * (Real.sin (leftTurnGridAngle θP₀ θP₁ m i) - Real.sin θP₀))
        (yP₀ - (1 / a) * (Real.cos (leftTurnGridAngle θP₀ θP₁ m i) - Real.cos θP₀)) := by
    rw [leftTurnGridPoint_def]
    congr 1 <;> ring
  rwa [hpt]

/-- `i`-th discrete heading angle `θP₀ + i * ((θP₂ - θP₀) / m)` along the right circular arc. -/
@[expose] noncomputable def rightTurnGridAngle (θP₀ θP₂ : ℝ) (m i : ℕ) : ℝ :=
  θP₀ + (i : ℝ) * ((θP₂ - θP₀) / (m : ℝ))

/-- Definitional unfolding of `rightTurnGridAngle`. -/
theorem rightTurnGridAngle_def (θP₀ θP₂ : ℝ) (m i : ℕ) :
    rightTurnGridAngle θP₀ θP₂ m i = θP₀ + (i : ℝ) * ((θP₂ - θP₀) / (m : ℝ)) :=
  rfl

/-- Initial right-turn grid angle `rightTurnGridAngle θP₀ θP₂ m 0 = θP₀`. -/
@[simp]
theorem rightTurnGridAngle_zero (θP₀ θP₂ : ℝ) (m : ℕ) :
    rightTurnGridAngle θP₀ θP₂ m 0 = θP₀ := by
  simp [rightTurnGridAngle]

/-- Step recurrence for `rightTurnGridAngle`. -/
theorem rightTurnGridAngle_succ (θP₀ θP₂ : ℝ) (m i : ℕ) :
    rightTurnGridAngle θP₀ θP₂ m (i + 1) =
      rightTurnGridAngle θP₀ θP₂ m i + (θP₂ - θP₀) / (m : ℝ) := by
  simp only [rightTurnGridAngle, Nat.cast_add, Nat.cast_one]
  ring

/-- Terminal right-turn grid angle `rightTurnGridAngle θP₀ θP₂ m m = θP₂` whenever `m ≠ 0`. -/
theorem rightTurnGridAngle_self {θP₀ θP₂ : ℝ} {m : ℕ} (hm : m ≠ 0) :
    rightTurnGridAngle θP₀ θP₂ m m = θP₂ := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  simp only [rightTurnGridAngle]
  field_simp [hm']
  ring

/-- `i`-th discrete planar point along the pursuer's right circular turning arc. -/
@[expose] noncomputable def rightTurnGridPoint (xP₀ yP₀ θP₀ θP₂ a : ℝ) (m i : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  let θ := rightTurnGridAngle θP₀ θP₂ m i
  planeVec (xP₀ - (Real.sin θ - Real.sin θP₀) / a) (yP₀ + (Real.cos θ - Real.cos θP₀) / a)

/-- Definitional unfolding of `rightTurnGridPoint`. -/
theorem rightTurnGridPoint_def (xP₀ yP₀ θP₀ θP₂ a : ℝ) (m i : ℕ) :
    rightTurnGridPoint xP₀ yP₀ θP₀ θP₂ a m i =
      planeVec (xP₀ - (Real.sin (rightTurnGridAngle θP₀ θP₂ m i) - Real.sin θP₀) / a)
        (yP₀ + (Real.cos (rightTurnGridAngle θP₀ θP₂ m i) - Real.cos θP₀) / a) :=
  rfl

/-- Initial right-turn grid point `rightTurnGridPoint xP₀ yP₀ θP₀ θP₂ a m 0 = planeVec xP₀ yP₀`. -/
@[simp]
theorem rightTurnGridPoint_zero (xP₀ yP₀ θP₀ θP₂ a : ℝ) (m : ℕ) :
    rightTurnGridPoint xP₀ yP₀ θP₀ θP₂ a m 0 = planeVec xP₀ yP₀ := by
  simp [rightTurnGridPoint]

/-- Every discrete right-turn grid point lies at Euclidean distance `1 / a` from
`rightTurnCenter xP₀ yP₀ θP₀ (1 / a)` whenever `0 < a`. -/
theorem norm_rightTurnGridPoint_sub_rightTurnCenter {a : ℝ} (ha : 0 < a)
    (xP₀ yP₀ θP₀ θP₂ : ℝ) (m i : ℕ) :
    ‖rightTurnGridPoint xP₀ yP₀ θP₀ θP₂ a m i - rightTurnCenter xP₀ yP₀ θP₀ (1 / a)‖ = 1 / a := by
  have h := rightTurnCircle_dist_eq ha xP₀ yP₀ θP₀ (rightTurnGridAngle θP₀ θP₂ m i)
  have hpt : rightTurnGridPoint xP₀ yP₀ θP₀ θP₂ a m i =
      planeVec (xP₀ - (1 / a) * (Real.sin (rightTurnGridAngle θP₀ θP₂ m i) - Real.sin θP₀))
        (yP₀ + (1 / a) * (Real.cos (rightTurnGridAngle θP₀ θP₂ m i) - Real.cos θP₀)) := by
    rw [rightTurnGridPoint_def]
    congr 1 <;> ring
  rwa [hpt]

/-- `i`-th discrete planar point along the pursuer's terminal straight-line segment of length `ξ₃`
departing from the exit of the `(ξ₁, ξ₂)` turning arcs with heading `thetaP2 θP₀ a ξ₁ ξ₂`. -/
@[expose] noncomputable def straightGridPoint (xP₀ yP₀ θP₀ a ξ₁ ξ₂ ξ₃ : ℝ) (m i : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  let θ₂ := thetaP2 θP₀ a ξ₁ ξ₂
  let s := (i : ℝ) * (ξ₃ / (m : ℝ))
  planeVec (pursuerEndX xP₀ θP₀ a ξ₁ ξ₂ 0 + s * Real.cos θ₂)
    (pursuerEndY yP₀ θP₀ a ξ₁ ξ₂ 0 + s * Real.sin θ₂)

/-- Definitional unfolding of `straightGridPoint`. -/
theorem straightGridPoint_def (xP₀ yP₀ θP₀ a ξ₁ ξ₂ ξ₃ : ℝ) (m i : ℕ) :
    straightGridPoint xP₀ yP₀ θP₀ a ξ₁ ξ₂ ξ₃ m i =
      planeVec
        (pursuerEndX xP₀ θP₀ a ξ₁ ξ₂ 0 +
          (i : ℝ) * (ξ₃ / (m : ℝ)) * Real.cos (thetaP2 θP₀ a ξ₁ ξ₂))
        (pursuerEndY yP₀ θP₀ a ξ₁ ξ₂ 0 +
          (i : ℝ) * (ξ₃ / (m : ℝ)) * Real.sin (thetaP2 θP₀ a ξ₁ ξ₂)) :=
  rfl

/-- Initial straight-line grid point `straightGridPoint xP₀ yP₀ θP₀ a ξ₁ ξ₂ ξ₃ m 0` coincides
with the turning-arc exit point `pursuerEndPos xP₀ yP₀ θP₀ a ξ₁ ξ₂ 0`. -/
@[simp]
theorem straightGridPoint_zero (xP₀ yP₀ θP₀ a ξ₁ ξ₂ ξ₃ : ℝ) (m : ℕ) :
    straightGridPoint xP₀ yP₀ θP₀ a ξ₁ ξ₂ ξ₃ m 0 =
      pursuerEndPos xP₀ yP₀ θP₀ a ξ₁ ξ₂ 0 := by
  simp [straightGridPoint, pursuerEndPos_def]

/-- Terminal straight-line grid point `straightGridPoint xP₀ yP₀ θP₀ a ξ₁ ξ₂ ξ₃ m m` (`m ≠ 0`)
coincides with `pursuerEndPos xP₀ yP₀ θP₀ a ξ₁ ξ₂ ξ₃`. -/
theorem straightGridPoint_self {xP₀ yP₀ θP₀ a ξ₁ ξ₂ ξ₃ : ℝ} {m : ℕ} (hm : m ≠ 0) :
    straightGridPoint xP₀ yP₀ θP₀ a ξ₁ ξ₂ ξ₃ m m =
      pursuerEndPos xP₀ yP₀ θP₀ a ξ₁ ξ₂ ξ₃ := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  rw [straightGridPoint_def, pursuerEndPos_def, pursuerEndX_def, pursuerEndY_def,
    pursuerEndX_def, pursuerEndY_def]
  congr 1 <;> (simp only [zero_mul, add_zero]; field_simp [hm'])

/-- For any feasible interception solution `ξ` (`0 < prob.vP`, `0 < prob.vT`, `k ≠ 0`, `m ≠ 0`),
the terminal discrete target grid point coincides with the terminal discrete pursuer straight-line
grid point. -/
theorem targetGridPoint_end_eq_straightGridPoint_end {prob : InterceptionProblem}
    {ξ : PathLengths} (hvP : 0 < prob.vP) (hvT : 0 < prob.vT)
    (hfeas : prob.IsFeasible ξ) {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) :
    targetGridPoint prob.xT₀ prob.yT₀ prob.θT prob.vT 0 (ξ.target / prob.vT) k k =
      straightGridPoint prob.xP₀ prob.yP₀ prob.θP₀ prob.a ξ.leftArc ξ.rightArc ξ.straight m m := by
  obtain ⟨hcoinc, _⟩ :=
    (isFeasible_iff_coincidence_and_equal_time prob ξ hvP.ne' hvT.ne').1 hfeas
  rw [targetGridPoint_end_eq_targetEndPos hvT.ne' hk, straightGridPoint_self hm, hcoinc]

end Papers.arxiv_2310_17856
