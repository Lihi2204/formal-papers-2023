module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najam Us Saqib, Shumei Hou, Sung Ho Chae,
   Sang-Woon Jeon, "Reconfigurable Intelligent Surface Aided Hybrid Beamforming: Optimal
   Placement and Beamforming Design", arXiv:2303.11763 (v1), https://arxiv.org/abs/2303.11763v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2303_11763.PlacementOptimization

/-!
# Section III-B: Geometric Construction and Ordering of the RIS Candidate Set (Algorithm 1)

This module formalizes Section III-B, Algorithm 1 (`\label{alg:construction_Q}`, lines 349–383),
Fig. 4(b), and equation (18) of `arXiv:2303.11763v1` using standard Lean axioms and genuine 2D
Euclidean geometry:
- **Ray–Boundary Exit on $\mathcal{S} = [0, S_x] \times [0, S_y]$**: Exact first positive
  boundary exit time `rayExitParam` and boundary intersection point `rayBoundaryExit` on
  `fourSideWalls2D Sx Sy`, together with interior stay and exit properties.
- **Exact Obstacle Tangent Rays**: Exact unit tangent ray directions `circleTangentDir` for
  circular obstacles (with unit norm, quadratic distance formula, exact boundary tangency and
  orthogonality, and open-disk disjointness) and endpoint rays `wallTangentDirVec` for wall
  obstacles, combined into `obstacleTangentDir` and `obstacleTangentBoundaryPoint`.
- **Algorithm 1 (`constructCandidateSetAlg1`)**: Filtering all $2I$ obstacle-side tangent rays by
  line-of-sight against all other obstacles (`otherObstaclesRegion`, `IsUnblockedTangentRay`),
  establishing $|\mathcal{Q}^*| \le 2I$ and $\mathcal{Q}^* \subseteq \partial\mathcal{S}$.
- **Clockwise Perimeter Ordering & Zero-Padded Input (Equation 18)**: Exact clockwise perimeter
  coordinate `clockwisePerimeterCoord` starting from $(0, 0)$ (injective on $\partial\mathcal{S}$),
  sorted candidate list `orderedCandidateList`, and zero-padded $2I$-vector `paddedCandidateInput`.
- **Table II Geometric Non-Vacuity Witness**: Exact rational evaluation on $(S_x, S_y) = (10, 10)$,
  $\mathbf{q}_0 = (5, 5)$, and a circular obstacle of center $(5, 15/2)$ and radius $3/2$.
-/

public section

namespace Papers.arxiv_2303_11763

/-! ## Ray–Boundary Exit on $\mathcal{S} = [0, S_x] \times [0, S_y]$ -/

private noncomputable def axisExitParam (S a v : ℝ) : ℝ :=
  if 0 < v then (S - a) / v else -a / v

private theorem axisExitParam_pos {S a v : ℝ} (ha0 : 0 < a) (haS : a < S) (hv : v ≠ 0) :
    0 < axisExitParam S a v := by
  dsimp only [axisExitParam]
  split_ifs with h
  · exact div_pos (sub_pos.mpr haS) h
  · exact div_pos_of_neg_of_neg (neg_lt_zero.mpr ha0) (lt_of_le_of_ne (not_lt.mp h) hv)

private theorem axisExitParam_bounds {S a v t : ℝ} (ha0 : 0 < a) (haS : a < S) (hv : v ≠ 0)
    (ht0 : 0 ≤ t) (ht : t ≤ axisExitParam S a v) :
    0 ≤ a + t * v ∧ a + t * v ≤ S := by
  dsimp only [axisExitParam] at ht
  split_ifs at ht with h
  · have htv : t * v ≤ S - a := by
      have := mul_le_mul_of_nonneg_right ht (le_of_lt h)
      rwa [div_mul_cancel₀ _ (ne_of_gt h)] at this
    exact ⟨by nlinarith, by linarith⟩
  · have hlt : v < 0 := lt_of_le_of_ne (not_lt.mp h) hv
    have htv : -a ≤ t * v := by
      have := mul_le_mul_of_nonpos_right ht (le_of_lt hlt)
      rwa [div_mul_cancel₀ _ (ne_of_lt hlt)] at this
    exact ⟨by linarith, by nlinarith⟩

private theorem axisExitParam_hit {S a v : ℝ} (hv : v ≠ 0) :
    a + axisExitParam S a v * v = 0 ∨ a + axisExitParam S a v * v = S := by
  dsimp only [axisExitParam]
  split_ifs with h
  · right; rw [div_mul_cancel₀ _ (ne_of_gt h)]; ring
  · left; rw [div_mul_cancel₀ _ hv]; ring

private theorem axisExitParam_outside {S a v t : ℝ} (hv : v ≠ 0)
    (ht : axisExitParam S a v < t) : a + t * v < 0 ∨ S < a + t * v := by
  dsimp only [axisExitParam] at ht
  split_ifs at ht with h
  · right
    have htv : S - a < t * v := by
      have := mul_lt_mul_of_pos_right ht h
      rwa [div_mul_cancel₀ _ (ne_of_gt h)] at this
    linarith
  · left
    have hlt : v < 0 := lt_of_le_of_ne (not_lt.mp h) hv
    have htv : t * v < -a := by
      have := mul_lt_mul_of_neg_right ht hlt
      rwa [div_mul_cancel₀ _ (ne_of_lt hlt)] at this
    linarith

/-- Exact first positive intersection parameter $t^* > 0$ at which the ray
$t \mapsto \mathbf{q}_0 + t \mathbf{d}$ exits $\mathcal{S} = [0, S_x] \times [0, S_y]$ through
the four side walls $\partial\mathcal{S}$ (returns $0$ when $\mathbf{d} = \mathbf{0}$). -/
noncomputable def rayExitParam (Sx Sy : ℝ) (q0 d : Point2D) : ℝ :=
  if d 0 ≠ 0 ∧ d 1 ≠ 0 then
    min (axisExitParam Sx (q0 0) (d 0)) (axisExitParam Sy (q0 1) (d 1))
  else if d 0 ≠ 0 then axisExitParam Sx (q0 0) (d 0)
  else if d 1 ≠ 0 then axisExitParam Sy (q0 1) (d 1)
  else 0

theorem rayExitParam_def (Sx Sy : ℝ) (q0 d : Point2D) :
    rayExitParam Sx Sy q0 d =
      if d 0 ≠ 0 ∧ d 1 ≠ 0 then
        min (if 0 < d 0 then (Sx - q0 0) / d 0 else -q0 0 / d 0)
            (if 0 < d 1 then (Sy - q0 1) / d 1 else -q0 1 / d 1)
      else if d 0 ≠ 0 then (if 0 < d 0 then (Sx - q0 0) / d 0 else -q0 0 / d 0)
      else if d 1 ≠ 0 then (if 0 < d 1 then (Sy - q0 1) / d 1 else -q0 1 / d 1)
      else 0 := by
  rfl

/-- Intersection point $\mathbf{q}_0 + t^* \mathbf{d} \in \partial\mathcal{S}$ of the ray from
$\mathbf{q}_0$ in direction $\mathbf{d}$ with the four side walls of $\mathcal{S}$. -/
noncomputable def rayBoundaryExit (Sx Sy : ℝ) (q0 d : Point2D) : Point2D :=
  q0 + rayExitParam Sx Sy q0 d • d

theorem rayBoundaryExit_def (Sx Sy : ℝ) (q0 d : Point2D) :
    rayBoundaryExit Sx Sy q0 d = q0 + rayExitParam Sx Sy q0 d • d := by
  rfl

private theorem coord_ne_zero_of_ne_zero {d : Point2D} (hd : d ≠ 0) : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
  by_contra h
  push Not at h
  apply hd
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

/-- Any ray from an interior point $\mathbf{q}_0 \in (0, S_x) \times (0, S_y)$ in a nonzero
direction $\mathbf{d} \neq \mathbf{0}$ has a strictly positive boundary exit parameter $t^* > 0$. -/
theorem rayExitParam_pos {Sx Sy : ℝ} {q0 d : Point2D}
    (hq0 : 0 < q0 0 ∧ q0 0 < Sx ∧ 0 < q0 1 ∧ q0 1 < Sy) (hd : d ≠ 0) :
    0 < rayExitParam Sx Sy q0 d := by
  rcases hq0 with ⟨hx0, hxS, hy0, hyS⟩
  dsimp only [rayExitParam]
  split_ifs with h1 h2 h3
  · exact lt_min (axisExitParam_pos hx0 hxS h1.1) (axisExitParam_pos hy0 hyS h1.2)
  · exact axisExitParam_pos hx0 hxS h2
  · exact axisExitParam_pos hy0 hyS h3
  · exfalso
    rcases coord_ne_zero_of_ne_zero hd with h0 | h1'
    · exact h2 h0
    · exact h3 h1'

/-- For every $0 \le t \le t^*$, the ray point $\mathbf{q}_0 + t \mathbf{d}$ remains inside the
2D indoor region $\mathcal{S} = [0, S_x] \times [0, S_y]$. -/
theorem ray_mem_indoorRegion2D_of_le_rayExitParam {Sx Sy : ℝ} {q0 d : Point2D} {t : ℝ}
    (hq0 : 0 < q0 0 ∧ q0 0 < Sx ∧ 0 < q0 1 ∧ q0 1 < Sy) (ht0 : 0 ≤ t)
    (ht : t ≤ rayExitParam Sx Sy q0 d) : q0 + t • d ∈ indoorRegion2D Sx Sy := by
  rcases hq0 with ⟨hx0, hxS, hy0, hyS⟩
  rw [mem_indoorRegion2D_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  dsimp only [rayExitParam] at ht
  split_ifs at ht with h1 h2 h3
  · have hx := axisExitParam_bounds hx0 hxS h1.1 ht0 (ht.trans (min_le_left _ _))
    have hy := axisExitParam_bounds hy0 hyS h1.2 ht0 (ht.trans (min_le_right _ _))
    exact ⟨hx.1, hx.2, hy.1, hy.2⟩
  · have hd1 : d 1 = 0 := by by_contra hne; exact h1 ⟨h2, hne⟩
    have hx := axisExitParam_bounds hx0 hxS h2 ht0 ht
    simp only [hd1, mul_zero, add_zero]
    exact ⟨hx.1, hx.2, le_of_lt hy0, le_of_lt hyS⟩
  · have hd0 : d 0 = 0 := not_not.mp h2
    have hy := axisExitParam_bounds hy0 hyS h3 ht0 ht
    simp only [hd0, mul_zero, add_zero]
    exact ⟨le_of_lt hx0, le_of_lt hxS, hy.1, hy.2⟩
  · have hd0 : d 0 = 0 := not_not.mp h2
    have hd1 : d 1 = 0 := not_not.mp h3
    simp only [hd0, hd1, mul_zero, add_zero]
    exact ⟨le_of_lt hx0, le_of_lt hxS, le_of_lt hy0, le_of_lt hyS⟩

/-- For any $t > t^*$ along a nonzero ray from the interior, the point $\mathbf{q}_0 + t \mathbf{d}$
lies strictly outside the 2D indoor region $\mathcal{S} = [0, S_x] \times [0, S_y]$. -/
theorem ray_not_mem_indoorRegion2D_of_gt_rayExitParam {Sx Sy : ℝ} {q0 d : Point2D} {t : ℝ}
    (hd : d ≠ 0) (ht : rayExitParam Sx Sy q0 d < t) : q0 + t • d ∉ indoorRegion2D Sx Sy := by
  rw [mem_indoorRegion2D_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rintro ⟨hx0, hxS, hy0, hyS⟩
  dsimp only [rayExitParam] at ht
  split_ifs at ht with h1 h2 h3
  · rcases min_lt_iff.mp ht with htx | hty
    · rcases axisExitParam_outside h1.1 htx with hlt | hgt <;> linarith
    · rcases axisExitParam_outside h1.2 hty with hlt | hgt <;> linarith
  · rcases axisExitParam_outside h2 ht with hlt | hgt <;> linarith
  · rcases axisExitParam_outside h3 ht with hlt | hgt <;> linarith
  · rcases coord_ne_zero_of_ne_zero hd with h0 | h1'
    · exact h2 h0
    · exact h3 h1'

/-- The ray boundary exit point $\mathbf{q}_0 + t^* \mathbf{d}$ lies on the four side walls
$\partial\mathcal{S}$ whenever $\mathbf{q}_0 \in (0, S_x) \times (0, S_y)$ and
$\mathbf{d} \neq \mathbf{0}$. -/
theorem rayBoundaryExit_mem_fourSideWalls2D {Sx Sy : ℝ} {q0 d : Point2D}
    (hq0 : 0 < q0 0 ∧ q0 0 < Sx ∧ 0 < q0 1 ∧ q0 1 < Sy) (hd : d ≠ 0) :
    rayBoundaryExit Sx Sy q0 d ∈ fourSideWalls2D Sx Sy := by
  rw [mem_fourSideWalls2D_iff, rayBoundaryExit_def]
  refine ⟨ray_mem_indoorRegion2D_of_le_rayExitParam hq0
    (le_of_lt (rayExitParam_pos hq0 hd)) le_rfl, ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  dsimp only [rayExitParam]
  split_ifs with h1 h2 h3
  · rcases min_choice (axisExitParam Sx (q0 0) (d 0)) (axisExitParam Sy (q0 1) (d 1)) with h | h
    · rw [h]
      rcases axisExitParam_hit (S := Sx) (a := q0 0) h1.1 with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
    · rw [h]
      rcases axisExitParam_hit (S := Sy) (a := q0 1) h1.2 with hy | hy
      · exact Or.inr (Or.inr (Or.inl hy))
      · exact Or.inr (Or.inr (Or.inr hy))
  · rcases axisExitParam_hit (S := Sx) (a := q0 0) h2 with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
  · rcases axisExitParam_hit (S := Sy) (a := q0 1) h3 with hy | hy
    · exact Or.inr (Or.inr (Or.inl hy))
    · exact Or.inr (Or.inr (Or.inr hy))
  · exfalso
    rcases coord_ne_zero_of_ne_zero hd with h0 | h1'
    · exact h2 h0
    · exact h3 h1'

/-! ## Exact Two Tangent Directions from $\mathbf{q}_0$ to Each Obstacle -/

/-- Exact unit tangent ray direction from BS position $\mathbf{q}_0$ to a circular obstacle
`c`, with `side = true` and `side = false` selecting the two opposite tangent sides
(Section III-B, Algorithm 1, line 373; Fig. 4b). -/
noncomputable def circleTangentDir (q0 : Point2D) (c : CircularObstacle) (side : Bool) : Point2D :=
  let v := c.center - q0
  let dist := ‖v‖
  let u := dist⁻¹ • v
  let uPerp := mkPoint2D (-u 1) (u 0)
  let sinA := c.radius / dist
  let cosA := Real.sqrt (dist ^ 2 - c.radius ^ 2) / dist
  cosA • u + (if side then sinA else -sinA) • uPerp

theorem circleTangentDir_def (q0 : Point2D) (c : CircularObstacle) (side : Bool) :
    circleTangentDir q0 c side =
      let v := c.center - q0
      let dist := ‖v‖
      let u := dist⁻¹ • v
      let uPerp := mkPoint2D (-u 1) (u 0)
      let sinA := c.radius / dist
      let cosA := Real.sqrt (dist ^ 2 - c.radius ^ 2) / dist
      cosA • u + (if side then sinA else -sinA) • uPerp := by
  rfl

private theorem norm_sq_point2D (x : Point2D) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem inner_point2D (x y : Point2D) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private theorem circleTangentDir_coord_identities {q0 : Point2D} {c : CircularObstacle}
    (side : Bool) (hr : 0 ≤ c.radius) (hdist : c.radius < ‖c.center - q0‖) :
    let v := c.center - q0
    let d := circleTangentDir q0 c side
    (d 0) ^ 2 + (d 1) ^ 2 = 1 ∧
      d 0 * v 0 + d 1 * v 1 = Real.sqrt (‖v‖ ^ 2 - c.radius ^ 2) := by
  intro v d
  have hpos : 0 < ‖v‖ := lt_of_le_of_lt hr hdist
  have hne : ‖v‖ ≠ 0 := ne_of_gt hpos
  have hsub : 0 ≤ ‖v‖ ^ 2 - c.radius ^ 2 := by nlinarith
  have hsq_v : (v 0) ^ 2 + (v 1) ^ 2 = ‖v‖ ^ 2 := (norm_sq_point2D v).symm
  have hsqrt_sq : Real.sqrt (‖v‖ ^ 2 - c.radius ^ 2) ^ 2 = ‖v‖ ^ 2 - c.radius ^ 2 :=
    Real.sq_sqrt hsub
  set cosA := Real.sqrt (‖v‖ ^ 2 - c.radius ^ 2) / ‖v‖
  set sinA := c.radius / ‖v‖
  set s := if side then sinA else -sinA
  have hs_sq : s ^ 2 = sinA ^ 2 := by cases side <;> simp [s]
  have hcs : cosA ^ 2 + s ^ 2 = 1 := by
    rw [hs_sq]
    dsimp only [cosA, sinA]
    rw [div_pow, div_pow, ← add_div, hsqrt_sq]
    field_simp [hne]
    ring
  have hd0 : d 0 = cosA * (‖v‖⁻¹ * v 0) + s * (-(‖v‖⁻¹ * v 1)) := by
    cases side <;> simp [d, circleTangentDir_def, v, cosA, sinA, s]
  have hd1 : d 1 = cosA * (‖v‖⁻¹ * v 1) + s * (‖v‖⁻¹ * v 0) := by
    cases side <;> simp [d, circleTangentDir_def, v, cosA, sinA, s]
  have hu_sq : (‖v‖⁻¹ * v 0) ^ 2 + (‖v‖⁻¹ * v 1) ^ 2 = 1 := by
    calc (‖v‖⁻¹ * v 0) ^ 2 + (‖v‖⁻¹ * v 1) ^ 2
      _ = (‖v‖⁻¹) ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
      _ = (‖v‖⁻¹) ^ 2 * ‖v‖ ^ 2 := by rw [hsq_v]
      _ = 1 := by field_simp [hne]
  constructor
  · rw [hd0, hd1]
    calc (cosA * (‖v‖⁻¹ * v 0) + s * -(‖v‖⁻¹ * v 1)) ^ 2 +
          (cosA * (‖v‖⁻¹ * v 1) + s * (‖v‖⁻¹ * v 0)) ^ 2
      _ = (cosA ^ 2 + s ^ 2) * ((‖v‖⁻¹ * v 0) ^ 2 + (‖v‖⁻¹ * v 1) ^ 2) := by ring
      _ = 1 * 1 := by rw [hcs, hu_sq]
      _ = 1 := mul_one 1
  · rw [hd0, hd1]
    calc (cosA * (‖v‖⁻¹ * v 0) + s * -(‖v‖⁻¹ * v 1)) * v 0 +
          (cosA * (‖v‖⁻¹ * v 1) + s * (‖v‖⁻¹ * v 0)) * v 1
      _ = cosA * (‖v‖⁻¹ * ((v 0) ^ 2 + (v 1) ^ 2)) := by ring
      _ = cosA * (‖v‖⁻¹ * ‖v‖ ^ 2) := by rw [hsq_v]
      _ = Real.sqrt (‖v‖ ^ 2 - c.radius ^ 2) := by dsimp only [cosA]; field_simp [hne]

/-- Whenever $\mathbf{q}_0$ lies strictly outside a circular obstacle `c` ($0 \le r < \|\mathbf{c} -
\mathbf{q}_0\|$), both tangent directions have unit Euclidean norm. -/
theorem norm_circleTangentDir {q0 : Point2D} {c : CircularObstacle} (side : Bool)
    (hr : 0 ≤ c.radius) (hdist : c.radius < ‖c.center - q0‖) :
    ‖circleTangentDir q0 c side‖ = 1 := by
  have h1 := (circleTangentDir_coord_identities side hr hdist).1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [h1, Real.sqrt_one]

/-- Whenever $\mathbf{q}_0$ lies strictly outside a circular obstacle `c`, both tangent directions
are nonzero. -/
theorem circleTangentDir_ne_zero {q0 : Point2D} {c : CircularObstacle} (side : Bool)
    (hr : 0 ≤ c.radius) (hdist : c.radius < ‖c.center - q0‖) :
    circleTangentDir q0 c side ≠ 0 := by
  intro h
  have hnorm := norm_circleTangentDir side hr hdist
  rw [h, norm_zero] at hnorm
  norm_num at hnorm

/-- Exact squared distance from any point on the tangent ray $\mathbf{q}_0 + t \mathbf{d}$ to the
center of circular obstacle `c`:
$\|(\mathbf{q}_0 + t \mathbf{d}) - \mathbf{c}\|^2 = (t - \sqrt{\|\mathbf{c}-\mathbf{q}_0\|^2 -
r^2})^2 + r^2$. -/
theorem circleTangentDir_dist_sq {q0 : Point2D} {c : CircularObstacle} (side : Bool)
    (hr : 0 ≤ c.radius) (hdist : c.radius < ‖c.center - q0‖) (t : ℝ) :
    ‖(q0 + t • circleTangentDir q0 c side) - c.center‖ ^ 2 =
      (t - Real.sqrt (‖c.center - q0‖ ^ 2 - c.radius ^ 2)) ^ 2 + c.radius ^ 2 := by
  set v := c.center - q0
  set d := circleTangentDir q0 c side
  rcases circleTangentDir_coord_identities side hr hdist with ⟨hd_sq, hdot⟩
  have hsub : 0 ≤ ‖v‖ ^ 2 - c.radius ^ 2 := by nlinarith
  have hsqrt_sq : Real.sqrt (‖v‖ ^ 2 - c.radius ^ 2) ^ 2 = ‖v‖ ^ 2 - c.radius ^ 2 :=
    Real.sq_sqrt hsub
  have hv_sq : (v 0) ^ 2 + (v 1) ^ 2 = ‖v‖ ^ 2 := (norm_sq_point2D v).symm
  have hdiff : (q0 + t • d) - c.center = t • d - v := by
    ext i; simp only [v, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hdiff, norm_sq_point2D]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  calc (t * d 0 - v 0) ^ 2 + (t * d 1 - v 1) ^ 2
    _ = t ^ 2 * ((d 0) ^ 2 + (d 1) ^ 2) - 2 * t * (d 0 * v 0 + d 1 * v 1) +
          ((v 0) ^ 2 + (v 1) ^ 2) := by ring
    _ = t ^ 2 * 1 - 2 * t * Real.sqrt (‖v‖ ^ 2 - c.radius ^ 2) + ‖v‖ ^ 2 := by
      rw [hd_sq, hdot, hv_sq]
    _ = (t - Real.sqrt (‖v‖ ^ 2 - c.radius ^ 2)) ^ 2 + c.radius ^ 2 := by
      nlinarith [hsqrt_sq]

/-- Exact tangency at $t_0 = \sqrt{\|\mathbf{c}-\mathbf{q}_0\|^2 - r^2} > 0$: the ray touches the
circle boundary $\|(\mathbf{q}_0 + t_0 \mathbf{d}) - \mathbf{c}\| = r$ and is orthogonal to the
radius vector at the contact point. -/
theorem circleTangentDir_tangent_point {q0 : Point2D} {c : CircularObstacle} (side : Bool)
    (hr : 0 ≤ c.radius) (hdist : c.radius < ‖c.center - q0‖) :
    let t0 := Real.sqrt (‖c.center - q0‖ ^ 2 - c.radius ^ 2)
    let d := circleTangentDir q0 c side
    0 < t0 ∧ ‖(q0 + t0 • d) - c.center‖ = c.radius ∧
      inner ℝ ((q0 + t0 • d) - c.center) d = 0 := by
  intro t0 d
  have hpos_sub : 0 < ‖c.center - q0‖ ^ 2 - c.radius ^ 2 := by nlinarith
  have ht0_pos : 0 < t0 := Real.sqrt_pos.mpr hpos_sub
  have hsq := circleTangentDir_dist_sq side hr hdist t0
  simp only [t0, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at hsq
  have hrad : ‖(q0 + t0 • d) - c.center‖ = c.radius := by
    have hnonneg : 0 ≤ ‖(q0 + t0 • d) - c.center‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖(q0 + t0 • d) - c.center‖ - c.radius)]
  have horth : inner ℝ ((q0 + t0 • d) - c.center) d = 0 := by
    set v := c.center - q0
    rcases circleTangentDir_coord_identities side hr hdist with ⟨hd_sq, hdot⟩
    have hdiff : (q0 + t0 • d) - c.center = t0 • d - v := by
      ext i; simp only [v, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hdiff, inner_point2D]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    calc (t0 * d 0 - v 0) * d 0 + (t0 * d 1 - v 1) * d 1
      _ = t0 * ((d 0) ^ 2 + (d 1) ^ 2) - (d 0 * v 0 + d 1 * v 1) := by ring
      _ = t0 * 1 - t0 := by rw [hd_sq, hdot]
      _ = 0 := by ring
  exact ⟨ht0_pos, hrad, horth⟩

/-- Neither tangent ray ever enters the open interior of the circular obstacle `c`. -/
theorem circleTangentDir_disjoint_openBall {q0 : Point2D} {c : CircularObstacle} (side : Bool)
    (hr : 0 ≤ c.radius) (hdist : c.radius < ‖c.center - q0‖) (t : ℝ) :
    q0 + t • circleTangentDir q0 c side ∉ Metric.ball c.center c.radius := by
  rw [Metric.mem_ball, dist_eq_norm]
  intro hlt
  have hsq := circleTangentDir_dist_sq side hr hdist t
  have hle : c.radius ^ 2 ≤ ‖(q0 + t • circleTangentDir q0 c side) - c.center‖ ^ 2 := by
    rw [hsq]; linarith [sq_nonneg (t - Real.sqrt (‖c.center - q0‖ ^ 2 - c.radius ^ 2))]
  have hlt_sq : ‖(q0 + t • circleTangentDir q0 c side) - c.center‖ ^ 2 < c.radius ^ 2 := by
    nlinarith [norm_nonneg ((q0 + t • circleTangentDir q0 c side) - c.center)]
  linarith

/-- Exact ray direction from BS position $\mathbf{q}_0$ to the left (`side = true`) or right
(`side = false`) endpoint of a wall-type obstacle `w` (Section III-B, Algorithm 1, line 373). -/
noncomputable def wallTangentDirVec (q0 : Point2D) (w : WallObstacle) (side : Bool) : Point2D :=
  (if side then w.endpointLeft else w.endpointRight) - q0

theorem wallTangentDirVec_def (q0 : Point2D) (w : WallObstacle) (side : Bool) :
    wallTangentDirVec q0 w side = (if side then w.endpointLeft else w.endpointRight) - q0 := by
  rfl

/-- If $\mathbf{q}_0$ is distinct from both endpoints of wall obstacle `w`, both wall endpoint
rays have nonzero direction vector. -/
theorem wallTangentDirVec_ne_zero {q0 : Point2D} {w : WallObstacle} (side : Bool)
    (hL : q0 ≠ w.endpointLeft) (hR : q0 ≠ w.endpointRight) :
    wallTangentDirVec q0 w side ≠ 0 := by
  rw [wallTangentDirVec_def, sub_ne_zero]
  cases side
  · exact hR.symm
  · exact hL.symm

/-- At parameter $t = 1$, the wall tangent ray passes through the exact corresponding endpoint of
wall obstacle `w`. -/
theorem wallTangentDirVec_hits_endpoint (q0 : Point2D) (w : WallObstacle) (side : Bool) :
    q0 + (1 : ℝ) • wallTangentDirVec q0 w side =
      if side then w.endpointLeft else w.endpointRight := by
  rw [wallTangentDirVec_def, one_smul, add_sub_cancel]

/-- Unified tangent ray direction from $\mathbf{q}_0$ to either side (`side : Bool`) of an
obstacle `o` (circular or wall-type). -/
noncomputable def obstacleTangentDir (q0 : Point2D) (o : Obstacle) (side : Bool) : Point2D :=
  match o with
  | Obstacle.circular c => circleTangentDir q0 c side
  | Obstacle.wall w => wallTangentDirVec q0 w side

@[simp]
theorem obstacleTangentDir_circular (q0 : Point2D) (c : CircularObstacle) (side : Bool) :
    obstacleTangentDir q0 (Obstacle.circular c) side = circleTangentDir q0 c side := by
  rfl

@[simp]
theorem obstacleTangentDir_wall (q0 : Point2D) (w : WallObstacle) (side : Bool) :
    obstacleTangentDir q0 (Obstacle.wall w) side = wallTangentDirVec q0 w side := by
  rfl

/-- Boundary intersection point $\mathbf{q}'_j \in \partial\mathcal{S}$ obtained by extending the
tangent ray from $\mathbf{q}_0$ past obstacle `o` (side `side`) to the four side walls
(Algorithm 1, line 374). -/
noncomputable def obstacleTangentBoundaryPoint (Sx Sy : ℝ) (q0 : Point2D) (o : Obstacle)
    (side : Bool) : Point2D :=
  rayBoundaryExit Sx Sy q0 (obstacleTangentDir q0 o side)

theorem obstacleTangentBoundaryPoint_def (Sx Sy : ℝ) (q0 : Point2D) (o : Obstacle) (side : Bool) :
    obstacleTangentBoundaryPoint Sx Sy q0 o side =
      rayBoundaryExit Sx Sy q0 (obstacleTangentDir q0 o side) := by
  rfl

/-! ## Algorithm 1: Construction of the Candidate Set $\mathcal{Q}^*$ (Lines 369–383, Fig. 4b) -/

/-- Union of all obstacles other than obstacle $i$ inside $\mathcal{S} = [0, S_x] \times [0, S_y]$.
In Algorithm 1 (line 376) and Fig. 4(b), obstacle $i$ is tangent to its own ray and does not block
itself, whereas any other obstacle $i' \ne i$ intersecting the ray blocks it. -/
noncomputable def otherObstaclesRegion {I : ℕ} (Sx Sy : ℝ) (obs : Fin I → Obstacle)
    (i : Fin I) : Set Point2D :=
  (⋃ i' : Fin I, if i' ≠ i then (obs i').region else ∅) ∩ indoorRegion2D Sx Sy

@[simp]
theorem mem_otherObstaclesRegion_iff {I : ℕ} (Sx Sy : ℝ) (obs : Fin I → Obstacle) (i : Fin I)
    (q : Point2D) :
    q ∈ otherObstaclesRegion Sx Sy obs i ↔
      (∃ i' : Fin I, i' ≠ i ∧ q ∈ (obs i').region) ∧ q ∈ indoorRegion2D Sx Sy := by
  simp only [otherObstaclesRegion, Set.mem_inter_iff, Set.mem_iUnion, and_congr_left_iff]
  intro _
  constructor
  · rintro ⟨i', hi'⟩
    by_cases hne : i' ≠ i
    · rw [ite_eq_left_iff.mpr (fun h => absurd hne h)] at hi'
      exact ⟨i', hne, hi'⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hi'
      exact False.elim hi'
  · rintro ⟨i', hne, hmem⟩
    exact ⟨i', by rwa [ite_eq_left_iff.mpr (fun h => absurd hne h)]⟩

/-- Predicate asserting that the tangent ray `(i, side)` from $\mathbf{q}_0$ is well-defined
(nonzero direction) and unobstructed by every other obstacle $i' \ne i$ up to its boundary
intersection point $\mathbf{q}'_j$ (Algorithm 1, lines 375–378; Fig. 4b). -/
def IsUnblockedTangentRay {I : ℕ} (Sx Sy : ℝ) (q0 : Point2D) (obs : Fin I → Obstacle)
    (i : Fin I) (side : Bool) : Prop :=
  obstacleTangentDir q0 (obs i) side ≠ 0 ∧
    HasLineOfSight (otherObstaclesRegion Sx Sy obs i) q0
      (obstacleTangentBoundaryPoint Sx Sy q0 (obs i) side)

@[simp]
theorem isUnblockedTangentRay_iff {I : ℕ} (Sx Sy : ℝ) (q0 : Point2D) (obs : Fin I → Obstacle)
    (i : Fin I) (side : Bool) :
    IsUnblockedTangentRay Sx Sy q0 obs i side ↔
      obstacleTangentDir q0 (obs i) side ≠ 0 ∧
        HasLineOfSight (otherObstaclesRegion Sx Sy obs i) q0
          (obstacleTangentBoundaryPoint Sx Sy q0 (obs i) side) := by
  rfl

/-- Algorithm 1 (`\label{alg:construction_Q}`, Section III-B, lines 369–383): finite candidate
set $\mathcal{Q}^* \subseteq \partial\mathcal{S}$ consisting of all boundary intersection points
of unblocked tangent rays from $\mathbf{q}_0$ to the $I$ obstacles. -/
noncomputable def constructCandidateSetAlg1 {I : ℕ} (Sx Sy : ℝ) (q0 : Point2D)
    (obs : Fin I → Obstacle) : Finset Point2D := by
  classical
  exact ((Finset.univ : Finset (Fin I × Bool)).filter
      fun p => IsUnblockedTangentRay Sx Sy q0 obs p.1 p.2).image
    fun p => obstacleTangentBoundaryPoint Sx Sy q0 (obs p.1) p.2

@[simp]
theorem mem_constructCandidateSetAlg1_iff {I : ℕ} (Sx Sy : ℝ) (q0 : Point2D)
    (obs : Fin I → Obstacle) (q : Point2D) :
    q ∈ constructCandidateSetAlg1 Sx Sy q0 obs ↔
      ∃ (i : Fin I) (side : Bool),
        IsUnblockedTangentRay Sx Sy q0 obs i side ∧
          obstacleTangentBoundaryPoint Sx Sy q0 (obs i) side = q := by
  dsimp only [constructCandidateSetAlg1]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]

/-- Section III-B (line 357) and Section V-A (line 595): Algorithm 1 produces at most $2I$
candidate positions, i.e., $|\mathcal{Q}^*| \le 2I$. -/
theorem card_constructCandidateSetAlg1_le {I : ℕ} (Sx Sy : ℝ) (q0 : Point2D)
    (obs : Fin I → Obstacle) :
    (constructCandidateSetAlg1 Sx Sy q0 obs).card ≤ 2 * I := by
  classical
  dsimp only [constructCandidateSetAlg1]
  exact Finset.card_image_le.trans <| (Finset.card_filter_le _ _).trans <| by
    simp [Finset.card_univ, Fintype.card_prod, mul_comm]

/-- Whenever the BS $\mathbf{q}_0$ lies strictly inside $(0, S_x) \times (0, S_y)$, every candidate
position produced by Algorithm 1 lies on the four side walls $\partial\mathcal{S}$. -/
theorem constructCandidateSetAlg1_subset_fourSideWalls2D {I : ℕ} {Sx Sy : ℝ} {q0 : Point2D}
    (obs : Fin I → Obstacle) (hq0 : 0 < q0 0 ∧ q0 0 < Sx ∧ 0 < q0 1 ∧ q0 1 < Sy) :
    ∀ q ∈ constructCandidateSetAlg1 Sx Sy q0 obs, q ∈ fourSideWalls2D Sx Sy := by
  intro q hq
  rw [mem_constructCandidateSetAlg1_iff] at hq
  rcases hq with ⟨i, side, hray, rfl⟩
  exact rayBoundaryExit_mem_fourSideWalls2D hq0 hray.1

/-! ## Clockwise Perimeter Ordering from $(0, 0)$ & Zero-Padded Input (Equation 18, Fig. 4b) -/

/-- Clockwise perimeter arc-length coordinate starting from $(0, 0)$ along the four side walls
$\partial([0, S_x] \times [0, S_y])$ (Section III-B, lines 359–364; Fig. 4b):
- Left wall ($x = 0$, $y: 0 \to S_y$): $y \in [0, S_y]$,
- Top wall ($y = S_y$, $x: 0 \to S_x$): $S_y + x \in (S_y, S_y + S_x]$,
- Right wall ($x = S_x$, $y: S_y \to 0$): $S_y + S_x + (S_y - y) \in (S_y + S_x, 2 S_y + S_x]$,
- Bottom wall ($y = 0$, $x: S_x \to 0$):
  $2 S_y + S_x + (S_x - x) \in (2 S_y + S_x, 2 S_y + 2 S_x)$. -/
noncomputable def clockwisePerimeterCoord (Sx Sy : ℝ) (q : Point2D) : ℝ :=
  if q 0 = 0 then q 1
  else if q 1 = Sy then Sy + q 0
  else if q 0 = Sx then Sy + Sx + (Sy - q 1)
  else if q 1 = 0 then 2 * Sy + Sx + (Sx - q 0)
  else 0

theorem clockwisePerimeterCoord_def (Sx Sy : ℝ) (q : Point2D) :
    clockwisePerimeterCoord Sx Sy q =
      if q 0 = 0 then q 1
      else if q 1 = Sy then Sy + q 0
      else if q 0 = Sx then Sy + Sx + (Sy - q 1)
      else if q 1 = 0 then 2 * Sy + Sx + (Sx - q 0)
      else 0 := by
  rfl

theorem clockwisePerimeterCoord_of_left {Sx Sy : ℝ} {q : Point2D} (hx : q 0 = 0) :
    clockwisePerimeterCoord Sx Sy q = q 1 := by
  rw [clockwisePerimeterCoord_def]; simp [hx]

theorem clockwisePerimeterCoord_of_top {Sx Sy : ℝ} {q : Point2D} (hx : q 0 ≠ 0) (hy : q 1 = Sy) :
    clockwisePerimeterCoord Sx Sy q = Sy + q 0 := by
  rw [clockwisePerimeterCoord_def]; simp [hx, hy]

theorem clockwisePerimeterCoord_of_right {Sx Sy : ℝ} {q : Point2D} (hx0 : q 0 ≠ 0)
    (hy : q 1 ≠ Sy) (hxS : q 0 = Sx) :
    clockwisePerimeterCoord Sx Sy q = Sy + Sx + (Sy - q 1) := by
  rw [clockwisePerimeterCoord_def]
  split_ifs <;> first | rfl | contradiction

theorem clockwisePerimeterCoord_of_bottom {Sx Sy : ℝ} {q : Point2D} (hx0 : q 0 ≠ 0)
    (hxS : q 0 ≠ Sx) (hyS : q 1 ≠ Sy) (hy0 : q 1 = 0) :
    clockwisePerimeterCoord Sx Sy q = 2 * Sy + Sx + (Sx - q 0) := by
  rw [clockwisePerimeterCoord_def]
  split_ifs <;> first | rfl | contradiction

/-- The clockwise perimeter coordinate vanishes at the starting corner $(0, 0)$. -/
@[simp]
theorem clockwisePerimeterCoord_zero (Sx Sy : ℝ) :
    clockwisePerimeterCoord Sx Sy (mkPoint2D 0 0) = 0 := by
  rw [clockwisePerimeterCoord_of_left (by simp)]
  simp

private theorem wall_case_split {Sx Sy : ℝ} {q : Point2D} (hq : q ∈ fourSideWalls2D Sx Sy) :
    (q 0 = 0 ∧ 0 ≤ q 1 ∧ q 1 ≤ Sy ∧ clockwisePerimeterCoord Sx Sy q = q 1) ∨
    (q 1 = Sy ∧ 0 < q 0 ∧ q 0 ≤ Sx ∧ clockwisePerimeterCoord Sx Sy q = Sy + q 0) ∨
    (q 0 = Sx ∧ 0 ≤ q 1 ∧ q 1 < Sy ∧
      clockwisePerimeterCoord Sx Sy q = Sy + Sx + (Sy - q 1)) ∨
    (q 1 = 0 ∧ 0 < q 0 ∧ q 0 < Sx ∧
      clockwisePerimeterCoord Sx Sy q = 2 * Sy + Sx + (Sx - q 0)) := by
  rw [mem_fourSideWalls2D_iff, mem_indoorRegion2D_iff] at hq
  rcases hq with ⟨⟨hx0, hxS, hy0, hyS⟩, hwall⟩
  by_cases h0 : q 0 = 0
  · exact Or.inl ⟨h0, hy0, hyS, clockwisePerimeterCoord_of_left h0⟩
  · have hxpos : 0 < q 0 := lt_of_le_of_ne hx0 (Ne.symm h0)
    by_cases h1 : q 1 = Sy
    · exact Or.inr (Or.inl ⟨h1, hxpos, hxS, clockwisePerimeterCoord_of_top h0 h1⟩)
    · have hylt : q 1 < Sy := lt_of_le_of_ne hyS h1
      by_cases h2 : q 0 = Sx
      · exact Or.inr (Or.inr (Or.inl ⟨h2, hy0, hylt, clockwisePerimeterCoord_of_right h0 h1 h2⟩))
      · have hxlt : q 0 < Sx := lt_of_le_of_ne hxS h2
        have h3 : q 1 = 0 := by
          rcases hwall with h | h | h | h
          · exact absurd h h0
          · exact absurd h h2
          · exact h
          · exact absurd h h1
        exact Or.inr (Or.inr (Or.inr
          ⟨h3, hxpos, hxlt, clockwisePerimeterCoord_of_bottom h0 h2 h1 h3⟩))

/-- Every point on the four side walls $\partial\mathcal{S}$ has a nonnegative clockwise perimeter
coordinate. -/
theorem clockwisePerimeterCoord_nonneg {Sx Sy : ℝ} (hSx : 0 < Sx) (hSy : 0 < Sy) {q : Point2D}
    (hq : q ∈ fourSideWalls2D Sx Sy) : 0 ≤ clockwisePerimeterCoord Sx Sy q := by
  rcases wall_case_split hq with
    ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩ <;> linarith

/-- Every point on the four side walls $\partial\mathcal{S}$ has clockwise perimeter coordinate
strictly less than the total perimeter $2(S_x + S_y)$. -/
theorem clockwisePerimeterCoord_lt_perimeter {Sx Sy : ℝ} (hSx : 0 < Sx) (hSy : 0 < Sy)
    {q : Point2D} (hq : q ∈ fourSideWalls2D Sx Sy) :
    clockwisePerimeterCoord Sx Sy q < boundaryPerimeter Sx Sy := by
  rw [boundaryPerimeter_def]
  rcases wall_case_split hq with
    ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩ <;> linarith

/-- The clockwise perimeter coordinate is injective on the four side walls $\partial\mathcal{S}$
whenever $S_x > 0$ and $S_y > 0$. -/
theorem clockwisePerimeterCoord_injOn_fourSideWalls2D {Sx Sy : ℝ} (hSx : 0 < Sx) (hSy : 0 < Sy) :
    Set.InjOn (clockwisePerimeterCoord Sx Sy) (fourSideWalls2D Sx Sy) := by
  intro p hp q hq heq
  have ext2 : ∀ (h0 : p 0 = q 0) (h1 : p 1 = q 1), p = q := by
    intro h0 h1; ext i; fin_cases i <;> assumption
  rcases wall_case_split hp with
    ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
  rcases wall_case_split hq with
    ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
  exact ext2 (by linarith) (by linarith)

/-- Total, transitive, antisymmetric ordering on $\mathbb{R}^2$ comparing points first by their
clockwise perimeter coordinate from $(0, 0)$ and breaking ties lexicographically by $(x, y)$. -/
def clockwiseLE (Sx Sy : ℝ) (p q : Point2D) : Prop :=
  clockwisePerimeterCoord Sx Sy p < clockwisePerimeterCoord Sx Sy q ∨
    (clockwisePerimeterCoord Sx Sy p = clockwisePerimeterCoord Sx Sy q ∧
      (p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 ≤ q 1)))

theorem clockwiseLE_iff (Sx Sy : ℝ) (p q : Point2D) :
    clockwiseLE Sx Sy p q ↔
      clockwisePerimeterCoord Sx Sy p < clockwisePerimeterCoord Sx Sy q ∨
        (clockwisePerimeterCoord Sx Sy p = clockwisePerimeterCoord Sx Sy q ∧
          (p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 ≤ q 1))) := by
  rfl

private theorem clockwiseLE_total (Sx Sy : ℝ) : Std.Total (clockwiseLE Sx Sy) where
  total p q := by
    rw [clockwiseLE_iff, clockwiseLE_iff]
    rcases lt_trichotomy (clockwisePerimeterCoord Sx Sy p) (clockwisePerimeterCoord Sx Sy q) with
      h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy (p 0) (q 0) with hx | hx | hx
      · exact Or.inl (Or.inr ⟨h, Or.inl hx⟩)
      · rcases le_total (p 1) (q 1) with hy | hy
        · exact Or.inl (Or.inr ⟨h, Or.inr ⟨hx, hy⟩⟩)
        · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨hx.symm, hy⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inl hx⟩)
    · exact Or.inr (Or.inl h)

private theorem clockwiseLE_trans (Sx Sy : ℝ) : IsTrans Point2D (clockwiseLE Sx Sy) where
  trans p q r hpq hqr := by
    rw [clockwiseLE_iff] at hpq hqr ⊢
    rcases hpq with h1 | ⟨he1, h1⟩ <;> rcases hqr with h2 | ⟨he2, h2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · right
      refine ⟨he1.trans he2, ?_⟩
      rcases h1 with hx1 | ⟨hxe1, hy1⟩ <;> rcases h2 with hx2 | ⟨hxe2, hy2⟩
      · exact Or.inl (hx1.trans hx2)
      · exact Or.inl (hxe2 ▸ hx1)
      · exact Or.inl (hxe1.symm ▸ hx2)
      · exact Or.inr ⟨hxe1.trans hxe2, hy1.trans hy2⟩

private theorem clockwiseLE_antisymm (Sx Sy : ℝ) : Std.Antisymm (clockwiseLE Sx Sy) where
  antisymm p q hpq hqp := by
    rw [clockwiseLE_iff] at hpq hqp
    have hc : clockwisePerimeterCoord Sx Sy p = clockwisePerimeterCoord Sx Sy q := by
      rcases hpq with h1 | ⟨h1, _⟩ <;> rcases hqp with h2 | ⟨h2, _⟩ <;> linarith
    have hx : p 0 = q 0 := by
      rcases hpq with h1 | ⟨_, hx1 | ⟨hx1, _⟩⟩ <;> rcases hqp with h2 | ⟨_, hx2 | ⟨hx2, _⟩⟩ <;>
        linarith
    have hy : p 1 = q 1 := by
      rcases hpq with h1 | ⟨_, hx1 | ⟨_, hy1⟩⟩ <;> rcases hqp with h2 | ⟨_, hx2 | ⟨_, hy2⟩⟩ <;>
        linarith
    ext i
    fin_cases i
    · exact hx
    · exact hy

private theorem clockwisePerimeterCoord_le_of_clockwiseLE {Sx Sy : ℝ} {p q : Point2D}
    (h : clockwiseLE Sx Sy p q) :
    clockwisePerimeterCoord Sx Sy p ≤ clockwisePerimeterCoord Sx Sy q := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Candidate list obtained by sorting `QStar` clockwise from $(0, 0)$ along $\partial\mathcal{S}$
(Section III-B, lines 359–364; Fig. 4b). -/
noncomputable def orderedCandidateList (Sx Sy : ℝ) (QStar : Finset Point2D) : List Point2D := by
  classical
  have : Std.Total (clockwiseLE Sx Sy) := clockwiseLE_total Sx Sy
  have : IsTrans Point2D (clockwiseLE Sx Sy) := clockwiseLE_trans Sx Sy
  have : Std.Antisymm (clockwiseLE Sx Sy) := clockwiseLE_antisymm Sx Sy
  exact QStar.sort (clockwiseLE Sx Sy)

@[simp]
theorem orderedCandidateList_length (Sx Sy : ℝ) (QStar : Finset Point2D) :
    (orderedCandidateList Sx Sy QStar).length = QStar.card := by
  classical
  have : Std.Total (clockwiseLE Sx Sy) := clockwiseLE_total Sx Sy
  have : IsTrans Point2D (clockwiseLE Sx Sy) := clockwiseLE_trans Sx Sy
  have : Std.Antisymm (clockwiseLE Sx Sy) := clockwiseLE_antisymm Sx Sy
  dsimp only [orderedCandidateList]
  exact Finset.length_sort (r := clockwiseLE Sx Sy)

@[simp]
theorem orderedCandidateList_mem_iff (Sx Sy : ℝ) (QStar : Finset Point2D) (q : Point2D) :
    q ∈ orderedCandidateList Sx Sy QStar ↔ q ∈ QStar := by
  classical
  have : Std.Total (clockwiseLE Sx Sy) := clockwiseLE_total Sx Sy
  have : IsTrans Point2D (clockwiseLE Sx Sy) := clockwiseLE_trans Sx Sy
  have : Std.Antisymm (clockwiseLE Sx Sy) := clockwiseLE_antisymm Sx Sy
  dsimp only [orderedCandidateList]
  exact Finset.mem_sort (r := clockwiseLE Sx Sy)

theorem orderedCandidateList_nodup (Sx Sy : ℝ) (QStar : Finset Point2D) :
    (orderedCandidateList Sx Sy QStar).Nodup := by
  classical
  have : Std.Total (clockwiseLE Sx Sy) := clockwiseLE_total Sx Sy
  have : IsTrans Point2D (clockwiseLE Sx Sy) := clockwiseLE_trans Sx Sy
  have : Std.Antisymm (clockwiseLE Sx Sy) := clockwiseLE_antisymm Sx Sy
  dsimp only [orderedCandidateList]
  exact Finset.sort_nodup (r := clockwiseLE Sx Sy) QStar

/-- The elements of `orderedCandidateList` are sorted in nondecreasing clockwise perimeter order
starting from $(0, 0)$. -/
theorem orderedCandidateList_pairwise_clockwise (Sx Sy : ℝ) (QStar : Finset Point2D) :
    (orderedCandidateList Sx Sy QStar).Pairwise
      (fun p q => clockwisePerimeterCoord Sx Sy p ≤ clockwisePerimeterCoord Sx Sy q) := by
  classical
  have : Std.Total (clockwiseLE Sx Sy) := clockwiseLE_total Sx Sy
  have : IsTrans Point2D (clockwiseLE Sx Sy) := clockwiseLE_trans Sx Sy
  have : Std.Antisymm (clockwiseLE Sx Sy) := clockwiseLE_antisymm Sx Sy
  dsimp only [orderedCandidateList]
  exact (Finset.pairwise_sort QStar (clockwiseLE Sx Sy)).imp
    fun h => clockwisePerimeterCoord_le_of_clockwiseLE h

/-- When `QStar ⊆ fourSideWalls2D Sx Sy` and $S_x, S_y > 0$, `orderedCandidateList` is strictly
increasing in clockwise perimeter order starting from $(0, 0)$. -/
theorem orderedCandidateList_pairwise_strict_clockwise {Sx Sy : ℝ} (hSx : 0 < Sx) (hSy : 0 < Sy)
    {QStar : Finset Point2D} (hsub : ∀ q ∈ QStar, q ∈ fourSideWalls2D Sx Sy) :
    (orderedCandidateList Sx Sy QStar).Pairwise
      (fun p q => clockwisePerimeterCoord Sx Sy p < clockwisePerimeterCoord Sx Sy q) := by
  have hle := orderedCandidateList_pairwise_clockwise Sx Sy QStar
  have hnd := orderedCandidateList_nodup Sx Sy QStar
  have hmem : ∀ q ∈ orderedCandidateList Sx Sy QStar, q ∈ fourSideWalls2D Sx Sy := fun q hq =>
    hsub q ((orderedCandidateList_mem_iff Sx Sy QStar q).mp hq)
  have hne : (orderedCandidateList Sx Sy QStar).Pairwise (· ≠ ·) := hnd
  exact (hle.and hne).imp_of_mem fun hp hq ⟨hle', hne'⟩ =>
    lt_of_le_of_ne hle' fun heq =>
      hne' (clockwisePerimeterCoord_injOn_fourSideWalls2D hSx hSy (hmem _ hp) (hmem _ hq) heq)

/-- Equation (18) (Section III-B, line 361): Zero-padded $2I$-dimensional neural-network input
vector $(\mathbf{q}^*_1, \dots, \mathbf{q}^*_{|\mathcal{Q}^*|}, \mathbf{0}, \dots, \mathbf{0})$
from the clockwise-ordered candidate set $\mathcal{Q}^*$ with $|\mathcal{Q}^*| \le 2I$. -/
noncomputable def paddedCandidateInput {I : ℕ} (Sx Sy : ℝ) (QStar : Finset Point2D)
    (hcard : QStar.card ≤ 2 * I) : Fin (2 * I) → Point2D :=
  fun t =>
    (orderedCandidateList Sx Sy QStar ++ List.replicate (2 * I - QStar.card) 0)[t.val]'(by
      rw [List.length_append, orderedCandidateList_length, List.length_replicate]
      omega)

theorem paddedCandidateInput_eq_getD {I : ℕ} (Sx Sy : ℝ) (QStar : Finset Point2D)
    (hcard : QStar.card ≤ 2 * I) (t : Fin (2 * I)) :
    paddedCandidateInput Sx Sy QStar hcard t =
      (orderedCandidateList Sx Sy QStar).getD t.val 0 := by
  dsimp only [paddedCandidateInput]
  rw [List.getD_eq_getElem?_getD]
  by_cases h : t.val < QStar.card
  · have hlen : t.val < (orderedCandidateList Sx Sy QStar).length := by
      rwa [orderedCandidateList_length]
    rw [List.getElem_append_left hlen, List.getElem?_eq_getElem hlen, Option.getD_some]
  · have hge : (orderedCandidateList Sx Sy QStar).length ≤ t.val := by
      rw [orderedCandidateList_length]; omega
    rw [List.getElem_append_right hge, List.getElem_replicate, List.getElem?_eq_none hge,
      Option.getD_none]

/-- For indices $t < |\mathcal{Q}^*|$, equation (18) returns the $t$-th clockwise-ordered
candidate position $\mathbf{q}^*_t$. -/
theorem paddedCandidateInput_lt {I : ℕ} (Sx Sy : ℝ) (QStar : Finset Point2D)
    (hcard : QStar.card ≤ 2 * I) {t : Fin (2 * I)} (ht : t.val < QStar.card) :
    paddedCandidateInput Sx Sy QStar hcard t =
      (orderedCandidateList Sx Sy QStar)[t.val]'(by rwa [orderedCandidateList_length]) := by
  have hlen : t.val < (orderedCandidateList Sx Sy QStar).length := by
    rwa [orderedCandidateList_length]
  rw [paddedCandidateInput_eq_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlen, Option.getD_some]

/-- For trailing indices $t \ge |\mathcal{Q}^*|$, equation (18) pads with the zero vector
$\mathbf{0}$. -/
theorem paddedCandidateInput_ge {I : ℕ} (Sx Sy : ℝ) (QStar : Finset Point2D)
    (hcard : QStar.card ≤ 2 * I) {t : Fin (2 * I)} (ht : QStar.card ≤ t.val) :
    paddedCandidateInput Sx Sy QStar hcard t = 0 := by
  have hge : (orderedCandidateList Sx Sy QStar).length ≤ t.val := by
    rwa [orderedCandidateList_length]
  rw [paddedCandidateInput_eq_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none hge, Option.getD_none]

/-- Equation (18) specialized to the Algorithm 1 candidate set $\mathcal{Q}^*$. -/
noncomputable def paddedCandidateInputAlg1 {I : ℕ} (Sx Sy : ℝ) (q0 : Point2D)
    (obs : Fin I → Obstacle) : Fin (2 * I) → Point2D :=
  paddedCandidateInput Sx Sy (constructCandidateSetAlg1 Sx Sy q0 obs)
    (card_constructCandidateSetAlg1_le Sx Sy q0 obs)

theorem paddedCandidateInputAlg1_def {I : ℕ} (Sx Sy : ℝ) (q0 : Point2D)
    (obs : Fin I → Obstacle) :
    paddedCandidateInputAlg1 Sx Sy q0 obs =
      paddedCandidateInput Sx Sy (constructCandidateSetAlg1 Sx Sy q0 obs)
        (card_constructCandidateSetAlg1_le Sx Sy q0 obs) := by
  rfl

/-! ## Concrete Table II Geometric Non-Vacuity Witness -/

/-- Concrete Table II room ($S_x = S_y = 10$, $\mathbf{q}_0 = (5, 5)$) non-vacuity witness with
$I = 1$ circular obstacle of center $(5, 15/2)$ and radius $3/2$: Algorithm 1 yields the exact
two distinct top-wall boundary points $(5/4, 10)$ and $(35/4, 10)$ on $\partial\mathcal{S}$,
with cardinality $2 \le 2 \cdot 1$, strictly ordered clockwise from $(0, 0)$. -/
theorem nonvacuity_alg1_table2_example :
    let Sx : ℝ := 10
    let Sy : ℝ := 10
    let q0 : Point2D := mkPoint2D 5 5
    let c : CircularObstacle := ⟨mkPoint2D 5 (15 / 2), 3 / 2⟩
    let obs : Fin 1 → Obstacle := fun _ => Obstacle.circular c
    let QStar := constructCandidateSetAlg1 Sx Sy q0 obs
    let p1 : Point2D := mkPoint2D (5 / 4) 10
    let p2 : Point2D := mkPoint2D (35 / 4) 10
    QStar = {p1, p2} ∧ p1 ≠ p2 ∧ QStar.card = 2 ∧
      (∀ q ∈ QStar, q ∈ fourSideWalls2D Sx Sy) ∧
      clockwisePerimeterCoord Sx Sy p1 < clockwisePerimeterCoord Sx Sy p2 ∧
      orderedCandidateList Sx Sy QStar = [p1, p2] := by
  intro Sx Sy q0 c obs QStar p1 p2
  have hnorm_v : ‖c.center - q0‖ = 5 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [c, q0, PiLp.sub_apply, mkPoint2D_apply_zero, mkPoint2D_apply_one,
      Real.norm_eq_abs, sq_abs]
    have hnum : ((5 : ℝ) - 5) ^ 2 + (15 / 2 - 5) ^ 2 = (5 / 2) ^ 2 := by norm_num
    rw [hnum, Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt (‖c.center - q0‖ ^ 2 - c.radius ^ 2) = 2 := by
    rw [hnorm_v]
    have hnum : ((5 / 2 : ℝ) ^ 2 - (3 / 2) ^ 2) = 2 ^ 2 := by norm_num
    rw [show c.radius = 3 / 2 from rfl, hnum, Real.sqrt_sq (by norm_num)]
  have hdir_true : circleTangentDir q0 c true = mkPoint2D (-3 / 5) (4 / 5) := by
    ext i
    rw [circleTangentDir_def]
    dsimp only
    rw [hsqrt, hnorm_v]
    fin_cases i <;> simp [c, q0] <;> norm_num
  have hdir_false : circleTangentDir q0 c false = mkPoint2D (3 / 5) (4 / 5) := by
    ext i
    rw [circleTangentDir_def]
    dsimp only
    rw [hsqrt, hnorm_v]
    fin_cases i <;> simp [c, q0] <;> norm_num
  have hexit_true : rayBoundaryExit Sx Sy q0 (mkPoint2D (-3 / 5) (4 / 5)) = p1 := by
    have hparam : rayExitParam Sx Sy q0 (mkPoint2D (-3 / 5) (4 / 5)) = 25 / 4 := by
      rw [rayExitParam_def]
      simp only [Sx, Sy, q0, mkPoint2D_apply_zero, mkPoint2D_apply_one]
      norm_num
    rw [rayBoundaryExit_def, hparam]
    ext i; fin_cases i <;> simp [q0, p1] <;> norm_num
  have hexit_false : rayBoundaryExit Sx Sy q0 (mkPoint2D (3 / 5) (4 / 5)) = p2 := by
    have hparam : rayExitParam Sx Sy q0 (mkPoint2D (3 / 5) (4 / 5)) = 25 / 4 := by
      rw [rayExitParam_def]
      simp only [Sx, Sy, q0, mkPoint2D_apply_zero, mkPoint2D_apply_one]
      norm_num
    rw [rayBoundaryExit_def, hparam]
    ext i; fin_cases i <;> simp [q0, p2] <;> norm_num
  have hother_empty : otherObstaclesRegion Sx Sy obs 0 = ∅ := by
    ext q
    simp only [mem_otherObstaclesRegion_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨i', hne, _⟩
    exact absurd (Subsingleton.elim i' 0) hne
  have hunb_true : IsUnblockedTangentRay Sx Sy q0 obs 0 true := by
    rw [isUnblockedTangentRay_iff]
    refine ⟨?_, ?_⟩
    · simp only [obs, obstacleTangentDir_circular, hdir_true]
      intro h0
      have := congrArg (fun x : Point2D => x 0) h0
      simp at this
    · rw [hasLineOfSight_iff, hother_empty]; exact Set.disjoint_empty _
  have hunb_false : IsUnblockedTangentRay Sx Sy q0 obs 0 false := by
    rw [isUnblockedTangentRay_iff]
    refine ⟨?_, ?_⟩
    · simp only [obs, obstacleTangentDir_circular, hdir_false]
      intro h0
      have := congrArg (fun x : Point2D => x 0) h0
      simp at this
    · rw [hasLineOfSight_iff, hother_empty]; exact Set.disjoint_empty _
  have hQ : QStar = {p1, p2} := by
    ext q
    rw [mem_constructCandidateSetAlg1_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, side, _, rfl⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      cases side
      · right; rw [obstacleTangentBoundaryPoint_def]; simp [obs, hdir_false, hexit_false]
      · left; rw [obstacleTangentBoundaryPoint_def]; simp [obs, hdir_true, hexit_true]
    · rintro (rfl | rfl)
      · exact ⟨0, true, hunb_true, by
          rw [obstacleTangentBoundaryPoint_def]; simp [obs, hdir_true, hexit_true]⟩
      · exact ⟨0, false, hunb_false, by
          rw [obstacleTangentBoundaryPoint_def]; simp [obs, hdir_false, hexit_false]⟩
  have hne : p1 ≠ p2 := by
    intro h
    have := congrArg (fun x : Point2D => x 0) h
    simp [p1, p2] at this
  have hcard : QStar.card = 2 := by
    rw [hQ, Finset.card_pair hne]
  have hwalls : ∀ q ∈ QStar, q ∈ fourSideWalls2D Sx Sy :=
    constructCandidateSetAlg1_subset_fourSideWalls2D obs (by simp [Sx, Sy, q0]; norm_num)
  have hc1 : clockwisePerimeterCoord Sx Sy p1 = 45 / 4 := by
    rw [clockwisePerimeterCoord_of_top (by simp [p1]) (by simp [Sy, p1])]
    simp [Sy, p1]; norm_num
  have hc2 : clockwisePerimeterCoord Sx Sy p2 = 75 / 4 := by
    rw [clockwisePerimeterCoord_of_top (by simp [p2]) (by simp [Sy, p2])]
    simp [Sy, p2]; norm_num
  have hclt : clockwisePerimeterCoord Sx Sy p1 < clockwisePerimeterCoord Sx Sy p2 := by
    rw [hc1, hc2]; norm_num
  have hord : orderedCandidateList Sx Sy QStar = [p1, p2] := by
    set L := orderedCandidateList Sx Sy QStar
    have hlen : L.length = 2 := by rw [orderedCandidateList_length, hcard]
    have hnd : L.Nodup := orderedCandidateList_nodup Sx Sy QStar
    have hpw : L.Pairwise (fun a b =>
        clockwisePerimeterCoord Sx Sy a ≤ clockwisePerimeterCoord Sx Sy b) :=
      orderedCandidateList_pairwise_clockwise Sx Sy QStar
    have hmem : ∀ q, q ∈ L ↔ q = p1 ∨ q = p2 := by
      intro q
      rw [orderedCandidateList_mem_iff, hQ]
      simp
    rcases List.length_eq_two.mp hlen with ⟨a, b, hL⟩
    rw [hL] at hnd hpw hmem
    have ha : a = p1 ∨ a = p2 := (hmem a).mp (by simp)
    have hb : b = p1 ∨ b = p2 := (hmem b).mp (by simp)
    have hab_ne : a ≠ b := by
      rw [List.nodup_cons] at hnd; exact fun h => hnd.1 (by simp [h])
    have hab_le : clockwisePerimeterCoord Sx Sy a ≤ clockwisePerimeterCoord Sx Sy b := by
      rw [List.pairwise_cons] at hpw; exact hpw.1 b (by simp)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab_ne
    · exact hL
    · linarith
    · exact absurd rfl hab_ne
  exact ⟨hQ, hne, hcard, hwalls, hclt, hord⟩

end Papers.arxiv_2303_11763
