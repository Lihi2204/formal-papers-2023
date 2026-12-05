module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoriya Nikitina, Sergejs Rogovs,
   Matthias Gerdts, "Piecewise linear value function approximations in nonlinear dynamic
   scheduling problems with VTOLs", arXiv:2303.03351, https://arxiv.org/abs/2303.03351. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03351.KruzhkovSolver
public import Papers.arxiv_2303_03351.SchedulingMILP

/-!
# Periodic 8-VTOL Benchmark Geometry, Symmetries, and `α`-Monotonicity (`arXiv:2303.03351`, §5)

Formalization of the mathematical structure of the `N = 8` VTOL, `P = 4` rotating-obstacle
periodic benchmark scenario and penalty-parameter comparative statics in Section 5 of *Piecewise
linear value function approximations in nonlinear dynamic scheduling problems with VTOLs*
(`arXiv:2303.03351`):

1. **Benchmark geometry (`scenarioRot90`, `scenarioObstacleCenter`, `scenarioInitPos`,
   `scenarioAmbient`, `scenarioFleet`)**: exact Section 5 domain `Ω = [-200, 200]^2`, circular
   target `Ω_T = B̄(0, 10)`, `4` circular obstacles of radius `R_O = 64` rotating at radius
   `R_C = 100` with period `80s`, `8` VTOL initial positions `(±192, ±192)` with flight speed
   `v = 10`, proving `scenarioFleet_isPartitionedAt` and strict free-space membership
   `scenarioFleet_initPos_mem_freeSpace`.
2. **80s periodicity, 20s cyclic obstacle exchange, and `90°` symmetry (`scenarioFleet_periodic`,
   `scenarioFleet_rot90_obstacleCenter`, `scenarioFleet_valueFun_rot90`,
   `scenarioFleet_shortestPathLen_period20`, `scenarioFleet_shortestPathLen_all_eq`)**: proves
   that `20s` time shifts cyclically permute the 4 obstacles, matching `90°` counterclockwise
   rotation `scenarioRot90`, so `vtolShortestPathLen (scenarioFleet α) i` is `20`-periodic and
   identical for all `i : Fin 8`.
3. **Penalty-weight comparative statics (`vtolScheduleObj_alpha_monotone`)**: proves for any
   `VTOLFleet` that across optimal feasible schedules as `α₁ < α₂` increases, total flight
   duration `∑ i, D_i(t_i)` decreases while total start delay `∑ i, t_i` increases when `0 ≤ α₁`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_03351`:

- `scenarioRot90`, `scenarioObstacleCenter`, `scenarioInitPos`, `scenarioAmbient`,
  `scenarioFleet`, `scenarioObstacleCenter_norm`, `scenarioFleet_isPartitionedAt`,
  `scenarioFleet_initPos_mem_freeSpace`, `scenarioFleet_rot90_obstacleCenter`,
  `scenarioFleet_obstacleCenter_add_twenty`, `scenarioFleet_periodic`,
  `scenarioFleet_valueFun_rot90`, `scenarioFleet_shortestPathLen_period20`,
  `scenarioFleet_shortestPathLen_all_eq`.
- `vtolScheduleObj_alpha_monotone`.

## Source correspondence

In `manuscript.tex`:
- Periodic 8-VTOL / 4-obstacle geometry and `20s` rotational symmetry (`manuscript.tex:685-705`):
  `scenarioFleet`, `scenarioFleet_isPartitionedAt`, `scenarioFleet_initPos_mem_freeSpace`,
  `scenarioFleet_periodic`, `scenarioFleet_shortestPathLen_period20`,
  `scenarioFleet_shortestPathLen_all_eq`.
- Comparative statics in `α` (`manuscript.tex:726-731`): `vtolScheduleObj_alpha_monotone`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_03351

open Filter MeasureTheory Set Topology

section Section5Scenario

/-- Counterclockwise `90°` planar rotation `(x₀, x₁) ↦ (-x₁, x₀)` as a `LinearIsometryEquiv` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def scenarioRot90 :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-x 1, x 0]
  invFun x := WithLp.toLp 2 ![x 1, -x 0]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    congr 1
    change (-x 1) ^ 2 + (x 0) ^ 2 = (x 0) ^ 2 + (x 1) ^ 2
    ring

/-- Pointwise evaluation of `scenarioRot90`. -/
lemma scenarioRot90_apply (x : EuclideanSpace ℝ (Fin 2)) :
    scenarioRot90 x = WithLp.toLp 2 ![-x 1, x 0] := rfl

/-- Center of circular obstacle `p : Fin 4` at time `t` rotating around `(0, 0)` along radius
`R_C = 100` with period `80` (`manuscript.tex:696-698`). -/
noncomputable def scenarioObstacleCenter (p : Fin 4) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![100 * Real.cos ((p.val : ℝ) * (Real.pi / 2) + Real.pi / 40 * t),
      100 * Real.sin ((p.val : ℝ) * (Real.pi / 2) + Real.pi / 40 * t)]

/-- Fixed initial positions of the `N = 8` VTOLs in Section 5 (`manuscript.tex:690-694`). -/
noncomputable def scenarioInitPos : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![-192, -192]
  | 1 => WithLp.toLp 2 ![192, -192]
  | 2 => WithLp.toLp 2 ![192, 192]
  | 3 => WithLp.toLp 2 ![-192, 192]
  | 4 => WithLp.toLp 2 ![-192, -192]
  | 5 => WithLp.toLp 2 ![192, -192]
  | 6 => WithLp.toLp 2 ![192, 192]
  | 7 => WithLp.toLp 2 ![-192, 192]

/-- Square ambient domain `Ω = [-200, 200] × [-200, 200] ⊆ ℝ²` (`manuscript.tex:687`). -/
def scenarioAmbient : Set (EuclideanSpace ℝ (Fin 2)) :=
  { x | x 0 ∈ Icc (-200 : ℝ) 200 ∧ x 1 ∈ Icc (-200 : ℝ) 200 }

/-- Complete Section 5 periodic `VTOLFleet 2 8 4` instance parameterized by penalty weight `α`. -/
noncomputable def scenarioFleet (α : ℝ) : VTOLFleet 2 8 4 where
  target := Metric.closedBall 0 10
  obstacle p t := Metric.ball (scenarioObstacleCenter p t) 64
  freeSpace t :=
    scenarioAmbient \
      (Metric.closedBall 0 10 ∪ ⋃ p : Fin 4, Metric.ball (scenarioObstacleCenter p t) 64)
  ambient _ := scenarioAmbient
  initPos := scenarioInitPos
  velocity := 10
  tMin _ := 0
  tMax _ := 400
  alpha := α
  bigM := 500
  tStar := 400

/-- Every obstacle center lies on the circle of radius `R_C = 100`. -/
theorem scenarioObstacleCenter_norm (p : Fin 4) (t : ℝ) :
    ‖scenarioObstacleCenter p t‖ = 100 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [scenarioObstacleCenter, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    sq_abs]
  set θ := (p.val : ℝ) * (Real.pi / 2) + Real.pi / 40 * t
  have htrig : (100 * Real.cos θ) ^ 2 + (100 * Real.sin θ) ^ 2 = 100 ^ 2 := by
    calc (100 * Real.cos θ) ^ 2 + (100 * Real.sin θ) ^ 2
        = 100 ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = 100 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [htrig, Real.sqrt_sq (by norm_num)]

private lemma norm_le_164_mem_scenarioAmbient {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 164) :
    y ∈ scenarioAmbient := by
  have h0 : |y 0| ≤ 164 := (PiLp.norm_apply_le y 0).trans hy
  have h1 : |y 1| ≤ 164 := (PiLp.norm_apply_le y 1).trans hy
  exact ⟨⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h0).2]⟩,
    ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩⟩

/-- Domain decomposition property (`VTOLFleet.IsPartitionedAt`) for `scenarioFleet α` at all times
`t : ℝ`: `Ω_T = B̄(0, 10)` and all four moving obstacles `B(c_p(t), 64)` sit pairwise disjointly
inside `Ω = [-200, 200]^2`. -/
theorem scenarioFleet_isPartitionedAt (α t : ℝ) : (scenarioFleet α).IsPartitionedAt t := by
  rw [VTOLFleet.isPartitionedAt_iff, VTOLFleet.obstaclesUnion_apply]
  have hT_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 ⊆ scenarioAmbient := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    exact norm_le_164_mem_scenarioAmbient (hy.trans (by norm_num))
  have hO_sub : (⋃ p : Fin 4, Metric.ball (scenarioObstacleCenter p t) 64) ⊆ scenarioAmbient := by
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨p, hp⟩
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have hnorm : ‖y‖ ≤ 164 := by
      have htri : ‖y‖ ≤ ‖y - scenarioObstacleCenter p t‖ + ‖scenarioObstacleCenter p t‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (y - scenarioObstacleCenter p t) (scenarioObstacleCenter p t)
      rw [scenarioObstacleCenter_norm] at htri
      linarith
    exact norm_le_164_mem_scenarioAmbient hnorm
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext y
    change y ∈ scenarioAmbient ↔
      y ∈ Metric.closedBall 0 10 ∪ (⋃ p : Fin 4, Metric.ball (scenarioObstacleCenter p t) 64) ∪
        (scenarioAmbient \
          (Metric.closedBall 0 10 ∪ ⋃ p : Fin 4, Metric.ball (scenarioObstacleCenter p t) 64))
    constructor
    · intro hy
      by_cases hyTO : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 ∪
          ⋃ p : Fin 4, Metric.ball (scenarioObstacleCenter p t) 64
      · exact Or.inl hyTO
      · exact Or.inr ⟨hy, hyTO⟩
    · rintro ((hyT | hyO) | ⟨hy, _⟩)
      · exact hT_sub hyT
      · exact hO_sub hyO
      · exact hy
  · rw [Set.disjoint_left]
    intro y hyT hyO
    change y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 at hyT
    change y ∈ ⋃ p : Fin 4, Metric.ball (scenarioObstacleCenter p t) 64 at hyO
    rw [Metric.mem_closedBall, dist_zero_right] at hyT
    rcases Set.mem_iUnion.mp hyO with ⟨p, hp⟩
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have htri : ‖scenarioObstacleCenter p t‖ ≤ ‖scenarioObstacleCenter p t - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (scenarioObstacleCenter p t - y) y
    rw [scenarioObstacleCenter_norm, norm_sub_rev] at htri
    linarith
  · rw [Set.disjoint_left]; intro y hyT hyS; exact hyS.2 (Or.inl hyT)
  · rw [Set.disjoint_left]; intro y hyO hyS; exact hyS.2 (Or.inr hyO)

/-- All eight VTOL initial positions `(±192, ±192)` lie inside `(scenarioFleet α).freeSpace t`
for every `t : ℝ`. -/
theorem scenarioFleet_initPos_mem_freeSpace (α : ℝ) (i : Fin 8) (t : ℝ) :
    (scenarioFleet α).initPos i ∈ (scenarioFleet α).freeSpace t := by
  have habs0 : |(scenarioFleet α).initPos i 0| = 192 := by
    fin_cases i <;> simp [scenarioFleet, scenarioInitPos]
  have habs1 : |(scenarioFleet α).initPos i 1| = 192 := by
    fin_cases i <;> simp [scenarioFleet, scenarioInitPos]
  have hnorm_ge : 192 ≤ ‖(scenarioFleet α).initPos i‖ :=
    habs0 ▸ PiLp.norm_apply_le ((scenarioFleet α).initPos i) 0
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := abs_le.mp habs0.le
    exact ⟨by linarith, by linarith⟩
  · have := abs_le.mp habs1.le
    exact ⟨by linarith, by linarith⟩
  · rintro (hyT | hyO)
    · rw [Metric.mem_closedBall, dist_zero_right] at hyT
      linarith
    · rcases Set.mem_iUnion.mp hyO with ⟨p, hp⟩
      rw [Metric.mem_ball, dist_eq_norm] at hp
      have htri : ‖(scenarioFleet α).initPos i‖ ≤
          ‖(scenarioFleet α).initPos i - scenarioObstacleCenter p t‖ +
            ‖scenarioObstacleCenter p t‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le ((scenarioFleet α).initPos i - scenarioObstacleCenter p t)
            (scenarioObstacleCenter p t)
      rw [scenarioObstacleCenter_norm] at htri
      linarith

private lemma cos_sin_succ_fin4 (p : Fin 4) (a : ℝ) :
    Real.cos (((p + 1).val : ℝ) * (Real.pi / 2) + a) =
      Real.cos ((p.val : ℝ) * (Real.pi / 2) + a + Real.pi / 2) ∧
    Real.sin (((p + 1).val : ℝ) * (Real.pi / 2) + a) =
      Real.sin ((p.val : ℝ) * (Real.pi / 2) + a + Real.pi / 2) := by
  fin_cases p
  · change Real.cos (((1 : ℕ) : ℝ) * (Real.pi / 2) + a) =
        Real.cos (((0 : ℕ) : ℝ) * (Real.pi / 2) + a + Real.pi / 2) ∧
      Real.sin (((1 : ℕ) : ℝ) * (Real.pi / 2) + a) =
        Real.sin (((0 : ℕ) : ℝ) * (Real.pi / 2) + a + Real.pi / 2)
    push_cast
    exact ⟨congrArg Real.cos (by ring), congrArg Real.sin (by ring)⟩
  · change Real.cos (((2 : ℕ) : ℝ) * (Real.pi / 2) + a) =
        Real.cos (((1 : ℕ) : ℝ) * (Real.pi / 2) + a + Real.pi / 2) ∧
      Real.sin (((2 : ℕ) : ℝ) * (Real.pi / 2) + a) =
        Real.sin (((1 : ℕ) : ℝ) * (Real.pi / 2) + a + Real.pi / 2)
    push_cast
    exact ⟨congrArg Real.cos (by ring), congrArg Real.sin (by ring)⟩
  · change Real.cos (((3 : ℕ) : ℝ) * (Real.pi / 2) + a) =
        Real.cos (((2 : ℕ) : ℝ) * (Real.pi / 2) + a + Real.pi / 2) ∧
      Real.sin (((3 : ℕ) : ℝ) * (Real.pi / 2) + a) =
        Real.sin (((2 : ℕ) : ℝ) * (Real.pi / 2) + a + Real.pi / 2)
    push_cast
    exact ⟨congrArg Real.cos (by ring), congrArg Real.sin (by ring)⟩
  · change Real.cos (((0 : ℕ) : ℝ) * (Real.pi / 2) + a) =
        Real.cos (((3 : ℕ) : ℝ) * (Real.pi / 2) + a + Real.pi / 2) ∧
      Real.sin (((0 : ℕ) : ℝ) * (Real.pi / 2) + a) =
        Real.sin (((3 : ℕ) : ℝ) * (Real.pi / 2) + a + Real.pi / 2)
    push_cast
    refine ⟨?_, ?_⟩
    · rw [show 3 * (Real.pi / 2) + a + Real.pi / 2 = a + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
      exact congrArg Real.cos (by ring)
    · rw [show 3 * (Real.pi / 2) + a + Real.pi / 2 = a + 2 * Real.pi by ring,
        Real.sin_add_two_pi]
      exact congrArg Real.sin (by ring)

/-- `90°` counterclockwise rotation maps obstacle center `p` to obstacle center `p + 1` (mod `4`).
-/
theorem scenarioFleet_rot90_obstacleCenter (p : Fin 4) (t : ℝ) :
    scenarioRot90 (scenarioObstacleCenter p t) = scenarioObstacleCenter (p + 1) t := by
  have ⟨hcos, hsin⟩ := cos_sin_succ_fin4 p (Real.pi / 40 * t)
  ext j
  fin_cases j
  · change -(100 * Real.sin ((p.val : ℝ) * (Real.pi / 2) + Real.pi / 40 * t)) =
      100 * Real.cos (((p + 1).val : ℝ) * (Real.pi / 2) + Real.pi / 40 * t)
    rw [hcos, Real.cos_add_pi_div_two]; ring
  · change 100 * Real.cos ((p.val : ℝ) * (Real.pi / 2) + Real.pi / 40 * t) =
      100 * Real.sin (((p + 1).val : ℝ) * (Real.pi / 2) + Real.pi / 40 * t)
    rw [hsin, Real.sin_add_pi_div_two]

/-- Quarter-period (`20s`) time advance shifts every obstacle `p` cyclically to `p + 1`
(`manuscript.tex:703-705`). -/
theorem scenarioFleet_obstacleCenter_add_twenty (p : Fin 4) (t : ℝ) :
    scenarioObstacleCenter p (t + 20) = scenarioObstacleCenter (p + 1) t := by
  have ⟨hcos, hsin⟩ := cos_sin_succ_fin4 p (Real.pi / 40 * t)
  ext j
  fin_cases j
  · change 100 * Real.cos ((p.val : ℝ) * (Real.pi / 2) + Real.pi / 40 * (t + 20)) =
      100 * Real.cos (((p + 1).val : ℝ) * (Real.pi / 2) + Real.pi / 40 * t)
    rw [hcos]
    congr 2; ring
  · change 100 * Real.sin ((p.val : ℝ) * (Real.pi / 2) + Real.pi / 40 * (t + 20)) =
      100 * Real.sin (((p + 1).val : ℝ) * (Real.pi / 2) + Real.pi / 40 * t)
    rw [hsin]
    congr 2; ring

/-- **80s periodicity and 20s cyclic obstacle/domain periodicity**: `scenarioFleet α` is globally
`80`-periodic, and its obstacle union and free space are invariant every `20` seconds. -/
theorem scenarioFleet_periodic (α : ℝ) :
    (scenarioFleet α).IsPeriodic 80 ∧
      (∀ t : ℝ, (scenarioFleet α).obstaclesUnion (t + 20) =
        (scenarioFleet α).obstaclesUnion t) ∧
      (∀ t : ℝ, (scenarioFleet α).freeSpace (t + 20) = (scenarioFleet α).freeSpace t) := by
  have hobs20 : ∀ t : ℝ,
      (⋃ p : Fin 4, Metric.ball (scenarioObstacleCenter p (t + 20)) 64) =
        ⋃ p : Fin 4, Metric.ball (scenarioObstacleCenter p t) 64 := fun t ↦ by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨p, hp⟩
      rw [scenarioFleet_obstacleCenter_add_twenty] at hp
      exact ⟨p + 1, hp⟩
    · rintro ⟨q, hq⟩
      refine ⟨q - 1, ?_⟩
      rw [scenarioFleet_obstacleCenter_add_twenty, sub_add_cancel]
      exact hq
  have hfree20 : ∀ t : ℝ, (scenarioFleet α).freeSpace (t + 20) = (scenarioFleet α).freeSpace t :=
    fun t ↦ by simp only [scenarioFleet, hobs20 t]
  have h80_c : ∀ (p : Fin 4) (t : ℝ),
      scenarioObstacleCenter p (t + 80) = scenarioObstacleCenter p t := fun p t ↦ by
    have h4 : p + 1 + 1 + 1 + 1 = p := by fin_cases p <;> rfl
    have hadd : t + 80 = (((t + 20) + 20) + 20) + 20 := by ring
    rw [hadd, scenarioFleet_obstacleCenter_add_twenty, scenarioFleet_obstacleCenter_add_twenty,
      scenarioFleet_obstacleCenter_add_twenty, scenarioFleet_obstacleCenter_add_twenty, h4]
  refine ⟨⟨fun p t ↦ by simp only [scenarioFleet, h80_c p t], fun t ↦ ?_⟩, fun t ↦ ?_, hfree20⟩
  · have hadd : t + 80 = (((t + 20) + 20) + 20) + 20 := by ring
    rw [hadd, hfree20, hfree20, hfree20, hfree20]
  · simpa only [VTOLFleet.obstaclesUnion_apply, scenarioFleet] using hobs20 t

private lemma scenarioRot90_mem_ambient_iff (x : EuclideanSpace ℝ (Fin 2)) :
    scenarioRot90 x ∈ scenarioAmbient ↔ x ∈ scenarioAmbient := by
  change (-x 1 ∈ Icc (-200 : ℝ) 200 ∧ x 0 ∈ Icc (-200 : ℝ) 200) ↔
    (x 0 ∈ Icc (-200 : ℝ) 200 ∧ x 1 ∈ Icc (-200 : ℝ) 200)
  simp only [mem_Icc]
  exact ⟨fun ⟨⟨h1a, h1b⟩, h2⟩ ↦ ⟨h2, ⟨by linarith, by linarith⟩⟩,
    fun ⟨h1, ⟨h2a, h2b⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, h1⟩⟩

private lemma scenarioRot90_mem_freeSpace_iff (α t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    scenarioRot90 x ∈ (scenarioFleet α).freeSpace t ↔ x ∈ (scenarioFleet α).freeSpace t := by
  have htarget : scenarioRot90 x ∈ (scenarioFleet α).target ↔ x ∈ (scenarioFleet α).target := by
    simp only [scenarioFleet, Metric.mem_closedBall, dist_zero_right, scenarioRot90.norm_map]
  have hobs : (scenarioRot90 x ∈ ⋃ p : Fin 4, Metric.ball (scenarioObstacleCenter p t) 64) ↔
      (x ∈ ⋃ p : Fin 4, Metric.ball (scenarioObstacleCenter p t) 64) := by
    simp only [Set.mem_iUnion, Metric.mem_ball]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p - 1, ?_⟩
      have hq : p = (p - 1) + 1 := (sub_add_cancel p 1).symm
      nth_rw 1 [hq] at hp
      rw [← scenarioFleet_rot90_obstacleCenter, scenarioRot90.dist_map] at hp
      exact hp
    · rintro ⟨q, hq⟩
      refine ⟨q + 1, ?_⟩
      rw [← scenarioFleet_rot90_obstacleCenter, scenarioRot90.dist_map]
      exact hq
  simp only [scenarioFleet, Set.mem_sdiff, Set.mem_union]
  rw [scenarioRot90_mem_ambient_iff,
    show scenarioRot90 x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 ↔
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 from htarget, hobs]

private lemma scenarioRot90_vtolControlSet (α t : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    scenarioRot90 u ∈ vtolControlSet (scenarioFleet α) t (scenarioRot90 x) ↔
      u ∈ vtolControlSet (scenarioFleet α) t x := by
  have htarget : scenarioRot90 x ∈ (scenarioFleet α).target ↔ x ∈ (scenarioFleet α).target := by
    simp only [scenarioFleet, Metric.mem_closedBall, dist_zero_right, scenarioRot90.norm_map]
  by_cases hxS : x ∈ (scenarioFleet α).freeSpace t
  · have hxS' : scenarioRot90 x ∈ (scenarioFleet α).freeSpace t :=
      (scenarioRot90_mem_freeSpace_iff α t x).mpr hxS
    rw [vtolControlSet_of_mem_freeSpace hxS, vtolControlSet_of_mem_freeSpace hxS',
      mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, scenarioRot90.norm_map]
  · have hxS' : scenarioRot90 x ∉ (scenarioFleet α).freeSpace t :=
      fun h ↦ hxS ((scenarioRot90_mem_freeSpace_iff α t x).mp h)
    by_cases hxT : x ∈ (scenarioFleet α).target
    · have hxT' : scenarioRot90 x ∈ (scenarioFleet α).target := htarget.mpr hxT
      rw [vtolControlSet_of_mem_target hxS hxT, vtolControlSet_of_mem_target hxS' hxT',
        mem_singleton_iff, mem_singleton_iff]
      exact ⟨fun h ↦ scenarioRot90.injective (h.trans (map_zero scenarioRot90).symm),
        fun h ↦ by rw [h, map_zero]⟩
    · have hxT' : scenarioRot90 x ∉ (scenarioFleet α).target := fun h ↦ hxT (htarget.mp h)
      rw [vtolControlSet_of_notMem hxS hxT, vtolControlSet_of_notMem hxS' hxT']
      exact Iff.rfl

/-- **20-second value-function periodicity** (`manuscript.tex:700-705`): `vtolShortestPathLen` for
each of the 8 VTOLs is `20`-periodic in starting time `t`. -/
theorem scenarioFleet_shortestPathLen_period20 (α : ℝ) (i : Fin 8) (t : ℝ) :
    vtolShortestPathLen (scenarioFleet α) i (t + 20) =
      vtolShortestPathLen (scenarioFleet α) i t := by
  have hsh := shiftTime_vtolShortestPathLen (scenarioFleet α) 20 i t
  rw [add_comm 20 t] at hsh
  rw [← hsh]
  have hfree20 : ∀ s, ((scenarioFleet α).shiftTime 20).freeSpace s =
      (scenarioFleet α).freeSpace s := fun s ↦ by
    change (scenarioFleet α).freeSpace (20 + s) = (scenarioFleet α).freeSpace s
    rw [add_comm 20 s]
    exact (scenarioFleet_periodic α).2.2 s
  have hadm_eq : ∀ x u, IsVTOLPathAdmissible ((scenarioFleet α).shiftTime 20) i t x u ↔
      IsVTOLPathAdmissible (scenarioFleet α) i t x u := fun x u ↦ by
    rw [isVTOLPathAdmissible_iff, isVTOLPathAdmissible_iff]
    have htar : ((scenarioFleet α).shiftTime 20).target = (scenarioFleet α).target := rfl
    have hinit : ((scenarioFleet α).shiftTime 20).initPos = (scenarioFleet α).initPos := rfl
    have hctrl : ∀ s y, vtolControlSet ((scenarioFleet α).shiftTime 20) s y =
        vtolControlSet (scenarioFleet α) s y := fun s y ↦ by
      classical
      simp only [vtolControlSet_def, hfree20 s, htar]
    simp_rw [hinit, htar, hfree20, hctrl]
  have hlen_eq : ∀ x, vtolPathLength ((scenarioFleet α).shiftTime 20) x t =
      vtolPathLength (scenarioFleet α) x t := fun x ↦ by
    simp_rw [vtolPathLength_apply, hfree20]
  rw [vtolShortestPathLen_apply, vtolShortestPathLen_apply]
  congr 1; ext v
  simp only [Set.mem_ofPred_eq, hadm_eq, hlen_eq]

/-- **90-degree rotational symmetry**: `vtolValueFun (scenarioFleet α) t (scenarioRot90 x) =
vtolValueFun (scenarioFleet α) t x`, and any two VTOL initial positions satisfy identical
shortest-path length `vtolShortestPathLen (scenarioFleet α) i t =
vtolShortestPathLen (scenarioFleet α) 0 t`. -/
theorem scenarioFleet_valueFun_rot90 (α t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vtolValueFun (scenarioFleet α) t (scenarioRot90 x) =
      vtolValueFun (scenarioFleet α) t x := by
  have hrot_cost : ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
      (traj ctrl : ℝ → EuclideanSpace ℝ (Fin 2)),
      ((traj 0 = x₀ ∧ ContinuousOn traj (Ici 0) ∧
          (∀ᵐ s ∂volume.restrict (Ici 0),
            ctrl s ∈ vtolControlSet (scenarioFleet α) (t + s) (traj s)) ∧
          (∀ s : ℝ, 0 ≤ s → IntervalIntegrable ctrl volume 0 s ∧
            traj s = x₀ + ∫ r in (0 : ℝ)..s, ctrl r) ∧
          IntegrableOn (fun s ↦ Real.exp (-(0 : ℝ) * s) *
              Set.indicator ((scenarioFleet α).freeSpace (t + s)) (fun _ ↦ (1 : ℝ)) (traj s))
            (Ioi 0) volume) →
        ((fun s ↦ scenarioRot90 (traj s)) 0 = scenarioRot90 x₀ ∧
          ContinuousOn (fun s ↦ scenarioRot90 (traj s)) (Ici 0) ∧
          (∀ᵐ s ∂volume.restrict (Ici 0),
            scenarioRot90 (ctrl s) ∈
              vtolControlSet (scenarioFleet α) (t + s) (scenarioRot90 (traj s))) ∧
          (∀ s : ℝ, 0 ≤ s → IntervalIntegrable (fun r ↦ scenarioRot90 (ctrl r)) volume 0 s ∧
            scenarioRot90 (traj s) =
              scenarioRot90 x₀ + ∫ r in (0 : ℝ)..s, scenarioRot90 (ctrl r)) ∧
          IntegrableOn (fun s ↦ Real.exp (-(0 : ℝ) * s) *
              Set.indicator ((scenarioFleet α).freeSpace (t + s)) (fun _ ↦ (1 : ℝ))
                (scenarioRot90 (traj s))) (Ioi 0) volume)) ∧
      Dynamics.nonautonomousCtsCost
          (fun τ y _ ↦ Set.indicator ((scenarioFleet α).freeSpace τ) (fun _ ↦ (1 : ℝ)) y)
          0 t (fun s ↦ scenarioRot90 (traj s)) (fun s ↦ scenarioRot90 (ctrl s)) =
        Dynamics.nonautonomousCtsCost
          (fun τ y _ ↦ Set.indicator ((scenarioFleet α).freeSpace τ) (fun _ ↦ (1 : ℝ)) y)
          0 t traj ctrl := by
    intro x₀ traj ctrl
    have hind : ∀ s : ℝ,
        Set.indicator ((scenarioFleet α).freeSpace (t + s)) (fun _ ↦ (1 : ℝ))
          (scenarioRot90 (traj s)) =
        Set.indicator ((scenarioFleet α).freeSpace (t + s)) (fun _ ↦ (1 : ℝ)) (traj s) := by
      intro s
      classical
      by_cases hmem : traj s ∈ (scenarioFleet α).freeSpace (t + s)
      · rw [Set.indicator_of_mem ((scenarioRot90_mem_freeSpace_iff α (t + s) (traj s)).mpr hmem),
          Set.indicator_of_mem hmem]
      · have hnot : scenarioRot90 (traj s) ∉ (scenarioFleet α).freeSpace (t + s) :=
          fun h ↦ hmem ((scenarioRot90_mem_freeSpace_iff α (t + s) (traj s)).mp h)
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hmem]
    refine ⟨fun ⟨h0, hc, hae, hint, hcost⟩ ↦ ⟨congrArg scenarioRot90 h0, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact scenarioRot90.continuous.comp_continuousOn hc
    · filter_upwards [hae] with s hs
      exact (scenarioRot90_vtolControlSet α (t + s) (traj s) (ctrl s)).mpr hs
    · intro s hs
      obtain ⟨hi, heq⟩ := hint s hs
      refine ⟨⟨scenarioRot90.toContinuousLinearMap.integrable_comp hi.1,
        scenarioRot90.toContinuousLinearMap.integrable_comp hi.2⟩, ?_⟩
      have hintc : (∫ r in (0 : ℝ)..s, scenarioRot90 (ctrl r)) =
          scenarioRot90 (∫ r in (0 : ℝ)..s, ctrl r) :=
        scenarioRot90.toLinearIsometry.intervalIntegral_comp_comm
          (μ := volume) ctrl (a := 0) (b := s)
      rw [hintc, ← map_add, ← heq]
    · simpa only [hind] using hcost
    · simp_rw [Dynamics.nonautonomousCtsCost_apply, hind]
  have h4 : ∀ y : EuclideanSpace ℝ (Fin 2),
      scenarioRot90 (scenarioRot90 (scenarioRot90 (scenarioRot90 y))) = y := fun y ↦ by
    ext j; fin_cases j
    · change -(-y 0) = y 0; exact neg_neg _
    · change -(-y 1) = y 1; exact neg_neg _
  have hle_fwd : ∀ x₀,
      vtolValueFun (scenarioFleet α) t (scenarioRot90 x₀) ≤
        vtolValueFun (scenarioFleet α) t x₀ := by
    intro x₀
    rw [vtolValueFun_apply, vtolValueFun_apply, Dynamics.nonautonomousCtsValueFun_apply,
      Dynamics.nonautonomousCtsValueFun_apply]
    have hbd : BddBelow { v : ℝ | ∃ traj ctrl,
        (traj 0 = scenarioRot90 x₀ ∧ ContinuousOn traj (Ici 0) ∧
          (∀ᵐ s ∂volume.restrict (Ici 0),
            ctrl s ∈ vtolControlSet (scenarioFleet α) (t + s) (traj s)) ∧
          (∀ s : ℝ, 0 ≤ s → IntervalIntegrable ctrl volume 0 s ∧
            traj s = scenarioRot90 x₀ + ∫ r in (0 : ℝ)..s, ctrl r) ∧
          IntegrableOn (fun s ↦ Real.exp (-(0 : ℝ) * s) *
              Set.indicator ((scenarioFleet α).freeSpace (t + s)) (fun _ ↦ (1 : ℝ)) (traj s))
            (Ioi 0) volume) ∧
        v = Dynamics.nonautonomousCtsCost
          (fun τ y _ ↦ Set.indicator ((scenarioFleet α).freeSpace τ) (fun _ ↦ (1 : ℝ)) y)
          0 t traj ctrl } := by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, _, _, rfl⟩
      rw [Dynamics.nonautonomousCtsCost_apply]
      exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    by_cases hne : { v : ℝ | ∃ traj ctrl,
        (traj 0 = x₀ ∧ ContinuousOn traj (Ici 0) ∧
          (∀ᵐ s ∂volume.restrict (Ici 0),
            ctrl s ∈ vtolControlSet (scenarioFleet α) (t + s) (traj s)) ∧
          (∀ s : ℝ, 0 ≤ s → IntervalIntegrable ctrl volume 0 s ∧
            traj s = x₀ + ∫ r in (0 : ℝ)..s, ctrl r) ∧
          IntegrableOn (fun s ↦ Real.exp (-(0 : ℝ) * s) *
              Set.indicator ((scenarioFleet α).freeSpace (t + s)) (fun _ ↦ (1 : ℝ)) (traj s))
            (Ioi 0) volume) ∧
        v = Dynamics.nonautonomousCtsCost
          (fun τ y _ ↦ Set.indicator ((scenarioFleet α).freeSpace τ) (fun _ ↦ (1 : ℝ)) y)
          0 t traj ctrl }.Nonempty
    · refine le_csInf hne ?_
      rintro _ ⟨traj, ctrl, hadm, rfl⟩
      exact csInf_le hbd ⟨fun s ↦ scenarioRot90 (traj s), fun s ↦ scenarioRot90 (ctrl s),
        (hrot_cost x₀ traj ctrl).1 hadm, (hrot_cost x₀ traj ctrl).2.symm⟩
    · have hne_rot : ¬ { v : ℝ | ∃ traj ctrl,
          (traj 0 = scenarioRot90 x₀ ∧ ContinuousOn traj (Ici 0) ∧
            (∀ᵐ s ∂volume.restrict (Ici 0),
              ctrl s ∈ vtolControlSet (scenarioFleet α) (t + s) (traj s)) ∧
            (∀ s : ℝ, 0 ≤ s → IntervalIntegrable ctrl volume 0 s ∧
              traj s = scenarioRot90 x₀ + ∫ r in (0 : ℝ)..s, ctrl r) ∧
            IntegrableOn (fun s ↦ Real.exp (-(0 : ℝ) * s) *
                Set.indicator ((scenarioFleet α).freeSpace (t + s)) (fun _ ↦ (1 : ℝ)) (traj s))
              (Ioi 0) volume) ∧
          v = Dynamics.nonautonomousCtsCost
            (fun τ y _ ↦ Set.indicator ((scenarioFleet α).freeSpace τ) (fun _ ↦ (1 : ℝ)) y)
            0 t traj ctrl }.Nonempty := by
        rintro ⟨v, traj, ctrl, hadm1, _⟩
        have hadm2 := (hrot_cost (scenarioRot90 x₀) traj ctrl).1 hadm1
        have hadm3 :=
          (hrot_cost (scenarioRot90 (scenarioRot90 x₀))
            (fun s ↦ scenarioRot90 (traj s)) (fun s ↦ scenarioRot90 (ctrl s))).1 hadm2
        have hadm4 :=
          (hrot_cost (scenarioRot90 (scenarioRot90 (scenarioRot90 x₀)))
            (fun s ↦ scenarioRot90 (scenarioRot90 (traj s)))
            (fun s ↦ scenarioRot90 (scenarioRot90 (ctrl s)))).1 hadm3
        rw [h4 x₀] at hadm4
        exact hne ⟨_, fun s ↦ scenarioRot90 (scenarioRot90 (scenarioRot90 (traj s))),
          fun s ↦ scenarioRot90 (scenarioRot90 (scenarioRot90 (ctrl s))), hadm4, rfl⟩
      rw [Set.not_nonempty_iff_eq_empty] at hne hne_rot
      rw [hne, hne_rot, Real.sInf_empty]
  refine le_antisymm (hle_fwd x) ?_
  calc vtolValueFun (scenarioFleet α) t x
      = vtolValueFun (scenarioFleet α) t
          (scenarioRot90 (scenarioRot90 (scenarioRot90 (scenarioRot90 x)))) := by rw [h4 x]
    _ ≤ vtolValueFun (scenarioFleet α) t (scenarioRot90 (scenarioRot90 (scenarioRot90 x))) :=
          hle_fwd _
    _ ≤ vtolValueFun (scenarioFleet α) t (scenarioRot90 (scenarioRot90 x)) := hle_fwd _
    _ ≤ vtolValueFun (scenarioFleet α) t (scenarioRot90 x) := hle_fwd _

private lemma scenarioFleet_isClosed_safe (α : ℝ) :
    IsClosed { p : ℝ × EuclideanSpace ℝ (Fin 2) |
      p.2 ∈ (scenarioFleet α).freeSpace p.1 ∪ (scenarioFleet α).target } := by
  have heq : { p : ℝ × EuclideanSpace ℝ (Fin 2) |
        p.2 ∈ (scenarioFleet α).freeSpace p.1 ∪ (scenarioFleet α).target } =
      { p : ℝ × EuclideanSpace ℝ (Fin 2) | p.2 ∈ scenarioAmbient } ∩
        ⋂ p : Fin 4, { q : ℝ × EuclideanSpace ℝ (Fin 2) |
          q.2 ∈ Metric.ball (scenarioObstacleCenter p q.1) 64 }ᶜ := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_union]
    have hpart := scenarioFleet_isPartitionedAt α q.1
    constructor
    · rintro (hqS | hqT)
      · refine ⟨hqS.1, fun p hp ↦ hqS.2 (Or.inr (Set.mem_iUnion.mpr ⟨p, hp⟩))⟩
      · have hqA : q.2 ∈ scenarioAmbient := by
          rw [← show (scenarioFleet α).ambient q.1 = scenarioAmbient from rfl, hpart.1]
          exact Or.inl (Or.inl hqT)
        exact ⟨hqA, fun p hp ↦ Set.disjoint_left.mp hpart.2.1 hqT
          (by simpa only [VTOLFleet.obstaclesUnion_apply, scenarioFleet] using
            Set.mem_iUnion.mpr ⟨p, hp⟩)⟩
    · rintro ⟨hqA, hqO⟩
      by_cases hT : q.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10
      · exact Or.inr hT
      · refine Or.inl ⟨hqA, fun h ↦ h.elim hT fun hO ↦ ?_⟩
        obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hO
        exact hqO p hp
  rw [heq]
  have hc_amb : IsClosed { p : ℝ × EuclideanSpace ℝ (Fin 2) | p.2 ∈ scenarioAmbient } := by
    have hs : scenarioAmbient = { x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-200 : ℝ) 200 } ∩
        { x : EuclideanSpace ℝ (Fin 2) | x 1 ∈ Icc (-200 : ℝ) 200 } := rfl
    have hclosed_amb : IsClosed scenarioAmbient := by
      rw [hs]
      exact (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)
    exact hclosed_amb.preimage continuous_snd
  refine hc_amb.inter (isClosed_iInter fun p ↦ ?_)
  have hc_obs : Continuous (scenarioObstacleCenter p) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    fin_cases j
    · exact continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.add (continuous_const.mul continuous_id)))
    · exact continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.add (continuous_const.mul continuous_id)))
  exact (isOpen_Iio.preimage (continuous_snd.dist (hc_obs.comp continuous_fst))).isClosed_compl

/-- All 8 VTOLs in `scenarioFleet α` share the exact same shortest-path duration function
`d_i(t) = d_0(t)`, which is `20`-periodic in `t`. -/
theorem scenarioFleet_shortestPathLen_all_eq (α : ℝ) (i : Fin 8) (t : ℝ) :
    vtolShortestPathLen (scenarioFleet α) i t = vtolShortestPathLen (scenarioFleet α) 0 t ∧
      vtolShortestPathLen (scenarioFleet α) i (t + 20) =
        vtolShortestPathLen (scenarioFleet α) i t := by
  have hper := scenarioFleet_shortestPathLen_period20 α i t
  have hcl := scenarioFleet_isClosed_safe α
  have heq_val : ∀ k : Fin 8,
      vtolShortestPathLen (scenarioFleet α) k t =
        vtolValueFun (scenarioFleet α) t (scenarioInitPos k) := fun k ↦
    vtolShortestPathLen_eq_vtolValueFun (scenarioFleet α) hcl k t
  have hrot01 : scenarioRot90 (scenarioInitPos 0) = scenarioInitPos 1 := by
    ext j; fin_cases j
    · change -(-192 : ℝ) = 192; norm_num
    · change (-192 : ℝ) = -192; rfl
  have hrot12 : scenarioRot90 (scenarioInitPos 1) = scenarioInitPos 2 := by
    ext j; fin_cases j
    · change -(-192 : ℝ) = 192; norm_num
    · change (192 : ℝ) = 192; rfl
  have hrot23 : scenarioRot90 (scenarioInitPos 2) = scenarioInitPos 3 := by
    ext j; fin_cases j
    · change -(192 : ℝ) = -192; rfl
    · change (192 : ℝ) = 192; rfl
  have h01 : vtolValueFun (scenarioFleet α) t (scenarioInitPos 1) =
      vtolValueFun (scenarioFleet α) t (scenarioInitPos 0) :=
    hrot01 ▸ scenarioFleet_valueFun_rot90 α t (scenarioInitPos 0)
  have h02 : vtolValueFun (scenarioFleet α) t (scenarioInitPos 2) =
      vtolValueFun (scenarioFleet α) t (scenarioInitPos 0) :=
    (hrot12 ▸ scenarioFleet_valueFun_rot90 α t (scenarioInitPos 1)).trans h01
  have h03 : vtolValueFun (scenarioFleet α) t (scenarioInitPos 3) =
      vtolValueFun (scenarioFleet α) t (scenarioInitPos 0) :=
    (hrot23 ▸ scenarioFleet_valueFun_rot90 α t (scenarioInitPos 2)).trans h02
  refine ⟨?_, hper⟩
  rw [heq_val i, heq_val 0]
  fin_cases i
  · rfl
  · exact h01
  · exact h02
  · exact h03
  · rfl
  · exact h01
  · exact h02
  · exact h03

/-- **Comparative statics in penalty weight `α`** (`manuscript.tex:726-731`): for any
`VTOLFleet` and penalty weights `α₁ < α₂`, if `(t₁, w₁)` minimizes `vtolScheduleObj` at `α₁`
and `(t₂, w₂)` minimizes `vtolScheduleObj` at `α₂`, then the total flight duration decreases
(`∑ i, D_i(t₂ i) ≤ ∑ i, D_i(t₁ i)`) and, when `0 ≤ α₁`, the sum of start times increases
(`∑ i, t₁ i ≤ ∑ i, t₂ i`). -/
theorem vtolScheduleObj_alpha_monotone {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    {α₁ α₂ : ℝ} (hα : α₁ < α₂) (hα₁ : 0 ≤ α₁)
    {t₁ t₂ : Fin N → ℝ} {w₁ w₂ : Fin N → Fin N → ℝ}
    (hfeas₁ : IsVTOLScheduleFeasible fleet t₁ w₁)
    (hfeas₂ : IsVTOLScheduleFeasible fleet t₂ w₂)
    (hopt₁ : ∀ t w, IsVTOLScheduleFeasible fleet t w →
      vtolScheduleObj { fleet with alpha := α₁ } t₁ ≤
        vtolScheduleObj { fleet with alpha := α₁ } t)
    (hopt₂ : ∀ t w, IsVTOLScheduleFeasible fleet t w →
      vtolScheduleObj { fleet with alpha := α₂ } t₂ ≤
        vtolScheduleObj { fleet with alpha := α₂ } t) :
    (∑ i : Fin N, vtolFlightDuration fleet i (t₂ i) ≤
        ∑ i : Fin N, vtolFlightDuration fleet i (t₁ i)) ∧
      (∑ i : Fin N, t₁ i ≤ ∑ i : Fin N, t₂ i) := by
  have h1 := hopt₁ t₂ w₂ hfeas₂
  have h2 := hopt₂ t₁ w₁ hfeas₁
  have hdur_eq : ∀ α t,
      vtolScheduleObj { fleet with alpha := α } t =
        (∑ i : Fin N, t i) + α * ∑ i : Fin N, vtolFlightDuration fleet i (t i) := fun α t ↦ by
    simp only [vtolScheduleObj_apply, Finset.sum_add_distrib, Finset.mul_sum]
    rfl
  rw [hdur_eq, hdur_eq] at h1 h2
  have hsum_dur : ∑ i : Fin N, vtolFlightDuration fleet i (t₂ i) ≤
      ∑ i : Fin N, vtolFlightDuration fleet i (t₁ i) := by
    have hmul : (α₂ - α₁) * (∑ i : Fin N, vtolFlightDuration fleet i (t₂ i) -
        ∑ i : Fin N, vtolFlightDuration fleet i (t₁ i)) ≤ 0 := by linarith
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (α₂ - α₁) * (∑ i : Fin N, vtolFlightDuration fleet i (t₂ i) -
        ∑ i : Fin N, vtolFlightDuration fleet i (t₁ i)) :=
      mul_pos (sub_pos.mpr hα) (sub_pos.mpr hlt)
    linarith
  have hstart : ∑ i : Fin N, t₁ i ≤ ∑ i : Fin N, t₂ i := by
    have ha : α₁ * ∑ i : Fin N, vtolFlightDuration fleet i (t₂ i) ≤
        α₁ * ∑ i : Fin N, vtolFlightDuration fleet i (t₁ i) :=
      mul_le_mul_of_nonneg_left hsum_dur hα₁
    linarith
  exact ⟨hsum_dur, hstart⟩

end Section5Scenario

end Papers.arxiv_2303_03351
