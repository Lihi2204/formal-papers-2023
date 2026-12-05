module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Chandler, Bernd Porr, Alice
   Miller, Giulia Lafratta, "Model Checking for Closed-Loop Robot Reactive Planning",
   arXiv:2311.09780, https://arxiv.org/abs/2311.09780, DOI: https://doi.org/10.4204/EPTCS.395.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09780.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max

/-!
# Point-Cloud Abstraction and Axis-Symmetry Filtering

Formalization of the 2D LiDAR point-cloud abstraction, axis-symmetry filtering, and lateral
disturbance localization from Chandler, Porr, Miller, and Lafratta (`arXiv:2311.09780`).

## Main declarations

* `longOffset`, `shiftPoint`, `reflectXAxis`, `reflectYAxis`: longitudinal forward-simulation
  offset, planar point-cloud translation, and involutive linear-isometry axis reflections on
  `EuclideanSpace ℝ (Fin 2)`.
* `forwardSimX`, `inLeftCorridor`, `inRightCorridor`, `leftLateralSet`, `rightLateralSet`:
  one-step lateral disturbance subsets $o_1$ and $o_2$ and their disjointness and reflection
  symmetries.
* `minAbsY`, `nearestPosLateralY`, `nearestNegLateralY`, `posLatOffset`, `negLatOffset`:
  nearest lateral disturbance coordinates $D^+_y$ and $D^-_y$ and signed lateral offsets
  $\Delta^+_y$ and $\Delta^-_y$.
* `inFrontLateralBand`, `inBackLateralBand`, `posFrontSet`, `posBackSet`, `negFrontSet`,
  `negBackSet`: three-step lateral subsets $o_3, o_4, o_5, o_6$, reflection duality, and
  mutual disjointness.

## Source correspondence

`main.tex` (`\label{sect:update}`, lines 272–343):
* `\label{eq:offx}`: `longOffset`, `longOffset_eq_sub_of_lt`, `longOffset_eq_zero_of_le`.
* Equations (4)–(5): `inLeftCorridor`, `inRightCorridor`, `leftLateralSet` ($o_1$), and
  `rightLateralSet` ($o_2$).
* Equations (6)–(7), `\label{eq:offyneg}`: `nearestPosLateralY` ($D^+_y$),
  `nearestNegLateralY` ($D^-_y$), `posLatOffset` ($\Delta^+_y$), and `negLatOffset` ($\Delta^-_y$).
* Equations (8)–(9): `inFrontLateralBand`, `inBackLateralBand`, `posFrontSet` ($o_3$),
  `negFrontSet` ($o_4$), `posBackSet` ($o_5$), and `negBackSet` ($o_6$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_09780

/-! ## Longitudinal Offsets, Translations, and Axis Reflections -/

/-- Longitudinal forward-simulation offset `Δₓ = max (Dₓ - dSafe) 0` moving the abstraction
to distance `dSafe` from a disturbance `D` whenever `dSafe < Dₓ`. -/
def longOffset (dSafe : ℝ) (D : EuclideanSpace ℝ (Fin 2)) : ℝ := max (D 0 - dSafe) 0

/-- Definitional unfolding of `longOffset`. -/
lemma longOffset_def (dSafe : ℝ) (D : EuclideanSpace ℝ (Fin 2)) :
    longOffset dSafe D = max (D 0 - dSafe) 0 := rfl

/-- The longitudinal forward-simulation offset `longOffset dSafe D` is always nonnegative. -/
theorem longOffset_nonneg (dSafe : ℝ) (D : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ longOffset dSafe D := le_max_right _ _

/-- When `dSafe < D 0`, the longitudinal offset equals `D 0 - dSafe`. -/
theorem longOffset_eq_sub_of_lt {dSafe : ℝ} {D : EuclideanSpace ℝ (Fin 2)} (h : dSafe < D 0) :
    longOffset dSafe D = D 0 - dSafe := max_eq_left (sub_nonneg.mpr h.le)

/-- When `D 0 ≤ dSafe`, no forward simulation is needed and `longOffset dSafe D = 0`. -/
theorem longOffset_eq_zero_of_le {dSafe : ℝ} {D : EuclideanSpace ℝ (Fin 2)} (h : D 0 ≤ dSafe) :
    longOffset dSafe D = 0 := max_eq_right (sub_nonpos.mpr h)

/-- Planar point-cloud translation `(x, y) ↦ (x - dx, y - dy)` on `EuclideanSpace ℝ (Fin 2)`. -/
def shiftPoint (dx dy : ℝ) (o : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[o 0 - dx, o 1 - dy]

/-- Definitional unfolding of `shiftPoint`. -/
lemma shiftPoint_def (dx dy : ℝ) (o : EuclideanSpace ℝ (Fin 2)) :
    shiftPoint dx dy o = !₂[o 0 - dx, o 1 - dy] := rfl

@[simp, grind =]
theorem shiftPoint_apply_zero (dx dy : ℝ) (o : EuclideanSpace ℝ (Fin 2)) :
    shiftPoint dx dy o 0 = o 0 - dx := by
  simp [shiftPoint_def]

@[simp, grind =]
theorem shiftPoint_apply_one (dx dy : ℝ) (o : EuclideanSpace ℝ (Fin 2)) :
    shiftPoint dx dy o 1 = o 1 - dy := by
  simp [shiftPoint_def]

@[simp]
theorem shiftPoint_zero_zero (o : EuclideanSpace ℝ (Fin 2)) : shiftPoint 0 0 o = o := by
  ext i; fin_cases i <;> simp

/-- Composition of two planar translations adds their displacement vectors. -/
theorem shiftPoint_shiftPoint (dx₁ dy₁ dx₂ dy₂ : ℝ) (o : EuclideanSpace ℝ (Fin 2)) :
    shiftPoint dx₂ dy₂ (shiftPoint dx₁ dy₁ o) = shiftPoint (dx₁ + dx₂) (dy₁ + dy₂) o := by
  ext i; fin_cases i <;> simp <;> ring

/-- Planar translation `shiftPoint dx dy` is injective for every `(dx, dy)`. -/
theorem shiftPoint_injective (dx dy : ℝ) : Function.Injective (shiftPoint dx dy) := by
  intro o₁ o₂ h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [shiftPoint_apply_zero, shiftPoint_apply_one, sub_left_inj] at h0 h1
  ext i; fin_cases i <;> assumption

/-- Reflection across the `x`-axis `(x, y) ↦ (x, -y)` as a linear isometry equivalence on
`EuclideanSpace ℝ (Fin 2)`. -/
def reflectXAxis : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun o := !₂[o 0, -o 1]
  invFun o := !₂[o 0, -o 1]
  left_inv o := by ext i; fin_cases i <;> simp
  right_inv o := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_neg]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp

/-- Definitional unfolding of `reflectXAxis` evaluation. -/
lemma reflectXAxis_def (o : EuclideanSpace ℝ (Fin 2)) : reflectXAxis o = !₂[o 0, -o 1] := rfl

@[simp, grind =]
theorem reflectXAxis_apply_zero (o : EuclideanSpace ℝ (Fin 2)) : reflectXAxis o 0 = o 0 := by
  simp [reflectXAxis_def]

@[simp, grind =]
theorem reflectXAxis_apply_one (o : EuclideanSpace ℝ (Fin 2)) : reflectXAxis o 1 = -o 1 := by
  simp [reflectXAxis_def]

@[simp]
theorem reflectXAxis_symm : reflectXAxis.symm = reflectXAxis :=
  LinearIsometryEquiv.ext fun _ => rfl

@[simp]
theorem reflectXAxis_reflectXAxis (o : EuclideanSpace ℝ (Fin 2)) :
    reflectXAxis (reflectXAxis o) = o := by ext i; fin_cases i <;> simp

/-- `reflectXAxis` is an involution on `EuclideanSpace ℝ (Fin 2)`. -/
theorem reflectXAxis_involutive : Function.Involutive reflectXAxis := reflectXAxis_reflectXAxis

/-- `reflectXAxis` preserves the Euclidean norm. -/
theorem norm_reflectXAxis (o : EuclideanSpace ℝ (Fin 2)) : ‖reflectXAxis o‖ = ‖o‖ :=
  reflectXAxis.norm_map o

/-- Reflecting across the `x`-axis negates the `y`-translation of `shiftPoint`. -/
theorem reflectXAxis_shiftPoint (dx dy : ℝ) (o : EuclideanSpace ℝ (Fin 2)) :
    reflectXAxis (shiftPoint dx dy o) = shiftPoint dx (-dy) (reflectXAxis o) := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg]; ring

/-- Reflection across the `y`-axis `(x, y) ↦ (-x, y)` as a linear isometry equivalence on
`EuclideanSpace ℝ (Fin 2)`. -/
def reflectYAxis : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun o := !₂[-o 0, o 1]
  invFun o := !₂[-o 0, o 1]
  left_inv o := by ext i; fin_cases i <;> simp
  right_inv o := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_neg]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp

/-- Definitional unfolding of `reflectYAxis` evaluation. -/
lemma reflectYAxis_def (o : EuclideanSpace ℝ (Fin 2)) : reflectYAxis o = !₂[-o 0, o 1] := rfl

@[simp, grind =]
theorem reflectYAxis_apply_zero (o : EuclideanSpace ℝ (Fin 2)) : reflectYAxis o 0 = -o 0 := by
  simp [reflectYAxis_def]

@[simp, grind =]
theorem reflectYAxis_apply_one (o : EuclideanSpace ℝ (Fin 2)) : reflectYAxis o 1 = o 1 := by
  simp [reflectYAxis_def]

@[simp]
theorem reflectYAxis_symm : reflectYAxis.symm = reflectYAxis :=
  LinearIsometryEquiv.ext fun _ => rfl

@[simp]
theorem reflectYAxis_reflectYAxis (o : EuclideanSpace ℝ (Fin 2)) :
    reflectYAxis (reflectYAxis o) = o := by ext i; fin_cases i <;> simp

/-- `reflectYAxis` is an involution on `EuclideanSpace ℝ (Fin 2)`. -/
theorem reflectYAxis_involutive : Function.Involutive reflectYAxis := reflectYAxis_reflectYAxis

/-- `reflectYAxis` preserves the Euclidean norm. -/
theorem norm_reflectYAxis (o : EuclideanSpace ℝ (Fin 2)) : ‖reflectYAxis o‖ = ‖o‖ :=
  reflectYAxis.norm_map o

/-- Reflecting across the `y`-axis negates the `x`-translation of `shiftPoint`. -/
theorem reflectYAxis_shiftPoint (dx dy : ℝ) (o : EuclideanSpace ℝ (Fin 2)) :
    reflectYAxis (shiftPoint dx dy o) = shiftPoint (-dx) dy (reflectYAxis o) := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg]; ring

/-! ## Forward Simulation and One-Step Lateral Subsets -/

/-- Forward-simulated point cloud obtained by subtracting `longOffset dSafe D` from the
`x`-coordinate of every observation in `O`. -/
noncomputable def forwardSimX (dSafe : ℝ) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  O.image (shiftPoint (longOffset dSafe D) 0)

/-- Definitional unfolding of `forwardSimX`. -/
lemma forwardSimX_def (dSafe : ℝ) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    forwardSimX dSafe D O =
      let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
      O.image (shiftPoint (longOffset dSafe D) 0) := rfl

/-- Membership characterization for `forwardSimX`. -/
@[simp, grind =]
theorem mem_forwardSimX {dSafe : ℝ} {D o : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} :
    o ∈ forwardSimX dSafe D O ↔ ∃ o₀ ∈ O, shiftPoint (longOffset dSafe D) 0 o₀ = o := by
  classical
  simp [forwardSimX_def]

/-- Forward `x`-simulation commutes with reflecting the point cloud across the `x`-axis. -/
theorem forwardSimX_reflectXAxis [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (dSafe : ℝ) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    forwardSimX dSafe D (O.image reflectXAxis) = (forwardSimX dSafe D O).image reflectXAxis := by
  ext o; simp only [mem_forwardSimX, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨o₀, ho₀, rfl⟩, rfl⟩
    exact ⟨shiftPoint (longOffset dSafe D) 0 o₀, ⟨o₀, ho₀, rfl⟩, by simp [reflectXAxis_shiftPoint]⟩
  · rintro ⟨_, ⟨o₀, ho₀, rfl⟩, rfl⟩
    exact ⟨reflectXAxis o₀, ⟨o₀, ho₀, rfl⟩, by simp [reflectXAxis_shiftPoint]⟩

/-- Positive lateral corridor predicate defining membership in the left lateral subset `o₁`. -/
def inLeftCorridor (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < o 1 ∧ o 1 < p.dMax + p.dSafe ∧ |o 0| ≤ p.dSafe

/-- Definitional unfolding of `inLeftCorridor`. -/
lemma inLeftCorridor_def (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) :
    inLeftCorridor p o = (0 < o 1 ∧ o 1 < p.dMax + p.dSafe ∧ |o 0| ≤ p.dSafe) := rfl

/-- Membership characterization for `inLeftCorridor`. -/
theorem inLeftCorridor_iff (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) :
    inLeftCorridor p o ↔ 0 < o 1 ∧ o 1 < p.dMax + p.dSafe ∧ |o 0| ≤ p.dSafe := Iff.rfl

/-- Negative lateral corridor predicate defining membership in the right lateral subset `o₂`. -/
def inRightCorridor (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) : Prop :=
  -(p.dMax + p.dSafe) < o 1 ∧ o 1 < 0 ∧ |o 0| ≤ p.dSafe

/-- Definitional unfolding of `inRightCorridor`. -/
lemma inRightCorridor_def (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) :
    inRightCorridor p o = (-(p.dMax + p.dSafe) < o 1 ∧ o 1 < 0 ∧ |o 0| ≤ p.dSafe) := rfl

/-- Membership characterization for `inRightCorridor`. -/
theorem inRightCorridor_iff (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) :
    inRightCorridor p o ↔ -(p.dMax + p.dSafe) < o 1 ∧ o 1 < 0 ∧ |o 0| ≤ p.dSafe := Iff.rfl

/-- Reflection across the `x`-axis exchanges the positive and negative lateral corridors. -/
theorem inLeftCorridor_reflectXAxis_iff (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) :
    inLeftCorridor p (reflectXAxis o) ↔ inRightCorridor p o := by
  simp only [inLeftCorridor_iff, inRightCorridor_iff, reflectXAxis_apply_zero,
    reflectXAxis_apply_one]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, h3⟩⟩

/-- Reflection across the `x`-axis exchanges the negative and positive lateral corridors. -/
theorem inRightCorridor_reflectXAxis_iff (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) :
    inRightCorridor p (reflectXAxis o) ↔ inLeftCorridor p o := by
  simpa using (inLeftCorridor_reflectXAxis_iff p (reflectXAxis o)).symm

/-- Reflection across the `y`-axis preserves the positive lateral corridor. -/
theorem inLeftCorridor_reflectYAxis_iff (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) :
    inLeftCorridor p (reflectYAxis o) ↔ inLeftCorridor p o := by
  simp [inLeftCorridor_iff, abs_neg]

/-- Reflection across the `y`-axis preserves the negative lateral corridor. -/
theorem inRightCorridor_reflectYAxis_iff (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) :
    inRightCorridor p (reflectYAxis o) ↔ inRightCorridor p o := by
  simp [inRightCorridor_iff, abs_neg]

/-- Positive lateral disturbance subset `o₁` obtained by filtering `forwardSimX` by
`inLeftCorridor`. -/
noncomputable def leftLateralSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decPred (inLeftCorridor p)
  (forwardSimX p.dSafe D O).filter (inLeftCorridor p)

/-- Definitional unfolding of `leftLateralSet`. -/
lemma leftLateralSet_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    leftLateralSet p D O =
      let _ := Classical.decPred (inLeftCorridor p)
      (forwardSimX p.dSafe D O).filter (inLeftCorridor p) := rfl

/-- Negative lateral disturbance subset `o₂` obtained by filtering `forwardSimX` by
`inRightCorridor`. -/
noncomputable def rightLateralSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decPred (inRightCorridor p)
  (forwardSimX p.dSafe D O).filter (inRightCorridor p)

/-- Definitional unfolding of `rightLateralSet`. -/
lemma rightLateralSet_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    rightLateralSet p D O =
      let _ := Classical.decPred (inRightCorridor p)
      (forwardSimX p.dSafe D O).filter (inRightCorridor p) := rfl

/-- Membership characterization for `leftLateralSet` (`o₁`). -/
@[simp, grind =]
theorem mem_leftLateralSet {p : PlannerParams} {D o : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} :
    o ∈ leftLateralSet p D O ↔ o ∈ forwardSimX p.dSafe D O ∧ inLeftCorridor p o := by
  classical
  simp [leftLateralSet_def]

/-- Membership characterization for `rightLateralSet` (`o₂`). -/
@[simp, grind =]
theorem mem_rightLateralSet {p : PlannerParams} {D o : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} :
    o ∈ rightLateralSet p D O ↔ o ∈ forwardSimX p.dSafe D O ∧ inRightCorridor p o := by
  classical
  simp [rightLateralSet_def]

/-- The positive and negative lateral subsets `o₁` and `o₂` are disjoint. -/
theorem disjoint_leftLateralSet_rightLateralSet (p : PlannerParams)
    (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (leftLateralSet p D O) (rightLateralSet p D O) :=
  Finset.disjoint_left.2 fun _ ho1 ho2 => by
    have h1 := (inLeftCorridor_iff p _).mp (mem_leftLateralSet.mp ho1).2
    have h2 := (inRightCorridor_iff p _).mp (mem_rightLateralSet.mp ho2).2
    linarith [h1.1, h2.2.1]

/-- Reflecting the point cloud across the `x`-axis sends `o₂` onto `o₁` of the reflected cloud. -/
theorem leftLateralSet_reflectXAxis [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    leftLateralSet p D (O.image reflectXAxis) = (rightLateralSet p D O).image reflectXAxis := by
  ext o
  simp only [mem_leftLateralSet, forwardSimX_reflectXAxis, Finset.mem_image, mem_rightLateralSet]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, ⟨hx, (inLeftCorridor_reflectXAxis_iff p x).mp h⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, (inLeftCorridor_reflectXAxis_iff p x).mpr h⟩

/-- Reflecting the point cloud across the `x`-axis sends `o₁` onto `o₂` of the reflected cloud. -/
theorem rightLateralSet_reflectXAxis [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    rightLateralSet p D (O.image reflectXAxis) = (leftLateralSet p D O).image reflectXAxis := by
  ext o
  simp only [mem_rightLateralSet, forwardSimX_reflectXAxis, Finset.mem_image, mem_leftLateralSet]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, ⟨hx, (inRightCorridor_reflectXAxis_iff p x).mp h⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, (inRightCorridor_reflectXAxis_iff p x).mpr h⟩

/-- Nonemptiness of `o₁` on the `x`-reflected cloud is equivalent to nonemptiness of `o₂`. -/
theorem leftLateralSet_nonempty_reflectXAxis_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (leftLateralSet p D (O.image reflectXAxis)).Nonempty ↔ (rightLateralSet p D O).Nonempty := by
  rw [leftLateralSet_reflectXAxis, Finset.image_nonempty]

/-- Nonemptiness of `o₂` on the `x`-reflected cloud is equivalent to nonemptiness of `o₁`. -/
theorem rightLateralSet_nonempty_reflectXAxis_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (rightLateralSet p D (O.image reflectXAxis)).Nonempty ↔ (leftLateralSet p D O).Nonempty := by
  rw [rightLateralSet_reflectXAxis, Finset.image_nonempty]

/-! ## Nearest Lateral Disturbances and Lateral Offsets -/

/-- Minimum vertical magnitude `min_{o ∈ S} |o_y|` over a nonempty finite planar point set. -/
noncomputable def minAbsY (S : Finset (EuclideanSpace ℝ (Fin 2))) (hS : S.Nonempty) : ℝ :=
  (@Finset.image _ _ (Classical.decEq ℝ) (fun o => |o 1|) S).inf' (hS.image _) id

/-- Definitional unfolding of `minAbsY`. -/
lemma minAbsY_def (S : Finset (EuclideanSpace ℝ (Fin 2))) (hS : S.Nonempty) :
    minAbsY S hS =
      (@Finset.image _ _ (Classical.decEq ℝ) (fun o => |o 1|) S).inf' (hS.image _) id := rfl

private theorem minAbsY_mem {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) :
    ∃ o ∈ S, |o 1| = minAbsY S hS := by
  let _ := Classical.decEq ℝ
  rw [minAbsY_def]
  exact Finset.mem_image.mp (Finset.min'_mem
    (@Finset.image _ _ (Classical.decEq ℝ) (fun o => |o 1|) S) (hS.image _))

private theorem minAbsY_le {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty)
    {o : EuclideanSpace ℝ (Fin 2)} (ho : o ∈ S) : minAbsY S hS ≤ |o 1| := by
  let _ := Classical.decEq ℝ
  rw [minAbsY_def]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ho)

/-- Nearest positive lateral disturbance coordinate `D⁺_y = min_{o ∈ o₁} |o_y|` when `o₁` is
nonempty. -/
noncomputable def nearestPosLateralY (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) (ho1 : (leftLateralSet p D O).Nonempty) : ℝ :=
  minAbsY (leftLateralSet p D O) ho1

/-- Definitional unfolding of `nearestPosLateralY`. -/
lemma nearestPosLateralY_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) (ho1 : (leftLateralSet p D O).Nonempty) :
    nearestPosLateralY p D O ho1 = minAbsY (leftLateralSet p D O) ho1 := rfl

/-- Nearest negative lateral disturbance coordinate `D⁻_y = -min_{o ∈ o₂} |o_y|` when `o₂` is
nonempty. -/
noncomputable def nearestNegLateralY (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) (ho2 : (rightLateralSet p D O).Nonempty) : ℝ :=
  -minAbsY (rightLateralSet p D O) ho2

/-- Definitional unfolding of `nearestNegLateralY`. -/
lemma nearestNegLateralY_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) (ho2 : (rightLateralSet p D O).Nonempty) :
    nearestNegLateralY p D O ho2 = -minAbsY (rightLateralSet p D O) ho2 := rfl

/-- Every positive nearest lateral disturbance satisfies `0 < D⁺_y`. -/
theorem nearestPosLateralY_pos (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) (ho1 : (leftLateralSet p D O).Nonempty) :
    0 < nearestPosLateralY p D O ho1 := by
  rcases minAbsY_mem ho1 with ⟨o, ho, heo⟩
  have hcor := (inLeftCorridor_iff p o).mp (mem_leftLateralSet.mp ho).2
  rw [nearestPosLateralY_def, ← heo, abs_of_pos hcor.1]; exact hcor.1

/-- `D⁺_y ≤ o 1` for every observation `o ∈ o₁`. -/
theorem nearestPosLateralY_le {p : PlannerParams} {D : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} (ho1 : (leftLateralSet p D O).Nonempty)
    {o : EuclideanSpace ℝ (Fin 2)} (ho : o ∈ leftLateralSet p D O) :
    nearestPosLateralY p D O ho1 ≤ o 1 := by
  have hle := minAbsY_le ho1 ho
  have hpos := ((inLeftCorridor_iff p o).mp (mem_leftLateralSet.mp ho).2).1
  rw [nearestPosLateralY_def]; rwa [abs_of_pos hpos] at hle

/-- The nearest positive lateral disturbance `D⁺_y` is attained by some point in `o₁`. -/
theorem exists_mem_leftLateralSet_eq_nearestPosLateralY (p : PlannerParams)
    (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2)))
    (ho1 : (leftLateralSet p D O).Nonempty) :
    ∃ o ∈ leftLateralSet p D O, o 1 = nearestPosLateralY p D O ho1 := by
  rcases minAbsY_mem ho1 with ⟨o, ho, heo⟩
  have hpos := ((inLeftCorridor_iff p o).mp (mem_leftLateralSet.mp ho).2).1
  rw [abs_of_pos hpos] at heo; exact ⟨o, ho, heo⟩

/-- Every negative nearest lateral disturbance satisfies `D⁻_y < 0`. -/
theorem nearestNegLateralY_neg (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) (ho2 : (rightLateralSet p D O).Nonempty) :
    nearestNegLateralY p D O ho2 < 0 := by
  rcases minAbsY_mem ho2 with ⟨o, ho, heo⟩
  have hneg := ((inRightCorridor_iff p o).mp (mem_rightLateralSet.mp ho).2).2.1
  rw [nearestNegLateralY_def, ← heo, abs_of_neg hneg]; linarith

/-- `|D⁻_y| ≤ |o 1|` for every observation `o ∈ o₂`. -/
theorem abs_nearestNegLateralY_le {p : PlannerParams} {D : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} (ho2 : (rightLateralSet p D O).Nonempty)
    {o : EuclideanSpace ℝ (Fin 2)} (ho : o ∈ rightLateralSet p D O) :
    |nearestNegLateralY p D O ho2| ≤ |o 1| := by
  have hneg := nearestNegLateralY_neg p D O ho2
  rw [nearestNegLateralY_def] at hneg ⊢
  have hm : 0 < minAbsY (rightLateralSet p D O) ho2 := by linarith
  rw [abs_neg, abs_of_pos hm]; exact minAbsY_le ho2 ho

/-- The nearest negative lateral disturbance `D⁻_y` is attained by some point in `o₂`. -/
theorem exists_mem_rightLateralSet_eq_nearestNegLateralY (p : PlannerParams)
    (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2)))
    (ho2 : (rightLateralSet p D O).Nonempty) :
    ∃ o ∈ rightLateralSet p D O, o 1 = nearestNegLateralY p D O ho2 := by
  rcases minAbsY_mem ho2 with ⟨o, ho, heo⟩
  have hneg := ((inRightCorridor_iff p o).mp (mem_rightLateralSet.mp ho).2).2.1
  rw [abs_of_neg hneg] at heo
  refine ⟨o, ho, ?_⟩; rw [nearestNegLateralY_def]; linarith

private theorem minAbsY_image_reflectXAxis [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (hS : S.Nonempty) :
    minAbsY (S.image reflectXAxis) (hS.image _) = minAbsY S hS := by
  have himg : @Finset.image _ _ (Classical.decEq ℝ) (fun o => |o 1|) (S.image reflectXAxis) =
      @Finset.image _ _ (Classical.decEq ℝ) (fun o => |o 1|) S := by
    let _ := Classical.decEq ℝ
    ext r; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨o, ho, rfl⟩, h⟩ => ⟨o, ho, by simpa using h⟩,
      fun ⟨o, ho, h⟩ => ⟨reflectXAxis o, ⟨o, ho, rfl⟩, by simpa using h⟩⟩
  simp only [minAbsY_def]; congr 1

/-- Nearest positive lateral coordinate on the `x`-reflected cloud equals `-D⁻_y`. -/
theorem nearestPosLateralY_reflectXAxis [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2)))
    (ho2 : (rightLateralSet p D O).Nonempty) :
    nearestPosLateralY p D (O.image reflectXAxis)
        ((leftLateralSet_nonempty_reflectXAxis_iff p D O).mpr ho2) =
      -nearestNegLateralY p D O ho2 := by
  rw [nearestPosLateralY_def, nearestNegLateralY_def, neg_neg]
  simpa [leftLateralSet_reflectXAxis p D O] using
    minAbsY_image_reflectXAxis (rightLateralSet p D O) ho2

/-- Nearest negative lateral coordinate on the `x`-reflected cloud equals `-D⁺_y`. -/
theorem nearestNegLateralY_reflectXAxis [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2)))
    (ho1 : (leftLateralSet p D O).Nonempty) :
    nearestNegLateralY p D (O.image reflectXAxis)
        ((rightLateralSet_nonempty_reflectXAxis_iff p D O).mpr ho1) =
      -nearestPosLateralY p D O ho1 := by
  rw [nearestNegLateralY_def, nearestPosLateralY_def]
  simpa [rightLateralSet_reflectXAxis p D O] using
    congr_arg Neg.neg (minAbsY_image_reflectXAxis (leftLateralSet p D O) ho1)

/-- Positive lateral displacement offset `Δ⁺_y = D⁺_y - dSafe`. -/
noncomputable def posLatOffset (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) (ho1 : (leftLateralSet p D O).Nonempty) : ℝ :=
  nearestPosLateralY p D O ho1 - p.dSafe

/-- Definitional unfolding of `posLatOffset`. -/
lemma posLatOffset_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) (ho1 : (leftLateralSet p D O).Nonempty) :
    posLatOffset p D O ho1 = nearestPosLateralY p D O ho1 - p.dSafe := rfl

/-- Negative lateral displacement offset `Δ⁻_y = D⁻_y + dSafe`. -/
noncomputable def negLatOffset (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) (ho2 : (rightLateralSet p D O).Nonempty) : ℝ :=
  nearestNegLateralY p D O ho2 + p.dSafe

/-- Definitional unfolding of `negLatOffset`. -/
lemma negLatOffset_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) (ho2 : (rightLateralSet p D O).Nonempty) :
    negLatOffset p D O ho2 = nearestNegLateralY p D O ho2 + p.dSafe := rfl

/-- Positive lateral offset on the `x`-reflected cloud equals `-Δ⁻_y`. -/
theorem posLatOffset_reflectXAxis [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2)))
    (ho2 : (rightLateralSet p D O).Nonempty) :
    posLatOffset p D (O.image reflectXAxis)
        ((leftLateralSet_nonempty_reflectXAxis_iff p D O).mpr ho2) =
      -negLatOffset p D O ho2 := by
  rw [posLatOffset_def, negLatOffset_def, nearestPosLateralY_reflectXAxis p D O ho2]; ring

/-- Negative lateral offset on the `x`-reflected cloud equals `-Δ⁺_y`. -/
theorem negLatOffset_reflectXAxis [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2)))
    (ho1 : (leftLateralSet p D O).Nonempty) :
    negLatOffset p D (O.image reflectXAxis)
        ((rightLateralSet_nonempty_reflectXAxis_iff p D O).mpr ho1) =
      -posLatOffset p D O ho1 := by
  rw [posLatOffset_def, negLatOffset_def, nearestNegLateralY_reflectXAxis p D O ho1]; ring

/-! ## Three-Step Lateral Subsets -/

/-- Forward three-step band predicate `dSafe < o_x ≤ beta * dSafe ∧ |o_y| ≤ (wheelbase + tol) / 2`
defining membership in `o₃` and `o₄` after longitudinal and lateral shifting. -/
def inFrontLateralBand (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p.dSafe < o 0 ∧ o 0 ≤ p.beta * p.dSafe ∧ |o 1| ≤ (p.wheelbase + p.tol) / 2

/-- Definitional unfolding of `inFrontLateralBand`. -/
lemma inFrontLateralBand_def (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) :
    inFrontLateralBand p o =
      (p.dSafe < o 0 ∧ o 0 ≤ p.beta * p.dSafe ∧ |o 1| ≤ (p.wheelbase + p.tol) / 2) := rfl

/-- Membership characterization for `inFrontLateralBand`. -/
theorem inFrontLateralBand_iff (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) :
    inFrontLateralBand p o ↔
      p.dSafe < o 0 ∧ o 0 ≤ p.beta * p.dSafe ∧ |o 1| ≤ (p.wheelbase + p.tol) / 2 := Iff.rfl

/-- Backward three-step band predicate `-beta * dSafe ≤ o_x < -dSafe` with
`|o_y| ≤ (wheelbase + tol) / 2`, defining membership in `o₅` and `o₆` after shifting. -/
def inBackLateralBand (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) : Prop :=
  -p.beta * p.dSafe ≤ o 0 ∧ o 0 < -p.dSafe ∧ |o 1| ≤ (p.wheelbase + p.tol) / 2

/-- Definitional unfolding of `inBackLateralBand`. -/
lemma inBackLateralBand_def (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) :
    inBackLateralBand p o =
      (-p.beta * p.dSafe ≤ o 0 ∧ o 0 < -p.dSafe ∧ |o 1| ≤ (p.wheelbase + p.tol) / 2) := rfl

/-- Membership characterization for `inBackLateralBand`. -/
theorem inBackLateralBand_iff (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) :
    inBackLateralBand p o ↔
      -p.beta * p.dSafe ≤ o 0 ∧ o 0 < -p.dSafe ∧ |o 1| ≤ (p.wheelbase + p.tol) / 2 := Iff.rfl

/-- Reflection across the `y`-axis exchanges the forward and backward three-step bands. -/
theorem inFrontLateralBand_reflectYAxis_iff (p : PlannerParams)
    (o : EuclideanSpace ℝ (Fin 2)) :
    inFrontLateralBand p (reflectYAxis o) ↔ inBackLateralBand p o := by
  simp only [inFrontLateralBand_iff, inBackLateralBand_iff, reflectYAxis_apply_zero,
    reflectYAxis_apply_one]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, h3⟩⟩

/-- Reflection across the `y`-axis exchanges the backward and forward three-step bands. -/
theorem inBackLateralBand_reflectYAxis_iff (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) :
    inBackLateralBand p (reflectYAxis o) ↔ inFrontLateralBand p o := by
  simpa using (inFrontLateralBand_reflectYAxis_iff p (reflectYAxis o)).symm

/-- Reflection across the `x`-axis preserves the forward three-step band. -/
theorem inFrontLateralBand_reflectXAxis_iff (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) :
    inFrontLateralBand p (reflectXAxis o) ↔ inFrontLateralBand p o := by
  simp [inFrontLateralBand_iff, abs_neg]

/-- Reflection across the `x`-axis preserves the backward three-step band. -/
theorem inBackLateralBand_reflectXAxis_iff (p : PlannerParams) (o : EuclideanSpace ℝ (Fin 2)) :
    inBackLateralBand p (reflectXAxis o) ↔ inBackLateralBand p o := by
  simp [inBackLateralBand_iff, abs_neg]

/-- Every point in the forward three-step band satisfies `p.dSafe < |o 0|`. -/
theorem dSafe_lt_abs_of_inFrontLateralBand {p : PlannerParams} {o : EuclideanSpace ℝ (Fin 2)}
    (h : inFrontLateralBand p o) : p.dSafe < |o 0| := by
  have h' := (inFrontLateralBand_iff p o).mp h
  simpa [abs_of_pos (lt_trans p.hdSafe h'.1)] using h'.1

/-- Every point in the backward three-step band satisfies `p.dSafe < |o 0|`. -/
theorem dSafe_lt_abs_of_inBackLateralBand {p : PlannerParams} {o : EuclideanSpace ℝ (Fin 2)}
    (h : inBackLateralBand p o) : p.dSafe < |o 0| := by
  have h' := (inBackLateralBand_iff p o).mp h
  rw [abs_of_neg (lt_trans h'.2.1 (neg_lt_zero.mpr p.hdSafe))]; linarith [h'.2.1]

/-- Three-step positive-side front subset `o₃` (empty when `o₁ = ∅`). -/
noncomputable def posFrontSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  let _ := Classical.decPred (inFrontLateralBand p)
  if ho1 : (leftLateralSet p D O).Nonempty then
    ((forwardSimX p.dSafe D O).image (shiftPoint 0 (posLatOffset p D O ho1))).filter
      (inFrontLateralBand p)
  else ∅

/-- Definitional unfolding of `posFrontSet`. -/
lemma posFrontSet_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    posFrontSet p D O =
      let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
      let _ := Classical.decPred (inFrontLateralBand p)
      if ho1 : (leftLateralSet p D O).Nonempty then
        ((forwardSimX p.dSafe D O).image (shiftPoint 0 (posLatOffset p D O ho1))).filter
          (inFrontLateralBand p)
      else ∅ := rfl

/-- Three-step positive-side back subset `o₅` (empty when `o₁ = ∅`). -/
noncomputable def posBackSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  let _ := Classical.decPred (inBackLateralBand p)
  if ho1 : (leftLateralSet p D O).Nonempty then
    ((forwardSimX p.dSafe D O).image (shiftPoint 0 (posLatOffset p D O ho1))).filter
      (inBackLateralBand p)
  else ∅

/-- Definitional unfolding of `posBackSet`. -/
lemma posBackSet_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    posBackSet p D O =
      let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
      let _ := Classical.decPred (inBackLateralBand p)
      if ho1 : (leftLateralSet p D O).Nonempty then
        ((forwardSimX p.dSafe D O).image (shiftPoint 0 (posLatOffset p D O ho1))).filter
          (inBackLateralBand p)
      else ∅ := rfl

/-- Three-step negative-side front subset `o₄` (empty when `o₂ = ∅`). -/
noncomputable def negFrontSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  let _ := Classical.decPred (inFrontLateralBand p)
  if ho2 : (rightLateralSet p D O).Nonempty then
    ((forwardSimX p.dSafe D O).image (shiftPoint 0 (negLatOffset p D O ho2))).filter
      (inFrontLateralBand p)
  else ∅

/-- Definitional unfolding of `negFrontSet`. -/
lemma negFrontSet_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    negFrontSet p D O =
      let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
      let _ := Classical.decPred (inFrontLateralBand p)
      if ho2 : (rightLateralSet p D O).Nonempty then
        ((forwardSimX p.dSafe D O).image (shiftPoint 0 (negLatOffset p D O ho2))).filter
          (inFrontLateralBand p)
      else ∅ := rfl

/-- Three-step negative-side back subset `o₆` (empty when `o₂ = ∅`). -/
noncomputable def negBackSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  let _ := Classical.decPred (inBackLateralBand p)
  if ho2 : (rightLateralSet p D O).Nonempty then
    ((forwardSimX p.dSafe D O).image (shiftPoint 0 (negLatOffset p D O ho2))).filter
      (inBackLateralBand p)
  else ∅

/-- Definitional unfolding of `negBackSet`. -/
lemma negBackSet_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    negBackSet p D O =
      let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
      let _ := Classical.decPred (inBackLateralBand p)
      if ho2 : (rightLateralSet p D O).Nonempty then
        ((forwardSimX p.dSafe D O).image (shiftPoint 0 (negLatOffset p D O ho2))).filter
          (inBackLateralBand p)
      else ∅ := rfl

private theorem mem_shiftedBand_iff {dec : DecidableEq (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → Prop} {decP : DecidablePred P} {dSafe : ℝ}
    {D : EuclideanSpace ℝ (Fin 2)} {O : Finset (EuclideanSpace ℝ (Fin 2))} (dy : ℝ)
    {o : EuclideanSpace ℝ (Fin 2)} :
    o ∈ ((forwardSimX dSafe D O).image (shiftPoint 0 dy)).filter P ↔
      (∃ o₀ ∈ O, shiftPoint (longOffset dSafe D) dy o₀ = o) ∧ P o := by
  simp only [Finset.mem_filter, Finset.mem_image, mem_forwardSimX]
  constructor
  · rintro ⟨⟨_, ⟨o₀, ho₀, rfl⟩, rfl⟩, hP⟩
    exact ⟨⟨o₀, ho₀, by rw [shiftPoint_shiftPoint, add_zero, zero_add]⟩, hP⟩
  · rintro ⟨⟨o₀, ho₀, rfl⟩, hP⟩
    exact ⟨⟨shiftPoint (longOffset dSafe D) 0 o₀, ⟨o₀, ho₀, rfl⟩, by
      rw [shiftPoint_shiftPoint, add_zero, zero_add]⟩, hP⟩

/-- Membership characterization for `posFrontSet` (`o₃`) when `o₁` is nonempty. -/
@[simp, grind =]
theorem mem_posFrontSet_iff {p : PlannerParams} {D : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} (ho1 : (leftLateralSet p D O).Nonempty)
    {o : EuclideanSpace ℝ (Fin 2)} :
    o ∈ posFrontSet p D O ↔
      (∃ o₀ ∈ O, shiftPoint (longOffset p.dSafe D) (posLatOffset p D O ho1) o₀ = o) ∧
        inFrontLateralBand p o := by
  rw [posFrontSet_def, dite_eq_left ho1]; exact mem_shiftedBand_iff _

/-- Membership characterization for `posBackSet` (`o₅`) when `o₁` is nonempty. -/
@[simp, grind =]
theorem mem_posBackSet_iff {p : PlannerParams} {D : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} (ho1 : (leftLateralSet p D O).Nonempty)
    {o : EuclideanSpace ℝ (Fin 2)} :
    o ∈ posBackSet p D O ↔
      (∃ o₀ ∈ O, shiftPoint (longOffset p.dSafe D) (posLatOffset p D O ho1) o₀ = o) ∧
        inBackLateralBand p o := by
  rw [posBackSet_def, dite_eq_left ho1]; exact mem_shiftedBand_iff _

/-- Membership characterization for `negFrontSet` (`o₄`) when `o₂` is nonempty. -/
@[simp, grind =]
theorem mem_negFrontSet_iff {p : PlannerParams} {D : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} (ho2 : (rightLateralSet p D O).Nonempty)
    {o : EuclideanSpace ℝ (Fin 2)} :
    o ∈ negFrontSet p D O ↔
      (∃ o₀ ∈ O, shiftPoint (longOffset p.dSafe D) (negLatOffset p D O ho2) o₀ = o) ∧
        inFrontLateralBand p o := by
  rw [negFrontSet_def, dite_eq_left ho2]; exact mem_shiftedBand_iff _

/-- Membership characterization for `negBackSet` (`o₆`) when `o₂` is nonempty. -/
@[simp, grind =]
theorem mem_negBackSet_iff {p : PlannerParams} {D : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} (ho2 : (rightLateralSet p D O).Nonempty)
    {o : EuclideanSpace ℝ (Fin 2)} :
    o ∈ negBackSet p D O ↔
      (∃ o₀ ∈ O, shiftPoint (longOffset p.dSafe D) (negLatOffset p D O ho2) o₀ = o) ∧
        inBackLateralBand p o := by
  rw [negBackSet_def, dite_eq_left ho2]; exact mem_shiftedBand_iff _

private theorem dSafe_lt_abs_posFront {p : PlannerParams} {D : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} {o : EuclideanSpace ℝ (Fin 2)}
    (ho : o ∈ posFrontSet p D O) : p.dSafe < |o 0| := by
  by_cases h : (leftLateralSet p D O).Nonempty
  · exact dSafe_lt_abs_of_inFrontLateralBand ((mem_posFrontSet_iff h).mp ho).2
  · rw [posFrontSet_def, dite_eq_right h] at ho; exact False.elim (Finset.notMem_empty o ho)

private theorem dSafe_lt_abs_posBack {p : PlannerParams} {D : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} {o : EuclideanSpace ℝ (Fin 2)}
    (ho : o ∈ posBackSet p D O) : p.dSafe < |o 0| := by
  by_cases h : (leftLateralSet p D O).Nonempty
  · exact dSafe_lt_abs_of_inBackLateralBand ((mem_posBackSet_iff h).mp ho).2
  · rw [posBackSet_def, dite_eq_right h] at ho; exact False.elim (Finset.notMem_empty o ho)

private theorem dSafe_lt_abs_negFront {p : PlannerParams} {D : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} {o : EuclideanSpace ℝ (Fin 2)}
    (ho : o ∈ negFrontSet p D O) : p.dSafe < |o 0| := by
  by_cases h : (rightLateralSet p D O).Nonempty
  · exact dSafe_lt_abs_of_inFrontLateralBand ((mem_negFrontSet_iff h).mp ho).2
  · rw [negFrontSet_def, dite_eq_right h] at ho; exact False.elim (Finset.notMem_empty o ho)

private theorem dSafe_lt_abs_negBack {p : PlannerParams} {D : EuclideanSpace ℝ (Fin 2)}
    {O : Finset (EuclideanSpace ℝ (Fin 2))} {o : EuclideanSpace ℝ (Fin 2)}
    (ho : o ∈ negBackSet p D O) : p.dSafe < |o 0| := by
  by_cases h : (rightLateralSet p D O).Nonempty
  · exact dSafe_lt_abs_of_inBackLateralBand ((mem_negBackSet_iff h).mp ho).2
  · rw [negBackSet_def, dite_eq_right h] at ho; exact False.elim (Finset.notMem_empty o ho)

private theorem disjoint_of_abs_lt_of_le {p : PlannerParams}
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : ∀ o ∈ A, p.dSafe < |o 0|) (hB : ∀ o ∈ B, |o 0| ≤ p.dSafe) : Disjoint A B :=
  Finset.disjoint_left.2 fun o hoA hoB => absurd (hA o hoA) (not_lt.mpr (hB o hoB))

/-- `o₃` and `o₅` are disjoint. -/
theorem disjoint_posFrontSet_posBackSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) : Disjoint (posFrontSet p D O) (posBackSet p D O) :=
  Finset.disjoint_left.2 fun _ h3 h5 => by
    by_cases ho1 : (leftLateralSet p D O).Nonempty
    · have h3' := (inFrontLateralBand_iff p _).mp ((mem_posFrontSet_iff ho1).mp h3).2
      have h5' := (inBackLateralBand_iff p _).mp ((mem_posBackSet_iff ho1).mp h5).2
      linarith [p.hdSafe, h3'.1, h5'.2.1]
    · rw [posFrontSet_def, dite_eq_right ho1] at h3; exact False.elim (Finset.notMem_empty _ h3)

/-- `o₄` and `o₆` are disjoint. -/
theorem disjoint_negFrontSet_negBackSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) : Disjoint (negFrontSet p D O) (negBackSet p D O) :=
  Finset.disjoint_left.2 fun _ h4 h6 => by
    by_cases ho2 : (rightLateralSet p D O).Nonempty
    · have h4' := (inFrontLateralBand_iff p _).mp ((mem_negFrontSet_iff ho2).mp h4).2
      have h6' := (inBackLateralBand_iff p _).mp ((mem_negBackSet_iff ho2).mp h6).2
      linarith [p.hdSafe, h4'.1, h6'.2.1]
    · rw [negFrontSet_def, dite_eq_right ho2] at h4; exact False.elim (Finset.notMem_empty _ h4)

/-- `o₃` and `o₁` are disjoint. -/
theorem disjoint_posFrontSet_leftLateralSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (posFrontSet p D O) (leftLateralSet p D O) :=
  disjoint_of_abs_lt_of_le (fun _ => dSafe_lt_abs_posFront)
    fun _ h => ((inLeftCorridor_iff p _).mp (mem_leftLateralSet.mp h).2).2.2

/-- `o₃` and `o₂` are disjoint. -/
theorem disjoint_posFrontSet_rightLateralSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (posFrontSet p D O) (rightLateralSet p D O) :=
  disjoint_of_abs_lt_of_le (fun _ => dSafe_lt_abs_posFront)
    fun _ h => ((inRightCorridor_iff p _).mp (mem_rightLateralSet.mp h).2).2.2

/-- `o₅` and `o₁` are disjoint. -/
theorem disjoint_posBackSet_leftLateralSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (posBackSet p D O) (leftLateralSet p D O) :=
  disjoint_of_abs_lt_of_le (fun _ => dSafe_lt_abs_posBack)
    fun _ h => ((inLeftCorridor_iff p _).mp (mem_leftLateralSet.mp h).2).2.2

/-- `o₅` and `o₂` are disjoint. -/
theorem disjoint_posBackSet_rightLateralSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (posBackSet p D O) (rightLateralSet p D O) :=
  disjoint_of_abs_lt_of_le (fun _ => dSafe_lt_abs_posBack)
    fun _ h => ((inRightCorridor_iff p _).mp (mem_rightLateralSet.mp h).2).2.2

/-- `o₄` and `o₁` are disjoint. -/
theorem disjoint_negFrontSet_leftLateralSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (negFrontSet p D O) (leftLateralSet p D O) :=
  disjoint_of_abs_lt_of_le (fun _ => dSafe_lt_abs_negFront)
    fun _ h => ((inLeftCorridor_iff p _).mp (mem_leftLateralSet.mp h).2).2.2

/-- `o₄` and `o₂` are disjoint. -/
theorem disjoint_negFrontSet_rightLateralSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (negFrontSet p D O) (rightLateralSet p D O) :=
  disjoint_of_abs_lt_of_le (fun _ => dSafe_lt_abs_negFront)
    fun _ h => ((inRightCorridor_iff p _).mp (mem_rightLateralSet.mp h).2).2.2

/-- `o₆` and `o₁` are disjoint. -/
theorem disjoint_negBackSet_leftLateralSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (negBackSet p D O) (leftLateralSet p D O) :=
  disjoint_of_abs_lt_of_le (fun _ => dSafe_lt_abs_negBack)
    fun _ h => ((inLeftCorridor_iff p _).mp (mem_leftLateralSet.mp h).2).2.2

/-- `o₆` and `o₂` are disjoint. -/
theorem disjoint_negBackSet_rightLateralSet (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (negBackSet p D O) (rightLateralSet p D O) :=
  disjoint_of_abs_lt_of_le (fun _ => dSafe_lt_abs_negBack)
    fun _ h => ((inRightCorridor_iff p _).mp (mem_rightLateralSet.mp h).2).2.2

private theorem shiftedBand_reflectXAxis [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {P : EuclideanSpace ℝ (Fin 2) → Prop} (hP : ∀ o, P (reflectXAxis o) ↔ P o)
    {dSafe dy₁ dy₂ : ℝ} (hdy : dy₁ = -dy₂) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) (o : EuclideanSpace ℝ (Fin 2)) :
    ((∃ o₀ ∈ O.image reflectXAxis, shiftPoint (longOffset dSafe D) dy₁ o₀ = o) ∧ P o) ↔
      ∃ x, ((∃ o₀ ∈ O, shiftPoint (longOffset dSafe D) dy₂ o₀ = x) ∧ P x) ∧
        reflectXAxis x = o := by
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hPo⟩
    rcases Finset.mem_image.mp hx with ⟨o₀, ho₀, rfl⟩
    refine ⟨shiftPoint (longOffset dSafe D) dy₂ o₀, ⟨⟨o₀, ho₀, rfl⟩, ?_⟩, ?_⟩
    · rw [← hP, reflectXAxis_shiftPoint, ← hdy]
      exact hPo
    · rw [reflectXAxis_shiftPoint, ← hdy]
  · rintro ⟨x, ⟨⟨o₀, ho₀, rfl⟩, hPx⟩, rfl⟩
    refine ⟨⟨reflectXAxis o₀, Finset.mem_image_of_mem _ ho₀, ?_⟩, ?_⟩
    · rw [hdy, ← reflectXAxis_shiftPoint]
    · rwa [hP]

/-- Reflecting the point cloud across the `x`-axis sends `o₄` onto `o₃` of the reflected cloud. -/
theorem posFrontSet_reflectXAxis [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    posFrontSet p D (O.image reflectXAxis) = (negFrontSet p D O).image reflectXAxis := by
  by_cases ho2 : (rightLateralSet p D O).Nonempty
  · have ho1' := (leftLateralSet_nonempty_reflectXAxis_iff p D O).mpr ho2
    ext o
    rw [mem_posFrontSet_iff ho1', Finset.mem_image]
    simpa [mem_negFrontSet_iff ho2] using
      shiftedBand_reflectXAxis (inFrontLateralBand_reflectXAxis_iff p)
        (posLatOffset_reflectXAxis p D O ho2) D O o
  · have hne1' : ¬ (leftLateralSet p D (O.image reflectXAxis)).Nonempty := by
      rwa [leftLateralSet_nonempty_reflectXAxis_iff]
    rw [posFrontSet_def, dite_eq_right hne1', negFrontSet_def, dite_eq_right ho2,
      Finset.image_empty]

/-- Reflecting the point cloud across the `x`-axis sends `o₆` onto `o₅` of the reflected cloud. -/
theorem posBackSet_reflectXAxis [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    posBackSet p D (O.image reflectXAxis) = (negBackSet p D O).image reflectXAxis := by
  by_cases ho2 : (rightLateralSet p D O).Nonempty
  · have ho1' := (leftLateralSet_nonempty_reflectXAxis_iff p D O).mpr ho2
    ext o
    rw [mem_posBackSet_iff ho1', Finset.mem_image]
    simpa [mem_negBackSet_iff ho2] using
      shiftedBand_reflectXAxis (inBackLateralBand_reflectXAxis_iff p)
        (posLatOffset_reflectXAxis p D O ho2) D O o
  · have hne1' : ¬ (leftLateralSet p D (O.image reflectXAxis)).Nonempty := by
      rwa [leftLateralSet_nonempty_reflectXAxis_iff]
    rw [posBackSet_def, dite_eq_right hne1', negBackSet_def, dite_eq_right ho2,
      Finset.image_empty]

private theorem involutive_image_reflectXAxis_eq [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {F G : Finset (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2))}
    (hFG : ∀ S, F (S.image reflectXAxis) = (G S).image reflectXAxis)
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    G (O.image reflectXAxis) = (F O).image reflectXAxis := by
  have himg : (O.image reflectXAxis).image reflectXAxis = O := by
    ext o; simp [reflectXAxis_reflectXAxis]
  have h := congr_arg (fun S => S.image reflectXAxis) (hFG (O.image reflectXAxis))
  rw [himg, Finset.image_image] at h
  have hcomp : (reflectXAxis : EuclideanSpace ℝ (Fin 2) → _) ∘ reflectXAxis = id :=
    funext reflectXAxis_reflectXAxis
  simpa [hcomp] using h.symm

/-- Reflecting the point cloud across the `x`-axis sends `o₃` onto `o₄` of the reflected cloud. -/
theorem negFrontSet_reflectXAxis [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    negFrontSet p D (O.image reflectXAxis) = (posFrontSet p D O).image reflectXAxis :=
  involutive_image_reflectXAxis_eq (posFrontSet_reflectXAxis p D) O

/-- Reflecting the point cloud across the `x`-axis sends `o₅` onto `o₆` of the reflected cloud. -/
theorem negBackSet_reflectXAxis [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    negBackSet p D (O.image reflectXAxis) = (posBackSet p D O).image reflectXAxis :=
  involutive_image_reflectXAxis_eq (posBackSet_reflectXAxis p D) O

end Papers.arxiv_2311_09780
