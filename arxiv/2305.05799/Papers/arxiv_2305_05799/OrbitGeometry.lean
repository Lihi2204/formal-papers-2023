module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Flynn, Vassilios A. Tsachouridis,
   Andreas Amann, "Seeing double with a multifunctional reservoir computer", arXiv:2305.05799,
   https://arxiv.org/abs/2305.05799. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Seeing Double Orbits, Overlap Criterion, and ISO Roundness Metrics

This module formalizes the planar geometry of the "seeing double" benchmark task from Flynn,
Tsachouridis, and Amann ("Seeing double with a multifunctional reservoir computer",
`arXiv:2305.05799`, under standard Lean axioms).

## Main declarations

- `centerVec`: Planar center `(x_cen, y_cen)` in `EuclideanSpace ℝ (Fin 2)`.
- `seeingDoubleInput`: Continuous-time driving trajectory `u(t) = (b_x cos t + x_cen,
  b_y sin t + y_cen)`.
- `seeingDoubleVelocity`: Time derivative `u'(t) = (-b_x sin t, b_y cos t)` along
  `seeingDoubleInput`, together with `signedAngularMomentum2D` showing opposite rotation
  orientations (`+25` vs `-25`) for `C_A` and `C_B`.
- `orbitC`, `orbitCA`, `orbitCB`, `orbitCBSameDir`: Continuous-time seeing-double orbits,
  their compactness/closedness, exact sphere/ellipse characterizations, and uniform
  discrete-time `τ`-sampling approximation.
- `orbitCA_inter_orbitCB_nonempty_iff` and `orbitCA_inter_orbitCBSameDir_nonempty_iff`:
  Exact overlap criterion `|x_cen| ≤ 5` (with explicit intersection points
  `interPointPos`, `interPointNeg` at `(0, ±√(25 - x_cen²))`).
- `cycleRoundness`, `relRoundness`, `roundnessThreshold`, `maxRelRoundness`: ISO roundness
  error metrics and bounds, including exact values on circles (`0`) and ellipses
  (`||b_x| - |b_y||`).

## Source correspondence (`MAIN_rev2_2.tex`)

- Section `sec:SD_Experiment` (Eq. (15)): `seeingDoubleInput`,
  `seeingDoubleTimeStep`, `orbitC`, `orbitCA`, `orbitCB`, and the overlap condition
  `(orbitCA xcen ∩ orbitCB xcen).Nonempty ↔ |xcen| ≤ 5`.
- Section `ssec:PredAnal`: `cycleRoundness`, `relRoundness`, `roundnessThreshold = 0.25`, and
  `maxRelRoundness`.
- Section `sssec:RotateSameDir`: `orbitCBSameDir` and `orbitCB_eq_orbitCBSameDir`.
- Appendix B.1 (Eqs. (B1)–(B3)):
  `antiperiodic_seeingDoubleInput_zero`, `seeingDoubleInput_add_pi_zero`,
  `seeingDoubleInput_neg_center_add_pi`, and `seeingDoubleInput_sameDir_ne_neg` (see
  formalization notes).

## Formalization notes

- Appendix B.1 (Eq. (B3) and surrounding text, `MAIN_rev2_2.tex` lines 970–974): For the
  same-direction shifted orbit `C_A^-` centered at `(-x_cen, 0)` with `b_x = b_y = 5`, the source
  states `u_{(C_A^-)}(t) = -u_{(C_A)}(t)` at the same time `t`. In fact
  `seeingDoubleInput bx by_ (-xcen) (-ycen) (t + Real.pi) = -seeingDoubleInput bx by_ xcen ycen t`,
  whereas at equal times `seeingDoubleInput_sameDir_ne_neg` shows
  `seeingDoubleInput bx by_ (-xcen) (-ycen) t ≠ -seeingDoubleInput bx by_ xcen ycen t` whenever
  `bx ≠ 0` and `by_ ≠ 0` (their sum lies on a circle of radius `2 |b_x|`, i.e., radius `10` for
  `b_x = b_y = 5`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_05799

/-! ### Planar centers and driving input trajectories -/

/-- Planar center vector `(xcen, ycen)` in `EuclideanSpace ℝ (Fin 2)`. -/
def centerVec (xcen ycen : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then xcen else ycen)

/-- Unfolding identity for `centerVec`. -/
theorem centerVec_def (xcen ycen : ℝ) :
    centerVec xcen ycen =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then xcen else ycen) := by
  rfl

/-- Coordinate evaluation of `centerVec` at index `i`. -/
theorem centerVec_apply (xcen ycen : ℝ) (i : Fin 2) :
    centerVec xcen ycen i = if i = 0 then xcen else ycen := by
  rfl

/-- First coordinate of `centerVec xcen ycen` equals `xcen`. -/
@[simp]
theorem centerVec_zero (xcen ycen : ℝ) : centerVec xcen ycen 0 = xcen := by
  rfl

/-- Second coordinate of `centerVec xcen ycen` equals `ycen`. -/
@[simp]
theorem centerVec_one (xcen ycen : ℝ) : centerVec xcen ycen 1 = ycen := by
  rfl

/-- The center vector at `(0, 0)` is the origin of `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem centerVec_zero_zero : centerVec 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Negating both center coordinates negates `centerVec`. -/
@[simp]
theorem centerVec_neg (xcen ycen : ℝ) :
    centerVec (-xcen) (-ycen) = -centerVec xcen ycen := by
  ext i
  fin_cases i <;> simp

/-- `centerVec` is injective in its `(xcen, ycen)` pair. -/
theorem centerVec_injective : Function.Injective (fun p : ℝ × ℝ ↦ centerVec p.1 p.2) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have h₀ : x₁ = x₂ := by simpa using congrArg (fun v ↦ v 0) h
  have h₁ : y₁ = y₂ := by simpa using congrArg (fun v ↦ v 1) h
  exact Prod.ext h₀ h₁

/-- Equality of two center vectors holds iff both coordinates agree. -/
theorem centerVec_inj {x₁ y₁ x₂ y₂ : ℝ} :
    centerVec x₁ y₁ = centerVec x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ Prod.ext_iff.mp (@centerVec_injective ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h),
    fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

/-- Squared Euclidean distance between two planar center vectors. -/
theorem dist_centerVec_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (centerVec x₁ y₁) (centerVec x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Euclidean distance between two planar center vectors. -/
theorem dist_centerVec (x₁ y₁ x₂ y₂ : ℝ) :
    dist (centerVec x₁ y₁) (centerVec x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_centerVec_sq]

/-- Euclidean distance between horizontal centers `(x₁, 0)` and `(x₂, 0)` equals `|x₁ - x₂|`. -/
theorem dist_centerVec_horiz (x₁ x₂ : ℝ) :
    dist (centerVec x₁ 0) (centerVec x₂ 0) = |x₁ - x₂| := by
  rw [dist_centerVec]
  simp [Real.sqrt_sq_eq_abs]

/-- Euclidean distance between symmetric horizontal centers `(xcen, 0)` and `(-xcen, 0)` equals
`2 * |xcen|`. -/
theorem dist_centerVec_neg_horiz (xcen : ℝ) :
    dist (centerVec xcen 0) (centerVec (-xcen) 0) = 2 * |xcen| := by
  rw [dist_centerVec_horiz]
  have h : xcen - -xcen = 2 * xcen := by ring
  rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Continuous-time driving input trajectory `t ↦ (bx * cos t + xcen, by_ * sin t + ycen)` in
`EuclideanSpace ℝ (Fin 2)`. -/
def seeingDoubleInput (bx by_ xcen ycen t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i ↦ if i = 0 then bx * Real.cos t + xcen else by_ * Real.sin t + ycen)

/-- Unfolding identity for `seeingDoubleInput`. -/
theorem seeingDoubleInput_def (bx by_ xcen ycen t : ℝ) :
    seeingDoubleInput bx by_ xcen ycen t =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i ↦ if i = 0 then bx * Real.cos t + xcen else by_ * Real.sin t + ycen) := by
  rfl

/-- Coordinate evaluation of `seeingDoubleInput` at index `i`. -/
theorem seeingDoubleInput_apply (bx by_ xcen ycen t : ℝ) (i : Fin 2) :
    seeingDoubleInput bx by_ xcen ycen t i =
      if i = 0 then bx * Real.cos t + xcen else by_ * Real.sin t + ycen := by
  rfl

/-- First coordinate of `seeingDoubleInput` equals `bx * Real.cos t + xcen`. -/
@[simp]
theorem seeingDoubleInput_zero (bx by_ xcen ycen t : ℝ) :
    seeingDoubleInput bx by_ xcen ycen t 0 = bx * Real.cos t + xcen := by
  rfl

/-- Second coordinate of `seeingDoubleInput` equals `by_ * Real.sin t + ycen`. -/
@[simp]
theorem seeingDoubleInput_one (bx by_ xcen ycen t : ℝ) :
    seeingDoubleInput bx by_ xcen ycen t 1 = by_ * Real.sin t + ycen := by
  rfl

/-- `seeingDoubleInput` splits into its centered oscillation plus `centerVec xcen ycen`. -/
theorem seeingDoubleInput_eq_add_centerVec (bx by_ xcen ycen t : ℝ) :
    seeingDoubleInput bx by_ xcen ycen t =
      seeingDoubleInput bx by_ 0 0 t + centerVec xcen ycen := by
  ext i
  fin_cases i <;> simp

/-- Subtracting `centerVec xcen ycen` from `seeingDoubleInput` shifts the orbit to the origin. -/
theorem seeingDoubleInput_sub_centerVec (bx by_ xcen ycen t : ℝ) :
    seeingDoubleInput bx by_ xcen ycen t - centerVec xcen ycen =
      seeingDoubleInput bx by_ 0 0 t := by
  rw [seeingDoubleInput_eq_add_centerVec, add_sub_cancel_right]

/-- Velocity vector `(-bx * sin t, by_ * cos t)` along `seeingDoubleInput`. -/
def seeingDoubleVelocity (bx by_ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i ↦ if i = 0 then -(bx * Real.sin t) else by_ * Real.cos t)

/-- Unfolding identity for `seeingDoubleVelocity`. -/
theorem seeingDoubleVelocity_def (bx by_ t : ℝ) :
    seeingDoubleVelocity bx by_ t =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i ↦ if i = 0 then -(bx * Real.sin t) else by_ * Real.cos t) := by
  rfl

/-- First coordinate of `seeingDoubleVelocity` equals `-(bx * Real.sin t)`. -/
@[simp]
theorem seeingDoubleVelocity_zero (bx by_ t : ℝ) :
    seeingDoubleVelocity bx by_ t 0 = -(bx * Real.sin t) := by
  rfl

/-- Second coordinate of `seeingDoubleVelocity` equals `by_ * Real.cos t`. -/
@[simp]
theorem seeingDoubleVelocity_one (bx by_ t : ℝ) :
    seeingDoubleVelocity bx by_ t 1 = by_ * Real.cos t := by
  rfl

/-- Time derivative of `seeingDoubleInput bx by_ xcen ycen` at `t` is `seeingDoubleVelocity`. -/
theorem hasDerivAt_seeingDoubleInput (bx by_ xcen ycen t : ℝ) :
    HasDerivAt (seeingDoubleInput bx by_ xcen ycen) (seeingDoubleVelocity bx by_ t) t := by
  let g : ℝ → Fin 2 → ℝ :=
    fun s i ↦ if i = 0 then bx * Real.cos s + xcen else by_ * Real.sin s + ycen
  let g' : Fin 2 → ℝ := fun i ↦ if i = 0 then -(bx * Real.sin t) else by_ * Real.cos t
  have hg : HasDerivAt g g' t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun s ↦ bx * Real.cos s + xcen) (-(bx * Real.sin t)) t
      simpa [mul_neg] using ((Real.hasDerivAt_cos t).const_mul bx).add_const xcen
    · change HasDerivAt (fun s ↦ by_ * Real.sin s + ycen) (by_ * Real.cos t) t
      simpa using ((Real.hasDerivAt_sin t).const_mul by_).add_const ycen
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t hg

/-- `seeingDoubleInput` is `ContDiff ℝ n` for every smoothness order `n`. -/
theorem contDiff_seeingDoubleInput (bx by_ xcen ycen : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (seeingDoubleInput bx by_ xcen ycen) := by
  let g : ℝ → Fin 2 → ℝ :=
    fun s i ↦ if i = 0 then bx * Real.cos s + xcen else by_ * Real.sin s + ycen
  have hg : ContDiff ℝ n g := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · change ContDiff ℝ n (fun s ↦ bx * Real.cos s + xcen)
      exact (contDiff_const.mul Real.contDiff_cos).add contDiff_const
    · change ContDiff ℝ n (fun s ↦ by_ * Real.sin s + ycen)
      exact (contDiff_const.mul Real.contDiff_sin).add contDiff_const
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp hg

/-- `seeingDoubleInput` is continuous in time. -/
theorem continuous_seeingDoubleInput (bx by_ xcen ycen : ℝ) :
    Continuous (seeingDoubleInput bx by_ xcen ycen) :=
  (contDiff_seeingDoubleInput bx by_ xcen ycen (n := 0)).continuous

/-- Integration and sampling time step `τ = 0.01` used to discretize `seeingDoubleInput`. -/
def seeingDoubleTimeStep : ℝ := 0.01

/-- Unfolding identity for `seeingDoubleTimeStep`. -/
theorem seeingDoubleTimeStep_def : seeingDoubleTimeStep = 0.01 := by
  rfl

/-- The sampling time step `seeingDoubleTimeStep` is strictly positive. -/
theorem seeingDoubleTimeStep_pos : 0 < seeingDoubleTimeStep := by
  norm_num [seeingDoubleTimeStep]

/-! ### Periodicity, half-period antiperiodicity, and rotational orientation -/

/-- `seeingDoubleInput` is periodic with period `2 * Real.pi`. -/
theorem periodic_seeingDoubleInput (bx by_ xcen ycen : ℝ) :
    Function.Periodic (seeingDoubleInput bx by_ xcen ycen) (2 * Real.pi) := by
  intro t
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- When centered at `(0, 0)`, `seeingDoubleInput` is antiperiodic with half-period `Real.pi`. -/
theorem antiperiodic_seeingDoubleInput_zero (bx by_ : ℝ) :
    Function.Antiperiodic (seeingDoubleInput bx by_ 0 0) Real.pi := by
  intro t
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Half-period shift identity at the origin: `u(t + π) = -u(t)`. -/
theorem seeingDoubleInput_add_pi_zero (bx by_ t : ℝ) :
    seeingDoubleInput bx by_ 0 0 (t + Real.pi) = -seeingDoubleInput bx by_ 0 0 t :=
  antiperiodic_seeingDoubleInput_zero bx by_ t

/-- Negating the center and shifting time by `π` negates `seeingDoubleInput`. -/
theorem seeingDoubleInput_neg_center_add_pi (bx by_ xcen ycen t : ℝ) :
    seeingDoubleInput bx by_ (-xcen) (-ycen) (t + Real.pi) =
      -seeingDoubleInput bx by_ xcen ycen t := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi] <;> ring

/-- Negating both amplitudes and both center coordinates negates `seeingDoubleInput`. -/
theorem seeingDoubleInput_neg_all (bx by_ xcen ycen t : ℝ) :
    seeingDoubleInput (-bx) (-by_) (-xcen) (-ycen) t =
      -seeingDoubleInput bx by_ xcen ycen t := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Reflecting the angle `t ↦ π - t` reverses the `x`-amplitude sign `bx`. -/
theorem seeingDoubleInput_neg_bx_pi_sub (bx by_ xcen ycen t : ℝ) :
    seeingDoubleInput (-bx) by_ xcen ycen (Real.pi - t) =
      seeingDoubleInput bx by_ xcen ycen t := by
  ext i
  fin_cases i <;> simp [Real.cos_pi_sub, Real.sin_pi_sub]

/-- At `xcen = ycen = 0`, the clockwise trajectory at `π - t` equals the counterclockwise
trajectory at `t`. -/
theorem seeingDoubleInput_CA_eq_CB_pi_sub_zero (t : ℝ) :
    seeingDoubleInput (-5) 5 0 0 (Real.pi - t) = seeingDoubleInput 5 5 0 0 t :=
  seeingDoubleInput_neg_bx_pi_sub 5 5 0 0 t

/-- Adding same-direction trajectories centered at `(-xcen, -ycen)` and `(xcen, ycen)` at the
same time `t` cancels the centers and doubles the amplitudes. -/
theorem seeingDoubleInput_add_neg_center_same_dir (bx by_ xcen ycen t : ℝ) :
    seeingDoubleInput bx by_ (-xcen) (-ycen) t + seeingDoubleInput bx by_ xcen ycen t =
      seeingDoubleInput (2 * bx) (2 * by_) 0 0 t := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Whenever `bx ≠ 0` and `by_ ≠ 0`, the same-direction trajectory centered at `(-xcen, -ycen)`
never equals `-seeingDoubleInput bx by_ xcen ycen t` at the same time `t`. -/
theorem seeingDoubleInput_sameDir_ne_neg {bx by_ : ℝ} (hx : bx ≠ 0) (hy : by_ ≠ 0)
    (xcen ycen t : ℝ) :
    seeingDoubleInput bx by_ (-xcen) (-ycen) t ≠ -seeingDoubleInput bx by_ xcen ycen t := by
  intro h
  have hsum :
      seeingDoubleInput bx by_ (-xcen) (-ycen) t + seeingDoubleInput bx by_ xcen ycen t = 0 :=
    eq_neg_iff_add_eq_zero.mp h
  rw [seeingDoubleInput_add_neg_center_same_dir] at hsum
  have h0 : 2 * bx * Real.cos t = 0 := by
    simpa using congrArg (fun v ↦ v 0) hsum
  have h1 : 2 * by_ * Real.sin t = 0 := by
    simpa using congrArg (fun v ↦ v 1) hsum
  have hcos : Real.cos t = 0 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero hx)
  have hsin : Real.sin t = 0 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hy)
  have hunit := Real.cos_sq_add_sin_sq t
  rw [hcos, hsin] at hunit
  norm_num at hunit

/-- Opposite-direction trajectories with the same center differ at time `t` iff
`bx * Real.cos t ≠ 0`. -/
theorem seeingDoubleInput_opp_dir_ne_iff (bx by_ xcen ycen t : ℝ) :
    seeingDoubleInput bx by_ xcen ycen t ≠ seeingDoubleInput (-bx) by_ xcen ycen t ↔
      bx * Real.cos t ≠ 0 := by
  constructor
  · intro hne hzero
    apply hne
    have h0 : seeingDoubleInput bx by_ xcen ycen t 0 =
        seeingDoubleInput (-bx) by_ xcen ycen t 0 := by
      simp only [seeingDoubleInput_zero, neg_mul]
      linarith
    ext i
    fin_cases i
    · simpa using h0
    · simp
  · intro hnz heq
    have h0 : bx * Real.cos t + xcen = -(bx * Real.cos t) + xcen := by
      simpa [neg_mul] using congrArg (fun v ↦ v 0) heq
    apply hnz
    linarith

/-- At `xcen = 0`, the points `seeingDoubleInput 5 5 0 0 t` and `seeingDoubleInput (-5) 5 0 0 t`
are distinct whenever `Real.cos t ≠ 0`. -/
theorem seeingDoubleInput_CA_ne_CB_zero {t : ℝ} (ht : Real.cos t ≠ 0) :
    seeingDoubleInput 5 5 0 0 t ≠ seeingDoubleInput (-5) 5 0 0 t :=
  (seeingDoubleInput_opp_dir_ne_iff 5 5 0 0 t).2 (mul_ne_zero (by norm_num) ht)

/-- Two-dimensional signed angular momentum `(p - c) × v` relative to a center `c`,
capturing rotation orientation (`> 0` counterclockwise, `< 0` clockwise). -/
def signedAngularMomentum2D (c p v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0 - c 0) * v 1 - (p 1 - c 1) * v 0

/-- Unfolding identity for `signedAngularMomentum2D`. -/
theorem signedAngularMomentum2D_def (c p v : EuclideanSpace ℝ (Fin 2)) :
    signedAngularMomentum2D c p v = (p 0 - c 0) * v 1 - (p 1 - c 1) * v 0 := by
  rfl

/-- Signed angular momentum of `seeingDoubleInput` around `centerVec xcen ycen` is identically
`bx * by_`. -/
@[simp]
theorem signedAngularMomentum2D_seeingDoubleInput (bx by_ xcen ycen t : ℝ) :
    signedAngularMomentum2D (centerVec xcen ycen) (seeingDoubleInput bx by_ xcen ycen t)
      (seeingDoubleVelocity bx by_ t) = bx * by_ := by
  rw [signedAngularMomentum2D_def]
  simp only [seeingDoubleInput_zero, centerVec_zero, seeingDoubleVelocity_one,
    seeingDoubleInput_one, centerVec_one, seeingDoubleVelocity_zero]
  have h :
      (bx * Real.cos t + xcen - xcen) * (by_ * Real.cos t) -
        (by_ * Real.sin t + ycen - ycen) * -(bx * Real.sin t) =
      bx * by_ * (Real.cos t ^ 2 + Real.sin t ^ 2) := by
    ring
  rw [h, Real.cos_sq_add_sin_sq, mul_one]

/-- The orbit `C_A` rotates counterclockwise (strictly positive signed angular momentum `25`). -/
theorem signedAngularMomentum2D_CA_pos (xcen t : ℝ) :
    0 < signedAngularMomentum2D (centerVec xcen 0) (seeingDoubleInput 5 5 xcen 0 t)
      (seeingDoubleVelocity 5 5 t) := by
  rw [signedAngularMomentum2D_seeingDoubleInput]
  norm_num

/-- The orbit `C_B` rotates clockwise (strictly negative signed angular momentum `-25`). -/
theorem signedAngularMomentum2D_CB_neg (xcen t : ℝ) :
    signedAngularMomentum2D (centerVec (-xcen) 0) (seeingDoubleInput (-5) 5 (-xcen) 0 t)
      (seeingDoubleVelocity (-5) 5 t) < 0 := by
  rw [signedAngularMomentum2D_seeingDoubleInput]
  norm_num

/-- The same-direction comparison orbit rotates counterclockwise (strictly positive signed
angular momentum `25`). -/
theorem signedAngularMomentum2D_CBSameDir_pos (xcen t : ℝ) :
    0 < signedAngularMomentum2D (centerVec (-xcen) 0) (seeingDoubleInput 5 5 (-xcen) 0 t)
      (seeingDoubleVelocity 5 5 t) := by
  rw [signedAngularMomentum2D_seeingDoubleInput]
  norm_num

/-- When `xcen = 0`, any collision `u_A(t₁) = u_B(t₂)` between the opposite-direction trajectories
has opposite velocity vectors `v_B(t₂) = -v_A(t₁)`. -/
theorem seeingDoubleVelocity_opp_of_eq_zero {t₁ t₂ : ℝ}
    (h : seeingDoubleInput 5 5 0 0 t₁ = seeingDoubleInput (-5) 5 0 0 t₂) :
    seeingDoubleVelocity (-5) 5 t₂ = -seeingDoubleVelocity 5 5 t₁ := by
  have h0 : 5 * Real.cos t₁ = -5 * Real.cos t₂ := by
    simpa using congrArg (fun v ↦ v 0) h
  have h1 : 5 * Real.sin t₁ = 5 * Real.sin t₂ := by
    simpa using congrArg (fun v ↦ v 1) h
  have hcos : Real.cos t₂ = -Real.cos t₁ := by linarith
  have hsin : Real.sin t₂ = Real.sin t₁ := by linarith
  ext i
  fin_cases i <;> simp [hcos, hsin]

/-- Sharp global Lipschitz bound `max |bx| |by_|` for `seeingDoubleInput`. -/
theorem dist_seeingDoubleInput_le (bx by_ xcen ycen t₁ t₂ : ℝ) :
    dist (seeingDoubleInput bx by_ xcen ycen t₁) (seeingDoubleInput bx by_ xcen ycen t₂) ≤
      max |bx| |by_| * |t₁ - t₂| := by
  have hm : 0 ≤ max |bx| |by_| := le_max_of_le_left (abs_nonneg bx)
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg hm (abs_nonneg (t₁ - t₂)))]
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [seeingDoubleInput_zero, seeingDoubleInput_one, Real.dist_eq, sq_abs]
  have hcos :
      (bx * Real.cos t₁ + xcen - (bx * Real.cos t₂ + xcen)) ^ 2 =
        bx ^ 2 * (Real.cos t₁ - Real.cos t₂) ^ 2 := by
    ring
  have hsin :
      (by_ * Real.sin t₁ + ycen - (by_ * Real.sin t₂ + ycen)) ^ 2 =
        by_ ^ 2 * (Real.sin t₁ - Real.sin t₂) ^ 2 := by
    ring
  rw [hcos, hsin]
  have hbx : bx ^ 2 ≤ max |bx| |by_| ^ 2 := by
    rw [← sq_abs bx]
    exact pow_le_pow_left₀ (abs_nonneg bx) (le_max_left _ _) 2
  have hby : by_ ^ 2 ≤ max |bx| |by_| ^ 2 := by
    rw [← sq_abs by_]
    exact pow_le_pow_left₀ (abs_nonneg by_) (le_max_right _ _) 2
  have htrig : (Real.cos t₁ - Real.cos t₂) ^ 2 + (Real.sin t₁ - Real.sin t₂) ^ 2 =
      4 * Real.sin ((t₁ - t₂) / 2) ^ 2 := by
    have hsub : Real.cos (t₁ - t₂) = 1 - 2 * Real.sin ((t₁ - t₂) / 2) ^ 2 := by
      have h2 := Real.cos_two_mul ((t₁ - t₂) / 2)
      have h1 := Real.cos_sq_add_sin_sq ((t₁ - t₂) / 2)
      have hmul : 2 * ((t₁ - t₂) / 2) = t₁ - t₂ := by ring
      rw [hmul] at h2
      linarith
    have hexpand :
        (Real.cos t₁ - Real.cos t₂) ^ 2 + (Real.sin t₁ - Real.sin t₂) ^ 2 =
          (Real.cos t₁ ^ 2 + Real.sin t₁ ^ 2) + (Real.cos t₂ ^ 2 + Real.sin t₂ ^ 2) -
            2 * (Real.cos t₁ * Real.cos t₂ + Real.sin t₁ * Real.sin t₂) := by
      ring
    rw [hexpand, Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, ← Real.cos_sub, hsub]
    ring
  have hsin_le : 4 * Real.sin ((t₁ - t₂) / 2) ^ 2 ≤ (t₁ - t₂) ^ 2 := by
    have habs : |Real.sin ((t₁ - t₂) / 2)| ≤ |(t₁ - t₂) / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin ((t₁ - t₂) / 2) ^ 2 ≤ ((t₁ - t₂) / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs ((t₁ - t₂) / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith
  have hsum :
      bx ^ 2 * (Real.cos t₁ - Real.cos t₂) ^ 2 + by_ ^ 2 * (Real.sin t₁ - Real.sin t₂) ^ 2 ≤
        max |bx| |by_| ^ 2 *
          ((Real.cos t₁ - Real.cos t₂) ^ 2 + (Real.sin t₁ - Real.sin t₂) ^ 2) := by
    nlinarith [sq_nonneg (Real.cos t₁ - Real.cos t₂), sq_nonneg (Real.sin t₁ - Real.sin t₂)]
  calc
    bx ^ 2 * (Real.cos t₁ - Real.cos t₂) ^ 2 + by_ ^ 2 * (Real.sin t₁ - Real.sin t₂) ^ 2
        ≤ max |bx| |by_| ^ 2 *
            ((Real.cos t₁ - Real.cos t₂) ^ 2 + (Real.sin t₁ - Real.sin t₂) ^ 2) := hsum
    _ = max |bx| |by_| ^ 2 * (4 * Real.sin ((t₁ - t₂) / 2) ^ 2) := by rw [htrig]
    _ ≤ max |bx| |by_| ^ 2 * (t₁ - t₂) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hsin_le (sq_nonneg _)
    _ = (max |bx| |by_| * |t₁ - t₂|) ^ 2 := by rw [mul_pow, sq_abs]

/-! ### Continuous-time orbits, compactness, geometric characterization, and sampling -/

/-- Continuous-time seeing-double orbit traced by `seeingDoubleInput bx by_ xcen ycen`. -/
def orbitC (bx by_ xcen ycen : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (seeingDoubleInput bx by_ xcen ycen)

/-- Target orbit `C_A` of radius `5` centered at `(xcen, 0)` rotating counterclockwise. -/
def orbitCA (xcen : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  orbitC 5 5 xcen 0

/-- Target orbit `C_B` of radius `5` centered at `(-xcen, 0)` rotating clockwise. -/
def orbitCB (xcen : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  orbitC (-5) 5 (-xcen) 0

/-- Same-direction comparison orbit `C_B` of radius `5` centered at `(-xcen, 0)` rotating
counterclockwise. -/
def orbitCBSameDir (xcen : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  orbitC 5 5 (-xcen) 0

/-- Unfolding identity for `orbitC`. -/
theorem orbitC_def (bx by_ xcen ycen : ℝ) :
    orbitC bx by_ xcen ycen = Set.range (seeingDoubleInput bx by_ xcen ycen) := by
  rfl

/-- Unfolding identity for `orbitCA`. -/
theorem orbitCA_def (xcen : ℝ) : orbitCA xcen = orbitC 5 5 xcen 0 := by
  rfl

/-- Unfolding identity for `orbitCB`. -/
theorem orbitCB_def (xcen : ℝ) : orbitCB xcen = orbitC (-5) 5 (-xcen) 0 := by
  rfl

/-- Unfolding identity for `orbitCBSameDir`. -/
theorem orbitCBSameDir_def (xcen : ℝ) : orbitCBSameDir xcen = orbitC 5 5 (-xcen) 0 := by
  rfl

/-- Membership characterization for `orbitC` as the range of `seeingDoubleInput`. -/
theorem mem_orbitC_iff (bx by_ xcen ycen : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ orbitC bx by_ xcen ycen ↔ ∃ t : ℝ, seeingDoubleInput bx by_ xcen ycen t = p := by
  exact Iff.rfl

/-- Every point `seeingDoubleInput bx by_ xcen ycen t` lies on `orbitC bx by_ xcen ycen`. -/
theorem seeingDoubleInput_mem_orbitC (bx by_ xcen ycen t : ℝ) :
    seeingDoubleInput bx by_ xcen ycen t ∈ orbitC bx by_ xcen ycen :=
  ⟨t, rfl⟩

/-- Every point of the counterclockwise trajectory `seeingDoubleInput 5 5 xcen 0` lies on
`orbitCA xcen`. -/
theorem seeingDoubleInput_mem_orbitCA (xcen t : ℝ) :
    seeingDoubleInput 5 5 xcen 0 t ∈ orbitCA xcen :=
  seeingDoubleInput_mem_orbitC 5 5 xcen 0 t

/-- Every point of the clockwise trajectory `seeingDoubleInput (-5) 5 (-xcen) 0` lies on
`orbitCB xcen`. -/
theorem seeingDoubleInput_mem_orbitCB (xcen t : ℝ) :
    seeingDoubleInput (-5) 5 (-xcen) 0 t ∈ orbitCB xcen :=
  seeingDoubleInput_mem_orbitC (-5) 5 (-xcen) 0 t

/-- Every point of the same-direction trajectory `seeingDoubleInput 5 5 (-xcen) 0` lies on
`orbitCBSameDir xcen`. -/
theorem seeingDoubleInput_mem_orbitCBSameDir (xcen t : ℝ) :
    seeingDoubleInput 5 5 (-xcen) 0 t ∈ orbitCBSameDir xcen :=
  seeingDoubleInput_mem_orbitC 5 5 (-xcen) 0 t

/-- Every orbit `orbitC bx by_ xcen ycen` is nonempty. -/
theorem orbitC_nonempty (bx by_ xcen ycen : ℝ) : (orbitC bx by_ xcen ycen).Nonempty :=
  Set.range_nonempty _

/-- `orbitCA xcen` is nonempty. -/
theorem orbitCA_nonempty (xcen : ℝ) : (orbitCA xcen).Nonempty :=
  orbitC_nonempty 5 5 xcen 0

/-- `orbitCB xcen` is nonempty. -/
theorem orbitCB_nonempty (xcen : ℝ) : (orbitCB xcen).Nonempty :=
  orbitC_nonempty (-5) 5 (-xcen) 0

/-- `orbitCBSameDir xcen` is nonempty. -/
theorem orbitCBSameDir_nonempty (xcen : ℝ) : (orbitCBSameDir xcen).Nonempty :=
  orbitC_nonempty 5 5 (-xcen) 0

/-- `orbitC` equals the image of `[0, 2π]` under `seeingDoubleInput`. -/
theorem orbitC_eq_image_Icc (bx by_ xcen ycen : ℝ) :
    orbitC bx by_ xcen ycen = seeingDoubleInput bx by_ xcen ycen '' Set.Icc 0 (2 * Real.pi) := by
  have himg := (periodic_seeingDoubleInput bx by_ xcen ycen).image_Icc Real.two_pi_pos 0
  simpa [zero_add, orbitC] using himg.symm

/-- Every orbit `orbitC bx by_ xcen ycen` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_orbitC (bx by_ xcen ycen : ℝ) : IsCompact (orbitC bx by_ xcen ycen) := by
  rw [orbitC_eq_image_Icc]
  exact isCompact_Icc.image (continuous_seeingDoubleInput bx by_ xcen ycen)

/-- Every orbit `orbitC bx by_ xcen ycen` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_orbitC (bx by_ xcen ycen : ℝ) : IsClosed (orbitC bx by_ xcen ycen) :=
  (isCompact_orbitC bx by_ xcen ycen).isClosed

/-- Every orbit `orbitC bx by_ xcen ycen` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_orbitC (bx by_ xcen ycen : ℝ) : Bornology.IsBounded (orbitC bx by_ xcen ycen) :=
  (isCompact_orbitC bx by_ xcen ycen).isBounded

private theorem exists_cos_sin_eq_of_sq_add_sq_eq_one {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    ∃ t : ℝ, Real.cos t = u ∧ Real.sin t = v := by
  have hu2 : u ^ 2 ≤ 1 := by linarith [sq_nonneg v]
  have hu_abs : |u| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_one]
    exact hu2
  have hu : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu_abs
  have hv2 : 1 - u ^ 2 = v ^ 2 := by linarith
  by_cases hv : 0 ≤ v
  · refine ⟨Real.arccos u, Real.cos_arccos hu.1 hu.2, ?_⟩
    rw [Real.sin_arccos, hv2, Real.sqrt_sq hv]
  · refine ⟨-Real.arccos u, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hu.1 hu.2]
    · rw [Real.sin_neg, Real.sin_arccos, hv2, ← neg_sq v,
        Real.sqrt_sq (neg_nonneg.mpr (le_of_not_ge hv)), neg_neg]

/-- Exact ellipse characterization of `orbitC bx by_ xcen ycen` when `bx ≠ 0` and `by_ ≠ 0`. -/
theorem mem_orbitC_iff_of_ne_zero {bx by_ : ℝ} (hx : bx ≠ 0) (hy : by_ ≠ 0)
    (xcen ycen : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ orbitC bx by_ xcen ycen ↔
      ((p 0 - xcen) / bx) ^ 2 + ((p 1 - ycen) / by_) ^ 2 = 1 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp only [seeingDoubleInput_zero, seeingDoubleInput_one]
    have hx' : (bx * Real.cos t + xcen - xcen) / bx = Real.cos t := by
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hx]
    have hy' : (by_ * Real.sin t + ycen - ycen) / by_ = Real.sin t := by
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hy]
    rw [hx', hy', Real.cos_sq_add_sin_sq]
  · intro hp
    obtain ⟨t, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hp
    refine ⟨t, ?_⟩
    have h0 : seeingDoubleInput bx by_ xcen ycen t 0 = p 0 := by
      rw [seeingDoubleInput_zero, hcos]
      field_simp
      ring
    have h1 : seeingDoubleInput bx by_ xcen ycen t 1 = p 1 := by
      rw [seeingDoubleInput_one, hsin]
      field_simp
      ring
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1

/-- Exact Euclidean sphere characterization of `orbitC` when `|bx| = |by_|`. -/
theorem mem_orbitC_iff_dist_eq_of_abs_eq {bx by_ : ℝ} (h : |bx| = |by_|)
    (xcen ycen : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ orbitC bx by_ xcen ycen ↔ dist p (centerVec xcen ycen) = |bx| := by
  have hsq : bx ^ 2 = by_ ^ 2 := by
    calc
      bx ^ 2 = |bx| ^ 2 := (sq_abs bx).symm
      _ = |by_| ^ 2 := by rw [h]
      _ = by_ ^ 2 := sq_abs by_
  by_cases h0 : bx = 0
  · have hy0 : by_ = 0 := by
      have : |by_| = 0 := by simpa [h0] using h.symm
      exact abs_eq_zero.mp this
    subst h0
    subst hy0
    simp only [abs_zero, dist_eq_zero]
    constructor
    · rintro ⟨t, rfl⟩
      ext i
      fin_cases i <;> simp
    · intro hp
      refine ⟨0, ?_⟩
      rw [hp]
      ext i
      fin_cases i <;> simp
  · have hy0 : by_ ≠ 0 := by
      intro hy
      have : |bx| = 0 := by simpa [hy] using h
      exact h0 (abs_eq_zero.mp this)
    rw [mem_orbitC_iff_of_ne_zero h0 hy0]
    rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg bx), EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [centerVec_zero, centerVec_one, Real.dist_eq, sq_abs]
    constructor
    · intro hp
      have hdiv : ((p 0 - xcen) ^ 2 + (p 1 - ycen) ^ 2) / bx ^ 2 = 1 := by
        calc
          ((p 0 - xcen) ^ 2 + (p 1 - ycen) ^ 2) / bx ^ 2
              = (p 0 - xcen) ^ 2 / bx ^ 2 + (p 1 - ycen) ^ 2 / by_ ^ 2 := by
                rw [hsq, add_div]
          _ = ((p 0 - xcen) / bx) ^ 2 + ((p 1 - ycen) / by_) ^ 2 := by
                rw [div_pow, div_pow]
          _ = 1 := hp
      exact (div_eq_one_iff_eq (pow_ne_zero 2 h0)).mp hdiv
    · intro hp
      calc
        ((p 0 - xcen) / bx) ^ 2 + ((p 1 - ycen) / by_) ^ 2
            = ((p 0 - xcen) ^ 2 + (p 1 - ycen) ^ 2) / bx ^ 2 := by
              rw [div_pow, div_pow, ← hsq, add_div]
        _ = bx ^ 2 / bx ^ 2 := by rw [hp]
        _ = 1 := div_self (pow_ne_zero 2 h0)

/-- When `|bx| = |by_|`, `orbitC bx by_ xcen ycen` equals the metric sphere of radius `|bx|`
centered at `centerVec xcen ycen`. -/
theorem orbitC_eq_sphere_of_abs_eq {bx by_ : ℝ} (h : |bx| = |by_|) (xcen ycen : ℝ) :
    orbitC bx by_ xcen ycen = Metric.sphere (centerVec xcen ycen) |bx| := by
  ext p
  exact mem_orbitC_iff_dist_eq_of_abs_eq h xcen ycen p

/-- `orbitCA xcen` is the circle of radius `5` centered at `(xcen, 0)`. -/
theorem orbitCA_eq_sphere (xcen : ℝ) :
    orbitCA xcen = Metric.sphere (centerVec xcen 0) 5 := by
  simpa [orbitCA] using orbitC_eq_sphere_of_abs_eq (by norm_num : |(5 : ℝ)| = |5|) xcen 0

/-- `orbitCB xcen` is the circle of radius `5` centered at `(-xcen, 0)`. -/
theorem orbitCB_eq_sphere (xcen : ℝ) :
    orbitCB xcen = Metric.sphere (centerVec (-xcen) 0) 5 := by
  simpa [orbitCB] using orbitC_eq_sphere_of_abs_eq (by norm_num : |(-5 : ℝ)| = |5|) (-xcen) 0

/-- `orbitCBSameDir xcen` is the circle of radius `5` centered at `(-xcen, 0)`. -/
theorem orbitCBSameDir_eq_sphere (xcen : ℝ) :
    orbitCBSameDir xcen = Metric.sphere (centerVec (-xcen) 0) 5 := by
  simpa [orbitCBSameDir] using
    orbitC_eq_sphere_of_abs_eq (by norm_num : |(5 : ℝ)| = |5|) (-xcen) 0

/-- Membership in `orbitCA xcen` holds iff `dist p (centerVec xcen 0) = 5`. -/
theorem mem_orbitCA_iff (xcen : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ orbitCA xcen ↔ dist p (centerVec xcen 0) = 5 := by
  rw [orbitCA_eq_sphere, Metric.mem_sphere]

/-- Membership in `orbitCB xcen` holds iff `dist p (centerVec (-xcen) 0) = 5`. -/
theorem mem_orbitCB_iff (xcen : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ orbitCB xcen ↔ dist p (centerVec (-xcen) 0) = 5 := by
  rw [orbitCB_eq_sphere, Metric.mem_sphere]

/-- Membership in `orbitCBSameDir xcen` holds iff `dist p (centerVec (-xcen) 0) = 5`. -/
theorem mem_orbitCBSameDir_iff (xcen : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ orbitCBSameDir xcen ↔ dist p (centerVec (-xcen) 0) = 5 := by
  rw [orbitCBSameDir_eq_sphere, Metric.mem_sphere]

/-- As subsets of `ℝ²`, `orbitCB xcen` and `orbitCBSameDir xcen` coincide. -/
theorem orbitCB_eq_orbitCBSameDir (xcen : ℝ) :
    orbitCB xcen = orbitCBSameDir xcen := by
  rw [orbitCB_eq_sphere, orbitCBSameDir_eq_sphere]

/-- At `xcen = 0`, `orbitCA 0` and `orbitCB 0` completely overlap as subsets of `ℝ²`. -/
theorem orbitCA_zero_eq_orbitCB_zero : orbitCA 0 = orbitCB 0 := by
  rw [orbitCA_eq_sphere, orbitCB_eq_sphere, neg_zero]

/-- At `xcen = 0`, `orbitCA 0` and `orbitCBSameDir 0` coincide. -/
theorem orbitCA_zero_eq_orbitCBSameDir_zero : orbitCA 0 = orbitCBSameDir 0 := by
  rw [orbitCA_zero_eq_orbitCB_zero, orbitCB_eq_orbitCBSameDir]

/-- Every discrete-time sample `seeingDoubleInput bx by_ xcen ycen (k * τ)` stays on
`orbitC bx by_ xcen ycen`. -/
theorem seeingDoubleInput_sample_mem_orbitC (bx by_ xcen ycen τ : ℝ) (k : ℕ) :
    seeingDoubleInput bx by_ xcen ycen ((k : ℝ) * τ) ∈ orbitC bx by_ xcen ycen :=
  seeingDoubleInput_mem_orbitC bx by_ xcen ycen ((k : ℝ) * τ)

/-- For any `τ > 0`, every point `p ∈ orbitC bx by_ xcen ycen` lies within distance
`max |bx| |by_| * τ` of some discrete-time sample `(k : ℝ) * τ` (`k : ℕ`). -/
theorem exists_nat_sample_dist_le (bx by_ xcen ycen : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ orbitC bx by_ xcen ycen) :
    ∃ k : ℕ,
      dist (seeingDoubleInput bx by_ xcen ycen ((k : ℝ) * τ)) p ≤
        max |bx| |by_| * τ := by
  rcases hp with ⟨t, rfl⟩
  obtain ⟨t', ht', heq⟩ :=
    (periodic_seeingDoubleInput bx by_ xcen ycen).exists_mem_Ico₀ Real.two_pi_pos t
  let k : ℕ := Nat.floor (t' / τ)
  refine ⟨k, ?_⟩
  have hk_le : (k : ℝ) * τ ≤ t' := by
    have := Nat.floor_le (div_nonneg ht'.1 hτ.le)
    exact (le_div_iff₀ hτ).mp this
  have hlt_k : t' < ((k : ℝ) + 1) * τ := by
    have := Nat.lt_floor_add_one (t' / τ)
    exact (div_lt_iff₀ hτ).mp (by simpa [k] using this)
  have hdiff_le : |(k : ℝ) * τ - t'| ≤ τ := by
    rw [abs_le]
    constructor <;> linarith
  calc
    dist (seeingDoubleInput bx by_ xcen ycen ((k : ℝ) * τ))
        (seeingDoubleInput bx by_ xcen ycen t)
        = dist (seeingDoubleInput bx by_ xcen ycen ((k : ℝ) * τ))
            (seeingDoubleInput bx by_ xcen ycen t') := by rw [heq]
    _ ≤ max |bx| |by_| * |(k : ℝ) * τ - t'| :=
        dist_seeingDoubleInput_le bx by_ xcen ycen ((k : ℝ) * τ) t'
    _ ≤ max |bx| |by_| * τ :=
        mul_le_mul_of_nonneg_left hdiff_le (le_max_of_le_left (abs_nonneg bx))

/-- As the sampling step `τ → 0⁺`, the `ℕ`-indexed discrete samples converge uniformly to the
continuous-time orbit `orbitC bx by_ xcen ycen`. -/
theorem discreteSample_orbitC_converges (bx by_ xcen ycen : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ τ, 0 < τ → τ < δ → ∀ p ∈ orbitC bx by_ xcen ycen,
      ∃ k : ℕ, dist (seeingDoubleInput bx by_ xcen ycen ((k : ℝ) * τ)) p < ε := by
  let M : ℝ := max |bx| |by_| + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun τ hτ_pos hτ_lt p hp ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_sample_dist_le bx by_ xcen ycen hτ_pos hp
  refine ⟨k, lt_of_le_of_lt hk ?_⟩
  have hle : max |bx| |by_| * τ < M * (ε / M) := by
    have h1 : max |bx| |by_| * τ ≤ M * τ :=
      mul_le_mul_of_nonneg_right (by linarith) hτ_pos.le
    have h2 : M * τ < M * (ε / M) := mul_lt_mul_of_pos_left hτ_lt hM
    exact lt_of_le_of_lt h1 h2
  simpa [M, mul_div_cancel₀ _ hM.ne'] using hle

/-! ### Exact overlap criteria and explicit intersection points -/

/-- Upper intersection point `(0, √(25 - xcen²))` of `orbitCA xcen` and `orbitCB xcen`
for `|xcen| ≤ 5`. -/
def interPointPos (xcen : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  centerVec 0 (Real.sqrt (25 - xcen ^ 2))

/-- Lower intersection point `(0, -√(25 - xcen²))` of `orbitCA xcen` and `orbitCB xcen`
for `|xcen| ≤ 5`. -/
def interPointNeg (xcen : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  centerVec 0 (-Real.sqrt (25 - xcen ^ 2))

/-- Unfolding identity for `interPointPos`. -/
theorem interPointPos_def (xcen : ℝ) :
    interPointPos xcen = centerVec 0 (Real.sqrt (25 - xcen ^ 2)) := by
  rfl

/-- Unfolding identity for `interPointNeg`. -/
theorem interPointNeg_def (xcen : ℝ) :
    interPointNeg xcen = centerVec 0 (-Real.sqrt (25 - xcen ^ 2)) := by
  rfl

/-- First coordinate of `interPointPos xcen` is `0`. -/
@[simp]
theorem interPointPos_zero (xcen : ℝ) : interPointPos xcen 0 = 0 := by
  rfl

/-- Second coordinate of `interPointPos xcen` is `Real.sqrt (25 - xcen ^ 2)`. -/
@[simp]
theorem interPointPos_one (xcen : ℝ) : interPointPos xcen 1 = Real.sqrt (25 - xcen ^ 2) := by
  rfl

/-- First coordinate of `interPointNeg xcen` is `0`. -/
@[simp]
theorem interPointNeg_zero (xcen : ℝ) : interPointNeg xcen 0 = 0 := by
  rfl

/-- Second coordinate of `interPointNeg xcen` is `-Real.sqrt (25 - xcen ^ 2)`. -/
@[simp]
theorem interPointNeg_one (xcen : ℝ) : interPointNeg xcen 1 = -Real.sqrt (25 - xcen ^ 2) := by
  rfl

private theorem sq_le_25_of_abs_le_5 {xcen : ℝ} (h : |xcen| ≤ 5) : xcen ^ 2 ≤ 25 := by
  have : xcen ^ 2 ≤ (5 : ℝ) ^ 2 := by
    rw [← sq_abs xcen]
    exact pow_le_pow_left₀ (abs_nonneg xcen) h 2
  linarith

/-- For `|xcen| ≤ 5`, `interPointPos xcen` lies in `orbitCA xcen ∩ orbitCB xcen`. -/
theorem interPointPos_mem_orbitCA_inter_orbitCB {xcen : ℝ} (h : |xcen| ≤ 5) :
    interPointPos xcen ∈ orbitCA xcen ∩ orbitCB xcen := by
  have h25 : 0 ≤ 25 - xcen ^ 2 := sub_nonneg.mpr (sq_le_25_of_abs_le_5 h)
  rw [Set.mem_inter_iff, orbitCA_eq_sphere, orbitCB_eq_sphere, Metric.mem_sphere,
    Metric.mem_sphere]
  have hdistA : dist (interPointPos xcen) (centerVec xcen 0) = 5 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 5), EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_two]
    simp only [interPointPos_zero, centerVec_zero, interPointPos_one, centerVec_one,
      Real.dist_eq, sq_abs, zero_sub, neg_sq, sub_zero, Real.sq_sqrt h25]
    ring
  have hdistB : dist (interPointPos xcen) (centerVec (-xcen) 0) = 5 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 5), EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_two]
    simp only [interPointPos_zero, centerVec_zero, interPointPos_one, centerVec_one,
      Real.dist_eq, sq_abs, zero_sub, neg_neg, sub_zero, Real.sq_sqrt h25]
    ring
  exact ⟨hdistA, hdistB⟩

/-- For `|xcen| ≤ 5`, `interPointNeg xcen` lies in `orbitCA xcen ∩ orbitCB xcen`. -/
theorem interPointNeg_mem_orbitCA_inter_orbitCB {xcen : ℝ} (h : |xcen| ≤ 5) :
    interPointNeg xcen ∈ orbitCA xcen ∩ orbitCB xcen := by
  have h25 : 0 ≤ 25 - xcen ^ 2 := sub_nonneg.mpr (sq_le_25_of_abs_le_5 h)
  rw [Set.mem_inter_iff, orbitCA_eq_sphere, orbitCB_eq_sphere, Metric.mem_sphere,
    Metric.mem_sphere]
  have hdistA : dist (interPointNeg xcen) (centerVec xcen 0) = 5 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 5), EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_two]
    simp only [interPointNeg_zero, centerVec_zero, interPointNeg_one, centerVec_one,
      Real.dist_eq, sq_abs, zero_sub, neg_sq, sub_zero, Real.sq_sqrt h25]
    ring
  have hdistB : dist (interPointNeg xcen) (centerVec (-xcen) 0) = 5 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 5), EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_two]
    simp only [interPointNeg_zero, centerVec_zero, interPointNeg_one, centerVec_one,
      Real.dist_eq, sq_abs, zero_sub, neg_neg, neg_sq, sub_zero, Real.sq_sqrt h25]
    ring
  exact ⟨hdistA, hdistB⟩

/-- The opposite-direction orbits `orbitCA xcen` and `orbitCB xcen` overlap iff `|xcen| ≤ 5`. -/
theorem orbitCA_inter_orbitCB_nonempty_iff (xcen : ℝ) :
    (orbitCA xcen ∩ orbitCB xcen).Nonempty ↔ |xcen| ≤ 5 := by
  constructor
  · rintro ⟨p, hpA, hpB⟩
    rw [orbitCA_eq_sphere, Metric.mem_sphere] at hpA
    rw [orbitCB_eq_sphere, Metric.mem_sphere] at hpB
    have htri := dist_triangle (centerVec xcen 0) p (centerVec (-xcen) 0)
    rw [dist_comm (centerVec xcen 0) p, hpA, hpB, dist_centerVec_neg_horiz] at htri
    linarith
  · intro h
    exact ⟨interPointPos xcen, interPointPos_mem_orbitCA_inter_orbitCB h⟩

/-- The opposite-direction orbits `orbitCA xcen` and `orbitCB xcen` are disjoint iff
`5 < |xcen|`. -/
theorem orbitCA_inter_orbitCB_eq_empty_iff (xcen : ℝ) :
    orbitCA xcen ∩ orbitCB xcen = ∅ ↔ 5 < |xcen| := by
  rw [← Set.not_nonempty_iff_eq_empty, orbitCA_inter_orbitCB_nonempty_iff, not_le]

/-- The same-direction orbits `orbitCA xcen` and `orbitCBSameDir xcen` overlap iff
`|xcen| ≤ 5`. -/
theorem orbitCA_inter_orbitCBSameDir_nonempty_iff (xcen : ℝ) :
    (orbitCA xcen ∩ orbitCBSameDir xcen).Nonempty ↔ |xcen| ≤ 5 := by
  rw [← orbitCB_eq_orbitCBSameDir]
  exact orbitCA_inter_orbitCB_nonempty_iff xcen

/-- The same-direction orbits `orbitCA xcen` and `orbitCBSameDir xcen` are disjoint iff
`5 < |xcen|`. -/
theorem orbitCA_inter_orbitCBSameDir_eq_empty_iff (xcen : ℝ) :
    orbitCA xcen ∩ orbitCBSameDir xcen = ∅ ↔ 5 < |xcen| := by
  rw [← orbitCB_eq_orbitCBSameDir]
  exact orbitCA_inter_orbitCB_eq_empty_iff xcen

/-- For `xcen ≠ 0` and `|xcen| ≤ 5`, the intersection `orbitCA xcen ∩ orbitCB xcen` consists
precisely of `{interPointPos xcen, interPointNeg xcen}`. -/
theorem orbitCA_inter_orbitCB_eq_pair {xcen : ℝ} (hne : xcen ≠ 0) (hle : |xcen| ≤ 5) :
    orbitCA xcen ∩ orbitCB xcen = {interPointPos xcen, interPointNeg xcen} := by
  apply Set.Subset.antisymm
  · intro p ⟨hpA, hpB⟩
    rw [orbitCA_eq_sphere, Metric.mem_sphere,
      ← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 5),
      EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at hpA
    rw [orbitCB_eq_sphere, Metric.mem_sphere,
      ← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 5),
      EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at hpB
    simp only [centerVec_zero, centerVec_one, Real.dist_eq, sq_abs, sub_zero] at hpA hpB
    have hp0_eq : (p 0 - xcen) ^ 2 = (p 0 + xcen) ^ 2 := by
      have h1 : (p 0 - xcen) ^ 2 + p 1 ^ 2 = 25 := by linarith
      have h2 : (p 0 + xcen) ^ 2 + p 1 ^ 2 = 25 := by linarith
      linarith
    have hp0 : p 0 = 0 := by
      have hmul : 4 * xcen * p 0 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hne)
    have hp1sq : p 1 ^ 2 = 25 - xcen ^ 2 := by
      rw [hp0] at hpA
      linarith
    have hp1_abs : |p 1| = Real.sqrt (25 - xcen ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, hp1sq]
    rcases abs_eq (Real.sqrt_nonneg (25 - xcen ^ 2)) |>.mp hp1_abs with hpos | hneg
    · left
      ext i
      fin_cases i <;> simp [hp0, hpos]
    · right
      ext i
      fin_cases i <;> simp [hp0, hneg]
  · intro p hp
    rcases hp with rfl | rfl
    · exact interPointPos_mem_orbitCA_inter_orbitCB hle
    · exact interPointNeg_mem_orbitCA_inter_orbitCB hle

/-- Benchmark disjoint case `xcen = -5.5`: `orbitCA (-5.5)` and `orbitCB (-5.5)` are
disjoint. -/
theorem orbitCA_inter_orbitCB_neg_5_5_eq_empty :
    orbitCA (-5.5) ∩ orbitCB (-5.5) = ∅ := by
  rw [orbitCA_inter_orbitCB_eq_empty_iff]
  norm_num

/-- Benchmark overlapping case `xcen = -3`: `(0, 4)` lies in `orbitCA (-3) ∩ orbitCB (-3)`. -/
theorem interPointPos_neg_three_mem :
    centerVec 0 4 ∈ orbitCA (-3) ∩ orbitCB (-3) := by
  have h := interPointPos_mem_orbitCA_inter_orbitCB (xcen := -3) (by norm_num)
  have hsqrt : Real.sqrt (25 - (-3 : ℝ) ^ 2) = 4 := by
    have h16 : (25 : ℝ) - (-3) ^ 2 = 4 ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num)]
  have heq : interPointPos (-3) = centerVec 0 4 := by
    have h1 : interPointPos (-3) 1 = centerVec 0 4 1 := by
      simpa [interPointPos_one, centerVec_one] using hsqrt
    ext i
    fin_cases i
    · simp
    · simpa using h1
  rwa [heq] at h

/-- Benchmark overlapping case `xcen = -3`: `(0, -4)` lies in `orbitCA (-3) ∩ orbitCB (-3)`. -/
theorem interPointNeg_neg_three_mem :
    centerVec 0 (-4) ∈ orbitCA (-3) ∩ orbitCB (-3) := by
  have h := interPointNeg_mem_orbitCA_inter_orbitCB (xcen := -3) (by norm_num)
  have hsqrt : Real.sqrt (25 - (-3 : ℝ) ^ 2) = 4 := by
    have h16 : (25 : ℝ) - (-3) ^ 2 = 4 ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num)]
  have heq : interPointNeg (-3) = centerVec 0 (-4) := by
    have h1 : interPointNeg (-3) 1 = centerVec 0 (-4) 1 := by
      have hneg : -Real.sqrt (25 - (-3 : ℝ) ^ 2) = -4 := by rw [hsqrt]
      simpa [interPointNeg_one, centerVec_one] using hneg
    ext i
    fin_cases i
    · simp
    · simpa using h1
  rwa [heq] at h

/-! ### ISO roundness error metrics -/

/-- ISO cycle roundness error `δ(S) = sup_{p ∈ S} dist p c - inf_{p ∈ S} dist p c` relative to
center `c`. -/
def cycleRoundness (c : EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sSup ((fun p ↦ dist p c) '' S) - sInf ((fun p ↦ dist p c) '' S)

/-- Relative roundness error `δ_rel(S) = δ(S) / b` with respect to target radius `b`. -/
def relRoundness (b : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  cycleRoundness c S / b

/-- Empirical relative roundness threshold `δ_rel^+ = 0.25`. -/
def roundnessThreshold : ℝ := 0.25

/-- Maximum relative roundness `δ_rel^max = max (δ_rel(S_A)) (δ_rel(S_B))` across two orbits. -/
def maxRelRoundness (b : ℝ)
    (cA : EuclideanSpace ℝ (Fin 2)) (S_A : Set (EuclideanSpace ℝ (Fin 2)))
    (cB : EuclideanSpace ℝ (Fin 2)) (S_B : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  max (relRoundness b cA S_A) (relRoundness b cB S_B)

/-- Unfolding identity for `cycleRoundness`. -/
theorem cycleRoundness_def (c : EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    cycleRoundness c S = sSup ((fun p ↦ dist p c) '' S) - sInf ((fun p ↦ dist p c) '' S) := by
  rfl

/-- Unfolding identity for `relRoundness`. -/
theorem relRoundness_def (b : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    relRoundness b c S = cycleRoundness c S / b := by
  rfl

/-- Unfolding identity for `roundnessThreshold`. -/
theorem roundnessThreshold_def : roundnessThreshold = 0.25 := by
  rfl

/-- The empirical roundness threshold `roundnessThreshold` is strictly positive. -/
theorem roundnessThreshold_pos : 0 < roundnessThreshold := by
  norm_num [roundnessThreshold]

/-- Unfolding identity for `maxRelRoundness`. -/
theorem maxRelRoundness_def (b : ℝ)
    (cA : EuclideanSpace ℝ (Fin 2)) (S_A : Set (EuclideanSpace ℝ (Fin 2)))
    (cB : EuclideanSpace ℝ (Fin 2)) (S_B : Set (EuclideanSpace ℝ (Fin 2))) :
    maxRelRoundness b cA S_A cB S_B = max (relRoundness b cA S_A) (relRoundness b cB S_B) := by
  rfl

private theorem bddBelow_dist_image (c : EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    BddBelow ((fun p ↦ dist p c) '' S) :=
  ⟨0, fun _ ⟨_, _, hp⟩ ↦ hp ▸ dist_nonneg⟩

private theorem bddAbove_dist_image_of_isBounded (c : EuclideanSpace ℝ (Fin 2))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hbdd : Bornology.IsBounded S) :
    BddAbove ((fun p ↦ dist p c) '' S) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall c
  refine ⟨R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact Metric.mem_closedBall.mp (hR hp)

private theorem csInf_dist_image_le {c p : EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hp : p ∈ S) :
    sInf ((fun q ↦ dist q c) '' S) ≤ dist p c :=
  csInf_le (bddBelow_dist_image c S) ⟨p, hp, rfl⟩

private theorem le_csSup_dist_image {c p : EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hbdd : Bornology.IsBounded S) (hp : p ∈ S) :
    dist p c ≤ sSup ((fun q ↦ dist q c) '' S) :=
  le_csSup (bddAbove_dist_image_of_isBounded c hbdd) ⟨p, hp, rfl⟩

/-- `cycleRoundness c S` is nonnegative whenever `S` is nonempty and bounded. -/
theorem cycleRoundness_nonneg (c : EuclideanSpace ℝ (Fin 2))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) (hbdd : Bornology.IsBounded S) :
    0 ≤ cycleRoundness c S := by
  obtain ⟨p, hp⟩ := hS
  have h1 := csInf_dist_image_le (c := c) hp
  have h2 := le_csSup_dist_image (c := c) hbdd hp
  rw [cycleRoundness_def]
  linarith

/-- `relRoundness b c S` is nonnegative for `0 < b`, nonempty `S`, and bounded `S`. -/
theorem relRoundness_nonneg {b : ℝ} (hb : 0 < b) (c : EuclideanSpace ℝ (Fin 2))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) (hbdd : Bornology.IsBounded S) :
    0 ≤ relRoundness b c S :=
  div_nonneg (cycleRoundness_nonneg c hS hbdd) hb.le

/-- `maxRelRoundness b cA S_A cB S_B` is nonnegative for `0 < b`, nonempty `S_A`, and
bounded `S_A`. -/
theorem maxRelRoundness_nonneg {b : ℝ} (hb : 0 < b)
    (cA : EuclideanSpace ℝ (Fin 2)) {S_A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : S_A.Nonempty) (hbddA : Bornology.IsBounded S_A)
    (cB : EuclideanSpace ℝ (Fin 2)) (S_B : Set (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ maxRelRoundness b cA S_A cB S_B :=
  le_max_of_le_left (relRoundness_nonneg hb cA hA hbddA)

/-- Any two points in a bounded set `S` have radial distances from `c` differing by at most
`cycleRoundness c S`. -/
theorem abs_dist_sub_dist_le_cycleRoundness {c p q : EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hbdd : Bornology.IsBounded S)
    (hp : p ∈ S) (hq : q ∈ S) :
    |dist p c - dist q c| ≤ cycleRoundness c S := by
  have hp_lo := csInf_dist_image_le (c := c) hp
  have hp_hi := le_csSup_dist_image (c := c) hbdd hp
  have hq_lo := csInf_dist_image_le (c := c) hq
  have hq_hi := le_csSup_dist_image (c := c) hbdd hq
  rw [cycleRoundness_def, abs_le]
  constructor <;> linarith

/-- If every point of a nonempty set `S` stays within `ε` of radius `r` from `c`, then
`cycleRoundness c S ≤ 2 * ε`. -/
theorem cycleRoundness_le_of_forall_abs_dist_sub_le {c : EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) {r ε : ℝ}
    (h : ∀ p ∈ S, |dist p c - r| ≤ ε) :
    cycleRoundness c S ≤ 2 * ε := by
  have himg : ((fun p ↦ dist p c) '' S).Nonempty := hS.image _
  have hsup : sSup ((fun p ↦ dist p c) '' S) ≤ r + ε := by
    refine csSup_le himg ?_
    rintro _ ⟨p, hp, rfl⟩
    have := (abs_le.mp (h p hp)).2
    linarith
  have hinf : r - ε ≤ sInf ((fun p ↦ dist p c) '' S) := by
    refine le_csInf himg ?_
    rintro _ ⟨p, hp, rfl⟩
    have := (abs_le.mp (h p hp)).1
    linarith
  rw [cycleRoundness_def]
  linarith

/-- If every point of a nonempty set `S` stays within `ε` of radius `r` from `c`, then
`relRoundness b c S ≤ 2 * ε / b` for any `0 < b`. -/
theorem relRoundness_le_of_forall_abs_dist_sub_le {b : ℝ} (hb : 0 < b)
    {c : EuclideanSpace ℝ (Fin 2)} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) {r ε : ℝ} (h : ∀ p ∈ S, |dist p c - r| ≤ ε) :
    relRoundness b c S ≤ 2 * ε / b :=
  div_le_div_of_nonneg_right (cycleRoundness_le_of_forall_abs_dist_sub_le hS h) hb.le

/-- Any nonempty subset of a sphere centered at `c` has zero `cycleRoundness` around `c`. -/
theorem cycleRoundness_eq_zero_of_subset_sphere {c : EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) {r : ℝ}
    (h : S ⊆ Metric.sphere c r) :
    cycleRoundness c S = 0 := by
  have hbdd : Bornology.IsBounded S := Metric.isBounded_sphere.subset h
  have h0 : cycleRoundness c S ≤ 0 := by
    simpa using cycleRoundness_le_of_forall_abs_dist_sub_le hS
      (r := r) (ε := 0) fun p hp ↦ by simp [Metric.mem_sphere.mp (h hp)]
  exact le_antisymm h0 (cycleRoundness_nonneg c hS hbdd)

/-- A nonempty bounded set `S` has zero `cycleRoundness` around `c` iff all points of `S` lie at
a common constant distance from `c`. -/
theorem cycleRoundness_eq_zero_iff (c : EuclideanSpace ℝ (Fin 2))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) (hbdd : Bornology.IsBounded S) :
    cycleRoundness c S = 0 ↔ ∃ r : ℝ, ∀ p ∈ S, dist p c = r := by
  constructor
  · intro hzero
    refine ⟨sInf ((fun q ↦ dist q c) '' S), fun p hp ↦ ?_⟩
    have hlo := csInf_dist_image_le (c := c) hp
    have hhi := le_csSup_dist_image (c := c) hbdd hp
    rw [cycleRoundness_def, sub_eq_zero] at hzero
    linarith
  · rintro ⟨r, hr⟩
    exact cycleRoundness_eq_zero_of_subset_sphere hS fun p hp ↦ Metric.mem_sphere.mpr (hr p hp)

/-- Any singleton `{p}` has zero `cycleRoundness` around every center `c`. -/
@[simp]
theorem cycleRoundness_singleton (c p : EuclideanSpace ℝ (Fin 2)) :
    cycleRoundness c {p} = 0 := by
  rw [cycleRoundness_def]
  simp

/-- Monotonicity of `cycleRoundness` with respect to inclusion for nonempty sets inside a bounded
superset. -/
theorem cycleRoundness_mono (c : EuclideanSpace ℝ (Fin 2))
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} (hsub : S₁ ⊆ S₂)
    (h₁ : S₁.Nonempty) (hbdd₂ : Bornology.IsBounded S₂) :
    cycleRoundness c S₁ ≤ cycleRoundness c S₂ := by
  have himg₁ : ((fun p ↦ dist p c) '' S₁).Nonempty := h₁.image _
  have hsup : sSup ((fun p ↦ dist p c) '' S₁) ≤ sSup ((fun p ↦ dist p c) '' S₂) :=
    csSup_le_csSup (bddAbove_dist_image_of_isBounded c hbdd₂) himg₁ (Set.image_mono hsub)
  have hinf : sInf ((fun p ↦ dist p c) '' S₂) ≤ sInf ((fun p ↦ dist p c) '' S₁) :=
    csInf_le_csInf (bddBelow_dist_image c S₂) himg₁ (Set.image_mono hsub)
  rw [cycleRoundness_def, cycleRoundness_def]
  linarith

/-- Exact `cycleRoundness` of any continuous-time orbit `orbitC bx by_ xcen ycen` around its
center `centerVec xcen ycen` equals `| |bx| - |by_| |`. -/
theorem cycleRoundness_orbitC_eq (bx by_ xcen ycen : ℝ) :
    cycleRoundness (centerVec xcen ycen) (orbitC bx by_ xcen ycen) = |(|bx| - |by_|)| := by
  let c := centerVec xcen ycen
  let m := min |bx| |by_|
  let M := max |bx| |by_|
  have hm0 : 0 ≤ m := le_min (abs_nonneg bx) (abs_nonneg by_)
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg bx)
  have hbounds : ∀ p ∈ orbitC bx by_ xcen ycen, m ≤ dist p c ∧ dist p c ≤ M := by
    rintro _ ⟨t, rfl⟩
    have hsq :
        dist (seeingDoubleInput bx by_ xcen ycen t) c ^ 2 =
          |bx| ^ 2 * Real.cos t ^ 2 + |by_| ^ 2 * Real.sin t ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp [c, mul_pow, sq_abs]
    have hm_sq : m ^ 2 ≤ dist (seeingDoubleInput bx by_ xcen ycen t) c ^ 2 := by
      have hm1 : m ^ 2 ≤ |bx| ^ 2 := pow_le_pow_left₀ hm0 (min_le_left _ _) 2
      have hm2 : m ^ 2 ≤ |by_| ^ 2 := pow_le_pow_left₀ hm0 (min_le_right _ _) 2
      have hlin :
          m ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) ≤
            |bx| ^ 2 * Real.cos t ^ 2 + |by_| ^ 2 * Real.sin t ^ 2 := by
        nlinarith [sq_nonneg (Real.cos t), sq_nonneg (Real.sin t)]
      rw [Real.cos_sq_add_sin_sq, mul_one, ← hsq] at hlin
      exact hlin
    have hM_sq : dist (seeingDoubleInput bx by_ xcen ycen t) c ^ 2 ≤ M ^ 2 := by
      have hM1 : |bx| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg bx) (le_max_left _ _) 2
      have hM2 : |by_| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg by_) (le_max_right _ _) 2
      have hlin :
          |bx| ^ 2 * Real.cos t ^ 2 + |by_| ^ 2 * Real.sin t ^ 2 ≤
            M ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by
        nlinarith [sq_nonneg (Real.cos t), sq_nonneg (Real.sin t)]
      rw [Real.cos_sq_add_sin_sq, mul_one, ← hsq] at hlin
      exact hlin
    exact ⟨(sq_le_sq₀ hm0 dist_nonneg).mp hm_sq, (sq_le_sq₀ dist_nonneg hM0).mp hM_sq⟩
  have hdx : dist (seeingDoubleInput bx by_ xcen ycen 0) c = |bx| := by
    rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg bx), EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [c, sq_abs]
  have hdy : dist (seeingDoubleInput bx by_ xcen ycen (Real.pi / 2)) c = |by_| := by
    rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg by_), EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [c, sq_abs]
  have hbdd := isBounded_orbitC bx by_ xcen ycen
  have himg : ((fun p ↦ dist p c) '' orbitC bx by_ xcen ycen).Nonempty :=
    (orbitC_nonempty bx by_ xcen ycen).image _
  have hsup_eq : sSup ((fun p ↦ dist p c) '' orbitC bx by_ xcen ycen) = M := by
    apply le_antisymm
    · refine csSup_le himg ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (hbounds p hp).2
    · have hx_le := hdx ▸ le_csSup_dist_image (c := c) hbdd
        (seeingDoubleInput_mem_orbitC bx by_ xcen ycen 0)
      have hy_le := hdy ▸ le_csSup_dist_image (c := c) hbdd
        (seeingDoubleInput_mem_orbitC bx by_ xcen ycen (Real.pi / 2))
      exact max_le hx_le hy_le
  have hinf_eq : sInf ((fun p ↦ dist p c) '' orbitC bx by_ xcen ycen) = m := by
    apply le_antisymm
    · have le_x := hdx ▸ csInf_dist_image_le (c := c)
        (seeingDoubleInput_mem_orbitC bx by_ xcen ycen 0)
      have le_y := hdy ▸ csInf_dist_image_le (c := c)
        (seeingDoubleInput_mem_orbitC bx by_ xcen ycen (Real.pi / 2))
      exact le_min le_x le_y
    · refine le_csInf himg ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (hbounds p hp).1
  rw [cycleRoundness_def, hsup_eq, hinf_eq]
  rcases le_total |bx| |by_| with h | h
  · simp only [M, m, max_eq_right h, min_eq_left h]
    rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · simp only [M, m, max_eq_left h, min_eq_right h]
    rw [abs_of_nonneg (sub_nonneg.mpr h)]

/-- Circular orbits with `|bx| = |by_|` have zero `cycleRoundness` around their center. -/
theorem cycleRoundness_orbitC_eq_zero {bx by_ : ℝ} (h : |bx| = |by_|) (xcen ycen : ℝ) :
    cycleRoundness (centerVec xcen ycen) (orbitC bx by_ xcen ycen) = 0 := by
  rw [cycleRoundness_orbitC_eq, h, sub_self, abs_zero]

/-- Circular orbits with `|bx| = |by_|` and reference radius `0 < b` have zero `relRoundness`
around their center. -/
theorem relRoundness_orbitC_eq_zero {bx by_ : ℝ} (h : |bx| = |by_|) {b : ℝ} (hb : 0 < b)
    (xcen ycen : ℝ) :
    relRoundness b (centerVec xcen ycen) (orbitC bx by_ xcen ycen) = 0 := by
  rw [relRoundness_def, div_eq_iff hb.ne', zero_mul, cycleRoundness_orbitC_eq_zero h]

/-- Circular orbits with `|bx| = |by_|` and reference radius `0 < b` satisfy
`relRoundness < roundnessThreshold`. -/
theorem relRoundness_orbitC_lt_threshold {bx by_ : ℝ} (h : |bx| = |by_|) {b : ℝ} (hb : 0 < b)
    (xcen ycen : ℝ) :
    relRoundness b (centerVec xcen ycen) (orbitC bx by_ xcen ycen) < roundnessThreshold := by
  rw [relRoundness_orbitC_eq_zero h hb]
  exact roundnessThreshold_pos

/-- Exact `orbitCA xcen` has zero `cycleRoundness` around `centerVec xcen 0`. -/
theorem cycleRoundness_orbitCA_eq_zero (xcen : ℝ) :
    cycleRoundness (centerVec xcen 0) (orbitCA xcen) = 0 :=
  cycleRoundness_orbitC_eq_zero (by norm_num) xcen 0

/-- Exact `orbitCB xcen` has zero `cycleRoundness` around `centerVec (-xcen) 0`. -/
theorem cycleRoundness_orbitCB_eq_zero (xcen : ℝ) :
    cycleRoundness (centerVec (-xcen) 0) (orbitCB xcen) = 0 :=
  cycleRoundness_orbitC_eq_zero (by norm_num) (-xcen) 0

/-- For `0 < b`, the pair `(orbitCA xcen, orbitCB xcen)` has zero `maxRelRoundness`. -/
theorem maxRelRoundness_orbitCA_orbitCB_eq_zero {b : ℝ} (hb : 0 < b) (xcen : ℝ) :
    maxRelRoundness b (centerVec xcen 0) (orbitCA xcen) (centerVec (-xcen) 0) (orbitCB xcen) =
      0 := by
  rw [maxRelRoundness_def, orbitCA_def, orbitCB_def,
    relRoundness_orbitC_eq_zero (by norm_num) hb,
    relRoundness_orbitC_eq_zero (by norm_num) hb, max_self]

/-- For `0 < b`, the pair `(orbitCA xcen, orbitCB xcen)` satisfies
`maxRelRoundness < roundnessThreshold`. -/
theorem maxRelRoundness_orbitCA_orbitCB_lt_threshold {b : ℝ} (hb : 0 < b) (xcen : ℝ) :
    maxRelRoundness b (centerVec xcen 0) (orbitCA xcen) (centerVec (-xcen) 0) (orbitCB xcen) <
      roundnessThreshold := by
  rw [maxRelRoundness_orbitCA_orbitCB_eq_zero hb]
  exact roundnessThreshold_pos

/-- For `0 < b`, `relRoundness b c S < roundnessThreshold` iff `cycleRoundness c S < 0.25 * b`. -/
theorem relRoundness_lt_threshold_iff {b : ℝ} (hb : 0 < b) (c : EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    relRoundness b c S < roundnessThreshold ↔ cycleRoundness c S < 0.25 * b := by
  rw [relRoundness_def, roundnessThreshold_def, div_lt_iff₀ hb]

/-- `maxRelRoundness b cA S_A cB S_B < roundnessThreshold` iff both orbits fall strictly below
`roundnessThreshold`. -/
theorem maxRelRoundness_lt_threshold_iff (b : ℝ)
    (cA : EuclideanSpace ℝ (Fin 2)) (S_A : Set (EuclideanSpace ℝ (Fin 2)))
    (cB : EuclideanSpace ℝ (Fin 2)) (S_B : Set (EuclideanSpace ℝ (Fin 2))) :
    maxRelRoundness b cA S_A cB S_B < roundnessThreshold ↔
      relRoundness b cA S_A < roundnessThreshold ∧ relRoundness b cB S_B < roundnessThreshold :=
  max_lt_iff

end Papers.arxiv_2305_05799
