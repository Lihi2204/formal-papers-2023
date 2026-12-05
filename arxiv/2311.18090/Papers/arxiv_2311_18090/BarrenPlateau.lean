module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Mastropietro, Georgios Korpas,
   Vyacheslav Kungurtsev, Jakub Marecek, "Parallel variational quantum algorithms with
   gradient-informed restart to speed up optimisation in the presence of barren plateaus",
   arXiv:2311.18090 (v3), https://arxiv.org/abs/2311.18090, DOI:
   https://doi.org/10.1109/TQE.2026.3663507. Original paper copyright (c) 2024 the author(s);
   Copyright HSBC Group 2023, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or HSBC
   is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import TauCeti.Analysis.Calculus.Gradient
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity

/-!
# Barren Plateaus, Smooth Landscapes, Simulated Annealing, and Box Clipping

Foundational analytical and geometric constructions from Mastropietro, Korpas, Kungurtsev, and
Marecek (`arXiv:2311.18090` v3, Sections 1.1, 3, and 4) formalized in Lean under standard Lean
axioms:

1. **Gradient descent and relative cost variation** (Section 1.1): the deterministic gradient
   step `gdStep`, the smooth descent inequality `f_gdStep_le` under `TauCeti.HasLipschitzGrad`,
   and the relative cost variation `relCostVariation` with its guarded quotient identity and
   `O(α²)` suppression bound on `α`-barren plateaus.
2. **Barren plateaus and mean-value flatness** (Section 3, Definition 1): open and closed
   `\alpha`-barren plateau predicates `IsBarrenPlateau` and `IsBarrenPlateauClosed` (guarded
   against non-differentiable `gradient = 0` defaults), radius and threshold monotonicity,
   open-closed equivalence under continuous or Lipschitz gradients, and the mean-value flatness
   bounds `norm_sub_le_of_isBarrenPlateau` and `norm_sub_le_two_mul_of_isBarrenPlateau`.
3. **Euclidean Lebesgue volume and plateau radius scaling** (Section 3, Assumption 1): the unit
   Euclidean ball volume `unitBallVol`, positivity `unitBallVol_pos`, exact ball volume scaling
   `volume_ball_toReal_eq`, and the barren-plateau radius and sojourn-time scaling formulas
   `barrenPlateau_radius_pow_eq` and `barrenPlateau_sojourn_eq`.
4. **Simulated annealing iteration and domain clipping** (Section 3, Equation (1), and Section 4):
   the noisy simulated annealing step `saStep`, pure random-walk reduction under vanishing
   gradient, coordinate hyperrectangle domains `domainBox` with exact Lebesgue measure
   `volume_domainBox_toReal`, coordinatewise projection `clipToDomain`, nonexpansiveness, and
   unit-square clipping.
5. **Non-degenerate planar witnesses**: the radial quartic `radialQuartic`, its exact Fréchet
   derivative and gradient `‖x‖ ^ 2 • x`, sharp barren-plateau witnesses on
   `EuclideanSpace ℝ (Fin 2)`, and non-differentiable exclusion `not_isBarrenPlateau_norm_zero`.

## Main declarations

* `Papers.«arxiv-2311.18090».gdStep`, `Papers.«arxiv-2311.18090».f_gdStep_le`,
  `Papers.«arxiv-2311.18090».relCostVariation`,
  `Papers.«arxiv-2311.18090».one_add_relCostVariation_eq`,
  `Papers.«arxiv-2311.18090».abs_relCostVariation_gdStep_le_of_isBarrenPlateau`,
  `Papers.«arxiv-2311.18090».abs_relCostVariation_gdStep_center_le`.
* `Papers.«arxiv-2311.18090».IsBarrenPlateau`,
  `Papers.«arxiv-2311.18090».IsBarrenPlateauClosed`,
  `Papers.«arxiv-2311.18090».isBarrenPlateau_iff_of_differentiable`,
  `Papers.«arxiv-2311.18090».isBarrenPlateau_iff_of_hasLipschitzGrad`,
  `Papers.«arxiv-2311.18090».isBarrenPlateau_iff_closed_of_continuous`,
  `Papers.«arxiv-2311.18090».isBarrenPlateau_iff_closed_of_hasLipschitzGrad`,
  `Papers.«arxiv-2311.18090».norm_sub_le_of_isBarrenPlateau`,
  `Papers.«arxiv-2311.18090».norm_sub_le_two_mul_of_isBarrenPlateau`.
* `Papers.«arxiv-2311.18090».unitBallVol`, `Papers.«arxiv-2311.18090».unitBallVol_pos`,
  `Papers.«arxiv-2311.18090».volume_ball_toReal_eq`,
  `Papers.«arxiv-2311.18090».barrenPlateau_radius_pow_eq`,
  `Papers.«arxiv-2311.18090».barrenPlateau_sojourn_eq`.
* `Papers.«arxiv-2311.18090».saStep`, `Papers.«arxiv-2311.18090».saStep_zero_noise`,
  `Papers.«arxiv-2311.18090».saStep_zero_grad`, `Papers.«arxiv-2311.18090».domainBox`,
  `Papers.«arxiv-2311.18090».volume_domainBox_toReal`,
  `Papers.«arxiv-2311.18090».clipToDomain`,
  `Papers.«arxiv-2311.18090».lipschitzWith_one_clipToDomain`,
  `Papers.«arxiv-2311.18090».clipToDomain_unitSquare`.
* `Papers.«arxiv-2311.18090».radialQuartic`,
  `Papers.«arxiv-2311.18090».hasFDerivAt_radialQuartic`,
  `Papers.«arxiv-2311.18090».gradient_radialQuartic`,
  `Papers.«arxiv-2311.18090».isBarrenPlateau_radialQuartic`,
  `Papers.«arxiv-2311.18090».not_isBarrenPlateau_radialQuartic_two_mul`,
  `Papers.«arxiv-2311.18090».not_isBarrenPlateau_norm_zero`.

## Source correspondence

Anchored to `IEEETQE.tex` (`arXiv:2311.18090` v3):

* Section 1.1 (Challenges encountered in VQAs): `gdStep`, `f_gdStep_le`,
  `relCostVariation`, `one_add_relCostVariation_eq`,
  `abs_relCostVariation_gdStep_le_of_isBarrenPlateau`,
  `abs_relCostVariation_gdStep_center_le`.
* Section 3 (Theoretical Analysis, Definition 1): `IsBarrenPlateau`, `IsBarrenPlateauClosed`,
  `isBarrenPlateau_iff_of_differentiable`, `isBarrenPlateau_iff_of_hasLipschitzGrad`,
  `isBarrenPlateau_iff_closed_of_continuous`, `isBarrenPlateau_iff_closed_of_hasLipschitzGrad`,
  `norm_sub_le_of_isBarrenPlateau`, `norm_sub_le_two_mul_of_isBarrenPlateau`.
* Section 3 (Equation (1)): `saStep`, `saStep_zero_noise`,
  `saStep_zero_grad`.
* Section 3 (Assumption 1 and Theorem 1 proof): `unitBallVol`,
  `unitBallVol_pos`, `volume_ball_toReal_eq`, `barrenPlateau_radius_pow_eq`,
  `barrenPlateau_sojourn_eq`.
* Section 4 (Numerical Experiments and Section 4.1 Synthetic Experiments): `domainBox`,
  `volume_domainBox_toReal`, `clipToDomain`, `clipToDomain_mem`, `clipToDomain_eq_self`,
  `clipToDomain_idem`, `lipschitzWith_one_clipToDomain`, `clipToDomain_unitSquare`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2311_18090

/-! ### Gradient Descent and Relative Cost Variation -/

section GradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One deterministic gradient-descent step `x - η • gradient f x` with learning rate `η`. -/
def gdStep (f : E → ℝ) (η : ℝ) (x : E) : E :=
  x - η • gradient f x

/-- Defining formula for `gdStep`. -/
theorem gdStep_def (f : E → ℝ) (η : ℝ) (x : E) :
    gdStep f η x = x - η • gradient f x := by rfl

/-- Gradient descent with step size `0` leaves every point unchanged. -/
@[simp, grind =]
theorem gdStep_zero (f : E → ℝ) (x : E) :
    gdStep f 0 x = x := by
  simp [gdStep_def]

/-- Gradient descent at a stationary point (`gradient f x = 0`) leaves `x` unchanged. -/
theorem gdStep_of_gradient_eq_zero {f : E → ℝ} (η : ℝ) {x : E} (hg : gradient f x = 0) :
    gdStep f η x = x := by
  simp [gdStep_def, hg]

/-- Smooth descent inequality for `gdStep` under `TauCeti.HasLipschitzGrad L f (gradient f)`. -/
theorem f_gdStep_le {L : ℝ} {f : E → ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (η : ℝ) (x : E) :
    f (gdStep f η x) ≤ f x - η * (1 - L * η / 2) * ‖gradient f x‖ ^ 2 := by
  have hdesc := hf.apply_le_add_inner_add_div_norm_sq x (gdStep f η x)
  have hdiff : gdStep f η x - x = -(η • gradient f x) := by
    rw [gdStep_def]
    abel
  rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hdesc
  linarith

/-- Sufficient-decrease bound `f (gdStep f η x) ≤ f x - (η / 2) * ‖gradient f x‖ ^ 2` whenever
`0 ≤ η` and `L * η ≤ 1`. -/
theorem f_gdStep_le_of_mul_le_one {L : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) {η : ℝ} (hη : 0 ≤ η) (hLη : L * η ≤ 1)
    (x : E) :
    f (gdStep f η x) ≤ f x - η / 2 * ‖gradient f x‖ ^ 2 := by
  have h1 : η / 2 ≤ η * (1 - L * η / 2) := by nlinarith
  have h2 : η / 2 * ‖gradient f x‖ ^ 2 ≤ η * (1 - L * η / 2) * ‖gradient f x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  linarith [f_gdStep_le hf η x]

/-- Monotone objective decrease `f (gdStep f η x) ≤ f x` whenever `0 ≤ η` and `L * η ≤ 2`. -/
theorem f_gdStep_le_self {L : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) {η : ℝ} (hη : 0 ≤ η) (hLη : L * η ≤ 2)
    (x : E) :
    f (gdStep f η x) ≤ f x := by
  have hnonneg : 0 ≤ η * (1 - L * η / 2) * ‖gradient f x‖ ^ 2 := by
    refine mul_nonneg (mul_nonneg hη ?_) (sq_nonneg _)
    linarith
  linarith [f_gdStep_le hf η x]

end GradientDescent

section RelativeCost

/-- Relative cost variation `(f xNext - f x) / f x` between consecutive iterates. -/
def relCostVariation {E : Type*} (f : E → ℝ) (x xNext : E) : ℝ :=
  (f xNext - f x) / f x

/-- Defining formula for `relCostVariation`. -/
theorem relCostVariation_def {E : Type*} (f : E → ℝ) (x xNext : E) :
    relCostVariation f x xNext = (f xNext - f x) / f x := by rfl

/-- Relative cost variation at a repeated point vanishes. -/
@[simp, grind =]
theorem relCostVariation_self {E : Type*} (f : E → ℝ) (x : E) :
    relCostVariation f x x = 0 := by
  simp [relCostVariation_def]

/-- Guarded quotient identity `1 + relCostVariation f x xNext = f xNext / f x` for `f x ≠ 0`. -/
theorem one_add_relCostVariation_eq {E : Type*} {f : E → ℝ} {x xNext : E} (hx : f x ≠ 0) :
    1 + relCostVariation f x xNext = f xNext / f x := by
  rw [relCostVariation_def]
  field_simp [hx]
  ring

end RelativeCost

/-! ### Barren Plateaus and Mean-Value Flatness -/

section BarrenPlateau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An open ball `Metric.ball xHat R` (`0 < R`) is an `α`-barren plateau of `f` when `f` is
differentiable at every point of `Metric.ball xHat R` and `‖gradient f x‖ ≤ α` for every
`x ∈ Metric.ball xHat R`. -/
def IsBarrenPlateau (f : E → ℝ) (α : ℝ) (xHat : E) (R : ℝ) : Prop :=
  0 < R ∧ (∀ x ∈ Metric.ball xHat R, DifferentiableAt ℝ f x) ∧
    ∀ x ∈ Metric.ball xHat R, ‖gradient f x‖ ≤ α

/-- Defining formula for `IsBarrenPlateau`. -/
theorem isBarrenPlateau_def (f : E → ℝ) (α : ℝ) (xHat : E) (R : ℝ) :
    IsBarrenPlateau f α xHat R =
      (0 < R ∧ (∀ x ∈ Metric.ball xHat R, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ Metric.ball xHat R, ‖gradient f x‖ ≤ α) := by rfl

/-- Characterization of `IsBarrenPlateau` in terms of radius positivity, differentiability on the
open ball, and gradient norm bound. -/
@[simp, grind =]
theorem isBarrenPlateau_iff {f : E → ℝ} {α : ℝ} {xHat : E} {R : ℝ} :
    IsBarrenPlateau f α xHat R ↔
      0 < R ∧ (∀ x ∈ Metric.ball xHat R, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ Metric.ball xHat R, ‖gradient f x‖ ≤ α := by rfl

/-- For a globally differentiable objective `f`, `IsBarrenPlateau f α xHat R` reduces to `0 < R`
and `‖gradient f x‖ ≤ α` on `Metric.ball xHat R`. -/
theorem isBarrenPlateau_iff_of_differentiable {f : E → ℝ} (hf : Differentiable ℝ f)
    (α : ℝ) (xHat : E) (R : ℝ) :
    IsBarrenPlateau f α xHat R ↔
      0 < R ∧ ∀ x ∈ Metric.ball xHat R, ‖gradient f x‖ ≤ α := by
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, fun x _ ↦ hf x, h.2⟩⟩

/-- Under the standing `L`-smoothness hypothesis `TauCeti.HasLipschitzGrad L f (gradient f)`,
`IsBarrenPlateau f α xHat R` reduces to `0 < R` and `‖gradient f x‖ ≤ α` on `Metric.ball xHat R`. -/
theorem isBarrenPlateau_iff_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (α : ℝ) (xHat : E) (R : ℝ) :
    IsBarrenPlateau f α xHat R ↔
      0 < R ∧ ∀ x ∈ Metric.ball xHat R, ‖gradient f x‖ ≤ α :=
  isBarrenPlateau_iff_of_differentiable (fun x ↦ (hf.hasFDerivAt x).differentiableAt) α xHat R

/-- Closed-ball variant of an `α`-barren plateau: `0 < R`, differentiability at every point of
`Metric.closedBall xHat R`, and `‖gradient f x‖ ≤ α` on `Metric.closedBall xHat R`. -/
def IsBarrenPlateauClosed (f : E → ℝ) (α : ℝ) (xHat : E) (R : ℝ) : Prop :=
  0 < R ∧ (∀ x ∈ Metric.closedBall xHat R, DifferentiableAt ℝ f x) ∧
    ∀ x ∈ Metric.closedBall xHat R, ‖gradient f x‖ ≤ α

/-- Defining formula for `IsBarrenPlateauClosed`. -/
theorem isBarrenPlateauClosed_def (f : E → ℝ) (α : ℝ) (xHat : E) (R : ℝ) :
    IsBarrenPlateauClosed f α xHat R =
      (0 < R ∧ (∀ x ∈ Metric.closedBall xHat R, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ Metric.closedBall xHat R, ‖gradient f x‖ ≤ α) := by rfl

/-- Characterization of `IsBarrenPlateauClosed` in terms of radius positivity, differentiability on
the closed ball, and closed-ball gradient norm bound. -/
@[simp, grind =]
theorem isBarrenPlateauClosed_iff {f : E → ℝ} {α : ℝ} {xHat : E} {R : ℝ} :
    IsBarrenPlateauClosed f α xHat R ↔
      0 < R ∧ (∀ x ∈ Metric.closedBall xHat R, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ Metric.closedBall xHat R, ‖gradient f x‖ ≤ α := by rfl

/-- Every barren plateau has strictly positive radius `0 < R`. -/
theorem IsBarrenPlateau.pos_radius {f : E → ℝ} {α : ℝ} {xHat : E} {R : ℝ}
    (h : IsBarrenPlateau f α xHat R) : 0 < R := by exact h.1

/-- Differentiability of `f` at every point of the open ball of an `α`-barren plateau. -/
theorem IsBarrenPlateau.differentiableAt {f : E → ℝ} {α : ℝ} {xHat : E} {R : ℝ}
    (h : IsBarrenPlateau f α xHat R) {x : E} (hx : x ∈ Metric.ball xHat R) :
    DifferentiableAt ℝ f x := by exact h.2.1 x hx

/-- Gradient norm bound on the open ball of a barren plateau. -/
theorem IsBarrenPlateau.norm_gradient_le {f : E → ℝ} {α : ℝ} {xHat : E} {R : ℝ}
    (h : IsBarrenPlateau f α xHat R) {x : E} (hx : x ∈ Metric.ball xHat R) :
    ‖gradient f x‖ ≤ α := by exact h.2.2 x hx

/-- Any barren-plateau threshold `α` is nonnegative because the center lies in the open ball. -/
theorem IsBarrenPlateau.nonneg_alpha {f : E → ℝ} {α : ℝ} {xHat : E} {R : ℝ}
    (h : IsBarrenPlateau f α xHat R) : 0 ≤ α := by
  exact (norm_nonneg _).trans (h.2.2 xHat (Metric.mem_ball_self h.1))

/-- Monotonicity of `IsBarrenPlateau` in the gradient threshold `α ≤ α'`. -/
theorem IsBarrenPlateau.mono_alpha {f : E → ℝ} {α : ℝ} {xHat : E} {R : ℝ}
    (h : IsBarrenPlateau f α xHat R) {α' : ℝ} (hα : α ≤ α') :
    IsBarrenPlateau f α' xHat R := by
  exact ⟨h.1, h.2.1, fun x hx ↦ (h.2.2 x hx).trans hα⟩

/-- Antitonicity of `IsBarrenPlateau` in the positive radius `R' ≤ R`. -/
theorem IsBarrenPlateau.anti_radius {f : E → ℝ} {α : ℝ} {xHat : E} {R : ℝ}
    (h : IsBarrenPlateau f α xHat R) {R' : ℝ} (hR'pos : 0 < R') (hR' : R' ≤ R) :
    IsBarrenPlateau f α xHat R' := by
  exact ⟨hR'pos, fun x hx ↦ h.2.1 x (Metric.ball_subset_ball hR' hx),
    fun x hx ↦ h.2.2 x (Metric.ball_subset_ball hR' hx)⟩

/-- Every closed-ball barren plateau restricts to an open-ball barren plateau. -/
theorem IsBarrenPlateauClosed.isBarrenPlateau {f : E → ℝ} {α : ℝ} {xHat : E} {R : ℝ}
    (h : IsBarrenPlateauClosed f α xHat R) : IsBarrenPlateau f α xHat R := by
  exact ⟨h.1, fun x hx ↦ h.2.1 x (Metric.ball_subset_closedBall hx),
    fun x hx ↦ h.2.2 x (Metric.ball_subset_closedBall hx)⟩

private lemma closure_ball_eq_closedBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (xHat : F) {R : ℝ} (hR : 0 < R) :
    closure (Metric.ball xHat R) = Metric.closedBall xHat R := by
  refine Subset.antisymm (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min (ε / (2 * R)) (1 / 2)
  have htpos : 0 < t := lt_min (div_pos hε (by positivity)) (by norm_num)
  have htle : t ≤ 1 / 2 := min_le_right _ _
  have h1t : 0 ≤ 1 - t := by linarith
  refine ⟨xHat + (1 - t) • (x - xHat), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h1t]
    calc (1 - t) * ‖x - xHat‖ ≤ (1 - t) * R := mul_le_mul_of_nonneg_left hx h1t
      _ < 1 * R := mul_lt_mul_of_pos_right (by linarith) hR
      _ = R := one_mul R
  · have hdiff : x - (xHat + (1 - t) • (x - xHat)) = t • (x - xHat) := by
      rw [sub_smul, one_smul]
      abel
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg htpos.le]
    calc t * ‖x - xHat‖ ≤ (ε / (2 * R)) * R :=
          mul_le_mul (min_le_left _ _) hx (norm_nonneg _) (div_pos hε (by positivity)).le
      _ = ε / 2 := by field_simp [hR.ne']
      _ < ε := half_lt_self hε

/-- When `f` is differentiable and `gradient f` is continuous, open-ball and closed-ball barren
plateaus coincide. -/
theorem isBarrenPlateau_iff_closed_of_continuous {f : E → ℝ} (hf : Differentiable ℝ f)
    (hg : Continuous (gradient f)) (α : ℝ) (xHat : E) (R : ℝ) :
    IsBarrenPlateau f α xHat R ↔ IsBarrenPlateauClosed f α xHat R := by
  refine ⟨fun h ↦ ⟨h.1, fun x _ ↦ hf x, ?_⟩, IsBarrenPlateauClosed.isBarrenPlateau⟩
  have hclosed : IsClosed {x : E | ‖gradient f x‖ ≤ α} :=
    isClosed_le hg.norm continuous_const
  rw [← closure_ball_eq_closedBall xHat h.1]
  exact hclosed.closure_subset_iff.2 h.2.2

/-- For an `L`-smooth objective `f`, open-ball and closed-ball barren plateaus coincide. -/
theorem isBarrenPlateau_iff_closed_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (α : ℝ) (xHat : E) (R : ℝ) :
    IsBarrenPlateau f α xHat R ↔ IsBarrenPlateauClosed f α xHat R :=
  isBarrenPlateau_iff_closed_of_continuous
    (fun x ↦ (hf.hasFDerivAt x).differentiableAt) hf.continuous_grad α xHat R

/-- Mean-value flatness on a barren plateau: if `IsBarrenPlateau f α xHat R`, then
`‖f x - f y‖ ≤ α * ‖x - y‖` for all `x, y ∈ Metric.ball xHat R`. -/
theorem norm_sub_le_of_isBarrenPlateau {f : E → ℝ} {α : ℝ} {xHat : E} {R : ℝ}
    (hbp : IsBarrenPlateau f α xHat R)
    {x y : E} (hx : x ∈ Metric.ball xHat R) (hy : y ∈ Metric.ball xHat R) :
    ‖f x - f y‖ ≤ α * ‖x - y‖ := by
  have hbound : ∀ z ∈ Metric.ball xHat R, ‖fderiv ℝ f z‖ ≤ α := by
    intro z hz
    rw [← TauCeti.norm_gradient_eq_norm_fderiv f z]
    exact hbp.norm_gradient_le hz
  exact (convex_ball xHat R).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ hbp.differentiableAt hz) hbound hy hx

/-- Diameter flatness bound on a barren plateau: `‖f x - f y‖ ≤ 2 * α * R` for any two points
`x, y ∈ Metric.ball xHat R`. -/
theorem norm_sub_le_two_mul_of_isBarrenPlateau {f : E → ℝ} {α : ℝ}
    {xHat : E} {R : ℝ} (hbp : IsBarrenPlateau f α xHat R)
    {x y : E} (hx : x ∈ Metric.ball xHat R) (hy : y ∈ Metric.ball xHat R) :
    ‖f x - f y‖ ≤ 2 * α * R := by
  have hdist : ‖x - y‖ ≤ 2 * R := by
    rw [mem_ball_iff_norm] at hx hy
    calc ‖x - y‖ = ‖(x - xHat) - (y - xHat)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x - xHat‖ + ‖y - xHat‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add hx.le hy.le
      _ = 2 * R := by ring
  calc ‖f x - f y‖ ≤ α * ‖x - y‖ := norm_sub_le_of_isBarrenPlateau hbp hx hy
    _ ≤ α * (2 * R) := mul_le_mul_of_nonneg_left hdist hbp.nonneg_alpha
    _ = 2 * α * R := by ring

/-- On an `α`-barren plateau, any gradient-descent step `gdStep f η x` remaining inside
`Metric.ball xHat R` moves by at most `|η| * α` and, when `f x ≠ 0`, induces relative cost
variation bounded by `|η| * α ^ 2 / |f x|` (Section 1.1 suppression of `δC`). -/
theorem abs_relCostVariation_gdStep_le_of_isBarrenPlateau {f : E → ℝ} {α : ℝ}
    {xHat : E} {R : ℝ} (hbp : IsBarrenPlateau f α xHat R) (η : ℝ) {x : E}
    (hx : x ∈ Metric.ball xHat R) (hgd : gdStep f η x ∈ Metric.ball xHat R) (hfx : f x ≠ 0) :
    ‖gdStep f η x - x‖ ≤ |η| * α ∧
      |relCostVariation f x (gdStep f η x)| ≤ |η| * α ^ 2 / |f x| := by
  have hstep : ‖gdStep f η x - x‖ ≤ |η| * α := by
    have hdiff : gdStep f η x - x = -(η • gradient f x) := by
      rw [gdStep_def]
      abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbp.norm_gradient_le hx) (abs_nonneg η)
  refine ⟨hstep, ?_⟩
  have hval : |f (gdStep f η x) - f x| ≤ |η| * α ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖f (gdStep f η x) - f x‖
        ≤ α * ‖gdStep f η x - x‖ := norm_sub_le_of_isBarrenPlateau hbp hgd hx
      _ ≤ α * (|η| * α) := mul_le_mul_of_nonneg_left hstep hbp.nonneg_alpha
      _ = |η| * α ^ 2 := by ring
  rw [relCostVariation_def, abs_div]
  exact div_le_div_of_nonneg_right hval (abs_pos.mpr hfx).le

/-- Starting from the center `xHat` of an `α`-barren plateau with `|η| * α < R` and `f xHat ≠ 0`,
`gdStep f η xHat` remains in `Metric.ball xHat R` and has relative cost variation at most
`|η| * α ^ 2 / |f xHat|`. -/
theorem abs_relCostVariation_gdStep_center_le {f : E → ℝ} {α : ℝ}
    {xHat : E} {R : ℝ} (hbp : IsBarrenPlateau f α xHat R) {η : ℝ}
    (hη : |η| * α < R) (hfx : f xHat ≠ 0) :
    gdStep f η xHat ∈ Metric.ball xHat R ∧
      |relCostVariation f xHat (gdStep f η xHat)| ≤ |η| * α ^ 2 / |f xHat| := by
  have hcenter : xHat ∈ Metric.ball xHat R := Metric.mem_ball_self hbp.pos_radius
  have hgd : gdStep f η xHat ∈ Metric.ball xHat R := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : gdStep f η xHat - xHat = -(η • gradient f xHat) := by
      rw [gdStep_def]
      abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hbp.norm_gradient_le hcenter) (abs_nonneg η)).trans_lt hη
  exact ⟨hgd, (abs_relCostVariation_gdStep_le_of_isBarrenPlateau hbp η hcenter hgd hfx).2⟩

end BarrenPlateau

/-! ### Euclidean Lebesgue Measure and Barren-Plateau Radius Formula -/

section EuclideanVolume

/-- Lebesgue measure (as a real number) of the unit Euclidean ball in dimension `d`. -/
def unitBallVol (d : ℕ) : ℝ :=
  (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

/-- Defining formula for `unitBallVol`. -/
theorem unitBallVol_def (d : ℕ) :
    unitBallVol d =
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by rfl

private lemma ball_fin_zero_eq_univ (xHat : EuclideanSpace ℝ (Fin 0)) {R : ℝ} (hR : 0 < R) :
    Metric.ball xHat R = Set.univ := by
  ext y
  have hyx : y = xHat := Subsingleton.elim y xHat
  simp [hyx, hR]

private lemma volume_univ_fin_zero :
    MeasureTheory.volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
  have hmp := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
    MeasurableSet.univ.nullMeasurableSet
  rw [Set.preimage_univ] at hmp
  rw [← hmp]
  change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
  rw [Measure.pi_of_empty]
  simp

private lemma unitBallVol_zero : unitBallVol 0 = 1 := by
  rw [unitBallVol_def, ball_fin_zero_eq_univ 0 zero_lt_one, volume_univ_fin_zero,
    ENNReal.toReal_one]

private lemma unitBallVol_eq_of_pos {d : ℕ} (hd : 0 < d) :
    unitBallVol d = √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [unitBallVol_def, EuclideanSpace.volume_ball (Fin d) 0 1, Fintype.card_fin]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.toReal_ofReal (by positivity)

/-- The unit Euclidean ball has strictly positive Lebesgue volume in every dimension `d : ℕ`. -/
theorem unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [unitBallVol_zero]
    exact zero_lt_one
  · rw [unitBallVol_eq_of_pos hd]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
      (Real.Gamma_pos_of_pos (by positivity))

/-- Real Lebesgue volume of any open ball `Metric.ball xHat R` (`0 < R`) in
`EuclideanSpace ℝ (Fin d)`: `vol(B(xHat, R)) = R ^ d * unitBallVol d`. -/
theorem volume_ball_toReal_eq (d : ℕ) (xHat : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    (MeasureTheory.volume (Metric.ball xHat R)).toReal = R ^ d * unitBallVol d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [ball_fin_zero_eq_univ xHat hR, volume_univ_fin_zero, ENNReal.toReal_one,
      unitBallVol_zero, pow_zero, one_mul]
  · have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    rw [EuclideanSpace.volume_ball (Fin d) xHat R, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
      ENNReal.toReal_ofReal (by positivity), unitBallVol_eq_of_pos hd]

/-- Real Lebesgue volume of any open ball `Metric.ball xHat R` (`0 ≤ R`) in positive dimension
`0 < d`. -/
theorem volume_ball_toReal_eq_of_dim_pos {d : ℕ} (hd : 0 < d)
    (xHat : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R) :
    (MeasureTheory.volume (Metric.ball xHat R)).toReal = R ^ d * unitBallVol d := by
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [EuclideanSpace.volume_ball (Fin d) xHat R, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
    ENNReal.toReal_ofReal (by positivity), unitBallVol_eq_of_pos hd]

/-- Barren-plateau radius scaling under equal-volume ball partitioning: if `b` equal-radius balls
`Metric.ball xHat R` (`0 < R`) have total volume `B * D`, then
`R ^ d = (B * D) / ((b : ℝ) * unitBallVol d)`, and for `0 < d`,
`R = ((B * D) / ((b : ℝ) * unitBallVol d)) ^ (1 / (d : ℝ))`. -/
theorem barrenPlateau_radius_pow_eq (d : ℕ) {b : ℕ} (hb : 0 < b)
    (xHat : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (B D : ℝ)
    (hvol : (b : ℝ) * (MeasureTheory.volume (Metric.ball xHat R)).toReal = B * D) :
    R ^ d = (B * D) / ((b : ℝ) * unitBallVol d) ∧
      (0 < d → R = ((B * D) / ((b : ℝ) * unitBallVol d)) ^ (1 / (d : ℝ))) := by
  rw [volume_ball_toReal_eq d xHat hR] at hvol
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hv0 : unitBallVol d ≠ 0 := (unitBallVol_pos d).ne'
  have hpow : R ^ d = (B * D) / ((b : ℝ) * unitBallVol d) := by
    field_simp [hb0, hv0]
    linarith
  refine ⟨hpow, fun hd ↦ ?_⟩
  rw [← hpow, one_div]
  exact (Real.pow_rpow_inv_natCast hR.le hd.ne').symm

/-- Barren-plateau radius formula in positive dimension `0 < d` for any nonnegative radius
`0 ≤ R`. -/
theorem barrenPlateau_radius_eq_of_dim_pos {d b : ℕ} (hd : 0 < d) (hb : 0 < b)
    (xHat : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R) (B D : ℝ)
    (hvol : (b : ℝ) * (MeasureTheory.volume (Metric.ball xHat R)).toReal = B * D) :
    R = ((B * D) / ((b : ℝ) * unitBallVol d)) ^ (1 / (d : ℝ)) := by
  rw [volume_ball_toReal_eq_of_dim_pos hd xHat hR] at hvol
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hv0 : unitBallVol d ≠ 0 := (unitBallVol_pos d).ne'
  have hpow : R ^ d = (B * D) / ((b : ℝ) * unitBallVol d) := by
    field_simp [hb0, hv0]
    linarith
  rw [← hpow, one_div]
  exact (Real.pow_rpow_inv_natCast hR hd.ne').symm

/-- Barren-plateau sojourn-time identity under equal-volume ball partitioning: when
`(b : ℝ) * vol(B(xHat, R)) = B * D`, `C_f * R ^ d = (C_f / unitBallVol d) * (B * D / (b : ℝ))`. -/
theorem barrenPlateau_sojourn_eq (d : ℕ) {b : ℕ} (hb : 0 < b)
    (xHat : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (C_f B D : ℝ)
    (hvol : (b : ℝ) * (MeasureTheory.volume (Metric.ball xHat R)).toReal = B * D) :
    C_f * R ^ d = (C_f / unitBallVol d) * (B * D / (b : ℝ)) := by
  have hpow := (barrenPlateau_radius_pow_eq d hb xHat hR B D hvol).1
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hv0 : unitBallVol d ≠ 0 := (unitBallVol_pos d).ne'
  rw [hpow]
  field_simp [hb0, hv0]

end EuclideanVolume

/-! ### Simulated Annealing Iteration and Domain Clipping -/

section SimulatedAnnealingAndClipping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One iteration of simulated annealing with learning rate `η`, gradient estimate `g`,
noise scale `ε`, and perturbation vector `n`: `x - η • g + (Real.sqrt η * ε) • n`. -/
def saStep (η ε : ℝ) (x g n : E) : E :=
  x - η • g + (Real.sqrt η * ε) • n

/-- Defining formula for `saStep`. -/
theorem saStep_def (η ε : ℝ) (x g n : E) :
    saStep η ε x g n = x - η • g + (Real.sqrt η * ε) • n := by rfl

/-- At zero temperature (`ε = 0`), simulated annealing reduces to a deterministic step. -/
@[simp, grind =]
theorem saStep_zero_noise (η : ℝ) (x g n : E) :
    saStep η 0 x g n = x - η • g := by
  simp [saStep_def]

/-- With zero noise vector (`n = 0`), simulated annealing reduces to `x - η • g`. -/
@[simp, grind =]
theorem saStep_zero_noise_vec (η ε : ℝ) (x g : E) :
    saStep η ε x g 0 = x - η • g := by
  simp [saStep_def]

/-- At zero temperature with exact gradient `g = gradient f x`, `saStep` agrees with `gdStep`. -/
theorem saStep_eq_gdStep_of_zero_noise [CompleteSpace E] (f : E → ℝ) (η : ℝ) (x n : E) :
    saStep η 0 x (gradient f x) n = gdStep f η x := by
  simp [saStep_def, gdStep_def]

/-- Under vanishing gradient (`g = 0`), simulated annealing behaves as a pure random-walk step
`x + (Real.sqrt η * ε) • n`. -/
@[simp, grind =]
theorem saStep_zero_grad (η ε : ℝ) (x n : E) :
    saStep η ε x 0 n = x + (Real.sqrt η * ε) • n := by
  simp [saStep_def]

/-- Finite coordinate hyperrectangle `{x ∈ ℝ^d | ∀ i, lo i ≤ x i ≤ hi i}` represented via
`BoxProjection.extendedBox`. -/
def domainBox {d : ℕ} (lo hi : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  BoxProjection.extendedBox (fun i ↦ (lo i : EReal)) (fun i ↦ (hi i : EReal))

/-- Defining formula for `domainBox`. -/
theorem domainBox_def {d : ℕ} (lo hi : Fin d → ℝ) :
    domainBox lo hi =
      BoxProjection.extendedBox (fun i ↦ (lo i : EReal)) (fun i ↦ (hi i : EReal)) := by rfl

/-- Coordinatewise membership characterization for `domainBox`. -/
@[simp, grind =]
theorem mem_domainBox_iff {d : ℕ} {lo hi : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ domainBox lo hi ↔ ∀ i, lo i ≤ x i ∧ x i ≤ hi i := by
  simp [domainBox_def]

/-- `domainBox lo hi` is a measurable subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_domainBox {d : ℕ} (lo hi : Fin d → ℝ) :
    MeasurableSet (domainBox lo hi) := by
  have heq : domainBox lo hi = WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Set.Icc (lo i) (hi i)) := by
    ext x
    simp [mem_domainBox_iff, Pi.le_def, forall_and]
  rw [heq]
  exact (MeasurableSet.univ_pi fun i ↦ measurableSet_Icc).preimage
    (PiLp.continuous_ofLp 2 _).measurable

/-- Exact `ℝ≥0∞`-valued Lebesgue measure of `domainBox lo hi`. -/
theorem volume_domainBox_eq {d : ℕ} (lo hi : Fin d → ℝ) :
    MeasureTheory.volume (domainBox lo hi) = ∏ i : Fin d, ENNReal.ofReal (hi i - lo i) := by
  have heq : domainBox lo hi = WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Set.Icc (lo i) (hi i)) := by
    ext x
    simp [mem_domainBox_iff, Pi.le_def, forall_and]
  rw [heq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))
      (Set.univ.pi fun i ↦ Set.Icc (lo i) (hi i)) = _
  rw [Measure.pi_pi]
  simp_rw [Real.volume_Icc]

/-- Every finite coordinate box `domainBox lo hi` has finite Lebesgue measure (`≠ ⊤`). -/
theorem volume_domainBox_ne_top {d : ℕ} (lo hi : Fin d → ℝ) :
    MeasureTheory.volume (domainBox lo hi) ≠ ⊤ := by
  rw [volume_domainBox_eq]
  exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top

/-- Real-valued Lebesgue measure `(volume (domainBox lo hi)).toReal = ∏ i, (hi i - lo i)` whenever
`lo i ≤ hi i` for all `i : Fin d`. -/
theorem volume_domainBox_toReal {d : ℕ} {lo hi : Fin d → ℝ} (h : ∀ i, lo i ≤ hi i) :
    (MeasureTheory.volume (domainBox lo hi)).toReal = ∏ i : Fin d, (hi i - lo i) := by
  rw [volume_domainBox_eq, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (sub_nonneg.mpr (h i))

/-- Coordinatewise clipping onto `domainBox lo hi` via `BoxProjection.extendedEuclideanBoxProj`. -/
def clipToDomain {d : ℕ} (lo hi : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  BoxProjection.extendedEuclideanBoxProj (fun i ↦ (lo i : EReal)) (fun i ↦ (hi i : EReal)) x

/-- Defining formula for `clipToDomain`. -/
theorem clipToDomain_def {d : ℕ} (lo hi : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    clipToDomain lo hi x =
      BoxProjection.extendedEuclideanBoxProj
        (fun i ↦ (lo i : EReal)) (fun i ↦ (hi i : EReal)) x := by rfl

/-- Coordinate evaluation of `clipToDomain lo hi x`. -/
@[simp, grind =]
theorem clipToDomain_apply {d : ℕ} (lo hi : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    clipToDomain lo hi x i = max (min (x i) (hi i)) (lo i) := by rfl

/-- Whenever `lo i ≤ hi i` for all `i`, `clipToDomain lo hi x` belongs to `domainBox lo hi`. -/
theorem clipToDomain_mem {d : ℕ} {lo hi : Fin d → ℝ} (h : ∀ i, lo i ≤ hi i)
    (x : EuclideanSpace ℝ (Fin d)) :
    clipToDomain lo hi x ∈ domainBox lo hi := by
  exact BoxProjection.extendedEuclideanBoxProj_mem
    (fun i ↦ ⟨EReal.coe_le_coe_iff.mpr (h i), EReal.coe_ne_top (lo i), EReal.coe_ne_bot (hi i)⟩)
    x

/-- Points already in `domainBox lo hi` are fixed by `clipToDomain lo hi`. -/
@[simp]
theorem clipToDomain_eq_self {d : ℕ} {lo hi : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ domainBox lo hi) :
    clipToDomain lo hi x = x := by
  exact BoxProjection.extendedEuclideanBoxProj_eq_self hx

/-- Idempotence of `clipToDomain lo hi` whenever `∀ i, lo i ≤ hi i`. -/
theorem clipToDomain_idem {d : ℕ} {lo hi : Fin d → ℝ} (h : ∀ i, lo i ≤ hi i)
    (x : EuclideanSpace ℝ (Fin d)) :
    clipToDomain lo hi (clipToDomain lo hi x) = clipToDomain lo hi x :=
  clipToDomain_eq_self (clipToDomain_mem h x)

/-- Global `1`-Lipschitz nonexpansiveness of `clipToDomain lo hi` on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_one_clipToDomain {d : ℕ} (lo hi : Fin d → ℝ) :
    LipschitzWith 1 (clipToDomain lo hi) := by
  exact BoxProjection.lipschitzWith_one_extendedEuclideanBoxProj _ _

/-- Explicit coordinate formula for clipping onto the synthetic benchmark square `[0, 1]^2`. -/
theorem clipToDomain_unitSquare (x : EuclideanSpace ℝ (Fin 2)) :
    clipToDomain (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) x =
      !₂[max (min (x 0) 1) 0, max (min (x 1) 1) 0] := by
  ext i
  fin_cases i <;> simp

/-- Concrete clipping witness on the synthetic benchmark domain `[0, 1]^2`. -/
theorem clipToDomain_unitSquare_witness :
    clipToDomain (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) !₂[-0.25, 1.5] =
      !₂[0, 1] := by
  rw [clipToDomain_unitSquare]
  ext i
  fin_cases i <;> norm_num

end SimulatedAnnealingAndClipping

/-! ### Non-Degenerate Intended-Domain Witness -/

section Witnesses

/-- Radial quartic objective `(1 / 4) * ‖x‖ ^ 4` on `EuclideanSpace ℝ (Fin d)` exhibiting an
arbitrarily wide barren plateau around the origin with strictly growing exterior gradient. -/
def radialQuartic (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 4 : ℝ) * ‖x‖ ^ 4

/-- Defining formula for `radialQuartic`. -/
theorem radialQuartic_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    radialQuartic d x = (1 / 4 : ℝ) * ‖x‖ ^ 4 := by rfl

/-- Exact Fréchet derivative `innerSL ℝ (‖x‖ ^ 2 • x)` of `radialQuartic d` at `x`. -/
theorem hasFDerivAt_radialQuartic (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (radialQuartic d) (innerSL ℝ (‖x‖ ^ 2 • x)) x := by
  have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hpow := (hasDerivAt_pow 2 (‖x‖ ^ 2)).const_mul (1 / 4 : ℝ)
  have hcomp : HasFDerivAt ((fun u : ℝ ↦ (1 / 4 : ℝ) * u ^ 2) ∘
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2))
      (((1 / 4 : ℝ) * ((2 : ℕ) * (‖x‖ ^ 2) ^ (2 - 1))) • ((2 : ℕ) • innerSL ℝ x)) x :=
    hpow.comp_hasFDerivAt x hsq
  have hfun : ((fun u : ℝ ↦ (1 / 4 : ℝ) * u ^ 2) ∘
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)) = radialQuartic d := by
    ext y
    simp only [Function.comp_apply, radialQuartic_def]
    ring
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, real_inner_smul_left]
  ring

/-- Exact gradient `‖x‖ ^ 2 • x` of `radialQuartic d` at `x`. -/
@[simp]
theorem gradient_radialQuartic (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (radialQuartic d) x = ‖x‖ ^ 2 • x := by
  exact (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_radialQuartic d x)).gradient

/-- Exact gradient norm `‖x‖ ^ 3` of `radialQuartic d` at `x`. -/
theorem norm_gradient_radialQuartic (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (radialQuartic d) x‖ = ‖x‖ ^ 3 := by
  rw [gradient_radialQuartic, norm_smul, Real.norm_of_nonneg (sq_nonneg ‖x‖)]
  ring

/-- Non-degenerate barren-plateau witness on `EuclideanSpace ℝ (Fin 2)`: for any `0 < R`,
`Metric.ball 0 R` is an `R ^ 3`-barren plateau of `radialQuartic 2`. -/
theorem isBarrenPlateau_radialQuartic {R : ℝ} (hR : 0 < R) :
    IsBarrenPlateau (radialQuartic 2) (R ^ 3) 0 R := by
  refine ⟨hR, fun z _ ↦ (hasFDerivAt_radialQuartic 2 z).differentiableAt, fun x hx ↦ ?_⟩
  rw [mem_ball_zero_iff] at hx
  rw [norm_gradient_radialQuartic]
  exact pow_le_pow_left₀ (norm_nonneg x) hx.le 3

/-- Radius sharpness witness on `EuclideanSpace ℝ (Fin 2)`: for any `0 < R`, `Metric.ball 0 (2 * R)`
fails to be an `R ^ 3`-barren plateau of `radialQuartic 2`. -/
theorem not_isBarrenPlateau_radialQuartic_two_mul {R : ℝ} (hR : 0 < R) :
    ¬ IsBarrenPlateau (radialQuartic 2) (R ^ 3) 0 (2 * R) := by
  intro hbp
  let x : EuclideanSpace ℝ (Fin 2) := !₂[(3 / 2 : ℝ) * R, 0]
  have hxnorm : ‖x‖ = (3 / 2 : ℝ) * R := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two]
    have hx0 : x 0 = (3 / 2 : ℝ) * R := rfl
    have hx1 : x 1 = 0 := rfl
    rw [hx0, hx1]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.norm_eq_abs]
    rw [Real.sqrt_sq (by positivity)]
    exact abs_of_pos (by positivity)
  have hxmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) := by
    rw [mem_ball_zero_iff, hxnorm]
    linarith
  have hle := hbp.norm_gradient_le hxmem
  rw [norm_gradient_radialQuartic, hxnorm] at hle
  have hR3 : 0 < R ^ 3 := pow_pos hR 3
  nlinarith

/-- Mean-value flatness witness on `EuclideanSpace ℝ (Fin 2)` applied to `radialQuartic 2`. -/
theorem radialQuartic_flat_on_ball {R : ℝ} (hR : 0 < R) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball 0 R) (hy : y ∈ Metric.ball 0 R) :
    ‖radialQuartic 2 x - radialQuartic 2 y‖ ≤ R ^ 3 * ‖x - y‖ :=
  norm_sub_le_of_isBarrenPlateau (isBarrenPlateau_radialQuartic hR) hx hy

/-- Globally `1`-smooth barren-plateau witness on `EuclideanSpace ℝ (Fin 2)`: the quadratic
`x ↦ (1 / 2) * ‖x‖ ^ 2` has `1`-Lipschitz gradient `id` and forms an `R`-barren plateau on
`Metric.ball 0 R` for every `0 < R`. -/
theorem isBarrenPlateau_half_norm_sq {R : ℝ} (hR : 0 < R) :
    TauCeti.HasLipschitzGrad 1
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
        (gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)) ∧
      IsBarrenPlateau (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) R 0 R := by
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := by
    intro x
    simpa [one_smul] using TauCeti.gradient_mul_norm_sq_add
      (E := EuclideanSpace ℝ (Fin 2)) 1 0 x
  have hsmooth : TauCeti.HasLipschitzGrad 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)) := by
    have heq : gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) = id :=
      funext hgrad
    rw [heq]
    simpa [div_eq_inv_mul] using
      (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2)))
  refine ⟨hsmooth, (isBarrenPlateau_iff_of_hasLipschitzGrad hsmooth R 0 R).2 ⟨hR, fun x hx ↦ ?_⟩⟩
  rw [hgrad x]
  exact (mem_ball_zero_iff.1 hx).le

/-- Non-differentiable exclusion witness: the Euclidean norm `x ↦ ‖x‖` on `EuclideanSpace ℝ (Fin 2)`
is not differentiable at `0`, so `Metric.ball 0 R` is never an `α`-barren plateau of `x ↦ ‖x‖`
despite `gradient` defaulting to `0` at non-differentiable points. -/
theorem not_isBarrenPlateau_norm_zero (α R : ℝ) :
    ¬ IsBarrenPlateau (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) α 0 R := by
  intro hbp
  have hdiff0 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0 :=
    hbp.differentiableAt (Metric.mem_ball_self hbp.pos_radius)
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (!₂[(1 : ℝ), 0])
  have he0 : e 0 = 0 := map_zero e
  have hcomp : DifferentiableAt ℝ ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) ∘ e) 0 := by
    refine DifferentiableAt.comp 0 ?_ e.differentiableAt
    rwa [he0]
  have habs_eq : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) ∘ e) = fun t : ℝ ↦ |t| := by
    ext t
    have he_apply : e t = t • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) := by
      simp [e]
    rw [Function.comp_apply, he_apply, norm_smul, Real.norm_eq_abs]
    have hnorm1 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    rw [hnorm1, mul_one]
  rw [habs_eq] at hcomp
  have hd := hcomp.hasDerivAt
  have hpos := hd.tendsto_slope_zero_right
  have hmap : Filter.Tendsto (fun t : ℝ ↦ -t) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Set.mem_compl_singleton_iff.2 (neg_ne_zero.2 (Set.mem_Ioi.1 ht).ne')
  have hneg := hd.tendsto_slope_zero.comp hmap
  have hpos1 : Filter.Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (deriv (fun t : ℝ ↦ |t|) 0)) := by
    refine hpos.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.1 ht
    simp [abs_of_pos ht0, smul_eq_mul, ht0.ne']
  have hneg1 : Filter.Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (deriv (fun t : ℝ ↦ |t|) 0)) := by
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.1 ht
    simp [Function.comp_apply, abs_of_pos ht0, smul_eq_mul, ht0.ne']
  have h1 : (1 : ℝ) = deriv (fun t : ℝ ↦ |t|) 0 :=
    tendsto_nhds_unique tendsto_const_nhds hpos1
  have hm1 : (-1 : ℝ) = deriv (fun t : ℝ ↦ |t|) 0 :=
    tendsto_nhds_unique tendsto_const_nhds hneg1
  linarith

end Witnesses

end Papers.arxiv_2311_18090

end
