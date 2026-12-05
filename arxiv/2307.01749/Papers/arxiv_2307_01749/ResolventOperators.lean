module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Beck, David Lannes, Lisl Weynans,
   "A numerical method for wave-structure interactions in the Boussinesq regime",
   arXiv:2307.01749, https://arxiv.org/abs/2307.01749. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2307_01749.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Dirichlet and Neumann Resolvent Operators on the Exterior Domain

Explicit Green's kernels and resolvent operators `R_0` (Dirichlet) and `R_1` (Neumann) for the
one-dimensional Helmholtz operator `1 - κ² ∂_x²` on the exterior domain
`E = (-∞, -ℓ) ∪ (ℓ, ∞)` (Section 2.2 of Beck, Lannes, and Weynans).

## Main declarations

- `dirichletKernelRight`, `neumannKernelRight`, `dirichletKernelLeft`, `neumannKernelLeft`:
  explicit Green's functions on `E_+ = (ℓ, ∞)` and `E_- = (-∞, -ℓ)`.
- `dirichletResolventRight`, `neumannResolventRight`, `dirichletResolventLeft`,
  `neumannResolventLeft`, `dirichletResolvent`, `neumannResolvent`: integral resolvent operators.
- `dirichletResolventRight_at_boundary`, `neumannResolventRight_at_boundary`,
  `hasDerivWithinAt_neumannResolventRight_boundary` (and Left counterparts): boundary values and
  Neumann boundary derivatives at `x = ±ℓ`.
- `hasDerivAt_dirichletResolventRight`, `hasDerivAt_neumannResolventRight`,
  `helmholtz_dirichletResolventRight`, `helmholtz_neumannResolventRight` (and Left counterparts):
  differentiability and the Helmholtz equation `(1 - κ² ∂_x²)(R_j F) = F`.
- `abs_dirichletResolventRight_le`, `abs_neumannResolventRight_le` (and Left counterparts):
  uniform `L^∞` bounds.
- `helmholtz_homog_unique_right`, `helmholtz_homog_unique_left`: uniqueness of bounded solutions to
  `(1 - κ² ∂_x²) w = 0` on half-lines.
- `dirichletResolventRight_deriv_eq_deriv_neumannResolventRight`,
  `dirichletResolventLeft_deriv_eq_deriv_neumannResolventLeft`: the commutation identity
  `R_0 (∂_x F) = ∂_x (R_1 F)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_01749

open MeasureTheory Set Filter

/-! ### Explicit Green's Kernels and Resolvent Operators (Section 2.2) -/

/-- Dirichlet Green's kernel for `1 - κ² ∂_x²` on `E_+ = (ℓ, ∞)`. -/
def dirichletKernelRight (ℓ κ x y : ℝ) : ℝ :=
  (1 / (2 * κ)) * (Real.exp (-|x - y| / κ) - Real.exp (-(x + y - 2 * ℓ) / κ))

/-- Neumann Green's kernel for `1 - κ² ∂_x²` on `E_+ = (ℓ, ∞)`. -/
def neumannKernelRight (ℓ κ x y : ℝ) : ℝ :=
  (1 / (2 * κ)) * (Real.exp (-|x - y| / κ) + Real.exp (-(x + y - 2 * ℓ) / κ))

/-- Dirichlet Green's kernel for `1 - κ² ∂_x²` on `E_- = (-∞, -ℓ)`. -/
def dirichletKernelLeft (ℓ κ x y : ℝ) : ℝ :=
  (1 / (2 * κ)) * (Real.exp (-|x - y| / κ) - Real.exp ((x + y + 2 * ℓ) / κ))

/-- Neumann Green's kernel for `1 - κ² ∂_x²` on `E_- = (-∞, -ℓ)`. -/
def neumannKernelLeft (ℓ κ x y : ℝ) : ℝ :=
  (1 / (2 * κ)) * (Real.exp (-|x - y| / κ) + Real.exp ((x + y + 2 * ℓ) / κ))

theorem dirichletKernelRight_def (ℓ κ x y : ℝ) :
    dirichletKernelRight ℓ κ x y =
      (1 / (2 * κ)) * (Real.exp (-|x - y| / κ) - Real.exp (-(x + y - 2 * ℓ) / κ)) := by rfl

theorem neumannKernelRight_def (ℓ κ x y : ℝ) :
    neumannKernelRight ℓ κ x y =
      (1 / (2 * κ)) * (Real.exp (-|x - y| / κ) + Real.exp (-(x + y - 2 * ℓ) / κ)) := by rfl

theorem dirichletKernelLeft_def (ℓ κ x y : ℝ) :
    dirichletKernelLeft ℓ κ x y =
      (1 / (2 * κ)) * (Real.exp (-|x - y| / κ) - Real.exp ((x + y + 2 * ℓ) / κ)) := by rfl

theorem neumannKernelLeft_def (ℓ κ x y : ℝ) :
    neumannKernelLeft ℓ κ x y =
      (1 / (2 * κ)) * (Real.exp (-|x - y| / κ) + Real.exp ((x + y + 2 * ℓ) / κ)) := by rfl

/-- Dirichlet resolvent `R_0` on the right exterior half-line `E_+ = (ℓ, ∞)`. -/
def dirichletResolventRight (ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioi ℓ, dirichletKernelRight ℓ κ x y * F y

/-- Neumann resolvent `R_1` on the right exterior half-line `E_+ = (ℓ, ∞)`. -/
def neumannResolventRight (ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioi ℓ, neumannKernelRight ℓ κ x y * F y

/-- Dirichlet resolvent `R_0` on the left exterior half-line `E_- = (-∞, -ℓ)`. -/
def dirichletResolventLeft (ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Iio (-ℓ), dirichletKernelLeft ℓ κ x y * F y

/-- Neumann resolvent `R_1` on the left exterior half-line `E_- = (-∞, -ℓ)`. -/
def neumannResolventLeft (ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Iio (-ℓ), neumannKernelLeft ℓ κ x y * F y

/-- Unified Dirichlet resolvent `R_0` on `E = (-∞, -ℓ) ∪ (ℓ, ∞)`. -/
def dirichletResolvent (ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then dirichletResolventRight ℓ κ F x else dirichletResolventLeft ℓ κ F x

/-- Unified Neumann resolvent `R_1` on `E = (-∞, -ℓ) ∪ (ℓ, ∞)`. -/
def neumannResolvent (ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then neumannResolventRight ℓ κ F x else neumannResolventLeft ℓ κ F x

theorem dirichletResolventRight_def (ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    dirichletResolventRight ℓ κ F x =
      ∫ y in Set.Ioi ℓ, dirichletKernelRight ℓ κ x y * F y := by rfl

theorem neumannResolventRight_def (ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    neumannResolventRight ℓ κ F x =
      ∫ y in Set.Ioi ℓ, neumannKernelRight ℓ κ x y * F y := by rfl

theorem dirichletResolventLeft_def (ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    dirichletResolventLeft ℓ κ F x =
      ∫ y in Set.Iio (-ℓ), dirichletKernelLeft ℓ κ x y * F y := by rfl

theorem neumannResolventLeft_def (ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    neumannResolventLeft ℓ κ F x =
      ∫ y in Set.Iio (-ℓ), neumannKernelLeft ℓ κ x y * F y := by rfl

theorem dirichletResolvent_eq_right {ℓ κ x : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (F : ℝ → ℝ) :
    dirichletResolvent ℓ κ F x = dirichletResolventRight ℓ κ F x := by
  simp only [dirichletResolvent]; split_ifs <;> [rfl; linarith]

theorem dirichletResolvent_eq_left {ℓ κ x : ℝ} (hℓ : 0 < ℓ) (hx : x ≤ -ℓ) (F : ℝ → ℝ) :
    dirichletResolvent ℓ κ F x = dirichletResolventLeft ℓ κ F x := by
  simp only [dirichletResolvent]; split_ifs <;> [linarith; rfl]

theorem neumannResolvent_eq_right {ℓ κ x : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (F : ℝ → ℝ) :
    neumannResolvent ℓ κ F x = neumannResolventRight ℓ κ F x := by
  simp only [neumannResolvent]; split_ifs <;> [rfl; linarith]

theorem neumannResolvent_eq_left {ℓ κ x : ℝ} (hℓ : 0 < ℓ) (hx : x ≤ -ℓ) (F : ℝ → ℝ) :
    neumannResolvent ℓ κ F x = neumannResolventLeft ℓ κ F x := by
  simp only [neumannResolvent]; split_ifs <;> [linarith; rfl]

/-! ### Reflection Symmetry Between Left and Right Half-Lines -/

theorem dirichletKernelLeft_eq_right (ℓ κ x y : ℝ) :
    dirichletKernelLeft ℓ κ x y = dirichletKernelRight ℓ κ (-x) (-y) := by
  simp only [dirichletKernelLeft_def, dirichletKernelRight_def]
  rw [show -x - -y = -(x - y) by ring, abs_neg]; congr 3; ring

theorem neumannKernelLeft_eq_right (ℓ κ x y : ℝ) :
    neumannKernelLeft ℓ κ x y = neumannKernelRight ℓ κ (-x) (-y) := by
  simp only [neumannKernelLeft_def, neumannKernelRight_def]
  rw [show -x - -y = -(x - y) by ring, abs_neg]; congr 3; ring

private theorem setIntegral_Iio_neg_eq_Ioi (ℓ : ℝ) (g : ℝ → ℝ) :
    ∫ y in Set.Iio (-ℓ), g (-y) = ∫ u in Set.Ioi ℓ, g u := by
  rw [MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic, integral_comp_neg_Iic, neg_neg]

theorem dirichletResolventLeft_eq_right (ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    dirichletResolventLeft ℓ κ F x = dirichletResolventRight ℓ κ (fun u => F (-u)) (-x) := by
  rw [dirichletResolventLeft_def, dirichletResolventRight_def,
    ← setIntegral_Iio_neg_eq_Ioi ℓ (fun u => dirichletKernelRight ℓ κ (-x) u * F (-u))]
  congr 1; ext y; simp [dirichletKernelLeft_eq_right]

theorem neumannResolventLeft_eq_right (ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    neumannResolventLeft ℓ κ F x = neumannResolventRight ℓ κ (fun u => F (-u)) (-x) := by
  rw [neumannResolventLeft_def, neumannResolventRight_def,
    ← setIntegral_Iio_neg_eq_Ioi ℓ (fun u => neumannKernelRight ℓ κ (-x) u * F (-u))]
  congr 1; ext y; simp [neumannKernelLeft_eq_right]

/-! ### Internal Decomposition and Derivatives on the Right Half-Line -/

private theorem continuousOn_comp_neg {ℓ : ℝ} {F : ℝ → ℝ} (h : ContinuousOn F (Set.Iic (-ℓ))) :
    ContinuousOn (fun u => F (-u)) (Set.Ici ℓ) :=
  h.comp continuousOn_neg (fun _ hu => neg_le_neg hu)

private theorem tendsto_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-(c * x))) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp <|
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id).congr (fun x => by dsimp; ring)

private def rightKernel (σ ℓ κ x y : ℝ) : ℝ :=
  (1 / (2 * κ)) * (Real.exp (-|x - y| / κ) + σ * Real.exp (-(x + y - 2 * ℓ) / κ))

private def rightResolvent (σ ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioi ℓ, rightKernel σ ℓ κ x y * F y

private theorem dirichletResolventRight_eq_right (ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    dirichletResolventRight ℓ κ F x = rightResolvent (-1) ℓ κ F x := by
  simp only [dirichletResolventRight_def, rightResolvent, dirichletKernelRight_def, rightKernel]
  congr 1; ext y; ring

private theorem neumannResolventRight_eq_right (ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    neumannResolventRight ℓ κ F x = rightResolvent 1 ℓ κ F x := by
  simp only [neumannResolventRight_def, rightResolvent, neumannKernelRight_def, rightKernel]
  congr 1; ext y; ring

private theorem integrableOn_exp_neg_div_mul {ℓ κ a M : ℝ} (hκ : 0 < κ) (ha : ℓ ≤ a)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    IntegrableOn (fun y => Real.exp (-y / κ) * F y) (Set.Ioi a) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr hκ)) a).const_mul M).mono'
    ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_id.neg.div_const κ)).continuousOn.mul
      (hcont.mono (fun _ hy => le_trans ha (le_of_lt hy)))).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      show -y / κ = -(1 / κ) * y by ring, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbdd y (le_trans ha (le_of_lt hy)))
      (le_of_lt (Real.exp_pos _))

private theorem setIntegral_Ioi_sub_interval {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : ℓ ≤ x)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    (∫ y in Set.Ioi x, Real.exp (-y / κ) * F y) =
      (∫ y in Set.Ioi ℓ, Real.exp (-y / κ) * F y) - ∫ y in ℓ..x, Real.exp (-y / κ) * F y := by
  have hi_ioc : IntegrableOn (fun y => Real.exp (-y / κ) * F y) (Set.Ioc ℓ x) := by
    refine (ContinuousOn.intervalIntegrable ?_).1
    rw [Set.uIcc_of_le hx]
    exact (Real.continuous_exp.comp (continuous_id.neg.div_const κ)).continuousOn.mul
      (hcont.mono (fun _ hy => hy.1))
  have h := MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    hi_ioc (integrableOn_exp_neg_div_mul hκ hx hcont hbdd)
  rw [Set.Ioc_union_Ioi_eq_Ioi hx, ← intervalIntegral.integral_of_le hx] at h; linarith

private def rightResolventExpr (σ ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * κ)) *
    (Real.exp (-x / κ) *
        ((∫ y in ℓ..x, Real.exp (y / κ) * F y) +
          σ * Real.exp (2 * ℓ / κ) * (∫ y in Set.Ioi ℓ, Real.exp (-y / κ) * F y)) +
      Real.exp (x / κ) *
        ((∫ y in Set.Ioi ℓ, Real.exp (-y / κ) * F y) -
          ∫ y in ℓ..x, Real.exp (-y / κ) * F y))

private def rightResolventDerivExpr (σ ℓ κ : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * κ ^ 2)) *
    (-Real.exp (-x / κ) *
        ((∫ y in ℓ..x, Real.exp (y / κ) * F y) +
          σ * Real.exp (2 * ℓ / κ) * (∫ y in Set.Ioi ℓ, Real.exp (-y / κ) * F y)) +
      Real.exp (x / κ) *
        ((∫ y in Set.Ioi ℓ, Real.exp (-y / κ) * F y) -
          ∫ y in ℓ..x, Real.exp (-y / κ) * F y))

private theorem rightResolvent_eq_expr {σ ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : ℓ ≤ x)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    rightResolvent σ ℓ κ F x = rightResolventExpr σ ℓ κ F x := by
  have hint_exp := integrableOn_exp_neg_div_mul hκ le_rfl hcont hbdd
  have hint_ioc_pos : IntegrableOn (fun y => Real.exp (y / κ) * F y) (Set.Ioc ℓ x) := by
    refine (ContinuousOn.intervalIntegrable ?_).1; rw [Set.uIcc_of_le hx]
    exact (Real.continuous_exp.comp (continuous_id.div_const κ)).continuousOn.mul
      (hcont.mono (fun _ hy => hy.1))
  have hint_ioi_x := integrableOn_exp_neg_div_mul hκ hx hcont hbdd
  have hle : ∀ y ∈ Set.Ioc ℓ x, Real.exp (-|x - y| / κ) * F y =
      Real.exp (-x / κ) * (Real.exp (y / κ) * F y) := fun y hy => by
    rw [abs_of_nonneg (by linarith [hy.2] : 0 ≤ x - y),
      show -(x - y) / κ = -x / κ + y / κ by ring, Real.exp_add, mul_assoc]
  have hge : ∀ y ∈ Set.Ioi x, Real.exp (-|x - y| / κ) * F y =
      Real.exp (x / κ) * (Real.exp (-y / κ) * F y) := fun y hy => by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.out] : 0 ≤ y - x),
      show -(y - x) / κ = x / κ + -y / κ by ring, Real.exp_add, mul_assoc]
  have href : ∀ y, σ * Real.exp (-(x + y - 2 * ℓ) / κ) * F y =
      (σ * Real.exp (-x / κ) * Real.exp (2 * ℓ / κ)) * (Real.exp (-y / κ) * F y) := fun y => by
    rw [show -(x + y - 2 * ℓ) / κ = -x / κ + 2 * ℓ / κ + -y / κ by ring,
      Real.exp_add, Real.exp_add]; ring
  have hint_abs_ioc : IntegrableOn (fun y => Real.exp (-|x - y| / κ) * F y) (Set.Ioc ℓ x) :=
    IntegrableOn.congr_fun (hint_ioc_pos.const_mul _) (fun y hy => (hle y hy).symm)
      measurableSet_Ioc
  have hint_abs_ioi : IntegrableOn (fun y => Real.exp (-|x - y| / κ) * F y) (Set.Ioi x) :=
    IntegrableOn.congr_fun (hint_ioi_x.const_mul _) (fun y hy => (hge y hy).symm) measurableSet_Ioi
  have hint_abs : IntegrableOn (fun y => Real.exp (-|x - y| / κ) * F y) (Set.Ioi ℓ) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx]; exact hint_abs_ioc.union hint_abs_ioi
  have hterm1 : (∫ y in Set.Ioi ℓ, Real.exp (-|x - y| / κ) * F y) =
      Real.exp (-x / κ) * (∫ y in ℓ..x, Real.exp (y / κ) * F y) +
        Real.exp (x / κ) * (∫ y in Set.Ioi x, Real.exp (-y / κ) * F y) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx,
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        hint_abs_ioc hint_abs_ioi,
      intervalIntegral.integral_of_le hx, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul]
    congr 1
    · exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hle
    · exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hge
  have hint_ref : IntegrableOn (fun y => σ * Real.exp (-(x + y - 2 * ℓ) / κ) * F y) (Set.Ioi ℓ) :=
    IntegrableOn.congr_fun (hint_exp.const_mul _) (fun y _ => (href y).symm) measurableSet_Ioi
  have hterm2 : (∫ y in Set.Ioi ℓ, σ * Real.exp (-(x + y - 2 * ℓ) / κ) * F y) =
      Real.exp (-x / κ) * (σ * Real.exp (2 * ℓ / κ) *
        (∫ y in Set.Ioi ℓ, Real.exp (-y / κ) * F y)) := by
    rw [← mul_assoc, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ => by
      rw [href y]; ring
  rw [rightResolvent, rightResolventExpr]
  have hfun : (fun y => rightKernel σ ℓ κ x y * F y) = (fun y => (1 / (2 * κ)) *
      (Real.exp (-|x - y| / κ) * F y + σ * Real.exp (-(x + y - 2 * ℓ) / κ) * F y)) := by
    ext y; simp only [rightKernel]; ring
  rw [hfun, MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint_abs hint_ref,
    hterm1, hterm2, setIntegral_Ioi_sub_interval hκ hx hcont hbdd]; ring

private theorem hasDerivAt_exp_div (κ x : ℝ) :
    HasDerivAt (fun t => Real.exp (t / κ)) (Real.exp (x / κ) * (1 / κ)) x :=
  (Real.hasDerivAt_exp _).comp x (by simpa using (hasDerivAt_id x).div_const κ)

private theorem hasDerivAt_exp_neg_div (κ x : ℝ) :
    HasDerivAt (fun t => Real.exp (-t / κ)) (Real.exp (-x / κ) * (-1 / κ)) x :=
  (Real.hasDerivAt_exp _).comp x (by simpa [neg_div] using (hasDerivAt_id x).neg.div_const κ)

private theorem hasDerivAt_intervalIntegral_Ici {ℓ x : ℝ} (hx : ℓ < x) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici ℓ)) :
    HasDerivAt (fun t => ∫ y in ℓ..t, g y) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (by apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le (le_of_lt hx)]
        exact hg.mono (fun _ hy => hy.1))
    ((hg.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hg.continuousAt (Ici_mem_nhds hx))

private theorem hasDerivWithinAt_rightResolventExpr_bdy {σ ℓ κ : ℝ} (hκ : 0 < κ)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) :
    HasDerivWithinAt (rightResolventExpr σ ℓ κ F) (rightResolventDerivExpr σ ℓ κ F ℓ)
      (Set.Ici ℓ) ℓ := by
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  set C := ∫ y in Set.Ioi ℓ, Real.exp (-y / κ) * F y
  have hcp : ContinuousOn (fun y => Real.exp (y / κ) * F y) (Set.Ici ℓ) :=
    (Real.continuous_exp.comp (continuous_id.div_const κ)).continuousOn.mul hcont
  have hcn : ContinuousOn (fun y => Real.exp (-y / κ) * F y) (Set.Ici ℓ) :=
    (Real.continuous_exp.comp (continuous_id.neg.div_const κ)).continuousOn.mul hcont
  have hA : HasDerivWithinAt (fun t => ∫ y in ℓ..t, Real.exp (y / κ) * F y)
      (Real.exp (ℓ / κ) * F ℓ) (Set.Ici ℓ) ℓ :=
    intervalIntegral.integral_hasDerivWithinAt_right (by simp)
      ((hcp.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi ℓ)
      ((hcp.continuousWithinAt le_rfl).mono Set.Ioi_subset_Ici_self)
  have hB : HasDerivWithinAt (fun t => ∫ y in ℓ..t, Real.exp (-y / κ) * F y)
      (Real.exp (-ℓ / κ) * F ℓ) (Set.Ici ℓ) ℓ :=
    intervalIntegral.integral_hasDerivWithinAt_right (by simp)
      ((hcn.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi ℓ)
      ((hcn.continuousWithinAt le_rfl).mono Set.Ioi_subset_Ici_self)
  have hcomb := (((hasDerivAt_exp_neg_div κ ℓ).hasDerivWithinAt.fun_mul
      (hA.add_const (σ * Real.exp (2 * ℓ / κ) * C))).fun_add
    ((hasDerivAt_exp_div κ ℓ).hasDerivWithinAt.fun_mul (hB.const_sub C))).const_mul (1 / (2 * κ))
  refine hcomb.congr_deriv ?_
  have he : Real.exp (-(ℓ / κ)) * Real.exp (ℓ / κ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [rightResolventDerivExpr, C, neg_div]
  rw [show Real.exp (ℓ / κ) * -(Real.exp (-(ℓ / κ)) * F ℓ) =
      -((Real.exp (-(ℓ / κ)) * Real.exp (ℓ / κ)) * F ℓ) by ring,
    show Real.exp (-(ℓ / κ)) * (Real.exp (ℓ / κ) * F ℓ) =
      (Real.exp (-(ℓ / κ)) * Real.exp (ℓ / κ)) * F ℓ by ring, he]
  field_simp [hκ0]; ring

private theorem hasDerivAt_rightResolventExpr {σ ℓ κ x : ℝ} (hκ : 0 < κ) (hx : ℓ < x)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) :
    HasDerivAt (rightResolventExpr σ ℓ κ F) (rightResolventDerivExpr σ ℓ κ F x) x := by
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  set C := ∫ y in Set.Ioi ℓ, Real.exp (-y / κ) * F y
  have hA := hasDerivAt_intervalIntegral_Ici (g := fun y => Real.exp (y / κ) * F y) hx
    ((Real.continuous_exp.comp (continuous_id.div_const κ)).continuousOn.mul hcont)
  have hB := hasDerivAt_intervalIntegral_Ici (g := fun y => Real.exp (-y / κ) * F y) hx
    ((Real.continuous_exp.comp (continuous_id.neg.div_const κ)).continuousOn.mul hcont)
  have hcomb := (((hasDerivAt_exp_neg_div κ x).fun_mul
      (hA.add_const (σ * Real.exp (2 * ℓ / κ) * C))).fun_add
    ((hasDerivAt_exp_div κ x).fun_mul (hB.const_sub C))).const_mul (1 / (2 * κ))
  refine hcomb.congr_deriv ?_
  have he : Real.exp (-(x / κ)) * Real.exp (x / κ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [rightResolventDerivExpr, C, neg_div]
  rw [show Real.exp (x / κ) * -(Real.exp (-(x / κ)) * F x) =
      -((Real.exp (-(x / κ)) * Real.exp (x / κ)) * F x) by ring,
    show Real.exp (-(x / κ)) * (Real.exp (x / κ) * F x) =
      (Real.exp (-(x / κ)) * Real.exp (x / κ)) * F x by ring, he]
  field_simp [hκ0]; ring

private theorem hasDerivAt_rightResolvent {σ ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : ℓ < x)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    HasDerivAt (rightResolvent σ ℓ κ F) (rightResolventDerivExpr σ ℓ κ F x) x :=
  (hasDerivAt_rightResolventExpr hκ hx hcont).congr_of_eventuallyEq <|
    Filter.eventually_of_mem (Ici_mem_nhds hx) fun _ ht => rightResolvent_eq_expr hκ ht hcont hbdd

private theorem hasDerivAt_rightResolventDerivExpr {σ ℓ κ x : ℝ} (hκ : 0 < κ) (hx : ℓ < x)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) :
    HasDerivAt (rightResolventDerivExpr σ ℓ κ F)
      ((rightResolventExpr σ ℓ κ F x - F x) / κ ^ 2) x := by
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  set C := ∫ y in Set.Ioi ℓ, Real.exp (-y / κ) * F y
  have hA := hasDerivAt_intervalIntegral_Ici (g := fun y => Real.exp (y / κ) * F y) hx
    ((Real.continuous_exp.comp (continuous_id.div_const κ)).continuousOn.mul hcont)
  have hB := hasDerivAt_intervalIntegral_Ici (g := fun y => Real.exp (-y / κ) * F y) hx
    ((Real.continuous_exp.comp (continuous_id.neg.div_const κ)).continuousOn.mul hcont)
  have hcomb := (((hasDerivAt_exp_neg_div κ x).fun_neg.fun_mul
      (hA.add_const (σ * Real.exp (2 * ℓ / κ) * C))).fun_add
    ((hasDerivAt_exp_div κ x).fun_mul (hB.const_sub C))).const_mul (1 / (2 * κ ^ 2))
  refine hcomb.congr_deriv ?_
  have he : Real.exp (-(x / κ)) * Real.exp (x / κ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [rightResolventExpr, C, neg_div]
  rw [show Real.exp (x / κ) * -(Real.exp (-(x / κ)) * F x) =
      -((Real.exp (-(x / κ)) * Real.exp (x / κ)) * F x) by ring,
    show -Real.exp (-(x / κ)) * (Real.exp (x / κ) * F x) =
      -((Real.exp (-(x / κ)) * Real.exp (x / κ)) * F x) by ring, he]
  field_simp [hκ0]; ring

private theorem hasDerivAt_deriv_rightResolvent {σ ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : ℓ < x)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    HasDerivAt (deriv (rightResolvent σ ℓ κ F))
      ((rightResolvent σ ℓ κ F x - F x) / κ ^ 2) x := by
  have h1 := hasDerivAt_rightResolventDerivExpr (σ := σ) hκ hx hcont
  rw [← rightResolvent_eq_expr hκ (le_of_lt hx) hcont hbdd] at h1
  exact h1.congr_of_eventuallyEq <| Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ ht =>
    (hasDerivAt_rightResolvent hκ ht hcont hbdd).deriv

private theorem continuousOn_rightResolvent {σ ℓ κ M : ℝ} (hκ : 0 < κ) {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    ContinuousOn (rightResolvent σ ℓ κ F) (Set.Ici ℓ) := by
  intro x hx
  have hc : ContinuousWithinAt (rightResolventExpr σ ℓ κ F) (Set.Ici ℓ) x := by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact (hasDerivWithinAt_rightResolventExpr_bdy hκ hcont).continuousWithinAt
    · exact (hasDerivAt_rightResolventExpr hκ hlt hcont).continuousAt.continuousWithinAt
  exact hc.congr (fun _ ht => rightResolvent_eq_expr hκ ht hcont hbdd)
    (rightResolvent_eq_expr hκ hx hcont hbdd)

/-! ### Boundary Values, Continuity, and Neumann Boundary Derivative -/

theorem dirichletResolventRight_at_boundary (ℓ κ : ℝ) (F : ℝ → ℝ) :
    dirichletResolventRight ℓ κ F ℓ = 0 := by
  rw [dirichletResolventRight_def]
  have hzero : ∫ y in Set.Ioi ℓ, dirichletKernelRight ℓ κ ℓ y * F y =
      ∫ _ in Set.Ioi ℓ, (0 : ℝ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    simp only [dirichletKernelRight_def]
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy.out), show ℓ + y - 2 * ℓ = y - ℓ by ring]; ring
  rw [hzero, MeasureTheory.integral_zero]

theorem dirichletResolventLeft_at_boundary (ℓ κ : ℝ) (F : ℝ → ℝ) :
    dirichletResolventLeft ℓ κ F (-ℓ) = 0 := by
  rw [dirichletResolventLeft_eq_right, neg_neg]; exact dirichletResolventRight_at_boundary ℓ κ _

theorem neumannResolventRight_at_boundary (ℓ κ : ℝ) (F : ℝ → ℝ) :
    neumannResolventRight ℓ κ F ℓ =
      (1 / κ) * ∫ y in Set.Ioi ℓ, Real.exp (-(y - ℓ) / κ) * F y := by
  rw [neumannResolventRight_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  simp only [neumannKernelRight_def]
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy.out), show ℓ + y - 2 * ℓ = y - ℓ by ring]; ring

theorem neumannResolventLeft_at_boundary (ℓ κ : ℝ) (F : ℝ → ℝ) :
    neumannResolventLeft ℓ κ F (-ℓ) =
      (1 / κ) * ∫ y in Set.Iio (-ℓ), Real.exp ((y + ℓ) / κ) * F y := by
  rw [neumannResolventLeft_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Iio fun y hy => ?_
  simp only [neumannKernelLeft_def]
  rw [abs_of_pos (by linarith [hy.out] : 0 < -ℓ - y),
    show -(-ℓ - y) / κ = (y + ℓ) / κ by ring, show -ℓ + y + 2 * ℓ = y + ℓ by ring]; ring

theorem continuousOn_dirichletResolventRight {ℓ κ M : ℝ} (hκ : 0 < κ) {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    ContinuousOn (dirichletResolventRight ℓ κ F) (Set.Ici ℓ) :=
  (continuousOn_rightResolvent (σ := -1) hκ hcont hbdd).congr
    fun t _ => dirichletResolventRight_eq_right ℓ κ F t

theorem continuousOn_neumannResolventRight {ℓ κ M : ℝ} (hκ : 0 < κ) {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    ContinuousOn (neumannResolventRight ℓ κ F) (Set.Ici ℓ) :=
  (continuousOn_rightResolvent (σ := 1) hκ hcont hbdd).congr
    fun t _ => neumannResolventRight_eq_right ℓ κ F t

theorem continuousOn_dirichletResolventLeft {ℓ κ M : ℝ} (hκ : 0 < κ) {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Iic (-ℓ))) (hbdd : ∀ y ≤ -ℓ, |F y| ≤ M) :
    ContinuousOn (dirichletResolventLeft ℓ κ F) (Set.Iic (-ℓ)) :=
  ((continuousOn_dirichletResolventRight hκ (continuousOn_comp_neg hcont)
      (fun u hu => hbdd (-u) (by linarith))).comp (continuousOn_neg (s := Set.Iic (-ℓ)))
    (fun _ hx => le_neg.mp hx)).congr (fun x _ => dirichletResolventLeft_eq_right ℓ κ F x)

theorem continuousOn_neumannResolventLeft {ℓ κ M : ℝ} (hκ : 0 < κ) {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Iic (-ℓ))) (hbdd : ∀ y ≤ -ℓ, |F y| ≤ M) :
    ContinuousOn (neumannResolventLeft ℓ κ F) (Set.Iic (-ℓ)) :=
  ((continuousOn_neumannResolventRight hκ (continuousOn_comp_neg hcont)
      (fun u hu => hbdd (-u) (by linarith))).comp (continuousOn_neg (s := Set.Iic (-ℓ)))
    (fun _ hx => le_neg.mp hx)).congr (fun x _ => neumannResolventLeft_eq_right ℓ κ F x)

/-- The right-hand derivative of the Neumann resolvent `R_1 F` vanishes at `x = ℓ`. -/
theorem hasDerivWithinAt_neumannResolventRight_boundary {ℓ κ M : ℝ} (hκ : 0 < κ) {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    HasDerivWithinAt (neumannResolventRight ℓ κ F) 0 (Set.Ici ℓ) ℓ := by
  have h1 := hasDerivWithinAt_rightResolventExpr_bdy (σ := 1) hκ hcont
  have hval : rightResolventDerivExpr 1 ℓ κ F ℓ = 0 := by
    simp only [rightResolventDerivExpr, intervalIntegral.integral_same, zero_add, sub_zero, one_mul]
    have hexp : Real.exp (-ℓ / κ) * Real.exp (2 * ℓ / κ) = Real.exp (ℓ / κ) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination -(1 / (2 * κ ^ 2)) * (∫ y in Set.Ioi ℓ, Real.exp (-y / κ) * F y) * hexp
  rw [hval] at h1
  refine h1.congr (fun t ht => ?_) ?_
  · rw [neumannResolventRight_eq_right]; exact rightResolvent_eq_expr hκ ht hcont hbdd
  · rw [neumannResolventRight_eq_right]; exact rightResolvent_eq_expr hκ le_rfl hcont hbdd

/-- The left-hand derivative of the Neumann resolvent `R_1 F` vanishes at `x = -ℓ`. -/
theorem hasDerivWithinAt_neumannResolventLeft_boundary {ℓ κ M : ℝ} (hκ : 0 < κ) {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Iic (-ℓ))) (hbdd : ∀ y ≤ -ℓ, |F y| ≤ M) :
    HasDerivWithinAt (neumannResolventLeft ℓ κ F) 0 (Set.Iic (-ℓ)) (-ℓ) := by
  have hR' : HasDerivWithinAt (neumannResolventRight ℓ κ (fun u => F (-u))) 0
      (Set.Ici ℓ) (-(-ℓ)) := by
    simpa using hasDerivWithinAt_neumannResolventRight_boundary hκ (continuousOn_comp_neg hcont)
      (fun u hu => hbdd (-u) (by linarith))
  have hcomp := hR'.comp (-ℓ) ((hasDerivAt_neg (-ℓ)).hasDerivWithinAt (s := Set.Iic (-ℓ)))
    (fun _ hx => le_neg.mp hx)
  simp only [zero_mul] at hcomp
  exact hcomp.congr (fun x _ => neumannResolventLeft_eq_right ℓ κ F x)
    (neumannResolventLeft_eq_right ℓ κ F (-ℓ))

/-! ### First Derivatives and Second-Order Helmholtz Equations -/

/-- Explicit first derivative of `dirichletResolventRight ℓ κ F` on `E_+ = (ℓ, ∞)`. -/
theorem hasDerivAt_dirichletResolventRight {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : ℓ < x)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    HasDerivAt (dirichletResolventRight ℓ κ F)
      ((1 / (2 * κ ^ 2)) *
        (-Real.exp (-x / κ) *
            ((∫ y in ℓ..x, Real.exp (y / κ) * F y) -
              Real.exp (2 * ℓ / κ) * (∫ y in Set.Ioi ℓ, Real.exp (-y / κ) * F y)) +
          Real.exp (x / κ) *
            ((∫ y in Set.Ioi ℓ, Real.exp (-y / κ) * F y) -
              ∫ y in ℓ..x, Real.exp (-y / κ) * F y))) x := by
  rw [show dirichletResolventRight ℓ κ F = rightResolvent (-1) ℓ κ F from
    funext (dirichletResolventRight_eq_right ℓ κ F)]
  exact (hasDerivAt_rightResolvent hκ hx hcont hbdd).congr_deriv
    (by simp only [rightResolventDerivExpr]; ring)

/-- Explicit first derivative of `neumannResolventRight ℓ κ F` on `E_+ = (ℓ, ∞)`. -/
theorem hasDerivAt_neumannResolventRight {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : ℓ < x)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    HasDerivAt (neumannResolventRight ℓ κ F)
      ((1 / (2 * κ ^ 2)) *
        (-Real.exp (-x / κ) *
            ((∫ y in ℓ..x, Real.exp (y / κ) * F y) +
              Real.exp (2 * ℓ / κ) * (∫ y in Set.Ioi ℓ, Real.exp (-y / κ) * F y)) +
          Real.exp (x / κ) *
            ((∫ y in Set.Ioi ℓ, Real.exp (-y / κ) * F y) -
              ∫ y in ℓ..x, Real.exp (-y / κ) * F y))) x := by
  rw [show neumannResolventRight ℓ κ F = rightResolvent 1 ℓ κ F from
    funext (neumannResolventRight_eq_right ℓ κ F)]
  exact (hasDerivAt_rightResolvent hκ hx hcont hbdd).congr_deriv
    (by simp only [rightResolventDerivExpr]; ring)

/-- First derivative of `dirichletResolventLeft ℓ κ F` on `E_- = (-∞, -ℓ)`. -/
theorem hasDerivAt_dirichletResolventLeft {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : x < -ℓ)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Iic (-ℓ))) (hbdd : ∀ y ≤ -ℓ, |F y| ≤ M) :
    HasDerivAt (dirichletResolventLeft ℓ κ F)
      (-deriv (dirichletResolventRight ℓ κ (fun u => F (-u))) (-x)) x := by
  have hR := hasDerivAt_dirichletResolventRight hκ (by linarith : ℓ < -x)
    (continuousOn_comp_neg hcont) (fun u hu => hbdd (-u) (by linarith))
  rw [show dirichletResolventLeft ℓ κ F =
      (dirichletResolventRight ℓ κ (fun u => F (-u))) ∘ Neg.neg from
    funext (dirichletResolventLeft_eq_right ℓ κ F)]
  simpa [hR.deriv] using hR.comp x (hasDerivAt_neg x)

/-- First derivative of `neumannResolventLeft ℓ κ F` on `E_- = (-∞, -ℓ)`. -/
theorem hasDerivAt_neumannResolventLeft {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : x < -ℓ)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Iic (-ℓ))) (hbdd : ∀ y ≤ -ℓ, |F y| ≤ M) :
    HasDerivAt (neumannResolventLeft ℓ κ F)
      (-deriv (neumannResolventRight ℓ κ (fun u => F (-u))) (-x)) x := by
  have hR := hasDerivAt_neumannResolventRight hκ (by linarith : ℓ < -x)
    (continuousOn_comp_neg hcont) (fun u hu => hbdd (-u) (by linarith))
  rw [show neumannResolventLeft ℓ κ F =
      (neumannResolventRight ℓ κ (fun u => F (-u))) ∘ Neg.neg from
    funext (neumannResolventLeft_eq_right ℓ κ F)]
  simpa [hR.deriv] using hR.comp x (hasDerivAt_neg x)

/-- Second derivative of `dirichletResolventRight ℓ κ F` on `E_+ = (ℓ, ∞)`. -/
theorem hasDerivAt_deriv_dirichletResolventRight {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : ℓ < x)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    HasDerivAt (deriv (dirichletResolventRight ℓ κ F))
      ((dirichletResolventRight ℓ κ F x - F x) / κ ^ 2) x := by
  rw [show dirichletResolventRight ℓ κ F = rightResolvent (-1) ℓ κ F from
    funext (dirichletResolventRight_eq_right ℓ κ F)]
  exact hasDerivAt_deriv_rightResolvent hκ hx hcont hbdd

/-- Second derivative of `neumannResolventRight ℓ κ F` on `E_+ = (ℓ, ∞)`. -/
theorem hasDerivAt_deriv_neumannResolventRight {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : ℓ < x)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    HasDerivAt (deriv (neumannResolventRight ℓ κ F))
      ((neumannResolventRight ℓ κ F x - F x) / κ ^ 2) x := by
  rw [show neumannResolventRight ℓ κ F = rightResolvent 1 ℓ κ F from
    funext (neumannResolventRight_eq_right ℓ κ F)]
  exact hasDerivAt_deriv_rightResolvent hκ hx hcont hbdd

/-- Second derivative of `dirichletResolventLeft ℓ κ F` on `E_- = (-∞, -ℓ)`. -/
theorem hasDerivAt_deriv_dirichletResolventLeft {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : x < -ℓ)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Iic (-ℓ))) (hbdd : ∀ y ≤ -ℓ, |F y| ≤ M) :
    HasDerivAt (deriv (dirichletResolventLeft ℓ κ F))
      ((dirichletResolventLeft ℓ κ F x - F x) / κ ^ 2) x := by
  have hR2 := hasDerivAt_deriv_dirichletResolventRight hκ (by linarith : ℓ < -x)
    (continuousOn_comp_neg hcont) (fun u hu => hbdd (-u) (by linarith))
  refine (((hR2.comp x (hasDerivAt_neg x)).neg).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Iio_mem_nhds hx) fun _ ht =>
      (hasDerivAt_dirichletResolventLeft hκ ht hcont hbdd).deriv)).congr_deriv ?_
  rw [← dirichletResolventLeft_eq_right, neg_neg]; ring

/-- Second derivative of `neumannResolventLeft ℓ κ F` on `E_- = (-∞, -ℓ)`. -/
theorem hasDerivAt_deriv_neumannResolventLeft {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : x < -ℓ)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Iic (-ℓ))) (hbdd : ∀ y ≤ -ℓ, |F y| ≤ M) :
    HasDerivAt (deriv (neumannResolventLeft ℓ κ F))
      ((neumannResolventLeft ℓ κ F x - F x) / κ ^ 2) x := by
  have hR2 := hasDerivAt_deriv_neumannResolventRight hκ (by linarith : ℓ < -x)
    (continuousOn_comp_neg hcont) (fun u hu => hbdd (-u) (by linarith))
  refine (((hR2.comp x (hasDerivAt_neg x)).neg).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Iio_mem_nhds hx) fun _ ht =>
      (hasDerivAt_neumannResolventLeft hκ ht hcont hbdd).deriv)).congr_deriv ?_
  rw [← neumannResolventLeft_eq_right, neg_neg]; ring

/-- Helmholtz equation `(1 - κ² ∂_x²)(R_0 F) = F` on `E_+ = (ℓ, ∞)`. -/
theorem helmholtz_dirichletResolventRight {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : ℓ < x)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    dirichletResolventRight ℓ κ F x -
        κ ^ 2 * deriv (deriv (dirichletResolventRight ℓ κ F)) x = F x := by
  rw [(hasDerivAt_deriv_dirichletResolventRight hκ hx hcont hbdd).deriv]
  field_simp [ne_of_gt hκ]; ring

/-- Helmholtz equation `(1 - κ² ∂_x²)(R_1 F) = F` on `E_+ = (ℓ, ∞)`. -/
theorem helmholtz_neumannResolventRight {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : ℓ < x)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    neumannResolventRight ℓ κ F x -
        κ ^ 2 * deriv (deriv (neumannResolventRight ℓ κ F)) x = F x := by
  rw [(hasDerivAt_deriv_neumannResolventRight hκ hx hcont hbdd).deriv]
  field_simp [ne_of_gt hκ]; ring

/-- Helmholtz equation `(1 - κ² ∂_x²)(R_0 F) = F` on `E_- = (-∞, -ℓ)`. -/
theorem helmholtz_dirichletResolventLeft {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : x < -ℓ)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Iic (-ℓ))) (hbdd : ∀ y ≤ -ℓ, |F y| ≤ M) :
    dirichletResolventLeft ℓ κ F x -
        κ ^ 2 * deriv (deriv (dirichletResolventLeft ℓ κ F)) x = F x := by
  rw [(hasDerivAt_deriv_dirichletResolventLeft hκ hx hcont hbdd).deriv]
  field_simp [ne_of_gt hκ]; ring

/-- Helmholtz equation `(1 - κ² ∂_x²)(R_1 F) = F` on `E_- = (-∞, -ℓ)`. -/
theorem helmholtz_neumannResolventLeft {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : x < -ℓ)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Iic (-ℓ))) (hbdd : ∀ y ≤ -ℓ, |F y| ≤ M) :
    neumannResolventLeft ℓ κ F x -
        κ ^ 2 * deriv (deriv (neumannResolventLeft ℓ κ F)) x = F x := by
  rw [(hasDerivAt_deriv_neumannResolventLeft hκ hx hcont hbdd).deriv]
  field_simp [ne_of_gt hκ]; ring

/-! ### Uniform `L^∞` Bounds -/

private theorem neumannResolventRight_const_one {ℓ κ x : ℝ} (hκ : 0 < κ) (hx : ℓ ≤ x) :
    neumannResolventRight ℓ κ (fun _ => 1) x = 1 := by
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  rw [neumannResolventRight_eq_right,
    rightResolvent_eq_expr hκ hx continuousOn_const (M := 1) (fun _ _ => by norm_num)]
  simp only [rightResolventExpr, mul_one]
  have hi_pos : IntervalIntegrable (fun y => Real.exp (y / κ)) volume ℓ x :=
    (Real.continuous_exp.comp (continuous_id.div_const κ)).intervalIntegrable ℓ x
  have hi_neg : IntervalIntegrable (fun y => Real.exp (-y / κ)) volume ℓ x :=
    (Real.continuous_exp.comp (continuous_id.neg.div_const κ)).intervalIntegrable ℓ x
  have hpos : ∫ y in ℓ..x, Real.exp (y / κ) = κ * (Real.exp (x / κ) - Real.exp (ℓ / κ)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => ((hasDerivAt_exp_div κ y).const_mul κ).congr_deriv (by field_simp [hκ0])) hi_pos]
    ring
  have hneg : ∫ y in ℓ..x, Real.exp (-y / κ) = κ * (Real.exp (-ℓ / κ) - Real.exp (-x / κ)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => ((hasDerivAt_exp_neg_div κ y).const_mul (-κ)).congr_deriv (by field_simp [hκ0]))
      hi_neg]; ring
  have himp : ∫ y in Set.Ioi ℓ, Real.exp (-y / κ) = κ * Real.exp (-ℓ / κ) := by
    have hfun : (fun y => Real.exp (-y / κ)) = (fun y => Real.exp (-(1 / κ) * y)) := by
      ext y; congr 1; ring
    rw [hfun, integral_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr hκ)) ℓ,
      show -(1 / κ) * ℓ = -ℓ / κ by ring]; field_simp [hκ0]
  rw [hpos, hneg, himp]
  have he1 : Real.exp (-(x / κ)) * Real.exp (x / κ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he2 : Real.exp (2 * ℓ / κ) * Real.exp (-(ℓ / κ)) = Real.exp (ℓ / κ) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [neg_div]; field_simp [hκ0]
  linear_combination 2 * he1 + Real.exp (-(x / κ)) * he2

private theorem integrableOn_neumannKernelRight {ℓ κ x : ℝ} (hκ : 0 < κ) (hx : ℓ ≤ x) :
    IntegrableOn (fun y => neumannKernelRight ℓ κ x y) (Set.Ioi ℓ) := by
  have hint_exp := integrableOn_exp_neg_div_mul (ℓ := ℓ) (a := ℓ) hκ le_rfl (F := fun _ => (1 : ℝ))
    continuousOn_const (M := 1) (fun _ _ => by norm_num)
  have hint_ioi_x := integrableOn_exp_neg_div_mul (ℓ := ℓ) (a := x) hκ hx (F := fun _ => (1 : ℝ))
    continuousOn_const (M := 1) (fun _ _ => by norm_num)
  have hint_ioc : IntegrableOn (fun y => Real.exp (-|x - y| / κ)) (Set.Ioc ℓ x) :=
    ((Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).abs.neg.div_const κ)).intervalIntegrable ℓ x).1
  have hint_ioi : IntegrableOn (fun y => Real.exp (-|x - y| / κ)) (Set.Ioi x) := by
    refine IntegrableOn.congr_fun (hint_ioi_x.const_mul (Real.exp (x / κ)))
      (fun y hy => ?_) measurableSet_Ioi
    rw [mul_one, abs_sub_comm, abs_of_nonneg (by linarith [hy.out] : 0 ≤ y - x),
      show -(y - x) / κ = x / κ + -y / κ by ring, Real.exp_add]
  have hint1 : IntegrableOn (fun y => Real.exp (-|x - y| / κ)) (Set.Ioi ℓ) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx]; exact hint_ioc.union hint_ioi
  have hint2 : IntegrableOn (fun y => Real.exp (-(x + y - 2 * ℓ) / κ)) (Set.Ioi ℓ) := by
    refine IntegrableOn.congr_fun (hint_exp.const_mul (Real.exp ((2 * ℓ - x) / κ)))
      (fun y _ => ?_) measurableSet_Ioi
    rw [mul_one, show -(x + y - 2 * ℓ) / κ = (2 * ℓ - x) / κ + -y / κ by ring, Real.exp_add]
  exact (hint1.add hint2).const_mul (1 / (2 * κ))

private theorem abs_rightKernel_le {σ ℓ κ x y : ℝ} (hκ : 0 < κ) (hσ : |σ| ≤ 1) :
    |rightKernel σ ℓ κ x y| ≤ neumannKernelRight ℓ κ x y := by
  simp only [rightKernel, neumannKernelRight_def]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * κ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc |Real.exp (-|x - y| / κ) + σ * Real.exp (-(x + y - 2 * ℓ) / κ)|
      ≤ |Real.exp (-|x - y| / κ)| + |σ * Real.exp (-(x + y - 2 * ℓ) / κ)| := abs_add_le _ _
    _ = Real.exp (-|x - y| / κ) + |σ| * Real.exp (-(x + y - 2 * ℓ) / κ) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-|x - y| / κ) + 1 * Real.exp (-(x + y - 2 * ℓ) / κ) := by gcongr
    _ = Real.exp (-|x - y| / κ) + Real.exp (-(x + y - 2 * ℓ) / κ) := by ring

private theorem abs_rightResolvent_le {σ ℓ κ x M : ℝ} (hκ : 0 < κ) (hσ : |σ| ≤ 1)
    (hx : ℓ ≤ x) {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ))
    (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    |rightResolvent σ ℓ κ F x| ≤ M := by
  rw [rightResolvent]
  have hintK := (integrableOn_neumannKernelRight (ℓ := ℓ) hκ hx).mul_const M
  have hpt : ∀ y ∈ Set.Ioi ℓ, ‖rightKernel σ ℓ κ x y * F y‖ ≤ neumannKernelRight ℓ κ x y * M := by
    intro y hy; rw [Real.norm_eq_abs, abs_mul]
    have hK := abs_rightKernel_le (ℓ := ℓ) (x := x) (y := y) hκ hσ
    exact mul_le_mul hK (hbdd y (le_of_lt hy.out)) (abs_nonneg _) (le_trans (abs_nonneg _) hK)
  have hle : |∫ y in Set.Ioi ℓ, rightKernel σ ℓ κ x y * F y| ≤
      ∫ y in Set.Ioi ℓ, neumannKernelRight ℓ κ x y * M := by
    calc |∫ y in Set.Ioi ℓ, rightKernel σ ℓ κ x y * F y|
        = ‖∫ y in Set.Ioi ℓ, rightKernel σ ℓ κ x y * F y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y in Set.Ioi ℓ, ‖rightKernel σ ℓ κ x y * F y‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ y in Set.Ioi ℓ, neumannKernelRight ℓ κ x y * M := by
          refine MeasureTheory.setIntegral_mono_on ?_ hintK measurableSet_Ioi hpt
          refine hintK.mono' ?_ (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
                                    rw [norm_norm]; exact hpt y hy)
          refine (ContinuousOn.norm (ContinuousOn.mul ?_
            (hcont.mono (fun _ hy => le_of_lt hy)))).aestronglyMeasurable measurableSet_Ioi
          refine continuousOn_const.mul (ContinuousOn.add ?_ (continuousOn_const.mul ?_))
          · exact (Real.continuous_exp.comp
              ((continuous_const.sub continuous_id).abs.neg.div_const κ)).continuousOn
          · exact (Real.continuous_exp.comp
              (((continuous_const.add continuous_id).sub continuous_const).neg.div_const
                κ)).continuousOn
  have hM_eq : ∫ y in Set.Ioi ℓ, neumannKernelRight ℓ κ x y * M = M := by
    rw [MeasureTheory.integral_mul_const]
    have h1 := neumannResolventRight_const_one (ℓ := ℓ) hκ hx
    simp only [neumannResolventRight_def, mul_one] at h1; rw [h1, one_mul]
  linarith

theorem abs_dirichletResolventRight_le {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : ℓ ≤ x)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    |dirichletResolventRight ℓ κ F x| ≤ M := by
  rw [dirichletResolventRight_eq_right]; exact abs_rightResolvent_le hκ (by norm_num) hx hcont hbdd

theorem abs_neumannResolventRight_le {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : ℓ ≤ x)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ)) (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) :
    |neumannResolventRight ℓ κ F x| ≤ M := by
  rw [neumannResolventRight_eq_right]; exact abs_rightResolvent_le hκ (by norm_num) hx hcont hbdd

theorem abs_dirichletResolventLeft_le {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : x ≤ -ℓ)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Iic (-ℓ))) (hbdd : ∀ y ≤ -ℓ, |F y| ≤ M) :
    |dirichletResolventLeft ℓ κ F x| ≤ M := by
  rw [dirichletResolventLeft_eq_right]
  exact abs_dirichletResolventRight_le hκ (by linarith) (continuousOn_comp_neg hcont)
    (fun u hu => hbdd (-u) (by linarith))

theorem abs_neumannResolventLeft_le {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : x ≤ -ℓ)
    {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Iic (-ℓ))) (hbdd : ∀ y ≤ -ℓ, |F y| ≤ M) :
    |neumannResolventLeft ℓ κ F x| ≤ M := by
  rw [neumannResolventLeft_eq_right]
  exact abs_neumannResolventRight_le hκ (by linarith) (continuousOn_comp_neg hcont)
    (fun u hu => hbdd (-u) (by linarith))

/-! ### Uniqueness of Bounded Homogeneous Solutions on Half-Lines -/

private theorem const_on_Ioi_of_hasDerivAt_zero {ℓ : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x > ℓ, HasDerivAt g 0 x) : ∀ x > ℓ, g x = g (ℓ + 1) := by
  intro x hx
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => by
      rcases le_total (ℓ + 1) x with hle | hle
      · rw [Set.uIcc_of_le hle] at hy; exact hg y (by linarith [hy.1])
      · rw [Set.uIcc_of_ge hle] at hy; exact hg y (by linarith [hy.1]))
    (continuous_const.intervalIntegrable (ℓ + 1) x)
  rw [intervalIntegral.integral_zero] at hftc; linarith

/-- Any bounded `C²` solution to `w - κ² w'' = 0` on `E_+ = (ℓ, ∞)` that is continuous up to `ℓ`
is uniquely given by `w(x) = w(ℓ) exp(-(x - ℓ) / κ)`. -/
theorem helmholtz_homog_unique_right {ℓ κ : ℝ} (hκ : 0 < κ) {w w' : ℝ → ℝ}
    (hcont : ContinuousOn w (Set.Ici ℓ))
    (hode : ∀ x > ℓ, HasDerivAt w (w' x) x ∧ HasDerivAt w' (w x / κ ^ 2) x)
    (hbdd : ∃ M, ∀ x ≥ ℓ, |w x| ≤ M) :
    ∀ x ≥ ℓ, w x = w ℓ * Real.exp (-(x - ℓ) / κ) := by
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  let p : ℝ → ℝ := fun x => Real.exp (-x / κ) * (w' x + w x / κ)
  have hp_const : ∀ x > ℓ, p x = p (ℓ + 1) := const_on_Ioi_of_hasDerivAt_zero fun x hx => by
    obtain ⟨hw, hw'⟩ := hode x hx
    exact ((hasDerivAt_exp_neg_div κ x).fun_mul (hw'.fun_add (hw.div_const κ))).congr_deriv
      (by field_simp [hκ0]; ring)
  generalize p (ℓ + 1) = C at hp_const
  let q : ℝ → ℝ := fun x => Real.exp (x / κ) * w x - (κ * C / 2) * Real.exp (2 * x / κ)
  have hq_const : ∀ x > ℓ, q x = q (ℓ + 1) := const_on_Ioi_of_hasDerivAt_zero fun x hx => by
    obtain ⟨hw, _⟩ := hode x hx
    have hE2 : HasDerivAt (fun t => Real.exp (2 * t / κ)) (Real.exp (2 * x / κ) * (2 / κ)) x :=
      (Real.hasDerivAt_exp _).comp x (by simpa using ((hasDerivAt_id x).const_mul 2).div_const κ)
    refine (((hasDerivAt_exp_div κ x).fun_mul hw).fun_sub
      (hE2.const_mul (κ * C / 2))).congr_deriv ?_
    have hC_mul : C * Real.exp (2 * x / κ) = Real.exp (x / κ) * (w' x + w x / κ) := by
      rw [← hp_const x hx]
      calc Real.exp (-x / κ) * (w' x + w x / κ) * Real.exp (2 * x / κ)
          = (Real.exp (2 * x / κ) * Real.exp (-x / κ)) * (w' x + w x / κ) := by ring
        _ = Real.exp (x / κ) * (w' x + w x / κ) := by rw [← Real.exp_add]; congr 2; ring
    rw [show κ * C / 2 * (Real.exp (2 * x / κ) * (2 / κ)) = C * Real.exp (2 * x / κ) by
      field_simp [hκ0], hC_mul]; field_simp [hκ0]; ring
  generalize q (ℓ + 1) = A at hq_const
  have hC_zero : C = 0 := by
    obtain ⟨M, hM⟩ := hbdd
    have h_eq : ∀ᶠ x in atTop,
        w x * Real.exp (-x / κ) = A * Real.exp (-2 * x / κ) + κ * C / 2 := by
      filter_upwards [eventually_gt_atTop ℓ] with x hx
      have hmul := congrArg (fun z => z * Real.exp (-2 * x / κ)) (hq_const x hx)
      have he1 : Real.exp (x / κ) * Real.exp (-2 * x / κ) = Real.exp (-x / κ) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (2 * x / κ) * Real.exp (-2 * x / κ) = 1 := by
        rw [← Real.exp_add, show 2 * x / κ + -2 * x / κ = 0 by ring, Real.exp_zero]
      dsimp only [q] at hmul; linear_combination hmul - w x * he1 + (κ * C / 2) * he2
    have ht1 : Tendsto (fun x : ℝ => Real.exp (-x / κ)) atTop (nhds 0) :=
      (tendsto_exp_neg_mul (one_div_pos.mpr hκ)).congr (fun x => by congr 1; ring)
    have ht2 : Tendsto (fun x : ℝ => Real.exp (-2 * x / κ)) atTop (nhds 0) :=
      (tendsto_exp_neg_mul (div_pos two_pos hκ)).congr (fun x => by congr 1; ring)
    have ht_lhs : Tendsto (fun x : ℝ => w x * Real.exp (-x / κ)) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using ht1.const_mul |M|)
      filter_upwards [eventually_ge_atTop ℓ] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (le_trans (hM x hx) (le_abs_self M))
        (le_of_lt (Real.exp_pos _))
    have ht_rhs : Tendsto (fun x : ℝ => A * Real.exp (-2 * x / κ) + κ * C / 2)
        atTop (nhds (κ * C / 2)) := by simpa using (ht2.const_mul A).add_const (κ * C / 2)
    have hlim : κ * C / 2 = 0 := tendsto_nhds_unique ht_rhs (ht_lhs.congr' h_eq)
    exact (mul_eq_zero.mp (by linarith : κ * C = 0)).resolve_left hκ0
  have hw_Ioi : ∀ x > ℓ, w x = A * Real.exp (-x / κ) := by
    intro x hx; have hqx := hq_const x hx
    dsimp only [q] at hqx; rw [hC_zero, mul_zero, zero_div, zero_mul, sub_zero] at hqx
    have hmul := congrArg (fun z => z * Real.exp (-x / κ)) hqx
    have he : Real.exp (x / κ) * Real.exp (-x / κ) = 1 := by
      rw [← Real.exp_add, show x / κ + -x / κ = 0 by ring, Real.exp_zero]
    linear_combination hmul - w x * he
  have hw_bdy : w ℓ = A * Real.exp (-ℓ / κ) :=
    tendsto_nhds_unique ((hcont.continuousWithinAt le_rfl).mono Set.Ioi_subset_Ici_self)
      (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_id.neg.div_const κ))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => (hw_Ioi x hx).symm))
  intro x hx
  have hformula : w x = A * Real.exp (-x / κ) :=
    (eq_or_lt_of_le hx).elim (fun h => h ▸ hw_bdy) (hw_Ioi x)
  rw [hformula, hw_bdy, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Symmetric uniqueness of bounded solutions to `w - κ² w'' = 0` on `E_- = (-∞, -ℓ)`. -/
theorem helmholtz_homog_unique_left {ℓ κ : ℝ} (hκ : 0 < κ) {w w' : ℝ → ℝ}
    (hcont : ContinuousOn w (Set.Iic (-ℓ)))
    (hode : ∀ x < -ℓ, HasDerivAt w (w' x) x ∧ HasDerivAt w' (w x / κ ^ 2) x)
    (hbdd : ∃ M, ∀ x ≤ -ℓ, |w x| ≤ M) :
    ∀ x ≤ -ℓ, w x = w (-ℓ) * Real.exp ((x + ℓ) / κ) := by
  have hv_ode : ∀ u > ℓ, HasDerivAt (w ∘ Neg.neg) (-w' (-u)) u ∧
      HasDerivAt (fun t => -w' (-t)) ((w ∘ Neg.neg) u / κ ^ 2) u := fun u hu => by
    obtain ⟨hw, hw'⟩ := hode (-u) (by linarith)
    refine ⟨by simpa using hw.comp u (hasDerivAt_neg u), ?_⟩
    have h1 := (hw'.comp u (hasDerivAt_neg u)).neg
    have hfun : -(w' ∘ Neg.neg) = fun t => -w' (-t) := rfl
    rw [hfun] at h1; simpa using h1
  obtain ⟨M, hM⟩ := hbdd
  have huniq := helmholtz_homog_unique_right hκ (continuousOn_comp_neg hcont) hv_ode
    ⟨M, fun u hu => hM (-u) (by linarith)⟩
  intro x hx; have h := huniq (-x) (by linarith)
  simp only [neg_neg] at h; rw [h]; congr 2; ring

/-! ### Commutation Identity `R_0 (∂_x F) = ∂_x (R_1 F)` (Section 2.2, L403) -/

private theorem ibp_Ioi_exp_neg {ℓ κ a M : ℝ} (hκ : 0 < κ) (ha : ℓ ≤ a)
    {F F' : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici ℓ))
    (hderiv : ∀ y > ℓ, HasDerivAt F (F' y) y) (hcont' : ContinuousOn F' (Set.Ici ℓ))
    (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) (hbdd' : ∀ y ≥ ℓ, |F' y| ≤ M) :
    ∫ y in Set.Ioi a, Real.exp (-y / κ) * F' y =
      (1 / κ) * (∫ y in Set.Ioi a, Real.exp (-y / κ) * F y) - Real.exp (-a / κ) * F a := by
  have hintF := integrableOn_exp_neg_div_mul hκ ha hcont hbdd
  have hintF' := integrableOn_exp_neg_div_mul hκ ha hcont' hbdd'
  have hftc : ∀ T ≥ a,
      ∫ y in a..T, ((-1 / κ) * (Real.exp (-y / κ) * F y) + Real.exp (-y / κ) * F' y) =
        Real.exp (-T / κ) * F T - Real.exp (-a / κ) * F a := fun T hT => by
    have hce : ContinuousOn (fun y => Real.exp (-y / κ)) (Set.Icc a T) :=
      (Real.continuous_exp.comp (continuous_id.neg.div_const κ)).continuousOn
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      (hce.mul (hcont.mono (fun _ hy => le_trans ha hy.1)))
      (fun y hy => ((hasDerivAt_exp_neg_div κ y).fun_mul
        (hderiv y (lt_of_le_of_lt ha hy.1))).congr_deriv (by ring))
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hT]
        exact (continuousOn_const.mul (hce.mul (hcont.mono (fun _ hy => le_trans ha hy.1)))).add
          (hce.mul (hcont'.mono (fun _ hy => le_trans ha hy.1)))))
  have ht_lhs := MeasureTheory.intervalIntegral_tendsto_integral_Ioi a
    ((hintF.const_mul (-1 / κ)).add hintF') tendsto_id
  have ht_exp : Tendsto (fun T : ℝ => Real.exp (-T / κ)) atTop (nhds 0) :=
    (tendsto_exp_neg_mul (one_div_pos.mpr hκ)).congr (fun T => by congr 1; ring)
  have ht_FT : Tendsto (fun T : ℝ => Real.exp (-T / κ) * F T) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using ht_exp.const_mul |M|)
    filter_upwards [eventually_ge_atTop ℓ] with T hT
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (le_trans (hbdd T hT) (le_abs_self M))
      (le_of_lt (Real.exp_pos _))
  have ht_rhs : Tendsto (fun T => Real.exp (-T / κ) * F T - Real.exp (-a / κ) * F a)
      atTop (nhds (-Real.exp (-a / κ) * F a)) := by
    simpa [zero_sub] using ht_FT.sub_const (Real.exp (-a / κ) * F a)
  have heq : ∫ y in Set.Ioi a,
      ((-1 / κ) * (Real.exp (-y / κ) * F y) + Real.exp (-y / κ) * F' y) =
      -Real.exp (-a / κ) * F a :=
    tendsto_nhds_unique ht_lhs (ht_rhs.congr'
      (Filter.eventually_of_mem (eventually_ge_atTop a) fun T hT => (hftc T hT).symm))
  rw [MeasureTheory.integral_add (hintF.const_mul (-1 / κ)) hintF',
    MeasureTheory.integral_const_mul, neg_div] at heq; linarith

/-- Commutation identity `R_0 (∂_x F) = ∂_x (R_1 F)` on `E_+ = (ℓ, ∞)` (Section 2.2, L403). -/
theorem dirichletResolventRight_deriv_eq_deriv_neumannResolventRight
    {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : ℓ < x) {F F' : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Ici ℓ)) (hderiv : ∀ y > ℓ, HasDerivAt F (F' y) y)
    (hcont' : ContinuousOn F' (Set.Ici ℓ))
    (hbdd : ∀ y ≥ ℓ, |F y| ≤ M) (hbdd' : ∀ y ≥ ℓ, |F' y| ≤ M) :
    dirichletResolventRight ℓ κ F' x = deriv (neumannResolventRight ℓ κ F) x := by
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  rw [(hasDerivAt_neumannResolventRight hκ hx hcont hbdd).deriv,
    dirichletResolventRight_eq_right,
    rightResolvent_eq_expr hκ (le_of_lt hx) hcont' hbdd']
  simp only [rightResolventExpr]
  have hibp_pos : ∫ y in ℓ..x, Real.exp (y / κ) * F' y =
      Real.exp (x / κ) * F x - Real.exp (ℓ / κ) * F ℓ -
        (1 / κ) * ∫ y in ℓ..x, Real.exp (y / κ) * F y := by
    have hce : ContinuousOn (fun y => Real.exp (y / κ)) (Set.Icc ℓ x) :=
      (Real.continuous_exp.comp (continuous_id.div_const κ)).continuousOn
    have hi1 : IntervalIntegrable (fun y => (1 / κ) * (Real.exp (y / κ) * F y)) volume ℓ x := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le (le_of_lt hx)]
      exact continuousOn_const.mul (hce.mul (hcont.mono (fun _ hy => hy.1)))
    have hi2 : IntervalIntegrable (fun y => Real.exp (y / κ) * F' y) volume ℓ x := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le (le_of_lt hx)]
      exact hce.mul (hcont'.mono (fun _ hy => hy.1))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hx)
      (hce.mul (hcont.mono (fun _ hy => hy.1)))
      (fun y hy => ((hasDerivAt_exp_div κ y).fun_mul (hderiv y hy.1)).congr_deriv (by ring))
      (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hftc
    simp only [Pi.mul_apply] at hftc; linarith
  rw [← setIntegral_Ioi_sub_interval hκ (le_of_lt hx) hcont' hbdd',
    ← setIntegral_Ioi_sub_interval hκ (le_of_lt hx) hcont hbdd,
    hibp_pos, ibp_Ioi_exp_neg hκ le_rfl hcont hderiv hcont' hbdd hbdd',
    ibp_Ioi_exp_neg hκ (le_of_lt hx) hcont hderiv hcont' hbdd hbdd']
  have he2 : Real.exp (2 * ℓ / κ) * Real.exp (-(ℓ / κ)) = Real.exp (ℓ / κ) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [neg_div]; field_simp [hκ0]
  linear_combination κ * F ℓ * Real.exp (-(x / κ)) * he2

/-- Commutation identity `R_0 (∂_x F) = ∂_x (R_1 F)` on `E_- = (-∞, -ℓ)` (Section 2.2, L403). -/
theorem dirichletResolventLeft_deriv_eq_deriv_neumannResolventLeft
    {ℓ κ x M : ℝ} (hκ : 0 < κ) (hx : x < -ℓ) {F F' : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Iic (-ℓ))) (hderiv : ∀ y < -ℓ, HasDerivAt F (F' y) y)
    (hcont' : ContinuousOn F' (Set.Iic (-ℓ)))
    (hbdd : ∀ y ≤ -ℓ, |F y| ≤ M) (hbdd' : ∀ y ≤ -ℓ, |F' y| ≤ M) :
    dirichletResolventLeft ℓ κ F' x = deriv (neumannResolventLeft ℓ κ F) x := by
  have hderiv_ref : ∀ u > ℓ, HasDerivAt (F ∘ Neg.neg) (-F' (-u)) u := fun u hu => by
    simpa using (hderiv (-u) (by linarith)).comp u (hasDerivAt_neg u)
  have hcomm := dirichletResolventRight_deriv_eq_deriv_neumannResolventRight hκ
    (by linarith : ℓ < -x) (continuousOn_comp_neg hcont) hderiv_ref
    (continuousOn_comp_neg hcont').neg (fun u hu => hbdd (-u) (by linarith))
    (fun u hu => by rw [abs_neg]; exact hbdd' (-u) (by linarith))
  rw [(hasDerivAt_neumannResolventLeft hκ hx hcont hbdd).deriv, ← hcomm,
    dirichletResolventLeft_eq_right, dirichletResolventRight_def, dirichletResolventRight_def,
    ← MeasureTheory.integral_neg]
  congr 1; ext y; ring

end Papers.arxiv_2307_01749
