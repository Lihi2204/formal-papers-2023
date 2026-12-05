module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Amit Acharya, "Hidden
   convexity in the heat, linear transport, and Euler's rigid body equations: A computational
   approach", arXiv:2304.09418 (v1), https://arxiv.org/abs/2304.09418. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Dual Variational Formulation and Uniqueness of the Heat Equation

This module formalizes the dual variational formulation and uniqueness theory of the
one-dimensional linear heat equation in Lean under standard Lean axioms, together with the shared
space-time partial derivative and iterated interval-integration calculus on `[0, L] × [0, T]`.

## Main declarations

- `Papers.«arxiv-2304.09418».partialX`, `Papers.«arxiv-2304.09418».partialT`,
  `Papers.«arxiv-2304.09418».partialXX`, `Papers.«arxiv-2304.09418».partialTT`,
  `Papers.«arxiv-2304.09418».partialXT`, `Papers.«arxiv-2304.09418».partialTX`,
  `Papers.«arxiv-2304.09418».partialXT_eq_partialTX`,
  `Papers.«arxiv-2304.09418».eq_zero_on_Icc_of_eq_zero_on_Ioo`: space-time partial derivative API,
  Schwarz mixed-partial symmetry, and interior-to-closure vanishing on `[0, L] × [0, T]`.
- `Papers.«arxiv-2304.09418».IsPrimalHeatFirstOrder`,
  `Papers.«arxiv-2304.09418».heatPreDualIntegrand`, `Papers.«arxiv-2304.09418».heatPotential`,
  `Papers.«arxiv-2304.09418».heatDtPTheta`, `Papers.«arxiv-2304.09418».heatDtPPi`,
  `Papers.«arxiv-2304.09418».heatPreDual_stationary_iff_dtp`,
  `Papers.«arxiv-2304.09418».IsDualHeatSolution`,
  `Papers.«arxiv-2304.09418».isDualHeatSolution_iff_isPrimalHeatFirstOrder`,
  `Papers.«arxiv-2304.09418».dualHeatQuadForm`, `Papers.«arxiv-2304.09418».dualHeatGradMatrix`:
  primal first-order heat system, pre-dual integrand, quadratic potential, dual-to-primal (DtP)
  mappings, dual second-order PDE equivalence, and degenerate-elliptic principal quadratic form.
- `Papers.«arxiv-2304.09418».spatial_ibp`, `Papers.«arxiv-2304.09418».temporal_ibp`,
  `Papers.«arxiv-2304.09418».swap_double_integral`, `Papers.«arxiv-2304.09418».double_spatial_ibp`,
  `Papers.«arxiv-2304.09418».double_temporal_ibp`,
  `Papers.«arxiv-2304.09418».eq_zero_on_Icc_of_intervalIntegral_eq_zero`: reusable space-time
  integration-by-parts, Fubini swap, and nonnegative integral vanishing lemmas.
- `Papers.«arxiv-2304.09418».dualHeatUnconstrainedWeakIdentity`,
  `Papers.«arxiv-2304.09418».IsAdmissibleDualHeatPairBC`,
  `Papers.«arxiv-2304.09418».dualHeatDiff_pointwise_and_backwardHeat`,
  `Papers.«arxiv-2304.09418».dualHeatSliceEnergy`,
  `Papers.«arxiv-2304.09418».hasDerivAt_dualHeatSliceEnergy`,
  `Papers.«arxiv-2304.09418».dualHeatSolution_unique`: unconstrained 7-term weak identity,
  admissible lateral/initial/terminal boundary conditions, backward heat equation and slice energy
  monotonicity, and formal uniqueness of smooth dual solutions on `[0, L] × [0, T]`.

## Source correspondence

- Section 2 (`\label{eq:primal_ht}`, `\label{eq:L_trans}`, `\label{eq:heat_H}`, `\label{eq:DtP}`,
  `\label{eq:pre_S}`, `\label{eq:dual_heat_pde}`): primal first-order heat system, Legendre-type
  stationarity, DtP mappings, dual PDE system, and degenerate ellipticity.
- Subsection 2.1 (`\label{heat_unique}`, `\label{eq:weak_dual_heat}`, `\label{eq:heat_unique}`):
  unconstrained weak identity, backward heat reduction, slice energy monotonicity, and uniqueness.

-/

public section

noncomputable section

namespace Papers.arxiv_2304_09418

/-! ### Space-Time Partial Derivative API -/

/-- Spatial partial derivative $\partial_x f(x, t)$ of a space-time scalar field $f(x, t)$. -/
def partialX (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun x' ↦ f x' t) x

/-- Temporal partial derivative $\partial_t f(x, t)$ of a space-time scalar field $f(x, t)$. -/
def partialT (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun t' ↦ f x t') t

/-- Second spatial partial derivative $\partial_{xx} f = \partial_x (\partial_x f)$. -/
def partialXX (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := partialX (partialX f)

/-- Second temporal partial derivative $\partial_{tt} f = \partial_t (\partial_t f)$. -/
def partialTT (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := partialT (partialT f)

/-- Mixed space-time partial derivative $\partial_{xt} f = \partial_x (\partial_t f)$. -/
def partialXT (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := partialX (partialT f)

/-- Mixed time-space partial derivative $\partial_{tx} f = \partial_t (\partial_x f)$. -/
def partialTX (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := partialT (partialX f)

/-- Definitional unfolding of `partialX` as a function. -/
theorem partialX_def (f : ℝ → ℝ → ℝ) : partialX f = fun x t ↦ deriv (fun x' ↦ f x' t) x := by rfl

/-- Definitional unfolding of `partialT` as a function. -/
theorem partialT_def (f : ℝ → ℝ → ℝ) : partialT f = fun x t ↦ deriv (fun t' ↦ f x t') t := by rfl

/-- Definitional unfolding of `partialXX` as iterated `partialX`. -/
theorem partialXX_def (f : ℝ → ℝ → ℝ) : partialXX f = partialX (partialX f) := by rfl

/-- Definitional unfolding of `partialTT` as iterated `partialT`. -/
theorem partialTT_def (f : ℝ → ℝ → ℝ) : partialTT f = partialT (partialT f) := by rfl

/-- Definitional unfolding of `partialXT` as `partialX (partialT f)`. -/
theorem partialXT_def (f : ℝ → ℝ → ℝ) : partialXT f = partialX (partialT f) := by rfl

/-- Definitional unfolding of `partialTX` as `partialT (partialX f)`. -/
theorem partialTX_def (f : ℝ → ℝ → ℝ) : partialTX f = partialT (partialX f) := by rfl

/-- Pointwise evaluation of `partialX`. -/
@[simp, grind =]
theorem partialX_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX f x t = deriv (fun x' ↦ f x' t) x := by rfl

/-- Pointwise evaluation of `partialT`. -/
@[simp, grind =]
theorem partialT_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT f x t = deriv (fun t' ↦ f x t') t := by rfl

/-- Pointwise evaluation of `partialXX`. -/
@[simp, grind =]
theorem partialXX_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXX f x t = partialX (partialX f) x t := by rfl

/-- Pointwise evaluation of `partialTT`. -/
@[simp, grind =]
theorem partialTT_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialTT f x t = partialT (partialT f) x t := by rfl

/-- Pointwise evaluation of `partialXT`. -/
@[simp, grind =]
theorem partialXT_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXT f x t = partialX (partialT f) x t := by rfl

/-- Pointwise evaluation of `partialTX`. -/
@[simp, grind =]
theorem partialTX_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialTX f x t = partialT (partialX f) x t := by rfl

/-- If `x' ↦ f x' t` has derivative `d` at `x`, then `partialX f x t = d`. -/
theorem partialX_eq_of_hasDerivAt {f : ℝ → ℝ → ℝ} {x t d : ℝ}
    (h : HasDerivAt (fun x' ↦ f x' t) d x) : partialX f x t = d := h.deriv

/-- If `t' ↦ f x t'` has derivative `d` at `t`, then `partialT f x t = d`. -/
theorem partialT_eq_of_hasDerivAt {f : ℝ → ℝ → ℝ} {x t d : ℝ}
    (h : HasDerivAt (fun t' ↦ f x t') d t) : partialT f x t = d := h.deriv

/-- Spatial partial derivative of a field constant in space. -/
theorem partialX_const (g : ℝ → ℝ) (x t : ℝ) : partialX (fun _ t' ↦ g t') x t = 0 :=
  deriv_const x (g t)

/-- Temporal partial derivative of a field constant in time. -/
theorem partialT_const (g : ℝ → ℝ) (x t : ℝ) : partialT (fun x' _ ↦ g x') x t = 0 :=
  deriv_const t (g x)

/-- Spatial partial derivative commutes with scalar multiplication by a constant. -/
theorem partialX_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX (fun x' t' ↦ c * f x' t') x t = c * partialX f x t := deriv_const_mul_field c

/-- Temporal partial derivative commutes with scalar multiplication by a constant. -/
theorem partialT_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT (fun x' t' ↦ c * f x' t') x t = c * partialT f x t := deriv_const_mul_field c

/-- Spatial partial derivative commutes with negation. -/
theorem partialX_neg (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX (fun x' t' ↦ -f x' t') x t = -partialX f x t := by
  simpa only [neg_one_mul] using partialX_const_mul (-1) f x t

/-- Temporal partial derivative commutes with negation. -/
theorem partialT_neg (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT (fun x' t' ↦ -f x' t') x t = -partialT f x t := by
  simpa only [neg_one_mul] using partialT_const_mul (-1) f x t

/-- Spatial partial derivative of a sum of spatially differentiable fields. -/
theorem partialX_add {f g : ℝ → ℝ → ℝ} {x t : ℝ}
    (hf : DifferentiableAt ℝ (fun x' ↦ f x' t) x) (hg : DifferentiableAt ℝ (fun x' ↦ g x' t) x) :
    partialX (fun x' t' ↦ f x' t' + g x' t') x t = partialX f x t + partialX g x t :=
  deriv_add hf hg

/-- Temporal partial derivative of a sum of temporally differentiable fields. -/
theorem partialT_add {f g : ℝ → ℝ → ℝ} {x t : ℝ}
    (hf : DifferentiableAt ℝ (fun t' ↦ f x t') t) (hg : DifferentiableAt ℝ (fun t' ↦ g x t') t) :
    partialT (fun x' t' ↦ f x' t' + g x' t') x t = partialT f x t + partialT g x t :=
  deriv_add hf hg

/-- Spatial partial derivative of a difference of spatially differentiable fields. -/
theorem partialX_sub {f g : ℝ → ℝ → ℝ} {x t : ℝ}
    (hf : DifferentiableAt ℝ (fun x' ↦ f x' t) x) (hg : DifferentiableAt ℝ (fun x' ↦ g x' t) x) :
    partialX (fun x' t' ↦ f x' t' - g x' t') x t = partialX f x t - partialX g x t :=
  deriv_sub hf hg

/-- Temporal partial derivative of a difference of temporally differentiable fields. -/
theorem partialT_sub {f g : ℝ → ℝ → ℝ} {x t : ℝ}
    (hf : DifferentiableAt ℝ (fun t' ↦ f x t') t) (hg : DifferentiableAt ℝ (fun t' ↦ g x t') t) :
    partialT (fun x' t' ↦ f x' t' - g x' t') x t = partialT f x t - partialT g x t :=
  deriv_sub hf hg

private theorem partialX_eq_fderiv {f : ℝ → ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n (Function.uncurry f)) (hn : 1 ≤ n) (x t : ℝ) :
    partialX f x t = fderiv ℝ (Function.uncurry f) (x, t) (1, 0) := by
  have hdf := (hf.of_le hn).differentiable one_ne_zero (x, t)
  have hcomp := hdf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  exact (by simpa [Function.comp_def] using hcomp : HasDerivAt (fun x' ↦ f x' t) _ x).deriv

private theorem partialT_eq_fderiv {f : ℝ → ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n (Function.uncurry f)) (hn : 1 ≤ n) (x t : ℝ) :
    partialT f x t = fderiv ℝ (Function.uncurry f) (x, t) (0, 1) := by
  have hdf := (hf.of_le hn).differentiable one_ne_zero (x, t)
  have hcomp := hdf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  exact (by simpa [Function.comp_def] using hcomp : HasDerivAt (fun t' ↦ f x t') _ t).deriv

/-- Every $C^1$ space-time field has spatial derivative `partialX f x t` at `x`. -/
theorem hasDerivAt_partialX {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) (x t : ℝ) :
    HasDerivAt (fun x' ↦ f x' t) (partialX f x t) x := by
  have hdf := hf.differentiable one_ne_zero (x, t)
  have hcomp := hdf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  rw [partialX_eq_fderiv hf le_rfl x t]
  simpa [Function.comp_def] using hcomp

/-- Every $C^1$ space-time field has temporal derivative `partialT f x t` at `t`. -/
theorem hasDerivAt_partialT {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) (x t : ℝ) :
    HasDerivAt (fun t' ↦ f x t') (partialT f x t) t := by
  have hdf := hf.differentiable one_ne_zero (x, t)
  have hcomp := hdf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  rw [partialT_eq_fderiv hf le_rfl x t]
  simpa [Function.comp_def] using hcomp

/-- Spatial differentiability at `(x, t)` for any $C^1$ space-time field. -/
theorem differentiableAt_partialX_arg {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (x t : ℝ) : DifferentiableAt ℝ (fun x' ↦ f x' t) x :=
  (hasDerivAt_partialX hf x t).differentiableAt

/-- Temporal differentiability at `(x, t)` for any $C^1$ space-time field. -/
theorem differentiableAt_partialT_arg {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (x t : ℝ) : DifferentiableAt ℝ (fun t' ↦ f x t') t :=
  (hasDerivAt_partialT hf x t).differentiableAt

/-- If `Function.uncurry f` is $C^{m+1}$, then `Function.uncurry (partialX f)` is $C^m$. -/
theorem contDiff_uncurry_partialX {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m + 1) (Function.uncurry f)) :
    ContDiff ℝ m (Function.uncurry (partialX f)) := by
  convert (hf.fderiv_right (m := m) le_rfl).clm_apply (contDiff_const (c := ((1 : ℝ), (0 : ℝ))))
    using 1
  ext ⟨x, t⟩
  exact partialX_eq_fderiv hf (by exact_mod_cast Nat.le_add_left 1 m) x t

/-- If `Function.uncurry f` is $C^{m+1}$, then `Function.uncurry (partialT f)` is $C^m$. -/
theorem contDiff_uncurry_partialT {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m + 1) (Function.uncurry f)) :
    ContDiff ℝ m (Function.uncurry (partialT f)) := by
  convert (hf.fderiv_right (m := m) le_rfl).clm_apply (contDiff_const (c := ((0 : ℝ), (1 : ℝ))))
    using 1
  ext ⟨x, t⟩
  exact partialT_eq_fderiv hf (by exact_mod_cast Nat.le_add_left 1 m) x t

/-- Continuity of `Function.uncurry (partialX f)` when `Function.uncurry f` is $C^1$. -/
theorem continuous_uncurry_partialX {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (Function.uncurry (partialX f)) :=
  contDiff_zero.mp (contDiff_uncurry_partialX (m := 0) (by simpa using hf))

/-- Continuity of `Function.uncurry (partialT f)` when `Function.uncurry f` is $C^1$. -/
theorem continuous_uncurry_partialT {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (Function.uncurry (partialT f)) :=
  contDiff_zero.mp (contDiff_uncurry_partialT (m := 0) (by simpa using hf))

/-- If `Function.uncurry f` is $C^2$, then `Function.uncurry (partialX f)` is $C^1$. -/
theorem contDiff_one_uncurry_partialX {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (partialX f)) :=
  contDiff_uncurry_partialX (m := 1) (by convert hf using 2; norm_num)

/-- If `Function.uncurry f` is $C^2$, then `Function.uncurry (partialT f)` is $C^1$. -/
theorem contDiff_one_uncurry_partialT {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (partialT f)) :=
  contDiff_uncurry_partialT (m := 1) (by convert hf using 2; norm_num)

/-- Continuity of `Function.uncurry (partialXX f)` for $C^2$ fields. -/
theorem continuous_uncurry_partialXX {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (Function.uncurry (partialXX f)) :=
  continuous_uncurry_partialX (contDiff_one_uncurry_partialX hf)

/-- Continuity of `Function.uncurry (partialTT f)` for $C^2$ fields. -/
theorem continuous_uncurry_partialTT {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (Function.uncurry (partialTT f)) :=
  continuous_uncurry_partialT (contDiff_one_uncurry_partialT hf)

/-- Continuity of `Function.uncurry (partialXT f)` for $C^2$ fields. -/
theorem continuous_uncurry_partialXT {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (Function.uncurry (partialXT f)) :=
  continuous_uncurry_partialX (contDiff_one_uncurry_partialT hf)

/-- Continuity of `Function.uncurry (partialTX f)` for $C^2$ fields. -/
theorem continuous_uncurry_partialTX {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (Function.uncurry (partialTX f)) :=
  continuous_uncurry_partialT (contDiff_one_uncurry_partialX hf)

/-- Every $C^2$ space-time field has spatial derivative `partialX f x t` at `x`. -/
theorem hasDerivAt_partialX_of_contDiff_two {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (x t : ℝ) :
    HasDerivAt (fun x' ↦ f x' t) (partialX f x t) x :=
  hasDerivAt_partialX (hf.of_le (by norm_num)) x t

/-- Every $C^2$ space-time field has temporal derivative `partialT f x t` at `t`. -/
theorem hasDerivAt_partialT_of_contDiff_two {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (x t : ℝ) :
    HasDerivAt (fun t' ↦ f x t') (partialT f x t) t :=
  hasDerivAt_partialT (hf.of_le (by norm_num)) x t

/-- Schwarz's theorem on symmetry of mixed partial derivatives for $C^2$ space-time fields:
$\partial_x (\partial_t f) = \partial_t (\partial_x f)$. -/
theorem partialXT_eq_partialTX {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (x t : ℝ) : partialXT f x t = partialTX f x t := by
  rw [partialXT_apply, partialTX_apply,
    partialX_eq_fderiv (contDiff_one_uncurry_partialT hf) le_rfl x t,
    partialT_eq_fderiv (contDiff_one_uncurry_partialX hf) le_rfl x t]
  have heqT : Function.uncurry (partialT f) =
      fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q (0, 1) := by
    ext ⟨x', t'⟩; exact partialT_eq_fderiv hf (by norm_num) x' t'
  have heqX : Function.uncurry (partialX f) =
      fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q (1, 0) := by
    ext ⟨x', t'⟩; exact partialX_eq_fderiv hf (by norm_num) x' t'
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (x, t) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (x, t)
  have hfT : HasFDerivAt (Function.uncurry (partialT f))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t))) (x, t) := by
    rw [heqT]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, t)
      hdiff2.hasFDerivAt
  have hfX : HasFDerivAt (Function.uncurry (partialX f))
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t))) (x, t) := by
    rw [heqX]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, t)
      hdiff2.hasFDerivAt
  rw [hfT.fderiv, hfX.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

/-- Density/closure principle on closed space-time rectangles: a continuous field on
`[0, L] × [0, T]` (`0 < L`, `0 < T`) that vanishes on `(0, L) × (0, T)` vanishes everywhere on
`[0, L] × [0, T]`. -/
theorem eq_zero_on_Icc_of_eq_zero_on_Ioo {L T : ℝ} {g : ℝ → ℝ → ℝ} (hL : 0 < L) (hT : 0 < T)
    (hcont : ContinuousOn (Function.uncurry g) (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hzero : ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, g x t = 0) :
    ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T, g x t = 0 := by
  intro x hx t ht
  have hmem : (x, t) ∈ closure (Set.Ioo 0 L ×ˢ Set.Ioo 0 T) := by
    rw [closure_prod_eq, closure_Ioo hL.ne, closure_Ioo hT.ne]
    exact ⟨hx, ht⟩
  have hsub : Set.Ioo 0 L ×ˢ Set.Ioo 0 T ⊆ Set.Icc 0 L ×ˢ Set.Icc 0 T :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  rcases mem_closure_iff_seq_limit.mp hmem with ⟨u, hu_mem, hu_lim⟩
  have hlim_val : Filter.Tendsto (fun n ↦ Function.uncurry g (u n)) Filter.atTop
      (nhds (Function.uncurry g (x, t))) :=
    (hcont (x, t) ⟨hx, ht⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
        (Filter.Eventually.of_forall fun n ↦ hsub (hu_mem n)))
  have hu_zero : (fun n ↦ Function.uncurry g (u n)) = fun _ ↦ (0 : ℝ) :=
    funext fun n ↦ hzero (u n).1 (hu_mem n).1 (u n).2 (hu_mem n).2
  rw [hu_zero] at hlim_val
  exact tendsto_nhds_unique hlim_val tendsto_const_nhds

/-! ### Primal First-Order Heat Equation, DtP Mappings, Dual PDE, and Degenerate Ellipticity -/

/-- First-order primal heat system on `(0, L) × (0, T)`:
$\partial_x \theta - \pi = 0$ and $\partial_t \theta - \partial_x (k \pi) = 0$. -/
def IsPrimalHeatFirstOrder (k L T : ℝ) (θ π : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
    partialX θ x t - π x t = 0 ∧ partialT θ x t - partialX (fun y s ↦ k * π y s) x t = 0

/-- Definitional unfolding of `IsPrimalHeatFirstOrder`. -/
theorem isPrimalHeatFirstOrder_def (k L T : ℝ) (θ π : ℝ → ℝ → ℝ) :
    IsPrimalHeatFirstOrder k L T θ π =
      (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        partialX θ x t - π x t = 0 ∧
          partialT θ x t - partialX (fun y s ↦ k * π y s) x t = 0) := by rfl

/-- Equivalence characterization of `IsPrimalHeatFirstOrder`. -/
@[simp, grind =]
theorem isPrimalHeatFirstOrder_iff (k L T : ℝ) (θ π : ℝ → ℝ → ℝ) :
    IsPrimalHeatFirstOrder k L T θ π ↔
      ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        partialX θ x t - π x t = 0 ∧
          partialT θ x t - partialX (fun y s ↦ k * π y s) x t = 0 := by rfl

/-- Equivalence of the first-order primal heat system with the classical second-order heat
equation $\partial_t \theta - k \partial_{xx} \theta = 0$ on `(0, L) × (0, T)`. -/
theorem isPrimalHeatFirstOrder_iff_secondOrder (k L T : ℝ) (θ π : ℝ → ℝ → ℝ) :
    IsPrimalHeatFirstOrder k L T θ π ↔
      (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, π x t = partialX θ x t) ∧
        (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, partialT θ x t - k * partialXX θ x t = 0) := by
  constructor
  · intro h
    refine ⟨fun x hx t ht ↦ by linarith [(h x hx t ht).1], fun x hx t ht ↦ ?_⟩
    have hπ_eq : ∀ᶠ y in nhds x, k * π y t = k * partialX θ y t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [show π y t = partialX θ y t by linarith [(h y hy t ht).1]]
    have hd : partialX (fun y s ↦ k * π y s) x t = k * partialXX θ x t := by
      rw [partialX_apply, Filter.EventuallyEq.deriv_eq hπ_eq,
        ← partialX_apply (fun y s ↦ k * partialX θ y s) x t, partialX_const_mul, ← partialXX_apply]
    linarith [(h x hx t ht).2, hd]
  · rintro ⟨hπ, hθ⟩ x hx t ht
    refine ⟨by linarith [hπ x hx t ht], ?_⟩
    have hπ_eq : ∀ᶠ y in nhds x, k * π y t = k * partialX θ y t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [hπ y hy t ht]
    have hd : partialX (fun y s ↦ k * π y s) x t = k * partialXX θ x t := by
      rw [partialX_apply, Filter.EventuallyEq.deriv_eq hπ_eq,
        ← partialX_apply (fun y s ↦ k * partialX θ y s) x t, partialX_const_mul, ← partialXX_apply]
    linarith [hθ x hx t ht, hd]

/-- When $\pi = \partial_x \theta$ globally, `IsPrimalHeatFirstOrder k L T θ (partialX θ)` is
equivalent to the second-order heat equation $\partial_t \theta - k \partial_{xx} \theta = 0$ on
`(0, L) × (0, T)`. -/
theorem isPrimalHeatFirstOrder_partialX_iff (k L T : ℝ) (θ : ℝ → ℝ → ℝ) :
    IsPrimalHeatFirstOrder k L T θ (partialX θ) ↔
      ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, partialT θ x t - k * partialXX θ x t = 0 := by
  rw [isPrimalHeatFirstOrder_iff_secondOrder]; simp

/-- Pointwise pre-dual integrand
$-\theta \partial_x p - p \pi - \theta \partial_t l + k \pi \partial_x l + H(\theta, \pi)$
for the primal heat system with multiplier fields $(p, l)$ and potential $H$. -/
def heatPreDualIntegrand (k : ℝ) (H : ℝ × ℝ → ℝ) (θ l π p : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -θ x t * partialX p x t - p x t * π x t - θ x t * partialT l x t +
    k * π x t * partialX l x t + H (θ x t, π x t)

/-- Definitional unfolding of `heatPreDualIntegrand`. -/
theorem heatPreDualIntegrand_def (k : ℝ) (H : ℝ × ℝ → ℝ) (θ l π p : ℝ → ℝ → ℝ) :
    heatPreDualIntegrand k H θ l π p = fun x t ↦
      -θ x t * partialX p x t - p x t * π x t - θ x t * partialT l x t +
        k * π x t * partialX l x t + H (θ x t, π x t) := by rfl

/-- Pointwise evaluation of `heatPreDualIntegrand`. -/
@[simp, grind =]
theorem heatPreDualIntegrand_apply (k : ℝ) (H : ℝ × ℝ → ℝ) (θ l π p : ℝ → ℝ → ℝ) (x t : ℝ) :
    heatPreDualIntegrand k H θ l π p x t =
      -θ x t * partialX p x t - p x t * π x t - θ x t * partialT l x t +
        k * π x t * partialX l x t + H (θ x t, π x t) := by rfl

/-- Quadratic auxiliary potential $H(\theta, \pi) = \frac{1}{2}(\theta^2 + \pi^2)$ for the heat
equation. -/
def heatPotential (q : ℝ × ℝ) : ℝ := (1 / 2 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)

/-- Definitional unfolding of `heatPotential`. -/
theorem heatPotential_def : heatPotential = fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * (q.1 ^ 2 + q.2 ^ 2) := by
  rfl

/-- Pointwise evaluation of `heatPotential`. -/
@[simp, grind =]
theorem heatPotential_apply (q : ℝ × ℝ) : heatPotential q = (1 / 2 : ℝ) * (q.1 ^ 2 + q.2 ^ 2) := by
  rfl

/-- Dual-to-primal (DtP) temperature mapping $\theta = \partial_x p + \partial_t l$. -/
def heatDtPTheta (p l : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := partialX p x t + partialT l x t

/-- Definitional unfolding of `heatDtPTheta`. -/
theorem heatDtPTheta_def (p l : ℝ → ℝ → ℝ) :
    heatDtPTheta p l = fun x t ↦ partialX p x t + partialT l x t := by rfl

/-- Pointwise evaluation of `heatDtPTheta`. -/
@[simp, grind =]
theorem heatDtPTheta_apply (p l : ℝ → ℝ → ℝ) (x t : ℝ) :
    heatDtPTheta p l x t = partialX p x t + partialT l x t := by rfl

/-- Dual-to-primal (DtP) flux-gradient mapping $\pi = p - k \partial_x l$. -/
def heatDtPPi (k : ℝ) (p l : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := p x t - k * partialX l x t

/-- Definitional unfolding of `heatDtPPi`. -/
theorem heatDtPPi_def (k : ℝ) (p l : ℝ → ℝ → ℝ) :
    heatDtPPi k p l = fun x t ↦ p x t - k * partialX l x t := by rfl

/-- Pointwise evaluation of `heatDtPPi`. -/
@[simp, grind =]
theorem heatDtPPi_apply (k : ℝ) (p l : ℝ → ℝ → ℝ) (x t : ℝ) :
    heatDtPPi k p l x t = p x t - k * partialX l x t := by rfl

/-- Exact Fréchet derivative of `heatPotential` at any primal state $q = (\theta, \pi)$. -/
theorem hasFDerivAt_heatPotential (q : ℝ × ℝ) :
    HasFDerivAt heatPotential
      (q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  have hsum := ((hfst.mul hfst).add (hsnd.mul hsnd)).const_mul (1 / 2 : ℝ)
  have hlin : (1 / 2 : ℝ) • ((q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
      q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    ext <;> simp <;> ring
  rw [hlin] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
    simp [heatPotential_apply, sq])

/-- Exact Fréchet derivative of the pointwise pre-dual Lagrangian with quadratic potential
`heatPotential` with respect to $(\theta, \pi) \in \mathbb{R} \times \mathbb{R}$. -/
theorem hasFDerivAt_heatPreDualState (k : ℝ) (p l : ℝ → ℝ → ℝ) (x t : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt
      (fun z : ℝ × ℝ ↦ -z.1 * partialX p x t - p x t * z.2 - z.1 * partialT l x t +
        k * z.2 * partialX l x t + heatPotential z)
      ((q.1 - heatDtPTheta p l x t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (q.2 - heatDtPPi k p l x t) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  let Llin : (ℝ × ℝ) →L[ℝ] ℝ :=
    (-heatDtPTheta p l x t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-heatDtPPi k p l x t) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hlin_eq : (fun z : ℝ × ℝ ↦ -z.1 * partialX p x t - p x t * z.2 - z.1 * partialT l x t +
      k * z.2 * partialX l x t) = fun z ↦ Llin z := by
    ext ⟨z1, z2⟩; simp [Llin]; ring
  have hlin : HasFDerivAt
      (fun z : ℝ × ℝ ↦ -z.1 * partialX p x t - p x t * z.2 - z.1 * partialT l x t +
        k * z.2 * partialX l x t) Llin q := by
    rw [hlin_eq]; exact Llin.hasFDerivAt
  have htot := hlin.add (hasFDerivAt_heatPotential q)
  have heq_clm : Llin + (q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      (q.1 - heatDtPTheta p l x t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (q.2 - heatDtPPi k p l x t) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    ext <;> simp [Llin] <;> ring
  rwa [heq_clm] at htot

/-- Stationarity of the pre-dual integrand with respect to $(\theta, \pi)$ holds if and only if
$(\theta, \pi)$ is given by the DtP mappings `(heatDtPTheta p l x t, heatDtPPi k p l x t)`. -/
theorem heatPreDual_stationary_iff_dtp (k : ℝ) (p l : ℝ → ℝ → ℝ) (x t : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt
      (fun z : ℝ × ℝ ↦ -z.1 * partialX p x t - p x t * z.2 - z.1 * partialT l x t +
        k * z.2 * partialX l x t + heatPotential z)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) q ↔
      q = (heatDtPTheta p l x t, heatDtPPi k p l x t) := by
  have hf := hasFDerivAt_heatPreDualState k p l x t q
  constructor
  · intro h0
    have heq := hf.unique h0
    have h1 := ContinuousLinearMap.ext_iff.mp heq (1, 0)
    have h2 := ContinuousLinearMap.ext_iff.mp heq (0, 1)
    simp at h1 h2
    ext <;> simp <;> linarith
  · rintro rfl
    have hclm : (heatDtPTheta p l x t - heatDtPTheta p l x t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (heatDtPPi k p l x t - heatDtPPi k p l x t) • ContinuousLinearMap.snd ℝ ℝ ℝ = 0 := by
      ext <;> simp
    rwa [hclm] at hf

/-- Substituting the DtP mappings into `heatPreDualIntegrand` with `heatPotential` yields the
concave quadratic pre-dual action density
$-\frac{1}{2}((\partial_x p + \partial_t l)^2 + (p - k \partial_x l)^2)$. -/
theorem heatPreDualIntegrand_dtp_eq (k : ℝ) (p l : ℝ → ℝ → ℝ) (x t : ℝ) :
    heatPreDualIntegrand k heatPotential (heatDtPTheta p l) l (heatDtPPi k p l) p x t =
      -(1 / 2 : ℝ) *
        ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2) := by
  simp only [heatPreDualIntegrand_apply, heatDtPTheta_apply, heatDtPPi_apply, heatPotential_apply]
  ring

/-- Classical dual heat PDE system on `(0, L) × (0, T)`:
$\partial_{xx} p + \partial_{xt} l + k \partial_x l - p = 0$ and
$k^2 \partial_{xx} l + \partial_{tt} l + \partial_{tx} p - k \partial_x p = 0$. -/
def IsDualHeatSolution (k L T : ℝ) (p l : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
    partialXX p x t + partialXT l x t + k * partialX l x t - p x t = 0 ∧
      k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t - k * partialX p x t = 0

/-- Definitional unfolding of `IsDualHeatSolution`. -/
theorem isDualHeatSolution_def (k L T : ℝ) (p l : ℝ → ℝ → ℝ) :
    IsDualHeatSolution k L T p l =
      (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        partialXX p x t + partialXT l x t + k * partialX l x t - p x t = 0 ∧
          k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t -
            k * partialX p x t = 0) := by rfl

/-- Equivalence characterization of `IsDualHeatSolution`. -/
@[simp, grind =]
theorem isDualHeatSolution_iff (k L T : ℝ) (p l : ℝ → ℝ → ℝ) :
    IsDualHeatSolution k L T p l ↔
      ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        partialXX p x t + partialXT l x t + k * partialX l x t - p x t = 0 ∧
          k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t -
            k * partialX p x t = 0 := by rfl

/-- Spatial derivative of `heatDtPTheta p l` for $C^2$ dual fields. -/
theorem partialX_heatDtPTheta {p l : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l)) (x t : ℝ) :
    partialX (heatDtPTheta p l) x t = partialXX p x t + partialXT l x t :=
  partialX_add (differentiableAt_partialX_arg (contDiff_one_uncurry_partialX hp) x t)
    (differentiableAt_partialX_arg (contDiff_one_uncurry_partialT hl) x t)

/-- Temporal derivative of `heatDtPTheta p l` for $C^2$ dual fields. -/
theorem partialT_heatDtPTheta {p l : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l)) (x t : ℝ) :
    partialT (heatDtPTheta p l) x t = partialTX p x t + partialTT l x t :=
  partialT_add (differentiableAt_partialT_arg (contDiff_one_uncurry_partialX hp) x t)
    (differentiableAt_partialT_arg (contDiff_one_uncurry_partialT hl) x t)

/-- Spatial derivative of `k * heatDtPPi k p l` for $C^2$ dual fields. -/
theorem partialX_const_mul_heatDtPPi (k : ℝ) {p l : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l)) (x t : ℝ) :
    partialX (fun y s ↦ k * heatDtPPi k p l y s) x t =
      k * partialX p x t - k ^ 2 * partialXX l x t := by
  have hsub : partialX (heatDtPPi k p l) x t =
      partialX p x t - partialX (fun x' t' ↦ k * partialX l x' t') x t :=
    partialX_sub (hasDerivAt_partialX_of_contDiff_two hp x t).differentiableAt
      ((differentiableAt_partialX_arg (contDiff_one_uncurry_partialX hl) x t).const_mul k)
  rw [partialX_const_mul, hsub, partialX_const_mul, ← partialXX_apply]; ring

/-- Dual-to-primal equivalence theorem: for $C^2$ multiplier fields `(p, l)`, `(p, l)` solves the
dual heat PDE system on `(0, L) × (0, T)` if and only if its DtP image
`(heatDtPTheta p l, heatDtPPi k p l)` solves the first-order primal heat system on
`(0, L) × (0, T)`. -/
theorem isDualHeatSolution_iff_isPrimalHeatFirstOrder (k L T : ℝ) {p l : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l)) :
    IsDualHeatSolution k L T p l ↔
      IsPrimalHeatFirstOrder k L T (heatDtPTheta p l) (heatDtPPi k p l) := by
  simp only [isDualHeatSolution_iff, isPrimalHeatFirstOrder_iff]
  refine ⟨fun h x hx t ht ↦ ?_, fun h x hx t ht ↦ ?_⟩
  · rcases h x hx t ht with ⟨h1, h2⟩
    rw [partialX_heatDtPTheta hp hl x t, heatDtPPi_apply,
      partialT_heatDtPTheta hp hl x t, partialX_const_mul_heatDtPPi k hp hl x t]
    exact ⟨by linarith, by linarith⟩
  · rcases h x hx t ht with ⟨h1, h2⟩
    rw [partialX_heatDtPTheta hp hl x t, heatDtPPi_apply] at h1
    rw [partialT_heatDtPTheta hp hl x t, partialX_const_mul_heatDtPPi k hp hl x t] at h2
    exact ⟨by linarith, by linarith⟩

/-- Principal-part quadratic form $Q_{\mathrm{dual\,heat}}(F) = (F_{00} + F_{11})^2 + k^2 F_{10}^2$
on $2 \times 2$ space-time gradient matrices $F$. -/
def dualHeatQuadForm (k : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (F 0 0 + F 1 1) ^ 2 + k ^ 2 * (F 1 0) ^ 2

/-- Definitional unfolding of `dualHeatQuadForm`. -/
theorem dualHeatQuadForm_def (k : ℝ) :
    dualHeatQuadForm k = fun F : Matrix (Fin 2) (Fin 2) ℝ ↦
      (F 0 0 + F 1 1) ^ 2 + k ^ 2 * (F 1 0) ^ 2 := by rfl

/-- Pointwise evaluation of `dualHeatQuadForm`. -/
@[simp, grind =]
theorem dualHeatQuadForm_apply (k : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    dualHeatQuadForm k F = (F 0 0 + F 1 1) ^ 2 + k ^ 2 * (F 1 0) ^ 2 := by rfl

/-- Space-time gradient matrix of the dual pair $(p, l)$ at $(x, t)$, with rows
$(\partial_x p, \partial_t p)$ and $(\partial_x l, \partial_t l)$. -/
def dualHeatGradMatrix (p l : ℝ → ℝ → ℝ) (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => partialX p x t
    | 0, 1 => partialT p x t
    | 1, 0 => partialX l x t
    | 1, 1 => partialT l x t

/-- Definitional unfolding of `dualHeatGradMatrix`. -/
theorem dualHeatGradMatrix_def (p l : ℝ → ℝ → ℝ) (x t : ℝ) :
    dualHeatGradMatrix p l x t =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => partialX p x t
        | 0, 1 => partialT p x t
        | 1, 0 => partialX l x t
        | 1, 1 => partialT l x t := by rfl

/-- Entry `(0, 0)` of `dualHeatGradMatrix` is `partialX p x t`. -/
@[simp, grind =]
theorem dualHeatGradMatrix_zero_zero (p l : ℝ → ℝ → ℝ) (x t : ℝ) :
    dualHeatGradMatrix p l x t 0 0 = partialX p x t := by rfl

/-- Entry `(0, 1)` of `dualHeatGradMatrix` is `partialT p x t`. -/
@[simp, grind =]
theorem dualHeatGradMatrix_zero_one (p l : ℝ → ℝ → ℝ) (x t : ℝ) :
    dualHeatGradMatrix p l x t 0 1 = partialT p x t := by rfl

/-- Entry `(1, 0)` of `dualHeatGradMatrix` is `partialX l x t`. -/
@[simp, grind =]
theorem dualHeatGradMatrix_one_zero (p l : ℝ → ℝ → ℝ) (x t : ℝ) :
    dualHeatGradMatrix p l x t 1 0 = partialX l x t := by rfl

/-- Entry `(1, 1)` of `dualHeatGradMatrix` is `partialT l x t`. -/
@[simp, grind =]
theorem dualHeatGradMatrix_one_one (p l : ℝ → ℝ → ℝ) (x t : ℝ) :
    dualHeatGradMatrix p l x t 1 1 = partialT l x t := by rfl

/-- Nonnegativity (positive semidefiniteness) of `dualHeatQuadForm` on all $2 \times 2$ gradient
matrices. -/
theorem dualHeatQuadForm_nonneg (k : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ dualHeatQuadForm k F := by
  rw [dualHeatQuadForm_apply]; positivity

/-- Evaluating `dualHeatQuadForm` on `dualHeatGradMatrix p l x t` recovers the principal-part
quadratic expression $(\partial_x p + \partial_t l)^2 + k^2 (\partial_x l)^2$. -/
theorem dualHeatQuadForm_gradMatrix (k : ℝ) (p l : ℝ → ℝ → ℝ) (x t : ℝ) :
    dualHeatQuadForm k (dualHeatGradMatrix p l x t) =
      (partialX p x t + partialT l x t) ^ 2 + k ^ 2 * (partialX l x t) ^ 2 := by
  simp [dualHeatQuadForm_apply]

/-- Rank-one degeneracy of `dualHeatQuadForm`: the quadratic form vanishes along the rank-one
tensor product $(a, 0) \otimes (0, 1)$ for every $a \in \mathbb{R}$. -/
theorem dualHeatQuadForm_vecMulVec_zero (k a : ℝ) :
    dualHeatQuadForm k (Matrix.vecMulVec ![a, 0] ![0, 1]) = 0 := by
  simp [dualHeatQuadForm_apply]

/-- Nondegeneracy of the rank-one witness: $(a, 0) \otimes (0, 1) \neq 0$ whenever $a \neq 0$,
confirming genuine failure of strict Legendre-Hadamard ellipticity. -/
theorem vecMulVec_rankOne_ne_zero {a : ℝ} (ha : a ≠ 0) :
    Matrix.vecMulVec ![a, 0] ![0, 1] ≠ (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.vecMulVec_apply, ha] at h01

/-! ### Unconstrained Weak Identity and Formal Uniqueness via Backward Heat Energy -/

/-- Continuity of `Function.uncurry (heatDtPTheta p l)` for $C^1$ dual fields `(p, l)`. -/
theorem continuous_uncurry_heatDtPTheta {p l : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 1 (Function.uncurry p)) (hl : ContDiff ℝ 1 (Function.uncurry l)) :
    Continuous (Function.uncurry (heatDtPTheta p l)) := by
  change Continuous fun q : ℝ × ℝ ↦
    Function.uncurry (partialX p) q + Function.uncurry (partialT l) q
  exact (continuous_uncurry_partialX hp).add (continuous_uncurry_partialT hl)

/-- Continuity of `Function.uncurry (heatDtPPi k p l)` for $C^1$ dual fields `(p, l)`. -/
theorem continuous_uncurry_heatDtPPi (k : ℝ) {p l : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 1 (Function.uncurry p)) (hl : ContDiff ℝ 1 (Function.uncurry l)) :
    Continuous (Function.uncurry (heatDtPPi k p l)) := by
  change Continuous fun q : ℝ × ℝ ↦
    Function.uncurry p q - k * Function.uncurry (partialX l) q
  exact hp.continuous.sub (continuous_const.mul (continuous_uncurry_partialX hl))

/-- Spatial product-rule integration identity on `[0, L]` at time `t` for $C^1$ fields `u, v`. -/
theorem spatial_ibp {u v : ℝ → ℝ → ℝ} (L t : ℝ)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v)) :
    (∫ x in (0 : ℝ)..L, (partialX u x t * v x t + u x t * partialX v x t)) =
      u L t * v L t - u 0 t * v 0 t := by
  have hderiv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt (fun x' ↦ u x' t * v x' t)
      (partialX u x t * v x t + u x t * partialX v x t) x :=
    fun x _ ↦ (hasDerivAt_partialX hu x t).mul (hasDerivAt_partialX hv x t)
  have hcont : Continuous fun x ↦ partialX u x t * v x t + u x t * partialX v x t :=
    (((continuous_uncurry_partialX hu).comp (continuous_id.prodMk continuous_const)).mul
      (hv.continuous.comp (continuous_id.prodMk continuous_const))).add
      ((hu.continuous.comp (continuous_id.prodMk continuous_const)).mul
        ((continuous_uncurry_partialX hv).comp (continuous_id.prodMk continuous_const)))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 L)

/-- Temporal product-rule integration identity on `[0, T]` at position `x` for $C^1$ fields. -/
theorem temporal_ibp {u v : ℝ → ℝ → ℝ} (T x : ℝ)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v)) :
    (∫ t in (0 : ℝ)..T, (partialT u x t * v x t + u x t * partialT v x t)) =
      u x T * v x T - u x 0 * v x 0 := by
  have hderiv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun t' ↦ u x t' * v x t')
      (partialT u x t * v x t + u x t * partialT v x t) t :=
    fun t _ ↦ (hasDerivAt_partialT hu x t).mul (hasDerivAt_partialT hv x t)
  have hcont : Continuous fun t ↦ partialT u x t * v x t + u x t * partialT v x t :=
    (((continuous_uncurry_partialT hu).comp (continuous_const.prodMk continuous_id)).mul
      (hv.continuous.comp (continuous_const.prodMk continuous_id))).add
      ((hu.continuous.comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_uncurry_partialT hv).comp (continuous_const.prodMk continuous_id)))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 T)

/-- Fubini swap of iterated space-time interval integrals for a jointly continuous field `F`. -/
theorem swap_double_integral {F : ℝ → ℝ → ℝ} (L T : ℝ)
    (hF : Continuous (Function.uncurry F)) :
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, F x t) =
      ∫ x in (0 : ℝ)..L, ∫ t in (0 : ℝ)..T, F x t := by
  have hint : MeasureTheory.IntegrableOn (Function.uncurry fun t x ↦ F x t)
      (Set.uIoc 0 T ×ˢ Set.uIoc 0 L) :=
    ((hF.comp continuous_swap).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap hint

/-- Interval integrability in `t` of `t ↦ ∫ x in 0..L, F x t` for continuous uncurried `F`. -/
theorem intervalIntegrable_intX {F : ℝ → ℝ → ℝ} (L a b : ℝ)
    (hF : Continuous (Function.uncurry F)) :
    IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..L, F x t) MeasureTheory.volume a b := by
  have hc : ContDiff ℝ 0 (Function.uncurry F ∘ Prod.swap) :=
    contDiff_zero.mpr (hF.comp continuous_swap)
  exact hc.parametric_intervalIntegral.continuous.intervalIntegrable a b

/-- Interval integrability in `x` of `x ↦ ∫ t in 0..T, F x t` for continuous uncurried `F`. -/
theorem intervalIntegrable_intT {F : ℝ → ℝ → ℝ} (T a b : ℝ)
    (hF : Continuous (Function.uncurry F)) :
    IntervalIntegrable (fun x ↦ ∫ t in (0 : ℝ)..T, F x t) MeasureTheory.volume a b :=
  (contDiff_zero.mpr hF).parametric_intervalIntegral.continuous.intervalIntegrable a b

/-- Spatial slice interval integrability `x ↦ F x t` on `a..b` for continuous uncurried `F`. -/
theorem intervalIntegrable_sliceX {F : ℝ → ℝ → ℝ} (a b t : ℝ)
    (hF : Continuous (Function.uncurry F)) :
    IntervalIntegrable (fun x ↦ F x t) MeasureTheory.volume a b :=
  (hF.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b

/-- Temporal slice interval integrability `t ↦ F x t` on `a..b` for continuous uncurried `F`. -/
theorem intervalIntegrable_sliceT {F : ℝ → ℝ → ℝ} (a b x : ℝ)
    (hF : Continuous (Function.uncurry F)) :
    IntervalIntegrable (fun t ↦ F x t) MeasureTheory.volume a b :=
  (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b

/-- Space-time integration by parts in `x` over `[0, L] × [0, T]` for $C^1$ fields `u, v`. -/
theorem double_spatial_ibp {u v : ℝ → ℝ → ℝ} (L T : ℝ)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v)) :
    (∫ t in (0 : ℝ)..T, (u L t * v L t - u 0 t * v 0 t)) =
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialX u x t * v x t) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, u x t * partialX v x t) := by
  have hc1 : Continuous (Function.uncurry fun x t ↦ partialX u x t * v x t) :=
    (continuous_uncurry_partialX hu).mul hv.continuous
  have hc2 : Continuous (Function.uncurry fun x t ↦ u x t * partialX v x t) :=
    hu.continuous.mul (continuous_uncurry_partialX hv)
  rw [← intervalIntegral.integral_add (intervalIntegrable_intX L 0 T hc1)
    (intervalIntegrable_intX L 0 T hc2)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← intervalIntegral.integral_add (intervalIntegrable_sliceX 0 L t hc1)
    (intervalIntegrable_sliceX 0 L t hc2), spatial_ibp L t hu hv]

/-- Space-time integration by parts in `t` over `[0, L] × [0, T]` for $C^1$ fields `u, v`. -/
theorem double_temporal_ibp {u v : ℝ → ℝ → ℝ} (L T : ℝ)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v)) :
    (∫ x in (0 : ℝ)..L, (u x T * v x T - u x 0 * v x 0)) =
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialT u x t * v x t) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, u x t * partialT v x t) := by
  have hc1 : Continuous (Function.uncurry fun x t ↦ partialT u x t * v x t) :=
    (continuous_uncurry_partialT hu).mul hv.continuous
  have hc2 : Continuous (Function.uncurry fun x t ↦ u x t * partialT v x t) :=
    hu.continuous.mul (continuous_uncurry_partialT hv)
  rw [swap_double_integral L T hc1, swap_double_integral L T hc2,
    ← intervalIntegral.integral_add (intervalIntegrable_intT T 0 L hc1)
      (intervalIntegrable_intT T 0 L hc2)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← intervalIntegral.integral_add (intervalIntegrable_sliceT 0 T x hc1)
    (intervalIntegrable_sliceT 0 T x hc2), temporal_ibp T x hu hv]

/-- Pointwise vanishing on `[0, b]` (`0 < b`) of a continuous nonnegative function whose interval
integral over `0..b` vanishes. -/
theorem eq_zero_on_Icc_of_intervalIntegral_eq_zero {b : ℝ} {g : ℝ → ℝ}
    (hb : 0 < b) (hcont : ContinuousOn g (Set.Icc 0 b)) (hnn : ∀ x ∈ Set.Icc 0 b, 0 ≤ g x)
    (hint : (∫ x in (0 : ℝ)..b, g x) = 0) : ∀ x ∈ Set.Icc 0 b, g x = 0 := by
  intro x hx
  by_contra hne
  have hpos_x : 0 < g x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  rcases Metric.continuousWithinAt_iff.mp (hcont x hx) (g x / 2) (half_pos hpos_x) with
    ⟨δ, hδ, hball⟩
  let a₁ := max (0 : ℝ) (x - δ / 2)
  let b₁ := min b (x + δ / 2)
  have ha₁_ge : 0 ≤ a₁ := le_max_left _ _
  have hb₁_le : b₁ ≤ b := min_le_left _ _
  have hab₁ : a₁ < b₁ := by
    simp only [a₁, b₁, lt_min_iff, max_lt_iff]
    exact ⟨⟨hb, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hsub : ∀ y ∈ Set.Icc a₁ b₁, g x / 2 ≤ g y := fun y hy ↦ by
    have hd := hball ⟨ha₁_ge.trans hy.1, hy.2.trans hb₁_le⟩ (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right 0 (x - δ / 2)).trans hy.1],
        by linarith [hy.2.trans (min_le_right b (x + δ / 2))]⟩)
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1]
  have hint_left : IntervalIntegrable g MeasureTheory.volume 0 a₁ :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl (hab₁.le.trans hb₁_le))).intervalIntegrable_of_Icc ha₁_ge
  have hint_mid : IntervalIntegrable g MeasureTheory.volume a₁ b₁ :=
    (hcont.mono (Set.Icc_subset_Icc ha₁_ge hb₁_le)).intervalIntegrable_of_Icc hab₁.le
  have hint_right : IntervalIntegrable g MeasureTheory.volume b₁ b :=
    (hcont.mono (Set.Icc_subset_Icc (ha₁_ge.trans hab₁.le) le_rfl)).intervalIntegrable_of_Icc hb₁_le
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint_left
    (hint_mid.trans hint_right)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint_mid hint_right
  have hleft_nn : 0 ≤ ∫ y in (0 : ℝ)..a₁, g y := intervalIntegral.integral_nonneg ha₁_ge
    (fun y hy ↦ hnn y ⟨hy.1, hy.2.trans (hab₁.le.trans hb₁_le)⟩)
  have hright_nn : 0 ≤ ∫ y in b₁..b, g y := intervalIntegral.integral_nonneg hb₁_le
    (fun y hy ↦ hnn y ⟨(ha₁_ge.trans hab₁.le).trans hy.1, hy.2⟩)
  have hmid_lb : (b₁ - a₁) * (g x / 2) ≤ ∫ y in a₁..b₁, g y := by
    have hm := intervalIntegral.integral_mono_on hab₁.le intervalIntegrable_const hint_mid hsub
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hm
  have hmid_pos : 0 < (b₁ - a₁) * (g x / 2) := mul_pos (sub_pos.mpr hab₁) (half_pos hpos_x)
  linarith

/-- Exact 7-term unconstrained weak identity for smooth solutions `(p, l)` of the dual heat PDE
system against arbitrary $C^1$ test fields `(δp, δl)` without imposing boundary conditions. -/
theorem dualHeatUnconstrainedWeakIdentity {k L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {p l δp δl : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l))
    (hsol : IsDualHeatSolution k L T p l)
    (hδp : ContDiff ℝ 1 (Function.uncurry δp)) (hδl : ContDiff ℝ 1 (Function.uncurry δl)) :
    -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialX δp x t * (partialX p x t + partialT l x t)) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        δp x t * (p x t - k * partialX l x t)) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialT δl x t * (partialX p x t + partialT l x t)) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialX δl x t * (k * (p x t - k * partialX l x t))) +
      (∫ t in (0 : ℝ)..T,
        (δp L t * (partialX p L t + partialT l L t) -
          δp 0 t * (partialX p 0 t + partialT l 0 t))) +
      (∫ x in (0 : ℝ)..L,
        (δl x T * (partialX p x T + partialT l x T) -
          δl x 0 * (partialX p x 0 + partialT l x 0))) -
      (∫ t in (0 : ℝ)..T,
        (δl L t * (k * (p L t - k * partialX l L t)) -
          δl 0 t * (k * (p 0 t - k * partialX l 0 t)))) = 0 := by
  have hp1 : ContDiff ℝ 1 (Function.uncurry p) := hp.of_le (by norm_num)
  have hl1 : ContDiff ℝ 1 (Function.uncurry l) := hl.of_le (by norm_num)
  have hθ1 : ContDiff ℝ 1 (Function.uncurry (heatDtPTheta p l)) := by
    change ContDiff ℝ 1 (fun q : ℝ × ℝ ↦
      Function.uncurry (partialX p) q + Function.uncurry (partialT l) q)
    exact (contDiff_one_uncurry_partialX hp).add (contDiff_one_uncurry_partialT hl)
  have hπ1 : ContDiff ℝ 1 (Function.uncurry (fun x t ↦ k * heatDtPPi k p l x t)) := by
    change ContDiff ℝ 1 (fun q : ℝ × ℝ ↦
      k * (Function.uncurry p q - k * Function.uncurry (partialX l) q))
    exact contDiff_const.mul (hp1.sub (contDiff_const.mul (contDiff_one_uncurry_partialX hl)))
  have hpde1_cont : Continuous (Function.uncurry fun x t ↦
      partialXX p x t + partialXT l x t + k * partialX l x t - p x t) := by
    change Continuous fun q : ℝ × ℝ ↦
      Function.uncurry (partialXX p) q + Function.uncurry (partialXT l) q +
        k * Function.uncurry (partialX l) q - Function.uncurry p q
    exact (((continuous_uncurry_partialXX hp).add (continuous_uncurry_partialXT hl)).add
      (continuous_const.mul (continuous_uncurry_partialX hl1))).sub hp1.continuous
  have hpde2_cont : Continuous (Function.uncurry fun x t ↦
      k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t - k * partialX p x t) := by
    change Continuous fun q : ℝ × ℝ ↦
      k ^ 2 * Function.uncurry (partialXX l) q + Function.uncurry (partialTT l) q +
        Function.uncurry (partialTX p) q - k * Function.uncurry (partialX p) q
    exact (((continuous_const.mul (continuous_uncurry_partialXX hl)).add
      (continuous_uncurry_partialTT hl)).add (continuous_uncurry_partialTX hp)).sub
      (continuous_const.mul (continuous_uncurry_partialX hp1))
  have hpde1_Icc := eq_zero_on_Icc_of_eq_zero_on_Ioo hL hT hpde1_cont.continuousOn
    (fun x hx t ht ↦ (hsol x hx t ht).1)
  have hpde2_Icc := eq_zero_on_Icc_of_eq_zero_on_Ioo hL hT hpde2_cont.continuousOn
    (fun x hx t ht ↦ (hsol x hx t ht).2)
  have hbnd_p := double_spatial_ibp L T hδp hθ1
  have hbnd_lx := double_spatial_ibp L T hδl hπ1
  have hbnd_lt := double_temporal_ibp L T hδl hθ1
  have hres_p : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      δp x t * partialX (heatDtPTheta p l) x t) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * heatDtPPi k p l x t) = 0 := by
    have heq_t : ∀ t ∈ Set.uIcc 0 T,
        (∫ x in (0 : ℝ)..L, δp x t * partialX (heatDtPTheta p l) x t) =
          ∫ x in (0 : ℝ)..L, δp x t * heatDtPPi k p l x t := fun t ht ↦ by
      rw [Set.uIcc_of_le hT.le] at ht
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hL.le] at hx
      rw [partialX_heatDtPTheta hp hl x t, heatDtPPi_apply,
        show partialXX p x t + partialXT l x t = p x t - k * partialX l x t by
          linarith [hpde1_Icc x hx t ht]]
    rw [intervalIntegral.integral_congr heq_t, sub_self]
  have hres_l : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      δl x t * partialT (heatDtPTheta p l) x t) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        δl x t * partialX (fun y s ↦ k * heatDtPPi k p l y s) x t) = 0 := by
    have heq_t : ∀ t ∈ Set.uIcc 0 T,
        (∫ x in (0 : ℝ)..L, δl x t * partialT (heatDtPTheta p l) x t) =
          ∫ x in (0 : ℝ)..L, δl x t * partialX (fun y s ↦ k * heatDtPPi k p l y s) x t :=
      fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hL.le] at hx
        rw [partialT_heatDtPTheta hp hl x t, partialX_const_mul_heatDtPPi k hp hl x t,
          show partialTX p x t + partialTT l x t =
              k * partialX p x t - k ^ 2 * partialXX l x t by
            linarith [hpde2_Icc x hx t ht]]
    rw [intervalIntegral.integral_congr heq_t, sub_self]
  change -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialX δp x t * heatDtPTheta p l x t) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * heatDtPPi k p l x t) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialT δl x t * heatDtPTheta p l x t) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialX δl x t * (k * heatDtPPi k p l x t)) +
      (∫ t in (0 : ℝ)..T, (δp L t * heatDtPTheta p l L t - δp 0 t * heatDtPTheta p l 0 t)) +
      (∫ x in (0 : ℝ)..L, (δl x T * heatDtPTheta p l x T - δl x 0 * heatDtPTheta p l x 0)) -
      (∫ t in (0 : ℝ)..T,
        (δl L t * (k * heatDtPPi k p l L t) - δl 0 t * (k * heatDtPPi k p l 0 t))) = 0
  linarith [hbnd_p, hbnd_lt, hbnd_lx, hres_p, hres_l]

/-- Admissible boundary conditions on `[0, L] × [0, T]` for two candidate dual solutions
`(p₁, l₁)` and `(p₂, l₂)`. Requiring at each lateral boundary point `x_b ∈ {0, L}` and
`t ∈ [0, T]` that either `θ = ∂_x p + ∂_t l` or `p` is prescribed, that either
`π = p - k ∂_x l` or `l` is prescribed, and exclusively either `θ` or `π` is prescribed yields
the two complementary lateral pairings: Dirichlet-dual data `(heatDtPTheta, l)` (when `θ` rather
than `π` is prescribed, forcing `l` to be prescribed) or Neumann-dual data `(heatDtPPi, p)` (when
`π` rather than `θ` is prescribed, forcing `p` to be prescribed), together with bottom initial
temperature `heatDtPTheta` at `t = 0` and top terminal `l` at `t = T`. -/
def IsAdmissibleDualHeatPairBC (k L T : ℝ) (p₁ l₁ p₂ l₂ : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T,
    (heatDtPTheta p₁ l₁ 0 t = heatDtPTheta p₂ l₂ 0 t ∧ l₁ 0 t = l₂ 0 t) ∨
      (heatDtPPi k p₁ l₁ 0 t = heatDtPPi k p₂ l₂ 0 t ∧ p₁ 0 t = p₂ 0 t)) ∧
  (∀ t ∈ Set.Icc 0 T,
    (heatDtPTheta p₁ l₁ L t = heatDtPTheta p₂ l₂ L t ∧ l₁ L t = l₂ L t) ∨
      (heatDtPPi k p₁ l₁ L t = heatDtPPi k p₂ l₂ L t ∧ p₁ L t = p₂ L t)) ∧
  (∀ x ∈ Set.Icc 0 L, heatDtPTheta p₁ l₁ x 0 = heatDtPTheta p₂ l₂ x 0) ∧
  (∀ x ∈ Set.Icc 0 L, l₁ x T = l₂ x T)

/-- Definitional unfolding of `IsAdmissibleDualHeatPairBC`. -/
theorem isAdmissibleDualHeatPairBC_def (k L T : ℝ) (p₁ l₁ p₂ l₂ : ℝ → ℝ → ℝ) :
    IsAdmissibleDualHeatPairBC k L T p₁ l₁ p₂ l₂ =
      ((∀ t ∈ Set.Icc 0 T,
        (heatDtPTheta p₁ l₁ 0 t = heatDtPTheta p₂ l₂ 0 t ∧ l₁ 0 t = l₂ 0 t) ∨
          (heatDtPPi k p₁ l₁ 0 t = heatDtPPi k p₂ l₂ 0 t ∧ p₁ 0 t = p₂ 0 t)) ∧
      (∀ t ∈ Set.Icc 0 T,
        (heatDtPTheta p₁ l₁ L t = heatDtPTheta p₂ l₂ L t ∧ l₁ L t = l₂ L t) ∨
          (heatDtPPi k p₁ l₁ L t = heatDtPPi k p₂ l₂ L t ∧ p₁ L t = p₂ L t)) ∧
      (∀ x ∈ Set.Icc 0 L, heatDtPTheta p₁ l₁ x 0 = heatDtPTheta p₂ l₂ x 0) ∧
      (∀ x ∈ Set.Icc 0 L, l₁ x T = l₂ x T)) := by rfl

/-- Equivalence characterization of `IsAdmissibleDualHeatPairBC`. -/
@[simp, grind =]
theorem isAdmissibleDualHeatPairBC_iff (k L T : ℝ) (p₁ l₁ p₂ l₂ : ℝ → ℝ → ℝ) :
    IsAdmissibleDualHeatPairBC k L T p₁ l₁ p₂ l₂ ↔
      (∀ t ∈ Set.Icc 0 T,
        (heatDtPTheta p₁ l₁ 0 t = heatDtPTheta p₂ l₂ 0 t ∧ l₁ 0 t = l₂ 0 t) ∨
          (heatDtPPi k p₁ l₁ 0 t = heatDtPPi k p₂ l₂ 0 t ∧ p₁ 0 t = p₂ 0 t)) ∧
      (∀ t ∈ Set.Icc 0 T,
        (heatDtPTheta p₁ l₁ L t = heatDtPTheta p₂ l₂ L t ∧ l₁ L t = l₂ L t) ∨
          (heatDtPPi k p₁ l₁ L t = heatDtPPi k p₂ l₂ L t ∧ p₁ L t = p₂ L t)) ∧
      (∀ x ∈ Set.Icc 0 L, heatDtPTheta p₁ l₁ x 0 = heatDtPTheta p₂ l₂ x 0) ∧
      (∀ x ∈ Set.Icc 0 L, l₁ x T = l₂ x T) := by rfl

/-- Linearity of `IsDualHeatSolution` under difference of two $C^2$ solutions. -/
theorem isDualHeatSolution_sub {k L T : ℝ} {p₁ l₁ p₂ l₂ : ℝ → ℝ → ℝ}
    (hp₁ : ContDiff ℝ 2 (Function.uncurry p₁)) (hl₁ : ContDiff ℝ 2 (Function.uncurry l₁))
    (hp₂ : ContDiff ℝ 2 (Function.uncurry p₂)) (hl₂ : ContDiff ℝ 2 (Function.uncurry l₂))
    (h₁ : IsDualHeatSolution k L T p₁ l₁) (h₂ : IsDualHeatSolution k L T p₂ l₂) :
    IsDualHeatSolution k L T (fun x t ↦ p₁ x t - p₂ x t) (fun x t ↦ l₁ x t - l₂ x t) := by
  rw [isDualHeatSolution_iff_isPrimalHeatFirstOrder k L T
    (by change ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Function.uncurry p₁ q - Function.uncurry p₂ q)
        exact hp₁.sub hp₂)
    (by change ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Function.uncurry l₁ q - Function.uncurry l₂ q)
        exact hl₁.sub hl₂)]
  have hpr₁ := (isDualHeatSolution_iff_isPrimalHeatFirstOrder k L T hp₁ hl₁).mp h₁
  have hpr₂ := (isDualHeatSolution_iff_isPrimalHeatFirstOrder k L T hp₂ hl₂).mp h₂
  have hθ_eq : heatDtPTheta (fun x t ↦ p₁ x t - p₂ x t) (fun x t ↦ l₁ x t - l₂ x t) =
      fun x t ↦ heatDtPTheta p₁ l₁ x t - heatDtPTheta p₂ l₂ x t := by
    ext x t; simp only [heatDtPTheta_apply]
    rw [partialX_sub (hasDerivAt_partialX_of_contDiff_two hp₁ x t).differentiableAt
      (hasDerivAt_partialX_of_contDiff_two hp₂ x t).differentiableAt,
      partialT_sub (hasDerivAt_partialT_of_contDiff_two hl₁ x t).differentiableAt
      (hasDerivAt_partialT_of_contDiff_two hl₂ x t).differentiableAt]; ring
  have hπ_eq : heatDtPPi k (fun x t ↦ p₁ x t - p₂ x t) (fun x t ↦ l₁ x t - l₂ x t) =
      fun x t ↦ heatDtPPi k p₁ l₁ x t - heatDtPPi k p₂ l₂ x t := by
    ext x t; simp only [heatDtPPi_apply]
    rw [partialX_sub (hasDerivAt_partialX_of_contDiff_two hl₁ x t).differentiableAt
      (hasDerivAt_partialX_of_contDiff_two hl₂ x t).differentiableAt]; ring
  rw [hθ_eq, hπ_eq, isPrimalHeatFirstOrder_iff]
  intro x hx t ht
  rcases hpr₁ x hx t ht with ⟨h1a, h1b⟩
  rcases hpr₂ x hx t ht with ⟨h2a, h2b⟩
  have hdθx1 := (differentiableAt_partialX_arg (contDiff_one_uncurry_partialX hp₁) x t).add
    (differentiableAt_partialX_arg (contDiff_one_uncurry_partialT hl₁) x t)
  have hdθx2 := (differentiableAt_partialX_arg (contDiff_one_uncurry_partialX hp₂) x t).add
    (differentiableAt_partialX_arg (contDiff_one_uncurry_partialT hl₂) x t)
  have hdθt1 := (differentiableAt_partialT_arg (contDiff_one_uncurry_partialX hp₁) x t).add
    (differentiableAt_partialT_arg (contDiff_one_uncurry_partialT hl₁) x t)
  have hdθt2 := (differentiableAt_partialT_arg (contDiff_one_uncurry_partialX hp₂) x t).add
    (differentiableAt_partialT_arg (contDiff_one_uncurry_partialT hl₂) x t)
  have hdπx1 : DifferentiableAt ℝ (fun y ↦ k * heatDtPPi k p₁ l₁ y t) x :=
    ((hasDerivAt_partialX_of_contDiff_two hp₁ x t).differentiableAt.sub
      ((differentiableAt_partialX_arg (contDiff_one_uncurry_partialX hl₁) x t).const_mul
        k)).const_mul k
  have hdπx2 : DifferentiableAt ℝ (fun y ↦ k * heatDtPPi k p₂ l₂ y t) x :=
    ((hasDerivAt_partialX_of_contDiff_two hp₂ x t).differentiableAt.sub
      ((differentiableAt_partialX_arg (contDiff_one_uncurry_partialX hl₂) x t).const_mul
        k)).const_mul k
  have hsub_kπ : (fun y s ↦ k * (heatDtPPi k p₁ l₁ y s - heatDtPPi k p₂ l₂ y s)) =
      fun y s ↦ k * heatDtPPi k p₁ l₁ y s - k * heatDtPPi k p₂ l₂ y s := by ext y s; ring
  rw [partialX_sub hdθx1 hdθx2, partialT_sub hdθt1 hdθt2, hsub_kπ, partialX_sub hdπx1 hdπx2]
  exact ⟨by linarith, by linarith⟩

/-- Bulk quadratic integral vanishing for the difference `(p, l) = (p₁ - p₂, l₁ - l₂)` of two
smooth solutions satisfying `IsAdmissibleDualHeatPairBC`. -/
theorem dualHeatDiff_bulkIntegral_eq_zero {k L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {p₁ l₁ p₂ l₂ : ℝ → ℝ → ℝ}
    (hp₁ : ContDiff ℝ 2 (Function.uncurry p₁)) (hl₁ : ContDiff ℝ 2 (Function.uncurry l₁))
    (hp₂ : ContDiff ℝ 2 (Function.uncurry p₂)) (hl₂ : ContDiff ℝ 2 (Function.uncurry l₂))
    (hsol₁ : IsDualHeatSolution k L T p₁ l₁) (hsol₂ : IsDualHeatSolution k L T p₂ l₂)
    (hbc : IsAdmissibleDualHeatPairBC k L T p₁ l₁ p₂ l₂) :
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      ((partialX (fun y s ↦ p₁ y s - p₂ y s) x t +
          partialT (fun y s ↦ l₁ y s - l₂ y s) x t) ^ 2 +
        ((p₁ x t - p₂ x t) - k * partialX (fun y s ↦ l₁ y s - l₂ y s) x t) ^ 2)) = 0 := by
  let p := fun x t ↦ p₁ x t - p₂ x t
  let l := fun x t ↦ l₁ x t - l₂ x t
  have hp : ContDiff ℝ 2 (Function.uncurry p) := by
    change ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Function.uncurry p₁ q - Function.uncurry p₂ q)
    exact hp₁.sub hp₂
  have hl : ContDiff ℝ 2 (Function.uncurry l) := by
    change ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Function.uncurry l₁ q - Function.uncurry l₂ q)
    exact hl₁.sub hl₂
  have hp1 : ContDiff ℝ 1 (Function.uncurry p) := hp.of_le (by norm_num)
  have hl1 : ContDiff ℝ 1 (Function.uncurry l) := hl.of_le (by norm_num)
  have hsol := isDualHeatSolution_sub hp₁ hl₁ hp₂ hl₂ hsol₁ hsol₂
  have hweak := dualHeatUnconstrainedWeakIdentity hL hT hp hl hsol hp1 hl1
  have hθ_sub : ∀ x t, partialX p x t + partialT l x t =
      heatDtPTheta p₁ l₁ x t - heatDtPTheta p₂ l₂ x t := fun x t ↦ by
    simp only [p, l, heatDtPTheta_apply]
    rw [partialX_sub (hasDerivAt_partialX_of_contDiff_two hp₁ x t).differentiableAt
      (hasDerivAt_partialX_of_contDiff_two hp₂ x t).differentiableAt,
      partialT_sub (hasDerivAt_partialT_of_contDiff_two hl₁ x t).differentiableAt
      (hasDerivAt_partialT_of_contDiff_two hl₂ x t).differentiableAt]; ring
  have hπ_sub : ∀ x t, p x t - k * partialX l x t =
      heatDtPPi k p₁ l₁ x t - heatDtPPi k p₂ l₂ x t := fun x t ↦ by
    simp only [p, l, heatDtPPi_apply]
    rw [partialX_sub (hasDerivAt_partialX_of_contDiff_two hl₁ x t).differentiableAt
      (hasDerivAt_partialX_of_contDiff_two hl₂ x t).differentiableAt]; ring
  rcases hbc with ⟨hleft, hright, hbot, htop⟩
  have hbnd_p : (∫ t in (0 : ℝ)..T,
      (p L t * (partialX p L t + partialT l L t) -
        p 0 t * (partialX p 0 t + partialT l 0 t))) = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hT.le] at ht
    rw [hθ_sub L t, hθ_sub 0 t]
    have hL0 : p L t * (heatDtPTheta p₁ l₁ L t - heatDtPTheta p₂ l₂ L t) = 0 := by
      rcases hright t ht with ⟨hθ, _⟩ | ⟨_, hpL⟩
      · rw [hθ, sub_self, mul_zero]
      · simp [p, hpL]
    have h00 : p 0 t * (heatDtPTheta p₁ l₁ 0 t - heatDtPTheta p₂ l₂ 0 t) = 0 := by
      rcases hleft t ht with ⟨hθ, _⟩ | ⟨_, hp0⟩
      · rw [hθ, sub_self, mul_zero]
      · simp [p, hp0]
    linarith
  have hbnd_lx : (∫ t in (0 : ℝ)..T,
      (l L t * (k * (p L t - k * partialX l L t)) -
        l 0 t * (k * (p 0 t - k * partialX l 0 t)))) = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hT.le] at ht
    rw [hπ_sub L t, hπ_sub 0 t]
    have hL0 : l L t * (k * (heatDtPPi k p₁ l₁ L t - heatDtPPi k p₂ l₂ L t)) = 0 := by
      rcases hright t ht with ⟨_, hlL⟩ | ⟨hπL, _⟩
      · simp [l, hlL]
      · rw [hπL, sub_self, mul_zero, mul_zero]
    have h00 : l 0 t * (k * (heatDtPPi k p₁ l₁ 0 t - heatDtPPi k p₂ l₂ 0 t)) = 0 := by
      rcases hleft t ht with ⟨_, hl0⟩ | ⟨hπ0, _⟩
      · simp [l, hl0]
      · rw [hπ0, sub_self, mul_zero, mul_zero]
    linarith
  have hbnd_tb : (∫ x in (0 : ℝ)..L,
      (l x T * (partialX p x T + partialT l x T) -
        l x 0 * (partialX p x 0 + partialT l x 0))) = 0 := by
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hL.le] at hx
    rw [hθ_sub x 0, hbot x hx, sub_self, mul_zero, sub_zero]
    simp [l, htop x hx]
  have hc1 : Continuous (Function.uncurry fun x t ↦
      partialX p x t * (partialX p x t + partialT l x t)) :=
    (continuous_uncurry_partialX hp1).mul (continuous_uncurry_heatDtPTheta hp1 hl1)
  have hc2 : Continuous (Function.uncurry fun x t ↦ p x t * (p x t - k * partialX l x t)) :=
    hp1.continuous.mul (continuous_uncurry_heatDtPPi k hp1 hl1)
  have hc3 : Continuous (Function.uncurry fun x t ↦
      partialT l x t * (partialX p x t + partialT l x t)) :=
    (continuous_uncurry_partialT hl1).mul (continuous_uncurry_heatDtPTheta hp1 hl1)
  have hc4 : Continuous (Function.uncurry fun x t ↦
      partialX l x t * (k * (p x t - k * partialX l x t))) :=
    (continuous_uncurry_partialX hl1).mul
      (continuous_const.mul (continuous_uncurry_heatDtPPi k hp1 hl1))
  have hcomb : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2)) =
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialX p x t * (partialX p x t + partialT l x t)) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, p x t * (p x t - k * partialX l x t)) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialT l x t * (partialX p x t + partialT l x t)) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialX l x t * (k * (p x t - k * partialX l x t))) := by
    have hi1 := intervalIntegrable_intX L 0 T hc1
    have hi2 := intervalIntegrable_intX L 0 T hc2
    have hi3 := intervalIntegrable_intX L 0 T hc3
    have hi4 := intervalIntegrable_intX L 0 T hc4
    rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_add (hi1.add hi2) hi3,
      ← intervalIntegral.integral_sub ((hi1.add hi2).add hi3) hi4]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hx1 := intervalIntegrable_sliceX 0 L t hc1
    have hx2 := intervalIntegrable_sliceX 0 L t hc2
    have hx3 := intervalIntegrable_sliceX 0 L t hc3
    have hx4 := intervalIntegrable_sliceX 0 L t hc4
    rw [← intervalIntegral.integral_add hx1 hx2, ← intervalIntegral.integral_add (hx1.add hx2) hx3,
      ← intervalIntegral.integral_sub ((hx1.add hx2).add hx3) hx4]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  change (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
    ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2)) = 0
  linarith [hweak, hbnd_p, hbnd_lx, hbnd_tb, hcomb]

/-- Pointwise DtP vanishing and backward heat equation $\partial_t l + k \partial_{xx} l = 0$ on
`[0, L] × [0, T]` for the difference `(p, l) = (p₁ - p₂, l₁ - l₂)` of two smooth dual solutions
satisfying `IsAdmissibleDualHeatPairBC`. -/
theorem dualHeatDiff_pointwise_and_backwardHeat {k L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {p₁ l₁ p₂ l₂ : ℝ → ℝ → ℝ}
    (hp₁ : ContDiff ℝ 2 (Function.uncurry p₁)) (hl₁ : ContDiff ℝ 2 (Function.uncurry l₁))
    (hp₂ : ContDiff ℝ 2 (Function.uncurry p₂)) (hl₂ : ContDiff ℝ 2 (Function.uncurry l₂))
    (hsol₁ : IsDualHeatSolution k L T p₁ l₁) (hsol₂ : IsDualHeatSolution k L T p₂ l₂)
    (hbc : IsAdmissibleDualHeatPairBC k L T p₁ l₁ p₂ l₂) :
    ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T,
      partialX (fun y s ↦ p₁ y s - p₂ y s) x t +
          partialT (fun y s ↦ l₁ y s - l₂ y s) x t = 0 ∧
        (p₁ x t - p₂ x t) - k * partialX (fun y s ↦ l₁ y s - l₂ y s) x t = 0 ∧
        partialT (fun y s ↦ l₁ y s - l₂ y s) x t +
          k * partialXX (fun y s ↦ l₁ y s - l₂ y s) x t = 0 := by
  let p := fun x t ↦ p₁ x t - p₂ x t
  let l := fun x t ↦ l₁ x t - l₂ x t
  have hp : ContDiff ℝ 2 (Function.uncurry p) := by
    change ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Function.uncurry p₁ q - Function.uncurry p₂ q)
    exact hp₁.sub hp₂
  have hl : ContDiff ℝ 2 (Function.uncurry l) := by
    change ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Function.uncurry l₁ q - Function.uncurry l₂ q)
    exact hl₁.sub hl₂
  have hp1 : ContDiff ℝ 1 (Function.uncurry p) := hp.of_le (by norm_num)
  have hl1 : ContDiff ℝ 1 (Function.uncurry l) := hl.of_le (by norm_num)
  have hbulk := dualHeatDiff_bulkIntegral_eq_zero hL hT hp₁ hl₁ hp₂ hl₂ hsol₁ hsol₂ hbc
  let G : ℝ → ℝ → ℝ := fun x t ↦
    (partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2
  have hG_cont : Continuous (Function.uncurry G) := by
    change Continuous fun q : ℝ × ℝ ↦
      (Function.uncurry (heatDtPTheta p l) q) ^ 2 + (Function.uncurry (heatDtPPi k p l) q) ^ 2
    exact ((continuous_uncurry_heatDtPTheta hp1 hl1).pow 2).add
      ((continuous_uncurry_heatDtPPi k hp1 hl1).pow 2)
  have houter_cont : Continuous fun t ↦ ∫ x in (0 : ℝ)..L, G x t :=
    (contDiff_zero.mpr (hG_cont.comp continuous_swap)).parametric_intervalIntegral.continuous
  have hG_nn : ∀ x t, 0 ≤ G x t := fun x t ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have houter_zero := eq_zero_on_Icc_of_intervalIntegral_eq_zero hT houter_cont.continuousOn
    (fun t _ ↦ intervalIntegral.integral_nonneg hL.le fun x _ ↦ hG_nn x t) hbulk
  have hG_zero : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T, G x t = 0 := fun x hx t ht ↦
    eq_zero_on_Icc_of_intervalIntegral_eq_zero hL
      (show Continuous fun y ↦ G y t from
        hG_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun y _ ↦ hG_nn y t) (houter_zero t ht) x hx
  have hθ_zero : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T, partialX p x t + partialT l x t = 0 :=
    fun x hx t ht ↦ by
      nlinarith [hG_zero x hx t ht, sq_nonneg (partialX p x t + partialT l x t),
        sq_nonneg (p x t - k * partialX l x t)]
  have hπ_zero : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T, p x t - k * partialX l x t = 0 :=
    fun x hx t ht ↦ by
      nlinarith [hG_zero x hx t ht, sq_nonneg (partialX p x t + partialT l x t),
        sq_nonneg (p x t - k * partialX l x t)]
  have hbwd_Ioo : ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, partialT l x t + k * partialXX l x t = 0 :=
    fun x hx t ht ↦ by
      have hpeq : ∀ᶠ y in nhds x, p y t = k * partialX l y t := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        linarith [hπ_zero y (Set.Ioo_subset_Icc_self hy) t (Set.Ioo_subset_Icc_self ht)]
      have hpx : partialX p x t = k * partialXX l x t := by
        rw [partialX_apply, Filter.EventuallyEq.deriv_eq hpeq,
          ← partialX_apply (fun y s ↦ k * partialX l y s) x t,
          partialX_const_mul, ← partialXX_apply]
      linarith [hθ_zero x (Set.Ioo_subset_Icc_self hx) t (Set.Ioo_subset_Icc_self ht), hpx]
  have hbwd_cont : Continuous (Function.uncurry fun x t ↦ partialT l x t + k * partialXX l x t) :=
    (continuous_uncurry_partialT hl1).add (continuous_const.mul (continuous_uncurry_partialXX hl))
  have hbwd_Icc := eq_zero_on_Icc_of_eq_zero_on_Ioo hL hT hbwd_cont.continuousOn hbwd_Ioo
  exact fun x hx t ht ↦ ⟨hθ_zero x hx t ht, hπ_zero x hx t ht, hbwd_Icc x hx t ht⟩

/-- Slice energy functional $\Lambda(t) = \frac{1}{2} \int_0^L l(x, t)^2\,dx$ for the dual
multiplier field $l$. -/
def dualHeatSliceEnergy (L : ℝ) (l : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (l x t) ^ 2

/-- Definitional unfolding of `dualHeatSliceEnergy`. -/
theorem dualHeatSliceEnergy_def (L : ℝ) (l : ℝ → ℝ → ℝ) :
    dualHeatSliceEnergy L l = fun t ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (l x t) ^ 2 := by rfl

/-- Pointwise evaluation of `dualHeatSliceEnergy`. -/
@[simp, grind =]
theorem dualHeatSliceEnergy_apply (L : ℝ) (l : ℝ → ℝ → ℝ) (t : ℝ) :
    dualHeatSliceEnergy L l t = (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (l x t) ^ 2 := by rfl

/-- Nonnegativity of `dualHeatSliceEnergy L l t` for `0 ≤ L`. -/
theorem dualHeatSliceEnergy_nonneg {L : ℝ} (hL : 0 ≤ L) (l : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ dualHeatSliceEnergy L l t := by
  rw [dualHeatSliceEnergy_apply]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _)

/-- Exact Leibniz differentiation of `dualHeatSliceEnergy L l` for any $C^1$ field `l`:
$\Lambda'(t) = \int_0^L l(x, t) \partial_t l(x, t)\,dx$. -/
theorem hasDerivAt_dualHeatSliceEnergy_raw (L : ℝ) {l : ℝ → ℝ → ℝ}
    (hl : ContDiff ℝ 1 (Function.uncurry l)) (t : ℝ) :
    HasDerivAt (dualHeatSliceEnergy L l) (∫ x in (0 : ℝ)..L, l x t * partialT l x t) t := by
  let F : ℝ → ℝ → ℝ := fun s x ↦ (1 / 2 : ℝ) * (l x s) ^ 2
  let F' : ℝ → ℝ → ℝ := fun s x ↦ l x s * partialT l x s
  have hF_cont : Continuous (Function.uncurry F) :=
    continuous_const.mul ((hl.continuous.comp continuous_swap).pow 2)
  have hF'_cont : Continuous (Function.uncurry F') :=
    (hl.continuous.comp continuous_swap).mul ((continuous_uncurry_partialT hl).comp continuous_swap)
  let K : Set ℝ := Set.Icc (t - 1) (t + 1)
  have hK : K ∈ nhds t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod (isCompact_uIcc (a := 0) (b := L))).exists_bound_of_continuousOn
      hF'_cont.continuousOn
  have h_meas : ∀ᶠ s in nhds t,
      MeasureTheory.AEStronglyMeasurable (F s) (MeasureTheory.volume.restrict (Set.uIoc 0 L)) :=
    Filter.Eventually.of_forall fun s ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have h_int : IntervalIntegrable (F t) MeasureTheory.volume 0 L :=
    (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L
  have h'_meas : MeasureTheory.AEStronglyMeasurable (F' t)
      (MeasureTheory.volume.restrict (Set.uIoc 0 L)) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc 0 L → ∀ s ∈ K, ‖F' s x‖ ≤ M :=
    Filter.Eventually.of_forall fun x hx s hs ↦ hM (s, x) ⟨hs, Set.uIoc_subset_uIcc hx⟩
  have h_diff : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc 0 L → ∀ s ∈ K,
      HasDerivAt (fun s' ↦ F s' x) (F' s x) s :=
    Filter.Eventually.of_forall fun x _ s _ ↦ by
      convert ((hasDerivAt_partialT hl x s).pow 2).const_mul (1 / 2 : ℝ) using 1
      simp [F']; ring
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hK h_meas h_int h'_meas h_bound intervalIntegrable_const h_diff).2
  have hfun : dualHeatSliceEnergy L l = fun s ↦ ∫ x in (0 : ℝ)..L, F s x := by
    ext s; simp [dualHeatSliceEnergy_apply, F, intervalIntegral.integral_const_mul]
  rwa [← hfun] at hmain

/-- Exact time derivative $\Lambda'(t) = k \int_0^L (\partial_x l(x, t))^2\,dx$ of the slice energy
for a $C^2$ field $l$ satisfying the backward heat equation $\partial_t l + k \partial_{xx} l = 0$
on `[0, L]` (`0 ≤ L`) and lateral boundary vanishing $l(0, t) \partial_x l(0, t) = 0$ and
$l(L, t) \partial_x l(L, t) = 0$. -/
theorem hasDerivAt_dualHeatSliceEnergy {k L : ℝ} (hL : 0 ≤ L) {l : ℝ → ℝ → ℝ}
    (hl : ContDiff ℝ 2 (Function.uncurry l)) {t : ℝ}
    (hbwd : ∀ x ∈ Set.Icc 0 L, partialT l x t + k * partialXX l x t = 0)
    (hlat0 : l 0 t * partialX l 0 t = 0) (hlatL : l L t * partialX l L t = 0) :
    HasDerivAt (dualHeatSliceEnergy L l) (k * ∫ x in (0 : ℝ)..L, (partialX l x t) ^ 2) t := by
  have hl1 : ContDiff ℝ 1 (Function.uncurry l) := hl.of_le (by norm_num)
  have hraw := hasDerivAt_dualHeatSliceEnergy_raw L hl1 t
  have hibp := spatial_ibp L t hl1 (contDiff_one_uncurry_partialX hl)
  rw [hlatL, hlat0, sub_zero] at hibp
  have hc1 := intervalIntegrable_sliceX (F := fun x s ↦ partialX l x s * partialX l x s) 0 L t
    ((continuous_uncurry_partialX hl1).mul (continuous_uncurry_partialX hl1))
  have hc2 := intervalIntegrable_sliceX (F := fun x s ↦ l x s * partialXX l x s) 0 L t
    (hl1.continuous.mul (continuous_uncurry_partialXX hl))
  have hsplit : (∫ x in (0 : ℝ)..L, partialX l x t * partialX l x t) +
      (∫ x in (0 : ℝ)..L, l x t * partialXX l x t) = 0 := by
    rw [← intervalIntegral.integral_add hc1 hc2]
    simpa only [partialXX_apply] using hibp
  have hcongr : (∫ x in (0 : ℝ)..L, l x t * partialT l x t) =
      ∫ x in (0 : ℝ)..L, -(k * (l x t * partialXX l x t)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hL] at hx
    rw [show partialT l x t = -k * partialXX l x t by linarith [hbwd x hx]]; ring
  have hsq : (∫ x in (0 : ℝ)..L, (partialX l x t) ^ 2) =
      ∫ x in (0 : ℝ)..L, partialX l x t * partialX l x t :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  have heq : (∫ x in (0 : ℝ)..L, l x t * partialT l x t) =
      k * ∫ x in (0 : ℝ)..L, (partialX l x t) ^ 2 := by
    rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hsq,
      show (∫ x in (0 : ℝ)..L, l x t * partialXX l x t) =
        -(∫ x in (0 : ℝ)..L, partialX l x t * partialX l x t) by linarith [hsplit]]
    ring
  rwa [heq] at hraw

/-- Energy monotonicity and terminal vanishing for the difference `l = l₁ - l₂` of two smooth
solutions under `IsAdmissibleDualHeatPairBC`. -/
theorem dualHeatDiff_sliceEnergy_mono_and_top_zero {k L T : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hT : 0 < T) {p₁ l₁ p₂ l₂ : ℝ → ℝ → ℝ}
    (hp₁ : ContDiff ℝ 2 (Function.uncurry p₁)) (hl₁ : ContDiff ℝ 2 (Function.uncurry l₁))
    (hp₂ : ContDiff ℝ 2 (Function.uncurry p₂)) (hl₂ : ContDiff ℝ 2 (Function.uncurry l₂))
    (hsol₁ : IsDualHeatSolution k L T p₁ l₁) (hsol₂ : IsDualHeatSolution k L T p₂ l₂)
    (hbc : IsAdmissibleDualHeatPairBC k L T p₁ l₁ p₂ l₂) :
    dualHeatSliceEnergy L (fun x t ↦ l₁ x t - l₂ x t) T = 0 ∧
      ∀ t ∈ Set.Icc 0 T,
        0 ≤ dualHeatSliceEnergy L (fun x s ↦ l₁ x s - l₂ x s) T -
          dualHeatSliceEnergy L (fun x s ↦ l₁ x s - l₂ x s) t := by
  let l := fun x t ↦ l₁ x t - l₂ x t
  have hl : ContDiff ℝ 2 (Function.uncurry l) := by
    change ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Function.uncurry l₁ q - Function.uncurry l₂ q)
    exact hl₁.sub hl₂
  have hl1 : ContDiff ℝ 1 (Function.uncurry l) := hl.of_le (by norm_num)
  have hpt := dualHeatDiff_pointwise_and_backwardHeat hL hT hp₁ hl₁ hp₂ hl₂ hsol₁ hsol₂ hbc
  rcases hbc with ⟨hleft, hright, _, htop⟩
  have hlat0 : ∀ s ∈ Set.Icc 0 T, l 0 s * partialX l 0 s = 0 := fun s hs ↦ by
    rcases hleft s hs with ⟨_, hl0⟩ | ⟨_, hp0⟩
    · simp [l, hl0]
    · have hπ0 := (hpt 0 ⟨le_rfl, hL.le⟩ s hs).2.1
      have hkx : k * partialX l 0 s = 0 := by
        change k * partialX (fun y r ↦ l₁ y r - l₂ y r) 0 s = 0; linarith
      rw [(mul_eq_zero.mp hkx).resolve_left hk.ne', mul_zero]
  have hlatL : ∀ s ∈ Set.Icc 0 T, l L s * partialX l L s = 0 := fun s hs ↦ by
    rcases hright s hs with ⟨_, hlL⟩ | ⟨_, hpL⟩
    · simp [l, hlL]
    · have hπL := (hpt L ⟨hL.le, le_rfl⟩ s hs).2.1
      have hkx : k * partialX l L s = 0 := by
        change k * partialX (fun y r ↦ l₁ y r - l₂ y r) L s = 0; linarith
      rw [(mul_eq_zero.mp hkx).resolve_left hk.ne', mul_zero]
  have htop_zero : dualHeatSliceEnergy L l T = 0 := by
    rw [dualHeatSliceEnergy_apply]
    have hint0 : (∫ x in (0 : ℝ)..L, (l x T) ^ 2) = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hL.le] at hx; simp [l, htop x hx]
    simp [hint0]
  refine ⟨htop_zero, fun t ht ↦ ?_⟩
  have hderiv : ∀ s ∈ Set.uIcc t T, HasDerivAt (dualHeatSliceEnergy L l)
      (k * ∫ x in (0 : ℝ)..L, (partialX l x s) ^ 2) s := fun s hs ↦ by
    rw [Set.uIcc_of_le ht.2] at hs
    have hs_Icc : s ∈ Set.Icc 0 T := ⟨ht.1.trans hs.1, hs.2⟩
    exact hasDerivAt_dualHeatSliceEnergy hL.le hl
      (fun x hx ↦ (hpt x hx s hs_Icc).2.2) (hlat0 s hs_Icc) (hlatL s hs_Icc)
  have hsq_cont : Continuous (Function.uncurry fun x s ↦ (partialX l x s) ^ 2) :=
    (continuous_uncurry_partialX hl1).pow 2
  have hd_cont : Continuous fun s ↦ k * ∫ x in (0 : ℝ)..L, (partialX l x s) ^ 2 :=
    continuous_const.mul
      (contDiff_zero.mpr (hsq_cont.comp continuous_swap)).parametric_intervalIntegral.continuous
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hd_cont.intervalIntegrable (μ := MeasureTheory.volume) t T)]
  exact intervalIntegral.integral_nonneg ht.2 fun _ _ ↦
    mul_nonneg hk.le (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)

/-- Formal uniqueness theorem for smooth solutions of the dual heat PDE system on
`[0, L] × [0, T]` (`0 < k`, `0 < L`, `0 < T`) under `IsAdmissibleDualHeatPairBC`:
any two $C^2$ solutions `(p₁, l₁)` and `(p₂, l₂)` agree everywhere on `[0, L] × [0, T]`. -/
theorem dualHeatSolution_unique {k L T : ℝ} (hk : 0 < k) (hL : 0 < L) (hT : 0 < T)
    {p₁ l₁ p₂ l₂ : ℝ → ℝ → ℝ}
    (hp₁ : ContDiff ℝ 2 (Function.uncurry p₁)) (hl₁ : ContDiff ℝ 2 (Function.uncurry l₁))
    (hp₂ : ContDiff ℝ 2 (Function.uncurry p₂)) (hl₂ : ContDiff ℝ 2 (Function.uncurry l₂))
    (hsol₁ : IsDualHeatSolution k L T p₁ l₁) (hsol₂ : IsDualHeatSolution k L T p₂ l₂)
    (hbc : IsAdmissibleDualHeatPairBC k L T p₁ l₁ p₂ l₂) :
    ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T, p₁ x t = p₂ x t ∧ l₁ x t = l₂ x t := by
  let l := fun x t ↦ l₁ x t - l₂ x t
  have hl : ContDiff ℝ 2 (Function.uncurry l) := by
    change ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Function.uncurry l₁ q - Function.uncurry l₂ q)
    exact hl₁.sub hl₂
  have hpt := dualHeatDiff_pointwise_and_backwardHeat hL hT hp₁ hl₁ hp₂ hl₂ hsol₁ hsol₂ hbc
  rcases dualHeatDiff_sliceEnergy_mono_and_top_zero hk hL hT hp₁ hl₁ hp₂ hl₂ hsol₁ hsol₂ hbc
    with ⟨htop_zero, hmono⟩
  have hl_zero : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T, l x t = 0 := fun x hx t ht ↦ by
    have hE0 : dualHeatSliceEnergy L l t = 0 := by
      linarith [dualHeatSliceEnergy_nonneg hL.le l t, hmono t ht]
    rw [dualHeatSliceEnergy_apply] at hE0
    have hint0 : (∫ y in (0 : ℝ)..L, (l y t) ^ 2) = 0 := by linarith
    have hcont_slice : Continuous fun y ↦ (l y t) ^ 2 :=
      (hl.continuous.comp (continuous_id.prodMk continuous_const)).pow 2
    exact sq_eq_zero_iff.mp (eq_zero_on_Icc_of_intervalIntegral_eq_zero hL
      hcont_slice.continuousOn (fun _ _ ↦ sq_nonneg _) hint0 x hx)
  have hp_Ioo : ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, p₁ x t - p₂ x t = 0 := fun x hx t ht ↦ by
    have ht_cc := Set.Ioo_subset_Icc_self ht
    have hleq : ∀ᶠ y in nhds x, l y t = 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hl_zero y (Set.Ioo_subset_Icc_self hy) t ht_cc
    have hlx : partialX (fun y s ↦ l₁ y s - l₂ y s) x t = 0 := by
      change partialX l x t = 0
      rw [partialX_apply, Filter.EventuallyEq.deriv_eq hleq, deriv_const]
    have hπ := (hpt x (Set.Ioo_subset_Icc_self hx) t ht_cc).2.1
    rw [hlx, mul_zero, sub_zero] at hπ
    exact hπ
  have hp_cont : Continuous (Function.uncurry fun x t ↦ p₁ x t - p₂ x t) :=
    hp₁.continuous.sub hp₂.continuous
  have hp_zero := eq_zero_on_Icc_of_eq_zero_on_Ioo hL hT hp_cont.continuousOn hp_Ioo
  exact fun x hx t ht ↦ ⟨sub_eq_zero.mp (hp_zero x hx t ht), sub_eq_zero.mp (hl_zero x hx t ht)⟩

end Papers.arxiv_2304_09418
