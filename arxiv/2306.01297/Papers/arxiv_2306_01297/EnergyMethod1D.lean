module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nordström, "Nonlinear Boundary
   Conditions for Initial Boundary Value Problems with Applications in Computational Fluid
   Dynamics", arXiv:2306.01297, https://arxiv.org/abs/2306.01297, DOI:
   https://doi.org/10.1016/j.jcp.2023.112685. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import Papers.arxiv_2306_01297.EnergyMethod
public import Papers.arxiv_2306_01297.ViscousEnergyMethod
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 1D Energy Method on Bounded Intervals and 2D Unit-Disk Witnesses

Formalizes the 1D bounded-interval `(a, b)` counterparts of Section 3 (`sec:theory`) of Jan
Nordström, "Nonlinear Boundary Conditions for Initial Boundary Value Problems with Applications in
Computational Fluid Dynamics" (`arXiv:2306.01297v2`, `BC_CFD_NEW_VISC_V10.tex`): inviscid energy
rate, conservation, and strong boundedness (exact factor `2`), quadratic entropy conservation, and
viscous energy boundedness for `ε ≥ 0`, together with concrete 2D unit-disk non-vacuity witnesses
for `EnergyMethod.lean`.

## Source correspondence

* `arXiv:2306.01297v2` (`BC_CFD_NEW_VISC_V10.tex`): Section 3 (`sec:theory`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01297

open Filter Matrix MeasureTheory Set TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Interval

/-! ### 1. 1D Differential Operators, Energy Functionals, and Predicates -/

section Energy1DDefinitions

variable {n : ℕ}

/-- Temporal derivative `U_t(t, x)` of a 1D space-time state `U : ℝ → ℝ → ℝⁿ`. -/
@[expose] def timeDeriv1D (U : ℝ → ℝ → Fin n → ℝ) (t x : ℝ) : Fin n → ℝ := deriv (fun s ↦ U s x) t
@[simp] theorem timeDeriv1D_apply (U : ℝ → ℝ → Fin n → ℝ) (t x : ℝ) :
    timeDeriv1D U t x = deriv (fun s ↦ U s x) t := rfl

/-- Spatial derivative `u_x(x)` of a 1D state `u : ℝ → ℝⁿ`. -/
@[expose] def spaceDeriv1D (u : ℝ → Fin n → ℝ) (x : ℝ) : Fin n → ℝ := deriv u x
@[simp] theorem spaceDeriv1D_apply (u : ℝ → Fin n → ℝ) (x : ℝ) :
    spaceDeriv1D u x = deriv u x := rfl

/-- 1D `P`-energy norm squared `∫_a^b U(t, x)ᵀ P U(t, x) dx`. -/
@[expose] def energyNormSq1D (a b : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → ℝ → Fin n → ℝ) (t : ℝ) : ℝ := ∫ x in a..b, U t x ⬝ᵥ (P *ᵥ U t x)
theorem energyNormSq1D_def (a b : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → ℝ → Fin n → ℝ) (t : ℝ) :
    energyNormSq1D a b P U t = ∫ x in a..b, U t x ⬝ᵥ (P *ᵥ U t x) := rfl

/-- 1D `P`-energy norm squared of initial data `F : ℝ → ℝⁿ`. -/
@[expose]
def initialEnergyNormSq1D (a b : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (F : ℝ → Fin n → ℝ) : ℝ :=
  ∫ x in a..b, F x ⬝ᵥ (P *ᵥ F x)
theorem initialEnergyNormSq1D_def (a b : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (F : ℝ → Fin n → ℝ) :
    initialEnergyNormSq1D a b P F = ∫ x in a..b, F x ⬝ᵥ (P *ᵥ F x) := rfl

/-- 1D inviscid boundary flux `[Uᵀ A(V) U]_a^b`. -/
@[expose] def boundaryEnergyFlux1D (a b : ℝ) (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (V U : ℝ → ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  U t b ⬝ᵥ (A (V t b) *ᵥ U t b) - U t a ⬝ᵥ (A (V t a) *ᵥ U t a)
theorem boundaryEnergyFlux1D_def (a b : ℝ) (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (V U : ℝ → ℝ → Fin n → ℝ) (t : ℝ) :
    boundaryEnergyFlux1D a b A V U t =
      U t b ⬝ᵥ (A (V t b) *ᵥ U t b) - U t a ⬝ᵥ (A (V t a) *ᵥ U t a) := rfl

/-- 1D viscous boundary flux `[Uᵀ D]_a^b = U(t,b)ᵀ D(t,b) - U(t,a)ᵀ D(t,a)`. -/
@[expose] def viscousBoundaryFlux1D (a b : ℝ) (D U : ℝ → ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  U t b ⬝ᵥ D t b - U t a ⬝ᵥ D t a
theorem viscousBoundaryFlux1D_def (a b : ℝ) (D U : ℝ → ℝ → Fin n → ℝ) (t : ℝ) :
    viscousBoundaryFlux1D a b D U t = U t b ⬝ᵥ D t b - U t a ⬝ᵥ D t a := rfl

/-- 1D boundary data squared norm `G(t,a)ᵀ G(t,a) + G(t,b)ᵀ G(t,b)`. -/
@[expose] def boundaryDataNormSq1D {m : ℕ} (a b : ℝ) (G : ℝ → ℝ → Fin m → ℝ) (t : ℝ) : ℝ :=
  G t a ⬝ᵥ G t a + G t b ⬝ᵥ G t b
theorem boundaryDataNormSq1D_def {m : ℕ} (a b : ℝ) (G : ℝ → ℝ → Fin m → ℝ) (t : ℝ) :
    boundaryDataNormSq1D a b G t = G t a ⬝ᵥ G t a + G t b ⬝ᵥ G t b := rfl

/-- Pointwise 1D skew-form IBVP on `[a, b]` with viscosity `ε` and viscous flux `D`. -/
@[expose] def SolvesSkewFormIBVP1D (a b : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (A B C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (D V U : ℝ → ℝ → Fin n → ℝ) (F : ℝ → Fin n → ℝ) : Prop :=
  (∀ x ∈ Icc a b, U 0 x = F x) ∧ ∀ t ≥ (0 : ℝ), ∀ x ∈ Icc a b,
    P *ᵥ timeDeriv1D U t x + spaceDeriv1D (fun y ↦ A (V t y) *ᵥ U t y) x +
      B (V t x) *ᵥ spaceDeriv1D (U t) x + C (V t x) *ᵥ U t x = ε • spaceDeriv1D (D t) x
theorem solvesSkewFormIBVP1D_iff (a b : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (A B C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (D V U : ℝ → ℝ → Fin n → ℝ) (F : ℝ → Fin n → ℝ) :
    SolvesSkewFormIBVP1D a b P A B C ε D V U F ↔
      (∀ x ∈ Icc a b, U 0 x = F x) ∧ ∀ t ≥ (0 : ℝ), ∀ x ∈ Icc a b,
        P *ᵥ timeDeriv1D U t x + spaceDeriv1D (fun y ↦ A (V t y) *ᵥ U t y) x +
          B (V t x) *ᵥ spaceDeriv1D (U t) x + C (V t x) *ᵥ U t x = ε • spaceDeriv1D (D t) x :=
  Iff.rfl

/-- 1D matrix skew-symmetry conditions `B(v) - A(v)ᵀ = 0` and `C(v) + C(v)ᵀ = 0`. -/
def IsSkewSymmetricSystem1D (A B C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ v, B v - (A v)ᵀ = 0) ∧ (∀ v, C v + (C v)ᵀ = 0)
theorem isSkewSymmetricSystem1D_iff {A B C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} :
    IsSkewSymmetricSystem1D A B C ↔ (∀ v, B v = (A v)ᵀ) ∧ (∀ v, C v + (C v)ᵀ = 0) := by
  simp [IsSkewSymmetricSystem1D, sub_eq_zero]

/-- 1D energy conservation: `d/dt ‖U(t)‖_P^2 = -2 [Uᵀ A(V) U]_a^b` for all `t ≥ 0`. -/
@[expose] def IsEnergyConserving1D (a b : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (V U : ℝ → ℝ → Fin n → ℝ) : Prop :=
  ∀ t ≥ (0 : ℝ), HasDerivAt (energyNormSq1D a b P U) (-2 * boundaryEnergyFlux1D a b A V U t) t
theorem isEnergyConserving1D_iff (a b : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (V U : ℝ → ℝ → Fin n → ℝ) :
    IsEnergyConserving1D a b P A V U ↔ ∀ t ≥ (0 : ℝ),
      HasDerivAt (energyNormSq1D a b P U) (-2 * boundaryEnergyFlux1D a b A V U t) t := Iff.rfl

/-- 1D homogeneous energy boundedness: `‖U(t)‖_P^2 ≤ ‖F‖_P^2` for all `t ≥ 0`. -/
@[expose] def IsEnergyBounded1D (a b : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → ℝ → Fin n → ℝ) (F : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ≥ (0 : ℝ), energyNormSq1D a b P U t ≤ initialEnergyNormSq1D a b P F
theorem isEnergyBounded1D_iff (a b : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → ℝ → Fin n → ℝ) (F : ℝ → Fin n → ℝ) :
    IsEnergyBounded1D a b P U F ↔
      ∀ t ≥ (0 : ℝ), energyNormSq1D a b P U t ≤ initialEnergyNormSq1D a b P F := Iff.rfl

/-- 1D strong energy boundedness with inhomogeneous boundary data `G` and exact factor `2`. -/
@[expose] def IsStronglyEnergyBounded1D {m : ℕ} (a b : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → ℝ → Fin n → ℝ) (F : ℝ → Fin n → ℝ) (G : ℝ → ℝ → Fin m → ℝ) : Prop :=
  ∀ t ≥ (0 : ℝ), energyNormSq1D a b P U t ≤
    initialEnergyNormSq1D a b P F + 2 * ∫ τ in (0 : ℝ)..t, boundaryDataNormSq1D a b G τ
theorem isStronglyEnergyBounded1D_iff {m : ℕ} (a b : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → ℝ → Fin n → ℝ) (F : ℝ → Fin n → ℝ) (G : ℝ → ℝ → Fin m → ℝ) :
    IsStronglyEnergyBounded1D a b P U F G ↔ ∀ t ≥ (0 : ℝ), energyNormSq1D a b P U t ≤
      initialEnergyNormSq1D a b P F + 2 * ∫ τ in (0 : ℝ)..t, boundaryDataNormSq1D a b G τ :=
  Iff.rfl

end Energy1DDefinitions

/-! ### 2. 1D Calculus Helpers -/

section CalculusHelpers1D

variable {n : ℕ}

private lemma contDiff1D_space {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → ℝ → X} (hf : ContDiff ℝ 1 f.uncurry) (t : ℝ) : ContDiff ℝ 1 (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff1D_time {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → ℝ → X} (hf : ContDiff ℝ 1 f.uncurry) (x : ℝ) : ContDiff ℝ 1 (fun s ↦ f s x) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma hasDerivAt_dotProduct1D {u w : ℝ → Fin n → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    HasDerivAt (fun y ↦ u y ⬝ᵥ w y) (deriv u x ⬝ᵥ w x + u x ⬝ᵥ deriv w x) x := by
  have hsum : HasDerivAt (∑ i : Fin n, fun y ↦ u y i * w y i)
      (∑ i : Fin n, (deriv u x i * w x i + u x i * deriv w x i)) x :=
    HasDerivAt.sum fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt x
        hu.hasDerivAt).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          i).hasFDerivAt.comp_hasDerivAt x hw.hasDerivAt)
  have heq : (∑ i : Fin n, fun y ↦ u y i * w y i) = fun y ↦ u y ⬝ᵥ w y := by
    ext y; simp [dotProduct]
  rw [heq] at hsum; exact hsum.congr_deriv (by rw [Finset.sum_add_distrib]; rfl)

private lemma hasDerivAt_quadForm1D (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.IsSymm)
    {u : ℝ → Fin n → ℝ} {t : ℝ} (hu : DifferentiableAt ℝ u t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ (P *ᵥ u s)) (2 * (u t ⬝ᵥ (P *ᵥ deriv u t))) t := by
  have hPu : HasDerivAt (fun s ↦ P *ᵥ u s) (P *ᵥ deriv u t) t :=
    (LinearMap.toContinuousLinearMap (Matrix.toLin' P)).hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt
  have hd := hasDerivAt_dotProduct1D hu hPu.differentiableAt; rw [hPu.deriv] at hd
  have hcomm : deriv u t ⬝ᵥ (P *ᵥ u t) = u t ⬝ᵥ (P *ᵥ deriv u t) := by
    calc deriv u t ⬝ᵥ (P *ᵥ u t) = deriv u t ⬝ᵥ (Pᵀ *ᵥ u t) := by rw [hP.eq]
      _ = u t ⬝ᵥ (P *ᵥ deriv u t) := Matrix.dotProduct_transpose_mulVec P (deriv u t) (u t)
  exact hd.congr_deriv (by rw [hcomm]; ring)

private lemma contDiff1D_mat_mulVec {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun v ↦ A v i j))
    {v u : ℝ → Fin n → ℝ} (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (fun x ↦ A (v x) *ᵥ u x) := by
  rw [contDiff_pi]; intro i
  have hrow : (fun x ↦ (A (v x) *ᵥ u x) i) = fun x ↦ ∑ j : Fin n, A (v x) i j * u x j := by
    ext x; simp [Matrix.mulVec, dotProduct]
  rw [hrow]
  exact ContDiff.sum fun j _ ↦ ((hA i j).comp hv).mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.comp hu)

private lemma continuous_timeDeriv1D {U : ℝ → ℝ → Fin n → ℝ}
    (hU : ContDiff ℝ 1 U.uncurry) (t : ℝ) : Continuous (timeDeriv1D U t) := by
  have htd : timeDeriv1D U t = fun x ↦ fderiv ℝ U.uncurry (t, x) (1, 0) := by
    ext x i
    have hp : HasFDerivAt (fun s : ℝ ↦ (s, x))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) t :=
      (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const x t)
    have hcomp := (hU.differentiable (by simp) (t, x)).hasFDerivAt.comp t hp
    change deriv (Function.uncurry U ∘ fun s : ℝ ↦ (s, x)) t i = fderiv ℝ U.uncurry (t, x) (1, 0) i
    rw [hcomp.hasDerivAt.deriv]; rfl
  rw [htd]
  exact ((hU.continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const

private lemma skew_volume_terms_zero_1D
    {A B C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hskew : IsSkewSymmetricSystem1D A B C) (v u ux : Fin n → ℝ) :
    (ux ⬝ᵥ (A v *ᵥ u) - u ⬝ᵥ (B v *ᵥ ux)) - u ⬝ᵥ (C v *ᵥ u) = 0 := by
  rw [isSkewSymmetricSystem1D_iff] at hskew
  have h1 : ux ⬝ᵥ (A v *ᵥ u) - u ⬝ᵥ (B v *ᵥ ux) = 0 := by
    rw [hskew.1 v, Matrix.dotProduct_transpose_mulVec, sub_self]
  have h2 : u ⬝ᵥ (C v *ᵥ u) = 0 := by
    have hdot := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ u ⬝ᵥ (M *ᵥ u)) (hskew.2 v)
    simp only [add_mulVec, dotProduct_add, dotProduct_zero, zero_mulVec,
      Matrix.dotProduct_transpose_mulVec] at hdot
    linarith
  linarith

private lemma energy_rate_sum_1D (a b : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, ContDiff ℝ 1 (fun v ↦ A v i j))
    {V U : ℝ → ℝ → Fin n → ℝ} (hV : ContDiff ℝ 1 V.uncurry) (hU : ContDiff ℝ 1 U.uncurry)
    (t : ℝ) :
    (∫ x in a..b, U t x ⬝ᵥ (P *ᵥ timeDeriv1D U t x)) + boundaryEnergyFlux1D a b A V U t =
      ∫ x in a..b, (U t x ⬝ᵥ (P *ᵥ timeDeriv1D U t x) +
        (spaceDeriv1D (U t) x ⬝ᵥ (A (V t x) *ᵥ U t x) +
          U t x ⬝ᵥ spaceDeriv1D (fun y ↦ A (V t y) *ᵥ U t y) x)) := by
  have hUt := contDiff1D_space hU t
  have hAu := contDiff1D_mat_mulVec hA (contDiff1D_space hV t) hUt
  have hint1 : IntervalIntegrable (fun x ↦ U t x ⬝ᵥ (P *ᵥ timeDeriv1D U t x)) volume a b :=
    (hUt.continuous.dotProduct ((continuous_const (y := P)).matrix_mulVec
      (continuous_timeDeriv1D hU t))).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun x ↦ spaceDeriv1D (U t) x ⬝ᵥ (A (V t x) *ᵥ U t x) +
      U t x ⬝ᵥ spaceDeriv1D (fun y ↦ A (V t y) *ᵥ U t y) x) volume a b :=
    (((hUt.continuous_deriv (by simp)).dotProduct hAu.continuous).add
      (hUt.continuous.dotProduct (hAu.continuous_deriv (by simp)))).intervalIntegrable a b
  have hftc : ∫ x in a..b, (spaceDeriv1D (U t) x ⬝ᵥ (A (V t x) *ᵥ U t x) +
        U t x ⬝ᵥ spaceDeriv1D (fun y ↦ A (V t y) *ᵥ U t y) x) = boundaryEnergyFlux1D a b A V U t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ U t y ⬝ᵥ (A (V t y) *ᵥ U t y))
      (fun x _ ↦ hasDerivAt_dotProduct1D (hUt.differentiable (by simp) x)
        (hAu.differentiable (by simp) x)) hint2
  rw [← hftc, ← intervalIntegral.integral_add hint1 hint2]

private lemma energyNormSq1D_eq_initial {a b : ℝ} (hab : a ≤ b)
    (P : Matrix (Fin n) (Fin n) ℝ) {U : ℝ → ℝ → Fin n → ℝ} {F : ℝ → Fin n → ℝ}
    (hinit : ∀ x ∈ Icc a b, U 0 x = F x) :
    energyNormSq1D a b P U 0 = initialEnergyNormSq1D a b P F :=
  intervalIntegral.integral_congr fun x hx ↦ by rw [Set.uIcc_of_le hab] at hx; rw [hinit x hx]

private lemma stronglyEnergyBounded1D_of_deriv_le {m : ℕ} {a b : ℝ} (hab : a ≤ b)
    (P : Matrix (Fin n) (Fin n) ℝ) {U : ℝ → ℝ → Fin n → ℝ} {F : ℝ → Fin n → ℝ}
    (hinit : ∀ x ∈ Icc a b, U 0 x = F x) {G : ℝ → ℝ → Fin m → ℝ} (hG : Continuous G.uncurry)
    {d : ℝ → ℝ} (hd : ∀ τ ≥ (0 : ℝ), HasDerivAt (energyNormSq1D a b P U) (d τ) τ)
    (hd_le : ∀ τ ≥ (0 : ℝ), d τ ≤ 2 * boundaryDataNormSq1D a b G τ) :
    IsStronglyEnergyBounded1D a b P U F G := by
  have hG_cont : Continuous (boundaryDataNormSq1D a b G) :=
    ((hG.comp (continuous_id.prodMk continuous_const)).dotProduct
      (hG.comp (continuous_id.prodMk continuous_const))).add
      ((hG.comp (continuous_id.prodMk continuous_const)).dotProduct
        (hG.comp (continuous_id.prodMk continuous_const)))
  intro t ht
  let E : ℝ → ℝ := fun s ↦
    energyNormSq1D a b P U s - 2 * ∫ τ in (0 : ℝ)..s, boundaryDataNormSq1D a b G τ
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt E (d τ - 2 * boundaryDataNormSq1D a b G τ) τ :=
    fun τ hτ ↦ (hd τ hτ.1).sub
      ((intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 τ)
        (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt).const_mul 2)
  have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
    (fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hderiv τ (interior_subset hτ)).hasDerivWithinAt)
    (fun τ hτ ↦ by linarith [hd_le τ (interior_subset hτ).1])
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [E, intervalIntegral.integral_same, mul_zero, sub_zero,
    energyNormSq1D_eq_initial hab P hinit] at hle; linarith

private lemma energyBounded1D_of_deriv_nonpos {a b : ℝ} (hab : a ≤ b)
    (P : Matrix (Fin n) (Fin n) ℝ) {U : ℝ → ℝ → Fin n → ℝ} {F : ℝ → Fin n → ℝ}
    (hinit : ∀ x ∈ Icc a b, U 0 x = F x)
    {d : ℝ → ℝ} (hd : ∀ τ ≥ (0 : ℝ), HasDerivAt (energyNormSq1D a b P U) (d τ) τ)
    (hd_le : ∀ τ ≥ (0 : ℝ), d τ ≤ 0) : IsEnergyBounded1D a b P U F := fun t ht ↦ by
  simpa [boundaryDataNormSq1D_def] using stronglyEnergyBounded1D_of_deriv_le (m := 0) hab P hinit
    (G := fun _ _ ↦ 0) continuous_const hd
    (fun τ hτ ↦ by simpa [boundaryDataNormSq1D_def] using hd_le τ hτ) t ht

/-- Time derivative of the 1D `P`-energy norm squared on `[a, b]`. -/
theorem hasDerivAt_energyNormSq1D {a b : ℝ} (hab : a ≤ b)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {U : ℝ → ℝ → Fin n → ℝ} (hU : ContDiff ℝ 1 U.uncurry) (t : ℝ) :
    HasDerivAt (energyNormSq1D a b P U)
      (2 * ∫ x in a..b, U t x ⬝ᵥ (P *ᵥ timeDeriv1D U t x)) t := by
  let f : ℝ → ℝ → ℝ := fun s x ↦ U s x ⬝ᵥ (P *ᵥ U s x)
  have hf_cd : ContDiff ℝ 1 f.uncurry := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      ∑ i : Fin n, U.uncurry p i * (∑ j : Fin n, P i j * U.uncurry p j))
    exact ContDiff.sum fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp hU).mul
        (ContDiff.sum fun j _ ↦ contDiff_const.mul
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.comp hU))
  have hvol_lt : volume (Ioc a b) < ⊤ :=
    (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have hderiv_pt := hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (univ_mem : (univ : Set ℝ) ∈ 𝓝 t) isCompact_Icc hvol_lt.ne Ioc_subset_Icc_self hf_cd.contDiffOn
  rw [show energyNormSq1D a b P U = fun s ↦ ∫ x in Ioc a b, f s x from
    funext fun _ ↦ intervalIntegral.integral_of_le hab]
  have hderiv : HasDerivAt (fun s ↦ ∫ x in Ioc a b, f s x)
      (∫ x in Ioc a b, deriv (fun s ↦ f s x) t) t := by
    refine hderiv_pt.hasDerivAt.congr_deriv ?_
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
        (∫ x in Ioc a b, fderiv ℝ (fun s ↦ f s x) t) = ∫ x in Ioc a b, deriv (fun s ↦ f s x) t
    rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integral_comp_comm]
    · exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by simp [f]
    · have hfl : ∀ x, fderiv ℝ (fun s ↦ f s x) t = (fderiv ℝ f.uncurry (t, x)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) := fun x ↦ by
        have hp : HasFDerivAt (fun s : ℝ ↦ (s, x))
            ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) t :=
          (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const x t)
        exact ((hf_cd.differentiable (by simp) (t, x)).hasFDerivAt.comp t hp).fderiv
      have hcont : Continuous (fun x ↦ fderiv ℝ (fun s ↦ f s x) t) := by
        simp_rw [hfl]
        exact ((hf_cd.continuous_fderiv (by simp)).comp
          (continuous_const.prodMk continuous_id)).clm_comp continuous_const
      exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine hderiv.congr_deriv ?_
  have hpt : ∀ x, deriv (fun s ↦ f s x) t = 2 * (U t x ⬝ᵥ (P *ᵥ timeDeriv1D U t x)) := fun x ↦
    (hasDerivAt_quadForm1D P hP ((contDiff1D_time hU x).differentiable (by simp) t)).deriv
  simp_rw [hpt, integral_const_mul, ← intervalIntegral.integral_of_le hab]

end CalculusHelpers1D

/-! ### 3. 1D Inviscid Energy Rate, Conservation, Boundedness, and Entropy Law -/

section Inviscid1D

variable {n : ℕ} {a b : ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
  {A B C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {V U : ℝ → ℝ → Fin n → ℝ} {F : ℝ → Fin n → ℝ}

/-- 1D continuous energy rate identity for the inviscid skew-form IBVP on `[a, b]`:
`1/2 d/dt ‖U‖_P^2 + [Uᵀ A(V) U]_a^b = ∫_a^b (U_xᵀ A(V) U - Uᵀ B(V) U_x - Uᵀ C(V) U) dx`. -/
theorem inviscid_energy_rate_identity_1D (hab : a ≤ b) (hP : P.IsSymm)
    (hA : ∀ i j, ContDiff ℝ 1 (fun v ↦ A v i j)) (hV : ContDiff ℝ 1 V.uncurry)
    (hU : ContDiff ℝ 1 U.uncurry) (hsol : SolvesSkewFormIBVP1D a b P A B C 0 (fun _ _ ↦ 0) V U F)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * energyNormSq1D a b P U s)
      (-(boundaryEnergyFlux1D a b A V U t) +
        ∫ x in a..b, ((spaceDeriv1D (U t) x ⬝ᵥ (A (V t x) *ᵥ U t x) -
          U t x ⬝ᵥ (B (V t x) *ᵥ spaceDeriv1D (U t) x)) - U t x ⬝ᵥ (C (V t x) *ᵥ U t x))) t := by
  have hderiv_half := (hasDerivAt_energyNormSq1D hab hP hU t).const_mul (1 / 2 : ℝ)
  have hsum := energy_rate_sum_1D a b P hA hV hU t
  have hcongr :
      ∫ x in a..b, (U t x ⬝ᵥ (P *ᵥ timeDeriv1D U t x) +
          (spaceDeriv1D (U t) x ⬝ᵥ (A (V t x) *ᵥ U t x) +
            U t x ⬝ᵥ spaceDeriv1D (fun y ↦ A (V t y) *ᵥ U t y) x)) =
        ∫ x in a..b, ((spaceDeriv1D (U t) x ⬝ᵥ (A (V t x) *ᵥ U t x) -
            U t x ⬝ᵥ (B (V t x) *ᵥ spaceDeriv1D (U t) x)) - U t x ⬝ᵥ (C (V t x) *ᵥ U t x)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab] at hx
    have hdot := congrArg (fun w ↦ U t x ⬝ᵥ w) (hsol.2 t ht x hx)
    simp only [zero_smul, dotProduct_add, dotProduct_zero] at hdot; linarith
  exact hderiv_half.congr_deriv (by linarith)

/-- 1D skew-symmetry cancels all volume terms, yielding energy conservation
`d/dt ‖U(t)‖_P^2 = -2 [Uᵀ A(V) U]_a^b` for `t ≥ 0`. -/
theorem inviscid_energyConserving_1D (hab : a ≤ b) (hP : P.IsSymm)
    (hA : ∀ i j, ContDiff ℝ 1 (fun v ↦ A v i j)) (hskew : IsSkewSymmetricSystem1D A B C)
    (hV : ContDiff ℝ 1 V.uncurry) (hU : ContDiff ℝ 1 U.uncurry)
    (hsol : SolvesSkewFormIBVP1D a b P A B C 0 (fun _ _ ↦ 0) V U F) :
    IsEnergyConserving1D a b P A V U := fun t ht ↦ by
  have hid := inviscid_energy_rate_identity_1D hab hP hA hV hU hsol ht
  have hzero : ∫ x in a..b, ((spaceDeriv1D (U t) x ⬝ᵥ (A (V t x) *ᵥ U t x) -
      U t x ⬝ᵥ (B (V t x) *ᵥ spaceDeriv1D (U t) x)) - U t x ⬝ᵥ (C (V t x) *ᵥ U t x)) = 0 := by
    rw [intervalIntegral.integral_congr fun x _ ↦
        skew_volume_terms_zero_1D hskew (V t x) (U t x) (spaceDeriv1D (U t) x),
      intervalIntegral.integral_zero]
  rw [hzero, add_zero] at hid
  exact ((hid.const_mul (2 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)

/-- 1D skew-symmetry plus nonnegative boundary flux yields homogeneous energy boundedness. -/
theorem inviscid_energyBounded_1D (hab : a ≤ b) (hP : P.IsSymm)
    (hA : ∀ i j, ContDiff ℝ 1 (fun v ↦ A v i j)) (hskew : IsSkewSymmetricSystem1D A B C)
    (hV : ContDiff ℝ 1 V.uncurry) (hU : ContDiff ℝ 1 U.uncurry)
    (hsol : SolvesSkewFormIBVP1D a b P A B C 0 (fun _ _ ↦ 0) V U F)
    (hbdy : ∀ τ ≥ (0 : ℝ), 0 ≤ boundaryEnergyFlux1D a b A V U τ) :
    IsEnergyBounded1D a b P U F :=
  energyBounded1D_of_deriv_nonpos hab P hsol.1
    (inviscid_energyConserving_1D hab hP hA hskew hV hU hsol) (fun τ hτ ↦ by linarith [hbdy τ hτ])

/-- 1D skew-symmetry plus inhomogeneous boundary flux lower bound yields strong energy boundedness
with exact factor `2`. -/
theorem inviscid_stronglyEnergyBounded_1D (hab : a ≤ b) (hP : P.IsSymm)
    (hA : ∀ i j, ContDiff ℝ 1 (fun v ↦ A v i j)) (hskew : IsSkewSymmetricSystem1D A B C)
    (hV : ContDiff ℝ 1 V.uncurry) (hU : ContDiff ℝ 1 U.uncurry)
    (hsol : SolvesSkewFormIBVP1D a b P A B C 0 (fun _ _ ↦ 0) V U F)
    {m : ℕ} {G : ℝ → ℝ → Fin m → ℝ} (hG : Continuous G.uncurry)
    (hbdy : ∀ τ ≥ (0 : ℝ), -boundaryDataNormSq1D a b G τ ≤ boundaryEnergyFlux1D a b A V U τ) :
    IsStronglyEnergyBounded1D a b P U F G :=
  stronglyEnergyBounded1D_of_deriv_le hab P hsol.1 hG
    (inviscid_energyConserving_1D hab hP hA hskew hV hU hsol) (fun τ hτ ↦ by linarith [hbdy τ hτ])

/-- Pointwise 1D mathematical entropy conservation law `Φ_t + Ψ_x = 0` on `[0, ∞) × [a, b]`
for `Φ(u) = (1/2) uᵀ P u` and `Ψ(v, u) = uᵀ A(v) u`. -/
theorem entropy_conservation_law_1D (hP : P.IsSymm)
    (hA : ∀ i j, ContDiff ℝ 1 (fun v ↦ A v i j)) (hskew : IsSkewSymmetricSystem1D A B C)
    (hV : ContDiff ℝ 1 V.uncurry) (hU : ContDiff ℝ 1 U.uncurry)
    (hsol : SolvesSkewFormIBVP1D a b P A B C 0 (fun _ _ ↦ 0) V U F)
    {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ Icc a b) :
    deriv (fun s ↦ mathEntropy P (U s x)) t +
      deriv (fun y ↦ U t y ⬝ᵥ (A (V t y) *ᵥ U t y)) x = 0 := by
  have hUt := contDiff1D_space hU t
  have hAu := contDiff1D_mat_mulVec hA (contDiff1D_space hV t) hUt
  have hq : HasDerivAt (fun s ↦ mathEntropy P (U s x)) (U t x ⬝ᵥ (P *ᵥ timeDeriv1D U t x)) t := by
    refine ((hasDerivAt_quadForm1D P hP
      ((contDiff1D_time hU x).differentiable (by simp) t)).div_const 2).congr_deriv ?_
    change 2 * (U t x ⬝ᵥ (P *ᵥ timeDeriv1D U t x)) / 2 = U t x ⬝ᵥ (P *ᵥ timeDeriv1D U t x); ring
  have hflux := hasDerivAt_dotProduct1D (hUt.differentiable (by simp) x)
    (hAu.differentiable (by simp) x)
  rw [hq.deriv, hflux.deriv]
  have hdot := congrArg (fun w ↦ U t x ⬝ᵥ w) (hsol.2 t ht x hx)
  simp only [zero_smul, dotProduct_add, dotProduct_zero, spaceDeriv1D_apply] at hdot
  have hzero := skew_volume_terms_zero_1D hskew (V t x) (U t x) (deriv (U t) x); linarith

end Inviscid1D

/-! ### 4. 1D Viscous Integration by Parts and Energy Bounds -/

section Viscous1D

variable {n : ℕ} {a b : ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
  {A B C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {D V U : ℝ → ℝ → Fin n → ℝ} {F : ℝ → Fin n → ℝ}

/-- 1D integration by parts for the viscous right-hand side:
`ε ∫_a^b Uᵀ D_x dx = ε [Uᵀ D]_a^b - ε ∫_a^b U_xᵀ D dx`. -/
theorem viscous_ibp_1D (a b ε : ℝ) {D U : ℝ → ℝ → Fin n → ℝ}
    (hD : ContDiff ℝ 1 D.uncurry) (hU : ContDiff ℝ 1 U.uncurry) (t : ℝ) :
    ε * ∫ x in a..b, U t x ⬝ᵥ spaceDeriv1D (D t) x =
      ε * viscousBoundaryFlux1D a b D U t - ε * ∫ x in a..b, spaceDeriv1D (U t) x ⬝ᵥ D t x := by
  have hUt := contDiff1D_space hU t; have hDt := contDiff1D_space hD t
  have hint1 : IntervalIntegrable (fun x ↦ spaceDeriv1D (U t) x ⬝ᵥ D t x) volume a b :=
    ((hUt.continuous_deriv (by simp)).dotProduct hDt.continuous).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun x ↦ U t x ⬝ᵥ spaceDeriv1D (D t) x) volume a b :=
    (hUt.continuous.dotProduct (hDt.continuous_deriv (by simp))).intervalIntegrable a b
  have hftc : (∫ x in a..b, spaceDeriv1D (U t) x ⬝ᵥ D t x) +
      (∫ x in a..b, U t x ⬝ᵥ spaceDeriv1D (D t) x) = viscousBoundaryFlux1D a b D U t := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ U t y ⬝ᵥ D t y)
      (fun x _ ↦ hasDerivAt_dotProduct1D (hUt.differentiable (by simp) x)
        (hDt.differentiable (by simp) x)) (hint1.add hint2)
  rw [← hftc]; ring

/-- 1D viscous skew-symmetric energy rate identity:
`d/dt ‖U(t)‖_P^2 = -2 ([Uᵀ A(V) U]_a^b - ε [Uᵀ D]_a^b) - 2 ε ∫_a^b U_xᵀ D dx`. -/
theorem viscous_energy_rate_identity_1D (hab : a ≤ b) (hP : P.IsSymm)
    (hA : ∀ i j, ContDiff ℝ 1 (fun v ↦ A v i j)) (hskew : IsSkewSymmetricSystem1D A B C)
    (ε : ℝ) (hD : ContDiff ℝ 1 D.uncurry) (hV : ContDiff ℝ 1 V.uncurry)
    (hU : ContDiff ℝ 1 U.uncurry) (hsol : SolvesSkewFormIBVP1D a b P A B C ε D V U F)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (energyNormSq1D a b P U)
      (-2 * (boundaryEnergyFlux1D a b A V U t - ε * viscousBoundaryFlux1D a b D U t) -
        2 * ε * ∫ x in a..b, spaceDeriv1D (U t) x ⬝ᵥ D t x) t := by
  have hvisc := viscous_ibp_1D a b ε hD hU t
  have hderiv := hasDerivAt_energyNormSq1D hab hP hU t
  have hsum := energy_rate_sum_1D a b P hA hV hU t
  have hcongr :
      ∫ x in a..b, (U t x ⬝ᵥ (P *ᵥ timeDeriv1D U t x) +
          (spaceDeriv1D (U t) x ⬝ᵥ (A (V t x) *ᵥ U t x) +
            U t x ⬝ᵥ spaceDeriv1D (fun y ↦ A (V t y) *ᵥ U t y) x)) =
        ε * ∫ x in a..b, U t x ⬝ᵥ spaceDeriv1D (D t) x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab] at hx
    have hdot := congrArg (fun w ↦ U t x ⬝ᵥ w) (hsol.2 t ht x hx)
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
    have hzero := skew_volume_terms_zero_1D hskew (V t x) (U t x) (spaceDeriv1D (U t) x); linarith
  exact hderiv.congr_deriv (by linarith)

/-- 1D viscous skew-symmetry plus dissipative interior flux (`0 ≤ U_xᵀ D`) and nonnegative total
boundary flux imply energy boundedness for `ε ≥ 0`. -/
theorem viscous_energyBounded_1D (hab : a ≤ b) (hP : P.IsSymm)
    (hA : ∀ i j, ContDiff ℝ 1 (fun v ↦ A v i j)) (hskew : IsSkewSymmetricSystem1D A B C)
    {ε : ℝ} (hε : 0 ≤ ε) (hD : ContDiff ℝ 1 D.uncurry) (hV : ContDiff ℝ 1 V.uncurry)
    (hU : ContDiff ℝ 1 U.uncurry)
    (hdiss : ∀ t ≥ (0 : ℝ), ∀ x ∈ Icc a b, 0 ≤ spaceDeriv1D (U t) x ⬝ᵥ D t x)
    (hsol : SolvesSkewFormIBVP1D a b P A B C ε D V U F)
    (hbdy : ∀ τ ≥ (0 : ℝ),
      0 ≤ boundaryEnergyFlux1D a b A V U τ - ε * viscousBoundaryFlux1D a b D U τ) :
    IsEnergyBounded1D a b P U F :=
  energyBounded1D_of_deriv_nonpos hab P hsol.1
    (fun τ hτ ↦ viscous_energy_rate_identity_1D hab hP hA hskew ε hD hV hU hsol hτ)
    (fun τ hτ ↦ by
      have hb := hbdy τ hτ
      have hint := intervalIntegral.integral_nonneg (μ := volume) hab fun x hx ↦ hdiss τ hτ x hx
      nlinarith)

/-- 1D viscous skew-symmetry plus dissipative interior flux and inhomogeneous boundary flux lower
bound yield strong energy boundedness with exact factor `2` for `ε ≥ 0`. -/
theorem viscous_stronglyEnergyBounded_1D (hab : a ≤ b) (hP : P.IsSymm)
    (hA : ∀ i j, ContDiff ℝ 1 (fun v ↦ A v i j)) (hskew : IsSkewSymmetricSystem1D A B C)
    {ε : ℝ} (hε : 0 ≤ ε) (hD : ContDiff ℝ 1 D.uncurry) (hV : ContDiff ℝ 1 V.uncurry)
    (hU : ContDiff ℝ 1 U.uncurry)
    (hdiss : ∀ t ≥ (0 : ℝ), ∀ x ∈ Icc a b, 0 ≤ spaceDeriv1D (U t) x ⬝ᵥ D t x)
    (hsol : SolvesSkewFormIBVP1D a b P A B C ε D V U F)
    {m : ℕ} {G : ℝ → ℝ → Fin m → ℝ} (hG : Continuous G.uncurry)
    (hbdy : ∀ τ ≥ (0 : ℝ), -boundaryDataNormSq1D a b G τ ≤
      boundaryEnergyFlux1D a b A V U τ - ε * viscousBoundaryFlux1D a b D U τ) :
    IsStronglyEnergyBounded1D a b P U F G :=
  stronglyEnergyBounded1D_of_deriv_le hab P hsol.1 hG
    (fun τ hτ ↦ viscous_energy_rate_identity_1D hab hP hA hskew ε hD hV hU hsol hτ)
    (fun τ hτ ↦ by
      have hb := hbdy τ hτ
      have hint := intervalIntegral.integral_nonneg (μ := volume) hab fun x hx ↦ hdiss τ hτ x hx
      nlinarith)

end Viscous1D

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses on the 2D Unit Disk -/

section UnitDiskWitnesses

private lemma hasDerivAt_pi_fin {m : ℕ} {f : ℝ → Fin m → ℝ} {f' : Fin m → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t) : HasDerivAt f f' t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have heq : ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by ext; simp
  rw [heq, hasFDerivAt_pi]; exact fun i ↦ (h i).hasFDerivAt

private lemma integrable_surfaceMeasure_of_continuous {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsSmoothBoundedDomain Ω) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    Integrable f (surfaceMeasure Ω) := by
  have : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure (by omega) hΩ
  have hfr : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M, hM⟩ := (hfr.image hf.norm).bddAbove
  refine (integrable_const M).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
  exact hM (mem_image_of_mem _ hx)

private lemma initialEnergy_pos_unitDisk_one {n : ℕ} (F : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ)
    (hFc : Continuous F)
    (hge : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (1 : ℝ) ≤ F x ⬝ᵥ F x) :
    0 < initialEnergyNormSq (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (1 : Matrix (Fin n) (Fin n) ℝ) F := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hΩ : IsSmoothBoundedDomain Ω := isSmoothBoundedDomain_ball 0 one_pos
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 one_pos).ne'
    ((measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top).ne
  simp only [initialEnergyNormSq_def, Matrix.one_mulVec]
  have hle : (∫ _ in Ω, (1 : ℝ)) ≤ ∫ x in Ω, F x ⬝ᵥ F x := setIntegral_mono_on
    ((continuous_const.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
      subset_closure)
    (((hFc.dotProduct hFc).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
      subset_closure) hΩ.isOpen.measurableSet hge
  rw [setIntegral_const, smul_eq_mul, mul_one] at hle; exact hvol_pos.trans_le hle

private lemma hasFDerivAt_sin_shift (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (![2 + Real.sin (y 0 - t)] : Fin 1 → ℝ))
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        Real.cos (x 0 - t) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      x := by
  rw [hasFDerivAt_pi]; intro i; fin_cases i
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hsin := (Real.hasDerivAt_sin (x 0 - t)).comp_hasFDerivAt x (L.hasFDerivAt.sub_const t)
  simpa [L] using hsin.const_add (2 : ℝ)

/-- Concrete 2D unit-disk transport witness: `U(t, x) = ![2 + sin(x₀ - t)]` solves the inviscid
skew-symmetric advection system `U_t + (1/2 U)_{x₀} + (1/2) U_{x₀} = 0` on `ball 0 1 ⊆ ℝ²`,
jointly satisfying smoothness, skew-symmetry, energy conservation, strong energy boundedness
with `G(t, x) = ![√(1/2) (2 + sin(x₀ - t))]`, and strictly positive initial energy. -/
theorem unitDiskTransportSkewWitness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Fin 2 → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun i _ ↦ if i = 0 then !![(1 / 2 : ℝ)] else 0
    let B : Fin 2 → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun i v ↦ (A i v)ᵀ
    let C : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let U : ℝ → EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) := fun t x ↦ ![2 + Real.sin (x 0 - t)]
    let F : EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) := fun x ↦ ![2 + Real.sin (x 0)]
    let G : ℝ → EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) :=
      fun t x ↦ ![Real.sqrt (1 / 2) * (2 + Real.sin (x 0 - t))]
    ∃ ρ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ ρ ∧ (∀ x ∈ Ω, 0 < ρ x) ∧ (∀ x ∈ frontier Ω, ρ x = 0) ∧
      (∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) ∧ IsSmoothBoundedDomain Ω ∧
      IsSkewSymmetricSystem A B C ∧ SolvesSkewFormIBVP Ω P A B C 0 (fun _ _ _ ↦ 0) U U F ∧
      IsEnergyConserving Ω ρ P A U U ∧ IsStronglyEnergyBounded Ω P U F G ∧
      0 < initialEnergyNormSq Ω P F := by
  intro Ω P A B C U F G
  have hΩ : IsSmoothBoundedDomain Ω := isSmoothBoundedDomain_ball 0 one_pos
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, _, hρ_norm_all⟩ :=
    exists_globalSmoothDefiningFunction (by omega) hΩ
  have hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1 := fun x hx ↦ (hρ_norm_all x hx).1
  have hP : P.IsSymm := Matrix.isSymm_one
  have hA : ∀ i a b, ContDiff ℝ 1 (fun v ↦ A i v a b) := fun _ _ _ ↦ contDiff_const
  have hskew : IsSkewSymmetricSystem A B C :=
    isSkewSymmetricSystem_iff.mpr ⟨fun _ _ ↦ rfl, fun _ ↦ by simp [C]⟩
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have harg_cd : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0 - p.1) :=
    (L0.contDiff.comp contDiff_snd).sub contDiff_fst
  have hU_cd : ContDiff ℝ 1 U.uncurry := contDiff_pi.mpr fun a ↦ by
    fin_cases a; exact contDiff_const.add ((Real.contDiff_sin.of_le le_top).comp harg_cd)
  have hG_cont : Continuous G.uncurry := continuous_pi_iff.mpr fun a ↦ by
    fin_cases a
    exact continuous_const.mul (continuous_const.add (Real.continuous_sin.comp harg_cd.continuous))
  have hsol : SolvesSkewFormIBVP Ω P A B C 0 (fun _ _ _ ↦ 0) U U F := by
    refine ⟨fun x _ ↦ by simp [U, F], fun t _ x _ ↦ ?_⟩
    have ht_deriv : HasDerivAt (fun s ↦ U s x) ![-Real.cos (x 0 - t)] t :=
      hasDerivAt_pi_fin fun i ↦ by
        fin_cases i
        have hsub := (hasDerivAt_const t (x 0)).sub (hasDerivAt_id t)
        simpa [U, mul_neg_one] using ((Real.hasDerivAt_sin (x 0 - t)).comp t hsub).const_add (2 : ℝ)
    have hsp0 : spacePartial (0 : Fin 2) (U t) x = ![Real.cos (x 0 - t)] := by
      rw [spacePartial_apply, (hasFDerivAt_sin_shift t x).fderiv]; ext i; fin_cases i; simp
    have hspA0 : spacePartial (0 : Fin 2) (fun y ↦ A 0 (U t y) *ᵥ U t y) x =
        ![(1 / 2 : ℝ) * Real.cos (x 0 - t)] := by
      have heq : (fun y ↦ A 0 (U t y) *ᵥ U t y) = (1 / 2 : ℝ) • U t := by
        ext y i; fin_cases i; simp [A, Matrix.mulVec, dotProduct]
      rw [heq, spacePartial_apply, ((hasFDerivAt_sin_shift t x).const_smul (1 / 2 : ℝ)).fderiv]
      ext i; fin_cases i; simp
    have hspA1 : spacePartial (1 : Fin 2) (fun y ↦ A 1 (U t y) *ᵥ U t y) x = 0 := by
      have heq : (fun y ↦ A 1 (U t y) *ᵥ U t y) = fun _ ↦ (0 : Fin 1 → ℝ) := by ext y i; simp [A]
      rw [heq]; simp [spacePartial_apply]
    have hB0 : B 0 (U t x) *ᵥ spacePartial (0 : Fin 2) (U t) x =
        ![(1 / 2 : ℝ) * Real.cos (x 0 - t)] := by
      rw [hsp0]; ext i; fin_cases i; simp [B, A, Matrix.mulVec, dotProduct]
    have hB1 : B 1 (U t x) *ᵥ spacePartial (1 : Fin 2) (U t) x = 0 := by
      ext i; fin_cases i; simp [B, A]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hspA0, hspA1, hB0, hB1]
    ext i; fin_cases i; simp [P, timeDeriv_apply, ht_deriv.deriv, C]; ring
  have hcons : IsEnergyConserving Ω ρ P A U U :=
    inviscid_energyConserving (by omega) hΩ hρ_cd hρ_pos hρ_zero hρ_norm hP hA hskew hU_cd hU_cd
      hsol
  have hbdy : ∀ τ ≥ (0 : ℝ), -boundaryDataNormSq Ω G τ ≤ boundaryEnergyFlux Ω ρ A U U τ := by
    intro τ _
    have hflux_eq : ∀ x, U τ x ⬝ᵥ (normalCoeffMat A (U τ x) (-gradient ρ x) *ᵥ U τ x) =
        (-gradient ρ x 0) * ((1 / 2 : ℝ) * (2 + Real.sin (x 0 - τ)) ^ 2) := fun x ↦ by
      rw [normalCoeffMat_def, Fin.sum_univ_two]
      simp only [U, A, ↓reduceIte, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, smul_zero, add_zero,
        Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, PiLp.neg_apply]; ring
    have hG_int := integrable_surfaceMeasure_of_continuous hΩ
      ((hG_cont.comp ((continuous_const (y := τ)).prodMk continuous_id)).dotProduct
        (hG_cont.comp ((continuous_const (y := τ)).prodMk continuous_id))).neg
    have hflux_int : Integrable
        (fun x ↦ U τ x ⬝ᵥ (normalCoeffMat A (U τ x) (-gradient ρ x) *ᵥ U τ x))
        (surfaceMeasure Ω) := by
      have hgrad_c : Continuous (fun x ↦ -gradient ρ x) :=
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
          (hρ_cd.continuous_fderiv (by simp))).neg
      rw [show (fun x ↦ U τ x ⬝ᵥ
          (normalCoeffMat A (U τ x) (-gradient ρ x) *ᵥ U τ x)) = _ from funext hflux_eq]
      exact integrable_surfaceMeasure_of_continuous hΩ ((L0.continuous.comp hgrad_c).mul
        (continuous_const.mul ((continuous_const.add
          (Real.continuous_sin.comp (L0.continuous.sub continuous_const))).pow 2)))
    rw [boundaryDataNormSq_def, boundaryEnergyFlux_def, ← integral_neg]
    refine integral_mono_ae hG_int hflux_int ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    have hge : (-1 : ℝ) ≤ -gradient ρ x 0 := by
      have hcoord : |gradient ρ x 0| ≤ 1 := by
        calc |gradient ρ x 0| = ‖gradient ρ x 0‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖gradient ρ x‖ := PiLp.norm_apply_le (gradient ρ x) 0
          _ = 1 := hρ_norm x hx
      linarith only [(abs_le.mp hcoord).2]
    have hsq : 0 ≤ (1 / 2 : ℝ) * (2 + Real.sin (x 0 - τ)) ^ 2 := by positivity
    have hGeq : G τ x ⬝ᵥ G τ x = (1 / 2 : ℝ) * (2 + Real.sin (x 0 - τ)) ^ 2 := by
      simp only [G, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
      rw [show Real.sqrt (1 / 2) * (2 + Real.sin (x 0 - τ)) *
            (Real.sqrt (1 / 2) * (2 + Real.sin (x 0 - τ))) =
          (Real.sqrt (1 / 2) * Real.sqrt (1 / 2)) * (2 + Real.sin (x 0 - τ)) ^ 2 by ring,
        Real.mul_self_sqrt (by norm_num)]
    rw [hGeq, hflux_eq]
    calc -((1 / 2 : ℝ) * (2 + Real.sin (x 0 - τ)) ^ 2)
        = (-1 : ℝ) * ((1 / 2 : ℝ) * (2 + Real.sin (x 0 - τ)) ^ 2) := by ring
      _ ≤ (-gradient ρ x 0) * ((1 / 2 : ℝ) * (2 + Real.sin (x 0 - τ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hge hsq
  have hsb : IsStronglyEnergyBounded Ω P U F G :=
    inviscid_stronglyEnergyBounded (by omega) hΩ hρ_cd hρ_pos hρ_zero hρ_norm hP hA hskew
      hU_cd hU_cd hsol hG_cont hbdy
  have hpos : 0 < initialEnergyNormSq Ω P F := initialEnergy_pos_unitDisk_one F
    (continuous_pi_iff.mpr fun a ↦ by
      fin_cases a; exact continuous_const.add (Real.continuous_sin.comp L0.continuous))
    (fun x _ ↦ by
      have hsin := Real.neg_one_le_sin (x 0)
      simp only [F, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]; nlinarith only [hsin])
  exact ⟨ρ, hρ_cd, hρ_pos, hρ_zero, hρ_norm, hΩ, hskew, hsol, hcons, hsb, hpos⟩

/-- Concrete 2D unit-disk skew-symmetric rotation witness with nonzero zero-order term `C + Cᵀ = 0`
and spatially varying periodic state `U(t, x) = ![cos t * (1 + ‖x‖^2), sin t * (1 + ‖x‖^2)]`,
jointly satisfying smoothness, skew-symmetry, energy conservation, homogeneous energy boundedness,
and strictly positive initial energy. -/
theorem unitDiskRotationSkewWitness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Fin 2 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
    let B : Fin 2 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
    let C : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![(0 : ℝ), 1; -1, 0]
    let U : ℝ → EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) :=
      fun t x ↦ ![Real.cos t * (1 + ‖x‖ ^ 2), Real.sin t * (1 + ‖x‖ ^ 2)]
    let F : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) := fun x ↦ ![1 + ‖x‖ ^ 2, 0]
    ∃ ρ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ ρ ∧ (∀ x ∈ Ω, 0 < ρ x) ∧ (∀ x ∈ frontier Ω, ρ x = 0) ∧
      (∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) ∧ IsSmoothBoundedDomain Ω ∧
      IsSkewSymmetricSystem A B C ∧ SolvesSkewFormIBVP Ω P A B C 0 (fun _ _ _ ↦ 0) U U F ∧
      IsEnergyConserving Ω ρ P A U U ∧ IsEnergyBounded Ω P U F ∧
      0 < initialEnergyNormSq Ω P F := by
  intro Ω P A B C U F
  have hΩ : IsSmoothBoundedDomain Ω := isSmoothBoundedDomain_ball 0 one_pos
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, _, hρ_norm_all⟩ :=
    exists_globalSmoothDefiningFunction (by omega) hΩ
  have hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1 := fun x hx ↦ (hρ_norm_all x hx).1
  have hP : P.IsSymm := Matrix.isSymm_one
  have hA : ∀ i a b, ContDiff ℝ 1 (fun v ↦ A i v a b) := fun _ _ _ ↦ contDiff_const
  have hskew : IsSkewSymmetricSystem A B C := isSkewSymmetricSystem_iff.mpr
    ⟨fun _ _ ↦ by simp [A, B], fun _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [C]⟩
  have hw_cd : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖p.2‖ ^ 2) := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖p.2‖ ^ 2) =
        fun p ↦ 1 + (p.2 0 ^ 2 + p.2 1 ^ 2) := by
      ext p; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    rw [heq]
    let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    exact contDiff_const.add
      (((L0.contDiff.comp contDiff_snd).pow 2).add ((L1.contDiff.comp contDiff_snd).pow 2))
  have hU_cd : ContDiff ℝ 1 U.uncurry := contDiff_pi.mpr fun a ↦ by
    fin_cases a
    · exact ((Real.contDiff_cos.of_le le_top).comp contDiff_fst).mul hw_cd
    · exact ((Real.contDiff_sin.of_le le_top).comp contDiff_fst).mul hw_cd
  have hsol : SolvesSkewFormIBVP Ω P A B C 0 (fun _ _ _ ↦ 0) U U F := by
    refine ⟨fun x _ ↦ by ext a; fin_cases a <;> simp [U, F], fun t _ x _ ↦ ?_⟩
    have ht_deriv : HasDerivAt (fun s ↦ U s x)
        ![-Real.sin t * (1 + ‖x‖ ^ 2), Real.cos t * (1 + ‖x‖ ^ 2)] t :=
      hasDerivAt_pi_fin fun a ↦ by
        fin_cases a
        · simpa [U] using (Real.hasDerivAt_cos t).mul_const (1 + ‖x‖ ^ 2)
        · simpa [U] using (Real.hasDerivAt_sin t).mul_const (1 + ‖x‖ ^ 2)
    have hspA : ∀ i : Fin 2, spacePartial i (fun y ↦ A i (U t y) *ᵥ U t y) x = 0 := fun i ↦ by
      have heq : (fun y ↦ A i (U t y) *ᵥ U t y) = fun _ ↦ (0 : Fin 2 → ℝ) := by ext y a; simp [A]
      rw [heq]; simp [spacePartial_apply]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hspA 0, hspA 1]
    ext a; fin_cases a <;> simp [P, timeDeriv_apply, ht_deriv.deriv, B, C, U]
  have hcons : IsEnergyConserving Ω ρ P A U U :=
    inviscid_energyConserving (by omega) hΩ hρ_cd hρ_pos hρ_zero hρ_norm hP hA hskew hU_cd hU_cd
      hsol
  have hbdy : ∀ τ ≥ (0 : ℝ), 0 ≤ boundaryEnergyFlux Ω ρ A U U τ := fun τ _ ↦ by
    have hzero : boundaryEnergyFlux Ω ρ A U U τ = 0 := by
      simp [boundaryEnergyFlux_def, normalCoeffMat_def, A]
    linarith only [hzero]
  have hbdd : IsEnergyBounded Ω P U F :=
    inviscid_energyBounded (by omega) hΩ hρ_cd hρ_pos hρ_zero hρ_norm hP hA hskew hU_cd hU_cd hsol
      hbdy
  have hpos : 0 < initialEnergyNormSq Ω P F := initialEnergy_pos_unitDisk_one F
    (continuous_pi_iff.mpr fun a ↦ by
      fin_cases a
      · exact continuous_const.add (continuous_norm.pow 2)
      · exact continuous_const)
    (fun x _ ↦ by
      have hn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
      simp only [F, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; nlinarith only [hn])
  exact ⟨ρ, hρ_cd, hρ_pos, hρ_zero, hρ_norm, hΩ, hskew, hsol, hcons, hbdd, hpos⟩

end UnitDiskWitnesses

end Papers.arxiv_2306_01297
