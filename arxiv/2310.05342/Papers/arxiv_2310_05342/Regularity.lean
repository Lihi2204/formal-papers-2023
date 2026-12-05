module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhiting Ma, Juntao Huang, Wen-An Yong,
"Uniform accuracy of implicit-explicit backward differentiation formulas (IMEX-BDF) for linear
hyperbolic relaxation systems", arXiv:2310.05342v1, https://arxiv.org/abs/2310.05342v1,
DOI: https://doi.org/10.1090/mcom/4111 (Mathematics of Computation). Original paper copyright
(c) 2025 Zhiting Ma, Juntao Huang, Wen-An Yong, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_05342.StructuralStability
public import Papers.arxiv_2310_05342.PeriodicSpectral

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Smooth Periodic Solutions and Uniform-in-$\varepsilon$ Regularity Estimates

This module formalizes smooth spatially $2\pi$-periodic exact solutions of constant-coefficient
linear hyperbolic relaxation systems
$$\partial_t U + A \partial_x U = \frac{1}{\varepsilon} Q U,$$
their invariance under spatial/temporal differentiation, time shifts, and Fourier-Galerkin
truncation $\mathcal{P}_N$, global exact solution existence for trigonometric polynomial initial
data in $P_N$, and the uniform-in-$\varepsilon$ $H^s$, mixed space-time, and stiff component
regularity estimates for canonical relaxation systems under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_05342.timeDeriv`, `Papers.arxiv_2310_05342.mixedSpaceTimeDeriv`:
  temporal derivative $\partial_t U$ and mixed partial derivative
  $\partial_t^{r_1} \partial_x^{r_2} U$.
* `Papers.arxiv_2310_05342.IsRelaxationPdeSol`: smooth spatially $2\pi$-periodic exact solution
  predicate and its closure properties (`time_shift`, `spaceDeriv`, `timeDeriv`,
  `mixedSpaceTimeDeriv`, `fourierProj`, `sub_fourierProj`).
* `Papers.arxiv_2310_05342.exists_relaxationPdeSol_of_isTrigPoly`: global smooth periodic
  solution existence for initial data in $P_N$ via Fourier-mode matrix exponentials.
* `Papers.arxiv_2310_05342.stiffPart_eq_smul_inv_of_isRelaxationPdeSol`,
  `Papers.arxiv_2310_05342.periodicL2Norm_stiffPart_sq_le_of_isRelaxationPdeSol`: stiff block
  inversion identity $W = \varepsilon \hat{S}^{-1} (W_t + A_{21} V_x + A_{22} W_x)$ and its
  spatial $L^2$ norm consequence.
* `Papers.arxiv_2310_05342.relaxation_pde_regularity_hs`,
  `Papers.arxiv_2310_05342.relaxation_pde_regularity_mixed`,
  `Papers.arxiv_2310_05342.relaxation_pde_regularity_stiff`,
  `Papers.arxiv_2310_05342.relaxation_pde_uniform_regularity`: uniform-in-$\varepsilon$
  periodic regularity bounds for canonical relaxation systems.

## Source correspondence

* `arXiv:2310.05342v1`, Subsection `\label{subsec:ssc}` (`main.tex` lines 203–210): canonical
  linear hyperbolic relaxation system `\label{eq:PDE}`.
* `arXiv:2310.05342v1`, Subsection `\label{subsec:regularity-estimate}` (`main.tex` lines
  611–764): energy dissipation `\label{regu-inequ}`, Sobolev bound `\label{equ:hs}`, and
  Theorem `\label{thm:regularity-const}`.

## Formalization Notes

None.
-/

public section

open Matrix WithLp MeasureTheory Set Complex intervalIntegral

namespace Papers.arxiv_2310_05342

local notation:max "Vec[" d "]" => EuclideanSpace ℝ (Fin d)
local notation:max "Field[" d "]" => ℝ → EuclideanSpace ℝ (Fin d)

/-! ### Exact Smooth Periodic Solutions and Differential Closure Properties -/

/-- Partial time derivative $\partial_t U(t, x)$ of a space-time field `U : ℝ → ℝ → Vec[d]`
(with time-first argument order). -/
noncomputable def timeDeriv {d : ℕ} (U : ℝ → Field[d]) (t x : ℝ) : Vec[d] :=
  deriv (fun τ ↦ U τ x) t

/-- Mixed partial derivative $\partial_t^{r_1} \partial_x^{r_2} U(t, x)$ of order $(r_1, r_2)$ on
a space-time field `U : ℝ → ℝ → Vec[d]`. -/
noncomputable def mixedSpaceTimeDeriv {d : ℕ} (r₁ r₂ : ℕ) (U : ℝ → Field[d]) (t : ℝ) :
    Field[d] :=
  iteratedDeriv r₂ (fun y ↦ iteratedDeriv r₁ (fun τ ↦ U τ y) t)

theorem timeDeriv_def {d : ℕ} (U : ℝ → Field[d]) :
    timeDeriv U = fun t x ↦ deriv (fun τ ↦ U τ x) t := by rfl

@[simp, grind =]
theorem timeDeriv_apply {d : ℕ} (U : ℝ → Field[d]) (t x : ℝ) :
    timeDeriv U t x = deriv (fun τ ↦ U τ x) t := by rfl

theorem mixedSpaceTimeDeriv_def {d : ℕ} (r₁ r₂ : ℕ) (U : ℝ → Field[d]) :
    mixedSpaceTimeDeriv r₁ r₂ U =
      fun t ↦ iteratedDeriv r₂ (fun y ↦ iteratedDeriv r₁ (fun τ ↦ U τ y) t) := by rfl

@[simp, grind =]
theorem mixedSpaceTimeDeriv_apply {d : ℕ} (r₁ r₂ : ℕ) (U : ℝ → Field[d]) (t x : ℝ) :
    mixedSpaceTimeDeriv r₁ r₂ U t x =
      iteratedDeriv r₂ (fun y ↦ iteratedDeriv r₁ (fun τ ↦ U τ y) t) x := by rfl

@[simp]
theorem mixedSpaceTimeDeriv_zero_zero {d : ℕ} (U : ℝ → Field[d]) :
    mixedSpaceTimeDeriv 0 0 U = U := by
  ext t x; simp [mixedSpaceTimeDeriv_apply]

@[simp]
theorem mixedSpaceTimeDeriv_zero_left {d : ℕ} (r₂ : ℕ) (U : ℝ → Field[d]) (t : ℝ) :
    mixedSpaceTimeDeriv 0 r₂ U t = iteratedDeriv r₂ (U t) := by
  ext x; simp [mixedSpaceTimeDeriv_apply]

@[simp]
theorem mixedSpaceTimeDeriv_zero_right {d : ℕ} (r₁ : ℕ) (U : ℝ → Field[d]) (t : ℝ) :
    mixedSpaceTimeDeriv r₁ 0 U t = fun x ↦ iteratedDeriv r₁ (fun τ ↦ U τ x) t := by
  ext x; simp [mixedSpaceTimeDeriv_apply]

@[simp]
theorem mixedSpaceTimeDeriv_one_zero {d : ℕ} (U : ℝ → Field[d]) :
    mixedSpaceTimeDeriv 1 0 U = timeDeriv U := by
  ext t x; simp [mixedSpaceTimeDeriv_apply]

theorem mixedSpaceTimeDeriv_succ_left {d : ℕ} (r₁ r₂ : ℕ) (U : ℝ → Field[d]) :
    mixedSpaceTimeDeriv (r₁ + 1) r₂ U = mixedSpaceTimeDeriv r₁ r₂ (timeDeriv U) := by
  ext t x; simp only [mixedSpaceTimeDeriv_apply, iteratedDeriv_succ']; rfl

theorem mixedSpaceTimeDeriv_succ_right {d : ℕ} (r₁ r₂ : ℕ) (U : ℝ → Field[d]) (t : ℝ) :
    mixedSpaceTimeDeriv r₁ (r₂ + 1) U t = deriv (mixedSpaceTimeDeriv r₁ r₂ U t) := by
  rw [mixedSpaceTimeDeriv_def, mixedSpaceTimeDeriv_def]; dsimp only; rw [iteratedDeriv_succ]

/-- Smooth ($C^\infty$) spatially $2\pi$-periodic exact solution of the linear hyperbolic
relaxation system $\partial_t U + A \partial_x U = \varepsilon^{-1} Q U$. -/
def IsRelaxationPdeSol {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (U : ℝ → Field[n]) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U) ∧
    (∀ t : ℝ, Function.Periodic (U t) (2 * Real.pi)) ∧
    ∀ t x : ℝ,
      timeDeriv U t x + Matrix.toEuclideanLin A (deriv (U t) x) =
        (1 / ε) • Matrix.toEuclideanLin Q (U t x)

theorem isRelaxationPdeSol_def {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (U : ℝ → Field[n]) :
    IsRelaxationPdeSol A Q ε U =
      (ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U) ∧
        (∀ t : ℝ, Function.Periodic (U t) (2 * Real.pi)) ∧
        ∀ t x : ℝ,
          timeDeriv U t x + Matrix.toEuclideanLin A (deriv (U t) x) =
            (1 / ε) • Matrix.toEuclideanLin Q (U t x)) := by rfl

@[simp, grind =]
theorem isRelaxationPdeSol_iff {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (U : ℝ → Field[n]) :
    IsRelaxationPdeSol A Q ε U ↔
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U) ∧
        (∀ t : ℝ, Function.Periodic (U t) (2 * Real.pi)) ∧
        ∀ t x : ℝ,
          timeDeriv U t x + Matrix.toEuclideanLin A (deriv (U t) x) =
            (1 / ε) • Matrix.toEuclideanLin Q (U t x) := by rfl

section SmoothSpaceTimeHelpers

private lemma contDiff_slice_space {d : ℕ} {U : ℝ → Field[d]}
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U)) (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (U t) :=
  hU.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_slice_time {d : ℕ} {U : ℝ → Field[d]}
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U)) (x : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ U τ x) :=
  hU.comp (contDiff_id.prodMk contDiff_const)

private lemma hasDerivAt_slice_space {d : ℕ} {U : ℝ → Field[d]}
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U)) (t x : ℝ) :
    HasDerivAt (U t) (fderiv ℝ (Function.uncurry U) (t, x) (0, 1)) x := by
  have hγ : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact ((hU.differentiable (by simp) (t, x)).hasFDerivAt).comp_hasDerivAt x hγ

private lemma hasDerivAt_slice_time {d : ℕ} {U : ℝ → Field[d]}
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U)) (t x : ℝ) :
    HasDerivAt (fun τ ↦ U τ x) (fderiv ℝ (Function.uncurry U) (t, x) (1, 0)) t := by
  have hγ : HasDerivAt (fun τ : ℝ ↦ (τ, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hU.differentiable (by simp) (t, x)).hasFDerivAt).comp_hasDerivAt t hγ

private lemma deriv_slice_space_eq {d : ℕ} {U : ℝ → Field[d]}
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U)) (t x : ℝ) :
    deriv (U t) x = fderiv ℝ (Function.uncurry U) (t, x) (0, 1) :=
  (hasDerivAt_slice_space hU t x).deriv

private lemma timeDeriv_eq_fderiv {d : ℕ} {U : ℝ → Field[d]}
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U)) (t x : ℝ) :
    timeDeriv U t x = fderiv ℝ (Function.uncurry U) (t, x) (1, 0) := by
  rw [timeDeriv_apply]; exact (hasDerivAt_slice_time hU t x).deriv

private lemma contDiff_uncurry_spaceDeriv {d : ℕ} {U : ℝ → Field[d]}
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t ↦ deriv (U t)) := by
  have heq : (Function.uncurry fun t ↦ deriv (U t)) =
      fun p : ℝ × ℝ ↦ (ContinuousLinearMap.apply ℝ Vec[d] ((0 : ℝ), (1 : ℝ)))
        (fderiv ℝ (Function.uncurry U) p) := funext fun ⟨t, x⟩ ↦ deriv_slice_space_eq hU t x
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ Vec[d] ((0 : ℝ), (1 : ℝ))).contDiff.comp
    (hU.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

private lemma contDiff_uncurry_timeDeriv {d : ℕ} {U : ℝ → Field[d]}
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (timeDeriv U)) := by
  have heq : Function.uncurry (timeDeriv U) =
      fun p : ℝ × ℝ ↦ (ContinuousLinearMap.apply ℝ Vec[d] ((1 : ℝ), (0 : ℝ)))
        (fderiv ℝ (Function.uncurry U) p) := funext fun ⟨t, x⟩ ↦ timeDeriv_eq_fderiv hU t x
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ Vec[d] ((1 : ℝ), (0 : ℝ))).contDiff.comp
    (hU.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

private lemma contDiff_uncurry_mixedSpaceTimeDeriv {d : ℕ} {U : ℝ → Field[d]}
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U)) (r₁ r₂ : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (mixedSpaceTimeDeriv r₁ r₂ U)) := by
  induction r₁ generalizing U with
  | zero =>
    induction r₂ with
    | zero => simpa using hU
    | succ r₂ ih₂ =>
      rw [show mixedSpaceTimeDeriv 0 (r₂ + 1) U =
          fun t ↦ deriv (mixedSpaceTimeDeriv 0 r₂ U t) from
        funext fun t ↦ mixedSpaceTimeDeriv_succ_right 0 r₂ U t]
      exact contDiff_uncurry_spaceDeriv ih₂
  | succ r₁ ih₁ =>
    rw [mixedSpaceTimeDeriv_succ_left]; exact ih₁ (contDiff_uncurry_timeDeriv hU)

/-- Symmetry of mixed partial derivatives ($\partial_x \partial_t U = \partial_t \partial_x U$).
-/
private lemma deriv_timeDeriv_eq {d : ℕ} {U : ℝ → Field[d]}
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U)) (t x : ℝ) :
    deriv (timeDeriv U t) x = timeDeriv (fun τ ↦ deriv (U τ)) t x := by
  set F := Function.uncurry U
  have hDF : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ F) := hU.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hDF_diff := (hDF.differentiable (by simp) (t, x)).hasFDerivAt
  let e₁ : ℝ × ℝ := (1, 0); let e₂ : ℝ × ℝ := (0, 1)
  have h₁ : HasDerivAt (timeDeriv U t) (fderiv ℝ (fderiv ℝ F) (t, x) e₂ e₁) x := by
    rw [show timeDeriv U t = fun y ↦ (ContinuousLinearMap.apply ℝ Vec[d] e₁) (fderiv ℝ F (t, y))
      from funext fun y ↦ timeDeriv_eq_fderiv hU t y]
    exact (ContinuousLinearMap.apply ℝ Vec[d] e₁).hasFDerivAt.comp_hasDerivAt x
      (hDF_diff.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x)))
  have h₂ : HasDerivAt (fun τ ↦ deriv (U τ) x) (fderiv ℝ (fderiv ℝ F) (t, x) e₁ e₂) t := by
    rw [show (fun τ ↦ deriv (U τ) x) =
      fun τ ↦ (ContinuousLinearMap.apply ℝ Vec[d] e₂) (fderiv ℝ F (τ, x))
      from funext fun τ ↦ deriv_slice_space_eq hU τ x]
    exact (ContinuousLinearMap.apply ℝ Vec[d] e₂).hasFDerivAt.comp_hasDerivAt t
      (hDF_diff.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)))
  have hle2 : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by simp
  have hsym : IsSymmSndFDerivAt ℝ F (t, x) :=
    (hU.contDiffAt.of_le hle2).isSymmSndFDerivAt (by simp)
  rw [h₁.deriv, timeDeriv_apply, h₂.deriv, hsym.eq e₂ e₁]

private lemma timeDeriv_mixedSpaceTimeDeriv_eq {d : ℕ} {U : ℝ → Field[d]}
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U)) (r₁ r₂ : ℕ) :
    timeDeriv (mixedSpaceTimeDeriv r₁ r₂ U) = mixedSpaceTimeDeriv (r₁ + 1) r₂ U := by
  induction r₂ with
  | zero =>
    ext t x; simp only [timeDeriv_apply, mixedSpaceTimeDeriv_zero_right, iteratedDeriv_succ]
  | succ r₂ ih =>
    ext t x
    have hcd := contDiff_uncurry_mixedSpaceTimeDeriv hU r₁ r₂
    rw [show mixedSpaceTimeDeriv r₁ (r₂ + 1) U = fun τ ↦ deriv (mixedSpaceTimeDeriv r₁ r₂ U τ)
      from funext fun τ ↦ mixedSpaceTimeDeriv_succ_right r₁ r₂ U τ,
      ← deriv_timeDeriv_eq hcd t x, ih, ← mixedSpaceTimeDeriv_succ_right]

private lemma mixedSpaceTimeDeriv_time_shift {d : ℕ} (r₁ r₂ : ℕ) (U : ℝ → Field[d])
    (t t₀ : ℝ) :
    mixedSpaceTimeDeriv r₁ r₂ (fun τ x ↦ U (τ + t₀) x) t =
      mixedSpaceTimeDeriv r₁ r₂ U (t + t₀) := by
  funext x; rw [mixedSpaceTimeDeriv_apply, mixedSpaceTimeDeriv_apply]; congr 1; funext y
  exact congrFun (iteratedDeriv_comp_add_const (n := r₁) (f := fun τ ↦ U τ y) (s := t₀)) t

private lemma hasDerivAt_intervalIntegral_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → ℝ → E}
    (hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g))
    {g' : ℝ → E} {a b t : ℝ} (hg' : ∀ x, HasDerivAt (fun τ ↦ g τ x) (g' x) t) :
    HasDerivAt (fun τ ↦ ∫ x in a..b, g τ x) (∫ x in a..b, g' x) t := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by simp
  have hDeriv := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (a := a) (b := b) Filter.univ_mem (hg.of_le hle1).contDiffOn (x₀ := t)).hasDerivAt
  have hcont : Continuous (fun x : ℝ ↦ fderiv ℝ (fun τ ↦ g τ x) t) := by
    have hpart : ∀ x, fderiv ℝ (fun τ ↦ g τ x) t =
        (fderiv ℝ (Function.uncurry g) (t, x)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := fun x ↦ by
      have hγ : HasFDerivAt (fun τ : ℝ ↦ (τ, x)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
      exact ((hg.differentiable (by simp) (t, x)).hasFDerivAt.comp t hγ).fderiv
    simp_rw [hpart]
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) E).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
        ((hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.comp
          (continuous_const.prodMk continuous_id))
  have hcomm := (ContinuousLinearMap.apply ℝ E (1 : ℝ)).intervalIntegral_comp_comm
    (a := a) (b := b) (μ := volume) (hcont.intervalIntegrable _ _)
  have happly : ((∫ x in a..b, fderiv ℝ (fun τ ↦ g τ x) t) 1) = ∫ x in a..b, g' x := by
    change (ContinuousLinearMap.apply ℝ E (1 : ℝ))
      (∫ x in a..b, fderiv ℝ (fun τ ↦ g τ x) t) = _
    rw [← hcomm]
    exact intervalIntegral.integral_congr fun x _ ↦ (hg' x).deriv
  rwa [happly] at hDeriv

end SmoothSpaceTimeHelpers

section PdeInvariance

variable {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} {U U₁ U₂ : ℝ → Field[n]}

/-- Each time slice `U t` of a smooth periodic PDE solution belongs to `IsPeriodicSmooth`. -/
theorem IsRelaxationPdeSol.isPeriodicSmooth (hU : IsRelaxationPdeSol A Q ε U) (t : ℝ) :
    IsPeriodicSmooth (U t) := by
  rw [isRelaxationPdeSol_iff] at hU; rw [isPeriodicSmooth_iff]
  exact ⟨contDiff_slice_space hU.1 t, hU.2.1 t⟩

/-- Sum of two exact solutions of the linear relaxation PDE is an exact solution. -/
theorem IsRelaxationPdeSol.add (hU₁ : IsRelaxationPdeSol A Q ε U₁)
    (hU₂ : IsRelaxationPdeSol A Q ε U₂) :
    IsRelaxationPdeSol A Q ε (U₁ + U₂) := by
  rw [isRelaxationPdeSol_iff] at hU₁ hU₂ ⊢
  refine ⟨hU₁.1.add hU₂.1, fun t ↦ (hU₁.2.1 t).add (hU₂.2.1 t), fun t x ↦ ?_⟩
  have ht₁ := hasDerivAt_slice_time hU₁.1 t x; have ht₂ := hasDerivAt_slice_time hU₂.1 t x
  have hx₁ := hasDerivAt_slice_space hU₁.1 t x; have hx₂ := hasDerivAt_slice_space hU₂.1 t x
  have hdt : timeDeriv (U₁ + U₂) t x = timeDeriv U₁ t x + timeDeriv U₂ t x := by
    rw [timeDeriv_apply, timeDeriv_apply, timeDeriv_apply, ht₁.deriv, ht₂.deriv]
    exact (ht₁.add ht₂).deriv
  have hdx : deriv ((U₁ + U₂) t) x = deriv (U₁ t) x + deriv (U₂ t) x := by
    rw [hx₁.deriv, hx₂.deriv]; exact (hx₁.add hx₂).deriv
  rw [hdt, hdx, map_add, Pi.add_apply, Pi.add_apply, map_add, smul_add,
    ← hU₁.2.2 t x, ← hU₂.2.2 t x]
  abel

/-- Scalar multiple of an exact solution of the linear relaxation PDE is an exact solution. -/
theorem IsRelaxationPdeSol.smul (c : ℝ) (hU : IsRelaxationPdeSol A Q ε U) :
    IsRelaxationPdeSol A Q ε (c • U) := by
  rw [isRelaxationPdeSol_iff] at hU ⊢
  refine ⟨hU.1.const_smul c, fun t ↦ (hU.2.1 t).smul c, fun t x ↦ ?_⟩
  have ht := hasDerivAt_slice_time hU.1 t x; have hx := hasDerivAt_slice_space hU.1 t x
  have hdt : timeDeriv (c • U) t x = c • timeDeriv U t x := by
    rw [timeDeriv_apply, timeDeriv_apply, ht.deriv]; exact (ht.const_smul c).deriv
  have hdx : deriv ((c • U) t) x = c • deriv (U t) x := by
    rw [hx.deriv]; exact (hx.const_smul c).deriv
  rw [hdt, hdx, map_smul, ← smul_add, hU.2.2 t x, Pi.smul_apply, Pi.smul_apply, map_smul,
    smul_comm]

/-- Difference of two exact solutions of the linear relaxation PDE is an exact solution. -/
theorem IsRelaxationPdeSol.sub (hU₁ : IsRelaxationPdeSol A Q ε U₁)
    (hU₂ : IsRelaxationPdeSol A Q ε U₂) :
    IsRelaxationPdeSol A Q ε (fun t ↦ U₁ t - U₂ t) := by
  rw [show (fun t ↦ U₁ t - U₂ t) = U₁ + (-1 : ℝ) • U₂ by ext t x i; simp [sub_eq_add_neg]]
  exact hU₁.add (hU₂.smul (-1 : ℝ))

/-- Time-shift invariance of the autonomous linear relaxation PDE. -/
theorem IsRelaxationPdeSol.time_shift (hU : IsRelaxationPdeSol A Q ε U) (t₀ : ℝ) :
    IsRelaxationPdeSol A Q ε (fun t x ↦ U (t + t₀) x) := by
  rw [isRelaxationPdeSol_iff] at hU ⊢
  refine ⟨hU.1.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd),
    fun t ↦ hU.2.1 (t + t₀), fun t x ↦ ?_⟩
  have hdt : timeDeriv (fun τ y ↦ U (τ + t₀) y) t x = timeDeriv U (t + t₀) x := by
    rw [timeDeriv_apply, timeDeriv_apply]
    exact deriv_comp_add_const (f := fun τ ↦ U τ x) (a := t₀) (x := t)
  rw [hdt]; exact hU.2.2 (t + t₀) x

/-- Spatial derivative $\partial_x U$ of an exact solution satisfies the same relaxation PDE. -/
theorem IsRelaxationPdeSol.spaceDeriv (hU : IsRelaxationPdeSol A Q ε U) :
    IsRelaxationPdeSol A Q ε (fun t ↦ deriv (U t)) := by
  have hps := fun t ↦ hU.isPeriodicSmooth t
  rw [isRelaxationPdeSol_iff] at hU ⊢
  refine ⟨contDiff_uncurry_spaceDeriv hU.1, fun t ↦ (hps t).deriv.periodic, fun t x ↦ ?_⟩
  set LA := (Matrix.toEuclideanLin A).toContinuousLinearMap
  set LQ := (Matrix.toEuclideanLin Q).toContinuousLinearMap
  have hd₁ : HasDerivAt (timeDeriv U t) (deriv (timeDeriv U t) x) x :=
    ((contDiff_slice_space (contDiff_uncurry_timeDeriv hU.1) t).differentiable
      (by simp) x).hasDerivAt
  have hd₂ : HasDerivAt (fun y ↦ LA (deriv (U t) y)) (LA (deriv (deriv (U t)) x)) x :=
    LA.hasFDerivAt.comp_hasDerivAt x
      (((hps t).deriv.contDiff.differentiable (by simp) x).hasDerivAt)
  have hd₃ : HasDerivAt (fun y ↦ (1 / ε) • LQ (U t y)) ((1 / ε) • LQ (deriv (U t) x)) x :=
    (LQ.hasFDerivAt.comp_hasDerivAt x (((hps t).differentiable x).hasDerivAt)).const_smul (1 / ε)
  have hlhs : HasDerivAt (fun y ↦ (1 / ε) • LQ (U t y))
      (deriv (timeDeriv U t) x + LA (deriv (deriv (U t)) x)) x :=
    (hd₁.add hd₂).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ (hU.2.2 t y).symm)
  rw [← deriv_timeDeriv_eq hU.1 t x]
  exact hlhs.unique hd₃

/-- Temporal derivative $\partial_t U$ of an exact solution satisfies the same relaxation PDE. -/
theorem IsRelaxationPdeSol.timeDeriv (hU : IsRelaxationPdeSol A Q ε U) :
    IsRelaxationPdeSol A Q ε (Papers.arxiv_2310_05342.timeDeriv U) := by
  rw [isRelaxationPdeSol_iff] at hU ⊢
  refine ⟨contDiff_uncurry_timeDeriv hU.1, fun t x ↦ ?_, fun t x ↦ ?_⟩
  · simp only [timeDeriv_apply]
    rw [show (fun τ ↦ U τ (x + 2 * Real.pi)) = fun τ ↦ U τ x from funext fun τ ↦ hU.2.1 τ x]
  · set LA := (Matrix.toEuclideanLin A).toContinuousLinearMap
    set LQ := (Matrix.toEuclideanLin Q).toContinuousLinearMap
    have hd₁ : HasDerivAt (fun τ ↦ Papers.arxiv_2310_05342.timeDeriv U τ x)
        (Papers.arxiv_2310_05342.timeDeriv (Papers.arxiv_2310_05342.timeDeriv U) t x) t := by
      rw [timeDeriv_apply]
      exact ((contDiff_slice_time (contDiff_uncurry_timeDeriv hU.1) x).differentiable
        (by simp) t).hasDerivAt
    have hd₂ : HasDerivAt (fun τ ↦ LA (deriv (U τ) x))
        (LA (Papers.arxiv_2310_05342.timeDeriv (fun τ ↦ deriv (U τ)) t x)) t := by
      rw [timeDeriv_apply]
      exact LA.hasFDerivAt.comp_hasDerivAt t
        (((contDiff_slice_time (contDiff_uncurry_spaceDeriv hU.1) x).differentiable
          (by simp) t).hasDerivAt)
    have hd₃ : HasDerivAt (fun τ ↦ (1 / ε) • LQ (U τ x))
        ((1 / ε) • LQ (Papers.arxiv_2310_05342.timeDeriv U t x)) t := by
      rw [timeDeriv_apply]
      exact (LQ.hasFDerivAt.comp_hasDerivAt t
        (((contDiff_slice_time hU.1 x).differentiable (by simp) t).hasDerivAt)).const_smul (1 / ε)
    have hlhs : HasDerivAt (fun τ ↦ (1 / ε) • LQ (U τ x))
        (Papers.arxiv_2310_05342.timeDeriv (Papers.arxiv_2310_05342.timeDeriv U) t x +
          LA (Papers.arxiv_2310_05342.timeDeriv (fun τ ↦ deriv (U τ)) t x)) t :=
      (hd₁.add hd₂).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ (hU.2.2 τ x).symm)
    rw [deriv_timeDeriv_eq hU.1 t x]
    exact hlhs.unique hd₃

/-- Mixed space-time derivative $\partial_t^{r_1} \partial_x^{r_2} U$ satisfies the same
relaxation PDE. -/
theorem IsRelaxationPdeSol.mixedSpaceTimeDeriv (hU : IsRelaxationPdeSol A Q ε U) (r₁ r₂ : ℕ) :
    IsRelaxationPdeSol A Q ε (Papers.arxiv_2310_05342.mixedSpaceTimeDeriv r₁ r₂ U) := by
  induction r₁ generalizing U with
  | zero =>
    induction r₂ with
    | zero => simpa using hU
    | succ r₂ ih₂ =>
      rw [show Papers.arxiv_2310_05342.mixedSpaceTimeDeriv 0 (r₂ + 1) U =
        fun t ↦ deriv (Papers.arxiv_2310_05342.mixedSpaceTimeDeriv 0 r₂ U t) from
        funext fun t ↦ mixedSpaceTimeDeriv_succ_right 0 r₂ U t]
      exact ih₂.spaceDeriv
  | succ r₁ ih₁ => rw [mixedSpaceTimeDeriv_succ_left]; exact ih₁ hU.timeDeriv

private lemma contDiff_fourier_real (m : ℤ) (T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ fourier m (y : AddCircle T)) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * Complex.ofRealCLM y / (T : ℂ)) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _
  have hcomp : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : ℝ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (y : ℂ) / (T : ℂ))) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp hlin
  simpa only [fourier_coe_apply] using hcomp

private lemma contDiff_modeCoeff_time {d : ℕ} {U : ℝ → Field[d]}
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U)) (k : ℤ) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ modeCoeff (U t) k i) := by
  let projC : Vec[d] →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Vec[d] →L[ℝ] ℝ)
  let f : ℝ × ℝ → ℂ := fun p ↦
    fourier (-k) (p.2 : AddCircle (2 * Real.pi - 0)) * projC (Function.uncurry U p)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    ((contDiff_fourier_real (-k) (2 * Real.pi - 0)).comp contDiff_snd).mul
      (projC.contDiff.comp hU)
  have heq : (fun t : ℝ ↦ modeCoeff (U t) k i) = fun t : ℝ ↦
      ((1 / (2 * Real.pi - 0) : ℝ) : ℂ) * ∫ y in (0 : ℝ)..(2 * Real.pi), f (t, y) := by
    ext t; simp [modeCoeff_def, fourierCoeffOn_eq_integral, f, projC, real_smul, smul_eq_mul]
  rw [heq]; exact contDiff_const.mul hf.parametric_intervalIntegral

private lemma hasDerivAt_modeCoeff_time {d : ℕ} {U : ℝ → Field[d]}
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U)) (k : ℤ) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ modeCoeff (U τ) k i)
      (modeCoeff (Papers.arxiv_2310_05342.timeDeriv U t) k i) t := by
  let projC : Vec[d] →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Vec[d] →L[ℝ] ℝ)
  let g : ℝ → ℝ → ℂ := fun τ y ↦ fourier (-k) (y : AddCircle (2 * Real.pi - 0)) * projC (U τ y)
  have hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g) :=
    ((contDiff_fourier_real (-k) (2 * Real.pi - 0)).comp contDiff_snd).mul
      (projC.contDiff.comp hU)
  have hint := hasDerivAt_intervalIntegral_of_contDiff hg (a := (0 : ℝ)) (b := 2 * Real.pi)
    (t := t) fun y ↦ by
      have hp : HasDerivAt (fun τ ↦ projC (U τ y))
          (projC (Papers.arxiv_2310_05342.timeDeriv U t y)) t := by
        rw [timeDeriv_eq_fderiv hU t y]
        exact projC.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice_time hU t y)
      exact hp.const_mul _
  simpa [modeCoeff_def, fourierCoeffOn_eq_integral, g, projC, real_smul, smul_eq_mul] using
    hint.const_mul ((1 / (2 * Real.pi - 0) : ℝ) : ℂ)

/-- Fourier-Galerkin truncation $\mathcal{P}_N U$ of an exact solution satisfies the same
relaxation PDE. -/
theorem IsRelaxationPdeSol.fourierProj (hU : IsRelaxationPdeSol A Q ε U) (N : ℕ) :
    IsRelaxationPdeSol A Q ε (fun t ↦ Papers.arxiv_2310_05342.fourierProj N (U t)) := by
  have hps := fun t ↦ hU.isPeriodicSmooth t
  rw [isRelaxationPdeSol_iff] at hU ⊢
  refine ⟨(contDiff_piLp 2).mpr fun i ↦ ?_,
    fun t ↦ (isTrigPoly_fourierProj N (U t)).isPeriodicSmooth.periodic, fun t x ↦ ?_⟩
  · rw [show (fun p : ℝ × ℝ ↦
        (Function.uncurry (fun t ↦ Papers.arxiv_2310_05342.fourierProj N (U t)) p).ofLp i) =
        fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (modeCoeff (U p.1) k i * fourier k (p.2 : AddCircle (2 * Real.pi))).re from
      funext fun ⟨t, x⟩ ↦ fourierProj_apply N (U t) x i]
    exact ContDiff.sum fun k _ ↦ Complex.reCLM.contDiff.comp
      (((contDiff_modeCoeff_time hU.1 k i).comp contDiff_fst).mul
        ((contDiff_fourier_real k (2 * Real.pi)).comp contDiff_snd))
  · have hdt : Papers.arxiv_2310_05342.timeDeriv
        (fun τ ↦ Papers.arxiv_2310_05342.fourierProj N (U τ)) t x =
        Papers.arxiv_2310_05342.fourierProj N (Papers.arxiv_2310_05342.timeDeriv U t) x := by
      ext i
      have hproj : HasDerivAt (fun τ ↦ Papers.arxiv_2310_05342.fourierProj N (U τ) x i)
          (Papers.arxiv_2310_05342.fourierProj N
            (Papers.arxiv_2310_05342.timeDeriv U t) x i) t := by
        simp only [fourierProj_apply]
        exact HasDerivAt.fun_sum fun k _ ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_modeCoeff_time hU.1 k i t).mul_const _)
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ Papers.arxiv_2310_05342.fourierProj N (U τ) x) :=
        (contDiff_piLp 2).mpr fun j ↦ by
          simp only [fourierProj_apply]
          exact ContDiff.sum fun k _ ↦ Complex.reCLM.contDiff.comp
            ((contDiff_modeCoeff_time hU.1 k j).mul contDiff_const)
      rw [timeDeriv_apply]
      exact ((EuclideanSpace.proj i : Vec[n] →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        ((hcd.differentiable (by simp) t).hasDerivAt)).unique hproj
    have hdt_cont := (contDiff_slice_space (contDiff_uncurry_timeDeriv hU.1) t).continuous
    have hdx_cont := ((hps t).deriv.toEuclideanLin A).continuous
    rw [hdt, deriv_fourierProj N (hps t),
      ← congrFun (fourierProj_toEuclideanLin N A (hps t).deriv.continuous) x,
      ← Pi.add_apply, ← fourierProj_add N hdt_cont hdx_cont,
      show (Papers.arxiv_2310_05342.timeDeriv U t +
        fun y ↦ Matrix.toEuclideanLin A (deriv (U t) y)) =
        (1 / ε) • fun y ↦ Matrix.toEuclideanLin Q (U t y) from funext fun y ↦ hU.2.2 t y,
      fourierProj_smul, Pi.smul_apply, fourierProj_toEuclideanLin N Q (hps t).continuous]

/-- Fourier truncation remainder $U - \mathcal{P}_N U$ of an exact solution satisfies the same
relaxation PDE. -/
theorem IsRelaxationPdeSol.sub_fourierProj (hU : IsRelaxationPdeSol A Q ε U) (N : ℕ) :
    IsRelaxationPdeSol A Q ε (fun t ↦ U t - Papers.arxiv_2310_05342.fourierProj N (U t)) :=
  hU.sub (hU.fourierProj N)

end PdeInvariance

/-! ### Global Exact Solution Existence on Trigonometric Polynomials $P_N$ -/

section TrigPolyExistence

private noncomputable def complexMatrixCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  (M.map Complex.ofReal).mulVecLin.toContinuousLinearMap

private lemma complexMatrixCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → ℂ) (i : Fin n) :
    complexMatrixCLM M z i = ∑ j : Fin n, (M i j : ℂ) * z j := by
  simp [complexMatrixCLM, Matrix.mulVec, dotProduct]

private lemma hasDerivAt_fourier_real (k : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ fourier k (y : AddCircle (2 * Real.pi)))
      ((Complex.I * (k : ℂ)) * fourier k (x : AddCircle (2 * Real.pi))) x := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp_eq (y : ℝ) : fourier k (y : AddCircle (2 * Real.pi)) =
      Complex.exp ((Complex.I * (k : ℂ)) * (y : ℂ)) := by
    rw [fourier_coe_apply]; congr 1; push_cast; field_simp [hpi]
  rw [funext hexp_eq, hexp_eq x]
  have hlin : HasDerivAt (fun y : ℝ ↦ (Complex.I * (k : ℂ)) * (y : ℂ))
      ((Complex.I * (k : ℂ)) * 1) x :=
    (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (k : ℂ))
  rw [mul_one] at hlin
  simpa [mul_comm] using hlin.cexp

private noncomputable def trigPolyPdeSol {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (N : ℕ) (u₀ : Field[n]) (t x : ℝ) : Vec[n] :=
  let LA := complexMatrixCLM A; let LQ := complexMatrixCLM Q
  toLp 2 fun i ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (((NormedSpace.exp (t • (-(Complex.I * (k : ℂ)) • LA + ((1 / ε : ℝ) : ℂ) • LQ)))
      (fun j ↦ modeCoeff u₀ k j) i) * fourier k (x : AddCircle (2 * Real.pi))).re

/-- For any trigonometric polynomial initial datum $u_0 \in P_N$, there exists a global smooth
$2\pi$-periodic exact solution $U$ of $\partial_t U + A \partial_x U = \varepsilon^{-1} Q U$ with
$U(0) = u_0$. -/
theorem exists_relaxationPdeSol_of_isTrigPoly {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) {N : ℕ} {u₀ : Field[n]} (hu₀ : IsTrigPoly N u₀) :
    ∃ U : ℝ → Field[n], IsRelaxationPdeSol A Q ε U ∧ U 0 = u₀ := by
  set LA := complexMatrixCLM A; set LQ := complexMatrixCLM Q
  let L : ℤ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
    fun k ↦ -(Complex.I * (k : ℂ)) • LA + ((1 / ε : ℝ) : ℂ) • LQ
  let c₀ : ℤ → (Fin n → ℂ) := fun k j ↦ modeCoeff u₀ k j
  let chat : ℤ → ℝ → (Fin n → ℂ) := fun k t ↦ (NormedSpace.exp (t • L k)) (c₀ k)
  let U : ℝ → Field[n] := trigPolyPdeSol A Q ε N u₀
  have hU_apply (t x : ℝ) (i : Fin n) :
      (U t x).ofLp i = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (chat k t i * fourier k (x : AddCircle (2 * Real.pi))).re := rfl
  have hchat_cd (k : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (chat k) :=
    ((ContinuousLinearMap.apply ℂ (Fin n → ℂ) (c₀ k)).restrictScalars ℝ).contDiff.comp
      ((NormedSpace.contDiff_exp (𝕂 := ℝ)).comp (contDiff_id.smul contDiff_const))
  have hU_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U) :=
    (contDiff_piLp 2).mpr fun i ↦ by
      rw [show (fun p : ℝ × ℝ ↦ (Function.uncurry U p).ofLp i) =
          fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (chat k p.1 i * fourier k (p.2 : AddCircle (2 * Real.pi))).re from
        funext fun ⟨t, x⟩ ↦ hU_apply t x i]
      let pi_proj : (Fin n → ℂ) →L[ℝ] ℂ :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).restrictScalars ℝ
      exact ContDiff.sum fun k _ ↦ Complex.reCLM.contDiff.comp
        ((pi_proj.contDiff.comp ((hchat_cd k).comp contDiff_fst)).mul
          ((contDiff_fourier_real k (2 * Real.pi)).comp contDiff_snd))
  refine ⟨U, ?_, ?_⟩
  · rw [isRelaxationPdeSol_iff]
    refine ⟨hU_cd, fun t x ↦ ?_, fun t x ↦ ?_⟩
    · ext i; change (U t (x + 2 * Real.pi)).ofLp i = (U t x).ofLp i
      rw [hU_apply, hU_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [AddCircle.coe_add_period]
    · have hchat_deriv (k : ℤ) (i : Fin n) :
          HasDerivAt (fun τ ↦ chat k τ i) (L k (chat k t) i) t := by
        let pi_proj : (Fin n → ℂ) →L[ℝ] ℂ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).restrictScalars ℝ
        exact pi_proj.hasFDerivAt.comp_hasDerivAt t
          (((ContinuousLinearMap.apply ℂ (Fin n → ℂ) (c₀ k)).restrictScalars ℝ)
            |>.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (L k) t))
      ext i
      have hdt_i : (timeDeriv U t x).ofLp i = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (L k (chat k t) i * fourier k (x : AddCircle (2 * Real.pi))).re := by
        have hproj : HasDerivAt (fun τ ↦ (U τ x).ofLp i)
            (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (L k (chat k t) i * fourier k (x : AddCircle (2 * Real.pi))).re) t := by
          simp only [hU_apply]
          exact HasDerivAt.fun_sum fun k _ ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
            ((hchat_deriv k i).mul_const _)
        rw [timeDeriv_eq_fderiv hU_cd t x]
        exact ((EuclideanSpace.proj i : Vec[n] →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_slice_time hU_cd t x)).unique hproj
      have hdx_j (j : Fin n) : (deriv (U t) x).ofLp j = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (chat k t j *
            ((Complex.I * (k : ℂ)) * fourier k (x : AddCircle (2 * Real.pi)))).re := by
        have hproj : HasDerivAt (fun y ↦ (U t y).ofLp j)
            (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (chat k t j *
              ((Complex.I * (k : ℂ)) * fourier k (x : AddCircle (2 * Real.pi)))).re) x := by
          simp only [hU_apply]
          exact HasDerivAt.fun_sum fun k _ ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_fourier_real k x).const_mul (chat k t j))
        rw [deriv_slice_space_eq hU_cd t x]
        exact ((EuclideanSpace.proj j : Vec[n] →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x
          (hasDerivAt_slice_space hU_cd t x)).unique hproj
      change (timeDeriv U t x).ofLp i + ∑ j : Fin n, A i j * (deriv (U t) x).ofLp j =
        (1 / ε) * ∑ j : Fin n, Q i j * (U t x).ofLp j
      simp_rw [hdt_i, hdx_j, hU_apply]
      have hmode (k : ℤ) :
          (L k (chat k t) i * fourier k (x : AddCircle (2 * Real.pi))).re +
            ∑ j : Fin n, A i j *
              (chat k t j *
                ((Complex.I * (k : ℂ)) * fourier k (x : AddCircle (2 * Real.pi)))).re =
            (1 / ε) * ∑ j : Fin n, Q i j *
              (chat k t j * fourier k (x : AddCircle (2 * Real.pi))).re := by
        have hLk : L k (chat k t) i =
            -(Complex.I * (k : ℂ)) * (∑ j : Fin n, (A i j : ℂ) * chat k t j) +
              ((1 / ε : ℝ) : ℂ) * (∑ j : Fin n, (Q i j : ℂ) * chat k t j) := by
          change ((-(Complex.I * (k : ℂ)) • LA + ((1 / ε : ℝ) : ℂ) • LQ) (chat k t)) i = _
          simp only [add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, LA, LQ,
            complexMatrixCLM_apply, smul_eq_mul]
        have hsumA : (∑ j : Fin n, A i j * (chat k t j *
            ((Complex.I * (k : ℂ)) * fourier k (x : AddCircle (2 * Real.pi)))).re) =
            (∑ j : Fin n, (A i j : ℂ) * (chat k t j *
              ((Complex.I * (k : ℂ)) * fourier k (x : AddCircle (2 * Real.pi))))).re := by
          rw [Complex.re_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.mul_re]
        have hsumQ : (1 / ε) * (∑ j : Fin n, Q i j *
            (chat k t j * fourier k (x : AddCircle (2 * Real.pi))).re) =
            (((1 / ε : ℝ) : ℂ) * ∑ j : Fin n, (Q i j : ℂ) *
              (chat k t j * fourier k (x : AddCircle (2 * Real.pi)))).re := by
          rw [Complex.mul_re]
          simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.mul_re]
        rw [hLk, hsumA, hsumQ, ← Complex.add_re]; congr 1
        simp only [add_mul, Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hswapA : (∑ j : Fin n, A i j * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (chat k t j *
              ((Complex.I * (k : ℂ)) * fourier k (x : AddCircle (2 * Real.pi)))).re) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ j : Fin n, A i j *
            (chat k t j *
              ((Complex.I * (k : ℂ)) * fourier k (x : AddCircle (2 * Real.pi)))).re := by
        simp_rw [fun j : Fin n ↦ Finset.mul_sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
          (fun k ↦ (chat k t j *
            ((Complex.I * (k : ℂ)) * fourier k (x : AddCircle (2 * Real.pi)))).re) (A i j)]
        exact Finset.sum_comm
      have hswapQ : (1 / ε) * (∑ j : Fin n, Q i j * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (chat k t j * fourier k (x : AddCircle (2 * Real.pi))).re) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 / ε) * ∑ j : Fin n, Q i j *
            (chat k t j * fourier k (x : AddCircle (2 * Real.pi))).re := by
        simp_rw [fun j : Fin n ↦ Finset.mul_sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
          (fun k ↦ (chat k t j * fourier k (x : AddCircle (2 * Real.pi))).re) (Q i j)]
        rw [Finset.sum_comm, Finset.mul_sum]
      rw [hswapA, hswapQ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hmode k
  · have h0 : U 0 = fourierProj N u₀ := by
      ext x i; change (U 0 x).ofLp i = (fourierProj N u₀ x).ofLp i
      rw [hU_apply, fourierProj_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hchat0 : chat k 0 i = modeCoeff u₀ k i := by
        change ((NormedSpace.exp ((0 : ℝ) • L k)) (c₀ k)) i = modeCoeff u₀ k i
        rw [zero_smul ℝ (L k), NormedSpace.exp_zero]; rfl
      rw [hchat0]
    rw [h0, fourierProj_eq_self_of_isTrigPoly hu₀]

end TrigPolyExistence

/-! ### Stiff Block Inversion and Uniform-in-$\varepsilon$ Regularity Estimates -/

section UniformRegularity

private lemma toEuclideanLin_mul_apply {d₁ d₂ d₃ : ℕ}
    (M₁ : Matrix (Fin d₁) (Fin d₂) ℝ) (M₂ : Matrix (Fin d₂) (Fin d₃) ℝ) (v : Vec[d₃]) :
    Matrix.toEuclideanLin M₁ (Matrix.toEuclideanLin M₂ v) =
      Matrix.toEuclideanLin (M₁ * M₂) v := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma periodicL2Norm_equilPart_sq_le {n r : ℕ} (hr : r ≤ n) {u : Field[n]}
    (hu : Continuous u) :
    periodicL2Norm (fun x ↦ equilPart hr (u x)) ^ 2 ≤ periodicL2Norm u ^ 2 := by
  linarith [periodicL2Norm_sq_eq_equilPart_add_stiffPart hr hu,
    sq_nonneg (periodicL2Norm (fun x ↦ stiffPart hr (u x)))]

private lemma periodicL2Norm_stiffPart_sq_le {n r : ℕ} (hr : r ≤ n) {u : Field[n]}
    (hu : Continuous u) :
    periodicL2Norm (fun x ↦ stiffPart hr (u x)) ^ 2 ≤ periodicL2Norm u ^ 2 := by
  linarith [periodicL2Norm_sq_eq_equilPart_add_stiffPart hr hu,
    sq_nonneg (periodicL2Norm (fun x ↦ equilPart hr (u x)))]

private lemma periodicL2Norm_toEuclideanLin_sq_le {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ)
    {u : Field[d₂]} (hu : Continuous u) :
    periodicL2Norm (fun x ↦ Matrix.toEuclideanLin M (u x)) ^ 2 ≤
      ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ ^ 2 * periodicL2Norm u ^ 2 := by
  rw [← mul_pow]
  exact sq_le_sq₀ (periodicL2Norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (periodicL2Norm_nonneg _)) |>.mpr
    (periodicL2Norm_toEuclideanLin_le M hu)

private lemma periodicL2Norm_add_sq_le_two {d : ℕ} {u v : Field[d]}
    (hu : Continuous u) (hv : Continuous v) :
    periodicL2Norm (u + v) ^ 2 ≤ 2 * (periodicL2Norm u ^ 2 + periodicL2Norm v ^ 2) := by
  have hsq := sq_le_sq₀ (periodicL2Norm_nonneg _)
    (add_nonneg (periodicL2Norm_nonneg u) (periodicL2Norm_nonneg v)) |>.mpr
    (periodicL2Norm_add_le hu hv)
  nlinarith [sq_nonneg (periodicL2Norm u - periodicL2Norm v)]

private lemma periodicL2Norm_sub_sq_le_two {d : ℕ} {u v : Field[d]}
    (hu : Continuous u) (hv : Continuous v) :
    periodicL2Norm (u - v) ^ 2 ≤ 2 * periodicL2Norm u ^ 2 + 2 * periodicL2Norm v ^ 2 := by
  simpa [sub_eq_add_neg, mul_add] using periodicL2Norm_add_sq_le_two hu hv.neg

private lemma periodicL2Norm_timeDeriv_sq_le {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    {ε : ℝ} {U : ℝ → Field[n]} (hU : IsRelaxationPdeSol A Q ε U) (t : ℝ) :
    periodicL2Norm (timeDeriv U t) ^ 2 ≤
      2 * (1 / ε) ^ 2 * ‖(Matrix.toEuclideanLin Q).toContinuousLinearMap‖ ^ 2 *
          periodicL2Norm (U t) ^ 2 +
        2 * ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ^ 2 *
          periodicL2Norm (deriv (U t)) ^ 2 := by
  have hps := hU.isPeriodicSmooth t
  have hpde := ((isRelaxationPdeSol_iff _ _ _ _).mp hU).2.2 t
  have heq : timeDeriv U t =
      ((1 / ε) • fun x ↦ Matrix.toEuclideanLin Q (U t x)) -
        fun x ↦ Matrix.toEuclideanLin A (deriv (U t) x) :=
    funext fun x ↦ eq_sub_of_add_eq (hpde x)
  rw [heq]
  have hsub := periodicL2Norm_sub_sq_le_two
    (((hps.toEuclideanLin Q).smul (1 / ε)).continuous) ((hps.deriv.toEuclideanLin A).continuous)
  rw [periodicL2Norm_smul, mul_pow, sq_abs] at hsub
  have hopQ := periodicL2Norm_toEuclideanLin_sq_le Q hps.continuous
  have hopA := periodicL2Norm_toEuclideanLin_sq_le A hps.deriv.continuous
  have hq := mul_le_mul_of_nonneg_left hopQ (show 0 ≤ 2 * (1 / ε) ^ 2 by positivity)
  linarith

/-- Pointwise stiff-component inversion identity
$W = \varepsilon \hat{S}^{-1}(W_t + A_{21} V_x + A_{22} W_x)$ for exact solutions of the
canonical relaxation system. -/
theorem stiffPart_eq_smul_inv_of_isRelaxationPdeSol {n r : ℕ} (hr_le : r ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ} (hS : IsUnit S_hat.det)
    {ε : ℝ} (hε : ε ≠ 0) {U : ℝ → Field[n]}
    (hU : IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U) (t x : ℝ) :
    stiffPart hr_le (U t x) =
      ε • Matrix.toEuclideanLin S_hat⁻¹
        (stiffPart hr_le (timeDeriv U t x) +
          Matrix.toEuclideanLin (lowerLeftBlock hr_le A) (equilPart hr_le (deriv (U t) x)) +
          Matrix.toEuclideanLin (lowerRightSubblock hr_le A)
            (stiffPart hr_le (deriv (U t) x))) := by
  have hstiff := congrArg (stiffPart hr_le) (((isRelaxationPdeSol_iff _ _ _ _).mp hU).2.2 t x)
  rw [map_add, stiffPart_toEuclideanLin hr_le A (deriv (U t) x), ← add_assoc,
    map_smul, stiffPart_toEuclideanLin_lowerRightBlock] at hstiff
  have hinv := congrArg (fun w ↦ ε • Matrix.toEuclideanLin S_hat⁻¹ w) hstiff
  rw [map_smul, toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul S_hat hS, smul_smul,
    mul_one_div_cancel hε, one_smul,
    show Matrix.toEuclideanLin (1 : Matrix (Fin r) (Fin r) ℝ) (stiffPart hr_le (U t x)) =
      stiffPart hr_le (U t x) by simp] at hinv
  exact hinv.symm

/-- Spatial $L^2$ stiff-component bound deduced from the stiff block equation
$W = \varepsilon \hat{S}^{-1}(W_t + A_{21} V_x + A_{22} W_x)$. -/
theorem periodicL2Norm_stiffPart_sq_le_of_isRelaxationPdeSol {n r : ℕ} (hr_le : r ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ} (hS : IsUnit S_hat.det)
    {ε : ℝ} (hε : ε ≠ 0) {U : ℝ → Field[n]}
    (hU : IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U) (t : ℝ) :
    periodicL2Norm (fun x ↦ stiffPart hr_le (U t x)) ^ 2 ≤
      2 * ‖(Matrix.toEuclideanLin S_hat⁻¹).toContinuousLinearMap‖ ^ 2 * ε ^ 2 *
        (periodicL2Norm (fun x ↦ stiffPart hr_le (timeDeriv U t x)) ^ 2 +
          ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ^ 2 *
            periodicL2Norm (deriv (U t)) ^ 2) := by
  have hps_u := hU.isPeriodicSmooth t; have hps_dt := hU.timeDeriv.isPeriodicSmooth t
  let g₁ : Field[r] := fun x ↦ stiffPart hr_le (timeDeriv U t x)
  let g₂ : Field[r] := fun x ↦ stiffPart hr_le (Matrix.toEuclideanLin A (deriv (U t) x))
  have hg₁_cont := (hps_dt.stiffPart hr_le).continuous
  have hg₂_cont := ((hps_u.deriv.toEuclideanLin A).stiffPart hr_le).continuous
  have hw_eq : (fun x ↦ stiffPart hr_le (U t x)) =
      ε • fun x ↦ Matrix.toEuclideanLin S_hat⁻¹ ((g₁ + g₂) x) := by
    funext x; rw [stiffPart_eq_smul_inv_of_isRelaxationPdeSol hr_le hS hε hU t x]
    simp only [g₁, g₂, Pi.smul_apply, Pi.add_apply, stiffPart_toEuclideanLin, add_assoc]
  have hg₂_le := (periodicL2Norm_stiffPart_sq_le hr_le (hps_u.deriv.toEuclideanLin A).continuous)
    |>.trans (periodicL2Norm_toEuclideanLin_sq_le A hps_u.deriv.continuous)
  rw [hw_eq, periodicL2Norm_smul, mul_pow, sq_abs]
  calc
    ε ^ 2 * periodicL2Norm (fun x ↦ Matrix.toEuclideanLin S_hat⁻¹ ((g₁ + g₂) x)) ^ 2
        ≤ ε ^ 2 * (‖(Matrix.toEuclideanLin S_hat⁻¹).toContinuousLinearMap‖ ^ 2 *
            periodicL2Norm (g₁ + g₂) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (periodicL2Norm_toEuclideanLin_sq_le S_hat⁻¹ (hg₁_cont.add hg₂_cont)) (sq_nonneg ε)
    _ ≤ ε ^ 2 * (‖(Matrix.toEuclideanLin S_hat⁻¹).toContinuousLinearMap‖ ^ 2 *
          (2 * (periodicL2Norm g₁ ^ 2 + periodicL2Norm g₂ ^ 2))) := by
          gcongr; exact periodicL2Norm_add_sq_le_two hg₁_cont hg₂_cont
    _ ≤ ε ^ 2 * (‖(Matrix.toEuclideanLin S_hat⁻¹).toContinuousLinearMap‖ ^ 2 *
          (2 * (periodicL2Norm g₁ ^ 2 +
            ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ^ 2 *
              periodicL2Norm (deriv (U t)) ^ 2))) := by gcongr
    _ = 2 * ‖(Matrix.toEuclideanLin S_hat⁻¹).toContinuousLinearMap‖ ^ 2 * ε ^ 2 *
          (periodicL2Norm g₁ ^ 2 +
            ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ^ 2 *
              periodicL2Norm (deriv (U t)) ^ 2) := by ring

/-- Exact spatial weighted-energy dissipation identity
$\frac{d}{dt} (U, U)_{A_0} = \frac{2}{\varepsilon} (W, W)_{A_{02}\hat{S}}$. -/
private lemma hasDerivAt_periodicWeightedNormSq {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) {ε : ℝ}
    {U : ℝ → Field[n]} (hU : IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U) (t : ℝ) :
    HasDerivAt (fun τ ↦ periodicWeightedNormSq (blockDiagMatrix hr_le A₀₁ A₀₂) (U τ))
      ((2 / ε) * periodicWeightedInner (A₀₂ * S_hat)
        (fun x ↦ stiffPart hr_le (U t x)) (fun x ↦ stiffPart hr_le (U t x))) t := by
  set A₀ := blockDiagMatrix hr_le A₀₁ A₀₂; set Q := lowerRightBlock hr_le S_hat
  have hps := hU.isPeriodicSmooth t
  have hA₀_symm : A₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp h.posDef_blockDiag.isHermitian
  have hConv_symm : (A₀ * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, hA₀_symm.eq,
      ← ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.2.1]
  rcases (isRelaxationPdeSol_iff _ _ _ _).mp hU with ⟨hU_cd, _, hpde⟩
  set LA₀ := (Matrix.toEuclideanLin A₀).toContinuousLinearMap
  let g : ℝ → ℝ → ℝ := fun τ x ↦ inner ℝ (U τ x) (LA₀ (U τ x))
  have hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g) := hU_cd.inner ℝ (LA₀.contDiff.comp hU_cd)
  have hint := hasDerivAt_intervalIntegral_of_contDiff hg (a := (0 : ℝ)) (b := 2 * Real.pi)
    (t := t) (g' := fun x ↦ 2 * inner ℝ (U t x) (Matrix.toEuclideanLin A₀ (timeDeriv U t x)))
    fun x ↦ by
      have hu : HasDerivAt (fun τ ↦ U τ x) (timeDeriv U t x) t := by
        rw [timeDeriv_eq_fderiv hU_cd t x]; exact hasDerivAt_slice_time hU_cd t x
      have hinner : HasDerivAt (fun τ ↦ g τ x)
          (inner ℝ (U t x) (LA₀ (timeDeriv U t x)) + inner ℝ (timeDeriv U t x) (LA₀ (U t x))) t :=
        hu.inner ℝ (LA₀.hasFDerivAt.comp_hasDerivAt t hu)
      have hsym_pt : inner ℝ (timeDeriv U t x) (Matrix.toEuclideanLin A₀ (U t x)) =
          inner ℝ (U t x) (Matrix.toEuclideanLin A₀ (timeDeriv U t x)) := by
        simpa only [Matrix.weightedInner_def, star_trivial] using
          Matrix.weightedInner_conj_symm (Matrix.isHermitian_iff_isSymm.mpr hA₀_symm)
            (timeDeriv U t x) (U t x)
      have hval : inner ℝ (U t x) (LA₀ (timeDeriv U t x)) +
          inner ℝ (timeDeriv U t x) (LA₀ (U t x)) =
          2 * inner ℝ (U t x) (Matrix.toEuclideanLin A₀ (timeDeriv U t x)) := by
        change inner ℝ (U t x) (Matrix.toEuclideanLin A₀ (timeDeriv U t x)) +
          inner ℝ (timeDeriv U t x) (Matrix.toEuclideanLin A₀ (U t x)) = _
        linarith
      rwa [hval] at hinner
  rw [intervalIntegral.integral_const_mul] at hint
  have hE_deriv := hint.const_mul (2 * Real.pi)⁻¹
  have hE_eq : (fun τ ↦ periodicWeightedNormSq A₀ (U τ)) =
      fun τ ↦ (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), g τ x := by
    funext τ; simp [periodicWeightedNormSq_def, periodicWeightedInner_def,
      Matrix.weightedInner_def, g, LA₀]
  rw [← hE_eq] at hE_deriv
  have hrhs_eq : (2 * Real.pi)⁻¹ *
      (2 * ∫ x in (0 : ℝ)..(2 * Real.pi),
        inner ℝ (U t x) (Matrix.toEuclideanLin A₀ (timeDeriv U t x))) =
      (2 / ε) * periodicWeightedInner (A₀₂ * S_hat)
        (fun x ↦ stiffPart hr_le (U t x)) (fun x ↦ stiffPart hr_le (U t x)) := by
    have hrew : (fun x ↦ Matrix.toEuclideanLin A₀ (timeDeriv U t x)) =
        ((1 / ε) • fun x ↦ Matrix.toEuclideanLin (A₀ * Q) (U t x)) -
          fun x ↦ Matrix.toEuclideanLin (A₀ * A) (deriv (U t) x) := funext fun x ↦ by
      rw [eq_sub_of_add_eq (hpde t x), map_sub, map_smul, toEuclideanLin_mul_apply,
        toEuclideanLin_mul_apply]; rfl
    have hAQ : A₀ * Q = lowerRightBlock hr_le (A₀₂ * S_hat) := by
      dsimp [A₀, Q]
      rw [lowerRightBlock_eq_blockDiagMatrix, blockDiagMatrix_mul, Matrix.mul_zero,
        ← lowerRightBlock_eq_blockDiagMatrix]
    rw [show (2 * Real.pi)⁻¹ * (2 * ∫ x in (0 : ℝ)..(2 * Real.pi),
          inner ℝ (U t x) (Matrix.toEuclideanLin A₀ (timeDeriv U t x))) =
        2 * periodicL2Inner (U t) (fun x ↦ Matrix.toEuclideanLin A₀ (timeDeriv U t x)) by
          rw [periodicL2Inner_def]; ring,
      hrew, periodicL2Inner_sub_right hps.continuous
        ((hps.toEuclideanLin (A₀ * Q)).smul (1 / ε)).continuous
        (hps.deriv.toEuclideanLin (A₀ * A)).continuous,
      periodicL2Inner_toEuclideanLin_deriv_eq_zero hConv_symm hps, sub_zero,
      periodicL2Inner_smul_right, hAQ, ← periodicWeightedInner_eq_periodicL2Inner,
      periodicWeightedInner_lowerRightBlock]
    ring
  rwa [hrhs_eq] at hE_deriv

private lemma periodicWeightedNormSq_le_initial {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) {ε : ℝ} (hε : 0 < ε)
    {U : ℝ → Field[n]} (hU : IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U)
    {t : ℝ} (ht : 0 ≤ t) :
    periodicWeightedNormSq (blockDiagMatrix hr_le A₀₁ A₀₂) (U t) ≤
      periodicWeightedNormSq (blockDiagMatrix hr_le A₀₁ A₀₂) (U 0) := by
  let E : ℝ → ℝ := fun τ ↦ periodicWeightedNormSq (blockDiagMatrix hr_le A₀₁ A₀₂) (U τ)
  have hEd := hasDerivAt_periodicWeightedNormSq h hU
  have hDiff : Differentiable ℝ E := fun τ ↦ (hEd τ).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hDiff.continuous.continuousOn
    hDiff.differentiableOn (fun τ _ ↦ ?_) (mem_Ici.mpr le_rfl) ht ht
  rw [(hEd τ).deriv, periodicWeightedInner_def]
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..(2 * Real.pi),
      Matrix.weightedInner (-(A₀₂ * S_hat))
        (stiffPart hr_le (U τ x)) (stiffPart hr_le (U τ x)) :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun x _ ↦ by
      rw [Matrix.weightedInner_def,
        ← Matrix.weightedNorm_sq_of_posSemidef h.posDef_neg_mul.posSemidef]
      exact sq_nonneg _
  have hneg_eq : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Matrix.weightedInner (A₀₂ * S_hat) (stiffPart hr_le (U τ x)) (stiffPart hr_le (U τ x))) =
      -∫ x in (0 : ℝ)..(2 * Real.pi),
        Matrix.weightedInner (-(A₀₂ * S_hat))
          (stiffPart hr_le (U τ x)) (stiffPart hr_le (U τ x)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [Matrix.weightedInner_def]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr Real.two_pi_pos.le) (by linarith))

/-- Uniform-in-$\varepsilon$ spatial Sobolev $H^s$ regularity estimate: for every $s \ge 0$,
there exists $C > 0$ independent of $\varepsilon$ such that
$\|U(\cdot, t)\|_{H^s}^2 \le C \|U(\cdot, 0)\|_{H^s}^2$ for all $t \ge 0$. -/
theorem relaxation_pde_regularity_hs {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) (s : ℕ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε →
      ∀ {U : ℝ → Field[n]}, IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U →
      ∀ {t : ℝ}, 0 ≤ t →
        periodicSobolevNorm s (U t) ^ 2 ≤ C * periodicSobolevNorm s (U 0) ^ 2 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le hr_pos hr_le)
  set A₀ := blockDiagMatrix hr_le A₀₁ A₀₂; have hA₀ := h.posDef_blockDiag
  have hmin := hA₀.minEigenvalue_pos
  have hmax := hmin.trans_le hA₀.isHermitian.minEigenvalue_le_maxEigenvalue
  refine ⟨hA₀.isHermitian.maxEigenvalue / hA₀.isHermitian.minEigenvalue, div_pos hmax hmin,
    fun {ε} hε {U} hU {t} ht ↦ ?_⟩
  rw [periodicSobolevNorm_sq, periodicSobolevNorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hUj := hU.mixedSpaceTimeDeriv 0 j
  have hEj := periodicWeightedNormSq_le_initial h hε hUj ht
  have hlow := minEigenvalue_mul_periodicL2Norm_sq_le hA₀ (hUj.isPeriodicSmooth t).continuous
  have hupp := periodicWeightedNormSq_le_maxEigenvalue_mul hA₀ (hUj.isPeriodicSmooth 0).continuous
  simp only [mixedSpaceTimeDeriv_zero_left] at hEj hlow hupp
  rw [div_mul_eq_mul_div, le_div_iff₀ hmin, mul_comm _ hA₀.isHermitian.minEigenvalue]
  exact hlow.trans (hEj.trans hupp)

private lemma gronwall_const_source {E E' : ℝ → ℝ} {μ K : ℝ}
    (hK : 0 ≤ K) (hderiv : ∀ τ : ℝ, HasDerivAt E (E' τ) τ)
    (hineq : ∀ τ : ℝ, 0 ≤ τ → E' τ ≤ -μ * E τ + μ * K) {t : ℝ} (ht : 0 ≤ t) :
    E t ≤ K + Real.exp (-μ * t) * E 0 := by
  let g : ℝ → ℝ := fun τ ↦ Real.exp (μ * τ) * (E τ - K)
  have hg_deriv : ∀ τ : ℝ,
      HasDerivAt g (Real.exp (μ * τ) * (μ * (E τ - K) + E' τ)) τ := fun τ ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (μ * s)) (Real.exp (μ * τ) * μ) τ := by
      simpa [mul_one] using ((hasDerivAt_id τ).const_mul μ).exp
    convert hexp.mul ((hderiv τ).sub_const K) using 1; ring
  have hg_diff : Differentiable ℝ g := fun τ ↦ (hg_deriv τ).differentiableAt
  have hAnti : AntitoneOn g (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn fun τ hτ ↦ by
        rw [(hg_deriv τ).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
          (by linarith [hineq τ (interior_subset hτ)])
  have hgt : g t ≤ E 0 := by
    have hle := hAnti (mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at hle; rw [mul_zero, Real.exp_zero, one_mul] at hle; linarith
  have hmul := mul_le_mul_of_nonneg_left hgt (Real.exp_nonneg (-μ * t))
  have hcancel : Real.exp (-μ * t) * g t = E t - K := by
    dsimp [g]; rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  linarith

private lemma relaxation_pde_regularity_mixed_le_one {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) (s : ℕ) :
    let δ₀ := dampingConst hr_pos ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.1
      h.posDef_neg_mul
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {U : ℝ → Field[n]}, IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U →
      ∀ {r₁ r₂ : ℕ}, r₁ + r₂ ≤ s →
      ∀ {t : ℝ}, 2 * δ₀⁻¹ * (s : ℝ) * ε * Real.log (1 / ε) ≤ t →
        periodicL2Norm (mixedSpaceTimeDeriv r₁ r₂ U t) ^ 2 ≤
          C * periodicSobolevNorm s (U 0) ^ 2 := by
  intro δ₀
  have h_iff := (isCanonicalRelaxation_iff _ _ _ _ _ _).mp h
  have hA₀₁ := h_iff.2.1; have hA₀₂ := h_iff.2.2.1; have hA₀ := h.posDef_blockDiag
  have hδ₀_pos : 0 < δ₀ := dampingConst_pos hr_pos hA₀₂ h.posDef_neg_mul
  set A₀ := blockDiagMatrix hr_le A₀₁ A₀₂; set Q := lowerRightBlock hr_le S_hat
  set normA := ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖
  set normQ := ‖(Matrix.toEuclideanLin Q).toContinuousLinearMap‖
  induction s with
  | zero =>
    obtain ⟨C₀, hC₀_pos, hHs₀⟩ := relaxation_pde_regularity_hs h 0
    refine ⟨C₀, hC₀_pos, fun {ε} hε _ {U} hU {r₁ r₂} hr {t} ht ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ : r₁ = 0 ∧ r₂ = 0 := ⟨by omega, by omega⟩
    simpa using hHs₀ hε hU (by simpa using ht)
  | succ s ih =>
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le hr_pos hr_le)
    obtain ⟨Cs, hCs_pos, hIH⟩ := ih
    obtain ⟨C_hs, hChs_pos, hHs⟩ := relaxation_pde_regularity_hs h (s + 1)
    have hminA₀ := hA₀.minEigenvalue_pos
    have hmaxA₀ := hminA₀.trans_le hA₀.isHermitian.minEigenvalue_le_maxEigenvalue
    let maxEigA₀₁ : ℝ :=
      if hn_r : 0 < n - r then
        have : Nonempty (Fin (n - r)) := Fin.pos_iff_nonempty.mp hn_r
        hA₀₁.isHermitian.maxEigenvalue
      else 0
    have hmaxEigA₀₁_nn : 0 ≤ maxEigA₀₁ := by
      dsimp [maxEigA₀₁]
      split_ifs with hn_r
      · have : Nonempty (Fin (n - r)) := Fin.pos_iff_nonempty.mp hn_r
        exact (hA₀₁.minEigenvalue_pos.trans_le hA₀₁.isHermitian.minEigenvalue_le_maxEigenvalue).le
      · exact le_rfl
    let cV : ℝ := maxEigA₀₁ * normA ^ 2 * C_hs
    let cE₀ : ℝ := hA₀.isHermitian.maxEigenvalue * (2 * normA ^ 2 + 2 * normQ ^ 2)
    let cStep : ℝ := (cV + 2 * cE₀) / hA₀.isHermitian.minEigenvalue
    let C_next : ℝ := max C_hs (Cs * ((s + 1 : ℝ) * cStep) + 1)
    refine ⟨C_next, lt_of_lt_of_le hChs_pos (le_max_left _ _),
      fun {ε} hε hε1 {U} hU {r₁ r₂} hr {t} ht ↦ ?_⟩
    have hlog_nonneg : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε hε1)
    cases r₁ with
    | zero =>
      rw [mixedSpaceTimeDeriv_zero_left]
      have hiter := sq_le_sq₀ (periodicL2Norm_nonneg _) (periodicSobolevNorm_nonneg _ _) |>.mpr
        (periodicL2Norm_iteratedDeriv_le_periodicSobolevNorm (show r₂ ≤ s + 1 by omega) (U t))
      exact hiter.trans ((hHs hε hU (le_trans (by positivity) ht)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    | succ r₁ =>
      let t₀ : ℝ := 2 * δ₀⁻¹ * ε * Real.log (1 / ε)
      have ht₀_nonneg : 0 ≤ t₀ := by positivity
      have hexp_t₀ : Real.exp (-(δ₀ / ε) * t₀) = ε ^ 2 := by
        have harg : -(δ₀ / ε) * t₀ = (2 : ℕ) * Real.log ε := by
          dsimp [t₀]; rw [one_div, Real.log_inv]
          field_simp [hδ₀_pos.ne', hε.ne']
        rw [harg, Real.exp_nat_mul, Real.exp_log hε]
      have hU_cd := ((isRelaxationPdeSol_iff _ _ _ _).mp hU).1
      have hm_bound : ∀ m : ℕ, m ≤ s →
          periodicL2Norm (iteratedDeriv m (timeDeriv U t₀)) ^ 2 ≤
            cStep * periodicSobolevNorm (s + 1) (U 0) ^ 2 := fun m hm ↦ by
        let Um : ℝ → Field[n] := mixedSpaceTimeDeriv 0 m U
        have hUm_sol : IsRelaxationPdeSol A Q ε Um := hU.mixedSpaceTimeDeriv 0 m
        let Y : ℝ → Field[n] := mixedSpaceTimeDeriv 1 m U
        have hY_dt : Y = timeDeriv Um := (timeDeriv_mixedSpaceTimeDeriv_eq hU_cd 0 m).symm
        have hY_eq (τ : ℝ) : Y τ = iteratedDeriv m (timeDeriv U τ) := by
          dsimp [Y]; rw [mixedSpaceTimeDeriv_succ_left, mixedSpaceTimeDeriv_zero_left]
        have hY_sol : IsRelaxationPdeSol A Q ε Y := hU.mixedSpaceTimeDeriv 1 m
        let EY : ℝ → ℝ := fun τ ↦ periodicWeightedNormSq A₀ (Y τ)
        let KV : ℝ := cV * periodicSobolevNorm (s + 1) (U 0) ^ 2
        have hKV_nonneg : 0 ≤ KV := by dsimp [KV, cV]; positivity
        have hVY_le : ∀ τ : ℝ, 0 ≤ τ →
            periodicWeightedNormSq A₀₁ (fun x ↦ equilPart hr_le (Y τ x)) ≤ KV := fun τ hτ ↦ by
          have hpde_m := ((isRelaxationPdeSol_iff _ _ _ _).mp hUm_sol).2.2 τ
          have hdx_m : deriv (Um τ) = iteratedDeriv (m + 1) (U τ) := by
            dsimp [Um]
            rw [← mixedSpaceTimeDeriv_succ_right, mixedSpaceTimeDeriv_zero_left]
          have heq_V : (fun x ↦ equilPart hr_le (Y τ x)) =
              -(fun x ↦ equilPart hr_le
                (Matrix.toEuclideanLin A (iteratedDeriv (m + 1) (U τ) x))) := by
            funext x; rw [hY_dt]
            have hv := congrArg (equilPart hr_le) (hpde_m x)
            rw [map_add, map_smul, equilPart_toEuclideanLin_lowerRightBlock,
              smul_zero, hdx_m] at hv
            exact eq_neg_of_add_eq_zero_left hv
          have hps_um1 := (hU.isPeriodicSmooth τ).iteratedDeriv (m + 1)
          have hL2_V : periodicL2Norm (fun x ↦ equilPart hr_le (Y τ x)) ^ 2 ≤
              normA ^ 2 * periodicSobolevNorm (s + 1) (U τ) ^ 2 := by
            rw [heq_V, periodicL2Norm_neg]
            have hsob := sq_le_sq₀ (periodicL2Norm_nonneg _)
              (periodicSobolevNorm_nonneg _ _) |>.mpr
              (periodicL2Norm_iteratedDeriv_le_periodicSobolevNorm
                (show m + 1 ≤ s + 1 by omega) (U τ))
            exact ((periodicL2Norm_equilPart_sq_le hr_le
              (hps_um1.toEuclideanLin A).continuous).trans
              (periodicL2Norm_toEuclideanLin_sq_le A hps_um1.continuous)).trans
              (mul_le_mul_of_nonneg_left hsob (sq_nonneg normA))
          by_cases hn_r : 0 < n - r
          · have : Nonempty (Fin (n - r)) := Fin.pos_iff_nonempty.mp hn_r
            have hray := periodicWeightedNormSq_le_maxEigenvalue_mul hA₀₁
              ((hY_sol.isPeriodicSmooth τ).equilPart hr_le).continuous
            have hmax₁_nn :=
              (hA₀₁.minEigenvalue_pos.trans_le hA₀₁.isHermitian.minEigenvalue_le_maxEigenvalue).le
            have hmax_eq : hA₀₁.isHermitian.maxEigenvalue = maxEigA₀₁ := by
              dsimp [maxEigA₀₁]; rw [dite_eq_left_of_eq_true (eq_true hn_r)]
            calc
              periodicWeightedNormSq A₀₁ (fun x ↦ equilPart hr_le (Y τ x))
                  ≤ hA₀₁.isHermitian.maxEigenvalue *
                      (normA ^ 2 * periodicSobolevNorm (s + 1) (U τ) ^ 2) :=
                    hray.trans (mul_le_mul_of_nonneg_left hL2_V hmax₁_nn)
              _ ≤ hA₀₁.isHermitian.maxEigenvalue *
                    (normA ^ 2 * (C_hs * periodicSobolevNorm (s + 1) (U 0) ^ 2)) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left (hHs hε hU hτ) (sq_nonneg normA)) hmax₁_nn
              _ = KV := by dsimp [KV, cV]; rw [hmax_eq]; ring
          · have hzero : (fun x ↦ equilPart hr_le (Y τ x)) = 0 := by
              funext x; ext i; have hi := i.isLt; exact False.elim (by omega)
            rw [hzero, periodicWeightedNormSq_def, periodicWeightedInner_def]
            simp [hKV_nonneg]
        have hEY_ineq : ∀ τ : ℝ, 0 ≤ τ →
            (2 / ε) * periodicWeightedInner (A₀₂ * S_hat)
              (fun x ↦ stiffPart hr_le (Y τ x)) (fun x ↦ stiffPart hr_le (Y τ x)) ≤
              -(δ₀ / ε) * EY τ + (δ₀ / ε) * KV := fun τ hτ ↦ by
          have hps_Y := hY_sol.isPeriodicSmooth τ
          have hdamp : periodicWeightedInner (A₀₂ * S_hat)
              (fun x ↦ stiffPart hr_le (Y τ x)) (fun x ↦ stiffPart hr_le (Y τ x)) ≤
              -(δ₀ / 2) * periodicWeightedNormSq A₀₂ (fun x ↦ stiffPart hr_le (Y τ x)) := by
            rw [periodicWeightedInner_def, periodicWeightedNormSq_def, periodicWeightedInner_def]
            have hc1 : Continuous (fun x ↦ Matrix.weightedInner (A₀₂ * S_hat)
                (stiffPart hr_le (Y τ x)) (stiffPart hr_le (Y τ x))) := by
              simp only [Matrix.weightedInner_def]
              exact (hps_Y.stiffPart hr_le).continuous.inner
                (((hps_Y.stiffPart hr_le).toEuclideanLin (A₀₂ * S_hat)).continuous)
            have hc2 : Continuous (fun x ↦ -(δ₀ / 2) *
                Matrix.weightedInner A₀₂ (stiffPart hr_le (Y τ x)) (stiffPart hr_le (Y τ x))) := by
              simp only [Matrix.weightedInner_def]
              exact continuous_const.mul ((hps_Y.stiffPart hr_le).continuous.inner
                (((hps_Y.stiffPart hr_le).toEuclideanLin A₀₂).continuous))
            have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le
              (hc1.intervalIntegrable (μ := volume) _ _)
              (hc2.intervalIntegrable (μ := volume) _ _) fun x _ ↦ by
                have hpt := dampingConst_div_two_mul_inner_le hr_pos hA₀₂ h.posDef_neg_mul
                  (stiffPart hr_le (Y τ x))
                rw [Matrix.weightedInner_def, Matrix.weightedInner_def]
                linarith [show inner ℝ (stiffPart hr_le (Y τ x))
                    (Matrix.toEuclideanLin (-(A₀₂ * S_hat)) (stiffPart hr_le (Y τ x))) =
                  -inner ℝ (stiffPart hr_le (Y τ x))
                    (Matrix.toEuclideanLin (A₀₂ * S_hat) (stiffPart hr_le (Y τ x))) by simp]
            have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.two_pi_pos.le)
            rw [intervalIntegral.integral_const_mul] at hmul; linarith
          have hsplit : EY τ =
              periodicWeightedNormSq A₀₁ (fun x ↦ equilPart hr_le (Y τ x)) +
                periodicWeightedNormSq A₀₂ (fun x ↦ stiffPart hr_le (Y τ x)) := by
            dsimp [EY]; rw [periodicWeightedNormSq_def, periodicWeightedNormSq_def,
              periodicWeightedNormSq_def]
            exact periodicWeightedInner_blockDiagMatrix hr_le A₀₁ A₀₂
              hps_Y.continuous hps_Y.continuous
          calc
            (2 / ε) * periodicWeightedInner (A₀₂ * S_hat)
                (fun x ↦ stiffPart hr_le (Y τ x)) (fun x ↦ stiffPart hr_le (Y τ x))
                ≤ (2 / ε) * (-(δ₀ / 2) *
                    periodicWeightedNormSq A₀₂ (fun x ↦ stiffPart hr_le (Y τ x))) :=
                  mul_le_mul_of_nonneg_left hdamp (by positivity)
            _ = -(δ₀ / ε) * EY τ +
                  (δ₀ / ε) * periodicWeightedNormSq A₀₁ (fun x ↦ equilPart hr_le (Y τ x)) := by
                  rw [hsplit]; ring
            _ ≤ -(δ₀ / ε) * EY τ + (δ₀ / ε) * KV := by
                  have hδ_nn : 0 ≤ δ₀ / ε := by positivity
                  linarith [mul_le_mul_of_nonneg_left (hVY_le τ hτ) hδ_nn]
        have hEY0_le : EY 0 ≤
            cE₀ * (1 + 1 / ε ^ 2) * periodicSobolevNorm (s + 1) (U 0) ^ 2 := by
          have hdt_sq := periodicL2Norm_timeDeriv_sq_le hUm_sol 0
          have hdx_m0 : deriv (Um 0) = iteratedDeriv (m + 1) (U 0) := by
            dsimp [Um]; rw [← mixedSpaceTimeDeriv_succ_right, mixedSpaceTimeDeriv_zero_left]
          have hm0 : Um 0 = iteratedDeriv m (U 0) := mixedSpaceTimeDeriv_zero_left m U 0
          rw [← hY_dt, hdx_m0, hm0, _root_.one_div_pow] at hdt_sq
          have hs_m := sq_le_sq₀ (periodicL2Norm_nonneg _) (periodicSobolevNorm_nonneg _ _) |>.mpr
            (periodicL2Norm_iteratedDeriv_le_periodicSobolevNorm (show m ≤ s + 1 by omega) (U 0))
          have hs_m1 := sq_le_sq₀ (periodicL2Norm_nonneg _)
            (periodicSobolevNorm_nonneg _ _) |>.mpr
            (periodicL2Norm_iteratedDeriv_le_periodicSobolevNorm
              (show m + 1 ≤ s + 1 by omega) (U 0))
          have hY0_L2 : periodicL2Norm (Y 0) ^ 2 ≤
              (2 * normA ^ 2 + 2 * normQ ^ 2) * (1 + 1 / ε ^ 2) *
                periodicSobolevNorm (s + 1) (U 0) ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hs_m (show 0 ≤ 2 * (1 / ε ^ 2) * normQ ^ 2 by
              positivity)
            have h2 := mul_le_mul_of_nonneg_left hs_m1 (show 0 ≤ 2 * normA ^ 2 by positivity)
            have hextra : 0 ≤
              2 * normA ^ 2 * (1 / ε ^ 2) * periodicSobolevNorm (s + 1) (U 0) ^ 2 +
                2 * normQ ^ 2 * periodicSobolevNorm (s + 1) (U 0) ^ 2 := by positivity
            linarith
          calc
            EY 0 ≤ hA₀.isHermitian.maxEigenvalue * periodicL2Norm (Y 0) ^ 2 :=
              periodicWeightedNormSq_le_maxEigenvalue_mul hA₀
                (hY_sol.isPeriodicSmooth 0).continuous
            _ ≤ hA₀.isHermitian.maxEigenvalue * ((2 * normA ^ 2 + 2 * normQ ^ 2) * (1 + 1 / ε ^ 2) *
                  periodicSobolevNorm (s + 1) (U 0) ^ 2) :=
                mul_le_mul_of_nonneg_left hY0_L2 hmaxA₀.le
            _ = cE₀ * (1 + 1 / ε ^ 2) * periodicSobolevNorm (s + 1) (U 0) ^ 2 := by
                dsimp [cE₀]; ring
        have hgron := gronwall_const_source hKV_nonneg
          (hasDerivAt_periodicWeightedNormSq h hY_sol) hEY_ineq ht₀_nonneg
        rw [hexp_t₀] at hgron
        have hprod_eps : ε ^ 2 * (1 + 1 / ε ^ 2) ≤ 2 := by
          have h1 : ε ^ 2 * (1 + 1 / ε ^ 2) = ε ^ 2 + 1 := by field_simp [hε.ne']
          nlinarith
        have hEY_t0 : EY t₀ ≤ (cV + 2 * cE₀) * periodicSobolevNorm (s + 1) (U 0) ^ 2 := by
          have hcE₀_nn : 0 ≤ cE₀ := by dsimp [cE₀]; positivity
          have hmul0 : ε ^ 2 * EY 0 ≤ 2 * cE₀ * periodicSobolevNorm (s + 1) (U 0) ^ 2 :=
            calc
              ε ^ 2 * EY 0 ≤ ε ^ 2 *
                  (cE₀ * (1 + 1 / ε ^ 2) * periodicSobolevNorm (s + 1) (U 0) ^ 2) :=
                  mul_le_mul_of_nonneg_left hEY0_le (sq_nonneg ε)
              _ = cE₀ * (ε ^ 2 * (1 + 1 / ε ^ 2)) *
                  periodicSobolevNorm (s + 1) (U 0) ^ 2 := by ring
              _ ≤ cE₀ * 2 * periodicSobolevNorm (s + 1) (U 0) ^ 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_eps hcE₀_nn)
                    (sq_nonneg _)
              _ = 2 * cE₀ * periodicSobolevNorm (s + 1) (U 0) ^ 2 := by ring
          dsimp [KV] at hgron; linarith
        have hlow := minEigenvalue_mul_periodicL2Norm_sq_le hA₀
          (hY_sol.isPeriodicSmooth t₀).continuous
        dsimp [EY] at hEY_t0; rw [hY_eq t₀] at hlow hEY_t0
        rw [show cStep * periodicSobolevNorm (s + 1) (U 0) ^ 2 =
          ((cV + 2 * cE₀) * periodicSobolevNorm (s + 1) (U 0) ^ 2) /
            hA₀.isHermitian.minEigenvalue by
            dsimp [cStep]; ring,
          le_div_iff₀ hminA₀, mul_comm _ hA₀.isHermitian.minEigenvalue]
        exact hlow.trans hEY_t0
      have hsob_dt : periodicSobolevNorm s (timeDeriv U t₀) ^ 2 ≤
          ((s + 1 : ℝ) * cStep) * periodicSobolevNorm (s + 1) (U 0) ^ 2 := by
        rw [periodicSobolevNorm_sq]
        exact (Finset.sum_le_sum fun j hj ↦
          hm_bound j (by rw [Finset.mem_range] at hj; omega)).trans (by simp [mul_assoc])
      let tildeU : ℝ → Field[n] := fun τ x ↦ timeDeriv U (τ + t₀) x
      have ht_sub : 2 * δ₀⁻¹ * (s : ℝ) * ε * Real.log (1 / ε) ≤ t - t₀ := by
        rw [Nat.cast_succ] at ht; dsimp [t₀]; linarith
      have hih_app := hIH hε hε1 (hU.timeDeriv.time_shift t₀) (show r₁ + r₂ ≤ s by omega) ht_sub
      have hshift_eq : mixedSpaceTimeDeriv r₁ r₂ tildeU (t - t₀) =
          mixedSpaceTimeDeriv (r₁ + 1) r₂ U t := by
        dsimp [tildeU]; rw [mixedSpaceTimeDeriv_time_shift, sub_add_cancel,
          mixedSpaceTimeDeriv_succ_left]
      rw [hshift_eq] at hih_app
      simp only [zero_add] at hih_app
      have hcoef_le : Cs * ((s + 1 : ℝ) * cStep) ≤ C_next :=
        (by linarith : Cs * ((s + 1 : ℝ) * cStep) ≤ Cs * ((s + 1 : ℝ) * cStep) + 1).trans
          (le_max_right _ _)
      calc
        periodicL2Norm (mixedSpaceTimeDeriv (r₁ + 1) r₂ U t) ^ 2
            ≤ Cs * periodicSobolevNorm s (timeDeriv U t₀) ^ 2 := hih_app
        _ ≤ (Cs * ((s + 1 : ℝ) * cStep)) * periodicSobolevNorm (s + 1) (U 0) ^ 2 := by
            simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsob_dt hCs_pos.le
        _ ≤ C_next * periodicSobolevNorm (s + 1) (U 0) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)

private lemma periodicL2Norm_mixedSpaceTimeDeriv_sq_le_of_one_lt {n : ℕ}
    (A Q : Matrix (Fin n) (Fin n) ℝ) (r₁ : ℕ) :
    ∃ B > 0, ∀ {ε : ℝ}, 1 < ε →
      ∀ {U : ℝ → Field[n]}, IsRelaxationPdeSol A Q ε U →
      ∀ (r₂ : ℕ) (t : ℝ),
        periodicL2Norm (mixedSpaceTimeDeriv r₁ r₂ U t) ^ 2 ≤
          B * periodicSobolevNorm (r₁ + r₂) (U t) ^ 2 := by
  set normA := ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖
  set normQ := ‖(Matrix.toEuclideanLin Q).toContinuousLinearMap‖
  induction r₁ with
  | zero =>
    refine ⟨1, zero_lt_one, fun {ε} _ {U} _ r₂ t ↦ ?_⟩
    rw [mixedSpaceTimeDeriv_zero_left, zero_add, one_mul]
    exact sq_le_sq₀ (periodicL2Norm_nonneg _) (periodicSobolevNorm_nonneg _ _) |>.mpr
      (periodicL2Norm_iteratedDeriv_le_periodicSobolevNorm le_rfl (U t))
  | succ r₁ ih =>
    obtain ⟨B, hB_pos, hB⟩ := ih
    let B' : ℝ := (2 * normA ^ 2 + 2 * normQ ^ 2 + 1) * B
    refine ⟨B', by positivity, fun {ε} hε1 {U} hU r₂ t ↦ ?_⟩
    have hε_pos : 0 < ε := zero_lt_one.trans hε1
    let Z : ℝ → Field[n] := mixedSpaceTimeDeriv r₁ r₂ U
    have hU_cd := ((isRelaxationPdeSol_iff _ _ _ _).mp hU).1
    have hdt_sq := periodicL2Norm_timeDeriv_sq_le (hU.mixedSpaceTimeDeriv r₁ r₂) t
    rw [congrFun (timeDeriv_mixedSpaceTimeDeriv_eq hU_cd r₁ r₂) t,
      ← mixedSpaceTimeDeriv_succ_right] at hdt_sq
    have hinv_le : (1 / ε) ^ 2 ≤ 1 := by
      have hlt : 1 / ε ≤ 1 := (div_le_one hε_pos).mpr hε1.le
      nlinarith [div_nonneg zero_le_one hε_pos.le]
    have hmono := sq_le_sq₀ (periodicSobolevNorm_nonneg _ _) (periodicSobolevNorm_nonneg _ _)
      |>.mpr (periodicSobolevNorm_mono (show r₁ + r₂ ≤ r₁ + 1 + r₂ by omega) (U t))
    have hZ_b := (hB hε1 hU r₂ t).trans (mul_le_mul_of_nonneg_left hmono hB_pos.le)
    have hZ_dx : periodicL2Norm (mixedSpaceTimeDeriv r₁ (r₂ + 1) U t) ^ 2 ≤
        B * periodicSobolevNorm (r₁ + 1 + r₂) (U t) ^ 2 := by
      simpa [show r₁ + (r₂ + 1) = r₁ + 1 + r₂ by omega] using hB hε1 hU (r₂ + 1) t
    have h1 : 2 * (1 / ε) ^ 2 * normQ ^ 2 * periodicL2Norm (Z t) ^ 2 ≤
        2 * normQ ^ 2 * (B * periodicSobolevNorm (r₁ + 1 + r₂) (U t) ^ 2) :=
      calc
        2 * (1 / ε) ^ 2 * normQ ^ 2 * periodicL2Norm (Z t) ^ 2
            = (1 / ε) ^ 2 * (2 * normQ ^ 2 * periodicL2Norm (Z t) ^ 2) := by ring
        _ ≤ 1 * (2 * normQ ^ 2 * (B * periodicSobolevNorm (r₁ + 1 + r₂) (U t) ^ 2)) :=
            mul_le_mul hinv_le (mul_le_mul_of_nonneg_left hZ_b (by positivity))
              (by positivity) zero_le_one
        _ = 2 * normQ ^ 2 * (B * periodicSobolevNorm (r₁ + 1 + r₂) (U t) ^ 2) := one_mul _
    have h2 := mul_le_mul_of_nonneg_left hZ_dx (show 0 ≤ 2 * normA ^ 2 by positivity)
    have hextra : 0 ≤ B * periodicSobolevNorm (r₁ + 1 + r₂) (U t) ^ 2 := by positivity
    dsimp [B']; linarith

/-- Uniform-in-$\varepsilon$ mixed space-time derivative estimate: for every $s \ge 0$, there
exists $C > 0$ independent of $\varepsilon$ such that for all $\varepsilon > 0$, all
$r_1 + r_2 \le s$, and all $t \ge \max(0, 2 \delta_0^{-1} s \varepsilon \log(1 / \varepsilon))$,
$\|\partial_t^{r_1} \partial_x^{r_2} U(\cdot, t)\|^2 \le C \|U(\cdot, 0)\|_{H^s}^2$. -/
theorem relaxation_pde_regularity_mixed {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) (s : ℕ) :
    let δ₀ := dampingConst hr_pos ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.1
      h.posDef_neg_mul
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε →
      ∀ {U : ℝ → Field[n]}, IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U →
      ∀ {r₁ r₂ : ℕ}, r₁ + r₂ ≤ s →
      ∀ {t : ℝ}, 0 ≤ t → 2 * δ₀⁻¹ * (s : ℝ) * ε * Real.log (1 / ε) ≤ t →
        periodicL2Norm (mixedSpaceTimeDeriv r₁ r₂ U t) ^ 2 ≤
          C * periodicSobolevNorm s (U 0) ^ 2 := by
  intro δ₀
  obtain ⟨C_small, hCs_pos, hSmall⟩ := relaxation_pde_regularity_mixed_le_one h s
  obtain ⟨C_hs, _, hHs⟩ := relaxation_pde_regularity_hs h s
  let B_fn : ℕ → ℝ := fun k ↦ Classical.choose
    (periodicL2Norm_mixedSpaceTimeDeriv_sq_le_of_one_lt A (lowerRightBlock hr_le S_hat) k)
  have hB_spec (k : ℕ) := Classical.choose_spec
    (periodicL2Norm_mixedSpaceTimeDeriv_sq_le_of_one_lt A (lowerRightBlock hr_le S_hat) k)
  let B_sum : ℝ := ∑ k ∈ Finset.range (s + 1), B_fn k
  let C_total : ℝ := max C_small (B_sum * C_hs)
  refine ⟨C_total, lt_of_lt_of_le hCs_pos (le_max_left _ _),
    fun {ε} hε {U} hU {r₁ r₂} hr {t} ht0 ht_layer ↦ ?_⟩
  by_cases hε1 : ε ≤ 1
  · exact (hSmall hε hε1 hU hr ht_layer).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hBk := (hB_spec r₁).2 (lt_of_not_ge hε1) hU r₂ t
    have hBk_le_sum : B_fn r₁ ≤ B_sum :=
      Finset.single_le_sum (fun k _ ↦ (hB_spec k).1.le) (Finset.mem_range.mpr (by omega))
    have hmono := sq_le_sq₀ (periodicSobolevNorm_nonneg _ _) (periodicSobolevNorm_nonneg _ _)
      |>.mpr (periodicSobolevNorm_mono hr (U t))
    have hBsum_nn : 0 ≤ B_sum := Finset.sum_nonneg fun k _ ↦ (hB_spec k).1.le
    calc
      periodicL2Norm (mixedSpaceTimeDeriv r₁ r₂ U t) ^ 2
          ≤ B_sum * periodicSobolevNorm s (U t) ^ 2 :=
            hBk.trans (mul_le_mul hBk_le_sum hmono (sq_nonneg _) hBsum_nn)
      _ ≤ (B_sum * C_hs) * periodicSobolevNorm s (U 0) ^ 2 := by
            simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hHs hε hU ht0) hBsum_nn
      _ ≤ C_total * periodicSobolevNorm s (U 0) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Uniform-in-$\varepsilon$ stiff-component regularity estimate: for every $s \ge 0$, there
exists $C > 0$ independent of $\varepsilon$ such that for all $\varepsilon > 0$, all
$r_1 + r_2 + 1 \le s$, and all
$t \ge \max(0, 2 \delta_0^{-1} s \varepsilon \log(1 / \varepsilon))$,
$\|\partial_t^{r_1} \partial_x^{r_2} W(\cdot, t)\|^2 \le
  C \varepsilon^2 \|U(\cdot, 0)\|_{H^s}^2$. -/
theorem relaxation_pde_regularity_stiff {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) (s : ℕ) :
    let δ₀ := dampingConst hr_pos ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.1
      h.posDef_neg_mul
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε →
      ∀ {U : ℝ → Field[n]}, IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U →
      ∀ {r₁ r₂ : ℕ}, r₁ + r₂ + 1 ≤ s →
      ∀ {t : ℝ}, 0 ≤ t → 2 * δ₀⁻¹ * (s : ℝ) * ε * Real.log (1 / ε) ≤ t →
        periodicL2Norm (fun x ↦ stiffPart hr_le (mixedSpaceTimeDeriv r₁ r₂ U t x)) ^ 2 ≤
          C * ε ^ 2 * periodicSobolevNorm s (U 0) ^ 2 := by
  intro δ₀
  have hS := ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).1
  obtain ⟨CU, hCU_pos, hMix⟩ := relaxation_pde_regularity_mixed h s
  set normSinv := ‖(Matrix.toEuclideanLin S_hat⁻¹).toContinuousLinearMap‖
  set normA := ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖
  let CW : ℝ := 2 * normSinv ^ 2 * (1 + normA ^ 2) * CU + 1
  refine ⟨CW, by positivity, fun {ε} hε {U} hU {r₁ r₂} hr {t} ht0 ht_layer ↦ ?_⟩
  let Z : ℝ → Field[n] := mixedSpaceTimeDeriv r₁ r₂ U
  have hZ_sol := hU.mixedSpaceTimeDeriv r₁ r₂
  have hU_cd := ((isRelaxationPdeSol_iff _ _ _ _).mp hU).1
  have hinv := periodicL2Norm_stiffPart_sq_le_of_isRelaxationPdeSol hr_le hS hε.ne' hZ_sol t
  have hdt_le : periodicL2Norm (fun x ↦ stiffPart hr_le (timeDeriv Z t x)) ^ 2 ≤
      CU * periodicSobolevNorm s (U 0) ^ 2 := by
    have hproj := periodicL2Norm_stiffPart_sq_le hr_le
      (hZ_sol.timeDeriv.isPeriodicSmooth t).continuous
    have hm := hMix hε hU (r₁ := r₁ + 1) (r₂ := r₂) (by omega) ht0 ht_layer
    rw [← congrFun (timeDeriv_mixedSpaceTimeDeriv_eq hU_cd r₁ r₂) t] at hm
    exact hproj.trans hm
  have hdx_le : periodicL2Norm (deriv (Z t)) ^ 2 ≤ CU * periodicSobolevNorm s (U 0) ^ 2 := by
    rw [← mixedSpaceTimeDeriv_succ_right]
    exact hMix hε hU (r₁ := r₁) (r₂ := r₂ + 1) (by omega) ht0 ht_layer
  calc
    periodicL2Norm (fun x ↦ stiffPart hr_le (Z t x)) ^ 2
        ≤ 2 * normSinv ^ 2 * ε ^ 2 * (CU * periodicSobolevNorm s (U 0) ^ 2 +
            normA ^ 2 * (CU * periodicSobolevNorm s (U 0) ^ 2)) :=
          hinv.trans (by gcongr)
    _ = (2 * normSinv ^ 2 * (1 + normA ^ 2) * CU) * ε ^ 2 *
          periodicSobolevNorm s (U 0) ^ 2 := by ring
    _ ≤ CW * ε ^ 2 * periodicSobolevNorm s (U 0) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp [CW]; linarith) (sq_nonneg ε)) (sq_nonneg _)

/-- Combined uniform-in-$\varepsilon$ regularity theorem packaging the spatial Sobolev bound,
mixed space-time derivative bound, and $O(\varepsilon^2)$ stiff-component bound under a single
constant $C > 0$. -/
theorem relaxation_pde_uniform_regularity {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) (s : ℕ) :
    let δ₀ := dampingConst hr_pos ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.1
      h.posDef_neg_mul
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε →
      ∀ {U : ℝ → Field[n]}, IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U →
        (∀ {t : ℝ}, 0 ≤ t →
          periodicSobolevNorm s (U t) ^ 2 ≤ C * periodicSobolevNorm s (U 0) ^ 2) ∧
        (∀ {r₁ r₂ : ℕ}, r₁ + r₂ ≤ s →
          ∀ {t : ℝ}, 0 ≤ t → 2 * δ₀⁻¹ * (s : ℝ) * ε * Real.log (1 / ε) ≤ t →
            periodicL2Norm (mixedSpaceTimeDeriv r₁ r₂ U t) ^ 2 ≤
              C * periodicSobolevNorm s (U 0) ^ 2) ∧
        (∀ {r₁ r₂ : ℕ}, r₁ + r₂ + 1 ≤ s →
          ∀ {t : ℝ}, 0 ≤ t → 2 * δ₀⁻¹ * (s : ℝ) * ε * Real.log (1 / ε) ≤ t →
            periodicL2Norm (fun x ↦ stiffPart hr_le (mixedSpaceTimeDeriv r₁ r₂ U t x)) ^ 2 ≤
              C * ε ^ 2 * periodicSobolevNorm s (U 0) ^ 2) := by
  intro δ₀
  obtain ⟨C₁, hC₁_pos, h1⟩ := relaxation_pde_regularity_hs h s
  obtain ⟨C₂, _, h2⟩ := relaxation_pde_regularity_mixed h s
  obtain ⟨C₃, _, h3⟩ := relaxation_pde_regularity_stiff h s
  let C : ℝ := max C₁ (max C₂ C₃)
  refine ⟨C, lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun {ε} hε {U} hU ↦ ⟨?_, ?_, ?_⟩⟩
  · intro t ht
    exact (h1 hε hU ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · intro r₁ r₂ hr t ht0 ht_l
    exact (h2 hε hU hr ht0 ht_l).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _))
  · intro r₁ r₂ hr t ht0 ht_l
    exact (h3 hε hU hr ht0 ht_l).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg ε))
      (sq_nonneg _))

end UniformRegularity

end Papers.arxiv_2310_05342
