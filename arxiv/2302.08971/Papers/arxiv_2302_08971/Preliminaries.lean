module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simon-Christian Klein and Thomas Sonar, "Entropy-aware non-oscillatory high-order finite volume
methods using the Dafermos entropy rate criterion", arXiv:2302.08971 (v1),
https://arxiv.org/abs/2302.08971. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.08971/README.md. -/

public import PaperLib.NumericalAnalysis.OptimalRecovery.ChebyshevCenter
public import PaperLib.NumericalAnalysis.OptimalRecovery.InformationRadius
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Preliminaries: Conservation Laws, Finite-Volume Reconstruction, and Entropy Rate

This module formalizes Section 2 (`2_prelim.tex`) of Klein and Sonar (`arXiv:2302.08971v1`):

1. **Hyperbolic conservation laws and entropy pairs (`2_prelim.tex` §2.1)**:
   - `IsHyperbolicConservationLawSol`, `IsStrictlyHyperbolic`, `IsEntropyPair`,
     `SatisfiesWeakEntropyIneq`, the smooth entropy equality `smooth_entropy_equality`,
     the scalar viscous entropy dissipation inequality `viscous_entropy_inequality_scalar`,
     a concrete scalar Burgers' instantiation (`burgersVecFlux`, `burgersVecEntropy`,
     `burgersVecEntropyFlux`), and a nonconstant global $C^1$ linear advection witness
     (`linearAdvection_conservationLaw_witness`).
2. **Finite-volume discretization (`2_prelim.tex` §2.2)**:
   - Cell averages `fvCellAverage`, the integral conservation law `integral_conservation_law`,
     exact finite-volume update `fv_update_of_integral_conservation_law`, and the semi-discrete
     ODE limit `semi_discrete_fv_hasDerivAt`.
3. **Conservative polynomial reconstruction from cell averages (`2_prelim.tex` §2.3)**:
   - Constructive polynomial reconstruction `polyReconstruction` via primitive Lagrange
     interpolation `cumulativeMass`, proving `fvCellAverage_polyReconstruction`,
     `polyReconstruction_const`, uniqueness `polyReconstruction_unique`, and linearity
     (`polyReconstruction_add`, `polyReconstruction_smul`).
4. **Optimal recovery bridge and Dafermos entropy rate criterion (`2_prelim.tex` §2.4–2.5)**:
   - Finite-dimensional cell-average information operator `fvInfoOp`, connection to
     `NumericalAnalysis.OptimalRecovery` (`optimal_recovery_error_eq_infoRadius`,
     `optimal_recovery_error_eq_infoRadius_of_isOptimal`), total finite-volume entropy
     `totalFVEntropy`, its time derivative `hasDerivAt_totalFVEntropy`, interface isolation
     `totalFVEntropy_deriv_isolate_interface`, and the scalar Dafermos–Godunov equivalence
     `scalar_dafermos_godunov_min_iff` and `scalar_dafermos_godunov_max_iff`.

## Main declarations

- `Papers.«arxiv-2302.08971».IsHyperbolicConservationLawSol`
- `Papers.«arxiv-2302.08971».IsStrictlyHyperbolic`
- `Papers.«arxiv-2302.08971».IsEntropyPair`
- `Papers.«arxiv-2302.08971».smooth_entropy_equality`
- `Papers.«arxiv-2302.08971».SatisfiesWeakEntropyIneq`
- `Papers.«arxiv-2302.08971».satisfiesWeakEntropyIneq_of_smooth_entropy_equality`
- `Papers.«arxiv-2302.08971».viscous_entropy_inequality_scalar`
- `Papers.«arxiv-2302.08971».linearAdvection_conservationLaw_witness`
- `Papers.«arxiv-2302.08971».fvCellAverage`
- `Papers.«arxiv-2302.08971».integral_conservation_law`
- `Papers.«arxiv-2302.08971».fv_update_of_integral_conservation_law`
- `Papers.«arxiv-2302.08971».semi_discrete_fv_hasDerivAt`
- `Papers.«arxiv-2302.08971».cumulativeMass`
- `Papers.«arxiv-2302.08971».polyReconstruction`
- `Papers.«arxiv-2302.08971».fvCellAverage_polyReconstruction`
- `Papers.«arxiv-2302.08971».polyReconstruction_const`
- `Papers.«arxiv-2302.08971».polyReconstruction_unique`
- `Papers.«arxiv-2302.08971».polyReconstruction_add`
- `Papers.«arxiv-2302.08971».polyReconstruction_smul`
- `Papers.«arxiv-2302.08971».fvInfoOp`
- `Papers.«arxiv-2302.08971».optimal_recovery_error_eq_infoRadius`
- `Papers.«arxiv-2302.08971».optimal_recovery_error_eq_infoRadius_of_isOptimal`
- `Papers.«arxiv-2302.08971».totalFVEntropy`
- `Papers.«arxiv-2302.08971».hasDerivAt_totalFVEntropy`
- `Papers.«arxiv-2302.08971».totalFVEntropy_deriv_isolate_interface`
- `Papers.«arxiv-2302.08971».scalar_dafermos_godunov_min_iff`
- `Papers.«arxiv-2302.08971».scalar_dafermos_godunov_max_iff`

## Source correspondence

- `2_prelim.tex`:
  - `eq:HCL`, `eq:eieq`, §2.1: `IsHyperbolicConservationLawSol`, `IsStrictlyHyperbolic`,
    `IsEntropyPair`, `smooth_entropy_equality`, `SatisfiesWeakEntropyIneq`,
    `satisfiesWeakEntropyIneq_of_smooth_entropy_equality`, `viscous_entropy_inequality_scalar`,
    `burgersVec_isEntropyPair_and_strictlyHyperbolic`, `linearAdvection_conservationLaw_witness`.
  - `eq:ICL`, `eq:FVupdate`, §2.2: `fvCellAverage`, `integral_conservation_law`,
    `fv_update_of_integral_conservation_law`, `semi_discrete_fv_hasDerivAt`.
  - `\label{sec:fvmrecon}` (§2.3): `cumulativeMass`, `polyReconstruction`,
    `fvCellAverage_polyReconstruction`, `polyReconstruction_const`, `polyReconstruction_unique`,
    `polyReconstruction_add`, `polyReconstruction_smul`.
  - `\label{sec:optirecov}`, `\label{thm:optirad}` (§2.4): `fvInfoOp`,
    `l2EntropySublevel_isAdmissible`, `optimal_recovery_error_eq_infoRadius`,
    `optimal_recovery_error_eq_infoRadius_of_isOptimal`.
  - §2.5: `totalFVEntropy`, `hasDerivAt_totalFVEntropy`,
    `totalFVEntropy_deriv_isolate_interface`, `scalar_dafermos_godunov_min_iff`,
    `scalar_dafermos_godunov_max_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2302_08971

open scoped Polynomial InnerProductSpace

private lemma intervalIntegral_swap_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ × ℝ → E} (hg : Continuous g) {a b t₀ t₁ : ℝ}
    (hab : a ≤ b) (ht : t₀ ≤ t₁) :
    ∫ t in t₀..t₁, ∫ x in a..b, g (x, t) = ∫ x in a..b, ∫ t in t₀..t₁, g (x, t) := by
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le ht]
  have hint_prod : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ g (p.2, p.1))
      ((MeasureTheory.volume.restrict (Set.Ioc t₀ t₁)).prod
        (MeasureTheory.volume.restrict (Set.Ioc a b))) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ g (p.2, p.1)) :=
      hg.comp (continuous_snd.prodMk continuous_fst)
    have hcomp : IsCompact (Set.Icc t₀ t₁ ×ˢ Set.Icc a b) :=
      isCompact_Icc.prod isCompact_Icc
    have hint_on : MeasureTheory.IntegrableOn (fun p ↦ g (p.2, p.1))
        (Set.Icc t₀ t₁ ×ˢ Set.Icc a b)
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      hcont.continuousOn.integrableOn_compact hcomp
    have hsub : Set.Ioc t₀ t₁ ×ˢ Set.Ioc a b ⊆ Set.Icc t₀ t₁ ×ˢ Set.Icc a b :=
      Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    have hint_ioc : MeasureTheory.IntegrableOn (fun p ↦ g (p.2, p.1))
        (Set.Ioc t₀ t₁ ×ˢ Set.Ioc a b)
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      hint_on.mono_set hsub
    rwa [MeasureTheory.IntegrableOn, ← MeasureTheory.Measure.prod_restrict] at hint_ioc
  simpa only [Function.uncurry] using MeasureTheory.integral_integral_swap hint_prod

/-! ### 1. Hyperbolic Conservation Laws and Entropy Pairs -/

section ConservationLaws

variable {k : ℕ}

/-- A $C^1$ function `u : ℝ × ℝ → EuclideanSpace ℝ (Fin k)` is a classical solution to the
1D hyperbolic conservation law $\partial_t u + \partial_x f(u) = 0$. -/
def IsHyperbolicConservationLawSol (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (u : ℝ × ℝ → EuclideanSpace ℝ (Fin k)) : Prop :=
  ContDiff ℝ 1 u ∧
    ∀ x t : ℝ, fderiv ℝ (fun s ↦ u (x, s)) t 1 + fderiv ℝ (fun y ↦ f (u (y, t))) x 1 = 0

/-- Strict hyperbolicity of `f` at state `u`: the Jacobian `fderiv ℝ f u` admits `k` strictly
increasing real eigenvalues `ev 0 < ... < ev (k - 1)` with nonzero eigenvectors. -/
def IsStrictlyHyperbolic (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (u : EuclideanSpace ℝ (Fin k)) : Prop :=
  ∃ ev : Fin k → ℝ, StrictMono ev ∧
    ∀ i : Fin k, ∃ v : EuclideanSpace ℝ (Fin k), v ≠ 0 ∧ fderiv ℝ f u v = ev i • v

/-- An entropy–entropy flux pair `(U, F)` for `f`: `U` is convex and `C^1`, `F` is `C^1`, and
the compatibility relation `Df(u)ᵀ ∇U(u) = ∇F(u)` holds everywhere. -/
def IsEntropyPair (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (U F : EuclideanSpace ℝ (Fin k) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ U ∧ ContDiff ℝ 1 U ∧ ContDiff ℝ 1 F ∧
    ∀ u : EuclideanSpace ℝ (Fin k), (fderiv ℝ U u).comp (fderiv ℝ f u) = fderiv ℝ F u

private lemma hasDerivAt_comp_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin k) → E} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin k)}
    (hg : ContDiff ℝ 1 g) (hu : ContDiff ℝ 1 u) (x t : ℝ) :
    HasDerivAt (fun s ↦ g (u (x, s)))
      ((fderiv ℝ g (u (x, t))) (fderiv ℝ (fun s ↦ u (x, s)) t 1)) t := by
  have hu_t : DifferentiableAt ℝ (fun s ↦ u (x, s)) t :=
    (hu.differentiable one_ne_zero (x, t)).comp t
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hg_u : DifferentiableAt ℝ g (u (x, t)) := hg.differentiable one_ne_zero (u (x, t))
  exact (hg_u.hasFDerivAt.comp t hu_t.hasFDerivAt).hasDerivAt

private lemma hasDerivAt_comp_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin k) → E} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin k)}
    (hg : ContDiff ℝ 1 g) (hu : ContDiff ℝ 1 u) (x t : ℝ) :
    HasDerivAt (fun y ↦ g (u (y, t)))
      ((fderiv ℝ g (u (x, t))) (fderiv ℝ (fun y ↦ u (y, t)) x 1)) x := by
  have hu_x : DifferentiableAt ℝ (fun y ↦ u (y, t)) x :=
    (hu.differentiable one_ne_zero (x, t)).comp x
      (differentiableAt_id.prodMk (differentiableAt_const t))
  have hg_u : DifferentiableAt ℝ g (u (x, t)) := hg.differentiable one_ne_zero (u (x, t))
  exact (hg_u.hasFDerivAt.comp x hu_x.hasFDerivAt).hasDerivAt

/-- **Smooth entropy equality**: every $C^1$ solution `u` to a conservation law with `C^1` flux
`f` and entropy pair `(U, F)` satisfies $\partial_t (U \circ u) + \partial_x (F \circ u) = 0$. -/
theorem smooth_entropy_equality {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    {U F : EuclideanSpace ℝ (Fin k) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin k)}
    (hf : ContDiff ℝ 1 f) (hEF : IsEntropyPair f U F)
    (hsol : IsHyperbolicConservationLawSol f u) (x t : ℝ) :
    fderiv ℝ (fun s ↦ U (u (x, s))) t 1 + fderiv ℝ (fun y ↦ F (u (y, t))) x 1 = 0 := by
  rcases hEF with ⟨_, hU, hF, hcomp⟩
  rcases hsol with ⟨hu, hpde⟩
  have hUt : fderiv ℝ (fun s ↦ U (u (x, s))) t 1 =
      (fderiv ℝ U (u (x, t))) (fderiv ℝ (fun s ↦ u (x, s)) t 1) :=
    (hasDerivAt_comp_time hU hu x t).deriv
  have hFx : fderiv ℝ (fun y ↦ F (u (y, t))) x 1 =
      (fderiv ℝ F (u (x, t))) (fderiv ℝ (fun y ↦ u (y, t)) x 1) :=
    (hasDerivAt_comp_space hF hu x t).deriv
  have hfx : fderiv ℝ (fun y ↦ f (u (y, t))) x 1 =
      (fderiv ℝ f (u (x, t))) (fderiv ℝ (fun y ↦ u (y, t)) x 1) :=
    (hasDerivAt_comp_space hf hu x t).deriv
  rw [hUt, hFx, ← hcomp (u (x, t)), ContinuousLinearMap.comp_apply, ← hfx, ← map_add,
    hpde x t, map_zero]

/-- Weak (distributional) entropy inequality on every compact space-time box `[a, b] × [t₀, t₁]`:
for every nonnegative $C^1$ test function `φ` vanishing on the boundary of `[a, b] × [t₀, t₁]`,
$\int_{t_0}^{t_1} \int_a^b (U(u)\,\partial_t \varphi + F(u)\,\partial_x \varphi)\,
\mathrm{d}x\,\mathrm{d}t \ge 0$. -/
def SatisfiesWeakEntropyIneq (U F : EuclideanSpace ℝ (Fin k) → ℝ)
    (u : ℝ × ℝ → EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ (a b t₀ t₁ : ℝ), a ≤ b → t₀ ≤ t₁ → ∀ (φ : ℝ × ℝ → ℝ),
    ContDiff ℝ 1 φ →
    (∀ p, 0 ≤ φ p) →
    (∀ t, φ (a, t) = 0 ∧ φ (b, t) = 0) →
    (∀ x, φ (x, t₀) = 0 ∧ φ (x, t₁) = 0) →
    0 ≤ ∫ t in t₀..t₁, ∫ x in a..b,
      (U (u (x, t)) * fderiv ℝ (fun s ↦ φ (x, s)) t 1 +
        F (u (x, t)) * fderiv ℝ (fun y ↦ φ (y, t)) x 1)

private lemma intervalIntegral_fderiv_prod_mul_eq_zero {g φ : ℝ → ℝ} {a b : ℝ}
    (hg : ContDiff ℝ 1 g) (hφ : ContDiff ℝ 1 φ) (ha : φ a = 0) (hb : φ b = 0) :
    ∫ x in a..b, (fderiv ℝ g x 1 * φ x + g x * fderiv ℝ φ x 1) = 0 := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ g y * φ y) (fderiv ℝ g x 1 * φ x + g x * fderiv ℝ φ x 1) x := by
    intro x _
    exact (hg.differentiable one_ne_zero x).hasDerivAt.mul
      (hφ.differentiable one_ne_zero x).hasDerivAt
  have hcont : Continuous (fun x ↦ fderiv ℝ g x 1 * φ x + g x * fderiv ℝ φ x 1) := by
    have h1 : Continuous (fun x ↦ fderiv ℝ g x 1) :=
      (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h2 : Continuous (fun x ↦ fderiv ℝ φ x 1) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (h1.mul hφ.continuous).add (hg.continuous.mul h2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable a b), hb, ha,
    mul_zero, mul_zero, sub_self]

private lemma fderiv_slice_snd_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} (hg : ContDiff ℝ 1 g) (x t : ℝ) :
    fderiv ℝ (fun s ↦ g (x, s)) t 1 = fderiv ℝ g (x, t) (0, 1) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact ((hg.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t h1).deriv

private lemma fderiv_slice_fst_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} (hg : ContDiff ℝ 1 g) (x t : ℝ) :
    fderiv ℝ (fun y ↦ g (y, t)) x 1 = fderiv ℝ g (x, t) (1, 0) := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact ((hg.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt x h1).deriv

/-- Any $C^1$ solution satisfying the smooth entropy equality satisfies the weak entropy
inequality (with exact equality `0`). -/
theorem satisfiesWeakEntropyIneq_of_smooth_entropy_equality
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    {U F : EuclideanSpace ℝ (Fin k) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin k)}
    (hf : ContDiff ℝ 1 f) (hEF : IsEntropyPair f U F)
    (hsol : IsHyperbolicConservationLawSol f u) :
    SatisfiesWeakEntropyIneq U F u := by
  intro a b t₀ t₁ hab ht φ hφ _ hφ_x hφ_t
  rcases hEF with ⟨_, hU, hF, _⟩
  have hUu : ContDiff ℝ 1 (fun p ↦ U (u p)) := hU.comp hsol.1
  have hFu : ContDiff ℝ 1 (fun p ↦ F (u p)) := hF.comp hsol.1
  let A : ℝ × ℝ → ℝ := fun p ↦
    fderiv ℝ (fun s ↦ U (u (p.1, s))) p.2 1 * φ p +
      U (u p) * fderiv ℝ (fun s ↦ φ (p.1, s)) p.2 1
  let B : ℝ × ℝ → ℝ := fun p ↦
    fderiv ℝ (fun y ↦ F (u (y, p.2))) p.1 1 * φ p +
      F (u p) * fderiv ℝ (fun y ↦ φ (y, p.2)) p.1 1
  have hA_eq : A = fun p : ℝ × ℝ ↦
      fderiv ℝ (fun q ↦ U (u q)) p (0, 1) * φ p + U (u p) * fderiv ℝ φ p (0, 1) := by
    ext ⟨x, t⟩
    simp only [A, fderiv_slice_snd_eq hUu x t, fderiv_slice_snd_eq hφ x t]
  have hB_eq : B = fun p : ℝ × ℝ ↦
      fderiv ℝ (fun q ↦ F (u q)) p (1, 0) * φ p + F (u p) * fderiv ℝ φ p (1, 0) := by
    ext ⟨x, t⟩
    simp only [B, fderiv_slice_fst_eq hFu x t, fderiv_slice_fst_eq hφ x t]
  have hA_cont : Continuous A := by
    rw [hA_eq]
    have h1 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q ↦ U (u q)) p (0, 1)) :=
      (hUu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h2 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1)) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (h1.mul hφ.continuous).add (hUu.continuous.mul h2)
  have hB_cont : Continuous B := by
    rw [hB_eq]
    have h1 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q ↦ F (u q)) p (1, 0)) :=
      (hFu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h2 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (h1.mul hφ.continuous).add (hFu.continuous.mul h2)
  have hint_t : ∀ x : ℝ, ∫ t in t₀..t₁, A (x, t) = 0 := fun x ↦
    intervalIntegral_fderiv_prod_mul_eq_zero (hUu.comp (contDiff_const.prodMk contDiff_id))
      (hφ.comp (contDiff_const.prodMk contDiff_id)) (hφ_t x).1 (hφ_t x).2
  have hint_x : ∀ t : ℝ, ∫ x in a..b, B (x, t) = 0 := fun t ↦
    intervalIntegral_fderiv_prod_mul_eq_zero (hFu.comp (contDiff_id.prodMk contDiff_const))
      (hφ.comp (contDiff_id.prodMk contDiff_const)) (hφ_x t).1 (hφ_x t).2
  have hsplit : ∀ x t : ℝ,
      U (u (x, t)) * fderiv ℝ (fun s ↦ φ (x, s)) t 1 +
        F (u (x, t)) * fderiv ℝ (fun y ↦ φ (y, t)) x 1 = A (x, t) + B (x, t) := by
    intro x t
    have heq := smooth_entropy_equality hf ⟨‹_›, hU, hF, ‹_›⟩ hsol x t
    dsimp [A, B]
    linear_combination -φ (x, t) * heq
  have hinner : ∀ t : ℝ,
      ∫ x in a..b, (U (u (x, t)) * fderiv ℝ (fun s ↦ φ (x, s)) t 1 +
        F (u (x, t)) * fderiv ℝ (fun y ↦ φ (y, t)) x 1) =
      ∫ x in a..b, A (x, t) := by
    intro t
    have hcongr : ∫ x in a..b, (U (u (x, t)) * fderiv ℝ (fun s ↦ φ (x, s)) t 1 +
        F (u (x, t)) * fderiv ℝ (fun y ↦ φ (y, t)) x 1) =
        ∫ x in a..b, (A (x, t) + B (x, t)) :=
      intervalIntegral.integral_congr fun x _ ↦ hsplit x t
    have hAi : IntervalIntegrable (fun x ↦ A (x, t)) MeasureTheory.volume a b :=
      (hA_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
    have hBi : IntervalIntegrable (fun x ↦ B (x, t)) MeasureTheory.volume a b :=
      (hB_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
    rw [hcongr, intervalIntegral.integral_add hAi hBi, hint_x t, add_zero]
  have houter : ∫ t in t₀..t₁, ∫ x in a..b,
      (U (u (x, t)) * fderiv ℝ (fun s ↦ φ (x, s)) t 1 +
        F (u (x, t)) * fderiv ℝ (fun y ↦ φ (y, t)) x 1) = 0 := by
    rw [intervalIntegral.integral_congr fun t _ ↦ hinner t]
    rw [intervalIntegral_swap_of_continuous hA_cont hab ht]
    simp [hint_t]
  exact houter.ge

/-- Scalar Burgers' flux $f(u) = \frac{1}{2} u^2$ on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def burgersVecFlux (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  ((1 / 2 : ℝ) * (u 0) ^ 2) • EuclideanSpace.single 0 (1 : ℝ)

theorem burgersVecFlux_eq (u : EuclideanSpace ℝ (Fin 1)) :
    burgersVecFlux u = ((1 / 2 : ℝ) * (u 0) ^ 2) • EuclideanSpace.single 0 (1 : ℝ) :=
  rfl

@[simp]
theorem burgersVecFlux_zero : burgersVecFlux 0 = 0 := by
  simp [burgersVecFlux]

@[simp]
theorem burgersVecFlux_apply_zero (u : EuclideanSpace ℝ (Fin 1)) :
    burgersVecFlux u 0 = (1 / 2 : ℝ) * (u 0) ^ 2 := by
  simp [burgersVecFlux]

/-- Quadratic entropy $U(u) = \frac{1}{2} u^2$ on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def burgersVecEntropy (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * (u 0) ^ 2

/-- Cubic entropy flux $F(u) = \frac{1}{3} u^3$ for Burgers' equation. -/
noncomputable def burgersVecEntropyFlux (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 3 : ℝ) * (u 0) ^ 3

/-- Concrete verification that `(burgersVecEntropy, burgersVecEntropyFlux)` is a genuine entropy
pair for Burgers' flux `burgersVecFlux`, and `burgersVecFlux` is strictly hyperbolic everywhere. -/
theorem burgersVec_isEntropyPair_and_strictlyHyperbolic :
    IsEntropyPair burgersVecFlux burgersVecEntropy burgersVecEntropyFlux ∧
      ∀ u : EuclideanSpace ℝ (Fin 1), IsStrictlyHyperbolic burgersVecFlux u := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hcoord : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) :=
    (proj0.contDiff.of_le le_top)
  have hU_smooth : ContDiff ℝ 1 burgersVecEntropy :=
    contDiff_const.mul (hcoord.pow 2)
  have hF_smooth : ContDiff ℝ 1 burgersVecEntropyFlux :=
    contDiff_const.mul (hcoord.pow 3)
  have hconv : ConvexOn ℝ Set.univ burgersVecEntropy := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [burgersVecEntropy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsq : a * (u 0) ^ 2 + b * (v 0) ^ 2 - (a * u 0 + b * v 0) ^ 2 =
        a * b * (u 0 - v 0) ^ 2 := by
      calc a * (u 0) ^ 2 + b * (v 0) ^ 2 - (a * u 0 + b * v 0) ^ 2
          = a * (1 - a) * (u 0) ^ 2 + b * (1 - b) * (v 0) ^ 2 - 2 * a * b * u 0 * v 0 := by
            ring
        _ = a * b * (u 0) ^ 2 + b * a * (v 0) ^ 2 - 2 * a * b * u 0 * v 0 := by
            rw [show 1 - a = b by linarith, show 1 - b = a by linarith]
        _ = a * b * (u 0 - v 0) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (u 0 - v 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith
  have hfd_coord : ∀ u : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) proj0 u :=
    fun u ↦ proj0.hasFDerivAt
  have hfd_f : ∀ u : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt burgersVecFlux
        ((u 0 • proj0).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) u := by
    intro u
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (w 0) ^ 2)
        (u 0 • proj0) u := by
      refine (((hfd_coord u).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    exact h1.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hfd_U : ∀ u : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt burgersVecEntropy (u 0 • proj0) u := by
    intro u
    refine (((hfd_coord u).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hfd_F : ∀ u : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt burgersVecEntropyFlux ((u 0) ^ 2 • proj0) u := by
    intro u
    refine (((hfd_coord u).pow 3).const_mul (1 / 3 : ℝ)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hcomp : ∀ u : EuclideanSpace ℝ (Fin 1),
      (fderiv ℝ burgersVecEntropy u).comp (fderiv ℝ burgersVecFlux u) =
        fderiv ℝ burgersVecEntropyFlux u := by
    intro u
    rw [(hfd_U u).fderiv, (hfd_f u).fderiv, (hfd_F u).fderiv]
    ext v
    simp [proj0, smul_eq_mul, sq]
    ring
  refine ⟨⟨hconv, hU_smooth, hF_smooth, hcomp⟩, fun u ↦ ?_⟩
  refine ⟨fun _ ↦ u 0, fun i j hij ↦ absurd (Fin.ext (by omega)) hij.ne, fun i ↦ ?_⟩
  fin_cases i
  refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h0
    simp at h
  · rw [(hfd_f u).fderiv]
    simp [proj0]

/-- **Scalar viscous entropy inequality**: for a scalar viscosity-regularized conservation law
$\partial_t u + \partial_x (f \circ u) = \varepsilon \partial_{xx} u$ with viscosity
$\varepsilon \ge 0$ and compatible entropy–entropy flux pair $(U, F)$ satisfying
$U'(u) f'(u) = F'(u)$ and convexity $U''(u) \ge 0$, the entropy balance satisfies
$\partial_t (U \circ u) + \partial_x (F \circ u) = \varepsilon \partial_x(U'(u)\,\partial_x u)
- \varepsilon U''(u)(\partial_x u)^2 \le \varepsilon \partial_x(U'(u)\,\partial_x u)$. -/
theorem viscous_entropy_inequality_scalar
    {u : ℝ × ℝ → ℝ} {f U U' U'' F f' F' : ℝ → ℝ} {x t ut ux uxx ε : ℝ}
    (hut : HasDerivAt (fun s ↦ u (x, s)) ut t)
    (hux : HasDerivAt (fun y ↦ u (y, t)) ux x)
    (huxx : HasDerivAt (fun y ↦ deriv (fun z ↦ u (z, t)) y) uxx x)
    (hf : HasDerivAt f (f' (u (x, t))) (u (x, t)))
    (hU : HasDerivAt U (U' (u (x, t))) (u (x, t)))
    (hU'' : HasDerivAt U' (U'' (u (x, t))) (u (x, t)))
    (hF : HasDerivAt F (F' (u (x, t))) (u (x, t)))
    (hcompat : U' (u (x, t)) * f' (u (x, t)) = F' (u (x, t)))
    (hconv : 0 ≤ U'' (u (x, t))) (hε : 0 ≤ ε)
    (hpde : ut + deriv (fun y ↦ f (u (y, t))) x = ε * uxx) :
    HasDerivAt (fun s ↦ U (u (x, s))) (U' (u (x, t)) * ut) t ∧
      HasDerivAt (fun y ↦ F (u (y, t))) (F' (u (x, t)) * ux) x ∧
      HasDerivAt (fun y ↦ U' (u (y, t)) * deriv (fun z ↦ u (z, t)) y)
        (U'' (u (x, t)) * ux ^ 2 + U' (u (x, t)) * uxx) x ∧
      U' (u (x, t)) * ut + F' (u (x, t)) * ux =
        ε * (U'' (u (x, t)) * ux ^ 2 + U' (u (x, t)) * uxx) -
          ε * U'' (u (x, t)) * ux ^ 2 ∧
      U' (u (x, t)) * ut + F' (u (x, t)) * ux ≤
        ε * (U'' (u (x, t)) * ux ^ 2 + U' (u (x, t)) * uxx) := by
  have hUt : HasDerivAt (fun s ↦ U (u (x, s))) (U' (u (x, t)) * ut) t := hU.comp t hut
  have hFx : HasDerivAt (fun y ↦ F (u (y, t))) (F' (u (x, t)) * ux) x := hF.comp x hux
  have hfx_deriv : deriv (fun y ↦ f (u (y, t))) x = f' (u (x, t)) * ux := (hf.comp x hux).deriv
  have hvisc : HasDerivAt (fun y ↦ U' (u (y, t)) * deriv (fun z ↦ u (z, t)) y)
      (U'' (u (x, t)) * ux ^ 2 + U' (u (x, t)) * uxx) x := by
    have hmul := (hU''.comp x hux).mul huxx
    refine hmul.congr_deriv ?_
    simp only [Function.comp_apply, hux.deriv]
    ring
  have hpde' : ut + f' (u (x, t)) * ux = ε * uxx := by
    rwa [hfx_deriv] at hpde
  have hid : U' (u (x, t)) * ut + F' (u (x, t)) * ux =
      ε * (U'' (u (x, t)) * ux ^ 2 + U' (u (x, t)) * uxx) -
        ε * U'' (u (x, t)) * ux ^ 2 := by
    linear_combination U' (u (x, t)) * hpde' - ux * hcompat
  have hdiss : 0 ≤ ε * U'' (u (x, t)) * ux ^ 2 :=
    mul_nonneg (mul_nonneg hε hconv) (sq_nonneg ux)
  exact ⟨hUt, hFx, hvisc, hid, by linarith⟩

/-- Nonconstant global $C^1$ witness for the 1D conservation-law framework: the linear advection
flux $f = \mathrm{id}$ with quadratic entropy pair $U = F = \frac{1}{2} u_0^2$ and traveling-wave
solution $u(x, t) = \sin(x - t) e_0$. -/
theorem linearAdvection_conservationLaw_witness :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let u : ℝ × ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ Real.sin (p.1 - p.2) • EuclideanSpace.single 0 (1 : ℝ)
    IsHyperbolicConservationLawSol f u ∧
      IsEntropyPair f burgersVecEntropy burgersVecEntropy ∧
      (∀ w : EuclideanSpace ℝ (Fin 1), IsStrictlyHyperbolic f w) ∧
      SatisfiesWeakEntropyIneq burgersVecEntropy burgersVecEntropy u ∧
      u (Real.pi / 2, 0) ≠ u (0, 0) := by
  intro f u
  have he0_ne : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠ 0 := by
    intro h0
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h0
    simp at h
  have hu_smooth : ContDiff ℝ 1 u :=
    ((Real.contDiff_sin.of_le le_top).comp (contDiff_fst.sub contDiff_snd)).smul contDiff_const
  have hsol : IsHyperbolicConservationLawSol f u := by
    refine ⟨hu_smooth, fun x t ↦ ?_⟩
    have hdt : HasDerivAt (fun s ↦ u (x, s))
        ((-Real.cos (x - t)) • EuclideanSpace.single 0 (1 : ℝ)) t := by
      have h1 : HasDerivAt (fun s ↦ x - s) (-1 : ℝ) t := (hasDerivAt_id t).const_sub x
      have h2 : HasDerivAt (fun s ↦ Real.sin (x - s)) (-Real.cos (x - t)) t := by
        simpa [mul_neg, mul_one] using h1.sin
      exact h2.smul_const (EuclideanSpace.single 0 (1 : ℝ))
    have hdx : HasDerivAt (fun y ↦ f (u (y, t)))
        (Real.cos (x - t) • EuclideanSpace.single 0 (1 : ℝ)) x := by
      have h1 : HasDerivAt (fun y ↦ y - t) (1 : ℝ) x := (hasDerivAt_id x).sub_const t
      have h2 : HasDerivAt (fun y ↦ Real.sin (y - t)) (Real.cos (x - t)) x := by
        simpa [mul_one] using h1.sin
      exact h2.smul_const (EuclideanSpace.single 0 (1 : ℝ))
    change deriv (fun s ↦ u (x, s)) t + deriv (fun y ↦ f (u (y, t))) x = 0
    rw [hdt.deriv, hdx.deriv, ← add_smul, neg_add_cancel, zero_smul]
  have hEF : IsEntropyPair f burgersVecEntropy burgersVecEntropy := by
    rcases burgersVec_isEntropyPair_and_strictlyHyperbolic.1 with ⟨hconv, hU, _, _⟩
    refine ⟨hconv, hU, hU, fun w ↦ ?_⟩
    simp [f, fderiv_id]
  have hsh : ∀ w : EuclideanSpace ℝ (Fin 1), IsStrictlyHyperbolic f w := by
    intro w
    refine ⟨fun _ ↦ 1, fun i j hij ↦ absurd (Fin.ext (by omega)) hij.ne, fun i ↦ ?_⟩
    fin_cases i
    exact ⟨EuclideanSpace.single 0 1, he0_ne, by simp [f, fderiv_id]⟩
  have hweak : SatisfiesWeakEntropyIneq burgersVecEntropy burgersVecEntropy u :=
    satisfiesWeakEntropyIneq_of_smooth_entropy_equality contDiff_id hEF hsol
  have hne : u (Real.pi / 2, 0) ≠ u (0, 0) := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [u] at h0
  exact ⟨hsol, hEF, hsh, hweak, hne⟩

end ConservationLaws

/-! ### 2. Finite-Volume Cell Averages, Integral Conservation Law, and Semi-Discrete Limit -/

section FiniteVolume

variable {k : ℕ}

/-- Cell average $\frac{1}{b - a} \int_a^b u(x)\,\mathrm{d}x$ on a 1D finite-volume cell `[a, b]`.
-/
noncomputable def fvCellAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E) (a b : ℝ) : E :=
  (b - a)⁻¹ • ∫ x in a..b, u x

theorem fvCellAverage_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E) (a b : ℝ) :
    fvCellAverage u a b = (b - a)⁻¹ • ∫ x in a..b, u x :=
  rfl

/-- **Integral conservation law (`eq:ICL`)**: integrating $\partial_t u + \partial_x f(u) = 0$ over
`[x_L, x_R] × [t_n, t_{n+1}]` equates the spatial change of conserved mass to the net boundary
flux difference over the time step. -/
theorem integral_conservation_law {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} (hf : ContDiff ℝ 1 f)
    (hsol : IsHyperbolicConservationLawSol f u) {x_L x_R t_n t_np1 : ℝ} (hx : x_L ≤ x_R)
    (ht : t_n ≤ t_np1) :
    (∫ t in t_n..t_np1, (f (u (x_R, t)) - f (u (x_L, t)))) +
      (∫ x in x_L..x_R, (u (x, t_np1) - u (x, t_n))) = 0 := by
  rcases hsol with ⟨hu, hpde⟩
  let ut : ℝ × ℝ → EuclideanSpace ℝ (Fin k) := fun p ↦ fderiv ℝ u p (0, 1)
  let fx : ℝ × ℝ → EuclideanSpace ℝ (Fin k) := fun p ↦ fderiv ℝ (fun q ↦ f (u q)) p (1, 0)
  have hut_cont : Continuous ut := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hfu : ContDiff ℝ 1 (fun q ↦ f (u q)) := hf.comp hu
  have hfx_cont : Continuous fx := (hfu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsum_zero : ∀ p : ℝ × ℝ, ut p + fx p = 0 := by
    rintro ⟨x, t⟩
    have h1 : ut (x, t) = fderiv ℝ (fun s ↦ u (x, s)) t 1 := (fderiv_slice_snd_eq hu x t).symm
    have h2 : fx (x, t) = fderiv ℝ (fun y ↦ f (u (y, t))) x 1 :=
      (fderiv_slice_fst_eq hfu x t).symm
    rw [h1, h2]
    exact hpde x t
  have hflux_eq : ∫ t in t_n..t_np1, (f (u (x_R, t)) - f (u (x_L, t))) =
      ∫ t in t_n..t_np1, ∫ x in x_L..x_R, fx (x, t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hd : ∀ x ∈ Set.uIcc x_L x_R, HasDerivAt (fun y ↦ f (u (y, t))) (fx (x, t)) x := by
      intro x _
      have hd0 : HasDerivAt (fun y ↦ f (u (y, t)))
          (fderiv ℝ (fun y ↦ f (u (y, t))) x 1) x :=
        ((hfu.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x).hasDerivAt
      rwa [fderiv_slice_fst_eq hfu x t] at hd0
    have hint : IntervalIntegrable (fun x ↦ fx (x, t)) MeasureTheory.volume x_L x_R :=
      (hfx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable x_L x_R
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
  have hmass_eq : ∫ x in x_L..x_R, (u (x, t_np1) - u (x, t_n)) =
      ∫ x in x_L..x_R, ∫ t in t_n..t_np1, ut (x, t) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hd : ∀ t ∈ Set.uIcc t_n t_np1, HasDerivAt (fun s ↦ u (x, s)) (ut (x, t)) t := by
      intro t _
      have hd0 : HasDerivAt (fun s ↦ u (x, s)) (fderiv ℝ (fun s ↦ u (x, s)) t 1) t :=
        ((hu.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero t).hasDerivAt
      rwa [fderiv_slice_snd_eq hu x t] at hd0
    have hint : IntervalIntegrable (fun t ↦ ut (x, t)) MeasureTheory.volume t_n t_np1 :=
      (hut_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable t_n t_np1
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
  rw [hflux_eq, hmass_eq, ← intervalIntegral_swap_of_continuous hut_cont hx ht]
  have houter_f : IntervalIntegrable (fun t ↦ ∫ x in x_L..x_R, fx (x, t))
      MeasureTheory.volume t_n t_np1 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t x ↦ fx (x, t)) (hfx_cont.comp (continuous_snd.prodMk continuous_fst))
      x_L x_R).intervalIntegrable t_n t_np1
  have houter_u : IntervalIntegrable (fun t ↦ ∫ x in x_L..x_R, ut (x, t))
      MeasureTheory.volume t_n t_np1 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t x ↦ ut (x, t)) (hut_cont.comp (continuous_snd.prodMk continuous_fst))
      x_L x_R).intervalIntegrable t_n t_np1
  rw [← intervalIntegral.integral_add houter_f houter_u]
  have hinner_zero : ∀ t ∈ Set.uIcc t_n t_np1,
      (∫ x in x_L..x_R, fx (x, t)) + (∫ x in x_L..x_R, ut (x, t)) = 0 := by
    intro t _
    have hix : IntervalIntegrable (fun x ↦ fx (x, t)) MeasureTheory.volume x_L x_R :=
      (hfx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable x_L x_R
    have hiu : IntervalIntegrable (fun x ↦ ut (x, t)) MeasureTheory.volume x_L x_R :=
      (hut_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable x_L x_R
    rw [← intervalIntegral.integral_add hix hiu]
    have hpt : ∀ x ∈ Set.uIcc x_L x_R, fx (x, t) + ut (x, t) = 0 := fun x _ ↦ by
      rw [add_comm]
      exact hsum_zero (x, t)
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr hinner_zero, intervalIntegral.integral_zero]

/-- **Exact finite-volume update formula (`eq:FVupdate`)**: rearranging the integral conservation
law yields $u^{n+1}_k = u^n_k + \frac{1}{\Delta x_k}\left(\int_{t_n}^{t_{n+1}} f_{k-1/2}\,
\mathrm{d}t - \int_{t_n}^{t_{n+1}} f_{k+1/2}\,\mathrm{d}t\right)$. -/
theorem fv_update_of_integral_conservation_law
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} (hf : ContDiff ℝ 1 f)
    (hsol : IsHyperbolicConservationLawSol f u) {x_L x_R t_n t_np1 : ℝ} (hx : x_L < x_R)
    (ht : t_n ≤ t_np1) :
    fvCellAverage (fun x ↦ u (x, t_np1)) x_L x_R =
      fvCellAverage (fun x ↦ u (x, t_n)) x_L x_R +
        (x_R - x_L)⁻¹ •
          ((∫ t in t_n..t_np1, f (u (x_L, t))) - (∫ t in t_n..t_np1, f (u (x_R, t)))) := by
  have hicl := integral_conservation_law hf hsol hx.le ht
  have hu_np1 : IntervalIntegrable (fun x ↦ u (x, t_np1)) MeasureTheory.volume x_L x_R :=
    (hsol.1.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable x_L x_R
  have hu_n : IntervalIntegrable (fun x ↦ u (x, t_n)) MeasureTheory.volume x_L x_R :=
    (hsol.1.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable x_L x_R
  have hf_R : IntervalIntegrable (fun t ↦ f (u (x_R, t))) MeasureTheory.volume t_n t_np1 :=
    ((hf.continuous.comp hsol.1.continuous).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable t_n t_np1
  have hf_L : IntervalIntegrable (fun t ↦ f (u (x_L, t))) MeasureTheory.volume t_n t_np1 :=
    ((hf.continuous.comp hsol.1.continuous).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable t_n t_np1
  rw [intervalIntegral.integral_sub hf_R hf_L, intervalIntegral.integral_sub hu_np1 hu_n] at hicl
  have hmass : ∫ x in x_L..x_R, u (x, t_np1) =
      (∫ x in x_L..x_R, u (x, t_n)) +
        ((∫ t in t_n..t_np1, f (u (x_L, t))) - (∫ t in t_n..t_np1, f (u (x_R, t)))) := by
    apply sub_eq_zero.mp
    rw [← hicl]
    abel
  simp only [fvCellAverage_def, hmass, smul_add]

/-- **Semi-discrete finite-volume ODE**: differentiating the cell average
`t ↦ fvCellAverage (fun x ↦ u (x, t)) x_L x_R` with respect to `t` yields
$\frac{1}{x_R - x_L}(f(u(x_L, t)) - f(u(x_R, t)))$. -/
theorem semi_discrete_fv_hasDerivAt {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin k)} (hf : ContDiff ℝ 1 f)
    (hsol : IsHyperbolicConservationLawSol f u) (x_L x_R t : ℝ) :
    HasDerivAt (fun s ↦ fvCellAverage (fun x ↦ u (x, s)) x_L x_R)
      ((x_R - x_L)⁻¹ • (f (u (x_L, t)) - f (u (x_R, t)))) t := by
  rcases hsol with ⟨hu, hpde⟩
  have hcd : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ u (x, s))
      (Set.univ ×ˢ Set.uIcc x_L x_R) :=
    (hu.comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := MeasureTheory.volume) (x₀ := t) Filter.univ_mem hcd
  have hd_int : HasDerivAt (fun s ↦ ∫ x in x_L..x_R, u (x, s))
      (∫ x in x_L..x_R, fderiv ℝ (fun s ↦ u (x, s)) t 1) t := by
    have hd0 := hfd.hasDerivAt
    have hfd_eq : (fun x ↦ fderiv ℝ (fun s ↦ u (x, s)) t) = fun x ↦
        (fderiv ℝ u (x, t)).comp (ContinuousLinearMap.toSpanSingleton ℝ ((0, 1) : ℝ × ℝ)) := by
      ext x v
      have h0 : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      have hc : fderiv ℝ (fun s ↦ u (x, s)) t =
          (fderiv ℝ u (x, t)).comp (fderiv ℝ (fun s : ℝ ↦ (x, s)) t) :=
        fderiv_comp t (hu.differentiable one_ne_zero (x, t)) h0.differentiableAt
      rw [hc, h0.hasFDerivAt.fderiv]
    have hcont_fd : Continuous (fun x ↦ fderiv ℝ (fun s ↦ u (x, s)) t) := by
      rw [hfd_eq]
      have h2 : Continuous (fun x ↦ fderiv ℝ u (x, t)) :=
        (hu.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)
      exact (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin k)) |>.flip
        (ContinuousLinearMap.toSpanSingleton ℝ ((0, 1) : ℝ × ℝ))).continuous.comp h2
    have hint_fd : IntervalIntegrable (fun x ↦ fderiv ℝ (fun s ↦ u (x, s)) t)
        MeasureTheory.volume x_L x_R :=
      hcont_fd.intervalIntegrable x_L x_R
    have happ := ContinuousLinearMap.intervalIntegral_apply hint_fd (1 : ℝ)
    rwa [← happ]
  have hflux_int : ∫ x in x_L..x_R, fderiv ℝ (fun s ↦ u (x, s)) t 1 =
      f (u (x_L, t)) - f (u (x_R, t)) := by
    have hcongr : ∫ x in x_L..x_R, fderiv ℝ (fun s ↦ u (x, s)) t 1 =
        ∫ x in x_L..x_R, -(fderiv ℝ (fun y ↦ f (u (y, t))) x 1) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      exact eq_neg_of_add_eq_zero_left (hpde x t)
    have hfu : ContDiff ℝ 1 (fun y ↦ f (u (y, t))) :=
      (hf.comp hu).comp (contDiff_id.prodMk contDiff_const)
    have hd : ∀ x ∈ Set.uIcc x_L x_R,
        HasDerivAt (fun y ↦ -f (u (y, t))) (-(fderiv ℝ (fun y ↦ f (u (y, t))) x 1)) x :=
      fun x _ ↦ (hfu.differentiable one_ne_zero x).hasDerivAt.neg
    have hcont : Continuous (fun x ↦ -(fderiv ℝ (fun y ↦ f (u (y, t))) x 1)) :=
      ((hfu.continuous_fderiv one_ne_zero).clm_apply continuous_const).neg
    rw [hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable x_L x_R)]
    abel
  rw [hflux_int] at hd_int
  let S : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (x_R - x_L)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))
  have hres := S.hasFDerivAt.comp_hasDerivAt t hd_int
  simpa only [S, Function.comp_def, smul_apply, ContinuousLinearMap.id_apply,
    fvCellAverage_def] using hres

end FiniteVolume

/-! ### 3. Polynomial Reconstruction from Cell Averages (`\label{sec:fvmrecon}`) -/

section PolynomialReconstruction

/-- Cumulative cell mass $\sum_{i < j} \bar u_i (x_{i+1} - x_i)$ at cell interface `j`. -/
noncomputable def cumulativeMass {m : ℕ} (x : Fin (m + 1) → ℝ) (uAvg : Fin m → ℝ)
    (j : Fin (m + 1)) : ℝ :=
  ∑ i : Fin m, if (i : ℕ) < (j : ℕ) then uAvg i * (x i.succ - x i.castSucc) else 0

private lemma cumulativeMass_succ_sub {m : ℕ} (x : Fin (m + 1) → ℝ) (uAvg : Fin m → ℝ)
    (i : Fin m) :
    cumulativeMass x uAvg i.succ - cumulativeMass x uAvg i.castSucc =
      uAvg i * (x i.succ - x i.castSucc) := by
  simp only [cumulativeMass, ← Finset.sum_sub_distrib, Fin.val_castSucc, Fin.val_succ]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hki (Fin.ext h)
    by_cases hlt : (k : ℕ) < (i : ℕ)
    · have hlt' : (k : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt']
    · have hnlt : ¬ ((k : ℕ) < (i : ℕ) + 1) := by omega
      simp [hlt, hnlt]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Constructive conservative polynomial reconstruction `p : ℝ[X]` of degree `< m` on a strictly
monotone grid `x : Fin (m + 1) → ℝ` from cell averages `uAvg : Fin m → ℝ`, defined as the
derivative of the Lagrange interpolant of the cumulative cell masses at the cell interfaces. -/
noncomputable def polyReconstruction {m : ℕ} (x : Fin (m + 1) → ℝ) (uAvg : Fin m → ℝ) : ℝ[X] :=
  (Lagrange.interpolate Finset.univ x (cumulativeMass x uAvg)).derivative

/-- Degree bound for `polyReconstruction`: `degree < m`. -/
theorem degree_polyReconstruction_lt {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : StrictMono x) (uAvg : Fin m → ℝ) :
    (polyReconstruction x uAvg).degree < (m : ℕ) := by
  let Q := Lagrange.interpolate Finset.univ x (cumulativeMass x uAvg)
  have hQdeg : Q.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
    simpa [Q] using Lagrange.degree_interpolate_lt (s := Finset.univ)
      (r := cumulativeMass x uAvg) hx.injective.injOn
  by_cases hQ0 : Q.derivative = 0
  · rw [polyReconstruction, hQ0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe m
  · have hle : Q.derivative.degree + 1 ≤ Q.degree := by
      rw [Polynomial.degree_eq_natDegree hQ0]
      have hQ_ne : Q ≠ 0 := by
        intro h0
        apply hQ0
        simp [h0]
      rw [Polynomial.degree_eq_natDegree hQ_ne]
      norm_cast
      have hpos : 1 ≤ Q.natDegree := by
        by_contra hlt
        have h0 : Q.natDegree = 0 := by omega
        have hder : Q.derivative = 0 := Polynomial.natDegree_eq_zero.mp h0 |> fun ⟨c, hc⟩ ↦ by
          rw [← hc, Polynomial.derivative_C]
        exact hQ0 hder
      have hd := Polynomial.natDegree_derivative_le (p := Q)
      omega
    have hlt : Q.derivative.degree + 1 < ((m + 1 : ℕ) : WithBot ℕ) := hle.trans_lt hQdeg
    rw [polyReconstruction]
    rw [Polynomial.degree_eq_natDegree hQ0] at hlt ⊢
    norm_cast at hlt ⊢
    omega

/-- **Exact cell-average matching**: `polyReconstruction x uAvg` reproduces the cell average
`uAvg i` on every cell `[x i.castSucc, x i.succ]`. -/
theorem fvCellAverage_polyReconstruction {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : StrictMono x)
    (uAvg : Fin m → ℝ) (i : Fin m) :
    fvCellAverage (fun t ↦ (polyReconstruction x uAvg).eval t)
      (x i.castSucc) (x i.succ) = uAvg i := by
  let Q := Lagrange.interpolate Finset.univ x (cumulativeMass x uAvg)
  have hd : ∀ t ∈ Set.uIcc (x i.castSucc) (x i.succ),
      HasDerivAt (fun s ↦ Q.eval s) ((polyReconstruction x uAvg).eval t) t := by
    intro t _
    simpa [polyReconstruction, Q] using Q.hasDerivAt t
  have hcont : Continuous (fun t ↦ (polyReconstruction x uAvg).eval t) :=
    continuous_iff_continuousAt.mpr fun t ↦ ((polyReconstruction x uAvg).hasDerivAt t).continuousAt
  have hint : IntervalIntegrable (fun t ↦ (polyReconstruction x uAvg).eval t)
      MeasureTheory.volume (x i.castSucc) (x i.succ) :=
    hcont.intervalIntegrable _ _
  have hQ_int : ∫ t in x i.castSucc..x i.succ, (polyReconstruction x uAvg).eval t =
      Q.eval (x i.succ) - Q.eval (x i.castSucc) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hL : Q.eval (x i.castSucc) = cumulativeMass x uAvg i.castSucc :=
    Lagrange.eval_interpolate_at_node _ hx.injective.injOn (Finset.mem_univ _)
  have hR : Q.eval (x i.succ) = cumulativeMass x uAvg i.succ :=
    Lagrange.eval_interpolate_at_node _ hx.injective.injOn (Finset.mem_univ _)
  have hpos : x i.castSucc < x i.succ := hx (Fin.castSucc_lt_succ (i := i))
  rw [fvCellAverage_def, smul_eq_mul, hQ_int, hR, hL, cumulativeMass_succ_sub,
    mul_left_comm, inv_mul_cancel₀ (sub_pos.mpr hpos).ne', mul_one]

private lemma cumulativeMass_const {m : ℕ} (x : Fin (m + 1) → ℝ) (c : ℝ) (j : Fin (m + 1)) :
    cumulativeMass x (fun _ ↦ c) j = c * (x j - x 0) := by
  induction j using Fin.induction with
  | zero =>
    simp [cumulativeMass]
  | succ k ih =>
    have hsub := cumulativeMass_succ_sub x (fun _ ↦ c) k
    linarith

/-- **Constant exactness**: reconstructing from constant cell averages `fun _ ↦ c` yields the
constant polynomial `Polynomial.C c` whenever `1 ≤ m`. -/
theorem polyReconstruction_const {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 1) → ℝ} (hx : StrictMono x)
    (c : ℝ) :
    polyReconstruction x (fun _ ↦ c) = Polynomial.C c := by
  let Q₀ : ℝ[X] := Polynomial.C c * (Polynomial.X - Polynomial.C (x 0))
  have hQ₀_deg : Q₀.degree < ((Finset.univ : Finset (Fin (m + 1))).card : ℕ) := by
    have hdeg_le : Q₀.degree ≤ 1 := by
      calc Q₀.degree ≤ (Polynomial.C c).degree + (Polynomial.X - Polynomial.C (x 0)).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (Polynomial.degree_X_sub_C_le (x 0))
        _ = 1 := zero_add 1
    have hlt : (1 : WithBot ℕ) < ((m + 1 : ℕ) : WithBot ℕ) := by
      norm_cast
      omega
    exact hdeg_le.trans_lt (by simpa using hlt)
  have hQ₀_eval : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
      Q₀.eval (x j) = cumulativeMass x (fun _ ↦ c) j := by
    intro j _
    rw [cumulativeMass_const]
    simp [Q₀]
  have hQ_eq : Q₀ = Lagrange.interpolate Finset.univ x (cumulativeMass x (fun _ ↦ c)) :=
    (Lagrange.eq_interpolate_iff (r := cumulativeMass x (fun _ ↦ c))
      hx.injective.injOn).mp ⟨hQ₀_deg, hQ₀_eval⟩
  rw [polyReconstruction, ← hQ_eq]
  simp [Q₀]

private noncomputable def polyAntideriv (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)

private lemma derivative_polyAntideriv (p : ℝ[X]) : (polyAntideriv p).derivative = p := by
  rw [polyAntideriv, Polynomial.derivative_sum]
  have hterm : ∀ k : ℕ,
      (Polynomial.C (p.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)).derivative =
        Polynomial.monomial k (p.coeff k) := by
    intro k
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow]
    ext n
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial,
      Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hk]
    · omega
    · omega
    · simp
  simp_rw [hterm]
  exact (Polynomial.as_sum_range' p _ (Nat.lt_succ_self _)).symm

private lemma degree_polyAntideriv_lt {p : ℝ[X]} {m : ℕ} (hp : p.degree < m) :
    (polyAntideriv p).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
  rw [polyAntideriv]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro k hk
  rw [Finset.mem_range] at hk
  by_cases hck : p.coeff k = 0
  · simp [hck]
  · have hk_lt_m : k < m := by
      have hp_ne : p ≠ 0 := fun h0 ↦ hck (by simp [h0])
      rw [Polynomial.degree_eq_natDegree hp_ne] at hp
      have hnat : p.natDegree < m := WithBot.coe_lt_coe.mp hp
      have hle : k ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hck
      omega
    have hdeg_le : (Polynomial.C (p.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)).degree ≤
        ((k + 1 : ℕ) : WithBot ℕ) := by
      calc (Polynomial.C (p.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)).degree
          ≤ (Polynomial.C (p.coeff k / ((k : ℝ) + 1))).degree +
              (Polynomial.X ^ (k + 1)).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (k + 1 : ℕ) :=
            add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le (k + 1))
        _ = ((k + 1 : ℕ) : WithBot ℕ) := zero_add _
    have hlt_m1 : ((k + 1 : ℕ) : WithBot ℕ) < ((m + 1 : ℕ) : WithBot ℕ) := by
      norm_cast
      omega
    exact hdeg_le.trans_lt hlt_m1

/-- **Uniqueness of conservative polynomial reconstruction**: any two polynomials of degree `< m`
with identical cell averages on all `m` cells of a strictly monotone grid are equal. -/
theorem polyReconstruction_unique {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : StrictMono x)
    {p₁ p₂ : ℝ[X]} (hp₁ : p₁.degree < m) (hp₂ : p₂.degree < m)
    (heq : ∀ i : Fin m,
      fvCellAverage (fun t ↦ p₁.eval t) (x i.castSucc) (x i.succ) =
        fvCellAverage (fun t ↦ p₂.eval t) (x i.castSucc) (x i.succ)) :
    p₁ = p₂ := by
  let d := p₁ - p₂
  have hd_deg : d.degree < m := lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hp₁ hp₂)
  let R := polyAntideriv d
  have hR_deriv : R.derivative = d := derivative_polyAntideriv d
  have hR_deg : R.degree < ((Finset.univ : Finset (Fin (m + 1))).card : ℕ) := by
    simpa using degree_polyAntideriv_lt hd_deg
  have hdiff : ∀ i : Fin m, R.eval (x i.succ) - R.eval (x i.castSucc) = 0 := by
    intro i
    have hderiv : ∀ t ∈ Set.uIcc (x i.castSucc) (x i.succ), HasDerivAt (fun s ↦ R.eval s)
        (d.eval t) t := by
      intro t _
      simpa [hR_deriv] using R.hasDerivAt t
    have hcd : Continuous (fun t ↦ d.eval t) :=
      continuous_iff_continuousAt.mpr fun t ↦ (d.hasDerivAt t).continuousAt
    have hcp1 : Continuous (fun t ↦ p₁.eval t) :=
      continuous_iff_continuousAt.mpr fun t ↦ (p₁.hasDerivAt t).continuousAt
    have hcp2 : Continuous (fun t ↦ p₂.eval t) :=
      continuous_iff_continuousAt.mpr fun t ↦ (p₂.hasDerivAt t).continuousAt
    have hint : IntervalIntegrable (fun t ↦ d.eval t) MeasureTheory.volume
        (x i.castSucc) (x i.succ) := hcd.intervalIntegrable _ _
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsub : ∫ t in x i.castSucc..x i.succ, d.eval t =
        (∫ t in x i.castSucc..x i.succ, p₁.eval t) -
          (∫ t in x i.castSucc..x i.succ, p₂.eval t) := by
      simp_rw [d, Polynomial.eval_sub]
      exact intervalIntegral.integral_sub (hcp1.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        (hcp2.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    rw [hsub]
    have hcell := heq i
    simp only [fvCellAverage_def, smul_eq_mul] at hcell
    have hne : (x i.succ - x i.castSucc)⁻¹ ≠ 0 :=
      inv_ne_zero (sub_pos.mpr (hx (Fin.castSucc_lt_succ (i := i)))).ne'
    have heq_int : ∫ t in x i.castSucc..x i.succ, p₁.eval t =
        ∫ t in x i.castSucc..x i.succ, p₂.eval t :=
      mul_left_cancel₀ hne hcell
    rw [heq_int, sub_self]
  have hconst_vals : ∀ j : Fin (m + 1), R.eval (x j) = R.eval (x 0) := by
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have hk := hdiff k
      linarith
  have hC_deg : (Polynomial.C (R.eval (x 0))).degree <
      ((Finset.univ : Finset (Fin (m + 1))).card : ℕ) := by
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    norm_cast
    omega
  have hR_eq_C : R = Polynomial.C (R.eval (x 0)) := by
    have h1 := (Lagrange.eq_interpolate_iff (r := fun _ : Fin (m + 1) ↦ R.eval (x 0))
      hx.injective.injOn).mp ⟨hR_deg, fun j _ ↦ hconst_vals j⟩
    have h2 := (Lagrange.eq_interpolate_iff (r := fun _ : Fin (m + 1) ↦ R.eval (x 0))
      hx.injective.injOn).mp ⟨hC_deg, fun j _ ↦ by simp⟩
    exact h1.trans h2.symm
  have hd0 : d = 0 := by
    rw [← hR_deriv, hR_eq_C, Polynomial.derivative_C]
  exact sub_eq_zero.mp hd0

/-- **Additivity of conservative polynomial reconstruction**: reconstructing from the sum of two
cell-average vectors yields the sum of the individual reconstructed polynomials. -/
theorem polyReconstruction_add {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : StrictMono x)
    (uAvg vAvg : Fin m → ℝ) :
    polyReconstruction x (uAvg + vAvg) =
      polyReconstruction x uAvg + polyReconstruction x vAvg := by
  refine polyReconstruction_unique hx (degree_polyReconstruction_lt hx (uAvg + vAvg))
    (lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (degree_polyReconstruction_lt hx uAvg) (degree_polyReconstruction_lt hx vAvg))) ?_
  intro i
  rw [fvCellAverage_polyReconstruction hx (uAvg + vAvg) i, Pi.add_apply]
  have hpu : Continuous (fun t ↦ (polyReconstruction x uAvg).eval t) :=
    continuous_iff_continuousAt.mpr fun t ↦ ((polyReconstruction x uAvg).hasDerivAt t).continuousAt
  have hpv : Continuous (fun t ↦ (polyReconstruction x vAvg).eval t) :=
    continuous_iff_continuousAt.mpr fun t ↦ ((polyReconstruction x vAvg).hasDerivAt t).continuousAt
  have hadd : fvCellAverage (fun t ↦ (polyReconstruction x uAvg + polyReconstruction x vAvg).eval t)
      (x i.castSucc) (x i.succ) =
      fvCellAverage (fun t ↦ (polyReconstruction x uAvg).eval t) (x i.castSucc) (x i.succ) +
        fvCellAverage (fun t ↦ (polyReconstruction x vAvg).eval t) (x i.castSucc) (x i.succ) := by
    simp only [fvCellAverage_def, Polynomial.eval_add, smul_eq_mul]
    rw [intervalIntegral.integral_add (hpu.intervalIntegrable _ _) (hpv.intervalIntegrable _ _),
      mul_add]
  rw [hadd, fvCellAverage_polyReconstruction hx uAvg i, fvCellAverage_polyReconstruction hx vAvg i]

private lemma degree_C_mul_le_self (c : ℝ) (p : ℝ[X]) :
    (Polynomial.C c * p).degree ≤ p.degree := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Polynomial.degree_C_mul hc]

/-- **Scalar homogeneity of conservative polynomial reconstruction**: scaling cell averages by a
constant `c` scales the reconstructed polynomial by `Polynomial.C c`. -/
theorem polyReconstruction_smul {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : StrictMono x)
    (c : ℝ) (uAvg : Fin m → ℝ) :
    polyReconstruction x (c • uAvg) = Polynomial.C c * polyReconstruction x uAvg := by
  have hdeg : (Polynomial.C c * polyReconstruction x uAvg).degree < m :=
    lt_of_le_of_lt (degree_C_mul_le_self c _) (degree_polyReconstruction_lt hx uAvg)
  refine polyReconstruction_unique hx (degree_polyReconstruction_lt hx (c • uAvg)) hdeg ?_
  intro i
  rw [fvCellAverage_polyReconstruction hx (c • uAvg) i, Pi.smul_apply, smul_eq_mul]
  have hsmul : fvCellAverage (fun t ↦ (Polynomial.C c * polyReconstruction x uAvg).eval t)
      (x i.castSucc) (x i.succ) =
      c * fvCellAverage (fun t ↦ (polyReconstruction x uAvg).eval t) (x i.castSucc) (x i.succ) := by
    simp only [fvCellAverage_def, Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    ring
  rw [hsmul, fvCellAverage_polyReconstruction hx uAvg i]

end PolynomialReconstruction

/-! ### 4. Optimal Recovery Bridge and Dafermos Entropy Rate Criterion -/

section OptimalRecoveryAndEntropyRate

open NumericalAnalysis.OptimalRecovery

/-- Finite-dimensional cell-average information operator
$\mathcal{I} : C([a, b], \mathbb{R}) \to \mathbb{R}^n$ over subcells `[xLeft i, xRight i]`. -/
noncomputable def fvInfoOp {n : ℕ} {a b : ℝ} (hab : a ≤ b) (xLeft xRight : Fin n → ℝ) :
    C(Set.Icc a b, ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun u i :=
    (xRight i - xLeft i)⁻¹ * ∫ t in xLeft i..xRight i, Set.IccExtend hab u t
  map_add' u v := by
    ext i
    have hu : IntervalIntegrable (Set.IccExtend hab u) MeasureTheory.volume (xLeft i) (xRight i) :=
      (u.continuous.comp continuous_projIcc).intervalIntegrable _ _
    have hv : IntervalIntegrable (Set.IccExtend hab v) MeasureTheory.volume (xLeft i) (xRight i) :=
      (v.continuous.comp continuous_projIcc).intervalIntegrable _ _
    have hadd : (fun t ↦ Set.IccExtend hab (u + v) t) =
        fun t ↦ Set.IccExtend hab u t + Set.IccExtend hab v t := rfl
    rw [hadd, intervalIntegral.integral_add hu hv, mul_add]
    rfl
  map_smul' c u := by
    ext i
    have hsm : (fun t ↦ Set.IccExtend hab (c • u) t) = fun t ↦ c * Set.IccExtend hab u t := rfl
    rw [hsm, intervalIntegral.integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **Example 1 (`2_prelim.tex` §2.4, Entropy as restriction)**: for any `a < b` and `M > 0`, the
quadratic $L^2$-entropy sublevel set `l2EntropySublevel hab M` is an admissible set in
`C(Set.Icc a b, ℝ)`. -/
theorem l2EntropySublevel_isAdmissible {a b M : ℝ} (hab : a < b) (hM : 0 < M) :
    IsAdmissibleSet (l2EntropySublevel hab M) :=
  isAdmissibleSet_l2EntropySublevel hab hM

/-- **Theorem 1 (`\label{thm:optirad}`, Error and diameter / radius)**: the intrinsic recovery error
equals the global radius of information and is attained unconditionally by `midpointRecovery`. -/
theorem optimal_recovery_error_eq_infoRadius {V Y : Type*}
    (S : V → ℝ) (I : V → Y) (W : Set V) :
    intrinsicRecoveryError S I W = infoERadius S I W ∧
      IsOptimalRecovery S I W (midpointRecovery S I W) ∧
      recoveryError S I W (midpointRecovery S I W) = infoERadius S I W :=
  ⟨intrinsicRecoveryError_eq_infoERadius S I W,
    isOptimalRecovery_midpointRecovery S I W,
    recoveryError_midpointRecovery S I W⟩

/-- Every optimal recovery operator `R` for `(S, I, W)` achieves worst-case recovery error equal
to the global radius of information `infoERadius S I W`. -/
theorem optimal_recovery_error_eq_infoRadius_of_isOptimal {V Y : Type*}
    {S : V → ℝ} {I : V → Y} {W : Set V} {R : Y → ℝ}
    (hR : IsOptimalRecovery S I W R) :
    recoveryError S I W R = infoERadius S I W :=
  ((isOptimalRecovery_def S I W R).mp hR).trans (intrinsicRecoveryError_eq_infoERadius S I W)

/-- Total finite-volume entropy $E^{\mathrm{FV}}(t) = \sum_{k} U(u_k(t)) \Delta x_k$ on a
periodic `N`-cell mesh. -/
noncomputable def totalFVEntropy {N k : ℕ} [NeZero N] (U : EuclideanSpace ℝ (Fin k) → ℝ)
    (dx : ZMod N → ℝ) (u : ZMod N → ℝ → EuclideanSpace ℝ (Fin k)) (t : ℝ) : ℝ :=
  ∑ i : ZMod N, U (u i t) * dx i

/-- **Time derivative of total finite-volume entropy (`2_prelim.tex` §2.5)**: when each cell average
`u i` evolves according to the semi-discrete FV equation
$\frac{\mathrm{d} u_i}{\mathrm{d} t} = \frac{1}{\Delta x_i}(F_{i-1} - F_i)$, the time derivative of
`totalFVEntropy` equals $\sum_i \langle \nabla U(u_i), F_{i-1} - F_i \rangle$. -/
theorem hasDerivAt_totalFVEntropy {N k : ℕ} [NeZero N]
    {U : EuclideanSpace ℝ (Fin k) → ℝ} (hU : ContDiff ℝ 1 U)
    {dx : ZMod N → ℝ} (hdx : ∀ i, dx i ≠ 0)
    {u : ZMod N → ℝ → EuclideanSpace ℝ (Fin k)}
    {F : ZMod N → ℝ → EuclideanSpace ℝ (Fin k)} {t : ℝ}
    (hode : ∀ i : ZMod N,
      HasDerivAt (u i) ((dx i)⁻¹ • (F (i - 1) t - F i t)) t) :
    HasDerivAt (totalFVEntropy U dx u)
      (∑ i : ZMod N, ⟪gradient U (u i t), F (i - 1) t - F i t⟫_ℝ) t := by
  have hterm : ∀ i : ZMod N,
      HasDerivAt (fun s ↦ U (u i s) * dx i)
        ⟪gradient U (u i t), F (i - 1) t - F i t⟫_ℝ t := by
    intro i
    have hUg : HasGradientAt U (gradient U (u i t)) (u i t) :=
      (hU.differentiable one_ne_zero (u i t)).hasFDerivAt.hasGradientAt
    have hcomp : HasDerivAt (fun s ↦ U (u i s))
        ⟪gradient U (u i t), (dx i)⁻¹ • (F (i - 1) t - F i t)⟫_ℝ t := by
      have hc := (hUg.hasFDerivAt.comp t (hode i).hasFDerivAt).hasDerivAt
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hc
    have hmul := hcomp.mul_const (dx i)
    refine hmul.congr_deriv ?_
    rw [inner_smul_right]
    field_simp [hdx i]
  have hsum : HasDerivAt (fun s ↦ ∑ i : ZMod N, U (u i s) * dx i)
      (∑ i : ZMod N, ⟪gradient U (u i t), F (i - 1) t - F i t⟫_ℝ) t :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  exact hsum

/-- **Interface isolation identity (`2_prelim.tex` §2.5)**: in the total FV entropy time
derivative $\sum_i \langle g_i, F_{i-1} - F_i \rangle$, isolating a single interface flux `F l`
splits the sum into $\langle g_{l+1} - g_l, F_l \rangle$ plus terms independent of `F l`. -/
theorem totalFVEntropy_deriv_isolate_interface {N k : ℕ} [NeZero N]
    (g F : ZMod N → EuclideanSpace ℝ (Fin k)) (l : ZMod N) :
    ∑ i : ZMod N, ⟪g i, F (i - 1) - F i⟫_ℝ =
      ⟪g (l + 1) - g l, F l⟫_ℝ +
        (∑ i ∈ Finset.univ.erase l, ⟪g (i + 1) - g i, F i⟫_ℝ) := by
  have hshift : ∑ i : ZMod N, ⟪g i, F (i - 1)⟫_ℝ = ∑ i : ZMod N, ⟪g (i + 1), F i⟫_ℝ := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod N)) _ _ fun i ↦ ?_
    simp [sub_add_cancel]
  have hsplit : ∑ i : ZMod N, ⟪g i, F (i - 1) - F i⟫_ℝ =
      ∑ i : ZMod N, ⟪g (i + 1) - g i, F i⟫_ℝ := by
    simp_rw [inner_sub_right, Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib,
      ← inner_sub_left]
  rw [hsplit]
  have hl : l ∈ (Finset.univ : Finset (ZMod N)) := Finset.mem_univ l
  rw [← Finset.add_sum_erase _ _ hl]

/-- **Scalar Dafermos–Godunov equivalence (increasing jump `u_l < u_r`)**: when `U : ℝ → ℝ` is
strictly convex and differentiable, `u_l < u_r`, and `f : ℝ → ℝ`, minimizing
`(U' u_r - U' u_l) * f u` over `u ∈ [u_l, u_r]` is equivalent to minimizing `f u` over `[u_l, u_r]`.
-/
theorem scalar_dafermos_godunov_min_iff {U : ℝ → ℝ} (hU : StrictConvexOn ℝ Set.univ U)
    {U' : ℝ → ℝ} (hU' : ∀ x, HasDerivAt U (U' x) x) {u_l u_r : ℝ} (h : u_l < u_r)
    (f : ℝ → ℝ) (uStar u : ℝ) :
    (U' u_r - U' u_l) * f uStar ≤ (U' u_r - U' u_l) * f u ↔ f uStar ≤ f u := by
  have hmono : U' u_l < U' u_r := by
    have hdiff : ∀ x ∈ Set.univ, DifferentiableAt ℝ U x := fun x _ ↦ (hU' x).differentiableAt
    have hsm := hU.strictMonoOn_deriv hdiff (Set.mem_univ u_l) (Set.mem_univ u_r) h
    simpa [(hU' u_l).deriv, (hU' u_r).deriv] using hsm
  exact mul_le_mul_iff_right₀ (sub_pos.mpr hmono)

/-- **Scalar Dafermos–Godunov equivalence (decreasing jump `u_r < u_l`)**: when `U : ℝ → ℝ` is
strictly convex and differentiable, `u_r < u_l`, and `f : ℝ → ℝ`, minimizing
`(U' u_r - U' u_l) * f u` over `u ∈ [u_r, u_l]` is equivalent to maximizing `f u` over `[u_r, u_l]`.
-/
theorem scalar_dafermos_godunov_max_iff {U : ℝ → ℝ} (hU : StrictConvexOn ℝ Set.univ U)
    {U' : ℝ → ℝ} (hU' : ∀ x, HasDerivAt U (U' x) x) {u_l u_r : ℝ} (h : u_r < u_l)
    (f : ℝ → ℝ) (uStar u : ℝ) :
    (U' u_r - U' u_l) * f uStar ≤ (U' u_r - U' u_l) * f u ↔ f u ≤ f uStar := by
  have hmono : U' u_r < U' u_l := by
    have hdiff : ∀ x ∈ Set.univ, DifferentiableAt ℝ U x := fun x _ ↦ (hU' x).differentiableAt
    have hsm := hU.strictMonoOn_deriv hdiff (Set.mem_univ u_r) (Set.mem_univ u_l) h
    simpa [(hU' u_r).deriv, (hU' u_l).deriv] using hsm
  have hneg : U' u_r - U' u_l < 0 := sub_neg.mpr hmono
  exact ⟨fun hle ↦ by nlinarith, fun hle ↦ by nlinarith⟩

end OptimalRecoveryAndEntropyRate

end Papers.arxiv_2302_08971
