module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Hongliang Mu, Patrick
   Buchfink, Rudy Geelen, Silke Glas, Boris Kramer, "Symplectic model reduction of Hamiltonian
   systems using data-driven quadratic manifolds", arXiv:2305.15490 (arXiv:2305.15490v2),
   https://arxiv.org/abs/2305.15490. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2305_15490.Defs
public import Papers.arxiv_2305_15490.QuadraticCotangentLift
public import Papers.arxiv_2305_15490.BlockwiseQuadratic
public import Papers.arxiv_2305_15490.MidpointAndErrors

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Data.ZMod.FinEquiv

/-!
# Parametrized 1D Linear and 2D Nonlinear Wave Equation Benchmarks

This module formalizes the parametrized 1D linear and 2D nonlinear wave equation benchmarks from
Sections 4.2 and 4.3 of Sharma, Mu, Buchfink, Geelen, Glas, and Kramer (`arXiv:2305.15490`,
`arXiv:2305.15490v2`), together with a joint intended-domain non-vacuity theorem, verified
under standard Lean axioms:

1. **Parametrized 1D linear wave equation**: the even cubic B-spline `wave1DSplineEven` (`C²`),
   exact wave-PDE satisfaction, unconditional left-boundary vanishing
   `wave1DExactSol_left_dirichlet_bc`, pre-reflection two-sided Dirichlet boundary satisfaction
   `wave1DExactSol_dirichlet_bc` versus the post-arrival right-boundary counterexample
   `exists_wave1DExactSol_right_bc_ne_zero`, and the Dirichlet finite-difference Hamiltonian FOM
   `wave1DHamiltonian` on `Matrix.dirichletLaplacian1D` and `Matrix.diffBidiagMatrix`, with
   implicit-midpoint conservation and Cayley symplecticity.
2. **Parametrized 2D nonlinear wave equation**: the periodic grid bijection `gridEquiv2D`, the 2D
   periodic finite-difference Laplacian `wave2DLaplacian` and stencil `wave2DDfd`, both the
   verbatim kinetic formula `wave2DHamiltonianPaper` (`wave2DHamiltonianPaperQuad`) with its `2 p`
   momentum-gradient discrepancy and the repaired Hamiltonian `wave2DHamiltonian` reproducing the
   nonlinear wave FOM and conserving energy along smooth trajectories.
3. **Joint intended-domain non-vacuity**: simultaneous concrete instantiation on `n = 2048, r = 8`
   (`μ ∈ [5/12, 5/7]`, DST-I sine modes) and `N = 100, n = 10000, r = 24` (`μ ∈ [1/10, 3]`).

## Main declarations

- `Papers.«arxiv-2305.15490».wave1DSpline`, `Papers.«arxiv-2305.15490».wave1DSplineEven`,
  `Papers.«arxiv-2305.15490».contDiff_wave1DSplineEven`, `Papers.«arxiv-2305.15490».wave1DExactSol`,
  `Papers.«arxiv-2305.15490».wave1DExactSol_satisfies_pde`,
  `Papers.«arxiv-2305.15490».wave1DExactSol_left_dirichlet_bc`,
  `Papers.«arxiv-2305.15490».wave1DExactSol_dirichlet_bc`,
  `Papers.«arxiv-2305.15490».exists_wave1DExactSol_right_bc_ne_zero`,
  `Papers.«arxiv-2305.15490».wave1DHq`, `Papers.«arxiv-2305.15490».wave1DHp`,
  `Papers.«arxiv-2305.15490».wave1DHamiltonian`,
  `Papers.«arxiv-2305.15490».canonicalHamVec_wave1DHamiltonian`,
  `Papers.«arxiv-2305.15490».isSymplecticMatrix_implicitMidpoint_wave1D`
- `Papers.«arxiv-2305.15490».gridEquiv2D`, `Papers.«arxiv-2305.15490».wave2DDfd`,
  `Papers.«arxiv-2305.15490».wave2DHamiltonianPaper`,
  `Papers.«arxiv-2305.15490».wave2DHamiltonianPaper_grad_p_discrepancy`,
  `Papers.«arxiv-2305.15490».exists_wave2DHamiltonianPaper_canonicalHamVec_ne_fom`,
  `Papers.«arxiv-2305.15490».wave2DHamiltonian`,
  `Papers.«arxiv-2305.15490».canonicalHamVec_wave2DHamiltonian`,
  `Papers.«arxiv-2305.15490».hamiltonian_conserved_wave2DHamiltonian`,
  `Papers.«arxiv-2305.15490».wave_benchmarks_joint_nonvacuity`

## Source correspondence

- `main.tex` (`arXiv:2305.15490v2`):
  - Section 4.2 (`\label{sec:wave_1d}`, `\label{eq:wave1d_param}`, `\label{eq:parameteric_ic}`,
    `\label{eq:functional}`, `\label{eq:wave_FOM}`): `wave1DSpline` through
    `isSymplecticMatrix_implicitMidpoint_wave1D`.
  - Section 4.3 (`\label{sec:wave_2d}`, `\label{eq:non_pde}`, `\label{eq:fham_non}`,
    `\label{eq:dham_non}`, `\label{eq:wave_2d_FOM}`): `gridEquiv2D` through
    `wave_benchmarks_joint_nonvacuity`.

-/

@[expose] public section

namespace Papers.arxiv_2305_15490

open Matrix
open scoped ContDiff Gradient InnerProductSpace Matrix

/-! ### 1. Parametrized one-dimensional linear wave equation and Dirichlet FOM -/

section Wave1D

/-- Cubic B-spline profile `h(s)` on `[0, ∞)`. -/
noncomputable def wave1DSpline (s : ℝ) : ℝ :=
  if s ≤ 1 then 1 - (3 / 2 : ℝ) * s ^ 2 + (3 / 4 : ℝ) * s ^ 3
  else if s ≤ 2 then (1 / 4 : ℝ) * (2 - s) ^ 3 else 0

theorem wave1DSpline_def (s : ℝ) :
    wave1DSpline s = if s ≤ 1 then 1 - (3 / 2 : ℝ) * s ^ 2 + (3 / 4 : ℝ) * s ^ 3
      else if s ≤ 2 then (1 / 4 : ℝ) * (2 - s) ^ 3 else 0 := rfl

/-- Even cubic B-spline profile `u ↦ wave1DSpline |u|` on `ℝ`. -/
noncomputable def wave1DSplineEven (u : ℝ) : ℝ := wave1DSpline |u|

theorem wave1DSplineEven_def (u : ℝ) : wave1DSplineEven u = wave1DSpline |u| := rfl

/-- First derivative profile of `wave1DSpline` on `[0, ∞)`. -/
noncomputable def wave1DSplineDeriv1 (s : ℝ) : ℝ :=
  if s ≤ 1 then -3 * s + (9 / 4 : ℝ) * s ^ 2 else if s ≤ 2 then -(3 / 4 : ℝ) * (2 - s) ^ 2 else 0

/-- Odd first-derivative function of `wave1DSplineEven` on `ℝ`. -/
noncomputable def wave1DSplineEvenDeriv1 (u : ℝ) : ℝ :=
  if 0 ≤ u then wave1DSplineDeriv1 u else -wave1DSplineDeriv1 (-u)

/-- Second derivative profile of `wave1DSpline` on `[0, ∞)`. -/
noncomputable def wave1DSplineDeriv2 (s : ℝ) : ℝ :=
  if s ≤ 1 then -3 + (9 / 2 : ℝ) * s else if s ≤ 2 then (3 / 2 : ℝ) * (2 - s) else 0

/-- Even second-derivative function of `wave1DSplineEven` on `ℝ`. -/
noncomputable def wave1DSplineEvenDeriv2 (u : ℝ) : ℝ := wave1DSplineDeriv2 |u|

@[simp] theorem wave1DSplineEven_neg (u : ℝ) : wave1DSplineEven (-u) = wave1DSplineEven u := by
  simp [wave1DSplineEven_def]

private lemma wave1DSplineEvenDeriv1_neg (u : ℝ) :
    wave1DSplineEvenDeriv1 (-u) = -wave1DSplineEvenDeriv1 u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simp [wave1DSplineEvenDeriv1, (by linarith : 0 ≤ -u), (by linarith : ¬ (0 ≤ u))]
  · simp [wave1DSplineEvenDeriv1, wave1DSplineDeriv1]
  · simp [wave1DSplineEvenDeriv1, hu.le, (by linarith : ¬ (0 ≤ -u))]

private lemma hasDerivAt_of_local_piecewise {f g₁ g₂ : ℝ → ℝ} {a δ f' : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ x, a - δ < x → x ≤ a → f x = g₁ x) (h₂ : ∀ x, a ≤ x → x < a + δ → f x = g₂ x)
    (hd₁ : HasDerivAt g₁ f' a) (hd₂ : HasDerivAt g₂ f' a) : HasDerivAt f f' a := by
  have hw₁ : HasDerivWithinAt f f' (Set.Ioc (a - δ) a) a :=
    hd₁.hasDerivWithinAt.congr (fun x hx ↦ h₁ x hx.1 hx.2) (h₁ a (by linarith) le_rfl)
  have hw₂ : HasDerivWithinAt f f' (Set.Ico a (a + δ)) a :=
    hd₂.hasDerivWithinAt.congr (fun x hx ↦ h₂ x hx.1 hx.2) (h₂ a le_rfl (by linarith))
  refine (hw₁.union hw₂).hasDerivAt (Filter.mem_of_superset
    (Ioo_mem_nhds (by linarith : a - δ < a) (by linarith : a < a + δ)) fun x hx ↦ ?_)
  exact (le_total x a).imp (fun hle ↦ ⟨hx.1, hle⟩) (fun hge ↦ ⟨hge, hx.2⟩)

private lemma hasDerivAt_two_knot_pos {F F' g₁ g₂ g₁' g₂' : ℝ → ℝ}
    (hF : ∀ x, 0 < x → F x = if x ≤ 1 then g₁ x else if x ≤ 2 then g₂ x else 0)
    (hF' : ∀ x, 0 < x → F' x = if x ≤ 1 then g₁' x else if x ≤ 2 then g₂' x else 0)
    (hd₁ : ∀ x, HasDerivAt g₁ (g₁' x) x) (hd₂ : ∀ x, HasDerivAt g₂ (g₂' x) x)
    (hk1 : g₁ 1 = g₂ 1) (hk1' : g₁' 1 = g₂' 1) (hk2 : g₂ 2 = 0) (hk2' : g₂' 2 = 0)
    {u : ℝ} (hu : 0 < u) : HasDerivAt F (F' u) u := by
  rw [hF' u hu]
  rcases lt_trichotomy u 1 with hu1 | rfl | hu1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hu1.le).elim]
    refine (hd₁ u).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hu hu1) fun x hx ↦ ?_)
    rw [hF x hx.1, ite_eq_left_iff.mpr fun h ↦ (h hx.2.le).elim]
  · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
    refine hasDerivAt_of_local_piecewise (δ := 1 / 2) (by norm_num)
      (fun x hx1 hx2 ↦ ?_) (fun x hx1 hx2 ↦ ?_) (hd₁ 1) (hk1' ▸ hd₂ 1)
    · rw [hF x (by linarith), ite_eq_left_iff.mpr fun h ↦ (h hx2).elim]
    · rw [hF x (by linarith)]
      rcases eq_or_lt_of_le hx1 with rfl | hgt
      · simp [hk1]
      · simp [not_le.mpr hgt, (by linarith : x ≤ 2)]
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu1 h).elim]
    rcases lt_trichotomy u 2 with hu2 | rfl | hu2
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hu2.le).elim]
      refine (hd₂ u).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hu1 hu2) fun x hx ↦ ?_)
      rw [hF x (by linarith [hx.1]), ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx.1 h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hx.2.le).elim]
    · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, hk2']
      refine hasDerivAt_of_local_piecewise (δ := 1 / 2) (by norm_num)
        (fun x hx1 hx2 ↦ ?_) (fun x hx1 _ ↦ ?_) (hk2' ▸ hd₂ 2) (hasDerivAt_const 2 0)
      · rw [hF x (by linarith), ite_eq_right_iff.mpr fun h ↦ ((by linarith : ¬ x ≤ 1) h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hx2).elim]
      · rw [hF x (by linarith), ite_eq_right_iff.mpr fun h ↦ ((by linarith : ¬ x ≤ 1) h).elim]
        rcases eq_or_lt_of_le hx1 with rfl | hgt
        · simp [hk2]
        · simp [not_le.mpr hgt]
    · rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu2 h).elim]
      refine (hasDerivAt_const u 0).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu2) fun x (hx2 : 2 < x) ↦ ?_)
      rw [hF x (by linarith), ite_eq_right_iff.mpr fun h ↦ ((by linarith : ¬ x ≤ 1) h).elim,
        ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx2 h).elim]

private lemma hasDerivAt_cubic_core (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - (3 / 2 : ℝ) * x ^ 2 + (3 / 4 : ℝ) * x ^ 3)
      (-3 * u + (9 / 4 : ℝ) * u ^ 2) u := by
  have h2 : HasDerivAt (fun x : ℝ ↦ (3 / 2 : ℝ) * x ^ 2) ((3 / 2 : ℝ) * (2 * u)) u :=
    (((hasDerivAt_id u).pow 2).const_mul (3 / 2 : ℝ)).congr_deriv (by simp)
  have h3 : HasDerivAt (fun x : ℝ ↦ (3 / 4 : ℝ) * x ^ 3) ((3 / 4 : ℝ) * (3 * u ^ 2)) u :=
    (((hasDerivAt_id u).pow 3).const_mul (3 / 4 : ℝ)).congr_deriv (by simp)
  exact (((hasDerivAt_const u (1 : ℝ)).sub h2).add h3).congr_deriv (by ring)

private lemma hasDerivAt_cubic_tail (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℝ) * (2 - x) ^ 3) (-(3 / 4 : ℝ) * (2 - u) ^ 2) u := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) u :=
    ((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by norm_num)
  exact ((hsub.pow 3).const_mul (1 / 4 : ℝ)).congr_deriv (by push_cast; ring)

private lemma hasDerivAt_wave1DSplineEven_of_pos {u : ℝ} (hu : 0 < u) :
    HasDerivAt wave1DSplineEven (wave1DSplineEvenDeriv1 u) u :=
  hasDerivAt_two_knot_pos
    (fun x hx ↦ by simp [wave1DSplineEven, wave1DSpline, abs_of_pos hx])
    (fun x hx ↦ by simp [wave1DSplineEvenDeriv1, wave1DSplineDeriv1, hx.le])
    hasDerivAt_cubic_core hasDerivAt_cubic_tail
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu

/-- Exact global first derivative of `wave1DSplineEven` at every `u : ℝ`. -/
theorem hasDerivAt_wave1DSplineEven (u : ℝ) :
    HasDerivAt wave1DSplineEven (wave1DSplineEvenDeriv1 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hComp := (hasDerivAt_wave1DSplineEven_of_pos (neg_pos.mpr hu)).comp u
      (hasDerivAt_id u).neg
    have hFn : (wave1DSplineEven ∘ fun x ↦ -x) = wave1DSplineEven := funext wave1DSplineEven_neg
    rw [hFn, wave1DSplineEvenDeriv1_neg] at hComp
    exact hComp.congr_deriv (by ring)
  · rw [show wave1DSplineEvenDeriv1 0 = 0 by norm_num [wave1DSplineEvenDeriv1, wave1DSplineDeriv1]]
    refine hasDerivAt_of_local_piecewise (δ := 1 / 2) (by norm_num)
      (fun x hx1 hx2 ↦ ?_) (fun x hx1 hx2 ↦ ?_)
      (((hasDerivAt_cubic_core (-0)).comp (0 : ℝ) (hasDerivAt_id 0).neg).congr_deriv (by norm_num))
      ((hasDerivAt_cubic_core 0).congr_deriv (by norm_num))
    · simp only [Function.comp_def, wave1DSplineEven, wave1DSpline, abs_of_nonpos hx2,
        ite_eq_left_iff.mpr fun h : ¬ (-x ≤ 1) ↦ (h (by linarith)).elim]
    · simp only [wave1DSplineEven, wave1DSpline, abs_of_nonneg hx1,
        ite_eq_left_iff.mpr fun h : ¬ (x ≤ 1) ↦ (h (by linarith)).elim]
  · exact hasDerivAt_wave1DSplineEven_of_pos hu

private lemma hasDerivAt_quad_core (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -3 * x + (9 / 4 : ℝ) * x ^ 2) (-3 + (9 / 2 : ℝ) * u) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -3 * x) (-3 * 1) u := (hasDerivAt_id u).const_mul (-3)
  have h2 : HasDerivAt (fun x : ℝ ↦ (9 / 4 : ℝ) * x ^ 2) ((9 / 4 : ℝ) * (2 * u)) u :=
    (((hasDerivAt_id u).pow 2).const_mul (9 / 4 : ℝ)).congr_deriv (by simp)
  exact (h1.add h2).congr_deriv (by ring)

private lemma hasDerivAt_quad_tail (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(3 / 4 : ℝ) * (2 - x) ^ 2) ((3 / 2 : ℝ) * (2 - u)) u := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) u :=
    ((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by norm_num)
  exact ((hsub.pow 2).const_mul (-(3 / 4 : ℝ))).congr_deriv (by push_cast; ring)

private lemma hasDerivAt_wave1DSplineEvenDeriv1_of_pos {u : ℝ} (hu : 0 < u) :
    HasDerivAt wave1DSplineEvenDeriv1 (wave1DSplineEvenDeriv2 u) u :=
  hasDerivAt_two_knot_pos
    (fun x hx ↦ by simp [wave1DSplineEvenDeriv1, wave1DSplineDeriv1, hx.le])
    (fun x hx ↦ by simp [wave1DSplineEvenDeriv2, wave1DSplineDeriv2, abs_of_pos hx])
    hasDerivAt_quad_core hasDerivAt_quad_tail
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu

/-- Exact global second derivative of `wave1DSplineEven` at every `u : ℝ`. -/
theorem hasDerivAt_wave1DSplineEvenDeriv1 (u : ℝ) :
    HasDerivAt wave1DSplineEvenDeriv1 (wave1DSplineEvenDeriv2 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hComp := ((hasDerivAt_wave1DSplineEvenDeriv1_of_pos (neg_pos.mpr hu)).comp u
      (hasDerivAt_id u).neg).neg
    have hFn : (-wave1DSplineEvenDeriv1 ∘ Neg.neg) = wave1DSplineEvenDeriv1 := by
      ext x; simp [wave1DSplineEvenDeriv1_neg]
    have hEven : wave1DSplineEvenDeriv2 (-u) = wave1DSplineEvenDeriv2 u := by
      simp [wave1DSplineEvenDeriv2]
    rw [hFn, hEven] at hComp
    exact hComp.congr_deriv (by ring)
  · rw [show wave1DSplineEvenDeriv2 0 = -3 by norm_num [wave1DSplineEvenDeriv2, wave1DSplineDeriv2]]
    refine hasDerivAt_of_local_piecewise (δ := 1 / 2) (by norm_num)
      (fun x hx1 hx2 ↦ ?_) (fun x hx1 hx2 ↦ ?_)
      ((((hasDerivAt_quad_core (-0)).comp (0 : ℝ) (hasDerivAt_id 0).neg).neg).congr_deriv
        (by norm_num))
      ((hasDerivAt_quad_core 0).congr_deriv (by norm_num))
    · rcases eq_or_lt_of_le hx2 with rfl | hlt
      · norm_num [wave1DSplineEvenDeriv1, wave1DSplineDeriv1]
      · simp only [Function.comp_def, Pi.neg_apply, wave1DSplineEvenDeriv1, not_le.mpr hlt,
          ite_false, wave1DSplineDeriv1,
          ite_eq_left_iff.mpr fun h : ¬ (-x ≤ 1) ↦ (h (by linarith)).elim]
    · simp only [wave1DSplineEvenDeriv1, hx1, ite_true, wave1DSplineDeriv1,
        ite_eq_left_iff.mpr fun h : ¬ (x ≤ 1) ↦ (h (by linarith)).elim]
  · exact hasDerivAt_wave1DSplineEvenDeriv1_of_pos hu

@[simp]
theorem deriv_wave1DSplineEven : deriv wave1DSplineEven = wave1DSplineEvenDeriv1 :=
  deriv_eq hasDerivAt_wave1DSplineEven

@[simp]
theorem deriv_wave1DSplineEvenDeriv1 : deriv wave1DSplineEvenDeriv1 = wave1DSplineEvenDeriv2 :=
  deriv_eq hasDerivAt_wave1DSplineEvenDeriv1

private lemma continuous_wave1DSplineEvenDeriv2 : Continuous wave1DSplineEvenDeriv2 := by
  have hInner : Continuous (fun s : ℝ ↦ if s ≤ 2 then (3 / 2 : ℝ) * (2 - s) else 0) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).if_le continuous_const
      continuous_id continuous_const fun s hs ↦ by rw [hs]; norm_num
  have hOuter : Continuous wave1DSplineDeriv2 :=
    (continuous_const.add (continuous_const.mul continuous_id)).if_le hInner
      continuous_id continuous_const fun s hs ↦ by rw [hs]; norm_num
  exact hOuter.comp continuous_abs

/-- Global `C²` smoothness of the even cubic B-spline profile `wave1DSplineEven` on `ℝ`. -/
theorem contDiff_wave1DSplineEven : ContDiff ℝ 2 wave1DSplineEven := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_wave1DSplineEven u).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [deriv_wave1DSplineEven, contDiff_one_iff_deriv]
  exact ⟨fun u ↦ (hasDerivAt_wave1DSplineEvenDeriv1 u).differentiableAt,
    by rw [deriv_wave1DSplineEvenDeriv1]; exact continuous_wave1DSplineEvenDeriv2⟩

/-- Unsigned spline argument `s(x; μ) = 4 * |x + 1 / 2 - μ / 2| / μ` for the 1D wave pulse. -/
noncomputable def wave1DSplineArg (μ x : ℝ) : ℝ := 4 * |x + 1 / 2 - μ / 2| / μ

/-- Signed rescaled spatial coordinate `(4 / μ) * (x + 1 / 2 - μ / 2)` for the 1D wave pulse. -/
noncomputable def wave1DCoord (μ x : ℝ) : ℝ := (4 / μ) * (x + 1 / 2 - μ / 2)

/-- For `μ > 0`, `|wave1DCoord μ x|` equals `wave1DSplineArg μ x`. -/
theorem abs_wave1DCoord_of_pos {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    |wave1DCoord μ x| = wave1DSplineArg μ x := by
  rw [wave1DCoord, wave1DSplineArg, abs_mul, abs_of_pos (div_pos (by norm_num) hμ),
    div_mul_eq_mul_div]

/-- Parametric 1D wave initial displacement `φ₀(x; μ) = h(s(x; μ))`. -/
noncomputable def wave1DInitCond (μ x : ℝ) : ℝ := wave1DSpline (wave1DSplineArg μ x)

/-- For `μ > 0`, `wave1DInitCond μ x` equals `wave1DSplineEven (wave1DCoord μ x)`. -/
theorem wave1DInitCond_eq_wave1DSplineEven {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    wave1DInitCond μ x = wave1DSplineEven (wave1DCoord μ x) := by
  rw [wave1DInitCond, wave1DSplineEven, abs_wave1DCoord_of_pos hμ]

/-- Exact D'Alembert traveling-wave profile `φ(x, t; μ) = φ₀(x - μ t; μ)`. -/
noncomputable def wave1DExactSol (μ x t : ℝ) : ℝ := wave1DInitCond μ (x - μ * t)

theorem wave1DExactSol_def (μ x t : ℝ) : wave1DExactSol μ x t = wave1DInitCond μ (x - μ * t) := rfl

@[simp]
theorem wave1DExactSol_zero_time (μ x : ℝ) : wave1DExactSol μ x 0 = wave1DInitCond μ x := by
  simp [wave1DExactSol_def]

private lemma hasDerivAt_wave1DCoord (μ z : ℝ) : HasDerivAt (wave1DCoord μ) (4 / μ) z :=
  ((((hasDerivAt_id z).add_const (1 / 2 : ℝ)).sub_const (μ / 2)).const_mul
    (4 / μ)).congr_deriv (mul_one _)

private lemma hasDerivAt_wave1DInitCond {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    HasDerivAt (wave1DInitCond μ) (wave1DSplineEvenDeriv1 (wave1DCoord μ z) * (4 / μ)) z := by
  rw [show wave1DInitCond μ = fun y ↦ wave1DSplineEven (wave1DCoord μ y) from
    funext (wave1DInitCond_eq_wave1DSplineEven hμ)]
  exact (hasDerivAt_wave1DSplineEven (wave1DCoord μ z)).comp z (hasDerivAt_wave1DCoord μ z)

private lemma hasDerivAt_deriv_wave1DInitCond (μ z : ℝ) :
    HasDerivAt (fun w ↦ wave1DSplineEvenDeriv1 (wave1DCoord μ w) * (4 / μ))
      (wave1DSplineEvenDeriv2 (wave1DCoord μ z) * (4 / μ) ^ 2) z :=
  (((hasDerivAt_wave1DSplineEvenDeriv1 (wave1DCoord μ z)).comp z
    (hasDerivAt_wave1DCoord μ z)).mul_const (4 / μ)).congr_deriv (by ring)

/-- Exact satisfaction of the classical 1D linear wave equation `∂²_t φ = μ² ∂²_x φ` by
`wave1DExactSol` everywhere on `ℝ × ℝ` for `μ > 0`. -/
theorem wave1DExactSol_satisfies_pde {μ : ℝ} (hμ : 0 < μ) (x t : ℝ) :
    deriv (fun τ ↦ deriv (fun s ↦ wave1DExactSol μ x s) τ) t =
      μ ^ 2 * deriv (fun ξ ↦ deriv (fun y ↦ wave1DExactSol μ y t) ξ) x := by
  have hdt1 : deriv (fun s ↦ wave1DExactSol μ x s) =
      fun τ ↦ (wave1DSplineEvenDeriv1 (wave1DCoord μ (x - μ * τ)) * (4 / μ)) * (-μ) := funext
    fun τ ↦ ((hasDerivAt_wave1DInitCond hμ (x - μ * τ)).comp τ
      (((hasDerivAt_const τ x).sub ((hasDerivAt_id τ).const_mul μ)).congr_deriv (by ring))).deriv
  have hdx1 : deriv (fun y ↦ wave1DExactSol μ y t) =
      fun ξ ↦ wave1DSplineEvenDeriv1 (wave1DCoord μ (ξ - μ * t)) * (4 / μ) := funext fun ξ ↦
    (((hasDerivAt_wave1DInitCond hμ (ξ - μ * t)).comp ξ
      ((hasDerivAt_id ξ).sub_const (μ * t))).congr_deriv (mul_one _)).deriv
  rw [hdt1, hdx1]
  have hInnerT : HasDerivAt (fun τ : ℝ ↦ x - μ * τ) (-μ) t :=
    ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul μ)).congr_deriv (by ring)
  have hdt2 := (((hasDerivAt_deriv_wave1DInitCond μ (x - μ * t)).comp t hInnerT).mul_const
    (-μ)).deriv
  have hdx2 := ((hasDerivAt_deriv_wave1DInitCond μ (x - μ * t)).comp x
    ((hasDerivAt_id x).sub_const (μ * t))).deriv
  dsimp only [Function.comp_def, id_eq] at hdt2 hdx2 ⊢; rw [hdt2, hdx2]; ring

private lemma wave1DSplineEven_eq_zero_of_two_le_abs {u : ℝ} (hu : 2 ≤ |u|) :
    wave1DSplineEven u = 0 := by
  rw [wave1DSplineEven, wave1DSpline]
  rcases eq_or_lt_of_le hu with heq | hlt
  · rw [← heq]; norm_num
  · simp [not_le.mpr (by linarith : 1 < |u|), not_le.mpr hlt]

/-- Unconditional left homogeneous Dirichlet boundary condition `φ(-1/2, t; μ) = 0` for
`wave1DExactSol` for all `μ > 0` and `t ≥ 0`. -/
theorem wave1DExactSol_left_dirichlet_bc {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    wave1DExactSol μ (-1 / 2) t = 0 := by
  have hμ_ne : μ ≠ 0 := hμ.ne'
  rw [wave1DExactSol, wave1DInitCond_eq_wave1DSplineEven hμ]
  refine wave1DSplineEven_eq_zero_of_two_le_abs ?_
  have hEq : wave1DCoord μ (-1 / 2 - μ * t) = -(4 * t + 2) := by
    rw [wave1DCoord]; field_simp; ring
  rw [hEq, abs_neg, abs_of_nonneg (by linarith)]; linarith

/-- Homogeneous Dirichlet boundary conditions `φ(-1/2, t; μ) = 0` and `φ(1/2, t; μ) = 0` for
`wave1DExactSol` throughout the pre-reflection regime `0 < μ`, `0 ≤ t`, `μ * (1 + t) ≤ 1`. -/
theorem wave1DExactSol_dirichlet_bc {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t)
    (hBound : μ * (1 + t) ≤ 1) :
    wave1DExactSol μ (-1 / 2) t = 0 ∧ wave1DExactSol μ (1 / 2) t = 0 := by
  refine ⟨wave1DExactSol_left_dirichlet_bc hμ ht, ?_⟩
  have hμ_ne : μ ≠ 0 := hμ.ne'
  rw [wave1DExactSol, wave1DInitCond_eq_wave1DSplineEven hμ]
  refine wave1DSplineEven_eq_zero_of_two_le_abs ?_
  have hEq : wave1DCoord μ (1 / 2 - μ * t) = (4 - 4 * μ * t - 2 * μ) / μ := by
    rw [wave1DCoord]; field_simp; ring
  exact (show 2 ≤ wave1DCoord μ (1 / 2 - μ * t) by rw [hEq, le_div_iff₀ hμ]; linarith).trans
    (le_abs_self _)

/-- On the paper's stated parameter/time domain `μ ∈ [5/12, 5/7]` and `t ∈ (0, 1]`, the unreflected
traveling pulse `wave1DExactSol μ x t = φ₀(x - μ t; μ)` violates the homogeneous right Dirichlet
boundary condition `φ(1/2, t; μ) = 0` once `μ * (1 + t) > 1` (witnessed at `μ = 5/7, t = 1`, where
`wave1DExactSol (5/7) (1/2) 1 = 101/125 ≠ 0`). -/
theorem exists_wave1DExactSol_right_bc_ne_zero :
    ∃ μ ∈ Set.Icc (5 / 12 : ℝ) (5 / 7), ∃ t ∈ Set.Ioc (0 : ℝ) 1,
      wave1DExactSol μ (1 / 2) t ≠ 0 := by
  refine ⟨5 / 7, ⟨by norm_num, le_rfl⟩, 1, ⟨by norm_num, le_rfl⟩, ?_⟩
  rw [wave1DExactSol, wave1DInitCond, wave1DSplineArg, wave1DSpline]
  norm_num

/-- Negative-definite 1D second-derivative matrix `D_fd := -Matrix.dirichletLaplacian1D n dx`. -/
noncomputable def wave1DDfd (n : ℕ) (dx : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -Matrix.dirichletLaplacian1D n dx

theorem wave1DDfd_def (n : ℕ) (dx : ℝ) : wave1DDfd n dx = -Matrix.dirichletLaplacian1D n dx := rfl

/-- Potential stiffness matrix `H_q(μ) := μ² • Matrix.dirichletLaplacian1D n dx` on `Fin n`. -/
noncomputable def wave1DHq (n : ℕ) (dx μ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  μ ^ 2 • Matrix.dirichletLaplacian1D n dx

theorem wave1DHq_def (n : ℕ) (dx μ : ℝ) :
    wave1DHq n dx μ = μ ^ 2 • Matrix.dirichletLaplacian1D n dx := rfl

/-- Kinetic mass matrix `H_p := I_n` of the 1D linear wave FOM on `Fin n`. -/
def wave1DHp (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := 1

theorem wave1DHp_def (n : ℕ) : wave1DHp n = 1 := rfl

/-- Cell-normalized space-discretized Hamiltonian `H(q, p; μ)` of the 1D linear wave equation. -/
noncomputable def wave1DHamiltonian (n : ℕ) (dx μ : ℝ) : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ :=
  sepQuadHamiltonian (wave1DHq n dx μ) (wave1DHp n)

theorem wave1DHamiltonian_def (n : ℕ) (dx μ : ℝ) :
    wave1DHamiltonian n dx μ = sepQuadHamiltonian (wave1DHq n dx μ) (wave1DHp n) := rfl

/-- Symmetry of `wave1DHq n dx μ`. -/
theorem isSymm_wave1DHq (n : ℕ) (dx μ : ℝ) : (wave1DHq n dx μ).IsSymm :=
  (Matrix.isSymm_dirichletLaplacian1D n dx).smul _

/-- Symmetry of `wave1DHp n`. -/
theorem isSymm_wave1DHp (n : ℕ) : (wave1DHp n).IsSymm := Matrix.isSymm_one

/-- Unconditional positive semidefiniteness of `wave1DHq n dx μ` for all `dx, μ : ℝ`. -/
theorem posSemidef_wave1DHq (n : ℕ) (dx μ : ℝ) : (wave1DHq n dx μ).PosSemidef := by
  rw [wave1DHq_def, Matrix.dirichletLaplacian1D_def, smul_smul]
  exact (Matrix.posDef_poissonTridiag n).posSemidef.smul (a := μ ^ 2 * (1 / dx ^ 2)) (by positivity)

/-- Strict positive definiteness of `wave1DHq n dx μ` whenever `dx ≠ 0` and `μ ≠ 0`. -/
theorem posDef_wave1DHq (n : ℕ) {dx μ : ℝ} (hdx : dx ≠ 0) (hμ : μ ≠ 0) :
    (wave1DHq n dx μ).PosDef :=
  (Matrix.posDef_dirichletLaplacian1D n hdx).smul (sq_pos_of_ne_zero hμ)

/-- Strict positive definiteness of `wave1DHp n`. -/
theorem posDef_wave1DHp (n : ℕ) : (wave1DHp n).PosDef := Matrix.PosDef.one

/-- Finite-difference sum-of-squares representation of `wave1DHamiltonian n dx μ (pairQP q p)` via
`Matrix.diffBidiagMatrix n`. -/
theorem wave1DHamiltonian_pairQP_eq_diffBidiag_sum (n : ℕ) (dx μ : ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) :
    wave1DHamiltonian n dx μ (pairQP q p) = (1 / 2 : ℝ) * (∑ i : Fin n, p.ofLp i ^ 2) +
      (μ ^ 2 / (2 * dx ^ 2)) *
        ∑ j : Fin (n + 1), ((Matrix.diffBidiagMatrix n)ᵀ *ᵥ q.ofLp) j ^ 2 := by
  rw [wave1DHamiltonian_def, sepQuadHamiltonian_pairQP, wave1DHp_def, matCLM_one,
    ContinuousLinearMap.id_apply, wave1DHq_def, Matrix.dirichletLaplacian1D_def,
    ← Matrix.diffBidiagMatrix_mul_transpose, smul_smul, matCLM_smul, smul_apply,
    real_inner_smul_right, matCLM_mul_apply, inner_matCLM_right]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matCLM_apply, ← sq]; ring

/-- Canonical Hamiltonian vector field `(p, -μ² dirichletLaplacian1D n dx q)` of
`wave1DHamiltonian`. -/
theorem canonicalHamVec_wave1DHamiltonian (n : ℕ) (dx μ : ℝ) (q p : EuclideanSpace ℝ (Fin n)) :
    canonicalHamVec (wave1DHamiltonian n dx μ) (pairQP q p) =
      pairQP p (-(μ ^ 2) • matCLM (Matrix.dirichletLaplacian1D n dx) q) := by
  rw [wave1DHamiltonian_def,
    canonicalHamVec_sepQuadHamiltonian_pairQP (isSymm_wave1DHq n dx μ) (isSymm_wave1DHp n),
    wave1DHp_def, matCLM_one, ContinuousLinearMap.id_apply, wave1DHq_def, matCLM_smul, smul_apply,
    neg_smul]

/-- Block-matrix operator form `[[0, I_n], [μ² D_fd, 0]] y` of the 1D wave FOM vector field. -/
theorem canonicalHamVec_wave1DHamiltonian_eq_block (n : ℕ) (dx μ : ℝ)
    (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    canonicalHamVec (wave1DHamiltonian n dx μ) y =
      matCLM (Matrix.fromBlocks 0 1 (μ ^ 2 • wave1DDfd n dx) 0) y := by
  rw [← pairQP_fstQ_sndP y, canonicalHamVec_wave1DHamiltonian, matCLM_fromBlocks_pairQP,
    wave1DDfd_def, smul_neg, matCLM_neg, neg_apply, matCLM_smul, smul_apply]
  simp [neg_smul]

/-- Exact energy conservation of `wave1DHamiltonian` along smooth 1D wave FOM trajectories. -/
theorem hamiltonian_conserved_wave1DHamiltonian {n : ℕ} {dx μ : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hy : ∀ t, HasDerivAt y (canonicalHamVec (wave1DHamiltonian n dx μ) (y t)) t) (t : ℝ) :
    wave1DHamiltonian n dx μ (y t) = wave1DHamiltonian n dx μ (y 0) :=
  hamiltonian_conserved_of_canonical
    ((contDiff_sepQuadHamiltonian _ _).differentiable (by simp)) hy t

/-- Exact conservation of `wave1DHamiltonian` across every implicit midpoint step. -/
theorem implicitMidpoint_conserves_wave1DHamiltonian {n : ℕ} {dx μ dt : ℝ}
    {y₀ y₁ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hStep : IsImplicitMidpointStep (canonicalHamVec (wave1DHamiltonian n dx μ)) dt y₀ y₁) :
    wave1DHamiltonian n dx μ y₁ = wave1DHamiltonian n dx μ y₀ :=
  implicitMidpoint_conserves_sepQuadHamiltonian (isSymm_wave1DHq n dx μ) (isSymm_wave1DHp n) hStep

private lemma posSemidef_fromBlocks_diag {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  have hHerm : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      hA.isHermitian.isSymm.eq, hB.isHermitian.isSymm.eq, transpose_zero]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  let x₁ : Fin n → ℝ := fun i ↦ x (Sum.inl i)
  let x₂ : Fin n → ℝ := fun i ↦ x (Sum.inr i)
  rw [show x = Sum.elim x₁ x₂ by ext k; cases k <;> rfl, star_trivial, Matrix.fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  exact add_nonneg (by simpa [dotProduct] using hA.dotProduct_mulVec_nonneg x₁)
    (by simpa [dotProduct] using hB.dotProduct_mulVec_nonneg x₂)

/-- Positive semidefiniteness of the `2n × 2n` Hessian `diag(wave1DHq n dx μ, wave1DHp n)`. -/
theorem posSemidef_wave1DHessian (n : ℕ) (dx μ : ℝ) :
    (Matrix.fromBlocks (wave1DHq n dx μ) 0 0 (wave1DHp n)).PosSemidef :=
  posSemidef_fromBlocks_diag (posSemidef_wave1DHq n dx μ) (posDef_wave1DHp n).posSemidef

/-- Unconditional invertibility and symplecticity of the implicit midpoint Cayley transition matrix
for the 1D wave FOM at every step size `dt : ℝ`. -/
theorem isSymplecticMatrix_implicitMidpoint_wave1D (n : ℕ) (dx μ dt : ℝ) :
    IsUnit (1 - (dt / 2 : ℝ) •
        (canonicalJ n * Matrix.fromBlocks (wave1DHq n dx μ) 0 0 (wave1DHp n))) ∧
      IsSymplecticMatrix
        (implicitMidpointCayley (Matrix.fromBlocks (wave1DHq n dx μ) 0 0 (wave1DHp n)) dt) :=
  ⟨isUnit_one_sub_smul_canonicalJ_mul_of_posSemidef (posSemidef_wave1DHessian n dx μ) (dt / 2),
    isSymplecticMatrix_implicitMidpoint_cayley_of_posSemidef (posSemidef_wave1DHessian n dx μ) dt⟩

end Wave1D

/-! ### 2. Parametrized two-dimensional nonlinear wave equation and periodic FOM -/

section Wave2D

/-- Canonical column-major bijection `(i, j) ↦ finProdFinEquiv (j, i)` between the 2D periodic grid
`ZMod N × ZMod N` and the flattened state index `Fin (N * N)`. -/
noncomputable def gridEquiv2D (N : ℕ) [NeZero N] : ZMod N × ZMod N ≃ Fin (N * N) :=
  (Equiv.prodComm (ZMod N) (ZMod N)).trans
    (((ZMod.finEquiv N).toEquiv.symm.prodCongr (ZMod.finEquiv N).toEquiv.symm).trans
      finProdFinEquiv)

/-- Row-column coordinate map `Fin (N * N) ≃ ZMod N × ZMod N` aligning `Matrix.periodicDiffX N` and
`Matrix.periodicDiffY N` with `(x_i, y_j)` under `gridEquiv2D N`. -/
noncomputable def gridRowColEquiv (N : ℕ) [NeZero N] : Fin (N * N) ≃ ZMod N × ZMod N :=
  (gridEquiv2D N).symm.trans (Equiv.prodComm (ZMod N) (ZMod N))

private lemma gridRowColEquiv_gridEquiv2D (N : ℕ) [NeZero N] (i j : ZMod N) :
    gridRowColEquiv N (gridEquiv2D N (i, j)) = (j, i) := by simp [gridRowColEquiv]

private lemma gridRowColEquiv_symm_apply (N : ℕ) [NeZero N] (j i : ZMod N) :
    (gridRowColEquiv N).symm (j, i) = gridEquiv2D N (i, j) := by simp [gridRowColEquiv]

/-- Positive-semidefinite 2D periodic negative finite-difference Laplacian on `Fin (N * N)` with
directional grid spacings `dx` and `dy`. -/
noncomputable def wave2DLaplacian (N : ℕ) [NeZero N] (dx dy : ℝ) :
    Matrix (Fin (N * N)) (Fin (N * N)) ℝ :=
  ((1 / dx ^ 2 : ℝ) • ((Matrix.periodicDiffX N)ᵀ * Matrix.periodicDiffX N) +
    (1 / dy ^ 2 : ℝ) • ((Matrix.periodicDiffY N)ᵀ * Matrix.periodicDiffY N)).submatrix
    (gridRowColEquiv N) (gridRowColEquiv N)

theorem wave2DLaplacian_def (N : ℕ) [NeZero N] (dx dy : ℝ) :
    wave2DLaplacian N dx dy =
      ((1 / dx ^ 2 : ℝ) • ((Matrix.periodicDiffX N)ᵀ * Matrix.periodicDiffX N) +
        (1 / dy ^ 2 : ℝ) • ((Matrix.periodicDiffY N)ᵀ * Matrix.periodicDiffY N)).submatrix
        (gridRowColEquiv N) (gridRowColEquiv N) := rfl

/-- Two-dimensional periodic second-order finite-difference operator `D_{fd,2d}` on
`Fin (N * N)`. -/
noncomputable def wave2DDfd (N : ℕ) [NeZero N] (dx dy : ℝ) :
    Matrix (Fin (N * N)) (Fin (N * N)) ℝ := -wave2DLaplacian N dx dy

theorem wave2DDfd_def (N : ℕ) [NeZero N] (dx dy : ℝ) :
    wave2DDfd N dx dy = -wave2DLaplacian N dx dy := rfl

/-- For isotropic grid spacing `dx = dy = h`, `wave2DDfd N h h` coincides with
`-(1 / h²) • Matrix.periodicLaplacian2D N` transported along `gridRowColEquiv N`. -/
theorem wave2DDfd_isotropic (N : ℕ) [NeZero N] (h : ℝ) :
    wave2DDfd N h h =
      (-(1 / h ^ 2 : ℝ) • Matrix.periodicLaplacian2D N).submatrix
        (gridRowColEquiv N) (gridRowColEquiv N) := by
  ext i j
  simp [wave2DDfd_def, wave2DLaplacian_def, Matrix.periodicLaplacian2D_def]
  ring

/-- Symmetry of `wave2DLaplacian N dx dy`. -/
theorem isSymm_wave2DLaplacian (N : ℕ) [NeZero N] (dx dy : ℝ) :
    (wave2DLaplacian N dx dy).IsSymm := by
  rw [Matrix.IsSymm, wave2DLaplacian_def, Matrix.transpose_submatrix]
  congr 1; simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul]

/-- Symmetry of `wave2DDfd N dx dy`. -/
theorem isSymm_wave2DDfd (N : ℕ) [NeZero N] (dx dy : ℝ) : (wave2DDfd N dx dy).IsSymm := by
  rw [Matrix.IsSymm, wave2DDfd_def, transpose_neg, (isSymm_wave2DLaplacian N dx dy).eq]

/-- Positive semidefiniteness of `wave2DLaplacian N dx dy` for all `dx, dy : ℝ`. -/
theorem posSemidef_wave2DLaplacian (N : ℕ) [NeZero N] (dx dy : ℝ) :
    (wave2DLaplacian N dx dy).PosSemidef := by
  have hx : ((Matrix.periodicDiffX N)ᵀ * Matrix.periodicDiffX N).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (Matrix.periodicDiffX N)
  have hy : ((Matrix.periodicDiffY N)ᵀ * Matrix.periodicDiffY N).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (Matrix.periodicDiffY N)
  exact ((hx.smul (a := (1 / dx ^ 2 : ℝ)) (by positivity)).add
    (hy.smul (a := (1 / dy ^ 2 : ℝ)) (by positivity))).submatrix (gridRowColEquiv N)

/-- Explicit five-point periodic central-difference stencil of `wave2DDfd N dx dy` at `(i, j)`. -/
theorem wave2DDfd_apply_grid (N : ℕ) [NeZero N] (dx dy : ℝ)
    (q : EuclideanSpace ℝ (Fin (N * N))) (i j : ZMod N) :
    (matCLM (wave2DDfd N dx dy) q).ofLp (gridEquiv2D N (i, j)) =
      (q.ofLp (gridEquiv2D N (i + 1, j)) - 2 * q.ofLp (gridEquiv2D N (i, j)) +
          q.ofLp (gridEquiv2D N (i - 1, j))) / dx ^ 2 +
        (q.ofLp (gridEquiv2D N (i, j + 1)) - 2 * q.ofLp (gridEquiv2D N (i, j)) +
          q.ofLp (gridEquiv2D N (i, j - 1))) / dy ^ 2 := by
  let u : ZMod N × ZMod N → ℝ := q.ofLp ∘ (gridRowColEquiv N).symm
  have hu : ∀ a b : ZMod N, u (b, a) = q.ofLp (gridEquiv2D N (a, b)) := fun a b ↦ by
    simp [u, gridRowColEquiv_symm_apply]
  rw [matCLM_apply, wave2DDfd_def, wave2DLaplacian_def, neg_mulVec, Pi.neg_apply,
    Matrix.submatrix_mulVec_equiv, Function.comp_apply, gridRowColEquiv_gridEquiv2D]
  change -((((1 / dx ^ 2 : ℝ) • ((Matrix.periodicDiffX N)ᵀ * Matrix.periodicDiffX N) +
    (1 / dy ^ 2 : ℝ) • ((Matrix.periodicDiffY N)ᵀ * Matrix.periodicDiffY N)) *ᵥ u) (j, i)) = _
  have hxEq : (((Matrix.periodicDiffX N)ᵀ * Matrix.periodicDiffX N) *ᵥ u) (j, i) =
      2 * u (j, i) - u (j, i + 1) - u (j, i - 1) := by
    have hT : (Matrix.periodicDiffX N)ᵀ = -Matrix.periodicBackwardDiffX N := by
      rw [Matrix.periodicBackwardDiffX_eq_neg_transpose, neg_neg]
    rw [hT, Matrix.neg_mul, neg_mulVec, Pi.neg_apply, ← mulVec_mulVec,
      Matrix.periodicBackwardDiffX_mulVec, Matrix.periodicDiffX_mulVec,
      Matrix.periodicDiffX_mulVec, sub_add_cancel]; ring
  have hyEq : (((Matrix.periodicDiffY N)ᵀ * Matrix.periodicDiffY N) *ᵥ u) (j, i) =
      2 * u (j, i) - u (j + 1, i) - u (j - 1, i) := by
    have hT : (Matrix.periodicDiffY N)ᵀ = -Matrix.periodicBackwardDiffY N := by
      rw [Matrix.periodicBackwardDiffY_eq_neg_transpose, neg_neg]
    rw [hT, Matrix.neg_mul, neg_mulVec, Pi.neg_apply, ← mulVec_mulVec,
      Matrix.periodicBackwardDiffY_mulVec, Matrix.periodicDiffY_mulVec,
      Matrix.periodicDiffY_mulVec, sub_add_cancel]; ring
  simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, hxEq, hyEq, smul_eq_mul, hu]
  ring

private lemma inner_wave2DLaplacian_eq_fd_sum (N : ℕ) [NeZero N] (dx dy : ℝ)
    (q : EuclideanSpace ℝ (Fin (N * N))) :
    (1 / 2 : ℝ) * ⟪q, matCLM (wave2DLaplacian N dx dy) q⟫_ℝ =
      (∑ i : ZMod N, ∑ j : ZMod N,
        ((q.ofLp (gridEquiv2D N (i + 1, j)) - q.ofLp (gridEquiv2D N (i, j))) ^ 2 / (4 * dx ^ 2) +
          (q.ofLp (gridEquiv2D N (i, j)) - q.ofLp (gridEquiv2D N (i - 1, j))) ^ 2 /
            (4 * dx ^ 2))) +
      (∑ i : ZMod N, ∑ j : ZMod N,
        ((q.ofLp (gridEquiv2D N (i, j + 1)) - q.ofLp (gridEquiv2D N (i, j))) ^ 2 / (4 * dy ^ 2) +
          (q.ofLp (gridEquiv2D N (i, j)) - q.ofLp (gridEquiv2D N (i, j - 1))) ^ 2 /
            (4 * dy ^ 2))) := by
  let e := gridRowColEquiv N
  let u : ZMod N × ZMod N → ℝ := q.ofLp ∘ e.symm
  have hu : ∀ i j : ZMod N, u (j, i) = q.ofLp (gridEquiv2D N (i, j)) := fun i j ↦ by
    simp [u, e, gridRowColEquiv_symm_apply]
  have hDotSub : ∀ M : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ,
      ⟪q, matCLM (M.submatrix e e) q⟫_ℝ = dotProduct u (M *ᵥ u) := fun M ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matCLM_apply,
      Matrix.submatrix_mulVec_equiv, Function.comp_apply, dotProduct]
    rw [← Equiv.sum_comp e.symm]
    exact Finset.sum_congr rfl fun rc _ ↦ by simp [u, mul_comm]
  rw [wave2DLaplacian_def, hDotSub, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hxDot : dotProduct u (((Matrix.periodicDiffX N)ᵀ * Matrix.periodicDiffX N) *ᵥ u) =
      ∑ i : ZMod N, ∑ j : ZMod N,
        (q.ofLp (gridEquiv2D N (i + 1, j)) - q.ofLp (gridEquiv2D N (i, j))) ^ 2 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
    simp only [← sq, Fintype.sum_prod_type]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.periodicDiffX_mulVec, hu, hu]
  have hyDot : dotProduct u (((Matrix.periodicDiffY N)ᵀ * Matrix.periodicDiffY N) *ᵥ u) =
      ∑ i : ZMod N, ∑ j : ZMod N,
        (q.ofLp (gridEquiv2D N (i, j + 1)) - q.ofLp (gridEquiv2D N (i, j))) ^ 2 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
    simp only [← sq, Fintype.sum_prod_type]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.periodicDiffY_mulVec, hu, hu]
  have hxShift : (∑ i : ZMod N, ∑ j : ZMod N,
      (q.ofLp (gridEquiv2D N (i, j)) - q.ofLp (gridEquiv2D N (i - 1, j))) ^ 2) =
      ∑ i : ZMod N, ∑ j : ZMod N,
        (q.ofLp (gridEquiv2D N (i + 1, j)) - q.ofLp (gridEquiv2D N (i, j))) ^ 2 :=
    (Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) _).symm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp)
  have hyShift : (∑ i : ZMod N, ∑ j : ZMod N,
      (q.ofLp (gridEquiv2D N (i, j)) - q.ofLp (gridEquiv2D N (i, j - 1))) ^ 2) =
      ∑ i : ZMod N, ∑ j : ZMod N,
        (q.ofLp (gridEquiv2D N (i, j + 1)) - q.ofLp (gridEquiv2D N (i, j))) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ (Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) _).symm.trans
      (Finset.sum_congr rfl fun _ _ ↦ by simp)
  rw [hxDot, hyDot]; simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  rw [hxShift, hyShift]; ring

private lemma sum_gridEquiv2D {N : ℕ} [NeZero N] (f : Fin (N * N) → ℝ) :
    (∑ k : Fin (N * N), f k) = ∑ i : ZMod N, ∑ j : ZMod N, f (gridEquiv2D N (i, j)) := by
  rw [← Equiv.sum_comp (gridEquiv2D N) f, Fintype.sum_prod_type]

private lemma quarticPotential_eq_grid_sum {N : ℕ} [NeZero N] (μ : ℝ)
    (q : EuclideanSpace ℝ (Fin (N * N))) :
    μ * quarticPotential q =
      ∑ i : ZMod N, ∑ j : ZMod N, (μ / 4) * q.ofLp (gridEquiv2D N (i, j)) ^ 4 := by
  rw [quarticPotential_def, sum_gridEquiv2D]; simp only [Finset.mul_sum]; ring_nf

private lemma canonicalHamVec_sepQuad_add_quartic {m : ℕ}
    {Hq Hp : Matrix (Fin m) (Fin m) ℝ} (hHq : Hq.IsSymm) (hHp : Hp.IsSymm) (μ : ℝ)
    (q p : EuclideanSpace ℝ (Fin m)) :
    canonicalHamVec (fun y ↦ sepQuadHamiltonian Hq Hp y + μ * quarticPotential (fstQ m y))
        (pairQP q p) =
      pairQP (matCLM Hp p) (-matCLM Hq q - μ • entrywiseCube q) := by
  let y := pairQP q p
  have hQuad : HasGradientAt (sepQuadHamiltonian Hq Hp)
      (matCLM (Matrix.fromBlocks Hq 0 0 Hp) y) y := by
    rw [← gradient_sepQuadHamiltonian hHq hHp y]
    exact ((contDiff_sepQuadHamiltonian Hq Hp).differentiable (by simp) y).hasGradientAt
  have hQuart : HasGradientAt (fun z ↦ μ * quarticPotential (fstQ m z))
      (pairQP (μ • entrywiseCube q) 0) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasGradientAt_quarticPotential (fstQ m y)).hasFDerivAt.comp y
      (fstQ m).hasFDerivAt).const_smul (c := μ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul, y, fstQ_pairQP]
    conv_rhs => rw [← pairQP_fstQ_sndP v]
    rw [inner_pairQP, inner_zero_left, add_zero, real_inner_smul_left]
  have hAdd : HasGradientAt
      (fun z ↦ sepQuadHamiltonian Hq Hp z + μ * quarticPotential (fstQ m z))
      (matCLM (Matrix.fromBlocks Hq 0 0 Hp) y + pairQP (μ • entrywiseCube q) 0) y := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hQuad.hasFDerivAt.add hQuart.hasFDerivAt
  have hGrad : gradient (fun z ↦ sepQuadHamiltonian Hq Hp z + μ * quarticPotential (fstQ m z)) y =
      pairQP (matCLM Hq q + μ • entrywiseCube q) (matCLM Hp p) := by
    have hTot := hAdd.gradient
    have hBlock : matCLM (Matrix.fromBlocks Hq 0 0 Hp) y = pairQP (matCLM Hq q) (matCLM Hp p) := by
      dsimp [y]; rw [matCLM_fromBlocks_pairQP]; simp
    rwa [hBlock, ← pairQP_add, add_zero] at hTot
  rw [canonicalHamVec_def, show pairQP q p = y from rfl, hGrad, matCLM_canonicalJ_pairQP,
    neg_add, sub_eq_add_neg]

/-- Cell-normalized verbatim discrete 2D wave Hamiltonian formula in which the kinetic energy
summand is written `p_{i,j}²` without the factor `1 / 2`. -/
noncomputable def wave2DHamiltonianPaper (N : ℕ) [NeZero N] (dx dy μ : ℝ)
    (y : EuclideanSpace ℝ (Fin (N * N) ⊕ Fin (N * N))) : ℝ :=
  sepQuadHamiltonian (wave2DLaplacian N dx dy)
    (2 : Matrix (Fin (N * N)) (Fin (N * N)) ℝ) y + μ * quarticPotential (fstQ (N * N) y)

theorem wave2DHamiltonianPaper_def (N : ℕ) [NeZero N] (dx dy μ : ℝ)
    (y : EuclideanSpace ℝ (Fin (N * N) ⊕ Fin (N * N))) :
    wave2DHamiltonianPaper N dx dy μ y =
      sepQuadHamiltonian (wave2DLaplacian N dx dy)
        (2 : Matrix (Fin (N * N)) (Fin (N * N)) ℝ) y +
        μ * quarticPotential (fstQ (N * N) y) := rfl

/-- Literal `dx * dy`-quadrature-weighted double-sum 2D wave Hamiltonian formula with `p_{i,j}²`
(missing `1 / 2`) in the kinetic sum. -/
noncomputable def wave2DHamiltonianPaperQuad (N : ℕ) [NeZero N] (dx dy μ : ℝ)
    (y : EuclideanSpace ℝ (Fin (N * N) ⊕ Fin (N * N))) : ℝ :=
  let q := fstQ (N * N) y
  let p := sndP (N * N) y
  dx * dy * (∑ i : ZMod N, ∑ j : ZMod N,
    (p.ofLp (gridEquiv2D N (i, j)) ^ 2 +
      (q.ofLp (gridEquiv2D N (i + 1, j)) - q.ofLp (gridEquiv2D N (i, j))) ^ 2 / (4 * dx ^ 2) +
      (q.ofLp (gridEquiv2D N (i, j)) - q.ofLp (gridEquiv2D N (i - 1, j))) ^ 2 / (4 * dx ^ 2))) +
  dx * dy * (∑ i : ZMod N, ∑ j : ZMod N,
    ((q.ofLp (gridEquiv2D N (i, j + 1)) - q.ofLp (gridEquiv2D N (i, j))) ^ 2 / (4 * dy ^ 2) +
      (q.ofLp (gridEquiv2D N (i, j)) - q.ofLp (gridEquiv2D N (i, j - 1))) ^ 2 / (4 * dy ^ 2) +
      (μ / 4) * q.ofLp (gridEquiv2D N (i, j)) ^ 4))

/-- Exact proportionality `wave2DHamiltonianPaperQuad = (dx * dy) * wave2DHamiltonianPaper`. -/
theorem wave2DHamiltonianPaperQuad_eq_mul (N : ℕ) [NeZero N] (dx dy μ : ℝ)
    (y : EuclideanSpace ℝ (Fin (N * N) ⊕ Fin (N * N))) :
    wave2DHamiltonianPaperQuad N dx dy μ y =
      (dx * dy) * wave2DHamiltonianPaper N dx dy μ y := by
  let q := fstQ (N * N) y
  let p := sndP (N * N) y
  have h2 : (2 : Matrix (Fin (N * N)) (Fin (N * N)) ℝ) = (2 : ℝ) • 1 := by
    rw [two_smul, one_add_one_eq_two]
  have hp2 : (1 / 2 : ℝ) * ⟪p, matCLM (2 : Matrix (Fin (N * N)) (Fin (N * N)) ℝ) p⟫_ℝ =
      ∑ i : ZMod N, ∑ j : ZMod N, p.ofLp (gridEquiv2D N (i, j)) ^ 2 := by
    rw [h2, matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, PiLp.inner_apply, sum_gridEquiv2D]
    simp only [RCLike.inner_apply, conj_trivial, ← sq]; ring
  conv_rhs => rw [(pairQP_fstQ_sndP y).symm]
  rw [wave2DHamiltonianPaper_def, sepQuadHamiltonian_pairQP, fstQ_pairQP, hp2,
    inner_wave2DLaplacian_eq_fd_sum, quarticPotential_eq_grid_sum, wave2DHamiltonianPaperQuad]
  dsimp only; simp only [Finset.sum_add_distrib]; ring

/-- **Momentum-gradient discrepancy of `wave2DHamiltonianPaper`**: because `p_{i,j}²` omits the
factor `1 / 2`, the canonical Hamiltonian vector field of `wave2DHamiltonianPaper` produces
`q̇ = 2 p` instead of `q̇ = p` while matching the `ṗ = D_{fd,2d} q - μ q³` block. -/
theorem wave2DHamiltonianPaper_grad_p_discrepancy (N : ℕ) [NeZero N] (dx dy μ : ℝ)
    (q p : EuclideanSpace ℝ (Fin (N * N))) :
    canonicalHamVec (wave2DHamiltonianPaper N dx dy μ) (pairQP q p) =
      pairQP ((2 : ℝ) • p) (matCLM (wave2DDfd N dx dy) q - μ • entrywiseCube q) := by
  have h2 : (2 : Matrix (Fin (N * N)) (Fin (N * N)) ℝ) = (2 : ℝ) • 1 := by
    rw [two_smul, one_add_one_eq_two]
  have h2Symm : (2 : Matrix (Fin (N * N)) (Fin (N * N)) ℝ).IsSymm := h2 ▸ Matrix.isSymm_one.smul 2
  have hp2 : matCLM (2 : Matrix (Fin (N * N)) (Fin (N * N)) ℝ) p = (2 : ℝ) • p := by
    rw [h2, matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply]
  have hEq := canonicalHamVec_sepQuad_add_quartic (isSymm_wave2DLaplacian N dx dy) h2Symm μ q p
  rwa [hp2, ← neg_apply, ← matCLM_neg, ← wave2DDfd_def] at hEq

/-- Concrete counterexample on every nonempty periodic grid `N ≥ 1`: `wave2DHamiltonianPaper` fails
to generate the 2D nonlinear wave FOM vector field `(p, D_{fd,2d} q - μ q³)`. -/
theorem exists_wave2DHamiltonianPaper_canonicalHamVec_ne_fom (N : ℕ) [NeZero N] (dx dy μ : ℝ) :
    ∃ q p : EuclideanSpace ℝ (Fin (N * N)),
      canonicalHamVec (wave2DHamiltonianPaper N dx dy μ) (pairQP q p) ≠
        pairQP p (matCLM (wave2DDfd N dx dy) q - μ • entrywiseCube q) := by
  refine ⟨0, WithLp.toLp 2 fun _ ↦ 1, ?_⟩
  rw [wave2DHamiltonianPaper_grad_p_discrepancy]
  intro hEq
  have hAt := congrArg
    (fun v : EuclideanSpace ℝ (Fin (N * N)) ↦ v.ofLp (gridEquiv2D N (0, 0))) (pairQP_inj.mp hEq).1
  simp at hAt

/-- Repaired cell-normalized space-discretized Hamiltonian `H(q, p; μ)` of the 2D nonlinear wave
equation with the kinetic factor `1 / 2` restored. -/
noncomputable def wave2DHamiltonian (N : ℕ) [NeZero N] (dx dy μ : ℝ)
    (y : EuclideanSpace ℝ (Fin (N * N) ⊕ Fin (N * N))) : ℝ :=
  sepQuadHamiltonian (wave2DLaplacian N dx dy) 1 y + μ * quarticPotential (fstQ (N * N) y)

theorem wave2DHamiltonian_def (N : ℕ) [NeZero N] (dx dy μ : ℝ)
    (y : EuclideanSpace ℝ (Fin (N * N) ⊕ Fin (N * N))) :
    wave2DHamiltonian N dx dy μ y =
      sepQuadHamiltonian (wave2DLaplacian N dx dy) 1 y +
        μ * quarticPotential (fstQ (N * N) y) := rfl

/-- Exact periodic forward/backward finite-difference double-sum representation of
`wave2DHamiltonian N dx dy μ (pairQP q p)` with `p_{i,j}² / 2`. -/
theorem wave2DHamiltonian_pairQP_eq_fd_sum (N : ℕ) [NeZero N] (dx dy μ : ℝ)
    (q p : EuclideanSpace ℝ (Fin (N * N))) :
    wave2DHamiltonian N dx dy μ (pairQP q p) =
      (∑ i : ZMod N, ∑ j : ZMod N,
        (p.ofLp (gridEquiv2D N (i, j)) ^ 2 / 2 +
          (q.ofLp (gridEquiv2D N (i + 1, j)) - q.ofLp (gridEquiv2D N (i, j))) ^ 2 / (4 * dx ^ 2) +
          (q.ofLp (gridEquiv2D N (i, j)) - q.ofLp (gridEquiv2D N (i - 1, j))) ^ 2 /
            (4 * dx ^ 2))) +
      (∑ i : ZMod N, ∑ j : ZMod N,
        ((q.ofLp (gridEquiv2D N (i, j + 1)) - q.ofLp (gridEquiv2D N (i, j))) ^ 2 / (4 * dy ^ 2) +
          (q.ofLp (gridEquiv2D N (i, j)) - q.ofLp (gridEquiv2D N (i, j - 1))) ^ 2 / (4 * dy ^ 2) +
          (μ / 4) * q.ofLp (gridEquiv2D N (i, j)) ^ 4)) := by
  have hp : (1 / 2 : ℝ) * ⟪p, matCLM (1 : Matrix (Fin (N * N)) (Fin (N * N)) ℝ) p⟫_ℝ =
      ∑ i : ZMod N, ∑ j : ZMod N, p.ofLp (gridEquiv2D N (i, j)) ^ 2 / 2 := by
    rw [matCLM_one, ContinuousLinearMap.id_apply, PiLp.inner_apply, sum_gridEquiv2D]
    simp only [RCLike.inner_apply, conj_trivial, ← sq, ← Finset.sum_div]; ring
  rw [wave2DHamiltonian_def, sepQuadHamiltonian_pairQP, fstQ_pairQP, hp,
    inner_wave2DLaplacian_eq_fd_sum, quarticPotential_eq_grid_sum]
  simp only [Finset.sum_add_distrib]; ring

/-- Smoothness (`ContDiff ℝ ⊤`) of `wave2DHamiltonian N dx dy μ`. -/
theorem contDiff_wave2DHamiltonian (N : ℕ) [NeZero N] (dx dy μ : ℝ) :
    ContDiff ℝ ⊤ (wave2DHamiltonian N dx dy μ) :=
  (contDiff_sepQuadHamiltonian _ _).add
    (contDiff_const.mul ((contDiff_quarticPotential (N * N)).comp (fstQ (N * N)).contDiff))

/-- **Exact canonical Hamiltonian vector field of `wave2DHamiltonian`**:
`(q, p) ↦ (p, wave2DDfd N dx dy q - μ q³)`, reproducing the 2D nonlinear wave FOM. -/
theorem canonicalHamVec_wave2DHamiltonian (N : ℕ) [NeZero N] (dx dy μ : ℝ)
    (q p : EuclideanSpace ℝ (Fin (N * N))) :
    canonicalHamVec (wave2DHamiltonian N dx dy μ) (pairQP q p) =
      pairQP p (matCLM (wave2DDfd N dx dy) q - μ • entrywiseCube q) := by
  have hEq :=
    canonicalHamVec_sepQuad_add_quartic (isSymm_wave2DLaplacian N dx dy) Matrix.isSymm_one μ q p
  rwa [matCLM_one, ContinuousLinearMap.id_apply, ← neg_apply, ← matCLM_neg, ← wave2DDfd_def]
    at hEq

/-- Exact energy conservation of `wave2DHamiltonian` along smooth trajectories of the 2D nonlinear
wave FOM. -/
theorem hamiltonian_conserved_wave2DHamiltonian {N : ℕ} [NeZero N] {dx dy μ : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin (N * N) ⊕ Fin (N * N))}
    (hy : ∀ t, HasDerivAt y (canonicalHamVec (wave2DHamiltonian N dx dy μ) (y t)) t) (t : ℝ) :
    wave2DHamiltonian N dx dy μ (y t) = wave2DHamiltonian N dx dy μ (y 0) :=
  hamiltonian_conserved_of_canonical
    ((contDiff_wave2DHamiltonian N dx dy μ).differentiable (by simp)) hy t

end Wave2D

/-! ### 3. Joint intended-domain non-vacuity on the 1D and 2D wave benchmarks -/

section JointNonVacuity

private lemma exists_orthonormal_quad_pair {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1) :
    ∃ (Φ : Matrix (Fin n) (Fin r) ℝ) (Vbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ),
      Φᵀ * Φ = 1 ∧ Vbar ≠ 0 ∧ Φᵀ * Vbar = 0 := by
  let Φ : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ U i (Fin.castLE hrn.le j)
  let idx₀ : TauCeti.upperTriangle r := ⟨(⟨0, hr⟩, ⟨0, hr⟩), le_rfl⟩
  let kLast : Fin n := ⟨r, hrn⟩
  let Vbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ :=
    Matrix.of fun i idx ↦ if idx = idx₀ then U i kLast else 0
  have hΦ : Φᵀ * Φ = 1 := by
    ext j₁ j₂
    have hEntry := congrArg
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M (Fin.castLE hrn.le j₁) (Fin.castLE hrn.le j₂)) hU
    simpa [Φ, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hEntry
  have hVbarNe : Vbar ≠ 0 := by
    intro hZero
    have hNorm : (Uᵀ * U) kLast kLast = 1 := by rw [hU]; simp
    rw [Matrix.mul_apply] at hNorm
    have hSumZero : (∑ i : Fin n, Uᵀ kLast i * U i kLast) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have hUi : U i kLast = 0 :=
        by simpa [Vbar] using congrArg (fun M : Matrix _ _ ℝ ↦ M i idx₀) hZero
      simp [hUi]
    linarith
  have hOrth : Φᵀ * Vbar = 0 := by
    ext j idx
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases hIdx : idx = idx₀
    · subst hIdx
      have hNe : Fin.castLE hrn.le j ≠ kLast := fun hEq ↦
        Nat.ne_of_lt j.isLt (congrArg Fin.val hEq)
      have hEntry := congrArg
        (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M (Fin.castLE hrn.le j) kLast) hU
      simpa [Φ, Vbar, Matrix.mul_apply, Matrix.one_apply, hNe] using hEntry
    · simp [Vbar, hIdx]
  exact ⟨Φ, Vbar, hΦ, hVbarNe, hOrth⟩

/-- **Joint intended-domain non-vacuity of the 1D linear and 2D nonlinear wave benchmarks**:
simultaneously instantiates the 1D Dirichlet wave FOM at `n = 2048`, `r = 8`, `dx = 1 / 2049`,
`μ = 1 / 2 ∈ [5/12, 5/7]` (using an orthonormal DST-I sine-mode basis) and the 2D periodic
nonlinear wave FOM at `N = 100` (`n = 10000`), `r = 24`, `dx = dy = 1 / 5`, `μ = 5 / 4 ∈ [1/10, 3]`,
verifying `Φᵀ Φ = I_r`, `V̄_q ≠ 0`, `Φᵀ V̄_q = 0`, symplecticity and injectivity of `qmclMap`,
canonical Hamiltonian SMG-QMCL-ROM equivalence with identically zero `hamErrorLin`, and Liouville
divergence-freeness of `galerkinBQRomVec` on the 1D wave FOM. -/
theorem wave_benchmarks_joint_nonvacuity :
    ∃ (μ₁ : ℝ) (Φ₁ : Matrix (Fin 2048) (Fin 8) ℝ)
      (Vbarq₁ : Matrix (Fin 2048) (TauCeti.upperTriangle 8) ℝ)
      (μ₂ : ℝ) (Φ₂ : Matrix (Fin (100 * 100)) (Fin 24) ℝ)
      (Vbarq₂ : Matrix (Fin (100 * 100)) (TauCeti.upperTriangle 24) ℝ),
      μ₁ ∈ Set.Icc (5 / 12 : ℝ) (5 / 7) ∧
      (wave1DHq 2048 (1 / 2049) μ₁).PosDef ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        wave1DExactSol μ₁ (-1 / 2) t = 0 ∧ wave1DExactSol μ₁ (1 / 2) t = 0) ∧
      Φ₁ᵀ * Φ₁ = 1 ∧ Vbarq₁ ≠ 0 ∧ Φ₁ᵀ * Vbarq₁ = 0 ∧
      IsSymplecticMap (qmclMap 0 0 Φ₁ Vbarq₁) ∧ Function.Injective (qmclMap 0 0 Φ₁ Vbarq₁) ∧
      (∀ (yRed : ℝ → EuclideanSpace ℝ (Fin 8 ⊕ Fin 8)), Differentiable ℝ yRed →
        (IsSMGProjected (qmclMap 0 0 Φ₁ Vbarq₁) (wave1DHamiltonian 2048 (1 / 2049) μ₁) yRed ↔
          ∀ t, deriv yRed t = canonicalHamVec
            (qmclReducedHamiltonian (wave1DHamiltonian 2048 (1 / 2049) μ₁) 0 0 Φ₁ Vbarq₁)
            (yRed t)) ∧
        (IsSMGProjected (qmclMap 0 0 Φ₁ Vbarq₁) (wave1DHamiltonian 2048 (1 / 2049) μ₁) yRed →
          ∀ t, hamErrorLin (wave1DHamiltonian 2048 (1 / 2049) μ₁)
            (qmclMap 0 0 Φ₁ Vbarq₁) yRed t = 0)) ∧
      (∀ (Vbarp₁ : Matrix (Fin 2048) (TauCeti.upperTriangle 8) ℝ)
          (yRed : EuclideanSpace ℝ (Fin 8 ⊕ Fin 8)),
        (jacobianMatrix
          (galerkinBQRomVec (wave1DHamiltonian 2048 (1 / 2049) μ₁) 0 0 Φ₁ Vbarq₁ Vbarp₁)
          yRed).trace = 0) ∧
      μ₂ ∈ Set.Icc (1 / 10 : ℝ) 3 ∧
      Φ₂ᵀ * Φ₂ = 1 ∧ Vbarq₂ ≠ 0 ∧ Φ₂ᵀ * Vbarq₂ = 0 ∧
      IsSymplecticMap (qmclMap 0 0 Φ₂ Vbarq₂) ∧ Function.Injective (qmclMap 0 0 Φ₂ Vbarq₂) ∧
      (∀ (yRed : ℝ → EuclideanSpace ℝ (Fin 24 ⊕ Fin 24)), Differentiable ℝ yRed →
        IsSMGProjected (qmclMap 0 0 Φ₂ Vbarq₂) (wave2DHamiltonian 100 (1 / 5) (1 / 5) μ₂) yRed →
        ∀ t, hamErrorLin (wave2DHamiltonian 100 (1 / 5) (1 / 5) μ₂)
          (qmclMap 0 0 Φ₂ Vbarq₂) yRed t = 0) := by
  have hDst : (Matrix.dstOneMatrix 2048)ᵀ * Matrix.dstOneMatrix 2048 = 1 := by
    rw [(Matrix.isSymm_dstOneMatrix 2048).eq, Matrix.dstOneMatrix_mul_self]
  obtain ⟨Φ₁, Vbarq₁, hΦ₁, hVb₁, hOrth₁⟩ :=
    exists_orthonormal_quad_pair (r := 8) (by decide) (by decide) (Matrix.dstOneMatrix 2048) hDst
  have hId : (1 : Matrix (Fin (100 * 100)) (Fin (100 * 100)) ℝ)ᵀ * 1 = 1 := by
    rw [transpose_one, Matrix.one_mul]
  obtain ⟨Φ₂, Vbarq₂, hΦ₂, hVb₂, hOrth₂⟩ :=
    exists_orthonormal_quad_pair (r := 24) (by decide) (by decide) 1 hId
  have hDiff1 : Differentiable ℝ (wave1DHamiltonian 2048 (1 / 2049) (1 / 2)) :=
    (contDiff_sepQuadHamiltonian _ _).differentiable (by simp)
  have hDiff2 : Differentiable ℝ (wave2DHamiltonian 100 (1 / 5) (1 / 5) (5 / 4)) :=
    (contDiff_wave2DHamiltonian 100 (1 / 5) (1 / 5) (5 / 4)).differentiable (by simp)
  exact ⟨1 / 2, Φ₁, Vbarq₁, 5 / 4, Φ₂, Vbarq₂, ⟨by norm_num, by norm_num⟩,
    posDef_wave1DHq 2048 (by norm_num) (by norm_num),
    fun t ht ↦ wave1DExactSol_dirichlet_bc (by norm_num) ht.1 (by linarith [ht.2]),
    hΦ₁, hVb₁, hOrth₁, isSymplecticMap_qmclMap 0 0 hΦ₁ hOrth₁,
    qmclMap_injective 0 0 hΦ₁ hOrth₁,
    fun yRed hy ↦ ⟨smg_qmcl_iff_canonicalHam 0 0 hΦ₁ hOrth₁ hDiff1 hy,
      fun hSMG t ↦ hamErrorLin_qmclMap_eq_zero 0 0 hΦ₁ hOrth₁ hDiff1 hy hSMG t⟩,
    fun Vbarp₁ yRed ↦ trace_jacobian_galerkinBQRomVec_sepQuad_eq_zero
      (isSymm_wave1DHq 2048 (1 / 2049) (1 / 2)) (isSymm_wave1DHp 2048) 0 0 Φ₁ Vbarq₁ Vbarp₁ yRed,
    ⟨by norm_num, by norm_num⟩, hΦ₂, hVb₂, hOrth₂,
    isSymplecticMap_qmclMap 0 0 hΦ₂ hOrth₂, qmclMap_injective 0 0 hΦ₂ hOrth₂,
    fun yRed hy hSMG t ↦ hamErrorLin_qmclMap_eq_zero 0 0 hΦ₂ hOrth₂ hDiff2 hy hSMG t⟩

end JointNonVacuity

end Papers.arxiv_2305_15490
