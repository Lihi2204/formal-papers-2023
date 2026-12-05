module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, "Geometrical optics of
   first-passage functionals of random acceleration", arXiv:2302.04029 (v1),
   https://arxiv.org/abs/2302.04029v1, DOI: https://doi.org/10.1103/PhysRevE.107.064122. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2302_04029.ActionAndScaling

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_04029.VariationalDerivation

/-!
# Artificial Relaxation PDE and Lyapunov Energy Decay

This module formalizes the analytical properties of the artificial relaxation PDE
$\partial_\tau X(t, \tau) = -\partial_t^4 X(t, \tau) - n X(t, \tau)^{n-1}$
used in Section III.E (, Eq. ) of `arXiv:2302.04029v1`
(`M6.tex`):

- Steady states ($\partial_\tau X = 0$) coincide with solutions of the Euler-Lagrange equation
  (`relaxation_steadyState_iff_satisfiesEL`).
- Along any positive solution satisfying the stationary boundary conditions $X(0, \tau) = 1$,
  $\partial_t X(0, \tau) = 0$, $X(T, \tau) = 0$, and $\partial_t^2 X(T, \tau_0) = 0$, the
  Lyapunov energy functional $E(\tau) = \int_0^T (\frac{1}{2}(\partial_t^2 X)^2 + X^n)\,dt$
  dissipates at rate $E'(\tau_0) = -\int_0^T (\partial_\tau X(t, \tau_0))^2\,dt \le 0$
  (`hasDerivAt_relaxationEnergy`, `relaxationEnergy_deriv_nonpos`).

## Main declarations

- `Papers.arxiv_2302_04029.relaxationRHS`: right-hand side $-\partial_t^4 X - n X^{n-1}$.
- `Papers.arxiv_2302_04029.relaxationEnergy`: Lyapunov energy functional $E(\tau)$.
- `Papers.arxiv_2302_04029.relaxation_steadyState_iff_satisfiesEL`: steady-state equivalence.
- `Papers.arxiv_2302_04029.hasDerivAt_relaxationEnergy`: exact energy dissipation identity.
- `Papers.arxiv_2302_04029.relaxationEnergy_deriv_nonpos`: non-positivity of $E'(\tau_0)$.

## Source correspondence

Formalizes Section III.E (, Eq. ) of Baruch Meerson,
*Geometrical optics of first-passage functionals of random acceleration*,
`arXiv:2302.04029v1` (`M6.tex`).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2302_04029

open MeasureTheory Set Filter

/-- The right-hand side of the artificial relaxation PDE (Eq. ):
$-\partial_t^4 X(t, \tau) - n X(t, \tau)^{n-1}$. -/
noncomputable def relaxationRHS (n : ℝ) (X : ℝ → ℝ → ℝ) (t tau : ℝ) : ℝ :=
  -(iteratedDeriv 4 (fun s ↦ X s tau) t) - n * (X t tau) ^ (n - 1)

lemma relaxationRHS_def (n : ℝ) (X : ℝ → ℝ → ℝ) (t tau : ℝ) :
    relaxationRHS n X t tau =
      -(iteratedDeriv 4 (fun s ↦ X s tau) t) - n * (X t tau) ^ (n - 1) := rfl

/-- The Lyapunov energy functional for the artificial relaxation PDE:
$E(\tau) = \int_0^T \left(\frac{1}{2}(\partial_t^2 X(t, \tau))^2 + X(t, \tau)^n\right) dt$. -/
noncomputable def relaxationEnergy (n T : ℝ) (X : ℝ → ℝ → ℝ) (tau : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ((iteratedDeriv 2 (fun s ↦ X s tau) t) ^ 2 / 2 + (X t tau) ^ n)

lemma relaxationEnergy_def (n T : ℝ) (X : ℝ → ℝ → ℝ) (tau : ℝ) :
    relaxationEnergy n T X tau =
      ∫ t in (0 : ℝ)..T,
        ((iteratedDeriv 2 (fun s ↦ X s tau) t) ^ 2 / 2 + (X t tau) ^ n) := rfl

/-- Steady-state characterization for the artificial relaxation PDE (Eq. ):
when $\partial_\tau X = -\partial_t^4 X - n X^{n-1}$ on $(0, T)$, stationarity
$\partial_\tau X(\cdot, \tau) = 0$ on $(0, T)$ is equivalent to `SatisfiesEL n T (X · τ)`. -/
theorem relaxation_steadyState_iff_satisfiesEL {n T tau : ℝ} {X : ℝ → ℝ → ℝ}
    (hpde : ∀ t ∈ Ioo 0 T, deriv (fun s ↦ X t s) tau = relaxationRHS n X t tau) :
    (∀ t ∈ Ioo 0 T, deriv (fun s ↦ X t s) tau = 0) ↔ SatisfiesEL n T (fun s ↦ X s tau) := by
  constructor
  · intro h0 t ht
    have h := hpde t ht
    rw [h0 t ht, relaxationRHS_def] at h
    linarith
  · intro hel t ht
    rw [hpde t ht, relaxationRHS_def]
    have h := hel t ht
    linarith

/-- Lyapunov energy identity for the artificial relaxation PDE (Eq. ): along a
positive solution $X(t, \tau)$ (with $X > 0$ on $[0, T)$ and stationary boundary condition
$X(T, \tau) = 0$) satisfying $\partial_\tau X(0, \tau_0) = 0$,
$\partial_t \partial_\tau X(0, \tau_0) = 0$, $\partial_\tau X(T, \tau) = 0$, and
$\partial_t^2 X(T, \tau_0) = 0$, the artificial-time derivative of the energy functional
$E(\tau) = \int_0^T \left(\frac{1}{2}(\partial_t^2 X)^2 + X^n\right) dt$ equals
$-\int_0^T (\partial_\tau X(t, \tau_0))^2\,dt$ for any real exponent $n \in \mathbb{R}$. -/
theorem hasDerivAt_relaxationEnergy {n T tau₀ δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ)
    {X X_tau : ℝ → ℝ → ℝ}
    (hXpos : ∀ t ∈ Ico 0 T, ∀ tau ∈ Icc (tau₀ - δ) (tau₀ + δ), 0 < X t tau)
    (hXT : ∀ tau, X T tau = 0)
    (hXtauT : ∀ tau ∈ Icc (tau₀ - δ) (tau₀ + δ), X_tau T tau = 0)
    (hX_cont : ContinuousOn (fun p : ℝ × ℝ ↦
        (iteratedDeriv 2 (fun s ↦ X s p.2) p.1) ^ 2 / 2 + (X p.1 p.2) ^ n)
      (Icc 0 T ×ˢ Icc (tau₀ - δ) (tau₀ + δ)))
    (hXt_cont : ContinuousOn (fun p : ℝ × ℝ ↦
        iteratedDeriv 2 (fun s ↦ X s p.2) p.1 * iteratedDeriv 2 (fun s ↦ X_tau s p.2) p.1 +
          n * (X p.1 p.2) ^ (n - 1) * X_tau p.1 p.2)
      (Icc 0 T ×ˢ Icc (tau₀ - δ) (tau₀ + δ)))
    (hX_deriv : ∀ t ∈ Ico 0 T, ∀ tau ∈ Icc (tau₀ - δ) (tau₀ + δ),
      HasDerivAt (fun s ↦ X t s) (X_tau t tau) tau)
    (hX2_deriv : ∀ t ∈ Icc 0 T, ∀ tau ∈ Icc (tau₀ - δ) (tau₀ + δ),
      HasDerivAt (fun s ↦ iteratedDeriv 2 (fun r ↦ X r s) t)
        (iteratedDeriv 2 (fun r ↦ X_tau r tau) t) tau)
    (hxC4 : ContDiffOn ℝ 4 (fun s ↦ X s tau₀) (Ioo 0 T))
    (hxcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k (fun s ↦ X s tau₀)) (Icc 0 T))
    (hXtauC2 : ContDiffOn ℝ 2 (fun s ↦ X_tau s tau₀) (Ioo 0 T))
    (hXtaucont : ∀ k ≤ 2, ContinuousOn (iteratedDeriv k (fun s ↦ X_tau s tau₀)) (Icc 0 T))
    (hint4 : IntervalIntegrable
      (fun t ↦ iteratedDeriv 4 (fun s ↦ X s tau₀) t * X_tau t tau₀) volume 0 T)
    (hint_pow : IntervalIntegrable
      (fun t ↦ (X t tau₀) ^ (n - 1) * X_tau t tau₀) volume 0 T)
    (hbc_x0 : X_tau 0 tau₀ = 0)
    (hbc_dx0 : deriv (fun s ↦ X_tau s tau₀) 0 = 0)
    (hbc_ddxT : iteratedDeriv 2 (fun s ↦ X s tau₀) T = 0)
    (hpde : ∀ t ∈ Ioo 0 T, X_tau t tau₀ = relaxationRHS n X t tau₀) :
    HasDerivAt (relaxationEnergy n T X)
      (-(∫ t in (0 : ℝ)..T, (X_tau t tau₀) ^ 2)) tau₀ := by
  let F : ℝ → ℝ → ℝ := fun t tau ↦
    (iteratedDeriv 2 (fun s ↦ X s tau) t) ^ 2 / 2 + (X t tau) ^ n
  let Ft : ℝ → ℝ → ℝ := fun t tau ↦
    iteratedDeriv 2 (fun s ↦ X s tau) t * iteratedDeriv 2 (fun s ↦ X_tau s tau) t +
      n * (X t tau) ^ (n - 1) * X_tau t tau
  have hderiv_int : ∀ t ∈ Icc 0 T, ∀ tau ∈ Icc (tau₀ - δ) (tau₀ + δ),
      HasDerivAt (fun s ↦ F t s) (Ft t tau) tau := by
    intro t ht tau htau
    have h1 : HasDerivAt (fun s ↦ (iteratedDeriv 2 (fun r ↦ X r s) t) ^ 2 / 2)
        (iteratedDeriv 2 (fun r ↦ X r tau) t * iteratedDeriv 2 (fun r ↦ X_tau r tau) t) tau := by
      refine (((hX2_deriv t ht tau htau).pow 2).div_const 2).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun s ↦ (X t s) ^ n) (n * (X t tau) ^ (n - 1) * X_tau t tau) tau := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hconst : (fun s ↦ (X t s) ^ n) = fun _ ↦ (0 : ℝ) ^ n := by
          ext s; rw [hXT s]
        rw [hconst, hXtauT tau htau, mul_zero]
        exact hasDerivAt_const tau ((0 : ℝ) ^ n)
      · have h0 : HasDerivAt (fun u : ℝ ↦ u ^ n) (n * (X t tau) ^ (n - 1)) (X t tau) :=
          Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (hXpos t ⟨ht.1, hlt⟩ tau htau)))
        exact h0.comp tau (hX_deriv t ⟨ht.1, hlt⟩ tau htau)
    exact h1.add h2
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (F := F) (Ft := Ft) (s := fun _ ↦ T) (A := 0) (B := T) (δ := δ) (a := 0) (t₀ := tau₀)
    (s' := 0) hδ hX_cont hXt_cont hderiv_int ⟨le_refl 0, hT⟩
    (Filter.Eventually.of_forall fun _ ↦ ⟨hT, le_refl T⟩) (hasDerivAt_const tau₀ T)
  refine hleib.congr_deriv ?_
  rw [mul_zero, zero_add]
  have hx2c : ContinuousOn (iteratedDeriv 2 (fun s ↦ X s tau₀)) (Icc 0 T) := hxcont 2 (by omega)
  have het2c : ContinuousOn (iteratedDeriv 2 (fun s ↦ X_tau s tau₀)) (Icc 0 T) :=
    hXtaucont 2 (by omega)
  have hint22 : IntervalIntegrable
      (fun t ↦ iteratedDeriv 2 (fun s ↦ X s tau₀) t *
        iteratedDeriv 2 (fun s ↦ X_tau s tau₀) t) volume 0 T :=
    (hx2c.mul het2c).intervalIntegrable_of_Icc hT
  have hint_npow : IntervalIntegrable
      (fun t ↦ n * (X t tau₀) ^ (n - 1) * X_tau t tau₀) volume 0 T := by
    have heq : (fun t ↦ n * (X t tau₀) ^ (n - 1) * X_tau t tau₀) =
        fun t ↦ n * ((X t tau₀) ^ (n - 1) * X_tau t tau₀) := by ext t; ring
    rw [heq]
    exact hint_pow.const_mul n
  have hbc_xT : X_tau T tau₀ = 0 := hXtauT tau₀ ⟨by linarith, by linarith⟩
  have hibp := integral_accel_mul_accel_eq hT hxC4 hxcont hXtauC2 hXtaucont hint4
  rw [hbc_x0, hbc_dx0, hbc_xT, hbc_ddxT] at hibp
  have hibp' : ∫ t in (0 : ℝ)..T,
        iteratedDeriv 2 (fun s ↦ X s tau₀) t * iteratedDeriv 2 (fun s ↦ X_tau s tau₀) t =
      ∫ t in (0 : ℝ)..T, iteratedDeriv 4 (fun s ↦ X s tau₀) t * X_tau t tau₀ := by
    linarith
  have hsum : ∫ t in (0 : ℝ)..T, Ft t tau₀ =
      ∫ t in (0 : ℝ)..T,
        (iteratedDeriv 4 (fun s ↦ X s tau₀) t + n * (X t tau₀) ^ (n - 1)) * X_tau t tau₀ := by
    change ∫ t in (0 : ℝ)..T,
        (iteratedDeriv 2 (fun s ↦ X s tau₀) t * iteratedDeriv 2 (fun s ↦ X_tau s tau₀) t +
          n * (X t tau₀) ^ (n - 1) * X_tau t tau₀) = _
    rw [intervalIntegral.integral_add hint22 hint_npow, hibp',
      ← intervalIntegral.integral_add hint4 hint_npow]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hsum, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  have hT_ae : ∀ᵐ t ∂volume, t ≠ T := ae_iff.mpr (by simp)
  filter_upwards [hT_ae] with t htT ht
  rw [uIoc_of_le hT] at ht
  have ht_oo : t ∈ Ioo 0 T := ⟨ht.1, lt_of_le_of_ne ht.2 htT⟩
  have h := hpde t ht_oo
  rw [relaxationRHS_def] at h
  have hneg : iteratedDeriv 4 (fun s ↦ X s tau₀) t + n * (X t tau₀) ^ (n - 1) =
      -X_tau t tau₀ := by linarith
  rw [hneg]
  ring

/-- Non-positivity of the artificial-time energy dissipation rate:
$\frac{d}{d\tau} E(\tau_0) = -\int_0^T (\partial_\tau X(t, \tau_0))^2\,dt \le 0$. -/
theorem relaxationEnergy_deriv_nonpos {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) :
    -(∫ t in (0 : ℝ)..T, (f t) ^ 2) ≤ 0 := by
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, (f t) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg (f t)
  linarith

end Papers.arxiv_2302_04029
