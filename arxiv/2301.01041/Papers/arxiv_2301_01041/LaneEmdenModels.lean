module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Werner M. Seiler, Matthias Seiss, "On the
   Numerical Integration of Singular Initial and Boundary Value Problems for Generalised
   Lane-Emden and Thomas-Fermi Equations", arXiv:2301.01041, https://arxiv.org/abs/2301.01041.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2301_01041.LaneEmdenGeometry
public import TauCeti.Analysis.Calculus.Hadamard

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Lane–Emden Astrophysical Polytropes and Radial Green's Operator

This module formalizes under standard Lean axioms the scalar generalised Lane–Emden initial and
boundary value formulations, astrophysical polytropes (Section 3.2.1), and the radial Green's
operator `radialSlopeOp` / `radialBVPOp` with global $C^2(\mathbb{R})$ regularity from Seiler and
Seiss (`arXiv:2301.01041v2`).

## Main declarations

* `Papers.arxiv_2301_01041.IsScalarLaneEmdenIVPSol`,
  `Papers.arxiv_2301_01041.IsScalarLaneEmdenBVPSol`,
  `Papers.arxiv_2301_01041.centralToMeanDensityRatio`.
* `Papers.arxiv_2301_01041.laneEmdenPolyZero`, `Papers.arxiv_2301_01041.contDiff_sinc`,
  `Papers.arxiv_2301_01041.laneEmdenPolyOne_exact`,
  `Papers.arxiv_2301_01041.laneEmdenPolyFive`,
  `Papers.arxiv_2301_01041.laneEmdenCylZero`,
  `Papers.arxiv_2301_01041.exists_unique_realPolytrope_IVP`.
* `Papers.arxiv_2301_01041.radialSlopeOp`, `Papers.arxiv_2301_01041.radialBVPOp`,
  `Papers.arxiv_2301_01041.contDiff_two_radialBVPOp`.

## Source correspondence

* Section 3.2.1, lines 517–600 (`eq:sle`, `eq:sleic`, `eq:slebc`, `tab:polytrope`): scalar
  generalised Lane–Emden equations, astrophysical polytropes, exact solutions for $n = 0, 1, 5$
  ($N = 3$) and $n = 0$ ($N = 2$), first zero $\xi_1$, and central-to-mean density ratio
  $r = -\xi_1 / (3 u'(\xi_1))$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01041

open Filter intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal

/-! ### 1. General Scalar Lane–Emden IVP and BVP Formulations -/

/-- Solution predicate on a domain $I \subseteq \mathbb{R}$ for the scalar generalised Lane–Emden
initial value problem $u''(x) + \frac{m}{x} u'(x) = f(x, u(x))$ ($x \in I \setminus \{0\}$) with
$u(0) = u_0$ and $u'(0) = 0$. -/
def IsScalarLaneEmdenIVPSol (m u₀ : ℝ) (f : ℝ × ℝ → ℝ) (I : Set ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = u₀ ∧ deriv u 0 = 0 ∧
    ∀ x ∈ I, x ≠ 0 →
      DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
        deriv (deriv u) x + m / x * deriv u x = f (x, u x)

/-- Definitional unfolding of `IsScalarLaneEmdenIVPSol`. -/
theorem isScalarLaneEmdenIVPSol_def (m u₀ : ℝ) (f : ℝ × ℝ → ℝ) (I : Set ℝ) (u : ℝ → ℝ) :
    IsScalarLaneEmdenIVPSol m u₀ f I u =
      (u 0 = u₀ ∧ deriv u 0 = 0 ∧
        ∀ x ∈ I, x ≠ 0 →
          DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
            deriv (deriv u) x + m / x * deriv u x = f (x, u x)) := rfl

/-- Classical solution predicate on $[0, 1]$ for the scalar generalised Lane–Emden boundary value
problem $u''(x) + \frac{m}{x} u'(x) = f(x, u(x))$ ($x \in (0, 1]$) with singular symmetry
condition $u'(0) = 0$ and right boundary condition $\alpha u(1) + \beta u'(1) = \gamma$. -/
def IsScalarLaneEmdenBVPSol (m α β γ : ℝ) (f : ℝ × ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc 0 1) ∧
    ContinuousOn (deriv u) (Icc 0 1) ∧
    deriv u 0 = 0 ∧
    α * u 1 + β * deriv u 1 = γ ∧
    ∀ x ∈ Ioc (0 : ℝ) 1,
      DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
        deriv (deriv u) x + m / x * deriv u x = f (x, u x)

/-- Definitional unfolding of `IsScalarLaneEmdenBVPSol`. -/
theorem isScalarLaneEmdenBVPSol_def (m α β γ : ℝ) (f : ℝ × ℝ → ℝ) (u : ℝ → ℝ) :
    IsScalarLaneEmdenBVPSol m α β γ f u =
      (ContinuousOn u (Icc 0 1) ∧
        ContinuousOn (deriv u) (Icc 0 1) ∧
        deriv u 0 = 0 ∧
        α * u 1 + β * deriv u 1 = γ ∧
        ∀ x ∈ Ioc (0 : ℝ) 1,
          DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
            deriv (deriv u) x + m / x * deriv u x = f (x, u x)) := rfl

/-- Astrophysical central-to-mean density ratio $r = -\xi_1 / (3 u'(\xi_1))$ evaluated at the
first positive zero $\xi_1$ of a spherical polytrope $u$. -/
noncomputable def centralToMeanDensityRatio (u : ℝ → ℝ) (ξ₁ : ℝ) : ℝ :=
  -ξ₁ / (3 * deriv u ξ₁)

/-- Definitional unfolding of `centralToMeanDensityRatio`. -/
theorem centralToMeanDensityRatio_def (u : ℝ → ℝ) (ξ₁ : ℝ) :
    centralToMeanDensityRatio u ξ₁ = -ξ₁ / (3 * deriv u ξ₁) := rfl

/-- Bridge from `exists_unique_contDiffOn_scalarLaneEmdenIVP` to `IsScalarLaneEmdenIVPSol` for
any singular exponent $m > 0$ (corresponding to space dimension $N = m + 1 > 1$). -/
theorem exists_unique_contDiffOn_isScalarLaneEmdenIVPSol {m u₀ : ℝ} {f : ℝ × ℝ → ℝ}
    {Uf : Set (ℝ × ℝ)} (hm : 0 < m) (hUf : IsOpen Uf) (hu₀ : (0, u₀) ∈ Uf)
    (hf : ContDiffOn ℝ ∞ f Uf) :
    ∃ r > 0, ∃ u : ℝ → ℝ,
      ContDiff ℝ ∞ u ∧
      IsScalarLaneEmdenIVPSol m u₀ f (Ioo (-r) r) u ∧
      deriv (deriv u) 0 = f (0, u₀) / (m + 1) ∧
      (∀ x ∈ Ioo (-r) r, x * deriv (deriv u) x + m * deriv u x = x * f (x, u x)) ∧
      (∀ u' : ℝ → ℝ, ContDiffAt ℝ 2 u' 0 → u' 0 = u₀ → deriv u' 0 = 0 →
        (∀ᶠ x in 𝓝 (0 : ℝ), x * deriv (deriv u') x + m * deriv u' x = x * f (x, u' x)) →
        u' =ᶠ[𝓝 (0 : ℝ)] u) := by
  have hN : 1 < m + 1 := by linarith
  have hsub : (m + 1) - 1 = m := by ring
  obtain ⟨r, hr, u, hu_sm, -, hu0, hdu0, hddu0, hu_le, hu_div, hu_uniq, -⟩ :=
    exists_unique_contDiffOn_scalarLaneEmdenIVP hN hUf hu₀ hf
  rw [hsub] at hu_le hu_div hu_uniq
  refine ⟨r, hr, u, hu_sm, ⟨hu0, hdu0, fun x hx hx0 ↦
    ⟨hu_sm.differentiable (by simp) x, (hu_sm.iterate_deriv 1).differentiable (by simp) x,
      hu_div x hx hx0⟩⟩, hddu0, hu_le, hu_uniq⟩

/-! ### 2. Astrophysical Polytropes and Exact Closed-Form Solutions -/

/-- Integer-exponent polytropic reaction $f(x, u) = -u^n$. -/
def polytropicReaction (n : ℕ) (p : ℝ × ℝ) : ℝ := -p.2 ^ n

/-- Definitional unfolding of `polytropicReaction`. -/
theorem polytropicReaction_def (n : ℕ) (p : ℝ × ℝ) :
    polytropicReaction n p = -p.2 ^ n := rfl

/-- Real-exponent polytropic reaction $f(x, u) = -u^n$ (`Real.rpow`) for arbitrary real polytropic
indices $n \in \mathbb{R}$ (such as the physical range $0 \le n < 5$). -/
noncomputable def polytropicReactionR (n : ℝ) (p : ℝ × ℝ) : ℝ := -p.2 ^ n

/-- Definitional unfolding of `polytropicReactionR`. -/
theorem polytropicReactionR_def (n : ℝ) (p : ℝ × ℝ) :
    polytropicReactionR n p = -p.2 ^ n := rfl

/-- Smooth local existence and $C^2$-germ uniqueness for the generalised Lane–Emden equation with
arbitrary real polytropic index $n \in \mathbb{R}$ ($N > 1$) at any positive central density
$u_0 > 0$ (in particular $u_0 = 1$, $0 \le n < 5$, and $(N, n) = (2, 2)$). -/
theorem exists_unique_realPolytrope_IVP {N n u₀ : ℝ} (hN : 1 < N) (hu₀ : 0 < u₀) :
    ∃ r > 0, ∃ u : ℝ → ℝ,
      ContDiff ℝ ∞ u ∧
      (∀ x ∈ Ioo (-r) r, 0 < u x) ∧
      IsScalarLaneEmdenIVPSol (N - 1) u₀ (polytropicReactionR n) (Ioo (-r) r) u ∧
      deriv (deriv u) 0 = -(u₀ ^ n) / N ∧
      (∀ x ∈ Ioo (-r) r, x * deriv (deriv u) x + (N - 1) * deriv u x = -x * (u x) ^ n) ∧
      (∀ u' : ℝ → ℝ, ContDiffAt ℝ 2 u' 0 → u' 0 = u₀ → deriv u' 0 = 0 →
        (∀ᶠ x in 𝓝 (0 : ℝ),
          x * deriv (deriv u') x + (N - 1) * deriv u' x = -x * (u' x) ^ n) →
        u' =ᶠ[𝓝 (0 : ℝ)] u) := by
  let Upos : Set (ℝ × ℝ) := {p | 0 < p.2}
  have hU_open : IsOpen Upos := isOpen_lt continuous_const continuous_snd
  have h0_mem : ((0 : ℝ), u₀) ∈ Upos := hu₀
  have hf_sm : ContDiffOn ℝ ∞ (polytropicReactionR n) Upos :=
    (contDiff_snd.contDiffOn.rpow_const_of_ne fun _ hp ↦ ne_of_gt hp).neg
  obtain ⟨r₁, hr₁, u, hu_sm, -, hu0, hdu0, hddu0, hu_le, hu_div, hu_uniq, -⟩ :=
    exists_unique_contDiffOn_scalarLaneEmdenIVP hN hU_open h0_mem hf_sm
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hu_sm.continuous.continuousAt (x := 0))
    (u₀ / 2) (half_pos hu₀)
  let r : ℝ := min r₁ δ
  have hr : 0 < r := lt_min hr₁ hδ
  have hsub : Ioo (-r) r ⊆ Ioo (-r₁) r₁ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hu_pos : ∀ x ∈ Ioo (-r) r, 0 < u x := by
    intro x hx
    have hlt : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right r₁ δ)) hx.1,
        hx.2.trans_le (min_le_right r₁ δ)⟩
    have hd := hball hlt
    rw [Real.dist_eq, hu0] at hd
    linarith [(abs_lt.mp hd).1]
  refine ⟨r, hr, u, hu_sm, hu_pos, ⟨hu0, hdu0, fun x hx hx0 ↦
    ⟨hu_sm.differentiable (by simp) x, (hu_sm.iterate_deriv 1).differentiable (by simp) x,
      hu_div x (hsub hx) hx0⟩⟩, ?_, ?_, ?_⟩
  · simpa [polytropicReactionR] using hddu0
  · intro x hx
    simpa [polytropicReactionR, mul_neg] using hu_le x (hsub hx)
  · intro u' hu'2 hu'0 hdu'0 hu'ode
    refine hu_uniq u' hu'2 hu'0 hdu'0 ?_
    filter_upwards [hu'ode] with x hx
    simpa [polytropicReactionR, mul_neg] using hx

/-- Exact spherical polytrope $u_0(x) = 1 - x^2 / 6$ for $N = 3$, $n = 0$. -/
noncomputable def laneEmdenPolyZero (x : ℝ) : ℝ := 1 - x ^ 2 / 6

/-- Definitional unfolding of `laneEmdenPolyZero`. -/
theorem laneEmdenPolyZero_def (x : ℝ) : laneEmdenPolyZero x = 1 - x ^ 2 / 6 := rfl

/-- Exact global properties of the $N = 3, n = 0$ polytrope $u(x) = 1 - x^2 / 6$: global
smoothness, solution of $u'' + \frac{2}{x} u' = -1$, first positive zero $\xi_1 = \sqrt{6}$,
positivity on $[0, \sqrt{6})$, and central-to-mean density ratio $r = 1$. -/
theorem laneEmdenPolyZero_exact :
    ContDiff ℝ ∞ laneEmdenPolyZero ∧
      IsScalarLaneEmdenIVPSol 2 1 (polytropicReaction 0) univ laneEmdenPolyZero ∧
      deriv (deriv laneEmdenPolyZero) 0 = -1 / 3 ∧
      (∀ x : ℝ, x * deriv (deriv laneEmdenPolyZero) x + 2 * deriv laneEmdenPolyZero x = -x) ∧
      laneEmdenPolyZero (Real.sqrt 6) = 0 ∧
      (∀ x ∈ Ico (0 : ℝ) (Real.sqrt 6), 0 < laneEmdenPolyZero x) ∧
      centralToMeanDensityRatio laneEmdenPolyZero (Real.sqrt 6) = 1 := by
  have hsm : ContDiff ℝ ∞ laneEmdenPolyZero :=
    contDiff_const.sub ((contDiff_id.pow 2).div_const 6)
  have hd1 : deriv laneEmdenPolyZero = fun x ↦ -x / 3 := by
    ext x
    have h : HasDerivAt laneEmdenPolyZero (0 - 2 * x ^ (2 - 1) / 6) x :=
      (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 6)
    rw [h.deriv]; ring
  have hd2 : deriv (deriv laneEmdenPolyZero) = fun _ ↦ -1 / 3 := by
    rw [hd1]; ext x
    exact (((hasDerivAt_id x).neg.div_const 3).congr_deriv (by ring)).deriv
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨hsm, ⟨by simp [laneEmdenPolyZero], by simp [hd1], fun x _ hx0 ↦
    ⟨hsm.differentiable (by simp) x, (hsm.iterate_deriv 1).differentiable (by simp) x, ?_⟩⟩,
    by simp [hd2], fun x ↦ by simp [hd1]; ring, ?_, ?_, ?_⟩
  · rw [hd1, polytropicReaction_def]
    change deriv (fun y : ℝ ↦ -y / 3) x + 2 / x * (-x / 3) = -(laneEmdenPolyZero x ^ (0 : ℕ))
    have hdx : deriv (fun y : ℝ ↦ -y / 3) x = -1 / 3 :=
      (((hasDerivAt_id x).neg.div_const 3).congr_deriv (by ring)).deriv
    rw [hdx, pow_zero]; field_simp [hx0]; ring
  · simp [laneEmdenPolyZero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  · intro x hx
    have hsq : x ^ 2 < 6 := by
      calc x ^ 2 < (Real.sqrt 6) ^ 2 := sq_lt_sq' (by linarith [hx.1]) hx.2
        _ = 6 := Real.sq_sqrt (by norm_num)
    simp only [laneEmdenPolyZero]; linarith
  · rw [centralToMeanDensityRatio_def, hd1]
    field_simp [hs6_pos.ne']

/-- Smoothness (`ContDiff ℝ ∞`) of `Real.sinc` across the removable singularity at $x = 0$,
established via Hadamard's integral remainder factorization of `Real.sin`. -/
theorem contDiff_sinc : ContDiff ℝ ∞ Real.sinc := by
  have hhad : Real.sinc = fun x : ℝ ↦ hadamardFactor Real.sin 0 x 1 := by
    ext x
    by_cases hx : x = 0
    · subst hx
      rw [Real.sinc_zero, hadamardFactor_self, fderiv_eq_smul_deriv]
      simp [Real.deriv_sin]
    · have hsub :=
        ContDiff.sub_eq_hadamardFactor_apply Real.sin (Real.contDiff_sin.of_le le_top) 0 x
      have hlin : hadamardFactor Real.sin 0 x (x - 0) = x * hadamardFactor Real.sin 0 x 1 := by
        simpa [sub_zero] using (hadamardFactor Real.sin 0 x).map_smul x (1 : ℝ)
      rw [Real.sin_zero, sub_zero, hlin] at hsub
      rw [Real.sinc_of_ne_zero hx, hsub, mul_div_cancel_left₀ _ hx]
  rw [hhad]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
    (ContDiff.contDiff_hadamardFactor Real.sin Real.contDiff_sin 0)

private lemma mul_sinc_eq_sin (x : ℝ) : x * Real.sinc x = Real.sin x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

/-- Exact global properties of the $N = 3, n = 1$ polytrope $u(x) = \mathrm{sinc}(x)$: global
smoothness, solution of $u'' + \frac{2}{x} u' = -u$, first positive zero $\xi_1 = \pi$, positivity
on $[0, \pi)$, slope $u'(\pi) = -1 / \pi$, and central-to-mean density ratio $r = \pi^2 / 3$. -/
theorem laneEmdenPolyOne_exact :
    ContDiff ℝ ∞ Real.sinc ∧
      IsScalarLaneEmdenIVPSol 2 1 (polytropicReaction 1) univ Real.sinc ∧
      deriv (deriv Real.sinc) 0 = -1 / 3 ∧
      (∀ x : ℝ, x * deriv (deriv Real.sinc) x + 2 * deriv Real.sinc x = -x * Real.sinc x) ∧
      Real.sinc Real.pi = 0 ∧
      (∀ x ∈ Ico (0 : ℝ) Real.pi, 0 < Real.sinc x) ∧
      deriv Real.sinc Real.pi = -1 / Real.pi ∧
      centralToMeanDensityRatio Real.sinc Real.pi = Real.pi ^ 2 / 3 := by
  have hsm := contDiff_sinc
  have hd_prod1 (x : ℝ) : Real.sinc x + x * deriv Real.sinc x = Real.cos x := by
    have hlhs : HasDerivAt (fun t : ℝ ↦ t * Real.sinc t)
        (1 * Real.sinc x + x * deriv Real.sinc x) x :=
      (hasDerivAt_id x).mul (hsm.differentiable (by simp) x).hasDerivAt
    have hrhs : HasDerivAt (fun t : ℝ ↦ t * Real.sinc t) (Real.cos x) x := by
      simpa only [mul_sinc_eq_sin] using Real.hasDerivAt_sin x
    linarith [hlhs.unique hrhs]
  have hd_prod2 (x : ℝ) :
      2 * deriv Real.sinc x + x * deriv (deriv Real.sinc) x = -Real.sin x := by
    have hlhs : HasDerivAt (fun t : ℝ ↦ Real.sinc t + t * deriv Real.sinc t)
        (deriv Real.sinc x + (1 * deriv Real.sinc x + x * deriv (deriv Real.sinc) x)) x :=
      (hsm.differentiable (by simp) x).hasDerivAt.add
        ((hasDerivAt_id x).mul ((hsm.iterate_deriv 1).differentiable (by simp) x).hasDerivAt)
    have hrhs : HasDerivAt (fun t : ℝ ↦ Real.sinc t + t * deriv Real.sinc t) (-Real.sin x) x := by
      simpa only [hd_prod1] using Real.hasDerivAt_cos x
    linarith [hlhs.unique hrhs]
  have hds0 : deriv Real.sinc 0 = 0 := by
    have h0 := hd_prod2 0; simp at h0; linarith
  have hdds0 : deriv (deriv Real.sinc) 0 = -1 / 3 := by
    have hlhs : HasDerivAt (fun t : ℝ ↦ 2 * deriv Real.sinc t + t * deriv (deriv Real.sinc) t)
        (2 * deriv (deriv Real.sinc) 0 +
          (1 * deriv (deriv Real.sinc) 0 + 0 * deriv (deriv (deriv Real.sinc)) 0)) 0 :=
      (((hsm.iterate_deriv 1).differentiable (by simp) 0).hasDerivAt.const_mul 2).add
        ((hasDerivAt_id 0).mul ((hsm.iterate_deriv 2).differentiable (by simp) 0).hasDerivAt)
    have hrhs : HasDerivAt (fun t : ℝ ↦ 2 * deriv Real.sinc t + t * deriv (deriv Real.sinc) t)
        (-Real.cos 0) 0 := by
      have hn : HasDerivAt (fun t : ℝ ↦ -Real.sin t) (-Real.cos 0) 0 :=
        (Real.hasDerivAt_sin 0).neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      simpa only [hd_prod2] using hn
    have heq := hlhs.unique hrhs
    rw [Real.cos_zero] at heq; linarith
  have hsemi (x : ℝ) :
      x * deriv (deriv Real.sinc) x + 2 * deriv Real.sinc x = -x * Real.sinc x := by
    have h2 := hd_prod2 x
    rw [← mul_sinc_eq_sin x] at h2; linarith
  have hsinc_pi : Real.sinc Real.pi = 0 := by
    rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
  have hderiv_pi : deriv Real.sinc Real.pi = -1 / Real.pi := by
    have h1 := hd_prod1 Real.pi
    rw [hsinc_pi, zero_add, Real.cos_pi] at h1
    exact eq_div_of_mul_eq Real.pi_ne_zero (by linarith)
  refine ⟨hsm, ⟨Real.sinc_zero, hds0, fun x _ hx0 ↦
    ⟨hsm.differentiable (by simp) x, (hsm.iterate_deriv 1).differentiable (by simp) x, ?_⟩⟩,
    hdds0, hsemi, hsinc_pi, ?_, hderiv_pi, ?_⟩
  · apply mul_left_cancel₀ hx0
    calc x * (deriv (deriv Real.sinc) x + 2 / x * deriv Real.sinc x)
        = x * deriv (deriv Real.sinc) x + x * (2 / x) * deriv Real.sinc x := by ring
      _ = x * deriv (deriv Real.sinc) x + 2 * deriv Real.sinc x := by rw [mul_div_cancel₀ _ hx0]
      _ = -x * Real.sinc x := hsemi x
      _ = x * polytropicReaction 1 (x, Real.sinc x) := by simp [polytropicReaction]
  · intro x hx
    exact Real.sinc_pos (by rw [abs_of_nonneg hx.1]; exact hx.2)
  · rw [centralToMeanDensityRatio_def, hderiv_pi]
    field_simp [Real.pi_ne_zero]

/-- Exact Schuster–Emden spherical polytrope $u_5(x) = (1 + x^2 / 3)^{-1 / 2}$ for $N = 3$,
$n = 5$. -/
noncomputable def laneEmdenPolyFive (x : ℝ) : ℝ :=
  (1 + x ^ 2 / 3) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `laneEmdenPolyFive`. -/
theorem laneEmdenPolyFive_def (x : ℝ) :
    laneEmdenPolyFive x = (1 + x ^ 2 / 3) ^ (-(1 / 2 : ℝ)) := rfl

/-- Exact global properties of the $N = 3, n = 5$ polytrope $u(x) = (1 + x^2 / 3)^{-1/2}$: global
smoothness, solution of $u'' + \frac{2}{x} u' = -u^5$, initial curvature $-1 / 3$, and strict
positivity across all of $\mathbb{R}$ (hence absence of any finite positive zero). -/
theorem laneEmdenPolyFive_exact :
    ContDiff ℝ ∞ laneEmdenPolyFive ∧
      IsScalarLaneEmdenIVPSol 2 1 (polytropicReaction 5) univ laneEmdenPolyFive ∧
      deriv (deriv laneEmdenPolyFive) 0 = -1 / 3 ∧
      (∀ x : ℝ,
        x * deriv (deriv laneEmdenPolyFive) x + 2 * deriv laneEmdenPolyFive x =
          -x * (laneEmdenPolyFive x) ^ 5) ∧
      (∀ x : ℝ, 0 < laneEmdenPolyFive x) ∧
      ¬ ∃ ξ > 0, laneEmdenPolyFive ξ = 0 := by
  let q : ℝ → ℝ := fun x ↦ 1 + x ^ 2 / 3
  have hq_pos (x : ℝ) : 0 < q x := by dsimp [q]; positivity
  have hq_sm : ContDiff ℝ ∞ q := contDiff_const.add ((contDiff_id.pow 2).div_const 3)
  have hsm : ContDiff ℝ ∞ laneEmdenPolyFive :=
    hq_sm.rpow_const_of_ne fun x ↦ (hq_pos x).ne'
  have hq_d (x : ℝ) : HasDerivAt q (2 * x / 3) x :=
    ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 3)).congr_deriv (by ring)
  have hd1 (x : ℝ) :
      HasDerivAt laneEmdenPolyFive (-(x / 3) * (q x) ^ (-(3 / 2 : ℝ))) x := by
    have hr := (hq_d x).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (hq_pos x).ne')
    exact hr.congr_deriv (by
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring)
  have hd1_eq : deriv laneEmdenPolyFive = fun x ↦ -(x / 3) * (q x) ^ (-(3 / 2 : ℝ)) :=
    funext fun x ↦ (hd1 x).deriv
  have hd2 (x : ℝ) :
      HasDerivAt (deriv laneEmdenPolyFive)
        (-(1 / 3 : ℝ) * (q x) ^ (-(3 / 2 : ℝ)) +
          (x ^ 2 / 3) * (q x) ^ (-(5 / 2 : ℝ))) x := by
    rw [hd1_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t / 3)) (-(1 / 3 : ℝ)) x :=
      ((hasDerivAt_id x).div_const 3).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (q t) ^ (-(3 / 2 : ℝ)))
        (-(3 / 2 : ℝ) * (q x) ^ (-(5 / 2 : ℝ)) * (2 * x / 3)) x := by
      refine ((hq_d x).rpow_const (Or.inl (hq_pos x).ne')).congr_deriv ?_
      rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring
    exact (h1.mul h2).congr_deriv (by ring)
  have hpow5 (x : ℝ) : (laneEmdenPolyFive x) ^ 5 = (q x) ^ (-(5 / 2 : ℝ)) := by
    rw [laneEmdenPolyFive_def, ← Real.rpow_natCast _ 5, ← Real.rpow_mul (hq_pos x).le]
    norm_num
  have hsemi (x : ℝ) :
      x * deriv (deriv laneEmdenPolyFive) x + 2 * deriv laneEmdenPolyFive x =
        -x * (laneEmdenPolyFive x) ^ 5 := by
    rw [(hd2 x).deriv, (hd1 x).deriv, hpow5 x]
    have hsplit : (q x) ^ (-(3 / 2 : ℝ)) = (q x) ^ (-(5 / 2 : ℝ)) * q x := by
      rw [show -(3 / 2 : ℝ) = -(5 / 2 : ℝ) + 1 by norm_num, Real.rpow_add (hq_pos x),
        Real.rpow_one]
    rw [hsplit]; dsimp [q]; ring
  have hpos (x : ℝ) : 0 < laneEmdenPolyFive x := Real.rpow_pos_of_pos (hq_pos x) _
  refine ⟨hsm, ⟨by norm_num [laneEmdenPolyFive], by simp [hd1_eq], fun x _ hx0 ↦
    ⟨hsm.differentiable (by simp) x, (hsm.iterate_deriv 1).differentiable (by simp) x, ?_⟩⟩,
    by rw [(hd2 0).deriv]; norm_num [q], hsemi, hpos, ?_⟩
  · apply mul_left_cancel₀ hx0
    calc x * (deriv (deriv laneEmdenPolyFive) x + 2 / x * deriv laneEmdenPolyFive x)
        = x * deriv (deriv laneEmdenPolyFive) x + x * (2 / x) * deriv laneEmdenPolyFive x := by
            ring
      _ = x * deriv (deriv laneEmdenPolyFive) x + 2 * deriv laneEmdenPolyFive x := by
            rw [mul_div_cancel₀ _ hx0]
      _ = -x * (laneEmdenPolyFive x) ^ 5 := hsemi x
      _ = x * polytropicReaction 5 (x, laneEmdenPolyFive x) := by simp [polytropicReaction]
  · rintro ⟨ξ, -, h0⟩
    exact (hpos ξ).ne' h0

/-- Exact cylindrical polytrope $u(x) = 1 - x^2 / 4$ for $N = 2$ ($m = 1$), $n = 0$. -/
noncomputable def laneEmdenCylZero (x : ℝ) : ℝ := 1 - x ^ 2 / 4

/-- Definitional unfolding of `laneEmdenCylZero`. -/
theorem laneEmdenCylZero_def (x : ℝ) : laneEmdenCylZero x = 1 - x ^ 2 / 4 := rfl

/-- Exact global properties of the cylindrical $N = 2, n = 0$ polytrope $u(x) = 1 - x^2 / 4$:
global smoothness, solution of $u'' + \frac{1}{x} u' = -1$, initial curvature $-1 / 2$, first
positive zero $\xi_1 = 2$, and positivity on $[0, 2)$. -/
theorem laneEmdenCylZero_exact :
    ContDiff ℝ ∞ laneEmdenCylZero ∧
      IsScalarLaneEmdenIVPSol 1 1 (polytropicReaction 0) univ laneEmdenCylZero ∧
      deriv (deriv laneEmdenCylZero) 0 = -1 / 2 ∧
      laneEmdenCylZero 2 = 0 ∧
      ∀ x ∈ Ico (0 : ℝ) 2, 0 < laneEmdenCylZero x := by
  have hsm : ContDiff ℝ ∞ laneEmdenCylZero :=
    contDiff_const.sub ((contDiff_id.pow 2).div_const 4)
  have hd1 : deriv laneEmdenCylZero = fun x ↦ -x / 2 := by
    ext x
    have h : HasDerivAt laneEmdenCylZero (0 - 2 * x ^ (2 - 1) / 4) x :=
      (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 4)
    rw [h.deriv]; ring
  have hd2 : deriv (deriv laneEmdenCylZero) = fun _ ↦ -1 / 2 := by
    rw [hd1]; ext x
    exact (((hasDerivAt_id x).neg.div_const 2).congr_deriv (by ring)).deriv
  refine ⟨hsm, ⟨by norm_num [laneEmdenCylZero], by simp [hd1], fun x _ hx0 ↦
    ⟨hsm.differentiable (by simp) x, (hsm.iterate_deriv 1).differentiable (by simp) x, ?_⟩⟩,
    by simp [hd2], by norm_num [laneEmdenCylZero], ?_⟩
  · rw [hd1, polytropicReaction_def]
    change deriv (fun y : ℝ ↦ -y / 2) x + 1 / x * (-x / 2) = -(laneEmdenCylZero x ^ (0 : ℕ))
    have hdx : deriv (fun y : ℝ ↦ -y / 2) x = -1 / 2 :=
      (((hasDerivAt_id x).neg.div_const 2).congr_deriv (by ring)).deriv
    rw [hdx, pow_zero]; field_simp [hx0]; ring
  · intro x hx
    have hsq : x ^ 2 < 4 := by nlinarith [hx.1, hx.2]
    simp only [laneEmdenCylZero]; linarith

/-! ### 3. Radial Green's Operator and $C^2(\mathbb{R})$ Regularity -/

/-- Radial first-derivative integral operator
$A(g)(x) = x \int_0^1 t^2 g(x t)\,dt$ solving $(x^2 A(g)(x))' = x^2 g(x)$ with $A(g)(0) = 0$. -/
noncomputable def radialSlopeOp (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * segmentAverage (fun t ↦ t ^ 2) g 0 x

/-- Definitional unfolding of `radialSlopeOp`. -/
theorem radialSlopeOp_def (g : ℝ → ℝ) (x : ℝ) :
    radialSlopeOp g x = x * segmentAverage (fun t ↦ t ^ 2) g 0 x := rfl

/-- Evaluation of `radialSlopeOp` at $x = 0$. -/
@[simp, grind =]
theorem radialSlopeOp_zero (g : ℝ → ℝ) : radialSlopeOp g 0 = 0 := by
  simp [radialSlopeOp]

/-- Radial BVP Green's operator for $u'' + \frac{2}{x} u' = g(x)$ with $u'(0) = 0$ and
$\alpha u(1) + \beta u'(1) = \gamma$:
$G_{\alpha, \beta, \gamma}(g)(x) = \frac{\gamma}{\alpha} - \frac{\beta}{\alpha} A(g)(1) -
\int_x^1 A(g)(r)\,dr$. -/
noncomputable def radialBVPOp (α β γ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  γ / α - (β / α) * radialSlopeOp g 1 - ∫ r in x..1, radialSlopeOp g r

/-- Definitional unfolding of `radialBVPOp`. -/
theorem radialBVPOp_def (α β γ : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    radialBVPOp α β γ g x =
      γ / α - (β / α) * radialSlopeOp g 1 - ∫ r in x..1, radialSlopeOp g r := rfl

/-- Unfolding of `segmentAverage` to the `[0, 1]` interval integral. -/
lemma segmentAverage_def_eq (w : ℝ → ℝ) (g : ℝ → ℝ) (x v : ℝ) :
    segmentAverage w g x v = ∫ t in (0 : ℝ)..1, w t • g (x + t • v) := by
  rw [congrFun (segmentAverage_eq_integral_Icc w g x) v, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma intervalIntegrable_sq_zero_one :
    IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
  (continuous_pow 2).intervalIntegrable 0 1

private lemma integral_sq_zero_one : ∫ t in (0 : ℝ)..1, t ^ 2 = (1 / 3 : ℝ) := by
  simp [integral_pow]
  norm_num

lemma continuous_segmentAverage_sq {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (segmentAverage (fun t ↦ t ^ 2) g 0) :=
  contDiff_zero.mp ((contDiff_zero.mpr hg).contDiff_segmentAverage
    intervalIntegrable_sq_zero_one 0)

private lemma mul_sq_radialSlopeOp {g : ℝ → ℝ} (x : ℝ) :
    x ^ 2 * radialSlopeOp g x = ∫ s in (0 : ℝ)..x, s ^ 2 * g s := by
  rw [radialSlopeOp_def, segmentAverage_def_eq]
  have hpull : x ^ 2 * (x * ∫ t in (0 : ℝ)..1, t ^ 2 • g (0 + t • x)) =
      x * ∫ t in (0 : ℝ)..1, (fun s ↦ s ^ 2 * g s) (x * t) := by
    calc x ^ 2 * (x * ∫ t in (0 : ℝ)..1, t ^ 2 • g (0 + t • x))
        = x * (x ^ 2 * ∫ t in (0 : ℝ)..1, t ^ 2 * g (x * t)) := by
            simp only [zero_add, smul_eq_mul, mul_comm _ x]; ring
      _ = x * ∫ t in (0 : ℝ)..1, x ^ 2 * (t ^ 2 * g (x * t)) := by
            rw [← intervalIntegral.integral_const_mul]
      _ = x * ∫ t in (0 : ℝ)..1, (x * t) ^ 2 * g (x * t) := by
            congr 2; ext t; ring
  rw [hpull]
  simpa [mul_zero, mul_one] using
    (intervalIntegral.mul_integral_comp_mul_left (f := fun s ↦ s ^ 2 * g s) (a := 0) (b := 1) x)

private lemma hasDerivAt_radialSlopeOp {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (radialSlopeOp g)
      (g x - 2 * segmentAverage (fun t ↦ t ^ 2) g 0 x) x := by
  by_cases hx : x = 0
  · subst hx
    have hcont0 := (continuous_segmentAverage_sq hg).continuousAt (x := 0)
    have hval0 : segmentAverage (fun t ↦ t ^ 2) g 0 0 = g 0 / 3 := by
      rw [segmentAverage_zero, integral_sq_zero_one, smul_eq_mul]; ring
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ segmentAverage (fun s ↦ s ^ 2) g 0 t)
        (𝓝[≠] 0) (𝓝 (g 0 - 2 * segmentAverage (fun s ↦ s ^ 2) g 0 0)) := by
      rw [hval0, show g 0 - 2 * (g 0 / 3) = g 0 / 3 by ring, ← hval0]
      exact hcont0.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [radialSlopeOp, smul_eq_mul, inv_mul_cancel_left₀ ht]
  · have hint : Continuous (fun s : ℝ ↦ s ^ 2 * g s) := (continuous_pow 2).mul hg
    have hd_int : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, s ^ 2 * g s)
        (x ^ 2 * g x) x :=
      (intervalIntegral.integral_hasStrictDerivAt_right
        (hint.intervalIntegrable 0 x) (hint.stronglyMeasurableAtFilter volume (𝓝 x))
        hint.continuousAt).hasDerivAt
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have hpow2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
      (hasDerivAt_pow 2 x).congr_deriv (by ring)
    have hd_quot := hd_int.div hpow2 hx2
    have hev :
        (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, s ^ 2 * g s) / t ^ 2) =ᶠ[𝓝 x] radialSlopeOp g := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t ht
      rw [← mul_sq_radialSlopeOp t, mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)]
    refine (hd_quot.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [← mul_sq_radialSlopeOp x, radialSlopeOp_def]
    field_simp [hx]

/-- Global $C^2(\mathbb{R})$ regularity and exact derivative identities of `radialBVPOp α β γ g`
for every continuous function $g : \mathbb{R} \to \mathbb{R}$ and $\alpha \neq 0$. -/
theorem contDiff_two_radialBVPOp {α β γ : ℝ} (hα : α ≠ 0) {g : ℝ → ℝ} (hg : Continuous g) :
    ContDiff ℝ 2 (radialBVPOp α β γ g) ∧
      deriv (radialBVPOp α β γ g) = radialSlopeOp g ∧
      IsScalarLaneEmdenBVPSol 2 α β γ (fun p ↦ g p.1) (radialBVPOp α β γ g) := by
  have hsl_cont : Continuous (radialSlopeOp g) :=
    continuous_id.mul (continuous_segmentAverage_sq hg)
  have hd_u (x : ℝ) : HasDerivAt (radialBVPOp α β γ g) (radialSlopeOp g x) x := by
    have hint := (intervalIntegral.integral_hasStrictDerivAt_left
      (hsl_cont.intervalIntegrable x 1) (hsl_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hsl_cont.continuousAt).hasDerivAt
    exact ((hasDerivAt_const x (γ / α - (β / α) * radialSlopeOp g 1)).sub hint).congr_deriv
      (by ring)
  have hdu_eq : deriv (radialBVPOp α β γ g) = radialSlopeOp g :=
    funext fun x ↦ (hd_u x).deriv
  have hd2_cont : Continuous (deriv (radialSlopeOp g)) := by
    have heq : deriv (radialSlopeOp g) =
        fun x ↦ g x - 2 * segmentAverage (fun t ↦ t ^ 2) g 0 x :=
      funext fun x ↦ (hasDerivAt_radialSlopeOp hg x).deriv
    rw [heq]
    exact hg.sub (continuous_const.mul (continuous_segmentAverage_sq hg))
  have hsl_c1 : ContDiff ℝ 1 (radialSlopeOp g) :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_radialSlopeOp hg x).differentiableAt, hd2_cont⟩
  have hu_c2 : ContDiff ℝ 2 (radialBVPOp α β γ g) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hd_u x).differentiableAt, by simp, hdu_eq ▸ hsl_c1⟩
  have hbc1 : α * radialBVPOp α β γ g 1 + β * deriv (radialBVPOp α β γ g) 1 = γ := by
    rw [hdu_eq, radialBVPOp_def, intervalIntegral.integral_same, sub_zero]
    field_simp [hα]; ring
  refine ⟨hu_c2, hdu_eq, hu_c2.continuous.continuousOn,
    hdu_eq ▸ hsl_cont.continuousOn, by rw [hdu_eq, radialSlopeOp_zero], hbc1, ?_⟩
  intro x hx
  have hx0 : x ≠ 0 := hx.1.ne'
  refine ⟨(hd_u x).differentiableAt, ?_, ?_⟩
  · rw [hdu_eq]; exact (hasDerivAt_radialSlopeOp hg x).differentiableAt
  · rw [hdu_eq, (hasDerivAt_radialSlopeOp hg x).deriv, radialSlopeOp_def]
    field_simp [hx0]; ring

lemma abs_radialSlopeOp_le {g : ℝ → ℝ} {M : ℝ} (hg : Continuous g) (_ : 0 ≤ M)
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, |g s| ≤ M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |radialSlopeOp g x| ≤ M * x / 3 := by
  rw [radialSlopeOp_def, segmentAverage_def_eq, abs_mul, abs_of_nonneg hx.1]
  have hint_le : |∫ t in (0 : ℝ)..1, t ^ 2 • g (0 + t • x)| ≤ ∫ t in (0 : ℝ)..1, t ^ 2 * M := by
    have hcont_lhs : Continuous (fun t : ℝ ↦ t ^ 2 • g (0 + t • x)) :=
      (continuous_pow 2).smul
        (hg.comp (continuous_const.add (continuous_id.smul continuous_const)))
    have hcont_rhs : Continuous (fun t : ℝ ↦ -(t ^ 2 * M)) :=
      ((continuous_pow 2).mul continuous_const).neg
    have hcont_pos : Continuous (fun t : ℝ ↦ t ^ 2 * M) := (continuous_pow 2).mul continuous_const
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_mono_on zero_le_one
        (hcont_rhs.intervalIntegrable 0 1) (hcont_lhs.intervalIntegrable 0 1) fun t ht ↦ ?_
      have hxt : x * t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hx.1 ht.1, by nlinarith [hx.2, ht.1, ht.2]⟩
      have hb := (abs_le.mp (hbound (x * t) hxt)).1
      simp only [zero_add, smul_eq_mul, mul_comm t x]
      nlinarith [sq_nonneg t]
    · refine intervalIntegral.integral_mono_on zero_le_one
        (hcont_lhs.intervalIntegrable 0 1) (hcont_pos.intervalIntegrable 0 1) fun t ht ↦ ?_
      have hxt : x * t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hx.1 ht.1, by nlinarith [hx.2, ht.1, ht.2]⟩
      have hb := (abs_le.mp (hbound (x * t) hxt)).2
      simp only [zero_add, smul_eq_mul, mul_comm t x]
      exact mul_le_mul_of_nonneg_left hb (sq_nonneg t)
  calc x * |∫ t in (0 : ℝ)..1, t ^ 2 • g (0 + t • x)|
      ≤ x * ∫ t in (0 : ℝ)..1, t ^ 2 * M := mul_le_mul_of_nonneg_left hint_le hx.1
    _ = x * ((∫ t in (0 : ℝ)..1, t ^ 2) * M) := by rw [intervalIntegral.integral_mul_const]
    _ = M * x / 3 := by rw [integral_sq_zero_one]; ring

end Papers.arxiv_2301_01041
