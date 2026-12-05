module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Ines Aniceto, Daniel
   J. VandenHeuvel, Scott W. McCue, "Locating complex singularities of Burgers' equation using
   exponential asymptotics and transseries", arXiv:2307.10508, https://arxiv.org/abs/2307.10508,
   DOI: https://doi.org/10.1098/rspa.2023.0516. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2307_10508.Formulation

import PaperLib.Analysis.SpecialFunctions.GammaRatio
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Stokes Switching Analysis (`arXiv:2307.10508`, Section 3)

Formalizes Section 3 (Stokes switching analysis) of Lustri, Aniceto, VandenHeuvel, and McCue,
*Locating complex singularities of Burgers' equation using exponential asymptotics and transseries*
(`arXiv:2307.10508`), under standard Lean axioms.

* **Section 3.1**: rescaled inner ODE equivalence (`outerRescaledU`, `rescaledInnerODEResidual`),
  series coefficients `vSeriesCoeff` and terms `vTerm`, recurrence `\eqref{V.recur}`, decay, and
  counterexamples refuting the printed $\epsilon^2, \epsilon^4$ coefficients in
  `\eqref{eq.powerseries}`.
* **Section 3.2**: singulant `stokesSingulant`, prefactor `stokesPrefactor`, gamma shift
  `lateOrderGammaExp`, `vLateOrderTerm`, `\eqref{eq.Vchieq}`, repaired `\eqref{eq.Vprefeq}` (with
  counterexample to the omitted-$G$ printed form), and `\eqref{eq.VLOT2}` singularity order.
* **Section 3.3**: `IsStokesCurveAt`, `IsAntiStokesCurveAt`, algebraic/angular characterizations,
  and sector signs for $\mu > 0$.
* **Section 3.4**: remainder ODE `\eqref{eq.VRN}`, complex Stirling limit, local Stokes multiplier
  limit (refuting unscaled `-r \theta^2 / 2` in place of `-r \vartheta^2 / 2`), Gaussian jump
  integral, and $\epsilon$-cancellation in $U_{\mathrm{exp}}$.

## Formalization Notes
1. Eq. `(18)`: printed $\epsilon^2, \epsilon^4$ coefficients refuted by
   `not_vTerm_one_eq_source_literal` and `not_vTerm_two_eq_source_literal`.
2. Eq. `(21)`: first RHS term omits factor $G$
   (`not_stokesPrefactor_ode_source_literal`).
3. Eq. `(34)` (unlabelled display, line 398): exponent prints $-\frac{r\theta^2}{2}$ instead of
   $-\frac{r\vartheta^2}{2}$ (`not_tendsto_stokesMultiplier_local_source_literal`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10508

open Asymptotics Bornology Filter MeasureTheory Set Topology
open scoped Real

/-! ### 1. Rescaled ODE and Algebraic Power Series (Section 3.1) -/

section PowerSeries

/-- Outer-to-inner rescaled dependent variable $U(\xi) = \epsilon V(\epsilon \xi)$ with
$z = \epsilon \xi$. -/
def outerRescaledU (V : ℂ → ℂ) (ε ξ : ℂ) : ℂ := ε * V (ε * ξ)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.outerRescaledU`. -/
theorem outerRescaledU_def (V : ℂ → ℂ) (ε : ℂ) :
    outerRescaledU V ε = fun ξ ↦ ε * V (ε * ξ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.outerRescaledU`. -/
@[simp, grind =]
theorem outerRescaledU_apply (V : ℂ → ℂ) (ε ξ : ℂ) :
    outerRescaledU V ε ξ = ε * V (ε * ξ) := by rfl

/-- Residual $2\epsilon^2(\mu V'' - V V') + z V' + V$ of the rescaled inner ODE. -/
def rescaledInnerODEResidual (μ ε : ℂ) (V : ℂ → ℂ) (z : ℂ) : ℂ :=
  2 * ε ^ 2 * (μ * deriv (deriv V) z - V z * deriv V z) + z * deriv V z + V z

/-- Explicit defining formula for `Papers.arxiv_2307_10508.rescaledInnerODEResidual`. -/
theorem rescaledInnerODEResidual_def (μ ε : ℂ) (V : ℂ → ℂ) :
    rescaledInnerODEResidual μ ε V = fun z ↦
      2 * ε ^ 2 * (μ * deriv (deriv V) z - V z * deriv V z) + z * deriv V z + V z := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.rescaledInnerODEResidual`. -/
@[simp, grind =]
theorem rescaledInnerODEResidual_apply (μ ε : ℂ) (V : ℂ → ℂ) (z : ℂ) :
    rescaledInnerODEResidual μ ε V z =
      2 * ε ^ 2 * (μ * deriv (deriv V) z - V z * deriv V z) + z * deriv V z + V z := by rfl

/-- Vanishing equivalence for `Papers.arxiv_2307_10508.rescaledInnerODEResidual`. -/
@[grind =]
theorem rescaledInnerODEResidual_eq_zero_iff (μ ε : ℂ) (V : ℂ → ℂ) (z : ℂ) :
    rescaledInnerODEResidual μ ε V z = 0 ↔
      2 * ε ^ 2 * (μ * deriv (deriv V) z - V z * deriv V z) + z * deriv V z + V z = 0 := by rfl

private lemma hasDerivAt_outerRescaledU {V : ℂ → ℂ} {ε ξ : ℂ}
    (hV : DifferentiableAt ℂ V (ε * ξ)) :
    HasDerivAt (outerRescaledU V ε) (ε ^ 2 * deriv V (ε * ξ)) ξ :=
  ((hV.hasDerivAt.comp ξ (by simpa using (hasDerivAt_id ξ).const_mul ε)).const_mul
    ε).congr_deriv (by ring)

private lemma hasDerivAt_deriv_outerRescaledU {V : ℂ → ℂ} {ε ξ : ℂ}
    (hV : ∀ᶠ w in 𝓝 (ε * ξ), DifferentiableAt ℂ V w)
    (hdV : DifferentiableAt ℂ (deriv V) (ε * ξ)) :
    HasDerivAt (deriv (outerRescaledU V ε)) (ε ^ 3 * deriv (deriv V) (ε * ξ)) ξ := by
  have heq : deriv (outerRescaledU V ε) =ᶠ[𝓝 ξ] fun w : ℂ ↦ ε ^ 2 * deriv V (ε * w) := by
    filter_upwards [(continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds hV]
      with w hw
    exact (hasDerivAt_outerRescaledU hw).deriv
  exact (((hdV.hasDerivAt.comp ξ (by simpa using (hasDerivAt_id ξ).const_mul ε)).const_mul
    (ε ^ 2)).congr_of_eventuallyEq heq).congr_deriv (by ring)

/-- Pointwise inner-ODE residual identity under the scaling $U(\xi) = \epsilon V(\epsilon \xi)$. -/
theorem outerRescaledU_odeResidual_eq (μ ε : ℂ) {V : ℂ → ℂ} {ξ : ℂ}
    (hV : ∀ᶠ w in 𝓝 (ε * ξ), DifferentiableAt ℂ V w)
    (hdV : DifferentiableAt ℂ (deriv V) (ε * ξ)) :
    -(1 / 2 : ℂ) * outerRescaledU V ε ξ - ξ / 2 * deriv (outerRescaledU V ε) ξ +
        outerRescaledU V ε ξ * deriv (outerRescaledU V ε) ξ -
        μ * deriv (deriv (outerRescaledU V ε)) ξ =
      -(ε / 2) * rescaledInnerODEResidual μ ε V (ε * ξ) := by
  rw [outerRescaledU_apply, (hasDerivAt_outerRescaledU hV.self_of_nhds).deriv,
    (hasDerivAt_deriv_outerRescaledU hV hdV).deriv, rescaledInnerODEResidual_apply]; ring

/-- Equivalence between the second-order inner similarity ODE for `outerRescaledU V ε` on an
open set $S$ and the rescaled ODE `rescaledInnerODEResidual μ ε V z = 0` on $\epsilon S$ for
$\epsilon \neq 0$. -/
theorem isInnerODESolOn_outerRescaledU_iff {μ ε : ℂ} (hε : ε ≠ 0) {V : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) :
    IsInnerODESolOn μ (outerRescaledU V ε) S ↔
      ∀ z ∈ (fun ξ ↦ ε * ξ) '' S,
        DifferentiableAt ℂ V z ∧ DifferentiableAt ℂ (deriv V) z ∧
          rescaledInnerODEResidual μ ε V z = 0 := by
  have hSmul : IsOpen ((fun ξ ↦ ε * ξ) '' S) := (Homeomorph.mulLeft₀ ε hε).isOpenMap S hS
  rw [isInnerODESolOn_iff]; constructor
  · rintro hU _ ⟨ξ, hξ, rfl⟩
    have hm : ∀ w : ℂ, DifferentiableAt ℂ (fun z : ℂ ↦ ε⁻¹ * z) w :=
      fun _ ↦ differentiableAt_id.const_mul ε⁻¹
    have hVeq : V = fun z ↦ ε⁻¹ * outerRescaledU V ε (ε⁻¹ * z) := by
      ext w; simp [outerRescaledU_apply, hε]
    have hpre : (fun w : ℂ ↦ ε⁻¹ * w) ⁻¹' S ∈ 𝓝 (ε * ξ) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (hS.mem_nhds (by simpa [hε] using hξ))
    have hV_near : ∀ᶠ w in 𝓝 (ε * ξ), DifferentiableAt ℂ V w := by
      filter_upwards [hpre] with w hw; rw [hVeq]
      exact ((hU (ε⁻¹ * w) hw).1.comp w (hm w)).const_mul ε⁻¹
    have hdU_near : deriv V =ᶠ[𝓝 (ε * ξ)]
        fun w ↦ ε⁻¹ ^ 2 * deriv (outerRescaledU V ε) (ε⁻¹ * w) := by
      filter_upwards [hpre, hV_near] with w _ hVw
      have hd := (hasDerivAt_outerRescaledU (by rwa [mul_inv_cancel_left₀ hε] :
        DifferentiableAt ℂ V (ε * (ε⁻¹ * w)))).deriv
      rw [mul_inv_cancel_left₀ hε] at hd; rw [hd]; field_simp [hε]
    have hdVξ : DifferentiableAt ℂ (deriv V) (ε * ξ) :=
      (((by simpa [hε] using (hU ξ hξ).2.1 :
        DifferentiableAt ℂ (deriv (outerRescaledU V ε)) (ε⁻¹ * (ε * ξ))).comp (ε * ξ)
        (hm _)).const_mul (ε⁻¹ ^ 2)).congr_of_eventuallyEq hdU_near
    have hzero : -(ε / 2) * rescaledInnerODEResidual μ ε V (ε * ξ) = 0 := by
      rw [← outerRescaledU_odeResidual_eq μ ε hV_near hdVξ, (hU ξ hξ).2.2, sub_self]
    exact ⟨hV_near.self_of_nhds, hdVξ,
      (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr (div_ne_zero hε two_ne_zero))⟩
  · intro hV ξ hξ
    have hV_near : ∀ᶠ w in 𝓝 (ε * ξ), DifferentiableAt ℂ V w :=
      Filter.mem_of_superset (hSmul.mem_nhds ⟨ξ, hξ, rfl⟩) fun w hw ↦ (hV w hw).1
    have hdVξ := (hV (ε * ξ) ⟨ξ, hξ, rfl⟩).2.1
    have hres := outerRescaledU_odeResidual_eq μ ε hV_near hdVξ
    rw [(hV (ε * ξ) ⟨ξ, hξ, rfl⟩).2.2, mul_zero, sub_eq_zero] at hres
    exact ⟨(hasDerivAt_outerRescaledU hV_near.self_of_nhds).differentiableAt,
      (hasDerivAt_deriv_outerRescaledU hV_near hdVξ).differentiableAt, hres⟩

/-- Recursive power series coefficients $c_n(\mu)$ for $V(z) \sim \sum_{n=0}^\infty \epsilon^{2n}
c_n(\mu) / z^{2n+1}$. -/
def vSeriesCoeff (μ : ℂ) : ℕ → ℂ
  | 0 => -Complex.I / 2
  | n + 1 =>
      2 * μ * (2 * ((n + 1 : ℕ) : ℂ) - 1) * vSeriesCoeff μ n +
        ∑ j ∈ (Finset.range (n + 1)).attach, vSeriesCoeff μ j.1 * vSeriesCoeff μ (n - j.1)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_self n
  · exact Finset.mem_range.mp j.2
  · have hj := Finset.mem_range.mp j.2; omega

/-- Zero-index value `vSeriesCoeff μ 0 = -I / 2`. -/
@[simp, grind =]
theorem vSeriesCoeff_zero (μ : ℂ) : vSeriesCoeff μ 0 = -Complex.I / 2 := by rw [vSeriesCoeff.eq_1]

/-- Step recurrence for `Papers.arxiv_2307_10508.vSeriesCoeff`. -/
theorem vSeriesCoeff_succ (μ : ℂ) (n : ℕ) :
    vSeriesCoeff μ (n + 1) =
      2 * μ * (2 * ((n + 1 : ℕ) : ℂ) - 1) * vSeriesCoeff μ n +
        ∑ j ∈ Finset.range (n + 1), vSeriesCoeff μ j * vSeriesCoeff μ (n - j) := by
  rw [vSeriesCoeff.eq_2, Finset.sum_attach (Finset.range (n + 1))
    (fun j ↦ vSeriesCoeff μ j * vSeriesCoeff μ (n - j))]

/-- Exact formula for `vSeriesCoeff μ 1`. -/
theorem vSeriesCoeff_one (μ : ℂ) : vSeriesCoeff μ 1 = -1 / 4 - Complex.I * μ := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, vSeriesCoeff_succ]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, vSeriesCoeff_zero]
  ring_nf; rw [Complex.I_sq]; ring

/-- Exact formula for `vSeriesCoeff μ 2`. -/
theorem vSeriesCoeff_two (μ : ℂ) :
    vSeriesCoeff μ 2 = Complex.I / 4 - 5 * μ / 2 - 6 * Complex.I * μ ^ 2 := by
  rw [vSeriesCoeff_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, vSeriesCoeff_zero, vSeriesCoeff_one]; push_cast
  ring_nf; rw [Complex.I_sq]; ring

private lemma sum_range_two_mul_add_one_mul (f : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (2 * (j : ℂ) + 1) * f j * f (n - j) =
      ((n + 1 : ℕ) : ℂ) * ∑ j ∈ Finset.range (n + 1), f j * f (n - j) := by
  have href : ∑ j ∈ Finset.range (n + 1), (2 * (j : ℂ) + 1) * f j * f (n - j) =
      ∑ j ∈ Finset.range (n + 1), (2 * ((n - j : ℕ) : ℂ) + 1) * f (n - j) * f j := by
    conv_lhs =>
      rw [← Finset.sum_range_reflect (fun j ↦ (2 * (j : ℂ) + 1) * f j * f (n - j)) (n + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have hadd : 2 * ∑ j ∈ Finset.range (n + 1), (2 * (j : ℂ) + 1) * f j * f (n - j) =
      ((n + 1 : ℕ) : ℂ) * 2 * ∑ j ∈ Finset.range (n + 1), f j * f (n - j) := by
    rw [two_mul, Finset.mul_sum]; nth_rw 2 [href]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; push_cast; ring
  linear_combination hadd / 2

/-- Symmetrized recurrence for `vSeriesCoeff μ n` for $n \ge 1$. -/
theorem vSeriesCoeff_symmetrized (μ : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    vSeriesCoeff μ n =
      2 * μ * (2 * (n : ℂ) - 1) * vSeriesCoeff μ (n - 1) +
        (1 / (n : ℂ)) * ∑ j ∈ Finset.range n,
          (2 * (j : ℂ) + 1) * vSeriesCoeff μ j * vSeriesCoeff μ (n - 1 - j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, vSeriesCoeff_succ, sum_range_two_mul_add_one_mul]
  field_simp [(Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) : ((m + 1 : ℕ) : ℂ) ≠ 0)]

/-- The $n$-th term $V_n(z) = c_n(\mu) / z^{2n+1}$ in the algebraic asymptotic expansion of $V$. -/
def vTerm (μ : ℂ) (n : ℕ) (z : ℂ) : ℂ := vSeriesCoeff μ n / z ^ (2 * n + 1)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.vTerm`. -/
theorem vTerm_def (μ : ℂ) (n : ℕ) :
    vTerm μ n = fun z ↦ vSeriesCoeff μ n / z ^ (2 * n + 1) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.vTerm`. -/
@[simp, grind =]
theorem vTerm_apply (μ : ℂ) (n : ℕ) (z : ℂ) :
    vTerm μ n z = vSeriesCoeff μ n / z ^ (2 * n + 1) := by rfl

/-- Exact expression for `vTerm μ 0 z`. -/
theorem vTerm_zero (μ z : ℂ) : vTerm μ 0 z = -Complex.I / (2 * z) := by
  rw [vTerm_apply, vSeriesCoeff_zero, mul_zero, zero_add, pow_one]; ring

/-- Exact expression for `vTerm μ 1 z`. -/
theorem vTerm_one (μ z : ℂ) : vTerm μ 1 z = (-1 / 4 - Complex.I * μ) / z ^ 3 := by
  rw [vTerm_apply, vSeriesCoeff_one]

/-- Exact expression for `vTerm μ 2 z`. -/
theorem vTerm_two (μ z : ℂ) :
    vTerm μ 2 z = (Complex.I / 4 - 5 * μ / 2 - 6 * Complex.I * μ ^ 2) / z ^ 5 := by
  rw [vTerm_apply, vSeriesCoeff_two]

private lemma hasDerivAt_vTerm (μ : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (vTerm μ n) (-((2 * (n : ℂ) + 1) * vSeriesCoeff μ n) / z ^ (2 * n + 2)) z := by
  rw [(show vTerm μ n = fun w : ℂ ↦ vSeriesCoeff μ n * w ^ (-((2 * n + 1 : ℕ) : ℤ)) by
    ext w; rw [vTerm_apply, zpow_neg, zpow_natCast, div_eq_mul_inv])]
  refine ((hasDerivAt_zpow (-((2 * n + 1 : ℕ) : ℤ)) z (Or.inl hz)).const_mul _).congr_deriv ?_
  rw [show -((2 * n + 1 : ℕ) : ℤ) - 1 = -((2 * n + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  push_cast; ring

private lemma hasDerivAt_deriv_vTerm (μ : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (deriv (vTerm μ n))
      ((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2) * vSeriesCoeff μ n / z ^ (2 * n + 3)) z := by
  have heq : deriv (vTerm μ n) =ᶠ[𝓝 z]
      fun w : ℂ ↦ -((2 * (n : ℂ) + 1) * vSeriesCoeff μ n) * w ^ (-((2 * n + 2 : ℕ) : ℤ)) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [(hasDerivAt_vTerm μ n hw).deriv, zpow_neg, zpow_natCast, div_eq_mul_inv]
  refine (((hasDerivAt_zpow (-((2 * n + 2 : ℕ) : ℤ)) z (Or.inl hz)).const_mul
    _).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [show -((2 * n + 2 : ℕ) : ℤ) - 1 = -((2 * n + 3 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  push_cast; ring

/-- Leading homogeneity identity `z * V_n'(z) + V_n(z) = -2n V_n(z)` for $z \neq 0$. -/
theorem mul_deriv_vTerm_add_vTerm (μ : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z * deriv (vTerm μ n) z + vTerm μ n z = -2 * (n : ℂ) * vTerm μ n z := by
  rw [(hasDerivAt_vTerm μ n hz).deriv, vTerm_apply, show 2 * n + 2 = (2 * n + 1) + 1 by omega,
    pow_succ]
  field_simp [pow_ne_zero (2 * n + 1) hz, hz]; ring

/-- Every `vTerm μ n` ($n \ge 1$) satisfies the asymptotic recurrence ODE for all $z \neq 0$. -/
theorem vTerm_recur (μ : ℂ) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    z * deriv (vTerm μ n) z + vTerm μ n z =
      -2 * μ * deriv (deriv (vTerm μ (n - 1))) z +
        2 * ∑ j ∈ Finset.range n, deriv (vTerm μ j) z * vTerm μ (n - 1 - j) z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, mul_deriv_vTerm_add_vTerm μ (m + 1) hz, vTerm_apply,
    (hasDerivAt_deriv_vTerm μ m hz).deriv]
  have hsum : ∑ j ∈ Finset.range (m + 1), deriv (vTerm μ j) z * vTerm μ (m - j) z =
      -(∑ j ∈ Finset.range (m + 1),
          (2 * (j : ℂ) + 1) * vSeriesCoeff μ j * vSeriesCoeff μ (m - j)) / z ^ (2 * m + 3) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [(hasDerivAt_vTerm μ j hz).deriv, vTerm_apply, div_mul_div_comm,
      show z ^ (2 * j + 2) * z ^ (2 * (m - j) + 1) = z ^ (2 * m + 3) by
        rw [← pow_add]; congr 1; omega]; ring
  rw [hsum, sum_range_two_mul_add_one_mul (vSeriesCoeff μ) m,
    show 2 * (m + 1) + 1 = 2 * m + 3 by omega, vSeriesCoeff_succ]
  field_simp [pow_ne_zero (2 * m + 3) hz]; push_cast; ring

/-- Decay bound `vTerm μ n z = o(1 / ‖z‖)` as `‖z‖ → ∞` for every $n \ge 1$. -/
theorem vTerm_isLittleO_inv_norm (μ : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (fun z : ℂ ↦ vTerm μ n z) =o[cobounded ℂ] fun z : ℂ ↦ ‖z‖⁻¹ := by
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop
    (max 1 (‖vSeriesCoeff μ n‖ / c + 1))] with z hzR
  have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) hzR
  have hz2 : ‖vSeriesCoeff μ n‖ / ‖z‖ ^ 2 ≤ c := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
    have hlt : ‖vSeriesCoeff μ n‖ < ‖z‖ * c := (div_lt_iff₀ hc).mp
      (lt_of_lt_of_le (by linarith [le_max_right (1 : ℝ) (‖vSeriesCoeff μ n‖ / c + 1)]) hzR)
    have hzz : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hzz hc.le]
  rw [vTerm_apply, norm_div, norm_pow, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  calc ‖vSeriesCoeff μ n‖ / ‖z‖ ^ (2 * n + 1) ≤ ‖vSeriesCoeff μ n‖ / ‖z‖ ^ 3 := by gcongr; omega
    _ = (‖vSeriesCoeff μ n‖ / ‖z‖ ^ 2) * ‖z‖⁻¹ := by
        rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, ← div_div, div_eq_mul_inv]
    _ ≤ c * ‖z‖⁻¹ := by gcongr

/-- Far-field decay `vTerm μ n (-I * y) = o(1 / ‖-I * y‖)` as $y \to +\infty$ for $n \ge 1$. -/
theorem vTerm_isLittleO_neg_I_mul (μ : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (fun y : ℝ ↦ vTerm μ n (-Complex.I * (y : ℂ))) =o[atTop]
      fun y : ℝ ↦ ‖-Complex.I * (y : ℂ)‖⁻¹ := by
  refine (vTerm_isLittleO_inv_norm μ hn).comp_tendsto (tendsto_norm_atTop_iff_cobounded.mp ?_)
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_ge_atTop b] with y hy
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact hy.trans (le_abs_self y)

/-- Counterexample refuting the un-repaired $\epsilon^2$ coefficient: for every
$\mu \in \mathbb{C}$, `(1 - 2 * I * μ) / (2 * 1 ^ 3)` differs from `vTerm μ 1 1`, and
`z ↦ (z - 2 * I * μ) / (2 * z ^ 3)` fails the algebraic recurrence ODE at $z = 1$. -/
theorem not_vTerm_one_eq_source_literal (μ : ℂ) :
    vTerm μ 1 1 ≠ (1 - 2 * Complex.I * μ) / (2 * (1 : ℂ) ^ 3) ∧
      (1 : ℂ) * deriv (fun z : ℂ ↦ (z - 2 * Complex.I * μ) / (2 * z ^ 3)) 1 +
          ((1 : ℂ) - 2 * Complex.I * μ) / (2 * (1 : ℂ) ^ 3) ≠
        -2 * μ * deriv (deriv (vTerm μ 0)) 1 + 2 * (deriv (vTerm μ 0) 1 * vTerm μ 0 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [vTerm_one] at h
    have hre := congrArg Complex.re (show (-1 / 4 : ℂ) = 1 / 2 by linear_combination h)
    norm_num at hre
  · have hd_lit : HasDerivAt (fun z : ℂ ↦ (z - 2 * Complex.I * μ) / (2 * z ^ 3))
        (-(1 : ℂ) + 3 * Complex.I * μ) 1 :=
      (((by simpa using (hasDerivAt_id (1 : ℂ)).sub_const (2 * Complex.I * μ) :
          HasDerivAt (fun z : ℂ ↦ z - 2 * Complex.I * μ) 1 1).fun_div
        (by simpa using ((hasDerivAt_pow 3 (1 : ℂ)).const_mul 2).congr_deriv (by norm_num) :
          HasDerivAt (fun z : ℂ ↦ 2 * z ^ 3) 6 1) (by norm_num))).congr_deriv (by ring)
    rw [hd_lit.deriv, (hasDerivAt_vTerm μ 0 one_ne_zero).deriv,
      (hasDerivAt_deriv_vTerm μ 0 one_ne_zero).deriv, vSeriesCoeff_zero, vTerm_zero] at h
    have hre := congrArg Complex.re (show (-1 / 2 : ℂ) = 1 / 2 by
      linear_combination h - Complex.I_mul_I / 2)
    norm_num at hre

/-- Counterexample refuting the un-repaired $\epsilon^4$ coefficient at $\mu = 0, z = 1$. -/
theorem not_vTerm_two_eq_source_literal :
    vTerm 0 2 1 ≠
      (3 * Complex.I * (1 : ℂ) ^ 2 + 16 * (0 : ℂ) * 1 - 36 * Complex.I * (0 : ℂ) ^ 2) /
        (6 * (1 : ℂ) ^ 5) := by
  rw [vTerm_two]; intro h; have him := congrArg Complex.im h; norm_num at him

end PowerSeries

/-! ### 2. Late-Order Terms (Section 3.2) -/

section LateOrderTerms

/-- Singulant $\chi(z) = z^2 / (4\mu)$ appearing in the late-order ansatz. -/
def stokesSingulant (μ z : ℂ) : ℂ := z ^ 2 / (4 * μ)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.stokesSingulant`. -/
theorem stokesSingulant_def (μ : ℂ) : stokesSingulant μ = fun z ↦ z ^ 2 / (4 * μ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.stokesSingulant`. -/
@[simp, grind =]
theorem stokesSingulant_apply (μ z : ℂ) : stokesSingulant μ z = z ^ 2 / (4 * μ) := by rfl

/-- Value of the singulant at the singularity $z = 0$. -/
@[grind =]
theorem stokesSingulant_zero (μ : ℂ) : stokesSingulant μ 0 = 0 := by simp

/-- Late-order prefactor $G(z) = \Lambda z^{-\mathrm{i}/(2\mu)}$. -/
def stokesPrefactor (Λ μ z : ℂ) : ℂ := Λ * z ^ (-Complex.I / (2 * μ))

/-- Explicit defining formula for `Papers.arxiv_2307_10508.stokesPrefactor`. -/
theorem stokesPrefactor_def (Λ μ : ℂ) :
    stokesPrefactor Λ μ = fun z ↦ Λ * z ^ (-Complex.I / (2 * μ)) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.stokesPrefactor`. -/
@[simp, grind =]
theorem stokesPrefactor_apply (Λ μ z : ℂ) :
    stokesPrefactor Λ μ z = Λ * z ^ (-Complex.I / (2 * μ)) := by rfl

/-- Gamma shift exponent $\gamma(\mu) = 1/2 - \mathrm{i}/(4\mu)$ in the late-order ansatz. -/
def lateOrderGammaExp (μ : ℂ) : ℂ := 1 / 2 - Complex.I / (4 * μ)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.lateOrderGammaExp`. -/
theorem lateOrderGammaExp_def :
    lateOrderGammaExp = fun μ : ℂ ↦ 1 / 2 - Complex.I / (4 * μ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.lateOrderGammaExp`. -/
@[simp, grind =]
theorem lateOrderGammaExp_apply (μ : ℂ) :
    lateOrderGammaExp μ = 1 / 2 - Complex.I / (4 * μ) := by rfl

/-- Late-order factorial-over-power approximation
$G(z)\,\Gamma(n + \gamma) / \chi(z)^{n + \gamma}$. -/
def vLateOrderTerm (Λ μ : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  stokesPrefactor Λ μ z * Complex.Gamma ((n : ℂ) + lateOrderGammaExp μ) /
    stokesSingulant μ z ^ ((n : ℂ) + lateOrderGammaExp μ)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.vLateOrderTerm`. -/
theorem vLateOrderTerm_def (Λ μ : ℂ) (n : ℕ) :
    vLateOrderTerm Λ μ n = fun z ↦
      stokesPrefactor Λ μ z * Complex.Gamma ((n : ℂ) + lateOrderGammaExp μ) /
        stokesSingulant μ z ^ ((n : ℂ) + lateOrderGammaExp μ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.vLateOrderTerm`. -/
@[simp, grind =]
theorem vLateOrderTerm_apply (Λ μ : ℂ) (n : ℕ) (z : ℂ) :
    vLateOrderTerm Λ μ n z =
      stokesPrefactor Λ μ z * Complex.Gamma ((n : ℂ) + lateOrderGammaExp μ) /
        stokesSingulant μ z ^ ((n : ℂ) + lateOrderGammaExp μ) := by rfl

/-- Derivative of `stokesSingulant μ`. -/
theorem hasDerivAt_stokesSingulant (μ z : ℂ) :
    HasDerivAt (stokesSingulant μ) (z / (2 * μ)) z := by
  rw [stokesSingulant_def]
  exact ((hasDerivAt_pow 2 z).div_const (4 * μ)).congr_deriv (by simp; ring)

/-- The singulant $\chi(z) = z^2/(4\mu)$ solves $z = 2\mu \chi'(z)$ with $\chi(0) = 0$. -/
theorem stokesSingulant_ode {μ : ℂ} (hμ : μ ≠ 0) (z : ℂ) :
    z = 2 * μ * deriv (stokesSingulant μ) z ∧ stokesSingulant μ 0 = 0 := by
  rw [(hasDerivAt_stokesSingulant μ z).deriv, stokesSingulant_zero]
  exact ⟨by field_simp [hμ], rfl⟩

/-- Derivative of `stokesPrefactor Λ μ` on `Complex.slitPlane`. -/
theorem hasDerivAt_stokesPrefactor (Λ μ : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (stokesPrefactor Λ μ)
      (Λ * (-Complex.I / (2 * μ)) * z ^ (-Complex.I / (2 * μ) - 1)) z := by
  rw [stokesPrefactor_def]
  exact (((hasDerivAt_id z).cpow_const hz).const_mul Λ).congr_deriv (by dsimp only [id]; ring)

private lemma deriv_deriv_stokesSingulant (μ z : ℂ) :
    deriv (deriv (stokesSingulant μ)) z = (2 * μ)⁻¹ := by
  rw [show deriv (stokesSingulant μ) = fun w ↦ w / (2 * μ) from
    funext fun w ↦ (hasDerivAt_stokesSingulant μ w).deriv]
  exact (((hasDerivAt_id z).div_const (2 * μ)).congr_deriv (by ring)).deriv

/-- The prefactor $G(z) = \Lambda z^{-\mathrm{i}/(2\mu)}$ solves the repaired prefactor ODE
(with restored factor $G$) on `Complex.slitPlane` for $\mu \neq 0$. -/
theorem stokesPrefactor_ode (Λ : ℂ) {μ z : ℂ} (hμ : μ ≠ 0) (hz : z ∈ Complex.slitPlane) :
    z * deriv (stokesPrefactor Λ μ) z + stokesPrefactor Λ μ z =
      (Complex.I / z) * stokesPrefactor Λ μ z * deriv (stokesSingulant μ) z +
        4 * μ * deriv (stokesSingulant μ) z * deriv (stokesPrefactor Λ μ) z +
        2 * μ * stokesPrefactor Λ μ z * deriv (deriv (stokesSingulant μ)) z := by
  have hz0 := Complex.slitPlane_ne_zero hz
  have hpow : z * z ^ (-Complex.I / (2 * μ) - 1) = z ^ (-Complex.I / (2 * μ)) := by
    nth_rw 1 [← Complex.cpow_one z]; rw [← Complex.cpow_add _ _ hz0]; congr 1; ring
  rw [(hasDerivAt_stokesPrefactor Λ μ hz).deriv, (hasDerivAt_stokesSingulant μ z).deriv,
    deriv_deriv_stokesSingulant, stokesPrefactor_apply,
    show z * (Λ * (-Complex.I / (2 * μ)) * z ^ (-Complex.I / (2 * μ) - 1)) =
      Λ * (-Complex.I / (2 * μ)) * (z * z ^ (-Complex.I / (2 * μ) - 1)) by ring,
    show 4 * μ * (z / (2 * μ)) * (Λ * (-Complex.I / (2 * μ)) * z ^ (-Complex.I / (2 * μ) - 1)) =
      2 * Λ * (-Complex.I / (2 * μ)) * (z * z ^ (-Complex.I / (2 * μ) - 1)) by
        field_simp [hμ]; ring, hpow]
  field_simp [hz0, hμ]; ring

/-- Counterexample refuting the un-repaired prefactor ODE omitting the factor $G$ from the first
right-hand-side term at $\Lambda = 2, \mu = 1, z = 1$. -/
theorem not_stokesPrefactor_ode_source_literal :
    (1 : ℂ) * deriv (stokesPrefactor 2 1) 1 + stokesPrefactor 2 1 1 ≠
      (Complex.I / 1) * deriv (stokesSingulant 1) 1 +
        4 * 1 * deriv (stokesSingulant 1) 1 * deriv (stokesPrefactor 2 1) 1 +
        2 * 1 * stokesPrefactor 2 1 1 * deriv (deriv (stokesSingulant 1)) 1 := by
  rw [(hasDerivAt_stokesPrefactor 2 1 (Complex.mem_slitPlane_iff.mpr (Or.inl one_pos))).deriv,
    (hasDerivAt_stokesSingulant 1 1).deriv, deriv_deriv_stokesSingulant, stokesPrefactor_apply]
  simp only [Complex.one_cpow, mul_one, div_one]
  intro h; have him := congrArg Complex.im h; norm_num at him

/-- Exponent consistency identity at $n = 0$: $-\mathrm{i}/(2\mu) - 2\gamma(\mu) = -1$. -/
theorem lateOrderGammaExp_consistency {μ : ℂ} (hμ : μ ≠ 0) :
    -Complex.I / (2 * μ) - 2 * lateOrderGammaExp μ = -1 := by
  rw [lateOrderGammaExp_apply]; field_simp [hμ]; ring

/-- Simplified form of `vLateOrderTerm` in the right half-plane $\mathrm{Re}(z) > 0$ for $\mu > 0$,
showing the explicit pole order $z^{-(2n+1)}$. -/
theorem vLateOrderTerm_eq_of_re_pos (Λ : ℂ) {μ : ℝ} (hμ : 0 < μ) (n : ℕ) {z : ℂ}
    (hz : 0 < z.re) :
    vLateOrderTerm Λ (μ : ℂ) n z =
      Λ * (4 * (μ : ℂ)) ^ ((n : ℂ) + lateOrderGammaExp (μ : ℂ)) *
        Complex.Gamma ((n : ℂ) + lateOrderGammaExp (μ : ℂ)) / z ^ (2 * n + 1) := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hzsq_pow : (z ^ 2) ^ ((n : ℂ) + lateOrderGammaExp (μ : ℂ)) =
      z ^ (2 * ((n : ℂ) + lateOrderGammaExp (μ : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero (pow_ne_zero 2 hz0), Complex.cpow_def_of_ne_zero hz0, sq,
      Complex.log_mul hz0 hz0 ⟨by linarith, by linarith⟩]; congr 1; ring
  have h4μ_pos : 0 < 4 * μ := by linarith
  have h4μ_ne : (4 * (μ : ℂ)) ^ ((n : ℂ) + lateOrderGammaExp (μ : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num) hμc))
  have hpow_div : (((4 * μ)⁻¹ : ℝ) : ℂ) ^ ((n : ℂ) + lateOrderGammaExp (μ : ℂ)) =
      ((4 * (μ : ℂ)) ^ ((n : ℂ) + lateOrderGammaExp (μ : ℂ)))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [show 4 * (μ : ℂ) = ((4 * μ : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr h4μ_pos.le) h4μ_pos.le,
        ← Complex.ofReal_mul, inv_mul_cancel₀ h4μ_pos.ne', Complex.ofReal_one, Complex.one_cpow])
  have hzpow : z ^ (-Complex.I / (2 * (μ : ℂ))) /
      z ^ (2 * ((n : ℂ) + lateOrderGammaExp (μ : ℂ))) = (z ^ (2 * n + 1))⁻¹ := by
    rw [← Complex.cpow_sub _ _ hz0, show -Complex.I / (2 * (μ : ℂ)) -
      2 * ((n : ℂ) + lateOrderGammaExp (μ : ℂ)) = -((2 * n + 1 : ℕ) : ℂ) by
        push_cast; linear_combination lateOrderGammaExp_consistency hμc,
      Complex.cpow_neg, Complex.cpow_natCast]
  have hz_cpow_ne : z ^ (2 * ((n : ℂ) + lateOrderGammaExp (μ : ℂ))) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hz0)
  rw [vLateOrderTerm_apply, stokesPrefactor_apply, stokesSingulant_apply,
    show z ^ 2 / (4 * (μ : ℂ)) = (((4 * μ)⁻¹ : ℝ) : ℂ) * z ^ 2 by
      push_cast; rw [div_eq_mul_inv, mul_comm],
    TauCeti.ofReal_mul_cpow (inv_nonneg.mpr h4μ_pos.le), hzsq_pow, hpow_div]
  rw [div_eq_mul_inv (_ * _ * _) (z ^ (2 * n + 1)), ← hzpow]
  field_simp [h4μ_ne, hz_cpow_ne]

/-- At $n = 0$ and $\mathrm{Re}(z) > 0$, `vLateOrderTerm` has the same $z^{-1}$ singularity as
`vTerm μ 0`. -/
theorem vLateOrderTerm_zero_of_re_pos (Λ : ℂ) {μ : ℝ} (hμ : 0 < μ) {z : ℂ} (hz : 0 < z.re) :
    vLateOrderTerm Λ (μ : ℂ) 0 z =
      (Λ * (4 * (μ : ℂ)) ^ lateOrderGammaExp (μ : ℂ) *
        Complex.Gamma (lateOrderGammaExp (μ : ℂ))) / z := by
  simpa using vLateOrderTerm_eq_of_re_pos Λ hμ 0 hz

end LateOrderTerms

/-! ### 3. Stokes and Anti-Stokes Curves (Section 3.3) -/

section StokesAndAntiStokes

/-- A point $z \in \mathbb{C}$ lies on a Stokes curve for parameter $\mu$ if
$\mathrm{Im}(\chi(z)) = 0$ and $\mathrm{Re}(\chi(z)) > 0$. -/
def IsStokesCurveAt (μ z : ℂ) : Prop :=
  (stokesSingulant μ z).im = 0 ∧ 0 < (stokesSingulant μ z).re

/-- Explicit defining formula for `Papers.arxiv_2307_10508.IsStokesCurveAt`. -/
theorem isStokesCurveAt_def (μ z : ℂ) :
    IsStokesCurveAt μ z = ((stokesSingulant μ z).im = 0 ∧ 0 < (stokesSingulant μ z).re) := by rfl

/-- Characterization of `Papers.arxiv_2307_10508.IsStokesCurveAt`. -/
@[simp, grind =]
theorem isStokesCurveAt_iff (μ z : ℂ) :
    IsStokesCurveAt μ z ↔ (stokesSingulant μ z).im = 0 ∧ 0 < (stokesSingulant μ z).re := by rfl

/-- A point $z \in \mathbb{C}$ lies on an anti-Stokes curve for parameter $\mu$ if
$\mathrm{Re}(\chi(z)) = 0$. -/
def IsAntiStokesCurveAt (μ z : ℂ) : Prop := (stokesSingulant μ z).re = 0

/-- Explicit defining formula for `Papers.arxiv_2307_10508.IsAntiStokesCurveAt`. -/
theorem isAntiStokesCurveAt_def (μ z : ℂ) :
    IsAntiStokesCurveAt μ z = ((stokesSingulant μ z).re = 0) := by rfl

/-- Characterization of `Papers.arxiv_2307_10508.IsAntiStokesCurveAt`. -/
@[simp, grind =]
theorem isAntiStokesCurveAt_iff (μ z : ℂ) :
    IsAntiStokesCurveAt μ z ↔ (stokesSingulant μ z).re = 0 := by rfl

private lemma stokesSingulant_ofReal_re {μ : ℝ} (z : ℂ) :
    (stokesSingulant (μ : ℂ) z).re = (z.re ^ 2 - z.im ^ 2) / (4 * μ) := by
  rw [stokesSingulant_apply, show 4 * (μ : ℂ) = ((4 * μ : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re, sq, Complex.mul_re]; ring

private lemma stokesSingulant_ofReal_im {μ : ℝ} (z : ℂ) :
    (stokesSingulant (μ : ℂ) z).im = (2 * z.re * z.im) / (4 * μ) := by
  rw [stokesSingulant_apply, show 4 * (μ : ℂ) = ((4 * μ : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_im, sq, Complex.mul_im]; ring

private lemma stokesSingulant_ofReal_re_polar {μ : ℝ} {z : ℂ} (hz : z ≠ 0) :
    (stokesSingulant (μ : ℂ) z).re = (‖z‖ ^ 2 * Real.cos (2 * z.arg)) / (4 * μ) := by
  rw [stokesSingulant_ofReal_re]
  have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hre : z.re = ‖z‖ * Real.cos z.arg := by rw [Complex.cos_arg hz]; field_simp [hnorm]
  have him : z.im = ‖z‖ * Real.sin z.arg := by rw [Complex.sin_arg]; field_simp [hnorm]
  rw [hre, him, Real.cos_two_mul']; ring

/-- For real $\mu > 0$, the Stokes curves coincide with the positive and negative real rays
$\mathrm{Im}(z) = 0, \mathrm{Re}(z) \neq 0$. -/
theorem isStokesCurveAt_ofReal_iff {μ : ℝ} (hμ : 0 < μ) (z : ℂ) :
    IsStokesCurveAt (μ : ℂ) z ↔ z.im = 0 ∧ z.re ≠ 0 := by
  rw [isStokesCurveAt_iff, stokesSingulant_ofReal_im, stokesSingulant_ofReal_re,
    div_eq_zero_iff, div_pos_iff_of_pos_right (by linarith)]
  simp only [show 4 * μ ≠ 0 by linarith, or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  refine ⟨?_, fun ⟨hy, hx⟩ ↦ ⟨Or.inr hy, by rw [hy]; simpa using sq_pos_of_ne_zero hx⟩⟩
  rintro ⟨hx | hy, hpos⟩
  · nlinarith [sq_nonneg z.im]
  · exact ⟨hy, fun hx ↦ by rw [hx, hy] at hpos; norm_num at hpos⟩

/-- Angular characterization of Stokes curves for $\mu > 0$ and $z \neq 0$:
$\arg(z) \in \{0, \pi\}$. -/
theorem isStokesCurveAt_ofReal_arg_iff {μ : ℝ} (hμ : 0 < μ) {z : ℂ} (hz : z ≠ 0) :
    IsStokesCurveAt (μ : ℂ) z ↔ z.arg = 0 ∨ z.arg = Real.pi := by
  rw [isStokesCurveAt_ofReal_iff hμ, Complex.arg_eq_zero_iff, Complex.arg_eq_pi_iff]
  refine ⟨fun ⟨him, hre⟩ ↦ (lt_or_gt_of_ne hre).elim (fun h ↦ Or.inr ⟨h, him⟩)
      fun h ↦ Or.inl ⟨h.le, him⟩, ?_⟩
  rintro (⟨_, him⟩ | ⟨hre, him⟩)
  · exact ⟨him, fun h0 ↦ hz (Complex.ext h0 him)⟩
  · exact ⟨him, hre.ne⟩

/-- For real $\mu > 0$, the anti-Stokes curves are the diagonal lines $|\mathrm{Re}(z)| =
|\mathrm{Im}(z)|$. -/
theorem isAntiStokesCurveAt_ofReal_iff {μ : ℝ} (hμ : 0 < μ) (z : ℂ) :
    IsAntiStokesCurveAt (μ : ℂ) z ↔ |z.re| = |z.im| := by
  rw [isAntiStokesCurveAt_iff, stokesSingulant_ofReal_re, div_eq_zero_iff,
    or_iff_left (by linarith : 4 * μ ≠ 0), sub_eq_zero,
    ← sq_abs z.re, ← sq_abs z.im, sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)]

/-- Angular characterization of anti-Stokes curves for $\mu > 0$ and $z \neq 0$:
$\arg(z) \in \{\pm \pi / 4, \pm 3\pi / 4\}$. -/
theorem isAntiStokesCurveAt_ofReal_arg_iff {μ : ℝ} (hμ : 0 < μ) {z : ℂ} (hz : z ≠ 0) :
    IsAntiStokesCurveAt (μ : ℂ) z ↔
      z.arg = Real.pi / 4 ∨ z.arg = -(Real.pi / 4) ∨
        z.arg = 3 * Real.pi / 4 ∨ z.arg = -(3 * Real.pi / 4) := by
  rw [isAntiStokesCurveAt_iff, stokesSingulant_ofReal_re_polar hz, div_eq_zero_iff,
    or_iff_left (by linarith : 4 * μ ≠ 0), mul_eq_zero,
    or_iff_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)), Real.cos_eq_zero_iff_sin_eq]
  have h1 := Complex.neg_pi_lt_arg z; have h2 := Complex.arg_le_pi z
  constructor
  · rintro (hsin | hsin)
    · obtain ⟨k, hk⟩ := Real.sin_eq_one_iff.mp hsin
      have : -2 < k ∧ k < 1 := ⟨by exact_mod_cast (by nlinarith [Real.pi_pos] : (-2 : ℝ) < k),
        by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)⟩
      rcases (by omega : k = 0 ∨ k = -1) with rfl | rfl
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · obtain ⟨k, hk⟩ := Real.sin_eq_neg_one_iff.mp hsin
      have : -1 < k ∧ k < 2 := ⟨by exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < k),
        by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 2)⟩
      rcases (by omega : k = 1 ∨ k = 0) with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inl (by linarith))
  · rintro (h | h | h | h) <;> rw [h]
    · exact Or.inl (by rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two])
    · exact Or.inr (by rw [show 2 * (-(Real.pi / 4)) = -(Real.pi / 2) by ring, Real.sin_neg,
        Real.sin_pi_div_two])
    · exact Or.inr (by rw [show 2 * (3 * Real.pi / 4) = -(Real.pi / 2) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_two])
    · exact Or.inl (by rw [show 2 * (-(3 * Real.pi / 4)) = Real.pi / 2 - 2 * Real.pi by ring,
        Real.sin_sub_two_pi, Real.sin_pi_div_two])

/-- For $\mu > 0$, $\mathrm{Re}(\chi(z)) > 0 \iff |\mathrm{Im}(z)| < |\mathrm{Re}(z)|$. -/
theorem stokesSingulant_re_pos_iff {μ : ℝ} (hμ : 0 < μ) (z : ℂ) :
    0 < (stokesSingulant (μ : ℂ) z).re ↔ |z.im| < |z.re| := by
  rw [stokesSingulant_ofReal_re, div_pos_iff_of_pos_right (by linarith), sub_pos,
    ← sq_abs z.re, ← sq_abs z.im, sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)]

/-- For $\mu > 0$, $\mathrm{Re}(\chi(z)) < 0 \iff |\mathrm{Re}(z)| < |\mathrm{Im}(z)|$. -/
theorem stokesSingulant_re_neg_iff {μ : ℝ} (hμ : 0 < μ) (z : ℂ) :
    (stokesSingulant (μ : ℂ) z).re < 0 ↔ |z.re| < |z.im| := by
  rw [stokesSingulant_ofReal_re, div_neg_iff]
  simp only [show 0 < 4 * μ by linarith, show ¬ 4 * μ < 0 by linarith,
    and_false, and_true, false_or, sub_neg, sq_lt_sq]

/-- In the upper wedge ($\arg(z) \in (\pi/4, 3\pi/4)$), $\mathrm{Re}(\chi(z)) < 0$ for $\mu > 0$. -/
theorem stokesSingulant_re_neg_of_arg_sector3 {μ : ℝ} (hμ : 0 < μ) {z : ℂ} (hz : z ≠ 0)
    (harg : z.arg ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4)) :
    (stokesSingulant (μ : ℂ) z).re < 0 := by
  rw [stokesSingulant_ofReal_re_polar hz,
    show Real.cos (2 * z.arg) = -Real.cos (2 * z.arg - Real.pi) by rw [Real.cos_sub_pi]; ring]
  have hp := Real.cos_pos_of_mem_Ioo (⟨by linarith [harg.1], by linarith [harg.2]⟩ :
    2 * z.arg - Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr hz) 2) (by linarith)) (by linarith)

/-- In the lower sector $\arg(z) \in (-3\pi/4, -\pi/4)$ containing $-\mathrm{i}\infty$,
$\mathrm{Re}(\chi(z)) < 0$ for $\mu > 0$. -/
theorem stokesSingulant_re_neg_of_arg_lower {μ : ℝ} (hμ : 0 < μ) {z : ℂ} (hz : z ≠ 0)
    (harg : z.arg ∈ Set.Ioo (-(3 * Real.pi / 4)) (-(Real.pi / 4))) :
    (stokesSingulant (μ : ℂ) z).re < 0 := by
  rw [stokesSingulant_ofReal_re_polar hz,
    show Real.cos (2 * z.arg) = -Real.cos (-(2 * z.arg) - Real.pi) by
      rw [Real.cos_sub_pi, Real.cos_neg]; ring]
  have hp := Real.cos_pos_of_mem_Ioo (⟨by linarith [harg.2], by linarith [harg.1]⟩ :
    -(2 * z.arg) - Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr hz) 2) (by linarith)) (by linarith)

/-- In the open right quadrant wedge $\arg(z) \in (0, \pi/4)$, $\mathrm{Re}(\chi(z)) > 0$ for
$\mu > 0$. -/
theorem stokesSingulant_re_pos_of_arg_sector2 {μ : ℝ} (hμ : 0 < μ) {z : ℂ} (hz : z ≠ 0)
    (harg : z.arg ∈ Set.Ioo 0 (Real.pi / 4)) : 0 < (stokesSingulant (μ : ℂ) z).re := by
  rw [stokesSingulant_ofReal_re_polar hz]
  have hp := Real.cos_pos_of_mem_Ioo (⟨by linarith [harg.1, Real.pi_pos], by linarith [harg.2]⟩ :
    2 * z.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
  exact div_pos (mul_pos (pow_pos (norm_pos_iff.mpr hz) 2) hp) (by linarith)

/-- In the open left quadrant wedge $\arg(z) \in (3\pi/4, \pi)$, $\mathrm{Re}(\chi(z)) > 0$ for
$\mu > 0$. -/
theorem stokesSingulant_re_pos_of_arg_sector4 {μ : ℝ} (hμ : 0 < μ) {z : ℂ} (hz : z ≠ 0)
    (harg : z.arg ∈ Set.Ioo (3 * Real.pi / 4) Real.pi) : 0 < (stokesSingulant (μ : ℂ) z).re := by
  rw [stokesSingulant_ofReal_re_polar hz, ← Real.cos_sub_two_pi]
  have hp := Real.cos_pos_of_mem_Ioo (⟨by linarith [harg.1], by linarith [harg.2, Real.pi_pos]⟩ :
    2 * z.arg - 2 * Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
  exact div_pos (mul_pos (pow_pos (norm_pos_iff.mpr hz) 2) hp) (by linarith)

end StokesAndAntiStokes

/-! ### 4. Matched Asymptotic Expansions (Section 3.4) -/

section MatchedAsymptotics

/-- Truncated algebraic power series partial sum $\sum_{n=0}^{N-1} \epsilon^{2n} V_n(z)$. -/
def vPartialSum (μ ε : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, ε ^ (2 * n) * vTerm μ n z

/-- Explicit defining formula for `Papers.arxiv_2307_10508.vPartialSum`. -/
theorem vPartialSum_def (μ ε : ℂ) (N : ℕ) :
    vPartialSum μ ε N = fun z ↦ ∑ n ∈ Finset.range N, ε ^ (2 * n) * vTerm μ n z := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.vPartialSum`. -/
@[simp, grind =]
theorem vPartialSum_apply (μ ε : ℂ) (N : ℕ) (z : ℂ) :
    vPartialSum μ ε N z = ∑ n ∈ Finset.range N, ε ^ (2 * n) * vTerm μ n z := by rfl

/-- Zero-term partial sum `vPartialSum μ ε 0 z = 0`. -/
@[grind =]
theorem vPartialSum_zero (μ ε z : ℂ) : vPartialSum μ ε 0 z = 0 := by simp

/-- Step recurrence for `Papers.arxiv_2307_10508.vPartialSum`. -/
theorem vPartialSum_succ (μ ε : ℂ) (N : ℕ) (z : ℂ) :
    vPartialSum μ ε (N + 1) z = vPartialSum μ ε N z + ε ^ (2 * N) * vTerm μ N z := by
  simp [vPartialSum_apply, Finset.sum_range_succ]

private lemma hasDerivAt_vPartialSum (μ ε : ℂ) (N : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (vPartialSum μ ε N)
      (∑ n ∈ Finset.range N, ε ^ (2 * n) * deriv (vTerm μ n) z) z := by
  rw [vPartialSum_def]
  exact HasDerivAt.fun_sum fun n _ ↦ by
    rw [(hasDerivAt_vTerm μ n hz).deriv]; exact (hasDerivAt_vTerm μ n hz).const_mul _

private lemma hasDerivAt_deriv_vPartialSum (μ ε : ℂ) (N : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (deriv (vPartialSum μ ε N))
      (∑ n ∈ Finset.range N, ε ^ (2 * n) * deriv (deriv (vTerm μ n)) z) z := by
  have heq : deriv (vPartialSum μ ε N) =ᶠ[𝓝 z]
      fun w ↦ ∑ n ∈ Finset.range N, ε ^ (2 * n) * deriv (vTerm μ n) w := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact (hasDerivAt_vPartialSum μ ε N hw).deriv
  exact (HasDerivAt.fun_sum fun n _ ↦ by
    rw [(hasDerivAt_deriv_vTerm μ n hz).deriv]
    exact (hasDerivAt_deriv_vTerm μ n hz).const_mul _).congr_of_eventuallyEq heq

private lemma sum_range_prod_split (F : ℕ → ℕ → ℂ) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, F j k =
      ∑ l ∈ Finset.range N, ∑ j ∈ Finset.range (l + 1), F j (l - j) +
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if N ≤ j + k then F j k else 0 := by
  have hsplit : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, F j k =
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if j + k < N then F j k else 0) +
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if N ≤ j + k then F j k else 0 := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      split_ifs <;> [omega; rw [add_zero]; rw [zero_add]; omega]
  rw [hsplit, ← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1; rw [← Finset.sum_sigma _ _ (fun p : (Σ _ : ℕ, ℕ) ↦ F p.2 (p.1 - p.2))]
  refine Finset.sum_bij (fun x _ ↦ ⟨x.1 + x.2, x.1⟩)
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_sigma] at hx ⊢
      exact ⟨hx.2, by omega⟩)
    (fun x _ y _ hxy ↦ by
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hxy; ext <;> [exact hxy.2; omega])
    (fun ⟨l, j⟩ hj ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hj
      exact ⟨(j, l - j),
        by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega,
        by simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨by omega, trivial⟩⟩)
    fun x _ ↦ by dsimp only; rw [Nat.add_sub_cancel_left]

/-- Exact ODE residual of the truncated power series `vPartialSum μ ε N` for $N \ge 1$ and
$z \neq 0$. -/
theorem rescaledInnerODEResidual_vPartialSum {μ ε : ℂ} {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : z ≠ 0) :
    rescaledInnerODEResidual μ ε (vPartialSum μ ε N) z =
      ε ^ (2 * N) * (2 * (N : ℂ) * vTerm μ N z) -
        2 * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          if N ≤ j + k then ε ^ (2 * (j + k + 1)) * (vTerm μ j z * deriv (vTerm μ k) z)
          else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [rescaledInnerODEResidual_apply, (hasDerivAt_vPartialSum μ ε (m + 1) hz).deriv,
    (hasDerivAt_deriv_vPartialSum μ ε (m + 1) hz).deriv, vPartialSum_apply]
  have hlin : z * (∑ n ∈ Finset.range (m + 1), ε ^ (2 * n) * deriv (vTerm μ n) z) +
        ∑ n ∈ Finset.range (m + 1), ε ^ (2 * n) * vTerm μ n z =
      ∑ l ∈ Finset.range m, ε ^ (2 * (l + 1)) * (-2 * μ * deriv (deriv (vTerm μ l)) z +
        2 * ∑ j ∈ Finset.range (l + 1), deriv (vTerm μ j) z * vTerm μ (l - j) z) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_range_succ']
    have h0 := mul_deriv_vTerm_add_vTerm μ 0 hz; simp only [Nat.cast_zero, mul_zero, zero_mul] at h0
    rw [show z * (ε ^ (2 * 0) * deriv (vTerm μ 0) z) + ε ^ (2 * 0) * vTerm μ 0 z = 0 by
      simpa using h0, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hrec := vTerm_recur μ (Nat.succ_pos l) hz; rw [Nat.succ_sub_one] at hrec
    linear_combination ε ^ (2 * (l + 1)) * hrec
  have hquad : 2 * ε ^ 2 * ((∑ j ∈ Finset.range (m + 1), ε ^ (2 * j) * vTerm μ j z) *
        ∑ k ∈ Finset.range (m + 1), ε ^ (2 * k) * deriv (vTerm μ k) z) =
      2 * ∑ l ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (l + 1),
          ε ^ (2 * (l + 1)) * (deriv (vTerm μ j) z * vTerm μ (l - j) z) +
        2 * ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
          if m + 1 ≤ j + k then ε ^ (2 * (j + k + 1)) * (vTerm μ j z * deriv (vTerm μ k) z)
          else 0 := by
    have hprod : (∑ j ∈ Finset.range (m + 1), ε ^ (2 * j) * vTerm μ j z) *
          (∑ k ∈ Finset.range (m + 1), ε ^ (2 * k) * deriv (vTerm μ k) z) =
        ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
          ε ^ (2 * (j + k)) * (vTerm μ j z * deriv (vTerm μ k) z) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [show 2 * (j + k) = 2 * j + 2 * k by omega, pow_add]; ring
    rw [hprod, sum_range_prod_split _ (m + 1), mul_add]; congr 1
    · simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_range_reflect
        (fun j ↦ 2 * (ε ^ (2 * (l + 1)) * (deriv (vTerm μ j) z * vTerm μ (l - j) z))) (l + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.add_sub_cancel, Nat.sub_sub_self hjle, Nat.add_sub_of_le hjle,
        show 2 * (l + 1) = 2 + 2 * l by omega, pow_add]; ring
    · simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs
      · rw [show 2 * (j + k + 1) = 2 + 2 * (j + k) by omega, pow_add]; ring
      · simp
  have h2der : 2 * ε ^ 2 * (μ * ∑ n ∈ Finset.range (m + 1),
        ε ^ (2 * n) * deriv (deriv (vTerm μ n)) z) =
      ∑ l ∈ Finset.range (m + 1), ε ^ (2 * (l + 1)) * (2 * μ * deriv (deriv (vTerm μ l)) z) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
      rw [show 2 * (l + 1) = 2 + 2 * l by omega, pow_add]; ring
  rw [mul_sub, add_assoc (2 * ε ^ 2 * _ - _), hlin, hquad, h2der,
    Finset.sum_range_succ (fun l ↦ ε ^ (2 * (l + 1)) * (2 * μ * deriv (deriv (vTerm μ l)) z)) m,
    Finset.sum_range_succ (fun l ↦
      ∑ j ∈ Finset.range (l + 1), ε ^ (2 * (l + 1)) * (deriv (vTerm μ j) z * vTerm μ (l - j) z)) m]
  have hcancel : ∑ l ∈ Finset.range m, ε ^ (2 * (l + 1)) * (2 * μ * deriv (deriv (vTerm μ l)) z) -
        2 * ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range (l + 1),
          ε ^ (2 * (l + 1)) * (deriv (vTerm μ j) z * vTerm μ (l - j) z) +
        ∑ l ∈ Finset.range m, ε ^ (2 * (l + 1)) * (-2 * μ * deriv (deriv (vTerm μ l)) z +
          2 * ∑ j ∈ Finset.range (l + 1), deriv (vTerm μ j) z * vTerm μ (l - j) z) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [← Finset.mul_sum]; ring
  have htop : ε ^ (2 * (m + 1)) * (2 * μ * deriv (deriv (vTerm μ m)) z) -
        2 * ∑ j ∈ Finset.range (m + 1),
          ε ^ (2 * (m + 1)) * (deriv (vTerm μ j) z * vTerm μ (m - j) z) =
      ε ^ (2 * (m + 1)) * (2 * ((m + 1 : ℕ) : ℂ) * vTerm μ (m + 1) z) := by
    have hrec := vTerm_recur μ (Nat.succ_pos m) hz
    rw [Nat.succ_sub_one, mul_deriv_vTerm_add_vTerm μ (m + 1) hz] at hrec; rw [← Finset.mul_sum]
    linear_combination ε ^ (2 * (m + 1)) * hrec
  linear_combination hcancel + htop

/-- Exact remainder ODE identity for $R_N(z) = V(z) - \sum_{n=0}^{N-1}
\epsilon^{2n} V_n(z)$ whenever $V$ solves `rescaledInnerODEResidual μ ε V z = 0`, $1 \le N$,
and $z \neq 0$. -/
theorem rescaledInnerODEResidual_remainder_eq {μ ε : ℂ} {V : ℂ → ℂ} {N : ℕ}
    (hN : 1 ≤ N) {z : ℂ} (hz : z ≠ 0)
    (hV : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ V w) (hdV : DifferentiableAt ℂ (deriv V) z)
    (hsol : rescaledInnerODEResidual μ ε V z = 0) :
    2 * ε ^ 2 * (μ * deriv (deriv (fun w ↦ V w - vPartialSum μ ε N w)) z -
        vPartialSum μ ε N z * deriv (fun w ↦ V w - vPartialSum μ ε N w) z -
        deriv (vPartialSum μ ε N) z * (V z - vPartialSum μ ε N z) -
        (V z - vPartialSum μ ε N z) * deriv (fun w ↦ V w - vPartialSum μ ε N w) z) +
      z * deriv (fun w ↦ V w - vPartialSum μ ε N w) z + (V z - vPartialSum μ ε N z) =
      ε ^ (2 * N) * (z * deriv (vTerm μ N) z + vTerm μ N z) +
        2 * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          if N ≤ j + k then ε ^ (2 * (j + k + 1)) * (vTerm μ j z * deriv (vTerm μ k) z)
          else 0 := by
  have hP_near : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (vPartialSum μ ε N) w := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact (hasDerivAt_vPartialSum μ ε N hw).differentiableAt
  have hd1 : deriv (fun w ↦ V w - vPartialSum μ ε N w) z =
      deriv V z - deriv (vPartialSum μ ε N) z :=
    (hV.self_of_nhds.hasDerivAt.sub hP_near.self_of_nhds.hasDerivAt).deriv
  have hd2 : deriv (deriv (fun w ↦ V w - vPartialSum μ ε N w)) z =
      deriv (deriv V) z - deriv (deriv (vPartialSum μ ε N)) z := by
    rw [(hasDerivAt_deriv_vPartialSum μ ε N hz).deriv]
    refine ((hdV.hasDerivAt.sub (hasDerivAt_deriv_vPartialSum μ ε N hz)).congr_of_eventuallyEq
      ?_).deriv
    filter_upwards [hV, hP_near] with w hVw hPw; exact (hVw.hasDerivAt.sub hPw.hasDerivAt).deriv
  have hP_res := rescaledInnerODEResidual_vPartialSum (μ := μ) (ε := ε) hN hz
  rw [rescaledInnerODEResidual_apply] at hsol hP_res
  rw [hd1, hd2, mul_deriv_vTerm_add_vTerm μ N hz]; linear_combination hsol - hP_res

private lemma natCast_arg_le_half_pi (n : ℕ) : |(n : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
  rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n), abs_zero]
  linarith [Real.pi_pos]

private lemma tendsto_Gamma_add_div_Gamma_add_cpow (a b : ℂ) :
    Tendsto (fun n : ℕ ↦
        Complex.Gamma ((n : ℂ) + a) / (Complex.Gamma ((n : ℂ) + b) * (n : ℂ) ^ (a - b)))
      atTop (𝓝 1) := by
  obtain ⟨R, _, C, _, hGR⟩ := Complex.exists_norm_Gamma_add_div_Gamma_add_mul_cpow_sub_one_le
    (by positivity : (0 : ℝ) < Real.pi / 2) (by linarith [Real.pi_pos]) a b
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_))
  filter_upwards [eventually_ge_atTop (Nat.ceil R + 1)] with n hn
  have hRn : R ≤ ‖(n : ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact (Nat.le_ceil R).trans (by exact_mod_cast le_trans (Nat.le_succ _) hn)
  simpa [Complex.norm_natCast] using hGR (n : ℂ) (natCast_arg_le_half_pi n) hRn

/-- Complex Gamma Stirling limit:
$\Gamma(N + \gamma) / (\sqrt{2\pi}\, N^{N + \gamma - 1/2} e^{-N}) \to 1$ as $N \to \infty$
for every $\gamma \in \mathbb{C}$. -/
theorem tendsto_Gamma_add_div_stirling (γ : ℂ) :
    Tendsto (fun N : ℕ ↦
        Complex.Gamma ((N : ℂ) + γ) /
          ((Real.sqrt (2 * Real.pi) : ℂ) * (N : ℂ) ^ ((N : ℂ) + γ - 1 / 2) *
            Complex.exp (-(N : ℂ))))
      atTop (𝓝 1) := by
  have hratio := tendsto_Gamma_add_div_Gamma_add_cpow γ 0; simp only [add_zero, sub_zero] at hratio
  have hlog : Tendsto (fun N : ℕ ↦ TauCeti.logGamma (N : ℂ) -
        (((N : ℂ) - 1 / 2) * Complex.log (N : ℂ) - (N : ℂ) +
          (Real.log (2 * Real.pi) / 2 : ℝ))) atTop (𝓝 0) := by
    have hK0 : Tendsto (fun N : ℕ ↦
        2 / ((1 - Real.cos (Real.pi / 2)) ^ 3 * (N : ℝ))) atTop (𝓝 0) := by
      simp only [Real.cos_pi_div_two, sub_zero, one_pow, one_mul]
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hK0 (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1] with N hN
    simpa [sub_zero, Complex.norm_natCast] using TauCeti.norm_logGamma_sub_stirling_le
      (by positivity : (0 : ℝ) < Real.pi / 2) (by linarith [Real.pi_pos])
      (natCast_arg_le_half_pi N) (Nat.cast_ne_zero.mpr (by omega))
  have hexp0 : Tendsto (fun N : ℕ ↦ Complex.exp (TauCeti.logGamma (N : ℂ) -
        (((N : ℂ) - 1 / 2) * Complex.log (N : ℂ) - (N : ℂ) +
          (Real.log (2 * Real.pi) / 2 : ℝ)))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.exp_zero] using
      (Complex.continuous_exp.tendsto 0).comp hlog
  have hexp : Tendsto (fun N : ℕ ↦ Complex.Gamma (N : ℂ) /
        ((Real.sqrt (2 * Real.pi) : ℂ) * (N : ℂ) ^ ((N : ℂ) - 1 / 2) *
          Complex.exp (-(N : ℂ)))) atTop (𝓝 1) := by
    refine hexp0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hN0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
    have hsqrt : Complex.exp ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) =
        (Real.sqrt (2 * Real.pi) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
      congr 1; ring
    have hpow : Complex.exp (((N : ℂ) - 1 / 2) * Complex.log (N : ℂ)) =
        (N : ℂ) ^ ((N : ℂ) - 1 / 2) := by rw [Complex.cpow_def_of_ne_zero hN0, mul_comm]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_sub,
      TauCeti.exp_logGamma (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hNpos))),
      hpow, hsqrt, Complex.exp_neg (N : ℂ)]
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hN0),
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne',
      Complex.exp_ne_zero (N : ℂ)]
  have hmul : Tendsto (fun N : ℕ ↦
      (Complex.Gamma ((N : ℂ) + γ) / (Complex.Gamma (N : ℂ) * (N : ℂ) ^ γ)) *
        (Complex.Gamma (N : ℂ) / ((Real.sqrt (2 * Real.pi) : ℂ) *
          (N : ℂ) ^ ((N : ℂ) - 1 / 2) * Complex.exp (-(N : ℂ))))) atTop (𝓝 1) := by
    simpa only [mul_one] using hratio.mul hexp
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  have hG_ne : Complex.Gamma (N : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_natCast, Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos hNpos).ne'
  have hpow : (N : ℂ) ^ ((N : ℂ) - 1 / 2) * (N : ℂ) ^ γ = (N : ℂ) ^ ((N : ℂ) + γ - 1 / 2) := by
    rw [← Complex.cpow_add _ _ hN0]; congr 1; ring
  rw [← hpow]; field_simp [hG_ne, Complex.cpow_ne_zero_iff.mpr (Or.inl hN0)]

/-- Optimal truncation order $N(r, \epsilon) = \lceil r / \epsilon^2 \rceil$. -/
def optimalTruncN (r ε : ℝ) : ℕ := Nat.ceil (r / ε ^ 2)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.optimalTruncN`. -/
theorem optimalTruncN_def (r ε : ℝ) : optimalTruncN r ε = Nat.ceil (r / ε ^ 2) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.optimalTruncN`. -/
@[simp, grind =]
theorem optimalTruncN_apply (r ε : ℝ) : optimalTruncN r ε = Nat.ceil (r / ε ^ 2) := by rfl

private lemma optimalTruncN_sub_mem {r ε : ℝ} (hr : 0 < r) (_hε : 0 < ε) :
    0 ≤ (optimalTruncN r ε : ℝ) - r / ε ^ 2 ∧ (optimalTruncN r ε : ℝ) - r / ε ^ 2 < 1 :=
  ⟨sub_nonneg.mpr (Nat.le_ceil _), by
    have := Nat.ceil_lt_add_one (div_nonneg hr.le (sq_nonneg ε))
    rw [optimalTruncN_apply]; linarith⟩

private lemma tendsto_const_mul_id_nhdsGT (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa only [mul_zero] using (tendsto_const_nhds (x := c)).mul hid

private lemma stokesMultiplier_local_alg {r ε ϑ : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hθ : |ε * ϑ| < Real.pi / 2) (γ : ℂ) :
    let N : ℕ := optimalTruncN r ε; let ω : ℝ := (N : ℝ) - r / ε ^ 2
    let θ : ℂ := ((ε * ϑ : ℝ) : ℂ); let χ : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
    Complex.I * (Real.sqrt (2 * Real.pi * r) : ℂ) *
        (Complex.Gamma ((N : ℂ) + γ) / ((Real.sqrt (2 * Real.pi) : ℂ) *
          (N : ℂ) ^ ((N : ℂ) + γ - 1 / 2) * Complex.exp (-(N : ℂ)))) *
        Complex.exp (((N : ℂ) + γ - 1 / 2) * ((Real.log (1 + ω * ε ^ 2 / r) : ℝ) : ℂ) -
          (ω : ℂ)) *
        Complex.exp (Complex.I * (1 - (ω : ℂ) - γ) * θ +
          ((r / ε ^ 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * θ) - 1 - Complex.I * θ)) =
      Complex.I * (r : ℂ) * Complex.exp (Complex.I * θ) *
        (ε : ℂ) ^ (2 * (N : ℂ) + 2 * γ - 1) * Complex.Gamma ((N : ℂ) + γ) /
        χ ^ ((N : ℂ) + γ) * Complex.exp (χ / (ε : ℂ) ^ 2) := by
  intro N ω θ χ
  have hω0 : 0 ≤ ω := (optimalTruncN_sub_mem hr hε).1
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hN0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (lt_of_lt_of_le (div_pos hr (sq_pos_of_pos hε)) (Nat.le_ceil _)).ne'
  have hu1 : 0 < 1 + ω * ε ^ 2 / r := by
    have : 0 ≤ ω * ε ^ 2 / r := div_nonneg (mul_nonneg hω0 (sq_nonneg ε)) hr.le; linarith
  have hθ_pi := abs_lt.mp hθ
  have hχ_pow : χ ^ ((N : ℂ) + γ) =
      (r : ℂ) ^ ((N : ℂ) + γ) * Complex.exp (Complex.I * ((N : ℂ) + γ) * θ) := by
    have hlog : Complex.log χ = (Real.log r : ℂ) + θ * Complex.I := by
      rw [← show Complex.exp ((Real.log r : ℂ) + θ * Complex.I) = χ by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, mul_comm θ Complex.I]]
      exact Complex.log_exp (by simpa [θ] using by linarith [Real.pi_pos, hθ_pi.1])
        (by simpa [θ] using by linarith [Real.pi_pos, hθ_pi.2])
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 (Complex.exp_ne_zero _)),
      Complex.cpow_def_of_ne_zero hr0, hlog, ← Complex.ofReal_log hr.le, add_mul, Complex.exp_add]
    congr 2; ring
  have hN_pow : (N : ℂ) ^ ((N : ℂ) + γ - 1 / 2) =
      (r : ℂ) ^ ((N : ℂ) + γ - 1 / 2) * (ε : ℂ) ^ (-(2 * (N : ℂ) + 2 * γ - 1)) *
        ((1 + ω * ε ^ 2 / r : ℝ) : ℂ) ^ ((N : ℂ) + γ - 1 / 2) := by
    have hfac : (N : ℝ) = (r / ε ^ 2) * (1 + ω * ε ^ 2 / r) := by
      dsimp only [ω]; field_simp [hr.ne', hε.ne']; ring
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl, hfac, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (div_nonneg hr.le (sq_nonneg ε)) hu1.le]; congr 1
    have hlog : Complex.log ((r / ε ^ 2 : ℝ) : ℂ) =
        Complex.log (r : ℂ) - 2 * Complex.log (ε : ℂ) := by
      rw [← Complex.ofReal_log (div_pos hr (sq_pos_of_pos hε)).le, ← Complex.ofReal_log hr.le,
        ← Complex.ofReal_log hε.le, Real.log_div hr.ne' (sq_pos_of_pos hε).ne', Real.log_pow]
      push_cast; ring
    have hrε_ne : ((r / ε ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos hr (sq_pos_of_pos hε)).ne'
    rw [Complex.cpow_def_of_ne_zero hrε_ne,
      Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hε0, hlog, ← Complex.exp_add]
    congr 1; ring
  have h2pi_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hr_sqrt : (Real.sqrt (2 * Real.pi * r) : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ) =
      (r : ℂ) * (r : ℂ) ^ ((N : ℂ) + γ - 1 / 2) / (r : ℂ) ^ ((N : ℂ) + γ) := by
    rw [Real.sqrt_mul (by positivity), Complex.ofReal_mul, mul_div_cancel_left₀ _ h2pi_ne,
      show (Real.sqrt r : ℂ) = (r : ℂ) ^ (1 / 2 : ℂ) by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr.le]; norm_num]
    nth_rw 2 [← Complex.cpow_one (r : ℂ)]
    rw [← Complex.cpow_add _ _ hr0, ← Complex.cpow_sub _ _ hr0]; congr 1; ring
  have hexp_comb :
      Complex.exp (((N : ℂ) + γ - 1 / 2) * ((Real.log (1 + ω * ε ^ 2 / r) : ℝ) : ℂ) - (ω : ℂ)) *
        Complex.exp (Complex.I * (1 - (ω : ℂ) - γ) * θ +
          ((r / ε ^ 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * θ) - 1 - Complex.I * θ)) =
      Complex.exp (Complex.I * θ) / Complex.exp (Complex.I * ((N : ℂ) + γ) * θ) *
        Complex.exp (χ / (ε : ℂ) ^ 2) * Complex.exp (-(N : ℂ)) *
        ((1 + ω * ε ^ 2 / r : ℝ) : ℂ) ^ ((N : ℂ) + γ - 1 / 2) := by
    rw [show ((1 + ω * ε ^ 2 / r : ℝ) : ℂ) ^ ((N : ℂ) + γ - 1 / 2) =
        Complex.exp (((N : ℂ) + γ - 1 / 2) * ((Real.log (1 + ω * ε ^ 2 / r) : ℝ) : ℂ)) by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu1.ne'),
        ← Complex.ofReal_log hu1.le, mul_comm],
      ← Complex.exp_sub, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp only [χ, θ]
    rw [show (N : ℂ) = ((r / ε ^ 2 : ℝ) : ℂ) + (ω : ℂ) by dsimp only [ω]; push_cast; ring]
    push_cast; ring
  have hcancel : ∀ {cI cr cs2π cs2πr cΓ caN cau car1 car2 caεp caεm ceN ceθ ce1 cE : ℂ},
      cs2π ≠ 0 → caN ≠ 0 → cau ≠ 0 → car1 ≠ 0 → car2 ≠ 0 → caεm ≠ 0 → ceN ≠ 0 → ceθ ≠ 0 →
      cs2πr / cs2π = cr * car1 / car2 → caN = car1 * caεm * cau → caεp * caεm = 1 →
      cI * cs2πr * (cΓ / (cs2π * caN * ceN)) * (ce1 / ceθ * cE * ceN * cau) =
        cI * cr * ce1 * caεp * cΓ / (car2 * ceθ) * cE := by
    intro cI cr cs2π cs2πr cΓ caN cau car1 car2 caεp caεm ceN ceθ ce1 cE
      hs haN hau har1 har2 haεm heN heθ h1 h2 h3
    have h4 : caεp = caεm⁻¹ := eq_inv_of_mul_eq_one_left h3
    have h5 : cs2πr = cs2π * (cr * car1 / car2) := by rw [← h1]; field_simp [hs]
    rw [h5, h2, h4]; field_simp [hs, haN, hau, har1, har2, haεm, heN, heθ]
  rw [mul_assoc _ (Complex.exp _) (Complex.exp _), hexp_comb, hχ_pow]
  exact hcancel h2pi_ne (Complex.cpow_ne_zero_iff.mpr (Or.inl hN0))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hu1.ne')))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hr0)) (Complex.cpow_ne_zero_iff.mpr (Or.inl hr0))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hε0)) (Complex.exp_ne_zero (-(N : ℂ)))
    (Complex.exp_ne_zero (Complex.I * ((N : ℂ) + γ) * θ)) hr_sqrt hN_pow
    (by rw [← Complex.cpow_add _ _ hε0, add_neg_cancel, Complex.cpow_zero])

/-- Local Stokes-multiplier smoothing derivative limit: with polar singulant
$\chi = r e^{\mathrm{i}\theta}$, optimal truncation $N(\epsilon) = \lceil r / \epsilon^2 \rceil$,
and local coordinate $\theta = \epsilon \vartheta$,
$\epsilon^{2\gamma} \frac{\mathrm{d}\mathcal{S}}{\mathrm{d}\vartheta} \to
\mathrm{i}\sqrt{2\pi r}\,e^{-r\vartheta^2/2}$ as $\epsilon \to 0^+$. -/
theorem tendsto_stokesMultiplier_local_deriv {r : ℝ} (hr : 0 < r) (ϑ : ℝ) (γ : ℂ) :
    Tendsto (fun ε : ℝ ↦
        let N : ℕ := optimalTruncN r ε; let θ : ℂ := ((ε * ϑ : ℝ) : ℂ)
        let χ : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
        Complex.I * (r : ℂ) * Complex.exp (Complex.I * θ) *
          (ε : ℂ) ^ (2 * (N : ℂ) + 2 * γ - 1) * Complex.Gamma ((N : ℂ) + γ) /
          χ ^ ((N : ℂ) + γ) * Complex.exp (χ / (ε : ℂ) ^ 2))
      (𝓝[>] 0)
      (𝓝 (Complex.I * (Real.sqrt (2 * Real.pi * r) : ℂ) *
        Complex.exp (-((r * ϑ ^ 2 / 2 : ℝ) : ℂ)))) := by
  have htend_N : Tendsto (fun ε : ℝ ↦ optimalTruncN r ε) (𝓝[>] 0) atTop := by
    have hsq_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact sq_pos_of_pos hε
    have hsq0 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine tendsto_nat_ceil_atTop.comp ?_
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hsq0, hsq_pos⟩)).const_mul_atTop hr
  have hlog_lim : Tendsto (fun ε : ℝ ↦
      let N : ℕ := optimalTruncN r ε; let ω : ℝ := (N : ℝ) - r / ε ^ 2
      Complex.exp (((N : ℂ) + γ - 1 / 2) *
        ((Real.log (1 + ω * ε ^ 2 / r) : ℝ) : ℂ) - (ω : ℂ))) (𝓝[>] 0) (𝓝 1) := by
    have hexp0 : Tendsto (fun ε : ℝ ↦
        let N : ℕ := optimalTruncN r ε; let ω : ℝ := (N : ℝ) - r / ε ^ 2
        ((N : ℂ) + γ - 1 / 2) * ((Real.log (1 + ω * ε ^ 2 / r) : ℝ) : ℂ) - (ω : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε ^ 2 / r) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.div_const r
      have hlim0 : Tendsto (fun ε : ℝ ↦ (ε ^ 2 / r) + (1 + ‖γ - 1 / 2‖) * (ε ^ 2 / r))
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [add_zero, mul_zero] using
          h0.add ((tendsto_const_nhds (x := 1 + ‖γ - 1 / 2‖)).mul h0)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hlim0 (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      set N : ℕ := optimalTruncN r ε; set ω : ℝ := (N : ℝ) - r / ε ^ 2
      obtain ⟨hω0, hω1⟩ := optimalTruncN_sub_mem hr hε
      set u : ℝ := ω * ε ^ 2 / r
      have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hω0 (sq_nonneg ε)) hr.le
      have h1u : 0 < 1 + u := by linarith
      have hlog_le : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos h1u]
      have hlog_ge : u / (1 + u) ≤ Real.log (1 + u) := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u); rw [Real.log_inv] at h
        have h1inv : 1 - (1 + u)⁻¹ = u / (1 + u) :=
          (eq_div_iff h1u.ne').mpr (by rw [sub_mul, one_mul, inv_mul_cancel₀ h1u.ne']; ring)
        linarith
      have hsplit : ((N : ℂ) + γ - 1 / 2) * ((Real.log (1 + u) : ℝ) : ℂ) - (ω : ℂ) =
          ((((r / ε ^ 2) * Real.log (1 + u) - ω : ℝ) : ℂ)) +
            ((ω : ℂ) + (γ - 1 / 2)) * ((Real.log (1 + u) : ℝ) : ℂ) := by
        rw [show (N : ℂ) = ((r / ε ^ 2 : ℝ) : ℂ) + (ω : ℂ) by dsimp only [ω]; push_cast; ring]
        push_cast; ring
      have ht1 : ‖(((r / ε ^ 2) * Real.log (1 + u) - ω : ℝ) : ℂ)‖ ≤ ε ^ 2 / r := by
        rw [Complex.norm_real, Real.norm_eq_abs, show (r / ε ^ 2) * Real.log (1 + u) - ω =
            (r / ε ^ 2) * (Real.log (1 + u) - u) by dsimp only [u]; field_simp [hr.ne', hε.ne'],
          abs_mul, abs_of_pos (div_pos hr (sq_pos_of_pos hε)), abs_sub_comm,
          abs_of_nonneg (by linarith)]
        have hu_eq : u - u / (1 + u) = u ^ 2 / (1 + u) := by rw [sub_div' h1u.ne']; ring
        calc (r / ε ^ 2) * (u - Real.log (1 + u))
            ≤ (r / ε ^ 2) * (u ^ 2 / (1 + u)) := by gcongr; linarith
          _ ≤ (r / ε ^ 2) * u ^ 2 := by gcongr; exact div_le_self (sq_nonneg u) (by linarith)
          _ = ω ^ 2 * (ε ^ 2 / r) := by dsimp only [u]; field_simp [hr.ne', hε.ne']
          _ ≤ 1 * (ε ^ 2 / r) := by gcongr; nlinarith [sq_nonneg ω]
          _ = ε ^ 2 / r := one_mul _
      have ht2 : ‖((ω : ℂ) + (γ - 1 / 2)) * ((Real.log (1 + u) : ℝ) : ℂ)‖ ≤
          (1 + ‖γ - 1 / 2‖) * (ε ^ 2 / r) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul ((norm_add_le _ _).trans (by
          rw [Complex.norm_real, Real.norm_of_nonneg hω0]; linarith))
          ((abs_le.mpr ⟨by linarith [div_nonneg hu0 h1u.le], hlog_le⟩).trans
            (div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hω1.le) hr.le))
          (abs_nonneg _) (by positivity)
      rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
    simpa only [Function.comp_def, Complex.exp_zero] using
      (Complex.continuous_exp.tendsto 0).comp hexp0
  have hphase_lim : Tendsto (fun ε : ℝ ↦
      let N : ℕ := optimalTruncN r ε; let ω : ℝ := (N : ℝ) - r / ε ^ 2
      Complex.exp (Complex.I * (1 - (ω : ℂ) - γ) * ((ε * ϑ : ℝ) : ℂ) +
        ((r / ε ^ 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((ε * ϑ : ℝ) : ℂ)) - 1 -
          Complex.I * ((ε * ϑ : ℝ) : ℂ))))
      (𝓝[>] 0) (𝓝 (Complex.exp (-((r * ϑ ^ 2 / 2 : ℝ) : ℂ)))) := by
    rw [show (-((r * ϑ ^ 2 / 2 : ℝ) : ℂ)) = (0 : ℂ) + (-((r * ϑ ^ 2 / 2 : ℝ) : ℂ)) by ring]
    refine (Complex.continuous_exp.tendsto _).comp (Tendsto.add ?_ ?_)
    · refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (tendsto_const_mul_id_nhdsGT ((1 + ‖γ‖) * |ϑ|))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      obtain ⟨hω0, hω1⟩ := optimalTruncN_sub_mem hr hε
      set ω : ℝ := (optimalTruncN r ε : ℝ) - r / ε ^ 2
      have h1 : ‖1 - (ω : ℂ) - γ‖ ≤ 1 + ‖γ‖ := by
        rw [show 1 - (ω : ℂ) - γ = ((1 - ω : ℝ) : ℂ) - γ by push_cast; ring]
        exact (norm_sub_le _ _).trans (by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos hε]
      calc ‖1 - (ω : ℂ) - γ‖ * (ε * |ϑ|) ≤ (1 + ‖γ‖) * (ε * |ϑ|) := by gcongr
        _ = (1 + ‖γ‖) * |ϑ| * ε := by ring
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_mul_id_nhdsGT (r * |ϑ| ^ 3))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr (by positivity : (0 : ℝ) < |ϑ| + 1))] with ε hε
      have hεpos := hε.1; set z : ℂ := Complex.I * ((ε * ϑ : ℝ) : ℂ)
      have hz_norm : ‖z‖ = ε * |ϑ| := by
        dsimp only [z]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos hεpos]
      have hle : ‖z‖ ≤ 1 := by
        rw [hz_norm]
        exact (mul_le_mul hε.2.le (by linarith) (abs_nonneg _) (by positivity)).trans_eq
          (inv_mul_cancel₀ (by positivity))
      have hb := Complex.exp_bound hle (n := 3) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hb
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
        Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hb
      have hquad : ((r / ε ^ 2 : ℝ) : ℂ) * (z ^ 2 / 2) = -((r * ϑ ^ 2 / 2 : ℝ) : ℂ) := by
        dsimp only [z]; push_cast; rw [mul_pow, Complex.I_sq]; field_simp [hεpos.ne']
      rw [show ((r / ε ^ 2 : ℝ) : ℂ) * (Complex.exp z - 1 - z) - (-((r * ϑ ^ 2 / 2 : ℝ) : ℂ)) =
          ((r / ε ^ 2 : ℝ) : ℂ) * (Complex.exp z - (1 + z + z ^ 2 / 2)) by rw [← hquad]; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr.le (sq_nonneg ε))]
      calc (r / ε ^ 2) * ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖
          ≤ (r / ε ^ 2) * (‖z‖ ^ 3 * (4 * ((6 : ℝ) * 3)⁻¹)) := by
            gcongr; exact hb.trans_eq (by norm_num)
        _ ≤ (r / ε ^ 2) * ((ε * |ϑ|) ^ 3 * 1) := by
            rw [hz_norm]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by norm_num) (pow_nonneg (by positivity) 3))
              (by positivity)
        _ = r * |ϑ| ^ 3 * ε := by field_simp [hεpos.ne']
  have hprod := ((tendsto_const_nhds (x := Complex.I * (Real.sqrt (2 * Real.pi * r) : ℂ)).mul
    ((tendsto_Gamma_add_div_stirling γ).comp htend_N)).mul hlog_lim).mul hphase_lim
  simp only [Function.comp_def, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos Real.pi_pos (by positivity : (0 : ℝ) < 2 * (|ϑ| + 1)))]
    with ε hε
  refine stokesMultiplier_local_alg hr hε.1 ?_ γ
  rw [abs_mul, abs_of_pos hε.1]
  calc ε * |ϑ| < (Real.pi / (2 * (|ϑ| + 1))) * (|ϑ| + 1) :=
        mul_lt_mul' hε.2.le (by linarith) (abs_nonneg _) (div_pos Real.pi_pos (by positivity))
    _ = Real.pi / 2 := by field_simp [show |ϑ| + 1 ≠ 0 by positivity]

/-- Counterexample refuting the literal unscaled exponent `-r * θ^2 / 2` in the local
Stokes-multiplier derivative (with $\theta = \epsilon \vartheta$) for every $r > 0$ and
$\vartheta \neq 0$. -/
theorem not_tendsto_stokesMultiplier_local_source_literal {r : ℝ} (hr : 0 < r) {ϑ : ℝ}
    (hϑ : ϑ ≠ 0) :
    ¬ Tendsto (fun ε : ℝ ↦
        Complex.I * (Real.sqrt (2 * Real.pi * r) : ℂ) *
          Complex.exp (-((r * (ε * ϑ) ^ 2 / 2 : ℝ) : ℂ)))
      (𝓝[>] 0)
      (𝓝 (Complex.I * (Real.sqrt (2 * Real.pi * r) : ℂ) *
        Complex.exp (-((r * ϑ ^ 2 / 2 : ℝ) : ℂ)))) := by
  intro h
  have h0 : Tendsto (fun ε : ℝ ↦ Complex.I * (Real.sqrt (2 * Real.pi * r) : ℂ) *
        Complex.exp (-((r * (ε * ϑ) ^ 2 / 2 : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (Complex.I * (Real.sqrt (2 * Real.pi * r) : ℂ) * 1)) := by
    simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
      Complex.I * (Real.sqrt (2 * Real.pi * r) : ℂ) *
        Complex.exp (-((r * (ε * ϑ) ^ 2 / 2 : ℝ) : ℂ))).continuousAt
      (x := (0 : ℝ)).tendsto).mono_left nhdsWithin_le_nhds
  have hexp1 : Complex.exp (-((r * ϑ ^ 2 / 2 : ℝ) : ℂ)) = 1 :=
    (mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'))
      (tendsto_nhds_unique h0 h)).symm
  have hc := congrArg Complex.re hexp1
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.one_re,
    Real.exp_eq_one_iff] at hc
  linarith [div_pos (mul_pos hr (sq_pos_of_ne_zero hϑ)) two_pos]

/-- Gaussian Stokes jump integral: integrating the local Stokes-multiplier derivative across
the Stokes ray yields $[S]_-^+ \epsilon^{2\gamma} = 2\pi\mathrm{i}$. -/
theorem integral_stokesJump_gaussian {r : ℝ} (hr : 0 < r) :
    ∫ ϑ : ℝ, Complex.I * (Real.sqrt (2 * Real.pi * r) : ℂ) *
        Complex.exp (-((r * ϑ ^ 2 / 2 : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I := by
  have heq : (fun ϑ : ℝ ↦ Complex.I * (Real.sqrt (2 * Real.pi * r) : ℂ) *
        Complex.exp (-((r * ϑ ^ 2 / 2 : ℝ) : ℂ))) =
      fun ϑ : ℝ ↦ (Complex.I * (Real.sqrt (2 * Real.pi * r) : ℂ)) *
        Complex.ofRealCLM (Real.exp (-(r / 2) * ϑ ^ 2)) := by
    ext ϑ; rw [Complex.ofRealCLM_apply, ← Complex.ofReal_neg, ← Complex.ofReal_exp]; congr 2; ring
  rw [heq, integral_const_mul,
    Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_sq (half_pos hr)),
    Complex.ofRealCLM_apply, integral_gaussian (r / 2), mul_assoc, ← Complex.ofReal_mul,
    show Real.sqrt (2 * Real.pi * r) * Real.sqrt (Real.pi / (r / 2)) = 2 * Real.pi by
      rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * r * (Real.pi / (r / 2)) =
        (2 * Real.pi) ^ 2 by field_simp [hr.ne'], Real.sqrt_sq (by positivity)]]
  push_cast; ring

/-- Exact cancellation of $\epsilon$ in `outerRescaledU` when returning from $z = \epsilon \xi$
to $\xi$: for every real $\epsilon > 0$ and $\mu \neq 0$,
$\epsilon V_{\mathrm{exp}}(\epsilon \xi) = 2\pi\mathrm{i}\Lambda\,\xi^{-\mathrm{i}/(2\mu)}
\mathrm{e}^{-\xi^2/(4\mu)}$. -/
theorem outerRescaledU_exp_eq (Λ : ℂ) {μ : ℂ} (hμ : μ ≠ 0) {ε : ℝ} (hε : 0 < ε) (ξ : ℂ) :
    outerRescaledU (fun z : ℂ ↦
        2 * (Real.pi : ℂ) * Complex.I * stokesPrefactor Λ μ z /
          (ε : ℂ) ^ (2 * lateOrderGammaExp μ) *
          Complex.exp (-stokesSingulant μ z / (ε : ℂ) ^ 2)) (ε : ℂ) ξ =
      2 * (Real.pi : ℂ) * Complex.I * Λ * ξ ^ (-Complex.I / (2 * μ)) *
        Complex.exp (-ξ ^ 2 / (4 * μ)) := by
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have h2γ : (ε : ℂ) ^ (2 * lateOrderGammaExp μ) =
      (ε : ℂ) * (ε : ℂ) ^ (-Complex.I / (2 * μ)) := by
    rw [lateOrderGammaExp_apply]; nth_rw 2 [← Complex.cpow_one (ε : ℂ)]
    rw [← Complex.cpow_add _ _ hε0]; congr 1; ring
  rw [outerRescaledU_apply, stokesPrefactor_apply, TauCeti.ofReal_mul_cpow hε.le ξ, h2γ,
    show -stokesSingulant μ ((ε : ℂ) * ξ) / (ε : ℂ) ^ 2 = -ξ ^ 2 / (4 * μ) by
      rw [stokesSingulant_apply]; field_simp [hμ, hε0]]
  field_simp [hε0, Complex.cpow_ne_zero_iff.mpr (Or.inl hε0)]

end MatchedAsymptotics

end Papers.arxiv_2307_10508

end
