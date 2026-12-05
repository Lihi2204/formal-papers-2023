module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel López Garza, "Finite Transforms
   with Applications to Bessel Differential Equations of Order Higher than Two",
   arXiv:2303.08853, https://arxiv.org/abs/2303.08853v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2303_08853.CauchyAlgebra
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-!
# Bessel Differential Operator and Finite Transform Induced by Bessel Functions

This module formalizes Section 3, Example 1 of Gabriel López Garza,
*Finite Transforms with Applications to Bessel Differential Equations of Order Higher than Two*
(`arXiv:2303.08853`).

## Main declarations

- `Papers.arxiv_2303_08853.besselMonomial`: Bessel basis functions
  `f_{n,ν}(t) = (t/2)^{2n+ν} / (Γ(ν + n + 1) n!)`.
- `Papers.arxiv_2303_08853.besselOp`: Bessel differential operator
  `L_ν f(t) = t⁻¹ d/dt (t f'(t)) - (ν² / t²) f(t)`.
- `Papers.arxiv_2303_08853.besselOp_besselMonomial_succ` and
  `Papers.arxiv_2303_08853.besselOp_besselMonomial_zero`: concrete shift realization
  `L_ν f_{n+1,ν} = f_{n,ν}` and `L_ν f_{0,ν} = 0`.
- `Papers.arxiv_2303_08853.hasSum_besselOp_shift`: left-shift property of the Bessel transform
  `\mathcal{T}_{B_ν}[L_ν f] = l \mathcal{T}_{B_ν}[f]`.
- `Papers.arxiv_2303_08853.tendsto_besselSeries_div_zero`,
  `Papers.arxiv_2303_08853.tendsto_besselSeries_zero`: coefficient extraction at `t → 0⁺`
  (, generalized to all `ν ≥ 0`).
- `Papers.arxiv_2303_08853.hasSum_besselJ_besselMonomial`,
  `Papers.arxiv_2303_08853.hasSum_besselI_besselMonomial`,
  `Papers.arxiv_2303_08853.hasSum_kelvinBer`, `Papers.arxiv_2303_08853.hasSum_kelvinBei`:
  Bessel transform expansions of `J_ν`, `I_ν`, `Ber_ν`, and `Bei_ν` (–).
- `Papers.arxiv_2303_08853.hasSum_sinh_besselHalf`: half-order example
  `I_{1/2}(t) = √(2/(πt)) sinh t`.

## Source correspondence

- Section 3, Example 1, Equations `(\ref{gg6})`,
  `(\ref{gg7})`, `(\ref{bet1})`, `(\ref{bet2})`, `(\ref{bet3})`, `(\ref{bet4})`, `(\ref{bet5})`,
  `(\ref{bet6})`, `(\ref{limB})`, and the half-integer order formula for `I_{1/2}(t)`.

## Formalization Notes

- Equation `(\ref{bet6})` prints `\{0, -1, 0, 1, \dots\}` for `\mathcal{T}_{B_0}[\mathrm{Bei}(t)]`;
  evaluating `(\ref{bet4})` at `ν = 0` gives
  `\{\sin(n\pi/2)\} = \{0, 1, 0, -1, \dots\} = s/(1 + s^2)`.
- Equation `(\ref{limB})` writes `a_m = \lim_{t \to 0} L_\nu^m f(t)` without dividing by
  `f_{0,\nu}(t)`; for `ν > 0`, `f_{0,\nu}(0) = 0`, so the general formula is
  `a_m = \lim_{t \to 0^+} L_\nu^m f(t) / f_{0,\nu}(t)`.
-/

public section

namespace Papers.arxiv_2303_08853

open PowerSeries Filter Topology

section BesselBasisAndOperator

/-- The `n`-th Bessel basis monomial `f_{n,ν}(t) = (t / 2) ^ (2n + ν) / (Γ(ν + n + 1) * n!)`
(`arXiv:2303.08853`, Section 3, Example 1). -/
noncomputable def besselMonomial (ν : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (t / 2) ^ (2 * (n : ℝ) + ν) / (Real.Gamma (ν + n + 1) * (n.factorial : ℝ))

theorem besselMonomial_def (ν : ℝ) (n : ℕ) (t : ℝ) :
    besselMonomial ν n t =
      (t / 2) ^ (2 * (n : ℝ) + ν) / (Real.Gamma (ν + n + 1) * (n.factorial : ℝ)) := by
  unfold besselMonomial; rfl

/-- Zeroth Bessel basis monomial `f_{0,ν}(t) = (t / 2)^ν / Γ(ν + 1)`. -/
theorem besselMonomial_zero (ν t : ℝ) :
    besselMonomial ν 0 t = (t / 2) ^ ν / Real.Gamma (ν + 1) := by
  simp [besselMonomial]

/-- For `ν = 0`, the zeroth Bessel monomial is identically `1`. -/
theorem besselMonomial_zero_zero (t : ℝ) :
    besselMonomial 0 0 t = 1 := by
  simp [besselMonomial, Real.rpow_zero (t / 2)]

/-- Positivity of `besselMonomial ν n t` for `ν ≥ 0` and `t > 0`. -/
theorem besselMonomial_pos {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (n : ℕ) :
    0 < besselMonomial ν n t := by
  rw [besselMonomial_def]
  have h1 : 0 < (t / 2) ^ (2 * (n : ℝ) + ν) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < Real.Gamma (ν + n + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

/-- The Bessel differential operator `L_ν f(t) = t⁻¹ d/dt (t f'(t)) - (ν² / t²) f(t)`
(`arXiv:2303.08853`, Section 3, Example 1). -/
noncomputable def besselOp (ν : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  t⁻¹ * deriv (fun s ↦ s * deriv f s) t - (ν ^ 2 / t ^ 2) * f t

theorem besselOp_def (ν : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    besselOp ν f t = t⁻¹ * deriv (fun s ↦ s * deriv f s) t - (ν ^ 2 / t ^ 2) * f t := by
  unfold besselOp; rfl

private lemma hasDerivAt_half_rpow (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (s / 2) ^ α) (α / 2 * (t / 2) ^ (α - 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have hp : HasDerivAt (fun s : ℝ ↦ (s / 2) ^ α) (1 / 2 * α * (t / 2) ^ (α - 1)) t :=
    hlin.rpow_const (Or.inl (by positivity))
  convert hp using 1
  ring

private lemma deriv_half_rpow (α : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ (s / 2) ^ α) t = α / 2 * (t / 2) ^ (α - 1) :=
  (hasDerivAt_half_rpow α ht).deriv

private lemma hasDerivAt_id_mul_deriv_half_rpow (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s * deriv (fun u : ℝ ↦ (u / 2) ^ α) s)
      (α * (α / 2) * (t / 2) ^ (α - 1)) t := by
  have heq : (fun s : ℝ ↦ s * deriv (fun u : ℝ ↦ (u / 2) ^ α) s) =ᶠ[𝓝 t]
      (fun s : ℝ ↦ α * (s / 2) ^ α) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    rw [deriv_half_rpow α hs]
    have hsplit : (s / 2) ^ α = (s / 2) ^ (α - 1) * (s / 2) := by
      conv_lhs => rw [show α = (α - 1) + 1 by ring]
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    rw [hsplit]
    ring
  simpa [mul_assoc] using ((hasDerivAt_half_rpow α ht).const_mul α).congr_of_eventuallyEq heq

/-- Action of `L_ν` on a pure power `(t / 2) ^ α` for `t > 0`:
`L_ν [s ↦ (s / 2)^α](t) = ((α^2 - ν^2) / 4) * (t / 2)^(α - 2)`. -/
theorem besselOp_half_rpow (ν α : ℝ) {t : ℝ} (ht : 0 < t) :
    besselOp ν (fun s : ℝ ↦ (s / 2) ^ α) t = ((α ^ 2 - ν ^ 2) / 4) * (t / 2) ^ (α - 2) := by
  rw [besselOp_def, (hasDerivAt_id_mul_deriv_half_rpow α ht).deriv]
  have hsplit : (t / 2) ^ α = (t / 2) ^ (α - 2) * (t / 2) ^ (2 : ℝ) := by
    conv_lhs => rw [show α = (α - 2) + 2 by ring]
    rw [Real.rpow_add (by positivity)]
  have hsplit1 : (t / 2) ^ (α - 1) = (t / 2) ^ (α - 2) * (t / 2) ^ (1 : ℝ) := by
    conv_lhs => rw [show α - 1 = (α - 2) + 1 by ring]
    rw [Real.rpow_add (by positivity)]
  rw [hsplit, hsplit1, Real.rpow_one, Real.rpow_two]
  have ht0 : t ≠ 0 := ne_of_gt ht
  field_simp [ht0]
  ring

private lemma besselOp_const_mul (ν c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    besselOp ν (fun s ↦ c * f s) t = c * besselOp ν f t := by
  rw [besselOp_def, besselOp_def]
  have h1 : (fun s ↦ s * deriv (fun u ↦ c * f u) s) = (fun s ↦ c * (s * deriv f s)) := by
    ext s
    rw [deriv_const_mul_field]
    ring
  rw [h1, deriv_const_mul_field]
  ring

/-- Equation `(\ref{gg7})`: `L_ν f_{0,ν}(t) = 0` for all `t > 0`. -/
theorem besselOp_besselMonomial_zero (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    besselOp ν (besselMonomial ν 0) t = 0 := by
  have heq : besselMonomial ν 0 = fun s ↦ (Real.Gamma (ν + 1))⁻¹ * (s / 2) ^ ν := by
    ext s
    simp [besselMonomial, div_eq_inv_mul]
  rw [heq, besselOp_const_mul, besselOp_half_rpow ν ν ht]
  ring

/-- Equation `(\ref{gg6})`: `L_ν f_{n+1,ν}(t) = f_{n,ν}(t)` for `ν ≥ 0`, `n ∈ ℕ`, and `t > 0`. -/
theorem besselOp_besselMonomial_succ {ν : ℝ} (hν : 0 ≤ ν) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    besselOp ν (besselMonomial ν (n + 1)) t = besselMonomial ν n t := by
  have heq : besselMonomial ν (n + 1) = fun s ↦
      (Real.Gamma (ν + (n + 1 : ℕ) + 1) * ((n + 1).factorial : ℝ))⁻¹ *
        (s / 2) ^ (2 * ((n + 1 : ℕ) : ℝ) + ν) := by
    ext s
    simp [besselMonomial, div_eq_inv_mul]
  rw [heq, besselOp_const_mul, besselOp_half_rpow ν _ ht]
  have hGamma : Real.Gamma (ν + (n + 1 : ℕ) + 1) = (ν + n + 1) * Real.Gamma (ν + n + 1) := by
    have harg : ν + (n + 1 : ℕ) + 1 = (ν + n + 1) + 1 := by push_cast; ring
    rw [harg, Real.Gamma_add_one (by positivity)]
  have hGamma_ne : Real.Gamma (ν + n + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have hvn_ne : ν + (n : ℝ) + 1 ≠ 0 := by positivity
  have hfact_ne : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hexp : 2 * ((n + 1 : ℕ) : ℝ) + ν - 2 = 2 * (n : ℝ) + ν := by push_cast; ring
  have hnum : ((2 * ((n + 1 : ℕ) : ℝ) + ν) ^ 2 - ν ^ 2) / 4 =
      ((n + 1 : ℕ) : ℝ) * (ν + (n : ℝ) + 1) := by
    push_cast; ring
  rw [hexp, hnum, hGamma, Nat.factorial_succ, Nat.cast_mul, besselMonomial_def]
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hGamma_ne, hvn_ne, hfact_ne, hn1_ne]

/-- Termwise left-shift property of the Bessel transform (`arXiv:2303.08853`, Section 3):
if `L_ν f t = ∑' n, a n * L_ν (f_{n,ν}) t` on `t > 0`, then
`L_ν f t = ∑' n, a (n + 1) * f_{n,ν}(t)`. -/
theorem hasSum_besselOp_shift {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t)
    (a : ℕ → ℝ) (f : ℝ → ℝ)
    (hLf : HasSum (fun n ↦ a n * besselOp ν (besselMonomial ν n) t) (besselOp ν f t)) :
    HasSum (fun n ↦ a (n + 1) * besselMonomial ν n t) (besselOp ν f t) := by
  rw [← hasSum_nat_add_iff' 1] at hLf
  simp only [Finset.sum_range_one, besselOp_besselMonomial_zero ν ht, mul_zero] at hLf
  simpa [besselOp_besselMonomial_succ hν _ ht] using hLf

end BesselBasisAndOperator

section LimitRecovery

private lemma gamma_add_one_le_gamma_add_nat_add_one {ν : ℝ} (hν : 0 ≤ ν) (n : ℕ) :
    Real.Gamma (ν + 1) ≤ Real.Gamma (ν + n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have harg : ν + (n + 1 : ℕ) + 1 = (ν + n + 1) + 1 := by push_cast; ring
    have hpos_arg : 0 < ν + (n : ℝ) + 1 := by positivity
    rw [harg, Real.Gamma_add_one (ne_of_gt hpos_arg)]
    have hpos : 0 < Real.Gamma (ν + n + 1) := Real.Gamma_pos_of_pos hpos_arg
    have hge1 : 1 ≤ ν + (n : ℝ) + 1 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    nlinarith

/-- Ratio bound `f_{k+1,ν}(t) / f_{0,ν}(t) ≤ (t/2)^2 * ((t/2)^2)^k / k!` for `ν ≥ 0` and `t > 0`. -/
theorem besselMonomial_succ_div_zero_le {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (k : ℕ) :
    besselMonomial ν (k + 1) t / besselMonomial ν 0 t ≤
      (t / 2) ^ 2 * ((t / 2) ^ 2) ^ k / (k.factorial : ℝ) := by
  have ht2 : 0 < t / 2 := by positivity
  have hG0 : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hGk : Real.Gamma (ν + 1) ≤ Real.Gamma (ν + (k + 1 : ℕ) + 1) :=
    gamma_add_one_le_gamma_add_nat_add_one hν (k + 1)
  have hGk_pos : 0 < Real.Gamma (ν + (k + 1 : ℕ) + 1) := lt_of_lt_of_le hG0 hGk
  have hfact_le : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have hfact_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow : (t / 2) ^ (2 * ((k + 1 : ℕ) : ℝ) + ν) / (t / 2) ^ ν =
      (t / 2) ^ 2 * ((t / 2) ^ 2) ^ k := by
    rw [← Real.rpow_sub ht2]
    have hexp : 2 * ((k + 1 : ℕ) : ℝ) + ν - ν = (2 : ℝ) + 2 * (k : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_add ht2, Real.rpow_two, Real.rpow_mul (le_of_lt ht2), Real.rpow_two,
      Real.rpow_natCast]
  have hquot : besselMonomial ν (k + 1) t / besselMonomial ν 0 t =
      ((t / 2) ^ (2 * ((k + 1 : ℕ) : ℝ) + ν) / (t / 2) ^ ν) *
        (Real.Gamma (ν + 1) / (Real.Gamma (ν + (k + 1 : ℕ) + 1) * ((k + 1).factorial : ℝ))) := by
    rw [besselMonomial_def, besselMonomial_zero]
    field_simp [ne_of_gt hG0, ne_of_gt hGk_pos, ne_of_gt (Real.rpow_pos_of_pos ht2 ν)]
  rw [hquot, hpow]
  have hfrac : Real.Gamma (ν + 1) / (Real.Gamma (ν + (k + 1 : ℕ) + 1) * ((k + 1).factorial : ℝ)) ≤
      1 / (k.factorial : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hfact_pos, one_mul]
    calc
      Real.Gamma (ν + 1) * (k.factorial : ℝ) ≤
          Real.Gamma (ν + (k + 1 : ℕ) + 1) * (k.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hGk (le_of_lt hfact_pos)
      _ ≤ Real.Gamma (ν + (k + 1 : ℕ) + 1) * ((k + 1).factorial : ℝ) :=
        mul_le_mul_of_nonneg_left hfact_le (le_of_lt hGk_pos)
  calc
    (t / 2) ^ 2 * ((t / 2) ^ 2) ^ k *
        (Real.Gamma (ν + 1) / (Real.Gamma (ν + (k + 1 : ℕ) + 1) * ((k + 1).factorial : ℝ)))
      ≤ (t / 2) ^ 2 * ((t / 2) ^ 2) ^ k * (1 / (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = (t / 2) ^ 2 * ((t / 2) ^ 2) ^ k / (k.factorial : ℝ) := by ring

private lemma summable_exp_bound_besselSeries {ν C R t : ℝ} (hR : 0 ≤ R) (ht : 0 < t) :
    Summable (fun n : ℕ ↦ (C * R ^ n) * besselMonomial ν n t) := by
  by_cases hR0 : R = 0
  · subst hR0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hI := Real.hasSum_besselI ν (t * Real.sqrt R)
    refine (hI.summable.mul_left (C * (Real.sqrt R) ^ (-ν))).congr fun n ↦ ?_
    rw [besselMonomial_def]
    have hsplit : ((t * Real.sqrt R) / 2) ^ (2 * (n : ℝ) + ν) =
        (t / 2) ^ (2 * (n : ℝ) + ν) * (Real.sqrt R) ^ (2 * (n : ℝ) + ν) := by
      rw [mul_div_right_comm, Real.mul_rpow (by positivity) (by positivity)]
    have hsqrt_pow : (Real.sqrt R) ^ (2 * (n : ℝ) + ν) = R ^ n * (Real.sqrt R) ^ ν := by
      rw [Real.rpow_add (Real.sqrt_pos.mpr hRpos), Real.rpow_mul (Real.sqrt_nonneg R),
        Real.rpow_two, Real.sq_sqrt hR, Real.rpow_natCast]
    have hcancel : (Real.sqrt R) ^ (-ν) * (Real.sqrt R) ^ ν = 1 := by
      rw [← Real.rpow_add (Real.sqrt_pos.mpr hRpos), neg_add_cancel, Real.rpow_zero]
    have hadd : (n : ℝ) + ν + 1 = ν + (n : ℝ) + 1 := by ring
    rw [hsplit, hsqrt_pow, hadd]
    calc
      C * (Real.sqrt R) ^ (-ν) *
          ((t / 2) ^ (2 * (n : ℝ) + ν) * (R ^ n * (Real.sqrt R) ^ ν) /
            ((n.factorial : ℝ) * Real.Gamma (ν + (n : ℝ) + 1)))
        = (C * R ^ n) * ((t / 2) ^ (2 * (n : ℝ) + ν) /
            (Real.Gamma (ν + (n : ℝ) + 1) * (n.factorial : ℝ))) *
            ((Real.sqrt R) ^ (-ν) * (Real.sqrt R) ^ ν) := by ring
      _ = (C * R ^ n) * ((t / 2) ^ (2 * (n : ℝ) + ν) /
            (Real.Gamma (ν + (n : ℝ) + 1) * (n.factorial : ℝ))) := by
        rw [hcancel, mul_one]

private lemma besselSeries_tail_term_norm_le {ν C R t : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (ht : 0 < t) (ht1 : t ≤ 1) (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ C * R ^ n) (k : ℕ) :
    ‖a (k + 1) * besselMonomial ν (k + 1) t / besselMonomial ν 0 t‖ ≤
      C * R * (t / 2) ^ 2 * ((R * (1 / 2 : ℝ) ^ 2) ^ k / (k.factorial : ℝ)) := by
  have hf0 : 0 < besselMonomial ν 0 t := besselMonomial_pos hν ht 0
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (besselMonomial_pos hν ht (k + 1)),
    abs_of_pos hf0]
  have hnonneg1 : 0 ≤ besselMonomial ν (k + 1) t / besselMonomial ν 0 t :=
    div_nonneg (le_of_lt (besselMonomial_pos hν ht (k + 1))) (le_of_lt hf0)
  have hnonneg2 : 0 ≤ C * R ^ (k + 1) := mul_nonneg hC (pow_nonneg hR (k + 1))
  have hterm : |a (k + 1)| * (besselMonomial ν (k + 1) t / besselMonomial ν 0 t) ≤
      (C * R ^ (k + 1)) * ((t / 2) ^ 2 * ((t / 2) ^ 2) ^ k / (k.factorial : ℝ)) :=
    mul_le_mul (ha (k + 1)) (besselMonomial_succ_div_zero_le hν ht k) hnonneg1 hnonneg2
  have hsq : R * (t / 2) ^ 2 ≤ R * (1 / 2 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hR
  have hpow_le : (R * (t / 2) ^ 2) ^ k ≤ (R * (1 / 2 : ℝ) ^ 2) ^ k :=
    pow_le_pow_left₀ (by positivity) hsq k
  have hfact_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have halg : (C * R ^ (k + 1)) * ((t / 2) ^ 2 * ((t / 2) ^ 2) ^ k / (k.factorial : ℝ)) =
      C * R * (t / 2) ^ 2 * ((R * (t / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
    rw [pow_succ', mul_pow]; ring
  calc
    |a (k + 1)| * besselMonomial ν (k + 1) t / besselMonomial ν 0 t
      = |a (k + 1)| * (besselMonomial ν (k + 1) t / besselMonomial ν 0 t) := by ring
    _ ≤ (C * R ^ (k + 1)) * ((t / 2) ^ 2 * ((t / 2) ^ 2) ^ k / (k.factorial : ℝ)) := hterm
    _ = C * R * (t / 2) ^ 2 * ((R * (t / 2) ^ 2) ^ k / (k.factorial : ℝ)) := halg
    _ ≤ C * R * (t / 2) ^ 2 * ((R * (1 / 2 : ℝ) ^ 2) ^ k / (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow_le (le_of_lt hfact_pos))
        (by positivity)

private lemma norm_besselSeries_div_sub_le {ν C R t : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (ht : 0 < t) (ht1 : t ≤ 1) (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ C * R ^ n) :
    |(∑' n, a n * besselMonomial ν n t) / besselMonomial ν 0 t - a 0| ≤
      C * R * (t / 2) ^ 2 * ∑' k : ℕ, (R * (1 / 2 : ℝ) ^ 2) ^ k / (k.factorial : ℝ) := by
  have hf0 : 0 < besselMonomial ν 0 t := besselMonomial_pos hν ht 0
  have hsum : Summable (fun n ↦ a n * besselMonomial ν n t) := by
    have hdom := summable_exp_bound_besselSeries (ν := ν) (C := C) hR ht
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (besselMonomial_pos hν ht n)]
    exact mul_le_mul_of_nonneg_right (ha n) (le_of_lt (besselMonomial_pos hν ht n))
  rw [hsum.tsum_eq_zero_add, add_div, mul_div_cancel_right₀ _ (ne_of_gt hf0),
    add_sub_cancel_left,
    ← tsum_div_const (f := fun k ↦ a (k + 1) * besselMonomial ν (k + 1) t)
      (a := besselMonomial ν 0 t)]
  have htail_dom : Summable (fun k : ℕ ↦
      C * R * (t / 2) ^ 2 * ((R * (1 / 2 : ℝ) ^ 2) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (R * (1 / 2 : ℝ) ^ 2)).mul_left (C * R * (t / 2) ^ 2)
  have htail_abs : ∀ k : ℕ, |a (k + 1) * besselMonomial ν (k + 1) t / besselMonomial ν 0 t| ≤
      C * R * (t / 2) ^ 2 * ((R * (1 / 2 : ℝ) ^ 2) ^ k / (k.factorial : ℝ)) := by
    intro k
    simpa only [Real.norm_eq_abs] using besselSeries_tail_term_norm_le hν hC hR ht ht1 a ha k
  have htail_sum : Summable (fun k : ℕ ↦
      a (k + 1) * besselMonomial ν (k + 1) t / besselMonomial ν 0 t) :=
    (hsum.comp_injective (add_left_injective 1)).div_const (besselMonomial ν 0 t)
  have hupper :
      ∑' k, a (k + 1) * besselMonomial ν (k + 1) t / besselMonomial ν 0 t ≤
        ∑' k, C * R * (t / 2) ^ 2 * ((R * (1 / 2 : ℝ) ^ 2) ^ k / (k.factorial : ℝ)) :=
    htail_sum.tsum_le_tsum (fun k ↦ (abs_le.mp (htail_abs k)).2) htail_dom
  have hlower :
      -(∑' k, C * R * (t / 2) ^ 2 * ((R * (1 / 2 : ℝ) ^ 2) ^ k / (k.factorial : ℝ))) ≤
        ∑' k, a (k + 1) * besselMonomial ν (k + 1) t / besselMonomial ν 0 t := by
    rw [← tsum_neg]
    exact htail_dom.neg.tsum_le_tsum (fun k ↦ (abs_le.mp (htail_abs k)).1) htail_sum
  have heq_mul :
      ∑' k, C * R * (t / 2) ^ 2 * ((R * (1 / 2 : ℝ) ^ 2) ^ k / (k.factorial : ℝ)) =
        C * R * (t / 2) ^ 2 * ∑' k : ℕ, (R * (1 / 2 : ℝ) ^ 2) ^ k / (k.factorial : ℝ) :=
    tsum_mul_left (a := C * R * (t / 2) ^ 2)
      (f := fun k : ℕ ↦ (R * (1 / 2 : ℝ) ^ 2) ^ k / (k.factorial : ℝ))
  rw [← heq_mul]
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Repaired limit extraction formula ( for general `ν ≥ 0`):
if `g(t) = ∑' n, a n * f_{n,ν}(t)` has exponentially bounded coefficients `|a n| ≤ C * R ^ n`,
then `lim_{t → 0⁺} g(t) / f_{0,ν}(t) = a 0`. Applying this to `L_ν^{[m]} f` yields `a m`. -/
theorem tendsto_besselSeries_div_zero {ν C R : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ C * R ^ n) :
    Tendsto (fun t ↦ (∑' n, a n * besselMonomial ν n t) / besselMonomial ν 0 t)
      (𝓝[>] 0) (𝓝 (a 0)) := by
  let M : ℝ := ∑' k : ℕ, (R * (1 / 2 : ℝ) ^ 2) ^ k / (k.factorial : ℝ)
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |(∑' n, a n * besselMonomial ν n t) / besselMonomial ν 0 t - a 0| ≤
        C * R * (t / 2) ^ 2 * M := by
    filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht ht1
    exact norm_besselSeries_div_sub_le hν hC hR ht ht1.2 a ha
  have hzero : Tendsto (fun t : ℝ ↦ C * R * (t / 2) ^ 2 * M) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ C * R * (t / 2) ^ 2 * M) := by fun_prop
    convert hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
    ring
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero)

/-- Equation `(\ref{limB})` for `ν = 0`: since `f_{0,0}(t) = 1` for `t > 0`,
`lim_{t → 0⁺} g(t) = a 0`. -/
theorem tendsto_besselSeries_zero {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ C * R ^ n) :
    Tendsto (fun t ↦ ∑' n, a n * besselMonomial 0 n t) (𝓝[>] 0) (𝓝 (a 0)) := by
  have h := tendsto_besselSeries_div_zero le_rfl hC hR a ha
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [besselMonomial_zero_zero t, div_one]

end LimitRecovery

section BesselFunctionTransforms

/-- Equation `(\ref{bet1})`: `J_ν(t) = ∑_{n=0}^∞ (-1)^n f_{n,ν}(t)`, so
`\mathcal{T}_{B_ν}[J_ν] = \{(-1)^n\} = (1 + s)⁻¹`. -/
theorem hasSum_besselJ_besselMonomial (ν t : ℝ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * besselMonomial ν n t) (Real.besselJ ν t) := by
  refine (Real.hasSum_besselJ ν t).congr_fun fun n ↦ ?_
  rw [besselMonomial_def]
  have hadd : (n : ℝ) + ν + 1 = ν + (n : ℝ) + 1 := by ring
  rw [hadd]
  ring

/-- Equation `(\ref{bet2})`: `I_ν(t) = ∑_{n=0}^∞ 1 * f_{n,ν}(t)`, so
`\mathcal{T}_{B_ν}[I_ν] = \{1, 1, 1, \dots\} = (1 - s)⁻¹`. -/
theorem hasSum_besselI_besselMonomial (ν t : ℝ) :
    HasSum (fun n : ℕ ↦ (1 : ℝ) * besselMonomial ν n t) (Real.besselI ν t) := by
  refine (Real.hasSum_besselI ν t).congr_fun fun n ↦ ?_
  rw [besselMonomial_def]
  have hadd : (n : ℝ) + ν + 1 = ν + (n : ℝ) + 1 := by ring
  rw [hadd]
  ring

/-- Kelvin function `Ber_ν(t) = ∑_{n=0}^∞ cos((3ν + 2n)π / 4) f_{n,ν}(t)`
(`arXiv:2303.08853`, Section 3, Example 1, Equation `(\ref{bet3})`). -/
noncomputable def kelvinBer (ν t : ℝ) : ℝ :=
  ∑' n : ℕ, Real.cos ((3 * ν + 2 * (n : ℝ)) * Real.pi / 4) * besselMonomial ν n t

/-- Kelvin function `Bei_ν(t) = ∑_{n=0}^∞ sin((3ν + 2n)π / 4) f_{n,ν}(t)`
(`arXiv:2303.08853`, Section 3, Example 1, Equation `(\ref{bet4})`). -/
noncomputable def kelvinBei (ν t : ℝ) : ℝ :=
  ∑' n : ℕ, Real.sin ((3 * ν + 2 * (n : ℝ)) * Real.pi / 4) * besselMonomial ν n t

/-- Summability of the Kelvin series for `Ber_ν(t)` when `ν ≥ 0` and `t > 0`. -/
theorem summable_kelvinBer {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) :
    Summable (fun n : ℕ ↦
      Real.cos ((3 * ν + 2 * (n : ℝ)) * Real.pi / 4) * besselMonomial ν n t) := by
  refine Summable.of_norm_bounded (hasSum_besselI_besselMonomial ν t).summable fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (besselMonomial_pos hν ht n), one_mul]
  exact mul_le_of_le_one_left (le_of_lt (besselMonomial_pos hν ht n)) (Real.abs_cos_le_one _)

/-- Summability of the Kelvin series for `Bei_ν(t)` when `ν ≥ 0` and `t > 0`. -/
theorem summable_kelvinBei {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) :
    Summable (fun n : ℕ ↦
      Real.sin ((3 * ν + 2 * (n : ℝ)) * Real.pi / 4) * besselMonomial ν n t) := by
  refine Summable.of_norm_bounded (hasSum_besselI_besselMonomial ν t).summable fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (besselMonomial_pos hν ht n), one_mul]
  exact mul_le_of_le_one_left (le_of_lt (besselMonomial_pos hν ht n)) (Real.abs_sin_le_one _)

/-- Equation `(\ref{bet3})`: `\mathcal{T}_{B_ν}[Ber_ν] = \{\cos((3ν + 2n)π / 4)\}`. -/
theorem hasSum_kelvinBer {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ Real.cos ((3 * ν + 2 * (n : ℝ)) * Real.pi / 4) * besselMonomial ν n t)
      (kelvinBer ν t) :=
  (summable_kelvinBer hν ht).hasSum

/-- Equation `(\ref{bet4})`: `\mathcal{T}_{B_ν}[Bei_ν] = \{\sin((3ν + 2n)π / 4)\}`. -/
theorem hasSum_kelvinBei {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ Real.sin ((3 * ν + 2 * (n : ℝ)) * Real.pi / 4) * besselMonomial ν n t)
      (kelvinBei ν t) :=
  (summable_kelvinBei hν ht).hasSum

/-- Equation `(\ref{bet5})`: at `ν = 0`,
`\mathcal{T}_{B_0}[Ber_0] = \{1, 0, -1, 0, \dots\} = (1 + s^2)⁻¹`. -/
theorem kelvinBer_zero_transform :
    mk (fun n : ℕ ↦ Real.cos ((3 * (0 : ℝ) + 2 * (n : ℝ)) * Real.pi / 4)) =
      cosHalfPiSeries := by
  ext n
  rw [coeff_mk, coeff_cosHalfPiSeries]
  congr 1
  ring

/-- Equation `(\ref{bet6})` (sign corrected): at `ν = 0`,
`\mathcal{T}_{B_0}[Bei_0] = \{0, 1, 0, -1, \dots\} = s (1 + s^2)⁻¹`. -/
theorem kelvinBei_zero_transform :
    mk (fun n : ℕ ↦ Real.sin ((3 * (0 : ℝ) + 2 * (n : ℝ)) * Real.pi / 4)) =
      sinHalfPiSeries := by
  ext n
  rw [coeff_mk, coeff_sinHalfPiSeries]
  congr 1
  ring

/-- Half-integer order example (`arXiv:2303.08853`, Section 3, Example 1):
since `I_{1/2}(t) = √(2 / (π t)) sinh t` for `t > 0`, its `B_{1/2}`-transform sequence is
`\{1, 1, 1, \dots\} = (1 - s)⁻¹`. -/
theorem hasSum_sinh_besselHalf {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ (1 : ℝ) * besselMonomial (1 / 2) n t)
      (Real.sqrt (2 / (Real.pi * t)) * Real.sinh t) := by
  rw [← Real.besselI_one_half ht]
  exact hasSum_besselI_besselMonomial (1 / 2) t

/-- Companion half-integer order formula (`arXiv:2303.08853`, Section 3, Example 1):
`I_{-1/2}(t) = √(2 / (π t)) cosh t` has `B_{-1/2}`-transform sequence `\{1, 1, 1, \dots\}`. -/
theorem hasSum_cosh_besselNegHalf {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ (1 : ℝ) * besselMonomial (-1 / 2) n t)
      (Real.sqrt (2 / (Real.pi * t)) * Real.cosh t) := by
  rw [← Real.besselI_neg_one_half ht]
  exact hasSum_besselI_besselMonomial (-1 / 2) t

end BesselFunctionTransforms

end Papers.arxiv_2303_08853
