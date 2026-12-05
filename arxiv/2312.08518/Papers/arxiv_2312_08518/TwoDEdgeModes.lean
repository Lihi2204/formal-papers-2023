module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ridvan Ozdemir, Junshan Lin, "A rigorous
   mathematical theory for topological phases and edge modes in spring-mass mechanical systems",
   arXiv:2312.08518, https://arxiv.org/abs/2312.08518, DOI:
   https://doi.org/10.1098/rspa.2023.0910. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08518.Defs
public import Papers.arxiv_2312_08518.TwoDBandsAndGap
public import Papers.arxiv_2312_08518.TwoDTransfer

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Honeycomb Edge Modes

Formalization of the two-dimensional glued honeycomb interface edge-mode construction
(`two_d_main_thm`) and formalization-notes counterexamples (`left_bulk_literal_counterexample`,
`l1070_counterexample`, `l1075_counterexample`). Uses standard Lean axioms.

## Formalization notes

* `left_bulk_literal_counterexample` refutes the literal negative-Hooke-sign left-bulk equations.
* `l1070_counterexample` and `l1075_counterexample` refute two intermediate gap-difference bounds in
  the source proof; the main gap inclusions and edge-mode existence hold unconditionally via
  `omegaSq1_mem_gap`, `omegaSq2_mem_gap`, and `two_d_main_thm`.
-/

public section

namespace Papers.arxiv_2312_08518

open Complex Real Matrix

/-! ### Uniform Edge-Mode Construction and Theorem 2 -/

private lemma mul_star_eq_normSq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply]

private lemma time_harmonic_second_deriv (c : ℝ) (A : ℂ) :
    let f : ℝ → ℂ := fun t ↦ A * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
      ∀ t : ℝ, deriv (deriv f) t = -(c : ℂ) ^ 2 * f t := by
  intro f
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.I * ((c * s : ℝ) : ℂ))
      (Complex.I * (c : ℂ)) t := by
    intro t
    have h0 : HasDerivAt (fun s : ℝ ↦ ((c * s : ℝ) : ℂ)) (c : ℂ) t := by
      have hmul : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      exact hmul.ofReal_comp
    exact h0.const_mul Complex.I
  have h1 : ∀ t : ℝ, HasDerivAt f (A * (Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) *
      (Complex.I * (c : ℂ)))) t :=
    fun t ↦ ((hlin t).cexp).const_mul A
  have hdf : Differentiable ℝ f := fun t ↦ (h1 t).differentiableAt
  have hderiv1 : deriv f = fun t ↦ (A * (Complex.I * (c : ℂ))) *
      Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) := by
    funext t
    rw [(h1 t).deriv]
    ring
  have h2 : ∀ t : ℝ, HasDerivAt (deriv f) ((A * (Complex.I * (c : ℂ))) *
      (Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) * (Complex.I * (c : ℂ)))) t := by
    intro t
    rw [hderiv1]
    exact ((hlin t).cexp).const_mul (A * (Complex.I * (c : ℂ)))
  have hddf : Differentiable ℝ (deriv f) := fun t ↦ (h2 t).differentiableAt
  refine ⟨hdf, hddf, fun t ↦ ?_⟩
  rw [(h2 t).deriv]
  dsimp [f]
  calc
    A * (Complex.I * (c : ℂ)) *
        (Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) * (Complex.I * (c : ℂ))) =
        Complex.I ^ 2 * (c : ℂ) ^ 2 * (A * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))) := by
      ring
    _ = -(c : ℂ) ^ 2 * (A * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))) := by
      rw [Complex.I_sq]
      ring

private lemma star_z2D_eq (a kPar : ℝ) :
    star (z2D a kPar) = 1 + Complex.exp (-(Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ))) := by
  rw [z2D_def, ← starRingEnd_apply, map_add, map_one, ← Complex.exp_conj, map_mul, Complex.conj_I]
  have hcast : ((kPar : ℂ) * (a : ℂ) ^ 2) = ((kPar * a ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.conj_ofReal]
  ring_nf

private lemma isJoint2DSolution_of_harmonic (m k β ω : ℝ) (hm : 0 < m) (hk : 0 < k)
    (a kPar : ℝ) (ua ub : ℤ → ℂ)
    (hL1 : ∀ p : ℤ, 2 ≤ p →
      (tau2D β (ω ^ 2) : ℂ) * ua (-p) - ub (-(p - 1)) - z2D a kPar * ub (-p) = 0)
    (hL2 : ∀ p : ℤ, 2 ≤ p →
      (sigma2D β (ω ^ 2) : ℂ) * ub (-(p - 1)) - ua (-p) -
        star (z2D a kPar) * ua (-(p - 1)) = 0)
    (hR1 : ∀ p : ℤ, 2 ≤ p →
      (tau2D β (ω ^ 2) : ℂ) * ua p - ub (p - 1) - star (z2D a kPar) * ub p = 0)
    (hR2 : ∀ p : ℤ, 2 ≤ p →
      (sigma2D β (ω ^ 2) : ℂ) * ub (p - 1) - ua p - z2D a kPar * ua (p - 1) = 0)
    (hI1 : (tau2D β (ω ^ 2) : ℂ) * ua 1 - ua (-1) - star (z2D a kPar) * ub 1 = 0)
    (hI2 : (tau2D β (ω ^ 2) : ℂ) * ua (-1) - ua 1 - z2D a kPar * ub (-1) = 0) :
    let Ua : ℤ → ℤ → ℝ → ℂ :=
      fun p q t ↦ ua p * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t)) *
        Complex.exp (Complex.I * (kPar * a ^ 2 * q))
    let Ub : ℤ → ℤ → ℝ → ℂ :=
      fun p q t ↦ ub p * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t)) *
        Complex.exp (Complex.I * (kPar * a ^ 2 * q))
    IsJoint2DSolution m k β Ua Ub := by
  intro Ua Ub
  set c : ℝ := ω * Real.sqrt (k / m)
  have hcsq : (c : ℂ) ^ 2 = (ω ^ 2 : ℝ) * ((k : ℂ) / (m : ℂ)) := by
    have hkm : 0 ≤ k / m := div_nonneg hk.le hm.le
    calc
      (c : ℂ) ^ 2 = ((ω ^ 2 * (Real.sqrt (k / m)) ^ 2 : ℝ) : ℂ) := by push_cast [c]; ring
      _ = ((ω ^ 2 * (k / m) : ℝ) : ℂ) := by rw [Real.sq_sqrt hkm]
      _ = (ω ^ 2 : ℝ) * ((k : ℂ) / (m : ℂ)) := by push_cast; ring
  have hmne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hUa_diff : ∀ p q : ℤ, Differentiable ℝ (Ua p q) ∧ Differentiable ℝ (deriv (Ua p q)) ∧
      ∀ t : ℝ, deriv (deriv (Ua p q)) t = -(c : ℂ) ^ 2 * Ua p q t := by
    intro p q
    have heq : Ua p q = fun t ↦ (ua p * Complex.exp (Complex.I * (kPar * a ^ 2 * q))) *
        Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) := by
      funext t
      dsimp [Ua, c]
      push_cast
      ring
    rw [heq]
    exact time_harmonic_second_deriv c _
  have hUb_diff : ∀ p q : ℤ, Differentiable ℝ (Ub p q) ∧ Differentiable ℝ (deriv (Ub p q)) ∧
      ∀ t : ℝ, deriv (deriv (Ub p q)) t = -(c : ℂ) ^ 2 * Ub p q t := by
    intro p q
    have heq : Ub p q = fun t ↦ (ub p * Complex.exp (Complex.I * (kPar * a ^ 2 * q))) *
        Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) := by
      funext t
      dsimp [Ub, c]
      push_cast
      ring
    rw [heq]
    exact time_harmonic_second_deriv c _
  have hq_plus : ∀ q : ℤ,
      Complex.exp (Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * ((q + 1 : ℤ) : ℂ))) =
        Complex.exp (Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * (q : ℂ))) := by
    intro q
    have h1 : Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * ((q + 1 : ℤ) : ℂ)) =
        Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ) +
          Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * (q : ℂ)) := by
      push_cast
      ring
    rw [h1, Complex.exp_add]
  have hq_minus : ∀ q : ℤ,
      Complex.exp (Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * ((q - 1 : ℤ) : ℂ))) =
        Complex.exp (-(Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * (q : ℂ))) := by
    intro q
    have h1 : Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * ((q - 1 : ℤ) : ℂ)) =
        -(Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ)) +
          Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * (q : ℂ)) := by
      push_cast
      ring
    rw [h1, Complex.exp_add]
  have hma_c : ((m : ℂ) * (1 + (β : ℂ))) * -(c : ℂ) ^ 2 =
      -(k : ℂ) * (((1 + β) * ω ^ 2 : ℝ) : ℂ) := by
    rw [hcsq]
    push_cast
    field_simp
  have hmb_c : ((m : ℂ) * (1 - (β : ℂ))) * -(c : ℂ) ^ 2 =
      -(k : ℂ) * (((1 - β) * ω ^ 2 : ℝ) : ℂ) := by
    rw [hcsq]
    push_cast
    field_simp
  have hz_eq : z2D a kPar = 1 + Complex.exp (Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ)) := by
    rw [z2D_def]
    push_cast
    rfl
  have hzb_eq : star (z2D a kPar) =
      1 + Complex.exp (-(Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ))) := star_z2D_eq a kPar
  have htau : (tau2D β (ω ^ 2) : ℂ) = 3 - (((1 + β) * ω ^ 2 : ℝ) : ℂ) := by
    rw [tau2D_def]
    push_cast
    rfl
  have hsig : (sigma2D β (ω ^ 2) : ℂ) = 3 - (((1 - β) * ω ^ 2 : ℝ) : ℂ) := by
    rw [sigma2D_def]
    push_cast
    rfl
  rw [isJoint2DSolution_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q _
    exact ⟨(hUa_diff p q).1, (hUa_diff p q).2.1, (hUb_diff p q).1, (hUb_diff p q).2.1⟩
  · intro p hp q t
    set Et := Complex.exp (Complex.I * ((ω : ℂ) * (Real.sqrt (k / m) : ℂ) * (t : ℂ)))
    set Eq := Complex.exp (Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * (q : ℂ)))
    constructor
    · rw [(hUa_diff (-p) q).2.2 t]
      dsimp only [Ua, Ub]
      change (m : ℂ) * (1 + (β : ℂ)) * (-(c : ℂ) ^ 2 * (ua (-p) * Et * Eq)) +
          (k : ℂ) * (ua (-p) * Et * Eq - ub (-p) * Et * Eq) +
          (k : ℂ) * (ua (-p) * Et * Eq - ub (-(p - 1)) * Et * Eq) +
          (k : ℂ) * (ua (-p) * Et * Eq -
            ub (-p) * Et * Complex.exp (Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * ((q +
              1 : ℤ) : ℂ)))) = 0
      rw [hq_plus q]
      have hmul : (m : ℂ) * (1 + (β : ℂ)) * (-(c : ℂ) ^ 2 * (ua (-p) * Et * Eq)) =
          ((m : ℂ) * (1 + (β : ℂ)) * -(c : ℂ) ^ 2) * (ua (-p) * Et * Eq) := by ring
      rw [hmul, hma_c]
      have hfac : -(k : ℂ) * (((1 + β) * ω ^ 2 : ℝ) : ℂ) * (ua (-p) * Et * Eq) +
            (k : ℂ) * (ua (-p) * Et * Eq - ub (-p) * Et * Eq) +
            (k : ℂ) * (ua (-p) * Et * Eq - ub (-(p - 1)) * Et * Eq) +
            (k : ℂ) * (ua (-p) * Et * Eq -
              ub (-p) * Et * (Complex.exp (Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ)) * Eq)) =
          (k : ℂ) * Et * Eq *
            ((3 - (((1 + β) * ω ^ 2 : ℝ) : ℂ)) * ua (-p) - ub (-(p - 1)) -
              (1 + Complex.exp (Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ))) * ub (-p)) := by ring
      rw [hfac, ← htau, ← hz_eq, hL1 p hp, mul_zero]
    · rw [(hUb_diff (-(p - 1)) q).2.2 t]
      dsimp only [Ua, Ub]
      change (m : ℂ) * (1 - (β : ℂ)) * (-(c : ℂ) ^ 2 * (ub (-(p - 1)) * Et * Eq)) +
          (k : ℂ) * (ub (-(p - 1)) * Et * Eq - ua (-(p - 1)) * Et * Eq) +
          (k : ℂ) * (ub (-(p - 1)) * Et * Eq - ua (-p) * Et * Eq) +
          (k : ℂ) * (ub (-(p - 1)) * Et * Eq -
            ua (-(p - 1)) * Et *
              Complex.exp (Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * ((q - 1 : ℤ) : ℂ)))) = 0
      rw [hq_minus q]
      have hmul : (m : ℂ) * (1 - (β : ℂ)) * (-(c : ℂ) ^ 2 * (ub (-(p - 1)) * Et * Eq)) =
          ((m : ℂ) * (1 - (β : ℂ)) * -(c : ℂ) ^ 2) * (ub (-(p - 1)) * Et * Eq) := by ring
      rw [hmul, hmb_c]
      have hfac : -(k : ℂ) * (((1 - β) * ω ^ 2 : ℝ) : ℂ) * (ub (-(p - 1)) * Et * Eq) +
            (k : ℂ) * (ub (-(p - 1)) * Et * Eq - ua (-(p - 1)) * Et * Eq) +
            (k : ℂ) * (ub (-(p - 1)) * Et * Eq - ua (-p) * Et * Eq) +
            (k : ℂ) * (ub (-(p - 1)) * Et * Eq -
              ua (-(p - 1)) * Et *
                (Complex.exp (-(Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ))) * Eq)) =
          (k : ℂ) * Et * Eq *
            ((3 - (((1 - β) * ω ^ 2 : ℝ) : ℂ)) * ub (-(p - 1)) - ua (-p) -
              (1 + Complex.exp (-(Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ)))) *
                ua (-(p - 1))) := by ring
      rw [hfac, ← hsig, ← hzb_eq, hL2 p hp, mul_zero]
  · intro p hp q t
    set Et := Complex.exp (Complex.I * ((ω : ℂ) * (Real.sqrt (k / m) : ℂ) * (t : ℂ)))
    set Eq := Complex.exp (Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * (q : ℂ)))
    constructor
    · rw [(hUa_diff p q).2.2 t]
      dsimp only [Ua, Ub]
      change (m : ℂ) * (1 + (β : ℂ)) * (-(c : ℂ) ^ 2 * (ua p * Et * Eq)) +
          (k : ℂ) * (ua p * Et * Eq - ub (p - 1) * Et * Eq) +
          (k : ℂ) * (ua p * Et * Eq -
            ub p * Et * Complex.exp (Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * ((q - 1 : ℤ) : ℂ)))) +
          (k : ℂ) * (ua p * Et * Eq - ub p * Et * Eq) = 0
      rw [hq_minus q]
      have hmul : (m : ℂ) * (1 + (β : ℂ)) * (-(c : ℂ) ^ 2 * (ua p * Et * Eq)) =
          ((m : ℂ) * (1 + (β : ℂ)) * -(c : ℂ) ^ 2) * (ua p * Et * Eq) := by ring
      rw [hmul, hma_c]
      have hfac : -(k : ℂ) * (((1 + β) * ω ^ 2 : ℝ) : ℂ) * (ua p * Et * Eq) +
            (k : ℂ) * (ua p * Et * Eq - ub (p - 1) * Et * Eq) +
            (k : ℂ) * (ua p * Et * Eq -
              ub p * Et * (Complex.exp (-(Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ))) * Eq)) +
            (k : ℂ) * (ua p * Et * Eq - ub p * Et * Eq) =
          (k : ℂ) * Et * Eq *
            ((3 - (((1 + β) * ω ^ 2 : ℝ) : ℂ)) * ua p - ub (p - 1) -
              (1 + Complex.exp (-(Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ)))) * ub p) := by ring
      rw [hfac, ← htau, ← hzb_eq, hR1 p hp, mul_zero]
    · rw [(hUb_diff (p - 1) q).2.2 t]
      dsimp only [Ua, Ub]
      change (m : ℂ) * (1 - (β : ℂ)) * (-(c : ℂ) ^ 2 * (ub (p - 1) * Et * Eq)) +
          (k : ℂ) * (ub (p - 1) * Et * Eq - ua (p - 1) * Et * Eq) +
          (k : ℂ) * (ub (p - 1) * Et * Eq - ua p * Et * Eq) +
          (k : ℂ) * (ub (p - 1) * Et * Eq -
            ua (p - 1) * Et *
              Complex.exp (Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * ((q + 1 : ℤ) : ℂ)))) = 0
      rw [hq_plus q]
      have hmul : (m : ℂ) * (1 - (β : ℂ)) * (-(c : ℂ) ^ 2 * (ub (p - 1) * Et * Eq)) =
          ((m : ℂ) * (1 - (β : ℂ)) * -(c : ℂ) ^ 2) * (ub (p - 1) * Et * Eq) := by ring
      rw [hmul, hmb_c]
      have hfac : -(k : ℂ) * (((1 - β) * ω ^ 2 : ℝ) : ℂ) * (ub (p - 1) * Et * Eq) +
            (k : ℂ) * (ub (p - 1) * Et * Eq - ua (p - 1) * Et * Eq) +
            (k : ℂ) * (ub (p - 1) * Et * Eq - ua p * Et * Eq) +
            (k : ℂ) * (ub (p - 1) * Et * Eq -
              ua (p - 1) * Et * (Complex.exp (Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ)) * Eq)) =
          (k : ℂ) * Et * Eq *
            ((3 - (((1 - β) * ω ^ 2 : ℝ) : ℂ)) * ub (p - 1) - ua p -
              (1 + Complex.exp (Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ))) * ua (p - 1)) := by ring
      rw [hfac, ← hsig, ← hz_eq, hR2 p hp, mul_zero]
  · intro q t
    set Et := Complex.exp (Complex.I * ((ω : ℂ) * (Real.sqrt (k / m) : ℂ) * (t : ℂ)))
    set Eq := Complex.exp (Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * (q : ℂ)))
    constructor
    · rw [(hUa_diff 1 q).2.2 t]
      dsimp only [Ua, Ub]
      change (m : ℂ) * (1 + (β : ℂ)) * (-(c : ℂ) ^ 2 * (ua 1 * Et * Eq)) +
          (k : ℂ) * (ua 1 * Et * Eq - ua (-1) * Et * Eq) +
          (k : ℂ) * (ua 1 * Et * Eq -
            ub 1 * Et * Complex.exp (Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * ((q - 1 : ℤ) : ℂ)))) +
          (k : ℂ) * (ua 1 * Et * Eq - ub 1 * Et * Eq) = 0
      rw [hq_minus q]
      have hmul : (m : ℂ) * (1 + (β : ℂ)) * (-(c : ℂ) ^ 2 * (ua 1 * Et * Eq)) =
          ((m : ℂ) * (1 + (β : ℂ)) * -(c : ℂ) ^ 2) * (ua 1 * Et * Eq) := by ring
      rw [hmul, hma_c]
      have hfac : -(k : ℂ) * (((1 + β) * ω ^ 2 : ℝ) : ℂ) * (ua 1 * Et * Eq) +
            (k : ℂ) * (ua 1 * Et * Eq - ua (-1) * Et * Eq) +
            (k : ℂ) * (ua 1 * Et * Eq -
              ub 1 * Et * (Complex.exp (-(Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ))) * Eq)) +
            (k : ℂ) * (ua 1 * Et * Eq - ub 1 * Et * Eq) =
          (k : ℂ) * Et * Eq *
            ((3 - (((1 + β) * ω ^ 2 : ℝ) : ℂ)) * ua 1 - ua (-1) -
              (1 + Complex.exp (-(Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ)))) * ub 1) := by ring
      rw [hfac, ← htau, ← hzb_eq, hI1, mul_zero]
    · rw [(hUa_diff (-1) q).2.2 t]
      dsimp only [Ua, Ub]
      change (m : ℂ) * (1 + (β : ℂ)) * (-(c : ℂ) ^ 2 * (ua (-1) * Et * Eq)) +
          (k : ℂ) * (ua (-1) * Et * Eq - ua 1 * Et * Eq) +
          (k : ℂ) * (ua (-1) * Et * Eq -
            ub (-1) * Et *
              Complex.exp (Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2 * ((q + 1 : ℤ) : ℂ)))) +
          (k : ℂ) * (ua (-1) * Et * Eq - ub (-1) * Et * Eq) = 0
      rw [hq_plus q]
      have hmul : (m : ℂ) * (1 + (β : ℂ)) * (-(c : ℂ) ^ 2 * (ua (-1) * Et * Eq)) =
          ((m : ℂ) * (1 + (β : ℂ)) * -(c : ℂ) ^ 2) * (ua (-1) * Et * Eq) := by ring
      rw [hmul, hma_c]
      have hfac : -(k : ℂ) * (((1 + β) * ω ^ 2 : ℝ) : ℂ) * (ua (-1) * Et * Eq) +
            (k : ℂ) * (ua (-1) * Et * Eq - ua 1 * Et * Eq) +
            (k : ℂ) * (ua (-1) * Et * Eq -
              ub (-1) * Et * (Complex.exp (Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ)) * Eq)) +
            (k : ℂ) * (ua (-1) * Et * Eq - ub (-1) * Et * Eq) =
          (k : ℂ) * Et * Eq *
            ((3 - (((1 + β) * ω ^ 2 : ℝ) : ℂ)) * ua (-1) - ua 1 -
              (1 + Complex.exp (Complex.I * ((kPar * a ^ 2 : ℝ) : ℂ))) * ub (-1)) := by ring
      rw [hfac, ← htau, ← hz_eq, hI2, mul_zero]

private lemma tendsto_harmonic_decay (lam c₁ c₂ : ℂ) (hlam : ‖lam‖ < 1) (f : ℕ → ℂ)
    (hf1 : ∀ n : ℕ, 1 ≤ n → ‖f n‖ = ‖lam‖ ^ (n - 1) ∨ ‖f n‖ = ‖lam‖ ^ n) :
    Filter.Tendsto (fun n : ℕ ↦ ‖f n * c₁ * c₂‖) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ ‖lam‖ ^ (n - 1) * (‖c₁‖ * ‖c₂‖)) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ ‖lam‖ ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlam
    have hshift : Filter.Tendsto (fun n : ℕ ↦ ‖lam‖ ^ (n - 1)) Filter.atTop (nhds 0) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mp (by simpa using hpow)
    simpa using hshift.mul_const (‖c₁‖ * ‖c₂‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [norm_mul, norm_mul, mul_assoc]
  rcases hf1 n hn with h | h
  · rw [h]
  · rw [h]
    have hle : ‖lam‖ ^ n ≤ ‖lam‖ ^ (n - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hlam.le
    exact mul_le_mul_of_nonneg_right hle (by positivity)

private noncomputable def edgeLamRPos (β a kPar : ℝ) : ℂ :=
  -((tau2D β (omegaSq2 β a kPar) + 1 : ℝ) : ℂ) / star (z2D a kPar)

private noncomputable def edgeLamLPos (β a kPar : ℝ) : ℂ :=
  -((tau2D β (omegaSq2 β a kPar) + 1 : ℝ) : ℂ) / z2D a kPar

private noncomputable def edgeUaPos (β a kPar : ℝ) (p : ℤ) : ℂ :=
  if 0 < p then edgeLamRPos β a kPar ^ (p.natAbs - 1)
  else if p < 0 then -(edgeLamLPos β a kPar ^ (p.natAbs - 1))
  else 0

private noncomputable def edgeUbPos (β a kPar : ℝ) (p : ℤ) : ℂ :=
  if 0 < p then -(edgeLamRPos β a kPar ^ p.natAbs)
  else if p < 0 then edgeLamLPos β a kPar ^ p.natAbs
  else 0

private lemma pos_beta_identities (β a kPar : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let ωSq := omegaSq2 β a kPar
    let τ := tau2D β ωSq
    let σ := sigma2D β ωSq
    let z := z2D a kPar
    (τ + 1) * (σ + 1) = ‖z‖ ^ 2 ∧
    star z * edgeLamRPos β a kPar = -((τ + 1 : ℝ) : ℂ) ∧
    z * edgeLamLPos β a kPar = -((τ + 1 : ℝ) : ℂ) ∧
    ((σ + 1 : ℝ) : ℂ) * edgeLamRPos β a kPar + z = 0 ∧
    ((σ + 1 : ℝ) : ℂ) * edgeLamLPos β a kPar + star z = 0 ∧
    ‖edgeLamRPos β a kPar‖ < 1 ∧ ‖edgeLamLPos β a kPar‖ < 1 := by
  intro ωSq τ σ z
  have h1mb : 1 - β ≠ 0 := by linarith
  have h1pb : 1 + β ≠ 0 := by linarith
  have hc : 0 < 1 - β ^ 2 := by nlinarith
  set R2 := Real.sqrt (16 * β ^ 2 + (1 - β ^ 2) * ‖z‖ ^ 2)
  have hR2sq : R2 ^ 2 = 16 * β ^ 2 + (1 - β ^ 2) * ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hτ1 : τ + 1 = (R2 - 4 * β) / (1 - β) := by
    dsimp [τ, ωSq]
    rw [tau2D_def, omegaSq2_def]
    change 3 - (1 + β) * ((4 - R2) / (1 - β ^ 2)) + 1 = (R2 - 4 * β) / (1 - β)
    field_simp
    ring
  have hσ1 : σ + 1 = (R2 + 4 * β) / (1 + β) := by
    dsimp [σ, ωSq]
    rw [sigma2D_def, omegaSq2_def]
    change 3 - (1 - β) * ((4 - R2) / (1 - β ^ 2)) + 1 = (R2 + 4 * β) / (1 + β)
    field_simp
    ring
  have hprod : (τ + 1) * (σ + 1) = ‖z‖ ^ 2 := by
    rw [hτ1, hσ1]
    have hmul : ((R2 - 4 * β) / (1 - β)) * ((R2 + 4 * β) / (1 + β)) =
        (R2 ^ 2 - 16 * β ^ 2) / (1 - β ^ 2) := by
      field_simp
      ring
    rw [hmul, hR2sq]
    field_simp
    ring
  have hprodc : ((τ + 1 : ℝ) : ℂ) * ((σ + 1 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hprod
  have hzzb : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := mul_star_eq_normSq z
  have hlamR : star z * edgeLamRPos β a kPar = -((τ + 1 : ℝ) : ℂ) := by
    by_cases hz0 : z = 0
    · have hzn : ‖z‖ = 0 := by simp [hz0]
      have hR2 : R2 = 4 * β := by
        dsimp [R2]
        rw [hzn]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
        rw [show (16 * β ^ 2 : ℝ) = (4 * β) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      have hτ0 : τ + 1 = 0 := by rw [hτ1, hR2]; simp
      simp [edgeLamRPos, hz0, hτ0]
    · have hzb : star z ≠ 0 := star_ne_zero.mpr hz0
      rw [edgeLamRPos, mul_div_cancel₀ _ hzb]
  have hlamL : z * edgeLamLPos β a kPar = -((τ + 1 : ℝ) : ℂ) := by
    by_cases hz0 : z = 0
    · have hzn : ‖z‖ = 0 := by simp [hz0]
      have hR2 : R2 = 4 * β := by
        dsimp [R2]
        rw [hzn]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
        rw [show (16 * β ^ 2 : ℝ) = (4 * β) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      have hτ0 : τ + 1 = 0 := by rw [hτ1, hR2]; simp
      simp [edgeLamLPos, hz0, hτ0]
    · rw [edgeLamLPos, mul_div_cancel₀ _ hz0]
  have hsigR : ((σ + 1 : ℝ) : ℂ) * edgeLamRPos β a kPar + z = 0 := by
    by_cases hz0 : z = 0
    · have hz0' : z2D a kPar = 0 := hz0
      rw [hz0]
      simp [edgeLamRPos, hz0']
    · have hzb' : star (z2D a kPar) ≠ 0 := star_ne_zero.mpr hz0
      rw [edgeLamRPos]
      field_simp
      linear_combination -hprodc + hzzb
  have hsigL : ((σ + 1 : ℝ) : ℂ) * edgeLamLPos β a kPar + star z = 0 := by
    by_cases hz0 : z = 0
    · have hz0' : z2D a kPar = 0 := hz0
      rw [hz0]
      simp [edgeLamLPos, hz0']
    · have hz' : z2D a kPar ≠ 0 := hz0
      rw [edgeLamLPos]
      field_simp
      linear_combination -hprodc + hzzb
  have hnorm_lt : ‖edgeLamRPos β a kPar‖ < 1 ∧ ‖edgeLamLPos β a kPar‖ < 1 := by
    by_cases hz0 : z = 0
    · have hz0' : z2D a kPar = 0 := hz0
      simp [edgeLamRPos, edgeLamLPos, hz0']
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hR2_gt : 4 * β < R2 := by
        have hlt : (4 * β) ^ 2 < R2 ^ 2 := by
          rw [hR2sq]
          nlinarith [sq_pos_of_pos hzpos]
        exact lt_of_sq_lt_sq_nonneg hlt (Real.sqrt_nonneg _)
      have hτpos : 0 < τ + 1 := by rw [hτ1]; exact div_pos (by linarith) (by linarith)
      have hωpos : 0 < ωSq := omegaSq2_pos β a kPar (abs_lt.mpr ⟨by linarith, hβ1⟩)
      have hdiff : (σ + 1) - (τ + 1) = 2 * β * ωSq := by
        dsimp [σ, τ]
        rw [sigma2D_def, tau2D_def]
        ring
      have hτ_lt_σ : τ + 1 < σ + 1 := by linarith [mul_pos (by positivity : 0 < 2 * β) hωpos]
      have hsq : (τ + 1) ^ 2 < ‖z‖ ^ 2 := by
        calc
          (τ + 1) ^ 2 < (τ + 1) * (σ + 1) := by nlinarith
          _ = ‖z‖ ^ 2 := hprod
      have hlt : |τ + 1| < ‖z‖ := by
        rw [abs_of_pos hτpos]
        exact lt_of_sq_lt_sq_nonneg hsq hzpos.le
      have hR : ‖edgeLamRPos β a kPar‖ = |τ + 1| / ‖z‖ := by
        rw [edgeLamRPos, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_star]
      have hL : ‖edgeLamLPos β a kPar‖ = |τ + 1| / ‖z‖ := by
        rw [edgeLamLPos, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      rw [hR, hL, div_lt_one hzpos]
      exact ⟨hlt, hlt⟩
  exact ⟨hprod, hlamR, hlamL, hsigR, hsigL, hnorm_lt⟩

private noncomputable def edgeLamRNeg (β a kPar : ℝ) : ℂ :=
  ((tau2D β (omegaSq1 β a kPar) - 1 : ℝ) : ℂ) / star (z2D a kPar)

private noncomputable def edgeLamLNeg (β a kPar : ℝ) : ℂ :=
  ((tau2D β (omegaSq1 β a kPar) - 1 : ℝ) : ℂ) / z2D a kPar

private noncomputable def edgeUaNeg (β a kPar : ℝ) (p : ℤ) : ℂ :=
  if 0 < p then edgeLamRNeg β a kPar ^ (p.natAbs - 1)
  else if p < 0 then edgeLamLNeg β a kPar ^ (p.natAbs - 1)
  else 0

private noncomputable def edgeUbNeg (β a kPar : ℝ) (p : ℤ) : ℂ :=
  if 0 < p then edgeLamRNeg β a kPar ^ p.natAbs
  else if p < 0 then edgeLamLNeg β a kPar ^ p.natAbs
  else 0

private lemma neg_beta_identities (β a kPar : ℝ) (hβ0 : β < 0) (hβ1 : -1 < β) :
    let ωSq := omegaSq1 β a kPar
    let τ := tau2D β ωSq
    let σ := sigma2D β ωSq
    let z := z2D a kPar
    (τ - 1) * (σ - 1) = ‖z‖ ^ 2 ∧
    star z * edgeLamRNeg β a kPar = ((τ - 1 : ℝ) : ℂ) ∧
    z * edgeLamLNeg β a kPar = ((τ - 1 : ℝ) : ℂ) ∧
    ((σ - 1 : ℝ) : ℂ) * edgeLamRNeg β a kPar - z = 0 ∧
    ((σ - 1 : ℝ) : ℂ) * edgeLamLNeg β a kPar - star z = 0 ∧
    ‖edgeLamRNeg β a kPar‖ < 1 ∧ ‖edgeLamLNeg β a kPar‖ < 1 := by
  intro ωSq τ σ z
  have h1mb : 1 - β ≠ 0 := by linarith
  have h1pb : 1 + β ≠ 0 := by linarith
  have hc : 0 < 1 - β ^ 2 := by nlinarith
  set R1 := Real.sqrt (4 * β ^ 2 + (1 - β ^ 2) * ‖z‖ ^ 2)
  have hR1sq : R1 ^ 2 = 4 * β ^ 2 + (1 - β ^ 2) * ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hτ1 : τ - 1 = -(R1 + 2 * β) / (1 - β) := by
    dsimp [τ, ωSq]
    rw [tau2D_def, omegaSq1_def]
    change 3 - (1 + β) * ((2 + R1) / (1 - β ^ 2)) - 1 = -(R1 + 2 * β) / (1 - β)
    field_simp
    ring
  have hσ1 : σ - 1 = -(R1 - 2 * β) / (1 + β) := by
    dsimp [σ, ωSq]
    rw [sigma2D_def, omegaSq1_def]
    change 3 - (1 - β) * ((2 + R1) / (1 - β ^ 2)) - 1 = -(R1 - 2 * β) / (1 + β)
    field_simp
    ring
  have hprod : (τ - 1) * (σ - 1) = ‖z‖ ^ 2 := by
    rw [hτ1, hσ1]
    have hmul : (-(R1 + 2 * β) / (1 - β)) * (-(R1 - 2 * β) / (1 + β)) =
        (R1 ^ 2 - 4 * β ^ 2) / (1 - β ^ 2) := by
      field_simp
      ring
    rw [hmul, hR1sq]
    field_simp
    ring
  have hprodc : ((τ - 1 : ℝ) : ℂ) * ((σ - 1 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hprod
  have hzzb : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := mul_star_eq_normSq z
  have hlamR : star z * edgeLamRNeg β a kPar = ((τ - 1 : ℝ) : ℂ) := by
    by_cases hz0 : z = 0
    · have hzn : ‖z‖ = 0 := by simp [hz0]
      have hR1 : R1 = -2 * β := by
        dsimp [R1]
        rw [hzn]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
        rw [show (4 * β ^ 2 : ℝ) = (-2 * β) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      have hτ0 : τ - 1 = 0 := by rw [hτ1, hR1]; simp
      simp [edgeLamRNeg, hz0, hτ0]
    · have hzb : star z ≠ 0 := star_ne_zero.mpr hz0
      rw [edgeLamRNeg, mul_div_cancel₀ _ hzb]
  have hlamL : z * edgeLamLNeg β a kPar = ((τ - 1 : ℝ) : ℂ) := by
    by_cases hz0 : z = 0
    · have hzn : ‖z‖ = 0 := by simp [hz0]
      have hR1 : R1 = -2 * β := by
        dsimp [R1]
        rw [hzn]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
        rw [show (4 * β ^ 2 : ℝ) = (-2 * β) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      have hτ0 : τ - 1 = 0 := by rw [hτ1, hR1]; simp
      simp [edgeLamLNeg, hz0, hτ0]
    · rw [edgeLamLNeg, mul_div_cancel₀ _ hz0]
  have hsigR : ((σ - 1 : ℝ) : ℂ) * edgeLamRNeg β a kPar - z = 0 := by
    by_cases hz0 : z = 0
    · have hz0' : z2D a kPar = 0 := hz0
      rw [hz0]
      simp [edgeLamRNeg, hz0']
    · have hzb' : star (z2D a kPar) ≠ 0 := star_ne_zero.mpr hz0
      rw [edgeLamRNeg]
      field_simp
      linear_combination hprodc - hzzb
  have hsigL : ((σ - 1 : ℝ) : ℂ) * edgeLamLNeg β a kPar - star z = 0 := by
    by_cases hz0 : z = 0
    · have hz0' : z2D a kPar = 0 := hz0
      rw [hz0]
      simp [edgeLamLNeg, hz0']
    · have hz' : z2D a kPar ≠ 0 := hz0
      rw [edgeLamLNeg]
      field_simp
      linear_combination hprodc - hzzb
  have hnorm_lt : ‖edgeLamRNeg β a kPar‖ < 1 ∧ ‖edgeLamLNeg β a kPar‖ < 1 := by
    by_cases hz0 : z = 0
    · have hz0' : z2D a kPar = 0 := hz0
      simp [edgeLamRNeg, edgeLamLNeg, hz0']
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hR1_gt : -2 * β < R1 := by
        have hlt : (-2 * β) ^ 2 < R1 ^ 2 := by
          rw [hR1sq]
          nlinarith [sq_pos_of_pos hzpos]
        exact lt_of_sq_lt_sq_nonneg hlt (Real.sqrt_nonneg _)
      have hτneg : τ - 1 < 0 := by
        rw [hτ1]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      have hωpos : 0 < ωSq := omegaSq1_pos β a kPar (abs_lt.mpr ⟨hβ1, by linarith⟩)
      have hdiff : (1 - σ) - (1 - τ) = -2 * β * ωSq := by
        dsimp [σ, τ]
        rw [sigma2D_def, tau2D_def]
        ring
      have hτ_lt_σ : 1 - τ < 1 - σ := by linarith [mul_pos (by linarith : 0 < -2 * β) hωpos]
      have hsq : (1 - τ) ^ 2 < ‖z‖ ^ 2 := by
        calc
          (1 - τ) ^ 2 < (1 - τ) * (1 - σ) := by nlinarith
          _ = (τ - 1) * (σ - 1) := by ring
          _ = ‖z‖ ^ 2 := hprod
      have hlt : |τ - 1| < ‖z‖ := by
        rw [abs_of_neg hτneg]
        exact lt_of_sq_lt_sq_nonneg (by nlinarith) hzpos.le
      have hR : ‖edgeLamRNeg β a kPar‖ = |τ - 1| / ‖z‖ := by
        rw [edgeLamRNeg, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_star]
      have hL : ‖edgeLamLNeg β a kPar‖ = |τ - 1| / ‖z‖ := by
        rw [edgeLamLNeg, norm_div, Complex.norm_real, Real.norm_eq_abs]
      rw [hR, hL, div_lt_one hzpos]
      exact ⟨hlt, hlt⟩
  exact ⟨hprod, hlamR, hlamL, hsigR, hsigL, hnorm_lt⟩

private lemma edgeMode2D_pos_beta (m k a β kPar : ℝ) (hm : 0 < m) (hk : 0 < k) (ha : 0 < a)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    let ω := Real.sqrt (omegaSq2 β a kPar)
    let Ua : ℤ → ℤ → ℝ → ℂ :=
      fun p q t ↦ edgeUaPos β a kPar p * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t)) *
        Complex.exp (Complex.I * (kPar * a ^ 2 * q))
    let Ub : ℤ → ℤ → ℝ → ℂ :=
      fun p q t ↦ edgeUbPos β a kPar p * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t)) *
        Complex.exp (Complex.I * (kPar * a ^ 2 * q))
    0 < ω ∧ ω ^ 2 ∈ Set.Ioo (bandGap2DMinus a β kPar) (bandGap2DPlus a β kPar) ∧
      IsEdgeMode2D m k β Ua Ub := by
  intro ω Ua Ub
  have hβmem : β ∈ Set.Ioo (-1 : ℝ) 1 \ {0} := ⟨⟨by linarith, hβ1⟩, hβ0.ne'⟩
  have hωsq_pos : 0 < omegaSq2 β a kPar := omegaSq2_pos β a kPar (abs_lt.mpr hβmem.1)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hωsq_pos
  have hω_sq : ω ^ 2 = omegaSq2 β a kPar := Real.sq_sqrt hωsq_pos.le
  have hgap : ω ^ 2 ∈ Set.Ioo (bandGap2DMinus a β kPar) (bandGap2DPlus a β kPar) := by
    rw [hω_sq]
    exact omegaSq2_mem_gap a β kPar ha.ne' hβmem
  obtain ⟨_, hlamR, hlamL, hsigR, hsigL, hnormR, hnormL⟩ :=
    pos_beta_identities β a kPar hβ0 hβ1
  rw [← hω_sq] at hlamR hlamL hsigR hsigL
  set τ : ℂ := ((tau2D β (ω ^ 2) : ℝ) : ℂ)
  set σ : ℂ := ((sigma2D β (ω ^ 2) : ℝ) : ℂ)
  set lamR := edgeLamRPos β a kPar
  set lamL := edgeLamLPos β a kPar
  have hτ1 : τ + 1 = ((tau2D β (ω ^ 2) + 1 : ℝ) : ℂ) := by push_cast; rfl
  have hσ1 : σ + 1 = ((sigma2D β (ω ^ 2) + 1 : ℝ) : ℂ) := by push_cast; rfl
  have hJoint : IsJoint2DSolution m k β Ua Ub := by
    refine isJoint2DSolution_of_harmonic m k β ω hm hk a kPar
      (edgeUaPos β a kPar) (edgeUbPos β a kPar) ?_ ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n + 2 : ℤ) := ⟨(p - 2).toNat, by omega⟩
      have hn1 : -(n + 2 : ℤ) < 0 := by omega
      have hn2 : ¬0 < -(n + 2 : ℤ) := by omega
      have hn3 : -(n + 2 - 1 : ℤ) < 0 := by omega
      have hn4 : ¬0 < -(n + 2 - 1 : ℤ) := by omega
      have ha2 : (-(n + 2 : ℤ)).natAbs = n + 2 := by omega
      have ha3 : (-(n + 2 - 1 : ℤ)).natAbs = n + 1 := by omega
      simp only [edgeUaPos, edgeUbPos, ite_eq_right_iff.mpr (fun h ↦ False.elim (hn2 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn1)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hn4 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn3)), ha2, ha3]
      change τ * -(lamL ^ (n + 1)) - lamL ^ (n + 1) - z2D a kPar * lamL ^ (n + 2) = 0
      rw [show τ * -(lamL ^ (n + 1)) - lamL ^ (n + 1) - z2D a kPar * lamL ^ (n + 2) =
        -(lamL ^ (n + 1)) * ((τ + 1) + z2D a kPar * lamL) by ring, hτ1, hlamL]
      ring
    · intro p hp
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n + 2 : ℤ) := ⟨(p - 2).toNat, by omega⟩
      have hn1 : -(n + 2 : ℤ) < 0 := by omega
      have hn2 : ¬0 < -(n + 2 : ℤ) := by omega
      have hn3 : -(n + 2 - 1 : ℤ) < 0 := by omega
      have hn4 : ¬0 < -(n + 2 - 1 : ℤ) := by omega
      have ha1 : (-(n + 2 : ℤ)).natAbs - 1 = n + 1 := by omega
      have ha2 : (-(n + 2 - 1 : ℤ)).natAbs = n + 1 := by omega
      simp only [edgeUaPos, edgeUbPos, ite_eq_right_iff.mpr (fun h ↦ False.elim (hn2 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn1)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hn4 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn3)), ha1, ha2]
      change σ * lamL ^ (n + 1) - -(lamL ^ (n + 1)) - star (z2D a kPar) * -(lamL ^ n) = 0
      rw [show σ * lamL ^ (n + 1) - -(lamL ^ (n + 1)) - star (z2D a kPar) * -(lamL ^ n) =
        lamL ^ n * ((σ + 1) * lamL + star (z2D a kPar)) by ring, hσ1, hsigL, mul_zero]
    · intro p hp
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n + 2 : ℤ) := ⟨(p - 2).toNat, by omega⟩
      have hp1 : 0 < (n + 2 : ℤ) := by omega
      have hp2 : 0 < (n + 2 - 1 : ℤ) := by omega
      have ha2 : (n + 2 : ℤ).natAbs = n + 2 := by omega
      have ha3 : (n + 2 - 1 : ℤ).natAbs = n + 1 := by omega
      simp only [edgeUaPos, edgeUbPos, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp1)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp2)), ha2, ha3]
      change τ * lamR ^ (n + 1) - -(lamR ^ (n + 1)) - star (z2D a kPar) * -(lamR ^ (n + 2)) = 0
      rw [show τ * lamR ^ (n + 1) - -(lamR ^ (n + 1)) - star (z2D a kPar) * -(lamR ^ (n + 2)) =
        lamR ^ (n + 1) * ((τ + 1) + star (z2D a kPar) * lamR) by ring, hτ1, hlamR]
      ring
    · intro p hp
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n + 2 : ℤ) := ⟨(p - 2).toNat, by omega⟩
      have hp1 : 0 < (n + 2 : ℤ) := by omega
      have hp2 : 0 < (n + 2 - 1 : ℤ) := by omega
      have ha1 : (n + 2 : ℤ).natAbs - 1 = n + 1 := by omega
      have ha2 : (n + 2 - 1 : ℤ).natAbs = n + 1 := by omega
      simp only [edgeUaPos, edgeUbPos, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp1)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp2)), ha1, ha2]
      change σ * -(lamR ^ (n + 1)) - lamR ^ (n + 1) - z2D a kPar * lamR ^ n = 0
      rw [show σ * -(lamR ^ (n + 1)) - lamR ^ (n + 1) - z2D a kPar * lamR ^ n =
        -(lamR ^ n) * ((σ + 1) * lamR + z2D a kPar) by ring, hσ1, hsigR, mul_zero]
    · simp only [edgeUaPos, edgeUbPos]
      norm_num
      change (τ + 1) + star (z2D a kPar) * lamR = 0
      rw [hτ1]
      linear_combination hlamR
    · simp only [edgeUaPos, edgeUbPos]
      norm_num
      change -τ - 1 - z2D a kPar * lamL = 0
      rw [show -τ - 1 = -(τ + 1) by ring, hτ1]
      linear_combination -hlamL
  refine ⟨hω_pos, hgap, ?_⟩
  rw [isEdgeMode2D_def]
  refine ⟨hJoint, ?_, ?_⟩
  · refine ⟨1, 0, one_ne_zero, 0, Or.inl ?_⟩
    dsimp [Ua, edgeUaPos]
    simp
  · intro q t
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine tendsto_harmonic_decay lamR _ _ hnormR (fun n ↦ edgeUaPos β a kPar n) ?_
      intro n hn; left
      have hpos : (0 : ℤ) < n := by omega
      simp only [edgeUaPos, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpos)),
        Int.natAbs_natCast, norm_pow]; rfl
    · refine tendsto_harmonic_decay lamR _ _ hnormR (fun n ↦ edgeUbPos β a kPar n) ?_
      intro n hn; right
      have hpos : (0 : ℤ) < n := by omega
      simp only [edgeUbPos, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpos)),
        Int.natAbs_natCast, norm_neg, norm_pow]; rfl
    · refine tendsto_harmonic_decay lamL _ _ hnormL (fun n ↦ edgeUaPos β a kPar (-n)) ?_
      intro n hn; left
      have hneg : -(n : ℤ) < 0 := by omega
      have hnpos : ¬(0 : ℤ) < -(n : ℤ) := by omega
      simp only [edgeUaPos, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnpos h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hneg)), Int.natAbs_neg,
        Int.natAbs_natCast, norm_neg, norm_pow]; rfl
    · refine tendsto_harmonic_decay lamL _ _ hnormL (fun n ↦ edgeUbPos β a kPar (-n)) ?_
      intro n hn; right
      have hneg : -(n : ℤ) < 0 := by omega
      have hnpos : ¬(0 : ℤ) < -(n : ℤ) := by omega
      simp only [edgeUbPos, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnpos h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hneg)), Int.natAbs_neg,
        Int.natAbs_natCast, norm_pow]; rfl

private lemma edgeMode2D_neg_beta (m k a β kPar : ℝ) (hm : 0 < m) (hk : 0 < k) (ha : 0 < a)
    (hβ0 : β < 0) (hβ1 : -1 < β) :
    let ω := Real.sqrt (omegaSq1 β a kPar)
    let Ua : ℤ → ℤ → ℝ → ℂ :=
      fun p q t ↦ edgeUaNeg β a kPar p * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t)) *
        Complex.exp (Complex.I * (kPar * a ^ 2 * q))
    let Ub : ℤ → ℤ → ℝ → ℂ :=
      fun p q t ↦ edgeUbNeg β a kPar p * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t)) *
        Complex.exp (Complex.I * (kPar * a ^ 2 * q))
    0 < ω ∧ ω ^ 2 ∈ Set.Ioo (bandGap2DMinus a β kPar) (bandGap2DPlus a β kPar) ∧
      IsEdgeMode2D m k β Ua Ub := by
  intro ω Ua Ub
  have hβmem : β ∈ Set.Ioo (-1 : ℝ) 1 \ {0} := ⟨⟨hβ1, by linarith⟩, hβ0.ne⟩
  have hωsq_pos : 0 < omegaSq1 β a kPar := omegaSq1_pos β a kPar (abs_lt.mpr hβmem.1)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hωsq_pos
  have hω_sq : ω ^ 2 = omegaSq1 β a kPar := Real.sq_sqrt hωsq_pos.le
  have hgap : ω ^ 2 ∈ Set.Ioo (bandGap2DMinus a β kPar) (bandGap2DPlus a β kPar) := by
    rw [hω_sq]
    exact omegaSq1_mem_gap a β kPar ha.ne' hβmem
  obtain ⟨_, hlamR, hlamL, hsigR, hsigL, hnormR, hnormL⟩ :=
    neg_beta_identities β a kPar hβ0 hβ1
  rw [← hω_sq] at hlamR hlamL hsigR hsigL
  set τ : ℂ := ((tau2D β (ω ^ 2) : ℝ) : ℂ)
  set σ : ℂ := ((sigma2D β (ω ^ 2) : ℝ) : ℂ)
  set lamR := edgeLamRNeg β a kPar
  set lamL := edgeLamLNeg β a kPar
  have hτ1 : τ - 1 = ((tau2D β (ω ^ 2) - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hσ1 : σ - 1 = ((sigma2D β (ω ^ 2) - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hJoint : IsJoint2DSolution m k β Ua Ub := by
    refine isJoint2DSolution_of_harmonic m k β ω hm hk a kPar
      (edgeUaNeg β a kPar) (edgeUbNeg β a kPar) ?_ ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n + 2 : ℤ) := ⟨(p - 2).toNat, by omega⟩
      have hn1 : -(n + 2 : ℤ) < 0 := by omega
      have hn2 : ¬0 < -(n + 2 : ℤ) := by omega
      have hn3 : -(n + 2 - 1 : ℤ) < 0 := by omega
      have hn4 : ¬0 < -(n + 2 - 1 : ℤ) := by omega
      have ha2 : (-(n + 2 : ℤ)).natAbs = n + 2 := by omega
      have ha3 : (-(n + 2 - 1 : ℤ)).natAbs = n + 1 := by omega
      simp only [edgeUaNeg, edgeUbNeg, ite_eq_right_iff.mpr (fun h ↦ False.elim (hn2 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn1)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hn4 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn3)), ha2, ha3]
      change τ * lamL ^ (n + 1) - lamL ^ (n + 1) - z2D a kPar * lamL ^ (n + 2) = 0
      rw [show τ * lamL ^ (n + 1) - lamL ^ (n + 1) - z2D a kPar * lamL ^ (n + 2) =
        lamL ^ (n + 1) * ((τ - 1) - z2D a kPar * lamL) by ring, hτ1, hlamL, sub_self, mul_zero]
    · intro p hp
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n + 2 : ℤ) := ⟨(p - 2).toNat, by omega⟩
      have hn1 : -(n + 2 : ℤ) < 0 := by omega
      have hn2 : ¬0 < -(n + 2 : ℤ) := by omega
      have hn3 : -(n + 2 - 1 : ℤ) < 0 := by omega
      have hn4 : ¬0 < -(n + 2 - 1 : ℤ) := by omega
      have ha1 : (-(n + 2 : ℤ)).natAbs - 1 = n + 1 := by omega
      have ha2 : (-(n + 2 - 1 : ℤ)).natAbs = n + 1 := by omega
      simp only [edgeUaNeg, edgeUbNeg, ite_eq_right_iff.mpr (fun h ↦ False.elim (hn2 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn1)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hn4 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn3)), ha1, ha2]
      change σ * lamL ^ (n + 1) - lamL ^ (n + 1) - star (z2D a kPar) * lamL ^ n = 0
      rw [show σ * lamL ^ (n + 1) - lamL ^ (n + 1) - star (z2D a kPar) * lamL ^ n =
        lamL ^ n * ((σ - 1) * lamL - star (z2D a kPar)) by ring, hσ1, hsigL, mul_zero]
    · intro p hp
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n + 2 : ℤ) := ⟨(p - 2).toNat, by omega⟩
      have hp1 : 0 < (n + 2 : ℤ) := by omega
      have hp2 : 0 < (n + 2 - 1 : ℤ) := by omega
      have ha2 : (n + 2 : ℤ).natAbs = n + 2 := by omega
      have ha3 : (n + 2 - 1 : ℤ).natAbs = n + 1 := by omega
      simp only [edgeUaNeg, edgeUbNeg, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp1)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp2)), ha2, ha3]
      change τ * lamR ^ (n + 1) - lamR ^ (n + 1) - star (z2D a kPar) * lamR ^ (n + 2) = 0
      rw [show τ * lamR ^ (n + 1) - lamR ^ (n + 1) - star (z2D a kPar) * lamR ^ (n + 2) =
        lamR ^ (n + 1) * ((τ - 1) - star (z2D a kPar) * lamR) by ring, hτ1, hlamR, sub_self,
        mul_zero]
    · intro p hp
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n + 2 : ℤ) := ⟨(p - 2).toNat, by omega⟩
      have hp1 : 0 < (n + 2 : ℤ) := by omega
      have hp2 : 0 < (n + 2 - 1 : ℤ) := by omega
      have ha1 : (n + 2 : ℤ).natAbs - 1 = n + 1 := by omega
      have ha2 : (n + 2 - 1 : ℤ).natAbs = n + 1 := by omega
      simp only [edgeUaNeg, edgeUbNeg, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp1)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp2)), ha1, ha2]
      change σ * lamR ^ (n + 1) - lamR ^ (n + 1) - z2D a kPar * lamR ^ n = 0
      rw [show σ * lamR ^ (n + 1) - lamR ^ (n + 1) - z2D a kPar * lamR ^ n =
        lamR ^ n * ((σ - 1) * lamR - z2D a kPar) by ring, hσ1, hsigR, mul_zero]
    · simp only [edgeUaNeg, edgeUbNeg]
      norm_num
      change (τ - 1) - star (z2D a kPar) * lamR = 0
      rw [hτ1]
      linear_combination -hlamR
    · simp only [edgeUaNeg, edgeUbNeg]
      norm_num
      change (τ - 1) - z2D a kPar * lamL = 0
      rw [hτ1]
      linear_combination -hlamL
  refine ⟨hω_pos, hgap, ?_⟩
  rw [isEdgeMode2D_def]
  refine ⟨hJoint, ?_, ?_⟩
  · refine ⟨1, 0, one_ne_zero, 0, Or.inl ?_⟩
    dsimp [Ua, edgeUaNeg]
    simp
  · intro q t
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine tendsto_harmonic_decay lamR _ _ hnormR (fun n ↦ edgeUaNeg β a kPar n) ?_
      intro n hn; left
      have hpos : (0 : ℤ) < n := by omega
      simp only [edgeUaNeg, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpos)),
        Int.natAbs_natCast, norm_pow]; rfl
    · refine tendsto_harmonic_decay lamR _ _ hnormR (fun n ↦ edgeUbNeg β a kPar n) ?_
      intro n hn; right
      have hpos : (0 : ℤ) < n := by omega
      simp only [edgeUbNeg, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpos)),
        Int.natAbs_natCast, norm_pow]; rfl
    · refine tendsto_harmonic_decay lamL _ _ hnormL (fun n ↦ edgeUaNeg β a kPar (-n)) ?_
      intro n hn; left
      have hneg : -(n : ℤ) < 0 := by omega
      have hnpos : ¬(0 : ℤ) < -(n : ℤ) := by omega
      simp only [edgeUaNeg, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnpos h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hneg)), Int.natAbs_neg,
        Int.natAbs_natCast, norm_pow]; rfl
    · refine tendsto_harmonic_decay lamL _ _ hnormL (fun n ↦ edgeUbNeg β a kPar (-n)) ?_
      intro n hn; right
      have hneg : -(n : ℤ) < 0 := by omega
      have hnpos : ¬(0 : ℤ) < -(n : ℤ) := by omega
      simp only [edgeUbNeg, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnpos h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hneg)), Int.natAbs_neg,
        Int.natAbs_natCast, norm_pow]; rfl

/-- Existence of a decaying 2D topological edge mode for every `k_|| ∈ ℝ` and
`β ∈ (-1, 1) \ {0}` (`paper.tex:804-806`, Theorem `two_d_main_thm`). -/
theorem two_d_main_thm (m k a β kPar : ℝ)
    (hm : 0 < m) (hk : 0 < k) (ha : 0 < a)
    (hβ : β ∈ Set.Ioo (-1 : ℝ) 1 \ {0}) :
    ∃ ω : ℝ, 0 < ω ∧ ω ^ 2 ∈ Set.Ioo (bandGap2DMinus a β kPar) (bandGap2DPlus a β kPar) ∧
      ∃ ua ub : ℤ → ℂ,
        (let Ua : ℤ → ℤ → ℝ → ℂ :=
          fun p q t ↦ ua p * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t)) *
            Complex.exp (Complex.I * (kPar * a ^ 2 * q))
         let Ub : ℤ → ℤ → ℝ → ℂ :=
          fun p q t ↦ ub p * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t)) *
            Complex.exp (Complex.I * (kPar * a ^ 2 * q))
         IsEdgeMode2D m k β Ua Ub) := by
  rcases lt_or_gt_of_ne hβ.2 with hneg | hpos
  · obtain ⟨hω, hgap, hedge⟩ := edgeMode2D_neg_beta m k a β kPar hm hk ha hneg hβ.1.1
    exact ⟨_, hω, hgap, edgeUaNeg β a kPar, edgeUbNeg β a kPar, hedge⟩
  · obtain ⟨hω, hgap, hedge⟩ := edgeMode2D_pos_beta m k a β kPar hm hk ha hpos hβ.1.2
    exact ⟨_, hω, hgap, edgeUaPos β a kPar, edgeUbPos β a kPar, hedge⟩

/-! ### Formalization-Notes Counterexamples -/

/-- Counterexample refuting the literal negative-Hooke-sign left-bulk equations on a valid
exponentially decaying 2D edge mode (`m = 1, k = 1, β = -1/2, a = 1, k_|| = 0`). -/
theorem left_bulk_literal_counterexample :
    ∃ m k β : ℝ, 0 < m ∧ 0 < k ∧ β ∈ Set.Ioo (-1 : ℝ) 1 \ {0} ∧
      ∃ Ua Ub : ℤ → ℤ → ℝ → ℂ,
        IsEdgeMode2D m k β Ua Ub ∧ ¬ IsLeftBulk2DLiteral m k β Ua Ub := by
  have hedge := edgeMode2D_neg_beta 1 1 1 (-1 / 2) 0 one_pos one_pos one_pos
    (by norm_num) (by norm_num)
  refine ⟨1, 1, -1 / 2, one_pos, one_pos, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, _, _,
    hedge.2.2, ?_⟩
  intro hlit
  rw [isLeftBulk2DLiteral_def] at hlit
  have h2 := (hlit 2 (by norm_num) 0 0).1
  set ω := Real.sqrt (omegaSq1 (-1 / 2) 1 0)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hωsq : ω ^ 2 = 16 / 3 := by
    have hz : z2D 1 0 = 2 := by rw [z2D_def]; norm_num
    have hnsq : ‖z2D 1 0‖ ^ 2 = 4 := by rw [hz]; norm_num
    have hsq : omegaSq1 (-1 / 2) 1 0 = 16 / 3 := by
      rw [omegaSq1_def, hnsq]
      norm_num [hsqrt4]
    rw [Real.sq_sqrt (by rw [hsq]; norm_num), hsq]
  have hlam : edgeLamLNeg (-1 / 2) 1 0 = -1 / 3 := by
    have hz : z2D 1 0 = 2 := by rw [z2D_def]; norm_num
    have hnsq : ‖z2D 1 0‖ ^ 2 = 4 := by rw [hz]; norm_num
    have hsq : omegaSq1 (-1 / 2) 1 0 = 16 / 3 := by
      rw [omegaSq1_def, hnsq]
      norm_num [hsqrt4]
    rw [edgeLamLNeg, tau2D_def, hsq, hz]
    push_cast
    norm_num
  have hua2 : edgeUaNeg (-1 / 2) 1 0 (-2) = -1 / 3 := by
    simp [edgeUaNeg, hlam]
  have hub2 : edgeUbNeg (-1 / 2) 1 0 (-2) = 1 / 9 := by
    simp [edgeUbNeg, hlam]
    norm_num
  have hub1 : edgeUbNeg (-1 / 2) 1 0 (-1) = -1 / 3 := by
    simp [edgeUbNeg, hlam]
  have hderiv : deriv (deriv (fun t : ℝ ↦ edgeUaNeg (-1 / 2) 1 0 (-2) *
      Complex.exp (Complex.I * (ω * Real.sqrt (1 / 1) * t)) *
      Complex.exp (Complex.I * (0 * 1 ^ 2 * (0 : ℤ))))) 0 = 16 / 9 := by
    have heq : (fun t : ℝ ↦ edgeUaNeg (-1 / 2) 1 0 (-2) *
        Complex.exp (Complex.I * (ω * Real.sqrt (1 / 1) * t)) *
        Complex.exp (Complex.I * (0 * 1 ^ 2 * (0 : ℤ)))) =
        fun t : ℝ ↦ (-1 / 3 : ℂ) * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) := by
      funext t; rw [hua2]; simp [Real.sqrt_one]
    rw [heq, (time_harmonic_second_deriv ω (-1 / 3 : ℂ)).2.2 0]
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    have hωc : (ω : ℂ) ^ 2 = 16 / 3 := by rw [← Complex.ofReal_pow, hωsq]; push_cast; rfl
    rw [hωc]; norm_num
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at h2
  rw [show (-(2 - 1) : ℤ) = -1 by norm_num] at h2
  rw [hderiv, hua2, hub2, hub1] at h2
  simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
    zero_mul, Complex.exp_zero, mul_one, mul_zero] at h2
  norm_num at h2

/-- Counterexample refuting the intermediate lower-bound inequality in the source proof of
`ω₁² - λ₋ ≥ (-1 + √(1 + 2A)) / (1 - β²)`. -/
theorem l1070_counterexample :
    ∃ β ∈ Set.Ioo (-1 : ℝ) 1 \ {0}, ∃ a > (0 : ℝ), ∃ kPar : ℝ,
      let A := 4 * β ^ 2 + (1 - β ^ 2) * ‖z2D a kPar‖ ^ 2
      omegaSq1 β a kPar - bandGap2DMinus a β kPar <
        (-1 + Real.sqrt (1 + 2 * A)) / (1 - β ^ 2) := by
  refine ⟨-1 / 5, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, 1, one_pos, 2 * Real.pi / 3, ?_⟩
  have hzn : ‖z2D 1 (2 * Real.pi / 3)‖ = 1 := by
    have hsq : ‖z2D 1 (2 * Real.pi / 3)‖ ^ 2 = 1 ^ 2 := by
      rw [z2D_norm_sq, show 2 * Real.pi / 3 * 1 ^ 2 / 2 = Real.pi / 3 by ring,
        Real.cos_pi_div_three]
      norm_num
    nlinarith [norm_nonneg (z2D 1 (2 * Real.pi / 3))]
  have hminus : bandGap2DMinus 1 (-1 / 5) (2 * Real.pi / 3) =
      (3 - 3 / 5) / (24 / 25) := by
    rw [bandGap2DMinus_eq 1 (-1 / 5) (2 * Real.pi / 3) one_ne_zero (by norm_num), hzn]
    rw [show (9 * (-1 / 5 : ℝ) ^ 2 + (1 - (-1 / 5 : ℝ) ^ 2) * (1 - 1) ^ 2 : ℝ) = (3 / 5) ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsqrt_rhs : Real.sqrt (1 + 2 * (4 * (-1 / 5 : ℝ) ^ 2 +
      (1 - (-1 / 5 : ℝ) ^ 2) * ‖z2D 1 (2 * Real.pi / 3)‖ ^ 2)) = 9 / 5 := by
    rw [hzn]
    rw [show (1 + 2 * (4 * (-1 / 5 : ℝ) ^ 2 + (1 - (-1 / 5 : ℝ) ^ 2) * 1 ^ 2) : ℝ) = (9 / 5) ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_lhs : Real.sqrt (4 * (-1 / 5 : ℝ) ^ 2 +
      (1 - (-1 / 5 : ℝ) ^ 2) * ‖z2D 1 (2 * Real.pi / 3)‖ ^ 2) < 6 / 5 := by
    rw [hzn, Real.sqrt_lt' (by norm_num)]; norm_num
  dsimp only; rw [omegaSq1_def, hminus, hsqrt_rhs]
  norm_num at hsqrt_lhs ⊢; linarith

/-- Counterexample refuting the intermediate upper-bound inequality in the source proof of
`ω₁² - λ₊ ≤ (√A - 1 - √(A + 4)) / (1 - β²)` at `β = -9/10`, `|z| = 17/10`. -/
theorem l1075_counterexample :
    ∃ β ∈ Set.Ioo (-1 : ℝ) 1 \ {0}, ∃ a > (0 : ℝ), ∃ kPar : ℝ,
      let A := 4 * β ^ 2 + (1 - β ^ 2) * ‖z2D a kPar‖ ^ 2
      (Real.sqrt A - 1 - Real.sqrt (A + 4)) / (1 - β ^ 2) <
        omegaSq1 β a kPar - bandGap2DPlus a β kPar := by
  set kPar := 2 * Real.arccos (17 / 20)
  refine ⟨-9 / 10, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, 1, one_pos, kPar, ?_⟩
  have hzn : ‖z2D 1 kPar‖ = 17 / 10 := by
    have hsq : ‖z2D 1 kPar‖ ^ 2 = (17 / 10 : ℝ) ^ 2 := by
      rw [z2D_norm_sq, show kPar * 1 ^ 2 / 2 = Real.arccos (17 / 20) by dsimp [kPar]; ring,
        Real.cos_arccos (by norm_num) (by norm_num)]
      norm_num
    nlinarith [norm_nonneg (z2D 1 kPar)]
  have hplus : bandGap2DPlus 1 (-9 / 10) kPar =
      (3 + Real.sqrt (9 * (-9 / 10 : ℝ) ^ 2 +
        (1 - (-9 / 10 : ℝ) ^ 2) * (1 - 17 / 10) ^ 2)) / (1 - (-9 / 10 : ℝ) ^ 2) := by
    rw [bandGap2DPlus_eq 1 (-9 / 10) kPar one_ne_zero (by norm_num), hzn]
  have hB_lt : 9 * (-9 / 10 : ℝ) ^ 2 + (1 - (-9 / 10 : ℝ) ^ 2) * (1 - 17 / 10) ^ 2 <
      4 * (-9 / 10 : ℝ) ^ 2 + (1 - (-9 / 10 : ℝ) ^ 2) * (17 / 10) ^ 2 + 4 := by norm_num
  have hsqrt_lt : Real.sqrt (9 * (-9 / 10 : ℝ) ^ 2 +
        (1 - (-9 / 10 : ℝ) ^ 2) * (1 - 17 / 10) ^ 2) <
      Real.sqrt (4 * (-9 / 10 : ℝ) ^ 2 +
        (1 - (-9 / 10 : ℝ) ^ 2) * (17 / 10) ^ 2 + 4) :=
    Real.sqrt_lt_sqrt (by norm_num) hB_lt
  dsimp only; rw [omegaSq1_def, hplus, hzn, ← sub_div]
  exact div_lt_div_of_pos_right (by linarith) (by norm_num)

end Papers.arxiv_2312_08518
