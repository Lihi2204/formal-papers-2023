module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastien Galtier, "A multiple time scale
   approach for anisotropic inertial wave turbulence", arXiv:2310.14640 (v1),
   https://arxiv.org/abs/2310.14640v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiple Time Scale Perturbative Expansion and Phase Integrals

This module formalizes the introductory multiple time scale expansion of Section 3 of
Sébastien Galtier, "A multiple time scale approach for anisotropic inertial wave turbulence"
(`arXiv:2310.14640v1`):

- Separation of fast and slow time variables `T₀ = t`, `T₁ = ε t`, `T₂ = ε² t`, multi-scale
  derivative operator `∂_t + ε ∂_{T₁} + ε² ∂_{T₂}`, and power series expansion
  `a = a₀ + ε a₁ + ε² a₂` up to order `O(ε²)`.
- Order-by-order hierarchy for `∂_t a₀`, `∂_t a₁`, and `∂_t a₂`.
- Oscillatory phase integral `Δ(X, t) = ∫₀ᵗ e^{i X τ} dτ`, closed-form evaluation
  `(e^{i X t} - 1) / (i X)` for `X ≠ 0`, and fast-time differentiation.
- Fast-time integration of `a₁(t)` and `a₂(t)` separating secular polynomial terms in `t`
  from oscillatory functionals `b₁(t)` and `b₂(t)`.
- Exact oscillatory time-integral identities:
  - `∫₀ᵗ [Δ(X, τ) + τ e^{i X τ}] dτ = t Δ(X, t)` (equation (41)),
  - `∫₀ᵗ Δ(Y, τ) e^{i X τ} dτ = (Δ(X + Y, t) - Δ(X, t)) / (i Y)` (equation (42)),
  together with the four-wave frequency-difference identity `Ω_{k,p'q'q} - Ω_{k,pq} = Ω_{p,p'q'}`.

## Main declarations

- `Papers.arxiv_2310_14640.multiScaleExpand`: second-order `ε`-expansion `a₀ + ε a₁ + ε² a₂`.
- `Papers.arxiv_2310_14640.multiScaleHierarchy`: `O(ε⁰)`, `O(ε¹)`, `O(ε²)` evolution equations.
- `Papers.arxiv_2310_14640.phaseDelta`: oscillatory phase integral `Δ(X, t) = ∫₀ᵗ e^{i X τ} dτ`.
- `Papers.arxiv_2310_14640.integral_phaseDelta_add_mul_exp`: equation (41).
- `Papers.arxiv_2310_14640.integral_phaseDelta_mul_exp`: equation (42).
- `Papers.arxiv_2310_14640.freqMismatch_sub_eq`: four-wave frequency-mismatch identity.

## Source correspondence

- `arxiv-v1.tex` lines 282–310: equations (31)–(33c) (multiple time scale expansion and
  order-by-order hierarchy).
- `arxiv-v1.tex` lines 311–357: equations (34a)–(42) (fast-time integration, `Δ(X)`, `b₁`,
  `b₂`, and time-integral identities).

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2310_14640

open MeasureTheory Set

/-! ### Multiple time scale expansion and hierarchy up to O(ε²) (Eqs. 31–33) -/

/-- Second-order multiple time scale expansion `a(ε) = a₀ + ε a₁ + ε² a₂`
(`arxiv-v1.tex:297`, equation (32)). -/
def multiScaleExpand (ε : ℝ) (a₀ a₁ a₂ : ℂ) : ℂ :=
  a₀ + (ε : ℂ) * a₁ + (ε : ℂ) ^ 2 * a₂

theorem multiScaleExpand_def (ε : ℝ) (a₀ a₁ a₂ : ℂ) :
    multiScaleExpand ε a₀ a₁ a₂ = a₀ + (ε : ℂ) * a₁ + (ε : ℂ) ^ 2 * a₂ := rfl

/-- Multi-scale time derivative `(∂_t + ε ∂_{T₁} + ε² ∂_{T₂}) a` truncated at `O(ε²)`
(`arxiv-v1.tex:290`, equation (31)). -/
def multiScaleDeriv (ε : ℝ) (dt_a₀ dt_a₁ dt_a₂ dT1_a₀ dT1_a₁ dT2_a₀ : ℂ) : ℂ :=
  dt_a₀ + (ε : ℂ) * (dt_a₁ + dT1_a₀) + (ε : ℂ) ^ 2 * (dt_a₂ + dT1_a₁ + dT2_a₀)

/-- Order-by-order perturbative equations at `O(ε⁰)`, `O(ε¹)`, and `O(ε²)`
(`arxiv-v1.tex:304-308`, equations (33a)–(33c)):
- `∂_t a₀ = 0`,
- `∂_t a₁ = -∂_{T₁} a₀ + N(a₀, a₀)`,
- `∂_t a₂ = -∂_{T₁} a₁ - ∂_{T₂} a₀ + N(a₁, a₀) + N(a₀, a₁)`. -/
def multiScaleHierarchy (dt_a₀ dt_a₁ dt_a₂ dT1_a₀ dT1_a₁ dT2_a₀ N00 N10 N01 : ℂ) : Prop :=
  dt_a₀ = 0 ∧
    dt_a₁ = -dT1_a₀ + N00 ∧
    dt_a₂ = -dT1_a₁ - dT2_a₀ + (N10 + N01)

/-- Polynomial matching in `ε`: if `multiScaleHierarchy` holds, then
`(∂_t + ε ∂_{T₁} + ε² ∂_{T₂})(a₀ + ε a₁ + ε² a₂) = ε N(a₀ + ε a₁, a₀ + ε a₁) + O(ε³)`
(`arxiv-v1.tex:290-308`). -/
theorem multiScaleDeriv_eq_of_hierarchy {dt_a₀ dt_a₁ dt_a₂ dT1_a₀ dT1_a₁ dT2_a₀ N00 N10 N01 : ℂ}
    (h : multiScaleHierarchy dt_a₀ dt_a₁ dt_a₂ dT1_a₀ dT1_a₁ dT2_a₀ N00 N10 N01) (ε : ℝ) :
    multiScaleDeriv ε dt_a₀ dt_a₁ dt_a₂ dT1_a₀ dT1_a₁ dT2_a₀ =
      (ε : ℂ) * N00 + (ε : ℂ) ^ 2 * (N10 + N01) := by
  obtain ⟨h0, h1, h2⟩ := h
  simp only [multiScaleDeriv]
  rw [h0, h1, h2]
  ring

/-- Conversely, polynomial equality for all `ε ∈ ℝ` forces the `O(ε⁰)`, `O(ε¹)`, `O(ε²)`
hierarchy equations (`arxiv-v1.tex:304-308`). -/
theorem multiScaleHierarchy_of_forall_eps {dt_a₀ dt_a₁ dt_a₂ dT1_a₀ dT1_a₁ dT2_a₀ N00 N10 N01 : ℂ}
    (h : ∀ ε : ℝ, multiScaleDeriv ε dt_a₀ dt_a₁ dt_a₂ dT1_a₀ dT1_a₁ dT2_a₀ =
      (ε : ℂ) * N00 + (ε : ℂ) ^ 2 * (N10 + N01)) :
    multiScaleHierarchy dt_a₀ dt_a₁ dt_a₂ dT1_a₀ dT1_a₁ dT2_a₀ N00 N10 N01 := by
  have h0 : dt_a₀ = 0 := by
    simpa [multiScaleDeriv] using h 0
  have h1p := h 1
  have h1m := h (-1)
  simp only [multiScaleDeriv, h0, Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul,
    one_pow, neg_sq, zero_add] at h1p h1m
  refine ⟨h0, ?_, ?_⟩
  · linear_combination (h1p - h1m) / 2
  · linear_combination (h1p + h1m) / 2

/-! ### Oscillatory phase kernel Δ(X, t) and time integrals (Eqs. 35–42) -/

/-- Oscillatory phase kernel `Δ(X, t) = ∫₀ᵗ e^{i X τ} dτ` (`arxiv-v1.tex:325`, equation (36)). -/
noncomputable def phaseDelta (X t : ℝ) : ℂ :=
  ∫ τ in (0 : ℝ)..t, Complex.exp (Complex.I * (X : ℂ) * (τ : ℂ))

theorem phaseDelta_def (X t : ℝ) :
    phaseDelta X t = ∫ τ in (0 : ℝ)..t, Complex.exp (Complex.I * (X : ℂ) * (τ : ℂ)) := rfl

@[simp]
theorem phaseDelta_zero_right (X : ℝ) : phaseDelta X 0 = 0 := by
  simp [phaseDelta]

@[simp]
theorem phaseDelta_zero_left (t : ℝ) : phaseDelta 0 t = (t : ℂ) := by
  simp [phaseDelta]

/-- Derivative of `τ ↦ exp(i X τ)` with respect to `τ : ℝ`. -/
private theorem hasDerivAt_exp_I_mul (X τ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (X : ℂ) * (u : ℂ)))
      (Complex.I * (X : ℂ) * Complex.exp (Complex.I * (X : ℂ) * (τ : ℂ))) τ := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (X : ℂ) * (u : ℂ))
      (Complex.I * (X : ℂ)) τ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (Complex.I * (X : ℂ))
  simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp

/-- Closed-form evaluation `Δ(X, t) = (e^{i X t} - 1) / (i X)` for `X ≠ 0`
(`arxiv-v1.tex:325`, equation (36)). -/
theorem phaseDelta_eq_div {X : ℝ} (hX : X ≠ 0) (t : ℝ) :
    phaseDelta X t =
      (Complex.exp (Complex.I * (X : ℂ) * (t : ℂ)) - 1) / (Complex.I * (X : ℂ)) := by
  have hXc : Complex.I * (X : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hX)
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦
        (Complex.exp (Complex.I * (X : ℂ) * (u : ℂ)) - 1) / (Complex.I * (X : ℂ)))
        (Complex.exp (Complex.I * (X : ℂ) * (τ : ℂ))) τ := by
    intro τ _
    have hd := ((hasDerivAt_exp_I_mul X τ).sub_const (1 : ℂ)).div_const (Complex.I * (X : ℂ))
    refine hd.congr_deriv ?_
    exact mul_div_cancel_left₀ _ hXc
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ Complex.exp (Complex.I * (X : ℂ) * (τ : ℂ))) volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  rw [phaseDelta, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [sub_div]

/-- Fast-time derivative `∂_t Δ(X, t) = e^{i X t}` for all `X, t ∈ ℝ`. -/
theorem hasDerivAt_phaseDelta (X t : ℝ) :
    HasDerivAt (phaseDelta X) (Complex.exp (Complex.I * (X : ℂ) * (t : ℂ))) t := by
  have hcont : Continuous (fun τ : ℝ ↦ Complex.exp (Complex.I * (X : ℂ) * (τ : ℂ))) := by
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (nhds t)) hcont.continuousAt

/-- Conjugate symmetry `Δ(-X, t) = star (Δ(X, t))`. -/
theorem phaseDelta_neg (X t : ℝ) :
    phaseDelta (-X) t = star (phaseDelta X t) := by
  by_cases hX : X = 0
  · subst hX
    simp
  · rw [phaseDelta_eq_div (neg_ne_zero.mpr hX) t, phaseDelta_eq_div hX t]
    simp only [Complex.star_def, map_div₀, map_sub, map_one, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.ofReal_neg, ← Complex.exp_conj]
    have hexp : Complex.exp (-Complex.I * (X : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * -(X : ℂ) * (t : ℂ)) := by ring_nf
    rw [hexp]
    field_simp [Complex.I_ne_zero, (by exact_mod_cast hX : (X : ℂ) ≠ 0)]

/-- First-order fast-time integrated amplitude `a₁(t) = -t ∂_{T₁} a₀ + b₁(t)`
(`arxiv-v1.tex:315`, equation (34b)), verified by differentiation in `t`. -/
theorem hasDerivAt_firstOrder_ansatz (dT1_a₀ : ℂ) (b₁ : ℝ → ℂ) (db₁ : ℂ) (t : ℝ)
    (hb₁ : HasDerivAt b₁ db₁ t) :
    HasDerivAt (fun τ : ℝ ↦ -(τ : ℂ) * dT1_a₀ + b₁ τ) (-dT1_a₀ + db₁) t := by
  have ht : HasDerivAt (fun τ : ℝ ↦ -(τ : ℂ) * dT1_a₀) (-dT1_a₀) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const dT1_a₀)
  exact ht.add hb₁

/-- Second-order fast-time integrated amplitude
`a₂(t) = (t² / 2) ∂_{T₁}² a₀ - t ∂_{T₂} a₀ + b₂(t)` (`arxiv-v1.tex:342`, equation (34c)),
verified by differentiation in `t`. -/
theorem hasDerivAt_secondOrder_ansatz (d2T1_a₀ dT2_a₀ : ℂ) (b₂ : ℝ → ℂ) (db₂ : ℂ) (t : ℝ)
    (hb₂ : HasDerivAt b₂ db₂ t) :
    HasDerivAt (fun τ : ℝ ↦ ((τ : ℂ) ^ 2 / 2) * d2T1_a₀ - (τ : ℂ) * dT2_a₀ + b₂ τ)
      ((t : ℂ) * d2T1_a₀ - dT2_a₀ + db₂) t := by
  have ht2 : HasDerivAt (fun τ : ℝ ↦ ((τ : ℂ) ^ 2 / 2) * d2T1_a₀) ((t : ℂ) * d2T1_a₀) t := by
    have hpow : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) ^ 2) ((2 : ℂ) * (t : ℂ)) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_pow 2 (t : ℂ)).comp t (Complex.ofRealCLM.hasDerivAt (x := t))
    refine ((hpow.div_const (2 : ℂ)).mul_const d2T1_a₀).congr_deriv ?_
    ring
  have ht1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) * dT2_a₀) dT2_a₀ t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const dT2_a₀
  exact (ht2.sub ht1).add hb₂

/-- Exact time integral identity (`arxiv-v1.tex:354`, equation (41)):
`∫₀ᵗ [Δ(X, τ) + τ e^{i X τ}] dτ = t Δ(X, t)` for all `X, t ∈ ℝ`. -/
theorem integral_phaseDelta_add_mul_exp (X t : ℝ) :
    (∫ τ in (0 : ℝ)..t, (phaseDelta X τ + (τ : ℂ) * Complex.exp (Complex.I * (X : ℂ) * (τ : ℂ)))) =
      (t : ℂ) * phaseDelta X t := by
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ (u : ℂ) * phaseDelta X u)
        (phaseDelta X τ + (τ : ℂ) * Complex.exp (Complex.I * (X : ℂ) * (τ : ℂ))) τ := by
    intro τ _
    have hd := (Complex.ofRealCLM.hasDerivAt (x := τ)).mul (hasDerivAt_phaseDelta X τ)
    refine hd.congr_deriv ?_
    change (1 : ℂ) * phaseDelta X τ + (τ : ℂ) * Complex.exp (Complex.I * (X : ℂ) * (τ : ℂ)) = _
    ring
  have hcont_delta : Continuous (phaseDelta X) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_phaseDelta X u).continuousAt
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ phaseDelta X τ + (τ : ℂ) * Complex.exp (Complex.I * (X : ℂ) * (τ : ℂ)))
      volume 0 t :=
    (hcont_delta.add (by fun_prop)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- Exact nested oscillatory integral identity (`arxiv-v1.tex:355`, equation (42)):
`∫₀ᵗ Δ(Y, τ) e^{i X τ} dτ = (Δ(X + Y, t) - Δ(X, t)) / (i Y)` for `Y ≠ 0`. -/
theorem integral_phaseDelta_mul_exp {Y : ℝ} (hY : Y ≠ 0) (X t : ℝ) :
    (∫ τ in (0 : ℝ)..t, phaseDelta Y τ * Complex.exp (Complex.I * (X : ℂ) * (τ : ℂ))) =
      (phaseDelta (X + Y) t - phaseDelta X t) / (Complex.I * (Y : ℂ)) := by
  have hYc : Complex.I * (Y : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hY)
  have hfun : (fun τ : ℝ ↦ phaseDelta Y τ * Complex.exp (Complex.I * (X : ℂ) * (τ : ℂ))) =
      fun τ : ℝ ↦ (Complex.exp (Complex.I * ((X + Y : ℝ) : ℂ) * (τ : ℂ)) -
        Complex.exp (Complex.I * (X : ℂ) * (τ : ℂ))) / (Complex.I * (Y : ℂ)) := by
    ext τ
    rw [phaseDelta_eq_div hY τ]
    have hexp : Complex.exp (Complex.I * ((X + Y : ℝ) : ℂ) * (τ : ℂ)) =
        Complex.exp (Complex.I * (Y : ℂ) * (τ : ℂ)) *
          Complex.exp (Complex.I * (X : ℂ) * (τ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    field_simp [hYc]
  rw [hfun, intervalIntegral.integral_div, intervalIntegral.integral_sub]
  · simp [phaseDelta]
  · exact (Continuous.intervalIntegrable (by fun_prop) 0 t)
  · exact (Continuous.intervalIntegrable (by fun_prop) 0 t)

/-- Frequency-mismatch telescoping identity (`arxiv-v1.tex:355`):
if `Ω_{k,pq} = ω_k - ω_p - ω_q`, `Ω_{p,p'q'} = ω_p - ω_{p'} - ω_{q'}`, and
`Ω_{k,p'q'q} = ω_k - ω_{p'} - ω_{q'} - ω_q`, then
`Ω_{k,p'q'q} - Ω_{k,pq} = Ω_{p,p'q'}`. -/
theorem freqMismatch_sub_eq (ωk ωp ωq ωp' ωq' : ℝ) :
    (ωk - ωp' - ωq' - ωq) - (ωk - ωp - ωq) = ωp - ωp' - ωq' := by
  ring

end Papers.arxiv_2310_14640
