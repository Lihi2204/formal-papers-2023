module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, Nikos I. Karachalios, Jesús
   Cuevas-Maraver, "Dissipative localised structures for the complex Discrete Ginzburg-Landau
   equation", arXiv:2303.02383 (v1), https://arxiv.org/abs/2303.02383v1, DOI:
   https://doi.org/10.1007/s00332-023-09904-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02383.FiniteLatticeAsymptotics
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Plane-Wave Background Ansatz and Amplitude Dynamics

Formalization of the discrete plane-wave background analysis of `arXiv:2303.02383v1`
(Section 3.1, Eqs. `\eqref{ans1}`–`\eqref{ans9}`, `\eqref{sen1}`):

1. Exact reduction of the periodic DGL equation under the plane-wave ansatz `planeWaveAnsatz` to
   the reduced scalar ODE `planeWaveScalarField` with discrete dispersion `planeWaveLambda`.
2. Integrating-factor reduction `\eqref{ans3}` (`planeWave_reduced_hasDerivAt_iff`) and polar
   amplitude/phase ODEs (`polar_planeWave_hasDerivAt`, `polar_planeWave_hasDerivAt_zero_mode`,
   `polar_planeWaveReduced_hasDerivAt`) yielding `φ' = ε₁ φ - ε₃ φ³` and `θ' = -κ φ²` when
   `k = 0` or `ε₂ = 0`.
3. Explicit squared-amplitude formula `backgroundAmpSq` solving the Bernoulli/Riccati amplitude
   ODE (`backgroundAmpSq_hasDerivAt`, `sqrt_backgroundAmpSq_hasDerivAt`), together with its
   asymptotic saturation limit (`backgroundAmpSq_tendsto_div`), decay limit
   (`backgroundAmpSq_tendsto_zero`), and finite-time blow-up at `riccatiBlowUpTime`
   (`backgroundAmpSq_tendsto_atTop`).

## Main declarations

* `Papers.arxiv_2303_02383.planeWavePhase`, `Papers.arxiv_2303_02383.planeWaveAnsatz`,
  `Papers.arxiv_2303_02383.planeWaveLambda`, `Papers.arxiv_2303_02383.planeWaveScalarField`
* `Papers.arxiv_2303_02383.planeWaveAnsatz_hasDerivAt_iff`,
  `Papers.arxiv_2303_02383.planeWave_reduced_hasDerivAt_iff`,
  `Papers.arxiv_2303_02383.polar_planeWave_hasDerivAt`,
  `Papers.arxiv_2303_02383.polar_planeWave_hasDerivAt_zero_mode`,
  `Papers.arxiv_2303_02383.polar_planeWaveReduced_hasDerivAt`
* `Papers.arxiv_2303_02383.backgroundAmpSq`, `Papers.arxiv_2303_02383.backgroundAmpSq_zero`,
  `Papers.arxiv_2303_02383.backgroundAmpSq_hasDerivAt`,
  `Papers.arxiv_2303_02383.sqrt_backgroundAmpSq_hasDerivAt`
* `Papers.arxiv_2303_02383.backgroundAmpSq_tendsto_div`,
  `Papers.arxiv_2303_02383.backgroundAmpSq_tendsto_zero`,
  `Papers.arxiv_2303_02383.backgroundAmpSq_tendsto_atTop`

## Source correspondence

- `DGL_Solitons_V27_ARXIV.tex` Eqs. `\eqref{ans1}`–`\eqref{ans9}` and `\eqref{sen1}` (L598–666).

## Formalization Notes

- Repairs documented in `README.md#formalization-notes` for `\eqref{ans2}`
  (`Λ = -4(i ε₂ - 1) sin²(π k / N)`), the polar reduction regime (`k = 0 ∨ ε₂ = 0`), and
  `\eqref{ans9}` (`1 / (2 e₃ φ₀²)`).
-/

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate NNReal

namespace Papers.arxiv_2303_02383

public section

/-! ## Plane-Wave Background Ansatz and Amplitude Dynamics -/

section PlaneWaveBackground

/-- Spatial phase `(π k / L) (-L + n (2 L / N))` of the periodic plane-wave mode `k`. -/
def planeWavePhase (N : ℕ) (L : ℝ) (k : ℕ) (n : ZMod N) : ℝ :=
  (Real.pi * (k : ℝ) / L) * (-L + (n.val : ℝ) * (2 * L / N))

theorem planeWavePhase_def (N : ℕ) (L : ℝ) (k : ℕ) (n : ZMod N) :
    planeWavePhase N L k n = (Real.pi * (k : ℝ) / L) * (-L + (n.val : ℝ) * (2 * L / N)) := by rfl

/-- Periodic plane-wave ansatz `Φ(t) exp(i (π k / L) (-L + n (2 L / N)))`. -/
def planeWaveAnsatz (N : ℕ) (L : ℝ) (k : ℕ) (Φ : ℝ → ℂ) (t : ℝ) (n : ZMod N) : ℂ :=
  Φ t * Complex.exp (I * (planeWavePhase N L k n : ℂ))

theorem planeWaveAnsatz_def (N : ℕ) (L : ℝ) (k : ℕ) (Φ : ℝ → ℂ) (t : ℝ) (n : ZMod N) :
    planeWaveAnsatz N L k Φ t n = Φ t * Complex.exp (I * (planeWavePhase N L k n : ℂ)) := by rfl

/-- Discrete dispersion factor `Λ = -4 (i ε₂ - 1) sin²(π k / N)` for plane waves. -/
def planeWaveLambda (N k : ℕ) (ε₂ : ℝ) : ℂ :=
  -4 * (I * (ε₂ : ℂ) - 1) * (((Real.sin (Real.pi * (k : ℝ) / N)) ^ 2 : ℝ) : ℂ)

theorem planeWaveLambda_def (N k : ℕ) (ε₂ : ℝ) :
    planeWaveLambda N k ε₂ =
      -4 * (I * (ε₂ : ℂ) - 1) * (((Real.sin (Real.pi * (k : ℝ) / N)) ^ 2 : ℝ) : ℂ) := by rfl

@[simp]
theorem planeWaveLambda_zero (N : ℕ) (ε₂ : ℝ) : planeWaveLambda N 0 ε₂ = 0 := by
  simp [planeWaveLambda]

/-- Reduced complex scalar ODE vector field for the plane-wave amplitude `Φ(t)`. -/
def planeWaveScalarField (N k : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) (Φ : ℂ) : ℂ :=
  (ε₁ : ℂ) * Φ - I * planeWaveLambda N k ε₂ * Φ -
    ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖Φ‖ ^ 2 : ℝ) : ℂ) * Φ)

theorem planeWaveScalarField_def (N k : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) (Φ : ℂ) :
    planeWaveScalarField N k ε₁ ε₂ ε₃ κ Φ =
      (ε₁ : ℂ) * Φ - I * planeWaveLambda N k ε₂ * Φ -
        ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖Φ‖ ^ 2 : ℝ) : ℂ) * Φ) := by rfl

private lemma planeWavePhase_step (N : ℕ) [NeZero N] {L : ℝ} (hL : L ≠ 0) (k : ℕ) (n : ZMod N) :
    Complex.exp (I * (planeWavePhase N L k (n + 1) : ℂ)) =
      Complex.exp (I * (planeWavePhase N L k n : ℂ)) *
        Complex.exp (I * ((2 * Real.pi * (k : ℝ) / N : ℝ) : ℂ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases hlt : n.val + 1 < N
  · have hval : ((n + 1 : ZMod N).val : ℝ) = (n.val : ℝ) + 1 := by
      have hcast : ((n.val + 1 : ℕ) : ZMod N) = n + 1 := by simp
      rw [← hcast, ZMod.val_natCast_of_lt hlt, Nat.cast_add_one]
    rw [← Complex.exp_add]; congr 1; dsimp [planeWavePhase]; rw [hval]; push_cast
    field_simp [hL, hN]; ring
  · have heqN : n.val + 1 = N := by have := ZMod.val_lt n; omega
    have hval0 : (n + 1 : ZMod N) = 0 := by
      rw [← ZMod.natCast_zmod_val n, ← Nat.cast_add_one, heqN, ZMod.natCast_self]
    have hph_real : planeWavePhase N L k (n + 1) =
        planeWavePhase N L k n + 2 * Real.pi * (k : ℝ) / N - (k : ℕ) * (2 * Real.pi) := by
      dsimp [planeWavePhase]; rw [hval0, ZMod.val_zero, Nat.cast_zero]
      have hNcast : (n.val : ℝ) + 1 = N := by exact_mod_cast heqN
      field_simp [hL, hN]; linear_combination -2 * (k : ℝ) * hNcast
    have hph : (planeWavePhase N L k (n + 1) : ℂ) =
        (planeWavePhase N L k n : ℂ) + ((2 * Real.pi * (k : ℝ) / N : ℝ) : ℂ) -
          ((k : ℕ) : ℂ) * (2 * Real.pi) := by exact_mod_cast hph_real
    rw [hph, mul_sub, mul_add, Complex.exp_sub, Complex.exp_add,
      show I * (((k : ℕ) : ℂ) * (2 * (Real.pi : ℂ))) = (k : ℕ) * (2 * Real.pi * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, div_one]

private lemma periodicDglField_planeWaveAnsatz (N : ℕ) [NeZero N] {L : ℝ} (hL : L ≠ 0)
    (k : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) (Φ : ℂ) (t : ℝ) (n : ZMod N) :
    periodicDglField N ε₁ ε₂ ε₃ κ (planeWaveAnsatz N L k (fun _ ↦ Φ) t) n =
      planeWaveScalarField N k ε₁ ε₂ ε₃ κ Φ * Complex.exp (I * (planeWavePhase N L k n : ℂ)) := by
  set E := Complex.exp (I * (planeWavePhase N L k n : ℂ))
  set δ : ℝ := 2 * Real.pi * (k : ℝ) / N
  have hEp : Complex.exp (I * (planeWavePhase N L k (n + 1) : ℂ)) =
      E * Complex.exp (I * (δ : ℂ)) := planeWavePhase_step N hL k n
  have hEm : Complex.exp (I * (planeWavePhase N L k (n - 1) : ℂ)) =
      E * Complex.exp (-I * (δ : ℂ)) := by
    have hstep := planeWavePhase_step N hL k (n - 1); rw [sub_add_cancel] at hstep
    calc Complex.exp (I * (planeWavePhase N L k (n - 1) : ℂ))
      _ = Complex.exp (I * (planeWavePhase N L k (n - 1) : ℂ)) *
            (Complex.exp (I * (δ : ℂ)) * Complex.exp (-I * (δ : ℂ))) := by
          rw [← Complex.exp_add, show I * (δ : ℂ) + -I * (δ : ℂ) = 0 by ring,
            Complex.exp_zero, mul_one]
      _ = E * Complex.exp (-I * (δ : ℂ)) := by rw [← mul_assoc, ← hstep]
  have hlap : Complex.exp (I * (δ : ℂ)) - 2 + Complex.exp (-I * (δ : ℂ)) =
      ((-4 * (Real.sin (Real.pi * (k : ℝ) / N)) ^ 2 : ℝ) : ℂ) := by
    rw [show I * (δ : ℂ) = (δ : ℂ) * I by ring, show -I * (δ : ℂ) = -(δ : ℂ) * I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos : Real.cos δ = 1 - 2 * (Real.sin (Real.pi * (k : ℝ) / N)) ^ 2 := by
      have h1 := Real.cos_two_mul (Real.pi * (k : ℝ) / N)
      have h2 := Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) / N)
      rw [show 2 * (Real.pi * (k : ℝ) / N) = δ by dsimp [δ]; ring] at h1; linarith
    rw [hcos]; push_cast; ring
  have hnorm : ‖Φ * Complex.exp (I * (planeWavePhase N L k n : ℂ))‖ = ‖Φ‖ := by
    rw [norm_mul, show I * (planeWavePhase N L k n : ℂ) = (planeWavePhase N L k n : ℂ) * I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  simp only [periodicDglField_apply, planeWaveAnsatz, planeWaveScalarField, planeWaveLambda,
    hEp, hEm]
  rw [hnorm]; change _ = _ * E
  rw [show Φ * (E * Complex.exp (I * (δ : ℂ))) - 2 * (Φ * E) +
        Φ * (E * Complex.exp (-I * (δ : ℂ))) =
      Φ * E * (Complex.exp (I * (δ : ℂ)) - 2 + Complex.exp (-I * (δ : ℂ))) by ring, hlap]
  calc (ε₁ : ℂ) * (Φ * E) + ((ε₂ : ℂ) + I) *
        (Φ * E * ((-4 * (Real.sin (Real.pi * (k : ℝ) / N)) ^ 2 : ℝ) : ℂ)) -
      ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖Φ‖ ^ 2 : ℝ) : ℂ) * (Φ * E))
    _ = ((ε₁ : ℂ) * Φ + (4 * ((I * I) * (ε₂ : ℂ) - I) *
          (((Real.sin (Real.pi * (k : ℝ) / N)) ^ 2 : ℝ) : ℂ)) * Φ -
        ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖Φ‖ ^ 2 : ℝ) : ℂ) * Φ)) * E := by
      rw [Complex.I_mul_I]; push_cast; ring
    _ = ((ε₁ : ℂ) * Φ - I * (-4 * (I * (ε₂ : ℂ) - 1) *
          (((Real.sin (Real.pi * (k : ℝ) / N)) ^ 2 : ℝ) : ℂ)) * Φ -
        ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖Φ‖ ^ 2 : ℝ) : ℂ) * Φ)) * E := by ring

/-- Plane-wave ansatz `planeWaveAnsatz N L k Φ` solves `periodicDglField` iff `Φ` solves the
reduced complex scalar ODE `planeWaveScalarField N k ε₁ ε₂ ε₃ κ`. -/
theorem planeWaveAnsatz_hasDerivAt_iff (N : ℕ) [NeZero N] {L : ℝ} (hL : 0 < L) (k : ℕ)
    (ε₁ ε₂ ε₃ κ : ℝ) (Φ : ℝ → ℂ) (t : ℝ) :
    HasDerivAt (planeWaveAnsatz N L k Φ)
      (periodicDglField N ε₁ ε₂ ε₃ κ (planeWaveAnsatz N L k Φ t)) t ↔
    HasDerivAt Φ (planeWaveScalarField N k ε₁ ε₂ ε₃ κ (Φ t)) t := by
  constructor
  · intro h
    have hn : HasDerivAt (fun τ ↦ planeWaveAnsatz N L k Φ τ 0)
        (periodicDglField N ε₁ ε₂ ε₃ κ (planeWaveAnsatz N L k Φ t) 0) t := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) (0 : ZMod N)).hasFDerivAt.comp_hasDerivAt t h
    have hE := Complex.exp_ne_zero (I * (planeWavePhase N L k 0 : ℂ))
    change HasDerivAt (fun τ ↦ planeWaveAnsatz N L k Φ τ 0)
      (periodicDglField N ε₁ ε₂ ε₃ κ (planeWaveAnsatz N L k (fun _ ↦ Φ t) t) 0) t at hn
    rw [periodicDglField_planeWaveAnsatz N hL.ne' k ε₁ ε₂ ε₃ κ (Φ t) t 0] at hn
    simpa [planeWaveAnsatz, mul_inv_cancel_right₀ hE] using
      hn.mul_const (Complex.exp (I * (planeWavePhase N L k 0 : ℂ)))⁻¹
  · intro hΦ
    rw [hasDerivAt_iff_hasFDerivAt,
      show ContinuousLinearMap.toSpanSingleton ℝ
          (periodicDglField N ε₁ ε₂ ε₃ κ (planeWaveAnsatz N L k Φ t)) =
        ContinuousLinearMap.pi fun n ↦ ContinuousLinearMap.toSpanSingleton ℝ
          (periodicDglField N ε₁ ε₂ ε₃ κ (planeWaveAnsatz N L k Φ t) n) by ext c; simp]
    rw [hasFDerivAt_pi]; intro n; rw [← hasDerivAt_iff_hasFDerivAt]
    change HasDerivAt (fun τ ↦ planeWaveAnsatz N L k Φ τ n)
      (periodicDglField N ε₁ ε₂ ε₃ κ (planeWaveAnsatz N L k (fun _ ↦ Φ t) t) n) t
    rw [periodicDglField_planeWaveAnsatz N hL.ne' k ε₁ ε₂ ε₃ κ (Φ t) t n]
    exact hΦ.mul_const (Complex.exp (I * (planeWavePhase N L k n : ℂ)))

private lemma I_mul_planeWaveLambda_eq (N k : ℕ) (ε₂ : ℝ) :
    I * planeWaveLambda N k ε₂ =
      ((4 * ε₂ * Real.sin (Real.pi * (k : ℝ) / N) ^ 2 : ℝ) : ℂ) +
        ((4 * Real.sin (Real.pi * (k : ℝ) / N) ^ 2 : ℝ) : ℂ) * I := by
  rw [planeWaveLambda_def]
  calc I * (-4 * (I * (ε₂ : ℂ) - 1) * (((Real.sin (Real.pi * (k : ℝ) / N)) ^ 2 : ℝ) : ℂ))
    _ = (-4 * ((I ^ 2) * (ε₂ : ℂ) - I)) * (((Real.sin (Real.pi * (k : ℝ) / N)) ^ 2 : ℝ) : ℂ) := by
        ring
    _ = ((4 * ε₂ * Real.sin (Real.pi * (k : ℝ) / N) ^ 2 : ℝ) : ℂ) +
          ((4 * Real.sin (Real.pi * (k : ℝ) / N) ^ 2 : ℝ) : ℂ) * I := by
        rw [Complex.I_sq]; push_cast; ring

/-- Integrating-factor reduction `\eqref{ans3}`: when `k = 0` or `ε₂ = 0`, the modulated
amplitude `b(t) = exp(i Λ t) Φ(t)` (`Φ(t) = exp(-i Λ t) b(t)`) preserves `‖b t‖ = ‖Φ t‖` and
satisfies `b'(t) = ε₁ b(t) - (ε₃ + i κ) ‖b(t)‖² b(t)` iff `Φ` solves `planeWaveScalarField`. -/
theorem planeWave_reduced_hasDerivAt_iff (N k : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) (hk0 : k = 0 ∨ ε₂ = 0)
    {Φ b : ℝ → ℂ} (hb : ∀ τ, b τ = Complex.exp (I * planeWaveLambda N k ε₂ * (τ : ℂ)) * Φ τ)
    (t : ℝ) :
    HasDerivAt Φ (planeWaveScalarField N k ε₁ ε₂ ε₃ κ (Φ t)) t ↔
    HasDerivAt b ((ε₁ : ℂ) * b t - ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖b t‖ ^ 2 : ℝ) : ℂ) * b t))
      t := by
  have him : I * planeWaveLambda N k ε₂ =
      ((4 * Real.sin (Real.pi * (k : ℝ) / N) ^ 2 : ℝ) : ℂ) * I := by
    rw [I_mul_planeWaveLambda_eq]
    rcases hk0 with rfl | rfl
    · simp
    · simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add]
  let μ : ℝ := 4 * Real.sin (Real.pi * (k : ℝ) / N) ^ 2
  have hnorm : ∀ τ, ‖b τ‖ = ‖Φ τ‖ := fun τ ↦ by
    rw [hb τ, norm_mul, him,
      show ((μ : ℝ) : ℂ) * I * (τ : ℂ) = ((μ * τ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  constructor
  · intro hΦ
    have hexp_arg : HasDerivAt (fun τ : ℝ ↦ I * planeWaveLambda N k ε₂ * (τ : ℂ))
        (I * planeWaveLambda N k ε₂) t := by
      simpa only [Complex.ofReal_one, mul_one] using
        (hasDerivAt_id' t).ofReal_comp.const_mul (I * planeWaveLambda N k ε₂)
    have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (I * planeWaveLambda N k ε₂ * (τ : ℂ)))
        (Complex.exp (I * planeWaveLambda N k ε₂ * (t : ℂ)) * (I * planeWaveLambda N k ε₂)) t :=
      hexp_arg.cexp
    refine ((hexp.mul hΦ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hb)).congr_deriv ?_
    rw [planeWaveScalarField_def, hnorm t, hb t]
    ring
  · intro hb_d
    have hΦ_eq : ∀ τ : ℝ, Φ τ = Complex.exp (-I * planeWaveLambda N k ε₂ * (τ : ℂ)) * b τ := by
      intro τ; rw [hb τ, ← mul_assoc, ← Complex.exp_add]
      rw [show -I * planeWaveLambda N k ε₂ * (τ : ℂ) +
        I * planeWaveLambda N k ε₂ * (τ : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
    have hexp_arg : HasDerivAt (fun τ : ℝ ↦ -I * planeWaveLambda N k ε₂ * (τ : ℂ))
        (-I * planeWaveLambda N k ε₂) t := by
      simpa only [Complex.ofReal_one, mul_one] using
        (hasDerivAt_id' t).ofReal_comp.const_mul (-I * planeWaveLambda N k ε₂)
    have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-I * planeWaveLambda N k ε₂ * (τ : ℂ)))
        (Complex.exp (-I * planeWaveLambda N k ε₂ * (t : ℂ)) * (-I * planeWaveLambda N k ε₂))
        t := hexp_arg.cexp
    refine ((hexp.mul hb_d).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hΦ_eq)).congr_deriv ?_
    have hcancel : Complex.exp (-I * planeWaveLambda N k ε₂ * (t : ℂ)) * b t = Φ t :=
      (hΦ_eq t).symm
    rw [planeWaveScalarField_def, hnorm t]
    linear_combination
      ((ε₁ : ℂ) - ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖Φ t‖ ^ 2 : ℝ) : ℂ)) -
        I * planeWaveLambda N k ε₂) * hcancel

/-- Polar amplitude and phase ODEs for a plane-wave solution `Φ(t) = φ(t) exp(i θ(t))`. -/
theorem polar_planeWave_hasDerivAt (N k : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) {Φ : ℝ → ℂ} {φ θ : ℝ → ℝ}
    {φ' θ' t : ℝ} (hpolar : ∀ τ, Φ τ = (φ τ : ℂ) * Complex.exp (I * (θ τ : ℂ)))
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t)
    (hΦ : HasDerivAt Φ (planeWaveScalarField N k ε₁ ε₂ ε₃ κ (Φ t)) t) :
    HasDerivAt φ (ε₁ * φ t - (I * planeWaveLambda N k ε₂ * (φ t : ℂ)).re - ε₃ * (φ t) ^ 3) t ∧
    φ t * θ' = -(I * planeWaveLambda N k ε₂ * (φ t : ℂ)).im - κ * (φ t) ^ 3 ∧
    (φ t ≠ 0 → HasDerivAt θ (-(I * planeWaveLambda N k ε₂).im - κ * (φ t) ^ 2) t) := by
  have hφc : HasDerivAt (fun τ ↦ (φ τ : ℂ)) (φ' : ℂ) t := by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hφ
  have hθc : HasDerivAt (fun τ ↦ I * (θ τ : ℂ)) (I * (θ' : ℂ)) t := by
    simpa [Function.comp_def] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hθ).const_mul I
  have hprod : HasDerivAt Φ
      (((φ' : ℂ) + (φ t : ℂ) * (I * (θ' : ℂ))) * Complex.exp (I * (θ t : ℂ))) t := by
    rw [funext hpolar]; convert hφc.mul hθc.cexp using 1; ring
  have heq := hprod.unique hΦ
  have hnorm : ‖Φ t‖ = |φ t| := by
    rw [hpolar t, norm_mul, show I * (θ t : ℂ) = (θ t : ℂ) * I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [planeWaveScalarField, hnorm, sq_abs, hpolar t] at heq
  have hcancel : (φ' : ℂ) + (φ t : ℂ) * (I * (θ' : ℂ)) =
      (ε₁ : ℂ) * (φ t : ℂ) - I * planeWaveLambda N k ε₂ * (φ t : ℂ) -
        ((ε₃ : ℂ) + I * (κ : ℂ)) * (((φ t) ^ 2 : ℝ) : ℂ) * (φ t : ℂ) :=
    mul_right_cancel₀ (Complex.exp_ne_zero _) (by linear_combination heq)
  have hre := congrArg Complex.re hcancel
  have him := congrArg Complex.im hcancel
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] at hre
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, mul_zero, one_mul, add_zero, zero_add] at him
  have hre_lam : (I * planeWaveLambda N k ε₂ * (φ t : ℂ)).re =
      -(planeWaveLambda N k ε₂).im * φ t := by
    rw [Complex.mul_re, Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have him_lam : (I * planeWaveLambda N k ε₂ * (φ t : ℂ)).im =
      (planeWaveLambda N k ε₂).re * φ t := by
    rw [Complex.mul_im, Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add]
  have hIim : (I * planeWaveLambda N k ε₂).im = (planeWaveLambda N k ε₂).re :=
    Complex.I_mul_im _
  refine ⟨by convert hφ using 1; rw [hre_lam]; linarith, by rw [him_lam]; linarith, fun hne ↦ ?_⟩
  have hθ'_eq : θ' = -(I * planeWaveLambda N k ε₂).im - κ * (φ t) ^ 2 := by
    apply mul_left_cancel₀ hne
    rw [hIim]
    linear_combination him
  rwa [← hθ'_eq]

/-- At `k = 0` or `ε₂ = 0`, the polar amplitude and phase of `Φ(t) = φ(t) exp(i θ(t))` satisfy
`φ' = ε₁ φ - ε₃ φ³` and `φ θ' = -4 sin²(π k / N) φ - κ φ³` (`θ' = -4 sin²(π k / N) - κ φ²`
when `φ ≠ 0`). -/
theorem polar_planeWave_hasDerivAt_zero_mode (N k : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) (hk0 : k = 0 ∨ ε₂ = 0)
    {Φ : ℝ → ℂ} {φ θ : ℝ → ℝ} {φ' θ' t : ℝ}
    (hpolar : ∀ τ, Φ τ = (φ τ : ℂ) * Complex.exp (I * (θ τ : ℂ)))
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t)
    (hΦ : HasDerivAt Φ (planeWaveScalarField N k ε₁ ε₂ ε₃ κ (Φ t)) t) :
    HasDerivAt φ (ε₁ * φ t - ε₃ * (φ t) ^ 3) t ∧
    φ t * θ' = -4 * Real.sin (Real.pi * (k : ℝ) / N) ^ 2 * φ t - κ * (φ t) ^ 3 ∧
    (φ t ≠ 0 →
      HasDerivAt θ (-4 * Real.sin (Real.pi * (k : ℝ) / N) ^ 2 - κ * (φ t) ^ 2) t) := by
  obtain ⟨hφd, hph1, hph2⟩ := polar_planeWave_hasDerivAt N k ε₁ ε₂ ε₃ κ hpolar hφ hθ hΦ
  have him1 : (I * planeWaveLambda N k ε₂).im = 4 * Real.sin (Real.pi * (k : ℝ) / N) ^ 2 := by
    rw [I_mul_planeWaveLambda_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add]
  have him2 : (I * planeWaveLambda N k ε₂ * (φ t : ℂ)).im =
      4 * Real.sin (Real.pi * (k : ℝ) / N) ^ 2 * φ t := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, him1]
  have hzero : (I * planeWaveLambda N k ε₂ * (φ t : ℂ)).re = 0 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      I_mul_planeWaveLambda_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
    rcases hk0 with rfl | rfl
    · simp
    · simp
  rw [hzero, sub_zero] at hφd
  rw [him2] at hph1
  simp only [him1] at hph2
  exact ⟨hφd, by linarith, fun hne ↦ by simpa only [neg_mul] using hph2 hne⟩

/-- Polar reduction of the modulated variable `\eqref{ans3}` (`b(t) = φ(t) exp(i θ(t))`):
gives `\eqref{ans4}` (`φ' = ε₁ φ - ε₃ φ³`) and the repaired phase equation `φ θ' = -κ φ³`
(`θ' = -κ φ²` when `φ ≠ 0`, correcting L621's `θ' = φ²`). -/
theorem polar_planeWaveReduced_hasDerivAt (ε₁ ε₃ κ : ℝ) {b : ℝ → ℂ} {φ θ : ℝ → ℝ}
    {φ' θ' t : ℝ} (hpolar : ∀ τ, b τ = (φ τ : ℂ) * Complex.exp (I * (θ τ : ℂ)))
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t)
    (hb : HasDerivAt b
      ((ε₁ : ℂ) * b t - ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖b t‖ ^ 2 : ℝ) : ℂ) * b t)) t) :
    HasDerivAt φ (ε₁ * φ t - ε₃ * (φ t) ^ 3) t ∧
    φ t * θ' = -κ * (φ t) ^ 3 ∧
    (φ t ≠ 0 → HasDerivAt θ (-κ * (φ t) ^ 2) t) := by
  have hb' : HasDerivAt b (planeWaveScalarField 1 0 ε₁ 0 ε₃ κ (b t)) t := by
    simpa [planeWaveScalarField_def] using hb
  simpa using polar_planeWave_hasDerivAt_zero_mode 1 0 ε₁ 0 ε₃ κ (Or.inl rfl) hpolar hφ hθ hb'

/-- Explicit squared-amplitude solution `|Φ(t)|²` of `(|Φ|²)' = 2 ε₁ |Φ|² - 2 ε₃ |Φ|⁴`. -/
def backgroundAmpSq (ε₁ ε₃ φ₀ t : ℝ) : ℝ :=
  if ε₁ = 0 then φ₀ ^ 2 / (1 + 2 * ε₃ * φ₀ ^ 2 * t)
  else (ε₁ * φ₀ ^ 2 * Real.exp (2 * ε₁ * t)) /
    (ε₁ - ε₃ * φ₀ ^ 2 + ε₃ * φ₀ ^ 2 * Real.exp (2 * ε₁ * t))

theorem backgroundAmpSq_def (ε₁ ε₃ φ₀ t : ℝ) :
    backgroundAmpSq ε₁ ε₃ φ₀ t =
      if ε₁ = 0 then φ₀ ^ 2 / (1 + 2 * ε₃ * φ₀ ^ 2 * t)
      else (ε₁ * φ₀ ^ 2 * Real.exp (2 * ε₁ * t)) /
        (ε₁ - ε₃ * φ₀ ^ 2 + ε₃ * φ₀ ^ 2 * Real.exp (2 * ε₁ * t)) := by rfl

/-- Initial condition `backgroundAmpSq ε₁ ε₃ φ₀ 0 = φ₀²`. -/
theorem backgroundAmpSq_zero (ε₁ ε₃ φ₀ : ℝ) : backgroundAmpSq ε₁ ε₃ φ₀ 0 = φ₀ ^ 2 := by
  dsimp [backgroundAmpSq]; split_ifs with h0
  · simp
  · simp only [mul_zero, Real.exp_zero, mul_one, sub_add_cancel]; exact mul_div_cancel_left₀ _ h0

/-- Exact ODE verification for `backgroundAmpSq ε₁ ε₃ φ₀`. -/
theorem backgroundAmpSq_hasDerivAt (ε₁ ε₃ φ₀ t : ℝ)
    (hden : (ε₁ = 0 ∧ 1 + 2 * ε₃ * φ₀ ^ 2 * t ≠ 0) ∨
      (ε₁ ≠ 0 ∧ ε₁ - ε₃ * φ₀ ^ 2 + ε₃ * φ₀ ^ 2 * Real.exp (2 * ε₁ * t) ≠ 0)) :
    HasDerivAt (backgroundAmpSq ε₁ ε₃ φ₀)
      (2 * ε₁ * backgroundAmpSq ε₁ ε₃ φ₀ t - 2 * ε₃ * (backgroundAmpSq ε₁ ε₃ φ₀ t) ^ 2) t := by
  change HasDerivAt (fun τ ↦ if ε₁ = 0 then φ₀ ^ 2 / (1 + 2 * ε₃ * φ₀ ^ 2 * τ)
    else (ε₁ * φ₀ ^ 2 * Real.exp (2 * ε₁ * τ)) /
      (ε₁ - ε₃ * φ₀ ^ 2 + ε₃ * φ₀ ^ 2 * Real.exp (2 * ε₁ * τ))) _ t
  rcases hden with ⟨rfl, hd⟩ | ⟨hne, hd⟩
  · simp only [↓reduceIte]; convert (hasDerivAt_const t (φ₀ ^ 2)).div
      ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).const_mul (2 * ε₃ * φ₀ ^ 2))) hd using 1
    dsimp only [backgroundAmpSq]; simp only [Pi.add_apply, ↓reduceIte]; field_simp [hd]; ring
  · simp only [hne, ↓reduceIte]; have he := HasDerivAt.exp ((hasDerivAt_id' t).const_mul (2 * ε₁))
    convert (he.const_mul (ε₁ * φ₀ ^ 2)).div
      ((hasDerivAt_const t (ε₁ - ε₃ * φ₀ ^ 2)).add (he.const_mul (ε₃ * φ₀ ^ 2))) hd using 1
    dsimp only [backgroundAmpSq]; simp only [Pi.add_apply, hne, ↓reduceIte]; field_simp [hd]; ring

/-- Explicit scalar amplitude `φ(t) = √(backgroundAmpSq ε₁ ε₃ φ₀ t)` solves `φ' = ε₁ φ - ε₃ φ³`
where `backgroundAmpSq ε₁ ε₃ φ₀ t > 0`. -/
theorem sqrt_backgroundAmpSq_hasDerivAt (ε₁ ε₃ φ₀ t : ℝ)
    (hden : (ε₁ = 0 ∧ 1 + 2 * ε₃ * φ₀ ^ 2 * t ≠ 0) ∨
      (ε₁ ≠ 0 ∧ ε₁ - ε₃ * φ₀ ^ 2 + ε₃ * φ₀ ^ 2 * Real.exp (2 * ε₁ * t) ≠ 0))
    (hpos : 0 < backgroundAmpSq ε₁ ε₃ φ₀ t) :
    HasDerivAt (fun τ ↦ Real.sqrt (backgroundAmpSq ε₁ ε₃ φ₀ τ))
      (ε₁ * Real.sqrt (backgroundAmpSq ε₁ ε₃ φ₀ t) -
        ε₃ * (Real.sqrt (backgroundAmpSq ε₁ ε₃ φ₀ t)) ^ 3) t := by
  have hd := (backgroundAmpSq_hasDerivAt ε₁ ε₃ φ₀ t hden).sqrt hpos.ne'
  refine hd.congr_deriv ?_
  set y := backgroundAmpSq ε₁ ε₃ φ₀ t
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hpos.le
  have hsq3 : Real.sqrt y ^ 3 = y * Real.sqrt y := by
    calc Real.sqrt y ^ 3 = Real.sqrt y ^ 2 * Real.sqrt y := by ring
      _ = y * Real.sqrt y := by rw [hsq]
  have hspos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hpos
  rw [hsq3]
  field_simp [hspos.ne']
  rw [hsq]
  ring

/-- Positive-gain plane-wave limit `lim_{t → ∞} |Φ(t)|² = ε₁ / ε₃` (`ε₁ > 0, ε₃ > 0, φ₀ ≠ 0`). -/
theorem backgroundAmpSq_tendsto_div {ε₁ ε₃ φ₀ : ℝ} (hε₁ : 0 < ε₁) (hε₃ : 0 < ε₃) (hφ₀ : φ₀ ≠ 0) :
    Tendsto (backgroundAmpSq ε₁ ε₃ φ₀) atTop (𝓝 (ε₁ / ε₃)) := by
  have hφ2 : 0 < φ₀ ^ 2 := sq_pos_of_ne_zero hφ₀
  have heq_ev : (backgroundAmpSq ε₁ ε₃ φ₀) =ᶠ[atTop] fun t ↦
      (ε₁ * φ₀ ^ 2) / ((ε₁ - ε₃ * φ₀ ^ 2) * Real.exp (-2 * ε₁ * t) + ε₃ * φ₀ ^ 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp [backgroundAmpSq]; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hε₁.ne']
    have hexp : Real.exp (-2 * ε₁ * t) * Real.exp (2 * ε₁ * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hpos_term : 0 ≤ ε₃ * φ₀ ^ 2 * (Real.exp (2 * ε₁ * t) - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by nlinarith)))
    have hden1 : ε₁ - ε₃ * φ₀ ^ 2 + ε₃ * φ₀ ^ 2 * Real.exp (2 * ε₁ * t) ≠ 0 := by linarith
    have hden2 : (ε₁ - ε₃ * φ₀ ^ 2) * Real.exp (-2 * ε₁ * t) + ε₃ * φ₀ ^ 2 ≠ 0 := by
      intro h; have hm := congrArg (· * Real.exp (2 * ε₁ * t)) h; simp only [zero_mul] at hm
      have h1 : ε₁ + ε₃ * φ₀ ^ 2 * (Real.exp (2 * ε₁ * t) - 1) = 0 := by
        linear_combination hm - (ε₁ - ε₃ * φ₀ ^ 2) * hexp
      linarith
    rw [div_eq_div_iff hden1 hden2]; linear_combination (ε₁ * φ₀ ^ 2) * (ε₁ - ε₃ * φ₀ ^ 2) * hexp
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * ε₁ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  refine Tendsto.congr' heq_ev.symm ?_
  convert (tendsto_const_nhds (x := ε₁ * φ₀ ^ 2)).div
    ((hexp0.const_mul (ε₁ - ε₃ * φ₀ ^ 2)).add (tendsto_const_nhds (x := ε₃ * φ₀ ^ 2)))
    (by simp only [mul_zero, zero_add, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero,
      not_false_eq_true, pow_eq_zero_iff, not_or]; exact ⟨hε₃.ne', hφ₀⟩) using 2
  simp; field_simp [hε₃.ne', hφ2.ne']

/-- Subcritical plane-wave decay `lim_{t → ∞} |Φ(t)|² = 0` (`ε₁ = -e1 < 0, ε₃ > 0`). -/
theorem backgroundAmpSq_tendsto_zero {e1 ε₃ : ℝ} (he1 : 0 < e1) (hε₃ : 0 < ε₃) (φ₀ : ℝ) :
    Tendsto (backgroundAmpSq (-e1) ε₃ φ₀) atTop (𝓝 0) := by
  have hfn : backgroundAmpSq (-e1) ε₃ φ₀ = fun t ↦
      ((-e1) * φ₀ ^ 2 * Real.exp (-2 * e1 * t)) /
        (-e1 - ε₃ * φ₀ ^ 2 + ε₃ * φ₀ ^ 2 * Real.exp (-2 * e1 * t)) := by
    ext t; dsimp [backgroundAmpSq]
    rw [ite_eq_right_iff.mpr (by intro h0; linarith), show 2 * (-e1) * t = -2 * e1 * t by ring]
  rw [hfn]
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * e1 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  convert (hexp0.const_mul ((-e1) * φ₀ ^ 2)).div
    ((tendsto_const_nhds (x := -e1 - ε₃ * φ₀ ^ 2)).add (hexp0.const_mul (ε₃ * φ₀ ^ 2)))
    (by simpa using (by nlinarith [sq_nonneg φ₀] : -e1 - ε₃ * φ₀ ^ 2 ≠ 0)) using 2
  simp

/-- Plane-wave finite-time blow-up at `riccatiBlowUpTime ε₁ e3 (φ₀ ^ 2)` (`ε₃ = -e3 < 0`,
`φ₀ ≠ 0`, `ε₁ + e3 φ₀² > 0`, covering both `ε₁ ≠ 0` and repaired `ε₁ = 0`). -/
theorem backgroundAmpSq_tendsto_atTop {ε₁ e3 φ₀ : ℝ} (he3 : 0 < e3) (hφ₀ : φ₀ ≠ 0)
    (hcrit : 0 < ε₁ + e3 * φ₀ ^ 2) :
    Tendsto (backgroundAmpSq ε₁ (-e3) φ₀) (𝓝[<] riccatiBlowUpTime ε₁ e3 (φ₀ ^ 2)) atTop := by
  have hφ2 : 0 < φ₀ ^ 2 := sq_pos_of_ne_zero hφ₀
  have hTs_pos : 0 < riccatiBlowUpTime ε₁ e3 (φ₀ ^ 2) := riccatiBlowUpTime_pos he3 hφ2 hcrit
  by_cases h0 : ε₁ = 0
  · subst h0; rw [riccatiBlowUpTime_def] at hTs_pos ⊢; simp only [↓reduceIte] at hTs_pos ⊢
    have hinv_tendsto : Tendsto (fun t ↦ (φ₀ ^ 2 / (1 + 2 * (-e3) * φ₀ ^ 2 * t))⁻¹)
        (𝓝[<] (1 / (2 * e3 * φ₀ ^ 2))) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simp only [inv_div]; convert ((by fun_prop : Continuous fun t : ℝ ↦
          (1 + 2 * (-e3) * φ₀ ^ 2 * t) / φ₀ ^ 2).tendsto _).mono_left nhdsWithin_le_nhds using 1
        congr 1; field_simp [he3.ne', hφ2.ne']; ring
      · filter_upwards [Ioo_mem_nhdsLT hTs_pos] with t ht
        rw [mem_Ioi, inv_pos]; refine div_pos hφ2 ?_
        have hmul := mul_lt_mul_of_pos_left ht.2 (by positivity : 0 < 2 * e3 * φ₀ ^ 2)
        rw [mul_one_div_cancel (by positivity)] at hmul; linarith
    rw [show backgroundAmpSq 0 (-e3) φ₀ = fun t ↦ (φ₀ ^ 2 / (1 + 2 * (-e3) * φ₀ ^ 2 * t))⁻¹⁻¹ by
      ext t; dsimp [backgroundAmpSq]; simp]; exact tendsto_inv_nhdsGT_zero.comp hinv_tendsto
  · rw [riccatiBlowUpTime_def] at hTs_pos ⊢; simp only [h0, ↓reduceIte] at hTs_pos ⊢
    have harg : 0 < 1 + ε₁ / (e3 * φ₀ ^ 2) := by
      rw [one_add_div (by positivity)]; exact div_pos (by linarith) (by positivity)
    have hexpTs : Real.exp (2 * ε₁ * (1 / (2 * ε₁) * Real.log (1 + ε₁ / (e3 * φ₀ ^ 2)))) =
        1 + ε₁ / (e3 * φ₀ ^ 2) := by
      rw [show 2 * ε₁ * (1 / (2 * ε₁) * Real.log (1 + ε₁ / (e3 * φ₀ ^ 2))) =
        Real.log (1 + ε₁ / (e3 * φ₀ ^ 2)) by field_simp [h0], Real.exp_log harg]
    have hinv_tendsto : Tendsto
        (fun t ↦ ((ε₁ * φ₀ ^ 2 * Real.exp (2 * ε₁ * t)) /
          (ε₁ - (-e3) * φ₀ ^ 2 + (-e3) * φ₀ ^ 2 * Real.exp (2 * ε₁ * t)))⁻¹)
        (𝓝[<] (1 / (2 * ε₁) * Real.log (1 + ε₁ / (e3 * φ₀ ^ 2)))) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simp only [inv_div]
        have hcont : Continuous (fun t : ℝ ↦
            (ε₁ - (-e3) * φ₀ ^ 2 + (-e3) * φ₀ ^ 2 * Real.exp (2 * ε₁ * t)) /
              (ε₁ * φ₀ ^ 2 * Real.exp (2 * ε₁ * t))) := by fun_prop (disch := intro t; positivity)
        convert (hcont.tendsto _).mono_left nhdsWithin_le_nhds using 1
        rw [hexpTs]; simp only [neg_mul, sub_neg_eq_add]; field_simp [h0, he3.ne', hφ2.ne']; ring_nf
      · filter_upwards [Ioo_mem_nhdsLT hTs_pos] with t ht
        rw [mem_Ioi, inv_pos]; rcases lt_or_gt_of_ne h0 with hneg | hpos
        · have hexp_gt : 1 + ε₁ / (e3 * φ₀ ^ 2) < Real.exp (2 * ε₁ * t) := by
            rw [← hexpTs]; exact Real.exp_lt_exp.mpr (by nlinarith [ht.2])
          have h1 := mul_lt_mul_of_pos_left hexp_gt (by positivity : 0 < e3 * φ₀ ^ 2)
          rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity)] at h1
          exact div_pos_of_neg_of_neg
            (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hφ2) (Real.exp_pos _)) (by linarith)
        · have hexp_lt : Real.exp (2 * ε₁ * t) < 1 + ε₁ / (e3 * φ₀ ^ 2) := by
            rw [← hexpTs]; exact Real.exp_lt_exp.mpr (by nlinarith [ht.2])
          have h1 := mul_lt_mul_of_pos_left hexp_lt (by positivity : 0 < e3 * φ₀ ^ 2)
          rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity)] at h1
          exact div_pos (by positivity) (by linarith)
    rw [show backgroundAmpSq ε₁ (-e3) φ₀ = fun t ↦ ((ε₁ * φ₀ ^ 2 * Real.exp (2 * ε₁ * t)) /
        (ε₁ - (-e3) * φ₀ ^ 2 + (-e3) * φ₀ ^ 2 * Real.exp (2 * ε₁ * t)))⁻¹⁻¹ by
      ext t; dsimp [backgroundAmpSq]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]; simp]
    exact tendsto_inv_nhdsGT_zero.comp hinv_tendsto

end PlaneWaveBackground

end

end Papers.arxiv_2303_02383
