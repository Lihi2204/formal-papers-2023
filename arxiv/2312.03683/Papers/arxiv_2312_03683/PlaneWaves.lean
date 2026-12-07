module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Fotopoulos, Nikos I. Karachalios,
   Vassilis Koukouloyannis, Paris Kyriazopoulos, Kostas Vetas, "The discrete nonlinear
   Schr\"odinger equation with linear gain and nonlinear loss: the infinite lattice with nonzero
   boundary conditions and its finite dimensional approximations", arXiv:2312.03683 (v3),
   https://arxiv.org/abs/2312.03683. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_03683.Defs
public import Papers.arxiv_2312_03683.PeriodicAttractor

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Plane Wave Solutions and Asymptotic Convergence

Formalization of Theorem 3.1 (Part 2) and the uniqueness Remark of
Fotopoulos–Karachalios–Koukouloyannis–Kyriazopoulos–Vetas (`arXiv:2312.03683v3`).
All results are proved under standard Lean axioms.

## Main results

- `perLaplacian_planeWave`, `planeWave_hasDerivAt_perDNLSVF`,
  `constPlaneWave_hasDerivAt_perDNLSVF`: exact plane-wave reduction of the periodic DNLS equation
  to the Bernoulli amplitude and phase ODE system.
- `planeWaveAmp`, `planeWaveTheta`, `planeWavePhaseShift`, `hasDerivAt_planeWaveAmp`,
  `hasDerivAt_planeWaveTheta`, `planeWaveTheta_sub_eq_integral`, `tendsto_planeWaveAmpSq`,
  `tendsto_planeWaveTheta_atTop`, `tendsto_planeWaveTheta_div`,
  `tendsto_planeWaveTheta_sub_linear`: explicit Bernoulli amplitude, integral phase, slant
  asymptote, backward blow-up time for `A₀ > A_*`, and sign characterization of the phase shift.
- `bernoulliPlaneWave_hasDerivAt_perDNLSVF_of_le_criticalAmp`,
  `bernoulliPlaneWave_hasDerivAt_perDNLSVF_of_gt_tMin`, `tendsto_norm_bernoulliPlaneWave_at_tMin`,
  `tendsto_norm_bernoulliPlaneWave_sub`, `omegaLimit_bernoulliPlaneWave_eq_rotated_orbit`,
  `theorem_3_1_part2_omegaLimit_eq_orbit`,
  `theorem_3_1_part2_omegaLimit_eq_orbit_of_phase_aligned`,
  `theorem_3_1_part2_zero_freq_phase_counterexample`, `eq_3_25_b_pos_counterexample`,
  `avgPower_planeWave_eq`, `tendsto_avgPower_planeWave`, `unique_const_planeWave_amp`,
  `unique_const_planeWave_of_hasDerivAt`: global `ℝ` and `(t_min, ∞)` ODE domains, backward
  norm blow-up for `A₀ > A_*`, convergence to the limiting orbit `𝒞_*`, exact averaged-power
  limit, and uniqueness of the constant-amplitude plane wave.
-/

public section

namespace Papers.arxiv_2312_03683

open scoped BigOperators ComplexConjugate
open Filter Topology

/-! ### Part 1: Discrete Laplacian and DNLS Evolution of Plane Waves -/

private lemma cexp_add_int_mul_two_pi_I (z : ℂ) (m : ℤ) :
    Complex.exp (z + (m : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma latticeCoord_shift_exists {N : ℕ} [NeZero N] (L : ℝ) (n : ZMod N) (s : ℤ) :
    ∃ m : ℤ, latticeCoord L (n + (s : ZMod N)) =
      latticeCoord L n + (s : ℝ) * (2 * L / (N : ℝ)) + (m : ℝ) * (2 * L) := by
  have hdvd : (N : ℤ) ∣ (((n + (s : ZMod N)).val : ℤ) - ((n.val : ℤ) + s)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp
  rcases hdvd with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hval : ((n + (s : ZMod N)).val : ℝ) = (n.val : ℝ) + (s : ℝ) + (N : ℝ) * (m : ℝ) := by
    have h1 : ((n + (s : ZMod N)).val : ℤ) = (n.val : ℤ) + s + (N : ℤ) * m := by linarith
    exact_mod_cast h1
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [latticeCoord_def, hval]
  field_simp [hN]
  ring

private lemma cexp_I_mul_latticeCoord_shift {N : ℕ} [NeZero N] {L : ℝ} (hL : L ≠ 0)
    (K : ℕ) (n : ZMod N) (s : ℤ) :
    let h := 2 * L / (N : ℝ)
    let q := (K : ℝ) * Real.pi / L
    Complex.exp (Complex.I * ((q * latticeCoord L (n + (s : ZMod N)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((s : ℝ) * (q * h) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((q * latticeCoord L n : ℝ) : ℂ)) := by
  intro h q
  rcases latticeCoord_shift_exists L n s with ⟨m, hm⟩
  rw [hm]
  have hmul : q * (2 * L) = 2 * (K : ℝ) * Real.pi := by
    dsimp only [q]
    field_simp [hL]
  have hreal : q * (latticeCoord L n + (s : ℝ) * h + (m : ℝ) * (2 * L)) =
      (s : ℝ) * (q * h) + q * latticeCoord L n + ((K * m : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    have h1 : q * ((m : ℝ) * (2 * L)) = (m : ℝ) * (q * (2 * L)) := by ring
    rw [mul_add, mul_add, h1, hmul]
    ring
  have harg :
      Complex.I * ((q * (latticeCoord L n + (s : ℝ) * h + (m : ℝ) * (2 * L)) : ℝ) : ℂ) =
        (Complex.I * (((s : ℝ) * (q * h) : ℝ) : ℂ) +
          Complex.I * ((q * latticeCoord L n : ℝ) : ℂ)) +
          ((K * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hreal]; push_cast; ring
  rw [harg, cexp_add_int_mul_two_pi_I, Complex.exp_add]

/-- Periodicity of the discrete plane-wave factor under a `+1` lattice shift on `ZMod N`. -/
lemma cexp_I_mul_latticeCoord_add_one {N : ℕ} [NeZero N] {L : ℝ} (hL : L ≠ 0)
    (K : ℕ) (n : ZMod N) :
    let h := 2 * L / (N : ℝ)
    let q := (K : ℝ) * Real.pi / L
    Complex.exp (Complex.I * ((q * latticeCoord L (n + 1) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((q * h : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((q * latticeCoord L n : ℝ) : ℂ)) := by
  simpa using cexp_I_mul_latticeCoord_shift hL K n 1

/-- Periodicity of the discrete plane-wave factor under a `-1` lattice shift on `ZMod N`. -/
lemma cexp_I_mul_latticeCoord_sub_one {N : ℕ} [NeZero N] {L : ℝ} (hL : L ≠ 0)
    (K : ℕ) (n : ZMod N) :
    let h := 2 * L / (N : ℝ)
    let q := (K : ℝ) * Real.pi / L
    Complex.exp (Complex.I * ((q * latticeCoord L (n - 1) : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * ((q * h : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((q * latticeCoord L n : ℝ) : ℂ)) := by
  simpa [sub_eq_add_neg] using cexp_I_mul_latticeCoord_shift hL K n (-1)

private lemma cexp_I_ofReal (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

private lemma cexp_neg_I_ofReal (θ : ℝ) :
    Complex.exp (-(Complex.I * (θ : ℂ))) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  have : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]

private lemma real_cos_eq_one_sub_two_sin_sq_half (θ : ℝ) :
    Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
  have h1 := Real.cos_two_mul' (θ / 2)
  have h2 : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have h3 : 2 * (θ / 2) = θ := by ring
  rw [h3, h2] at h1
  linarith

private lemma cexp_add_cexp_neg_sub_two (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - 2 + Complex.exp (-(Complex.I * (θ : ℂ))) =
      -((4 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  rw [cexp_I_ofReal, cexp_neg_I_ofReal]
  have hcos : (Real.cos θ : ℂ) = 1 - 2 * (Real.sin (θ / 2) : ℂ) ^ 2 := by
    exact_mod_cast real_cos_eq_one_sub_two_sin_sq_half θ
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  linear_combination 2 * hcos

/-- Action of the discrete periodic Laplacian on a plane wave configuration. -/
theorem perLaplacian_planeWave {N : ℕ} [NeZero N] {L : ℝ} (hL : L ≠ 0)
    (k : ℝ) (K : ℕ) (A Ω : ℝ → ℝ) (t : ℝ) (n : ZMod N) :
    let h := 2 * L / (N : ℝ)
    let q := (K : ℝ) * Real.pi / L
    perLaplacian k (planeWave L K A Ω t) n =
      -((4 * k * Real.sin (h * q / 2) ^ 2 : ℝ) : ℂ) * planeWave L K A Ω t n := by
  intro h q
  have hpw : ∀ m : ZMod N,
      planeWave L K A Ω t m =
        (A t : ℂ) * Complex.exp (-(Complex.I * (Ω t : ℂ))) *
          Complex.exp (Complex.I * ((q * latticeCoord L m : ℝ) : ℂ)) := by
    intro m
    rw [planeWave_apply]
    have hexp : Complex.I * ((q * latticeCoord L m - Ω t : ℝ) : ℂ) =
        -(Complex.I * (Ω t : ℂ)) + Complex.I * ((q * latticeCoord L m : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp, Complex.exp_add]; ring
  rw [perLaplacian_apply, hpw (n + 1), hpw n, hpw (n - 1),
    cexp_I_mul_latticeCoord_add_one hL K n, cexp_I_mul_latticeCoord_sub_one hL K n]
  set c := (A t : ℂ) * Complex.exp (-(Complex.I * (Ω t : ℂ)))
  set e := Complex.exp (Complex.I * ((q * latticeCoord L n : ℝ) : ℂ))
  have hfact :
      (k : ℂ) * (c * (Complex.exp (Complex.I * ((q * h : ℝ) : ℂ)) * e) - 2 * (c * e) +
          c * (Complex.exp (-(Complex.I * ((q * h : ℝ) : ℂ))) * e)) =
      (k : ℂ) * (Complex.exp (Complex.I * ((q * h : ℝ) : ℂ)) - 2 +
          Complex.exp (-(Complex.I * ((q * h : ℝ) : ℂ)))) * (c * e) := by ring
  rw [hfact, cexp_add_cexp_neg_sub_two (q * h), show q * h / 2 = h * q / 2 by ring]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

/-- Pointwise modulus of a plane wave equals `|A(t)|`. -/
lemma norm_planeWave_apply {N : ℕ} (L : ℝ) (K : ℕ) (A Ω : ℝ → ℝ) (t : ℝ) (n : ZMod N) :
    ‖planeWave L K A Ω t n‖ = |A t| := by
  rw [planeWave_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Coordinatewise `HasDerivAt` criterion for `PerSpace N`. -/
private lemma hasDerivAt_perSpace_iff {N : ℕ} [NeZero N] {f : ℝ → PerSpace N}
    {f' : PerSpace N} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ n : ZMod N, HasDerivAt (fun s ↦ f s n) (f' n) t := by
  let e : PerSpace N ≃L[ℝ] (ZMod N → ℂ) :=
    (WithLp.linearEquiv 2 ℝ (ZMod N → ℂ)).toContinuousLinearEquiv
  constructor
  · intro hf n
    have hpi : HasDerivAt (fun s ↦ e (f s)) (e f') t :=
      e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf
    exact (hasDerivAt_pi.mp hpi) n
  · intro hcoord
    have hpi : HasDerivAt (fun s ↦ e (f s)) (e f') t := hasDerivAt_pi.mpr hcoord
    have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
    simpa [Function.comp_def] using hcomp

/-- Any plane wave whose amplitude and phase satisfy the reduced ODE system (3.4)–(3.5) is a
solution of the periodic DNLS equation. -/
theorem planeWave_hasDerivAt_perDNLSVF {N : ℕ} [NeZero N] {k γ δ L : ℝ} (hL : L ≠ 0)
    (K : ℕ) {A Θ : ℝ → ℝ} {t : ℝ}
    (hA : HasDerivAt A (γ * A t + δ * A t ^ 3) t)
    (hΘ : HasDerivAt Θ (A t ^ 2) t) :
    let h := 2 * L / (N : ℝ)
    let q := (K : ℝ) * Real.pi / L
    let Ω : ℝ → ℝ := fun s ↦ 4 * k * Real.sin (h * q / 2) ^ 2 * s - Θ s
    HasDerivAt (planeWave (N := N) L K A Ω)
      (perDNLSVF k γ δ (planeWave (N := N) L K A Ω t)) t := by
  intro h q Ω
  rw [hasDerivAt_perSpace_iff]
  intro n
  have hΩ : HasDerivAt Ω (4 * k * Real.sin (h * q / 2) ^ 2 - A t ^ 2) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 4 * k * Real.sin (h * q / 2) ^ 2 * s)
        (4 * k * Real.sin (h * q / 2) ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * k * Real.sin (h * q / 2) ^ 2)
    exact hlin.sub hΘ
  have hφ : HasDerivAt (fun s ↦ q * latticeCoord L n - Ω s)
      (-(4 * k * Real.sin (h * q / 2) ^ 2 - A t ^ 2)) t := by
    simpa using (hasDerivAt_const t (q * latticeCoord L n)).fun_sub hΩ
  have hexp : HasDerivAt
      (fun s ↦ Complex.exp (Complex.I * ((q * latticeCoord L n - Ω s : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((q * latticeCoord L n - Ω t : ℝ) : ℂ)) *
        (Complex.I * ((-(4 * k * Real.sin (h * q / 2) ^ 2 - A t ^ 2) : ℝ) : ℂ))) t :=
    ((hφ.ofReal_comp).const_mul Complex.I).cexp
  have hprod := hA.ofReal_comp.mul hexp
  have heq : (fun s ↦ planeWave (N := N) L K A Ω s n) =
      fun s ↦ (A s : ℂ) *
        Complex.exp (Complex.I * ((q * latticeCoord L n - Ω s : ℝ) : ℂ)) := by
    ext s; exact planeWave_apply L K A Ω s n
  rw [heq]
  convert hprod using 1
  rw [perDNLSVF_apply, perLaplacian_planeWave hL, cubicNL_def, norm_planeWave_apply, sq_abs,
    planeWave_apply]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

/-- The constant-amplitude plane wave `w_∞(t)` with amplitude `A_*` solves the periodic DNLS
equation for all `t : ℝ`. -/
theorem constPlaneWave_hasDerivAt_perDNLSVF {N : ℕ} [NeZero N] {k γ δ L : ℝ} (hL : L ≠ 0)
    (hγ : 0 < γ) (hδ : δ < 0) (K : ℕ) (t : ℝ) :
    HasDerivAt (constPlaneWave (N := N) k L (criticalAmp γ δ) K)
      (perDNLSVF k γ δ (constPlaneWave (N := N) k L (criticalAmp γ δ) K t)) t := by
  have hA : HasDerivAt (fun _ : ℝ ↦ criticalAmp γ δ)
      (γ * criticalAmp γ δ + δ * criticalAmp γ δ ^ 3) t := by
    have h0 : γ * criticalAmp γ δ + δ * criticalAmp γ δ ^ 3 = 0 := by
      have hbal := gain_add_loss_mul_criticalAmp_sq hγ hδ
      linear_combination criticalAmp γ δ * hbal
    rw [h0]; exact hasDerivAt_const t _
  have hΘ : HasDerivAt (fun s : ℝ ↦ criticalAmp γ δ ^ 2 * s) (criticalAmp γ δ ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (criticalAmp γ δ ^ 2)
  have hsol := planeWave_hasDerivAt_perDNLSVF (N := N) (k := k) hL K hA hΘ
  have hfun : constPlaneWave (N := N) k L (criticalAmp γ δ) K =
      planeWave L K (fun _ ↦ criticalAmp γ δ)
        (fun s ↦ 4 * k * Real.sin ((2 * L / (N : ℝ)) * ((K : ℝ) * Real.pi / L) / 2) ^ 2 * s -
          criticalAmp γ δ ^ 2 * s) := by
    ext s n
    simp only [constPlaneWave_def, planeWave_apply, planeWaveDispFreq_def]
    ring_nf
  rw [hfun]
  exact hsol

/-! ### Part 2: Explicit Bernoulli Amplitude, Phase Integral & Slant Asymptote -/

/-- Explicit squared Bernoulli amplitude `A(t)²` from the Bernoulli ODE `A' = γ A + δ A³`. -/
noncomputable def planeWaveAmpSq (γ δ A₀ t : ℝ) : ℝ :=
  γ * A₀ ^ 2 / ((γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2)

lemma planeWaveAmpSq_def (γ δ A₀ t : ℝ) :
    planeWaveAmpSq γ δ A₀ t =
      γ * A₀ ^ 2 / ((γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2) := by rfl

/-- Explicit positive Bernoulli amplitude `A(t) = √(A(t)²)` solving `A' = γ A + δ A³`. -/
noncomputable def planeWaveAmp (γ δ A₀ t : ℝ) : ℝ :=
  Real.sqrt (planeWaveAmpSq γ δ A₀ t)

lemma planeWaveAmp_def (γ δ A₀ t : ℝ) :
    planeWaveAmp γ δ A₀ t = Real.sqrt (planeWaveAmpSq γ δ A₀ t) := by rfl

/-- Explicit phase function `Θ(t)` with `Θ'(t) = A(t)²` and `Θ(0) = Θ₀`. -/
noncomputable def planeWaveTheta (γ δ A₀ Θ₀ t : ℝ) : ℝ :=
  Θ₀ - (1 / (2 * δ)) *
    Real.log ((γ + δ * A₀ ^ 2 - δ * A₀ ^ 2 * Real.exp (2 * γ * t)) / γ)

lemma planeWaveTheta_def (γ δ A₀ Θ₀ t : ℝ) :
    planeWaveTheta γ δ A₀ Θ₀ t =
      Θ₀ - (1 / (2 * δ)) *
        Real.log ((γ + δ * A₀ ^ 2 - δ * A₀ ^ 2 * Real.exp (2 * γ * t)) / γ) := by rfl

/-- Asymptotic phase shift `b = -(1 / (2 δ)) ln(A₀² / A_*²)` in the slant asymptote of `Θ(t)`. -/
noncomputable def planeWavePhaseShift (γ δ A₀ : ℝ) : ℝ :=
  -(1 / (2 * δ)) * Real.log (A₀ ^ 2 / criticalAmp γ δ ^ 2)

lemma planeWavePhaseShift_def (γ δ A₀ : ℝ) :
    planeWavePhaseShift γ δ A₀ =
      -(1 / (2 * δ)) * Real.log (A₀ ^ 2 / criticalAmp γ δ ^ 2) := by rfl

/-- Positivity of the Bernoulli denominator for all `t ≥ 0`. -/
lemma planeWaveAmpDenom_pos_of_nonneg {γ δ A₀ t : ℝ} (hγ : 0 < γ) (hδ : δ < 0)
    (ht : 0 ≤ t) :
    0 < (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2 := by
  have hexp_pos : 0 < Real.exp (-2 * γ * t) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : 0 ≤ (-δ) * A₀ ^ 2 * (1 - Real.exp (-2 * γ * t)) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg A₀)) (by linarith)
  have h2 : 0 < γ * Real.exp (-2 * γ * t) := mul_pos hγ hexp_pos
  linarith

/-- When `A₀ ≤ A_*`, the Bernoulli denominator stays strictly positive for all `t ∈ ℝ`. -/
lemma planeWaveAmpDenom_pos_of_le_criticalAmp {γ δ A₀ : ℝ} (hγ : 0 < γ) (hδ : δ < 0)
    (hA₀ : 0 < A₀) (hle : A₀ ≤ criticalAmp γ δ) (t : ℝ) :
    0 < (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2 := by
  have hsq : A₀ ^ 2 ≤ criticalAmp γ δ ^ 2 := by nlinarith [criticalAmp_nonneg γ δ]
  rw [criticalAmp_sq hγ hδ] at hsq
  have hcoeff : 0 ≤ γ + δ * A₀ ^ 2 := by
    have hmul : δ * (-γ / δ) ≤ δ * A₀ ^ 2 := mul_le_mul_of_nonpos_left hsq hδ.le
    have hsimp : δ * (-γ / δ) = -γ := by field_simp [hδ.ne]
    linarith
  have hterm1 : 0 ≤ (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) :=
    mul_nonneg hcoeff (Real.exp_pos _).le
  have hterm2 : 0 < -δ * A₀ ^ 2 := mul_pos (neg_pos.mpr hδ) (sq_pos_of_pos hA₀)
  linarith

/-- When `A₀ > A_*`, the Bernoulli denominator vanishes at a unique negative backward blow-up
time `t_min < 0`. -/
theorem planeWaveAmp_backward_blowup_time {γ δ A₀ : ℝ} (hγ : 0 < γ) (hδ : δ < 0)
    (hgt : criticalAmp γ δ < A₀) :
    let t_min := -(1 / (2 * γ)) * Real.log (δ * A₀ ^ 2 / (γ + δ * A₀ ^ 2))
    t_min < 0 ∧ (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t_min) - δ * A₀ ^ 2 = 0 := by
  intro t_min
  have hsq : criticalAmp γ δ ^ 2 < A₀ ^ 2 := by nlinarith [criticalAmp_nonneg γ δ]
  rw [criticalAmp_sq hγ hδ] at hsq
  have hden_neg : γ + δ * A₀ ^ 2 < 0 := by
    have hmul : δ * A₀ ^ 2 < δ * (-γ / δ) := mul_lt_mul_of_neg_left hsq hδ
    have hsimp : δ * (-γ / δ) = -γ := by field_simp [hδ.ne]
    linarith
  have hratio_gt_one : 1 < δ * A₀ ^ 2 / (γ + δ * A₀ ^ 2) := by
    rw [one_lt_div_of_neg hden_neg]; linarith
  have hlog_pos : 0 < Real.log (δ * A₀ ^ 2 / (γ + δ * A₀ ^ 2)) := Real.log_pos hratio_gt_one
  have hratio_pos : 0 < δ * A₀ ^ 2 / (γ + δ * A₀ ^ 2) := lt_trans zero_lt_one hratio_gt_one
  refine ⟨by dsimp only [t_min]; nlinarith [div_pos one_pos (by linarith : 0 < 2 * γ)], ?_⟩
  have hexp : Real.exp (-2 * γ * t_min) = δ * A₀ ^ 2 / (γ + δ * A₀ ^ 2) := by
    have harg : -2 * γ * t_min = Real.log (δ * A₀ ^ 2 / (γ + δ * A₀ ^ 2)) := by
      dsimp only [t_min]; field_simp [hγ.ne']
    rw [harg, Real.exp_log hratio_pos]
  rw [hexp]; field_simp [hden_neg.ne]; ring

lemma planeWaveAmpSq_pos_of_denom_pos {γ δ A₀ t : ℝ} (hγ : 0 < γ) (hA₀ : 0 < A₀)
    (hD : 0 < (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2) :
    0 < planeWaveAmpSq γ δ A₀ t := by
  rw [planeWaveAmpSq_def]
  exact div_pos (mul_pos hγ (sq_pos_of_pos hA₀)) hD

lemma planeWaveAmpSq_pos_of_nonneg {γ δ A₀ t : ℝ} (hγ : 0 < γ) (hδ : δ < 0)
    (hA₀ : 0 < A₀) (ht : 0 ≤ t) :
    0 < planeWaveAmpSq γ δ A₀ t :=
  planeWaveAmpSq_pos_of_denom_pos hγ hA₀ (planeWaveAmpDenom_pos_of_nonneg hγ hδ ht)

lemma planeWaveAmp_pos_of_nonneg {γ δ A₀ t : ℝ} (hγ : 0 < γ) (hδ : δ < 0)
    (hA₀ : 0 < A₀) (ht : 0 ≤ t) :
    0 < planeWaveAmp γ δ A₀ t := by
  rw [planeWaveAmp_def]
  exact Real.sqrt_pos.mpr (planeWaveAmpSq_pos_of_nonneg hγ hδ hA₀ ht)

lemma planeWaveAmp_sq_eq_of_denom_pos {γ δ A₀ t : ℝ} (hγ : 0 < γ) (hA₀ : 0 < A₀)
    (hD : 0 < (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2) :
    planeWaveAmp γ δ A₀ t ^ 2 = planeWaveAmpSq γ δ A₀ t := by
  rw [planeWaveAmp_def]
  exact Real.sq_sqrt (planeWaveAmpSq_pos_of_denom_pos hγ hA₀ hD).le

@[simp]
lemma planeWaveAmpSq_zero {γ : ℝ} (hγ : γ ≠ 0) (δ A₀ : ℝ) :
    planeWaveAmpSq γ δ A₀ 0 = A₀ ^ 2 := by
  rw [planeWaveAmpSq_def]
  simp only [mul_zero, Real.exp_zero, mul_one, add_sub_cancel_right]
  field_simp [hγ]

@[simp]
lemma planeWaveAmp_zero {γ : ℝ} (hγ : γ ≠ 0) (δ : ℝ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    planeWaveAmp γ δ A₀ 0 = A₀ := by
  rw [planeWaveAmp_def, planeWaveAmpSq_zero hγ, Real.sqrt_sq hA₀]

@[simp]
lemma planeWaveTheta_zero {γ : ℝ} (hγ : γ ≠ 0) (δ A₀ Θ₀ : ℝ) :
    planeWaveTheta γ δ A₀ Θ₀ 0 = Θ₀ := by
  rw [planeWaveTheta_def]; simp [hγ]

lemma planeWaveAmpSq_const_of_eq_criticalAmp {γ δ : ℝ} (hγ : 0 < γ) (hδ : δ < 0) (t : ℝ) :
    planeWaveAmpSq γ δ (criticalAmp γ δ) t = criticalAmp γ δ ^ 2 := by
  rw [planeWaveAmpSq_def, gain_add_loss_mul_criticalAmp_sq hγ hδ, zero_mul, zero_sub,
    criticalAmp_sq hγ hδ]
  field_simp [hγ.ne', hδ.ne]

lemma planeWaveAmp_const_of_eq_criticalAmp {γ δ : ℝ} (hγ : 0 < γ) (hδ : δ < 0) (t : ℝ) :
    planeWaveAmp γ δ (criticalAmp γ δ) t = criticalAmp γ δ := by
  rw [planeWaveAmp_def, planeWaveAmpSq_const_of_eq_criticalAmp hγ hδ,
    Real.sqrt_sq (criticalAmp_nonneg γ δ)]

@[simp]
lemma planeWavePhaseShift_criticalAmp {γ δ : ℝ} (hγ : 0 < γ) (hδ : δ < 0) :
    planeWavePhaseShift γ δ (criticalAmp γ δ) = 0 := by
  rw [planeWavePhaseShift_def, div_self (sq_pos_of_pos (criticalAmp_pos hγ hδ)).ne',
    Real.log_one, mul_zero]

/-- Derivative of `planeWaveAmpSq`: `(A²)′ = 2 γ A² + 2 δ (A²)²`. -/
lemma hasDerivAt_planeWaveAmpSq {γ δ A₀ t : ℝ}
    (hD : (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2 ≠ 0) :
    HasDerivAt (planeWaveAmpSq γ δ A₀)
      (2 * γ * planeWaveAmpSq γ δ A₀ t + 2 * δ * planeWaveAmpSq γ δ A₀ t ^ 2) t := by
  let D : ℝ → ℝ := fun s ↦ (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * s) - δ * A₀ ^ 2
  have hD_deriv : HasDerivAt D (-2 * γ * (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * γ * s) (-2 * γ) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * γ)
    have h3 := (h1.exp.const_mul (γ + δ * A₀ ^ 2)).sub (hasDerivAt_const t (δ * A₀ ^ 2))
    convert h3 using 1; ring
  have hquot := (hasDerivAt_const t (γ * A₀ ^ 2)).div hD_deriv hD
  have heq : planeWaveAmpSq γ δ A₀ = fun s ↦ γ * A₀ ^ 2 / D s := rfl
  rw [heq]
  convert hquot using 1
  change 2 * γ * (γ * A₀ ^ 2 / D t) + 2 * δ * (γ * A₀ ^ 2 / D t) ^ 2 = _
  dsimp only [D]
  field_simp [hD]
  ring

/-- The explicit Bernoulli amplitude `planeWaveAmp` satisfies `A' = γ A + δ A³` wherever the
denominator is positive (in particular, for all `t ≥ 0`). -/
theorem hasDerivAt_planeWaveAmp {γ δ A₀ t : ℝ} (hγ : 0 < γ) (hA₀ : 0 < A₀)
    (hD : 0 < (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2) :
    HasDerivAt (planeWaveAmp γ δ A₀)
      (γ * planeWaveAmp γ δ A₀ t + δ * planeWaveAmp γ δ A₀ t ^ 3) t := by
  have hsq_pos : 0 < planeWaveAmpSq γ δ A₀ t := planeWaveAmpSq_pos_of_denom_pos hγ hA₀ hD
  have hsqrt := (hasDerivAt_planeWaveAmpSq (γ := γ) (δ := δ) (A₀ := A₀) hD.ne').sqrt hsq_pos.ne'
  have heq : planeWaveAmp γ δ A₀ = fun s ↦ Real.sqrt (planeWaveAmpSq γ δ A₀ s) := rfl
  rw [heq]
  convert hsqrt using 1
  set s := planeWaveAmpSq γ δ A₀ t
  set a := Real.sqrt s
  have hApos : 0 < a := Real.sqrt_pos.mpr hsq_pos
  have hAsq : a ^ 2 = s := Real.sq_sqrt hsq_pos.le
  change γ * a + δ * a ^ 3 = (2 * γ * s + 2 * δ * s ^ 2) / (2 * a)
  field_simp [hApos.ne']
  rw [show a ^ 2 = s from hAsq]
  nlinarith [hAsq]

private lemma planeWaveTheta_arg_eq (γ δ A₀ t : ℝ) :
    (γ + δ * A₀ ^ 2 - δ * A₀ ^ 2 * Real.exp (2 * γ * t)) / γ =
      Real.exp (2 * γ * t) *
        (((γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2) / γ) := by
  have hexp : Real.exp (2 * γ * t) * Real.exp (-2 * γ * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    (γ + δ * A₀ ^ 2 - δ * A₀ ^ 2 * Real.exp (2 * γ * t)) / γ
        = ((γ + δ * A₀ ^ 2) * (Real.exp (2 * γ * t) * Real.exp (-2 * γ * t)) -
            δ * A₀ ^ 2 * Real.exp (2 * γ * t)) / γ := by rw [hexp, mul_one]
    _ = Real.exp (2 * γ * t) *
          (((γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2) / γ) := by ring

/-- The explicit phase `planeWaveTheta` satisfies `Θ'(t) = A(t)²` wherever the denominator is
positive. -/
theorem hasDerivAt_planeWaveTheta {γ δ A₀ Θ₀ t : ℝ} (hγ : 0 < γ) (hδ : δ < 0)
    (hA₀ : 0 < A₀) (hD : 0 < (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2) :
    HasDerivAt (planeWaveTheta γ δ A₀ Θ₀) (planeWaveAmp γ δ A₀ t ^ 2) t := by
  let E : ℝ → ℝ := fun s ↦ (γ + δ * A₀ ^ 2 - δ * A₀ ^ 2 * Real.exp (2 * γ * s)) / γ
  have hE_pos : 0 < E t := by
    dsimp only [E]; rw [planeWaveTheta_arg_eq]
    exact mul_pos (Real.exp_pos _) (div_pos hD hγ)
  have hE_deriv : HasDerivAt E (-2 * δ * A₀ ^ 2 * Real.exp (2 * γ * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * γ * s) (2 * γ) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * γ)
    have h3 := ((hasDerivAt_const t (γ + δ * A₀ ^ 2)).sub
      (h1.exp.const_mul (δ * A₀ ^ 2))).div_const γ
    convert h3 using 1; field_simp [hγ.ne']; ring
  have hΘ := (hasDerivAt_const t Θ₀).sub ((hE_deriv.log hE_pos.ne').const_mul (1 / (2 * δ)))
  have heq : planeWaveTheta γ δ A₀ Θ₀ = fun s ↦ Θ₀ - (1 / (2 * δ)) * Real.log (E s) := rfl
  rw [heq]
  convert hΘ using 1
  rw [planeWaveAmp_sq_eq_of_denom_pos hγ hA₀ hD, planeWaveAmpSq_def]
  dsimp only [E]; rw [planeWaveTheta_arg_eq]
  have hexp_ne : Real.exp (2 * γ * t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hγ.ne', hδ.ne, hD.ne', hexp_ne]; ring

/-- Integral representation `Θ(t) - Θ₀ = ∫₀ᵗ A(s)² ds` for all `t ≥ 0`. -/
theorem planeWaveTheta_sub_eq_integral {γ δ A₀ Θ₀ t : ℝ} (hγ : 0 < γ) (hδ : δ < 0)
    (hA₀ : 0 < A₀) (ht : 0 ≤ t) :
    planeWaveTheta γ δ A₀ Θ₀ t - Θ₀ = ∫ s in (0 : ℝ)..t, planeWaveAmp γ δ A₀ s ^ 2 := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (planeWaveTheta γ δ A₀ Θ₀) (planeWaveAmp γ δ A₀ s ^ 2) s := by
    intro s hs; rw [Set.uIcc_of_le ht] at hs
    exact hasDerivAt_planeWaveTheta hγ hδ hA₀ (planeWaveAmpDenom_pos_of_nonneg hγ hδ hs.1)
  have hcont : ContinuousOn (fun s ↦ planeWaveAmp γ δ A₀ s ^ 2) (Set.uIcc (0 : ℝ) t) := by
    rw [Set.uIcc_of_le ht]
    refine ContinuousOn.congr (f := planeWaveAmpSq γ δ A₀) ?_ fun s hs ↦
      planeWaveAmp_sq_eq_of_denom_pos hγ hA₀ (planeWaveAmpDenom_pos_of_nonneg hγ hδ hs.1)
    refine ContinuousOn.div continuousOn_const ?_ fun s hs ↦
      (planeWaveAmpDenom_pos_of_nonneg hγ hδ hs.1).ne'
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [planeWaveTheta_zero hγ.ne'] at hint
  exact hint.symm

private lemma planeWaveTheta_sub_linear_eq {γ δ A₀ Θ₀ t : ℝ} (hγ : 0 < γ) (hδ : δ < 0)
    (hD : 0 < (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2) :
    (planeWaveTheta γ δ A₀ Θ₀ t - Θ₀) - criticalAmp γ δ ^ 2 * t =
      -(1 / (2 * δ)) *
        Real.log (((γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2) / γ) := by
  rw [planeWaveTheta_def, planeWaveTheta_arg_eq]
  rw [Real.log_mul (Real.exp_pos _).ne' (div_pos hD hγ).ne', Real.log_exp, criticalAmp_sq hγ hδ]
  field_simp [hδ.ne]; ring

private lemma tendsto_planeWaveAmpDenom {γ δ A₀ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t ↦ (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2)
      atTop (𝓝 (-δ * A₀ ^ 2)) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * γ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
  simpa using (hexp.const_mul (γ + δ * A₀ ^ 2)).sub_const (δ * A₀ ^ 2)

/-- Limit of the squared Bernoulli amplitude: `lim_{t → ∞} A(t)² = A_*²`. -/
theorem tendsto_planeWaveAmpSq {γ δ A₀ : ℝ} (hγ : 0 < γ) (hδ : δ < 0) (hA₀ : 0 < A₀) :
    Tendsto (fun t ↦ planeWaveAmp γ δ A₀ t ^ 2) atTop (𝓝 (criticalAmp γ δ ^ 2)) := by
  have hD := tendsto_planeWaveAmpDenom (γ := γ) (δ := δ) (A₀ := A₀) hγ
  have hlim_ne : -δ * A₀ ^ 2 ≠ 0 := (mul_pos (neg_pos.mpr hδ) (sq_pos_of_pos hA₀)).ne'
  have hsq : Tendsto (planeWaveAmpSq γ δ A₀) atTop (𝓝 (criticalAmp γ δ ^ 2)) := by
    have hdiv := (tendsto_const_nhds (x := γ * A₀ ^ 2)).div hD hlim_ne
    have hval : γ * A₀ ^ 2 / (-δ * A₀ ^ 2) = criticalAmp γ δ ^ 2 := by
      rw [criticalAmp_sq hγ hδ]; field_simp [hδ.ne, hA₀.ne']
    rw [hval] at hdiv; exact hdiv
  refine hsq.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (planeWaveAmp_sq_eq_of_denom_pos hγ hA₀ (planeWaveAmpDenom_pos_of_nonneg hγ hδ ht)).symm

/-- Limit of the Bernoulli amplitude: `lim_{t → ∞} A(t) = A_*`. -/
theorem tendsto_planeWaveAmp {γ δ A₀ : ℝ} (hγ : 0 < γ) (hδ : δ < 0) (hA₀ : 0 < A₀) :
    Tendsto (planeWaveAmp γ δ A₀) atTop (𝓝 (criticalAmp γ δ)) := by
  have hsqrt := (Real.continuous_sqrt.tendsto _).comp (tendsto_planeWaveAmpSq hγ hδ hA₀)
  rw [Real.sqrt_sq (criticalAmp_nonneg γ δ)] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact Real.sqrt_sq (planeWaveAmp_pos_of_nonneg hγ hδ hA₀ ht).le

/-- Slant asymptote limit: `lim_{t → ∞} ((Θ(t) - Θ₀) - A_*² t) = b`. -/
theorem tendsto_planeWaveTheta_sub_linear {γ δ A₀ Θ₀ : ℝ} (hγ : 0 < γ) (hδ : δ < 0)
    (hA₀ : 0 < A₀) :
    Tendsto (fun t ↦ (planeWaveTheta γ δ A₀ Θ₀ t - Θ₀) - criticalAmp γ δ ^ 2 * t)
      atTop (𝓝 (planeWavePhaseShift γ δ A₀)) := by
  have hDγ := (tendsto_planeWaveAmpDenom (γ := γ) (δ := δ) (A₀ := A₀) hγ).div_const γ
  have hlim_eq : (-δ * A₀ ^ 2) / γ = A₀ ^ 2 / criticalAmp γ δ ^ 2 := by
    rw [criticalAmp_sq hγ hδ]; field_simp [hγ.ne', hδ.ne]
  rw [hlim_eq] at hDγ
  have hlim_pos : 0 < A₀ ^ 2 / criticalAmp γ δ ^ 2 :=
    div_pos (sq_pos_of_pos hA₀) (sq_pos_of_pos (criticalAmp_pos hγ hδ))
  have hlog : Tendsto
      (fun t ↦ -(1 / (2 * δ)) *
        Real.log (((γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2) / γ))
      atTop (𝓝 (planeWavePhaseShift γ δ A₀)) := by
    rw [planeWavePhaseShift_def]
    exact ((Real.continuousAt_log hlim_pos.ne').tendsto.comp hDγ).const_mul (-(1 / (2 * δ)))
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (planeWaveTheta_sub_linear_eq hγ hδ (planeWaveAmpDenom_pos_of_nonneg hγ hδ ht)).symm

/-- Asymptotic growth rate of the phase: `lim_{t → ∞} (Θ(t) - Θ₀) / t = A_*²`. -/
theorem tendsto_planeWaveTheta_div {γ δ A₀ Θ₀ : ℝ} (hγ : 0 < γ) (hδ : δ < 0)
    (hA₀ : 0 < A₀) :
    Tendsto (fun t ↦ (planeWaveTheta γ δ A₀ Θ₀ t - Θ₀) / t)
      atTop (𝓝 (criticalAmp γ δ ^ 2)) := by
  have hdiv := (tendsto_planeWaveTheta_sub_linear (Θ₀ := Θ₀) hγ hδ hA₀).div_atTop tendsto_id
  have hadd := hdiv.const_add (criticalAmp γ δ ^ 2)
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [id_eq]
  field_simp [ht.ne']; ring

/-- Divergence of the phase integral: `lim_{t → ∞} (Θ(t) - Θ₀) = +∞`. -/
theorem tendsto_planeWaveTheta_atTop {γ δ A₀ Θ₀ : ℝ} (hγ : 0 < γ) (hδ : δ < 0)
    (hA₀ : 0 < A₀) :
    Tendsto (fun t ↦ planeWaveTheta γ δ A₀ Θ₀ t - Θ₀) atTop atTop := by
  have hlin : Tendsto (fun t : ℝ ↦ criticalAmp γ δ ^ 2 * t) atTop atTop :=
    Tendsto.const_mul_atTop (sq_pos_of_pos (criticalAmp_pos hγ hδ)) tendsto_id
  exact (hlin.atTop_add (tendsto_planeWaveTheta_sub_linear (Θ₀ := Θ₀) hγ hδ hA₀)).congr
    fun t ↦ by ring

/-- Exact sign characterization of the asymptotic phase shift `b`: `b > 0 ↔ A_*² < A₀²`. -/
theorem planeWavePhaseShift_pos_iff {γ δ A₀ : ℝ} (hγ : 0 < γ) (hδ : δ < 0) (hA₀ : 0 < A₀) :
    0 < planeWavePhaseShift γ δ A₀ ↔ criticalAmp γ δ ^ 2 < A₀ ^ 2 := by
  rw [planeWavePhaseShift_def]
  have hcoef : 0 < -(1 / (2 * δ)) := by
    have : 1 / (2 * δ) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
    linarith
  have hAstar_sq : 0 < criticalAmp γ δ ^ 2 := sq_pos_of_pos (criticalAmp_pos hγ hδ)
  rw [mul_pos_iff_of_pos_left hcoef, Real.log_pos_iff (div_pos (sq_pos_of_pos hA₀) hAstar_sq).le,
    one_lt_div hAstar_sq]

/-- Counterexample to the unqualified inline claim `b > 0` in Eq. (3.25) (`pwfor12`, line 395):
for `γ = 1`, `δ = -1`, and `A₀ = 1 / 2 < A_* = 1`, the phase shift `b` is strictly negative. -/
theorem eq_3_25_b_pos_counterexample :
    planeWavePhaseShift 1 (-1) (1 / 2) < 0 := by
  rw [planeWavePhaseShift_def, criticalAmp_sq (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (-1 : ℝ) < 0)]
  have hlog : Real.log ((1 / 2 : ℝ) ^ 2 / (-1 / -1)) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  nlinarith

/-! ### Part 3: Convergence to `𝒞_*`, `ω`-Limit Set, Power Limit & Uniqueness Remark -/

/-- The explicit Bernoulli plane wave solution `w(t)` with initial amplitude `A₀` and initial
phase `Θ₀`. -/
noncomputable def bernoulliPlaneWave {N : ℕ} (k γ δ L : ℝ) (K : ℕ) (A₀ Θ₀ : ℝ) (t : ℝ) :
    PerSpace N :=
  planeWave L K (planeWaveAmp γ δ A₀)
    (fun s ↦
      4 * k * Real.sin ((2 * L / (N : ℝ)) * ((K : ℝ) * Real.pi / L) / 2) ^ 2 * s -
        planeWaveTheta γ δ A₀ Θ₀ s) t

lemma bernoulliPlaneWave_def {N : ℕ} (k γ δ L : ℝ) (K : ℕ) (A₀ Θ₀ : ℝ) (t : ℝ) :
    bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t =
      planeWave L K (planeWaveAmp γ δ A₀)
        (fun s ↦
          4 * k * Real.sin ((2 * L / (N : ℝ)) * ((K : ℝ) * Real.pi / L) / 2) ^ 2 * s -
            planeWaveTheta γ δ A₀ Θ₀ s) t := by rfl

@[simp]
lemma bernoulliPlaneWave_apply {N : ℕ} (k γ δ L : ℝ) (K : ℕ) (A₀ Θ₀ : ℝ)
    (t : ℝ) (n : ZMod N) :
    bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t n =
      (planeWaveAmp γ δ A₀ t : ℂ) *
        Complex.exp (Complex.I * (((K : ℝ) * Real.pi / L * latticeCoord L n -
          (4 * k * Real.sin ((2 * L / (N : ℝ)) * ((K : ℝ) * Real.pi / L) / 2) ^ 2 * t -
            planeWaveTheta γ δ A₀ Θ₀ t) : ℝ) : ℂ)) := by
  rw [bernoulliPlaneWave_def, planeWave_apply]

/-- Positivity of the Bernoulli denominator on `(t_min, ∞)` when `A₀ > A_*`. -/
lemma planeWaveAmpDenom_pos_of_gt_tMin {γ δ A₀ t : ℝ} (hγ : 0 < γ) (hδ : δ < 0)
    (hgt : criticalAmp γ δ < A₀)
    (ht : -(1 / (2 * γ)) * Real.log (δ * A₀ ^ 2 / (γ + δ * A₀ ^ 2)) < t) :
    0 < (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2 := by
  let t_min := -(1 / (2 * γ)) * Real.log (δ * A₀ ^ 2 / (γ + δ * A₀ ^ 2))
  have hsq : criticalAmp γ δ ^ 2 < A₀ ^ 2 := by nlinarith [criticalAmp_nonneg γ δ]
  rw [criticalAmp_sq hγ hδ] at hsq
  have hden_neg : γ + δ * A₀ ^ 2 < 0 := by
    have hmul : δ * A₀ ^ 2 < δ * (-γ / δ) := mul_lt_mul_of_neg_left hsq hδ
    have hsimp : δ * (-γ / δ) = -γ := by field_simp [hδ.ne]
    linarith
  have hlt_exp : Real.exp (-2 * γ * t) < Real.exp (-2 * γ * t_min) :=
    Real.exp_lt_exp.mpr (by dsimp only [t_min] at ht ⊢; nlinarith)
  have hmul : (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t_min) <
      (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) :=
    mul_lt_mul_of_neg_left hlt_exp hden_neg
  have hzero := (planeWaveAmp_backward_blowup_time hγ hδ hgt).2
  dsimp only [t_min] at hmul hzero
  linarith

/-- Backward finite-time blow-up of the Bernoulli plane wave norm when `A₀ > A_*`:
as `t → t_min⁺`, `‖bernoulliPlaneWave ... t‖ → +∞`. -/
theorem tendsto_norm_bernoulliPlaneWave_at_tMin {N : ℕ} [NeZero N] {k γ δ L A₀ Θ₀ : ℝ}
    (hγ : 0 < γ) (hδ : δ < 0) (hgt : criticalAmp γ δ < A₀) (K : ℕ) :
    let t_min := -(1 / (2 * γ)) * Real.log (δ * A₀ ^ 2 / (γ + δ * A₀ ^ 2))
    Tendsto (fun t ↦ ‖bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t‖)
      (𝓝[>] t_min) atTop := by
  intro t_min
  have hA₀ : 0 < A₀ := lt_trans (criticalAmp_pos hγ hδ) hgt
  let D : ℝ → ℝ := fun t ↦ (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2
  have hD_cont : Continuous D := by fun_prop
  have hD_zero : D t_min = 0 := (planeWaveAmp_backward_blowup_time hγ hδ hgt).2
  have hD_tend : Tendsto D (𝓝[>] t_min) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [hD_zero] using
        (hD_cont.continuousWithinAt (s := Set.Ioi t_min) (x := t_min)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact planeWaveAmpDenom_pos_of_gt_tMin hγ hδ hgt ht
  have hsq_tend : Tendsto (planeWaveAmpSq γ δ A₀) (𝓝[>] t_min) atTop := by
    have hnum : 0 < γ * A₀ ^ 2 := mul_pos hγ (sq_pos_of_pos hA₀)
    have hsq_eq : planeWaveAmpSq γ δ A₀ = fun t ↦ (γ * A₀ ^ 2) * (D t)⁻¹ := by
      ext t; simp [planeWaveAmpSq_def, D, div_eq_mul_inv]
    rw [hsq_eq]
    exact Tendsto.const_mul_atTop hnum (tendsto_inv_nhdsGT_zero.comp hD_tend)
  have hamp_tend : Tendsto (planeWaveAmp γ δ A₀) (𝓝[>] t_min) atTop := by
    have hamp_eq : planeWaveAmp γ δ A₀ = fun t ↦ Real.sqrt (planeWaveAmpSq γ δ A₀ t) := by
      ext t; exact planeWaveAmp_def γ δ A₀ t
    rw [hamp_eq]
    exact Real.tendsto_sqrt_atTop.comp hsq_tend
  have hnorm_eq : ∀ t : ℝ,
      ‖bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t‖ =
        Real.sqrt (N : ℝ) * planeWaveAmp γ δ A₀ t := by
    intro t
    have hamp_nn : 0 ≤ planeWaveAmp γ δ A₀ t := Real.sqrt_nonneg _
    rw [EuclideanSpace.norm_eq]
    have hcoord : ∀ n : ZMod N,
        ‖bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t n‖ ^ 2 =
          planeWaveAmp γ δ A₀ t ^ 2 := by
      intro n
      rw [bernoulliPlaneWave_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hamp_nn,
        mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hamp_nn]
  simpa [hnorm_eq] using
    Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))) hamp_tend

/-- The explicit Bernoulli plane wave `w(t)` solves the periodic DNLS equation at any `t : ℝ`
where the Bernoulli denominator `(γ + δ A₀²) exp(-2 γ t) - δ A₀²` is positive. -/
theorem bernoulliPlaneWave_hasDerivAt_perDNLSVF_of_denom_pos {N : ℕ} [NeZero N]
    {k γ δ L A₀ Θ₀ t : ℝ} (hL : L ≠ 0) (hγ : 0 < γ) (hδ : δ < 0) (hA₀ : 0 < A₀)
    (hD : 0 < (γ + δ * A₀ ^ 2) * Real.exp (-2 * γ * t) - δ * A₀ ^ 2) (K : ℕ) :
    HasDerivAt (bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀)
      (perDNLSVF k γ δ (bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t)) t :=
  planeWave_hasDerivAt_perDNLSVF (N := N) (k := k) hL K
    (hasDerivAt_planeWaveAmp hγ hA₀ hD) (hasDerivAt_planeWaveTheta hγ hδ hA₀ hD)

/-- When `0 < A₀ ≤ A_*`, the explicit Bernoulli plane wave `w(t)` solves the periodic DNLS
equation globally for all `t : ℝ`. -/
theorem bernoulliPlaneWave_hasDerivAt_perDNLSVF_of_le_criticalAmp {N : ℕ} [NeZero N]
    {k γ δ L A₀ Θ₀ : ℝ} (hL : L ≠ 0) (hγ : 0 < γ) (hδ : δ < 0) (hA₀ : 0 < A₀)
    (hle : A₀ ≤ criticalAmp γ δ) (K : ℕ) (t : ℝ) :
    HasDerivAt (bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀)
      (perDNLSVF k γ δ (bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t)) t :=
  bernoulliPlaneWave_hasDerivAt_perDNLSVF_of_denom_pos hL hγ hδ hA₀
    (planeWaveAmpDenom_pos_of_le_criticalAmp hγ hδ hA₀ hle t) K

/-- When `A₀ > A_*`, the explicit Bernoulli plane wave `w(t)` solves the periodic DNLS equation
on the maximal open interval `(t_min, ∞)` past the backward blow-up time `t_min < 0`. -/
theorem bernoulliPlaneWave_hasDerivAt_perDNLSVF_of_gt_tMin {N : ℕ} [NeZero N]
    {k γ δ L A₀ Θ₀ t : ℝ} (hL : L ≠ 0) (hγ : 0 < γ) (hδ : δ < 0)
    (hgt : criticalAmp γ δ < A₀)
    (ht : -(1 / (2 * γ)) * Real.log (δ * A₀ ^ 2 / (γ + δ * A₀ ^ 2)) < t) (K : ℕ) :
    HasDerivAt (bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀)
      (perDNLSVF k γ δ (bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t)) t :=
  bernoulliPlaneWave_hasDerivAt_perDNLSVF_of_denom_pos hL hγ hδ
    (lt_trans (criticalAmp_pos hγ hδ) hgt) (planeWaveAmpDenom_pos_of_gt_tMin hγ hδ hgt ht) K

/-- The explicit Bernoulli plane wave `w(t)` solves the periodic DNLS equation for all `t ≥ 0`. -/
theorem bernoulliPlaneWave_hasDerivAt_perDNLSVF {N : ℕ} [NeZero N] {k γ δ L A₀ Θ₀ t : ℝ}
    (hL : L ≠ 0) (hγ : 0 < γ) (hδ : δ < 0) (hA₀ : 0 < A₀) (ht : 0 ≤ t) (K : ℕ) :
    HasDerivAt (bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀)
      (perDNLSVF k γ δ (bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t)) t :=
  bernoulliPlaneWave_hasDerivAt_perDNLSVF_of_denom_pos hL hγ hδ hA₀
    (planeWaveAmpDenom_pos_of_nonneg (A₀ := A₀) hγ hδ ht) K

/-- The periodic DNLS semiflow `perDNLSFlow` started from the Bernoulli plane-wave initial
datum `w(0)` coincides with `bernoulliPlaneWave` for all `t ≥ 0`. -/
theorem perDNLSFlow_bernoulliPlaneWave {N : ℕ} [NeZero N] {k γ δ L A₀ Θ₀ : ℝ}
    (hL : L ≠ 0) (hγ : 0 < γ) (hδ : δ < 0) (hA₀ : 0 < A₀) (K : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    perDNLSFlow (N := N) k γ δ hγ hδ t (bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ 0) =
      bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t := by
  have huniq := perDNLSFlow_unique k γ δ hγ hδ
    (u₀ := bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ 0)
    (u := bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀) rfl
    (fun s hs ↦ (bernoulliPlaneWave_hasDerivAt_perDNLSVF hL hγ hδ hA₀ hs K).hasDerivWithinAt)
  exact (huniq ht).symm

/-- Asymptotic norm convergence of the Bernoulli plane wave `w(t)` to the phase-shifted
constant-amplitude plane wave `exp(i (Θ₀ + b)) • w_∞(t)`. -/
theorem tendsto_norm_bernoulliPlaneWave_sub {N : ℕ} [NeZero N] {k γ δ L A₀ Θ₀ : ℝ}
    (hγ : 0 < γ) (hδ : δ < 0) (hA₀ : 0 < A₀) (K : ℕ) :
    let φ₀ := Θ₀ + planeWavePhaseShift γ δ A₀
    Tendsto
      (fun t ↦ ‖bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t -
        Complex.exp (Complex.I * (φ₀ : ℂ)) •
          constPlaneWave (N := N) k L (criticalAmp γ δ) K t‖)
      atTop (𝓝 0) := by
  intro φ₀
  let ε : ℝ → ℝ := fun t ↦
    ((planeWaveTheta γ δ A₀ Θ₀ t - Θ₀) - criticalAmp γ δ ^ 2 * t) -
      planeWavePhaseShift γ δ A₀
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_planeWaveTheta_sub_linear (Θ₀ := Θ₀) hγ hδ hA₀).sub_const
      (planeWavePhaseShift γ δ A₀)
  have hscalar : Tendsto
      (fun t ↦ ‖(planeWaveAmp γ δ A₀ t : ℂ) * Complex.exp (Complex.I * (ε t : ℂ)) -
        (criticalAmp γ δ : ℂ)‖) atTop (𝓝 0) := by
    have hAc := (Complex.continuous_ofReal.tendsto _).comp (tendsto_planeWaveAmp hγ hδ hA₀)
    have hexp : Tendsto (fun t ↦ Complex.exp (Complex.I * (ε t : ℂ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t ↦ Complex.I * (ε t : ℂ)) atTop (𝓝 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto _).comp hε).const_mul Complex.I
      simpa [Function.comp_def, Complex.exp_zero] using (Complex.continuous_exp.tendsto _).comp h1
    have hmul := (hAc.mul hexp).sub_const (criticalAmp γ δ : ℂ)
    rw [mul_one, sub_self] at hmul
    simpa using hmul.norm
  have hnorm_eq : ∀ t : ℝ,
      ‖bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t -
        Complex.exp (Complex.I * (φ₀ : ℂ)) •
          constPlaneWave (N := N) k L (criticalAmp γ δ) K t‖ =
        Real.sqrt (N : ℝ) *
          ‖(planeWaveAmp γ δ A₀ t : ℂ) * Complex.exp (Complex.I * (ε t : ℂ)) -
            (criticalAmp γ δ : ℂ)‖ := by
    intro t
    set ω := planeWaveDispFreq k (2 * L / (N : ℝ)) ((K : ℝ) * Real.pi / L) (criticalAmp γ δ)
    have hcoord : ∀ n : ZMod N,
        ‖(bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t -
          Complex.exp (Complex.I * (φ₀ : ℂ)) •
            constPlaneWave (N := N) k L (criticalAmp γ δ) K t) n‖ =
          ‖(planeWaveAmp γ δ A₀ t : ℂ) * Complex.exp (Complex.I * (ε t : ℂ)) -
            (criticalAmp γ δ : ℂ)‖ := by
      intro n
      set ψn := (K : ℝ) * Real.pi / L * latticeCoord L n - ω * t
      have harg : (K : ℝ) * Real.pi / L * latticeCoord L n -
          (4 * k * Real.sin ((2 * L / (N : ℝ)) * ((K : ℝ) * Real.pi / L) / 2) ^ 2 * t -
            planeWaveTheta γ δ A₀ Θ₀ t) = ε t + φ₀ + ψn := by
        simp only [ε, φ₀, ψn, ω, planeWaveDispFreq_def]; ring
      have hdiff :
          (bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t -
            Complex.exp (Complex.I * (φ₀ : ℂ)) •
              constPlaneWave (N := N) k L (criticalAmp γ δ) K t) n =
            ((planeWaveAmp γ δ A₀ t : ℂ) * Complex.exp (Complex.I * (ε t : ℂ)) -
              (criticalAmp γ δ : ℂ)) *
              (Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.exp (Complex.I * (ψn : ℂ))) := by
        change bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t n -
          Complex.exp (Complex.I * (φ₀ : ℂ)) *
            constPlaneWave (N := N) k L (criticalAmp γ δ) K t n = _
        rw [bernoulliPlaneWave_apply, constPlaneWave_def, planeWave_apply, harg]
        have hexp3 : Complex.I * ((ε t + φ₀ + ψn : ℝ) : ℂ) =
            Complex.I * (ε t : ℂ) + Complex.I * (φ₀ : ℂ) + Complex.I * (ψn : ℂ) := by
          push_cast; ring
        rw [hexp3, Complex.exp_add, Complex.exp_add]; ring
      rw [hdiff, norm_mul, norm_mul, mul_comm Complex.I (φ₀ : ℂ),
        Complex.norm_exp_ofReal_mul_I, mul_comm Complex.I (ψn : ℂ),
        Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
    rw [EuclideanSpace.norm_eq]
    simp_rw [hcoord]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hnorm_eq]
  simpa using hscalar.const_mul (Real.sqrt (N : ℝ))

private lemma continuous_constPlaneWave {N : ℕ} [NeZero N] (k L Astar : ℝ) (K : ℕ) :
    Continuous (constPlaneWave (N := N) k L Astar K) := by
  let e : PerSpace N ≃L[ℝ] (ZMod N → ℂ) :=
    (WithLp.linearEquiv 2 ℝ (ZMod N → ℂ)).toContinuousLinearEquiv
  have hpi : Continuous (fun t ↦ e (constPlaneWave (N := N) k L Astar K t)) := by
    refine continuous_pi fun n ↦ ?_
    have heq : (fun t ↦ e (constPlaneWave (N := N) k L Astar K t) n) =
        fun t ↦ (Astar : ℂ) * Complex.exp
          (Complex.I * (((K : ℝ) * Real.pi / L * latticeCoord L n -
            planeWaveDispFreq k (2 * L / (N : ℝ)) ((K : ℝ) * Real.pi / L) Astar * t : ℝ) : ℂ)) := by
      ext t
      change constPlaneWave (N := N) k L Astar K t n = _
      rw [constPlaneWave_def, planeWave_apply]
    rw [heq]; fun_prop
  simpa [Function.comp_def] using e.symm.continuous.comp hpi

private lemma constPlaneWave_periodic {N : ℕ} (k L Astar : ℝ) (K : ℕ) (t : ℝ) (m : ℤ)
    (hω : planeWaveDispFreq k (2 * L / (N : ℝ)) ((K : ℝ) * Real.pi / L) Astar ≠ 0) :
    let ω := planeWaveDispFreq k (2 * L / (N : ℝ)) ((K : ℝ) * Real.pi / L) Astar
    constPlaneWave (N := N) k L Astar K (t + (m : ℝ) * (2 * Real.pi / |ω|)) =
      constPlaneWave (N := N) k L Astar K t := by
  intro ω
  have hω' : ω ≠ 0 := hω
  ext n
  simp only [constPlaneWave_def, planeWave_apply]
  congr 1
  rcases lt_or_gt_of_ne hω' with hneg | hpos
  · have hreal : ω * (t + (m : ℝ) * (2 * Real.pi / |ω|)) = ω * t - (m : ℝ) * (2 * Real.pi) := by
      rw [abs_of_neg hneg]; field_simp [hω']; ring
    have harg : Complex.I * (((K : ℝ) * Real.pi / L * latticeCoord L n -
          ω * (t + (m : ℝ) * (2 * Real.pi / |ω|)) : ℝ) : ℂ) =
        Complex.I * (((K : ℝ) * Real.pi / L * latticeCoord L n - ω * t : ℝ) : ℂ) +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hreal]; push_cast; ring
    rw [harg, cexp_add_int_mul_two_pi_I]
  · have hreal : ω * (t + (m : ℝ) * (2 * Real.pi / |ω|)) = ω * t + (m : ℝ) * (2 * Real.pi) := by
      rw [abs_of_pos hpos]; field_simp [hω']
    have harg : Complex.I * (((K : ℝ) * Real.pi / L * latticeCoord L n -
          ω * (t + (m : ℝ) * (2 * Real.pi / |ω|)) : ℝ) : ℂ) =
        Complex.I * (((K : ℝ) * Real.pi / L * latticeCoord L n - ω * t : ℝ) : ℂ) +
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hreal]; push_cast; ring
    rw [harg, cexp_add_int_mul_two_pi_I]

private lemma constPlaneWave_smul_cexp {N : ℕ} (k L Astar : ℝ) (K : ℕ) (φ₀ t : ℝ)
    (hω : planeWaveDispFreq k (2 * L / (N : ℝ)) ((K : ℝ) * Real.pi / L) Astar ≠ 0) :
    let ω := planeWaveDispFreq k (2 * L / (N : ℝ)) ((K : ℝ) * Real.pi / L) Astar
    Complex.exp (Complex.I * (φ₀ : ℂ)) • constPlaneWave (N := N) k L Astar K t =
      constPlaneWave (N := N) k L Astar K (t - φ₀ / ω) := by
  intro ω
  have hω' : ω ≠ 0 := hω
  ext n
  change Complex.exp (Complex.I * (φ₀ : ℂ)) * constPlaneWave (N := N) k L Astar K t n =
    constPlaneWave (N := N) k L Astar K (t - φ₀ / ω) n
  simp only [constPlaneWave_def, planeWave_apply]
  have hreal : ω * (t - φ₀ / ω) = ω * t - φ₀ := by field_simp [hω']
  have harg :
      Complex.I * (((K : ℝ) * Real.pi / L * latticeCoord L n - ω * (t - φ₀ / ω) : ℝ) : ℂ) =
        Complex.I * (φ₀ : ℂ) +
          Complex.I * (((K : ℝ) * Real.pi / L * latticeCoord L n - ω * t : ℝ) : ℂ) := by
    rw [hreal]; push_cast; ring
  rw [harg, Complex.exp_add]; ring

private lemma mapClusterPt_of_tendsto_dist_zero_closed_range
    {E : Type*} [SeminormedAddCommGroup E] {f v : ℝ → E} {y : E}
    (hdist : Tendsto (fun t ↦ ‖f t - v t‖) atTop (𝓝 0))
    (hclosed : IsClosed (Set.range v))
    (hclust : MapClusterPt y atTop f) :
    y ∈ Set.range v := by
  by_contra hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl y hy
  have hev : ∀ᶠ t in atTop, ‖f t - v t‖ < ε / 2 :=
    hdist.eventually (Iio_mem_nhds (half_pos hε))
  have hfreq : ∃ᶠ t in atTop, f t ∈ Metric.ball y (ε / 2) :=
    (mapClusterPt_iff_frequently.mp hclust) (Metric.ball y (ε / 2))
      (Metric.ball_mem_nhds y (half_pos hε))
  obtain ⟨t, hft, hdt⟩ := (hfreq.and_eventually hev).exists
  have hvy : dist (v t) y < ε := by
    calc
      dist (v t) y ≤ dist (v t) (f t) + dist (f t) y := dist_triangle _ _ _
      _ = ‖f t - v t‖ + dist (f t) y := by rw [dist_comm, dist_eq_norm]
      _ < ε / 2 + ε / 2 := add_lt_add hdt (Metric.mem_ball.mp hft)
      _ = ε := add_halves ε
  exact hball (Metric.mem_ball.mpr hvy) ⟨t, rfl⟩

/-- Exact characterization of the `ω`-limit set of the Bernoulli plane wave under the periodic
DNLS semiflow `perDNLSFlow` for any dispersion frequency `ω̃ ∈ ℝ`: it equals the phase-shifted
limiting orbit `exp(i (Θ₀ + b)) • 𝒞_*`. -/
theorem omegaLimit_bernoulliPlaneWave_eq_rotated_orbit {N : ℕ} [NeZero N]
    {k γ δ L A₀ Θ₀ : ℝ} (hL : L ≠ 0) (hγ : 0 < γ) (hδ : δ < 0) (hA₀ : 0 < A₀) (K : ℕ) :
    let φ₀ := Θ₀ + planeWavePhaseShift γ δ A₀
    omegaLimit atTop (perDNLSFlow (N := N) k γ δ hγ hδ)
        {bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ 0} =
      (fun u ↦ Complex.exp (Complex.I * (φ₀ : ℂ)) • u) ''
        planeWaveOrbit k L (criticalAmp γ δ) K := by
  intro φ₀
  let φ := perDNLSFlow (N := N) k γ δ hγ hδ
  let w := bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀
  have hφ : ∀ t ≥ 0, φ t (w 0) = w t := fun _ ht ↦
    perDNLSFlow_bernoulliPlaneWave hL hγ hδ hA₀ K ht
  let v : ℝ → PerSpace N := fun t ↦
    Complex.exp (Complex.I * (φ₀ : ℂ)) • constPlaneWave (N := N) k L (criticalAmp γ δ) K t
  have hrange : Set.range v =
      (fun u ↦ Complex.exp (Complex.I * (φ₀ : ℂ)) • u) ''
        planeWaveOrbit k L (criticalAmp γ δ) K := by
    ext u
    simp only [Set.mem_range, Set.mem_image, mem_planeWaveOrbit_iff, v]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
  rw [← hrange]
  have hdist : Tendsto (fun t ↦ ‖φ t (w 0) - v t‖) atTop (𝓝 0) := by
    refine (tendsto_norm_bernoulliPlaneWave_sub (N := N) (k := k) (L := L) (Θ₀ := Θ₀)
      hγ hδ hA₀ K).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hφ t ht]
  let ω := planeWaveDispFreq k (2 * L / (N : ℝ)) ((K : ℝ) * Real.pi / L) (criticalAmp γ δ)
  have hv_cont : Continuous v :=
    (continuous_constPlaneWave k L (criticalAmp γ δ) K).const_smul
      (Complex.exp (Complex.I * (φ₀ : ℂ)))
  by_cases hω : ω = 0
  · have hv_const : ∀ t : ℝ, v t = v 0 := by
      intro t; dsimp only [v]; congr 1; ext n
      simp only [constPlaneWave_def, planeWave_apply]
      change _ * Complex.exp (Complex.I * (((K : ℝ) * Real.pi / L * latticeCoord L n -
        ω * t : ℝ) : ℂ)) = _
      rw [hω]; simp
    have hclosed : IsClosed (Set.range v) := by
      have : Set.range v = {v 0} := by
        ext u; simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ hv_const t, fun h ↦ ⟨0, h.symm⟩⟩
      rw [this]; exact isClosed_singleton
    have htend : Tendsto (fun t ↦ φ t (w 0)) atTop (𝓝 (v 0)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact hdist.congr fun t ↦ by rw [hv_const t]
    ext y
    rw [mem_omegaLimit_singleton_iff_mapClusterPt]
    refine ⟨mapClusterPt_of_tendsto_dist_zero_closed_range hdist hclosed, ?_⟩
    rintro ⟨t, rfl⟩
    rw [hv_const t, mapClusterPt_iff_frequently]
    exact fun U hU ↦ (htend.eventually hU).frequently
  · let T := 2 * Real.pi / |ω|
    have hT : 0 < T := div_pos Real.two_pi_pos (abs_pos.mpr hω)
    have hv_per : ∀ t : ℝ, ∀ m : ℤ, v (t + (m : ℝ) * T) = v t := fun t m ↦ by
      dsimp only [v, T]; rw [constPlaneWave_periodic k L (criticalAmp γ δ) K t m hω]
    have hrange_eq : Set.range v = v '' Set.Icc 0 T := by
      ext u; constructor
      · rintro ⟨t, rfl⟩
        let m : ℤ := ⌊t / T⌋
        refine ⟨t - (m : ℝ) * T, ⟨?_, ?_⟩, ?_⟩
        · have := (le_div_iff₀ hT).mp (Int.floor_le (t / T)); linarith
        · have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); linarith
        · conv_rhs => rw [show t = (t - (m : ℝ) * T) + (m : ℝ) * T by ring]
          exact (hv_per (t - (m : ℝ) * T) m).symm
      · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
    have hclosed : IsClosed (Set.range v) := by
      rw [hrange_eq]; exact (isCompact_Icc.image hv_cont).isClosed
    ext y
    rw [mem_omegaLimit_singleton_iff_mapClusterPt]
    refine ⟨mapClusterPt_of_tendsto_dist_zero_closed_range hdist hclosed, ?_⟩
    rintro ⟨t₀, rfl⟩
    let seq : ℕ → ℝ := fun m ↦ t₀ + (m : ℝ) * T
    have hseq_top : Tendsto seq atTop atTop :=
      tendsto_atTop_add_const_left _ t₀
        (Tendsto.atTop_mul_const hT tendsto_natCast_atTop_atTop)
    have hseq_lim : Tendsto (fun m ↦ φ (seq m) (w 0)) atTop (𝓝 (v t₀)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine (hdist.comp hseq_top).congr fun m ↦ ?_
      have hvm : v (seq m) = v t₀ := by simpa [seq] using hv_per t₀ (m : ℤ)
      simp [hvm]
    rw [mapClusterPt_iff_frequently]
    intro U hU
    rw [Filter.frequently_atTop]
    intro M
    obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (hseq_top.eventually_ge_atTop M)
    obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp (hseq_lim.eventually hU)
    exact ⟨seq (max m₁ m₂), hm₁ _ (le_max_left _ _), hm₂ _ (le_max_right _ _)⟩

/-- Theorem 3.1, Part 2 (non-degenerate periodic orbit case `ω̃ ≠ 0`): for every initial amplitude
`A₀ > 0` and phase `Θ₀ : ℝ`, the `ω`-limit set of the Bernoulli plane wave under `perDNLSFlow`
equals the exact limiting periodic orbit `𝒞_*` without phase adjustment. -/
theorem theorem_3_1_part2_omegaLimit_eq_orbit {N : ℕ} [NeZero N]
    {k γ δ L A₀ Θ₀ : ℝ} (hL : L ≠ 0) (hγ : 0 < γ) (hδ : δ < 0) (hA₀ : 0 < A₀) (K : ℕ)
    (hω : planeWaveDispFreq k (2 * L / (N : ℝ)) ((K : ℝ) * Real.pi / L) (criticalAmp γ δ) ≠ 0) :
    omegaLimit atTop (perDNLSFlow (N := N) k γ δ hγ hδ)
        {bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ 0} =
      planeWaveOrbit k L (criticalAmp γ δ) K := by
  rw [omegaLimit_bernoulliPlaneWave_eq_rotated_orbit hL hγ hδ hA₀ K]
  let φ₀ := Θ₀ + planeWavePhaseShift γ δ A₀
  let ω := planeWaveDispFreq k (2 * L / (N : ℝ)) ((K : ℝ) * Real.pi / L) (criticalAmp γ δ)
  ext u
  simp only [Set.mem_image, mem_planeWaveOrbit_iff]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t - φ₀ / ω, (constPlaneWave_smul_cexp k L (criticalAmp γ δ) K φ₀ t hω).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨constPlaneWave (N := N) k L (criticalAmp γ δ) K (t + φ₀ / ω), ⟨t + φ₀ / ω, rfl⟩, ?_⟩
    rw [constPlaneWave_smul_cexp k L (criticalAmp γ δ) K φ₀ (t + φ₀ / ω) hω]
    congr 1
    change t + φ₀ / ω - φ₀ / ω = t
    ring

/-- Theorem 3.1, Part 2 (phase-aligned case `Θ₀ + b ∈ 2 π ℤ`, valid for all `ω̃ ∈ ℝ` including
`ω̃ = 0`, matching the choice `Θ₀ = -b` in the proof of Theorem 3.1): the `ω`-limit set of the
Bernoulli plane wave under `perDNLSFlow` equals the limiting orbit `𝒞_*`. -/
theorem theorem_3_1_part2_omegaLimit_eq_orbit_of_phase_aligned {N : ℕ} [NeZero N]
    {k γ δ L A₀ Θ₀ : ℝ} (hL : L ≠ 0) (hγ : 0 < γ) (hδ : δ < 0) (hA₀ : 0 < A₀) (K : ℕ)
    (halign : ∃ m : ℤ, Θ₀ + planeWavePhaseShift γ δ A₀ = (m : ℝ) * (2 * Real.pi)) :
    omegaLimit atTop (perDNLSFlow (N := N) k γ δ hγ hδ)
        {bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ 0} =
      planeWaveOrbit k L (criticalAmp γ δ) K := by
  rw [omegaLimit_bernoulliPlaneWave_eq_rotated_orbit hL hγ hδ hA₀ K]
  obtain ⟨m, hm⟩ := halign
  have hexp : Complex.exp (Complex.I * ((Θ₀ : ℂ) + (planeWavePhaseShift γ δ A₀ : ℂ))) = 1 := by
    rw [← Complex.ofReal_add, hm]
    have hmul : Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  simp [hexp]

/-- Counterexample in the degenerate zero-frequency case `ω̃ = 0`, `Θ₀ = 0`: whenever the
asymptotic phase shift `b` is not an integer multiple of `2 π`, the `ω`-limit set of the
Bernoulli plane wave under `perDNLSFlow` is strictly distinct from the unrotated orbit `𝒞_*`. -/
theorem theorem_3_1_part2_zero_freq_phase_counterexample {N : ℕ} [NeZero N]
    {k γ δ L A₀ : ℝ} (hL : L ≠ 0) (hγ : 0 < γ) (hδ : δ < 0) (hA₀ : 0 < A₀) (K : ℕ)
    (hω : planeWaveDispFreq k (2 * L / (N : ℝ)) ((K : ℝ) * Real.pi / L) (criticalAmp γ δ) = 0)
    (hb : ∀ m : ℤ, planeWavePhaseShift γ δ A₀ ≠ (m : ℝ) * (2 * Real.pi)) :
    omegaLimit atTop (perDNLSFlow (N := N) k γ δ hγ hδ)
        {bernoulliPlaneWave (N := N) k γ δ L K A₀ 0 0} ≠
      planeWaveOrbit k L (criticalAmp γ δ) K := by
  rw [omegaLimit_bernoulliPlaneWave_eq_rotated_orbit hL hγ hδ hA₀ K]
  intro heq
  have hmem :
      Complex.exp (Complex.I * ((0 + planeWavePhaseShift γ δ A₀ : ℝ) : ℂ)) •
        constPlaneWave (N := N) k L (criticalAmp γ δ) K 0 ∈
        planeWaveOrbit k L (criticalAmp γ δ) K := by
    rw [← heq]
    exact ⟨constPlaneWave (N := N) k L (criticalAmp γ δ) K 0,
      (mem_planeWaveOrbit_iff ..).mpr ⟨0, rfl⟩, rfl⟩
  rcases (mem_planeWaveOrbit_iff ..).mp hmem with ⟨t, ht⟩
  have h0 := congrArg (fun u : PerSpace N ↦ u 0) ht
  change constPlaneWave (N := N) k L (criticalAmp γ δ) K t 0 =
    Complex.exp (Complex.I * ((0 + planeWavePhaseShift γ δ A₀ : ℝ) : ℂ)) *
      constPlaneWave (N := N) k L (criticalAmp γ δ) K 0 0 at h0
  simp only [constPlaneWave_def, planeWave_apply, hω, zero_mul, sub_zero, zero_add] at h0
  set z := (criticalAmp γ δ : ℂ) *
    Complex.exp (Complex.I * (((K : ℝ) * Real.pi / L * latticeCoord L (0 : ZMod N) : ℝ) : ℂ))
  have hz_ne : z ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (criticalAmp_pos hγ hδ).ne') (Complex.exp_ne_zero _)
  have h1 : Complex.exp (Complex.I * (planeWavePhaseShift γ δ A₀ : ℂ)) = 1 :=
    (mul_right_cancel₀ hz_ne (by simpa [z, mul_assoc] using h0)).symm
  rw [Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨m, hm⟩
  have him := congrArg Complex.im hm
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, one_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add] at him
  exact hb m (by linarith)

/-- Concrete non-vacuous witness for the zero-frequency phase-shift counterexample under
`perDNLSFlow` satisfying the standing relation `k = 1 / h²`:
`N = 2`, `L = 2`, `h = 2 L / N = 2`, `k = 1 / h² = 1 / 4`, `γ = 1`, `δ = -1`, `K = 1`,
`A₀ = 2`, `Θ₀ = 0`. -/
theorem theorem_3_1_part2_zero_freq_phase_counterexample_witness :
    let L : ℝ := 2
    let h : ℝ := 2 * L / ((2 : ℕ) : ℝ)
    let k : ℝ := 1 / h ^ 2
    k = 1 / h ^ 2 ∧
    planeWaveDispFreq k h (((1 : ℕ) : ℝ) * Real.pi / L) (criticalAmp 1 (-1)) = 0 ∧
    omegaLimit atTop (perDNLSFlow (N := 2) k 1 (-1) (by norm_num) (by norm_num))
        {bernoulliPlaneWave (N := 2) k 1 (-1) L 1 2 0 0} ≠
      planeWaveOrbit k L (criticalAmp 1 (-1)) 1 := by
  intro L h k
  have hL : L ≠ 0 := by norm_num [L]
  have hγ : (0 : ℝ) < 1 := by norm_num
  have hδ : (-1 : ℝ) < 0 := by norm_num
  have hA₀ : (0 : ℝ) < 2 := by norm_num
  have hh_val : h = 2 := by norm_num [h, L]
  have hk_val : k = 1 / 4 := by norm_num [k, hh_val]
  have hω : planeWaveDispFreq k h (((1 : ℕ) : ℝ) * Real.pi / L) (criticalAmp 1 (-1)) = 0 := by
    rw [planeWaveDispFreq_def, criticalAmp_sq hγ hδ, hk_val, hh_val]
    have harg : 2 * (((1 : ℕ) : ℝ) * Real.pi / L) / 2 = Real.pi / 2 := by
      dsimp only [L]; push_cast; ring
    rw [harg, Real.sin_pi_div_two]; norm_num
  refine ⟨rfl, hω,
    theorem_3_1_part2_zero_freq_phase_counterexample hL hγ hδ hA₀ 1 hω ?_⟩
  intro m
  rw [planeWavePhaseShift_def, criticalAmp_sq hγ hδ]
  have hval : -(1 / (2 * (-1 : ℝ))) * Real.log (2 ^ 2 / (-1 / -1)) = Real.log 2 := by
    have h4 : (2 : ℝ) ^ 2 / (-1 / -1) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; ring
  rw [hval]
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log 2 < 2 * Real.pi := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), Real.pi_gt_three]
  intro heq
  rcases le_or_gt m 0 with hm | hm
  · have : (m : ℝ) * (2 * Real.pi) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hm) Real.two_pi_pos.le
    linarith
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [Real.two_pi_pos]

/-- Spatially averaged power of any plane wave equals the square of its amplitude:
`P_a[w(t)] = A(t)²`. -/
theorem avgPower_planeWave_eq {N : ℕ} [NeZero N] (L : ℝ) (K : ℕ)
    (A Ω : ℝ → ℝ) (t : ℝ) :
    avgPower (planeWave (N := N) L K A Ω t) = A t ^ 2 := by
  rw [avgPower_def]
  have hsum : ∑ n : ZMod N, ‖planeWave (N := N) L K A Ω t n‖ ^ 2 = (N : ℝ) * A t ^ 2 := by
    have hterm : ∀ n : ZMod N, ‖planeWave (N := N) L K A Ω t n‖ ^ 2 = A t ^ 2 := fun n ↦ by
      rw [norm_planeWave_apply, sq_abs]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [hsum]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hN]

/-- Theorem 3.1, Part 2: the spatially averaged power of the Bernoulli plane wave converges
exactly to `A_*²`: `lim_{t → ∞} P_a[w(t)] = A_*²`. -/
theorem tendsto_avgPower_planeWave {N : ℕ} [NeZero N] {k γ δ L A₀ Θ₀ : ℝ}
    (hγ : 0 < γ) (hδ : δ < 0) (hA₀ : 0 < A₀) (K : ℕ) :
    Tendsto (fun t ↦ avgPower (bernoulliPlaneWave (N := N) k γ δ L K A₀ Θ₀ t))
      atTop (𝓝 (criticalAmp γ δ ^ 2)) := by
  simpa [bernoulliPlaneWave_def, avgPower_planeWave_eq] using tendsto_planeWaveAmpSq hγ hδ hA₀

/-- Uniqueness Remark: the only positive constant amplitude `A > 0` satisfying the steady
Bernoulli equation `0 = γ A + δ A³` is `A = A_*`. -/
theorem unique_const_planeWave_amp {γ δ A : ℝ} (hγ : 0 < γ) (hδ : δ < 0) (hA : 0 < A)
    (hstat : 0 = γ * A + δ * A ^ 3) :
    A = criticalAmp γ δ := by
  have hzero : γ + δ * A ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : A * (γ + δ * A ^ 2) = 0)).resolve_left hA.ne'
  exact (gain_add_loss_mul_sq_eq_zero_iff hγ hδ hA).mp hzero

/-- Full ODE version of the uniqueness Remark: if a plane wave with positive constant amplitude
`A > 0` and differentiable phase `Ω` solves the periodic DNLS equation at a time `t`, then
`A = A_*` and `Ω'(t) = ω̃`. -/
theorem unique_const_planeWave_of_hasDerivAt {N : ℕ} [NeZero N] {k γ δ L A t Ω' : ℝ}
    (hL : L ≠ 0) (hγ : 0 < γ) (hδ : δ < 0) (hA : 0 < A) (K : ℕ) {Ω : ℝ → ℝ}
    (hΩ : HasDerivAt Ω Ω' t)
    (hsol : HasDerivAt (planeWave (N := N) L K (fun _ ↦ A) Ω)
      (perDNLSVF k γ δ (planeWave (N := N) L K (fun _ ↦ A) Ω t)) t) :
    A = criticalAmp γ δ ∧
      Ω' = planeWaveDispFreq k (2 * L / (N : ℝ)) ((K : ℝ) * Real.pi / L) A := by
  have h0 := (hasDerivAt_perSpace_iff.mp hsol) (0 : ZMod N)
  set q := (K : ℝ) * Real.pi / L
  set h := 2 * L / (N : ℝ)
  have hφ : HasDerivAt (fun s ↦ q * latticeCoord L (0 : ZMod N) - Ω s) (-Ω') t := by
    simpa using (hasDerivAt_const t (q * latticeCoord L (0 : ZMod N))).fun_sub hΩ
  have hexp := (((hφ.ofReal_comp).const_mul Complex.I).cexp).const_mul (A : ℂ)
  have heq_fn : (fun s ↦ planeWave (N := N) L K (fun _ ↦ A) Ω s 0) =
      fun s ↦ (A : ℂ) *
        Complex.exp (Complex.I * ((q * latticeCoord L (0 : ZMod N) - Ω s : ℝ) : ℂ)) := by
    ext s; exact planeWave_apply L K _ Ω s 0
  rw [heq_fn] at h0
  have hderiv_eq := h0.unique hexp
  rw [perDNLSVF_apply, perLaplacian_planeWave hL, cubicNL_def, norm_planeWave_apply, sq_abs,
    planeWave_apply] at hderiv_eq
  set z := (A : ℂ) * Complex.exp (Complex.I * ((q * latticeCoord L (0 : ZMod N) - Ω t : ℝ) : ℂ))
  have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hA.ne') (Complex.exp_ne_zero _)
  have hderiv_z :
      Complex.I * (-((4 * k * Real.sin (h * q / 2) ^ 2 : ℝ) : ℂ) * z) +
        Complex.I * (((A ^ 2 : ℝ) : ℂ) * z) + (γ : ℂ) * z + (δ : ℂ) * (((A ^ 2 : ℝ) : ℂ) * z) =
      Complex.I * ((-Ω' : ℝ) : ℂ) * z := by
    rw [hderiv_eq]; dsimp only [z]; ring
  have hfactor :
      ((γ + δ * A ^ 2 : ℝ) : ℂ) +
        Complex.I * ((A ^ 2 - 4 * k * Real.sin (h * q / 2) ^ 2 : ℝ) : ℂ) =
      Complex.I * ((-Ω' : ℝ) : ℂ) := by
    refine mul_right_cancel₀ hz_ne ?_
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_ofNat] at hderiv_z ⊢
    linear_combination hderiv_z
  have hre := congrArg Complex.re hfactor
  have him := congrArg Complex.im hfactor
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add] at hre him
  refine ⟨(gain_add_loss_mul_sq_eq_zero_iff hγ hδ hA).mp hre, ?_⟩
  rw [planeWaveDispFreq_def]; linarith

end Papers.arxiv_2312_03683
