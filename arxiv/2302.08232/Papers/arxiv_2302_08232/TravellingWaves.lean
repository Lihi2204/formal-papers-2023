module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen and Sina Ober-Blöbaum, "Learning discrete Lagrangians for variational PDEs from
data and detection of travelling waves", arXiv:2302.08232 (arXiv:2302.08232),
https://arxiv.org/abs/2302.08232, DOI: 10.1007/978-3-031-38271-0_57. Original paper copyright
(c) 2023 Christian Offen and Sina Ober-Blöbaum, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2302_08232.DiscreteVariational

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Data.ZMod.Basic

/-!
# Periodic Travelling Waves, Shadow Equations, Dispersion, and Detection Loss

This module formalizes periodic travelling waves, the shadow travelling wave functional equation,
complete dispersion and Fourier uniqueness analysis for the discrete wave equation with quadratic
potential, the direct 1D periodic variational principle, and the travelling wave detection loss
together with an explicit counterexample for the swapped space-time grid formula. (Palais's
Principle of Symmetric Criticality on $H^1(X_c, \mathbb{R})$ and $L^2(X_c, \mathbb{R})$ is
formalized in `Papers.arxiv_2302_08232.PalaisVariational`.)

## Main declarations

- `Papers.arxiv_2302_08232.travellingWave`, `Papers.arxiv_2302_08232.travellingWave_shift`,
  `Papers.arxiv_2302_08232.eq_travellingWave_of_shift_invariant`,
  `Papers.arxiv_2302_08232.periodic_iff_exists_addCircle`.
- `Papers.arxiv_2302_08232.shadowTWResidual`,
  `Papers.arxiv_2302_08232.shadowTWResidualScalar`,
  `Papers.arxiv_2302_08232.sampleTravellingWave`,
  `Papers.arxiv_2302_08232.discreteEL_sampleTravellingWave_eq_shadowTWResidual`,
  `Papers.arxiv_2302_08232.discreteEL_sampleTravellingWave_eq_zero`.
- `Papers.arxiv_2302_08232.waveQuadLagrangian`,
  `Papers.arxiv_2302_08232.waveQuadLagrangian_eq_waveDiscreteLagrangian`,
  `Papers.arxiv_2302_08232.waveDispersionFactor`,
  `Papers.arxiv_2302_08232.waveDispersionFactor_eq_zero_iff`,
  `Papers.arxiv_2302_08232.harmonicMode`,
  `Papers.arxiv_2302_08232.periodic_harmonicMode`,
  `Papers.arxiv_2302_08232.shadowTWResidualScalar_wave_harmonicMode`,
  `Papers.arxiv_2302_08232.shadowTWResidualScalar_wave_harmonicMode_eq_zero_iff`,
  `Papers.arxiv_2302_08232.waveTWOp`, `Papers.arxiv_2302_08232.fourierCoeff_waveTWOp_eq`,
  `Papers.arxiv_2302_08232.eq_harmonicMode_of_waveTWOp_eq_zero_of_nonresonant`,
  `Papers.arxiv_2302_08232.waveTWOp_coe_eq_neg_shadowTWResidualScalar`,
  `Papers.arxiv_2302_08232.shadowTWResidual_waveDiscreteLagrangian_eq_zero_iff`,
  `Papers.arxiv_2302_08232.eq_harmonicMode_of_shadowTWResidualScalar_wave_eq_zero_of_nonresonant`,
  `Papers.arxiv_2302_08232.eq_harmonicMode_of_shadowTWResidual_wave_eq_zero_of_nonresonant`,
  `Papers.arxiv_2302_08232.exists_waveSpeed_of_cfl`,
  `Papers.arxiv_2302_08232.exists_experiment_waveSpeed`.
- `Papers.arxiv_2302_08232.twAction1D`, `Papers.arxiv_2302_08232.hasDerivAt_twAction1D`,
  `Papers.arxiv_2302_08232.twAction1D_stationary_iff`.
- `Papers.arxiv_2302_08232.l2NormSq`, `Papers.arxiv_2302_08232.lossTW`,
  `Papers.arxiv_2302_08232.lossTWReg`,
  `Papers.arxiv_2302_08232.lossTW_nonneg`, `Papers.arxiv_2302_08232.lossTWReg_pos`,
  `Papers.arxiv_2302_08232.lossTWReg_zero`,
  `Papers.arxiv_2302_08232.lossTWReg_lt_one_of_ne_zero`,
  `Papers.arxiv_2302_08232.lossTW_eq_zero_of_shadowTWResidual_eq_zero`,
  `Papers.arxiv_2302_08232.exists_swapped_twGrid_not_periodic_and_not_del`.

## Source correspondence

Corresponds to `LDensityLearning.tex` (`arXiv:2302.08232`):
`\label{sec:TW}`, and
`\label{sec:Experiment}`.

## Formalization Notes

In equation, the sampled travelling wave array is written with swapped
space-time arguments `f(i Δt - c j Δx)` instead of `f(j Δx - c i Δt)`. The theorem
`Papers.arxiv_2302_08232.exists_swapped_twGrid_not_periodic_and_not_del` proves that the swapped
formula violates spatial `l`-periodicity and fails the discrete wave Euler--Lagrange equation even
for an exact shadow travelling wave, while `sampleTravellingWave` satisfies exact mesh
correspondence (`discreteEL_sampleTravellingWave_eq_shadowTWResidual`).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2302_08232

/-! ### Section 1: Periodic Travelling Waves and Shadow TW Functional Equation -/

section BasicTW

variable {E : Type*}

/-- A travelling wave profile `u(t, x) = f(x - c * t)` with wave speed `c : ℝ`. -/
def travellingWave (c : ℝ) (f : ℝ → E) (t x : ℝ) : E := f (x - c * t)

theorem travellingWave_def (c : ℝ) (f : ℝ → E) (t x : ℝ) :
    travellingWave c f t x = f (x - c * t) := rfl

/-- A travelling wave is invariant under characteristic translations `(t, x) ↦ (t + s, x + s * c)`.
-/
@[simp, grind =]
theorem travellingWave_shift (c : ℝ) (f : ℝ → E) (s t x : ℝ) :
    travellingWave c f (t + s) (x + s * c) = travellingWave c f t x := by
  simp only [travellingWave_def]; congr 1; ring

/-- Any function `u : ℝ → ℝ → E` invariant under `(t, x) ↦ (t + s, x + s * c)` is a travelling wave
with initial profile `u 0`. -/
theorem eq_travellingWave_of_shift_invariant {c : ℝ} {u : ℝ → ℝ → E}
    (hinv : ∀ s t x, u (t + s) (x + s * c) = u t x) : u = travellingWave c (u 0) := by
  funext t x
  have h := hinv t 0 (x - c * t)
  rwa [zero_add, show x - c * t + t * c = x by ring] at h

/-- A function `f : ℝ → E` is `l`-periodic if and only if it descends to `AddCircle l`. -/
theorem periodic_iff_exists_addCircle {l : ℝ} {f : ℝ → E} :
    Function.Periodic f l ↔ ∃ g : AddCircle l → E, ∀ x : ℝ, g (x : AddCircle l) = f x :=
  ⟨fun hf ↦ ⟨hf.lift, hf.lift_coe⟩, fun ⟨g, hg⟩ x ↦ by
    rw [← hg (x + l), ← hg x]; exact congrArg g (AddCircle.coe_add_period l x)⟩

/-- Periodic space-time mesh sampling `U^i_j = f(j Δx - c i Δt)` on `Fin (N + 1) × ZMod M`. -/
def sampleTravellingWave {N M : ℕ} [NeZero M] (dt dx c : ℝ) (f : ℝ → E) (i : Fin (N + 1))
    (j : ZMod M) : E :=
  f (((⟨j.val, j.val_lt⟩ : Fin M).val : ℝ) * dx - c * (i.val : ℝ) * dt)

theorem sampleTravellingWave_def {N M : ℕ} [NeZero M] (dt dx c : ℝ) (f : ℝ → E)
    (i : Fin (N + 1)) (j : ZMod M) :
    sampleTravellingWave dt dx c f i j = f ((j.val : ℝ) * dx - c * (i.val : ℝ) * dt) := rfl

private lemma periodic_zmod_add_one {M : ℕ} [NeZero M] {l dx : ℝ} {f : ℝ → E}
    (hf : Function.Periodic f l) (hM : (M : ℝ) * dx = l) (j : ZMod M) (a : ℝ) :
    f (((j + 1 : ZMod M).val : ℝ) * dx + a) = f ((j.val : ℝ) * dx + dx + a) := by
  have hMpos : 0 < M := NeZero.pos M
  have hlt : j.val < M := j.val_lt
  by_cases hlast : j.val + 1 = M
  · have hzero : j + 1 = 0 := by
      apply ZMod.val_injective; rw [ZMod.val_add, ZMod.val_zero]
      by_cases hM1 : M = 1
      · subst hM1; omega
      · have : Fact (1 < M) := ⟨by omega⟩; rw [ZMod.val_one, hlast, Nat.mod_self]
    rw [hzero, ZMod.val_zero, Nat.cast_zero, zero_mul, zero_add]
    have hcast : (j.val : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hlast
    rw [show (j.val : ℝ) * dx + dx + a = a + l by
      calc (j.val : ℝ) * dx + dx + a = ((j.val : ℝ) + 1) * dx + a := by ring
        _ = (M : ℝ) * dx + a := by rw [hcast]
        _ = a + l := by rw [hM]; ring, hf a]
  · have : Fact (1 < M) := ⟨by omega⟩
    rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega : j.val + 1 < M),
      Nat.cast_add, Nat.cast_one]
    congr 1; ring

private lemma periodic_zmod_sub_one {M : ℕ} [NeZero M] {l dx : ℝ} {f : ℝ → E}
    (hf : Function.Periodic f l) (hM : (M : ℝ) * dx = l) (j : ZMod M) (a : ℝ) :
    f (((j - 1 : ZMod M).val : ℝ) * dx + a) = f ((j.val : ℝ) * dx - dx + a) := by
  have h := periodic_zmod_add_one hf hM (j - 1) (a - dx)
  rw [sub_add_cancel j 1, show (j.val : ℝ) * dx + (a - dx) = (j.val : ℝ) * dx - dx + a by ring,
    show ((j - 1 : ZMod M).val : ℝ) * dx + dx + (a - dx) =
      ((j - 1 : ZMod M).val : ℝ) * dx + a by ring] at h
  exact h.symm

end BasicTW

section SlotDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The shadow travelling wave functional operator `TW(L_d, Δt, Δx, c, f)(ξ)` valued in
`StrongDual ℝ E`. -/
noncomputable def shadowTWResidual (L_d : E × E × E → ℝ) (dt dx c : ℝ) (f : ℝ → E) (ξ : ℝ) :
    StrongDual ℝ E :=
  discreteDeriv₁ L_d (f ξ) (f (ξ - c * dt)) (f (ξ + dx)) +
    discreteDeriv₂ L_d (f (ξ + c * dt)) (f ξ) (f (ξ + c * dt + dx)) +
    discreteDeriv₃ L_d (f (ξ - dx)) (f (ξ - c * dt - dx)) (f ξ)

theorem shadowTWResidual_def (L_d : E × E × E → ℝ) (dt dx c : ℝ) (f : ℝ → E) (ξ : ℝ) :
    shadowTWResidual L_d dt dx c f ξ =
      discreteDeriv₁ L_d (f ξ) (f (ξ - c * dt)) (f (ξ + dx)) +
        discreteDeriv₂ L_d (f (ξ + c * dt)) (f ξ) (f (ξ + c * dt + dx)) +
        discreteDeriv₃ L_d (f (ξ - dx)) (f (ξ - c * dt - dx)) (f ξ) := rfl

/-- Scalar specialization of the shadow travelling wave functional operator valued in `ℝ`. -/
noncomputable def shadowTWResidualScalar (L_d : ℝ × ℝ × ℝ → ℝ) (dt dx c : ℝ) (f : ℝ → ℝ)
    (ξ : ℝ) : ℝ :=
  deriv (fun u ↦ L_d (u, f (ξ - c * dt), f (ξ + dx))) (f ξ) +
    deriv (fun u ↦ L_d (f (ξ + c * dt), u, f (ξ + c * dt + dx))) (f ξ) +
    deriv (fun u ↦ L_d (f (ξ - dx), f (ξ - c * dt - dx), u)) (f ξ)

theorem shadowTWResidualScalar_def (L_d : ℝ × ℝ × ℝ → ℝ) (dt dx c : ℝ) (f : ℝ → ℝ) (ξ : ℝ) :
    shadowTWResidualScalar L_d dt dx c f ξ =
      deriv (fun u ↦ L_d (u, f (ξ - c * dt), f (ξ + dx))) (f ξ) +
        deriv (fun u ↦ L_d (f (ξ + c * dt), u, f (ξ + c * dt + dx))) (f ξ) +
        deriv (fun u ↦ L_d (f (ξ - dx), f (ξ - c * dt - dx), u)) (f ξ) := rfl

/-- Evaluating `shadowTWResidual` at `1 : ℝ` recovers `shadowTWResidualScalar`. -/
theorem shadowTWResidual_apply_one (L_d : ℝ × ℝ × ℝ → ℝ) (dt dx c : ℝ) (f : ℝ → ℝ) (ξ : ℝ) :
    shadowTWResidual L_d dt dx c f ξ 1 = shadowTWResidualScalar L_d dt dx c f ξ := by
  simp only [shadowTWResidual_def, shadowTWResidualScalar_def, discreteDeriv₁_def,
    discreteDeriv₂_def, discreteDeriv₃_def, add_apply, fderiv_apply_one_eq_deriv]

/-- **Exact Mesh Correspondence.** For an `l`-periodic profile `f : ℝ → E` sampled on the uniform
space-time mesh `M * dx = l`, the discrete Euler--Lagrange residual of `sampleTravellingWave` at
every interior mesh point `(i, j)` equals `shadowTWResidual` evaluated at `j Δx - c i Δt`. -/
theorem discreteEL_sampleTravellingWave_eq_shadowTWResidual {N M : ℕ} [NeZero M]
    (L_d : E × E × E → ℝ) {l dt dx c : ℝ} {f : ℝ → E}
    (hf : Function.Periodic f l) (hM : (M : ℝ) * dx = l)
    (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N) (j : ZMod M) :
    discreteEL L_d (sampleTravellingWave dt dx c f) i hi0 hiN j =
      shadowTWResidual L_d dt dx c f ((j.val : ℝ) * dx - c * (i.val : ℝ) * dt) := by
  set ξ : ℝ := (j.val : ℝ) * dx - c * (i.val : ℝ) * dt
  let iNext : Fin (N + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩
  let iPrev : Fin (N + 1) := ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi0 Nat.zero_lt_one) i.2⟩
  have hi1 : 1 ≤ i.1 := hi0
  have hNext : sampleTravellingWave dt dx c f iNext j = f (ξ - c * dt) := by
    simp only [sampleTravellingWave_def, iNext, Nat.cast_add, Nat.cast_one]
    congr 1; simp only [ξ]; ring
  have hPrev : sampleTravellingWave dt dx c f iPrev j = f (ξ + c * dt) := by
    simp only [sampleTravellingWave_def, iPrev, Nat.cast_sub hi1, Nat.cast_one]
    congr 1; simp only [ξ]; ring
  have hp1 : ∀ (k : ℝ) (res : ℝ), (j.val : ℝ) * dx + dx + (-c * k * dt) = res →
      f (((j + 1 : ZMod M).val : ℝ) * dx - c * k * dt) = f res := fun k res hr ↦ by
    rw [show ((j + 1 : ZMod M).val : ℝ) * dx - c * k * dt =
      ((j + 1 : ZMod M).val : ℝ) * dx + (-c * k * dt) by ring,
      periodic_zmod_add_one hf hM j (-c * k * dt), hr]
  have hm1 : ∀ (k : ℝ) (res : ℝ), (j.val : ℝ) * dx - dx + (-c * k * dt) = res →
      f (((j - 1 : ZMod M).val : ℝ) * dx - c * k * dt) = f res := fun k res hr ↦ by
    rw [show ((j - 1 : ZMod M).val : ℝ) * dx - c * k * dt =
      ((j - 1 : ZMod M).val : ℝ) * dx + (-c * k * dt) by ring,
      periodic_zmod_sub_one hf hM j (-c * k * dt), hr]
  have hRight : sampleTravellingWave dt dx c f i (j + 1) = f (ξ + dx) :=
    hp1 i.val (ξ + dx) (by simp only [ξ]; ring)
  have hPrevRight : sampleTravellingWave dt dx c f iPrev (j + 1) = f (ξ + c * dt + dx) := by
    simp only [sampleTravellingWave_def, iPrev, Nat.cast_sub hi1, Nat.cast_one]
    exact hp1 ((i.val : ℝ) - 1) (ξ + c * dt + dx) (by simp only [ξ]; ring)
  have hLeft : sampleTravellingWave dt dx c f i (j - 1) = f (ξ - dx) :=
    hm1 i.val (ξ - dx) (by simp only [ξ]; ring)
  have hNextLeft : sampleTravellingWave dt dx c f iNext (j - 1) = f (ξ - c * dt - dx) := by
    simp only [sampleTravellingWave_def, iNext, Nat.cast_add, Nat.cast_one]
    exact hm1 ((i.val : ℝ) + 1) (ξ - c * dt - dx) (by simp only [ξ]; ring)
  rw [discreteEL_def, shadowTWResidual_def]
  change discreteDeriv₁ L_d (sampleTravellingWave dt dx c f i j)
        (sampleTravellingWave dt dx c f iNext j) (sampleTravellingWave dt dx c f i (j + 1)) +
      discreteDeriv₂ L_d (sampleTravellingWave dt dx c f iPrev j)
        (sampleTravellingWave dt dx c f i j) (sampleTravellingWave dt dx c f iPrev (j + 1)) +
      discreteDeriv₃ L_d (sampleTravellingWave dt dx c f i (j - 1))
        (sampleTravellingWave dt dx c f iNext (j - 1)) (sampleTravellingWave dt dx c f i j) = _
  rw [hNext, hPrev, hRight, hPrevRight, hLeft, hNextLeft]; rfl

/-- Any `l`-periodic shadow travelling wave solving `shadowTWResidual = 0` everywhere samples to
an exact solution of the discrete Euler--Lagrange equations at every interior mesh point. -/
theorem discreteEL_sampleTravellingWave_eq_zero {N M : ℕ} [NeZero M]
    (L_d : E × E × E → ℝ) {l dt dx c : ℝ} {f : ℝ → E}
    (hf : Function.Periodic f l) (hM : (M : ℝ) * dx = l)
    (hsol : ∀ ξ, shadowTWResidual L_d dt dx c f ξ = 0)
    (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N) (j : ZMod M) :
    discreteEL L_d (sampleTravellingWave dt dx c f) i hi0 hiN j = 0 := by
  rw [discreteEL_sampleTravellingWave_eq_shadowTWResidual L_d hf hM i hi0 hiN j, hsol]

end SlotDerivatives

/-! ### Section 2: Discrete Wave Equation Dispersion Analysis and Fourier Uniqueness -/

section WaveDispersion

/-- The quadratic discrete wave Lagrangian
`L_d(a, b, c) = (1/2) ((b - a)/Δt)^2 - (1/2) ((c - a)/Δx)^2 - (1/2) a^2`. -/
noncomputable def waveQuadLagrangian (dt dx : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (1 / 2) * ((p.2.1 - p.1) / dt) ^ 2 - (1 / 2) * ((p.2.2 - p.1) / dx) ^ 2 - (1 / 2) * p.1 ^ 2

theorem waveQuadLagrangian_def (dt dx a b c : ℝ) :
    waveQuadLagrangian dt dx (a, b, c) =
      (1 / 2) * ((b - a) / dt) ^ 2 - (1 / 2) * ((c - a) / dx) ^ 2 - (1 / 2) * a ^ 2 := rfl

/-- `waveQuadLagrangian dt dx` coincides with `waveDiscreteLagrangian dt dx` for the quadratic
potential `V(q) = (1 / 2) q^2` on `ℝ`. -/
theorem waveQuadLagrangian_eq_waveDiscreteLagrangian (dt dx : ℝ) :
    waveQuadLagrangian dt dx = waveDiscreteLagrangian dt dx (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2) := by
  funext ⟨a, b, c⟩
  simp only [waveQuadLagrangian_def, waveDiscreteLagrangian_def, smul_eq_mul, Real.norm_eq_abs,
    sq_abs, div_eq_inv_mul, mul_comm]

/-- The Fourier dispersion factor of the discrete wave shadow travelling wave operator at mode `n`
with wave number `κ_n = 2 π n / l`. -/
noncomputable def waveDispersionFactor (l dt dx c : ℝ) (n : ℤ) : ℝ :=
  let κ : ℝ := 2 * Real.pi * (n : ℝ) / l
  2 * (Real.cos (κ * c * dt) - 1) / dt ^ 2 - 2 * (Real.cos (κ * dx) - 1) / dx ^ 2 + 1

theorem waveDispersionFactor_def (l dt dx c : ℝ) (n : ℤ) :
    waveDispersionFactor l dt dx c n =
      2 * (Real.cos ((2 * Real.pi * (n : ℝ) / l) * c * dt) - 1) / dt ^ 2 -
        2 * (Real.cos ((2 * Real.pi * (n : ℝ) / l) * dx) - 1) / dx ^ 2 + 1 := rfl

/-- Exact algebraic equivalence between vanishing of `waveDispersionFactor` and the cosine
dispersion relation for the quadratic discrete wave equation. -/
theorem waveDispersionFactor_eq_zero_iff {l dt dx c : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0) (n : ℤ) :
    waveDispersionFactor l dt dx c n = 0 ↔
      Real.cos ((2 * Real.pi * (n : ℝ) / l) * c * dt) =
        1 - dt ^ 2 / 2 + (dt ^ 2 / dx ^ 2) * (Real.cos ((2 * Real.pi * (n : ℝ) / l) * dx) - 1) := by
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  rw [waveDispersionFactor_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [hdt2, hdx2]; ring⟩
  have hmul := (div_eq_iff hdt2).mp (by linarith :
    2 * (Real.cos ((2 * Real.pi * (n : ℝ) / l) * c * dt) - 1) / dt ^ 2 =
      2 * (Real.cos ((2 * Real.pi * (n : ℝ) / l) * dx) - 1) / dx ^ 2 - 1)
  field_simp [hdx2] at hmul ⊢; linarith

/-- The `n`-th real harmonic mode `α sin(2 π n ξ / l) + β cos(2 π n ξ / l)`. -/
noncomputable def harmonicMode (l : ℝ) (n : ℤ) (α β ξ : ℝ) : ℝ :=
  α * Real.sin ((2 * Real.pi * (n : ℝ) / l) * ξ) +
    β * Real.cos ((2 * Real.pi * (n : ℝ) / l) * ξ)

theorem harmonicMode_def (l : ℝ) (n : ℤ) (α β ξ : ℝ) :
    harmonicMode l n α β ξ =
      α * Real.sin ((2 * Real.pi * (n : ℝ) / l) * ξ) +
        β * Real.cos ((2 * Real.pi * (n : ℝ) / l) * ξ) := rfl

/-- Every harmonic mode `harmonicMode l n α β` is `l`-periodic for `l ≠ 0`. -/
theorem periodic_harmonicMode {l : ℝ} (hl : l ≠ 0) (n : ℤ) (α β : ℝ) :
    Function.Periodic (harmonicMode l n α β) l := fun ξ ↦ by
  simp only [harmonicMode_def]
  rw [show (2 * Real.pi * (n : ℝ) / l) * (ξ + l) =
      (2 * Real.pi * (n : ℝ) / l) * ξ + (n : ℝ) * (2 * Real.pi) by field_simp [hl],
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- Explicit closed form of `shadowTWResidualScalar` for the quadratic discrete wave Lagrangian. -/
theorem shadowTWResidualScalar_waveQuad (dt dx c : ℝ) (f : ℝ → ℝ) (ξ : ℝ) :
    shadowTWResidualScalar (waveQuadLagrangian dt dx) dt dx c f ξ =
      -((f (ξ + c * dt) - 2 * f ξ + f (ξ - c * dt)) / dt ^ 2 -
        (f (ξ - dx) - 2 * f ξ + f (ξ + dx)) / dx ^ 2 + f ξ) := by
  rw [shadowTWResidualScalar_def]
  have hq_sub : ∀ (a d y : ℝ),
      HasDerivAt (fun u : ℝ ↦ (1 / 2) * ((a - u) / d) ^ 2) (-(a - y) / d ^ 2) y := fun a d y ↦ by
    have ha : HasDerivAt (fun u : ℝ ↦ (a - u) / d) ((0 - 1) / d) y :=
      ((hasDerivAt_const y a).sub (hasDerivAt_id' y)).div_const d
    exact ((HasDerivAt.pow ha 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hq_add : ∀ (a d y : ℝ),
      HasDerivAt (fun u : ℝ ↦ (1 / 2) * ((u - a) / d) ^ 2) ((y - a) / d ^ 2) y := fun a d y ↦ by
    have ha : HasDerivAt (fun u : ℝ ↦ (u - a) / d) ((1 - 0) / d) y :=
      ((hasDerivAt_id' y).sub (hasDerivAt_const y a)).div_const d
    exact ((HasDerivAt.pow ha 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hq_id : ∀ y : ℝ, HasDerivAt (fun u : ℝ ↦ (1 / 2) * u ^ 2) y y := fun y ↦
    (((HasDerivAt.pow (hasDerivAt_id' y) 2).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun u ↦ waveQuadLagrangian dt dx (u, f (ξ - c * dt), f (ξ + dx)))
      (-(f (ξ - c * dt) - f ξ) / dt ^ 2 - -(f (ξ + dx) - f ξ) / dx ^ 2 - f ξ) (f ξ) :=
    ((hq_sub (f (ξ - c * dt)) dt (f ξ)).sub (hq_sub (f (ξ + dx)) dx (f ξ))).sub (hq_id (f ξ))
  have hd2 : HasDerivAt (fun u ↦ waveQuadLagrangian dt dx (f (ξ + c * dt), u, f (ξ + c * dt + dx)))
      ((f ξ - f (ξ + c * dt)) / dt ^ 2 - 0 - 0) (f ξ) := by
    simp only [waveQuadLagrangian_def]
    exact (((hq_add (f (ξ + c * dt)) dt (f ξ)).sub (hasDerivAt_const (f ξ) _)).sub
      (hasDerivAt_const (f ξ) _))
  have hd3 : HasDerivAt (fun u ↦ waveQuadLagrangian dt dx (f (ξ - dx), f (ξ - c * dt - dx), u))
      (0 - (f ξ - f (ξ - dx)) / dx ^ 2 - 0) (f ξ) := by
    simp only [waveQuadLagrangian_def]
    exact (((hasDerivAt_const (f ξ) _).sub (hq_add (f (ξ - dx)) dx (f ξ))).sub
      (hasDerivAt_const (f ξ) _))
  rw [hd1.deriv, hd2.deriv, hd3.deriv]; ring

private lemma harmonicMode_symm_diff (l : ℝ) (n : ℤ) (α β ξ h : ℝ) :
    harmonicMode l n α β (ξ + h) - 2 * harmonicMode l n α β ξ + harmonicMode l n α β (ξ - h) =
      2 * (Real.cos ((2 * Real.pi * (n : ℝ) / l) * h) - 1) * harmonicMode l n α β ξ := by
  set κ : ℝ := 2 * Real.pi * (n : ℝ) / l
  change α * Real.sin (κ * (ξ + h)) + β * Real.cos (κ * (ξ + h)) -
      2 * (α * Real.sin (κ * ξ) + β * Real.cos (κ * ξ)) +
      (α * Real.sin (κ * (ξ - h)) + β * Real.cos (κ * (ξ - h))) =
    2 * (Real.cos (κ * h) - 1) * (α * Real.sin (κ * ξ) + β * Real.cos (κ * ξ))
  rw [show κ * (ξ + h) = κ * ξ + κ * h by ring, show κ * (ξ - h) = κ * ξ - κ * h by ring,
    Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]
  ring

/-- **Exact Eigenfunction Identity.** Every harmonic mode `harmonicMode l n α β` is an
eigenfunction of the quadratic discrete wave shadow travelling wave residual with eigenvalue
`-waveDispersionFactor l dt dx c n`. -/
theorem shadowTWResidualScalar_wave_harmonicMode (l dt dx c : ℝ) (n : ℤ) (α β ξ : ℝ) :
    shadowTWResidualScalar (waveQuadLagrangian dt dx) dt dx c (harmonicMode l n α β) ξ =
      -(waveDispersionFactor l dt dx c n) * harmonicMode l n α β ξ := by
  rw [shadowTWResidualScalar_waveQuad, waveDispersionFactor_def]
  have ht := harmonicMode_symm_diff l n α β ξ (c * dt)
  have hx := harmonicMode_symm_diff l n α β ξ dx
  have hx' : harmonicMode l n α β (ξ - dx) - 2 * harmonicMode l n α β ξ +
      harmonicMode l n α β (ξ + dx) =
      2 * (Real.cos ((2 * Real.pi * (n : ℝ) / l) * dx) - 1) * harmonicMode l n α β ξ := by linarith
  rw [show (2 * Real.pi * (n : ℝ) / l) * (c * dt) =
    (2 * Real.pi * (n : ℝ) / l) * c * dt by ring] at ht
  rw [ht, hx']; ring

/-- **Dispersion Equivalence for Harmonic Travelling Waves.** For `l ≠ 0`, `dt ≠ 0`, `dx ≠ 0`, a
non-trivial harmonic mode `harmonicMode l n α β` (with `n ≠ 0` and `α ≠ 0 ∨ β ≠ 0`, or `n = 0` and
`β ≠ 0`) solves the shadow travelling wave functional equation everywhere if and only if the wave
speed `c` satisfies the cosine dispersion relation. -/
theorem shadowTWResidualScalar_wave_harmonicMode_eq_zero_iff {l dt dx c : ℝ}
    (hl : l ≠ 0) (hdt : dt ≠ 0) (hdx : dx ≠ 0) {n : ℤ} {α β : ℝ}
    (hnt : (n ≠ 0 ∧ (α ≠ 0 ∨ β ≠ 0)) ∨ (n = 0 ∧ β ≠ 0)) :
    (∀ ξ, shadowTWResidualScalar (waveQuadLagrangian dt dx) dt dx c (harmonicMode l n α β) ξ = 0) ↔
      Real.cos ((2 * Real.pi * (n : ℝ) / l) * c * dt) =
        1 - dt ^ 2 / 2 + (dt ^ 2 / dx ^ 2) * (Real.cos ((2 * Real.pi * (n : ℝ) / l) * dx) - 1) := by
  rw [← waveDispersionFactor_eq_zero_iff hdt hdx n]
  refine ⟨fun hsol ↦ ?_, fun hdisp ξ ↦ by
    rw [shadowTWResidualScalar_wave_harmonicMode, hdisp, neg_zero, zero_mul]⟩
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀ : ℝ, harmonicMode l n α β ξ₀ ≠ 0 := by
    rcases hnt with ⟨hn, hα | hβ⟩ | ⟨rfl, hβ⟩
    · refine ⟨l / (4 * (n : ℝ)), ?_⟩
      have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      simp only [harmonicMode_def, show (2 * Real.pi * (n : ℝ) / l) * (l / (4 * (n : ℝ))) =
        Real.pi / 2 by field_simp [hl, hnR]; ring, Real.sin_pi_div_two, Real.cos_pi_div_two,
        mul_one, mul_zero, add_zero]
      exact hα
    · exact ⟨0, by simp [harmonicMode_def, hβ]⟩
    · exact ⟨0, by simp [harmonicMode_def, hβ]⟩
  have h0 := hsol ξ₀
  rw [shadowTWResidualScalar_wave_harmonicMode, mul_eq_zero, neg_eq_zero] at h0
  exact h0.resolve_right hξ₀

/-- The complex discrete wave shadow travelling wave operator on `AddCircle l`. -/
noncomputable def waveTWOp {l : ℝ} (dt dx c : ℝ) (f : AddCircle l → ℂ) (ξ : AddCircle l) : ℂ :=
  (f (ξ + ((c * dt : ℝ) : AddCircle l)) - 2 * f ξ + f (ξ - ((c * dt : ℝ) : AddCircle l))) /
      (dt : ℂ) ^ 2 -
    (f (ξ - (dx : AddCircle l)) - 2 * f ξ + f (ξ + (dx : AddCircle l))) / (dx : ℂ) ^ 2 + f ξ

/-- Definitional unfolding of `waveTWOp`. -/
theorem waveTWOp_def {l : ℝ} (dt dx c : ℝ) (f : AddCircle l → ℂ) (ξ : AddCircle l) :
    waveTWOp dt dx c f ξ =
      (f (ξ + ((c * dt : ℝ) : AddCircle l)) - 2 * f ξ + f (ξ - ((c * dt : ℝ) : AddCircle l))) /
          (dt : ℂ) ^ 2 -
        (f (ξ - (dx : AddCircle l)) - 2 * f ξ + f (ξ + (dx : AddCircle l))) / (dx : ℂ) ^ 2 +
          f ξ := rfl

private lemma fourierCoeff_shift {l : ℝ} [Fact (0 < l)] (f : AddCircle l → ℂ)
    (h : AddCircle l) (n : ℤ) :
    fourierCoeff (fun ξ : AddCircle l ↦ f (ξ + h)) n = fourier n h * fourierCoeff f n := by
  simp only [fourierCoeff, smul_eq_mul]
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
    (fun ξ : AddCircle l ↦ fourier (-n) (ξ - h) * f ξ) h
  rw [show (fun ξ : AddCircle l ↦ fourier (-n) (ξ + h - h) * f (ξ + h)) =
      fun ξ : AddCircle l ↦ fourier (-n) ξ * f (ξ + h) by funext ξ; rw [add_sub_cancel_right]]
    at hshift
  rw [hshift]
  have hsplit : ∀ ξ : AddCircle l, fourier (-n) (ξ - h) * f ξ =
      fourier n h * (fourier (-n) ξ * f ξ) := fun ξ ↦ by
    have hmul : fourier (-n) (ξ - h) = fourier n h * fourier (-n) ξ := by
      rw [sub_eq_add_neg, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul,
        zsmul_neg, ← neg_zsmul, neg_neg, ← fourier_apply, ← fourier_apply, mul_comm]
    rw [hmul, mul_assoc]
  simp_rw [hsplit]
  exact MeasureTheory.integral_const_mul _ _

private lemma fourier_add_fourier_neg_eq_two_cos {l : ℝ} (h : ℝ) (n : ℤ) :
    fourier n (h : AddCircle l) + fourier n ((-h : ℝ) : AddCircle l) =
      (2 * Real.cos ((2 * Real.pi * (n : ℝ) / l) * h) : ℂ) := by
  rw [fourier_coe_apply, fourier_coe_apply]
  set θ : ℝ := (2 * Real.pi * (n : ℝ) / l) * h
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (h : ℂ) / (l : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]; push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((-h : ℝ) : ℂ) / (l : ℂ) =
      -((θ : ℂ) * Complex.I) := by simp only [θ]; push_cast; ring
  rw [h1, h2, Complex.ofReal_cos, Complex.cos, mul_div_cancel₀ _ (two_ne_zero' ℂ), neg_mul]

/-- **Fourier-Symbol Identity on `AddCircle l`.** For every integrable `f : AddCircle l → ℂ` and
mode `n : ℤ`, the `n`-th Fourier coefficient of `waveTWOp dt dx c f` equals
`waveDispersionFactor l dt dx c n * fourierCoeff f n`. -/
theorem fourierCoeff_waveTWOp_eq {l : ℝ} [Fact (0 < l)] {dt dx c : ℝ}
    {f : AddCircle l → ℂ} (hf : Integrable f AddCircle.haarAddCircle) (n : ℤ) :
    fourierCoeff (waveTWOp dt dx c f) n =
      (waveDispersionFactor l dt dx c n : ℂ) * fourierCoeff f n := by
  have hsub_eq : ∀ (h : ℝ) (ξ : AddCircle l),
      ξ - (h : AddCircle l) = ξ + ((-h : ℝ) : AddCircle l) := fun h ξ ↦ by
    rw [sub_eq_add_neg, QuotientAddGroup.mk_neg]
  have hdiff : ∀ (h : ℝ), Integrable (fun ξ ↦ f (ξ + (h : AddCircle l)) - 2 * f ξ +
        f (ξ - (h : AddCircle l))) AddCircle.haarAddCircle ∧
      fourierCoeff (fun ξ ↦ f (ξ + (h : AddCircle l)) - 2 * f ξ + f (ξ - (h : AddCircle l))) n =
        (2 * (Real.cos ((2 * Real.pi * (n : ℝ) / l) * h) - 1) : ℂ) * fourierCoeff f n := fun h ↦ by
    have hp := hf.comp_add_right (h : AddCircle l)
    have hm : Integrable (fun ξ ↦ f (ξ - (h : AddCircle l))) AddCircle.haarAddCircle := by
      simpa [hsub_eq] using hf.comp_add_right ((-h : ℝ) : AddCircle l)
    have hm2 : Integrable (fun ξ ↦ (-2 : ℂ) * f ξ) AddCircle.haarAddCircle := hf.const_mul (-2)
    refine ⟨(hp.sub (hf.const_mul 2)).add hm, ?_⟩
    have heq : (fun ξ ↦ f (ξ + (h : AddCircle l)) - 2 * f ξ + f (ξ - (h : AddCircle l))) =
        ((fun ξ ↦ f (ξ + (h : AddCircle l))) + fun ξ ↦ (-2 : ℂ) * f ξ) +
          fun ξ ↦ f (ξ - (h : AddCircle l)) := by funext ξ; simp [Pi.add_apply]; ring
    rw [heq, congrFun (fourierCoeff.add (hp.add hm2) hm) n, Pi.add_apply,
      congrFun (fourierCoeff.add hp hm2) n, Pi.add_apply, fourierCoeff.const_mul,
      fourierCoeff_shift f _ n,
      show fourierCoeff (fun ξ ↦ f (ξ - (h : AddCircle l))) n =
        fourier n ((-h : ℝ) : AddCircle l) * fourierCoeff f n by
        simpa [hsub_eq] using fourierCoeff_shift f ((-h : ℝ) : AddCircle l) n]
    have hcos := fourier_add_fourier_neg_eq_two_cos (l := l) h n
    push_cast at hcos ⊢
    linear_combination fourierCoeff f n * hcos
  obtain ⟨ht_int, ht_fc⟩ := hdiff (c * dt)
  obtain ⟨hx_int, hx_fc⟩ := hdiff dx
  have ht_div := ht_int.div_const ((dt : ℂ) ^ 2)
  have hw_eq : waveTWOp dt dx c f =
      ((fun ξ ↦ ((dt : ℂ) ^ 2)⁻¹ * (f (ξ + ((c * dt : ℝ) : AddCircle l)) - 2 * f ξ +
          f (ξ - ((c * dt : ℝ) : AddCircle l)))) +
        fun ξ ↦ (-((dx : ℂ) ^ 2)⁻¹) *
          (f (ξ + (dx : AddCircle l)) - 2 * f ξ + f (ξ - (dx : AddCircle l)))) + f := by
    funext ξ; simp only [waveTWOp_def, Pi.add_apply]; ring
  have ht_mul_int := ht_int.const_mul (((dt : ℂ) ^ 2)⁻¹)
  have hx_mul_int := hx_int.const_mul (-((dx : ℂ) ^ 2)⁻¹)
  rw [hw_eq, congrFun (fourierCoeff.add (ht_mul_int.add hx_mul_int) hf) n, Pi.add_apply,
    congrFun (fourierCoeff.add ht_mul_int hx_mul_int) n, Pi.add_apply,
    fourierCoeff.const_mul, fourierCoeff.const_mul, ht_fc, hx_fc, waveDispersionFactor_def,
    show (2 * Real.pi * (n : ℝ) / l) * (c * dt) = (2 * Real.pi * (n : ℝ) / l) * c * dt by ring]
  push_cast; ring

/-- **Non-Resonant Uniqueness.** If a continuous periodic function `f : C(AddCircle l, ℝ)` solves
`waveTWOp dt dx c (ofReal ∘ f) = 0` and `c` is non-resonant at mode `n₀ : ℕ`, then `f` is a pure
harmonic mode `harmonicMode l n₀ α β`. -/
theorem eq_harmonicMode_of_waveTWOp_eq_zero_of_nonresonant {l : ℝ} [Fact (0 < l)]
    {dt dx c : ℝ} {n₀ : ℕ} (f : C(AddCircle l, ℝ))
    (hsol : ∀ ξ : AddCircle l, waveTWOp dt dx c (fun z ↦ (f z : ℂ)) ξ = 0)
    (hnonres : ∀ k : ℤ, waveDispersionFactor l dt dx c k = 0 → k = (n₀ : ℤ) ∨ k = -(n₀ : ℤ)) :
    ∃ α β : ℝ, ∀ ξ : ℝ, f (ξ : AddCircle l) = harmonicMode l n₀ α β ξ := by
  let fc : C(AddCircle l, ℂ) := ⟨fun z ↦ (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hfc_int : Integrable (fc : AddCircle l → ℂ) AddCircle.haarAddCircle :=
    fc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let S : Finset ℤ := {(n₀ : ℤ), -(n₀ : ℤ)}
  have hvanish : ∀ k : ℤ, k ∉ S → fourierCoeff (fc : AddCircle l → ℂ) k = 0 := fun k hk ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hdisp : waveDispersionFactor l dt dx c k ≠ 0 := fun hd ↦ (hnonres k hd).elim hk.1 hk.2
    have hfc0 : fourierCoeff (waveTWOp dt dx c fc) k = 0 := by
      rw [show waveTWOp dt dx c fc = fun _ ↦ (0 : ℂ) from funext hsol]; simp [fourierCoeff]
    rw [fourierCoeff_waveTWOp_eq hfc_int k] at hfc0
    exact (mul_eq_zero.mp hfc0).resolve_left (Complex.ofReal_ne_zero.mpr hdisp)
  have hsum_eq : ∀ x : AddCircle l,
      (f x : ℂ) = ∑ k ∈ S, fourierCoeff (fc : AddCircle l → ℂ) k * fourier k x := fun x ↦ by
    have htsum := (has_pointwise_sum_fourier_series_of_summable (f := fc)
      (summable_of_ne_finset_zero hvanish) x).tsum_eq
    rw [tsum_eq_sum (s := S) (fun k hk ↦ by simp [hvanish k hk])] at htsum
    simpa [fc, smul_eq_mul] using htsum.symm
  by_cases hn0 : n₀ = 0
  · subst hn0; refine ⟨0, (fourierCoeff (fc : AddCircle l → ℂ) 0).re, fun ξ ↦ ?_⟩
    have hx := hsum_eq (ξ : AddCircle l)
    simp only [S, Nat.cast_zero, neg_zero, Finset.pair_eq_singleton, Finset.sum_singleton,
      fourier_zero, mul_one] at hx
    simpa [harmonicMode_def] using congrArg Complex.re hx
  · set cpos : ℂ := fourierCoeff (fc : AddCircle l → ℂ) n₀
    set cneg : ℂ := fourierCoeff (fc : AddCircle l → ℂ) (-n₀)
    refine ⟨-(cpos.im - cneg.im), cpos.re + cneg.re, fun ξ ↦ ?_⟩
    have hx := hsum_eq (ξ : AddCircle l)
    simp only [S] at hx; rw [Finset.sum_pair (by omega : (n₀ : ℤ) ≠ -(n₀ : ℤ))] at hx
    have hre := congrArg Complex.re hx
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re] at hre
    rw [show fourier (n₀ : ℤ) (ξ : AddCircle l) =
          Complex.exp ((((2 * Real.pi * (n₀ : ℝ) / l) * ξ : ℝ) : ℂ) * Complex.I) by
          rw [fourier_coe_apply]; congr 1; push_cast; ring,
        show fourier (-(n₀ : ℤ)) (ξ : AddCircle l) =
          Complex.exp (((-((2 * Real.pi * (n₀ : ℝ) / l) * ξ) : ℝ) : ℂ) * Complex.I) by
          rw [fourier_coe_apply]; congr 1; push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg] at hre
    rw [harmonicMode_def]; push_cast; linarith

/-- Bridge from `waveTWOp` on `AddCircle l` to `shadowTWResidualScalar` for the quadratic discrete
wave Lagrangian: for any `g : AddCircle l → ℝ` lifting `f : ℝ → ℝ`, `waveTWOp` evaluates to
`-(shadowTWResidualScalar (waveQuadLagrangian dt dx) dt dx c f ξ : ℂ)`. -/
theorem waveTWOp_coe_eq_neg_shadowTWResidualScalar {l : ℝ} (dt dx c : ℝ)
    {g : AddCircle l → ℝ} {f : ℝ → ℝ} (hg : ∀ ξ : ℝ, g (ξ : AddCircle l) = f ξ) (ξ : ℝ) :
    waveTWOp dt dx c (fun z ↦ (g z : ℂ)) (ξ : AddCircle l) =
      (-(shadowTWResidualScalar (waveQuadLagrangian dt dx) dt dx c f ξ : ℝ) : ℂ) := by
  rw [waveTWOp_def, shadowTWResidualScalar_waveQuad]
  have hp : ((ξ : AddCircle l) + ((c * dt : ℝ) : AddCircle l)) =
      ((ξ + c * dt : ℝ) : AddCircle l) := by rw [← QuotientAddGroup.mk_add]
  have hm : ((ξ : AddCircle l) - ((c * dt : ℝ) : AddCircle l)) =
      ((ξ - c * dt : ℝ) : AddCircle l) := by rw [← QuotientAddGroup.mk_sub]
  have hpx : ((ξ : AddCircle l) + (dx : AddCircle l)) = ((ξ + dx : ℝ) : AddCircle l) := by
    rw [← QuotientAddGroup.mk_add]
  have hmx : ((ξ : AddCircle l) - (dx : AddCircle l)) = ((ξ - dx : ℝ) : AddCircle l) := by
    rw [← QuotientAddGroup.mk_sub]
  rw [hp, hm, hpx, hmx, hg, hg, hg, hg, hg]
  push_cast
  ring

/-- Vanishing of the Banach-dual shadow travelling-wave residual `shadowTWResidual` for
`waveDiscreteLagrangian dt dx (fun q ↦ (1 / 2) * q ^ 2)` on `ℝ` is equivalent to vanishing of
`shadowTWResidualScalar (waveQuadLagrangian dt dx)`. -/
theorem shadowTWResidual_waveDiscreteLagrangian_eq_zero_iff (dt dx c : ℝ) (f : ℝ → ℝ) (ξ : ℝ) :
    shadowTWResidual (waveDiscreteLagrangian dt dx (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2))
        dt dx c f ξ = 0 ↔
      shadowTWResidualScalar (waveQuadLagrangian dt dx) dt dx c f ξ = 0 := by
  rw [← waveQuadLagrangian_eq_waveDiscreteLagrangian dt dx,
    ← shadowTWResidual_apply_one (waveQuadLagrangian dt dx) dt dx c f ξ]
  refine ⟨fun h ↦ by simp [h], fun h ↦ ContinuousLinearMap.ext fun x ↦ ?_⟩
  calc shadowTWResidual (waveQuadLagrangian dt dx) dt dx c f ξ x
      = shadowTWResidual (waveQuadLagrangian dt dx) dt dx c f ξ (x • (1 : ℝ)) := by
          simp [smul_eq_mul]
    _ = x • shadowTWResidual (waveQuadLagrangian dt dx) dt dx c f ξ 1 := map_smul _ x 1
    _ = 0 := by rw [h, smul_zero]

/-- **Non-Resonant Harmonic Uniqueness for `shadowTWResidualScalar`.** Any continuous
`l`-periodic solution `f : ℝ → ℝ` (`l > 0`) of the quadratic discrete wave shadow travelling-wave
equation in a non-resonant wave-speed regime at mode `n₀ : ℕ` is a pure harmonic mode
`harmonicMode l n₀ α β`. -/
theorem eq_harmonicMode_of_shadowTWResidualScalar_wave_eq_zero_of_nonresonant {l : ℝ}
    [Fact (0 < l)] {dt dx c : ℝ} {n₀ : ℕ} {f : ℝ → ℝ}
    (hfcont : Continuous f) (hfper : Function.Periodic f l)
    (hsol : ∀ ξ : ℝ, shadowTWResidualScalar (waveQuadLagrangian dt dx) dt dx c f ξ = 0)
    (hnonres : ∀ k : ℤ, waveDispersionFactor l dt dx c k = 0 → k = (n₀ : ℤ) ∨ k = -(n₀ : ℤ)) :
    ∃ α β : ℝ, ∀ ξ : ℝ, f ξ = harmonicMode l n₀ α β ξ := by
  have hq : IsOpenQuotientMap (QuotientAddGroup.mk : ℝ → AddCircle l) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have hg_cont : Continuous hfper.lift := by
    rw [← hq.continuous_comp_iff]
    simpa [Function.comp_def] using hfcont
  let g : C(AddCircle l, ℝ) := ⟨hfper.lift, hg_cont⟩
  have hwave : ∀ ξ : AddCircle l, waveTWOp dt dx c (fun z ↦ (g z : ℂ)) ξ = 0 := by
    intro ξ
    induction ξ using QuotientAddGroup.induction_on with | H ξ =>
      change waveTWOp dt dx c (fun z ↦ (hfper.lift z : ℂ)) (ξ : AddCircle l) = 0
      rw [waveTWOp_coe_eq_neg_shadowTWResidualScalar dt dx c (f := f) hfper.lift_coe ξ,
        hsol ξ]
      simp
  obtain ⟨α, β, hmode⟩ := eq_harmonicMode_of_waveTWOp_eq_zero_of_nonresonant g hwave hnonres
  exact ⟨α, β, fun ξ ↦ by simpa [g] using (hfper.lift_coe ξ).symm.trans (hmode ξ)⟩

/-- **Non-Resonant Harmonic Uniqueness for `shadowTWResidual` on `waveDiscreteLagrangian`.** Any
continuous `l`-periodic solution `f : ℝ → ℝ` (`l > 0`) of
`shadowTWResidual (waveDiscreteLagrangian dt dx (fun q ↦ (1 / 2) * q ^ 2)) dt dx c f = 0`
under non-resonance at mode `n₀ : ℕ` is a pure harmonic mode `harmonicMode l n₀ α β`. -/
theorem eq_harmonicMode_of_shadowTWResidual_wave_eq_zero_of_nonresonant {l : ℝ}
    [Fact (0 < l)] {dt dx c : ℝ} {n₀ : ℕ} {f : ℝ → ℝ}
    (hfcont : Continuous f) (hfper : Function.Periodic f l)
    (hsol : ∀ ξ : ℝ,
      shadowTWResidual (waveDiscreteLagrangian dt dx (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2))
        dt dx c f ξ = 0)
    (hnonres : ∀ k : ℤ, waveDispersionFactor l dt dx c k = 0 → k = (n₀ : ℤ) ∨ k = -(n₀ : ℤ)) :
    ∃ α β : ℝ, ∀ ξ : ℝ, f ξ = harmonicMode l n₀ α β ξ :=
  eq_harmonicMode_of_shadowTWResidualScalar_wave_eq_zero_of_nonresonant hfcont hfper
    (fun ξ ↦ (shadowTWResidual_waveDiscreteLagrangian_eq_zero_iff dt dx c f ξ).mp (hsol ξ))
    hnonres

/-- **Existence of Real Wave Speed under CFL Condition.** Whenever the right-hand side of the
discrete wave dispersion relation is at least `-1`, there exists a positive real wave speed `c > 0`
solving the cosine dispersion equation (and hence `waveDispersionFactor = 0`). -/
theorem exists_waveSpeed_of_cfl {l dt dx : ℝ} (hl : 0 < l) (hdt : 0 < dt) (hdx : 0 < dx)
    {n : ℤ} (hn : n ≠ 0)
    (hcfl : -1 ≤ 1 - dt ^ 2 / 2 +
      (dt ^ 2 / dx ^ 2) * (Real.cos ((2 * Real.pi * (n : ℝ) / l) * dx) - 1)) :
    ∃ c > 0, Real.cos ((2 * Real.pi * (n : ℝ) / l) * c * dt) =
      1 - dt ^ 2 / 2 + (dt ^ 2 / dx ^ 2) * (Real.cos ((2 * Real.pi * (n : ℝ) / l) * dx) - 1) := by
  set κ : ℝ := 2 * Real.pi * (n : ℝ) / l
  set rhs : ℝ := 1 - dt ^ 2 / 2 + (dt ^ 2 / dx ^ 2) * (Real.cos (κ * dx) - 1)
  have hκne : κ ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)) hl.ne'
  have hκpos : 0 < |κ| := abs_pos.mpr hκne
  have hrhs_lt : rhs < 1 := by
    have hdx2 : 0 < dx ^ 2 := sq_pos_of_pos hdx
    have hprod : (dt ^ 2 / dx ^ 2) * (Real.cos (κ * dx) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg _) hdx2.le)
        (sub_nonpos.mpr (Real.cos_le_one _))
    have hdt2 : 0 < dt ^ 2 / 2 := by positivity
    simp only [rhs]; linarith
  have harccos_pos : 0 < Real.arccos rhs := Real.arccos_pos.mpr hrhs_lt
  refine ⟨Real.arccos rhs / (|κ| * dt), by positivity, ?_⟩
  rw [← Real.cos_abs (κ * (Real.arccos rhs / (|κ| * dt)) * dt),
    show |κ * (Real.arccos rhs / (|κ| * dt)) * dt| = Real.arccos rhs by
      rw [abs_mul, abs_mul, abs_of_pos hdt,
        abs_of_pos (by positivity : 0 < Real.arccos rhs / (|κ| * dt))]
      field_simp [hκpos.ne', hdt.ne'],
    Real.cos_arccos hcfl hrhs_lt.le]

/-- **Reference Wave-Speed Existence at Numerical Mesh Parameters.** For `l = 1`, `dx = 1/20`,
`dt = 1/40`, and fundamental mode `n = 1`, there exists a positive real wave speed `c₁ > 0`
solving the discrete wave dispersion relation. -/
theorem exists_experiment_waveSpeed :
    ∃ c > 0, Real.cos ((2 * Real.pi * ((1 : ℤ) : ℝ) / 1) * c * (1 / 40)) =
      1 - (1 / 40 : ℝ) ^ 2 / 2 +
        ((1 / 40 : ℝ) ^ 2 / (1 / 20 : ℝ) ^ 2) *
          (Real.cos ((2 * Real.pi * ((1 : ℤ) : ℝ) / 1) * (1 / 20)) - 1) := by
  refine exists_waveSpeed_of_cfl (l := 1) (dt := 1 / 40) (dx := 1 / 20) (n := 1)
    (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
  have hcos := Real.neg_one_le_cos ((2 * Real.pi * ((1 : ℤ) : ℝ) / 1) * (1 / 20))
  nlinarith

end WaveDispersion

/-! ### Section 3: Direct 1D Periodic Variational Principle -/
section Variational1D
/-- 1D periodic travelling-wave action `A(f) = ∫_0^l L_d(f(ξ), f(ξ - c Δt), f(ξ + Δx)) dξ`. -/
noncomputable def twAction1D (L_d : ℝ × ℝ × ℝ → ℝ) (l dt dx c : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..l, L_d (f ξ, f (ξ - c * dt), f (ξ + dx))
theorem twAction1D_def (L_d : ℝ × ℝ × ℝ → ℝ) (l dt dx c : ℝ) (f : ℝ → ℝ) :
    twAction1D L_d l dt dx c f = ∫ ξ in (0 : ℝ)..l, L_d (f ξ, f (ξ - c * dt), f (ξ + dx)) := rfl

private lemma slot_deriv_eq_fderiv {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d) (a b c : ℝ) :
    deriv (fun u ↦ L_d (u, b, c)) a = fderiv ℝ L_d (a, b, c) (1, 0, 0) ∧
      deriv (fun u ↦ L_d (a, u, c)) b = fderiv ℝ L_d (a, b, c) (0, 1, 0) ∧
      deriv (fun u ↦ L_d (a, b, u)) c = fderiv ℝ L_d (a, b, c) (0, 0, 1) := by
  have hLd := (hL.differentiable one_ne_zero (a, b, c)).hasFDerivAt
  exact ⟨(hLd.comp_hasDerivAt a
      ((hasDerivAt_id a).prodMk ((hasDerivAt_const a b).prodMk (hasDerivAt_const a c)))).deriv,
    (hLd.comp_hasDerivAt b
      ((hasDerivAt_const b a).prodMk ((hasDerivAt_id b).prodMk (hasDerivAt_const b c)))).deriv,
    (hLd.comp_hasDerivAt c
      ((hasDerivAt_const c a).prodMk ((hasDerivAt_const c b).prodMk (hasDerivAt_id c)))).deriv⟩

private lemma continuous_slot_derivs {L_d : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L_d)
    {dt dx c : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun ξ ↦ deriv (fun u ↦ L_d (u, f (ξ - c * dt), f (ξ + dx))) (f ξ)) ∧
    Continuous (fun ξ ↦ deriv (fun u ↦ L_d (f ξ, u, f (ξ + dx))) (f (ξ - c * dt))) ∧
    Continuous (fun ξ ↦ deriv (fun u ↦ L_d (f ξ, f (ξ - c * dt), u)) (f (ξ + dx))) ∧
    Continuous (fun ξ ↦ deriv (fun u ↦ L_d (f (ξ + c * dt), u, f (ξ + c * dt + dx))) (f ξ)) ∧
    Continuous (fun ξ ↦ deriv (fun u ↦ L_d (f (ξ - dx), f (ξ - c * dt - dx), u)) (f ξ)) := by
  have hγ0 : Continuous (fun ξ : ℝ ↦ (f ξ, f (ξ - c * dt), f (ξ + dx))) :=
    hf.prodMk ((hf.comp (continuous_id.sub continuous_const)).prodMk
      (hf.comp (continuous_id.add continuous_const)))
  have hdf := (hL.continuous_fderiv one_ne_zero).comp hγ0
  have hd1 : Continuous (fun ξ ↦ deriv (fun u ↦ L_d (u, f (ξ - c * dt), f (ξ + dx))) (f ξ)) := by
    simp_rw [fun ξ ↦ (slot_deriv_eq_fderiv hL (f ξ) (f (ξ - c * dt)) (f (ξ + dx))).1]
    exact hdf.clm_apply continuous_const
  have hd2 : Continuous (fun ξ ↦ deriv (fun u ↦ L_d (f ξ, u, f (ξ + dx))) (f (ξ - c * dt))) := by
    simp_rw [fun ξ ↦ (slot_deriv_eq_fderiv hL (f ξ) (f (ξ - c * dt)) (f (ξ + dx))).2.1]
    exact hdf.clm_apply continuous_const
  have hd3 : Continuous (fun ξ ↦ deriv (fun u ↦ L_d (f ξ, f (ξ - c * dt), u)) (f (ξ + dx))) := by
    simp_rw [fun ξ ↦ (slot_deriv_eq_fderiv hL (f ξ) (f (ξ - c * dt)) (f (ξ + dx))).2.2]
    exact hdf.clm_apply continuous_const
  have hc2 : Continuous (fun ξ ↦
      deriv (fun u ↦ L_d (f (ξ + c * dt), u, f (ξ + c * dt + dx))) (f ξ)) := by
    rw [show (fun ξ ↦ deriv (fun u ↦ L_d (f (ξ + c * dt), u, f (ξ + c * dt + dx))) (f ξ)) =
      fun ξ ↦ deriv (fun u ↦ L_d (f (ξ + c * dt), u, f ((ξ + c * dt) + dx)))
        (f ((ξ + c * dt) - c * dt)) by funext ξ; simp only [add_sub_cancel_right]]
    exact hd2.comp (continuous_id.add (continuous_const (y := c * dt)))
  have hc3 : Continuous (fun ξ ↦
      deriv (fun u ↦ L_d (f (ξ - dx), f (ξ - c * dt - dx), u)) (f ξ)) := by
    rw [show (fun ξ ↦ deriv (fun u ↦ L_d (f (ξ - dx), f (ξ - c * dt - dx), u)) (f ξ)) =
      fun ξ ↦ deriv (fun u ↦ L_d (f (ξ - dx), f ((ξ - dx) - c * dt), u))
        (f ((ξ - dx) + dx)) by
      funext ξ; rw [show ξ - dx - c * dt = ξ - c * dt - dx by ring]; simp only [sub_add_cancel]]
    exact hd3.comp (continuous_id.sub (continuous_const (y := dx)))
  exact ⟨hd1, hd2, hd3, hc2, hc3⟩

/-- **First Variation Formula for `twAction1D`.** For a `C^1` discrete Lagrangian `L_d` and
continuous `l`-periodic functions `f, δf : ℝ → ℝ`, the directional derivative of `twAction1D` at
`f` along `δf` equals `∫_0^l shadowTWResidualScalar L_d dt dx c f ξ * δf ξ dξ`. -/
theorem hasDerivAt_twAction1D {L_d : ℝ × ℝ × ℝ → ℝ} {l dt dx c : ℝ}
    (hL : ContDiff ℝ 1 L_d) {f δf : ℝ → ℝ}
    (hf : Continuous f) (hfper : Function.Periodic f l)
    (hδf : Continuous δf) (hδfper : Function.Periodic δf l) :
    HasDerivAt (fun ε : ℝ ↦ twAction1D L_d l dt dx c (fun ξ ↦ f ξ + ε * δf ξ))
      (∫ ξ in (0 : ℝ)..l, shadowTWResidualScalar L_d dt dx c f ξ * δf ξ) 0 := by
  let γ : ℝ → ℝ → ℝ × ℝ × ℝ := fun ε ξ ↦
    (f ξ + ε * δf ξ, f (ξ - c * dt) + ε * δf (ξ - c * dt), f (ξ + dx) + ε * δf (ξ + dx))
  let F : ℝ → ℝ → ℝ := fun ε ξ ↦ L_d (γ ε ξ)
  let F' : ℝ → ℝ → ℝ := fun ε ξ ↦
    fderiv ℝ L_d (γ ε ξ) (δf ξ, δf (ξ - c * dt), δf (ξ + dx))
  have hγ_cont : Continuous (fun p : ℝ × ℝ ↦ γ p.1 p.2) :=
    ((hf.comp continuous_snd).add (continuous_fst.mul (hδf.comp continuous_snd))).prodMk
      (((hf.comp (continuous_snd.sub continuous_const)).add
        (continuous_fst.mul (hδf.comp (continuous_snd.sub continuous_const)))).prodMk
      ((hf.comp (continuous_snd.add continuous_const)).add
        (continuous_fst.mul (hδf.comp (continuous_snd.add continuous_const)))))
  have hF_cont : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2) := hL.continuous.comp hγ_cont
  have hF'_cont : Continuous (fun p : ℝ × ℝ ↦ F' p.1 p.2) :=
    ((hL.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply
      ((hδf.comp continuous_snd).prodMk
        ((hδf.comp (continuous_snd.sub continuous_const)).prodMk
          (hδf.comp (continuous_snd.add continuous_const))))
  have hlin : ∀ (a b ε : ℝ), HasDerivAt (fun s : ℝ ↦ a + s * b) b ε := fun a b ε ↦
    (((hasDerivAt_const ε a).add ((hasDerivAt_id' ε).mul_const b))).congr_deriv (by ring)
  have hF_deriv : ∀ ε ξ : ℝ, HasDerivAt (fun s ↦ F s ξ) (F' ε ξ) ε := fun ε ξ ↦
    ((hL.differentiable one_ne_zero (γ ε ξ)).hasFDerivAt).comp_hasDerivAt ε
      ((hlin (f ξ) (δf ξ) ε).prodMk ((hlin (f (ξ - c * dt)) (δf (ξ - c * dt)) ε).prodMk
        (hlin (f (ξ + dx)) (δf (ξ + dx)) ε)))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) l) hF'_cont.continuousOn
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := l) (x₀ := 0) (s := Set.Icc (-1 : ℝ) 1)
    (F := F) (F' := F') (bound := fun _ ↦ M)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun ε ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 l)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun ξ hξ ε hε ↦ hM (ε, ξ) ⟨hε, Set.uIoc_subset_uIcc hξ⟩)
    intervalIntegrable_const (ae_of_all _ fun ξ _ ε _ ↦ hF_deriv ε ξ)).2
  have hsplit : ∀ ξ : ℝ, F' 0 ξ =
      deriv (fun u ↦ L_d (u, f (ξ - c * dt), f (ξ + dx))) (f ξ) * δf ξ +
        deriv (fun u ↦ L_d (f ξ, u, f (ξ + dx))) (f (ξ - c * dt)) * δf (ξ - c * dt) +
        deriv (fun u ↦ L_d (f ξ, f (ξ - c * dt), u)) (f (ξ + dx)) * δf (ξ + dx) := fun ξ ↦ by
    obtain ⟨h1, h2, h3⟩ := slot_deriv_eq_fderiv hL (f ξ) (f (ξ - c * dt)) (f (ξ + dx))
    change fderiv ℝ L_d (γ 0 ξ) (δf ξ, δf (ξ - c * dt), δf (ξ + dx)) = _
    rw [show γ 0 ξ = (f ξ, f (ξ - c * dt), f (ξ + dx)) by simp [γ],
      show (δf ξ, δf (ξ - c * dt), δf (ξ + dx)) =
        δf ξ • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + δf (ξ - c * dt) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
          δf (ξ + dx) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_add, map_smul, map_smul, map_smul, ← h1, ← h2, ← h3]
    simp only [smul_eq_mul]; ring
  obtain ⟨hcont_d1, hcont_d2, hcont_d3, hc2, hc3⟩ :=
    continuous_slot_derivs (dt := dt) (dx := dx) (c := c) hL hf
  have hi1 := (hcont_d1.mul hδf).intervalIntegrable (μ := volume) 0 l
  have hi2 := (hcont_d2.mul
    (hδf.comp (continuous_id.sub (continuous_const (y := c * dt))))).intervalIntegrable
      (μ := volume) 0 l
  have hi3 := (hcont_d3.mul
    (hδf.comp (continuous_id.add (continuous_const (y := dx))))).intervalIntegrable
      (μ := volume) 0 l
  have hi2' := (hc2.mul hδf).intervalIntegrable (μ := volume) 0 l
  have hi3' := (hc3.mul hδf).intervalIntegrable (μ := volume) 0 l
  have hshift : ∀ (h : ℝ) (g : ℝ → ℝ), Function.Periodic g l →
      ∫ ξ in (0 : ℝ)..l, g (ξ + h) = ∫ ξ in (0 : ℝ)..l, g ξ := fun h g hg ↦ by
    rw [intervalIntegral.integral_comp_add_right g h, zero_add]
    have hp := hg.intervalIntegral_add_eq h 0
    rw [show h + l = l + h by ring] at hp; simpa only [zero_add] using hp
  let g₂ : ℝ → ℝ := fun ξ ↦
    deriv (fun u ↦ L_d (f (ξ + c * dt), u, f (ξ + c * dt + dx))) (f ξ) * δf ξ
  have hg₂_per : Function.Periodic g₂ l := fun ξ ↦ by
    simp only [g₂]
    rw [show ξ + l + c * dt + dx = (ξ + c * dt + dx) + l by ring,
      show ξ + l + c * dt = (ξ + c * dt) + l by ring, hfper, hfper, hfper, hδfper]
  have hshift2 : ∫ ξ in (0 : ℝ)..l,
      deriv (fun u ↦ L_d (f ξ, u, f (ξ + dx))) (f (ξ - c * dt)) * δf (ξ - c * dt) =
      ∫ ξ in (0 : ℝ)..l, g₂ ξ := by
    simp_rw [show ∀ ξ : ℝ,
      deriv (fun u ↦ L_d (f ξ, u, f (ξ + dx))) (f (ξ - c * dt)) * δf (ξ - c * dt) =
        g₂ (ξ + -(c * dt)) from fun ξ ↦ by simp only [g₂, ← sub_eq_add_neg, sub_add_cancel]]
    exact hshift (-(c * dt)) g₂ hg₂_per
  let g₃ : ℝ → ℝ := fun ξ ↦
    deriv (fun u ↦ L_d (f (ξ - dx), f (ξ - c * dt - dx), u)) (f ξ) * δf ξ
  have hg₃_per : Function.Periodic g₃ l := fun ξ ↦ by
    simp only [g₃]
    rw [show ξ + l - c * dt - dx = (ξ - c * dt - dx) + l by ring,
      show ξ + l - dx = (ξ - dx) + l by ring, hfper, hfper, hfper, hδfper]
  have hshift3 : ∫ ξ in (0 : ℝ)..l,
      deriv (fun u ↦ L_d (f ξ, f (ξ - c * dt), u)) (f (ξ + dx)) * δf (ξ + dx) =
      ∫ ξ in (0 : ℝ)..l, g₃ ξ := by
    simp_rw [show ∀ ξ : ℝ,
      deriv (fun u ↦ L_d (f ξ, f (ξ - c * dt), u)) (f (ξ + dx)) * δf (ξ + dx) =
        g₃ (ξ + dx) from fun ξ ↦ by
      simp only [g₃, add_sub_cancel_right, show ξ + dx - c * dt - dx = ξ - c * dt by ring]]
    exact hshift dx g₃ hg₃_per
  have ha1 := intervalIntegral.integral_add (hi1.add hi2) hi3
  have ha2 := intervalIntegral.integral_add hi1 hi2
  have ha3 := intervalIntegral.integral_add hi1 hi2'
  have ha4 := intervalIntegral.integral_add (hi1.add hi2') hi3'
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, Pi.sub_apply, id_eq]
    at ha1 ha2 ha3 ha4
  have hint_eq : ∫ ξ in (0 : ℝ)..l, F' 0 ξ =
      ∫ ξ in (0 : ℝ)..l, shadowTWResidualScalar L_d dt dx c f ξ * δf ξ := by
    simp_rw [hsplit]
    rw [ha1, ha2, hshift2, hshift3, ← ha3, ← ha4]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by
      rw [shadowTWResidualScalar_def]; ring
  rwa [← hint_eq]

/-- **Direct 1D Periodic Variational Characterization.** For a `C^1` discrete Lagrangian `L_d` and
a continuous `l`-periodic profile `f` (`l > 0`), `f` is a stationary point of `twAction1D` with
respect to all continuous `l`-periodic variations `δf` if and only if
`shadowTWResidualScalar L_d dt dx c f ξ = 0` for all `ξ : ℝ`. -/
theorem twAction1D_stationary_iff {L_d : ℝ × ℝ × ℝ → ℝ} {l dt dx c : ℝ}
    (hl : 0 < l) (hL : ContDiff ℝ 1 L_d) {f : ℝ → ℝ}
    (hf : Continuous f) (hfper : Function.Periodic f l) :
    (∀ δf : ℝ → ℝ, Continuous δf → Function.Periodic δf l →
      HasDerivAt (fun ε : ℝ ↦ twAction1D L_d l dt dx c (fun ξ ↦ f ξ + ε * δf ξ)) 0 0) ↔
      ∀ ξ : ℝ, shadowTWResidualScalar L_d dt dx c f ξ = 0 := by
  refine ⟨fun hstat ξ₀ ↦ ?_, fun hsol δf hδf hδfper ↦ ?_⟩
  · let r : ℝ → ℝ := shadowTWResidualScalar L_d dt dx c f
    obtain ⟨hd1, _, _, hc2, hc3⟩ := continuous_slot_derivs (dt := dt) (dx := dx) (c := c) hL hf
    have hr_cont : Continuous r := (hd1.add hc2).add hc3
    have hr_per : Function.Periodic r l := fun ξ ↦ by
      simp only [r, shadowTWResidualScalar_def]
      rw [show ξ + l + c * dt + dx = (ξ + c * dt + dx) + l by ring,
        show ξ + l - c * dt - dx = (ξ - c * dt - dx) + l by ring,
        show ξ + l - c * dt = (ξ - c * dt) + l by ring,
        show ξ + l + dx = (ξ + dx) + l by ring,
        show ξ + l + c * dt = (ξ + c * dt) + l by ring,
        show ξ + l - dx = (ξ - dx) + l by ring,
        hfper, hfper, hfper, hfper, hfper, hfper, hfper]
    have hint0 : ∫ y in (0 : ℝ)..l, r y * r y = 0 :=
      (hasDerivAt_twAction1D (dt := dt) (dx := dx) (c := c) hL hf hfper hr_cont hr_per).unique
        (hstat r hr_cont hr_per)
    change r ξ₀ = 0; by_contra hne
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hr_cont.mul hr_cont).continuousAt.eventually (lt_mem_nhds (mul_self_pos.mpr hne)))
    let δ' : ℝ := min (δ / 2) (l / 2)
    have hδ'pos : 0 < δ' := lt_min (by positivity) (by positivity)
    have hint_shift : ∫ y in ξ₀ - δ'..ξ₀ - δ' + l, r y * r y = 0 := by
      have hper_sq : Function.Periodic (fun y ↦ r y * r y) l := fun y ↦ by simp [hr_per y]
      rw [hper_sq.intervalIntegral_add_eq (ξ₀ - δ') 0, zero_add, hint0]
    have hsplit_int := intervalIntegral.integral_add_adjacent_intervals
      (f := fun y ↦ r y * r y) (a := ξ₀ - δ') (b := ξ₀ + δ') (c := ξ₀ - δ' + l) (μ := volume)
      ((hr_cont.mul hr_cont).intervalIntegrable (μ := volume) _ _)
      ((hr_cont.mul hr_cont).intervalIntegrable (μ := volume) _ _)
    have hpos_left : 0 < ∫ y in ξ₀ - δ'..ξ₀ + δ', r y * r y := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hr_cont.mul hr_cont).intervalIntegrable (μ := volume) _ _) (fun y hy ↦ hball ?_)
        (by linarith)
      rw [Real.dist_eq, abs_lt]
      have hle : δ' ≤ δ / 2 := min_le_left _ _
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hnonneg_right : 0 ≤ ∫ y in ξ₀ + δ'..ξ₀ - δ' + l, r y * r y :=
      intervalIntegral.integral_nonneg (by have : δ' ≤ l / 2 := min_le_right _ _; linarith)
        fun y _ ↦ mul_self_nonneg (r y)
    linarith
  · have hd := hasDerivAt_twAction1D (dt := dt) (dx := dx) (c := c) hL hf hfper hδf hδfper
    rwa [show (∫ ξ in (0 : ℝ)..l, shadowTWResidualScalar L_d dt dx c f ξ * δf ξ) = 0 by
      simp [hsol]] at hd

end Variational1D

/-! ### Section 4: Travelling Wave Detection Loss and Swapped Space-Time Grid Counterexample -/

section DetectionLossNorm
variable {E : Type*} [NormedAddCommGroup E]
/-- Squared discrete `l^2` norm `‖U‖_{l^2}^2 = ∑_{i, j} ‖U i j‖^2` on `Fin (N + 1) × ZMod M`. -/
def l2NormSq {N M : ℕ} [NeZero M] (U : Fin (N + 1) → ZMod M → E) : ℝ :=
  ∑ i : Fin (N + 1), ∑ j : ZMod M, ‖U i j‖ ^ 2
theorem l2NormSq_def {N M : ℕ} [NeZero M] (U : Fin (N + 1) → ZMod M → E) :
    l2NormSq U = ∑ i : Fin (N + 1), ∑ j : ZMod M, ‖U i j‖ ^ 2 := rfl
/-- The regularisation term `exp(-100 ‖U‖_{l^2}^2)` penalising trivial zero solutions. -/
noncomputable def lossTWReg {N M : ℕ} [NeZero M] (U : Fin (N + 1) → ZMod M → E) : ℝ :=
  Real.exp (-100 * l2NormSq U)
theorem lossTWReg_def {N M : ℕ} [NeZero M] (U : Fin (N + 1) → ZMod M → E) :
    lossTWReg U = Real.exp (-100 * l2NormSq U) := rfl
/-- `lossTWReg` is strictly positive. -/
theorem lossTWReg_pos {N M : ℕ} [NeZero M] (U : Fin (N + 1) → ZMod M → E) : 0 < lossTWReg U :=
  Real.exp_pos _
@[simp, grind =]
theorem lossTWReg_zero {N M : ℕ} [NeZero M] : lossTWReg (0 : Fin (N + 1) → ZMod M → E) = 1 := by
  simp [lossTWReg_def, l2NormSq_def]

/-- `lossTWReg` is strictly less than `1` for every nonzero mesh field `U`. -/
theorem lossTWReg_lt_one_of_ne_zero {N M : ℕ} [NeZero M] {U : Fin (N + 1) → ZMod M → E}
    (hU : U ≠ 0) : lossTWReg U < 1 := by
  rw [lossTWReg_def, Real.exp_lt_one_iff]
  have hex : ∃ i : Fin (N + 1), ∃ j : ZMod M, U i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hU (funext fun i ↦ funext fun j ↦ hall i j)
  obtain ⟨i₀, j₀, hij⟩ := hex
  have hpos : 0 < l2NormSq U := by
    rw [l2NormSq_def]
    exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨j₀, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hij)⟩⟩
  linarith

end DetectionLossNorm

section DetectionLoss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Repaired travelling wave detection loss `ℓ_TW(c, f)` using `sampleTravellingWave dt dx c f`. -/
noncomputable def lossTW {N M : ℕ} [NeZero M] (L_d : E × E × E → ℝ) (dt dx c : ℝ) (f : ℝ → E) :
    ℝ :=
  ∑ i : Fin (N + 1),
    if h : 0 < i.1 ∧ i.1 < N then
      ∑ j : ZMod M, ‖discreteEL L_d (sampleTravellingWave dt dx c f) i h.1 h.2 j‖ ^ 2
    else 0

theorem lossTW_def {N M : ℕ} [NeZero M] (L_d : E × E × E → ℝ) (dt dx c : ℝ) (f : ℝ → E) :
    lossTW (N := N) (M := M) L_d dt dx c f =
      ∑ i : Fin (N + 1),
        if h : 0 < i.1 ∧ i.1 < N then
          ∑ j : ZMod M, ‖discreteEL L_d (sampleTravellingWave dt dx c f) i h.1 h.2 j‖ ^ 2
        else 0 := rfl

/-- `lossTW` is always nonnegative. -/
theorem lossTW_nonneg {N M : ℕ} [NeZero M] (L_d : E × E × E → ℝ) (dt dx c : ℝ) (f : ℝ → E) :
    0 ≤ lossTW (N := N) (M := M) L_d dt dx c f := by
  rw [lossTW_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact le_rfl

/-- If `f` is an `l`-periodic exact shadow travelling wave, then `lossTW` vanishes identically. -/
theorem lossTW_eq_zero_of_shadowTWResidual_eq_zero {N M : ℕ} [NeZero M]
    (L_d : E × E × E → ℝ) {l dt dx c : ℝ} {f : ℝ → E}
    (hf : Function.Periodic f l) (hM : (M : ℝ) * dx = l)
    (hsol : ∀ ξ, shadowTWResidual L_d dt dx c f ξ = 0) :
    lossTW (N := N) (M := M) L_d dt dx c f = 0 := by
  rw [lossTW_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with h
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [discreteEL_sampleTravellingWave_eq_zero L_d hf hM hsol i h.1 h.2 j, norm_zero,
      zero_pow two_ne_zero]
  · rfl

/-- **Counterexample for the Swapped Space-Time Travelling-Wave Grid.** At `l = 1`, `M = 2`,
`N = 2`, `dx = 1/2`, `dt = 1/4`, with exact `1`-periodic shadow travelling wave
`f(ξ) = sin(2 π ξ)` and speed `c > 0` solving the cosine dispersion equation, the swapped formula
`U_swap(i, j) = f(i Δt - c j Δx)` violates both spatial periodicity and the discrete wave
Euler--Lagrange residual at `(i, j) = (1, 0)`. -/
theorem exists_swapped_twGrid_not_periodic_and_not_del :
    ∃ (c : ℝ) (f : ℝ → ℝ), c > 0 ∧ Function.Periodic f 1 ∧
      (∀ ξ : ℝ,
        shadowTWResidualScalar (waveQuadLagrangian (1 / 4) (1 / 2)) (1 / 4) (1 / 2) c f ξ = 0) ∧
      f (0 * (1 / 4 : ℝ) - c * (2 : ℝ) * (1 / 2)) ≠ f (0 * (1 / 4 : ℝ) - c * (0 : ℝ) * (1 / 2)) ∧
      let Uswap : ℕ → ℤ → ℝ := fun i j ↦ f ((i : ℝ) * (1 / 4) - c * (j : ℝ) * (1 / 2))
      (Uswap 0 0 - 2 * Uswap 1 0 + Uswap 2 0) / (1 / 4 : ℝ) ^ 2 -
        (Uswap 1 (-1) - 2 * Uswap 1 0 + Uswap 1 1) / (1 / 2 : ℝ) ^ 2 + Uswap 1 0 ≠ 0 := by
  have hpi : Real.cos ((2 * Real.pi * ((1 : ℤ) : ℝ) / 1) * (1 / 2)) = -1 := by
    rw [show (2 * Real.pi * ((1 : ℤ) : ℝ) / 1) * (1 / 2) = Real.pi by ring, Real.cos_pi]
  obtain ⟨c, hcpos, hdisp⟩ := exists_waveSpeed_of_cfl (l := 1) (dt := 1 / 4) (dx := 1 / 2) (n := 1)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by rw [hpi]; norm_num)
  have hcos_val : Real.cos (2 * Real.pi * c * (1 / 4)) = 15 / 32 := by
    rw [show (2 * Real.pi * ((1 : ℤ) : ℝ) / 1) * c * (1 / 4) = 2 * Real.pi * c * (1 / 4) by ring,
      hpi] at hdisp; linarith
  have hcos_half : Real.cos (Real.pi * c) = -574 / 1024 := by
    rw [show Real.pi * c = 2 * (2 * Real.pi * c * (1 / 4)) by ring, Real.cos_two_mul, hcos_val]
    norm_num
  let f : ℝ → ℝ := harmonicMode 1 1 1 0
  have hf_eq : ∀ ξ : ℝ, f ξ = Real.sin (2 * Real.pi * ξ) := fun ξ ↦ by simp [f, harmonicMode_def]
  refine ⟨c, f, hcpos, periodic_harmonicMode one_ne_zero 1 1 0,
    (shadowTWResidualScalar_wave_harmonicMode_eq_zero_iff (l := 1) (dt := 1 / 4) (dx := 1 / 2)
      (c := c) (n := 1) (α := 1) (β := 0) one_ne_zero (by norm_num) (by norm_num)
      (Or.inl ⟨by decide, Or.inl one_ne_zero⟩)).mpr hdisp, ?_, ?_⟩
  · rw [hf_eq, hf_eq,
      show 2 * Real.pi * (0 * (1 / 4 : ℝ) - c * (2 : ℝ) * (1 / 2)) = -(2 * Real.pi * c) by ring,
      show 2 * Real.pi * (0 * (1 / 4 : ℝ) - c * (0 : ℝ) * (1 / 2)) = 0 by ring,
      Real.sin_neg, Real.sin_zero]
    intro hsin0
    have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * c)
    rw [neg_eq_zero.mp hsin0, show 2 * Real.pi * c = 2 * (Real.pi * c) by ring,
      Real.cos_two_mul, hcos_half] at hsq; norm_num at hsq
  · dsimp only; simp only [hf_eq]
    rw [show 2 * Real.pi * (((0 : ℕ) : ℝ) * (1 / 4) - c * ((0 : ℤ) : ℝ) * (1 / 2)) = 0 by
          push_cast; ring,
        show 2 * Real.pi * (((1 : ℕ) : ℝ) * (1 / 4) - c * ((0 : ℤ) : ℝ) * (1 / 2)) =
          Real.pi / 2 by push_cast; ring,
        show 2 * Real.pi * (((2 : ℕ) : ℝ) * (1 / 4) - c * ((0 : ℤ) : ℝ) * (1 / 2)) =
          Real.pi by push_cast; ring,
        show 2 * Real.pi * (((1 : ℕ) : ℝ) * (1 / 4) - c * ((-1 : ℤ) : ℝ) * (1 / 2)) =
          Real.pi / 2 + Real.pi * c by push_cast; ring,
        show 2 * Real.pi * (((1 : ℕ) : ℝ) * (1 / 4) - c * ((1 : ℤ) : ℝ) * (1 / 2)) =
          Real.pi / 2 - Real.pi * c by push_cast; ring,
        Real.sin_zero, Real.sin_pi_div_two, Real.sin_pi, Real.sin_add, Real.sin_sub,
        Real.sin_pi_div_two, Real.cos_pi_div_two, hcos_half]
    norm_num

/-- Discrete Fourier frequency index set `{-⌊(M - 1)/2⌋, …, ⌊M/2⌋}` of cardinality `M`. -/
def fourierIndexSet (M : ℕ) : Finset ℤ :=
  Finset.Icc (-(↑((M - 1) / 2) : ℤ)) (↑(M / 2) : ℤ)

theorem fourierIndexSet_def (M : ℕ) :
    fourierIndexSet M = Finset.Icc (-(↑((M - 1) / 2) : ℤ)) (↑(M / 2) : ℤ) := rfl

/-- For `M ≥ 1`, `fourierIndexSet M` has exact cardinality `M`. -/
theorem card_fourierIndexSet {M : ℕ} (hM : 1 ≤ M) : (fourierIndexSet M).card = M := by
  rw [fourierIndexSet_def, Int.card_Icc]
  omega

/-- Complex-valued symmetric discrete Fourier series ansatz
`∑_{m = -⌊(M - 1)/2⌋}^{⌊M/2⌋} \hat{f}_{|m|} exp(m (2πi / l) ξ)`. -/
noncomputable def fourierSeriesAnsatzComplex (M : ℕ) (l : ℝ) (fHat : ℕ → ℝ) (ξ : ℝ) : ℂ :=
  ∑ m ∈ fourierIndexSet M,
    (fHat m.natAbs : ℂ) * Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I / (l : ℂ)) * (ξ : ℂ))

theorem fourierSeriesAnsatzComplex_def (M : ℕ) (l : ℝ) (fHat : ℕ → ℝ) (ξ : ℝ) :
    fourierSeriesAnsatzComplex M l fHat ξ =
      ∑ m ∈ fourierIndexSet M,
        (fHat m.natAbs : ℂ) *
          Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I / (l : ℂ)) * (ξ : ℂ)) := rfl

/-- Real-valued discrete Fourier series ansatz taking the real part of
`fourierSeriesAnsatzComplex`. -/
noncomputable def fourierSeriesAnsatz (M : ℕ) (l : ℝ) (fHat : ℕ → ℝ) (ξ : ℝ) : ℝ :=
  (fourierSeriesAnsatzComplex M l fHat ξ).re

theorem fourierSeriesAnsatz_def (M : ℕ) (l : ℝ) (fHat : ℕ → ℝ) (ξ : ℝ) :
    fourierSeriesAnsatz M l fHat ξ = (fourierSeriesAnsatzComplex M l fHat ξ).re := rfl

/-- For `l ≠ 0`, `fourierSeriesAnsatz M l fHat` is `l`-periodic. -/
theorem periodic_fourierSeriesAnsatz {M : ℕ} {l : ℝ} (hl : l ≠ 0) (fHat : ℕ → ℝ) :
    Function.Periodic (fourierSeriesAnsatz M l fHat) l := fun ξ ↦ by
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  simp only [fourierSeriesAnsatz_def, fourierSeriesAnsatzComplex_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  have hexp :
      (m : ℂ) * (2 * Real.pi * Complex.I / (l : ℂ)) * ((ξ + l : ℝ) : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I / (l : ℂ)) * (ξ : ℂ) +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hlC]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `fourierSeriesAnsatz M l fHat` is continuous on `ℝ`. -/
theorem continuous_fourierSeriesAnsatz (M : ℕ) (l : ℝ) (fHat : ℕ → ℝ) :
    Continuous (fourierSeriesAnsatz M l fHat) := by
  unfold fourierSeriesAnsatz fourierSeriesAnsatzComplex
  fun_prop

/-- A symmetric single-mode coefficient vector `fHat m = if m = n then β / 2 else 0` with
`1 ≤ n ≤ (M - 1) / 2` recovers the pure cosine harmonic mode `harmonicMode l n 0 β`. -/
theorem fourierSeriesAnsatz_single_cos_mode {M n : ℕ} (hM : 3 ≤ M) (hn1 : 1 ≤ n)
    (hn2 : n ≤ (M - 1) / 2) (l β ξ : ℝ) :
    fourierSeriesAnsatz M l (fun m ↦ if m = n then β / 2 else 0) ξ =
      harmonicMode l n 0 β ξ := by
  have hsub : ({(n : ℤ), -(n : ℤ)} : Finset ℤ) ⊆ fourierIndexSet M := by
    intro m hm
    rw [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [fourierIndexSet_def, Finset.mem_Icc]
    rcases hm with rfl | rfl <;> omega
  have hne : (n : ℤ) ≠ -(n : ℤ) := by omega
  have hsum :
      fourierSeriesAnsatzComplex M l (fun m ↦ if m = n then β / 2 else 0) ξ =
        ((β / 2 : ℝ) : ℂ) *
            Complex.exp (((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (l : ℂ)) * (ξ : ℂ)) +
          ((β / 2 : ℝ) : ℂ) *
            Complex.exp ((-(n : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (l : ℂ)) * (ξ : ℂ)) := by
    rw [fourierSeriesAnsatzComplex_def, ← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]
      simp
    · intro m _ hm_not
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
      have hnat : m.natAbs ≠ n := by
        intro h
        rcases Int.natAbs_eq_iff.mp h with rfl | rfl
        · exact hm_not.1 rfl
        · exact hm_not.2 rfl
      simp [hnat]
  set θ : ℝ := (2 * Real.pi * ((n : ℤ) : ℝ) / l) * ξ
  have harg_pos :
      ((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (l : ℂ)) * (ξ : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  have harg_neg :
      (-(n : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (l : ℂ)) * (ξ : ℂ) =
        ((-θ : ℝ) : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  rw [fourierSeriesAnsatz_def, hsum, harg_pos, harg_neg, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    harmonicMode_def]
  simp only [θ]
  ring

/-- Travelling wave detection loss `ℓ_TW(c, \hat{f})` evaluated on the discrete Fourier ansatz. -/
noncomputable def lossTWFourier {N M : ℕ} [NeZero M] (L_d : ℝ × ℝ × ℝ → ℝ) (l dt dx c : ℝ)
    (fHat : ℕ → ℝ) : ℝ :=
  lossTW (N := N) (M := M) L_d dt dx c (fourierSeriesAnsatz M l fHat)

theorem lossTWFourier_def {N M : ℕ} [NeZero M] (L_d : ℝ × ℝ × ℝ → ℝ) (l dt dx c : ℝ)
    (fHat : ℕ → ℝ) :
    lossTWFourier (N := N) (M := M) L_d l dt dx c fHat =
      lossTW (N := N) (M := M) L_d dt dx c (fourierSeriesAnsatz M l fHat) := rfl

/-- Regularisation loss `ℓ_TW^{reg}(c, \hat{f})` evaluated on the discrete Fourier ansatz. -/
noncomputable def lossTWRegFourier {N M : ℕ} [NeZero M] (l dt dx c : ℝ) (fHat : ℕ → ℝ) : ℝ :=
  lossTWReg (sampleTravellingWave (N := N) (M := M) dt dx c (fourierSeriesAnsatz M l fHat))

theorem lossTWRegFourier_def {N M : ℕ} [NeZero M] (l dt dx c : ℝ) (fHat : ℕ → ℝ) :
    lossTWRegFourier (N := N) (M := M) l dt dx c fHat =
      lossTWReg (sampleTravellingWave (N := N) (M := M) dt dx c (fourierSeriesAnsatz M l fHat)) :=
  rfl

/-- Combined travelling wave detection objective `ℓ_TW(c, \hat{f}) + ℓ_TW^{reg}(c, \hat{f})`. -/
noncomputable def totalLossTWFourier {N M : ℕ} [NeZero M] (L_d : ℝ × ℝ × ℝ → ℝ) (l dt dx c : ℝ)
    (fHat : ℕ → ℝ) : ℝ :=
  lossTWFourier (N := N) (M := M) L_d l dt dx c fHat +
    lossTWRegFourier (N := N) (M := M) l dt dx c fHat

theorem totalLossTWFourier_def {N M : ℕ} [NeZero M] (L_d : ℝ × ℝ × ℝ → ℝ) (l dt dx c : ℝ)
    (fHat : ℕ → ℝ) :
    totalLossTWFourier (N := N) (M := M) L_d l dt dx c fHat =
      lossTWFourier (N := N) (M := M) L_d l dt dx c fHat +
        lossTWRegFourier (N := N) (M := M) l dt dx c fHat := rfl

/-- For the discrete wave equation with quadratic potential `V(q) = (1 / 2) q^2`, if `c` solves
the cosine dispersion relation at mode `n = 1` and `fHat` selects mode `1` with amplitude `1`,
then the parameterized detection loss `lossTWFourier` vanishes identically while the
regularisation term `lossTWRegFourier` is strictly less than `1`. -/
theorem lossTWFourier_wave_eq_zero_of_dispersion {N M : ℕ} [NeZero M] {l dt dx c : ℝ}
    (hM_dx : (M : ℝ) * dx = l) (hM : 3 ≤ M) (hl : l ≠ 0) (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (hdisp : Real.cos ((2 * Real.pi / l) * c * dt) =
      1 - dt ^ 2 / 2 + (dt ^ 2 / dx ^ 2) * (Real.cos ((2 * Real.pi / l) * dx) - 1)) :
    let fHat : ℕ → ℝ := fun m ↦ if m = 1 then (1 / 2 : ℝ) else 0
    lossTWFourier (N := N) (M := M) (waveDiscreteLagrangian dt dx (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2))
        l dt dx c fHat = 0 ∧
      lossTWRegFourier (N := N) (M := M) l dt dx c fHat < 1 := by
  intro fHat
  have hf_eq : fourierSeriesAnsatz M l fHat = harmonicMode l 1 0 1 :=
    funext fun ξ ↦ fourierSeriesAnsatz_single_cos_mode hM le_rfl (by omega) l 1 ξ
  have hdisp1 : Real.cos ((2 * Real.pi * ((1 : ℤ) : ℝ) / l) * c * dt) =
      1 - dt ^ 2 / 2 +
        (dt ^ 2 / dx ^ 2) * (Real.cos ((2 * Real.pi * ((1 : ℤ) : ℝ) / l) * dx) - 1) := by
    simpa [Int.cast_one, mul_one] using hdisp
  have hsol_scalar : ∀ ξ : ℝ,
      shadowTWResidualScalar (waveQuadLagrangian dt dx) dt dx c (harmonicMode l 1 0 1) ξ = 0 :=
    (shadowTWResidualScalar_wave_harmonicMode_eq_zero_iff hl hdt hdx
      (Or.inl ⟨by decide, Or.inr one_ne_zero⟩)).mpr hdisp1
  have hsol : ∀ ξ : ℝ,
      shadowTWResidual (waveDiscreteLagrangian dt dx (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2))
        dt dx c (fourierSeriesAnsatz M l fHat) ξ = 0 := by
    intro ξ
    rw [hf_eq, ← waveQuadLagrangian_eq_waveDiscreteLagrangian]
    ext
    rw [zero_apply, shadowTWResidual_apply_one, hsol_scalar]
  refine ⟨?_, ?_⟩
  · rw [lossTWFourier_def]
    exact lossTW_eq_zero_of_shadowTWResidual_eq_zero _
      (periodic_fourierSeriesAnsatz hl fHat) hM_dx hsol
  · rw [lossTWRegFourier_def]
    refine lossTWReg_lt_one_of_ne_zero fun hU ↦ ?_
    have h00 := congrFun (congrFun hU 0) 0
    rw [sampleTravellingWave_def, hf_eq, harmonicMode_def] at h00
    simp at h00

end DetectionLoss

end Papers.arxiv_2302_08232
