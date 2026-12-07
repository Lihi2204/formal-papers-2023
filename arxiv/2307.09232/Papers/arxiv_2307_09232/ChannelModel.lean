module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Qingqing Wu, Wen Chen, Zesong
   Fei, Hing Cheung So, Chau Yuen, "Intelligent Reflecting Surface Assisted Localization:
   Performance Analysis and Algorithm Design", arXiv:2307.09232 (v2),
   https://arxiv.org/abs/2307.09232. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semi-Passive IRS Channel Model and Array Steering Geometry

This module formalizes Section II.A and Section II.B of Meng Hua et al., *"Intelligent Reflecting
Surface Assisted Localization: Performance Analysis and Algorithm Design"* (`arXiv:2307.09232v2`),
together with the uniform linear array (ULA) derivative identities used in Section II.C.

## Main declarations

- `Papers.arxiv_2307_09232.groundPoint`, `Papers.arxiv_2307_09232.linkDistance`,
  `Papers.arxiv_2307_09232.timeOfArrival`, `Papers.arxiv_2307_09232.totalToA`,
  `Papers.arxiv_2307_09232.irsDirection`: 3D localization geometry and direction cosine.
- `Papers.arxiv_2307_09232.ulaSteering`, `Papers.arxiv_2307_09232.ulaSteeringDeriv`,
  `Papers.arxiv_2307_09232.ulaSteeringSecondDeriv`: ULA steering vector and its derivatives.
- `Papers.arxiv_2307_09232.ulaSteering_inner_deriv_eq_zero`,
  `Papers.arxiv_2307_09232.ulaSteering_inner_secondDeriv_eq`: array orthogonality and
  curvature identities.
- `Papers.arxiv_2307_09232.channelB2I`, `Papers.arxiv_2307_09232.channelI2S`,
  `Papers.arxiv_2307_09232.optimalBsBeamformer`,
  `Papers.arxiv_2307_09232.receivedSignal_after_cancellation_and_opt_beamformer`:
  BS-IRS-target-sensor channel model and optimal BS transmit beamforming.

## Source correspondence

- `OneIRSforlocalization.tex` (`arXiv:2307.09232v2`), Section II,
  Section II.A–B (`\label{received_signa}`–`\label{received_signa_2}`), and Section II.C array
  identities (line 220).

## Formalization notes

No source discrepancies in this module; see `## Formalization Notes` in
`Papers/arxiv_2307_09232/README.md` for discrepancies in later sections.
-/

@[expose] public section

namespace Papers.arxiv_2307_09232

open scoped InnerProductSpace Matrix

/-! ### 1. Three-Dimensional Localization Geometry -/

/-- A ground-plane target position `(x, y, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def groundPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, 0]

theorem groundPoint_def (x y : ℝ) : groundPoint x y = WithLp.toLp 2 ![x, y, 0] := rfl

@[simp]
theorem groundPoint_apply_zero (x y : ℝ) : groundPoint x y 0 = x := rfl

@[simp]
theorem groundPoint_apply_one (x y : ℝ) : groundPoint x y 1 = y := rfl

@[simp]
theorem groundPoint_apply_two (x y : ℝ) : groundPoint x y 2 = 0 := rfl

/-- Euclidean distance `‖q₂ - q₁‖` between two 3D points. -/
noncomputable def linkDistance (q₁ q₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖q₂ - q₁‖

theorem linkDistance_def (q₁ q₂ : EuclideanSpace ℝ (Fin 3)) :
    linkDistance q₁ q₂ = ‖q₂ - q₁‖ := rfl

theorem linkDistance_nonneg (q₁ q₂ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ linkDistance q₁ q₂ := norm_nonneg _

theorem linkDistance_symm (q₁ q₂ : EuclideanSpace ℝ (Fin 3)) :
    linkDistance q₁ q₂ = linkDistance q₂ q₁ := norm_sub_rev q₂ q₁

/-- One-way time-of-arrival `d / c` for propagation distance `d` and wave speed `c`. -/
noncomputable def timeOfArrival (c d : ℝ) : ℝ := d / c

theorem timeOfArrival_def (c d : ℝ) : timeOfArrival c d = d / c := rfl

/-- Total BS-IRS-target-sensor propagation delay `τ_tot = τ_B2I + 2 * τ_I2U`. -/
noncomputable def totalToA (c dB2I dI2U : ℝ) : ℝ :=
  timeOfArrival c dB2I + 2 * timeOfArrival c dI2U

theorem totalToA_def (c dB2I dI2U : ℝ) :
    totalToA c dB2I dI2U = timeOfArrival c dB2I + 2 * timeOfArrival c dI2U := rfl

/-- Frequency azimuth direction `μ_I2U = (y_I - y_u) / ‖q_u - q_I‖` between IRS and target. -/
noncomputable def irsDirection (qI qu : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (qI 1 - qu 1) / linkDistance qI qu

theorem irsDirection_def (qI qu : EuclideanSpace ℝ (Fin 3)) :
    irsDirection qI qu = (qI 1 - qu 1) / linkDistance qI qu := rfl

/-- The normalized azimuth direction `μ_I2U` always lies in `[-1, 1]`. -/
theorem abs_irsDirection_le_one (qI qu : EuclideanSpace ℝ (Fin 3)) :
    |irsDirection qI qu| ≤ 1 := by
  rw [irsDirection_def, linkDistance_def, abs_div, abs_norm]
  by_cases h : ‖qu - qI‖ = 0
  · simp [h]
  · have hpos : 0 < ‖qu - qI‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    rw [div_le_one hpos]
    have h1 : |qI 1 - qu 1| = |(qu - qI) 1| := by
      rw [PiLp.sub_apply, abs_sub_comm]
    rw [h1]
    exact PiLp.norm_apply_le (qu - qI) 1

/-- Squared Euclidean distance from `qI` to a ground-plane point `(xu, yu, 0)`. -/
theorem normSq_sub_groundPoint (qI : EuclideanSpace ℝ (Fin 3)) (xu yu : ℝ) :
    ‖groundPoint xu yu - qI‖ ^ 2 = (xu - qI 0) ^ 2 + (yu - qI 1) ^ 2 + (qI 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, PiLp.sub_apply, groundPoint_apply_zero, groundPoint_apply_one,
    groundPoint_apply_two, Real.norm_eq_abs, sq_abs]
  ring

/-! ### 2. Uniform Linear Array (ULA) Steering Vectors and Derivative Identities -/

/-- Centered element index `m - (M - 1) / 2` of an `M`-element uniform linear array. -/
noncomputable def ulaIndexOffset (M : ℕ) (m : Fin M) : ℝ :=
  (m : ℝ) - ((M : ℝ) - 1) / 2

theorem ulaIndexOffset_def (M : ℕ) (m : Fin M) :
    ulaIndexOffset M m = (m : ℝ) - ((M : ℝ) - 1) / 2 := rfl

/-- `M`-element ULA array response vector `b_M(μ)` with `m`-th entry
`exp(j * π * μ * (m - (M - 1) / 2))`. -/
noncomputable def ulaSteering (M : ℕ) (μ : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (Complex.I * Real.pi * μ * ulaIndexOffset M m)

theorem ulaSteering_def (M : ℕ) (μ : ℝ) :
    ulaSteering M μ = fun m ↦ Complex.exp (Complex.I * Real.pi * μ * ulaIndexOffset M m) := rfl

@[simp]
theorem ulaSteering_apply (M : ℕ) (μ : ℝ) (m : Fin M) :
    ulaSteering M μ m = Complex.exp (Complex.I * Real.pi * μ * ulaIndexOffset M m) := rfl

/-- First derivative `∂b_M(μ)/∂μ` of the ULA steering vector. -/
noncomputable def ulaSteeringDeriv (M : ℕ) (μ : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.I * Real.pi * ulaIndexOffset M m * ulaSteering M μ m

theorem ulaSteeringDeriv_def (M : ℕ) (μ : ℝ) :
    ulaSteeringDeriv M μ =
      fun m ↦ Complex.I * Real.pi * ulaIndexOffset M m * ulaSteering M μ m := rfl

@[simp]
theorem ulaSteeringDeriv_apply (M : ℕ) (μ : ℝ) (m : Fin M) :
    ulaSteeringDeriv M μ m = Complex.I * Real.pi * ulaIndexOffset M m * ulaSteering M μ m := rfl

/-- Second derivative `∂²b_M(μ)/∂μ²` of the ULA steering vector. -/
noncomputable def ulaSteeringSecondDeriv (M : ℕ) (μ : ℝ) : Fin M → ℂ :=
  fun m ↦ -((Real.pi : ℂ) ^ 2) * ((ulaIndexOffset M m : ℂ) ^ 2) * ulaSteering M μ m

theorem ulaSteeringSecondDeriv_def (M : ℕ) (μ : ℝ) :
    ulaSteeringSecondDeriv M μ =
      fun m ↦ -((Real.pi : ℂ) ^ 2) * ((ulaIndexOffset M m : ℂ) ^ 2) * ulaSteering M μ m := rfl

@[simp]
theorem ulaSteeringSecondDeriv_apply (M : ℕ) (μ : ℝ) (m : Fin M) :
    ulaSteeringSecondDeriv M μ m =
      -((Real.pi : ℂ) ^ 2) * ((ulaIndexOffset M m : ℂ) ^ 2) * ulaSteering M μ m := rfl

/-- Every entry of `ulaSteering M μ` has unit complex modulus. -/
theorem norm_ulaSteering_apply (M : ℕ) (μ : ℝ) (m : Fin M) :
    ‖ulaSteering M μ m‖ = 1 := by
  rw [ulaSteering_apply]
  have harg : Complex.I * Real.pi * μ * ulaIndexOffset M m =
      ((Real.pi * μ * ulaIndexOffset M m : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Unit-modulus identity `star (b_M(μ) m) * b_M(μ) m = 1`. -/
theorem star_ulaSteering_mul_self (M : ℕ) (μ : ℝ) (m : Fin M) :
    star (ulaSteering M μ m) * ulaSteering M μ m = 1 := by
  rw [Complex.star_def, Complex.conj_mul', norm_ulaSteering_apply]
  norm_num

/-- Squared Euclidean norm `∑ m, ‖b_M(μ) m‖^2 = M`. -/
theorem sum_normSq_ulaSteering (M : ℕ) (μ : ℝ) :
    ∑ m : Fin M, ‖ulaSteering M μ m‖ ^ 2 = (M : ℝ) := by
  simp_rw [norm_ulaSteering_apply]
  simp

/-- Hermitian inner product `b_M(μ)^H b_M(μ) = M`. -/
theorem ulaSteering_inner_self (M : ℕ) (μ : ℝ) :
    ∑ m : Fin M, star (ulaSteering M μ m) * ulaSteering M μ m = (M : ℂ) := by
  simp_rw [star_ulaSteering_mul_self]
  simp

/-- Pointwise differentiability `HasDerivAt` of `μ ↦ ulaSteering M μ m`. -/
theorem hasDerivAt_ulaSteering_apply (M : ℕ) (μ : ℝ) (m : Fin M) :
    HasDerivAt (fun x : ℝ ↦ ulaSteering M x m) (ulaSteeringDeriv M μ m) μ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 μ := by
    simpa using (hasDerivAt_id μ).ofReal_comp
  have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * Real.pi * (x : ℂ) * ulaIndexOffset M m)
      (Complex.I * Real.pi * 1 * ulaIndexOffset M m) μ :=
    (h1.const_mul (Complex.I * Real.pi)).mul_const (ulaIndexOffset M m : ℂ)
  have hexp := hlin.cexp
  simp only [ulaSteering_def, ulaSteeringDeriv_apply]
  convert hexp using 1
  ring

/-- Pointwise second differentiability `HasDerivAt` of `μ ↦ ulaSteeringDeriv M μ m`. -/
theorem hasDerivAt_ulaSteeringDeriv_apply (M : ℕ) (μ : ℝ) (m : Fin M) :
    HasDerivAt (fun x : ℝ ↦ ulaSteeringDeriv M x m) (ulaSteeringSecondDeriv M μ m) μ := by
  have h1 := (hasDerivAt_ulaSteering_apply M μ m).const_mul
    (Complex.I * Real.pi * (ulaIndexOffset M m : ℂ))
  simp only [ulaSteeringDeriv_def, ulaSteeringSecondDeriv_apply]
  convert h1 using 1
  rw [ulaSteeringDeriv_apply]
  calc
    -((Real.pi : ℂ) ^ 2) * ((ulaIndexOffset M m : ℂ) ^ 2) * ulaSteering M μ m
      = (Complex.I * Complex.I) * ((Real.pi : ℂ) ^ 2) *
          ((ulaIndexOffset M m : ℂ) ^ 2) * ulaSteering M μ m := by
            rw [Complex.I_mul_I]
            ring
    _ = Complex.I * Real.pi * (ulaIndexOffset M m : ℂ) *
          (Complex.I * Real.pi * (ulaIndexOffset M m : ℂ) * ulaSteering M μ m) := by ring

/-- Symmetry of centered array offsets: `∑ m : Fin M, (m - (M - 1) / 2) = 0`. -/
theorem sum_ulaIndexOffset_eq_zero (M : ℕ) :
    ∑ m : Fin M, ulaIndexOffset M m = 0 := by
  simp only [ulaIndexOffset_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hsum : ∑ m : Fin M, (m : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
      rw [ih]
      ring
  rw [hsum]
  ring

/-- Second moment of centered array offsets:
`∑ m : Fin M, (m - (M - 1) / 2)^2 = M * (M - 1) * (M + 1) / 12`. -/
theorem sum_sq_ulaIndexOffset_eq (M : ℕ) :
    ∑ m : Fin M, (ulaIndexOffset M m) ^ 2 =
      (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) + 1) / 12 := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hsplit : ∀ m : Fin (k + 1),
        (ulaIndexOffset (k + 1) m) ^ 2 =
          ((m : ℝ) - ((k : ℝ) - 1) / 2) ^ 2 -
            ((m : ℝ) - ((k : ℝ) - 1) / 2) + 1 / 4 := by
      intro m
      simp only [ulaIndexOffset_def, Nat.cast_succ]
      ring
    simp_rw [hsplit]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : ∑ i : Fin k,
        (((i : ℝ) - ((k : ℝ) - 1) / 2) ^ 2 - ((i : ℝ) - ((k : ℝ) - 1) / 2) + 1 / 4) =
          (∑ i : Fin k, ((i : ℝ) - ((k : ℝ) - 1) / 2) ^ 2) -
            (∑ i : Fin k, ((i : ℝ) - ((k : ℝ) - 1) / 2)) +
            ∑ _i : Fin k, (1 / 4 : ℝ) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1]
    have h2 : ∑ i : Fin k, ((i : ℝ) - ((k : ℝ) - 1) / 2) ^ 2 =
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 1) / 12 := ih
    have h3 : ∑ i : Fin k, ((i : ℝ) - ((k : ℝ) - 1) / 2) = 0 :=
      sum_ulaIndexOffset_eq_zero k
    rw [h2, h3]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
    ring

/-- First-order ULA orthogonality identity `b_M(μ)^H ḃ_M(μ) = 0` (Section II.C, line 220). -/
theorem ulaSteering_inner_deriv_eq_zero (M : ℕ) (μ : ℝ) :
    ∑ m : Fin M, star (ulaSteering M μ m) * ulaSteeringDeriv M μ m = 0 := by
  have hterm : ∀ m : Fin M,
      star (ulaSteering M μ m) * ulaSteeringDeriv M μ m =
        Complex.I * Real.pi * (ulaIndexOffset M m : ℂ) := by
    intro m
    rw [ulaSteeringDeriv_apply]
    calc
      star (ulaSteering M μ m) *
          (Complex.I * Real.pi * (ulaIndexOffset M m : ℂ) * ulaSteering M μ m)
        = (Complex.I * Real.pi * (ulaIndexOffset M m : ℂ)) *
            (star (ulaSteering M μ m) * ulaSteering M μ m) := by ring
      _ = Complex.I * Real.pi * (ulaIndexOffset M m : ℂ) := by
            rw [star_ulaSteering_mul_self, mul_one]
  simp_rw [hterm, ← Finset.mul_sum]
  have hzero : ∑ m : Fin M, (ulaIndexOffset M m : ℂ) = 0 := by
    exact_mod_cast sum_ulaIndexOffset_eq_zero M
  rw [hzero, mul_zero]

/-- Second-order ULA curvature identity `b_M(μ)^H b̈_M(μ) = -π^2 M (M - 1) (M + 1) / 12`
(Section II.C, line 220). -/
theorem ulaSteering_inner_secondDeriv_eq (M : ℕ) (μ : ℝ) :
    ∑ m : Fin M, star (ulaSteering M μ m) * ulaSteeringSecondDeriv M μ m =
      -((Real.pi : ℂ) ^ 2 * (M : ℂ) * ((M : ℂ) - 1) * ((M : ℂ) + 1) / 12) := by
  have hterm : ∀ m : Fin M,
      star (ulaSteering M μ m) * ulaSteeringSecondDeriv M μ m =
        -((Real.pi : ℂ) ^ 2) * ((ulaIndexOffset M m : ℂ) ^ 2) := by
    intro m
    rw [ulaSteeringSecondDeriv_apply]
    calc
      star (ulaSteering M μ m) *
          (-((Real.pi : ℂ) ^ 2) * ((ulaIndexOffset M m : ℂ) ^ 2) * ulaSteering M μ m)
        = (-((Real.pi : ℂ) ^ 2) * ((ulaIndexOffset M m : ℂ) ^ 2)) *
            (star (ulaSteering M μ m) * ulaSteering M μ m) := by ring
      _ = -((Real.pi : ℂ) ^ 2) * ((ulaIndexOffset M m : ℂ) ^ 2) := by
            rw [star_ulaSteering_mul_self, mul_one]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsq : ∑ m : Fin M, ((ulaIndexOffset M m : ℂ) ^ 2) =
      (M : ℂ) * ((M : ℂ) - 1) * ((M : ℂ) + 1) / 12 := by
    exact_mod_cast sum_sq_ulaIndexOffset_eq M
  rw [hsq]
  ring

/-- Squared Euclidean norm `‖ḃ_M(μ)‖^2 = π^2 M (M - 1) (M + 1) / 12`. -/
theorem ulaSteeringDeriv_normSq_eq (M : ℕ) (μ : ℝ) :
    ∑ m : Fin M, ‖ulaSteeringDeriv M μ m‖ ^ 2 =
      Real.pi ^ 2 * (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) + 1) / 12 := by
  have hterm : ∀ m : Fin M,
      ‖ulaSteeringDeriv M μ m‖ ^ 2 = Real.pi ^ 2 * (ulaIndexOffset M m) ^ 2 := by
    intro m
    rw [ulaSteeringDeriv_apply, norm_mul, norm_mul, norm_mul, Complex.norm_I,
      Complex.norm_real, Complex.norm_real, norm_ulaSteering_apply]
    simp only [one_mul, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hterm, ← Finset.mul_sum, sum_sq_ulaIndexOffset_eq]
  ring

/-! ### 3. Semi-Passive IRS Channels and Optimal BS Beamforming -/

/-- Large-scale BS-to-IRS path loss `β_B2I = sqrt(λ^2 / (16 π^2 d_B2I^2))` (Eq. (1)). -/
noncomputable def pathLossB2I (wl dB2I : ℝ) : ℝ :=
  Real.sqrt (wl ^ 2 / (16 * Real.pi ^ 2 * dB2I ^ 2))

theorem pathLossB2I_def (wl dB2I : ℝ) :
    pathLossB2I wl dB2I = Real.sqrt (wl ^ 2 / (16 * Real.pi ^ 2 * dB2I ^ 2)) := rfl

/-- Large-scale IRS-target-sensor path loss `β_I2S = sqrt(λ^2 κ_RCS / (64 π^3 d_I2U^4))`
(Eq. (2)). -/
noncomputable def pathLossI2S (wl kappaRCS dI2U : ℝ) : ℝ :=
  Real.sqrt (wl ^ 2 * kappaRCS / (64 * Real.pi ^ 3 * dI2U ^ 4))

theorem pathLossI2S_def (wl kappaRCS dI2U : ℝ) :
    pathLossI2S wl kappaRCS dI2U =
      Real.sqrt (wl ^ 2 * kappaRCS / (64 * Real.pi ^ 3 * dI2U ^ 4)) := rfl

/-- BS-to-IRS rank-one LoS channel matrix `H_B2I = β_B2I b_r(μ_B2I^A) a^H(μ_B2I^D)` (Eq. (1)). -/
noncomputable def channelB2I (NBS Nr : ℕ) (βB2I μA μD : ℝ) : Matrix (Fin Nr) (Fin NBS) ℂ :=
  (βB2I : ℂ) • Matrix.of fun i j ↦ ulaSteering Nr μA i * star (ulaSteering NBS μD j)

theorem channelB2I_def (NBS Nr : ℕ) (βB2I μA μD : ℝ) :
    channelB2I NBS Nr βB2I μA μD =
      (βB2I : ℂ) • Matrix.of fun i j ↦ ulaSteering Nr μA i * star (ulaSteering NBS μD j) := rfl

@[simp]
theorem channelB2I_apply (NBS Nr : ℕ) (βB2I μA μD : ℝ) (i : Fin Nr) (j : Fin NBS) :
    channelB2I NBS Nr βB2I μA μD i j =
      (βB2I : ℂ) * (ulaSteering Nr μA i * star (ulaSteering NBS μD j)) := rfl

/-- IRS-target-sensor channel matrix `H_I2S = α β_I2S b_s(μ_I2U) b_r^T(μ_I2U)` (Eq. (2)). -/
noncomputable def channelI2S (Nr Ns : ℕ) (α : ℂ) (βI2S μI2U : ℝ) : Matrix (Fin Ns) (Fin Nr) ℂ :=
  (α * (βI2S : ℂ)) • Matrix.of fun i j ↦ ulaSteering Ns μI2U i * ulaSteering Nr μI2U j

theorem channelI2S_def (Nr Ns : ℕ) (α : ℂ) (βI2S μI2U : ℝ) :
    channelI2S Nr Ns α βI2S μI2U =
      (α * (βI2S : ℂ)) • Matrix.of fun i j ↦ ulaSteering Ns μI2U i * ulaSteering Nr μI2U j := rfl

@[simp]
theorem channelI2S_apply (Nr Ns : ℕ) (α : ℂ) (βI2S μI2U : ℝ) (i : Fin Ns) (j : Fin Nr) :
    channelI2S Nr Ns α βI2S μI2U i j =
      α * (βI2S : ℂ) * (ulaSteering Ns μI2U i * ulaSteering Nr μI2U j) := rfl

/-- Diagonal IRS phase-shift matrix `Θ(n) = diag(θ(n))` (Section II.B). -/
def irsDiagonal (Nr : ℕ) (θ : Fin Nr → ℂ) : Matrix (Fin Nr) (Fin Nr) ℂ :=
  Matrix.diagonal θ

theorem irsDiagonal_def (Nr : ℕ) (θ : Fin Nr → ℂ) :
    irsDiagonal Nr θ = Matrix.diagonal θ := rfl

/-- Cascaded IRS reflection scalar `b_r^T(μ_I2U) Θ(n) b_r(μ_B2I^A)`. -/
noncomputable def irsCascadedGain (Nr : ℕ) (θ : Fin Nr → ℂ) (μI2U μB2IA : ℝ) : ℂ :=
  ∑ m : Fin Nr, ulaSteering Nr μI2U m * θ m * ulaSteering Nr μB2IA m

theorem irsCascadedGain_def (Nr : ℕ) (θ : Fin Nr → ℂ) (μI2U μB2IA : ℝ) :
    irsCascadedGain Nr θ μI2U μB2IA =
      ∑ m : Fin Nr, ulaSteering Nr μI2U m * θ m * ulaSteering Nr μB2IA m := rfl

/-- First derivative `ḃ_r^T(μ_I2U) Θ(n) b_r(μ_B2I^A)` of `irsCascadedGain` with respect to
`μ_I2U`. -/
noncomputable def irsCascadedGainDeriv (Nr : ℕ) (θ : Fin Nr → ℂ) (μI2U μB2IA : ℝ) : ℂ :=
  ∑ m : Fin Nr, ulaSteeringDeriv Nr μI2U m * θ m * ulaSteering Nr μB2IA m

theorem irsCascadedGainDeriv_def (Nr : ℕ) (θ : Fin Nr → ℂ) (μI2U μB2IA : ℝ) :
    irsCascadedGainDeriv Nr θ μI2U μB2IA =
      ∑ m : Fin Nr, ulaSteeringDeriv Nr μI2U m * θ m * ulaSteering Nr μB2IA m := rfl

/-- Pointwise differentiability `HasDerivAt` of `μ ↦ irsCascadedGain Nr θ μ μB2IA`. -/
theorem hasDerivAt_irsCascadedGain (Nr : ℕ) (θ : Fin Nr → ℂ) (μI2U μB2IA : ℝ) :
    HasDerivAt (fun x : ℝ ↦ irsCascadedGain Nr θ x μB2IA)
      (irsCascadedGainDeriv Nr θ μI2U μB2IA) μI2U := by
  unfold irsCascadedGain irsCascadedGainDeriv
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  exact ((hasDerivAt_ulaSteering_apply Nr μI2U m).mul_const (θ m)).mul_const
    (ulaSteering Nr μB2IA m)

/-- Maximum-ratio BS transmit beamformer `w^opt = sqrt(P_BS / N_BS) a(μ_B2I^D)` (Eq. (5)). -/
noncomputable def optimalBsBeamformer (NBS : ℕ) (PBS μB2ID : ℝ) : Fin NBS → ℂ :=
  ((Real.sqrt (PBS / (NBS : ℝ)) : ℝ) : ℂ) • ulaSteering NBS μB2ID

theorem optimalBsBeamformer_def (NBS : ℕ) (PBS μB2ID : ℝ) :
    optimalBsBeamformer NBS PBS μB2ID =
      ((Real.sqrt (PBS / (NBS : ℝ)) : ℝ) : ℂ) • ulaSteering NBS μB2ID := rfl

@[simp]
theorem optimalBsBeamformer_apply (NBS : ℕ) (PBS μB2ID : ℝ) (j : Fin NBS) :
    optimalBsBeamformer NBS PBS μB2ID j =
      ((Real.sqrt (PBS / (NBS : ℝ)) : ℝ) : ℂ) * ulaSteering NBS μB2ID j := rfl

/-- Composite target channel coefficient `β_target = α sqrt(P_BS N_BS) β_B2I β_I2S`
(Eq. (6), line 192). -/
noncomputable def targetChannelCoeff (α : ℂ) (PBS : ℝ) (NBS : ℕ) (βB2I βI2S : ℝ) : ℂ :=
  α * (Real.sqrt (PBS * (NBS : ℝ)) : ℂ) * (βB2I : ℂ) * (βI2S : ℂ)

theorem targetChannelCoeff_def (α : ℂ) (PBS : ℝ) (NBS : ℕ) (βB2I βI2S : ℝ) :
    targetChannelCoeff α PBS NBS βB2I βI2S =
      α * (Real.sqrt (PBS * (NBS : ℝ)) : ℂ) * (βB2I : ℂ) * (βI2S : ℂ) := rfl

/-- Noiseless received echo vector `ȳ(n, t)` at the IRS sensors after direct-link cancellation
(Eq. (6)). -/
noncomputable def noiselessEchoSignal (Ns Nr : ℕ) (βtarget : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sVal : ℂ) : Fin Ns → ℂ :=
  (βtarget * irsCascadedGain Nr θ μI2U μB2IA * sVal) • ulaSteering Ns μI2U

theorem noiselessEchoSignal_def (Ns Nr : ℕ) (βtarget : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sVal : ℂ) :
    noiselessEchoSignal Ns Nr βtarget θ μI2U μB2IA sVal =
      (βtarget * irsCascadedGain Nr θ μI2U μB2IA * sVal) • ulaSteering Ns μI2U := rfl

@[simp]
theorem noiselessEchoSignal_apply (Ns Nr : ℕ) (βtarget : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sVal : ℂ) (i : Fin Ns) :
    noiselessEchoSignal Ns Nr βtarget θ μI2U μB2IA sVal i =
      βtarget * irsCascadedGain Nr θ μI2U μB2IA * sVal * ulaSteering Ns μI2U i := rfl

/-- Cauchy–Schwarz upper bound `|a^H(μ_B2I^D) w|^2 ≤ P_BS * N_BS` for any transmit beamformer `w`
satisfying the power constraint `∑ j, ‖w j‖^2 ≤ P_BS`. -/
theorem bs_beamforming_gain_le (NBS : ℕ) (PBS μB2ID : ℝ) (w : Fin NBS → ℂ)
    (hw : ∑ j : Fin NBS, ‖w j‖ ^ 2 ≤ PBS) :
    ‖∑ j : Fin NBS, star (ulaSteering NBS μB2ID j) * w j‖ ^ 2 ≤ PBS * (NBS : ℝ) := by
  let aVec : EuclideanSpace ℂ (Fin NBS) := WithLp.toLp 2 (ulaSteering NBS μB2ID)
  let wVec : EuclideanSpace ℂ (Fin NBS) := WithLp.toLp 2 w
  have hinner : inner ℂ aVec wVec = ∑ j : Fin NBS, star (ulaSteering NBS μB2ID j) * w j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [aVec, wVec, mul_comm]
  have hcs : ‖inner ℂ aVec wVec‖ ^ 2 ≤ ‖aVec‖ ^ 2 * ‖wVec‖ ^ 2 := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) aVec wVec
    have h2 : ‖inner ℂ aVec wVec‖ ^ 2 ≤ (‖aVec‖ * ‖wVec‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [mul_pow ‖aVec‖ ‖wVec‖ 2]
  have haNorm : ‖aVec‖ ^ 2 = (NBS : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [aVec] using sum_normSq_ulaSteering NBS μB2ID
  have hwNorm : ‖wVec‖ ^ 2 ≤ PBS := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [wVec] using hw
  rw [← hinner]
  calc
    ‖inner ℂ aVec wVec‖ ^ 2 ≤ ‖aVec‖ ^ 2 * ‖wVec‖ ^ 2 := hcs
    _ = (NBS : ℝ) * ‖wVec‖ ^ 2 := by rw [haNorm]
    _ ≤ (NBS : ℝ) * PBS := mul_le_mul_of_nonneg_left hwNorm (Nat.cast_nonneg NBS)
    _ = PBS * (NBS : ℝ) := mul_comm _ _

/-- The optimal BS beamformer `w^opt` uses total transmit power `P_BS` when `0 < N_BS` and
`0 ≤ P_BS`. -/
theorem optimalBsBeamformer_power {NBS : ℕ} (hNBS : 0 < NBS) {PBS : ℝ} (hPBS : 0 ≤ PBS)
    (μB2ID : ℝ) :
    ∑ j : Fin NBS, ‖optimalBsBeamformer NBS PBS μB2ID j‖ ^ 2 = PBS := by
  have hNpos : (0 : ℝ) < (NBS : ℝ) := Nat.cast_pos.mpr hNBS
  have hdiv : 0 ≤ PBS / (NBS : ℝ) := div_nonneg hPBS (le_of_lt hNpos)
  simp only [optimalBsBeamformer_apply, norm_mul, Complex.norm_real, norm_ulaSteering_apply,
    mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hdiv, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ PBS (ne_of_gt hNpos)

/-- The optimal BS beamformer `w^opt` achieves array gain `a^H(μ_B2I^D) w^opt = sqrt(P_BS * N_BS)`
(Eq. (5)–(6)). -/
theorem optimalBsBeamformer_gain {NBS : ℕ} (hNBS : 0 < NBS) {PBS : ℝ} (hPBS : 0 ≤ PBS)
    (μB2ID : ℝ) :
    ∑ j : Fin NBS, star (ulaSteering NBS μB2ID j) * optimalBsBeamformer NBS PBS μB2ID j =
      (Real.sqrt (PBS * (NBS : ℝ)) : ℂ) := by
  have hNpos : (0 : ℝ) < (NBS : ℝ) := Nat.cast_pos.mpr hNBS
  have hterm : ∀ j : Fin NBS,
      star (ulaSteering NBS μB2ID j) * optimalBsBeamformer NBS PBS μB2ID j =
        ((Real.sqrt (PBS / (NBS : ℝ)) : ℝ) : ℂ) := by
    intro j
    rw [optimalBsBeamformer_apply]
    calc
      star (ulaSteering NBS μB2ID j) *
          (((Real.sqrt (PBS / (NBS : ℝ)) : ℝ) : ℂ) * ulaSteering NBS μB2ID j)
        = ((Real.sqrt (PBS / (NBS : ℝ)) : ℝ) : ℂ) *
            (star (ulaSteering NBS μB2ID j) * ulaSteering NBS μB2ID j) := by ring
      _ = ((Real.sqrt (PBS / (NBS : ℝ)) : ℝ) : ℂ) := by
            rw [star_ulaSteering_mul_self, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hreal : (NBS : ℝ) * Real.sqrt (PBS / (NBS : ℝ)) = Real.sqrt (PBS * (NBS : ℝ)) := by
    have hspos : Real.sqrt (NBS : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
    rw [Real.sqrt_div hPBS, Real.sqrt_mul hPBS, mul_div_assoc', div_eq_iff hspos]
    calc
      (NBS : ℝ) * Real.sqrt PBS
        = (Real.sqrt (NBS : ℝ) * Real.sqrt (NBS : ℝ)) * Real.sqrt PBS := by
            rw [Real.mul_self_sqrt (le_of_lt hNpos)]
      _ = Real.sqrt PBS * Real.sqrt (NBS : ℝ) * Real.sqrt (NBS : ℝ) := by ring
  exact_mod_cast hreal

/-- Algebraic reduction from the cascaded BS-IRS-target-sensor channel under optimal BS
beamforming to the closed-form signal model (Eq. (4) and Eq. (6)). -/
theorem receivedSignal_after_cancellation_and_opt_beamformer
    {NBS Nr Ns : ℕ} (hNBS : 0 < NBS) {PBS : ℝ} (hPBS : 0 ≤ PBS)
    (α sVal : ℂ) (βB2I βI2S μI2U μB2IA μB2ID : ℝ) (θ : Fin Nr → ℂ) :
    sVal • (channelI2S Nr Ns α βI2S μI2U *ᵥ
      (irsDiagonal Nr θ *ᵥ
        (channelB2I NBS Nr βB2I μB2IA μB2ID *ᵥ optimalBsBeamformer NBS PBS μB2ID))) =
      noiselessEchoSignal Ns Nr (targetChannelCoeff α PBS NBS βB2I βI2S) θ μI2U μB2IA sVal := by
  ext i
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, channelI2S_apply, irsDiagonal_def,
    Matrix.diagonal_apply, channelB2I_apply, noiselessEchoSignal_apply, targetChannelCoeff_def,
    irsCascadedGain_def, smul_eq_mul]
  have hB2I : ∀ r : Fin Nr,
      (∑ j : Fin NBS,
        (βB2I : ℂ) * (ulaSteering Nr μB2IA r * star (ulaSteering NBS μB2ID j)) *
          optimalBsBeamformer NBS PBS μB2ID j) =
        (βB2I : ℂ) * ulaSteering Nr μB2IA r * (Real.sqrt (PBS * (NBS : ℝ)) : ℂ) := by
    intro r
    calc
      (∑ j : Fin NBS,
        (βB2I : ℂ) * (ulaSteering Nr μB2IA r * star (ulaSteering NBS μB2ID j)) *
          optimalBsBeamformer NBS PBS μB2ID j)
        = (βB2I : ℂ) * ulaSteering Nr μB2IA r *
            (∑ j : Fin NBS,
              star (ulaSteering NBS μB2ID j) * optimalBsBeamformer NBS PBS μB2ID j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (βB2I : ℂ) * ulaSteering Nr μB2IA r * (Real.sqrt (PBS * (NBS : ℝ)) : ℂ) := by
            rw [optimalBsBeamformer_gain hNBS hPBS μB2ID]
  have hdiag : ∀ r : Fin Nr,
      (∑ x : Fin Nr,
        (if r = x then θ r else 0) *
          ∑ j : Fin NBS,
            (βB2I : ℂ) * (ulaSteering Nr μB2IA x * star (ulaSteering NBS μB2ID j)) *
              optimalBsBeamformer NBS PBS μB2ID j) =
        θ r * ((βB2I : ℂ) * ulaSteering Nr μB2IA r * (Real.sqrt (PBS * (NBS : ℝ)) : ℂ)) := by
    intro r
    simp_rw [hB2I]
    simp [ite_mul]
  simp_rw [hdiag]
  rw [mul_assoc, mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

end Papers.arxiv_2307_09232
