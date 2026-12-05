module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debamita Ghosh, Manjesh K. Hanawal, Nikola
   Zlatanov, "Learning Optimal Phase-Shifts of Holographic Metasurface Transceivers",
   arXiv:2301.03371 (v1), https://arxiv.org/abs/2301.03371. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Far-Field HMT Channel Model, Expected Received Signal Squared, and Achievable Rate

This module formalizes the holographic metasurface transceiver (HMT) far-field line-of-sight
channel model, the received pilot signal squared (RSS) under circularly symmetric complex white
Gaussian noise, its expectation, the achievable user data rate, and the global optimality of
setting the phase-shift parameters `(β₁, β₂)` equal to the user direction cosines `(α₁, α₂)`.

## Main declarations

* `Papers.arxiv_2301_03371.directionCosine₁`, `Papers.arxiv_2301_03371.directionCosine₂`,
  `Papers.arxiv_2301_03371.directionCosine₁_def`,
  `Papers.arxiv_2301_03371.directionCosine₂_def`: user direction cosines `α₁ = sin θ cos φ` and
  `α₂ = sin θ sin φ` in `[-1, 1]`.
* `Papers.arxiv_2301_03371.elementPhaseShift`, `Papers.arxiv_2301_03371.beamformingWeight`:
  per-element phase shift `-mod(k₀ d_r (m_x β₁ + m_y β₂), 2π)` and unit-modulus beamforming weight.
* `Papers.arxiv_2301_03371.farFieldChannel`,
  `Papers.arxiv_2301_03371.farFieldChannel_eq_zero_iff`: the continuous-aperture far-field
  HMT-user channel `H(β₁, β₂)` and characterization of its periodic zeros.
* `Papers.arxiv_2301_03371.norm_farFieldChannel_le_opt`,
  `Papers.arxiv_2301_03371.norm_farFieldChannel_eq_opt_iff`,
  `Papers.arxiv_2301_03371.isMaxOn_norm_farFieldChannel`: global optimality of `(α₁, α₂)` for
  `|H(β₁, β₂)|` on `ℝ²` and on `[-1, 1]²`.
* `Papers.arxiv_2301_03371.receivedSignal`, `Papers.arxiv_2301_03371.receivedSignalSq`,
  `Papers.arxiv_2301_03371.expectedRSS`,
  `Papers.arxiv_2301_03371.integral_receivedSignalSq_eq_expectedRSS`,
  `Papers.arxiv_2301_03371.isMaxOn_expectedRSS`: received pilot signal
  `y(β₁, β₂) = √P H(β₁, β₂) + ζ`, squared magnitude `r(β₁, β₂) = ‖y(β₁, β₂)‖²`, exact expectation
  `μ(β₁, β₂) = E[r(β₁, β₂)] = P ‖H(β₁, β₂)‖² + σ²`, and feasibility/optimality of `(α₁, α₂)` on
  `[-1, 1]²`.
* `Papers.arxiv_2301_03371.achievableRate`, `Papers.arxiv_2301_03371.achievableRate_le_opt`,
  `Papers.arxiv_2301_03371.achievableRate_eq_opt_iff`: achievable user rate `R(β₁, β₂)` and its
  unique maximization at `(α₁, α₂)`.

## Source correspondence

* `Model.tex`: Section II, Eq.,
  and Remark 1.
* `EstimationStrategy.tex`: Section III.A, Eqs.,,,, and.
* `Numericals.tex`: Eq..
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ComplexConjugate

namespace Papers.arxiv_2301_03371

/-! ### 1. Direction cosines and HMT geometry -/

/-- First direction cosine `α₁ = sin θ cos φ` of the impinging wave at elevation `θ` and
azimuth `φ`. -/
def directionCosine₁ (θ φ : ℝ) : ℝ :=
  Real.sin θ * Real.cos φ

/-- Definitional unfolding of `directionCosine₁`. -/
lemma directionCosine₁_def (θ φ : ℝ) :
    directionCosine₁ θ φ = Real.sin θ * Real.cos φ := rfl

/-- Second direction cosine `α₂ = sin θ sin φ` of the impinging wave at elevation `θ` and
azimuth `φ`. -/
def directionCosine₂ (θ φ : ℝ) : ℝ :=
  Real.sin θ * Real.sin φ

/-- Definitional unfolding of `directionCosine₂`. -/
lemma directionCosine₂_def (θ φ : ℝ) :
    directionCosine₂ θ φ = Real.sin θ * Real.sin φ := rfl

/-- The squared Euclidean norm of `(α₁, α₂)` is at most `1`. -/
theorem directionCosine₁_sq_add_directionCosine₂_sq_le_one (θ φ : ℝ) :
    directionCosine₁ θ φ ^ 2 + directionCosine₂ θ φ ^ 2 ≤ 1 := by
  rw [directionCosine₁_def, directionCosine₂_def]
  have htrig :
      (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 =
        Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
  rw [htrig, Real.cos_sq_add_sin_sq, mul_one]
  exact Real.sin_sq_le_one θ

/-- `|α₁| ≤ 1` for every elevation `θ` and azimuth `φ`. -/
theorem abs_directionCosine₁_le_one (θ φ : ℝ) : |directionCosine₁ θ φ| ≤ 1 := by
  rw [directionCosine₁_def, abs_mul]
  calc
    |Real.sin θ| * |Real.cos φ| ≤ 1 * 1 :=
      mul_le_mul (Real.abs_sin_le_one θ) (Real.abs_cos_le_one φ) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `α₁ ∈ [-1, 1]` for every elevation `θ` and azimuth `φ`. -/
theorem directionCosine₁_mem_Icc (θ φ : ℝ) : directionCosine₁ θ φ ∈ Icc (-1) 1 :=
  abs_le.mp (abs_directionCosine₁_le_one θ φ)

/-- `|α₂| ≤ 1` for every elevation `θ` and azimuth `φ`. -/
theorem abs_directionCosine₂_le_one (θ φ : ℝ) : |directionCosine₂ θ φ| ≤ 1 := by
  rw [directionCosine₂_def, abs_mul]
  calc
    |Real.sin θ| * |Real.sin φ| ≤ 1 * 1 :=
      mul_le_mul (Real.abs_sin_le_one θ) (Real.abs_sin_le_one φ) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `α₂ ∈ [-1, 1]` for every elevation `θ` and azimuth `φ`. -/
theorem directionCosine₂_mem_Icc (θ φ : ℝ) : directionCosine₂ θ φ ∈ Icc (-1) 1 :=
  abs_le.mp (abs_directionCosine₂_le_one θ φ)

/-- Wave number `k₀ = 2π / λ` associated with carrier wavelength `λ`. -/
def waveNumber (lam : ℝ) : ℝ :=
  2 * Real.pi / lam

/-- Definitional unfolding of `waveNumber`. -/
lemma waveNumber_def (lam : ℝ) : waveNumber lam = 2 * Real.pi / lam := rfl

/-- Normalized aperture dimension `K = L / λ` in wavelengths. -/
def electricalSize (L lam : ℝ) : ℝ :=
  L / lam

/-- Definitional unfolding of `electricalSize`. -/
lemma electricalSize_def (L lam : ℝ) : electricalSize L lam = L / lam := rfl

/-- Principal remainder modulo `2π`, defined as `x - 2π ⌊x / (2π)⌋`. -/
def phaseModTwoPi (x : ℝ) : ℝ :=
  x - (2 * Real.pi) * ↑⌊x / (2 * Real.pi)⌋

/-- Definitional unfolding of `phaseModTwoPi`. -/
lemma phaseModTwoPi_def (x : ℝ) :
    phaseModTwoPi x = x - (2 * Real.pi) * ↑⌊x / (2 * Real.pi)⌋ := rfl

/-- Phase shift `β_{m_x, m_y} = -mod(k₀ d_r (m_x β₁ + m_y β₂), 2π)` imposed at the `(m_x, m_y)`-th
phase-shifting element of the HMT. -/
def elementPhaseShift (k₀ d_r β₁ β₂ : ℝ) (m_x m_y : ℤ) : ℝ :=
  -phaseModTwoPi (k₀ * d_r * ((m_x : ℝ) * β₁ + (m_y : ℝ) * β₂))

/-- Definitional unfolding of `elementPhaseShift`. -/
lemma elementPhaseShift_def (k₀ d_r β₁ β₂ : ℝ) (m_x m_y : ℤ) :
    elementPhaseShift k₀ d_r β₁ β₂ m_x m_y =
      -phaseModTwoPi (k₀ * d_r * ((m_x : ℝ) * β₁ + (m_y : ℝ) * β₂)) := rfl

/-- Beamforming weight `Γ_{m_x, m_y} = exp(j β_{m_x, m_y})` at element `(m_x, m_y)`. -/
def beamformingWeight (k₀ d_r β₁ β₂ : ℝ) (m_x m_y : ℤ) : ℂ :=
  Complex.exp (Complex.I * (elementPhaseShift k₀ d_r β₁ β₂ m_x m_y : ℂ))

/-- Definitional unfolding of `beamformingWeight`. -/
lemma beamformingWeight_def (k₀ d_r β₁ β₂ : ℝ) (m_x m_y : ℤ) :
    beamformingWeight k₀ d_r β₁ β₂ m_x m_y =
      Complex.exp (Complex.I * (elementPhaseShift k₀ d_r β₁ β₂ m_x m_y : ℂ)) := rfl

/-- Modulo-`2π` reduction leaves the complex exponential beamforming weight invariant. -/
theorem beamformingWeight_eq_exp_neg (k₀ d_r β₁ β₂ : ℝ) (m_x m_y : ℤ) :
    beamformingWeight k₀ d_r β₁ β₂ m_x m_y =
      Complex.exp (-Complex.I * ((k₀ * d_r * ((m_x : ℝ) * β₁ + (m_y : ℝ) * β₂) : ℝ) : ℂ)) := by
  rw [beamformingWeight_def, elementPhaseShift_def, phaseModTwoPi_def]
  set θ₀ : ℝ := k₀ * d_r * ((m_x : ℝ) * β₁ + (m_y : ℝ) * β₂)
  set n : ℤ := ⌊θ₀ / (2 * Real.pi)⌋
  have hexp :
      Complex.I * ((-(θ₀ - (2 * Real.pi) * (n : ℝ)) : ℝ) : ℂ) =
        -Complex.I * (θ₀ : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### 2. Far-field HMT-user channel and global optimality -/

/-- Continuous-aperture far-field HMT-user channel `H(β₁, β₂)` as a function of the phase-shift
parameters `(β₁, β₂)`. -/
def farFieldChannel (F Lx Ly lam d₀ α₁ α₂ β₁ β₂ : ℝ) : ℂ :=
  ((Real.sqrt F * lam : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((waveNumber lam * d₀ : ℝ) : ℂ)) /
      ((4 * Real.pi * d₀ : ℝ) : ℂ) *
    ((Lx * Ly : ℝ) : ℂ) *
    ((Real.sinc (electricalSize Lx lam * Real.pi * (α₁ - β₁)) : ℝ) : ℂ) *
    ((Real.sinc (electricalSize Ly lam * Real.pi * (α₂ - β₂)) : ℝ) : ℂ)

/-- Definitional unfolding of `farFieldChannel`. -/
lemma farFieldChannel_def (F Lx Ly lam d₀ α₁ α₂ β₁ β₂ : ℝ) :
    farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂ =
      ((Real.sqrt F * lam : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((waveNumber lam * d₀ : ℝ) : ℂ)) /
          ((4 * Real.pi * d₀ : ℝ) : ℂ) *
        ((Lx * Ly : ℝ) : ℂ) *
        ((Real.sinc (electricalSize Lx lam * Real.pi * (α₁ - β₁)) : ℝ) : ℂ) *
        ((Real.sinc (electricalSize Ly lam * Real.pi * (α₂ - β₂)) : ℝ) : ℂ) := rfl

/-- Exact Euclidean norm `‖H(β₁, β₂)‖` of the far-field channel gain under positive physical
parameters. -/
theorem norm_farFieldChannel_eq {F Lx Ly lam d₀ : ℝ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀)
    (α₁ α₂ β₁ β₂ : ℝ) :
    ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ =
      (Real.sqrt F * lam * (Lx * Ly) / (4 * Real.pi * d₀)) *
        |Real.sinc (electricalSize Lx lam * Real.pi * (α₁ - β₁))| *
        |Real.sinc (electricalSize Ly lam * Real.pi * (α₂ - β₂))| := by
  rw [farFieldChannel_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp_norm : ‖Complex.exp (-Complex.I * ((waveNumber lam * d₀ : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * ((waveNumber lam * d₀ : ℝ) : ℂ) =
      ((-(waveNumber lam * d₀) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, hexp_norm, mul_one]
  rw [abs_of_pos (Real.sqrt_pos.mpr hF), abs_of_pos hlam,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hpi, abs_of_pos hd₀,
    abs_of_pos hLx, abs_of_pos hLy]
  ring

/-- For every nonzero real `x`, `|sinc x| < 1`. -/
theorem abs_sinc_lt_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sinc x| < 1 := by
  rw [Real.sinc_of_ne_zero hx, abs_div, div_lt_one (abs_pos.mpr hx)]
  rcases lt_or_ge 1 |x| with hgt | hle
  · exact (Real.abs_sin_le_one x).trans_lt hgt
  · obtain ⟨hxlo, hxhi⟩ := abs_le.mp hle
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · have hxpos : 0 < -x := neg_pos.mpr hneg
      have hlt : -Real.sin x < -x := by simpa [Real.sin_neg] using Real.sin_lt hxpos
      rw [abs_of_neg hneg,
        abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [Real.pi_gt_three]))]
      exact hlt
    · exact absurd rfl hx
    · rw [abs_of_pos hpos,
        abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_gt_three]))]
      exact Real.sin_lt hpos

/-- `|sinc x| = 1` if and only if `x = 0`. -/
theorem abs_sinc_eq_one_iff (x : ℝ) : |Real.sinc x| = 1 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact (abs_sinc_lt_one_of_ne_zero hx).ne h
  · rintro rfl
    simp

/-- At `(β₁, β₂) = (α₁, α₂)`, the channel gain norm attains `√F λ L_x L_y / (4π d₀)`. -/
theorem norm_farFieldChannel_opt {F Lx Ly lam d₀ : ℝ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀)
    (α₁ α₂ : ℝ) :
    ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ α₁ α₂‖ =
      Real.sqrt F * lam * (Lx * Ly) / (4 * Real.pi * d₀) := by
  rw [norm_farFieldChannel_eq hF hLx hLy hlam hd₀]
  simp

/-- Upper bound `‖H(β₁, β₂)‖ ≤ ‖H(α₁, α₂)‖` for all phase-shift parameters `(β₁, β₂) ∈ ℝ²`. -/
theorem norm_farFieldChannel_le_opt {F Lx Ly lam d₀ : ℝ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀)
    (α₁ α₂ β₁ β₂ : ℝ) :
    ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ≤
      ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ α₁ α₂‖ := by
  rw [norm_farFieldChannel_eq hF hLx hLy hlam hd₀,
    norm_farFieldChannel_opt hF hLx hLy hlam hd₀]
  have hpref : 0 ≤ Real.sqrt F * lam * (Lx * Ly) / (4 * Real.pi * d₀) := by
    have : 0 < Real.pi := Real.pi_pos
    positivity
  calc
    (Real.sqrt F * lam * (Lx * Ly) / (4 * Real.pi * d₀)) *
        |Real.sinc (electricalSize Lx lam * Real.pi * (α₁ - β₁))| *
        |Real.sinc (electricalSize Ly lam * Real.pi * (α₂ - β₂))|
      ≤ (Real.sqrt F * lam * (Lx * Ly) / (4 * Real.pi * d₀)) * 1 * 1 := by
        gcongr
        · exact Real.abs_sinc_le_one _
        · exact Real.abs_sinc_le_one _
    _ = Real.sqrt F * lam * (Lx * Ly) / (4 * Real.pi * d₀) := by ring

/-- Uniqueness of the global maximizer: `‖H(β₁, β₂)‖ = ‖H(α₁, α₂)‖` iff `(β₁, β₂) = (α₁, α₂)`. -/
theorem norm_farFieldChannel_eq_opt_iff {F Lx Ly lam d₀ : ℝ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀)
    (α₁ α₂ β₁ β₂ : ℝ) :
    ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ =
        ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ α₁ α₂‖ ↔
      β₁ = α₁ ∧ β₂ = α₂ := by
  rw [norm_farFieldChannel_eq hF hLx hLy hlam hd₀,
    norm_farFieldChannel_opt hF hLx hLy hlam hd₀]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpref : 0 < Real.sqrt F * lam * (Lx * Ly) / (4 * Real.pi * d₀) := by positivity
  have hKx : 0 < electricalSize Lx lam * Real.pi := by
    rw [electricalSize_def]; positivity
  have hKy : 0 < electricalSize Ly lam * Real.pi := by
    rw [electricalSize_def]; positivity
  set s₁ := |Real.sinc (electricalSize Lx lam * Real.pi * (α₁ - β₁))|
  set s₂ := |Real.sinc (electricalSize Ly lam * Real.pi * (α₂ - β₂))|
  constructor
  · intro heq
    have hmul : s₁ * s₂ = 1 := by
      have h1 :
          (Real.sqrt F * lam * (Lx * Ly) / (4 * Real.pi * d₀)) * (s₁ * s₂) =
            (Real.sqrt F * lam * (Lx * Ly) / (4 * Real.pi * d₀)) * 1 := by
        linarith
      exact mul_left_cancel₀ hpref.ne' h1
    have hs₁_le : s₁ ≤ 1 := Real.abs_sinc_le_one _
    have hs₂_le : s₂ ≤ 1 := Real.abs_sinc_le_one _
    have hs₁_ge : 0 ≤ s₁ := abs_nonneg _
    have hs₂_ge : 0 ≤ s₂ := abs_nonneg _
    have hs₁_eq : s₁ = 1 := by nlinarith
    have hs₂_eq : s₂ = 1 := by nlinarith
    have hx0 : electricalSize Lx lam * Real.pi * (α₁ - β₁) = 0 :=
      (abs_sinc_eq_one_iff _).mp hs₁_eq
    have hy0 : electricalSize Ly lam * Real.pi * (α₂ - β₂) = 0 :=
      (abs_sinc_eq_one_iff _).mp hs₂_eq
    have hsub₁ : α₁ - β₁ = 0 := (mul_eq_zero.mp hx0).resolve_left hKx.ne'
    have hsub₂ : α₂ - β₂ = 0 := (mul_eq_zero.mp hy0).resolve_left hKy.ne'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    simp [s₁, s₂]

/-- `(α₁, α₂)` is a feasible maximizer of `(β₁, β₂) ↦ ‖H(β₁, β₂)‖` on `[-1, 1] × [-1, 1]`. -/
theorem isMaxOn_norm_farFieldChannel {F Lx Ly lam d₀ : ℝ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Icc (-1) 1) (hα₂ : α₂ ∈ Icc (-1) 1) :
    (α₁, α₂) ∈ Icc (-1) 1 ×ˢ Icc (-1) 1 ∧
      IsMaxOn (fun β : ℝ × ℝ ↦ ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β.1 β.2‖)
        (Icc (-1) 1 ×ˢ Icc (-1) 1) (α₁, α₂) :=
  ⟨mk_mem_prod hα₁ hα₂, fun β _ ↦ norm_farFieldChannel_le_opt hF hLx hLy hlam hd₀ α₁ α₂ β.1 β.2⟩

private lemma sinc_mul_pi_eq_zero_iff (t : ℝ) :
    Real.sinc (t * Real.pi) = 0 ↔ ∃ m : ℤ, m ≠ 0 ∧ t = m := by
  constructor
  · intro h
    have ht : t ≠ 0 := by
      rintro rfl
      simp at h
    have htpi : t * Real.pi ≠ 0 := mul_ne_zero ht Real.pi_ne_zero
    rw [Real.sinc_of_ne_zero htpi, div_eq_zero_iff] at h
    have hsin : Real.sin (t * Real.pi) = 0 := h.resolve_right htpi
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
    have htm : t = m := mul_right_cancel₀ Real.pi_ne_zero hm.symm
    refine ⟨m, ?_, htm⟩
    intro hm0
    rw [hm0, Int.cast_zero] at htm
    exact ht htm
  · rintro ⟨m, hm, rfl⟩
    have hm_ne : (m : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
    rw [Real.sinc_of_ne_zero hm_ne, Real.sin_int_mul_pi, zero_div]

/-- Characterization of the periodic zeros of the far-field channel `H(β₁, β₂)` under positive
physical parameters: `H(β₁, β₂) = 0` iff either `(L_x / λ)(α₁ - β₁)` or `(L_y / λ)(α₂ - β₂)` is a
nonzero integer. -/
theorem farFieldChannel_eq_zero_iff {F Lx Ly lam d₀ : ℝ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀)
    (α₁ α₂ β₁ β₂ : ℝ) :
    farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂ = 0 ↔
      (∃ m : ℤ, m ≠ 0 ∧ electricalSize Lx lam * (α₁ - β₁) = m) ∨
      (∃ m : ℤ, m ≠ 0 ∧ electricalSize Ly lam * (α₂ - β₂) = m) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpref : 0 < Real.sqrt F * lam * (Lx * Ly) / (4 * Real.pi * d₀) := by positivity
  rw [← norm_eq_zero, norm_farFieldChannel_eq hF hLx hLy hlam hd₀]
  simp only [mul_eq_zero, hpref.ne', false_or, abs_eq_zero]
  rw [mul_right_comm (electricalSize Lx lam) Real.pi (α₁ - β₁),
    mul_right_comm (electricalSize Ly lam) Real.pi (α₂ - β₂),
    sinc_mul_pi_eq_zero_iff, sinc_mul_pi_eq_zero_iff]

/-! ### 3. Received pilot signal squared, expected RSS, and achievable data rate -/

/-- Received pilot signal `y(β₁, β₂) = √P H(β₁, β₂) + ζ` for pilot power `P` and AWGN `ζ`. -/
def receivedSignal (F Lx Ly lam d₀ α₁ α₂ P β₁ β₂ : ℝ) (ζ : ℂ) : ℂ :=
  ((Real.sqrt P : ℝ) : ℂ) * farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂ + ζ

/-- Definitional unfolding of `receivedSignal`. -/
lemma receivedSignal_def (F Lx Ly lam d₀ α₁ α₂ P β₁ β₂ : ℝ) (ζ : ℂ) :
    receivedSignal F Lx Ly lam d₀ α₁ α₂ P β₁ β₂ ζ =
      ((Real.sqrt P : ℝ) : ℂ) * farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂ + ζ := rfl

/-- Received signal squared `r(β₁, β₂) = ‖y(β₁, β₂)‖²`. -/
def receivedSignalSq (F Lx Ly lam d₀ α₁ α₂ P β₁ β₂ : ℝ) (ζ : ℂ) : ℝ :=
  ‖receivedSignal F Lx Ly lam d₀ α₁ α₂ P β₁ β₂ ζ‖ ^ 2

/-- Definitional unfolding of `receivedSignalSq`. -/
lemma receivedSignalSq_def (F Lx Ly lam d₀ α₁ α₂ P β₁ β₂ : ℝ) (ζ : ℂ) :
    receivedSignalSq F Lx Ly lam d₀ α₁ α₂ P β₁ β₂ ζ =
      ‖receivedSignal F Lx Ly lam d₀ α₁ α₂ P β₁ β₂ ζ‖ ^ 2 := rfl

/-- Coordinate decomposition `r(β₁, β₂) = (a + n₁)² + (b + n₂)²` for `ζ = n₁ + j n₂` and
`√P H(β₁, β₂) = a + j b`. -/
theorem receivedSignalSq_eq_add_sq (F Lx Ly lam d₀ α₁ α₂ P β₁ β₂ n₁ n₂ : ℝ) :
    receivedSignalSq F Lx Ly lam d₀ α₁ α₂ P β₁ β₂ ((n₁ : ℂ) + (n₂ : ℂ) * Complex.I) =
      ((Real.sqrt P * (farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂).re) + n₁) ^ 2 +
        ((Real.sqrt P * (farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂).im) + n₂) ^ 2 := by
  rw [receivedSignalSq_def, receivedSignal_def, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  ring

/-- Expected received signal squared `μ(β₁, β₂) = P ‖H(β₁, β₂)‖² + σ²`. -/
def expectedRSS (F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ : ℝ) : ℝ :=
  P * ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ^ 2 + σ_sq

/-- Definitional unfolding of `expectedRSS`. -/
lemma expectedRSS_def (F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ : ℝ) :
    expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ =
      P * ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ^ 2 + σ_sq := rfl

private lemma integral_const_add_sq_of_hasLaw_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ) (a : ℝ) :
    Integrable (fun ω ↦ (a + X ω) ^ 2) μ ∧ ∫ ω, (a + X ω) ^ 2 ∂μ = a ^ 2 + v := by
  have hY : HasLaw (fun ω ↦ a + X ω) (gaussianReal a v) μ := by
    have hmap : HasLaw (fun x : ℝ ↦ a + 1 * x) (gaussianReal (a + 1 * 0) (1 * v))
        (gaussianReal 0 v) := by
      refine ⟨by fun_prop, ?_⟩
      simpa using TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 v a 1
    simpa using hmap.fun_comp hX
  have hL2 : MemLp (fun ω ↦ a + X ω) 2 μ := hY.memLp (memLp_id_gaussianReal 2)
  have hint : Integrable (fun ω ↦ (a + X ω) ^ 2) μ := hL2.integrable_sq
  have hmean : μ[fun ω ↦ a + X ω] = a := by
    rw [hY.integral_eq, integral_id_gaussianReal]
  have hvar : Var[fun ω ↦ a + X ω; μ] = v := by
    rw [hY.variance_eq, variance_id_gaussianReal]
  have hvar_eq : Var[fun ω ↦ a + X ω; μ] = ∫ ω, (a + X ω) ^ 2 ∂μ - (μ[fun ω ↦ a + X ω]) ^ 2 :=
    variance_eq_sub hL2
  rw [hmean, hvar] at hvar_eq
  refine ⟨hint, ?_⟩
  linarith

/-- Under `ζ = n₁ + j n₂` with `n₁, n₂ ~ N(0, σ² / 2)`, the expected received signal squared
equals `μ(β₁, β₂) = P ‖H(β₁, β₂)‖² + σ²`. -/
theorem integral_receivedSignalSq_eq_expectedRSS
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σ_sq)
    {n₁ n₂ : Ω → ℝ}
    (hn₁ : HasLaw n₁ (gaussianReal 0 ⟨σ_sq / 2, div_nonneg hσ zero_le_two⟩) μ)
    (hn₂ : HasLaw n₂ (gaussianReal 0 ⟨σ_sq / 2, div_nonneg hσ zero_le_two⟩) μ) :
    ∫ ω, receivedSignalSq F Lx Ly lam d₀ α₁ α₂ P β₁ β₂
        ((n₁ ω : ℂ) + (n₂ ω : ℂ) * Complex.I) ∂μ =
      expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ := by
  set H := farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂
  set a := Real.sqrt P * H.re
  set b := Real.sqrt P * H.im
  set v : ℝ≥0 := ⟨σ_sq / 2, div_nonneg hσ zero_le_two⟩
  have h1 := integral_const_add_sq_of_hasLaw_gaussianReal (v := v) hn₁ a
  have h2 := integral_const_add_sq_of_hasLaw_gaussianReal (v := v) hn₂ b
  have hfun :
      (fun ω ↦ receivedSignalSq F Lx Ly lam d₀ α₁ α₂ P β₁ β₂
        ((n₁ ω : ℂ) + (n₂ ω : ℂ) * Complex.I)) =
      fun ω ↦ (a + n₁ ω) ^ 2 + (b + n₂ ω) ^ 2 := by
    funext ω
    exact receivedSignalSq_eq_add_sq F Lx Ly lam d₀ α₁ α₂ P β₁ β₂ (n₁ ω) (n₂ ω)
  have hv : (v : ℝ) = σ_sq / 2 := rfl
  rw [hfun, integral_add h1.1 h2.1, h1.2, h2.2, hv, expectedRSS_def]
  have hab : a ^ 2 + b ^ 2 = P * ‖H‖ ^ 2 := by
    dsimp [a, b]
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hsq : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP
    calc
      (Real.sqrt P * H.re) ^ 2 + (Real.sqrt P * H.im) ^ 2
        = Real.sqrt P ^ 2 * (H.re * H.re + H.im * H.im) := by ring
      _ = P * (H.re * H.re + H.im * H.im) := by rw [hsq]
  linarith

/-- Upper bound `μ(β₁, β₂) ≤ μ(α₁, α₂)` for all `(β₁, β₂) ∈ ℝ²`. -/
theorem expectedRSS_le_opt {F Lx Ly lam d₀ P : ℝ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀) (hP : 0 < P)
    (σ_sq α₁ α₂ β₁ β₂ : ℝ) :
    expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ ≤
      expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq α₁ α₂ := by
  rw [expectedRSS_def, expectedRSS_def]
  have hnorm := norm_farFieldChannel_le_opt hF hLx hLy hlam hd₀ α₁ α₂ β₁ β₂
  have hsq :
      ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ^ 2 ≤
        ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ α₁ α₂‖ ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using hnorm)
  nlinarith

/-- Uniqueness of the maximizer of expected RSS: `μ(β₁, β₂) = μ(α₁, α₂)` iff
`(β₁, β₂) = (α₁, α₂)`. -/
theorem expectedRSS_eq_opt_iff {F Lx Ly lam d₀ P : ℝ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀) (hP : 0 < P)
    (σ_sq α₁ α₂ β₁ β₂ : ℝ) :
    expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ =
        expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq α₁ α₂ ↔
      β₁ = α₁ ∧ β₂ = α₂ := by
  rw [expectedRSS_def, expectedRSS_def, add_right_cancel_iff, mul_right_inj' hP.ne',
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact norm_farFieldChannel_eq_opt_iff hF hLx hLy hlam hd₀ α₁ α₂ β₁ β₂

/-- `(α₁, α₂)` is a feasible maximizer of `(β₁, β₂) ↦ μ(β₁, β₂)` on `[-1, 1] × [-1, 1]`. -/
theorem isMaxOn_expectedRSS {F Lx Ly lam d₀ P : ℝ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀) (hP : 0 < P)
    (σ_sq : ℝ) {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Icc (-1) 1) (hα₂ : α₂ ∈ Icc (-1) 1) :
    (α₁, α₂) ∈ Icc (-1) 1 ×ˢ Icc (-1) 1 ∧
      IsMaxOn (fun β : ℝ × ℝ ↦ expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq β.1 β.2)
        (Icc (-1) 1 ×ˢ Icc (-1) 1) (α₁, α₂) :=
  ⟨mk_mem_prod hα₁ hα₂,
    fun β _ ↦ expectedRSS_le_opt hF hLx hLy hlam hd₀ hP σ_sq α₁ α₂ β.1 β.2⟩

/-- Achievable user data rate `R(β₁, β₂) = log₂(1 + P ‖H(β₁, β₂)‖² / σ²)`. -/
def achievableRate (F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ : ℝ) : ℝ :=
  Real.logb 2 (1 + P * ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ^ 2 / σ_sq)

/-- Definitional unfolding of `achievableRate`. -/
lemma achievableRate_def (F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ : ℝ) :
    achievableRate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ =
      Real.logb 2 (1 + P * ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ^ 2 / σ_sq) := rfl

/-- `(α₁, α₂)` maximizes the achievable user data rate `R(β₁, β₂)` over all `(β₁, β₂) ∈ ℝ²`. -/
theorem achievableRate_le_opt {F Lx Ly lam d₀ P σ_sq : ℝ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀)
    (hP : 0 < P) (hσ : 0 < σ_sq) (α₁ α₂ β₁ β₂ : ℝ) :
    achievableRate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ ≤
      achievableRate F Lx Ly lam d₀ α₁ α₂ P σ_sq α₁ α₂ := by
  rw [achievableRate_def, achievableRate_def]
  have hnorm := norm_farFieldChannel_le_opt hF hLx hLy hlam hd₀ α₁ α₂ β₁ β₂
  have hsq :
      ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ^ 2 ≤
        ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ α₁ α₂‖ ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using hnorm)
  have hpos : 0 < 1 + P * ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ^ 2 / σ_sq := by
    positivity
  refine Real.logb_le_logb_of_le one_lt_two hpos ?_
  gcongr

/-- Uniqueness of the rate-maximizing phase shifts: `R(β₁, β₂) = R(α₁, α₂)` iff
`(β₁, β₂) = (α₁, α₂)`. -/
theorem achievableRate_eq_opt_iff {F Lx Ly lam d₀ P σ_sq : ℝ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀)
    (hP : 0 < P) (hσ : 0 < σ_sq) (α₁ α₂ β₁ β₂ : ℝ) :
    achievableRate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ =
        achievableRate F Lx Ly lam d₀ α₁ α₂ P σ_sq α₁ α₂ ↔
      β₁ = α₁ ∧ β₂ = α₂ := by
  constructor
  · intro heq
    rw [achievableRate_def, achievableRate_def] at heq
    have hpos₁ : 0 < 1 + P * ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ^ 2 / σ_sq := by
      positivity
    have hpos₂ : 0 < 1 + P * ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ α₁ α₂‖ ^ 2 / σ_sq := by
      positivity
    have harg :
        1 + P * ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ^ 2 / σ_sq =
          1 + P * ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ α₁ α₂‖ ^ 2 / σ_sq :=
      Real.logb_injOn_pos one_lt_two hpos₁ hpos₂ heq
    have hnorm_sq :
        ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ^ 2 =
          ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ α₁ α₂‖ ^ 2 := by
      have h1 : P * ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ^ 2 / σ_sq =
          P * ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ α₁ α₂‖ ^ 2 / σ_sq := by linarith
      have h2 : P * ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ^ 2 =
          P * ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ α₁ α₂‖ ^ 2 :=
        (div_left_inj₀ hσ.ne').mp h1
      exact mul_left_cancel₀ hP.ne' h2
    exact (norm_farFieldChannel_eq_opt_iff hF hLx hLy hlam hd₀ α₁ α₂ β₁ β₂).mp
      ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq)
  · rintro ⟨rfl, rfl⟩
    rfl

end Papers.arxiv_2301_03371
