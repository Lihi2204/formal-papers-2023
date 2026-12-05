module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay
   Mishra, Mojtaba Soltanalian, "Quantized Phase-Shift Design of Active IRS for Integrated
   Sensing and Communications", arXiv:2303.05701 (v1), https://arxiv.org/abs/2303.05701, DOI:
   https://doi.org/10.1109/ICASSPW59220.2023.10193039. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Papers.arxiv_2303_05701.Model

/-!
# MaRLI Relaxation Operator and Discrete Phase-Shift Quantization

This module formalizes the rounding notation from Section 1 (`ICASSP_2023.tex:98`) and the
$M$-ary unimodular sequence design via relaxed power method-like iteration (MaRLI) relaxation and
quantization operator from Section 4 (`\eqref{St23}`, `ICASSP_2023.tex:406-416`) of Esmaeilbeig,
Eamaz, Mishra, and Soltanalian, *Quantized Phase-Shift Design of Active IRS for Integrated
Sensing and Communications* (`arXiv:2303.05701v1`).

## Main declarations

- `nearestInt`, `fractPart`: nearest-integer rounding `[x]` breaking half-integer ties upward and
  centered fractional residual `{x} = x - [x]`.
- `nearestInt_is_closest`, `nearestInt_half_tie`, `abs_fractPart_le_half`: optimality and error
  bounds for `[x]` and `{x}`.
- `marliQuantize`, `marliQuantize_mem_polyphaseSet`, `norm_marliQuantize`: exact projection onto
  the `M`-ary polyphase constellation `Ω_M^ι`.
- `marliRelaxationScalar`, `marliRelaxationStep`, `marliRelaxationScalar_zero_params`,
  `marliRelaxationScalar_tendsto_quantize`, `marliQuantize_tendsto_unitPhase`,
  `marliRelaxationScalar_tendsto_unitPhase_of_nu2_zero`: asymptotic quantization convergence for
  `0 < ν_1, ν_2` and continuous-phase (`M → ∞`) behavior.

## Source correspondence

- `ICASSP_2023.tex` (`arXiv:2303.05701v1`):
  - Section 1 (`ICASSP_2023.tex:98`): `[x]` and `{x} = x - [x]`.
  - Section 4 (`ICASSP_2023.tex:406-416`), Eq. (28).
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2303_05701

/-! ### 1. Nearest-Integer Rounding `[x]` and Centered Residual `{x}` (`ICASSP_2023.tex:98`) -/

/-- Nearest integer `[x]` choosing the larger integer on half-integer ties (`ICASSP_2023.tex:98`),
matching Mathlib's `round x`. -/
def nearestInt (x : ℝ) : ℤ :=
  round x

theorem nearestInt_def (x : ℝ) : nearestInt x = round x := by
  rfl

/-- Centered fractional residual `{x} = x - [x]` (`ICASSP_2023.tex:98`). -/
def fractPart (x : ℝ) : ℝ :=
  x - (nearestInt x : ℝ)

theorem fractPart_def (x : ℝ) : fractPart x = x - (nearestInt x : ℝ) := by
  rfl

/-- `[x]` minimizes distance to `ℤ`: `|x - [x]| ≤ |x - z|` for every `z : ℤ`. -/
theorem nearestInt_is_closest (x : ℝ) (z : ℤ) :
    |x - (nearestInt x : ℝ)| ≤ |x - (z : ℝ)| := by
  rw [nearestInt_def]
  exact round_le x z

/-- On a half-integer tie `x = k + 1 / 2`, `[x]` selects the larger integer `k + 1`. -/
theorem nearestInt_half_tie (k : ℤ) : nearestInt ((k : ℝ) + 1 / 2) = k + 1 := by
  rw [nearestInt_def, round_eq]
  have h : ((k : ℝ) + 1 / 2) + 1 / 2 = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
  rw [h, Int.floor_intCast]

/-- The centered fractional residual satisfies `|{x}| ≤ 1 / 2`. -/
theorem abs_fractPart_le_half (x : ℝ) : |fractPart x| ≤ 1 / 2 := by
  rw [fractPart_def, nearestInt_def]
  exact abs_sub_round x

/-! ### 2. MaRLI Quantization and Relaxation Operator (`\eqref{St23}`) -/

/-- Exact `M`-ary phase quantization operator `z ↦ exp(j (2π / M) [M arg(z) / (2π)])`. -/
def marliQuantize (M : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I *
    ((2 * Real.pi / (M : ℝ) * (nearestInt ((M : ℝ) * Complex.arg z / (2 * Real.pi)) : ℝ) :
      ℝ) : ℂ))

theorem marliQuantize_def (M : ℕ) (z : ℂ) :
    marliQuantize M z = Complex.exp (Complex.I *
      ((2 * Real.pi / (M : ℝ) * (nearestInt ((M : ℝ) * Complex.arg z / (2 * Real.pi)) : ℝ) :
        ℝ) : ℂ)) := by
  rfl

/-- Every entry produced by `marliQuantize M` has unit modulus. -/
@[simp]
theorem norm_marliQuantize (M : ℕ) (z : ℂ) : ‖marliQuantize M z‖ = 1 := by
  rw [marliQuantize_def]
  exact Complex.norm_exp_I_mul_ofReal _

/-- For `0 < M`, applying `marliQuantize M` entrywise lands in `polyphaseSet ι M` (`Ω_M^ι`),
reducing arbitrary integer rounding indices modulo `M`. -/
theorem marliQuantize_mem_polyphaseSet {ι : Type*} {M : ℕ} (hM : 0 < M) (v : ι → ℂ) :
    (fun l ↦ marliQuantize M (v l)) ∈ polyphaseSet ι M := by
  rw [mem_polyphaseSet_iff]
  intro l
  set k : ℤ := nearestInt ((M : ℝ) * Complex.arg (v l) / (2 * Real.pi))
  set r : ℤ := k % (M : ℤ)
  set q : ℤ := k / (M : ℤ)
  have hM0 : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM.ne'
  have hMpos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have hr0 : 0 ≤ r := Int.emod_nonneg k hM0
  have hrM : r < (M : ℤ) := Int.emod_lt_of_pos k hMpos
  have hk_eq : k = (M : ℤ) * q + r := (Int.mul_ediv_add_emod k M).symm
  let rNat : ℕ := r.toNat
  have hrNat_cast : (rNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hrNat_lt : rNat < M := by
    rw [← Int.ofNat_lt, hrNat_cast]
    exact hrM
  refine ⟨2 * Real.pi * (rNat : ℝ) / (M : ℝ),
    mem_quantizedPhaseSet_iff.mpr ⟨rNat, hrNat_lt, rfl⟩, ?_⟩
  rw [marliQuantize_def]
  have hMreal : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsplit : Complex.I *
      ((2 * Real.pi / (M : ℝ) * (k : ℝ) : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (rNat : ℝ) / (M : ℝ) : ℝ) : ℂ) +
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hkr : (k : ℝ) = (M : ℝ) * (q : ℝ) + (rNat : ℝ) := by
      have hcast := congrArg (Int.cast : ℤ → ℝ) hk_eq
      push_cast at hcast
      rw [← hrNat_cast] at hcast
      simpa using hcast
    rw [hkr]
    push_cast
    field_simp [hMreal]
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Scalar MaRLI relaxation step (`\eqref{St23}`):
`|z|^{e^{-ν_1 t}} * exp(j * (2π / M) * ([q] + {q} * e^{-ν_2 t}))` where `q = M arg(z) / (2π)`. -/
def marliRelaxationScalar (M : ℕ) (ν₁ ν₂ t : ℝ) (z : ℂ) : ℂ :=
  let q : ℝ := (M : ℝ) * Complex.arg z / (2 * Real.pi)
  ((‖z‖ ^ Real.exp (-ν₁ * t) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi / (M : ℝ) *
      ((nearestInt q : ℝ) + fractPart q * Real.exp (-ν₂ * t)) : ℝ) : ℂ))

theorem marliRelaxationScalar_def (M : ℕ) (ν₁ ν₂ t : ℝ) (z : ℂ) :
    marliRelaxationScalar M ν₁ ν₂ t z =
      let q : ℝ := (M : ℝ) * Complex.arg z / (2 * Real.pi)
      ((‖z‖ ^ Real.exp (-ν₁ * t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi / (M : ℝ) *
          ((nearestInt q : ℝ) + fractPart q * Real.exp (-ν₂ * t)) : ℝ) : ℂ)) := by
  rfl

/-- Vector MaRLI phase-shift update `\bar{I} ∘ marliRelaxationScalar` (`\eqref{St23}`) acting on
the first `ι` coordinates of a relaxed `(ι ⊕ Unit) ⊕ Unit` iterate `w`. -/
def marliRelaxationStep {ι : Type*} (M : ℕ) (ν₁ ν₂ t : ℝ) (w : (ι ⊕ Unit) ⊕ Unit → ℂ) :
    ι → ℂ :=
  fun l ↦ marliRelaxationScalar M ν₁ ν₂ t (w (Sum.inl (Sum.inl l)))

theorem marliRelaxationStep_def {ι : Type*} (M : ℕ) (ν₁ ν₂ t : ℝ)
    (w : (ι ⊕ Unit) ⊕ Unit → ℂ) :
    marliRelaxationStep M ν₁ ν₂ t w =
      fun l ↦ marliRelaxationScalar M ν₁ ν₂ t (w (Sum.inl (Sum.inl l))) := by
  rfl

/-- At `ν_1 = ν_2 = 0` (`M ≠ 0`), `marliRelaxationScalar M 0 0 t z` equals `z` itself, preserving
its amplitude `‖z‖` rather than normalizing to unit modulus (`ICASSP_2023.tex:412-415`). -/
theorem marliRelaxationScalar_zero_params {M : ℕ} (hM : M ≠ 0) (t : ℝ) (z : ℂ) :
    marliRelaxationScalar M 0 0 t z = z := by
  rw [marliRelaxationScalar_def]
  dsimp only
  have hMreal : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  simp only [neg_zero, zero_mul, Real.exp_zero, Real.rpow_one, mul_one, fractPart_def,
    add_sub_cancel]
  have hphase : 2 * Real.pi / (M : ℝ) * ((M : ℝ) * Complex.arg z / (2 * Real.pi)) =
      Complex.arg z := by
    field_simp [hMreal, hpi]
  rw [hphase, mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]

private lemma tendsto_exp_neg_mul_atTop {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun t : ℕ ↦ Real.exp (-ν * (t : ℝ))) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t : ℕ ↦ ν * (t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hν
  have hcomp : Tendsto (fun t : ℕ ↦ Real.exp (-(ν * (t : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  simpa only [neg_mul] using hcomp

/-- **MaRLI quantization convergence (`\eqref{St23}`)**: for `0 < ν_1`, `0 < ν_2`, and nonzero `z`,
`marliRelaxationScalar M ν₁ ν₂ t z` converges as `t → ∞` to `marliQuantize M z`. -/
theorem marliRelaxationScalar_tendsto_quantize (M : ℕ) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun t : ℕ ↦ marliRelaxationScalar M ν₁ ν₂ (t : ℝ) z)
      atTop (𝓝 (marliQuantize M z)) := by
  simp only [marliRelaxationScalar_def, marliQuantize_def]
  set q : ℝ := (M : ℝ) * Complex.arg z / (2 * Real.pi)
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hamp : Tendsto (fun t : ℕ ↦ ((‖z‖ ^ Real.exp (-ν₁ * (t : ℝ)) : ℝ) : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
    have hpow : Tendsto (fun t : ℕ ↦ ‖z‖ ^ Real.exp (-ν₁ * (t : ℝ))) atTop (𝓝 (‖z‖ ^ (0 : ℝ))) :=
      tendsto_const_nhds.rpow (tendsto_exp_neg_mul_atTop hν₁) (Or.inl hnorm_ne)
    rw [Real.rpow_zero] at hpow
    simpa only [Function.comp_def, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hpow
  have harg : Tendsto (fun t : ℕ ↦ Complex.exp (Complex.I * ((2 * Real.pi / (M : ℝ) *
      ((nearestInt q : ℝ) + fractPart q * Real.exp (-ν₂ * (t : ℝ))) : ℝ) : ℂ)))
      atTop (𝓝 (Complex.exp (Complex.I *
        ((2 * Real.pi / (M : ℝ) * (nearestInt q : ℝ) : ℝ) : ℂ)))) := by
    have hlin : Tendsto (fun t : ℕ ↦ 2 * Real.pi / (M : ℝ) *
        ((nearestInt q : ℝ) + fractPart q * Real.exp (-ν₂ * (t : ℝ))))
        atTop (𝓝 (2 * Real.pi / (M : ℝ) * (nearestInt q : ℝ))) := by
      have hsub : Tendsto (fun t : ℕ ↦ (nearestInt q : ℝ) +
          fractPart q * Real.exp (-ν₂ * (t : ℝ))) atTop (𝓝 (nearestInt q : ℝ)) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.mul (tendsto_exp_neg_mul_atTop hν₂))
      exact tendsto_const_nhds.mul hsub
    have hlinC : Tendsto (fun t : ℕ ↦ ((2 * Real.pi / (M : ℝ) *
        ((nearestInt q : ℝ) + fractPart q * Real.exp (-ν₂ * (t : ℝ))) : ℝ) : ℂ))
        atTop (𝓝 (((2 * Real.pi / (M : ℝ) * (nearestInt q : ℝ) : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hlin
    have hc : Tendsto (fun t : ℕ ↦ Complex.I * ((2 * Real.pi / (M : ℝ) *
        ((nearestInt q : ℝ) + fractPart q * Real.exp (-ν₂ * (t : ℝ))) : ℝ) : ℂ))
        atTop (𝓝 (Complex.I * ((2 * Real.pi / (M : ℝ) * (nearestInt q : ℝ) : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul hlinC
    exact Complex.continuous_exp.continuousAt.tendsto.comp hc
  simpa using hamp.mul harg

/-- **Continuous-phase limit (`M → ∞`)**: as the number of quantization levels `M → ∞`,
`marliQuantize M z` converges to the exact unit-modulus phase projection `exp(j arg(z))`. -/
theorem marliQuantize_tendsto_unitPhase (z : ℂ) :
    Tendsto (fun M : ℕ ↦ marliQuantize M z) atTop
      (𝓝 (Complex.exp (Complex.I * (Complex.arg z : ℂ)))) := by
  simp only [marliQuantize_def]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hbound : ∀ᶠ M : ℕ in atTop,
      ‖2 * Real.pi / (M : ℝ) *
        (nearestInt ((M : ℝ) * Complex.arg z / (2 * Real.pi)) : ℝ) - Complex.arg z‖ ≤
      Real.pi / (M : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hM)
    have hM0 : (M : ℝ) ≠ 0 := hMpos.ne'
    set q : ℝ := (M : ℝ) * Complex.arg z / (2 * Real.pi)
    have hdiff : 2 * Real.pi / (M : ℝ) * (nearestInt q : ℝ) - Complex.arg z =
        -(2 * Real.pi / (M : ℝ) * fractPart q) := by
      rw [fractPart_def]
      dsimp only [q]
      field_simp [hM0, hpi]
      ring
    rw [hdiff, Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_nonneg (div_nonneg (by positivity) hMpos.le)]
    calc (2 * Real.pi / (M : ℝ)) * |fractPart q|
        ≤ (2 * Real.pi / (M : ℝ)) * (1 / 2) := by
          gcongr
          exact abs_fractPart_le_half q
      _ = Real.pi / (M : ℝ) := by ring
  have hpi_lim : Tendsto (fun M : ℕ ↦ Real.pi / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have harg : Tendsto (fun M : ℕ ↦
      2 * Real.pi / (M : ℝ) * (nearestInt ((M : ℝ) * Complex.arg z / (2 * Real.pi)) : ℝ))
      atTop (𝓝 (Complex.arg z)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hpi_lim)
  have hargC : Tendsto (fun M : ℕ ↦
      ((2 * Real.pi / (M : ℝ) *
        (nearestInt ((M : ℝ) * Complex.arg z / (2 * Real.pi)) : ℝ) : ℝ) : ℂ))
      atTop (𝓝 ((Complex.arg z : ℂ))) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp harg
  have hc : Tendsto (fun M : ℕ ↦ Complex.I *
      ((2 * Real.pi / (M : ℝ) *
        (nearestInt ((M : ℝ) * Complex.arg z / (2 * Real.pi)) : ℝ) : ℝ) : ℂ))
      atTop (𝓝 (Complex.I * (Complex.arg z : ℂ))) :=
    tendsto_const_nhds.mul hargC
  exact Complex.continuous_exp.continuousAt.tendsto.comp hc

/-- Setting `ν_2 = 0` and `0 < ν_1` yields convergence as `t → ∞` (for any fixed `M ≠ 0` and
`z ≠ 0`) to the continuous-valued unit-modulus phase projection `exp(j arg(z))`. -/
theorem marliRelaxationScalar_tendsto_unitPhase_of_nu2_zero {M : ℕ} (hM : M ≠ 0)
    {ν₁ : ℝ} (hν₁ : 0 < ν₁) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun t : ℕ ↦ marliRelaxationScalar M ν₁ 0 (t : ℝ) z) atTop
      (𝓝 (Complex.exp (Complex.I * (Complex.arg z : ℂ)))) := by
  have hMreal : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hsimp : (fun t : ℕ ↦ marliRelaxationScalar M ν₁ 0 (t : ℝ) z) =
      fun t : ℕ ↦ ((‖z‖ ^ Real.exp (-ν₁ * (t : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
    ext t
    rw [marliRelaxationScalar_def]
    dsimp only
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, fractPart_def, add_sub_cancel]
    have hphase : 2 * Real.pi / (M : ℝ) * ((M : ℝ) * Complex.arg z / (2 * Real.pi)) =
        Complex.arg z := by
      field_simp [hMreal, hpi]
    rw [hphase]
  rw [hsimp]
  have hamp : Tendsto (fun t : ℕ ↦ ((‖z‖ ^ Real.exp (-ν₁ * (t : ℝ)) : ℝ) : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
    have hpow : Tendsto (fun t : ℕ ↦ ‖z‖ ^ Real.exp (-ν₁ * (t : ℝ))) atTop (𝓝 (‖z‖ ^ (0 : ℝ))) :=
      tendsto_const_nhds.rpow (tendsto_exp_neg_mul_atTop hν₁) (Or.inl hnorm_ne)
    rw [Real.rpow_zero] at hpow
    simpa only [Function.comp_def, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hpow
  simpa using hamp.mul tendsto_const_nhds

end Papers.arxiv_2303_05701
