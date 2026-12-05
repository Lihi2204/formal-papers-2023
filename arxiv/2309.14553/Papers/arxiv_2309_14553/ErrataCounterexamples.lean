module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Oleksandr
   Bobrovnikov, Noah Palmer, Ekaterina Pniushkova, Daniel Abramowicz, "Inverse non-linear
   problem of the long wave run-up on coast", arXiv:2309.14553 (v2),
   https://arxiv.org/abs/2309.14553. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Errata Counterexamples for `arXiv:2309.14553v2`

This module formalizes concrete counterexamples for three algebraic and typographical
discrepancies in Alexei Rybkin et al., *"Inverse non-linear problem of the long wave run-up on
coast"*, `arXiv:2309.14553v2`:

1. **Frequency exponent in the cosine transform (`Eqs. (4.8)` and `(4.11)`)**: comparing with
   `Eq. (4.6)` and the inverse Hankel integral shows the frequency weight is `k ^ (1 + 2 / m)`
   rather than `k ^ (1 + 1 / (2 * m))` (`erratum_cosine_exponent_mismatch`).
2. **Argument scaling in the shoreline equation (`Eqs. (4.15)` and `(4.17)`)**: substituting
   `λ = σ ^ 2` into `ψ̂₀(λ) = ψ₀(λ ^ 2)` (`Eq. (4.3)`) yields `ψ₀(σ ^ 4)` on the left-hand
   side alongside `σ ^ (-4 / m) [𝒜_{1/2 - 1/m} ...](σ ^ 2)`, whereas `Eqs. (4.15)` and `(4.17)`
   print `ψ₀(σ ^ 2)` on the left-hand side (`erratum_shoreline_scaling_mismatch`).
3. **Abel-type kernel exponents and weight (`Eq. (5.3)`)**: expanding `Eq. (4.19)` via the
   definition of `𝒜_{(m+2)/(2m)}` (`Eq. (4.16)`) produces `s * s ^ (2 / m) * (r + s) ^ (-(2 + m)
   / (2 * m)) * (r - s) ^ (-(2 + m) / (2 * m))`, whereas `Eq. (5.3)` omits the factor `s` and
   flips the signs of both `(2 + m) / (2 * m)` exponents
   (`erratum_convolution_kernel_sign_mismatch`).

All proofs in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2309_14553

/-- Counterexample to the frequency exponent in Eqs. (4.8) and (4.11) of `arXiv:2309.14553v2`:
comparing with Eq. (4.6) and the inverse Hankel integral shows the weight is `k ^ (1 + 2 / m)`
rather than `k ^ (1 + 1 / (2 * m))`. For every `m > 0` and every `k > 0` with `k ≠ 1`, these two
exponents yield distinct powers of `k`. -/
theorem erratum_cosine_exponent_mismatch {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (hk1 : k ≠ 1) :
    k ^ (1 + 1 / (2 * m)) ≠ k ^ (1 + 2 / m) := by
  rw [ne_eq, Real.rpow_right_inj hk hk1]
  have hm0 : m ≠ 0 := hm.ne'
  intro h
  have h1 : 1 / (2 * m) = 2 / m := by linarith
  field_simp at h1
  linarith

/-- Concrete instantiation of `erratum_cosine_exponent_mismatch` at `m = 1` and `k = 2`. -/
theorem erratum_cosine_exponent_mismatch_concrete :
    (2 : ℝ) ^ (1 + 1 / (2 * (1 : ℝ))) ≠ (2 : ℝ) ^ (1 + 2 / (1 : ℝ)) :=
  erratum_cosine_exponent_mismatch zero_lt_one zero_lt_two (by norm_num)

private lemma integral_shoreline_sq_eval (b : ℝ) :
    (∫ r in (0 : ℝ)..b, (Real.sqrt 6 * r) ^ 2) = 2 * b ^ 3 := by
  have hfn : (fun r : ℝ ↦ (Real.sqrt 6 * r) ^ 2) = fun r : ℝ ↦ (6 : ℝ) * r ^ 2 := by
    ext r
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  rw [hfn, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- Counterexample to the left-hand side scaling in Eqs. (4.15) and (4.17) of `arXiv:2309.14553v2`:
for `m = 2` (`q = Real.pi * Real.sqrt 6`) and shoreline energy `ψ_shoreline τ = τ ^ 2`, the true
initial energy profile `ψ₀ s = 2 * s` satisfies the corrected scaling identity
`ψ₀ (σ ^ 4) = σ ^ (-4 / 2) * ∫ r in 0..σ^2, ψ_shoreline (q * r / Real.pi)` for all `σ > 0`,
whereas evaluating `ψ₀ (σ ^ 2)` at `σ = 2` disagrees with the right-hand side (`8 ≠ 32`). -/
theorem erratum_shoreline_scaling_mismatch :
    let q : ℝ := Real.pi * Real.sqrt 6
    let ψ_shoreline : ℝ → ℝ := fun τ ↦ τ ^ 2
    let ψ₀ : ℝ → ℝ := fun s ↦ 2 * s
    (∀ {σ : ℝ}, 0 < σ →
      ψ₀ (σ ^ 4) = σ ^ (-(4 : ℝ) / 2) * ∫ r in (0 : ℝ)..(σ ^ 2), ψ_shoreline (q * r / Real.pi)) ∧
    ψ₀ ((2 : ℝ) ^ 2) ≠
      (2 : ℝ) ^ (-2 : ℝ) * ∫ r in (0 : ℝ)..((2 : ℝ) ^ 2), ψ_shoreline (q * r / Real.pi) := by
  dsimp only
  have harg : ∀ r : ℝ, ((Real.pi * Real.sqrt 6) * r / Real.pi) ^ 2 = (Real.sqrt 6 * r) ^ 2 := by
    intro r
    rw [mul_assoc, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  refine ⟨fun {σ} hσ ↦ ?_, ?_⟩
  · simp_rw [harg, integral_shoreline_sq_eval]
    have hpow : σ ^ (-(4 : ℝ) / 2) = (σ ^ 2)⁻¹ := by
      have hexp : -(4 : ℝ) / 2 = -(2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hσ.le, Real.rpow_two]
    rw [hpow]
    have hσ0 : σ ≠ 0 := hσ.ne'
    field_simp
  · have hfn : (fun r : ℝ ↦ ((Real.pi * Real.sqrt 6) * r / Real.pi) ^ 2) =
        fun r : ℝ ↦ (Real.sqrt 6 * r) ^ 2 := funext harg
    rw [hfn, integral_shoreline_sq_eval]
    norm_num

private lemma one_sub_rpow_three_fourths_le {x : ℝ} (hx1 : x ≤ 1) :
    (1 - x) ^ ((3 : ℝ) / 4) ≤ 1 - (3 / 4) * x := by
  have h1 : 0 ≤ 1 - (3 / 4) * x := by linarith
  refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) h1 ?_
  have hpow : ((1 - x) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = (1 - x) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hx1)]
    norm_num
  rw [hpow]
  nlinarith [sq_nonneg (9 * x - 88 / 9), sq_nonneg x]

private lemma integrable_kernel_true :
    IntervalIntegrable
      (fun s : ℝ ↦ s * s ^ ((2 : ℝ) / 4) * (1 - s ^ 2) ^ (-(2 + 4 : ℝ) / (2 * 4)))
      MeasureTheory.volume 0 1 := by
  have hdom0 : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (-(3 : ℝ) / 4))
      MeasureTheory.volume (1 - 0) (1 - 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (r := -(3 : ℝ) / 4) (a := 0) (b := 1)
      (by norm_num)).comp_sub_left 1
  have hdom : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (-(3 : ℝ) / 4))
      MeasureTheory.volume 0 1 := by
    simpa using hdom0.symm
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun s : ℝ ↦ s * s ^ ((2 : ℝ) / 4) * (1 - s ^ 2) ^ (-(2 + 4 : ℝ) / (2 * 4)))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)) :=
    ((measurable_id.mul (measurable_id.pow_const _)).mul
      ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).aestronglyMeasurable
  refine hdom.mono_fun' hmeas ?_
  rw [Set.uIoc_of_le zero_le_one]
  refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
  dsimp only
  have hs0 : 0 ≤ s := hs.1.le
  have hs1 : s ≤ 1 := hs.2
  have h2 : s ^ ((2 : ℝ) / 4) ≤ 1 := by
    simpa using Real.rpow_le_rpow hs0 hs1 (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 4)
  have hnonneg : 0 ≤ s * s ^ ((2 : ℝ) / 4) * (1 - s ^ 2) ^ (-(2 + 4 : ℝ) / (2 * 4)) :=
    mul_nonneg (mul_nonneg hs0 (Real.rpow_nonneg hs0 _)) (Real.rpow_nonneg (by nlinarith) _)
  rw [Real.norm_of_nonneg hnonneg]
  by_cases hs_lt : s < 1
  · have hexp : -(2 + 4 : ℝ) / (2 * 4) = -(3 : ℝ) / 4 := by norm_num
    rw [hexp]
    have hrpow : (1 - s ^ 2) ^ (-(3 : ℝ) / 4) ≤ (1 - s) ^ (-(3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs_lt) (by nlinarith) (by norm_num)
    have hsmul : s * s ^ ((2 : ℝ) / 4) ≤ 1 := by nlinarith [Real.rpow_nonneg hs0 ((2 : ℝ) / 4)]
    have hrnonneg : 0 ≤ (1 - s ^ 2) ^ (-(3 : ℝ) / 4) := Real.rpow_nonneg (by nlinarith) _
    nlinarith
  · have hs_eq : s = 1 := le_antisymm hs1 (not_lt.mp hs_lt)
    subst hs_eq
    norm_num

private lemma integrable_kernel_printed :
    IntervalIntegrable
      (fun s : ℝ ↦ s ^ ((2 : ℝ) / 4) * (1 + s) ^ ((2 + 4 : ℝ) / (2 * 4)) *
        (1 - s) ^ ((2 + 4 : ℝ) / (2 * 4)))
      MeasureTheory.volume 0 1 :=
  Continuous.intervalIntegrable
    (((continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).mul
      ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num))).mul
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num)))
    0 1

private lemma rpow_pow_four {x r : ℝ} (hx : 0 ≤ x) : (x ^ r) ^ (4 : ℕ) = x ^ (r * 4) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Counterexample to the kernel exponents and weight in Eq. (5.3) of `arXiv:2309.14553v2`:
for `m = 4`, `r = 1`, and `ψ₀ s = 1`, the true integrand from Eq. (4.19)
`s * s ^ (2 / 4) * (1 - s ^ 2) ^ (-(2 + 4) / (2 * 4))` differs from the printed integrand in
Eq. (5.3) `s ^ (2 / 4) * (1 + s) ^ ((2 + 4) / (2 * 4)) * (1 - s) ^ ((2 + 4) / (2 * 4))` at
`s = 1 / 2`, and their integrals over `(0, 1)` are unequal (`∫ printed ≤ 19 / 42 < 17 / 30 ≤
∫ true`). -/
theorem erratum_convolution_kernel_sign_mismatch :
    let f_true : ℝ → ℝ :=
      fun s ↦ s * s ^ ((2 : ℝ) / 4) * (1 - s ^ 2) ^ (-(2 + 4 : ℝ) / (2 * 4))
    let f_printed : ℝ → ℝ :=
      fun s ↦ s ^ ((2 : ℝ) / 4) * (1 + s) ^ ((2 + 4 : ℝ) / (2 * 4)) *
        (1 - s) ^ ((2 + 4 : ℝ) / (2 * 4))
    f_true (1 / 2) ≠ f_printed (1 / 2) ∧
    (∫ s in (0 : ℝ)..(1 : ℝ), f_true s) ≠ ∫ s in (0 : ℝ)..(1 : ℝ), f_printed s := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h
    have hpow4 := congrArg (fun x : ℝ ↦ x ^ (4 : ℕ)) h
    rw [mul_pow, mul_pow, mul_pow, mul_pow,
      rpow_pow_four (by norm_num), rpow_pow_four (by norm_num),
      rpow_pow_four (by norm_num), rpow_pow_four (by norm_num)] at hpow4
    norm_num at hpow4
  · have hlower : (17 : ℝ) / 30 ≤
        ∫ s in (0 : ℝ)..(1 : ℝ),
          s * s ^ ((2 : ℝ) / 4) * (1 - s ^ 2) ^ (-(2 + 4 : ℝ) / (2 * 4)) := by
      have hint_l : (∫ s in (0 : ℝ)..(1 : ℝ),
          (s ^ ((3 : ℝ) / 2) + (3 / 4) * s ^ ((7 : ℝ) / 2))) = 17 / 30 := by
        rw [intervalIntegral.integral_add
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
            ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _),
          intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
          integral_rpow (Or.inl (by norm_num))]
        norm_num
      rw [← hint_l]
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).add
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _))
        integrable_kernel_true ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
        MeasureTheory.ae_restrict_of_ae (MeasureTheory.ae_iff.mpr (by simp :
          MeasureTheory.volume {s : ℝ | ¬s ≠ 0} = 0)),
        MeasureTheory.ae_restrict_of_ae (MeasureTheory.ae_iff.mpr (by simp :
          MeasureTheory.volume {s : ℝ | ¬s ≠ 1} = 0))]
        with s hs hsne0 hsne1
      have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hsne0)
      have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hsne1
      have hsq_pos : 0 < 1 - s ^ 2 := by nlinarith
      have hbern : (1 - s ^ 2) ^ ((3 : ℝ) / 4) ≤ 1 - (3 / 4) * s ^ 2 :=
        one_sub_rpow_three_fourths_le (by nlinarith)
      have hinv_ge : 1 + (3 / 4) * s ^ 2 ≤ (1 - s ^ 2) ^ (-(2 + 4 : ℝ) / (2 * 4)) := by
        rw [show -(2 + 4 : ℝ) / (2 * 4) = -((3 : ℝ) / 4) by norm_num, Real.rpow_neg hsq_pos.le]
        have h1 : (1 - (3 / 4) * s ^ 2)⁻¹ ≤ ((1 - s ^ 2) ^ ((3 : ℝ) / 4))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hsq_pos _) hbern
        have h2 : 1 + (3 / 4) * s ^ 2 ≤ (1 - (3 / 4) * s ^ 2)⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ (by nlinarith)]; nlinarith [sq_nonneg (s ^ 2)]
        linarith
      have hspow : s * s ^ ((2 : ℝ) / 4) = s ^ ((3 : ℝ) / 2) := by
        conv_lhs => arg 1; rw [← Real.rpow_one s]
        rw [← Real.rpow_add hs_pos]; norm_num
      have hspow7 : s ^ ((3 : ℝ) / 2) * s ^ 2 = s ^ ((7 : ℝ) / 2) := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs_pos]; norm_num
      rw [hspow]
      calc s ^ ((3 : ℝ) / 2) + (3 / 4) * s ^ ((7 : ℝ) / 2)
          = s ^ ((3 : ℝ) / 2) * (1 + (3 / 4) * s ^ 2) := by rw [← hspow7]; ring
        _ ≤ s ^ ((3 : ℝ) / 2) * (1 - s ^ 2) ^ (-(2 + 4 : ℝ) / (2 * 4)) :=
            mul_le_mul_of_nonneg_left hinv_ge (Real.rpow_nonneg hs.1 _)
    have hupper : (∫ s in (0 : ℝ)..(1 : ℝ),
          s ^ ((2 : ℝ) / 4) * (1 + s) ^ ((2 + 4 : ℝ) / (2 * 4)) *
            (1 - s) ^ ((2 + 4 : ℝ) / (2 * 4))) ≤ 19 / 42 := by
      have hint_u : (∫ s in (0 : ℝ)..(1 : ℝ),
          (s ^ ((1 : ℝ) / 2) - (3 / 4) * s ^ ((5 : ℝ) / 2))) = 19 / 42 := by
        rw [intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
            ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _),
          intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
          integral_rpow (Or.inl (by norm_num))]
        norm_num
      rw [← hint_u]
      refine intervalIntegral.integral_mono_on zero_le_one integrable_kernel_printed
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).sub
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)) fun s hs ↦ ?_
      rw [show (2 + 4 : ℝ) / (2 * 4) = (3 : ℝ) / 4 by norm_num,
        show (2 : ℝ) / 4 = (1 : ℝ) / 2 by norm_num, mul_assoc,
        ← Real.mul_rpow (by linarith [hs.1]) (by linarith [hs.2]),
        show (1 + s) * (1 - s) = 1 - s ^ 2 by ring]
      have hbern : (1 - s ^ 2) ^ ((3 : ℝ) / 4) ≤ 1 - (3 / 4) * s ^ 2 :=
        one_sub_rpow_three_fourths_le (by nlinarith [hs.1, hs.2])
      have hspow5 : s ^ ((1 : ℝ) / 2) * s ^ 2 = s ^ ((5 : ℝ) / 2) := by
        by_cases hsz : s = 0
        · subst hsz; norm_num
        · rw [← Real.rpow_natCast s 2, ← Real.rpow_add (lt_of_le_of_ne hs.1 (Ne.symm hsz))]
          norm_num
      calc s ^ ((1 : ℝ) / 2) * (1 - s ^ 2) ^ ((3 : ℝ) / 4)
          ≤ s ^ ((1 : ℝ) / 2) * (1 - (3 / 4) * s ^ 2) :=
            mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg hs.1 _)
        _ = s ^ ((1 : ℝ) / 2) - (3 / 4) * s ^ ((5 : ℝ) / 2) := by rw [← hspow5]; ring
    linarith

end Papers.arxiv_2309_14553
