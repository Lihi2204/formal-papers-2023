module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Laskin, "Stretched Coherent States",
   arXiv:2302.07563 (v1), https://arxiv.org/abs/2302.07563v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07563.HilbertSpaceLaws
public import Papers.arxiv_2302_07563.Displacement
public import Papers.arxiv_2302_07563.SqueezedAndNumber

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Source Statement Discrepancies and Non-Vacuity (`arXiv:2302.07563v1`)

Formalizes the standing-hypothesis non-vacuity witness and explicit counterexamples (under standard
Lean axioms only) for the six localized Case-1 statement discrepancies in Nick Laskin,
*Stretched Coherent States* (`arXiv:2302.07563v1`):
1. `eq7.22` (L207): writes `1 / √(n!)` instead of `1 / n!` in the `(a†)^n |0⟩` series.
2. `eq8.3` / `eq8.11` (L255, L335): states a literal `ℂ`-integral instead of the covering-space
   Cesàro average (both at `σ = 1` where an extraneous `2π` appears and at `σ = 1/2` off the
   diagonal where the principal-branch cut leaves a nonzero angular integral).
3. `eq8.12` (L365): principal-branch `ζ^σ` fails temporal stability across the negative real axis
   (whereas the covering-space lift `coveringCoherentState` satisfies it unconditionally).
4. `eq9.5` (L683–685): writes `|ζ|^{2σ} - exp(2 i υ θ) sinh(ρ^υ) cosh(ρ^υ)` instead of
   `(ζ^σ)² - exp(i υ θ) sinh(ρ^υ) cosh(ρ^υ)`.
5. `eq10.10` display (L822–828): writes `1 / √m` instead of `1 / √(m!)` in the double series.
6. `eq30` (L844–850): includes an extraneous `1 / π` prefactor (both in the covering-space limit
   and over `ℂ`).

## Main declarations

* `Papers.arxiv_2302_07563.standing_hypotheses_nonvacuous`
* `Papers.arxiv_2302_07563.erratum_eq7_22_not_summable`,
  `Papers.arxiv_2302_07563.erratum_eq7_22_term_ne`
* `Papers.arxiv_2302_07563.erratum_eq8_11_sigma_one_diag`,
  `Papers.arxiv_2302_07563.erratum_eq8_11_off_diag`
* `Papers.arxiv_2302_07563.erratum_eq8_12_branch_cut`
* `Papers.arxiv_2302_07563.erratum_eq9_5_zeta_term`,
  `Papers.arxiv_2302_07563.erratum_eq9_5_phase_term`
* `Papers.arxiv_2302_07563.erratum_eq10_10_sqrt_m_ne`
* `Papers.arxiv_2302_07563.erratum_eq30_covering_limit`,
  `Papers.arxiv_2302_07563.erratum_eq30_complex_plane`

## Source correspondence

* `N_Laskin_Stretched_Coherent_States_20230215.tex` (`arXiv:2302.07563v1`), lines 207, 255, 335,
  365, 683–685, 822–828, and 844–850.
-/

public section

noncomputable section

open Complex Filter MeasureTheory PaperLib.SymmetricFock Set Submodule SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace Nat Topology

namespace Papers.arxiv_2302_07563

/-! ### 0. Standing-Hypothesis Non-Vacuity -/

/-- Non-vacuity witness for the standing assumptions `0 < σ ≤ 1`, `0 < υ ≤ 1`, `ζ ≠ 0`, `ξ ≠ 0`
and non-degeneracy of the stretched coherent and stretched squeezed stretched coherent states. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (σ υ : ℝ) (ζ ξ : ℂ),
      0 < σ ∧ σ ≤ 1 ∧ 0 < υ ∧ υ ≤ 1 ∧ ζ ≠ 0 ∧ ξ ≠ 0 ∧
        ‖stretchedCoherentState σ ζ‖ = 1 ∧
        ‖stretchedSqueezedStretchedCoherentState σ υ ζ ξ‖ = 1 ∧
        stretchedCoherentState σ ζ ≠ vacuumState := by
  refine ⟨1 / 2, 1 / 2, 1 + Complex.I, 1 + Complex.I, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, norm_stretchedCoherentState _ _,
    norm_stretchedSqueezedStretchedCoherentState _ _ _ _, ?_⟩
  · intro h; have := congrArg Complex.re h; norm_num at this
  · intro h; have := congrArg Complex.re h; norm_num at this
  · intro h
    have hin := congrArg (fun x : SymFock ℂ ↦ ‖⟪numberState 0, x⟫_ℂ‖) h
    have hlhs : ‖⟪numberState 0, stretchedCoherentState (1 / 2) (1 + Complex.I)⟫_ℂ‖ =
        Real.exp (-‖1 + Complex.I‖ / 2) := by
      rw [inner_numberState_stretchedCoherentState]
      simp only [Nat.cast_zero, mul_zero, Complex.cpow_zero, Nat.factorial_zero, Nat.cast_one,
        Real.sqrt_one, Complex.ofReal_one, div_one, mul_one,
        show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one]
      rw [show -((‖1 + Complex.I‖ : ℝ) : ℂ) / 2 = (((-‖1 + Complex.I‖ / 2 : ℝ)) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hrhs : ‖⟪numberState 0, vacuumState⟫_ℂ‖ = 1 := by
      rw [← numberState_zero, inner_numberState]; simp
    have hnorm : 0 < ‖1 + Complex.I‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have := congrArg Complex.re h0; norm_num at this
    rw [hlhs, hrhs] at hin
    exact (Real.exp_lt_one_iff.mpr (by linarith)).ne hin

/-! ### 1. Erratum 1 (`eq7.22`, L207): Missing `1 / √(n!)` Factor -/

/-- Counterexample to literal `eq7.22` (L207): at `σ = 1` (`0 < σ ≤ 1`) and `ζ = 1 ≠ 0`, the
literal series with `1 / √(n!)` instead of `1 / n!` fails to be `Summable` in `SymFock ℂ`. -/
theorem erratum_eq7_22_not_summable :
    ¬ Summable (fun n : ℕ ↦
      (Complex.exp (-((‖(1 : ℂ)‖ ^ (2 * (1 : ℝ)) : ℝ) : ℂ) / 2) *
        ((1 : ℂ) ^ (1 : ℂ)) ^ n / ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ)) •
        (iterCreate n vacuumFinite : SymFock ℂ)) := by
  have hterm :
      (fun n : ℕ ↦
        (Complex.exp (-((‖(1 : ℂ)‖ ^ (2 * (1 : ℝ)) : ℝ) : ℂ) / 2) *
          ((1 : ℂ) ^ (1 : ℂ)) ^ n / ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ)) •
          (iterCreate n vacuumFinite : SymFock ℂ)) =
        fun n : ℕ ↦ ((Real.exp (-1 / 2) : ℝ) : ℂ) • numberState n := by
    ext1 n
    have hsn : ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne'
    have hiter : (iterCreate n vacuumFinite : SymFock ℂ) =
        ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ) • numberState n := by
      rw [numberState_eq_iterCreate_vacuum n, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne',
        Complex.ofReal_one, one_smul]
    rw [hiter, smul_smul]
    simp only [norm_one, Real.one_rpow, Complex.ofReal_one, Complex.cpow_one, one_pow, mul_one,
      div_mul_cancel₀ _ hsn]
    rw [show (-1 / 2 : ℂ) = (((-1 / 2 : ℝ)) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
  rw [hterm]
  intro hsum
  have ht := hsum.tendsto_cofinite_zero.norm
  have hconst : (fun n : ℕ ↦ ‖((Real.exp (-1 / 2) : ℝ) : ℂ) • numberState n‖) =
      fun _ : ℕ ↦ Real.exp (-1 / 2) := by
    ext1 n
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_numberState, mul_one]
  rw [hconst, Nat.cofinite_eq_atTop, norm_zero, tendsto_const_nhds_iff] at ht
  exact (Real.exp_pos (-1 / 2)).ne' ht

/-- Counterexample to literal `eq7.22` (L207) at `n = 2`, `σ = 1`, `ζ = 1`: the `|2⟩`-coefficient
of the literal `eq7.22` term (`exp(-1/2)`) differs from
`⟪numberState 2, stretchedCoherentState 1 1⟫` (`exp(-1/2) / √2`). -/
theorem erratum_eq7_22_term_ne :
    ⟪numberState 2,
      (Complex.exp (-((‖(1 : ℂ)‖ ^ (2 * (1 : ℝ)) : ℝ) : ℂ) / 2) *
        ((1 : ℂ) ^ (1 : ℂ)) ^ 2 / ((Real.sqrt ((2 : ℕ)! : ℝ) : ℝ) : ℂ)) •
        (iterCreate 2 vacuumFinite : SymFock ℂ)⟫_ℂ ≠
      ⟪numberState 2, stretchedCoherentState 1 1⟫_ℂ := by
  have hs2 : ((Real.sqrt ((2 : ℕ)! : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos 2))).ne'
  have hiter : (iterCreate 2 vacuumFinite : SymFock ℂ) =
      ((Real.sqrt ((2 : ℕ)! : ℝ) : ℝ) : ℂ) • numberState 2 := by
    rw [numberState_eq_iterCreate_vacuum 2, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos 2))).ne',
      Complex.ofReal_one, one_smul]
  have hlhs :
      ⟪numberState 2,
        (Complex.exp (-((‖(1 : ℂ)‖ ^ (2 * (1 : ℝ)) : ℝ) : ℂ) / 2) *
          ((1 : ℂ) ^ (1 : ℂ)) ^ 2 / ((Real.sqrt ((2 : ℕ)! : ℝ) : ℝ) : ℂ)) •
          (iterCreate 2 vacuumFinite : SymFock ℂ)⟫_ℂ =
        Complex.exp (-1 / 2) := by
    rw [hiter, smul_smul]
    simp only [norm_one, Real.one_rpow, Complex.ofReal_one, Complex.cpow_one, one_pow, mul_one,
      div_mul_cancel₀ _ hs2, inner_smul_right, inner_numberState, ↓reduceIte, mul_one]
  have hrhs : ⟪numberState 2, stretchedCoherentState 1 1⟫_ℂ =
      Complex.exp (-1 / 2) / ((Real.sqrt ((2 : ℕ)! : ℝ) : ℝ) : ℂ) := by
    rw [inner_numberState_stretchedCoherentState]
    simp only [norm_one, Real.one_rpow, Complex.ofReal_one, Complex.one_cpow, one_div]
    rw [← div_eq_mul_inv]
  rw [hlhs, hrhs]
  intro heq
  have hexp : Complex.exp (-1 / 2) ≠ 0 := Complex.exp_ne_zero _
  have h1 : (1 : ℂ) = ((Real.sqrt ((2 : ℕ)! : ℝ) : ℝ) : ℂ)⁻¹ :=
    mul_left_cancel₀ hexp (by rw [mul_one, ← div_eq_mul_inv]; exact heq)
  have hreal : (1 : ℝ) = Real.sqrt 2 := by
    have hinv := congrArg Inv.inv h1
    rw [inv_one, inv_inv] at hinv
    have := congrArg Complex.re hinv
    simpa using this
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hreal
  norm_num [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)] at hsq

/-! ### 2. Erratum 2 (`eq8.3` / `eq8.11`, L255, L335): Literal `ℂ`-Integral Failure -/

private theorem integral_complex_coherent_diag_eq_pi :
    ∫ ζ : ℂ,
      ((‖ζ‖ ^ (2 * ((1 : ℝ) - 1)) : ℝ) : ℂ) *
        (⟪numberState 0, stretchedCoherentState 1 ζ⟫_ℂ *
          ⟪stretchedCoherentState 1 ζ, numberState 0⟫_ℂ) =
      (Real.pi : ℂ) := by
  let F : ℂ → ℂ := fun ζ ↦
    ((‖ζ‖ ^ (2 * ((1 : ℝ) - 1)) : ℝ) : ℂ) *
      (⟪numberState 0, stretchedCoherentState 1 ζ⟫_ℂ *
        ⟪stretchedCoherentState 1 ζ, numberState 0⟫_ℂ)
  change ∫ ζ : ℂ, F ζ = (Real.pi : ℂ)
  rw [← Complex.integral_comp_polarCoord_symm F]
  have hcon :
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • F (Complex.polarCoord.symm p) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ((p.1 * Real.exp (-p.1 ^ 2) : ℝ) : ℂ) * (1 : ℂ) := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    have hr : 0 < p.1 := mem_Ioi.mp hp.1
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hF : F (Complex.polarCoord.symm p) = ((Real.exp (-p.1 ^ 2) : ℝ) : ℂ) := by
      dsimp only [F]
      rw [inner_numberState_stretchedCoherentState, inner_stretchedCoherentState_numberState,
        hnorm]
      simp only [sub_self, mul_zero, Real.rpow_zero, Complex.ofReal_one, one_mul, Nat.cast_zero,
        Complex.cpow_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, div_one, pow_zero,
        mul_one, show (2 : ℝ) * 1 = 2 by ring, Real.rpow_two]
      rw [← Complex.exp_add, show -((p.1 ^ 2 : ℝ) : ℂ) / 2 + -((p.1 ^ 2 : ℝ) : ℂ) / 2 =
          (((-p.1 ^ 2 : ℝ)) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    rw [hF, Complex.real_smul, ← Complex.ofReal_mul, mul_one]
  rw [polarCoord_target, hcon, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ ↦ ((r * Real.exp (-r ^ 2) : ℝ) : ℂ)) (fun _ : ℝ ↦ (1 : ℂ))
      (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)]
  have hrad_mom := integral_coveringWeight_moment one_pos 0
  have hrad : ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-r ^ 2) = 1 / 2 := by
    have hcongr :
        (∫ r in Set.Ioi (0 : ℝ),
            r ^ (2 * ((0 : ℕ) : ℝ) * 1 + 1) * coveringWeight 1 (r ^ 2) *
              Real.exp (-r ^ (2 * (1 : ℝ)))) =
          2 * ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-r ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [coveringWeight_one]
      have h2 : (r : ℝ) ^ (2 * (1 : ℝ)) = r ^ 2 := by
        rw [mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Real.rpow_one, h2]
      ring
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul] at hrad_mom
    linarith [hrad_mom, hcongr]
  have hang : ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
    rw [setIntegral_const, Complex.real_smul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    push_cast; ring
  rw [integral_complex_ofReal, hrad, hang, ← Complex.ofReal_mul]
  congr 1; ring

/-- Counterexample to literal `eq8.11` (L335) at `σ = 1` (`0 < σ ≤ 1`): the literal `ℂ`-integral
at `φ = ψ = |0⟩` evaluates to `2 * π ≠ 1 = ⟪|0⟩, |0⟩⟫_ℂ`. -/
theorem erratum_eq8_11_sigma_one_diag :
    ((2 * (1 : ℝ) : ℝ) : ℂ) *
      ∫ ζ : ℂ,
        ((‖ζ‖ ^ (2 * ((1 : ℝ) - 1)) : ℝ) : ℂ) *
          (⟪numberState 0, stretchedCoherentState 1 ζ⟫_ℂ *
            ⟪stretchedCoherentState 1 ζ, numberState 0⟫_ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) ∧
    ((2 * (1 : ℝ) : ℝ) : ℂ) *
      ∫ ζ : ℂ,
        ((‖ζ‖ ^ (2 * ((1 : ℝ) - 1)) : ℝ) : ℂ) *
          (⟪numberState 0, stretchedCoherentState 1 ζ⟫_ℂ *
            ⟪stretchedCoherentState 1 ζ, numberState 0⟫_ℂ) ≠
      ⟪numberState 0, numberState 0⟫_ℂ := by
  rw [integral_complex_coherent_diag_eq_pi]
  refine ⟨by push_cast; ring, ?_⟩
  simp only [inner_numberState, ↓reduceIte]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.one_re] at hre
  linarith [Real.pi_gt_three]

/-- Counterexample to literal `eq8.11` (L335) at `σ = 1 / 2` (`0 < σ ≤ 1`), off-diagonal
`φ = |0⟩`, `ψ = |1⟩`: because principal-branch `ζ^{1/2}` ranges over angles `(-π/2, π/2)` rather
than covering `(-π, π]`, the literal `ℂ`-integral is nonzero (`4 * Γ(3/2) ≠ 0 = ⟪|0⟩, |1⟩⟫_ℂ`). -/
theorem erratum_eq8_11_off_diag :
    ((2 * (1 / 2 : ℝ) : ℝ) : ℂ) *
      ∫ ζ : ℂ,
        ((‖ζ‖ ^ (2 * ((1 / 2 : ℝ) - 1)) : ℝ) : ℂ) *
          (⟪numberState 0, stretchedCoherentState (1 / 2) ζ⟫_ℂ *
            ⟪stretchedCoherentState (1 / 2) ζ, numberState 1⟫_ℂ) ≠
      ⟪numberState 0, numberState 1⟫_ℂ := by
  let F : ℂ → ℂ := fun ζ ↦
    ((‖ζ‖ ^ (2 * ((1 / 2 : ℝ) - 1)) : ℝ) : ℂ) *
      (⟪numberState 0, stretchedCoherentState (1 / 2) ζ⟫_ℂ *
        ⟪stretchedCoherentState (1 / 2) ζ, numberState 1⟫_ℂ)
  have h12 : (2 * (1 / 2 : ℝ) : ℝ) = 1 := by norm_num
  rw [h12, Complex.ofReal_one, one_mul, inner_numberState]
  simp only [zero_ne_one, ↓reduceIte]
  change ∫ ζ : ℂ, F ζ ≠ 0
  rw [← Complex.integral_comp_polarCoord_symm F]
  have hcon :
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • F (Complex.polarCoord.symm p) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ((p.1 ^ (1 / 2 : ℝ) * Real.exp (-p.1) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((p.2 : ℂ) / 2)) := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    have hr : 0 < p.1 := mem_Ioi.mp hp.1
    have hθ : p.2 ∈ Set.Ioc (-Real.pi) Real.pi := Ioo_subset_Ioc_self hp.2
    have hpol : Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp (Complex.I * p.2) := by
      rw [Complex.polarCoord_symm_apply, mul_comm Complex.I (p.2 : ℂ), Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hcp : (Complex.polarCoord.symm p) ^ ((1 / 2 : ℝ) : ℂ) =
        ((p.1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((1 / 2 : ℝ) * p.2)) := by
      rw [hpol, ← coveringParam_eq_cpow hr.le (by norm_num : (0 : ℝ) < 1 / 2) hθ, coveringParam_def]
    have hconj : conj ((Complex.polarCoord.symm p) ^ ((1 / 2 : ℝ) : ℂ)) =
        ((p.1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((p.2 : ℂ) / 2)) := by
      rw [hcp, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 2; push_cast; ring
    have h0 : ⟪numberState 0, stretchedCoherentState (1 / 2) (Complex.polarCoord.symm p)⟫_ℂ =
        ((Real.exp (-p.1 / 2) : ℝ) : ℂ) := by
      rw [inner_numberState_stretchedCoherentState, hnorm]
      simp only [Nat.cast_zero, mul_zero, Complex.cpow_zero, Nat.factorial_zero, Nat.cast_one,
        Real.sqrt_one, Complex.ofReal_one, div_one, mul_one,
        show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one]
      rw [show -(p.1 : ℂ) / 2 = (((-p.1 / 2 : ℝ)) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    have h1 : ⟪stretchedCoherentState (1 / 2) (Complex.polarCoord.symm p), numberState 1⟫_ℂ =
        ((Real.exp (-p.1 / 2) : ℝ) : ℂ) * ((p.1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((p.2 : ℂ) / 2)) := by
      rw [inner_stretchedCoherentState_numberState, hnorm, hconj]
      simp only [Nat.cast_one, pow_one, Nat.factorial_one, Real.sqrt_one, Complex.ofReal_one,
        div_one, show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one]
      rw [show -(p.1 : ℂ) / 2 = (((-p.1 / 2 : ℝ)) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
      ring
    have hrpow : p.1 * p.1 ^ (2 * ((1 / 2 : ℝ) - 1)) = 1 := by
      rw [show (2 : ℝ) * ((1 / 2 : ℝ) - 1) = -1 by norm_num, Real.rpow_neg_one,
        mul_inv_cancel₀ hr.ne']
    have hexp : Real.exp (-p.1 / 2) * Real.exp (-p.1 / 2) = Real.exp (-p.1) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [F]
    rw [h0, h1, hnorm, Complex.real_smul]
    calc
      (p.1 : ℂ) *
          (((p.1 ^ (2 * ((1 / 2 : ℝ) - 1)) : ℝ) : ℂ) *
            (((Real.exp (-p.1 / 2) : ℝ) : ℂ) *
              (((Real.exp (-p.1 / 2) : ℝ) : ℂ) * ((p.1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * ((p.2 : ℂ) / 2)))))
        = (((p.1 * p.1 ^ (2 * ((1 / 2 : ℝ) - 1))) *
              (Real.exp (-p.1 / 2) * Real.exp (-p.1 / 2)) * p.1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((p.2 : ℂ) / 2)) := by push_cast; ring
      _ = ((p.1 ^ (1 / 2 : ℝ) * Real.exp (-p.1) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((p.2 : ℂ) / 2)) := by
          rw [hrpow, one_mul, hexp, mul_comm (Real.exp (-p.1)) (p.1 ^ (1 / 2 : ℝ))]
  rw [polarCoord_target, hcon, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ ↦ ((r ^ (1 / 2 : ℝ) * Real.exp (-r) : ℝ) : ℂ))
      (fun θ : ℝ ↦ Complex.exp (-Complex.I * ((θ : ℂ) / 2)))
      (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)]
  have hrad : ∫ r in Set.Ioi (0 : ℝ), r ^ (1 / 2 : ℝ) * Real.exp (-r) = Real.Gamma (3 / 2) := by
    have hr := integral_rpow_mul_exp_neg_rpow (p := 1) (q := 1 / 2) one_pos (by norm_num)
    simp only [Real.rpow_one, show (1 / 2 + 1) / (1 : ℝ) = 3 / 2 by norm_num] at hr
    rw [div_one, one_mul] at hr
    exact hr
  have hang :
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp (-Complex.I * ((θ : ℂ) / 2)) = (4 : ℂ) := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    let G : ℝ → ℂ := fun θ ↦ (2 * Complex.I) * Complex.exp (-Complex.I * ((θ : ℂ) / 2))
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt G (Complex.exp (-Complex.I * ((θ : ℂ) / 2))) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) θ := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ ↦ -Complex.I * ((x : ℂ) / 2)) (-Complex.I / 2) θ :=
        ((h1.div_const (2 : ℂ)).const_mul (-Complex.I)).congr_deriv (by ring)
      have h3 := ((Complex.hasDerivAt_exp _).comp θ h2).const_mul (2 * Complex.I)
      refine h3.congr_deriv ?_
      have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        2 * Complex.I * (Complex.exp (-Complex.I * ((θ : ℂ) / 2)) * (-Complex.I / 2))
          = -(Complex.I * Complex.I) * Complex.exp (-Complex.I * ((θ : ℂ) / 2)) := by ring
        _ = Complex.exp (-Complex.I * ((θ : ℂ) / 2)) := by rw [hi2]; ring
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (-Complex.I * ((θ : ℂ) / 2)))
        volume (-Real.pi) Real.pi :=
      (Continuous.cexp (continuous_const.mul
        (Complex.continuous_ofReal.div_const 2))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [G]
    have hp : Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2)) = -Complex.I := by
      rw [show -Complex.I * ((Real.pi : ℂ) / 2) = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [inv_I]
    have hm : Complex.exp (-Complex.I * (((-Real.pi : ℝ) : ℂ) / 2)) = Complex.I := by
      rw [show -Complex.I * (((-Real.pi : ℝ) : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hp, hm]
    calc
      2 * Complex.I * -Complex.I - 2 * Complex.I * Complex.I
        = -(4 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = 4 := by rw [Complex.I_mul_I]; ring
  rw [integral_complex_ofReal, hrad, hang]
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).ne')
    (by norm_num)

/-! ### 3. Erratum 3 (`eq8.12`, L365): Branch-Cut Discontinuity Under Time Evolution -/

/-- Counterexample to literal `eq8.12` (L365) with principal-branch `ζ^σ`: at `σ = 1/2`
(`0 < σ ≤ 1`), `ω = 1`, `t = π / 2`, `ζ = 1 ≠ 0`, `timeEvolution` flips the phase by `π / 2`
(`-i`), whereas crossing the negative real axis jumps the principal branch to `+i`. -/
theorem erratum_eq8_12_branch_cut :
    timeEvolution 1 (Real.pi / 2) (stretchedCoherentState (1 / 2) 1) ≠
      stretchedCoherentState (1 / 2)
        (Complex.exp (-Complex.I * ((1 * (Real.pi / 2) / (1 / 2) : ℝ) : ℂ)) * 1) := by
  intro heq
  have hin := congrArg (fun x : SymFock ℂ ↦ ⟪numberState 1, x⟫_ℂ) heq
  have hlhs :
      ⟪numberState 1, timeEvolution 1 (Real.pi / 2) (stretchedCoherentState (1 / 2) 1)⟫_ℂ =
        Complex.exp (-1 / 2) * (-Complex.I) := by
    rw [stretchedCoherentState_def, Complex.one_cpow, timeEvolution_coherentState,
      show Complex.exp (-Complex.I * ((1 * (Real.pi / 2) : ℝ) : ℂ)) * 1 = -Complex.I by
        rw [mul_one, show -Complex.I * ((1 * (Real.pi / 2) : ℝ) : ℂ) =
            -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp [inv_I],
      ← stretchedCoherentState_one, inner_numberState_stretchedCoherentState]
    simp only [norm_neg, Complex.norm_I, Real.one_rpow, Complex.ofReal_one,
      Complex.cpow_one, Nat.cast_one, mul_one, Nat.factorial_one, Real.sqrt_one,
      div_one]
  have hrhs :
      ⟪numberState 1, stretchedCoherentState (1 / 2)
          (Complex.exp (-Complex.I * ((1 * (Real.pi / 2) / (1 / 2) : ℝ) : ℂ)) * 1)⟫_ℂ =
        Complex.exp (-1 / 2) * Complex.I := by
    have hrot : Complex.exp (-Complex.I * ((1 * (Real.pi / 2) / (1 / 2) : ℝ) : ℂ)) * 1 =
        (-1 : ℂ) := by
      rw [mul_one, show -Complex.I * ((1 * (Real.pi / 2) / (1 / 2) : ℝ) : ℂ) =
          -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    have hpow : (-1 : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = Complex.I := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0), Complex.log,
        norm_neg, norm_one, Real.log_one, Complex.ofReal_zero, zero_add, Complex.arg_neg_one,
        show (((Real.pi : ℝ) : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ) =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hrot, inner_numberState_stretchedCoherentState, norm_neg, norm_one, Real.one_rpow,
      Complex.ofReal_one, Nat.cast_one, mul_one, hpow]
    simp only [Nat.factorial_one, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, div_one]
  rw [hlhs, hrhs] at hin
  have hne : -Complex.I = Complex.I := mul_left_cancel₀ (Complex.exp_ne_zero _) hin
  have him := congrArg Complex.im hne
  norm_num at him

/-! ### 4. Erratum 4 (`eq9.5`, L683–685): Wrong `ζ` and `θ` Prefactors in `⟨a²⟩` -/

/-- First counterexample to literal `eq9.5` (L683–685): at `σ = 1`, `υ = 1`, `ζ = i ≠ 0`,
`ξ = 0` (`ρ = 0`, `θ = 0`), the true expectation is `(i)² = -1`, whereas the paper's literal RHS
writes `|ζ|^{2σ} = 1`. -/
theorem erratum_eq9_5_zeta_term :
    ⟪stretchedSqueezedStretchedCoherentState 1 1 Complex.I 0,
      annihil ⟨annihil ⟨stretchedSqueezedStretchedCoherentState 1 1 Complex.I 0,
          stretchedSqueezedStretchedCoherentState_mem_annihil_domain 1 1 Complex.I 0⟩,
        annihil_mem_annihil_domain
          (stretchedSqueezedStretchedCoherentState_mem_photonNumber_domain 1 1 Complex.I 0)⟩⟫_ℂ ≠
      ((‖Complex.I‖ ^ (2 * (1 : ℝ)) : ℝ) : ℂ) -
        Complex.exp (2 * Complex.I * (1 : ℝ) * (0 : ℝ)) *
          Real.sinh ((0 : ℝ) ^ (1 : ℝ)) * Real.cosh ((0 : ℝ) ^ (1 : ℝ)) := by
  rw [inner_stretchedSqueezedStretchedCoherentState_annihil_sq_zero 1 one_pos Complex.I]
  simp [Complex.I_sq]
  norm_num

/-- Second counterexample to literal `eq9.5` (L683–685): at `σ = 1`, `υ = 1`, `ζ = 0`,
`ξ = i = 1 * exp(i π / 2)` (`ρ = 1`, `θ = π / 2`), the true expectation is `-i sinh 1 cosh 1`,
whereas the paper's literal `exp(2 i υ θ)` yields `+sinh 1 cosh 1`. -/
theorem erratum_eq9_5_phase_term :
    ⟪stretchedSqueezedStretchedCoherentState 1 1 0
        ((1 : ℝ) * Complex.exp (Complex.I * (Real.pi / 2))),
      annihil ⟨annihil ⟨stretchedSqueezedStretchedCoherentState 1 1 0
            ((1 : ℝ) * Complex.exp (Complex.I * (Real.pi / 2))),
          stretchedSqueezedStretchedCoherentState_mem_annihil_domain 1 1 0 _⟩,
        annihil_mem_annihil_domain
          (stretchedSqueezedStretchedCoherentState_mem_photonNumber_domain 1 1 0 _)⟩⟫_ℂ ≠
      ((‖(0 : ℂ)‖ ^ (2 * (1 : ℝ)) : ℝ) : ℂ) -
        Complex.exp (2 * Complex.I * (1 : ℝ) * (Real.pi / 2 : ℝ)) *
          Real.sinh ((1 : ℝ) ^ (1 : ℝ)) * Real.cosh ((1 : ℝ) ^ (1 : ℝ)) := by
  have hpi2 : (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hpi2, inner_stretchedSqueezedStretchedCoherentState_annihil_sq_polar 1
    (by norm_num : (0 : ℝ) ≤ 1) one_pos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ 0]
  have h0 : ((0 : ℂ) ^ ((1 : ℝ) : ℂ)) ^ 2 = 0 := by simp
  have hp1 : Complex.exp (Complex.I * ((1 : ℝ) * ((Real.pi / 2 : ℝ) : ℂ))) = Complex.I := by
    rw [show Complex.I * ((1 : ℝ) * ((Real.pi / 2 : ℝ) : ℂ)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hp2 : Complex.exp (2 * Complex.I * (1 : ℝ) * (Real.pi / 2 : ℝ)) = -1 := by
    rw [show 2 * Complex.I * (1 : ℝ) * ((Real.pi / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  rw [h0, hp1, hp2]
  simp only [Real.one_rpow, norm_zero, show (2 : ℝ) * 1 = 2 by ring,
    Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), Complex.ofReal_zero, zero_sub]
  intro heq
  have him := congrArg Complex.im heq
  simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul] at him
  have hpos : 0 < Real.sinh 1 * Real.cosh 1 :=
    mul_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
  linarith

/-! ### 5. Erratum 5 (`eq10.10` Display, L822–828): `1 / √m` vs `1 / √(m!)` -/

/-- Counterexample to the literal `eq10.10` number-state double series (L822–828): at `σ = 1`,
`α = 1`, `ζ = 1`, `m = 3`, replacing `1 / √(m!)` by `1 / √m` gives `exp(-2) * 8 / √3`, which is
unequal to `⟪numberState 3, modifiedStretchedCoherentState 1 1 1⟫_ℂ = exp(-2) * 8 / √6`. -/
theorem erratum_eq10_10_sqrt_m_ne :
    Complex.exp (conj ((1 : ℂ) ^ (1 : ℂ)) * (1 : ℂ) ^ (1 : ℂ) -
        (1 : ℂ) ^ (1 : ℂ) * conj ((1 : ℂ) ^ (1 : ℂ))) *
      Complex.exp (-((‖(1 : ℂ)‖ ^ (2 * (1 : ℝ)) + ‖(1 : ℂ)‖ ^ (2 * (1 : ℝ)) : ℝ) : ℂ) / 2) *
      ∑' n : ℕ,
        ((1 : ℂ) ^ ((1 : ℂ) * n) / ((Real.sqrt (3 : ℝ) : ℝ) : ℂ)) *
          ((1 : ℂ) ^ (1 : ℂ)) ^ ((3 : ℤ) - n) *
          (Polynomial.genLaguerre ℂ ((3 : ℂ) - n) n).eval
            ((‖(1 : ℂ)‖ ^ (2 * (1 : ℝ)) : ℝ) : ℂ) ≠
      ⟪numberState 3, modifiedStretchedCoherentState 1 1 1⟫_ℂ := by
  have hlhs :
      Complex.exp (conj ((1 : ℂ) ^ (1 : ℂ)) * (1 : ℂ) ^ (1 : ℂ) -
          (1 : ℂ) ^ (1 : ℂ) * conj ((1 : ℂ) ^ (1 : ℂ))) *
        Complex.exp (-((‖(1 : ℂ)‖ ^ (2 * (1 : ℝ)) + ‖(1 : ℂ)‖ ^ (2 * (1 : ℝ)) : ℝ) : ℂ) / 2) *
        ∑' n : ℕ,
          ((1 : ℂ) ^ ((1 : ℂ) * n) / ((Real.sqrt (3 : ℝ) : ℝ) : ℂ)) *
            ((1 : ℂ) ^ (1 : ℂ)) ^ ((3 : ℤ) - n) *
            (Polynomial.genLaguerre ℂ ((3 : ℂ) - n) n).eval
              ((‖(1 : ℂ)‖ ^ (2 * (1 : ℝ)) : ℝ) : ℂ) =
        Complex.exp (-2) * 8 / ((Real.sqrt 3 : ℝ) : ℂ) := by
    have hsum :
        (∑' n : ℕ,
          ((1 : ℂ) ^ ((1 : ℂ) * n) / ((Real.sqrt (3 : ℝ) : ℝ) : ℂ)) *
            ((1 : ℂ) ^ (1 : ℂ)) ^ ((3 : ℤ) - n) *
            (Polynomial.genLaguerre ℂ ((3 : ℂ) - n) n).eval
              ((‖(1 : ℂ)‖ ^ (2 * (1 : ℝ)) : ℝ) : ℂ)) =
          (1 / ((Real.sqrt 3 : ℝ) : ℂ)) * (Complex.exp (-1) * 8) := by
      have hcon :
          (fun n : ℕ ↦
            ((1 : ℂ) ^ ((1 : ℂ) * n) / ((Real.sqrt (3 : ℝ) : ℝ) : ℂ)) *
              ((1 : ℂ) ^ (1 : ℂ)) ^ ((3 : ℤ) - n) *
              (Polynomial.genLaguerre ℂ ((3 : ℂ) - n) n).eval
                ((‖(1 : ℂ)‖ ^ (2 * (1 : ℝ)) : ℝ) : ℂ)) =
          fun n : ℕ ↦
            (1 / ((Real.sqrt 3 : ℝ) : ℂ)) *
              ((Polynomial.genLaguerre ℂ ((3 : ℂ) - n) n).eval 1 * (1 : ℂ) ^ n) := by
        ext1 n
        simp only [Complex.one_cpow, one_zpow, mul_one, norm_one, Real.one_rpow,
          Complex.ofReal_one, one_pow]
      rw [hcon, tsum_mul_left, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
        tsum_genLaguerre_sub_mul_pow_eq 3 1 1]
      norm_num
    rw [hsum]
    simp only [Complex.one_cpow, map_one, mul_one, sub_self, Complex.exp_zero, norm_one,
      Real.one_rpow, one_mul]
    rw [show (-((1 + 1 : ℝ) : ℂ) / 2) = (-1 : ℂ) by push_cast; norm_num]
    rw [show Complex.exp (-1) * (1 / ((Real.sqrt 3 : ℝ) : ℂ) * (Complex.exp (-1) * 8)) =
        (Complex.exp (-1) * Complex.exp (-1)) * 8 / ((Real.sqrt 3 : ℝ) : ℂ) by ring,
      ← Complex.exp_add, show (-1 : ℂ) + -1 = -2 by norm_num]
  have hrhs : ⟪numberState 3, modifiedStretchedCoherentState 1 1 1⟫_ℂ =
      Complex.exp (-2) * 8 / ((Real.sqrt 6 : ℝ) : ℂ) := by
    have hmod : modifiedStretchedCoherentState 1 1 1 = coherentState 2 := by
      rw [modifiedStretchedCoherentState_eq_phase_smul, stretchedDisplacement_one,
        stretchedCoherentState_one, ← weylOp_vacuum_eq_coherentState 1, weylOp_comp_apply,
        weylOp_vacuum_eq_coherentState]
      simp [show (1 : ℂ) + 1 = 2 by norm_num]
    rw [hmod, ← stretchedCoherentState_one, inner_numberState_stretchedCoherentState]
    simp only [Complex.norm_ofNat, Complex.ofReal_one, show (2 : ℝ) * 1 = 2 by ring,
      Real.rpow_two, show (3 : ℕ)! = 6 by decide, Nat.cast_ofNat]
    norm_num; ring
  rw [hlhs, hrhs]
  intro heq
  have hexp : Complex.exp (-2) * 8 ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (by norm_num)
  have h1 : (((Real.sqrt 3 : ℝ) : ℂ))⁻¹ = (((Real.sqrt 6 : ℝ) : ℂ))⁻¹ :=
    mul_left_cancel₀ hexp (by rw [div_eq_mul_inv, div_eq_mul_inv] at heq; exact heq)
  have h2 : Real.sqrt 3 = Real.sqrt 6 := by
    have hinv := congrArg Inv.inv h1
    rw [inv_inv, inv_inv] at hinv
    exact congrArg Complex.re hinv
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h2
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6)] at hsq
  norm_num at hsq

/-! ### 6. Erratum 6 (`eq30`, L844–850): Extraneous `1 / π` Factor -/

/-- Counterexample to `eq30` (L844–850) in the covering-space limit: for `σ = 1 / 2`
(`0 < σ ≤ 1`) and `φ = ψ = |0⟩`, `sourceInnerProdWithPiFactor` converges to `1 / π ≠ 1`. -/
theorem erratum_eq30_covering_limit :
    ¬ Tendsto
      (fun Φ : ℝ ↦ sourceInnerProdWithPiFactor (1 / 2) Φ (numberState 0) (numberState 0))
      atTop (𝓝 ⟪numberState 0, numberState 0⟫_ℂ) := by
  intro hlim
  have hpi := tendsto_sourceInnerProdWithPiFactor (by norm_num : (0 : ℝ) < 1 / 2)
    (numberState 0) (numberState 0)
  have heq := tendsto_nhds_unique hpi hlim
  simp only [inner_numberState, ↓reduceIte, mul_one] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re, Complex.one_re, one_div] at hre
  have hpi_gt : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  exact hpi_gt.ne' (inv_eq_one.mp hre)

/-- Counterexample to literal `eq30` (L844–850) over `ℂ`: for `σ = 1`, `φ = ψ = |0⟩`, the literal
`1 / π`-scaled complex-plane integral evaluates to `2 ≠ 1 = ⟪|0⟩, |0⟩⟫_ℂ`. -/
theorem erratum_eq30_complex_plane :
    ((1 / Real.pi : ℝ) : ℂ) *
      (((2 * (1 : ℝ) : ℝ) : ℂ) *
        ∫ ζ : ℂ,
          ((‖ζ‖ ^ (2 * ((1 : ℝ) - 1)) : ℝ) : ℂ) *
            (⟪numberState 0, stretchedCoherentState 1 ζ⟫_ℂ *
              ⟪stretchedCoherentState 1 ζ, numberState 0⟫_ℂ)) = (2 : ℂ) ∧
    ((1 / Real.pi : ℝ) : ℂ) *
      (((2 * (1 : ℝ) : ℝ) : ℂ) *
        ∫ ζ : ℂ,
          ((‖ζ‖ ^ (2 * ((1 : ℝ) - 1)) : ℝ) : ℂ) *
            (⟪numberState 0, stretchedCoherentState 1 ζ⟫_ℂ *
              ⟪stretchedCoherentState 1 ζ, numberState 0⟫_ℂ)) ≠
      ⟪numberState 0, numberState 0⟫_ℂ := by
  rw [integral_complex_coherent_diag_eq_pi]
  have hval : ((1 / Real.pi : ℝ) : ℂ) * (((2 * (1 : ℝ) : ℝ) : ℂ) * (Real.pi : ℂ)) = (2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat]
    congr 1; field_simp [Real.pi_pos.ne']
  rw [hval, inner_numberState]
  refine ⟨rfl, ?_⟩
  simp

end Papers.arxiv_2302_07563
