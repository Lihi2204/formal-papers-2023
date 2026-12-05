module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Nzokem, "Enhanced Fractional Fourier
   Transform (FRFT) scheme based on closed Newton-Cotes rules", arXiv:2311.16379,
   https://arxiv.org/abs/2311.16379. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FastFourier.DiscreteFractional
public import PaperLib.NumericalAnalysis.Quadrature.NewtonCotesWeights
public import Papers.arxiv_2311_16379.VarianceGammaBessel
public import Papers.arxiv_2311_16379.VarianceGammaDensity
public import Papers.arxiv_2311_16379.VarianceGammaTable2

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Variance-Gamma Distribution: Section 4.1 Synthesis and `eq:l002`–`eq:l004` Repairs

Entry point for Section 4.1 of `Enhanced_FRFT.tex` (lines 544–651).
Re-exports all carrier, density, Basset-integral (`eq:l04`–`eq:l04a`), closed-form `f(μ)`
(`eq:l051`), Table 2 numerics/errata, characteristic-function (`eq:l02`), and Fourier-inversion
results from:
* `Papers.arxiv_2311_16379.VarianceGammaBessel`
* `Papers.arxiv_2311_16379.VarianceGammaDensity`
* `Papers.arxiv_2311_16379.VarianceGammaTable2`

and formalizes disproofs and sharp repairs of the three numerical inversion formulas `eq:l002`,
`eq:l003`, and `eq:l004` (`Enhanced_FRFT.tex:614–619`).

## Main declarations

* `Papers.arxiv_2311_16379.frftInputGrid`, `Papers.arxiv_2311_16379.frftOutputGrid`.
* `Papers.arxiv_2311_16379.paperL002Approx`, `Papers.arxiv_2311_16379.repairedL002Approx`,
  `Papers.arxiv_2311_16379.eq_l002_disproof`, `Papers.arxiv_2311_16379.eq_l002_repair`,
  `Papers.arxiv_2311_16379.eq_l002_folded_nodes_eq`,
  `Papers.arxiv_2311_16379.eq_l002_unfolded_drop_disproof`.
* `Papers.arxiv_2311_16379.paperL003Approx`, `Papers.arxiv_2311_16379.repairedL003Approx`,
  `Papers.arxiv_2311_16379.eq_l003_repair`, `Papers.arxiv_2311_16379.eq_l003_disproof_N_vs_M`,
  `Papers.arxiv_2311_16379.eq_l003_disproof_gamma_vs_beta`.
* `Papers.arxiv_2311_16379.l004InnerSeq`, `Papers.arxiv_2311_16379.l004OuterSeq`,
  `Papers.arxiv_2311_16379.paperL004Approx`, `Papers.arxiv_2311_16379.repairedL004Approx`,
  `Papers.arxiv_2311_16379.eq_l004_disproof`, `Papers.arxiv_2311_16379.eq_l004_disproof_sign`,
  `Papers.arxiv_2311_16379.eq_l004_disproof_truncation`,
  `Papers.arxiv_2311_16379.eq_l004_disproof_shift`, `Papers.arxiv_2311_16379.eq_l004_repair`.

## Source correspondence

* `Enhanced_FRFT.tex` (`arXiv:2311.16379`, Section 4.1, L544–651):
  - `L547`, `\label{eq:l01}` (L549), `L554`, `\label{eq:l03}` (L559), `\label{eq:l05}` (L574):
    `VGParams`, `vgMeasure`, `vgGALCov_posDef`, `vg_exponent_completion`, `vg_integral_eq_l03`,
    `vg_integral_eq_besselK_formula`, `vg_besselK_eq_bassetIntegral`, `vg_pdf_eq_gal_pdf`,
    `vgMeasure_eq_withDensity` (`VarianceGammaDensity`).
  - `\label{eq:l04}` (L563–565), `\label{eq:l04a}` (L568–570): `bassetIntegrand`,
    `bassetIntegral`, `not_integrableOn_bassetIntegrand_exp_pi_div_four`,
    `basset_integrableOn_of_abs_arg_lt`, `complex_besselK_eq_basset_integral_of_abs_arg_lt`,
    `eq_l04a_bessel_ode`, `eq_l04a_basset_ode` (`VarianceGammaBessel`).
  - `\label{eq:l051}` (L580), `\label{tab2}` (L585–598, L602): `vgDensityAtMu`, `vg_pdf_at_mu`,
    `table2VG`, `table2VGStar` (`VarianceGammaDensity`); `table2_vg_density_at_mu_lt`,
    `table2_vg_density_at_mu_gt`, `table2_vg_density_at_mu_ne_paper`,
    `table2_vgStar_density_at_mu_approx` (`VarianceGammaTable2`).
  - `\label{eq:l02}` (L608): `vg_charFun_eq`, `vg_charFun_eq_pureJumpCharFun_vgLevyMeasure_mcc`,
    `integrable_charFun_vgMeasure`, `vgMeasure_eq_withDensity_charFunDensity`,
    `charFunDensity_vgMeasure_eq_inversion`, `charFunDensity_vgMeasure_eq_vgDensityBessel`
    (`VarianceGammaDensity`).
  - `\label{eq:l002}`–`\label{eq:l004}` (L615–617): disproofs and sharp repairs above.

## Formalization Notes

* `\label{eq:l04}` (`L564`): closed sector `|arg(z)| ≤ π / 4` diverges on the boundary ray
  `|arg(z)| = π / 4` for `α ≥ 0`; sharp sector is `|arg(z)| < π / 4`.
* `\label{tab2}` (`L602`): Table 2 `VG` value `0.8552` differs from `vgDensityAtMu table2VG`
  (`0.8540 < f(μ̂) < 0.8545`).
* `\label{eq:l002}`–`\label{eq:l004}` (`L615–617`): prefactor `β / M` vs `β / (2π)` and interior
  node folding (`eq:l002`), `γ / (2π)` and `N` vs `β / (2π)` and `M` (`eq:l003`), and `-α_2`,
  `Fin Q` truncation, and omitted `+ s` (`eq:l004`).
-/

public section

noncomputable section

open Complex Real
open scoped BigOperators

namespace Papers.arxiv_2311_16379

/-! ### 1. Uniform Input/Output Grids and `eq:l002` Quadrature Repair (`L615`) -/

/-- Frequency grid node `y_m = (m - M / 2) * (a / M)`. -/
def frftInputGrid (a : ℝ) (M : ℕ) (m : ℝ) : ℝ := (m - (M : ℝ) / 2) * (a / M)

/-- Pointwise formula for `frftInputGrid`. -/
@[simp, grind =]
theorem frftInputGrid_apply (a : ℝ) (M : ℕ) (m : ℝ) :
    frftInputGrid a M m = (m - (M : ℝ) / 2) * (a / M) := by rfl

/-- Output grid node `x_u = (u - M / 2) * γ`. -/
def frftOutputGrid (γ : ℝ) (M : ℕ) (u : ℝ) : ℝ := (u - (M : ℝ) / 2) * γ

/-- Pointwise formula for `frftOutputGrid`. -/
@[simp, grind =]
theorem frftOutputGrid_apply (γ : ℝ) (M : ℕ) (u : ℝ) :
    frftOutputGrid γ M u = (u - (M : ℝ) / 2) * γ := by rfl

/-- Paper's `eq:l002` formula (`L615`) with erroneous `β / M` prefactor instead of `β / (2π)`. -/
def paperL002Approx (F : ℝ → ℂ) (Q N : ℕ) (a γ : ℝ) (k : ℕ) : ℂ :=
  ((a / (Q * N : ℕ) / (Q * N : ℕ) : ℝ) : ℂ) *
    ∑ p ∈ Finset.range N, ∑ j ∈ Finset.range (Q + 1),
      (Quadrature.newtonCotesWeight Q j : ℂ) *
        Complex.exp (Complex.I * frftInputGrid a (Q * N) (Q * p + j) *
          frftOutputGrid γ (Q * N) k) * F (frftInputGrid a (Q * N) (Q * p + j))

/-- Pointwise formula for `paperL002Approx`. -/
theorem paperL002Approx_apply (F : ℝ → ℂ) (Q N : ℕ) (a γ : ℝ) (k : ℕ) :
    paperL002Approx F Q N a γ k = ((a / (Q * N : ℕ) / (Q * N : ℕ) : ℝ) : ℂ) *
      ∑ p ∈ Finset.range N, ∑ j ∈ Finset.range (Q + 1),
        (Quadrature.newtonCotesWeight Q j : ℂ) *
          Complex.exp (Complex.I * frftInputGrid a (Q * N) (Q * p + j) *
            frftOutputGrid γ (Q * N) k) * F (frftInputGrid a (Q * N) (Q * p + j)) := by rfl

/-- Repaired `eq:l002` formula with the correct `β / (2π)` prefactor. -/
def repairedL002Approx (F : ℝ → ℂ) (Q N : ℕ) (a γ : ℝ) (k : ℕ) : ℂ :=
  ((a / (Q * N : ℕ) / (2 * Real.pi) : ℝ) : ℂ) *
    ∑ p ∈ Finset.range N, ∑ j ∈ Finset.range (Q + 1),
      (Quadrature.newtonCotesWeight Q j : ℂ) *
        Complex.exp (Complex.I * frftInputGrid a (Q * N) (Q * p + j) *
          frftOutputGrid γ (Q * N) k) * F (frftInputGrid a (Q * N) (Q * p + j))

/-- Pointwise formula for `repairedL002Approx`. -/
theorem repairedL002Approx_apply (F : ℝ → ℂ) (Q N : ℕ) (a γ : ℝ) (k : ℕ) :
    repairedL002Approx F Q N a γ k = ((a / (Q * N : ℕ) / (2 * Real.pi) : ℝ) : ℂ) *
      ∑ p ∈ Finset.range N, ∑ j ∈ Finset.range (Q + 1),
        (Quadrature.newtonCotesWeight Q j : ℂ) *
          Complex.exp (Complex.I * frftInputGrid a (Q * N) (Q * p + j) *
            frftOutputGrid γ (Q * N) k) * F (frftInputGrid a (Q * N) (Q * p + j)) := by rfl

private lemma continuous_compactTent :
    Continuous (fun y : ℝ ↦ ((max 0 (1 - |y|) : ℝ) : ℂ)) := by
  fun_prop

private lemma compactTent_eq_zero_of_not_Ioo {y : ℝ} (hy : y ∉ Set.Ioo (-1 : ℝ) 1) :
    ((max 0 (1 - |y|) : ℝ) : ℂ) = 0 := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hy
  have hle : 1 - |y| ≤ 0 := by
    rcases hy with h | h
    · linarith [neg_le_abs y]
    · linarith [le_abs_self y]
  simp [max_eq_left hle]

/-- **Disproof of `eq:l002` (`L615`)**: for compactly supported continuous
`F(y) = max 0 (1 - |y|)` vanishing outside `(-1, 1)` (`a = 2`), `paperL002Approx` disagrees with
`(2π)⁻¹` times composite Newton–Cotes quadrature at `Q = 2, N = 1, a = 2, γ = 1, k = 1`
(`2 / 3` vs `2 / (3π)`). -/
theorem eq_l002_disproof :
    let F : ℝ → ℂ := fun y ↦ ((max 0 (1 - |y|) : ℝ) : ℂ)
    Continuous F ∧ (∀ y ∉ Set.Ioo (-1 : ℝ) 1, F y = 0) ∧
      paperL002Approx F 2 1 2 1 1 ≠
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          Quadrature.compositeNewtonCotes 2 1
            (fun y ↦ Complex.exp (Complex.I * (y : ℂ) * frftOutputGrid 1 2 1) * F y) (-1) 1 := by
  intro F
  have hp : paperL002Approx F 2 1 2 1 1 = (2 / 3 : ℂ) := by
    simp only [paperL002Approx, frftOutputGrid_apply, frftInputGrid_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, Quadrature.newtonCotesWeight_two_zero,
      Quadrature.newtonCotesWeight_two_one, Quadrature.newtonCotesWeight_two_two]
    have hm1 : F (-1) = 0 := by norm_num [F]
    have hz : F 0 = 1 := by norm_num [F]
    have hp1 : F 1 = 0 := by norm_num [F]
    norm_num; rw [hm1, hz, hp1]; norm_num
  have hc : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Quadrature.compositeNewtonCotes 2 1
      (fun y ↦ Complex.exp (Complex.I * (y : ℂ) * frftOutputGrid 1 2 1) * F y) (-1) 1 =
      (2 : ℂ) / (3 * (Real.pi : ℂ)) := by
    rw [Quadrature.compositeNewtonCotes_apply, Complex.real_smul]
    simp_rw [Complex.real_smul]
    simp only [frftOutputGrid_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      Quadrature.newtonCotesWeight_two_zero, Quadrature.newtonCotesWeight_two_one,
      Quadrature.newtonCotesWeight_two_two, Nat.cast_ofNat, mul_one, zero_add]
    have hm1 : F (-1) = 0 := by norm_num [F]
    have hz : F 0 = 1 := by norm_num [F]
    have hp1 : F 1 = 0 := by norm_num [F]
    norm_num; rw [hm1, hz, hp1]; norm_num
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; norm_num
  refine ⟨continuous_compactTent, fun _ hy ↦ compactTent_eq_zero_of_not_Ioo hy, ?_⟩
  rw [hp, hc]
  intro heq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul := congrArg (· * (3 * (Real.pi : ℂ))) heq
  field_simp [hpi] at hmul
  have hre := congrArg Complex.re hmul
  norm_num at hre
  linarith [Real.pi_gt_three]

/-- **Sharp repair of `eq:l002`**: replacing `β / M` by `β / (2π)` equals `(2π)⁻¹` times
`Quadrature.compositeNewtonCotes Q N` on `[-a / 2, a / 2]`. -/
theorem eq_l002_repair (F : ℝ → ℂ) (Q N : ℕ) (a γ : ℝ) (k : ℕ) :
    repairedL002Approx F Q N a γ k =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        Quadrature.compositeNewtonCotes Q N
          (fun y ↦ Complex.exp (Complex.I * (y : ℂ) * frftOutputGrid γ (Q * N) k) * F y)
          (-a / 2) (a / 2) := by
  by_cases hQN : Q * N = 0
  · simp [repairedL002Approx, Quadrature.compositeNewtonCotes_apply, hQN]
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (left_ne_zero_of_mul hQN)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul hQN)
  rw [repairedL002Approx, Quadrature.compositeNewtonCotes_apply, Complex.real_smul,
    show a / 2 - -a / 2 = a by ring, ← mul_assoc]
  have hpre : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((a / ((Q * N : ℕ) : ℝ) : ℝ) : ℂ) =
      ((a / (Q * N : ℕ) / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [hpre]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.real_smul]
  have hnode : -a / 2 + ((Q * p + j : ℕ) : ℝ) * (a / ((Q * N : ℕ) : ℝ)) =
      frftInputGrid a (Q * N) (Q * p + j) := by
    rw [frftInputGrid_apply]; push_cast; field_simp [hQ0, hN0]; ring
  rw [hnode]; ring

/-- **Node-folding identity for `eq:l002`**: the `N × (Q + 1)` panel sum folds shared interior
knots `Q * (p + 1)` into weights `W_0 + W_Q` plus the right endpoint `W_Q * g (Q * N)`. -/
theorem eq_l002_folded_nodes_eq {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) (g : ℕ → ℂ) :
    ∑ p ∈ Finset.range N, ∑ j ∈ Finset.range (Q + 1),
        (Quadrature.newtonCotesWeight Q j : ℂ) * g (Q * p + j) =
      (∑ m ∈ Finset.range (Q * N),
        ((if m = 0 then Quadrature.newtonCotesWeight Q 0
          else if Q ∣ m then Quadrature.newtonCotesWeight Q 0 + Quadrature.newtonCotesWeight Q Q
          else Quadrature.newtonCotesWeight Q (m % Q) : ℝ) : ℂ) * g m) +
        if N = 0 then 0 else (Quadrature.newtonCotesWeight Q Q : ℂ) * g (Q * N) := by
  let W := Quadrature.newtonCotesWeight Q
  let F : ℕ → ℂ := fun m ↦ ((if m = 0 then W 0 else if Q ∣ m then W 0 + W Q else W (m % Q) :
    ℝ) : ℂ) * g m
  change ∑ p ∈ Finset.range N, ∑ j ∈ Finset.range (Q + 1), (W j : ℂ) * g (Q * p + j) =
    (∑ m ∈ Finset.range (Q * N), F m) + if N = 0 then 0 else (W Q : ℂ) * g (Q * N)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j ↦ (W j : ℂ) * g (Q * N + j)) Q,
      mul_add, mul_one, Finset.sum_range_add]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    suffices hstep : (if N = 0 then 0 else (W Q : ℂ) * g (Q * N)) +
        ∑ j ∈ Finset.range Q, (W j : ℂ) * g (Q * N + j) =
        ∑ j ∈ Finset.range Q, F (Q * N + j) by
      linear_combination hstep
    obtain ⟨q, hQ_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Q ≠ 0)
    have hsplit_l : ∑ j ∈ Finset.range Q, (W j : ℂ) * g (Q * N + j) =
        (W 0 : ℂ) * g (Q * N) + ∑ j ∈ Finset.range q, (W (j + 1) : ℂ) * g (Q * N + (j + 1)) := by
      rw [hQ_eq, Finset.sum_range_succ', add_comm, add_zero]
    have hsplit_r : ∑ j ∈ Finset.range Q, F (Q * N + j) =
        F (Q * N) + ∑ j ∈ Finset.range q, F (Q * N + (j + 1)) := by
      rw [hQ_eq, Finset.sum_range_succ', add_comm, add_zero]
    have htail : ∑ j ∈ Finset.range q, (W (j + 1) : ℂ) * g (Q * N + (j + 1)) =
        ∑ j ∈ Finset.range q, F (Q * N + (j + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjQ : j + 1 < Q := by rw [hQ_eq]; exact Nat.succ_lt_succ (Finset.mem_range.mp hj)
      have hmod : (Q * N + (j + 1)) % Q = j + 1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hjQ]
      have hndvd : ¬ Q ∣ Q * N + (j + 1) := by rw [Nat.dvd_iff_mod_eq_zero, hmod]; omega
      have hne0 : Q * N + (j + 1) ≠ 0 := by omega
      simp [F, hndvd, hmod]
    rw [hsplit_l, hsplit_r, htail]
    cases N with
    | zero => simp [F]
    | succ n =>
      have hne0 : Q * (n + 1) ≠ 0 := (Nat.mul_pos hQ (Nat.succ_pos n)).ne'
      simp [F, hne0]; ring

/-- **Unfolded `j < Q` truncation disproof for `eq:l002`**: dropping `j = Q` without folding
interior weights (`W_0 + W_Q`) disagrees with `eq:l002` even when `g (Q * N) = 0`. -/
theorem eq_l002_unfolded_drop_disproof :
    let g : ℕ → ℂ := fun m ↦ if m < 4 then 1 else 0
    g (2 * 2) = 0 ∧
      ∑ p ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
          (Quadrature.newtonCotesWeight 2 j : ℂ) * g (2 * p + j) ≠
        ∑ p ∈ Finset.range 2, ∑ j ∈ Finset.range (2 + 1),
          (Quadrature.newtonCotesWeight 2 j : ℂ) * g (2 * p + j) := by
  intro g
  refine ⟨by simp [g], ?_⟩
  simp only [g, Finset.sum_range_succ, Finset.sum_range_zero,
    Quadrature.newtonCotesWeight_two_zero, Quadrature.newtonCotesWeight_two_one,
    Quadrature.newtonCotesWeight_two_two]
  norm_num

/-! ### 2. Disproofs and Sharp Repairs for `eq:l003` (`L616`) -/

/-- Paper's `eq:l003` formula (`L616`) with erroneous `γ / (2π)` and `N` instead of `β / (2π)` and
`M = Q * N`. -/
def paperL003Approx (F : ℝ → ℂ) (Q N : ℕ) (a γ : ℝ) (k : ℕ) : ℂ :=
  let M : ℕ := Q * N
  let δ : ℝ := (a / M) * γ / (2 * Real.pi)
  ((γ / (2 * Real.pi) : ℝ) : ℂ) *
    Complex.exp (-Real.pi * Complex.I * ((k : ℂ) - (N : ℂ) / 2) * (N : ℂ) * (δ : ℂ)) *
    FastFourier.frft
      (fun j : Fin M ↦ F (frftInputGrid a M j.1) *
        Complex.exp (-Real.pi * Complex.I * (j : ℂ) * (N : ℂ) * (δ : ℂ)))
      (k : ℂ) (-(δ : ℂ))

/-- Pointwise formula for `paperL003Approx`. -/
theorem paperL003Approx_apply (F : ℝ → ℂ) (Q N : ℕ) (a γ : ℝ) (k : ℕ) :
    paperL003Approx F Q N a γ k =
      ((γ / (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (-Real.pi * Complex.I * ((k : ℂ) - (N : ℂ) / 2) * (N : ℂ) *
          ((a / (Q * N : ℕ) * γ / (2 * Real.pi) : ℝ) : ℂ)) *
        FastFourier.frft
          (fun j : Fin (Q * N) ↦ F (frftInputGrid a (Q * N) j.1) *
            Complex.exp (-Real.pi * Complex.I * (j : ℂ) * (N : ℂ) *
              ((a / (Q * N : ℕ) * γ / (2 * Real.pi) : ℝ) : ℂ)))
          (k : ℂ) (-((a / (Q * N : ℕ) * γ / (2 * Real.pi) : ℝ) : ℂ)) := by rfl

/-- Repaired `eq:l003` formula with `β / (2π)` and `M` (`= Q * N`) in all phase exponents. -/
def repairedL003Approx (F : ℝ → ℂ) (M : ℕ) (a γ : ℝ) (k : ℕ) : ℂ :=
  let β : ℝ := a / M
  let δ : ℝ := β * γ / (2 * Real.pi)
  ((β / (2 * Real.pi) : ℝ) : ℂ) *
    Complex.exp (-Real.pi * Complex.I * ((k : ℂ) - (M : ℂ) / 2) * (M : ℂ) * (δ : ℂ)) *
    FastFourier.frft
      (fun j : Fin M ↦ F (frftInputGrid a M j.1) *
        Complex.exp (-Real.pi * Complex.I * (j : ℂ) * (M : ℂ) * (δ : ℂ)))
      (k : ℂ) (-(δ : ℂ))

/-- Pointwise formula for `repairedL003Approx`. -/
theorem repairedL003Approx_apply (F : ℝ → ℂ) (M : ℕ) (a γ : ℝ) (k : ℕ) :
    repairedL003Approx F M a γ k =
      ((a / M / (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (-Real.pi * Complex.I * ((k : ℂ) - (M : ℂ) / 2) * (M : ℂ) *
          ((a / M * γ / (2 * Real.pi) : ℝ) : ℂ)) *
        FastFourier.frft
          (fun j : Fin M ↦ F (frftInputGrid a M j.1) *
            Complex.exp (-Real.pi * Complex.I * (j : ℂ) * (M : ℂ) *
              ((a / M * γ / (2 * Real.pi) : ℝ) : ℂ)))
          (k : ℂ) (-((a / M * γ / (2 * Real.pi) : ℝ) : ℂ)) := by rfl

/-- **Sharp repair of `eq:l003`**: `repairedL003Approx` equals the exact midpoint/rectangle sum
`(β / (2π)) ∑_{j < M} F(y_j) exp(i y_j x_k)`. -/
theorem eq_l003_repair (F : ℝ → ℂ) (M : ℕ) (a γ : ℝ) (k : ℕ) :
    repairedL003Approx F M a γ k =
      ((a / M / (2 * Real.pi) : ℝ) : ℂ) *
        ∑ j : Fin M, F (frftInputGrid a M j.1) *
          Complex.exp (Complex.I * (frftInputGrid a M j.1 : ℂ) *
            (frftOutputGrid γ M k : ℂ)) := by
  cases M with
  | zero => simp [repairedL003Approx]
  | succ m =>
    rw [repairedL003Approx, FastFourier.frft_apply_complex, mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : ∀ u v w c : ℂ, u * (c * v * w) = c * (u * v * w) := fun _ _ _ _ ↦ by ring
    rw [hmul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; simp only [frftInputGrid_apply, frftOutputGrid_apply]
    push_cast
    have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hm0, hpi]; ring

/-- **Disproof of `eq:l003` (`N` vs `M`, `L616`)**: even when `β = γ` (`Q = 2, N = 1, a = 2, γ = 1,
k = 0`) on compactly supported continuous `F(y) = max 0 (1 - |y|)` vanishing outside `(-1, 1)`,
`paperL003Approx` disagrees with `repairedL003Approx`. -/
theorem eq_l003_disproof_N_vs_M :
    let F : ℝ → ℂ := fun y ↦ ((max 0 (1 - |y|) : ℝ) : ℂ)
    Continuous F ∧ (∀ y ∉ Set.Ioo (-1 : ℝ) 1, F y = 0) ∧
      paperL003Approx F 2 1 2 1 0 ≠ repairedL003Approx F (2 * 1) 2 1 0 := by
  intro F
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm1 : F (-1) = 0 := by norm_num [F]
  have hz : F 0 = 1 := by norm_num [F]
  have hp : (paperL003Approx F 2 1 2 1 0).im = -((2 * Real.pi)⁻¹ * Real.sin (1 / 4)) := by
    have heq : paperL003Approx F 2 1 2 1 0 = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (((-(1 / 4 : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [paperL003Approx_apply, FastFourier.frft_apply_complex, Fin.sum_univ_two]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, frftInputGrid_apply, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      norm_num; rw [hm1, hz]; simp only [zero_add, one_mul]
      rw [mul_assoc, ← Complex.exp_add]; congr 1
      congr 1; field_simp; ring
    rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
  have hr : (repairedL003Approx F (2 * 1) 2 1 0).im = 0 := by
    rw [eq_l003_repair, Fin.sum_univ_two]
    simp only [frftInputGrid_apply, frftOutputGrid_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
    norm_num; rw [hm1, hz]; simp
  refine ⟨continuous_compactTent, fun _ hy ↦ compactTent_eq_zero_of_not_Ioo hy, fun heq ↦ ?_⟩
  have him := congrArg Complex.im heq
  rw [hp, hr] at him
  have hpos : 0 < (2 * Real.pi)⁻¹ * Real.sin (1 / 4) :=
    mul_pos (by positivity)
      (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three]))
  linarith

/-- **Disproof of `eq:l003` (`γ` vs `β`, `L616`)**: even when `Q = 1` (`N = M`), when `β ≠ γ`
(`N = 2, a = 2, γ = 2, k = 1`) on compactly supported continuous `F(y) = max 0 (1 - |y|)` vanishing
outside `(-1, 1)`, `paperL003Approx` disagrees with `repairedL003Approx`. -/
theorem eq_l003_disproof_gamma_vs_beta :
    let F : ℝ → ℂ := fun y ↦ ((max 0 (1 - |y|) : ℝ) : ℂ)
    Continuous F ∧ (∀ y ∉ Set.Ioo (-1 : ℝ) 1, F y = 0) ∧
      paperL003Approx F 1 2 2 2 1 ≠ repairedL003Approx F (1 * 2) 2 2 1 := by
  intro F
  have hm1 : F (-1) = 0 := by norm_num [F]
  have hz : F 0 = 1 := by norm_num [F]
  have hr : repairedL003Approx F (1 * 2) 2 2 1 = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    rw [eq_l003_repair, Fin.sum_univ_two]
    simp only [frftInputGrid_apply, frftOutputGrid_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
      Nat.one_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
    norm_num; rw [hm1, hz]; simp
  have hp : paperL003Approx F 1 2 2 2 1 = 2 * ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    have h : paperL003Approx F 1 2 2 2 1 =
        2 * repairedL003Approx F (1 * 2) 2 2 1 := by
      rw [paperL003Approx_apply, repairedL003Approx_apply]; simp only [Nat.one_mul]; push_cast
      rw [← mul_assoc, ← mul_assoc]; congr 2; ring
    rw [h, hr]
  refine ⟨continuous_compactTent, fun _ hy ↦ compactTent_eq_zero_of_not_Ioo hy, ?_⟩
  rw [hp, hr]
  intro heq
  have hre : (2 * (2 * Real.pi)⁻¹ : ℝ) = (2 * Real.pi)⁻¹ := by
    simpa [Complex.ofReal_mul] using congrArg Complex.re heq
  exact (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)) (by linarith)

/-! ### 3. Disproofs and Sharp Repairs for `eq:l004` (`L617`) -/

/-- Inner length-`N` modulated sequence `ξ_p(j)` for `eq:l004` (`Enhanced_FRFT.tex:397`). -/
def l004InnerSeq (F : ℝ → ℂ) (Q N : ℕ) (a γ : ℝ) (j : ℕ) (p : Fin N) : ℂ :=
  let M : ℕ := Q * N
  let δ : ℝ := (a / M) * γ / (2 * Real.pi)
  Complex.exp (-Real.pi * Complex.I * (δ : ℂ) * (M : ℂ) * (Q : ℂ) * (p : ℂ)) *
    F (frftInputGrid a M (Q * p.1 + j))

/-- Pointwise formula for `l004InnerSeq`. -/
theorem l004InnerSeq_apply (F : ℝ → ℂ) (Q N : ℕ) (a γ : ℝ) (j : ℕ) (p : Fin N) :
    l004InnerSeq F Q N a γ j p =
      Complex.exp (-Real.pi * Complex.I * ((a / (Q * N : ℕ) * γ / (2 * Real.pi) : ℝ) : ℂ) *
        ((Q * N : ℕ) : ℂ) * (Q : ℂ) * (p : ℂ)) * F (frftInputGrid a (Q * N) (Q * p.1 + j)) := by
  rfl

/-- Outer modulated sequence `z_j` for `eq:l004` (`Enhanced_FRFT.tex:412`). -/
def l004OuterSeq (F : ℝ → ℂ) (Q N : ℕ) (a γ : ℝ) (l f : ℕ) (s : ℝ) (j : ℕ) : ℂ :=
  let M : ℕ := Q * N
  let δ : ℝ := (a / M) * γ / (2 * Real.pi)
  (Quadrature.newtonCotesWeight Q j : ℂ) *
    FastFourier.frft (l004InnerSeq F Q N a γ j)
      ((l : ℂ) + ((f : ℂ) + (s : ℂ)) / (Q : ℂ)) (-(δ : ℂ) * (Q : ℂ) ^ 2) *
    Complex.exp (2 * Real.pi * Complex.I * (δ : ℂ) *
      ((Q : ℂ) * (l : ℂ) - (M : ℂ) / 2) * (j : ℂ))

/-- Pointwise formula for `l004OuterSeq`. -/
theorem l004OuterSeq_apply (F : ℝ → ℂ) (Q N : ℕ) (a γ : ℝ) (l f : ℕ) (s : ℝ) (j : ℕ) :
    l004OuterSeq F Q N a γ l f s j =
      (Quadrature.newtonCotesWeight Q j : ℂ) *
        FastFourier.frft (l004InnerSeq F Q N a γ j)
          ((l : ℂ) + ((f : ℂ) + (s : ℂ)) / (Q : ℂ))
          (-((a / (Q * N : ℕ) * γ / (2 * Real.pi) : ℝ) : ℂ) * (Q : ℂ) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * ((a / (Q * N : ℕ) * γ / (2 * Real.pi) : ℝ) : ℂ) *
          ((Q : ℂ) * (l : ℂ) - ((Q * N : ℕ) : ℂ) / 2) * (j : ℂ)) := by rfl

/-- Paper's `eq:l004` formula (`L617`): omits `+ s` in outer chirp (`Ql + f`), truncates `z_j` to
length `Q` (`j < Q`), and negates `α_2 = -δ` to `-α_2 = +δ`. -/
def paperL004Approx (F : ℝ → ℂ) (Q N : ℕ) (a γ : ℝ) (l f : ℕ) (s : ℝ) : ℂ :=
  let M : ℕ := Q * N
  let δ : ℝ := (a / M) * γ / (2 * Real.pi)
  ((a / M / (2 * Real.pi) : ℝ) : ℂ) *
    Complex.exp
      (-Real.pi * Complex.I * (δ : ℂ) * (M : ℂ) * (((Q * l + f : ℕ) : ℂ) - (M : ℂ) / 2)) *
    FastFourier.frft (fun j : Fin Q ↦ l004OuterSeq F Q N a γ l f s j.1)
      ((f : ℂ) + (s : ℂ)) (δ : ℂ)

/-- Pointwise formula for `paperL004Approx`. -/
theorem paperL004Approx_apply (F : ℝ → ℂ) (Q N : ℕ) (a γ : ℝ) (l f : ℕ) (s : ℝ) :
    paperL004Approx F Q N a γ l f s =
      ((a / (Q * N : ℕ) / (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (-Real.pi * Complex.I * ((a / (Q * N : ℕ) * γ / (2 * Real.pi) : ℝ) : ℂ) *
          ((Q * N : ℕ) : ℂ) * (((Q * l + f : ℕ) : ℂ) - ((Q * N : ℕ) : ℂ) / 2)) *
        FastFourier.frft (fun j : Fin Q ↦ l004OuterSeq F Q N a γ l f s j.1)
          ((f : ℂ) + (s : ℂ)) ((a / (Q * N : ℕ) * γ / (2 * Real.pi) : ℝ) : ℂ) := by rfl

/-- Repaired `eq:l004` formula restoring outer `+ s`, full length `Q + 1` (`0 ≤ j ≤ Q`), and
`α_2 = -δ`. -/
def repairedL004Approx (F : ℝ → ℂ) (Q N : ℕ) (a γ : ℝ) (l f : ℕ) (s : ℝ) : ℂ :=
  let M : ℕ := Q * N
  let δ : ℝ := (a / M) * γ / (2 * Real.pi)
  ((a / M / (2 * Real.pi) : ℝ) : ℂ) *
    Complex.exp (-Real.pi * Complex.I * (δ : ℂ) * (M : ℂ) *
      (((Q * l + f : ℕ) : ℂ) + (s : ℂ) - (M : ℂ) / 2)) *
    FastFourier.frft (fun j : Fin (Q + 1) ↦ l004OuterSeq F Q N a γ l f s j.1)
      ((f : ℂ) + (s : ℂ)) (-(δ : ℂ))

/-- Pointwise formula for `repairedL004Approx`. -/
theorem repairedL004Approx_apply (F : ℝ → ℂ) (Q N : ℕ) (a γ : ℝ) (l f : ℕ) (s : ℝ) :
    repairedL004Approx F Q N a γ l f s =
      ((a / (Q * N : ℕ) / (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (-Real.pi * Complex.I * ((a / (Q * N : ℕ) * γ / (2 * Real.pi) : ℝ) : ℂ) *
          ((Q * N : ℕ) : ℂ) * (((Q * l + f : ℕ) : ℂ) + (s : ℂ) - ((Q * N : ℕ) : ℂ) / 2)) *
        FastFourier.frft (fun j : Fin (Q + 1) ↦ l004OuterSeq F Q N a γ l f s j.1)
          ((f : ℂ) + (s : ℂ)) (-((a / (Q * N : ℕ) * γ / (2 * Real.pi) : ℝ) : ℂ)) := by rfl

private lemma l004_phase_eq {Q N l f p j : ℕ} (hQ : 1 ≤ Q) (a γ s : ℝ) :
    Complex.I * (frftInputGrid a (Q * N) (Q * p + j) : ℂ) *
        (frftOutputGrid γ (Q * N) (((Q * l + f : ℕ) : ℝ) + s) : ℂ) =
      (-Real.pi * Complex.I * ((a / (Q * N : ℕ) * γ / (2 * Real.pi) : ℝ) : ℂ) *
          ((Q * N : ℕ) : ℂ) * (((Q * l + f : ℕ) : ℂ) + (s : ℂ) - ((Q * N : ℕ) : ℂ) / 2)) +
        (-2 * Real.pi * Complex.I * (j : ℂ) * ((f : ℂ) + (s : ℂ)) *
          (-((a / (Q * N : ℕ) * γ / (2 * Real.pi) : ℝ) : ℂ))) +
        (2 * Real.pi * Complex.I * ((a / (Q * N : ℕ) * γ / (2 * Real.pi) : ℝ) : ℂ) *
          ((Q : ℂ) * (l : ℂ) - ((Q * N : ℕ) : ℂ) / 2) * (j : ℂ)) +
        (-2 * Real.pi * Complex.I * (p : ℂ) * ((l : ℂ) + ((f : ℂ) + (s : ℂ)) / (Q : ℂ)) *
          (-((a / (Q * N : ℕ) * γ / (2 * Real.pi) : ℝ) : ℂ) * (Q : ℂ) ^ 2)) +
        (-Real.pi * Complex.I * ((a / (Q * N : ℕ) * γ / (2 * Real.pi) : ℝ) : ℂ) *
          ((Q * N : ℕ) : ℂ) * (Q : ℂ) * (p : ℂ)) := by
  simp only [frftInputGrid_apply, frftOutputGrid_apply]; push_cast
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hQ0, hpi]; ring

/-- **Sharp repair of `eq:l004`**: for `1 ≤ Q`, `repairedL004Approx` equals `(2π)⁻¹` times
`Quadrature.compositeNewtonCotes Q N` on `[-a / 2, a / 2]` evaluated at `x_{Ql + f + s}`. -/
theorem eq_l004_repair (F : ℝ → ℂ) {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) (a γ : ℝ) (l f : ℕ) (s : ℝ) :
    repairedL004Approx F Q N a γ l f s =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        Quadrature.compositeNewtonCotes Q N
          (fun y ↦ Complex.exp (Complex.I * (y : ℂ) *
            (frftOutputGrid γ (Q * N) (((Q * l + f : ℕ) : ℝ) + s) : ℂ)) * F y)
          (-a / 2) (a / 2) := by
  by_cases hN : N = 0
  · subst hN; simp [repairedL004Approx_apply, Quadrature.compositeNewtonCotes_apply]
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [repairedL004Approx_apply, Quadrature.compositeNewtonCotes_apply, Complex.real_smul,
    show a / 2 - -a / 2 = a by ring, ← mul_assoc]
  have hpre : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((a / ((Q * N : ℕ) : ℝ) : ℝ) : ℂ) =
      ((a / (Q * N : ℕ) / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [hpre, mul_assoc]; congr 1
  simp_rw [← Fin.sum_univ_eq_sum_range _ N, ← Fin.sum_univ_eq_sum_range _ (Q + 1)]
  rw [FastFourier.frft_apply_complex, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [l004OuterSeq_apply, FastFourier.frft_apply_complex, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [l004InnerSeq_apply, Complex.real_smul]
  have hnode : -a / 2 + ((Q * p.1 + j.1 : ℕ) : ℝ) * (a / ((Q * N : ℕ) : ℝ)) =
      frftInputGrid a (Q * N) (Q * p.1 + j.1) := by
    rw [frftInputGrid_apply]; push_cast; field_simp [hQ0, hN0]; ring
  rw [hnode, l004_phase_eq hQ]; simp only [Complex.exp_add]; ring

private lemma l004_eval_witness_outer (F : ℝ → ℂ) (j : ℕ) :
    l004OuterSeq F 2 1 2 (Real.pi / 2) 0 1 0 j =
      (Quadrature.newtonCotesWeight 2 j : ℂ) * F (frftInputGrid 2 2 j) * (-Complex.I) ^ j := by
  rw [l004OuterSeq_apply, FastFourier.frft_apply_complex, Fin.sum_univ_one, l004InnerSeq_apply]
  simp only [Fin.isValue, Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_mul,
    Complex.exp_zero, mul_one, one_mul, zero_add, zero_sub]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show 2 * (Real.pi : ℂ) * Complex.I *
      ((2 / 2 * (Real.pi / 2) / (2 * Real.pi) : ℝ) : ℂ) * -(2 / 2) * (j : ℂ) =
      (j : ℕ) * (-((Real.pi : ℂ) / 2 * Complex.I)) by push_cast; field_simp,
    Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_eq_one_div,
    show (1 : ℂ) / Complex.I = -Complex.I by rw [div_eq_mul_inv, one_mul, Complex.inv_I]]

private lemma l004_repaired_witness_eq :
    repairedL004Approx (fun y : ℝ ↦ ((max 0 (1 - |y|) : ℝ) : ℂ)) 2 1 2 (Real.pi / 2) 0 1 0 =
      (2 : ℂ) / (3 * (Real.pi : ℂ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [eq_l004_repair _ (by decide), Quadrature.compositeNewtonCotes_apply, Complex.real_smul]
  simp_rw [Complex.real_smul]
  simp only [frftOutputGrid_apply, Finset.sum_range_succ, Finset.sum_range_zero,
    Quadrature.newtonCotesWeight_two_zero, Quadrature.newtonCotesWeight_two_one,
    Quadrature.newtonCotesWeight_two_two, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, mul_zero, zero_add, add_zero]
  norm_num; field_simp; norm_num

/-- **Disproof of `eq:l004` (`L617`)**: on compactly supported continuous
`F(y) = max 0 (1 - |y|)` vanishing outside `(-1, 1)` (`a = 2`), `paperL004Approx` disagrees with
`repairedL004Approx` (`-2 / (3π)` vs `2 / (3π)`) at `Q = 2, N = 1, a = 2, γ = π / 2, l = 0,
f = 1, s = 0`. -/
theorem eq_l004_disproof :
    let F : ℝ → ℂ := fun y ↦ ((max 0 (1 - |y|) : ℝ) : ℂ)
    Continuous F ∧ (∀ y ∉ Set.Ioo (-1 : ℝ) 1, F y = 0) ∧
      paperL004Approx F 2 1 2 (Real.pi / 2) 0 1 0 ≠
        repairedL004Approx F 2 1 2 (Real.pi / 2) 0 1 0 := by
  intro F
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp : paperL004Approx F 2 1 2 (Real.pi / 2) 0 1 0 =
      -((2 : ℂ) / (3 * (Real.pi : ℂ))) := by
    rw [paperL004Approx_apply, FastFourier.frft_apply_complex, Fin.sum_univ_two]
    simp_rw [l004_eval_witness_outer]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, frftInputGrid_apply, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      Quadrature.newtonCotesWeight_two_zero, Quadrature.newtonCotesWeight_two_one]
    norm_num [F]
    have he1 : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
        ((Real.pi : ℂ) / 2 / (2 * (Real.pi : ℂ))))) = -Complex.I := by
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * ((Real.pi : ℂ) / 2 / (2 * (Real.pi : ℂ)))) =
          -((Real.pi : ℂ) / 2 * Complex.I) by field_simp,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_eq_one_div,
        show (1 : ℂ) / Complex.I = -Complex.I by rw [div_eq_mul_inv, one_mul, Complex.inv_I]]
    rw [he1]; field_simp; ring_nf; rw [Complex.I_sq]; norm_num
  have hrep : repairedL004Approx F 2 1 2 (Real.pi / 2) 0 1 0 =
      (2 : ℂ) / (3 * (Real.pi : ℂ)) := l004_repaired_witness_eq
  refine ⟨continuous_compactTent, fun _ hy ↦ compactTent_eq_zero_of_not_Ioo hy, ?_⟩
  rw [hp, hrep]
  intro heq
  have hmul := congrArg (· * (3 * (Real.pi : ℂ))) heq
  field_simp at hmul; norm_num at hmul

/-- **Disproof of `eq:l004` (`-α_2` sign error)**: keeping length `Q + 1` and outer `+ s` on
compactly supported continuous `F(y) = max 0 (1 - |y|)` vanishing outside `(-1, 1)` (`a = 2`),
negating `α_2 = -δ` to `+δ` gives `-2 / (3π)` instead of `2 / (3π)`. -/
theorem eq_l004_disproof_sign :
    let F : ℝ → ℂ := fun y ↦ ((max 0 (1 - |y|) : ℝ) : ℂ)
    let M : ℕ := 2 * 1
    let δ : ℝ := (2 / M) * (Real.pi / 2) / (2 * Real.pi)
    Continuous F ∧ (∀ y ∉ Set.Ioo (-1 : ℝ) 1, F y = 0) ∧
      ((2 / M / (2 * Real.pi) : ℝ) : ℂ) *
          Complex.exp (-Real.pi * Complex.I * (δ : ℂ) * (M : ℂ) *
            (((2 * 0 + 1 : ℕ) : ℂ) + (0 : ℂ) - (M : ℂ) / 2)) *
          FastFourier.frft
            (fun j : Fin (2 + 1) ↦ l004OuterSeq F 2 1 2 (Real.pi / 2) 0 1 0 j.1)
            ((1 : ℂ) + (0 : ℂ)) (δ : ℂ) ≠
        repairedL004Approx F 2 1 2 (Real.pi / 2) 0 1 0 := by
  intro F M δ
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hδ : δ = 1 / 4 := by simp only [δ, M]; field_simp [Real.pi_ne_zero]; norm_num
  have hval : ((2 / M / (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (-Real.pi * Complex.I * (δ : ℂ) * (M : ℂ) *
          (((2 * 0 + 1 : ℕ) : ℂ) + (0 : ℂ) - (M : ℂ) / 2)) *
        FastFourier.frft
          (fun j : Fin (2 + 1) ↦ l004OuterSeq F 2 1 2 (Real.pi / 2) 0 1 0 j.1)
          ((1 : ℂ) + (0 : ℂ)) (δ : ℂ) = -((2 : ℂ) / (3 * (Real.pi : ℂ))) := by
    rw [FastFourier.frft_apply_complex, Fin.sum_univ_three]
    simp_rw [l004_eval_witness_outer]
    simp only [M, hδ, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, frftInputGrid_apply,
      Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      add_zero, Quadrature.newtonCotesWeight_two_zero, Quadrature.newtonCotesWeight_two_one,
      Quadrature.newtonCotesWeight_two_two]
    norm_num [F]
    have he1 : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (1 / 4 : ℂ))) = -Complex.I := by
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * (1 / 4 : ℂ)) =
          -((Real.pi : ℂ) / 2 * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_eq_one_div,
        show (1 : ℂ) / Complex.I = -Complex.I by rw [div_eq_mul_inv, one_mul, Complex.inv_I]]
    rw [he1]; field_simp; ring_nf; rw [Complex.I_sq]; norm_num
  have hrep : repairedL004Approx F 2 1 2 (Real.pi / 2) 0 1 0 =
      (2 : ℂ) / (3 * (Real.pi : ℂ)) := l004_repaired_witness_eq
  refine ⟨continuous_compactTent, fun _ hy ↦ compactTent_eq_zero_of_not_Ioo hy, ?_⟩
  rw [hval, hrep]
  intro heq
  have hmul := congrArg (· * (3 * (Real.pi : ℂ))) heq
  field_simp at hmul; norm_num at hmul

/-- **Disproof of `eq:l004` (`j = Q` truncation error)**: keeping `α_2 = -δ` and outer `+ s` at
`Q = 2, N = 2, a = 2, γ = 2π, l = 0, f = 0, s = 0` on compactly supported continuous
`F(y) = max 0 (1 - |y|)` vanishing outside `(-1, 1)` (so `F(y_{QN}) = F(1) = 0` holds),
truncating `Fin (Q + 1)` to `Fin Q` misses the interior panel junction contribution `1 / (12π)`. -/
theorem eq_l004_disproof_truncation :
    let F : ℝ → ℂ := fun y ↦ ((max 0 (1 - |y|) : ℝ) : ℂ)
    let M : ℕ := 2 * 2
    let δ : ℝ := (2 / M) * (2 * Real.pi) / (2 * Real.pi)
    let lhs : ℂ := ((2 / M / (2 * Real.pi) : ℝ) : ℂ) *
      Complex.exp (-Real.pi * Complex.I * (δ : ℂ) * (M : ℂ) *
        (((2 * 0 + 0 : ℕ) : ℂ) + (0 : ℂ) - (M : ℂ) / 2)) *
      FastFourier.frft
        (fun j : Fin 2 ↦ l004OuterSeq F 2 2 2 (2 * Real.pi) 0 0 0 j.1)
        ((0 : ℂ) + (0 : ℂ)) (-(δ : ℂ))
    Continuous F ∧ (∀ y ∉ Set.Ioo (-1 : ℝ) 1, F y = 0) ∧
      F (frftInputGrid 2 M M) = 0 ∧
      lhs ≠ repairedL004Approx F 2 2 2 (2 * Real.pi) 0 0 0 := by
  intro F M δ lhs
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hδ : δ = 1 / 2 := by simp only [δ, M]; field_simp [Real.pi_ne_zero]; norm_num
  have hright : F (frftInputGrid 2 M M) = 0 := by
    have hin : frftInputGrid 2 M M = 1 := by simp [frftInputGrid_apply, M]; norm_num
    rw [hin]; norm_num [F]
  have hdiff : repairedL004Approx F 2 2 2 (2 * Real.pi) 0 0 0 - lhs =
      ((1 : ℂ) / (12 * (Real.pi : ℂ))) := by
    rw [repairedL004Approx_apply]
    dsimp only [lhs, M, δ]
    have h22 : (2 * 2 : ℕ) = 4 := rfl
    have h00 : (((0 : ℕ) : ℂ) + ((0 : ℝ) : ℂ)) = (0 : ℂ) + (0 : ℂ) := by simp
    have h200' : (((2 * 0 + 0 : ℕ) : ℂ) + (0 : ℂ)) = (0 : ℂ) + (0 : ℂ) := by simp
    have hδval : (2 / ((4 : ℕ) : ℝ) * (2 * Real.pi) / (2 * Real.pi) : ℝ) = 1 / 2 := by
      norm_num
    rw [h22, h00, h200', hδval]
    rw [← mul_sub, FastFourier.frft_apply_complex, FastFourier.frft_apply_complex,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, add_sub_cancel_left]
    have houter : Complex.exp (-Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * ((4 : ℕ) : ℂ) *
        ((0 : ℂ) + (0 : ℂ) - ((4 : ℕ) : ℂ) / 2)) = 1 := by
      rw [show -Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * ((4 : ℕ) : ℂ) *
          ((0 : ℂ) + (0 : ℂ) - ((4 : ℕ) : ℂ) / 2) =
          ((2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    have hseq : l004OuterSeq F 2 2 2 (2 * Real.pi) 0 0 0 2 = (1 / 3 : ℂ) := by
      rw [l004OuterSeq_apply, FastFourier.frft_apply_complex, Fin.sum_univ_two]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, l004InnerSeq_apply,
        Quadrature.newtonCotesWeight_two_two, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
        mul_zero, zero_mul, zero_add, Complex.exp_zero, mul_one]
      have hz : F (frftInputGrid 2 4 2) = 1 := by
        rw [show frftInputGrid 2 4 2 = 0 by simp [frftInputGrid_apply]; norm_num]
        norm_num [F]
      have hp1 : F (frftInputGrid 2 4 4) = 0 := by
        rw [show frftInputGrid 2 4 4 = 1 by simp [frftInputGrid_apply]; norm_num]
        norm_num [F]
      have hM4 : (2 : ℕ) * 2 = 4 := by decide
      have h22r : (2 : ℝ) + 2 = 4 := by norm_num
      rw [hM4, h22r, hz, hp1]
      simp only [one_div, ofReal_inv, ofReal_ofNat, mul_one, neg_mul, Nat.cast_ofNat, ne_eq,
        mul_eq_zero, OfNat.ofNat_ne_zero, pi_ne_zero, or_self, not_false_eq_true,
        mul_div_cancel_right₀, ofReal_div, mul_zero, ofReal_zero, zero_div, mul_neg, zero_mul,
        neg_zero, Complex.exp_zero, add_zero, zero_sub, inv_eq_zero, mul_eq_left₀]
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * (2 / 4) * (4 / 2) * 2) =
          ((-2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [houter, hseq]
    simp only [Nat.cast_ofNat, mul_zero, zero_mul, add_zero, Complex.exp_zero, mul_one]
    push_cast; field_simp; norm_num
  refine ⟨continuous_compactTent, fun _ hy ↦ compactTent_eq_zero_of_not_Ioo hy, hright,
    fun heq ↦ ?_⟩
  rw [← heq, sub_self] at hdiff
  have hmul := congrArg (· * (12 * (Real.pi : ℂ))) hdiff
  field_simp at hmul; norm_num at hmul

/-- **Disproof of `eq:l004` (`s` omission error)**: keeping `Fin (Q + 1)` and `α_2 = -δ` on
compactly supported continuous `F(y) = max 0 (1 - |y|)` vanishing outside `(-1, 1)` (`a = 2`),
omitting `+ s` from the outer chirp (`Ql + f` instead of `Ql + f + s`) yields purely imaginary
`(2 / (3π)) * I` at `Q = 2, N = 1, a = 2, γ = π, l = 0, f = 1, s = 1 / 2`, disagreeing with
both `repairedL004Approx` at `s = 1 / 2` (`2 / (3π)`) and at `s = 0` (`2 / (3π)`). -/
theorem eq_l004_disproof_shift :
    let F : ℝ → ℂ := fun y ↦ ((max 0 (1 - |y|) : ℝ) : ℂ)
    let M : ℕ := 2 * 1
    let δ : ℝ := (2 / M) * Real.pi / (2 * Real.pi)
    let lhs : ℂ := ((2 / M / (2 * Real.pi) : ℝ) : ℂ) *
      Complex.exp (-Real.pi * Complex.I * (δ : ℂ) * (M : ℂ) *
        (((2 * 0 + 1 : ℕ) : ℂ) - (M : ℂ) / 2)) *
      FastFourier.frft
        (fun j : Fin (2 + 1) ↦ l004OuterSeq F 2 1 2 Real.pi 0 1 (1 / 2) j.1)
        ((1 : ℂ) + (1 / 2 : ℂ)) (-(δ : ℂ))
    Continuous F ∧ (∀ y ∉ Set.Ioo (-1 : ℝ) 1, F y = 0) ∧
      lhs ≠ repairedL004Approx F 2 1 2 Real.pi 0 1 (1 / 2) ∧
      lhs ≠ repairedL004Approx F 2 1 2 Real.pi 0 1 0 := by
  intro F M δ lhs
  have hδ : δ = 1 / 2 := by simp only [δ, M]; field_simp [Real.pi_ne_zero]; norm_num
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm1 : F (-1) = 0 := by norm_num [F]
  have hz : F 0 = 1 := by norm_num [F]
  have hp1 : F 1 = 0 := by norm_num [F]
  have hr_half : repairedL004Approx F 2 1 2 Real.pi 0 1 (1 / 2) =
      ((2 / (3 * Real.pi) : ℝ) : ℂ) := by
    rw [eq_l004_repair _ (by decide), Quadrature.compositeNewtonCotes_apply, Complex.real_smul]
    simp_rw [Complex.real_smul]
    simp only [frftOutputGrid_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      Quadrature.newtonCotesWeight_two_zero, Quadrature.newtonCotesWeight_two_one,
      Quadrature.newtonCotesWeight_two_two, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_zero, mul_zero, zero_add]
    push_cast
    have hm1' : F (-2 / 2 + 0 * ((2 / 2 - -2 / 2) / (2 * 1))) = 0 := by
      convert hm1 using 2; norm_num
    have hz' : F (-2 / 2 + 1 * ((2 / 2 - -2 / 2) / (2 * 1))) = 1 := by
      convert hz using 2; norm_num
    have hp1' : F (-2 / 2 + 2 * ((2 / 2 - -2 / 2) / (2 * 1))) = 0 := by
      convert hp1 using 2; norm_num
    rw [hm1', hz', hp1']
    have hb : Complex.I * (-2 / 2 + 1 * ((2 / 2 - -2 / 2) / (2 * 1))) *
        ((1 + 1 / 2 - 2 * 1 / 2) * (Real.pi : ℂ)) = 0 := by ring
    rw [hb, Complex.exp_zero]; field_simp; ring
  have hlhs_eq : lhs = ((2 / (3 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    have hrel : repairedL004Approx F 2 1 2 Real.pi 0 1 (1 / 2) = (-Complex.I) * lhs := by
      rw [repairedL004Approx_apply]; dsimp only [lhs, M, δ]
      have hratio : Complex.exp (-Real.pi * Complex.I *
          ((2 / ((2 * 1 : ℕ) : ℝ) * Real.pi / (2 * Real.pi) : ℝ) : ℂ) * ((2 * 1 : ℕ) : ℂ) *
          (((2 * 0 + 1 : ℕ) : ℂ) + (1 / 2 : ℝ) - ((2 * 1 : ℕ) : ℂ) / 2)) =
          (-Complex.I) * Complex.exp (-Real.pi * Complex.I *
            ((2 / ((2 * 1 : ℕ) : ℝ) * Real.pi / (2 * Real.pi) : ℝ) : ℂ) * ((2 * 1 : ℕ) : ℂ) *
            (((2 * 0 + 1 : ℕ) : ℂ) - ((2 * 1 : ℕ) : ℂ) / 2)) := by
        rw [show (-Real.pi * Complex.I *
              ((2 / ((2 * 1 : ℕ) : ℝ) * Real.pi / (2 * Real.pi) : ℝ) : ℂ) * ((2 * 1 : ℕ) : ℂ) *
              (((2 * 0 + 1 : ℕ) : ℂ) + (1 / 2 : ℝ) - ((2 * 1 : ℕ) : ℂ) / 2)) =
            -((Real.pi : ℂ) / 2 * Complex.I) + (-Real.pi * Complex.I *
              ((2 / ((2 * 1 : ℕ) : ℝ) * Real.pi / (2 * Real.pi) : ℝ) : ℂ) * ((2 * 1 : ℕ) : ℂ) *
              (((2 * 0 + 1 : ℕ) : ℂ) - ((2 * 1 : ℕ) : ℂ) / 2)) by
            push_cast; field_simp; ring,
          Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_eq_one_div,
          show (1 : ℂ) / Complex.I = -Complex.I by rw [div_eq_mul_inv, one_mul, Complex.inv_I]]
      rw [hratio]; push_cast; ring
    rw [hr_half] at hrel
    calc lhs = Complex.I * ((-Complex.I) * lhs) := by
          rw [← mul_assoc, mul_neg, Complex.I_mul_I]; ring
      _ = Complex.I * ((2 / (3 * Real.pi) : ℝ) : ℂ) := by rw [← hrel]
      _ = ((2 / (3 * Real.pi) : ℝ) : ℂ) * Complex.I := by ring
  have hr_zero : repairedL004Approx F 2 1 2 Real.pi 0 1 0 = ((2 / (3 * Real.pi) : ℝ) : ℂ) := by
    rw [eq_l004_repair _ (by decide), Quadrature.compositeNewtonCotes_apply, Complex.real_smul]
    simp_rw [Complex.real_smul]
    simp only [frftOutputGrid_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      Quadrature.newtonCotesWeight_two_zero, Quadrature.newtonCotesWeight_two_one,
      Quadrature.newtonCotesWeight_two_two, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_zero, mul_zero, zero_add, add_zero]
    push_cast
    have hm1' : F (-2 / 2 + 0 * ((2 / 2 - -2 / 2) / (2 * 1))) = 0 := by
      convert hm1 using 2; norm_num
    have hz' : F (-2 / 2 + 1 * ((2 / 2 - -2 / 2) / (2 * 1))) = 1 := by
      convert hz using 2; norm_num
    have hp1' : F (-2 / 2 + 2 * ((2 / 2 - -2 / 2) / (2 * 1))) = 0 := by
      convert hp1 using 2; norm_num
    have hb : Complex.I * (-2 / 2 + 1 * ((2 / 2 - -2 / 2) / (2 * 1))) *
        ((1 - 2 * 1 / 2) * (Real.pi : ℂ)) = 0 := by ring
    rw [hm1', hz', hp1', hb, Complex.exp_zero]; field_simp; ring
  have him_pos : 0 < 2 / (3 * Real.pi) := by positivity [Real.pi_pos]
  refine ⟨continuous_compactTent, fun _ hy ↦ compactTent_eq_zero_of_not_Ioo hy, fun h ↦ ?_,
    fun h ↦ ?_⟩
  · have him := congrArg Complex.im (hlhs_eq.symm.trans (h.trans hr_half))
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero] at him; linarith
  · have him := congrArg Complex.im (hlhs_eq.symm.trans (h.trans hr_zero))
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero] at him; linarith

end Papers.arxiv_2311_16379
