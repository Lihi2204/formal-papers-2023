/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "The Generalized Riemann
   Hypothesis from zeros of the zeta function", arXiv:2303.09510v3,
   https://arxiv.org/abs/2303.09510, DOI: https://doi.org/10.1007/s40993-023-00502-5. Original
   paper copyright (c) 2024 William D. Banks, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LFunctions.GonekIntegral
public import PaperLib.NumberTheory.LFunctions.DirichletSmoothedEquiv
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLeftLine
import PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis
import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Preliminaries for GRH from Zeros of the Riemann Zeta Function

This module formalizes Section 2 (`Preliminaries`) of William Banks,
*The Generalized Riemann Hypothesis from zeros of the zeta function*
(`RHvsGRH_II-v3.tex`, `arXiv:2303.09510v3`), together with the
corrected character Fourier inversion identity from Section 4 used in the main theorem and the
refutation of its literal printed statement under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_09510.lem_conGhoGon_homogeneous`: Gonek's homogeneous oscillatory integral
  asymptotic for `1 / 2 ≤ c ≤ 2`, `1 ≤ T`, and `0 < r`.
* `Papers.arxiv_2303_09510.lem_conGhoGon_extended`: repaired Gonek oscillatory integral
  asymptotic with `+ 1` error term on the full range `1 / 100 ≤ c ≤ 2`, `1 ≤ T`, `0 < r`.
* `Papers.arxiv_2303_09510.lem_conGhoGon_literal_false`,
  `Papers.arxiv_2303_09510.lem_conGhoGon_literal_false_one_div_hundred`,
  `Papers.arxiv_2303_09510.lem_conGhoGon_literal_false_of_lt_half`: refutations under standard
  Lean axioms of the homogeneous bound without `+ 1` for `1 / 100 ≤ c ≤ 2`, at `c = 1 / 100`, and
  for arbitrary `1 / 100 ≤ c < 1 / 2`.
* `Papers.arxiv_2303_09510.lem_ultraclean`: smoothed twisted von Mangoldt equivalence for
  `GeneralizedRiemannHypothesis`.
* `Papers.arxiv_2303_09510.lem_blue_of_rh`, `Papers.arxiv_2303_09510.lem_blue`: smoothed Prime
  Number Theorem under `RiemannHypothesis` with error `O(X ^ (1 / 2) * (log X) ^ 2)` (standard
  Lean axioms companion + unconditionalized headline via the registered `RH` pillar).
* `Papers.arxiv_2303_09510.lem_green_of_grh`, `Papers.arxiv_2303_09510.lem_green`: twisted
  smoothed von Mangoldt asymptotic under `GeneralizedRiemannHypothesis` with main term
  `(μ q / φ q) * (∫ u in Ioi 0, B u) * X` and error `O(X ^ (1 / 2 + ε))` (standard Lean axioms
  companion + unconditionalized headline via the registered Dirichlet `GRH` pillar).
* `Papers.arxiv_2303_09510.dirichletCharacter_apply_eq_sum_gaussSum`: corrected character
  Fourier expansion expressing `χ n` (for `n : ℤ`) in terms of `gaussSum χ ZMod.stdAddChar / q`
  without a spurious `χ (-1)` factor.
* `Papers.arxiv_2303_09510.eq_chi_basic_literal_false`: refutation under standard Lean axioms
  of the literal printed character Fourier identity multiplying the right-hand side by `χ (-1)`.

## Source correspondence

* `RHvsGRH_II-v3.tex`, Section 2 (`Preliminaries`):
  * Lemma 2.1 (`RHvsGRH_II-v3.tex:213-225`):
    `Papers.arxiv_2303_09510.lem_conGhoGon_homogeneous`,
    `Papers.arxiv_2303_09510.lem_conGhoGon_extended`,
    `Papers.arxiv_2303_09510.lem_conGhoGon_literal_false`,
    `Papers.arxiv_2303_09510.lem_conGhoGon_literal_false_one_div_hundred`,
    `Papers.arxiv_2303_09510.lem_conGhoGon_literal_false_of_lt_half`.
  * Lemma 2.2 (`RHvsGRH_II-v3.tex:261-273`): `Papers.arxiv_2303_09510.lem_ultraclean`.
  * Lemma 2.3 (`RHvsGRH_II-v3.tex:277-283`): `Papers.arxiv_2303_09510.lem_blue_of_rh`,
    `Papers.arxiv_2303_09510.lem_blue`.
  * Lemma 2.4 (`RHvsGRH_II-v3.tex:326-335`): `Papers.arxiv_2303_09510.lem_green_of_grh`,
    `Papers.arxiv_2303_09510.lem_green`.
* `RHvsGRH_II-v3.tex`, Section 4, eq. (4.4) (`RHvsGRH_II-v3.tex:631-635`):
  `Papers.arxiv_2303_09510.dirichletCharacter_apply_eq_sum_gaussSum`,
  `Papers.arxiv_2303_09510.eq_chi_basic_literal_false`.

## Formalization Notes

* **Lemma 2.1 (`RHvsGRH_II-v3.tex:213-225`)**: The source lemma asserts the homogeneous
  error bound `E(r, c) ≪ T^{c - 1/2} + T^{c + 1/2} / (|T - 2π r| + T^{1/2})` uniformly on
  `1 / 100 ≤ c ≤ 2`. For `c < 1 / 2`, `T^{c - 1/2} → 0` as `T → ∞`, so combining the
  hypothesized homogeneous bound at `c` with the extended bound at `c₂ ∈ (c, 1 / 2)` and
  shifting the contour from `Re s = c` to `Re s = c₂` forces the bottom horizontal integral at
  `Im s = 1` to be `O(r^{-c₂})`, contradicting its true `Θ(r^{-c} / log r)` asymptotic size
  (`|X(1 - c - i)| > 0`) as `r = exp k → ∞`. Hence the literal homogeneous statement fails under
  every `c ∈ [1 / 100, 1 / 2)` (`Papers.arxiv_2303_09510.lem_conGhoGon_literal_false`,
  `Papers.arxiv_2303_09510.lem_conGhoGon_literal_false_of_lt_half`). Adding `+ 1` yields the
  true uniform bound on `1 / 100 ≤ c ≤ 2` (`Papers.arxiv_2303_09510.lem_conGhoGon_extended`),
  while the homogeneous bound holds for `1 / 2 ≤ c ≤ 2`
  (`Papers.arxiv_2303_09510.lem_conGhoGon_homogeneous`), which suffices for the paper's only
  application in Section 3 (`c = 1 + 1 / log T > 1`).
* **Section 4, eq. (4.4) (`RHvsGRH_II-v3.tex:631-635, 645, 647, 650`)**:
  The source states `χ(n) = (χ(-1) τ(χ) / q) ∑_{m mod q} conj(χ(m)) e(-n m / q)` (`n ∈ ℤ`) with a
  spurious `χ(-1)` factor. Since `τ(χ) * τ(conj χ) = χ(-1) q` (both Gauss sums using `e(· / q)`)
  and `∑_m conj(χ(m)) e(-n m / q) = χ(-n) τ(conj χ) = χ(-1) χ(n) τ(conj χ)`, the two `χ(-1)`
  factors cancel (`χ(-1)² = 1`), so the literal printed identity fails for every odd primitive
  character (`Papers.arxiv_2303_09510.eq_chi_basic_literal_false`, witnessed modulo `q = 3` at
  `n = 1` where `1 = -1`). The exact identity has coefficient `τ(χ) / q` without `χ(-1)`
  (`Papers.arxiv_2303_09510.dirichletCharacter_apply_eq_sum_gaussSum`); in Section 4's
  downstream sum the extra `χ(-1)` factor is harmless because character orthogonality annihilates
  the main term and leaves `|χ(-1)| = 1` in the Big-O bound.
-/

public section

namespace Papers.arxiv_2303_09510

open Complex Real Filter Set Finset MeasureTheory Asymptotics
open scoped Topology ArithmeticFunction ContDiff

/-! ### 1. Gonek's oscillatory integral (Lemma 2.1) -/

/-- Gonek's homogeneous oscillatory integral asymptotic on `1 / 2 ≤ c ≤ 2`, `1 ≤ T`, and
`0 < r`: `(2π i)⁻¹ ∫_{c+i}^{c+iT} r^{-s} X(1-s) ds` equals `1_{r ≤ T / (2π)} exp(-2π i r)` up to
`O(r^{-c} (T^{c - 1/2} + T^{c + 1/2} / (|T - 2π r| + √T)))`. -/
theorem lem_conGhoGon_homogeneous :
    ∃ C : ℝ, 0 < C ∧ ∀ (c T r : ℝ), (1 / 2 : ℝ) ≤ c → c ≤ 2 → 1 ≤ T → 0 < r →
      ‖RiemannZeta.gonekIntegral r c T -
          (if r ≤ T / (2 * Real.pi) then
            Complex.exp (-2 * Real.pi * I * (r : ℂ))
          else 0)‖ ≤
        C * r ^ (-c) *
          (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) :=
  RiemannZeta.exists_norm_gonekIntegral_sub_le

/-- Extended Gonek oscillatory integral asymptotic with the `+ 1` boundary error term, valid
uniformly on `1 / 100 ≤ c ≤ 2`, `1 ≤ T`, and `0 < r`. -/
theorem lem_conGhoGon_extended :
    ∃ C : ℝ, 0 < C ∧ ∀ (c T r : ℝ), (1 / 100 : ℝ) ≤ c → c ≤ 2 → 1 ≤ T → 0 < r →
      ‖RiemannZeta.gonekIntegral r c T -
          (if r ≤ T / (2 * Real.pi) then
            Complex.exp (-2 * Real.pi * I * (r : ℂ))
          else 0)‖ ≤
        C * r ^ (-c) *
          (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T) + 1) :=
  RiemannZeta.exists_norm_gonekIntegral_sub_le_extended

/-- Refutation under standard Lean axioms of the literal homogeneous Gonek bound without `+ 1`
across `1 / 100 ≤ c ≤ 2`. -/
theorem lem_conGhoGon_literal_false :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (c T r : ℝ), (1 / 100 : ℝ) ≤ c → c ≤ 2 → 1 ≤ T → 0 < r →
      ‖RiemannZeta.gonekIntegral r c T -
          (if r ≤ T / (2 * Real.pi) then
            Complex.exp (-2 * Real.pi * I * (r : ℂ))
          else 0)‖ ≤
        C * r ^ (-c) *
          (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) := by
  rintro ⟨C, hC, hbd⟩
  exact RiemannZeta.not_exists_norm_gonekIntegral_sub_le_one_div_hundred
    ⟨C, hC, fun T r hT hr ↦ hbd (1 / 100) T r le_rfl (by norm_num) hT hr⟩

/-- Refutation under standard Lean axioms of the homogeneous Gonek bound without `+ 1` at
`c = 1 / 100`. -/
theorem lem_conGhoGon_literal_false_one_div_hundred :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (T r : ℝ), 1 ≤ T → 0 < r →
      ‖RiemannZeta.gonekIntegral r (1 / 100) T -
          (if r ≤ T / (2 * Real.pi) then
            Complex.exp (-2 * Real.pi * I * (r : ℂ))
          else 0)‖ ≤
        C * r ^ (-(1 / 100 : ℝ)) *
          (T ^ ((1 / 100 : ℝ) - 1 / 2) +
            T ^ ((1 / 100 : ℝ) + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) :=
  RiemannZeta.not_exists_norm_gonekIntegral_sub_le_one_div_hundred

/-- Refutation under standard Lean axioms of the homogeneous Gonek bound without `+ 1` for every
abscissa `c ∈ [1 / 100, 1 / 2)`. -/
theorem lem_conGhoGon_literal_false_of_lt_half {c : ℝ} (hc1 : (1 / 100 : ℝ) ≤ c)
    (hc2 : c < 1 / 2) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (T r : ℝ), 1 ≤ T → 0 < r →
      ‖RiemannZeta.gonekIntegral r c T -
          (if r ≤ T / (2 * Real.pi) then
            Complex.exp (-2 * Real.pi * I * (r : ℂ))
          else 0)‖ ≤
        C * r ^ (-c) *
          (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) :=
  RiemannZeta.not_exists_norm_gonekIntegral_sub_le_of_lt_half hc1 hc2

/-! ### 2. Smoothed GRH equivalence (Lemma 2.2) -/

/-- `GeneralizedRiemannHypothesis` is equivalent to `RiemannHypothesis` together with the
`O_{q, B, ε}(X ^ (1 / 2 + ε))` smoothed twisted von Mangoldt estimate for all primitive
Dirichlet characters of modulus `q > 1` and all `B ∈ C_c^∞(ℝ_{> 0})`. -/
theorem lem_ultraclean :
    GeneralizedRiemannHypothesis ↔
      RiemannHypothesis ∧
      ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
        ∀ (B : ℝ → ℂ), ContDiff ℝ ∞ B → HasCompactSupport B → tsupport B ⊆ Set.Ioi 0 →
          ∀ ε : ℝ, 0 < ε →
            (fun X : ℝ ↦ ∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / X))
              =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) :=
  GeneralizedRiemannHypothesis.iff_smoothed

/-! ### 3. Smoothed Prime Number Theorem under RH (Lemma 2.3) -/

private lemma eq_zero_at_left_endpoint {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) {u₁ u₂ : ℝ}
    (hsupp : ∀ u : ℝ, u ∉ Set.Icc u₁ u₂ → B u = 0) : B u₁ = 0 := by
  have htend : Tendsto B (𝓝[<] u₁) (𝓝 (B u₁)) :=
    hB.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : B =ᶠ[𝓝[<] u₁] 0 :=
    Eventually.mono self_mem_nhdsWithin fun u hu ↦ hsupp u fun hmem ↦ not_le.mpr hu hmem.1
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)

private lemma eq_zero_at_right_endpoint {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) {u₁ u₂ : ℝ}
    (hsupp : ∀ u : ℝ, u ∉ Set.Icc u₁ u₂ → B u = 0) : B u₂ = 0 := by
  have htend : Tendsto B (𝓝[>] u₂) (𝓝 (B u₂)) :=
    hB.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : B =ᶠ[𝓝[>] u₂] 0 :=
    Eventually.mono self_mem_nhdsWithin fun u hu ↦ hsupp u fun hmem ↦ not_le.mpr hu hmem.2
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)

private lemma integral_Ioi_eq_intervalIntegral {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B)
    {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂)
    (hsupp : ∀ u : ℝ, u ∉ Set.Icc u₁ u₂ → B u = 0) :
    ∫ u in Set.Ioi (0 : ℝ), B u = ∫ u in u₁..u₂, B u := by
  have hBu₁ : B u₁ = 0 := eq_zero_at_left_endpoint hB hsupp
  rw [intervalIntegral.integral_of_le hu₁₂]
  refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun u hu ↦ hu₁.trans hu.1) fun u hu ↦ ?_
  have hnot : u ∉ Set.Ioc u₁ u₂ := hu.2
  rcases le_or_gt u u₁ with hle | hgt
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hBu₁
    · exact hsupp u fun hmem ↦ not_le.mpr hlt hmem.1
  · have hgt2 : u₂ < u := by
      by_contra hle2
      exact hnot ⟨hgt, not_lt.mp hle2⟩
    exact hsupp u fun hmem ↦ not_le.mpr hgt2 hmem.2

private lemma integral_deriv_mul_id_eq_neg_integral_Ioi {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B)
    {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂)
    (hsupp : ∀ u : ℝ, u ∉ Set.Icc u₁ u₂ → B u = 0) :
    ∫ u in u₁..u₂, deriv B u * (u : ℂ) = -∫ u in Set.Ioi (0 : ℝ), B u := by
  have hBu₁ : B u₁ = 0 := eq_zero_at_left_endpoint hB hsupp
  have hBu₂ : B u₂ = 0 := eq_zero_at_right_endpoint hB hsupp
  have hu_deriv : ∀ x ∈ Set.uIcc u₁ u₂, HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) x :=
    fun x _ ↦ by
      simpa only [Complex.real_smul, mul_one, Complex.ofReal_one] using
        (hasDerivAt_id' x).smul_const (1 : ℂ)
  have hv_deriv : ∀ x ∈ Set.uIcc u₁ u₂, HasDerivAt B (deriv B x) x := fun x _ ↦
    (hB.differentiable (by simp) x).hasDerivAt
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
    intervalIntegrable_const ((hB.continuous_deriv (by simp)).intervalIntegrable u₁ u₂)
  rw [hBu₂, hBu₁, mul_zero, mul_zero, sub_self, zero_sub] at hparts
  have hswap : ∫ u in u₁..u₂, deriv B u * (u : ℂ) = ∫ u in u₁..u₂, (u : ℂ) * deriv B u :=
    intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
  have hBint : ∫ u in u₁..u₂, (1 : ℂ) * B u = ∫ u in Set.Ioi (0 : ℝ), B u := by
    rw [integral_Ioi_eq_intervalIntegral hB hu₁ hu₁₂ hsupp]
    exact intervalIntegral.integral_congr fun u _ ↦ one_mul _
  rw [hswap, hparts, hBint]

private lemma intervalIntegrable_deriv_mul_psi {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B)
    {u₁ u₂ X : ℝ} (hu₁₂ : u₁ ≤ u₂) (hX : 0 ≤ X) :
    IntervalIntegrable (fun u ↦ deriv B u * ((Chebyshev.psi (X * u) : ℝ) : ℂ)) volume u₁ u₂ := by
  have hint_deriv : IntervalIntegrable (fun u ↦ ‖deriv B u‖) volume u₁ u₂ :=
    ((hB.continuous_deriv (by simp)).norm).intervalIntegrable u₁ u₂
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu₁₂]
  refine Integrable.mono'
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hu₁₂).mp hint_deriv).mul_const
        (Chebyshev.psi (X * u₂))) ?_ ?_
  · have hfl : Measurable (fun u : ℝ ↦ ⌊X * u⌋₊) :=
      (measurable_id.const_mul X).nat_floor
    have hmeas_psi : Measurable (fun u : ℝ ↦ ((Chebyshev.psi (X * u) : ℝ) : ℂ)) := by
      have hcomp : (fun u : ℝ ↦ ((Chebyshev.psi (X * u) : ℝ) : ℂ)) =
          (fun n : ℕ ↦ ((Chebyshev.psi n : ℝ) : ℂ)) ∘ (fun u : ℝ ↦ ⌊X * u⌋₊) := by
        ext u
        dsimp only [Function.comp_apply]
        rw [Chebyshev.psi_eq_psi_coe_floor (X * u)]
      rw [hcomp]
      exact measurable_from_nat.comp hfl
    exact ((hB.continuous_deriv (by simp)).measurable.mul hmeas_psi).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Chebyshev.psi_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Chebyshev.psi_mono (mul_le_mul_of_nonneg_left hu.2 hX))
      (norm_nonneg _)

/-- Under `RiemannHypothesis`, for any smooth compactly supported test function `B` on `(0, ∞)`,
`∑' n, Λ(n) * B(n / X) - (∫ u in Ioi 0, B u) * X = O_B(X ^ (1 / 2) * (log X) ^ 2)` as
`X → ∞` (standard Lean axioms companion with explicit `RiemannHypothesis` binder). -/
theorem lem_blue_of_rh (hRH : RiemannHypothesis) {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B)
    (hcomp : HasCompactSupport B) (hsupp : tsupport B ⊆ Set.Ioi 0) :
    (fun X : ℝ ↦
      (∑' n : ℕ, (Λ n : ℂ) * B ((n : ℝ) / X)) -
        (∫ u in Set.Ioi (0 : ℝ), B u) * (X : ℂ))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2) := by
  have ha0 : (Λ 0 : ℂ) = 0 := by simp
  obtain ⟨u₁, u₂, hu₁, hu₁₂, hsupp_Icc, habel⟩ :=
    DirichletCharacter.exists_smooth_abel_summation (a := fun n : ℕ ↦ (Λ n : ℂ))
      ha0 hB hcomp hsupp
  obtain ⟨C, hC, hpsi_bd⟩ :=
    Chebyshev.exists_abs_psi_sub_self_le_mul_sqrt_log_sq_of_riemannHypothesis hRH
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set I_B : ℝ := ∫ u in u₁..u₂, ‖deriv B u‖
  set K_B : ℝ := 1 + max 0 (Real.log u₂) / Real.log 2
  set M : ℝ := I_B * (C * Real.sqrt u₂ * K_B ^ 2)
  have hu₂ : 0 < u₂ := hu₁.trans_le hu₁₂
  have hKB_nn : 0 ≤ K_B := by dsimp only [K_B]; positivity
  refine IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop (max 2 (2 / u₁))] with X hX
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hXu₁ : 2 / u₁ ≤ X := (le_max_right _ _).trans hX
  have hX_pos : 0 < X := by linarith
  have hlogX_ge : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hlogX_pos : 0 < Real.log X := hlog2_pos.trans_le hlogX_ge
  have hlog_ge_one : 1 ≤ Real.log X / Real.log 2 := (one_le_div hlog2_pos).mpr hlogX_ge
  have hlog_u₂_bd : Real.log u₂ ≤ (max 0 (Real.log u₂) / Real.log 2) * Real.log X := by
    calc Real.log u₂ ≤ max 0 (Real.log u₂) * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ max 0 (Real.log u₂) * (Real.log X / Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_ge_one (le_max_left _ _)
      _ = (max 0 (Real.log u₂) / Real.log 2) * Real.log X := by ring
  have hmain_int : (∫ u in Set.Ioi (0 : ℝ), B u) * (X : ℂ) =
      -∫ u in u₁..u₂, deriv B u * ((X * u : ℝ) : ℂ) := by
    have hparts := integral_deriv_mul_id_eq_neg_integral_Ioi hB hu₁ hu₁₂ hsupp_Icc
    calc (∫ u in Set.Ioi (0 : ℝ), B u) * (X : ℂ)
        = -(X : ℂ) * ∫ u in u₁..u₂, deriv B u * (u : ℂ) := by rw [hparts]; ring
      _ = -((X : ℂ) * ∫ u in u₁..u₂, deriv B u * (u : ℂ)) := by ring
      _ = -∫ u in u₁..u₂, (X : ℂ) * (deriv B u * (u : ℂ)) := by
          rw [intervalIntegral.integral_const_mul]
      _ = -∫ u in u₁..u₂, deriv B u * ((X * u : ℝ) : ℂ) := by
          congr 1
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          push_cast; ring
  have hint_psi := intervalIntegrable_deriv_mul_psi hB hu₁₂ hX_pos.le
  have hint_lin : IntervalIntegrable (fun u ↦ deriv B u * ((X * u : ℝ) : ℂ)) volume u₁ u₂ := by
    have hcont : Continuous (fun u : ℝ ↦ deriv B u * ((X * u : ℝ) : ℂ)) :=
      (hB.continuous_deriv (by simp)).mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
    exact hcont.intervalIntegrable u₁ u₂
  have heq_diff : (∑' n : ℕ, (Λ n : ℂ) * B ((n : ℝ) / X)) -
      (∫ u in Set.Ioi (0 : ℝ), B u) * (X : ℂ) =
      -∫ u in u₁..u₂,
        (deriv B u * ((Chebyshev.psi (X * u) : ℝ) : ℂ) - deriv B u * ((X * u : ℝ) : ℂ)) := by
    rw [(habel hX_pos).2, hmain_int]
    have hpsi_cast : ∫ u in u₁..u₂, deriv B u * (∑ n ∈ Finset.Ioc 0 ⌊X * u⌋₊, (Λ n : ℂ)) =
        ∫ u in u₁..u₂, deriv B u * ((Chebyshev.psi (X * u) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [Chebyshev.psi, Complex.ofReal_sum]
    rw [hpsi_cast, neg_sub_neg, ← intervalIntegral.integral_sub hint_lin hint_psi]
    calc ∫ u in u₁..u₂,
          (deriv B u * ((X * u : ℝ) : ℂ) - deriv B u * ((Chebyshev.psi (X * u) : ℝ) : ℂ))
        = ∫ u in u₁..u₂,
            -(deriv B u * ((Chebyshev.psi (X * u) : ℝ) : ℂ) - deriv B u * ((X * u : ℝ) : ℂ)) :=
          intervalIntegral.integral_congr fun u _ ↦ by ring
      _ = -∫ u in u₁..u₂,
            (deriv B u * ((Chebyshev.psi (X * u) : ℝ) : ℂ) - deriv B u * ((X * u : ℝ) : ℂ)) :=
          intervalIntegral.integral_neg
  rw [heq_diff, norm_neg, Real.norm_of_nonneg (by positivity)]
  have hint_deriv : IntervalIntegrable (fun u ↦ ‖deriv B u‖) volume u₁ u₂ :=
    ((hB.continuous_deriv (by simp)).norm).intervalIntegrable u₁ u₂
  have hbd_on : ∀ u ∈ Set.Icc u₁ u₂,
      ‖deriv B u * ((Chebyshev.psi (X * u) : ℝ) : ℂ) - deriv B u * ((X * u : ℝ) : ℂ)‖ ≤
        ‖deriv B u‖ * (C * Real.sqrt u₂ * K_B ^ 2 * (X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2)) :=
    fun u hu ↦ by
      have hXu_ge2 : 2 ≤ X * u := by
        calc (2 : ℝ) = (2 / u₁) * u₁ := by field_simp [hu₁.ne']
          _ ≤ X * u₁ := mul_le_mul_of_nonneg_right hXu₁ hu₁.le
          _ ≤ X * u := mul_le_mul_of_nonneg_left hu.1 hX_pos.le
      have hXu_pos : 0 < X * u := by linarith
      have hsqrt_le : Real.sqrt (X * u) ≤ Real.sqrt u₂ * X ^ (1 / 2 : ℝ) := by
        calc Real.sqrt (X * u) ≤ Real.sqrt (X * u₂) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu.2 hX_pos.le)
          _ = Real.sqrt X * Real.sqrt u₂ := Real.sqrt_mul hX_pos.le u₂
          _ = Real.sqrt u₂ * X ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow, mul_comm]
      have hlog_le : Real.log (X * u) ≤ K_B * Real.log X := by
        calc Real.log (X * u) ≤ Real.log (X * u₂) :=
              Real.log_le_log hXu_pos (mul_le_mul_of_nonneg_left hu.2 hX_pos.le)
          _ = Real.log X + Real.log u₂ := Real.log_mul hX_pos.ne' hu₂.ne'
          _ ≤ Real.log X + (max 0 (Real.log u₂) / Real.log 2) * Real.log X := by linarith
          _ = K_B * Real.log X := by dsimp only [K_B]; ring
      have hlog_sq : (Real.log (X * u)) ^ 2 ≤ K_B ^ 2 * (Real.log X) ^ 2 := by
        have hnn : 0 ≤ Real.log (X * u) := Real.log_nonneg (by linarith)
        calc (Real.log (X * u)) ^ 2 ≤ (K_B * Real.log X) ^ 2 := pow_le_pow_left₀ hnn hlog_le 2
          _ = K_B ^ 2 * (Real.log X) ^ 2 := by ring
      have hterm_bd : |Chebyshev.psi (X * u) - X * u| ≤
          C * Real.sqrt u₂ * K_B ^ 2 * (X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2) := by
        calc |Chebyshev.psi (X * u) - X * u|
            ≤ C * Real.sqrt (X * u) * (Real.log (X * u)) ^ 2 := hpsi_bd (X * u) hXu_ge2
          _ ≤ C * (Real.sqrt u₂ * X ^ (1 / 2 : ℝ)) * (K_B ^ 2 * (Real.log X) ^ 2) := by gcongr
          _ = C * Real.sqrt u₂ * K_B ^ 2 * (X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2) := by ring
      rw [show deriv B u * ((Chebyshev.psi (X * u) : ℝ) : ℂ) - deriv B u * ((X * u : ℝ) : ℂ) =
            deriv B u * ((Chebyshev.psi (X * u) - X * u : ℝ) : ℂ) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hterm_bd (norm_nonneg _)
  calc ‖∫ u in u₁..u₂,
          (deriv B u * ((Chebyshev.psi (X * u) : ℝ) : ℂ) - deriv B u * ((X * u : ℝ) : ℂ))‖
      ≤ ∫ u in u₁..u₂,
          ‖deriv B u * ((Chebyshev.psi (X * u) : ℝ) : ℂ) - deriv B u * ((X * u : ℝ) : ℂ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hu₁₂
    _ ≤ ∫ u in u₁..u₂, ‖deriv B u‖ *
          (C * Real.sqrt u₂ * K_B ^ 2 * (X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2)) :=
        intervalIntegral.integral_mono_on hu₁₂ (hint_psi.sub hint_lin).norm
          (hint_deriv.mul_const _) hbd_on
    _ = M * (X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2) := by
        rw [intervalIntegral.integral_mul_const]; dsimp only [M, I_B]; ring

/-- Unconditionalized headline form of `Papers.arxiv_2303_09510.lem_blue_of_rh` (Lemma 2.3,
`"Assume RH."`), discharging the `RiemannHypothesis` assumption via the registered zeta `RH`
pillar `PaperLib.RiemannZeta.riemannHypothesis`. -/
theorem lem_blue {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B)
    (hcomp : HasCompactSupport B) (hsupp : tsupport B ⊆ Set.Ioi 0) :
    (fun X : ℝ ↦
      (∑' n : ℕ, (Λ n : ℂ) * B ((n : ℝ) / X)) -
        (∫ u in Set.Ioi (0 : ℝ), B u) * (X : ℂ))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2) :=
  lem_blue_of_rh PaperLib.RiemannZeta.riemannHypothesis hB hcomp hsupp

/-! ### 4. Twisted smoothed von Mangoldt asymptotic under GRH (Lemma 2.4) -/

private lemma exp_neg_two_pi_mul_eq_stdAddChar {m q : ℕ} [NeZero q] (n : ℕ) :
    Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ((m : ℝ) / (q : ℝ)) : ℂ)) =
      (ZMod.stdAddChar.mulShift (-(m : ZMod q))) (n : ZMod q) := by
  rw [AddChar.mulShift_apply,
    show -(m : ZMod q) * (n : ZMod q) = ((-( (m : ℤ) * (n : ℤ)) : ℤ) : ZMod q) by
      push_cast; ring,
    ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private lemma exp_neg_two_pi_mul_eq_sum_dirichletCharacter {m q : ℕ} [NeZero q]
    {n : ℕ} (hn : n.Coprime q) :
    Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ((m : ℝ) / (q : ℝ)) : ℂ)) =
      (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (-(m : ZMod q))) * χ n := by
  let e := ZMod.stdAddChar.mulShift (-(m : ZMod q))
  have hn_unit : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn
  have hphi_ne : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have horth : ∀ a : ZMod q,
      ∑ χ : DirichletCharacter ℂ q, χ⁻¹ a * χ (n : ZMod q) =
        if a = (n : ZMod q) then (q.totient : ℂ) else 0 := fun a ↦ by
    by_cases ha : IsUnit a
    · obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, hv⟩ := hn_unit
      have hchar : ∀ χ : DirichletCharacter ℂ q,
          χ⁻¹ (u : ZMod q) * χ (n : ZMod q) = χ (((u⁻¹ * v : (ZMod q)ˣ) : ZMod q)) := fun χ ↦ by
        rw [← hv]
        calc χ⁻¹ (u : ZMod q) * χ (v : ZMod q)
            = (χ.toUnitHom u⁻¹ : ℂ) * (χ.toUnitHom v : ℂ) := by
                simp [MulChar.inv_apply_eq_inv]
          _ = (χ.toUnitHom (u⁻¹ * v) : ℂ) := by rw [map_mul, Units.val_mul]
          _ = χ (((u⁻¹ * v : (ZMod q)ˣ) : ZMod q)) := by simp
      simp_rw [hchar, DirichletCharacter.sum_characters_eq]
      have heq_iff : (((u⁻¹ * v : (ZMod q)ˣ) : ZMod q) = 1) ↔ (u : ZMod q) = (n : ZMod q) := by
        rw [← Units.val_one, Units.val_inj, inv_mul_eq_one, ← Units.val_inj, hv]
      simp only [heq_iff]
    · have hne : a ≠ (n : ZMod q) := fun h ↦ ha (h ▸ hn_unit)
      rw [ite_eq_right hne]
      exact Finset.sum_eq_zero fun χ _ ↦ by rw [MulChar.map_nonunit _ ha, zero_mul]
  have hsum : ∑ χ : DirichletCharacter ℂ q, gaussSum χ⁻¹ e * χ n =
      e (n : ZMod q) * (q.totient : ℂ) := by
    calc ∑ χ : DirichletCharacter ℂ q, gaussSum χ⁻¹ e * χ n
        = ∑ χ : DirichletCharacter ℂ q, ∑ a : ZMod q, e a * (χ⁻¹ a * χ (n : ZMod q)) := by
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [gaussSum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
      _ = ∑ a : ZMod q, e a * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ a * χ (n : ZMod q) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ a : ZMod q, e a * (if a = (n : ZMod q) then (q.totient : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ by rw [horth a]
      _ = e (n : ZMod q) * (q.totient : ℂ) := by
          simp
  rw [exp_neg_two_pi_mul_eq_stdAddChar n, hsum, mul_comm (q.totient : ℂ)⁻¹, mul_assoc,
    mul_inv_cancel₀ hphi_ne, mul_one]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      linarith [Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f),
        Finset.sum_nonneg (s := t a ∩ s.biUnion t) fun b _ ↦ hf b]
    linarith

private lemma sum_vonMangoldt_not_coprime_le {q : ℕ} (hq : q ≠ 0) (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Coprime q), Λ n ≤
      (q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2) := by
  have hlog2_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.filter_empty, Finset.sum_empty,
      Nat.cast_zero, zero_add]
    positivity
  have hsub_eq :
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Coprime q), Λ n =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Coprime q ∧ IsPrimePow n), Λ n := by
    symm
    refine Finset.sum_subset (fun n hn ↦ ?_) fun n hn hnot ↦ ?_
    · simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    · simp only [Finset.mem_filter, not_and] at hn hnot
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (hnot hn.1 hn.2)
  have hcov : (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Coprime q ∧ IsPrimePow n) ⊆
      q.primeFactors.biUnion (fun p ↦ (Finset.Icc 1 (Nat.log p N)).image (fun k ↦ p ^ k)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨p, k, hp, hk_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hn.2.2
    have hnot_cop : ¬ p.Coprime q := fun hcop ↦ hn.2.1 (hcop.pow_left k)
    have hpdvd : p ∣ q := by
      by_contra hndvd
      exact hnot_cop (hp.coprime_iff_not_dvd.mpr hndvd)
    have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hq⟩
    have hk_le : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hn.1.2
    exact Finset.mem_biUnion.mpr ⟨p, hp_mem, Finset.mem_image.mpr
      ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, rfl⟩⟩
  have hprime_bd : ∀ p ∈ q.primeFactors,
      ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k ↦ p ^ k), Λ n ≤ Real.log ((N : ℝ) + 2) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hinj : Set.InjOn (fun k : ℕ ↦ p ^ k) (Finset.Icc 1 (Nat.log p N) : Set ℕ) :=
      fun a _ b _ h ↦ Nat.pow_right_injective hp.two_le h
    rw [Finset.sum_image hinj]
    have hconst : ∑ k ∈ Finset.Icc 1 (Nat.log p N), Λ (p ^ k) =
        (Nat.log p N : ℝ) * Real.log p := by
      have hterm : ∀ k ∈ Finset.Icc 1 (Nat.log p N), Λ (p ^ k) = Real.log p := fun k hk ↦ by
        have hk_ne : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [ArithmeticFunction.vonMangoldt_apply_pow hk_ne,
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul]
    rw [hconst, ← Real.log_pow]
    refine Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) _) ?_
    have hpow_le : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p hN0
    have hpow_real : (p : ℝ) ^ Nat.log p N ≤ (N : ℝ) := by exact_mod_cast hpow_le
    linarith
  calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Coprime q), Λ n
      = ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Coprime q ∧ IsPrimePow n), Λ n := hsub_eq
    _ ≤ ∑ n ∈ q.primeFactors.biUnion
          (fun p ↦ (Finset.Icc 1 (Nat.log p N)).image (fun k ↦ p ^ k)), Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov
          fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ p ∈ q.primeFactors,
          ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k ↦ p ^ k), Λ n :=
        sum_biUnion_le_of_nonneg _ _ fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log ((N : ℝ) + 2) := Finset.sum_le_sum hprime_bd
    _ = (q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma rpow_half_mul_log_sq_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun X : ℝ ↦ X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2)
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) := by
  refine IsBigO.of_bound (4 / ε ^ 2) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX1
  have hX_pos : 0 < X := by linarith
  have hlog_bd : Real.log X ≤ X ^ (ε / 2) / (ε / 2) :=
    Real.log_le_rpow_div hX_pos.le (half_pos hε)
  have hlog_sq : (Real.log X) ^ 2 ≤ (4 / ε ^ 2) * X ^ ε := by
    calc (Real.log X) ^ 2 ≤ (X ^ (ε / 2) / (ε / 2)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg hX1) hlog_bd 2
      _ = (4 / ε ^ 2) * (X ^ (ε / 2)) ^ (2 : ℕ) := by ring
      _ = (4 / ε ^ 2) * X ^ ε := by
          rw [← Real.rpow_natCast (X ^ (ε / 2)) 2, ← Real.rpow_mul hX_pos.le]
          ring_nf
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg hX_pos.le _)]
  calc X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2
      ≤ X ^ (1 / 2 : ℝ) * ((4 / ε ^ 2) * X ^ ε) := by gcongr
    _ = (4 / ε ^ 2) * (X ^ (1 / 2 : ℝ) * X ^ ε) := by ring
    _ = (4 / ε ^ 2) * X ^ ((1 / 2 : ℝ) + ε) := by rw [← Real.rpow_add hX_pos]

private lemma apply_div_eq_zero_of_lt_floor {B : ℝ → ℂ} {u₁ u₂ X : ℝ}
    (hX : 0 < X) (hsupp_Icc : ∀ u : ℝ, u ∉ Set.Icc u₁ u₂ → B u = 0)
    {n : ℕ} (hn : ⌊X * u₂⌋₊ < n) : B ((n : ℝ) / X) = 0 := by
  have hlt : X * u₂ < (n : ℝ) := Nat.lt_of_floor_lt hn
  have hdiv : u₂ < (n : ℝ) / X := (lt_div_iff₀ hX).mpr (by linarith)
  exact hsupp_Icc _ fun hmem ↦ not_le.mpr hdiv hmem.2

private lemma isBigO_noncoprime_smoothed_vonMangoldt {q : ℕ} (hq : q ≠ 0)
    (w : ℕ → ℂ) (hw : ∀ n : ℕ, ‖w n‖ ≤ 1)
    {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) (hcomp : HasCompactSupport B)
    (hsupp : tsupport B ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    (fun X : ℝ ↦ ∑' n : ℕ,
        if n.Coprime q then (0 : ℂ) else (Λ n : ℂ) * w n * B ((n : ℝ) / X))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) := by
  have ha0 : (Λ 0 : ℂ) = 0 := by simp
  obtain ⟨u₁, u₂, hu₁, hu₁₂, hsupp_Icc, _⟩ :=
    DirichletCharacter.exists_smooth_abel_summation (a := fun n : ℕ ↦ (Λ n : ℂ))
      ha0 hB hcomp hsupp
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hB.continuous.continuousOn (s := Set.Icc u₁ u₂))
  set M_B : ℝ := max M₀ 0
  have hB_bd : ∀ u : ℝ, ‖B u‖ ≤ M_B := fun u ↦ by
    by_cases hu : u ∈ Set.Icc u₁ u₂
    · exact (hM₀ u hu).trans (le_max_left _ _)
    · rw [hsupp_Icc u hu, norm_zero]
      exact le_max_right _ _
  have hu₂ : 0 < u₂ := hu₁.trans_le hu₁₂
  set C_q : ℝ := (q.primeFactors.card : ℝ) * M_B
  set K_log : ℝ := max 0 (Real.log (u₂ + 2)) + 1 / (1 / 2 + ε)
  refine IsBigO.of_bound (C_q * K_log) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX1
  have hX_pos : 0 < X := by linarith
  set N : ℕ := ⌊X * u₂⌋₊
  let g : ℕ → ℂ := fun n ↦
    if n.Coprime q then 0 else (Λ n : ℂ) * w n * B ((n : ℝ) / X)
  have hsupp_g : ∀ n ∉ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Coprime q), g n = 0 := fun n hn ↦ by
    dsimp only [g]
    by_cases hcop : n.Coprime q
    · simp [hcop]
    · rw [ite_eq_right hcop]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hnot_le : N < n := lt_of_not_ge fun hle ↦
          hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hle⟩, hcop⟩)
        rw [apply_div_eq_zero_of_lt_floor hX_pos hsupp_Icc hnot_le, mul_zero]
  rw [tsum_eq_sum hsupp_g]
  have hterm_bd : ∀ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Coprime q),
      ‖g n‖ ≤ M_B * Λ n := fun n hn ↦ by
    have hncop : ¬ n.Coprime q := (Finset.mem_filter.mp hn).2
    dsimp only [g]
    rw [ite_eq_right hncop, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc Λ n * ‖w n‖ * ‖B ((n : ℝ) / X)‖
        ≤ Λ n * 1 * M_B := by
          gcongr
          · exact hw n
          · exact hB_bd _
      _ = M_B * Λ n := by ring
  have hlog_bd : Real.log ((N : ℝ) + 2) ≤ K_log * X ^ ((1 / 2 : ℝ) + ε) := by
    have hN_le : (N : ℝ) + 2 ≤ (u₂ + 2) * X := by
      have hfl : (N : ℝ) ≤ X * u₂ := Nat.floor_le (mul_pos hX_pos hu₂).le
      nlinarith
    have hlog_X : Real.log X ≤ (1 / (1 / 2 + ε)) * X ^ ((1 / 2 : ℝ) + ε) :=
      (Real.log_le_rpow_div (ε := 1 / 2 + ε) hX_pos.le (by positivity)).trans_eq (by ring)
    have h1_le : (1 : ℝ) ≤ X ^ ((1 / 2 : ℝ) + ε) :=
      Real.one_le_rpow hX1 (by positivity)
    have hlog_u₂ : Real.log (u₂ + 2) ≤ max 0 (Real.log (u₂ + 2)) * 1 := by
      simpa only [mul_one] using le_max_right (0 : ℝ) (Real.log (u₂ + 2))
    calc Real.log ((N : ℝ) + 2) ≤ Real.log ((u₂ + 2) * X) :=
          Real.log_le_log (by positivity) hN_le
      _ = Real.log (u₂ + 2) + Real.log X := Real.log_mul (by positivity) hX_pos.ne'
      _ ≤ max 0 (Real.log (u₂ + 2)) * 1 + (1 / (1 / 2 + ε)) * X ^ ((1 / 2 : ℝ) + ε) := by
          linarith
      _ ≤ max 0 (Real.log (u₂ + 2)) * X ^ ((1 / 2 : ℝ) + ε) +
            (1 / (1 / 2 + ε)) * X ^ ((1 / 2 : ℝ) + ε) := by gcongr
      _ = K_log * X ^ ((1 / 2 : ℝ) + ε) := by dsimp only [K_log]; ring
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hX_pos.le _)]
  calc ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Coprime q), g n‖
      ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Coprime q), ‖g n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Coprime q), M_B * Λ n :=
        Finset.sum_le_sum hterm_bd
    _ = M_B * ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Coprime q), Λ n := by
        rw [← Finset.mul_sum]
    _ ≤ M_B * ((q.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 2)) := by
        gcongr; exact sum_vonMangoldt_not_coprime_le hq N
    _ = C_q * Real.log ((N : ℝ) + 2) := by dsimp only [C_q]; ring
    _ ≤ C_q * (K_log * X ^ ((1 / 2 : ℝ) + ε)) := by gcongr
    _ = C_q * K_log * X ^ ((1 / 2 : ℝ) + ε) := by ring

private lemma summable_smoothed_vonMangoldt {B : ℝ → ℂ} {u₁ u₂ X : ℝ}
    (hX : 0 < X) (hsupp_Icc : ∀ u : ℝ, u ∉ Set.Icc u₁ u₂ → B u = 0) (w : ℕ → ℂ) :
    Summable fun n : ℕ ↦ (Λ n : ℂ) * w n * B ((n : ℝ) / X) := by
  refine summable_of_ne_finset_zero (s := Finset.Iic ⌊X * u₂⌋₊) fun n hn ↦ ?_
  rw [apply_div_eq_zero_of_lt_floor hX hsupp_Icc
    (by simpa only [Finset.mem_Iic, not_le] using hn), mul_zero]

private lemma summable_noncoprime_smoothed_vonMangoldt (q : ℕ) {B : ℝ → ℂ} {u₁ u₂ X : ℝ}
    (hX : 0 < X) (hsupp_Icc : ∀ u : ℝ, u ∉ Set.Icc u₁ u₂ → B u = 0) (w : ℕ → ℂ) :
    Summable fun n : ℕ ↦
      if n.Coprime q then (0 : ℂ) else (Λ n : ℂ) * w n * B ((n : ℝ) / X) := by
  refine summable_of_ne_finset_zero (s := Finset.Iic ⌊X * u₂⌋₊) fun n hn ↦ ?_
  split_ifs
  · rfl
  · rw [apply_div_eq_zero_of_lt_floor hX hsupp_Icc
      (by simpa only [Finset.mem_Iic, not_le] using hn), mul_zero]

private lemma isBigO_charSum_of_ne_one (hGRH : GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ_ne1 : χ ≠ 1)
    {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) (hcomp : HasCompactSupport B)
    (hsupp : tsupport B ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    (fun X : ℝ ↦ ∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / X))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) := by
  have ha0 : (Λ 0 : ℂ) = 0 := by simp
  obtain ⟨u₁, u₂, _, _, hsupp_Icc, _⟩ :=
    DirichletCharacter.exists_smooth_abel_summation (a := fun n : ℕ ↦ (Λ n : ℂ))
      ha0 hB hcomp hsupp
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hcond_gt1 : 1 < χ.conductor := by
    have hne1 : χ.conductor ≠ 1 := mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hχ_ne1
    exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨χ.conductor_ne_zero, hne1⟩
  have hprim_O : (fun X : ℝ ↦
      ∑' n : ℕ, (Λ n : ℂ) * χ.primitiveCharacter n * B ((n : ℝ) / X))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) :=
    (lem_ultraclean.mp hGRH).2 χ.conductor hcond_gt1 χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive B hB hcomp hsupp ε hε
  let err_χ : ℝ → ℂ := fun X ↦ ∑' n : ℕ,
    if n.Coprime q then 0 else (Λ n : ℂ) * (-χ.primitiveCharacter n) * B ((n : ℝ) / X)
  have herr_χ_O : err_χ =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) :=
    isBigO_noncoprime_smoothed_vonMangoldt (NeZero.ne q) (fun n ↦ -χ.primitiveCharacter n)
      (fun n ↦ by rw [norm_neg]; exact χ.primitiveCharacter.norm_le_one _) hB hcomp hsupp hε
  have heq_χ : ∀ᶠ X : ℝ in Filter.atTop,
      (∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / X)) =
        (∑' n : ℕ, (Λ n : ℂ) * χ.primitiveCharacter n * B ((n : ℝ) / X)) + err_χ X := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hS_p := summable_smoothed_vonMangoldt hX hsupp_Icc (fun n ↦ χ.primitiveCharacter n)
    have hS_err_χ := summable_noncoprime_smoothed_vonMangoldt q hX hsupp_Icc
      (fun n ↦ -χ.primitiveCharacter n)
    have hpt_χ : ∀ n : ℕ,
        (Λ n : ℂ) * χ n * B ((n : ℝ) / X) =
          (Λ n : ℂ) * χ.primitiveCharacter n * B ((n : ℝ) / X) +
            (if n.Coprime q then 0
             else (Λ n : ℂ) * (-χ.primitiveCharacter n) * B ((n : ℝ) / X)) := fun n ↦ by
      by_cases hncop : n.Coprime q
      · rw [ite_eq_left hncop, add_zero]
        have hpc := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hncop)
        simp only [Int.cast_natCast] at hpc
        rw [hpc]
      · have hnu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
        rw [ite_eq_right hncop, MulChar.map_nonunit _ hnu, mul_zero, zero_mul]
        ring
    dsimp only [err_χ]
    rw [← hS_p.tsum_add hS_err_χ]
    exact tsum_congr hpt_χ
  exact (hprim_O.add herr_χ_O).congr' (heq_χ.mono fun _ h ↦ h.symm)
    (Eventually.of_forall fun _ ↦ rfl)

/-- Under `GeneralizedRiemannHypothesis`, for any reduced rational `m / q` with `0 < m < q` and
`m.Coprime q`, any `B ∈ C_c^∞(ℝ_{> 0})`, and any `ε > 0`,
`∑' n, Λ(n) * exp(-2π i n m / q) * B(n / X) = (μ q / φ q) * (∫ u in Ioi 0, B u) * X`
up to `O(X ^ (1 / 2 + ε))` (standard Lean axioms companion with explicit
`GeneralizedRiemannHypothesis` binder). -/
theorem lem_green_of_grh (hGRH : GeneralizedRiemannHypothesis) {m q : ℕ}
    (hm0 : 0 < m) (hmq : m < q) (hcop : m.Coprime q)
    {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) (hcomp : HasCompactSupport B)
    (hsupp : tsupport B ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    (fun X : ℝ ↦
      (∑' n : ℕ, (Λ n : ℂ) *
          Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ((m : ℝ) / (q : ℝ)) : ℂ)) *
          B ((n : ℝ) / X)) -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
          (∫ u in Set.Ioi (0 : ℝ), B u) * (X : ℂ))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) := by
  classical
  have hq_ne : q ≠ 0 := by omega
  have : NeZero q := ⟨hq_ne⟩
  have ha0_vM : (Λ 0 : ℂ) = 0 := by simp
  obtain ⟨u₁, u₂, hu₁, hu₁₂, hsupp_Icc, _⟩ :=
    DirichletCharacter.exists_smooth_abel_summation (a := fun n : ℕ ↦ (Λ n : ℂ))
      ha0_vM hB hcomp hsupp
  let e : AddChar (ZMod q) ℂ := ZMod.stdAddChar.mulShift (-(m : ZMod q))
  let coeff : DirichletCharacter ℂ q → ℂ := fun χ ↦ (q.totient : ℂ)⁻¹ * gaussSum χ⁻¹ e
  have hcoeff_one : coeff (1 : DirichletCharacter ℂ q) =
      (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) := by
    have hm_unit : IsUnit (-(m : ZMod q)) :=
      ((ZMod.isUnit_iff_coprime m q).mpr hcop).neg
    dsimp only [coeff, e]
    rw [inv_one, ← ZMod.ramanujanSum_def, ZMod.ramanujanSum_of_isUnit hm_unit, div_eq_inv_mul]
  let wExp : ℕ → ℂ := fun n ↦
    Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ((m : ℝ) / (q : ℝ)) : ℂ))
  let f : ℝ → ℂ := fun X ↦ ∑' n : ℕ, (Λ n : ℂ) * wExp n * B ((n : ℝ) / X)
  let err₁ : ℝ → ℂ := fun X ↦ ∑' n : ℕ,
    if n.Coprime q then 0 else (Λ n : ℂ) * wExp n * B ((n : ℝ) / X)
  let err₂ : ℝ → ℂ := fun X ↦ ∑' n : ℕ,
    if n.Coprime q then 0 else (Λ n : ℂ) * (1 : ℂ) * B ((n : ℝ) / X)
  let blueTerm : ℝ → ℂ := fun X ↦
    (∑' n : ℕ, (Λ n : ℂ) * B ((n : ℝ) / X)) - (∫ u in Set.Ioi (0 : ℝ), B u) * (X : ℂ)
  let charSum : DirichletCharacter ℂ q → ℝ → ℂ := fun χ X ↦
    ∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / X)
  have hsplit_eq : ∀ {X : ℝ}, 0 < X →
      f X - ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
          (∫ u in Set.Ioi (0 : ℝ), B u) * (X : ℂ) =
        err₁ X - coeff 1 * err₂ X + coeff 1 * blueTerm X +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), coeff χ * charSum χ X := by
    intro X hX
    have hS_χ : ∀ χ : DirichletCharacter ℂ q,
        Summable fun n : ℕ ↦ coeff χ * ((Λ n : ℂ) * χ n * B ((n : ℝ) / X)) := fun χ ↦
      (summable_smoothed_vonMangoldt hX hsupp_Icc (fun n ↦ χ n)).mul_left (coeff χ)
    have hS_chi1 := summable_smoothed_vonMangoldt hX hsupp_Icc
      (fun n ↦ (1 : DirichletCharacter ℂ q) n)
    have hS_err1 := summable_noncoprime_smoothed_vonMangoldt q hX hsupp_Icc wExp
    have hS_err2 := summable_noncoprime_smoothed_vonMangoldt q hX hsupp_Icc (fun _ ↦ (1 : ℂ))
    have hpt1 : ∀ n : ℕ,
        (Λ n : ℂ) * wExp n * B ((n : ℝ) / X) =
          (if n.Coprime q then (0 : ℂ) else (Λ n : ℂ) * wExp n * B ((n : ℝ) / X)) +
          ∑ χ : DirichletCharacter ℂ q, coeff χ * ((Λ n : ℂ) * χ n * B ((n : ℝ) / X)) :=
      fun n ↦ by
        by_cases hncop : n.Coprime q
        · rw [ite_eq_left hncop, zero_add]
          dsimp only [wExp]
          rw [exp_neg_two_pi_mul_eq_sum_dirichletCharacter hncop]
          simp only [coeff, e, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          ring
        · rw [ite_eq_right hncop]
          have hnonunit : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
          have hzero_sum : ∑ χ : DirichletCharacter ℂ q,
              coeff χ * ((Λ n : ℂ) * χ n * B ((n : ℝ) / X)) = 0 :=
            Finset.sum_eq_zero fun χ _ ↦ by
              rw [MulChar.map_nonunit χ hnonunit, mul_zero, zero_mul, mul_zero]
          rw [hzero_sum, add_zero]
    have hf_eq : f X = err₁ X + ∑ χ : DirichletCharacter ℂ q, coeff χ * charSum χ X := by
      dsimp only [f, err₁, charSum]
      have hts := hS_err1.tsum_add (summable_sum (s := Finset.univ) fun χ _ ↦ hS_χ χ)
      rw [Summable.tsum_finsetSum (fun χ _ ↦ hS_χ χ)] at hts
      calc ∑' n : ℕ, (Λ n : ℂ) * wExp n * B ((n : ℝ) / X)
          = ∑' n : ℕ, ((if n.Coprime q then (0 : ℂ) else (Λ n : ℂ) * wExp n * B ((n : ℝ) / X)) +
              ∑ χ : DirichletCharacter ℂ q, coeff χ * ((Λ n : ℂ) * χ n * B ((n : ℝ) / X))) :=
            tsum_congr hpt1
        _ = (∑' n : ℕ, if n.Coprime q then (0 : ℂ) else _) +
              ∑ χ : DirichletCharacter ℂ q,
                ∑' n : ℕ, coeff χ * ((Λ n : ℂ) * χ n * B ((n : ℝ) / X)) := hts
        _ = err₁ X + ∑ χ : DirichletCharacter ℂ q, coeff χ * charSum χ X := by
            congr 1
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            rw [tsum_mul_left]
    have hchi1_eq : charSum 1 X = (∑' n : ℕ, (Λ n : ℂ) * B ((n : ℝ) / X)) - err₂ X := by
      dsimp only [charSum, err₂]
      have hpt2 : ∀ n : ℕ,
          (Λ n : ℂ) * B ((n : ℝ) / X) =
            (if n.Coprime q then (0 : ℂ) else (Λ n : ℂ) * (1 : ℂ) * B ((n : ℝ) / X)) +
              (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) n * B ((n : ℝ) / X) := fun n ↦ by
        by_cases hncop : n.Coprime q
        · have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hncop
          rw [ite_eq_left hncop, zero_add, MulChar.one_apply hu, mul_one]
        · have hnu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
          rw [ite_eq_right hncop, MulChar.map_nonunit _ hnu, mul_zero, zero_mul, add_zero, mul_one]
      have hts2 := hS_err2.tsum_add hS_chi1
      have hblue_sum : ∑' n : ℕ, (Λ n : ℂ) * B ((n : ℝ) / X) =
          err₂ X + ∑' n : ℕ, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) n * B ((n : ℝ) / X) := by
        calc ∑' n : ℕ, (Λ n : ℂ) * B ((n : ℝ) / X)
            = ∑' n : ℕ, ((if n.Coprime q then (0 : ℂ) else (Λ n : ℂ) * (1 : ℂ) * B ((n : ℝ) / X)) +
                (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) n * B ((n : ℝ) / X)) := tsum_congr hpt2
          _ = err₂ X + ∑' n : ℕ, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) n * B ((n : ℝ) / X) :=
              hts2
      rw [hblue_sum, add_sub_cancel_left]
    have hsum_split : ∑ χ : DirichletCharacter ℂ q, coeff χ * charSum χ X =
        coeff 1 * charSum 1 X +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), coeff χ * charSum χ X :=
      (Finset.add_sum_erase Finset.univ (fun χ ↦ coeff χ * charSum χ X) (Finset.mem_univ 1)).symm
    rw [hf_eq, hsum_split, hchi1_eq, ← hcoeff_one]
    dsimp only [blueTerm]
    ring
  have herr₁_O : err₁ =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) :=
    isBigO_noncoprime_smoothed_vonMangoldt hq_ne wExp
      (fun n ↦ by
        dsimp only [wExp]
        rw [show -2 * (Real.pi : ℂ) * I * ((n : ℝ) * ((m : ℝ) / (q : ℝ)) : ℂ) =
              ((-2 * Real.pi * ((n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℝ) : ℂ) * I by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
      hB hcomp hsupp hε
  have herr₂_O : (fun X ↦ coeff 1 * err₂ X) =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) :=
    (isBigO_noncoprime_smoothed_vonMangoldt hq_ne (fun _ ↦ (1 : ℂ))
      (fun _ ↦ by rw [norm_one]) hB hcomp hsupp hε).const_mul_left _
  have hblue_O : (fun X ↦ coeff 1 * blueTerm X) =O[Filter.atTop]
      (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) :=
    ((lem_blue_of_rh hGRH.riemannHypothesis hB hcomp hsupp).trans
      (rpow_half_mul_log_sq_isBigO hε)).const_mul_left _
  have hchar_O : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      (fun X ↦ coeff χ * charSum χ X) =O[Filter.atTop]
        (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) := fun χ hχ_mem ↦
    (isBigO_charSum_of_ne_one hGRH (Finset.mem_erase.mp hχ_mem).1
      hB hcomp hsupp hε).const_mul_left _
  have hrest_O :
      (fun X : ℝ ↦
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), coeff χ * charSum χ X)
        =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) :=
    Asymptotics.IsBigO.fun_sum hchar_O
  have hcomb := ((herr₁_O.sub herr₂_O).add hblue_O).add hrest_O
  refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  exact (hsplit_eq hX).symm

/-- Unconditionalized headline form of `Papers.arxiv_2303_09510.lem_green_of_grh` (Lemma 2.4,
`"Assume GRH."`), discharging the `GeneralizedRiemannHypothesis` assumption via the registered
Dirichlet `GRH` pillar `PaperLib.DirichletCharacter.generalizedRiemannHypothesis`. -/
theorem lem_green {m q : ℕ}
    (hm0 : 0 < m) (hmq : m < q) (hcop : m.Coprime q)
    {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) (hcomp : HasCompactSupport B)
    (hsupp : tsupport B ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    (fun X : ℝ ↦
      (∑' n : ℕ, (Λ n : ℂ) *
          Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ((m : ℝ) / (q : ℝ)) : ℂ)) *
          B ((n : ℝ) / X)) -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
          (∫ u in Set.Ioi (0 : ℝ), B u) * (X : ℂ))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) :=
  lem_green_of_grh PaperLib.DirichletCharacter.generalizedRiemannHypothesis
    hm0 hmq hcop hB hcomp hsupp hε

/-! ### 5. Character Fourier identity (Section 4, eq. (4.4)) -/

/-- Exact character Fourier identity for a primitive Dirichlet character `χ` modulo `q`:
`χ n = (gaussSum χ ZMod.stdAddChar / q) * ∑ m : ZMod q, χ⁻¹ m * exp (-2π i n m.val / q)`
for every `n : ℤ`. -/
theorem dirichletCharacter_apply_eq_sum_gaussSum {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (n : ℤ) :
    χ n = (gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
      ∑ m : ZMod q, χ⁻¹ m *
        Complex.exp (-2 * Real.pi * I * ((n : ℝ) * (m.val : ℝ) / (q : ℝ) : ℂ)) := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hexp_eq : ∀ m : ZMod q,
      Complex.exp (-2 * Real.pi * I * ((n : ℝ) * (m.val : ℝ) / (q : ℝ) : ℂ)) =
        (ZMod.stdAddChar.mulShift (-(n : ZMod q))) m := fun m ↦ by
    rw [AddChar.mulShift_apply,
      show -(n : ZMod q) * m = ((-(n * (m.val : ℤ)) : ℤ) : ZMod q) by
        push_cast; rw [ZMod.natCast_zmod_val]; ring,
      ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  simp_rw [hexp_eq]
  change χ n = (gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
    gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (-(n : ZMod q)))
  rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (-(n : ZMod q)), inv_inv,
    ← neg_one_mul (n : ZMod q), map_mul]
  have hprod := DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive
    hχ (ZMod.isPrimitive_stdAddChar q)
  rw [ZMod.card q] at hprod
  calc χ n = (χ (-1) * χ (-1)) * χ n := by rw [MulChar.apply_neg_one_mul_self, one_mul]
    _ = ((χ (-1) * (q : ℂ)) / (q : ℂ)) * (χ (-1) * χ n) := by field_simp
    _ = ((gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar) / (q : ℂ)) *
          (χ (-1) * χ n) := by rw [hprod]
    _ = (gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
          ((χ (-1) * χ n) * gaussSum χ⁻¹ ZMod.stdAddChar) := by ring

/-- Refutation under standard Lean axioms of the literal printed Gauss-sum Fourier identity with the
spurious `χ (-1)` factor: evaluating at the primitive odd quadratic character modulo `3` and `n = 1`
yields `1 = -1`. -/
theorem eq_chi_basic_literal_false :
    ¬ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ n : ℤ,
        χ n = (χ (-1) * gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
          ∑ m : ZMod q, χ⁻¹ m *
            Complex.exp (-2 * Real.pi * I * ((n : ℝ) * (m.val : ℝ) / (q : ℝ) : ℂ)) := by
  intro hlit
  obtain ⟨χ, hχ_prim, _, hχ_odd⟩ := DirichletCharacter.exists_isPrimitive_odd_isQuadratic_mod_three
  have h1 := hlit 3 χ hχ_prim 1
  have htrue := dirichletCharacter_apply_eq_sum_gaussSum hχ_prim 1
  rw [mul_div_assoc, mul_assoc (χ (-1)), ← htrue] at h1
  have hodd : χ (-1) = -1 := hχ_odd
  rw [Int.cast_one, map_one, hodd] at h1
  norm_num at h1

end Papers.arxiv_2303_09510
