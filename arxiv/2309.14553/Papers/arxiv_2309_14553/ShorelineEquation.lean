module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Oleksandr
   Bobrovnikov, Noah Palmer, Ekaterina Pniushkova, Daniel Abramowicz, "Inverse non-linear
   problem of the long wave run-up on coast", arXiv:2309.14553 (v1),
   https://arxiv.org/abs/2309.14553. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_14553.IntegralOperators
public import Papers.arxiv_2309_14553.ShallowWater

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# The Shoreline Equation for Power-Shaped Bays

Formalization of Section 4 (*"The Shoreline Equation"*) of Rybkin, Pelinovsky, Bobrovnikov,
Palmer, Pniushkova, and Abramowicz (`arXiv:2309.14553v1`), deriving the direct and inverse integral
relations between the initial water displacement energy `ψ₀(σ) = ψ(0, σ)` and the shoreline energy
`ψ(τ, 0)` in a power-shaped bay of cross-section `|y|^m`.

## Main declarations

* `Papers.arxiv_2309_14553.bayFreqScale`: the frequency scale `q = 2 π √((m + 1) / m)`, with
  `bayFreqScale_two : bayFreqScale 2 = Real.pi * Real.sqrt 6` and
  `tendsto_bayFreqScale_atTop : Tendsto bayFreqScale atTop (𝓝 (2 * Real.pi))`.
* `Papers.arxiv_2309_14553.hodographHankelSol`,
  `Papers.arxiv_2309_14553.hodographHankelSol_solves_pde`: the Bessel–Hankel integral solution
  `ψ(τ, σ)` (`Eq. (4.1)`) and verification that it satisfies the linearized second-order
  Carrier–Greenspan PDE (`Eq. (3.3)`) with zero initial velocity `∂_τ ψ(0, σ) = 0`.
* `Papers.arxiv_2309_14553.shorelineEnergyLimit`,
  `Papers.arxiv_2309_14553.tendsto_hodographHankelSol_zero`: the shoreline limit
  `ψ(τ, 0) = lim_{σ → 0⁺} ψ(τ, σ)` (`Eq. (4.2)`).
* `Papers.arxiv_2309_14553.shorelineEnergyLimit_eq_fourierCosine_modifiedHankel`: the direct
  transform representation (`Eqs. (4.6)–(4.8)`) expressing `ψ(τ, 0)` as a composition of the
  modified Hankel transform `𝓗̂_{1/m}` and the Fourier cosine transform `ℱ_c`.
* `Papers.arxiv_2309_14553.inverse_hankel_from_shoreline`,
  `Papers.arxiv_2309_14553.the_shoreline_equation`,
  `Papers.arxiv_2309_14553.the_shoreline_equation_sq`: inversion via Fourier cosine and Hankel
  involutivity and Poisson's integral representation, yielding **The Shoreline Equation**
  (`Eqs. (4.11)` and `(4.14)`).
* `Papers.arxiv_2309_14553.shoreline_eq_inverse_abel_of_two_lt`: the explicit inverse Abel
  representation for `m > 2` (`Eq. (4.16)`).
* `Papers.arxiv_2309_14553.shorelinePrefactor`,
  `Papers.arxiv_2309_14553.tendsto_shorelinePrefactor_atTop`,
  `Papers.arxiv_2309_14553.shoreline_equation_plane_beach`,
  `Papers.arxiv_2309_14553.shoreline_equation_parabolic_bay`: particular reductions to the
  infinite plane beach (`m = ∞`, `Eq. (4.17)`) and parabolic bay (`m = 2`, `Eq. (4.18)`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory Set Filter
open scoped Topology Real

public section

namespace Papers.arxiv_2309_14553

/-! ### 1. Frequency Scale Parameter `q = 2 π √((m + 1) / m)` -/

/-- The frequency scaling parameter `q = 2 π √((m + 1) / m)` relating delayed time `τ` and the
Fourier cosine transform variable `ξ = τ / q` (`arXiv:2309.14553v1`, Section 4). -/
@[expose] noncomputable def bayFreqScale (m : ℝ) : ℝ :=
  2 * Real.pi * Real.sqrt ((m + 1) / m)

/-- Function-level unfolding of `bayFreqScale`. -/
theorem bayFreqScale_def :
    bayFreqScale = fun m ↦ 2 * Real.pi * Real.sqrt ((m + 1) / m) :=
  rfl

/-- Pointwise evaluation of `bayFreqScale`. -/
@[simp, grind =]
theorem bayFreqScale_apply (m : ℝ) :
    bayFreqScale m = 2 * Real.pi * Real.sqrt ((m + 1) / m) :=
  rfl

/-- For `m > 0`, the frequency scaling parameter `bayFreqScale m` is strictly positive. -/
theorem bayFreqScale_pos {m : ℝ} (hm : 0 < m) : 0 < bayFreqScale m := by
  rw [bayFreqScale_apply]
  positivity

/-- For `m > 0`, `bayFreqScale m` is nonzero. -/
theorem bayFreqScale_ne_zero {m : ℝ} (hm : 0 < m) : bayFreqScale m ≠ 0 :=
  (bayFreqScale_pos hm).ne'

/-- For a parabolic bay (`m = 2`), `bayFreqScale 2 = π √6`. -/
theorem bayFreqScale_two : bayFreqScale 2 = Real.pi * Real.sqrt 6 := by
  rw [bayFreqScale_apply]
  have harg : ((2 : ℝ) + 1) / 2 = 6 / 4 := by norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [harg, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 6), hsqrt4]
  ring

/-- In the plane beach limit `m → ∞`, `bayFreqScale m` converges to `2 π`. -/
theorem tendsto_bayFreqScale_atTop : Tendsto bayFreqScale atTop (𝓝 (2 * Real.pi)) := by
  have hratio : Tendsto (fun m : ℝ ↦ (m + 1) / m) atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℝ ↦ 1 + m⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_zero
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have hm0 : m ≠ 0 := hm.ne'
    field_simp
  have hsqrt : Tendsto (fun m : ℝ ↦ Real.sqrt ((m + 1) / m)) atTop (𝓝 (Real.sqrt 1)) :=
    (Real.continuous_sqrt.tendsto 1).comp hratio
  rw [Real.sqrt_one] at hsqrt
  simpa [bayFreqScale_def] using hsqrt.const_mul (2 * Real.pi)

/-- Frequency conversion identity `2 π (τ / bayFreqScale m) = √(m / (m + 1)) τ` for `m > 0`. -/
theorem two_mul_pi_mul_div_bayFreqScale {m : ℝ} (hm : 0 < m) (τ : ℝ) :
    2 * Real.pi * (τ / bayFreqScale m) = Real.sqrt (m / (m + 1)) * τ := by
  have hm1 : 0 < m + 1 := by linarith
  have hq : bayFreqScale m ≠ 0 := bayFreqScale_ne_zero hm
  have hinv : (Real.sqrt ((m + 1) / m))⁻¹ = Real.sqrt (m / (m + 1)) := by
    rw [← Real.sqrt_inv, inv_div]
  calc 2 * Real.pi * (τ / bayFreqScale m)
      = (2 * Real.pi / bayFreqScale m) * τ := by ring
    _ = (Real.sqrt ((m + 1) / m))⁻¹ * τ := by
        rw [bayFreqScale_apply]
        have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
        have hs : Real.sqrt ((m + 1) / m) ≠ 0 := by positivity
        field_simp
    _ = Real.sqrt (m / (m + 1)) * τ := by rw [hinv]

/-! ### 2. Hodograph Bessel–Hankel Solution and PDE Verification -/

/-- The analytical Bessel–Hankel solution `ψ(τ, σ)` to the linearized Carrier–Greenspan initial
value problem with initial displacement energy `ψ₀` and zero initial velocity
(`arXiv:2309.14553v1`, Eq. `(4.1)`). -/
@[expose] noncomputable def hodographHankelSol (m : ℝ) (ψ₀ : ℝ → ℝ) (τ σ : ℝ) : ℝ :=
  σ ^ (-(1 / (2 * m))) *
    ∫ k in Set.Ioi (0 : ℝ),
      2 * k *
        (∫ s in Set.Ioi (0 : ℝ),
          ψ₀ s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s)) *
        Real.cos (Real.sqrt (m / (m + 1)) * k * τ) *
        Real.besselJ (1 / m) (2 * k * Real.sqrt σ)

/-- Function-level unfolding of `hodographHankelSol`. -/
theorem hodographHankelSol_def (m : ℝ) (ψ₀ : ℝ → ℝ) :
    hodographHankelSol m ψ₀ = fun τ σ ↦
      σ ^ (-(1 / (2 * m))) *
        ∫ k in Set.Ioi (0 : ℝ),
          2 * k *
            (∫ s in Set.Ioi (0 : ℝ),
              ψ₀ s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s)) *
            Real.cos (Real.sqrt (m / (m + 1)) * k * τ) *
            Real.besselJ (1 / m) (2 * k * Real.sqrt σ) :=
  rfl

/-- Pointwise evaluation of `hodographHankelSol`. -/
@[simp] theorem hodographHankelSol_apply (m : ℝ) (ψ₀ : ℝ → ℝ) (τ σ : ℝ) :
    hodographHankelSol m ψ₀ τ σ =
      σ ^ (-(1 / (2 * m))) *
        ∫ k in Set.Ioi (0 : ℝ),
          2 * k *
            (∫ s in Set.Ioi (0 : ℝ),
              ψ₀ s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s)) *
            Real.cos (Real.sqrt (m / (m + 1)) * k * τ) *
            Real.besselJ (1 / m) (2 * k * Real.sqrt σ) :=
  rfl

private lemma hasDerivAt_besselMode {ν k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) :
    HasDerivAt (fun σ' : ℝ ↦ σ' ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt σ'))
      (-k * σ ^ (-((ν + 1) / 2)) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ)) σ := by
  have hz_pos : 0 < 2 * k * Real.sqrt σ := by positivity
  have hz_deriv : HasDerivAt (fun σ' : ℝ ↦ 2 * k * Real.sqrt σ') (k / Real.sqrt σ) σ := by
    have hs := (Real.hasDerivAt_sqrt hσ.ne').const_mul (2 * k)
    refine hs.congr_deriv ?_
    field_simp
  have hb := (Real.hasDerivAt_rpow_neg_mul_besselJ ν hz_pos).comp σ hz_deriv
  have hrpow_eq : ∀ {σ' : ℝ}, 0 < σ' →
      (2 * k * Real.sqrt σ' / 2) ^ (-ν) = k ^ (-ν) * σ' ^ (-(ν / 2)) := by
    intro σ' hσ'
    have hhalf : 2 * k * Real.sqrt σ' / 2 = k * σ' ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      ring
    rw [hhalf, Real.mul_rpow (x := k) (y := σ' ^ ((1 : ℝ) / 2)) hk.le
      (Real.rpow_nonneg hσ'.le ((1 : ℝ) / 2)), ← Real.rpow_mul hσ'.le]
    congr 2
    ring
  have hev : (fun σ' : ℝ ↦ σ' ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt σ')) =ᶠ[𝓝 σ]
      fun σ' : ℝ ↦ k ^ ν *
        (((fun y ↦ (y / 2) ^ (-ν) * Real.besselJ ν y) ∘ fun σ' ↦ 2 * k * Real.sqrt σ') σ') := by
    filter_upwards [eventually_gt_nhds hσ] with σ' hσ'
    dsimp only [Function.comp_apply]
    rw [hrpow_eq hσ', ← mul_assoc, ← mul_assoc, ← Real.rpow_add hk,
      add_neg_cancel, Real.rpow_zero, one_mul]
  refine ((hb.const_mul (k ^ ν)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hrpow_eq hσ]
  have hk_cancel : k ^ ν * k ^ (-ν) = 1 := by
    rw [← Real.rpow_add hk, add_neg_cancel, Real.rpow_zero]
  have hσ_pow : σ ^ (-(ν / 2)) * (Real.sqrt σ)⁻¹ = σ ^ (-((ν + 1) / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hσ.le, ← Real.rpow_add hσ]
    congr 1; ring
  have hrew : k ^ ν * (-(k ^ (-ν) * σ ^ (-(ν / 2))) *
      Real.besselJ (ν + 1) (2 * k * Real.sqrt σ) * (k / Real.sqrt σ)) =
    -k * ((k ^ ν * k ^ (-ν)) * (σ ^ (-(ν / 2)) * (Real.sqrt σ)⁻¹)) *
      Real.besselJ (ν + 1) (2 * k * Real.sqrt σ) := by
    rw [div_eq_mul_inv]; ring
  rw [hrew, hk_cancel, one_mul, hσ_pow]

private lemma hasDerivAt_besselMode_deriv {ν k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) :
    HasDerivAt
      (fun σ' : ℝ ↦ -k * σ' ^ (-((ν + 1) / 2)) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ'))
      (k ^ 2 * σ ^ (-((ν + 2) / 2)) * Real.besselJ (ν + 2) (2 * k * Real.sqrt σ)) σ := by
  have hd := (hasDerivAt_besselMode (ν := ν + 1) hk hσ).const_mul (-k)
  have hev :
      (fun σ' : ℝ ↦ -k * σ' ^ (-((ν + 1) / 2)) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ')) =
      fun σ' : ℝ ↦
        (-k) * (σ' ^ (-((ν + 1) / 2)) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ')) := by
    ext σ'; ring
  rw [hev]
  refine hd.congr_deriv ?_
  have h1 : ν + 1 + 1 = ν + 2 := by ring
  rw [h1]
  ring

private lemma besselMode_pde_identity {m k σ : ℝ} (hm : 0 < m) (hk : 0 < k) (hσ : 0 < σ) :
    let ν : ℝ := 1 / m
    bayCoeff m * σ * (k ^ 2 * σ ^ (-((ν + 2) / 2)) * Real.besselJ (ν + 2) (2 * k * Real.sqrt σ)) +
        (-k * σ ^ (-((ν + 1) / 2)) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ)) =
      -(bayCoeff m * k ^ 2) * (σ ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt σ)) := by
  dsimp only
  set ν : ℝ := 1 / m
  have hm0 : m ≠ 0 := hm.ne'
  have hm1 : m + 1 ≠ 0 := by linarith
  have hν1 : ν + 1 ≠ 0 := by dsimp [ν]; positivity
  have hcoeff : bayCoeff m = (ν + 1)⁻¹ := by
    rw [bayCoeff_apply]; dsimp [ν]; field_simp; ring
  have hrec := Real.two_mul_self_mul_besselJ (ν + 1) (2 * k * Real.sqrt σ)
  rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at hrec
  have hσ_pow1 : σ * σ ^ (-((ν + 2) / 2)) = σ ^ (-(ν / 2)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one σ]
    rw [← Real.rpow_add hσ]
    congr 1; ring
  have hσ_pow2 : σ ^ (-((ν + 1) / 2)) = σ ^ (-(ν / 2)) * (Real.sqrt σ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hσ.le, ← Real.rpow_add hσ]
    congr 1; ring
  have hs_ne : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  have hk_ne : k ≠ 0 := hk.ne'
  have hJ : (ν + 1)⁻¹ * Real.besselJ (ν + 2) (2 * k * Real.sqrt σ) -
      (k * Real.sqrt σ)⁻¹ * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ) =
      -(ν + 1)⁻¹ * Real.besselJ ν (2 * k * Real.sqrt σ) := by
    field_simp [hν1, hk_ne, hs_ne]
    linarith
  rw [hcoeff]
  calc (ν + 1)⁻¹ * σ * (k ^ 2 * σ ^ (-((ν + 2) / 2)) * Real.besselJ (ν + 2) (2 * k * Real.sqrt σ)) +
        -k * σ ^ (-((ν + 1) / 2)) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ)
      = (ν + 1)⁻¹ * (σ * σ ^ (-((ν + 2) / 2))) *
          (k ^ 2 * Real.besselJ (ν + 2) (2 * k * Real.sqrt σ)) +
        -k * σ ^ (-((ν + 1) / 2)) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ) := by ring
    _ = (ν + 1)⁻¹ * σ ^ (-(ν / 2)) * (k ^ 2 * Real.besselJ (ν + 2) (2 * k * Real.sqrt σ)) +
        -k * (σ ^ (-(ν / 2)) * (Real.sqrt σ)⁻¹) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ) := by
          rw [hσ_pow1, hσ_pow2]
    _ = k ^ 2 * σ ^ (-(ν / 2)) *
          ((ν + 1)⁻¹ * Real.besselJ (ν + 2) (2 * k * Real.sqrt σ) -
            (k * Real.sqrt σ)⁻¹ * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ)) := by
        field_simp [hk_ne, hs_ne]
        ring
    _ = k ^ 2 * σ ^ (-(ν / 2)) * (-(ν + 1)⁻¹ * Real.besselJ ν (2 * k * Real.sqrt σ)) := by
        rw [hJ]
    _ = -((ν + 1)⁻¹ * k ^ 2) * (σ ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt σ)) := by
        ring

private lemma abs_besselMode_le {ν k σ : ℝ} (hν : -1 / 2 < ν) (hk : 0 < k) (hσ : 0 < σ) :
    |σ ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt σ)| ≤
      k ^ ν / Real.Gamma (ν + 1) := by
  have hz : 0 < 2 * k * Real.sqrt σ := by positivity
  have hJ := Real.abs_besselJ_le_div_Gamma hν hz
  have hhalf : 2 * k * Real.sqrt σ / 2 = k * Real.sqrt σ := by ring
  rw [hhalf, Real.mul_rpow hk.le (Real.sqrt_nonneg σ)] at hJ
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hσ _)]
  have hσ_cancel : σ ^ (-(ν / 2)) * (Real.sqrt σ) ^ ν = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hσ.le, ← Real.rpow_add hσ]
    have hexp : -(ν / 2) + (1 : ℝ) / 2 * ν = 0 := by ring
    rw [hexp, Real.rpow_zero]
  calc σ ^ (-(ν / 2)) * |Real.besselJ ν (2 * k * Real.sqrt σ)|
      ≤ σ ^ (-(ν / 2)) * (k ^ ν * (Real.sqrt σ) ^ ν / Real.Gamma (ν + 1)) := by gcongr
    _ = (σ ^ (-(ν / 2)) * (Real.sqrt σ) ^ ν) * (k ^ ν / Real.Gamma (ν + 1)) := by ring
    _ = k ^ ν / Real.Gamma (ν + 1) := by rw [hσ_cancel, one_mul]

private lemma abs_besselMode_deriv_le {ν k σ : ℝ} (hν : -1 / 2 < ν) (hk : 0 < k) (hσ : 0 < σ) :
    |-k * σ ^ (-((ν + 1) / 2)) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ)| ≤
      k ^ (ν + 2) / Real.Gamma (ν + 2) := by
  have h := abs_besselMode_le (ν := ν + 1) (by linarith) hk hσ
  have hpow : k * k ^ (ν + 1) = k ^ (ν + 2) := by
    conv_lhs => arg 1; rw [← Real.rpow_one k]
    rw [← Real.rpow_add hk]; congr 1; ring
  rw [show ν + 1 + 1 = ν + 2 by ring] at h
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos hk, mul_assoc k]
  calc k * (|σ ^ (-((ν + 1) / 2))| * |Real.besselJ (ν + 1) (2 * k * Real.sqrt σ)|)
      = k * |σ ^ (-((ν + 1) / 2)) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ)| := by
        rw [abs_mul]
    _ ≤ k * (k ^ (ν + 1) / Real.Gamma (ν + 2)) := by gcongr
    _ = k ^ (ν + 2) / Real.Gamma (ν + 2) := by rw [← mul_div_assoc, hpow]

private lemma abs_besselMode_deriv2_le {ν k σ : ℝ} (hν : -1 / 2 < ν) (hk : 0 < k) (hσ : 0 < σ) :
    |k ^ 2 * σ ^ (-((ν + 2) / 2)) * Real.besselJ (ν + 2) (2 * k * Real.sqrt σ)| ≤
      k ^ (ν + 4) / Real.Gamma (ν + 3) := by
  have h := abs_besselMode_le (ν := ν + 2) (by linarith) hk hσ
  have hpow : k ^ 2 * k ^ (ν + 2) = k ^ (ν + 4) := by
    rw [← Real.rpow_natCast k 2, ← Real.rpow_add hk]; congr 1; push_cast; ring
  rw [show ν + 2 + 1 = ν + 3 by ring] at h
  rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hk), mul_assoc (k ^ 2)]
  calc k ^ 2 * (|σ ^ (-((ν + 2) / 2))| * |Real.besselJ (ν + 2) (2 * k * Real.sqrt σ)|)
      = k ^ 2 * |σ ^ (-((ν + 2) / 2)) * Real.besselJ (ν + 2) (2 * k * Real.sqrt σ)| := by
        rw [abs_mul]
    _ ≤ k ^ 2 * (k ^ (ν + 2) / Real.Gamma (ν + 3)) := by gcongr
    _ = k ^ (ν + 4) / Real.Gamma (ν + 3) := by rw [← mul_div_assoc, hpow]

private lemma rpow_le_one_add_rpow {k p q : ℝ} (hk : 0 < k) (hp : 0 ≤ p) (hpq : p ≤ q) :
    k ^ p ≤ 1 + k ^ q := by
  rcases le_total k 1 with hk1 | hk1
  · have h1 : k ^ p ≤ 1 := Real.rpow_le_one hk.le hk1 hp
    linarith [Real.rpow_nonneg hk.le q]
  · have h2 : k ^ p ≤ k ^ q := Real.rpow_le_rpow_of_exponent_le hk1 hpq
    linarith

private lemma aestronglyMeasurable_of_integrableOn_mul_one_add_rpow {A : ℝ → ℝ} {q : ℝ}
    (hA : IntegrableOn (fun k ↦ A k * (1 + k ^ q)) (Set.Ioi 0)) :
    AEStronglyMeasurable A (volume.restrict (Set.Ioi 0)) := by
  have hinv : Measurable fun k : ℝ ↦ (1 + k ^ q)⁻¹ :=
    (measurable_const.add (measurable_id.pow_const q)).inv
  refine (hA.aestronglyMeasurable.mul hinv.aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk0 : 0 < k := mem_Ioi.mp hk
  have hne : 1 + k ^ q ≠ 0 := by positivity
  dsimp only [Pi.mul_apply]
  rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- The Bessel–Hankel solution `hodographHankelSol m ψ₀` (`Eq. (4.1)`) satisfies the linearized
second-order Carrier–Greenspan PDE `∂_τ² ψ = (m / (m + 1)) σ ∂_σ² ψ + ∂_σ ψ` (`Eq. (3.3)`) for
all `τ ∈ ℝ` and `σ > 0`, as well as the zero initial velocity condition `∂_τ ψ(0, σ) = 0`. -/
theorem hodographHankelSol_solves_pde {m : ℝ} (hm : 0 < m) {ψ₀ : ℝ → ℝ}
    (hdecay : IntegrableOn
      (fun k ↦
        (∫ s in Set.Ioi (0 : ℝ),
          ψ₀ s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s)) *
        (1 + k ^ (1 / m + 5)))
      (Set.Ioi 0))
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    partialTau (partialTau (hodographHankelSol m ψ₀)) τ σ =
      bayCoeff m * σ * partialSigma (partialSigma (hodographHankelSol m ψ₀)) τ σ +
        partialSigma (hodographHankelSol m ψ₀) τ σ ∧
    partialTau (hodographHankelSol m ψ₀) 0 σ = 0 := by
  set ν : ℝ := 1 / m
  have hν_pos : 0 < ν := by dsimp [ν]; positivity
  have hν_gt : -1 / 2 < ν := by linarith
  set ω : ℝ := Real.sqrt (m / (m + 1))
  have hω_nn : 0 ≤ ω := Real.sqrt_nonneg _
  have hω_sq : ω ^ 2 = bayCoeff m := by
    rw [bayCoeff_apply]; dsimp [ω]; exact Real.sq_sqrt (by positivity)
  let A : ℝ → ℝ := fun k ↦
    ∫ s in Set.Ioi (0 : ℝ), ψ₀ s * s ^ (1 / (2 * m)) * Real.besselJ ν (2 * k * Real.sqrt s)
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Set.Ioi 0)) :=
    aestronglyMeasurable_of_integrableOn_mul_one_add_rpow hdecay
  have hA_norm : IntegrableOn (fun k ↦ |A k| * (1 + k ^ (ν + 5))) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun hdecay.norm (fun k hk ↦ ?_) measurableSet_Ioi
    have hk0 : 0 < k := mem_Ioi.mp hk
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 + k ^ (ν + 5))]
  let φ₀ : ℝ → ℝ → ℝ := fun s' k ↦ s' ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt s')
  let φ₁ : ℝ → ℝ → ℝ := fun s' k ↦
    -k * s' ^ (-((ν + 1) / 2)) * Real.besselJ (ν + 1) (2 * k * Real.sqrt s')
  let φ₂ : ℝ → ℝ → ℝ := fun s' k ↦
    k ^ 2 * s' ^ (-((ν + 2) / 2)) * Real.besselJ (ν + 2) (2 * k * Real.sqrt s')
  have hhod_eq (τ' σ' : ℝ) :
      hodographHankelSol m ψ₀ τ' σ' =
        ∫ k in Set.Ioi (0 : ℝ), 2 * k * A k * Real.cos (ω * k * τ') * φ₀ σ' k := by
    rw [hodographHankelSol_apply, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    have hexp : -(1 / (2 * m)) = -(1 / m / 2) := by ring
    dsimp [A, φ₀, ν, ω]; rw [hexp]; ring
  set C₀ : ℝ := 2 / Real.Gamma (ν + 1)
  set Cτ₁ : ℝ := 2 * ω / Real.Gamma (ν + 1)
  set Cτ₂ : ℝ := 2 * ω ^ 2 / Real.Gamma (ν + 1)
  set Cσ₁ : ℝ := 2 / Real.Gamma (ν + 2)
  set Cσ₂ : ℝ := 2 / Real.Gamma (ν + 3)
  have hC₀_nn : 0 ≤ C₀ := div_nonneg zero_le_two (Real.Gamma_pos_of_pos (by linarith)).le
  have hCτ₁_nn : 0 ≤ Cτ₁ := div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le
  have hCτ₂_nn : 0 ≤ Cτ₂ := div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le
  have hCσ₁_nn : 0 ≤ Cσ₁ := div_nonneg zero_le_two (Real.Gamma_pos_of_pos (by linarith)).le
  have hCσ₂_nn : 0 ≤ Cσ₂ := div_nonneg zero_le_two (Real.Gamma_pos_of_pos (by linarith)).le
  have hφ₀_meas (σ' : ℝ) (hσ' : 0 < σ') :
      AEStronglyMeasurable (φ₀ σ') (volume.restrict (Set.Ioi 0)) := by
    have hc : ContinuousOn (φ₀ σ') (Set.Ioi 0) := fun k hk ↦ by
      have hz : 0 < 2 * k * Real.sqrt σ' := mul_pos (mul_pos two_pos (mem_Ioi.mp hk))
        (Real.sqrt_pos.mpr hσ')
      have harg : ContinuousAt (fun t : ℝ ↦ 2 * t * Real.sqrt σ') k := by fun_prop
      have hb := ContinuousAt.comp (g := Real.besselJ ν) (f := fun t : ℝ ↦ 2 * t * Real.sqrt σ')
        (Real.hasDerivAt_besselJ ν hz).continuousAt harg
      exact (continuousAt_const.mul hb).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hφ₁_meas (σ' : ℝ) (hσ' : 0 < σ') :
      AEStronglyMeasurable (φ₁ σ') (volume.restrict (Set.Ioi 0)) := by
    have hc : ContinuousOn (φ₁ σ') (Set.Ioi 0) := fun k hk ↦ by
      have hz : 0 < 2 * k * Real.sqrt σ' := mul_pos (mul_pos two_pos (mem_Ioi.mp hk))
        (Real.sqrt_pos.mpr hσ')
      have harg : ContinuousAt (fun t : ℝ ↦ 2 * t * Real.sqrt σ') k := by fun_prop
      have hb := ContinuousAt.comp (g := Real.besselJ (ν + 1))
        (f := fun t : ℝ ↦ 2 * t * Real.sqrt σ')
        (Real.hasDerivAt_besselJ (ν + 1) hz).continuousAt harg
      exact (((continuousAt_id.neg).mul continuousAt_const).mul hb).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hφ₂_meas (σ' : ℝ) (hσ' : 0 < σ') :
      AEStronglyMeasurable (φ₂ σ') (volume.restrict (Set.Ioi 0)) := by
    have hc : ContinuousOn (φ₂ σ') (Set.Ioi 0) := fun k hk ↦ by
      have hz : 0 < 2 * k * Real.sqrt σ' := mul_pos (mul_pos two_pos (mem_Ioi.mp hk))
        (Real.sqrt_pos.mpr hσ')
      have harg : ContinuousAt (fun t : ℝ ↦ 2 * t * Real.sqrt σ') k := by fun_prop
      have hb := ContinuousAt.comp (g := Real.besselJ (ν + 2))
        (f := fun t : ℝ ↦ 2 * t * Real.sqrt σ')
        (Real.hasDerivAt_besselJ (ν + 2) hz).continuousAt harg
      exact (((continuousAt_id.pow 2).mul continuousAt_const).mul hb).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioi
  -- First τ-derivative at arbitrary τ'
  have hd_τ (τ' : ℝ) :
      HasDerivAt (fun t ↦ hodographHankelSol m ψ₀ t σ)
        (∫ k in Set.Ioi (0 : ℝ), 2 * k * A k * (-(ω * k) * Real.sin (ω * k * τ')) * φ₀ σ k) τ' := by
    have hfun : (fun t ↦ hodographHankelSol m ψ₀ t σ) =
        fun t ↦ ∫ k in Set.Ioi (0 : ℝ), 2 * k * A k * Real.cos (ω * k * t) * φ₀ σ k :=
      funext fun t ↦ hhod_eq t σ
    rw [hfun]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t k ↦
        2 * k * A k * Real.cos (ω * k * t) * φ₀ σ k)
      (F' := fun t k ↦ 2 * k * A k * (-(ω * k) * Real.sin (ω * k * t)) * φ₀ σ k)
      (bound := fun k ↦ Cτ₁ * (|A k| * (1 + k ^ (ν + 5))))
      (s := univ) univ_mem ?_ ?_ ?_ ?_ (hA_norm.const_mul Cτ₁) ?_).2
    · refine Eventually.of_forall fun t ↦ ?_
      exact (((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
        (by fun_prop : Continuous fun k : ℝ ↦ Real.cos (ω * k * t)).aestronglyMeasurable).mul
        (hφ₀_meas σ hσ)
    · refine (hA_norm.const_mul C₀).mono'
        ((((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
          (by fun_prop : Continuous fun k : ℝ ↦ Real.cos (ω * k * τ')).aestronglyMeasurable).mul
          (hφ₀_meas σ hσ)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := mem_Ioi.mp hk
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos two_pos hk0)]
      have hcos := Real.abs_cos_le_one (ω * k * τ')
      have hφ := abs_besselMode_le hν_gt hk0 hσ
      have hkpow : k * k ^ ν = k ^ (ν + 1) := by
        conv_lhs => arg 1; rw [← Real.rpow_one k]
        rw [← Real.rpow_add hk0]; congr 1; ring
      have hkle := rpow_le_one_add_rpow hk0 (by linarith) (by linarith : ν + 1 ≤ ν + 5)
      calc 2 * k * |A k| * |Real.cos (ω * k * τ')| * |φ₀ σ k|
          ≤ 2 * k * |A k| * 1 * (k ^ ν / Real.Gamma (ν + 1)) := by gcongr
        _ = C₀ * (|A k| * (k * k ^ ν)) := by dsimp [C₀]; ring
        _ ≤ C₀ * (|A k| * (1 + k ^ (ν + 5))) := by rw [hkpow]; gcongr
    · exact (((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
        (by fun_prop : Continuous fun k : ℝ ↦
          -(ω * k) * Real.sin (ω * k * τ')).aestronglyMeasurable).mul
        (hφ₀_meas σ hσ)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := mem_Ioi.mp hk
      intro t _
      simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_two, abs_of_pos hk0, abs_of_nonneg hω_nn]
      have hsin := Real.abs_sin_le_one (ω * k * t)
      have hφ := abs_besselMode_le hν_gt hk0 hσ
      have hkpow : k * (k * k ^ ν) = k ^ (ν + 2) := by
        rw [← mul_assoc, ← sq, ← Real.rpow_natCast k 2, ← Real.rpow_add hk0]
        congr 1; push_cast; ring
      have hkle := rpow_le_one_add_rpow hk0 (by linarith) (by linarith : ν + 2 ≤ ν + 5)
      calc 2 * k * |A k| * (ω * k * |Real.sin (ω * k * t)|) * |φ₀ σ k|
          ≤ 2 * k * |A k| * (ω * k * 1) * (k ^ ν / Real.Gamma (ν + 1)) := by gcongr
        _ = Cτ₁ * (|A k| * (k * (k * k ^ ν))) := by dsimp [Cτ₁]; ring
        _ ≤ Cτ₁ * (|A k| * (1 + k ^ (ν + 5))) := by rw [hkpow]; gcongr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k _
      intro t _
      have hcos_d : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * k * s))
          (-(ω * k) * Real.sin (ω * k * t)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ ω * k * s) (ω * k * 1) t :=
          (hasDerivAt_id t).const_mul (ω * k)
        exact ((Real.hasDerivAt_cos (ω * k * t)).comp t hlin).congr_deriv (by ring)
      exact ((hcos_d.const_mul (2 * k * A k)).mul_const (φ₀ σ k)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
  -- Second τ-derivative at τ
  have hd_τ2 :
      HasDerivAt (fun t ↦ partialTau (hodographHankelSol m ψ₀) t σ)
        (∫ k in Set.Ioi (0 : ℝ),
          2 * k * A k * (-(ω ^ 2 * k ^ 2) * Real.cos (ω * k * τ)) * φ₀ σ k) τ := by
    have hfun : (fun t ↦ partialTau (hodographHankelSol m ψ₀) t σ) =
        fun t ↦ ∫ k in Set.Ioi (0 : ℝ), 2 * k * A k * (-(ω * k) * Real.sin (ω * k * t)) * φ₀ σ k :=
      funext fun t ↦ (hd_τ t).deriv
    rw [hfun]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t k ↦
        2 * k * A k * (-(ω * k) * Real.sin (ω * k * t)) * φ₀ σ k)
      (F' := fun t k ↦ 2 * k * A k * (-(ω ^ 2 * k ^ 2) * Real.cos (ω * k * t)) * φ₀ σ k)
      (bound := fun k ↦ Cτ₂ * (|A k| * (1 + k ^ (ν + 5))))
      (s := univ) univ_mem ?_ ?_ ?_ ?_ (hA_norm.const_mul Cτ₂) ?_).2
    · refine Eventually.of_forall fun t ↦ ?_
      exact (((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
        (by fun_prop : Continuous fun k : ℝ ↦
          -(ω * k) * Real.sin (ω * k * t)).aestronglyMeasurable).mul
        (hφ₀_meas σ hσ)
    · refine (hA_norm.const_mul Cτ₁).mono'
        ((((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
          (by fun_prop : Continuous fun k : ℝ ↦
            -(ω * k) * Real.sin (ω * k * τ)).aestronglyMeasurable).mul
          (hφ₀_meas σ hσ)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := mem_Ioi.mp hk
      simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_two, abs_of_pos hk0, abs_of_nonneg hω_nn]
      have hsin := Real.abs_sin_le_one (ω * k * τ)
      have hφ := abs_besselMode_le hν_gt hk0 hσ
      have hkpow : k * (k * k ^ ν) = k ^ (ν + 2) := by
        rw [← mul_assoc, ← sq, ← Real.rpow_natCast k 2, ← Real.rpow_add hk0]
        congr 1; push_cast; ring
      have hkle := rpow_le_one_add_rpow hk0 (by linarith) (by linarith : ν + 2 ≤ ν + 5)
      calc 2 * k * |A k| * (ω * k * |Real.sin (ω * k * τ)|) * |φ₀ σ k|
          ≤ 2 * k * |A k| * (ω * k * 1) * (k ^ ν / Real.Gamma (ν + 1)) := by gcongr
        _ = Cτ₁ * (|A k| * (k * (k * k ^ ν))) := by dsimp [Cτ₁]; ring
        _ ≤ Cτ₁ * (|A k| * (1 + k ^ (ν + 5))) := by rw [hkpow]; gcongr
    · exact (((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
        (by fun_prop : Continuous fun k : ℝ ↦
          -(ω ^ 2 * k ^ 2) * Real.cos (ω * k * τ)).aestronglyMeasurable).mul
        (hφ₀_meas σ hσ)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := mem_Ioi.mp hk
      intro t _
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_two, abs_of_pos hk0,
        abs_of_nonneg hω_nn]
      have hcos := Real.abs_cos_le_one (ω * k * t)
      have hφ := abs_besselMode_le hν_gt hk0 hσ
      have hkpow : k * (k ^ 2 * k ^ ν) = k ^ (ν + 3) := by
        rw [← mul_assoc, show k * k ^ 2 = k ^ (3 : ℕ) by ring,
          ← Real.rpow_natCast k 3, ← Real.rpow_add hk0]
        congr 1; push_cast; ring
      have hkle := rpow_le_one_add_rpow hk0 (by linarith) (by linarith : ν + 3 ≤ ν + 5)
      calc 2 * k * |A k| * (ω ^ 2 * k ^ 2 * |Real.cos (ω * k * t)|) * |φ₀ σ k|
          ≤ 2 * k * |A k| * (ω ^ 2 * k ^ 2 * 1) * (k ^ ν / Real.Gamma (ν + 1)) := by gcongr
        _ = Cτ₂ * (|A k| * (k * (k ^ 2 * k ^ ν))) := by dsimp [Cτ₂]; ring
        _ ≤ Cτ₂ * (|A k| * (1 + k ^ (ν + 5))) := by rw [hkpow]; gcongr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k _
      intro t _
      have hsin_d : HasDerivAt (fun s : ℝ ↦ -(ω * k) * Real.sin (ω * k * s))
          (-(ω ^ 2 * k ^ 2) * Real.cos (ω * k * t)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ ω * k * s) (ω * k * 1) t :=
          (hasDerivAt_id t).const_mul (ω * k)
        exact (((Real.hasDerivAt_sin (ω * k * t)).comp t hlin).const_mul (-(ω * k))).congr_deriv
          (by ring)
      exact ((hsin_d.const_mul (2 * k * A k)).mul_const (φ₀ σ k)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
  -- First σ-derivative at arbitrary σ' > 0
  have hd_σ {σ' : ℝ} (hσ' : 0 < σ') :
      HasDerivAt (fun r ↦ hodographHankelSol m ψ₀ τ r)
        (∫ k in Set.Ioi (0 : ℝ), 2 * k * A k * Real.cos (ω * k * τ) * φ₁ σ' k) σ' := by
    have hfun : (fun r ↦ hodographHankelSol m ψ₀ τ r) =
        fun r ↦ ∫ k in Set.Ioi (0 : ℝ), 2 * k * A k * Real.cos (ω * k * τ) * φ₀ r k :=
      funext fun r ↦ hhod_eq τ r
    rw [hfun]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun r k ↦
        2 * k * A k * Real.cos (ω * k * τ) * φ₀ r k)
      (F' := fun r k ↦ 2 * k * A k * Real.cos (ω * k * τ) * φ₁ r k)
      (bound := fun k ↦ Cσ₁ * (|A k| * (1 + k ^ (ν + 5))))
      (s := Set.Ioi 0) (Ioi_mem_nhds hσ') ?_ ?_ ?_ ?_ (hA_norm.const_mul Cσ₁) ?_).2
    · refine Eventually.of_forall fun r ↦ ?_
      by_cases hr : 0 < r
      · exact (((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
          (by fun_prop : Continuous fun k : ℝ ↦ Real.cos (ω * k * τ)).aestronglyMeasurable).mul
          (hφ₀_meas r hr)
      · have hsqrt0 : Real.sqrt r = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hr)
        have h0 : φ₀ r = fun _ ↦ r ^ (-(ν / 2)) * Real.besselJ ν 0 := by
          ext k; simp [φ₀, hsqrt0]
        rw [h0]
        exact (((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
          (by fun_prop : Continuous fun k : ℝ ↦ Real.cos (ω * k * τ)).aestronglyMeasurable).mul
          aestronglyMeasurable_const
    · refine (hA_norm.const_mul C₀).mono'
        ((((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
          (by fun_prop : Continuous fun k : ℝ ↦ Real.cos (ω * k * τ)).aestronglyMeasurable).mul
          (hφ₀_meas σ' hσ')) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := mem_Ioi.mp hk
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos two_pos hk0)]
      have hcos := Real.abs_cos_le_one (ω * k * τ)
      have hφ := abs_besselMode_le hν_gt hk0 hσ'
      have hkpow : k * k ^ ν = k ^ (ν + 1) := by
        conv_lhs => arg 1; rw [← Real.rpow_one k]
        rw [← Real.rpow_add hk0]; congr 1; ring
      have hkle := rpow_le_one_add_rpow hk0 (by linarith) (by linarith : ν + 1 ≤ ν + 5)
      calc 2 * k * |A k| * |Real.cos (ω * k * τ)| * |φ₀ σ' k|
          ≤ 2 * k * |A k| * 1 * (k ^ ν / Real.Gamma (ν + 1)) := by gcongr
        _ = C₀ * (|A k| * (k * k ^ ν)) := by dsimp [C₀]; ring
        _ ≤ C₀ * (|A k| * (1 + k ^ (ν + 5))) := by rw [hkpow]; gcongr
    · exact (((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
        (by fun_prop : Continuous fun k : ℝ ↦ Real.cos (ω * k * τ)).aestronglyMeasurable).mul
        (hφ₁_meas σ' hσ')
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := mem_Ioi.mp hk
      intro r hr
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos two_pos hk0)]
      have hcos := Real.abs_cos_le_one (ω * k * τ)
      have hφ := abs_besselMode_deriv_le hν_gt hk0 hr
      have hkpow : k * k ^ (ν + 2) = k ^ (ν + 3) := by
        conv_lhs => arg 1; rw [← Real.rpow_one k]
        rw [← Real.rpow_add hk0]; congr 1; ring
      have hkle := rpow_le_one_add_rpow hk0 (by linarith) (by linarith : ν + 3 ≤ ν + 5)
      calc 2 * k * |A k| * |Real.cos (ω * k * τ)| * |φ₁ r k|
          ≤ 2 * k * |A k| * 1 * (k ^ (ν + 2) / Real.Gamma (ν + 2)) := by gcongr
        _ = Cσ₁ * (|A k| * (k * k ^ (ν + 2))) := by dsimp [Cσ₁]; ring
        _ ≤ Cσ₁ * (|A k| * (1 + k ^ (ν + 5))) := by rw [hkpow]; gcongr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      intro r hr
      exact (hasDerivAt_besselMode (mem_Ioi.mp hk) hr).const_mul _
  -- Second σ-derivative at σ
  have hd_σ2 :
      HasDerivAt (fun r ↦ partialSigma (hodographHankelSol m ψ₀) τ r)
        (∫ k in Set.Ioi (0 : ℝ), 2 * k * A k * Real.cos (ω * k * τ) * φ₂ σ k) σ := by
    have hfun : (fun r ↦ partialSigma (hodographHankelSol m ψ₀) τ r) =ᶠ[𝓝 σ]
        fun r ↦ ∫ k in Set.Ioi (0 : ℝ), 2 * k * A k * Real.cos (ω * k * τ) * φ₁ r k := by
      filter_upwards [eventually_gt_nhds hσ] with r hr
      exact (hd_σ hr).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hfun
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun r k ↦
        2 * k * A k * Real.cos (ω * k * τ) * φ₁ r k)
      (F' := fun r k ↦ 2 * k * A k * Real.cos (ω * k * τ) * φ₂ r k)
      (bound := fun k ↦ Cσ₂ * (|A k| * (1 + k ^ (ν + 5))))
      (s := Set.Ioi 0) (Ioi_mem_nhds hσ) ?_ ?_ ?_ ?_ (hA_norm.const_mul Cσ₂) ?_).2
    · refine Eventually.of_forall fun r ↦ ?_
      by_cases hr : 0 < r
      · exact (((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
          (by fun_prop : Continuous fun k : ℝ ↦ Real.cos (ω * k * τ)).aestronglyMeasurable).mul
          (hφ₁_meas r hr)
      · have hsqrt0 : Real.sqrt r = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hr)
        have h0 : φ₁ r = fun k ↦ (-k) * (r ^ (-((ν + 1) / 2)) * Real.besselJ (ν + 1) 0) := by
          ext k; dsimp [φ₁]; rw [hsqrt0, mul_zero]; ring
        rw [h0]
        exact (((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
          (by fun_prop : Continuous fun k : ℝ ↦ Real.cos (ω * k * τ)).aestronglyMeasurable).mul
          ((measurable_id.neg.mul measurable_const).aestronglyMeasurable)
    · refine (hA_norm.const_mul Cσ₁).mono'
        ((((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
          (by fun_prop : Continuous fun k : ℝ ↦ Real.cos (ω * k * τ)).aestronglyMeasurable).mul
          (hφ₁_meas σ hσ)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := mem_Ioi.mp hk
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos two_pos hk0)]
      have hcos := Real.abs_cos_le_one (ω * k * τ)
      have hφ := abs_besselMode_deriv_le hν_gt hk0 hσ
      have hkpow : k * k ^ (ν + 2) = k ^ (ν + 3) := by
        conv_lhs => arg 1; rw [← Real.rpow_one k]
        rw [← Real.rpow_add hk0]; congr 1; ring
      have hkle := rpow_le_one_add_rpow hk0 (by linarith) (by linarith : ν + 3 ≤ ν + 5)
      calc 2 * k * |A k| * |Real.cos (ω * k * τ)| * |φ₁ σ k|
          ≤ 2 * k * |A k| * 1 * (k ^ (ν + 2) / Real.Gamma (ν + 2)) := by gcongr
        _ = Cσ₁ * (|A k| * (k * k ^ (ν + 2))) := by dsimp [Cσ₁]; ring
        _ ≤ Cσ₁ * (|A k| * (1 + k ^ (ν + 5))) := by rw [hkpow]; gcongr
    · exact (((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
        (by fun_prop : Continuous fun k : ℝ ↦ Real.cos (ω * k * τ)).aestronglyMeasurable).mul
        (hφ₂_meas σ hσ)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := mem_Ioi.mp hk
      intro r hr
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos two_pos hk0)]
      have hcos := Real.abs_cos_le_one (ω * k * τ)
      have hφ := abs_besselMode_deriv2_le hν_gt hk0 hr
      have hkpow : k * k ^ (ν + 4) = k ^ (ν + 5) := by
        conv_lhs => arg 1; rw [← Real.rpow_one k]
        rw [← Real.rpow_add hk0]; congr 1; ring
      have hkle : k ^ (ν + 5) ≤ 1 + k ^ (ν + 5) := by linarith
      calc 2 * k * |A k| * |Real.cos (ω * k * τ)| * |φ₂ r k|
          ≤ 2 * k * |A k| * 1 * (k ^ (ν + 4) / Real.Gamma (ν + 3)) := by gcongr
        _ = Cσ₂ * (|A k| * (k * k ^ (ν + 4))) := by dsimp [Cσ₂]; ring
        _ ≤ Cσ₂ * (|A k| * (1 + k ^ (ν + 5))) := by rw [hkpow]; gcongr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      intro r hr
      exact (hasDerivAt_besselMode_deriv (mem_Ioi.mp hk) hr).const_mul _
  -- Integrability of the spatial derivative terms to combine them linearly
  have hint_σ₁ : IntegrableOn
      (fun k ↦ 2 * k * A k * Real.cos (ω * k * τ) * φ₁ σ k) (Set.Ioi 0) := by
    refine (hA_norm.const_mul Cσ₁).mono'
      ((((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
        (by fun_prop : Continuous fun k : ℝ ↦ Real.cos (ω * k * τ)).aestronglyMeasurable).mul
        (hφ₁_meas σ hσ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := mem_Ioi.mp hk
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos two_pos hk0)]
    have hcos := Real.abs_cos_le_one (ω * k * τ)
    have hφ := abs_besselMode_deriv_le hν_gt hk0 hσ
    have hkpow : k * k ^ (ν + 2) = k ^ (ν + 3) := by
      conv_lhs => arg 1; rw [← Real.rpow_one k]
      rw [← Real.rpow_add hk0]; congr 1; ring
    have hkle := rpow_le_one_add_rpow hk0 (by linarith) (by linarith : ν + 3 ≤ ν + 5)
    calc 2 * k * |A k| * |Real.cos (ω * k * τ)| * |φ₁ σ k|
        ≤ 2 * k * |A k| * 1 * (k ^ (ν + 2) / Real.Gamma (ν + 2)) := by gcongr
      _ = Cσ₁ * (|A k| * (k * k ^ (ν + 2))) := by dsimp [Cσ₁]; ring
      _ ≤ Cσ₁ * (|A k| * (1 + k ^ (ν + 5))) := by rw [hkpow]; gcongr
  have hint_σ₂ : IntegrableOn
      (fun k ↦ 2 * k * A k * Real.cos (ω * k * τ) * φ₂ σ k) (Set.Ioi 0) := by
    refine (hA_norm.const_mul Cσ₂).mono'
      ((((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
        (by fun_prop : Continuous fun k : ℝ ↦ Real.cos (ω * k * τ)).aestronglyMeasurable).mul
        (hφ₂_meas σ hσ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := mem_Ioi.mp hk
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos two_pos hk0)]
    have hcos := Real.abs_cos_le_one (ω * k * τ)
    have hφ := abs_besselMode_deriv2_le hν_gt hk0 hσ
    have hkpow : k * k ^ (ν + 4) = k ^ (ν + 5) := by
      conv_lhs => arg 1; rw [← Real.rpow_one k]
      rw [← Real.rpow_add hk0]; congr 1; ring
    have hkle : k ^ (ν + 5) ≤ 1 + k ^ (ν + 5) := by linarith
    calc 2 * k * |A k| * |Real.cos (ω * k * τ)| * |φ₂ σ k|
        ≤ 2 * k * |A k| * 1 * (k ^ (ν + 4) / Real.Gamma (ν + 3)) := by gcongr
      _ = Cσ₂ * (|A k| * (k * k ^ (ν + 4))) := by dsimp [Cσ₂]; ring
      _ ≤ Cσ₂ * (|A k| * (1 + k ^ (ν + 5))) := by rw [hkpow]; gcongr
  refine ⟨?_, ?_⟩
  · rw [partialTau_apply, hd_τ2.deriv, partialSigma_apply, hd_σ2.deriv, partialSigma_apply,
      (hd_σ hσ).deriv, ← integral_const_mul, ← integral_add (hint_σ₂.const_mul _) hint_σ₁]
    refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
    have hk0 : 0 < k := mem_Ioi.mp hk
    have hpde := besselMode_pde_identity hm hk0 hσ
    dsimp only [φ₀, φ₁, φ₂] at hpde ⊢
    rw [hω_sq]
    calc 2 * k * A k * (-(bayCoeff m * k ^ 2) * Real.cos (ω * k * τ)) *
          (σ ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt σ))
        = (2 * k * A k * Real.cos (ω * k * τ)) *
            (-(bayCoeff m * k ^ 2) * (σ ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt σ))) := by
          ring
      _ = (2 * k * A k * Real.cos (ω * k * τ)) *
            (bayCoeff m * σ * (k ^ 2 * σ ^ (-((ν + 2) / 2)) *
              Real.besselJ (ν + 2) (2 * k * Real.sqrt σ)) +
              (-k * σ ^ (-((ν + 1) / 2)) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ))) := by
          rw [← hpde]
      _ = bayCoeff m * σ * (2 * k * A k * Real.cos (ω * k * τ) *
            (k ^ 2 * σ ^ (-((ν + 2) / 2)) * Real.besselJ (ν + 2) (2 * k * Real.sqrt σ))) +
          2 * k * A k * Real.cos (ω * k * τ) *
            (-k * σ ^ (-((ν + 1) / 2)) * Real.besselJ (ν + 1) (2 * k * Real.sqrt σ)) := by
          ring
  · rw [partialTau_apply, (hd_τ 0).deriv]
    simp

/-! ### 3. Shoreline Limit `σ → 0⁺` (`Eq. (4.2)`) -/

/-- The shoreline energy `ψ(τ, 0)` obtained by taking the limit `σ → 0⁺` of `hodographHankelSol`
(`arXiv:2309.14553v1`, Eq. `(4.2)`). -/
@[expose] noncomputable def shorelineEnergyLimit (m : ℝ) (ψ₀ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (2 / Real.Gamma (1 / m + 1)) *
    ∫ k in Set.Ioi (0 : ℝ),
      k ^ (1 / m + 1) *
        (∫ s in Set.Ioi (0 : ℝ),
          ψ₀ s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s)) *
        Real.cos (Real.sqrt (m / (m + 1)) * k * τ)

/-- Function-level unfolding of `shorelineEnergyLimit`. -/
theorem shorelineEnergyLimit_def (m : ℝ) (ψ₀ : ℝ → ℝ) :
    shorelineEnergyLimit m ψ₀ = fun τ ↦
      (2 / Real.Gamma (1 / m + 1)) *
        ∫ k in Set.Ioi (0 : ℝ),
          k ^ (1 / m + 1) *
            (∫ s in Set.Ioi (0 : ℝ),
              ψ₀ s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s)) *
            Real.cos (Real.sqrt (m / (m + 1)) * k * τ) :=
  rfl

/-- Pointwise evaluation of `shorelineEnergyLimit`. -/
@[simp] theorem shorelineEnergyLimit_apply (m : ℝ) (ψ₀ : ℝ → ℝ) (τ : ℝ) :
    shorelineEnergyLimit m ψ₀ τ =
      (2 / Real.Gamma (1 / m + 1)) *
        ∫ k in Set.Ioi (0 : ℝ),
          k ^ (1 / m + 1) *
            (∫ s in Set.Ioi (0 : ℝ),
              ψ₀ s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s)) *
            Real.cos (Real.sqrt (m / (m + 1)) * k * τ) :=
  rfl

private lemma integral_one_sub_sq_rpow_Icc {ν : ℝ} (hν : -1 / 2 < ν) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) =
      Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) / Real.Gamma (ν + 1) := by
  have hw_ioo : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) (Set.Ioo (-1) 1) := by
    have h := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := ν + 1 / 2) (by linarith)
    rwa [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring] at h
  have hw_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hw_ioo
  have hIL : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) volume (-1) 0 :=
    hw_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le]))
  have hIR : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) volume 0 1 :=
    hw_int.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)
  have hsym : ∫ t in (-1 : ℝ)..0, (1 - t ^ 2) ^ (ν - 1 / 2) =
      ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2))
    simp only [neg_zero, neg_sq] at h
    exact h.symm
  have hsq_img : (fun t : ℝ ↦ t ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, htu⟩ ↦ htu ▸ ⟨by positivity, by nlinarith⟩, fun ⟨hu0, hu1⟩ ↦
      ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩⟩
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu0.le hu1
  have hsq_inj : Set.InjOn (fun t : ℝ ↦ t ^ 2) (Set.Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
    nlinarith [sq_nonneg (u - v), hu.1, hv.1]
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt) hsq_inj
    (fun u : ℝ ↦ u ^ ((1 : ℝ) / 2 - 1) * (1 - u) ^ (ν + 1 / 2 - 1))
  rw [hsq_img] at hsub
  have hcongr : ∫ t in Set.Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
        ((t ^ 2) ^ ((1 : ℝ) / 2 - 1) * (1 - t ^ 2) ^ (ν + 1 / 2 - 1)) =
      2 * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hpow : t * (t ^ 2) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht0.le]
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht0, show 1 + 2 * (-(1 : ℝ) / 2) = 0 by ring, Real.rpow_zero]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      abs_of_pos (mul_pos two_pos ht0), show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by ring,
      show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]
    linear_combination 2 * (1 - t ^ 2) ^ (ν - 1 / 2) * hpow
  have hbeta : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ ((1 : ℝ) / 2 - 1) * (1 - u) ^ (ν + 1 / 2 - 1) =
      ProbabilityTheory.beta ((1 : ℝ) / 2) (ν + 1 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by linarith)
  rw [hbeta, hcongr] at hsub
  rw [← intervalIntegral.integral_add_adjacent_intervals hIL hIR, hsym, ← two_mul, ← hsub,
    ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show (1 : ℝ) / 2 + (ν + 1 / 2) = ν + 1 by ring]

private lemma tendsto_besselMode_zero {ν k : ℝ} (hν : -1 / 2 < ν) (hk : 0 < k) :
    Tendsto (fun σ : ℝ ↦ σ ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt σ))
      (𝓝[>] 0) (𝓝 (k ^ ν / Real.Gamma (ν + 1))) := by
  have hw_ioo : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) (Set.Ioo (-1) 1) := by
    have h := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := ν + 1 / 2) (by linarith)
    rwa [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring] at h
  have hw_ioc : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) (Set.Ioc (-1) 1) :=
    hw_ioo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hdom_int : Tendsto
      (fun σ : ℝ ↦ ∫ t in (-1 : ℝ)..1,
        (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * Real.sqrt σ * t))
      (𝓝[>] 0) (𝓝 (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2))) := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) ?_ ?_ hw_ioc ?_
    · refine Eventually.of_forall fun σ ↦ ?_
      exact hw_ioc.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun t : ℝ ↦
          Real.cos (2 * k * Real.sqrt σ * t)).aestronglyMeasurable
    · refine Eventually.of_forall fun σ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1t : 0 ≤ (1 - t ^ 2) ^ (ν - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t]
      exact mul_le_of_le_one_right h1t (Real.abs_cos_le_one _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      have hlim_arg : Tendsto (fun σ : ℝ ↦ 2 * k * Real.sqrt σ * t) (𝓝[>] 0) (𝓝 0) := by
        have hsq : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
        rw [Real.sqrt_zero] at hsq
        simpa using (hsq.const_mul (2 * k)).mul_const t
      have hlim_cos : Tendsto (fun σ : ℝ ↦ Real.cos (2 * k * Real.sqrt σ * t)) (𝓝[>] 0) (𝓝 1) := by
        have hc := (Real.continuous_cos.tendsto 0).comp hlim_arg
        rw [Real.cos_zero] at hc
        exact hc
      simpa using hlim_cos.const_mul ((1 - t ^ 2) ^ (ν - 1 / 2))
  have hev : (fun σ : ℝ ↦ σ ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt σ)) =ᶠ[𝓝[>] 0]
      fun σ : ℝ ↦ (k ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2))) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * Real.sqrt σ * t) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ0 : 0 < σ := mem_Ioi.mp hσ
    have hz : 0 < 2 * k * Real.sqrt σ := by positivity
    rw [Real.besselJ_eq_poisson_integral hν hz]
    have hhalf : 2 * k * Real.sqrt σ / 2 = k * Real.sqrt σ := by ring
    rw [hhalf, Real.mul_rpow hk.le (Real.sqrt_nonneg σ)]
    have hσ_cancel : σ ^ (-(ν / 2)) * (Real.sqrt σ) ^ ν = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hσ0.le, ← Real.rpow_add hσ0]
      have hexp : -(ν / 2) + (1 : ℝ) / 2 * ν = 0 := by ring
      rw [hexp, Real.rpow_zero]
    calc σ ^ (-(ν / 2)) *
          (k ^ ν * (Real.sqrt σ) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
            ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * Real.sqrt σ * t))
        = (σ ^ (-(ν / 2)) * (Real.sqrt σ) ^ ν) *
            (k ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2))) *
            ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * Real.sqrt σ * t) := by
          ring
      _ = (k ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2))) *
            ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * Real.sqrt σ * t) := by
          rw [hσ_cancel, one_mul]
  refine ((hdom_int.const_mul
    (k ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)))).congr' hev.symm).trans ?_
  rw [integral_one_sub_sq_rpow_Icc hν]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG1 : Real.Gamma (ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have heq : (k ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2))) *
      (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) / Real.Gamma (ν + 1)) =
      k ^ ν / Real.Gamma (ν + 1) := by
    rw [div_mul_div_comm,
      mul_comm (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) (Real.Gamma (ν + 1)),
      mul_div_mul_right _ _ (mul_ne_zero hpi hG)]
  rw [heq]

/-- As `σ → 0⁺`, `hodographHankelSol m ψ₀ τ σ` converges to `shorelineEnergyLimit m ψ₀ τ`
(`arXiv:2309.14553v1`, Eq. `(4.2)`). -/
theorem tendsto_hodographHankelSol_zero {m : ℝ} (hm : 0 < m) {ψ₀ : ℝ → ℝ}
    (hint : IntegrableOn
      (fun k ↦
        (∫ s in Set.Ioi (0 : ℝ),
          ψ₀ s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s)) *
        k ^ (1 / m + 1))
      (Set.Ioi 0))
    (τ : ℝ) :
    Tendsto (fun σ ↦ hodographHankelSol m ψ₀ τ σ) (𝓝[>] 0) (𝓝 (shorelineEnergyLimit m ψ₀ τ)) := by
  set ν : ℝ := 1 / m
  have hν_pos : 0 < ν := by dsimp [ν]; positivity
  have hν_gt : -1 / 2 < ν := by linarith
  set ω : ℝ := Real.sqrt (m / (m + 1))
  let A : ℝ → ℝ := fun k ↦
    ∫ s in Set.Ioi (0 : ℝ), ψ₀ s * s ^ (1 / (2 * m)) * Real.besselJ ν (2 * k * Real.sqrt s)
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Set.Ioi 0)) := by
    have hinv : Measurable fun k : ℝ ↦ (k ^ (ν + 1))⁻¹ := (measurable_id.pow_const (ν + 1)).inv
    refine (hint.aestronglyMeasurable.mul hinv.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := mem_Ioi.mp hk
    dsimp only [Pi.mul_apply]
    rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hk0 _).ne', mul_one]
  set C : ℝ := 2 / Real.Gamma (ν + 1)
  have hC_nn : 0 ≤ C := div_nonneg zero_le_two (Real.Gamma_pos_of_pos (by linarith)).le
  have hbound_int : IntegrableOn (fun k ↦ C * (|A k| * k ^ (ν + 1))) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (hint.norm.const_mul C) (fun k hk ↦ ?_) measurableSet_Ioi
    have hk0 : 0 < k := mem_Ioi.mp hk
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk0 _)]
  have hdom : Tendsto
      (fun σ : ℝ ↦ ∫ k in Set.Ioi (0 : ℝ),
        2 * k * A k * Real.cos (ω * k * τ) *
          (σ ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt σ)))
      (𝓝[>] 0)
      (𝓝 (∫ k in Set.Ioi (0 : ℝ),
        2 * k * A k * Real.cos (ω * k * τ) * (k ^ ν / Real.Gamma (ν + 1)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k ↦ C * (|A k| * k ^ (ν + 1))) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun σ ↦ ?_
      have hφ_meas : AEStronglyMeasurable
          (fun k : ℝ ↦ σ ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt σ))
          (volume.restrict (Set.Ioi 0)) := by
        by_cases hσ : 0 < σ
        · have hc : ContinuousOn
              (fun k : ℝ ↦ σ ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt σ)) (Set.Ioi 0) :=
            fun k hk ↦ by
              have hz : 0 < 2 * k * Real.sqrt σ := mul_pos (mul_pos two_pos (mem_Ioi.mp hk))
                (Real.sqrt_pos.mpr hσ)
              have harg : ContinuousAt (fun t : ℝ ↦ 2 * t * Real.sqrt σ) k := by fun_prop
              have hb := ContinuousAt.comp (g := Real.besselJ ν)
                (f := fun t : ℝ ↦ 2 * t * Real.sqrt σ)
                (Real.hasDerivAt_besselJ ν hz).continuousAt harg
              exact (continuousAt_const.mul hb).continuousWithinAt
          exact hc.aestronglyMeasurable measurableSet_Ioi
        · have hsqrt0 : Real.sqrt σ = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hσ)
          have h0 : (fun k : ℝ ↦ σ ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt σ)) =
              fun _ ↦ σ ^ (-(ν / 2)) * Real.besselJ ν 0 := by
            ext k; simp [hsqrt0]
          rw [h0]; exact aestronglyMeasurable_const
      exact (((measurable_const.mul measurable_id).aestronglyMeasurable.mul hA_meas).mul
        (by fun_prop : Continuous fun k : ℝ ↦ Real.cos (ω * k * τ)).aestronglyMeasurable).mul
        hφ_meas
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ0 : 0 < σ := mem_Ioi.mp hσ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := mem_Ioi.mp hk
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos two_pos hk0)]
      have hcos := Real.abs_cos_le_one (ω * k * τ)
      have hφ := abs_besselMode_le hν_gt hk0 hσ0
      have hkpow : k * k ^ ν = k ^ (ν + 1) := by
        conv_lhs => arg 1; rw [← Real.rpow_one k]
        rw [← Real.rpow_add hk0]; congr 1; ring
      calc 2 * k * |A k| * |Real.cos (ω * k * τ)| *
            |σ ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt σ)|
          ≤ 2 * k * |A k| * 1 * (k ^ ν / Real.Gamma (ν + 1)) := by gcongr
        _ = C * (|A k| * (k * k ^ ν)) := by dsimp [C]; ring
        _ = C * (|A k| * k ^ (ν + 1)) := by rw [hkpow]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := mem_Ioi.mp hk
      exact (tendsto_besselMode_zero hν_gt hk0).const_mul _
  have hev : (fun σ ↦ hodographHankelSol m ψ₀ τ σ) =ᶠ[𝓝[>] 0]
      fun σ ↦ ∫ k in Set.Ioi (0 : ℝ),
        2 * k * A k * Real.cos (ω * k * τ) *
          (σ ^ (-(ν / 2)) * Real.besselJ ν (2 * k * Real.sqrt σ)) := by
    filter_upwards with σ
    rw [hodographHankelSol_apply, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    have hexp : -(1 / (2 * m)) = -(1 / m / 2) := by ring
    dsimp [A, ν, ω]; rw [hexp]; ring
  have hrhs : (∫ k in Set.Ioi (0 : ℝ),
      2 * k * A k * Real.cos (ω * k * τ) * (k ^ ν / Real.Gamma (ν + 1))) =
      shorelineEnergyLimit m ψ₀ τ := by
    rw [shorelineEnergyLimit_apply, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
    have hk0 : 0 < k := mem_Ioi.mp hk
    have hkpow : k * k ^ ν = k ^ (ν + 1) := by
      conv_lhs => arg 1; rw [← Real.rpow_one k]
      rw [← Real.rpow_add hk0]; congr 1; ring
    dsimp [A, ν, ω]
    calc 2 * k * A k * Real.cos (ω * k * τ) * (k ^ ν / Real.Gamma (ν + 1))
        = (2 / Real.Gamma (ν + 1)) * ((k * k ^ ν) * A k * Real.cos (ω * k * τ)) := by ring
      _ = (2 / Real.Gamma (ν + 1)) * (k ^ (ν + 1) * A k * Real.cos (ω * k * τ)) := by rw [hkpow]
  rw [← hrhs]
  exact hdom.congr' hev.symm

/-! ### 4. Direct Transform Representation (`Eqs. (4.6)–(4.8)`) -/

private lemma inner_hankel_eq_modifiedHankelTransform {m k : ℝ} (hk : 0 < k)
    (ψ₀ : ℝ → ℝ) :
    (∫ s in Set.Ioi (0 : ℝ),
        ψ₀ s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s)) =
      2 ^ (1 + 1 / m) * k ^ (1 / m) *
        modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k) := by
  have hsq_img : (fun r : ℝ ↦ r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext s; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨r, hr0, hrs⟩ ↦ hrs ▸ sq_pos_of_pos hr0,
      fun hs0 ↦ ⟨Real.sqrt s, Real.sqrt_pos.mpr hs0, Real.sq_sqrt hs0.le⟩⟩
  have hsq_inj : Set.InjOn (fun r : ℝ ↦ r ^ 2) (Set.Ioi (0 : ℝ)) := fun u hu v hv huv ↦ by
    nlinarith [sq_nonneg (u - v), mem_Ioi.mp hu, mem_Ioi.mp hv]
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r _ ↦ (hasDerivAt_pow 2 r).hasDerivWithinAt) hsq_inj
    (fun s : ℝ ↦ ψ₀ s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s))
  rw [hsq_img] at hsub
  have hcongr : (∫ r in Set.Ioi (0 : ℝ),
      |((2 : ℕ) : ℝ) * r ^ (2 - 1)| •
        (ψ₀ (r ^ 2) * (r ^ 2) ^ (1 / (2 * m)) *
          Real.besselJ (1 / m) (2 * k * Real.sqrt (r ^ 2)))) =
      2 * ∫ r in Set.Ioi (0 : ℝ),
        ψ₀ (r ^ 2) * Real.besselJ (1 / m) (2 * k * r) * r ^ (1 / m + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hpow : r * (r ^ 2) ^ (1 / (2 * m)) = r ^ (1 / m + 1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr0.le]
      conv_lhs => arg 1; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr0]
      congr 1; ring
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      abs_of_pos (mul_pos two_pos hr0), Real.sqrt_sq hr0.le]
    linear_combination 2 * ψ₀ (r ^ 2) * Real.besselJ (1 / m) (2 * k * r) * hpow
  rw [hsub, hcongr, modifiedHankelTransform_apply]
  have h2k : 0 < 2 * k := by positivity
  have hcancel : (2 * k) ^ (1 / m) * (2 * k) ^ (-(1 / m)) = 1 := by
    rw [← Real.rpow_add h2k, add_neg_cancel, Real.rpow_zero]
  have hsplit : 2 * (2 * k) ^ (1 / m) = 2 ^ (1 + 1 / m) * k ^ (1 / m) := by
    rw [Real.mul_rpow two_pos.le hk.le, ← mul_assoc]
    congr 1
    conv_lhs => arg 1; rw [← Real.rpow_one 2]
    rw [← Real.rpow_add two_pos]
  calc 2 * ∫ r in Set.Ioi (0 : ℝ),
        ψ₀ (r ^ 2) * Real.besselJ (1 / m) (2 * k * r) * r ^ (1 / m + 1)
      = (2 * (2 * k) ^ (1 / m)) * ((2 * k) ^ (-(1 / m)) *
          ∫ r in Set.Ioi (0 : ℝ),
            ψ₀ (r ^ 2) * Real.besselJ (1 / m) (2 * k * r) * r ^ (1 / m + 1)) := by
        rw [← mul_assoc, mul_assoc 2, hcancel, mul_one]
    _ = 2 ^ (1 + 1 / m) * k ^ (1 / m) *
          ((2 * k) ^ (-(1 / m)) *
            ∫ r in Set.Ioi (0 : ℝ),
              ψ₀ (r ^ 2) * Real.besselJ (1 / m) (2 * k * r) * r ^ (1 / m + 1)) := by
        rw [hsplit]

/-- **Direct transform representation** of the shoreline energy (`arXiv:2309.14553v1`,
Eqs. `(4.6)–(4.8)`, with the corrected frequency exponent `1 + 2 / m`): for `m > 0`,
`shorelineEnergyLimit m ψ₀ τ` is the composition of the modified Hankel transform `𝓗̂_{1/m}` and
the Fourier cosine transform `ℱ_c` evaluated at `τ / bayFreqScale m`. -/
theorem shorelineEnergyLimit_eq_fourierCosine_modifiedHankel {m : ℝ} (hm : 0 < m)
    (ψ₀ : ℝ → ℝ) (τ : ℝ) :
    shorelineEnergyLimit m ψ₀ τ =
      (2 ^ (2 + 1 / m) / Real.Gamma (1 / m + 1)) *
        fourierCosineTransform
          (fun k ↦ k ^ (1 + 2 / m) *
            modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k))
          (τ / bayFreqScale m) := by
  rw [shorelineEnergyLimit_apply, fourierCosineTransform_apply, ← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
  have hk0 : 0 < k := mem_Ioi.mp hk
  have hcos_arg : Real.sqrt (m / (m + 1)) * k * τ = 2 * Real.pi * (τ / bayFreqScale m) * k := by
    rw [two_mul_pi_mul_div_bayFreqScale hm τ]; ring
  rw [inner_hankel_eq_modifiedHankelTransform hk0 ψ₀, hcos_arg]
  have hkpow : k ^ (1 / m + 1) * k ^ (1 / m) = k ^ (1 + 2 / m) := by
    rw [← Real.rpow_add hk0]; congr 1; ring
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (1 + 1 / m) = (2 : ℝ) ^ (2 + 1 / m) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add two_pos]; congr 1; ring
  calc (2 / Real.Gamma (1 / m + 1)) *
        (k ^ (1 / m + 1) *
          (2 ^ (1 + 1 / m) * k ^ (1 / m) *
            modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k)) *
          Real.cos (2 * Real.pi * (τ / bayFreqScale m) * k))
      = ((2 * 2 ^ (1 + 1 / m)) / Real.Gamma (1 / m + 1)) *
          ((k ^ (1 / m + 1) * k ^ (1 / m)) *
            modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k) *
            Real.cos (2 * Real.pi * (τ / bayFreqScale m) * k)) := by
        ring
    _ = (2 ^ (2 + 1 / m) / Real.Gamma (1 / m + 1)) *
          (k ^ (1 + 2 / m) *
            modifiedHankelTransform (1 / m) (fun r ↦ ψ₀ (r ^ 2)) (2 * k) *
            Real.cos (2 * Real.pi * (τ / bayFreqScale m) * k)) := by
        rw [h2pow, hkpow]

/-! ### 6. Inverse Abel Representation for `m > 2` (`Eq. (4.16)`) -/

/-- **Explicit inverse Abel representation for `m > 2`** (`arXiv:2309.14553v1`, Eq. `(4.16)`):
inverting `the_shoreline_equation_sq` via `inverseAbelOperator_abelOperator` at order
`α = 1 / 2 - 1 / m ∈ (0, 1)` expresses the shoreline energy directly as the radial derivative of
the fractional Abel transform of `s ↦ s * s ^ (2 / m) * ψ₀ s` of order `(m + 2) / (2 * m)`. -/
theorem shoreline_eq_inverse_abel_of_two_lt {m r : ℝ} (hm : 2 < m) (hr : 0 < r)
    {ψ₀ ψ_shoreline : ℝ → ℝ} (hψs_cont : Continuous ψ_shoreline)
    (h_eq : ∀ s : ℝ, 0 < s →
      ψ₀ s =
        (2 * Real.Gamma ((m + 1) / m) / (Real.Gamma (1 / m + 1 / 2) * Real.sqrt Real.pi)) *
          s ^ (-(2 / m)) *
          abelOperator (1 / 2 - 1 / m)
            (fun u ↦ ψ_shoreline (bayFreqScale m * u / Real.pi)) s) :
    ψ_shoreline (bayFreqScale m * r / Real.pi) =
      (Real.sqrt Real.pi / (Real.Gamma (1 + 1 / m) * Real.Gamma (1 / 2 - 1 / m))) *
        deriv (abelOperator ((m + 2) / (2 * m)) (fun s ↦ s * s ^ (2 / m) * ψ₀ s)) r := by
  have hm0 : 0 < m := by linarith
  have hm_ne : m ≠ 0 := hm0.ne'
  set α : ℝ := 1 / 2 - 1 / m
  have hα_pos : 0 < α := by
    change 0 < 1 / 2 - 1 / m
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt two_pos hm
  have hα_lt : α < 1 := by
    change 1 / 2 - 1 / m < 1
    have : 0 < 1 / m := by positivity
    linarith
  have h1mα : 1 - α = (m + 2) / (2 * m) := by
    change 1 - (1 / 2 - 1 / m) = (m + 2) / (2 * m)
    field_simp
    ring
  have hsum : (m + 1) / m = 1 + 1 / m := by field_simp
  have hhalf_sum : 1 - (1 / 2 + 1 / m) = α := by dsimp [α]; ring
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 2 + 1 / m)
  rw [hhalf_sum, show 1 / 2 + 1 / m = 1 / m + 1 / 2 by ring] at hrefl
  have hsin_eq : Real.sin (Real.pi * (1 / m + 1 / 2)) = Real.sin (α * Real.pi) := by
    have hpi_sub : Real.pi * (1 / m + 1 / 2) = Real.pi - α * Real.pi := by dsimp [α]; ring
    rw [hpi_sub, Real.sin_pi_sub]
  rw [hsin_eq] at hrefl
  have hsin_pos : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα_pos Real.pi_pos)
      (mul_lt_of_lt_one_left Real.pi_pos hα_lt)
  have hG1 : Real.Gamma (1 + 1 / m) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (1 / m + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  set C : ℝ := 2 * Real.Gamma (1 + 1 / m) / (Real.Gamma (1 / m + 1 / 2) * Real.sqrt Real.pi)
  have hC_ne : C ≠ 0 := by dsimp [C]; positivity
  let f : ℝ → ℝ := fun u ↦ ψ_shoreline (bayFreqScale m * u / Real.pi)
  have hf_cont : Continuous f := by fun_prop
  have hinv := inverseAbelOperator_abelOperator hα_pos hα_lt hf_cont hr
  have habel_eq : ∀ s : ℝ, 0 < s → abelOperator α f s = C⁻¹ * (s ^ (2 / m) * ψ₀ s) := by
    intro s hs
    have heq := h_eq s hs
    rw [hsum] at heq
    have hspow : s ^ (2 / m) * s ^ (-(2 / m)) = 1 := by
      rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
    have heq' : s ^ (2 / m) * ψ₀ s = C * abelOperator α f s := by
      calc s ^ (2 / m) * ψ₀ s
          = s ^ (2 / m) * (C * s ^ (-(2 / m)) * abelOperator α f s) := by rw [heq]
        _ = C * ((s ^ (2 / m) * s ^ (-(2 / m))) * abelOperator α f s) := by ring
        _ = C * abelOperator α f s := by rw [hspow, one_mul]
    rw [heq', ← mul_assoc, inv_mul_cancel₀ hC_ne, one_mul]
  have hint_ev : (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, s * abelOperator α f s / (y ^ 2 - s ^ 2) ^ (1 - α))
      =ᶠ[𝓝 r]
      fun y : ℝ ↦ C⁻¹ * abelOperator ((m + 2) / (2 * m)) (fun s ↦ s * s ^ (2 / m) * ψ₀ s) y := by
    filter_upwards [eventually_gt_nhds hr] with y hy
    rw [abelOperator_apply, h1mα, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hy.le, intervalIntegral.integral_of_le hy.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [habel_eq s hs.1]
    ring
  have hderiv_eq :
      deriv (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, s * abelOperator α f s / (y ^ 2 - s ^ 2) ^ (1 - α)) r =
        C⁻¹ * deriv (abelOperator ((m + 2) / (2 * m)) (fun s ↦ s * s ^ (2 / m) * ψ₀ s)) r := by
    rw [hint_ev.deriv_eq, deriv_const_mul_field]
  rw [inverseAbelOperator_apply, hderiv_eq, ← mul_assoc] at hinv
  have hconst : (2 * Real.sin (α * Real.pi) / Real.pi) * C⁻¹ =
      Real.sqrt Real.pi / (Real.Gamma (1 + 1 / m) * Real.Gamma α) := by
    dsimp [C]
    have hsin_eq2 : Real.sin (α * Real.pi) =
        Real.pi / (Real.Gamma (1 / m + 1 / 2) * Real.Gamma α) :=
      eq_div_of_mul_eq (mul_ne_zero hG2 hGα) (by rw [hrefl, mul_div_cancel₀ _ hsin_pos.ne'])
    rw [hsin_eq2]
    field_simp [Real.pi_ne_zero, hG1, hG2, hGα, hpi]
  rw [hconst] at hinv
  exact hinv.symm

/-! ### 7. Particular Cases: Plane Beach (`m = ∞`) and Parabolic Bay (`m = 2`) -/

/-- The Gamma-function prefactor `2 Γ((m + 1) / m) / (Γ(1 / m + 1 / 2) √π)` appearing in
The Shoreline Equation (`arXiv:2309.14553v1`, Eq. `(4.14)`). -/
@[expose] noncomputable def shorelinePrefactor (m : ℝ) : ℝ :=
  2 * Real.Gamma ((m + 1) / m) / (Real.Gamma (1 / m + 1 / 2) * Real.sqrt Real.pi)

/-- Function-level unfolding of `shorelinePrefactor`. -/
theorem shorelinePrefactor_def :
    shorelinePrefactor = fun m ↦
      2 * Real.Gamma ((m + 1) / m) / (Real.Gamma (1 / m + 1 / 2) * Real.sqrt Real.pi) :=
  rfl

/-- Pointwise evaluation of `shorelinePrefactor`. -/
@[simp, grind =]
theorem shorelinePrefactor_apply (m : ℝ) :
    shorelinePrefactor m =
      2 * Real.Gamma ((m + 1) / m) / (Real.Gamma (1 / m + 1 / 2) * Real.sqrt Real.pi) :=
  rfl

/-- In the infinite plane beach limit `m → ∞`, `shorelinePrefactor m` converges to `2 / π`
(`arXiv:2309.14553v1`, Eq. `(4.17)`). -/
theorem tendsto_shorelinePrefactor_atTop :
    Tendsto shorelinePrefactor atTop (𝓝 (2 / Real.pi)) := by
  have h1 : Tendsto (fun m : ℝ ↦ (m + 1) / m) atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℝ ↦ 1 + m⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_zero
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have hm0 : m ≠ 0 := hm.ne'
    field_simp
  have h2 : Tendsto (fun m : ℝ ↦ 1 / m + 1 / 2) atTop (𝓝 (1 / 2)) := by
    simpa [one_div] using tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := (1 : ℝ) / 2))
  have hG1_cont : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m ↦ by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith).continuousAt
  have hG2_cont : ContinuousAt Real.Gamma (1 / 2) :=
    (Real.differentiableAt_Gamma fun m ↦ by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith).continuousAt
  have hG1 : Tendsto (fun m : ℝ ↦ Real.Gamma ((m + 1) / m)) atTop (𝓝 (Real.Gamma 1)) :=
    hG1_cont.tendsto.comp h1
  have hG2 : Tendsto (fun m : ℝ ↦ Real.Gamma (1 / m + 1 / 2)) atTop (𝓝 (Real.Gamma (1 / 2))) :=
    hG2_cont.tendsto.comp h2
  rw [Real.Gamma_one] at hG1
  rw [Real.Gamma_one_half_eq] at hG2
  have hden_ne : Real.sqrt Real.pi * Real.sqrt Real.pi ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne' (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hquot := (hG1.const_mul 2).div (hG2.mul_const (Real.sqrt Real.pi)) hden_ne
  have hlim : 2 * 1 / (Real.sqrt Real.pi * Real.sqrt Real.pi) = 2 / Real.pi := by
    rw [Real.mul_self_sqrt Real.pi_pos.le, mul_one]
  rwa [hlim] at hquot

/-- **Plane beach reduction (`m = ∞`, `q = 2 π`)** (`arXiv:2309.14553v1`, Eq. `(4.17)`):
simplifying the frequency factor `2 π r / π = 2 r` gives
`ψ₀(σ⁴) = (2 / π) [𝒜_{1/2}(r ↦ ψ_shoreline(2 r))](σ²)`. -/
theorem shoreline_equation_plane_beach {σ : ℝ} {ψ₀ ψ_shoreline : ℝ → ℝ}
    (h_eq : ψ₀ (σ ^ 4) =
      (2 / Real.pi) *
        abelOperator (1 / 2) (fun r ↦ ψ_shoreline (2 * Real.pi * r / Real.pi)) (σ ^ 2)) :
    ψ₀ (σ ^ 4) = (2 / Real.pi) * abelOperator (1 / 2) (fun r ↦ ψ_shoreline (2 * r)) (σ ^ 2) := by
  have harg : (fun r : ℝ ↦ ψ_shoreline (2 * Real.pi * r / Real.pi)) =
      fun r : ℝ ↦ ψ_shoreline (2 * r) := by
    ext r
    congr 1
    field_simp [Real.pi_ne_zero]
  rwa [harg] at h_eq

/-- **Parabolic bay reduction (`m = 2`, `q = π √6`)** (`arXiv:2309.14553v1`, Eq. `(4.18)`):
evaluating the Gamma prefactor at `m = 2` (`shorelinePrefactor 2 = 1`) and `α = 1 / 2 - 1 / 2 = 0`
simplifies the shoreline equation to `ψ₀(σ⁴) = (1 / σ²) ∫_0^{σ²} ψ_shoreline(√6 r) dr`. -/
theorem shoreline_equation_parabolic_bay {σ : ℝ} (hσ : 0 < σ) {ψ₀ ψ_shoreline : ℝ → ℝ}
    (h_eq : ψ₀ (σ ^ 4) =
      shorelinePrefactor 2 * σ ^ (-(4 / (2 : ℝ))) *
        abelOperator (1 / 2 - 1 / 2)
          (fun r ↦ ψ_shoreline (bayFreqScale 2 * r / Real.pi)) (σ ^ 2)) :
    ψ₀ (σ ^ 4) = (1 / σ ^ 2) * abelOperator 0 (fun r ↦ ψ_shoreline (Real.sqrt 6 * r)) (σ ^ 2) ∧
    ψ₀ (σ ^ 4) = (1 / σ ^ 2) * ∫ r in (0 : ℝ)..(σ ^ 2), ψ_shoreline (Real.sqrt 6 * r) := by
  have hpref : shorelinePrefactor 2 = 1 := by
    rw [shorelinePrefactor_apply]
    have hnum : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
    have hden : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
    rw [hnum, hden, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0),
      Real.Gamma_one_half_eq, Real.Gamma_one]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi]
  have hspow : σ ^ (-(4 / (2 : ℝ))) = 1 / σ ^ 2 := by
    rw [show -(4 / (2 : ℝ)) = -(2 : ℝ) by norm_num, Real.rpow_neg hσ.le, Real.rpow_two, one_div]
  have harg : (fun r : ℝ ↦ ψ_shoreline (bayFreqScale 2 * r / Real.pi)) =
      fun r : ℝ ↦ ψ_shoreline (Real.sqrt 6 * r) := by
    ext r
    congr 1
    rw [bayFreqScale_two]
    field_simp [Real.pi_ne_zero]
  rw [hpref, one_mul, hspow, sub_self, harg] at h_eq
  refine ⟨h_eq, ?_⟩
  rw [h_eq, abelOperator_zero_coeff]

end Papers.arxiv_2309_14553
