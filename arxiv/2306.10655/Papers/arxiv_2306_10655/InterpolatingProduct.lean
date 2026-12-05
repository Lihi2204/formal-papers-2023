module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
N. S. Witte, "An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins", arXiv:2306.10655v4, https://arxiv.org/abs/2306.10655. Original
paper copyright (c) 2023 N. S. Witte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Papers.arxiv_2306_10655.HypergeometricTransforms

import PaperLib.Analysis.SpecialFunctions.GammaRatio
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Product Asymptotics, Simon's Constant, and `G(t)` (`arXiv:2306.10655v4`)

Formalization of the leading consecutive-product asymptotic `2F1-product_asymptotic:b`, Simon's
infinite-product constant `constant`, and the analytic interpolating function $G(t)$ (`gFun`) from
N. S. Witte, *An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins* (`2f1_products_v-4.tex`,
`arXiv:2306.10655v4`, lines 216--226 and 248--280).

## Main declarations

- `asympProductConst`, `summable_log_one_sub_rpow_mul_hypergeomFactor_add_div`,
  `tendsto_prod_hypergeomFactor_div_asymptotic`, `isEquivalent_prod_hypergeomFactor`:
  leading asymptotic of $\prod_{k=1}^N F_k(\alpha, \gamma)$ as $N \to \infty$.
- `simonConstant`, `multipliable_simonConstant_prod`, `simonConstant_pos`,
  `simonConstant_eq_div_asympProductConst`, `simonConstant_eq_hypergeom_prod`,
  `simonConstant_alpha_zero`:
  Simon's infinite-product constant $c(\alpha, \gamma)$, positivity, relation to
  `asympProductConst`, Kummer/Pfaff hypergeometric product form, and Fr\'echet limit.
- `gFun`, `multipliable_gFun_ratio`, `hasProdUniformlyOn_gFun_compact`,
  `differentiableOn_gFun`, `analyticOnNhd_gFun`, `gFun_ne_zero`,
  `gFun_eq_hypergeomFactorC_mul`, `gFun_natCast`,
  `exists_norm_gFun_le_strip`, `tendsto_gFun_pole_at_neg_one_sub_inv`,
  `not_norm_gFun_le_on_plane`:
  the interpolating function $G(t)$, holomorphicity and nonvanishing on $\mathrm{Re}(t) > -1$,
  functional equation, finite-product evaluation at $t = k \in \mathbb{N}$, strip polynomial
  bounds, simple-pole divergence at $t = -1 - \gamma^{-1}$, and counterexample to the claimed
  entire plane bound.

## Source correspondence

Source file: `2f1_products_v-4.tex` (`arXiv:2306.10655v4`):
- `\label{constant}` (lines 222--226): `simonConstant`, `multipliable_simonConstant_prod`,
  `simonConstant_pos`, `simonConstant_eq_div_asympProductConst`, `simonConstant_eq_hypergeom_prod`,
  `simonConstant_alpha_zero`.
- `\label{2F1-product_asymptotic:b}` (lines 248--254): `asympProductConst`,
  `tendsto_prod_hypergeomFactor_div_asymptotic`, `isEquivalent_prod_hypergeomFactor`.
- `\label{G-values}`, `\label{Ginterpolate}` (lines 255--280): `gFun`,
  `gFun_natCast`, `gFun_eq_hypergeomFactorC_mul`, `analyticOnNhd_gFun`,
  `exists_norm_gFun_le_strip`.

## Formalization Notes

On lines 260--261 of `2f1_products_v-4.tex`, it is stated that
$G(t)$ has no poles in the finite $t$-plane and satisfies
$|G(t)| \le (1 - \alpha)^{-\gamma} (\cosh(\pi\,\mathrm{Im}(t)))^{1/2}$ throughout the finite
$t$-plane. In fact, $G(t)$ retains simple poles in the left half-plane $\mathrm{Re}(t) < -1$
(for instance at $t = -1 - \gamma^{-1}$, where the $j = 1$ factor $F_{1 + t}$ has a simple pole,
formalized in `tendsto_gFun_pole_at_neg_one_sub_inv`), and even away from poles the claimed bound
fails in $\mathrm{Re}(t) < -1$ (at $\alpha = 1 / 2$, $\gamma = 1 / 2$, $t = -3 + 1 / 50$;
formalized in `not_norm_gFun_le_on_plane`). On the pole-free half-plane $\mathrm{Re}(t) > -1$,
`exists_norm_gFun_le_strip` proves the polynomial vertical bound
$\|G(t)\| \le K (1 + |\mathrm{Im}(t)|)^{\alpha / (1 - \alpha)}$ on every compact strip
$\sigma_0 \le \mathrm{Re}(t) \le \sigma_1$ ($-1 < \sigma_0$).
-/

public section

namespace Papers.arxiv_2306_10655

open Complex Real Filter Set Topology MeasureTheory Asymptotics
open scoped Nat Interval

/-! ### 1. Leading Product Asymptotic and Simon's Constant -/

section ProductAsymptoticsAndSimon

private lemma norm_log_one_add_sub_self_le_sq {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    |Real.log (1 + δ) - δ| ≤ δ ^ 2 := by
  have h1δ : 0 < 1 + δ := by linarith [(abs_le.mp hδ).1]
  have hδC : ‖(δ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hδ.trans_lt (by norm_num)
  have hlogC := Complex.norm_log_one_add_sub_self_le hδC
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log h1δ.le,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs] at hlogC
  have hinv : (1 - |δ|)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith [abs_nonneg δ]) two_pos]; linarith
  calc |Real.log (1 + δ) - δ|
      ≤ |δ| ^ 2 * (1 - |δ|)⁻¹ / 2 := hlogC
    _ ≤ δ ^ 2 * 2 / 2 := by
        rw [sq_abs]; exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv (sq_nonneg δ)) zero_le_two
    _ = δ ^ 2 := by ring

private lemma summable_const_div_nat_add_one_sq (C : ℝ) :
    Summable fun k : ℕ ↦ C / ((k : ℝ) + 1) ^ 2 := by
  have h2 := ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left C
  refine h2.congr fun k ↦ ?_; push_cast; ring

/-- Leading asymptotic constant in the consecutive hypergeometric product asymptotic:
`exp ((∑' k, (log ((1 - α)^γ * F_{k+1}(α, γ)) + (α / (1 - α)) / (k + 1))) -`
`(α / (1 - α)) * γ_EM)`. -/
@[expose] noncomputable def asympProductConst (α γ : ℝ) : ℝ :=
  Real.exp ((∑' k : ℕ, (Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) +
      (α / (1 - α)) / ((k : ℝ) + 1))) - (α / (1 - α)) * Real.eulerMascheroniConstant)

/-- Definitional unfolding of `asympProductConst`. -/
theorem asympProductConst_def (α γ : ℝ) :
    asympProductConst α γ =
      Real.exp ((∑' k : ℕ, (Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) +
        (α / (1 - α)) / ((k : ℝ) + 1))) - (α / (1 - α)) * Real.eulerMascheroniConstant) := rfl

/-- Positivity of `asympProductConst`. -/
theorem asympProductConst_pos (α γ : ℝ) : 0 < asympProductConst α γ := Real.exp_pos _

/-- At `α = 0`, `asympProductConst 0 γ = 1`. -/
@[simp, grind =]
theorem asympProductConst_alpha_zero (γ : ℝ) : asympProductConst 0 γ = 1 := by
  simp [asympProductConst_def]

private lemma abs_log_u_add_p_div_le {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {k : ℕ} (hk : 2 * (α / (1 - α)) ≤ (k : ℝ) + 1) :
    |Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) + (α / (1 - α)) / ((k : ℝ) + 1)| ≤
      ((α / (1 - α)) ^ 2 + |tCoeff α γ 2|) / ((k : ℝ) + 1) ^ 2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let p : ℝ := α / (1 - α)
  have ht1 : tCoeff α γ 1 = -p := by
    have h := tCoeff_one hα1.ne hγ.ne'
    dsimp [p]; field_simp [h1α.ne']; linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let u : ℝ := (1 - α) ^ γ * hypergeomFactor α γ (k + 1)
  have hu0 := abs_one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff_le hα0 hα1 hγ 0
    (Nat.add_one_ne_zero k)
  rw [Finset.sum_range_one, tCoeff_zero, pow_zero, mul_one, zero_add, pow_one, pow_one,
    Nat.cast_add, Nat.cast_one, ht1, neg_one_mul, neg_neg] at hu0
  have hu0' : |u - 1| ≤ p / ((k : ℝ) + 1) := by simpa [u, div_eq_mul_inv] using hu0
  have hu1 := abs_one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff_le hα0 hα1 hγ 1
    (Nat.add_one_ne_zero k)
  rw [Finset.sum_range_succ, Finset.sum_range_one, tCoeff_zero, pow_zero, mul_one, pow_one,
    ht1, Nat.cast_add, Nat.cast_one] at hu1
  have hδ_le : |u - 1| ≤ 1 / 2 := hu0'.trans ((div_le_div_iff₀ hk1_pos two_pos).mpr (by linarith))
  have hlog_bd : |Real.log u - (u - 1)| ≤ p ^ 2 / ((k : ℝ) + 1) ^ 2 := by
    have h1 := norm_log_one_add_sub_self_le_sq hδ_le
    rw [add_sub_cancel] at h1
    have h2 : (u - 1) ^ 2 ≤ (p / ((k : ℝ) + 1)) ^ 2 := by
      rw [← sq_abs (u - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hu0' 2
    rw [div_pow] at h2; exact h1.trans h2
  have hrem_bd : |(u - 1) + p / ((k : ℝ) + 1)| ≤ |tCoeff α γ 2| / ((k : ℝ) + 1) ^ 2 := by
    calc |(u - 1) + p / ((k : ℝ) + 1)|
        = |u - (1 + -p * ((k : ℝ) + 1)⁻¹)| := by rw [div_eq_mul_inv]; ring_nf
      _ ≤ ((-1 : ℝ) ^ 2 * tCoeff α γ 2) * ((k : ℝ) + 1)⁻¹ ^ 2 := hu1
      _ ≤ |tCoeff α γ 2| / ((k : ℝ) + 1) ^ 2 := by
          rw [show (-1 : ℝ) ^ 2 * tCoeff α γ 2 = tCoeff α γ 2 by norm_num, div_eq_mul_inv,
            inv_pow]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  rw [show Real.log u + p / ((k : ℝ) + 1) =
      (Real.log u - (u - 1)) + ((u - 1) + p / ((k : ℝ) + 1)) by ring]
  calc |(Real.log u - (u - 1)) + ((u - 1) + p / ((k : ℝ) + 1))|
      ≤ |Real.log u - (u - 1)| + |(u - 1) + p / ((k : ℝ) + 1)| := abs_add_le _ _
    _ ≤ p ^ 2 / ((k : ℝ) + 1) ^ 2 + |tCoeff α γ 2| / ((k : ℝ) + 1) ^ 2 :=
        add_le_add hlog_bd hrem_bd
    _ = (p ^ 2 + |tCoeff α γ 2|) / ((k : ℝ) + 1) ^ 2 := by ring

/-- Absolute convergence of the logarithmic product series in `asympProductConst`
for `0 ≤ α < 1` and `0 < γ`. -/
theorem summable_log_one_sub_rpow_mul_hypergeomFactor_add_div {α γ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hγ : 0 < γ) :
    Summable (fun k : ℕ ↦ Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) +
      (α / (1 - α)) / ((k : ℝ) + 1)) := by
  let p : ℝ := α / (1 - α)
  refine (summable_const_div_nat_add_one_sq (p ^ 2 + |tCoeff α γ 2|)).of_norm_bounded_eventually_nat
    ?_
  filter_upwards [eventually_ge_atTop (⌈2 * p⌉₊ + 1)] with k hk
  rw [Real.norm_eq_abs]
  exact abs_log_u_add_p_div_le hα0 hα1 hγ (by
    have : (⌈2 * p⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [Nat.le_ceil (2 * p)])

private lemma prod_Icc_one_hypergeomFactor_pos {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 < γ) (N : ℕ) :
    0 < ∏ k ∈ Finset.Icc 1 N, hypergeomFactor α γ k :=
  Finset.prod_pos fun k _ ↦ hypergeomFactor_pos hα0 hα1 hγ k

private lemma prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∏ k ∈ Finset.Icc 1 N, f k = ∏ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.prod_Icc_succ_top (Nat.succ_pos N), Finset.prod_range_succ, ih]

/-- Leading asymptotic of the consecutive product `∏_{k=1}^N F_k(α, γ)` for `0 ≤ α < 1` and
`0 < γ`:
`(∏ k ∈ Icc 1 N, F_k(α, γ)) / ((1 - α) ^ (-N * γ) * (N + 1 + γ⁻¹) ^ (-α / (1 - α))) →`
`asympProductConst α γ`. -/
theorem tendsto_prod_hypergeomFactor_div_asymptotic {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 < γ) :
    Tendsto (fun N : ℕ ↦ (∏ k ∈ Finset.Icc 1 N, hypergeomFactor α γ k) /
        ((1 - α) ^ (-(N : ℝ) * γ) * ((N : ℝ) + 1 + γ⁻¹) ^ (-α / (1 - α))))
      atTop (𝓝 (asympProductConst α γ)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let p : ℝ := α / (1 - α)
  let u : ℕ → ℝ := fun k ↦ (1 - α) ^ γ * hypergeomFactor α γ (k + 1)
  have hu_pos : ∀ k, 0 < u k := fun k ↦
    mul_pos (Real.rpow_pos_of_pos h1α γ) (hypergeomFactor_pos hα0 hα1 hγ (k + 1))
  have hs := summable_log_one_sub_rpow_mul_hypergeomFactor_add_div hα0 hα1 hγ
  have h1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (Real.log (u k) + p / ((k : ℝ) + 1)))
      atTop (𝓝 (∑' k : ℕ, (Real.log (u k) + p / ((k : ℝ) + 1)))) := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ ↦ p * ((harmonic N : ℝ) - Real.log ((N : ℝ) + 1))) atTop
      (𝓝 (p * Real.eulerMascheroniConstant)) :=
    Real.tendsto_harmonic_sub_log_add_one.const_mul p
  have h3 : Tendsto (fun N : ℕ ↦ p * (Real.log ((N : ℝ) + 1 + γ⁻¹) - Real.log ((N : ℝ) + 1)))
      atTop (𝓝 0) := by
    have hr : Tendsto (fun N : ℕ ↦ 1 + γ⁻¹ / ((N : ℝ) + 1)) atTop (𝓝 1) := by
      have hN : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds.div_atTop hN).const_add 1
    have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hr).const_mul p
    rw [Real.log_one, mul_zero] at hlog
    refine hlog.congr fun N ↦ ?_
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN2 : (0 : ℝ) < (N : ℝ) + 1 + γ⁻¹ := by positivity
    dsimp only [Function.comp_apply]
    rw [← Real.log_div hN2.ne' hN1.ne']; congr 2; field_simp [hN1.ne']
  have hexp := (Real.continuous_exp.tendsto _).comp ((h1.sub h2).add h3)
  rw [add_zero] at hexp
  refine hexp.congr fun N ↦ ?_
  have hharm : (harmonic N : ℝ) = ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ := by
    simp [harmonic, Rat.cast_sum]
  have hlog_prod : ∑ k ∈ Finset.range N, Real.log (u k) =
      Real.log ((1 - α) ^ ((N : ℝ) * γ) * ∏ k ∈ Finset.Icc 1 N, hypergeomFactor α γ k) := by
    rw [← Real.log_prod (fun k _ ↦ (hu_pos k).ne')]
    congr 1; dsimp only [u]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← prod_Icc_one_eq_prod_range,
      ← Real.rpow_natCast ((1 - α) ^ γ), ← Real.rpow_mul h1α.le, mul_comm γ (N : ℝ)]
  have hcomb : (∑ k ∈ Finset.range N, (Real.log (u k) + p / ((k : ℝ) + 1))) -
      p * ((harmonic N : ℝ) - Real.log ((N : ℝ) + 1)) +
      p * (Real.log ((N : ℝ) + 1 + γ⁻¹) - Real.log ((N : ℝ) + 1)) =
      (∑ k ∈ Finset.range N, Real.log (u k)) + p * Real.log ((N : ℝ) + 1 + γ⁻¹) := by
    rw [Finset.sum_add_distrib, hharm, mul_sub, Finset.mul_sum]; simp_rw [div_eq_mul_inv]; ring
  have hN2 : 0 < (N : ℝ) + 1 + γ⁻¹ := by positivity
  have hP := prod_Icc_one_hypergeomFactor_pos hα0 hα1 hγ N
  dsimp only [Function.comp_apply]
  rw [hcomb, hlog_prod, Real.exp_add, Real.exp_log (mul_pos (Real.rpow_pos_of_pos h1α _) hP),
    mul_comm p (Real.log _), ← Real.rpow_def_of_pos hN2 p]
  have hneg : -(N : ℝ) * γ = -((N : ℝ) * γ) := by ring
  have hnegp : -α / (1 - α) = -p := by dsimp [p]; ring
  rw [hneg, hnegp, Real.rpow_neg h1α.le, Real.rpow_neg hN2.le]
  field_simp [(Real.rpow_pos_of_pos h1α _).ne', (Real.rpow_pos_of_pos hN2 _).ne']

/-- Asymptotic equivalence form of the consecutive hypergeometric product asymptotic. -/
theorem isEquivalent_prod_hypergeomFactor {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) :
    (fun N : ℕ ↦ ∏ k ∈ Finset.Icc 1 N, hypergeomFactor α γ k) ~[atTop]
      (fun N : ℕ ↦ asympProductConst α γ * (1 - α) ^ (-(N : ℝ) * γ) *
        ((N : ℝ) + 1 + γ⁻¹) ^ (-α / (1 - α))) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim := (tendsto_prod_hypergeomFactor_div_asymptotic hα0 hα1 hγ).div_const
    (asympProductConst α γ)
  rw [div_self (asympProductConst_pos α γ).ne'] at hlim
  exact hlim.congr fun N ↦ by dsimp only [Pi.div_apply]; ring

/-- Simon's constant `c(α, γ)` governing the small-`x` asymptotic density:
`γ * (1 - α) ^ (γ / (α - 1)) * exp (α * digamma 1 / (α - 1)) *`
`∏' k, exp (α / ((α - 1) * (k + 1))) / ((1 - α)^γ * F_{k+1})`. -/
@[expose] noncomputable def simonConstant (α γ : ℝ) : ℝ :=
  γ * (1 - α) ^ (γ / (α - 1)) * Real.exp (α * Real.digamma 1 / (α - 1)) *
    ∏' k : ℕ, (Real.exp (α / ((α - 1) * ((k : ℝ) + 1))) /
      ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)))

/-- Definitional unfolding of `simonConstant`. -/
theorem simonConstant_def (α γ : ℝ) :
    simonConstant α γ =
      γ * (1 - α) ^ (γ / (α - 1)) * Real.exp (α * Real.digamma 1 / (α - 1)) *
        ∏' k : ℕ, (Real.exp (α / ((α - 1) * ((k : ℝ) + 1))) /
          ((1 - α) ^ γ * hypergeomFactor α γ (k + 1))) := rfl

private lemma log_simonConstant_term {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) (k : ℕ) :
    Real.log (Real.exp (α / ((α - 1) * ((k : ℝ) + 1))) /
      ((1 - α) ^ γ * hypergeomFactor α γ (k + 1))) =
      -(Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) +
        (α / (1 - α)) / ((k : ℝ) + 1)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hu : 0 < (1 - α) ^ γ * hypergeomFactor α γ (k + 1) :=
    mul_pos (Real.rpow_pos_of_pos h1α γ) (hypergeomFactor_pos hα0 hα1 hγ (k + 1))
  rw [Real.log_div (Real.exp_pos _).ne' hu.ne', Real.log_exp,
    show α / ((α - 1) * ((k : ℝ) + 1)) = -(α / (1 - α) / ((k : ℝ) + 1)) by
      field_simp [(show α - 1 ≠ 0 by linarith), h1α.ne']; ring]
  ring

/-- Multipliability of the infinite product in Simon's constant for `0 ≤ α < 1` and `0 < γ`. -/
theorem multipliable_simonConstant_prod {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) :
    Multipliable (fun k : ℕ ↦ Real.exp (α / ((α - 1) * ((k : ℝ) + 1))) /
      ((1 - α) ^ γ * hypergeomFactor α γ (k + 1))) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hs := (summable_log_one_sub_rpow_mul_hypergeomFactor_add_div hα0 hα1 hγ).neg
  refine Real.multipliable_of_summable_log (fun k ↦ ?_)
    (hs.congr fun k ↦ (log_simonConstant_term hα0 hα1 hγ k).symm)
  exact div_pos (Real.exp_pos _)
    (mul_pos (Real.rpow_pos_of_pos h1α γ) (hypergeomFactor_pos hα0 hα1 hγ (k + 1)))

/-- Relation between Simon's constant `c(α, γ)` and `asympProductConst α γ`:
`simonConstant α γ = γ * (1 - α) ^ (-γ / (1 - α)) / asympProductConst α γ`. -/
theorem simonConstant_eq_div_asympProductConst {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 < γ) :
    simonConstant α γ = γ * (1 - α) ^ (-γ / (1 - α)) / asympProductConst α γ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hs := (summable_log_one_sub_rpow_mul_hypergeomFactor_add_div hα0 hα1 hγ).neg
  have hprod : ∏' k : ℕ, (Real.exp (α / ((α - 1) * ((k : ℝ) + 1))) /
      ((1 - α) ^ γ * hypergeomFactor α γ (k + 1))) =
      Real.exp (-∑' k : ℕ, (Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) +
        (α / (1 - α)) / ((k : ℝ) + 1))) := by
    have he := Real.rexp_tsum_eq_tprod (fun k ↦ div_pos (Real.exp_pos _)
      (mul_pos (Real.rpow_pos_of_pos h1α γ) (hypergeomFactor_pos hα0 hα1 hγ (k + 1))))
      (hs.congr fun k ↦ (log_simonConstant_term hα0 hα1 hγ k).symm)
    rw [← he]; congr 1; rw [← tsum_neg]; exact tsum_congr (log_simonConstant_term hα0 hα1 hγ)
  rw [simonConstant_def, hprod, asympProductConst_def, Real.digamma_one,
    show γ / (α - 1) = -γ / (1 - α) by field_simp [(show α - 1 ≠ 0 by linarith), h1α.ne']; ring,
    show α * -Real.eulerMascheroniConstant / (α - 1) =
      (α / (1 - α)) * Real.eulerMascheroniConstant by
      field_simp [(show α - 1 ≠ 0 by linarith), h1α.ne']; ring,
    eq_div_iff (Real.exp_pos _).ne', mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  have hexp_eq : Real.exp (α / (1 - α) * Real.eulerMascheroniConstant +
      (-∑' k : ℕ, (Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) +
        α / (1 - α) / ((k : ℝ) + 1)) +
        (∑' k : ℕ, (Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) +
          α / (1 - α) / ((k : ℝ) + 1)) - α / (1 - α) * Real.eulerMascheroniConstant))) =
      1 := by
    rw [show α / (1 - α) * Real.eulerMascheroniConstant +
      (-∑' k : ℕ, (Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) +
        α / (1 - α) / ((k : ℝ) + 1)) +
        (∑' k : ℕ, (Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) +
          α / (1 - α) / ((k : ℝ) + 1)) - α / (1 - α) * Real.eulerMascheroniConstant)) = 0 by ring,
      Real.exp_zero]
  rw [hexp_eq, mul_one]

/-- Strict positivity of Simon's constant `simonConstant α γ` for `0 ≤ α < 1` and `0 < γ`. -/
theorem simonConstant_pos {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) :
    0 < simonConstant α γ := by
  rw [simonConstant_eq_div_asympProductConst hα0 hα1 hγ]
  exact div_pos (mul_pos hγ (Real.rpow_pos_of_pos (sub_pos.mpr hα1) _))
    (asympProductConst_pos α γ)

/-- Kummer/Pfaff hypergeometric product form of Simon's constant for `0 ≤ α < 1 / 2` and
`0 < γ`. -/
theorem simonConstant_eq_hypergeom_prod {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hγ : 0 < γ) :
    simonConstant α γ =
      γ * (1 - α) ^ (γ / (α - 1)) * Real.exp (α * Real.digamma 1 / (α - 1)) *
        ∏' k : ℕ, (Real.exp (α / ((α - 1) * ((k : ℝ) + 1))) /
          ordinaryHypergeometric 1 γ (1 + ((k + 1 : ℕ) : ℝ) * γ) (α / (α - 1))) := by
  rw [simonConstant_def]
  congr 1; refine tprod_congr fun k ↦ ?_
  have hs_eq : 1 - (k : ℝ) * γ < 1 + γ := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hpf := sFactor_pfaff_transform (α := α) (γ := γ) (s := 1 - (k : ℝ) * γ)
    (by linarith) hα1 hs_eq
  have hs_f : sFactor α γ (1 - (k : ℝ) * γ) = hypergeomFactor α γ (k + 1) := by
    rw [← sFactor_one_sub_nat_sub_one_mul]; push_cast; ring_nf
  have h1α : 0 < 1 - α := by linarith
  have hmul : (1 - α) ^ γ * sFactor α γ (1 - (k : ℝ) * γ) =
      ordinaryHypergeometric γ (1 : ℝ) (2 + γ - (1 - (k : ℝ) * γ)) (α / (α - 1)) := by
    rw [hpf, ← mul_assoc, ← Real.rpow_add h1α, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hs_f] at hmul; rw [hmul, ordinaryHypergeometric_symm]
  congr 2; push_cast; ring

/-- At `α = 0`, `simonConstant 0 γ = γ` for `0 < γ`. -/
theorem simonConstant_alpha_zero {γ : ℝ} (hγ : 0 < γ) : simonConstant 0 γ = γ := by
  rw [simonConstant_eq_div_asympProductConst le_rfl zero_lt_one hγ,
    asympProductConst_alpha_zero, div_one, sub_zero, Real.one_rpow, mul_one]

end ProductAsymptoticsAndSimon

/-! ### 2. The Interpolating Function `G(t)` -/

section InterpolatingG

/-- The interpolating function `G(t)`:
`G(t) = (1 - α) ^ (γ * t) * ∏' j, (F_{j + 1 + t}(α, γ) / F_{j + 1}(α, γ))`. -/
@[expose] noncomputable def gFun (α γ : ℝ) (t : ℂ) : ℂ :=
  ((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * t) *
    ∏' j : ℕ, (hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ))

/-- Definitional unfolding of `gFun`. -/
theorem gFun_def (α γ : ℝ) (t : ℂ) :
    gFun α γ t = ((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * t) *
      ∏' j : ℕ, (hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ)) :=
  rfl

/-- Origin value `gFun α γ 0 = 1` for `0 ≤ α < 1` and `0 < γ`. -/
theorem gFun_zero {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) : gFun α γ 0 = 1 := by
  rw [gFun_def, mul_zero, Complex.cpow_zero, one_mul]
  have h1 : ∀ j : ℕ, hypergeomFactorC α γ (((j + 1 : ℕ) : ℂ) + 0) /
      (hypergeomFactor α γ (j + 1) : ℂ) = 1 := fun j ↦ by
    rw [add_zero, hypergeomFactorC_natCast]
    exact div_self (Complex.ofReal_ne_zero.mpr (hypergeomFactor_pos hα0 hα1 hγ (j + 1)).ne')
  rw [tprod_congr h1, tprod_one]

/-- Fr\'echet specialization `gFun 0 γ t = 1`. -/
@[simp, grind =]
theorem gFun_alpha_zero (γ : ℝ) (t : ℂ) : gFun 0 γ t = 1 := by simp [gFun_def]

private lemma gFun_ratio_sub_one_norm_le {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {t : ℂ} {j : ℕ} (ht : 0 < ((j + 1 : ℕ) + t.re)) :
    ‖hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ) - 1‖ ≤
      α * (1 - α) ^ (-γ - 1) * ‖t‖ / (((j : ℝ) + 1) * ((j + 1 : ℕ) + t.re)) := by
  have hF_ge : (1 : ℝ) ≤ hypergeomFactor α γ (j + 1) := by
    have h1 := one_le_re_hypergeomFactorC hα0 hα1 hγ (u := ((j + 1 : ℕ) : ℂ)) (by
      simp only [natCast_re]; positivity)
    rw [hypergeomFactorC_natCast, Complex.ofReal_re] at h1; exact h1
  have hF_ne : (hypergeomFactor α γ (j + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [div_sub_one hF_ne, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    ← hypergeomFactorC_natCast α γ (j + 1)]
  have hdiff := norm_hypergeomFactorC_sub_le hα0 hα1 hγ (u := (j + 1 : ℕ) + t)
    (v := (j + 1 : ℕ)) (by simpa using ht) (by simp only [natCast_re]; positivity)
  rw [show ((j + 1 : ℕ) : ℂ) + t - ((j + 1 : ℕ) : ℂ) = t by ring] at hdiff
  calc ‖hypergeomFactorC α γ ((j + 1 : ℕ) + t) - hypergeomFactorC α γ (j + 1 : ℕ)‖ /
        hypergeomFactor α γ (j + 1)
      ≤ ‖hypergeomFactorC α γ ((j + 1 : ℕ) + t) - hypergeomFactorC α γ (j + 1 : ℕ)‖ / 1 :=
        div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hF_ge
    _ = ‖hypergeomFactorC α γ ((j + 1 : ℕ) + t) - hypergeomFactorC α γ (j + 1 : ℕ)‖ := div_one _
    _ ≤ _ := by refine hdiff.trans_eq ?_; simp only [add_re, natCast_re]; push_cast; ring

private noncomputable def gFunRatio (α γ : ℝ) (t : ℂ) (j : ℕ) : ℂ :=
  hypergeomFactorC α γ (((j + 1 : ℕ) : ℂ) + t) / (hypergeomFactor α γ (j + 1) : ℂ)

private lemma gFunRatio_eq (α γ : ℝ) (t : ℂ) (j : ℕ) :
    gFunRatio α γ t j =
      hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ) := rfl

private lemma summable_gFun_ratio_tail_of_le {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 < γ) (t : ℂ) {J : ℕ} (hJ : 2 * |t.re| + 2 ≤ (J : ℝ)) :
    Summable fun k : ℕ ↦ ‖gFunRatio α γ t (k + J) - 1‖ := by
  refine (summable_const_div_nat_add_one_sq (2 * (α * (1 - α) ^ (-γ - 1) * ‖t‖))).of_norm_bounded
    fun k ↦ ?_
  have hk_re : ((k : ℝ) + 1) / 2 ≤ ((k + J + 1 : ℕ) : ℝ) + t.re := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) k, neg_abs_le t.re]
  have hre_pos : 0 < ((k + J + 1 : ℕ) : ℝ) + t.re := lt_of_lt_of_le (by positivity) hk_re
  have hbd := gFun_ratio_sub_one_norm_le hα0 hα1 hγ (t := t) (j := k + J) (by simpa using hre_pos)
  have hratio_eq : gFunRatio α γ t (k + J) =
      hypergeomFactorC α γ ((k + J + 1 : ℕ) + t) / (hypergeomFactor α γ (k + J + 1) : ℂ) :=
    gFunRatio_eq α γ t (k + J)
  rw [hratio_eq, Real.norm_of_nonneg (norm_nonneg _)]
  refine hbd.trans ?_
  have hkJ_le : (k : ℝ) + 1 ≤ ((k + J : ℕ) : ℝ) + 1 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) J]
  have hden : ((k : ℝ) + 1) ^ 2 / 2 ≤
      (((k + J : ℕ) : ℝ) + 1) * (((k + J + 1 : ℕ) : ℝ) + t.re) :=
    (mul_le_mul hkJ_le hk_re (by positivity) (by positivity)).trans_eq' (by ring)
  have hnum_nn : 0 ≤ α * (1 - α) ^ (-γ - 1) * ‖t‖ :=
    mul_nonneg (mul_nonneg hα0 (Real.rpow_nonneg (sub_pos.mpr hα1).le _)) (norm_nonneg t)
  calc α * (1 - α) ^ (-γ - 1) * ‖t‖ /
        ((((k + J : ℕ) : ℝ) + 1) * (((k + J + 1 : ℕ) : ℝ) + t.re))
      ≤ α * (1 - α) ^ (-γ - 1) * ‖t‖ / (((k : ℝ) + 1) ^ 2 / 2) :=
        div_le_div_of_nonneg_left hnum_nn (by positivity) hden
    _ = 2 * (α * (1 - α) ^ (-γ - 1) * ‖t‖) / ((k : ℝ) + 1) ^ 2 := by
        rw [div_div_eq_mul_div]; ring

private lemma summable_gFun_ratio_tail {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    (t : ℂ) :
    let J := 2 * ⌈|t.re|⌉₊ + 2
    Summable fun k : ℕ ↦ ‖gFunRatio α γ t (k + J) - 1‖ :=
  summable_gFun_ratio_tail_of_le hα0 hα1 hγ t (by push_cast; linarith [Nat.le_ceil |t.re|])

private lemma multipliable_one_add_sub_one {g : ℕ → ℂ} (h : Summable fun k ↦ ‖g k - 1‖) :
    Multipliable g := by
  have h1 : Multipliable (fun k ↦ 1 + (g k - 1)) := multipliable_one_add_of_summable h
  have heq : (fun k ↦ 1 + (g k - 1)) = g := funext fun k ↦ add_sub_cancel 1 (g k)
  exact heq ▸ h1

private lemma multipliable_gFunRatio {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    (t : ℂ) :
    Multipliable (gFunRatio α γ t) := by
  let J := 2 * ⌈|t.re|⌉₊ + 2
  have h2 : Multipliable (fun k : ℕ ↦ gFunRatio α γ t (k + J)) :=
    multipliable_one_add_sub_one (summable_gFun_ratio_tail hα0 hα1 hγ t)
  exact h2.comp_nat_add

/-- Multipliability of the infinite product in `gFun` for all `t : ℂ` when `0 ≤ α < 1`
and `0 < γ`. -/
theorem multipliable_gFun_ratio {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    (t : ℂ) :
    Multipliable (fun j : ℕ ↦
      hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ)) := by
  have heq : gFunRatio α γ t = fun j : ℕ ↦
      hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ) :=
    funext (gFunRatio_eq α γ t)
  rw [← heq]
  exact multipliable_gFunRatio hα0 hα1 hγ t

/-- Uniform convergence on compact subsets `K ⊆ {t : ℂ | -1 < t.re}` of the infinite product in
`gFun`. -/
theorem hasProdUniformlyOn_gFun_compact {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {K : Set ℂ} (hK : IsCompact K) (hK_re : ∀ t ∈ K, -1 < t.re) :
    HasProdUniformlyOn
      (fun j t ↦ hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ))
      (fun t ↦ ∏' j : ℕ,
        (hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ))) K := by
  have hα : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  let g : ℕ → ℂ → ℂ := fun j t ↦
    hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ) - 1
  have hcts : ∀ j : ℕ, ContinuousOn (g j) K := fun j ↦ by
    dsimp [g]
    refine ContinuousOn.sub (ContinuousOn.div_const ?_ _) continuousOn_const
    refine (differentiableOn_hypergeomFactorC hα hγ).continuousOn.comp
      (continuous_const.add continuous_id).continuousOn fun t ht ↦ ?_
    simp only [Set.mem_ofPred_eq, add_re, natCast_re]
    push_cast
    linarith [hK_re t ht, Nat.cast_nonneg (α := ℝ) j]
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simpa [g] using Summable.hasProdUniformlyOn_nat_one_add (f := g) hK summable_zero
      (Eventually.of_forall fun _ _ ht ↦ ht.elim) hcts
  · obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let R : ℝ := max R₀ 0
    have hbound : ∀ᶠ j in atTop, ∀ t ∈ K,
        ‖g j t‖ ≤ 2 * (α * (1 - α) ^ (-γ - 1) * R) / ((j : ℝ) + 1) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with j hj t ht
      have hre_pos : ((j : ℝ) + 1) / 2 ≤ ((j + 1 : ℕ) : ℝ) + t.re := by
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
        push_cast; linarith [hK_re t ht]
      have hbd := gFun_ratio_sub_one_norm_le hα0 hα1 hγ (t := t) (j := j)
        (by simpa using lt_of_lt_of_le (by positivity) hre_pos)
      have ht_norm : ‖t‖ ≤ R := by
        have hm := hR₀ ht; rw [Metric.mem_closedBall, dist_zero_right] at hm
        exact hm.trans (le_max_left _ _)
      have hnum_nn : 0 ≤ α * (1 - α) ^ (-γ - 1) :=
        mul_nonneg hα0 (Real.rpow_nonneg (sub_pos.mpr hα1).le _)
      have hden : ((j : ℝ) + 1) ^ 2 / 2 ≤ ((j : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + t.re) :=
        mul_le_mul_of_nonneg_left hre_pos (by positivity) |>.trans_eq' (by ring)
      calc ‖g j t‖
          ≤ α * (1 - α) ^ (-γ - 1) * ‖t‖ / (((j : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + t.re)) := hbd
        _ ≤ α * (1 - α) ^ (-γ - 1) * R / (((j : ℝ) + 1) ^ 2 / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ht_norm hnum_nn)
              (by positivity) hden
        _ = 2 * (α * (1 - α) ^ (-γ - 1) * R) / ((j : ℝ) + 1) ^ 2 := by
            rw [div_div_eq_mul_div]; ring
    simpa [g] using Summable.hasProdUniformlyOn_nat_one_add (f := g) hK
      (summable_const_div_nat_add_one_sq _) hbound hcts

/-- Holomorphicity of `gFun α γ` on `{t : ℂ | -1 < t.re}` for `0 ≤ α < 1` and `0 < γ`. -/
theorem differentiableOn_gFun {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) :
    DifferentiableOn ℂ (gFun α γ) {t : ℂ | -1 < t.re} := by
  have hα : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hopen : IsOpen {t : ℂ | -1 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpref : DifferentiableOn ℂ (fun t : ℂ ↦ ((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * t))
      {t : ℂ | -1 < t.re} := fun t _ ↦
    (DifferentiableAt.const_cpow (differentiableAt_const _ |>.mul differentiableAt_id)
      (Or.inl (Complex.ofReal_ne_zero.mpr h1α.ne'))).differentiableWithinAt
  have hloc : HasProdLocallyUniformlyOn
      (fun j t ↦ hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ))
      (fun t ↦ ∏' j : ℕ,
        (hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ)))
      {t : ℂ | -1 < t.re} :=
    hasProdLocallyUniformlyOn_of_forall_compact hopen fun K hKU hK ↦
      hasProdUniformlyOn_gFun_compact hα0 hα1 hγ hK fun t ht ↦ hKU ht
  have hfin_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun t ↦ ∏ j ∈ Finset.range n,
      (hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ)))
      {t : ℂ | -1 < t.re} := by
    intro n
    induction n with
    | zero => simp [differentiableOn_const]
    | succ n ih =>
      have hterm : DifferentiableOn ℂ
          (fun t ↦ hypergeomFactorC α γ ((n + 1 : ℕ) + t) / (hypergeomFactor α γ (n + 1) : ℂ))
          {t : ℂ | -1 < t.re} := by
        intro t ht
        refine DifferentiableWithinAt.div_const ?_ _
        refine ((differentiableOn_hypergeomFactorC hα hγ).comp
          (differentiableOn_const _ |>.add differentiableOn_id) fun u hu ↦ ?_) t ht
        simp only [Set.mem_ofPred_eq] at hu ⊢
        change 0 < (((n + 1 : ℕ) : ℂ) + u).re
        rw [add_re, natCast_re]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (ih.mul hterm).congr fun t _ ↦ Finset.prod_range_succ _ n
  have hprod_diff : DifferentiableOn ℂ (fun t ↦ ∏' j : ℕ,
      (hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ)))
      {t : ℂ | -1 < t.re} :=
    hloc.tendstoLocallyUniformlyOn_finsetRange.differentiableOn
      (Eventually.of_forall hfin_diff) hopen
  exact hpref.mul hprod_diff

/-- Analyticity on neighborhoods of `gFun α γ` on `{t : ℂ | -1 < t.re}`. -/
theorem analyticOnNhd_gFun {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) :
    AnalyticOnNhd ℂ (gFun α γ) {t : ℂ | -1 < t.re} :=
  (differentiableOn_gFun hα0 hα1 hγ).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

private lemma tprod_nat_split {g : ℕ → ℂ} {J : ℕ}
    (hg : Multipliable fun i : ℕ ↦ g (i + J)) :
    (∏ j ∈ Finset.range J, g j) * (∏' i : ℕ, g (i + J)) = ∏' j : ℕ, g j :=
  hg.prod_mul_tprod_nat_mul'

private lemma tprod_tail_ne_zero_of_summable {g : ℕ → ℂ} (h0 : ∀ k : ℕ, g k ≠ 0)
    (hs : Summable fun k : ℕ ↦ ‖g k - 1‖) :
    ∏' k : ℕ, g k ≠ 0 := by
  have h1 : ∏' k : ℕ, (1 + (g k - 1)) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable (fun k ↦ by rw [add_sub_cancel]; exact h0 k) hs
  have heq : (fun k ↦ 1 + (g k - 1)) = g := funext fun k ↦ add_sub_cancel 1 (g k)
  rwa [heq] at h1

/-- Nonvanishing of `gFun α γ t` on the half-plane `-1 < t.re`. -/
theorem gFun_ne_zero {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {t : ℂ} (ht : -1 < t.re) :
    gFun α γ t ≠ 0 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [gFun_def]
  refine mul_ne_zero ?_ ?_
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1α.ne')]
    exact Complex.exp_ne_zero _
  · let J := 2 * ⌈|t.re|⌉₊ + 2
    have hsplit : (∏ j ∈ Finset.range J, gFunRatio α γ t j) *
        (∏' i : ℕ, gFunRatio α γ t (i + J)) = ∏' j : ℕ, gFunRatio α γ t j :=
      tprod_nat_split (multipliable_one_add_sub_one (summable_gFun_ratio_tail hα0 hα1 hγ t))
    have heq : (fun j : ℕ ↦ hypergeomFactorC α γ ((j + 1 : ℕ) + t) /
        (hypergeomFactor α γ (j + 1) : ℂ)) = gFunRatio α γ t :=
      (funext (gFunRatio_eq α γ t)).symm
    rw [heq, ← hsplit]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_) ?_
    · rw [gFunRatio_eq]
      have hj_re : 0 < ((j + 1 : ℕ) + t).re := by
        simp only [add_re, natCast_re]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      exact div_ne_zero (hypergeomFactorC_ne_zero hα0 hα1 hγ hj_re)
        (Complex.ofReal_ne_zero.mpr (hypergeomFactor_pos hα0 hα1 hγ (j + 1)).ne')
    · refine tprod_tail_ne_zero_of_summable (fun k ↦ ?_) (summable_gFun_ratio_tail hα0 hα1 hγ t)
      rw [gFunRatio_eq]
      have hk_re : 0 < (((k + J + 1 : ℕ) : ℂ) + t).re := by
        simp only [add_re, natCast_re]; push_cast
        have : 2 * |t.re| + 2 ≤ (J : ℝ) := by dsimp [J]; push_cast; linarith [Nat.le_ceil |t.re|]
        linarith [neg_abs_le t.re, Nat.cast_nonneg (α := ℝ) k]
      exact div_ne_zero (hypergeomFactorC_ne_zero hα0 hα1 hγ hk_re)
        (Complex.ofReal_ne_zero.mpr (hypergeomFactor_pos hα0 hα1 hγ (k + J + 1)).ne')

private lemma tendsto_hypergeomFactorC_nat_add {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    (t : ℂ) :
    Tendsto (fun N : ℕ ↦ hypergeomFactorC α γ ((N + 1 : ℕ) + t)) atTop
      (𝓝 (((1 - α : ℝ) : ℂ) ^ (-(γ : ℂ)))) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hreal_lim : Tendsto (fun N : ℕ ↦ (hypergeomFactor α γ (N + 1) : ℂ)) atTop
      (𝓝 (((1 - α : ℝ) : ℂ) ^ (-(γ : ℂ)))) := by
    have hbig := isBigO_one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff hα0 hα1 hγ 0
    have hinv0 : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) ^ (0 + 1)) atTop (𝓝 0) :=
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).congr fun j ↦ by
        simp
    have hsub0 : Tendsto (fun j : ℕ ↦ (1 - α) ^ γ * hypergeomFactor α γ j - 1) atTop (𝓝 0) :=
      (hbig.trans_tendsto hinv0).congr fun j ↦ by simp [tCoeff_zero]
    have hmul := (hsub0.add_const 1).const_mul ((1 - α) ^ (-γ))
    simp only [sub_add_cancel, zero_add] at hmul
    have hF_lim : Tendsto (fun N : ℕ ↦ hypergeomFactor α γ (N + 1)) atTop
        (𝓝 ((1 - α) ^ (-γ))) := by
      rw [← mul_one ((1 - α) ^ (-γ))]
      refine (hmul.comp (tendsto_add_atTop_nat 1)).congr' ?_
      filter_upwards with N
      dsimp only [Function.comp_apply]
      rw [← mul_assoc, ← Real.rpow_add h1α, neg_add_cancel, Real.rpow_zero, one_mul]
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hF_lim
    rwa [Complex.ofReal_cpow h1α.le, show ((-γ : ℝ) : ℂ) = -(γ : ℂ) by push_cast; rfl] at hc
  have hdiff_lim : Tendsto (fun N : ℕ ↦
      hypergeomFactorC α γ ((N + 1 : ℕ) + t) - (hypergeomFactor α γ (N + 1) : ℂ))
      atTop (𝓝 0) := by
    let C : ℝ := 2 * (α * (1 - α) ^ (-γ - 1) * ‖t‖)
    refine squeeze_zero_norm' (a := fun N : ℕ ↦ C / ((N : ℝ) + 1)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 * ⌈|t.re|⌉₊ + 2)] with N hN
      have hN_re : ((N : ℝ) + 1) / 2 ≤ ((N + 1 : ℕ) : ℝ) + t.re := by
        have : (2 * |t.re| + 2 : ℝ) ≤ (N : ℝ) := by
          have h' : (2 * ⌈|t.re|⌉₊ + 2 : ℝ) ≤ N := by exact_mod_cast hN
          linarith [Nat.le_ceil |t.re|]
        push_cast; linarith [neg_abs_le t.re]
      rw [← hypergeomFactorC_natCast]
      have hbd := norm_hypergeomFactorC_sub_le hα0 hα1 hγ (u := (N + 1 : ℕ) + t)
        (v := (N + 1 : ℕ)) (by simpa using lt_of_lt_of_le (by positivity) hN_re)
        (by simp only [natCast_re]; positivity)
      rw [show ((N + 1 : ℕ) : ℂ) + t - ((N + 1 : ℕ) : ℂ) = t by ring] at hbd
      refine hbd.trans ?_
      have hden : ((N : ℝ) + 1) ^ 2 / 2 ≤ ((N : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) + t.re) :=
        mul_le_mul_of_nonneg_left hN_re (by positivity) |>.trans_eq' (by ring)
      have hnum_nn : 0 ≤ α * (1 - α) ^ (-γ - 1) * ‖t‖ :=
        mul_nonneg (mul_nonneg hα0 (Real.rpow_nonneg h1α.le _)) (norm_nonneg t)
      calc α * (1 - α) ^ (-γ - 1) * ‖t‖ / (((N + 1 : ℕ) + t).re * ((N + 1 : ℕ) : ℂ).re)
          = α * (1 - α) ^ (-γ - 1) * ‖t‖ / (((N : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) + t.re)) := by
              simp only [add_re, natCast_re]; push_cast; ring
        _ ≤ α * (1 - α) ^ (-γ - 1) * ‖t‖ / (((N : ℝ) + 1) ^ 2 / 2) :=
            div_le_div_of_nonneg_left hnum_nn (by positivity) hden
        _ ≤ C / ((N : ℝ) + 1) := by
            dsimp [C]; rw [div_div_eq_mul_div, mul_comm _ 2,
              div_le_div_iff₀ (by positivity) (by positivity)]
            exact mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
              (by positivity)
    · have hN : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop hN
  simpa using hdiff_lim.add hreal_lim

/-- Functional shift identity for `gFun` valid for all `t : ℂ` (`0 ≤ α < 1`, `0 < γ`):
`gFun α γ t = hypergeomFactorC α γ (t + 1) * gFun α γ (t + 1)`. -/
theorem gFun_eq_hypergeomFactorC_mul {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    (t : ℂ) :
    gFun α γ t = hypergeomFactorC α γ (t + 1) * gFun α γ (t + 1) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1αC : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α.ne'
  have hL := (multipliable_gFun_ratio hα0 hα1 hγ t).hasProd.tendsto_prod_nat.const_mul
    (((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * t))
  have hR := (multipliable_gFun_ratio hα0 hα1 hγ (t + 1)).hasProd.tendsto_prod_nat.const_mul
    (((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * (t + 1)))
  have hN := tendsto_hypergeomFactorC_nat_add hα0 hα1 hγ t
  have hL_eq : Tendsto (fun N : ℕ ↦ hypergeomFactorC α γ ((N + 1 : ℕ) + t) *
      (((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * t) * ∏ j ∈ Finset.range N,
        (hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ))))
      atTop (𝓝 (((1 - α : ℝ) : ℂ) ^ (-(γ : ℂ)) * gFun α γ t)) := by
    simpa [gFun_def] using hN.mul hL
  have hR_eq : Tendsto (fun N : ℕ ↦ ((1 - α : ℝ) : ℂ) ^ (-(γ : ℂ)) *
      (hypergeomFactorC α γ (t + 1) * (((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * (t + 1)) *
        ∏ j ∈ Finset.range N,
          (hypergeomFactorC α γ ((j + 1 : ℕ) + (t + 1)) / (hypergeomFactor α γ (j + 1) : ℂ)))))
      atTop (𝓝 (((1 - α : ℝ) : ℂ) ^ (-(γ : ℂ)) *
        (hypergeomFactorC α γ (t + 1) * gFun α γ (t + 1)))) := by
    simpa [gFun_def] using (hR.const_mul (hypergeomFactorC α γ (t + 1))).const_mul
      (((1 - α : ℝ) : ℂ) ^ (-(γ : ℂ)))
  have hcongr : ∀ N : ℕ, hypergeomFactorC α γ ((N + 1 : ℕ) + t) *
      (((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * t) * ∏ j ∈ Finset.range N,
        (hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ))) =
      ((1 - α : ℝ) : ℂ) ^ (-(γ : ℂ)) * (hypergeomFactorC α γ (t + 1) *
        (((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * (t + 1)) * ∏ j ∈ Finset.range N,
          (hypergeomFactorC α γ ((j + 1 : ℕ) + (t + 1)) / (hypergeomFactor α γ (j + 1) : ℂ)))) := by
    intro N
    have hpow : ((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * t) =
        ((1 - α : ℝ) : ℂ) ^ (-(γ : ℂ)) * ((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * (t + 1)) := by
      rw [← Complex.cpow_add _ _ h1αC]; congr 1; ring
    have hprod_eq : hypergeomFactorC α γ ((N + 1 : ℕ) + t) *
        ∏ j ∈ Finset.range N,
          (hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ)) =
        hypergeomFactorC α γ (t + 1) * ∏ j ∈ Finset.range N,
          (hypergeomFactorC α γ ((j + 1 : ℕ) + (t + 1)) / (hypergeomFactor α γ (j + 1) : ℂ)) := by
      have hd : ∀ j : ℕ, (hypergeomFactor α γ (j + 1) : ℂ) ≠ 0 := fun j ↦
        Complex.ofReal_ne_zero.mpr (hypergeomFactor_pos hα0 hα1 hγ (j + 1)).ne'
      rw [Finset.prod_div_distrib, Finset.prod_div_distrib, ← mul_div_assoc, ← mul_div_assoc,
        div_eq_div_iff
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd j)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd j)]
      congr 1
      have hnum : (∏ j ∈ Finset.range N, hypergeomFactorC α γ ((j + 1 : ℕ) + t)) *
          hypergeomFactorC α γ ((N + 1 : ℕ) + t) =
          hypergeomFactorC α γ (t + 1) *
            ∏ j ∈ Finset.range N, hypergeomFactorC α γ ((j + 1 : ℕ) + (t + 1)) := by
        have hLHS := (Finset.prod_range_succ (fun j : ℕ ↦ hypergeomFactorC α γ ((j + 1 : ℕ) + t))
          N).symm
        have hRHS := (Finset.prod_range_succ' (fun j : ℕ ↦ hypergeomFactorC α γ ((j + 1 : ℕ) + t))
          N).symm
        rw [hLHS, ← hRHS, mul_comm (∏ j ∈ Finset.range N, _)]
        refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ ↦ ?_)
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      rw [mul_comm (hypergeomFactorC α γ ((N + 1 : ℕ) + t))]
      exact hnum
    calc hypergeomFactorC α γ ((N + 1 : ℕ) + t) *
          (((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * t) * ∏ j ∈ Finset.range N,
            (hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ)))
        = ((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * t) * (hypergeomFactorC α γ ((N + 1 : ℕ) + t) *
            ∏ j ∈ Finset.range N,
              (hypergeomFactorC α γ ((j + 1 : ℕ) + t) / (hypergeomFactor α γ (j + 1) : ℂ))) := by
            ring
      _ = _ := by rw [hprod_eq, hpow]; ring
  have heq := tendsto_nhds_unique (hL_eq.congr hcongr) hR_eq
  have hc_ne : ((1 - α : ℝ) : ℂ) ^ (-(γ : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1αC]; exact Complex.exp_ne_zero _
  exact mul_left_cancel₀ hc_ne heq

/-- Evaluation of `gFun` at nonnegative integers `k : ℕ`:
`gFun α γ (k : ℂ) = (∏ l ∈ Finset.Icc 1 k, (hypergeomFactor α γ l : ℂ))⁻¹`. -/
theorem gFun_natCast {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) (k : ℕ) :
    gFun α γ (k : ℂ) = (∏ l ∈ Finset.Icc 1 k, (hypergeomFactor α γ l : ℂ))⁻¹ := by
  induction k with
  | zero => simp [gFun_zero hα0 hα1 hγ]
  | succ k ih =>
    have hrec := gFun_eq_hypergeomFactorC_mul hα0 hα1 hγ (k : ℂ)
    rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; rfl, hypergeomFactorC_natCast] at hrec
    have hF_ne : (hypergeomFactor α γ (k + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hypergeomFactor_pos hα0 hα1 hγ (k + 1)).ne'
    have heq : (∏ l ∈ Finset.Icc 1 (k + 1), (hypergeomFactor α γ l : ℂ)) =
        (∏ l ∈ Finset.Icc 1 k, (hypergeomFactor α γ l : ℂ)) * (hypergeomFactor α γ (k + 1) : ℂ) :=
      Finset.prod_Icc_succ_top (Nat.succ_pos k) (fun l : ℕ ↦ (hypergeomFactor α γ l : ℂ))
    rw [heq, mul_inv, ← ih, eq_mul_inv_iff_mul_eq₀ hF_ne, mul_comm]
    exact hrec.symm

/-- Vertical polynomial growth bound for `gFun` on every compact vertical sub-strip
`σ₀ ≤ t.re ≤ σ₁` with `-1 < σ₀`:
`‖gFun α γ t‖ ≤ K * (1 + |t.im|) ^ (α / (1 - α))`. -/
theorem exists_norm_gFun_le_strip {α γ σ₀ σ₁ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    (hσ₀ : -1 < σ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℂ, σ₀ ≤ t.re → t.re ≤ σ₁ →
      ‖gFun α γ t‖ ≤ K * (1 + |t.im|) ^ (α / (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let p : ℝ := α / (1 - α)
  have hp : 0 ≤ p := div_nonneg hα0 h1α.le
  let ratio : ℕ → ℝ := fun J ↦ (∏ k ∈ Finset.Icc 1 J, hypergeomFactor α γ k) /
    ((1 - α) ^ (-(J : ℝ) * γ) * ((J : ℝ) + 1 + γ⁻¹) ^ (-p))
  have hratio_pos : ∀ J : ℕ, 0 < ratio J := fun J ↦
    div_pos (prod_Icc_one_hypergeomFactor_pos hα0 hα1 hγ J)
      (mul_pos (Real.rpow_pos_of_pos h1α _) (Real.rpow_pos_of_pos (by positivity) _))
  have hlim := tendsto_prod_hypergeomFactor_div_asymptotic hα0 hα1 hγ
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (asympProductConst α γ / 2)
    (half_pos (asympProductConst_pos α γ))
  let S₀ : Finset ℕ := Finset.range (N₀ + 1)
  have hS₀ : S₀.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
  let c : ℝ := min (asympProductConst α γ / 2) (S₀.inf' hS₀ ratio)
  have hc_pos : 0 < c := by
    dsimp [c]
    exact lt_min (half_pos (asympProductConst_pos α γ))
      ((Finset.lt_inf'_iff hS₀).mpr fun J _ ↦ hratio_pos J)
  have hc_le : ∀ J : ℕ, c ≤ ratio J := fun J ↦ by
    by_cases hJ : J ≤ N₀
    · exact (min_le_right _ _).trans
        (Finset.inf'_le ratio (Finset.mem_range.mpr (Nat.lt_succ_of_le hJ)))
    · have hd := hN₀ J (Nat.le_of_not_ge hJ)
      rw [Real.dist_eq, abs_lt] at hd
      dsimp [ratio, p]; rw [show -α / (1 - α) = -(α / (1 - α)) by ring] at hd
      exact (min_le_left _ _).trans (by linarith [hd.1])
  let M : ℝ := max |σ₀| |σ₁|
  have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  let C_pref : ℝ := max ((1 - α) ^ (γ * σ₀)) ((1 - α) ^ (γ * σ₁))
  let C_tail_exp : ℝ := 2 * α * (1 - α) ^ (-γ - 1)
  have hC_tail_nn : 0 ≤ C_tail_exp := mul_nonneg (mul_nonneg (by positivity) hα0)
    (Real.rpow_nonneg h1α.le _)
  let K_head : ℝ := c⁻¹ * (2 + 2 * ⌈M⌉₊ + 3 + γ⁻¹) ^ p
  refine ⟨C_pref * K_head * Real.exp C_tail_exp, by positivity, fun t ht₀ ht₁ ↦ ?_⟩
  have htre_abs : |t.re| ≤ M := abs_le.mpr
    ⟨by linarith [neg_abs_le σ₀, le_max_left |σ₀| |σ₁|],
     by linarith [le_abs_self σ₁, le_max_right |σ₀| |σ₁|]⟩
  let J : ℕ := ⌈|t.im|⌉₊ + 2 * ⌈M⌉₊ + 2
  have hJ_pos : 0 < J := by dsimp [J]; omega
  have hJ_ge_norm : ‖t‖ ≤ (J : ℝ) :=
    (Complex.norm_le_abs_re_add_abs_im t).trans (by
      have h1 : M + |t.im| ≤ (J : ℝ) := by
        dsimp [J]; push_cast; linarith [Nat.le_ceil |t.im|, Nat.le_ceil M]
      linarith)
  let f : ℕ → ℂ := gFunRatio α γ t
  have hJ_M_ge : 2 * |t.re| + 2 ≤ (J : ℝ) := by
    dsimp [J]; push_cast; linarith [Nat.le_ceil |t.re|, Nat.le_ceil M]
  have htail_mul : Multipliable (fun i : ℕ ↦ f (i + J)) :=
    multipliable_one_add_sub_one (summable_gFun_ratio_tail_of_le hα0 hα1 hγ t hJ_M_ge)
  have hsplit : (∏ j ∈ Finset.range J, f j) * (∏' i : ℕ, f (i + J)) = ∏' j : ℕ, f j :=
    tprod_nat_split htail_mul
  have hpref_bd : ‖((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * t)‖ ≤ C_pref := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos h1α, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact (Real.rpow_le_rpow_of_exponent_ge h1α (by linarith) (by nlinarith)).trans
      (le_max_left _ _)
  have hhead_bd : ‖∏ j ∈ Finset.range J, f j‖ ≤ K_head * (1 + |t.im|) ^ p := by
    have hnum_le : ‖∏ j ∈ Finset.range J, hypergeomFactorC α γ ((j + 1 : ℕ) + t)‖ ≤
        (1 - α) ^ (-(J : ℝ) * γ) := by
      rw [norm_prod]
      have hterm : ∀ j : ℕ, ‖hypergeomFactorC α γ ((j + 1 : ℕ) + t)‖ ≤ (1 - α) ^ (-γ) := fun j ↦
        norm_hypergeomFactorC_le hα0 hα1 hγ (by
          rw [add_re, natCast_re]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
      calc ∏ j ∈ Finset.range J, ‖hypergeomFactorC α γ ((j + 1 : ℕ) + t)‖
          ≤ ∏ _j ∈ Finset.range J, (1 - α) ^ (-γ) := by gcongr with j hj; exact hterm j
        _ = (1 - α) ^ (-(J : ℝ) * γ) := by
            rw [Finset.prod_const, Finset.card_range, ← Real.rpow_natCast ((1 - α) ^ (-γ)),
              ← Real.rpow_mul h1α.le]; congr 1; ring
    have hden_eq : ‖∏ j ∈ Finset.range J, (hypergeomFactor α γ (j + 1) : ℂ)‖ =
        ∏ k ∈ Finset.Icc 1 J, hypergeomFactor α γ k := by
      rw [norm_prod]
      trans ∏ j ∈ Finset.range J, hypergeomFactor α γ (j + 1)
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (hypergeomFactor_pos hα0 hα1 hγ (k + 1)).le]
      · exact (prod_Icc_one_eq_prod_range (hypergeomFactor α γ) J).symm
    have hden_ge : c * (1 - α) ^ (-(J : ℝ) * γ) * ((J : ℝ) + 1 + γ⁻¹) ^ (-p) ≤
        ∏ k ∈ Finset.Icc 1 J, hypergeomFactor α γ k := by
      have h := hc_le J; dsimp [ratio] at h
      rw [le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos h1α _)
        (Real.rpow_pos_of_pos (by positivity) _))] at h
      linarith
    have hprod_div : ‖∏ j ∈ Finset.range J, f j‖ ≤ c⁻¹ * ((J : ℝ) + 1 + γ⁻¹) ^ p := by
      have hf_fin : ∏ j ∈ Finset.range J, f j =
          (∏ j ∈ Finset.range J, hypergeomFactorC α γ ((j + 1 : ℕ) + t)) /
            ∏ j ∈ Finset.range J, (hypergeomFactor α γ (j + 1) : ℂ) := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ gFunRatio_eq α γ t j
      rw [hf_fin, norm_div, hden_eq]
      have hJ_pos' : 0 < (J : ℝ) + 1 + γ⁻¹ := by positivity
      calc ‖∏ j ∈ Finset.range J, hypergeomFactorC α γ ((j + 1 : ℕ) + t)‖ /
            (∏ k ∈ Finset.Icc 1 J, hypergeomFactor α γ k)
          ≤ (1 - α) ^ (-(J : ℝ) * γ) /
              (c * (1 - α) ^ (-(J : ℝ) * γ) * ((J : ℝ) + 1 + γ⁻¹) ^ (-p)) :=
            div_le_div₀ (Real.rpow_nonneg h1α.le _) hnum_le (by positivity) hden_ge
        _ = c⁻¹ * ((J : ℝ) + 1 + γ⁻¹) ^ p := by
            rw [Real.rpow_neg hJ_pos'.le]
            field_simp [hc_pos.ne', (Real.rpow_pos_of_pos h1α _).ne',
              (Real.rpow_pos_of_pos hJ_pos' _).ne']
    have hJ_le_mul : (J : ℝ) + 1 + γ⁻¹ ≤ (2 + 2 * ⌈M⌉₊ + 3 + γ⁻¹) * (1 + |t.im|) := by
      have h1 : (J : ℝ) + 1 + γ⁻¹ ≤ (|t.im| + 1) + 2 * ⌈M⌉₊ + 3 + γ⁻¹ := by
        dsimp [J]; push_cast; linarith [Nat.ceil_lt_add_one (abs_nonneg t.im)]
      have h1im : 1 ≤ 1 + |t.im| := le_add_of_nonneg_right (abs_nonneg _)
      have hM_nn : 0 ≤ (2 * ⌈M⌉₊ + 3 + γ⁻¹ : ℝ) := by positivity
      nlinarith
    calc ‖∏ j ∈ Finset.range J, f j‖
        ≤ c⁻¹ * ((J : ℝ) + 1 + γ⁻¹) ^ p := hprod_div
      _ ≤ c⁻¹ * ((2 + 2 * ⌈M⌉₊ + 3 + γ⁻¹) * (1 + |t.im|)) ^ p := by gcongr
      _ = K_head * (1 + |t.im|) ^ p := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; dsimp [K_head]; ring
  have htail_bd : ‖∏' i : ℕ, f (i + J)‖ ≤ Real.exp C_tail_exp := by
    let g : ℕ → ℂ := fun i ↦ f (i + J)
    have hterm_le : ∀ i : ℕ, ‖g i - 1‖ ≤
        C_tail_exp * (J : ℝ) * (1 / ((i + J : ℕ) : ℝ) - 1 / ((i + J + 1 : ℕ) : ℝ)) := by
      intro i
      have hiJ_re : (((i + J + 1 : ℕ) : ℝ)) / 2 ≤ ((i + J + 1 : ℕ) : ℝ) + t.re := by
        have hJ_M : 2 * |t.re| + 2 ≤ (J : ℝ) := by
          dsimp [J]; push_cast; linarith [Nat.le_ceil |t.re|, Nat.le_ceil M]
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) i, neg_abs_le t.re]
      have hre_pos : 0 < ((i + J + 1 : ℕ) : ℝ) + t.re := lt_of_lt_of_le (by positivity) hiJ_re
      have hbd := gFun_ratio_sub_one_norm_le hα0 hα1 hγ (t := t) (j := i + J)
        (by simpa using hre_pos)
      have hden : ((i + J : ℕ) : ℝ) * ((i + J + 1 : ℕ) : ℝ) / 2 ≤
          (((i + J : ℕ) : ℝ) + 1) * (((i + J + 1 : ℕ) : ℝ) + t.re) := by
        have hle1 : ((i + J : ℕ) : ℝ) ≤ ((i + J : ℕ) : ℝ) + 1 := by linarith
        have hden0 : ((i + J : ℕ) : ℝ) * (((i + J + 1 : ℕ) : ℝ) / 2) ≤
            (((i + J : ℕ) : ℝ) + 1) * (((i + J + 1 : ℕ) : ℝ) + t.re) :=
          mul_le_mul hle1 hiJ_re (by positivity) (by positivity)
        linarith
      have hJ_i_pos : (0 : ℝ) < (i + J : ℕ) := by exact_mod_cast (by omega : 0 < i + J)
      rw [show 1 / ((i + J : ℕ) : ℝ) - 1 / ((i + J + 1 : ℕ) : ℝ) =
          1 / (((i + J : ℕ) : ℝ) * ((i + J + 1 : ℕ) : ℝ)) by push_cast; field_simp; ring]
      have hgi : g i = hypergeomFactorC α γ ((i + J + 1 : ℕ) + t) /
          (hypergeomFactor α γ (i + J + 1) : ℂ) := gFunRatio_eq α γ t (i + J)
      have hiJ1_pos : (0 : ℝ) < ((i + J : ℕ) : ℝ) + 1 := by positivity
      calc ‖g i - 1‖
          ≤ α * (1 - α) ^ (-γ - 1) * ‖t‖ /
              ((((i + J : ℕ) : ℝ) + 1) * (((i + J + 1 : ℕ) : ℝ) + t.re)) := by
              rw [hgi]; exact hbd
        _ ≤ α * (1 - α) ^ (-γ - 1) * (J : ℝ) /
              ((((i + J : ℕ) : ℝ) + 1) * (((i + J + 1 : ℕ) : ℝ) + t.re)) :=
            div_le_div_of_nonneg_right (by gcongr) (mul_nonneg hiJ1_pos.le hre_pos.le)
        _ ≤ α * (1 - α) ^ (-γ - 1) * (J : ℝ) /
              (((i + J : ℕ) : ℝ) * ((i + J + 1 : ℕ) : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = C_tail_exp * (J : ℝ) * (1 / (((i + J : ℕ) : ℝ) * ((i + J + 1 : ℕ) : ℝ))) := by
            dsimp [C_tail_exp]; rw [div_div_eq_mul_div]; ring
    have hfin : ∀ N : ℕ, ‖∏ i ∈ Finset.range N, g i‖ ≤ Real.exp C_tail_exp := fun N ↦ by
      have hsum_tel : ∑ i ∈ Finset.range N,
          (1 / ((i + J : ℕ) : ℝ) - 1 / ((i + J + 1 : ℕ) : ℝ)) =
          1 / (J : ℝ) - 1 / ((N + J : ℕ) : ℝ) := by
        have ht := Finset.sum_range_sub' (fun k : ℕ ↦ (1 / ((k : ℝ) + (J : ℝ)))) N
        calc ∑ i ∈ Finset.range N, (1 / ((i + J : ℕ) : ℝ) - 1 / ((i + J + 1 : ℕ) : ℝ))
            = ∑ i ∈ Finset.range N,
                (1 / ((i : ℝ) + (J : ℝ)) - 1 / (((i + 1 : ℕ) : ℝ) + (J : ℝ))) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring_nf
          _ = 1 / ((0 : ℕ) + (J : ℝ)) - 1 / ((N : ℝ) + (J : ℝ)) := ht
          _ = 1 / (J : ℝ) - 1 / ((N + J : ℕ) : ℝ) := by push_cast; simp
      have hsum_le : ∑ i ∈ Finset.range N, ‖g i - 1‖ ≤ C_tail_exp := by
        calc ∑ i ∈ Finset.range N, ‖g i - 1‖
            ≤ ∑ i ∈ Finset.range N, C_tail_exp * (J : ℝ) *
                (1 / ((i + J : ℕ) : ℝ) - 1 / ((i + J + 1 : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = C_tail_exp * (J : ℝ) * (1 / (J : ℝ) - 1 / ((N + J : ℕ) : ℝ)) := by
              rw [← Finset.mul_sum, hsum_tel]
          _ ≤ C_tail_exp * (J : ℝ) * (1 / (J : ℝ)) :=
              mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
          _ = C_tail_exp := by field_simp [(Nat.cast_pos.mpr hJ_pos).ne']
      calc ‖∏ i ∈ Finset.range N, g i‖
          = ∏ i ∈ Finset.range N, ‖g i‖ := norm_prod _ _
        _ ≤ ∏ i ∈ Finset.range N, (1 + ‖g i - 1‖) := by
            gcongr with i hi
            exact (norm_add_le 1 (g i - 1)).trans' (by rw [add_sub_cancel]) |>.trans_eq
              (by rw [norm_one])
        _ ≤ ∏ i ∈ Finset.range N, Real.exp ‖g i - 1‖ := by
            gcongr with i hi
            simpa [add_comm] using Real.add_one_le_exp ‖g i - 1‖
        _ = Real.exp (∑ i ∈ Finset.range N, ‖g i - 1‖) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp C_tail_exp := Real.exp_le_exp.mpr hsum_le
    exact le_of_tendsto (continuous_norm.tendsto _ |>.comp htail_mul.hasProd.tendsto_prod_nat)
      (Eventually.of_forall hfin)
  have heq : (fun j : ℕ ↦ hypergeomFactorC α γ ((j + 1 : ℕ) + t) /
      (hypergeomFactor α γ (j + 1) : ℂ)) = f :=
    (funext (gFunRatio_eq α γ t)).symm
  rw [gFun_def, heq, ← hsplit, norm_mul, norm_mul]
  calc ‖((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * t)‖ * (‖∏ j ∈ Finset.range J, f j‖ * ‖∏' i : ℕ, f (i + J)‖)
      ≤ C_pref * (K_head * (1 + |t.im|) ^ p * Real.exp C_tail_exp) := by
        gcongr
    _ = C_pref * K_head * Real.exp C_tail_exp * (1 + |t.im|) ^ p := by ring

/-- Simple-pole divergence of `gFun α γ t` at `t = -1 - γ⁻¹` in the left half-plane `Re(t) < -1`
for `0 < α < 1` and `1 < γ`:
`(t - (-1 - γ⁻¹)) * gFun α γ t → -(α * γ⁻¹) * gFun α γ (-γ⁻¹) ≠ 0`, and hence
`‖gFun α γ t‖ → +∞` as `t → -1 - γ⁻¹` (`t ≠ -1 - γ⁻¹`). -/
theorem tendsto_gFun_pole_at_neg_one_sub_inv {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 1 < γ) :
    Tendsto (fun t : ℂ ↦ ‖gFun α γ t‖)
      (nhdsWithin (-1 - (γ : ℂ)⁻¹) {-1 - (γ : ℂ)⁻¹}ᶜ) atTop := by
  have hγ_pos : 0 < γ := by linarith
  have hγ_ne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_pos.ne'
  have hα : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  let t₀ : ℂ := -1 - (γ : ℂ)⁻¹
  let s₀ : ℂ := 2 + (γ : ℂ)
  have hpole := tendsto_sub_mul_sFactorC_pole (k := 0) hα hγ_pos
  simp only [Nat.cast_zero, add_zero, zero_add, pow_one, ascPochhammer_one, Polynomial.eval_X,
    Nat.factorial_one, Nat.cast_one, div_one, mul_one] at hpole
  let psiLin : ℂ → ℂ := fun t ↦ 1 - t * (γ : ℂ)
  have hφ_t₀ : psiLin t₀ = s₀ := by
    dsimp [psiLin, t₀, s₀]; field_simp [hγ_ne]; ring
  have hφ_tend : Tendsto psiLin (nhdsWithin t₀ {t₀}ᶜ) (nhdsWithin s₀ {s₀}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous psiLin := continuous_const.sub (continuous_id.mul continuous_const)
      have htend : Tendsto psiLin (𝓝 t₀) (𝓝 s₀) := by
        rw [← hφ_t₀]; exact hc.continuousAt.tendsto
      exact htend.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
      intro h0; apply ht
      have h1 : psiLin t = psiLin t₀ := by rw [h0, hφ_t₀]
      dsimp [psiLin] at h1
      exact mul_right_cancel₀ hγ_ne (by linear_combination -h1)
  have hcomp := hpole.comp hφ_tend
  have hF_res : Tendsto (fun t : ℂ ↦ (t - t₀) * hypergeomFactorC α γ (t + 1))
      (nhdsWithin t₀ {t₀}ᶜ) (𝓝 (-((α : ℂ) * ((γ : ℂ) * (γ : ℂ)⁻¹)))) := by
    have hmul := hcomp.const_mul (-(γ : ℂ)⁻¹)
    rw [show -(γ : ℂ)⁻¹ * ((α : ℂ) * (γ : ℂ)) = -((α : ℂ) * ((γ : ℂ) * (γ : ℂ)⁻¹)) by ring]
      at hmul
    refine hmul.congr fun t ↦ ?_
    dsimp only [Function.comp_apply, psiLin]
    rw [hypergeomFactorC_eq_sFactorC]
    have harg : 1 - (t + 1 - 1) * (γ : ℂ) = 1 - t * (γ : ℂ) := by ring
    have hlin : -(γ : ℂ)⁻¹ * (1 - t * (γ : ℂ) - (2 + (γ : ℂ))) = t - t₀ := by
      dsimp [t₀]; field_simp [hγ_ne]; ring
    rw [harg, ← mul_assoc, hlin]
  have ht1_re : -1 < (t₀ + 1).re := by
    have hinv_lt : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
    have hre : (t₀ + 1).re = -γ⁻¹ := by
      rw [show t₀ + 1 = -((γ⁻¹ : ℝ) : ℂ) by dsimp [t₀]; push_cast; ring,
        Complex.neg_re, Complex.ofReal_re]
    linarith
  have hg_cont : ContinuousAt (fun t : ℂ ↦ gFun α γ (t + 1)) t₀ := by
    have hdiff := (differentiableOn_gFun hα0.le hα1 hγ_pos).continuousOn.continuousAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ht1_re)
    have hadd : ContinuousAt (fun t : ℂ ↦ t + (1 : ℂ)) t₀ :=
      (continuous_id.add (continuous_const (y := (1 : ℂ)))).continuousAt
    exact ContinuousAt.comp (g := fun t : ℂ ↦ gFun α γ t) (f := fun t : ℂ ↦ t + (1 : ℂ))
      hdiff hadd
  have hg_ne : gFun α γ (t₀ + 1) ≠ 0 := gFun_ne_zero hα0.le hα1 hγ_pos ht1_re
  have hprod_res : Tendsto (fun t : ℂ ↦ (t - t₀) * gFun α γ t)
      (nhdsWithin t₀ {t₀}ᶜ)
      (𝓝 (-((α : ℂ) * ((γ : ℂ) * (γ : ℂ)⁻¹)) * gFun α γ (t₀ + 1))) := by
    refine (hF_res.mul (hg_cont.tendsto.mono_left nhdsWithin_le_nhds)).congr fun t ↦ ?_
    rw [gFun_eq_hypergeomFactorC_mul hα0.le hα1 hγ_pos t]; ring
  have hres_ne : -((α : ℂ) * ((γ : ℂ) * (γ : ℂ)⁻¹)) * gFun α γ (t₀ + 1) ≠ 0 := by
    rw [mul_inv_cancel₀ hγ_ne, mul_one]
    exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hα0.ne')) hg_ne
  have hnorm_res : Tendsto (fun t : ℂ ↦ ‖(t - t₀) * gFun α γ t‖)
      (nhdsWithin t₀ {t₀}ᶜ)
      (𝓝 ‖-((α : ℂ) * ((γ : ℂ) * (γ : ℂ)⁻¹)) * gFun α γ (t₀ + 1)‖) :=
    continuous_norm.continuousAt.tendsto.comp hprod_res
  have hsub_zero : Tendsto (fun t : ℂ ↦ ‖t - t₀‖) (nhdsWithin t₀ {t₀}ᶜ) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun t : ℂ ↦ ‖t - t₀‖ :=
        continuous_norm.comp (continuous_id.sub continuous_const)
      have htend : Tendsto (fun t : ℂ ↦ ‖t - t₀‖) (𝓝 t₀) (𝓝 0) := by
        have ht0 := hc.continuousAt (x := t₀) |>.tendsto
        simpa only [sub_self, norm_zero] using ht0
      exact htend.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact norm_pos_iff.mpr (sub_ne_zero.mpr ht)
  have hdiv : Tendsto (fun t : ℂ ↦ ‖(t - t₀) * gFun α γ t‖ * ‖t - t₀‖⁻¹)
      (nhdsWithin t₀ {t₀}ᶜ) atTop :=
    Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr hres_ne) hnorm_res
      (tendsto_inv_nhdsGT_zero.comp hsub_zero)
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : ‖t - t₀‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr ht)).ne'
  rw [norm_mul, mul_comm ‖t - t₀‖, mul_assoc, mul_inv_cancel₀ hne, mul_one]

private lemma ascPochhammer_ofReal_local (r : ℝ) (n : ℕ) :
    Complex.ofReal ((ascPochhammer ℝ n).eval r) = (ascPochhammer ℂ n).eval (r : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih,
      Complex.ofReal_add, Complex.ofReal_natCast]

private lemma ascPochhammer_eval_pos_local {γ : ℝ} (hγ : 0 < γ) (l : ℕ) :
    0 < (ascPochhammer ℝ l).eval γ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) l])

/-- Counterexample to the unrestricted plane bound
`‖gFun α γ t‖ ≤ (1 - α)^(-γ) * cosh(π Im t)^(1/2)` at `α = 1 / 2`, `γ = 1 / 2`,
`t = -3 + 1 / 50`. -/
theorem not_norm_gFun_le_on_plane :
    ¬ ∀ (α γ : ℝ), 0 < α → α < 1 → 0 < γ → ∀ t : ℂ,
      ‖gFun α γ t‖ ≤ (1 - α) ^ (-γ) * (Real.cosh (Real.pi * t.im)) ^ (1 / 2 : ℝ) := by
  intro hall
  have hspec := hall (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    ((-3 + 1 / 50 : ℝ) : ℂ)
  have hα : |(1 / 2 : ℝ)| < 1 := by norm_num
  have h12_pos : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h12_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have hγ_pos : (0 : ℝ) < 1 / 2 := by norm_num
  let t0 : ℂ := ((-3 + 1 / 50 : ℝ) : ℂ)
  let t1 : ℂ := ((-2 + 1 / 50 : ℝ) : ℂ)
  let t2 : ℂ := ((-1 + 1 / 50 : ℝ) : ℂ)
  let t3 : ℂ := ((1 / 50 : ℝ) : ℂ)
  have hg_eq : gFun (1 / 2) (1 / 2) t0 =
      hypergeomFactorC (1 / 2) (1 / 2) t1 * hypergeomFactorC (1 / 2) (1 / 2) t2 *
        hypergeomFactorC (1 / 2) (1 / 2) t3 * gFun (1 / 2) (1 / 2) t3 := by
    have s0 := gFun_eq_hypergeomFactorC_mul h12_pos h12_lt hγ_pos t0
    have s1 := gFun_eq_hypergeomFactorC_mul h12_pos h12_lt hγ_pos t1
    have s2 := gFun_eq_hypergeomFactorC_mul h12_pos h12_lt hγ_pos t2
    rw [show t0 + 1 = t1 by dsimp [t0, t1]; push_cast; ring] at s0
    rw [show t1 + 1 = t2 by dsimp [t1, t2]; push_cast; ring] at s1
    rw [show t2 + 1 = t3 by dsimp [t2, t3]; push_cast; ring] at s2
    rw [s0, s1, s2]; ring
  have hre_sum : ∀ x : ℝ, (∀ l : ℕ, x * (1 / 2 : ℝ) + l ≠ 0) →
      HasSum (fun l : ℕ ↦ (1 / 2 : ℝ) ^ l *
          ((ascPochhammer ℝ l).eval (1 / 2) / (l.factorial : ℝ)) *
          (x * (1 / 2) / (x * (1 / 2) + l)))
        (hypergeomFactorC (1 / 2) (1 / 2) (x : ℂ)).re := by
    intro x hx
    have hxC : ∀ l : ℕ, (x : ℂ) * ((1 / 2 : ℝ) : ℂ) + l ≠ 0 := fun l h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, natCast_re, zero_re]
        at hre
      exact hx l hre
    refine (Complex.hasSum_re (hasSum_hypergeomFactorC (γ := 1 / 2) hα hxC)).congr_fun fun l ↦ ?_
    have heq : ((1 / 2 : ℝ) : ℂ) ^ l *
        ((ascPochhammer ℂ l).eval ((1 / 2 : ℝ) : ℂ) / (l.factorial : ℂ)) *
        ((x : ℂ) * ((1 / 2 : ℝ) : ℂ) / ((x : ℂ) * ((1 / 2 : ℝ) : ℂ) + l)) =
        (((1 / 2 : ℝ) ^ l * ((ascPochhammer ℝ l).eval (1 / 2) / (l.factorial : ℝ)) *
          (x * (1 / 2) / (x * (1 / 2) + l)) : ℝ) : ℂ) := by
      rw [← ascPochhammer_ofReal_local]; push_cast; rfl
    rw [heq, Complex.ofReal_re]
  have hb1 : (20 : ℝ) ≤ ‖hypergeomFactorC (1 / 2) (1 / 2) t1‖ := by
    have hx1 : ∀ l : ℕ, (-2 + 1 / 50 : ℝ) * (1 / 2) + l ≠ 0 := fun l ↦ by
      rcases l with _ | _ | m
      · norm_num
      · norm_num
      · push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hs := hre_sum (-2 + 1 / 50) hx1
    have hsplit : (hypergeomFactorC (1 / 2) (1 / 2) t1).re =
        (∑ l ∈ Finset.range 2, (1 / 2 : ℝ) ^ l *
          ((ascPochhammer ℝ l).eval (1 / 2) / (l.factorial : ℝ)) *
          ((-2 + 1 / 50) * (1 / 2) / ((-2 + 1 / 50) * (1 / 2) + l))) +
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) *
          ((ascPochhammer ℝ (k + 2)).eval (1 / 2) / ((k + 2).factorial : ℝ)) *
          ((-2 + 1 / 50) * (1 / 2) / ((-2 + 1 / 50) * (1 / 2) + (k + 2 : ℕ))) := by
      rw [← hs.tsum_eq]; exact (hs.summable.sum_add_tsum_nat_add 2).symm
    have htail_nonpos : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) *
        ((ascPochhammer ℝ (k + 2)).eval (1 / 2) / ((k + 2).factorial : ℝ)) *
        ((-2 + 1 / 50) * (1 / 2) / ((-2 + 1 / 50) * (1 / 2) + (k + 2 : ℕ))) ≤ 0 := by
      refine tsum_nonpos fun k ↦ ?_
      have hfac := div_nonneg (ascPochhammer_eval_pos_local hγ_pos (k + 2)).le
        (Nat.cast_nonneg ((k + 2).factorial))
      have hden : (0 : ℝ) < (-2 + 1 / 50) * (1 / 2) + ((k + 2 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) hfac)
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le)
    have hsum2 : ∑ l ∈ Finset.range 2, (1 / 2 : ℝ) ^ l *
        ((ascPochhammer ℝ l).eval (1 / 2) / (l.factorial : ℝ)) *
        ((-2 + 1 / 50) * (1 / 2) / ((-2 + 1 / 50) * (1 / 2) + l)) ≤ -20 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero,
        Nat.cast_one, div_one, one_mul, Nat.cast_zero, add_zero, pow_one, ascPochhammer_one,
        Polynomial.eval_X, Nat.factorial_one]
      rw [div_self (by norm_num)]; norm_num
    have hre_le : (hypergeomFactorC (1 / 2) (1 / 2) t1).re ≤ -20 := by linarith
    exact (by linarith : (20 : ℝ) ≤ -(hypergeomFactorC (1 / 2) (1 / 2) t1).re).trans
      ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  have hb2 : (1 / 2 : ℝ) ≤ ‖hypergeomFactorC (1 / 2) (1 / 2) t2‖ := by
    have hx2 : ∀ l : ℕ, (-1 + 1 / 50 : ℝ) * (1 / 2) + l ≠ 0 := fun l ↦ by
      rcases l with _ | m
      · norm_num
      · push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hs := hre_sum (-1 + 1 / 50) hx2
    have hS2 := hasSum_ascPochhammer_div_factorial_mul_pow (α := 1 / 2) (γ := 1 / 2) hα
    have hsplit_g : (hypergeomFactorC (1 / 2) (1 / 2) t2).re = 1 +
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
          ((ascPochhammer ℝ (k + 1)).eval (1 / 2) / ((k + 1).factorial : ℝ)) *
          ((-1 + 1 / 50) * (1 / 2) / ((-1 + 1 / 50) * (1 / 2) + (k + 1 : ℕ))) := by
      rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add 1, Finset.sum_range_one]
      simp only [pow_zero, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero,
        Nat.cast_one, div_one, one_mul, Nat.cast_zero, add_zero]
      rw [div_self (by norm_num : (-1 + 1 / 50 : ℝ) * (1 / 2) ≠ 0)]
    have hsplit_s : (1 - (1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) = 1 +
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
          ((ascPochhammer ℝ (k + 1)).eval (1 / 2) / ((k + 1).factorial : ℝ)) := by
      rw [← hS2.tsum_eq, ← hS2.summable.sum_add_tsum_nat_add 1, Finset.sum_range_one]; simp
    have htail_ge : -(∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
        ((ascPochhammer ℝ (k + 1)).eval (1 / 2) / ((k + 1).factorial : ℝ))) ≤
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
          ((ascPochhammer ℝ (k + 1)).eval (1 / 2) / ((k + 1).factorial : ℝ)) *
          ((-1 + 1 / 50) * (1 / 2) / ((-1 + 1 / 50) * (1 / 2) + (k + 1 : ℕ))) := by
      rw [← tsum_neg]
      refine ((summable_nat_add_iff 1).mpr hS2.summable).neg.tsum_le_tsum (fun k ↦ ?_)
        ((summable_nat_add_iff 1).mpr hs.summable)
      have hfac : 0 ≤ (ascPochhammer ℝ (k + 1)).eval (1 / 2) / (((k + 1).factorial : ℕ) : ℝ) :=
        div_nonneg (ascPochhammer_eval_pos_local hγ_pos (k + 1)).le (Nat.cast_nonneg _)
      have hden : (0 : ℝ) < (-1 + 1 / 50) * (1 / 2) + ((k + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hq : -1 ≤ (-1 + 1 / 50 : ℝ) * (1 / 2) /
          ((-1 + 1 / 50) * (1 / 2) + ((k + 1 : ℕ) : ℝ)) := by
        rw [le_div_iff₀ hden]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
      linarith [mul_le_mul_of_nonneg_left hq (mul_nonneg hpow_nn hfac)]
    have hsqrt2 : (1 - (1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) < 3 / 2 := by
      rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, inv_inv]
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hre_ge : 1 / 2 ≤ (hypergeomFactorC (1 / 2) (1 / 2) t2).re := by
      linarith [hsplit_g, hsplit_s, htail_ge, hsqrt2]
    exact hre_ge.trans (Complex.re_le_norm _)
  have hb3 : (1 : ℝ) ≤ ‖hypergeomFactorC (1 / 2) (1 / 2) t3‖ :=
    (one_le_re_hypergeomFactorC h12_pos h12_lt hγ_pos (u := t3) (by simp [t3])).trans
      (Complex.re_le_norm _)
  have hb4 : (1 / 2 : ℝ) ≤ ‖gFun (1 / 2) (1 / 2) t3‖ := by
    have hg_mul := (multipliable_gFun_ratio h12_pos h12_lt hγ_pos t3).hasProd
    have hfactor_ge : ∀ j : ℕ, 1 ≤ (hypergeomFactorC (1 / 2) (1 / 2) ((j + 1 : ℕ) + t3) /
        (hypergeomFactor (1 / 2) (1 / 2) (j + 1) : ℂ)).re := fun j ↦ by
      have hs1 := hre_sum ((j + 1 : ℕ) + 1 / 50 : ℝ) (fun l ↦ by positivity)
      have hs0 := hre_sum ((j + 1 : ℕ) : ℝ) (fun l ↦ by positivity)
      have hF_pos := hypergeomFactor_pos h12_pos h12_lt hγ_pos (j + 1)
      have hrew : ((j + 1 : ℕ) + t3) = (((((j + 1 : ℕ) : ℝ) + 1 / 50) : ℝ) : ℂ) := by
        dsimp [t3]; push_cast; ring
      rw [hrew, Complex.div_ofReal_re, one_le_div hF_pos, ← hs1.tsum_eq]
      have heq0 : hypergeomFactor (1 / 2) (1 / 2) (j + 1) =
          (hypergeomFactorC (1 / 2) (1 / 2) (((j + 1 : ℕ) : ℝ) : ℂ)).re := by
        have hc := hypergeomFactorC_natCast (1 / 2) (1 / 2) (j + 1)
        rw [← Complex.ofReal_natCast] at hc; rw [hc, Complex.ofReal_re]
      rw [heq0, ← hs0.tsum_eq]
      refine hs0.summable.tsum_le_tsum (fun l ↦ ?_) hs1.summable
      have hfac : (0 : ℝ) ≤ (ascPochhammer ℝ l).eval (1 / 2) / (l.factorial : ℝ) :=
        div_nonneg (ascPochhammer_eval_pos_local hγ_pos l).le (Nat.cast_nonneg l.factorial)
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) hfac)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      push_cast; nlinarith
    have hprod_ge : 1 ≤ ‖∏' j : ℕ, (hypergeomFactorC (1 / 2) (1 / 2) ((j + 1 : ℕ) + t3) /
        (hypergeomFactor (1 / 2) (1 / 2) (j + 1) : ℂ))‖ := by
      refine ge_of_tendsto (continuous_norm.tendsto _ |>.comp hg_mul.tendsto_prod_nat)
        (Eventually.of_forall fun N ↦ ?_)
      rw [Function.comp_apply, norm_prod]
      exact Finset.one_le_prod₀ fun j _ ↦ (hfactor_ge j).trans (Complex.re_le_norm _)
    have hpref_ge : (1 / 2 : ℝ) ≤ ‖((1 - 1 / 2 : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℂ) * t3)‖ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      have hre_eq : (((1 / 2 : ℝ) : ℂ) * t3).re = 1 / 100 := by dsimp [t3]; norm_num
      rw [hre_eq, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
      exact (Real.rpow_one (1 / 2 : ℝ)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (1 / 100 : ℝ) ≤ 1))
    rw [gFun_def, norm_mul]
    calc (1 / 2 : ℝ) = (1 / 2) * 1 := (mul_one _).symm
      _ ≤ ‖((1 - 1 / 2 : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℂ) * t3)‖ *
          ‖∏' j : ℕ, (hypergeomFactorC (1 / 2) (1 / 2) ((j + 1 : ℕ) + t3) /
            (hypergeomFactor (1 / 2) (1 / 2) (j + 1) : ℂ))‖ :=
          mul_le_mul hpref_ge hprod_ge zero_le_one (norm_nonneg _)
  have hbig : (5 : ℝ) ≤ ‖gFun (1 / 2) (1 / 2) ((-3 + 1 / 50 : ℝ) : ℂ)‖ := by
    change (5 : ℝ) ≤ ‖gFun (1 / 2) (1 / 2) t0‖
    rw [hg_eq, norm_mul, norm_mul, norm_mul,
      ← show (20 : ℝ) * (1 / 2) * 1 * (1 / 2) = 5 by norm_num]
    exact mul_le_mul (mul_le_mul (mul_le_mul hb1 hb2 (by norm_num) (norm_nonneg _)) hb3
      zero_le_one (by positivity)) hb4 (by norm_num) (by positivity)
  have hrhs : (1 - (1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
      (Real.cosh (Real.pi * (((-3 + 1 / 50 : ℝ) : ℂ)).im)) ^ (1 / 2 : ℝ) < 5 := by
    simp only [Complex.ofReal_im, mul_zero, Real.cosh_zero, Real.one_rpow, mul_one]
    rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, inv_inv]
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end InterpolatingG

end Papers.arxiv_2306_10655
