/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amol Sasane, "On a Banach algebra of entire
   functions with a weighted Hadamard multiplication", arXiv:2303.05316,
   https://arxiv.org/abs/2303.05316, DOI: https://doi.org/10.1016/j.jmaa.2023.128000. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Bezout

/-!
# The Banach Algebra $\mathcal{A}(\mathbf{p})$ of Entire Functions with Weighted Hadamard Product

This module formalizes the foundational objects and cited background properties `(R1)`–`(R5)`
for the complex commutative unital Banach algebra $\mathcal{A}(\mathbf{p})$ of entire functions
with a weighted Hadamard multiplication, following Section 1 of Amol Sasane,
*On a Banach algebra of entire functions with a weighted Hadamard multiplication*
(`arXiv:2303.05316`, `6Entire_BA.tex`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_05316`.

* `EntireWeight`, `EntireWeight.ne_zero`, `EntireWeight.nonneg`,
  `EntireWeight.inv_mul_pow_tendsto_zero`, `EntireWeight.summable_inv_mul_pow`,
  `EntireWeight.summable_inv_mul_complex_pow`: weight sequences
  $\mathbf{p} : \mathbb{N} \to (0, \infty)$ satisfying
  $\lim_{n \to \infty} \mathbf{p}(n)^{1/n} = \infty$.
* `factorialWeight`, `shiftedFactorialWeight`, `two_le_shiftedFactorialWeight`,
  `shiftedFactorialWeight_weight_ne_one`: concrete factorial weight witnesses
  $\mathbf{p}_*(n) = n!$ and $n \mapsto (n + 2)!$.
* `EntireHadamardAlgebra` (scoped notation `𝒜` in `Papers.arxiv_2303_05316`): entire
  functions $f : \mathbb{C} \to \mathbb{C}$ with $\widehat{f}(n) = O(\mathbf{p}(n)^{-1})$,
  equipped with `FunLike`, `AnalyticAt`, `Differentiable`, the Taylor coefficient linear map
  `coeff`, `ofSeq`, `monomial`, the unit
  $\varepsilon(z) = \sum_{n=0}^\infty \mathbf{p}(n)^{-1} z^n$, weighted Hadamard
  multiplication, complete complex/real Banach algebra instances, infinite dimension
  (`not_finite_module`), coordinate characters `charAlgHom`, and semisimplicity
  (`jacobson_eq_bot`).
* `EntireHadamardAlgebra.dvd_iff_exists_bound`,
  `EntireHadamardAlgebra.isUnit_iff_exists_pos_lower_bound` (`(R1)`):
  coefficient-domination characterizations of divisibility and invertibility.
* `EntireHadamardAlgebra.gcdFin`, `coeff_gcdFin`, `gcdFin_dvd`, `dvd_gcdFin`
  (`(R2)`): finite greatest common divisors via coefficientwise nonnegative maxima.
* `EntireHadamardAlgebra.mem_ideal_span_fin_iff` (`(R3)`): membership criterion
  for finitely generated ideals.
* `EntireHadamardAlgebra.instIsBezout` (`(R4)`): Bézout ring instance on
  $\mathcal{A}(\mathbf{p})$.
* `EntireHadamardAlgebra.fixedIdeal`, `EntireHadamardAlgebra.IsFixedIdeal`,
  `isFixedIdeal_fixedIdeal`, `isMaximal_fixedIdeal`,
  `eq_fixedIdeal_of_isFixedIdeal_of_isMaximal` (`(R5)`): fixed ideals
  and classification of fixed maximal ideals.

## Source correspondence

* `6Entire_BA.tex` (`\section{Introduction}`, lines 211–300):
  - Definition of $\mathcal{A}(\mathbf{p})$: `EntireWeight`, `EntireHadamardAlgebra`,
    `EntireHadamardAlgebra.coeff`, `EntireHadamardAlgebra.instNormedCommRing`,
    `EntireHadamardAlgebra.instNormedAlgebraComplex`,
    `EntireHadamardAlgebra.instCompleteSpace`.
  - Equation `\label{identity_element}` and $\mathbf{p}_*(n) = n!$:
    `EntireHadamardAlgebra.instCommRing`, `EntireHadamardAlgebra.one_apply`,
    `EntireHadamardAlgebra.coeff_one`, `factorialWeight`,
    `EntireHadamardAlgebra.one_factorialWeight_apply`.
  - `(R1)`: `EntireHadamardAlgebra.dvd_iff_exists_bound`,
    `EntireHadamardAlgebra.isUnit_iff_exists_pos_lower_bound`.
  - `(R2)`: `EntireHadamardAlgebra.gcdFin`, `EntireHadamardAlgebra.coeff_gcdFin`,
    `EntireHadamardAlgebra.gcdFin_dvd`, `EntireHadamardAlgebra.dvd_gcdFin`.
  - `(R3)`: `EntireHadamardAlgebra.mem_ideal_span_fin_iff`.
  - `(R4)`: `EntireHadamardAlgebra.instIsBezout`.
  - `(R5)`: `EntireHadamardAlgebra.fixedIdeal`,
    `EntireHadamardAlgebra.IsFixedIdeal`, `EntireHadamardAlgebra.isFixedIdeal_fixedIdeal`,
    `EntireHadamardAlgebra.isMaximal_fixedIdeal`,
    `EntireHadamardAlgebra.eq_fixedIdeal_of_isFixedIdeal_of_isMaximal`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped Nat NNReal

namespace Papers.arxiv_2303_05316

/-! ### Weight sequences for $\mathcal{A}(\mathbf{p})$ -/

/-- A weight sequence $\mathbf{p} : \mathbb{N} \to (0, \infty)$ satisfying
$\lim_{n \to \infty} \mathbf{p}(n)^{1/n} = \infty$. -/
@[ext]
structure EntireWeight where
  /-- The underlying sequence of positive real weights. -/
  weight : ℕ → ℝ
  /-- Every entry $\mathbf{p}(n)$ is strictly positive. -/
  pos : ∀ n : ℕ, 0 < weight n
  /-- The root growth condition $\lim_{n \to \infty} \mathbf{p}(n)^{1/n} = \infty$. -/
  tendsto_root :
    Filter.Tendsto (fun n : ℕ ↦ (weight n) ^ (1 / (n : ℝ))) Filter.atTop Filter.atTop

namespace EntireWeight

/-- Every weight value `p.weight n` is nonzero. -/
theorem ne_zero (p : EntireWeight) (n : ℕ) : p.weight n ≠ 0 :=
  (p.pos n).ne'

/-- Every weight value `p.weight n` is nonnegative. -/
theorem nonneg (p : EntireWeight) (n : ℕ) : 0 ≤ p.weight n :=
  (p.pos n).le

private theorem eventually_inv_mul_pow_le_half_pow (p : EntireWeight) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, (p.weight n)⁻¹ * |r| ^ n ≤ (1 / 2 : ℝ) ^ n := by
  have hge : ∀ᶠ n : ℕ in atTop, 2 * |r| ≤ (p.weight n) ^ (1 / (n : ℝ)) :=
    p.tendsto_root.eventually_ge_atTop (2 * |r|)
  filter_upwards [hge, eventually_ge_atTop 1] with n hn h1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h1
  have hpow : (2 * |r|) ^ n ≤ p.weight n := calc
    (2 * |r|) ^ n ≤ ((p.weight n) ^ (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) hn n
    _ = (p.weight n) ^ ((1 / (n : ℝ)) * (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (p.nonneg n)]
    _ = p.weight n := by rw [one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hmul : (2 : ℝ) ^ n * |r| ^ n ≤ p.weight n := by simpa [mul_pow] using hpow
  have hpos_w : 0 < p.weight n := p.pos n
  have hpos_two : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc
    (p.weight n)⁻¹ * |r| ^ n
        = (p.weight n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * |r| ^ n) := by
          field_simp [hpos_w.ne', hpos_two.ne']
    _ ≤ (p.weight n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * p.weight n := by gcongr
    _ = (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow]; field_simp [hpos_w.ne', hpos_two.ne']

/-- For any real radius `r`, `(p.weight n)⁻¹ * |r| ^ n` is summable over `n : ℕ`. -/
theorem summable_inv_mul_pow (p : EntireWeight) (r : ℝ) :
    Summable fun n : ℕ ↦ (p.weight n)⁻¹ * |r| ^ n := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)
    summable_geometric_two ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [p.eventually_inv_mul_pow_le_half_pow r] with n hn
  have hnonneg : 0 ≤ (p.weight n)⁻¹ * |r| ^ n := by have := p.nonneg n; positivity
  simpa [Real.norm_of_nonneg hnonneg] using hn

/-- For any real radius `r`, `(p.weight n)⁻¹ * |r| ^ n` tends to `0` as `n → ∞`. -/
theorem inv_mul_pow_tendsto_zero (p : EntireWeight) (r : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (p.weight n)⁻¹ * |r| ^ n) Filter.atTop (𝓝 0) :=
  (p.summable_inv_mul_pow r).tendsto_atTop_zero

/-- For any complex number `z`, `(p.weight n : ℂ)⁻¹ * z ^ n` is summable over `n : ℕ`. -/
theorem summable_inv_mul_complex_pow (p : EntireWeight) (z : ℂ) :
    Summable fun n : ℕ ↦ (p.weight n : ℂ)⁻¹ * z ^ n := by
  refine (p.summable_inv_mul_pow ‖z‖).of_norm_bounded fun n ↦ ?_
  simp [norm_inv, Complex.norm_real, Real.norm_of_nonneg (p.nonneg n)]

end EntireWeight

private theorem factorial_eq_prod_range (k : ℕ) :
    k ! = ∏ i ∈ Finset.range k, (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ, mul_comm]

private theorem nat_pow_le_factorial_sq (n : ℕ) : n ^ n ≤ (n !) ^ 2 := by
  have h1 : n ! = ∏ i ∈ Finset.range n, (i + 1) := factorial_eq_prod_range n
  have h2 : n ! = ∏ i ∈ Finset.range n, (n - i) := by
    rw [h1, ← Finset.prod_range_reflect (fun i ↦ i + 1) n]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hilt : i < n := Finset.mem_range.mp hi
    omega
  have hsq : (n !) ^ 2 = ∏ i ∈ Finset.range n, (i + 1) * (n - i) := by
    rw [sq, congrArg₂ (· * ·) h1 h2, ← Finset.prod_mul_distrib]
  have hpow : n ^ n = ∏ _i ∈ Finset.range n, n := by rw [Finset.prod_const, Finset.card_range]
  rw [hsq, hpow]
  refine Finset.prod_le_prod fun i hi ↦ ?_
  have hilt : i < n := Finset.mem_range.mp hi
  have himul : i ≤ i * (n - i) := Nat.le_mul_of_pos_right i (Nat.sub_pos_of_lt hilt)
  calc
    n = i + (n - i) := (Nat.add_sub_cancel' hilt.le).symm
    _ ≤ i * (n - i) + (n - i) := Nat.add_le_add_right himul (n - i)
    _ = (i + 1) * (n - i) := by ring

/-- The classical factorial weight $\mathbf{p}_*(n) = n!$. -/
def factorialWeight : EntireWeight where
  weight n := (n ! : ℝ)
  pos n := Nat.cast_pos.mpr (Nat.factorial_pos n)
  tendsto_root := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ hsqrt
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle : (n : ℝ) ^ n ≤ ((n ! : ℝ)) ^ 2 := by exact_mod_cast nat_pow_le_factorial_sq n
    have h2n_ne : 2 * n ≠ 0 := by omega
    rw [Real.sqrt_eq_rpow]
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) h2n_ne).mp ?_
    have hpow_l : (1 / 2 : ℝ) * ((2 * n : ℕ) : ℝ) = n := by push_cast; ring
    have hpow_r : (1 / (n : ℝ)) * ((2 * n : ℕ) : ℝ) = 2 := by
      push_cast; field_simp [hn_pos.ne']
    calc
      ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * n)
          = (n : ℝ) ^ ((1 / 2 : ℝ) * ((2 * n : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (Nat.cast_nonneg n)]
      _ = (n : ℝ) ^ n := by rw [hpow_l, Real.rpow_natCast]
      _ ≤ (n ! : ℝ) ^ 2 := hle
      _ = (n ! : ℝ) ^ ((1 / (n : ℝ)) * ((2 * n : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, hpow_r]; norm_num
      _ = ((n ! : ℝ) ^ (1 / (n : ℝ))) ^ (2 * n) := by
        rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]

/-- Evaluation of `factorialWeight.weight` at `n`. -/
@[simp]
theorem factorialWeight_weight (n : ℕ) : factorialWeight.weight n = (n ! : ℝ) := rfl

/-- The shifted factorial weight $n \mapsto (n + 2)!$, which satisfies $\mathbf{p}(n) \ge 2$
and $\mathbf{p}(n) \neq 1$ for every $n \in \mathbb{N}$. -/
def shiftedFactorialWeight : EntireWeight where
  weight n := ((n + 2)! : ℝ)
  pos n := Nat.cast_pos.mpr (Nat.factorial_pos (n + 2))
  tendsto_root := by
    refine tendsto_atTop_mono' atTop ?_ factorialWeight.tendsto_root
    filter_upwards [eventually_ge_atTop 1] with n _
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by positivity)
    rw [factorialWeight_weight]
    exact_mod_cast Nat.factorial_le (by omega : n ≤ n + 2)

/-- Evaluation of `shiftedFactorialWeight.weight` at `n`. -/
@[simp]
theorem shiftedFactorialWeight_weight (n : ℕ) :
    shiftedFactorialWeight.weight n = ((n + 2)! : ℝ) := rfl

/-- Every entry of `shiftedFactorialWeight` is at least `2`. -/
theorem two_le_shiftedFactorialWeight (n : ℕ) : 2 ≤ shiftedFactorialWeight.weight n := by
  have hr : ((2 ! : ℕ) : ℝ) ≤ ((n + 2)! : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  simpa using hr

/-- Every entry of `shiftedFactorialWeight` is distinct from `1`. -/
theorem shiftedFactorialWeight_weight_ne_one (n : ℕ) :
    shiftedFactorialWeight.weight n ≠ 1 := by
  linarith [two_le_shiftedFactorialWeight n]

/-! ### The Banach algebra $\mathcal{A}(\mathbf{p})$ of entire functions -/

/-- The algebra $\mathcal{A}(\mathbf{p})$ of entire functions $f : \mathbb{C} \to \mathbb{C}$
whose Taylor coefficients satisfy $a_n = O(\mathbf{p}(n)^{-1})$. -/
structure EntireHadamardAlgebra (p : EntireWeight) where
  /-- The underlying entire function $\mathbb{C} \to \mathbb{C}$. -/
  toFun : ℂ → ℂ
  /-- Existence of a power series representation with weighted bounded coefficients. -/
  exists_coeff_bound : ∃ (a : ℕ → ℂ) (C : ℝ), 0 < C ∧ (∀ n : ℕ, p.weight n * ‖a n‖ < C) ∧
    ∀ z : ℂ, HasSum (fun n ↦ a n * z ^ n) (toFun z)

@[inherit_doc EntireHadamardAlgebra]
scoped notation "𝒜" => EntireHadamardAlgebra

namespace EntireHadamardAlgebra

section BasicFunLike

variable {p : EntireWeight}

instance instFunLike : FunLike (𝒜 p) ℂ ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two elements of `𝒜 p` are equal iff they agree pointwise on `ℂ`. -/
@[ext]
theorem ext {f g : 𝒜 p} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- Coercion of `EntireHadamardAlgebra.mk f hf` to a function `ℂ → ℂ` is `f`. -/
@[simp]
theorem coe_mk (f : ℂ → ℂ) (hf) : ⇑(mk f hf : 𝒜 p) = f := rfl

private theorem radius_ofScalars_eq_top (p : EntireWeight) (a : ℕ → ℂ) (C : ℝ)
    (hbound : ∀ n : ℕ, p.weight n * ‖a n‖ < C) :
    (FormalMultilinearSeries.ofScalars ℂ a).radius = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  refine FormalMultilinearSeries.le_radius_of_summable _ ?_
  refine ((p.summable_inv_mul_pow r).mul_left C).of_nonneg_of_le (fun n ↦ by positivity)
    fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm]
  have hpos : 0 < p.weight n := p.pos n
  have ha : ‖a n‖ ≤ C * (p.weight n)⁻¹ := by
    calc
      ‖a n‖ = (p.weight n)⁻¹ * (p.weight n * ‖a n‖) := by field_simp [hpos.ne']
      _ ≤ (p.weight n)⁻¹ * C := mul_le_mul_of_nonneg_left (hbound n).le (inv_nonneg.mpr hpos.le)
      _ = C * (p.weight n)⁻¹ := mul_comm _ _
  calc
    ‖a n‖ * (r : ℝ) ^ n ≤ C * (p.weight n)⁻¹ * (r : ℝ) ^ n := by gcongr
    _ = C * ((p.weight n)⁻¹ * |(r : ℝ)| ^ n) := by
      rw [abs_of_nonneg (NNReal.coe_nonneg r), mul_assoc]

private theorem hasFPowerSeriesOnBall_of_coeff_bound {f : ℂ → ℂ} {a : ℕ → ℂ} {C : ℝ}
    (hbound : ∀ n : ℕ, p.weight n * ‖a n‖ < C)
    (hsum : ∀ z : ℂ, HasSum (fun n ↦ a n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 ⊤ where
  r_le := (radius_ofScalars_eq_top p a C hbound).ge
  r_pos := bot_lt_top
  hasSum hy := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hsum _

/-- Every function `f : 𝒜 p` is complex-analytic at every point `z : ℂ`. -/
theorem analyticAt (f : 𝒜 p) (z : ℂ) : AnalyticAt ℂ f z := by
  obtain ⟨a, _, _, hbound, hsum⟩ := f.exists_coeff_bound
  exact (hasFPowerSeriesOnBall_of_coeff_bound hbound hsum).analyticAt_of_mem
    (mem_eball_zero_iff.mpr eNorm_lt_top)

/-- Every function `f : 𝒜 p` is complex-differentiable everywhere on `ℂ`, i.e., entire. -/
theorem differentiable (f : 𝒜 p) : Differentiable ℂ f :=
  fun z ↦ (f.analyticAt z).differentiableAt

private theorem iteratedDeriv_zero_eq_factorial_mul {f : ℂ → ℂ} {a : ℕ → ℂ} {C : ℝ}
    (hbound : ∀ n : ℕ, p.weight n * ‖a n‖ < C)
    (hsum : ∀ z : ℂ, HasSum (fun n ↦ a n * z ^ n) (f z)) (n : ℕ) :
    iteratedDeriv n f 0 = (n ! : ℂ) * a n := by
  have hfact := (hasFPowerSeriesOnBall_of_coeff_bound hbound hsum).factorial_smul (1 : ℂ) n
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, nsmul_eq_mul] using hfact.symm

end BasicFunLike

/-! ### Vector space operations and Taylor coefficients -/

section VectorSpace

variable {p : EntireWeight}

private theorem weight_mul_norm_add_lt {a b : ℕ → ℂ} {C₁ C₂ : ℝ}
    (ha : ∀ n, p.weight n * ‖a n‖ < C₁) (hb : ∀ n, p.weight n * ‖b n‖ < C₂) (n : ℕ) :
    p.weight n * ‖a n + b n‖ < C₁ + C₂ :=
  calc
    p.weight n * ‖a n + b n‖ ≤ p.weight n * (‖a n‖ + ‖b n‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (p.nonneg n)
    _ = p.weight n * ‖a n‖ + p.weight n * ‖b n‖ := mul_add _ _ _
    _ < C₁ + C₂ := add_lt_add (ha n) (hb n)

private theorem weight_mul_norm_sub_lt {a b : ℕ → ℂ} {C₁ C₂ : ℝ}
    (ha : ∀ n, p.weight n * ‖a n‖ < C₁) (hb : ∀ n, p.weight n * ‖b n‖ < C₂) (n : ℕ) :
    p.weight n * ‖a n - b n‖ < C₁ + C₂ := by
  simpa [sub_eq_add_neg] using weight_mul_norm_add_lt ha (b := -b) (fun k ↦ by simpa using hb k) n

private theorem weight_mul_norm_smul_lt (c : ℂ) {a : ℕ → ℂ} {C : ℝ}
    (ha : ∀ n, p.weight n * ‖a n‖ < C) (n : ℕ) :
    p.weight n * ‖c * a n‖ < (‖c‖ + 1) * C :=
  calc
    p.weight n * ‖c * a n‖ = ‖c‖ * (p.weight n * ‖a n‖) := by rw [norm_mul]; ring
    _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (ha n).le (norm_nonneg c)
    _ < (‖c‖ + 1) * C := by nlinarith [ha n, mul_nonneg (p.nonneg n) (norm_nonneg (a n))]

private theorem smul_exists_coeff_bound (c : ℂ) (f : 𝒜 p) :
    ∃ (a : ℕ → ℂ) (C : ℝ), 0 < C ∧ (∀ n : ℕ, p.weight n * ‖a n‖ < C) ∧
      ∀ z : ℂ, HasSum (fun n ↦ a n * z ^ n) (c * f z) := by
  obtain ⟨a, C, hC, ha, hfa⟩ := f.exists_coeff_bound
  refine ⟨fun n ↦ c * a n, (‖c‖ + 1) * C, mul_pos (by positivity) hC,
    weight_mul_norm_smul_lt c ha, fun z ↦ ?_⟩
  have hs := (hfa z).mul_left c
  change HasSum (fun n ↦ (c * a n) * z ^ n) (c * f.toFun z)
  simpa [mul_assoc] using hs

/-- Additive commutative group structure on `𝒜 p` (pointwise zero, addition, negation, and
subtraction). -/
instance instAddCommGroup : AddCommGroup (𝒜 p) where
  zero :=
    { toFun := 0
      exists_coeff_bound := ⟨0, 1, zero_lt_one, fun n ↦ by simp, fun z ↦ by simp⟩ }
  add f g :=
    { toFun := fun z ↦ f z + g z
      exists_coeff_bound := by
        obtain ⟨a, C₁, hC₁, ha, hfa⟩ := f.exists_coeff_bound
        obtain ⟨b, C₂, hC₂, hb, hgb⟩ := g.exists_coeff_bound
        refine ⟨a + b, C₁ + C₂, add_pos hC₁ hC₂, weight_mul_norm_add_lt ha hb, fun z ↦ ?_⟩
        have hs := (hfa z).add (hgb z)
        change HasSum (fun n ↦ (a n + b n) * z ^ n) (f.toFun z + g.toFun z)
        simpa [add_mul] using hs }
  neg f :=
    { toFun := fun z ↦ -f z
      exists_coeff_bound := by
        obtain ⟨a, C, hC, ha, hfa⟩ := f.exists_coeff_bound
        refine ⟨-a, C, hC, fun n ↦ by simpa using ha n, fun z ↦ ?_⟩
        have hs := (hfa z).neg
        change HasSum (fun n ↦ (-a n) * z ^ n) (-f.toFun z)
        simpa [neg_mul] using hs }
  sub f g :=
    { toFun := fun z ↦ f z - g z
      exists_coeff_bound := by
        obtain ⟨a, C₁, hC₁, ha, hfa⟩ := f.exists_coeff_bound
        obtain ⟨b, C₂, hC₂, hb, hgb⟩ := g.exists_coeff_bound
        refine ⟨a - b, C₁ + C₂, add_pos hC₁ hC₂, weight_mul_norm_sub_lt ha hb, fun z ↦ ?_⟩
        have hs := (hfa z).sub (hgb z)
        change HasSum (fun n ↦ (a n - b n) * z ^ n) (f.toFun z - g.toFun z)
        simpa [sub_mul] using hs }
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul n f := ⟨fun z ↦ (n : ℂ) * f z, by exact smul_exists_coeff_bound (n : ℂ) f⟩
  nsmul_zero f := ext fun z ↦ by change ((0 : ℕ) : ℂ) * f z = 0; simp
  nsmul_succ n f := ext fun z ↦ by
    change ((n + 1 : ℕ) : ℂ) * f z = (n : ℂ) * f z + f z; push_cast; ring
  zsmul k f := ⟨fun z ↦ (k : ℂ) * f z, by exact smul_exists_coeff_bound (k : ℂ) f⟩
  zsmul_zero' f := ext fun z ↦ by change ((0 : ℤ) : ℂ) * f z = 0; simp
  zsmul_succ' n f := ext fun z ↦ by
    change ((n.succ : ℤ) : ℂ) * f z = (n : ℤ) * f z + f z; push_cast; ring
  zsmul_neg' n f := ext fun z ↦ by
    change (Int.negSucc n : ℂ) * f z = -(((n.succ : ℕ) : ℂ) * f z); push_cast; ring
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

/-- Pointwise evaluation of `0 : 𝒜 p`. -/
@[simp] theorem zero_apply (z : ℂ) : (0 : 𝒜 p) z = 0 := rfl

/-- Pointwise evaluation of `f + g`. -/
@[simp] theorem add_apply (f g : 𝒜 p) (z : ℂ) : (f + g) z = f z + g z := rfl

/-- Pointwise evaluation of `-f`. -/
@[simp] theorem neg_apply (f : 𝒜 p) (z : ℂ) : (-f) z = -f z := rfl

/-- Pointwise evaluation of `f - g`. -/
@[simp] theorem sub_apply (f g : 𝒜 p) (z : ℂ) : (f - g) z = f z - g z := rfl

/-- Complex vector space structure on `𝒜 p` with pointwise scalar multiplication (inducing
`SMul ℝ`, `Module ℝ`, and `IsScalarTower ℝ ℂ (𝒜 p)` via `Module.complexToReal`). -/
instance instModuleComplex : Module ℂ (𝒜 p) where
  smul c f := ⟨fun z ↦ c * f z, by exact smul_exists_coeff_bound c f⟩
  one_smul f := ext fun z ↦ by change 1 * f z = f z; rw [one_mul]
  mul_smul c d f := ext fun z ↦ by change (c * d) * f z = c * (d * f z); rw [mul_assoc]
  smul_zero c := ext fun z ↦ by change c * 0 = 0; rw [mul_zero]
  smul_add c f g := ext fun z ↦ by change c * (f z + g z) = c * f z + c * g z; rw [mul_add]
  add_smul c d f := ext fun z ↦ by change (c + d) * f z = c * f z + d * f z; rw [add_mul]
  zero_smul f := ext fun z ↦ by change 0 * f z = 0; rw [zero_mul]

/-- Pointwise evaluation of `c • f` for `c : ℂ`. -/
@[simp] theorem smul_apply (c : ℂ) (f : 𝒜 p) (z : ℂ) : (c • f) z = c * f z := rfl

/-- Pointwise evaluation of `r • f` for `r : ℝ`. -/
@[simp] theorem real_smul_apply (r : ℝ) (f : 𝒜 p) (z : ℂ) : (r • f) z = (r : ℂ) * f z := rfl

private theorem coeff_eq_of_exists_bound (p : EntireWeight) {f : ℂ → ℂ} (a : ℕ → ℂ) {C : ℝ}
    (hbound : ∀ n : ℕ, p.weight n * ‖a n‖ < C)
    (hsum : ∀ z : ℂ, HasSum (fun n ↦ a n * z ^ n) (f z)) (n : ℕ) :
    (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 = a n := by
  rw [iteratedDeriv_zero_eq_factorial_mul hbound hsum n]
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]

/-- The `ℂ`-linear Taylor coefficient map `f ↦ (n ↦ (n!)⁻¹ * iteratedDeriv n f 0)` on `𝒜 p`. -/
noncomputable def coeff : 𝒜 p →ₗ[ℂ] (ℕ → ℂ) where
  toFun f n := (n ! : ℂ)⁻¹ * iteratedDeriv n f 0
  map_add' f g := by
    ext n
    obtain ⟨a, C₁, _, ha, hfa⟩ := f.exists_coeff_bound
    obtain ⟨b, C₂, _, hb, hgb⟩ := g.exists_coeff_bound
    change ∀ z, HasSum (fun k ↦ a k * z ^ k) (f z) at hfa
    change ∀ z, HasSum (fun k ↦ b k * z ^ k) (g z) at hgb
    have hsum_c : (n ! : ℂ)⁻¹ * iteratedDeriv n (f + g) 0 = a n + b n :=
      coeff_eq_of_exists_bound p (a + b) (f := ⇑(f + g)) (C := C₁ + C₂)
        (weight_mul_norm_add_lt ha hb) (fun z ↦ by
          have hs := (hfa z).add (hgb z)
          change HasSum (fun k ↦ (a k + b k) * z ^ k) (f z + g z)
          simpa [add_mul] using hs) n
    rw [Pi.add_apply, hsum_c, ← coeff_eq_of_exists_bound p a ha hfa n,
      ← coeff_eq_of_exists_bound p b hb hgb n]
  map_smul' c f := by
    ext n
    obtain ⟨a, C, _, ha, hfa⟩ := f.exists_coeff_bound
    change ∀ z, HasSum (fun k ↦ a k * z ^ k) (f z) at hfa
    have hsmul_c : (n ! : ℂ)⁻¹ * iteratedDeriv n (c • f) 0 = c * a n :=
      coeff_eq_of_exists_bound p (fun k ↦ c * a k) (f := ⇑(c • f)) (C := (‖c‖ + 1) * C)
        (weight_mul_norm_smul_lt c ha) (fun z ↦ by
          have hs := (hfa z).mul_left c
          change HasSum (fun k ↦ (c * a k) * z ^ k) (c * f z)
          simpa [mul_assoc] using hs) n
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsmul_c, ← coeff_eq_of_exists_bound p a ha hfa n]

/-- Explicit Taylor-derivative formula for `EntireHadamardAlgebra.coeff`. -/
theorem coeff_apply (f : 𝒜 p) (n : ℕ) : f.coeff n = (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 := rfl

/-- Taylor coefficients of `0 : 𝒜 p` are all zero. -/
@[simp] theorem coeff_zero (n : ℕ) : (0 : 𝒜 p).coeff n = 0 := by simp

/-- Taylor coefficients are additive. -/
@[simp] theorem coeff_add (f g : 𝒜 p) (n : ℕ) : (f + g).coeff n = f.coeff n + g.coeff n := by simp

/-- Taylor coefficients commute with negation. -/
@[simp] theorem coeff_neg (f : 𝒜 p) (n : ℕ) : (-f).coeff n = -f.coeff n := by simp

/-- Taylor coefficients commute with subtraction. -/
@[simp] theorem coeff_sub (f g : 𝒜 p) (n : ℕ) : (f - g).coeff n = f.coeff n - g.coeff n := by simp

/-- Taylor coefficients commute with `ℂ`-scalar multiplication. -/
@[simp] theorem coeff_smul (c : ℂ) (f : 𝒜 p) (n : ℕ) : (c • f).coeff n = c * f.coeff n := by simp

/-- Taylor coefficients commute with `ℝ`-scalar multiplication. -/
@[simp] theorem coeff_real_smul (r : ℝ) (f : 𝒜 p) (n : ℕ) :
    (r • f).coeff n = (r : ℂ) * f.coeff n := by
  rw [← Complex.coe_smul, coeff_smul]

/-- The Taylor power series of `f : 𝒜 p` converges to `f z` for every `z : ℂ`. -/
theorem hasSum_taylor (f : 𝒜 p) (z : ℂ) :
    HasSum (fun n : ℕ ↦ f.coeff n * z ^ n) (f z) := by
  obtain ⟨a, _, _, hbound, hsum⟩ := f.exists_coeff_bound
  change ∀ z, HasSum (fun n ↦ a n * z ^ n) (f z) at hsum
  have hcoeff : ∀ n : ℕ, f.coeff n = a n := fun n ↦ coeff_eq_of_exists_bound p a hbound hsum n
  simpa only [hcoeff] using hsum z

/-- `f z` equals the sum of its Taylor series `∑' n, f.coeff n * z ^ n`. -/
theorem tsum_taylor (f : 𝒜 p) (z : ℂ) : (∑' n : ℕ, f.coeff n * z ^ n) = f z :=
  (f.hasSum_taylor z).tsum_eq

/-- Two elements of `𝒜 p` with identical Taylor coefficients are equal. -/
theorem ext_coeff {f g : 𝒜 p} (h : ∀ n : ℕ, f.coeff n = g.coeff n) : f = g :=
  ext fun z ↦ by rw [← f.tsum_taylor z, ← g.tsum_taylor z]; exact tsum_congr fun n ↦ by rw [h n]

/-- The Taylor coefficient map `EntireHadamardAlgebra.coeff` is injective. -/
theorem coeff_injective : Function.Injective (coeff (p := p)) :=
  fun _ _ h ↦ ext_coeff (congrFun h)

/-- Every `f : 𝒜 p` admits a strict positive uniform bound `p.weight n * ‖f.coeff n‖ < C`. -/
theorem exists_bound_coeff (f : 𝒜 p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, p.weight n * ‖f.coeff n‖ < C := by
  obtain ⟨a, C, hC, hbound, hsum⟩ := f.exists_coeff_bound
  change ∀ z, HasSum (fun n ↦ a n * z ^ n) (f z) at hsum
  refine ⟨C, hC, fun n ↦ ?_⟩
  rw [coeff_apply, coeff_eq_of_exists_bound p a hbound hsum n]
  exact hbound n

/-- The weighted coefficient sequence `n ↦ p.weight n * ‖f.coeff n‖` is bounded above. -/
theorem bddAbove_weight_mul_norm_coeff (f : 𝒜 p) :
    BddAbove (Set.range fun n : ℕ ↦ p.weight n * ‖f.coeff n‖) := by
  obtain ⟨C, _, hC⟩ := f.exists_bound_coeff
  exact ⟨C, fun _ ⟨n, hn⟩ ↦ hn ▸ (hC n).le⟩

/-! ### Constructors from coefficient sequences and monomials -/

private theorem summable_of_bddAbove_weight_mul_norm (a : ℕ → ℂ)
    (ha : BddAbove (Set.range fun n : ℕ ↦ p.weight n * ‖a n‖)) (z : ℂ) :
    Summable fun n : ℕ ↦ a n * z ^ n := by
  obtain ⟨M, hM⟩ := ha
  refine ((p.summable_inv_mul_pow ‖z‖).mul_left (max M 0)).of_norm_bounded fun n ↦ ?_
  have hle : p.weight n * ‖a n‖ ≤ max M 0 := (hM ⟨n, rfl⟩).trans (le_max_left _ _)
  have hpos : 0 < p.weight n := p.pos n
  calc
    ‖a n * z ^ n‖ = ‖a n‖ * ‖z‖ ^ n := by rw [norm_mul, norm_pow]
    _ = ((p.weight n * ‖a n‖) * (p.weight n)⁻¹) * |‖z‖| ^ n := by
      rw [abs_of_nonneg (norm_nonneg z)]; field_simp [hpos.ne']
    _ ≤ (max M 0 * (p.weight n)⁻¹) * |‖z‖| ^ n := by gcongr
    _ = max M 0 * ((p.weight n)⁻¹ * |‖z‖| ^ n) := mul_assoc _ _ _

/-- Construct an element of `𝒜 p` from a sequence `a : ℕ → ℂ` with `p(n) * ‖a n‖` bounded above.
-/
noncomputable def ofSeq (a : ℕ → ℂ)
    (ha : BddAbove (Set.range fun n : ℕ ↦ p.weight n * ‖a n‖)) : 𝒜 p where
  toFun z := ∑' n : ℕ, a n * z ^ n
  exists_coeff_bound := by
    have ⟨M, hM⟩ := ha
    refine ⟨a, max M 0 + 1, by positivity, fun n ↦ ?_, fun z ↦ ?_⟩
    · exact (hM ⟨n, rfl⟩).trans_lt (by linarith [le_max_left M 0])
    · exact (summable_of_bddAbove_weight_mul_norm a ha z).hasSum

/-- Pointwise evaluation of `ofSeq a ha`. -/
@[simp] theorem ofSeq_apply (a : ℕ → ℂ)
    (ha : BddAbove (Set.range fun n : ℕ ↦ p.weight n * ‖a n‖)) (z : ℂ) :
    ofSeq a ha z = ∑' n : ℕ, a n * z ^ n := rfl

/-- The `n`-th Taylor coefficient of `ofSeq a ha` is `a n`. -/
@[simp] theorem coeff_ofSeq (a : ℕ → ℂ)
    (ha : BddAbove (Set.range fun n : ℕ ↦ p.weight n * ‖a n‖)) (n : ℕ) :
    (ofSeq a ha).coeff n = a n := by
  have ⟨M, hM⟩ := ha
  exact coeff_eq_of_exists_bound p a (f := ⇑(ofSeq a ha)) (C := max M 0 + 1)
    (fun k ↦ (hM ⟨k, rfl⟩).trans_lt (by linarith [le_max_left M 0]))
    (fun z ↦ (summable_of_bddAbove_weight_mul_norm a ha z).hasSum) n

/-- Reconstructing `f : 𝒜 p` from its Taylor coefficients recovers `f`. -/
@[simp] theorem ofSeq_coeff (f : 𝒜 p) :
    ofSeq f.coeff f.bddAbove_weight_mul_norm_coeff = f :=
  ext_coeff fun n ↦ coeff_ofSeq f.coeff f.bddAbove_weight_mul_norm_coeff n

/-- The monomial `z ↦ c * z ^ k` in `𝒜 p`. -/
def monomial (k : ℕ) (c : ℂ) : 𝒜 p where
  toFun z := c * z ^ k
  exists_coeff_bound := by
    refine ⟨fun n ↦ if n = k then c else 0, p.weight k * ‖c‖ + 1,
      by have := p.nonneg k; positivity, fun n ↦ ?_, fun z ↦ ?_⟩
    · dsimp only
      split_ifs with h
      · subst h; linarith
      · simp only [norm_zero, mul_zero]; have := p.nonneg k; positivity
    · simpa only [ite_true] using hasSum_single (f := fun n ↦ (if n = k then c else 0) * z ^ n)
        k fun n hn ↦ by simp [hn]

/-- Pointwise evaluation of `monomial k c`. -/
@[simp] theorem monomial_apply (k : ℕ) (c z : ℂ) : (monomial (p := p) k c) z = c * z ^ k := rfl

/-- The `n`-th Taylor coefficient of `monomial k c` is `c` when `n = k` and `0` otherwise. -/
@[simp] theorem coeff_monomial (k : ℕ) (c : ℂ) (n : ℕ) :
    (monomial (p := p) k c).coeff n = if n = k then c else 0 := by
  refine coeff_eq_of_exists_bound p (fun m ↦ if m = k then c else 0)
    (f := ⇑(monomial (p := p) k c)) (C := p.weight k * ‖c‖ + 1) (fun m ↦ ?_) (fun z ↦ ?_) n
  · split_ifs with h
    · subst h; linarith
    · simp only [norm_zero, mul_zero]; have := p.nonneg k; positivity
  · simpa only [ite_true, monomial_apply] using
      hasSum_single (f := fun m ↦ (if m = k then c else 0) * z ^ m) k fun m hm ↦ by simp [hm]

end VectorSpace

/-! ### Multiplicative unit, weighted Hadamard product, and ring/algebra structure -/

section AlgebraStructure

variable {p : EntireWeight}

/-- Boundedness of the weighted coefficients of the unit element $\varepsilon$. -/
theorem bddAbove_one (p : EntireWeight) :
    BddAbove (Set.range fun n : ℕ ↦ p.weight n * ‖(p.weight n : ℂ)⁻¹‖) := by
  refine ⟨1, fun _ ⟨n, hn⟩ ↦ ?_⟩
  rw [← hn]
  have hpos : 0 < p.weight n := p.pos n
  dsimp only
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne']

/-- Boundedness of the weighted Hadamard product coefficients of `f` and `g`. -/
theorem bddAbove_hadamard_mul (f g : 𝒜 p) :
    BddAbove (Set.range fun n : ℕ ↦ p.weight n * ‖(p.weight n : ℂ) * f.coeff n * g.coeff n‖) := by
  obtain ⟨C₁, _, hC₁⟩ := f.exists_bound_coeff
  obtain ⟨C₂, _, hC₂⟩ := g.exists_bound_coeff
  refine ⟨C₁ * C₂, fun _ ⟨n, hn⟩ ↦ ?_⟩
  rw [← hn]
  dsimp only
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg n)]
  calc
    p.weight n * (p.weight n * ‖f.coeff n‖ * ‖g.coeff n‖)
        = (p.weight n * ‖f.coeff n‖) * (p.weight n * ‖g.coeff n‖) := by ring
    _ ≤ C₁ * C₂ := mul_le_mul (hC₁ n).le (hC₂ n).le
      (mul_nonneg (p.nonneg n) (norm_nonneg _)) (by positivity)

/-- Commutative ring structure on `𝒜 p` with unit $\varepsilon(z) = \sum_{n=0}^\infty
\mathbf{p}(n)^{-1} z^n$ and weighted Hadamard multiplication. -/
noncomputable instance instCommRing : CommRing (𝒜 p) where
  toAddCommGroup := instAddCommGroup
  one := ofSeq (fun n ↦ (p.weight n : ℂ)⁻¹) (bddAbove_one p)
  mul f g := ofSeq (fun n ↦ (p.weight n : ℂ) * f.coeff n * g.coeff n) (bddAbove_hadamard_mul f g)
  mul_assoc f g h := ext_coeff fun n ↦ by
    change (ofSeq _ (bddAbove_hadamard_mul (ofSeq _ (bddAbove_hadamard_mul f g)) h)).coeff n =
      (ofSeq _ (bddAbove_hadamard_mul f (ofSeq _ (bddAbove_hadamard_mul g h)))).coeff n
    simp only [coeff_ofSeq]; ring
  one_mul f := ext_coeff fun n ↦ by
    have hn : (p.weight n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero n)
    change (ofSeq _ (bddAbove_hadamard_mul (ofSeq _ (bddAbove_one p)) f)).coeff n = f.coeff n
    simp only [coeff_ofSeq]; field_simp [hn]
  mul_one f := ext_coeff fun n ↦ by
    have hn : (p.weight n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero n)
    change (ofSeq _ (bddAbove_hadamard_mul f (ofSeq _ (bddAbove_one p)))).coeff n = f.coeff n
    simp only [coeff_ofSeq]; field_simp [hn]
  left_distrib f g h := ext_coeff fun n ↦ by
    rw [map_add]
    change (ofSeq _ (bddAbove_hadamard_mul f (g + h))).coeff n =
      (ofSeq _ (bddAbove_hadamard_mul f g)).coeff n +
        (ofSeq _ (bddAbove_hadamard_mul f h)).coeff n
    simp only [coeff_ofSeq, coeff_add]; ring
  right_distrib f g h := ext_coeff fun n ↦ by
    rw [map_add]
    change (ofSeq _ (bddAbove_hadamard_mul (f + g) h)).coeff n =
      (ofSeq _ (bddAbove_hadamard_mul f h)).coeff n +
        (ofSeq _ (bddAbove_hadamard_mul g h)).coeff n
    simp only [coeff_ofSeq, coeff_add]; ring
  zero_mul f := ext_coeff fun n ↦ by
    rw [coeff_zero]; change (ofSeq _ (bddAbove_hadamard_mul 0 f)).coeff n = 0; simp [coeff_ofSeq]
  mul_zero f := ext_coeff fun n ↦ by
    rw [coeff_zero]; change (ofSeq _ (bddAbove_hadamard_mul f 0)).coeff n = 0; simp [coeff_ofSeq]
  mul_comm f g := ext_coeff fun n ↦ by
    change (ofSeq _ (bddAbove_hadamard_mul f g)).coeff n =
      (ofSeq _ (bddAbove_hadamard_mul g f)).coeff n
    simp only [coeff_ofSeq]; ring
  natCast n := (n : ℂ) • ofSeq (fun k ↦ (p.weight k : ℂ)⁻¹) (bddAbove_one p)
  natCast_zero := by simp
  natCast_succ n := by
    ext z
    change (((n + 1 : ℕ) : ℂ) • ofSeq (fun k ↦ (p.weight k : ℂ)⁻¹) (bddAbove_one p)) z =
      ((n : ℂ) • ofSeq (fun k ↦ (p.weight k : ℂ)⁻¹) (bddAbove_one p) +
        ofSeq (fun k ↦ (p.weight k : ℂ)⁻¹) (bddAbove_one p)) z
    simp [add_mul]
  intCast z := (z : ℂ) • ofSeq (fun k ↦ (p.weight k : ℂ)⁻¹) (bddAbove_one p)
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    ext w
    change (((Int.negSucc n : ℤ) : ℂ) • ofSeq (fun k ↦ (p.weight k : ℂ)⁻¹) (bddAbove_one p)) w =
      (-(((n + 1 : ℕ) : ℂ) • ofSeq (fun k ↦ (p.weight k : ℂ)⁻¹) (bddAbove_one p))) w
    simp only [Int.negSucc_eq, neg_apply, smul_apply]; push_cast; ring

/-- Series formula for the identity element `(1 : 𝒜 p) z`. -/
theorem one_apply (z : ℂ) : (1 : 𝒜 p) z = ∑' n : ℕ, (p.weight n : ℂ)⁻¹ * z ^ n := rfl

/-- The `n`-th Taylor coefficient of `1 : 𝒜 p` is `(p.weight n : ℂ)⁻¹`. -/
@[simp] theorem coeff_one (n : ℕ) : (1 : 𝒜 p).coeff n = (p.weight n : ℂ)⁻¹ :=
  coeff_ofSeq _ (bddAbove_one p) n

/-- For `factorialWeight`, the multiplicative unit `(1 : 𝒜 factorialWeight)` is `Complex.exp`. -/
theorem one_factorialWeight_apply (z : ℂ) : (1 : 𝒜 factorialWeight) z = Complex.exp z := by
  rw [one_apply, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  exact tsum_congr fun n ↦ by
    rw [factorialWeight_weight, Complex.ofReal_natCast, div_eq_inv_mul, mul_comm]

/-- Series representation of `(f * g) z`. -/
theorem mul_apply (f g : 𝒜 p) (z : ℂ) :
    (f * g) z = ∑' n : ℕ, (p.weight n : ℂ) * f.coeff n * g.coeff n * z ^ n := rfl

/-- The `n`-th Taylor coefficient of `f * g` is `(p.weight n : ℂ) * f.coeff n * g.coeff n`. -/
@[simp] theorem coeff_mul (f g : 𝒜 p) (n : ℕ) :
    (f * g).coeff n = (p.weight n : ℂ) * f.coeff n * g.coeff n :=
  coeff_ofSeq _ (bddAbove_hadamard_mul f g) n

/-- The `n`-th Taylor coefficient of `f ^ k` for `k : ℕ`. -/
@[simp] theorem coeff_pow (f : 𝒜 p) (k n : ℕ) :
    (f ^ k).coeff n = (p.weight n : ℂ)⁻¹ * ((p.weight n : ℂ) * f.coeff n) ^ k := by
  have hn : (p.weight n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero n)
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, coeff_mul, ih, pow_succ]; field_simp [hn]

/-- Complex algebra structure on `𝒜 p` (inducing `Algebra ℝ (𝒜 p)` via `Algebra.complexToReal`).
-/
noncomputable instance instAlgebraComplex : Algebra ℂ (𝒜 p) :=
  Algebra.ofModule
    (fun c f g ↦ ext_coeff fun n ↦ by simp; ring)
    (fun c f g ↦ ext_coeff fun n ↦ by simp; ring)

/-- `𝒜 p` is a nontrivial ring. -/
instance instNontrivial : Nontrivial (𝒜 p) :=
  nontrivial_of_ne 0 1 fun h ↦ by
    have h0 := congrArg (fun f : 𝒜 p ↦ f.coeff 0) h
    simp only [coeff_zero, coeff_one, zero_eq_inv] at h0
    exact (Complex.ofReal_ne_zero.mpr (p.ne_zero 0)) h0.symm

/-- Taylor coefficients of scalar-embedded elements `algebraMap ℂ (𝒜 p) c`. -/
@[simp] theorem coeff_algebraMap (c : ℂ) (n : ℕ) :
    (algebraMap ℂ (𝒜 p) c).coeff n = c * (p.weight n : ℂ)⁻¹ := by
  rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one]

/-- Taylor coefficients of natural number casts `(k : 𝒜 p)`. -/
@[simp] theorem coeff_natCast (k n : ℕ) :
    ((k : 𝒜 p)).coeff n = (k : ℂ) * (p.weight n : ℂ)⁻¹ := by
  change ((k : ℂ) • (1 : 𝒜 p)).coeff n = _; simp

/-- Taylor coefficients of integer casts `(k : 𝒜 p)`. -/
@[simp] theorem coeff_intCast (k : ℤ) (n : ℕ) :
    ((k : 𝒜 p)).coeff n = (k : ℂ) * (p.weight n : ℂ)⁻¹ := by
  change ((k : ℂ) • (1 : 𝒜 p)).coeff n = _; simp

end AlgebraStructure

/-! ### Norm, Banach algebra structure, characters, and semisimplicity -/

section BanachAlgebraStructure

variable {p : EntireWeight}

private theorem sup_weight_mul_norm_nonneg (f : 𝒜 p) :
    0 ≤ ⨆ n : ℕ, p.weight n * ‖f.coeff n‖ :=
  (mul_nonneg (p.nonneg 0) (norm_nonneg _)).trans (le_ciSup f.bddAbove_weight_mul_norm_coeff 0)

private theorem sup_weight_mul_norm_eq_zero_iff (f : 𝒜 p) :
    (⨆ n : ℕ, p.weight n * ‖f.coeff n‖) = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ext_coeff fun n ↦ ?_, fun h ↦ ?_⟩
  · have h0 : p.weight n * ‖f.coeff n‖ ≤ 0 :=
      (le_ciSup f.bddAbove_weight_mul_norm_coeff n).trans h.le
    rw [coeff_zero]
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 (p.pos n)) (norm_nonneg _))
  · subst h
    exact le_antisymm (Real.iSup_le (fun n ↦ by simp) le_rfl) (sup_weight_mul_norm_nonneg 0)

/-- Normed commutative ring structure on `𝒜 p` under the weighted supremum norm
`‖f‖ = ⨆ n, p.weight n * ‖f.coeff n‖` (also providing `NormedAddCommGroup (𝒜 p)`). -/
noncomputable instance instNormedCommRing : NormedCommRing (𝒜 p) where
  toCommRing := instCommRing
  norm f := ⨆ n : ℕ, p.weight n * ‖f.coeff n‖
  dist f g := ⨆ n : ℕ, p.weight n * ‖(-f + g).coeff n‖
  dist_self f := by rw [neg_add_cancel, (sup_weight_mul_norm_eq_zero_iff (0 : 𝒜 p)).mpr rfl]
  dist_comm f g := by
    have h : -g + f = -(-f + g) := by abel
    simp only [h, coeff_neg, norm_neg]
  dist_triangle f g h := by
    have heq : -f + h = (-f + g) + (-g + h) := by abel
    rw [heq]
    refine Real.iSup_le (fun n ↦ ?_)
      (add_nonneg (sup_weight_mul_norm_nonneg (-f + g)) (sup_weight_mul_norm_nonneg (-g + h)))
    calc
      p.weight n * ‖((-f + g) + (-g + h)).coeff n‖
          = p.weight n * ‖(-f + g).coeff n + (-g + h).coeff n‖ := by rw [coeff_add]
      _ ≤ p.weight n * ‖(-f + g).coeff n‖ + p.weight n * ‖(-g + h).coeff n‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (p.nonneg n)
      _ ≤ (⨆ k : ℕ, p.weight k * ‖(-f + g).coeff k‖) +
          (⨆ k : ℕ, p.weight k * ‖(-g + h).coeff k‖) := add_le_add
        (le_ciSup (-f + g).bddAbove_weight_mul_norm_coeff n)
        (le_ciSup (-g + h).bddAbove_weight_mul_norm_coeff n)
  edist f g := ENNReal.ofReal (⨆ n : ℕ, p.weight n * ‖(-f + g).coeff n‖)
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {f g} h := by
    exact neg_add_eq_zero.mp ((sup_weight_mul_norm_eq_zero_iff (-f + g)).mp h)
  dist_eq _ _ := rfl
  norm_mul_le f g := by
    refine Real.iSup_le (fun n ↦ ?_)
      (mul_nonneg (sup_weight_mul_norm_nonneg f) (sup_weight_mul_norm_nonneg g))
    calc
      p.weight n * ‖(f * g).coeff n‖
          = (p.weight n * ‖f.coeff n‖) * (p.weight n * ‖g.coeff n‖) := by
            rw [coeff_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg n)]
            ring
      _ ≤ (⨆ k : ℕ, p.weight k * ‖f.coeff k‖) * (⨆ k : ℕ, p.weight k * ‖g.coeff k‖) :=
        mul_le_mul (le_ciSup f.bddAbove_weight_mul_norm_coeff n)
          (le_ciSup g.bddAbove_weight_mul_norm_coeff n)
          (mul_nonneg (p.nonneg n) (norm_nonneg _)) (sup_weight_mul_norm_nonneg f)

/-- Definitional formula for the norm on `𝒜 p`. -/
theorem norm_def (f : 𝒜 p) : ‖f‖ = ⨆ n : ℕ, p.weight n * ‖f.coeff n‖ := rfl

/-- Each weighted Taylor coefficient norm `p.weight n * ‖f.coeff n‖` is at most `‖f‖`. -/
theorem weight_mul_norm_coeff_le_norm (f : 𝒜 p) (n : ℕ) :
    p.weight n * ‖f.coeff n‖ ≤ ‖f‖ :=
  le_ciSup f.bddAbove_weight_mul_norm_coeff n

/-- Norm bound characterization `‖f‖ ≤ C` for `0 ≤ C`. -/
theorem norm_le_iff {f : 𝒜 p} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ n : ℕ, p.weight n * ‖f.coeff n‖ ≤ C :=
  ⟨fun h n ↦ (weight_mul_norm_coeff_le_norm f n).trans h, fun h ↦ Real.iSup_le h hC⟩

/-- Complex normed algebra structure on `𝒜 p` (inducing `NormedSpace ℂ`, `NormedSpace ℝ`, and
`NormedAlgebra ℝ`). -/
noncomputable instance instNormedAlgebraComplex : NormedAlgebra ℂ (𝒜 p) where
  toAlgebra := instAlgebraComplex
  norm_smul_le c f := by
    refine (norm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg f))).mpr fun n ↦ ?_
    calc
      p.weight n * ‖(c • f).coeff n‖ = ‖c‖ * (p.weight n * ‖f.coeff n‖) := by
        rw [coeff_smul, norm_mul]; ring
      _ ≤ ‖c‖ * ‖f‖ :=
        mul_le_mul_of_nonneg_left (weight_mul_norm_coeff_le_norm f n) (norm_nonneg c)

/-- The identity element of `𝒜 p` has norm `1`. -/
instance instNormOneClass : NormOneClass (𝒜 p) where
  norm_one := by
    rw [norm_def]
    have hterm : ∀ n : ℕ, p.weight n * ‖(1 : 𝒜 p).coeff n‖ = 1 := fun n ↦ by
      have hpos : 0 < p.weight n := p.pos n
      rw [coeff_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        mul_inv_cancel₀ hpos.ne']
    simp only [hterm, ciSup_const]

/-- `𝒜 p` is complete with respect to its weighted supremum norm (hence a Banach algebra). -/
instance instCompleteSpace : CompleteSpace (𝒜 p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hcauchy_coeff : ∀ n : ℕ, CauchySeq fun k : ℕ ↦ (f k).coeff n := by
    intro n
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf (p.weight n * ε) (mul_pos (p.pos n) hε)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hdist : ‖f j - f k‖ < p.weight n * ε := by simpa [dist_eq_norm] using hN j hj k hk
    have hlt : ‖(f j - f k).coeff n‖ < ε := (mul_lt_mul_iff_right₀ (p.pos n)).mp
      ((weight_mul_norm_coeff_le_norm (f j - f k) n).trans_lt hdist)
    simpa [dist_eq_norm, coeff_sub] using hlt
  choose a ha using fun n : ℕ ↦ cauchySeq_tendsto_of_complete (hcauchy_coeff n)
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ p.weight n * ‖a n‖) := by
    obtain ⟨C, hC⟩ := (hf.isBounded_range).exists_norm_le
    refine ⟨C, fun _ ⟨n, hn⟩ ↦ ?_⟩
    rw [← hn]
    exact le_of_tendsto (tendsto_const_nhds.mul (ha n).norm) (Eventually.of_forall fun k ↦
      (weight_mul_norm_coeff_le_norm (f k) n).trans (hC (f k) ⟨k, rfl⟩))
  refine ⟨ofSeq a hbdd, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / 2) (half_pos hε)
  refine ⟨N, fun j hj ↦ ?_⟩
  have hnorm_le : ‖f j - ofSeq a hbdd‖ ≤ ε / 2 := by
    refine (norm_le_iff (half_pos hε).le).mpr fun n ↦ ?_
    have hlim_le : p.weight n * ‖(f j).coeff n - a n‖ ≤ ε / 2 := by
      refine le_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.sub (ha n)).norm)
        (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      have hdist : ‖f j - f k‖ < ε / 2 := by simpa [dist_eq_norm] using hN j hj k hk
      simpa [coeff_sub] using (weight_mul_norm_coeff_le_norm (f j - f k) n).trans hdist.le
    simpa [coeff_sub, coeff_ofSeq] using hlim_le
  simpa [dist_eq_norm] using hnorm_le.trans_lt (half_lt_self hε)

/-- `𝒜 p` is infinite-dimensional over `ℂ`. -/
theorem not_finite_module : ¬ Module.Finite ℂ (𝒜 p) := by
  intro hfin
  set d := Module.finrank ℂ (𝒜 p)
  have hli : LinearIndependent ℂ (fun k : Fin (d + 1) ↦ monomial (p := p) k.1 1) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_
    have hm := congrArg (fun f : 𝒜 p ↦ f.coeff m.1) hc
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, coeff_monomial, smul_eq_mul,
      mul_ite, mul_one, mul_zero, coeff_zero] at hm
    have hsum : ∑ k : Fin (d + 1), (if m.1 = k.1 then c k else 0) = c m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [Fin.ext_iff.ne.mp hkm.symm]
      · intro hm_mem; exact absurd (Finset.mem_univ m) hm_mem
    rwa [hsum] at hm
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- The coordinate multiplicative linear functional `f ↦ (p.weight k : ℂ) * f.coeff k`
on `𝒜 p`. -/
noncomputable def charAlgHom (p : EntireWeight) (k : ℕ) : 𝒜 p →ₐ[ℂ] ℂ where
  toFun f := (p.weight k : ℂ) * f.coeff k
  map_one' := by
    have hk : (p.weight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero k)
    simp [mul_inv_cancel₀ hk]
  map_mul' f g := by simp only [coeff_mul]; ring
  map_zero' := by simp
  map_add' f g := by simp only [coeff_add]; ring
  commutes' c := by
    have hk : (p.weight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero k)
    simp only [coeff_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]
    field_simp [hk]

/-- Evaluation of `charAlgHom p k` at `f : 𝒜 p`. -/
@[simp] theorem charAlgHom_apply (p : EntireWeight) (k : ℕ) (f : 𝒜 p) :
    charAlgHom p k f = (p.weight k : ℂ) * f.coeff k := rfl

/-- Every coordinate character `charAlgHom p k` is norm-contractive:
`‖charAlgHom p k f‖ ≤ ‖f‖`. -/
theorem norm_charAlgHom_apply_le (p : EntireWeight) (k : ℕ) (f : 𝒜 p) :
    ‖charAlgHom p k f‖ ≤ ‖f‖ := by
  rw [charAlgHom_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg k)]
  exact weight_mul_norm_coeff_le_norm f k

/-- `𝒜 p` is semisimple: its Jacobson radical is `⊥`. -/
theorem jacobson_eq_bot : Ring.jacobson (𝒜 p) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  refine ext_coeff fun k ↦ ?_
  have hmax : (RingHom.ker (charAlgHom p k : 𝒜 p →+* ℂ)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap ℂ (𝒜 p) c, by simp⟩
  let _ : (RingHom.ker (charAlgHom p k : 𝒜 p →+* ℂ)).IsMaximal := hmax
  have hmem : f ∈ RingHom.ker (charAlgHom p k : 𝒜 p →+* ℂ) := Ring.jacobson_le_of_isMaximal _ hf
  rw [RingHom.mem_ker, RingHom.coe_coe, charAlgHom_apply, mul_eq_zero] at hmem
  rw [coeff_zero]
  exact hmem.resolve_left (Complex.ofReal_ne_zero.mpr (p.ne_zero k))

end BanachAlgebraStructure

/-! ### Cited properties `(R1)`–`(R5)` from [vRen] -/

section CitedProperties

variable {p : EntireWeight}

/-- Property `(R1)`: `g` divides `f` in `𝒜 p` iff there exists `C > 0` such that
`‖f.coeff n‖ ≤ C * ‖g.coeff n‖` for all `n : ℕ`. -/
theorem dvd_iff_exists_bound {g f : 𝒜 p} :
    g ∣ f ↔ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖f.coeff n‖ ≤ C * ‖g.coeff n‖ := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨‖h‖ + 1, by positivity, fun n ↦ ?_⟩
    calc
      ‖(g * h).coeff n‖ = (p.weight n * ‖h.coeff n‖) * ‖g.coeff n‖ := by
        rw [coeff_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg n)]
        ring
      _ ≤ ‖h‖ * ‖g.coeff n‖ :=
        mul_le_mul_of_nonneg_right (weight_mul_norm_coeff_le_norm h n) (norm_nonneg _)
      _ ≤ (‖h‖ + 1) * ‖g.coeff n‖ := by gcongr; linarith
  · rintro ⟨C, hC, hbound⟩
    classical
    let b : ℕ → ℂ := fun n ↦
      if g.coeff n = 0 then 0 else (p.weight n : ℂ)⁻¹ * (f.coeff n / g.coeff n)
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ p.weight n * ‖b n‖) := by
      refine ⟨C, fun _ ⟨n, hn⟩ ↦ ?_⟩
      rw [← hn]; dsimp only [b]
      split_ifs with hg
      · simp only [norm_zero, mul_zero]; exact hC.le
      · have hpos : 0 < p.weight n := p.pos n
        rw [norm_mul, norm_inv, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        exact (div_le_iff₀ (norm_pos_iff.mpr hg)).mpr (hbound n)
    refine ⟨ofSeq b hbdd, ext_coeff fun n ↦ ?_⟩
    rw [coeff_mul, coeff_ofSeq]; dsimp only [b]
    split_ifs with hg
    · have hf0 : ‖f.coeff n‖ ≤ 0 := by simpa [hg] using hbound n
      simp [hg, norm_eq_zero.mp (le_antisymm hf0 (norm_nonneg _))]
    · have hp : (p.weight n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero n)
      field_simp [hp, hg]

/-- Invertibility criterion `(R1)`: `f : 𝒜 p` is a unit iff there exists `δ > 0` such that
`δ / p.weight n ≤ ‖f.coeff n‖` for all `n : ℕ`. -/
theorem isUnit_iff_exists_pos_lower_bound {f : 𝒜 p} :
    IsUnit f ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ / p.weight n ≤ ‖f.coeff n‖ := by
  rw [isUnit_iff_dvd_one, dvd_iff_exists_bound]
  constructor
  · rintro ⟨C, hC, hbound⟩
    refine ⟨C⁻¹, inv_pos.mpr hC, fun n ↦ ?_⟩
    have h1 := hbound n
    rw [coeff_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg (p.nonneg n)] at h1
    rw [div_eq_mul_inv]
    calc
      C⁻¹ * (p.weight n)⁻¹ ≤ C⁻¹ * (C * ‖f.coeff n‖) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hC.le)
      _ = ‖f.coeff n‖ := by field_simp [hC.ne']
  · rintro ⟨δ, hδ, hbound⟩
    refine ⟨δ⁻¹, inv_pos.mpr hδ, fun n ↦ ?_⟩
    have hpos : 0 < p.weight n := p.pos n
    rw [coeff_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    calc
      (p.weight n)⁻¹ = δ⁻¹ * (δ / p.weight n) := by field_simp [hδ.ne', hpos.ne']
      _ ≤ δ⁻¹ * ‖f.coeff n‖ := mul_le_mul_of_nonneg_left (hbound n) (inv_nonneg.mpr hδ.le)

private theorem exists_eq_sup_nnnorm_coeff {K : ℕ} (hK : 0 < K) (f : Fin K → 𝒜 p) (n : ℕ) :
    ∃ k : Fin K,
      (Finset.univ.sup (α := ℝ≥0) fun j : Fin K ↦ ‖(f j).coeff n‖₊) = ‖(f k).coeff n‖₊ := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    fun j : Fin K ↦ ‖(f j).coeff n‖₊
  exact ⟨k, hk⟩

/-- Boundedness of the weighted coefficientwise nonnegative maxima of a finite tuple
`f : Fin K → 𝒜 p`. -/
theorem bddAbove_gcdFin {K : ℕ} (f : Fin K → 𝒜 p) :
    BddAbove (Set.range fun n : ℕ ↦
      p.weight n *
        ‖((Finset.univ.sup (α := ℝ≥0) fun k : Fin K ↦ ‖(f k).coeff n‖₊ : ℝ≥0) : ℂ)‖) := by
  refine ⟨∑ k : Fin K, ‖f k‖, fun _ ⟨n, hn⟩ ↦ ?_⟩
  rw [← hn]; dsimp only
  rw [Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · obtain ⟨k₀, hk₀⟩ := exists_eq_sup_nnnorm_coeff hK f n
    rw [hk₀, coe_nnNorm]
    exact (weight_mul_norm_coeff_le_norm (f k₀) n).trans
      (Finset.single_le_sum (fun k _ ↦ norm_nonneg (f k)) (Finset.mem_univ k₀))

/-- Property `(R2)`: the greatest common divisor `gcdFin f` of a finite family `f : Fin K → 𝒜 p`,
whose `n`-th coefficient is the nonnegative real `max_{k} ‖(f k).coeff n‖`. -/
noncomputable def gcdFin {K : ℕ} (f : Fin K → 𝒜 p) : 𝒜 p :=
  ofSeq (fun n ↦ ((Finset.univ.sup (α := ℝ≥0) fun k : Fin K ↦ ‖(f k).coeff n‖₊ : ℝ≥0) : ℂ))
    (bddAbove_gcdFin f)

/-- Taylor coefficient formula for `gcdFin f`. -/
@[simp] theorem coeff_gcdFin {K : ℕ} (f : Fin K → 𝒜 p) (n : ℕ) :
    (gcdFin f).coeff n =
      ((Finset.univ.sup (α := ℝ≥0) fun k : Fin K ↦ ‖(f k).coeff n‖₊ : ℝ≥0) : ℂ) :=
  coeff_ofSeq _ (bddAbove_gcdFin f) n

/-- Nonnegative real norm formula for `(gcdFin f).coeff n`. -/
theorem norm_coeff_gcdFin {K : ℕ} (f : Fin K → 𝒜 p) (n : ℕ) :
    ‖(gcdFin f).coeff n‖ =
      (Finset.univ.sup (α := ℝ≥0) fun k : Fin K ↦ ‖(f k).coeff n‖₊ : ℝ) := by
  rw [coeff_gcdFin, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)]

/-- For `0 < K`, `(gcdFin f).coeff n` equals the `Finset.sup'` maximum of `‖(f k).coeff n‖`. -/
theorem coeff_gcdFin_eq_sup' {K : ℕ} (hK : 0 < K) (f : Fin K → 𝒜 p) (n : ℕ) :
    (gcdFin f).coeff n =
      ((Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        fun k : Fin K ↦ ‖(f k).coeff n‖ : ℝ) : ℂ) := by
  rw [coeff_gcdFin]
  congr 1
  obtain ⟨k₀, hk₀⟩ := exists_eq_sup_nnnorm_coeff hK f n
  refine le_antisymm ?_ ?_
  · rw [hk₀, coe_nnNorm]
    exact Finset.le_sup' (fun k : Fin K ↦ ‖(f k).coeff n‖) (Finset.mem_univ k₀)
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    exact_mod_cast (Finset.le_sup (f := fun j : Fin K ↦ ‖(f j).coeff n‖₊) (Finset.mem_univ k))

/-- `gcdFin f` divides every component `f k` (part of `(R2)`). -/
theorem gcdFin_dvd {K : ℕ} (f : Fin K → 𝒜 p) (k : Fin K) : gcdFin f ∣ f k := by
  refine dvd_iff_exists_bound.mpr ⟨1, zero_lt_one, fun n ↦ ?_⟩
  rw [one_mul, norm_coeff_gcdFin]
  exact_mod_cast (Finset.le_sup (f := fun j : Fin K ↦ ‖(f j).coeff n‖₊) (Finset.mem_univ k))

/-- Universal property of `gcdFin f` (part of `(R2)`): `d ∣ gcdFin f ↔ ∀ k, d ∣ f k`. -/
theorem dvd_gcdFin {K : ℕ} (d : 𝒜 p) (f : Fin K → 𝒜 p) :
    d ∣ gcdFin f ↔ ∀ k : Fin K, d ∣ f k := by
  refine ⟨fun hd k ↦ hd.trans (gcdFin_dvd f k), fun h ↦ ?_⟩
  choose C hCpos hC using fun k : Fin K ↦ dvd_iff_exists_bound.mp (h k)
  refine dvd_iff_exists_bound.mpr ⟨(∑ k : Fin K, C k) + 1, ?_, fun n ↦ ?_⟩
  · linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ (hCpos k).le]
  · rw [norm_coeff_gcdFin]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · obtain ⟨k₀, hk₀⟩ := exists_eq_sup_nnnorm_coeff hK f n
      rw [hk₀, coe_nnNorm]
      have hCk₀ : C k₀ ≤ ∑ k : Fin K, C k + 1 := by
        linarith [Finset.single_le_sum (fun k _ ↦ (hCpos k).le) (Finset.mem_univ k₀)]
      exact (hC k₀ n).trans (mul_le_mul_of_nonneg_right hCk₀ (norm_nonneg _))

private theorem gcdFin_mem_ideal_span {K : ℕ} (f : Fin K → 𝒜 p) :
    gcdFin f ∈ Ideal.span (Set.range f) := by
  classical
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h0 : gcdFin f = 0 := ext_coeff fun n ↦ by simp
    rw [h0]; exact Ideal.zero_mem _
  · choose κ hκ using fun n ↦ exists_eq_sup_nnnorm_coeff hK f n
    let coeffMul : Fin K → ℕ → ℂ := fun k n ↦
      if κ n = k ∧ (f k).coeff n ≠ 0 then
        (p.weight n : ℂ)⁻¹ * ((gcdFin f).coeff n / (f k).coeff n)
      else 0
    have hbdd : ∀ k : Fin K, BddAbove (Set.range fun n : ℕ ↦ p.weight n * ‖coeffMul k n‖) := by
      intro k
      refine ⟨1, fun _ ⟨n, hn⟩ ↦ ?_⟩
      rw [← hn]; dsimp only [coeffMul]
      split_ifs with hcond
      · have hpos : 0 < p.weight n := p.pos n
        have hnorm_eq : ‖(gcdFin f).coeff n‖ = ‖(f k).coeff n‖ := by
          rw [norm_coeff_gcdFin, ← hcond.1, hκ n, coe_nnNorm]
        rw [norm_mul, norm_inv, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          hnorm_eq, div_self (norm_ne_zero_iff.mpr hcond.2), mul_one, mul_inv_cancel₀ hpos.ne']
      · simp
    let h : Fin K → 𝒜 p := fun k ↦ ofSeq (coeffMul k) (hbdd k)
    have hsum : gcdFin f = ∑ k : Fin K, h k * f k := by
      refine ext_coeff fun n ↦ ?_
      rw [map_sum]; simp only [Finset.sum_apply]
      have hterm : ∀ k : Fin K, (h k * f k).coeff n =
          if κ n = k then (gcdFin f).coeff n else 0 := fun k ↦ by
        rw [coeff_mul]; dsimp only [h]; rw [coeff_ofSeq]
        by_cases hκk : κ n = k <;> by_cases hf0 : (f k).coeff n = 0
        · have hsup0 : (Finset.univ.sup (α := ℝ≥0) fun j : Fin K ↦ ‖(f j).coeff n‖₊) = 0 := by
            rw [hκ n, hκk, hf0, nnNorm_zero]
          simp [coeffMul, hκk, hf0, coeff_gcdFin, hsup0]
        · have hp : (p.weight n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero n)
          simp only [coeffMul, hκk, hf0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          field_simp [hp, hf0]
        · simp [coeffMul, hκk, hf0]
        · simp [coeffMul, hκk]
      simp_rw [hterm]
      rw [Finset.sum_eq_single (κ n)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hnot; exact absurd (Finset.mem_univ (κ n)) hnot
    rw [hsum]
    exact Submodule.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ (h k) (Ideal.subset_span ⟨k, rfl⟩)

private theorem ideal_span_fin_eq_span_gcdFin {K : ℕ} (f : Fin K → 𝒜 p) :
    Ideal.span (Set.range f) = Ideal.span {gcdFin f} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]; rintro _ ⟨k, rfl⟩; exact Ideal.mem_span_singleton.mpr (gcdFin_dvd f k)
  · rw [Ideal.span_singleton_le_iff_mem]; exact gcdFin_mem_ideal_span f

/-- Property `(R3)`: `f` belongs to the finitely generated ideal `Ideal.span (Set.range g)` iff
there exists `C > 0` such that `‖f.coeff n‖ ≤ C * ∑ k, ‖(g k).coeff n‖` for all `n : ℕ`. -/
theorem mem_ideal_span_fin_iff {K : ℕ} (f : 𝒜 p) (g : Fin K → 𝒜 p) :
    f ∈ Ideal.span (Set.range g) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖f.coeff n‖ ≤ C * ∑ k : Fin K, ‖(g k).coeff n‖ := by
  rw [ideal_span_fin_eq_span_gcdFin g, Ideal.mem_span_singleton, dvd_iff_exists_bound]
  constructor
  · rintro ⟨C, hC, hbound⟩
    refine ⟨C, hC, fun n ↦ (hbound n).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
    rw [norm_coeff_gcdFin]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · obtain ⟨k₀, hk₀⟩ := exists_eq_sup_nnnorm_coeff hK g n
      rw [hk₀, coe_nnNorm]
      exact Finset.single_le_sum (fun k _ ↦ norm_nonneg ((g k).coeff n)) (Finset.mem_univ k₀)
  · rintro ⟨C, hC, hbound⟩
    refine ⟨C * K + 1, by positivity, fun n ↦ ?_⟩
    have hsum_le : ∑ k : Fin K, ‖(g k).coeff n‖ ≤ (K : ℝ) * ‖(gcdFin g).coeff n‖ := by
      calc
        ∑ k : Fin K, ‖(g k).coeff n‖ ≤ ∑ _k : Fin K, ‖(gcdFin g).coeff n‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_coeff_gcdFin]
          exact_mod_cast (Finset.le_sup (f := fun j : Fin K ↦ ‖(g j).coeff n‖₊)
            (Finset.mem_univ k))
        _ = (K : ℝ) * ‖(gcdFin g).coeff n‖ := by simp
    have h1 : C * ∑ k : Fin K, ‖(g k).coeff n‖ ≤ (C * K) * ‖(gcdFin g).coeff n‖ :=
      (mul_le_mul_of_nonneg_left hsum_le hC.le).trans_eq (mul_assoc _ _ _).symm
    have h2 : (C * K) * ‖(gcdFin g).coeff n‖ ≤ (C * K + 1) * ‖(gcdFin g).coeff n‖ := by
      gcongr; linarith
    exact (hbound n).trans (h1.trans h2)

/-- Property `(R4)`: `𝒜 p` is a Bézout ring (every finitely generated ideal is principal). -/
instance instIsBezout : IsBezout (𝒜 p) := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro x y
  have hrange : Set.range ![x, y] = ({x, y} : Set (𝒜 p)) := by ext z; simp [or_comm]
  rw [← hrange, ideal_span_fin_eq_span_gcdFin ![x, y]]
  exact ⟨⟨gcdFin ![x, y], rfl⟩⟩

/-- The fixed ideal `I_m = {f : 𝒜 p | f.coeff m = 0}` at index `m : ℕ` (property `(R5)`). -/
def fixedIdeal (p : EntireWeight) (m : ℕ) : Ideal (𝒜 p) where
  carrier := {f : 𝒜 p | f.coeff m = 0}
  zero_mem' := by simp
  add_mem' ha hb := by dsimp at ha hb ⊢; rw [coeff_add, ha, hb, add_zero]
  smul_mem' c f hf := by dsimp at hf ⊢; rw [coeff_mul, hf, mul_zero]

/-- Membership characterization for `fixedIdeal p m`. -/
@[simp] theorem mem_fixedIdeal_iff (p : EntireWeight) (m : ℕ) (f : 𝒜 p) :
    f ∈ fixedIdeal p m ↔ f.coeff m = 0 := Iff.rfl

/-- An ideal `I` of `𝒜 p` is *fixed* if all elements of `I` vanish at some common Taylor index
`m : ℕ` (property `(R5)`). -/
def IsFixedIdeal (I : Ideal (𝒜 p)) : Prop :=
  ∃ m : ℕ, ∀ f ∈ I, f.coeff m = 0

/-- Definitional equation for `IsFixedIdeal`. -/
theorem isFixedIdeal_def (I : Ideal (𝒜 p)) :
    IsFixedIdeal I = ∃ m : ℕ, ∀ f ∈ I, f.coeff m = 0 := rfl

/-- Characterization of `IsFixedIdeal`. -/
@[simp, grind =] theorem isFixedIdeal_iff {I : Ideal (𝒜 p)} :
    IsFixedIdeal I ↔ ∃ m : ℕ, ∀ f ∈ I, f.coeff m = 0 := Iff.rfl

/-- Every `fixedIdeal p m` is a fixed ideal. -/
theorem isFixedIdeal_fixedIdeal (p : EntireWeight) (m : ℕ) : IsFixedIdeal (fixedIdeal p m) :=
  ⟨m, fun _ hf ↦ hf⟩

/-- Every `fixedIdeal p m` is a maximal ideal of `𝒜 p` (part of `(R5)`). -/
theorem isMaximal_fixedIdeal (p : EntireWeight) (m : ℕ) : (fixedIdeal p m).IsMaximal := by
  have hker : fixedIdeal p m = RingHom.ker (charAlgHom p m : 𝒜 p →+* ℂ) := by
    ext f
    rw [mem_fixedIdeal_iff, RingHom.mem_ker, RingHom.coe_coe, charAlgHom_apply, mul_eq_zero,
      or_iff_right (Complex.ofReal_ne_zero.mpr (p.ne_zero m))]
  rw [hker]
  exact RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap ℂ (𝒜 p) c, by simp⟩

/-- Every fixed maximal ideal of `𝒜 p` equals `fixedIdeal p m` for some `m : ℕ` (part of `(R5)`).
-/
theorem eq_fixedIdeal_of_isFixedIdeal_of_isMaximal {I : Ideal (𝒜 p)}
    (hfix : IsFixedIdeal I) (hmax : I.IsMaximal) : ∃ m : ℕ, I = fixedIdeal p m := by
  obtain ⟨m, hm⟩ := hfix
  exact ⟨m, hmax.eq_of_le (isMaximal_fixedIdeal p m).ne_top fun f hf ↦ hm f hf⟩

end CitedProperties

end EntireHadamardAlgebra

end Papers.arxiv_2303_05316
