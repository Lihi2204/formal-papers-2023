module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. M Rashid, Feras Bani-Ahmad, "An
   estimate for the numerical radius of the Hilbert space operators and a numerical radius
   inequality", arXiv:2307.11135 (v1), https://arxiv.org/abs/2307.11135. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.ConjExponents
public import Papers.arxiv_2307_11135.Defs
import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy
import PaperLib.Analysis.PositiveOperator.JensenCFC
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Young-Refinement and Power-Sum Numerical Radius Inequalities for `arXiv:2307.11135v1`

This module formalizes the scalar Young and power-mean preliminaries and the operator power-sum
numerical radius inequalities in Section 3 (items 3.1–3.11, `MOHD-1.tex:653-840`) of
M. H. M. Rashid and Feras Bani-Ahmad, *An estimate for the numerical radius of the Hilbert space
operators and a numerical radius inequality* (`arXiv:2307.11135v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.11135».lemma_Jensen`: weighted geometric-arithmetic-power mean chain for
  positive real numbers.
* `Papers.«arxiv-2307.11135».lemma_alqad1`: Kittaneh–Manasrah quadratic refinement of the scalar
  Young inequality for Hölder-conjugate exponents.
* `Papers.«arxiv-2307.11135».lemma_alqad2_Eq3`,
  `Papers.«arxiv-2307.11135».lemma_alqad2_Eq4`,
  `Papers.«arxiv-2307.11135».lemma_alqad2_Eq5`: Manasrah–Kittaneh higher-power and `p = q = 2`
  scalar Young refinements.
* `Papers.«arxiv-2307.11135».lemma_Logain1`: power-sum convexity inequality
  `(∑ i, σ i) ^ r ≤ n ^ (r - 1) * ∑ i, σ i ^ r` for `1 ≤ r`.
* `Papers.«arxiv-2307.11135».thm_3_1`, `Papers.«arxiv-2307.11135».cor_3_2`,
  `Papers.«arxiv-2307.11135».cor_power_numericalRadius_rpow`: `r`-th power numerical radius
  bounds for `∑ i, D i ∘L C i ^ m ∘L A i`, `∑ i, C i ^ m`, and `C ^ m`.
* `Papers.«arxiv-2307.11135».thm_3_8`: weighted modulus-power numerical radius bound for
  `∑ i, D i ∘L C i ^ m ∘L A i` with `α ∈ (0, 1)` and `1 ≤ r`.
* `Papers.«arxiv-2307.11135».thm_N1`, `Papers.«arxiv-2307.11135».thm_N3`,
  `Papers.«arxiv-2307.11135».cor_N4`: Young-refined numerical radius bounds for
  `∑ i, D i ∘L C i ^ m ∘L A i` subtracting unit-sphere infima of `youngPowerGap` and
  `higherYoungPowerGap`.

## Source correspondence

`MOHD-1.tex`:
- `\label{Jensen}` (`MOHD-1.tex:653-658`) → `lemma_Jensen`.
- `\label{alqad1}`, `\label{Eq2}` (`MOHD-1.tex:662-668`) → `lemma_alqad1`.
- `\label{alqad2}`, `\label{Eq.3}`, `\label{Eq.4}`, `\label{Eq.5}` (`MOHD-1.tex:671-684`) →
  `lemma_alqad2_Eq3`, `lemma_alqad2_Eq4`, `lemma_alqad2_Eq5`.
- `\label{Logain1}`, `\label{hoopy1}` (`MOHD-1.tex:688-693`) → `lemma_Logain1`.
- `\label{thm3.1}`, `\label{Ineq.3.1}` (`MOHD-1.tex:695-718`) → `thm_3_1`.
- `\label{cor.3.2}`, `\label{Ineq.3.2}` (`MOHD-1.tex:721-727`) → `cor_3_2`.
- Unlabelled power corollary (`MOHD-1.tex:731-734`) → `cor_power_numericalRadius_rpow`.
- Weighted power-sum theorem (`MOHD-1.tex:736-763`) → `thm_3_8`.
- `\label{N1}`, `\label{N2}` (`MOHD-1.tex:766-794`) → `thm_N1`.
- `\label{N3}`, `\label{N4}` (`MOHD-1.tex:796-825`) → `thm_N3`.
- Unlabelled `k = 1, p = q = 2` corollary (`MOHD-1.tex:828-840`) → `cor_N4`.

## Formalization notes

* In `MOHD-1.tex:736-744`, the displayed inequality prints the prefactor `1 / (2 * m)` and writes
  `0 ≤ α ≤ 1` despite dividing exponents by `α` and `1 - α`, whereas every line of the proof
  (`MOHD-1.tex:749-760`) establishes the prefactor `1 / m` for `0 < α < 1` (the `1 / (2 * m)`
  prefactor is refuted in `Papers.«arxiv-2307.11135».counterexample_thm_3_8_half_prefactor`).
  `thm_3_8` formalizes the proof-verified `1 / m` bound for `α ∈ Set.Ioo 0 1`.
* In `\label{N1}` (`MOHD-1.tex:766-776`), the displayed bound prints the prefactor `1 / m` on the
  leading sum and omits the exponent `2` on `|(D_i C_i^{m-j})^*|` in `ψ(ξ)`, whereas the proof
  (`MOHD-1.tex:783-791`) establishes the prefactor `n / m` and the square-modulus remainder
  (both discrepancies are refuted in
  `Papers.«arxiv-2307.11135».counterexample_thm_N1_missing_n_and_sq`). `thm_N1` formalizes the
  sharp `n / m` inequality with `youngPowerGapInf`.
-/

public section

namespace Papers.arxiv_2307_11135

open scoped InnerProductSpace InnerProduct

/-! ### Scalar Mean and Young-Refinement Lemmas -/

section ScalarLemmas

private lemma jensen_nonneg {σ τ α r : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hr : 1 ≤ r) :
    σ ^ α * τ ^ (1 - α) ≤ α * σ + (1 - α) * τ ∧
      α * σ + (1 - α) * τ ≤ (α * σ ^ r + (1 - α) * τ ^ r) ^ (1 / r) := by
  have hα0 : 0 ≤ α := hα.1
  have hα1 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hsum : α + (1 - α) = 1 := add_sub_cancel α 1
  have hgm_am : σ ^ α * τ ^ (1 - α) ≤ α * σ + (1 - α) * τ :=
    Real.geom_mean_le_arith_mean2_weighted hα0 hα1 hσ hτ hsum
  refine ⟨hgm_am, ?_⟩
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hconv := (convexOn_rpow hr).2 hσ hτ hα0 hα1 hsum
  simp only [smul_eq_mul] at hconv
  have ham_nn : 0 ≤ α * σ + (1 - α) * τ := by positivity
  calc
    α * σ + (1 - α) * τ = ((α * σ + (1 - α) * τ) ^ r) ^ (1 / r) := by
      rw [← Real.rpow_mul ham_nn, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    _ ≤ (α * σ ^ r + (1 - α) * τ ^ r) ^ (1 / r) :=
      Real.rpow_le_rpow (Real.rpow_nonneg ham_nn r) hconv (by positivity)

/-- Weighted geometric-arithmetic-power mean chain
`σ ^ α * τ ^ (1 - α) ≤ α * σ + (1 - α) * τ ≤ (α * σ ^ r + (1 - α) * τ ^ r) ^ (1 / r)` for
`0 < σ`, `0 < τ`, `α ∈ [0, 1]`, and `1 ≤ r`. -/
theorem lemma_Jensen {σ τ α r : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hr : 1 ≤ r) :
    σ ^ α * τ ^ (1 - α) ≤ α * σ + (1 - α) * τ ∧
      α * σ + (1 - α) * τ ≤ (α * σ ^ r + (1 - α) * τ ^ r) ^ (1 / r) :=
  jensen_nonneg hσ.le hτ.le hα hr

private lemma alqad1_nonneg {σ τ p q : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hpq : p.HolderConjugate q) :
    σ * τ + min (1 / p) (1 / q) * (σ ^ (p / 2) - τ ^ (q / 2)) ^ 2 ≤
      σ ^ p / p + τ ^ q / q := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have h1q_nn : 0 ≤ 1 / q := div_nonneg zero_le_one hq_pos.le
  have hsub : 1 - 1 / q = 1 / p := by
    have hsum := hpq.inv_add_inv_eq_one
    simp only [one_div] at *
    linarith
  have h1q_le : 1 / q ≤ 1 := by
    have h1p_nn : 0 ≤ 1 / p := div_nonneg zero_le_one hp_pos.le
    linarith
  have hbase := Real.rpow_mul_rpow_add_min_sq_le
    (Real.rpow_nonneg hσ p) (Real.rpow_nonneg hτ q) ⟨h1q_nn, h1q_le⟩
  rw [hsub] at hbase
  have ha : (σ ^ p) ^ (1 / p) = σ := by
    rw [← Real.rpow_mul hσ, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hb : (τ ^ q) ^ (1 / q) = τ := by
    rw [← Real.rpow_mul hτ, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  have hsa : √(σ ^ p) = σ ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hσ, mul_one_div]
  have hsb : √(τ ^ q) = τ ^ (q / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ, mul_one_div]
  have hrhs : 1 / p * σ ^ p + 1 / q * τ ^ q = σ ^ p / p + τ ^ q / q := by ring
  rwa [ha, hb, hsa, hsb, hrhs] at hbase

/-- Kittaneh–Manasrah quadratic refinement of the scalar Young inequality for positive `σ`, `τ`
and Hölder-conjugate exponents `p`, `q`. -/
theorem lemma_alqad1 {σ τ p q : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hpq : p.HolderConjugate q) :
    σ * τ + min (1 / p) (1 / q) * (σ ^ (p / 2) - τ ^ (q / 2)) ^ 2 ≤
      σ ^ p / p + τ ^ q / q :=
  alqad1_nonneg hσ.le hτ.le hpq

/-- Manasrah–Kittaneh higher-power refinement of the scalar Young and power-mean inequality for
positive `σ`, `τ`, Hölder-conjugate exponents `p`, `q`, integer `1 ≤ m`, and `1 ≤ r`. -/
theorem lemma_alqad2_Eq3 {σ τ p q r : ℝ} {m : ℕ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hpq : p.HolderConjugate q) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (σ ^ (1 / p) * τ ^ (1 / q)) ^ m +
        min (1 / p) (1 / q) ^ m * (σ ^ ((m : ℝ) / 2) - τ ^ ((m : ℝ) / 2)) ^ 2 ≤
      (σ ^ r / p + τ ^ r / q) ^ ((m : ℝ) / r) :=
  Real.holderConjugate_rpow_pow_add_min_pow_sq_le hpq hσ.le hτ.le hm hr

/-- Symmetric `p = q = 2` specialization of the higher-power Young refinement for `0 < σ`,
`0 < τ`, `1 ≤ m`, and `1 ≤ r`. -/
theorem lemma_alqad2_Eq4 {σ τ r : ℝ} {m : ℕ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (√(σ * τ)) ^ m + (1 / (2 : ℝ) ^ m) * (σ ^ ((m : ℝ) / 2) - τ ^ ((m : ℝ) / 2)) ^ 2 ≤
      (2 : ℝ) ^ (-((m : ℝ) / r)) * (σ ^ r + τ ^ r) ^ ((m : ℝ) / r) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hbase := lemma_alqad2_Eq3 hσ hτ hpq hm hr
  have hsqrt : σ ^ (1 / (2 : ℝ)) * τ ^ (1 / (2 : ℝ)) = √(σ * τ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hσ.le]
  have hmin : min (1 / (2 : ℝ)) (1 / (2 : ℝ)) ^ m = 1 / (2 : ℝ) ^ m := by
    rw [min_self, one_div_pow]
  have hrhs : (σ ^ r / 2 + τ ^ r / 2) ^ ((m : ℝ) / r) =
      (2 : ℝ) ^ (-((m : ℝ) / r)) * (σ ^ r + τ ^ r) ^ ((m : ℝ) / r) := by
    have hsum_nn : 0 ≤ σ ^ r + τ ^ r :=
      add_nonneg (Real.rpow_nonneg hσ.le r) (Real.rpow_nonneg hτ.le r)
    have half_rewrite : σ ^ r / 2 + τ ^ r / 2 = (2 : ℝ)⁻¹ * (σ ^ r + τ ^ r) := by ring
    rw [half_rewrite, Real.mul_rpow (by positivity) hsum_nn,
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
  rwa [hsqrt, hmin, hrhs] at hbase

/-- Symmetric `m = 1`, `p = q = 2` specialization of the scalar Young refinement for `0 < σ`,
`0 < τ`, and `1 ≤ r`. -/
theorem lemma_alqad2_Eq5 {σ τ r : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hr : 1 ≤ r) :
    √(σ * τ) + (1 / 2 : ℝ) * (√σ - √τ) ^ 2 ≤
      (2 : ℝ) ^ (-(1 / r)) * (σ ^ r + τ ^ r) ^ (1 / r) := by
  have h := lemma_alqad2_Eq4 hσ hτ (le_rfl : 1 ≤ 1) hr
  simpa only [pow_one, Nat.cast_one, Real.sqrt_eq_rpow] using h

private lemma rpow_sum_le_nonneg {n : ℕ} {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    {r : ℝ} (hr : 1 ≤ r) :
    (∑ i : Fin n, σ i) ^ r ≤ (n : ℝ) ^ (r - 1) * ∑ i : Fin n, σ i ^ r := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin n)) σ hr
  have habs_lhs : (∑ i ∈ Finset.univ, |σ i|) = ∑ i : Fin n, σ i :=
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hσ i)
  have habs_rhs : (∑ i ∈ Finset.univ, |σ i| ^ r) = ∑ i : Fin n, σ i ^ r :=
    Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hσ i)]
  rw [habs_lhs, habs_rhs, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Power-sum convexity inequality `(∑ i, σ i) ^ r ≤ n ^ (r - 1) * ∑ i, σ i ^ r` for positive
real families `σ` and `1 ≤ r`. -/
theorem lemma_Logain1 {n : ℕ} {σ : Fin n → ℝ} (hσ : ∀ i, 0 < σ i) {r : ℝ} (hr : 1 ≤ r) :
    (∑ i : Fin n, σ i) ^ r ≤ (n : ℝ) ^ (r - 1) * ∑ i : Fin n, σ i ^ r :=
  rpow_sum_le_nonneg (fun i ↦ (hσ i).le) hr

private lemma one_div_mul_sum_Icc_const {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    (1 / (m : ℝ)) * ∑ _j ∈ Finset.Icc 1 m, c = c := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : (Finset.Icc 1 m).card = m := by
    rw [Nat.card_Icc]
    omega
  rw [Finset.sum_const, nsmul_eq_mul, hcard, one_div, inv_mul_cancel_left₀ hm_ne]

private lemma sqrt_mul_sqrt_le_half_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (x + y) := by
  have hj := (jensen_nonneg (α := (1 / 2 : ℝ)) hx hy ⟨by norm_num, by norm_num⟩ le_rfl).1
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12] at hj
  linarith

private lemma avg_sub_bound {ι : Type*} (s : Finset ι) {m c r₀ : ℝ}
    (hm : 0 ≤ 1 / m) (f d : ι → ℝ)
    {lhs : ℝ} (hconst : (1 / m) * ∑ _j ∈ s, lhs = lhs)
    (hj : ∀ j ∈ s, lhs ≤ c * f j - c * r₀ * d j) :
    lhs ≤ (c / m) * (∑ j ∈ s, f j) - r₀ * ((c / m) * (∑ j ∈ s, d j)) := by
  calc
    lhs = (1 / m) * ∑ _j ∈ s, lhs := hconst.symm
    _ ≤ (1 / m) * ∑ j ∈ s, (c * f j - c * r₀ * d j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hj) hm
    _ = (c / m) * (∑ j ∈ s, f j) - r₀ * ((c / m) * (∑ j ∈ s, d j)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

end ScalarLemmas

/-! ### Operator Power-Sum and Young-Refinement Inequalities -/

section OperatorPowerSums

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma re_inner_nonneg_of_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P) (ξ : H) :
    0 ≤ RCLike.re ⟪ξ, P ξ⟫_ℂ := by
  simpa using (ContinuousLinearMap.le_def.mp hP).re_inner_nonneg_right ξ

private lemma re_inner_le_opNorm (S : H →L[ℂ] H) {ξ : H} (hξ : ‖ξ‖ = 1) :
    RCLike.re ⟪ξ, S ξ⟫_ℂ ≤ ‖S‖ := by
  calc
    RCLike.re ⟪ξ, S ξ⟫_ℂ ≤ ‖⟪ξ, S ξ⟫_ℂ‖ := RCLike.re_le_norm _
    _ ≤ ‖ξ‖ * ‖S ξ‖ := norm_inner_le_norm ξ (S ξ)
    _ ≤ ‖ξ‖ * (‖S‖ * ‖ξ‖) :=
      mul_le_mul_of_nonneg_left (S.le_opNorm ξ) (norm_nonneg ξ)
    _ = ‖S‖ := by rw [hξ, one_mul, mul_one]

private lemma sum_re_inner {ι : Type*} (s : Finset ι) (F : ι → H →L[ℂ] H) (ξ : H) :
    (∑ i ∈ s, RCLike.re ⟪ξ, (F i) ξ⟫_ℂ) = RCLike.re ⟪ξ, (∑ i ∈ s, F i) ξ⟫_ℂ := by
  rw [sum_apply, inner_sum, map_sum]

private lemma re_inner_add (X Y : H →L[ℂ] H) (ξ : H) :
    RCLike.re ⟪ξ, X ξ⟫_ℂ + RCLike.re ⟪ξ, Y ξ⟫_ℂ = RCLike.re ⟪ξ, (X + Y) ξ⟫_ℂ := by
  rw [add_apply, inner_add_right, map_add]

private lemma re_inner_weighted_add (a b : ℝ) (X Y : H →L[ℂ] H) (ξ : H) :
    a * RCLike.re ⟪ξ, X ξ⟫_ℂ + b * RCLike.re ⟪ξ, Y ξ⟫_ℂ =
      RCLike.re ⟪ξ, (a • X + b • Y) ξ⟫_ℂ := by
  rw [add_apply, ← Complex.coe_smul, ← Complex.coe_smul, smul_apply, smul_apply,
    inner_add_right, inner_smul_right, inner_smul_right]
  simp

private lemma comp_pow_split {m j : ℕ} (hj : j ∈ Finset.Icc 1 m) (A C D : H →L[ℂ] H) :
    (D ∘L (C ^ (m - j))) ∘L ((C ^ j) ∘L A) = D ∘L (C ^ m) ∘L A := by
  have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
  have hpow : (C ^ (m - j)) ∘L (C ^ j) = C ^ m := by
    rw [← ContinuousLinearMap.mul_def, ← pow_add, Nat.sub_add_cancel hj_le]
  calc
    (D ∘L (C ^ (m - j))) ∘L ((C ^ j) ∘L A)
        = D ∘L (((C ^ (m - j)) ∘L (C ^ j)) ∘L A) := by
          ext x
          simp
    _ = D ∘L (C ^ m) ∘L A := by rw [hpow]

private lemma norm_inner_sum_pow_split_le {n m j : ℕ} (hj : j ∈ Finset.Icc 1 m)
    (A C D : Fin n → H →L[ℂ] H) (ξ : H) :
    ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ ≤
      ∑ i : Fin n, ‖⟪ξ, ((D i ∘L (C i ^ (m - j))) ∘L ((C i ^ j) ∘L A i)) ξ⟫_ℂ‖ := by
  have hsplit : (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) =
      ∑ i : Fin n, (D i ∘L (C i ^ (m - j))) ∘L ((C i ^ j) ∘L A i) :=
    Finset.sum_congr rfl fun i _ ↦ (comp_pow_split hj (A i) (C i) (D i)).symm
  rw [hsplit, sum_apply, inner_sum]
  exact norm_sum_le _ _

private lemma norm_inner_sum_pow_split_pow_le {n m j s : ℕ} (hj : j ∈ Finset.Icc 1 m)
    (hs : 1 ≤ s) (A C D : Fin n → H →L[ℂ] H) (ξ : H) :
    ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ ^ s ≤
      (n : ℝ) ^ (s - 1) * ∑ i : Fin n,
        ‖⟪ξ, ((D i ∘L (C i ^ (m - j))) ∘L ((C i ^ j) ∘L A i)) ξ⟫_ℂ‖ ^ s := by
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  have hlog := rpow_sum_le_nonneg
    (σ := fun i ↦ ‖⟪ξ, ((D i ∘L (C i ^ (m - j))) ∘L ((C i ^ j) ∘L A i)) ξ⟫_ℂ‖)
    (fun _ ↦ norm_nonneg _) hs_real
  have hexp : (s : ℝ) - 1 = ((s - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hs, Nat.cast_one]
  rw [hexp] at hlog
  simp only [Real.rpow_natCast] at hlog
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_sum_pow_split_le hj A C D ξ) s).trans hlog

private lemma numericalRadius_rpow_le_of_forall_unit {T : H →L[ℂ] H} {r c : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (h : ∀ ξ : H, ‖ξ‖ = 1 → ‖⟪ξ, T ξ⟫_ℂ‖ ^ r ≤ c) :
    T.numericalRadius ^ r ≤ c := by
  have hw_le : T.numericalRadius ≤ c ^ (1 / r) := by
    rw [ContinuousLinearMap.numericalRadius_le_iff (Real.rpow_nonneg hc _)]
    intro ξ hξ
    have hn_nn : 0 ≤ ‖⟪ξ, T ξ⟫_ℂ‖ := norm_nonneg _
    calc
      ‖⟪ξ, T ξ⟫_ℂ‖ = (‖⟪ξ, T ξ⟫_ℂ‖ ^ r) ^ (1 / r) := by
        rw [← Real.rpow_mul hn_nn, mul_one_div_cancel hr.ne', Real.rpow_one]
      _ ≤ c ^ (1 / r) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hn_nn r) (h ξ hξ) (div_nonneg zero_le_one hr.le)
  calc
    T.numericalRadius ^ r ≤ (c ^ (1 / r)) ^ r :=
      Real.rpow_le_rpow T.numericalRadius_nonneg hw_le hr.le
    _ = c := by
      rw [← Real.rpow_mul hc, one_div_mul_cancel hr.ne', Real.rpow_one]

private lemma numericalRadius_pow_le_of_forall_unit [Nontrivial H] {T : H →L[ℂ] H}
    {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (h : ∀ ξ : H, ‖ξ‖ = 1 → ‖⟪ξ, T ξ⟫_ℂ‖ ^ k ≤ c) :
    T.numericalRadius ^ k ≤ c := by
  have hne : (Metric.sphere (0 : H) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  rcases hne with ⟨ξ₀, hξ₀⟩
  have hξ₀_norm : ‖ξ₀‖ = 1 := by simpa using hξ₀
  have hc : 0 ≤ c := (pow_nonneg (norm_nonneg _) k).trans (h ξ₀ hξ₀_norm)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow := numericalRadius_rpow_le_of_forall_unit hk_pos hc fun ξ hξ ↦ by
    rw [Real.rpow_natCast]
    exact h ξ hξ
  rwa [Real.rpow_natCast] at hrpow

variable [CompleteSpace H]

private lemma re_inner_modulus_sq (X : H →L[ℂ] H) (ξ : H) :
    RCLike.re ⟪ξ, (X.modulus ^ 2) ξ⟫_ℂ = ‖X ξ‖ ^ 2 := by
  have hsq : X.modulus ^ 2 = X† ∘L X := by
    rw [sq, ContinuousLinearMap.mul_def, X.modulus_comp_modulus]
  rw [hsq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma re_inner_modulus_sq_nonneg (X : H →L[ℂ] H) (ξ : H) :
    0 ≤ RCLike.re ⟪ξ, (X.modulus ^ 2) ξ⟫_ℂ := by
  rw [re_inner_modulus_sq]
  positivity

private lemma re_inner_modulus_rpow_nonneg (X : H →L[ℂ] H) (s : ℝ) (ξ : H) :
    0 ≤ RCLike.re ⟪ξ, (X.modulus ^ s) ξ⟫_ℂ :=
  re_inner_nonneg_of_nonneg (CFC.rpow_nonneg (a := X.modulus) (y := s)) ξ

private lemma norm_inner_comp_sq_le (U V : H →L[ℂ] H) (ξ : H) :
    ‖⟪ξ, (V ∘L U) ξ⟫_ℂ‖ ^ 2 ≤
      RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ * RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ := by
  rw [re_inner_modulus_sq, re_inner_modulus_sq]
  have hcs : ‖⟪ξ, (V ∘L U) ξ⟫_ℂ‖ ≤ ‖U ξ‖ * ‖(V†) ξ‖ := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
    exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
  calc
    ‖⟪ξ, (V ∘L U) ξ⟫_ℂ‖ ^ 2 ≤ (‖U ξ‖ * ‖(V†) ξ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = ‖U ξ‖ ^ 2 * ‖(V†) ξ‖ ^ 2 := mul_pow _ _ 2

private lemma norm_inner_comp_le_sqrt (U V : H →L[ℂ] H) (ξ : H) :
    ‖⟪ξ, (V ∘L U) ξ⟫_ℂ‖ ≤
      (RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ *
        RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ) ^ (1 / 2 : ℝ) := by
  rw [re_inner_modulus_sq, re_inner_modulus_sq, ← mul_pow, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
  exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)

private lemma modulus_sq_eq_rpow_two (X : H →L[ℂ] H) :
    X.modulus ^ (2 : ℕ) = X.modulus ^ (2 : ℝ) := by
  simpa using (CFC.rpow_natCast X.modulus 2 X.modulus_nonneg).symm

private lemma re_inner_modulus_sq_rpow_le (X : H →L[ℂ] H) {s : ℝ} (hs : 1 ≤ s)
    {ξ : H} (hξ : ‖ξ‖ = 1) :
    (RCLike.re ⟪ξ, (X.modulus ^ 2) ξ⟫_ℂ) ^ s ≤
      RCLike.re ⟪ξ, (X.modulus ^ (2 * s)) ξ⟫_ℂ := by
  rw [modulus_sq_eq_rpow_two]
  have hP2 : 0 ≤ X.modulus ^ (2 : ℝ) := CFC.rpow_nonneg (a := X.modulus) (y := 2)
  have hhm := ContinuousLinearMap.re_inner_rpow_le hP2 hs hξ
  have hrpow : (X.modulus ^ (2 : ℝ)) ^ s = X.modulus ^ (2 * s) :=
    CFC.rpow_rpow_of_exponent_nonneg X.modulus 2 s zero_le_two (zero_le_one.trans hs)
      X.modulus_nonneg
  rwa [hrpow] at hhm

private lemma re_inner_modulus_sq_le_rpow (X : H →L[ℂ] H) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {ξ : H} (hξ : ‖ξ‖ = 1) :
    RCLike.re ⟪ξ, (X.modulus ^ 2) ξ⟫_ℂ ≤
      (RCLike.re ⟪ξ, (X.modulus ^ (2 / α)) ξ⟫_ℂ) ^ α := by
  rw [modulus_sq_eq_rpow_two]
  have hP : 0 ≤ X.modulus ^ (2 / α) := CFC.rpow_nonneg (a := X.modulus) (y := 2 / α)
  have hrpow : (X.modulus ^ (2 / α)) ^ α = X.modulus ^ (2 : ℝ) := by
    rw [CFC.rpow_rpow_of_exponent_nonneg X.modulus (2 / α) α (by positivity) hα0.le
      X.modulus_nonneg, div_mul_cancel₀ 2 hα0.ne']
  rw [← hrpow]
  exact ContinuousLinearMap.re_inner_le_rpow hP hα0 hα1 hξ

private lemma re_inner_modulus_rpow_rpow_le (X : H →L[ℂ] H) {c r : ℝ}
    (hc : 0 ≤ c) (hr : 1 ≤ r) {ξ : H} (hξ : ‖ξ‖ = 1) :
    (RCLike.re ⟪ξ, (X.modulus ^ c) ξ⟫_ℂ) ^ r ≤
      RCLike.re ⟪ξ, (X.modulus ^ (c * r)) ξ⟫_ℂ := by
  have hP : 0 ≤ X.modulus ^ c := CFC.rpow_nonneg (a := X.modulus) (y := c)
  have hhm := ContinuousLinearMap.re_inner_rpow_le hP hr hξ
  have hrpow : (X.modulus ^ c) ^ r = X.modulus ^ (c * r) :=
    CFC.rpow_rpow_of_exponent_nonneg X.modulus c r hc (zero_le_one.trans hr) X.modulus_nonneg
  rwa [hrpow] at hhm

private lemma rpow_term_bound_thm_3_1 (U V : H →L[ℂ] H) {r : ℝ} (hr : 1 ≤ r)
    {ξ : H} (hξ : ‖ξ‖ = 1) :
    ‖⟪ξ, (V ∘L U) ξ⟫_ℂ‖ ^ r ≤
      (1 / 2 : ℝ) * RCLike.re ⟪ξ, (U.modulus ^ (2 * r) + (V†).modulus ^ (2 * r)) ξ⟫_ℂ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have ha_nn : 0 ≤ RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ := re_inner_modulus_sq_nonneg U ξ
  have hb_nn : 0 ≤ RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ := re_inner_modulus_sq_nonneg (V†) ξ
  have hA_nn : 0 ≤ RCLike.re ⟪ξ, (U.modulus ^ (2 * r)) ξ⟫_ℂ :=
    re_inner_modulus_rpow_nonneg U (2 * r) ξ
  have hB_nn : 0 ≤ RCLike.re ⟪ξ, ((V†).modulus ^ (2 * r)) ξ⟫_ℂ :=
    re_inner_modulus_rpow_nonneg (V†) (2 * r) ξ
  have ha_half : (RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ) ^ (r / 2) ≤
      (RCLike.re ⟪ξ, (U.modulus ^ (2 * r)) ξ⟫_ℂ) ^ (1 / 2 : ℝ) := by
    rw [show r / 2 = r * (1 / 2 : ℝ) by ring, Real.rpow_mul ha_nn]
    exact Real.rpow_le_rpow (Real.rpow_nonneg ha_nn r)
      (re_inner_modulus_sq_rpow_le U hr hξ) (by norm_num)
  have hb_half : (RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ) ^ (r / 2) ≤
      (RCLike.re ⟪ξ, ((V†).modulus ^ (2 * r)) ξ⟫_ℂ) ^ (1 / 2 : ℝ) := by
    rw [show r / 2 = r * (1 / 2 : ℝ) by ring, Real.rpow_mul hb_nn]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hb_nn r)
      (re_inner_modulus_sq_rpow_le (V†) hr hξ) (by norm_num)
  calc
    ‖⟪ξ, (V ∘L U) ξ⟫_ℂ‖ ^ r
        ≤ ((RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ *
            RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ) ^ (1 / 2 : ℝ)) ^ r :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_inner_comp_le_sqrt U V ξ) hr_pos.le
    _ = (RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ) ^ (r / 2) *
          (RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ) ^ (r / 2) := by
        rw [← Real.rpow_mul (mul_nonneg ha_nn hb_nn), one_div_mul_eq_div,
          Real.mul_rpow ha_nn hb_nn]
    _ ≤ (RCLike.re ⟪ξ, (U.modulus ^ (2 * r)) ξ⟫_ℂ) ^ (1 / 2 : ℝ) *
          (RCLike.re ⟪ξ, ((V†).modulus ^ (2 * r)) ξ⟫_ℂ) ^ (1 / 2 : ℝ) :=
        mul_le_mul ha_half hb_half (Real.rpow_nonneg hb_nn _) (Real.rpow_nonneg hA_nn _)
    _ ≤ (1 / 2 : ℝ) *
          (RCLike.re ⟪ξ, (U.modulus ^ (2 * r)) ξ⟫_ℂ +
            RCLike.re ⟪ξ, ((V†).modulus ^ (2 * r)) ξ⟫_ℂ) :=
        sqrt_mul_sqrt_le_half_add hA_nn hB_nn
    _ = (1 / 2 : ℝ) *
          RCLike.re ⟪ξ, (U.modulus ^ (2 * r) + (V†).modulus ^ (2 * r)) ξ⟫_ℂ := by
        rw [re_inner_add]

/-- Power numerical radius inequality for finite operator sums `∑ i, D i ∘L C i ^ m ∘L A i` and
exponents `1 ≤ r`. -/
theorem thm_3_1 {n m : ℕ} (hm : 1 ≤ m) (A C D : Fin n → H →L[ℂ] H) {r : ℝ} (hr : 1 ≤ r) :
    (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i).numericalRadius ^ r ≤
      ((n : ℝ) ^ (r - 1) / (2 * (m : ℝ))) *
        ∑ j ∈ Finset.Icc 1 m,
          ‖∑ i : Fin n, (((C i ^ j) ∘L A i).modulus ^ (2 * r) +
            ((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r))‖ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hc_nn : 0 ≤ ((n : ℝ) ^ (r - 1) / (2 * (m : ℝ))) *
      ∑ j ∈ Finset.Icc 1 m,
        ‖∑ i : Fin n, (((C i ^ j) ∘L A i).modulus ^ (2 * r) +
          ((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r))‖ :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine numericalRadius_rpow_le_of_forall_unit hr_pos hc_nn fun ξ hξ ↦ ?_
  have hfor_j : ∀ j ∈ Finset.Icc 1 m,
      ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ ^ r ≤
        ((n : ℝ) ^ (r - 1) / 2) *
          ‖∑ i : Fin n, (((C i ^ j) ∘L A i).modulus ^ (2 * r) +
            ((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r))‖ := by
    intro j hj
    have hstep1 : ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ ^ r ≤
        (n : ℝ) ^ (r - 1) *
          ∑ i : Fin n, ‖⟪ξ, ((D i ∘L (C i ^ (m - j))) ∘L ((C i ^ j) ∘L A i)) ξ⟫_ℂ‖ ^ r :=
      (Real.rpow_le_rpow (norm_nonneg _)
        (norm_inner_sum_pow_split_le hj A C D ξ) hr_pos.le).trans
        (rpow_sum_le_nonneg (fun _ ↦ norm_nonneg _) hr)
    have hsum_i :
        ∑ i : Fin n, ‖⟪ξ, ((D i ∘L (C i ^ (m - j))) ∘L ((C i ^ j) ∘L A i)) ξ⟫_ℂ‖ ^ r ≤
          (1 / 2 : ℝ) * ‖∑ i : Fin n, (((C i ^ j) ∘L A i).modulus ^ (2 * r) +
            ((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r))‖ := by
      calc
        ∑ i : Fin n, ‖⟪ξ, ((D i ∘L (C i ^ (m - j))) ∘L ((C i ^ j) ∘L A i)) ξ⟫_ℂ‖ ^ r
            ≤ ∑ i : Fin n, (1 / 2 : ℝ) *
                RCLike.re ⟪ξ, (((C i ^ j) ∘L A i).modulus ^ (2 * r) +
                  ((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r)) ξ⟫_ℂ :=
              Finset.sum_le_sum fun i _ ↦
                rpow_term_bound_thm_3_1 ((C i ^ j) ∘L A i) (D i ∘L (C i ^ (m - j))) hr hξ
        _ = (1 / 2 : ℝ) * RCLike.re ⟪ξ, (∑ i : Fin n,
              (((C i ^ j) ∘L A i).modulus ^ (2 * r) +
                ((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r))) ξ⟫_ℂ := by
              rw [← Finset.mul_sum, sum_re_inner]
        _ ≤ (1 / 2 : ℝ) * ‖∑ i : Fin n, (((C i ^ j) ∘L A i).modulus ^ (2 * r) +
              ((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r))‖ :=
              mul_le_mul_of_nonneg_left (re_inner_le_opNorm _ hξ) (by norm_num)
    calc
      ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ ^ r
          ≤ (n : ℝ) ^ (r - 1) * ((1 / 2 : ℝ) *
              ‖∑ i : Fin n, (((C i ^ j) ∘L A i).modulus ^ (2 * r) +
                ((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r))‖) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hsum_i
              (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      _ = ((n : ℝ) ^ (r - 1) / 2) *
            ‖∑ i : Fin n, (((C i ^ j) ∘L A i).modulus ^ (2 * r) +
              ((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r))‖ := by
            ring
  calc
    ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ ^ r
        = (1 / (m : ℝ)) * ∑ _j ∈ Finset.Icc 1 m,
            ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ ^ r :=
          (one_div_mul_sum_Icc_const hm _).symm
    _ ≤ (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m,
          ((n : ℝ) ^ (r - 1) / 2) *
            ‖∑ i : Fin n, (((C i ^ j) ∘L A i).modulus ^ (2 * r) +
              ((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r))‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfor_j) (by positivity)
    _ = ((n : ℝ) ^ (r - 1) / (2 * (m : ℝ))) *
          ∑ j ∈ Finset.Icc 1 m,
            ‖∑ i : Fin n, (((C i ^ j) ∘L A i).modulus ^ (2 * r) +
              ((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r))‖ := by
        rw [← Finset.mul_sum]
        ring

/-- Power numerical radius inequality for sums of operator powers `∑ i, C i ^ m` and `1 ≤ r`. -/
theorem cor_3_2 {n m : ℕ} (hm : 1 ≤ m) (C : Fin n → H →L[ℂ] H) {r : ℝ} (hr : 1 ≤ r) :
    (∑ i : Fin n, C i ^ m).numericalRadius ^ r ≤
      ((n : ℝ) ^ (r - 1) / (2 * (m : ℝ))) *
        ∑ j ∈ Finset.Icc 1 m,
          ‖∑ i : Fin n, ((C i ^ j).modulus ^ (2 * r) +
            ((C i ^ (m - j))†).modulus ^ (2 * r))‖ := by
  have h := thm_3_1 hm (fun _ ↦ (1 : H →L[ℂ] H)) C (fun _ ↦ (1 : H →L[ℂ] H)) hr
  simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.id_comp] using h

/-- Power numerical radius inequality for a single operator power `C ^ m` and `1 ≤ r`. -/
theorem cor_power_numericalRadius_rpow {m : ℕ} (hm : 1 ≤ m) (C : H →L[ℂ] H) {r : ℝ}
    (hr : 1 ≤ r) :
    (C ^ m).numericalRadius ^ r ≤
      (1 / (2 * (m : ℝ))) *
        ∑ j ∈ Finset.Icc 1 m,
          ‖(C ^ j).modulus ^ (2 * r) + ((C ^ (m - j))†).modulus ^ (2 * r)‖ := by
  have h := cor_3_2 hm (fun _ : Fin 1 ↦ C) hr
  simpa only [Fin.sum_univ_one, Nat.cast_one, Real.one_rpow] using h

private lemma weighted_term_bound_thm_3_8 (U V : H →L[ℂ] H) {α r : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hr : 1 ≤ r) {ξ : H} (hξ : ‖ξ‖ = 1) :
    ‖⟪ξ, (V ∘L U) ξ⟫_ℂ‖ ≤
      ‖α • (U.modulus ^ (2 * r / α)) +
        (1 - α) • ((V†).modulus ^ (2 * r / (1 - α)))‖ ^ (1 / (2 * r)) := by
  have hα0 : 0 < α := hα.1
  have hα1 : 0 < 1 - α := sub_pos.mpr hα.2
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have ha_nn : 0 ≤ RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ := re_inner_modulus_sq_nonneg U ξ
  have hb_nn : 0 ≤ RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ := re_inner_modulus_sq_nonneg (V†) ξ
  have hσ_nn : 0 ≤ RCLike.re ⟪ξ, (U.modulus ^ (2 / α)) ξ⟫_ℂ :=
    re_inner_modulus_rpow_nonneg U (2 / α) ξ
  have hτ_nn : 0 ≤ RCLike.re ⟪ξ, ((V†).modulus ^ (2 / (1 - α))) ξ⟫_ℂ :=
    re_inner_modulus_rpow_nonneg (V†) (2 / (1 - α)) ξ
  have ha_le : RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ ≤
      (RCLike.re ⟪ξ, (U.modulus ^ (2 / α)) ξ⟫_ℂ) ^ α :=
    re_inner_modulus_sq_le_rpow U hα0 hα.2.le hξ
  have hb_le : RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ ≤
      (RCLike.re ⟪ξ, ((V†).modulus ^ (2 / (1 - α))) ξ⟫_ℂ) ^ (1 - α) :=
    re_inner_modulus_sq_le_rpow (V†) hα1 (by linarith) hξ
  have hprod_le : RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ * RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ ≤
      (RCLike.re ⟪ξ, (U.modulus ^ (2 / α)) ξ⟫_ℂ) ^ α *
        (RCLike.re ⟪ξ, ((V†).modulus ^ (2 / (1 - α))) ξ⟫_ℂ) ^ (1 - α) :=
    mul_le_mul ha_le hb_le hb_nn (Real.rpow_nonneg hσ_nn α)
  have hjens := jensen_nonneg hσ_nn hτ_nn ⟨hα0.le, hα.2.le⟩ hr
  have hgm_pm := hjens.1.trans hjens.2
  have hσr_le : (RCLike.re ⟪ξ, (U.modulus ^ (2 / α)) ξ⟫_ℂ) ^ r ≤
      RCLike.re ⟪ξ, (U.modulus ^ (2 * r / α)) ξ⟫_ℂ := by
    have h := re_inner_modulus_rpow_rpow_le U (c := 2 / α) (by positivity) hr hξ
    rwa [show 2 / α * r = 2 * r / α by ring] at h
  have hτr_le : (RCLike.re ⟪ξ, ((V†).modulus ^ (2 / (1 - α))) ξ⟫_ℂ) ^ r ≤
      RCLike.re ⟪ξ, ((V†).modulus ^ (2 * r / (1 - α))) ξ⟫_ℂ := by
    have h := re_inner_modulus_rpow_rpow_le (V†) (c := 2 / (1 - α)) (by positivity) hr hξ
    rwa [show 2 / (1 - α) * r = 2 * r / (1 - α) by ring] at h
  have hcomb_le :
      α * (RCLike.re ⟪ξ, (U.modulus ^ (2 / α)) ξ⟫_ℂ) ^ r +
          (1 - α) * (RCLike.re ⟪ξ, ((V†).modulus ^ (2 / (1 - α))) ξ⟫_ℂ) ^ r ≤
        ‖α • (U.modulus ^ (2 * r / α)) +
          (1 - α) • ((V†).modulus ^ (2 * r / (1 - α)))‖ := by
    calc
      α * (RCLike.re ⟪ξ, (U.modulus ^ (2 / α)) ξ⟫_ℂ) ^ r +
          (1 - α) * (RCLike.re ⟪ξ, ((V†).modulus ^ (2 / (1 - α))) ξ⟫_ℂ) ^ r
          ≤ α * RCLike.re ⟪ξ, (U.modulus ^ (2 * r / α)) ξ⟫_ℂ +
              (1 - α) * RCLike.re ⟪ξ, ((V†).modulus ^ (2 * r / (1 - α))) ξ⟫_ℂ :=
            add_le_add (mul_le_mul_of_nonneg_left hσr_le hα0.le)
              (mul_le_mul_of_nonneg_left hτr_le hα1.le)
      _ = RCLike.re ⟪ξ, (α • (U.modulus ^ (2 * r / α)) +
            (1 - α) • ((V†).modulus ^ (2 * r / (1 - α)))) ξ⟫_ℂ :=
          re_inner_weighted_add _ _ _ _ ξ
      _ ≤ ‖α • (U.modulus ^ (2 * r / α)) +
            (1 - α) • ((V†).modulus ^ (2 * r / (1 - α)))‖ :=
          re_inner_le_opNorm _ hξ
  have hpm_nn : 0 ≤ α * (RCLike.re ⟪ξ, (U.modulus ^ (2 / α)) ξ⟫_ℂ) ^ r +
      (1 - α) * (RCLike.re ⟪ξ, ((V†).modulus ^ (2 / (1 - α))) ξ⟫_ℂ) ^ r := by
    positivity
  calc
    ‖⟪ξ, (V ∘L U) ξ⟫_ℂ‖
        ≤ (RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ *
            RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ) ^ (1 / 2 : ℝ) :=
          norm_inner_comp_le_sqrt U V ξ
    _ ≤ ((α * (RCLike.re ⟪ξ, (U.modulus ^ (2 / α)) ξ⟫_ℂ) ^ r +
          (1 - α) * (RCLike.re ⟪ξ, ((V†).modulus ^ (2 / (1 - α))) ξ⟫_ℂ) ^ r) ^
            (1 / r)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg ha_nn hb_nn) (hprod_le.trans hgm_pm) (by norm_num)
    _ = (α * (RCLike.re ⟪ξ, (U.modulus ^ (2 / α)) ξ⟫_ℂ) ^ r +
          (1 - α) * (RCLike.re ⟪ξ, ((V†).modulus ^ (2 / (1 - α))) ξ⟫_ℂ) ^ r) ^
            (1 / (2 * r)) := by
        rw [← Real.rpow_mul hpm_nn]
        congr 1
        ring
    _ ≤ ‖α • (U.modulus ^ (2 * r / α)) +
          (1 - α) • ((V†).modulus ^ (2 * r / (1 - α)))‖ ^ (1 / (2 * r)) :=
        Real.rpow_le_rpow hpm_nn hcomb_le (by positivity)

/-- Weighted modulus-power numerical radius bound for `∑ i, D i ∘L C i ^ m ∘L A i` with
`α ∈ (0, 1)`, `1 ≤ m`, and `1 ≤ r`. -/
theorem thm_3_8 {n m : ℕ} (hm : 1 ≤ m) (A C D : Fin n → H →L[ℂ] H) {α r : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hr : 1 ≤ r) :
    (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i).numericalRadius ≤
      (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
        ‖α • (((C i ^ j) ∘L A i).modulus ^ (2 * r / α)) +
          (1 - α) • (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r / (1 - α)))‖ ^
            (1 / (2 * r)) := by
  have hc_nn : 0 ≤ (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
      ‖α • (((C i ^ j) ∘L A i).modulus ^ (2 * r / α)) +
        (1 - α) • (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r / (1 - α)))‖ ^
          (1 / (2 * r)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  rw [ContinuousLinearMap.numericalRadius_le_iff hc_nn]
  intro ξ hξ
  have hfor_j : ∀ j ∈ Finset.Icc 1 m,
      ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ ≤
        ∑ i : Fin n,
          ‖α • (((C i ^ j) ∘L A i).modulus ^ (2 * r / α)) +
            (1 - α) • (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r / (1 - α)))‖ ^
              (1 / (2 * r)) := by
    intro j hj
    exact (norm_inner_sum_pow_split_le hj A C D ξ).trans (Finset.sum_le_sum fun i _ ↦
      weighted_term_bound_thm_3_8 ((C i ^ j) ∘L A i) (D i ∘L (C i ^ (m - j))) hα hr hξ)
  calc
    ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖
        = (1 / (m : ℝ)) * ∑ _j ∈ Finset.Icc 1 m,
            ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ :=
          (one_div_mul_sum_Icc_const hm _).symm
    _ ≤ (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
          ‖α • (((C i ^ j) ∘L A i).modulus ^ (2 * r / α)) +
            (1 - α) • (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * r / (1 - α)))‖ ^
              (1 / (2 * r)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfor_j) (by positivity)

private lemma sq_term_bound_thm_N1 (U V : H →L[ℂ] H) {p q : ℝ} (hpq : p.HolderConjugate q)
    {ξ : H} (hξ : ‖ξ‖ = 1) :
    ‖⟪ξ, (V ∘L U) ξ⟫_ℂ‖ ^ 2 ≤
      RCLike.re ⟪ξ, ((1 / p) • (U.modulus ^ (2 * p)) +
        (1 / q) • ((V†).modulus ^ (2 * q))) ξ⟫_ℂ -
        min (1 / p) (1 / q) *
          ((RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ) ^ (p / 2) -
            (RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ) ^ (q / 2)) ^ 2 := by
  have hp1 : 1 ≤ p := (Real.holderConjugate_iff.mp hpq).1.le
  have hq1 : 1 ≤ q := (Real.holderConjugate_iff.mp hpq.symm).1.le
  have ha_nn : 0 ≤ RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ := re_inner_modulus_sq_nonneg U ξ
  have hb_nn : 0 ≤ RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ := re_inner_modulus_sq_nonneg (V†) ξ
  have halq := alqad1_nonneg ha_nn hb_nn hpq
  have hap : (RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ) ^ p / p ≤
      (1 / p) * RCLike.re ⟪ξ, (U.modulus ^ (2 * p)) ξ⟫_ℂ := by
    rw [div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left (re_inner_modulus_sq_rpow_le U hp1 hξ)
      (inv_nonneg.mpr hpq.pos.le)
  have hbq : (RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ) ^ q / q ≤
      (1 / q) * RCLike.re ⟪ξ, ((V†).modulus ^ (2 * q)) ξ⟫_ℂ := by
    rw [div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left (re_inner_modulus_sq_rpow_le (V†) hq1 hξ)
      (inv_nonneg.mpr hpq.symm.pos.le)
  have hadd_le :
      RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ * RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ +
          min (1 / p) (1 / q) *
            ((RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ) ^ (p / 2) -
              (RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ) ^ (q / 2)) ^ 2 ≤
        RCLike.re ⟪ξ, ((1 / p) • (U.modulus ^ (2 * p)) +
          (1 / q) • ((V†).modulus ^ (2 * q))) ξ⟫_ℂ := by
    refine halq.trans ((add_le_add hap hbq).trans_eq ?_)
    exact re_inner_weighted_add _ _ _ _ ξ
  exact (norm_inner_comp_sq_le U V ξ).trans (le_sub_iff_add_le.mpr hadd_le)

private lemma sInf_image_sphere_eq_zero_of_subsingleton {E : Type*} [NormedAddCommGroup E]
    [Subsingleton E] (f : E → ℝ) :
    sInf (f '' Metric.sphere (0 : E) 1) = 0 := by
  have hempty : Metric.sphere (0 : E) 1 = ∅ := by
    ext ξ
    simp only [Metric.mem_sphere, dist_zero_right, Set.mem_empty_iff_false, iff_false]
    intro hξ
    rw [Subsingleton.elim ξ 0, norm_zero] at hξ
    exact zero_ne_one hξ
  rw [hempty, Set.image_empty, Real.sInf_empty]

private lemma opNorm_eq_zero_of_subsingleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Subsingleton E] (T : E →L[ℂ] E) : ‖T‖ = 0 := by
  rw [Subsingleton.elim T 0, norm_zero]

/-- Kittaneh–Manasrah Young-refined squared numerical radius bound for
`∑ i, D i ∘L C i ^ m ∘L A i` with Hölder-conjugate exponents `p`, `q` and `1 ≤ m`. -/
theorem thm_N1 {n m : ℕ} (hm : 1 ≤ m) (A C D : Fin n → H →L[ℂ] H)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i).numericalRadius ^ 2 ≤
      ((n : ℝ) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m,
        ‖∑ i : Fin n, ((1 / p) • (((C i ^ j) ∘L A i).modulus ^ (2 * p)) +
          (1 / q) • (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * q)))‖ -
        min (1 / p) (1 / q) * youngPowerGapInf m p q A C D := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · rw [ContinuousLinearMap.numericalRadius_eq_zero_of_subsingleton, zero_pow two_ne_zero]
    have hsum0 :
        ∑ j ∈ Finset.Icc 1 m,
          ‖∑ i : Fin n, ((1 / p) • (((C i ^ j) ∘L A i).modulus ^ (2 * p)) +
            (1 / q) • (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * q)))‖ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ opNorm_eq_zero_of_subsingleton _
    have hgap0 : youngPowerGapInf m p q A C D = 0 := by
      rw [youngPowerGapInf_def, sInf_image_sphere_eq_zero_of_subsingleton]
    rw [hsum0, hgap0, mul_zero, mul_zero, sub_zero]
  · have hr0_nn : 0 ≤ min (1 / p) (1 / q) :=
      le_min (div_nonneg zero_le_one hpq.pos.le) (div_nonneg zero_le_one hpq.symm.pos.le)
    refine numericalRadius_pow_le_of_forall_unit (by norm_num : 1 ≤ 2) fun ξ hξ ↦ ?_
    let f : ℕ → ℝ := fun j ↦
      ‖∑ i : Fin n, ((1 / p) • (((C i ^ j) ∘L A i).modulus ^ (2 * p)) +
        (1 / q) • (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * q)))‖
    let d : ℕ → ℝ := fun j ↦
      ∑ i : Fin n,
        ((RCLike.re ⟪ξ, (((C i ^ j) ∘L A i).modulus ^ 2) ξ⟫_ℂ) ^ (p / 2) -
          (RCLike.re ⟪ξ, (((D i ∘L (C i ^ (m - j)))†).modulus ^ 2) ξ⟫_ℂ) ^ (q / 2)) ^ 2
    have hfor_j : ∀ j ∈ Finset.Icc 1 m,
        ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ ^ 2 ≤
          (n : ℝ) * f j - (n : ℝ) * min (1 / p) (1 / q) * d j := by
      intro j hj
      have hstep1 : ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ ^ 2 ≤
          (n : ℝ) * ∑ i : Fin n,
            ‖⟪ξ, ((D i ∘L (C i ^ (m - j))) ∘L ((C i ^ j) ∘L A i)) ξ⟫_ℂ‖ ^ 2 := by
        simpa only [show 2 - 1 = 1 from rfl, pow_one] using
          norm_inner_sum_pow_split_pow_le hj (by norm_num : 1 ≤ 2) A C D ξ
      have hsum_i :
          ∑ i : Fin n, ‖⟪ξ, ((D i ∘L (C i ^ (m - j))) ∘L ((C i ^ j) ∘L A i)) ξ⟫_ℂ‖ ^ 2 ≤
            f j - min (1 / p) (1 / q) * d j := by
        have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ ↦
          sq_term_bound_thm_N1 ((C i ^ j) ∘L A i) (D i ∘L (C i ^ (m - j))) hpq hξ
        rw [Finset.sum_sub_distrib, sum_re_inner, ← Finset.mul_sum] at h1
        exact h1.trans (sub_le_sub_right (re_inner_le_opNorm _ hξ) _)
      calc
        ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ ^ 2
            ≤ (n : ℝ) * (f j - min (1 / p) (1 / q) * d j) :=
              hstep1.trans (mul_le_mul_of_nonneg_left hsum_i (Nat.cast_nonneg n))
        _ = (n : ℝ) * f j - (n : ℝ) * min (1 / p) (1 / q) * d j := by
            rw [mul_sub, mul_assoc]
    have havg :
        ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ ^ 2 ≤
          ((n : ℝ) / (m : ℝ)) * (∑ j ∈ Finset.Icc 1 m, f j) -
            min (1 / p) (1 / q) * youngPowerGap m p q A C D ξ := by
      rw [youngPowerGap_apply]
      exact avg_sub_bound (Finset.Icc 1 m) (by positivity) f d
        (one_div_mul_sum_Icc_const hm _) hfor_j
    exact havg.trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (youngPowerGapInf_le m p q A C D hξ) hr0_nn) _)

private lemma pow_term_bound_thm_N3 (U V : H →L[ℂ] H) {k : ℕ} (hk : 1 ≤ k)
    {p q r : ℝ} (hpq : p.HolderConjugate q) (hr : 1 ≤ r) {ξ : H} (hξ : ‖ξ‖ = 1) :
    ‖⟪ξ, (V ∘L U) ξ⟫_ℂ‖ ^ (2 * k) ≤
      ‖(1 / p) • (U.modulus ^ (2 * r * p)) +
        (1 / q) • ((V†).modulus ^ (2 * q * r))‖ ^ ((k : ℝ) / r) -
        min (1 / p) (1 / q) ^ k *
          ((RCLike.re ⟪ξ, (U.modulus ^ (2 * p)) ξ⟫_ℂ) ^ ((k : ℝ) / 2) -
            (RCLike.re ⟪ξ, ((V†).modulus ^ (2 * q)) ξ⟫_ℂ) ^ ((k : ℝ) / 2)) ^ 2 := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have h1p_le : 1 / p ≤ 1 := (div_le_one hp_pos).mpr (Real.holderConjugate_iff.mp hpq).1.le
  have h1q_le : 1 / q ≤ 1 :=
    (div_le_one hq_pos).mpr (Real.holderConjugate_iff.mp hpq.symm).1.le
  have hb_nn : 0 ≤ RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ := re_inner_modulus_sq_nonneg (V†) ξ
  have hσ_nn : 0 ≤ RCLike.re ⟪ξ, (U.modulus ^ (2 * p)) ξ⟫_ℂ :=
    re_inner_modulus_rpow_nonneg U (2 * p) ξ
  have hτ_nn : 0 ≤ RCLike.re ⟪ξ, ((V†).modulus ^ (2 * q)) ξ⟫_ℂ :=
    re_inner_modulus_rpow_nonneg (V†) (2 * q) ξ
  have ha_le : RCLike.re ⟪ξ, (U.modulus ^ 2) ξ⟫_ℂ ≤
      (RCLike.re ⟪ξ, (U.modulus ^ (2 * p)) ξ⟫_ℂ) ^ (1 / p) := by
    have h := re_inner_modulus_sq_le_rpow U (div_pos zero_lt_one hp_pos) h1p_le hξ
    rwa [show 2 / (1 / p) = 2 * p by field_simp] at h
  have hb_le : RCLike.re ⟪ξ, ((V†).modulus ^ 2) ξ⟫_ℂ ≤
      (RCLike.re ⟪ξ, ((V†).modulus ^ (2 * q)) ξ⟫_ℂ) ^ (1 / q) := by
    have h := re_inner_modulus_sq_le_rpow (V†) (div_pos zero_lt_one hq_pos) h1q_le hξ
    rwa [show 2 / (1 / q) = 2 * q by field_simp] at h
  have hd1_k : ‖⟪ξ, (V ∘L U) ξ⟫_ℂ‖ ^ (2 * k) ≤
      ((RCLike.re ⟪ξ, (U.modulus ^ (2 * p)) ξ⟫_ℂ) ^ (1 / p) *
        (RCLike.re ⟪ξ, ((V†).modulus ^ (2 * q)) ξ⟫_ℂ) ^ (1 / q)) ^ k := by
    rw [pow_mul]
    have hab := (norm_inner_comp_sq_le U V ξ).trans
      (mul_le_mul ha_le hb_le hb_nn (Real.rpow_nonneg hσ_nn _))
    exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) 2) hab k
  have halq2 := Real.holderConjugate_rpow_pow_add_min_pow_sq_le hpq hσ_nn hτ_nn hk hr
  have hσr_le : (RCLike.re ⟪ξ, (U.modulus ^ (2 * p)) ξ⟫_ℂ) ^ r ≤
      RCLike.re ⟪ξ, (U.modulus ^ (2 * r * p)) ξ⟫_ℂ := by
    have h := re_inner_modulus_rpow_rpow_le U (c := 2 * p) (by positivity) hr hξ
    rwa [show 2 * p * r = 2 * r * p by ring] at h
  have hτr_le : (RCLike.re ⟪ξ, ((V†).modulus ^ (2 * q)) ξ⟫_ℂ) ^ r ≤
      RCLike.re ⟪ξ, ((V†).modulus ^ (2 * q * r)) ξ⟫_ℂ :=
    re_inner_modulus_rpow_rpow_le (V†) (c := 2 * q) (by positivity) hr hξ
  have hcomb_le :
      (RCLike.re ⟪ξ, (U.modulus ^ (2 * p)) ξ⟫_ℂ) ^ r / p +
          (RCLike.re ⟪ξ, ((V†).modulus ^ (2 * q)) ξ⟫_ℂ) ^ r / q ≤
        ‖(1 / p) • (U.modulus ^ (2 * r * p)) +
          (1 / q) • ((V†).modulus ^ (2 * q * r))‖ := by
    have hp_div : (RCLike.re ⟪ξ, (U.modulus ^ (2 * p)) ξ⟫_ℂ) ^ r / p ≤
        (1 / p) * RCLike.re ⟪ξ, (U.modulus ^ (2 * r * p)) ξ⟫_ℂ := by
      rw [div_eq_inv_mul, one_div]
      exact mul_le_mul_of_nonneg_left hσr_le (inv_nonneg.mpr hp_pos.le)
    have hq_div : (RCLike.re ⟪ξ, ((V†).modulus ^ (2 * q)) ξ⟫_ℂ) ^ r / q ≤
        (1 / q) * RCLike.re ⟪ξ, ((V†).modulus ^ (2 * q * r)) ξ⟫_ℂ := by
      rw [div_eq_inv_mul, one_div]
      exact mul_le_mul_of_nonneg_left hτr_le (inv_nonneg.mpr hq_pos.le)
    exact (add_le_add hp_div hq_div).trans
      ((re_inner_weighted_add _ _ _ _ ξ).trans_le (re_inner_le_opNorm _ hξ))
  have hkr_le :
      ((RCLike.re ⟪ξ, (U.modulus ^ (2 * p)) ξ⟫_ℂ) ^ r / p +
          (RCLike.re ⟪ξ, ((V†).modulus ^ (2 * q)) ξ⟫_ℂ) ^ r / q) ^ ((k : ℝ) / r) ≤
        ‖(1 / p) • (U.modulus ^ (2 * r * p)) +
          (1 / q) • ((V†).modulus ^ (2 * q * r))‖ ^ ((k : ℝ) / r) :=
    Real.rpow_le_rpow (by positivity) hcomb_le (by positivity)
  exact hd1_k.trans (le_sub_iff_add_le.mpr (halq2.trans hkr_le))

/-- Higher-order Young-refined `2 * k`-th power numerical radius bound for
`∑ i, D i ∘L C i ^ m ∘L A i` with `1 ≤ m`, `1 ≤ k`, Hölder-conjugate exponents `p`, `q`, and
`1 ≤ r`. -/
theorem thm_N3 {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (A C D : Fin n → H →L[ℂ] H) {p q r : ℝ} (hpq : p.HolderConjugate q) (hr : 1 ≤ r) :
    (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i).numericalRadius ^ (2 * k) ≤
      ((n : ℝ) ^ (2 * k - 1) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
        ‖(1 / p) • (((C i ^ j) ∘L A i).modulus ^ (2 * r * p)) +
          (1 / q) • (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * q * r))‖ ^ ((k : ℝ) / r) -
        min (1 / p) (1 / q) ^ k * higherYoungPowerGapInf m k p q A C D := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · rw [ContinuousLinearMap.numericalRadius_eq_zero_of_subsingleton,
      zero_pow (by omega : 2 * k ≠ 0)]
    have hk_pos : (0 : ℝ) < (k : ℝ) / r := div_pos (by exact_mod_cast hk) (zero_lt_one.trans_le hr)
    have hsum0 :
        ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
          ‖(1 / p) • (((C i ^ j) ∘L A i).modulus ^ (2 * r * p)) +
            (1 / q) • (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * q * r))‖ ^ ((k : ℝ) / r) =
          0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [opNorm_eq_zero_of_subsingleton, Real.zero_rpow hk_pos.ne']
    have hgap0 : higherYoungPowerGapInf m k p q A C D = 0 := by
      rw [higherYoungPowerGapInf_def, sInf_image_sphere_eq_zero_of_subsingleton]
    rw [hsum0, hgap0, mul_zero, mul_zero, sub_zero]
  · have hr0_pow_nn : 0 ≤ min (1 / p) (1 / q) ^ k :=
      pow_nonneg (le_min (div_nonneg zero_le_one hpq.pos.le)
        (div_nonneg zero_le_one hpq.symm.pos.le)) k
    have h2k_ge : 1 ≤ 2 * k := by omega
    refine numericalRadius_pow_le_of_forall_unit h2k_ge fun ξ hξ ↦ ?_
    let f : ℕ → ℝ := fun j ↦
      ∑ i : Fin n,
        ‖(1 / p) • (((C i ^ j) ∘L A i).modulus ^ (2 * r * p)) +
          (1 / q) • (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * q * r))‖ ^ ((k : ℝ) / r)
    let d : ℕ → ℝ := fun j ↦
      ∑ i : Fin n,
        ((RCLike.re ⟪ξ, (((C i ^ j) ∘L A i).modulus ^ (2 * p)) ξ⟫_ℂ) ^ ((k : ℝ) / 2) -
          (RCLike.re ⟪ξ, (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * q)) ξ⟫_ℂ) ^
            ((k : ℝ) / 2)) ^ 2
    have hfor_j : ∀ j ∈ Finset.Icc 1 m,
        ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ ^ (2 * k) ≤
          (n : ℝ) ^ (2 * k - 1) * f j -
            (n : ℝ) ^ (2 * k - 1) * min (1 / p) (1 / q) ^ k * d j := by
      intro j hj
      have hstep1 := norm_inner_sum_pow_split_pow_le hj h2k_ge A C D ξ
      have hsum_i :
          ∑ i : Fin n,
              ‖⟪ξ, ((D i ∘L (C i ^ (m - j))) ∘L ((C i ^ j) ∘L A i)) ξ⟫_ℂ‖ ^ (2 * k) ≤
            f j - min (1 / p) (1 / q) ^ k * d j := by
        have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ ↦
          pow_term_bound_thm_N3 ((C i ^ j) ∘L A i) (D i ∘L (C i ^ (m - j))) hk hpq hr hξ
        rwa [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
      calc
        ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ ^ (2 * k)
            ≤ (n : ℝ) ^ (2 * k - 1) * (f j - min (1 / p) (1 / q) ^ k * d j) :=
              hstep1.trans
                (mul_le_mul_of_nonneg_left hsum_i (pow_nonneg (Nat.cast_nonneg n) _))
        _ = (n : ℝ) ^ (2 * k - 1) * f j -
              (n : ℝ) ^ (2 * k - 1) * min (1 / p) (1 / q) ^ k * d j := by
            rw [mul_sub, mul_assoc]
    have havg :
        ‖⟪ξ, (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i) ξ⟫_ℂ‖ ^ (2 * k) ≤
          ((n : ℝ) ^ (2 * k - 1) / (m : ℝ)) * (∑ j ∈ Finset.Icc 1 m, f j) -
            min (1 / p) (1 / q) ^ k * higherYoungPowerGap m k p q A C D ξ := by
      rw [higherYoungPowerGap_apply]
      exact avg_sub_bound (Finset.Icc 1 m) (by positivity) f d
        (one_div_mul_sum_Icc_const hm _) hfor_j
    exact havg.trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (higherYoungPowerGapInf_le m k p q A C D hξ) hr0_pow_nn) _)

/-- Quadratic `k = 1`, `p = q = 2` specialization of the higher-order Young-refined numerical
radius bound for `∑ i, D i ∘L C i ^ m ∘L A i` and `1 ≤ r`. -/
theorem cor_N4 {n m : ℕ} (hm : 1 ≤ m) (A C D : Fin n → H →L[ℂ] H)
    {r : ℝ} (hr : 1 ≤ r) :
    (∑ i : Fin n, D i ∘L (C i ^ m) ∘L A i).numericalRadius ^ 2 ≤
      ((n : ℝ) * (2 : ℝ) ^ (-(1 / r)) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
        ‖((C i ^ j) ∘L A i).modulus ^ (4 * r) +
          ((D i ∘L (C i ^ (m - j)))†).modulus ^ (4 * r)‖ ^ (1 / r) -
        (1 / 2 : ℝ) * higherYoungPowerGapInf m 1 2 2 A C D := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h := thm_N3 hm (le_rfl : 1 ≤ 1) A C D hpq hr
  have hterm : ∀ j i,
      ‖(1 / (2 : ℝ)) • (((C i ^ j) ∘L A i).modulus ^ (2 * r * 2)) +
          (1 / (2 : ℝ)) • (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * 2 * r))‖ ^
            ((1 : ℝ) / r) =
        (2 : ℝ) ^ (-(1 / r)) *
          ‖((C i ^ j) ∘L A i).modulus ^ (4 * r) +
            ((D i ∘L (C i ^ (m - j)))†).modulus ^ (4 * r)‖ ^ (1 / r) := by
    intro j i
    have hexp1 : 2 * r * (2 : ℝ) = 4 * r := by ring
    have hexp2 : 2 * (2 : ℝ) * r = 4 * r := by ring
    rw [hexp1, hexp2, ← smul_add, norm_smul]
    have hnorm_half : ‖(1 / (2 : ℝ))‖ = (2 : ℝ)⁻¹ := by norm_num
    rw [hnorm_half, Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
  have hsum :
      (∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
        ‖(1 / (2 : ℝ)) • (((C i ^ j) ∘L A i).modulus ^ (2 * r * 2)) +
          (1 / (2 : ℝ)) • (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * 2 * r))‖ ^
            ((1 : ℝ) / r)) =
        (2 : ℝ) ^ (-(1 / r)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
          ‖((C i ^ j) ∘L A i).modulus ^ (4 * r) +
            ((D i ∘L (C i ^ (m - j)))†).modulus ^ (4 * r)‖ ^ (1 / r) := by
    simp_rw [hterm, ← Finset.mul_sum]
  have hmin : min (1 / (2 : ℝ)) (1 / (2 : ℝ)) ^ 1 = (1 / 2 : ℝ) := by norm_num
  have hpow : 2 * 1 = 2 := rfl
  have hsub : 2 * 1 - 1 = 1 := rfl
  rw [hpow, hsub, pow_one, Nat.cast_one, hsum, hmin] at h
  refine h.trans_eq ?_
  have hmul : ((n : ℝ) / (m : ℝ)) * ((2 : ℝ) ^ (-(1 / r)) *
      ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
        ‖((C i ^ j) ∘L A i).modulus ^ (4 * r) +
          ((D i ∘L (C i ^ (m - j)))†).modulus ^ (4 * r)‖ ^ (1 / r)) =
      ((n : ℝ) * (2 : ℝ) ^ (-(1 / r)) / (m : ℝ)) *
        ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
          ‖((C i ^ j) ∘L A i).modulus ^ (4 * r) +
            ((D i ∘L (C i ^ (m - j)))†).modulus ^ (4 * r)‖ ^ (1 / r) := by
    rw [← mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
  rw [hmul]

end OperatorPowerSums

end Papers.arxiv_2307_11135
