module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Computing
   the Volume of a Restricted Independent Set Polytope Deterministically", arXiv:2312.03906
   (v1), https://arxiv.org/abs/2312.03906v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2312_03906.Defs

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Asymptotic and Finite-$N$ Bounds for the Contraction Factor

Numerical bounds at $\Delta = 3$, large-degree asymptotics as $\Delta \to \infty$ showing
$\alpha_\Delta = \frac{1}{2} - \left(\frac{1}{8} + o(1)\right)\frac{1}{\Delta^2}$, and
convergence of the discrete finite-$N$ contraction factor `corrDecayRatioFactor` to
`corrDecayFactor` as $N \to \infty$. All proofs use standard Lean axioms.

## Main declarations

- `corrDecayFactor_three_lt_one`, `one_lt_corrDecayFactor_three`, `alphaThreshold_three_bounds`:
  tight numerical bounds locating $\alpha_3 \in (0.487, 0.488)$.
- `tendsto_corrDecayFactor_sub_pow_of_lt_two`, `tendsto_corrDecayFactor_sub_sq`:
  large-degree limits for $\alpha = \frac{1}{2} - c \Delta^{-\gamma}$ with $\gamma < 2$ and
  $\gamma = 2$.
- `alphaThreshold_lt_sub_sq`, `sub_sq_lt_alphaThreshold`,
  `tendsto_sq_mul_half_sub_alphaThreshold`: exact asymptotic constant $\frac{1}{8}$ for
  $\Delta^2 (1 / 2 - \alpha_\Delta) \to \frac{1}{8}$.
- `corrDecayRatioFactor_le_corrDecayFactor_of_int`, `exists_N0_corrDecayRatioFactor_lt`:
  finite-$N$ monotonicity when $\alpha N \in \mathbb{N}$ and uniform contraction below $1$ for
  all sufficiently large $N$ whenever $\alpha \in (\alpha_\Delta, 1 / 2]$.

## Source correspondence

- `sections/correlation_decay.tex` (lines 195–200): numerical
  value $\alpha_3 \approx 0.488$, divergence for $\gamma < 2$, limit $8c$ for $\gamma = 2$, and
  scaling $\alpha_\Delta = \frac{1}{2} - \Theta(1 / \Delta^2)$.
-/

public section

namespace Papers.arxiv_2312_03906

open Filter

/-! ### 1. Numerical Bound at $\Delta = 3$ -/

section NumericalThree

/-- At $\Delta = 3$ and $\alpha = 0.488$, the correlation decay bound is strictly less than
`1`. -/
theorem corrDecayFactor_three_lt_one : corrDecayFactor 3 (488 / 1000 : ℝ) < 1 := by
  rw [corrDecayFactor_def]
  norm_num

/-- At $\Delta = 3$ and $\alpha = 0.487$, the correlation decay bound is strictly greater than
`1`. -/
theorem one_lt_corrDecayFactor_three : 1 < corrDecayFactor 3 (487 / 1000 : ℝ) := by
  rw [corrDecayFactor_def]
  norm_num

/-- For $\Delta = 3$, the correlation decay threshold satisfies
`487 / 1000 < alphaThreshold 3 < 488 / 1000`. -/
theorem alphaThreshold_three_bounds :
    (487 / 1000 : ℝ) < alphaThreshold 3 ∧ alphaThreshold 3 < 488 / 1000 := by
  refine ⟨?_, (corrDecayFactor_lt_one_iff (by decide) (by norm_num) (by norm_num)).mp
    corrDecayFactor_three_lt_one⟩
  by_contra hle
  push Not at hle
  have hT := alphaThreshold_mem_Ioo (Δ := 3) (by decide)
  have h1 : (487 / 1000 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have h2 : alphaThreshold 3 ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by linarith [hT.1], hT.2.le⟩
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hval := corrDecayFactor_alphaThreshold (Δ := 3) (by decide)
    rw [heq] at hval
    linarith [one_lt_corrDecayFactor_three]
  · have hanti := strictAntiOn_corrDecayFactor (d := 3) (by decide) h2 h1 hlt
    linarith [corrDecayFactor_alphaThreshold (Δ := 3) (by decide), one_lt_corrDecayFactor_three]

end NumericalThree

/-! ### 2. Large-Degree Asymptotics ($\Delta \to \infty$) -/

section LargeDegree

private lemma ratio_half_sub {ε : ℝ} (hε : 1 - 2 * ε ≠ 0) :
    (1 - (1 / 2 - ε)) / (1 / 2 - ε) = 1 + 4 * ε / (1 - 2 * ε) := by
  have hne : 1 / 2 - ε ≠ 0 := by
    intro h
    apply hε
    linarith
  field_simp
  ring

private lemma ratio_half_sub_eq_div {ε : ℝ} (hε : 1 - 2 * ε ≠ 0) :
    (1 - (1 / 2 - ε)) / (1 / 2 - ε) = (1 + 2 * ε) / (1 - 2 * ε) := by
  have hne : 1 / 2 - ε ≠ 0 := by
    intro h
    apply hε
    linarith
  field_simp
  ring

private lemma mul_le_pow_sub_one {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (n : ℝ) * x ≤ (1 + x) ^ n - 1 := by
  have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) n
  linarith

private lemma exp_nat_mul_eq (n : ℕ) (x : ℝ) :
    Real.exp ((n : ℝ) * x) = (Real.exp x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Real.exp_add, pow_succ, ih]

private lemma pow_sub_one_le_div {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hnx : (n : ℝ) * x < 1) :
    (1 + x) ^ n - 1 ≤ (n : ℝ) * x / (1 - (n : ℝ) * x) := by
  have h1 : (1 + x) ^ n ≤ (Real.exp x) ^ n :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n
  have h2 : (Real.exp x) ^ n = Real.exp ((n : ℝ) * x) := (exp_nat_mul_eq n x).symm
  have ht : 0 < 1 - (n : ℝ) * x := sub_pos.mpr hnx
  have h3 : 1 - (n : ℝ) * x ≤ Real.exp (-((n : ℝ) * x)) := by
    linarith [Real.add_one_le_exp (-((n : ℝ) * x))]
  have h4 : Real.exp ((n : ℝ) * x) ≤ (1 - (n : ℝ) * x)⁻¹ := by
    have hinv := inv_anti₀ ht h3
    rwa [← Real.exp_neg, neg_neg] at hinv
  have h5 : (1 - (n : ℝ) * x)⁻¹ - 1 = (n : ℝ) * x / (1 - (n : ℝ) * x) := by
    have hne : 1 - (n : ℝ) * x ≠ 0 := ht.ne'
    field_simp
    ring
  linarith

private lemma tendsto_const_div_rpow_zero {c γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun Δ : ℕ ↦ c / (Δ : ℝ) ^ γ) atTop (nhds 0) := by
  have hpow : Tendsto (fun Δ : ℕ ↦ (Δ : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun Δ : ℕ ↦ ((Δ : ℝ) ^ γ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hpow
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul hinv

private lemma tendsto_const_div_sq_zero (c : ℝ) :
    Tendsto (fun Δ : ℕ ↦ c / (Δ : ℝ) ^ 2) atTop (nhds 0) := by
  have hinv : Tendsto (fun Δ : ℕ ↦ (Δ : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun Δ : ℕ ↦ (Δ : ℝ)⁻¹ * (Δ : ℝ)⁻¹) atTop (nhds (0 * 0)) := hinv.mul hinv
  have hmul : Tendsto (fun Δ : ℕ ↦ c * ((Δ : ℝ)⁻¹ * (Δ : ℝ)⁻¹)) atTop (nhds (c * (0 * 0))) :=
    tendsto_const_nhds.mul hsq
  simpa [div_eq_mul_inv, sq, mul_inv_rev] using hmul

/-- When $\alpha = \frac{1}{2} - c \Delta^{-\gamma}$ with $c > 0$ and $0 < \gamma < 2$, the
contraction factor `corrDecayFactor Δ α` diverges to `atTop` as $\Delta \to \infty$. -/
theorem tendsto_corrDecayFactor_sub_pow_of_lt_two {c γ : ℝ} (hc : 0 < c) (hγ0 : 0 < γ)
    (hγ2 : γ < 2) :
    Tendsto (fun Δ : ℕ ↦ corrDecayFactor Δ (1 / 2 - c / (Δ : ℝ) ^ γ)) atTop atTop := by
  have hε0 : Tendsto (fun Δ : ℕ ↦ c / (Δ : ℝ) ^ γ) atTop (nhds 0) :=
    tendsto_const_div_rpow_zero hγ0
  have hlt : ∀ᶠ Δ : ℕ in atTop, c / (Δ : ℝ) ^ γ < 1 / 2 :=
    (tendsto_order.1 hε0).2 (1 / 2) (by norm_num)
  have hpos : ∀ᶠ Δ : ℕ in atTop, 1 ≤ Δ := eventually_ge_atTop 1
  have hlb : ∀ᶠ Δ : ℕ in atTop,
      8 * c * (Δ : ℝ) ^ (2 - γ) ≤ corrDecayFactor Δ (1 / 2 - c / (Δ : ℝ) ^ γ) := by
    filter_upwards [hlt, hpos] with Δ hεhalf hΔ1
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ1
    have hpowpos : 0 < (Δ : ℝ) ^ γ := Real.rpow_pos_of_pos hΔpos γ
    set ε : ℝ := c / (Δ : ℝ) ^ γ
    have hεpos : 0 < ε := div_pos hc hpowpos
    have hden : 0 < 1 - 2 * ε := by linarith
    have hden_le : 1 - 2 * ε ≤ 1 := by linarith
    have hratio : (1 - (1 / 2 - ε)) / (1 / 2 - ε) = 1 + 4 * ε / (1 - 2 * ε) :=
      ratio_half_sub hden.ne'
    have h4ε : 4 * ε ≤ 4 * ε / (1 - 2 * ε) :=
      le_div_self (by positivity) hden hden_le
    have hr_ge : 1 + 4 * ε ≤ (1 - (1 / 2 - ε)) / (1 / 2 - ε) := by
      rw [hratio]; linarith
    have hr_ge_one : 1 ≤ (1 - (1 / 2 - ε)) / (1 / 2 - ε) := by linarith
    have hpow_le : (1 + 4 * ε) ^ Δ ≤ ((1 - (1 / 2 - ε)) / (1 / 2 - ε)) ^ Δ :=
      pow_le_pow_left₀ (by linarith) hr_ge Δ
    have hbern := mul_le_pow_sub_one (by linarith : 0 ≤ 4 * ε) Δ
    have hdiff : (Δ : ℝ) * (4 * ε) ≤ ((1 - (1 / 2 - ε)) / (1 / 2 - ε)) ^ Δ - 1 := by linarith
    have hcoeff : 2 * (Δ : ℝ) ≤ 2 * (Δ : ℝ) * (1 - (1 / 2 - ε)) / (1 / 2 - ε) := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_right (by positivity) hr_ge_one
    have hprod :
        2 * (Δ : ℝ) * ((Δ : ℝ) * (4 * ε)) ≤
          (2 * (Δ : ℝ) * (1 - (1 / 2 - ε)) / (1 / 2 - ε)) *
            (((1 - (1 / 2 - ε)) / (1 / 2 - ε)) ^ Δ - 1) :=
      mul_le_mul hcoeff hdiff (by positivity) (by linarith [show 0 ≤ 2 * (Δ : ℝ) by positivity])
    rw [← corrDecayFactor_def] at hprod
    have hrew : 2 * (Δ : ℝ) * ((Δ : ℝ) * (4 * ε)) = 8 * c * (Δ : ℝ) ^ (2 - γ) := by
      have hsq : (Δ : ℝ) ^ (2 : ℝ) = (Δ : ℝ) * (Δ : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      rw [Real.rpow_sub hΔpos, hsq]
      simp only [ε]
      ring
    linarith
  have hlim : Tendsto (fun Δ : ℕ ↦ 8 * c * (Δ : ℝ) ^ (2 - γ)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hγ2)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)
  exact tendsto_atTop_mono' atTop hlb hlim

/-- When $\alpha = \frac{1}{2} - \frac{c}{\Delta^2}$ with $c > 0$, the contraction factor
`corrDecayFactor Δ α` converges to `8 * c` as $\Delta \to \infty$. -/
theorem tendsto_corrDecayFactor_sub_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun Δ : ℕ ↦ corrDecayFactor Δ (1 / 2 - c / (Δ : ℝ) ^ 2)) atTop (nhds (8 * c)) := by
  let ε : ℕ → ℝ := fun Δ ↦ c / (Δ : ℝ) ^ 2
  let x : ℕ → ℝ := fun Δ ↦ 4 * ε Δ / (1 - 2 * ε Δ)
  let t : ℕ → ℝ := fun Δ ↦ (Δ : ℝ) * x Δ
  let g : ℕ → ℝ := fun Δ ↦ ((1 + 2 * ε Δ) / (1 - 2 * ε Δ)) * (8 * c / (1 - 2 * ε Δ))
  let h : ℕ → ℝ := fun Δ ↦ g Δ / (1 - t Δ)
  have hε0 : Tendsto ε atTop (nhds 0) := tendsto_const_div_sq_zero c
  have hinv : Tendsto (fun Δ : ℕ ↦ (Δ : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun Δ : ℕ ↦ 1 - 2 * ε Δ) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hε0.const_mul 2)
  have hnum : Tendsto (fun Δ : ℕ ↦ 1 + 2 * ε Δ) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hε0.const_mul 2)
  have hq : Tendsto (fun Δ : ℕ ↦ (1 + 2 * ε Δ) / (1 - 2 * ε Δ)) atTop (nhds 1) := by
    simpa [Pi.div_def] using hnum.div hden one_ne_zero
  have hg : Tendsto g atTop (nhds (8 * c)) := by
    have h8 : Tendsto (fun Δ : ℕ ↦ 8 * c / (1 - 2 * ε Δ)) atTop (nhds (8 * c)) := by
      simpa [Pi.div_def] using (tendsto_const_nhds (x := 8 * c)).div hden one_ne_zero
    simpa [g] using hq.mul h8
  have ht0 : Tendsto t atTop (nhds 0) := by
    have ht_eq : ∀ᶠ Δ : ℕ in atTop, (4 * c / (1 - 2 * ε Δ)) * (Δ : ℝ)⁻¹ = t Δ := by
      filter_upwards [eventually_ge_atTop 1] with Δ hΔ
      have hΔne : (Δ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hΔ).ne'
      simp only [t, x, ε]
      field_simp
    have hlim : Tendsto (fun Δ : ℕ ↦ (4 * c / (1 - 2 * ε Δ)) * (Δ : ℝ)⁻¹) atTop (nhds 0) := by
      have h4 : Tendsto (fun Δ : ℕ ↦ 4 * c / (1 - 2 * ε Δ)) atTop (nhds (4 * c)) := by
        simpa [Pi.div_def] using (tendsto_const_nhds (x := 4 * c)).div hden one_ne_zero
      simpa using h4.mul hinv
    exact hlim.congr' ht_eq
  have hh : Tendsto h atTop (nhds (8 * c)) := by
    have h1t : Tendsto (fun Δ : ℕ ↦ 1 - t Δ) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht0
    simpa [h, Pi.div_def] using hg.div h1t one_ne_zero
  have hεhalf : ∀ᶠ Δ : ℕ in atTop, ε Δ < 1 / 2 :=
    (tendsto_order.1 hε0).2 (1 / 2) (by norm_num)
  have htlt : ∀ᶠ Δ : ℕ in atTop, t Δ < 1 := (tendsto_order.1 ht0).2 1 one_pos
  have hge : ∀ᶠ Δ : ℕ in atTop, g Δ ≤ corrDecayFactor Δ (1 / 2 - ε Δ) := by
    filter_upwards [eventually_ge_atTop 1, hεhalf] with Δ hΔ1 hεh
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ1
    have hεpos : 0 < ε Δ := div_pos hc (sq_pos_of_pos hΔpos)
    have hdenpos : 0 < 1 - 2 * ε Δ := by linarith
    have hxnonneg : 0 ≤ x Δ := by positivity
    have hr1 : (1 - (1 / 2 - ε Δ)) / (1 / 2 - ε Δ) = 1 + x Δ := ratio_half_sub hdenpos.ne'
    have hr2 : (1 - (1 / 2 - ε Δ)) / (1 / 2 - ε Δ) = (1 + 2 * ε Δ) / (1 - 2 * ε Δ) :=
      ratio_half_sub_eq_div hdenpos.ne'
    rw [corrDecayFactor_def, mul_div_assoc]
    have hpow := mul_le_pow_sub_one hxnonneg Δ
    rw [← hr1] at hpow
    have hqpos : 0 ≤ 2 * (Δ : ℝ) * ((1 - (1 / 2 - ε Δ)) / (1 / 2 - ε Δ)) := by
      rw [hr2]
      positivity
    have hmul := mul_le_mul_of_nonneg_left hpow hqpos
    rw [hr2] at hmul ⊢
    have hΔne : (Δ : ℝ) ≠ 0 := hΔpos.ne'
    have heq :
        2 * (Δ : ℝ) * ((1 + 2 * ε Δ) / (1 - 2 * ε Δ)) * ((Δ : ℝ) * x Δ) = g Δ := by
      simp only [g, x, ε]
      field_simp
      ring
    linarith
  have hle : ∀ᶠ Δ : ℕ in atTop, corrDecayFactor Δ (1 / 2 - ε Δ) ≤ h Δ := by
    filter_upwards [eventually_ge_atTop 1, hεhalf, htlt] with Δ hΔ1 hεh htl
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ1
    have hεpos : 0 < ε Δ := div_pos hc (sq_pos_of_pos hΔpos)
    have hdenpos : 0 < 1 - 2 * ε Δ := by linarith
    have hxnonneg : 0 ≤ x Δ := by positivity
    have hr1 : (1 - (1 / 2 - ε Δ)) / (1 / 2 - ε Δ) = 1 + x Δ := ratio_half_sub hdenpos.ne'
    have hr2 : (1 - (1 / 2 - ε Δ)) / (1 / 2 - ε Δ) = (1 + 2 * ε Δ) / (1 - 2 * ε Δ) :=
      ratio_half_sub_eq_div hdenpos.ne'
    rw [corrDecayFactor_def, mul_div_assoc]
    have hpow := pow_sub_one_le_div hxnonneg htl
    rw [← hr1] at hpow
    have hqpos : 0 ≤ 2 * (Δ : ℝ) * ((1 - (1 / 2 - ε Δ)) / (1 / 2 - ε Δ)) := by
      rw [hr2]
      positivity
    have hmul := mul_le_mul_of_nonneg_left hpow hqpos
    rw [hr2] at hmul ⊢
    have hΔne : (Δ : ℝ) ≠ 0 := hΔpos.ne'
    have htne : 1 - t Δ ≠ 0 := (sub_pos.mpr htl).ne'
    have heq :
        2 * (Δ : ℝ) * ((1 + 2 * ε Δ) / (1 - 2 * ε Δ)) *
          ((Δ : ℝ) * x Δ / (1 - (Δ : ℝ) * x Δ)) = h Δ := by
      simp only [h, g, t, x, ε]
      field_simp
      ring
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh hge hle

/-- If `0 < c < 1 / 8`, then eventually `alphaThreshold Δ < 1 / 2 - c / (Δ : ℝ) ^ 2`. -/
theorem alphaThreshold_lt_sub_sq {c : ℝ} (hc0 : 0 < c) (hc8 : c < 1 / 8) :
    ∀ᶠ Δ : ℕ in atTop, alphaThreshold Δ < 1 / 2 - c / (Δ : ℝ) ^ 2 := by
  have h1 : ∀ᶠ Δ : ℕ in atTop, corrDecayFactor Δ (1 / 2 - c / (Δ : ℝ) ^ 2) < 1 :=
    (tendsto_order.1 (tendsto_corrDecayFactor_sub_sq hc0)).2 1 (by linarith)
  have h2 : ∀ᶠ Δ : ℕ in atTop, c / (Δ : ℝ) ^ 2 < 1 / 2 :=
    (tendsto_order.1 (tendsto_const_div_sq_zero c)).2 (1 / 2) (by norm_num)
  filter_upwards [eventually_gt_atTop 0, h1, h2] with Δ hΔ hlt hhalf
  have hα0 : 0 < 1 / 2 - c / (Δ : ℝ) ^ 2 := sub_pos.mpr hhalf
  have hα1 : 1 / 2 - c / (Δ : ℝ) ^ 2 ≤ 1 / 2 := by
    have : 0 ≤ c / (Δ : ℝ) ^ 2 := by positivity
    linarith
  exact (corrDecayFactor_lt_one_iff hΔ hα0 hα1).mp hlt

/-- If `1 / 8 < c`, then eventually `1 / 2 - c / (Δ : ℝ) ^ 2 < alphaThreshold Δ`. -/
theorem sub_sq_lt_alphaThreshold {c : ℝ} (hc8 : 1 / 8 < c) :
    ∀ᶠ Δ : ℕ in atTop, 1 / 2 - c / (Δ : ℝ) ^ 2 < alphaThreshold Δ := by
  have hc0 : 0 < c := by linarith
  have h1 : ∀ᶠ Δ : ℕ in atTop, 1 < corrDecayFactor Δ (1 / 2 - c / (Δ : ℝ) ^ 2) :=
    (tendsto_order.1 (tendsto_corrDecayFactor_sub_sq hc0)).1 1 (by linarith)
  have h2 : ∀ᶠ Δ : ℕ in atTop, c / (Δ : ℝ) ^ 2 < 1 / 2 :=
    (tendsto_order.1 (tendsto_const_div_sq_zero c)).2 (1 / 2) (by norm_num)
  filter_upwards [eventually_gt_atTop 0, h1, h2] with Δ hΔ hgt hhalf
  have hα0 : 0 < 1 / 2 - c / (Δ : ℝ) ^ 2 := sub_pos.mpr hhalf
  have hα1 : 1 / 2 - c / (Δ : ℝ) ^ 2 ≤ 1 / 2 := by
    have : 0 ≤ c / (Δ : ℝ) ^ 2 := by positivity
    linarith
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have := corrDecayFactor_alphaThreshold hΔ
    rw [heq] at this
    linarith
  · have := (corrDecayFactor_lt_one_iff hΔ hα0 hα1).mpr hlt
    linarith

/-- Sharp asymptotic scaling of the correlation decay threshold:
$\Delta^2 \left(\frac{1}{2} - \alpha_\Delta\right) \to \frac{1}{8}$ as $\Delta \to \infty$. -/
theorem tendsto_sq_mul_half_sub_alphaThreshold :
    Tendsto (fun Δ : ℕ ↦ (Δ : ℝ) ^ 2 * (1 / 2 - alphaThreshold Δ)) atTop (nhds (1 / 8)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let c : ℝ := max a (1 / 16)
    have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_right a (1 / 16))
    have hc8 : c < 1 / 8 := max_lt ha (by norm_num)
    filter_upwards [eventually_gt_atTop 0, alphaThreshold_lt_sub_sq hc0 hc8] with Δ hΔ hbound
    have hsq : (0 : ℝ) < (Δ : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hΔ)
    have hdiv : c / (Δ : ℝ) ^ 2 < 1 / 2 - alphaThreshold Δ := by linarith
    have hmul : c < (Δ : ℝ) ^ 2 * (1 / 2 - alphaThreshold Δ) := by
      have := mul_lt_mul_of_pos_left hdiv hsq
      rwa [mul_div_cancel₀ _ hsq.ne'] at this
    exact lt_of_le_of_lt (le_max_left a (1 / 16)) hmul
  · filter_upwards [eventually_gt_atTop 0, sub_sq_lt_alphaThreshold hb] with Δ hΔ hbound
    have hsq : (0 : ℝ) < (Δ : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hΔ)
    have hdiv : 1 / 2 - alphaThreshold Δ < b / (Δ : ℝ) ^ 2 := by linarith
    have := mul_lt_mul_of_pos_left hdiv hsq
    rwa [mul_div_cancel₀ _ hsq.ne'] at this

end LargeDegree

/-! ### 3. Discrete Ratio Convergence ($N \to \infty$ and Integer $\alpha N$) -/

section DiscreteRatio

private def corrRatioExpr (d : ℕ) (r : ℝ) : ℝ :=
  (2 * (d : ℝ) * r) * (r ^ d - 1)

private lemma corrRatioExpr_def (d : ℕ) (r : ℝ) :
    corrRatioExpr d r = (2 * (d : ℝ) * r) * (r ^ d - 1) := rfl

private lemma corrDecayFactor_eq_corrRatioExpr (d : ℕ) (α : ℝ) :
    corrDecayFactor d α = corrRatioExpr d ((1 - α) / α) := by
  rw [corrDecayFactor_def, corrRatioExpr_def, mul_div_assoc]

private lemma corrDecayRatioFactor_eq_corrRatioExpr (d B A : ℕ) :
    corrDecayRatioFactor d B A = corrRatioExpr d ((B : ℝ) / (A : ℝ)) := by
  rw [corrDecayRatioFactor_def, corrRatioExpr_def, mul_div_assoc]

private lemma corrRatioExpr_mono (d : ℕ) {r₁ r₂ : ℝ} (hr1 : 1 ≤ r₁) (hrr : r₁ ≤ r₂) :
    corrRatioExpr d r₁ ≤ corrRatioExpr d r₂ := by
  rw [corrRatioExpr_def, corrRatioExpr_def]
  have h1 : 2 * (d : ℝ) * r₁ ≤ 2 * (d : ℝ) * r₂ := by gcongr
  have hpow : r₁ ^ d ≤ r₂ ^ d := pow_le_pow_left₀ (by linarith) hrr d
  have h2 : 0 ≤ r₁ ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ hr1)
  have h3 : r₁ ^ d - 1 ≤ r₂ ^ d - 1 := sub_le_sub_right hpow 1
  exact mul_le_mul h1 h3 h2 (mul_nonneg (by positivity) (by linarith))

private lemma continuous_corrRatioExpr (d : ℕ) : Continuous (corrRatioExpr d) := by
  have heq : corrRatioExpr d = fun r : ℝ ↦ (2 * (d : ℝ) * r) * (r ^ d - 1) := by
    ext r; exact corrRatioExpr_def d r
  rw [heq]
  exact (continuous_const.mul continuous_id).mul ((continuous_id.pow d).sub continuous_const)

/-- When $\alpha N$ is an integer, `0 < N`, and `0 < α ≤ 1 / 2`, the finite-$N$ discrete ratio
contraction factor is bounded above by the continuous contraction factor `corrDecayFactor d α`. -/
theorem corrDecayRatioFactor_le_corrDecayFactor_of_int (d : ℕ) {α : ℝ} {N : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hN : 0 < N)
    (hint : α * (N : ℝ) = (alphaFloor α N : ℝ)) :
    corrDecayRatioFactor d (allowedUpper α N + 1) (alphaFloor α N + 1) ≤ corrDecayFactor d α := by
  have hfloor_le : alphaFloor α N ≤ N :=
    (alphaFloor_le_allowedUpper hα1 N).trans (allowedUpper_le hα0.le N)
  have hupper_eq : (allowedUpper α N : ℝ) = (1 - α) * (N : ℝ) := by
    rw [allowedUpper_def]
    have hsub : (1 - α) * (N : ℝ) = ((N - alphaFloor α N : ℕ) : ℝ) := by
      rw [Nat.cast_sub hfloor_le, ← hint]
      ring
    rw [hsub, Nat.floor_natCast]
  have hApos : (0 : ℝ) < (alphaFloor α N : ℝ) + 1 := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hAB : (alphaFloor α N : ℝ) + 1 ≤ (allowedUpper α N : ℝ) + 1 := by
    rw [← hint, hupper_eq]
    have hmul : α * (N : ℝ) ≤ (1 - α) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hNpos.le
    linarith
  have hr1 : 1 ≤ ((allowedUpper α N + 1 : ℕ) : ℝ) / ((alphaFloor α N + 1 : ℕ) : ℝ) := by
    push_cast
    exact (one_le_div hApos).mpr hAB
  have hle : ((allowedUpper α N + 1 : ℕ) : ℝ) / ((alphaFloor α N + 1 : ℕ) : ℝ) ≤ (1 - α) / α := by
    push_cast
    rw [div_le_div_iff₀ hApos hα0, ← hint, hupper_eq]
    have hcomm : ((1 - α) * (N : ℝ) + 1) * α = α * (1 - α) * (N : ℝ) + α := by ring
    have hcomm2 : (1 - α) * (α * (N : ℝ) + 1) = α * (1 - α) * (N : ℝ) + (1 - α) := by ring
    linarith
  rw [corrDecayRatioFactor_eq_corrRatioExpr, corrDecayFactor_eq_corrRatioExpr]
  exact corrRatioExpr_mono d hr1 hle

/-- For any $\Delta \in \mathbb{N}$ and $\alpha \in (\alpha_\Delta, 1 / 2]$, there exist
`N₀ > 0` and `c ∈ [0, 1)` such that the discrete ratio contraction factor stays at most `c` for
all `N ≥ N₀` and all degrees `d ≤ Δ`. -/
theorem exists_N0_corrDecayRatioFactor_lt {Δ : ℕ} {α : ℝ} (hα : alphaThreshold Δ < α)
    (hα1 : α ≤ 1 / 2) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ N ≥ N₀, ∀ d ≤ Δ,
        corrDecayRatioFactor d (allowedUpper α N + 1) (alphaFloor α N + 1) ≤ c := by
  by_cases hΔ : Δ = 0
  · subst hΔ
    refine ⟨1, one_pos, 0, le_rfl, one_pos, fun N _ d hd ↦ ?_⟩
    rw [Nat.le_zero.mp hd, corrDecayRatioFactor_zero]
  · have hΔpos : 0 < Δ := Nat.pos_of_ne_zero hΔ
    have hα0 : 0 < α := lt_trans (alphaThreshold_pos hΔpos) hα
    have hlt1 : corrDecayFactor Δ α < 1 := corrDecayFactor_lt_one_of_gt hα hα1
    have hnn : 0 ≤ corrDecayFactor Δ α := by
      simpa [corrDecayFactor_zero] using corrDecayFactor_mono_degree (Nat.zero_le Δ) hα0 hα1
    let c : ℝ := (corrDecayFactor Δ α + 1) / 2
    have hc0 : 0 ≤ c := by dsimp only [c]; linarith
    have hc1 : c < 1 := by dsimp only [c]; linarith
    have hfc : corrRatioExpr Δ ((1 - α) / α) < c := by
      dsimp only [c]
      rw [← corrDecayFactor_eq_corrRatioExpr]
      linarith
    let r : ℝ := (1 - α) / α
    have hseq : Tendsto (fun n : ℕ ↦ r + ((n : ℝ) + 1)⁻¹) atTop (nhds r) := by
      have hnat1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hnat1
      simpa using tendsto_const_nhds.add hinv
    have htend : Tendsto (fun n : ℕ ↦ corrRatioExpr Δ (r + ((n : ℝ) + 1)⁻¹)) atTop
        (nhds (corrRatioExpr Δ r)) :=
      ((continuous_corrRatioExpr Δ).tendsto r).comp hseq
    obtain ⟨n, hn⟩ := ((tendsto_order.1 htend).2 c hfc).exists
    let δ : ℝ := ((n : ℝ) + 1)⁻¹
    have hδpos : 0 < δ := by positivity
    obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (1 / (α * δ))
    have hN₀_pos : 0 < N₀ := by
      by_contra hle
      have h0 : N₀ = 0 := Nat.eq_zero_of_not_pos hle
      rw [h0, Nat.cast_zero] at hN₀_gt
      have : 0 < 1 / (α * δ) := by positivity
      linarith
    refine ⟨N₀, hN₀_pos, c, hc0, hc1, fun N hN d hd ↦ ?_⟩
    have hAB : alphaFloor α N + 1 ≤ allowedUpper α N + 1 :=
      Nat.succ_le_succ (alphaFloor_le_allowedUpper hα1 N)
    have hApos : 0 < alphaFloor α N + 1 := Nat.succ_pos _
    have hmono := corrDecayRatioFactor_mono_degree hd hAB hApos
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN₀_pos hN)
    have hA_gt : α * (N : ℝ) < ((alphaFloor α N + 1 : ℕ) : ℝ) := by
      push_cast
      exact lt_alphaFloor_add_one α N
    have hB_nonneg : 0 ≤ (1 - α) * (N : ℝ) :=
      mul_nonneg (sub_nonneg.mpr (by linarith)) hNpos.le
    have hB_le : ((allowedUpper α N + 1 : ℕ) : ℝ) ≤ (1 - α) * (N : ℝ) + 1 := by
      push_cast
      rw [allowedUpper_def]
      have hfloor := Nat.floor_le hB_nonneg
      linarith
    have hratio_ge : 1 ≤ ((allowedUpper α N + 1 : ℕ) : ℝ) / ((alphaFloor α N + 1 : ℕ) : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr hApos)]
      exact Nat.cast_le.mpr hAB
    have hN_ge : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have hinv_le : 1 / (α * (N : ℝ)) ≤ δ := by
      have h1 : 1 / (α * δ) < (N : ℝ) := lt_of_lt_of_le hN₀_gt hN_ge
      rw [div_lt_iff₀ (mul_pos hα0 hδpos)] at h1
      rw [div_le_iff₀ (mul_pos hα0 hNpos)]
      linarith
    have hratio_le :
        ((allowedUpper α N + 1 : ℕ) : ℝ) / ((alphaFloor α N + 1 : ℕ) : ℝ) ≤ r + δ := by
      have h1 :
          ((allowedUpper α N + 1 : ℕ) : ℝ) / ((alphaFloor α N + 1 : ℕ) : ℝ) ≤
            ((1 - α) * (N : ℝ) + 1) / (α * (N : ℝ)) :=
        div_le_div₀ (by linarith) hB_le (mul_pos hα0 hNpos) hA_gt.le
      have h2 : ((1 - α) * (N : ℝ) + 1) / (α * (N : ℝ)) = r + 1 / (α * (N : ℝ)) := by
        have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
        have hαne : α ≠ 0 := hα0.ne'
        simp only [r]
        field_simp
      linarith
    have hexpr := corrRatioExpr_mono Δ hratio_ge hratio_le
    rw [← corrDecayRatioFactor_eq_corrRatioExpr] at hexpr
    exact le_trans hmono (le_trans hexpr (by simpa [δ] using hn.le))

end DiscreteRatio

end Papers.arxiv_2312_03906
