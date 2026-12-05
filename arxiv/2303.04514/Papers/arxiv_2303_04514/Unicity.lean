module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michel Waldschmidt, "Lidstone interpolation I. One variable", arXiv:2303.04514v1,
https://arxiv.org/abs/2303.04514v1. Original paper copyright (c) 2023 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_04514/README.md. -/

public import PaperLib.Analysis.Complex.CasoratiWeierstrass
public import PaperLib.Analysis.Complex.ExponentialType.OrderType
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Set.Countable
public import Papers.arxiv_2303_04514.LidstonePoly

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Unicity for Entire Functions of Exponential Type Less Than $\pi$

This module formalizes Section 5 of Michel Waldschmidt's *"Lidstone interpolation I. One variable"*
(`arXiv:2303.04514v1`), establishing the Poritsky--Whittaker unicity theorem for entire functions of
exponential type strictly less than $\pi$ and its two sharpness results:

1. **Parity and $2$-periodicity**: entire functions whose even-order derivatives vanish at $0$ are
   odd, and entire functions whose even-order derivatives vanish at both $0$ and $1$ are
   $2$-periodic.
2. **Poritsky--Whittaker unicity theorem (`TheoremPoristkyUnicite-n=1`)**: an entire function of
   exponential type $< \pi$ whose even-order derivatives at $0$ and $1$ vanish for all sufficiently
   large orders is a polynomial; consequently, an entire function of exponential type $< \pi$ is
   uniquely determined by its even-order derivatives at $0$ and $1$.
3. **Sharpness in type and cofinite exceptional sets**: $\sin(\pi z)$ is transcendental entire of
   exponential type $\pi$ with all even-order derivatives vanishing at $0$ and $1$, whereas
   omitting only finitely many even-order conditions at $0$ and $1$ still forces polynomiality.
4. **Sharpness for infinite exceptional sets (`Lemma:contrexemple-n=1`)**: if an infinite subset
   $E \subseteq \mathbb{N} \times \{0, 1\}$ is omitted, there exists an uncountable family of
   transcendental entire functions of order $0$ with rational Taylor coefficients at $0$ whose
   even-order derivatives at $0$ and $1$ vanish on $E^c$.

## Main declarations

- `Lidstone.neg_comp_eq_neg_of_iteratedDeriv_even_zero`: entire oddness from vanishing even-order
  derivatives at `0`.
- `Lidstone.periodic_two_of_iteratedDeriv_even_zero_one`: entire `2`-periodicity from vanishing
  even-order derivatives at `0` and `1`.
- `Lidstone.eq_zero_of_exponentialType_lt_pi_of_iteratedDeriv_even_zero`: entire unicity from
  exponential type `< π` and vanishing even-order derivatives at `0` and `1`.
- `Lidstone.exists_polynomial_of_exponentialType_lt_pi_of_eventually_iteratedDeriv_even_zero`:
  Poritsky--Whittaker polynomiality theorem (`TheoremPoristkyUnicite-n=1`).
- `Lidstone.eq_of_exponentialType_lt_pi_of_iteratedDeriv_even_eq`: unicity corollary for two
  entire functions of exponential type `< π`.
- `Lidstone.sin_pi_sharpness_unicity`: sharpness at exponential type `π` via `z ↦ sin (π * z)`.
- `Lidstone.exists_polynomial_of_exponentialType_lt_pi_of_cofinite_iteratedDeriv_even_zero`:
  polynomiality when only finitely many even-order conditions at `0` and `1` fail.
- `Lidstone.uncountable_transcendental_order_zero_rat_taylor_of_infinite`: uncountable family of
  order-`0` transcendental entire functions with rational Taylor coefficients vanishing on `Eᶜ` for
  any infinite `E : Set (ℕ × Fin 2)`.

## Source correspondence

Corresponds to Section 5 (, lines 451–515) of `arXiv:2303.04514v1`:
- `TheoremPoristkyUnicite-n=1`: `neg_comp_eq_neg_of_iteratedDeriv_even_zero`,
  `periodic_two_of_iteratedDeriv_even_zero_one`,
  `eq_zero_of_exponentialType_lt_pi_of_iteratedDeriv_even_zero`,
  `exists_polynomial_of_exponentialType_lt_pi_of_eventually_iteratedDeriv_even_zero`,
  `eq_of_exponentialType_lt_pi_of_iteratedDeriv_even_eq`.
- Sharpness remarks (Section 5 bullets): `sin_pi_sharpness_unicity`,
  `exists_polynomial_of_exponentialType_lt_pi_of_cofinite_iteratedDeriv_even_zero`.
- `Lemma:contrexemple-n=1`: `uncountable_transcendental_order_zero_rat_taylor_of_infinite`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_04514.Lidstone

open Complex Filter Metric PaperLib Set Topology
open scoped ENNReal Nat Polynomial

/-! ### 1. Parity and 2-periodicity from vanishing even-order derivatives -/

/-- An entire function `f : ℂ → ℂ` whose even-order derivatives at `0` all vanish is odd:
`f (-z) = -f z` for every `z : ℂ`. -/
theorem neg_comp_eq_neg_of_iteratedDeriv_even_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h0 : ∀ k : ℕ, iteratedDeriv (2 * k) f 0 = 0) (z : ℂ) : f (-z) = -f z := by
  have hneg : HasSum (fun n : ℕ ↦ (n ! : ℂ)⁻¹ • (-z - 0) ^ n • iteratedDeriv n f 0) (f (-z)) :=
    Complex.hasSum_taylorSeries_of_entire hf 0 (-z)
  have hpos : HasSum (fun n : ℕ ↦ -((n ! : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0)) (-f z) :=
    (Complex.hasSum_taylorSeries_of_entire hf 0 z).neg
  have hterm : (fun n : ℕ ↦ (n ! : ℂ)⁻¹ • (-z - 0) ^ n • iteratedDeriv n f 0) =
      (fun n : ℕ ↦ -((n ! : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0)) := by
    funext n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul k, h0 k]
      simp
    · simp only [sub_zero, smul_eq_mul]
      rw [show (-z) ^ (2 * k + 1) = -(z ^ (2 * k + 1)) by
        rw [neg_eq_neg_one_mul, mul_pow, pow_add, pow_mul, neg_one_sq, one_pow, pow_one,
          one_mul, neg_one_mul]]
      ring
  rw [hterm] at hneg
  exact hneg.unique hpos

/-- An entire function `f : ℂ → ℂ` whose even-order derivatives all vanish at `0` and `1` is
`2`-periodic (`Function.Periodic f 2`). -/
theorem periodic_two_of_iteratedDeriv_even_zero_one {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h01 : ∀ k : ℕ, iteratedDeriv (2 * k) f 0 = 0 ∧ iteratedDeriv (2 * k) f 1 = 0) :
    Function.Periodic f 2 := by
  have hodd : ∀ z : ℂ, f (-z) = -f z :=
    neg_comp_eq_neg_of_iteratedDeriv_even_zero hf fun k ↦ (h01 k).1
  let g : ℂ → ℂ := fun z ↦ f (1 - z)
  have hg_diff : Differentiable ℂ g := hf.comp (differentiable_const 1 |>.sub differentiable_id)
  have hg_zero : ∀ k : ℕ, iteratedDeriv (2 * k) g 0 = 0 := by
    intro k
    have hcomp := congrFun (iteratedDeriv_comp_const_sub (2 * k) f 1) 0
    simpa [g, sub_zero, (h01 k).2] using hcomp
  have hg_odd : ∀ w : ℂ, g (-w) = -g w := neg_comp_eq_neg_of_iteratedDeriv_even_zero hg_diff hg_zero
  intro z
  have h1 : f (z + 2) = f (1 - (-(z + 1))) := by
    congr 1
    ring
  have h2 : f (1 - (z + 1)) = f (-z) := by
    congr 1
    ring
  calc
    f (z + 2) = g (-(z + 1)) := h1
    _ = -g (z + 1) := hg_odd (z + 1)
    _ = -f (1 - (z + 1)) := rfl
    _ = -f (-z) := by rw [h2]
    _ = -(-f z) := by rw [hodd z]
    _ = f z := neg_neg (f z)

/-! ### 2. Poritsky--Whittaker unicity theorem (`TheoremPoristkyUnicite-n=1`) -/

private lemma exists_qParam_two_eq {w : ℂ} (hw : w ≠ 0) :
    ∃ z : ℂ, Function.Periodic.qParam 2 z = w ∧ ‖z‖ ≤ 2 + |Real.log ‖w‖| / Real.pi := by
  let z₀ : ℂ := Function.Periodic.invQParam 2 w
  let m : ℤ := Int.floor (z₀.re / 2)
  let z : ℂ := z₀ - ((2 * m : ℤ) : ℂ)
  have hq : Function.Periodic.qParam 2 z = w := by
    have hper : Function.Periodic (Function.Periodic.qParam 2) (2 : ℝ) := by
      intro u
      simp only [Function.Periodic.qParam]
      have harg : 2 * (Real.pi : ℂ) * I * (u + (2 : ℝ)) / (2 : ℝ) =
          2 * (Real.pi : ℂ) * I * u / (2 : ℝ) + 2 * (Real.pi : ℂ) * I := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hq₀ : Function.Periodic.qParam 2 z₀ = w :=
      Function.Periodic.qParam_right_inv two_ne_zero hw
    have hshift : z₀ = z + (m : ℂ) * ((2 : ℝ) : ℂ) := by
      dsimp [z]
      push_cast
      ring
    have hper_m : Function.Periodic.qParam 2 (z + (m : ℂ) * ((2 : ℝ) : ℂ)) =
        Function.Periodic.qParam 2 z := by
      simpa only [zsmul_eq_mul] using hper.int_mul m z
    rw [hshift, hper_m] at hq₀
    exact hq₀
  have hz_re : z.re = z₀.re - 2 * (m : ℝ) := by
    change (z₀ - ((2 * m : ℤ) : ℂ)).re = z₀.re - 2 * (m : ℝ)
    rw [Complex.sub_re, Complex.intCast_re, Int.cast_mul, Int.cast_ofNat]
  have hz_im : z.im = z₀.im := by
    change (z₀ - ((2 * m : ℤ) : ℂ)).im = z₀.im
    rw [Complex.sub_im, Complex.intCast_im, sub_zero]
  have hre_nonneg : 0 ≤ z.re := by
    rw [hz_re]
    have hfloor := Int.floor_le (z₀.re / 2)
    linarith
  have hre_lt : z.re < 2 := by
    rw [hz_re]
    have hlt := Int.lt_floor_add_one (z₀.re / 2)
    linarith
  have him : z.im = -Real.log ‖w‖ / Real.pi := by
    rw [hz_im]
    dsimp [z₀]
    rw [Function.Periodic.im_invQParam]
    ring
  have hnorm : ‖z‖ ≤ 2 + |Real.log ‖w‖| / Real.pi := by
    calc
      ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ = z.re + |-Real.log ‖w‖ / Real.pi| := by rw [abs_of_nonneg hre_nonneg, him]
      _ ≤ 2 + |Real.log ‖w‖| / Real.pi := by
        have habs : |-Real.log ‖w‖ / Real.pi| = |Real.log ‖w‖| / Real.pi := by
          rw [abs_div, abs_neg, abs_of_pos Real.pi_pos]
        rw [habs]
        linarith
  exact ⟨z, hq, hnorm⟩

/-- **Poritsky--Whittaker unicity theorem (zero case)**: an entire function `f : ℂ → ℂ` of
exponential type strictly less than `π` whose even-order derivatives all vanish at `0` and `1` is
identically zero. -/
theorem eq_zero_of_exponentialType_lt_pi_of_iteratedDeriv_even_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (htype : Complex.exponentialType f < ENNReal.ofReal Real.pi)
    (h01 : ∀ k : ℕ, iteratedDeriv (2 * k) f 0 = 0 ∧ iteratedDeriv (2 * k) f 1 = 0) :
    f = 0 := by
  have hper : Function.Periodic f 2 := periodic_two_of_iteratedDeriv_even_zero_one hf h01
  obtain ⟨τ, hτ_mem, C, hC_pos, hbd⟩ :=
    (Complex.exponentialType_lt_iff_exists_exp_bound hf.continuous Real.pi_pos).mp htype
  have hτ_nn : 0 ≤ τ := hτ_mem.1
  have hτ_lt : τ < Real.pi := hτ_mem.2
  let α : ℝ := τ / Real.pi
  have hα_nn : 0 ≤ α := div_nonneg hτ_nn Real.pi_pos.le
  have hα_lt : α < 1 := (div_lt_one Real.pi_pos).mpr hτ_lt
  let g : ℂ → ℂ := Function.Periodic.cuspFunction 2 f
  let C₁ : ℝ := C * Real.exp (2 * τ)
  have hC₁_pos : 0 < C₁ := mul_pos hC_pos (Real.exp_pos _)
  have hg_diff : DifferentiableOn ℂ g (Set.univ \ {0}) := by
    intro w hw
    obtain ⟨z, hzq, _⟩ := exists_qParam_two_eq hw.2
    rw [← hzq]
    exact (Function.Periodic.differentiableAt_cuspFunction two_ne_zero hper
      (hf z)).differentiableWithinAt
  have hg_bound : ∀ w : ℂ, w ≠ 0 → ‖g w‖ ≤ C₁ * Real.exp (α * |Real.log ‖w‖|) := by
    intro w hw
    obtain ⟨z, hzq, hz_le⟩ := exists_qParam_two_eq hw
    have hgw : g w = f z := by
      rw [← hzq]
      exact Function.Periodic.eq_cuspFunction two_ne_zero hper z
    rw [hgw]
    calc
      ‖f z‖ ≤ C * Real.exp (τ * ‖z‖) := hbd z
      _ ≤ C * Real.exp (τ * (2 + |Real.log ‖w‖| / Real.pi)) := by
        gcongr
      _ = C₁ * Real.exp (α * |Real.log ‖w‖|) := by
        dsimp [C₁, α]
        rw [mul_add, Real.exp_add]
        ring_nf
  have hg_small : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ 1 → ‖g w‖ ≤ C₁ * ‖w‖ ^ (-α) := by
    intro w hw_pos hw_le1
    have hlog_nonpos : Real.log ‖w‖ ≤ 0 := Real.log_nonpos hw_pos.le hw_le1
    have habs : |Real.log ‖w‖| = -Real.log ‖w‖ := abs_of_nonpos hlog_nonpos
    have hrpow : Real.exp (α * |Real.log ‖w‖|) = ‖w‖ ^ (-α) := by
      rw [habs, Real.rpow_def_of_pos hw_pos]
      ring_nf
    rw [← hrpow]
    exact hg_bound w (norm_pos_iff.mp hw_pos)
  have hg_large : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖g w‖ ≤ C₁ * ‖w‖ ^ α := by
    intro w hw_ge1
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw_ge1
    have hlog_nn : 0 ≤ Real.log ‖w‖ := Real.log_nonneg hw_ge1
    have habs : |Real.log ‖w‖| = Real.log ‖w‖ := abs_of_nonneg hlog_nn
    have hrpow : Real.exp (α * |Real.log ‖w‖|) = ‖w‖ ^ α := by
      rw [habs, Real.rpow_def_of_pos hw_pos, mul_comm]
    rw [← hrpow]
    exact hg_bound w (norm_pos_iff.mp hw_pos)
  have hg_isLittleO : (fun w : ℂ ↦ g w - g 0) =o[𝓝[≠] 0] (fun w : ℂ ↦ (w - 0)⁻¹) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have htend : Tendsto (fun t : ℝ ↦ C₁ * t ^ (1 - α) + ‖g 0‖ * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ C₁ * t ^ (1 - α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 - α)) 0 :=
          Real.continuousAt_rpow_const 0 (1 - α) (Or.inr (sub_pos.mpr hα_lt).le)
        have hr : Tendsto (fun t : ℝ ↦ t ^ (1 - α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h0 : (0 : ℝ) ^ (1 - α) = 0 := Real.zero_rpow (sub_pos.mpr hα_lt).ne'
          simpa only [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
        simpa only [mul_zero] using hr.const_mul C₁
      have h2 : Tendsto (fun t : ℝ ↦ ‖g 0‖ * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          continuousWithinAt_id.tendsto
        simpa only [mul_zero] using ht.const_mul ‖g 0‖
      simpa only [add_zero] using h1.add h2
    obtain ⟨δ, hδ_pos, hδ_spec⟩ :=
      (Metric.tendsto_nhdsWithin_nhds.mp htend) ε hε
    rw [eventually_nhdsWithin_iff]
    refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℂ) (lt_min hδ_pos zero_lt_one)) ?_
    intro w hw hw_ne
    rw [dist_zero_right] at hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_lt_δ : ‖w‖ < δ := lt_of_lt_of_le hw (min_le_left _ _)
    have hw_le1 : ‖w‖ ≤ 1 := (lt_of_lt_of_le hw (min_le_right _ _)).le
    have hlt_ε : C₁ * ‖w‖ ^ (1 - α) + ‖g 0‖ * ‖w‖ < ε := by
      have hdist : dist ‖w‖ 0 < δ := by simpa [Real.dist_eq, abs_of_pos hw_pos] using hw_lt_δ
      have hspec := hδ_spec hw_pos hdist
      have hnn : 0 ≤ C₁ * ‖w‖ ^ (1 - α) + ‖g 0‖ * ‖w‖ := by positivity
      simpa [Real.dist_eq, abs_of_nonneg hnn] using hspec
    rw [sub_zero, norm_inv]
    calc
      ‖g w - g 0‖ ≤ ‖g w‖ + ‖g 0‖ := norm_sub_le _ _
      _ ≤ C₁ * ‖w‖ ^ (-α) + ‖g 0‖ := add_le_add (hg_small w hw_pos hw_le1) le_rfl
      _ = (C₁ * ‖w‖ ^ (1 - α) + ‖g 0‖ * ‖w‖) * ‖w‖⁻¹ := by
        have hrpow_mul : ‖w‖ ^ (1 - α) * ‖w‖⁻¹ = ‖w‖ ^ (-α) := by
          rw [sub_eq_add_neg, Real.rpow_add hw_pos, Real.rpow_one, mul_right_comm,
            mul_inv_cancel₀ hw_pos.ne', one_mul]
        dsimp [C₁] at *
        rw [add_mul, mul_assoc C₁ (‖w‖ ^ (1 - α)) ‖w‖⁻¹, hrpow_mul,
          mul_assoc ‖g 0‖ ‖w‖ ‖w‖⁻¹, mul_inv_cancel₀ hw_pos.ne', mul_one]
      _ ≤ ε * ‖w‖⁻¹ := mul_le_mul_of_nonneg_right hlt_ε.le (inv_nonneg.mpr hw_pos.le)
  let G : ℂ → ℂ := Function.update g 0 (limUnder (𝓝[≠] 0) g)
  have hG_diffOn : DifferentiableOn ℂ G Set.univ :=
    Complex.differentiableOn_update_limUnder_of_isLittleO Filter.univ_mem hg_diff hg_isLittleO
  have hG_diff : Differentiable ℂ G := differentiableOn_univ.mp hG_diffOn
  have hG_eq : ∀ w : ℂ, w ≠ 0 → G w = g w := fun w hw ↦ Function.update_of_ne hw _ _
  have hG_deriv_zero : ∀ c : ℂ, deriv G c = 0 := by
    intro c
    refine norm_le_zero_iff.mp (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_)
    have htend_inf : Tendsto (fun R : ℝ ↦ C₁ * (2 : ℝ) ^ α * R ^ (α - 1)) atTop (𝓝 0) := by
      have hr : Tendsto (fun R : ℝ ↦ R ^ (α - 1)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (show 0 < -(α - 1) by linarith)).congr fun R ↦ by
          ring_nf
      simpa only [mul_zero] using hr.const_mul (C₁ * (2 : ℝ) ^ α)
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (htend_inf.eventually (gt_mem_nhds hε))
    let R : ℝ := max R₀ (max 2 (2 * ‖c‖))
    have hR_ge2 : 2 ≤ R := le_trans (le_max_left 2 _) (le_max_right R₀ _)
    have hR_pos : 0 < R := by linarith
    have hR_ge2c : 2 * ‖c‖ ≤ R := le_trans (le_max_right 2 _) (le_max_right R₀ _)
    have hR_geR₀ : R₀ ≤ R := le_max_left _ _
    have hcircle : ∀ w ∈ sphere c R, ‖G w‖ ≤ C₁ * (2 : ℝ) ^ α * R ^ α := by
      intro w hw
      have hw_c : ‖w - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hw
      have hw_ge1 : 1 ≤ ‖w‖ := by
        have h1 : R ≤ ‖w‖ + ‖c‖ := by
          calc
            R = ‖w - c‖ := hw_c.symm
            _ = ‖w + (-c)‖ := by rw [sub_eq_add_neg]
            _ ≤ ‖w‖ + ‖-c‖ := norm_add_le _ _
            _ = ‖w‖ + ‖c‖ := by rw [norm_neg]
        linarith
      have hw_le2R : ‖w‖ ≤ 2 * R := by
        calc
          ‖w‖ = ‖(w - c) + c‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - c‖ + ‖c‖ := norm_add_le _ _
          _ ≤ R + R / 2 := by linarith
          _ ≤ 2 * R := by linarith
      have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hw_ge1)
      rw [hG_eq w hw_ne]
      calc
        ‖g w‖ ≤ C₁ * ‖w‖ ^ α := hg_large w hw_ge1
        _ ≤ C₁ * (2 * R) ^ α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg w) hw_le2R hα_nn) hC₁_pos.le
        _ = C₁ * (2 : ℝ) ^ α * R ^ α := by
          dsimp [C₁]
          rw [Real.mul_rpow zero_le_two hR_pos.le]
          ring
    have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR_pos hG_diff.diffContOnCl
      hcircle
    calc
      ‖deriv G c‖ ≤ C₁ * (2 : ℝ) ^ α * R ^ α / R := hder
      _ = C₁ * (2 : ℝ) ^ α * R ^ (α - 1) := by
        rw [mul_div_assoc, Real.rpow_sub hR_pos, Real.rpow_one]
      _ ≤ ε := (hR₀ R hR_geR₀).le
  have hG_const : ∀ w : ℂ, G w = G 1 := fun w ↦ is_const_of_deriv_eq_zero hG_diff hG_deriv_zero w 1
  have hG1 : G 1 = 0 := by
    have hq0 : Function.Periodic.qParam 2 0 = 1 := by
      simp [Function.Periodic.qParam]
    rw [hG_eq 1 one_ne_zero, ← hq0]
    change Function.Periodic.cuspFunction 2 f (Function.Periodic.qParam 2 0) = 0
    rw [Function.Periodic.eq_cuspFunction two_ne_zero hper 0]
    simpa only [mul_zero, iteratedDeriv_zero] using (h01 0).1
  ext z
  have hqz : Function.Periodic.qParam 2 z ≠ 0 := Function.Periodic.qParam_ne_zero z
  calc
    f z = g (Function.Periodic.qParam 2 z) :=
      (Function.Periodic.eq_cuspFunction two_ne_zero hper z).symm
    _ = G (Function.Periodic.qParam 2 z) := (hG_eq _ hqz).symm
    _ = G 1 := hG_const _
    _ = 0 := hG1

/-- **Poritsky--Whittaker unicity theorem (`TheoremPoristkyUnicite-n=1`)**: if `f : ℂ → ℂ` is entire
of exponential type strictly less than `π` and `f^(2k)(0) = f^(2k)(1) = 0` for all sufficiently
large `k : ℕ`, then `f` is a polynomial evaluation map. -/
theorem exists_polynomial_of_exponentialType_lt_pi_of_eventually_iteratedDeriv_even_zero
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (htype : Complex.exponentialType f < ENNReal.ofReal Real.pi)
    (hev : ∃ N : ℕ, ∀ k ≥ N, iteratedDeriv (2 * k) f 0 = 0 ∧ iteratedDeriv (2 * k) f 1 = 0) :
    ∃ P : ℂ[X], f = P.eval := by
  obtain ⟨N, hN⟩ := hev
  let a : ℕ → ℂ := fun k ↦ iteratedDeriv (2 * k) f 0
  let b : ℕ → ℂ := fun k ↦ iteratedDeriv (2 * k) f 1
  have ha : a.support.Finite :=
    (Set.finite_lt_nat N).subset fun k hk ↦ not_le.mp fun hge ↦ hk (hN k hge).1
  have hb : b.support.Finite :=
    (Set.finite_lt_nat N).subset fun k hk ↦ not_le.mp fun hge ↦ hk (hN k hge).2
  obtain ⟨P, hP, -⟩ := existsUnique_polynomial_iteratedDeriv_even_eq a b ha hb
  let ftilde : ℂ → ℂ := fun z ↦ f z - P.eval z
  let hP_diff : Differentiable ℂ P.eval := fun _ ↦ P.differentiableAt
  have hft_diff : Differentiable ℂ ftilde := hf.sub hP_diff
  have hft_type : Complex.exponentialType ftilde < ENNReal.ofReal Real.pi := by
    have hle := Complex.exponentialType_sub_le hf.continuous hP_diff.continuous
    rw [Complex.exponentialType_polynomial_eval] at hle
    exact (hle.trans_eq (max_eq_left bot_le)).trans_lt htype
  have hft_zero : ∀ k : ℕ,
      iteratedDeriv (2 * k) ftilde 0 = 0 ∧ iteratedDeriv (2 * k) ftilde 1 = 0 := by
    intro k
    have hcd_f : ContDiffAt ℂ (2 * k) f 0 :=
      (hf.contDiff (n := ⊤)).contDiffAt.of_le (by exact_mod_cast le_top)
    have hcd_P : ContDiffAt ℂ (2 * k) P.eval 0 :=
      (hP_diff.contDiff (n := ⊤)).contDiffAt.of_le (by exact_mod_cast le_top)
    have hcd_f1 : ContDiffAt ℂ (2 * k) f 1 :=
      (hf.contDiff (n := ⊤)).contDiffAt.of_le (by exact_mod_cast le_top)
    have hcd_P1 : ContDiffAt ℂ (2 * k) P.eval 1 :=
      (hP_diff.contDiff (n := ⊤)).contDiffAt.of_le (by exact_mod_cast le_top)
    refine ⟨?_, ?_⟩
    · change iteratedDeriv (2 * k) (f - P.eval) 0 = 0
      rw [iteratedDeriv_sub hcd_f hcd_P, iteratedDeriv_polynomial_eval, (hP k).1, sub_self]
    · change iteratedDeriv (2 * k) (f - P.eval) 1 = 0
      rw [iteratedDeriv_sub hcd_f1 hcd_P1, iteratedDeriv_polynomial_eval, (hP k).2, sub_self]
  have hft_eq : ftilde = 0 :=
    eq_zero_of_exponentialType_lt_pi_of_iteratedDeriv_even_zero hft_diff hft_type hft_zero
  refine ⟨P, funext fun z ↦ ?_⟩
  exact sub_eq_zero.mp (congrFun hft_eq z)

/-- Unicity corollary of Poritsky--Whittaker: two entire functions `f, g : ℂ → ℂ` of exponential
type strictly less than `π` that agree on all even-order derivatives at `0` and `1` are equal. -/
theorem eq_of_exponentialType_lt_pi_of_iteratedDeriv_even_eq {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hft : Complex.exponentialType f < ENNReal.ofReal Real.pi)
    (hgt : Complex.exponentialType g < ENNReal.ofReal Real.pi)
    (heq : ∀ k : ℕ,
      iteratedDeriv (2 * k) f 0 = iteratedDeriv (2 * k) g 0 ∧
      iteratedDeriv (2 * k) f 1 = iteratedDeriv (2 * k) g 1) :
    f = g := by
  let h : ℂ → ℂ := fun z ↦ f z - g z
  have hh_diff : Differentiable ℂ h := hf.sub hg
  have hh_type : Complex.exponentialType h < ENNReal.ofReal Real.pi :=
    (Complex.exponentialType_sub_le hf.continuous hg.continuous).trans_lt (max_lt hft hgt)
  have hh_zero : ∀ k : ℕ, iteratedDeriv (2 * k) h 0 = 0 ∧ iteratedDeriv (2 * k) h 1 = 0 := by
    intro k
    have hcd_f0 : ContDiffAt ℂ (2 * k) f 0 :=
      (hf.contDiff (n := ⊤)).contDiffAt.of_le (by exact_mod_cast le_top)
    have hcd_g0 : ContDiffAt ℂ (2 * k) g 0 :=
      (hg.contDiff (n := ⊤)).contDiffAt.of_le (by exact_mod_cast le_top)
    have hcd_f1 : ContDiffAt ℂ (2 * k) f 1 :=
      (hf.contDiff (n := ⊤)).contDiffAt.of_le (by exact_mod_cast le_top)
    have hcd_g1 : ContDiffAt ℂ (2 * k) g 1 :=
      (hg.contDiff (n := ⊤)).contDiffAt.of_le (by exact_mod_cast le_top)
    refine ⟨?_, ?_⟩
    · change iteratedDeriv (2 * k) (f - g) 0 = 0
      rw [iteratedDeriv_sub hcd_f0 hcd_g0, (heq k).1, sub_self]
    · change iteratedDeriv (2 * k) (f - g) 1 = 0
      rw [iteratedDeriv_sub hcd_f1 hcd_g1, (heq k).2, sub_self]
  have hh0 : h = 0 :=
    eq_zero_of_exponentialType_lt_pi_of_iteratedDeriv_even_zero hh_diff hh_type hh_zero
  exact funext fun z ↦ sub_eq_zero.mp (congrFun hh0 z)

/-! ### 3. Sharpness results (Section 5 bullets) -/

/-- Sharpness of the exponential type threshold `π`: the function `z ↦ Complex.sin (Real.pi * z)`
is transcendental entire of exponential type equal to `π`, and all its even-order derivatives at `0`
and `1` vanish. -/
theorem sin_pi_sharpness_unicity :
    Differentiable ℂ (fun z ↦ Complex.sin (Real.pi * z)) ∧
      Complex.exponentialType (fun z ↦ Complex.sin (Real.pi * z)) = ENNReal.ofReal Real.pi ∧
      (∀ k : ℕ, iteratedDeriv (2 * k) (fun z ↦ Complex.sin (Real.pi * z)) 0 = 0 ∧
        iteratedDeriv (2 * k) (fun z ↦ Complex.sin (Real.pi * z)) 1 = 0) ∧
      Complex.IsTranscendentalEntire (fun z ↦ Complex.sin (Real.pi * z)) := by
  have hdiff : Differentiable ℂ (fun z ↦ Complex.sin (Real.pi * z)) :=
    Complex.differentiable_sin.comp (differentiable_id.const_mul (Real.pi : ℂ))
  have htype : Complex.exponentialType (fun z ↦ Complex.sin (Real.pi * z)) =
      ENNReal.ofReal Real.pi := by
    simpa using Complex.exponentialType_sin_pi_mul_nat 1
  have heven : ∀ k : ℕ,
      iteratedDeriv (2 * k) (fun z ↦ Complex.sin (Real.pi * z)) 0 = 0 ∧
        iteratedDeriv (2 * k) (fun z ↦ Complex.sin (Real.pi * z)) 1 = 0 := by
    intro k
    have hcd : ContDiff ℂ (2 * k) Complex.sin :=
      (Complex.differentiable_sin.contDiff (n := ⊤)).of_le (by exact_mod_cast le_top)
    have hcomp := iteratedDeriv_comp_const_mul hcd (Real.pi : ℂ)
    have hev : ∀ z : ℂ, iteratedDeriv (2 * k) (fun w ↦ Complex.sin (Real.pi * w)) z =
        (Real.pi : ℂ) ^ (2 * k) * ((-1 : ℂ) ^ k * Complex.sin ((Real.pi : ℂ) * z)) := by
      intro z
      have h1 := congrFun hcomp z
      rw [Complex.iteratedDeriv_even_sin] at h1
      simpa using h1
    refine ⟨?_, ?_⟩
    · rw [hev 0, mul_zero, Complex.sin_zero, mul_zero, mul_zero]
    · rw [hev 1, mul_one, Complex.sin_pi, mul_zero, mul_zero]
  have htrans : Complex.IsTranscendentalEntire (fun z ↦ Complex.sin (Real.pi * z)) := by
    refine ⟨hdiff, fun p hp ↦ ?_⟩
    refine Complex.isTranscendentalEntire_sin.ne_polynomial_eval
      (p.comp (Polynomial.C ((Real.pi : ℂ)⁻¹) * Polynomial.X)) ?_
    ext w
    have hw := congrFun hp ((Real.pi : ℂ)⁻¹ * w)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hmul : (Real.pi : ℂ) * ((Real.pi : ℂ)⁻¹ * w) = w := by
      rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
    rw [hmul] at hw
    simpa [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using hw
  exact ⟨hdiff, htype, heven, htrans⟩

/-- Sharpness for cofinite exceptional sets: if `f : ℂ → ℂ` is entire of exponential type strictly
less than `π` and only finitely many even-order derivatives at `0` and `1` fail to vanish, then
`f` is still a polynomial. -/
theorem exists_polynomial_of_exponentialType_lt_pi_of_cofinite_iteratedDeriv_even_zero
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (htype : Complex.exponentialType f < ENNReal.ofReal Real.pi)
    (hfin : {(k, i) : ℕ × Fin 2 | iteratedDeriv (2 * k) f (i : ℂ) ≠ 0}.Finite) :
    ∃ P : ℂ[X], f = P.eval := by
  let S : Finset (ℕ × Fin 2) := hfin.toFinset
  let N : ℕ := S.sup Prod.fst + 1
  refine exists_polynomial_of_exponentialType_lt_pi_of_eventually_iteratedDeriv_even_zero hf htype
    ⟨N, fun k hk ↦ ⟨?_, ?_⟩⟩
  · by_contra hne
    have hmem : (k, (0 : Fin 2)) ∈ S := hfin.mem_toFinset.mpr (by simpa using hne)
    have hle : k ≤ S.sup Prod.fst := Finset.le_sup (f := Prod.fst) hmem
    omega
  · by_contra hne
    have hmem : (k, (1 : Fin 2)) ∈ S := hfin.mem_toFinset.mpr (by simpa using hne)
    have hle : k ≤ S.sup Prod.fst := Finset.le_sup (f := Prod.fst) hmem
    omega

/-! ### 4. Counterexample for infinite exceptional sets (`Lemma:contrexemple-n=1`) -/

private noncomputable def lidstonePolyQ (p : ℕ × Fin 2) : ℚ[X] :=
  if p.2 = 0 then lidstonePolyZeroQ p.1 else lidstonePolyOneQ p.1

private noncomputable def lidstonePoly (p : ℕ × Fin 2) : ℂ[X] :=
  (lidstonePolyQ p).map (algebraMap ℚ ℂ)

private lemma lidstonePoly_eq (p : ℕ × Fin 2) :
    lidstonePoly p = if p.2 = 0 then lidstonePolyZero p.1 else lidstonePolyOne p.1 := by
  rcases p with ⟨k, i⟩
  fin_cases i
  · simp [lidstonePoly, lidstonePolyQ, lidstonePolyZero_def]
  · simp [lidstonePoly, lidstonePolyQ, lidstonePolyOne_def]

private lemma iteratedDeriv_even_lidstonePoly (p q : ℕ × Fin 2) :
    (Polynomial.derivative^[2 * q.1] (lidstonePoly p)).eval (q.2 : ℂ) =
      if q = p then 1 else 0 := by
  rw [lidstonePoly_eq]
  rcases p with ⟨k, i⟩
  rcases q with ⟨j, l⟩
  fin_cases i <;> fin_cases l
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Nat.cast_zero]
    rw [iteratedDeriv_even_lidstonePolyZero_zero]
    by_cases h1 : j = k
    · subst h1
      simp
    · have hneq : (j, (0 : Fin 2)) ≠ (k, (0 : Fin 2)) := fun heq ↦ h1 (congrArg Prod.fst heq)
      simp [h1, hneq]
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Nat.cast_one]
    rw [iteratedDeriv_even_lidstonePolyZero_one]
    simp
  · have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
    simp only [Fin.isValue, h10, ↓reduceIte, Fin.zero_eta, Nat.cast_zero]
    rw [iteratedDeriv_even_lidstonePolyOne_zero]
    simp
  · have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
    simp only [Fin.isValue, h10, ↓reduceIte, Nat.cast_one]
    rw [iteratedDeriv_even_lidstonePolyOne_one]
    by_cases h1 : j = k
    · subst h1
      simp
    · have hneq : (j, (⟨1, by decide⟩ : Fin 2)) ≠ (k, (⟨1, by decide⟩ : Fin 2)) :=
        fun heq ↦ h1 (congrArg Prod.fst heq)
      simp [h1]

private lemma iteratedDeriv_even_lidstonePolyQ (p q : ℕ × Fin 2) :
    (Polynomial.derivative^[2 * q.1] (lidstonePolyQ p)).eval (q.2 : ℚ) =
      if q = p then 1 else 0 := by
  have h := iteratedDeriv_even_lidstonePoly p q
  rw [lidstonePoly, Polynomial.iterate_derivative_map, ← map_natCast (algebraMap ℚ ℂ) (q.2 : ℕ),
    Polynomial.eval_map_apply] at h
  have hcast : ((if q = p then (1 : ℚ) else 0 : ℚ) : ℂ) = if q = p then 1 else 0 := by
    split_ifs <;> simp
  apply (algebraMap ℚ ℂ).injective
  rw [h, ← hcast, eq_ratCast]

private lemma iterate_derivative_sum_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (n : ℕ) :
    Polynomial.derivative^[n] (∑ p ∈ s, f p) = ∑ p ∈ s, Polynomial.derivative^[n] (f p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Function.iterate_succ_apply']

private lemma iterate_derivative_smul_rat (a : ℚ) (P : ℚ[X]) (n : ℕ) :
    Polynomial.derivative^[n] (a • P) = a • Polynomial.derivative^[n] P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.smul_eq_C_mul, Polynomial.derivative_C_mul,
      ← Polynomial.smul_eq_C_mul, Function.iterate_succ_apply']

private lemma iterate_derivative_add_rat (P Q : ℚ[X]) (n : ℕ) :
    Polynomial.derivative^[n] (P + Q) =
      Polynomial.derivative^[n] P + Polynomial.derivative^[n] Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_add,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

private lemma lidstonePolyQ_linearIndependent (F : Finset (ℕ × Fin 2)) :
    LinearIndependent ℚ (fun p : F ↦ lidstonePolyQ p.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  have hq_eval :
      (Polynomial.derivative^[2 * q.1.1] (∑ p : F, c p • lidstonePolyQ p.1)).eval (q.1.2 : ℚ) =
        0 := by
    rw [hc, Polynomial.iterate_derivative_zero, Polynomial.eval_zero]
  have hsum :
      (Polynomial.derivative^[2 * q.1.1] (∑ p : F, c p • lidstonePolyQ p.1)).eval (q.1.2 : ℚ) =
        c q := by
    rw [iterate_derivative_sum_rat, Polynomial.eval_finsetSum]
    have hterm : ∀ p : F,
        (Polynomial.derivative^[2 * q.1.1] (c p • lidstonePolyQ p.1)).eval (q.1.2 : ℚ) =
          if p = q then c q else 0 := by
      intro p
      rw [iterate_derivative_smul_rat, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
        Polynomial.eval_C, iteratedDeriv_even_lidstonePolyQ]
      by_cases hqp : p = q
      · subst hqp
        simp
      · have hne : (q : ℕ × Fin 2) ≠ (p : ℕ × Fin 2) := fun heq ↦ hqp (Subtype.ext heq.symm)
        simp [hne, show p ≠ q from hqp]
    simp_rw [hterm]
    simp
  rw [hsum] at hq_eval
  exact hq_eval

private noncomputable def coeffPrefixLinearMap (N : ℕ) : ℚ[X] →ₗ[ℚ] (Fin N → ℚ) where
  toFun P := fun j ↦ P.coeff j.1
  map_add' P Q := by ext j; simp
  map_smul' a P := by ext j; simp

private lemma exists_vanishing_below_in_span {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (used : Finset (ℕ × Fin 2)) (N : ℕ) :
    ∃ (F : Finset (ℕ × Fin 2)) (Q : ℚ[X]) (p : ℕ × Fin 2),
      Disjoint F used ∧ (F : Set (ℕ × Fin 2)) ⊆ E ∧
      Q ∈ Submodule.span ℚ ((fun q ↦ lidstonePolyQ q) '' (F : Set (ℕ × Fin 2))) ∧
      Q ≠ 0 ∧ (∀ j < N, Q.coeff j = 0) ∧
      p ∈ F ∧ (Polynomial.derivative^[2 * p.1] Q).eval (p.2 : ℚ) ≠ 0 := by
  classical
  have hE_diff : (E \ (used : Set (ℕ × Fin 2))).Infinite := hE.sdiff used.finite_toSet
  obtain ⟨F, hF_sub, hF_card⟩ := hE_diff.exists_subset_card_eq (N + 1)
  have hF_disj : Disjoint F used := Finset.disjoint_left.mpr fun x hx hxu ↦ (hF_sub hx).2 hxu
  have hF_E : (F : Set (ℕ × Fin 2)) ⊆ E := fun x hx ↦ (hF_sub hx).1
  let V := Submodule.span ℚ (Set.range (fun p : F ↦ lidstonePolyQ p.1))
  have hV_finrank : Module.finrank ℚ V = N + 1 := by
    have hli : LinearIndependent ℚ (fun p : F ↦ lidstonePolyQ p.1) :=
      lidstonePolyQ_linearIndependent F
    rw [finrank_span_eq_card hli]
    simpa using hF_card
  let prefixMap : V →ₗ[ℚ] (Fin N → ℚ) := (coeffPrefixLinearMap N).comp V.subtype
  have hlt_finrank : Module.finrank ℚ (Fin N → ℚ) < Module.finrank ℚ V := by
    rw [Module.finrank_pi, Fintype.card_fin, hV_finrank]
    omega
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have hker : LinearMap.ker prefixMap ≠ ⊥ := prefixMap.ker_ne_bot_of_finrank_lt hlt_finrank
  obtain ⟨Q_sub, hQ_ker, hQ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let Q : ℚ[X] := Q_sub.1
  have hQ_mem : Q ∈ V := Q_sub.2
  have hQ_ne0 : Q ≠ 0 := by
    intro h0
    apply hQ_ne
    exact Subtype.ext h0
  have hQ_coeff : ∀ j < N, Q.coeff j = 0 := by
    intro j hj
    have h0 : prefixMap Q_sub = 0 := LinearMap.mem_ker.mp hQ_ker
    exact congrFun h0 ⟨j, hj⟩
  have hQ_span : Q ∈ Submodule.span ℚ ((fun q ↦ lidstonePolyQ q) '' (F : Set (ℕ × Fin 2))) := by
    simpa [V, Set.image_eq_range] using hQ_mem
  have hex_p : ∃ p ∈ F, (Polynomial.derivative^[2 * p.1] Q).eval (p.2 : ℚ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hQC_zero : Q.map (algebraMap ℚ ℂ) = 0 := by
      apply eq_zero_of_iteratedDeriv_even_eval_zero_one
      intro k
      have hvanish : ∀ i : Fin 2,
          (Polynomial.derivative^[2 * k] (Q.map (algebraMap ℚ ℂ))).eval (i : ℂ) = 0 := by
        intro i
        by_cases hmem : (k, i) ∈ F
        · have hk := hall (k, i) hmem
          rw [Polynomial.iterate_derivative_map, ← map_natCast (algebraMap ℚ ℂ) i.1,
            Polynomial.eval_map_apply, hk, map_zero]
        · have hspan_zero : ∀ P ∈ Submodule.span ℚ
              ((fun q ↦ lidstonePolyQ q) '' (F : Set (ℕ × Fin 2))),
              (Polynomial.derivative^[2 * k] P).eval (i : ℚ) = 0 := by
            intro P hP
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
            · rintro _ ⟨q, hqF, rfl⟩
              rw [iteratedDeriv_even_lidstonePolyQ q (k, i)]
              split_ifs with heq
              · subst heq
                exact absurd hqF hmem
              · rfl
            · simp
            · intro P₁ P₂ _ _ h₁ h₂
              rw [iterate_derivative_add_rat, Polynomial.eval_add, h₁, h₂, add_zero]
            · intro a P₁ _ h₁
              rw [iterate_derivative_smul_rat, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
                Polynomial.eval_C, h₁, mul_zero]
          have hq := hspan_zero Q hQ_span
          rw [Polynomial.iterate_derivative_map, ← map_natCast (algebraMap ℚ ℂ) i.1,
            Polynomial.eval_map_apply, hq, map_zero]
      exact ⟨by simpa using hvanish 0, by simpa using hvanish 1⟩
    have hQ0 : Q = 0 := by
      apply (Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective)
      simpa using hQC_zero
    exact hQ_ne0 hQ0
  obtain ⟨p, hpF, hp_ne⟩ := hex_p
  exact ⟨F, Q, p, hF_disj, hF_E, hQ_span, hQ_ne0, hQ_coeff, hpF, hp_ne⟩

private structure BlockState (E : Set (ℕ × Fin 2)) where
  F : Finset (ℕ × Fin 2)
  Q : ℚ[X]
  p : ℕ × Fin 2
  used : Finset (ℕ × Fin 2)
  nextN : ℕ
  F_disj : Disjoint F used
  F_sub : (F : Set (ℕ × Fin 2)) ⊆ E
  Q_mem : Q ∈ Submodule.span ℚ ((fun q ↦ lidstonePolyQ q) '' (F : Set (ℕ × Fin 2)))
  Q_ne : Q ≠ 0
  Q_coeff : ∀ j < nextN, Q.coeff j = 0
  p_mem : p ∈ F
  p_ne : (Polynomial.derivative^[2 * p.1] Q).eval (p.2 : ℚ) ≠ 0

private noncomputable def nextBlockState {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (used : Finset (ℕ × Fin 2)) (N : ℕ) :
    {s : BlockState E // s.used = used ∧ s.nextN = N} :=
  let h := exists_vanishing_below_in_span hE used N
  ⟨{ F := h.choose
     Q := h.choose_spec.choose
     p := h.choose_spec.choose_spec.choose
     used := used
     nextN := N
     F_disj := h.choose_spec.choose_spec.choose_spec.1
     F_sub := h.choose_spec.choose_spec.choose_spec.2.1
     Q_mem := h.choose_spec.choose_spec.choose_spec.2.2.1
     Q_ne := h.choose_spec.choose_spec.choose_spec.2.2.2.1
     Q_coeff := h.choose_spec.choose_spec.choose_spec.2.2.2.2.1
     p_mem := h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
     p_ne := h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2 }, rfl, rfl⟩

private noncomputable def blockChain {E : Set (ℕ × Fin 2)} (hE : E.Infinite) :
    ℕ → BlockState E
  | 0 => (nextBlockState hE ∅ 0).1
  | m + 1 =>
    let prev := blockChain hE m
    (nextBlockState hE (prev.used ∪ prev.F) (prev.Q.natDegree + 1)).1

private lemma blockChain_nextN_ge {E : Set (ℕ × Fin 2)} (hE : E.Infinite) (m : ℕ) :
    m ≤ (blockChain hE m).nextN := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m _ =>
    have hsucc : (blockChain hE (m + 1)).nextN = (blockChain hE m).Q.natDegree + 1 :=
      (nextBlockState hE _ _).2.2
    have hdeg_ge : (blockChain hE m).nextN ≤ (blockChain hE m).Q.natDegree := by
      by_contra hlt
      push Not at hlt
      have hlead := (blockChain hE m).Q_coeff (blockChain hE m).Q.natDegree hlt
      exact (Polynomial.leadingCoeff_ne_zero.mpr (blockChain hE m).Q_ne) hlead
    omega

private lemma blockChain_nextN_lt_next {E : Set (ℕ × Fin 2)} (hE : E.Infinite) (m : ℕ) :
    (blockChain hE m).Q.natDegree < (blockChain hE (m + 1)).nextN := by
  have hsucc : (blockChain hE (m + 1)).nextN = (blockChain hE m).Q.natDegree + 1 :=
    (nextBlockState hE _ _).2.2
  omega

private lemma blockChain_F_subset_used {E : Set (ℕ × Fin 2)} (hE : E.Infinite) {r m : ℕ}
    (hrm : r < m) : (blockChain hE r).F ⊆ (blockChain hE m).used := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hused : (blockChain hE (m + 1)).used = (blockChain hE m).used ∪ (blockChain hE m).F :=
      (nextBlockState hE _ _).2.1
    rw [hused]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hrm with hlt | rfl
    · exact (ih hlt).trans Finset.subset_union_left
    · exact Finset.subset_union_right

private lemma blockChain_F_disjoint {E : Set (ℕ × Fin 2)} (hE : E.Infinite) {r m : ℕ}
    (hrm : r ≠ m) : Disjoint (blockChain hE r).F (blockChain hE m).F := by
  rcases hrm.lt_or_gt with hlt | hgt
  · exact ((blockChain hE m).F_disj.mono_right (blockChain_F_subset_used hE hlt)).symm
  · exact (blockChain hE r).F_disj.mono_right (blockChain_F_subset_used hE hgt)

private lemma blockChain_nextN_mono {E : Set (ℕ × Fin 2)} (hE : E.Infinite) {r m : ℕ}
    (hrm : r < m) : (blockChain hE r).Q.natDegree < (blockChain hE m).nextN := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hrm with hlt | rfl
    · have hlt' := ih hlt
      have hdeg_le : (blockChain hE m).nextN ≤ (blockChain hE m).Q.natDegree := by
        by_contra hlt_deg
        push Not at hlt_deg
        exact (Polynomial.leadingCoeff_ne_zero.mpr (blockChain hE m).Q_ne)
          ((blockChain hE m).Q_coeff _ hlt_deg)
      exact lt_of_lt_of_le hlt' (hdeg_le.trans (blockChain_nextN_lt_next hE m).le)
    · exact blockChain_nextN_lt_next hE r

private lemma blockChain_coeff_disjoint {E : Set (ℕ × Fin 2)} (hE : E.Infinite) {r m n : ℕ}
    (hrm : r ≠ m) (hr : (blockChain hE r).Q.coeff n ≠ 0) :
    (blockChain hE m).Q.coeff n = 0 := by
  rcases hrm.lt_or_gt with hlt | hgt
  · have hle : n ≤ (blockChain hE r).Q.natDegree := Polynomial.le_natDegree_of_ne_zero hr
    exact (blockChain hE m).Q_coeff n (lt_of_le_of_lt hle (blockChain_nextN_mono hE hlt))
  · have hn_ge : (blockChain hE r).nextN ≤ n := by
      by_contra hlt_n
      push Not at hlt_n
      exact hr ((blockChain hE r).Q_coeff n hlt_n)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (blockChain_nextN_mono hE hgt) hn_ge)

private lemma iteratedDeriv_even_blockChain_eq_zero {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (m : ℕ) {q : ℕ × Fin 2} (hq : q ∉ (blockChain hE m).F) :
    (Polynomial.derivative^[2 * q.1] ((blockChain hE m).Q.map (algebraMap ℚ ℂ))).eval (q.2 : ℂ) =
      0 := by
  have hQ : (Polynomial.derivative^[2 * q.1] (blockChain hE m).Q).eval (q.2 : ℚ) = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (blockChain hE m).Q_mem
    · rintro _ ⟨p, hpF, rfl⟩
      rw [iteratedDeriv_even_lidstonePolyQ p q]
      split_ifs with heq
      · subst heq
        exact absurd hpF hq
      · rfl
    · simp
    · intro P₁ P₂ _ _ h₁ h₂
      rw [iterate_derivative_add_rat, Polynomial.eval_add, h₁, h₂, add_zero]
    · intro a P₁ _ h₁
      rw [iterate_derivative_smul_rat, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
        Polynomial.eval_C, h₁, mul_zero]
  rw [Polynomial.iterate_derivative_map, ← map_natCast (algebraMap ℚ ℂ) q.2.1,
    Polynomial.eval_map_apply, hQ, map_zero]

private noncomputable def blockWeightBound {E : Set (ℕ × Fin 2)} (hE : E.Infinite) (m : ℕ) : ℚ :=
  1 + ∑ j ∈ Finset.range ((blockChain hE m).Q.natDegree + 1), |(blockChain hE m).Q.coeff j|

private lemma blockWeightBound_ge_one {E : Set (ℕ × Fin 2)} (hE : E.Infinite) (m : ℕ) :
    1 ≤ blockWeightBound hE m := by
  dsimp [blockWeightBound]
  linarith [Finset.sum_nonneg (s := Finset.range ((blockChain hE m).Q.natDegree + 1))
    fun j _ ↦ abs_nonneg ((blockChain hE m).Q.coeff j)]

private lemma norm_blockPoly_le {E : Set (ℕ × Fin 2)} (hE : E.Infinite) (m : ℕ) (z : ℂ) :
    ‖((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval z‖ ≤
      (blockWeightBound hE m : ℝ) * (max 1 ‖z‖) ^ (blockChain hE m).Q.natDegree := by
  let P := (blockChain hE m).Q.map (algebraMap ℚ ℂ)
  let d := (blockChain hE m).Q.natDegree
  have hP_deg : P.natDegree = d := by
    simp [P, d]
  have hz1 : 1 ≤ max 1 ‖z‖ := le_max_left 1 ‖z‖
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree < d + 1 by omega)]
  calc
    ‖∑ j ∈ Finset.range (d + 1), P.coeff j * z ^ j‖ ≤
        ∑ j ∈ Finset.range (d + 1), ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (d + 1),
          |((blockChain hE m).Q.coeff j : ℝ)| * (max 1 ‖z‖) ^ d := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hcoeff : ‖P.coeff j‖ = |((blockChain hE m).Q.coeff j : ℝ)| := by
        simp [P, Polynomial.coeff_map, eq_ratCast]
      rw [norm_mul, norm_pow, hcoeff]
      have hzpow : ‖z‖ ^ j ≤ (max 1 ‖z‖) ^ d := by
        calc
          ‖z‖ ^ j ≤ (max 1 ‖z‖) ^ j := pow_le_pow_left₀ (norm_nonneg z) (le_max_right 1 ‖z‖) j
          _ ≤ (max 1 ‖z‖) ^ d := pow_le_pow_right₀ hz1 (by omega)
      exact mul_le_mul_of_nonneg_left hzpow (abs_nonneg _)
    _ = (∑ j ∈ Finset.range (d + 1), |((blockChain hE m).Q.coeff j : ℝ)|) *
          (max 1 ‖z‖) ^ d := (Finset.sum_mul _ _ _).symm
    _ ≤ (blockWeightBound hE m : ℝ) * (max 1 ‖z‖) ^ d := by
      gcongr
      dsimp [blockWeightBound]
      push_cast
      linarith

private noncomputable def blockCoeffQ {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (σ : ℕ → Bool) (m : ℕ) : ℚ :=
  (if σ m then (1 : ℚ) else 2) /
    (blockWeightBound hE m * (2 : ℚ) ^ ((blockChain hE m).Q.natDegree ^ 2))

private lemma blockCoeffQ_pos {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (σ : ℕ → Bool) (m : ℕ) : 0 < blockCoeffQ hE σ m := by
  have h1 : (0 : ℚ) < if σ m then 1 else 2 := by split_ifs <;> norm_num
  have h2 : (0 : ℚ) < blockWeightBound hE m :=
    lt_of_lt_of_le zero_lt_one (blockWeightBound_ge_one hE m)
  exact div_pos h1 (mul_pos h2 (by positivity))

private lemma norm_blockTerm_le {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (σ : ℕ → Bool) (m : ℕ) (z : ℂ) :
    ‖(blockCoeffQ hE σ m : ℂ) * ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval z‖ ≤
      2 * (max 1 ‖z‖) ^ (blockChain hE m).Q.natDegree /
        (2 : ℝ) ^ ((blockChain hE m).Q.natDegree ^ 2) := by
  let d := (blockChain hE m).Q.natDegree
  have hC_pos : (0 : ℝ) < (blockWeightBound hE m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (blockWeightBound_ge_one hE m)
  have hu_le : ‖(blockCoeffQ hE σ m : ℂ)‖ ≤
      2 / ((blockWeightBound hE m : ℝ) * (2 : ℝ) ^ (d ^ 2)) := by
    rw [Complex.norm_ratCast]
    have hnum : |((if σ m then (1 : ℚ) else 2 : ℚ) : ℝ)| ≤ 2 := by
      split_ifs <;> norm_num
    have hden_pos : 0 < (blockWeightBound hE m : ℝ) * (2 : ℝ) ^ (d ^ 2) := by positivity
    rw [blockCoeffQ]
    push_cast
    rw [abs_div, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right hnum hden_pos.le
  rw [norm_mul]
  calc
    ‖(blockCoeffQ hE σ m : ℂ)‖ * ‖((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval z‖
        ≤ (2 / ((blockWeightBound hE m : ℝ) * (2 : ℝ) ^ (d ^ 2))) *
            ((blockWeightBound hE m : ℝ) * (max 1 ‖z‖) ^ d) :=
          mul_le_mul hu_le (norm_blockPoly_le hE m z) (norm_nonneg _) (by positivity)
    _ = 2 * (max 1 ‖z‖) ^ d / (2 : ℝ) ^ (d ^ 2) := by
          field_simp [hC_pos.ne']

private lemma rpow_sq_bound (r : ℝ) (hr : 1 ≤ r) (d : ℕ) :
    2 * r ^ d / (2 : ℝ) ^ (d ^ 2) ≤
      (2 * Real.exp ((Real.log (2 * r)) ^ 2 / (2 * Real.log 2))) * (1 / 2 : ℝ) ^ d := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_lhs : 2 * r ^ d / (2 : ℝ) ^ (d ^ 2) =
      2 * (1 / 2 : ℝ) ^ d *
        Real.exp ((d : ℝ) * Real.log (2 * r) - (d : ℝ) ^ 2 * Real.log 2) := by
    have hpow2 : (2 : ℝ) ^ (d ^ 2) = Real.exp ((d : ℝ) ^ 2 * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, Nat.cast_pow]
      ring_nf
    have hpow_half : (1 / 2 : ℝ) ^ d = Real.exp (-(d : ℝ) * Real.log 2) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two]
      rw [← Real.exp_neg]
      ring_nf
    have hpow_r : r ^ d = Real.exp ((d : ℝ) * Real.log r) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos]
      ring_nf
    have hlog_mul : Real.log (2 * r) = Real.log 2 + Real.log r :=
      Real.log_mul two_ne_zero hr_pos.ne'
    rw [hpow2, hpow_half, hpow_r, div_eq_mul_inv, ← Real.exp_neg, mul_assoc, mul_assoc,
      ← Real.exp_add, ← Real.exp_add, hlog_mul]
    congr 2
    ring
  have hquad : (d : ℝ) * Real.log (2 * r) - (d : ℝ) ^ 2 * Real.log 2 ≤
      (Real.log (2 * r)) ^ 2 / (2 * Real.log 2) := by
    have hsq : 0 ≤ ((d : ℝ) * Real.log 2 - Real.log (2 * r) / 2) ^ 2 := sq_nonneg _
    have hmul_div :=
      mul_div_cancel₀ ((Real.log (2 * r)) ^ 2) (mul_ne_zero two_ne_zero hlog2_pos.ne')
    nlinarith [hsq, hmul_div]
  rw [hexp_lhs]
  calc
    2 * (1 / 2 : ℝ) ^ d * Real.exp ((d : ℝ) * Real.log (2 * r) - (d : ℝ) ^ 2 * Real.log 2)
        ≤ 2 * (1 / 2 : ℝ) ^ d * Real.exp ((Real.log (2 * r)) ^ 2 / (2 * Real.log 2)) := by
          gcongr
    _ = (2 * Real.exp ((Real.log (2 * r)) ^ 2 / (2 * Real.log 2))) * (1 / 2 : ℝ) ^ d := by ring

private lemma blockChain_natDegree_ge {E : Set (ℕ × Fin 2)} (hE : E.Infinite) (m : ℕ) :
    m ≤ (blockChain hE m).Q.natDegree := by
  have hm := blockChain_nextN_ge hE m
  have hdeg : (blockChain hE m).nextN ≤ (blockChain hE m).Q.natDegree := by
    by_contra hlt
    push Not at hlt
    exact (Polynomial.leadingCoeff_ne_zero.mpr (blockChain hE m).Q_ne)
      ((blockChain hE m).Q_coeff _ hlt)
  exact hm.trans hdeg

private lemma summable_half_pow_natDegree {E : Set (ℕ × Fin 2)} (hE : E.Infinite) :
    Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (blockChain hE m).Q.natDegree) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) summable_geometric_two
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (blockChain_natDegree_ge hE m)

private noncomputable def counterexampleFn {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (σ : ℕ → Bool) (z : ℂ) : ℂ :=
  ∑' m : ℕ, (blockCoeffQ hE σ m : ℂ) * ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval z

private lemma counterexampleFn_tendstoLocallyUniformly {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (σ : ℕ → Bool) :
    TendstoLocallyUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦
        ∑ m ∈ Finset.range N,
          (blockCoeffQ hE σ m : ℂ) * ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval z)
      (counterexampleFn hE σ) atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max 1 R₀
  have hR1 : 1 ≤ R := le_max_left 1 R₀
  let M : ℝ := 2 * Real.exp ((Real.log (2 * R)) ^ 2 / (2 * Real.log 2))
  let u : ℕ → ℝ := fun m ↦ M * (1 / 2 : ℝ) ^ (blockChain hE m).Q.natDegree
  have hu_sum : Summable u := (summable_half_pow_natDegree hE).mul_left M
  refine tendstoUniformlyOn_tsum_nat hu_sum fun m z hz ↦ ?_
  have hz_le : ‖z‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hz)
  have hmax_le : max 1 ‖z‖ ≤ R := max_le hR1 (hz_le.trans (le_max_right 1 R₀))
  calc
    ‖(blockCoeffQ hE σ m : ℂ) * ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval z‖
        ≤ 2 * (max 1 ‖z‖) ^ (blockChain hE m).Q.natDegree /
            (2 : ℝ) ^ ((blockChain hE m).Q.natDegree ^ 2) := norm_blockTerm_le hE σ m z
    _ ≤ 2 * R ^ (blockChain hE m).Q.natDegree /
            (2 : ℝ) ^ ((blockChain hE m).Q.natDegree ^ 2) := by
          gcongr
    _ ≤ u m := rpow_sq_bound R hR1 (blockChain hE m).Q.natDegree

private lemma counterexampleFn_differentiable {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (σ : ℕ → Bool) : Differentiable ℂ (counterexampleFn hE σ) := by
  rw [← differentiableOn_univ]
  refine (counterexampleFn_tendstoLocallyUniformly hE σ).differentiableOn ?_ isOpen_univ
  filter_upwards with N
  refine DifferentiableOn.fun_sum fun m _ ↦ ?_
  have hd : Differentiable ℂ (fun z : ℂ ↦ ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval z) :=
    fun _ ↦ ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).differentiableAt
  exact (hd.const_mul _).differentiableOn

private lemma counterexampleFn_tendsto_iteratedDeriv {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (σ : ℕ → Bool) (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun N : ℕ ↦ iteratedDeriv n (fun z : ℂ ↦
        ∑ m ∈ Finset.range N,
          (blockCoeffQ hE σ m : ℂ) * ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval z))
      (iteratedDeriv n (counterexampleFn hE σ)) atTop Set.univ := by
  induction n with
  | zero =>
    simpa only [iteratedDeriv_zero] using counterexampleFn_tendstoLocallyUniformly hE σ
  | succ n ih =>
    have hdiff : ∀ᶠ N : ℕ in atTop,
        DifferentiableOn ℂ (iteratedDeriv n (fun z : ℂ ↦
          ∑ m ∈ Finset.range N,
            (blockCoeffQ hE σ m : ℂ) * ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval z))
          Set.univ := by
      filter_upwards with N
      refine Differentiable.differentiableOn ?_
      refine Differentiable.iteratedDeriv ?_ n
      refine Differentiable.fun_sum fun m _ ↦ ?_
      have hd : Differentiable ℂ
          (fun z : ℂ ↦ ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval z) :=
        fun _ ↦ ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).differentiableAt
      exact hd.const_mul _
    have hderiv := ih.deriv hdiff isOpen_univ
    refine (hderiv.congr fun N z _ ↦ ?_).congr_right fun z _ ↦ congrFun iteratedDeriv_succ.symm z
    exact congrFun iteratedDeriv_succ.symm z

private lemma counterexampleFn_iteratedDeriv_at_finset {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (σ : ℕ → Bool) (n : ℕ) (z : ℂ) :
    Tendsto (fun N : ℕ ↦
      ∑ m ∈ Finset.range N,
        (blockCoeffQ hE σ m : ℂ) *
          (Polynomial.derivative^[n] ((blockChain hE m).Q.map (algebraMap ℚ ℂ))).eval z)
      atTop (𝓝 (iteratedDeriv n (counterexampleFn hE σ) z)) := by
  have ht := (counterexampleFn_tendsto_iteratedDeriv hE σ n).tendsto_at (Set.mem_univ z)
  refine ht.congr fun N ↦ ?_
  have hsum : iteratedDeriv n (fun w : ℂ ↦
      ∑ m ∈ Finset.range N,
        (blockCoeffQ hE σ m : ℂ) * ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval w) z =
      ∑ m ∈ Finset.range N,
        iteratedDeriv n (fun w : ℂ ↦
          (blockCoeffQ hE σ m : ℂ) * ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval w) z := by
    refine iteratedDeriv_fun_sum fun m _ ↦ ?_
    have hpoly : Differentiable ℂ
        (fun w : ℂ ↦ ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval w) :=
      fun _ ↦ ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).differentiableAt
    have hd : Differentiable ℂ (fun w : ℂ ↦
        (blockCoeffQ hE σ m : ℂ) * ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval w) :=
      hpoly.const_mul _
    exact (hd.contDiff (n := ⊤)).contDiffAt.of_le (by exact_mod_cast le_top)
  rw [hsum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_polynomial_eval]

private lemma counterexampleFn_entireOrder_zero {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (σ : ℕ → Bool) : Complex.entireOrder (counterexampleFn hE σ) = 0 := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero]
  refine Complex.entireOrder_le_of_orderLE le_rfl ?_
  rw [TauCeti.orderLE_def]
  intro A' hA'
  have hlog_littleO : (fun x : ℝ ↦ (Real.log x) ^ 2) =o[atTop] (fun x : ℝ ↦ x ^ A') := by
    have h1 := isLittleO_log_rpow_atTop (half_pos hA')
    have h2 : (fun x : ℝ ↦ (Real.log x) ^ 2) =o[atTop] (fun x : ℝ ↦ (x ^ (A' / 2)) ^ 2) := by
      simpa only [sq] using h1.mul h1
    refine h2.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, Nat.cast_ofNat, div_mul_cancel₀ A' two_ne_zero]
  have hev_log : ∀ᶠ r : ℝ in atTop,
      (Real.log (2 * r)) ^ 2 / (2 * Real.log 2) ≤ r ^ A' := by
    have hcomp := hlog_littleO.comp_tendsto (tendsto_id.const_mul_atTop zero_lt_two)
    have hpow_O : (fun r : ℝ ↦ (2 * r) ^ A') =O[atTop] (fun r : ℝ ↦ r ^ A') := by
      refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ A') ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr _),
        abs_of_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two hr) _)]
      rw [Real.mul_rpow zero_le_two hr, mul_comm ((2 : ℝ) ^ A') (r ^ A')]
    have hconst : (fun r : ℝ ↦ (Real.log (2 * r)) ^ 2 / (2 * Real.log 2)) =o[atTop]
        (fun r : ℝ ↦ r ^ A') := by
      have hscale : (fun r : ℝ ↦ (Real.log (2 * r)) ^ 2 / (2 * Real.log 2)) =
          (fun r : ℝ ↦ (2 * Real.log 2)⁻¹ * (Real.log (2 * r)) ^ 2) := by
        funext r; ring
      rw [hscale]
      exact (hcomp.const_mul_left _).trans_isBigO hpow_O
    filter_upwards [hconst.eventuallyLE, eventually_ge_atTop (0 : ℝ)] with r hr hr0
    have hnn : 0 ≤ (Real.log (2 * r)) ^ 2 / (2 * Real.log 2) :=
      div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (Real.log_pos (by norm_num)).le)
    have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hr_nn : 0 ≤ r ^ A' := Real.rpow_nonneg hr0 _
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg hr_nn, abs_of_nonneg hlog2_nn]
      using hr
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [eventually_cobounded_le_norm 1,
    (tendsto_norm_cobounded_atTop.eventually hev_log)] with z hz1 hz_log
  have hmax : max 1 ‖z‖ = ‖z‖ := max_eq_right hz1
  let M : ℝ := 2 * Real.exp ((Real.log (2 * ‖z‖)) ^ 2 / (2 * Real.log 2))
  have hterm_le : ∀ m : ℕ,
      ‖(blockCoeffQ hE σ m : ℂ) * ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval z‖ ≤
        M * (1 / 2 : ℝ) ^ (blockChain hE m).Q.natDegree := by
    intro m
    calc
      ‖(blockCoeffQ hE σ m : ℂ) * ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval z‖
          ≤ 2 * (max 1 ‖z‖) ^ (blockChain hE m).Q.natDegree /
              (2 : ℝ) ^ ((blockChain hE m).Q.natDegree ^ 2) := norm_blockTerm_le hE σ m z
      _ = 2 * ‖z‖ ^ (blockChain hE m).Q.natDegree /
            (2 : ℝ) ^ ((blockChain hE m).Q.natDegree ^ 2) := by rw [hmax]
      _ ≤ M * (1 / 2 : ℝ) ^ (blockChain hE m).Q.natDegree :=
        rpow_sq_bound ‖z‖ hz1 (blockChain hE m).Q.natDegree
  have hsum_maj : Summable (fun m : ℕ ↦ M * (1 / 2 : ℝ) ^ (blockChain hE m).Q.natDegree) :=
    (summable_half_pow_natDegree hE).mul_left M
  have htsum_maj : (∑' m : ℕ, M * (1 / 2 : ℝ) ^ (blockChain hE m).Q.natDegree) ≤ 2 * M := by
    have hgeom : (∑' m : ℕ, M * (1 / 2 : ℝ) ^ m) = 2 * M := by
      rw [tsum_mul_left, tsum_geometric_two]
      ring
    rw [← hgeom]
    exact hsum_maj.tsum_le_tsum
      (fun m ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (blockChain_natDegree_ge hE m))
        (by positivity))
      (summable_geometric_two.mul_left M)
  have hnorm_sum : Summable (fun m : ℕ ↦
      ‖(blockCoeffQ hE σ m : ℂ) * ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval z‖) :=
    hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hle_norm :
      ‖counterexampleFn hE σ z‖ ≤ 4 * Real.exp ((Real.log (2 * ‖z‖)) ^ 2 / (2 * Real.log 2)) :=
    calc
      ‖counterexampleFn hE σ z‖
          ≤ ∑' m : ℕ, ‖(blockCoeffQ hE σ m : ℂ) *
              ((blockChain hE m).Q.map (algebraMap ℚ ℂ)).eval z‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' m : ℕ, M * (1 / 2 : ℝ) ^ (blockChain hE m).Q.natDegree :=
            hnorm_sum.tsum_le_tsum hterm_le hsum_maj
      _ ≤ 2 * M := htsum_maj
      _ = 4 * Real.exp ((Real.log (2 * ‖z‖)) ^ 2 / (2 * Real.log 2)) := by dsimp [M]; ring
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact hle_norm.trans (by gcongr)

private lemma counterexampleFn_iteratedDeriv_even_outside {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (σ : ℕ → Bool) {p : ℕ × Fin 2} (hp : p ∈ Eᶜ) :
    iteratedDeriv (2 * p.1) (counterexampleFn hE σ) (p.2 : ℂ) = 0 := by
  have ht := counterexampleFn_iteratedDeriv_at_finset hE σ (2 * p.1) (p.2 : ℂ)
  have hzero : (fun N : ℕ ↦
      ∑ m ∈ Finset.range N,
        (blockCoeffQ hE σ m : ℂ) *
          (Polynomial.derivative^[2 * p.1] ((blockChain hE m).Q.map (algebraMap ℚ ℂ))).eval
            (p.2 : ℂ)) = fun _ ↦ 0 := by
    funext N
    apply Finset.sum_eq_zero
    intro m _
    have hp_not : p ∉ (blockChain hE m).F := fun hmem ↦ hp ((blockChain hE m).F_sub hmem)
    rw [iteratedDeriv_even_blockChain_eq_zero hE m hp_not, mul_zero]
  rw [hzero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma counterexampleFn_iteratedDeriv_even_p {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (σ : ℕ → Bool) (m : ℕ) :
    iteratedDeriv (2 * (blockChain hE m).p.1) (counterexampleFn hE σ) ((blockChain hE m).p.2 : ℂ) =
      (blockCoeffQ hE σ m : ℂ) *
        (((Polynomial.derivative^[2 * (blockChain hE m).p.1] (blockChain hE m).Q).eval
          ((blockChain hE m).p.2 : ℚ) : ℚ) : ℂ) := by
  let q := (blockChain hE m).p
  have ht := counterexampleFn_iteratedDeriv_at_finset hE σ (2 * q.1) (q.2 : ℂ)
  have hev : ∀ᶠ N : ℕ in atTop,
      (∑ r ∈ Finset.range N,
        (blockCoeffQ hE σ r : ℂ) *
          (Polynomial.derivative^[2 * q.1] ((blockChain hE r).Q.map (algebraMap ℚ ℂ))).eval
            (q.2 : ℂ)) =
      (blockCoeffQ hE σ m : ℂ) *
        (((Polynomial.derivative^[2 * q.1] (blockChain hE m).Q).eval (q.2 : ℚ) : ℚ) : ℂ) := by
    filter_upwards [eventually_gt_atTop m] with N hN
    rw [Finset.sum_eq_single m]
    · rw [Polynomial.iterate_derivative_map, ← map_natCast (algebraMap ℚ ℂ) q.2.1,
        Polynomial.eval_map_apply, eq_ratCast]
    · intro r _ hrm
      have hdisj := blockChain_F_disjoint hE hrm
      have hnot : q ∉ (blockChain hE r).F :=
        Finset.disjoint_right.mp hdisj (blockChain hE m).p_mem
      rw [iteratedDeriv_even_blockChain_eq_zero hE r hnot, mul_zero]
    · intro hmN
      exact absurd (Finset.mem_range.mpr hN) hmN
  have ht_const : Tendsto (fun _ : ℕ ↦
      (blockCoeffQ hE σ m : ℂ) *
        (((Polynomial.derivative^[2 * q.1] (blockChain hE m).Q).eval (q.2 : ℚ) : ℚ) : ℂ))
      atTop (𝓝 (iteratedDeriv (2 * q.1) (counterexampleFn hE σ) (q.2 : ℂ))) :=
    ht.congr' hev
  exact tendsto_nhds_unique ht_const tendsto_const_nhds

private lemma counterexampleFn_rat_taylor {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (σ : ℕ → Bool) (n : ℕ) :
    ∃ q : ℚ, iteratedDeriv n (counterexampleFn hE σ) 0 / (n.factorial : ℂ) = (q : ℂ) := by
  by_cases hex : ∃ m : ℕ, (blockChain hE m).Q.coeff n ≠ 0
  · obtain ⟨m, hm⟩ := hex
    have ht := counterexampleFn_iteratedDeriv_at_finset hE σ n 0
    have hev : ∀ᶠ N : ℕ in atTop,
        (∑ r ∈ Finset.range N,
          (blockCoeffQ hE σ r : ℂ) *
            (Polynomial.derivative^[n] ((blockChain hE r).Q.map (algebraMap ℚ ℂ))).eval 0) =
        (n.factorial : ℂ) * (blockCoeffQ hE σ m : ℂ) * ((blockChain hE m).Q.coeff n : ℂ) := by
      filter_upwards [eventually_gt_atTop m] with N hN
      rw [Finset.sum_eq_single m]
      · rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
          nsmul_eq_mul, Nat.descFactorial_self, Polynomial.coeff_map, eq_ratCast]
        ring
      · intro r _ hrm
        have hzero : (blockChain hE r).Q.coeff n = 0 := blockChain_coeff_disjoint hE hrm.symm hm
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
          nsmul_eq_mul, Nat.descFactorial_self, Polynomial.coeff_map, eq_ratCast, hzero,
          Rat.cast_zero, mul_zero, mul_zero]
      · intro hmN
        exact absurd (Finset.mem_range.mpr hN) hmN
    have hval : iteratedDeriv n (counterexampleFn hE σ) 0 =
        (n.factorial : ℂ) * (blockCoeffQ hE σ m : ℂ) * ((blockChain hE m).Q.coeff n : ℂ) :=
      tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds
    refine ⟨blockCoeffQ hE σ m * (blockChain hE m).Q.coeff n, ?_⟩
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hval, mul_assoc, mul_div_cancel_left₀ _ hfac]
    push_cast
    rfl
  · push Not at hex
    have ht := counterexampleFn_iteratedDeriv_at_finset hE σ n 0
    have hzero : (fun N : ℕ ↦
        ∑ r ∈ Finset.range N,
          (blockCoeffQ hE σ r : ℂ) *
            (Polynomial.derivative^[n] ((blockChain hE r).Q.map (algebraMap ℚ ℂ))).eval 0) =
        fun _ ↦ 0 := by
      funext N
      apply Finset.sum_eq_zero
      intro r _
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
        nsmul_eq_mul, Nat.descFactorial_self, Polynomial.coeff_map, eq_ratCast, hex r,
        Rat.cast_zero, mul_zero, mul_zero]
    rw [hzero] at ht
    have hval : iteratedDeriv n (counterexampleFn hE σ) 0 = 0 :=
      tendsto_nhds_unique ht tendsto_const_nhds
    exact ⟨0, by simp [hval]⟩

private lemma counterexampleFn_transcendental {E : Set (ℕ × Fin 2)} (hE : E.Infinite)
    (σ : ℕ → Bool) : Complex.IsTranscendentalEntire (counterexampleFn hE σ) := by
  refine ⟨counterexampleFn_differentiable hE σ, fun P hP ↦ ?_⟩
  have hfin : {m : ℕ | 2 * (blockChain hE m).p.1 ≤ P.natDegree}.Finite := by
    have hinj : Function.Injective (fun m : ℕ ↦ (blockChain hE m).p) := by
      intro m₁ m₂ hm
      by_contra hne
      have hdisj := blockChain_F_disjoint hE hne
      have hmem₂ : (blockChain hE m₁).p ∈ (blockChain hE m₂).F := by
        change (fun m ↦ (blockChain hE m).p) m₁ ∈ (blockChain hE m₂).F
        rw [hm]
        exact (blockChain hE m₂).p_mem
      exact Finset.disjoint_left.mp hdisj (blockChain hE m₁).p_mem hmem₂
    let box : Finset (ℕ × Fin 2) := Finset.range (P.natDegree + 1) ×ˢ (Finset.univ : Finset (Fin 2))
    have hsub : (fun m : ℕ ↦ (blockChain hE m).p) ''
          {m : ℕ | 2 * (blockChain hE m).p.1 ≤ P.natDegree} ⊆ (box : Set (ℕ × Fin 2)) := by
      rintro _ ⟨m, hm, rfl⟩
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      have hm_le : 2 * (blockChain hE m).p.1 ≤ P.natDegree := hm
      dsimp only
      exact ⟨by omega, Finset.mem_univ _⟩
    exact (box.finite_toSet.subset hsub).of_finite_image hinj.injOn
  obtain ⟨m, hm⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  have hgt : P.natDegree < 2 * (blockChain hE m).p.1 := by
    by_contra hle
    push Not at hle
    exact hm.2 hle
  have hderiv_f := counterexampleFn_iteratedDeriv_even_p hE σ m
  have hderiv_P : iteratedDeriv (2 * (blockChain hE m).p.1) P.eval ((blockChain hE m).p.2 : ℂ) =
      0 := by
    rw [iteratedDeriv_polynomial_eval, Polynomial.iterate_derivative_eq_zero hgt,
      Polynomial.eval_zero]
  rw [← hP] at hderiv_P
  rw [hderiv_f] at hderiv_P
  have hne_u : (blockCoeffQ hE σ m : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (blockCoeffQ_pos hE σ m).ne'
  have hne_Q :
      (((Polynomial.derivative^[2 * (blockChain hE m).p.1] (blockChain hE m).Q).eval
        ((blockChain hE m).p.2 : ℚ) : ℚ) : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (blockChain hE m).p_ne
  exact mul_ne_zero hne_u hne_Q hderiv_P

private lemma counterexampleFn_injective {E : Set (ℕ × Fin 2)} (hE : E.Infinite) :
    Function.Injective (counterexampleFn hE) := by
  intro σ₁ σ₂ hσ
  funext m
  have hd := congrArg (fun f : ℂ → ℂ ↦
    iteratedDeriv (2 * (blockChain hE m).p.1) f ((blockChain hE m).p.2 : ℂ)) hσ
  rw [counterexampleFn_iteratedDeriv_even_p hE σ₁ m,
    counterexampleFn_iteratedDeriv_even_p hE σ₂ m] at hd
  have hne_Q :
      (((Polynomial.derivative^[2 * (blockChain hE m).p.1] (blockChain hE m).Q).eval
        ((blockChain hE m).p.2 : ℚ) : ℚ) : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (blockChain hE m).p_ne
  have hu : blockCoeffQ hE σ₁ m = blockCoeffQ hE σ₂ m :=
    Rat.cast_injective (mul_right_cancel₀ hne_Q hd)
  have hnum : (if σ₁ m then (1 : ℚ) else 2) = if σ₂ m then 1 else 2 := by
    have hden : blockWeightBound hE m * (2 : ℚ) ^ ((blockChain hE m).Q.natDegree ^ 2) ≠ 0 := by
      have hbw : 0 < blockWeightBound hE m :=
        lt_of_lt_of_le zero_lt_one (blockWeightBound_ge_one hE m)
      positivity
    exact div_left_inj₀ hden |>.mp hu
  cases h1 : σ₁ m <;> cases h2 : σ₂ m <;> simp [h1, h2] at hnum ⊢

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf fun n ↦ !(f n n)
  have h1 := congrFun hn n
  simp at h1

/-- **Sharpness for infinite exceptional sets (`Lemma:contrexemple-n=1`)**: for any infinite subset
`E : Set (ℕ × Fin 2)`, the set of transcendental entire functions `f : ℂ → ℂ` of numerical growth
order `0` with rational Taylor coefficients at `0` such that `iteratedDeriv (2 * p.1) f p.2 = 0`
for all `p ∈ Eᶜ` is uncountable (`¬ S.Countable`). -/
theorem uncountable_transcendental_order_zero_rat_taylor_of_infinite
    {E : Set (ℕ × Fin 2)} (hE : E.Infinite) :
    ¬ ({f : ℂ → ℂ |
        Complex.IsTranscendentalEntire f ∧
        Complex.entireOrder f = 0 ∧
        (∀ n : ℕ, ∃ q : ℚ, iteratedDeriv n f 0 / (n.factorial : ℂ) = (q : ℂ)) ∧
        ∀ p ∈ Eᶜ, iteratedDeriv (2 * p.1) f (p.2 : ℂ) = 0}).Countable := by
  let S : Set (ℂ → ℂ) := {f : ℂ → ℂ |
    Complex.IsTranscendentalEntire f ∧
    Complex.entireOrder f = 0 ∧
    (∀ n : ℕ, ∃ q : ℚ, iteratedDeriv n f 0 / (n.factorial : ℂ) = (q : ℂ)) ∧
    ∀ p ∈ Eᶜ, iteratedDeriv (2 * p.1) f (p.2 : ℂ) = 0}
  intro hcnt
  have hmem : ∀ σ : ℕ → Bool, counterexampleFn hE σ ∈ S := fun σ ↦
    ⟨counterexampleFn_transcendental hE σ,
     counterexampleFn_entireOrder_zero hE σ,
     counterexampleFn_rat_taylor hE σ,
     fun _ hp ↦ counterexampleFn_iteratedDeriv_even_outside hE σ hp⟩
  let ι : (ℕ → Bool) → S := fun σ ↦ ⟨counterexampleFn hE σ, hmem σ⟩
  have hι : Function.Injective ι := fun σ₁ σ₂ h ↦
    counterexampleFn_injective hE (congrArg Subtype.val h)
  have hc_sub : Countable S := hcnt.to_subtype
  exact not_countable_nat_bool hι.countable

end Papers.arxiv_2303_04514.Lidstone
