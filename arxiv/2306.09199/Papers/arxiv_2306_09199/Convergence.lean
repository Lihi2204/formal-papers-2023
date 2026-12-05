module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Federica Ferrarese, Claudia
   Totzeck, "Kinetic based optimization enhanced by genetic dynamics", arXiv:2306.09199 (v1),
   https://arxiv.org/abs/2306.09199v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09199.Moments
public import Papers.arxiv_2306_09199.Transitions
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Convergence Estimates and Concentration for Mean-Field GKBO (Section 4.2)

This module formalizes the analytical convergence estimates in Section 4.2 of Giacomo Albi,
Federica Ferrarese, and Claudia Totzeck, *Kinetic based optimization enhanced by genetic dynamics*
(`arXiv:2306.09199v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Variation-of-constants variance bound and improper integral
   bounds (`AFT_arxiv.tex:760–784`)**: proves `V(t) ≤ (V(0) + C_v^0 γ_m t) exp(-C_v t)` together
   with exact upper bounds for the exponential, linear-exponential, peak square-root, and
   combined square-root exponential integrals used in Proposition 2.
2. **Convergence of the population center of mass (`\label{eq:proof_m_1}`–`\label{eq:xtilde}`,
   `AFT_arxiv.tex:689–715`)**: proves that `‖m'(t)‖` decays exponentially and therefore `m(t)` is
   Cauchy and converges to a unique consensus limit `xTilde ∈ ℝ^d` as `t → ∞`.
3. **Chebyshev / Lipschitz concentration of the Gibbs partition function (`\label{eq:M_alpha5}`,
   `AFT_arxiv.tex:794–797`)**: proves `M_α(t) → exp(-α E(xTilde))` as `t → ∞` whenever `m(t) →
   xTilde` and the total population variance vanishes.

## Main declarations

- `Papers.arxiv_2306_09199.variance_le_linear_exp_of_derivWithin_le`: Grönwall /
  variation-of-constants variance bound.
- `Papers.arxiv_2306_09199.integral_exp_decay_le`,
  `Papers.arxiv_2306_09199.integral_mul_exp_decay_le`,
  `Papers.arxiv_2306_09199.sqrt_add_le_sqrt_add_sqrt`,
  `Papers.arxiv_2306_09199.peak_sqrt_mul_exp_le`,
  `Papers.arxiv_2306_09199.integral_sqrt_linear_exp_le`: exponential, peak, and square-root
  integral estimates (`\label{eq:mu}`, `AFT_arxiv.tex:760–784`).
- `Papers.arxiv_2306_09199.prop2_tendsto_totalFirstMoment`: convergence `m(t) → xTilde` of
  the total population mean as `t → ∞` (`\label{eq:proof_m_1}`–`\label{eq:xtilde}`).
- `Papers.arxiv_2306_09199.tendsto_gibbsPartition_of_tendsto_mean_variance`: Chebyshev /
  Lipschitz concentration `M_α(t) → exp(-α E(xTilde))`.

## Source correspondence

- Equations `\label{eq:variance_integral_form}`–`\label{eq:sol_variance}` (Section 4.1) and
  Proposition 2 auxiliary estimates `\label{eq:proof_m_1}`–`\label{eq:xtilde}`,
  `AFT_arxiv.tex:760–784`, and `\label{eq:M_alpha5}`
  (`AFT_arxiv.tex`, Section 4.2).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2306_09199

/-! ### Variation-of-constants variance bound and improper integral estimates -/

/-- **Equation `(\ref{eq:sol_variance})`**: if `V'(t) ≤ -C_v V(t) + C_v0 γ_m exp(-2 ν_F t)` on
`[0, ∞)` with `C_v ≤ 2 ν_F` and `0 ≤ C_v0 * γ_m`, then
`V(t) ≤ (V(0) + C_v0 γ_m t) exp(-C_v t)` for all `t ≥ 0`. -/
theorem variance_le_linear_exp_of_derivWithin_le {V : ℝ → ℝ} {C_v C_v0 γ_m ν_F : ℝ}
    (hCv_le : C_v ≤ 2 * ν_F) (hcoeff_nn : 0 ≤ C_v0 * γ_m)
    (hdiff : ∀ t : ℝ, 0 ≤ t → DifferentiableWithinAt ℝ V (Ici 0) t)
    (hbound : ∀ t : ℝ, 0 ≤ t →
      derivWithin V (Ici 0) t ≤ -C_v * V t + C_v0 * γ_m * Real.exp (-2 * ν_F * t))
    {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ (V 0 + C_v0 * γ_m * t) * Real.exp (-C_v * t) := by
  let G : ℝ → ℝ := fun s ↦ V s * Real.exp (C_v * s) - (V 0 + C_v0 * γ_m * s)
  have hexp_diff (s : ℝ) : DifferentiableAt ℝ (fun u : ℝ ↦ Real.exp (C_v * u)) s :=
    (Real.differentiable_exp.comp (differentiable_id.const_mul C_v)).differentiableAt
  have hlin_diff (s : ℝ) : DifferentiableAt ℝ (fun u : ℝ ↦ V 0 + C_v0 * γ_m * u) s :=
    (differentiable_id.const_mul (C_v0 * γ_m)).const_add (V 0) |>.differentiableAt
  have hG_anti : AntitoneOn G (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s (hs : 0 ≤ s) ↦
        (((hdiff s hs).mul (hexp_diff s).differentiableWithinAt).sub
          (hlin_diff s).differentiableWithinAt).continuousWithinAt)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Ici] at hs
      have hG_diff : DifferentiableWithinAt ℝ G (Ici 0) s :=
        ((hdiff s hs.le).mul (hexp_diff s).differentiableWithinAt).sub
          (hlin_diff s).differentiableWithinAt
      exact hG_diff.mono interior_subset
    · rw [interior_Ici] at hs
      have hds : HasDerivWithinAt G
          ((derivWithin V (Ici 0) s * Real.exp (C_v * s) + V s * (C_v * Real.exp (C_v * s))) -
            C_v0 * γ_m) (Ici 0) s := by
        have hV := (hdiff s hs.le).hasDerivWithinAt
        have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (C_v * u)) (C_v * Real.exp (C_v * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul C_v).exp
        have hlin : HasDerivAt (fun u : ℝ ↦ V 0 + C_v0 * γ_m * u) (C_v0 * γ_m) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (C_v0 * γ_m)).const_add (V 0)
        exact (hV.mul hexp.hasDerivWithinAt).sub hlin.hasDerivWithinAt
      have hnhds : Ici (0 : ℝ) ∈ 𝓝 s :=
        Filter.mem_of_superset (Ioi_mem_nhds hs) Ioi_subset_Ici_self
      have hds_at : HasDerivAt G
          ((derivWithin V (Ici 0) s * Real.exp (C_v * s) + V s * (C_v * Real.exp (C_v * s))) -
            C_v0 * γ_m) s :=
        hds.hasDerivAt hnhds
      rw [hds_at.deriv]
      have hb := hbound s hs.le
      have hexp_pos : 0 < Real.exp (C_v * s) := Real.exp_pos _
      have hexp_le_one : Real.exp (-2 * ν_F * s) * Real.exp (C_v * s) ≤ 1 := by
        rw [← Real.exp_add]
        refine Real.exp_le_one_iff.mpr ?_
        have hdiff_c : -2 * ν_F + C_v ≤ 0 := by linarith
        have hprod : (-2 * ν_F + C_v) * s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hdiff_c hs.le
        linarith [show -2 * ν_F * s + C_v * s = (-2 * ν_F + C_v) * s by ring]
      have h1 :
          derivWithin V (Ici 0) s * Real.exp (C_v * s) + V s * (C_v * Real.exp (C_v * s)) =
            (derivWithin V (Ici 0) s + C_v * V s) * Real.exp (C_v * s) := by ring
      rw [h1]
      have h2 : derivWithin V (Ici 0) s + C_v * V s ≤ C_v0 * γ_m * Real.exp (-2 * ν_F * s) := by
        linarith
      have h3 : (derivWithin V (Ici 0) s + C_v * V s) * Real.exp (C_v * s) ≤
          (C_v0 * γ_m * Real.exp (-2 * ν_F * s)) * Real.exp (C_v * s) :=
        mul_le_mul_of_nonneg_right h2 hexp_pos.le
      have h4 : (C_v0 * γ_m * Real.exp (-2 * ν_F * s)) * Real.exp (C_v * s) =
          (C_v0 * γ_m) * (Real.exp (-2 * ν_F * s) * Real.exp (C_v * s)) := by ring
      have h5 : (C_v0 * γ_m) * (Real.exp (-2 * ν_F * s) * Real.exp (C_v * s)) ≤
          (C_v0 * γ_m) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le_one hcoeff_nn
      linarith
  have hle := hG_anti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  dsimp only [G] at hle
  rw [mul_zero, Real.exp_zero, mul_one, mul_zero, add_zero, sub_self, sub_nonpos] at hle
  calc
    V t = (V t * Real.exp (C_v * t)) * Real.exp (-C_v * t) := by
          rw [mul_assoc, ← Real.exp_add]
          have : C_v * t + -C_v * t = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
    _ ≤ (V 0 + C_v0 * γ_m * t) * Real.exp (-C_v * t) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- Exact exponential integral bound `∫_0^t exp(-a s) ds ≤ 1 / a` for `a > 0`. -/
theorem integral_exp_decay_le {a t : ℝ} (ha : 0 < a) :
    ∫ s in (0 : ℝ)..t, Real.exp (-a * s) ≤ 1 / a := by
  have hderiv (s : ℝ) (_ : s ∈ uIcc (0 : ℝ) t) :
      HasDerivAt (fun u : ℝ ↦ -(1 / a) * Real.exp (-a * u)) (Real.exp (-a * s)) s := by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u)) (-a * Real.exp (-a * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-a)).exp
    convert h1.const_mul (-(1 / a)) using 1
    field_simp [ha.ne']
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-a * s)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have hpos : 0 ≤ (1 / a) * Real.exp (-a * t) :=
    mul_nonneg (one_div_nonneg.mpr ha.le) (Real.exp_nonneg _)
  linarith

/-- Exact linear-exponential integral bound `∫_0^t s exp(-a s) ds ≤ 1 / a^2` for `a > 0` and
`t ≥ 0`. -/
theorem integral_mul_exp_decay_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, s * Real.exp (-a * s) ≤ 1 / a ^ 2 := by
  let F : ℝ → ℝ := fun u ↦ -((1 + a * u) / a ^ 2) * Real.exp (-a * u)
  have hderiv (s : ℝ) (_ : s ∈ uIcc (0 : ℝ) t) :
      HasDerivAt F (s * Real.exp (-a * s)) s := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -((1 + a * u) / a ^ 2)) (-(1 / a)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 + a * u) a s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul a).const_add 1
      convert (h1.div_const (a ^ 2)).neg using 1
      field_simp [ha.ne']
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u)) (-a * Real.exp (-a * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-a)).exp
    convert hlin.mul hexp using 1
    field_simp [ha.ne']
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ s * Real.exp (-a * s)) volume 0 t :=
    (continuous_id.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp only [mul_zero, add_zero, Real.exp_zero, mul_one]
  have hnum_nn : 0 ≤ (1 + a * t) / a ^ 2 :=
    div_nonneg (by nlinarith) (sq_nonneg a)
  have hterm_nn : 0 ≤ ((1 + a * t) / a ^ 2) * Real.exp (-a * t) :=
    mul_nonneg hnum_nn (Real.exp_nonneg _)
  linarith

/-- Subadditivity of square root: `√(x + y) ≤ √x + √y` for `x, y ≥ 0`. -/
lemma sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hsq : Real.sqrt (x + y) ^ 2 ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg hx hy)]
    have h1 : (Real.sqrt x + Real.sqrt y) ^ 2 =
        Real.sqrt x ^ 2 + 2 * Real.sqrt x * Real.sqrt y + Real.sqrt y ^ 2 := by ring
    rw [h1, Real.sq_sqrt hx, Real.sq_sqrt hy]
    have hprod : 0 ≤ 2 * Real.sqrt x * Real.sqrt y :=
      mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg x)) (Real.sqrt_nonneg y)
    linarith
  nlinarith [Real.sqrt_nonneg (x + y), Real.sqrt_nonneg x, Real.sqrt_nonneg y]

/-- Global peak bound `C* := sup_{s ≥ 0} √(c s) exp(-C_v s / 4) ≤ √(2 c / (C_v exp 1))`
(Equation `(\ref{eq:mu})`). -/
theorem peak_sqrt_mul_exp_le {c C_v s : ℝ} (hc : 0 ≤ c) (hCv : 0 < C_v) (hs : 0 ≤ s) :
    Real.sqrt (c * s) * Real.exp (-C_v * s / 4) ≤ Real.sqrt (2 * c / (C_v * Real.exp 1)) := by
  have hlhs_nn : 0 ≤ Real.sqrt (c * s) * Real.exp (-C_v * s / 4) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  have hrhs_nn : 0 ≤ Real.sqrt (2 * c / (C_v * Real.exp 1)) := Real.sqrt_nonneg _
  suffices hsq : (Real.sqrt (c * s) * Real.exp (-C_v * s / 4)) ^ 2 ≤
      (Real.sqrt (2 * c / (C_v * Real.exp 1))) ^ 2 by
    nlinarith
  have h1 : (Real.sqrt (c * s) * Real.exp (-C_v * s / 4)) ^ 2 =
      (c * s) * Real.exp (-C_v * s / 2) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hc hs), ← Real.exp_nat_mul]
    congr 2; ring
  rw [h1, Real.sq_sqrt
    (div_nonneg (mul_nonneg zero_le_two hc) (mul_nonneg hCv.le (Real.exp_pos 1).le))]
  -- By `u + 1 ≤ exp u` applied to `u = C_v * s / 2 - 1`: `C_v * s / 2 ≤ exp(C_v * s / 2 - 1)`
  have hexp_bound : C_v * s / 2 ≤ Real.exp (C_v * s / 2 - 1) := by
    linarith [Real.add_one_le_exp (C_v * s / 2 - 1)]
  have hexp_split : Real.exp (C_v * s / 2 - 1) = Real.exp (C_v * s / 2) / Real.exp 1 := by
    rw [Real.exp_sub]
  have hs_bound : s ≤ (2 / (C_v * Real.exp 1)) * Real.exp (C_v * s / 2) := by
    rw [hexp_split] at hexp_bound
    have hmul := (le_div_iff₀ (Real.exp_pos 1)).mp hexp_bound
    calc
      s = (C_v * s) / C_v := by field_simp [hCv.ne']
      _ ≤ (2 * Real.exp (C_v * s / 2) / Real.exp 1) / C_v := by
            refine div_le_div_of_nonneg_right ?_ hCv.le
            rw [le_div_iff₀ (Real.exp_pos 1)]
            linarith
      _ = (2 / (C_v * Real.exp 1)) * Real.exp (C_v * s / 2) := by ring
  calc
    (c * s) * Real.exp (-C_v * s / 2)
      ≤ (c * ((2 / (C_v * Real.exp 1)) * Real.exp (C_v * s / 2))) * Real.exp (-C_v * s / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_bound hc) (Real.exp_nonneg _)
    _ = (2 * c / (C_v * Real.exp 1)) * (Real.exp (C_v * s / 2) * Real.exp (-C_v * s / 2)) := by
          ring
    _ = 2 * c / (C_v * Real.exp 1) := by
          rw [← Real.exp_add]
          have : C_v * s / 2 + -C_v * s / 2 = 0 := by ring
          rw [this, Real.exp_zero, mul_one]

/-- Square-root integral bound from the proof of Proposition 2 (`AFT_arxiv.tex:760–784`):
`∫_0^t √((V₀ + c s) exp(-C_v s) + b exp(-2 ν_F s)) ds ≤ 2 √V₀ / C_v + 4 C* / C_v + √b / ν_F`. -/
theorem integral_sqrt_linear_exp_le {V₀ c C_v b ν_F t : ℝ}
    (hV₀ : 0 ≤ V₀) (hc : 0 ≤ c) (hCv : 0 < C_v) (hb : 0 ≤ b) (hν : 0 < ν_F) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t,
        Real.sqrt ((V₀ + c * s) * Real.exp (-C_v * s) + b * Real.exp (-2 * ν_F * s)) ≤
      2 * Real.sqrt V₀ / C_v +
        4 * Real.sqrt (2 * c / (C_v * Real.exp 1)) / C_v +
        Real.sqrt b / ν_F := by
  set CStar := Real.sqrt (2 * c / (C_v * Real.exp 1))
  have hpoint (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      Real.sqrt ((V₀ + c * s) * Real.exp (-C_v * s) + b * Real.exp (-2 * ν_F * s)) ≤
        Real.sqrt V₀ * Real.exp (-(C_v / 2) * s) +
          CStar * Real.exp (-(C_v / 4) * s) +
          Real.sqrt b * Real.exp (-ν_F * s) := by
    have hs0 : 0 ≤ s := hs.1
    have hsplit1 := sqrt_add_le_sqrt_add_sqrt
      (mul_nonneg (add_nonneg hV₀ (mul_nonneg hc hs0)) (Real.exp_nonneg (-C_v * s)))
      (mul_nonneg hb (Real.exp_nonneg (-2 * ν_F * s)))
    have hterm1 :
        Real.sqrt ((V₀ + c * s) * Real.exp (-C_v * s)) ≤
          Real.sqrt V₀ * Real.exp (-(C_v / 2) * s) + CStar * Real.exp (-(C_v / 4) * s) := by
      rw [Real.sqrt_mul (add_nonneg hV₀ (mul_nonneg hc hs0))]
      have hexp_half : Real.sqrt (Real.exp (-C_v * s)) = Real.exp (-(C_v / 2) * s) := by
        rw [← Real.exp_half]
        congr 1; ring
      rw [hexp_half]
      have hsplit2 := sqrt_add_le_sqrt_add_sqrt hV₀ (mul_nonneg hc hs0)
      have hexp_split : Real.exp (-(C_v / 2) * s) =
          Real.exp (-C_v * s / 4) * Real.exp (-(C_v / 4) * s) := by
        rw [← Real.exp_add]
        congr 1; ring
      have hpeak := peak_sqrt_mul_exp_le hc hCv hs0
      calc
        Real.sqrt (V₀ + c * s) * Real.exp (-(C_v / 2) * s)
          ≤ (Real.sqrt V₀ + Real.sqrt (c * s)) * Real.exp (-(C_v / 2) * s) :=
              mul_le_mul_of_nonneg_right hsplit2 (Real.exp_nonneg _)
        _ = Real.sqrt V₀ * Real.exp (-(C_v / 2) * s) +
              (Real.sqrt (c * s) * Real.exp (-C_v * s / 4)) * Real.exp (-(C_v / 4) * s) := by
              rw [add_mul]
              congr 1
              rw [hexp_split, mul_assoc]
        _ ≤ Real.sqrt V₀ * Real.exp (-(C_v / 2) * s) + CStar * Real.exp (-(C_v / 4) * s) :=
              add_le_add_right
                (mul_le_mul_of_nonneg_right hpeak (Real.exp_nonneg (-(C_v / 4) * s))) _
    have hterm2 : Real.sqrt (b * Real.exp (-2 * ν_F * s)) = Real.sqrt b * Real.exp (-ν_F * s) := by
      rw [Real.sqrt_mul hb, ← Real.exp_half]
      congr 2; ring
    linarith
  have hint_lhs :
      IntervalIntegrable
        (fun s : ℝ ↦ Real.sqrt ((V₀ + c * s) * Real.exp (-C_v * s) + b * Real.exp (-2 * ν_F * s)))
        volume 0 t := by
    refine (Real.continuous_sqrt.comp ?_).intervalIntegrable 0 t
    fun_prop
  have hint_e1 :
      IntervalIntegrable (fun s : ℝ ↦ Real.sqrt V₀ * Real.exp (-(C_v / 2) * s)) volume 0 t :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  have hint_e2 :
      IntervalIntegrable (fun s : ℝ ↦ CStar * Real.exp (-(C_v / 4) * s)) volume 0 t :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  have hint_e3 :
      IntervalIntegrable (fun s : ℝ ↦ Real.sqrt b * Real.exp (-ν_F * s)) volume 0 t :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  have hmono :=
    intervalIntegral.integral_mono_on ht hint_lhs ((hint_e1.add hint_e2).add hint_e3) hpoint
  rw [intervalIntegral.integral_add (hint_e1.add hint_e2) hint_e3,
    intervalIntegral.integral_add hint_e1 hint_e2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  have hi1 := integral_exp_decay_le (t := t) (half_pos hCv)
  have hi2 := integral_exp_decay_le (t := t) (by linarith : 0 < C_v / 4)
  have hi3 := integral_exp_decay_le (t := t) hν
  have hb1 : Real.sqrt V₀ * (1 / (C_v / 2)) = 2 * Real.sqrt V₀ / C_v := by field_simp [hCv.ne']
  have hb2 : CStar * (1 / (C_v / 4)) = 4 * CStar / C_v := by field_simp [hCv.ne']
  have hb3 : Real.sqrt b * (1 / ν_F) = Real.sqrt b / ν_F := by ring
  nlinarith [Real.sqrt_nonneg V₀, Real.sqrt_nonneg b, Real.sqrt_nonneg (2 * c / (C_v * Real.exp 1))]

/-! ### Convergence of the global population center of mass `m(t) → xTilde` -/

/-- **Proposition 2 (`\label{prop:2}`, convergence of the global mean)**: under
`IsMeanFieldGCBOSolution`, `ν_L = ν_F > 0`, bounded `E`, and `IsHurwitzMomentParams`, the
derivative `m'(t)` decays exponentially and there exists a unique limit `xTilde ∈ ℝ^d` such that
`totalFirstMoment (f₀ t) (f₁ t) → xTilde` as `t → ∞`. -/
theorem prop2_tendsto_totalFirstMoment {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F σ_F eMin eMax : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_F σ_F f₀ f₁)
    (hν_pos : 0 < ν_F)
    (hE_low : ∀ x, eMin ≤ E x) (hE_high : ∀ x, E x ≤ eMax)
    (hhur : IsHurwitzMomentParams kind d α π_LF π_FL ν_F σ_F eMin eMax) :
    ∃ xTilde : EuclideanSpace ℝ (Fin d),
      Tendsto (fun t : ℝ ↦ totalFirstMoment (f₀ t) (f₁ t)) atTop (𝓝 xTilde) := by
  set ρ₀ := stationaryFollowerFraction π_LF π_FL
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  set bHigh := gibbsUpperFactor α eMin eMax
  have hρ₀_pos : 0 < ρ₀ := stationaryFollowerFraction_pos hsol.π_LF_pos hsol.π_FL_pos
  have hρ₁_pos : 0 < ρ₁ := stationaryLeaderFraction_pos hsol.π_LF_pos hsol.π_FL_pos
  obtain ⟨κ, μ₀, hκ_pos, hμ₀_pos, hdecay, _, _⟩ :=
    corollary1_exponential_decay hsol hE_low hE_high hhur
  set L₀ := κ * totalSubpopVariance ρ₀ ρ₁ (f₀ 0) (f₁ 0) +
    ‖normFirstMoment ρ₀ (f₀ 0) - normFirstMoment ρ₁ (f₁ 0)‖ ^ 2
  have hL₀_nn : 0 ≤ L₀ :=
    add_nonneg
      (mul_nonneg hκ_pos.le
        (totalSubpopVariance_nonneg ρ₀ ρ₁ (hsol.normalized 0 le_rfl).f₀_nonneg
          (hsol.normalized 0 le_rfl).f₁_nonneg))
      (sq_nonneg _)
  set c_fac := max (1 / κ) (ρ₀ * ρ₁)
  have hc_fac_pos : 0 < c_fac := lt_max_of_lt_left (one_div_pos.mpr hκ_pos)
  set C₀ := ν_F * bHigh * Real.sqrt (c_fac * L₀)
  have hC₀_nn : 0 ≤ C₀ :=
    mul_nonneg (mul_nonneg hν_pos.le (gibbsUpperFactor_pos α eMin eMax).le) (Real.sqrt_nonneg _)
  set β := μ₀ / 2
  have hβ_pos : 0 < β := half_pos hμ₀_pos
  let m : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ totalFirstMoment (f₀ t) (f₁ t)
  let m' : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    ν_F • (weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t)) - m t)
  have hm_deriv (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt m (m' t) (Ici 0) t :=
    prop1_hasDerivWithinAt_totalFirstMoment hsol ht
  have hm'_bound (t : ℝ) (ht : 0 ≤ t) : ‖m' t‖ ≤ C₀ * Real.exp (-β * t) := by
    have hnorm_t := hsol.normalized t ht
    have hm1₀_t : Integrable (fun x ↦ ‖x‖ * f₀ t x) volume := by
      simpa only [pow_one] using hsol.integrable_poly_f₀ t ht 1 (by omega)
    have hm1₁_t : Integrable (fun x ↦ ‖x‖ * f₁ t x) volume := by
      simpa only [pow_one] using hsol.integrable_poly_f₁ t ht 1 (by omega)
    have hm2₀_t : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ t x) volume :=
      hsol.integrable_poly_f₀ t ht 2 (by omega)
    have hm2₁_t : Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ t x) volume :=
      hsol.integrable_poly_f₁ t ht 2 (by omega)
    have hm1_g : Integrable (fun y ↦ ‖y‖ * totalDensity (f₀ t) (f₁ t) y) volume := by
      have h1 : (fun y ↦ ‖y‖ * totalDensity (f₀ t) (f₁ t) y) =
          fun y ↦ ‖y‖ * f₀ t y + ‖y‖ * f₁ t y := by
        funext y; rw [totalDensity_def]; ring
      rw [h1]; exact hm1₀_t.add hm1₁_t
    have hm2_g : Integrable (fun y ↦ ‖y‖ ^ 2 * totalDensity (f₀ t) (f₁ t) y) volume := by
      have h1 : (fun y ↦ ‖y‖ ^ 2 * totalDensity (f₀ t) (f₁ t) y) =
          fun y ↦ ‖y‖ ^ 2 * f₀ t y + ‖y‖ ^ 2 * f₁ t y := by
        funext y; rw [totalDensity_def]; ring
      rw [h1]; exact hm2₀_t.add hm2₁_t
    have hL1 := norm_weightedConsensusPoint_sub_le hsol.α_pos.le hsol.measurable_E
      hnorm_t.totalDensity_nonneg hnorm_t.integrable_totalDensity
      hnorm_t.mass_totalDensity_eq_one hE_low hE_high hm1_g (m t)
    -- Cauchy–Schwarz: `(∫ ‖y - m(t)‖ g)^2 ≤ totalPopVariance`
    have hsub_norm1 : Integrable (fun y ↦ ‖y - m t‖ * totalDensity (f₀ t) (f₁ t) y) volume := by
      refine (hm1_g.add (hnorm_t.integrable_totalDensity.const_mul ‖m t‖)).mono'
        (((continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).mul
          hnorm_t.integrable_totalDensity.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (hnorm_t.totalDensity_nonneg y))]
      have htri : ‖y - m t‖ ≤ ‖y‖ + ‖m t‖ := norm_sub_le y (m t)
      have := mul_le_mul_of_nonneg_right htri (hnorm_t.totalDensity_nonneg y)
      linarith [mul_comm ‖m t‖ (totalDensity (f₀ t) (f₁ t) y)]
    have hsub_norm2 := integrable_norm_sub_sq_mul hnorm_t.totalDensity_nonneg
      hnorm_t.integrable_totalDensity hm2_g (m t)
    have hcs_g :
        (∫ y, ‖y - m t‖ * totalDensity (f₀ t) (f₁ t) y ∂volume) ^ 2 ≤
          totalPopVariance (f₀ t) (f₁ t) := by
      have hnonneg : ∀ s : ℝ,
          0 ≤ ∫ y, totalDensity (f₀ t) (f₁ t) y * (s + ‖y - m t‖) ^ 2 ∂volume := fun s ↦
        integral_nonneg fun y ↦ mul_nonneg (hnorm_t.totalDensity_nonneg y) (sq_nonneg _)
      set B := ∫ y, ‖y - m t‖ * totalDensity (f₀ t) (f₁ t) y ∂volume
      have hexp :
          ∫ y, totalDensity (f₀ t) (f₁ t) y * (-B + ‖y - m t‖) ^ 2 ∂volume =
            totalPopVariance (f₀ t) (f₁ t) - B ^ 2 := by
        have h1 : (fun y ↦ totalDensity (f₀ t) (f₁ t) y * (-B + ‖y - m t‖) ^ 2) =
            fun y ↦ (B ^ 2 * totalDensity (f₀ t) (f₁ t) y -
              2 * B * (‖y - m t‖ * totalDensity (f₀ t) (f₁ t) y)) +
              ‖y - m t‖ ^ 2 * totalDensity (f₀ t) (f₁ t) y := by
          funext y; ring
        have hadd1 := integral_add
          (f := fun y ↦ B ^ 2 * totalDensity (f₀ t) (f₁ t) y -
            2 * B * (‖y - m t‖ * totalDensity (f₀ t) (f₁ t) y))
          (g := fun y ↦ ‖y - m t‖ ^ 2 * totalDensity (f₀ t) (f₁ t) y)
          ((hnorm_t.integrable_totalDensity.const_mul (B ^ 2)).sub
            (hsub_norm1.const_mul (2 * B))) hsub_norm2
        have hsub1 := integral_sub
          (f := fun y ↦ B ^ 2 * totalDensity (f₀ t) (f₁ t) y)
          (g := fun y ↦ 2 * B * (‖y - m t‖ * totalDensity (f₀ t) (f₁ t) y))
          (hnorm_t.integrable_totalDensity.const_mul (B ^ 2)) (hsub_norm1.const_mul (2 * B))
        have hmass_g : ∫ y, totalDensity (f₀ t) (f₁ t) y ∂volume = 1 :=
          hnorm_t.mass_totalDensity_eq_one
        rw [h1, hadd1, hsub1, integral_const_mul, integral_const_mul, hmass_g,
          ← totalPopVariance_def]
        dsimp only [B]; ring
      have hq := hnonneg (-B)
      rw [hexp] at hq
      linarith
    have hpop_le : totalPopVariance (f₀ t) (f₁ t) ≤ c_fac * (L₀ * Real.exp (-μ₀ * t)) := by
      rw [totalPopVariance_eq_totalSubpopVariance_add hnorm_t hm1₀_t hm1₁_t hm2₀_t hm2₁_t]
      set V_t := totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t)
      set W_t := ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2
      have hV_nn : 0 ≤ V_t :=
        totalSubpopVariance_nonneg ρ₀ ρ₁ hnorm_t.f₀_nonneg hnorm_t.f₁_nonneg
      have hW_nn : 0 ≤ W_t := sq_nonneg _
      have hL_le := hdecay t ht
      have hc1 : 1 ≤ c_fac * κ := by
        have := (div_le_iff₀ hκ_pos).mp (le_max_left (1 / κ) (ρ₀ * ρ₁))
        linarith
      have hc2 : ρ₀ * ρ₁ ≤ c_fac := le_max_right (1 / κ) (ρ₀ * ρ₁)
      have hstep1 : V_t ≤ c_fac * (κ * V_t) := by nlinarith
      have hstep2 : ρ₀ * ρ₁ * W_t ≤ c_fac * W_t := mul_le_mul_of_nonneg_right hc2 hW_nn
      calc
        V_t + ρ₀ * ρ₁ * W_t ≤ c_fac * (κ * V_t + W_t) := by linarith
        _ ≤ c_fac * (L₀ * Real.exp (-μ₀ * t)) :=
              mul_le_mul_of_nonneg_left hL_le hc_fac_pos.le
    have hint_sqrt :
        ∫ y, ‖y - m t‖ * totalDensity (f₀ t) (f₁ t) y ∂volume ≤
          Real.sqrt (c_fac * L₀) * Real.exp (-β * t) := by
      have hint_nn : 0 ≤ ∫ y, ‖y - m t‖ * totalDensity (f₀ t) (f₁ t) y ∂volume :=
        integral_nonneg fun y ↦ mul_nonneg (norm_nonneg _) (hnorm_t.totalDensity_nonneg y)
      have hrhs_nn : 0 ≤ Real.sqrt (c_fac * L₀) * Real.exp (-β * t) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
      suffices hsq :
          (∫ y, ‖y - m t‖ * totalDensity (f₀ t) (f₁ t) y ∂volume) ^ 2 ≤
            (Real.sqrt (c_fac * L₀) * Real.exp (-β * t)) ^ 2 by
        nlinarith
      calc
        (∫ y, ‖y - m t‖ * totalDensity (f₀ t) (f₁ t) y ∂volume) ^ 2
          ≤ totalPopVariance (f₀ t) (f₁ t) := hcs_g
        _ ≤ c_fac * (L₀ * Real.exp (-μ₀ * t)) := hpop_le
        _ = (Real.sqrt (c_fac * L₀) * Real.exp (-β * t)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (mul_nonneg hc_fac_pos.le hL₀_nn), ← Real.exp_nat_mul]
              have hexp_eq : (2 : ℕ) * (-β * t) = -μ₀ * t := by dsimp only [β]; ring
              rw [hexp_eq]
              ring
    dsimp only [m', C₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν_pos]
    calc
      ν_F * ‖weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t)) - m t‖
        ≤ ν_F * (bHigh * ∫ y, ‖y - m t‖ * totalDensity (f₀ t) (f₁ t) y ∂volume) :=
            mul_le_mul_of_nonneg_left hL1 hν_pos.le
      _ ≤ ν_F * (bHigh * (Real.sqrt (c_fac * L₀) * Real.exp (-β * t))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hint_sqrt (gibbsUpperFactor_pos α eMin eMax).le)
              hν_pos.le
      _ = ν_F * bHigh * Real.sqrt (c_fac * L₀) * Real.exp (-β * t) := by ring
  -- Establish Cauchy property of `m(t)` as `t → ∞` via geometric subdivision + MVT
  have hdiff_bound {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
      ‖m t₂ - m t₁‖ ≤ (2 * C₀ / β) * Real.exp (-β * t₁) := by
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (β * (t₂ - t₁))
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      rw [hN0] at hN_gt
      simp only [Nat.cast_zero] at hN_gt
      nlinarith
    have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    set h : ℝ := (t₂ - t₁) / N
    have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr ht₁₂) hN_real_pos.le
    have hβh_le : β * h ≤ 1 := by
      have h1 : β * (t₂ - t₁) ≤ (N : ℝ) := hN_gt.le
      calc
        β * h = (β * (t₂ - t₁)) / N := by dsimp only [h]; ring
        _ ≤ (N : ℝ) / N := div_le_div_of_nonneg_right h1 hN_real_pos.le
        _ = 1 := div_self hN_real_pos.ne'
    let pt : ℕ → ℝ := fun k ↦ t₁ + (k : ℝ) * h
    have hpt0 : pt 0 = t₁ := by simp [pt]
    have hptN : pt N = t₂ := by
      dsimp only [pt, h]
      field_simp [hN_real_pos.ne']
      ring
    have hseg (k : ℕ) :
        ‖m (pt (k + 1)) - m (pt k)‖ ≤ C₀ * Real.exp (-β * pt k) * h := by
      have hle_k : pt k ≤ pt (k + 1) := by
        dsimp only [pt]; push_cast; nlinarith
      have htk_nn : 0 ≤ pt k := by
        dsimp only [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := m) (f' := m') (C := C₀ * Real.exp (-β * pt k))
        (fun s (hs : s ∈ Icc (pt k) (pt (k + 1))) ↦
          (hm_deriv s (htk_nn.trans hs.1)).mono fun _ hu ↦ htk_nn.trans hu.1)
        (fun s (hs : s ∈ Icc (pt k) (pt (k + 1))) ↦ by
          calc
            ‖m' s‖ ≤ C₀ * Real.exp (-β * s) := hm'_bound s (htk_nn.trans hs.1)
            _ ≤ C₀ * Real.exp (-β * pt k) :=
                  mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr (by nlinarith [hs.1])) hC₀_nn)
        (convex_Icc (pt k) (pt (k + 1)))
        (left_mem_Icc.mpr hle_k) (right_mem_Icc.mpr hle_k)
      have hdiff_pt : pt (k + 1) - pt k = h := by
        dsimp only [pt]; push_cast; ring
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_k), hdiff_pt] at hmv
      exact hmv
    set r : ℝ := Real.exp (-β * h)
    have hr_nn : 0 ≤ r := Real.exp_nonneg _
    have hr_geom : (1 - r) * (∑ k ∈ Finset.range N, r ^ k) ≤ 1 := by
      have hmul := geom_sum_mul r N
      have hrN_nn : 0 ≤ r ^ N := pow_nonneg hr_nn N
      nlinarith
    have h1_sub_r : β * h / 2 ≤ 1 - r := by
      set u := β * h
      have hu_nn : 0 ≤ u := mul_nonneg hβ_pos.le hh_nn
      have hexp_u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hprod : 1 ≤ (1 + u) * (1 - u / 2) := by nlinarith
      have hinv : Real.exp (-u) ≤ 1 - u / 2 := by
        rw [Real.exp_neg]
        refine inv_le_of_inv_le₀ (by linarith) ?_
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      dsimp only [r, u] at *
      have hneg : -(β * h) = -β * h := by ring
      rw [← hneg]
      linarith
    have hsum_r : h * (∑ k ∈ Finset.range N, r ^ k) ≤ 2 / β := by
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, r ^ k :=
        Finset.sum_nonneg fun k _ ↦ pow_nonneg hr_nn k
      have h1 : (β * h / 2) * (∑ k ∈ Finset.range N, r ^ k) ≤
          (1 - r) * (∑ k ∈ Finset.range N, r ^ k) :=
        mul_le_mul_of_nonneg_right h1_sub_r hsum_nn
      have h2 : β * (h * (∑ k ∈ Finset.range N, r ^ k)) ≤ 2 := by linarith
      exact (le_div_iff₀ hβ_pos).mpr (by linarith [mul_comm (h * ∑ k ∈ Finset.range N, r ^ k) β])
    have htel : m t₂ - m t₁ = ∑ k ∈ Finset.range N, (m (pt (k + 1)) - m (pt k)) := by
      rw [← hpt0, ← hptN, Finset.sum_range_sub (fun k ↦ m (pt k)) N]
    calc
      ‖m t₂ - m t₁‖ = ‖∑ k ∈ Finset.range N, (m (pt (k + 1)) - m (pt k))‖ := by rw [htel]
      _ ≤ ∑ k ∈ Finset.range N, ‖m (pt (k + 1)) - m (pt k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, C₀ * Real.exp (-β * pt k) * h :=
            Finset.sum_le_sum fun k _ ↦ hseg k
      _ = C₀ * Real.exp (-β * t₁) * (h * ∑ k ∈ Finset.range N, r ^ k) := by
            have hterm (k : ℕ) :
                C₀ * Real.exp (-β * pt k) * h =
                  (C₀ * Real.exp (-β * t₁) * h) * r ^ k := by
              dsimp only [pt, r]
              rw [← Real.exp_nat_mul]
              have hexp_sum : -β * (t₁ + (k : ℝ) * h) = -β * t₁ + (k : ℕ) * (-β * h) := by
                ring
              rw [hexp_sum, Real.exp_add]
              ring
            simp_rw [hterm, ← Finset.mul_sum]
            ring
      _ ≤ C₀ * Real.exp (-β * t₁) * (2 / β) :=
            mul_le_mul_of_nonneg_left hsum_r
              (mul_nonneg hC₀_nn (Real.exp_nonneg _))
      _ = (2 * C₀ / β) * Real.exp (-β * t₁) := by ring
  have hcauchy : Cauchy (Filter.map m atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    have hexp_tendsto : Tendsto (fun t : ℝ ↦ (2 * C₀ / β) * Real.exp (-β * t)) atTop (𝓝 0) := by
      have h1 := Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hβ_pos)
      have hlin : Tendsto (fun t : ℝ ↦ -β * t) atTop atBot :=
        h1.congr fun t ↦ by dsimp [Function.comp_def]; ring
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (2 * C₀ / β)
    have hev : ∀ᶠ t : ℝ in atTop, (2 * C₀ / β) * Real.exp (-β * t) < ε / 2 :=
      hexp_tendsto.eventually (gt_mem_nhds (half_pos hε))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨T₀, hT₀⟩ := hev
    set T := max T₀ 0
    refine ⟨m '' Ici T,
      Filter.mem_map.mpr (Filter.mem_of_superset (Ici_mem_atTop T) fun x hx ↦ ⟨x, hx, rfl⟩), ?_⟩
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    have ht₁_0 : 0 ≤ t₁ := (le_max_right T₀ 0).trans ht₁
    have ht₂_0 : 0 ≤ t₂ := (le_max_right T₀ 0).trans ht₂
    have ht₁_T₀ : T₀ ≤ t₁ := (le_max_left T₀ 0).trans ht₁
    have ht₂_T₀ : T₀ ≤ t₂ := (le_max_left T₀ 0).trans ht₂
    rcases le_total t₁ t₂ with h12 | h21
    · rw [dist_eq_norm, norm_sub_rev]
      calc
        ‖m t₂ - m t₁‖ ≤ (2 * C₀ / β) * Real.exp (-β * t₁) := hdiff_bound ht₁_0 h12
        _ < ε / 2 := hT₀ t₁ ht₁_T₀
        _ < ε := half_lt_self hε
    · rw [dist_eq_norm]
      calc
        ‖m t₁ - m t₂‖ ≤ (2 * C₀ / β) * Real.exp (-β * t₂) := hdiff_bound ht₂_0 h21
        _ < ε / 2 := hT₀ t₂ ht₂_T₀
        _ < ε := half_lt_self hε
  obtain ⟨xTilde, hxTilde⟩ := CompleteSpace.complete hcauchy
  exact ⟨xTilde, hxTilde⟩

/-! ### Chebyshev concentration and Proposition 2 energy upper bound -/

/-- **Equation `(\ref{eq:M_alpha5})` (Chebyshev / Lipschitz concentration)**: if a normalized
two-species density trajectory `(f₀(t), f₁(t))` with species fractions `(ρ₀, ρ₁)` concentrates
around `xTilde` (`m(t) → xTilde`, `V(t) → 0`, `‖M₀(t) - M₁(t)‖^2 → 0`) and `E` is `c₁`-Lipschitz
and bounded below by `eMin`, then `M_α(t) = gibbsPartition E α (g(·, t)) → exp(-α E(xTilde))`
as `t → ∞`. -/
theorem tendsto_gibbsPartition_of_tendsto_mean_variance {d : ℕ}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α c₁ eMin ρ₀ ρ₁ : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {xTilde : EuclideanSpace ℝ (Fin d)}
    (hα : 0 ≤ α) (hc₁ : 0 ≤ c₁)
    (hE_low : ∀ x, eMin ≤ E x)
    (hE_lip : ∀ x y, |E x - E y| ≤ c₁ * ‖x - y‖)
    (hnorm : ∀ t : ℝ, 0 ≤ t → IsNormalizedTwoSpecies (f₀ t) (f₁ t) ρ₀ ρ₁)
    (hm1 : ∀ t : ℝ, 0 ≤ t →
      Integrable (fun x ↦ ‖x‖ * f₀ t x) volume ∧ Integrable (fun x ↦ ‖x‖ * f₁ t x) volume)
    (hm2 : ∀ t : ℝ, 0 ≤ t →
      Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ t x) volume ∧ Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ t x) volume)
    (hm_lim : Tendsto (fun t : ℝ ↦ totalFirstMoment (f₀ t) (f₁ t)) atTop (𝓝 xTilde))
    (hV_lim : Tendsto (fun t : ℝ ↦ totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t)) atTop (𝓝 0))
    (hW_lim : Tendsto (fun t : ℝ ↦
      ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ gibbsPartition E α (totalDensity (f₀ t) (f₁ t)))
      atTop (𝓝 (Real.exp (-α * E xTilde))) := by
  have hE_meas : Measurable E := by
    refine Continuous.measurable ?_
    rw [Metric.continuous_iff]
    intro x ε hε
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
    · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
      have h0 : |E y - E x| ≤ 0 := by simpa using hE_lip y x
      rw [Real.dist_eq]
      linarith
    · refine ⟨ε / c₁, div_pos hε hc₁_pos, fun y hy ↦ ?_⟩
      rw [Real.dist_eq]
      calc
        |E y - E x| ≤ c₁ * ‖y - x‖ := hE_lip y x
        _ < c₁ * (ε / c₁) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hy) hc₁_pos
        _ = ε := mul_div_cancel₀ ε hc₁_pos.ne'
  set C_lip := α * c₁ * Real.exp (-α * eMin)
  have hC_nn : 0 ≤ C_lip :=
    mul_nonneg (mul_nonneg hα hc₁) (Real.exp_nonneg _)
  have hbound : ∀ᶠ t : ℝ in atTop,
      |gibbsPartition E α (totalDensity (f₀ t) (f₁ t)) - Real.exp (-α * E xTilde)| ≤
        C_lip * Real.sqrt
          (totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) +
            ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2 +
            ‖totalFirstMoment (f₀ t) (f₁ t) - xTilde‖ ^ 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hnorm_t := hnorm t ht
    obtain ⟨hm1₀_t, hm1₁_t⟩ := hm1 t ht
    obtain ⟨hm2₀_t, hm2₁_t⟩ := hm2 t ht
    set g := totalDensity (f₀ t) (f₁ t)
    have hm1_g : Integrable (fun y ↦ ‖y‖ * g y) volume := by
      have h1 : (fun y ↦ ‖y‖ * g y) = fun y ↦ ‖y‖ * f₀ t y + ‖y‖ * f₁ t y := by
        funext y; dsimp only [g]; rw [totalDensity_def]; ring
      rw [h1]; exact hm1₀_t.add hm1₁_t
    have hm2_g : Integrable (fun y ↦ ‖y‖ ^ 2 * g y) volume := by
      have h1 : (fun y ↦ ‖y‖ ^ 2 * g y) = fun y ↦ ‖y‖ ^ 2 * f₀ t y + ‖y‖ ^ 2 * f₁ t y := by
        funext y; dsimp only [g]; rw [totalDensity_def]; ring
      rw [h1]; exact hm2₀_t.add hm2₁_t
    have hw_int := integrable_gibbsWeight hα hE_meas hnorm_t.totalDensity_nonneg
      hnorm_t.integrable_totalDensity hE_low
    have hconst_int : Integrable (fun x ↦ Real.exp (-α * E xTilde) * g x) volume :=
      hnorm_t.integrable_totalDensity.const_mul _
    have hg_mass : ∫ x, g x ∂volume = 1 := hnorm_t.mass_totalDensity_eq_one
    have hdiff_eq :
        gibbsPartition E α g - Real.exp (-α * E xTilde) =
          ∫ x, (Real.exp (-α * E x) - Real.exp (-α * E xTilde)) * g x ∂volume := by
      have h1 : Real.exp (-α * E xTilde) = ∫ x, Real.exp (-α * E xTilde) * g x ∂volume := by
        rw [integral_const_mul, hg_mass, mul_one]
      have h2 :
          (fun x ↦ (Real.exp (-α * E x) - Real.exp (-α * E xTilde)) * g x) =
            fun x ↦ Real.exp (-α * E x) * g x - Real.exp (-α * E xTilde) * g x := by
        funext x; ring
      have hsub_int := integral_sub
        (f := fun x ↦ Real.exp (-α * E x) * g x)
        (g := fun x ↦ Real.exp (-α * E xTilde) * g x)
        hw_int hconst_int
      rw [gibbsPartition_def]
      nth_rw 1 [h1]
      rw [← hsub_int, ← h2]
    have hsub_norm1 : Integrable (fun y ↦ ‖y - xTilde‖ * g y) volume := by
      refine (hm1_g.add (hnorm_t.integrable_totalDensity.const_mul ‖xTilde‖)).mono'
        (((continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).mul
          hnorm_t.integrable_totalDensity.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (hnorm_t.totalDensity_nonneg y))]
      have htri : ‖y - xTilde‖ ≤ ‖y‖ + ‖xTilde‖ := norm_sub_le y xTilde
      have := mul_le_mul_of_nonneg_right htri (hnorm_t.totalDensity_nonneg y)
      linarith [mul_comm ‖xTilde‖ (g y)]
    have hsub_norm2 := integrable_norm_sub_sq_mul hnorm_t.totalDensity_nonneg
      hnorm_t.integrable_totalDensity hm2_g xTilde
    have hexp_lip (x : EuclideanSpace ℝ (Fin d)) :
        |Real.exp (-α * E x) - Real.exp (-α * E xTilde)| ≤ C_lip * ‖x - xTilde‖ := by
      have hmin_le : eMin ≤ min (E x) (E xTilde) := le_min (hE_low x) (hE_low xTilde)
      have hmax_neg : -α * min (E x) (E xTilde) ≤ -α * eMin :=
        mul_le_mul_of_nonpos_left hmin_le (neg_nonpos.mpr hα)
      have hdiff_le : |-α * E x - (-α * E xTilde)| ≤ α * c₁ * ‖x - xTilde‖ := by
        have h1 : -α * E x - (-α * E xTilde) = -(α * (E x - E xTilde)) := by ring
        rw [h1, abs_neg, abs_mul, abs_of_nonneg hα]
        calc
          α * |E x - E xTilde| ≤ α * (c₁ * ‖x - xTilde‖) :=
            mul_le_mul_of_nonneg_left (hE_lip x xTilde) hα
          _ = α * c₁ * ‖x - xTilde‖ := by ring
      set u := -α * E x
      set v := -α * E xTilde
      have huv_max : max u v ≤ -α * eMin := by
        rcases le_total u v with h | h
        · rw [max_eq_right h]
          have : v ≤ -α * min (E x) (E xTilde) :=
            mul_le_mul_of_nonpos_left (min_le_right _ _) (neg_nonpos.mpr hα)
          linarith
        · rw [max_eq_left h]
          have : u ≤ -α * min (E x) (E xTilde) :=
            mul_le_mul_of_nonpos_left (min_le_left _ _) (neg_nonpos.mpr hα)
          linarith
      have hmv_exp : |Real.exp u - Real.exp v| ≤ Real.exp (-α * eMin) * |u - v| := by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Real.exp) (f' := Real.exp) (C := Real.exp (-α * eMin))
          (fun z _ ↦ (Real.hasDerivAt_exp z).hasDerivWithinAt)
          (fun z hz ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
            exact Real.exp_le_exp.mpr (hz.2.trans huv_max))
          (convex_Icc (min u v) (max u v))
          (left_mem_Icc.mpr min_le_max) (right_mem_Icc.mpr min_le_max)
        rcases le_total u v with h | h
        · rw [min_eq_left h, max_eq_right h, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
          rw [abs_sub_comm u v, abs_sub_comm (Real.exp u) (Real.exp v)]
          exact hmv
        · rw [min_eq_right h, max_eq_left h, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
          exact hmv
      calc
        |Real.exp (-α * E x) - Real.exp (-α * E xTilde)|
          ≤ Real.exp (-α * eMin) * |u - v| := hmv_exp
        _ ≤ Real.exp (-α * eMin) * (α * c₁ * ‖x - xTilde‖) :=
              mul_le_mul_of_nonneg_left hdiff_le (Real.exp_nonneg _)
        _ = C_lip * ‖x - xTilde‖ := by dsimp only [C_lip]; ring
    have hint_abs :
        |gibbsPartition E α g - Real.exp (-α * E xTilde)| ≤
          C_lip * ∫ x, ‖x - xTilde‖ * g x ∂volume := by
      rw [hdiff_eq]
      calc
        |∫ x, (Real.exp (-α * E x) - Real.exp (-α * E xTilde)) * g x ∂volume|
          ≤ ∫ x, |(Real.exp (-α * E x) - Real.exp (-α * E xTilde)) * g x| ∂volume :=
              abs_integral_le_integral_abs
        _ ≤ ∫ x, C_lip * (‖x - xTilde‖ * g x) ∂volume := by
              have hrew_abs :
                  (fun x ↦ |(Real.exp (-α * E x) - Real.exp (-α * E xTilde)) * g x|) =
                    fun x ↦ |(Real.exp (-α * E x) * g x) - (Real.exp (-α * E xTilde) * g x)| := by
                funext x; ring_nf
              rw [hrew_abs]
              refine integral_mono ((hw_int.sub hconst_int).abs) (hsub_norm1.const_mul C_lip)
                fun x ↦ ?_
              have hsub_x :
                  |(Real.exp (-α * E x) * g x) - (Real.exp (-α * E xTilde) * g x)| =
                    |Real.exp (-α * E x) - Real.exp (-α * E xTilde)| * g x := by
                rw [← sub_mul, abs_mul, abs_of_nonneg (hnorm_t.totalDensity_nonneg x)]
              rw [hsub_x]
              calc
                |Real.exp (-α * E x) - Real.exp (-α * E xTilde)| * g x
                  ≤ (C_lip * ‖x - xTilde‖) * g x :=
                      mul_le_mul_of_nonneg_right (hexp_lip x) (hnorm_t.totalDensity_nonneg x)
                _ = C_lip * (‖x - xTilde‖ * g x) := by ring
        _ = C_lip * ∫ x, ‖x - xTilde‖ * g x ∂volume := integral_const_mul _ _
    have hcs_xTilde :
        (∫ x, ‖x - xTilde‖ * g x ∂volume) ^ 2 ≤
          ∫ x, ‖x - xTilde‖ ^ 2 * g x ∂volume := by
      have hnonneg : ∀ s : ℝ, 0 ≤ ∫ x, g x * (s + ‖x - xTilde‖) ^ 2 ∂volume := fun s ↦
        integral_nonneg fun x ↦ mul_nonneg (hnorm_t.totalDensity_nonneg x) (sq_nonneg _)
      set B := ∫ x, ‖x - xTilde‖ * g x ∂volume
      have hexp :
          ∫ x, g x * (-B + ‖x - xTilde‖) ^ 2 ∂volume =
            (∫ x, ‖x - xTilde‖ ^ 2 * g x ∂volume) - B ^ 2 := by
        have h1 : (fun x ↦ g x * (-B + ‖x - xTilde‖) ^ 2) =
            fun x ↦ (B ^ 2 * g x - 2 * B * (‖x - xTilde‖ * g x)) + ‖x - xTilde‖ ^ 2 * g x := by
          funext x; ring
        have hadd1 := integral_add
          (f := fun x ↦ B ^ 2 * g x - 2 * B * (‖x - xTilde‖ * g x))
          (g := fun x ↦ ‖x - xTilde‖ ^ 2 * g x)
          ((hnorm_t.integrable_totalDensity.const_mul (B ^ 2)).sub
            (hsub_norm1.const_mul (2 * B))) hsub_norm2
        have hsub1 := integral_sub
          (f := fun x ↦ B ^ 2 * g x)
          (g := fun x ↦ 2 * B * (‖x - xTilde‖ * g x))
          (hnorm_t.integrable_totalDensity.const_mul (B ^ 2)) (hsub_norm1.const_mul (2 * B))
        rw [h1, hadd1, hsub1, integral_const_mul, integral_const_mul, hg_mass]
        dsimp only [B]; ring
      have hq := hnonneg (-B)
      rw [hexp] at hq
      linarith
    have hsec_eq :
        ∫ x, ‖x - xTilde‖ ^ 2 * g x ∂volume =
          totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) +
            ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2 +
            ‖totalFirstMoment (f₀ t) (f₁ t) - xTilde‖ ^ 2 := by
      have h1 := integral_norm_sub_sq_totalDensity hnorm_t hm1₀_t hm1₁_t hm2₀_t hm2₁_t xTilde
      have h2 := totalPopVariance_eq_totalSubpopVariance_add hnorm_t hm1₀_t hm1₁_t hm2₀_t hm2₁_t
      dsimp only [g]
      linarith
    have hint_sqrt_bound :
        ∫ x, ‖x - xTilde‖ * g x ∂volume ≤
          Real.sqrt
            (totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) +
              ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2 +
              ‖totalFirstMoment (f₀ t) (f₁ t) - xTilde‖ ^ 2) := by
      have hint_nn : 0 ≤ ∫ x, ‖x - xTilde‖ * g x ∂volume :=
        integral_nonneg fun x ↦ mul_nonneg (norm_nonneg _) (hnorm_t.totalDensity_nonneg x)
      have hsum_nn : 0 ≤ ∫ x, ‖x - xTilde‖ ^ 2 * g x ∂volume :=
        integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hnorm_t.totalDensity_nonneg x)
      rw [← hsec_eq]
      suffices hsq : (∫ x, ‖x - xTilde‖ * g x ∂volume) ^ 2 ≤
          (Real.sqrt (∫ x, ‖x - xTilde‖ ^ 2 * g x ∂volume)) ^ 2 by
        nlinarith [Real.sqrt_nonneg (∫ x, ‖x - xTilde‖ ^ 2 * g x ∂volume)]
      rw [Real.sq_sqrt hsum_nn]
      exact hcs_xTilde
    exact hint_abs.trans (mul_le_mul_of_nonneg_left hint_sqrt_bound hC_nn)
  have hsum_tendsto :
      Tendsto (fun t : ℝ ↦
        totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) +
          ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2 +
          ‖totalFirstMoment (f₀ t) (f₁ t) - xTilde‖ ^ 2) atTop (𝓝 0) := by
    have hnorm_tendsto :
        Tendsto (fun t : ℝ ↦ ‖totalFirstMoment (f₀ t) (f₁ t) - xTilde‖ ^ 2) atTop (𝓝 0) := by
      have h1 := (hm_lim.sub (tendsto_const_nhds (x := xTilde))).norm.pow 2
      simpa using h1
    have h2 := hW_lim.const_mul (ρ₀ * ρ₁)
    simpa using (hV_lim.add h2).add hnorm_tendsto
  have hrhs_tendsto :
      Tendsto (fun t : ℝ ↦ C_lip * Real.sqrt
        (totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) +
          ρ₀ * ρ₁ * ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2 +
          ‖totalFirstMoment (f₀ t) (f₁ t) - xTilde‖ ^ 2)) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hsum_tendsto
    simpa using h1.const_mul C_lip
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tendsto
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hbound] with t ht
  simpa [Real.norm_eq_abs] using ht

end Papers.arxiv_2306_09199
