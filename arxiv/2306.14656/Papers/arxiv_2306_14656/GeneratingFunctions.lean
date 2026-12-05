module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Bašić, Lejla Smajlović, Zenan Šabanac,
   "Discrete Bessel functions and discrete wave equation", arXiv:2306.14656v1,
   https://arxiv.org/abs/2306.14656v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14656.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Papers.arxiv_2306_14656.DoubleBinomial
import Papers.arxiv_2306_14656.IntegralRepr
import Papers.arxiv_2306_14656.Properties
import TauCeti.Analysis.Complex.Sqrt

/-!
# Generating Functions of Forward and Backward Discrete Bessel Functions

Formalization of the generating function identities in Section 4.3 of *Discrete Bessel functions
and discrete wave equation* (`arXiv:2306.14656` by Amar Bašić, Lejla Smajlović, and Zenan Šabanac)
on their exact maximal disks of convergence and principal-branch domains:

1. **Forward discrete Bessel generating functions**:
   - `hasSum_discreteI_genFunc`: $g_n^c(w) = \sum_{t=0}^\infty I_n^c(t) w^t$ on the exact disk
     $\|w\| < 1 / \max(\|1 - c\|, \|1 + c\|)$.
   - `hasSum_discreteJ_genFunc_unexpanded` & `hasSum_discreteJ_genFunc_unexpanded_of_im_zero`:
     $f_n^c(w) = \sum_{t=0}^\infty J_n^c(t) w^t$ on the exact disk
     $\|w\| < 1 / \max(\|1 - ic\|, \|1 + ic\|)$ (which equals $\|w\| < 1 / \sqrt{1 + \|c\|^2}$
     for real $c \neq 0$).
   - `hasSum_discreteJ_genFunc` & `hasSum_discreteJ_genFunc_of_im_lt_re`: split-root form
     `\eqref{genfunc}` on the principal-branch half-plane
     $0 < \mathrm{Re}(\sqrt{(w - 1)^2 + c^2 w^2} / (cw))$ (including
     $|w.\mathrm{im}| < (cw).\mathrm{re}$).
2. **Backward discrete Bessel generating functions**:
   - `hasSum_backDiscreteJ_genFunc_succ`, `hasSum_backDiscreteJ_genFunc_of_one_le`,
     `hasSum_backDiscreteJ_genFunc_of_im_zero`, `hasSum_backDiscreteJ_zero_genFunc`:
     $\overline{f}_n^c(w)$ on the exact disk $\|w\| < \min(\|1 - ic\|, \|1 + ic\|)$ for
     $|c.\mathrm{im}| < 1$ (which equals $\|w\| < \sqrt{1 + \|c\|^2}$ for real $c \neq 0$, with the
     $t = 0$ constant term $+1$ at $n = 0$).
   - `hasSum_backDiscreteI_genFunc_succ`, `hasSum_backDiscreteI_genFunc_of_one_le`,
     `hasSum_backDiscreteI_zero_genFunc`: $\overline{g}_n^c(w)$ on the exact disk
     $\|w\| < \min(\|1 - c\|, \|1 + c\|)$ for $|c.\mathrm{re}| < 1$.
   - `hasSum_backDiscreteI_genFunc`, `hasSum_backDiscreteI_genFunc_of_im_zero`,
     `hasSum_backDiscreteJ_genFunc`, and `hasSum_backDiscreteJ_genFunc_of_im_lt_re` for the
     split-root formulas of $\overline{g}_n^c(w)$ and $\overline{f}_n^c(w)$.

## Main declarations

* `Papers.arxiv_2306_14656.hasSum_discreteI_genFunc`
* `Papers.arxiv_2306_14656.hasSum_discreteJ_genFunc_unexpanded`,
  `Papers.arxiv_2306_14656.hasSum_discreteJ_genFunc_unexpanded_of_im_zero`,
  `Papers.arxiv_2306_14656.hasSum_discreteJ_genFunc`,
  `Papers.arxiv_2306_14656.hasSum_discreteJ_genFunc_of_im_lt_re`
* `Papers.arxiv_2306_14656.hasSum_backDiscreteI_genFunc_succ`,
  `Papers.arxiv_2306_14656.hasSum_backDiscreteI_genFunc_of_one_le`,
  `Papers.arxiv_2306_14656.hasSum_backDiscreteI_genFunc`,
  `Papers.arxiv_2306_14656.hasSum_backDiscreteI_genFunc_of_im_zero`,
  `Papers.arxiv_2306_14656.hasSum_backDiscreteI_zero_genFunc`
* `Papers.arxiv_2306_14656.hasSum_backDiscreteJ_genFunc_succ`,
  `Papers.arxiv_2306_14656.hasSum_backDiscreteJ_genFunc_of_one_le`,
  `Papers.arxiv_2306_14656.hasSum_backDiscreteJ_genFunc_of_im_zero`,
  `Papers.arxiv_2306_14656.hasSum_backDiscreteJ_genFunc`,
  `Papers.arxiv_2306_14656.hasSum_backDiscreteJ_genFunc_of_im_lt_re`,
  `Papers.arxiv_2306_14656.hasSum_backDiscreteJ_zero_genFunc`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_14656

open Complex Filter Finset Polynomial Topology
open scoped Nat

/-! ### 1. Forward Discrete Bessel Generating Functions -/

section ForwardGeneratingFunctions

private lemma hasSum_discreteI_genFunc_small (n : ℕ) {c w : ℂ} (hc : c ≠ 0)
    (hw : ‖w‖ < 1 / (1 + ‖c‖)) :
    HasSum (fun t : ℕ ↦ discreteI n c t * w ^ t)
      ((1 / Complex.sqrt ((1 - w) ^ 2 - c ^ 2 * w ^ 2)) *
        ((1 - w - Complex.sqrt ((1 - w) ^ 2 - c ^ 2 * w ^ 2)) / (c * w)) ^ n) := by
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : (fun t : ℕ ↦ discreteI n c t * (0 : ℂ) ^ t) =
        Pi.single 0 (if n = 0 then (1 : ℂ) else 0) := by
      ext t
      rcases t with _ | t
      · simp only [Nat.cast_zero]
        rcases n with _ | n
        · rw [discreteI_of_nonneg _ _ (le_refl 0)]; simp [ordinaryHypergeometric_zero_left]
        · rw [discreteI_of_nonneg _ _ (le_refl 0)]; simp
      · simp
    rw [h0]
    have hs := hasSum_single (0 : ℕ) (f := Pi.single 0 (if n = 0 then (1 : ℂ) else 0))
      (fun b hb ↦ Pi.single_eq_of_ne hb _)
    rw [Pi.single_eq_same] at hs
    convert hs using 1; rcases n with _ | n <;> simp
  · have h1c_pos : 0 < 1 + ‖c‖ := by linarith [norm_nonneg c]
    have hwc_lt : ‖w‖ * (1 + ‖c‖) < 1 := (lt_div_iff₀ h1c_pos).mp hw
    have hcw_bound : ‖c * w‖ < 1 - ‖w‖ := by rw [norm_mul]; linarith
    have hcw_ne : c * w ≠ 0 := mul_ne_zero hc hw0
    have hdbl := hasSum_double_binomial n hcw_ne hcw_bound
    let fibMap : ℕ × ℕ → ℕ := fun p ↦ n + 2 * p.1 + p.2
    have hfib := hdbl.tsum_fiberwise fibMap
    have hfib_term :
        (fun t : ℕ ↦ ∑' p : fibMap ⁻¹' {t},
          (((n + 2 * p.1.1 + p.1.2)! : ℂ) /
              ((p.1.1 ! : ℂ) * ((n + p.1.1)! : ℂ) * (p.1.2 ! : ℂ))) *
            (c * w / 2) ^ (n + 2 * p.1.1) * w ^ p.1.2) =
        (fun t : ℕ ↦ discreteI n c t * w ^ t) := by
      ext t
      rw [discreteI_nat_eq_sum]
      split_ifs with hnt
      · set l := (t - n) / 2
        let e : Fin (l + 1) ≃ (fibMap ⁻¹' {t}) :=
          { toFun := fun i ↦
              ⟨(i.1, t - n - 2 * i.1), by
                have hi : i.1 ≤ l := Nat.le_of_lt_succ i.2
                dsimp only [fibMap]; simp only [Set.mem_preimage, Set.mem_singleton_iff]; omega⟩
            invFun := fun p ↦
              ⟨p.1.1, by
                have hp : n + 2 * p.1.1 + p.1.2 = t := p.2
                exact Nat.lt_succ_of_le (by omega)⟩
            left_inv := fun i ↦ by ext; rfl
            right_inv := fun p ↦ by
              have hp : n + 2 * p.1.1 + p.1.2 = t := p.2
              apply Subtype.ext
              apply Prod.ext
              · rfl
              · dsimp only; omega }
        rw [← Equiv.tsum_eq e, tsum_fintype]
        have he_val : ∀ i : Fin (l + 1), (e i).1 = (i.1, t - n - 2 * i.1) := fun _ ↦ rfl
        simp_rw [he_val]
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
          (((n + 2 * k + (t - n - 2 * k))! : ℂ) /
              ((k ! : ℂ) * ((n + k)! : ℂ) * ((t - n - 2 * k)! : ℂ))) *
            (c * w / 2) ^ (n + 2 * k) * w ^ (t - n - 2 * k)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have ht_eq : n + 2 * i + (t - n - 2 * i) = t := by omega
        rw [ht_eq, show c * w / 2 = (c / 2) * w by ring, mul_pow,
          mul_assoc _ ((c / 2) ^ (n + 2 * i) * w ^ (n + 2 * i)),
          mul_assoc ((c / 2) ^ (n + 2 * i)) (w ^ (n + 2 * i)), ← pow_add, ht_eq]
        ring
      · have hemp : IsEmpty (fibMap ⁻¹' {t}) := by
          refine ⟨fun p ↦ ?_⟩; have hp : n + 2 * p.1.1 + p.1.2 = t := p.2; omega
        simp
    rw [hfib_term] at hfib
    convert hfib using 1
    rw [mul_pow]

/-- **Generating function `g_n^c(w)` of `discreteI n c`** on the exact convergence disk
`‖w‖ < 1 / max ‖1 - c‖ ‖1 + c‖` (containing `‖w‖ < 1 / (1 + ‖c‖)`):
$$\sum_{t=0}^{\infty} I_n^c(t) w^t =
  \frac{1}{\sqrt{(1 - w)^2 - c^2 w^2}}
  \left(\frac{1 - w - \sqrt{(1 - w)^2 - c^2 w^2}}{c w}\right)^n.$$ -/
theorem hasSum_discreteI_genFunc (n : ℕ) {c w : ℂ} (hc : c ≠ 0)
    (hw : ‖w‖ < 1 / max ‖1 - c‖ ‖1 + c‖) :
    HasSum (fun t : ℕ ↦ discreteI n c t * w ^ t)
      ((1 / Complex.sqrt ((1 - w) ^ 2 - c ^ 2 * w ^ 2)) *
        ((1 - w - Complex.sqrt ((1 - w) ^ 2 - c ^ 2 * w ^ 2)) / (c * w)) ^ n) := by
  let R : ℝ := 1 / max ‖1 - c‖ ‖1 + c‖
  let g : ℂ → ℂ := fun u ↦
    (1 / Complex.sqrt ((1 - u) ^ 2 - c ^ 2 * u ^ 2)) *
      (c * u / (1 - u + Complex.sqrt ((1 - u) ^ 2 - c ^ 2 * u ^ 2))) ^ n
  have hrat_eq : ∀ u : ℂ, ‖u‖ < R →
      g u = (1 / Complex.sqrt ((1 - u) ^ 2 - c ^ 2 * u ^ 2)) *
        ((1 - u - Complex.sqrt ((1 - u) ^ 2 - c ^ 2 * u ^ 2)) / (c * u)) ^ n := by
    intro u hu
    dsimp [g]
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hslit : (1 - u) ^ 2 - c ^ 2 * u ^ 2 ∈ slitPlane := fwdDisk_slitPlane hu
      have hS_re : 0 < (Complex.sqrt ((1 - u) ^ 2 - c ^ 2 * u ^ 2)).re :=
        (Complex.sqrt_re_pos_iff _).mpr hslit
      have hu1 : ‖u‖ < 1 := lt_of_lt_of_le hu
        (div_le_one_of_le₀ (one_le_max_norm_one_sub_add c) (by positivity))
      have h1u_re : 0 < (1 - u).re := Complex.re_one_sub_pos_of_norm_lt_one hu1
      have hden_ne : 1 - u + Complex.sqrt ((1 - u) ^ 2 - c ^ 2 * u ^ 2) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [add_re, zero_re] at hre; linarith
      have hcu_ne : c * u ≠ 0 := mul_ne_zero hc hu0
      congr 2
      rw [div_eq_div_iff hden_ne hcu_ne]
      have hsq := Complex.sq_sqrt ((1 - u) ^ 2 - c ^ 2 * u ^ 2)
      linear_combination hsq
  have hg_ana : AnalyticOnNhd ℂ g (Metric.ball 0 R) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hslit : (1 - u) ^ 2 - c ^ 2 * u ^ 2 ∈ slitPlane := fwdDisk_slitPlane hu
    have hS_re : 0 < (Complex.sqrt ((1 - u) ^ 2 - c ^ 2 * u ^ 2)).re :=
      (Complex.sqrt_re_pos_iff _).mpr hslit
    have hS_ne : Complex.sqrt ((1 - u) ^ 2 - c ^ 2 * u ^ 2) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_re] at hS_re; exact lt_irrefl 0 hS_re
    have hu1 : ‖u‖ < 1 := lt_of_lt_of_le hu
      (div_le_one_of_le₀ (one_le_max_norm_one_sub_add c) (by positivity))
    have h1u_re : 0 < (1 - u).re := Complex.re_one_sub_pos_of_norm_lt_one hu1
    have hden_ne : 1 - u + Complex.sqrt ((1 - u) ^ 2 - c ^ 2 * u ^ 2) ≠ 0 := by
      intro h0; have hre := congrArg Complex.re h0; simp only [add_re, zero_re] at hre; linarith
    have hpoly : AnalyticAt ℂ (fun v : ℂ ↦ (1 - v) ^ 2 - c ^ 2 * v ^ 2) u :=
      ((analyticAt_const.sub analyticAt_id).pow 2).sub
        (analyticAt_const.mul (analyticAt_id.pow 2))
    have hsqrt : AnalyticAt ℂ (fun v : ℂ ↦ Complex.sqrt ((1 - v) ^ 2 - c ^ 2 * v ^ 2)) u :=
      analyticAt_complex_sqrt_comp hpoly hslit
    exact (analyticAt_const.div hsqrt hS_ne).mul
      (((analyticAt_const.mul analyticAt_id).div
        ((analyticAt_const.sub analyticAt_id).add hsqrt) hden_ne).pow n)
  have hr₀_pos : 0 < 1 / (1 + ‖c‖) := by positivity
  have hr₀_le : 1 / (1 + ‖c‖) ≤ R := by
    dsimp [R]
    exact one_div_le_one_div_of_le
      (lt_of_lt_of_le zero_lt_one (one_le_max_norm_one_sub_add c)) (max_norm_one_sub_add_le c)
  rw [← hrat_eq w hw]
  refine hasSum_of_analyticOnNhd_ball hr₀_pos hg_ana (fun u hu ↦ ?_) hw
  rw [hrat_eq u (lt_of_lt_of_le hu hr₀_le)]
  exact hasSum_discreteI_genFunc_small n hc hu

/-- **Unexpanded generating function of `discreteJ n c`** on the exact convergence disk
`‖w‖ < 1 / max ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖`:
$$\sum_{t=0}^{\infty} J_n^c(t) w^t =
  \frac{1}{\sqrt{(w - 1)^2 + c^2 w^2}}
  \left(\frac{w - 1 + \sqrt{(w - 1)^2 + c^2 w^2}}{c w}\right)^n.$$ -/
theorem hasSum_discreteJ_genFunc_unexpanded (n : ℕ) {c w : ℂ} (hc : c ≠ 0)
    (hw : ‖w‖ < 1 / max ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖) :
    HasSum (fun t : ℕ ↦ discreteJ n c t * w ^ t)
      ((1 / Complex.sqrt ((w - 1) ^ 2 + c ^ 2 * w ^ 2)) *
        ((w - 1 + Complex.sqrt ((w - 1) ^ 2 + c ^ 2 * w ^ 2)) / (c * w)) ^ n) := by
  have hic_ne : -Complex.I * c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hc
  have hmax_eq : max ‖1 - (-Complex.I * c)‖ ‖1 + (-Complex.I * c)‖ =
      max ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖ := by
    rw [show 1 - (-Complex.I * c) = 1 + Complex.I * c by ring,
      show 1 + (-Complex.I * c) = 1 - Complex.I * c by ring, max_comm]
  have hw' : ‖w‖ < 1 / max ‖1 - (-Complex.I * c)‖ ‖1 + (-Complex.I * c)‖ := by rwa [hmax_eq]
  have hI := (hasSum_discreteI_genFunc n hic_ne hw').mul_left (Complex.I ^ n)
  convert hI using 1
  · ext t; rw [discreteJ_nat_eq_mul_discreteI]; ring
  · have hquad : (1 - w) ^ 2 - (-Complex.I * c) ^ 2 * w ^ 2 = (w - 1) ^ 2 + c ^ 2 * w ^ 2 := by
      calc
        (1 - w) ^ 2 - (-Complex.I * c) ^ 2 * w ^ 2 =
            (w - 1) ^ 2 - ((-Complex.I) ^ 2) * c ^ 2 * w ^ 2 := by ring
        _ = (w - 1) ^ 2 + c ^ 2 * w ^ 2 := by simp
    rw [hquad]
    have hbase :
        Complex.I * ((1 - w - Complex.sqrt ((w - 1) ^ 2 + c ^ 2 * w ^ 2)) / (-Complex.I * c * w)) =
          (w - 1 + Complex.sqrt ((w - 1) ^ 2 + c ^ 2 * w ^ 2)) / (c * w) := by
      by_cases hw0 : w = 0
      · simp [hw0]
      · have hcw : c * w ≠ 0 := mul_ne_zero hc hw0
        have hicw : -Complex.I * c * w ≠ 0 := by
          rw [mul_assoc]; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hcw
        field_simp [hcw, hicw]
        ring
    rw [← mul_assoc (Complex.I ^ n), mul_comm (Complex.I ^ n) (1 / _), mul_assoc,
      ← mul_pow Complex.I _ n, hbase]

/-- **Unexpanded generating function of `discreteJ n c` for real parameter `c.im = 0`** on the full
disk `‖w‖ < 1 / Real.sqrt (1 + ‖c‖ ^ 2)` (`main.tex`, lines 1023–1025). -/
theorem hasSum_discreteJ_genFunc_unexpanded_of_im_zero (n : ℕ) {c w : ℂ} (hc : c ≠ 0)
    (hc_im : c.im = 0) (hw : ‖w‖ < 1 / Real.sqrt (1 + ‖c‖ ^ 2)) :
    HasSum (fun t : ℕ ↦ discreteJ n c t * w ^ t)
      ((1 / Complex.sqrt ((w - 1) ^ 2 + c ^ 2 * w ^ 2)) *
        ((w - 1 + Complex.sqrt ((w - 1) ^ 2 + c ^ 2 * w ^ 2)) / (c * w)) ^ n) := by
  have hmax : max ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖ = Real.sqrt (1 + ‖c‖ ^ 2) := by
    have hnsq : ‖c‖ ^ 2 = c.re ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hc_im]; ring
    have h1 : ‖1 - Complex.I * c‖ = Real.sqrt (1 + ‖c‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hnsq]
      congr 1; simp [sub_re, sub_im, mul_re, mul_im, hc_im]; ring
    have h2 : ‖1 + Complex.I * c‖ = Real.sqrt (1 + ‖c‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hnsq]
      congr 1; simp [add_re, add_im, mul_re, mul_im, hc_im]; ring
    rw [h1, h2, max_self]
  exact hasSum_discreteJ_genFunc_unexpanded n hc (by rwa [hmax])

/-- **Generating function `f_n^c(w)` (`\eqref{genfunc}`)** on the exact principal-branch domain
`0 < (Complex.sqrt ((w - 1) ^ 2 + c ^ 2 * w ^ 2) / (c * w)).re` and full convergence disk
`‖w‖ < 1 / max ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖`:
$$\sum_{t=0}^{\infty} J_n^c(t) w^t =
  \frac{1}{\sqrt{(w - 1)^2 + c^2 w^2}}
  \left(\frac{w - 1}{c w} + \sqrt{\frac{(w - 1)^2}{c^2 w^2} + 1}\right)^n.$$ -/
theorem hasSum_discreteJ_genFunc (n : ℕ) {c w : ℂ}
    (hbranch : 0 < (Complex.sqrt ((w - 1) ^ 2 + c ^ 2 * w ^ 2) / (c * w)).re)
    (hw : ‖w‖ < 1 / max ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖) :
    HasSum (fun t : ℕ ↦ discreteJ n c t * w ^ t)
      ((1 / Complex.sqrt ((w - 1) ^ 2 + c ^ 2 * w ^ 2)) *
        ((w - 1) / (c * w) + Complex.sqrt ((w - 1) ^ 2 / (c ^ 2 * w ^ 2) + 1)) ^ n) := by
  have hcw_ne : c * w ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero, zero_re] at hbranch; exact lt_irrefl 0 hbranch
  have hc_ne : c ≠ 0 := left_ne_zero_of_mul hcw_ne
  have hw_ne : w ≠ 0 := right_ne_zero_of_mul hcw_ne
  convert hasSum_discreteJ_genFunc_unexpanded n hc_ne hw using 3
  rw [add_div, sqrt_div_eq_of_re_pos hbranch]
  have harg : ((w - 1) ^ 2 + c ^ 2 * w ^ 2) / (c * w) ^ 2 = (w - 1) ^ 2 / (c ^ 2 * w ^ 2) + 1 := by
    field_simp [hc_ne, hw_ne]
  rw [harg]

/-- **Generating function `f_n^c(w)` (`\eqref{genfunc}`)** on the coordinate half-plane
`|w.im| < (c * w).re` (reducing to `0 < (c * w).re` for real `w`) and full convergence disk
`‖w‖ < 1 / max ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖`. -/
theorem hasSum_discreteJ_genFunc_of_im_lt_re (n : ℕ) {c w : ℂ}
    (hcw_re : |w.im| < (c * w).re)
    (hw : ‖w‖ < 1 / max ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖) :
    HasSum (fun t : ℕ ↦ discreteJ n c t * w ^ t)
      ((1 / Complex.sqrt ((w - 1) ^ 2 + c ^ 2 * w ^ 2)) *
        ((w - 1) / (c * w) + Complex.sqrt ((w - 1) ^ 2 / (c ^ 2 * w ^ 2) + 1)) ^ n) := by
  refine hasSum_discreteJ_genFunc n ?_ hw
  have h := sqrt_add_sq_div_re_pos (B := w - 1) (u := c * w) (by simpa [sub_im] using hcw_re)
  simpa [mul_pow] using h

end ForwardGeneratingFunctions

/-! ### 2. Backward Discrete Bessel Generating Functions -/

section BackwardGeneratingFunctions

private lemma hasSum_backDiscreteI_genFunc_succ_small (n : ℕ) {c w : ℂ} (hc0 : c ≠ 0)
    (hc1 : ‖c‖ < 1) (hw : ‖w‖ < 1 - ‖c‖) :
    HasSum (fun t : ℕ ↦ backDiscreteI n c (t + 1) * w ^ (t + 1))
      ((w / Complex.sqrt ((1 - w) ^ 2 - c ^ 2)) *
        ((1 - w - Complex.sqrt ((1 - w) ^ 2 - c ^ 2)) / c) ^ n) := by
  have hcw : ‖c‖ < 1 - ‖w‖ := by linarith
  have hdbl := (hasSum_double_binomial n hc0 hcw).mul_right w
  have hcomm := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hdbl
  have hinner_t :
      ∀ t : ℕ,
        HasSum
          (fun k : ℕ ↦
            (((n + 2 * k + t)! : ℂ) /
                ((k ! : ℂ) * ((n + k)! : ℂ) * (t ! : ℂ))) *
              (c / 2) ^ (n + 2 * k) * w ^ t * w)
          (backDiscreteI n c (t + 1) * w ^ (t + 1)) := fun t ↦ by
    convert (backDiscreteI_nat_succ_hasSum n t hc1).mul_right (w ^ (t + 1)) using 1
    ext k
    have hnat : t + n + 2 * k = n + 2 * k + t := by omega
    rw [hnat, pow_succ' w t]
    ring
  have hfib := hcomm.prod_fiberwise hinner_t
  convert hfib using 1
  ring

private lemma hasSum_backDiscreteJ_genFunc_succ_small (n : ℕ) {c w : ℂ} (hc0 : c ≠ 0)
    (hc1 : ‖c‖ < 1) (hw : ‖w‖ < 1 - ‖c‖) :
    HasSum (fun t : ℕ ↦ backDiscreteJ n c (t + 1) * w ^ (t + 1))
      ((w / Complex.sqrt ((w - 1) ^ 2 + c ^ 2)) *
        ((w - 1 + Complex.sqrt ((w - 1) ^ 2 + c ^ 2)) / c) ^ n) := by
  have hic_ne : -Complex.I * c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hc0
  have hic_norm : ‖-Complex.I * c‖ = ‖c‖ := by simp
  have hc1' : ‖-Complex.I * c‖ < 1 := by rwa [hic_norm]
  have hw' : ‖w‖ < 1 - ‖-Complex.I * c‖ := by rwa [hic_norm]
  have hI := (hasSum_backDiscreteI_genFunc_succ_small n hic_ne hc1' hw').mul_left (Complex.I ^ n)
  convert hI using 1
  · ext t; rw [backDiscreteJ_eq_mul_backDiscreteI]; ring
  · have hquad : (1 - w) ^ 2 - (-Complex.I * c) ^ 2 = (w - 1) ^ 2 + c ^ 2 := by
      calc
        (1 - w) ^ 2 - (-Complex.I * c) ^ 2 =
            (w - 1) ^ 2 - ((-Complex.I) ^ 2) * c ^ 2 := by ring
        _ = (w - 1) ^ 2 + c ^ 2 := by simp
    rw [hquad]
    have hbase :
        Complex.I * ((1 - w - Complex.sqrt ((w - 1) ^ 2 + c ^ 2)) / (-Complex.I * c)) =
          (w - 1 + Complex.sqrt ((w - 1) ^ 2 + c ^ 2)) / c := by
      field_simp [hc0, hic_ne]
      ring
    rw [← mul_assoc (Complex.I ^ n), mul_comm (Complex.I ^ n) (w / _), mul_assoc,
      ← mul_pow Complex.I _ n, hbase]

private lemma hasSum_backDiscreteJ_genFunc_succ_strip_small (n : ℕ) {c₀ w : ℂ}
    (hc₀ : c₀ ≠ 0) (hc_im : |c₀.im| < 1) (hw : ‖w‖ < (1 - |c₀.im|) / 4) :
    HasSum (fun t : ℕ ↦ backDiscreteJ n c₀ (t + 1) * w ^ (t + 1))
      ((w / Complex.sqrt ((w - 1) ^ 2 + c₀ ^ 2)) *
        ((w - 1 + Complex.sqrt ((w - 1) ^ 2 + c₀ ^ 2)) / c₀) ^ n) := by
  set δ : ℝ := (1 - |c₀.im|) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt1 : δ < 1 := by dsimp [δ]; linarith [abs_nonneg c₀.im]
  have hw_lt1 : ‖w‖ < 1 := by linarith [abs_nonneg c₀.im]
  let U : Set ℂ := {z : ℂ | |z.im| < 1 - δ}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hU_conv : Convex ℝ U := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change |(a • z₁ + b • z₂).im| < 1 - δ
    simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa [U] using hz₂
    · calc |a * z₁.im + b * z₂.im|
          ≤ |a * z₁.im| + |b * z₂.im| := abs_add_le _ _
        _ = a * |z₁.im| + b * |z₂.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * (1 - δ) + b * (1 - δ) := by
            have h1 : a * |z₁.im| < a * (1 - δ) := mul_lt_mul_of_pos_left hz₁ ha_pos
            have h2 : b * |z₂.im| ≤ b * (1 - δ) := mul_le_mul_of_nonneg_left (le_of_lt hz₂) hb
            linarith
        _ = 1 - δ := by linear_combination (1 - δ) * hab
  have hterm_bound : ∀ t : ℕ, ∀ z ∈ U,
      ‖backDiscreteJ n z (t + 1) * w ^ (t + 1)‖ ≤ (1 / 2 : ℝ) ^ (t + 1) := by
    intro t z hz
    have hz_im : |z.im| < 1 := by change |z.im| < 1 - δ at hz; linarith
    have hz_δ : δ ≤ 1 - |z.im| := by change |z.im| < 1 - δ at hz; linarith
    rw [norm_mul, norm_pow]
    have hb := norm_backDiscreteJ_le_of_abs_im_lt_one n hz_im (t + 1)
    have h1 : (1 - |z.im|) ^ (-((t + 1 : ℕ) : ℤ)) ≤ δ ^ (-((t + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos hδ_pos (t + 1)) (pow_le_pow_left₀ hδ_pos.le hz_δ (t + 1))
    have hw_δ : ‖w‖ / δ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hδ_pos two_pos]; dsimp [δ] at hw ⊢; linarith
    calc ‖backDiscreteJ n z ((t : ℤ) + 1)‖ * ‖w‖ ^ (t + 1)
        ≤ δ ^ (-((t + 1 : ℕ) : ℤ)) * ‖w‖ ^ (t + 1) := by
          have hcast : ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) := by push_cast; rfl
          rw [hcast]
          exact mul_le_mul_of_nonneg_right (le_trans hb h1) (pow_nonneg (norm_nonneg w) _)
      _ = (‖w‖ / δ) ^ (t + 1) := by
          rw [zpow_neg, zpow_natCast, inv_mul_eq_div, ← div_pow]
      _ ≤ (1 / 2 : ℝ) ^ (t + 1) :=
          pow_le_pow_left₀ (div_nonneg (norm_nonneg w) hδ_pos.le) hw_δ (t + 1)
  have hmaj_sum : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  let lhs : ℂ → ℂ := fun z ↦ ∑' t : ℕ, backDiscreteJ n z (t + 1) * w ^ (t + 1)
  let rhs : ℂ → ℂ := fun z ↦
    (w / Complex.sqrt ((w - 1) ^ 2 + z ^ 2)) *
      (z / (1 - w + Complex.sqrt ((w - 1) ^ 2 + z ^ 2))) ^ n
  have hlhs_ana : AnalyticOnNhd ℂ lhs U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    have hunif := tendstoUniformlyOn_tsum_nat hmaj_sum hterm_bound
    refine hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun N ↦ ?_) hU_open
    refine DifferentiableOn.fun_sum fun t _ ↦ ?_
    have hana : AnalyticOnNhd ℂ (fun z : ℂ ↦ backDiscreteJ n z (t + 1)) U :=
      (analyticOnNhd_backDiscreteJ_strip n (t + 1)).mono fun z hz ↦ by
        change |z.im| < 1 - δ at hz; change |z.im| < 1; linarith
    exact (hana.differentiableOn).mul_const (w ^ (t + 1))
  have hrhs_ana : AnalyticOnNhd ℂ rhs U := by
    intro z hz
    have hz_im : |z.im| < 1 := by change |z.im| < 1 - δ at hz; linarith
    have hw_min : ‖w‖ < min ‖1 - Complex.I * z‖ ‖1 + Complex.I * z‖ := by
      have hz_δ : δ < 1 - |z.im| := by change |z.im| < 1 - δ at hz; linarith
      have hw_δ : ‖w‖ < δ := by dsimp [δ] at hw ⊢; linarith
      exact lt_of_lt_of_le (lt_trans hw_δ hz_δ) (sub_im_le_min_norm z)
    have hslit : (w - 1) ^ 2 + z ^ 2 ∈ slitPlane := backDisk_slitPlane hz_im hw_min
    have hS_re : 0 < (Complex.sqrt ((w - 1) ^ 2 + z ^ 2)).re :=
      (Complex.sqrt_re_pos_iff _).mpr hslit
    have hS_ne : Complex.sqrt ((w - 1) ^ 2 + z ^ 2) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_re] at hS_re; exact lt_irrefl 0 hS_re
    have h1w_re : 0 < (1 - w).re := Complex.re_one_sub_pos_of_norm_lt_one hw_lt1
    have hden_ne : 1 - w + Complex.sqrt ((w - 1) ^ 2 + z ^ 2) ≠ 0 := by
      intro h0; have hre := congrArg Complex.re h0; simp only [add_re, zero_re] at hre; linarith
    have hpoly : AnalyticAt ℂ (fun v : ℂ ↦ (w - 1) ^ 2 + v ^ 2) z :=
      analyticAt_const.add (analyticAt_id.pow 2)
    have hsqrt : AnalyticAt ℂ (fun v : ℂ ↦ Complex.sqrt ((w - 1) ^ 2 + v ^ 2)) z :=
      analyticAt_complex_sqrt_comp hpoly hslit
    exact (analyticAt_const.div hsqrt hS_ne).mul
      ((analyticAt_id.div (analyticAt_const.add hsqrt) hden_ne).pow n)
  set r_c : ℝ := min (1 - ‖w‖) (1 - δ)
  have hr_c_pos : 0 < r_c := lt_min (by linarith) (by linarith)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), lhs z = rhs z := by
    have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), lhs z = rhs z := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr_c_pos)] with z hz0 hz_ball
      rw [Metric.mem_ball, dist_zero_right] at hz_ball
      have hz_lt1w : ‖z‖ < 1 - ‖w‖ := lt_of_lt_of_le hz_ball (min_le_left _ _)
      have hz_lt1 : ‖z‖ < 1 := by linarith [norm_nonneg w]
      have hw_lt1z : ‖w‖ < 1 - ‖z‖ := by linarith
      have hsmall := hasSum_backDiscreteJ_genFunc_succ_small n hz0 hz_lt1 hw_lt1z
      dsimp [lhs, rhs]
      rw [hsmall.tsum_eq]
      have hz_im : |z.im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm z) hz_lt1
      have hw_min : ‖w‖ < min ‖1 - Complex.I * z‖ ‖1 + Complex.I * z‖ := by
        have h1 : 1 - ‖z‖ ≤ min ‖1 - Complex.I * z‖ ‖1 + Complex.I * z‖ := by
          refine le_min ?_ ?_
          · have h := norm_sub_norm_le (1 : ℂ) (Complex.I * z); simpa using h
          · have h := norm_sub_norm_le (1 : ℂ) (-(Complex.I * z))
            simpa [sub_neg_eq_add] using h
        exact lt_of_lt_of_le hw_lt1z h1
      have hslit : (w - 1) ^ 2 + z ^ 2 ∈ slitPlane := backDisk_slitPlane hz_im hw_min
      have hS_re : 0 < (Complex.sqrt ((w - 1) ^ 2 + z ^ 2)).re :=
        (Complex.sqrt_re_pos_iff _).mpr hslit
      have h1w_re : 0 < (1 - w).re := Complex.re_one_sub_pos_of_norm_lt_one hw_lt1
      have hden_ne : 1 - w + Complex.sqrt ((w - 1) ^ 2 + z ^ 2) ≠ 0 := by
        intro h0; have hre := congrArg Complex.re h0; simp only [add_re, zero_re] at hre; linarith
      congr 2
      rw [div_eq_div_iff hz0 hden_ne]
      have hsq := Complex.sq_sqrt ((w - 1) ^ 2 + z ^ 2)
      linear_combination hsq
    exact hev.frequently
  have h0U : (0 : ℂ) ∈ U := by change |(0 : ℂ).im| < 1 - δ; simp; linarith
  have hc0U : c₀ ∈ U := by change |c₀.im| < 1 - δ; dsimp [δ]; linarith
  have heq := hlhs_ana.eqOn_of_preconnected_of_frequently_eq hrhs_ana hU_conv.isPreconnected
    h0U hfreq hc0U
  have hsumm : Summable (fun t : ℕ ↦ backDiscreteJ n c₀ (t + 1) * w ^ (t + 1)) :=
    Summable.of_norm_bounded hmaj_sum fun t ↦ hterm_bound t c₀ hc0U
  have hden_ne : 1 - w + Complex.sqrt ((w - 1) ^ 2 + c₀ ^ 2) ≠ 0 := by
    intro h0
    have heq_s : Complex.sqrt ((w - 1) ^ 2 + c₀ ^ 2) = w - 1 := by linear_combination h0
    have hsq := Complex.sq_sqrt ((w - 1) ^ 2 + c₀ ^ 2)
    rw [heq_s] at hsq
    exact hc₀ (sq_eq_zero_iff.mp (by linear_combination -hsq))
  have hrhs_eq : rhs c₀ =
      (w / Complex.sqrt ((w - 1) ^ 2 + c₀ ^ 2)) *
        ((w - 1 + Complex.sqrt ((w - 1) ^ 2 + c₀ ^ 2)) / c₀) ^ n := by
    dsimp [rhs]
    congr 2
    rw [div_eq_div_iff hden_ne hc₀]
    have hsq := Complex.sq_sqrt ((w - 1) ^ 2 + c₀ ^ 2)
    linear_combination -hsq
  rw [← hrhs_eq, ← heq]
  exact hsumm.hasSum

/-- **Shifted generating function of `backDiscreteJ n c`** starting at `t = 1`, valid on the exact
convergence disk `‖w‖ < min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖` for all `n : ℕ`, `c ≠ 0`,
and `|c.im| < 1`:
$$\sum_{t=0}^{\infty} \overline{J}_n^c(t + 1) w^{t + 1} =
  \frac{w}{\sqrt{(w - 1)^2 + c^2}}
  \left(\frac{w - 1 + \sqrt{(w - 1)^2 + c^2}}{c}\right)^n.$$ -/
theorem hasSum_backDiscreteJ_genFunc_succ (n : ℕ) {c w : ℂ} (hc0 : c ≠ 0) (hc1 : |c.im| < 1)
    (hw : ‖w‖ < min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖) :
    HasSum (fun t : ℕ ↦ backDiscreteJ n c (t + 1) * w ^ (t + 1))
      ((w / Complex.sqrt ((w - 1) ^ 2 + c ^ 2)) *
        ((w - 1 + Complex.sqrt ((w - 1) ^ 2 + c ^ 2)) / c) ^ n) := by
  by_cases hw0 : w = 0
  · subst hw0; simp
  · let R : ℝ := min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖
    let g : ℂ → ℂ := fun u ↦
      (1 / Complex.sqrt ((u - 1) ^ 2 + c ^ 2)) *
        ((u - 1 + Complex.sqrt ((u - 1) ^ 2 + c ^ 2)) / c) ^ n
    have hg_ana : AnalyticOnNhd ℂ g (Metric.ball 0 R) := by
      intro u hu
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hslit : (u - 1) ^ 2 + c ^ 2 ∈ slitPlane := backDisk_slitPlane hc1 hu
      have hS_re : 0 < (Complex.sqrt ((u - 1) ^ 2 + c ^ 2)).re :=
        (Complex.sqrt_re_pos_iff _).mpr hslit
      have hS_ne : Complex.sqrt ((u - 1) ^ 2 + c ^ 2) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_re] at hS_re; exact lt_irrefl 0 hS_re
      have hpoly : AnalyticAt ℂ (fun v : ℂ ↦ (v - 1) ^ 2 + c ^ 2) u :=
        ((analyticAt_id.sub analyticAt_const).pow 2).add analyticAt_const
      have hsqrt : AnalyticAt ℂ (fun v : ℂ ↦ Complex.sqrt ((v - 1) ^ 2 + c ^ 2)) u :=
        analyticAt_complex_sqrt_comp hpoly hslit
      exact (analyticAt_const.div hsqrt hS_ne).mul
        ((((analyticAt_id.sub analyticAt_const).add hsqrt).div analyticAt_const hc0).pow n)
    have hr₀_pos : 0 < (1 - |c.im|) / 4 := by linarith
    have hbase : HasSum (fun t : ℕ ↦ backDiscreteJ n c (t + 1) * w ^ t) (g w) := by
      refine hasSum_of_analyticOnNhd_ball hr₀_pos hg_ana (fun u hu ↦ ?_) hw
      by_cases hu0 : u = 0
      · subst hu0
        have h0 : (fun t : ℕ ↦ backDiscreteJ n c (t + 1) * (0 : ℂ) ^ t) =
            Pi.single 0 (backDiscreteJ n c 1) := by
          ext (_ | t) <;> simp
        rw [h0]
        have hs := hasSum_single (0 : ℕ) (f := Pi.single 0 (backDiscreteJ n c 1))
          (fun b hb ↦ Pi.single_eq_of_ne hb _)
        rw [Pi.single_eq_same] at hs
        convert hs using 1
        rw [backDiscreteJ_def, hypergeomHalfShift_def, quadraticHypergeom_def]
        simp only [Int.cast_one, ascPochhammer_eval_one, g]
        have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        rw [mul_div_cancel_right₀ _ hnf]
        have h1 : (0 - 1 : ℂ) ^ 2 + c ^ 2 = 1 - -c ^ 2 := by ring
        rw [h1]
        set s := Complex.sqrt (1 - -c ^ 2)
        have hslit0 : 1 - -c ^ 2 ∈ slitPlane := by
          rw [← h1]
          exact backDisk_slitPlane hc1 (by simpa [R] using lt_of_le_of_lt (norm_nonneg w) hw)
        have hs_re : 0 < s.re := (Complex.sqrt_re_pos_iff _).mpr hslit0
        have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hs_re; exact lt_irrefl 0 hs_re
        have h1s_ne : 1 + s ≠ 0 := by
          intro h0; have hre := congrArg Complex.re h0; simp only [add_re, one_re, zero_re] at hre
          linarith
        have hzeta_norm : ‖(1 - s) / (1 + s)‖ < 1 := by
          rw [norm_div, div_lt_one (norm_pos_iff.mpr h1s_ne),
            ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
            ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
          simp only [sub_re, sub_im, add_re, add_im, one_re, one_im, zero_sub, zero_add]
          nlinarith
        have h2F1_geom :
            ordinaryHypergeometric (2 * (((n : ℂ) + 1) / 2))
              (2 * (((n : ℂ) + 1) / 2) - ((n : ℂ) + 1) + 1) ((n : ℂ) + 1)
              ((1 - s) / (1 + s)) = (1 - (1 - s) / (1 + s))⁻¹ := by
          have hg0 := hasSum_geometric_of_norm_lt_one hzeta_norm
          have hg0' := hasSum_ordinaryHypergeometric (2 * (((n : ℂ) + 1) / 2))
            (2 * (((n : ℂ) + 1) / 2) - ((n : ℂ) + 1) + 1) ((n : ℂ) + 1) hzeta_norm
          have hterm :
              (fun k : ℕ ↦
                ordinaryHypergeometricCoefficient (2 * (((n : ℂ) + 1) / 2))
                  (2 * (((n : ℂ) + 1) / 2) - ((n : ℂ) + 1) + 1) ((n : ℂ) + 1) k *
                  ((1 - s) / (1 + s)) ^ k) =
              fun k : ℕ ↦ ((1 - s) / (1 + s)) ^ k := by
            ext k
            have he1 : 2 * (((n : ℂ) + 1) / 2) = (n : ℂ) + 1 := by ring
            have he2 : (n : ℂ) + 1 - ((n : ℂ) + 1) + 1 = 1 := by ring
            simp only [ordinaryHypergeometricCoefficient, he1]
            rw [he2]
            have hpoch_n := factorial_mul_ascPochhammer_nat n k
            have hnk_ne : ((n + k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
            have hpoch_ne : (ascPochhammer ℂ k).eval ((n : ℂ) + 1) ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hpoch_n; exact hnk_ne hpoch_n.symm
            have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
            simp only [ascPochhammer_eval_one]
            field_simp [hk_ne, hpoch_ne]
          rw [hterm] at hg0'
          exact hg0'.unique hg0
        rw [h2F1_geom]
        have hexp : -2 * (((n : ℂ) + 1) / 2) = -((n + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [hexp, cpow_neg, cpow_natCast, one_sub_div h1s_ne,
          show 1 + s - (1 - s) = 2 * s by ring, inv_div, pow_succ]
        have hbase_eq : (0 - 1 + s) / c = (c / 2) * ((1 + s) / 2)⁻¹ := by
          field_simp [hc0, h1s_ne]
          have hsq : s ^ 2 = 1 + c ^ 2 := by
            simp [s, sub_neg_eq_add]
          linear_combination hsq
        rw [hbase_eq, mul_pow, inv_pow]
        field_simp [hs_ne, h1s_ne]
      · have hmul := (hasSum_backDiscreteJ_genFunc_succ_strip_small n hc0 hc1 hu).mul_right u⁻¹
        refine hmul.congr_fun ?_ |>.trans_eq ?_
        · intro t; rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
        · dsimp [g]; field_simp [hu0]
    convert hbase.mul_right w using 1
    · ext t; rw [pow_succ]; ring
    · dsimp [g]; ring

/-- **Full generating function of `backDiscreteJ n c` for `1 ≤ n`** on the exact convergence disk
`‖w‖ < min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖` (`c ≠ 0`, `|c.im| < 1`). -/
theorem hasSum_backDiscreteJ_genFunc_of_one_le {n : ℕ} (hn : 1 ≤ n) {c w : ℂ} (hc0 : c ≠ 0)
    (hc1 : |c.im| < 1) (hw : ‖w‖ < min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖) :
    HasSum (fun t : ℕ ↦ backDiscreteJ n c t * w ^ t)
      ((w / Complex.sqrt ((w - 1) ^ 2 + c ^ 2)) *
        ((w - 1 + Complex.sqrt ((w - 1) ^ 2 + c ^ 2)) / c) ^ n) := by
  refine (hasSum_nat_add_iff' 1 (f := fun t : ℕ ↦ backDiscreteJ n c t * w ^ t)).mp ?_
  simpa [backDiscreteJ_zero_eq_zero hn] using hasSum_backDiscreteJ_genFunc_succ n hc0 hc1 hw

/-- **Full generating function of `backDiscreteJ n c` for `1 ≤ n` and real parameter `c.im = 0`**
on `‖w‖ < Real.sqrt (1 + ‖c‖ ^ 2)`. -/
theorem hasSum_backDiscreteJ_genFunc_of_im_zero {n : ℕ} (hn : 1 ≤ n) {c w : ℂ} (hc0 : c ≠ 0)
    (hc_im : c.im = 0) (hw : ‖w‖ < Real.sqrt (1 + ‖c‖ ^ 2)) :
    HasSum (fun t : ℕ ↦ backDiscreteJ n c t * w ^ t)
      ((w / Complex.sqrt ((w - 1) ^ 2 + c ^ 2)) *
        ((w - 1 + Complex.sqrt ((w - 1) ^ 2 + c ^ 2)) / c) ^ n) := by
  have hmin : min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖ = Real.sqrt (1 + ‖c‖ ^ 2) := by
    have hnsq : ‖c‖ ^ 2 = c.re ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hc_im]; ring
    have h1 : ‖1 - Complex.I * c‖ = Real.sqrt (1 + ‖c‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hnsq]
      congr 1; simp [sub_re, sub_im, mul_re, mul_im, hc_im]; ring
    have h2 : ‖1 + Complex.I * c‖ = Real.sqrt (1 + ‖c‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hnsq]
      congr 1; simp [add_re, add_im, mul_re, mul_im, hc_im]; ring
    rw [h1, h2, min_self]
  exact hasSum_backDiscreteJ_genFunc_of_one_le hn hc0 (by simp [hc_im]) (by rwa [hmin])

/-- **Generating function `\overline{f}_n^c(w)`** for `1 ≤ n` on the exact
principal-branch domain `0 < (Complex.sqrt ((w - 1) ^ 2 + c ^ 2) / c).re` and convergence disk
`‖w‖ < min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖` (`|c.im| < 1`):
$$\sum_{t=0}^{\infty} \overline{J}_n^c(t) w^t =
  \frac{w}{\sqrt{(w - 1)^2 + c^2}}
  \left(\frac{w - 1}{c} + \sqrt{\frac{(w - 1)^2}{c^2} + 1}\right)^n.$$ -/
theorem hasSum_backDiscreteJ_genFunc {n : ℕ} (hn : 1 ≤ n) {c w : ℂ}
    (hbranch : 0 < (Complex.sqrt ((w - 1) ^ 2 + c ^ 2) / c).re) (hc1 : |c.im| < 1)
    (hw : ‖w‖ < min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖) :
    HasSum (fun t : ℕ ↦ backDiscreteJ n c t * w ^ t)
      ((w / Complex.sqrt ((w - 1) ^ 2 + c ^ 2)) *
        ((w - 1) / c + Complex.sqrt ((w - 1) ^ 2 / c ^ 2 + 1)) ^ n) := by
  have hc0 : c ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero, zero_re] at hbranch; exact lt_irrefl 0 hbranch
  convert hasSum_backDiscreteJ_genFunc_of_one_le hn hc0 hc1 hw using 3
  rw [add_div, sqrt_div_eq_of_re_pos hbranch]
  have harg : ((w - 1) ^ 2 + c ^ 2) / c ^ 2 = (w - 1) ^ 2 / c ^ 2 + 1 := by
    field_simp [hc0]
  rw [harg]

/-- **Generating function `\overline{f}_n^c(w)`** for `1 ≤ n` on the
coordinate half-plane `|w.im| < c.re` (reducing to `0 < c.re` for real `w`) and convergence disk
`‖w‖ < min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖` (`|c.im| < 1`). -/
theorem hasSum_backDiscreteJ_genFunc_of_im_lt_re {n : ℕ} (hn : 1 ≤ n) {c w : ℂ}
    (hc_re : |w.im| < c.re) (hc1 : |c.im| < 1)
    (hw : ‖w‖ < min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖) :
    HasSum (fun t : ℕ ↦ backDiscreteJ n c t * w ^ t)
      ((w / Complex.sqrt ((w - 1) ^ 2 + c ^ 2)) *
        ((w - 1) / c + Complex.sqrt ((w - 1) ^ 2 / c ^ 2 + 1)) ^ n) :=
  hasSum_backDiscreteJ_genFunc hn
    (sqrt_add_sq_div_re_pos (B := w - 1) (u := c) (by simpa [sub_im] using hc_re)) hc1 hw

/-- **Generating function of `backDiscreteJ 0 c`** (including the `t = 0` term `1`) on the exact
convergence disk `‖w‖ < min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖` (`c ≠ 0`, `|c.im| < 1`):
$$\sum_{t=0}^{\infty} \overline{J}_0^c(t) w^t = 1 + \frac{w}{\sqrt{(w - 1)^2 + c ^ 2}}.$$ -/
theorem hasSum_backDiscreteJ_zero_genFunc {c w : ℂ} (hc0 : c ≠ 0) (hc1 : |c.im| < 1)
    (hw : ‖w‖ < min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖) :
    HasSum (fun t : ℕ ↦ backDiscreteJ 0 c t * w ^ t)
      (1 + w / Complex.sqrt ((w - 1) ^ 2 + c ^ 2)) := by
  refine (hasSum_nat_add_iff' 1 (f := fun t : ℕ ↦ backDiscreteJ 0 c t * w ^ t)).mp ?_
  simpa [backDiscreteJ_zero_zero] using hasSum_backDiscreteJ_genFunc_succ 0 hc0 hc1 hw

/-- **Shifted generating function of `backDiscreteI n c`** starting at `t = 1`, valid on the exact
convergence disk `‖w‖ < min ‖1 - c‖ ‖1 + c‖` for all `n : ℕ`, `c ≠ 0`, and `|c.re| < 1`:
$$\sum_{t=0}^{\infty} \overline{I}_n^c(t + 1) w^{t + 1} =
  \frac{w}{\sqrt{(1 - w)^2 - c^2}}
  \left(\frac{1 - w - \sqrt{(1 - w)^2 - c^2}}{c}\right)^n.$$ -/
theorem hasSum_backDiscreteI_genFunc_succ (n : ℕ) {c w : ℂ} (hc0 : c ≠ 0) (hc1 : |c.re| < 1)
    (hw : ‖w‖ < min ‖1 - c‖ ‖1 + c‖) :
    HasSum (fun t : ℕ ↦ backDiscreteI n c (t + 1) * w ^ (t + 1))
      ((w / Complex.sqrt ((1 - w) ^ 2 - c ^ 2)) *
        ((1 - w - Complex.sqrt ((1 - w) ^ 2 - c ^ 2)) / c) ^ n) := by
  have hic_ne : Complex.I * c ≠ 0 := mul_ne_zero Complex.I_ne_zero hc0
  have hic_im : |(Complex.I * c).im| < 1 := by simpa [mul_im] using hc1
  have hmin_eq : min ‖1 - Complex.I * (Complex.I * c)‖ ‖1 + Complex.I * (Complex.I * c)‖ =
      min ‖1 - c‖ ‖1 + c‖ := by
    have h1 : 1 - Complex.I * (Complex.I * c) = 1 + c := by
      rw [← mul_assoc, Complex.I_mul_I]; ring
    have h2 : 1 + Complex.I * (Complex.I * c) = 1 - c := by
      rw [← mul_assoc, Complex.I_mul_I]; ring
    rw [h1, h2, min_comm]
  have hw' : ‖w‖ < min ‖1 - Complex.I * (Complex.I * c)‖ ‖1 + Complex.I * (Complex.I * c)‖ := by
    rwa [hmin_eq]
  have hJ := (hasSum_backDiscreteJ_genFunc_succ n hic_ne hic_im hw').mul_left ((-Complex.I) ^ n)
  convert hJ using 1
  · ext t
    have hrel := backDiscreteJ_eq_mul_backDiscreteI n (Complex.I * c) (t + 1)
    have harg : -Complex.I * (Complex.I * c) = c := by
      calc -Complex.I * (Complex.I * c) = -(Complex.I ^ 2) * c := by ring
        _ = c := by rw [Complex.I_sq]; ring
    rw [harg] at hrel
    have hi_pow : (-Complex.I) ^ n * Complex.I ^ n = 1 := by
      rw [← mul_pow, show (-Complex.I) * Complex.I = 1 by simp, one_pow]
    calc backDiscreteI n c (t + 1) * w ^ (t + 1)
        = ((-Complex.I) ^ n * Complex.I ^ n) * backDiscreteI n c (t + 1) * w ^ (t + 1) := by
            rw [hi_pow, one_mul]
      _ = (-Complex.I) ^ n * (backDiscreteJ n (Complex.I * c) (t + 1) * w ^ (t + 1)) := by
            rw [mul_assoc ((-Complex.I) ^ n), ← hrel]; ring
  · have hquad : (w - 1) ^ 2 + (Complex.I * c) ^ 2 = (1 - w) ^ 2 - c ^ 2 := by
      rw [mul_pow, Complex.I_sq]; ring
    rw [hquad]
    have hbase :
        (-Complex.I) * ((w - 1 + Complex.sqrt ((1 - w) ^ 2 - c ^ 2)) / (Complex.I * c)) =
          (1 - w - Complex.sqrt ((1 - w) ^ 2 - c ^ 2)) / c := by
      field_simp [hc0, hic_ne]
      ring
    rw [← mul_assoc ((-Complex.I) ^ n), mul_comm ((-Complex.I) ^ n) (w / _), mul_assoc,
      ← mul_pow (-Complex.I) _ n, hbase]

/-- **Full generating function of `backDiscreteI n c` for `1 ≤ n`** on the exact convergence disk
`‖w‖ < min ‖1 - c‖ ‖1 + c‖` (`c ≠ 0`, `|c.re| < 1`). -/
theorem hasSum_backDiscreteI_genFunc_of_one_le {n : ℕ} (hn : 1 ≤ n) {c w : ℂ} (hc0 : c ≠ 0)
    (hc1 : |c.re| < 1) (hw : ‖w‖ < min ‖1 - c‖ ‖1 + c‖) :
    HasSum (fun t : ℕ ↦ backDiscreteI n c t * w ^ t)
      ((w / Complex.sqrt ((1 - w) ^ 2 - c ^ 2)) *
        ((1 - w - Complex.sqrt ((1 - w) ^ 2 - c ^ 2)) / c) ^ n) := by
  refine (hasSum_nat_add_iff' 1 (f := fun t : ℕ ↦ backDiscreteI n c t * w ^ t)).mp ?_
  simpa [backDiscreteI_zero_eq_zero hn] using hasSum_backDiscreteI_genFunc_succ n hc0 hc1 hw

/-- **Generating function `\overline{g}_n^c(w)` of `backDiscreteI n c`** for `1 ≤ n` on the exact
principal-branch domain `0 < (Complex.sqrt ((1 - w) ^ 2 - c ^ 2) / c).re` and convergence disk
`‖w‖ < min ‖1 - c‖ ‖1 + c‖` (`|c.re| < 1`):
$$\sum_{t=0}^{\infty} \overline{I}_n^c(t) w^t =
  \frac{w}{\sqrt{(1 - w)^2 - c^2}}
  \left(\frac{1 - w}{c} - \sqrt{\frac{(1 - w)^2 - c^2}{c^2}}\right)^n.$$ -/
theorem hasSum_backDiscreteI_genFunc {n : ℕ} (hn : 1 ≤ n) {c w : ℂ}
    (hbranch : 0 < (Complex.sqrt ((1 - w) ^ 2 - c ^ 2) / c).re) (hc1 : |c.re| < 1)
    (hw : ‖w‖ < min ‖1 - c‖ ‖1 + c‖) :
    HasSum (fun t : ℕ ↦ backDiscreteI n c t * w ^ t)
      ((w / Complex.sqrt ((1 - w) ^ 2 - c ^ 2)) *
        ((1 - w) / c - Complex.sqrt (((1 - w) ^ 2 - c ^ 2) / c ^ 2)) ^ n) := by
  have hc0 : c ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero, zero_re] at hbranch; exact lt_irrefl 0 hbranch
  convert hasSum_backDiscreteI_genFunc_of_one_le hn hc0 hc1 hw using 3
  rw [← sqrt_div_eq_of_re_pos hbranch, ← sub_div]

/-- **Generating function `\overline{g}_n^c(w)` of `backDiscreteI n c`** for `1 ≤ n` and positive
real parameter `0 < c.re`, `c.re < 1`, `c.im = 0` across the entire convergence disk
`‖w‖ < 1 - c.re`. -/
theorem hasSum_backDiscreteI_genFunc_of_im_zero {n : ℕ} (hn : 1 ≤ n) {c w : ℂ}
    (hc_pos : 0 < c.re) (hc_lt1 : c.re < 1) (hc_im : c.im = 0)
    (hw : ‖w‖ < 1 - c.re) :
    HasSum (fun t : ℕ ↦ backDiscreteI n c t * w ^ t)
      ((w / Complex.sqrt ((1 - w) ^ 2 - c ^ 2)) *
        ((1 - w) / c - Complex.sqrt (((1 - w) ^ 2 - c ^ 2) / c ^ 2)) ^ n) := by
  have hc_abs : |c.re| < 1 := by rwa [abs_of_pos hc_pos]
  have hc_eq : c = (c.re : ℂ) := Complex.ext rfl hc_im
  have hmin : min ‖1 - c‖ ‖1 + c‖ = 1 - c.re := by
    have h1 : ‖1 - c‖ = 1 - c.re := by
      conv_lhs => rw [hc_eq]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have h2 : ‖1 + c‖ = 1 + c.re := by
      conv_lhs => rw [hc_eq]
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [h1, h2, min_eq_left (by linarith)]
  have hw_min : ‖w‖ < min ‖1 - c‖ ‖1 + c‖ := by rwa [hmin]
  refine hasSum_backDiscreteI_genFunc hn ?_ hc_abs hw_min
  have hic_im : |(Complex.I * c).im| < 1 := by simpa [mul_im] using hc_abs
  have hmin_ic : min ‖1 - Complex.I * (Complex.I * c)‖ ‖1 + Complex.I * (Complex.I * c)‖ =
      min ‖1 - c‖ ‖1 + c‖ := by
    rw [show 1 - Complex.I * (Complex.I * c) = 1 + c by rw [← mul_assoc, Complex.I_mul_I]; ring,
      show 1 + Complex.I * (Complex.I * c) = 1 - c by rw [← mul_assoc, Complex.I_mul_I]; ring,
      min_comm]
  have hslit : (1 - w) ^ 2 - c ^ 2 ∈ slitPlane := by
    have h := backDisk_slitPlane hic_im (by rwa [hmin_ic])
    simpa [show (w - 1) ^ 2 + (Complex.I * c) ^ 2 = (1 - w) ^ 2 - c ^ 2 by
      rw [mul_pow, Complex.I_sq]; ring] using h
  have hS_re : 0 < (Complex.sqrt ((1 - w) ^ 2 - c ^ 2)).re :=
    (Complex.sqrt_re_pos_iff _).mpr hslit
  have hdiv : Complex.sqrt ((1 - w) ^ 2 - c ^ 2) / c =
      Complex.sqrt ((1 - w) ^ 2 - c ^ 2) / (c.re : ℂ) :=
    congrArg (Complex.sqrt ((1 - w) ^ 2 - c ^ 2) / ·) hc_eq
  rw [hdiv, Complex.div_ofReal_re]
  exact div_pos hS_re hc_pos

/-- **Generating function of `backDiscreteI 0 c`** (including the `t = 0` term `1`) on the exact
convergence disk `‖w‖ < min ‖1 - c‖ ‖1 + c‖` (`c ≠ 0`, `|c.re| < 1`):
$$\sum_{t=0}^{\infty} \overline{I}_0^c(t) w^t = 1 + \frac{w}{\sqrt{(1 - w)^2 - c^2}}.$$ -/
theorem hasSum_backDiscreteI_zero_genFunc {c w : ℂ} (hc0 : c ≠ 0) (hc1 : |c.re| < 1)
    (hw : ‖w‖ < min ‖1 - c‖ ‖1 + c‖) :
    HasSum (fun t : ℕ ↦ backDiscreteI 0 c t * w ^ t)
      (1 + w / Complex.sqrt ((1 - w) ^ 2 - c ^ 2)) := by
  refine (hasSum_nat_add_iff' 1 (f := fun t : ℕ ↦ backDiscreteI 0 c t * w ^ t)).mp ?_
  simpa [backDiscreteI_zero_zero] using hasSum_backDiscreteI_genFunc_succ 0 hc0 hc1 hw

end BackwardGeneratingFunctions

end Papers.arxiv_2306_14656
