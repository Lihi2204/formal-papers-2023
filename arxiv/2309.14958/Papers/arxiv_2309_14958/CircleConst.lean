module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Einollahzadeh,
   "Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal",
   arXiv:2309.14958 (v1), https://arxiv.org/abs/2309.14958v1. Original paper copyright (c) 2023
   Mostafa Einollahzadeh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Circle Chord Constant and Disk Chord Inequality

This module formalizes the constant $\gamma_n$ (`Papers.arxiv_2309_14958.circleChordConst`), its
closed-form cotangent and tangent expressions, strict monotonicity, and asymptotic limit
$4 / \pi$, together with the complex disk chord bound and the pairwise chord-length sum over the
$n$-th roots of unity.

## Main declarations

- `Papers.arxiv_2309_14958.circleChordConst`: the chord constant
  $\gamma_n = \frac{2}{n} \sum_{k=0}^{n-1} \sin(k\pi / n)$.
- `Papers.arxiv_2309_14958.circleChordConst_eq_two_div_mul_cot`: for $n \ge 1$,
  $\gamma_n = \frac{2}{n} \cot(\frac{\pi}{2n})$.
- `Papers.arxiv_2309_14958.circleChordConst_eq_two_div_mul_tan`: for $n \ge 2$,
  $\gamma_n = \frac{2}{n \tan(\pi / (2n))}$.
- `Papers.arxiv_2309_14958.circleChordConst_strictMonoOn`: strict monotonicity of $\gamma_n$ for
  $n \ge 1$.
- `Papers.arxiv_2309_14958.one_le_circleChordConst`: $\gamma_n \ge 1$ for $n \ge 2$.
- `Papers.arxiv_2309_14958.circleChordConst_lt_four_div_pi`: $\gamma_n < 4 / \pi$ for all $n$.
- `Papers.arxiv_2309_14958.tendsto_circleChordConst_atTop`:
  $\lim_{n \to \infty} \gamma_n = 4 / \pi$.
- `Papers.arxiv_2309_14958.norm_sub_le_norm_sub_conj_mul_div`: for $d > 0$ and $|a|, |b| \le d$,
  $|a - b| \le |d - \bar{a} b / d|$.
- `Papers.arxiv_2309_14958.sum_norm_sub_rootsOfUnity`: pairwise chord-length sum of the $n$-th
  roots of unity equals $n^2 \gamma_n$.

## Source correspondence

Formalizes Section 4 (equations (3)–(4), and Lemma 4 `\label{clem1}`) of Mostafa
Einollahzadeh, *Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal*,
`arXiv:2309.14958v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14958

open Complex Filter Set

/-! ### Section 1: The circle chord constant $\gamma_n$ -/

/-- The circle chord constant $\gamma_n = \frac{2}{n} \sum_{k=0}^{n-1} \sin(k\pi / n)$. -/
noncomputable def circleChordConst (n : ℕ) : ℝ :=
  (2 / (n : ℝ)) * ∑ k ∈ Finset.range n, Real.sin ((k : ℝ) * Real.pi / (n : ℝ))

/-- Unfolding identity for `circleChordConst`. -/
theorem circleChordConst_def (n : ℕ) :
    circleChordConst n =
      (2 / (n : ℝ)) * ∑ k ∈ Finset.range n, Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) := by
  rw [circleChordConst]

@[simp, grind =]
theorem circleChordConst_zero : circleChordConst 0 = 0 := by
  simp [circleChordConst]

@[simp, grind =]
theorem circleChordConst_one : circleChordConst 1 = 0 := by
  simp [circleChordConst]

@[simp, grind =]
theorem circleChordConst_two : circleChordConst 2 = 1 := by
  rw [circleChordConst_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- The circle chord constant `circleChordConst n` is nonnegative for every `n : ℕ`. -/
theorem circleChordConst_nonneg (n : ℕ) : 0 ≤ circleChordConst n := by
  rw [circleChordConst_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.le
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rw [div_le_iff₀ hn_pos]
  nlinarith [Real.pi_pos]

/-- Closed-form cotangent formula $\gamma_n = \frac{2}{n} \cot(\frac{\pi}{2n})$ for $n \ge 1$. -/
theorem circleChordConst_eq_two_div_mul_cot {n : ℕ} (hn : 1 ≤ n) :
    circleChordConst n = (2 / (n : ℝ)) * Real.cot (Real.pi / (2 * (n : ℝ))) := by
  rw [circleChordConst_def, Real.cot_eq_cos_div_sin]
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set θ : ℝ := Real.pi / (2 * (n : ℝ))
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt_pi : θ < Real.pi := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [show θ = Real.pi / (2 * (n : ℝ)) from rfl, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  rw [eq_div_iff hsin_pos.ne']
  have htel :
      (∑ k ∈ Finset.range n, 2 * Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) * Real.sin θ) =
        2 * Real.cos θ := by
    let g : ℕ → ℝ := fun k ↦ -Real.cos ((2 * (k : ℝ) - 1) * θ)
    have hterm : ∀ k : ℕ,
        2 * Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) * Real.sin θ = g (k + 1) - g k := by
      intro k
      rw [Real.two_mul_sin_mul_sin]
      simp only [g, Nat.cast_add, Nat.cast_one]
      have harg1 : (k : ℝ) * Real.pi / (n : ℝ) - θ = (2 * (k : ℝ) - 1) * θ := by
        dsimp [θ]; field_simp
      have harg2 : (k : ℝ) * Real.pi / (n : ℝ) + θ = (2 * ((k : ℝ) + 1) - 1) * θ := by
        dsimp [θ]; field_simp; ring
      rw [harg1, harg2]
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub g n]
    simp only [g, Nat.cast_zero]
    have h0 : (2 * (0 : ℝ) - 1) * θ = -θ := by ring
    have hn_arg : (2 * (n : ℝ) - 1) * θ = Real.pi - θ := by
      dsimp [θ]; field_simp
    rw [h0, hn_arg, Real.cos_neg, Real.cos_pi_sub]
    ring
  have hsum :
      (∑ k ∈ Finset.range n, Real.sin ((k : ℝ) * Real.pi / (n : ℝ))) * Real.sin θ =
        (1 / 2) * ∑ k ∈ Finset.range n,
          2 * Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) * Real.sin θ := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

/-- Closed-form tangent formula $\gamma_n = \frac{2}{n \tan(\pi / (2n))}$ for $n \ge 2$. -/
theorem circleChordConst_eq_two_div_mul_tan {n : ℕ} (hn : 2 ≤ n) :
    circleChordConst n = 2 / ((n : ℝ) * Real.tan (Real.pi / (2 * (n : ℝ)))) := by
  rw [circleChordConst_eq_two_div_mul_cot (by omega), Real.cot_eq_cos_div_sin,
    Real.tan_eq_sin_div_cos]
  set θ : ℝ := Real.pi / (2 * (n : ℝ))
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_half : θ < Real.pi / 2 := by
    dsimp [θ]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt_half⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  field_simp [hcos.ne', hsin.ne', hn_ne]

private lemma strictAntiOn_mul_cot_Ioc :
    StrictAntiOn (fun x : ℝ ↦ x * Real.cot x) (Set.Ioc 0 (Real.pi / 2)) := by
  have hsin_pos : ∀ {x : ℝ}, x ∈ Set.Ioc 0 (Real.pi / 2) → 0 < Real.sin x := fun hx ↦
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hcont : ContinuousOn (fun x : ℝ ↦ x * Real.cot x) (Set.Ioc 0 (Real.pi / 2)) := by
    have h_eq : Set.EqOn (fun x : ℝ ↦ x * Real.cot x)
        (fun x : ℝ ↦ x * Real.cos x / Real.sin x) (Set.Ioc 0 (Real.pi / 2)) := by
      intro x _
      dsimp
      rw [Real.cot_eq_cos_div_sin, mul_div_assoc]
    refine ContinuousOn.congr ?_ h_eq
    exact ((continuousOn_id.mul Real.continuous_cos.continuousOn).div
      Real.continuous_sin.continuousOn fun x hx ↦ (hsin_pos hx).ne')
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.pi / 2)) hcont ?_
  intro x hx
  rw [interior_Ioc] at hx
  have hx_ioc : x ∈ Set.Ioc 0 (Real.pi / 2) := ⟨hx.1, hx.2.le⟩
  have hsx : 0 < Real.sin x := hsin_pos hx_ioc
  have hderiv : HasDerivAt (fun t : ℝ ↦ t * Real.cot t)
      ((Real.sin (2 * x) / 2 - x) / Real.sin x ^ 2) x := by
    have hd_num : HasDerivAt (fun t : ℝ ↦ t * Real.cos t)
        (1 * Real.cos x + x * (-Real.sin x)) x :=
      (hasDerivAt_id x).fun_mul (Real.hasDerivAt_cos x)
    have hd_div := hd_num.fun_div (Real.hasDerivAt_sin x) hsx.ne'
    have hcongr : (fun t : ℝ ↦ t * Real.cos t / Real.sin t) = fun t : ℝ ↦ t * Real.cot t := by
      ext t; rw [Real.cot_eq_cos_div_sin, mul_div_assoc]
    rw [hcongr] at hd_div
    refine hd_div.congr_deriv ?_
    have hcs := Real.sin_sq_add_cos_sq x
    rw [Real.sin_two_mul]
    field_simp [hsx.ne']
    linear_combination -x * hcs
  rw [hderiv.deriv]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hsx)
  have hsin_lt : Real.sin (2 * x) < 2 * x := Real.sin_lt (by linarith [hx.1])
  linarith

/-- The sequence `circleChordConst` is strictly increasing on `{n : ℕ | 1 ≤ n}`. -/
theorem circleChordConst_strictMonoOn : StrictMonoOn circleChordConst (Set.Ici 1) := by
  intro m hm n hn hmn
  rw [Set.mem_Ici] at hm hn
  rw [circleChordConst_eq_two_div_mul_cot hm, circleChordConst_eq_two_div_mul_cot hn]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmn_real : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  set xm : ℝ := Real.pi / (2 * (m : ℝ))
  set xn : ℝ := Real.pi / (2 * (n : ℝ))
  have hxm_mem : xm ∈ Set.Ioc 0 (Real.pi / 2) := by
    refine ⟨by positivity, ?_⟩
    dsimp [xm]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hxn_mem : xn ∈ Set.Ioc 0 (Real.pi / 2) := by
    refine ⟨by positivity, ?_⟩
    dsimp [xn]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hxn_lt_xm : xn < xm := by
    dsimp [xm, xn]
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hanti := strictAntiOn_mul_cot_Ioc hxn_mem hxm_mem hxn_lt_xm
  have hrew_m : (2 / (m : ℝ)) * Real.cot xm = (4 / Real.pi) * (xm * Real.cot xm) := by
    dsimp [xm]; field_simp [Real.pi_pos.ne', hm_pos.ne']; ring
  have hrew_n : (2 / (n : ℝ)) * Real.cot xn = (4 / Real.pi) * (xn * Real.cot xn) := by
    dsimp [xn]; field_simp [Real.pi_pos.ne', hn_pos.ne']; ring
  rw [hrew_m, hrew_n]
  exact mul_lt_mul_of_pos_left hanti (div_pos four_pos Real.pi_pos)

/-- Strict monotonicity wrapper: `circleChordConst m < circleChordConst n` for `1 ≤ m < n`. -/
theorem circleChordConst_lt_of_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    circleChordConst m < circleChordConst n :=
  circleChordConst_strictMonoOn hm (le_trans hm hmn.le) hmn

/-- Monotonicity wrapper: `circleChordConst m ≤ circleChordConst n` for `1 ≤ m ≤ n`. -/
theorem circleChordConst_le_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    circleChordConst m ≤ circleChordConst n :=
  circleChordConst_strictMonoOn.monotoneOn hm (le_trans hm hmn) hmn

/-- For every `n ≥ 2`, `1 ≤ circleChordConst n`. -/
theorem one_le_circleChordConst {n : ℕ} (hn : 2 ≤ n) : 1 ≤ circleChordConst n := by
  simpa [circleChordConst_two] using circleChordConst_le_of_le (by omega : 1 ≤ 2) hn

/-- For every `n : ℕ`, `circleChordConst n < 4 / π`. -/
theorem circleChordConst_lt_four_div_pi (n : ℕ) : circleChordConst n < 4 / Real.pi := by
  rcases n with _ | _ | k
  · rw [circleChordConst_zero]; positivity
  · rw [circleChordConst_one]; positivity
  · set m := k + 2
    have hm : 2 ≤ m := by omega
    rw [circleChordConst_eq_two_div_mul_tan hm]
    set θ : ℝ := Real.pi / (2 * (m : ℝ))
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_lt : θ < Real.pi / 2 := by
      dsimp [θ]
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos]
    have hlt_tan : θ < Real.tan θ := Real.lt_tan hθ_pos hθ_lt
    have htan_pos : 0 < Real.tan θ := lt_trans hθ_pos hlt_tan
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [div_lt_div_iff₀ (mul_pos hm_pos htan_pos) Real.pi_pos]
    have hpi_eq : 2 * Real.pi = 4 * (m : ℝ) * θ := by
      dsimp [θ]; field_simp [hm_pos.ne']; ring
    nlinarith

/-- As `n → ∞`, `circleChordConst n` converges to `4 / π`. -/
theorem tendsto_circleChordConst_atTop :
    Filter.Tendsto circleChordConst Filter.atTop (nhds (4 / Real.pi)) := by
  let θ : ℕ → ℝ := fun n ↦ Real.pi / (2 * (n : ℝ))
  have hθ_tendsto : Filter.Tendsto θ Filter.atTop (nhds 0) := by
    have h_denom : Filter.Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h_denom
  let g : ℕ → ℝ := fun n ↦ (4 / Real.pi) * (Real.cos (θ n) / Real.sinc (θ n))
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds (4 / Real.pi)) := by
    have hcos : Filter.Tendsto (fun n ↦ Real.cos (θ n)) Filter.atTop (nhds 1) := by
      rw [← Real.cos_zero]
      exact (Real.continuous_cos.tendsto 0).comp hθ_tendsto
    have hsinc : Filter.Tendsto (fun n ↦ Real.sinc (θ n)) Filter.atTop (nhds 1) := by
      rw [← Real.sinc_zero]
      exact (Real.continuous_sinc.tendsto 0).comp hθ_tendsto
    simpa [g] using (hcos.div hsinc one_ne_zero).const_mul (4 / Real.pi)
  refine hg_tendsto.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [circleChordConst_eq_two_div_mul_cot hn, Real.cot_eq_cos_div_sin]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hθ_ne : θ n ≠ 0 := by dsimp [θ]; positivity
  dsimp [g]
  rw [Real.sinc_of_ne_zero hθ_ne]
  have hsin_ne : Real.sin (θ n) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (by dsimp [θ]; positivity) ?_).ne'
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  dsimp [θ] at hθ_ne hsin_ne ⊢
  field_simp [Real.pi_pos.ne', hn_pos.ne', hsin_ne]
  ring

/-! ### Section 2: Disk chord inequality -/

/-- For $d > 0$ and complex numbers $a, b$ in the closed disk of radius $d$,
$|a - b| \le |d - \bar{a} b / d|$. -/
theorem norm_sub_le_norm_sub_conj_mul_div {d : ℝ} (hd : 0 < d) {a b : ℂ}
    (ha : ‖a‖ ≤ d) (hb : ‖b‖ ≤ d) :
    ‖a - b‖ ≤ ‖(d : ℂ) - starRingEnd ℂ a * b / (d : ℂ)‖ := by
  have hd_ne : (d : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  have hdiv : (d : ℂ) - starRingEnd ℂ a * b / (d : ℂ) =
      (((d ^ 2 : ℝ) : ℂ) - starRingEnd ℂ a * b) / (d : ℂ) := by
    push_cast
    field_simp [hd_ne]
  rw [hdiv, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, le_div_iff₀' hd]
  rw [← sq_le_sq₀ (mul_nonneg hd.le (norm_nonneg _)) (norm_nonneg _), mul_pow]
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have ha2 : a.re ^ 2 + a.im ^ 2 ≤ d ^ 2 := by
    rw [← hsq]; exact pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hb2 : b.re ^ 2 + b.im ^ 2 ≤ d ^ 2 := by
    rw [← hsq]; exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [hsq, hsq]
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, conj_re, conj_im]
  have hident :
      (d ^ 2 - (a.re * b.re - -a.im * b.im)) ^ 2 + (0 - (a.re * b.im + -a.im * b.re)) ^ 2 -
        d ^ 2 * ((a.re - b.re) ^ 2 + (a.im - b.im) ^ 2) =
      (d ^ 2 - (a.re ^ 2 + a.im ^ 2)) * (d ^ 2 - (b.re ^ 2 + b.im ^ 2)) := by
    ring
  have hprod : 0 ≤ (d ^ 2 - (a.re ^ 2 + a.im ^ 2)) * (d ^ 2 - (b.re ^ 2 + b.im ^ 2)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-! ### Section 3: Sum of chord lengths over $n$-th roots of unity -/

/-- Chord length between two unit-circle points `exp (2 * x * I)` and `exp (2 * y * I)` with
`0 ≤ y - x ≤ π`. -/
theorem norm_exp_two_mul_I_sub (x y : ℝ) (h0 : 0 ≤ y - x) (hpi : y - x ≤ Real.pi) :
    ‖exp ((2 * x : ℝ) * I) - exp ((2 * y : ℝ) * I)‖ = 2 * Real.sin (y - x) := by
  have hfac : exp ((2 * x : ℝ) * I) - exp ((2 * y : ℝ) * I) =
      exp ((2 * x : ℝ) * I) * (1 - exp (I * ((2 * (y - x) : ℝ) : ℂ))) := by
    rw [mul_sub, mul_one, ← exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_sub_rev,
    norm_exp_I_mul_ofReal_sub_one]
  have harg : (2 * (y - x)) / 2 = y - x := by ring
  rw [harg, Real.norm_eq_abs, abs_of_nonneg]
  have hsin : 0 ≤ Real.sin (y - x) := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  positivity

/-- The double sum of pairwise chord lengths among the $n$-th roots of unity equals
$n^2 \gamma_n$. -/
theorem sum_norm_sub_rootsOfUnity (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n,
      ‖Complex.exp (2 * Real.pi * (i : ℝ) / (n : ℝ) * Complex.I) -
        Complex.exp (2 * Real.pi * (j : ℝ) / (n : ℝ) * Complex.I)‖) =
      (n : ℝ) ^ 2 * circleChordConst n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have : NeZero n := ⟨hn0⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  let α : Fin n → ℂ := fun i ↦ exp (2 * Real.pi * (i : ℝ) / (n : ℝ) * I)
  have hadd : ∀ i k : Fin n, ‖α i - α (i + k)‖ = ‖1 - α k‖ := by
    intro i k
    have hexp_add : α (i + k) = α i * α k := by
      dsimp [α]
      rw [← exp_add]
      by_cases hik : (i : ℕ) + (k : ℕ) < n
      · have hval : ((i + k : Fin n) : ℕ) = (i : ℕ) + (k : ℕ) :=
          Nat.mod_eq_of_lt hik
        congr 1
        rw [hval]
        push_cast
        field_simp [hn_pos.ne']
      · push Not at hik
        have hlt_sub : (i : ℕ) + (k : ℕ) - n < n := by omega
        have hval : ((i + k : Fin n) : ℕ) = (i : ℕ) + (k : ℕ) - n := by
          change ((i : ℕ) + (k : ℕ)) % n = (i : ℕ) + (k : ℕ) - n
          rw [Nat.mod_eq_sub_mod hik, Nat.mod_eq_of_lt hlt_sub]
        have hval_r : (((i + k : Fin n) : ℕ) : ℝ) = (i : ℝ) + (k : ℝ) - (n : ℝ) := by
          rw [hval, Nat.cast_sub hik, Nat.cast_add]
        have harg : 2 * ↑Real.pi * ((i : ℝ) : ℂ) / (n : ℂ) * I +
            2 * ↑Real.pi * ((k : ℝ) : ℂ) / (n : ℂ) * I =
            2 * ↑Real.pi * ((((i + k : Fin n) : ℕ) : ℝ) : ℂ) / (n : ℂ) * I +
              2 * ↑Real.pi * I := by
          rw [hval_r]
          have hn_c : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
          push_cast
          field_simp [hn_c]
          ring
        push_cast at harg ⊢
        rw [harg, exp_add, exp_two_pi_mul_I, mul_one]
    have hsub_fac : α i - α (i + k) = α i * (1 - α k) := by
      rw [hexp_add]; ring
    rw [hsub_fac, norm_mul]
    have hnorm : ‖α i‖ = 1 := by
      dsimp [α]
      exact mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * (i : ℝ) / (n : ℝ))
    rw [hnorm, one_mul]
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, ‖α i - α j‖) =
        ∑ k ∈ Finset.range n, 2 * Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) := by
    intro i
    rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j ↦ ‖α i - α j‖)]
    have hev : ∀ j : Fin n, ‖α i - α ((Equiv.addLeft i) j)‖ = ‖1 - α j‖ := fun j ↦ hadd i j
    simp_rw [hev]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      ‖(1 : ℂ) - exp (2 * Real.pi * (k : ℝ) / (n : ℝ) * I)‖) n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have h1 : (1 : ℂ) = exp ((2 * (0 : ℝ) : ℝ) * I) := by simp
    have h2 : exp (2 * Real.pi * (k : ℝ) / (n : ℝ) * I) =
        exp ((2 * ((k : ℝ) * Real.pi / (n : ℝ)) : ℝ) * I) := by
      congr 1; push_cast; ring
    rw [h1, h2, norm_exp_two_mul_I_sub]
    · simp
    · simp only [sub_zero]; positivity
    · simp only [sub_zero]
      rw [div_le_iff₀ hn_pos]
      have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.le
      nlinarith [Real.pi_pos]
  change (∑ i : Fin n, ∑ j : Fin n, ‖α i - α j‖) = (n : ℝ) ^ 2 * circleChordConst n
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  rw [circleChordConst_def]
  set S : ℝ := ∑ k ∈ Finset.range n, Real.sin ((k : ℝ) * Real.pi / (n : ℝ))
  field_simp [hn_pos.ne']

end Papers.arxiv_2309_14958
