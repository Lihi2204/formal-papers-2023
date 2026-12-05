module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nguyen, "A note on $\theta_2$",
   arXiv:2303.08093v1, https://arxiv.org/abs/2303.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08093.D2Function

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.Kloosterman.CompositeBound
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Convexity Bounds and Counterexamples for $D_2(s; q, A)$

This module formalizes Lemma 9 of `arXiv:2303.08093v1` in two parts:

1. **Counterexamples to the preprint's super-polynomial vertical decay claim**: the preprint
   asserts that
   $|D_2(\frac{1}{2} + it; q, A)| \ll_{\varepsilon, B} q^{5/4 + \varepsilon} (1 + |t|)^{-B}$
   for arbitrary fixed $B > 0$ (stemming from replacing $|\Gamma(1 + \varepsilon - it)|$ by
   $|\Gamma(1 + \varepsilon)|$ and omitting the exponential factor $|\cos(\pi(-\varepsilon + it))|
   \asymp e^{\pi |t|}$, which cancels the $e^{-\pi |t|}$ decay of $|\Gamma(1 + \varepsilon - it)|^2$
   and leaves polynomial growth $(1 + |t|)^{1 + 2\varepsilon}$). We refute this bound for every
   $B > 0$ at both $(q, A) = (1, 1)$ and the odd prime $(q, A) = (3, 1)$ via Phragmén–Lindelöf
   interpolation against non-vanishing lower bounds in the half-plane of absolute convergence.
2. **Sharp repaired Phragmén–Lindelöf convexity bounds**: combining the composite Weil bound
   on $\mathrm{Re}(s) = 1 + \varepsilon$ with the functional equation (`lemma_seven_D2_fe`) and
   Stirling's formula on $\mathrm{Re}(s) = -\varepsilon$, we establish uniform vertical-line
   bounds, the critical-strip convexity bound
   $$\|D_2(s; q, A)\| \le C\, q^{-3\sigma/2 + 2 + \varepsilon}
     (1 + |t|)^{1 - \sigma + \varepsilon}$$
   for $0 \le \sigma \le 1$, $|t| \ge 1$, the critical-line specialization
   $\|D_2(\frac{1}{2} + it; q, A)\| \le C\, q^{5/4 + \varepsilon} (1 + |t|)^{1/2 + \varepsilon}$
   for all $t \in \mathbb{R}$, and an extended log-convex bound on
   $\frac{1}{2} \le \sigma \le 1 + 2\varepsilon$, $|t| \ge 1$ suitable for horizontal contour
   truncation.

## Main declarations

- `lemma_nine_paper_counterexample_one`, `lemma_nine_paper_counterexample_prime`: refutations of
  super-polynomial decay on the critical line for $(q, A) = (1, 1)$ and $(q, A) = (3, 1)$.
- `norm_D2_right_line_le`, `norm_D2_left_line_le`: uniform bounds for $D_2(s; q, A)$ on the
  vertical lines $\mathrm{Re}(s) = 1 + \varepsilon$ and $\mathrm{Re}(s) = -\varepsilon$.
- `lemma_nine_D2_convexity_bound`: repaired Phragmén–Lindelöf convexity bound on the critical
  strip $0 \le \mathrm{Re}(s) \le 1$, $|\mathrm{Im}(s)| \ge 1$.
- `lemma_nine_D2_convexity_critical_line`: repaired convexity bound on the critical line
  $\mathrm{Re}(s) = \frac{1}{2}$ for all $t \in \mathbb{R}$.
- `lemma_nine_D2_convexity_half_to_right`: extended log-convex strip bound on
  $\frac{1}{2} \le \mathrm{Re}(s) \le 1 + 2\varepsilon$, $|\mathrm{Im}(s)| \ge 1$.

## Source correspondence (`arXiv:2303.08093v1`)

- `\label{eq:D2convexbd}`: `lemma_nine_D2_convexity_bound`,
  `lemma_nine_D2_convexity_half_to_right`.
- `\label{eq:D2convexbdoncriticalline}`: `lemma_nine_paper_counterexample_one`,
  `lemma_nine_paper_counterexample_prime`, `lemma_nine_D2_convexity_critical_line`.

## Formalization Notes (`arXiv:2303.08093v1`)

In Lemma 9 (`\label{eq:D2convexbd}` and `\label{eq:D2convexbdoncriticalline}`), the proof drops
the factor $|\cos(\pi(-\varepsilon + it))| \asymp e^{\pi |t|}$ in the functional equation
(`lemma_seven_D2_fe`), falsely claiming $(1 + |t|)^{-B}$ decay for every $B > 0$ instead of the
true polynomial convexity growth $(1 + |t|)^{1 - \sigma + \varepsilon}$ on $0 \le \sigma \le 1$
and $(1 + |t|)^{1/2 + \varepsilon}$ on $\sigma = \frac{1}{2}$. This is refuted for every $B > 0$
by `lemma_nine_paper_counterexample_one` and `lemma_nine_paper_counterexample_prime`.
-/

public section

namespace Papers.arxiv_2303_08093

open Complex Filter Finset Real Set Topology

/-! ## Private Analytic and Arithmetic Helpers -/

private lemma norm_natCast_cpow {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]

private lemma ofReal_natCast_rpow {n : ℕ} (hn : n ≠ 0) (σ : ℝ) :
    (((n : ℝ) ^ σ : ℝ) : ℂ) = (n : ℂ) ^ (σ : ℂ) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [Complex.ofReal_cpow hpos.le, Complex.ofReal_natCast]

private lemma summable_divisors_card_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ (n.divisors.card : ℝ) / (n : ℝ) ^ σ) := by
  have h1 : Summable (fun n : ℕ ↦ ((n.divisors.card : ℂ) / (n : ℂ) ^ (σ : ℂ))) := by
    have hs : 1 < (σ : ℂ).re := by simpa using hσ
    have hL : LSeriesSummable (1 : ℕ → ℂ) (σ : ℂ) := LSeriesSummable_one_iff.mpr hs
    have hconv : LSeriesSummable (LSeries.convolution (1 : ℕ → ℂ) 1) (σ : ℂ) :=
      hL.convolution hL
    have hfun : LSeries.convolution (1 : ℕ → ℂ) 1 = fun n : ℕ ↦ (n.divisors.card : ℂ) := by
      funext n
      simp only [LSeries.convolution_def, Pi.one_apply, mul_one, Finset.sum_const, nsmul_eq_mul]
      have hcard : n.divisorsAntidiagonal.card = n.divisors.card := by
        simpa using Nat.sum_divisorsAntidiagonal (fun _ _ ↦ (1 : ℕ)) (n := n)
      rw [hcard]
    rw [hfun] at hconv
    refine hconv.congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp [LSeries.term_of_ne_zero hn]
  refine h1.norm.congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [Real.zero_rpow (by linarith : σ ≠ 0)]
  · rw [norm_div, Complex.norm_natCast, norm_natCast_cpow hn, ofReal_re]

private lemma tsum_divisors_card_div_rpow_eq {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ σ = (riemannZeta (σ : ℂ)).re ^ 2 := by
  have h1 := D2_modOne (0 : ZMod 1) (σ : ℂ)
  have h2 := D2_eq_tsum_of_one_lt_re (q := 1) (A := 0) (s := (σ : ℂ)) (by simpa using hσ)
  have h0 : ((0 : ℤ) : ZMod 1) = (0 : ZMod 1) := rfl
  rw [h0, h1] at h2
  have hK : ∀ n : ℕ, Int.kloostermanSum 1 ((n : ℤ) * 0) 1 = 1 := fun n ↦ by
    rw [Int.kloostermanSum_eq_sum, ← Finset.singleton_eq_univ (1 : (ZMod 1)ˣ), Finset.sum_singleton]
    exact ZMod.stdExpChar_one_mod _
  have htsum_eq :
      (∑' n : ℕ, ((n.divisors.card : ℂ) * Int.kloostermanSum 1 ((n : ℤ) * 0) 1) /
          (n : ℂ) ^ (σ : ℂ)) =
        ((∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [hK n, mul_one]
    by_cases hn : n = 0
    · subst hn; simp [Real.zero_rpow (by linarith : σ ≠ 0)]
    · rw [Complex.ofReal_div, Complex.ofReal_natCast, ofReal_natCast_rpow hn]
  have hzeta_im : (riemannZeta (σ : ℂ)).im = 0 := by
    have hL := LSeries_one_eq_riemannZeta (s := (σ : ℂ)) (by simpa using hσ)
    rw [← hL, LSeries]
    have hreal :
        (∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) (σ : ℂ) n) =
          ((∑' n : ℕ, if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, hn, ↓reduceIte, one_div,
          Complex.ofReal_inv, ofReal_natCast_rpow hn]
    rw [hreal, Complex.ofReal_im]
  rw [htsum_eq] at h2
  have hre := congrArg Complex.re h2.symm
  rw [Complex.ofReal_re, sq, Complex.mul_re, hzeta_im] at hre
  nlinarith

private lemma tsum_divisors_card_div_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ σ ≤ (1 + 1 / (σ - 1)) ^ 2 := by
  rw [tsum_divisors_card_div_rpow_eq hσ]
  have hbd := RiemannZeta.norm_riemannZeta_le_one_add_inv (s := (σ : ℂ)) (by simpa using hσ)
  simp only [ofReal_re] at hbd
  have hre : |(riemannZeta (σ : ℂ)).re| ≤ 1 + 1 / (σ - 1) :=
    (Complex.abs_re_le_norm _).trans hbd
  have hsq : |(riemannZeta (σ : ℂ)).re| ^ 2 ≤ (1 + 1 / (σ - 1)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hre 2
  simpa [sq_abs] using hsq

private lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (-z * I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  calc ‖(Complex.exp (z * I) + Complex.exp (-z * I)) / 2‖
      = ‖Complex.exp (z * I) + Complex.exp (-z * I)‖ / 2 := by rw [norm_div]; norm_num
    _ ≤ (‖Complex.exp (z * I)‖ + ‖Complex.exp (-z * I)‖) / 2 := by gcongr; exact norm_add_le _ _
    _ = (Real.exp (-z.im) + Real.exp z.im) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        gcongr
        · exact neg_le_abs z.im
        · exact le_abs_self z.im
    _ = Real.exp |z.im| := by ring

private lemma differentiable_update_sub_one_sq_mul_D2 {q : ℕ} [NeZero q] {A : ZMod q}
    (hA : IsUnit A) :
    Differentiable ℂ
      (Function.update (fun s : ℂ ↦ (s - 1) ^ 2 * D2 q A s) 1
        ((ArithmeticFunction.moebius q : ℂ) / (q : ℂ))) := by
  let F : ℂ → ℂ := Function.update (fun s : ℂ ↦ (s - 1) ^ 2 * D2 q A s) 1
    ((ArithmeticFunction.moebius q : ℂ) / (q : ℂ))
  change Differentiable ℂ F
  rw [← differentiableOn_univ, ← differentiableOn_compl_singleton_and_continuousAt_iff
    (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : ℂ)), continuousAt_iff_punctured_nhds,
    ← Set.compl_eq_univ_sdiff]
  refine ⟨?_, ?_⟩
  · refine DifferentiableOn.congr (f := fun s : ℂ ↦ (s - 1) ^ 2 * D2 q A s)
      (fun z hz ↦ (((differentiableAt_id.sub_const 1).pow 2).mul
        (differentiableAt_D2 A hz)).differentiableWithinAt)
      (fun z hz ↦ by simp only [F, mem_compl_iff, mem_singleton_iff] at hz ⊢; simp [hz])
  · rw [show F 1 = (ArithmeticFunction.moebius q : ℂ) / (q : ℂ) by simp [F]]
    refine (lemma_seven_D2_tendsto_sub_one_sq hA).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [mem_compl_iff, mem_singleton_iff] at hs
    simp [F, hs]

private lemma one_add_abs_rpow_mul_exp_neg_sq_le {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    (1 + |u|) ^ α * Real.exp (-u ^ 2) ≤ 2 ^ α * ((⌈α / 2⌉₊.factorial : ℝ)) := by
  set m : ℕ := ⌈α / 2⌉₊
  have hm_ge : α / 2 ≤ (m : ℝ) := Nat.le_ceil (α / 2)
  have hm_pos : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rcases le_or_gt |u| 1 with hu | hu
  · calc (1 + |u|) ^ α * Real.exp (-u ^ 2)
        ≤ (1 + 1) ^ α * 1 := mul_le_mul
          (Real.rpow_le_rpow (by positivity) (by linarith) hα)
          (Real.exp_le_one_iff.mpr (by nlinarith)) (by positivity) (by positivity)
      _ = 2 ^ α * 1 := by norm_num
      _ ≤ 2 ^ α * (m.factorial : ℝ) := mul_le_mul_of_nonneg_left hm_pos (by positivity)
  · have h1 : 1 + |u| ≤ 2 * |u| := by linarith
    have h2 : |u| ^ α ≤ (u ^ 2) ^ m := by
      have hsq : |u| ^ α = (u ^ 2) ^ (α / 2) := by
        rw [← sq_abs u, ← Real.rpow_natCast |u| 2, ← Real.rpow_mul (abs_nonneg u)]
        congr 1; push_cast; ring
      rw [hsq, ← Real.rpow_natCast (u ^ 2) m]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_abs u]) hm_ge
    have h3 : (u ^ 2) ^ m * Real.exp (-u ^ 2) ≤ (m.factorial : ℝ) := by
      have hpow := Real.pow_div_factorial_le_exp (u ^ 2) (sq_nonneg u) m
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hpow
      calc (u ^ 2) ^ m * Real.exp (-u ^ 2)
          ≤ (Real.exp (u ^ 2) * (m.factorial : ℝ)) * Real.exp (-u ^ 2) := by gcongr
        _ = (m.factorial : ℝ) * (Real.exp (u ^ 2) * Real.exp (-u ^ 2)) := by ring
        _ = (m.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc (1 + |u|) ^ α * Real.exp (-u ^ 2)
        ≤ (2 ^ α * |u| ^ α) * Real.exp (-u ^ 2) := by
          rw [← Real.mul_rpow zero_le_two (abs_nonneg u)]; gcongr
      _ ≤ 2 ^ α * ((u ^ 2) ^ m * Real.exp (-u ^ 2)) := by rw [mul_assoc]; gcongr
      _ ≤ 2 ^ α * (m.factorial : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)

/-! ### Geometric Phragmén–Lindelöf Interpolation with Polynomial Boundary Growth -/

private lemma phragmen_lindelof_strip_interp_general
    {F : ℂ → ℂ} {σ₁ σ₂ M₁ M₂ α₁ α₂ : ℝ}
    (hσ : σ₁ < σ₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hdiff : DiffContOnCl ℂ F (Complex.re ⁻¹' Set.Ioo σ₁ σ₂))
    (hord : ∃ A B : ℝ, F =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo σ₁ σ₂)]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)))
    (h₁ : ∀ t : ℝ, ‖F ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ M₁ * (1 + |t|) ^ α₁)
    (h₂ : ∀ t : ℝ, ‖F ((σ₂ : ℂ) + (t : ℂ) * I)‖ ≤ M₂ * (1 + |t|) ^ α₂) :
    ∀ s : ℂ, s.re ∈ Set.Icc σ₁ σ₂ →
      ‖F s‖ ≤
        Real.exp (max (σ₁ ^ 2) (σ₂ ^ 2)) *
          (2 ^ α₁ * ((⌈α₁ / 2⌉₊.factorial : ℝ)) * M₁) ^ (1 - (s.re - σ₁) / (σ₂ - σ₁)) *
          (2 ^ α₂ * ((⌈α₂ / 2⌉₊.factorial : ℝ)) * M₂) ^ ((s.re - σ₁) / (σ₂ - σ₁)) *
          (1 + |s.im|) ^
            (α₁ * (1 - (s.re - σ₁) / (σ₂ - σ₁)) + α₂ * ((s.re - σ₁) / (σ₂ - σ₁))) := by
  intro s hs
  set B : ℝ := max (σ₁ ^ 2) (σ₂ ^ 2)
  set K₁ : ℝ := 2 ^ α₁ * ((⌈α₁ / 2⌉₊.factorial : ℝ))
  set K₂ : ℝ := 2 ^ α₂ * ((⌈α₂ / 2⌉₊.factorial : ℝ))
  set t₀ : ℝ := s.im
  set R : ℝ := 1 + |t₀|
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (abs_nonneg t₀)
  have hR0 : 0 < R := by linarith
  have hσ_pos : 0 < σ₂ - σ₁ := sub_pos.mpr hσ
  have hK₁ : 0 < K₁ := by positivity
  have hK₂ : 0 < K₂ := by positivity
  let e : ℂ → ℂ := fun w ↦
    -((α₁ : ℂ) * ((σ₂ : ℂ) - w) + (α₂ : ℂ) * (w - (σ₁ : ℂ))) / ((σ₂ : ℂ) - (σ₁ : ℂ))
  let G : ℂ → ℂ := fun w ↦ F w * Complex.exp ((w - (t₀ : ℂ) * I) ^ 2) * (R : ℂ) ^ (e w)
  have he_diff : Differentiable ℂ e := by
    dsimp [e]
    exact ((((differentiable_const _).mul
      ((differentiable_const _).sub differentiable_id)).add
      ((differentiable_const _).mul (differentiable_id.sub_const _))).neg).div_const _
  have hG_diff : DiffContOnCl ℂ G (Complex.re ⁻¹' Set.Ioo σ₁ σ₂) := by
    have hmul : Differentiable ℂ
        (fun w : ℂ ↦ Complex.exp ((w - (t₀ : ℂ) * I) ^ 2) * (R : ℂ) ^ (e w)) :=
      (((differentiable_id.sub_const _).pow 2).cexp).mul
        (he_diff.const_cpow (Or.inl (ofReal_ne_zero.mpr hR0.ne')))
    have hGeq : G = fun w ↦ F w * (Complex.exp ((w - (t₀ : ℂ) * I) ^ 2) * (R : ℂ) ^ (e w)) := by
      funext w; dsimp [G]; ring
    rw [hGeq]
    exact ⟨hdiff.differentiableOn.mul hmul.differentiableOn,
      hdiff.continuousOn.mul hmul.continuous.continuousOn⟩
  have he_re : ∀ w : ℂ, (e w).re =
      -(α₁ * (1 - (w.re - σ₁) / (σ₂ - σ₁)) + α₂ * ((w.re - σ₁) / (σ₂ - σ₁))) := by
    intro w
    have hsub : ((σ₂ : ℂ) - (σ₁ : ℂ)) = ((σ₂ - σ₁ : ℝ) : ℂ) := by push_cast; rfl
    dsimp [e]
    rw [hsub, Complex.div_ofReal_re]
    simp only [neg_re, add_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, zero_mul, sub_zero]
    have hne : σ₂ - σ₁ ≠ 0 := hσ_pos.ne'
    field_simp [hne]; ring
  have hnorm_Rpow : ∀ w : ℂ, ‖(R : ℂ) ^ (e w)‖ =
      R ^ (-(α₁ * (1 - (w.re - σ₁) / (σ₂ - σ₁)) + α₂ * ((w.re - σ₁) / (σ₂ - σ₁)))) := fun w ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hR0, he_re]
  have hnorm_exp : ∀ w : ℂ,
      ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ = Real.exp (w.re ^ 2 - (w.im - t₀) ^ 2) := fun w ↦ by
    rw [Complex.norm_exp]; congr 1
    simp only [sq, mul_re, sub_re, sub_im, ofReal_re, mul_im, ofReal_im, I_re, I_im]; ring
  have hG_ord : ∃ A B₀ : ℝ, G =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo σ₁ σ₂)]
      (fun w ↦ Real.exp (B₀ * ‖w‖ ^ A)) := by
    obtain ⟨A, B₀, hF_bigO⟩ := hord
    refine ⟨A, B₀, Asymptotics.IsBigO.trans (g := F) ?_ hF_bigO⟩
    refine Asymptotics.IsBigO.of_bound (Real.exp B) ?_
    rw [Filter.eventually_inf_principal]
    refine Eventually.of_forall fun w hw ↦ ?_
    have hw' := Set.Ioo_subset_Icc_self hw
    have hre_sq : w.re ^ 2 ≤ B := by
      rcases le_total w.re 0 with hneg | hpos
      · exact (by nlinarith [hw'.1] : w.re ^ 2 ≤ σ₁ ^ 2).trans (le_max_left _ _)
      · exact (by nlinarith [hw'.2] : w.re ^ 2 ≤ σ₂ ^ 2).trans (le_max_right _ _)
    have hexp_bd : ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ ≤ Real.exp B := by
      rw [hnorm_exp]; exact Real.exp_le_exp.mpr (by linarith [sq_nonneg (w.im - t₀)])
    have hθ0 : 0 ≤ (w.re - σ₁) / (σ₂ - σ₁) := div_nonneg (by linarith [hw'.1]) hσ_pos.le
    have hθ1 : (w.re - σ₁) / (σ₂ - σ₁) ≤ 1 := (div_le_one hσ_pos).mpr (by linarith [hw'.2])
    have hR_bd : ‖(R : ℂ) ^ (e w)‖ ≤ 1 := by
      rw [hnorm_Rpow]; refine Real.rpow_le_one_of_one_le_of_nonpos hR1 ?_
      have hnonneg : 0 ≤ α₁ * (1 - (w.re - σ₁) / (σ₂ - σ₁)) +
          α₂ * ((w.re - σ₁) / (σ₂ - σ₁)) :=
        add_nonneg (mul_nonneg hα₁ (by linarith)) (mul_nonneg hα₂ hθ0)
      linarith
    dsimp [G]; rw [norm_mul, norm_mul]
    calc ‖F w‖ * ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ * ‖(R : ℂ) ^ (e w)‖
        ≤ ‖F w‖ * Real.exp B * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_bd (norm_nonneg _)) hR_bd
            (norm_nonneg _) (by positivity)
      _ = Real.exp B * ‖F w‖ := by ring
  have htri : ∀ y : ℝ, 1 + |y| ≤ R * (1 + |y - t₀|) := fun y ↦ by
    have h1 : |y| ≤ |t₀| + |y - t₀| := by simpa [sub_add_cancel] using abs_add_le t₀ (y - t₀)
    dsimp [R]; nlinarith [abs_nonneg t₀, abs_nonneg (y - t₀)]
  have hleft : ∀ w : ℂ, w.re = σ₁ → ‖G w‖ ≤ Real.exp B * (K₁ * M₁) := by
    intro w hw
    have hw_eq : w = (σ₁ : ℂ) + (w.im : ℂ) * I := by apply Complex.ext <;> simp [hw]
    have hFw : ‖F w‖ ≤ M₁ * (1 + |w.im|) ^ α₁ := by simpa [← hw_eq] using h₁ w.im
    have hexp_w : ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ ≤
        Real.exp B * Real.exp (-(w.im - t₀) ^ 2) := by
      rw [hnorm_exp, hw, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [le_max_left (σ₁ ^ 2) (σ₂ ^ 2)])
    have hR_w : ‖(R : ℂ) ^ (e w)‖ = R ^ (-α₁) := by
      rw [hnorm_Rpow, hw, sub_self, zero_div]; ring_nf
    have hpow_ratio : (1 + |w.im|) ^ α₁ * R ^ (-α₁) ≤ (1 + |w.im - t₀|) ^ α₁ := by
      rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hR0 α₁),
        ← Real.mul_rpow (by positivity) (by positivity), mul_comm (1 + |w.im - t₀|)]
      exact Real.rpow_le_rpow (by positivity) (htri w.im) hα₁
    dsimp [G]; rw [norm_mul, norm_mul, hR_w]
    calc ‖F w‖ * ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ * R ^ (-α₁)
        ≤ (M₁ * (1 + |w.im|) ^ α₁) * (Real.exp B * Real.exp (-(w.im - t₀) ^ 2)) * R ^ (-α₁) := by
          gcongr
      _ = Real.exp B * M₁ * (((1 + |w.im|) ^ α₁ * R ^ (-α₁)) * Real.exp (-(w.im - t₀) ^ 2)) := by
          ring
      _ ≤ Real.exp B * M₁ * ((1 + |w.im - t₀|) ^ α₁ * Real.exp (-(w.im - t₀) ^ 2)) := by gcongr
      _ ≤ Real.exp B * M₁ * K₁ := by gcongr; exact one_add_abs_rpow_mul_exp_neg_sq_le hα₁ _
      _ = Real.exp B * (K₁ * M₁) := by ring
  have hright : ∀ w : ℂ, w.re = σ₂ → ‖G w‖ ≤ Real.exp B * (K₂ * M₂) := by
    intro w hw
    have hw_eq : w = (σ₂ : ℂ) + (w.im : ℂ) * I := by apply Complex.ext <;> simp [hw]
    have hFw : ‖F w‖ ≤ M₂ * (1 + |w.im|) ^ α₂ := by simpa [← hw_eq] using h₂ w.im
    have hexp_w : ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ ≤
        Real.exp B * Real.exp (-(w.im - t₀) ^ 2) := by
      rw [hnorm_exp, hw, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [le_max_right (σ₁ ^ 2) (σ₂ ^ 2)])
    have hR_w : ‖(R : ℂ) ^ (e w)‖ = R ^ (-α₂) := by
      rw [hnorm_Rpow, hw, div_self hσ_pos.ne']; ring_nf
    have hpow_ratio : (1 + |w.im|) ^ α₂ * R ^ (-α₂) ≤ (1 + |w.im - t₀|) ^ α₂ := by
      rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hR0 α₂),
        ← Real.mul_rpow (by positivity) (by positivity), mul_comm (1 + |w.im - t₀|)]
      exact Real.rpow_le_rpow (by positivity) (htri w.im) hα₂
    dsimp [G]; rw [norm_mul, norm_mul, hR_w]
    calc ‖F w‖ * ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ * R ^ (-α₂)
        ≤ (M₂ * (1 + |w.im|) ^ α₂) * (Real.exp B * Real.exp (-(w.im - t₀) ^ 2)) * R ^ (-α₂) := by
          gcongr
      _ = Real.exp B * M₂ * (((1 + |w.im|) ^ α₂ * R ^ (-α₂)) * Real.exp (-(w.im - t₀) ^ 2)) := by
          ring
      _ ≤ Real.exp B * M₂ * ((1 + |w.im - t₀|) ^ α₂ * Real.exp (-(w.im - t₀) ^ 2)) := by gcongr
      _ ≤ Real.exp B * M₂ * K₂ := by gcongr; exact one_add_abs_rpow_mul_exp_neg_sq_le hα₂ _
      _ = Real.exp B * (K₂ * M₂) := by ring
  have hinterp := TauCeti.PhragmenLindelof.norm_le_interp_of_isBigO_exp_rpow
    hσ hG_diff hG_ord hleft hright hs
  set θ : ℝ := (s.re - σ₁) / (σ₂ - σ₁)
  have hrhs_eq :
      (Real.exp B * (K₁ * M₁)) ^ (1 - θ) * (Real.exp B * (K₂ * M₂)) ^ θ =
        Real.exp B * (K₁ * M₁) ^ (1 - θ) * (K₂ * M₂) ^ θ := by
    rw [Real.mul_rpow (Real.exp_pos B).le (by positivity),
      Real.mul_rpow (Real.exp_pos B).le (by positivity)]
    have hexp_comb : Real.exp B ^ (1 - θ) * Real.exp B ^ θ = Real.exp B := by
      rw [← Real.rpow_add (Real.exp_pos B), sub_add_cancel, Real.rpow_one]
    calc Real.exp B ^ (1 - θ) * (K₁ * M₁) ^ (1 - θ) * (Real.exp B ^ θ * (K₂ * M₂) ^ θ)
        = (Real.exp B ^ (1 - θ) * Real.exp B ^ θ) * (K₁ * M₁) ^ (1 - θ) * (K₂ * M₂) ^ θ := by
          ring
      _ = Real.exp B * (K₁ * M₁) ^ (1 - θ) * (K₂ * M₂) ^ θ := by rw [hexp_comb]
  rw [hrhs_eq] at hinterp
  have hexp_s : 1 ≤ ‖Complex.exp ((s - (t₀ : ℂ) * I) ^ 2)‖ := by
    rw [hnorm_exp]; dsimp [t₀]
    rw [sub_self, zero_pow two_ne_zero, sub_zero, Real.one_le_exp_iff]
    exact sq_nonneg s.re
  have hR_s : ‖(R : ℂ) ^ (e s)‖ = (1 + |s.im|) ^ (-(α₁ * (1 - θ) + α₂ * θ)) := by
    rw [hnorm_Rpow]
  dsimp [G] at hinterp
  rw [norm_mul, norm_mul, hR_s] at hinterp
  have hF_mul :
      ‖F s‖ * (1 + |s.im|) ^ (-(α₁ * (1 - θ) + α₂ * θ)) ≤
        Real.exp B * (K₁ * M₁) ^ (1 - θ) * (K₂ * M₂) ^ θ :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) hexp_s)
      (Real.rpow_nonneg (by positivity) _)).trans hinterp
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + |s.im|), ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)] at hF_mul
  exact hF_mul

/-! ## 1. Counterexamples Refuting the Preprint's Lemma 9 Decay Claim -/

private lemma not_exists_critical_line_decay_of_right_lower
    {q : ℕ} [NeZero q] {A : ZMod q} (hA : IsUnit A)
    {σ₀ c₀ : ℝ} (hσ₀ : (1 : ℝ) < σ₀) (hc₀ : 0 < c₀)
    (hlo : ∀ t : ℝ, c₀ ≤ ‖D2 q A ((σ₀ : ℂ) + (t : ℂ) * I)‖)
    {B : ℝ} (hB : 0 < B) :
    ¬ ∃ C : ℝ, ∀ t : ℝ,
        ‖D2 q A ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ (-B) := by
  rintro ⟨C, hC_bd⟩
  have hC_nn : 0 ≤ C := by
    have h0 := hC_bd 0
    simp only [abs_zero, add_zero, Real.one_rpow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  set σ₁ : ℝ := 1 / 2
  set σ₂ : ℝ := σ₀ + 1
  have hσ12 : σ₁ < σ₂ := by dsimp [σ₁, σ₂]; linarith
  have hσ₀_mem : σ₀ ∈ Set.Icc σ₁ σ₂ := ⟨by dsimp [σ₁]; linarith, by dsimp [σ₂]; linarith⟩
  let F : ℂ → ℂ := Function.update (fun s : ℂ ↦ (s - 1) ^ 2 * D2 q A s) 1
    ((ArithmeticFunction.moebius q : ℂ) / (q : ℂ))
  have hF_diff : Differentiable ℂ F := differentiable_update_sub_one_sq_mul_D2 hA
  have hF_ord : TauCeti.IsFiniteOrder F := isFiniteOrder_update_sub_one_sq_mul_D2 hA
  have hD2_right : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, ‖D2 q A ((σ₂ : ℂ) + (t : ℂ) * I)‖ ≤ M := by
    have hσ₂ : 1 < σ₂ := by dsimp [σ₂]; linarith
    set M : ℝ := (q : ℝ) * (1 + 1 / (σ₂ - 1)) ^ 2 + 1
    refine ⟨M, by positivity, fun t ↦ ?_⟩
    have hA_eq : A = ((A.val : ℤ) : ZMod q) := by simp
    have hre : 1 < ((σ₂ : ℂ) + (t : ℂ) * I).re := by simp [hσ₂]
    rw [hA_eq, D2_eq_tsum_of_one_lt_re (A.val : ℤ) hre]
    have hnorm_term : ∀ n : ℕ,
        ‖((n.divisors.card : ℂ) * Int.kloostermanSum 1 ((n : ℤ) * (A.val : ℤ)) q) /
            (n : ℂ) ^ ((σ₂ : ℂ) + (t : ℂ) * I)‖ ≤
          (q : ℝ) * ((n.divisors.card : ℝ) / (n : ℝ) ^ σ₂) := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp
      · rw [norm_div, norm_mul, Complex.norm_natCast, norm_natCast_cpow hn]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        have hK : ‖Int.kloostermanSum 1 ((n : ℤ) * (A.val : ℤ)) q‖ ≤ (q : ℝ) :=
          Int.norm_kloostermanSum_le _ _ q
        calc (n.divisors.card : ℝ) * ‖Int.kloostermanSum 1 ((n : ℤ) * (A.val : ℤ)) q‖ /
              (n : ℝ) ^ σ₂
            ≤ (n.divisors.card : ℝ) * (q : ℝ) / (n : ℝ) ^ σ₂ :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _))
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = (q : ℝ) * ((n.divisors.card : ℝ) / (n : ℝ) ^ σ₂) := by ring
    have hsumm : Summable (fun n : ℕ ↦
        ‖((n.divisors.card : ℂ) * Int.kloostermanSum 1 ((n : ℤ) * (A.val : ℤ)) q) /
            (n : ℂ) ^ ((σ₂ : ℂ) + (t : ℂ) * I)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_term
        ((summable_divisors_card_div_rpow hσ₂).mul_left (q : ℝ))
    calc ‖∑' n : ℕ, ((n.divisors.card : ℂ) * Int.kloostermanSum 1 ((n : ℤ) * (A.val : ℤ)) q) /
            (n : ℂ) ^ ((σ₂ : ℂ) + (t : ℂ) * I)‖
        ≤ ∑' n : ℕ, ‖((n.divisors.card : ℂ) * Int.kloostermanSum 1 ((n : ℤ) * (A.val : ℤ)) q) /
            (n : ℂ) ^ ((σ₂ : ℂ) + (t : ℂ) * I)‖ := norm_tsum_le_tsum_norm hsumm
      _ ≤ ∑' n : ℕ, (q : ℝ) * ((n.divisors.card : ℝ) / (n : ℝ) ^ σ₂) :=
          Summable.tsum_le_tsum hnorm_term hsumm
            ((summable_divisors_card_div_rpow hσ₂).mul_left (q : ℝ))
      _ = (q : ℝ) * ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ σ₂ := tsum_mul_left
      _ ≤ (q : ℝ) * (1 + 1 / (σ₂ - 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left (tsum_divisors_card_div_rpow_le hσ₂) (Nat.cast_nonneg q)
      _ ≤ M := le_add_of_nonneg_right zero_le_one
  obtain ⟨M_r, hM_r_pos, hM_r⟩ := hD2_right
  set β : ℝ := min B 1
  have hβ_pos : 0 < β := lt_min hB zero_lt_one
  have hβ_le_B : β ≤ B := min_le_left B 1
  have hβ_le_one : β ≤ 1 := min_le_right B 1
  have hF_left : ∀ t : ℝ, ‖F ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ (C + 1) * (1 + |t|) ^ (2 - β) := by
    intro t
    have hne1 : ((σ₁ : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp [σ₁] at hre
    have hFval : F ((σ₁ : ℂ) + (t : ℂ) * I) =
        (((σ₁ : ℂ) + (t : ℂ) * I) - 1) ^ 2 * D2 q A ((σ₁ : ℂ) + (t : ℂ) * I) := by
      simp [F, Function.update_of_ne hne1]
    rw [hFval, norm_mul, norm_pow]
    have hnorm_sub : ‖((σ₁ : ℂ) + (t : ℂ) * I) - 1‖ ≤ 1 + |t| := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (((σ₁ : ℂ) + (t : ℂ) * I) - 1)
      have hre_eq : (((σ₁ : ℂ) + (t : ℂ) * I) - 1).re = -(1 / 2 : ℝ) := by simp [σ₁]; norm_num
      have him_eq : (((σ₁ : ℂ) + (t : ℂ) * I) - 1).im = t := by simp
      rw [hre_eq, him_eq] at h1
      have : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      linarith
    have hD2_bd : ‖D2 q A ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ (-β) := by
      have h1 : ‖D2 q A ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ (-B) := hC_bd t
      have hcast : (σ₁ : ℂ) = (1 / 2 : ℂ) := by simp [σ₁]
      rw [hcast]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg t)) (by linarith))
        hC_nn)
    have hRpos : 0 < 1 + |t| := by positivity
    calc ‖((σ₁ : ℂ) + (t : ℂ) * I) - 1‖ ^ 2 * ‖D2 q A ((σ₁ : ℂ) + (t : ℂ) * I)‖
        ≤ (1 + |t|) ^ 2 * (C * (1 + |t|) ^ (-β)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm_sub 2) hD2_bd
            (norm_nonneg _) (by positivity)
      _ = C * ((1 + |t|) ^ (2 : ℝ) * (1 + |t|) ^ (-β)) := by rw [Real.rpow_two]; ring
      _ = C * (1 + |t|) ^ (2 - β) := by rw [← Real.rpow_add hRpos, sub_eq_add_neg]
      _ ≤ (C + 1) * (1 + |t|) ^ (2 - β) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hRpos.le _)
  have hF_right : ∀ t : ℝ, ‖F ((σ₂ : ℂ) + (t : ℂ) * I)‖ ≤
      ((σ₂ + 1) ^ 2 * M_r) * (1 + |t|) ^ (2 : ℝ) := by
    intro t
    have hne1 : ((σ₂ : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp [σ₂] at hre
      linarith
    have hFval : F ((σ₂ : ℂ) + (t : ℂ) * I) =
        (((σ₂ : ℂ) + (t : ℂ) * I) - 1) ^ 2 * D2 q A ((σ₂ : ℂ) + (t : ℂ) * I) := by
      simp [F, Function.update_of_ne hne1]
    rw [hFval, norm_mul, norm_pow]
    have hnorm_sub : ‖((σ₂ : ℂ) + (t : ℂ) * I) - 1‖ ≤ (σ₂ + 1) * (1 + |t|) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (((σ₂ : ℂ) + (t : ℂ) * I) - 1)
      have hre_eq : (((σ₂ : ℂ) + (t : ℂ) * I) - 1).re = σ₂ - 1 := by simp
      have him_eq : (((σ₂ : ℂ) + (t : ℂ) * I) - 1).im = t := by simp
      rw [hre_eq, him_eq, abs_of_pos (by dsimp [σ₂]; linarith)] at h1
      nlinarith [abs_nonneg t]
    calc ‖((σ₂ : ℂ) + (t : ℂ) * I) - 1‖ ^ 2 * ‖D2 q A ((σ₂ : ℂ) + (t : ℂ) * I)‖
        ≤ ((σ₂ + 1) * (1 + |t|)) ^ 2 * M_r :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm_sub 2) (hM_r t)
            (norm_nonneg _) (by positivity)
      _ = ((σ₂ + 1) ^ 2 * M_r) * (1 + |t|) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
  have hF_bigO : ∃ A₀ B₀ : ℝ,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo σ₁ σ₂)]
        (fun w ↦ Real.exp (B₀ * ‖w‖ ^ A₀)) := by
    obtain ⟨A₀, hA₀⟩ := TauCeti.isFiniteOrder_def.mp hF_ord
    refine ⟨A₀ + 1, 1, ?_⟩
    simpa only [one_mul] using (hA₀.isBigO (by linarith : A₀ < A₀ + 1)).mono inf_le_left
  have hstrip := phragmen_lindelof_strip_interp_general
    hσ12 (by positivity : 0 < C + 1) (by positivity : 0 < (σ₂ + 1) ^ 2 * M_r)
    (by linarith : 0 ≤ 2 - β) (by norm_num : (0 : ℝ) ≤ 2)
    hF_diff.diffContOnCl hF_bigO hF_left hF_right
  set θ : ℝ := (σ₀ - σ₁) / (σ₂ - σ₁)
  set K_tot : ℝ :=
    Real.exp (max (σ₁ ^ 2) (σ₂ ^ 2)) *
      (2 ^ (2 - β) * ((⌈(2 - β) / 2⌉₊.factorial : ℝ)) * (C + 1)) ^ (1 - θ) *
      (2 ^ (2 : ℝ) * ((⌈(2 : ℝ) / 2⌉₊.factorial : ℝ)) * ((σ₂ + 1) ^ 2 * M_r)) ^ θ
  set δ : ℝ := β * (1 - θ)
  have hθ_lt_one : θ < 1 := (div_lt_one (sub_pos.mpr hσ12)).mpr (by dsimp [σ₂]; linarith only)
  have hδ_pos : 0 < δ := mul_pos hβ_pos (sub_pos.mpr hθ_lt_one)
  have hexp_eq : (2 - β) * (1 - θ) + 2 * θ = 2 - δ := by dsimp [δ]; ring
  have hK_pos : 0 < K_tot := by positivity
  set t : ℝ := max 1 ((4 * K_tot / c₀ + 1) ^ (1 / δ))
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hR_ge : (4 * K_tot / c₀ + 1) ^ (1 / δ) ≤ 1 + |t| := by
    rw [abs_of_pos ht_pos]
    exact (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hpow_gt : 4 * K_tot / c₀ < (1 + |t|) ^ δ := by
    have hbase : 0 ≤ 4 * K_tot / c₀ + 1 := by positivity
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hR_ge hδ_pos.le
    rw [← Real.rpow_mul hbase, one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at hr
    exact lt_of_lt_of_le (lt_add_one _) hr
  have hup := hstrip ((σ₀ : ℂ) + (t : ℂ) * I) (by simpa using hσ₀_mem)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hup
  change ‖F ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ K_tot * (1 + |t|) ^ ((2 - β) * (1 - θ) + 2 * θ) at hup
  rw [hexp_eq] at hup
  have hne1 : ((σ₀ : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
    linarith only [hre, hσ₀]
  have hFval : F ((σ₀ : ℂ) + (t : ℂ) * I) =
      (((σ₀ : ℂ) + (t : ℂ) * I) - 1) ^ 2 * D2 q A ((σ₀ : ℂ) + (t : ℂ) * I) := by
    simp [F, Function.update_of_ne hne1]
  have hnorm_sub_lo : (1 + |t|) / 2 ≤ ‖((σ₀ : ℂ) + (t : ℂ) * I) - 1‖ := by
    have him : |t| ≤ ‖((σ₀ : ℂ) + (t : ℂ) * I) - 1‖ := by
      simpa using Complex.abs_im_le_norm (((σ₀ : ℂ) + (t : ℂ) * I) - 1)
    rw [abs_of_pos ht_pos] at him ⊢
    linarith only [him, ht1]
  have hlow : (c₀ / 4) * (1 + |t|) ^ (2 : ℝ) ≤ ‖F ((σ₀ : ℂ) + (t : ℂ) * I)‖ := by
    rw [hFval, norm_mul, norm_pow]
    calc (c₀ / 4) * (1 + |t|) ^ (2 : ℝ)
        = ((1 + |t|) / 2) ^ 2 * c₀ := by rw [Real.rpow_two]; ring
      _ ≤ ‖((σ₀ : ℂ) + (t : ℂ) * I) - 1‖ ^ 2 * ‖D2 q A ((σ₀ : ℂ) + (t : ℂ) * I)‖ :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hnorm_sub_lo 2) (hlo t) hc₀.le
            (sq_nonneg _)
  have hcomb : (c₀ / 4) * (1 + |t|) ^ (2 : ℝ) ≤ K_tot * (1 + |t|) ^ (2 - δ) := hlow.trans hup
  have hRpos : 0 < 1 + |t| := by positivity
  have hsplit : (1 + |t|) ^ (2 : ℝ) = (1 + |t|) ^ δ * (1 + |t|) ^ (2 - δ) := by
    rw [← Real.rpow_add hRpos]; congr 1; ring
  rw [hsplit] at hcomb
  have hpos_pow : 0 < (1 + |t|) ^ (2 - δ) := Real.rpow_pos_of_pos hRpos _
  have hcomb' : (c₀ / 4) * (1 + |t|) ^ δ * (1 + |t|) ^ (2 - δ) ≤ K_tot * (1 + |t|) ^ (2 - δ) := by
    rwa [mul_assoc]
  have hcancel : (c₀ / 4) * (1 + |t|) ^ δ ≤ K_tot :=
    le_of_mul_le_mul_right hcomb' hpos_pow
  have hcontr : K_tot < (c₀ / 4) * (1 + |t|) ^ δ := by
    have h1 := mul_lt_mul_of_pos_left hpow_gt (by positivity : 0 < c₀ / 4)
    have h2 : (c₀ / 4) * (4 * K_tot / c₀) = K_tot := by field_simp [hc₀.ne']
    rwa [h2] at h1
  exact not_lt_of_ge hcancel hcontr

/-- **Counterexample to the preprint's Lemma 9 at $q = 1, A = 1$**: on the critical line
$s = \frac{1}{2} + it$, $D_2(s; 1, 1) = \zeta(s)^2$ does not satisfy
$\|D_2(\frac{1}{2} + it; 1, 1)\| \le C (1 + |t|)^{-B}$ for any $B > 0$ and $C \in \mathbb{R}$. -/
theorem lemma_nine_paper_counterexample_one {B : ℝ} (hB : 0 < B) :
    ¬ ∃ C : ℝ, ∀ t : ℝ,
      ‖D2 1 (1 : ZMod 1) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ (-B) := by
  refine not_exists_critical_line_decay_of_right_lower (q := 1) (A := (1 : ZMod 1)) isUnit_one
    (σ₀ := 2) (c₀ := 1 / 16) (by norm_num) (by norm_num) (fun t ↦ ?_) hB
  rw [D2_modOne, norm_pow, show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num]
  have hre : (2 : ℝ) ≤ ((2 : ℂ) + (t : ℂ) * I).re := by simp
  have h1 := RiemannZeta.one_fourth_le_norm_riemannZeta_of_two_le_re hre
  nlinarith

private lemma kloostermanSum_one_one_three :
    Int.kloostermanSum 1 1 3 = -1 := by
  rw [Int.kloostermanSum_eq_sum]
  have huniv : (Finset.univ : Finset (ZMod 3)ˣ) = {1, -1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (1 : (ZMod 3)ˣ) ≠ -1)]
  have h1 : (1 : ℤ) * ((1 : (ZMod 3)ˣ) : ZMod 3) +
      (1 : ℤ) * (((1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3) = (2 : ZMod 3) := by decide
  have h2 : (1 : ℤ) * (((-1 : (ZMod 3)ˣ)) : ZMod 3) +
      (1 : ℤ) * ((((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ)) : ZMod 3) = (1 : ZMod 3) := by decide
  rw [h1, h2]
  have htot := ZMod.sum_stdExpChar_mul 3 (1 : ZMod 3)
  simp only [one_mul, one_ne_zero, ↓reduceIte] at htot
  have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv3, Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
    Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2), ZMod.stdExpChar_zero] at htot
  linear_combination htot

/-- **Counterexample to the preprint's Lemma 9 at the odd prime $q = 3, A = 1$**: satisfying every
standing assumption of the paper ($q$ odd prime, $(A, q) = 1$), $D_2(\frac{1}{2} + it; 3, 1)$ does
not satisfy $\|D_2(\frac{1}{2} + it; 3, 1)\| \le C (1 + |t|)^{-B}$ for any $B > 0$ and
$C \in \mathbb{R}$. -/
theorem lemma_nine_paper_counterexample_prime {B : ℝ} (hB : 0 < B) :
    ¬ ∃ C : ℝ, ∀ t : ℝ,
      ‖D2 3 (1 : ZMod 3) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ (-B) := by
  refine not_exists_critical_line_decay_of_right_lower (q := 3) (A := (1 : ZMod 3)) isUnit_one
    (σ₀ := 6) (c₀ := 3 / 25) (by norm_num) (by norm_num) (fun t ↦ ?_) hB
  set s : ℂ := ((6 : ℝ) : ℂ) + (t : ℂ) * I
  have hs_re : s.re = 6 := by simp [s]
  have hs1 : 1 < s.re := by linarith
  have h1cast : (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) := by simp
  rw [h1cast, D2_eq_tsum_of_one_lt_re (q := 3) (A := 1) hs1]
  let f : ℕ → ℂ := fun n ↦
    ((n.divisors.card : ℂ) * Int.kloostermanSum 1 ((n : ℤ) * 1) 3) / (n : ℂ) ^ s
  have hf_bd : ∀ n : ℕ, ‖f n‖ ≤ 2 * ((n.divisors.card : ℝ) / (n : ℝ) ^ (6 : ℝ)) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [f]
    · dsimp [f]
      rw [norm_div, norm_mul, Complex.norm_natCast, norm_natCast_cpow hn, hs_re]
      have hK : ‖Int.kloostermanSum 1 ((n : ℤ) * 1) 3‖ ≤ 2 := by
        have h := Int.norm_kloostermanSum_le_totient 1 ((n : ℤ) * 1) 3
        have htot : (Nat.totient 3 : ℝ) = 2 := by norm_num [Nat.totient_prime Nat.prime_three]
        rwa [htot] at h
      calc (n.divisors.card : ℝ) * ‖Int.kloostermanSum 1 ((n : ℤ) * 1) 3‖ / (n : ℝ) ^ (6 : ℝ)
          ≤ (n.divisors.card : ℝ) * 2 / (n : ℝ) ^ (6 : ℝ) := by gcongr
        _ = 2 * ((n.divisors.card : ℝ) / (n : ℝ) ^ (6 : ℝ)) := by ring
  have hsumm_real : Summable (fun n : ℕ ↦ (n.divisors.card : ℝ) / (n : ℝ) ^ (6 : ℝ)) :=
    summable_divisors_card_div_rpow (by norm_num)
  have hsumm_norm : Summable (fun n : ℕ ↦ ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf_bd (hsumm_real.mul_left 2)
  have hsumm_f : Summable f := hsumm_norm.of_norm
  have hsplit : ∑' n : ℕ, f n = f 1 + ∑' n : ℕ, if n = 1 then (0 : ℂ) else f n :=
    hsumm_f.tsum_eq_add_tsum_ite 1
  have hnorm_f1 : ‖f 1‖ = 1 := by
    dsimp [f]
    simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, one_mul,
      kloostermanSum_one_one_three, Complex.one_cpow, div_one, norm_neg, norm_one]
  have htail_norm :
      ‖∑' n : ℕ, if n = 1 then (0 : ℂ) else f n‖ ≤ 22 / 25 := by
    let g : ℕ → ℝ := fun n ↦ if n = 1 then 0 else (n.divisors.card : ℝ) / (n : ℝ) ^ (6 : ℝ)
    have hg_summ : Summable g := by
      refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hsumm_real
      · dsimp [g]; split_ifs <;> positivity
      · dsimp [g]; split_ifs
        · positivity
        · exact le_rfl
    have hite_bd : ∀ n : ℕ, ‖if n = 1 then (0 : ℂ) else f n‖ ≤ 2 * g n := fun n ↦ by
      dsimp [g]; split_ifs
      · simp
      · exact hf_bd n
    have hite_summ : Summable (fun n : ℕ ↦ ‖if n = 1 then (0 : ℂ) else f n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hite_bd (hg_summ.mul_left 2)
    have hsum_real_split := hsumm_real.tsum_eq_add_tsum_ite 1
    have hterm1 : ((1 : ℕ).divisors.card : ℝ) / ((1 : ℕ) : ℝ) ^ (6 : ℝ) = 1 := by simp
    have hg_tsum : ∑' n : ℕ, g n ≤ 11 / 25 := by
      have htot := tsum_divisors_card_div_rpow_le (σ := 6) (by norm_num)
      have htot' : (1 + 1 / ((6 : ℝ) - 1)) ^ 2 = 36 / 25 := by norm_num
      rw [htot'] at htot
      rw [hterm1] at hsum_real_split
      have hsum_eq : ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ (6 : ℝ) = 1 + ∑' n : ℕ, g n :=
        hsum_real_split
      linarith
    calc ‖∑' n : ℕ, if n = 1 then (0 : ℂ) else f n‖
        ≤ ∑' n : ℕ, ‖if n = 1 then (0 : ℂ) else f n‖ := norm_tsum_le_tsum_norm hite_summ
      _ ≤ ∑' n : ℕ, 2 * g n := Summable.tsum_le_tsum hite_bd hite_summ (hg_summ.mul_left 2)
      _ = 2 * ∑' n : ℕ, g n := tsum_mul_left
      _ ≤ 2 * (11 / 25) := by linarith
      _ = 22 / 25 := by norm_num
  change (3 / 25 : ℝ) ≤ ‖∑' n : ℕ, f n‖
  rw [hsplit]
  have hrev := norm_sub_norm_le (f 1) (-(∑' n : ℕ, if n = 1 then (0 : ℂ) else f n))
  rw [sub_neg_eq_add, norm_neg, hnorm_f1] at hrev
  linarith

/-! ## 2. Vertical-Line Bounds for $D_2(s; q, A)$ -/

/-- **Right vertical-line bound for $D_2(s; q, A)$**: for every $\varepsilon > 0$, there exists
$C > 0$ such that for all $q \ge 1$, $A \in \mathbb{Z}$, and $t \in \mathbb{R}$,
$\|D_2(1 + \varepsilon + it; q, A)\| \le C\, q^{1/2 + \varepsilon}$. -/
theorem norm_D2_right_line_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (q : ℕ) [NeZero q] (A : ℤ) (t : ℝ),
      ‖D2 q (A : ZMod q) (((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (q : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C_d, hC_d_pos, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε
  set S : ℝ := (1 + 1 / ε) ^ 2
  refine ⟨C_d * S, by positivity, fun q _ A t ↦ ?_⟩
  set s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * I
  have hs_re : s.re = 1 + ε := by simp [s]
  have hs1 : 1 < s.re := by linarith
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  rw [D2_eq_tsum_of_one_lt_re A hs1]
  have hK_bd : ∀ n : ℕ,
      ‖Int.kloostermanSum 1 ((n : ℤ) * A) q‖ ≤ C_d * (q : ℝ) ^ (1 / 2 + ε) := by
    intro n
    have hweil := Int.norm_kloostermanSum_le_card_divisors hq1 1 ((n : ℤ) * A)
    have hgcd : Nat.gcd (Int.gcd 1 ((n : ℤ) * A)) q = 1 := by
      have h1 : Int.gcd 1 ((n : ℤ) * A) = 1 := by simp [Int.gcd]
      rw [h1, Nat.gcd_one_left]
    rw [hgcd, Nat.cast_one, Real.sqrt_one, mul_one, Real.sqrt_eq_rpow] at hweil
    calc ‖Int.kloostermanSum 1 ((n : ℤ) * A) q‖
        ≤ (q.divisors.card : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := hweil
      _ ≤ (C_d * (q : ℝ) ^ ε) * (q : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (hdiv q) (Real.rpow_nonneg hq_pos.le _)
      _ = C_d * ((q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ ε) := by ring
      _ = C_d * (q : ℝ) ^ (1 / 2 + ε) := by rw [← Real.rpow_add hq_pos]
  have hterm_bd : ∀ n : ℕ,
      ‖((n.divisors.card : ℂ) * Int.kloostermanSum 1 ((n : ℤ) * A) q) / (n : ℂ) ^ s‖ ≤
        (C_d * (q : ℝ) ^ (1 / 2 + ε)) * ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · rw [norm_div, norm_mul, Complex.norm_natCast, norm_natCast_cpow hn, hs_re]
      calc (n.divisors.card : ℝ) * ‖Int.kloostermanSum 1 ((n : ℤ) * A) q‖ / (n : ℝ) ^ (1 + ε)
          ≤ (n.divisors.card : ℝ) * (C_d * (q : ℝ) ^ (1 / 2 + ε)) / (n : ℝ) ^ (1 + ε) := by
            gcongr; exact hK_bd n
        _ = (C_d * (q : ℝ) ^ (1 / 2 + ε)) * ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) := by
            ring
  have hsumm_real : Summable (fun n : ℕ ↦ (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) :=
    summable_divisors_card_div_rpow (by linarith)
  have hsumm_norm : Summable (fun n : ℕ ↦
      ‖((n.divisors.card : ℂ) * Int.kloostermanSum 1 ((n : ℤ) * A) q) / (n : ℂ) ^ s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd (hsumm_real.mul_left _)
  calc ‖∑' n : ℕ, ((n.divisors.card : ℂ) * Int.kloostermanSum 1 ((n : ℤ) * A) q) /
          (n : ℂ) ^ s‖
      ≤ ∑' n : ℕ, ‖((n.divisors.card : ℂ) * Int.kloostermanSum 1 ((n : ℤ) * A) q) /
          (n : ℂ) ^ s‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' n : ℕ, (C_d * (q : ℝ) ^ (1 / 2 + ε)) * ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) :=
        Summable.tsum_le_tsum hterm_bd hsumm_norm (hsumm_real.mul_left _)
    _ = (C_d * (q : ℝ) ^ (1 / 2 + ε)) * ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) :=
        tsum_mul_left
    _ ≤ (C_d * (q : ℝ) ^ (1 / 2 + ε)) * S := by
        have hts := tsum_divisors_card_div_rpow_le (σ := 1 + ε) (by linarith)
        rw [show (1 + ε) - 1 = ε by ring] at hts
        exact mul_le_mul_of_nonneg_left hts (by positivity)
    _ = C_d * S * (q : ℝ) ^ (1 / 2 + ε) := by ring

private lemma norm_tsum_congr_divisors_le {d : ℕ} (B : ZMod d) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖∑' n : ℕ, if (n : ZMod d) = B then
        (n.divisors.card : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) else 0‖ ≤
      (1 + 1 / (σ - 1)) ^ 2 := by
  have hsumm_real : Summable (fun n : ℕ ↦ (n.divisors.card : ℝ) / (n : ℝ) ^ σ) :=
    summable_divisors_card_div_rpow hσ
  have hterm : ∀ n : ℕ,
      ‖if (n : ZMod d) = B then
          (n.divisors.card : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) else 0‖ ≤
        (n.divisors.card : ℝ) / (n : ℝ) ^ σ := by
    intro n
    split_ifs
    · by_cases hn : n = 0
      · subst hn; simp
      · rw [norm_div, Complex.norm_natCast, norm_natCast_cpow hn]; simp
    · rw [norm_zero]; positivity
  have hsumm_norm : Summable (fun n : ℕ ↦
      ‖if (n : ZMod d) = B then
          (n.divisors.card : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) else 0‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsumm_real
  calc ‖∑' n : ℕ, if (n : ZMod d) = B then
          (n.divisors.card : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) else 0‖
      ≤ ∑' n : ℕ, ‖if (n : ZMod d) = B then
          (n.divisors.card : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) else 0‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ σ :=
        Summable.tsum_le_tsum hterm hsumm_norm hsumm_real
    _ ≤ (1 + 1 / (σ - 1)) ^ 2 := tsum_divisors_card_div_rpow_le hσ

private lemma exists_norm_estermannG_sq_mul_exp_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℝ,
      ‖LSeries.estermannG (((-ε : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2 * Real.exp (Real.pi * |t|) ≤
        C * (1 + |t|) ^ (1 + 2 * ε) := by
  obtain ⟨_, c₂, _, hc₂, hstir⟩ :=
    RiemannZeta.exists_stirling_bounds_on_strip (B := 1 + ε) (by linarith)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set C : ℝ := ((2 * Real.pi) ^ (-(1 + ε)) * c₂) ^ 2
  refine ⟨C, by positivity, fun t ↦ ?_⟩
  set s : ℂ := ((-ε : ℝ) : ℂ) + (t : ℂ) * I
  have h1s_re : (1 - s).re = 1 + ε := by simp [s]
  have h1s_im : |(1 - s).im| = |t| := by simp [s]
  have hG_norm : ‖LSeries.estermannG s‖ =
      (2 * Real.pi) ^ (-(1 + ε)) * ‖Complex.Gamma (1 - s)‖ := by
    rw [LSeries.estermannG_def, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos]
    congr 2; simp [s]; ring
  have hG_bd : ‖Complex.Gamma (1 - s)‖ ≤
      c₂ * (1 + |t|) ^ (1 / 2 + ε) * Real.exp (-Real.pi * |t| / 2) := by
    have hst := (hstir (1 - s) (by linarith) (by linarith)).2
    rw [h1s_re, h1s_im] at hst
    rwa [show (1 + ε) - 1 / 2 = 1 / 2 + ε by ring] at hst
  rw [hG_norm]
  have hexp_cancel : Real.exp (-Real.pi * |t| / 2) ^ 2 * Real.exp (Real.pi * |t|) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    rw [show -Real.pi * |t| / 2 + -Real.pi * |t| / 2 + Real.pi * |t| = 0 by ring, Real.exp_zero]
  have hpow_sq : ((1 + |t|) ^ (1 / 2 + ε)) ^ 2 = (1 + |t|) ^ (1 + 2 * ε) := by
    rw [sq, ← Real.rpow_add (by positivity : 0 < 1 + |t|)]; congr 1; ring
  calc ((2 * Real.pi) ^ (-(1 + ε)) * ‖Complex.Gamma (1 - s)‖) ^ 2 * Real.exp (Real.pi * |t|)
      ≤ ((2 * Real.pi) ^ (-(1 + ε)) *
          (c₂ * (1 + |t|) ^ (1 / 2 + ε) * Real.exp (-Real.pi * |t| / 2))) ^ 2 *
            Real.exp (Real.pi * |t|) := by gcongr
    _ = C * ((1 + |t|) ^ (1 / 2 + ε)) ^ 2 *
          (Real.exp (-Real.pi * |t| / 2) ^ 2 * Real.exp (Real.pi * |t|)) := by dsimp [C]; ring
    _ = C * (1 + |t|) ^ (1 + 2 * ε) := by rw [hpow_sq, hexp_cancel, mul_one]

/-- **Left vertical-line bound for $D_2(s; q, A)$**: for every $\varepsilon > 0$, there exists
$C > 0$ such that for all $q \ge 1$, $A \in \mathbb{Z}$ with
$A \in (\mathbb{Z}/q\mathbb{Z})^\times$, and $t \in \mathbb{R}$,
$\|D_2(-\varepsilon + it; q, A)\| \le C\, q^{2 + 3\varepsilon} (1 + |t|)^{1 + 2\varepsilon}$. -/
theorem norm_D2_left_line_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (q : ℕ) [NeZero q] (A : ℤ), IsUnit (A : ZMod q) → ∀ t : ℝ,
      ‖D2 q (A : ZMod q) (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (q : ℝ) ^ (2 + 3 * ε) * (1 + |t|) ^ (1 + 2 * ε) := by
  obtain ⟨C_d, hC_d_pos, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε
  obtain ⟨C_G, hC_G_pos, hG⟩ := exists_norm_estermannG_sq_mul_exp_le hε
  set S : ℝ := (1 + 1 / ε) ^ 2
  refine ⟨4 * C_G * C_d * S, by positivity, fun q _ A hA t ↦ ?_⟩
  set s : ℂ := ((-ε : ℝ) : ℂ) + (t : ℂ) * I
  have hs_neg : s.re < 0 := by simp [s]; linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  rw [lemma_seven_D2_fe hA hs_neg, norm_mul, norm_mul, norm_mul, norm_pow]
  have hq_pow : ‖(q : ℂ) ^ (1 - 2 * s)‖ = (q : ℝ) ^ (1 + 2 * ε) := by
    rw [norm_natCast_cpow (NeZero.ne q)]
    congr 1; simp [s]
  have hcos_bd : ‖Complex.cos (Real.pi * s)‖ ≤ Real.exp (Real.pi * |t|) := by
    have h1 := norm_cos_le_exp_abs_im (Real.pi * s)
    have him : |(Real.pi * s).im| = Real.pi * |t| := by
      simp [s, abs_mul, abs_of_pos Real.pi_pos]
    rwa [him] at h1
  have h1_le_exp : (1 : ℝ) ≤ Real.exp (Real.pi * |t|) :=
    Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg t))
  have hsum_bd :
      ‖∑ d ∈ q.divisors, (d : ℂ) * (ArithmeticFunction.moebius (q / d) : ℂ) *
        (Complex.cos (Real.pi * s) *
            (∑' n : ℕ, if (n : ZMod d) = (A : ZMod d) then
              (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0) -
          ∑' n : ℕ, if (n : ZMod d) = (-A : ZMod d) then
            (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0)‖ ≤
      C_d * (q : ℝ) ^ (1 + ε) * (2 * Real.exp (Real.pi * |t|) * S) := by
    have h1s_eq : (1 - s : ℂ) = (((1 + ε : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp [s]
    have hterm_d : ∀ d ∈ q.divisors,
        ‖(d : ℂ) * (ArithmeticFunction.moebius (q / d) : ℂ) *
          (Complex.cos (Real.pi * s) *
              (∑' n : ℕ, if (n : ZMod d) = (A : ZMod d) then
                (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0) -
            ∑' n : ℕ, if (n : ZMod d) = (-A : ZMod d) then
              (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0)‖ ≤
          (q : ℝ) * (2 * Real.exp (Real.pi * |t|) * S) := by
      intro d hd
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hd_le_q : (d : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.dvd_of_mem_divisors hd)
      have hmu : ‖(ArithmeticFunction.moebius (q / d) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q / d)
      have hS1 :
          ‖∑' n : ℕ, if (n : ZMod d) = (A : ZMod d) then
              (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0‖ ≤ S := by
        rw [h1s_eq]
        have h := norm_tsum_congr_divisors_le (d := d) (A : ZMod d) (σ := 1 + ε)
          (by linarith) (-t)
        rwa [show (1 + ε) - 1 = ε by ring] at h
      have hS2 :
          ‖∑' n : ℕ, if (n : ZMod d) = (-A : ZMod d) then
              (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0‖ ≤ S := by
        rw [h1s_eq]
        have h := norm_tsum_congr_divisors_le (d := d) (-A : ZMod d) (σ := 1 + ε)
          (by linarith) (-t)
        rwa [show (1 + ε) - 1 = ε by ring] at h
      have hdiff_bd :
          ‖Complex.cos (Real.pi * s) *
              (∑' n : ℕ, if (n : ZMod d) = (A : ZMod d) then
                (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0) -
            ∑' n : ℕ, if (n : ZMod d) = (-A : ZMod d) then
              (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0‖ ≤
            2 * Real.exp (Real.pi * |t|) * S := by
        calc _ ≤ ‖Complex.cos (Real.pi * s) *
                (∑' n : ℕ, if (n : ZMod d) = (A : ZMod d) then
                  (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0)‖ +
              ‖∑' n : ℕ, if (n : ZMod d) = (-A : ZMod d) then
                (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0‖ := norm_sub_le _ _
          _ ≤ Real.exp (Real.pi * |t|) * S + 1 * S := by
              rw [norm_mul, one_mul]
              exact add_le_add
                (mul_le_mul hcos_bd hS1 (norm_nonneg _) (Real.exp_pos _).le) hS2
          _ ≤ Real.exp (Real.pi * |t|) * S + Real.exp (Real.pi * |t|) * S := by gcongr
          _ = 2 * Real.exp (Real.pi * |t|) * S := by ring
      calc (d : ℝ) * ‖(ArithmeticFunction.moebius (q / d) : ℂ)‖ *
            ‖Complex.cos (Real.pi * s) *
                (∑' n : ℕ, if (n : ZMod d) = (A : ZMod d) then
                  (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0) -
               ∑' n : ℕ, if (n : ZMod d) = (-A : ZMod d) then
                 (n.divisors.card : ℂ) / (n : ℂ) ^ (1 - s) else 0‖
          ≤ (q : ℝ) * 1 * (2 * Real.exp (Real.pi * |t|) * S) :=
            mul_le_mul (mul_le_mul hd_le_q hmu (norm_nonneg _) hq_pos.le) hdiff_bd
              (norm_nonneg _) (by positivity)
        _ = (q : ℝ) * (2 * Real.exp (Real.pi * |t|) * S) := by ring
    calc ‖∑ d ∈ q.divisors, _‖
        ≤ ∑ d ∈ q.divisors, _ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ q.divisors, (q : ℝ) * (2 * Real.exp (Real.pi * |t|) * S) :=
          Finset.sum_le_sum hterm_d
      _ = (q.divisors.card : ℝ) * (q : ℝ) * (2 * Real.exp (Real.pi * |t|) * S) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (C_d * (q : ℝ) ^ ε) * (q : ℝ) * (2 * Real.exp (Real.pi * |t|) * S) := by
          gcongr; exact hdiv q
      _ = C_d * ((q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ ε) * (2 * Real.exp (Real.pi * |t|) * S) := by
          rw [Real.rpow_one]; ring
      _ = C_d * (q : ℝ) ^ (1 + ε) * (2 * Real.exp (Real.pi * |t|) * S) := by
          rw [← Real.rpow_add hq_pos]
  rw [hq_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hq_exp_comb : (q : ℝ) ^ (1 + 2 * ε) * (q : ℝ) ^ (1 + ε) = (q : ℝ) ^ (2 + 3 * ε) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  have hG_t : ‖LSeries.estermannG s‖ ^ 2 * Real.exp (Real.pi * |t|) ≤
      C_G * (1 + |t|) ^ (1 + 2 * ε) := hG t
  calc 2 * ‖LSeries.estermannG s‖ ^ 2 * (q : ℝ) ^ (1 + 2 * ε) * ‖∑ d ∈ q.divisors, _‖
      ≤ 2 * ‖LSeries.estermannG s‖ ^ 2 * (q : ℝ) ^ (1 + 2 * ε) *
          (C_d * (q : ℝ) ^ (1 + ε) * (2 * Real.exp (Real.pi * |t|) * S)) := by gcongr
    _ = 4 * C_d * S * ((q : ℝ) ^ (1 + 2 * ε) * (q : ℝ) ^ (1 + ε)) *
          (‖LSeries.estermannG s‖ ^ 2 * Real.exp (Real.pi * |t|)) := by ring
    _ = 4 * C_d * S * (q : ℝ) ^ (2 + 3 * ε) *
          (‖LSeries.estermannG s‖ ^ 2 * Real.exp (Real.pi * |t|)) := by rw [hq_exp_comb]
    _ ≤ 4 * C_d * S * (q : ℝ) ^ (2 + 3 * ε) * (C_G * (1 + |t|) ^ (1 + 2 * ε)) :=
        mul_le_mul_of_nonneg_left hG_t (by positivity)
    _ = 4 * C_G * C_d * S * (q : ℝ) ^ (2 + 3 * ε) * (1 + |t|) ^ (1 + 2 * ε) := by ring

/-! ## 3. Repaired Phragmén–Lindelöf Convexity Bounds for $D_2(s; q, A)$ -/

/-- Unified pole-cleared Phragmén–Lindelöf helper on any strip `[σ₁, σ₂]` with `-(1 / 2) ≤ σ₁ < σ₂`,
interpolating polynomial edge bounds for `D2 q (A : ZMod q)` via `((z - 1) / (z + 2)) ^ 2`. -/
private lemma poleCleared_D2_strip_interp
    {q : ℕ} [NeZero q] {A : ℤ} (hA : IsUnit (A : ZMod q))
    {σ₁ σ₂ M₁ M₂ α₁ α₂ : ℝ} (hσ₁ : -(1 / 2 : ℝ) ≤ σ₁) (hσ : σ₁ < σ₂)
    (hσ₁_ne : σ₁ ≠ 1) (hσ₂_ne : σ₂ ≠ 1)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (h₁ : ∀ t : ℝ, ‖D2 q (A : ZMod q) ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ M₁ * (1 + |t|) ^ α₁)
    (h₂ : ∀ t : ℝ, ‖D2 q (A : ZMod q) ((σ₂ : ℂ) + (t : ℂ) * I)‖ ≤ M₂ * (1 + |t|) ^ α₂)
    {s : ℂ} (hs1 : σ₁ ≤ s.re) (hs2 : s.re ≤ σ₂) :
    ‖((s - 1) / (s + 2)) ^ 2 * D2 q (A : ZMod q) s‖ ≤
      Real.exp (max (σ₁ ^ 2) (σ₂ ^ 2)) *
        (2 ^ α₁ * ((⌈α₁ / 2⌉₊.factorial : ℝ)) * (9 * M₁)) ^ (1 - (s.re - σ₁) / (σ₂ - σ₁)) *
        (2 ^ α₂ * ((⌈α₂ / 2⌉₊.factorial : ℝ)) * (9 * M₂)) ^ ((s.re - σ₁) / (σ₂ - σ₁)) *
        (1 + |s.im|) ^
          (α₁ * (1 - (s.re - σ₁) / (σ₂ - σ₁)) + α₂ * ((s.re - σ₁) / (σ₂ - σ₁))) := by
  by_cases hs_one : s = 1
  · subst hs_one
    simp only [sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, norm_zero]
    positivity
  let F_raw : ℂ → ℂ := Function.update (fun z : ℂ ↦ (z - 1) ^ 2 * D2 q (A : ZMod q) z) 1
    ((ArithmeticFunction.moebius q : ℂ) / (q : ℂ))
  let F : ℂ → ℂ := fun z ↦ F_raw z / (z + 2) ^ 2
  have hF_raw_diff : Differentiable ℂ F_raw := differentiable_update_sub_one_sq_mul_D2 hA
  have hF_raw_ord : TauCeti.IsFiniteOrder F_raw := isFiniteOrder_update_sub_one_sq_mul_D2 hA
  have hF_eq : ∀ z : ℂ, z ≠ 1 → F z = ((z - 1) / (z + 2)) ^ 2 * D2 q (A : ZMod q) z := by
    intro z hz; dsimp [F, F_raw]; rw [Function.update_of_ne hz, div_pow]; ring
  have hden_ge : ∀ z : ℂ, σ₁ ≤ z.re → (3 / 2 : ℝ) ≤ ‖z + 2‖ := fun z hz ↦ by
    have hre : (3 / 2 : ℝ) ≤ (z + 2).re := by simp; linarith
    exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hden_ne : ∀ z : ℂ, σ₁ ≤ z.re → (z + 2) ^ 2 ≠ 0 := fun z hz ↦
    pow_ne_zero 2 fun h0 ↦ by have h1 := hden_ge z hz; rw [h0, norm_zero] at h1; linarith
  have hF_diff : DiffContOnCl ℂ F (Complex.re ⁻¹' Set.Ioo σ₁ σ₂) := by
    have hsub : closure (Complex.re ⁻¹' Set.Ioo σ₁ σ₂) ⊆ {z : ℂ | σ₁ ≤ z.re} := by
      have hcl : IsClosed {z : ℂ | σ₁ ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
      exact hcl.closure_subset_iff.mpr (fun z hz ↦ le_of_lt hz.1)
    have hdiff_on : DifferentiableOn ℂ F {z : ℂ | σ₁ ≤ z.re} := fun z hz ↦
      ((hF_raw_diff z).div ((differentiableAt_id.add_const 2).pow 2)
        (hden_ne z hz)).differentiableWithinAt
    exact ⟨hdiff_on.mono (fun z hz ↦ le_of_lt hz.1), hdiff_on.continuousOn.mono hsub⟩
  have hF_ord : ∃ A₀ B₀ : ℝ, F =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo σ₁ σ₂)]
      (fun w ↦ Real.exp (B₀ * ‖w‖ ^ A₀)) := by
    obtain ⟨A₀, hA₀⟩ := TauCeti.isFiniteOrder_def.mp hF_raw_ord
    refine ⟨A₀ + 1, 1, Asymptotics.IsBigO.trans (g := F_raw) ?_ ?_⟩
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      rw [Filter.eventually_inf_principal]
      refine Eventually.of_forall fun w hw ↦ ?_
      dsimp [F]; rw [norm_div, norm_pow, one_mul]
      have h1 : (1 : ℝ) ≤ ‖w + 2‖ ^ 2 := by have h := hden_ge w (le_of_lt hw.1); nlinarith
      exact div_le_self (norm_nonneg _) h1
    · simpa only [one_mul] using (hA₀.isBigO (by linarith : A₀ < A₀ + 1)).mono inf_le_left
  have hratio_sq_le : ∀ w : ℂ, σ₁ ≤ w.re → ‖(w - 1) / (w + 2)‖ ^ 2 ≤ 9 := by
    intro w hw1
    have hden : 0 < ‖w + 2‖ := lt_of_lt_of_le (by norm_num) (hden_ge w hw1)
    have hnum_le : ‖w - 1‖ ≤ 3 * ‖w + 2‖ := by
      have h1 : w - 1 = (w + 2) - 3 := by ring
      rw [h1]
      calc ‖(w + 2) - 3‖ ≤ ‖w + 2‖ + ‖(3 : ℂ)‖ := norm_sub_le _ _
        _ = ‖w + 2‖ + 3 := by norm_num
        _ ≤ 3 * ‖w + 2‖ := by linarith [hden_ge w hw1]
    rw [norm_div]
    have hdiv : ‖w - 1‖ / ‖w + 2‖ ≤ 3 := (div_le_iff₀ hden).mpr hnum_le
    nlinarith [div_nonneg (norm_nonneg (w - 1)) hden.le]
  have hedge : ∀ (σ M α : ℝ), σ₁ ≤ σ → σ ≠ 1 → 0 < M →
      (∀ t : ℝ, ‖D2 q (A : ZMod q) ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M * (1 + |t|) ^ α) →
      ∀ t : ℝ, ‖F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ (9 * M) * (1 + |t|) ^ α := by
    intro σ M α hσ_ge hσ_ne _ hD t
    set w : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hw1 : w ≠ 1 := fun h ↦ hσ_ne (by simpa [w] using congrArg Complex.re h)
    rw [hF_eq w hw1, norm_mul, norm_pow]
    have hrat := hratio_sq_le w (by simp [w, hσ_ge])
    calc ‖(w - 1) / (w + 2)‖ ^ 2 * ‖D2 q (A : ZMod q) w‖
        ≤ 9 * (M * (1 + |t|) ^ α) := mul_le_mul hrat (hD t) (norm_nonneg _) (by norm_num)
      _ = (9 * M) * (1 + |t|) ^ α := by ring
  have hleft_F : ∀ t : ℝ, ‖F ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ (9 * M₁) * (1 + |t|) ^ α₁ :=
    hedge σ₁ M₁ α₁ le_rfl hσ₁_ne hM₁ h₁
  have hright_F : ∀ t : ℝ, ‖F ((σ₂ : ℂ) + (t : ℂ) * I)‖ ≤ (9 * M₂) * (1 + |t|) ^ α₂ :=
    hedge σ₂ M₂ α₂ hσ.le hσ₂_ne hM₂ h₂
  rw [← hF_eq s hs_one]
  exact phragmen_lindelof_strip_interp_general hσ (by positivity) (by positivity)
    hα₁ hα₂ hF_diff hF_ord hleft_F hright_F s ⟨hs1, hs2⟩

private lemma inv_ratio_sq_le_of_one_le_abs_im {s : ℂ} (hs0 : -(1 / 2 : ℝ) ≤ s.re)
    (hs2 : s.re ≤ 2) (him : 1 ≤ |s.im|) :
    (1 / 25 : ℝ) ≤ ‖((s - 1) / (s + 2)) ^ 2‖ := by
  have hnum_ge : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
  have hden_le : ‖s + 2‖ ≤ 5 * |s.im| := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (s + 2)
    have hre : |(s + 2).re| ≤ 4 := by
      simp only [add_re, re_ofNat]; rw [abs_of_pos (by linarith)]; linarith
    have him' : |(s + 2).im| = |s.im| := by simp
    rw [him'] at h1; linarith
  have hden_pos : 0 < ‖s + 2‖ := by
    have hre : (3 / 2 : ℝ) ≤ (s + 2).re := by simp; linarith
    exact lt_of_lt_of_le (by norm_num)
      (hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  have hdiv : (1 / 5 : ℝ) ≤ ‖s - 1‖ / ‖s + 2‖ := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hden_pos]; linarith
  rw [norm_pow, norm_div]
  nlinarith

private lemma exists_poleCleared_D2_strip_interp {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 2) :
    ∃ C > 0, ∀ (q : ℕ) [NeZero q] (A : ℤ), IsUnit (A : ZMod q) →
      ∀ s : ℂ, -η ≤ s.re → s.re ≤ 1 + η →
        ‖((s - 1) / (s + 2)) ^ 2 * D2 q (A : ZMod q) s‖ ≤
          C *
            ((q : ℝ) ^ (2 + 3 * η)) ^ ((1 + η - s.re) / (1 + 2 * η)) *
            ((q : ℝ) ^ (1 / 2 + η)) ^ ((s.re + η) / (1 + 2 * η)) *
            (1 + |s.im|) ^ ((1 + 2 * η) * ((1 + η - s.re) / (1 + 2 * η))) := by
  obtain ⟨C_r, hC_r, hright_D2⟩ := norm_D2_right_line_le hη
  obtain ⟨C_l, hC_l, hleft_D2⟩ := norm_D2_left_line_le hη
  set σ₁ : ℝ := -η
  set σ₂ : ℝ := 1 + η
  have hσ12 : σ₁ < σ₂ := by dsimp [σ₁, σ₂]; linarith
  set B : ℝ := max (σ₁ ^ 2) (σ₂ ^ 2)
  set K₁ : ℝ := 2 ^ (1 + 2 * η) * ((⌈(1 + 2 * η) / 2⌉₊.factorial : ℝ))
  set K₂ : ℝ := 2 ^ (0 : ℝ) * ((⌈(0 : ℝ) / 2⌉₊.factorial : ℝ))
  set M_max : ℝ := max (K₁ * (9 * C_l)) (K₂ * (9 * C_r))
  have hM_max_pos : 0 < M_max := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨Real.exp B * M_max, by positivity, fun q _ A hA s hs1 hs2 ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hstrip := poleCleared_D2_strip_interp hA (σ₁ := σ₁) (σ₂ := σ₂) (by dsimp [σ₁]; linarith)
    hσ12 (by dsimp [σ₁]; linarith) (by dsimp [σ₂]; linarith)
    (by positivity : 0 < C_l * (q : ℝ) ^ (2 + 3 * η))
    (by positivity : 0 < C_r * (q : ℝ) ^ (1 / 2 + η))
    (by linarith : 0 ≤ 1 + 2 * η) le_rfl
    (fun t ↦ hleft_D2 q A hA t)
    (fun t ↦ by simpa only [Real.rpow_zero, mul_one] using hright_D2 q A t) hs1 hs2
  set θ : ℝ := (s.re - σ₁) / (σ₂ - σ₁)
  have hθ_eq : θ = (s.re + η) / (1 + 2 * η) := by dsimp [θ, σ₁, σ₂]; ring
  have h1θ_eq : 1 - θ = (1 + η - s.re) / (1 + 2 * η) := by
    rw [hθ_eq]; field_simp [show (1 + 2 * η : ℝ) ≠ 0 by linarith]; ring
  have hθ0 : 0 ≤ θ := div_nonneg (by dsimp [σ₁]; linarith) (sub_pos.mpr hσ12).le
  have h1θ0 : 0 ≤ 1 - θ := by
    have : θ ≤ 1 := (div_le_one (sub_pos.mpr hσ12)).mpr (by dsimp [σ₂]; linarith)
    linarith
  have hC1_le : (K₁ * (9 * (C_l * (q : ℝ) ^ (2 + 3 * η)))) ^ (1 - θ) ≤
      M_max ^ (1 - θ) * ((q : ℝ) ^ (2 + 3 * η)) ^ (1 - θ) := by
    rw [show K₁ * (9 * (C_l * (q : ℝ) ^ (2 + 3 * η))) =
        (K₁ * (9 * C_l)) * (q : ℝ) ^ (2 + 3 * η) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (le_max_left _ _) h1θ0) (by positivity)
  have hC2_le : (K₂ * (9 * (C_r * (q : ℝ) ^ (1 / 2 + η)))) ^ θ ≤
      M_max ^ θ * ((q : ℝ) ^ (1 / 2 + η)) ^ θ := by
    rw [show K₂ * (9 * (C_r * (q : ℝ) ^ (1 / 2 + η))) =
        (K₂ * (9 * C_r)) * (q : ℝ) ^ (1 / 2 + η) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hθ0) (by positivity)
  have hM_comb : M_max ^ (1 - θ) * M_max ^ θ = M_max := by
    rw [← Real.rpow_add hM_max_pos, sub_add_cancel, Real.rpow_one]
  calc ‖((s - 1) / (s + 2)) ^ 2 * D2 q (A : ZMod q) s‖
      ≤ Real.exp B *
          (K₁ * (9 * (C_l * (q : ℝ) ^ (2 + 3 * η)))) ^ (1 - θ) *
          (K₂ * (9 * (C_r * (q : ℝ) ^ (1 / 2 + η)))) ^ θ *
          (1 + |s.im|) ^ ((1 + 2 * η) * (1 - θ) + 0 * θ) := hstrip
    _ ≤ Real.exp B *
          (M_max ^ (1 - θ) * ((q : ℝ) ^ (2 + 3 * η)) ^ (1 - θ)) *
          (M_max ^ θ * ((q : ℝ) ^ (1 / 2 + η)) ^ θ) *
          (1 + |s.im|) ^ ((1 + 2 * η) * (1 - θ)) := by rw [zero_mul, add_zero]; gcongr
    _ = (Real.exp B * (M_max ^ (1 - θ) * M_max ^ θ)) *
          ((q : ℝ) ^ (2 + 3 * η)) ^ (1 - θ) * ((q : ℝ) ^ (1 / 2 + η)) ^ θ *
          (1 + |s.im|) ^ ((1 + 2 * η) * (1 - θ)) := by ring
    _ = Real.exp B * M_max *
          ((q : ℝ) ^ (2 + 3 * η)) ^ ((1 + η - s.re) / (1 + 2 * η)) *
          ((q : ℝ) ^ (1 / 2 + η)) ^ ((s.re + η) / (1 + 2 * η)) *
          (1 + |s.im|) ^ ((1 + 2 * η) * ((1 + η - s.re) / (1 + 2 * η))) := by
        rw [hM_comb, h1θ_eq, hθ_eq]

/-- **Repaired Lemma 9 (critical-strip convexity bound)**: for every $\varepsilon > 0$, there
exists $C > 0$ such that for all $q \ge 1$, $A \in \mathbb{Z}$ with
$A \in (\mathbb{Z}/q\mathbb{Z})^\times$, and $s \in \mathbb{C}$ with
$0 \le \mathrm{Re}(s) \le 1$ and $|\mathrm{Im}(s)| \ge 1$,
$$\|D_2(s; q, A)\| \le C\, q^{-3 \mathrm{Re}(s) / 2 + 2 + \varepsilon}
  (1 + |\mathrm{Im}(s)|)^{1 - \mathrm{Re}(s) + \varepsilon}.$$ -/
theorem lemma_nine_D2_convexity_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (q : ℕ) [NeZero q] (A : ℤ), IsUnit (A : ZMod q) →
      ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → 1 ≤ |s.im| →
        ‖D2 q (A : ZMod q) s‖ ≤
          C * (q : ℝ) ^ (-3 * s.re / 2 + 2 + ε) * (1 + |s.im|) ^ (1 - s.re + ε) := by
  set η : ℝ := min (ε / 4) (1 / 4)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_le_half : η ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  have hη_le_eps : 4 * η ≤ ε := by have : η ≤ ε / 4 := min_le_left _ _; linarith
  obtain ⟨C₀, hC₀_pos, hmaster⟩ := exists_poleCleared_D2_strip_interp hη hη_le_half
  refine ⟨25 * C₀, by positivity, fun q _ A hA s hs0 hs1 him ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hbd := hmaster q A hA s (by linarith) (by linarith)
  rw [norm_mul] at hbd
  have hrat := inv_ratio_sq_le_of_one_le_abs_im (by linarith) (by linarith) him
  have hD2_le :
      ‖D2 q (A : ZMod q) s‖ ≤
        25 * C₀ *
          ((q : ℝ) ^ (2 + 3 * η)) ^ ((1 + η - s.re) / (1 + 2 * η)) *
          ((q : ℝ) ^ (1 / 2 + η)) ^ ((s.re + η) / (1 + 2 * η)) *
          (1 + |s.im|) ^ ((1 + 2 * η) * ((1 + η - s.re) / (1 + 2 * η))) := by
    have hmul : (1 / 25 : ℝ) * ‖D2 q (A : ZMod q) s‖ ≤
        ‖((s - 1) / (s + 2)) ^ 2‖ * ‖D2 q (A : ZMod q) s‖ :=
      mul_le_mul_of_nonneg_right hrat (norm_nonneg _)
    linarith
  have hw_pos : (0 : ℝ) < 1 + 2 * η := by linarith
  have hq_exp :
      ((q : ℝ) ^ (2 + 3 * η)) ^ ((1 + η - s.re) / (1 + 2 * η)) *
          ((q : ℝ) ^ (1 / 2 + η)) ^ ((s.re + η) / (1 + 2 * η)) ≤
        (q : ℝ) ^ (-3 * s.re / 2 + 2 + ε) := by
    rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
    refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ hw_pos]
    nlinarith
  have ht_exp :
      (1 + |s.im|) ^ ((1 + 2 * η) * ((1 + η - s.re) / (1 + 2 * η))) ≤
        (1 + |s.im|) ^ (1 - s.re + ε) := by
    rw [mul_div_cancel₀ _ hw_pos.ne']
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg s.im)) (by linarith)
  calc ‖D2 q (A : ZMod q) s‖
      ≤ 25 * C₀ *
          (((q : ℝ) ^ (2 + 3 * η)) ^ ((1 + η - s.re) / (1 + 2 * η)) *
            ((q : ℝ) ^ (1 / 2 + η)) ^ ((s.re + η) / (1 + 2 * η))) *
          (1 + |s.im|) ^ ((1 + 2 * η) * ((1 + η - s.re) / (1 + 2 * η))) := by linarith
    _ ≤ 25 * C₀ * (q : ℝ) ^ (-3 * s.re / 2 + 2 + ε) * (1 + |s.im|) ^ (1 - s.re + ε) := by gcongr

/-- **Repaired Lemma 9 (critical-line convexity bound)**: for every $\varepsilon > 0$, there exists
$C > 0$ such that for all $q \ge 1$, $A \in \mathbb{Z}$ with
$A \in (\mathbb{Z}/q\mathbb{Z})^\times$, and all $t \in \mathbb{R}$,
$$\|D_2(\tfrac{1}{2} + it; q, A)\| \le C\, q^{5/4 + \varepsilon} (1 + |t|)^{1/2 + \varepsilon}.$$ -/
theorem lemma_nine_D2_convexity_critical_line {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (q : ℕ) [NeZero q] (A : ℤ), IsUnit (A : ZMod q) → ∀ t : ℝ,
      ‖D2 q (A : ZMod q) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (q : ℝ) ^ (5 / 4 + ε) * (1 + |t|) ^ (1 / 2 + ε) := by
  set η : ℝ := min (ε / 2) (1 / 4)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_le_half : η ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  have hη_le_eps : 2 * η ≤ ε := by have : η ≤ ε / 2 := min_le_left _ _; linarith
  obtain ⟨C₀, hC₀_pos, hmaster⟩ := exists_poleCleared_D2_strip_interp hη hη_le_half
  refine ⟨25 * C₀, by positivity, fun q _ A hA t ↦ ?_⟩
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hbd := hmaster q A hA s (by linarith) (by linarith)
  rw [norm_mul, hs_re, hs_im] at hbd
  have hrat : (1 / 25 : ℝ) ≤ ‖((s - 1) / (s + 2)) ^ 2‖ := by
    rw [norm_pow, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm]
    have hns1 : Complex.normSq (s - 1) = 1 / 4 + t ^ 2 := by
      rw [Complex.normSq_apply]; simp [s]; ring
    have hns2 : Complex.normSq (s + 2) = 25 / 4 + t ^ 2 := by
      rw [Complex.normSq_apply]; simp [s]; ring
    rw [hns1, hns2, le_div_iff₀ (by positivity : (0 : ℝ) < 25 / 4 + t ^ 2)]
    nlinarith [sq_nonneg t]
  have hD2_le :
      ‖D2 q (A : ZMod q) s‖ ≤
        25 * C₀ *
          ((q : ℝ) ^ (2 + 3 * η)) ^ ((1 + η - 1 / 2) / (1 + 2 * η)) *
          ((q : ℝ) ^ (1 / 2 + η)) ^ ((1 / 2 + η) / (1 + 2 * η)) *
          (1 + |t|) ^ ((1 + 2 * η) * ((1 + η - 1 / 2) / (1 + 2 * η))) := by
    have hmul : (1 / 25 : ℝ) * ‖D2 q (A : ZMod q) s‖ ≤
        ‖((s - 1) / (s + 2)) ^ 2‖ * ‖D2 q (A : ZMod q) s‖ :=
      mul_le_mul_of_nonneg_right hrat (norm_nonneg _)
    linarith
  have hw_ne : (1 + 2 * η : ℝ) ≠ 0 := by linarith
  have hhalf_eq : (1 + η - 1 / 2) / (1 + 2 * η) = 1 / 2 := by field_simp [hw_ne]; ring
  have hhalf_eq' : (1 / 2 + η) / (1 + 2 * η) = 1 / 2 := by field_simp [hw_ne]
  rw [hhalf_eq, hhalf_eq'] at hD2_le
  have hq_comb :
      ((q : ℝ) ^ (2 + 3 * η)) ^ (1 / 2 : ℝ) * ((q : ℝ) ^ (1 / 2 + η)) ^ (1 / 2 : ℝ) ≤
        (q : ℝ) ^ (5 / 4 + ε) := by
    rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have ht_comb :
      (1 + |t|) ^ ((1 + 2 * η) * (1 / 2 : ℝ)) ≤ (1 + |t|) ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg t)) (by linarith)
  calc ‖D2 q (A : ZMod q) s‖
      ≤ 25 * C₀ *
          (((q : ℝ) ^ (2 + 3 * η)) ^ (1 / 2 : ℝ) * ((q : ℝ) ^ (1 / 2 + η)) ^ (1 / 2 : ℝ)) *
          (1 + |t|) ^ ((1 + 2 * η) * (1 / 2 : ℝ)) := by linarith
    _ ≤ 25 * C₀ * (q : ℝ) ^ (5 / 4 + ε) * (1 + |t|) ^ (1 / 2 + ε) := by gcongr

/-- **Extended log-convex strip bound on $\frac{1}{2} \le \mathrm{Re}(s) \le 1 + 2\varepsilon$**:
for every $0 < \varepsilon \le \frac{1}{4}$, there exists $C > 0$ such that for all $q \ge 1$,
$A \in \mathbb{Z}$ with $A \in (\mathbb{Z}/q\mathbb{Z})^\times$, and $s \in \mathbb{C}$ with
$\frac{1}{2} \le \mathrm{Re}(s) \le 1 + 2\varepsilon$ and $|\mathrm{Im}(s)| \ge 1$,
$$\|D_2(s; q, A)\| \le C\,
  \bigl(q^{5/4 + \varepsilon} (1 + |\mathrm{Im}(s)|)^{1/2 + \varepsilon}\bigr)
    ^{\frac{1 + 2\varepsilon - \mathrm{Re}(s)}{1/2 + 2\varepsilon}}
  \bigl(q^{1/2 + 2\varepsilon}\bigr)
    ^{\frac{\mathrm{Re}(s) - 1/2}{1/2 + 2\varepsilon}}.$$ -/
theorem lemma_nine_D2_convexity_half_to_right {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ C > 0, ∀ (q : ℕ) [NeZero q] (A : ℤ), IsUnit (A : ZMod q) →
      ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 + 2 * ε → 1 ≤ |s.im| →
        ‖D2 q (A : ZMod q) s‖ ≤
          C *
            ((q : ℝ) ^ (5 / 4 + ε) * (1 + |s.im|) ^ (1 / 2 + ε)) ^
              ((1 + 2 * ε - s.re) / (1 / 2 + 2 * ε)) *
            ((q : ℝ) ^ (1 / 2 + 2 * ε)) ^
              ((s.re - 1 / 2) / (1 / 2 + 2 * ε)) := by
  obtain ⟨C₁, hC₁, hcrit⟩ := lemma_nine_D2_convexity_critical_line hε
  obtain ⟨C₂, hC₂, hright⟩ := norm_D2_right_line_le (ε := 2 * ε) (by linarith)
  set σ₁ : ℝ := 1 / 2
  set σ₂ : ℝ := 1 + 2 * ε
  have hσ12 : σ₁ < σ₂ := by dsimp [σ₁, σ₂]; linarith
  set B : ℝ := max (σ₁ ^ 2) (σ₂ ^ 2)
  set K₁ : ℝ := 2 ^ (1 / 2 + ε) * ((⌈(1 / 2 + ε) / 2⌉₊.factorial : ℝ))
  set K₂ : ℝ := 2 ^ (0 : ℝ) * ((⌈(0 : ℝ) / 2⌉₊.factorial : ℝ))
  set M_max : ℝ := max (K₁ * (9 * C₁)) (K₂ * (9 * C₂))
  have hM_max_pos : 0 < M_max := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨25 * Real.exp B * M_max, by positivity, fun q _ A hA s hs1 hs2 him ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hstrip := poleCleared_D2_strip_interp hA (σ₁ := σ₁) (σ₂ := σ₂) (by dsimp [σ₁]; norm_num)
    hσ12 (by dsimp [σ₁]; norm_num) (by dsimp [σ₂]; linarith)
    (by positivity : 0 < C₁ * (q : ℝ) ^ (5 / 4 + ε))
    (by positivity : 0 < C₂ * (q : ℝ) ^ (1 / 2 + 2 * ε))
    (by linarith : 0 ≤ 1 / 2 + ε) le_rfl
    (fun t ↦ by simpa [σ₁] using hcrit q A hA t)
    (fun t ↦ by simpa only [Real.rpow_zero, mul_one] using hright q A t) hs1 hs2
  rw [norm_mul] at hstrip
  have hrat := inv_ratio_sq_le_of_one_le_abs_im (by dsimp [σ₁] at hs1; linarith)
    (by dsimp [σ₂] at hs2; linarith) him
  set θ : ℝ := (s.re - σ₁) / (σ₂ - σ₁)
  have hθ_eq : θ = (s.re - 1 / 2) / (1 / 2 + 2 * ε) := by dsimp [θ, σ₁, σ₂]; ring
  have h1θ_eq : 1 - θ = (1 + 2 * ε - s.re) / (1 / 2 + 2 * ε) := by
    rw [hθ_eq]; field_simp [show (1 / 2 + 2 * ε : ℝ) ≠ 0 by linarith]; ring
  have hθ0 : 0 ≤ θ := div_nonneg (by dsimp [σ₁] at hs1 ⊢; linarith) (sub_pos.mpr hσ12).le
  have h1θ0 : 0 ≤ 1 - θ := by
    have : θ ≤ 1 := (div_le_one (sub_pos.mpr hσ12)).mpr (by dsimp [σ₂] at hs2 ⊢; linarith)
    linarith
  have hC1_le : (K₁ * (9 * (C₁ * (q : ℝ) ^ (5 / 4 + ε)))) ^ (1 - θ) ≤
      M_max ^ (1 - θ) * ((q : ℝ) ^ (5 / 4 + ε)) ^ (1 - θ) := by
    rw [show K₁ * (9 * (C₁ * (q : ℝ) ^ (5 / 4 + ε))) =
        (K₁ * (9 * C₁)) * (q : ℝ) ^ (5 / 4 + ε) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (le_max_left _ _) h1θ0) (by positivity)
  have hC2_le : (K₂ * (9 * (C₂ * (q : ℝ) ^ (1 / 2 + 2 * ε)))) ^ θ ≤
      M_max ^ θ * ((q : ℝ) ^ (1 / 2 + 2 * ε)) ^ θ := by
    rw [show K₂ * (9 * (C₂ * (q : ℝ) ^ (1 / 2 + 2 * ε))) =
        (K₂ * (9 * C₂)) * (q : ℝ) ^ (1 / 2 + 2 * ε) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hθ0) (by positivity)
  have hM_comb : M_max ^ (1 - θ) * M_max ^ θ = M_max := by
    rw [← Real.rpow_add hM_max_pos, sub_add_cancel, Real.rpow_one]
  have hprod_comb :
      ((q : ℝ) ^ (5 / 4 + ε)) ^ (1 - θ) * (1 + |s.im|) ^ ((1 / 2 + ε) * (1 - θ)) =
        ((q : ℝ) ^ (5 / 4 + ε) * (1 + |s.im|) ^ (1 / 2 + ε)) ^ (1 - θ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul (by positivity)]
  have hmul : (1 / 25 : ℝ) * ‖D2 q (A : ZMod q) s‖ ≤
      ‖((s - 1) / (s + 2)) ^ 2‖ * ‖D2 q (A : ZMod q) s‖ :=
    mul_le_mul_of_nonneg_right hrat (norm_nonneg _)
  have hstep :
      ‖((s - 1) / (s + 2)) ^ 2‖ * ‖D2 q (A : ZMod q) s‖ ≤
        Real.exp B * M_max *
          ((q : ℝ) ^ (5 / 4 + ε) * (1 + |s.im|) ^ (1 / 2 + ε)) ^ (1 - θ) *
          ((q : ℝ) ^ (1 / 2 + 2 * ε)) ^ θ := by
    calc ‖((s - 1) / (s + 2)) ^ 2‖ * ‖D2 q (A : ZMod q) s‖
        ≤ Real.exp B *
            (K₁ * (9 * (C₁ * (q : ℝ) ^ (5 / 4 + ε)))) ^ (1 - θ) *
            (K₂ * (9 * (C₂ * (q : ℝ) ^ (1 / 2 + 2 * ε)))) ^ θ *
            (1 + |s.im|) ^ ((1 / 2 + ε) * (1 - θ) + 0 * θ) := hstrip
      _ ≤ Real.exp B *
            (M_max ^ (1 - θ) * ((q : ℝ) ^ (5 / 4 + ε)) ^ (1 - θ)) *
            (M_max ^ θ * ((q : ℝ) ^ (1 / 2 + 2 * ε)) ^ θ) *
            (1 + |s.im|) ^ ((1 / 2 + ε) * (1 - θ)) := by rw [zero_mul, add_zero]; gcongr
      _ = Real.exp B * (M_max ^ (1 - θ) * M_max ^ θ) *
            (((q : ℝ) ^ (5 / 4 + ε)) ^ (1 - θ) * (1 + |s.im|) ^ ((1 / 2 + ε) * (1 - θ))) *
            ((q : ℝ) ^ (1 / 2 + 2 * ε)) ^ θ := by ring
      _ = Real.exp B * M_max *
            ((q : ℝ) ^ (5 / 4 + ε) * (1 + |s.im|) ^ (1 / 2 + ε)) ^ (1 - θ) *
            ((q : ℝ) ^ (1 / 2 + 2 * ε)) ^ θ := by rw [hM_comb, hprod_comb]
  rw [h1θ_eq, hθ_eq] at hstep
  linarith

end Papers.arxiv_2303_08093
