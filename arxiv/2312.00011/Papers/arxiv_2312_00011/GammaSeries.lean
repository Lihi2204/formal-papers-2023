module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janez Komelj, "The Bivariate Normal
   Integral via Owen's T Function as a Modified Euler's Arctangent Series", arXiv:2312.00011
   (v2), https://arxiv.org/abs/2312.00011, DOI: https://doi.org/10.4236/ajcm.2023.134026.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00011.EulerArctan

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Cdf

/-!
# Incomplete Gamma Bounds and Gaussian Power-Series Integration

This module formalizes Alzer's exponential bounds (`\eqref{Alzer1}`–`\eqref{Alzer2}`,
Eqs. `(23)`–`(24)`), Mitrinović's exponential remainder inequalities (`\eqref{Mitrinovic}`,
Eq. `(25)`), and Gaussian power-series integration (`\label{Theorem1}`, compiled Theorem 2,
`\eqref{Eq:Theo1a}`–`\eqref{Eq:Theo1b}`, Eqs. `(26)`–`(27)`) together with the half-integer and
integer incomplete-gamma forward recurrences (lines 401–410, `\eqref{Eq:Theo1c}`, Eq. `(28)`) from
Janez Komelj, "The Bivariate Normal Integral via Owen's $T$ Function as a Modified Euler's
Arctangent Series", arXiv:2312.00011v2, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.00011».alzerRate`, `Papers.«arxiv-2312.00011».alzerSeq`,
  `Papers.«arxiv-2312.00011».regularizedGamma_alzer_bounds`,
  `Papers.«arxiv-2312.00011».regularizedUpperGamma_alzer_bounds`:
  Alzer's bounds for $P(a, x)$ and $Q(a, x)$ on $a \ge 1, x \ge 0$, integer specializations
  at $a = k + 1$, shape limit $\lim_{k \to \infty} Q(k + 1, x) = 1$, and a concrete counterexample
  witnessing that the rate parameter cannot be decoupled from the shape parameter.
* `Papers.«arxiv-2312.00011».expTaylorRemainder`,
  `Papers.«arxiv-2312.00011».regularizedGamma_mitrinovic_bounds`:
  exponential Taylor remainder $I_n(x) = e^x P(n + 1, x)$, Mitrinović's rational bound on
  $(0, n + 2)$, and two-sided regularized gamma bounds on $[0, (k + 2) / 2]$ with exact equality
  characterization at $x = 0$.
* `Papers.«arxiv-2312.00011».halfIntGammaTerm`,
  `Papers.«arxiv-2312.00011».integral_gaussianPDFReal_mul_even_tsum`,
  `Papers.«arxiv-2312.00011».integral_gaussianPDFReal_mul_even_tsum_intDoubleFactorial`,
  `Papers.«arxiv-2312.00011».integral_gaussianPDFReal_mul_odd_tsum`:
  termwise Gaussian integration of even and odd power series, plus the base values and forward
  recurrences for $\hat{b}_k, \hat{d}_k = Q(k + 1 / 2, q)$ and $b_k, d_k = Q(k + 1, q)$.

## Source correspondence

* `OwenTjk.tex` (`arXiv:2312.00011v2`):
  - Section 3, Eqs. `(23)`–`(24)` (`\eqref{Alzer1}`, `\eqref{Alzer2}`):
    `regularizedGamma_alzer_bounds`, `regularizedUpperGamma_alzer_bounds`,
    `regularizedGamma_alzer_nat_bounds`, `regularizedUpperGamma_alzer_nat_bounds`,
    `not_regularizedGamma_alzer_decoupled`.
  - Section 3, Eq. `(25)` (`\eqref{Mitrinovic}`): `expTaylorRemainder_eq_exp_mul_regularizedGamma`,
    `expTaylorRemainder_lt`, `regularizedGamma_mitrinovic_bounds`.
  - Section 3, Theorem 2 (`\label{Theorem1}`), Eqs. `(26)`–`(27)`
    (`\eqref{Eq:Theo1a}`–`\eqref{Eq:Theo1b}`), lines 401–405, and Eq. `(28)` (`\eqref{Eq:Theo1c}`):
    `integral_gaussianPDFReal_mul_even_tsum`,
    `integral_gaussianPDFReal_mul_even_tsum_intDoubleFactorial`,
    `integral_gaussianPDFReal_mul_odd_tsum`, `regularizedGamma_one_half_eq_cdf`,
    `halfIntGammaTerm_zero`, `halfIntGammaTerm_succ`,
    `regularizedUpperGamma_nat_add_one_half_succ`, `regularizedUpperGamma_nat_succ_succ`.
  - Section 5, lines 577 & 640: `tendsto_regularizedUpperGamma_nat_add_one`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped Nat Topology Interval NNReal

namespace Papers.arxiv_2312_00011

/-! ### 1. Alzer's exponential bounds for regularized incomplete gamma functions -/

/-- Alzer's sharp exponential rate `β_a = (Γ(a + 1)) ^ (-1 / a)` for shape `a : ℝ`. -/
def alzerRate (a : ℝ) : ℝ := (Real.Gamma (a + 1)) ^ (-1 / a)

/-- Definitional unfolding of `alzerRate`. -/
theorem alzerRate_def (a : ℝ) : alzerRate a = (Real.Gamma (a + 1)) ^ (-1 / a) := by rfl

/-- Alzer's integer-shape sequence `s_{k+1} = ((k + 1)!) ^ (-1 / (k + 1))`. -/
def alzerSeq (k : ℕ) : ℝ := (((k + 1)! : ℝ)) ^ (-1 / ((k : ℝ) + 1))

/-- Definitional unfolding of `alzerSeq`. -/
theorem alzerSeq_def (k : ℕ) : alzerSeq k = (((k + 1)! : ℝ)) ^ (-1 / ((k : ℝ) + 1)) := by rfl

/-- Evaluation `alzerRate 1 = 1`. -/
@[simp, grind =]
theorem alzerRate_one : alzerRate 1 = 1 := by
  rw [alzerRate_def, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, Real.one_rpow]

/-- Evaluation `alzerSeq 0 = 1`. -/
@[simp, grind =]
theorem alzerSeq_zero : alzerSeq 0 = 1 := by simp [alzerSeq]

/-- At integer shape `a = k + 1`, `alzerRate ((k : ℝ) + 1) = alzerSeq k`. -/
@[simp, grind =]
theorem alzerRate_nat_succ (k : ℕ) : alzerRate ((k : ℝ) + 1) = alzerSeq k := by
  rw [alzerRate_def, alzerSeq_def,
    show ((k : ℝ) + 1) + 1 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial]

/-- Positivity of `alzerRate a` for `0 < a`. -/
theorem alzerRate_pos {a : ℝ} (ha : 0 < a) : 0 < alzerRate a :=
  Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)) _

/-- Positivity of `alzerSeq k` for all `k : ℕ`. -/
theorem alzerSeq_pos (k : ℕ) : 0 < alzerSeq k := by
  rw [← alzerRate_nat_succ]; exact alzerRate_pos (by positivity)

/-- For `1 < a`, `alzerRate a < 1`. -/
theorem alzerRate_lt_one {a : ℝ} (ha : 1 < a) : alzerRate a < 1 := by
  rw [alzerRate_def]
  have hg : 1 < Real.Gamma (a + 1) := by
    have hgt2 : (2 : ℝ) < a + 1 := by linarith
    simpa [Real.Gamma_two] using
      Real.Gamma_strictMonoOn_Ici (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt2.le) hgt2
  exact Real.rpow_lt_one_of_one_lt_of_neg hg (div_neg_of_neg_of_pos (by norm_num) (by linarith))

/-- For `1 ≤ a`, `alzerRate a ≤ 1`. -/
theorem alzerRate_le_one {a : ℝ} (ha : 1 ≤ a) : alzerRate a ≤ 1 := by
  rcases ha.eq_or_lt with rfl | hlt; exacts [by simp, (alzerRate_lt_one hlt).le]

private lemma alzerRate_rpow_neg {a : ℝ} (ha : 0 < a) :
    (alzerRate a) ^ (-a) = Real.Gamma (a + 1) := by
  rw [alzerRate_def, ← Real.rpow_mul (Real.Gamma_pos_of_pos (by linarith)).le,
    show (-1 / a) * (-a) = 1 by field_simp [ha.ne'], Real.rpow_one]

private def alzerDiff (a β x : ℝ) : ℝ :=
  lowerIncompleteGamma a x - Real.Gamma a * (1 - Real.exp (-(β * x))) ^ a

private def alzerPsi (a β x : ℝ) : ℝ :=
  β⁻¹ * Real.exp (-((1 - β) * x)) * (x / (1 - Real.exp (-(β * x)))) ^ (a - 1)

private lemma one_sub_exp_neg_pos {y : ℝ} (hy : 0 < y) : 0 < 1 - Real.exp (-y) := by
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)]

private lemma exp_sub_one_pos {y : ℝ} (hy : 0 < y) : 0 < Real.exp y - 1 := by
  linarith [Real.one_lt_exp_iff.mpr hy]

private lemma hasDerivAt_one_sub_exp_neg_mul (β x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-(β * u))) (β * Real.exp (-(β * x))) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(β * u)) (-β) x := by
    have h0 := (hasDerivAt_id' x).const_mul (-β)
    refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by ring)).congr_deriv (by ring)
  have h2 := h1.exp.const_sub 1
  exact h2.congr_deriv (by ring)

private lemma hasDerivAt_alzerDiff {a β x : ℝ} (ha : 0 < a) (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (alzerDiff a β)
      (β * Real.exp (-(β * x)) * (1 - Real.exp (-(β * x))) ^ (a - 1) *
        (alzerPsi a β x - Real.Gamma (a + 1))) x := by
  have h1 := hasDerivAt_lowerIncompleteGamma ha hx
  have he_pos : 0 < 1 - Real.exp (-(β * x)) := one_sub_exp_neg_pos (mul_pos hβ hx)
  have h2 := ((Real.hasDerivAt_rpow_const (p := a) (Or.inl he_pos.ne')).comp x
    (hasDerivAt_one_sub_exp_neg_mul β x)).const_mul (Real.Gamma a)
  refine (h1.sub h2).congr_deriv ?_
  dsimp [alzerPsi]
  rw [Real.div_rpow hx.le he_pos.le (a - 1), Real.Gamma_add_one ha.ne']
  have hexp_split : Real.exp (-(β * x)) * Real.exp (-((1 - β) * x)) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hne1 : (1 - Real.exp (-(β * x))) ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos he_pos _).ne'
  calc x ^ (a - 1) * Real.exp (-x) -
        Real.Gamma a * (a * (1 - Real.exp (-(β * x))) ^ (a - 1) * (β * Real.exp (-(β * x))))
      = (β * β⁻¹) * (Real.exp (-(β * x)) * Real.exp (-((1 - β) * x))) *
          ((1 - Real.exp (-(β * x))) ^ (a - 1) *
            (x ^ (a - 1) / (1 - Real.exp (-(β * x))) ^ (a - 1))) -
        β * Real.exp (-(β * x)) * (1 - Real.exp (-(β * x))) ^ (a - 1) * (a * Real.Gamma a) := by
          rw [mul_inv_cancel₀ hβ.ne', hexp_split, mul_div_cancel₀ _ hne1]; ring
    _ = β * Real.exp (-(β * x)) * (1 - Real.exp (-(β * x))) ^ (a - 1) *
          (β⁻¹ * Real.exp (-((1 - β) * x)) *
            (x ^ (a - 1) / (1 - Real.exp (-(β * x))) ^ (a - 1)) - a * Real.Gamma a) := by ring

private lemma continuous_alzerDiff {a : ℝ} (ha : 0 < a) (β : ℝ) :
    ContinuousOn (alzerDiff a β) (Ici 0) :=
  (continuous_lowerIncompleteGamma a).continuousOn.sub <| continuousOn_const.mul <|
    (continuousOn_const.sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).rpow_const
      fun _ _ ↦ Or.inr ha.le

private lemma alzerDiff_zero {a : ℝ} (ha : 0 < a) (β : ℝ) : alzerDiff a β 0 = 0 := by
  simp [alzerDiff, Real.zero_rpow ha.ne']

private lemma tendsto_alzerDiff_atTop {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    Tendsto (alzerDiff a β) atTop (𝓝 0) := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(β * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hβ)
  have h1sub : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-(β * x))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp
  have hrpow : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-(β * x))) ^ a) atTop (𝓝 1) := by
    have hc := (Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto.comp h1sub
    simpa [Function.comp_def] using hc
  have hlim := (tendsto_lowerIncompleteGamma_atTop ha).sub (hrpow.const_mul (Real.Gamma a))
  rw [mul_one, sub_self] at hlim
  exact hlim

private lemma strictMonoOn_div_one_sub_exp_neg :
    StrictMonoOn (fun t : ℝ ↦ t / (1 - Real.exp (-t))) (Ioi 0) := by
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ u / (1 - Real.exp (-u)))
        ((Real.exp t - 1 - t) * Real.exp (-t) / (1 - Real.exp (-t)) ^ 2) t := by
    intro t (ht : 0 < t)
    have hden : 1 - Real.exp (-t) ≠ 0 := (one_sub_exp_neg_pos ht).ne'
    have h2 : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t := by
      simpa using ((hasDerivAt_neg t).exp).const_sub 1
    refine ((hasDerivAt_id t).div h2 hden).congr_deriv ?_
    have hexp : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    congr 1
    have hmul : Real.exp t * Real.exp (-t) * Real.exp (-t) = Real.exp (-t) := by rw [hexp, one_mul]
    calc 1 * (1 - Real.exp (-t)) - t * Real.exp (-t)
        = (Real.exp t * Real.exp (-t)) * (1 - Real.exp (-t)) - t * Real.exp (-t) := by rw [hexp]
      _ = (Real.exp t - 1 - t) * Real.exp (-t) := by linear_combination -hmul
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioi] at ht; rw [(hderiv t ht).deriv]
  have hnum : 0 < Real.exp t - 1 - t := by linarith [Real.add_one_lt_exp ht.ne']
  have hden : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  positivity

private lemma alzer_upper_bound {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) :
    regularizedGamma a x ≤ (1 - Real.exp (-x)) ^ a := by
  rcases ha.eq_or_lt with rfl | ha1
  · simp [regularizedGamma_one hx]
  have ha0 : 0 < a := zero_lt_one.trans ha1
  suffices alzerDiff a 1 x ≤ 0 by
    rw [regularizedGamma_eq_div, div_le_iff₀ (Real.Gamma_pos_of_pos ha0), mul_comm]
    dsimp [alzerDiff] at this; rw [one_mul] at this; linarith
  by_contra hpos; push Not at hpos
  have hx0 : 0 < x := by
    rcases hx.eq_or_lt with rfl | hlt
    · rw [alzerDiff_zero ha0] at hpos; exact False.elim (lt_irrefl 0 hpos)
    · exact hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (tendsto_alzerDiff_atTop ha0 one_pos).eventually (gt_mem_nhds hpos)
  set M := max N (x + 1)
  have hMx : x < M := by linarith [le_max_right N (x + 1)]
  have hMval : alzerDiff a 1 M < alzerDiff a 1 x := hN M (le_max_left N (x + 1))
  obtain ⟨c₁, hc₁, hderiv₁⟩ := exists_hasDerivAt_eq_slope (alzerDiff a 1) _ hx0
    ((continuous_alzerDiff ha0 1).mono Icc_subset_Ici_self)
    fun t ht ↦ hasDerivAt_alzerDiff ha0 one_pos ht.1
  rw [alzerDiff_zero ha0, sub_zero, sub_zero] at hderiv₁
  have hfac₁ : 0 < 1 * Real.exp (-(1 * c₁)) * (1 - Real.exp (-(1 * c₁))) ^ (a - 1) :=
    mul_pos (mul_pos one_pos (Real.exp_pos _))
      (Real.rpow_pos_of_pos (one_sub_exp_neg_pos (by linarith [hc₁.1])) _)
  have hpsi₁ : Real.Gamma (a + 1) < alzerPsi a 1 c₁ := by
    have := pos_of_mul_pos_right (hderiv₁.symm ▸ div_pos hpos hx0) hfac₁.le; linarith
  obtain ⟨c₂, hc₂, hderiv₂⟩ := exists_hasDerivAt_eq_slope (alzerDiff a 1) _ hMx
    ((continuous_alzerDiff ha0 1).mono fun t ht ↦ le_trans hx0.le ht.1)
    fun t ht ↦ hasDerivAt_alzerDiff ha0 one_pos (hx0.trans ht.1)
  have hfac₂ : 0 < 1 * Real.exp (-(1 * c₂)) * (1 - Real.exp (-(1 * c₂))) ^ (a - 1) :=
    mul_pos (mul_pos one_pos (Real.exp_pos _))
      (Real.rpow_pos_of_pos (one_sub_exp_neg_pos (by linarith [hx0, hc₂.1])) _)
  have hpsi₂ : alzerPsi a 1 c₂ < Real.Gamma (a + 1) := by
    have := neg_of_mul_neg_right
      (hderiv₂.symm ▸ div_neg_of_neg_of_pos (sub_neg.mpr hMval) (sub_pos.mpr hMx)) hfac₂.le
    linarith
  have hc12 : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hmono : alzerPsi a 1 c₁ < alzerPsi a 1 c₂ := by
    dsimp [alzerPsi]; simp only [inv_one, sub_self, zero_mul, neg_zero, Real.exp_zero, one_mul]
    exact Real.rpow_lt_rpow (div_pos hc₁.1 (one_sub_exp_neg_pos hc₁.1)).le
      (strictMonoOn_div_one_sub_exp_neg hc₁.1 (hc₁.1.trans hc12) hc12) (by linarith)
  linarith

private lemma sq_mul_exp_lt_exp_sub_one_sq {t : ℝ} (ht : 0 < t) :
    t ^ 2 * Real.exp t < (Real.exp t - 1) ^ 2 := by
  have half_pos : 0 < t / 2 := by positivity
  let w : ℝ → ℝ := fun u ↦ Real.exp u - Real.exp (-u) - 2 * u
  have hw_deriv : ∀ u : ℝ, HasDerivAt w (Real.exp u + Real.exp (-u) - 2) u := fun u ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp
    exact (((Real.hasDerivAt_exp u).sub h2).sub ((hasDerivAt_id u).const_mul 2)).congr_deriv
      (by ring)
  have hw_mono : StrictMonoOn w (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hw_deriv u).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Ici] at hu; rw [(hw_deriv u).deriv]
    have hprod : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq : 0 < (Real.exp u - 1) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hu).ne')
    nlinarith [Real.exp_pos u]
  have hw_pos : 0 < w (t / 2) := by
    simpa [w] using hw_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr half_pos.le) half_pos
  have hlt : t * Real.exp (t / 2) < Real.exp t - 1 := by
    have hmul : 0 < w (t / 2) * Real.exp (t / 2) := mul_pos hw_pos (Real.exp_pos _)
    have hexp1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
      rw [← Real.exp_add, add_halves]
    have hexp2 : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    dsimp [w] at hmul; nlinarith
  have hsq_lt : (t * Real.exp (t / 2)) ^ 2 < (Real.exp t - 1) ^ 2 :=
    pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
  have hexpsq : (Real.exp (t / 2)) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add, add_halves]
  rwa [mul_pow, hexpsq] at hsq_lt

private lemma strictAntiOn_inv_sub_inv_exp_sub_one :
    StrictAntiOn (fun t : ℝ ↦ t⁻¹ - (Real.exp t - 1)⁻¹) (Ioi 0) := by
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ s⁻¹ - (Real.exp s - 1)⁻¹)
        ((t ^ 2 * Real.exp t - (Real.exp t - 1) ^ 2) / (t ^ 2 * (Real.exp t - 1) ^ 2)) t := by
    intro t (ht : 0 < t)
    have hd : Real.exp t - 1 ≠ 0 := (exp_sub_one_pos ht).ne'
    refine ((hasDerivAt_inv ht.ne').sub (((Real.hasDerivAt_exp t).sub_const 1).inv hd)).congr_deriv
      ?_
    field_simp [show t ^ 2 ≠ 0 by positivity, show (Real.exp t - 1) ^ 2 ≠ 0 by positivity]; ring
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioi] at ht; rw [(hderiv t ht).deriv]
  have hd : 0 < Real.exp t - 1 := exp_sub_one_pos ht
  exact div_neg_of_neg_of_pos (sub_neg.mpr (sq_mul_exp_lt_exp_sub_one_sq ht))
    (mul_pos (sq_pos_of_pos ht) (sq_pos_of_pos hd))

private def alzerLogPsi (a β x : ℝ) : ℝ :=
  -Real.log β - (1 - β) * x + (a - 1) * (Real.log x - Real.log (1 - Real.exp (-(β * x))))

private lemma exp_alzerLogPsi {a β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    Real.exp (alzerLogPsi a β x) = alzerPsi a β x := by
  have he : 0 < 1 - Real.exp (-(β * x)) := one_sub_exp_neg_pos (mul_pos hβ hx)
  dsimp [alzerLogPsi, alzerPsi]
  rw [sub_eq_add_neg (-Real.log β), Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hβ,
    ← neg_mul, Real.rpow_def_of_pos (div_pos hx he), Real.log_div hx.ne' he.ne',
    mul_comm (Real.log x - _)]

private lemma hasDerivAt_alzerLogPsi {a β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (alzerLogPsi a β)
      (-(1 - β) + (a - 1) * β * ((β * x)⁻¹ - (Real.exp (β * x) - 1)⁻¹)) x := by
  have he : 0 < 1 - Real.exp (-(β * x)) := one_sub_exp_neg_pos (mul_pos hβ hx)
  have h1 : HasDerivAt (fun u : ℝ ↦ -Real.log β - (1 - β) * u) (-(1 - β)) x := by
    simpa using ((hasDerivAt_id' x).const_mul (1 - β)).const_sub (-Real.log β)
  have hlog2 := (hasDerivAt_one_sub_exp_neg_mul β x).log he.ne'
  have h2 := ((Real.hasDerivAt_log hx.ne').sub hlog2).const_mul (a - 1)
  refine (h1.add h2).congr_deriv ?_
  have hd2 : Real.exp (β * x) - 1 ≠ 0 := (exp_sub_one_pos (mul_pos hβ hx)).ne'
  have hexp_id : Real.exp (-(β * x)) / (1 - Real.exp (-(β * x))) = (Real.exp (β * x) - 1)⁻¹ := by
    have hprod : Real.exp (-(β * x)) * Real.exp (β * x) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [div_eq_iff he.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ hd2]; linarith
  have hbx : β * (β * x)⁻¹ = x⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  calc -(1 - β) + (a - 1) * (x⁻¹ - β * Real.exp (-(β * x)) / (1 - Real.exp (-(β * x))))
      = -(1 - β) + (a - 1) * (β * (β * x)⁻¹ -
          β * (Real.exp (-(β * x)) / (1 - Real.exp (-(β * x))))) := by
          rw [hbx, mul_div_assoc]
    _ = -(1 - β) + (a - 1) * β * ((β * x)⁻¹ - (Real.exp (β * x) - 1)⁻¹) := by
          rw [hexp_id]; ring

private lemma strictAntiOn_deriv_alzerLogPsi {a β : ℝ} (ha : 1 < a) (hβ : 0 < β) :
    StrictAntiOn (fun x : ℝ ↦ -(1 - β) + (a - 1) * β * ((β * x)⁻¹ - (Real.exp (β * x) - 1)⁻¹))
      (Ioi 0) := fun _ hx _ hy hxy ↦ by
  have hlt := strictAntiOn_inv_sub_inv_exp_sub_one (mul_pos hβ hx) (mul_pos hβ hy)
    (mul_lt_mul_of_pos_left hxy hβ)
  linarith [mul_lt_mul_of_pos_left hlt (mul_pos (by linarith : 0 < a - 1) hβ)]

private lemma tendsto_div_one_sub_exp_neg_nhdsGT_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ ↦ x / (1 - Real.exp (-(β * x)))) (𝓝[>] 0) (𝓝 β⁻¹) := by
  have hinner : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-(β * u))) β 0 := by
    simpa using (hasDerivAt_one_sub_exp_neg_mul β 0)
  refine (hinner.tendsto_slope_zero_right.inv₀ hβ.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [smul_eq_mul, zero_add, mul_zero, neg_zero, Real.exp_zero, sub_self, sub_zero,
    div_eq_inv_mul]
  field_simp [hx.ne', (one_sub_exp_neg_pos (mul_pos hβ hx)).ne']

private lemma tendsto_alzerPsi_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (alzerPsi a (alzerRate a)) (𝓝[>] 0) (𝓝 (Real.Gamma (a + 1))) := by
  set β := alzerRate a
  have hβ : 0 < β := alzerRate_pos ha
  have hc : Continuous (fun x : ℝ ↦ β⁻¹ * Real.exp (-((1 - β) * x))) := by fun_prop
  have h1 : Tendsto (fun x : ℝ ↦ β⁻¹ * Real.exp (-((1 - β) * x))) (𝓝[>] 0) (𝓝 β⁻¹) := by
    simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have h2 : Tendsto (fun x : ℝ ↦ (x / (1 - Real.exp (-(β * x)))) ^ (a - 1))
      (𝓝[>] 0) (𝓝 (β⁻¹ ^ (a - 1))) :=
    ((Real.continuousAt_rpow_const β⁻¹ (a - 1) (Or.inl (inv_ne_zero hβ.ne'))).tendsto).comp
      (tendsto_div_one_sub_exp_neg_nhdsGT_zero hβ)
  have hprod := h1.mul h2
  have hval : β⁻¹ * β⁻¹ ^ (a - 1) = Real.Gamma (a + 1) := by
    rw [← Real.rpow_one_add' (inv_pos.mpr hβ).le (by linarith),
      show 1 + (a - 1) = a by ring, Real.inv_rpow hβ.le, ← Real.rpow_neg hβ.le]
    exact alzerRate_rpow_neg ha
  rwa [hval] at hprod

private lemma alzer_lower_bound {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) :
    (1 - Real.exp (-(alzerRate a * x))) ^ a ≤ regularizedGamma a x := by
  rcases ha.eq_or_lt with rfl | ha1
  · simp [regularizedGamma_one hx]
  have ha0 : 0 < a := zero_lt_one.trans ha1
  set β := alzerRate a
  have hβ0 : 0 < β := alzerRate_pos ha0
  suffices 0 ≤ alzerDiff a β x by
    rw [regularizedGamma_eq_div, le_div_iff₀ (Real.Gamma_pos_of_pos ha0), mul_comm]
    dsimp [alzerDiff] at this; linarith
  by_contra hneg; push Not at hneg
  have hx0 : 0 < x := by
    rcases hx.eq_or_lt with rfl | hlt
    · rw [alzerDiff_zero ha0] at hneg; exact False.elim (lt_irrefl 0 hneg)
    · exact hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (tendsto_alzerDiff_atTop ha0 hβ0).eventually (lt_mem_nhds hneg)
  set M := max N (x + 1)
  have hMx : x < M := by linarith [le_max_right N (x + 1)]
  have hMval : alzerDiff a β x < alzerDiff a β M := hN M (le_max_left N (x + 1))
  obtain ⟨c₁, hc₁, hderiv₁⟩ := exists_hasDerivAt_eq_slope (alzerDiff a β) _ hx0
    ((continuous_alzerDiff ha0 β).mono Icc_subset_Ici_self)
    fun t ht ↦ hasDerivAt_alzerDiff ha0 hβ0 ht.1
  rw [alzerDiff_zero ha0, sub_zero, sub_zero] at hderiv₁
  have hfac₁ : 0 < β * Real.exp (-(β * c₁)) * (1 - Real.exp (-(β * c₁))) ^ (a - 1) :=
    mul_pos (mul_pos hβ0 (Real.exp_pos _))
      (Real.rpow_pos_of_pos (one_sub_exp_neg_pos (mul_pos hβ0 hc₁.1)) _)
  have hpsi₁ : alzerPsi a β c₁ < Real.Gamma (a + 1) := by
    have := neg_of_mul_neg_right (hderiv₁.symm ▸ div_neg_of_neg_of_pos hneg hx0) hfac₁.le
    linarith
  obtain ⟨c₂, hc₂, hderiv₂⟩ := exists_hasDerivAt_eq_slope (alzerDiff a β) _ hMx
    ((continuous_alzerDiff ha0 β).mono fun t ht ↦ le_trans hx0.le ht.1)
    fun t ht ↦ hasDerivAt_alzerDiff ha0 hβ0 (hx0.trans ht.1)
  have hfac₂ : 0 < β * Real.exp (-(β * c₂)) * (1 - Real.exp (-(β * c₂))) ^ (a - 1) :=
    mul_pos (mul_pos hβ0 (Real.exp_pos _))
      (Real.rpow_pos_of_pos (one_sub_exp_neg_pos (mul_pos hβ0 (hx0.trans hc₂.1))) _)
  have hpsi₂ : Real.Gamma (a + 1) < alzerPsi a β c₂ := by
    have := pos_of_mul_pos_right
      (hderiv₂.symm ▸ div_pos (sub_pos.mpr hMval) (sub_pos.mpr hMx)) hfac₂.le
    linarith
  have htend_log : Tendsto (alzerLogPsi a β) (𝓝[>] 0) (𝓝 (Real.log (Real.Gamma (a + 1)))) := by
    have hcont := (Real.continuousAt_log
      (Real.Gamma_pos_of_pos (by positivity : 0 < a + 1)).ne').tendsto
    refine (hcont.comp (tendsto_alzerPsi_nhdsGT_zero ha0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Function.comp_apply, ← exp_alzerLogPsi hβ0 ht, Real.log_exp]
  have hlog₁ : alzerLogPsi a β c₁ < Real.log (Real.Gamma (a + 1)) := by
    rw [← Real.log_exp (alzerLogPsi a β c₁), exp_alzerLogPsi hβ0 hc₁.1]
    exact Real.log_lt_log (by rw [← exp_alzerLogPsi hβ0 hc₁.1]; exact Real.exp_pos _) hpsi₁
  have hlog₂ : Real.log (Real.Gamma (a + 1)) < alzerLogPsi a β c₂ := by
    rw [← Real.log_exp (alzerLogPsi a β c₂), exp_alzerLogPsi hβ0 (hx0.trans hc₂.1)]
    exact Real.log_lt_log (Real.Gamma_pos_of_pos (by positivity : 0 < a + 1)) hpsi₂
  obtain ⟨c₀, ⟨hc₀_val, hc₀_lt⟩, hc₀_pos⟩ :=
    (((htend_log.eventually (lt_mem_nhds hlog₁)).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hc₁.1))).and
      self_mem_nhdsWithin).exists
  obtain ⟨ξ₁, hξ₁, hdξ₁⟩ := exists_hasDerivAt_eq_slope (alzerLogPsi a β) _ hc₀_lt
    (fun t ht ↦
      (hasDerivAt_alzerLogPsi hβ0 (hc₀_pos.trans_le ht.1)).continuousAt.continuousWithinAt)
    fun t ht ↦ hasDerivAt_alzerLogPsi hβ0 (hc₀_pos.trans ht.1)
  have hsl₁ : (alzerLogPsi a β c₁ - alzerLogPsi a β c₀) / (c₁ - c₀) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hc₀_val) (sub_pos.mpr hc₀_lt)
  have hc12 : c₁ < c₂ := hc₁.2.trans hc₂.1
  obtain ⟨ξ₂, hξ₂, hdξ₂⟩ := exists_hasDerivAt_eq_slope (alzerLogPsi a β) _ hc12
    (fun t ht ↦ (hasDerivAt_alzerLogPsi hβ0 (hc₁.1.trans_le ht.1)).continuousAt.continuousWithinAt)
    fun t ht ↦ hasDerivAt_alzerLogPsi hβ0 (hc₁.1.trans ht.1)
  have hsl₂ : 0 < (alzerLogPsi a β c₂ - alzerLogPsi a β c₁) / (c₂ - c₁) :=
    div_pos (sub_pos.mpr (hlog₁.trans hlog₂)) (sub_pos.mpr hc12)
  have hanti := strictAntiOn_deriv_alzerLogPsi ha1 hβ0 (hc₀_pos.trans hξ₁.1)
    (hc₁.1.trans hξ₂.1) (hξ₁.2.trans hξ₂.1)
  dsimp only at hanti; linarith

/-- Alzer's exponential bounds for `TauCeti.regularizedGamma`:
for all `1 ≤ a` and `0 ≤ x`,
`(1 - exp (-alzerRate a * x)) ^ a ≤ P(a, x) ≤ (1 - exp (-x)) ^ a`. -/
theorem regularizedGamma_alzer_bounds {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) :
    (1 - Real.exp (-alzerRate a * x)) ^ a ≤ regularizedGamma a x ∧
      regularizedGamma a x ≤ (1 - Real.exp (-x)) ^ a := by
  rw [neg_mul]; exact ⟨alzer_lower_bound ha hx, alzer_upper_bound ha hx⟩

/-- Dual Alzer exponential bounds for `Real.regularizedUpperGamma`:
for all `1 ≤ a` and `0 ≤ x`,
`1 - (1 - exp (-x)) ^ a ≤ Q(a, x) ≤ 1 - (1 - exp (-alzerRate a * x)) ^ a`. -/
theorem regularizedUpperGamma_alzer_bounds {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) :
    1 - (1 - Real.exp (-x)) ^ a ≤ Real.regularizedUpperGamma a x ∧
      Real.regularizedUpperGamma a x ≤ 1 - (1 - Real.exp (-alzerRate a * x)) ^ a := by
  rw [Real.regularizedUpperGamma_eq_one_sub (lt_of_lt_of_le zero_lt_one ha)]
  obtain ⟨hlow, hhigh⟩ := regularizedGamma_alzer_bounds ha hx
  exact ⟨by linarith, by linarith⟩

/-- Integer-shape specialization of Alzer's lower regularized gamma bounds at `a = (k : ℝ) + 1`
with rate `alzerSeq k`. -/
theorem regularizedGamma_alzer_nat_bounds (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 - Real.exp (-alzerSeq k * x)) ^ (k + 1) ≤ regularizedGamma ((k : ℝ) + 1) x ∧
      regularizedGamma ((k : ℝ) + 1) x ≤ (1 - Real.exp (-x)) ^ (k + 1) := by
  obtain ⟨hlow, hhigh⟩ := regularizedGamma_alzer_bounds
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 1) hx
  rw [alzerRate_nat_succ, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at hlow
  rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at hhigh
  exact ⟨by simpa [Nat.cast_succ] using hlow, by simpa [Nat.cast_succ] using hhigh⟩

/-- Integer-shape specialization of Alzer's upper regularized gamma bounds at `a = (k : ℝ) + 1`
with rate `alzerSeq k`. -/
theorem regularizedUpperGamma_alzer_nat_bounds (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 - (1 - Real.exp (-x)) ^ (k + 1) ≤ Real.regularizedUpperGamma ((k : ℝ) + 1) x ∧
      Real.regularizedUpperGamma ((k : ℝ) + 1) x ≤
        1 - (1 - Real.exp (-alzerSeq k * x)) ^ (k + 1) := by
  rw [Real.regularizedUpperGamma_eq_one_sub (by positivity)]
  obtain ⟨hlow, hhigh⟩ := regularizedGamma_alzer_nat_bounds k hx
  exact ⟨by linarith, by linarith⟩

/-- Counterexample showing that the shape `a` and rate index `k + 1` in Alzer's lower bound
cannot be decoupled: at `a = 2, k = 0, x = 1`, `(1 - exp (-s_1 * 1)) ^ 2 > P(2, 1)`. -/
theorem not_regularizedGamma_alzer_decoupled :
    ¬ ((1 - Real.exp (-alzerSeq 0 * 1)) ^ (2 : ℝ) ≤ regularizedGamma 2 1) := by
  rw [alzerSeq_zero, neg_one_mul, Real.rpow_two]
  have hP2 : regularizedGamma 2 1 = 1 - 2 * Real.exp (-1) := by
    have h := regularizedGamma_natCast (n := 2) (by decide) zero_le_one
    norm_num [Finset.sum_range_succ] at h; linarith
  rw [hP2]
  intro hle
  nlinarith [sq_pos_of_pos (Real.exp_pos (-1))]

/-- Shape-tail limit `lim_{k → ∞} Q(k + 1, x) = 1` for every `x : ℝ`. -/
theorem tendsto_regularizedUpperGamma_nat_add_one (x : ℝ) :
    Tendsto (fun k : ℕ ↦ Real.regularizedUpperGamma ((k : ℝ) + 1) x) atTop (𝓝 1) := by
  rcases le_or_gt x 0 with hx | hx
  · exact tendsto_const_nhds.congr fun k ↦
      (Real.regularizedUpperGamma_of_nonpos_right (by positivity) hx).symm
  · have hpow : Tendsto (fun k : ℕ ↦ (1 - Real.exp (-x)) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (one_sub_exp_neg_pos hx).le
        (by linarith [Real.exp_pos (-x)])).comp (tendsto_add_atTop_nat 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hpow) tendsto_const_nhds
      (fun k ↦ (regularizedUpperGamma_alzer_nat_bounds k hx.le).1)
      (fun k ↦ Real.regularizedUpperGamma_le_one _ _)

/-! ### 2. Mitrinović's exponential remainder bound -/

/-- Taylor remainder of the exponential series after `n` terms:
`I_n(x) = exp x - ∑ k ∈ Finset.range (n + 1), x ^ k / k!`. -/
def expTaylorRemainder (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp x - ∑ k ∈ range (n + 1), x ^ k / (k ! : ℝ)

/-- Definitional unfolding of `expTaylorRemainder`. -/
theorem expTaylorRemainder_def (n : ℕ) (x : ℝ) :
    expTaylorRemainder n x = Real.exp x - ∑ k ∈ range (n + 1), x ^ k / (k ! : ℝ) := by rfl

/-- Evaluation `expTaylorRemainder n 0 = 0`. -/
@[simp, grind =]
theorem expTaylorRemainder_zero (n : ℕ) : expTaylorRemainder n 0 = 0 := by
  rw [expTaylorRemainder_def, Real.exp_zero, sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · simp

/-- Exact identity `expTaylorRemainder n x = exp x * P(n + 1, x)` for `0 ≤ x`. -/
theorem expTaylorRemainder_eq_exp_mul_regularizedGamma (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    expTaylorRemainder n x = Real.exp x * regularizedGamma ((n : ℝ) + 1) x := by
  have h := regularizedGamma_natCast (Nat.succ_ne_zero n) hx
  rw [Nat.cast_succ] at h
  rw [h, expTaylorRemainder_def]
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp x - ∑ k ∈ range (n + 1), x ^ k / (k ! : ℝ)
      = Real.exp x - (Real.exp x * Real.exp (-x)) * ∑ k ∈ range (n + 1), x ^ k / (k ! : ℝ) := by
          rw [hexp, one_mul]
    _ = Real.exp x * (1 - Real.exp (-x) * ∑ k ∈ range (n + 1), x ^ k / (k ! : ℝ)) := by ring

/-- Power-series tail representation for `expTaylorRemainder n x`. -/
theorem hasSum_expTaylorRemainder (n : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ ↦ x ^ (n + 1 + j) / ((n + 1 + j)! : ℝ)) (expTaylorRemainder n x) := by
  have hexp : HasSum (fun k : ℕ ↦ x ^ k / (k ! : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  rw [expTaylorRemainder_def]
  exact ((hasSum_nat_add_iff' (n + 1)).mpr hexp).congr_fun fun j ↦ by rw [add_comm j (n + 1)]

/-- Lower bound `x ^ (n + 1) / (n + 1)! ≤ expTaylorRemainder n x` for `0 ≤ x`. -/
theorem pow_div_factorial_le_expTaylorRemainder (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ (n + 1) / ((n + 1)! : ℝ) ≤ expTaylorRemainder n x := by
  simpa using le_hasSum (hasSum_expTaylorRemainder n x) 0
    fun _ _ ↦ div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _)

/-- Strict lower bound `x ^ (n + 1) / (n + 1)! < expTaylorRemainder n x` for `0 < x`. -/
theorem pow_div_factorial_lt_expTaylorRemainder (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ (n + 1) / ((n + 1)! : ℝ) < expTaylorRemainder n x := by
  have hsum_two := sum_le_hasSum (range 2)
    (fun _ _ ↦ div_nonneg (pow_nonneg hx.le _) (Nat.cast_nonneg _)) (hasSum_expTaylorRemainder n x)
  rw [sum_range_succ, sum_range_one, add_zero] at hsum_two
  have hpos : 0 < x ^ (n + 1 + 1) / ((n + 1 + 1)! : ℝ) :=
    div_pos (pow_pos hx _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  linarith

/-- Mitrinović's strict rational upper bound for `0 < x < n + 2` (Mitrinović 1970, 3.8.25). -/
theorem expTaylorRemainder_lt (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hxn : x < (n : ℝ) + 2) :
    expTaylorRemainder n x <
      ((n : ℝ) + 2) / ((n : ℝ) + 2 - x) * (x ^ (n + 1) / ((n + 1)! : ℝ)) := by
  set r : ℝ := x / ((n : ℝ) + 2)
  have hr0 : 0 < r := div_pos hx0 (by positivity)
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr hxn
  have hgeom := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (x ^ (n + 1) / ((n + 1)! : ℝ))
  have hval : x ^ (n + 1) / ((n + 1)! : ℝ) * (1 - r)⁻¹ =
      ((n : ℝ) + 2) / ((n : ℝ) + 2 - x) * (x ^ (n + 1) / ((n + 1)! : ℝ)) := by
    have h1sub : 1 - r = ((n : ℝ) + 2 - x) / ((n : ℝ) + 2) := by
      dsimp [r]; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]
    rw [h1sub, inv_div, mul_comm]
  rw [← hval]
  have hfac_le : ∀ j : ℕ, ((n + 1)! : ℝ) * ((n : ℝ) + 2) ^ j ≤ ((n + 1 + j)! : ℝ) := fun j ↦ by
    induction j with
    | zero => simp
    | succ m ih =>
      have hmn : (n : ℝ) + 2 ≤ (n : ℝ) + 1 + (m : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have h1 : ((n + 1)! : ℝ) * ((n : ℝ) + 2) ^ m * ((n : ℝ) + 2) ≤
          ((n + 1 + m)! : ℝ) * ((n : ℝ) + 1 + (m : ℝ) + 1) :=
        mul_le_mul ih hmn (by positivity) (by positivity)
      have hL : ((n + 1)! : ℝ) * ((n : ℝ) + 2) ^ (m + 1) =
          ((n + 1)! : ℝ) * ((n : ℝ) + 2) ^ m * ((n : ℝ) + 2) := by rw [pow_succ]; ring
      have hR : ((n + 1 + (m + 1))! : ℝ) =
          ((n + 1 + m)! : ℝ) * ((n : ℝ) + 1 + (m : ℝ) + 1) := by
        rw [show n + 1 + (m + 1) = (n + 1 + m) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      exact hL.le.trans (h1.trans hR.symm.le)
  have hterm_le : ∀ j : ℕ,
      x ^ (n + 1 + j) / ((n + 1 + j)! : ℝ) ≤ x ^ (n + 1) / ((n + 1)! : ℝ) * r ^ j := fun j ↦ by
    dsimp [r]; rw [div_pow, pow_add, div_mul_div_comm]
    exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hx0.le _) (pow_nonneg hx0.le _))
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)) (hfac_le j)
  have hterm2_lt :
      x ^ (n + 1 + 2) / ((n + 1 + 2)! : ℝ) < x ^ (n + 1) / ((n + 1)! : ℝ) * r ^ 2 := by
    dsimp [r]; rw [div_pow, pow_add, div_mul_div_comm]
    refine div_lt_div_of_pos_left (mul_pos (pow_pos hx0 _) (pow_pos hx0 _))
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)) ?_
    have hfac2 : (n + 1 + 2)! = (n + 3) * (n + 2) * (n + 1)! := by
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.factorial_succ,
        show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ]; ring
    rw [hfac2]; push_cast
    have hf_pos : (0 : ℝ) < ((n + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    nlinarith
  have h2 := le_hasSum (hgeom.sub (hasSum_expTaylorRemainder n x)) 2
    fun j _ ↦ sub_nonneg.mpr (hterm_le j)
  linarith [hterm2_lt]

/-- Mitrinović's two-sided bounds on `P(k + 1, x)`:
for all `k : ℕ` and `0 ≤ x ≤ (k + 2) / 2`,
`x ^ (k + 1) * exp (-x) / (k + 1)! ≤ P(k + 1, x) ≤ 2 * x ^ (k + 1) * exp (-x) / (k + 1)!`. -/
theorem regularizedGamma_mitrinovic_bounds (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hxk : x ≤ ((k : ℝ) + 2) / 2) :
    x ^ (k + 1) * Real.exp (-x) / ((k + 1)! : ℝ) ≤ regularizedGamma ((k : ℝ) + 1) x ∧
      regularizedGamma ((k : ℝ) + 1) x ≤
        2 * x ^ (k + 1) * Real.exp (-x) / ((k + 1)! : ℝ) := by
  have hexp_inv : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hP : regularizedGamma ((k : ℝ) + 1) x = Real.exp (-x) * expTaylorRemainder k x := by
    rw [expTaylorRemainder_eq_exp_mul_regularizedGamma k hx0, ← mul_assoc, hexp_inv, one_mul]
  rw [hP]
  constructor
  · calc x ^ (k + 1) * Real.exp (-x) / ((k + 1)! : ℝ)
        = Real.exp (-x) * (x ^ (k + 1) / ((k + 1)! : ℝ)) := by ring
      _ ≤ Real.exp (-x) * expTaylorRemainder k x :=
          mul_le_mul_of_nonneg_left (pow_div_factorial_le_expTaylorRemainder k hx0)
            (Real.exp_nonneg _)
  · rcases hx0.eq_or_lt with rfl | hx_pos
    · simp [zero_pow (Nat.succ_ne_zero k)]
    · have hmit := (expTaylorRemainder_lt k hx_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).le
      have hrat : ((k : ℝ) + 2) / ((k : ℝ) + 2 - x) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hupper : expTaylorRemainder k x ≤ 2 * (x ^ (k + 1) / ((k + 1)! : ℝ)) :=
        hmit.trans (mul_le_mul_of_nonneg_right hrat (by positivity))
      calc Real.exp (-x) * expTaylorRemainder k x
          ≤ Real.exp (-x) * (2 * (x ^ (k + 1) / ((k + 1)! : ℝ))) :=
            mul_le_mul_of_nonneg_left hupper (Real.exp_nonneg _)
        _ = 2 * x ^ (k + 1) * Real.exp (-x) / ((k + 1)! : ℝ) := by ring

/-- Strictness of Mitrinović's two-sided bounds on `P(k + 1, x)` for `0 < x ≤ (k + 2) / 2`. -/
theorem regularizedGamma_mitrinovic_strict_bounds (k : ℕ) {x : ℝ} (hx0 : 0 < x)
    (hxk : x ≤ ((k : ℝ) + 2) / 2) :
    x ^ (k + 1) * Real.exp (-x) / ((k + 1)! : ℝ) < regularizedGamma ((k : ℝ) + 1) x ∧
      regularizedGamma ((k : ℝ) + 1) x <
        2 * x ^ (k + 1) * Real.exp (-x) / ((k + 1)! : ℝ) := by
  have hexp_inv : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hP : regularizedGamma ((k : ℝ) + 1) x = Real.exp (-x) * expTaylorRemainder k x := by
    rw [expTaylorRemainder_eq_exp_mul_regularizedGamma k hx0.le, ← mul_assoc, hexp_inv, one_mul]
  rw [hP]
  constructor
  · calc x ^ (k + 1) * Real.exp (-x) / ((k + 1)! : ℝ)
        = Real.exp (-x) * (x ^ (k + 1) / ((k + 1)! : ℝ)) := by ring
      _ < Real.exp (-x) * expTaylorRemainder k x :=
          mul_lt_mul_of_pos_left (pow_div_factorial_lt_expTaylorRemainder k hx0) (Real.exp_pos _)
  · have hmit := expTaylorRemainder_lt k hx0 (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hrat : ((k : ℝ) + 2) / ((k : ℝ) + 2 - x) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hupper : expTaylorRemainder k x < 2 * (x ^ (k + 1) / ((k + 1)! : ℝ)) :=
      hmit.trans_le (mul_le_mul_of_nonneg_right hrat (by positivity))
    calc Real.exp (-x) * expTaylorRemainder k x
        < Real.exp (-x) * (2 * (x ^ (k + 1) / ((k + 1)! : ℝ))) :=
          mul_lt_mul_of_pos_left hupper (Real.exp_pos _)
      _ = 2 * x ^ (k + 1) * Real.exp (-x) / ((k + 1)! : ℝ) := by ring

/-- Exact equality characterization in Mitrinović's regularized gamma bounds: equality in either
bound holds iff `x = 0` on `[0, (k + 2) / 2]`. -/
theorem regularizedGamma_mitrinovic_eq_iff (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hxk : x ≤ ((k : ℝ) + 2) / 2) :
    (regularizedGamma ((k : ℝ) + 1) x = x ^ (k + 1) * Real.exp (-x) / ((k + 1)! : ℝ) ↔ x = 0) ∧
    (regularizedGamma ((k : ℝ) + 1) x = 2 * x ^ (k + 1) * Real.exp (-x) / ((k + 1)! : ℝ) ↔
      x = 0) := by
  constructor
  · constructor
    · intro h; by_contra hne
      exact (regularizedGamma_mitrinovic_strict_bounds k
        (lt_of_le_of_ne hx0 (Ne.symm hne)) hxk).1.ne' h
    · rintro rfl; simp [zero_pow (Nat.succ_ne_zero k)]
  · constructor
    · intro h; by_contra hne
      exact (regularizedGamma_mitrinovic_strict_bounds k
        (lt_of_le_of_ne hx0 (Ne.symm hne)) hxk).2.ne h
    · rintro rfl; simp [zero_pow (Nat.succ_ne_zero k)]

/-! ### 3. Gaussian power-series integration and Gamma recurrences -/

/-- Exact evaluation `P(1 / 2, q) = 2 * Φ(√(2 * q)) - 1` for `0 ≤ q`. -/
theorem regularizedGamma_one_half_eq_cdf {q : ℝ} (hq : 0 ≤ q) :
    regularizedGamma (1 / 2) q = 2 * cdf (gaussianReal 0 1) √(2 * q) - 1 := by
  have h1 : Real.erf √q = regularizedGamma (1 / 2) q := by
    rw [Real.erf_eq_regularizedGamma_half_sq (Real.sqrt_nonneg q), Real.sq_sqrt hq]
  have h2 : cdf (gaussianReal 0 1) √(2 * q) = (1 + Real.erf √q) / 2 := by
    rw [cdf_gaussianReal_zero_one, Real.sqrt_mul zero_le_two,
      mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]
  linarith

/-- Base case `Q(1 / 2, q) = 2 * (1 - Φ(√(2 * q)))` for `0 ≤ q`. -/
theorem regularizedUpperGamma_one_half_eq {q : ℝ} (hq : 0 ≤ q) :
    Real.regularizedUpperGamma (1 / 2) q = 2 * (1 - cdf (gaussianReal 0 1) √(2 * q)) := by
  rw [Real.regularizedUpperGamma_eq_one_sub (by norm_num),
    regularizedGamma_one_half_eq_cdf hq]; ring

/-- Half-integer incomplete-gamma auxiliary sequence
$\hat{b}_k(q) = q^{k - 1 / 2} e^{-q} / \Gamma(k + 1 / 2)$. -/
def halfIntGammaTerm (q : ℝ) (k : ℕ) : ℝ :=
  q ^ ((k : ℝ) - 1 / 2) * Real.exp (-q) / Real.Gamma ((k : ℝ) + 1 / 2)

/-- Definitional unfolding of `halfIntGammaTerm`. -/
theorem halfIntGammaTerm_def (q : ℝ) (k : ℕ) :
    halfIntGammaTerm q k =
      q ^ ((k : ℝ) - 1 / 2) * Real.exp (-q) / Real.Gamma ((k : ℝ) + 1 / 2) := by rfl

/-- Initial value $\hat{b}_0(q) = e^{-q} / \sqrt{q \pi}$ for $q > 0$. -/
theorem halfIntGammaTerm_zero {q : ℝ} (hq : 0 < q) :
    halfIntGammaTerm q 0 = Real.exp (-q) / √(q * Real.pi) := by
  rw [halfIntGammaTerm_def, Nat.cast_zero, zero_sub, zero_add, Real.rpow_neg hq.le,
    ← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq, Real.sqrt_mul hq.le Real.pi, inv_mul_eq_div,
    div_div]

/-- Multiplicative step $\hat{b}_{k+1}(q) = q\,\hat{b}_k(q) / (k + 1 / 2)$ for $q > 0$. -/
theorem halfIntGammaTerm_succ (k : ℕ) {q : ℝ} (hq : 0 < q) :
    halfIntGammaTerm q (k + 1) = q * halfIntGammaTerm q k / ((k : ℝ) + 1 / 2) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  have hG : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  rw [halfIntGammaTerm_def, halfIntGammaTerm_def, Nat.cast_succ,
    show (k : ℝ) + 1 - 1 / 2 = ((k : ℝ) - 1 / 2) + 1 by ring, Real.rpow_add_one hq.ne',
    show (k : ℝ) + 1 + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring, Real.Gamma_add_one hk.ne']
  field_simp [hk.ne', hG]

/-- Forward recurrence for half-integer upper regularized incomplete gamma `Q(k + 1 / 2, q)`. -/
theorem regularizedUpperGamma_nat_add_one_half_succ (k : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    Real.regularizedUpperGamma ((k + 1 : ℕ) + 1 / 2) q =
      Real.regularizedUpperGamma ((k : ℝ) + 1 / 2) q + halfIntGammaTerm q (k + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  rw [halfIntGammaTerm_def, Real.regularizedUpperGamma_eq_one_sub (by positivity),
    Real.regularizedUpperGamma_eq_one_sub hk, Nat.cast_succ,
    show (k : ℝ) + 1 - 1 / 2 = (k : ℝ) + 1 / 2 by ring,
    show (k : ℝ) + 1 + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring,
    regularizedGamma_add_one hk hq]; ring

/-- Base case `Q(1, q) = exp (-q)` for `0 ≤ q`. -/
theorem regularizedUpperGamma_one_eq {q : ℝ} (hq : 0 ≤ q) :
    Real.regularizedUpperGamma 1 q = Real.exp (-q) :=
  Real.regularizedUpperGamma_one_left hq

/-- Forward recurrence for integer upper regularized incomplete gamma `Q(k + 2, q)`. -/
theorem regularizedUpperGamma_nat_succ_succ (k : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    Real.regularizedUpperGamma ((k : ℝ) + 2) q =
      Real.regularizedUpperGamma ((k : ℝ) + 1) q +
        q ^ (k + 1) * Real.exp (-q) / ((k + 1)! : ℝ) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.regularizedUpperGamma_eq_one_sub (by positivity),
    Real.regularizedUpperGamma_eq_one_sub hk, show (k : ℝ) + 2 = ((k : ℝ) + 1) + 1 by ring,
    regularizedGamma_add_one hk hq, show (k : ℝ) + 1 + 1 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one k, Real.rpow_natCast]; ring

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have hfn : gaussianPDFReal 0 1 = fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
    funext gaussianPDFReal_zero_one
  rw [hfn]; fun_prop

private lemma hasDerivAt_neg_gaussianPDFReal_div {β : ℝ} (hβ : β ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -gaussianPDFReal 0 1 (β * s) / β ^ 2)
      (t * gaussianPDFReal 0 1 (β * t)) t := by
  have hgauss : HasDerivAt (fun s : ℝ ↦ gaussianPDFReal 0 1 (β * s))
      (-(β ^ 2 * t) * gaussianPDFReal 0 1 (β * t)) t := by
    have h0 : HasDerivAt (fun u : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)))
        ((√(2 * Real.pi))⁻¹ * (Real.exp (-((β * t) ^ 2 / 2)) * -(β * t))) (β * t) := by
      have hpow : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-(β * t)) (β * t) := by
        have hp := ((hasDerivAt_pow 2 (β * t)).div_const 2).neg
        exact (hp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      exact hpow.exp.const_mul (√(2 * Real.pi))⁻¹
    have hc : HasDerivAt ((fun u : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))) ∘ (β * ·))
        ((√(2 * Real.pi))⁻¹ * (Real.exp (-((β * t) ^ 2 / 2)) * -(β * t)) * β) t :=
      h0.comp t (((hasDerivAt_id' t).const_mul β).congr_deriv (by ring))
    refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [Function.comp_apply, gaussianPDFReal_zero_one]
    · rw [gaussianPDFReal_zero_one]; ring
  refine (hgauss.neg.div_const (β ^ 2)).congr_deriv ?_; field_simp [pow_ne_zero 2 hβ]

/-- Gaussian moment integral of even monomials on `[0, x]` (`0 ≤ x`, `β ≠ 0`). -/
theorem integral_gaussianPDFReal_mul_even_pow (k : ℕ) {x β : ℝ} (hx : 0 ≤ x) (hβ : β ≠ 0) :
    (∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 (β * t) * t ^ (2 * k)) =
      1 / 2 * (((2 * k - 1)‼ : ℝ) / |β| ^ (2 * k + 1)) *
        regularizedGamma ((k : ℝ) + 1 / 2) (1 / 2 * β ^ 2 * x ^ 2) := by
  induction k with
  | zero =>
    simp only [mul_zero, pow_zero, mul_one, Nat.cast_zero, zero_add]
    have hcomp := intervalIntegral.integral_comp_mul_left (gaussianPDFReal 0 1) hβ (a := 0) (b := x)
    rw [mul_zero, smul_eq_mul, inv_mul_eq_div] at hcomp
    have hint : (∫ u in (0 : ℝ)..(β * x), gaussianPDFReal 0 1 u) = Real.erf (β * x / √2) / 2 := by
      have h := TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) 0 (β * x)
      simp only [sub_zero, NNReal.coe_one, mul_one, zero_div, Real.erf_zero] at h
      exact h
    have herf : regularizedGamma (1 / 2) (1 / 2 * β ^ 2 * x ^ 2) =
        Real.erf (|β| * x / √2) := by
      rw [Real.erf_eq_regularizedGamma_half_sq (by positivity), div_pow, mul_pow, sq_abs,
        Real.sq_sqrt zero_le_two]
      congr 1; ring
    rw [hcomp, hint, herf, show ((0 : ℕ) - 1)‼ = 1 by simp, Nat.cast_one, pow_one]
    rcases hβ.lt_or_gt with hneg | hpos
    · rw [abs_of_neg hneg, neg_mul, neg_div, Real.erf_neg]; field_simp [hneg.ne']
    · rw [abs_of_pos hpos]; field_simp [hpos.ne']
  | succ j ih =>
    have hcont : Continuous (fun t : ℝ ↦ t * gaussianPDFReal 0 1 (β * t)) :=
      continuous_id.mul
        (continuous_gaussianPDFReal_zero_one.comp (continuous_const.mul continuous_id))
    have hu : ∀ t ∈ [[(0 : ℝ), x]],
        HasDerivAt (fun s : ℝ ↦ s ^ (2 * j + 1)) ((2 * (j : ℝ) + 1) * t ^ (2 * j)) t :=
      fun t _ ↦ by simpa [Nat.cast_add, Nat.cast_mul] using hasDerivAt_pow (2 * j + 1) t
    have hcont_d : Continuous (fun t : ℝ ↦ (2 * (j : ℝ) + 1) * t ^ (2 * j)) := by fun_prop
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
      (fun t _ ↦ hasDerivAt_neg_gaussianPDFReal_div hβ t)
      (hcont_d.intervalIntegrable (μ := volume) 0 x)
      (hcont.intervalIntegrable (μ := volume) 0 x)
    have hLHS : (∫ t in (0 : ℝ)..x, t ^ (2 * j + 1) * (t * gaussianPDFReal 0 1 (β * t))) =
        ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 (β * t) * t ^ (2 * (j + 1)) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [show 2 * (j + 1) = 2 * j + 2 by omega]; ring
    have hRHS : (∫ t in (0 : ℝ)..x,
        (2 * (j : ℝ) + 1) * t ^ (2 * j) * (-gaussianPDFReal 0 1 (β * t) / β ^ 2)) =
        -((2 * (j : ℝ) + 1) / β ^ 2) *
          ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 (β * t) * t ^ (2 * j) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hLHS, hRHS, zero_pow (by positivity), zero_mul, sub_zero] at hibp
    set q : ℝ := 1 / 2 * β ^ 2 * x ^ 2
    have hrec := regularizedGamma_add_one (s := (j : ℝ) + 1 / 2) (x := q)
      (by positivity) (by positivity)
    rw [show (j : ℝ) + 1 / 2 + 1 = ((j + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring] at hrec
    rw [hibp, ih, hrec]
    have hodd_step : ((2 * (j + 1) - 1)‼ : ℝ) = (2 * (j : ℝ) + 1) * ((2 * j - 1)‼ : ℝ) := by
      cases j with
      | zero => simp
      | succ m =>
        have h1 : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
        rw [h1, Nat.doubleFactorial_add_two]
        push_cast
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        push_cast; ring
    have hG := gamma_nat_add_one_half_eq_doubleFactorial (j + 1)
    rw [show (((j + 1 : ℕ) : ℝ) + 1 / 2) = (↑(j + 1) + 1 / 2 : ℝ) from by push_cast; ring] at hG
    have hG' : Real.Gamma ((↑(j + 1) : ℝ) + 1 / 2) =
        ((2 * (j + 1) - 1)‼ : ℝ) * √Real.pi / (2 : ℝ) ^ (j + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using gamma_nat_add_one_half_eq_doubleFactorial (j + 1)
    have hpow_q : q ^ ((j : ℝ) + 1 / 2) =
        (1 / 2) ^ ((j : ℝ) + 1 / 2) * |β| ^ (2 * j + 1) * x ^ (2 * j + 1) := by
      dsimp [q]
      have hb2 : (β ^ 2) ^ ((j : ℝ) + 1 / 2) = |β| ^ (2 * j + 1) := by
        rw [← sq_abs β, ← Real.rpow_natCast |β| 2, ← Real.rpow_mul (abs_nonneg β),
          show ((2 : ℕ) : ℝ) * ((j : ℝ) + 1 / 2) = ((2 * j + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have hx2 : (x ^ 2) ^ ((j : ℝ) + 1 / 2) = x ^ (2 * j + 1) := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx,
          show ((2 : ℕ) : ℝ) * ((j : ℝ) + 1 / 2) = ((2 * j + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [mul_assoc, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (sq_nonneg β) (sq_nonneg x), hb2, hx2]; ring
    have hhalf_pow : (1 / 2 : ℝ) ^ ((j : ℝ) + 1 / 2) = ((2 : ℝ) ^ (j + 1))⁻¹ * √2 := by
      rw [one_div, Real.inv_rpow zero_le_two, Real.sqrt_eq_rpow, ← Real.rpow_neg zero_le_two,
        ← Real.rpow_natCast 2 (j + 1), ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    have hgauss_x : gaussianPDFReal 0 1 (β * x) = (√(2 * Real.pi))⁻¹ * Real.exp (-q) := by
      rw [gaussianPDFReal_zero_one]; dsimp [q]; congr 2; ring
    rw [hodd_step, hpow_q, hhalf_pow, hgauss_x, hG', Real.sqrt_mul zero_le_two Real.pi, ← sq_abs β,
      show |β| ^ (2 * (j + 1) + 1) = |β| ^ (2 * j + 1) * |β| ^ 2 by rw [← pow_add]; ring_nf]
    have hb_ne : |β| ≠ 0 := abs_ne_zero.mpr hβ
    have h2ne : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    have hsqpi : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hsq2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    have hodd_ne : ((2 * (j + 1) - 1)‼ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have hoddj_ne : ((2 * j - 1)‼ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have hsq2_eq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have hodd_eq : (2 * (j : ℝ) + 1) * ((2 * j - 1)‼ : ℝ) =
        ((2 * (j + 1) - 1)‼ : ℝ) := hodd_step.symm
    field_simp [hb_ne, h2ne, hsqpi, hsq2, hodd_ne, hoddj_ne]
    rw [← hodd_eq]
    have hdiff : √2 * √2 - 2 = 0 := sub_eq_zero.mpr hsq2_eq
    linear_combination (x ^ (2 * j + 1) * Real.exp (-q) * |β| ^ (2 * j + 1) *
      ((2 * (j : ℝ) + 1) * ((2 * j - 1)‼ : ℝ))) * hdiff

/-- Gaussian moment integral of odd monomials on `[0, x]` (`x : ℝ`, `β ≠ 0`). -/
theorem integral_gaussianPDFReal_mul_odd_pow (k : ℕ) {x β : ℝ} (hβ : β ≠ 0) :
    (∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 (β * t) * t ^ (2 * k + 1)) =
      (√(2 * Real.pi))⁻¹ * (((2 * k)‼ : ℝ) / β ^ (2 * k + 2)) *
        regularizedGamma ((k : ℝ) + 1) (1 / 2 * β ^ 2 * x ^ 2) := by
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, pow_one, Nat.cast_zero]
    have hderiv : ∀ t ∈ [[(0 : ℝ), x]],
        HasDerivAt (fun s : ℝ ↦ -gaussianPDFReal 0 1 (β * s) / β ^ 2)
          (gaussianPDFReal 0 1 (β * t) * t) t := fun t _ ↦
      (hasDerivAt_neg_gaussianPDFReal_div hβ t).congr_deriv (mul_comm _ _)
    have hcont : Continuous (fun t : ℝ ↦ gaussianPDFReal 0 1 (β * t) * t) :=
      (continuous_gaussianPDFReal_zero_one.comp (continuous_const.mul continuous_id)).mul
        continuous_id
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable (μ := volume) 0 x), mul_zero,
      gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, zero_pow two_ne_zero, zero_div, neg_zero,
      Real.exp_zero, mul_one, regularizedGamma_one (by positivity)]
    have hq : -((β * x) ^ 2 / 2) = -(1 / 2 * β ^ 2 * x ^ 2) := by ring
    rw [hq, show ((0 : ℕ)‼ : ℝ) = 1 by simp]; field_simp [pow_ne_zero 2 hβ]; ring
  | succ j ih =>
    have hcont : Continuous (fun t : ℝ ↦ t * gaussianPDFReal 0 1 (β * t)) :=
      continuous_id.mul
        (continuous_gaussianPDFReal_zero_one.comp (continuous_const.mul continuous_id))
    have hu : ∀ t ∈ [[(0 : ℝ), x]],
        HasDerivAt (fun s : ℝ ↦ s ^ (2 * j + 2)) ((2 * (j : ℝ) + 2) * t ^ (2 * j + 1)) t :=
      fun t _ ↦ by simpa [Nat.cast_add, Nat.cast_mul] using hasDerivAt_pow (2 * j + 2) t
    have hcont_d : Continuous (fun t : ℝ ↦ (2 * (j : ℝ) + 2) * t ^ (2 * j + 1)) := by fun_prop
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
      (fun t _ ↦ hasDerivAt_neg_gaussianPDFReal_div hβ t)
      (hcont_d.intervalIntegrable (μ := volume) 0 x)
      (hcont.intervalIntegrable (μ := volume) 0 x)
    have hLHS : (∫ t in (0 : ℝ)..x, t ^ (2 * j + 2) * (t * gaussianPDFReal 0 1 (β * t))) =
        ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 (β * t) * t ^ (2 * (j + 1) + 1) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega]; ring
    have hRHS : (∫ t in (0 : ℝ)..x,
        (2 * (j : ℝ) + 2) * t ^ (2 * j + 1) * (-gaussianPDFReal 0 1 (β * t) / β ^ 2)) =
        -((2 * (j : ℝ) + 2) / β ^ 2) *
          ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 (β * t) * t ^ (2 * j + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hLHS, hRHS, zero_pow (by positivity), zero_mul, sub_zero] at hibp
    set q : ℝ := 1 / 2 * β ^ 2 * x ^ 2
    have hrec := regularizedGamma_add_one (s := (j : ℝ) + 1) (x := q)
      (by positivity) (by positivity)
    rw [show (j : ℝ) + 1 + 1 = ((j + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one j, Real.rpow_natCast] at hrec
    rw [hibp, ih, hrec]
    have hev_step : ((2 * (j + 1))‼ : ℝ) = (2 * (j : ℝ) + 2) * ((2 * j)‼ : ℝ) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, Nat.doubleFactorial_add_two]; push_cast; ring
    have hev_fac : ((2 * (j + 1))‼ : ℝ) = (2 : ℝ) ^ (j + 1) * ((j + 1)! : ℝ) := by
      exact_mod_cast Nat.doubleFactorial_two_mul (j + 1)
    have hgauss_x : gaussianPDFReal 0 1 (β * x) = (√(2 * Real.pi))⁻¹ * Real.exp (-q) := by
      rw [gaussianPDFReal_zero_one]; dsimp [q]; congr 2; ring
    have hpow_q : q ^ (j + 1) =
        ((2 : ℝ) ^ (j + 1))⁻¹ * β ^ (2 * j + 2) * x ^ (2 * j + 2) := by
      dsimp [q]
      rw [mul_pow, mul_pow, one_div_pow, inv_eq_one_div,
        show (β ^ 2) ^ (j + 1) = β ^ (2 * j + 2) by rw [← pow_mul]; ring_nf,
        show (x ^ 2) ^ (j + 1) = x ^ (2 * j + 2) by rw [← pow_mul]; ring_nf]
    rw [hev_step, hgauss_x, hpow_q,
      show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring,
      show β ^ (2 * (j + 1) + 2) = β ^ (2 * j + 2) * β ^ 2 by rw [← pow_add]; ring_nf]
    have h2ne : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    have hfne : ((j + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsq2pi : √(2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hfac2 : 2 * ((j : ℝ) + 1) * ((2 * j)‼ : ℝ) = (2 : ℝ) ^ (j + 1) * ((j + 1)! : ℝ) := by
      have h0 : 2 * ((j : ℝ) + 1) = 2 * (j : ℝ) + 2 := by ring
      rw [h0, ← hev_step, hev_fac]
    field_simp [pow_ne_zero (2 * j + 2) hβ, pow_ne_zero 2 hβ, h2ne, hfne, hsq2pi]
    rw [hfac2]; ring

/-- Termwise Gaussian moment integration of an even power series `∑' k, c k * t ^ (2 * k)`
converging absolutely at `t = x` (`0 ≤ x`, `β ≠ 0`). -/
theorem integral_gaussianPDFReal_mul_even_tsum {c : ℕ → ℝ} {x β : ℝ} (hx : 0 ≤ x) (hβ : β ≠ 0)
    (habs : Summable (fun k : ℕ ↦ |c k| * x ^ (2 * k))) :
    HasSum (fun k : ℕ ↦
      1 / 2 * (((2 * k - 1)‼ : ℝ) * c k / |β| ^ (2 * k + 1)) *
        regularizedGamma ((k : ℝ) + 1 / 2) (1 / 2 * β ^ 2 * x ^ 2))
      (∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 (β * t) * ∑' k : ℕ, c k * t ^ (2 * k)) := by
  let F : ℕ → ℝ → ℝ := fun k t ↦ gaussianPDFReal 0 1 (β * t) * (c k * t ^ (2 * k))
  let bound : ℕ → ℝ → ℝ := fun k _ ↦ |c k| * x ^ (2 * k)
  have hcont : ∀ k : ℕ, Continuous (F k) := fun k ↦
    (continuous_gaussianPDFReal_zero_one.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (continuous_pow (2 * k)))
  have hpt : ∀ t ∈ Ι (0 : ℝ) x, HasSum (fun k : ℕ ↦ F k t)
        (gaussianPDFReal 0 1 (β * t) * ∑' k : ℕ, c k * t ^ (2 * k)) := by
    intro t ht; rw [uIoc_of_le hx] at ht
    have hsum_t : Summable (fun k : ℕ ↦ c k * t ^ (2 * k)) := by
      refine habs.of_norm_bounded fun k ↦ ?_; rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t)
        (by rw [abs_of_nonneg ht.1.le]; exact ht.2) _) (abs_nonneg _)
    exact hsum_t.hasSum.mul_left (gaussianPDFReal 0 1 (β * t))
  have hbound_int : IntervalIntegrable (fun t : ℝ ↦ ∑' k : ℕ, bound k t) volume 0 x := by
    simp only [bound]; exact intervalIntegrable_const
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence bound
    (fun k ↦ (hcont k).aestronglyMeasurable) (fun k ↦ ae_of_all _ fun t ht ↦ ?_)
    (ae_of_all _ fun _ _ ↦ habs) hbound_int (ae_of_all _ hpt)
  · refine hdom.congr_fun fun k ↦ ?_; dsimp [F]
    have hmul : (∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 (β * t) * (c k * t ^ (2 * k))) =
        c k * ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 (β * t) * t ^ (2 * k) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hmul, integral_gaussianPDFReal_mul_even_pow k hx hβ]; ring
  · rw [uIoc_of_le hx] at ht; dsimp [F, bound]
    have hg1 : gaussianPDFReal 0 1 (β * t) ≤ 1 := by
      rw [gaussianPDFReal_zero_one]
      have hsq2pi : 1 ≤ √(2 * Real.pi) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      have hi : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq2pi
      have he : Real.exp (-((β * t) ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (β * t)])
      simpa only [neg_div, one_mul] using mul_le_mul hi he (Real.exp_nonneg _) zero_le_one
    change |gaussianPDFReal 0 1 (β * t) * (c k * t ^ (2 * k))| ≤ |c k| * x ^ (2 * k)
    rw [abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 (β * t)),
      abs_of_nonneg (pow_nonneg ht.1.le _)]
    have ht0 : 0 ≤ t := ht.1.le
    calc gaussianPDFReal 0 1 (β * t) * (|c k| * t ^ (2 * k))
        ≤ 1 * (|c k| * t ^ (2 * k)) := mul_le_mul_of_nonneg_right hg1 (by positivity)
      _ = |c k| * t ^ (2 * k) := one_mul _
      _ ≤ |c k| * x ^ (2 * k) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ht0 ht.2 _) (abs_nonneg _)

/-- Integer-extended double-factorial form of `integral_gaussianPDFReal_mul_even_tsum` (`0 ≤ x`,
`β ≠ 0`), expressing `(2k - 1)!!` via `Int.doubleFactorial (2 * (k : ℤ) - 1)`. -/
theorem integral_gaussianPDFReal_mul_even_tsum_intDoubleFactorial {c : ℕ → ℝ} {x β : ℝ}
    (hx : 0 ≤ x) (hβ : β ≠ 0) (habs : Summable (fun k : ℕ ↦ |c k| * x ^ (2 * k))) :
    HasSum (fun k : ℕ ↦
      1 / 2 * ((Int.doubleFactorial (2 * (k : ℤ) - 1) : ℝ) * c k / |β| ^ (2 * k + 1)) *
        regularizedGamma ((k : ℝ) + 1 / 2) (1 / 2 * β ^ 2 * x ^ 2))
      (∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 (β * t) * ∑' k : ℕ, c k * t ^ (2 * k)) :=
  (integral_gaussianPDFReal_mul_even_tsum hx hβ habs).congr_fun fun k ↦ by
    rw [Nat.intDoubleFactorial_two_mul_sub_one]

/-- Termwise Gaussian moment integration of an odd power series `∑' k, c k * t ^ (2 * k + 1)`
converging absolutely at `t = x` (`0 ≤ x`, `β ≠ 0`). -/
theorem integral_gaussianPDFReal_mul_odd_tsum {c : ℕ → ℝ} {x β : ℝ} (hx : 0 ≤ x) (hβ : β ≠ 0)
    (habs : Summable (fun k : ℕ ↦ |c k| * x ^ (2 * k + 1))) :
    HasSum (fun k : ℕ ↦
      (√(2 * Real.pi))⁻¹ * (((2 * k)‼ : ℝ) * c k / β ^ (2 * k + 2)) *
        regularizedGamma ((k : ℝ) + 1) (1 / 2 * β ^ 2 * x ^ 2))
      (∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 (β * t) * ∑' k : ℕ, c k * t ^ (2 * k + 1)) := by
  let F : ℕ → ℝ → ℝ := fun k t ↦ gaussianPDFReal 0 1 (β * t) * (c k * t ^ (2 * k + 1))
  let bound : ℕ → ℝ → ℝ := fun k _ ↦ |c k| * x ^ (2 * k + 1)
  have hcont : ∀ k : ℕ, Continuous (F k) := fun k ↦
    (continuous_gaussianPDFReal_zero_one.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (continuous_pow (2 * k + 1)))
  have hpt : ∀ t ∈ Ι (0 : ℝ) x, HasSum (fun k : ℕ ↦ F k t)
        (gaussianPDFReal 0 1 (β * t) * ∑' k : ℕ, c k * t ^ (2 * k + 1)) := by
    intro t ht; rw [uIoc_of_le hx] at ht
    have hsum_t : Summable (fun k : ℕ ↦ c k * t ^ (2 * k + 1)) := by
      refine habs.of_norm_bounded fun k ↦ ?_; rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t)
        (by rw [abs_of_nonneg ht.1.le]; exact ht.2) _) (abs_nonneg _)
    exact hsum_t.hasSum.mul_left (gaussianPDFReal 0 1 (β * t))
  have hbound_int : IntervalIntegrable (fun t : ℝ ↦ ∑' k : ℕ, bound k t) volume 0 x := by
    simp only [bound]; exact intervalIntegrable_const
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence bound
    (fun k ↦ (hcont k).aestronglyMeasurable) (fun k ↦ ae_of_all _ fun t ht ↦ ?_)
    (ae_of_all _ fun _ _ ↦ habs) hbound_int (ae_of_all _ hpt)
  · refine hdom.congr_fun fun k ↦ ?_; dsimp [F]
    have hmul : (∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 (β * t) * (c k * t ^ (2 * k + 1))) =
        c k * ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 (β * t) * t ^ (2 * k + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hmul, integral_gaussianPDFReal_mul_odd_pow k hβ]; ring
  · rw [uIoc_of_le hx] at ht; dsimp [F, bound]
    have hg1 : gaussianPDFReal 0 1 (β * t) ≤ 1 := by
      rw [gaussianPDFReal_zero_one]
      have hsq2pi : 1 ≤ √(2 * Real.pi) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      have hi : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq2pi
      have he : Real.exp (-((β * t) ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (β * t)])
      simpa only [neg_div, one_mul] using mul_le_mul hi he (Real.exp_nonneg _) zero_le_one
    change |gaussianPDFReal 0 1 (β * t) * (c k * t ^ (2 * k + 1))| ≤ |c k| * x ^ (2 * k + 1)
    rw [abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 (β * t)),
      abs_of_nonneg (pow_nonneg ht.1.le _)]
    have ht0 : 0 ≤ t := ht.1.le
    calc gaussianPDFReal 0 1 (β * t) * (|c k| * t ^ (2 * k + 1))
        ≤ 1 * (|c k| * t ^ (2 * k + 1)) := mul_le_mul_of_nonneg_right hg1 (by positivity)
      _ = |c k| * t ^ (2 * k + 1) := one_mul _
      _ ≤ |c k| * x ^ (2 * k + 1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ht0 ht.2 _) (abs_nonneg _)

end Papers.arxiv_2312_00011

end

