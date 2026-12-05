module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Ahbli, "New results on the
   associated Meixner, Charlier, Laguerre, and Krawtchouk polynomials", arXiv:2306.05371 (v1),
   https://arxiv.org/abs/2306.05371. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05371.BivariateHypergeom
public import Papers.arxiv_2306_05371.RecurrencePolys

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Associated Laguerre Polynomials: Limit Relations and Explicit `${}_3F_2(1)` Representations

This module formalizes under standard Lean axioms the limit relations and explicit hypergeometric
representations of the associated Laguerre polynomials $\mathscr{L}_n^{(\alpha)}(x; \gamma)$ from
Khalid Ahbli, *New results on the associated Meixner, Charlier, Laguerre, and Krawtchouk
polynomials* (`arXiv:2306.05371v1`):

1. **Limit relations from associated Meixner and Meixner–Pollaczek polynomials**:
   $\lim_{c \to 1} (\gamma + 1)_n^{-1} \mathscr{M}_n(x / (1 - c); \alpha + 1, c, \gamma) =
   \mathscr{L}_n^{(\alpha)}(x; \gamma)$ and
   $\lim_{\varphi \to 0} \mathscr{P}_n^{((\alpha + 1)/2)}(-x / (2 \sin \varphi); \varphi, \gamma)
   = \mathscr{L}_n^{(\alpha)}(x; \gamma)$.
2. **Explicit bivariate and terminating `${}_3F_2(1)` formulas**:
   pole-free bivariate hypergeometric expansion, the explicit terminating ${}_3F_2(1)$
   representation of $\mathscr{L}_n^{(\alpha)}(x; \gamma)$, and Rahman's Hall–Thomae transformed
   ${}_3F_2(1)$ formula.

## Main declarations

* `Papers.«arxiv-2306.05371».tendsto_assocMeixnerPoly_assocLaguerrePoly`: limit relation
  $\lim_{c \to 1} (\gamma + 1)_n^{-1} \mathscr{M}_n(x / (1 - c); \alpha + 1, c, \gamma) =
  \mathscr{L}_n^{(\alpha)}(x; \gamma)$.
* `Papers.«arxiv-2306.05371».tendsto_assocMeixnerPollaczekPoly_assocLaguerrePoly`,
  `Papers.«arxiv-2306.05371».tendsto_assocMeixnerPollaczekPoly_assocLaguerrePoly_real`: Remark 4.1
  limit $\lim_{\varphi \to 0} \mathscr{P}_n^{((\alpha + 1)/2)}(-x / (2 \sin \varphi); \varphi,
  \gamma) = \mathscr{L}_n^{(\alpha)}(x; \gamma)$.
* `Papers.«arxiv-2306.05371».alpTerm`, `Papers.«arxiv-2306.05371».alpTerm_def`,
  `Papers.«arxiv-2306.05371».alpTerm_of_le`, `Papers.«arxiv-2306.05371».alpTerm_of_gt`,
  `Papers.«arxiv-2306.05371».alpTerm_zero`: pole-free triangular summand for
  $\mathscr{L}_n^{(\alpha)}(x; \gamma)$.
* `Papers.«arxiv-2306.05371».eval_assocLaguerrePoly_eq_doubleSum`,
  `Papers.«arxiv-2306.05371».eval_assocLaguerrePoly_eq_sum_terminatingGeneralized`,
  `Papers.«arxiv-2306.05371».eval_assocLaguerrePoly_eq_sum_generalized`,
  `Papers.«arxiv-2306.05371».eval_assocLaguerrePoly_real_eq_sum_terminatingGeneralized`,
  `Papers.«arxiv-2306.05371».eval_assocLaguerrePoly_eq_sum_terminatingGeneralized_rahman`,
  `Papers.«arxiv-2306.05371».eval_assocLaguerrePoly_eq_sum_generalized_rahman`: bivariate expansion
  and both explicit ${}_3F_2(1)$ representations of $\mathscr{L}_n^{(\alpha)}(x; \gamma)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2306.05371v1`):
* Section 4 (`\eqref{LR_ALP-AMP}`, `\eqref{ALP_exp}`, Rahman's transformed `${}_3F_2(1)` formula,
  and Remark 4.1, lines 464–501 and 521–530).

-/

public section

namespace Papers.arxiv_2306_05371

open Filter Finset Polynomial
open scoped Nat Topology

/-! ### Algebraic and Asymptotic Helpers -/

section LaguerreRepHelpers

private lemma ascPochhammer_eval_eq_prod {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R n).eval a = ∏ j ∈ range n, (a + (j : R)) := by
  induction n with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma complex_sin_ne_zero_of_ball {ϕ : ℂ} (hϕ0 : ϕ ≠ 0) (hϕ1 : ‖ϕ‖ < Real.pi) :
    Complex.sin ϕ ≠ 0 := by
  intro hsin
  obtain ⟨k, rfl⟩ := Complex.sin_eq_zero_iff.mp hsin
  have hk0 : k ≠ 0 := fun hk ↦ hϕ0 (by simp [hk])
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have hk_int : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast hk_int
  have hnorm : ‖(k : ℂ) * Real.pi‖ = |(k : ℝ)| * Real.pi := by
    rw [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  nlinarith [Real.pi_pos]

end LaguerreRepHelpers

/-! ### Section 4.1: Limit Relations (`\eqref{LR_ALP-AMP}` & Remark 4.1) -/

/-- Limit relation from associated Meixner to associated Laguerre polynomials
(`\eqref{LR_ALP-AMP}`): for $\alpha, \gamma, x \in \mathbb{R}$ and $n \in \mathbb{N}$ with
$k + \gamma + 1 \ne 0$ for all $k < n$,
$\lim_{c \to 1} (\gamma + 1)_n^{-1} \mathscr{M}_n(x / (1 - c); \alpha + 1, c, \gamma) =
\mathscr{L}_n^{(\alpha)}(x; \gamma)$. -/
theorem tendsto_assocMeixnerPoly_assocLaguerrePoly (α γ x : ℝ) (n : ℕ)
    (hγ : ∀ k < n, (k : ℝ) + γ + 1 ≠ 0) :
    Tendsto (fun c : ℝ ↦
      ((ascPochhammer ℝ n).eval (γ + 1))⁻¹ *
        (assocMeixnerPoly ℝ (α + 1) c γ n).eval (x / (1 - c)))
      (𝓝[≠] 1) (𝓝 ((assocLaguerrePoly ℝ α γ n).eval x)) := by
  have hmem : Metric.ball (1 : ℝ) (1 / 2) ∩ {(1 : ℝ)}ᶜ ∈ 𝓝[≠] (1 : ℝ) :=
    Filter.inter_mem
      (nhdsWithin_le_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))))
      self_mem_nhdsWithin
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hγ0 : ((0 : ℕ) : ℝ) + γ + 1 ≠ 0 := hγ 0 Nat.zero_lt_one
    have hγ1 : γ + 1 ≠ 0 := by simpa using hγ0
    have hl1 := mul_eval_assocLaguerrePoly_succ ℝ α γ x (n := 0) hγ0
    simp only [Nat.cast_zero, zero_add, assocLaguerrePoly_zero, eval_one, mul_one, ↓reduceIte,
      mul_zero, sub_zero] at hl1
    have hval1 : (assocLaguerrePoly ℝ α γ 1).eval x = (γ + 1)⁻¹ * (-x + (2 * γ + α + 1)) :=
      (eq_inv_mul_iff_mul_eq₀ hγ1).mpr hl1
    rw [hval1]
    have hinv_c : Tendsto (fun c : ℝ ↦ c⁻¹) (𝓝[≠] 1) (𝓝 (1 : ℝ)) := by
      simpa using (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hlin : Tendsto (fun c : ℝ ↦ (γ + 1)⁻¹ * (c⁻¹ * (-x + ((c + 1) * γ + (α + 1) * c))))
        (𝓝[≠] 1) (𝓝 ((γ + 1)⁻¹ * (1 * (-x + ((1 + 1) * γ + (α + 1) * 1))))) :=
      Tendsto.const_mul _ (hinv_c.mul
        (((by fun_prop : Continuous fun c : ℝ ↦ -x + ((c + 1) * γ + (α + 1) * c)).tendsto
          1).mono_left nhdsWithin_le_nhds))
    rw [show (γ + 1)⁻¹ * (1 * (-x + ((1 + 1) * γ + (α + 1) * 1))) =
        (γ + 1)⁻¹ * (-x + (2 * γ + α + 1)) by ring] at hlin
    refine hlin.congr' ?_
    filter_upwards [hmem] with c hc
    rcases hc with ⟨hc_ball, hc1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hc_ball
    have hc0 : c ≠ 0 := by linarith
    have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
    have hm1 := mul_eval_assocMeixnerPoly_succ ℝ (α + 1) (c := c) γ (x / (1 - c)) 0 hc0
    simp only [Nat.cast_zero, zero_add, assocMeixnerPoly_zero, eval_one, mul_one, ↓reduceIte,
      mul_zero, sub_zero] at hm1
    have hcx : (c - 1) * (x / (1 - c)) = -x := by field_simp [h1c]; ring
    have hm1' : (assocMeixnerPoly ℝ (α + 1) c γ 1).eval (x / (1 - c)) =
        c⁻¹ * (-x + ((c + 1) * γ + (α + 1) * c)) := by
      apply mul_left_cancel₀ hc0
      rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul, hm1, hcx]; ring
    rw [ascPochhammer_one, eval_X, hm1']
  | more m ih0 ih1 =>
    have hγm1 : ((m + 1 : ℕ) : ℝ) + γ + 1 ≠ 0 := hγ (m + 1) (Nat.lt_succ_self (m + 1))
    have hγm0 : (m : ℝ) + γ + 1 ≠ 0 := hγ m (by omega)
    have hih0 := ih0 (fun k hk ↦ hγ k (by omega))
    have hih1 := ih1 (fun k hk ↦ hγ k (by omega))
    have hlm := mul_eval_assocLaguerrePoly_succ ℝ α γ x (n := m + 1) hγm1
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hlm
    have hval : (assocLaguerrePoly ℝ α γ (m + 2)).eval x =
        (((m + 1 : ℕ) : ℝ) + γ + 1)⁻¹ *
          ((-x + (2 * (((m + 1 : ℕ) : ℝ) + γ) + α + 1)) *
              (assocLaguerrePoly ℝ α γ (m + 1)).eval x -
            (((m + 1 : ℕ) : ℝ) + γ + α) * (assocLaguerrePoly ℝ α γ m).eval x) :=
      (eq_inv_mul_iff_mul_eq₀ hγm1).mpr hlm
    rw [hval]
    have hinv_c : Tendsto (fun c : ℝ ↦ c⁻¹) (𝓝[≠] 1) (𝓝 (1 : ℝ)) := by
      simpa using (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hmid : Tendsto (fun c : ℝ ↦
        c⁻¹ * (-x + ((c + 1) * (((m + 1 : ℕ) : ℝ) + γ) + (α + 1) * c)))
        (𝓝[≠] 1) (𝓝 (1 * (-x + ((1 + 1) * (((m + 1 : ℕ) : ℝ) + γ) + (α + 1) * 1)))) :=
      hinv_c.mul (((by fun_prop : Continuous fun c : ℝ ↦
        -x + ((c + 1) * (((m + 1 : ℕ) : ℝ) + γ) + (α + 1) * c)).tendsto 1).mono_left
        nhdsWithin_le_nhds)
    rw [show 1 * (-x + ((1 + 1) * (((m + 1 : ℕ) : ℝ) + γ) + (α + 1) * 1)) =
        -x + (2 * (((m + 1 : ℕ) : ℝ) + γ) + α + 1) by ring] at hmid
    have htail : Tendsto (fun c : ℝ ↦ c⁻¹ * (((m + 1 : ℕ) : ℝ) + γ + α))
        (𝓝[≠] 1) (𝓝 (1 * (((m + 1 : ℕ) : ℝ) + γ + α))) :=
      hinv_c.mul tendsto_const_nhds
    rw [one_mul] at htail
    have hcomb := (((hmid.mul hih1).sub (htail.mul hih0)).const_mul
      (((m + 1 : ℕ) : ℝ) + γ + 1)⁻¹)
    refine hcomb.congr' ?_
    filter_upwards [hmem] with c hc
    rcases hc with ⟨hc_ball, hc1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hc_ball
    have hc0 : c ≠ 0 := by linarith
    have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
    have hpm : (ascPochhammer ℝ m).eval (γ + 1) ≠ 0 := by
      rw [ascPochhammer_eval_eq_prod]
      refine prod_ne_zero_iff.mpr fun j hj ↦ ?_
      have hjm : j < m := mem_range.mp hj
      exact (show γ + 1 + (j : ℝ) = (j : ℝ) + γ + 1 by ring) ▸ hγ j (by omega)
    have hp1 : (ascPochhammer ℝ (m + 1)).eval (γ + 1) =
        (ascPochhammer ℝ m).eval (γ + 1) * ((m : ℝ) + γ + 1) := by
      rw [ascPochhammer_succ_eval]; ring
    have hp2 : (ascPochhammer ℝ (m + 2)).eval (γ + 1) =
        (ascPochhammer ℝ m).eval (γ + 1) * ((m : ℝ) + γ + 1) * (((m + 1 : ℕ) : ℝ) + γ + 1) := by
      rw [show m + 2 = (m + 1) + 1 from rfl, ascPochhammer_succ_eval, hp1]; congr 1; ring
    have hmm := mul_eval_assocMeixnerPoly_succ ℝ (α + 1) (c := c) γ (x / (1 - c)) (m + 1) hc0
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hmm
    have hcx : (c - 1) * (x / (1 - c)) = -x := by field_simp [h1c]; ring
    have hmm' : (assocMeixnerPoly ℝ (α + 1) c γ (m + 2)).eval (x / (1 - c)) =
        c⁻¹ * ((-x + ((c + 1) * (((m + 1 : ℕ) : ℝ) + γ) + (α + 1) * c)) *
            (assocMeixnerPoly ℝ (α + 1) c γ (m + 1)).eval (x / (1 - c)) -
          (((m + 1 : ℕ) : ℝ) + γ) * (((m + 1 : ℕ) : ℝ) + γ + α) *
            (assocMeixnerPoly ℝ (α + 1) c γ m).eval (x / (1 - c))) := by
      apply mul_left_cancel₀ hc0
      rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul, hmm, hcx]
      have hα_cancel : ((m + 1 : ℕ) : ℝ) + γ + (α + 1) - 1 = ((m + 1 : ℕ) : ℝ) + γ + α := by ring
      rw [hα_cancel]; ring
    rw [hp2, hp1, hmm']
    generalize (assocMeixnerPoly ℝ (α + 1) c γ (m + 1)).eval (x / (1 - c)) = M1
    generalize (assocMeixnerPoly ℝ (α + 1) c γ m).eval (x / (1 - c)) = M0
    field_simp [hc0, hpm, hγm0, hγm1]
    push_cast; ring

/-- Complex limit relation from associated Meixner–Pollaczek to associated Laguerre polynomials
(Remark 4.1): for $\alpha, \gamma, x \in \mathbb{C}$ and $n \in \mathbb{N}$ with
$k + \gamma + 1 \ne 0$ for all $k < n$,
$\lim_{\varphi \to 0} \mathscr{P}_n^{((\alpha + 1)/2)}(-x / (2 \sin \varphi); \varphi, \gamma) =
\mathscr{L}_n^{(\alpha)}(x; \gamma)$. -/
theorem tendsto_assocMeixnerPollaczekPoly_assocLaguerrePoly (α γ x : ℂ) (n : ℕ)
    (hγ : ∀ k < n, (k : ℂ) + γ + 1 ≠ 0) :
    Tendsto (fun ϕ : ℂ ↦
      (assocMeixnerPollaczekPoly ((α + 1) / 2) ϕ γ n).eval (-x / (2 * Complex.sin ϕ)))
      (𝓝[≠] 0) (𝓝 ((assocLaguerrePoly ℂ α γ n).eval x)) := by
  have hcos : Tendsto Complex.cos (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_cos.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hmem : Metric.ball (0 : ℂ) Real.pi ∩ {(0 : ℂ)}ᶜ ∈ 𝓝[≠] (0 : ℂ) :=
    Filter.inter_mem
      (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self Real.pi_pos)))
      self_mem_nhdsWithin
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hγ0 : ((0 : ℕ) : ℂ) + γ + 1 ≠ 0 := hγ 0 Nat.zero_lt_one
    have hγ1 : γ + 1 ≠ 0 := by simpa using hγ0
    have hl1 := mul_eval_assocLaguerrePoly_succ ℂ α γ x (n := 0) hγ0
    simp only [Nat.cast_zero, zero_add, assocLaguerrePoly_zero, eval_one, mul_one, ↓reduceIte,
      mul_zero, sub_zero] at hl1
    have hval1 : (assocLaguerrePoly ℂ α γ 1).eval x = (γ + 1)⁻¹ * (-x + (2 * γ + α + 1)) :=
      (eq_inv_mul_iff_mul_eq₀ hγ1).mpr hl1
    rw [hval1]
    have hlim : Tendsto (fun ϕ : ℂ ↦ (γ + 1)⁻¹ * (-x + (2 * γ + α + 1) * Complex.cos ϕ))
        (𝓝[≠] 0) (𝓝 ((γ + 1)⁻¹ * (-x + (2 * γ + α + 1) * 1))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hcos)).const_mul _
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [hmem] with ϕ hϕ
    rcases hϕ with ⟨hϕ_ball, hϕ0⟩
    rw [Metric.mem_ball, dist_zero_right] at hϕ_ball
    have hsin : Complex.sin ϕ ≠ 0 := complex_sin_ne_zero_of_ball hϕ0 hϕ_ball
    have hm1 := mul_eval_assocMeixnerPollaczekPoly_succ ((α + 1) / 2) ϕ γ
      (-x / (2 * Complex.sin ϕ)) (n := 0) hγ0
    simp only [Nat.cast_zero, zero_add, assocMeixnerPollaczekPoly_zero, eval_one, mul_one,
      ↓reduceIte, mul_zero, sub_zero] at hm1
    have hsin_x : 2 * Complex.sin ϕ * (-x / (2 * Complex.sin ϕ)) = -x := by field_simp [hsin]
    rw [hsin_x, show 2 * (γ + (α + 1) / 2) * Complex.cos ϕ = (2 * γ + α + 1) * Complex.cos ϕ by
      ring] at hm1
    exact ((eq_inv_mul_iff_mul_eq₀ hγ1).mpr hm1).symm
  | more m ih0 ih1 =>
    have hγm1 : ((m + 1 : ℕ) : ℂ) + γ + 1 ≠ 0 := hγ (m + 1) (Nat.lt_succ_self (m + 1))
    have hih0 := ih0 (fun k hk ↦ hγ k (by omega))
    have hih1 := ih1 (fun k hk ↦ hγ k (by omega))
    have hlm := mul_eval_assocLaguerrePoly_succ ℂ α γ x (n := m + 1) hγm1
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hlm
    have hval : (assocLaguerrePoly ℂ α γ (m + 2)).eval x =
        (((m + 1 : ℕ) : ℂ) + γ + 1)⁻¹ *
          ((-x + (2 * (((m + 1 : ℕ) : ℂ) + γ) + α + 1)) *
              (assocLaguerrePoly ℂ α γ (m + 1)).eval x -
            (((m + 1 : ℕ) : ℂ) + γ + α) * (assocLaguerrePoly ℂ α γ m).eval x) :=
      (eq_inv_mul_iff_mul_eq₀ hγm1).mpr hlm
    rw [hval]
    have hmid : Tendsto (fun ϕ : ℂ ↦ -x + (2 * (((m + 1 : ℕ) : ℂ) + γ) + α + 1) * Complex.cos ϕ)
        (𝓝[≠] 0) (𝓝 (-x + (2 * (((m + 1 : ℕ) : ℂ) + γ) + α + 1) * 1)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hcos)
    rw [mul_one] at hmid
    have hprev_c : Tendsto (fun _ : ℂ ↦ (((m + 1 : ℕ) : ℂ) + γ + α))
        (𝓝[≠] 0) (𝓝 (((m + 1 : ℕ) : ℂ) + γ + α)) := tendsto_const_nhds
    have hcomb := (((hmid.mul hih1).sub (hprev_c.mul hih0)).const_mul
      (((m + 1 : ℕ) : ℂ) + γ + 1)⁻¹)
    refine hcomb.congr' ?_
    filter_upwards [hmem] with ϕ hϕ
    rcases hϕ with ⟨hϕ_ball, hϕ0⟩
    rw [Metric.mem_ball, dist_zero_right] at hϕ_ball
    have hsin : Complex.sin ϕ ≠ 0 := complex_sin_ne_zero_of_ball hϕ0 hϕ_ball
    have hmm := mul_eval_assocMeixnerPollaczekPoly_succ ((α + 1) / 2) ϕ γ
      (-x / (2 * Complex.sin ϕ)) (n := m + 1) hγm1
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hmm
    have hsin_x : 2 * Complex.sin ϕ * (-x / (2 * Complex.sin ϕ)) = -x := by field_simp [hsin]
    rw [hsin_x, show 2 * (((m + 1 : ℕ) : ℂ) + γ + (α + 1) / 2) * Complex.cos ϕ =
        (2 * (((m + 1 : ℕ) : ℂ) + γ) + α + 1) * Complex.cos ϕ by ring,
      show ((m + 1 : ℕ) : ℂ) + γ + 2 * ((α + 1) / 2) - 1 = ((m + 1 : ℕ) : ℂ) + γ + α by ring]
      at hmm
    exact ((eq_inv_mul_iff_mul_eq₀ hγm1).mpr hmm).symm

/-- Real-angle corollary of Remark 4.1: for $\alpha, \gamma, x \in \mathbb{R}$ and
$n \in \mathbb{N}$ with $k + \gamma + 1 \ne 0$ for all $k < n$,
$\lim_{\varphi \to 0} \mathscr{P}_n^{((\alpha + 1)/2)}(-x / (2 \sin \varphi); \varphi, \gamma) =
\mathscr{L}_n^{(\alpha)}(x; \gamma)$. -/
theorem tendsto_assocMeixnerPollaczekPoly_assocLaguerrePoly_real (α γ x : ℝ) (n : ℕ)
    (hγ : ∀ k < n, (k : ℝ) + γ + 1 ≠ 0) :
    Tendsto (fun ϕ : ℝ ↦
      (assocMeixnerPollaczekPoly (((α : ℂ) + 1) / 2) (ϕ : ℂ) (γ : ℂ) n).eval
        (-(x : ℂ) / (2 * Real.sin ϕ)))
      (𝓝[≠] 0) (𝓝 (((assocLaguerrePoly ℝ α γ n).eval x : ℝ) : ℂ)) := by
  have hγC : ∀ k < n, (k : ℂ) + (γ : ℂ) + 1 ≠ 0 := fun k hk ↦ by
    exact_mod_cast hγ k hk
  have hlim := tendsto_assocMeixnerPollaczekPoly_assocLaguerrePoly (α : ℂ) (γ : ℂ) (x : ℂ) n hγC
  have hmap : Tendsto (fun ϕ : ℝ ↦ (ϕ : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with ϕ hϕ
    exact Complex.ofReal_ne_zero.mpr hϕ
  have hcomp : Tendsto (fun ϕ : ℝ ↦
      (assocMeixnerPollaczekPoly (((α : ℂ) + 1) / 2) (ϕ : ℂ) (γ : ℂ) n).eval
        (-(x : ℂ) / (2 * Complex.sin (ϕ : ℂ))))
      (𝓝[≠] 0) (𝓝 ((assocLaguerrePoly ℂ (α : ℂ) (γ : ℂ) n).eval (x : ℂ))) := hlim.comp hmap
  have heval : (assocLaguerrePoly ℂ (α : ℂ) (γ : ℂ) n).eval (x : ℂ) =
      (((assocLaguerrePoly ℝ α γ n).eval x : ℝ) : ℂ) := by
    change (assocLaguerrePoly ℂ (algebraMap ℝ ℂ α) (algebraMap ℝ ℂ γ) n).eval
      (algebraMap ℝ ℂ x) = algebraMap ℝ ℂ ((assocLaguerrePoly ℝ α γ n).eval x)
    rw [← map_assocLaguerrePoly, Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [heval] at hcomp
  simpa only [Complex.ofReal_sin] using hcomp

/-! ### Section 4.2: Pole-Free Double Sum and Explicit `${}_3F_2(1)` Formulas (`\eqref{ALP_exp}`) -/

/-- Pole-free bivariate hypergeometric summand for
$(\gamma + 1)_n \mathscr{L}_n^{(\alpha)}(x; \gamma)$, supported on $k + j \le n$. -/
noncomputable def alpTerm (K : Type*) [Field K] (α γ : K) (n k j : ℕ) : K :=
  if k + j ≤ n then
    (-1 : K) ^ (k + j) / (((n - k - j)! : K) * (j ! : K)) *
      (ascPochhammer K (n - k - j)).eval (γ + 1 + (k : K) + (j : K)) *
      (ascPochhammer K (n - k - j)).eval (γ + α + 1 + (k : K) + (j : K)) *
      (ascPochhammer K j).eval (γ + α) *
      (ascPochhammer K j).eval γ
  else 0

/-- Definitional unfolding of `alpTerm`. -/
theorem alpTerm_def (K : Type*) [Field K] (α γ : K) (n k j : ℕ) :
    alpTerm K α γ n k j = if k + j ≤ n then
      (-1 : K) ^ (k + j) / (((n - k - j)! : K) * (j ! : K)) *
        (ascPochhammer K (n - k - j)).eval (γ + 1 + (k : K) + (j : K)) *
        (ascPochhammer K (n - k - j)).eval (γ + α + 1 + (k : K) + (j : K)) *
        (ascPochhammer K j).eval (γ + α) *
        (ascPochhammer K j).eval γ
      else 0 := by rfl

/-- Evaluation of `alpTerm` inside the triangular support $k + j \le n$. -/
theorem alpTerm_of_le (K : Type*) [Field K] (α γ : K) {n k j : ℕ} (hkj : k + j ≤ n) :
    alpTerm K α γ n k j = (-1 : K) ^ (k + j) / (((n - k - j)! : K) * (j ! : K)) *
      (ascPochhammer K (n - k - j)).eval (γ + 1 + (k : K) + (j : K)) *
      (ascPochhammer K (n - k - j)).eval (γ + α + 1 + (k : K) + (j : K)) *
      (ascPochhammer K j).eval (γ + α) *
      (ascPochhammer K j).eval γ := by
  rw [alpTerm_def, ite_eq_left hkj]

/-- Vanishing of `alpTerm` outside the triangular support $k + j \le n$. -/
@[simp, grind =]
theorem alpTerm_of_gt (K : Type*) [Field K] (α γ : K) {n k j : ℕ} (hkj : n < k + j) :
    alpTerm K α γ n k j = 0 := by rw [alpTerm_def, ite_eq_right (not_le.mpr hkj)]

/-- Initial value `alpTerm K α γ 0 0 0 = 1`. -/
@[simp, grind =]
theorem alpTerm_zero (K : Type*) [Field K] (α γ : K) : alpTerm K α γ 0 0 0 = 1 := by
  simp [alpTerm_def]

section AlpRecurrenceHelpers

private noncomputable def alpZeroColTele (K : Type*) [Field K] (α γ : K) (m j : ℕ) : K :=
  if 1 ≤ j ∧ j ≤ m + 1 then
    (-1 : K) ^ j / ((((m + 1 - j)! : ℕ) : K) * (((j - 1)! : ℕ) : K)) *
      (ascPochhammer K (m + 1 - j)).eval (γ + (j : K)) *
      (ascPochhammer K (m + 1 - j)).eval (γ + α + (j : K)) *
      (ascPochhammer K j).eval (γ + α) *
      (ascPochhammer K j).eval γ
  else 0

private lemma alpTerm_zero_col_step {K : Type*} [Field K] [CharZero K] (α γ : K) (m j : ℕ) :
    ((m : K) + 1) * (alpTerm K α γ (m + 1) 0 j -
      (2 * ((m : K) + γ) + α + 1) * alpTerm K α γ m 0 j +
      ((m : K) + γ) * ((m : K) + γ + α) *
        (if m = 0 then 0 else alpTerm K α γ (m - 1) 0 j)) =
      alpZeroColTele K α γ m j - alpZeroColTele K α γ m (j + 1) := by
  by_cases hj_gt : m + 1 < j
  · have h0 : alpZeroColTele K α γ m j = 0 := by simp [alpZeroColTele]; omega
    have h1 : alpZeroColTele K α γ m (j + 1) = 0 := by simp [alpZeroColTele]; omega
    rw [alpTerm_of_gt K α γ (by omega), alpTerm_of_gt K α γ (by omega), h0, h1]
    cases m with
    | zero => simp
    | succ r => rw [alpTerm_of_gt K α γ (by omega)]; simp
  · rcases eq_or_lt_of_le (not_lt.mp hj_gt) with rfl | hj_le
    · have hm_lt : m < 0 + (m + 1) := by omega
      have hprev : (if m = 0 then (0 : K) else alpTerm K α γ (m - 1) 0 (m + 1)) = 0 := by
        split_ifs with hm0; · rfl
        · exact alpTerm_of_gt K α γ (by omega)
      have h0 : alpZeroColTele K α γ m (m + 1) =
          (-1 : K) ^ (m + 1) / (m ! : K) *
            (ascPochhammer K (m + 1)).eval (γ + α) * (ascPochhammer K (m + 1)).eval γ := by
        simp [alpZeroColTele]
      have h1 : alpZeroColTele K α γ m (m + 2) = 0 := by simp [alpZeroColTele]
      have hfac : (((m + 1)! : ℕ) : K) = ((m : K) + 1) * (m ! : K) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hm1_ne : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hmf_ne : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [alpTerm_of_le K α γ (by omega), alpTerm_of_gt K α γ hm_lt, hprev, h0, h1,
        show m + 1 - 0 - (m + 1) = 0 by omega]
      simp only [zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, ascPochhammer_zero,
        eval_one, mul_zero, sub_zero, add_zero]
      rw [hfac]; field_simp [hm1_ne, hmf_ne]
    · obtain ⟨r, hr⟩ : ∃ r, m = j + r := ⟨m - j, by omega⟩
      subst hr
      have hprev : (if j + r = 0 then (0 : K) else alpTerm K α γ (j + r - 1) 0 j) =
          if r = 0 then 0 else alpTerm K α γ (j + r - 1) 0 j := by
        cases r <;> cases j <;> simp
      have h1 : alpZeroColTele K α γ (j + r) (j + 1) =
          (-1 : K) ^ (j + 1) / ((r ! : K) * (j ! : K)) *
            (ascPochhammer K r).eval (γ + ((j + 1 : ℕ) : K)) *
            (ascPochhammer K r).eval (γ + α + ((j + 1 : ℕ) : K)) *
            (ascPochhammer K (j + 1)).eval (γ + α) *
            (ascPochhammer K (j + 1)).eval γ := by
        have hcond : 1 ≤ j + 1 ∧ j + 1 ≤ (j + r) + 1 := ⟨by omega, by omega⟩
        simp only [alpZeroColTele, hcond, and_self, ↓reduceIte,
          show (j + r) + 1 - (j + 1) = r by omega, Nat.add_sub_cancel]
      have h0 : alpZeroColTele K α γ (j + r) j =
          if j = 0 then 0 else
            (-1 : K) ^ j / ((((r + 1)! : ℕ) : K) * (((j - 1)! : ℕ) : K)) *
              (ascPochhammer K (r + 1)).eval (γ + (j : K)) *
              (ascPochhammer K (r + 1)).eval (γ + α + (j : K)) *
              (ascPochhammer K j).eval (γ + α) *
              (ascPochhammer K j).eval γ := by
        cases j with
        | zero => simp [alpZeroColTele]
        | succ s =>
          have hcond : 1 ≤ s + 1 ∧ s + 1 ≤ (s + 1 + r) + 1 := ⟨by omega, by omega⟩
          simp only [alpZeroColTele, hcond, and_self, ↓reduceIte,
            show (s + 1 + r) + 1 - (s + 1) = r + 1 by omega, Nat.add_sub_cancel,
            Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rw [alpTerm_of_le K α γ (by omega), alpTerm_of_le K α γ (by omega),
        show j + r + 1 - 0 - j = r + 1 by omega, show j + r - 0 - j = r by omega,
        hprev, h0, h1]
      have hA : (ascPochhammer K (r + 1)).eval (γ + (j : K)) =
          (γ + (j : K)) * (ascPochhammer K r).eval (γ + 1 + ((0 : ℕ) : K) + (j : K)) := by
        rw [Hypergeometric.ascPochhammer_eval_succ_left r (γ + (j : K))]
        congr 2; push_cast; ring
      have hB : (ascPochhammer K (r + 1)).eval (γ + α + (j : K)) =
          (γ + α + (j : K)) * (ascPochhammer K r).eval (γ + α + 1 + ((0 : ℕ) : K) + (j : K)) := by
        rw [Hypergeometric.ascPochhammer_eval_succ_left r (γ + α + (j : K))]
        congr 2; push_cast; ring
      have hpγ1 : (ascPochhammer K (j + 1)).eval γ =
          (ascPochhammer K j).eval γ * (γ + (j : K)) := ascPochhammer_succ_eval j γ
      have hpγα1 : (ascPochhammer K (j + 1)).eval (γ + α) =
          (ascPochhammer K j).eval (γ + α) * (γ + α + (j : K)) := ascPochhammer_succ_eval j (γ + α)
      have hshift_γ : γ + ((j + 1 : ℕ) : K) = γ + 1 + ((0 : ℕ) : K) + (j : K) := by push_cast; ring
      have hshift_γα : γ + α + ((j + 1 : ℕ) : K) = γ + α + 1 + ((0 : ℕ) : K) + (j : K) := by
        push_cast; ring
      rcases r with _ | s
      · simp only [Nat.add_zero, zero_add, Nat.factorial_zero, Nat.factorial_one,
          Nat.cast_one, one_mul, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
          mul_one, ↓reduceIte, mul_zero, hpγ1, hpγα1, hshift_γ, hshift_γα]
        cases j with
        | zero =>
          simp only [Nat.cast_zero, add_zero, zero_add, pow_zero, pow_one, Nat.factorial_zero,
            Nat.cast_one, one_mul, ascPochhammer_zero, eval_one, ↓reduceIte, zero_sub]
          ring
        | succ t =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          have htf_ne : (t ! : K) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
          have ht1_fac : (((t + 1)! : ℕ) : K) = ((t : K) + 1) * (t ! : K) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [ht1_fac, pow_succ]
          field_simp [htf_ne, show (t : K) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero t]
          push_cast; ring
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
        rw [alpTerm_of_le K α γ (by omega),
          show j + (s + 1) - 1 - 0 - j = s by omega,
          hA, hB, hpγ1, hpγα1, hshift_γ, hshift_γα,
          ascPochhammer_succ_eval (s + 1) (γ + 1 + ((0 : ℕ) : K) + (j : K)),
          ascPochhammer_succ_eval (s + 1) (γ + α + 1 + ((0 : ℕ) : K) + (j : K)),
          ascPochhammer_succ_eval s (γ + 1 + ((0 : ℕ) : K) + (j : K)),
          ascPochhammer_succ_eval s (γ + α + 1 + ((0 : ℕ) : K) + (j : K))]
        have hfac_s2 : (((s + 2)! : ℕ) : K) = ((s : K) + 2) * (((s + 1)! : ℕ) : K) := by
          rw [show s + 2 = (s + 1) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
        have hfac_s1 : (((s + 1)! : ℕ) : K) = ((s : K) + 1) * (s ! : K) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hs2_ne : (s : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (s + 1)
        have hs1_ne : (s : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
        have hsf_ne : (s ! : K) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
        cases j with
        | zero =>
          simp only [Nat.cast_zero, add_zero, zero_add, pow_zero, pow_one, Nat.factorial_zero,
            Nat.cast_one, one_mul, ascPochhammer_zero, eval_one, ↓reduceIte, zero_sub]
          rw [hfac_s2, hfac_s1]
          field_simp [hs2_ne, hs1_ne, hsf_ne]
          push_cast; ring
        | succ t =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          have htf_ne : (t ! : K) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
          have ht1_fac : (((t + 1)! : ℕ) : K) = ((t : K) + 1) * (t ! : K) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [hfac_s2, hfac_s1, ht1_fac, pow_succ]
          field_simp [hs2_ne, hs1_ne, hsf_ne, htf_ne,
            show (t : K) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero t]
          push_cast; ring

private lemma sum_alpTerm_zero_col_recurrence {K : Type*} [Field K] [CharZero K] (α γ : K) (m : ℕ) :
    ∑ j ∈ range (m + 2), alpTerm K α γ (m + 1) 0 j =
      (2 * ((m : K) + γ) + α + 1) * ∑ j ∈ range (m + 2), alpTerm K α γ m 0 j -
        ((m : K) + γ) * ((m : K) + γ + α) *
          (if m = 0 then 0 else ∑ j ∈ range (m + 2), alpTerm K α γ (m - 1) 0 j) := by
  have hm1_ne : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  apply mul_left_cancel₀ hm1_ne
  have hsum : ∑ j ∈ range (m + 2),
      ((m : K) + 1) * (alpTerm K α γ (m + 1) 0 j -
        (2 * ((m : K) + γ) + α + 1) * alpTerm K α γ m 0 j +
        ((m : K) + γ) * ((m : K) + γ + α) *
          (if m = 0 then 0 else alpTerm K α γ (m - 1) 0 j)) = 0 := by
    simp_rw [alpTerm_zero_col_step]
    rw [sum_range_sub' (alpZeroColTele K α γ m) (m + 2)]
    have h0 : alpZeroColTele K α γ m 0 = 0 := by simp [alpZeroColTele]
    have h2 : alpZeroColTele K α γ m (m + 2) = 0 := by simp [alpZeroColTele]
    rw [h0, h2, sub_zero]
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  have hprev : (∑ j ∈ range (m + 2), if m = 0 then (0 : K) else alpTerm K α γ (m - 1) 0 j) =
      if m = 0 then 0 else ∑ j ∈ range (m + 2), alpTerm K α γ (m - 1) 0 j := by
    split_ifs <;> simp
  rw [hprev] at hsum
  linear_combination hsum

private lemma alpTerm_recurrence_pos {K : Type*} [Field K] [CharZero K] (α γ : K) (m k j : ℕ) :
    alpTerm K α γ (m + 1) (k + 1) j -
      (2 * ((m : K) + γ) + α + 1) * alpTerm K α γ m (k + 1) j +
      ((m : K) + γ) * ((m : K) + γ + α) *
        (if m = 0 then 0 else alpTerm K α γ (m - 1) (k + 1) j) +
      alpTerm K α γ m k j = 0 := by
  by_cases hlt : m < k + j
  · rw [alpTerm_of_gt K α γ (by omega), alpTerm_of_gt K α γ (by omega), alpTerm_of_gt K α γ hlt]
    cases m with
    | zero => simp
    | succ r => rw [alpTerm_of_gt K α γ (by omega)]; simp
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · have hprev1 : (if k + j = 0 then (0 : K) else alpTerm K α γ (k + j - 1) (k + 1) j) = 0 := by
        split_ifs with hz; · rfl
        · exact alpTerm_of_gt K α γ (by omega)
      rw [alpTerm_of_le K α γ (by omega), alpTerm_of_gt K α γ (by omega),
        alpTerm_of_le K α γ le_rfl, hprev1,
        show (k + j) + 1 - (k + 1) - j = 0 by omega,
        show (k + j) - k - j = 0 by omega, pow_add, pow_add]
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, ascPochhammer_zero, eval_one, mul_one,
        mul_zero, sub_zero, add_zero, pow_succ]
      ring
    · obtain ⟨r, rfl⟩ : ∃ r, m = (k + j + 1) + r := ⟨m - (k + j + 1), by omega⟩
      have hA : (ascPochhammer K (r + 1)).eval (γ + 1 + (k : K) + (j : K)) =
          (γ + 1 + (k : K) + (j : K)) *
            (ascPochhammer K r).eval (γ + 1 + ((k + 1 : ℕ) : K) + (j : K)) := by
        rw [Hypergeometric.ascPochhammer_eval_succ_left r (γ + 1 + (k : K) + (j : K))]
        congr 2; push_cast; ring
      have hB : (ascPochhammer K (r + 1)).eval (γ + α + 1 + (k : K) + (j : K)) =
          (γ + α + 1 + (k : K) + (j : K)) *
            (ascPochhammer K r).eval (γ + α + 1 + ((k + 1 : ℕ) : K) + (j : K)) := by
        rw [Hypergeometric.ascPochhammer_eval_succ_left r (γ + α + 1 + (k : K) + (j : K))]
        congr 2; push_cast; ring
      have hfac_r : (((r + 1)! : ℕ) : K) = ((r : K) + 1) * (r ! : K) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hr1_ne : (r : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      have hrf_ne : (r ! : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      have hjf_ne : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      rcases r with _ | s
      · rw [ite_eq_right (by omega), alpTerm_of_le K α γ (by omega),
          alpTerm_of_le K α γ (by omega), alpTerm_of_gt K α γ (by omega),
          alpTerm_of_le K α γ (by omega),
          show ((k + j + 1) + 0) + 1 - (k + 1) - j = 1 by omega,
          show ((k + j + 1) + 0) - (k + 1) - j = 0 by omega,
          show ((k + j + 1) + 0) - k - j = 1 by omega,
          show k + 1 + j = (k + j) + 1 by omega, pow_succ]
        simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul,
          ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, mul_one, mul_zero, add_zero]
        push_cast; ring
      · rw [ite_eq_right (by omega), alpTerm_of_le K α γ (by omega),
          alpTerm_of_le K α γ (by omega), alpTerm_of_le K α γ (by omega),
          alpTerm_of_le K α γ (by omega),
          show ((k + j + 1) + (s + 1)) + 1 - (k + 1) - j = (s + 1) + 1 by omega,
          show ((k + j + 1) + (s + 1)) - (k + 1) - j = s + 1 by omega,
          show ((k + j + 1) + (s + 1)) - k - j = (s + 1) + 1 by omega,
          show ((k + j + 1) + (s + 1)) - 1 - (k + 1) - j = s by omega,
          hA, hB, hfac_r,
          ascPochhammer_succ_eval (s + 1) (γ + 1 + ((k + 1 : ℕ) : K) + (j : K)),
          ascPochhammer_succ_eval (s + 1) (γ + α + 1 + ((k + 1 : ℕ) : K) + (j : K)),
          ascPochhammer_succ_eval s (γ + 1 + ((k + 1 : ℕ) : K) + (j : K)),
          ascPochhammer_succ_eval s (γ + α + 1 + ((k + 1 : ℕ) : K) + (j : K)),
          Nat.factorial_succ s,
          show k + 1 + j = (k + j) + 1 by omega, pow_succ]
        have hsf_ne : (s ! : K) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
        generalize (ascPochhammer K s).eval (γ + 1 + ((k + 1 : ℕ) : K) + (j : K)) = P1
        generalize (ascPochhammer K s).eval (γ + α + 1 + ((k + 1 : ℕ) : K) + (j : K)) = P2
        generalize (ascPochhammer K j).eval (γ + α) = Q1
        generalize (ascPochhammer K j).eval γ = Q2
        push_cast at hr1_ne ⊢
        field_simp [hr1_ne, hsf_ne, hjf_ne]
        ring

end AlpRecurrenceHelpers

/-- Pole-free bivariate hypergeometric expansion of $\mathscr{L}_n^{(\alpha)}(x; \gamma)$ over
any characteristic-zero field `K` with $(\gamma + 1)_n \ne 0$. -/
theorem eval_assocLaguerrePoly_eq_doubleSum (K : Type*) [Field K] [CharZero K] (α γ x : K) (n : ℕ)
    (hγ1 : (ascPochhammer K n).eval (γ + 1) ≠ 0) :
    (assocLaguerrePoly K α γ n).eval x =
      ((ascPochhammer K n).eval (γ + 1))⁻¹ *
        ∑ k ∈ range (n + 1), x ^ k * ∑ j ∈ range (n - k + 1), alpTerm K α γ n k j := by
  have hP_succ : ∀ m < n, (ascPochhammer K (m + 1)).eval (γ + 1) ≠ 0 := fun m hm ↦
    Hypergeometric.ascPochhammer_eval_ne_zero_of_le (Nat.succ_le_of_lt hm) hγ1
  have hA : ∀ m < n, (m : K) + γ + 1 ≠ 0 := fun m hm ↦
    (show γ + 1 + (m : K) = (m : K) + γ + 1 by ring) ▸
      right_ne_zero_of_mul (ascPochhammer_succ_eval m (γ + 1) ▸ hP_succ m hm)
  let D : ℕ → ℕ → ℕ → K := fun m M k ↦ ∑ j ∈ range (M + 1), alpTerm K α γ m k j
  have hD_eq : ∀ m M k : ℕ, m ≤ M →
      (∑ j ∈ range (m - k + 1), alpTerm K α γ m k j) = D m M k := fun m M k hmM ↦
    sum_subset (range_mono (by omega)) fun j _ hnot ↦ alpTerm_of_gt K α γ
      (by have : ¬ j < m - k + 1 := fun h ↦ hnot (mem_range.mpr h); omega)
  have hD_gt : ∀ m M k : ℕ, m < k → D m M k = 0 := fun m M k hmk ↦
    sum_eq_zero fun j _ ↦ alpTerm_of_gt K α γ (by omega)
  let S : ℕ → K := fun m ↦
    ∑ k ∈ range (m + 1), x ^ k * ∑ j ∈ range (m - k + 1), alpTerm K α γ m k j
  have hS_ext : ∀ m M : ℕ, m ≤ M → S m = ∑ k ∈ range (M + 1), x ^ k * D m M k := by
    intro m M hmM
    refine (sum_congr rfl fun k _ ↦ by rw [hD_eq m M k hmM]).trans
      (sum_subset (range_mono (Nat.succ_le_succ hmM)) fun k _ hnot ↦ ?_)
    rw [hD_gt m M k (by have : ¬ k < m + 1 := fun h ↦ hnot (mem_range.mpr h); omega), mul_zero]
  have hS_rec : ∀ m : ℕ,
      S (m + 1) = (-x + (2 * ((m : K) + γ) + α + 1)) * S m -
        ((m : K) + γ) * ((m : K) + γ + α) * (if m = 0 then 0 else S (m - 1)) := by
    intro m
    have hS_succ := hS_ext (m + 1) (m + 1) le_rfl
    have hS_curr := hS_ext m (m + 1) (Nat.le_succ m)
    have hS_prev : (if m = 0 then 0 else S (m - 1)) =
        ∑ k ∈ range (m + 2), x ^ k * (if m = 0 then 0 else D (m - 1) (m + 1) k) := by
      split_ifs with hm0; · simp
      · exact hS_ext (m - 1) (m + 1) (by omega)
    have hD0 := sum_alpTerm_zero_col_recurrence α γ m
    change D (m + 1) (m + 1) 0 =
      (2 * ((m : K) + γ) + α + 1) * D m (m + 1) 0 -
        ((m : K) + γ) * ((m : K) + γ + α) * (if m = 0 then 0 else D (m - 1) (m + 1) 0) at hD0
    have hDk : ∀ k : ℕ,
        D (m + 1) (m + 1) (k + 1) - (2 * ((m : K) + γ) + α + 1) * D m (m + 1) (k + 1) +
          ((m : K) + γ) * ((m : K) + γ + α) * (if m = 0 then 0 else D (m - 1) (m + 1) (k + 1)) +
          D m (m + 1) k = 0 := fun k ↦ by
      have hprev_d : (if m = 0 then (0 : K) else D (m - 1) (m + 1) (k + 1)) =
          ∑ j ∈ range (m + 2), if m = 0 then 0 else alpTerm K α γ (m - 1) (k + 1) j := by
        split_ifs <;> simp [D]
      dsimp only [D]
      rw [hprev_d, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_eq_zero fun j _ ↦ alpTerm_recurrence_pos α γ m k j
    have hxm : D m (m + 1) (m + 1) = 0 := hD_gt m (m + 1) (m + 1) (Nat.lt_succ_self m)
    have hsum_m : (∑ k ∈ range (m + 1),
        x ^ (k + 1) * D (m + 1) (m + 1) (k + 1)) =
        ∑ k ∈ range (m + 1),
          ((2 * ((m : K) + γ) + α + 1) * (x ^ (k + 1) * D m (m + 1) (k + 1)) -
            ((m : K) + γ) * ((m : K) + γ + α) *
              (x ^ (k + 1) * (if m = 0 then 0 else D (m - 1) (m + 1) (k + 1))) +
            (-x) * (x ^ k * D m (m + 1) k)) := by
      refine sum_congr rfl fun k _ ↦ ?_
      have hk := hDk k
      rw [pow_succ']
      linear_combination (x ^ k * x) * hk
    rw [hS_succ, sum_range_succ' _ (m + 1), hS_curr, sum_range_succ' _ (m + 1), hS_prev,
      sum_range_succ' _ (m + 1), pow_zero, one_mul, one_mul, one_mul, hsum_m, sum_add_distrib,
      sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hD0,
      sum_range_succ (fun i ↦ x ^ (i + 1) * D m (m + 1) (i + 1)) m,
      sum_range_succ' (fun i ↦ x ^ i * D m (m + 1) i) m, pow_zero, one_mul, hxm]
    ring
  let q : ℕ → K := fun m ↦ ((ascPochhammer K m).eval (γ + 1))⁻¹ * S m
  change (assocLaguerrePoly K α γ n).eval x = q n
  rw [assocLaguerrePoly_def]; symm
  refine eq_eval_threeTermPoly_of_recurrence (q := q) (by simp [q, S]) hA fun m hm ↦ ?_
  dsimp only [q]
  have hPm := left_ne_zero_of_mul (ascPochhammer_succ_eval m (γ + 1) ▸ hP_succ m hm)
  have hAm := hA m hm
  have hp_succ : (ascPochhammer K (m + 1)).eval (γ + 1) =
      (ascPochhammer K m).eval (γ + 1) * ((m : K) + γ + 1) := by rw [ascPochhammer_succ_eval]; ring
  rw [hp_succ, mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hAm, one_mul, hS_rec m]
  cases m with
  | zero => simp
  | succ r =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hPr := left_ne_zero_of_mul (ascPochhammer_succ_eval r (γ + 1) ▸ hPm)
    have hAr : ((r + 1 : ℕ) : K) + γ ≠ 0 :=
      (show γ + 1 + (r : K) = ((r + 1 : ℕ) : K) + γ by push_cast; ring) ▸
        right_ne_zero_of_mul (ascPochhammer_succ_eval r (γ + 1) ▸ hPm)
    have hp_r1 : (ascPochhammer K (r + 1)).eval (γ + 1) =
        (ascPochhammer K r).eval (γ + 1) * (((r + 1 : ℕ) : K) + γ) := by
      rw [ascPochhammer_succ_eval]; push_cast; ring
    rw [hp_r1]
    generalize S (r + 1) = S1; generalize S r = S0
    field_simp [hPr, hAr]

/-- Explicit terminating `${}_3F_2(1)` representation of $\mathscr{L}_n^{(\alpha)}(x; \gamma)$
(`\eqref{ALP_exp}`) via `Hypergeometric.terminatingGeneralized`. -/
theorem eval_assocLaguerrePoly_eq_sum_terminatingGeneralized (K : Type*) [Field K] [CharZero K]
    (α γ x : K) (n : ℕ)
    (hγ1 : (ascPochhammer K n).eval (γ + 1) ≠ 0)
    (hγα1 : (ascPochhammer K n).eval (γ + α + 1) ≠ 0) :
    (assocLaguerrePoly K α γ n).eval x =
      (ascPochhammer K n).eval (γ + α + 1) / (n ! : K) *
        ∑ k ∈ range (n + 1),
          ((ascPochhammer K k).eval (-(n : K)) * x ^ k /
            ((ascPochhammer K k).eval (γ + 1) * (ascPochhammer K k).eval (γ + α + 1))) *
          Hypergeometric.terminatingGeneralized (n - k)
            ![-((n - k : ℕ) : K), γ + α, γ]
            ![γ + α + (k : K) + 1, γ + (k : K) + 1] 1 := by
  rw [eval_assocLaguerrePoly_eq_doubleSum K α γ x n hγ1, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Hypergeometric.terminatingGeneralized_def]
  simp_rw [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n - k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [alpTerm_of_le K α γ (by omega), Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  have hp_γ1 : (ascPochhammer K n).eval (γ + 1) =
      (ascPochhammer K k).eval (γ + 1) * (ascPochhammer K j).eval (γ + (k : K) + 1) *
        (ascPochhammer K (n - k - j)).eval (γ + 1 + (k : K) + (j : K)) := by
    conv_lhs => rw [show n = k + j + (n - k - j) by omega]
    rw [ascPochhammer_add_eq (γ + 1) (k + j) (n - k - j), ascPochhammer_add_eq (γ + 1) k j,
      show γ + 1 + ((k + j : ℕ) : K) = γ + 1 + (k : K) + (j : K) by push_cast; ring]
    congr 2; rw [show γ + 1 + (k : K) = γ + (k : K) + 1 by ring]
  have hp_γα1 : (ascPochhammer K n).eval (γ + α + 1) =
      (ascPochhammer K k).eval (γ + α + 1) * (ascPochhammer K j).eval (γ + α + (k : K) + 1) *
        (ascPochhammer K (n - k - j)).eval (γ + α + 1 + (k : K) + (j : K)) := by
    conv_lhs => rw [show n = k + j + (n - k - j) by omega]
    rw [ascPochhammer_add_eq (γ + α + 1) (k + j) (n - k - j),
      ascPochhammer_add_eq (γ + α + 1) k j,
      show γ + α + 1 + ((k + j : ℕ) : K) = γ + α + 1 + (k : K) + (j : K) by push_cast; ring]
    congr 2; rw [show γ + α + 1 + (k : K) = γ + α + (k : K) + 1 by ring]
  have hγ1_k := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hγ1
  have hγ1_j := left_ne_zero_of_mul
    (right_ne_zero_of_mul (by rw [mul_assoc] at hp_γ1; exact hp_γ1 ▸ hγ1))
  have hγ1_rem := right_ne_zero_of_mul
    (right_ne_zero_of_mul (by rw [mul_assoc] at hp_γ1; exact hp_γ1 ▸ hγ1))
  have hγα1_k := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hγα1
  have hγα1_j := left_ne_zero_of_mul
    (right_ne_zero_of_mul (by rw [mul_assoc] at hp_γα1; exact hp_γα1 ▸ hγα1))
  have hnf : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnkf : (((n - k)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hnkjf : (((n - k - j)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (n - k - j).factorial_ne_zero
  have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  rw [ascPochhammer_neg_natCast_eq hkn, ascPochhammer_neg_natCast_eq hj_le, hp_γ1, hp_γα1,
    pow_add]
  field_simp [hγ1_k, hγ1_j, hγ1_rem, hγα1_k, hγα1_j, hnf, hnkf, hnkjf, hjf]

/-- Topological-field `Hypergeometric.generalized` form of the explicit `${}_3F_2(1)`
representation `\eqref{ALP_exp}` of $\mathscr{L}_n^{(\alpha)}(x; \gamma)$. -/
theorem eval_assocLaguerrePoly_eq_sum_generalized (K : Type*) [Field K] [CharZero K]
    [TopologicalSpace K] (α γ x : K) (n : ℕ)
    (hγ1 : (ascPochhammer K n).eval (γ + 1) ≠ 0)
    (hγα1 : (ascPochhammer K n).eval (γ + α + 1) ≠ 0) :
    (assocLaguerrePoly K α γ n).eval x =
      (ascPochhammer K n).eval (γ + α + 1) / (n ! : K) *
        ∑ k ∈ range (n + 1),
          ((ascPochhammer K k).eval (-(n : K)) * x ^ k /
            ((ascPochhammer K k).eval (γ + 1) * (ascPochhammer K k).eval (γ + α + 1))) *
          Hypergeometric.generalized
            ![(k : K) - (n : K), γ + α, γ]
            ![γ + α + (k : K) + 1, γ + (k : K) + 1] 1 := by
  rw [eval_assocLaguerrePoly_eq_sum_terminatingGeneralized K α γ x n hγ1 hγα1]
  congr 1; refine sum_congr rfl fun k hk ↦ ?_
  rw [Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (i₀ := 0) rfl,
    show -((n - k : ℕ) : K) = (k : K) - (n : K) by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring]

/-- Real positivity-regime specialization of `\eqref{ALP_exp}` for $\alpha > -1$ and
$\gamma \ge 0$. -/
theorem eval_assocLaguerrePoly_real_eq_sum_terminatingGeneralized {α γ : ℝ} (x : ℝ) (n : ℕ)
    (hα : -1 < α) (hγ : 0 ≤ γ) :
    (assocLaguerrePoly ℝ α γ n).eval x =
      (ascPochhammer ℝ n).eval (γ + α + 1) / (n ! : ℝ) *
        ∑ k ∈ range (n + 1),
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * x ^ k /
            ((ascPochhammer ℝ k).eval (γ + 1) * (ascPochhammer ℝ k).eval (γ + α + 1))) *
          Hypergeometric.terminatingGeneralized (n - k)
            ![-((n - k : ℕ) : ℝ), γ + α, γ]
            ![γ + α + (k : ℝ) + 1, γ + (k : ℝ) + 1] 1 := by
  refine eval_assocLaguerrePoly_eq_sum_terminatingGeneralized ℝ α γ x n ?_ ?_
  · rw [ascPochhammer_eval_eq_prod]
    exact prod_ne_zero_iff.mpr fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  · rw [ascPochhammer_eval_eq_prod]
    exact prod_ne_zero_iff.mpr fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma terminatingGeneralized_three_swap_top {K : Type*} [Field K] (m : ℕ)
    (a₀ a₁ a₂ b₀ b₁ : K) (z : K) :
    Hypergeometric.terminatingGeneralized m ![a₀, a₁, a₂] ![b₀, b₁] z =
      Hypergeometric.terminatingGeneralized m ![a₀, a₂, a₁] ![b₀, b₁] z := by
  rw [Hypergeometric.terminatingGeneralized_def, Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Rahman's Hall–Thomae transformed terminating `${}_3F_2(1)` representation of
$\mathscr{L}_n^{(\alpha)}(x; \gamma)$ via `Hypergeometric.terminatingGeneralized`. -/
theorem eval_assocLaguerrePoly_eq_sum_terminatingGeneralized_rahman (K : Type*) [Field K]
    [CharZero K] (α γ x : K) (n : ℕ)
    (hγ1 : (ascPochhammer K n).eval (γ + 1) ≠ 0)
    (hγα1 : (ascPochhammer K n).eval (γ + α + 1) ≠ 0)
    (hα1 : (ascPochhammer K n).eval (α + 1) ≠ 0) :
    (assocLaguerrePoly K α γ n).eval x =
      (ascPochhammer K n).eval (α + 1) / (n ! : K) *
        ∑ k ∈ range (n + 1),
          ((ascPochhammer K k).eval (-(n : K)) * x ^ k /
            ((ascPochhammer K k).eval (γ + 1) * (ascPochhammer K k).eval (α + 1))) *
          Hypergeometric.terminatingGeneralized (n - k)
            ![(k : K) - (n : K), 1 - α + (k : K), γ]
            ![-α - (n : K), γ + (k : K) + 1] 1 := by
  rw [eval_assocLaguerrePoly_eq_sum_terminatingGeneralized K α γ x n hγ1 hγα1, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hγ1_k := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hγ1
  have hγα1_k := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hγα1
  have hα1_k := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hα1
  have hp_γ1 : (ascPochhammer K n).eval (γ + 1) =
      (ascPochhammer K k).eval (γ + 1) * (ascPochhammer K (n - k)).eval (γ + (k : K) + 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkn, ascPochhammer_add_eq]
    congr 2; ring
  have hp_γα1 : (ascPochhammer K n).eval (γ + α + 1) =
      (ascPochhammer K k).eval (γ + α + 1) *
        (ascPochhammer K (n - k)).eval (γ + α + (k : K) + 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkn, ascPochhammer_add_eq]
    congr 2; ring
  have hp_α1 : (ascPochhammer K n).eval (α + 1) =
      (ascPochhammer K k).eval (α + 1) * (ascPochhammer K (n - k)).eval (α + (k : K) + 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkn, ascPochhammer_add_eq]
    congr 2; ring
  have hc : (ascPochhammer K (n - k)).eval (γ + α + (k : K) + 1) ≠ 0 :=
    right_ne_zero_of_mul (hp_γα1 ▸ hγα1)
  have hd : (ascPochhammer K (n - k)).eval (γ + (k : K) + 1) ≠ 0 :=
    right_ne_zero_of_mul (hp_γ1 ▸ hγ1)
  have hca_eq : (γ + α + (k : K) + 1) - γ = α + (k : K) + 1 := by ring
  have hca : (ascPochhammer K (n - k)).eval ((γ + α + (k : K) + 1) - γ) ≠ 0 :=
    hca_eq ▸ right_ne_zero_of_mul (hp_α1 ▸ hα1)
  have htr := terminatingGeneralized_three_two_transform (n - k) γ (γ + α)
    (γ + α + (k : K) + 1) (γ + (k : K) + 1) hc hd hca
  have harg1 : (γ + (k : K) + 1) - (γ + α) = 1 - α + (k : K) := by ring
  have harg2 : γ - (γ + α + (k : K) + 1) + 1 - ((n - k : ℕ) : K) = -α - (n : K) := by
    rw [Nat.cast_sub hkn]; ring
  have harg3 : -((n - k : ℕ) : K) = (k : K) - (n : K) := by rw [Nat.cast_sub hkn]; ring
  rw [terminatingGeneralized_three_swap_top (n - k) (-((n - k : ℕ) : K)) (γ + α) γ, htr,
    terminatingGeneralized_three_swap_top (n - k) (-((n - k : ℕ) : K)) γ,
    hca_eq, harg1, harg2, harg3, hp_γα1, hp_α1]
  have hnf : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hγ1_k, hγα1_k, hα1_k, hc, hnf]

/-- Topological-field `Hypergeometric.generalized` form of Rahman's transformed `${}_3F_2(1)`
representation of $\mathscr{L}_n^{(\alpha)}(x; \gamma)$. -/
theorem eval_assocLaguerrePoly_eq_sum_generalized_rahman (K : Type*) [Field K] [CharZero K]
    [TopologicalSpace K] (α γ x : K) (n : ℕ)
    (hγ1 : (ascPochhammer K n).eval (γ + 1) ≠ 0)
    (hγα1 : (ascPochhammer K n).eval (γ + α + 1) ≠ 0)
    (hα1 : (ascPochhammer K n).eval (α + 1) ≠ 0) :
    (assocLaguerrePoly K α γ n).eval x =
      (ascPochhammer K n).eval (α + 1) / (n ! : K) *
        ∑ k ∈ range (n + 1),
          ((ascPochhammer K k).eval (-(n : K)) * x ^ k /
            ((ascPochhammer K k).eval (γ + 1) * (ascPochhammer K k).eval (α + 1))) *
          Hypergeometric.generalized
            ![(k : K) - (n : K), 1 - α + (k : K), γ]
            ![-α - (n : K), γ + (k : K) + 1] 1 := by
  rw [eval_assocLaguerrePoly_eq_sum_terminatingGeneralized_rahman K α γ x n hγ1 hγα1 hα1]
  congr 1; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (i₀ := 0)
    (by simp [Nat.cast_sub hkn])]

end Papers.arxiv_2306_05371
