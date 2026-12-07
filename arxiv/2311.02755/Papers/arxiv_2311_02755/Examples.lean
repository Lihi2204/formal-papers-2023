module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nourredine Houari and Faouzi Haddouchi,
   "Solvability of a sixth-order boundary value problem with multi-point and multi-term
   integral boundary conditions", arXiv:2311.02755 (v2), https://arxiv.org/abs/2311.02755.
   Original paper copyright (c) 2023 Nourredine Houari and Faouzi Haddouchi, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2311_02755.KrasnoselskiiZabreikoExistence
public import Papers.arxiv_2311_02755.RusUniqueness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Illustrative Examples for the Sixth-Order Boundary Value Problem

Formalizes both examples from Section 4 of Houari and Haddouchi (`arXiv:2311.02755v2`):

1. **Example 4.1 (`\label{exp1}`, `\eqref{exmple1/3eq001}`)**: the problem with $m = 2$,
   $\alpha_1 = 1$, $\beta = (3, 4)$, $\eta = (1/4, 1/3)$, $\mu = -73/12$, and forcing
   $f(t, u) = t + 10^3 \arctan u$, verifying the Lipschitz bound $L = 10^3$, the decimal
   evaluation $|\Phi - 0.000902884| < 10^{-9}$, and the Rus contraction threshold $L \Phi < 1$ at
   $p = 2$ to deduce a unique $C^6([0, 1])$ solution.
2. **Example 4.2 (`\label{exp2}`, `\eqref{exmple2/3eq002}`)**: the problem with $m = 3$,
   $\alpha = (1, 2)$, $\beta = (1/3, 2/5, 1/4)$, $\eta = (1/2, 2/3, 4/5)$, $\mu = -5/12$, and
   asymptotically linear forcing $f(t, u) = p(t) g(u)$ with $p(t) = 10 t e^{-t^2}$ and
   $g(u) = (1 + 150 u^3 + \sin u)/(1 + 2u^2)$, verifying $p^* = 5\sqrt{2/e}$,
   $M = \frac{11}{720}\sqrt{2/e}$, $\lim_{|u| \to \infty} g(u)/u = 75$, $p(1)g(0) \ne 0$, and
   $|75| < M^{-1}$ to deduce at least one nontrivial $C^6([0, 1])$ solution.

## Main declarations

- `Papers.arxiv_2311_02755.example1BVP`, `Papers.arxiv_2311_02755.example1BVP_def`,
  `Papers.arxiv_2311_02755.example1BVP_mu`, `Papers.arxiv_2311_02755.example1Forcing`,
  `Papers.arxiv_2311_02755.example1Forcing_def`,
  `Papers.arxiv_2311_02755.continuousOn_example1Forcing`,
  `Papers.arxiv_2311_02755.abs_example1Forcing_sub_le`,
  `Papers.arxiv_2311_02755.abs_example1BVP_rusPhi_sub_lt`,
  `Papers.arxiv_2311_02755.example1BVP_rusPhi_lt`,
  `Papers.arxiv_2311_02755.existsUnique_example1BVP_sol`: Example 4.1 parameters, Lipschitz
  estimate, nine-digit decimal evaluation of $\Phi$, $L^2$ Rus contraction verification, and unique
  $C^6([0, 1])$ solution.
- `Papers.arxiv_2311_02755.example2BVP`, `Papers.arxiv_2311_02755.example2BVP_def`,
  `Papers.arxiv_2311_02755.example2BVP_mu`, `Papers.arxiv_2311_02755.example2P`,
  `Papers.arxiv_2311_02755.example2P_def`, `Papers.arxiv_2311_02755.example2G`,
  `Papers.arxiv_2311_02755.example2G_def`, `Papers.arxiv_2311_02755.example2Forcing_eq`,
  `Papers.arxiv_2311_02755.continuousOn_example2P`,
  `Papers.arxiv_2311_02755.continuous_example2G`,
  `Papers.arxiv_2311_02755.tendsto_example2G_div_cobounded`,
  `Papers.arxiv_2311_02755.sSup_abs_example2P`,
  `Papers.arxiv_2311_02755.example2BVP_kzConst`,
  `Papers.arxiv_2311_02755.abs_gamma_lt_inv_kzConst_example2`,
  `Papers.arxiv_2311_02755.exists_nontrivial_example2BVP_sol`: Example 4.2 parameters,
  asymptotic limit, exact $M = \frac{11}{720}\sqrt{2/e}$ calculation, spectral inequality, and
  nontrivial $C^6([0, 1])$ solution.

## Source correspondence

All labels refer to `main.tex` (`arXiv:2311.02755v2`):
- Section 4, Example 4.1 (`\label{exp1}`, `\eqref{exmple1/3eq001}`, lines 477–511):
  `Papers.arxiv_2311_02755.example1BVP`, `Papers.arxiv_2311_02755.example1BVP_mu`,
  `Papers.arxiv_2311_02755.example1Forcing`,
  `Papers.arxiv_2311_02755.abs_example1BVP_rusPhi_sub_lt`,
  `Papers.arxiv_2311_02755.example1BVP_rusPhi_lt`,
  `Papers.arxiv_2311_02755.existsUnique_example1BVP_sol`.
- Section 4, Example 4.2 (`\label{exp2}`, `\eqref{exmple2/3eq002}`, lines 512–531):
  `Papers.arxiv_2311_02755.example2BVP`, `Papers.arxiv_2311_02755.example2BVP_mu`,
  `Papers.arxiv_2311_02755.example2P`, `Papers.arxiv_2311_02755.example2G`,
  `Papers.arxiv_2311_02755.sSup_abs_example2P`,
  `Papers.arxiv_2311_02755.example2BVP_kzConst`,
  `Papers.arxiv_2311_02755.abs_gamma_lt_inv_kzConst_example2`,
  `Papers.arxiv_2311_02755.exists_nontrivial_example2BVP_sol`.
-/

public section

namespace Papers.arxiv_2311_02755

open MeasureTheory Set Filter Bornology
open scoped BigOperators Topology

/-! ### Example 4.1 -/

private lemma leftIdx_eq_of_val {P : NonlocalBVP6} {i : Fin (P.m - 1)} {j : Fin P.m}
    (h : i.1 = j.1) : P.leftIdx i = j :=
  Fin.ext (by rw [P.leftIdx_val, h])

private lemma rightIdx_eq_of_val {P : NonlocalBVP6} {i : Fin (P.m - 1)} {j : Fin P.m}
    (h : i.1 + 1 = j.1) : P.rightIdx i = j :=
  Fin.ext (by rw [P.rightIdx_val, h])

/-- Concrete two-node nonlocal boundary-value parameters: $m = 2$, $\alpha_1 = 1$,
$\beta = (3, 4)$, and $\eta = (1/4, 1/3)$. -/
noncomputable def example1BVP : NonlocalBVP6 where
  m := 2
  hm := le_rfl
  α := ![1]
  β := ![3, 4]
  η := ![1 / 4, 1 / 3]
  η_pos := by norm_num
  η_strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
    norm_num
  η_le_one := by norm_num

/-- Explicit unfolding formula for `example1BVP`. -/
lemma example1BVP_def :
    example1BVP =
      { m := 2
        hm := le_rfl
        α := ![1]
        β := ![3, 4]
        η := ![1 / 4, 1 / 3]
        η_pos := by norm_num
        η_strictMono := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp at hab ⊢
          norm_num
        η_le_one := by norm_num } := by
  rfl

/-- Exact resonance denominator $\mu = -73/12$ for `example1BVP`. -/
lemma example1BVP_mu : example1BVP.mu = -73 / 12 := by
  rw [example1BVP_def, NonlocalBVP6.mu_def]
  dsimp only
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  rw [leftIdx_eq_of_val (j := 0) rfl, rightIdx_eq_of_val (j := 1) rfl]
  norm_num

/-- Nonlinear forcing function $f(t, u) = t + 10^3 \arctan u$. -/
noncomputable def example1Forcing (t u : ℝ) : ℝ :=
  t + (10 : ℝ) ^ 3 * Real.arctan u

/-- Explicit unfolding formula for `example1Forcing`. -/
lemma example1Forcing_def (t u : ℝ) :
    example1Forcing t u = t + (10 : ℝ) ^ 3 * Real.arctan u := by
  rfl

/-- Continuity of `example1Forcing` on `[0, 1] × ℝ`. -/
lemma continuousOn_example1Forcing :
    ContinuousOn (fun q : ℝ × ℝ ↦ example1Forcing q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  have hcont : Continuous (fun q : ℝ × ℝ ↦ example1Forcing q.1 q.2) := by
    simp_rw [example1Forcing_def]
    exact continuous_fst.add (continuous_const.mul (Real.continuous_arctan.comp continuous_snd))
  exact hcont.continuousOn

/-- Global Lipschitz bound $|f(t, u_1) - f(t, u_2)| \le 10^3 |u_1 - u_2|$ for `example1Forcing`. -/
lemma abs_example1Forcing_sub_le (t u₁ u₂ : ℝ) :
    |example1Forcing t u₁ - example1Forcing t u₂| ≤ (10 : ℝ) ^ 3 * |u₁ - u₂| := by
  have harctan : |Real.arctan u₁ - Real.arctan u₂| ≤ 1 * |u₁ - u₂| := by
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (f := Real.arctan) (fun x _ ↦ Real.differentiableAt_arctan x)
      (fun x _ ↦ by
        rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by linarith [sq_nonneg x]) (by positivity))
      (Set.mem_univ u₂) (Set.mem_univ u₁)
    simpa only [Real.norm_eq_abs] using hmv
  rw [example1Forcing_def, example1Forcing_def]
  have hsub : (t + (10 : ℝ) ^ 3 * Real.arctan u₁) - (t + (10 : ℝ) ^ 3 * Real.arctan u₂) =
      (10 : ℝ) ^ 3 * (Real.arctan u₁ - Real.arctan u₂) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (by norm_num)]
  calc (10 : ℝ) ^ 3 * |Real.arctan u₁ - Real.arctan u₂|
      ≤ (10 : ℝ) ^ 3 * (1 * |u₁ - u₂|) := mul_le_mul_of_nonneg_left harctan (by norm_num)
    _ = (10 : ℝ) ^ 3 * |u₁ - u₂| := by ring

private lemma integral_sub_pow (t : ℝ) (n : ℕ) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ n = t ^ (n + 1) / ((n : ℝ) + 1) := by
  have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n) t (a := 0) (b := t)
  rw [sub_zero, sub_self] at hcomp
  rw [hcomp, integral_pow]
  simp

private lemma integral_mul_max_sub_pow {g : ℝ → ℝ} (hg : Continuous g) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : k ≠ 0) :
    ∫ s in (0 : ℝ)..1, g s * max 0 (x - s) ^ k = ∫ s in (0 : ℝ)..x, g s * (x - s) ^ k := by
  have hcont : Continuous fun s : ℝ ↦ g s * max 0 (x - s) ^ k :=
    hg.mul ((continuous_const.max (continuous_const.sub continuous_id)).pow k)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 x) (hcont.intervalIntegrable (μ := volume) x 1)
  have hleft : ∫ s in (0 : ℝ)..x, g s * max 0 (x - s) ^ k =
      ∫ s in (0 : ℝ)..x, g s * (x - s) ^ k := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hx.1] at hs
    rw [max_eq_right (sub_nonneg.mpr hs.2)]
  have hright : ∫ s in x..1, g s * max 0 (x - s) ^ k = 0 := by
    have heq0 : Set.EqOn (fun s ↦ g s * max 0 (x - s) ^ k) (fun _ ↦ 0) (Set.uIcc x 1) :=
      fun s hs ↦ by
        rw [Set.uIcc_of_le hx.2] at hs
        dsimp only
        rw [max_eq_left (sub_nonpos.mpr hs.1), zero_pow hk, mul_zero]
    rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]
  rw [← hadd, hleft, hright, add_zero]

private lemma integral_max_sub_pow {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : k ≠ 0) :
    ∫ s in (0 : ℝ)..1, max 0 (x - s) ^ k = x ^ (k + 1) / ((k : ℝ) + 1) := by
  have h1 := integral_mul_max_sub_pow (continuous_const (y := (1 : ℝ))) hx hk
  simp only [one_mul] at h1
  rw [h1, integral_sub_pow]

private lemma integral_one_sub_cube_mul_sub_pow (t : ℝ) (m : ℕ) :
    ∫ s in (0 : ℝ)..t, (1 - s) ^ 3 * (t - s) ^ m =
      (1 - t) ^ 3 * (t ^ (m + 1) / ((m : ℝ) + 1)) +
        3 * (1 - t) ^ 2 * (t ^ (m + 2) / ((m : ℝ) + 2)) +
        3 * (1 - t) * (t ^ (m + 3) / ((m : ℝ) + 3)) +
        t ^ (m + 4) / ((m : ℝ) + 4) := by
  have heq : (fun s : ℝ ↦ (1 - s) ^ 3 * (t - s) ^ m) = fun s ↦
      ((1 - t) ^ 3 * (t - s) ^ m + 3 * (1 - t) ^ 2 * (t - s) ^ (m + 1) +
        3 * (1 - t) * (t - s) ^ (m + 2)) + (t - s) ^ (m + 3) := by
    ext s
    have hs : 1 - s = (1 - t) + (t - s) := by ring
    rw [hs]
    simp only [pow_add, pow_one, pow_two, pow_three]
    ring
  have hi : ∀ k : ℕ, IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ k) volume 0 t :=
    fun _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [heq,
    intervalIntegral.integral_add
      ((((hi m).const_mul _).add ((hi (m + 1)).const_mul _)).add ((hi (m + 2)).const_mul _))
      (hi (m + 3)),
    intervalIntegral.integral_add
      (((hi m).const_mul _).add ((hi (m + 1)).const_mul _)) ((hi (m + 2)).const_mul _),
    intervalIntegral.integral_add ((hi m).const_mul _) ((hi (m + 1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_sub_pow, integral_sub_pow, integral_sub_pow, integral_sub_pow]
  push_cast
  ring

private lemma integral_sub_six_mul_sub_six (a b : ℝ) :
    ∫ s in (0 : ℝ)..a, (b - s) ^ 6 * (a - s) ^ 6 =
      (b - a) ^ 6 * (a ^ 7 / 7) + 6 * (b - a) ^ 5 * (a ^ 8 / 8) +
        15 * (b - a) ^ 4 * (a ^ 9 / 9) + 20 * (b - a) ^ 3 * (a ^ 10 / 10) +
        15 * (b - a) ^ 2 * (a ^ 11 / 11) + 6 * (b - a) * (a ^ 12 / 12) + a ^ 13 / 13 := by
  have heq : (fun s : ℝ ↦ (b - s) ^ 6 * (a - s) ^ 6) = fun s ↦
      (((((b - a) ^ 6 * (a - s) ^ 6 + 6 * (b - a) ^ 5 * (a - s) ^ 7) +
        15 * (b - a) ^ 4 * (a - s) ^ 8) + 20 * (b - a) ^ 3 * (a - s) ^ 9) +
        15 * (b - a) ^ 2 * (a - s) ^ 10) + 6 * (b - a) * (a - s) ^ 11 + (a - s) ^ 12 := by
    ext s; ring
  have hi : ∀ k : ℕ, IntervalIntegrable (fun s : ℝ ↦ (a - s) ^ k) volume 0 a :=
    fun _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 a
  have h1 := ((hi 6).const_mul ((b - a) ^ 6)).add ((hi 7).const_mul (6 * (b - a) ^ 5))
  have h2 := h1.add ((hi 8).const_mul (15 * (b - a) ^ 4))
  have h3 := h2.add ((hi 9).const_mul (20 * (b - a) ^ 3))
  have h4 := h3.add ((hi 10).const_mul (15 * (b - a) ^ 2))
  have h5 := h4.add ((hi 11).const_mul (6 * (b - a)))
  rw [heq, intervalIntegral.integral_add h5 (hi 12),
    intervalIntegral.integral_add h4 ((hi 11).const_mul _),
    intervalIntegral.integral_add h3 ((hi 10).const_mul _),
    intervalIntegral.integral_add h2 ((hi 9).const_mul _),
    intervalIntegral.integral_add h1 ((hi 8).const_mul _),
    intervalIntegral.integral_add ((hi 6).const_mul _) ((hi 7).const_mul _)]
  repeat rw [intervalIntegral.integral_const_mul]
  repeat rw [integral_sub_pow]
  ring

private lemma integral_greenKernel_sq_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, |greenKernel t s| ^ (2 : ℝ) =
      (1 / 14400 : ℝ) *
        (t ^ 10 / 7 -
          2 * t ^ 5 *
            ((1 - t) ^ 3 * (t ^ 6 / 6) + 3 * (1 - t) ^ 2 * (t ^ 7 / 7) +
              3 * (1 - t) * (t ^ 8 / 8) + t ^ 9 / 9) +
          t ^ 11 / 11) := by
  have heq : (fun s : ℝ ↦ |greenKernel t s| ^ (2 : ℝ)) = fun s ↦
      (1 / 14400 : ℝ) *
        ((t ^ 10 * (1 - s) ^ 6 - 2 * t ^ 5 * ((1 - s) ^ 3 * max 0 (t - s) ^ 5)) +
          max 0 (t - s) ^ 10) := by
    ext s
    rw [Real.rpow_two, sq_abs, greenKernel_def]
    split_ifs with hst
    · rw [max_eq_right (sub_nonneg.mpr hst)]
      ring
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hst))]
      norm_num
      ring
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ t ^ 10 * (1 - s) ^ 6) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi2 : IntervalIntegrable
      (fun s : ℝ ↦ 2 * t ^ 5 * ((1 - s) ^ 3 * max 0 (t - s) ^ 5)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi3 : IntervalIntegrable (fun s : ℝ ↦ max 0 (t - s) ^ 10) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sub_pow 1 6,
    integral_mul_max_sub_pow (by fun_prop) ht (by norm_num),
    integral_max_sub_pow ht (by norm_num),
    integral_one_sub_cube_mul_sub_pow t 5]
  norm_num
  ring

private lemma integral_antiderivGreenKernel_diff_sq_of_mem_Icc {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ∫ s in (0 : ℝ)..1, |(∫ τ in a..b, greenKernel τ s)| ^ (2 : ℝ) =
      (1 / 518400 : ℝ) *
        ((b ^ 6 - a ^ 6) ^ 2 / 7 -
          2 * (b ^ 6 - a ^ 6) *
            ((1 - b) ^ 3 * (b ^ 7 / 7) + 3 * (1 - b) ^ 2 * (b ^ 8 / 8) +
              3 * (1 - b) * (b ^ 9 / 9) + b ^ 10 / 10) +
          b ^ 13 / 13 +
          2 * (b ^ 6 - a ^ 6) *
            ((1 - a) ^ 3 * (a ^ 7 / 7) + 3 * (1 - a) ^ 2 * (a ^ 8 / 8) +
              3 * (1 - a) * (a ^ 9 / 9) + a ^ 10 / 10) +
          a ^ 13 / 13 -
          2 *
            ((b - a) ^ 6 * (a ^ 7 / 7) + 6 * (b - a) ^ 5 * (a ^ 8 / 8) +
              15 * (b - a) ^ 4 * (a ^ 9 / 9) + 20 * (b - a) ^ 3 * (a ^ 10 / 10) +
              15 * (b - a) ^ 2 * (a ^ 11 / 11) + 6 * (b - a) * (a ^ 12 / 12) +
              a ^ 13 / 13)) := by
  let c : ℝ := b ^ 6 - a ^ 6
  have kant : ∀ x s : ℝ,
      antiderivGreenKernel x s = (1 / 720 : ℝ) * (x ^ 6 * (1 - s) ^ 3 - max 0 (x - s) ^ 6) :=
    fun x s ↦ by
      rw [antiderivGreenKernel_def]
      split_ifs with h
      · rw [max_eq_right (sub_nonneg.mpr h)]
      · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]; ring
  have heq : (fun s : ℝ ↦ |(∫ τ in a..b, greenKernel τ s)| ^ (2 : ℝ)) = fun s ↦
      (1 / 518400 : ℝ) *
        (((((c ^ 2 * (1 - s) ^ 6 - 2 * c * ((1 - s) ^ 3 * max 0 (b - s) ^ 6)) +
          max 0 (b - s) ^ 12) + 2 * c * ((1 - s) ^ 3 * max 0 (a - s) ^ 6)) +
          max 0 (a - s) ^ 12) -
          2 * (max 0 (b - s) ^ 6 * max 0 (a - s) ^ 6)) := by
    ext s
    rw [intervalIntegral_greenKernel, Real.rpow_two, sq_abs, kant b s, kant a s]
    have hpow_b : (max 0 (b - s) ^ 6) ^ 2 = max 0 (b - s) ^ 12 := (pow_mul _ 6 2).symm
    have hpow_a : (max 0 (a - s) ^ 6) ^ 2 = max 0 (a - s) ^ 12 := (pow_mul _ 6 2).symm
    dsimp only [c]
    linear_combination (1 / 518400 : ℝ) * (-hpow_b - hpow_a)
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ c ^ 2 * (1 - s) ^ 6) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi2 : IntervalIntegrable
      (fun s : ℝ ↦ 2 * c * ((1 - s) ^ 3 * max 0 (b - s) ^ 6)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi3 : IntervalIntegrable (fun s : ℝ ↦ max 0 (b - s) ^ 12) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi4 : IntervalIntegrable
      (fun s : ℝ ↦ 2 * c * ((1 - s) ^ 3 * max 0 (a - s) ^ 6)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi5 : IntervalIntegrable (fun s : ℝ ↦ max 0 (a - s) ^ 12) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi6 : IntervalIntegrable
      (fun s : ℝ ↦ 2 * (max 0 (b - s) ^ 6 * max 0 (a - s) ^ 6)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hcross : ∫ s in (0 : ℝ)..a, max 0 (b - s) ^ 6 * (a - s) ^ 6 =
      ∫ s in (0 : ℝ)..a, (b - s) ^ 6 * (a - s) ^ 6 := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ha.1] at hs
    rw [max_eq_right (sub_nonneg.mpr (hs.2.trans hab))]
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((((hi1.sub hi2).add hi3).add hi4).add hi5) hi6,
    intervalIntegral.integral_add (((hi1.sub hi2).add hi3).add hi4) hi5,
    intervalIntegral.integral_add ((hi1.sub hi2).add hi3) hi4,
    intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2]
  repeat rw [intervalIntegral.integral_const_mul]
  rw [integral_sub_pow 1 6,
    integral_mul_max_sub_pow (by fun_prop) hb (by norm_num),
    integral_max_sub_pow hb (by norm_num),
    integral_mul_max_sub_pow (by fun_prop) ha (by norm_num),
    integral_max_sub_pow ha (by norm_num),
    integral_mul_max_sub_pow (by fun_prop) ha (by norm_num),
    hcross, integral_one_sub_cube_mul_sub_pow b 6, integral_one_sub_cube_mul_sub_pow a 6,
    integral_sub_six_mul_sub_six a b]
  dsimp only [c]
  norm_num
  ring

private lemma rpow_half_bounds {v lo hi : ℝ} (hlo_nn : 0 ≤ lo) (hv_nn : 0 ≤ v) (hhi_nn : 0 ≤ hi)
    (hlo : lo ^ 2 ≤ v) (hhi : v ≤ hi ^ 2) :
    lo ≤ v ^ (1 / 2 : ℝ) ∧ v ^ (1 / 2 : ℝ) ≤ hi := by
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ (1 / 2 : ℝ) = x := fun x hx ↦ by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
    norm_num
  exact ⟨hsq lo hlo_nn ▸ Real.rpow_le_rpow (sq_nonneg lo) hlo (by norm_num),
    hsq hi hhi_nn ▸ Real.rpow_le_rpow hv_nn hhi (by norm_num)⟩

/-- Nine-digit decimal verification $|\Phi - 0.000902884| < 10^{-9}$ at $p = 2$ for
`example1BVP`. -/
theorem abs_example1BVP_rusPhi_sub_lt :
    |example1BVP.rusPhi 2 - 0.000902884| < 1e-9 := by
  have hG1 : ∫ s in (0 : ℝ)..1, |greenKernel 1 s| ^ (2 : ℝ) = 1 / 1247400 := by
    rw [integral_greenKernel_sq_of_mem_Icc ⟨zero_le_one, le_rfl⟩]; norm_num
  have hG14 : ∫ s in (0 : ℝ)..1, |greenKernel (1 / 4) s| ^ (2 : ℝ) =
      64319 / 10715084410060800 := by
    rw [integral_greenKernel_sq_of_mem_Icc ⟨by norm_num, by norm_num⟩]; norm_num
  have hG13 : ∫ s in (0 : ℝ)..1, |greenKernel (1 / 3) s| ^ (2 : ℝ) =
      1721 / 19092081697920 := by
    rw [integral_greenKernel_sq_of_mem_Icc ⟨by norm_num, by norm_num⟩]; norm_num
  have hKdiff :
      ∫ s in (0 : ℝ)..1, |(∫ τ in (1 / 4 : ℝ)..(1 / 3 : ℝ), greenKernel τ s)| ^ (2 : ℝ) =
        1155329679486887 / 5756390628659883895947264000 := by
    rw [integral_antiderivGreenKernel_diff_sq_of_mem_Icc
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)]
    norm_num
  have hφ : example1BVP.rusPhi 2 =
      (1 / 1247400 : ℝ) ^ (1 / 2 : ℝ) +
        (12 / 73 : ℝ) *
          (1155329679486887 / 5756390628659883895947264000 : ℝ) ^ (1 / 2 : ℝ) +
        (12 / 73 : ℝ) *
          (3 * (64319 / 10715084410060800 : ℝ) ^ (1 / 2 : ℝ) +
            4 * (1721 / 19092081697920 : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [NonlocalBVP6.rusPhi_def, example1BVP_mu, example1BVP_def]
    dsimp only
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    rw [leftIdx_eq_of_val (j := 0) rfl, rightIdx_eq_of_val (j := 1) rfl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hG1, hKdiff, hG14, hG13]
    norm_num
  obtain ⟨hb1_lo, hb1_hi⟩ := rpow_half_bounds
    (v := (1 / 1247400 : ℝ)) (lo := 1119198561 / 1250000000000)
    (hi := 8953588491 / 10000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hbK_lo, hbK_hi⟩ := rpow_half_bounds
    (v := (1155329679486887 / 5756390628659883895947264000 : ℝ))
    (lo := 4479997 / 10000000000000) (hi := 7 / 15625000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hb14_lo, hb14_hi⟩ := rpow_half_bounds
    (v := (64319 / 10715084410060800 : ℝ)) (lo := 24500323 / 10000000000000)
    (hi := 12250163 / 5000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hb13_lo, hb13_hi⟩ := rpow_half_bounds
    (v := (1721 / 19092081697920 : ℝ)) (lo := 94943183 / 10000000000000)
    (hi := 47471593 / 5000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hφ, abs_lt]
  constructor <;> linarith

/-- Rus contraction bound $10^3 \Phi < 1$ at $p = 2$ for `example1BVP`. -/
lemma example1BVP_rusPhi_lt : (10 : ℝ) ^ 3 * example1BVP.rusPhi 2 < 1 := by
  linarith [(abs_lt.mp abs_example1BVP_rusPhi_sub_lt).2]

/-- The sixth-order boundary value problem with $f(t, u) = t + 10^3 \arctan u$, $m = 2$,
$\alpha_1 = 1$, $\beta = (3, 4)$, and $\eta = (1/4, 1/3)$ has a $C^6([0, 1])$ solution that is
unique on $[0, 1]$. -/
theorem existsUnique_example1BVP_sol :
    ∃ u : ℝ → ℝ, IsBVP6Sol example1BVP example1Forcing u ∧
      ∀ w : ℝ → ℝ, IsBVP6Sol example1BVP example1Forcing w → Set.EqOn w u (Set.Icc 0 1) := by
  have hμ : example1BVP.mu ≠ 0 := by rw [example1BVP_mu]; norm_num
  exact existsUnique_bvp6Sol_of_rus example1BVP hμ (by norm_num : (1 : ℝ) < 2)
    continuousOn_example1Forcing (by norm_num : (0 : ℝ) < 10 ^ 3)
    (fun t _ u₁ u₂ ↦ abs_example1Forcing_sub_le t u₁ u₂) example1BVP_rusPhi_lt

/-! ### Example 4.2 -/

/-- Concrete three-node nonlocal boundary-value parameters: $m = 3$, $\alpha = (1, 2)$,
$\beta = (1/3, 2/5, 1/4)$, and $\eta = (1/2, 2/3, 4/5)$. -/
noncomputable def example2BVP : NonlocalBVP6 where
  m := 3
  hm := by norm_num
  α := ![1, 2]
  β := ![1 / 3, 2 / 5, 1 / 4]
  η := ![1 / 2, 2 / 3, 4 / 5]
  η_pos := by norm_num
  η_strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num
  η_le_one := by norm_num

/-- Explicit unfolding formula for `example2BVP`. -/
lemma example2BVP_def :
    example2BVP =
      { m := 3
        hm := by norm_num
        α := ![1, 2]
        β := ![1 / 3, 2 / 5, 1 / 4]
        η := ![1 / 2, 2 / 3, 4 / 5]
        η_pos := by norm_num
        η_strictMono := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num
        η_le_one := by norm_num } := by
  rfl

/-- Exact resonance denominator $\mu = -5/12$ for `example2BVP`. -/
lemma example2BVP_mu : example2BVP.mu = -5 / 12 := by
  rw [example2BVP_def, NonlocalBVP6.mu_def]
  dsimp only
  rw [Fin.sum_univ_two, Fin.sum_univ_three]
  rw [leftIdx_eq_of_val (j := 0) rfl, rightIdx_eq_of_val (j := 1) rfl,
    leftIdx_eq_of_val (j := 1) rfl, rightIdx_eq_of_val (j := 2) rfl]
  norm_num

/-- Weight function $p(t) = 10 t e^{-t^2}$. -/
noncomputable def example2P (t : ℝ) : ℝ :=
  10 * t * Real.exp (-(t ^ 2))

/-- Explicit unfolding formula for `example2P`. -/
lemma example2P_def (t : ℝ) : example2P t = 10 * t * Real.exp (-(t ^ 2)) := by
  rfl

/-- Nonlinearity factor $g(u) = (1 + 150 u^3 + \sin u) / (1 + 2u^2)$. -/
noncomputable def example2G (u : ℝ) : ℝ :=
  (1 + 150 * u ^ 3 + Real.sin u) / (1 + 2 * u ^ 2)

/-- Explicit unfolding formula for `example2G`. -/
lemma example2G_def (u : ℝ) :
    example2G u = (1 + 150 * u ^ 3 + Real.sin u) / (1 + 2 * u ^ 2) := by
  rfl

/-- Algebraic identification of `example2P t * example2G u` with the combined rational-exponential
forcing expression $10 t (1 + 150 u^3 + \sin u) e^{-t^2} / (1 + 2 u^2)$. -/
lemma example2Forcing_eq (t u : ℝ) :
    example2P t * example2G u =
      10 * t * (1 + 150 * u ^ 3 + Real.sin u) * Real.exp (-(t ^ 2)) / (1 + 2 * u ^ 2) := by
  rw [example2P_def, example2G_def]
  ring

/-- Continuity of `example2P` on `[0, 1]`. -/
lemma continuousOn_example2P : ContinuousOn example2P (Set.Icc 0 1) := by
  have heq : example2P = fun t ↦ 10 * t * Real.exp (-(t ^ 2)) := funext example2P_def
  rw [heq]
  exact (Continuous.continuousOn (by fun_prop))

/-- Global continuity of `example2G` on $\mathbb{R}$. -/
lemma continuous_example2G : Continuous example2G := by
  have heq : example2G = fun u ↦ (1 + 150 * u ^ 3 + Real.sin u) / (1 + 2 * u ^ 2) :=
    funext example2G_def
  rw [heq]
  refine Continuous.div (by fun_prop) (by fun_prop) fun u ↦ ?_
  have hpos : 0 < 1 + 2 * u ^ 2 := by positivity
  exact hpos.ne'

/-- Two-sided asymptotic linearity $\lim_{|u| \to \infty} g(u) / u = 75$ along `cobounded ℝ`
for `example2G`. -/
lemma tendsto_example2G_div_cobounded :
    Tendsto (fun u : ℝ ↦ example2G u / u) (cobounded ℝ) (𝓝 75) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcob : ∀ᶠ u : ℝ in cobounded ℝ, (1 : ℝ) ≤ ‖u‖ :=
    (tendsto_norm_cobounded_atTop (E := ℝ)).eventually (Ici_mem_atTop 1)
  have hlim1 : Tendsto (fun u : ℝ ↦ (2 : ℝ) / ‖u‖) (cobounded ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_norm_cobounded_atTop
  have hpow : Tendsto (fun u : ℝ ↦ ‖u‖ ^ 2) (cobounded ℝ) atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_norm_cobounded_atTop (E := ℝ))
  have hlim2 : Tendsto (fun u : ℝ ↦ (75 : ℝ) / (2 * ‖u‖ ^ 2)) (cobounded ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hpow.const_mul_atTop (by norm_num))
  have hlim_sum : Tendsto (fun u : ℝ ↦ (2 : ℝ) / ‖u‖ + 75 / (2 * ‖u‖ ^ 2))
      (cobounded ℝ) (𝓝 (0 + 0)) := hlim1.add hlim2
  rw [add_zero] at hlim_sum
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_sum
  filter_upwards [hcob] with u hu
  have hu_pos : 0 < |u| := by simpa only [Real.norm_eq_abs] using lt_of_lt_of_le zero_lt_one hu
  have hu0 : u ≠ 0 := abs_pos.mp hu_pos
  have hden1 : 0 < 1 + 2 * u ^ 2 := by positivity
  have hdiff : example2G u / u - 75 = (1 + Real.sin u - 75 * u) / (u * (1 + 2 * u ^ 2)) := by
    rw [example2G_def]
    field_simp [hu0, hden1.ne']
    ring
  rw [Real.norm_eq_abs, hdiff, abs_div, abs_mul, abs_of_pos hden1]
  have hnum : |1 + Real.sin u - 75 * u| ≤ 2 + 75 * |u| := by
    calc |1 + Real.sin u - 75 * u|
        ≤ |1 + Real.sin u| + |75 * u| := abs_sub _ _
      _ ≤ (|1| + |Real.sin u|) + |75 * u| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (1 + 1) + 75 * |u| := by
          rw [abs_one, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 75)]
          exact add_le_add (add_le_add le_rfl (Real.abs_sin_le_one u)) le_rfl
      _ = 2 + 75 * |u| := by norm_num
  have hdiv1 : (2 + 75 * |u|) / (|u| * (1 + 2 * u ^ 2)) =
      2 / (|u| * (1 + 2 * u ^ 2)) + 75 * |u| / (|u| * (1 + 2 * u ^ 2)) :=
    add_div _ _ _
  have hbound1 : 2 / (|u| * (1 + 2 * u ^ 2)) ≤ 2 / |u| := by
    refine div_le_div_of_nonneg_left (by norm_num) hu_pos ?_
    calc |u| = |u| * 1 := (mul_one _).symm
      _ ≤ |u| * (1 + 2 * u ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg u]) hu_pos.le
  have hbound2 : 75 * |u| / (|u| * (1 + 2 * u ^ 2)) ≤ 75 / (2 * |u| ^ 2) := by
    have hcan : 75 * |u| / (|u| * (1 + 2 * u ^ 2)) = 75 / (1 + 2 * u ^ 2) := by
      field_simp [hu_pos.ne']
    rw [hcan, sq_abs]
    have h2u : 0 < 2 * u ^ 2 := by positivity [abs_pos.mp hu_pos]
    exact div_le_div_of_nonneg_left (by norm_num) h2u (by linarith)
  calc |1 + Real.sin u - 75 * u| / (|u| * (1 + 2 * u ^ 2))
      ≤ (2 + 75 * |u|) / (|u| * (1 + 2 * u ^ 2)) :=
        div_le_div_of_nonneg_right hnum (mul_nonneg hu_pos.le hden1.le)
    _ = 2 / (|u| * (1 + 2 * u ^ 2)) + 75 * |u| / (|u| * (1 + 2 * u ^ 2)) := hdiv1
    _ ≤ 2 / |u| + 75 / (2 * |u| ^ 2) := add_le_add hbound1 hbound2
    _ = 2 / ‖u‖ + 75 / (2 * ‖u‖ ^ 2) := by simp only [Real.norm_eq_abs]

/-- Exact maximum value $p^* = \sup_{t \in [0, 1]} |10 t e^{-t^2}| = 5 \sqrt{2 / e}$. -/
lemma sSup_abs_example2P :
    sSup ((fun t ↦ |example2P t|) '' Set.Icc 0 1) = 5 * Real.sqrt (2 / Real.exp 1) := by
  let m : ℝ := 5 * Real.sqrt (2 / Real.exp 1)
  have hm_nn : 0 ≤ m := by positivity
  have hm_sq : m ^ 2 = 50 / Real.exp 1 := by
    dsimp only [m]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  refine le_antisymm (Real.sSup_le ?_ hm_nn) ?_
  · rintro _ ⟨t, ht, rfl⟩
    dsimp only
    have hp_nn : 0 ≤ example2P t := by
      rw [example2P_def]
      exact mul_nonneg (mul_nonneg (by norm_num) ht.1) (Real.exp_pos _).le
    rw [abs_of_nonneg hp_nn]
    have hexp_le : (2 * t ^ 2) * Real.exp (-(2 * t ^ 2)) ≤ 1 / Real.exp 1 := by
      have hexp1 : 2 * t ^ 2 ≤ Real.exp (2 * t ^ 2 - 1) := by
        linarith [Real.add_one_le_exp (2 * t ^ 2 - 1)]
      have hmul : (2 * t ^ 2) * Real.exp (-(2 * t ^ 2)) ≤
          Real.exp (2 * t ^ 2 - 1) * Real.exp (-(2 * t ^ 2)) :=
        mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le
      have hprod : Real.exp (2 * t ^ 2 - 1) * Real.exp (-(2 * t ^ 2)) = 1 / Real.exp 1 := by
        rw [← Real.exp_add, show (2 * t ^ 2 - 1) + -(2 * t ^ 2) = -1 by ring, Real.exp_neg,
          one_div]
      exact hmul.trans_eq hprod
    have hsq : example2P t ^ 2 ≤ m ^ 2 := by
      rw [example2P_def, hm_sq]
      have hrewrite : (10 * t * Real.exp (-(t ^ 2))) ^ 2 =
          50 * ((2 * t ^ 2) * Real.exp (-(2 * t ^ 2))) := by
        have hexp2 : Real.exp (-(t ^ 2)) ^ 2 = Real.exp (-(2 * t ^ 2)) := by
          rw [sq, ← Real.exp_add]
          ring_nf
        calc (10 * t * Real.exp (-(t ^ 2))) ^ 2
            = 100 * t ^ 2 * Real.exp (-(t ^ 2)) ^ 2 := by ring
          _ = 50 * ((2 * t ^ 2) * Real.exp (-(2 * t ^ 2))) := by rw [hexp2]; ring
      rw [hrewrite]
      calc 50 * ((2 * t ^ 2) * Real.exp (-(2 * t ^ 2)))
          ≤ 50 * (1 / Real.exp 1) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = 50 / Real.exp 1 := by ring
    exact (abs_le_of_sq_le_sq' hsq hm_nn).2
  · let t₀ : ℝ := 1 / Real.sqrt 2
    have hsqrt2_ge1 : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ hsqrt2_ge1 (by positivity)⟩
    have hpt_nn : 0 ≤ example2P t₀ := by
      rw [example2P_def]
      exact mul_nonneg (mul_nonneg (by norm_num) ht₀_mem.1) (Real.exp_pos _).le
    have hpt_sq : example2P t₀ ^ 2 = m ^ 2 := by
      rw [example2P_def, hm_sq]
      have ht₀_sq : t₀ ^ 2 = 1 / 2 := by
        dsimp only [t₀]
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hexp_sq : Real.exp (-(t₀ ^ 2)) ^ 2 = 1 / Real.exp 1 := by
        rw [ht₀_sq, sq, ← Real.exp_add, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num,
          Real.exp_neg, one_div]
      calc (10 * t₀ * Real.exp (-(t₀ ^ 2))) ^ 2
          = 100 * t₀ ^ 2 * Real.exp (-(t₀ ^ 2)) ^ 2 := by ring
        _ = 100 * (1 / 2) * (1 / Real.exp 1) := by rw [hexp_sq, ht₀_sq]
        _ = 50 / Real.exp 1 := by ring
    have hpt_eq : |example2P t₀| = m := by
      rw [abs_of_nonneg hpt_nn]
      exact (sq_eq_sq₀ hpt_nn hm_nn).mp hpt_sq
    exact le_csSup (isCompact_Icc.image_of_continuousOn continuousOn_example2P.abs).bddAbove
      ⟨t₀, ht₀_mem, hpt_eq⟩

/-- Exact Krasnosel'skii--Zabreiko constant $M = \frac{11}{720} \sqrt{2 / e}$ for `example2BVP`. -/
lemma example2BVP_kzConst :
    example2BVP.kzConst example2P = (11 / 720 : ℝ) * Real.sqrt (2 / Real.exp 1) := by
  rw [NonlocalBVP6.kzConst_eq_mul_div, sSup_abs_example2P, example2BVP_mu, example2BVP_def]
  dsimp only
  rw [Fin.sum_univ_two, Fin.sum_univ_three]
  rw [leftIdx_eq_of_val (j := 0) rfl, rightIdx_eq_of_val (j := 1) rfl,
    leftIdx_eq_of_val (j := 1) rfl, rightIdx_eq_of_val (j := 2) rfl]
  norm_num
  ring

/-- Spectral inequality $|\gamma| = 75 < M^{-1}$ for `example2BVP` and `example2P`. -/
lemma abs_gamma_lt_inv_kzConst_example2 :
    |(75 : ℝ)| < 1 / example2BVP.kzConst example2P := by
  rw [example2BVP_kzConst]
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hM_pos : 0 < (11 / 720 : ℝ) * Real.sqrt (2 / Real.exp 1) := by positivity
  have hprod : (75 : ℝ) * ((11 / 720 : ℝ) * Real.sqrt (2 / Real.exp 1)) < 1 := by
    have hsq_lt : ((75 : ℝ) * ((11 / 720 : ℝ) * Real.sqrt (2 / Real.exp 1))) ^ 2 < 1 ^ 2 := by
      rw [one_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hinv : 2 / Real.exp 1 < 2 / (2.7182818283 : ℝ) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) he
      have hnum : (75 : ℝ) ^ 2 * (11 / 720 : ℝ) ^ 2 * (2 / Real.exp 1) <
          (75 : ℝ) ^ 2 * (11 / 720 : ℝ) ^ 2 * (2 / (2.7182818283 : ℝ)) :=
        mul_lt_mul_of_pos_left hinv (by positivity)
      linarith [show (75 : ℝ) ^ 2 * (11 / 720 : ℝ) ^ 2 * (2 / (2.7182818283 : ℝ)) < 1 by
        norm_num]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_lt
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 75), lt_div_iff₀ hM_pos]
  exact hprod

/-- The sixth-order boundary value problem `example2BVP` with
$f(t, u) = \frac{10 t (1 + 150 u^3 + \sin u) e^{-t^2}}{1 + 2u^2}$, $m = 3$, $\alpha = (1, 2)$,
$\beta = (1/3, 2/5, 1/4)$, and $\eta = (1/2, 2/3, 4/5)$ admits at least one nontrivial
$C^6([0, 1])$ solution. -/
theorem exists_nontrivial_example2BVP_sol :
    ∃ u : ℝ → ℝ,
      IsBVP6Sol example2BVP
        (fun t y ↦ 10 * t * (1 + 150 * y ^ 3 + Real.sin y) * Real.exp (-(t ^ 2)) /
          (1 + 2 * y ^ 2)) u ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, u t ≠ 0 := by
  have hμ : example2BVP.mu ≠ 0 := by rw [example2BVP_mu]; norm_num
  have ht₀ : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1, example2P t₀ * example2G 0 ≠ 0 := by
    refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
    rw [example2P_def, example2G_def, Real.sin_zero]
    positivity
  obtain ⟨u, hu_sol, hu_ne⟩ := exists_nontrivial_bvp6Sol_of_krasnoselskiiZabreiko example2BVP hμ
    continuousOn_example2P continuous_example2G tendsto_example2G_div_cobounded ht₀
    abs_gamma_lt_inv_kzConst_example2.le
  refine ⟨u, ?_, hu_ne⟩
  exact (isBVP6Sol_congr example2BVP (fun t _ y ↦ example2Forcing_eq t y)
    (Set.eqOn_refl u _)).mp hu_sol

end Papers.arxiv_2311_02755
