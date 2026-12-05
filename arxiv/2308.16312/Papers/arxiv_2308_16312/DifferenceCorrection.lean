module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Aycock, "On Euler's Solution of
   the simple Difference Equation", arXiv:2308.16312 (v1), https://arxiv.org/abs/2308.16312,
   DOI: https://doi.org/10.56031/2693-9908.1058. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16312.PartialFractionResolvent

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Euler's Corrected Solution of the Simple Difference Equation

Formalization of the corrected Euler series (`eq: Simple Difference Correct Solution`) and its
rigorous convergence and difference-equation proof in Section 3 of Alexander Aycock, *"On Euler's
Solution of the simple Difference Equation"* (`arXiv:2308.16312v1`).

## Main declarations

- `Papers.«arxiv-2308.16312».correctedEulerTerm`: symmetric $k$-th oscillatory integral mode
  $e^{2\pi i k x}\int_0^x e^{-2\pi i k t} g(t)\,dt +
  e^{-2\pi i k x}\int_0^x e^{2\pi i k t} g(t)\,dt$.
- `Papers.«arxiv-2308.16312».correctedEulerPartialSum`: $N$-th symmetric partial sum including
  the correction term $-\frac{1}{2}g(x) + \int_0^x g(t)\,dt$.
- `Papers.«arxiv-2308.16312».correctedEulerSolution`: symmetric limit as $N \to \infty$ of
  `correctedEulerPartialSum`.
- `Papers.«arxiv-2308.16312».summable_correctedEulerTerm_of_zero`: $O(1/k^2)$ absolute summability
  for $C^2$ functions vanishing at $0$.
- `Papers.«arxiv-2308.16312».tendsto_correctedEulerPartialSum`: pointwise convergence of the
  symmetric partial sums for every $C^2$ function $g : \mathbb{R} \to \mathbb{C}$.
- `Papers.«arxiv-2308.16312».forwardDiff_correctedEulerSolution`: for every $C^2$ function
  $g : \mathbb{R} \to \mathbb{C}$ and $x \in \mathbb{R}$,
  $\Delta(\mathrm{correctedEulerSolution}\,g)(x) = g(x)$.

## Source correspondence

- `eq: Simple Difference Correct Solution` (`main.tex:184`, `227`): `correctedEulerTerm`,
  `correctedEulerPartialSum`, `correctedEulerSolution`, `tendsto_correctedEulerPartialSum`,
  `forwardDiff_correctedEulerSolution`.
-/

namespace Papers.arxiv_2308_16312

open scoped BigOperators Topology
open Complex Filter MeasureTheory Set intervalIntegral

public section

/-- Symmetric $k$-th oscillatory integral term in Euler's corrected formula
(`main.tex:184, 227`). -/
@[expose] noncomputable def correctedEulerTerm (g : ℝ → ℂ) (k : ℕ+) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
      (∫ t in (0 : ℝ)..x, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t) +
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
      (∫ t in (0 : ℝ)..x, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t)

lemma correctedEulerTerm_def (g : ℝ → ℂ) (k : ℕ+) (x : ℝ) :
    correctedEulerTerm g k x =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
          (∫ t in (0 : ℝ)..x, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t) +
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
          (∫ t in (0 : ℝ)..x, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t) :=
  rfl

/-- $N$-th symmetric partial sum of Euler's corrected difference formula. -/
@[expose] noncomputable def correctedEulerPartialSum (g : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  -(1 / 2 : ℂ) * g x + (∫ t in (0 : ℝ)..x, g t) +
    ∑ k ∈ Finset.Icc (1 : ℕ) N, if hk : 0 < k then correctedEulerTerm g ⟨k, hk⟩ x else 0

/-- Euler's corrected solution of the simple difference equation
(`eq: Simple Difference Correct Solution`, `main.tex:184, 227`):
$f(x) = -\frac{1}{2} g(x) + \int_0^x g(t)\,dt + \lim_{N \to \infty} \sum_{k=1}^N
(e^{2\pi i k x}\int_0^x e^{-2\pi i k t} g(t)\,dt +
 e^{-2\pi i k x}\int_0^x e^{2\pi i k t} g(t)\,dt)$. -/
@[expose] noncomputable def correctedEulerSolution (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  limUnder atTop (fun N : ℕ ↦ correctedEulerPartialSum g N x)

private lemma integral_cexp_ibp_once {φ : ℝ → ℂ} (hφ : Differentiable ℝ φ)
    (hφ' : Continuous (deriv φ)) (a b : ℝ) (m : ℤ) (hm : m ≠ 0) :
    ∫ t in a..b, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * φ t =
      (Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (b : ℂ)) * φ b -
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (a : ℂ)) * φ a) /
          (-2 * Real.pi * Complex.I * (m : ℂ)) -
        (1 / (-2 * Real.pi * Complex.I * (m : ℂ))) *
          ∫ t in a..b, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * deriv φ t := by
  set α : ℂ := -2 * Real.pi * Complex.I * (m : ℂ)
  have hα : α ≠ 0 := by
    dsimp [α]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
      (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (Int.cast_ne_zero.mpr hm)
  have hu : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (α * (s : ℂ)) / α) (Complex.exp (α * (t : ℂ))) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ α * (s : ℂ)) (α * 1) t :=
      ((hasDerivAt_id t).ofReal_comp).const_mul α
    rw [mul_one] at hlin
    have hd := ((Complex.hasDerivAt_exp (α * (t : ℂ))).comp t hlin).div_const α
    have hval : Complex.exp (α * (t : ℂ)) * α / α = Complex.exp (α * (t : ℂ)) :=
      mul_div_cancel_right₀ _ hα
    rwa [hval] at hd
  have hparts := integral_mul_deriv_eq_deriv_mul hu (fun t _ ↦ (hφ t).hasDerivAt)
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable a b)
    (hφ'.intervalIntegrable a b)
  rw [← intervalIntegral.integral_const_mul]
  have hcongr : (fun t : ℝ ↦ (1 / α) * (Complex.exp (α * (t : ℂ)) * deriv φ t)) =
      fun t : ℝ ↦ Complex.exp (α * (t : ℂ)) / α * deriv φ t := by
    ext t; ring
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at hparts
  rw [hcongr, sub_div, hparts]
  ring

private lemma integral_cexp_bound_of_contDiff1 {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (a b : ℝ)
    (m : ℤ) (hm : m ≠ 0) :
    ‖∫ t in a..b, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * φ t‖ ≤
      (‖φ b‖ + ‖φ a‖ + |b - a| * sSup ((fun t ↦ ‖deriv φ t‖) '' uIcc a b)) /
        (2 * Real.pi * |(m : ℝ)|) := by
  have hd1 : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have ⟨_, hφ1⟩ := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 0)).mp hφ
  have hc1 : Continuous (deriv φ) := hφ1.2.continuous
  rw [integral_cexp_ibp_once hd1 hc1 a b m hm]
  set α : ℂ := -2 * Real.pi * Complex.I * (m : ℂ)
  have hden : ‖-2 * (Real.pi : ℂ) * Complex.I‖ * ‖(m : ℂ)‖ = 2 * Real.pi * |(m : ℝ)| := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_intCast, mul_one]
  have hpos : 0 < 2 * Real.pi * |(m : ℝ)| :=
    mul_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr (Int.cast_ne_zero.mpr hm))
  have hexp_norm : ∀ t : ℝ, ‖Complex.exp (α * (t : ℂ))‖ = 1 := by
    intro t
    have harg : α * (t : ℂ) = ((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * I := by
      dsimp [α]; push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hbd2 : ‖∫ t in a..b, Complex.exp (α * (t : ℂ)) * deriv φ t‖ ≤
      |b - a| * sSup ((fun t ↦ ‖deriv φ t‖) '' uIcc a b) := by
    have hbdd : BddAbove ((fun t ↦ ‖deriv φ t‖) '' uIcc a b) :=
      ((isCompact_uIcc (a := a) (b := b)).image hc1.norm).bddAbove
    have hpt : ∀ t ∈ uIoc a b,
        ‖Complex.exp (α * (t : ℂ)) * deriv φ t‖ ≤
          sSup ((fun t ↦ ‖deriv φ t‖) '' uIcc a b) := by
      intro t ht
      rw [norm_mul, hexp_norm t, one_mul]
      exact le_csSup hbdd ⟨t, uIoc_subset_uIcc ht, rfl⟩
    calc ‖∫ t in a..b, Complex.exp (α * (t : ℂ)) * deriv φ t‖
        ≤ sSup ((fun t ↦ ‖deriv φ t‖) '' uIcc a b) * |b - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = |b - a| * sSup ((fun t ↦ ‖deriv φ t‖) '' uIcc a b) := mul_comm _ _
  calc ‖(Complex.exp (α * (b : ℂ)) * φ b - Complex.exp (α * (a : ℂ)) * φ a) / α -
        (1 / α) * ∫ t in a..b, Complex.exp (α * (t : ℂ)) * deriv φ t‖
      ≤ ‖(Complex.exp (α * (b : ℂ)) * φ b - Complex.exp (α * (a : ℂ)) * φ a) / α‖ +
        ‖(1 / α) * ∫ t in a..b, Complex.exp (α * (t : ℂ)) * deriv φ t‖ := norm_sub_le _ _
    _ ≤ (‖φ b‖ + ‖φ a‖) / (2 * Real.pi * |(m : ℝ)|) +
        (1 / (2 * Real.pi * |(m : ℝ)|)) *
          (|b - a| * sSup ((fun t ↦ ‖deriv φ t‖) '' uIcc a b)) := by
        have hα_norm : ‖α‖ = 2 * Real.pi * |(m : ℝ)| := by
          dsimp [α]; rw [norm_mul, hden]
        simp only [norm_div, norm_mul, norm_one, hα_norm]
        refine add_le_add (div_le_div_of_nonneg_right ?_ hpos.le)
          (mul_le_mul_of_nonneg_left hbd2 (one_div_nonneg.mpr hpos.le))
        calc ‖Complex.exp (α * (b : ℂ)) * φ b - Complex.exp (α * (a : ℂ)) * φ a‖
            ≤ ‖Complex.exp (α * (b : ℂ)) * φ b‖ +
              ‖Complex.exp (α * (a : ℂ)) * φ a‖ := norm_sub_le _ _
          _ = ‖φ b‖ + ‖φ a‖ := by simp [hexp_norm]
    _ = (‖φ b‖ + ‖φ a‖ + |b - a| * sSup ((fun t ↦ ‖deriv φ t‖) '' uIcc a b)) /
          (2 * Real.pi * |(m : ℝ)|) := by ring

private lemma integral_cexp_bound_of_contDiff2 {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (a b : ℝ)
    (m : ℤ) (hm : m ≠ 0) :
    ‖∫ t in a..b, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * φ t‖ ≤
      (‖φ b‖ + ‖φ a‖ + (‖deriv φ b‖ + ‖deriv φ a‖ +
        |b - a| * sSup ((fun t ↦ ‖deriv (deriv φ) t‖) '' uIcc a b)) /
          (2 * Real.pi * |(m : ℝ)|)) / (2 * Real.pi * |(m : ℝ)|) := by
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by decide)
  have ⟨_, hφ1⟩ := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1)).mp hφ
  have hc1 : Continuous (deriv φ) := hφ1.2.continuous
  rw [integral_cexp_ibp_once hd1 hc1 a b m hm]
  set α : ℂ := -2 * Real.pi * Complex.I * (m : ℂ)
  have hden : ‖-2 * (Real.pi : ℂ) * Complex.I‖ * ‖(m : ℂ)‖ = 2 * Real.pi * |(m : ℝ)| := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_intCast, mul_one]
  have hpos : 0 < 2 * Real.pi * |(m : ℝ)| :=
    mul_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr (Int.cast_ne_zero.mpr hm))
  have hexp_norm : ∀ t : ℝ, ‖Complex.exp (α * (t : ℂ))‖ = 1 := by
    intro t
    have harg : α * (t : ℂ) = ((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * I := by
      dsimp [α]; push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hbd2 := integral_cexp_bound_of_contDiff1 hφ1.2 a b m hm
  calc ‖(Complex.exp (α * (b : ℂ)) * φ b - Complex.exp (α * (a : ℂ)) * φ a) / α -
        (1 / α) * ∫ t in a..b, Complex.exp (α * (t : ℂ)) * deriv φ t‖
      ≤ ‖(Complex.exp (α * (b : ℂ)) * φ b - Complex.exp (α * (a : ℂ)) * φ a) / α‖ +
        ‖(1 / α) * ∫ t in a..b, Complex.exp (α * (t : ℂ)) * deriv φ t‖ := norm_sub_le _ _
    _ ≤ (‖φ b‖ + ‖φ a‖) / (2 * Real.pi * |(m : ℝ)|) +
        (1 / (2 * Real.pi * |(m : ℝ)|)) *
          ((‖deriv φ b‖ + ‖deriv φ a‖ +
            |b - a| * sSup ((fun t ↦ ‖deriv (deriv φ) t‖) '' uIcc a b)) /
              (2 * Real.pi * |(m : ℝ)|)) := by
        have hα_norm : ‖α‖ = 2 * Real.pi * |(m : ℝ)| := by
          dsimp [α]; rw [norm_mul, hden]
        simp only [norm_div, norm_mul, norm_one, hα_norm]
        refine add_le_add (div_le_div_of_nonneg_right ?_ hpos.le)
          (mul_le_mul_of_nonneg_left hbd2 (one_div_nonneg.mpr hpos.le))
        calc ‖Complex.exp (α * (b : ℂ)) * φ b - Complex.exp (α * (a : ℂ)) * φ a‖
            ≤ ‖Complex.exp (α * (b : ℂ)) * φ b‖ +
              ‖Complex.exp (α * (a : ℂ)) * φ a‖ := norm_sub_le _ _
          _ = ‖φ b‖ + ‖φ a‖ := by simp [hexp_norm]
    _ = (‖φ b‖ + ‖φ a‖ + (‖deriv φ b‖ + ‖deriv φ a‖ +
          |b - a| * sSup ((fun t ↦ ‖deriv (deriv φ) t‖) '' uIcc a b)) /
            (2 * Real.pi * |(m : ℝ)|)) / (2 * Real.pi * |(m : ℝ)|) := by ring

/-- When $g$ is $C^2$ and $g(0) = 0$, the symmetric terms `correctedEulerTerm g k x` decay as
$O(1/k^2)$ and are absolutely summable (`Summable`). -/
theorem summable_correctedEulerTerm_of_zero {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (hg0 : g 0 = 0)
    (x : ℝ) :
    Summable (fun k : ℕ+ ↦ correctedEulerTerm g k x) := by
  have hd1 : Differentiable ℝ g := hg.differentiable (by decide)
  have ⟨_, hdg⟩ := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1)).mp hg
  have hc1 : Continuous (deriv g) := hdg.2.continuous
  let C : ℝ := ‖deriv g x‖ + ‖deriv g 0‖ +
    |x - 0| * sSup ((fun t ↦ ‖deriv (deriv g) t‖) '' uIcc 0 x)
  have hC : 0 ≤ C := by
    have hnn : 0 ≤ sSup ((fun t ↦ ‖deriv (deriv g) t‖) '' uIcc 0 x) :=
      Real.sSup_nonneg fun _ ⟨t, _, ht⟩ ↦ ht ▸ norm_nonneg _
    dsimp [C]; positivity
  have hdom : Summable (fun k : ℕ+ ↦ 2 * C / ((2 * Real.pi) ^ 2 * (k : ℝ) ^ 2)) := by
    have h0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
    have hp : Summable (fun k : ℕ+ ↦ (1 : ℝ) / ((k : ℕ) : ℝ) ^ 2) :=
      h0.comp_injective PNat.coe_injective
    convert hp.mul_left (2 * C / (2 * Real.pi) ^ 2) using 1
    ext k
    ring
  refine Summable.of_norm_bounded hdom fun k ↦ ?_
  have hk_pos : (k : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr k.ne_zero
  have hk_neg : (-(k : ℤ)) ≠ 0 := neg_ne_zero.mpr hk_pos
  have h1 := integral_cexp_ibp_once hd1 hc1 0 x (k : ℤ) hk_pos
  have h2 := integral_cexp_ibp_once hd1 hc1 0 x (-(k : ℤ)) hk_neg
  have h1' : ∫ t in (0 : ℝ)..x, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t =
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) * g x /
          (-(2 * Real.pi * Complex.I * (k : ℂ))) -
        1 / (-(2 * Real.pi * Complex.I * (k : ℂ))) *
          ∫ t in (0 : ℝ)..x,
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t := by
    convert h1 using 2 <;> simp [hg0]
  have h2' : ∫ t in (0 : ℝ)..x, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) * g x /
          (2 * Real.pi * Complex.I * (k : ℂ)) -
        1 / (2 * Real.pi * Complex.I * (k : ℂ)) *
          ∫ t in (0 : ℝ)..x,
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t := by
    convert h2 using 2 <;> simp [hg0]
  have hterm : correctedEulerTerm g k x =
      (1 / (2 * Real.pi * Complex.I * (k : ℂ))) *
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
            (∫ t in (0 : ℝ)..x,
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t) -
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
            (∫ t in (0 : ℝ)..x,
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t)) := by
    dsimp [correctedEulerTerm]
    rw [h1', h2']
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hexp2 : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) * g x /
              (-(2 * Real.pi * Complex.I * (k : ℂ))) -
            1 / (-(2 * Real.pi * Complex.I * (k : ℂ))) *
              ∫ t in (0 : ℝ)..x,
                Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t) +
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) * g x /
              (2 * Real.pi * Complex.I * (k : ℂ)) -
            1 / (2 * Real.pi * Complex.I * (k : ℂ)) *
              ∫ t in (0 : ℝ)..x,
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t)
        = (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) *
            (g x / (-(2 * Real.pi * Complex.I * (k : ℂ)))) +
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) *
            (g x / (2 * Real.pi * Complex.I * (k : ℂ))) +
          (1 / (2 * Real.pi * Complex.I * (k : ℂ))) *
            (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
                (∫ t in (0 : ℝ)..x,
                  Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t) -
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
                (∫ t in (0 : ℝ)..x,
                  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t)) := by
          ring
      _ = (1 / (2 * Real.pi * Complex.I * (k : ℂ))) *
            (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
                (∫ t in (0 : ℝ)..x,
                  Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t) -
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
                (∫ t in (0 : ℝ)..x,
                  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t)) := by
          rw [hexp1, hexp2]; ring
  rw [hterm, norm_mul, norm_div, norm_one]
  have hden1 : ‖2 * Real.pi * Complex.I * (k : ℂ)‖ = 2 * Real.pi * (k : ℝ) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_natCast, mul_one]
  have hb_pos : ‖∫ t in (0 : ℝ)..x,
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t‖ ≤
      C / (2 * Real.pi * (k : ℝ)) := by
    have hb := integral_cexp_bound_of_contDiff1 hdg.2 0 x (k : ℤ) hk_pos
    simpa [Int.cast_natCast, Nat.abs_cast, C] using hb
  have hb_neg : ‖∫ t in (0 : ℝ)..x,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t‖ ≤
      C / (2 * Real.pi * (k : ℝ)) := by
    have hb := integral_cexp_bound_of_contDiff1 hdg.2 0 x (-(k : ℤ)) hk_neg
    convert hb using 2 <;> simp [Int.cast_natCast, abs_neg, Nat.abs_cast]
  have hexp_n1 : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
    have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) =
        ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hexp_n2 : ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
    have harg : -2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) =
        ((-2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hdiff_bd : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        (∫ t in (0 : ℝ)..x,
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t) -
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        (∫ t in (0 : ℝ)..x,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t)‖ ≤
      2 * (C / (2 * Real.pi * (k : ℝ))) := by
    have hsub_le := norm_sub_le
      (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        (∫ t in (0 : ℝ)..x,
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t))
      (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        (∫ t in (0 : ℝ)..x,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * deriv g t))
    rw [norm_mul, norm_mul, hexp_n1, hexp_n2, one_mul, one_mul] at hsub_le
    linarith
  rw [hden1]
  have hpos1 : 0 < 2 * Real.pi * (k : ℝ) := by positivity
  calc 1 / (2 * Real.pi * (k : ℝ)) * _
      ≤ 1 / (2 * Real.pi * (k : ℝ)) * (2 * (C / (2 * Real.pi * (k : ℝ)))) :=
        mul_le_mul_of_nonneg_left hdiff_bd (one_div_nonneg.mpr hpos1.le)
    _ = 2 * C / ((2 * Real.pi) ^ 2 * (k : ℝ) ^ 2) := by ring

/-- When `correctedEulerTerm g · x` is summable (e.g. for $C^2$ functions with $g(0) = 0$),
`correctedEulerSolution g x` coincides with the unconditional series sum. -/
theorem correctedEulerSolution_eq_tsum_of_summable {g : ℝ → ℂ} {x : ℝ}
    (hsum : Summable (fun k : ℕ+ ↦ correctedEulerTerm g k x)) :
    correctedEulerSolution g x =
      -(1 / 2 : ℂ) * g x + (∫ t in (0 : ℝ)..x, g t) + ∑' k : ℕ+, correctedEulerTerm g k x := by
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (1 : ℕ) N,
      if hk : 0 < k then correctedEulerTerm g ⟨k, hk⟩ x else 0)
      atTop (𝓝 (∑' k : ℕ+, correctedEulerTerm g k x)) := by
    have hsum_nat : HasSum (fun n : ℕ ↦ correctedEulerTerm g ⟨n + 1, Nat.succ_pos n⟩ x)
        (∑' k : ℕ+, correctedEulerTerm g k x) :=
      (Equiv.hasSum_iff Equiv.pnatEquivNat.symm).mpr hsum.hasSum
    have h0 := hsum_nat.tendsto_sum_nat
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hbij : ∑ k ∈ Finset.range N, correctedEulerTerm g ⟨k + 1, Nat.succ_pos k⟩ x =
        ∑ k ∈ Finset.Icc (1 : ℕ) N,
          if hk : 0 < k then correctedEulerTerm g ⟨k, hk⟩ x else 0 := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]; omega
      · intro a _ b _ hab; omega
      · intro b hb
        rw [Finset.mem_Icc] at hb
        exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        simp
    exact hbij
  have hfull : Tendsto (fun N : ℕ ↦ correctedEulerPartialSum g N x) atTop
      (𝓝 (-(1 / 2 : ℂ) * g x + (∫ t in (0 : ℝ)..x, g t) +
        ∑' k : ℕ+, correctedEulerTerm g k x)) :=
    tendsto_const_nhds.add htend
  exact hfull.limUnder_eq

private lemma tendsto_sum_pow_div_nat {w : ℂ} (hw_norm : ‖w‖ = 1) (hw_ne : w ≠ 1) :
    ∃ L : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (1 : ℕ) N, w ^ k / (k : ℂ)) atTop (𝓝 L) := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne.symm
  have hdom : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) := by
    have h0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) h0
    by_cases hk : k = 0
    · simp [hk]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk)
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have hsum_term : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℂ) else
      w ^ (k + 1) / ((k : ℂ) * ((k : ℂ) + 1))) := by
    refine Summable.of_norm_bounded hdom fun k ↦ ?_
    split_ifs with hk
    · simp only [norm_zero]; positivity
    · rw [norm_div, norm_pow, hw_norm, one_pow, norm_mul, Complex.norm_natCast]
      have hcast : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
        have hc : (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hcast]
  let S_inf : ℂ := ∑' k : ℕ, if k = 0 then (0 : ℂ) else w ^ (k + 1) / ((k : ℂ) * ((k : ℂ) + 1))
  refine ⟨(w - S_inf) / (1 - w), ?_⟩
  have habel : ∀ N : ℕ, 1 ≤ N →
      (1 - w) * ∑ k ∈ Finset.Icc (1 : ℕ) N, w ^ k / (k : ℂ) =
        w - w ^ (N + 1) / (N : ℂ) -
          ∑ k ∈ Finset.Icc (1 : ℕ) (N - 1), w ^ (k + 1) / ((k : ℂ) * ((k : ℂ) + 1)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp
      ring
    | succ m hm ih =>
      have hIcc1 : Finset.Icc (1 : ℕ) (m + 1) = insert (m + 1) (Finset.Icc (1 : ℕ) m) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : m + 1 ∉ Finset.Icc (1 : ℕ) m := by simp
      have hIcc2 : Finset.Icc (1 : ℕ) m = insert m (Finset.Icc (1 : ℕ) (m - 1)) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : m ∉ Finset.Icc (1 : ℕ) (m - 1) := by simp; omega
      rw [hIcc1, Finset.sum_insert hnot1, mul_add, ih, Nat.add_sub_cancel, hIcc2,
        Finset.sum_insert hnot2]
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hm0, hm1]
      ring
  have hlim_rem : Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.Icc (1 : ℕ) (N - 1), w ^ (k + 1) / ((k : ℂ) * ((k : ℂ) + 1)))
      atTop (𝓝 S_inf) := by
    have hlim_range : Tendsto (fun M : ℕ ↦
        ∑ k ∈ Finset.range M, if k = 0 then (0 : ℂ) else w ^ (k + 1) / ((k : ℂ) * ((k : ℂ) + 1)))
        atTop (𝓝 S_inf) := hsum_term.hasSum.tendsto_sum_nat
    refine hlim_range.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hrange : Finset.range N = insert 0 (Finset.Icc (1 : ℕ) (N - 1)) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot0 : (0 : ℕ) ∉ Finset.Icc (1 : ℕ) (N - 1) := by simp
    have h0term : (if (0 : ℕ) = 0 then (0 : ℂ) else
        w ^ ((0 : ℕ) + 1) / (((0 : ℕ) : ℂ) * (((0 : ℕ) : ℂ) + 1))) = 0 := by simp
    rw [hrange, Finset.sum_insert hnot0, h0term, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    simp [show k ≠ 0 by omega]
  have hlim_tail : Tendsto (fun N : ℕ ↦ w ^ (N + 1) / (N : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun N : ℕ ↦ ‖w ^ (N + 1) / (N : ℂ)‖) = fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) := by
      ext N
      rw [norm_div, norm_pow, hw_norm, one_pow, Complex.norm_natCast]
    rw [hnorm_eq]
    exact tendsto_one_div_atTop_nhds_zero_nat
  have hlim_prod : Tendsto (fun N : ℕ ↦
      (1 - w) * ∑ k ∈ Finset.Icc (1 : ℕ) N, w ^ k / (k : ℂ))
      atTop (𝓝 (w - S_inf)) := by
    have hsub := (tendsto_const_nhds (x := w).sub hlim_tail).sub hlim_rem
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (habel N hN).symm
  have hdiv := hlim_prod.const_mul ((1 - w)⁻¹)
  convert hdiv using 1
  · ext N
    rw [inv_mul_cancel_left₀ h1w]
  · rw [div_eq_inv_mul]

/-- Convergence of the symmetric partial sums `correctedEulerPartialSum g N x` for every $C^2$
function $g : \mathbb{R} \to \mathbb{C}$ (`eq: Simple Difference Correct Solution`). -/
theorem tendsto_correctedEulerPartialSum {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ correctedEulerPartialSum g N x) atTop
      (𝓝 (correctedEulerSolution g x)) := by
  let g₀ : ℝ → ℂ := fun t ↦ g t - g 0
  have hg₀ : ContDiff ℝ 2 g₀ := hg.sub contDiff_const
  have hg₀_zero : g₀ 0 = 0 := sub_self (g 0)
  have hsum₀ := summable_correctedEulerTerm_of_zero hg₀ hg₀_zero x
  have htend₀ : Tendsto (fun N : ℕ ↦ correctedEulerPartialSum g₀ N x) atTop
      (𝓝 (correctedEulerSolution g₀ x)) := by
    rw [correctedEulerSolution_eq_tsum_of_summable hsum₀]
    have hsum_nat : HasSum (fun n : ℕ ↦ correctedEulerTerm g₀ ⟨n + 1, Nat.succ_pos n⟩ x)
        (∑' k : ℕ+, correctedEulerTerm g₀ k x) :=
      (Equiv.hasSum_iff Equiv.pnatEquivNat.symm).mpr hsum₀.hasSum
    have h0 := hsum_nat.tendsto_sum_nat
    refine tendsto_const_nhds.add (h0.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro a _ b _ hab; omega
    · intro b hb
      rw [Finset.mem_Icc] at hb
      exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; simp
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
  have hw_norm : ‖w‖ = 1 := by
    have harg : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by
      push_cast; ring
    dsimp [w]; rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hwinv_norm : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw_norm, inv_one]
  have hconst_term : ∀ k : ℕ+, correctedEulerTerm (fun _ ↦ (1 : ℂ)) k x =
      (w ^ (k : ℕ) - (w⁻¹) ^ (k : ℕ)) / (2 * Real.pi * Complex.I * (k : ℂ)) := by
    intro k
    dsimp [correctedEulerTerm]
    have h2pi : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
        I_ne_zero) (Nat.cast_ne_zero.mpr k.ne_zero)
    have h1 : ∫ t in (0 : ℝ)..x,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * (1 : ℂ) =
        (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) - 1) /
          (-(2 * Real.pi * Complex.I * (k : ℂ))) := by
      simp only [mul_one]
      have hd : ∀ t ∈ uIcc (0 : ℝ) x,
          HasDerivAt (fun s : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ)) /
              (-(2 * Real.pi * Complex.I * (k : ℂ))))
            (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) t := by
        intro t _
        have hlin : HasDerivAt (fun s : ℝ ↦ -2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))
            (-2 * Real.pi * Complex.I * (k : ℂ) * 1) t :=
          ((hasDerivAt_id t).ofReal_comp).const_mul _
        rw [mul_one] at hlin
        have hder := ((Complex.hasDerivAt_exp _).comp t hlin).div_const
          (-(2 * Real.pi * Complex.I * (k : ℂ)))
        have hval : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) *
            (-2 * Real.pi * Complex.I * (k : ℂ)) / (-(2 * Real.pi * Complex.I * (k : ℂ))) =
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
          field_simp [h2pi]
        rwa [hval] at hder
      rw [integral_eq_sub_of_hasDerivAt hd
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 x)]
      simp only [ofReal_zero, mul_zero, Complex.exp_zero, sub_div]
    have h2 : ∫ t in (0 : ℝ)..x,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * (1 : ℂ) =
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) - 1) /
          (2 * Real.pi * Complex.I * (k : ℂ)) := by
      simp only [mul_one]
      have hd : ∀ t ∈ uIcc (0 : ℝ) x,
          HasDerivAt (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ)) /
              (2 * Real.pi * Complex.I * (k : ℂ)))
            (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) t := by
        intro t _
        have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))
            (2 * Real.pi * Complex.I * (k : ℂ) * 1) t :=
          ((hasDerivAt_id t).ofReal_comp).const_mul _
        rw [mul_one] at hlin
        have hder := ((Complex.hasDerivAt_exp _).comp t hlin).div_const
          (2 * Real.pi * Complex.I * (k : ℂ))
        have hval : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) *
            (2 * Real.pi * Complex.I * (k : ℂ)) / (2 * Real.pi * Complex.I * (k : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
          field_simp [h2pi]
        rwa [hval] at hder
      rw [integral_eq_sub_of_hasDerivAt hd
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 x)]
      simp only [ofReal_zero, mul_zero, Complex.exp_zero, sub_div]
    rw [h1, h2]
    have hwk : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) = w ^ (k : ℕ) := by
      dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
    have hwinvk : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) =
        (w⁻¹) ^ (k : ℕ) := by
      dsimp [w]; rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; ring
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hexp2 : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
          ((Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) - 1) /
            (-(2 * Real.pi * Complex.I * (k : ℂ)))) +
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
          ((Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) - 1) /
            (2 * Real.pi * Complex.I * (k : ℂ)))
        = (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) -
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) /
              (2 * Real.pi * Complex.I * (k : ℂ)) := by
          field_simp [h2pi]
          linear_combination -hexp1 + hexp2
      _ = (w ^ (k : ℕ) - (w⁻¹) ^ (k : ℕ)) / (2 * Real.pi * Complex.I * (k : ℂ)) := by
          rw [hwk, hwinvk]
  have hconst_conv : ∃ L₁ : ℂ, Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.Icc (1 : ℕ) N,
        if hk : 0 < k then correctedEulerTerm (fun _ ↦ (1 : ℂ)) ⟨k, hk⟩ x else 0)
      atTop (𝓝 L₁) := by
    by_cases hw : w = 1
    · refine ⟨0, ?_⟩
      have hzero : (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (1 : ℕ) N,
          if hk : 0 < k then correctedEulerTerm (fun _ ↦ (1 : ℂ)) ⟨k, hk⟩ x else 0) =
          fun _ ↦ 0 := by
        ext N
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hk
        · rw [hconst_term ⟨k, hk⟩, hw, inv_one, one_pow, sub_self, zero_div]
        · rfl
      rw [hzero]
      exact tendsto_const_nhds
    · have hwinv_ne : w⁻¹ ≠ 1 := fun h ↦ hw (inv_eq_one.mp h)
      obtain ⟨L_pos, hL_pos⟩ := tendsto_sum_pow_div_nat hw_norm hw
      obtain ⟨L_neg, hL_neg⟩ := tendsto_sum_pow_div_nat hwinv_norm hwinv_ne
      refine ⟨(L_pos - L_neg) / (2 * Real.pi * Complex.I), ?_⟩
      have hcomb := (hL_pos.sub hL_neg).div_const (2 * Real.pi * Complex.I)
      convert hcomb using 1
      ext N
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk0 : 0 < k := by omega
      split_ifs
      rw [hconst_term ⟨k, hk0⟩]
      simp only [PNat.mk_coe]
      ring
  obtain ⟨L₁, hL₁⟩ := hconst_conv
  have hdecomp : ∀ N : ℕ, correctedEulerPartialSum g N x =
      correctedEulerPartialSum g₀ N x +
        g 0 * (-(1 / 2 : ℂ) + (∫ t in (0 : ℝ)..x, (1 : ℂ)) +
          ∑ k ∈ Finset.Icc (1 : ℕ) N,
            if hk : 0 < k then correctedEulerTerm (fun _ ↦ (1 : ℂ)) ⟨k, hk⟩ x else 0) := by
    intro N
    dsimp [correctedEulerPartialSum, g₀]
    have hint_g : ∫ t in (0 : ℝ)..x, g t =
        (∫ t in (0 : ℝ)..x, (g t - g 0)) + g 0 * ∫ t in (0 : ℝ)..x, (1 : ℂ) := by
      have hg_int : IntervalIntegrable g volume 0 x := hg.continuous.intervalIntegrable 0 x
      have hc_int : IntervalIntegrable (fun _ : ℝ ↦ g 0) volume 0 x :=
        continuous_const.intervalIntegrable 0 x
      rw [intervalIntegral.integral_sub hg_int hc_int]
      simp [intervalIntegral.integral_const, mul_comm]
    rw [hint_g]
    have hsum_split : ∑ k ∈ Finset.Icc (1 : ℕ) N,
        (if hk : 0 < k then correctedEulerTerm g ⟨k, hk⟩ x else 0) =
        (∑ k ∈ Finset.Icc (1 : ℕ) N,
          if hk : 0 < k then correctedEulerTerm (fun t ↦ g t - g 0) ⟨k, hk⟩ x else 0) +
        g 0 * ∑ k ∈ Finset.Icc (1 : ℕ) N,
          if hk : 0 < k then correctedEulerTerm (fun _ ↦ (1 : ℂ)) ⟨k, hk⟩ x else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · dsimp [correctedEulerTerm]
        have hg_int1 : IntervalIntegrable
            (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t)
            volume 0 x :=
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            hg.continuous).intervalIntegrable 0 x
        have hc_int1 : IntervalIntegrable
            (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g 0)
            volume 0 x :=
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            continuous_const).intervalIntegrable 0 x
        have hg_int2 : IntervalIntegrable
            (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t)
            volume 0 x :=
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            hg.continuous).intervalIntegrable 0 x
        have hc_int2 : IntervalIntegrable
            (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g 0)
            volume 0 x :=
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            continuous_const).intervalIntegrable 0 x
        have hs1 : (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) *
            (g t - g 0)) =
            fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t -
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g 0 := by
          ext t; simp [mul_sub]
        have hs2 : (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) *
            (g t - g 0)) =
            fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t -
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g 0 := by
          ext t; simp [mul_sub]
        have hm1 : (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g 0) =
            fun t : ℝ ↦ g 0 * (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * 1) := by
          ext t; ring
        have hm2 : (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g 0) =
            fun t : ℝ ↦ g 0 * (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * 1) := by
          ext t; ring
        symm
        simp only [hs1, hs2, intervalIntegral.integral_sub hg_int1 hc_int1,
          intervalIntegral.integral_sub hg_int2 hc_int2, hm1, hm2,
          intervalIntegral.integral_const_mul]
        ring
      · simp
    rw [hsum_split]
    ring
  have hconv_all : Tendsto (fun N : ℕ ↦ correctedEulerPartialSum g N x) atTop
      (𝓝 (correctedEulerSolution g₀ x +
        g 0 * (-(1 / 2 : ℂ) + (∫ t in (0 : ℝ)..x, (1 : ℂ)) + L₁))) := by
    have hconst : Tendsto (fun _ : ℕ ↦ -(1 / 2 : ℂ) + (∫ t in (0 : ℝ)..x, (1 : ℂ))) atTop
        (𝓝 (-(1 / 2 : ℂ) + (∫ t in (0 : ℝ)..x, (1 : ℂ)))) := tendsto_const_nhds
    have ht := htend₀.add ((hconst.add hL₁).const_mul (g 0))
    convert ht using 1
    ext N
    exact hdecomp N
  rw [correctedEulerSolution, hconv_all.limUnder_eq]
  exact hconv_all

private lemma forwardDiff_correctedEulerTerm {g : ℝ → ℂ} (hg : Continuous g) (k : ℕ+) (x : ℝ) :
    forwardDiff (correctedEulerTerm g k) x =
      ∫ u in (0 : ℝ)..1,
        (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) +
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) * g (x + u) := by
  rw [forwardDiff_def, correctedEulerTerm_def, correctedEulerTerm_def]
  have hp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
    have hsplit : 2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) +
          ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (k : ℤ), mul_one]
  have hm : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
    have hsplit : -2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ) =
        -2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) +
          -(((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      simp only [Int.cast_natCast, ofReal_add, ofReal_one]
      ring
    have hexp_one : Complex.exp (-(((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I))) = 1 := by
      rw [Complex.exp_neg, Complex.exp_int_mul_two_pi_mul_I (k : ℤ), inv_one]
    rw [hsplit, Complex.exp_add, hexp_one, mul_one]
  rw [hp, hm]
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t)
      volume 0 x :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      hg).intervalIntegrable 0 x
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t)
      volume x (x + 1) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      hg).intervalIntegrable x (x + 1)
  have hj1 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t)
      volume 0 x :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      hg).intervalIntegrable 0 x
  have hj2 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t)
      volume x (x + 1) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      hg).intervalIntegrable x (x + 1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    ← intervalIntegral.integral_add_adjacent_intervals hj1 hj2]
  have hshift1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
      (∫ t in x..x + 1, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t) =
      ∫ u in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * g (x + u) := by
    have hbnd : ∫ t in x..x + 1, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t =
        ∫ u in (0 : ℝ)..1,
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((x + u : ℝ) : ℂ)) * g (x + u) := by
      simpa using (intervalIntegral.integral_comp_add_left
        (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t)
        x (a := 0) (b := 1)).symm
    rw [hbnd, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hshift2 : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
      (∫ t in x..x + 1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t) =
      ∫ u in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * g (x + u) := by
    have hbnd : ∫ t in x..x + 1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t =
        ∫ u in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((x + u : ℝ) : ℂ)) * g (x + u) := by
      simpa using (intervalIntegral.integral_comp_add_left
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t)
        x (a := 0) (b := 1)).symm
    rw [hbnd, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hdiff_eq : (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        ((∫ t in (0 : ℝ)..x, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t) +
          (∫ t in x..x + 1, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t)) +
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        ((∫ t in (0 : ℝ)..x, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t) +
          (∫ t in x..x + 1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t))) -
      (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        (∫ t in (0 : ℝ)..x, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t) +
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        (∫ t in (0 : ℝ)..x, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        (∫ t in x..x + 1, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t) +
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        (∫ t in x..x + 1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * g t) := by
    ring
  rw [hdiff_eq, hshift1, hshift2]
  have ha1 : IntervalIntegrable
      (fun u : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * g (x + u))
      volume 0 1 :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (hg.comp (continuous_const.add continuous_id))).intervalIntegrable 0 1
  have ha2 : IntervalIntegrable
      (fun u : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * g (x + u))
      volume 0 1 :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (hg.comp (continuous_const.add continuous_id))).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add ha1 ha2]
  refine intervalIntegral.integral_congr fun u _ ↦ by ring

/-- Main theorem of Section 3 (`eq: Simple Difference Correct Solution`, `main.tex:184, 227`):
for every $C^2$ function $g : \mathbb{R} \to \mathbb{C}$ and every $x \in \mathbb{R}$, the symmetric
partial sums of Euler's corrected formula converge to `correctedEulerSolution g x`, and
$f(x + 1) - f(x) = g(x)$. -/
theorem forwardDiff_correctedEulerSolution {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ correctedEulerPartialSum g N x) atTop
        (𝓝 (correctedEulerSolution g x)) ∧
      forwardDiff (correctedEulerSolution g) x = g x := by
  refine ⟨tendsto_correctedEulerPartialSum hg x, ?_⟩
  have hlim_diff : Tendsto (fun N : ℕ ↦ forwardDiff (correctedEulerPartialSum g N) x) atTop
      (𝓝 (forwardDiff (correctedEulerSolution g) x)) :=
    (tendsto_correctedEulerPartialSum hg (x + 1)).sub (tendsto_correctedEulerPartialSum hg x)
  let φ : ℝ → ℂ := fun u ↦ g (x + u) - g x - (g (x + 1) - g x) * (u : ℂ)
  have hφ_cd : ContDiff ℝ 2 φ := by
    have hshift : ContDiff ℝ 2 (fun u : ℝ ↦ g (x + u)) :=
      hg.comp (contDiff_const.add contDiff_id)
    have hlin : ContDiff ℝ 2 (fun u : ℝ ↦ (g (x + 1) - g x) * (u : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    exact (hshift.sub contDiff_const).sub hlin
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hφ_eq_endpoints : φ 0 = φ 1 := by rw [hφ0, hφ1]
  let Φ : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco 1 0 φ, AddCircle.liftIco_zero_continuous hφ_eq_endpoints
      hφ_cd.continuous.continuousOn⟩
  have hcoeff_eq : ∀ m : ℤ, fourierCoeff Φ m =
      ∫ u in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) * φ u := by
    intro m
    have h1 : fourierCoeff Φ m = fourierCoeffOn zero_lt_one φ m := by
      simpa [Φ, zero_add] using fourierCoeff_liftIco_eq (T := (1 : ℝ)) (a := (0 : ℝ)) φ m
    rw [h1, fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul, smul_eq_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [fourier_coe_apply]
    simp only [sub_zero, ofReal_one, div_one, Int.cast_neg]
    congr 2
    ring
  have hsum_Φ : Summable (fourierCoeff Φ) := by
    let C : ℝ := ‖deriv φ 1‖ + ‖deriv φ 0‖ +
      |1 - 0| * sSup ((fun t ↦ ‖deriv (deriv φ) t‖) '' uIcc 0 1)
    have hC : 0 ≤ C := by
      have hnn : 0 ≤ sSup ((fun t ↦ ‖deriv (deriv φ) t‖) '' uIcc 0 1) :=
        Real.sSup_nonneg fun _ ⟨t, _, ht⟩ ↦ ht ▸ norm_nonneg _
      dsimp [C]; positivity
    have hdom : Summable (fun m : ℤ ↦ if m = 0 then ‖fourierCoeff Φ 0‖ else
        C / (2 * Real.pi * (m : ℝ) ^ 2)) := by
      have h0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
      have hint_sq : Summable (fun m : ℤ ↦ (1 : ℝ) / (m : ℝ) ^ 2) := by
        rw [summable_int_iff_summable_nat_and_neg]
        refine ⟨?_, ?_⟩
        · simpa using h0
        · simpa using h0
      have hscaled := hint_sq.mul_left (C / (2 * Real.pi))
      have hsingle : Summable (fun m : ℤ ↦ if m = 0 then ‖fourierCoeff Φ 0‖ else 0) :=
        summable_of_ne_finset_zero (s := {0}) fun m hm ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.notMem_singleton.mp hm)
      refine Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity) (fun m ↦ ?_)
        (hscaled.add hsingle)
      by_cases hm : m = 0
      · subst hm; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
        have hle : C / (2 * Real.pi * (m : ℝ) ^ 2) ≤ (C / (2 * Real.pi)) * (1 / (m : ℝ) ^ 2) := by
          rw [div_mul_div_comm, mul_one]
        exact le_add_of_le_of_nonneg hle (by positivity)
    refine Summable.of_norm_bounded hdom fun m ↦ ?_
    by_cases hm : m = 0
    · subst hm; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, hcoeff_eq m]
      have hb := integral_cexp_bound_of_contDiff2 hφ_cd 0 1 m hm
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have hb' : ‖∫ u in (0 : ℝ)..1,
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) * φ u‖ ≤
          (C / (2 * Real.pi * |(m : ℝ)|)) / (2 * Real.pi * |(m : ℝ)|) := by
        have hb0 := hb
        rw [hφ0, hφ1, norm_zero, add_zero, zero_add] at hb0
        exact hb0
      have h2pi_sq : 2 * Real.pi ≤ (2 * Real.pi) * (2 * Real.pi) := by
        nlinarith [Real.two_le_pi]
      calc ‖∫ u in (0 : ℝ)..1,
              Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) * φ u‖
          ≤ (C / (2 * Real.pi * |(m : ℝ)|)) / (2 * Real.pi * |(m : ℝ)|) := hb'
        _ = C / ((2 * Real.pi) * (2 * Real.pi) * (m : ℝ) ^ 2) := by
            rw [div_div]
            congr 1
            have habs_sq : |(m : ℝ)| * |(m : ℝ)| = (m : ℝ) ^ 2 := by
              rw [← sq, sq_abs]
            calc (2 * Real.pi * |(m : ℝ)|) * (2 * Real.pi * |(m : ℝ)|)
                = (2 * Real.pi) * (2 * Real.pi) * (|(m : ℝ)| * |(m : ℝ)|) := by ring
              _ = (2 * Real.pi) * (2 * Real.pi) * (m : ℝ) ^ 2 := by rw [habs_sq]
        _ ≤ C / (2 * Real.pi * (m : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left hC (by positivity)
              (mul_le_mul_of_nonneg_right h2pi_sq (sq_nonneg _))
  have hpt0 := has_pointwise_sum_fourier_series_of_summable hsum_Φ (0 : AddCircle (1 : ℝ))
  have hΦ0 : Φ (0 : AddCircle (1 : ℝ)) = 0 := by
    change AddCircle.liftIco 1 0 φ (0 : AddCircle (1 : ℝ)) = 0
    have hcoe : ((0 : ℝ) : AddCircle (1 : ℝ)) = 0 := QuotientAddGroup.mk_zero _
    rw [← hcoe, AddCircle.liftIco_coe_apply]
    · exact hφ0
    · simp
  simp only [fourier_eval_zero, smul_eq_mul, mul_one, hΦ0] at hpt0
  have hs : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B.sup Int.natAbs, fun N hN b hb ↦ by
      have hle : b.natAbs ≤ B.sup Int.natAbs := Finset.le_sup hb
      rw [Finset.mem_Icc]
      omega⟩
  have hlim_int : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff Φ m)
      atTop (𝓝 0) :=
    hpt0.comp hs
  have hcoeff0 : fourierCoeff Φ 0 =
      (∫ u in (0 : ℝ)..1, g (x + u)) - (g x + g (x + 1)) / 2 := by
    rw [hcoeff_eq 0]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, φ]
    have hshift : ContDiff ℝ 2 (fun u : ℝ ↦ g (x + u)) :=
      hg.comp (contDiff_const.add contDiff_id)
    have hlin : ContDiff ℝ 2 (fun u : ℝ ↦ (g (x + 1) - g x) * (u : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    have hid : ∫ u in (0 : ℝ)..1, u = (1 : ℝ) / 2 := by
      have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
        intro u _
        have hmul := ((hasDerivAt_id u).fun_mul (hasDerivAt_id u)).div_const (2 : ℝ)
        simp only [id_eq] at hmul
        have hval : (1 * u + u * 1) / 2 = u := by ring
        have hfn : (fun t : ℝ ↦ t * t / 2) = fun t : ℝ ↦ t ^ 2 / 2 := by ext t; ring
        rw [hfn, hval] at hmul
        exact hmul
      rw [integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
      norm_num
    rw [intervalIntegral.integral_sub
      ((hshift.sub contDiff_const).continuous.intervalIntegrable 0 1)
      (hlin.continuous.intervalIntegrable 0 1),
      intervalIntegral.integral_sub
      (hshift.continuous.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, hid]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul]
    push_cast
    ring
  have hcoeff_pair : ∀ (k : ℕ) (hk : 0 < k),
      fourierCoeff Φ (k : ℤ) + fourierCoeff Φ (-(k : ℤ)) =
        forwardDiff (correctedEulerTerm g ⟨k, hk⟩) x := by
    intro k hk
    rw [hcoeff_eq (k : ℤ), hcoeff_eq (-(k : ℤ)),
      forwardDiff_correctedEulerTerm hg.continuous ⟨k, hk⟩ x]
    have hc_pos : IntervalIntegrable
        (fun u : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * φ u)
        volume 0 1 :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        hφ_cd.continuous).intervalIntegrable 0 1
    have hc_neg : IntervalIntegrable
        (fun u : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * φ u)
        volume 0 1 :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        hφ_cd.continuous).intervalIntegrable 0 1
    have hneg_simp : (∫ u in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * ((-(k : ℤ)) : ℂ) * (u : ℂ)) * φ u) =
        ∫ u in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * φ u := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      congr 2; push_cast; ring
    have hsum_pair : (∫ u in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * φ u) +
        (∫ u in (0 : ℝ)..1,
          Complex.exp (-2 * Real.pi * Complex.I * ((-(k : ℤ)) : ℂ) * (u : ℂ)) * φ u) =
        ∫ u in (0 : ℝ)..1,
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * φ u +
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * φ u) := by
      rw [hneg_simp]
      exact (intervalIntegral.integral_add hc_pos hc_neg).symm
    simp only [Int.cast_neg, Int.cast_natCast] at hsum_pair ⊢
    rw [hsum_pair]
    have hsplit_u : ∫ u in (0 : ℝ)..1,
        (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * φ u +
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * φ u) =
        (∫ u in (0 : ℝ)..1,
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) +
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) * g (x + u)) -
        g x * (∫ u in (0 : ℝ)..1,
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) +
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)))) -
        (g (x + 1) - g x) * (∫ u in (0 : ℝ)..1,
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) +
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) * (u : ℂ)) := by
      have hi_g : IntervalIntegrable
          (fun u : ℝ ↦ (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) +
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) * g (x + u))
          volume 0 1 :=
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).add
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
          (hg.continuous.comp (continuous_const.add continuous_id))).intervalIntegrable 0 1
      have hi_c : IntervalIntegrable
          (fun u : ℝ ↦ g x * (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) +
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))))
          volume 0 1 :=
        (continuous_const.mul ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).add
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable 0 1
      have hi_l : IntervalIntegrable
          (fun u : ℝ ↦ (g (x + 1) - g x) *
            ((Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) +
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) * (u : ℂ)))
          volume 0 1 :=
        (continuous_const.mul (((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).add
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
            Complex.continuous_ofReal)).intervalIntegrable 0 1
      have hcongr : ∫ u in (0 : ℝ)..1,
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * φ u +
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * φ u) =
          ∫ u in (0 : ℝ)..1,
            ((Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) +
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) * g (x + u) -
            g x * (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) +
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) -
            (g (x + 1) - g x) *
              ((Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) +
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) * (u : ℂ))) :=
        intervalIntegral.integral_congr fun u _ ↦ by dsimp [φ]; ring
      rw [hcongr, intervalIntegral.integral_sub (hi_g.sub hi_c) hi_l,
        intervalIntegral.integral_sub hi_g hi_c,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hzero_c : ∫ u in (0 : ℝ)..1,
        (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) +
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) = 0 := by
      have h2pi : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
          I_ne_zero) (Nat.cast_ne_zero.mpr hk.ne')
      have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ)) /
                (-(2 * Real.pi * Complex.I * (k : ℂ))) +
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ)) /
                (2 * Real.pi * Complex.I * (k : ℂ)))
            (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) +
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) u := by
        intro u _
        have h1 : HasDerivAt (fun s : ℝ ↦
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ)) /
              (-(2 * Real.pi * Complex.I * (k : ℂ))))
            (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) u := by
          have hl : HasDerivAt (fun s : ℝ ↦ -2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))
              (-2 * Real.pi * Complex.I * (k : ℂ) * 1) u :=
            ((hasDerivAt_id u).ofReal_comp).const_mul _
          rw [mul_one] at hl
          have hder := ((Complex.hasDerivAt_exp _).comp u hl).div_const
            (-(2 * Real.pi * Complex.I * (k : ℂ)))
          have hv : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) *
              (-2 * Real.pi * Complex.I * (k : ℂ)) / (-(2 * Real.pi * Complex.I * (k : ℂ))) =
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) := by
            field_simp [h2pi, hk.ne']
          rwa [hv] at hder
        have h2 : HasDerivAt (fun s : ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ)) /
              (2 * Real.pi * Complex.I * (k : ℂ)))
            (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) u := by
          have hl : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))
              (2 * Real.pi * Complex.I * (k : ℂ) * 1) u :=
            ((hasDerivAt_id u).ofReal_comp).const_mul _
          rw [mul_one] at hl
          have hder := ((Complex.hasDerivAt_exp _).comp u hl).div_const
            (2 * Real.pi * Complex.I * (k : ℂ))
          have hv : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) *
              (2 * Real.pi * Complex.I * (k : ℂ)) / (2 * Real.pi * Complex.I * (k : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) := by
            field_simp [h2pi, hk.ne']
          rwa [hv] at hder
        exact h1.add h2
      rw [integral_eq_sub_of_hasDerivAt hd
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).add
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1)]
      have he2 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
        have hs : 2 * Real.pi * Complex.I * (k : ℂ) =
            ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by simp; ring
        rw [hs, Complex.exp_int_mul_two_pi_mul_I (k : ℤ)]
      have he1 : Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ))) = 1 := by
        rw [Complex.exp_neg, he2, inv_one]
      simp [he1, he2]
    have hzero_l : ∫ u in (0 : ℝ)..1,
        (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) +
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) * (u : ℂ) = 0 := by
      have hk_pos : (k : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hk.ne'
      have hk_neg : (-(k : ℤ)) ≠ 0 := neg_ne_zero.mpr hk_pos
      have hp1 := exp_mul_integral_id_mul_exp (k : ℤ) hk_pos 1
      have hm1 := exp_mul_integral_id_mul_exp (-(k : ℤ)) hk_neg 1
      have he2 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
        have hs : 2 * Real.pi * Complex.I * (k : ℂ) * ((1 : ℝ) : ℂ) =
            ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by simp; ring
        rw [hs, Complex.exp_int_mul_two_pi_mul_I (k : ℤ)]
      have he1 : Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * ((1 : ℝ) : ℂ))) = 1 := by
        rw [Complex.exp_neg, he2, inv_one]
      simp only [Int.cast_neg, Int.cast_natCast, mul_neg, neg_mul, neg_neg, he1, he2,
        one_mul] at hp1 hm1
      have hi1 : IntervalIntegrable
          (fun u : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * (u : ℂ))
          volume 0 1 :=
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          Complex.continuous_ofReal).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable
          (fun u : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * (u : ℂ))
          volume 0 1 :=
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          Complex.continuous_ofReal).intervalIntegrable 0 1
      have hcongr : ∫ u in (0 : ℝ)..1,
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) +
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) * (u : ℂ) =
          ∫ u in (0 : ℝ)..1,
            (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * (u : ℂ) +
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * (u : ℂ)) :=
        intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_add hi1 hi2]
      have hswap1 : (∫ u in (0 : ℝ)..1,
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * (u : ℂ)) =
          ∫ t in (0 : ℝ)..1,
            (t : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) :=
        intervalIntegral.integral_congr fun u _ ↦ by rw [mul_comm]; congr 2; ring
      have hswap2 : (∫ u in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * (u : ℂ)) =
          ∫ t in (0 : ℝ)..1,
            (t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) :=
        intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
      rw [hswap1, hswap2, hm1, hp1]
      ring
    rw [hsplit_u, hzero_c, hzero_l, mul_zero, mul_zero, sub_zero, sub_zero]
    rfl
  have hpartial_rel : ∀ N : ℕ, forwardDiff (correctedEulerPartialSum g N) x =
      g x + ∑ m ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff Φ m := by
    intro N
    have hsplit_int : ∑ m ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff Φ m =
        fourierCoeff Φ 0 +
          ∑ k ∈ Finset.Icc (1 : ℕ) N, (fourierCoeff Φ (k : ℤ) + fourierCoeff Φ (-(k : ℤ))) := by
      induction N with
      | zero => simp
      | succ m ih =>
        have hIccZ : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
            insert ((m + 1 : ℕ) : ℤ)
              (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot_pos : ((m + 1 : ℕ) : ℤ) ∉
            insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hnot_neg : (-((m + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
          simp only [Finset.mem_Icc]; omega
        have hIccN : Finset.Icc (1 : ℕ) (m + 1) = insert (m + 1) (Finset.Icc (1 : ℕ) m) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotN : m + 1 ∉ Finset.Icc (1 : ℕ) m := by simp
        rw [hIccZ, Finset.sum_insert hnot_pos, Finset.sum_insert hnot_neg, ih,
          hIccN, Finset.sum_insert hnotN]
        ring
    rw [hsplit_int, hcoeff0]
    have hsum_terms : ∑ k ∈ Finset.Icc (1 : ℕ) N,
        (fourierCoeff Φ (k : ℤ) + fourierCoeff Φ (-(k : ℤ))) =
        (∑ k ∈ Finset.Icc (1 : ℕ) N,
          if hk : 0 < k then correctedEulerTerm g ⟨k, hk⟩ (x + 1) else 0) -
        ∑ k ∈ Finset.Icc (1 : ℕ) N,
          if hk : 0 < k then correctedEulerTerm g ⟨k, hk⟩ x else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk0 : 0 < k := by omega
      split_ifs
      rw [hcoeff_pair k hk0, forwardDiff_def]
    rw [hsum_terms]
    have hint_diff : (∫ t in (0 : ℝ)..x + 1, g t) - (∫ t in (0 : ℝ)..x, g t) =
        ∫ u in (0 : ℝ)..1, g (x + u) := by
      have h0x : x = x + 0 := (add_zero x).symm
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg.continuous.intervalIntegrable 0 x)
        (hg.continuous.intervalIntegrable x (x + 1)), add_sub_cancel_left]
      nth_rw 1 [h0x]
      rw [← intervalIntegral.integral_comp_add_left]
    rw [forwardDiff_def]
    dsimp [correctedEulerPartialSum]
    linear_combination hint_diff
  have hlim_rhs : Tendsto (fun N : ℕ ↦ forwardDiff (correctedEulerPartialSum g N) x) atTop
      (𝓝 (g x)) := by
    have h := tendsto_const_nhds (x := g x).add hlim_int
    rw [add_zero] at h
    refine h.congr fun N ↦ (hpartial_rel N).symm
  exact tendsto_nhds_unique hlim_diff hlim_rhs

end

end Papers.arxiv_2308_16312
