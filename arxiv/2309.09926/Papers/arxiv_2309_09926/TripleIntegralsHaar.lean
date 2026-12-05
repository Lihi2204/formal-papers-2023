module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan,
   "Exponential approximation space reconstruction WENO scheme for dispersive PDEs",
   arXiv:2309.09926, https://arxiv.org/abs/2309.09926, DOI: https://doi.org/10.1002/mma.9720.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2309_09926.MeshAndSpaces

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact Triple Sliding Integrals, Rolle Haar Non-Singularity, and Erratum 1

Closed-form triple sliding averages on the exponential polynomial bases `expBasis5` and
`expBasis7`, complex imaginary-frequency span equivalence, Rolle-theoretic Haar non-singularity of
`evalMatrix`, linear independence of the bases, and Erratum 1 counterexamples (`arXiv:2309.09926`).

## Main declarations

- Imaginary-frequency span: `Papers.arxiv_2309_09926.span_cexpBasis7_imag_eq`.
- Triple integrals: `Papers.arxiv_2309_09926.tripleAvg_one`,
  `Papers.arxiv_2309_09926.tripleAvg_id`, `Papers.arxiv_2309_09926.tripleAvg_sq`,
  `Papers.arxiv_2309_09926.tripleAvg_exp_mul`,
  `Papers.arxiv_2309_09926.tripleAvg_exp_mul_eq_printed_seven`,
  `Papers.arxiv_2309_09926.tripleAvg_exp_mul_eq_printed_five`,
  `Papers.arxiv_2309_09926.tripleAvg_exp_neg_mul`,
  `Papers.arxiv_2309_09926.tripleAvg_exp_neg_mul_eq_printed_seven`,
  `Papers.arxiv_2309_09926.tripleAvg_exp_neg_mul_eq_printed_five`,
  `Papers.arxiv_2309_09926.tripleAvg_cos_mul`, `Papers.arxiv_2309_09926.tripleAvg_sin_mul`,
  `Papers.arxiv_2309_09926.tripleAvg_expBasis7_comb`,
  `Papers.arxiv_2309_09926.tripleAvg_expBasis5_comb`.
- Non-singularity & errata: `Papers.arxiv_2309_09926.evalMatrix`,
  `Papers.arxiv_2309_09926.cevalMatrix`,
  `Papers.arxiv_2309_09926.gamma5_eq_zero_of_five_roots`,
  `Papers.arxiv_2309_09926.det_evalMatrix_expBasis5_ne_zero`,
  `Papers.arxiv_2309_09926.linearIndependent_expBasis5`,
  `Papers.arxiv_2309_09926.gamma7_eq_zero_of_seven_roots`,
  `Papers.arxiv_2309_09926.det_evalMatrix_expBasis7_ne_zero`,
  `Papers.arxiv_2309_09926.linearIndependent_expBasis7`,
  `Papers.arxiv_2309_09926.det_evalMatrix_expBasis5_zero_of_lam_zero`,
  `Papers.arxiv_2309_09926.det_evalMatrix_expBasis7_zero_of_lam_zero`,
  `Papers.arxiv_2309_09926.det_evalMatrix_expBasis7_zero_of_sin_vanish`,
  `Papers.arxiv_2309_09926.det_evalMatrix_cexpBasis5_zero_of_imaginary_period`.

## Source correspondence

`Dispersive_LR.tex`:
`\label{eqn:phi}`/`\label{eqn:det}`/`\label{S}`/`\label{Sm}` (lines 222–252),
`\label{eqn:Epoly}`/`\label{eqn:11}` (lines 263–278),
`\label{eqn:Epolysub}`/`\label{eqn:11b}` (lines 362–377).

## Formalization Notes

Erratum 1 (`lines 227, 234–237, 251`):
1. Evaluation-matrix non-singularity fails at $\lambda = 0$ for $\Gamma_5$
   (`det_evalMatrix_expBasis5_zero_of_lam_zero`) and $\Gamma_7$
   (`det_evalMatrix_expBasis7_zero_of_lam_zero`).
2. For real $\lambda \neq 0$, $\Gamma_7$ is not globally extended Tchebysheff on $\mathbb{R}$
   (`line 251`): on $s_i = i - 2$ with $\lambda = \pi$, $\sin(\lambda s_i) = 0$ identically
   (`det_evalMatrix_expBasis7_zero_of_sin_vanish`); repaired under $|\lambda|(s_6 - s_0) \le \pi$.
3. For purely imaginary $\lambda \in i\mathbb{R}$ (`line 227`), the five-point complex space fails
   global unisolvency on $\mathbb{R}$: at $\lambda = i$ and $s_i = (i - 2)\cdot 2\pi$,
   $e^{\pm i s_i} = 1$ (`det_evalMatrix_cexpBasis5_zero_of_imaginary_period`).
-/

public section

namespace Papers.arxiv_2309_09926

open Set

/-! ### 1. Imaginary-Frequency Equivalence for `cexpBasis7` -/

section ImaginarySpan

/-- Complex imaginary-frequency equivalence: for `μ : ℝ`, the complex span of
`cexpBasis7 (Complex.I * μ)` coincides with the complex span of the real basis `expBasis7 μ`. -/
theorem span_cexpBasis7_imag_eq (μ : ℝ) :
    Submodule.span ℂ (Set.range (cexpBasis7 (Complex.I * μ))) =
      Submodule.span ℂ (Set.range (fun j x ↦ (expBasis7 μ j x : ℂ))) := by
  let V₁ : Submodule ℂ (ℝ → ℂ) := Submodule.span ℂ (Set.range (cexpBasis7 (Complex.I * μ)))
  let V₂ : Submodule ℂ (ℝ → ℂ) := Submodule.span ℂ (Set.range (fun j x ↦ (expBasis7 μ j x : ℂ)))
  have hI2 : ∀ x : ℝ, (Complex.I * (μ : ℂ) * (x : ℂ)) * Complex.I = -(↑μ * ↑x) := fun x ↦ by
    calc Complex.I * ↑μ * ↑x * Complex.I = Complex.I ^ 2 * (↑μ * ↑x) := by ring
      _ = -(↑μ * ↑x) := by rw [Complex.I_sq, neg_one_mul]
  have hcos : ∀ x : ℝ, Complex.cos (Complex.I * μ * x) =
      (Complex.exp (μ * x) + Complex.exp (-(μ * x))) / 2 := fun x ↦ by
    have h := congrArg (· / 2) (Complex.two_cos (Complex.I * ↑μ * ↑x))
    rw [mul_div_cancel_left₀ _ two_ne_zero, hI2 x, neg_mul, hI2 x, neg_neg] at h; rw [h]; ring
  have hsin : ∀ x : ℝ, Complex.sin (Complex.I * μ * x) =
      (Complex.exp (μ * x) - Complex.exp (-(μ * x))) * Complex.I / 2 := fun x ↦ by
    have h := congrArg (· / 2) (Complex.two_sin (Complex.I * ↑μ * ↑x))
    rw [mul_div_cancel_left₀ _ two_ne_zero, neg_mul, hI2 x, neg_neg] at h; exact h
  have hexp : ∀ x : ℝ, Complex.exp (Complex.I * μ * x) =
      (Real.cos (μ * x) : ℂ) + Complex.I * (Real.sin (μ * x) : ℂ) := fun x ↦ by
    rw [show Complex.I * (μ : ℂ) * (x : ℂ) = ((μ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]; push_cast; ring
  have hexpn : ∀ x : ℝ, Complex.exp (-(Complex.I * μ * x)) =
      (Real.cos (μ * x) : ℂ) - Complex.I * (Real.sin (μ * x) : ℂ) := fun x ↦ by
    rw [show -(Complex.I * (μ : ℂ) * (x : ℂ)) = (-((μ * x : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩
    let b : Fin 7 → ℝ → ℂ := fun k x ↦ (expBasis7 μ k x : ℂ)
    have hb : ∀ k, b k ∈ V₂ := fun k ↦ Submodule.subset_span ⟨k, rfl⟩
    match j with
    | 0 => rw [show cexpBasis7 (Complex.I * ↑μ) 0 = b 0 from by ext x; simp [b]]; exact hb 0
    | 1 => rw [show cexpBasis7 (Complex.I * ↑μ) 1 = b 1 from by ext x; simp [b]]; exact hb 1
    | 2 => rw [show cexpBasis7 (Complex.I * ↑μ) 2 = b 2 from by ext x; simp [b]]; exact hb 2
    | 3 =>
      rw [show cexpBasis7 (Complex.I * ↑μ) 3 = b 5 + Complex.I • b 6 from
        funext fun x ↦ by simp [b, hexp x]]
      exact V₂.add_mem (hb 5) (V₂.smul_mem Complex.I (hb 6))
    | 4 =>
      rw [show cexpBasis7 (Complex.I * ↑μ) 4 = b 5 - Complex.I • b 6 from
        funext fun x ↦ by simpa [b, neg_mul] using hexpn x]
      exact V₂.sub_mem (hb 5) (V₂.smul_mem Complex.I (hb 6))
    | 5 =>
      rw [show cexpBasis7 (Complex.I * ↑μ) 5 = (1 / 2 : ℂ) • (b 3 + b 4) from funext fun x ↦ by
        simp only [cexpBasis7_five, b, expBasis7_three, expBasis7_four, Pi.smul_apply,
          Pi.add_apply, smul_eq_mul, hcos x, Complex.ofReal_exp, Complex.ofReal_mul,
          Complex.ofReal_neg, neg_mul]; ring]
      exact V₂.smul_mem _ (V₂.add_mem (hb 3) (hb 4))
    | 6 =>
      rw [show cexpBasis7 (Complex.I * ↑μ) 6 = (Complex.I / 2 : ℂ) • (b 3 - b 4) from
        funext fun x ↦ by
          simp only [cexpBasis7_six, b, expBasis7_three, expBasis7_four, Pi.smul_apply,
            Pi.sub_apply, smul_eq_mul, hsin x, Complex.ofReal_exp, Complex.ofReal_mul,
            Complex.ofReal_neg, neg_mul]; ring]
      exact V₂.smul_mem _ (V₂.sub_mem (hb 3) (hb 4))
  · rintro _ ⟨j, rfl⟩; dsimp only
    let c : Fin 7 → ℝ → ℂ := cexpBasis7 (Complex.I * ↑μ)
    have hc : ∀ k, c k ∈ V₁ := fun k ↦ Submodule.subset_span ⟨k, rfl⟩
    match j with
    | 0 => rw [show (fun x ↦ (expBasis7 μ 0 x : ℂ)) = c 0 from by ext x; simp [c]]; exact hc 0
    | 1 => rw [show (fun x ↦ (expBasis7 μ 1 x : ℂ)) = c 1 from by ext x; simp [c]]; exact hc 1
    | 2 => rw [show (fun x ↦ (expBasis7 μ 2 x : ℂ)) = c 2 from by ext x; simp [c]]; exact hc 2
    | 3 =>
      rw [show (fun x ↦ (expBasis7 μ 3 x : ℂ)) = c 5 - Complex.I • c 6 from funext fun x ↦ by
        simp only [c, cexpBasis7_five, cexpBasis7_six, expBasis7_three, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, hcos x, hsin x, Complex.ofReal_exp, Complex.ofReal_mul]
        ring_nf; simp [Complex.I_sq]; ring]
      exact V₁.sub_mem (hc 5) (V₁.smul_mem Complex.I (hc 6))
    | 4 =>
      rw [show (fun x ↦ (expBasis7 μ 4 x : ℂ)) = c 5 + Complex.I • c 6 from funext fun x ↦ by
        simp only [c, cexpBasis7_five, cexpBasis7_six, expBasis7_four, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, hcos x, hsin x, Complex.ofReal_exp, Complex.ofReal_neg,
          Complex.ofReal_mul]; ring_nf; simp [Complex.I_sq]; ring]
      exact V₁.add_mem (hc 5) (V₁.smul_mem Complex.I (hc 6))
    | 5 =>
      rw [show (fun x ↦ (expBasis7 μ 5 x : ℂ)) = (1 / 2 : ℂ) • (c 3 + c 4) from funext fun x ↦ by
        simp only [c, cexpBasis7_three, cexpBasis7_four, expBasis7_five, Pi.smul_apply,
          Pi.add_apply, smul_eq_mul, neg_mul, hexp x, hexpn x]; ring]
      exact V₁.smul_mem _ (V₁.add_mem (hc 3) (hc 4))
    | 6 =>
      rw [show (fun x ↦ (expBasis7 μ 6 x : ℂ)) = (-Complex.I / 2 : ℂ) • (c 3 - c 4) from
        funext fun x ↦ by
          simp only [c, cexpBasis7_three, cexpBasis7_four, expBasis7_six, Pi.smul_apply,
            Pi.sub_apply, smul_eq_mul, neg_mul, hexp x, hexpn x]; ring_nf; simp [Complex.I_sq]]
      exact V₁.smul_mem _ (V₁.sub_mem (hc 3) (hc 4))

end ImaginarySpan

/-! ### 2. Exact Triple Sliding Integrals on Basis Functions -/

section TripleIntegrals

private noncomputable def symmInt (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (x - δ)..(x + δ), f t

private lemma symmInt_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (δ x : ℝ) :
    symmInt δ (fun t ↦ f t + g t) x = symmInt δ f x + symmInt δ g x :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private lemma symmInt_smul (c δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    symmInt δ (fun t ↦ c * f t) x = c * symmInt δ f x :=
  intervalIntegral.integral_const_mul c f

private lemma symmInt_const (δ c x : ℝ) : symmInt δ (fun _ ↦ c) x = (2 * δ) * c := by
  simp only [symmInt, intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma symmInt_id (δ x : ℝ) : symmInt δ (fun t ↦ t) x = (2 * δ) * x := by
  simp only [symmInt, integral_id]; ring

private lemma symmInt_sq (δ x : ℝ) :
    symmInt δ (fun t ↦ t ^ 2) x = (2 * δ) * x ^ 2 + (2 / 3 * δ ^ 3) := by
  rw [symmInt, integral_pow]; ring

private lemma tripleAvg_eq_symmInt (Δx : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    tripleAvg Δx h x = (Δx ^ 3)⁻¹ *
      symmInt (Δx / 2) (symmInt (Δx / 2) (symmInt (Δx / 2) h)) x := by
  rw [tripleAvg_def]; rfl

private lemma tripleAvg_of_eigen {Δx μ : ℝ} {f : ℝ → ℝ}
    (heig : ∀ y, symmInt (Δx / 2) f y = μ * f y) (x : ℝ) :
    tripleAvg Δx f x = (Δx ^ 3)⁻¹ * (μ ^ 3 * f x) := by
  simp only [tripleAvg_eq_symmInt]
  have h1 : symmInt (Δx / 2) f = fun y ↦ μ * f y := funext heig
  have h2 : symmInt (Δx / 2) (symmInt (Δx / 2) f) = fun y ↦ μ ^ 2 * f y := by
    ext y; rw [h1, symmInt_smul, heig]; ring
  rw [h2, symmInt_smul, heig]; ring

/-- Triple sliding average on constants `1`. -/
theorem tripleAvg_one {Δx : ℝ} (hΔx : Δx ≠ 0) (x : ℝ) :
    tripleAvg Δx (fun _ ↦ (1 : ℝ)) x = 1 := tripleAvg_const hΔx 1 x

/-- Triple sliding average on `id` reproduces `x`. -/
theorem tripleAvg_id {Δx : ℝ} (hΔx : Δx ≠ 0) (x : ℝ) : tripleAvg Δx id x = x := by
  change tripleAvg Δx (fun t ↦ t) x = x
  rw [tripleAvg_of_eigen (fun y ↦ symmInt_id (Δx / 2) y) x]; field_simp [pow_ne_zero 3 hΔx]

/-- Triple sliding average on `t ↦ t ^ 2` equals `Δx ^ 2 / 4 + x ^ 2`. -/
theorem tripleAvg_sq {Δx : ℝ} (hΔx : Δx ≠ 0) (x : ℝ) :
    tripleAvg Δx (· ^ 2) x = Δx ^ 2 / 4 + x ^ 2 := by
  simp only [tripleAvg_eq_symmInt]
  have h1 : symmInt (Δx / 2) (fun t ↦ t ^ 2) = fun ζ ↦ Δx * ζ ^ 2 + Δx ^ 3 / 12 := by
    ext ζ; rw [symmInt_sq]; ring
  have h2 : symmInt (Δx / 2) (symmInt (Δx / 2) (fun t ↦ t ^ 2)) =
      fun η ↦ Δx ^ 2 * η ^ 2 + Δx ^ 4 / 6 := by
    ext η; rw [h1, symmInt_add (f := fun t ↦ Δx * t ^ 2) (g := fun _ ↦ Δx ^ 3 / 12) (by fun_prop)
      (by fun_prop), symmInt_smul, symmInt_sq, symmInt_const]; ring
  rw [h2, symmInt_add (f := fun t ↦ Δx ^ 2 * t ^ 2) (g := fun _ ↦ Δx ^ 4 / 6) (by fun_prop)
    (by fun_prop), symmInt_smul, symmInt_sq, symmInt_const]
  field_simp [pow_ne_zero 3 hΔx]; ring

private lemma hasDerivAt_exp_mul (a x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (a * t)) (a * Real.exp (a * x)) x :=
  ((Real.hasDerivAt_exp (a * x)).comp x ((hasDerivAt_id x).const_mul a)).congr_deriv (by ring)

private lemma hasDerivAt_cos_mul (a x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (a * t)) (-a * Real.sin (a * x)) x :=
  ((Real.hasDerivAt_cos (a * x)).comp x ((hasDerivAt_id x).const_mul a)).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (a x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (a * t)) (a * Real.cos (a * x)) x :=
  ((Real.hasDerivAt_sin (a * x)).comp x ((hasDerivAt_id x).const_mul a)).congr_deriv (by ring)

private lemma symmInt_exp_mul {a : ℝ} (ha : a ≠ 0) (δ x : ℝ) :
    symmInt δ (fun t ↦ Real.exp (a * t)) x = (2 * Real.sinh (a * δ) / a) * Real.exp (a * x) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u ↦ Real.exp (a * u) / a) (Real.exp (a * t)) t := fun t ↦
    ((hasDerivAt_exp_mul a t).div_const a).congr_deriv (by field_simp [ha])
  rw [symmInt, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((by fun_prop : Continuous fun t ↦ Real.exp (a * t)).intervalIntegrable _ _),
    show a * (x + δ) = a * x + a * δ by ring, show a * (x - δ) = a * x + -(a * δ) by ring,
    Real.exp_add, Real.exp_add, Real.sinh_eq]
  field_simp [ha]

/-- Triple sliding average on `t ↦ Real.exp (lam * t)`. -/
theorem tripleAvg_exp_mul {Δx lam : ℝ} (hΔx : Δx ≠ 0) (hlam : lam ≠ 0) (x : ℝ) :
    tripleAvg Δx (fun t ↦ Real.exp (lam * t)) x =
      8 * Real.exp (lam * x) * Real.sinh (lam * Δx / 2) ^ 3 / (lam ^ 3 * Δx ^ 3) := by
  rw [tripleAvg_of_eigen (fun y ↦ symmInt_exp_mul hlam (Δx / 2) y) x,
    show lam * (Δx / 2) = lam * Δx / 2 by ring]
  field_simp [mul_ne_zero (pow_ne_zero 3 hlam) (pow_ne_zero 3 hΔx)]; ring

private lemma exp_two_eq (z : ℝ) : Real.exp (2 * z) = Real.exp z ^ 2 := by
  rw [show 2 * z = z + z by ring, Real.exp_add]; ring

private lemma exp_three_eq (z : ℝ) : Real.exp (3 * z) = Real.exp z ^ 3 := by
  rw [show 3 * z = z + z + z by ring, Real.exp_add, Real.exp_add]; ring

/-- Printed seven-point form in `eqn:11` for the `exp (lam * x)` basis term. -/
theorem tripleAvg_exp_mul_eq_printed_seven {Δx lam : ℝ} (hΔx : Δx ≠ 0) (hlam : lam ≠ 0) (x : ℝ) :
    tripleAvg Δx (fun t ↦ Real.exp (lam * t)) x =
      -(4 * Real.exp (lam * x) * Real.sinh (lam * Δx / 2)) / (lam ^ 3 * Δx ^ 3) +
        4 * Real.exp (lam * x) * Real.cosh (lam * Δx) * Real.sinh (lam * Δx / 2) /
          (lam ^ 3 * Δx ^ 3) := by
  rw [tripleAvg_exp_mul hΔx hlam x]
  set u := Real.exp (lam * Δx / 2); set v := Real.exp (-(lam * Δx / 2))
  have huv : u * v = 1 := by simp only [u, v, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hc : Real.cosh (lam * Δx) = (u ^ 2 + v ^ 2) / 2 := by
    rw [Real.cosh_eq, show lam * Δx = 2 * (lam * Δx / 2) by ring,
      show -(2 * (lam * Δx / 2)) = 2 * -(lam * Δx / 2) by ring, exp_two_eq, exp_two_eq]
  have hs : Real.sinh (lam * Δx / 2) = (u - v) / 2 := Real.sinh_eq _
  have hid : (u - v) ^ 3 = (u - v) * (u ^ 2 + v ^ 2 - 2) := by
    linear_combination -2 * (u - v) * huv
  have h8 : 8 * Real.sinh (lam * Δx / 2) ^ 3 =
      -4 * Real.sinh (lam * Δx / 2) + 4 * Real.cosh (lam * Δx) * Real.sinh (lam * Δx / 2) := by
    rw [hc, hs]; field_simp; linear_combination 8 * hid
  have hpow : lam ^ 3 * Δx ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hlam) (pow_ne_zero 3 hΔx)
  rw [show 8 * Real.exp (lam * x) * Real.sinh (lam * Δx / 2) ^ 3 =
    Real.exp (lam * x) * (8 * Real.sinh (lam * Δx / 2) ^ 3) by ring, h8]
  field_simp [hpow]

/-- Printed five-point form in `eqn:11b` for the `exp (lam * x)` basis term. -/
theorem tripleAvg_exp_mul_eq_printed_five {Δx lam : ℝ} (hΔx : Δx ≠ 0) (hlam : lam ≠ 0) (x : ℝ) :
    tripleAvg Δx (fun t ↦ Real.exp (lam * t)) x =
      Real.exp (-3 * lam * Δx / 2 + x * lam) * (-1 + Real.exp (lam * Δx)) ^ 3 /
        (lam ^ 3 * Δx ^ 3) := by
  rw [tripleAvg_exp_mul hΔx hlam x]
  set u := Real.exp (lam * Δx / 2); set v := Real.exp (-(lam * Δx / 2))
  have huv : u * v = 1 := by simp only [u, v, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : Real.exp (lam * Δx) = u ^ 2 := by
    rw [show lam * Δx = 2 * (lam * Δx / 2) by ring, exp_two_eq]
  have h2 : Real.exp (-3 * lam * Δx / 2 + x * lam) = Real.exp (lam * x) * v ^ 3 := by
    rw [Real.exp_add, mul_comm _ (Real.exp (x * lam)), show x * lam = lam * x by ring,
      show -3 * lam * Δx / 2 = 3 * -(lam * Δx / 2) by ring, exp_three_eq]
  have huv2 : v * u ^ 2 - v = u - v := by linear_combination u * huv
  have h8 : 8 * Real.sinh (lam * Δx / 2) ^ 3 = v ^ 3 * (-1 + u ^ 2) ^ 3 := by
    rw [Real.sinh_eq, show v ^ 3 * (-1 + u ^ 2) ^ 3 = (v * u ^ 2 - v) ^ 3 by ring, huv2]; ring
  rw [show 8 * Real.exp (lam * x) * Real.sinh (lam * Δx / 2) ^ 3 =
    Real.exp (lam * x) * (8 * Real.sinh (lam * Δx / 2) ^ 3) by ring, h8, h1, h2]; ring

/-- Triple sliding average on `t ↦ Real.exp (-lam * t)`. -/
theorem tripleAvg_exp_neg_mul {Δx lam : ℝ} (hΔx : Δx ≠ 0) (hlam : lam ≠ 0) (x : ℝ) :
    tripleAvg Δx (fun t ↦ Real.exp (-lam * t)) x =
      8 * Real.exp (-lam * x) * Real.sinh (lam * Δx / 2) ^ 3 / (lam ^ 3 * Δx ^ 3) := by
  have h := tripleAvg_exp_mul hΔx (neg_ne_zero.mpr hlam) x
  simp only [neg_mul] at h ⊢
  rw [h, show -(lam * Δx) / 2 = -(lam * Δx / 2) by ring, Real.sinh_neg]
  field_simp [mul_ne_zero (pow_ne_zero 3 hlam) (pow_ne_zero 3 hΔx)]

/-- Printed seven-point form in `eqn:11` for the `exp (-lam * x)` basis term. -/
theorem tripleAvg_exp_neg_mul_eq_printed_seven {Δx lam : ℝ} (hΔx : Δx ≠ 0) (hlam : lam ≠ 0)
    (x : ℝ) :
    tripleAvg Δx (fun t ↦ Real.exp (-lam * t)) x =
      Real.exp (lam / 2 * (Δx - 2 * x)) * (-1 + Real.exp (lam * Δx)) / (lam ^ 3 * Δx ^ 3) +
        Real.exp (-3 * lam * Δx / 2 - lam * x) * (-1 + Real.exp (lam * Δx)) /
          (lam ^ 3 * Δx ^ 3) -
        4 * Real.exp (-lam * x) * Real.sinh (lam * Δx / 2) / (lam ^ 3 * Δx ^ 3) := by
  rw [tripleAvg_exp_neg_mul hΔx hlam x]
  set u := Real.exp (lam * Δx / 2); set v := Real.exp (-(lam * Δx / 2))
  have huv : u * v = 1 := by simp only [u, v, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : Real.exp (lam * Δx) = u ^ 2 := by
    rw [show lam * Δx = 2 * (lam * Δx / 2) by ring, exp_two_eq]
  have h2 : Real.exp (lam / 2 * (Δx - 2 * x)) = Real.exp (-lam * x) * u := by
    rw [show lam / 2 * (Δx - 2 * x) = -lam * x + lam * Δx / 2 by ring, Real.exp_add]
  have h3 : Real.exp (-3 * lam * Δx / 2 - lam * x) = Real.exp (-lam * x) * v ^ 3 := by
    rw [show -3 * lam * Δx / 2 - lam * x = -lam * x + 3 * -(lam * Δx / 2) by ring,
      Real.exp_add, exp_three_eq]
  have hs : Real.sinh (lam * Δx / 2) = (u - v) / 2 := Real.sinh_eq _
  have hid : (u - v) ^ 3 = u * (-1 + u ^ 2) + v ^ 3 * (-1 + u ^ 2) - 2 * (u - v) := by
    linear_combination -(v * (u * v + 1) + 3 * (u - v)) * huv
  have h8 : 8 * Real.sinh (lam * Δx / 2) ^ 3 =
      u * (-1 + u ^ 2) + v ^ 3 * (-1 + u ^ 2) - 4 * Real.sinh (lam * Δx / 2) := by
    rw [hs]; field_simp; linear_combination 8 * hid
  have hpow : lam ^ 3 * Δx ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hlam) (pow_ne_zero 3 hΔx)
  rw [show 8 * Real.exp (-lam * x) * Real.sinh (lam * Δx / 2) ^ 3 =
    Real.exp (-lam * x) * (8 * Real.sinh (lam * Δx / 2) ^ 3) by ring, h8, h1, h2, h3]
  field_simp [hpow]

/-- Printed five-point form in `eqn:11b` for the `exp (-lam * x)` basis term. -/
theorem tripleAvg_exp_neg_mul_eq_printed_five {Δx lam : ℝ} (hΔx : Δx ≠ 0) (hlam : lam ≠ 0)
    (x : ℝ) :
    tripleAvg Δx (fun t ↦ Real.exp (-lam * t)) x =
      Real.exp (-3 * lam * Δx / 2 - lam * x) * (-1 + Real.exp (lam * Δx)) ^ 3 /
        (lam ^ 3 * Δx ^ 3) := by
  have h := tripleAvg_exp_mul_eq_printed_five hΔx hlam (-x)
  rw [tripleAvg_exp_mul hΔx hlam (-x)] at h
  rw [tripleAvg_exp_neg_mul hΔx hlam x, show -3 * lam * Δx / 2 - lam * x =
    -3 * lam * Δx / 2 + -x * lam by ring]
  simpa [mul_neg, neg_mul] using h

private lemma symmInt_cos_mul {lam : ℝ} (hlam : lam ≠ 0) (δ x : ℝ) :
    symmInt δ (fun t ↦ Real.cos (lam * t)) x =
      (2 * Real.sin (lam * δ) / lam) * Real.cos (lam * x) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u ↦ Real.sin (lam * u) / lam) (Real.cos (lam * t)) t :=
    fun t ↦ ((hasDerivAt_sin_mul lam t).div_const lam).congr_deriv (by field_simp [hlam])
  rw [symmInt, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((by fun_prop : Continuous fun t ↦ Real.cos (lam * t)).intervalIntegrable _ _),
    mul_add, mul_sub, Real.sin_add, Real.sin_sub]
  field_simp [hlam]; ring

private lemma symmInt_sin_mul {lam : ℝ} (hlam : lam ≠ 0) (δ x : ℝ) :
    symmInt δ (fun t ↦ Real.sin (lam * t)) x =
      (2 * Real.sin (lam * δ) / lam) * Real.sin (lam * x) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u ↦ -Real.cos (lam * u) / lam) (Real.sin (lam * t)) t :=
    fun t ↦ ((hasDerivAt_cos_mul lam t).neg.div_const lam).congr_deriv (by field_simp [hlam])
  rw [symmInt, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((by fun_prop : Continuous fun t ↦ Real.sin (lam * t)).intervalIntegrable _ _),
    mul_add, mul_sub, Real.cos_add, Real.cos_sub]
  field_simp [hlam]; ring

/-- Triple sliding average on `t ↦ Real.cos (lam * t)` (`eqn:11`). -/
theorem tripleAvg_cos_mul {Δx lam : ℝ} (hΔx : Δx ≠ 0) (hlam : lam ≠ 0) (x : ℝ) :
    tripleAvg Δx (fun t ↦ Real.cos (lam * t)) x =
      8 * Real.cos (lam * x) * Real.sin (lam * Δx / 2) ^ 3 / (lam ^ 3 * Δx ^ 3) := by
  rw [tripleAvg_of_eigen (fun y ↦ symmInt_cos_mul hlam (Δx / 2) y) x,
    show lam * (Δx / 2) = lam * Δx / 2 by ring]
  field_simp [mul_ne_zero (pow_ne_zero 3 hlam) (pow_ne_zero 3 hΔx)]; ring

/-- Triple sliding average on `t ↦ Real.sin (lam * t)` (`eqn:11`). -/
theorem tripleAvg_sin_mul {Δx lam : ℝ} (hΔx : Δx ≠ 0) (hlam : lam ≠ 0) (x : ℝ) :
    tripleAvg Δx (fun t ↦ Real.sin (lam * t)) x =
      8 * Real.sin (lam * x) * Real.sin (lam * Δx / 2) ^ 3 / (lam ^ 3 * Δx ^ 3) := by
  rw [tripleAvg_of_eigen (fun y ↦ symmInt_sin_mul hlam (Δx / 2) y) x,
    show lam * (Δx / 2) = lam * Δx / 2 by ring]
  field_simp [mul_ne_zero (pow_ne_zero 3 hlam) (pow_ne_zero 3 hΔx)]; ring

/-- Full seven-term printed identity (`eqn:11`) for `tripleAvg Δx` on `expBasis7 lam`. -/
theorem tripleAvg_expBasis7_comb {Δx lam : ℝ} (hΔx : Δx ≠ 0) (hlam : lam ≠ 0)
    (a : Fin 7 → ℝ) (x : ℝ) :
    tripleAvg Δx (fun t ↦ ∑ j : Fin 7, a j * expBasis7 lam j t) x =
      a 0 + a 1 * x + a 2 * (Δx ^ 2 / 4 + x ^ 2) +
        a 3 * (-(4 * Real.exp (lam * x) * Real.sinh (lam * Δx / 2)) / (lam ^ 3 * Δx ^ 3) +
          4 * Real.exp (lam * x) * Real.cosh (lam * Δx) * Real.sinh (lam * Δx / 2) /
            (lam ^ 3 * Δx ^ 3)) +
        a 4 * (Real.exp (lam / 2 * (Δx - 2 * x)) * (-1 + Real.exp (lam * Δx)) /
            (lam ^ 3 * Δx ^ 3) +
          Real.exp (-3 * lam * Δx / 2 - lam * x) * (-1 + Real.exp (lam * Δx)) /
            (lam ^ 3 * Δx ^ 3) -
          4 * Real.exp (-lam * x) * Real.sinh (lam * Δx / 2) / (lam ^ 3 * Δx ^ 3)) +
        a 5 * (8 * Real.cos (lam * x) * Real.sin (lam * Δx / 2) ^ 3 / (lam ^ 3 * Δx ^ 3)) +
        a 6 * (8 * Real.sin (lam * x) * Real.sin (lam * Δx / 2) ^ 3 / (lam ^ 3 * Δx ^ 3)) := by
  rw [tripleAvg_sum Finset.univ (f := fun j t ↦ a j * expBasis7 lam j t)
    fun j _ ↦ continuous_const.mul (continuous_expBasis7 lam j)]
  simp_rw [tripleAvg_smul, Fin.sum_univ_seven]
  rw [show expBasis7 lam 0 = fun _ ↦ (1 : ℝ) from funext (expBasis7_zero lam),
    show expBasis7 lam 1 = id from funext (expBasis7_one lam),
    show expBasis7 lam 2 = (· ^ 2) from funext (expBasis7_two lam),
    show expBasis7 lam 3 = fun t ↦ Real.exp (lam * t) from funext (expBasis7_three lam),
    show expBasis7 lam 4 = fun t ↦ Real.exp (-lam * t) from funext (expBasis7_four lam),
    show expBasis7 lam 5 = fun t ↦ Real.cos (lam * t) from funext (expBasis7_five lam),
    show expBasis7 lam 6 = fun t ↦ Real.sin (lam * t) from funext (expBasis7_six lam),
    tripleAvg_one hΔx x, tripleAvg_id hΔx x, tripleAvg_sq hΔx x,
    tripleAvg_exp_mul_eq_printed_seven hΔx hlam x,
    tripleAvg_exp_neg_mul_eq_printed_seven hΔx hlam x,
    tripleAvg_cos_mul hΔx hlam x, tripleAvg_sin_mul hΔx hlam x]; ring

/-- Full five-term printed identity (`eqn:11b`) for `tripleAvg Δx` on `expBasis5 lam`. -/
theorem tripleAvg_expBasis5_comb {Δx lam : ℝ} (hΔx : Δx ≠ 0) (hlam : lam ≠ 0)
    (a : Fin 5 → ℝ) (x : ℝ) :
    tripleAvg Δx (fun t ↦ ∑ j : Fin 5, a j * expBasis5 lam j t) x =
      a 0 + a 1 * x + a 2 * (Δx ^ 2 / 4 + x ^ 2) +
        a 3 * (Real.exp (-3 * lam * Δx / 2 + x * lam) * (-1 + Real.exp (lam * Δx)) ^ 3 /
          (lam ^ 3 * Δx ^ 3)) +
        a 4 * (Real.exp (-3 * lam * Δx / 2 - lam * x) * (-1 + Real.exp (lam * Δx)) ^ 3 /
          (lam ^ 3 * Δx ^ 3)) := by
  rw [tripleAvg_sum Finset.univ (f := fun j t ↦ a j * expBasis5 lam j t)
    fun j _ ↦ continuous_const.mul (continuous_expBasis5 lam j)]
  simp_rw [tripleAvg_smul, Fin.sum_univ_five]
  rw [show expBasis5 lam 0 = fun _ ↦ (1 : ℝ) from funext (expBasis5_zero lam),
    show expBasis5 lam 1 = id from funext (expBasis5_one lam),
    show expBasis5 lam 2 = (· ^ 2) from funext (expBasis5_two lam),
    show expBasis5 lam 3 = fun t ↦ Real.exp (lam * t) from funext (expBasis5_three lam),
    show expBasis5 lam 4 = fun t ↦ Real.exp (-lam * t) from funext (expBasis5_four lam),
    tripleAvg_one hΔx x, tripleAvg_id hΔx x, tripleAvg_sq hΔx x,
    tripleAvg_exp_mul_eq_printed_five hΔx hlam x,
    tripleAvg_exp_neg_mul_eq_printed_five hΔx hlam x]; ring

end TripleIntegrals

/-! ### 3. Evaluation Matrices, Linear Independence, and Rolle Non-Singularity -/

section NonSingularity

/-- Collocation / evaluation matrix `(basis j (nodes i))_{i, j}` on `n` nodes. -/
def evalMatrix {n : ℕ} (basis : Fin n → ℝ → ℝ) (nodes : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ basis j (nodes i)

theorem evalMatrix_def {n : ℕ} (basis : Fin n → ℝ → ℝ) (nodes : Fin n → ℝ) :
    evalMatrix basis nodes = Matrix.of fun i j ↦ basis j (nodes i) := by rfl

@[simp, grind =] theorem evalMatrix_apply {n : ℕ} (basis : Fin n → ℝ → ℝ) (nodes : Fin n → ℝ)
    (i j : Fin n) : evalMatrix basis nodes i j = basis j (nodes i) := by rfl

/-- Complex collocation / evaluation matrix `(basis j (nodes i))_{i, j}` on `n` real nodes. -/
def cevalMatrix {n : ℕ} (basis : Fin n → ℝ → ℂ) (nodes : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ basis j (nodes i)

theorem cevalMatrix_def {n : ℕ} (basis : Fin n → ℝ → ℂ) (nodes : Fin n → ℝ) :
    cevalMatrix basis nodes = Matrix.of fun i j ↦ basis j (nodes i) := by rfl

@[simp, grind =] theorem cevalMatrix_apply {n : ℕ} (basis : Fin n → ℝ → ℂ) (nodes : Fin n → ℝ)
    (i j : Fin n) : cevalMatrix basis nodes i j = basis j (nodes i) := by rfl

private lemma exists_rolle_roots {n : ℕ} {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    (hzero : ∀ i : Fin (n + 1), g (t i) = 0) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ j : Fin n, r j ∈ Ioo (t j.castSucc) (t j.succ)) ∧
      (∀ j : Fin n, g' (r j) = 0) := by
  have hstep : ∀ j : Fin n, ∃ r ∈ Ioo (t j.castSucc) (t j.succ), g' r = 0 := fun j ↦ by
    have hcont : ContinuousOn g (Icc (t j.castSucc) (t j.succ)) :=
      (show Differentiable ℝ g from fun x ↦ (hg x).differentiableAt).continuous.continuousOn
    obtain ⟨r, hr_mem, hr_deriv⟩ := exists_deriv_eq_zero (ht (Fin.castSucc_lt_succ (i := j)))
      hcont ((hzero j.castSucc).trans (hzero j.succ).symm)
    exact ⟨r, hr_mem, (hg r).deriv ▸ hr_deriv⟩
  choose r hr_mem hr_zero using hstep
  have hr_mono : StrictMono r := fun j₁ j₂ hj ↦
    (hr_mem j₁).2.trans ((ht.monotone (show j₁.1 + 1 ≤ j₂.1 from hj)).trans_lt (hr_mem j₂).1)
  exact ⟨r, hr_mono, hr_mem, hr_zero⟩

private lemma hasDerivAt_expTrig7 (f f' : ℝ → ℝ) (lam a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ)
    (hf : ∀ t, f t = a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * Real.exp (lam * t) +
      a₄ * Real.exp (-lam * t) + a₅ * Real.cos (lam * t) + a₆ * Real.sin (lam * t))
    (hf' : ∀ t, f' t = a₁ + 2 * a₂ * t + a₃ * lam * Real.exp (lam * t) -
      a₄ * lam * Real.exp (-lam * t) - a₅ * lam * Real.sin (lam * t) +
      a₆ * lam * Real.cos (lam * t)) (x : ℝ) : HasDerivAt f (f' x) x := by
  rw [show f = _ from funext hf, hf' x]
  exact ((((((hasDerivAt_const x a₀).add ((hasDerivAt_id x).const_mul a₁)).add
    ((hasDerivAt_pow 2 x).const_mul a₂)).add ((hasDerivAt_exp_mul lam x).const_mul a₃)).add
    ((hasDerivAt_exp_mul (-lam) x).const_mul a₄)).add
    ((hasDerivAt_cos_mul lam x).const_mul a₅)).add
    ((hasDerivAt_sin_mul lam x).const_mul a₆) |>.congr_deriv (by ring)

private lemma coeff_eq_zero_of_expBasis5_roots {lam : ℝ} (hlam : lam ≠ 0) {s : Fin 5 → ℝ}
    (hs : StrictMono s) {c : Fin 5 → ℝ}
    (hzero : ∀ i : Fin 5, (∑ j : Fin 5, c j * expBasis5 lam j (s i)) = 0) : c = 0 := by
  let f₀ : ℝ → ℝ := fun x ↦
    c 0 + c 1 * x + c 2 * x ^ 2 + c 3 * Real.exp (lam * x) + c 4 * Real.exp (-lam * x)
  let f₁ : ℝ → ℝ := fun x ↦
    c 1 + 2 * c 2 * x + c 3 * lam * Real.exp (lam * x) - c 4 * lam * Real.exp (-lam * x)
  let f₂ : ℝ → ℝ := fun x ↦
    2 * c 2 + c 3 * lam ^ 2 * Real.exp (lam * x) + c 4 * lam ^ 2 * Real.exp (-lam * x)
  let f₃ : ℝ → ℝ := fun x ↦
    c 3 * lam ^ 3 * Real.exp (lam * x) - c 4 * lam ^ 3 * Real.exp (-lam * x)
  let g₁ : ℝ → ℝ := fun x ↦ Real.exp (lam * x) * f₃ x
  have hd₀ : ∀ x, HasDerivAt f₀ (f₁ x) x := hasDerivAt_expTrig7 f₀ f₁ lam (c 0) (c 1) (c 2)
    (c 3) (c 4) 0 0 (fun _ ↦ by simp [f₀]) (fun _ ↦ by simp [f₁])
  have hd₁ : ∀ x, HasDerivAt f₁ (f₂ x) x := hasDerivAt_expTrig7 f₁ f₂ lam (c 1) (2 * c 2) 0
    (c 3 * lam) (-c 4 * lam) 0 0 (fun _ ↦ by simp [f₁]; ring) (fun _ ↦ by simp [f₂]; ring)
  have hd₂ : ∀ x, HasDerivAt f₂ (f₃ x) x := hasDerivAt_expTrig7 f₂ f₃ lam (2 * c 2) 0 0
    (c 3 * lam ^ 2) (c 4 * lam ^ 2) 0 0 (fun _ ↦ by simp [f₂]) (fun _ ↦ by simp [f₃]; ring)
  have hg₁_eq : ∀ x, g₁ x = c 3 * lam ^ 3 * Real.exp (2 * lam * x) - c 4 * lam ^ 3 := fun x ↦ by
    simp only [g₁, f₃, mul_sub]
    rw [mul_left_comm (Real.exp (lam * x)) (c 3 * lam ^ 3), ← Real.exp_add,
      mul_left_comm (Real.exp (lam * x)) (c 4 * lam ^ 3), ← Real.exp_add,
      show lam * x + -lam * x = 0 by ring, Real.exp_zero, mul_one,
      show lam * x + lam * x = 2 * lam * x by ring]
  have hd_g₁ : ∀ x, HasDerivAt g₁ (2 * c 3 * lam ^ 4 * Real.exp (2 * lam * x)) x := fun x ↦ by
    rw [show g₁ = fun y ↦ c 3 * lam ^ 3 * Real.exp (2 * lam * y) - c 4 * lam ^ 3 from
      funext hg₁_eq]
    exact (((hasDerivAt_exp_mul (2 * lam) x).const_mul (c 3 * lam ^ 3)).sub
      (hasDerivAt_const x (c 4 * lam ^ 3))).congr_deriv (by ring)
  have hf₀_z : ∀ i : Fin 5, f₀ (s i) = 0 := fun i ↦ by simpa [f₀, Fin.sum_univ_five] using hzero i
  obtain ⟨t₁, ht₁_mono, _, ht₁_z⟩ := exists_rolle_roots hd₀ hs hf₀_z
  obtain ⟨t₂, ht₂_mono, _, ht₂_z⟩ := exists_rolle_roots hd₁ ht₁_mono ht₁_z
  obtain ⟨t₃, ht₃_mono, _, ht₃_z⟩ := exists_rolle_roots hd₂ ht₂_mono ht₂_z
  have hg₁_z : ∀ i : Fin 2, g₁ (t₃ i) = 0 := fun i ↦ by simp [g₁, ht₃_z i]
  obtain ⟨t₄, _, _, ht₄_z⟩ := exists_rolle_roots hd_g₁ ht₃_mono hg₁_z
  have hc3 : c 3 = 0 := by
    have h := (mul_eq_zero.mp (ht₄_z 0)).resolve_right (Real.exp_ne_zero _)
    linarith [(mul_eq_zero.mp h).resolve_right (pow_ne_zero 4 hlam)]
  have hc4 : c 4 = 0 := by
    have h := hg₁_z 0; rw [hg₁_eq, hc3] at h
    simp only [zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
    exact h.resolve_right (pow_ne_zero 3 hlam)
  have hc2 : c 2 = 0 := by
    have h := ht₂_z 0; simp only [f₂, hc3, hc4, zero_mul, add_zero] at h; linarith
  have hc1 : c 1 = 0 := by have h := ht₁_z 0; simpa [f₁, hc2, hc3, hc4] using h
  have hc0 : c 0 = 0 := by have h := hf₀_z 0; simpa [f₀, hc1, hc2, hc3, hc4] using h
  ext j; fin_cases j <;> assumption

/-- Rolle non-singularity for `gamma5`: for `lam ≠ 0` and strictly increasing `s : Fin 5 → ℝ`,
any `f ∈ gamma5 lam` vanishing at `s 0 .. s 4` is identically `0`. -/
theorem gamma5_eq_zero_of_five_roots {lam : ℝ} (hlam : lam ≠ 0) {s : Fin 5 → ℝ}
    (hs : StrictMono s) {f : ℝ → ℝ} (hf : f ∈ gamma5 lam)
    (hzero : ∀ i : Fin 5, f (s i) = 0) : f = 0 := by
  rw [gamma5_def, Submodule.mem_span_range_iff_exists_fun] at hf; obtain ⟨c, rfl⟩ := hf
  have hc : c = 0 := coeff_eq_zero_of_expBasis5_roots hlam hs fun i ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hzero i
  simp [hc]

/-- For any `lam ≠ 0` and strictly increasing five-point stencil `s`, the evaluation matrix of
`expBasis5 lam` at `s` is non-singular. -/
theorem det_evalMatrix_expBasis5_ne_zero {lam : ℝ} (hlam : lam ≠ 0) {s : Fin 5 → ℝ}
    (hs : StrictMono s) : (evalMatrix (expBasis5 lam) s).det ≠ 0 := by
  intro hdet; obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hc0 (coeff_eq_zero_of_expBasis5_roots hlam hs fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, evalMatrix_apply, mul_comm] using congrFun hMc i)

/-- For any `lam ≠ 0`, `expBasis5 lam` is linearly independent over `ℝ`. -/
theorem linearIndependent_expBasis5 {lam : ℝ} (hlam : lam ≠ 0) :
    LinearIndependent ℝ (expBasis5 lam) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hs : StrictMono (fun k : Fin 5 ↦ (k : ℝ)) := fun j₁ j₂ hj ↦ Nat.cast_lt.mpr hj
  exact congrFun (coeff_eq_zero_of_expBasis5_roots hlam hs fun k ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc (k : ℝ)) i

private lemma coeff_eq_zero_of_expBasis7_roots {lam : ℝ} (hlam : lam ≠ 0) {s : Fin 7 → ℝ}
    (hs : StrictMono s) (hspan : |lam| * (s 6 - s 0) ≤ Real.pi) {c : Fin 7 → ℝ}
    (hzero : ∀ i : Fin 7, (∑ j : Fin 7, c j * expBasis7 lam j (s i)) = 0) : c = 0 := by
  let p₀ : ℝ → ℝ := fun x ↦ c 0 + c 1 * x + c 2 * x ^ 2 + c 3 * Real.exp (lam * x) +
    c 4 * Real.exp (-lam * x) + c 5 * Real.cos (lam * x) + c 6 * Real.sin (lam * x)
  let p₁ : ℝ → ℝ := fun x ↦ c 1 + 2 * c 2 * x + c 3 * lam * Real.exp (lam * x) -
    c 4 * lam * Real.exp (-lam * x) - c 5 * lam * Real.sin (lam * x) +
    c 6 * lam * Real.cos (lam * x)
  let p₂ : ℝ → ℝ := fun x ↦ 2 * c 2 + c 3 * lam ^ 2 * Real.exp (lam * x) +
    c 4 * lam ^ 2 * Real.exp (-lam * x) - c 5 * lam ^ 2 * Real.cos (lam * x) -
    c 6 * lam ^ 2 * Real.sin (lam * x)
  let p₃ : ℝ → ℝ := fun x ↦ c 3 * lam ^ 3 * Real.exp (lam * x) -
    c 4 * lam ^ 3 * Real.exp (-lam * x) + c 5 * lam ^ 3 * Real.sin (lam * x) -
    c 6 * lam ^ 3 * Real.cos (lam * x)
  let u₁ : ℝ → ℝ := fun x ↦ 2 * c 4 * lam ^ 4 * Real.exp (-lam * x) +
    c 5 * lam ^ 4 * (Real.cos (lam * x) - Real.sin (lam * x)) +
    c 6 * lam ^ 4 * (Real.sin (lam * x) + Real.cos (lam * x))
  let u₂ : ℝ → ℝ := fun x ↦ -2 * lam ^ 5 * (c 5 * Real.sin (lam * x) - c 6 * Real.cos (lam * x))
  have hd₀ : ∀ x, HasDerivAt p₀ (p₁ x) x := hasDerivAt_expTrig7 p₀ p₁ lam (c 0) (c 1) (c 2)
    (c 3) (c 4) (c 5) (c 6) (fun _ ↦ by simp [p₀]) (fun _ ↦ by simp [p₁])
  have hd₁ : ∀ x, HasDerivAt p₁ (p₂ x) x := hasDerivAt_expTrig7 p₁ p₂ lam (c 1) (2 * c 2) 0
    (c 3 * lam) (-c 4 * lam) (c 6 * lam) (-c 5 * lam) (fun _ ↦ by simp [p₁]; ring)
    (fun _ ↦ by simp [p₂]; ring)
  have hd₂ : ∀ x, HasDerivAt p₂ (p₃ x) x := hasDerivAt_expTrig7 p₂ p₃ lam (2 * c 2) 0 0
    (c 3 * lam ^ 2) (c 4 * lam ^ 2) (-c 5 * lam ^ 2) (-c 6 * lam ^ 2)
    (fun _ ↦ by simp [p₂]; ring) (fun _ ↦ by simp [p₃]; ring)
  have hd_q₁ : ∀ x, HasDerivAt (fun y ↦ Real.exp (-lam * y) * p₃ y)
      (Real.exp (-lam * x) * u₁ x) x := fun x ↦ by
    let dp₃ : ℝ → ℝ := fun t ↦ c 3 * lam ^ 4 * Real.exp (lam * t) +
      c 4 * lam ^ 4 * Real.exp (-lam * t) + c 5 * lam ^ 4 * Real.cos (lam * t) +
      c 6 * lam ^ 4 * Real.sin (lam * t)
    have hdp₃ := hasDerivAt_expTrig7 p₃ dp₃ lam 0 0 0 (c 3 * lam ^ 3) (-c 4 * lam ^ 3)
      (-c 6 * lam ^ 3) (c 5 * lam ^ 3) (fun _ ↦ by simp [p₃]; ring)
      (fun _ ↦ by simp [dp₃]; ring) x
    exact ((hasDerivAt_exp_mul (-lam) x).mul hdp₃).congr_deriv (by simp only [p₃, dp₃, u₁]; ring)
  have hd_q₂ : ∀ x, HasDerivAt (fun y ↦ Real.exp (lam * y) * u₁ y)
      (Real.exp (lam * x) * u₂ x) x := fun x ↦ by
    let du₁ : ℝ → ℝ := fun t ↦ -2 * c 4 * lam ^ 5 * Real.exp (-lam * t) -
      (c 5 + c 6) * lam ^ 5 * Real.sin (lam * t) + (c 6 - c 5) * lam ^ 5 * Real.cos (lam * t)
    have hdu₁ := hasDerivAt_expTrig7 u₁ du₁ lam 0 0 0 0 (2 * c 4 * lam ^ 4)
      ((c 5 + c 6) * lam ^ 4) ((c 6 - c 5) * lam ^ 4) (fun _ ↦ by simp [u₁]; ring)
      (fun _ ↦ by simp [du₁]; ring) x
    exact ((hasDerivAt_exp_mul lam x).mul hdu₁).congr_deriv (by simp only [u₁, du₁, u₂]; ring)
  have hp₀_z : ∀ i : Fin 7, p₀ (s i) = 0 := fun i ↦ by simpa [p₀, Fin.sum_univ_seven] using hzero i
  obtain ⟨t₁, ht₁_mono, ht₁_mem, ht₁_z⟩ := exists_rolle_roots hd₀ hs hp₀_z
  obtain ⟨t₂, ht₂_mono, ht₂_mem, ht₂_z⟩ := exists_rolle_roots hd₁ ht₁_mono ht₁_z
  obtain ⟨t₃, ht₃_mono, ht₃_mem, ht₃_z⟩ := exists_rolle_roots hd₂ ht₂_mono ht₂_z
  obtain ⟨t₄, ht₄_mono, ht₄_mem, hq₁'_z⟩ := exists_rolle_roots hd_q₁ ht₃_mono
    fun i ↦ by simp [ht₃_z i]
  have hu₁_z : ∀ i : Fin 3, u₁ (t₄ i) = 0 :=
    fun i ↦ (mul_eq_zero.mp (hq₁'_z i)).resolve_left (Real.exp_ne_zero _)
  obtain ⟨r, hr_mono, hr_mem, hq₂'_z⟩ := exists_rolle_roots hd_q₂ ht₄_mono
    fun i ↦ by simp [hu₁_z i]
  have hu₂_z : ∀ i : Fin 2, u₂ (r i) = 0 :=
    fun i ↦ (mul_eq_zero.mp (hq₂'_z i)).resolve_left (Real.exp_ne_zero _)
  have hdiff_pos : 0 < r 1 - r 0 := sub_pos.mpr (hr_mono (by decide : (0 : Fin 2) < 1))
  have hdiff_lt : r 1 - r 0 < s 6 - s 0 := sub_lt_sub
    ((hr_mem 1).2.trans <| (ht₄_mem 2).2.trans <| (ht₃_mem 3).2.trans <|
      (ht₂_mem 4).2.trans (ht₁_mem 5).2)
    ((ht₁_mem 0).1.trans <| (ht₂_mem 0).1.trans <| (ht₃_mem 0).1.trans <|
      (ht₄_mem 0).1.trans (hr_mem 0).1)
  have hsin_ne : Real.sin (lam * (r 1 - r 0)) ≠ 0 := by
    have habs_lt : |lam * (r 1 - r 0)| < Real.pi := by
      rw [abs_mul, abs_of_pos hdiff_pos]
      exact (mul_lt_mul_of_pos_left hdiff_lt (abs_pos.mpr hlam)).trans_le hspan
    have hbounds := abs_lt.mp habs_lt
    rw [ne_eq, Real.sin_eq_zero_iff_of_lt_of_lt hbounds.1 hbounds.2]
    exact mul_ne_zero hlam hdiff_pos.ne'
  have htrig₀ : c 5 * Real.sin (lam * r 0) - c 6 * Real.cos (lam * r 0) = 0 :=
    (mul_eq_zero.mp (hu₂_z 0)).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 5 hlam))
  have htrig₁ : c 5 * Real.sin (lam * r 1) - c 6 * Real.cos (lam * r 1) = 0 :=
    (mul_eq_zero.mp (hu₂_z 1)).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 5 hlam))
  have hc5 : c 5 = 0 := by
    have hdet : -c 5 * Real.sin (lam * (r 1 - r 0)) = 0 := by
      rw [mul_sub, Real.sin_sub]
      linear_combination Real.cos (lam * r 1) * htrig₀ - Real.cos (lam * r 0) * htrig₁
    linarith [(mul_eq_zero.mp hdet).resolve_right hsin_ne]
  have hc6 : c 6 = 0 := by
    have hdet : c 6 * Real.sin (lam * (r 1 - r 0)) = 0 := by
      rw [mul_sub, Real.sin_sub]
      linear_combination Real.sin (lam * r 0) * htrig₁ - Real.sin (lam * r 1) * htrig₀
    exact (mul_eq_zero.mp hdet).resolve_right hsin_ne
  have hc_rest : (fun j : Fin 5 ↦ c (j.castAdd 2)) = 0 := by
    refine coeff_eq_zero_of_expBasis5_roots hlam (fun i₁ i₂ h ↦ hs (show i₁.castAdd 2 <
        i₂.castAdd 2 from h)) fun i ↦ ?_
    have hi := hzero (i.castAdd 2)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hi
    have hcast : ∀ j : Fin 5, j.castSucc.castSucc = j.castAdd 2 := fun _ ↦ rfl
    simpa [hc5, hc6, hcast, expBasis7_castAdd lam] using hi
  ext j; fin_cases j
  · exact congrFun hc_rest 0
  · exact congrFun hc_rest 1
  · exact congrFun hc_rest 2
  · exact congrFun hc_rest 3
  · exact congrFun hc_rest 4
  · exact hc5
  · exact hc6

/-- Rolle + sinusoid non-singularity for `gamma7`: for `lam ≠ 0`, strictly increasing
`s : Fin 7 → ℝ`, and `|lam| * (s 6 - s 0) ≤ Real.pi`, any `f ∈ gamma7 lam` vanishing at
`s 0 .. s 6` is identically `0`. -/
theorem gamma7_eq_zero_of_seven_roots {lam : ℝ} (hlam : lam ≠ 0) {s : Fin 7 → ℝ}
    (hs : StrictMono s) (hspan : |lam| * (s 6 - s 0) ≤ Real.pi) {f : ℝ → ℝ}
    (hf : f ∈ gamma7 lam) (hzero : ∀ i : Fin 7, f (s i) = 0) : f = 0 := by
  rw [gamma7_def, Submodule.mem_span_range_iff_exists_fun] at hf; obtain ⟨c, rfl⟩ := hf
  have hc : c = 0 := coeff_eq_zero_of_expBasis7_roots hlam hs hspan fun i ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hzero i
  simp [hc]

/-- For any `lam ≠ 0` and strictly increasing seven-point stencil `s` satisfying
`|lam| * (s 6 - s 0) ≤ Real.pi`, the evaluation matrix of `expBasis7 lam` at `s` is non-singular.
-/
theorem det_evalMatrix_expBasis7_ne_zero {lam : ℝ} (hlam : lam ≠ 0) {s : Fin 7 → ℝ}
    (hs : StrictMono s) (hspan : |lam| * (s 6 - s 0) ≤ Real.pi) :
    (evalMatrix (expBasis7 lam) s).det ≠ 0 := by
  intro hdet; obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hc0 (coeff_eq_zero_of_expBasis7_roots hlam hs hspan fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, evalMatrix_apply, mul_comm] using congrFun hMc i)

/-- For any `lam ≠ 0`, `expBasis7 lam` is linearly independent over `ℝ`. -/
theorem linearIndependent_expBasis7 {lam : ℝ} (hlam : lam ≠ 0) :
    LinearIndependent ℝ (expBasis7 lam) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  let δ : ℝ := Real.pi / (6 * (|lam| + 1))
  have hδ_pos : 0 < δ := div_pos Real.pi_pos (by positivity)
  let s : Fin 7 → ℝ := fun k ↦ (k.1 : ℝ) * δ
  have hs : StrictMono s := fun j₁ j₂ hj ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hj) hδ_pos
  have hspan : |lam| * (s 6 - s 0) ≤ Real.pi := by
    have h6 : ((6 : Fin 7).1 : ℝ) = 6 := by norm_num
    have hdiff : s 6 - s 0 = Real.pi / (|lam| + 1) := by
      simp only [s, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero, h6, δ]; field_simp
    rw [hdiff, mul_div_assoc']
    have hle : |lam| ≤ |lam| + 1 := le_add_of_nonneg_right zero_le_one
    calc |lam| * Real.pi / (|lam| + 1) ≤ (|lam| + 1) * Real.pi / (|lam| + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle Real.pi_pos.le) (by positivity)
      _ = Real.pi := by field_simp [show |lam| + 1 ≠ 0 by positivity]
  exact congrFun (coeff_eq_zero_of_expBasis7_roots hlam hs hspan fun k ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc (s k)) i

end NonSingularity

/-! ### 4. Erratum 1 Disproofs -/

section Errata

/-- Erratum 1 counterexample (`lam = 0`, 5-point space): at `lam = 0`, the evaluation matrix of
`expBasis5 0` on any five-point stencil `s` is singular. -/
theorem det_evalMatrix_expBasis5_zero_of_lam_zero (s : Fin 5 → ℝ) :
    (evalMatrix (expBasis5 0) s).det = 0 := by
  refine Matrix.det_zero_of_column_eq (by decide : (0 : Fin 5) ≠ 3) fun i ↦ ?_
  simp [evalMatrix_apply]

/-- Erratum 1 counterexample (`lam = 0`, 7-point space): at `lam = 0`, the evaluation matrix of
`expBasis7 0` on any seven-point stencil `s` is singular. -/
theorem det_evalMatrix_expBasis7_zero_of_lam_zero (s : Fin 7 → ℝ) :
    (evalMatrix (expBasis7 0) s).det = 0 := by
  refine Matrix.det_zero_of_column_eq (by decide : (0 : Fin 7) ≠ 3) fun i ↦ ?_
  simp [evalMatrix_apply]

/-- Erratum 1 counterexample (7-point real space without span bound): at `lam = Real.pi` and the
uniform strictly increasing stencil `s i = (i : ℝ) - 2`, the evaluation matrix of `expBasis7` is
singular because `sin (Real.pi * s i) = 0` at every node. -/
theorem det_evalMatrix_expBasis7_zero_of_sin_vanish :
    let s : Fin 7 → ℝ := fun i ↦ (i : ℝ) - 2
    StrictMono s ∧ (evalMatrix (expBasis7 Real.pi) s).det = 0 := by
  dsimp only; refine ⟨fun i j hij ↦ sub_lt_sub_right (Nat.cast_lt.mpr hij) 2, ?_⟩
  refine Matrix.det_eq_zero_of_column_eq_zero 6 fun i ↦ ?_
  simp only [evalMatrix_apply, expBasis7_six]
  rw [show Real.pi * ((i : ℝ) - 2) = (((i : ℤ) - 2 : ℤ) : ℝ) * Real.pi by push_cast; ring]
  exact Real.sin_int_mul_pi ((i : ℤ) - 2)

/-- Erratum 1 counterexample (5-point complex space at purely imaginary `lam = Complex.I`): on the
uniform strictly increasing stencil `s i = ((i : ℝ) - 2) * (2 * Real.pi)`, the complex evaluation
matrix of `cexpBasis5 Complex.I` is singular because `exp (I * s i) = 1` at every node. -/
theorem det_evalMatrix_cexpBasis5_zero_of_imaginary_period :
    let s : Fin 5 → ℝ := fun i ↦ ((i : ℝ) - 2) * (2 * Real.pi)
    StrictMono s ∧ (cevalMatrix (cexpBasis5 Complex.I) s).det = 0 := by
  dsimp only
  refine ⟨fun i j hij ↦ mul_lt_mul_of_pos_right
      (sub_lt_sub_right (Nat.cast_lt.mpr hij) 2) Real.two_pi_pos, ?_⟩
  refine Matrix.det_zero_of_column_eq (by decide : (0 : Fin 5) ≠ 3) fun i ↦ ?_
  simp only [cevalMatrix_apply, cexpBasis5_zero, cexpBasis5_three]
  rw [show Complex.I * (((((i : ℝ) - 2) * (2 * Real.pi) : ℝ) : ℂ)) =
      (((i : ℤ) - 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact (Complex.exp_int_mul_two_pi_mul_I ((i : ℤ) - 2)).symm

end Errata

end Papers.arxiv_2309_09926
