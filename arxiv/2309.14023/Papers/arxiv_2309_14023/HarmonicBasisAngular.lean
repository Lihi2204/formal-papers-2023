module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Cioslowski, Oliver M. Brown, Tomasz
   Maciazek, "Natural orbitals and their occupation numbers for free anyons in the magnetic
   gauge", arXiv:2309.14023 (v1), https://arxiv.org/abs/2309.14023v1, DOI:
   https://doi.org/10.1103/PhysRevA.109.023316. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Ferrers.CutHypergeometric
public import Papers.arxiv_2309_14023.CorrelationsAndBasis
public import Papers.arxiv_2309_14023.RadialFredholm

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# General-`l` Harmonic Oscillator Orthonormality and Lower-Cut Angular Kernel

Formalization of the general-angular-momentum `κ`-scaled harmonic oscillator eigenbasis
orthonormality (Eq. (39)), polar angular factorization, and lower-cut Gauss hypergeometric
representation of the relative-angle kernel `K_α(ξ)` (Section 4, lines 384–387) from
Cioslowski, Brown, and Maciążek, *Natural orbitals and their occupation numbers for free anyons
in the magnetic gauge* (`arXiv:2309.14023v1`).

## Main declarations

* `Papers.arxiv_2309_14023.integral_conj_hoBasisOrbital_mul`: `L²(ℂ)` orthonormality of
  `hoBasisOrbital` across all `(m, l)` sectors (`\kappa > 0`).
* `Papers.arxiv_2309_14023.hypergeomAngularG_polar_eq_angularKernel`: polar factorization
  `\pi G_\alpha(r \cos \xi, r \sin \xi) = r^\alpha K_\alpha(\xi)`.
* `Papers.arxiv_2309_14023.angularKernel_eq_ordinaryHypergeometric`: closed hypergeometric
  formula `K_\alpha(\xi) = 2 \pi (1 + \sin(2\xi))^{\alpha/2} {}_2F_1(1/2, -\alpha/2; 1; ...)`.
* `Papers.arxiv_2309_14023.angularKernel_eq_cutHypergeom_im`: lower-cut continuation limit
  for `K_\alpha(\xi)` in terms of `Complex.ordinaryHypergeometricCut` at `w - i \varepsilon` as
  `\varepsilon \to 0^+`.
-/

namespace Papers.arxiv_2309_14023

open scoped Real ComplexConjugate Topology
open MeasureTheory Set Filter PaperLib

public section

/-! ### General-`l` Harmonic Oscillator Orthonormality (Eq. (39)) -/

private theorem integral_Ioi_mul_comp_sq {κ : ℝ} (hκ : 0 < κ) (g : ℝ → ℝ) :
    (2 * κ ^ 2) * ∫ r in Set.Ioi (0 : ℝ), r * g (κ ^ 2 * r ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), g x := by
  have h1 := MeasureTheory.integral_comp_rpow_Ioi_of_pos (g := fun y ↦ g (κ ^ 2 * y)) zero_lt_two
  have h2 := MeasureTheory.integral_comp_mul_left_Ioi g 0 (sq_pos_of_pos hκ)
  simp only [Real.rpow_two, smul_eq_mul, mul_zero] at h1 h2
  have h1' : (∫ x in Set.Ioi (0 : ℝ), (2 * x) * g (κ ^ 2 * x ^ 2)) =
      ∫ y in Set.Ioi (0 : ℝ), g (κ ^ 2 * y) := by convert h1 using 3 with x; norm_num
  calc (2 * κ ^ 2) * ∫ r in Set.Ioi (0 : ℝ), r * g (κ ^ 2 * r ^ 2)
      = κ ^ 2 * ∫ r in Set.Ioi (0 : ℝ), (2 * r) * g (κ ^ 2 * r ^ 2) := by
          rw [← integral_const_mul, ← integral_const_mul]; congr 1 with r; ring
    _ = κ ^ 2 * ((κ ^ 2)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g x) := by rw [h1', h2]
    _ = ∫ x in Set.Ioi (0 : ℝ), g x := by field_simp [(sq_pos_of_pos hκ).ne']

/-- Exact `L²(ℂ)` orthonormality of the `κ`-scaled 2D harmonic oscillator eigenbasis across all
angular momentum sectors `l₁, l₂ : ℤ` and radial quantum numbers `m₁, m₂ : ℕ` (Eq. (39)). -/
theorem integral_conj_hoBasisOrbital_mul {κ : ℝ} (hκ : 0 < κ) (l₁ l₂ : ℤ) (m₁ m₂ : ℕ) :
    (∫ z : ℂ, starRingEnd ℂ (hoBasisOrbital κ m₁ l₁ z) * hoBasisOrbital κ m₂ l₂ z) =
      if l₁ = l₂ ∧ m₁ = m₂ then 1 else 0 := by
  let ψ : ℕ → ℤ → ℝ → ℝ := fun m l r ↦
    hoBasisNormConst κ m l * (κ * r) ^ l.natAbs *
      (Polynomial.genLaguerre ℝ (l.natAbs : ℝ) m).eval (κ ^ 2 * r ^ 2) *
      Real.exp (-(κ ^ 2 - 1) * r ^ 2 / 2)
  have hsec : ∀ m l z, hoBasisOrbital κ m l z = sectorOrbital l (fun r ↦ (ψ m l r : ℂ)) z := by
    intro m l z
    rw [hoBasisOrbital_apply, sectorOrbital_apply]
    dsimp only [ψ]
    have hexp : Real.exp (-(κ ^ 2 - 1) * ‖z‖ ^ 2 / 2) * Real.exp (-‖z‖ ^ 2 / 2) =
        Real.exp (-κ ^ 2 * ‖z‖ ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have harg : Complex.exp (Complex.I * (Complex.arg z : ℂ) * (l : ℂ)) =
        Complex.exp (Complex.I * (l : ℂ) * (Complex.arg z : ℂ)) := by congr 1; ring
    rw [harg, ← hexp]
    simp only [Complex.ofReal_mul]
    ring
  simp_rw [hsec]
  rw [sectorOrbital_inner_eq_radial l₁ l₂ (ψ m₁ l₁) (ψ m₂ l₂)]
  by_cases hl : l₁ = l₂
  · subst hl
    simp only [true_and, ↓reduceIte]
    let a : ℕ := l₁.natAbs
    let g : ℝ → ℝ := fun x ↦
      (Polynomial.genLaguerre ℝ (a : ℝ) m₁).eval x *
        (Polynomial.genLaguerre ℝ (a : ℝ) m₂).eval x * (x ^ (a : ℝ) * Real.exp (-x))
    have hcongr : EqOn (fun r : ℝ ↦ r * ψ m₁ l₁ r * ψ m₂ l₁ r * Real.exp (-r ^ 2))
        (fun r : ℝ ↦ (hoBasisNormConst κ m₁ l₁ * hoBasisNormConst κ m₂ l₁) *
          (r * g (κ ^ 2 * r ^ 2))) (Ioi (0 : ℝ)) := by
      intro r _
      dsimp only [ψ, g, a]
      have hkr_sq : (κ * r) ^ l₁.natAbs * (κ * r) ^ l₁.natAbs =
          (κ ^ 2 * r ^ 2) ^ (l₁.natAbs : ℝ) := by
        rw [← mul_pow, show κ * r * (κ * r) = κ ^ 2 * r ^ 2 by ring, Real.rpow_natCast]
      have hexp : Real.exp (-(κ ^ 2 - 1) * r ^ 2 / 2) *
          Real.exp (-(κ ^ 2 - 1) * r ^ 2 / 2) * Real.exp (-r ^ 2) =
          Real.exp (-(κ ^ 2 * r ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc r * (hoBasisNormConst κ m₁ l₁ * (κ * r) ^ l₁.natAbs *
              (Polynomial.genLaguerre ℝ (l₁.natAbs : ℝ) m₁).eval (κ ^ 2 * r ^ 2) *
              Real.exp (-(κ ^ 2 - 1) * r ^ 2 / 2)) *
            (hoBasisNormConst κ m₂ l₁ * (κ * r) ^ l₁.natAbs *
              (Polynomial.genLaguerre ℝ (l₁.natAbs : ℝ) m₂).eval (κ ^ 2 * r ^ 2) *
              Real.exp (-(κ ^ 2 - 1) * r ^ 2 / 2)) * Real.exp (-r ^ 2)
          = (hoBasisNormConst κ m₁ l₁ * hoBasisNormConst κ m₂ l₁) * r *
              ((Polynomial.genLaguerre ℝ (l₁.natAbs : ℝ) m₁).eval (κ ^ 2 * r ^ 2) *
                (Polynomial.genLaguerre ℝ (l₁.natAbs : ℝ) m₂).eval (κ ^ 2 * r ^ 2)) *
              (((κ * r) ^ l₁.natAbs * (κ * r) ^ l₁.natAbs) *
                (Real.exp (-(κ ^ 2 - 1) * r ^ 2 / 2) *
                  Real.exp (-(κ ^ 2 - 1) * r ^ 2 / 2) * Real.exp (-r ^ 2))) := by ring
        _ = _ := by rw [hkr_sq, hexp]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    set Irad : ℝ := ∫ r in Ioi (0 : ℝ), r * g (κ ^ 2 * r ^ 2)
    have hfac : 2 * Real.pi * ((hoBasisNormConst κ m₁ l₁ * hoBasisNormConst κ m₂ l₁) * Irad) =
        (hoBasisNormConst κ m₁ l₁ * hoBasisNormConst κ m₂ l₁ * Real.pi / κ ^ 2) *
          ((2 * κ ^ 2) * Irad) := by
      field_simp [hκ.ne']
    rw [hfac]
    change ((hoBasisNormConst κ m₁ l₁ * hoBasisNormConst κ m₂ l₁ * Real.pi / κ ^ 2 *
        ((2 * κ ^ 2) * ∫ r in Ioi (0 : ℝ), r * g (κ ^ 2 * r ^ 2)) : ℝ) : ℂ) = _
    rw [integral_Ioi_mul_comp_sq hκ g]
    have hlag := Polynomial.integral_genLaguerre_mul (α := (a : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) a]) m₁ m₂
    change (∫ x in Ioi (0 : ℝ), g x) = _ at hlag
    rw [hlag]
    by_cases hm : m₁ = m₂
    · subst hm
      simp only [↓reduceIte]
      have hsq : hoBasisNormConst κ m₁ l₁ * hoBasisNormConst κ m₁ l₁ =
          κ ^ 2 * ((m₁.factorial : ℝ) / (Real.pi * ((m₁ + l₁.natAbs).factorial : ℝ))) := by
        rw [hoBasisNormConst_apply]
        have hnn : 0 ≤ (m₁.factorial : ℝ) / (Real.pi * ((m₁ + l₁.natAbs).factorial : ℝ)) := by
          positivity
        calc (κ * Real.sqrt ((m₁.factorial : ℝ) / (Real.pi * ((m₁ + l₁.natAbs).factorial : ℝ)))) *
              (κ * Real.sqrt ((m₁.factorial : ℝ) / (Real.pi * ((m₁ + l₁.natAbs).factorial : ℝ))))
            = κ ^ 2 * (Real.sqrt ((m₁.factorial : ℝ) /
                (Real.pi * ((m₁ + l₁.natAbs).factorial : ℝ))) *
              Real.sqrt ((m₁.factorial : ℝ) /
                (Real.pi * ((m₁ + l₁.natAbs).factorial : ℝ)))) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hnn]
      have hgam : Real.Gamma ((a : ℝ) + (m₁ : ℝ) + 1) = ((m₁ + a).factorial : ℝ) := by
        rw [show (a : ℝ) + (m₁ : ℝ) + 1 = ((m₁ + a : ℕ) : ℝ) + 1 by push_cast; ring,
          Real.Gamma_nat_eq_factorial]
      have hmf : (m₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.factorial_ne_zero
      have hmaf : ((m₁ + a).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (m₁ + a).factorial_ne_zero
      rw [hsq, hgam]
      change (((κ ^ 2 * ((m₁.factorial : ℝ) / (Real.pi * ((m₁ + a).factorial : ℝ))) *
        Real.pi / κ ^ 2) * (((m₁ + a).factorial : ℝ) / (m₁.factorial : ℝ)) : ℝ) : ℂ) = 1
      rw [show (κ ^ 2 * ((m₁.factorial : ℝ) / (Real.pi * ((m₁ + a).factorial : ℝ))) *
          Real.pi / κ ^ 2) * (((m₁ + a).factorial : ℝ) / (m₁.factorial : ℝ)) = 1 by
        field_simp [hκ.ne', Real.pi_ne_zero, hmf, hmaf]]
      exact Complex.ofReal_one
    · simp [hm]
  · simp [hl]

/-! ### Polar Angular Factorization (Eq. (41)) -/

private lemma cos_sin_pos_and_ne_of_Ioo {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hne : ξ ≠ Real.pi / 4) :
    0 < Real.cos ξ ∧ 0 < Real.sin ξ ∧ Real.cos ξ ≠ Real.sin ξ := by
  have hcos : 0 < Real.cos ξ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hξ.1, Real.pi_pos], hξ.2⟩
  have hsin : 0 < Real.sin ξ := Real.sin_pos_of_mem_Ioo ⟨hξ.1, by linarith [hξ.2, Real.pi_pos]⟩
  refine ⟨hcos, hsin, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs := Real.strictMonoOn_sin
      (⟨by linarith [hξ.1, Real.pi_pos], hξ.2.le⟩ :
        ξ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
      (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
        Real.pi / 4 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) hlt
    have hc := Real.strictAntiOn_cos ⟨hξ.1.le, by linarith [hξ.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
    rw [Real.sin_pi_div_four] at hs
    rw [Real.cos_pi_div_four] at hc
    linarith
  · have hs := Real.strictMonoOn_sin
      (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
        Real.pi / 4 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
      (⟨by linarith [hξ.1, Real.pi_pos], hξ.2.le⟩ :
        ξ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) hgt
    have hc := Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨hξ.1.le, by linarith [hξ.2, Real.pi_pos]⟩ hgt
    rw [Real.sin_pi_div_four] at hs
    rw [Real.cos_pi_div_four] at hc
    linarith

/-- Polar factorization of the hypergeometric angular kernel `G_\alpha(r \cos \xi, r \sin \xi)`
into `r^\alpha K_\alpha(\xi) / \pi` for `r > 0` and `\xi \in (0, \pi/2) \setminus \{\pi/4\}`. -/
theorem hypergeomAngularG_polar_eq_angularKernel {α r ξ : ℝ} (hr : 0 < r)
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) (hne : ξ ≠ Real.pi / 4) :
    Real.pi * hypergeomAngularG α (r * Real.cos ξ) (r * Real.sin ξ) =
      r ^ α * angularKernel α ξ := by
  obtain ⟨hcos, hsin, hne_cs⟩ := cos_sin_pos_and_ne_of_Ioo hξ hne
  have hr1 : 0 < r * Real.cos ξ := mul_pos hr hcos
  have hr2 : 0 < r * Real.sin ξ := mul_pos hr hsin
  have hne' : r * Real.cos ξ ≠ r * Real.sin ξ := fun h ↦ hne_cs (mul_left_cancel₀ hr.ne' h)
  rw [← integral_rpow_cos_eq_pi_mul_hypergeomAngularG (β := α) hr1 hr2 hne',
    angularKernel_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have htrig : (r * Real.cos ξ) ^ 2 + (r * Real.sin ξ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq ξ
  have hcross : 2 * (r * Real.cos ξ) * (r * Real.sin ξ) = r ^ 2 * Real.sin (2 * ξ) := by
    rw [Real.sin_two_mul]; ring
  have hnn : 0 ≤ 1 - Real.sin (2 * ξ) * Real.cos θ := by
    nlinarith [Real.sin_le_one (2 * ξ), Real.neg_one_le_sin (2 * ξ),
      Real.cos_le_one θ, Real.neg_one_le_cos θ]
  rw [htrig, hcross, show r ^ 2 - r ^ 2 * Real.sin (2 * ξ) * Real.cos θ =
      r ^ 2 * (1 - Real.sin (2 * ξ) * Real.cos θ) by ring,
    Real.mul_rpow (sq_nonneg r) hnn, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  congr 2; norm_num; ring

/-- Hypergeometric evaluation of the relative-angle kernel `K_\alpha(\xi)` on
`(0, \pi/2) \setminus \{\pi/4\}`. -/
theorem angularKernel_eq_ordinaryHypergeometric {α ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) (hne : ξ ≠ Real.pi / 4) :
    angularKernel α ξ =
      2 * Real.pi * (1 + Real.sin (2 * ξ)) ^ (α / 2) *
        ordinaryHypergeometric (1 / 2 : ℝ) (-α / 2) 1
          (2 * Real.sin (2 * ξ) / (1 + Real.sin (2 * ξ))) := by
  obtain ⟨hcos, hsin, hne_cs⟩ := cos_sin_pos_and_ne_of_Ioo hξ hne
  have hpol := hypergeomAngularG_polar_eq_angularKernel (α := α) zero_lt_one hξ hne
  simp only [one_mul, Real.one_rpow] at hpol
  have hG2 := hypergeomAngularG_eq_two_mul_tilde (β := α) hcos hsin hne_cs
  have hG1 := hypergeomAngularG_apply α (Real.cos ξ) (Real.sin ξ)
  have hG_eq : hypergeomAngularG α (Real.cos ξ) (Real.sin ξ) =
      2 * ((Real.cos ξ + Real.sin ξ) ^ α *
        hypergeom2F1Real (1 / 2) (-α / 2) 1
          (4 * Real.cos ξ * Real.sin ξ / (Real.cos ξ + Real.sin ξ) ^ 2)) := by linarith
  have harg_nn : 0 ≤ 4 * Real.cos ξ * Real.sin ξ / (Real.cos ξ + Real.sin ξ) ^ 2 := by positivity
  have hsum_sq : (Real.cos ξ + Real.sin ξ) ^ 2 = 1 + Real.sin (2 * ξ) := by
    rw [add_sq, Real.sin_two_mul]
    linarith [Real.cos_sq_add_sin_sq ξ]
  have hrpow : (Real.cos ξ + Real.sin ξ) ^ α = (1 + Real.sin (2 * ξ)) ^ (α / 2) := by
    rw [← hsum_sq, ← Real.rpow_natCast (Real.cos ξ + Real.sin ξ) 2,
      ← Real.rpow_mul (add_pos hcos hsin).le]
    congr 1; norm_num; ring
  have harg_eq : 4 * Real.cos ξ * Real.sin ξ / (Real.cos ξ + Real.sin ξ) ^ 2 =
      2 * Real.sin (2 * ξ) / (1 + Real.sin (2 * ξ)) := by
    simp_rw [hsum_sq, Real.sin_two_mul]; ring
  rw [← hpol, hG_eq, hypergeom2F1Real_apply,
    ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr harg_nn h).elim, hrpow, harg_eq]
  ring

/-! ### Lower-Cut Hypergeometric Formula for `K_α(ξ)` (Section 4, lines 384–387) -/

private lemma trig_cutHypergeom_setup {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hne : ξ ≠ Real.pi / 4) :
    let S := Real.sin (2 * ξ)
    let C := Real.cos (2 * ξ)
    let w := ((1 + S) / C) ^ 2
    0 < S ∧ S < 1 ∧ C ≠ 0 ∧ w = (1 + S) / (1 - S) ∧ 1 < w ∧
      (w - 1) / (1 + (w - 1)) = 2 * S / (1 + S) ∧
      (1 + (w - 1)) ^ (-(1 / 2 : ℝ)) = |C| / (1 + S) := by
  have h2ξ : 2 * ξ ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hS_pos : 0 < Real.sin (2 * ξ) := Real.sin_pos_of_pos_of_lt_pi h2ξ.1 h2ξ.2
  have hC_ne : Real.cos (2 * ξ) ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [h2ξ.1, Real.pi_pos], by linarith⟩).ne'
    · have hlt_pi := Real.strictAntiOn_cos
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith [h2ξ.1], h2ξ.2.le⟩
        (by linarith : Real.pi / 2 < 2 * ξ)
      rw [Real.cos_pi_div_two] at hlt_pi
      exact hlt_pi.ne
  have hC_sq : Real.cos (2 * ξ) ^ 2 = (1 - Real.sin (2 * ξ)) * (1 + Real.sin (2 * ξ)) := by
    rw [show (1 - Real.sin (2 * ξ)) * (1 + Real.sin (2 * ξ)) = 1 - Real.sin (2 * ξ) ^ 2 by ring]
    linarith [Real.sin_sq_add_cos_sq (2 * ξ)]
  have hS_sq : Real.sin (2 * ξ) ^ 2 < 1 := by
    linarith [Real.sin_sq_add_cos_sq (2 * ξ), sq_pos_of_ne_zero hC_ne]
  have hS_lt : Real.sin (2 * ξ) < 1 := by
    nlinarith [Real.sin_le_one (2 * ξ)]
  have h1mS : 0 < 1 - Real.sin (2 * ξ) := by linarith
  have h1pS : 0 < 1 + Real.sin (2 * ξ) := by linarith
  have hw_eq : ((1 + Real.sin (2 * ξ)) / Real.cos (2 * ξ)) ^ 2 =
      (1 + Real.sin (2 * ξ)) / (1 - Real.sin (2 * ξ)) := by
    rw [div_pow, hC_sq]
    field_simp [h1mS.ne', h1pS.ne']
  have hw_gt : 1 < ((1 + Real.sin (2 * ξ)) / Real.cos (2 * ξ)) ^ 2 := by
    rw [hw_eq, one_lt_div h1mS]
    linarith
  have hratio : (((1 + Real.sin (2 * ξ)) / Real.cos (2 * ξ)) ^ 2 - 1) /
      (1 + (((1 + Real.sin (2 * ξ)) / Real.cos (2 * ξ)) ^ 2 - 1)) =
      2 * Real.sin (2 * ξ) / (1 + Real.sin (2 * ξ)) := by
    rw [hw_eq]
    field_simp [h1mS.ne', h1pS.ne']
    ring
  have hrpow : (1 + (((1 + Real.sin (2 * ξ)) / Real.cos (2 * ξ)) ^ 2 - 1)) ^ (-(1 / 2 : ℝ)) =
      |Real.cos (2 * ξ)| / (1 + Real.sin (2 * ξ)) := by
    rw [add_sub_cancel, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq_eq_abs, abs_div, abs_of_pos h1pS, inv_div]
  exact ⟨hS_pos, hS_lt, hC_ne, hw_eq, hw_gt, hratio, hrpow⟩

private lemma norm_cpow_ofReal_eq {z : ℂ} (hz : z ≠ 0) (p : ℝ) :
    ‖z ^ (p : ℂ)‖ = ‖z‖ ^ p := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.log_re, mul_zero, sub_zero,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz), mul_comm]

private lemma ofReal_add_mul_I_mem_slitPlane (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (x : ℂ) + (ε : ℂ) * Complex.I ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  simp [hε.ne']

private lemma ofReal_sub_add_mul_I_mem_slitPlane (x y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (x : ℂ) - (y : ℂ) + (ε : ℂ) * Complex.I ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  simp [hε.ne']

private lemma add_one_le_mul_norm_sub_add_I {s a₀ ε : ℝ} (hε : 0 < ε) :
    1 + s ≤ ((1 + |a₀|) / ε + 1) * ‖(s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I‖ := by
  let z : ℂ := (s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I
  have hre : |s - a₀| ≤ ‖z‖ := by
    simpa [z] using Complex.abs_re_le_norm z
  have him : ε ≤ ‖z‖ := by
    have h1 := Complex.abs_im_le_norm z
    simpa [z, abs_of_pos hε] using h1
  have hs_le : 1 + s ≤ (1 + |a₀|) + |s - a₀| := by
    linarith [le_abs_self a₀, neg_le_abs a₀, le_abs_self (s - a₀)]
  calc 1 + s ≤ ((1 + |a₀|) / ε) * ε + |s - a₀| := by
        rw [div_mul_cancel₀ _ hε.ne']; exact hs_le
    _ ≤ ((1 + |a₀|) / ε) * ‖z‖ + ‖z‖ := by gcongr
    _ = ((1 + |a₀|) / ε + 1) * ‖z‖ := by ring

private lemma norm_sub_add_I_cpow_le_one_add {s a₀ ε p : ℝ} (hs : 0 ≤ s) (hε : 0 < ε)
    (hp : 0 ≤ p) :
    ‖((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-p : ℝ) : ℂ)‖ ≤
      ((1 + |a₀|) / ε + 1) ^ p * (1 + s) ^ (-p) := by
  let z : ℂ := (s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I
  have hz : z ≠ 0 := Complex.slitPlane_ne_zero (ofReal_sub_add_mul_I_mem_slitPlane s a₀ hε)
  have h1s : 0 < 1 + s := by linarith
  have hK : 0 < (1 + |a₀|) / ε + 1 := by positivity
  rw [norm_cpow_ofReal_eq hz (-p)]
  have hle := Real.rpow_le_rpow_of_nonpos h1s (add_one_le_mul_norm_sub_add_I (a₀ := a₀) hε)
    (neg_nonpos.mpr hp)
  rw [Real.mul_rpow hK.le (norm_nonneg z), Real.rpow_neg hK.le] at hle
  calc ‖z‖ ^ (-p) = ((1 + |a₀|) / ε + 1) ^ p * (((1 + |a₀|) / ε + 1) ^ p)⁻¹ * ‖z‖ ^ (-p) := by
        field_simp [(Real.rpow_pos_of_pos hK p).ne']
    _ ≤ ((1 + |a₀|) / ε + 1) ^ p * (1 + s) ^ (-p) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hK.le p)

private lemma cutHypergeom_eq_Ioi_integral {α w : ℝ} (hα0 : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    let a₀ := w - 1
    Complex.ordinaryHypergeometricCut (((2 + α) / 2 : ℝ) : ℂ) (1 / 2 : ℂ)
        (((3 + α) / 2 : ℝ) : ℂ) ((w : ℂ) - (ε : ℂ) * Complex.I) =
      ((Real.Gamma ((3 + α) / 2) / (Real.sqrt Real.pi * Real.Gamma ((2 + α) / 2)) : ℝ) : ℂ) *
        ∫ s in Set.Ioi (0 : ℝ),
          ((s ^ (α / 2) * (1 + s) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-((2 + α) / 2) : ℝ) : ℂ) := by
  intro a₀
  let z : ℂ := (w : ℂ) - (ε : ℂ) * Complex.I
  have hz_cut : z ∈ Complex.cutPlane := by
    rw [Complex.mem_cutPlane_iff]
    intro ⟨him, _⟩
    simp [z, hε.ne'] at him
  have hb_re : 0 < (1 / 2 : ℂ).re := by norm_num
  have hcb_re : 0 < ((((3 + α) / 2 : ℝ) : ℂ) - (1 / 2 : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.one_re]
    linarith
  rw [Complex.ordinaryHypergeometricCut_def,
    Complex.regularizedGaussHGFunCut_eq_betaIntegral _ hb_re hcb_re hz_cut]
  have hG_half : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [Complex.Gamma_one_half_eq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow Real.pi_pos.le (1 / 2), ← Real.sqrt_eq_rpow]
  have hG_2a : Complex.Gamma (((2 + α) / 2 : ℝ) : ℂ) = (Real.Gamma ((2 + α) / 2) : ℂ) := by
    rw [Complex.Gamma_ofReal]
  have hG_3a : Complex.Gamma (((3 + α) / 2 : ℝ) : ℂ) = (Real.Gamma ((3 + α) / 2) : ℂ) := by
    rw [Complex.Gamma_ofReal]
  have hcb_eq : (((3 + α) / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) = (((2 + α) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hpre : Complex.Gamma (((3 + α) / 2 : ℝ) : ℂ) *
      (Complex.Gamma (1 / 2 : ℂ) * Complex.Gamma ((((3 + α) / 2 : ℝ) : ℂ) - (1 / 2 : ℂ)))⁻¹ =
      ((Real.Gamma ((3 + α) / 2) / (Real.sqrt Real.pi * Real.Gamma ((2 + α) / 2)) : ℝ) : ℂ) := by
    rw [hcb_eq, hG_half, hG_2a, hG_3a]
    push_cast
    ring
  rw [← mul_assoc, hpre]
  congr 1
  let φ : ℝ → ℝ := fun s ↦ (1 + s)⁻¹
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨t⁻¹ - 1, sub_pos.mpr ((one_lt_inv₀ ht0).mpr ht1), ?_⟩
      rw [add_sub_cancel, inv_inv]
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (-((1 + s) ^ 2)⁻¹) (Set.Ioi 0) s :=
    fun s hs ↦ by
      have hs1 : 1 + s ≠ 0 := by linarith [mem_Ioi.mp hs]
      have hd : HasDerivAt (fun x : ℝ ↦ (1 + x)⁻¹) (-1 / (1 + s) ^ 2) s :=
        ((hasDerivAt_id s).const_add (1 : ℝ)).inv hs1
      exact (hd.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn φ (Set.Ioi 0) := fun s₁ _ s₂ _ h ↦ by
    dsimp only [φ] at h
    linarith [inv_inj.mp h]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 < s := hs
  have h1s : 0 < 1 + s := by linarith
  have hjac : |-((1 + s) ^ 2)⁻¹| = (1 + s) ^ (-2 : ℝ) := by
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos h1s)), ← Real.rpow_natCast (1 + s) 2,
      ← Real.rpow_neg h1s.le]
    norm_num
  have ht_pos : 0 < φ s := inv_pos.mpr h1s
  have h1t_pos : 0 < 1 - φ s := by
    dsimp only [φ]
    rw [sub_pos]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have h1t_eq : 1 - φ s = s * (1 + s)⁻¹ := by
    dsimp only [φ]
    field_simp [h1s.ne']
    ring
  have h_b : (φ s : ℂ) ^ ((1 / 2 : ℂ) - 1) = (((1 + s) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow ht_pos.le (-(1 / 2 : ℝ))]
    dsimp only [φ]
    rw [Real.inv_rpow h1s.le, Real.rpow_neg h1s.le, inv_inv]
  have h_cb : (1 - (φ s : ℂ)) ^ ((((3 + α) / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) - 1) =
      ((s ^ (α / 2) * (1 + s) ^ (-(α / 2)) : ℝ) : ℂ) := by
    rw [show (((3 + α) / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) - 1 = ((α / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow h1t_pos.le (α / 2), h1t_eq,
      Real.mul_rpow hs0.le (inv_nonneg.mpr h1s.le), Real.inv_rpow h1s.le, Real.rpow_neg h1s.le]
  have hlin_z : (1 - (φ s : ℂ) * z) =
      (((1 + s)⁻¹ : ℝ) : ℂ) * ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) := by
    dsimp only [φ, z, a₀]
    have h1sC : (1 + (s : ℂ)) ≠ 0 := by exact_mod_cast h1s.ne'
    push_cast
    field_simp [h1sC]
    ring
  have h_a : (1 - (φ s : ℂ) * z) ^ (-(((2 + α) / 2 : ℝ) : ℂ)) =
      (((1 + s) ^ ((2 + α) / 2) : ℝ) : ℂ) *
        ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-((2 + α) / 2) : ℝ) : ℂ) := by
    rw [hlin_z, show -(((2 + α) / 2 : ℝ) : ℂ) = ((-((2 + α) / 2) : ℝ) : ℂ) by push_cast; ring,
      TauCeti.ofReal_mul_cpow (inv_nonneg.mpr h1s.le),
      ← Complex.ofReal_cpow (inv_nonneg.mpr h1s.le) (-((2 + α) / 2)),
      Real.inv_rpow h1s.le, Real.rpow_neg h1s.le, inv_inv]
  have hcomb : (1 + s) ^ (-2 : ℝ) * (1 + s) ^ (1 / 2 : ℝ) * (1 + s) ^ (-(α / 2)) *
      (1 + s) ^ ((2 + α) / 2) = (1 + s) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add h1s, ← Real.rpow_add h1s, ← Real.rpow_add h1s]
    congr 1; ring
  rw [Complex.real_smul, hjac, h_b, h_cb, h_a]
  calc (((1 + s) ^ (-2 : ℝ) : ℝ) : ℂ) *
        ((((1 + s) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((s ^ (α / 2) * (1 + s) ^ (-(α / 2)) : ℝ) : ℂ) *
          ((((1 + s) ^ ((2 + α) / 2) : ℝ) : ℂ) *
            ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-((2 + α) / 2) : ℝ) : ℂ)))
      = ((s ^ (α / 2) * ((1 + s) ^ (-2 : ℝ) * (1 + s) ^ (1 / 2 : ℝ) * (1 + s) ^ (-(α / 2)) *
          (1 + s) ^ ((2 + α) / 2)) : ℝ) : ℂ) *
          ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-((2 + α) / 2) : ℝ) : ℂ) := by
        push_cast; ring
    _ = _ := by rw [hcomb]

private lemma integrableOn_rpow_mul_one_add_rpow_bound {α a₀ ε : ℝ} (hα0 : 0 < α) (hε : 0 < ε) :
    IntegrableOn (fun s : ℝ ↦
      ((s ^ (α / 2) * (1 + s) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-((2 + α) / 2) : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn (fun s : ℝ ↦
      (((α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) -
        (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-(α / 2) : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  let K : ℝ := (1 + |a₀|) / ε + 1
  have hK : 0 < K := by positivity
  have hint1 : IntegrableOn (fun s : ℝ ↦ s ^ (α / 2 - 1) * (1 + s) ^ (-(α / 2 + 1 / 2)))
      (Set.Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_one_add_rpow (half_pos hα0) (by norm_num : (0 : ℝ) < 1 / 2)
  have hint2 : IntegrableOn (fun s : ℝ ↦ s ^ (α / 2) * (1 + s) ^ (-(α / 2 + 3 / 2)))
      (Set.Ioi 0) := by
    have h := TauCeti.integrableOn_rpow_mul_one_add_rpow (a := α / 2 + 1) (b := 1 / 2)
      (by linarith) (by norm_num)
    refine h.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    rw [show α / 2 + 1 - 1 = α / 2 by ring, show α / 2 + 1 + 1 / 2 = α / 2 + 3 / 2 by ring]
  have hmeas_g : ∀ p : ℝ, ContinuousOn
      (fun s : ℝ ↦ ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((p : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) := fun p ↦ continuousOn_of_forall_continuousAt fun s _ ↦ by
    have hc : ContinuousAt (fun t : ℝ ↦ (t : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) s :=
      (Complex.continuous_ofReal.continuousAt.sub continuousAt_const).add continuousAt_const
    exact hc.cpow continuousAt_const (ofReal_sub_add_mul_I_mem_slitPlane s a₀ hε)
  refine ⟨?_, ?_⟩
  · refine (hint2.const_mul (K ^ ((2 + α) / 2))).mono' ?_ ?_
    · have hm : ContinuousOn (fun s : ℝ ↦
          ((s ^ (α / 2) * (1 + s) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-((2 + α) / 2) : ℝ) : ℂ))
          (Set.Ioi 0) := by
        refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul (hmeas_g _)
        refine (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn.mul ?_
        exact continuousOn_of_forall_continuousAt fun s hs ↦
          ((continuousAt_const.add continuousAt_id).rpow_const
            (Or.inl (by linarith [mem_Ioi.mp hs] : 1 + s ≠ 0)))
      exact hm.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      have h1s : 0 < 1 + s := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hb := norm_sub_add_I_cpow_le_one_add (a₀ := a₀) hs0.le hε
        (by positivity : 0 ≤ (2 + α) / 2)
      calc s ^ (α / 2) * (1 + s) ^ (-(1 / 2 : ℝ)) *
            ‖((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-((2 + α) / 2) : ℝ) : ℂ)‖
          ≤ s ^ (α / 2) * (1 + s) ^ (-(1 / 2 : ℝ)) *
              (K ^ ((2 + α) / 2) * (1 + s) ^ (-((2 + α) / 2))) := by gcongr
        _ = K ^ ((2 + α) / 2) * (s ^ (α / 2) * (1 + s) ^ (-(α / 2 + 3 / 2))) := by
              rw [show -(α / 2 + 3 / 2) = -(1 / 2 : ℝ) + -((2 + α) / 2) by ring,
                Real.rpow_add h1s]
              ring
  · refine ((hint1.const_mul ((α / 2) * K ^ (α / 2))).add
        (hint2.const_mul ((1 / 2 : ℝ) * K ^ (α / 2)))).mono' ?_ ?_
    · have hm : ContinuousOn (fun s : ℝ ↦
          (((α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) -
            (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
            ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-(α / 2) : ℝ) : ℂ))
          (Set.Ioi 0) := by
        refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul (hmeas_g _)
        refine continuousOn_of_forall_continuousAt fun s hs ↦ ?_
        have hs0 : s ≠ 0 := (mem_Ioi.mp hs).ne'
        have h1s : 1 + s ≠ 0 := by linarith [mem_Ioi.mp hs]
        exact ((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hs0))).mul
          ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1s))).sub
          ((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hs0))).mul
            ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1s)))
      exact hm.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      have h1s : 0 < 1 + s := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have habs : |(α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) -
            (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ))| ≤
          (α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) +
            (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ)) := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have hb := norm_sub_add_I_cpow_le_one_add (a₀ := a₀) hs0.le hε (by linarith : 0 ≤ α / 2)
      calc |((α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) -
              (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ)))| *
            ‖((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-(α / 2) : ℝ) : ℂ)‖
          ≤ ((α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) +
              (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ))) *
              (K ^ (α / 2) * (1 + s) ^ (-(α / 2))) := by gcongr
        _ = (α / 2) * K ^ (α / 2) * (s ^ (α / 2 - 1) * (1 + s) ^ (-(α / 2 + 1 / 2))) +
              (1 / 2 : ℝ) * K ^ (α / 2) * (s ^ (α / 2) * (1 + s) ^ (-(α / 2 + 3 / 2))) := by
              rw [add_mul]
              congr 1
              · rw [show -(α / 2 + 1 / 2) = -(1 / 2 : ℝ) + -(α / 2) by ring, Real.rpow_add h1s]
                ring
              · rw [show -(α / 2 + 3 / 2) = -(3 / 2 : ℝ) + -(α / 2) by ring, Real.rpow_add h1s]
                ring

private lemma cutHypergeom_Ioi_ibp {α a₀ ε : ℝ} (hα0 : 0 < α) (hε : 0 < ε) :
    ∫ s in Set.Ioi (0 : ℝ),
      ((s ^ (α / 2) * (1 + s) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-((2 + α) / 2) : ℝ) : ℂ) =
    (2 / α : ℂ) * ∫ s in Set.Ioi (0 : ℝ),
      (((α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) -
        (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-(α / 2) : ℝ) : ℂ) := by
  let h : ℝ → ℝ := fun s ↦ s ^ (α / 2) * (1 + s) ^ (-(1 / 2 : ℝ))
  let h' : ℝ → ℝ := fun s ↦ (α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) -
    (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ))
  let g : ℝ → ℂ := fun s ↦ ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-(α / 2) : ℝ) : ℂ)
  let F : ℝ → ℂ := fun s ↦ (h s : ℂ) * g s
  let F₁ : ℝ → ℂ := fun s ↦ (h' s : ℂ) * g s
  let F₂ : ℝ → ℂ := fun s ↦ ((α / 2 : ℝ) : ℂ) * (h s : ℂ) *
    ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-((2 + α) / 2) : ℝ) : ℂ)
  obtain ⟨hint_B0, hint_A⟩ := integrableOn_rpow_mul_one_add_rpow_bound hα0 (a₀ := a₀) hε
  have hint_B : IntegrableOn F₂ (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_B0.const_mul ((α / 2 : ℝ) : ℂ))
      (fun s _ ↦ by dsimp only [F₂, h]; ring) measurableSet_Ioi
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have hc1 : ContinuousAt (fun s : ℝ ↦ s ^ (α / 2)) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt
    have hc2 : ContinuousAt (fun s : ℝ ↦ (1 + s) ^ (-(1 / 2 : ℝ))) 0 :=
      (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
    have hg0 : ContinuousAt (fun t : ℝ ↦ (t : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) 0 :=
      (Complex.continuous_ofReal.continuousAt.sub continuousAt_const).add continuousAt_const
    have hc3 : ContinuousAt g 0 :=
      hg0.cpow continuousAt_const (ofReal_sub_add_mul_I_mem_slitPlane 0 a₀ hε)
    exact ((Complex.continuous_ofReal.continuousAt.comp (hc1.mul hc2)).mul hc3).continuousWithinAt
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F₁ s - F₂ s) s := fun s hs ↦ by
    have hs0 : (0 : ℝ) < s := hs
    have h1s : (0 : ℝ) < 1 + s := by linarith
    have hd_h : HasDerivAt h (h' s) s := by
      have hd1 := Real.hasDerivAt_rpow_const (p := α / 2) (Or.inl hs0.ne')
      have hd2 := ((hasDerivAt_id s).const_add 1).rpow_const (p := -(1 / 2 : ℝ))
        (Or.inl h1s.ne')
      refine (hd1.mul hd2).congr_deriv ?_
      dsimp only [h']
      norm_num
      ring
    have hd_g : HasDerivAt g (((-(α / 2) : ℝ) : ℂ) *
        ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-((2 + α) / 2) : ℝ) : ℂ)) s := by
      have hu : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) 1 s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).sub_const (a₀ : ℂ)).add_const
          ((ε : ℂ) * Complex.I)
      have hcp := ((hasDerivAt_id ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I)).cpow_const
        (c := ((-(α / 2) : ℝ) : ℂ)) (ofReal_sub_add_mul_I_mem_slitPlane s a₀ hε)).scomp s hu
      refine hcp.congr_deriv ?_
      rw [show ((-(α / 2) : ℝ) : ℂ) - 1 = ((-((2 + α) / 2) : ℝ) : ℂ) by push_cast; ring]
      simp only [id_eq, one_smul, mul_one]
    refine (hd_h.ofReal_comp.mul hd_g).congr_deriv ?_
    dsimp only [F₁, F₂]
    push_cast
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    let K : ℝ := (1 + |a₀|) / ε + 1
    have hK_nn : 0 ≤ K ^ (α / 2) := Real.rpow_nonneg (by positivity) _
    have h_dom : Tendsto (fun s : ℝ ↦ K ^ (α / 2) * (1 + s) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)).const_mul (K ^ (α / 2))
      simpa using h1
    refine squeeze_zero_norm' ?_ h_dom
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have h1s : 0 < 1 + s := by linarith
    have hs_le : s ^ (α / 2) ≤ (1 + s) ^ (α / 2) :=
      Real.rpow_le_rpow hs.le (by linarith) (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hb := norm_sub_add_I_cpow_le_one_add (a₀ := a₀) hs.le hε (by linarith : 0 ≤ α / 2)
    calc s ^ (α / 2) * (1 + s) ^ (-(1 / 2 : ℝ)) * ‖g s‖
        ≤ (1 + s) ^ (α / 2) * (1 + s) ^ (-(1 / 2 : ℝ)) *
            (K ^ (α / 2) * (1 + s) ^ (-(α / 2))) := by
          gcongr
      _ = K ^ (α / 2) * ((1 + s) ^ (α / 2) * (1 + s) ^ (-(α / 2)) *
            (1 + s) ^ (-(1 / 2 : ℝ))) := by
          ring
      _ = K ^ (α / 2) * (1 + s) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add h1s, add_neg_cancel, Real.rpow_zero, one_mul]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hint_A.sub hint_B) htend
  have hF0 : F 0 = 0 := by
    simp [F, h, Real.zero_rpow (by linarith : α / 2 ≠ 0)]
  rw [hF0, sub_zero, integral_sub hint_A hint_B] at hftc
  have heq : (∫ s in Set.Ioi (0 : ℝ), F₂ s) = ∫ s in Set.Ioi (0 : ℝ), F₁ s :=
    (sub_eq_zero.mp hftc).symm
  have heq2 : ((α / 2 : ℝ) : ℂ) * ∫ s in Set.Ioi (0 : ℝ),
      ((h s : ℂ) * ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-((2 + α) / 2) : ℝ) : ℂ)) =
      ∫ s in Set.Ioi (0 : ℝ), F₁ s := by
    rw [← integral_const_mul]
    convert heq using 3 with s
    dsimp only [F₂]
    ring
  have hα_ne : ((α / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hα0).ne'
  rw [← heq2, ← mul_assoc, show (2 / (α : ℂ)) * ((α / 2 : ℝ) : ℂ) = 1 by
    push_cast; field_simp [show (α : ℂ) ≠ 0 by exact_mod_cast hα0.ne'], one_mul]

private lemma integrableOn_cutHypergeom_dom {α a₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha₀ : 0 < a₀) :
    IntegrableOn (fun s : ℝ ↦
      ((α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) +
        (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ))) * |s - a₀| ^ (-(α / 2)))
      (Set.Ioi (0 : ℝ)) := by
  have hint_piece : ∀ (p q : ℝ), -1 < p → p - α / 2 + q < -1 → q ≤ 0 →
      IntegrableOn (fun s : ℝ ↦ s ^ p * (1 + s) ^ q * |s - a₀| ^ (-(α / 2))) (Set.Ioi 0) := by
    intro p q hp hpq hq
    have hm : AEStronglyMeasurable (fun s : ℝ ↦ s ^ p * (1 + s) ^ q * |s - a₀| ^ (-(α / 2)))
        (volume.restrict (Set.Ioi 0)) :=
      (((measurable_id.pow_const p).mul ((measurable_const.add measurable_id).pow_const q)).mul
        ((continuous_abs.measurable.comp (measurable_id.sub measurable_const)).pow_const
          (-(α / 2)))).aestronglyMeasurable
    have h_ioc1 : IntegrableOn (fun s : ℝ ↦ s ^ p * (1 + s) ^ q * |s - a₀| ^ (-(α / 2)))
        (Set.Ioc 0 a₀) := by
      have h0 : IntervalIntegrable (fun s : ℝ ↦ |s - 0| ^ p * |s - a₀| ^ (-(α / 2)))
          volume 0 a₀ :=
        TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow hp (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha₀.le] at h0
      refine h0.mono' (hm.mono_set Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 < s := hs.1
      have h1s : (1 + s) ^ q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hq
      rw [Real.norm_of_nonneg (by positivity), sub_zero, abs_of_pos hs0]
      calc s ^ p * (1 + s) ^ q * |s - a₀| ^ (-(α / 2))
          ≤ s ^ p * 1 * |s - a₀| ^ (-(α / 2)) := by gcongr
        _ = s ^ p * |s - a₀| ^ (-(α / 2)) := by ring
    have h_ioc2 : IntegrableOn (fun s : ℝ ↦ s ^ p * (1 + s) ^ q * |s - a₀| ^ (-(α / 2)))
        (Set.Ioc a₀ (2 * a₀)) := by
      have h0 : IntervalIntegrable (fun s : ℝ ↦ |s - a₀| ^ (-(α / 2))) volume a₀ (2 * a₀) := by
        have h := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
          (p := a₀) (q := 2 * a₀) (α := -(α / 2)) (β := 0) (by linarith) (by norm_num)
        simpa only [Real.rpow_zero, mul_one] using h
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at h0
      let M := max (a₀ ^ p) ((2 * a₀) ^ p)
      refine (h0.const_mul M).mono'
        (hm.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha₀.le))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 < s := ha₀.trans hs.1
      have h1s_pos : 0 < 1 + s := by linarith
      have h1s : (1 + s) ^ q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hq
      have hsp : s ^ p ≤ M := by
        rcases le_or_gt 0 p with hp0 | hp0
        · exact (Real.rpow_le_rpow hs0.le hs.2 hp0).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos ha₀ hs.1.le hp0.le).trans (le_max_left _ _)
      rw [Real.norm_of_nonneg (by positivity)]
      calc s ^ p * (1 + s) ^ q * |s - a₀| ^ (-(α / 2))
          ≤ M * 1 * |s - a₀| ^ (-(α / 2)) := by gcongr
        _ = M * |s - a₀| ^ (-(α / 2)) := by ring
    have h_ioi : IntegrableOn (fun s : ℝ ↦ s ^ p * (1 + s) ^ q * |s - a₀| ^ (-(α / 2)))
        (Set.Ioi (2 * a₀)) := by
      have h0 := integrableOn_Ioi_rpow_of_lt hpq (by linarith : 0 < 2 * a₀)
      refine (h0.const_mul (2 ^ (α / 2))).mono'
        (hm.mono_set (Ioi_subset_Ioi (by linarith))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs2 : 2 * a₀ < s := hs
      have hs0 : 0 < s := by linarith
      have h1s : 0 < 1 + s := by linarith
      have hsa : s / 2 ≤ |s - a₀| := by
        rw [abs_of_pos (by linarith)]; linarith
      have hrp1 : |s - a₀| ^ (-(α / 2)) ≤ 2 ^ (α / 2) * s ^ (-(α / 2)) := by
        calc |s - a₀| ^ (-(α / 2))
            ≤ (s / 2) ^ (-(α / 2)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hsa (by linarith)
          _ = 2 ^ (α / 2) * s ^ (-(α / 2)) := by
              rw [div_eq_mul_inv, Real.mul_rpow hs0.le (by norm_num),
                Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, mul_comm]
      have hrp2 : (1 + s) ^ q ≤ s ^ q :=
        Real.rpow_le_rpow_of_nonpos hs0 (by linarith) hq
      rw [Real.norm_of_nonneg (by positivity)]
      calc s ^ p * (1 + s) ^ q * |s - a₀| ^ (-(α / 2))
          ≤ s ^ p * s ^ q * (2 ^ (α / 2) * s ^ (-(α / 2))) := by gcongr
        _ = 2 ^ (α / 2) * (s ^ p * s ^ (-(α / 2)) * s ^ q) := by ring
        _ = 2 ^ (α / 2) * s ^ (p - α / 2 + q) := by
              rw [show p - α / 2 + q = p + -(α / 2) + q by ring, Real.rpow_add hs0,
                Real.rpow_add hs0]
    have hunion1 := h_ioc1.union h_ioc2
    rw [Ioc_union_Ioc_eq_Ioc ha₀.le (by linarith)] at hunion1
    have hunion2 := hunion1.union h_ioi
    rwa [Ioc_union_Ioi_eq_Ioi (by linarith)] at hunion2
  have h1 := (hint_piece (α / 2 - 1) (-(1 / 2 : ℝ))
    (by linarith) (by norm_num) (by norm_num)).const_mul (α / 2)
  have h2 := (hint_piece (α / 2) (-(3 / 2 : ℝ))
    (by linarith) (by linarith) (by norm_num)).const_mul (1 / 2 : ℝ)
  exact IntegrableOn.congr_fun (h1.add h2) (fun s _ ↦ by simp only [Pi.add_apply]; ring)
    measurableSet_Ioi

private lemma tendsto_sub_add_mul_I_cpow_neg_half {α a₀ s : ℝ} (hs : s ≠ a₀) :
    Tendsto (fun ε : ℝ ↦ ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-(α / 2) : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (if a₀ < s then (((s - a₀) ^ (-(α / 2)) : ℝ) : ℂ)
        else (((a₀ - s) ^ (-(α / 2)) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I))) := by
  by_cases hlt : a₀ < s
  · simp only [hlt, ↓reduceIte]
    have hlim : Tendsto (fun ε : ℝ ↦ (s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I)
        (𝓝[>] (0 : ℝ)) (𝓝 ((s - a₀ : ℝ) : ℂ)) := by
      have h := (tendsto_const_nhds (x := (s : ℂ) - (a₀ : ℂ))).add
        (((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).mul_const Complex.I)
      simpa using h
    have hslit : ((s - a₀ : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr hlt)
    have hc : Tendsto (fun ε : ℝ ↦
        ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-(α / 2) : ℝ) : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (((s - a₀ : ℝ) : ℂ) ^ ((-(α / 2) : ℝ) : ℂ))) :=
      (ContinuousAt.cpow continuousAt_id
        (continuousAt_const (y := ((-(α / 2) : ℝ) : ℂ))) hslit).tendsto.comp hlim
    rw [← Complex.ofReal_cpow (sub_pos.mpr hlt).le (-(α / 2))] at hc
    exact hc
  · have hgt : s < a₀ := lt_of_le_of_ne (not_lt.mp hlt) hs
    simp only [hlt, ↓reduceIte]
    set d : ℝ := a₀ - s
    have hd : 0 < d := sub_pos.mpr hgt
    let zf : ℝ → ℂ := fun ε ↦ ((-d : ℝ) : ℂ) + (ε : ℂ) * Complex.I
    have hzf_eq : ∀ ε : ℝ, ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) = zf ε := fun ε ↦ by
      dsimp only [zf, d]; push_cast; ring
    simp_rw [hzf_eq]
    have hzf_tend : Tendsto zf (𝓝[>] (0 : ℝ)) (𝓝 ((-d : ℝ) : ℂ)) := by
      have h := (tendsto_const_nhds (x := ((-d : ℝ) : ℂ))).add
        (((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).mul_const Complex.I)
      simpa [zf] using h
    have hzf_nhds : Tendsto zf (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] ((-d : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzf_tend
        (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            simp [zf, hε.le])
    have harg : Tendsto (fun ε : ℝ ↦ Complex.arg (zf ε)) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) :=
      (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
        (by simp [hd]) (by simp)).comp hzf_nhds
    have hnorm : Tendsto (fun ε : ℝ ↦ ‖zf ε‖) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
      have h := (continuous_norm.continuousAt.tendsto.comp hzf_tend)
      simpa [Function.comp_def, Real.norm_eq_abs, abs_neg, abs_of_pos hd] using h
    have hlog : Tendsto (fun ε : ℝ ↦ Complex.log (zf ε)) (𝓝[>] (0 : ℝ))
        (𝓝 ((Real.log d : ℂ) + (Real.pi : ℂ) * Complex.I)) := by
      have hre : Tendsto (fun ε : ℝ ↦ (Complex.log (zf ε)).re) (𝓝[>] (0 : ℝ))
          (𝓝 (Real.log d)) := by
        simp_rw [Complex.log_re]
        exact (Real.continuousAt_log hd.ne').tendsto.comp hnorm
      have him : Tendsto (fun ε : ℝ ↦ (Complex.log (zf ε)).im) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
        simpa [Complex.log_im] using harg
      have hreC := Complex.continuous_ofReal.continuousAt.tendsto.comp hre
      have himC := (Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const Complex.I
      refine (hreC.add himC).congr fun ε ↦ ?_
      simp [Complex.re_add_im]
    have hexp := (Complex.continuous_exp.continuousAt.tendsto.comp
      (hlog.mul_const ((-(α / 2) : ℝ) : ℂ)))
    have h_ev : (fun ε : ℝ ↦ zf ε ^ ((-(α / 2) : ℝ) : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦ Complex.exp (Complex.log (zf ε) * ((-(α / 2) : ℝ) : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hz0 : zf ε ≠ 0 :=
        Complex.slitPlane_ne_zero (ofReal_add_mul_I_mem_slitPlane (-d) hε)
      exact Complex.cpow_def_of_ne_zero hz0 _
    convert hexp.congr' h_ev.symm using 2
    rw [add_mul, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← Real.rpow_def_of_pos hd (-(α / 2))]
    congr 2
    push_cast; ring

private lemma cutHypergeom_tendsto_eps {α a₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha₀ : 0 < a₀) :
    Tendsto (fun ε : ℝ ↦ (∫ s in Set.Ioi (0 : ℝ),
      (((α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) -
        (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-(α / 2) : ℝ) : ℂ)).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-Real.sin (Real.pi * α / 2) * ∫ s in Set.Ioo (0 : ℝ) a₀,
        ((α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) -
          (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ))) *
          (a₀ - s) ^ (-(α / 2)))) := by
  let h' : ℝ → ℝ := fun s ↦ (α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) -
    (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ))
  let F : ℝ → ℝ → ℂ := fun ε s ↦
    (h' s : ℂ) * ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-(α / 2) : ℝ) : ℂ)
  let F_lim : ℝ → ℂ := fun s ↦ (h' s : ℂ) *
    (if a₀ < s then (((s - a₀) ^ (-(α / 2)) : ℝ) : ℂ)
     else (((a₀ - s) ^ (-(α / 2)) : ℝ) : ℂ) *
       Complex.exp (-((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I))
  let bound : ℝ → ℝ := fun s ↦
    ((α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) +
      (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ))) * |s - a₀| ^ (-(α / 2))
  have hae_ne : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))), s ≠ a₀ :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (integrableOn_rpow_mul_one_add_rpow_bound hα0 (a₀ := a₀) hε).2.aestronglyMeasurable
  have h_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖F ε s‖ ≤ bound s := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_ne] with s hs hne
    have hs0 : 0 < s := hs
    have h1s : 0 < 1 + s := by linarith
    let z : ℂ := (s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I
    have hz : z ≠ 0 := Complex.slitPlane_ne_zero (ofReal_sub_add_mul_I_mem_slitPlane s a₀ hε)
    have hre : |s - a₀| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
    have hpow : ‖z ^ ((-(α / 2) : ℝ) : ℂ)‖ ≤ |s - a₀| ^ (-(α / 2)) := by
      rw [norm_cpow_ofReal_eq hz (-(α / 2))]
      exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr hne)) hre (by linarith)
    have hh' : |h' s| ≤ (α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) +
        (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ)) := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    dsimp only [F, bound]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hh' hpow (norm_nonneg _) (by positivity)
  have h_lim : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun ε : ℝ ↦ F ε s) (𝓝[>] (0 : ℝ)) (𝓝 (F_lim s)) := by
    filter_upwards [hae_ne] with s hne
    exact (tendsto_sub_add_mul_I_cpow_neg_half (α := α) hne).const_mul (h' s : ℂ)
  have hbound_int := integrableOn_cutHypergeom_dom hα0 hα1 ha₀
  have h_dc := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi 0)) bound hF_meas h_bound hbound_int h_lim
  have hh'_meas : Measurable h' :=
    ((measurable_const.mul (measurable_id.pow_const _)).mul
      ((measurable_const.add measurable_id).pow_const _)).sub
      ((measurable_const.mul (measurable_id.pow_const _)).mul
        ((measurable_const.add measurable_id).pow_const _))
  have hF_lim_meas : Measurable F_lim := by
    refine (Complex.continuous_ofReal.measurable.comp hh'_meas).mul ?_
    refine Measurable.ite measurableSet_Ioi ?_ ?_
    · exact Complex.continuous_ofReal.measurable.comp
        ((measurable_id.sub measurable_const).pow_const _)
    · exact (Complex.continuous_ofReal.measurable.comp
        ((measurable_const.sub measurable_id).pow_const _)).mul measurable_const
  have hF_lim_int : IntegrableOn F_lim (Set.Ioi (0 : ℝ)) := by
    refine hbound_int.mono' hF_lim_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_ne] with s hs hne
    have hs0 : 0 < s := hs
    have h1s : 0 < 1 + s := by linarith
    have hh' : |h' s| ≤ (α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) +
        (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ)) := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hrpow_norm : ‖if a₀ < s then (((s - a₀) ^ (-(α / 2)) : ℝ) : ℂ)
        else (((a₀ - s) ^ (-(α / 2)) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I)‖ = |s - a₀| ^ (-(α / 2)) := by
      by_cases hlt : a₀ < s
      · simp only [hlt, ↓reduceIte, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hlt).le _),
          abs_of_pos (sub_pos.mpr hlt)]
      · have hgt : s < a₀ := lt_of_le_of_ne (not_lt.mp hlt) hne
        simp only [hlt, ↓reduceIte, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hgt).le _),
          show -((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I =
            (((-(Real.pi * α / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)]
    dsimp only [F_lim, bound]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hrpow_norm]
    exact mul_le_mul_of_nonneg_right hh' (by positivity)
  have h_dc_im : Tendsto (fun ε : ℝ ↦ (∫ s in Set.Ioi (0 : ℝ), F ε s).im) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s in Set.Ioi (0 : ℝ), F_lim s).im) :=
    Complex.imCLM.continuous.continuousAt.tendsto.comp h_dc
  have him_eval : (∫ s in Set.Ioi (0 : ℝ), F_lim s).im =
      -Real.sin (Real.pi * α / 2) *
        ∫ s in Set.Ioo (0 : ℝ) a₀, h' s * (a₀ - s) ^ (-(α / 2)) := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hF_lim_int]
    simp only [Complex.imCLM_apply]
    have hF_im_int : IntegrableOn (fun s : ℝ ↦ (F_lim s).im) (Set.Ioi 0) :=
      Complex.imCLM.integrable_comp hF_lim_int
    have hsplit := setIntegral_union (μ := volume) Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF_im_int.mono_set Ioc_subset_Ioi_self)
      (hF_im_int.mono_set (Ioi_subset_Ioi ha₀.le))
    rw [Ioc_union_Ioi_eq_Ioi ha₀.le] at hsplit
    have hzero : (∫ s in Set.Ioi a₀, (F_lim s).im) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hlt : a₀ < s := hs
      dsimp only [F_lim]
      simp only [hlt, ↓reduceIte, ← Complex.ofReal_mul, Complex.ofReal_im]
    have hcongr : EqOn (fun s : ℝ ↦ (F_lim s).im)
        (fun s : ℝ ↦ -Real.sin (Real.pi * α / 2) * (h' s * (a₀ - s) ^ (-(α / 2))))
        (Set.Ioo (0 : ℝ) a₀) := fun s hs ↦ by
      have hlt : ¬ a₀ < s := not_lt.mpr hs.2.le
      dsimp only [F_lim]
      simp only [hlt, ↓reduceIte]
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.im_ofReal_mul]
      have him_exp : (Complex.exp (-((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I)).im =
          -Real.sin (Real.pi * α / 2) := by
        rw [show -((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I =
            (((-(Real.pi * α / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      rw [him_exp]; ring
    rw [hsplit, hzero, add_zero, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
  rw [← him_eval]
  exact h_dc_im

private lemma neg_one_pow_mul_ringChoose_neg (b : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-b) n = (ascPochhammer ℝ n).eval b / (Nat.factorial n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℝ) ^ n * Ring.choose (-b) n * (Nat.factorial n : ℝ) =
        (ascPochhammer ℝ n).eval b :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (Nat.factorial n : ℝ) * (-hchoose) + (b + (n : ℝ)) * hprev

private lemma hasSum_one_sub_rpow_neg_real (b : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (Nat.factorial n : ℝ) * y ^ n)
      ((1 - y) ^ (-b)) := by
  have hy_ball : -y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hy
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hy_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg]

private lemma ascPochhammer_eval_nonneg {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
    exact mul_nonneg ih (by positivity)

private lemma eval_ascPochhammer_succ_left_real (k : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (k + 1)).eval a = a * (ascPochhammer ℝ k).eval (a + 1) := by
  have h1 : (Polynomial.X + 1 : Polynomial ℝ) =
      (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
    ascPochhammer_eval_comp]
  simp

private lemma beta_eq_gamma_div_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb,
    Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa) (by simpa),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  norm_cast

private lemma cutHypergeom_eval_beta_series {α a₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha₀ : 0 < a₀) :
    ∫ s in Set.Ioo (0 : ℝ) a₀,
      ((α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) -
        (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ))) * (a₀ - s) ^ (-(α / 2)) =
    (α / 2) * (1 + a₀) ^ (-(1 / 2 : ℝ)) * Real.Gamma (1 - α / 2) * Real.Gamma (α / 2) *
      ordinaryHypergeometric (1 / 2 : ℝ) (-α / 2) 1 (a₀ / (1 + a₀)) := by
  let x : ℝ := a₀ / (1 + a₀)
  have h1a₀ : 0 < 1 + a₀ := by linarith
  have hx_pos : 0 < x := div_pos ha₀ h1a₀
  have hx_lt : x < 1 := (div_lt_one h1a₀).mpr (by linarith)
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx_lt⟩
  let φ : ℝ → ℝ := fun t ↦ a₀ * (1 - t)
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) a₀ := by
    ext s
    simp only [mem_image, mem_Ioo, φ]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mul_pos ha₀ (sub_pos.mpr ht.2), by nlinarith⟩
    · rintro ⟨hs0, hsa⟩
      refine ⟨1 - s / a₀, ⟨sub_pos.mpr ((div_lt_one ha₀).mpr hsa),
        sub_lt_self 1 (div_pos hs0 ha₀)⟩, ?_⟩
      field_simp [ha₀.ne']
      ring
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ (-a₀) (Set.Ioo 0 1) t := fun t _ ↦ by
    have hd : HasDerivAt φ (a₀ * -1) t := by
      simpa [φ, id_eq] using ((hasDerivAt_id t).const_sub 1).const_mul a₀
    exact (hd.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn φ (Set.Ioo 0 1) := fun t₁ _ t₂ _ h ↦ by
    dsimp only [φ] at h
    linarith [mul_left_cancel₀ ha₀.ne' h]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  let f₁ : ℝ → ℝ := fun t ↦ t ^ (-(α / 2)) * (1 - t) ^ (α / 2 - 1) * (1 - x * t) ^ (-(1 / 2 : ℝ))
  let f₂ : ℝ → ℝ := fun t ↦ t ^ (-(α / 2)) * (1 - t) ^ (α / 2) * (1 - x * t) ^ (-(3 / 2 : ℝ))
  have hcongr : EqOn (fun t : ℝ ↦ |-a₀| • (((α / 2) * (φ t) ^ (α / 2 - 1) *
        (1 + φ t) ^ (-(1 / 2 : ℝ)) -
      (1 / 2 : ℝ) * (φ t) ^ (α / 2) * (1 + φ t) ^ (-(3 / 2 : ℝ))) * (a₀ - φ t) ^ (-(α / 2))))
      (fun t : ℝ ↦ ((α / 2) * (1 + a₀) ^ (-(1 / 2 : ℝ))) * f₁ t -
        ((1 / 2 : ℝ) * x * (1 + a₀) ^ (-(1 / 2 : ℝ))) * f₂ t)
      (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1xt : 0 < 1 - x * t := by nlinarith
    have h1p : 1 + φ t = (1 + a₀) * (1 - x * t) := by
      dsimp only [φ, x]
      field_simp [h1a₀.ne']
      ring
    have hasub : a₀ - φ t = a₀ * t := by dsimp only [φ]; ring
    have ha_pow1 : a₀ * a₀ ^ (α / 2 - 1) * a₀ ^ (-(α / 2)) = 1 := by
      nth_rw 1 [← Real.rpow_one a₀]
      rw [← Real.rpow_add ha₀, ← Real.rpow_add ha₀]
      norm_num
    have ha_pow2 : a₀ * a₀ ^ (α / 2) * a₀ ^ (-(α / 2)) = a₀ := by
      rw [mul_assoc, ← Real.rpow_add ha₀, add_neg_cancel, Real.rpow_zero, mul_one]
    have h1a₀_pow : a₀ * (1 + a₀) ^ (-(3 / 2 : ℝ)) = x * (1 + a₀) ^ (-(1 / 2 : ℝ)) := by
      have hsub1 : (1 + a₀) ^ (-(3 / 2 : ℝ)) = (1 + a₀)⁻¹ * (1 + a₀) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add h1a₀]
        congr 1; norm_num
      rw [hsub1]; dsimp only [x]; ring
    dsimp only
    rw [smul_eq_mul, abs_neg, abs_of_pos ha₀, h1p, hasub]
    dsimp only [φ, f₁, f₂]
    rw [Real.mul_rpow ha₀.le h1t.le, Real.mul_rpow ha₀.le h1t.le,
      Real.mul_rpow ha₀.le ht0.le, Real.mul_rpow h1a₀.le h1xt.le,
      Real.mul_rpow h1a₀.le h1xt.le]
    calc a₀ * (((α / 2) * (a₀ ^ (α / 2 - 1) * (1 - t) ^ (α / 2 - 1)) *
            ((1 + a₀) ^ (-(1 / 2 : ℝ)) * (1 - x * t) ^ (-(1 / 2 : ℝ))) -
          (1 / 2 : ℝ) * (a₀ ^ (α / 2) * (1 - t) ^ (α / 2)) *
            ((1 + a₀) ^ (-(3 / 2 : ℝ)) * (1 - x * t) ^ (-(3 / 2 : ℝ)))) *
          (a₀ ^ (-(α / 2)) * t ^ (-(α / 2))))
        = (α / 2) * (1 + a₀) ^ (-(1 / 2 : ℝ)) * (a₀ * a₀ ^ (α / 2 - 1) * a₀ ^ (-(α / 2))) *
            (t ^ (-(α / 2)) * (1 - t) ^ (α / 2 - 1) * (1 - x * t) ^ (-(1 / 2 : ℝ))) -
          (1 / 2 : ℝ) * (a₀ * (1 + a₀) ^ (-(3 / 2 : ℝ))) * (a₀ * a₀ ^ (α / 2) * a₀ ^ (-(α / 2))) *
            a₀⁻¹ * (t ^ (-(α / 2)) * (1 - t) ^ (α / 2) * (1 - x * t) ^ (-(3 / 2 : ℝ))) := by
          field_simp [ha₀.ne']
      _ = _ := by
          rw [ha_pow1, mul_one, ha_pow2, h1a₀_pow]
          field_simp [ha₀.ne']
  have hint_f1 : IntegrableOn f₁ (Set.Ioo (0 : ℝ) 1) := by
    have hb := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1 - α / 2) (b := α / 2)).mpr
      ⟨by linarith, half_pos hα0⟩
    have hm1 : Measurable f₁ :=
      ((measurable_id.pow_const (-(α / 2))).mul
        ((measurable_const.sub measurable_id).pow_const (α / 2 - 1))).mul
        ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const (-(1 / 2 : ℝ)))
    refine (hb.const_mul ((1 - x) ^ (-(1 / 2 : ℝ)))).mono' hm1.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1xt_pos : 0 < 1 - x * t := by nlinarith [ht.1, ht.2, hx_pos, hx_lt]
    have h1x_le : 1 - x ≤ 1 - x * t := by linarith [mul_le_of_le_one_right hx_pos.le ht.2.le]
    have h1xt : (1 - x * t) ^ (-(1 / 2 : ℝ)) ≤ (1 - x) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hx_lt) h1x_le (by norm_num)
    dsimp only [f₁]
    rw [Real.norm_of_nonneg (by positivity)]
    calc t ^ (-(α / 2)) * (1 - t) ^ (α / 2 - 1) * (1 - x * t) ^ (-(1 / 2 : ℝ))
        ≤ t ^ (-(α / 2)) * (1 - t) ^ (α / 2 - 1) * (1 - x) ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = (1 - x) ^ (-(1 / 2 : ℝ)) * (t ^ (1 - α / 2 - 1) * (1 - t) ^ (α / 2 - 1)) := by
          rw [show 1 - α / 2 - 1 = -(α / 2) by ring]
          ring
  have hint_f2 : IntegrableOn f₂ (Set.Ioo (0 : ℝ) 1) := by
    have hb := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1 - α / 2)
      (b := 1 + α / 2)).mpr ⟨by linarith, by linarith⟩
    have hm2 : Measurable f₂ :=
      ((measurable_id.pow_const (-(α / 2))).mul
        ((measurable_const.sub measurable_id).pow_const (α / 2))).mul
        ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const (-(3 / 2 : ℝ)))
    refine (hb.const_mul ((1 - x) ^ (-(3 / 2 : ℝ)))).mono' hm2.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1xt_pos : 0 < 1 - x * t := by nlinarith [ht.1, ht.2, hx_pos, hx_lt]
    have h1x_le : 1 - x ≤ 1 - x * t := by linarith [mul_le_of_le_one_right hx_pos.le ht.2.le]
    have h1xt : (1 - x * t) ^ (-(3 / 2 : ℝ)) ≤ (1 - x) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hx_lt) h1x_le (by norm_num)
    dsimp only [f₂]
    rw [Real.norm_of_nonneg (by positivity)]
    calc t ^ (-(α / 2)) * (1 - t) ^ (α / 2) * (1 - x * t) ^ (-(3 / 2 : ℝ))
        ≤ t ^ (-(α / 2)) * (1 - t) ^ (α / 2) * (1 - x) ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = (1 - x) ^ (-(3 / 2 : ℝ)) * (t ^ (1 - α / 2 - 1) * (1 - t) ^ (1 + α / 2 - 1)) := by
          rw [show 1 - α / 2 - 1 = -(α / 2) by ring, show 1 + α / 2 - 1 = α / 2 by ring]
          ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_sub (hint_f1.const_mul _) (hint_f2.const_mul _),
    integral_const_mul, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ioc_eq_integral_Ioo (f := f₂),
    ← intervalIntegral.integral_of_le (f := f₂) zero_le_one]
  let c₁ : ℕ → ℝ := fun n ↦ (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (Nat.factorial n : ℝ) * x ^ n
  let c₂ : ℕ → ℝ := fun n ↦ (ascPochhammer ℝ n).eval (3 / 2 : ℝ) / (Nat.factorial n : ℝ) * x ^ n
  have hc₁_sum : Summable (fun n ↦ ‖c₁ n‖) := by
    refine (hasSum_one_sub_rpow_neg_real (1 / 2) hx_abs).summable.congr fun n ↦ ?_
    dsimp only [c₁]
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (ascPochhammer_eval_nonneg (by norm_num) n)
      (Nat.cast_nonneg _)) (pow_nonneg hx_pos.le _))]
  have hc₂_sum : Summable (fun n ↦ ‖c₂ n‖) := by
    refine (hasSum_one_sub_rpow_neg_real (3 / 2) hx_abs).summable.congr fun n ↦ ?_
    dsimp only [c₂]
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (ascPochhammer_eval_nonneg (by norm_num) n)
      (Nat.cast_nonneg _)) (pow_nonneg hx_pos.le _))]
  have hJ1 : HasSum (fun n : ℕ ↦ ProbabilityTheory.beta (1 - α / 2 + (n : ℝ)) (α / 2) * c₁ n)
      (∫ t in (0 : ℝ)..1, f₁ t) := by
    refine hasSum_beta_power_series (a := 1 - α / 2) (q := α / 2) (by linarith) (half_pos hα0)
      hc₁_sum fun t ht ↦ ?_
    have hxt : |x * t| < 1 := by
      rw [abs_mul, abs_of_pos hx_pos, abs_of_pos ht.1]
      nlinarith [ht.2, hx_lt]
    refine ((hasSum_one_sub_rpow_neg_real (1 / 2) hxt).mul_left
      (t ^ (-(α / 2)) * (1 - t) ^ (α / 2 - 1))).congr_fun fun n ↦ ?_
    dsimp only [c₁, f₁]
    simp only [smul_eq_mul, mul_pow, show 1 - α / 2 - 1 = -(α / 2) by ring]
    ring
  have hJ2 : HasSum
      (fun n : ℕ ↦ ProbabilityTheory.beta (1 - α / 2 + (n : ℝ)) (1 + α / 2) * c₂ n)
      (∫ t in (0 : ℝ)..1, f₂ t) := by
    refine hasSum_beta_power_series (a := 1 - α / 2) (q := 1 + α / 2) (by linarith) (by linarith)
      hc₂_sum fun t ht ↦ ?_
    have hxt : |x * t| < 1 := by
      rw [abs_mul, abs_of_pos hx_pos, abs_of_pos ht.1]
      nlinarith [ht.2, hx_lt]
    refine ((hasSum_one_sub_rpow_neg_real (3 / 2) hxt).mul_left
      (t ^ (-(α / 2)) * (1 - t) ^ (α / 2))).congr_fun fun n ↦ ?_
    dsimp only [c₂, f₂]
    simp only [smul_eq_mul, mul_pow, show 1 - α / 2 - 1 = -(α / 2) by ring,
      show 1 + α / 2 - 1 = α / 2 by ring]
    ring
  let t₂ : ℕ → ℝ := fun n ↦ if n = 0 then 0 else
    (1 / 2 : ℝ) * x * (ProbabilityTheory.beta (1 - α / 2 + (n - 1 : ℕ)) (1 + α / 2) * c₂ (n - 1))
  have ht₂ : HasSum t₂ ((1 / 2 : ℝ) * x * ∫ t in (0 : ℝ)..1, f₂ t) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, t₂, ↓reduceIte, sub_zero,
      Nat.add_one_ne_zero, Nat.add_sub_cancel]
    exact hJ2.mul_left ((1 / 2 : ℝ) * x)
  have hdiff := (hJ1.mul_left (α / 2)).sub ht₂
  have hhg := (hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (-α / 2) 1
    (by simpa [Real.norm_eq_abs] using hx_abs)).mul_left
    ((α / 2) * Real.Gamma (1 - α / 2) * Real.Gamma (α / 2))
  have heq_sum : (α / 2) * (∫ t in (0 : ℝ)..1, f₁ t) -
        (1 / 2 : ℝ) * x * (∫ t in (0 : ℝ)..1, f₂ t) =
      (α / 2) * Real.Gamma (1 - α / 2) * Real.Gamma (α / 2) *
        ordinaryHypergeometric (1 / 2 : ℝ) (-α / 2) 1 x := by
    refine hdiff.unique (hhg.congr_fun fun n ↦ ?_)
    have hGa : Real.Gamma (α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hα0)).ne'
    have hG1a : Real.Gamma (1 - α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have h1a_ne : ∀ j : ℕ, (1 - α / 2 : ℝ) ≠ -(j : ℝ) := fun j h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) j]
    cases n with
    | zero =>
      simp [t₂, c₁, add_zero,
        beta_eq_gamma_div_real (by linarith : 0 < 1 - α / 2) (half_pos hα0),
        show (1 - α / 2) + α / 2 = 1 by ring, Real.Gamma_one,
        ordinaryHypergeometricCoefficient]
      ring
    | succ k =>
      dsimp only [t₂, c₁, c₂]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hk_pos1 : 0 < 1 - α / 2 + ((k + 1 : ℕ) : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
      have hk_pos0 : 0 < 1 - α / 2 + (k : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [beta_eq_gamma_div_real hk_pos1 (half_pos hα0),
        beta_eq_gamma_div_real hk_pos0 (by linarith)]
      have hG_add : Real.Gamma (1 - α / 2 + (k + 1 : ℕ)) =
          (1 - α / 2 + (k : ℝ)) * Real.Gamma (1 - α / 2 + (k : ℕ)) := by
        rw [show 1 - α / 2 + ((k + 1 : ℕ) : ℝ) = (1 - α / 2 + (k : ℕ)) + 1 by push_cast; ring,
          Real.Gamma_add_one hk_pos0.ne']
      have hG_k : Real.Gamma (1 - α / 2 + (k : ℕ)) =
          (ascPochhammer ℝ k).eval (1 - α / 2) * Real.Gamma (1 - α / 2) := by
        rw [← Real.Gamma_add_nat_div_Gamma_eq (1 - α / 2) h1a_ne, div_mul_cancel₀ _ hG1a]
      have hG_a : Real.Gamma (1 + α / 2) = (α / 2) * Real.Gamma (α / 2) := by
        rw [add_comm, Real.Gamma_add_one (half_pos hα0).ne']
      have hG_den1 : Real.Gamma (1 - α / 2 + (k + 1 : ℕ) + α / 2) =
          (Nat.factorial (k + 1) : ℝ) := by
        rw [show 1 - α / 2 + ((k + 1 : ℕ) : ℝ) + α / 2 = ((k + 1 : ℕ) : ℝ) + 1 by ring,
          Real.Gamma_nat_eq_factorial]
      have hG_den2 : Real.Gamma (1 - α / 2 + (k : ℕ) + (1 + α / 2)) =
          (Nat.factorial (k + 1) : ℝ) := by
        rw [show 1 - α / 2 + (k : ℝ) + (1 + α / 2) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
          Real.Gamma_nat_eq_factorial]
      have hpoch_half : (1 / 2 : ℝ) * (ascPochhammer ℝ k).eval (3 / 2 : ℝ) =
          (ascPochhammer ℝ (k + 1)).eval (1 / 2 : ℝ) := by
        rw [eval_ascPochhammer_succ_left_real k (1 / 2 : ℝ)]
        norm_num
      have hpoch_a : (ascPochhammer ℝ (k + 1)).eval (-α / 2) =
          (-α / 2) * (ascPochhammer ℝ k).eval (1 - α / 2) := by
        rw [eval_ascPochhammer_succ_left_real k (-α / 2)]
        congr 2; ring
      have hk_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hfac_rel : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hG_add, hG_k, hG_a, hG_den1, hG_den2, ordinaryHypergeometricCoefficient,
        ascPochhammer_eval_one, hpoch_a, pow_succ]
      symm
      calc (α / 2) * Real.Gamma (1 - α / 2) * Real.Gamma (α / 2) *
            ((Nat.factorial (k + 1) : ℝ)⁻¹ * (ascPochhammer ℝ (k + 1)).eval (1 / 2) *
              (-α / 2 * (ascPochhammer ℝ k).eval (1 - α / 2)) * (Nat.factorial (k + 1) : ℝ)⁻¹ *
              (x ^ k * x))
          = ((α / 2) * ((1 - α / 2 + (k : ℝ)) * ((ascPochhammer ℝ k).eval (1 - α / 2) *
                Real.Gamma (1 - α / 2)) * Real.Gamma (α / 2) / (Nat.factorial (k + 1) : ℝ)) *
              ((ascPochhammer ℝ (k + 1)).eval (1 / 2) / (Nat.factorial (k + 1) : ℝ) *
                (x ^ k * x))) -
            (1 / 2 : ℝ) * x * (((ascPochhammer ℝ k).eval (1 - α / 2) * Real.Gamma (1 - α / 2)) *
                ((α / 2) * Real.Gamma (α / 2)) / (Nat.factorial (k + 1) : ℝ) *
              ((ascPochhammer ℝ k).eval (3 / 2) / (Nat.factorial k : ℝ) * x ^ k)) := by
            rw [← hpoch_half, hfac_rel]
            field_simp [hk_ne]
            ring
        _ = _ := by ring
  calc (α / 2) * (1 + a₀) ^ (-(1 / 2 : ℝ)) * (∫ t in (0 : ℝ)..1, f₁ t) -
        (1 / 2 : ℝ) * x * (1 + a₀) ^ (-(1 / 2 : ℝ)) * (∫ t in (0 : ℝ)..1, f₂ t)
      = (1 + a₀) ^ (-(1 / 2 : ℝ)) * ((α / 2) * (∫ t in (0 : ℝ)..1, f₁ t) -
          (1 / 2 : ℝ) * x * (∫ t in (0 : ℝ)..1, f₂ t)) := by
        ring
    _ = (1 + a₀) ^ (-(1 / 2 : ℝ)) * ((α / 2) * Real.Gamma (1 - α / 2) * Real.Gamma (α / 2) *
          ordinaryHypergeometric (1 / 2 : ℝ) (-α / 2) 1 x) := by rw [heq_sum]
    _ = _ := by ring

/-- Lower-cut Gauss hypergeometric representation of the relative-angle kernel `K_\alpha(\xi)`
(Section 4, lines 384–387): for `0 < \alpha < 1` and `\xi \in (0, \pi/2) \setminus \{\pi/4\}`,
`K_\alpha(\xi)` is the limit as `\varepsilon \to 0^+` of the imaginary part of
`₂F₁((2 + α)/2, 1/2; (3 + α)/2; w - i ε)` times the algebraic Gamma prefactor. -/
theorem angularKernel_eq_cutHypergeom_im {α ξ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) (hne : ξ ≠ Real.pi / 4) :
    let w : ℝ := ((1 + Real.sin (2 * ξ)) / Real.cos (2 * ξ)) ^ 2;
    Tendsto (fun ε : ℝ ↦
      -(2 * Real.sqrt Real.pi * Real.Gamma ((2 + α) / 2) / Real.Gamma ((3 + α) / 2)) *
        ((1 + Real.sin (2 * ξ)) ^ ((2 + α) / 2) / |Real.cos (2 * ξ)|) *
        (Complex.ordinaryHypergeometricCut (((2 + α) / 2 : ℝ) : ℂ) (1 / 2 : ℂ)
          (((3 + α) / 2 : ℝ) : ℂ) ((w : ℂ) - (ε : ℂ) * Complex.I)).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (angularKernel α ξ)) := by
  intro w
  obtain ⟨hS_pos, hS_lt, hC_ne, _, hw_gt, hratio, hrpow⟩ := trig_cutHypergeom_setup hξ hne
  set a₀ : ℝ := w - 1
  have ha₀ : 0 < a₀ := sub_pos.mpr hw_gt
  have h1S : 0 < 1 + Real.sin (2 * ξ) := by linarith
  have hG2a : Real.Gamma ((2 + α) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3a : Real.Gamma ((3 + α) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  let P : ℝ := -(2 * Real.sqrt Real.pi * Real.Gamma ((2 + α) / 2) / Real.Gamma ((3 + α) / 2)) *
    ((1 + Real.sin (2 * ξ)) ^ ((2 + α) / 2) / |Real.cos (2 * ξ)|)
  let I_lim : ℝ := -Real.sin (Real.pi * α / 2) * ∫ s in Set.Ioo (0 : ℝ) a₀,
    ((α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) -
      (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ))) * (a₀ - s) ^ (-(α / 2))
  have h_tend := (cutHypergeom_tendsto_eps hα0 hα1 ha₀).const_mul
    (P * (Real.Gamma ((3 + α) / 2) / (Real.sqrt Real.pi * Real.Gamma ((2 + α) / 2))) * (2 / α))
  have h_ev : (fun ε : ℝ ↦ P *
      (Complex.ordinaryHypergeometricCut (((2 + α) / 2 : ℝ) : ℂ) (1 / 2 : ℂ)
        (((3 + α) / 2 : ℝ) : ℂ) ((w : ℂ) - (ε : ℂ) * Complex.I)).im) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ P *
        (Real.Gamma ((3 + α) / 2) / (Real.sqrt Real.pi * Real.Gamma ((2 + α) / 2))) *
        (2 / α) * (∫ s in Set.Ioi (0 : ℝ),
          (((α / 2) * s ^ (α / 2 - 1) * (1 + s) ^ (-(1 / 2 : ℝ)) -
            (1 / 2 : ℝ) * s ^ (α / 2) * (1 + s) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
            ((s : ℂ) - (a₀ : ℂ) + (ε : ℂ) * Complex.I) ^ ((-(α / 2) : ℝ) : ℂ)).im := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h_eq := cutHypergeom_eq_Ioi_integral (w := w) hα0 hε
    dsimp only at h_eq
    rw [h_eq, cutHypergeom_Ioi_ibp (a₀ := a₀) hα0 hε, ← mul_assoc]
    have hpreC : ((Real.Gamma ((3 + α) / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((2 + α) / 2)) : ℝ) : ℂ) * (2 / (α : ℂ)) =
        ((Real.Gamma ((3 + α) / 2) /
          (Real.sqrt Real.pi * Real.Gamma ((2 + α) / 2)) * (2 / α) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hpreC, Complex.im_ofReal_mul]
    ring
  convert h_tend.congr' h_ev.symm using 2
  rw [cutHypergeom_eval_beta_series hα0 hα1 ha₀, hratio, hrpow,
    angularKernel_eq_ordinaryHypergeometric hξ hne]
  have h_refl : Real.Gamma (α / 2) * Real.Gamma (1 - α / 2) =
      Real.pi / Real.sin (Real.pi * (α / 2)) := Real.Gamma_mul_Gamma_one_sub (α / 2)
  have hsin_pos : 0 < Real.sin (Real.pi * α / 2) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    nlinarith [Real.pi_pos]
  have hsin_eq : Real.sin (Real.pi * (α / 2)) = Real.sin (Real.pi * α / 2) := by
    congr 1; ring
  have hpow_simp : (1 + Real.sin (2 * ξ)) ^ ((2 + α) / 2) * (1 + Real.sin (2 * ξ))⁻¹ =
      (1 + Real.sin (2 * ξ)) ^ (α / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1S]
    congr 1; ring
  rw [hsin_eq] at h_refl
  dsimp only [P]
  symm
  calc -(2 * Real.sqrt Real.pi * Real.Gamma ((2 + α) / 2) / Real.Gamma ((3 + α) / 2)) *
        ((1 + Real.sin (2 * ξ)) ^ ((2 + α) / 2) / |Real.cos (2 * ξ)|) *
        (Real.Gamma ((3 + α) / 2) / (Real.sqrt Real.pi * Real.Gamma ((2 + α) / 2))) *
        (2 / α) *
        (-Real.sin (Real.pi * α / 2) * ((α / 2) * (|Real.cos (2 * ξ)| / (1 + Real.sin (2 * ξ))) *
          Real.Gamma (1 - α / 2) * Real.Gamma (α / 2) *
          ordinaryHypergeometric (1 / 2 : ℝ) (-α / 2) 1
            (2 * Real.sin (2 * ξ) / (1 + Real.sin (2 * ξ)))))
      = 2 * (Real.sin (Real.pi * α / 2) * (Real.Gamma (α / 2) * Real.Gamma (1 - α / 2))) *
          ((1 + Real.sin (2 * ξ)) ^ ((2 + α) / 2) * (1 + Real.sin (2 * ξ))⁻¹) *
          ordinaryHypergeometric (1 / 2 : ℝ) (-α / 2) 1
            (2 * Real.sin (2 * ξ) / (1 + Real.sin (2 * ξ))) := by
        field_simp [hG2a, hG3a, hsqrt_pi, abs_ne_zero.mpr hC_ne, hα0.ne']
    _ = _ := by
        rw [h_refl, mul_div_cancel₀ _ hsin_pos.ne', hpow_simp]

end

end Papers.arxiv_2309_14023
