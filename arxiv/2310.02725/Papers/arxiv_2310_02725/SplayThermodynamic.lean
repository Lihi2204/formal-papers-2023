module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Nicks, Robert Allen, Stephen
   Coombes, "Insights into oscillator network dynamics using a phase-isostable framework",
   arXiv:2310.02725v1, https://arxiv.org/abs/2310.02725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2310_02725.SplayFinite

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.UniformSpace.Compact

/-!
# Large-`N` Thermodynamic Limit of the Splay State

Thermodynamic ($N \to \infty$) continuum limit of the globally coupled splay state and its
Fourier-mode stability eigenvalues in Nicks, Allen, and Coombes, *Insights into oscillator network
dynamics using a phase-isostable framework* (`arXiv:2310.02725v1`).

As $N \to \infty$, normalized discrete splay sums $(1 / N) \sum_{j=0}^{N-1} f(2\pi j / N)$ of
continuous functions converge by uniform continuity on $[0, 2\pi]$ to the interval average
$(2\pi)^{-1} \int_0^{2\pi} f(t)\,\mathrm{d}t$. Expressing Fourier modes via the canonical
`phaseFourierCoeff` from `Defs`, integration by parts on $2\pi$-periodic $C^1$ interaction
functions yields $(H_k')_{-q} = -i q (H_k)_{-q}$ and $(H_k')_0 = 0$. Consequently, the finite-$N$
splay isostable coordinate `splayPsi`, collective frequency `splayOmega`, and block eigenvalues
`splayLambda1` .. `splayLambda4` converge as $N \to \infty$ to closed-form Fourier-coefficient
limits `largeNSplayPsi`, `largeNSplayOmega`, and `largeNSplayLambda1` .. `largeNSplayLambda4`,
whose phase-only specialization ($\Psi = 0$) recovers $\mathrm{Re}(\lambda_q^{(1)}) =
\varepsilon q\,\mathrm{Im}((H_1)_{-q})$.

## Main declarations

- `Papers.«arxiv-2310.02725».phaseFourierCoeff_deriv_neg`, `phaseFourierCoeff_deriv_zero`:
  integration-by-parts identities $(f')_{-q} = -i q (f)_{-q}$ and $(f')_0 = 0$ for $2\pi$-periodic
  $C^1$ functions on `phaseFourierCoeff`.
- `Papers.«arxiv-2310.02725».tendsto_riemannSum_periodic`: uniform Riemann-sum convergence
  $(1 / N) \sum_{j=0}^{N-1} f(2\pi j / N) \to (2\pi)^{-1} \int_0^{2\pi} f(t)\,\mathrm{d}t$ for
  continuous $f : \mathbb{R} \to \mathbb{C}$.
- `Papers.«arxiv-2310.02725».largeNSplayPsi`, `largeNSplayOmega`,
  `largeNSplayLambda1` .. `largeNSplayLambda4`: large-$N$ thermodynamic limits of the splay
  isostable coordinate, collective frequency, and Fourier-mode block eigenvalues.
- `Papers.«arxiv-2310.02725».tendsto_splayPsi`, `tendsto_splayOmega`,
  `tendsto_splayLambda1` .. `tendsto_splayLambda4`: convergence theorems as $N \to \infty$.
- `Papers.«arxiv-2310.02725».re_largeNSplayLambda1_zero`: phase-only ($\Psi = 0$) real-part
  identity $\mathrm{Re}(\lambda_q^{(1)}) = \varepsilon q\,\mathrm{Im}((H_1)_{-q})$.

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`):
- `\label{sec:splay}` (large-$N$ Riemann-sum reduction and `\label{eq:largeNsplay}`):
  `tendsto_riemannSum_periodic`, `largeNSplayPsi`, `largeNSplayOmega`, `tendsto_splayPsi`,
  `tendsto_splayOmega`.
- `\label{eqs:lambda}` (`\label{eq:lambda1}`–`\label{eq:lambda4}`) and phase-only thermodynamic
  splay stability reduction: `phaseFourierCoeff_deriv_neg`, `phaseFourierCoeff_deriv_zero`,
  `largeNSplayLambda1` .. `largeNSplayLambda4`, `tendsto_splayLambda1` .. `tendsto_splayLambda4`,
  `re_largeNSplayLambda1_zero`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_02725

open Filter MeasureTheory Topology
open scoped BigOperators

section SplayLargeN

/-- Integration by parts for Fourier coefficients of $2\pi$-periodic $C^1$ functions:
$(f')_{-q} = -i q (f)_{-q}$. -/
theorem phaseFourierCoeff_deriv_neg {f : ℝ → ℝ} (hper : Function.Periodic f (2 * Real.pi))
    (hdiff : ∀ t : ℝ, DifferentiableAt ℝ f t) (hcont : Continuous (deriv f)) (q : ℤ) :
    phaseFourierCoeff (deriv f) (-q) = -Complex.I * (q : ℂ) * phaseFourierCoeff f (-q) := by
  rw [phaseFourierCoeff_eq_integral, phaseFourierCoeff_eq_integral]
  let u : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * ((-q : ℤ) : ℂ) * (t : ℂ))
  let v : ℝ → ℂ := fun t ↦ (f t : ℂ)
  have hu : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt u (Complex.I * (q : ℂ) * u t) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (-Complex.I * ((-q : ℤ) : ℂ)) * (s : ℂ))
        (-Complex.I * ((-q : ℤ) : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * ((-q : ℤ) : ℂ))
    have hexp :
        HasDerivAt u
          (Complex.exp (-Complex.I * ((-q : ℤ) : ℂ) * (t : ℂ)) * (-Complex.I * ((-q : ℤ) : ℂ)))
          t :=
      hlin.cexp
    have hcoeff :
        Complex.exp (-Complex.I * ((-q : ℤ) : ℂ) * (t : ℂ)) * (-Complex.I * ((-q : ℤ) : ℂ)) =
          Complex.I * (q : ℂ) * u t := by
      dsimp only [u]
      rw [Int.cast_neg]
      ring
    rwa [hcoeff] at hexp
  have hv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt v ((deriv f t : ℝ) : ℂ) t :=
    fun t _ ↦ (hdiff t).hasDerivAt.ofReal_comp
  have hu' : IntervalIntegrable (fun t ↦ Complex.I * (q : ℂ) * u t) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun t ↦ Complex.I * (q : ℂ) * u t).intervalIntegrable
      0 (2 * Real.pi)
  have hv' : IntervalIntegrable (fun t ↦ ((deriv f t : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp hcont).intervalIntegrable 0 (2 * Real.pi)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hub : u (2 * Real.pi) = 1 := by
    dsimp only [u]
    have harg : -Complex.I * ((-q : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hua : u 0 = 1 := by simp [u]
  have hvb : v (2 * Real.pi) = v 0 := by
    dsimp only [v]
    rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hper 0]
  have hcomm_lhs :
      ∫ t in (0 : ℝ)..(2 * Real.pi), ((deriv f t : ℝ) : ℂ) * u t =
        ∫ t in (0 : ℝ)..(2 * Real.pi), u t * ((deriv f t : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun t _ ↦ mul_comm ((deriv f t : ℝ) : ℂ) (u t)
  have hcomm_rhs :
      ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.I * (q : ℂ) * u t * v t =
        Complex.I * (q : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi), v t * u t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  change (2 * (Real.pi : ℂ))⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ((deriv f t : ℝ) : ℂ) * u t =
    -Complex.I * (q : ℂ) * ((2 * (Real.pi : ℂ))⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), v t * u t)
  rw [hcomm_lhs, hibp, hub, hua, hvb, one_mul, sub_self, zero_sub, hcomm_rhs]
  ring

/-- The zeroth Fourier coefficient of the derivative of a $2\pi$-periodic $C^1$ function
vanishes: $(f')_0 = 0$. -/
theorem phaseFourierCoeff_deriv_zero {f : ℝ → ℝ} (hper : Function.Periodic f (2 * Real.pi))
    (hdiff : ∀ t : ℝ, DifferentiableAt ℝ f t) (hcont : Continuous (deriv f)) :
    phaseFourierCoeff (deriv f) 0 = 0 := by
  simpa using phaseFourierCoeff_deriv_neg hper hdiff hcont 0

/-- Uniform Riemann-sum convergence on $[0, 2\pi]$: for any continuous $f : \mathbb{R} \to
\mathbb{C}$, $(1 / N) \sum_{j=0}^{N-1} f(2\pi j / N)$ converges to
$(2\pi)^{-1} \int_0^{2\pi} f(t)\,\mathrm{d}t$ as $N \to \infty$. -/
theorem tendsto_riemannSum_periodic {f : ℝ → ℂ} (hcont : Continuous f) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * ∑ j : Fin N, f (2 * Real.pi * (j : ℕ) / N))
      atTop (𝓝 ((2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t)) := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi.ne'
  have hpiC_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi_ne
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Real.pi / δ)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN))
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hNC_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_ne
  have hstep_lt : 2 * Real.pi / N < δ := by
    have hgt : 2 * Real.pi / δ < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
    rw [div_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ hδ] at hgt
    linarith
  let a : ℕ → ℝ := fun k ↦ 2 * Real.pi * k / N
  have hdiff_a : ∀ k : ℕ, a (k + 1) - a k = 2 * Real.pi / N := fun k ↦ by
    dsimp only [a]
    push_cast
    field_simp [hN_ne]
    ring
  have hint_split :
      ∫ t in (0 : ℝ)..(2 * Real.pi), f t =
        ∑ k ∈ Finset.range N, ∫ t in a k..a (k + 1), f t := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := a) (n := N) (f := f) fun k _ ↦ hcont.intervalIntegrable _ _
    rw [show a 0 = 0 by simp [a],
      show a N = 2 * Real.pi by dsimp only [a]; field_simp [hN_ne]] at hadj
    exact hadj.symm
  have hconst_int : ∀ k : ℕ,
      ∫ _ in a k..a (k + 1), f (a k) = ((2 * Real.pi / N : ℝ) : ℂ) * f (a k) := fun k ↦ by
    rw [intervalIntegral.integral_const, Complex.real_smul, hdiff_a k]
  have hriem : (N : ℂ)⁻¹ * ∑ j : Fin N, f (2 * Real.pi * (j : ℕ) / N) =
      (2 * Real.pi : ℂ)⁻¹ * ∑ k ∈ Finset.range N, ∫ _ in a k..a (k + 1), f (a k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f (a k)) N]
    simp_rw [hconst_int]
    rw [← Finset.mul_sum, ← mul_assoc]
    congr 1
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
    field_simp [hpiC_ne, hNC_ne]
  rw [dist_eq_norm, hriem, hint_split, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  have hterm_le : ∀ k ∈ Finset.range N,
      ‖(∫ _ in a k..a (k + 1), f (a k)) - ∫ t in a k..a (k + 1), f t‖ ≤
        (ε / 2) * (2 * Real.pi / N) := fun k hk ↦ by
    have hk_lt : k < N := Finset.mem_range.mp hk
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
    have hle : a k ≤ a (k + 1) := by linarith [hdiff_a k, div_pos hpi hN_pos]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
      (f := fun t ↦ f (a k) - f t) (C := ε / 2) fun t ht ↦ by
        rw [Set.uIoc_of_le hle] at ht
        have hak_mem : a k ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
          ⟨by dsimp only [a]; positivity, by
            dsimp only [a]
            rw [div_le_iff₀ hN_pos]
            have : (k : ℝ) ≤ N := by exact_mod_cast hk_lt.le
            nlinarith⟩
        have ht_mem : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
          ⟨le_trans hak_mem.1 ht.1.le, le_trans ht.2 (by
            dsimp only [a]
            rw [div_le_iff₀ hN_pos]
            have : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk_lt
            nlinarith)⟩
        have hdt : dist (a k) t < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1.le), neg_sub]
          linarith [ht.2, hdiff_a k, hstep_lt]
        have hlt := hdist (a k) hak_mem t ht_mem hdt
        rw [dist_eq_norm] at hlt
        exact hlt.le
    simpa only [hdiff_a k, abs_of_pos (div_pos hpi hN_pos)] using hnorm
  have hsum_le :
      ‖∑ k ∈ Finset.range N, ((∫ _ in a k..a (k + 1), f (a k)) - ∫ t in a k..a (k + 1), f t)‖ ≤
        (ε / 2) * (2 * Real.pi) := by
    calc ‖∑ k ∈ Finset.range N, ((∫ _ in a k..a (k + 1), f (a k)) - ∫ t in a k..a (k + 1), f t)‖
        ≤ ∑ k ∈ Finset.range N,
            ‖(∫ _ in a k..a (k + 1), f (a k)) - ∫ t in a k..a (k + 1), f t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, (ε / 2) * (2 * Real.pi / N) := Finset.sum_le_sum hterm_le
      _ = (ε / 2) * (2 * Real.pi) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hN_ne]
  have hpi_norm : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hpi.le]
  rw [hpi_norm]
  calc (2 * Real.pi)⁻¹ * ‖∑ k ∈ Finset.range N,
        ((∫ _ in a k..a (k + 1), f (a k)) - ∫ t in a k..a (k + 1), f t)‖
      ≤ (2 * Real.pi)⁻¹ * ((ε / 2) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpi.le)
    _ = ε / 2 := by field_simp [hpi_ne]
    _ < ε := half_lt_self hε

/-- Large-$N$ thermodynamic limit $\Psi = -\varepsilon (H_4)_0 / (\kappa + \varepsilon ((H_5)_0 +
(H_6)_0))$ of the splay isostable coordinate. -/
noncomputable def largeNSplayPsi (κ ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) : ℝ :=
  -(ε * ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₄ t)) /
    (κ + ε * (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₅ t) +
      ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₆ t)))

/-- Large-$N$ thermodynamic limit $\Omega = \omega + \varepsilon ((H_1)_0 + \Psi ((H_2)_0 +
(H_3)_0))$ of the splay collective frequency. -/
noncomputable def largeNSplayOmega (ω κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) : ℝ :=
  ω + ε * (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₁ t) +
    largeNSplayPsi κ ε H₄ H₅ H₆ *
      (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₂ t) +
        ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₃ t)))

/-- Large-$N$ thermodynamic limit $\lambda_q^{(1)} = -\varepsilon i q ((H_1)_{-q} + \Psi
((H_2)_{-q} + (H_3)_{-q}))$ of the first splay block eigenvalue. -/
noncomputable def largeNSplayLambda1 (ε : ℝ) (H₁ H₂ H₃ : ℝ → ℝ) (Ψ : ℝ) (q : ℕ) : ℂ :=
  -(ε : ℂ) * Complex.I * (q : ℂ) *
    (phaseFourierCoeff H₁ (-q) +
      (Ψ : ℂ) * (phaseFourierCoeff H₂ (-q) + phaseFourierCoeff H₃ (-q)))

/-- Large-$N$ thermodynamic limit $\lambda_q^{(2)} = \varepsilon ((H_3)_{-q} + (H_2)_0)$ of the
second splay block eigenvalue. -/
noncomputable def largeNSplayLambda2 (ε : ℝ) (H₂ H₃ : ℝ → ℝ) (q : ℕ) : ℂ :=
  (ε : ℂ) * (phaseFourierCoeff H₃ (-q) + phaseFourierCoeff H₂ 0)

/-- Large-$N$ thermodynamic limit $\lambda_q^{(3)} = -\varepsilon i q ((H_4)_{-q} + \Psi
((H_5)_{-q} + (H_6)_{-q}))$ of the third splay block eigenvalue. -/
noncomputable def largeNSplayLambda3 (ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) (q : ℕ) : ℂ :=
  -(ε : ℂ) * Complex.I * (q : ℂ) *
    (phaseFourierCoeff H₄ (-q) +
      (Ψ : ℂ) * (phaseFourierCoeff H₅ (-q) + phaseFourierCoeff H₆ (-q)))

/-- Large-$N$ thermodynamic limit $\lambda_q^{(4)} = \kappa + \varepsilon ((H_6)_{-q} + (H_5)_0)$
of the fourth splay block eigenvalue. -/
noncomputable def largeNSplayLambda4 (κ ε : ℝ) (H₅ H₆ : ℝ → ℝ) (q : ℕ) : ℂ :=
  (κ : ℂ) + (ε : ℂ) * (phaseFourierCoeff H₆ (-q) + phaseFourierCoeff H₅ 0)

theorem largeNSplayPsi_def (κ ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) :
    largeNSplayPsi κ ε H₄ H₅ H₆ =
      -(ε * ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₄ t)) /
        (κ + ε * (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₅ t) +
          ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₆ t))) :=
  rfl

theorem largeNSplayOmega_def (ω κ ε : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) :
    largeNSplayOmega ω κ ε H₁ H₂ H₃ H₄ H₅ H₆ =
      ω + ε * (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₁ t) +
        largeNSplayPsi κ ε H₄ H₅ H₆ *
          (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₂ t) +
            ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₃ t))) :=
  rfl

theorem largeNSplayLambda1_def (ε : ℝ) (H₁ H₂ H₃ : ℝ → ℝ) (Ψ : ℝ) (q : ℕ) :
    largeNSplayLambda1 ε H₁ H₂ H₃ Ψ q =
      -(ε : ℂ) * Complex.I * (q : ℂ) *
        (phaseFourierCoeff H₁ (-q) +
          (Ψ : ℂ) * (phaseFourierCoeff H₂ (-q) + phaseFourierCoeff H₃ (-q))) :=
  rfl

theorem largeNSplayLambda2_def (ε : ℝ) (H₂ H₃ : ℝ → ℝ) (q : ℕ) :
    largeNSplayLambda2 ε H₂ H₃ q =
      (ε : ℂ) * (phaseFourierCoeff H₃ (-q) + phaseFourierCoeff H₂ 0) :=
  rfl

theorem largeNSplayLambda3_def (ε : ℝ) (H₄ H₅ H₆ : ℝ → ℝ) (Ψ : ℝ) (q : ℕ) :
    largeNSplayLambda3 ε H₄ H₅ H₆ Ψ q =
      -(ε : ℂ) * Complex.I * (q : ℂ) *
        (phaseFourierCoeff H₄ (-q) +
          (Ψ : ℂ) * (phaseFourierCoeff H₅ (-q) + phaseFourierCoeff H₆ (-q))) :=
  rfl

theorem largeNSplayLambda4_def (κ ε : ℝ) (H₅ H₆ : ℝ → ℝ) (q : ℕ) :
    largeNSplayLambda4 κ ε H₅ H₆ q =
      (κ : ℂ) + (ε : ℂ) * (phaseFourierCoeff H₆ (-q) + phaseFourierCoeff H₅ 0) :=
  rfl

private lemma tendsto_splayBeta_div_nat {H : ℝ → ℝ} (hcont : Continuous H) :
    Tendsto (fun N : ℕ ↦ splayBeta N H / N) atTop
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H t)) := by
  have hre := (Complex.continuous_re.tendsto _).comp
    (tendsto_riemannSum_periodic (f := fun t ↦ (H t : ℂ)) (Complex.continuous_ofReal.comp hcont))
  have hlhs : (fun N : ℕ ↦
      (((N : ℂ)⁻¹ * ∑ j : Fin N, (H (2 * Real.pi * (j : ℕ) / N) : ℂ)).re)) =
      fun N : ℕ ↦ splayBeta N H / N := by
    ext N
    rw [splayBeta_def, ← Complex.ofReal_sum,
      show (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by simp, ← Complex.ofReal_mul, Complex.ofReal_re,
      inv_mul_eq_div]
    rfl
  have hrhs : ((2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), (H t : ℂ)).re =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H t := by
    rw [intervalIntegral.integral_ofReal,
      show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by
        simp [Complex.ofReal_inv, Complex.ofReal_mul], ← Complex.ofReal_mul, Complex.ofReal_re]
  simpa only [Function.comp_def, hlhs, hrhs] using hre

private lemma tendsto_splayFourierSum {H : ℝ → ℝ} (hcont : Continuous H) (q : ℕ) :
    Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m : Fin N,
        (H (splayPhase N m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * q / N))
      atTop (𝓝 (phaseFourierCoeff H (-q))) := by
  let g : ℝ → ℂ := fun t ↦ (H t : ℂ) * Complex.exp (-Complex.I * ((-q : ℤ) : ℂ) * (t : ℂ))
  have h := tendsto_riemannSum_periodic (f := g) (by dsimp only [g]; fun_prop)
  have heq : (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m : Fin N, g (2 * Real.pi * (m : ℕ) / N)) =
      fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m : Fin N,
        (H (splayPhase N m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * q / N) := by
    ext N
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [g, splayPhase_apply]
    congr 2
    simp only [Int.cast_neg, Int.cast_natCast, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast]
    ring
  rwa [heq, ← phaseFourierCoeff_eq_integral] at h

/-- Thermodynamic limit of the splay isostable coordinate: when $H_4, H_5, H_6$ are continuous and
the limiting denominator is non-zero, `splayPsi N κ ε H₄ H₅ H₆` converges to
`largeNSplayPsi κ ε H₄ H₅ H₆` as $N \to \infty$. -/
theorem tendsto_splayPsi (κ ε : ℝ) {H₄ H₅ H₆ : ℝ → ℝ}
    (h4 : Continuous H₄) (h5 : Continuous H₅) (h6 : Continuous H₆)
    (hdenom : κ + ε * (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₅ t) +
      ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₆ t)) ≠ 0) :
    Tendsto (fun N : ℕ ↦ splayPsi N κ ε H₄ H₅ H₆) atTop
      (𝓝 (largeNSplayPsi κ ε H₄ H₅ H₆)) := by
  have hnum := ((tendsto_splayBeta_div_nat h4).const_mul ε).neg
  have hden := (((tendsto_splayBeta_div_nat h5).add (tendsto_splayBeta_div_nat h6)).const_mul
    ε).const_add κ
  refine (hnum.div hden hdenom).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change -(ε * (splayBeta N H₄ / N)) / (κ + ε * (splayBeta N H₅ / N + splayBeta N H₆ / N)) = _
  rw [splayPsi_def]
  field_simp [hN0]

/-- Thermodynamic limit of the splay collective frequency: when $H_1, \ldots, H_6$ are continuous
and the limiting isostable denominator is non-zero, `splayOmega N ω κ ε H₁ H₂ H₃ H₄ H₅ H₆`
converges to `largeNSplayOmega ω κ ε H₁ H₂ H₃ H₄ H₅ H₆` as $N \to \infty$. -/
theorem tendsto_splayOmega (ω κ ε : ℝ) {H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ}
    (h1 : Continuous H₁) (h2 : Continuous H₂) (h3 : Continuous H₃)
    (h4 : Continuous H₄) (h5 : Continuous H₅) (h6 : Continuous H₆)
    (hdenom : κ + ε * (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₅ t) +
      ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), H₆ t)) ≠ 0) :
    Tendsto (fun N : ℕ ↦ splayOmega N ω κ ε H₁ H₂ H₃ H₄ H₅ H₆) atTop
      (𝓝 (largeNSplayOmega ω κ ε H₁ H₂ H₃ H₄ H₅ H₆)) := by
  have hlim : Tendsto
      (fun N : ℕ ↦ ω + ε * (splayBeta N H₁ / N +
        splayPsi N κ ε H₄ H₅ H₆ * (splayBeta N H₂ / N + splayBeta N H₃ / N))) atTop
      (𝓝 (largeNSplayOmega ω κ ε H₁ H₂ H₃ H₄ H₅ H₆)) :=
    (((tendsto_splayBeta_div_nat h1).add ((tendsto_splayPsi κ ε h4 h5 h6 hdenom).mul
      ((tendsto_splayBeta_div_nat h2).add (tendsto_splayBeta_div_nat h3)))).const_mul
        ε).const_add ω
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [splayOmega_def]
  field_simp [hN0]

private lemma tendsto_splayLambdaDeriv {ε : ℝ} {F₁ F₂ F₃ : ℝ → ℝ}
    (hp1 : Function.Periodic F₁ (2 * Real.pi)) (hp2 : Function.Periodic F₂ (2 * Real.pi))
    (hp3 : Function.Periodic F₃ (2 * Real.pi))
    (hd1 : ∀ t, DifferentiableAt ℝ F₁ t) (hd2 : ∀ t, DifferentiableAt ℝ F₂ t)
    (hd3 : ∀ t, DifferentiableAt ℝ F₃ t)
    (hc1 : Continuous (deriv F₁)) (hc2 : Continuous (deriv F₂)) (hc3 : Continuous (deriv F₃))
    {Ψseq : ℕ → ℝ} {Ψ : ℝ} (hΨ : Tendsto Ψseq atTop (𝓝 Ψ)) (q : ℕ) :
    Tendsto
      (fun N : ℕ ↦ ((ε / N : ℝ) : ℂ) * ∑ m : Fin N,
        ((deriv F₁ (splayPhase N m) +
            Ψseq N * (deriv F₂ (splayPhase N m) + deriv F₃ (splayPhase N m)) : ℝ) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * q / N) - 1))
      atTop
      (𝓝 (-(ε : ℂ) * Complex.I * (q : ℂ) *
        (phaseFourierCoeff F₁ (-q) +
          (Ψ : ℂ) * (phaseFourierCoeff F₂ (-q) + phaseFourierCoeff F₃ (-q))))) := by
  have hΨC : Tendsto (fun N ↦ (Ψseq N : ℂ)) atTop (𝓝 (Ψ : ℂ)) :=
    (Complex.continuous_ofReal.tendsto Ψ).comp hΨ
  have hlim_sum :=
    (((tendsto_splayFourierSum hc1 q).sub (tendsto_splayFourierSum hc1 0)).add
      (hΨC.mul (((tendsto_splayFourierSum hc2 q).sub (tendsto_splayFourierSum hc2 0)).add
        ((tendsto_splayFourierSum hc3 q).sub (tendsto_splayFourierSum hc3 0))))).const_mul (ε : ℂ)
  have hrhs :
      (ε : ℂ) * ((phaseFourierCoeff (deriv F₁) (-q) - phaseFourierCoeff (deriv F₁) (-(0 : ℕ))) +
        (Ψ : ℂ) * ((phaseFourierCoeff (deriv F₂) (-q) - phaseFourierCoeff (deriv F₂) (-(0 : ℕ))) +
          (phaseFourierCoeff (deriv F₃) (-q) - phaseFourierCoeff (deriv F₃) (-(0 : ℕ))))) =
      -(ε : ℂ) * Complex.I * (q : ℂ) *
        (phaseFourierCoeff F₁ (-q) +
          (Ψ : ℂ) * (phaseFourierCoeff F₂ (-q) + phaseFourierCoeff F₃ (-q))) := by
    simp only [Nat.cast_zero, neg_zero,
      phaseFourierCoeff_deriv_zero hp1 hd1 hc1, phaseFourierCoeff_deriv_zero hp2 hd2 hc2,
      phaseFourierCoeff_deriv_zero hp3 hd3 hc3, sub_zero,
      phaseFourierCoeff_deriv_neg hp1 hd1 hc1 q, phaseFourierCoeff_deriv_neg hp2 hd2 hc2 q,
      phaseFourierCoeff_deriv_neg hp3 hd3 hc3 q, Int.cast_natCast]
    ring
  rw [hrhs] at hlim_sum
  refine hlim_sum.congr fun N ↦ ?_
  have hεN : ((ε / N : ℝ) : ℂ) = (ε : ℂ) * (N : ℂ)⁻¹ := by simp [div_eq_mul_inv]
  rw [hεN, mul_assoc (ε : ℂ) (N : ℂ)⁻¹]
  congr 1
  simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
    Complex.ofReal_add, Complex.ofReal_mul]
  have hsplit : ∀ f : ℝ → ℝ,
      (N : ℂ)⁻¹ * ∑ m : Fin N, (f (splayPhase N m) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * q / N) -
        (N : ℂ)⁻¹ * ∑ m : Fin N, (f (splayPhase N m) : ℂ) =
      (N : ℂ)⁻¹ * ∑ m : Fin N, (f (splayPhase N m) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * q / N) - 1) := by
    intro f
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsplit, hsplit, hsplit]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Thermodynamic limit of the first splay block eigenvalue $\lambda_q^{(1)}$ along any sequence
$\Psi_N \to \Psi$. -/
theorem tendsto_splayLambda1 (ε : ℝ) {H₁ H₂ H₃ : ℝ → ℝ}
    (hp1 : Function.Periodic H₁ (2 * Real.pi)) (hp2 : Function.Periodic H₂ (2 * Real.pi))
    (hp3 : Function.Periodic H₃ (2 * Real.pi))
    (hd1 : ∀ t, DifferentiableAt ℝ H₁ t) (hd2 : ∀ t, DifferentiableAt ℝ H₂ t)
    (hd3 : ∀ t, DifferentiableAt ℝ H₃ t)
    (hc1 : Continuous (deriv H₁)) (hc2 : Continuous (deriv H₂)) (hc3 : Continuous (deriv H₃))
    {Ψseq : ℕ → ℝ} {Ψ : ℝ} (hΨ : Tendsto Ψseq atTop (𝓝 Ψ)) (q : ℕ) :
    Tendsto (fun N : ℕ ↦ splayLambda1 N ε H₁ H₂ H₃ (Ψseq N) q) atTop
      (𝓝 (largeNSplayLambda1 ε H₁ H₂ H₃ Ψ q)) := by
  rw [largeNSplayLambda1_def]
  exact (tendsto_splayLambdaDeriv hp1 hp2 hp3 hd1 hd2 hd3 hc1 hc2 hc3 hΨ q).congr fun N ↦
    (splayLambda1_def N ε H₁ H₂ H₃ (Ψseq N) q).symm

/-- Thermodynamic limit of the second splay block eigenvalue $\lambda_q^{(2)}$ for continuous
$H_2, H_3$. -/
theorem tendsto_splayLambda2 (ε : ℝ) {H₂ H₃ : ℝ → ℝ}
    (h2 : Continuous H₂) (h3 : Continuous H₃) (q : ℕ) :
    Tendsto (fun N : ℕ ↦ splayLambda2 N ε H₂ H₃ q) atTop
      (𝓝 (largeNSplayLambda2 ε H₂ H₃ q)) := by
  rw [largeNSplayLambda2_def]
  have hlim :=
    ((tendsto_splayFourierSum h3 q).add (tendsto_splayFourierSum h2 0)).const_mul (ε : ℂ)
  rw [show (-(0 : ℕ) : ℤ) = 0 by simp] at hlim
  refine hlim.congr fun N ↦ ?_
  have hεN : ((ε / N : ℝ) : ℂ) = (ε : ℂ) * (N : ℂ)⁻¹ := by simp [div_eq_mul_inv]
  rw [splayLambda2_def, hεN, mul_assoc (ε : ℂ) (N : ℂ)⁻¹]
  congr 1
  simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, ← mul_add,
    ← Finset.sum_add_distrib]

/-- Thermodynamic limit of the third splay block eigenvalue $\lambda_q^{(3)}$ along any sequence
$\Psi_N \to \Psi$. -/
theorem tendsto_splayLambda3 (ε : ℝ) {H₄ H₅ H₆ : ℝ → ℝ}
    (hp4 : Function.Periodic H₄ (2 * Real.pi)) (hp5 : Function.Periodic H₅ (2 * Real.pi))
    (hp6 : Function.Periodic H₆ (2 * Real.pi))
    (hd4 : ∀ t, DifferentiableAt ℝ H₄ t) (hd5 : ∀ t, DifferentiableAt ℝ H₅ t)
    (hd6 : ∀ t, DifferentiableAt ℝ H₆ t)
    (hc4 : Continuous (deriv H₄)) (hc5 : Continuous (deriv H₅)) (hc6 : Continuous (deriv H₆))
    {Ψseq : ℕ → ℝ} {Ψ : ℝ} (hΨ : Tendsto Ψseq atTop (𝓝 Ψ)) (q : ℕ) :
    Tendsto (fun N : ℕ ↦ splayLambda3 N ε H₄ H₅ H₆ (Ψseq N) q) atTop
      (𝓝 (largeNSplayLambda3 ε H₄ H₅ H₆ Ψ q)) := by
  rw [largeNSplayLambda3_def]
  exact (tendsto_splayLambdaDeriv hp4 hp5 hp6 hd4 hd5 hd6 hc4 hc5 hc6 hΨ q).congr fun N ↦
    (splayLambda3_def N ε H₄ H₅ H₆ (Ψseq N) q).symm

/-- Thermodynamic limit of the fourth splay block eigenvalue $\lambda_q^{(4)}$ for continuous
$H_5, H_6$. -/
theorem tendsto_splayLambda4 (κ ε : ℝ) {H₅ H₆ : ℝ → ℝ}
    (h5 : Continuous H₅) (h6 : Continuous H₆) (q : ℕ) :
    Tendsto (fun N : ℕ ↦ splayLambda4 N κ ε H₅ H₆ q) atTop
      (𝓝 (largeNSplayLambda4 κ ε H₅ H₆ q)) := by
  rw [largeNSplayLambda4_def]
  have hlim := (((tendsto_splayFourierSum h6 q).add (tendsto_splayFourierSum h5 0)).const_mul
    (ε : ℂ)).const_add (κ : ℂ)
  rw [show (-(0 : ℕ) : ℤ) = 0 by simp] at hlim
  refine hlim.congr fun N ↦ ?_
  have hεN : ((ε / N : ℝ) : ℂ) = (ε : ℂ) * (N : ℂ)⁻¹ := by simp [div_eq_mul_inv]
  rw [splayLambda4_def, add_comm _ (κ : ℂ), hεN, mul_assoc (ε : ℂ) (N : ℂ)⁻¹]
  congr 1; congr 1
  simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, ← mul_add,
    ← Finset.sum_add_distrib]

/-- Phase-only thermodynamic-limit reduction: when $\Psi = 0$, the real part of the large-$N$
phase eigenvalue $\lambda_q^{(1)}$ equals $\varepsilon q\,\mathrm{Im}((H_1)_{-q})$. -/
theorem re_largeNSplayLambda1_zero (ε : ℝ) (H₁ H₂ H₃ : ℝ → ℝ) (q : ℕ) :
    (largeNSplayLambda1 ε H₁ H₂ H₃ 0 q).re = ε * (q : ℝ) * (phaseFourierCoeff H₁ (-q)).im := by
  simp only [largeNSplayLambda1_def, Complex.ofReal_zero, zero_mul, add_zero]
  have harg : -(ε : ℂ) * Complex.I * (q : ℂ) * phaseFourierCoeff H₁ (-q) =
      ((ε * (q : ℝ) : ℝ) : ℂ) * (-(Complex.I * phaseFourierCoeff H₁ (-q))) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  rw [harg, Complex.re_ofReal_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]

end SplayLargeN

end Papers.arxiv_2310_02725
