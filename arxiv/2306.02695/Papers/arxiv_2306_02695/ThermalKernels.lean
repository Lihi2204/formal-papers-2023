module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Fernandez de Cordoba, J. M. Isidro,
   Rudranil Roy, "Thermality of the zero-point length and gravitational selfduality",
   arXiv:2306.02695 (v1), https://arxiv.org/abs/2306.02695v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Mathlib.Analysis.RCLike.Sqrt
public import Papers.arxiv_2306_02695.ThermalOperators

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Position-Space Mehler Kernels, Diagonal Thermal Densities, and Operator Pairing

This module formalizes the position-space Mehler kernel representation and diagonal densities of
the complete harmonic oscillator from Section 2.2.1 of `arXiv:2306.02695v1`.

## Main declarations

- `rhoHoKernel`: off-diagonal Mehler kernel $\varrho_{\mathrm{ho}}(q, q'; \beta)$, spectral
  expansion (`hasSum_rhoHoKernel`), and $L^2(\mathbb{R}; \mathbb{C})$ operator-kernel pairing
  (`inner_rhoHoOp_eq_integral_kernel`, `inner_eigenstate_rhoHoOp_eq_integral_kernel`).
- `rhoHoDiag`, `rhoHoAltDiag`, `rhoHoDiagℂ`: diagonal thermal and alternating densities, positivity
  and spatial parity (`rhoHoDiag_pos`, `rhoHoDiag_neg`), spectral series, and analytic
  continuation `I_mul_rhoHoDiagℂ_eq_rhoHoAltDiag`.
- `rhoHoEvenDiag`, `rhoHoOddDiag`: even- and odd-parity diagonal thermal densities with
  closed-form splits, complex continuation (`rhoHoEvenDiag_eq_complex`,
  `rhoHoOddDiag_eq_complex`), spectral expansions, positivity/nonnegativity (`rhoHoEvenDiag_pos`,
  `rhoHoOddDiag_nonneg`), and spatial parity (`rhoHoEvenDiag_neg`, `rhoHoOddDiag_neg`).

## Source correspondence

- `main.tex` (`arXiv:2306.02695v1`),
  Section 2.2.1:
  - `\label{426}`: `rhoHoKernel`, `rhoHoKernel_eq_mehlerKernel`, `hasSum_rhoHoKernel`,
    `inner_rhoHoOp_eq_integral_kernel`, `inner_eigenstate_rhoHoOp_eq_integral_kernel`.
  - `\label{470}`: `rhoHoDiag`, `rhoHoDiag_eq_kernel_diag`, `hasSum_rhoHoDiag`, `rhoHoDiag_pos`,
    `rhoHoDiag_neg`.
  - `\label{471}`: `rhoHoAltDiag`, `hasSum_rhoHoAltDiag`, `rhoHoDiagℂ`,
    `I_mul_rhoHoDiagℂ_eq_rhoHoAltDiag`.
  - `\label{cuatrocientosveintitres}`, `\label{472}`: `rhoHoEvenDiag`, `rhoHoOddDiag`,
    `rhoHoEvenDiag_eq_add`, `rhoHoOddDiag_eq_sub`, `rhoHoEvenDiag_eq_complex`,
    `rhoHoOddDiag_eq_complex`, `hasSum_rhoHoEvenDiag`, `hasSum_rhoHoOddDiag`, `rhoHoEvenDiag_pos`,
    `rhoHoOddDiag_nonneg`, `rhoHoEvenDiag_neg`, `rhoHoOddDiag_neg`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2306_02695

/-! ### 1. Position Representation, Mehler Kernels, and Operator-Kernel Pairing -/

private lemma exp_neg_sq_eq (x : ℝ) : Real.exp (-x) ^ 2 = Real.exp (-(2 * x)) := by
  rw [sq, ← Real.exp_add]; congr 1; ring

private lemma exp_eq_sq (x : ℝ) : Real.exp x = Real.exp (x / 2) ^ 2 := by
  rw [sq, ← Real.exp_add]; congr 1; ring

private lemma exp_neg_eq_inv_sq (x : ℝ) : Real.exp (-x) = (Real.exp (x / 2))⁻¹ ^ 2 := by
  rw [Real.exp_neg, exp_eq_sq, inv_pow]

private lemma one_sub_exp_neg_two_mul (x : ℝ) :
    1 - Real.exp (-(2 * x)) = Real.exp (-x) * (2 * Real.sinh x) := by
  rw [Real.sinh_eq, ← exp_neg_sq_eq, exp_eq_sq x, exp_neg_eq_inv_sq x]
  have he : Real.exp (x / 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [he]

private lemma rhoHo_prefactor_eq_mehler {lam0 x : ℝ} (hlam : 0 < lam0) (hx : 0 < x) :
    (lam0 * Real.sqrt (2 * Real.pi * Real.sinh x))⁻¹ =
      lam0⁻¹ * Real.exp (-(x / 2)) * (1 / Real.sqrt (Real.pi * (1 - Real.exp (-(2 * x))))) := by
  have hsh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hsqrt_e : Real.sqrt (Real.exp (-x)) = Real.exp (-(x / 2)) := by
    rw [show Real.exp (-x) = Real.exp (-(x / 2)) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
      Real.sqrt_sq (Real.exp_pos _).le]
  rw [one_sub_exp_neg_two_mul, show Real.pi * (Real.exp (-x) * (2 * Real.sinh x)) =
      Real.exp (-x) * (2 * Real.pi * Real.sinh x) by ring,
    Real.sqrt_mul (Real.exp_pos _).le, hsqrt_e]
  have hsq_sh : Real.sqrt (2 * Real.pi * Real.sinh x) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hlam.ne', hsq_sh, (Real.exp_pos (-(x / 2))).ne']

/-- Position-space kernel $\varrho_{\mathrm{ho}}(q, q'; \beta)$ of the complete harmonic oscillator
thermal density operator. -/
def rhoHoKernel (lam0 beta hbar omega q q' : ℝ) : ℝ :=
  (lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
    Real.exp (-(((q ^ 2 + q' ^ 2) * Real.cosh (beta * hbar * omega) - 2 * q * q') /
      (2 * lam0 ^ 2 * Real.sinh (beta * hbar * omega))))

/-- Definitional unfolding of `rhoHoKernel`. -/
theorem rhoHoKernel_def (lam0 beta hbar omega q q' : ℝ) :
    rhoHoKernel lam0 beta hbar omega q q' =
      (lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
        Real.exp (-(((q ^ 2 + q' ^ 2) * Real.cosh (beta * hbar * omega) - 2 * q * q') /
          (2 * lam0 ^ 2 * Real.sinh (beta * hbar * omega)))) := by rfl

/-- Symmetry $\varrho_{\mathrm{ho}}(q, q'; \beta) = \varrho_{\mathrm{ho}}(q', q; \beta)$. -/
theorem rhoHoKernel_comm (lam0 beta hbar omega q q' : ℝ) :
    rhoHoKernel lam0 beta hbar omega q q' = rhoHoKernel lam0 beta hbar omega q' q := by
  simp only [rhoHoKernel_def]
  ring_nf

/-- Identification of `rhoHoKernel` with `Real.mehlerKernel` at $w = e^{-\beta\hbar\omega}$. -/
theorem rhoHoKernel_eq_mehlerKernel {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (q q' : ℝ) :
    rhoHoKernel lam0 beta hbar omega q q' =
      lam0⁻¹ * Real.exp (-(beta * hbar * omega / 2)) *
        Real.mehlerKernel (Real.exp (-(beta * hbar * omega))) (q / lam0) (q' / lam0) := by
  set x : ℝ := beta * hbar * omega
  have hsh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hpos
  have hexp_arg : -(((q ^ 2 + q' ^ 2) * Real.cosh x - 2 * q * q') /
        (2 * lam0 ^ 2 * Real.sinh x)) =
      -(((1 + Real.exp (-x) ^ 2) * ((q / lam0) ^ 2 + (q' / lam0) ^ 2) -
        4 * Real.exp (-x) * (q / lam0) * (q' / lam0)) / (2 * (1 - Real.exp (-x) ^ 2))) := by
    rw [Real.cosh_eq, Real.sinh_eq, exp_eq_sq x, exp_neg_eq_inv_sq x]
    have he : Real.exp (x / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hsh2 : Real.exp (x / 2) ^ 2 - (Real.exp (x / 2))⁻¹ ^ 2 ≠ 0 := by
      have := Real.sinh_eq x; rw [exp_eq_sq x, exp_neg_eq_inv_sq x] at this; linarith
    have h1w : 1 - ((Real.exp (x / 2))⁻¹ ^ 2) ^ 2 ≠ 0 := by
      rw [← exp_neg_eq_inv_sq x, exp_neg_sq_eq, one_sub_exp_neg_two_mul]
      exact (mul_pos (Real.exp_pos _) (by positivity)).ne'
    field_simp [hlam.ne', he, hsh2, h1w]
    ring
  rw [rhoHoKernel_def, Real.mehlerKernel_def, rhoHo_prefactor_eq_mehler hlam hpos,
    ← exp_neg_sq_eq, hexp_arg]
  ring

/-- Positivity `0 < rhoHoKernel lam0 beta hbar omega q q'` for `0 < lam0`,
`0 < beta * hbar * omega`. -/
theorem rhoHoKernel_pos {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (q q' : ℝ) :
    0 < rhoHoKernel lam0 beta hbar omega q q' := by
  rw [rhoHoKernel_def]
  have hsh : 0 < Real.sinh (beta * hbar * omega) := Real.sinh_pos_iff.mpr hpos
  positivity

/-- Spectral expansion of the position kernel $\varrho_{\mathrm{ho}}(q, q'; \beta) =
\sum_{n=0}^{\infty} e^{-(n+1/2)\beta\hbar\omega}
\psi_n^{(\lambda_0)}(q)\psi_n^{(\lambda_0)}(q')$. -/
theorem hasSum_rhoHoKernel {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (q q' : ℝ) :
    HasSum (fun n : ℕ ↦
        Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) *
          scaledHermiteFunction lam0 n q * scaledHermiteFunction lam0 n q')
      (rhoHoKernel lam0 beta hbar omega q q') := by
  set x : ℝ := beta * hbar * omega
  have hw_abs : |Real.exp (-x)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hpos
  have hbase := (Real.hasSum_hermiteFunction_bilinear hw_abs (q / lam0) (q' / lam0)).mul_left
    (lam0⁻¹ * Real.exp (-(x / 2)))
  rw [← rhoHoKernel_eq_mehlerKernel hlam hpos q q'] at hbase
  refine hbase.congr_fun fun n ↦ (?_ : _ = _).symm
  have hsq : (Real.sqrt lam0)⁻¹ * (Real.sqrt lam0)⁻¹ = lam0⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hlam.le]
  have hexp : Real.exp (-(x / 2)) * Real.exp (-x) ^ n = Real.exp (-((n : ℝ) + 1 / 2) * x) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [scaledHermiteFunction_def, scaledHermiteFunction_def]
  calc lam0⁻¹ * Real.exp (-(x / 2)) *
        (Real.exp (-x) ^ n * TauCeti.hermiteFunction n (q / lam0) *
          TauCeti.hermiteFunction n (q' / lam0))
      = (Real.exp (-(x / 2)) * Real.exp (-x) ^ n) *
          ((Real.sqrt lam0)⁻¹ * (Real.sqrt lam0)⁻¹) *
          TauCeti.hermiteFunction n (q / lam0) * TauCeti.hermiteFunction n (q' / lam0) := by
          rw [hsq]; ring
    _ = Real.exp (-((n : ℝ) + 1 / 2) * x) *
          ((Real.sqrt lam0)⁻¹ * TauCeti.hermiteFunction n (q / lam0)) *
          ((Real.sqrt lam0)⁻¹ * TauCeti.hermiteFunction n (q' / lam0)) := by
        rw [hexp]; ring

private lemma l2_inner_scaledHermiteEigenstate_right {lam0 : ℝ} (hlam : 0 < lam0) (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪f, scaledHermiteEigenstate lam0 hlam n⟫_ℂ =
      ∫ q : ℝ, star ((f : ℝ → ℂ) q) * (scaledHermiteFunction lam0 n q : ℂ) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scaledHermiteEigenstate_ae hlam n] with q hq
  rw [hq, RCLike.inner_apply, Complex.star_def, mul_comm]

private lemma l2_inner_scaledHermiteEigenstate_left {lam0 : ℝ} (hlam : 0 < lam0) (n : ℕ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪scaledHermiteEigenstate lam0 hlam n, g⟫_ℂ =
      ∫ q : ℝ, (scaledHermiteFunction lam0 n q : ℂ) * (g : ℝ → ℂ) q := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scaledHermiteEigenstate_ae hlam n] with q hq
  rw [hq, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

private lemma integrable_norm_mul_scaledHermiteFunction (lam0 : ℝ) (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun q : ℝ ↦ ‖(f : ℝ → ℂ) q‖ * |scaledHermiteFunction lam0 n q|) := by
  have hmf : MemLp (fun q : ℝ ↦ ‖(f : ℝ → ℂ) q‖) 2 (volume : Measure ℝ) := (Lp.memLp f).norm
  have hmn : MemLp (fun q : ℝ ↦ |scaledHermiteFunction lam0 n q|) 2 (volume : Measure ℝ) := by
    simpa [Complex.norm_real] using (memLp_two_scaledHermiteFunction lam0 n).norm
  exact hmf.integrable_mul hmn

private lemma integral_norm_mul_scaledHermiteFunction_le {lam0 : ℝ} (hlam : 0 < lam0) (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ q : ℝ, ‖(f : ℝ → ℂ) q‖ * |scaledHermiteFunction lam0 n q| ≤
      ((∫ q : ℝ, ‖(f : ℝ → ℂ) q‖ ^ 2) + 1) / 2 := by
  have h1 : Integrable (fun q : ℝ ↦ ‖(f : ℝ → ℂ) q‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have h2 : Integrable (fun q : ℝ ↦ scaledHermiteFunction lam0 n q ^ 2) volume := by
    simpa only [sq] using integrable_scaledHermiteFunction_mul lam0 n n
  have h2int : ∫ q : ℝ, scaledHermiteFunction lam0 n q ^ 2 = 1 := by
    simpa [sq] using integral_scaledHermiteFunction_mul hlam n n
  calc ∫ q : ℝ, ‖(f : ℝ → ℂ) q‖ * |scaledHermiteFunction lam0 n q|
      ≤ ∫ q : ℝ, (‖(f : ℝ → ℂ) q‖ ^ 2 + scaledHermiteFunction lam0 n q ^ 2) / 2 := by
        refine integral_mono (integrable_norm_mul_scaledHermiteFunction lam0 n f)
          ((h1.add h2).div_const 2) fun q ↦ ?_
        nlinarith [sq_nonneg (‖(f : ℝ → ℂ) q‖ - |scaledHermiteFunction lam0 n q|),
          sq_abs (scaledHermiteFunction lam0 n q)]
    _ = ((∫ q : ℝ, ‖(f : ℝ → ℂ) q‖ ^ 2) + 1) / 2 := by
        rw [integral_div, integral_add h1 h2, h2int]

/-- Operator-kernel pairing on $L^2(\mathbb{R}; \mathbb{C})$:
$\langle f, \varrho_{\mathrm{ho}}(\beta) g \rangle =
\iint \overline{f(q)} \varrho_{\mathrm{ho}}(q, q'; \beta) g(q')\,dq\,dq'$. -/
theorem inner_rhoHoOp_eq_integral_kernel {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪f, rhoHoOp lam0 hlam beta hbar omega g⟫_ℂ =
      ∫ p : ℝ × ℝ,
        star ((f : ℝ → ℂ) p.1) * (rhoHoKernel lam0 beta hbar omega p.1 p.2 : ℂ) *
          (g : ℝ → ℂ) p.2 := by
  let μ : ℕ → ℝ := fun n ↦ Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega))
  let F : ℕ → ℝ × ℝ → ℂ := fun n p ↦
    (μ n : ℂ) * (star ((f : ℝ → ℂ) p.1) * (scaledHermiteFunction lam0 n p.1 : ℂ)) *
      ((scaledHermiteFunction lam0 n p.2 : ℂ) * (g : ℝ → ℂ) p.2)
  have hF_point : ∀ p : ℝ × ℝ,
      (∑' n : ℕ, F n p) =
        star ((f : ℝ → ℂ) p.1) * (rhoHoKernel lam0 beta hbar omega p.1 p.2 : ℂ) *
          (g : ℝ → ℂ) p.2 := by
    intro p
    have hk := (Complex.ofRealCLM.hasSum (hasSum_rhoHoKernel hlam hpos p.1 p.2)).mul_left
      (star ((f : ℝ → ℂ) p.1)) |>.mul_right ((g : ℝ → ℂ) p.2)
    simp only [Complex.ofRealCLM_apply] at hk
    refine (tsum_congr fun n ↦ ?_).trans hk.tsum_eq
    dsimp only [F, μ]
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  have hF_int : ∀ n : ℕ, Integrable (F n) volume := fun n ↦ by
    have h1 : Integrable (fun q : ℝ ↦
        (μ n : ℂ) * (star ((f : ℝ → ℂ) q) * (scaledHermiteFunction lam0 n q : ℂ))) :=
      ((Lp.memLp f).star.integrable_mul (memLp_two_scaledHermiteFunction lam0 n)).const_mul _
    have h2 : Integrable (fun q' : ℝ ↦
        (scaledHermiteFunction lam0 n q' : ℂ) * (g : ℝ → ℂ) q') :=
      (memLp_two_scaledHermiteFunction lam0 n).integrable_mul (Lp.memLp g)
    rw [Measure.volume_eq_prod]
    exact h1.mul_prod h2
  have hF_norm_sum : Summable fun n : ℕ ↦ ∫ p : ℝ × ℝ, ‖F n p‖ := by
    let Cf : ℝ := ((∫ q : ℝ, ‖(f : ℝ → ℂ) q‖ ^ 2) + 1) / 2
    let Cg : ℝ := ((∫ q : ℝ, ‖(g : ℝ → ℂ) q‖ ^ 2) + 1) / 2
    refine ((summable_boltzmann_real hpos).mul_right (Cf * Cg)).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hμ_nn : 0 ≤ μ n := (Real.exp_pos _).le
    have hnorm_eq : (fun p : ℝ × ℝ ↦ ‖F n p‖) = fun p : ℝ × ℝ ↦
        (μ n * (‖(f : ℝ → ℂ) p.1‖ * |scaledHermiteFunction lam0 n p.1|)) *
          (‖(g : ℝ → ℂ) p.2‖ * |scaledHermiteFunction lam0 n p.2|) := by
      ext p; dsimp only [F]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hμ_nn, Real.norm_eq_abs, Real.norm_eq_abs,
        norm_star]
      ring
    rw [hnorm_eq, Measure.volume_eq_prod,
      integral_prod_mul (fun q ↦ μ n * (‖(f : ℝ → ℂ) q‖ * |scaledHermiteFunction lam0 n q|))
        (fun q' ↦ ‖(g : ℝ → ℂ) q'‖ * |scaledHermiteFunction lam0 n q'|),
      integral_const_mul]
    have hIf := integral_norm_mul_scaledHermiteFunction_le hlam n f
    have hIg := integral_norm_mul_scaledHermiteFunction_le hlam n g
    have hIf_nn : 0 ≤ ∫ q : ℝ, ‖(f : ℝ → ℂ) q‖ * |scaledHermiteFunction lam0 n q| :=
      integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _)
    have hIg_nn : 0 ≤ ∫ q : ℝ, ‖(g : ℝ → ℂ) q‖ * |scaledHermiteFunction lam0 n q| :=
      integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _)
    calc μ n * (∫ q, ‖(f : ℝ → ℂ) q‖ * |scaledHermiteFunction lam0 n q|) *
          (∫ q, ‖(g : ℝ → ℂ) q‖ * |scaledHermiteFunction lam0 n q|)
        = μ n * ((∫ q, ‖(f : ℝ → ℂ) q‖ * |scaledHermiteFunction lam0 n q|) *
            (∫ q, ‖(g : ℝ → ℂ) q‖ * |scaledHermiteFunction lam0 n q|)) := by ring
      _ ≤ μ n * (Cf * Cg) := mul_le_mul_of_nonneg_left
            (mul_le_mul hIf hIg hIg_nn (le_trans hIf_nn hIf)) hμ_nn
  have htsum := integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  rw [← integral_congr_ae (Eventually.of_forall hF_point), ← htsum]
  have hLHS : HasSum (fun n : ℕ ↦ ⟪f, (Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) *
      (hbar : ℂ) * (omega : ℂ))) • InnerProductSpace.rankOne ℂ
        (scaledHermiteHilbertBasis lam0 hlam n) (scaledHermiteHilbertBasis lam0 hlam n)) g⟫_ℂ)
      ⟪f, rhoHoOp lam0 hlam beta hbar omega g⟫_ℂ := by
    rw [rhoHoOp_def]
    exact (hasSum_diagSumCLM (scaledHermiteHilbertBasis lam0 hlam)
      (summable_norm_boltzmann_ofReal hpos)).mapL
      ((innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ _ g))
  refine hLHS.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  have hF_eq : (∫ p : ℝ × ℝ, F n p) =
      (μ n : ℂ) * (∫ q : ℝ, star ((f : ℝ → ℂ) q) * (scaledHermiteFunction lam0 n q : ℂ)) *
        (∫ q' : ℝ, (scaledHermiteFunction lam0 n q' : ℂ) * (g : ℝ → ℂ) q') := by
    rw [Measure.volume_eq_prod]
    simpa only [F, integral_const_mul] using
      integral_prod_mul
        (fun q ↦ (μ n : ℂ) * (star ((f : ℝ → ℂ) q) * (scaledHermiteFunction lam0 n q : ℂ)))
        (fun q' ↦ (scaledHermiteFunction lam0 n q' : ℂ) * (g : ℝ → ℂ) q')
  rw [hF_eq, ← l2_inner_scaledHermiteEigenstate_right hlam n f,
    ← l2_inner_scaledHermiteEigenstate_left hlam n g, smul_apply,
    inner_smul_right, InnerProductSpace.rankOne_apply, inner_smul_right,
    ← scaledHermiteEigenstate_def, boltzmann_ofReal]
  ring

private lemma ae_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {p : α → Prop} (hp : ∀ᵐ a ∂μ, p a) :
    ∀ᵐ z : α × β ∂(μ.prod ν), p z.1 := by
  rw [ae_iff] at hp ⊢
  rcases exists_measurable_superset_of_null hp with ⟨t, ht, _, ht0⟩
  exact measure_mono_null (fun z hz ↦ Set.mk_mem_prod (ht hz) (Set.mem_univ z.2))
    (by rw [Measure.prod_prod, ht0, zero_mul])

private lemma ae_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {p : β → Prop} (hp : ∀ᵐ b ∂ν, p b) :
    ∀ᵐ z : α × β ∂(μ.prod ν), p z.2 := by
  rw [ae_iff] at hp ⊢
  rcases exists_measurable_superset_of_null hp with ⟨t, ht, _, ht0⟩
  exact measure_mono_null (fun z hz ↦ Set.mk_mem_prod (Set.mem_univ z.1) (ht hz))
    (by rw [Measure.prod_prod, ht0, mul_zero])

/-- Eigenbasis position-kernel matrix element
$\langle m | \varrho_{\mathrm{ho}}(\beta) | n \rangle =
\iint \psi_m^{(\lambda_0)}(q) \varrho_{\mathrm{ho}}(q, q'; \beta)
\psi_n^{(\lambda_0)}(q')\,dq\,dq'$. -/
theorem inner_eigenstate_rhoHoOp_eq_integral_kernel {lam0 beta hbar omega : ℝ}
    (hlam : 0 < lam0) (hpos : 0 < beta * hbar * omega) (m n : ℕ) :
    ⟪scaledHermiteEigenstate lam0 hlam m,
      rhoHoOp lam0 hlam beta hbar omega (scaledHermiteEigenstate lam0 hlam n)⟫_ℂ =
      ∫ p : ℝ × ℝ,
        ((scaledHermiteFunction lam0 m p.1 * rhoHoKernel lam0 beta hbar omega p.1 p.2 *
          scaledHermiteFunction lam0 n p.2 : ℝ) : ℂ) := by
  rw [inner_rhoHoOp_eq_integral_kernel hlam hpos, Measure.volume_eq_prod]
  refine integral_congr_ae ?_
  filter_upwards [ae_prod_fst (coeFn_scaledHermiteEigenstate_ae hlam m),
    ae_prod_snd (coeFn_scaledHermiteEigenstate_ae hlam n)] with p hp1 hp2
  rw [hp1, hp2, Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

/-- Diagonal position density $\varrho_{\mathrm{ho}}(q; \beta) =
\langle q | \varrho_{\mathrm{ho}}(\beta) | q \rangle$. -/
def rhoHoDiag (lam0 beta hbar omega q : ℝ) : ℝ :=
  (lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
    Real.exp (-(Real.tanh (beta * hbar * omega / 2) * (q ^ 2 / lam0 ^ 2)))

/-- Definitional unfolding of `rhoHoDiag`. -/
theorem rhoHoDiag_def (lam0 beta hbar omega q : ℝ) :
    rhoHoDiag lam0 beta hbar omega q =
      (lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
        Real.exp (-(Real.tanh (beta * hbar * omega / 2) * (q ^ 2 / lam0 ^ 2))) := by rfl

private lemma cosh_sub_one_div_sinh_eq_tanh_half {x : ℝ} (hx : x ≠ 0) :
    (Real.cosh x - 1) / Real.sinh x = Real.tanh (x / 2) := by
  have hsh2 : Real.sinh (x / 2) ≠ 0 := Real.sinh_ne_zero.mpr (div_ne_zero hx two_ne_zero)
  have hch2 : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos (x / 2)).ne'
  have hsh : Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
    simpa [two_mul] using Real.sinh_two_mul (x / 2)
  have hch : Real.cosh x - 1 = 2 * Real.sinh (x / 2) ^ 2 := by
    have h2 : Real.cosh x = Real.cosh (x / 2) ^ 2 + Real.sinh (x / 2) ^ 2 := by
      simpa [two_mul] using Real.cosh_two_mul (x / 2)
    linarith [Real.cosh_sq_sub_sinh_sq (x / 2)]
  rw [hch, hsh, Real.tanh_eq_sinh_div_cosh]
  field_simp [hsh2, hch2]

/-- Agreement of `rhoHoDiag` with the diagonal of `rhoHoKernel`. -/
theorem rhoHoDiag_eq_kernel_diag (lam0 beta hbar omega q : ℝ) :
    rhoHoDiag lam0 beta hbar omega q = rhoHoKernel lam0 beta hbar omega q q := by
  by_cases hx : beta * hbar * omega = 0
  · simp [rhoHoDiag_def, rhoHoKernel_def, hx]
  by_cases hlam : lam0 = 0
  · simp [rhoHoDiag_def, rhoHoKernel_def, hlam]
  rw [rhoHoDiag_def, rhoHoKernel_def]
  congr 2
  have hsh : Real.sinh (beta * hbar * omega) ≠ 0 := Real.sinh_ne_zero.mpr hx
  rw [← cosh_sub_one_div_sinh_eq_tanh_half hx]
  field_simp [hlam, hsh]
  ring

/-- Spectral series $\sum_{n=0}^{\infty} e^{-(n+1/2)\beta\hbar\omega}
\psi_n^{(\lambda_0)}(q)^2 = \varrho_{\mathrm{ho}}(q; \beta)$. -/
theorem hasSum_rhoHoDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (q : ℝ) :
    HasSum (fun n : ℕ ↦
        Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) *
          scaledHermiteFunction lam0 n q ^ 2)
      (rhoHoDiag lam0 beta hbar omega q) := by
  rw [rhoHoDiag_eq_kernel_diag]
  refine (hasSum_rhoHoKernel hlam hpos q q).congr_fun fun n ↦ ?_
  ring

/-- Strict positivity `0 < rhoHoDiag lam0 beta hbar omega q` for `0 < lam0`,
`0 < beta * hbar * omega`. -/
theorem rhoHoDiag_pos {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (q : ℝ) :
    0 < rhoHoDiag lam0 beta hbar omega q := by
  rw [rhoHoDiag_eq_kernel_diag]
  exact rhoHoKernel_pos hlam hpos q q

/-- Even spatial parity $\varrho_{\mathrm{ho}}(-q; \beta) = \varrho_{\mathrm{ho}}(q; \beta)$. -/
theorem rhoHoDiag_neg (lam0 beta hbar omega q : ℝ) :
    rhoHoDiag lam0 beta hbar omega (-q) = rhoHoDiag lam0 beta hbar omega q := by
  simp only [rhoHoDiag_def, neg_sq]

/-- Alternating diagonal density $\varrho_{\mathrm{ho}}^{\mathrm{alt}}(q; \beta) =
\frac{1}{\lambda_0\sqrt{2\pi\sinh(\beta\hbar\omega)}}
\exp[-\coth(\beta\hbar\omega / 2)\, q^2 / \lambda_0^2]$. -/
def rhoHoAltDiag (lam0 beta hbar omega q : ℝ) : ℝ :=
  (lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
    Real.exp (-(Real.coth (beta * hbar * omega / 2) * (q ^ 2 / lam0 ^ 2)))

/-- Definitional unfolding of `rhoHoAltDiag`. -/
theorem rhoHoAltDiag_def (lam0 beta hbar omega q : ℝ) :
    rhoHoAltDiag lam0 beta hbar omega q =
      (lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
        Real.exp (-(Real.coth (beta * hbar * omega / 2) * (q ^ 2 / lam0 ^ 2))) := by rfl

/-- Alternating spectral series $\sum_{n=0}^{\infty} (-1)^n e^{-(n+1/2)\beta\hbar\omega}
\psi_n^{(\lambda_0)}(q)^2 = \varrho_{\mathrm{ho}}^{\mathrm{alt}}(q; \beta)$. -/
theorem hasSum_rhoHoAltDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (q : ℝ) :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) *
          scaledHermiteFunction lam0 n q ^ 2)
      (rhoHoAltDiag lam0 beta hbar omega q) := by
  set x : ℝ := beta * hbar * omega
  have hw_abs : |(-Real.exp (-x))| < 1 := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hpos
  have hbase := (Real.hasSum_hermiteFunction_bilinear hw_abs (q / lam0) (q / lam0)).mul_left
    (lam0⁻¹ * Real.exp (-(x / 2)))
  have hexp_arg : -(((1 + (-Real.exp (-x)) ^ 2) * ((q / lam0) ^ 2 + (q / lam0) ^ 2) -
        4 * (-Real.exp (-x)) * (q / lam0) * (q / lam0)) / (2 * (1 - (-Real.exp (-x)) ^ 2))) =
      -(Real.coth (x / 2) * (q ^ 2 / lam0 ^ 2)) := by
    set e : ℝ := Real.exp (x / 2)
    have he_gt : 1 < e := Real.one_lt_exp_iff.mpr (half_pos hpos)
    have he : e ≠ 0 := (Real.exp_pos _).ne'
    have he2_sub : e ^ 2 - 1 ≠ 0 := by nlinarith
    have he2_add : e ^ 2 + 1 ≠ 0 := by positivity
    have hcoth_e : Real.coth (x / 2) = (e ^ 2 + 1) / (e ^ 2 - 1) := by
      rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
      change (e + e⁻¹) / 2 / ((e - e⁻¹) / 2) = (e ^ 2 + 1) / (e ^ 2 - 1)
      have hsh : e - e⁻¹ ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        have hsq : e ^ 2 = 1 := by
          calc e ^ 2 = e * e := sq e
            _ = e * e⁻¹ := by rw [← h]
            _ = 1 := mul_inv_cancel₀ he
        exact he2_sub (sub_eq_zero.mpr hsq)
      field_simp [he, hsh, he2_sub]
    have hexp_sq : (-Real.exp (-x)) ^ 2 = (e ^ 4)⁻¹ := by
      rw [neg_sq, exp_neg_eq_inv_sq x]
      change (e⁻¹ ^ 2) ^ 2 = (e ^ 4)⁻¹
      field_simp [he]
    have h1w : 1 - (-Real.exp (-x)) ^ 2 = (e ^ 2 - 1) * (e ^ 2 + 1) / e ^ 4 := by
      rw [hexp_sq]; field_simp [he]; ring
    have hneg_e : -Real.exp (-x) = -(e ^ 2)⁻¹ := by
      rw [exp_neg_eq_inv_sq x]
      change -(e⁻¹ ^ 2) = -(e ^ 2)⁻¹
      rw [inv_pow]
    rw [hcoth_e, h1w, hexp_sq, hneg_e]
    field_simp [hlam.ne', he, he2_sub, he2_add]
    ring
  have hrhs : lam0⁻¹ * Real.exp (-(x / 2)) *
      Real.mehlerKernel (-Real.exp (-x)) (q / lam0) (q / lam0) =
      rhoHoAltDiag lam0 beta hbar omega q := by
    rw [Real.mehlerKernel_def, ← mul_assoc, neg_sq, exp_neg_sq_eq,
      ← rhoHo_prefactor_eq_mehler hlam hpos, (exp_neg_sq_eq x).symm, ← neg_sq (Real.exp (-x)),
      hexp_arg, rhoHoAltDiag_def]
  rw [hrhs] at hbase
  refine hbase.congr_fun fun n ↦ (?_ : _ = _).symm
  have hsq : (Real.sqrt lam0)⁻¹ * (Real.sqrt lam0)⁻¹ = lam0⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hlam.le]
  have hexp : Real.exp (-(x / 2)) * (-Real.exp (-x)) ^ n =
      (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) + 1 / 2) * x) := by
    rw [show -Real.exp (-x) = (-1 : ℝ) * Real.exp (-x) by ring, mul_pow, ← Real.exp_nat_mul]
    calc Real.exp (-(x / 2)) * ((-1 : ℝ) ^ n * Real.exp ((n : ℝ) * -x))
        = (-1 : ℝ) ^ n * (Real.exp (-(x / 2)) * Real.exp ((n : ℝ) * -x)) := by ring
      _ = (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) + 1 / 2) * x) := by
          rw [← Real.exp_add]; congr 2; ring
  rw [scaledHermiteFunction_def]
  calc lam0⁻¹ * Real.exp (-(x / 2)) *
        ((-Real.exp (-x)) ^ n * TauCeti.hermiteFunction n (q / lam0) *
          TauCeti.hermiteFunction n (q / lam0))
      = (Real.exp (-(x / 2)) * (-Real.exp (-x)) ^ n) *
          ((Real.sqrt lam0)⁻¹ * (Real.sqrt lam0)⁻¹) *
          TauCeti.hermiteFunction n (q / lam0) * TauCeti.hermiteFunction n (q / lam0) := by
          rw [hsq]; ring
    _ = (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) + 1 / 2) * x) *
          ((Real.sqrt lam0)⁻¹ * TauCeti.hermiteFunction n (q / lam0)) ^ 2 := by
        rw [hexp]; ring

/-- Complex-temperature extension $\varrho_{\mathrm{ho}}(q; z)$ of the diagonal thermal
density. -/
def rhoHoDiagℂ (lam0 : ℝ) (z : ℂ) (hbar omega q : ℝ) : ℂ :=
  ((lam0 : ℂ) * Complex.sqrt (2 * Real.pi * Complex.sinh (z * (hbar : ℂ) * (omega : ℂ))))⁻¹ *
    Complex.exp (-(Complex.tanh (z * (hbar : ℂ) * (omega : ℂ) / 2) *
      ((q : ℂ) ^ 2 / (lam0 : ℂ) ^ 2)))

/-- Definitional unfolding of `rhoHoDiagℂ`. -/
theorem rhoHoDiagℂ_def (lam0 : ℝ) (z : ℂ) (hbar omega q : ℝ) :
    rhoHoDiagℂ lam0 z hbar omega q =
      ((lam0 : ℂ) * Complex.sqrt (2 * Real.pi * Complex.sinh (z * (hbar : ℂ) * (omega : ℂ))))⁻¹ *
        Complex.exp (-(Complex.tanh (z * (hbar : ℂ) * (omega : ℂ) / 2) *
          ((q : ℂ) ^ 2 / (lam0 : ℂ) ^ 2))) := by rfl

private lemma complex_tanh_add_pi_div_two_mul_I (u : ℂ) :
    Complex.tanh (u + (Real.pi / 2 : ℂ) * Complex.I) = Complex.coth u := by
  have hsh : Complex.sinh (u + (Real.pi / 2 : ℂ) * Complex.I) = Complex.I * Complex.cosh u := by
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp; ring
  have hch : Complex.cosh (u + (Real.pi / 2 : ℂ) * Complex.I) = Complex.I * Complex.sinh u := by
    rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp; ring
  rw [Complex.tanh_eq_sinh_div_cosh, hsh, hch, Complex.coth_def,
    mul_div_mul_left _ _ Complex.I_ne_zero]

/-- Analytic continuation diagonal identity $\mathrm{i}\,\varrho_{\mathrm{ho}}(q; \beta +
\mathrm{i}\pi / (\hbar\omega)) = \varrho_{\mathrm{ho}}^{\mathrm{alt}}(q; \beta)$. -/
theorem I_mul_rhoHoDiagℂ_eq_rhoHoAltDiag {lam0 beta hbar omega : ℝ}
    (hpos : 0 < beta * hbar * omega) (q : ℝ) :
    Complex.I * rhoHoDiagℂ lam0
        ((beta : ℂ) + Complex.I * Real.pi / ((hbar : ℂ) * (omega : ℂ))) hbar omega q =
      (rhoHoAltDiag lam0 beta hbar omega q : ℂ) := by
  have hho : hbar * omega ≠ 0 := by
    intro h
    rw [mul_assoc, h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hhoC : (hbar : ℂ) * (omega : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr hho
  have harg : ((beta : ℂ) + Complex.I * Real.pi / ((hbar : ℂ) * (omega : ℂ))) *
      (hbar : ℂ) * (omega : ℂ) =
      ((beta * hbar * omega : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
    rw [mul_assoc, add_mul, div_mul_cancel₀ _ hhoC]
    push_cast; ring
  have hsh : 2 * (Real.pi : ℂ) *
      Complex.sinh (((beta * hbar * omega : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I) =
      -((2 * Real.pi * Real.sinh (beta * hbar * omega) : ℝ) : ℂ) := by
    rw [Complex.sinh_add_pi_mul_I]; push_cast; ring
  have hnn : (0 : ℂ) ≤ ((2 * Real.pi * Real.sinh (beta * hbar * omega) : ℝ) : ℂ) :=
    Complex.zero_le_real.mpr (mul_nonneg (by positivity) (Real.sinh_pos_iff.mpr hpos).le)
  have hsqrt : Complex.sqrt (-((2 * Real.pi * Real.sinh (beta * hbar * omega) : ℝ) : ℂ)) =
      Complex.I * (Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)) : ℂ) := by
    rw [Complex.sqrt_neg_of_nonneg hnn, Complex.sqrt_of_nonneg hnn, Complex.ofReal_re]
  have hth : Complex.tanh ((((beta * hbar * omega : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I) / 2) =
      (Real.coth (beta * hbar * omega / 2) : ℂ) := by
    rw [show (((beta * hbar * omega : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I) / 2 =
        ((beta * hbar * omega / 2 : ℝ) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring,
      complex_tanh_add_pi_div_two_mul_I, Complex.coth_ofReal]
  rw [rhoHoDiagℂ_def, harg, hsh, hsqrt, hth, rhoHoAltDiag_def, Complex.ofReal_mul, ← mul_assoc]
  have hpref : Complex.I * ((lam0 : ℂ) *
      (Complex.I * (Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)) : ℂ)))⁻¹ =
      (((lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_mul,
      show (lam0 : ℂ) * (Complex.I *
        (Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)) : ℂ)) =
        Complex.I * ((lam0 : ℂ) *
          (Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)) : ℂ)) by ring,
      mul_inv, ← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
  rw [hpref]
  congr 1
  rw [show -(↑(Real.coth (beta * hbar * omega / 2)) * (↑q ^ 2 / ↑lam0 ^ 2)) =
      ((-(Real.coth (beta * hbar * omega / 2) * (q ^ 2 / lam0 ^ 2)) : ℝ) : ℂ) by
    push_cast; ring, Complex.ofReal_exp]

/-- Even-parity diagonal density $\varrho_{\mathrm{ho}}^{\mathrm{even}}(q; \beta)$. -/
def rhoHoEvenDiag (lam0 beta hbar omega q : ℝ) : ℝ :=
  (2 * lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
    (Real.exp (-(Real.tanh (beta * hbar * omega / 2) * (q ^ 2 / lam0 ^ 2))) +
      Real.exp (-(Real.coth (beta * hbar * omega / 2) * (q ^ 2 / lam0 ^ 2))))

/-- Definitional unfolding of `rhoHoEvenDiag`. -/
theorem rhoHoEvenDiag_def (lam0 beta hbar omega q : ℝ) :
    rhoHoEvenDiag lam0 beta hbar omega q =
      (2 * lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
        (Real.exp (-(Real.tanh (beta * hbar * omega / 2) * (q ^ 2 / lam0 ^ 2))) +
          Real.exp (-(Real.coth (beta * hbar * omega / 2) * (q ^ 2 / lam0 ^ 2)))) := by rfl

/-- Odd-parity diagonal density $\varrho_{\mathrm{ho}}^{\mathrm{odd}}(q; \beta)$. -/
def rhoHoOddDiag (lam0 beta hbar omega q : ℝ) : ℝ :=
  (2 * lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
    (Real.exp (-(Real.tanh (beta * hbar * omega / 2) * (q ^ 2 / lam0 ^ 2))) -
      Real.exp (-(Real.coth (beta * hbar * omega / 2) * (q ^ 2 / lam0 ^ 2))))

/-- Definitional unfolding of `rhoHoOddDiag`. -/
theorem rhoHoOddDiag_def (lam0 beta hbar omega q : ℝ) :
    rhoHoOddDiag lam0 beta hbar omega q =
      (2 * lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
        (Real.exp (-(Real.tanh (beta * hbar * omega / 2) * (q ^ 2 / lam0 ^ 2))) -
          Real.exp (-(Real.coth (beta * hbar * omega / 2) * (q ^ 2 / lam0 ^ 2)))) := by rfl

/-- Closed-form split $\varrho_{\mathrm{ho}}^{\mathrm{even}}(q; \beta) =
\frac{1}{2}(\varrho_{\mathrm{ho}}(q; \beta) + \varrho_{\mathrm{ho}}^{\mathrm{alt}}(q; \beta))$. -/
theorem rhoHoEvenDiag_eq_add (lam0 beta hbar omega q : ℝ) :
    rhoHoEvenDiag lam0 beta hbar omega q =
      (rhoHoDiag lam0 beta hbar omega q + rhoHoAltDiag lam0 beta hbar omega q) / 2 := by
  rw [rhoHoEvenDiag_def, rhoHoDiag_def, rhoHoAltDiag_def,
    show 2 * lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)) =
      2 * (lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega))) by ring, mul_inv]
  ring

/-- Closed-form split $\varrho_{\mathrm{ho}}^{\mathrm{odd}}(q; \beta) =
\frac{1}{2}(\varrho_{\mathrm{ho}}(q; \beta) - \varrho_{\mathrm{ho}}^{\mathrm{alt}}(q; \beta))$. -/
theorem rhoHoOddDiag_eq_sub (lam0 beta hbar omega q : ℝ) :
    rhoHoOddDiag lam0 beta hbar omega q =
      (rhoHoDiag lam0 beta hbar omega q - rhoHoAltDiag lam0 beta hbar omega q) / 2 := by
  rw [rhoHoOddDiag_def, rhoHoDiag_def, rhoHoAltDiag_def,
    show 2 * lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)) =
      2 * (lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega))) by ring, mul_inv]
  ring

/-- Complex analytic continuation of `rhoHoEvenDiag` via `rhoHoDiagℂ`. -/
theorem rhoHoEvenDiag_eq_complex {lam0 beta hbar omega : ℝ}
    (hpos : 0 < beta * hbar * omega) (q : ℝ) :
    (rhoHoEvenDiag lam0 beta hbar omega q : ℂ) =
      (1 / 2 : ℂ) * (rhoHoDiag lam0 beta hbar omega q : ℂ) +
        (Complex.I / 2 : ℂ) * rhoHoDiagℂ lam0
          ((beta : ℂ) + Complex.I * Real.pi / ((hbar : ℂ) * (omega : ℂ))) hbar omega q := by
  rw [rhoHoEvenDiag_eq_add, Complex.ofReal_div, Complex.ofReal_add,
    ← I_mul_rhoHoDiagℂ_eq_rhoHoAltDiag hpos q]
  push_cast; ring

/-- Complex analytic continuation of `rhoHoOddDiag` via `rhoHoDiagℂ`. -/
theorem rhoHoOddDiag_eq_complex {lam0 beta hbar omega : ℝ}
    (hpos : 0 < beta * hbar * omega) (q : ℝ) :
    (rhoHoOddDiag lam0 beta hbar omega q : ℂ) =
      (1 / 2 : ℂ) * (rhoHoDiag lam0 beta hbar omega q : ℂ) -
        (Complex.I / 2 : ℂ) * rhoHoDiagℂ lam0
          ((beta : ℂ) + Complex.I * Real.pi / ((hbar : ℂ) * (omega : ℂ))) hbar omega q := by
  rw [rhoHoOddDiag_eq_sub, Complex.ofReal_div, Complex.ofReal_sub,
    ← I_mul_rhoHoDiagℂ_eq_rhoHoAltDiag hpos q]
  push_cast; ring

/-- Even-parity spectral series $\sum_{n\text{ even}} e^{-(n+1/2)\beta\hbar\omega}
\psi_n^{(\lambda_0)}(q)^2 = \varrho_{\mathrm{ho}}^{\mathrm{even}}(q; \beta)$. -/
theorem hasSum_rhoHoEvenDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (q : ℝ) :
    HasSum (fun n : ℕ ↦
        if Even n then
          Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) *
            scaledHermiteFunction lam0 n q ^ 2
        else 0)
      (rhoHoEvenDiag lam0 beta hbar omega q) := by
  rw [rhoHoEvenDiag_eq_add]
  refine ((hasSum_rhoHoDiag hlam hpos q).add
    (hasSum_rhoHoAltDiag hlam hpos q)).div_const 2 |>.congr_fun fun n ↦ ?_
  rcases Nat.even_or_odd n with hev | hodd
  · simp [hev, hev.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr hodd, hodd.neg_one_pow]

/-- Odd-parity spectral series $\sum_{n\text{ odd}} e^{-(n+1/2)\beta\hbar\omega}
\psi_n^{(\lambda_0)}(q)^2 = \varrho_{\mathrm{ho}}^{\mathrm{odd}}(q; \beta)$. -/
theorem hasSum_rhoHoOddDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (q : ℝ) :
    HasSum (fun n : ℕ ↦
        if Odd n then
          Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) *
            scaledHermiteFunction lam0 n q ^ 2
        else 0)
      (rhoHoOddDiag lam0 beta hbar omega q) := by
  rw [rhoHoOddDiag_eq_sub]
  refine ((hasSum_rhoHoDiag hlam hpos q).sub
    (hasSum_rhoHoAltDiag hlam hpos q)).div_const 2 |>.congr_fun fun n ↦ ?_
  rcases Nat.even_or_odd n with hev | hodd
  · simp [Nat.not_odd_iff_even.mpr hev, hev.neg_one_pow]
  · simp [hodd, hodd.neg_one_pow]

/-- Strict positivity of `rhoHoEvenDiag` for `0 < lam0` and `0 < beta * hbar * omega`. -/
theorem rhoHoEvenDiag_pos {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (q : ℝ) : 0 < rhoHoEvenDiag lam0 beta hbar omega q := by
  rw [rhoHoEvenDiag_def]
  have hsh : 0 < Real.sinh (beta * hbar * omega) := Real.sinh_pos_iff.mpr hpos
  positivity

/-- Nonnegativity of `rhoHoOddDiag` for `0 < lam0` and `0 < beta * hbar * omega`. -/
theorem rhoHoOddDiag_nonneg {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (q : ℝ) : 0 ≤ rhoHoOddDiag lam0 beta hbar omega q := by
  rw [← (hasSum_rhoHoOddDiag hlam hpos q).tsum_eq]
  exact tsum_nonneg fun n ↦ by split_ifs <;> positivity

/-- Even spatial parity of `rhoHoEvenDiag` under $q \mapsto -q$. -/
theorem rhoHoEvenDiag_neg (lam0 beta hbar omega q : ℝ) :
    rhoHoEvenDiag lam0 beta hbar omega (-q) = rhoHoEvenDiag lam0 beta hbar omega q := by
  simp only [rhoHoEvenDiag_def, neg_sq]

/-- Even spatial parity of `rhoHoOddDiag` under $q \mapsto -q$. -/
theorem rhoHoOddDiag_neg (lam0 beta hbar omega q : ℝ) :
    rhoHoOddDiag lam0 beta hbar omega (-q) = rhoHoOddDiag lam0 beta hbar omega q := by
  simp only [rhoHoOddDiag_def, neg_sq]

end Papers.arxiv_2306_02695

end
