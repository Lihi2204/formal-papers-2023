module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Noah
   Palmer, "Inverse problem for the nonlinear long wave runup on a plane sloping beach",
   arXiv:2304.04975 (v2), https://arxiv.org/abs/2304.04975v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04975.ShorelinePoisson
public import Papers.arxiv_2304_04975.RepeatedAbel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fundamental Shoreline Integral Equation

This module formalizes the derivation of the fundamental shoreline integral equation from the
shoreline Poisson formula (`ShorelinePoisson`) and the repeated Abel
transform identities (`RepeatedAbel`) in Section 3 of Rybkin, Pelinovsky, and Palmer
(`arXiv:2304.04975v2`, `RybkinetalAML2023.tex`, lines 292–327), proved under standard Lean axioms:

1. **Abel transform of the shoreline trace** (`abelTransform_shoreline_trace`, lines 294–295):
   applying $\mathcal{A}$ to the shoreline Poisson formula yields
   $$(\mathcal{A}\Psi)(\sigma) = \frac{\pi}{2}\Bigl[\psi_0(\sigma) -
   \mathcal{A}\bigl(\tau \mapsto \tau(\mathcal{A}^{-1}\varphi_0)(\tau)\bigr)(\sigma)\Bigr] -
   (\mathcal{A}^2(s\varphi_0))(\sigma).$$
2. **Fundamental shoreline integral equation** (`shoreline_integral_equation` and
   `shoreline_integral_equation_reg`, lines 312–322): substituting the repeated
   Abel identities gives
   $$\psi_0(\sigma) - \sigma\varphi_0(\sigma) +
   \frac{2}{\pi}\int_0^\sigma \bigl[\partial_s K_2(\sigma, s) - s K_0(\sigma, s)\bigr]
   \varphi_0(s)\,ds = \frac{2}{\pi}(\mathcal{A}\Psi)(\sigma),$$
   stated directly with `deriv (ellipticKernel 2 σ) s` as well as its regularized kernel form
   `deriv (ellipticKernel2Reg σ) s`.
3. **Physical shallow-water counterexample** (`unadjusted_shoreline_eq_counterexample`): the
   explicit global polynomial physical shallow-water wave $\eta(x, t) = \frac{1}{2} - t$,
   $u(x, t) = 1$ (with Carrier-Greenspan potentials $\varphi(\sigma, \tau) = 1$,
   $\psi(\sigma, \tau) = -2\tau$) satisfies the nonlinear shallow water system on `wetDomain η` and
   `Set.univ`, the Carrier-Greenspan hodograph correspondence, the linear CG system, and the
   cylindrical wave equation, yet violates the unadjusted Eq. (3.2) for every $\sigma > 0$ (both
   for `deriv (ellipticKernel 2 σ) s` and for `deriv (ellipticKernel2Reg σ) s`).

## Main declarations

* `abelTransform_shoreline_trace`: Abel transform of the shoreline trace
  $\Psi(\tau) = \psi(0, \tau)$ (`RybkinetalAML2023.tex`, lines 294–295).
* `shoreline_integral_equation_reg`: fundamental shoreline integral equation with
  `deriv (ellipticKernel2Reg σ) s`.
* `shoreline_integral_equation`: fundamental shoreline integral equation (`\label{int eq}`, lines
  312–322) stated directly with `deriv (ellipticKernel 2 σ) s`.
* `unadjusted_shoreline_eq_counterexample`: physical shallow-water counterexample refuting the
  unadjusted Eq. (3.2) for both `ellipticKernel 2` and `ellipticKernel2Reg`.

## Source correspondence

* `RybkinetalAML2023.tex` (`arXiv:2304.04975v2`, Section 3):
  * Unnumbered display (lines 294–295): `abelTransform_shoreline_trace`.
  * `\label{int eq}` (lines 312–322): `shoreline_integral_equation`,
    `shoreline_integral_equation_reg`, `unadjusted_shoreline_eq_counterexample`.

## Formalization Notes

In `RybkinetalAML2023.tex` (Section 3, lines 309 and 318 `\label{int eq}`), the factor
$\frac{2}{\pi}$ from $(\mathcal{A}^{-1}\varphi_0)(\tau) = \frac{2}{\pi}(\varphi_0(0) +
\tau\mathcal{A}(\varphi_0')(\tau))$ is dropped in $\mathcal{A}(\tau(\mathcal{A}^{-1}\varphi_0))
(\sigma)$, and integrating $\int_0^\sigma K_2(\sigma, s)\varphi_0'(s)\,ds$ by parts omits the
nonzero upper boundary value $K_2(\sigma, \sigma^-) = \frac{\pi}{2}\sigma$, missing the term
$-\sigma\varphi_0(\sigma)$ in Eq. (3.2). Both are restored in `shoreline_integral_equation` and
`shoreline_integral_equation_reg`, and `unadjusted_shoreline_eq_counterexample` refutes the
unadjusted equation on an explicit polynomial shallow-water wave for every $\sigma > 0$.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2304_04975

/-! ### Abel Transform of the Shoreline Trace -/

section ShorelineTrace

private lemma abelTransform_const_mul (c : ℝ) (f : ℝ → ℝ) (σ : ℝ) :
    abelTransform (fun τ ↦ c * f τ) σ = c * abelTransform f σ :=
  abelTransform_smul c f σ

private lemma abelTransform_congr_Ioo {f g : ℝ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ) (h : EqOn f g (Ioo 0 σ)) :
    abelTransform f σ = abelTransform g σ := by
  rw [abelTransform_def, abelTransform_def,
    intervalIntegral.integral_of_le hσ, intervalIntegral.integral_of_le hσ,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  rw [h hτ]

private lemma intervalIntegrable_div_sqrt_of_bound {g : ℝ → ℝ} {σ C : ℝ} (hσ0 : 0 < σ)
    (hg_cont : ContinuousOn g (Ioo 0 σ)) (hg_le : ∀ τ ∈ Ioo 0 σ, |g τ| ≤ C) :
    IntervalIntegrable (fun τ ↦ g τ / Real.sqrt (σ ^ 2 - τ ^ 2)) volume 0 σ := by
  have hden_cont : ContinuousOn (fun τ ↦ Real.sqrt (σ ^ 2 - τ ^ 2)) (Ioo 0 σ) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn
  have hden_ne : ∀ τ ∈ Ioo 0 σ, Real.sqrt (σ ^ 2 - τ ^ 2) ≠ 0 := fun τ hτ ↦
    (Real.sqrt_pos.mpr (by nlinarith [hτ.1, hτ.2])).ne'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hσ0.le, integrableOn_Ioc_iff_integrableOn_Ioo]
  refine (integrableOn_const_mul_inv_sqrt (c := C) hσ0).mono'
    ((hg_cont.div hden_cont hden_ne).aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, ← one_div]
  exact mul_le_mul_of_nonneg_right (hg_le τ hτ) (by positivity)

private lemma intervalIntegrable_abelInvTransform_div_sqrt {f : ℝ → ℝ} {σ R : ℝ}
    (hσ0 : 0 < σ) (hσR : σ < R) (hf : ContDiffOn ℝ 1 f (Icc 0 R)) :
    IntervalIntegrable (fun τ ↦ abelInvTransform f τ / Real.sqrt (σ ^ 2 - τ ^ 2)) volume 0 σ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc (hσ0.trans hσR)) le_rfl)
  exact intervalIntegrable_div_sqrt_of_bound hσ0 (continuousOn_abelInvTransform_Ioo hσ0 hσR hf)
    fun _ hτ ↦ abs_abelInvTransform_le hσ0 hσR hf hM hτ

private lemma intervalIntegrable_id_mul_abelInvTransform_div_sqrt {f : ℝ → ℝ} {σ R : ℝ}
    (hσ0 : 0 < σ) (hσR : σ < R) (hf : ContDiffOn ℝ 1 f (Icc 0 R)) :
    IntervalIntegrable (fun τ ↦ τ * abelInvTransform f τ / Real.sqrt (σ ^ 2 - τ ^ 2))
      volume 0 σ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc (hσ0.trans hσR)) le_rfl)
  refine intervalIntegrable_div_sqrt_of_bound
    (C := σ * ((2 / Real.pi) * (|f 0| + σ * (M * (Real.pi / 2))))) hσ0
    (continuousOn_id.mul (continuousOn_abelInvTransform_Ioo hσ0 hσR hf)) fun τ hτ ↦ ?_
  rw [abs_mul, abs_of_pos hτ.1]
  exact mul_le_mul hτ.2.le (abs_abelInvTransform_le hσ0 hσR hf hM hτ) (abs_nonneg _) hσ0.le

private lemma intervalIntegrable_abelTransform_mul_div_sqrt {f : ℝ → ℝ} {σ : ℝ}
    (hσ0 : 0 < σ) (hf : ContinuousOn f (Icc 0 σ)) :
    IntervalIntegrable
      (fun τ ↦ abelTransform (fun s ↦ s * f s) τ / Real.sqrt (σ ^ 2 - τ ^ 2)) volume 0 σ := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hcont_int := continuousOn_integral_sin hσ0.le (continuousOn_id.mul hf)
  have heq : EqOn (abelTransform (fun s ↦ s * f s))
      (fun u ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), (u * Real.sin θ) * f (u * Real.sin θ))
      (Ioo 0 σ) := fun u hu ↦ abelTransform_eq_integral_sin hu.1
  refine intervalIntegrable_div_sqrt_of_bound (C := σ * M0 * (Real.pi / 2)) hσ0
    ((hcont_int.mono Ioo_subset_Icc_self).congr heq) fun τ hτ ↦ ?_
  rw [← Real.norm_eq_abs, abelTransform_eq_integral_sin hτ.1]
  calc ‖∫ θ in (0 : ℝ)..(Real.pi / 2), (τ * Real.sin θ) * f (τ * Real.sin θ)‖
      ≤ (σ * M0) * |Real.pi / 2 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
        rw [uIoc_of_le (by positivity)] at hθ
        have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le
          (hθ.2.trans (by linarith [Real.pi_pos]))
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hτ.1.le hsin_nn)]
        exact mul_le_mul (by nlinarith [hτ.1, hτ.2, hsin_nn, Real.sin_le_one θ])
          (hM0 _ ⟨mul_nonneg hτ.1.le hsin_nn,
            by nlinarith [hτ.1, hτ.2, hsin_nn, Real.sin_le_one θ]⟩)
          (norm_nonneg _) hσ0.le
    _ = σ * M0 * (Real.pi / 2) := by rw [sub_zero, abs_of_pos (by positivity)]

/-- **Abel transform of the shoreline trace** (`RybkinetalAML2023.tex`, lines 294–295): for any
$C^2$ solution $(\varphi, \psi)$ of the linear Carrier-Greenspan system on an open neighborhood
$U \supseteq [0, R] \times [0, R]$ with Cauchy data $\varphi(s, 0) = \varphi_0(s)$,
$\psi(s, 0) = \psi_0(s)$ and shoreline trace $\Psi(\tau) = \psi(0, \tau)$, for every
$\sigma \in (0, R)$,
$$(\mathcal{A}\Psi)(\sigma) = \frac{\pi}{2}\Bigl[\psi_0(\sigma) -
\mathcal{A}\bigl(\tau \mapsto \tau(\mathcal{A}^{-1}\varphi_0)(\tau)\bigr)(\sigma)\Bigr] -
(\mathcal{A}^2(s\varphi_0))(\sigma).$$ -/
theorem abelTransform_shoreline_trace {φ ψ : ℝ → ℝ → ℝ} {φ₀ ψ₀ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {σ R : ℝ}
    (hU : IsOpen U) (hσ0 : 0 < σ) (hσR : σ < R) (hU_sub : Icc 0 R ×ˢ Icc 0 R ⊆ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hsys : IsLinearCGSystem φ ψ U)
    (hφ_ic : ∀ s ∈ Icc 0 R, φ s 0 = φ₀ s)
    (hψ_ic : ∀ s ∈ Icc 0 R, ψ s 0 = ψ₀ s) :
    abelTransform (fun τ ↦ ψ 0 τ) σ =
      (Real.pi / 2) * (ψ₀ σ - abelTransform (fun τ ↦ τ * abelInvTransform φ₀ τ) σ) -
        abelTransform (abelTransform (fun s ↦ s * φ₀ s)) σ := by
  have hR : 0 < R := hσ0.trans hσR
  have hsub0 : Icc 0 R ×ˢ {0} ⊆ U := by
    rintro ⟨s, _⟩ ⟨hs, rfl⟩; exact hU_sub ⟨hs, ⟨le_rfl, hR.le⟩⟩
  have hφ₀_c1 : ContDiffOn ℝ 1 φ₀ (Icc 0 R) := contDiffOn_slice_zero hsub0 hφ hφ_ic
  have hψ₀_c1 : ContDiffOn ℝ 1 ψ₀ (Icc 0 R) := contDiffOn_slice_zero hsub0 hψ hψ_ic
  have h_abel_psi := abelTransform_congr_Ioo hσ0.le (f := fun τ ↦ ψ 0 τ)
    (g := fun τ ↦ (Real.pi / 2) * (abelInvTransform ψ₀ τ - τ * abelInvTransform φ₀ τ) -
      abelTransform (fun s ↦ s * φ₀ s) τ) fun τ hτ ↦
    shoreline_poisson_formula_abel hU hτ.1 (hτ.2.trans hσR) hU_sub hφ hψ hsys hφ_ic hψ_ic
  have h_int_aψ := intervalIntegrable_abelInvTransform_div_sqrt hσ0 hσR hψ₀_c1
  have h_int_aφ := intervalIntegrable_id_mul_abelInvTransform_div_sqrt hσ0 hσR hφ₀_c1
  have h_int1 : IntervalIntegrable
      (fun τ ↦ (Real.pi / 2) * (abelInvTransform ψ₀ τ - τ * abelInvTransform φ₀ τ) /
        Real.sqrt (σ ^ 2 - τ ^ 2)) volume 0 σ := by
    have heq : (fun τ ↦ (Real.pi / 2) * (abelInvTransform ψ₀ τ - τ * abelInvTransform φ₀ τ) /
        Real.sqrt (σ ^ 2 - τ ^ 2)) =
        fun τ ↦ (Real.pi / 2) * (abelInvTransform ψ₀ τ / Real.sqrt (σ ^ 2 - τ ^ 2) -
          τ * abelInvTransform φ₀ τ / Real.sqrt (σ ^ 2 - τ ^ 2)) := funext fun τ ↦ by ring
    rw [heq]
    exact (h_int_aψ.sub h_int_aφ).const_mul (Real.pi / 2)
  have h_int2 := intervalIntegrable_abelTransform_mul_div_sqrt hσ0
    (hφ₀_c1.continuousOn.mono (Icc_subset_Icc_right hσR.le))
  have h_sub_step :
      abelTransform
        (fun τ ↦ (Real.pi / 2) * (abelInvTransform ψ₀ τ - τ * abelInvTransform φ₀ τ) -
          abelTransform (fun s ↦ s * φ₀ s) τ) σ =
      abelTransform
        (fun τ ↦ (Real.pi / 2) * (abelInvTransform ψ₀ τ - τ * abelInvTransform φ₀ τ)) σ -
      abelTransform (abelTransform (fun s ↦ s * φ₀ s)) σ := by
    rw [abelTransform_def, abelTransform_def, abelTransform_def,
      ← intervalIntegral.integral_sub h_int1 h_int2]
    congr 1 with τ; ring
  have h_sub_a :
      abelTransform (fun τ ↦ abelInvTransform ψ₀ τ - τ * abelInvTransform φ₀ τ) σ =
        abelTransform (abelInvTransform ψ₀) σ -
          abelTransform (fun τ ↦ τ * abelInvTransform φ₀ τ) σ := by
    rw [abelTransform_def, abelTransform_def, abelTransform_def,
      ← intervalIntegral.integral_sub h_int_aψ h_int_aφ]
    congr 1 with τ; ring
  rw [h_abel_psi, h_sub_step, abelTransform_const_mul, h_sub_a,
    abelTransform_abelInvTransform hσ0 hσR hψ₀_c1]

end ShorelineTrace

/-! ### Fundamental Shoreline Integral Equation -/

section ShorelineIntegralEquation

private lemma integral_deriv_ellipticKernel_congr_reg {σ : ℝ} (hσ : 0 ≤ σ) (g : ℝ → ℝ → ℝ) :
    (∫ s in (0 : ℝ)..σ, g (deriv (ellipticKernel 2 σ) s) s) =
      ∫ s in (0 : ℝ)..σ, g (deriv (ellipticKernel2Reg σ) s) s := by
  rw [intervalIntegral.integral_of_le hσ, intervalIntegral.integral_of_le hσ,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [(hasDerivAt_ellipticKernel_two hs.1 hs.2).deriv,
    (hasDerivAt_ellipticKernel2Reg hs.1 hs.2).deriv]

/-- **Fundamental shoreline integral equation (regularized kernel form)** (`\label{int eq}`,
`RybkinetalAML2023.tex`, lines 312–322, with the exact $\frac{2}{\pi}$ prefactor and
$-\sigma\varphi_0(\sigma)$ integration-by-parts boundary term), expressed in terms of
$\partial_s K_2^{\mathrm{reg}}(\sigma, s)$. -/
theorem shoreline_integral_equation_reg {φ ψ : ℝ → ℝ → ℝ} {φ₀ ψ₀ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {σ R : ℝ}
    (hU : IsOpen U) (hσ0 : 0 < σ) (hσR : σ < R) (hU_sub : Icc 0 R ×ˢ Icc 0 R ⊆ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hsys : IsLinearCGSystem φ ψ U)
    (hφ_ic : ∀ s ∈ Icc 0 R, φ s 0 = φ₀ s)
    (hψ_ic : ∀ s ∈ Icc 0 R, ψ s 0 = ψ₀ s) :
    ψ₀ σ - σ * φ₀ σ +
      (2 / Real.pi) *
        ∫ s in (0 : ℝ)..σ,
          (deriv (ellipticKernel2Reg σ) s - s * ellipticKernel 0 σ s) * φ₀ s =
      (2 / Real.pi) * abelTransform (fun τ ↦ ψ 0 τ) σ := by
  have hR : 0 < R := hσ0.trans hσR
  have hsub0 : Icc 0 R ×ˢ {0} ⊆ U := by
    rintro ⟨s, _⟩ ⟨hs, rfl⟩; exact hU_sub ⟨hs, ⟨le_rfl, hR.le⟩⟩
  have hφ₀_c1 : ContDiffOn ℝ 1 φ₀ (Icc 0 R) := contDiffOn_slice_zero hsub0 hφ hφ_ic
  have hφ₀_c_σ : ContinuousOn φ₀ (Icc 0 σ) :=
    hφ₀_c1.continuousOn.mono (Icc_subset_Icc_right hσR.le)
  have h_merge :
      (∫ s in (0 : ℝ)..σ, (deriv (ellipticKernel2Reg σ) s - s * ellipticKernel 0 σ s) * φ₀ s) =
      (∫ s in (0 : ℝ)..σ, deriv (ellipticKernel2Reg σ) s * φ₀ s) -
      (∫ s in (0 : ℝ)..σ, s * φ₀ s * ellipticKernel 0 σ s) := by
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_deriv_ellipticKernel2Reg_mul hσ0 hφ₀_c_σ)
      (intervalIntegrable_ellipticKernel_zero_mul hσ0 hφ₀_c_σ)]
    congr 1 with s; ring
  have htrace := abelTransform_shoreline_trace hU hσ0 hσR hU_sub hφ hψ hsys hφ_ic hψ_ic
  rw [abelTransform_mul_abelInvTransform_ibp hσ0 hσR hφ₀_c1,
    abelTransform_sq_mul_identity hσ0 hφ₀_c_σ] at htrace
  rw [htrace, h_merge]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Fundamental shoreline integral equation** (`\label{int eq}`, `RybkinetalAML2023.tex`,
lines 312–322, with the exact $\frac{2}{\pi}$ prefactor and $-\sigma\varphi_0(\sigma)$
integration-by-parts boundary term): for any $C^2$ solution $(\varphi, \psi)$ of the linear
Carrier-Greenspan system on an open neighborhood $U \supseteq [0, R] \times [0, R]$ with Cauchy
data $\varphi(s, 0) = \varphi_0(s)$, $\psi(s, 0) = \psi_0(s)$ and shoreline trace
$\Psi(\tau) = \psi(0, \tau)$, for every $\sigma \in (0, R)$,
$$\psi_0(\sigma) - \sigma\varphi_0(\sigma) +
\frac{2}{\pi}\int_0^\sigma \bigl[\partial_s K_2(\sigma, s) - s K_0(\sigma, s)\bigr]
\varphi_0(s)\,ds = \frac{2}{\pi}(\mathcal{A}\Psi)(\sigma).$$ -/
theorem shoreline_integral_equation {φ ψ : ℝ → ℝ → ℝ} {φ₀ ψ₀ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {σ R : ℝ}
    (hU : IsOpen U) (hσ0 : 0 < σ) (hσR : σ < R) (hU_sub : Icc 0 R ×ˢ Icc 0 R ⊆ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hsys : IsLinearCGSystem φ ψ U)
    (hφ_ic : ∀ s ∈ Icc 0 R, φ s 0 = φ₀ s)
    (hψ_ic : ∀ s ∈ Icc 0 R, ψ s 0 = ψ₀ s) :
    ψ₀ σ - σ * φ₀ σ +
      (2 / Real.pi) *
        ∫ s in (0 : ℝ)..σ,
          (deriv (ellipticKernel 2 σ) s - s * ellipticKernel 0 σ s) * φ₀ s =
      (2 / Real.pi) * abelTransform (fun τ ↦ ψ 0 τ) σ := by
  rw [integral_deriv_ellipticKernel_congr_reg hσ0.le
    (fun d s ↦ (d - s * ellipticKernel 0 σ s) * φ₀ s)]
  exact shoreline_integral_equation_reg hU hσ0 hσR hU_sub hφ hψ hsys hφ_ic hψ_ic

end ShorelineIntegralEquation

/-! ### Physical Shallow-Water Counterexample to Unadjusted Eq. (3.2) -/

section Counterexample

/-- Counterexample demonstrating that the unadjusted Eq. (3.2) (`\label{int eq}` in
`RybkinetalAML2023.tex`, line 318), which omits both the $\frac{2}{\pi}$ prefactor in front of
$\partial_s K_2(\sigma, s)$ and the integration-by-parts boundary term $-\sigma\varphi_0(\sigma)$,
is false for every $\sigma > 0$ on the exact global polynomial physical shallow-water wave
$\eta(x, t) = \frac{1}{2} - t$, $u(x, t) = 1$, with Carrier-Greenspan hodograph potentials
$\varphi(\sigma, \tau) = 1$, $\psi(\sigma, \tau) = -2\tau$ (giving $\varphi_0(\sigma) = 1$,
$\psi_0(\sigma) = 0$, and $\Psi(\tau) = -2\tau$), both for `deriv (ellipticKernel 2 σ) s` and for
`deriv (ellipticKernel2Reg σ) s`. -/
theorem unadjusted_shoreline_eq_counterexample {σ : ℝ} (hσ : 0 < σ) :
    let η : ℝ → ℝ → ℝ := fun _ t ↦ 1 / 2 - t
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let φ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let ψ : ℝ → ℝ → ℝ := fun _ τ ↦ -2 * τ
    let φ₀ : ℝ → ℝ := fun _ ↦ 1
    let ψ₀ : ℝ → ℝ := fun _ ↦ 0
    IsShallowWaterSolution η u (wetDomain η) ∧
      IsShallowWaterSolution η u Set.univ ∧
      IsCarrierGreenspanTransform η u φ ψ Set.univ ∧
      IsLinearCGSystem φ ψ Set.univ ∧
      IsCylindricalWaveSolution ψ {p : ℝ × ℝ | 0 < p.1} ∧
      (∀ s, φ s 0 = φ₀ s) ∧
      (∀ s, ψ s 0 = ψ₀ s) ∧
      ψ₀ σ + ∫ s in (0 : ℝ)..σ,
        (deriv (ellipticKernel 2 σ) s - (2 * s / Real.pi) * ellipticKernel 0 σ s) * φ₀ s ≠
        (2 / Real.pi) * abelTransform (fun τ ↦ ψ 0 τ) σ ∧
      ψ₀ σ + ∫ s in (0 : ℝ)..σ,
        (deriv (ellipticKernel2Reg σ) s - (2 * s / Real.pi) * ellipticKernel 0 σ s) * φ₀ s ≠
        (2 / Real.pi) * abelTransform (fun τ ↦ ψ 0 τ) σ := by
  intro η u φ ψ φ₀ ψ₀
  have hswe_univ : IsShallowWaterSolution η u Set.univ := by
    intro ⟨x, t⟩ _
    have hηx : HasDerivAt (fun x' : ℝ ↦ η x' t) 0 x := hasDerivAt_const x _
    have hηt : HasDerivAt (fun t' : ℝ ↦ η x t') (-1) t :=
      ((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hux : HasDerivAt (fun x' : ℝ ↦ u x' t) 0 x := hasDerivAt_const x _
    have hut : HasDerivAt (fun t' : ℝ ↦ u x t') 0 t := hasDerivAt_const t _
    refine ⟨hηx.differentiableAt, hηt.differentiableAt, hux.differentiableAt,
      hut.differentiableAt, ?_, ?_⟩ <;>
    · simp only [curriedPartialX_apply, curriedPartialY_apply,
        hηx.deriv, hηt.deriv, hux.deriv, hut.deriv, u]
      ring
  have hswe_wet : IsShallowWaterSolution η u (wetDomain η) := hswe_univ.mono (subset_univ _)
  have hcg : IsCarrierGreenspanTransform η u φ ψ Set.univ := by
    intro ⟨σ', τ⟩ _
    simp only [cgPhysicalX_apply, cgPhysicalT_apply, η, u, φ, ψ]
    exact ⟨trivial, by ring, by ring, by ring⟩
  have hsys : IsLinearCGSystem φ ψ Set.univ := by
    rintro ⟨s, τ⟩ _
    have hxφ : curriedPartialX φ s τ = 0 := by
      rw [curriedPartialX_apply]; exact deriv_const s (1 : ℝ)
    have hyφ : curriedPartialY φ s τ = 0 := by
      rw [curriedPartialY_apply]; exact deriv_const τ (1 : ℝ)
    have hxψ : curriedPartialX ψ s τ = 0 := by
      rw [curriedPartialX_apply]; exact deriv_const s (-2 * τ)
    have hyψ : curriedPartialY ψ s τ = -2 := by
      rw [curriedPartialY_apply]
      exact ((hasDerivAt_id τ).const_mul (-2 : ℝ)).congr_deriv (by ring) |>.deriv
    rw [hxφ, hyφ, hxψ, hyψ]; dsimp [φ]; constructor <;> ring
  have hwave : IsCylindricalWaveSolution ψ {p : ℝ × ℝ | 0 < p.1} :=
    cg_wave_equation (isOpen_lt continuous_const continuous_fst) (fun _ hp ↦ hp)
      (fun _ _ ↦ contDiffAt_const) (fun p _ ↦ hsys p trivial)
  have h_rhs : (2 / Real.pi) * abelTransform (fun τ ↦ ψ 0 τ) σ = -(4 / Real.pi) * σ := by
    have hψ_id : (fun τ ↦ ψ 0 τ) = (-2 : ℝ) • id := by ext τ; dsimp [ψ]
    rw [hψ_id, abelTransform_smul, abelTransform_id hσ.le]; ring
  have h_k0_int : (∫ s in (0 : ℝ)..σ, s * ellipticKernel 0 σ s) = σ := by
    have h1 := abelTransform_sq_mul_identity (φ₀ := fun _ ↦ 1) hσ continuousOn_const
    have h_lhs1 : abelTransform (abelTransform (fun s ↦ s * (1 : ℝ))) σ = σ := by
      rw [abelTransform_congr_Ioo hσ.le (g := id) fun t ht ↦ by
        rw [show (fun s : ℝ ↦ s * (1 : ℝ)) = id from funext mul_one, abelTransform_id ht.1.le]; rfl,
        abelTransform_id hσ.le]
    rw [h_lhs1] at h1
    simpa [mul_one] using h1.symm
  have h_dk2_int : (∫ s in (0 : ℝ)..σ, deriv (ellipticKernel2Reg σ) s) =
      (Real.pi / 2 - 1) * σ := by
    have h2 := abelTransform_mul_abelInvTransform_ibp (φ₀ := fun _ ↦ 1) (R := σ + 1)
      hσ (lt_add_one σ) contDiffOn_const
    have h_lhs2 : abelTransform (fun τ ↦ τ * abelInvTransform (fun _ ↦ (1 : ℝ)) τ) σ =
        (2 / Real.pi) * σ := by
      rw [abelTransform_congr_Ioo hσ.le (g := fun τ ↦ (2 / Real.pi) * τ) fun τ hτ ↦ by
        dsimp only
        rw [abelInvTransform_eq_of_contDiff hτ.1 (hτ.2.trans (lt_add_one σ)) contDiffOn_const,
          deriv_const', show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, abelTransform_zero]
        ring,
        abelTransform_const_mul, show (fun τ : ℝ ↦ τ) = id from rfl, abelTransform_id hσ.le]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h2' : (2 / Real.pi) * ∫ s in (0 : ℝ)..σ, deriv (ellipticKernel2Reg σ) s =
        (1 - 2 / Real.pi) * σ := by
      have h_rhs2 : ∫ s in (0 : ℝ)..σ, deriv (ellipticKernel2Reg σ) s * (1 : ℝ) =
          ∫ s in (0 : ℝ)..σ, deriv (ellipticKernel2Reg σ) s := by simp
      rw [h_lhs2, h_rhs2] at h2
      linarith
    calc ∫ s in (0 : ℝ)..σ, deriv (ellipticKernel2Reg σ) s
        = (Real.pi / 2) * ((2 / Real.pi) *
            ∫ s in (0 : ℝ)..σ, deriv (ellipticKernel2Reg σ) s) := by field_simp [hpi_ne]
      _ = (Real.pi / 2 - 1) * σ := by rw [h2']; field_simp [hpi_ne]
  have h_unadj_val :
      ψ₀ σ + ∫ s in (0 : ℝ)..σ,
        (deriv (ellipticKernel2Reg σ) s - (2 * s / Real.pi) * ellipticKernel 0 σ s) * φ₀ s =
      (Real.pi / 2 - 1 - 2 / Real.pi) * σ := by
    dsimp [ψ₀, φ₀]
    have h_i1 : IntervalIntegrable (fun s ↦ deriv (ellipticKernel2Reg σ) s) volume 0 σ := by
      simpa using intervalIntegrable_deriv_ellipticKernel2Reg_mul hσ
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 σ))
    have h_i2 : IntervalIntegrable (fun s ↦ s * ellipticKernel 0 σ s) volume 0 σ := by
      simpa using intervalIntegrable_ellipticKernel_zero_mul hσ
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 σ))
    have h_eq : (fun s ↦
        (deriv (ellipticKernel2Reg σ) s - (2 * s / Real.pi) * ellipticKernel 0 σ s) * 1) =
        fun s ↦ deriv (ellipticKernel2Reg σ) s - (2 / Real.pi) * (s * ellipticKernel 0 σ s) :=
      funext fun s ↦ by ring
    rw [zero_add, h_eq, intervalIntegral.integral_sub h_i1 (h_i2.const_mul (2 / Real.pi)),
      intervalIntegral.integral_const_mul, h_dk2_int, h_k0_int]
    ring
  have h_neq_reg :
      ψ₀ σ + ∫ s in (0 : ℝ)..σ,
        (deriv (ellipticKernel2Reg σ) s - (2 * s / Real.pi) * ellipticKernel 0 σ s) * φ₀ s ≠
        (2 / Real.pi) * abelTransform (fun τ ↦ ψ 0 τ) σ := by
    rw [h_unadj_val, h_rhs]
    intro heq
    have hdiff : (Real.pi / 2 - 1 + 2 / Real.pi) * σ = 0 := by
      calc (Real.pi / 2 - 1 + 2 / Real.pi) * σ
          = (Real.pi / 2 - 1 - 2 / Real.pi) * σ + (4 / Real.pi) * σ := by ring
        _ = -(4 / Real.pi) * σ + (4 / Real.pi) * σ := by rw [heq]
        _ = 0 := by ring
    have hpos_coeff : 0 < Real.pi / 2 - 1 + 2 / Real.pi := by
      have := Real.two_le_pi
      have : (0 : ℝ) < 2 / Real.pi := by positivity
      linarith
    exact (mul_pos hpos_coeff hσ).ne' hdiff
  have h_neq_kern :
      ψ₀ σ + ∫ s in (0 : ℝ)..σ,
        (deriv (ellipticKernel 2 σ) s - (2 * s / Real.pi) * ellipticKernel 0 σ s) * φ₀ s ≠
        (2 / Real.pi) * abelTransform (fun τ ↦ ψ 0 τ) σ := by
    rw [integral_deriv_ellipticKernel_congr_reg hσ.le
      (fun d s ↦ (d - (2 * s / Real.pi) * ellipticKernel 0 σ s) * φ₀ s)]
    exact h_neq_reg
  exact ⟨hswe_wet, hswe_univ, hcg, hsys, hwave, fun _ ↦ rfl,
    fun _ ↦ by dsimp [ψ, ψ₀]; ring, h_neq_kern, h_neq_reg⟩

end Counterexample

end Papers.arxiv_2304_04975
