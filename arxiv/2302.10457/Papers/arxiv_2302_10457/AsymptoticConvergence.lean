module
/- Source paper attribution (adapted work):
   Adapted from: Dima Abou El Nasser El Yafi and Victor Péron, "Efficient Asymptotic Models for
   Axisymmetric Eddy Current Problems in Linear Ferromagnetic Materials", arXiv:2302.10457 (v1),
   https://arxiv.org/abs/2302.10457v1. Copyright (c) 2023 Dima Abou El Nasser El Yafi and Victor
   Péron, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2302_10457.RadialSolutions

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Meridian Variational Formulation, Multiscale Operator Expansion, and Convergence Rates

This module completes the formalization of `arXiv:2302.10457v1` across Section 3.2.2, Section 3.3.1
(Remark 2), Appendix A.2, and Section 5:

1. **Meridian weighted Sobolev spaces and variational formulation** (`Section 3.2.2`,
   `main.tex:252--281`): weighted Lebesgue spaces $L^2_\alpha(\Omega^m)$, weighted Sobolev spaces
   $H^1_1(\Omega^m)$ and $V^1_{1,\Gamma^m}(\Omega^m)$, the null trace on the rotation axis
   $\Gamma_0$ (Remark 1), the 3D-to-2D integrand correspondence for `orthoradialLift`, the
   meridian sesquilinear form $a(u, v)$, real/imaginary energy identities, kernel characterization,
   and a smooth compactly supported non-vacuity witness in $V^1_{1,\Gamma^m}(\Omega^m)$.
2. **Real-valuedness and multiscale operator expansion** (`Section 3.3.1 Remark 2`,
   `Appendix A.2`, `main.tex:354--356, 588--653`): conjugation invariance of the general
   exterior asymptotic BVPs for $A_0^+$ and $A_1^+$, real-valuedness of cylindrical $A_0^+$ and
   $A_1^+$ for real boundary data $k \in \mathbb{R}$, leading-order inner operators $C_0$, $C_1$,
   and interface operator $\mathrm{B}_0$, and exact agreement of $C_1(\mathfrak{A}_0)$ with the
   order-1 boundary-layer ODE forcing.
3. **Weighted $L^2_1([R_1, R_2])$ error norm, Table 1 parameters, and asymptotic convergence**
   (`Section 5`, `main.tex:463--548`): certified numerical bounds on $\delta$
   and $\varepsilon$ for Table 1, Hankel-ray convergence $\rho(\mu_r) = 1 + O(\varepsilon)$,
   first-order $O(\varepsilon)$ convergence of $A_0^+$, second-order $O(\varepsilon^2)$
   convergence of $A_0^+ + \frac{\varepsilon}{\hat{\alpha}} A_1^+$, second-order $O(\varepsilon^2)$
   agreement of the Leontovich impedance model $A_1^\varepsilon$, exact $L^2_1$ norm of $A_0^+$,
   reference norm limit, and relative $L^2_1$ error rates for all three models.

## Main declarations

* Meridian variational setting: `MemWeightedL2Meridian`, `normWeightedL2MeridianSq`,
  `normWeightedL2MeridianSq_nonneg`, `MemWeightedH1Meridian`, `MemVariationalSpaceVMeridian`,
  `memVariationalSpaceVMeridian_zero`, `meridianOrthoradialCurlR`, `meridianSesquilinearForm`,
  `SatisfiesMeridianVariationalProblem`, `re_meridianSesquilinearForm_self`,
  `im_meridianSesquilinearForm_self`, `re_meridianSesquilinearForm_self_nonneg`,
  `im_meridianSesquilinearForm_self_nonpos`, `eq_zero_on_axis_of_memWeightedL2Meridian_neg_one`,
  `eq_zero_on_axis_of_memVariationalSpaceVMeridian`, `sesquilinearDot_orthoradialLift`,
  `sesquilinearDot_curl3DC_orthoradialLift`, `meridianSesquilinearForm_self_eq_zero_imp`,
  `exists_memVariationalSpaceVMeridian_smooth_bump`.
* Real-valuedness and multiscale operators: `im_cylAsymptoticA0_ofReal`,
  `im_cylAsymptoticA1_ofReal`, `satisfiesAsymptoticA0BVP_star`, `satisfiesAsymptoticA1BVP_star`,
  `asympOpC0`, `asympOpC1`, `asympBoundaryOpB0`, `asympOpC1_profileA0`.
* Weighted radial $L^2_1$ error, Table 1 benchmarks, and convergence rates:
  `normWeightedL2RadialSq`, `relWeightedL2RadialError`, `table1MuR`, `table1Sigma`, `table1Freq`,
  `table1Omega`, `table1R1`, `table1R2`, `table1K`, `table1_skinDepth_bounds`,
  `table1_epsParam_bounds`, `cylBesselRatio`, `baseRayParam`, `tendsto_cylBesselRatio_atTop`,
  `tendsto_sqrt_mul_cylBesselRatio_sub_one_atTop`, `isBigO_cylBesselRatio_sub_one_epsParam`,
  `tendsto_cylGlobalCoeffA_div_epsParam_atTop`, `isBigO_cylGlobalCoeffA_sub_firstOrder_epsParamSq`,
  `isBigO_cylGlobalAplus_sub_A0_uniform`, `isBigO_normWeightedL2RadialSq_firstOrder`,
  `isBigO_cylGlobalAplus_sub_secondOrder_uniform`, `isBigO_normWeightedL2RadialSq_secondOrder`,
  `norm_cylImpedanceSol_sub_secondOrder_le`, `isBigO_cylGlobalAplus_sub_impedance_uniform`,
  `normWeightedL2RadialSq_cylAsymptoticA0`, `normWeightedL2RadialSq_cylAsymptoticA0_pos`,
  `tendsto_normWeightedL2RadialSq_cylGlobalAplus`, `isBigO_normWeightedL2RadialSq_impedance`,
  `isBigO_relWeightedL2RadialError_firstOrder`, `isBigO_relWeightedL2RadialError_secondOrder`,
  `isBigO_relWeightedL2RadialError_impedance`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.10457v1`):
* Section 3.2.2, Eq. (13) & Remark 1 (`\label{norm L21}`,
  `main.tex:252--281`): `MemWeightedL2Meridian`, `normWeightedL2MeridianSq`,
  `MemWeightedH1Meridian`, `MemVariationalSpaceVMeridian`, `meridianOrthoradialCurlR`,
  `meridianSesquilinearForm`, `SatisfiesMeridianVariationalProblem`,
  `re_meridianSesquilinearForm_self`, `im_meridianSesquilinearForm_self`,
  `eq_zero_on_axis_of_memWeightedL2Meridian_neg_one`,
  `eq_zero_on_axis_of_memVariationalSpaceVMeridian`, `sesquilinearDot_orthoradialLift`,
  `sesquilinearDot_curl3DC_orthoradialLift`, `meridianSesquilinearForm_self_eq_zero_imp`,
  `exists_memVariationalSpaceVMeridian_smooth_bump`.
* Section 3.3.1 Remark 2 (`main.tex:354--356`) & Appendix A.2 (`main.tex:588--653`):
  `im_cylAsymptoticA0_ofReal`, `im_cylAsymptoticA1_ofReal`, `satisfiesAsymptoticA0BVP_star`,
  `satisfiesAsymptoticA1BVP_star`, `asympOpC0`, `asympOpC1`, `asympBoundaryOpB0`,
  `asympOpC1_profileA0`.
* Section 5 (`\label{section6}`, Table 1 `\label{parameters}`, `main.tex:463--548`):
  `normWeightedL2RadialSq`, `relWeightedL2RadialError`, `table1_skinDepth_bounds`,
  `table1_epsParam_bounds`, `tendsto_cylBesselRatio_atTop`,
  `isBigO_cylGlobalAplus_sub_A0_uniform`, `isBigO_normWeightedL2RadialSq_firstOrder`,
  `isBigO_cylGlobalAplus_sub_secondOrder_uniform`, `isBigO_normWeightedL2RadialSq_secondOrder`,
  `norm_cylImpedanceSol_sub_secondOrder_le`, `isBigO_cylGlobalAplus_sub_impedance_uniform`,
  `normWeightedL2RadialSq_cylAsymptoticA0`, `normWeightedL2RadialSq_cylAsymptoticA0_pos`,
  `tendsto_normWeightedL2RadialSq_cylGlobalAplus`, `isBigO_normWeightedL2RadialSq_impedance`,
  `isBigO_relWeightedL2RadialError_firstOrder`, `isBigO_relWeightedL2RadialError_secondOrder`,
  `isBigO_relWeightedL2RadialError_impedance`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10457

open Asymptotics Electromagnetism Filter MeasureTheory Set
open scoped Topology

/-! ### Meridian Weighted Sobolev Spaces and Variational Formulation -/

section MeridianVariational

/-- Weighted Lebesgue space membership $u \in L^2_\alpha(\Omega^m)$ requiring integrability of
$|u(r, z)|^2 r^\alpha$ on $\Omega^m \subseteq \mathbb{R}^2$. -/
def MemWeightedL2Meridian (α : ℝ) (Ωm : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℂ) : Prop :=
  IntegrableOn (fun p : ℝ × ℝ ↦ ‖u p‖ ^ 2 * p.1 ^ α) Ωm

lemma memWeightedL2Meridian_def (α : ℝ) (Ωm : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℂ) :
    MemWeightedL2Meridian α Ωm u ↔ IntegrableOn (fun p : ℝ × ℝ ↦ ‖u p‖ ^ 2 * p.1 ^ α) Ωm :=
  Iff.rfl

@[simp, grind =]
lemma memWeightedL2Meridian_iff {α : ℝ} {Ωm : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℂ} :
    MemWeightedL2Meridian α Ωm u ↔ IntegrableOn (fun p : ℝ × ℝ ↦ ‖u p‖ ^ 2 * p.1 ^ α) Ωm :=
  Iff.rfl

/-- Squared weighted $L^2_\alpha(\Omega^m)$ norm
$\|u\|_{L^2_\alpha(\Omega^m)}^2 = \int_{\Omega^m} |u(r, z)|^2 r^\alpha\,dr\,dz$. -/
noncomputable def normWeightedL2MeridianSq (α : ℝ) (Ωm : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℂ) : ℝ :=
  ∫ p in Ωm, ‖u p‖ ^ 2 * p.1 ^ α

lemma normWeightedL2MeridianSq_def (α : ℝ) (Ωm : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℂ) :
    normWeightedL2MeridianSq α Ωm u = ∫ p in Ωm, ‖u p‖ ^ 2 * p.1 ^ α := rfl

/-- Non-negativity of `normWeightedL2MeridianSq` on any measurable meridian domain $\Omega^m$ with
$r \ge 0$. -/
theorem normWeightedL2MeridianSq_nonneg (α : ℝ) {Ωm : Set (ℝ × ℝ)} (hΩm : MeasurableSet Ωm)
    (hr : ∀ p ∈ Ωm, 0 ≤ p.1) (u : ℝ × ℝ → ℂ) :
    0 ≤ normWeightedL2MeridianSq α Ωm u :=
  setIntegral_nonneg hΩm fun p hp ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hr p hp) α)

/-- Weighted meridian Sobolev space $H^1_1(\Omega^m)$ requiring $u, \partial_r u, \partial_z u
\in L^2_1(\Omega^m)$. -/
def MemWeightedH1Meridian (Ωm : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℂ) : Prop :=
  MemWeightedL2Meridian 1 Ωm u ∧ MemWeightedL2Meridian 1 Ωm (meridianPartialR u) ∧
    MemWeightedL2Meridian 1 Ωm (meridianPartialZ u)

lemma memWeightedH1Meridian_def (Ωm : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℂ) :
    MemWeightedH1Meridian Ωm u ↔ MemWeightedL2Meridian 1 Ωm u ∧
      MemWeightedL2Meridian 1 Ωm (meridianPartialR u) ∧
      MemWeightedL2Meridian 1 Ωm (meridianPartialZ u) := Iff.rfl

@[simp, grind =]
lemma memWeightedH1Meridian_iff {Ωm : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℂ} :
    MemWeightedH1Meridian Ωm u ↔ MemWeightedL2Meridian 1 Ωm u ∧
      MemWeightedL2Meridian 1 Ωm (meridianPartialR u) ∧
      MemWeightedL2Meridian 1 Ωm (meridianPartialZ u) := Iff.rfl

/-- Meridian variational space
$V^1_{1,\Gamma^m}(\Omega^m) = \{u \in H^1_1(\Omega^m) \mid u \in L^2_{-1}(\Omega^m) \text{ and }
u = 0 \text{ on } \Gamma^m\}$. -/
def MemVariationalSpaceVMeridian (Ωm Γm : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℂ) : Prop :=
  MemWeightedH1Meridian Ωm u ∧ MemWeightedL2Meridian (-1) Ωm u ∧ ∀ p ∈ Γm, u p = 0

lemma memVariationalSpaceVMeridian_def (Ωm Γm : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℂ) :
    MemVariationalSpaceVMeridian Ωm Γm u ↔
      MemWeightedH1Meridian Ωm u ∧ MemWeightedL2Meridian (-1) Ωm u ∧ ∀ p ∈ Γm, u p = 0 := Iff.rfl

@[simp, grind =]
lemma memVariationalSpaceVMeridian_iff {Ωm Γm : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℂ} :
    MemVariationalSpaceVMeridian Ωm Γm u ↔
      MemWeightedH1Meridian Ωm u ∧ MemWeightedL2Meridian (-1) Ωm u ∧ ∀ p ∈ Γm, u p = 0 := Iff.rfl

/-- The zero function belongs to $V^1_{1,\Gamma^m}(\Omega^m)$. -/
theorem memVariationalSpaceVMeridian_zero (Ωm Γm : Set (ℝ × ℝ)) :
    MemVariationalSpaceVMeridian Ωm Γm 0 := by
  have h0_r : meridianPartialR 0 = 0 := by ext ⟨r, z⟩; simp [meridianPartialR_def]
  have h0_z : meridianPartialZ 0 = 0 := by ext ⟨r, z⟩; simp [meridianPartialZ_def]
  simp [memVariationalSpaceVMeridian_iff, memWeightedH1Meridian_iff, h0_r, h0_z]

/-- Meridian axial-curl derivative $\frac{1}{r}\partial_r(r u)(r, z)$ appearing in the meridian
eddy-current sesquilinear form $a(u, v)$. -/
noncomputable def meridianOrthoradialCurlR (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (1 / (p.1 : ℂ)) * meridianPartialR (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * u q) p

lemma meridianOrthoradialCurlR_def (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    meridianOrthoradialCurlR u p =
      (1 / (p.1 : ℂ)) * meridianPartialR (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * u q) p := rfl

/-- Meridian eddy-current sesquilinear form $a(u, v)$ (`Section 3.2.2`, `main.tex:277`):
$$a(u, v) = \nu^2 \int_{\Omega_-^m} \bigl(\partial_z u \overline{\partial_z v} +
\tfrac{1}{r}\partial_r(r u)\overline{\tfrac{1}{r}\partial_r(r v)}\bigr) r\,dr\,dz -
i\omega\sigma\mu_0 \int_{\Omega_-^m} u \overline{v}\,r\,dr\,dz +
\int_{\Omega_0^m} \bigl(\partial_z u \overline{\partial_z v} +
\tfrac{1}{r}\partial_r(r u)\overline{\tfrac{1}{r}\partial_r(r v)}\bigr) r\,dr\,dz.$$ -/
noncomputable def meridianSesquilinearForm (Ω₀m Ωmm : Set (ℝ × ℝ)) (ν ω σ μ₀ : ℝ)
    (u v : ℝ × ℝ → ℂ) : ℂ :=
  ((ν ^ 2 : ℝ) : ℂ) * (∫ p in Ωmm, (meridianPartialZ u p * star (meridianPartialZ v p) +
      meridianOrthoradialCurlR u p * star (meridianOrthoradialCurlR v p)) * (p.1 : ℂ)) -
    Complex.I * ((ω * σ * μ₀ : ℝ) : ℂ) * (∫ p in Ωmm, u p * star (v p) * (p.1 : ℂ)) +
    (∫ p in Ω₀m, (meridianPartialZ u p * star (meridianPartialZ v p) +
      meridianOrthoradialCurlR u p * star (meridianOrthoradialCurlR v p)) * (p.1 : ℂ))

lemma meridianSesquilinearForm_def (Ω₀m Ωmm : Set (ℝ × ℝ)) (ν ω σ μ₀ : ℝ)
    (u v : ℝ × ℝ → ℂ) :
    meridianSesquilinearForm Ω₀m Ωmm ν ω σ μ₀ u v =
      ((ν ^ 2 : ℝ) : ℂ) * (∫ p in Ωmm, (meridianPartialZ u p * star (meridianPartialZ v p) +
          meridianOrthoradialCurlR u p * star (meridianOrthoradialCurlR v p)) * (p.1 : ℂ)) -
        Complex.I * ((ω * σ * μ₀ : ℝ) : ℂ) * (∫ p in Ωmm, u p * star (v p) * (p.1 : ℂ)) +
        (∫ p in Ω₀m, (meridianPartialZ u p * star (meridianPartialZ v p) +
          meridianOrthoradialCurlR u p * star (meridianOrthoradialCurlR v p)) * (p.1 : ℂ)) := rfl

/-- Meridian variational problem (`Section 3.2.2`, `main.tex:270--273`): find
$A \in V^1_{1,\Gamma^m}(\Omega^m) + g$ such that $a(A, v) = 0$ for all
$v \in V^1_{1,\Gamma^m}(\Omega^m)$. -/
def SatisfiesMeridianVariationalProblem (Ωm Ω₀m Ωmm Γm : Set (ℝ × ℝ)) (ν ω σ μ₀ : ℝ)
    (g A : ℝ × ℝ → ℂ) : Prop :=
  MemVariationalSpaceVMeridian Ωm Γm (fun p ↦ A p - g p) ∧
  ∀ v : ℝ × ℝ → ℂ, MemVariationalSpaceVMeridian Ωm Γm v →
    meridianSesquilinearForm Ω₀m Ωmm ν ω σ μ₀ A v = 0

lemma satisfiesMeridianVariationalProblem_def (Ωm Ω₀m Ωmm Γm : Set (ℝ × ℝ)) (ν ω σ μ₀ : ℝ)
    (g A : ℝ × ℝ → ℂ) :
    SatisfiesMeridianVariationalProblem Ωm Ω₀m Ωmm Γm ν ω σ μ₀ g A ↔
      MemVariationalSpaceVMeridian Ωm Γm (fun p ↦ A p - g p) ∧
      ∀ v : ℝ × ℝ → ℂ, MemVariationalSpaceVMeridian Ωm Γm v →
        meridianSesquilinearForm Ω₀m Ωmm ν ω σ μ₀ A v = 0 := Iff.rfl

@[simp, grind =]
lemma satisfiesMeridianVariationalProblem_iff {Ωm Ω₀m Ωmm Γm : Set (ℝ × ℝ)} {ν ω σ μ₀ : ℝ}
    {g A : ℝ × ℝ → ℂ} :
    SatisfiesMeridianVariationalProblem Ωm Ω₀m Ωmm Γm ν ω σ μ₀ g A ↔
      MemVariationalSpaceVMeridian Ωm Γm (fun p ↦ A p - g p) ∧
      ∀ v : ℝ × ℝ → ℂ, MemVariationalSpaceVMeridian Ωm Γm v →
        meridianSesquilinearForm Ω₀m Ωmm ν ω σ μ₀ A v = 0 := Iff.rfl

private lemma meridianSesquilinearForm_self_eq (Ω₀m Ωmm : Set (ℝ × ℝ)) (ν ω σ μ₀ : ℝ)
    (u : ℝ × ℝ → ℂ) :
    meridianSesquilinearForm Ω₀m Ωmm ν ω σ μ₀ u u =
      ((ν ^ 2 * (∫ p in Ωmm, (‖meridianPartialZ u p‖ ^ 2 +
          ‖meridianOrthoradialCurlR u p‖ ^ 2) * p.1) +
        (∫ p in Ω₀m, (‖meridianPartialZ u p‖ ^ 2 +
          ‖meridianOrthoradialCurlR u p‖ ^ 2) * p.1) : ℝ) : ℂ) -
        Complex.I * ((ω * σ * μ₀ * (∫ p in Ωmm, ‖u p‖ ^ 2 * p.1) : ℝ) : ℂ) := by
  have hmul_conj : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [meridianSesquilinearForm_def]
  simp only [hmul_conj, ← Complex.ofReal_add, ← Complex.ofReal_mul, integral_complex_ofReal]
  push_cast; ring

/-- Real part of the diagonal meridian sesquilinear pairing $a(u, u)$. -/
theorem re_meridianSesquilinearForm_self (Ω₀m Ωmm : Set (ℝ × ℝ)) (ν ω σ μ₀ : ℝ)
    (u : ℝ × ℝ → ℂ) :
    (meridianSesquilinearForm Ω₀m Ωmm ν ω σ μ₀ u u).re =
      ν ^ 2 * (∫ p in Ωmm, (‖meridianPartialZ u p‖ ^ 2 +
          ‖meridianOrthoradialCurlR u p‖ ^ 2) * p.1) +
        (∫ p in Ω₀m, (‖meridianPartialZ u p‖ ^ 2 +
          ‖meridianOrthoradialCurlR u p‖ ^ 2) * p.1) := by
  rw [meridianSesquilinearForm_self_eq]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, mul_zero, sub_self]

/-- Imaginary part of the diagonal meridian sesquilinear pairing $a(u, u)$:
$\mathrm{Im}\,a(u, u) = -\omega\sigma\mu_0 \int_{\Omega_-^m} |u|^2 r\,dr\,dz$. -/
theorem im_meridianSesquilinearForm_self (Ω₀m Ωmm : Set (ℝ × ℝ)) (ν ω σ μ₀ : ℝ)
    (u : ℝ × ℝ → ℂ) :
    (meridianSesquilinearForm Ω₀m Ωmm ν ω σ μ₀ u u).im =
      -(ω * σ * μ₀ * ∫ p in Ωmm, ‖u p‖ ^ 2 * p.1) := by
  rw [meridianSesquilinearForm_self_eq]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, one_mul, mul_zero, zero_add, zero_sub]

/-- Non-negativity $\mathrm{Re}\,a(u, u) \ge 0$ on measurable meridian domains with $r \ge 0$. -/
theorem re_meridianSesquilinearForm_self_nonneg {Ω₀m Ωmm : Set (ℝ × ℝ)}
    (hΩ₀ : MeasurableSet Ω₀m) (hΩm : MeasurableSet Ωmm)
    (hr₀ : ∀ p ∈ Ω₀m, 0 ≤ p.1) (hrm : ∀ p ∈ Ωmm, 0 ≤ p.1) (ν ω σ μ₀ : ℝ) (u : ℝ × ℝ → ℂ) :
    0 ≤ (meridianSesquilinearForm Ω₀m Ωmm ν ω σ μ₀ u u).re := by
  rw [re_meridianSesquilinearForm_self]
  have hm : 0 ≤ ∫ p in Ωmm,
      (‖meridianPartialZ u p‖ ^ 2 + ‖meridianOrthoradialCurlR u p‖ ^ 2) * p.1 :=
    setIntegral_nonneg hΩm fun p hp ↦ mul_nonneg (by positivity) (hrm p hp)
  have h₀ : 0 ≤ ∫ p in Ω₀m,
      (‖meridianPartialZ u p‖ ^ 2 + ‖meridianOrthoradialCurlR u p‖ ^ 2) * p.1 :=
    setIntegral_nonneg hΩ₀ fun p hp ↦ mul_nonneg (by positivity) (hr₀ p hp)
  nlinarith [sq_nonneg ν]

/-- Non-positivity $\mathrm{Im}\,a(u, u) \le 0$ when $\omega, \sigma, \mu_0 \ge 0$ on a measurable
conductor domain $\Omega_-^m$ with $r \ge 0$. -/
theorem im_meridianSesquilinearForm_self_nonpos {Ω₀m Ωmm : Set (ℝ × ℝ)}
    (hΩm : MeasurableSet Ωmm) (hrm : ∀ p ∈ Ωmm, 0 ≤ p.1) (ν : ℝ)
    {ω σ μ₀ : ℝ} (hω : 0 ≤ ω) (hσ : 0 ≤ σ) (hμ₀ : 0 ≤ μ₀) (u : ℝ × ℝ → ℂ) :
    (meridianSesquilinearForm Ω₀m Ωmm ν ω σ μ₀ u u).im ≤ 0 := by
  rw [im_meridianSesquilinearForm_self]
  have hm : 0 ≤ ∫ p in Ωmm, ‖u p‖ ^ 2 * p.1 :=
    setIntegral_nonneg hΩm fun p hp ↦ mul_nonneg (sq_nonneg _) (hrm p hp)
  nlinarith [mul_nonneg (mul_nonneg hω hσ) hμ₀]

/-- **Null trace on the rotation axis**: any function $u \in L^2_{-1}(\Omega^m)$ continuous at
$(0, z_0)$ where $\Omega^m$ contains a right-hand meridian rectangle
$(0, \rho) \times (z_0 - \eta, z_0 + \eta)$ must satisfy $u(0, z_0) = 0$. -/
theorem eq_zero_on_axis_of_memWeightedL2Meridian_neg_one {Ωm : Set (ℝ × ℝ)} {z₀ ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η)
    (hsub : Set.Ioo (0 : ℝ) ρ ×ˢ Set.Ioo (z₀ - η) (z₀ + η) ⊆ Ωm)
    {u : ℝ × ℝ → ℂ} (hu_mem : MemWeightedL2Meridian (-1) Ωm u)
    (hu_cont : ContinuousAt u (0, z₀)) :
    u (0, z₀) = 0 := by
  by_contra hne
  set c : ℝ := ‖u (0, z₀)‖ / 2
  have hc_pos : 0 < c := half_pos (norm_pos_iff.mpr hne)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp
    (hu_cont.norm.eventually (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hne))))
  set δ : ℝ := min (min ρ η) ε
  have hδ_pos : 0 < δ := lt_min (lt_min hρ hη) hε_pos
  have hδ_ρ : δ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_η : δ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_ε : δ ≤ ε := min_le_right _ _
  set I_r : Set ℝ := Set.Ioo 0 δ
  set I_z : Set ℝ := Set.Ioo (z₀ - δ) (z₀ + δ)
  have hR_sub : I_r ×ˢ I_z ⊆ Ωm := (Set.prod_mono (Set.Ioo_subset_Ioo_right hδ_ρ)
    (Set.Ioo_subset_Ioo (by linarith) (by linarith))).trans hsub
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ ‖u p‖ ^ 2 * p.1 ^ (-1 : ℝ))
      ((volume.restrict I_r).prod (volume.restrict I_z)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hu_mem.mono_set hR_sub
  have hne_bot : (ae (volume.restrict I_z)).NeBot := ae_neBot.mpr fun h ↦ by
    have hpos : (0 : ENNReal) < volume I_z := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    simp only [Measure.restrict_eq_zero] at h
    exact hpos.ne' h
  obtain ⟨z, hz_int, hz_mem⟩ :=
    (hint_prod.prod_left_ae.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hinv_int : IntegrableOn (fun r : ℝ ↦ c ^ 2 * r⁻¹) I_r := by
    refine hz_int.mono' (ContinuousOn.aestronglyMeasurable
      (continuousOn_const.mul (continuousOn_inv₀.mono fun r hr ↦ hr.1.ne')) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hdist : dist (r, z) (0, z₀) < ε := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hr.1, abs_lt]
      exact ⟨hr.2.trans_le hδ_ε, ⟨by linarith [hz_mem.1, hδ_ε], by linarith [hz_mem.2, hδ_ε]⟩⟩
    have hcu : c < ‖u (r, z)‖ := hε hdist
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg c) (inv_nonneg.mpr hr.1.le)), Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hcu.le) (inv_nonneg.mpr hr.1.le)
  have hinv_Ioo : IntegrableOn (fun r : ℝ ↦ r⁻¹) I_r :=
    IntegrableOn.congr_fun (hinv_int.const_mul (c ^ 2)⁻¹)
      (fun r _ ↦ by field_simp [hc_pos.ne']) measurableSet_Ioo
  have h_ii : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mpr
      (hinv_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm)
  rcases intervalIntegrable_inv_iff.mp h_ii with h0δ | h0not
  · exact hδ_pos.ne h0δ
  · exact h0not Set.left_mem_uIcc

/-- **Null trace on the rotation axis for $V^1_{1,\Gamma^m}(\Omega^m)$**: every function in the
meridian variational space continuous at $(0, z_0)$ vanishes on the rotation axis. -/
theorem eq_zero_on_axis_of_memVariationalSpaceVMeridian {Ωm Γm : Set (ℝ × ℝ)} {z₀ ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (hsub : Set.Ioo (0 : ℝ) ρ ×ˢ Set.Ioo (z₀ - η) (z₀ + η) ⊆ Ωm)
    {u : ℝ × ℝ → ℂ} (hu : MemVariationalSpaceVMeridian Ωm Γm u)
    (hu_cont : ContinuousAt u (0, z₀)) :
    u (0, z₀) = 0 :=
  eq_zero_on_axis_of_memWeightedL2Meridian_neg_one hρ hη hsub hu.2.1 hu_cont

private lemma sesquilinearDot_realToComplexVec (a b : Vec3R) :
    sesquilinearDot (realToComplexVec a) (realToComplexVec b) = ((a ⬝ᵥ b : ℝ) : ℂ) := by
  simp only [sesquilinearDot_def, realToComplexVec_apply, Complex.star_def, Complex.conj_ofReal,
    dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma meridianOrthoradialCurlR_eq_add {u : ℝ × ℝ → ℂ} {r z : ℝ}
    (hu : DifferentiableAt ℝ u (r, z)) (hr : r ≠ 0) :
    meridianOrthoradialCurlR u (r, z) = meridianPartialR u (r, z) + (1 / (r : ℂ)) * u (r, z) := by
  rw [meridianOrthoradialCurlR_def, meridianPartialR_def]
  have hslice : HasDerivAt (fun s : ℝ ↦ u (s, z)) (meridianPartialR u (r, z)) r :=
    (hu.comp r (differentiableAt_id.prodMk (differentiableAt_const z))).hasDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * u (s, z))
      ((1 : ℂ) * u (r, z) + (r : ℂ) * meridianPartialR u (r, z)) r :=
    (Complex.ofRealCLM.hasDerivAt).mul hslice
  rw [hd.deriv]; field_simp [Complex.ofReal_ne_zero.mpr hr]; ring

/-- 3D-to-2D pointwise mass integrand reduction for orthoradial lifts ($r > 0$):
$\mathcal{A}_u \cdot \overline{\mathcal{A}_v} = u(r, z)\,\overline{v(r, z)}$. -/
theorem sesquilinearDot_orthoradialLift (u v : ℝ × ℝ → ℂ) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    sesquilinearDot (orthoradialLift u (cylToVec3 r θ z))
      (orthoradialLift v (cylToVec3 r θ z)) = u (r, z) * star (v (r, z)) := by
  rw [orthoradialLift_cylToVec3 u hr θ z, orthoradialLift_cylToVec3 v hr θ z,
    sesquilinearDot_smul_left, sesquilinearDot_smul_right,
    sesquilinearDot_realToComplexVec, cylBasisTheta_dot_self]
  simp

/-- 3D-to-2D pointwise curl integrand reduction for $C^1$ orthoradial lifts ($r > 0$):
$\mathrm{curl}(\mathcal{A}_u) \cdot \overline{\mathrm{curl}(\mathcal{A}_v)} =
\partial_z u\,\overline{\partial_z v} +
\tfrac{1}{r}\partial_r(r u)\,\overline{\tfrac{1}{r}\partial_r(r v)}$. -/
theorem sesquilinearDot_curl3DC_orthoradialLift {u v : ℝ × ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (θ z : ℝ) (hu : ContDiffAt ℝ 1 u (r, z)) (hv : ContDiffAt ℝ 1 v (r, z)) :
    sesquilinearDot (curl3DC (orthoradialLift u) (cylToVec3 r θ z))
      (curl3DC (orthoradialLift v) (cylToVec3 r θ z)) =
      meridianPartialZ u (r, z) * star (meridianPartialZ v (r, z)) +
        meridianOrthoradialCurlR u (r, z) * star (meridianOrthoradialCurlR v (r, z)) := by
  rw [curl3DC_orthoradialLift hr θ z hu, curl3DC_orthoradialLift hr θ z hv,
    ← meridianOrthoradialCurlR_eq_add (hu.differentiableAt one_ne_zero) hr.ne',
    ← meridianOrthoradialCurlR_eq_add (hv.differentiableAt one_ne_zero) hr.ne',
    sesquilinearDot_add_left, sesquilinearDot_add_right, sesquilinearDot_add_right,
    sesquilinearDot_smul_left, sesquilinearDot_smul_right,
    sesquilinearDot_smul_left, sesquilinearDot_smul_right,
    sesquilinearDot_smul_left, sesquilinearDot_smul_right,
    sesquilinearDot_smul_left, sesquilinearDot_smul_right,
    sesquilinearDot_realToComplexVec, sesquilinearDot_realToComplexVec,
    sesquilinearDot_realToComplexVec, sesquilinearDot_realToComplexVec,
    cylBasisR_dot_self, cylBasisR_dot_cylBasisZVec, cylBasisZVec_dot_cylBasisR,
    cylBasisZVec_dot_self]
  simp

private lemma ae_zero_of_weighted_sum_sq_eq_zero {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hrS : ∀ p ∈ S, 0 < p.1) (f g : ℝ × ℝ → ℂ)
    (hint : IntegrableOn (fun p : ℝ × ℝ ↦ (‖f p‖ ^ 2 + ‖g p‖ ^ 2) * p.1) S)
    (h0 : ∫ p in S, (‖f p‖ ^ 2 + ‖g p‖ ^ 2) * p.1 = 0) :
    f =ᵐ[volume.restrict S] 0 ∧ g =ᵐ[volume.restrict S] 0 := by
  have hae : (fun p : ℝ × ℝ ↦ (‖f p‖ ^ 2 + ‖g p‖ ^ 2) * p.1) =ᵐ[volume.restrict S] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem hS).mono fun p hp ↦ mul_nonneg (by positivity) (hrS p hp).le) hint).mp h0
  constructor <;>
  · filter_upwards [hae, ae_restrict_mem hS] with p hp hpS
    have hsum : ‖f p‖ ^ 2 + ‖g p‖ ^ 2 = 0 := (mul_eq_zero.mp hp).resolve_right (hrS p hpS).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖f p‖, sq_nonneg ‖g p‖]))

/-- Kernel characterization of the meridian sesquilinear form $a(u, u) = 0$ on measurable domains
with $r > 0$ and strictly positive physical parameters $\nu, \omega, \sigma, \mu_0 > 0$: the
field vanishes a.e. in $\Omega_-^m$ and both meridian curl components vanish a.e. in
$\Omega_-^m$ and $\Omega_0^m$. -/
theorem meridianSesquilinearForm_self_eq_zero_imp {Ω₀m Ωmm : Set (ℝ × ℝ)}
    (hΩ₀ : MeasurableSet Ω₀m) (hΩm : MeasurableSet Ωmm)
    (hr₀ : ∀ p ∈ Ω₀m, 0 < p.1) (hrm : ∀ p ∈ Ωmm, 0 < p.1)
    {ν ω σ μ₀ : ℝ} (hν : 0 < ν) (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) {u : ℝ × ℝ → ℂ}
    (hint_u : IntegrableOn (fun p : ℝ × ℝ ↦ ‖u p‖ ^ 2 * p.1) Ωmm)
    (hint_cm : IntegrableOn (fun p : ℝ × ℝ ↦
      (‖meridianPartialZ u p‖ ^ 2 + ‖meridianOrthoradialCurlR u p‖ ^ 2) * p.1) Ωmm)
    (hint_c₀ : IntegrableOn (fun p : ℝ × ℝ ↦
      (‖meridianPartialZ u p‖ ^ 2 + ‖meridianOrthoradialCurlR u p‖ ^ 2) * p.1) Ω₀m)
    (hzero : meridianSesquilinearForm Ω₀m Ωmm ν ω σ μ₀ u u = 0) :
    u =ᵐ[volume.restrict Ωmm] 0 ∧ meridianPartialZ u =ᵐ[volume.restrict Ωmm] 0 ∧
      meridianOrthoradialCurlR u =ᵐ[volume.restrict Ωmm] 0 ∧
      meridianPartialZ u =ᵐ[volume.restrict Ω₀m] 0 ∧
      meridianOrthoradialCurlR u =ᵐ[volume.restrict Ω₀m] 0 := by
  have him : ∫ p in Ωmm, ‖u p‖ ^ 2 * p.1 = 0 := by
    have h := congrArg Complex.im hzero
    rw [im_meridianSesquilinearForm_self, Complex.zero_im, neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  have hcm_nn : 0 ≤ ∫ p in Ωmm,
      (‖meridianPartialZ u p‖ ^ 2 + ‖meridianOrthoradialCurlR u p‖ ^ 2) * p.1 :=
    setIntegral_nonneg hΩm fun p hp ↦ mul_nonneg (by positivity) (hrm p hp).le
  have hc₀_nn : 0 ≤ ∫ p in Ω₀m,
      (‖meridianPartialZ u p‖ ^ 2 + ‖meridianOrthoradialCurlR u p‖ ^ 2) * p.1 :=
    setIntegral_nonneg hΩ₀ fun p hp ↦ mul_nonneg (by positivity) (hr₀ p hp).le
  have hre := congrArg Complex.re hzero
  rw [re_meridianSesquilinearForm_self, Complex.zero_re] at hre
  have hcm : ∫ p in Ωmm,
      (‖meridianPartialZ u p‖ ^ 2 + ‖meridianOrthoradialCurlR u p‖ ^ 2) * p.1 = 0 := by
    nlinarith [sq_pos_of_pos hν]
  have hc₀ : ∫ p in Ω₀m,
      (‖meridianPartialZ u p‖ ^ 2 + ‖meridianOrthoradialCurlR u p‖ ^ 2) * p.1 = 0 := by
    nlinarith [sq_pos_of_pos hν]
  have hu := (ae_zero_of_weighted_sum_sq_eq_zero hΩm hrm u 0
    (by simpa using hint_u) (by simpa using him)).1
  have hcm' := ae_zero_of_weighted_sum_sq_eq_zero hΩm hrm _ _ hint_cm hcm
  have hc₀' := ae_zero_of_weighted_sum_sq_eq_zero hΩ₀ hr₀ _ _ hint_c₀ hc₀
  exact ⟨hu, hcm'.1, hcm'.2, hc₀'.1, hc₀'.2⟩

/-- Non-vacuity of the meridian variational space $V^1_{1,\Gamma^m}(\Omega^m)$ and non-degeneracy
of the sesquilinear form $a(u, u)$: there exists a genuinely $C^\infty$ compactly supported bump
supported in $(1/4, 3/4)^2 \subset (0, 1)^2$ belonging to $V^1_{1,\partial\Omega^m}(\Omega^m)$
with strictly positive $L^2_1$ norm and nonzero diagonal pairing $a(u, u) \ne 0$ for all
$\nu, \omega, \sigma, \mu_0 > 0$. -/
theorem exists_memVariationalSpaceVMeridian_smooth_bump :
    let Ωm : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
    let Ωmm : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) (4 / 5) ×ˢ Set.Ioo (0 : ℝ) 1
    let Ω₀m : Set (ℝ × ℝ) := Set.Ioo (4 / 5 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
    ∃ u : ℝ × ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) u ∧
      (∀ p : ℝ × ℝ, p ∉ Set.Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Ioo (1 / 4 : ℝ) (3 / 4) → u p = 0) ∧
      MemVariationalSpaceVMeridian Ωm (frontier Ωm) u ∧ ¬ (u =ᵐ[volume.restrict Ωm] 0) ∧
      0 < normWeightedL2MeridianSq 1 Ωm u ∧
      ∀ ν ω σ μ₀ : ℝ, 0 < ν → 0 < ω → 0 < σ → 0 < μ₀ →
        meridianSesquilinearForm Ω₀m Ωmm ν ω σ μ₀ u u ≠ 0 := by
  intro Ωm Ωmm Ω₀m
  let φ : ℝ → ℝ := fun t ↦ Real.smoothTransition (4 * t - 1) * Real.smoothTransition (3 - 4 * t)
  let u : ℝ × ℝ → ℂ := fun p ↦ ((φ p.1 * φ p.2 : ℝ) : ℂ)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u :=
    Complex.ofRealCLM.contDiff.comp ((hφ_cd.comp contDiff_fst).mul (hφ_cd.comp contDiff_snd))
  have hφ_zero : ∀ t : ℝ, t ∉ Set.Ioo (1 / 4 : ℝ) (3 / 4) → φ t = 0 := fun t ht ↦ by
    dsimp only [φ]
    by_cases h1 : t ≤ 1 / 4
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · push Not at h1
      have h2 : 3 / 4 ≤ t := by by_contra hlt; exact ht ⟨h1, not_le.mp hlt⟩
      rw [Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * t) (by linarith), mul_zero]
  have hu_supp : ∀ p : ℝ × ℝ,
      p ∉ Set.Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Ioo (1 / 4 : ℝ) (3 / 4) → u p = 0 := fun p hp ↦ by
    dsimp only [u]
    by_cases h1 : p.1 ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)
    · simp [hφ_zero p.2 fun h2 ↦ hp ⟨h1, h2⟩]
    · simp [hφ_zero p.1 h1]
  have hu_half : u (1 / 2, 1 / 2) = 1 := by
    have hφ_half : φ (1 / 2) = 1 := by
      dsimp only [φ]
      rw [show (4 : ℝ) * (1 / 2) - 1 = 1 by norm_num, show (3 : ℝ) - 4 * (1 / 2) = 1 by norm_num,
        Real.smoothTransition.one_of_one_le le_rfl, mul_one]
    change ((φ (1 / 2) * φ (1 / 2) : ℝ) : ℂ) = 1
    rw [hφ_half, mul_one, Complex.ofReal_one]
  have hcont_L2_1 : ∀ {g : ℝ × ℝ → ℂ}, Continuous g → MemWeightedL2Meridian 1 Ωm g :=
    fun {g} hg ↦ by
    rw [memWeightedL2Meridian_iff]
    have hc' : Continuous (fun p : ℝ × ℝ ↦ ‖g p‖ ^ 2 * p.1 ^ (1 : ℝ)) := by
      simp_rw [Real.rpow_one]
      fun_prop
    exact (hc'.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hcont_r : Continuous (meridianPartialR u) := by
    have heq : meridianPartialR u = fun p : ℝ × ℝ ↦ ((deriv φ p.1 * φ p.2 : ℝ) : ℂ) := by
      ext ⟨r, z⟩
      have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r
        ((hφ_cd.differentiable (by simp)).differentiableAt.hasDerivAt.mul_const (φ z))
      rw [meridianPartialR_def]; exact hd.deriv
    rw [heq]
    exact Complex.continuous_ofReal.comp
      (((hφ_cd.continuous_deriv (by simp)).comp continuous_fst).mul
        (hφ_cd.continuous.comp continuous_snd))
  have hcont_z : Continuous (meridianPartialZ u) := by
    have heq : meridianPartialZ u = fun p : ℝ × ℝ ↦ ((φ p.1 * deriv φ p.2 : ℝ) : ℂ) := by
      ext ⟨r, z⟩
      have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z
        (((hφ_cd.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul (φ r))
      rw [meridianPartialZ_def]; exact hd.deriv
    rw [heq]
    exact Complex.continuous_ofReal.comp
      ((hφ_cd.continuous.comp continuous_fst).mul
        ((hφ_cd.continuous_deriv (by simp)).comp continuous_snd))
  have hu_L2_neg1 : MemWeightedL2Meridian (-1) Ωm u := by
    rw [memWeightedL2Meridian_iff]
    set S : Set (ℝ × ℝ) := Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4)
    have hS_int : IntegrableOn (fun p : ℝ × ℝ ↦ ‖u p‖ ^ 2 * p.1 ^ (-1 : ℝ)) (Ωm ∩ S) := by
      have hc : ContinuousOn (fun p : ℝ × ℝ ↦ ‖u p‖ ^ 2 * p.1 ^ (-1 : ℝ)) S :=
        ((hu_cd.continuous.norm.pow 2).continuousOn).mul
          (continuousOn_fst.rpow_const fun p hp ↦ Or.inl (by linarith [hp.1.1]))
      exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set inter_subset_right
    have hdiff_int : IntegrableOn (fun p : ℝ × ℝ ↦ ‖u p‖ ^ 2 * p.1 ^ (-1 : ℝ)) (Ωm \ S) := by
      have hzero : Set.EqOn (fun p : ℝ × ℝ ↦ ‖u p‖ ^ 2 * p.1 ^ (-1 : ℝ)) 0 (Ωm \ S) := fun p hp ↦ by
        simp [hu_supp p fun h ↦ hp.2 ⟨Set.Ioo_subset_Icc_self h.1, Set.Ioo_subset_Icc_self h.2⟩]
      exact integrableOn_zero.congr_fun hzero.symm
        ((isOpen_Ioo.prod isOpen_Ioo).measurableSet.diff
          (isClosed_Icc.prod isClosed_Icc).measurableSet)
    rw [show Ωm = (Ωm ∩ S) ∪ (Ωm \ S) from (Set.inter_union_sdiff Ωm S).symm]
    exact hS_int.union hdiff_int
  have hu_bdy : ∀ p ∈ frontier Ωm, u p = 0 := fun p hp ↦ by
    have hnot : p ∉ Ωm := by rw [IsOpen.frontier_eq (isOpen_Ioo.prod isOpen_Ioo)] at hp; exact hp.2
    exact hu_supp p fun h ↦ hnot ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
      ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩
  have hu_V : MemVariationalSpaceVMeridian Ωm (frontier Ωm) u :=
    ⟨⟨hcont_L2_1 hu_cd.continuous, hcont_L2_1 hcont_r, hcont_L2_1 hcont_z⟩, hu_L2_neg1, hu_bdy⟩
  have hint_pos_on : ∀ {D : Set (ℝ × ℝ)}, IsOpen D → D ⊆ Ωm → ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ D →
      0 < ∫ p in D, ‖u p‖ ^ 2 * p.1 := fun {D} hD_open hD_sub hD_half ↦ by
    have hD_int : IntegrableOn (fun p : ℝ × ℝ ↦ ‖u p‖ ^ 2 * p.1) D := by
      simpa only [Real.rpow_one] using (hcont_L2_1 hu_cd.continuous).mono_set hD_sub
    have hD_nn : 0 ≤ᵐ[volume.restrict D] fun p : ℝ × ℝ ↦ ‖u p‖ ^ 2 * p.1 :=
      (ae_restrict_mem hD_open.measurableSet).mono fun p hp ↦ mul_nonneg (sq_nonneg _)
        (hD_sub hp).1.1.le
    rw [integral_pos_iff_support_of_nonneg_ae hD_nn hD_int,
      Measure.restrict_apply' hD_open.measurableSet, Set.inter_comm]
    refine (hD_open.inter (isOpen_ne_fun ((hu_cd.continuous.norm.pow 2).mul continuous_fst)
      continuous_const)).measure_pos volume ⟨_, ⟨hD_half, ?_⟩⟩
    change ‖u (1 / 2, 1 / 2)‖ ^ 2 * (1 / 2 : ℝ) ≠ 0
    rw [hu_half]; norm_num
  have hnorm_pos : 0 < normWeightedL2MeridianSq 1 Ωm u := by
    rw [normWeightedL2MeridianSq_def]
    simpa only [Real.rpow_one] using
      hint_pos_on (isOpen_Ioo.prod isOpen_Ioo) Subset.rfl (by norm_num [Ωm])
  have hnot_ae_zero : ¬ (u =ᵐ[volume.restrict Ωm] 0) := fun hae ↦ by
    have hzero : normWeightedL2MeridianSq 1 Ωm u = 0 := by
      rw [normWeightedL2MeridianSq_def]
      exact integral_eq_zero_of_ae (hae.mono fun p hp ↦ by simp [hp])
    linarith
  have hform_ne : ∀ ν ω σ μ₀ : ℝ, 0 < ν → 0 < ω → 0 < σ → 0 < μ₀ →
      meridianSesquilinearForm Ω₀m Ωmm ν ω σ μ₀ u u ≠ 0 := fun ν ω σ μ₀ _ hω hσ hμ₀ h0 ↦ by
    have him := congrArg Complex.im h0
    rw [im_meridianSesquilinearForm_self, Complex.zero_im] at him
    have hpos_mm : 0 < ∫ p in Ωmm, ‖u p‖ ^ 2 * p.1 :=
      hint_pos_on (isOpen_Ioo.prod isOpen_Ioo)
        (Set.prod_mono (Set.Ioo_subset_Ioo_right (by norm_num)) Subset.rfl) (by norm_num [Ωmm])
    have hprod_pos : 0 < ω * σ * μ₀ * ∫ p in Ωmm, ‖u p‖ ^ 2 * p.1 := by positivity
    linarith
  exact ⟨u, hu_cd, hu_supp, hu_V, hnot_ae_zero, hnorm_pos, hform_ne⟩

end MeridianVariational

/-! ### Real-Valuedness of Asymptotics and Multiscale Operator Expansion -/

section RealValuedAndMultiscaleOperators

/-- When the Dirichlet amplitude $k \in \mathbb{R}$ is real-valued, the leading-order asymptotic
$A_0^+(r) = k / r$ is purely real (`Section 3.3.1 Remark 2`, `main.tex:354--356`). -/
theorem im_cylAsymptoticA0_ofReal (k r : ℝ) :
    (cylAsymptoticA0 (k : ℂ) r).im = 0 := by
  rw [cylAsymptoticA0_def, ← Complex.ofReal_div, Complex.ofReal_im]

/-- When the Dirichlet amplitude $k \in \mathbb{R}$ is real-valued, the first-order corrector
$A_1^+(r) = \frac{k}{R_1}\frac{r}{2} - \frac{k R_2^2}{2 R_1 r}$ is purely real
(`Section 3.3.1 Remark 2`, `main.tex:354--356`). -/
theorem im_cylAsymptoticA1_ofReal (R₁ R₂ k r : ℝ) :
    (cylAsymptoticA1 R₁ R₂ (k : ℂ) r).im = 0 := by
  have hcast : cylAsymptoticA1 R₁ R₂ (k : ℂ) r =
      (((r / 2) * (k / R₁) + (-(k * R₂ ^ 2 / (2 * R₁))) / r : ℝ) : ℂ) := by
    rw [cylAsymptoticA1_def, cylAsymptoticCoeffA1_def, cylAsymptoticCoeffB1_def]
    push_cast; ring
  rw [hcast, Complex.ofReal_im]

private lemma deriv_star (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun t ↦ star (f t)) x = star (deriv f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv
  · have hsf : ¬ DifferentiableAt ℝ (fun t ↦ star (f t)) x := fun h ↦ by
      have h2 := Complex.conjCLE.differentiableAt.comp x h
      have heq : ((Complex.conjCLE : ℂ → ℂ) ∘ fun t ↦ star (f t)) = f := by
        ext t; exact star_star (f t)
      rw [heq] at h2; exact hf h2
    rw [deriv_zero_of_not_differentiableAt hsf, deriv_zero_of_not_differentiableAt hf, star_zero]

private lemma meridianPartialR_star (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    meridianPartialR (fun q ↦ star (A q)) p = star (meridianPartialR A p) :=
  deriv_star (fun r ↦ A (r, p.2)) p.1

private lemma meridianPartialZ_star (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    meridianPartialZ (fun q ↦ star (A q)) p = star (meridianPartialZ A p) :=
  deriv_star (fun z ↦ A (p.1, z)) p.2

private lemma meridianOpD_star (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    meridianOpD (fun q ↦ star (A q)) p = star (meridianOpD A p) := by
  rw [meridianOpD_def, meridianOpD_def, meridianPartialR_star]
  have hr2 : deriv (fun r ↦ deriv (fun ρ ↦ star (A (ρ, p.2))) r) p.1 =
      star (deriv (fun r ↦ deriv (fun ρ ↦ A (ρ, p.2)) r) p.1) := by simp only [deriv_star]
  have hz2 : deriv (fun z ↦ deriv (fun ζ ↦ star (A (p.1, ζ))) z) p.2 =
      star (deriv (fun z ↦ deriv (fun ζ ↦ A (p.1, ζ)) z) p.2) := by simp only [deriv_star]
  rw [hr2, hz2]
  simp only [star_sub, star_add, star_mul', star_div₀, star_one, star_pow, Complex.star_def,
    Complex.conj_ofReal, mul_comm]

private lemma meridianOpB_star (nr nz : ℝ × ℝ → ℝ) (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    meridianOpB nr nz (fun q ↦ star (A q)) p = star (meridianOpB nr nz A p) := by
  rw [meridianOpB_def, meridianOpB_def, meridianPartialR_star, meridianPartialZ_star]
  simp only [star_add, star_mul', star_div₀, star_one, Complex.star_def, Complex.conj_ofReal,
    mul_comm]

/-- Conjugation invariance of the leading-order exterior asymptotic BVP for $A_0^+$: when the
boundary data $g_\theta$ is real-valued on $\Gamma^m$, the complex conjugate $\overline{A_0^+}$
satisfies the same BVP as $A_0^+$. -/
theorem satisfiesAsymptoticA0BVP_star {Ω₀m Sm Γm : Set (ℝ × ℝ)} {nr nz : ℝ × ℝ → ℝ}
    {gθ A0 : ℝ × ℝ → ℂ} (hg : ∀ p ∈ Γm, star (gθ p) = gθ p)
    (hA0 : SatisfiesAsymptoticA0BVP Ω₀m Sm Γm nr nz gθ A0) :
    SatisfiesAsymptoticA0BVP Ω₀m Sm Γm nr nz gθ (fun p ↦ star (A0 p)) := by
  rcases hA0 with ⟨hD, hB, hG⟩
  exact ⟨fun p hp ↦ by rw [meridianOpD_star, hD p hp, star_zero],
    fun p hp ↦ by rw [meridianOpB_star, hB p hp, star_zero],
    fun p hp ↦ by dsimp only; rw [hG p hp, hg p hp]⟩

/-- Conjugation invariance of the first-order exterior asymptotic corrector BVP for $A_1^+$: when
$A_0^+$ is real-valued on $\Sigma^m$, the complex conjugate $\overline{A_1^+}$ satisfies the same
BVP as $A_1^+$. -/
theorem satisfiesAsymptoticA1BVP_star {Ω₀m Sm Γm : Set (ℝ × ℝ)} {nr nz : ℝ × ℝ → ℝ}
    {A0 A1 : ℝ × ℝ → ℂ} (hA0 : ∀ p ∈ Sm, star (A0 p) = A0 p)
    (hA1 : SatisfiesAsymptoticA1BVP Ω₀m Sm Γm nr nz A0 A1) :
    SatisfiesAsymptoticA1BVP Ω₀m Sm Γm nr nz A0 (fun p ↦ star (A1 p)) := by
  rcases hA1 with ⟨hD, hB, hG⟩
  exact ⟨fun p hp ↦ by rw [meridianOpD_star, hD p hp, star_zero],
    fun p hp ↦ by rw [meridianOpB_star, hB p hp, star_neg, hA0 p hp],
    fun p hp ↦ by dsimp only; rw [hG p hp, star_zero]⟩

/-- Leading-order stretched-variable operator $C_0 u(Y_3) = \partial_{Y_3}^2 u(Y_3)$
(`Appendix A.2`, `main.tex:603`). -/
noncomputable def asympOpC0 (u : ℝ → ℂ) (Y₃ : ℝ) : ℂ := deriv (deriv u) Y₃

lemma asympOpC0_def (u : ℝ → ℂ) (Y₃ : ℝ) : asympOpC0 u Y₃ = deriv (deriv u) Y₃ := rfl

/-- First-order stretched-variable curvature-geometry operator
$C_1(\kappa_{\mathrm{tot}}) u(Y_3) = -\kappa_{\mathrm{tot}} \partial_{Y_3} u(Y_3)$, where
$\kappa_{\mathrm{tot}}(\xi) = k(\xi) + z'(\xi)/r(\xi)$ (`Appendix A.2`, `main.tex:604`). -/
noncomputable def asympOpC1 (curvTerm : ℝ) (u : ℝ → ℂ) (Y₃ : ℝ) : ℂ :=
  -(curvTerm : ℂ) * deriv u Y₃

lemma asympOpC1_def (curvTerm : ℝ) (u : ℝ → ℂ) (Y₃ : ℝ) :
    asympOpC1 curvTerm u Y₃ = -(curvTerm : ℂ) * deriv u Y₃ := rfl

/-- Rescaled interface boundary operator
$\mathrm{B}_0(\kappa_r) u(0) = \partial_{Y_3} u(0) - \kappa_r u(0)$ (`Appendix A.2`,
`main.tex:607, 614`). -/
noncomputable def asympBoundaryOpB0 (zPrimeDivR : ℝ) (u : ℝ → ℂ) (Y₃ : ℝ) : ℂ :=
  deriv u Y₃ - (zPrimeDivR : ℂ) * u Y₃

lemma asympBoundaryOpB0_def (zPrimeDivR : ℝ) (u : ℝ → ℂ) (Y₃ : ℝ) :
    asympBoundaryOpB0 zPrimeDivR u Y₃ = deriv u Y₃ - (zPrimeDivR : ℂ) * u Y₃ := rfl

/-- Action of $C_1$ on the order-0 profile $\mathfrak{A}_0(Y_3) = a_0 e^{-Y_3 / \hat{\alpha}}$:
$$C_1(\kappa_{\mathrm{tot}})(\mathfrak{A}_0)(Y_3) =
\frac{1}{\hat{\alpha}}\kappa_{\mathrm{tot}} a_0 e^{-Y_3 / \hat{\alpha}},$$
whose negation gives the right-hand side of the order-1 boundary-layer ODE in
`profileA1_ode_iff` (`Appendix A.2--A.3`, `main.tex:648, 686`). -/
theorem asympOpC1_profileA0 (curvTerm : ℝ) (a0 : ℂ) (Y₃ : ℝ) :
    asympOpC1 curvTerm (profileA0 a0) Y₃ =
      (1 / alphaHat) * (curvTerm : ℂ) * a0 * Complex.exp (-(Y₃ : ℂ) / alphaHat) := by
  have heq : profileA0 a0 = fun t : ℝ ↦ a0 * Complex.exp (-(1 / alphaHat) * (t : ℂ)) := by
    ext t; rw [profileA0_def]; congr 1; ring_nf
  have hd : HasDerivAt (fun t : ℝ ↦ a0 * Complex.exp (-(1 / alphaHat) * (t : ℂ)))
      (a0 * (Complex.exp (-(1 / alphaHat) * (Y₃ : ℂ)) * (-(1 / alphaHat) * 1))) Y₃ :=
    ((Complex.ofRealCLM.hasDerivAt.const_mul (-(1 / alphaHat))).cexp).const_mul a0
  rw [asympOpC1_def, heq, hd.deriv, show -(1 / alphaHat) * (Y₃ : ℂ) = -(Y₃ : ℂ) / alphaHat by ring]
  ring

end RealValuedAndMultiscaleOperators

/-! ### Weighted $L^2_1([R_1, R_2])$ Error, Table 1 Parameters, and Asymptotic Convergence Rates -/

section WeightedL2ErrorAndConvergence

/-- Squared weighted radial norm $\|u\|_{L^2_1([R_1, R_2])}^2 = \int_{R_1}^{R_2} |u(r)|^2 r\,dr$
(`Section 5`, `main.tex:518`). -/
noncomputable def normWeightedL2RadialSq (R₁ R₂ : ℝ) (u : ℝ → ℂ) : ℝ :=
  ∫ r in Set.Ioc R₁ R₂, ‖u r‖ ^ 2 * r

lemma normWeightedL2RadialSq_def (R₁ R₂ : ℝ) (u : ℝ → ℂ) :
    normWeightedL2RadialSq R₁ R₂ u = ∫ r in Set.Ioc R₁ R₂, ‖u r‖ ^ 2 * r := rfl

/-- Relative weighted $L^2_1([R_1, R_2])$ error
$\|u_{\mathrm{ref}} - u_{\mathrm{num}}\|_{L^2_1([R_1, R_2])} /
\|u_{\mathrm{ref}}\|_{L^2_1([R_1, R_2])}$ (`Section 5`, `main.tex:516`). -/
noncomputable def relWeightedL2RadialError (R₁ R₂ : ℝ) (uRef uNum : ℝ → ℂ) : ℝ :=
  Real.sqrt (normWeightedL2RadialSq R₁ R₂ (fun r ↦ uRef r - uNum r)) /
    Real.sqrt (normWeightedL2RadialSq R₁ R₂ uRef)

lemma relWeightedL2RadialError_def (R₁ R₂ : ℝ) (uRef uNum : ℝ → ℂ) :
    relWeightedL2RadialError R₁ R₂ uRef uNum =
      Real.sqrt (normWeightedL2RadialSq R₁ R₂ (fun r ↦ uRef r - uNum r)) /
        Real.sqrt (normWeightedL2RadialSq R₁ R₂ uRef) := rfl

/-- Non-negativity of `normWeightedL2RadialSq` for $0 \le R_1$. -/
theorem normWeightedL2RadialSq_nonneg {R₁ : ℝ} (hR₁ : 0 ≤ R₁) (R₂ : ℝ) (u : ℝ → ℂ) :
    0 ≤ normWeightedL2RadialSq R₁ R₂ u :=
  setIntegral_nonneg measurableSet_Ioc fun _ hr ↦ mul_nonneg (sq_nonneg _) (hR₁.trans hr.1.le)

/-- Uniform-bound comparison for `normWeightedL2RadialSq`: if $0 < R_1 < R_2$ and
$\|u(r)\| \le M$ for all $r \in [R_1, R_2]$, then
$\|u\|_{L^2_1([R_1, R_2])}^2 \le \frac{R_2^2 - R_1^2}{2} M^2$. -/
theorem normWeightedL2RadialSq_le_of_bound {R₁ R₂ M : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {u : ℝ → ℂ} (hu_int : IntegrableOn (fun r ↦ ‖u r‖ ^ 2 * r) (Set.Ioc R₁ R₂))
    (hu_bound : ∀ r ∈ Set.Icc R₁ R₂, ‖u r‖ ≤ M) :
    normWeightedL2RadialSq R₁ R₂ u ≤ ((R₂ ^ 2 - R₁ ^ 2) / 2) * M ^ 2 := by
  rw [normWeightedL2RadialSq_def]
  have hle : (∫ r in Set.Ioc R₁ R₂, ‖u r‖ ^ 2 * r) ≤ ∫ r in Set.Ioc R₁ R₂, M ^ 2 * r :=
    setIntegral_mono_on hu_int ((by fun_prop : Continuous fun r : ℝ ↦ M ^ 2 * r).integrableOn_Ioc)
      measurableSet_Ioc fun r hr ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hu_bound r (Set.Ioc_subset_Icc_self hr)) 2)
        (hR₁.trans hr.1).le
  have heval : (∫ r in Set.Ioc R₁ R₂, M ^ 2 * r) = ((R₂ ^ 2 - R₁ ^ 2) / 2) * M ^ 2 := by
    rw [← intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_const_mul, integral_id]
    ring
  linarith

/-! #### Benchmark Physical Parameters (`Section 5 Table 1`) -/

/-- Benchmark relative magnetic permeability $\mu_r = 4000$ (`Table 1`, `main.tex:471`). -/
def table1MuR : ℝ := 4000
/-- Benchmark electrical conductivity $\sigma = 2 \times 10^6\;\mathrm{S/m}$
(`Table 1`, `main.tex:472`). -/
def table1Sigma : ℝ := 2e6
/-- Benchmark frequency $f = 10\;\mathrm{Hz}$ (`Table 1`, `main.tex:473`). -/
def table1Freq : ℝ := 10
/-- Benchmark angular frequency $\omega = 2\pi f = 20\pi\;\mathrm{rad/s}$ (`Table 1`). -/
noncomputable def table1Omega : ℝ := 2 * Real.pi * table1Freq
/-- Benchmark inner conductor radius $R_1 = 0.03\;\mathrm{m}$ (`Table 1`, `main.tex:474`). -/
noncomputable def table1R1 : ℝ := 3 / 100
/-- Benchmark outer dielectric radius $R_2 = 0.04\;\mathrm{m}$ (`Table 1`, `main.tex:475`). -/
noncomputable def table1R2 : ℝ := 4 / 100
/-- Benchmark Dirichlet constant $k = 1$ (`Table 1`, `main.tex:478`). -/
def table1K : ℂ := 1

/-- Certified enclosure $1.779 \times 10^{-3} < \delta < 1.780 \times 10^{-3}\;\mathrm{m}$ for the
Table 1 skin depth (`Table 1`, `main.tex:476`). -/
theorem table1_skinDepth_bounds :
    (1.779e-3 : ℝ) < skinDepth table1Omega table1Sigma table1MuR vacuumMu0 ∧
      skinDepth table1Omega table1Sigma table1MuR vacuumMu0 < (1.780e-3 : ℝ) := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  rw [skinDepth_def, table1Omega, table1Freq, table1Sigma, table1MuR, vacuumMu0_def]
  have harg : 2 / (2 * Real.pi * 10 * 2e6 * 4000 * (4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ))) =
      1 / (32000 * Real.pi ^ 2) := by
    norm_num [zpow_neg]; field_simp [Real.pi_ne_zero]; ring
  have hpos : (0 : ℝ) < 32000 * Real.pi ^ 2 := by positivity
  rw [harg]
  refine ⟨(Real.lt_sqrt (by norm_num)).mpr ?_, (Real.sqrt_lt' (by norm_num)).mpr ?_⟩
  · rw [lt_div_iff₀ hpos]; nlinarith [show Real.pi ^ 2 < 3.1416 ^ 2 by nlinarith [Real.pi_pos]]
  · rw [div_lt_iff₀ hpos]; nlinarith [show 3.1415 ^ 2 < Real.pi ^ 2 by nlinarith]

/-- Certified enclosure $0.140 < \varepsilon < 0.141$ for the Table 1 asymptotic parameter
$\varepsilon = (\mu_r \delta)^{-1}$ (`Table 1`, `main.tex:477`: printed as `1.41E-01`). -/
theorem table1_epsParam_bounds :
    (0.140 : ℝ) < epsParam table1Omega table1Sigma table1MuR vacuumMu0 ∧
      epsParam table1Omega table1Sigma table1MuR vacuumMu0 < (0.141 : ℝ) := by
  obtain ⟨hδ_gt, hδ_lt⟩ := table1_skinDepth_bounds
  have hδ_pos : 0 < skinDepth table1Omega table1Sigma table1MuR vacuumMu0 := by linarith
  have hμr : table1MuR = 4000 := rfl
  rw [epsParam_def]
  exact ⟨(lt_div_iff₀ (by positivity)).mpr (by nlinarith),
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩

/-! #### Asymptotic Convergence Rates as $\mu_r \to +\infty$ ($\varepsilon \to 0$) -/

/-- Modified Bessel ratio $\rho(\mu_r) = \mathcal{I}_0(\gamma R_1) / \mathcal{I}_1(\gamma R_1)$
at the conductor-dielectric interface $r = R_1$. -/
noncomputable def cylBesselRatio (ω σ μ_r μ₀ R₁ : ℝ) : ℂ :=
  Complex.besselI 0 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) /
    Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))

lemma cylBesselRatio_def (ω σ μ_r μ₀ R₁ : ℝ) :
    cylBesselRatio ω σ μ_r μ₀ R₁ =
      Complex.besselI 0 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) /
        Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) := rfl

/-- Non-magnetic ray direction $w_0 = \sqrt{\omega \sigma \mu_0}\,R_1 e^{i\pi/4}$ satisfying
$\gamma(\mu_r) R_1 = \sqrt{\mu_r}\,w_0$. -/
noncomputable def baseRayParam (ω σ μ₀ R₁ : ℝ) : ℂ :=
  ((Real.sqrt (ω * σ * μ₀) * R₁ : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))

lemma baseRayParam_def (ω σ μ₀ R₁ : ℝ) :
    baseRayParam ω σ μ₀ R₁ =
      ((Real.sqrt (ω * σ * μ₀) * R₁ : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)) := rfl

private lemma re_baseRayParam_pos {ω σ μ₀ R₁ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) :
    0 < (baseRayParam ω σ μ₀ R₁).re := by
  simp only [baseRayParam_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    exp_I_mul_pi_div_four, zero_mul, sub_zero]
  have h1 : 0 < ((1 + Complex.I) / Real.sqrt 2).re := by rw [Complex.div_ofReal_re]; simp
  positivity

private lemma gammaWave_mul_eq_sqrt_mul_baseRayParam {ω σ μ_r μ₀ R₁ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) :
    gammaWave ω σ μ_r μ₀ * (R₁ : ℂ) = (Real.sqrt μ_r : ℂ) * baseRayParam ω σ μ₀ R₁ := by
  rw [gammaWave_def, baseRayParam_def, show ω * σ * μ_r * μ₀ = (ω * σ * μ₀) * μ_r by ring,
    Real.sqrt_mul (by positivity)]
  push_cast; ring

/-- **Second-order Hankel ray limit for $\rho(\mu_r)$**: for fixed
$\omega, \sigma, \mu_0, R_1 > 0$,
$$\sqrt{\mu_r}\left(\frac{\mathcal{I}_0(\gamma(\mu_r) R_1)}{\mathcal{I}_1(\gamma(\mu_r) R_1)}
  - 1\right)
\longrightarrow \frac{1}{2 \sqrt{\omega \sigma \mu_0}\,R_1 e^{i\pi/4}}
\qquad (\mu_r \to +\infty).$$ -/
theorem tendsto_sqrt_mul_cylBesselRatio_sub_one_atTop {ω σ μ₀ R₁ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) :
    Tendsto (fun μ_r : ℝ ↦ (Real.sqrt μ_r : ℂ) * (cylBesselRatio ω σ μ_r μ₀ R₁ - 1))
      atTop (𝓝 (1 / (2 * baseRayParam ω σ μ₀ R₁))) := by
  refine ((Complex.tendsto_mul_besselI_zero_div_besselI_one_sub_one
    (re_baseRayParam_pos hω hσ hμ₀ hR₁)).comp Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with μ_r _
  dsimp only [Function.comp_apply]
  rw [cylBesselRatio_def, gammaWave_mul_eq_sqrt_mul_baseRayParam hω hσ hμ₀]

/-- **First-order Hankel ray limit**: $\rho(\mu_r) = \mathcal{I}_0(\gamma R_1) /
\mathcal{I}_1(\gamma R_1) \to 1$ as $\mu_r \to +\infty$. -/
theorem tendsto_cylBesselRatio_atTop {ω σ μ₀ R₁ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) :
    Tendsto (fun μ_r : ℝ ↦ cylBesselRatio ω σ μ_r μ₀ R₁) atTop (𝓝 1) := by
  have hinv : Tendsto (fun μ_r : ℝ ↦ ((Real.sqrt μ_r : ℂ))⁻¹) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr fun μ_r ↦ by
        simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hprod := hinv.mul (tendsto_sqrt_mul_cylBesselRatio_sub_one_atTop hω hσ hμ₀ hR₁)
  rw [zero_mul] at hprod
  have hsub : Tendsto (fun μ_r : ℝ ↦ cylBesselRatio ω σ μ_r μ₀ R₁ - 1) atTop (𝓝 0) := by
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ_r hμr
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hμr).ne']
  simpa using hsub.add (tendsto_const_nhds (x := (1 : ℂ)))

/-- **Rate bound $\rho(\mu_r) - 1 = O(\varepsilon(\mu_r))$** as $\mu_r \to +\infty$. -/
theorem isBigO_cylBesselRatio_sub_one_epsParam {ω σ μ₀ R₁ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) :
    (fun μ_r : ℝ ↦ cylBesselRatio ω σ μ_r μ₀ R₁ - 1) =O[atTop]
      (fun μ_r : ℝ ↦ epsParam ω σ μ_r μ₀) := by
  let L : ℂ := 1 / (2 * baseRayParam ω σ μ₀ R₁)
  have hlim := (tendsto_sqrt_mul_cylBesselRatio_sub_one_atTop hω hσ hμ₀ hR₁).norm
  have hδ₀ : 0 < deltaZero ω σ μ₀ := deltaZero_pos hω hσ hμ₀
  refine IsBigO.of_bound (deltaZero ω σ μ₀ * (‖L‖ + 1)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlim.eventually (Iio_mem_nhds (lt_add_one ‖L‖))] with μ_r hμr hlt
  have hsqrt_pos : 0 < Real.sqrt μ_r := Real.sqrt_pos.mpr hμr
  have hlt' : Real.sqrt μ_r * ‖cylBesselRatio ω σ μ_r μ₀ R₁ - 1‖ < ‖L‖ + 1 := by
    simpa [L, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le] using hlt
  have hε : epsParam ω σ μ_r μ₀ = (Real.sqrt μ_r * deltaZero ω σ μ₀)⁻¹ := by
    rw [epsParam_eq_nuParam_div_deltaZero hω hσ hμr hμ₀, nuParam_def]; ring
  rw [Real.norm_of_nonneg (epsParam_pos hω hσ hμr hμ₀).le, hε, ← div_eq_mul_inv,
    le_div_iff₀ (mul_pos hsqrt_pos hδ₀)]
  nlinarith

private noncomputable def cylBesselDenom (ω σ μ_r μ₀ R₁ R₂ : ℝ) : ℂ :=
  2 * (R₁ : ℂ) +
    ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * ((R₂ ^ 2 - R₁ ^ 2 : ℝ) : ℂ) *
      cylBesselRatio ω σ μ_r μ₀ R₁

private lemma tendsto_cylBesselDenom_atTop {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) :
    Tendsto (fun μ_r : ℝ ↦ cylBesselDenom ω σ μ_r μ₀ R₁ R₂) atTop (𝓝 (2 * (R₁ : ℂ))) := by
  have hε : Tendsto (fun μ_r : ℝ ↦ (epsParam ω σ μ_r μ₀ : ℂ)) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp (tendsto_epsParam_atTop_nhds_zero hω hσ hμ₀)
  have hprod := ((hε.div_const alphaHat).mul_const (((R₂ ^ 2 - R₁ ^ 2 : ℝ) : ℂ))).mul
    (tendsto_cylBesselRatio_atTop hω hσ hμ₀ hR₁)
  rw [zero_div, zero_mul, zero_mul] at hprod
  simpa [cylBesselDenom] using (tendsto_const_nhds (x := 2 * (R₁ : ℂ))).add hprod

private lemma cylGlobalCoeffA_sub_firstOrder_eq {ω σ μ_r μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (k : ℂ) :
    cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k -
        ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * cylAsymptoticCoeffA1 R₁ k =
      ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) *
        (2 * k * (R₁ : ℂ) * (cylBesselRatio ω σ μ_r μ₀ R₁ - 1) -
          k * ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * ((R₂ ^ 2 - R₁ ^ 2 : ℝ) : ℂ) *
            cylBesselRatio ω σ μ_r μ₀ R₁) /
        ((R₁ : ℂ) * cylBesselDenom ω σ μ_r μ₀ R₁ R₂) := by
  have hR₁C : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁.ne'
  have hD : cylBesselDenom ω σ μ_r μ₀ R₁ R₂ ≠ 0 :=
    besselRatio_denom_ne_zero hω hσ hμr hμ₀ hR₁ hR
  rw [cylGlobalCoeffA_eq_besselRatio hω hσ hμr hμ₀ hR₁ R₂ k, cylAsymptoticCoeffA1_def]
  change (2 * k * ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * cylBesselRatio ω σ μ_r μ₀ R₁) /
      cylBesselDenom ω σ μ_r μ₀ R₁ R₂ -
    ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * (k / (R₁ : ℂ)) = _
  rw [eq_div_iff (mul_ne_zero hR₁C hD), sub_mul]
  have h1 : (2 * k * ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * cylBesselRatio ω σ μ_r μ₀ R₁) /
      cylBesselDenom ω σ μ_r μ₀ R₁ R₂ * ((R₁ : ℂ) * cylBesselDenom ω σ μ_r μ₀ R₁ R₂) =
      2 * k * ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * cylBesselRatio ω σ μ_r μ₀ R₁ * (R₁ : ℂ) := by
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hD]
  have h2 : ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * (k / (R₁ : ℂ)) *
      ((R₁ : ℂ) * cylBesselDenom ω σ μ_r μ₀ R₁ R₂) =
      ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * k * cylBesselDenom ω σ μ_r μ₀ R₁ R₂ := by
    rw [mul_assoc ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat), ← mul_assoc (k / (R₁ : ℂ)),
      div_mul_cancel₀ _ hR₁C, ← mul_assoc]
  rw [h1, h2, cylBesselDenom]; ring

/-- **Second-order coefficient convergence**:
$$a(\mu_r) - \frac{\varepsilon(\mu_r)}{\hat{\alpha}} a_1 = O\bigl(\varepsilon(\mu_r)^2\bigr)
\qquad (\mu_r \to +\infty).$$ -/
theorem isBigO_cylGlobalCoeffA_sub_firstOrder_epsParamSq {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (k : ℂ) :
    (fun μ_r : ℝ ↦ cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k -
        ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * cylAsymptoticCoeffA1 R₁ k) =O[atTop]
      (fun μ_r : ℝ ↦ epsParam ω σ μ_r μ₀ ^ 2) := by
  obtain ⟨Cρ, hCρ⟩ := (isBigO_cylBesselRatio_sub_one_epsParam hω hσ hμ₀ hR₁).bound
  have hρ_lim := tendsto_cylBesselRatio_atTop hω hσ hμ₀ hR₁
  have hD_lim := (tendsto_cylBesselDenom_atTop (R₂ := R₂) hω hσ hμ₀ hR₁).norm
  rw [show ‖2 * (R₁ : ℂ)‖ = 2 * R₁ by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hR₁.le]] at hD_lim
  let invA : ℝ := ‖1 / alphaHat‖
  let numC : ℝ := invA * (2 * ‖k‖ * R₁ * Cρ + ‖k‖ * invA * (R₂ ^ 2 - R₁ ^ 2) * 2)
  refine IsBigO.of_bound (numC / R₁ ^ 2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hCρ,
    hρ_lim.eventually (Metric.ball_mem_nhds 1 zero_lt_one),
    hD_lim.eventually (Ioi_mem_nhds (by linarith : R₁ < 2 * R₁))] with
    μ_r hμr hρ_b hρ_ball hD_gt
  have hε_pos : 0 < epsParam ω σ μ_r μ₀ := epsParam_pos hω hσ hμr hμ₀
  have hε_norm : ‖(epsParam ω σ μ_r μ₀ : ℂ) / alphaHat‖ = invA * epsParam ω σ μ_r μ₀ := by
    rw [div_eq_mul_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le,
      ← one_div, mul_comm]
  have hρ_norm : ‖cylBesselRatio ω σ μ_r μ₀ R₁‖ ≤ 2 := by
    have hd : ‖cylBesselRatio ω σ μ_r μ₀ R₁ - 1‖ < 1 := by simpa [dist_eq_norm] using hρ_ball
    linarith [norm_sub_norm_le (cylBesselRatio ω σ μ_r μ₀ R₁) 1, norm_one (α := ℂ)]
  have hρ_sub_norm : ‖cylBesselRatio ω σ μ_r μ₀ R₁ - 1‖ ≤ Cρ * epsParam ω σ μ_r μ₀ := by
    simpa [Real.norm_of_nonneg hε_pos.le] using hρ_b
  have hD_pos : 0 < ‖cylBesselDenom ω σ μ_r μ₀ R₁ R₂‖ := hR₁.trans hD_gt
  rw [cylGlobalCoeffA_sub_firstOrder_eq hω hσ hμr hμ₀ hR₁ hR k, norm_div, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hR₁.le, hε_norm,
    Real.norm_of_nonneg (sq_nonneg (epsParam ω σ μ_r μ₀))]
  have hRdiff_nn : 0 ≤ R₂ ^ 2 - R₁ ^ 2 := by nlinarith
  have hterm1 : ‖2 * k * (R₁ : ℂ) * (cylBesselRatio ω σ μ_r μ₀ R₁ - 1)‖ ≤
      (2 * ‖k‖ * R₁ * Cρ) * epsParam ω σ μ_r μ₀ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hR₁.le]
    nlinarith [mul_le_mul_of_nonneg_left hρ_sub_norm (by positivity : 0 ≤ 2 * ‖k‖ * R₁)]
  have hterm2 : ‖k * ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * ((R₂ ^ 2 - R₁ ^ 2 : ℝ) : ℂ) *
      cylBesselRatio ω σ μ_r μ₀ R₁‖ ≤
      (‖k‖ * invA * (R₂ ^ 2 - R₁ ^ 2) * 2) * epsParam ω σ μ_r μ₀ := by
    rw [norm_mul, norm_mul, norm_mul, hε_norm, Complex.norm_real, Real.norm_of_nonneg hRdiff_nn]
    nlinarith [mul_le_mul_of_nonneg_left hρ_norm
      (by positivity : 0 ≤ ‖k‖ * (invA * epsParam ω σ μ_r μ₀) * (R₂ ^ 2 - R₁ ^ 2))]
  have hnum_le : ‖2 * k * (R₁ : ℂ) * (cylBesselRatio ω σ μ_r μ₀ R₁ - 1) -
      k * ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * ((R₂ ^ 2 - R₁ ^ 2 : ℝ) : ℂ) *
        cylBesselRatio ω σ μ_r μ₀ R₁‖ ≤
      (2 * ‖k‖ * R₁ * Cρ + ‖k‖ * invA * (R₂ ^ 2 - R₁ ^ 2) * 2) * epsParam ω σ μ_r μ₀ :=
    (norm_sub_le _ _).trans (by linarith)
  have hden_ge : R₁ ^ 2 ≤ R₁ * ‖cylBesselDenom ω σ μ_r μ₀ R₁ R₂‖ := by nlinarith [hD_gt.le]
  have ha_nn : 0 ≤ invA * epsParam ω σ μ_r μ₀ := mul_nonneg (norm_nonneg _) hε_pos.le
  have hCρ_nn : 0 ≤ Cρ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hρ_sub_norm) hε_pos
  have hb_nn : 0 ≤ invA * epsParam ω σ μ_r μ₀ *
      ((2 * ‖k‖ * R₁ * Cρ + ‖k‖ * invA * (R₂ ^ 2 - R₁ ^ 2) * 2) * epsParam ω σ μ_r μ₀) := by
    positivity
  rw [show numC / R₁ ^ 2 * epsParam ω σ μ_r μ₀ ^ 2 =
      (numC * epsParam ω σ μ_r μ₀ ^ 2) / R₁ ^ 2 by ring,
    div_le_div_iff₀ (mul_pos hR₁ hD_pos) (sq_pos_of_pos hR₁)]
  nlinarith [mul_le_mul (mul_le_mul_of_nonneg_left hnum_le ha_nn) hden_ge (sq_nonneg R₁) hb_nn,
    show numC = invA * (2 * ‖k‖ * R₁ * Cρ + ‖k‖ * invA * (R₂ ^ 2 - R₁ ^ 2) * 2) from rfl]

/-- **First-order coefficient convergence**:
$$\frac{a(\mu_r)}{\varepsilon(\mu_r)} \longrightarrow \frac{a_1}{\hat{\alpha}} =
\frac{k}{\hat{\alpha} R_1} \qquad (\mu_r \to +\infty).$$ -/
theorem tendsto_cylGlobalCoeffA_div_epsParam_atTop {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (k : ℂ) :
    Tendsto (fun μ_r : ℝ ↦ cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k / (epsParam ω σ μ_r μ₀ : ℂ))
      atTop (𝓝 ((1 / alphaHat) * cylAsymptoticCoeffA1 R₁ k)) := by
  obtain ⟨C, hC⟩ := (isBigO_cylGlobalCoeffA_sub_firstOrder_epsParamSq hω hσ hμ₀ hR₁ hR k).bound
  have hdiff_zero : Tendsto (fun μ_r : ℝ ↦
      cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k / (epsParam ω σ μ_r μ₀ : ℂ) -
        (1 / alphaHat) * cylAsymptoticCoeffA1 R₁ k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_epsParam_atTop_nhds_zero hω hσ hμ₀).mul_const |C|)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hC] with μ_r hμr hCb
    have hε_pos : 0 < epsParam ω σ μ_r μ₀ := epsParam_pos hω hσ hμr hμ₀
    have hεC : (epsParam ω σ μ_r μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
    have hsplit : cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k / (epsParam ω σ μ_r μ₀ : ℂ) -
        (1 / alphaHat) * cylAsymptoticCoeffA1 R₁ k =
        (cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k -
          ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * cylAsymptoticCoeffA1 R₁ k) /
          (epsParam ω σ μ_r μ₀ : ℂ) := by field_simp [hεC]
    rw [hsplit, norm_div, Complex.norm_real, Real.norm_of_nonneg hε_pos.le,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hε_pos.le), div_le_iff₀ hε_pos]
    have hCb' : ‖cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k -
        ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * cylAsymptoticCoeffA1 R₁ k‖ ≤
        C * epsParam ω σ μ_r μ₀ ^ 2 := by
      simpa [Real.norm_of_nonneg (sq_nonneg (epsParam ω σ μ_r μ₀))] using hCb
    nlinarith [le_abs_self C, sq_nonneg (epsParam ω σ μ_r μ₀)]
  simpa using hdiff_zero.add (tendsto_const_nhds (x := (1 / alphaHat) * cylAsymptoticCoeffA1 R₁ k))

private lemma cylGlobalCoeffA_isBigO_epsParam {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (k : ℂ) :
    (fun μ_r : ℝ ↦ cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k) =O[atTop]
      (fun μ_r : ℝ ↦ epsParam ω σ μ_r μ₀) := by
  have hlim := (tendsto_cylGlobalCoeffA_div_epsParam_atTop hω hσ hμ₀ hR₁ hR k).norm
  let L := ‖(1 / alphaHat) * cylAsymptoticCoeffA1 R₁ k‖
  refine IsBigO.of_bound (L + 1) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlim.eventually (Iio_mem_nhds (lt_add_one L))] with μ_r hμr hlt
  have hε_pos : 0 < epsParam ω σ μ_r μ₀ := epsParam_pos hω hσ hμr hμ₀
  have hlt' : ‖cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k‖ / epsParam ω σ μ_r μ₀ < L + 1 := by
    simpa [L, norm_div, Complex.norm_real, Real.norm_of_nonneg hε_pos.le] using hlt
  rw [Real.norm_of_nonneg hε_pos.le]
  exact (div_le_iff₀ hε_pos).mp hlt'.le

private lemma continuousOn_laurent {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (a b : ℂ) :
    ContinuousOn (fun s : ℝ ↦ ((s : ℂ) / 2) * a + b / (s : ℂ)) (Set.Icc R₁ R₂) :=
  fun _r hr ↦ (contDiffAt_laurent (n := 0) a b
    (hR₁.trans_le hr.1).ne').continuousAt.continuousWithinAt

private lemma continuousOn_laurent_diff_sq {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (a₁ b₁ a₂ b₂ : ℂ) :
    ContinuousOn (fun r : ℝ ↦
      ‖(((r : ℂ) / 2) * a₁ + b₁ / (r : ℂ)) - (((r : ℂ) / 2) * a₂ + b₂ / (r : ℂ))‖ ^ 2 * r)
      (Set.Icc R₁ R₂) :=
  ((ContinuousOn.sub (continuousOn_laurent hR₁ a₁ b₁)
    (continuousOn_laurent hR₁ a₂ b₂)).norm.pow 2).mul continuous_id.continuousOn

private lemma radialFactor_bound_on_Icc {R₁ R₂ r : ℝ} (hR₁ : 0 < R₁) (hr : r ∈ Set.Icc R₁ R₂) :
    ‖(((r ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (r : ℂ)))‖ ≤ R₂ ^ 2 / (2 * R₁) := by
  have hr_pos : 0 < r := hR₁.trans_le hr.1
  have hr2_le : r ^ 2 ≤ R₂ ^ 2 := sq_le_sq' (by linarith [hr.2]) hr.2
  rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hr_pos.le, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr2_le)]
  exact div_le_div₀ (by positivity) (by nlinarith [sq_nonneg r]) (by positivity)
    (by linarith [hr.1])

private lemma isBigO_normWeightedL2RadialSq_of_uniform {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {uNum : ℝ → ℝ → ℂ} {k : ℂ} {m : ℕ}
    (hcont : ∀ μ_r : ℝ, ContinuousOn
      (fun r : ℝ ↦ ‖cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r - uNum μ_r r‖ ^ 2 * r) (Set.Icc R₁ R₂))
    (hunif : ∃ C > 0, ∀ᶠ μ_r in atTop, ∀ r ∈ Set.Icc R₁ R₂,
      ‖cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r - uNum μ_r r‖ ≤ C * epsParam ω σ μ_r μ₀ ^ m) :
    (fun μ_r : ℝ ↦ normWeightedL2RadialSq R₁ R₂
        (fun r ↦ cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r - uNum μ_r r)) =O[atTop]
      (fun μ_r : ℝ ↦ epsParam ω σ μ_r μ₀ ^ (2 * m)) := by
  obtain ⟨C, _, hev⟩ := hunif
  let volC := (R₂ ^ 2 - R₁ ^ 2) / 2
  refine IsBigO.of_bound (volC * C ^ 2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with μ_r hμr hbound
  rw [Real.norm_of_nonneg (normWeightedL2RadialSq_nonneg hR₁.le R₂ _),
    Real.norm_of_nonneg (pow_nonneg (epsParam_pos hω hσ hμr hμ₀).le (2 * m))]
  have hle := normWeightedL2RadialSq_le_of_bound hR₁ hR
    ((hcont μ_r).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hbound
  calc normWeightedL2RadialSq R₁ R₂ (fun r ↦ cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r - uNum μ_r r)
      ≤ volC * (C * epsParam ω σ μ_r μ₀ ^ m) ^ 2 := hle
    _ = volC * C ^ 2 * epsParam ω σ μ_r μ₀ ^ (2 * m) := by ring

/-- **Uniform first-order convergence $O(\varepsilon)$ of $A_0^+$ on $[R_1, R_2]$**:
$$\sup_{r \in [R_1, R_2]} \bigl\|A^+_{\mathrm{ref}}(\mu_r, r) - A_0^+(r)\bigr\| =
O\bigl(\varepsilon(\mu_r)\bigr) \qquad (\mu_r \to +\infty).$$ -/
theorem isBigO_cylGlobalAplus_sub_A0_uniform {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (k : ℂ) :
    ∃ C > 0, ∀ᶠ μ_r in atTop, ∀ r ∈ Set.Icc R₁ R₂,
      ‖cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r - cylAsymptoticA0 k r‖ ≤
        C * epsParam ω σ μ_r μ₀ := by
  obtain ⟨Ca, hCa⟩ := (cylGlobalCoeffA_isBigO_epsParam hω hσ hμ₀ hR₁ hR k).bound
  have hR₂ : 0 < R₂ := hR₁.trans hR
  let geomC := R₂ ^ 2 / (2 * R₁)
  have hgeom_pos : 0 < geomC := by dsimp only [geomC]; positivity
  refine ⟨geomC * (|Ca| + 1), mul_pos hgeom_pos (by linarith [abs_nonneg Ca]), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hCa] with μ_r hμr hCab r hr
  have hε_pos : 0 < epsParam ω σ μ_r μ₀ := epsParam_pos hω hσ hμr hμ₀
  rw [cylGlobalAplus_sub_cylAsymptoticA0 ω σ μ_r μ₀ R₁ R₂ k (hR₁.trans_le hr.1).ne', norm_mul]
  have ha_le : ‖cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k‖ ≤ |Ca| * epsParam ω σ μ_r μ₀ :=
    (by simpa [Real.norm_of_nonneg hε_pos.le] using hCab :
      ‖cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k‖ ≤ Ca * epsParam ω σ μ_r μ₀).trans
      (mul_le_mul_of_nonneg_right (le_abs_self Ca) hε_pos.le)
  calc ‖(((r ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (r : ℂ)))‖ * ‖cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k‖
      ≤ geomC * (|Ca| * epsParam ω σ μ_r μ₀) :=
        mul_le_mul (radialFactor_bound_on_Icc hR₁ hr) ha_le (norm_nonneg _) hgeom_pos.le
    _ ≤ geomC * (|Ca| + 1) * epsParam ω σ μ_r μ₀ := by nlinarith [hgeom_pos, hε_pos]

/-- **First-order $L^2_1([R_1, R_2])$ convergence ($O(\varepsilon)$ error, $O(\varepsilon^2)$
squared error)** of $A_0^+$ as $\mu_r \to +\infty$. -/
theorem isBigO_normWeightedL2RadialSq_firstOrder {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (k : ℂ) :
    (fun μ_r : ℝ ↦ normWeightedL2RadialSq R₁ R₂
        (fun r ↦ cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r - cylAsymptoticA0 k r)) =O[atTop]
      (fun μ_r : ℝ ↦ epsParam ω σ μ_r μ₀ ^ 2) := by
  refine isBigO_normWeightedL2RadialSq_of_uniform hω hσ hμ₀ hR₁ hR (m := 1) (fun μ_r ↦ ?_)
    (by simpa using isBigO_cylGlobalAplus_sub_A0_uniform hω hσ hμ₀ hR₁ hR k)
  have hA0 : cylAsymptoticA0 k = fun s : ℝ ↦ ((s : ℂ) / 2) * 0 + k / (s : ℂ) := by
    ext s; simp [cylAsymptoticA0_def]
  simpa [cylGlobalAplus_def, hA0] using continuousOn_laurent_diff_sq hR₁
    (cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k) (cylGlobalCoeffB ω σ μ_r μ₀ R₁ R₂ k) 0 k

/-- **Uniform second-order convergence $O(\varepsilon^2)$ of
$A_0^+ + \frac{\varepsilon}{\hat{\alpha}} A_1^+$ on $[R_1, R_2]$** (`Section 5`, `main.tex:532`):
$$\sup_{r \in [R_1, R_2]} \Bigl\|A^+_{\mathrm{ref}}(\mu_r, r) -
\Bigl(A_0^+(r) + \frac{\varepsilon(\mu_r)}{\hat{\alpha}} A_1^+(r)\Bigr)\Bigr\| =
O\bigl(\varepsilon(\mu_r)^2\bigr) \qquad (\mu_r \to +\infty).$$ -/
theorem isBigO_cylGlobalAplus_sub_secondOrder_uniform {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (k : ℂ) :
    ∃ C > 0, ∀ᶠ μ_r in atTop, ∀ r ∈ Set.Icc R₁ R₂,
      ‖cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r -
          cylSecondOrderAsymptotic (epsParam ω σ μ_r μ₀) R₁ R₂ k r‖ ≤
        C * epsParam ω σ μ_r μ₀ ^ 2 := by
  obtain ⟨Ca, hCa⟩ := (isBigO_cylGlobalCoeffA_sub_firstOrder_epsParamSq hω hσ hμ₀ hR₁ hR k).bound
  have hR₂ : 0 < R₂ := hR₁.trans hR
  let geomC := R₂ ^ 2 / (2 * R₁)
  have hgeom_pos : 0 < geomC := by dsimp only [geomC]; positivity
  refine ⟨geomC * (|Ca| + 1), mul_pos hgeom_pos (by linarith [abs_nonneg Ca]), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hCa] with μ_r _ hCab r hr
  have hr_ne : r ≠ 0 := (hR₁.trans_le hr.1).ne'
  have hdecomp : cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r -
      cylSecondOrderAsymptotic (epsParam ω σ μ_r μ₀) R₁ R₂ k r =
      (((r ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (r : ℂ))) *
        (cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k -
          ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * cylAsymptoticCoeffA1 R₁ k) := by
    rw [cylSecondOrderAsymptotic_def, sub_add_eq_sub_sub,
      cylGlobalAplus_sub_cylAsymptoticA0 ω σ μ_r μ₀ R₁ R₂ k hr_ne,
      cylAsymptoticA1_eq_mul_coeffA1 hR₁.ne' R₂ k hr_ne]
    ring
  rw [hdecomp, norm_mul]
  have ha_le : ‖cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k -
      ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * cylAsymptoticCoeffA1 R₁ k‖ ≤
      |Ca| * epsParam ω σ μ_r μ₀ ^ 2 :=
    (by simpa [Real.norm_of_nonneg (sq_nonneg (epsParam ω σ μ_r μ₀))] using hCab :
      ‖cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k -
        ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * cylAsymptoticCoeffA1 R₁ k‖ ≤
        Ca * epsParam ω σ μ_r μ₀ ^ 2).trans
      (mul_le_mul_of_nonneg_right (le_abs_self Ca) (sq_nonneg _))
  calc ‖(((r ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (r : ℂ)))‖ *
          ‖cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k -
            ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * cylAsymptoticCoeffA1 R₁ k‖
      ≤ geomC * (|Ca| * epsParam ω σ μ_r μ₀ ^ 2) :=
        mul_le_mul (radialFactor_bound_on_Icc hR₁ hr) ha_le (norm_nonneg _) hgeom_pos.le
    _ ≤ geomC * (|Ca| + 1) * epsParam ω σ μ_r μ₀ ^ 2 := by
        nlinarith [hgeom_pos, sq_nonneg (epsParam ω σ μ_r μ₀)]

/-- **Second-order $L^2_1([R_1, R_2])$ convergence ($O(\varepsilon^2)$ error, $O(\varepsilon^4)$
squared error)** of $A_0^+ + \frac{\varepsilon}{\hat{\alpha}} A_1^+$ as $\mu_r \to +\infty$. -/
theorem isBigO_normWeightedL2RadialSq_secondOrder {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (k : ℂ) :
    (fun μ_r : ℝ ↦ normWeightedL2RadialSq R₁ R₂
        (fun r ↦ cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r -
          cylSecondOrderAsymptotic (epsParam ω σ μ_r μ₀) R₁ R₂ k r)) =O[atTop]
      (fun μ_r : ℝ ↦ epsParam ω σ μ_r μ₀ ^ 4) := by
  refine isBigO_normWeightedL2RadialSq_of_uniform hω hσ hμ₀ hR₁ hR (m := 2) (fun μ_r ↦ ?_)
    (isBigO_cylGlobalAplus_sub_secondOrder_uniform hω hσ hμ₀ hR₁ hR k)
  have h2 : cylSecondOrderAsymptotic (epsParam ω σ μ_r μ₀) R₁ R₂ k = fun s : ℝ ↦
      ((s : ℂ) / 2) * (((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * cylAsymptoticCoeffA1 R₁ k) +
      (k + ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * cylAsymptoticCoeffB1 R₁ R₂ k) / (s : ℂ) := by
    ext s; rw [cylSecondOrderAsymptotic_eq_closedForm, cylAsymptoticCoeffA1_def,
      cylAsymptoticCoeffB1_def]; ring
  simpa [cylGlobalAplus_def, h2] using continuousOn_laurent_diff_sq hR₁
    (cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k) (cylGlobalCoeffB ω σ μ_r μ₀ R₁ R₂ k) _ _

/-- **Explicit $O(\varepsilon^2)$ comparison between the impedance model $A_1^\varepsilon$ and the
second-order asymptotic $A_0^+ + \frac{\varepsilon}{\hat{\alpha}} A_1^+$** for all
$\varepsilon \ge 0$ and $r \in [R_1, R_2]$ (`Section 5`, `main.tex:532`). -/
theorem norm_cylImpedanceSol_sub_secondOrder_le {ε R₁ R₂ r : ℝ}
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hε : 0 ≤ ε) (hr : r ∈ Set.Icc R₁ R₂) (k : ℂ) :
    ‖cylImpedanceSol ε R₁ R₂ k r - cylSecondOrderAsymptotic ε R₁ R₂ k r‖ ≤
      (R₂ ^ 2 / (2 * R₁)) *
        ((‖1 / alphaHat‖ ^ 2 * ‖k‖ * (R₂ ^ 2 - R₁ ^ 2)) / (2 * R₁ ^ 2)) * ε ^ 2 := by
  have hR₁C : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁.ne'
  have hr_ne : r ≠ 0 := (hR₁.trans_le hr.1).ne'
  have hζ : cylImpedanceZeta ε R₁ R₂ ≠ 0 := cylImpedanceZeta_ne_zero hR₁ hR hε
  have hdecomp : cylImpedanceSol ε R₁ R₂ k r - cylSecondOrderAsymptotic ε R₁ R₂ k r =
      (((r ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (r : ℂ))) *
        (cylImpedanceCoeffA ε R₁ R₂ k - ((ε : ℂ) / alphaHat) * cylAsymptoticCoeffA1 R₁ k) := by
    rw [cylSecondOrderAsymptotic_def, sub_add_eq_sub_sub,
      cylImpedanceSol_sub_cylAsymptoticA0 ε R₁ R₂ k hr_ne,
      cylAsymptoticA1_eq_mul_coeffA1 hR₁.ne' R₂ k hr_ne]
    ring
  have ha_diff : cylImpedanceCoeffA ε R₁ R₂ k - ((ε : ℂ) / alphaHat) * cylAsymptoticCoeffA1 R₁ k =
      -(((ε : ℂ) / alphaHat) ^ 2 * k * ((R₂ ^ 2 - R₁ ^ 2 : ℝ) : ℂ)) /
        ((R₁ : ℂ) * cylImpedanceZeta ε R₁ R₂) := by
    rw [cylImpedanceCoeffA_def, cylAsymptoticCoeffA1_def,
      ← mul_div_assoc ((ε : ℂ) / alphaHat) (2 * k),
      ← mul_div_assoc ((ε : ℂ) / alphaHat) k (R₁ : ℂ),
      div_sub_div _ _ hζ hR₁C, div_eq_div_iff (mul_ne_zero hζ hR₁C) (mul_ne_zero hR₁C hζ),
      cylImpedanceZeta_def]
    ring
  have hre_ζ : 2 * R₁ ≤ (cylImpedanceZeta ε R₁ R₂).re := by
    rw [re_cylImpedanceZeta ε R₁ R₂]
    linarith [mul_nonneg hε (by nlinarith : 0 ≤ R₂ ^ 2 - R₁ ^ 2)]
  have hζ_norm : 2 * R₁ ≤ ‖cylImpedanceZeta ε R₁ R₂‖ := hre_ζ.trans (Complex.re_le_norm _)
  have hRdiff_nn : 0 ≤ R₂ ^ 2 - R₁ ^ 2 := by nlinarith
  have ha_norm : ‖cylImpedanceCoeffA ε R₁ R₂ k - ((ε : ℂ) / alphaHat) * cylAsymptoticCoeffA1 R₁ k‖ ≤
      ((‖1 / alphaHat‖ ^ 2 * ‖k‖ * (R₂ ^ 2 - R₁ ^ 2)) / (2 * R₁ ^ 2)) * ε ^ 2 := by
    rw [ha_diff, norm_div, norm_neg, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hRdiff_nn, Complex.norm_real, Real.norm_of_nonneg hR₁.le,
      div_eq_mul_inv (ε : ℂ) alphaHat, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε,
      ← one_div]
    have hden_pos : 0 < R₁ * ‖cylImpedanceZeta ε R₁ R₂‖ := mul_pos hR₁ (by linarith)
    have hden_ge : 2 * R₁ ^ 2 ≤ R₁ * ‖cylImpedanceZeta ε R₁ R₂‖ := by nlinarith
    rw [show (‖1 / alphaHat‖ ^ 2 * ‖k‖ * (R₂ ^ 2 - R₁ ^ 2)) / (2 * R₁ ^ 2) * ε ^ 2 =
        (‖1 / alphaHat‖ ^ 2 * ‖k‖ * (R₂ ^ 2 - R₁ ^ 2) * ε ^ 2) / (2 * R₁ ^ 2) by ring,
      div_le_div_iff₀ hden_pos (mul_pos two_pos (sq_pos_of_pos hR₁))]
    nlinarith [mul_le_mul_of_nonneg_left hden_ge
      (by positivity : 0 ≤ ‖1 / alphaHat‖ ^ 2 * ‖k‖ * (R₂ ^ 2 - R₁ ^ 2) * ε ^ 2)]
  rw [hdecomp, norm_mul, mul_assoc]
  exact mul_le_mul (radialFactor_bound_on_Icc hR₁ hr) ha_norm (norm_nonneg _) (by positivity)

/-- **Uniform $O(\varepsilon^2)$ agreement between the Leontovich impedance model $A_1^\varepsilon$
and the exact reference solution $A^+_{\mathrm{ref}}$ on $[R_1, R_2]$** as $\mu_r \to +\infty$
(`Section 5`, `main.tex:532`). -/
theorem isBigO_cylGlobalAplus_sub_impedance_uniform {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (k : ℂ) :
    ∃ C > 0, ∀ᶠ μ_r in atTop, ∀ r ∈ Set.Icc R₁ R₂,
      ‖cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r -
          cylImpedanceSol (epsParam ω σ μ_r μ₀) R₁ R₂ k r‖ ≤
        C * epsParam ω σ μ_r μ₀ ^ 2 := by
  obtain ⟨C₂, hC₂_pos, hev⟩ := isBigO_cylGlobalAplus_sub_secondOrder_uniform hω hσ hμ₀ hR₁ hR k
  let Cimp := (R₂ ^ 2 / (2 * R₁)) *
    ((‖1 / alphaHat‖ ^ 2 * ‖k‖ * (R₂ ^ 2 - R₁ ^ 2)) / (2 * R₁ ^ 2))
  have hCimp_nn : 0 ≤ Cimp := by
    dsimp only [Cimp]
    have hdiff : 0 ≤ R₂ ^ 2 - R₁ ^ 2 := by nlinarith
    positivity
  refine ⟨C₂ + Cimp, by linarith, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with μ_r hμr h2 r hr
  have hε_pos : 0 < epsParam ω σ μ_r μ₀ := epsParam_pos hω hσ hμr hμ₀
  have h1 := norm_cylImpedanceSol_sub_secondOrder_le hR₁ hR hε_pos.le hr k
  have htri : ‖cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r -
      cylImpedanceSol (epsParam ω σ μ_r μ₀) R₁ R₂ k r‖ ≤
      ‖cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r -
        cylSecondOrderAsymptotic (epsParam ω σ μ_r μ₀) R₁ R₂ k r‖ +
      ‖cylImpedanceSol (epsParam ω σ μ_r μ₀) R₁ R₂ k r -
        cylSecondOrderAsymptotic (epsParam ω σ μ_r μ₀) R₁ R₂ k r‖ := by
    simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub
      (cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r)
      (cylSecondOrderAsymptotic (epsParam ω σ μ_r μ₀) R₁ R₂ k r)
      (cylImpedanceSol (epsParam ω σ μ_r μ₀) R₁ R₂ k r)
  dsimp only [Cimp] at htri ⊢
  linarith [h2 r hr, h1, show (C₂ + Cimp) * epsParam ω σ μ_r μ₀ ^ 2 =
    C₂ * epsParam ω σ μ_r μ₀ ^ 2 + Cimp * epsParam ω σ μ_r μ₀ ^ 2 by ring]

/-- Exact weighted radial $L^2_1([R_1, R_2])$ norm squared of the leading-order exterior
asymptotic solution $A_0^+(r) = k / r$:
$$\|A_0^+\|_{L^2_1([R_1, R_2])}^2 = |k|^2 \ln(R_2 / R_1).$$ -/
theorem normWeightedL2RadialSq_cylAsymptoticA0 {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (k : ℂ) :
    normWeightedL2RadialSq R₁ R₂ (cylAsymptoticA0 k) = ‖k‖ ^ 2 * Real.log (R₂ / R₁) := by
  rw [normWeightedL2RadialSq_def, ← intervalIntegral.integral_of_le hR.le]
  have heq : Set.EqOn (fun r : ℝ ↦ ‖cylAsymptoticA0 k r‖ ^ 2 * r)
      (fun r : ℝ ↦ ‖k‖ ^ 2 * r⁻¹) (Set.uIcc R₁ R₂) := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le hR₁ ((Set.uIcc_of_le hR.le ▸ hr).1)
    dsimp only
    rw [cylAsymptoticA0_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_pow]
    field_simp [hr_pos.ne']
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hR₁ (hR₁.trans hR)]

/-- Strict positivity of $\|A_0^+\|_{L^2_1([R_1, R_2])}^2$ when $0 < R_1 < R_2$ and $k \ne 0$. -/
theorem normWeightedL2RadialSq_cylAsymptoticA0_pos {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {k : ℂ} (hk : k ≠ 0) :
    0 < normWeightedL2RadialSq R₁ R₂ (cylAsymptoticA0 k) := by
  rw [normWeightedL2RadialSq_cylAsymptoticA0 hR₁ hR k]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hk)) (Real.log_pos ((one_lt_div hR₁).mpr hR))

private lemma continuousOn_cylGlobalAplus {ω σ μ_r μ₀ R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (k : ℂ) :
    ContinuousOn (cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k) (Set.Icc R₁ R₂) := by
  have hdef : cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k = fun s : ℝ ↦
      ((s : ℂ) / 2) * cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k +
        cylGlobalCoeffB ω σ μ_r μ₀ R₁ R₂ k / (s : ℂ) := by ext s; rfl
  rw [hdef]; exact continuousOn_laurent hR₁ _ _

/-- **Convergence of the reference $L^2_1([R_1, R_2])$ norm** (`Section 5`, `main.tex:516`):
$$\|A^+_{\mathrm{ref}}(\mu_r, \cdot)\|_{L^2_1([R_1, R_2])}^2 \longrightarrow
\|A_0^+\|_{L^2_1([R_1, R_2])}^2 = |k|^2 \ln(R_2 / R_1) \qquad (\mu_r \to +\infty).$$ -/
theorem tendsto_normWeightedL2RadialSq_cylGlobalAplus {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (k : ℂ) :
    Tendsto (fun μ_r ↦ normWeightedL2RadialSq R₁ R₂ (cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k))
      atTop (𝓝 (‖k‖ ^ 2 * Real.log (R₂ / R₁))) := by
  rw [← normWeightedL2RadialSq_cylAsymptoticA0 hR₁ hR k]
  obtain ⟨C, hC_pos, hev⟩ := isBigO_cylGlobalAplus_sub_A0_uniform hω hσ hμ₀ hR₁ hR k
  have hA0_cont : ContinuousOn (cylAsymptoticA0 k) (Set.Icc R₁ R₂) := by
    have hdef : cylAsymptoticA0 k = fun s : ℝ ↦ ((s : ℂ) / 2) * 0 + k / (s : ℂ) := by
      ext s; simp [cylAsymptoticA0_def]
    rw [hdef]; exact continuousOn_laurent hR₁ 0 k
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA0_cont
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ R₁ (Set.left_mem_Icc.mpr hR.le))
  let K : ℝ := ((R₂ ^ 2 - R₁ ^ 2) / 2) * (C * (C + 2 * M₀))
  have hbound : ∀ᶠ μ_r in atTop,
      |normWeightedL2RadialSq R₁ R₂ (cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k) -
        normWeightedL2RadialSq R₁ R₂ (cylAsymptoticA0 k)| ≤ K * epsParam ω σ μ_r μ₀ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev,
      (tendsto_epsParam_atTop_nhds_zero hω hσ hμ₀).eventually
        (Iio_mem_nhds zero_lt_one)] with μ_r hμr hdiff hε_lt
    have hε_pos : 0 < epsParam ω σ μ_r μ₀ := epsParam_pos hω hσ hμr hμ₀
    have hint1 : IntegrableOn
        (fun r ↦ ‖cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r‖ ^ 2 * r) (Set.Ioc R₁ R₂) :=
      (((continuousOn_cylGlobalAplus hR₁ k).norm.pow 2).mul
        continuous_id.continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun r ↦ ‖cylAsymptoticA0 k r‖ ^ 2 * r) (Set.Ioc R₁ R₂) :=
      ((hA0_cont.norm.pow 2).mul continuous_id.continuousOn).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    rw [normWeightedL2RadialSq_def, normWeightedL2RadialSq_def, ← integral_sub hint1 hint2]
    have hpt : ∀ r ∈ Set.Ioc R₁ R₂,
        ‖‖cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r‖ ^ 2 * r - ‖cylAsymptoticA0 k r‖ ^ 2 * r‖ ≤
          (C * (C + 2 * M₀) * epsParam ω σ μ_r μ₀) * r := fun r hr ↦ by
      have hrIcc := Set.Ioc_subset_Icc_self hr
      have hr_nn : 0 ≤ r := (hR₁.trans hr.1).le
      have hsub_norm := (abs_norm_sub_norm_le _ _).trans (hdiff r hrIcc)
      have hadd_norm : ‖cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r‖ + ‖cylAsymptoticA0 k r‖ ≤
          C * epsParam ω σ μ_r μ₀ + 2 * M₀ := by
        have htri := norm_add_le
          (cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r - cylAsymptoticA0 k r) (cylAsymptoticA0 k r)
        rw [sub_add_cancel] at htri; linarith [hdiff r hrIcc, hM₀ r hrIcc]
      have hsq_diff : |‖cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r‖ ^ 2 - ‖cylAsymptoticA0 k r‖ ^ 2| ≤
          C * (C + 2 * M₀) * epsParam ω σ μ_r μ₀ := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        calc (‖cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r‖ + ‖cylAsymptoticA0 k r‖) *
              |‖cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r‖ - ‖cylAsymptoticA0 k r‖|
            ≤ (C * epsParam ω σ μ_r μ₀ + 2 * M₀) * (C * epsParam ω σ μ_r μ₀) :=
              mul_le_mul hadd_norm hsub_norm (abs_nonneg _) (by positivity)
          _ ≤ (C * 1 + 2 * M₀) * (C * epsParam ω σ μ_r μ₀) := by gcongr
          _ = C * (C + 2 * M₀) * epsParam ω σ μ_r μ₀ := by ring
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg hr_nn]
      exact mul_le_mul_of_nonneg_right hsq_diff hr_nn
    have hint_rhs : IntegrableOn
        (fun r : ℝ ↦ (C * (C + 2 * M₀) * epsParam ω σ μ_r μ₀) * r) (Set.Ioc R₁ R₂) :=
      (continuous_const.mul continuous_id).integrableOn_Ioc
    have hnorm_le : |∫ r in Set.Ioc R₁ R₂,
        (‖cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r‖ ^ 2 * r - ‖cylAsymptoticA0 k r‖ ^ 2 * r)| ≤
        ∫ r in Set.Ioc R₁ R₂, (C * (C + 2 * M₀) * epsParam ω σ μ_r μ₀) * r := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on (hint1.sub hint2).norm hint_rhs measurableSet_Ioc hpt)
    have heval : (∫ r in Set.Ioc R₁ R₂, (C * (C + 2 * M₀) * epsParam ω σ μ_r μ₀) * r) =
        K * epsParam ω σ μ_r μ₀ := by
      rw [← intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_const_mul, integral_id]
      dsimp only [K]; ring
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero_norm' (hbound.mono fun μ_r hμr ↦ by simpa [Real.norm_eq_abs] using hμr)
    (by simpa using (tendsto_epsParam_atTop_nhds_zero hω hσ hμ₀).const_mul K)

/-- **Second-order $L^2_1([R_1, R_2])$ agreement ($O(\varepsilon^2)$ error, $O(\varepsilon^4)$
squared error)** of the Leontovich impedance model $A_1^\varepsilon$ as $\mu_r \to +\infty$
(`Section 5`, `main.tex:532`). -/
theorem isBigO_normWeightedL2RadialSq_impedance {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (k : ℂ) :
    (fun μ_r ↦ normWeightedL2RadialSq R₁ R₂
        (fun r ↦ cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r -
          cylImpedanceSol (epsParam ω σ μ_r μ₀) R₁ R₂ k r)) =O[atTop]
      (fun μ_r ↦ epsParam ω σ μ_r μ₀ ^ 4) := by
  refine isBigO_normWeightedL2RadialSq_of_uniform hω hσ hμ₀ hR₁ hR (m := 2) (fun μ_r ↦ ?_)
    (isBigO_cylGlobalAplus_sub_impedance_uniform hω hσ hμ₀ hR₁ hR k)
  simpa [cylGlobalAplus_def, cylImpedanceSol_def] using continuousOn_laurent_diff_sq hR₁
    (cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k) (cylGlobalCoeffB ω σ μ_r μ₀ R₁ R₂ k)
    (cylImpedanceCoeffA (epsParam ω σ μ_r μ₀) R₁ R₂ k)
    (cylImpedanceCoeffB (epsParam ω σ μ_r μ₀) R₁ R₂ k)

private lemma isBigO_relWeightedL2RadialError_of_sq {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {k : ℂ} (hk : k ≠ 0) {uNum : ℝ → ℝ → ℂ} {m : ℕ}
    (hsq : (fun μ_r ↦ normWeightedL2RadialSq R₁ R₂
        (fun r ↦ cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r - uNum μ_r r)) =O[atTop]
      (fun μ_r ↦ epsParam ω σ μ_r μ₀ ^ (2 * m))) :
    (fun μ_r ↦ relWeightedL2RadialError R₁ R₂ (cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k)
      (uNum μ_r)) =O[atTop]
      (fun μ_r ↦ epsParam ω σ μ_r μ₀ ^ m) := by
  obtain ⟨C, hC⟩ := hsq.bound
  let L : ℝ := ‖k‖ ^ 2 * Real.log (R₂ / R₁)
  have hL_pos : 0 < L := by
    dsimp only [L]; rw [← normWeightedL2RadialSq_cylAsymptoticA0 hR₁ hR k]
    exact normWeightedL2RadialSq_cylAsymptoticA0_pos hR₁ hR hk
  have hlim := tendsto_normWeightedL2RadialSq_cylGlobalAplus hω hσ hμ₀ hR₁ hR k
  have hC_nn : 0 ≤ C := by
    obtain ⟨μ_r, hμr_pos, hμr_b⟩ := ((eventually_gt_atTop (0 : ℝ)).and hC).exists
    have hε_pos : 0 < epsParam ω σ μ_r μ₀ := epsParam_pos hω hσ hμr_pos hμ₀
    rw [Real.norm_of_nonneg (pow_nonneg hε_pos.le (2 * m))] at hμr_b
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hμr_b) (pow_pos hε_pos (2 * m))
  refine IsBigO.of_bound (Real.sqrt C / Real.sqrt (L / 2)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hC,
    hlim.eventually (Ioi_mem_nhds (half_lt_self hL_pos))] with μ_r hμr hCb hgt
  have hε_pos : 0 < epsParam ω σ μ_r μ₀ := epsParam_pos hω hσ hμr hμ₀
  have hnum_le : normWeightedL2RadialSq R₁ R₂
      (fun r ↦ cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r - uNum μ_r r) ≤
      C * epsParam ω σ μ_r μ₀ ^ (2 * m) := by
    simpa [Real.norm_of_nonneg (normWeightedL2RadialSq_nonneg hR₁.le R₂ _),
      Real.norm_of_nonneg (pow_nonneg hε_pos.le (2 * m))] using hCb
  have hsqrt_num : Real.sqrt (normWeightedL2RadialSq R₁ R₂
      (fun r ↦ cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r - uNum μ_r r)) ≤
      Real.sqrt C * epsParam ω σ μ_r μ₀ ^ m := by
    calc Real.sqrt (normWeightedL2RadialSq R₁ R₂
          (fun r ↦ cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r - uNum μ_r r))
        ≤ Real.sqrt (C * (epsParam ω σ μ_r μ₀ ^ m) ^ 2) :=
          Real.sqrt_le_sqrt (by simpa [pow_mul'] using hnum_le)
      _ = Real.sqrt C * epsParam ω σ μ_r μ₀ ^ m := by
          rw [Real.sqrt_mul hC_nn, Real.sqrt_sq (pow_nonneg hε_pos.le m)]
  have hden_pos : 0 < Real.sqrt (L / 2) := Real.sqrt_pos.mpr (half_pos hL_pos)
  rw [relWeightedL2RadialError_def,
    Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    Real.norm_of_nonneg (pow_nonneg hε_pos.le m)]
  calc Real.sqrt (normWeightedL2RadialSq R₁ R₂
        (fun r ↦ cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r - uNum μ_r r)) /
      Real.sqrt (normWeightedL2RadialSq R₁ R₂ (cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k))
      ≤ (Real.sqrt C * epsParam ω σ μ_r μ₀ ^ m) / Real.sqrt (L / 2) :=
        div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hε_pos.le m))
          hsqrt_num hden_pos (Real.sqrt_le_sqrt hgt.le)
    _ = (Real.sqrt C / Real.sqrt (L / 2)) * epsParam ω σ μ_r μ₀ ^ m := by
        rw [div_mul_eq_mul_div]

/-- **First-order relative $L^2_1([R_1, R_2])$ convergence rate $O(\varepsilon)$** for $A_0^+$
(`Section 5`, `main.tex:515--532`, Figure 8). -/
theorem isBigO_relWeightedL2RadialError_firstOrder {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {k : ℂ} (hk : k ≠ 0) :
    (fun μ_r ↦ relWeightedL2RadialError R₁ R₂
        (cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k) (cylAsymptoticA0 k)) =O[atTop]
      (fun μ_r ↦ epsParam ω σ μ_r μ₀) := by
  simpa using isBigO_relWeightedL2RadialError_of_sq hω hσ hμ₀ hR₁ hR hk (m := 1)
    (isBigO_normWeightedL2RadialSq_firstOrder hω hσ hμ₀ hR₁ hR k)

/-- **Second-order relative $L^2_1([R_1, R_2])$ convergence rate $O(\varepsilon^2)$** for
$A_0^+ + \frac{\varepsilon}{\hat{\alpha}} A_1^+$ (`Section 5`, `main.tex:515--532`, Figure 8). -/
theorem isBigO_relWeightedL2RadialError_secondOrder {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {k : ℂ} (hk : k ≠ 0) :
    (fun μ_r ↦ relWeightedL2RadialError R₁ R₂
        (cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k)
        (cylSecondOrderAsymptotic (epsParam ω σ μ_r μ₀) R₁ R₂ k)) =O[atTop]
      (fun μ_r ↦ epsParam ω σ μ_r μ₀ ^ 2) :=
  isBigO_relWeightedL2RadialError_of_sq hω hσ hμ₀ hR₁ hR hk (m := 2)
    (isBigO_normWeightedL2RadialSq_secondOrder hω hσ hμ₀ hR₁ hR k)

/-- **Second-order relative $L^2_1([R_1, R_2])$ convergence rate $O(\varepsilon^2)$** for the
Leontovich impedance model $A_1^\varepsilon$ (`Section 5`, `main.tex:515--532`, Figure 9). -/
theorem isBigO_relWeightedL2RadialError_impedance {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {k : ℂ} (hk : k ≠ 0) :
    (fun μ_r ↦ relWeightedL2RadialError R₁ R₂
        (cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k)
        (cylImpedanceSol (epsParam ω σ μ_r μ₀) R₁ R₂ k)) =O[atTop]
      (fun μ_r ↦ epsParam ω σ μ_r μ₀ ^ 2) :=
  isBigO_relWeightedL2RadialError_of_sq hω hσ hμ₀ hR₁ hR hk (m := 2)
    (isBigO_normWeightedL2RadialSq_impedance hω hσ hμ₀ hR₁ hR k)

end WeightedL2ErrorAndConvergence

end Papers.arxiv_2302_10457
