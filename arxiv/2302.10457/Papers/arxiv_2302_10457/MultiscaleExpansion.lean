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

public import Papers.arxiv_2302_10457.AsymptoticConvergence

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Tubular Multiscale Operator Expansion and Cylindrical Boundary-Layer Validation

This module formalizes Appendix A.1--A.3 (`main.tex:588--694`) of `arXiv:2302.10457v1` and
validates the inner boundary-layer profiles $\mathfrak{A}_0$ and $\mathfrak{A}_1$ directly
against the exact cylindrical Bessel solution `cylGlobalAminus`:

1. **Exact tubular change of variables for $\mathrm{B}$** (`main.tex:607, 614`):
   `tubularPullback`, `scaledTubularPullback`, `meridianOpB_eq_tubularPullback`,
   `meridianOpB_eq_scaledTubularPullback`, `eps_mul_delta_mul_meridianOpB_eq`, and
   `erratum_scaled_interface_op_missing_delta`.
2. **Exact tubular change of variables for $\mathrm{D}$** (`main.tex:591--606, 621`):
   `meridianOpD_tubularMap`, `tubularRemainderOp`, `delta_sq_mul_meridianOpD_scaledTubular`, and
   `scaled_conductor_pde_tubular`.
3. **Exact cylindrical boundary-layer validation of $\mathfrak{A}_0$ and $\mathfrak{A}_1$**:
   `tendsto_besselI_one_inner_ratio_atTop`,
   `tendsto_inv_skinDepth_mul_besselI_one_inner_ratio_sub_exp`,
   `tendsto_cylGlobalAminus_inner_atTop`,
   `tendsto_inv_skinDepth_mul_cylGlobalAminus_sub_profileA0`, and
   `erratum_profileA1Paper_ne_cylGlobalAminus_limit`.
4. **Formal interface recurrence coefficient check** (`main.tex:641`):
   `interface_ansatz_coeff_exact` and `erratum_recurrence_alphaHat_power_n2`.

All results are proved under standard Lean axioms without `sorry`.
-/

@[expose] public section

namespace Papers.arxiv_2302_10457

open Electromagnetism Filter
open scoped Topology

/-! ### Exact Tubular Change of Variables for $\mathrm{B}$ -/

section TubularOpB

/-- Pullback $w(\xi, h) = A(\Psi(\xi, h))$ of a meridian field $A$ to tubular coordinates. -/
noncomputable def tubularPullback (r z : ℝ → ℝ) (A : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  A (tubularMap r z q)

lemma tubularPullback_def (r z : ℝ → ℝ) (A : ℝ × ℝ → ℂ) :
    tubularPullback r z A = fun q ↦ A (tubularMap r z q) := rfl

@[simp, grind =]
lemma tubularPullback_apply (r z : ℝ → ℝ) (A : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    tubularPullback r z A q = A (tubularMap r z q) := rfl

/-- Scaled tubular pullback $v_\delta(\xi, Y_3) = A(\Psi(\xi, \delta Y_3))$ in stretched normal
coordinates $Y_3 = h / \delta$. -/
noncomputable def scaledTubularPullback (r z : ℝ → ℝ) (δ : ℝ) (A : ℝ × ℝ → ℂ)
    (ξ Y₃ : ℝ) : ℂ :=
  A (tubularMap r z (ξ, δ * Y₃))

lemma scaledTubularPullback_def (r z : ℝ → ℝ) (δ : ℝ) (A : ℝ × ℝ → ℂ) :
    scaledTubularPullback r z δ A = fun ξ Y₃ ↦ A (tubularMap r z (ξ, δ * Y₃)) := rfl

@[simp, grind =]
lemma scaledTubularPullback_apply (r z : ℝ → ℝ) (δ : ℝ) (A : ℝ × ℝ → ℂ) (ξ Y₃ : ℝ) :
    scaledTubularPullback r z δ A ξ Y₃ = A (tubularMap r z (ξ, δ * Y₃)) := rfl

private lemma fderiv_prod_eq {A : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hA : DifferentiableAt ℝ A p) (u v : ℝ) :
    fderiv ℝ A p (u, v) = (u : ℂ) * meridianPartialR A p + (v : ℂ) * meridianPartialZ A p := by
  have h1 : fderiv ℝ A p (1, 0) = meridianPartialR A p := by
    rw [meridianPartialR_def]
    have hp1 : HasDerivAt (fun x : ℝ ↦ (x, p.2)) (1, 0) p.1 := by
      have h : HasFDerivAt (fun x : ℝ ↦ (x, p.2))
          ((ContinuousLinearMap.id ℝ ℝ).prod 0) p.1 :=
        (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
      have heq : ((ContinuousLinearMap.id ℝ ℝ).prod 0) (1 : ℝ) = ((1 : ℝ), (0 : ℝ)) := rfl
      rw [← heq]
      exact h.hasDerivAt
    exact (hA.hasFDerivAt.comp_hasDerivAt p.1 hp1).deriv.symm
  have h2 : fderiv ℝ A p (0, 1) = meridianPartialZ A p := by
    rw [meridianPartialZ_def]
    have hp2 : HasDerivAt (fun x : ℝ ↦ (p.1, x)) (0, 1) p.2 := by
      have h : HasFDerivAt (fun x : ℝ ↦ (p.1, x))
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have heq : ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) (1 : ℝ) =
          ((0 : ℝ), (1 : ℝ)) := rfl
      rw [← heq]
      exact h.hasDerivAt
    exact (hA.hasFDerivAt.comp_hasDerivAt p.2 hp2).deriv.symm
  rw [show (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, map_smul, h1, h2, Complex.real_smul, Complex.real_smul]

private lemma hasDerivAt_comp_curve {A : ℝ × ℝ → ℂ} {γ : ℝ → ℝ × ℝ} {t u v : ℝ}
    (hA : DifferentiableAt ℝ A (γ t)) (hγ : HasDerivAt γ (u, v) t) :
    HasDerivAt (fun s ↦ A (γ s))
      ((u : ℂ) * meridianPartialR A (γ t) + (v : ℂ) * meridianPartialZ A (γ t)) t := by
  have hc : HasDerivAt (fun s ↦ A (γ s)) (fderiv ℝ A (γ t) (u, v)) t :=
    hA.hasFDerivAt.comp_hasDerivAt t hγ
  rw [fderiv_prod_eq hA u v] at hc
  exact hc

private lemma hasDerivAt_tubularMap_snd (r z : ℝ → ℝ) (ξ h : ℝ) :
    HasDerivAt (fun t ↦ tubularMap r z (ξ, t)) (-deriv z ξ, deriv r ξ) h := by
  have h1 : HasDerivAt (fun t : ℝ ↦ r ξ - t * deriv z ξ) (-deriv z ξ) h := by
    refine ((hasDerivAt_const h (r ξ)).sub ((hasDerivAt_id h).mul_const (deriv z ξ))).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ z ξ + t * deriv r ξ) (deriv r ξ) h := by
    refine ((hasDerivAt_const h (z ξ)).add ((hasDerivAt_id h).mul_const (deriv r ξ))).congr_deriv ?_
    ring
  exact h1.prodMk h2

/-- Exact unscaled tubular coordinate representation of $\mathrm{B}$ along $(r(\xi), z(\xi))$. -/
theorem meridianOpB_eq_tubularPullback {r z : ℝ → ℝ} {A : ℝ × ℝ → ℂ} {ξ : ℝ}
    (hA : DifferentiableAt ℝ A (r ξ, z ξ)) (hrξ : r ξ ≠ 0) :
    meridianOpB (fun _ ↦ (interfaceNormal r z ξ).1) (fun _ ↦ (interfaceNormal r z ξ).2)
        A (r ξ, z ξ) =
      deriv (fun h ↦ tubularPullback r z A (ξ, h)) 0 -
        ((deriv z ξ / r ξ : ℝ) : ℂ) * tubularPullback r z A (ξ, 0) := by
  have hd := hasDerivAt_comp_curve (γ := fun t ↦ tubularMap r z (ξ, t))
    (by simpa [tubularMap_zero] using hA) (hasDerivAt_tubularMap_snd r z ξ 0)
  have hderiv : deriv (fun h ↦ tubularPullback r z A (ξ, h)) 0 =
      -((deriv z ξ : ℝ) : ℂ) * meridianPartialR A (r ξ, z ξ) +
        ((deriv r ξ : ℝ) : ℂ) * meridianPartialZ A (r ξ, z ξ) := by
    change deriv (fun t ↦ A (tubularMap r z (ξ, t))) 0 = _
    have h0 := hd.deriv
    rw [tubularMap_zero, Complex.ofReal_neg] at h0
    exact h0
  rw [meridianOpB_def, hderiv, tubularPullback_apply, tubularMap_zero,
    interfaceNormal_fst, interfaceNormal_snd, Complex.ofReal_neg, Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr hrξ]; ring

/-- Exact scaled tubular coordinate representation of $\mathrm{B}$ (`Appendix A.1`,
`main.tex:607`). -/
theorem meridianOpB_eq_scaledTubularPullback {r z : ℝ → ℝ} {δ : ℝ} {A : ℝ × ℝ → ℂ} {ξ : ℝ}
    (hA : DifferentiableAt ℝ A (r ξ, z ξ)) (hrξ : r ξ ≠ 0) (hδ : δ ≠ 0) :
    meridianOpB (fun _ ↦ (interfaceNormal r z ξ).1) (fun _ ↦ (interfaceNormal r z ξ).2)
        A (r ξ, z ξ) =
      (1 / (δ : ℂ)) * deriv (fun Y₃ ↦ scaledTubularPullback r z δ A ξ Y₃) 0 -
        ((deriv z ξ / r ξ : ℝ) : ℂ) * scaledTubularPullback r z δ A ξ 0 := by
  have hd := hasDerivAt_comp_curve (γ := fun t ↦ tubularMap r z (ξ, t))
    (by simpa [tubularMap_zero] using hA) (hasDerivAt_tubularMap_snd r z ξ 0)
  have hlin : HasDerivAt (fun Y₃ : ℝ ↦ δ * Y₃) δ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul δ
  have hcomp : HasDerivAt (fun Y₃ : ℝ ↦ scaledTubularPullback r z δ A ξ Y₃)
      ((δ : ℂ) * deriv (fun h : ℝ ↦ tubularPullback r z A (ξ, h)) 0) 0 := by
    have hd0 : HasDerivAt (fun t ↦ A (tubularMap r z (ξ, t)))
        (((-deriv z ξ : ℝ) : ℂ) * meridianPartialR A (r ξ, z ξ) +
          ((deriv r ξ : ℝ) : ℂ) * meridianPartialZ A (r ξ, z ξ)) (δ * 0) := by
      rw [mul_zero]; simpa [tubularMap_zero] using hd
    have hc : HasDerivAt (fun Y₃ : ℝ ↦ A (tubularMap r z (ξ, δ * Y₃)))
        (δ • (((-deriv z ξ : ℝ) : ℂ) * meridianPartialR A (r ξ, z ξ) +
          ((deriv r ξ : ℝ) : ℂ) * meridianPartialZ A (r ξ, z ξ))) 0 :=
      hd0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
    have h0 := hd.deriv
    rw [tubularMap_zero] at h0
    rw [Complex.real_smul, ← h0] at hc
    exact hc
  rw [meridianOpB_eq_tubularPullback hA hrξ, hcomp.deriv]
  simp only [scaledTubularPullback_apply, tubularPullback_apply, mul_zero]
  field_simp [Complex.ofReal_ne_zero.mpr hδ]

/-- Repaired scaled interface transmission operator (`Appendix A.2`, repairing `main.tex:614`):
$\varepsilon\delta\,\mathrm{B} A = \varepsilon(\partial_{Y_3} v_\delta - \delta \frac{z'}{r}
v_\delta)$. -/
theorem eps_mul_delta_mul_meridianOpB_eq {r z : ℝ → ℝ} {ε δ : ℝ} {A : ℝ × ℝ → ℂ} {ξ : ℝ}
    (hA : DifferentiableAt ℝ A (r ξ, z ξ)) (hrξ : r ξ ≠ 0) (hδ : δ ≠ 0) :
    (ε * δ : ℂ) *
        meridianOpB (fun _ ↦ (interfaceNormal r z ξ).1) (fun _ ↦ (interfaceNormal r z ξ).2)
          A (r ξ, z ξ) =
      (ε : ℂ) * (deriv (fun Y₃ ↦ scaledTubularPullback r z δ A ξ Y₃) 0 -
        (δ : ℂ) * ((deriv z ξ / r ξ : ℝ) : ℂ) * scaledTubularPullback r z δ A ξ 0) := by
  rw [meridianOpB_eq_scaledTubularPullback hA hrξ hδ]
  field_simp [Complex.ofReal_ne_zero.mpr hδ]

/-- Counterexample to the missing $\delta$ factor in `Eq. (28)` (`\label{Atheta+}`,
`main.tex:614`): on the unit cylinder $(1, \xi)$ with $A \equiv 1$, $\varepsilon = 1$,
$\delta = 1/2$, $\xi = 0$, the exact value is $-1/2$ while the printed RHS gives $-1 \ne -1/2$. -/
theorem erratum_scaled_interface_op_missing_delta :
    let r := cylinderInterfaceR 1
    let z := cylinderInterfaceZ
    let A : ℝ × ℝ → ℂ := fun _ ↦ 1
    let ε : ℝ := 1
    let δ : ℝ := 1 / 2
    let ξ : ℝ := 0
    IsLocalArcLengthCurve r z ∧ ContDiff ℝ (⊤ : ℕ∞) A ∧
      (ε * δ : ℂ) *
          meridianOpB (fun _ ↦ (interfaceNormal r z ξ).1) (fun _ ↦ (interfaceNormal r z ξ).2)
            A (r ξ, z ξ) = -(1 / 2 : ℂ) ∧
      (ε : ℂ) * (deriv (fun Y₃ ↦ scaledTubularPullback r z δ A ξ Y₃) 0 -
          ((deriv z ξ / r ξ : ℝ) : ℂ) * scaledTubularPullback r z δ A ξ 0) = -1 ∧
      (ε * δ : ℂ) *
          meridianOpB (fun _ ↦ (interfaceNormal r z ξ).1) (fun _ ↦ (interfaceNormal r z ξ).2)
            A (r ξ, z ξ) ≠
        (ε : ℂ) * (deriv (fun Y₃ ↦ scaledTubularPullback r z δ A ξ Y₃) 0 -
          ((deriv z ξ / r ξ : ℝ) : ℂ) * scaledTubularPullback r z δ A ξ 0) := by
  dsimp only
  set r := cylinderInterfaceR 1
  set z := cylinderInterfaceZ
  set A : ℝ × ℝ → ℂ := fun _ ↦ 1
  have hcurv := isLocalArcLengthCurve_cylinder zero_lt_one
  have hAcd : ContDiff ℝ (⊤ : ℕ∞) A := contDiff_const
  have hz' : deriv z 0 = 1 := by rw [show z = (fun s : ℝ ↦ s) from rfl, deriv_id'']
  have hd0 : deriv (fun Y₃ : ℝ ↦ scaledTubularPullback r z (1 / 2) A 0 Y₃) 0 = 0 := by
    simp [A, deriv_const]
  have hr0 : r 0 = 1 := cylinderInterfaceR_def 1 0
  have hA0 : scaledTubularPullback r z (1 / 2) A 0 0 = 1 := rfl
  have hB := eps_mul_delta_mul_meridianOpB_eq (r := r) (z := z) (ε := 1) (δ := 1 / 2)
    (A := A) (ξ := 0) (hAcd.differentiable (by simp) _) one_ne_zero (by norm_num)
  have hlhs : ((1 : ℝ) * (1 / 2 : ℝ) : ℂ) *
      meridianOpB (fun _ ↦ (interfaceNormal r z 0).1) (fun _ ↦ (interfaceNormal r z 0).2)
        A (r 0, z 0) = -(1 / 2 : ℂ) := by
    rw [hB, hd0, hz', hr0, hA0]; norm_num
  have hrhs : ((1 : ℝ) : ℂ) * (deriv (fun Y₃ : ℝ ↦ scaledTubularPullback r z (1 / 2) A 0 Y₃) 0 -
      ((deriv z 0 / r 0 : ℝ) : ℂ) * scaledTubularPullback r z (1 / 2) A 0 0) = -1 := by
    rw [hd0, hz', hr0, hA0]; norm_num
  have hne : (-(1 / 2 : ℂ)) ≠ (-1 : ℂ) := by norm_num
  exact ⟨hcurv, hAcd, hlhs, hrhs, fun h ↦ hne (hlhs.symm.trans (h.trans hrhs))⟩

end TubularOpB

/-! ### Exact Tubular Change of Variables for $\mathrm{D}$ -/

section TubularOpD

private lemma hasDerivAt_second_comp_curve {A : ℝ × ℝ → ℂ} {γ : ℝ → ℝ × ℝ} {t u₁ u₂ a₁ a₂ : ℝ}
    (hA : ContDiffAt ℝ 2 A (γ t)) (hγ_cd : ContDiff ℝ 2 γ)
    (hγ1 : HasDerivAt γ (u₁, u₂) t) (hγ2 : HasDerivAt (deriv γ) (a₁, a₂) t) :
    deriv (fun s ↦ deriv (fun τ ↦ A (γ τ)) s) t =
      ((u₁ ^ 2 : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ A) (γ t) (1, 0) (1, 0) +
        ((2 * u₁ * u₂ : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ A) (γ t) (1, 0) (0, 1) +
        ((u₂ ^ 2 : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ A) (γ t) (0, 1) (0, 1) +
        fderiv ℝ A (γ t) (a₁, a₂) := by
  have hev : (fun s ↦ deriv (fun τ ↦ A (γ τ)) s) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ A (γ s) (deriv γ s) := by
    filter_upwards [hγ1.continuousAt.eventually (hA.eventually (by simp))] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      (hγ_cd.differentiable (by simp) s).hasDerivAt).deriv
  have hDf_diff : DifferentiableAt ℝ (fderiv ℝ A) (γ t) :=
    (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ A) (γ t) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ A) (γ t) (1, 0) (0, 1) :=
    (hA.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hcomp_df : HasDerivAt (fun s ↦ fderiv ℝ A (γ s))
      (fderiv ℝ (fderiv ℝ A) (γ t) (u₁, u₂)) t :=
    hDf_diff.hasFDerivAt.comp_hasDerivAt t hγ1
  have hprod_d : deriv (fun s ↦ fderiv ℝ A (γ s) (deriv γ s)) t =
      fderiv ℝ (fderiv ℝ A) (γ t) (u₁, u₂) (u₁, u₂) + fderiv ℝ A (γ t) (a₁, a₂) := by
    simpa [hγ1.deriv] using (hcomp_df.clm_apply hγ2).deriv
  rw [hev.deriv_eq, hprod_d,
    show (u₁, u₂) = u₁ • ((1 : ℝ), (0 : ℝ)) + u₂ • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, map_smul]
  simp only [add_apply, smul_apply, map_add, map_smul, hsymm, Complex.real_smul]
  push_cast; ring

private lemma hasDerivAt_tubularMap_fst {r z : ℝ → ℝ} (hr : ContDiff ℝ 2 r) (hz : ContDiff ℝ 2 z)
    (hunit : ∀ s : ℝ, deriv r s ^ 2 + deriv z s ^ 2 = 1) (ξ h : ℝ) :
    HasDerivAt (fun t ↦ tubularMap r z (t, h))
      ((1 - h * interfaceCurvature r z ξ) * deriv r ξ,
        (1 - h * interfaceCurvature r z ξ) * deriv z ξ) ξ := by
  have hr1 : HasDerivAt r (deriv r ξ) ξ := (hr.differentiable (by simp) ξ).hasDerivAt
  have hz1 : HasDerivAt z (deriv z ξ) ξ := (hz.differentiable (by simp) ξ).hasDerivAt
  have hdr : HasDerivAt (deriv r) (deriv (deriv r) ξ) ξ :=
    ((ContDiff.deriv' (n := 1) hr).differentiable (by simp) ξ).hasDerivAt
  have hdz : HasDerivAt (deriv z) (deriv (deriv z) ξ) ξ :=
    ((ContDiff.deriv' (n := 1) hz).differentiable (by simp) ξ).hasDerivAt
  have hd1 : HasDerivAt (fun t : ℝ ↦ r t - h * deriv z t)
      ((1 - h * interfaceCurvature r z ξ) * deriv r ξ) ξ := by
    refine (hr1.sub (hdz.const_mul h)).congr_deriv ?_
    rw [deriv_deriv_z_eq hr hz hunit ξ]; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ z t + h * deriv r t)
      ((1 - h * interfaceCurvature r z ξ) * deriv z ξ) ξ := by
    refine (hz1.add (hdr.const_mul h)).congr_deriv ?_
    rw [deriv_deriv_r_eq hr hz hunit ξ]; ring
  exact hd1.prodMk hd2

private lemma hasDerivAt_deriv_tubularMap_fst {r z : ℝ → ℝ}
    (hr : ContDiff ℝ 3 r) (hz : ContDiff ℝ 3 z)
    (hunit : ∀ s : ℝ, deriv r s ^ 2 + deriv z s ^ 2 = 1) (ξ h : ℝ) :
    HasDerivAt (deriv (fun t ↦ tubularMap r z (t, h)))
      (-h * deriv (interfaceCurvature r z) ξ * deriv r ξ -
          (1 - h * interfaceCurvature r z ξ) * interfaceCurvature r z ξ * deriv z ξ,
        -h * deriv (interfaceCurvature r z) ξ * deriv z ξ +
          (1 - h * interfaceCurvature r z ξ) * interfaceCurvature r z ξ * deriv r ξ) ξ := by
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hz2 : ContDiff ℝ 2 z := hz.of_le (by norm_num)
  have hfun : deriv (fun t ↦ tubularMap r z (t, h)) = fun t ↦
      ((1 - h * interfaceCurvature r z t) * deriv r t,
        (1 - h * interfaceCurvature r z t) * deriv z t) :=
    funext fun t ↦ (hasDerivAt_tubularMap_fst hr2 hz2 hunit t h).deriv
  have hdr_cd : ContDiff ℝ 2 (deriv r) := ContDiff.deriv' (n := 2) hr
  have hdz_cd : ContDiff ℝ 2 (deriv z) := ContDiff.deriv' (n := 2) hz
  have hk_cd : ContDiff ℝ 1 (interfaceCurvature r z) :=
    ((hdr_cd.of_le (by norm_num)).mul (ContDiff.deriv' (n := 1) hdz_cd)).sub
      ((hdz_cd.of_le (by norm_num)).mul (ContDiff.deriv' (n := 1) hdr_cd))
  have hJ_d : HasDerivAt (fun t ↦ 1 - h * interfaceCurvature r z t)
      (-h * deriv (interfaceCurvature r z) ξ) ξ := by
    convert (hasDerivAt_const ξ (1 : ℝ)).sub
      ((hk_cd.differentiable one_ne_zero ξ).hasDerivAt.const_mul h) using 1; ring
  have hdr_d : HasDerivAt (deriv r) (-interfaceCurvature r z ξ * deriv z ξ) ξ := by
    rw [← deriv_deriv_r_eq hr2 hz2 hunit ξ]; exact (hdr_cd.differentiable (by simp) ξ).hasDerivAt
  have hdz_d : HasDerivAt (deriv z) (interfaceCurvature r z ξ * deriv r ξ) ξ := by
    rw [← deriv_deriv_z_eq hr2 hz2 hunit ξ]; exact (hdz_cd.differentiable (by simp) ξ).hasDerivAt
  rw [hfun]
  exact ((hJ_d.mul hdr_d).congr_deriv (by ring)).prodMk ((hJ_d.mul hdz_d).congr_deriv (by ring))

private lemma contDiff_tubularMap_snd (r z : ℝ → ℝ) (ξ : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ tubularMap r z (ξ, t)) := by
  have h1 : ContDiff ℝ 2 (fun t : ℝ ↦ r ξ - t * deriv z ξ) :=
    contDiff_const.sub (contDiff_id.mul contDiff_const)
  have h2 : ContDiff ℝ 2 (fun t : ℝ ↦ z ξ + t * deriv r ξ) :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  exact h1.prodMk h2

/-- Exact unscaled tubular coordinate formula for the meridian operator $\mathrm{D}$
(`Appendix A.1`, `main.tex:591--606`) on any $C^3$ unit-speed interface curve $(r, z)$ and $C^2$
meridian field $A$ at $(\xi, h)$ with $J = 1 - h k(\xi) \ne 0$ and
$R = r(\xi) - h z'(\xi) \ne 0$. -/
theorem meridianOpD_tubularMap {r z : ℝ → ℝ} {A : ℝ × ℝ → ℂ} {ξ h : ℝ}
    (hr : ContDiff ℝ 3 r) (hz : ContDiff ℝ 3 z)
    (hunit : ∀ s : ℝ, deriv r s ^ 2 + deriv z s ^ 2 = 1)
    (hA : ContDiffAt ℝ 2 A (tubularMap r z (ξ, h)))
    (hJ : 1 - h * interfaceCurvature r z ξ ≠ 0)
    (hR : r ξ - h * deriv z ξ ≠ 0) :
    let k := interfaceCurvature r z ξ
    let k' := deriv (interfaceCurvature r z) ξ
    let J := 1 - h * k
    let R := r ξ - h * deriv z ξ
    let w := tubularPullback r z A
    meridianOpD A (tubularMap r z (ξ, h)) =
      deriv (fun s ↦ deriv (fun t ↦ w (ξ, t)) s) h -
        (((k / J + deriv z ξ / R : ℝ) : ℂ)) * deriv (fun t ↦ w (ξ, t)) h +
        (((1 / J ^ 2 : ℝ) : ℂ)) * deriv (fun s ↦ deriv (fun t ↦ w (t, h)) s) ξ +
        (((h * k' / J ^ 3 + deriv r ξ / (R * J) : ℝ) : ℂ)) * deriv (fun t ↦ w (t, h)) ξ -
        (((1 / R ^ 2 : ℝ) : ℂ)) * w (ξ, h) := by
  dsimp only
  set p := tubularMap r z (ξ, h)
  set k := interfaceCurvature r z ξ
  set k' := deriv (interfaceCurvature r z) ξ
  set J := 1 - h * k
  set R := r ξ - h * deriv z ξ
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hz2 : ContDiff ℝ 2 z := hz.of_le (by norm_num)
  have hA1 : DifferentiableAt ℝ A p := hA.differentiableAt (by norm_num)
  have huC : ((deriv r ξ : ℝ) : ℂ) ^ 2 + ((deriv z ξ : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast hunit ξ
  have hJC : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hArr : deriv (fun r ↦ deriv (fun ρ ↦ A (ρ, p.2)) r) p.1 =
      fderiv ℝ (fderiv ℝ A) p (1, 0) (1, 0) := by
    let γ : ℝ → ℝ × ℝ := fun ρ ↦ (ρ, p.2)
    have hγ1 : ∀ s, HasDerivAt γ (1, 0) s :=
      fun s ↦ (hasDerivAt_id s).prodMk (hasDerivAt_const s p.2)
    have hγ2 : HasDerivAt (deriv γ) (0, 0) p.1 := by
      rw [show deriv γ = fun _ ↦ ((1 : ℝ), (0 : ℝ)) from funext fun s ↦ (hγ1 s).deriv]
      exact hasDerivAt_const p.1 _
    have h2 := hasDerivAt_second_comp_curve (γ := γ) (t := p.1) (by simpa [γ] using hA)
      (contDiff_id.prodMk contDiff_const) (hγ1 p.1) hγ2
    have h0 : fderiv ℝ A (γ p.1) (0, 0) = 0 := map_zero (fderiv ℝ A (γ p.1))
    rw [h0, add_zero] at h2
    simpa [γ] using h2
  have hAzz : deriv (fun z ↦ deriv (fun ζ ↦ A (p.1, ζ)) z) p.2 =
      fderiv ℝ (fderiv ℝ A) p (0, 1) (0, 1) := by
    let γ : ℝ → ℝ × ℝ := fun ζ ↦ (p.1, ζ)
    have hγ1 : ∀ s, HasDerivAt γ (0, 1) s :=
      fun s ↦ (hasDerivAt_const s p.1).prodMk (hasDerivAt_id s)
    have hγ2 : HasDerivAt (deriv γ) (0, 0) p.2 := by
      rw [show deriv γ = fun _ ↦ ((0 : ℝ), (1 : ℝ)) from funext fun s ↦ (hγ1 s).deriv]
      exact hasDerivAt_const p.2 _
    have h2 := hasDerivAt_second_comp_curve (γ := γ) (t := p.2) (by simpa [γ] using hA)
      (contDiff_const.prodMk contDiff_id) (hγ1 p.2) hγ2
    have h0 : fderiv ℝ A (γ p.2) (0, 0) = 0 := map_zero (fderiv ℝ A (γ p.2))
    rw [h0, add_zero] at h2
    simpa [γ] using h2
  have hwh : deriv (fun t ↦ tubularPullback r z A (ξ, t)) h =
      ((-deriv z ξ : ℝ) : ℂ) * meridianPartialR A p +
        ((deriv r ξ : ℝ) : ℂ) * meridianPartialZ A p := by
    change deriv (fun t ↦ A (tubularMap r z (ξ, t))) h = _
    have hd := (hasDerivAt_comp_curve (γ := fun t ↦ tubularMap r z (ξ, t)) hA1
      (hasDerivAt_tubularMap_snd r z ξ h)).deriv
    exact hd
  have hwξ : deriv (fun t ↦ tubularPullback r z A (t, h)) ξ =
      ((J * deriv r ξ : ℝ) : ℂ) * meridianPartialR A p +
        ((J * deriv z ξ : ℝ) : ℂ) * meridianPartialZ A p :=
    (hasDerivAt_comp_curve (γ := fun t ↦ tubularMap r z (t, h)) hA1
      (hasDerivAt_tubularMap_fst hr2 hz2 hunit ξ h)).deriv
  have hγh2 : HasDerivAt (deriv (fun t ↦ tubularMap r z (ξ, t))) (0, 0) h := by
    rw [show deriv (fun t ↦ tubularMap r z (ξ, t)) = fun _ ↦ (-deriv z ξ, deriv r ξ) from
      funext fun s ↦ (hasDerivAt_tubularMap_snd r z ξ s).deriv]
    exact hasDerivAt_const h _
  have hwhh : deriv (fun s ↦ deriv (fun t ↦ tubularPullback r z A (ξ, t)) s) h =
      (((-deriv z ξ) ^ 2 : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ A) p (1, 0) (1, 0) +
        ((2 * (-deriv z ξ) * deriv r ξ : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ A) p (1, 0) (0, 1) +
        ((deriv r ξ ^ 2 : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ A) p (0, 1) (0, 1) := by
    have h2 := hasDerivAt_second_comp_curve (γ := fun t ↦ tubularMap r z (ξ, t)) hA
      (contDiff_tubularMap_snd r z ξ) (hasDerivAt_tubularMap_snd r z ξ h) hγh2
    have h0 : fderiv ℝ A (tubularMap r z (ξ, h)) (0, 0) = 0 :=
      map_zero (fderiv ℝ A (tubularMap r z (ξ, h)))
    rw [h0, add_zero] at h2
    exact h2
  have hγξ_cd : ContDiff ℝ 2 (fun t : ℝ ↦ tubularMap r z (t, h)) :=
    (hr2.sub (contDiff_const.mul (ContDiff.deriv' (n := 2) hz))).prodMk
      (hz2.add (contDiff_const.mul (ContDiff.deriv' (n := 2) hr)))
  have hwξξ : deriv (fun s ↦ deriv (fun t ↦ tubularPullback r z A (t, h)) s) ξ =
      (((J * deriv r ξ) ^ 2 : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ A) p (1, 0) (1, 0) +
        ((2 * (J * deriv r ξ) * (J * deriv z ξ) : ℝ) : ℂ) *
          fderiv ℝ (fderiv ℝ A) p (1, 0) (0, 1) +
        (((J * deriv z ξ) ^ 2 : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ A) p (0, 1) (0, 1) +
        ((-h * k' * deriv r ξ - J * k * deriv z ξ : ℝ) : ℂ) * meridianPartialR A p +
        ((-h * k' * deriv z ξ + J * k * deriv r ξ : ℝ) : ℂ) * meridianPartialZ A p := by
    have h2 := hasDerivAt_second_comp_curve (γ := fun t ↦ tubularMap r z (t, h)) hA hγξ_cd
      (hasDerivAt_tubularMap_fst hr2 hz2 hunit ξ h)
      (hasDerivAt_deriv_tubularMap_fst hr hz hunit ξ h)
    rw [fderiv_prod_eq hA1] at h2
    exact h2.trans (by dsimp only [J, k, k']; push_cast; ring)
  rw [meridianOpD_def, hArr, hAzz, hwh, hwξ, hwhh, hwξξ, tubularPullback_apply, show p.1 =
    R from rfl]
  push_cast; field_simp [hJC, hRC]
  linear_combination
    (-((fderiv ℝ (fderiv ℝ A) p (1, 0) (1, 0) + fderiv ℝ (fderiv ℝ A) p (0, 1) (0, 1)) *
        ((R : ℂ) ^ 2 * (J : ℂ) ^ 2) +
      meridianPartialR A p * ((R : ℂ) * (J : ℂ) ^ 2))) * huC

/-- Exact $O(\delta^2)$ remainder operator `R_δ` in the scaled tubular expansion
$\delta^2 \mathrm{D} = C_0 + \delta C_1 + \delta^2 R_\delta$ (`Appendix A.1`,
`main.tex:593--605`). -/
noncomputable def tubularRemainderOp (r z : ℝ → ℝ) (δ : ℝ) (v : ℝ → ℝ → ℂ)
    (ξ Y₃ : ℝ) : ℂ :=
  -(((Y₃ * interfaceCurvature r z ξ ^ 2 / (1 - δ * Y₃ * interfaceCurvature r z ξ) +
      Y₃ * deriv z ξ ^ 2 / (r ξ * (r ξ - δ * Y₃ * deriv z ξ)) : ℝ) : ℂ)) *
      deriv (fun s ↦ v ξ s) Y₃ +
    (((1 / (1 - δ * Y₃ * interfaceCurvature r z ξ) ^ 2 : ℝ) : ℂ)) *
      deriv (fun s ↦ deriv (fun t ↦ v t Y₃) s) ξ +
    (((δ * Y₃ * deriv (interfaceCurvature r z) ξ /
          (1 - δ * Y₃ * interfaceCurvature r z ξ) ^ 3 +
      deriv r ξ / ((r ξ - δ * Y₃ * deriv z ξ) *
          (1 - δ * Y₃ * interfaceCurvature r z ξ)) : ℝ) : ℂ)) *
      deriv (fun t ↦ v t Y₃) ξ -
    (((1 / (r ξ - δ * Y₃ * deriv z ξ) ^ 2 : ℝ) : ℂ)) * v ξ Y₃

lemma tubularRemainderOp_def (r z : ℝ → ℝ) (δ : ℝ) (v : ℝ → ℝ → ℂ) (ξ Y₃ : ℝ) :
    tubularRemainderOp r z δ v ξ Y₃ =
      -(((Y₃ * interfaceCurvature r z ξ ^ 2 / (1 - δ * Y₃ * interfaceCurvature r z ξ) +
          Y₃ * deriv z ξ ^ 2 / (r ξ * (r ξ - δ * Y₃ * deriv z ξ)) : ℝ) : ℂ)) *
          deriv (fun s ↦ v ξ s) Y₃ +
        (((1 / (1 - δ * Y₃ * interfaceCurvature r z ξ) ^ 2 : ℝ) : ℂ)) *
          deriv (fun s ↦ deriv (fun t ↦ v t Y₃) s) ξ +
        (((δ * Y₃ * deriv (interfaceCurvature r z) ξ /
              (1 - δ * Y₃ * interfaceCurvature r z ξ) ^ 3 +
          deriv r ξ / ((r ξ - δ * Y₃ * deriv z ξ) *
              (1 - δ * Y₃ * interfaceCurvature r z ξ)) : ℝ) : ℂ)) *
          deriv (fun t ↦ v t Y₃) ξ -
        (((1 / (r ξ - δ * Y₃ * deriv z ξ) ^ 2 : ℝ) : ℂ)) * v ξ Y₃ := rfl

@[grind =]
lemma tubularRemainderOp_apply (r z : ℝ → ℝ) (δ : ℝ) (v : ℝ → ℝ → ℂ) (ξ Y₃ : ℝ) :
    tubularRemainderOp r z δ v ξ Y₃ =
      -(((Y₃ * interfaceCurvature r z ξ ^ 2 / (1 - δ * Y₃ * interfaceCurvature r z ξ) +
          Y₃ * deriv z ξ ^ 2 / (r ξ * (r ξ - δ * Y₃ * deriv z ξ)) : ℝ) : ℂ)) *
          deriv (fun s ↦ v ξ s) Y₃ +
        (((1 / (1 - δ * Y₃ * interfaceCurvature r z ξ) ^ 2 : ℝ) : ℂ)) *
          deriv (fun s ↦ deriv (fun t ↦ v t Y₃) s) ξ +
        (((δ * Y₃ * deriv (interfaceCurvature r z) ξ /
              (1 - δ * Y₃ * interfaceCurvature r z ξ) ^ 3 +
          deriv r ξ / ((r ξ - δ * Y₃ * deriv z ξ) *
              (1 - δ * Y₃ * interfaceCurvature r z ξ)) : ℝ) : ℂ)) *
          deriv (fun t ↦ v t Y₃) ξ -
        (((1 / (r ξ - δ * Y₃ * deriv z ξ) ^ 2 : ℝ) : ℂ)) * v ξ Y₃ := rfl

/-- Exact scaled tubular operator expansion (`Appendix A.1`, `main.tex:593--605`):
$$\delta^2\,\mathrm{D} A(\Psi(\xi, \delta Y_3)) = C_0 v_\delta(\xi, Y_3) +
\delta\, C_1\bigl(k(\xi) + \tfrac{z'(\xi)}{r(\xi)}\bigr) v_\delta(\xi, Y_3) +
\delta^2\, R_\delta v_\delta(\xi, Y_3).$$ -/
theorem delta_sq_mul_meridianOpD_scaledTubular {r z : ℝ → ℝ} {δ : ℝ} {A : ℝ × ℝ → ℂ} {ξ Y₃ : ℝ}
    (hr : ContDiff ℝ 3 r) (hz : ContDiff ℝ 3 z)
    (hunit : ∀ s : ℝ, deriv r s ^ 2 + deriv z s ^ 2 = 1)
    (hδ : δ ≠ 0)
    (hJ : 1 - δ * Y₃ * interfaceCurvature r z ξ ≠ 0)
    (hR : r ξ - δ * Y₃ * deriv z ξ ≠ 0)
    (hrξ : r ξ ≠ 0)
    (hA : ContDiffAt ℝ 2 A (tubularMap r z (ξ, δ * Y₃))) :
    let v := scaledTubularPullback r z δ A
    ((δ ^ 2 : ℝ) : ℂ) * meridianOpD A (tubularMap r z (ξ, δ * Y₃)) =
      asympOpC0 (v ξ) Y₃ +
        (δ : ℂ) * asympOpC1 (interfaceCurvature r z ξ + deriv z ξ / r ξ) (v ξ) Y₃ +
        ((δ ^ 2 : ℝ) : ℂ) * tubularRemainderOp r z δ v ξ Y₃ := by
  dsimp only
  set f : ℝ → ℂ := fun t ↦ A (tubularMap r z (ξ, t))
  set v := scaledTubularPullback r z δ A
  have hf_cd : ContDiffAt ℝ 2 f (δ * Y₃) :=
    hA.comp (δ * Y₃) (contDiff_tubularMap_snd r z ξ).contDiffAt
  have hv_eq : v ξ = fun s : ℝ ↦ f (δ * s) := funext fun s ↦ scaledTubularPullback_apply ..
  have hlin : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ δ * τ) δ s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul δ
  have hdv1 : deriv (v ξ) Y₃ = (δ : ℂ) * deriv f (δ * Y₃) := by
    have hf_at : HasDerivAt f (deriv f (δ * Y₃)) (δ * Y₃) :=
      (hf_cd.differentiableAt (by norm_num)).hasDerivAt
    have hc : HasDerivAt (fun s : ℝ ↦ f (δ * s)) (δ • deriv f (δ * Y₃)) Y₃ :=
      hf_at.hasFDerivAt.comp_hasDerivAt Y₃ (hlin Y₃)
    rw [Complex.real_smul] at hc
    rw [hv_eq, hc.deriv]
  have hdv2 : deriv (deriv (v ξ)) Y₃ = ((δ ^ 2 : ℝ) : ℂ) * deriv (deriv f) (δ * Y₃) := by
    have hev : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ f (δ * t)) s) =ᶠ[𝓝 Y₃]
        fun s ↦ (δ : ℂ) * deriv f (δ * s) := by
      filter_upwards [(hlin Y₃).continuousAt.eventually (hf_cd.eventually (by simp))] with s hs
      have hs_at : HasDerivAt f (deriv f (δ * s)) (δ * s) :=
        (hs.differentiableAt (by norm_num)).hasDerivAt
      have h1 : HasDerivAt (fun t : ℝ ↦ f (δ * t)) (δ • deriv f (δ * s)) s :=
        hs_at.hasFDerivAt.comp_hasDerivAt s (hlin s)
      rw [Complex.real_smul] at h1
      exact h1.deriv
    have hdf_diff : DifferentiableAt ℝ (deriv f) (δ * Y₃) :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).differentiableAt.comp (δ * Y₃)
        ((hf_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have hcomp2 : HasDerivAt (fun s : ℝ ↦ (δ : ℂ) * deriv f (δ * s))
        ((δ : ℂ) * ((δ : ℂ) * deriv (deriv f) (δ * Y₃))) Y₃ := by
      have hdf_at : HasDerivAt (deriv f) (deriv (deriv f) (δ * Y₃)) (δ * Y₃) :=
        hdf_diff.hasDerivAt
      have h1 : HasDerivAt (fun s : ℝ ↦ deriv f (δ * s)) (δ • deriv (deriv f) (δ * Y₃)) Y₃ :=
        hdf_at.hasFDerivAt.comp_hasDerivAt Y₃ (hlin Y₃)
      rw [Complex.real_smul] at h1
      exact h1.const_mul (δ : ℂ)
    rw [hv_eq, hev.deriv_eq, hcomp2.deriv]
    push_cast; ring
  have hD := meridianOpD_tubularMap hr hz hunit hA hJ hR
  dsimp only at hD
  set k := interfaceCurvature r z ξ
  set J := 1 - δ * Y₃ * k
  set R := r ξ - δ * Y₃ * deriv z ξ
  have hk_split : (k / J : ℝ) = k + δ * Y₃ * k ^ 2 / J := by
    field_simp [hJ]; dsimp only [J]; ring
  have hz_split : (deriv z ξ / R : ℝ) = deriv z ξ / r ξ + δ * Y₃ * deriv z ξ ^ 2 / (r ξ * R) := by
    field_simp [hrξ, hR]; dsimp only [R]; ring
  rw [show (fun t ↦ tubularPullback r z A (ξ, t)) = f from rfl,
    show (fun t ↦ tubularPullback r z A (t, δ * Y₃)) = fun t ↦ v t Y₃ from rfl,
    tubularPullback_apply] at hD
  rw [hD, asympOpC0_def, asympOpC1_def, tubularRemainderOp_def, hdv2, hdv1, hk_split, hz_split,
    ← scaledTubularPullback_apply r z δ A ξ Y₃]
  dsimp only [J, R, k]; push_cast; have _ := hδ; ring

/-- Scaled conductor PDE in stretched tubular coordinates (`Appendix A.2`, repairing the sign of
$\delta C_1$ in `Eq. (29)`, `main.tex:621`). -/
theorem scaled_conductor_pde_tubular {r z : ℝ → ℝ} {δ : ℝ} {A : ℝ × ℝ → ℂ} {ξ Y₃ : ℝ}
    (hr : ContDiff ℝ 3 r) (hz : ContDiff ℝ 3 z)
    (hunit : ∀ s : ℝ, deriv r s ^ 2 + deriv z s ^ 2 = 1)
    (hδ : δ ≠ 0)
    (hJ : 1 - δ * Y₃ * interfaceCurvature r z ξ ≠ 0)
    (hR : r ξ - δ * Y₃ * deriv z ξ ≠ 0)
    (hrξ : r ξ ≠ 0)
    (hA : ContDiffAt ℝ 2 A (tubularMap r z (ξ, δ * Y₃)))
    (hpde : meridianOpD A (tubularMap r z (ξ, δ * Y₃)) -
      2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ) * A (tubularMap r z (ξ, δ * Y₃)) = 0) :
    let v := scaledTubularPullback r z δ A
    (deriv (deriv (v ξ)) Y₃ - (1 / alphaHat) ^ 2 * v ξ Y₃) +
      (δ : ℂ) * asympOpC1 (interfaceCurvature r z ξ + deriv z ξ / r ξ) (v ξ) Y₃ +
      ((δ ^ 2 : ℝ) : ℂ) * tubularRemainderOp r z δ v ξ Y₃ = 0 := by
  dsimp only
  have hD := delta_sq_mul_meridianOpD_scaledTubular hr hz hunit hδ hJ hR hrξ hA
  have hmul : ((δ ^ 2 : ℝ) : ℂ) *
      (meridianOpD A (tubularMap r z (ξ, δ * Y₃)) -
        2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ) * A (tubularMap r z (ξ, δ * Y₃))) = 0 := by
    rw [hpde, mul_zero]
  have hcancel : ((δ ^ 2 : ℝ) : ℂ) * (2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ) *
      A (tubularMap r z (ξ, δ * Y₃))) =
      (1 / alphaHat) ^ 2 * scaledTubularPullback r z δ A ξ Y₃ := by
    rw [one_div_alphaHat_sq, scaledTubularPullback_apply]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hδ]
  rw [mul_sub, hD, asympOpC0_def, hcancel] at hmul
  linear_combination hmul

end TubularOpD

/-! ### Exact Cylindrical Boundary-Layer Validation of $\mathfrak{A}_0$ and $\mathfrak{A}_1$ -/

section CylindricalBoundaryLayerValidation

private noncomputable def hankelBesselOneFactor (w : ℂ) (t : ℝ) : ℂ :=
  ((2 * (Real.pi : ℂ) * ((t : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
    Complex.exp (-((t : ℂ) * w)) * Complex.besselI 1 ((t : ℂ) * w)

private lemma besselI_one_inner_decomp {ω σ μ₀ R₁ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (Y₃ : ℝ) :
    let w₀ := baseRayParam ω σ μ₀ R₁
    let c := deltaZero ω σ μ₀ * Y₃ / R₁
    0 < w₀.re ∧
      Tendsto (fun μ_r : ℝ ↦ 1 - c / Real.sqrt μ_r) atTop (𝓝 1) ∧
      Tendsto (fun μ_r : ℝ ↦ hankelBesselOneFactor w₀ (Real.sqrt μ_r)) atTop (𝓝 1) ∧
      Tendsto (fun μ_r : ℝ ↦
        hankelBesselOneFactor w₀ (Real.sqrt μ_r - c) / hankelBesselOneFactor w₀ (Real.sqrt μ_r))
        atTop (𝓝 1) ∧
      (fun μ_r : ℝ ↦
        Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * ((R₁ - skinDepth ω σ μ_r μ₀ * Y₃ : ℝ) : ℂ)) /
          Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))) =ᶠ[atTop]
      fun μ_r : ℝ ↦
        ((Real.sqrt (Real.sqrt μ_r) / Real.sqrt (Real.sqrt μ_r - c) : ℝ) : ℂ) *
          Complex.exp (-(Y₃ : ℂ) / alphaHat) *
          (hankelBesselOneFactor w₀ (Real.sqrt μ_r - c) /
            hankelBesselOneFactor w₀ (Real.sqrt μ_r)) := by
  intro w₀ c
  have hw₀ : 0 < w₀.re := by
    simp only [w₀, baseRayParam_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      exp_I_mul_pi_div_four, zero_mul, sub_zero]
    have h1 : 0 < ((1 + Complex.I) / (Real.sqrt 2 : ℂ)).re := by rw [Complex.div_ofReal_re]; simp
    positivity
  have h1sub : Tendsto (fun μ_r : ℝ ↦ 1 - c / Real.sqrt μ_r) atTop (𝓝 1) := by
    have h0 : Tendsto (fun μ_r : ℝ ↦ 1 - c * (Real.sqrt μ_r)⁻¹) atTop (𝓝 (1 - c * 0)) :=
      tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul c)
    rw [mul_zero, sub_zero] at h0
    simpa [div_eq_mul_inv] using h0
  have hf_lim : Tendsto (hankelBesselOneFactor w₀) atTop (𝓝 1) := by
    have hinv : Tendsto (fun t : ℝ ↦ ((t : ℂ))⁻¹) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_inv_atTop_zero.congr' ?_)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have hprod := hinv.mul
      (Complex.tendsto_mul_cpow_half_mul_cexp_neg_mul_besselI_sub_one (ν := 1) hw₀)
    rw [zero_mul] at hprod
    have hsub : Tendsto (fun t : ℝ ↦ hankelBesselOneFactor w₀ t - 1) atTop (𝓝 0) := by
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [hankelBesselOneFactor]
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hb1 : Complex.besselI 1 ((t : ℂ) * w₀) =
          Complex.besselI ((1 : ℝ) : ℂ) ((t : ℂ) * w₀) := by
        rw [Complex.ofReal_one]
      rw [← hb1, ← mul_assoc, inv_mul_cancel₀ htC, one_mul]
    have h1 := hsub.add (tendsto_const_nhds (x := (1 : ℂ)))
    rw [zero_add] at h1
    simpa using h1
  have hf_s : Tendsto (fun μ_r : ℝ ↦ hankelBesselOneFactor w₀ (Real.sqrt μ_r)) atTop (𝓝 1) :=
    hf_lim.comp Real.tendsto_sqrt_atTop
  have hfratio : Tendsto (fun μ_r : ℝ ↦
      hankelBesselOneFactor w₀ (Real.sqrt μ_r - c) / hankelBesselOneFactor w₀ (Real.sqrt μ_r))
      atTop (𝓝 1) := by
    have hshift0 : Tendsto (fun μ_r : ℝ ↦ Real.sqrt μ_r - c) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-c) Real.tendsto_sqrt_atTop).congr
        fun μ_r ↦ (sub_eq_add_neg (Real.sqrt μ_r) c).symm
    have hdiv := (hf_lim.comp hshift0).div hf_s one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine ⟨hw₀, h1sub, hf_s, hfratio, ?_⟩
  have h2πw : (2 * (Real.pi : ℂ) * w₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      fun h ↦ by simp [h] at hw₀
  have hC0 : (2 * (Real.pi : ℂ) * w₀) ^ ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h2πw]; exact Complex.exp_ne_zero _
  have hbessel : ∀ {t : ℝ}, 0 < t → Complex.besselI 1 ((t : ℂ) * w₀) =
      hankelBesselOneFactor w₀ t * Complex.exp ((t : ℂ) * w₀) /
        ((Real.sqrt t : ℂ) * (2 * (Real.pi : ℂ) * w₀) ^ ((1 / 2 : ℝ) : ℂ)) := fun {t} ht ↦ by
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hsr : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
    have hpow : (2 * (Real.pi : ℂ) * ((t : ℂ) * w₀)) ^ ((1 / 2 : ℝ) : ℂ) =
        (Real.sqrt t : ℂ) * (2 * (Real.pi : ℂ) * w₀) ^ ((1 / 2 : ℝ) : ℂ) := by
      rw [show 2 * (Real.pi : ℂ) * ((t : ℂ) * w₀) = (t : ℂ) * (2 * (Real.pi : ℂ) * w₀) by ring,
        Complex.cpow_def_of_ne_zero (mul_ne_zero htC h2πw), Complex.cpow_def_of_ne_zero h2πw,
        Complex.log_ofReal_mul ht h2πw, add_mul, Complex.exp_add, Real.sqrt_eq_rpow,
        Complex.ofReal_cpow ht.le, Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht.le]
    have hexp : Complex.exp (-((t : ℂ) * w₀)) * Complex.exp ((t : ℂ) * w₀) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [hankelBesselOneFactor, hpow, eq_div_iff (mul_ne_zero hsr hC0)]
    calc Complex.besselI 1 ((t : ℂ) * w₀) *
          ((Real.sqrt t : ℂ) * (2 * (Real.pi : ℂ) * w₀) ^ ((1 / 2 : ℝ) : ℂ))
        = Complex.besselI 1 ((t : ℂ) * w₀) *
            ((Real.sqrt t : ℂ) * (2 * (Real.pi : ℂ) * w₀) ^ ((1 / 2 : ℝ) : ℂ)) *
            (Complex.exp (-((t : ℂ) * w₀)) * Complex.exp ((t : ℂ) * w₀)) := by
          rw [hexp, mul_one]
      _ = (Real.sqrt t : ℂ) * (2 * (Real.pi : ℂ) * w₀) ^ ((1 / 2 : ℝ) : ℂ) *
            Complex.exp (-((t : ℂ) * w₀)) * Complex.besselI 1 ((t : ℂ) * w₀) *
            Complex.exp ((t : ℂ) * w₀) := by ring
  have hcw₀ : ((c : ℂ) * w₀) = (Y₃ : ℂ) / alphaHat := by
    have hprod : deltaZero ω σ μ₀ * Real.sqrt (ω * σ * μ₀) = Real.sqrt 2 := by
      rw [deltaZero_def, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
        div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']
    have hreal : c * (Real.sqrt (ω * σ * μ₀) * R₁) / Real.sqrt 2 = Y₃ := by
      dsimp only [c]; field_simp [hR₁.ne', (Real.sqrt_pos.mpr two_pos).ne']
      linear_combination Y₃ * hprod
    rw [show w₀ = ((Real.sqrt (ω * σ * μ₀) * R₁ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 4)) from baseRayParam_def ..,
      exp_I_mul_pi_div_four, div_eq_mul_inv (Y₃ : ℂ) alphaHat, inv_alphaHat]
    calc ((c : ℂ) * (((Real.sqrt (ω * σ * μ₀) * R₁ : ℝ) : ℂ) *
            ((1 + Complex.I) / (Real.sqrt 2 : ℂ))))
        = (((c * (Real.sqrt (ω * σ * μ₀) * R₁) / Real.sqrt 2 : ℝ)) : ℂ) *
            (1 + Complex.I) := by push_cast; ring
      _ = (Y₃ : ℂ) * (1 + Complex.I) := by rw [hreal]
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop (max c 0)),
    hf_s.eventually (eventually_ne_nhds one_ne_zero)] with μ_r hμr hs hfne
  have hs_pos : 0 < Real.sqrt μ_r := Real.sqrt_pos.mpr hμr
  have hs'_pos : 0 < Real.sqrt μ_r - c := by linarith [le_max_left c 0]
  have hR1 : gammaWave ω σ μ_r μ₀ * (R₁ : ℂ) = (Real.sqrt μ_r : ℂ) * w₀ := by
    rw [gammaWave_def, show w₀ = baseRayParam ω σ μ₀ R₁ from rfl, baseRayParam_def,
      show ω * σ * μ_r * μ₀ = (ω * σ * μ₀) * μ_r by ring, Real.sqrt_mul (by positivity)]
    push_cast; ring
  have hinner : gammaWave ω σ μ_r μ₀ * ((R₁ - skinDepth ω σ μ_r μ₀ * Y₃ : ℝ) : ℂ) =
      ((Real.sqrt μ_r - c : ℝ) : ℂ) * w₀ := by
    have hδ : skinDepth ω σ μ_r μ₀ = deltaZero ω σ μ₀ / Real.sqrt μ_r := by
      rw [skinDepth_eq_deltaZero_mul_nuParam hω hσ hμr hμ₀, nuParam_def, mul_one_div]
    calc gammaWave ω σ μ_r μ₀ * ((R₁ - skinDepth ω σ μ_r μ₀ * Y₃ : ℝ) : ℂ)
        = (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) *
            ((R₁ - skinDepth ω σ μ_r μ₀ * Y₃ : ℝ) : ℂ) / (R₁ : ℂ) := by
            field_simp [Complex.ofReal_ne_zero.mpr hR₁.ne']
      _ = ((Real.sqrt μ_r - c : ℝ) : ℂ) * w₀ := by
            rw [hR1, hδ]; dsimp only [c]
            push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne',
              Complex.ofReal_ne_zero.mpr hR₁.ne']
  have hexp_diff : Complex.exp (((Real.sqrt μ_r - c : ℝ) : ℂ) * w₀) /
      Complex.exp ((Real.sqrt μ_r : ℂ) * w₀) = Complex.exp (-(Y₃ : ℂ) / alphaHat) := by
    rw [← Complex.exp_sub]; congr 1
    rw [show ((Real.sqrt μ_r - c : ℝ) : ℂ) * w₀ - (Real.sqrt μ_r : ℂ) * w₀ = -((c : ℂ) * w₀) by
      push_cast; ring, hcw₀, neg_div]
  have hsr1 : (Real.sqrt (Real.sqrt μ_r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs_pos).ne'
  have hsr2 : (Real.sqrt (Real.sqrt μ_r - c) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs'_pos).ne'
  set cpow2 : ℂ := (2 * (Real.pi : ℂ) * w₀) ^ ((1 / 2 : ℝ) : ℂ)
  have hcpow2 : cpow2 ≠ 0 := hC0
  have hdiv : ((Real.sqrt (Real.sqrt μ_r) / Real.sqrt (Real.sqrt μ_r - c) : ℝ) : ℂ) =
      (Real.sqrt (Real.sqrt μ_r) : ℂ) / (Real.sqrt (Real.sqrt μ_r - c) : ℂ) :=
    Complex.ofReal_div ..
  rw [hinner, hR1, hbessel hs'_pos, hbessel hs_pos, hdiv, ← hexp_diff]
  change hankelBesselOneFactor w₀ (Real.sqrt μ_r - c) *
      Complex.exp (((Real.sqrt μ_r - c : ℝ) : ℂ) * w₀) /
      ((Real.sqrt (Real.sqrt μ_r - c) : ℂ) * cpow2) /
      (hankelBesselOneFactor w₀ (Real.sqrt μ_r) * Complex.exp ((Real.sqrt μ_r : ℂ) * w₀) /
      ((Real.sqrt (Real.sqrt μ_r) : ℂ) * cpow2)) =
    ((Real.sqrt (Real.sqrt μ_r) : ℂ) / (Real.sqrt (Real.sqrt μ_r - c) : ℂ)) *
      (Complex.exp (((Real.sqrt μ_r - c : ℝ) : ℂ) * w₀) /
        Complex.exp ((Real.sqrt μ_r : ℂ) * w₀)) *
      (hankelBesselOneFactor w₀ (Real.sqrt μ_r - c) /
        hankelBesselOneFactor w₀ (Real.sqrt μ_r))
  field_simp [hsr1, hsr2, hcpow2, hfne, Complex.exp_ne_zero]

/-- **Order-0 cylindrical inner Bessel ratio limit**:
$\mathcal{I}_1(\gamma(R_1 - \delta Y_3)) / \mathcal{I}_1(\gamma R_1) \to \mathrm{e}^{-Y_3 /
\hat{\alpha}}$ as $\mu_r \to +\infty$. -/
theorem tendsto_besselI_one_inner_ratio_atTop {ω σ μ₀ R₁ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (Y₃ : ℝ) :
    Tendsto (fun μ_r : ℝ ↦
        Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * ((R₁ - skinDepth ω σ μ_r μ₀ * Y₃ : ℝ) : ℂ)) /
          Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)))
      atTop (𝓝 (Complex.exp (-(Y₃ : ℂ) / alphaHat))) := by
  obtain ⟨_, h1sub, _, hfratio, hratio_eq⟩ := besselI_one_inner_decomp hω hσ hμ₀ hR₁ Y₃
  set c := deltaZero ω σ μ₀ * Y₃ / R₁
  have hsqrt_real : Tendsto (fun μ_r : ℝ ↦
      Real.sqrt (Real.sqrt μ_r) / Real.sqrt (Real.sqrt μ_r - c)) atTop (𝓝 1) := by
    have hsq1 : Tendsto (fun μ_r : ℝ ↦ Real.sqrt (1 - c / Real.sqrt μ_r)) atTop (𝓝 1) := by
      have h := h1sub.sqrt
      rw [Real.sqrt_one] at h
      exact h
    have hinv : Tendsto (fun μ_r : ℝ ↦ (Real.sqrt (1 - c / Real.sqrt μ_r))⁻¹) atTop (𝓝 1) := by
      have h := hsq1.inv₀ one_ne_zero
      rw [inv_one] at h
      exact h
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop (max c 0))] with μ_r hμr hs
    have hsc : 0 < Real.sqrt μ_r - c := by linarith [le_max_left c 0]
    rw [show 1 - c / Real.sqrt μ_r = (Real.sqrt μ_r - c) / Real.sqrt μ_r by
      field_simp [(Real.sqrt_pos.mpr hμr).ne'], Real.sqrt_div hsc.le, inv_div]
  have hsqrtC : Tendsto (fun μ_r : ℝ ↦
      ((Real.sqrt (Real.sqrt μ_r) / Real.sqrt (Real.sqrt μ_r - c) : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h := (Complex.continuous_ofReal.tendsto 1).comp hsqrt_real
    rw [Complex.ofReal_one] at h
    exact h
  have hprod :=
    (hsqrtC.mul (tendsto_const_nhds (x := Complex.exp (-(Y₃ : ℂ) / alphaHat)))).mul hfratio
  rw [one_mul, mul_one] at hprod
  exact hprod.congr' hratio_eq.symm

/-- **Order-1 cylindrical inner Bessel ratio expansion**:
$\delta^{-1}(\mathcal{I}_1(\gamma(R_1 - \delta Y_3)) / \mathcal{I}_1(\gamma R_1) -
\mathrm{e}^{-Y_3 / \hat{\alpha}}) \to \frac{Y_3}{2 R_1} \mathrm{e}^{-Y_3 / \hat{\alpha}}$ as
$\mu_r \to +\infty$. -/
theorem tendsto_inv_skinDepth_mul_besselI_one_inner_ratio_sub_exp {ω σ μ₀ R₁ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (Y₃ : ℝ) :
    Tendsto (fun μ_r : ℝ ↦
        ((skinDepth ω σ μ_r μ₀)⁻¹ : ℂ) *
          (Complex.besselI 1
              (gammaWave ω σ μ_r μ₀ * ((R₁ - skinDepth ω σ μ_r μ₀ * Y₃ : ℝ) : ℂ)) /
            Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) -
            Complex.exp (-(Y₃ : ℂ) / alphaHat)))
      atTop (𝓝 (((Y₃ : ℂ) / (2 * (R₁ : ℂ))) * Complex.exp (-(Y₃ : ℂ) / alphaHat))) := by
  obtain ⟨hw₀, h1sub, hf_s, hfratio, hratio_eq⟩ := besselI_one_inner_decomp hω hσ hμ₀ hR₁ Y₃
  set w₀ := baseRayParam ω σ μ₀ R₁
  set δ₀ := deltaZero ω σ μ₀
  set c := δ₀ * Y₃ / R₁
  set E := Complex.exp (-(Y₃ : ℂ) / alphaHat)
  have hδ₀ : 0 < δ₀ := deltaZero_pos hω hσ hμ₀
  have hδ₀C : (δ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ₀.ne'
  have hshift : Tendsto (fun μ_r : ℝ ↦ Real.sqrt μ_r - c) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-c) Real.tendsto_sqrt_atTop).congr
      fun μ_r ↦ (sub_eq_add_neg (Real.sqrt μ_r) c).symm
  have hterm1 : Tendsto (fun μ_r : ℝ ↦
      ((Real.sqrt μ_r / δ₀ : ℝ) : ℂ) *
        (((Real.sqrt (Real.sqrt μ_r) / Real.sqrt (Real.sqrt μ_r - c) : ℝ) : ℂ) - 1))
      atTop (𝓝 ((Y₃ : ℂ) / (2 * (R₁ : ℂ)))) := by
    have hsq := h1sub.sqrt; rw [Real.sqrt_one] at hsq
    have hquot : Tendsto (fun μ_r : ℝ ↦
        (Y₃ / R₁) / (Real.sqrt (1 - c / Real.sqrt μ_r) * (1 + Real.sqrt (1 - c / Real.sqrt μ_r))))
        atTop (𝓝 (Y₃ / (2 * R₁))) := by
      have hden : Tendsto (fun μ_r : ℝ ↦
          Real.sqrt (1 - c / Real.sqrt μ_r) * (1 + Real.sqrt (1 - c / Real.sqrt μ_r)))
          atTop (𝓝 2) := by
        have h1add : Tendsto (fun μ_r : ℝ ↦ 1 + Real.sqrt (1 - c / Real.sqrt μ_r))
            atTop (𝓝 (1 + 1)) :=
          tendsto_const_nhds.add hsq
        have hmul := hsq.mul h1add
        rw [show (1 : ℝ) * (1 + 1) = 2 by norm_num] at hmul
        exact hmul
      have hdiv := (tendsto_const_nhds (x := Y₃ / R₁)).div hden (two_ne_zero (α := ℝ))
      rw [show (Y₃ / R₁) / (2 : ℝ) = Y₃ / (2 * R₁) by ring] at hdiv
      exact hdiv
    have hreal : Tendsto (fun μ_r : ℝ ↦
        (Real.sqrt μ_r / δ₀) * (Real.sqrt (Real.sqrt μ_r) / Real.sqrt (Real.sqrt μ_r - c) - 1))
        atTop (𝓝 (Y₃ / (2 * R₁))) := by
      refine hquot.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop (max c 0))] with μ_r hμr hs
      have hs_pos : 0 < Real.sqrt μ_r := Real.sqrt_pos.mpr hμr
      have hsc : 0 < Real.sqrt μ_r - c := by linarith [le_max_left c 0]
      set u := 1 - c / Real.sqrt μ_r
      have hu_eq : u = (Real.sqrt μ_r - c) / Real.sqrt μ_r := by dsimp [u]; field_simp [hs_pos.ne']
      have h1mu : 0 < u := by rw [hu_eq]; exact div_pos hsc hs_pos
      have hsr_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr h1mu
      have hrat : (Real.sqrt u)⁻¹ - 1 =
        (c / Real.sqrt μ_r) / (Real.sqrt u * (1 + Real.sqrt u)) := by
        rw [eq_div_iff (mul_ne_zero hsr_pos.ne' (by linarith))]
        have hmul : ((Real.sqrt u)⁻¹ - 1) * (Real.sqrt u * (1 + Real.sqrt u)) =
          1 - Real.sqrt u ^ 2 := by field_simp [hsr_pos.ne']; ring
        rw [hmul, Real.sq_sqrt h1mu.le]; ring
      rw [show Real.sqrt (Real.sqrt μ_r) / Real.sqrt (Real.sqrt μ_r - c) = (Real.sqrt u)⁻¹ by
        rw [hu_eq, Real.sqrt_div hsc.le, inv_div], hrat]
      dsimp only [c]; field_simp [hs_pos.ne', hδ₀.ne', hR₁.ne', hsr_pos.ne']
    have h := (Complex.continuous_ofReal.tendsto (Y₃ / (2 * R₁))).comp hreal
    rw [show (((Y₃ / (2 * R₁) : ℝ) : ℂ)) = (Y₃ : ℂ) / (2 * (R₁ : ℂ)) by push_cast; ring] at h
    exact h.congr fun _ ↦ by dsimp only [Function.comp_apply]; push_cast; ring
  have hterm2 : Tendsto (fun μ_r : ℝ ↦
      ((Real.sqrt μ_r / δ₀ : ℝ) : ℂ) *
        (hankelBesselOneFactor w₀ (Real.sqrt μ_r - c) /
          hankelBesselOneFactor w₀ (Real.sqrt μ_r) - 1))
      atTop (𝓝 0) := by
    have hsub1 : ∀ {g : ℝ → ℝ}, Tendsto g atTop atTop →
        Tendsto (fun μ_r : ℝ ↦ (g μ_r : ℂ) * (hankelBesselOneFactor w₀ (g μ_r) - 1))
          atTop (𝓝 (-(4 * (1 : ℂ) ^ 2 - 1) / (8 * w₀))) := by
      intro g hg
      have hbase : Tendsto (fun t : ℝ ↦ (t : ℂ) * (hankelBesselOneFactor w₀ t - 1))
          atTop (𝓝 (-(4 * (1 : ℂ) ^ 2 - 1) / (8 * w₀))) := by
        refine (Complex.tendsto_mul_cpow_half_mul_cexp_neg_mul_besselI_sub_one
          (ν := 1) hw₀).congr fun t ↦ ?_
        dsimp only [hankelBesselOneFactor]
        have hb1 : Complex.besselI ((1 : ℝ) : ℂ) ((t : ℂ) * w₀) =
            Complex.besselI 1 ((t : ℂ) * w₀) := by
          rw [Complex.ofReal_one]
        rw [hb1]
      exact hbase.comp hg
    have hs_div : Tendsto (fun μ_r : ℝ ↦
        (Real.sqrt μ_r : ℂ) / ((Real.sqrt μ_r - c : ℝ) : ℂ)) atTop (𝓝 1) := by
      have hreal : Tendsto (fun μ_r : ℝ ↦ Real.sqrt μ_r / (Real.sqrt μ_r - c)) atTop (𝓝 1) := by
        refine (by simpa only [inv_one] using h1sub.inv₀ one_ne_zero :
          Tendsto (fun μ_r : ℝ ↦ (1 - c / Real.sqrt μ_r)⁻¹) atTop (𝓝 1)).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ),
          Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop (max c 0))] with μ_r hμr _hs
        field_simp [(Real.sqrt_pos.mpr hμr).ne']
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hreal
    have hdiff : Tendsto (fun μ_r : ℝ ↦
        (Real.sqrt μ_r : ℂ) / ((Real.sqrt μ_r - c : ℝ) : ℂ) *
          (((Real.sqrt μ_r - c : ℝ) : ℂ) * (hankelBesselOneFactor w₀ (Real.sqrt μ_r - c) - 1)) -
          (Real.sqrt μ_r : ℂ) * (hankelBesselOneFactor w₀ (Real.sqrt μ_r) - 1))
        atTop (𝓝 0) := by
      simpa using (hs_div.mul (hsub1 hshift)).sub (hsub1 Real.tendsto_sqrt_atTop)
    have hpref : Tendsto (fun μ_r : ℝ ↦
        (1 : ℂ) / ((δ₀ : ℂ) * hankelBesselOneFactor w₀ (Real.sqrt μ_r)))
        atTop (𝓝 ((1 : ℂ) / (δ₀ : ℂ))) := by
      have hden : Tendsto (fun μ_r : ℝ ↦ (δ₀ : ℂ) * hankelBesselOneFactor w₀ (Real.sqrt μ_r))
          atTop (𝓝 (δ₀ : ℂ)) := by
        have h := hf_s.const_mul (δ₀ : ℂ)
        rw [mul_one] at h
        exact h
      exact tendsto_const_nhds.div hden hδ₀C
    have hprod := hpref.mul hdiff
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop (max c 0)),
      hf_s.eventually (eventually_ne_nhds one_ne_zero)] with μ_r _hμr hs hfne
    have hs'C : ((Real.sqrt μ_r - c : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [le_max_left c 0])
    push_cast at hs'C ⊢; field_simp [hδ₀C, hfne, hs'C]; ring
  have hcomb : Tendsto (fun μ_r : ℝ ↦
      E * (((Real.sqrt μ_r / δ₀ : ℝ) : ℂ) *
          (((Real.sqrt (Real.sqrt μ_r) / Real.sqrt (Real.sqrt μ_r - c) : ℝ) : ℂ) - 1) *
          (hankelBesselOneFactor w₀ (Real.sqrt μ_r - c) /
            hankelBesselOneFactor w₀ (Real.sqrt μ_r)) +
        ((Real.sqrt μ_r / δ₀ : ℝ) : ℂ) *
          (hankelBesselOneFactor w₀ (Real.sqrt μ_r - c) /
            hankelBesselOneFactor w₀ (Real.sqrt μ_r) - 1)))
      atTop (𝓝 (((Y₃ : ℂ) / (2 * (R₁ : ℂ))) * E)) := by
    simpa [mul_comm] using ((hterm1.mul hfratio).add hterm2).const_mul E
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hratio_eq] with μ_r hμr hreq
  have hinvδ : ((skinDepth ω σ μ_r μ₀)⁻¹ : ℂ) = ((Real.sqrt μ_r / δ₀ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, skinDepth_eq_deltaZero_mul_nuParam hω hσ hμr hμ₀, nuParam_def,
      mul_one_div, inv_div]
  rw [hinvδ, hreq]; dsimp only [E, w₀, δ₀, c]; ring

private lemma cylGlobalAminus_eq_mul_besselI_ratio {ω σ μ_r μ₀ R₁ R₂ : ℝ} (hR₁ : R₁ ≠ 0)
    (k : ℂ) (r : ℝ) :
    cylGlobalAminus ω σ μ_r μ₀ R₁ R₂ k r =
      cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k R₁ *
        (Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (r : ℂ)) /
          Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))) := by
  have hAp : cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k R₁ =
      (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ))) * cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k +
        k / (R₁ : ℂ) := by
    have h := cylGlobalAplus_sub_cylAsymptoticA0 ω σ μ_r μ₀ R₁ R₂ k hR₁
    rw [cylAsymptoticA0_def] at h; linear_combination h
  rw [cylGlobalAminus_def, cylGlobalCoeffC_def, hAp, div_eq_mul_inv]; ring

/-- **Order-0 cylindrical inner profile validation**:
$A^-(R_1 - \delta Y_3) \to \mathfrak{A}_0(Y_3) = A_0^+(R_1)\,\mathrm{e}^{-Y_3 / \hat{\alpha}}$
as $\mu_r \to +\infty$. -/
theorem tendsto_cylGlobalAminus_inner_atTop {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (k : ℂ) (Y₃ : ℝ) :
    Tendsto (fun μ_r : ℝ ↦
        cylGlobalAminus ω σ μ_r μ₀ R₁ R₂ k (R₁ - skinDepth ω σ μ_r μ₀ * Y₃))
      atTop (𝓝 (profileA0 (cylAsymptoticA0 k R₁) Y₃)) := by
  have ha0 : Tendsto (fun μ_r : ℝ ↦ cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k) atTop (𝓝 0) := by
    have hεC : Tendsto (fun μ_r : ℝ ↦ (epsParam ω σ μ_r μ₀ : ℂ)) atTop (𝓝 0) := by
      have h :=
        (Complex.continuous_ofReal.tendsto 0).comp (tendsto_epsParam_atTop_nhds_zero hω hσ hμ₀)
      rw [Complex.ofReal_zero] at h
      exact h
    have hprod := hεC.mul (tendsto_cylGlobalCoeffA_div_epsParam_atTop hω hσ hμ₀ hR₁ hR k)
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ_r hμr
    field_simp [Complex.ofReal_ne_zero.mpr (epsParam_ne_zero hω hσ hμr hμ₀)]
  have hAp_lim : Tendsto (fun μ_r : ℝ ↦ cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k R₁) atTop
      (𝓝 (cylAsymptoticA0 k R₁)) := by
    have hsum := (tendsto_const_nhds (x := cylAsymptoticA0 k R₁)).add
      (by simpa using ha0.const_mul (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ))))
    rw [add_zero] at hsum
    refine hsum.congr' (Eventually.of_forall fun μ_r ↦ ?_)
    linear_combination -(cylGlobalAplus_sub_cylAsymptoticA0 ω σ μ_r μ₀ R₁ R₂ k hR₁.ne')
  have hprod := hAp_lim.mul (tendsto_besselI_one_inner_ratio_atTop hω hσ hμ₀ hR₁ Y₃)
  rw [← profileA0_def] at hprod
  exact hprod.congr' (Eventually.of_forall fun _ ↦
    (cylGlobalAminus_eq_mul_besselI_ratio hR₁.ne' k _).symm)

/-- **Order-1 cylindrical inner profile validation (resolving Erratum 3b)**:
$\delta^{-1}(A^-(R_1 - \delta Y_3) - \mathfrak{A}_0(Y_3)) \to \mathfrak{A}_1^{\mathrm{repaired}}
(Y_3)$ as $\mu_r \to +\infty$, confirming the `+` secular sign of `profileA1`. -/
theorem tendsto_inv_skinDepth_mul_cylGlobalAminus_sub_profileA0 {ω σ μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (k : ℂ) (Y₃ : ℝ) :
    Tendsto (fun μ_r : ℝ ↦
        ((skinDepth ω σ μ_r μ₀)⁻¹ : ℂ) *
          (cylGlobalAminus ω σ μ_r μ₀ R₁ R₂ k (R₁ - skinDepth ω σ μ_r μ₀ * Y₃) -
            profileA0 (cylAsymptoticA0 k R₁) Y₃))
      atTop
      (𝓝 (profileA1 (deltaZero ω σ μ₀) (1 / R₁)
        (cylAsymptoticA0 k R₁) (cylAsymptoticA1 R₁ R₂ k R₁) Y₃)) := by
  set δ₀ := deltaZero ω σ μ₀
  set A₀ := cylAsymptoticA0 k R₁
  set A₁ := cylAsymptoticA1 R₁ R₂ k R₁
  set E := Complex.exp (-(Y₃ : ℂ) / alphaHat)
  have hδ₀C : (δ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (deltaZero_ne_zero hω hσ hμ₀)
  have hAp_scale : Tendsto (fun μ_r : ℝ ↦
      ((skinDepth ω σ μ_r μ₀)⁻¹ : ℂ) * (cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k R₁ - A₀))
      atTop (𝓝 ((1 / (alphaHat * (δ₀ : ℂ) ^ 2)) * A₁)) := by
    have hmul := (tendsto_cylGlobalCoeffA_div_epsParam_atTop hω hσ hμ₀ hR₁ hR k).const_mul
      ((1 / (δ₀ : ℂ) ^ 2) * (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ))))
    rw [show (1 / (δ₀ : ℂ) ^ 2) * (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ))) *
        ((1 / alphaHat) * cylAsymptoticCoeffA1 R₁ k) = (1 / (alphaHat * (δ₀ : ℂ) ^ 2)) * A₁ by
      dsimp only [A₁]; rw [cylAsymptoticA1_eq_mul_coeffA1 hR₁.ne' R₂ k hR₁.ne']; ring] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ_r hμr
    have hε_ne : (epsParam ω σ μ_r μ₀ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (epsParam_ne_zero hω hσ hμr hμ₀)
    have hδ_eq : (skinDepth ω σ μ_r μ₀ : ℂ) = (δ₀ : ℂ) ^ 2 * (epsParam ω σ μ_r μ₀ : ℂ) := by
      exact_mod_cast skinDepth_eq_deltaZero_sq_mul_epsParam hω hσ hμr hμ₀
    rw [cylGlobalAplus_sub_cylAsymptoticA0 ω σ μ_r μ₀ R₁ R₂ k hR₁.ne', hδ_eq]
    field_simp [hδ₀C, hε_ne]
  have hsum := (hAp_scale.mul (tendsto_besselI_one_inner_ratio_atTop hω hσ hμ₀ hR₁ Y₃)).add
    ((tendsto_inv_skinDepth_mul_besselI_one_inner_ratio_sub_exp hω hσ hμ₀ hR₁ Y₃).const_mul A₀)
  rw [show (1 / (alphaHat * (δ₀ : ℂ) ^ 2)) * A₁ * E +
      A₀ * (((Y₃ : ℂ) / (2 * (R₁ : ℂ))) * E) = profileA1 δ₀ (1 / R₁) A₀ A₁ Y₃ by
    rw [profileA1_def]; push_cast; ring] at hsum
  refine hsum.congr' (Eventually.of_forall fun μ_r ↦ ?_)
  dsimp only; rw [cylGlobalAminus_eq_mul_besselI_ratio hR₁.ne' k _, profileA0_def]; ring

/-- Refutation of the printed order-1 boundary-layer profile `profileA1Paper` (`Eqs. (20)/(36)`,
`main.tex:350, 692`) against the exact cylindrical inner expansion limit `profileA1` whenever
$R_1 > 0$, $k \ne 0$, and $Y_3 \ne 0$. -/
theorem erratum_profileA1Paper_ne_cylGlobalAminus_limit {ω σ μ₀ R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    {k : ℂ} (hk : k ≠ 0) {Y₃ : ℝ} (hY₃ : Y₃ ≠ 0) :
    profileA1Paper (deltaZero ω σ μ₀) (1 / R₁)
        (cylAsymptoticA0 k R₁) (cylAsymptoticA1 R₁ R₂ k R₁) Y₃ ≠
      profileA1 (deltaZero ω σ μ₀) (1 / R₁)
        (cylAsymptoticA0 k R₁) (cylAsymptoticA1 R₁ R₂ k R₁) Y₃ := by
  intro heq
  have hdiff : -((Y₃ : ℂ) * ((1 / R₁ : ℝ) : ℂ) * (k / (R₁ : ℂ)) *
      Complex.exp (-(Y₃ : ℂ) / alphaHat)) = 0 := by
    have h0 := sub_eq_zero.mpr heq
    rw [profileA1Paper_def, profileA1_def, cylAsymptoticA0_def] at h0; linear_combination h0
  rw [neg_eq_zero] at hdiff
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hY₃)
    (Complex.ofReal_ne_zero.mpr (one_div_ne_zero hR₁.ne')))
    (div_ne_zero hk (Complex.ofReal_ne_zero.mpr hR₁.ne'))) (Complex.exp_ne_zero _) hdiff

end CylindricalBoundaryLayerValidation

/-! ### Formal Interface Recurrence Coefficient Check (`main.tex:641`) -/

section InterfaceRecurrenceCheck

/-- Exact coefficient matching for the formal interface recurrence
$\mathrm{B} A^+ = \varepsilon(\partial_{Y_3} - \delta \tfrac{z'}{r}) v_\delta$ with
$\delta = \delta_0^2 \varepsilon$: at order $n \ge 1$ ($\varepsilon \ne 0$), matching powers of
$\varepsilon^n$ yields $\mathrm{B} A_n^+ = \hat{\alpha}^n (\delta_0^2)^{n-1}(\partial_{Y_3}
\mathfrak{A}_{n-1} - \tfrac{z'}{r}\mathfrak{A}_{n-2})$. -/
theorem interface_ansatz_coeff_exact (n : ℕ) (hn : 1 ≤ n) {ε δ₀ : ℝ} (hε : ε ≠ 0)
    (zDivR B_An dA_prev A_prev2 : ℂ) :
    ((ε : ℂ) / alphaHat) ^ n * B_An =
        (ε : ℂ) * ((((δ₀ ^ 2 * ε : ℝ) : ℂ) ^ (n - 1)) * dA_prev -
          ((δ₀ ^ 2 * ε : ℝ) : ℂ) * zDivR *
            (if 2 ≤ n then (((δ₀ ^ 2 * ε : ℝ) : ℂ) ^ (n - 2)) * A_prev2 else 0)) ↔
      B_An = alphaHat ^ n * ((δ₀ : ℂ) ^ 2) ^ (n - 1) *
        (dA_prev - zDivR * (if 2 ≤ n then A_prev2 else 0)) := by
  have hεn : (ε : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hε)
  have hαn : alphaHat ^ n ≠ 0 := pow_ne_zero n alphaHat_ne_zero
  have hpow1 : (ε : ℂ) * (((δ₀ ^ 2 * ε : ℝ) : ℂ) ^ (n - 1)) =
      (ε : ℂ) ^ n * ((δ₀ : ℂ) ^ 2) ^ (n - 1) := by
    push_cast
    calc (ε : ℂ) * ((δ₀ : ℂ) ^ 2 * (ε : ℂ)) ^ (n - 1)
        = (ε : ℂ) * ((δ₀ : ℂ) ^ 2) ^ (n - 1) * (ε : ℂ) ^ (n - 1) := by rw [mul_pow]; ring
      _ = ((ε : ℂ) ^ (n - 1) * (ε : ℂ)) * ((δ₀ : ℂ) ^ 2) ^ (n - 1) := by ring
      _ = (ε : ℂ) ^ n * ((δ₀ : ℂ) ^ 2) ^ (n - 1) := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
  have hrhs : (ε : ℂ) * ((((δ₀ ^ 2 * ε : ℝ) : ℂ) ^ (n - 1)) * dA_prev -
        ((δ₀ ^ 2 * ε : ℝ) : ℂ) * zDivR *
          (if 2 ≤ n then (((δ₀ ^ 2 * ε : ℝ) : ℂ) ^ (n - 2)) * A_prev2 else 0)) =
      (ε : ℂ) ^ n * (((δ₀ : ℂ) ^ 2) ^ (n - 1) *
        (dA_prev - zDivR * (if 2 ≤ n then A_prev2 else 0))) := by
    split_ifs with h2
    · have hpow2 : (ε : ℂ) * (((δ₀ ^ 2 * ε : ℝ) : ℂ) * (((δ₀ ^ 2 * ε : ℝ) : ℂ) ^ (n - 2))) =
          (ε : ℂ) ^ n * ((δ₀ : ℂ) ^ 2) ^ (n - 1) := by
        have h1 : n - 2 + 1 = n - 1 := by omega
        push_cast
        calc (ε : ℂ) * ((δ₀ : ℂ) ^ 2 * (ε : ℂ) * ((δ₀ : ℂ) ^ 2 * (ε : ℂ)) ^ (n - 2))
            = (ε : ℂ) * ((δ₀ : ℂ) ^ 2 * (ε : ℂ)) ^ (n - 2 + 1) := by rw [pow_succ']; ring
          _ = (ε : ℂ) * (((δ₀ ^ 2 * ε : ℝ) : ℂ) ^ (n - 1)) := by rw [h1]; push_cast; rfl
          _ = (ε : ℂ) ^ n * ((δ₀ : ℂ) ^ 2) ^ (n - 1) := hpow1
      linear_combination dA_prev * hpow1 - (zDivR * A_prev2) * hpow2
    · rw [mul_zero, sub_zero, ← mul_assoc, hpow1]; ring
  rw [hrhs, div_pow]
  constructor
  · intro h
    have h' := congr_arg (· * alphaHat ^ n) h
    rw [mul_right_comm, div_mul_cancel₀ _ hαn] at h'
    exact mul_left_cancel₀ hεn (by linear_combination h')
  · intro h; rw [h]; field_simp [hαn]

/-- Concrete refutation of the missing exponent $n$ on $\hat{\alpha}$ in `Eq. (30)`
(`\label{A_n,theta^+}`, `main.tex:641`) at order $n = 2$: $\hat{\alpha}^2 = -i/2 \ne \hat{\alpha}$,
so the printed coefficient $\hat{\alpha}\delta_0^2$ fails to match order $\varepsilon^2$. -/
theorem erratum_recurrence_alphaHat_power_n2 :
    alphaHat ^ 2 = -Complex.I / 2 ∧
      alphaHat ^ 2 ≠ alphaHat ∧
      ((1 : ℂ) / alphaHat) ^ 2 * (alphaHat ^ 2 * ((1 : ℂ) ^ 2) ^ (2 - 1) * (1 - 0)) = 1 ∧
      ((1 : ℂ) / alphaHat) ^ 2 * (alphaHat * ((1 : ℂ) ^ 2) ^ (2 - 1) * (1 - 0)) ≠ 1 := by
  have hsq : alphaHat ^ 2 = -Complex.I / 2 := by
    rw [alphaHat_def]; apply Complex.ext <;> simp [sq] <;> norm_num
  have hne : alphaHat ^ 2 ≠ alphaHat := fun h ↦ by
    have hre := congr_arg Complex.re h; rw [hsq, alphaHat_def] at hre; simp at hre
  have hα := alphaHat_ne_zero
  have hexact : ((1 : ℂ) / alphaHat) ^ 2 *
      (alphaHat ^ 2 * ((1 : ℂ) ^ 2) ^ (2 - 1) * (1 - 0)) = 1 := by
    field_simp [hα]; norm_num
  have hbad : ((1 : ℂ) / alphaHat) ^ 2 *
      (alphaHat * ((1 : ℂ) ^ 2) ^ (2 - 1) * (1 - 0)) ≠ 1 := fun h ↦ by
    have h' : (1 : ℂ) / alphaHat = 1 := by
      calc (1 : ℂ) / alphaHat
          = ((1 : ℂ) / alphaHat) ^ 2 * (alphaHat * ((1 : ℂ) ^ 2) ^ (2 - 1) * (1 - 0)) := by
              field_simp [hα]; norm_num
        _ = 1 := h
    have hre := congr_arg Complex.re ((div_eq_one_iff_eq hα).mp h').symm
    rw [alphaHat_def] at hre; norm_num at hre
  exact ⟨hsq, hne, hexact, hbad⟩

end InterfaceRecurrenceCheck

end Papers.arxiv_2302_10457
