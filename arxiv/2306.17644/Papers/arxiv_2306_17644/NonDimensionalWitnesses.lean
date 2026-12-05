module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathis Kelm, Carina Bringedal, Bernd
   Flemisch, "Upscaling and Effective Behavior for Two-Phase Porous-Medium Flow using a Diffuse
   Interface Model", arXiv:2306.17644, https://arxiv.org/abs/2306.17644. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17644.NonDimensional

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Non-Dimensionalization and Appendix B Discrepancy Witnesses

Formalizes counterexamples and impossibility witnesses for printed discrepancies in Section 3.1
and Appendix B of Kelm, Bringedal, and Flemisch (`arXiv:2306.17644`, 2023-06-30 preprint).

## Main declarations

- `eq11b_capillary_missing_re_counterexample`: full dimensional/non-dimensional diffuse-interface
  solution at `Re = 2` where the literal `\label{eq:non-dim_momentum}` capillary prefactor `ε / Ca`
  leaves nonzero momentum residual `-3` in coordinate `0`.
- `appB_slipBC_sign_counterexample`: linear shear flow satisfying `IsNonDimSlipBC` while violating
  the positive-sign slip equation printed in Appendix B.
- `appB_phaseField_missing_xi_ne`, `appB_phaseField_missing_xi_counterexample`: algebraic
  incompatibility and concrete 2D witness refuting the Appendix B phase-field equation with missing
  `ξ` factors on the diffusion and potential terms.

## Source correspondence

- `preprint_kelm_20230630.tex` (`arXiv:2306.17644`, 2023-06-30):
  `\label{eq:non-dim_momentum}`,
  `\label{app:non-dim}`.

## Formalization Notes

1. `\label{eq:non-dim_momentum}` (lines 568, 2190, 2307, 2334) omits `1 / \mathrm{Re}` in the
   capillary term, printing `-(\varepsilon / \mathrm{Ca}) (3\xi/2) \nabla\cdot(\nabla u \otimes`
   `\nabla u)` instead of `-(\varepsilon / (\mathrm{Re}\,\mathrm{Ca})) (3\xi/2) ...`
   (`eq11b_capillary_missing_re_counterexample`).
2. Appendix B (lines 2198, 2204) writes `v = +\varepsilon\lambda (\partial_n v_t) t` instead of
   `v = -\varepsilon\lambda (\partial_n v_t) t` (`\label{eq:non-dim_bc_slip}`, refuted in
   `appB_slipBC_sign_counterexample`).
3. Appendix B (lines 2225, 2352–2381) omits one factor of `\xi` from the diffusion and potential
   terms relative to `\xi^2` times `\label{eq:non-dim_pf}`, printing
   `\xi^2 \partial_t u - S\varepsilon\xi^2 \Delta u + \xi^2 \nabla\cdot(u v) =`
   `-S\varepsilon^{-1} P'(u)` (`appB_phaseField_missing_xi_ne`,
   `appB_phaseField_missing_xi_counterexample`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_17644

open InnerProductSpace Laplacian Set
open PaperLib.Analysis.PDE
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Discrepancy Witnesses (Eq. 11b and Appendix B) -/

section ErrataWitnesses

private lemma partialDeriv_affine_quad0 {a b c d₀ : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ x, f x = a * (x 0) ^ 2 + b * x 0 + c * x 1 + d₀) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 0 f x = 2 * a * x 0 + b ∧ partialDeriv 1 f x = c := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * (y 0) ^ 2)
      ((2 * a * x 0) • p₀) x := by
    refine (((hasDerivAt_pow 2 (x 0)).const_mul a).comp_hasFDerivAt x
      (p₀.hasFDerivAt (x := x))).congr_fderiv ?_
    ext w; simp only [smul_apply, smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    change (a * (2 * x 0)) * (w 0) = (2 * a * x 0) * (w 0); ring
  have hlin : HasFDerivAt (fun y ↦ a * (y 0) ^ 2 + b * y 0 + c * y 1 + d₀)
      ((2 * a * x 0) • p₀ + b • p₀ + c • p₁) x :=
    (((hq.fun_add (p₀.hasFDerivAt.const_mul b)).fun_add
      (p₁.hasFDerivAt.const_mul c)).add_const d₀)
  rw [show f = fun y ↦ a * (y 0) ^ 2 + b * y 0 + c * y 1 + d₀ from funext hf]
  simp only [partialDeriv_apply, hlin.fderiv]
  exact ⟨by simp [p₀, p₁], by simp [p₀, p₁]⟩

private lemma spatialGrad_fin2 {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} (h0 : partialDeriv 0 f x = a)
    (h1 : partialDeriv 1 f x = b) :
    spatialGrad f x =
      a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
  ext i; rw [spatialGrad_apply]; fin_cases i
  · simpa using h0
  · simpa using h1

private lemma quad_coord0_props :
    let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
    ContDiff ℝ ∞ u₀ ∧
    (∀ x, spatialGrad u₀ x = (2 * x 0) • EuclideanSpace.single 0 1) ∧
    (∀ x, Δ u₀ x = 2) ∧
    (∀ x, divMatrix (capillaryTensor u₀) x =
      (8 * x 0) • EuclideanSpace.single 0 1) := by
  intro u₀
  have hcd : ContDiff ℝ ∞ u₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2
  have hgrad : ∀ x, spatialGrad u₀ x = (2 * x 0) • EuclideanSpace.single 0 1 :=
    fun x ↦ by
      have hpd := partialDeriv_affine_quad0 (a := 1) (b := 0) (c := 0) (d₀ := 0)
        (f := u₀) (fun y ↦ by dsimp [u₀]; ring) x
      simpa using spatialGrad_fin2 (by simpa using hpd.1) hpd.2
  have hlap : ∀ x, Δ u₀ x = 2 := fun x ↦ by
    have h0 := (partialDeriv_affine_quad0 (a := 0) (b := 2) (c := 0) (d₀ := 0)
      (f := partialDeriv 0 u₀)
      (fun y ↦ by rw [← spatialGrad_apply, hgrad y]; simp) x).1
    have h1 : partialDeriv 1 (partialDeriv 1 u₀) x = 0 := by
      rw [show partialDeriv 1 u₀ = fun _ ↦ (0 : ℝ) from funext fun y ↦ by
        rw [← spatialGrad_apply, hgrad y]; simp, partialDeriv_const]
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hcd.contDiffAt.of_le (by simp)),
      Fin.sum_univ_two, h0, h1]; norm_num
  have hcap : ∀ x, divMatrix (capillaryTensor u₀) x =
      (8 * x 0) • EuclideanSpace.single 0 1 := fun x ↦ by
    have hgn : spatialGrad (fun y ↦ ‖spatialGrad u₀ y‖ ^ 2) x =
        (8 * x 0) • EuclideanSpace.single 0 1 := by
      have hpd := partialDeriv_affine_quad0 (a := 4) (b := 0) (c := 0) (d₀ := 0)
        (f := fun y ↦ ‖spatialGrad u₀ y‖ ^ 2) (fun y ↦ by
          rw [hgrad y, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
          simp; ring) x
      simpa using spatialGrad_fin2 (by rw [hpd.1]; ring) hpd.2
    rw [divMatrix_capillaryTensor (hcd.contDiffAt.of_le (by simp)), hlap x, hgrad x, hgn]
    ext i; fin_cases i
    · simp; ring
    · simp
  exact ⟨hcd, hgrad, hlap, hcap⟩

/-- **Missing `1 / Re` capillary factor in Eq. (11b)**: for positive fluid parameters with
`Re = 2` (`ρ₁ = ρ₂ = 2`, `μ₁ = μ₂ = 1`, `γ = 1`, `ξ = 1`, `vRef = L = ell = pRef = gRef = 1`),
there is a full solution `(u, v, p)` of `IsDiffuseInterfaceSol` on `{0} × (0, 1)²` (and hence of
`IsNonDimDiffuseSol`), yet at `x = (1/2, 1/2)` the literal Eq. (11b) capillary prefactor
`ε / Ca = 1` leaves residual `-3 ≠ 0` in coordinate `0` relative to `ε / (Re · Ca) = 1 / 2`. -/
theorem eq11b_capillary_missing_re_counterexample :
    let P : FluidProperties 2 :=
      { ρ₁ := 2, ρ₂ := 2, μ₁ := 1, μ₂ := 1, γ := 1, slip := 0, σ := 1, ξ := 1,
        thetaEq := Real.pi / 2, g := EuclideanSpace.single 1 (-1) }
    let zDir : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Set.Ioo (0 : ℝ) 1}
    let Γ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    let n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 0 (-1)
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ (x 0) ^ 2 + (2 - doubleWellDeriv ((x 0) ^ 2)) * t
    let v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ -2 * x 1 - 6 * (x 0) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 1 / 2]
    let ubar := rescaleScalarField 1 1 (1 / 1) u
    let vbar := rescaleVectorField 1⁻¹ 1 (1 / 1) v
    let pbar := rescaleScalarField 1⁻¹ 1 (1 / 1) p
    let eu := eulerNumber 1 P.ρ₂ 1
    let re := reynoldsNumber P.ρ₂ P.μ₂ 1 1
    let ca := capillaryNumber 1 P.μ₂ P.γ
    let fr := froudeNumber 1 1 1
    let eps := scaleRatio 1 1
    let xiBar := P.ξ / 1
    P.IsPositive ∧ re = 2 ∧
    IsDiffuseInterfaceSol P {0} Ω Γ n u v p ∧
    IsNonDimDiffuseSol P.densityRatio P.viscosityRatio eu re ca fr eps xiBar (P.slip / 1)
      (pecletPhaseNumber P.σ 1) P.thetaEq zDir {0} Ω Γ n ubar vbar pbar ∧
    x₀ ∈ Ω ∧
    ((-(eu • spatialGrad (pbar 0) x₀) +
        re⁻¹ • divMatrix
          (fun y ↦ newtonViscousStress
            (dimlessLinearProp P.viscosityRatio (ubar 0 y)) 0
            (gradMatrix (vbar 0) y)) x₀ -
        (fr ^ (-2 : ℤ) * dimlessLinearProp P.densityRatio (ubar 0 x₀)) • zDir -
        ((eps / ca) * ((3 / 2 : ℝ) * xiBar)) •
          divMatrix (capillaryTensor (ubar 0)) x₀) -
      (deriv (fun s ↦ dimlessLinearProp P.densityRatio (ubar s x₀) • vbar s x₀) 0 +
        divOuterProd
          (fun y ↦ dimlessLinearProp P.densityRatio (ubar 0 y) • vbar 0 y) (vbar 0) x₀)) 0 =
      -3 := by
  intro P zDir Ω Γ n u v p x₀ ubar vbar pbar eu re ca fr eps xiBar
  obtain ⟨hcd_u0, hgrad_u0, hlap_u0, hcap_u0⟩ := quad_coord0_props
  have hpos : P.IsPositive := by rw [FluidProperties.isPositive_iff]; norm_num [P]
  have hre : re = 2 := by simp [re, reynoldsNumber_def, P]
  have hu0_eq : u 0 = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 := funext fun x ↦ by simp [u]
  have hcd_p : ContDiff ℝ ∞ (p 0) :=
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sub
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2)))
  have hgrad_p : ∀ x, spatialGrad (p 0) x =
      (-12 * x 0) • EuclideanSpace.single 0 1 + (-2 : ℝ) • EuclideanSpace.single 1 1 := fun x ↦ by
    have hpd := partialDeriv_affine_quad0 (a := -6) (b := 0) (c := -2) (d₀ := 0)
      (f := p 0) (fun y ↦ by dsimp [p]; ring) x
    exact spatialGrad_fin2 (by rw [hpd.1]; ring) hpd.2
  have hvisc0 : ∀ (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      divMatrix (fun y ↦ newtonViscousStress (μ y) 0
        (gradMatrix (fun _ ↦ 0) y)) x = 0 := fun μ x ↦ by
    rw [show (fun y ↦ newtonViscousStress (μ y) 0
        (gradMatrix (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) y)) = 0 from
      funext fun y ↦ by ext i j; simp [gradMatrix_apply, TauCeti.PDE.spatialDiv_const]]
    ext i; simp [divMatrix_apply]
  have hρ_eq : ∀ z, phaseDensity P.ρ₁ P.ρ₂ z = 2 := fun z ↦ by
    rw [phaseDensity_def]; simp only [P]; ring
  have hdut : ∀ x, HasDerivAt (fun s ↦ u s x) (2 - doubleWellDeriv ((x 0) ^ 2)) 0 := fun x ↦ by
    simpa only [one_mul, mul_one] using
      ((hasDerivAt_id' (0 : ℝ)).const_mul (2 - doubleWellDeriv ((x 0) ^ 2))).const_add ((x 0) ^ 2)
  have hsol : IsDiffuseInterfaceSol P {0} Ω Γ n u v p := by
    rw [isDiffuseInterfaceSol_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro t ht x hx; rw [Set.mem_singleton_iff.mp ht, hu0_eq]
      exact ⟨sq_nonneg _, by nlinarith [(hx 0).1, (hx 0).2]⟩
    · rw [isDiffuseMassEq_iff]; rintro t ht x _; rw [Set.mem_singleton_iff.mp ht]
      simp_rw [hρ_eq, v]; refine ⟨differentiableAt_const _, differentiableAt_const _, ?_⟩
      simp [spatialDiv_apply]
    · rw [isDiffuseMomentumEq_iff]; rintro t ht x _; rw [Set.mem_singleton_iff.mp ht]
      rw [hu0_eq]
      refine ⟨hcd_u0.contDiffAt.of_le (by simp), contDiffAt_const,
        (hcd_p.differentiable (by simp)).differentiableAt, (hdut x).differentiableAt,
        differentiableAt_const _, ?_⟩
      simp_rw [hρ_eq, v]
      rw [deriv_const, show (fun _ : EuclideanSpace ℝ (Fin 2) ↦
          (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2))) = 0 from funext fun _ ↦ smul_zero _,
        divOuterProd_zero_left, add_zero, hgrad_p x, hvisc0, add_zero, hcap_u0 x]
      ext i; fin_cases i
      · simp [P]; ring
      · simp [P]
    · rw [isAdvectiveAllenCahnEq_iff]; rintro t ht x _; rw [Set.mem_singleton_iff.mp ht]
      refine ⟨hu0_eq ▸ hcd_u0.contDiffAt.of_le (by simp), differentiableAt_const _,
        (hdut x).differentiableAt, ?_⟩
      rw [(hdut x).deriv, show (fun y ↦ u 0 y • v 0 y) = 0 from funext fun y ↦ by simp [v],
        TauCeti.PDE.spatialDiv_zero, hu0_eq, hlap_u0 x]
      simp [P]
    · intro t ht; rw [Set.mem_singleton_iff.mp ht, isNavierSlipBC_iff]
      intro x _; exact ⟨differentiableAt_const _, by simp [v, P]⟩
    · intro t ht; rw [Set.mem_singleton_iff.mp ht, isContactAngleBC_iff]
      intro x hx; rw [hu0_eq]; refine ⟨hcd_u0.contDiffAt.differentiableAt (by simp), ?_⟩
      have hx0 : x 0 = 0 := hx
      rw [TauCeti.Manifold.normalDeriv_eq_inner_gradient, ← spatialGrad_eq_gradient,
        hgrad_u0 x, hx0]
      simp [P, Real.cos_pi_div_two]
  have hnd : IsNonDimDiffuseSol P.densityRatio P.viscosityRatio eu re ca fr eps xiBar (P.slip / 1)
      (pecletPhaseNumber P.σ 1) P.thetaEq zDir {0} Ω Γ n ubar vbar pbar := by
    have hg : P.g = (-1 : ℝ) • zDir := by ext i; fin_cases i <;> simp [P, zDir]
    have heq := (isNonDimDiffuseSol_iff_isDiffuseInterfaceSol hpos zero_lt_one zero_lt_one
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one hg (I := {0}) (Ω := Ω) (Γ := Γ) (n := n)
      (u := u) (v := v) (p := p)).mpr hsol
    have hI : ((fun t ↦ (1 / 1 : ℝ) * t) ⁻¹' {0}) = {0} := by ext t; simp
    have hΩ : ((fun x ↦ (1 : ℝ) • x) ⁻¹' Ω) = Ω := by ext x; simp
    have hΓ : ((fun x ↦ (1 : ℝ) • x) ⁻¹' Γ) = Γ := by ext x; simp
    rw [hI, hΩ, hΓ] at heq; exact heq
  have hx₀_mem : x₀ ∈ Ω := fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hmom_rep :=
    ((isNonDimMomentumEq_iff.mp hnd.2.2.1) 0 (Set.mem_singleton 0) x₀ hx₀_mem).2.2.2.2.2
  have hcap_x0 : divMatrix (capillaryTensor (ubar 0)) x₀ =
      (4 : ℝ) • EuclideanSpace.single 0 1 := by
    rw [show ubar 0 = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 from funext fun x ↦ by
      simp [ubar, u], hcap_u0 x₀]; norm_num [x₀]
  have hdiff_eq : (-(eu • spatialGrad (pbar 0) x₀) +
        re⁻¹ • divMatrix
          (fun y ↦ newtonViscousStress
            (dimlessLinearProp P.viscosityRatio (ubar 0 y)) 0
            (gradMatrix (vbar 0) y)) x₀ -
        (fr ^ (-2 : ℤ) * dimlessLinearProp P.densityRatio (ubar 0 x₀)) • zDir -
        ((eps / ca) * ((3 / 2 : ℝ) * xiBar)) •
          divMatrix (capillaryTensor (ubar 0)) x₀) -
      (deriv (fun s ↦ dimlessLinearProp P.densityRatio (ubar s x₀) • vbar s x₀) 0 +
        divOuterProd
          (fun y ↦ dimlessLinearProp P.densityRatio (ubar 0 y) • vbar 0 y) (vbar 0) x₀) =
      (((eps / (re * ca)) - (eps / ca)) * ((3 / 2 : ℝ) * xiBar)) •
        divMatrix (capillaryTensor (ubar 0)) x₀ := by
    rw [hmom_rep]; ext i; simp; ring
  refine ⟨hpos, hre, hsol, hnd, hx₀_mem, ?_⟩
  rw [hdiff_eq, hcap_x0]
  simp [eps, re, ca, xiBar, scaleRatio_def, reynoldsNumber_def, capillaryNumber_def, P]; norm_num

/-- **Sign discrepancy in Appendix B slip boundary condition**: on `Γ = {x | x₁ = 0}` with
normal `n = e₁` and linear shear flow `v(x) = (1 - x₁) e₀`, `v` satisfies `IsNonDimSlipBC 1 1 Γ n v`
(`v = -(ε λ̄) ∂_n v_t`), yet violates the opposite-sign formula `v = +(ε λ̄) ∂_n v_t` printed in
Appendix B (`v 0 = e₀ ≠ -e₀`). -/
theorem appB_slipBC_sign_counterexample :
    let Γ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
    let n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 1 1
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (1 - x 1) • EuclideanSpace.single 0 1
    IsNonDimSlipBC 1 1 Γ n v ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ Γ ∧
      v 0 ≠ ((1 * 1 : ℝ) • tangentialNormalDeriv v (n 0) 0) := by
  intro Γ n v
  have htnd : ∀ x : EuclideanSpace ℝ (Fin 2),
      tangentialNormalDeriv v (n x) x = -EuclideanSpace.single 0 1 := fun x ↦ by
    rw [tangentialNormalDeriv_def, show (fun y ↦ tangentialVel (n x) (v y)) = v from
      funext fun y ↦ by
        rw [tangentialVel_def, show v y = (1 - y 1) • EuclideanSpace.single 0 1 from rfl,
          real_inner_smul_left, EuclideanSpace.inner_single_left]; simp [n]]
    have hd : HasFDerivAt v (-((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))) x :=
      (((hasFDerivAt_const (1 : ℝ) x).fun_sub
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).congr_fderiv (by ext w; simp)
    rw [hd.fderiv]; simp [n]
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, rfl, ?_⟩
  · exact ((differentiableAt_const (1 : ℝ)).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt).smul_const _
  · have hx1 : x 1 = 0 := hx
    rw [htnd x]; simp [v, hx1]
  · rw [htnd 0]; intro heq
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq
    simp [v] at h0; norm_num at h0

/-- **Impossibility of the literal Appendix B phase-field equation with missing `ξ` factors**:
whenever `sNum ≠ 0`, `eps ≠ 0`, `xiBar ≠ 0`, `xiBar ≠ 1`, and `eps^2 * xiBar^2 * Δ u ≠ P'(u)`,
the `xiBar ^ 2`-scaled Eq. (13) and the literal Appendix B equation (line 2225)
`xiBar^2 ∂_t u - sNum eps xiBar^2 Δ u + xiBar^2 div(u v) = -sNum eps⁻¹ P'(u)` cannot both hold. -/
theorem appB_phaseField_missing_xi_ne {d : ℕ} {sNum eps xiBar : ℝ}
    (hs : sNum ≠ 0) (heps : eps ≠ 0) (hxi0 : xiBar ≠ 0) (hxi1 : xiBar ≠ 1)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hΔP : eps ^ 2 * xiBar ^ 2 * Δ (u t) x ≠ doubleWellDeriv (u t x)) :
    ¬ (deriv (fun s ↦ u s x) t - (sNum * eps * xiBar) * Δ (u t) x +
          spatialDiv (fun y ↦ u t y • v t y) x =
          -(sNum * eps⁻¹ * xiBar⁻¹) * doubleWellDeriv (u t x) ∧
        xiBar ^ 2 * deriv (fun s ↦ u s x) t - (sNum * eps * xiBar ^ 2) * Δ (u t) x +
          xiBar ^ 2 * spatialDiv (fun y ↦ u t y • v t y) x =
          -(sNum * eps⁻¹) * doubleWellDeriv (u t x)) := by
  rintro ⟨h13, happB⟩
  have h1 := congrArg (xiBar ^ 2 * ·) h13
  have hsub : xiBar ^ 2 * (-(sNum * eps⁻¹ * xiBar⁻¹) * doubleWellDeriv (u t x)) =
      -(sNum * eps⁻¹ * xiBar) * doubleWellDeriv (u t x) := by field_simp
  have hcancel : sNum * eps⁻¹ * (1 - xiBar) *
      (eps ^ 2 * xiBar ^ 2 * Δ (u t) x - doubleWellDeriv (u t x)) = 0 := by
    have hdiff : sNum * eps * xiBar ^ 2 * (1 - xiBar) * Δ (u t) x =
        sNum * eps⁻¹ * (1 - xiBar) * doubleWellDeriv (u t x) := by
      linarith [h1, happB, hsub]
    have hpow : sNum * eps⁻¹ * (1 - xiBar) * (eps ^ 2 * xiBar ^ 2 * Δ (u t) x) =
        sNum * eps * xiBar ^ 2 * (1 - xiBar) * Δ (u t) x := by
      field_simp
    linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs (inv_ne_zero heps)) (sub_ne_zero.mpr hxi1.symm))
    (sub_ne_zero.mpr hΔP) hcancel

/-- Concrete global witness for `appB_phaseField_missing_xi_ne`: with `sNum = 1`, `eps = 1`,
`xiBar = 2`, constant phase `u ≡ 1 / 4`, and linear shear-divergence flow `v(x) = (-3 x₀) e₀`,
`(u, v)` satisfies `IsNonDimAllenCahnEq 1 1 2 Set.univ Set.univ u v` everywhere while violating the
Appendix B equation at every point (`-3 ≠ -3 / 2`). -/
theorem appB_phaseField_missing_xi_counterexample :
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1 / 4
    let v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ EuclideanSpace.single 0 (-3 * x 0)
    IsNonDimAllenCahnEq 1 1 2 Set.univ Set.univ u v ∧
      ∀ t x, (2 : ℝ) ^ 2 * deriv (fun s ↦ u s x) t - (1 * 1 * (2 : ℝ) ^ 2) * Δ (u t) x +
          (2 : ℝ) ^ 2 * spatialDiv (fun y ↦ u t y • v t y) x ≠
        -(1 * (1 : ℝ)⁻¹) * doubleWellDeriv (u t x) := by
  intro u v
  have hP : doubleWellDeriv (1 / 4 : ℝ) = 3 / 2 := by rw [doubleWellDeriv_def]; norm_num
  have hdiv : ∀ t x, spatialDiv (fun y ↦ u t y • v t y) x = -(3 / 4 : ℝ) := fun t x ↦ by
    have hpd := partialDeriv_affine_quad0 (a := 0) (b := -(3 / 4)) (c := 0) (d₀ := 0)
      (f := fun y ↦ (u t y • v t y) 0) (fun y ↦ by simp [u, v]; ring) x
    rw [spatialDiv_apply, Fin.sum_univ_two, hpd.1,
      show (fun y ↦ (u t y • v t y) 1) = fun _ ↦ (0 : ℝ) from funext fun y ↦ by simp [u, v],
      partialDeriv_const, add_zero]; ring
  have hdt0 : ∀ t x, deriv (fun s ↦ u s x) t = 0 := fun t x ↦ by
    rw [show (fun s ↦ u s x) = fun _ ↦ (1 / 4 : ℝ) from rfl, deriv_const]
  have hΔ0 : ∀ t x, Δ (u t) x = 0 := fun t x ↦ by
    rw [show u t = fun _ ↦ (1 / 4 : ℝ) from rfl, congrFun (laplacian_const (c := (1 / 4 : ℝ))) x]
    simp
  refine ⟨?_, fun t x ↦ ?_⟩
  · rw [isNonDimAllenCahnEq_iff]; intro t _ x _
    have hv_diff : DifferentiableAt ℝ (v t) x := by
      rw [show v t = fun y : EuclideanSpace ℝ (Fin 2) ↦
          (-3 * y 0) • EuclideanSpace.single 0 1 from funext fun y ↦ by
        ext i; fin_cases i <;> simp [v]]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.const_mul
        (-3 : ℝ)).smul_const _
    refine ⟨contDiffAt_const, hv_diff, differentiableAt_const _, ?_⟩
    rw [hdt0 t x, hΔ0 t x, hdiv t x, hP]; norm_num
  · rw [hdt0 t x, hΔ0 t x, hdiv t x, hP]; norm_num

end ErrataWitnesses

end Papers.arxiv_2306_17644
