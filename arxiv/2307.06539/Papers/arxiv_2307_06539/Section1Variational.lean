module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Cao, Xiao Chen, "Domain Wall Solution
   Arising in Abelian Higgs Model Subject to Born-Infeld Theory of Electrodynamics",
   arXiv:2307.06539 (v1), https://arxiv.org/abs/2307.06539v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2307_06539.Section1
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrated Vorticity Vanishing and Born-Infeld Euler-Lagrange Equations

Complementary variational results for the two-dimensional static Abelian Higgs model coupled to
Born-Infeld electrodynamics: derivation of the integrated vorticity-flux vanishing identity from
far-field decay of the gauge-invariant current, the resulting Bogomol'nyi energy lower bound and
saturation equivalence, second-order covariant derivatives, the derivative of the self-dual
potential, and verification that solutions of the first-order Bogomol'nyi system solve the
second-order Born-Infeld Abelian Higgs Euler-Lagrange equations.

## Main declarations

- `integral_vorticityTerm_sub_fieldStrength_eq_zero`: vanishing of the planar integral of
  $i(D_1\phi\overline{D_2\phi} - \overline{D_1\phi}D_2\phi) - |\phi|^2 F_{12}$ under
  integrability and far-field decay of the gauge currents $J_1, J_2$.
- `bogomolnyi_energy_lower_bound_of_decay`,
  `bogomolnyi_energy_eq_iff_isBogomolnyiSystem_of_decay`: integrated Bogomol'nyi energy bound
  and saturation criterion deduced directly from current decay.
- `secondCovDeriv1`, `secondCovDeriv2`: second-order covariant derivatives $D_1 D_1\phi$ and
  $D_2 D_2\phi$.
- `bornInfeldPotentialDeriv`, `hasDerivAt_bornInfeldPotential`: derivative $V'(s)$ of the
  self-dual Born-Infeld Higgs potential.
- `IsBornInfeldEulerLagrange`, `isBornInfeldEulerLagrange_of_isBogomolnyiSystem`: second-order
  Born-Infeld Abelian Higgs Euler-Lagrange system and its derivation from the first-order
  Bogomol'nyi equations.

## Source correspondence

- `main.tex` (`arXiv:2307.06539v1`), Section 1:
  equations (1.3)-(1.4), (1.8)-(1.13).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_06539

open Set Filter Topology MeasureTheory

/-! ### 1. Integrated Vorticity-Flux Vanishing from Current Decay -/

private lemma hasDerivAt_fst_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} {x : ℝ × ℝ} (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t ↦ g (t, x.2)) (fderiv ℝ g x (1, 0)) x.1 :=
  hg.hasFDerivAt.comp_hasDerivAt x.1 ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))

private lemma hasDerivAt_snd_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} {x : ℝ × ℝ} (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t ↦ g (x.1, t)) (fderiv ℝ g x (0, 1)) x.2 :=
  hg.hasFDerivAt.comp_hasDerivAt x.2 ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))

private lemma hasDerivAt_covDeriv2_fst {φ : ℝ × ℝ → ℂ} {A₂ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA₂ : ContDiff ℝ 1 A₂) (x : ℝ × ℝ) :
    HasDerivAt (fun t ↦ covDeriv2 φ A₂ (t, x.2))
      (fderiv ℝ (fderiv ℝ φ) x (1, 0) (0, 1) -
        Complex.I * ((fderiv ℝ A₂ x (1, 0) : ℂ) * φ x +
          (A₂ x : ℂ) * fderiv ℝ φ x (1, 0))) x.1 := by
  have hφ_d : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hA₂_d : Differentiable ℝ A₂ := hA₂.differentiable (by simp)
  have hφ'_d : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hmixed : HasDerivAt (fun t ↦ fderiv ℝ φ (t, x.2) (0, 1))
      (fderiv ℝ (fderiv ℝ φ) x (1, 0) (0, 1)) x.1 := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℂ (0, 1)).hasFDerivAt.comp x
        (hφ'_d x).hasFDerivAt).comp_hasDerivAt x.1
        ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))
  have hprod : HasDerivAt (fun t ↦ (A₂ (t, x.2) : ℂ) * φ (t, x.2))
      ((fderiv ℝ A₂ x (1, 0) : ℂ) * φ x + (A₂ x : ℂ) * fderiv ℝ φ x (1, 0)) x.1 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x.1 (hasDerivAt_fst_slice (hA₂_d x))).mul
      (hasDerivAt_fst_slice (hφ_d x))
  refine (hmixed.sub (hprod.const_mul Complex.I)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp
  rw [covDeriv2_def, (hasDerivAt_snd_slice (hφ_d (t, x.2))).deriv]
  ring

private lemma hasDerivAt_covDeriv1_snd {φ : ℝ × ℝ → ℂ} {A₁ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA₁ : ContDiff ℝ 1 A₁) (x : ℝ × ℝ) :
    HasDerivAt (fun t ↦ covDeriv1 φ A₁ (x.1, t))
      (fderiv ℝ (fderiv ℝ φ) x (0, 1) (1, 0) -
        Complex.I * ((fderiv ℝ A₁ x (0, 1) : ℂ) * φ x +
          (A₁ x : ℂ) * fderiv ℝ φ x (0, 1))) x.2 := by
  have hφ_d : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hA₁_d : Differentiable ℝ A₁ := hA₁.differentiable (by simp)
  have hφ'_d : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hmixed : HasDerivAt (fun t ↦ fderiv ℝ φ (x.1, t) (1, 0))
      (fderiv ℝ (fderiv ℝ φ) x (0, 1) (1, 0)) x.2 := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℂ (1, 0)).hasFDerivAt.comp x
        (hφ'_d x).hasFDerivAt).comp_hasDerivAt x.2
        ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))
  have hprod : HasDerivAt (fun t ↦ (A₁ (x.1, t) : ℂ) * φ (x.1, t))
      ((fderiv ℝ A₁ x (0, 1) : ℂ) * φ x + (A₁ x : ℂ) * fderiv ℝ φ x (0, 1)) x.2 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x.2 (hasDerivAt_snd_slice (hA₁_d x))).mul
      (hasDerivAt_snd_slice (hφ_d x))
  refine (hmixed.sub (hprod.const_mul Complex.I)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp
  rw [covDeriv1_def, (hasDerivAt_fst_slice (hφ_d (x.1, t))).deriv]
  ring

private lemma differentiableAt_gaugeCurrent2_fst {φ : ℝ × ℝ → ℂ} {A₂ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA₂ : ContDiff ℝ 1 A₂) (t y : ℝ) :
    DifferentiableAt ℝ (fun s ↦ gaugeCurrent2 φ A₂ (s, y)) t := by
  have hφ_d : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hstar : HasDerivAt (fun s ↦ starRingEnd ℂ (φ (s, y)))
      (starRingEnd ℂ (fderiv ℝ φ (t, y) (1, 0))) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_fst_slice (hφ_d (t, y)))
  have hprod := hstar.mul (hasDerivAt_covDeriv2_fst hφ hA₂ (t, y))
  have him : HasDerivAt (fun s ↦ gaugeCurrent2 φ A₂ (s, y))
      (Complex.imCLM (starRingEnd ℂ (fderiv ℝ φ (t, y) (1, 0)) * covDeriv2 φ A₂ (t, y) +
        starRingEnd ℂ (φ (t, y)) *
          (fderiv ℝ (fderiv ℝ φ) (t, y) (1, 0) (0, 1) -
            Complex.I * ((fderiv ℝ A₂ (t, y) (1, 0) : ℂ) * φ (t, y) +
              (A₂ (t, y) : ℂ) * fderiv ℝ φ (t, y) (1, 0))))) t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hprod).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp; rw [gaugeCurrent2_def])
  exact him.differentiableAt

private lemma differentiableAt_gaugeCurrent1_snd {φ : ℝ × ℝ → ℂ} {A₁ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA₁ : ContDiff ℝ 1 A₁) (x t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ gaugeCurrent1 φ A₁ (x, s)) t := by
  have hφ_d : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hstar : HasDerivAt (fun s ↦ starRingEnd ℂ (φ (x, s)))
      (starRingEnd ℂ (fderiv ℝ φ (x, t) (0, 1))) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_snd_slice (hφ_d (x, t)))
  have hprod := hstar.mul (hasDerivAt_covDeriv1_snd hφ hA₁ (x, t))
  have him : HasDerivAt (fun s ↦ gaugeCurrent1 φ A₁ (x, s))
      (Complex.imCLM (starRingEnd ℂ (fderiv ℝ φ (x, t) (0, 1)) * covDeriv1 φ A₁ (x, t) +
        starRingEnd ℂ (φ (x, t)) *
          (fderiv ℝ (fderiv ℝ φ) (x, t) (0, 1) (1, 0) -
            Complex.I * ((fderiv ℝ A₁ (x, t) (0, 1) : ℂ) * φ (x, t) +
              (A₁ (x, t) : ℂ) * fderiv ℝ φ (x, t) (0, 1))))) t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hprod).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp; rw [gaugeCurrent1_def])
  exact him.differentiableAt

/-- For $C^2$ scalar fields and $C^1$ gauge potentials whose gauge-invariant current derivatives
are integrable on $\mathbb{R}^2$ and whose current components vanish at infinity along every line,
the vorticity-flux difference integrand is integrable with integral zero. -/
theorem integral_vorticityTerm_sub_fieldStrength_eq_zero
    {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA₁ : ContDiff ℝ 1 A₁) (hA₂ : ContDiff ℝ 1 A₂)
    (hJ2_int :
      Integrable (fun x : ℝ × ℝ ↦ deriv (fun t ↦ gaugeCurrent2 φ A₂ (t, x.2)) x.1) volume)
    (hJ1_int :
      Integrable (fun x : ℝ × ℝ ↦ deriv (fun t ↦ gaugeCurrent1 φ A₁ (x.1, t)) x.2) volume)
    (hJ2_tend : ∀ y : ℝ, Tendsto (fun t ↦ gaugeCurrent2 φ A₂ (t, y)) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ gaugeCurrent2 φ A₂ (t, y)) atTop (𝓝 0))
    (hJ1_tend : ∀ x : ℝ, Tendsto (fun t ↦ gaugeCurrent1 φ A₁ (x, t)) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ gaugeCurrent1 φ A₁ (x, t)) atTop (𝓝 0)) :
    Integrable
      (fun x ↦ vorticityTerm φ A₁ A₂ x - Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x)
      volume ∧
    ∫ x, (vorticityTerm φ A₁ A₂ x - Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x) = 0 := by
  let dJ2 : ℝ × ℝ → ℝ := fun x ↦ deriv (fun t ↦ gaugeCurrent2 φ A₂ (t, x.2)) x.1
  let dJ1 : ℝ × ℝ → ℝ := fun x ↦ deriv (fun t ↦ gaugeCurrent1 φ A₁ (x.1, t)) x.2
  have heq : ∀ x, vorticityTerm φ A₁ A₂ x - Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x =
      dJ2 x - dJ1 x :=
    vorticityTerm_sub_fieldStrength_eq_curl hφ hA₁ hA₂
  have hvort_int : Integrable
      (fun x ↦ vorticityTerm φ A₁ A₂ x - Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x)
      volume :=
    (hJ2_int.sub hJ1_int).congr (Filter.Eventually.of_forall fun x ↦ (heq x).symm)
  have hJ2_prod : Integrable dJ2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rwa [← Measure.volume_eq_prod]
  have hJ1_prod : Integrable dJ1 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rwa [← Measure.volume_eq_prod]
  have hzero2 : ∀ᵐ y ∂(volume : Measure ℝ), ∫ t, dJ2 (t, y) = 0 := by
    filter_upwards [hJ2_prod.prod_left_ae] with y hy
    have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto
      (fun t ↦ (differentiableAt_gaugeCurrent2_fst hφ hA₂ t y).hasDerivAt) hy
      (hJ2_tend y).1 (hJ2_tend y).2
    simpa [dJ2] using hftc
  have hzero1 : ∀ᵐ x ∂(volume : Measure ℝ), ∫ t, dJ1 (x, t) = 0 := by
    filter_upwards [hJ1_prod.prod_right_ae] with x hx
    have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto
      (fun t ↦ (differentiableAt_gaugeCurrent1_snd hφ hA₁ x t).hasDerivAt) hx
      (hJ1_tend x).1 (hJ1_tend x).2
    simpa [dJ1] using hftc
  have hint2 : ∫ x, dJ2 x = 0 := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm dJ2 hJ2_prod,
      integral_congr_ae hzero2, integral_zero]
  have hint1 : ∫ x, dJ1 x = 0 := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod dJ1 hJ1_prod,
      integral_congr_ae hzero1, integral_zero]
  refine ⟨hvort_int, ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall heq), integral_sub hJ2_int hJ1_int,
    hint2, hint1, sub_zero]

/-- Integrated Bogomol'nyi energy lower bound on $\mathbb{R}^2$ deduced from integrability and
far-field vanishing of the gauge-invariant current. -/
theorem bogomolnyi_energy_lower_bound_of_decay {β sgn : ℝ} (hβ : 0 < β) (hsgn : sgn ^ 2 = 1)
    {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA₁ : ContDiff ℝ 1 A₁) (hA₂ : ContDiff ℝ 1 A₂)
    (hrad : ∀ x, 0 ≤ bornInfeldFieldRadical β (Complex.normSq (φ x)))
    (hH_int : Integrable (bornInfeldHamiltonian β φ A₁ A₂) volume)
    (hF_int : Integrable (fieldStrength12 A₁ A₂) volume)
    (hJ2_int :
      Integrable (fun x : ℝ × ℝ ↦ deriv (fun t ↦ gaugeCurrent2 φ A₂ (t, x.2)) x.1) volume)
    (hJ1_int :
      Integrable (fun x : ℝ × ℝ ↦ deriv (fun t ↦ gaugeCurrent1 φ A₁ (x.1, t)) x.2) volume)
    (hJ2_tend : ∀ y : ℝ, Tendsto (fun t ↦ gaugeCurrent2 φ A₂ (t, y)) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ gaugeCurrent2 φ A₂ (t, y)) atTop (𝓝 0))
    (hJ1_tend : ∀ x : ℝ, Tendsto (fun t ↦ gaugeCurrent1 φ A₁ (x, t)) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ gaugeCurrent1 φ A₁ (x, t)) atTop (𝓝 0)) :
    (sgn / 2) * ∫ x, fieldStrength12 A₁ A₂ x ≤ ∫ x, bornInfeldHamiltonian β φ A₁ A₂ x := by
  obtain ⟨hvort_int, hvort_zero⟩ :=
    integral_vorticityTerm_sub_fieldStrength_eq_zero hφ hA₁ hA₂ hJ2_int hJ1_int hJ2_tend hJ1_tend
  exact bogomolnyi_energy_lower_bound hβ hsgn hrad hH_int hF_int hvort_int hvort_zero

/-- Saturation of the Bogomol'nyi energy lower bound on $\mathbb{R}^2$ under current decay holds
if and only if `IsBogomolnyiSystem β sgn φ A₁ A₂` holds everywhere. -/
theorem bogomolnyi_energy_eq_iff_isBogomolnyiSystem_of_decay {β sgn : ℝ} (hβ : 0 < β)
    (hsgn : sgn ^ 2 = 1) {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA₁ : ContDiff ℝ 1 A₁) (hA₂ : ContDiff ℝ 1 A₂)
    (hrad : ∀ x, 0 ≤ bornInfeldFieldRadical β (Complex.normSq (φ x)))
    (hH_int : Integrable (bornInfeldHamiltonian β φ A₁ A₂) volume)
    (hF_int : Integrable (fieldStrength12 A₁ A₂) volume)
    (hJ2_int :
      Integrable (fun x : ℝ × ℝ ↦ deriv (fun t ↦ gaugeCurrent2 φ A₂ (t, x.2)) x.1) volume)
    (hJ1_int :
      Integrable (fun x : ℝ × ℝ ↦ deriv (fun t ↦ gaugeCurrent1 φ A₁ (x.1, t)) x.2) volume)
    (hJ2_tend : ∀ y : ℝ, Tendsto (fun t ↦ gaugeCurrent2 φ A₂ (t, y)) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ gaugeCurrent2 φ A₂ (t, y)) atTop (𝓝 0))
    (hJ1_tend : ∀ x : ℝ, Tendsto (fun t ↦ gaugeCurrent1 φ A₁ (x, t)) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ gaugeCurrent1 φ A₁ (x, t)) atTop (𝓝 0)) :
    ∫ x, bornInfeldHamiltonian β φ A₁ A₂ x = (sgn / 2) * ∫ x, fieldStrength12 A₁ A₂ x ↔
      IsBogomolnyiSystem β sgn φ A₁ A₂ := by
  obtain ⟨hvort_int, hvort_zero⟩ :=
    integral_vorticityTerm_sub_fieldStrength_eq_zero hφ hA₁ hA₂ hJ2_int hJ1_int hJ2_tend hJ1_tend
  exact bogomolnyi_energy_eq_iff_of_contDiff hβ hsgn (hφ.of_le (by norm_num)) hA₁ hA₂ hrad
    hH_int hF_int hvort_int hvort_zero

/-! ### 2. Born-Infeld Abelian Higgs Euler-Lagrange Equations -/

/-- Second gauge-covariant derivative $D_1 D_1 \phi = (\partial_1 - i A_1) D_1 \phi$. -/
noncomputable def secondCovDeriv1 (φ : ℝ × ℝ → ℂ) (A₁ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℂ :=
  deriv (fun t ↦ covDeriv1 φ A₁ (t, x.2)) x.1 - Complex.I * (A₁ x : ℂ) * covDeriv1 φ A₁ x

/-- Defining equality for `secondCovDeriv1`. -/
theorem secondCovDeriv1_def (φ : ℝ × ℝ → ℂ) (A₁ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    secondCovDeriv1 φ A₁ x =
      deriv (fun t ↦ covDeriv1 φ A₁ (t, x.2)) x.1 -
        Complex.I * (A₁ x : ℂ) * covDeriv1 φ A₁ x := by rfl

/-- Second gauge-covariant derivative $D_2 D_2 \phi = (\partial_2 - i A_2) D_2 \phi$. -/
noncomputable def secondCovDeriv2 (φ : ℝ × ℝ → ℂ) (A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℂ :=
  deriv (fun t ↦ covDeriv2 φ A₂ (x.1, t)) x.2 - Complex.I * (A₂ x : ℂ) * covDeriv2 φ A₂ x

/-- Defining equality for `secondCovDeriv2`. -/
theorem secondCovDeriv2_def (φ : ℝ × ℝ → ℂ) (A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    secondCovDeriv2 φ A₂ x =
      deriv (fun t ↦ covDeriv2 φ A₂ (x.1, t)) x.2 -
        Complex.I * (A₂ x : ℂ) * covDeriv2 φ A₂ x := by rfl

/-- Derivative $V'(s) = \frac{s - 1}{4\sqrt{1 - \frac{\beta}{4}(s - 1)^2}}$ of the self-dual
Born-Infeld Higgs potential with respect to $s = |\phi|^2$. -/
noncomputable def bornInfeldPotentialDeriv (β s : ℝ) : ℝ :=
  (s - 1) / (4 * Real.sqrt (bornInfeldFieldRadical β s))

/-- Defining equality for `bornInfeldPotentialDeriv`. -/
theorem bornInfeldPotentialDeriv_def (β s : ℝ) :
    bornInfeldPotentialDeriv β s =
      (s - 1) / (4 * Real.sqrt (bornInfeldFieldRadical β s)) := by rfl

/-- Pointwise derivative of `bornInfeldPotential β` on the locus where $\beta \ne 0$ and the
Born-Infeld radical $1 - \frac{\beta}{4}(s - 1)^2$ is strictly positive. -/
theorem hasDerivAt_bornInfeldPotential {β s : ℝ} (hβ : β ≠ 0)
    (hr : 0 < bornInfeldFieldRadical β s) :
    HasDerivAt (bornInfeldPotential β) (bornInfeldPotentialDeriv β s) s := by
  have hsub : HasDerivAt (fun u : ℝ ↦ u - 1) 1 s := (hasDerivAt_id s).sub_const 1
  have hsq : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2) (2 * (s - 1)) s := by
    rw [show (fun u : ℝ ↦ (u - 1) ^ 2) = (fun u ↦ u - 1) ^ 2 from rfl]
    exact (hsub.pow 2).congr_deriv (by norm_num)
  have hrad : HasDerivAt (bornInfeldFieldRadical β) (-(β / 2) * (s - 1)) s := by
    have hfn : bornInfeldFieldRadical β = fun u ↦ 1 - (β / 4) * (u - 1) ^ 2 :=
      funext (bornInfeldFieldRadical_def β)
    rw [hfn]
    exact ((hsq.const_mul (β / 4)).const_sub 1).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun u ↦ Real.sqrt (bornInfeldFieldRadical β u))
      ((-(β / 2) * (s - 1)) / (2 * Real.sqrt (bornInfeldFieldRadical β s))) s :=
    hrad.sqrt hr.ne'
  have hpot : HasDerivAt (bornInfeldPotential β)
      ((-((-(β / 2) * (s - 1)) / (2 * Real.sqrt (bornInfeldFieldRadical β s)))) / β) s := by
    have hfn : bornInfeldPotential β = fun u ↦ (1 - Real.sqrt (bornInfeldFieldRadical β u)) / β :=
      funext (bornInfeldPotential_def β)
    rw [hfn]
    exact (hsqrt.const_sub 1).div_const β
  refine hpot.congr_deriv ?_
  rw [bornInfeldPotentialDeriv_def]
  have hsqrt_ne : Real.sqrt (bornInfeldFieldRadical β s) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  field_simp [hβ, hsqrt_ne]
  ring

/-- Second-order static two-dimensional Born-Infeld Abelian Higgs Euler-Lagrange equations with
scalar potential derivative $V'$. -/
def IsBornInfeldEulerLagrange (β : ℝ) (V' : ℝ → ℝ) (φ : ℝ × ℝ → ℂ)
    (A₁ A₂ : ℝ × ℝ → ℝ) : Prop :=
  ∀ x : ℝ × ℝ,
    0 < 1 + β * (fieldStrength12 A₁ A₂ x) ^ 2 ∧
    secondCovDeriv1 φ A₁ x + secondCovDeriv2 φ A₂ x =
      2 * (V' (Complex.normSq (φ x)) : ℂ) * φ x ∧
    deriv (fun t ↦ fieldStrength12 A₁ A₂ (x.1, t) /
      Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ (x.1, t)) ^ 2)) x.2 =
        (Complex.I / 2 * (φ x * starRingEnd ℂ (covDeriv1 φ A₁ x) -
          starRingEnd ℂ (φ x) * covDeriv1 φ A₁ x)).re ∧
    deriv (fun t ↦ -fieldStrength12 A₁ A₂ (t, x.2) /
      Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ (t, x.2)) ^ 2)) x.1 =
        (Complex.I / 2 * (φ x * starRingEnd ℂ (covDeriv2 φ A₂ x) -
          starRingEnd ℂ (φ x) * covDeriv2 φ A₂ x)).re

/-- Defining equality for `IsBornInfeldEulerLagrange`. -/
theorem isBornInfeldEulerLagrange_def (β : ℝ) (V' : ℝ → ℝ) (φ : ℝ × ℝ → ℂ)
    (A₁ A₂ : ℝ × ℝ → ℝ) :
    IsBornInfeldEulerLagrange β V' φ A₁ A₂ =
      (∀ x : ℝ × ℝ,
        0 < 1 + β * (fieldStrength12 A₁ A₂ x) ^ 2 ∧
        secondCovDeriv1 φ A₁ x + secondCovDeriv2 φ A₂ x =
          2 * (V' (Complex.normSq (φ x)) : ℂ) * φ x ∧
        deriv (fun t ↦ fieldStrength12 A₁ A₂ (x.1, t) /
          Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ (x.1, t)) ^ 2)) x.2 =
            (Complex.I / 2 * (φ x * starRingEnd ℂ (covDeriv1 φ A₁ x) -
              starRingEnd ℂ (φ x) * covDeriv1 φ A₁ x)).re ∧
        deriv (fun t ↦ -fieldStrength12 A₁ A₂ (t, x.2) /
          Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ (t, x.2)) ^ 2)) x.1 =
            (Complex.I / 2 * (φ x * starRingEnd ℂ (covDeriv2 φ A₂ x) -
              starRingEnd ℂ (φ x) * covDeriv2 φ A₂ x)).re) := by rfl

private lemma covDeriv_commutator {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA₁ : ContDiff ℝ 1 A₁) (hA₂ : ContDiff ℝ 1 A₂) (x : ℝ × ℝ) :
    (deriv (fun t ↦ covDeriv2 φ A₂ (t, x.2)) x.1 -
      Complex.I * (A₁ x : ℂ) * covDeriv2 φ A₂ x) -
    (deriv (fun t ↦ covDeriv1 φ A₁ (x.1, t)) x.2 -
      Complex.I * (A₂ x : ℂ) * covDeriv1 φ A₁ x) =
      -Complex.I * (fieldStrength12 A₁ A₂ x : ℂ) * φ x := by
  have hφ_d : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hA₁_d : Differentiable ℝ A₁ := hA₁.differentiable (by simp)
  have hA₂_d : Differentiable ℝ A₂ := hA₂.differentiable (by simp)
  have hsymm : fderiv ℝ (fderiv ℝ φ) x (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ φ) x (0, 1) (1, 0) :=
    (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
  rw [(hasDerivAt_covDeriv2_fst hφ hA₂ x).deriv, (hasDerivAt_covDeriv1_snd hφ hA₁ x).deriv,
    hsymm, covDeriv1_def, covDeriv2_def, fieldStrength12_def,
    (hasDerivAt_fst_slice (hφ_d x)).deriv, (hasDerivAt_snd_slice (hφ_d x)).deriv,
    (hasDerivAt_fst_slice (hA₂_d x)).deriv, (hasDerivAt_snd_slice (hA₁_d x)).deriv]
  simp only [Complex.ofReal_sub]
  ring

private lemma hasDerivAt_normSq_fst {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ) (x : ℝ × ℝ) :
    HasDerivAt (fun t ↦ Complex.normSq (φ (t, x.2)))
      (2 * (starRingEnd ℂ (φ x) * fderiv ℝ φ x (1, 0)).re) x.1 := by
  have hslice := hasDerivAt_fst_slice (hφ x)
  have hconj : HasDerivAt (fun t ↦ starRingEnd ℂ (φ (t, x.2)))
      (starRingEnd ℂ (fderiv ℝ φ x (1, 0))) x.1 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x.1 hslice
  have hre : HasDerivAt (fun t ↦ Complex.normSq (φ (t, x.2)))
      (Complex.reCLM (starRingEnd ℂ (fderiv ℝ φ x (1, 0)) * φ x +
        starRingEnd ℂ (φ x) * fderiv ℝ φ x (1, 0))) x.1 :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x.1 (hconj.mul hslice)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp
        simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring)
  refine hre.congr_deriv ?_
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

private lemma hasDerivAt_normSq_snd {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ) (x : ℝ × ℝ) :
    HasDerivAt (fun t ↦ Complex.normSq (φ (x.1, t)))
      (2 * (starRingEnd ℂ (φ x) * fderiv ℝ φ x (0, 1)).re) x.2 := by
  have hslice := hasDerivAt_snd_slice (hφ x)
  have hconj : HasDerivAt (fun t ↦ starRingEnd ℂ (φ (x.1, t)))
      (starRingEnd ℂ (fderiv ℝ φ x (0, 1))) x.2 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x.2 hslice
  have hre : HasDerivAt (fun t ↦ Complex.normSq (φ (x.1, t)))
      (Complex.reCLM (starRingEnd ℂ (fderiv ℝ φ x (0, 1)) * φ x +
        starRingEnd ℂ (φ x) * fderiv ℝ φ x (0, 1))) x.2 :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x.2 (hconj.mul hslice)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp
        simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring)
  refine hre.congr_deriv ?_
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Every $C^2$ solution of the first-order self-dual Bogomol'nyi system solves the
second-order static Born-Infeld Abelian Higgs Euler-Lagrange equations with potential derivative
`bornInfeldPotentialDeriv β`. -/
theorem isBornInfeldEulerLagrange_of_isBogomolnyiSystem {β sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA₁ : ContDiff ℝ 2 A₁) (hA₂ : ContDiff ℝ 2 A₂)
    (hbog : IsBogomolnyiSystem β sgn φ A₁ A₂) :
    IsBornInfeldEulerLagrange β (bornInfeldPotentialDeriv β) φ A₁ A₂ := by
  have hφ_d : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hA₁_1 : ContDiff ℝ 1 A₁ := hA₁.of_le (by norm_num)
  have hA₂_1 : ContDiff ℝ 1 A₂ := hA₂.of_le (by norm_num)
  have hbog_pt := (isBogomolnyiSystem_def β sgn φ A₁ A₂).mp hbog
  have hcomp_pt := (isCompressedBogomolnyi_def β sgn φ A₁ A₂).mp
    ((isBogomolnyiSystem_iff_isCompressedBogomolnyi hsgn φ A₁ A₂).mp hbog)
  have hF_pos : ∀ y, 0 < 1 + β * (fieldStrength12 A₁ A₂ y) ^ 2 := fun y ↦ by
    have hprod := sub_eq_zero.mp (hbog_pt y).2.1
    by_contra hle
    push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle, zero_mul] at hprod
    norm_num at hprod
  have hD1_eq : ∀ y, covDeriv1 φ A₁ y = -((sgn : ℂ) * Complex.I) * covDeriv2 φ A₂ y := fun y ↦ by
    linear_combination (hbog_pt y).2.2
  have hD2_eq : ∀ y, covDeriv2 φ A₂ y = (sgn : ℂ) * Complex.I * covDeriv1 φ A₁ y := fun y ↦ by
    have hsgnC : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn
    have hmul := congrArg ((sgn : ℂ) * Complex.I * ·) (hbog_pt y).2.2
    simp only [mul_add, mul_zero] at hmul
    have hid : (sgn : ℂ) * Complex.I * ((sgn : ℂ) * Complex.I * covDeriv2 φ A₂ y) =
        -covDeriv2 φ A₂ y := by
      calc (sgn : ℂ) * Complex.I * ((sgn : ℂ) * Complex.I * covDeriv2 φ A₂ y)
        _ = (sgn : ℂ) ^ 2 * Complex.I ^ 2 * covDeriv2 φ A₂ y := by ring
        _ = -covDeriv2 φ A₂ y := by rw [hsgnC, Complex.I_sq]; ring
    rw [hid] at hmul
    linear_combination -hmul
  have hratio : ∀ y,
      fieldStrength12 A₁ A₂ y / Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2) =
        sgn * (1 - Complex.normSq (φ y)) / 2 := fun y ↦ by
    have hS_pos : 0 < Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2) :=
      Real.sqrt_pos.mpr (hF_pos y)
    have h1 := (hbog_pt y).1
    rw [div_eq_iff hS_pos.ne']
    linarith
  rw [isBornInfeldEulerLagrange_def]
  intro x
  refine ⟨hF_pos x, ?_, ?_, ?_⟩
  · have h21 : secondCovDeriv1 φ A₁ x =
        -((sgn : ℂ) * Complex.I) *
          (deriv (fun t ↦ covDeriv2 φ A₂ (t, x.2)) x.1 -
            Complex.I * (A₁ x : ℂ) * covDeriv2 φ A₂ x) := by
      rw [secondCovDeriv1_def]
      have hfun : (fun t ↦ covDeriv1 φ A₁ (t, x.2)) =
          fun t ↦ -((sgn : ℂ) * Complex.I) * covDeriv2 φ A₂ (t, x.2) :=
        funext fun t ↦ hD1_eq (t, x.2)
      have hd := hasDerivAt_covDeriv2_fst hφ hA₂_1 x
      rw [hfun, (hd.const_mul (-((sgn : ℂ) * Complex.I))).deriv, hd.deriv, hD1_eq x]
      ring
    have h22 : secondCovDeriv2 φ A₂ x =
        (sgn : ℂ) * Complex.I *
          (deriv (fun t ↦ covDeriv1 φ A₁ (x.1, t)) x.2 -
            Complex.I * (A₂ x : ℂ) * covDeriv1 φ A₁ x) := by
      rw [secondCovDeriv2_def]
      have hfun : (fun t ↦ covDeriv2 φ A₂ (x.1, t)) =
          fun t ↦ (sgn : ℂ) * Complex.I * covDeriv1 φ A₁ (x.1, t) :=
        funext fun t ↦ hD2_eq (x.1, t)
      have hd := hasDerivAt_covDeriv1_snd hφ hA₁_1 x
      rw [hfun, (hd.const_mul ((sgn : ℂ) * Complex.I)).deriv, hd.deriv, hD2_eq x]
      ring
    have hsum : secondCovDeriv1 φ A₁ x + secondCovDeriv2 φ A₂ x =
        -(sgn : ℂ) * (fieldStrength12 A₁ A₂ x : ℂ) * φ x := by
      rw [h21, h22]
      calc -((sgn : ℂ) * Complex.I) * (deriv (fun t ↦ covDeriv2 φ A₂ (t, x.2)) x.1 -
              Complex.I * (A₁ x : ℂ) * covDeriv2 φ A₂ x) +
            (sgn : ℂ) * Complex.I * (deriv (fun t ↦ covDeriv1 φ A₁ (x.1, t)) x.2 -
              Complex.I * (A₂ x : ℂ) * covDeriv1 φ A₁ x)
        _ = -((sgn : ℂ) * Complex.I) * (-Complex.I * (fieldStrength12 A₁ A₂ x : ℂ) * φ x) := by
            rw [← covDeriv_commutator hφ hA₁_1 hA₂_1 x]; ring
        _ = -(sgn : ℂ) * (fieldStrength12 A₁ A₂ x : ℂ) * φ x := by
            rw [show -((sgn : ℂ) * Complex.I) *
              (-Complex.I * (fieldStrength12 A₁ A₂ x : ℂ) * φ x) =
                (sgn : ℂ) * Complex.I ^ 2 * (fieldStrength12 A₁ A₂ x : ℂ) * φ x by ring,
              Complex.I_sq]
            ring
    obtain ⟨_, hFx, _⟩ := hcomp_pt x
    have hcoeff : -sgn * fieldStrength12 A₁ A₂ x =
        2 * bornInfeldPotentialDeriv β (Complex.normSq (φ x)) := by
      rw [hFx, bornInfeldPotentialDeriv_def]
      ring_nf
      rw [hsgn]
      ring
    rw [hsum, show -(sgn : ℂ) * (fieldStrength12 A₁ A₂ x : ℂ) =
      ((-sgn * fieldStrength12 A₁ A₂ x : ℝ) : ℂ) by push_cast; ring, hcoeff]
    push_cast
    ring
  · have hfun :
        (fun t ↦ fieldStrength12 A₁ A₂ (x.1, t) /
          Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ (x.1, t)) ^ 2)) =
        fun t ↦ sgn * (1 - Complex.normSq (φ (x.1, t))) / 2 :=
      funext fun t ↦ hratio (x.1, t)
    have hderiv : HasDerivAt (fun t ↦ sgn * (1 - Complex.normSq (φ (x.1, t))) / 2)
        (-sgn * (starRingEnd ℂ (φ x) * fderiv ℝ φ x (0, 1)).re) x.2 :=
      ((((hasDerivAt_normSq_snd hφ_d x).const_sub 1).const_mul sgn).div_const 2).congr_deriv
        (by ring)
    rw [hfun, hderiv.deriv,
      show fderiv ℝ φ x (0, 1) = covDeriv2 φ A₂ x + Complex.I * (A₂ x : ℂ) * φ x by
        rw [covDeriv2_def, (hasDerivAt_snd_slice (hφ_d x)).deriv]; ring,
      hD2_eq x]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring_nf
    rw [hsgn]
    ring
  · have hfun :
        (fun t ↦ -fieldStrength12 A₁ A₂ (t, x.2) /
          Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ (t, x.2)) ^ 2)) =
        fun t ↦ sgn * (Complex.normSq (φ (t, x.2)) - 1) / 2 :=
      funext fun t ↦ by rw [neg_div, hratio (t, x.2)]; ring
    have hderiv : HasDerivAt (fun t ↦ sgn * (Complex.normSq (φ (t, x.2)) - 1) / 2)
        (sgn * (starRingEnd ℂ (φ x) * fderiv ℝ φ x (1, 0)).re) x.1 :=
      ((((hasDerivAt_normSq_fst hφ_d x).sub_const 1).const_mul sgn).div_const 2).congr_deriv
        (by ring)
    rw [hfun, hderiv.deriv,
      show fderiv ℝ φ x (1, 0) = covDeriv1 φ A₁ x + Complex.I * (A₁ x : ℂ) * φ x by
        rw [covDeriv1_def, (hasDerivAt_fst_slice (hφ_d x)).deriv]; ring,
      hD1_eq x]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.neg_re, Complex.neg_im]
    ring_nf
    rw [hsgn]
    ring

end Papers.arxiv_2307_06539
