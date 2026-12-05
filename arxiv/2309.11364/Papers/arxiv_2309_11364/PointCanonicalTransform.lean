module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne,
   "Rational extensions of an oscillator-shaped quantum well potential in a position-dependent mass
   background", arXiv:2309.11364 (rat-ext-PDM-1-copie.tex; Phys. Scr. 98 (2023) 125264),
   https://arxiv.org/abs/2309.11364.
   Original paper copyright (c) 2023 C. Quesne, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Point Canonical Transformations for Position-Dependent Mass Schrödinger Operators

Formalization of the BenDaniel–Duke position-dependent mass (PDM) Schrödinger differential operator
and the point canonical transformation (PCT) intertwining, eigenvalue transfer, and $L^2$ inner
product and normalization transfer from Section 2 of C. Quesne, *Rational extensions of an
oscillator-shaped quantum well potential in a position-dependent mass background*
(`arXiv:2309.11364`).

## Main declarations

* `pdmSchrodingerOp`: BenDaniel–Duke PDM Schrödinger differential operator
  `-(M⁻¹ ψ')'(x) + V(x) ψ(x)`, together with `pdmSchrodingerOp_def`, `pdmSchrodingerOp_apply`,
  `pdmSchrodingerOp_zero`, `pdmSchrodingerOp_one`, `pdmSchrodingerOp_congr`,
  `pdmSchrodingerOp_const_mul`, `pdmSchrodingerOp_neg`, and `pdmSchrodingerOp_add`.
* `pctMassPotential`: quantum effective mass potential
  `M''(x) / (4 M(x)^2) - 7 M'(x)^2 / (16 M(x)^3)`, with `pctMassPotential_def`,
  `pctMassPotential_apply`, `pctMassPotential_congr`, and `pctMassPotential_const`.
* `pctPotential`, `pctWave`: PCT-transformed effective potential
  `aBar^2 U(u(x)) + pctMassPotential M x + cBar` and wavefunction `lam M(x)^(1/4) φ(u(x))`, with
  `_def`, `_apply`, and `_congr` lemmas.
* `pdmSchrodingerOp_pctWave`: main PCT operator intertwining identity relating `pdmSchrodingerOp`
  on `pctWave` to `ODE.schrodingerOp` on `φ` at `u(x)`, valid for arbitrary signed `aBar : ℝ`
  (including `aBar < 0`).
* `pdmSchrodingerOp_pctWave_eigen`: transfer of constant-mass eigenfunctions and eigenvalues `ε`
  to PDM eigenfunctions with energy `aBar^2 ε + cBar`.
* `integral_pctWave_mul_Ioo`, `integrableOn_pctWave_mul_iff`, `pct_orthonormal_transfer`,
  `intervalIntegral_pctWave_mul`: $L^2$ inner product, integrability, and orthonormality transfer
  under injective coordinate changes `u' = aBar √M` on open and closed-open intervals.
* `pct_constantMass_sin_eigen_witness`, `pct_nonconstantMass_sin_eigen_witness`: concrete
  non-vacuity witnesses verifying `pdmSchrodingerOp_pctWave_eigen` for `aBar < 0` on both constant
  and genuinely position-dependent mass profiles.

## Source correspondence

- `rat-ext-PDM-1-copie.tex`, Section 2:
  `\label{eq:PDM-eqn}` (eq. (2.1)) (`pdmSchrodingerOp`, `pdmSchrodingerOp_one`),
  `\label{eq:SE}` (eq. (2.6)) (`ODE.schrodingerOp` imported from
  `PaperLib.Analysis.ODE.CrumDarboux`),
  `\label{eq:psi-phi}` (eqs. (2.11)–(2.15)) (`pctMassPotential`, `pctPotential`, `pctWave`,
  `pdmSchrodingerOp_pctWave`, `pdmSchrodingerOp_pctWave_eigen`),
  and Section 2 lines 183 & 238 (`integral_pctWave_mul_Ioo`, `integrableOn_pctWave_mul_iff`,
  `pct_orthonormal_transfer`, `intervalIntegral_pctWave_mul`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2309_11364

open ODE

/-! ### 1. BenDaniel–Duke Position-Dependent Mass Schrödinger Operator -/

/-- The 1D **BenDaniel–Duke position-dependent mass Schrödinger operator**
`(-(M⁻¹ ψ')' + V ψ)(x) = -deriv (fun t ↦ (M t)⁻¹ * deriv ψ t) x + V x * ψ x`. -/
noncomputable def pdmSchrodingerOp (M V ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun t ↦ (M t)⁻¹ * deriv ψ t) x + V x * ψ x

/-- Definitional formula for `pdmSchrodingerOp`. -/
theorem pdmSchrodingerOp_def (M V ψ : ℝ → ℝ) (x : ℝ) :
    pdmSchrodingerOp M V ψ x = -deriv (fun t ↦ (M t)⁻¹ * deriv ψ t) x + V x * ψ x := rfl

@[simp, grind =]
theorem pdmSchrodingerOp_apply (M V ψ : ℝ → ℝ) (x : ℝ) :
    pdmSchrodingerOp M V ψ x = -deriv (fun t ↦ (M t)⁻¹ * deriv ψ t) x + V x * ψ x := rfl

/-- Action of `pdmSchrodingerOp` on the zero wavefunction. -/
theorem pdmSchrodingerOp_zero (M V : ℝ → ℝ) (x : ℝ) :
    pdmSchrodingerOp M V 0 x = 0 := by
  simp

/-- For unit constant mass `M = fun _ ↦ 1`, `pdmSchrodingerOp` reduces to the standard
constant-mass Schrödinger operator `ODE.schrodingerOp`. -/
theorem pdmSchrodingerOp_one (V ψ : ℝ → ℝ) (x : ℝ) :
    pdmSchrodingerOp (fun _ ↦ 1) V ψ x = schrodingerOp V ψ x := by
  simp

/-- Germ invariance of `pdmSchrodingerOp` under local equality of `M`, `V`, and `ψ` on `𝓝 x`. -/
theorem pdmSchrodingerOp_congr {M₁ M₂ V₁ V₂ ψ₁ ψ₂ : ℝ → ℝ} {x : ℝ}
    (hM : M₁ =ᶠ[𝓝 x] M₂) (hV : V₁ =ᶠ[𝓝 x] V₂) (hψ : ψ₁ =ᶠ[𝓝 x] ψ₂) :
    pdmSchrodingerOp M₁ V₁ ψ₁ x = pdmSchrodingerOp M₂ V₂ ψ₂ x := by
  have hinner : (fun t ↦ (M₁ t)⁻¹ * deriv ψ₁ t) =ᶠ[𝓝 x] fun t ↦ (M₂ t)⁻¹ * deriv ψ₂ t :=
    hM.inv.mul hψ.deriv
  simp only [pdmSchrodingerOp_def, hinner.deriv_eq, hV.eq_of_nhds, hψ.eq_of_nhds]

/-- Scalar homogeneity of `pdmSchrodingerOp` in `c * ψ`. -/
theorem pdmSchrodingerOp_const_mul (M V : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    pdmSchrodingerOp M V (fun t ↦ c * ψ t) x = c * pdmSchrodingerOp M V ψ x := by
  have hinner : (fun t ↦ (M t)⁻¹ * deriv (fun s ↦ c * ψ s) t) =
      fun t ↦ c * ((M t)⁻¹ * deriv ψ t) := by
    ext t
    rw [deriv_const_mul_field]
    ring
  rw [pdmSchrodingerOp_def, hinner, deriv_const_mul_field, pdmSchrodingerOp_def]
  ring

/-- Negation equivariance of `pdmSchrodingerOp`. -/
theorem pdmSchrodingerOp_neg (M V ψ : ℝ → ℝ) (x : ℝ) :
    pdmSchrodingerOp M V (fun t ↦ -ψ t) x = -pdmSchrodingerOp M V ψ x := by
  simpa using pdmSchrodingerOp_const_mul M V (-1) ψ x

private lemma hasDerivAt_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deriv_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt

private lemma eventually_contDiffAt_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 f t :=
  hf.eventually (by simp)

private lemma eventually_differentiableAt_of_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
  (eventually_contDiffAt_two hf).mono fun _ ht ↦ ht.differentiableAt (by norm_num)

/-- Additivity of `pdmSchrodingerOp` on `C^2` wavefunctions when `M` is `C^2` and nonvanishing
at `x`. -/
theorem pdmSchrodingerOp_add {M V ψ₁ ψ₂ : ℝ → ℝ} {x : ℝ}
    (hM : ContDiffAt ℝ 2 M x) (hMx : M x ≠ 0)
    (hψ₁ : ContDiffAt ℝ 2 ψ₁ x) (hψ₂ : ContDiffAt ℝ 2 ψ₂ x) :
    pdmSchrodingerOp M V (fun t ↦ ψ₁ t + ψ₂ t) x =
      pdmSchrodingerOp M V ψ₁ x + pdmSchrodingerOp M V ψ₂ x := by
  have hev : (fun t ↦ (M t)⁻¹ * deriv (fun s ↦ ψ₁ s + ψ₂ s) t) =ᶠ[𝓝 x]
      fun t ↦ (M t)⁻¹ * deriv ψ₁ t + (M t)⁻¹ * deriv ψ₂ t := by
    filter_upwards [eventually_differentiableAt_of_two hψ₁,
      eventually_differentiableAt_of_two hψ₂] with t h1 h2
    rw [deriv_fun_add h1 h2, mul_add]
  have hdM : DifferentiableAt ℝ (fun t ↦ (M t)⁻¹) x :=
    (hasDerivAt_of_two hM).differentiableAt.inv hMx
  have hd1 : DifferentiableAt ℝ (fun t ↦ (M t)⁻¹ * deriv ψ₁ t) x :=
    hdM.mul (hasDerivAt_deriv_of_two hψ₁).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun t ↦ (M t)⁻¹ * deriv ψ₂ t) x :=
    hdM.mul (hasDerivAt_deriv_of_two hψ₂).differentiableAt
  rw [pdmSchrodingerOp_def, hev.deriv_eq, deriv_fun_add hd1 hd2,
    pdmSchrodingerOp_def, pdmSchrodingerOp_def]
  ring

/-! ### 2. Point Canonical Transformation Potential and Wavefunction -/

/-- The **PCT effective mass potential**
`M''(x) / (4 M(x)^2) - 7 M'(x)^2 / (16 M(x)^3)` arising from the BenDaniel–Duke kinetic ordering
under the gauge rescale `M(x)^(1/4)`. -/
noncomputable def pctMassPotential (M : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv M) x / (4 * M x ^ 2) - 7 * (deriv M x) ^ 2 / (16 * M x ^ 3)

/-- Definitional formula for `pctMassPotential`. -/
theorem pctMassPotential_def (M : ℝ → ℝ) (x : ℝ) :
    pctMassPotential M x =
      deriv (deriv M) x / (4 * M x ^ 2) - 7 * (deriv M x) ^ 2 / (16 * M x ^ 3) := rfl

@[simp, grind =]
theorem pctMassPotential_apply (M : ℝ → ℝ) (x : ℝ) :
    pctMassPotential M x =
      deriv (deriv M) x / (4 * M x ^ 2) - 7 * (deriv M x) ^ 2 / (16 * M x ^ 3) := rfl

/-- Germ invariance of `pctMassPotential` under local equality of `M` on `𝓝 x`. -/
theorem pctMassPotential_congr {M₁ M₂ : ℝ → ℝ} {x : ℝ} (hM : M₁ =ᶠ[𝓝 x] M₂) :
    pctMassPotential M₁ x = pctMassPotential M₂ x := by
  simp only [pctMassPotential_def, hM.eq_of_nhds, hM.deriv_eq, hM.deriv.deriv_eq]

/-- A constant mass profile `M = fun _ ↦ m` produces zero quantum mass potential. -/
theorem pctMassPotential_const (m x : ℝ) :
    pctMassPotential (fun _ ↦ m) x = 0 := by
  simp

/-- The **PCT transformed effective potential**
`V_eff(x) = aBar^2 U(u(x)) + pctMassPotential M x + cBar`. -/
noncomputable def pctPotential (M U u : ℝ → ℝ) (aBar cBar : ℝ) (x : ℝ) : ℝ :=
  aBar ^ 2 * U (u x) + pctMassPotential M x + cBar

/-- Definitional formula for `pctPotential`. -/
theorem pctPotential_def (M U u : ℝ → ℝ) (aBar cBar : ℝ) (x : ℝ) :
    pctPotential M U u aBar cBar x = aBar ^ 2 * U (u x) + pctMassPotential M x + cBar := rfl

@[simp, grind =]
theorem pctPotential_apply (M U u : ℝ → ℝ) (aBar cBar : ℝ) (x : ℝ) :
    pctPotential M U u aBar cBar x = aBar ^ 2 * U (u x) + pctMassPotential M x + cBar := rfl

/-- Germ invariance of `pctPotential` under local equality of `M`, `u` on `𝓝 x` and pointwise
equality of `U` at `u x`. -/
theorem pctPotential_congr {M₁ M₂ U₁ U₂ u₁ u₂ : ℝ → ℝ} {aBar cBar x : ℝ}
    (hM : M₁ =ᶠ[𝓝 x] M₂) (hU : U₁ (u₁ x) = U₂ (u₂ x)) (hu : u₁ =ᶠ[𝓝 x] u₂) :
    pctPotential M₁ U₁ u₁ aBar cBar x = pctPotential M₂ U₂ u₂ aBar cBar x := by
  simp only [pctPotential_def, pctMassPotential_congr hM, hu.eq_of_nhds] at *
  rw [hU]

/-- The **PCT transformed wavefunction** `ψ(x) = lam * M(x)^(1 / 4) * φ(u(x))`. -/
noncomputable def pctWave (M φ u : ℝ → ℝ) (lam : ℝ) (x : ℝ) : ℝ :=
  lam * M x ^ (1 / 4 : ℝ) * φ (u x)

/-- Definitional formula for `pctWave`. -/
theorem pctWave_def (M φ u : ℝ → ℝ) (lam : ℝ) (x : ℝ) :
    pctWave M φ u lam x = lam * M x ^ (1 / 4 : ℝ) * φ (u x) := rfl

@[simp, grind =]
theorem pctWave_apply (M φ u : ℝ → ℝ) (lam : ℝ) (x : ℝ) :
    pctWave M φ u lam x = lam * M x ^ (1 / 4 : ℝ) * φ (u x) := rfl

/-- Germ invariance of `pctWave` under local equality of `M`, `u` on `𝓝 x` and local equality
of `φ` on `𝓝 (u₁ x)`. -/
theorem pctWave_congr {M₁ M₂ φ₁ φ₂ u₁ u₂ : ℝ → ℝ} {lam x : ℝ}
    (hM : M₁ =ᶠ[𝓝 x] M₂) (hφ : φ₁ =ᶠ[𝓝 (u₁ x)] φ₂) (hu : u₁ =ᶠ[𝓝 x] u₂) :
    pctWave M₁ φ₁ u₁ lam x = pctWave M₂ φ₂ u₂ lam x := by
  simp only [pctWave_def, hM.eq_of_nhds, ← hu.eq_of_nhds, hφ.eq_of_nhds]

/-! ### 3. Main PCT Operator Intertwining and Eigenvalue Transfer -/

private lemma rpow_algebraic_identities {m : ℝ} (hm : 0 < m) :
    m ^ (-7 / 4 : ℝ) = m ^ (1 / 4 : ℝ) / m ^ 2 ∧
      m ^ (-11 / 4 : ℝ) = m ^ (1 / 4 : ℝ) / m ^ 3 ∧
      m ^ (-1 / 4 : ℝ) * Real.sqrt m = m ^ (1 / 4 : ℝ) := by
  have hne : m ≠ 0 := hm.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff (pow_ne_zero 2 hne), ← Real.rpow_natCast m 2, ← Real.rpow_add hm]; norm_num
  · rw [eq_div_iff (pow_ne_zero 3 hne), ← Real.rpow_natCast m 3, ← Real.rpow_add hm]; norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm]; norm_num

/-- **Point Canonical Transformation (PCT) Operator Intertwining Theorem**:
if `M` is `C^2` and strictly positive at `x`, `u` is `C^2` at `x` with local derivative
`u' =ᶠ[𝓝 x] aBar * √M` (for any real `aBar`, positive, negative, or zero), and `φ` is `C^2` at
`u x`, then the BenDaniel–Duke PDM Schrödinger operator with potential
`pctPotential M U u aBar cBar` intertwines `pctWave M φ u lam` with the constant-mass
Schrödinger operator `schrodingerOp U φ` evaluated at `u x`:
`pdmSchrodingerOp M (pctPotential M U u aBar cBar) (pctWave M φ u lam) x =
  lam * M(x)^(1/4) * (aBar^2 * schrodingerOp U φ (u x) + cBar * φ(u x))`. -/
theorem pdmSchrodingerOp_pctWave {M U u φ : ℝ → ℝ} {aBar cBar lam x : ℝ}
    (hM : ContDiffAt ℝ 2 M x) (hMpos : 0 < M x)
    (hu : ContDiffAt ℝ 2 u x)
    (hdu : deriv u =ᶠ[𝓝 x] fun t ↦ aBar * Real.sqrt (M t))
    (hφ : ContDiffAt ℝ 2 φ (u x)) :
    pdmSchrodingerOp M (pctPotential M U u aBar cBar) (pctWave M φ u lam) x =
      lam * M x ^ (1 / 4 : ℝ) * (aBar ^ 2 * schrodingerOp U φ (u x) + cBar * φ (u x)) := by
  have hM_ev_pos : ∀ᶠ t in 𝓝 x, 0 < M t := hM.continuousAt.eventually (lt_mem_nhds hMpos)
  have hφ_ev_diff : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ φ (u t) :=
    hu.continuousAt.eventually (eventually_differentiableAt_of_two hφ)
  have hflux : (fun t ↦ (M t)⁻¹ * deriv (pctWave M φ u lam) t) =ᶠ[𝓝 x]
      fun t ↦ lam * ((1 / 4 : ℝ) * deriv M t * M t ^ (-7 / 4 : ℝ) * φ (u t) +
        aBar * M t ^ (-1 / 4 : ℝ) * deriv φ (u t)) := by
    filter_upwards [hM_ev_pos, eventually_differentiableAt_of_two hM,
      eventually_differentiableAt_of_two hu, hdu, hφ_ev_diff] with t hMt hdMt hdut hdut_eq hdφt
    have hrpow : HasDerivAt (fun s ↦ M s ^ (1 / 4 : ℝ))
        (deriv M t * (1 / 4 : ℝ) * M t ^ ((1 / 4 : ℝ) - 1)) t :=
      hdMt.hasDerivAt.rpow_const (Or.inl hMt.ne')
    have hcomp : HasDerivAt (fun s ↦ φ (u s)) (deriv φ (u t) * deriv u t) t :=
      hdφt.hasDerivAt.comp t hdut.hasDerivAt
    have hwave : HasDerivAt (pctWave M φ u lam)
        (lam * ((deriv M t * (1 / 4 : ℝ) * M t ^ ((1 / 4 : ℝ) - 1)) * φ (u t) +
          M t ^ (1 / 4 : ℝ) * (deriv φ (u t) * deriv u t))) t := by
      have hfn : pctWave M φ u lam = fun s ↦ lam * (M s ^ (1 / 4 : ℝ) * φ (u s)) :=
        funext fun s ↦ by simp only [pctWave_def, mul_assoc]
      rw [hfn]
      exact (hrpow.fun_mul hcomp).const_mul lam
    rw [hwave.deriv, hdut_eq]
    have hm1 : (M t)⁻¹ = M t ^ (-1 : ℝ) := (Real.rpow_neg_one (M t)).symm
    have hsub : ((1 / 4 : ℝ) - 1) = (-3 / 4 : ℝ) := by norm_num
    have hp1 : M t ^ (-1 : ℝ) * M t ^ (-3 / 4 : ℝ) = M t ^ (-7 / 4 : ℝ) := by
      rw [← Real.rpow_add hMt]; norm_num
    have hp2 : M t ^ (-1 : ℝ) * (M t ^ (1 / 4 : ℝ) * Real.sqrt (M t)) = M t ^ (-1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hMt, ← Real.rpow_add hMt]; norm_num
    calc (M t)⁻¹ * (lam * (deriv M t * (1 / 4 : ℝ) * M t ^ ((1 / 4 : ℝ) - 1) * φ (u t) +
          M t ^ (1 / 4 : ℝ) * (deriv φ (u t) * (aBar * Real.sqrt (M t)))))
        = lam * ((1 / 4 : ℝ) * deriv M t * ((M t)⁻¹ * M t ^ (-3 / 4 : ℝ)) * φ (u t) +
            aBar * ((M t)⁻¹ * (M t ^ (1 / 4 : ℝ) * Real.sqrt (M t))) * deriv φ (u t)) := by
          rw [hsub]; ring
      _ = lam * ((1 / 4 : ℝ) * deriv M t * M t ^ (-7 / 4 : ℝ) * φ (u t) +
            aBar * M t ^ (-1 / 4 : ℝ) * deriv φ (u t)) := by
          rw [hm1, hp1, hp2]
  have hdM1 := hasDerivAt_of_two hM
  have hdM2 := hasDerivAt_deriv_of_two hM
  have hdu1 := hasDerivAt_of_two hu
  have hdu_x : deriv u x = aBar * Real.sqrt (M x) := hdu.eq_of_nhds
  have hdφ1 := hasDerivAt_of_two hφ
  have hdφ2 := hasDerivAt_deriv_of_two hφ
  have hr74 : HasDerivAt (fun t ↦ M t ^ (-7 / 4 : ℝ))
      (deriv M x * (-7 / 4 : ℝ) * M x ^ ((-7 / 4 : ℝ) - 1)) x :=
    hdM1.rpow_const (Or.inl hMpos.ne')
  have hr14 : HasDerivAt (fun t ↦ M t ^ (-1 / 4 : ℝ))
      (deriv M x * (-1 / 4 : ℝ) * M x ^ ((-1 / 4 : ℝ) - 1)) x :=
    hdM1.rpow_const (Or.inl hMpos.ne')
  have hφu : HasDerivAt (fun t ↦ φ (u t)) (deriv φ (u x) * deriv u x) x :=
    hdφ1.comp x hdu1
  have hdφu : HasDerivAt (fun t ↦ deriv φ (u t)) (deriv (deriv φ) (u x) * deriv u x) x :=
    hdφ2.comp x hdu1
  have hterm1 : HasDerivAt (fun t ↦ (1 / 4 : ℝ) * deriv M t * M t ^ (-7 / 4 : ℝ) * φ (u t))
      (((1 / 4 : ℝ) * deriv (deriv M) x * M x ^ (-7 / 4 : ℝ) +
        (1 / 4 : ℝ) * deriv M x * (deriv M x * (-7 / 4 : ℝ) * M x ^ ((-7 / 4 : ℝ) - 1))) *
        φ (u x) +
        (1 / 4 : ℝ) * deriv M x * M x ^ (-7 / 4 : ℝ) * (deriv φ (u x) * deriv u x)) x :=
    (((hdM2.const_mul (1 / 4 : ℝ)).fun_mul hr74).fun_mul hφu)
  have hterm2 : HasDerivAt (fun t ↦ aBar * M t ^ (-1 / 4 : ℝ) * deriv φ (u t))
      ((aBar * (deriv M x * (-1 / 4 : ℝ) * M x ^ ((-1 / 4 : ℝ) - 1))) * deriv φ (u x) +
        aBar * M x ^ (-1 / 4 : ℝ) * (deriv (deriv φ) (u x) * deriv u x)) x :=
    ((hr14.const_mul aBar).fun_mul hdφu)
  have hflux_deriv : HasDerivAt
      (fun t ↦ lam * ((1 / 4 : ℝ) * deriv M t * M t ^ (-7 / 4 : ℝ) * φ (u t) +
        aBar * M t ^ (-1 / 4 : ℝ) * deriv φ (u t)))
      (lam * ((((1 / 4 : ℝ) * deriv (deriv M) x * M x ^ (-7 / 4 : ℝ) +
          (1 / 4 : ℝ) * deriv M x * (deriv M x * (-7 / 4 : ℝ) * M x ^ ((-7 / 4 : ℝ) - 1))) *
          φ (u x) +
          (1 / 4 : ℝ) * deriv M x * M x ^ (-7 / 4 : ℝ) * (deriv φ (u x) * deriv u x)) +
        ((aBar * (deriv M x * (-1 / 4 : ℝ) * M x ^ ((-1 / 4 : ℝ) - 1))) * deriv φ (u x) +
          aBar * M x ^ (-1 / 4 : ℝ) * (deriv (deriv φ) (u x) * deriv u x)))) x :=
    (hterm1.fun_add hterm2).const_mul lam
  obtain ⟨h_m74, h_m114, h_m14_sqrt⟩ := rpow_algebraic_identities hMpos
  have hexp1 : ((-7 / 4 : ℝ) - 1) = (-11 / 4 : ℝ) := by norm_num
  have hexp2 : ((-1 / 4 : ℝ) - 1) = (-5 / 4 : ℝ) := by norm_num
  have h_m74_sqrt : M x ^ (-7 / 4 : ℝ) * Real.sqrt (M x) = M x ^ (-5 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hMpos]; norm_num
  rw [pdmSchrodingerOp_def, hflux.deriv_eq, hflux_deriv.deriv, hdu_x, hexp1, hexp2,
    pctPotential_def, pctMassPotential_def, pctWave_def, schrodingerOp_def]
  have hcancel_dφ :
      (1 / 4 : ℝ) * deriv M x * M x ^ (-7 / 4 : ℝ) * (deriv φ (u x) * (aBar * Real.sqrt (M x))) +
        aBar * (deriv M x * (-1 / 4 : ℝ) * M x ^ (-5 / 4 : ℝ)) * deriv φ (u x) = 0 := by
    calc (1 / 4 : ℝ) * deriv M x * M x ^ (-7 / 4 : ℝ) *
            (deriv φ (u x) * (aBar * Real.sqrt (M x))) +
          aBar * (deriv M x * (-1 / 4 : ℝ) * M x ^ (-5 / 4 : ℝ)) * deriv φ (u x)
        = (1 / 4 : ℝ) * aBar * deriv M x * deriv φ (u x) *
            (M x ^ (-7 / 4 : ℝ) * Real.sqrt (M x) - M x ^ (-5 / 4 : ℝ)) := by ring
      _ = 0 := by rw [h_m74_sqrt, sub_self, mul_zero]
  have h_ddφ : aBar * M x ^ (-1 / 4 : ℝ) * (deriv (deriv φ) (u x) * (aBar * Real.sqrt (M x))) =
      aBar ^ 2 * M x ^ (1 / 4 : ℝ) * deriv (deriv φ) (u x) := by
    calc aBar * M x ^ (-1 / 4 : ℝ) * (deriv (deriv φ) (u x) * (aBar * Real.sqrt (M x)))
        = aBar ^ 2 * (M x ^ (-1 / 4 : ℝ) * Real.sqrt (M x)) * deriv (deriv φ) (u x) := by ring
      _ = aBar ^ 2 * M x ^ (1 / 4 : ℝ) * deriv (deriv φ) (u x) := by rw [h_m14_sqrt]
  have hsum_inner :
      (((1 / 4 : ℝ) * deriv (deriv M) x * M x ^ (-7 / 4 : ℝ) +
          (1 / 4 : ℝ) * deriv M x * (deriv M x * (-7 / 4 : ℝ) * M x ^ (-11 / 4 : ℝ))) * φ (u x) +
        (1 / 4 : ℝ) * deriv M x * M x ^ (-7 / 4 : ℝ) *
          (deriv φ (u x) * (aBar * Real.sqrt (M x)))) +
      (aBar * (deriv M x * (-1 / 4 : ℝ) * M x ^ (-5 / 4 : ℝ)) * deriv φ (u x) +
        aBar * M x ^ (-1 / 4 : ℝ) * (deriv (deriv φ) (u x) * (aBar * Real.sqrt (M x)))) =
      ((1 / 4 : ℝ) * deriv (deriv M) x * M x ^ (-7 / 4 : ℝ) +
          (1 / 4 : ℝ) * deriv M x * (deriv M x * (-7 / 4 : ℝ) * M x ^ (-11 / 4 : ℝ))) * φ (u x) +
        aBar ^ 2 * M x ^ (1 / 4 : ℝ) * deriv (deriv φ) (u x) := by
    linear_combination hcancel_dφ + h_ddφ
  rw [hsum_inner, h_m74, h_m114]
  have hMx_ne : M x ≠ 0 := hMpos.ne'
  field_simp [hMx_ne]
  ring

/-- **Eigenvalue and Eigenfunction Transfer under PCT**:
if `φ` satisfies the constant-mass eigenvalue equation `schrodingerOp U φ (u x) = ε * φ (u x)` at
`u x`, then under the PCT coordinate and gauge map `pctWave M φ u lam` satisfies the PDM
eigenvalue equation at `x` with transformed eigenvalue `E = aBar^2 * ε + cBar`. -/
theorem pdmSchrodingerOp_pctWave_eigen {M U u φ : ℝ → ℝ} {aBar cBar lam ε x : ℝ}
    (hM : ContDiffAt ℝ 2 M x) (hMpos : 0 < M x)
    (hu : ContDiffAt ℝ 2 u x)
    (hdu : deriv u =ᶠ[𝓝 x] fun t ↦ aBar * Real.sqrt (M t))
    (hφ : ContDiffAt ℝ 2 φ (u x))
    (heig : schrodingerOp U φ (u x) = ε * φ (u x)) :
    pdmSchrodingerOp M (pctPotential M U u aBar cBar) (pctWave M φ u lam) x =
      (aBar ^ 2 * ε + cBar) * pctWave M φ u lam x := by
  rw [pdmSchrodingerOp_pctWave hM hMpos hu hdu hφ, heig, pctWave_def]
  ring

/-! ### 4. PCT `L²` Inner Product, Integrability, and Normalization Transfer -/

private lemma pctWave_mul_eq_abs_deriv_smul {M u φ₁ φ₂ : ℝ → ℝ} {aBar lam x : ℝ}
    (haBar : aBar ≠ 0) (hMx : 0 ≤ M x) :
    pctWave M φ₁ u lam x * pctWave M φ₂ u lam x =
      (lam ^ 2 / |aBar|) * (|aBar * Real.sqrt (M x)| • (φ₁ (u x) * φ₂ (u x))) := by
  have hm_rpow : M x ^ (1 / 4 : ℝ) * M x ^ (1 / 4 : ℝ) = Real.sqrt (M x) := by
    rw [← Real.rpow_add_of_nonneg hMx (by positivity) (by positivity), Real.sqrt_eq_rpow]
    norm_num
  have habs : |aBar * Real.sqrt (M x)| = |aBar| * Real.sqrt (M x) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (M x))]
  have ha_abs : |aBar| ≠ 0 := abs_ne_zero.mpr haBar
  simp only [pctWave_def, smul_eq_mul, habs]
  calc lam * M x ^ (1 / 4 : ℝ) * φ₁ (u x) * (lam * M x ^ (1 / 4 : ℝ) * φ₂ (u x))
      = lam ^ 2 * (M x ^ (1 / 4 : ℝ) * M x ^ (1 / 4 : ℝ)) * (φ₁ (u x) * φ₂ (u x)) := by ring
    _ = lam ^ 2 * Real.sqrt (M x) * (φ₁ (u x) * φ₂ (u x)) := by rw [hm_rpow]
    _ = (lam ^ 2 / |aBar|) * (|aBar| * Real.sqrt (M x) * (φ₁ (u x) * φ₂ (u x))) := by
        field_simp [ha_abs]

/-- **PCT `L²` Inner Product Transfer on `(a, b)`**:
if `aBar ≠ 0`, `M > 0` on `Ioo a b`, `u` has derivative `aBar * √(M x)` within `Ioo a b` and is
injective on `Ioo a b`, then the `L²` product integral of `pctWave M φ₁ u lam` and
`pctWave M φ₂ u lam` over `Ioo a b` equals `(lam^2 / |aBar|)` times the `L²` product integral of
`φ₁` and `φ₂` over `u '' Ioo a b`. -/
theorem integral_pctWave_mul_Ioo {M u φ₁ φ₂ : ℝ → ℝ} {a b aBar lam : ℝ}
    (haBar : aBar ≠ 0)
    (hMpos : ∀ x ∈ Ioo a b, 0 < M x)
    (hdu : ∀ x ∈ Ioo a b, HasDerivWithinAt u (aBar * Real.sqrt (M x)) (Ioo a b) x)
    (hinj : InjOn u (Ioo a b)) :
    (∫ x in Ioo a b, pctWave M φ₁ u lam x * pctWave M φ₂ u lam x) =
      (lam ^ 2 / |aBar|) * ∫ y in u '' Ioo a b, φ₁ y * φ₂ y := by
  have hcongr : EqOn (fun x ↦ pctWave M φ₁ u lam x * pctWave M φ₂ u lam x)
      (fun x ↦ (lam ^ 2 / |aBar|) * (|aBar * Real.sqrt (M x)| • (φ₁ (u x) * φ₂ (u x))))
      (Ioo a b) :=
    fun x hx ↦ pctWave_mul_eq_abs_deriv_smul haBar (hMpos x hx).le
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hdu hinj
      (fun y ↦ φ₁ y * φ₂ y)]

/-- **PCT `L¹` / `L²`-Product Integrability Transfer on `(a, b)`**:
under the PCT coordinate-change hypotheses on `Ioo a b` with `aBar ≠ 0` and `lam ≠ 0`, the
transformed product `pctWave M φ₁ u lam * pctWave M φ₂ u lam` is integrable on `Ioo a b` if and
only if `φ₁ * φ₂` is integrable on the image `u '' Ioo a b`. -/
theorem integrableOn_pctWave_mul_iff {M u φ₁ φ₂ : ℝ → ℝ} {a b aBar lam : ℝ}
    (haBar : aBar ≠ 0) (hlam : lam ≠ 0)
    (hMpos : ∀ x ∈ Ioo a b, 0 < M x)
    (hdu : ∀ x ∈ Ioo a b, HasDerivWithinAt u (aBar * Real.sqrt (M x)) (Ioo a b) x)
    (hinj : InjOn u (Ioo a b)) :
    IntegrableOn (fun x ↦ pctWave M φ₁ u lam x * pctWave M φ₂ u lam x) (Ioo a b) ↔
      IntegrableOn (fun y ↦ φ₁ y * φ₂ y) (u '' Ioo a b) := by
  have hcongr : EqOn (fun x ↦ pctWave M φ₁ u lam x * pctWave M φ₂ u lam x)
      (fun x ↦ (lam ^ 2 / |aBar|) * (|aBar * Real.sqrt (M x)| • (φ₁ (u x) * φ₂ (u x))))
      (Ioo a b) :=
    fun x hx ↦ pctWave_mul_eq_abs_deriv_smul haBar (hMpos x hx).le
  have hc_ne : lam ^ 2 / |aBar| ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hlam) (abs_ne_zero.mpr haBar)
  rw [integrableOn_congr_fun hcongr measurableSet_Ioo,
    MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hdu hinj
      (fun y ↦ φ₁ y * φ₂ y)]
  constructor
  · intro h
    have hmul := Integrable.const_mul h (lam ^ 2 / |aBar|)⁻¹
    exact hmul.congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [smul_eq_mul]
      exact inv_mul_cancel_left₀ hc_ne _)
  · exact fun h ↦ h.const_mul (lam ^ 2 / |aBar|)

/-- **PCT Isometric Inner Product and Orthonormality Transfer**:
when `u '' Ioo a b = Ioo c d` and the normalization scale satisfies `lam ^ 2 = |aBar|` (such as
`lam = |aBar|^(1/2)`, i.e., `lam = (a * b)^(-1/4)` when `aBar = -1 / √(a * b)`), the PCT wave map
preserves `L²` inner products identically from `Ioo c d` to `Ioo a b`. -/
theorem pct_orthonormal_transfer {M u φ₁ φ₂ : ℝ → ℝ} {a b c d aBar lam : ℝ}
    (haBar : aBar ≠ 0)
    (hMpos : ∀ x ∈ Ioo a b, 0 < M x)
    (hdu : ∀ x ∈ Ioo a b, HasDerivWithinAt u (aBar * Real.sqrt (M x)) (Ioo a b) x)
    (hinj : InjOn u (Ioo a b))
    (himg : u '' Ioo a b = Ioo c d)
    (hlam : lam ^ 2 = |aBar|) :
    (∫ x in Ioo a b, pctWave M φ₁ u lam x * pctWave M φ₂ u lam x) =
      ∫ y in Ioo c d, φ₁ y * φ₂ y := by
  rw [integral_pctWave_mul_Ioo haBar hMpos hdu hinj, himg, hlam,
    div_self (abs_ne_zero.mpr haBar), one_mul]

/-- **Interval-Integral PCT Inner Product Transfer**:
for `a ≤ b` and `c ≤ d` with `u '' Ioo a b = Ioo c d`, the interval integral over `a..b` of
`pctWave M φ₁ u lam * pctWave M φ₂ u lam` equals `(lam^2 / |aBar|)` times the interval integral
over `c..d` of `φ₁ * φ₂`. -/
theorem intervalIntegral_pctWave_mul {M u φ₁ φ₂ : ℝ → ℝ} {a b c d aBar lam : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (haBar : aBar ≠ 0)
    (hMpos : ∀ x ∈ Ioo a b, 0 < M x)
    (hdu : ∀ x ∈ Ioo a b, HasDerivWithinAt u (aBar * Real.sqrt (M x)) (Ioo a b) x)
    (hinj : InjOn u (Ioo a b))
    (himg : u '' Ioo a b = Ioo c d) :
    (∫ x in a..b, pctWave M φ₁ u lam x * pctWave M φ₂ u lam x) =
      (lam ^ 2 / |aBar|) * ∫ y in c..d, φ₁ y * φ₂ y := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    integral_pctWave_mul_Ioo haBar hMpos hdu hinj, himg]

/-! ### 5. Domain-Authentic Non-Vacuity Witnesses -/

/-- **Constant-mass negative-`aBar` non-vacuity witness**:
verifies `pdmSchrodingerOp_pctWave_eigen` on `M(x) = 4`, `u(x) = -x`, `aBar = -1/2 < 0`,
`cBar = 0`, `lam = 1`, free potential `U = 0`, and eigenfunction `φ = Real.sin` (`ε = 1`),
confirming that the PCT-transformed wavefunction `4^(1/4) * sin(-x)` satisfies the PDM eigenvalue
equation with eigenvalue `(-1/2)^2 * 1 = 1/4` and is nonvanishing (e.g. at `x = π / 2`). -/
theorem pct_constantMass_sin_eigen_witness :
    let M : ℝ → ℝ := fun _ ↦ 4
    let U : ℝ → ℝ := 0
    let u : ℝ → ℝ := fun t ↦ -t
    let aBar : ℝ := -1 / 2
    (∀ x : ℝ,
      pdmSchrodingerOp M (pctPotential M U u aBar 0) (pctWave M Real.sin u 1) x =
        (1 / 4 : ℝ) * pctWave M Real.sin u 1 x) ∧
      pctWave M Real.sin u 1 (Real.pi / 2) ≠ 0 := by
  dsimp only
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdu_all : ∀ t : ℝ, deriv (fun s : ℝ ↦ -s) t = (-1 / 2 : ℝ) * Real.sqrt 4 := fun t ↦ by
    rw [(hasDerivAt_id' t).fun_neg.deriv, hsqrt4]; ring
  have hsin_eig : ∀ y : ℝ, schrodingerOp 0 Real.sin y = 1 * Real.sin y := fun y ↦ by
    rw [schrodingerOp_def, Real.deriv_sin, Real.deriv_cos, Pi.zero_apply]; ring
  refine ⟨fun x ↦ ?_, ?_⟩
  · have heq := pdmSchrodingerOp_pctWave_eigen
      (M := fun _ ↦ 4) (U := 0) (u := fun t ↦ -t) (φ := Real.sin)
      (aBar := -1 / 2) (cBar := 0) (lam := 1) (ε := 1) (x := x)
      contDiffAt_const (by norm_num) contDiff_id.neg.contDiffAt
      (Filter.Eventually.of_forall hdu_all) Real.contDiff_sin.contDiffAt (hsin_eig (-x))
    have hc : (-1 / 2 : ℝ) ^ 2 * 1 + 0 = (1 / 4 : ℝ) := by norm_num
    rwa [hc] at heq
  · rw [pctWave_def, one_mul, Real.sin_neg, Real.sin_pi_div_two]
    exact mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) (1 / 4 : ℝ)).ne' (by norm_num)

/-- **Genuinely position-dependent mass non-vacuity witness (`pctMassPotential ≠ 0`)**:
verifies `pdmSchrodingerOp_pctWave_eigen` on the non-constant mass profile `M(x) = x ^ 4` for
`x > 0` with `aBar = -1 < 0`, `u(x) = -x ^ 3 / 3`, `U = 0`, and `φ = Real.sin` (`ε = 1`), where
the quantum effective mass potential is `pctMassPotential M x = -4 / x ^ 6 ≠ 0`. -/
theorem pct_nonconstantMass_sin_eigen_witness {x : ℝ} (hx : 0 < x) :
    let M : ℝ → ℝ := fun t ↦ t ^ 4
    let u : ℝ → ℝ := fun t ↦ -t ^ 3 / 3
    pctMassPotential M x = -4 / x ^ 6 ∧
      pctMassPotential M x ≠ 0 ∧
      pdmSchrodingerOp M (pctPotential M 0 u (-1) 0) (pctWave M Real.sin u 1) x =
        pctWave M Real.sin u 1 x := by
  dsimp only
  have hdM1 : deriv (fun t : ℝ ↦ t ^ 4) = fun t ↦ 4 * t ^ 3 :=
    funext fun t ↦ (hasDerivAt_pow 4 t).deriv.trans (by ring)
  have hdM2 : deriv (deriv (fun t : ℝ ↦ t ^ 4)) = fun t ↦ 12 * t ^ 2 := by
    rw [hdM1]
    exact funext fun t ↦ ((hasDerivAt_pow 3 t).const_mul 4).deriv.trans (by ring)
  have hpot : pctMassPotential (fun t : ℝ ↦ t ^ 4) x = -4 / x ^ 6 := by
    rw [pctMassPotential_def, hdM2, hdM1]
    have hxne : x ≠ 0 := hx.ne'
    field_simp [hxne]
    ring
  have hdu : deriv (fun t : ℝ ↦ -t ^ 3 / 3) =ᶠ[𝓝 x] fun t ↦ (-1 : ℝ) * Real.sqrt (t ^ 4) := by
    filter_upwards [lt_mem_nhds hx] with t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 3 / 3) (-(3 * t ^ 2) / 3) t :=
      ((hasDerivAt_pow 3 t).fun_neg).div_const 3
    have hsq : Real.sqrt (t ^ 4) = t ^ 2 := by
      rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t)]
    rw [h1.deriv, hsq]
    ring
  have hsin_eig : schrodingerOp 0 Real.sin (-x ^ 3 / 3) = 1 * Real.sin (-x ^ 3 / 3) := by
    rw [schrodingerOp_def, Real.deriv_sin, Real.deriv_cos, Pi.zero_apply]; ring
  have heig := pdmSchrodingerOp_pctWave_eigen
    (M := fun t ↦ t ^ 4) (U := 0) (u := fun t ↦ -t ^ 3 / 3) (φ := Real.sin)
    (aBar := -1) (cBar := 0) (lam := 1) (ε := 1) (x := x)
    (contDiff_id.pow 4).contDiffAt (pow_pos hx 4)
    (((contDiff_id.pow 3).neg).div_const 3).contDiffAt hdu
    Real.contDiff_sin.contDiffAt hsin_eig
  have hc : (-1 : ℝ) ^ 2 * 1 + 0 = 1 := by norm_num
  rw [hc, one_mul] at heig
  refine ⟨hpot, ?_, heig⟩
  rw [hpot]
  exact div_ne_zero (by norm_num) (pow_ne_zero 6 hx.ne')

end Papers.arxiv_2309_11364
