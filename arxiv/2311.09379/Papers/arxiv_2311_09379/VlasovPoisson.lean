module

/- Source paper attribution (adapted work):
   Adapted from Philipp Krah et al. (https://arxiv.org/abs/2311.09379v2); copyright (c) 2023 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2311_09379/README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philipp Krah, Xi-Yuan Yin, Julius Bergmann,
Jean-Christophe Nave, and Kai Schneider, "A Characteristic Mapping Method for Vlasov--Poisson
with Extreme Resolution Properties", arXiv:2311.09379 (v2), https://arxiv.org/abs/2311.09379v2
(Commun. Comput. Phys., 35 (2024), pp. 905-937, DOI: 10.4208/cicp.OA-2024-0012).
Original paper copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_09379/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The 1d+1d Vlasov–Poisson System and Conservation Laws

Formalization of Section 2 of Philipp Krah, Xi-Yuan Yin, Julius Bergmann,
Jean-Christophe Nave, and Kai Schneider, *A Characteristic Mapping Method for Vlasov–Poisson
with Extreme Resolution Properties*, arXiv:2311.09379v2.

## Main declarations

- **Physical fields, moments, and energies**: `electricField`,
  `chargeDensity`, `chargeDensityReal`, `fluxDensity`,
  `fluxDensityReal`, `totalMass`, `totalMassReal`,
  `totalMomentum`, `totalMomentumReal`,
  `kineticEnergy`, `kineticEnergyReal`,
  `potentialEnergy`, `totalEnergy`,
  `weightedTotalEnergy`, Fubini iterated-integral identities, and compact-support
  consistency between $[-L_v, L_v]$ and $\mathbb{R}$.
- **Phase-space velocity field and advection operator**: `vlasovVelocity`,
  `vlasovAdvectOp`, `vlasov_advect_iff_vlasovAdvectOp`, and
  `vlasovVelocity_divergence_free` (with explicit component differentiability).
- **Classical Vlasov–Poisson solutions and conservation laws**:
  `IsVlasovPoissonOn`, `potentialEnergy_eq_integral_one_sub_mul_phi`,
  `potentialEnergy_eq_neg_half_integral_chargeDensity_mul_phi`,
  `potentialEnergy_ne_pos_rho_mul_phi_witness`,
  `continuity_equation`, `mul_totalMass_eq`,
  `hasDerivAt_totalMass_zero`, `deriv_totalMass_eq_zero`,
  `totalMass_eq_of_isPreconnected`, `hasDerivAt_totalMomentum_zero`,
  `deriv_totalMomentum_eq_zero`, `totalMomentum_eq_of_isPreconnected`,
  `hasDerivAt_totalEnergy`, `deriv_totalEnergy_eq_zero`,
  `deriv_weightedTotalEnergy_eq_zero`,
  `totalEnergy_eq_of_isPreconnected`,
  `exists_nontrivial_isVlasovPoissonOn`, and
  `not_isVlasovPoissonOn_zero`.

## Source correspondence

- `\label{sec:vp}`, `\label{eq:Vlasov--Poisson}`:
  `electricField`, `chargeDensity`, `IsVlasovPoissonOn`.
- Section 2 mass and momentum definition (lines 113–127): `totalMass`, `totalMassReal`,
  `totalMomentum`, `totalMomentumReal`, `totalMass_eq_swap_integral`,
  `totalMomentum_eq_swap_integral`.
- `\label{eq:vlasov-advectb}` and phase-space incompressibility (lines 128–138):
  `vlasovVelocity`, `vlasovAdvectOp`, `vlasov_advect_iff_vlasovAdvectOp`,
  `vlasovVelocity_divergence_free`.
- Section 2 energy definition and conservation laws (lines 140–162): `kineticEnergy`,
  `potentialEnergy`, `totalEnergy`, `weightedTotalEnergy`,
  `potentialEnergy_eq_integral_one_sub_mul_phi`, `deriv_totalMass_eq_zero`,
  `deriv_totalMomentum_eq_zero`, `deriv_totalEnergy_eq_zero`.

## Formalization Notes

- **Potential energy formula and coupling-parameter normalization (Section 2, lines 147–162 of
  `arXiv:2311.09379v2`)**: Line 148 writes
  $\mathcal{E}_{\mathrm{pot}}(t) = \frac{1}{2}\int_{\Omega_x} |E(x,t)|^2\,\mathrm{d}x
  = \frac{1}{2}\iint_{\Omega_x} \rho(t,x)\phi(t,x)\,\mathrm{d}x$. Under the Poisson convention
  $\partial_{xx}\phi + 1 - l\int f\,\mathrm{d}v = 0$ and periodic
  spatial boundary conditions on $[0, L_x]$, integration by parts yields
  $\frac{1}{2}\int_0^{L_x} |-\partial_x\phi|^2\,\mathrm{d}x
  = \frac{1}{2}\int_0^{L_x} (1 - l\rho)\phi\,\mathrm{d}x$, which reduces to
  $-\frac{1}{2}\int_0^{L_x} \rho\phi\,\mathrm{d}x$ when $l = 1$ and
  $\int_0^{L_x} \phi\,\mathrm{d}x = 0$ (`potentialEnergy_eq_integral_one_sub_mul_phi`,
  `potentialEnergy_eq_neg_half_integral_chargeDensity_mul_phi`, and witness
  `potentialEnergy_ne_pos_rho_mul_phi_witness`). Differentiating
  $\mathcal{E} = \mathcal{E}_{\mathrm{pot}} + \mathcal{E}_{\mathrm{kin}}$ gives
  $\frac{\mathrm{d}\mathcal{E}}{\mathrm{d}t} = (1 - l)\int_0^{L_x} (\partial_x\phi)\,j\,\mathrm{d}x$
  (`hasDerivAt_totalEnergy`), so $\mathcal{E}$ is conserved at $l = 1$
  (`deriv_totalEnergy_eq_zero`), while for general $l \ne 0$ the rescaled energy
  $\frac{1}{l}\mathcal{E}_{\mathrm{pot}} + \mathcal{E}_{\mathrm{kin}}$ (`weightedTotalEnergy`) is
  conserved (`deriv_weightedTotalEnergy_eq_zero`).
-/

public section

open MeasureTheory
open scoped ContDiff

namespace Papers.arxiv_2311_09379

/-! ### Section 1: Physical Fields, Moments, and Energies -/

/-- Self-consistent 1d electric field $E(x, t) = -\partial_x \phi(x, t)$. -/
noncomputable def electricField (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := -deriv (fun y ↦ φ y t) x
lemma electricField_def (φ : ℝ → ℝ → ℝ) :
    electricField φ = fun x t ↦ -deriv (fun y ↦ φ y t) x := by rfl
@[simp, grind =] lemma electricField_apply (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    electricField φ x t = -deriv (fun y ↦ φ y t) x := by rfl

/-- Electron charge density $\rho(x, t) = \int_{-L_v}^{L_v} f(x, v, t)\,\mathrm{d}v$. -/
noncomputable def chargeDensity (Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ v in (-Lv)..Lv, f x v t
lemma chargeDensity_def (Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    chargeDensity Lv f = fun x t ↦ ∫ v in (-Lv)..Lv, f x v t := by rfl
@[simp, grind =] lemma chargeDensity_apply (Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    chargeDensity Lv f x t = ∫ v in (-Lv)..Lv, f x v t := by rfl

/-- Whole-line charge density
$\rho_{\mathbb{R}}(x, t) = \int_{\mathbb{R}} f(x, v, t)\,\mathrm{d}v$. -/
noncomputable def chargeDensityReal (f : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := ∫ v, f x v t
lemma chargeDensityReal_def (f : ℝ → ℝ → ℝ → ℝ) :
    chargeDensityReal f = fun x t ↦ ∫ v, f x v t := by rfl
@[simp, grind =] lemma chargeDensityReal_apply (f : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    chargeDensityReal f x t = ∫ v, f x v t := by rfl

/-- Momentum flux density $j(x, t) = \int_{-L_v}^{L_v} v f(x, v, t)\,\mathrm{d}v$. -/
noncomputable def fluxDensity (Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ v in (-Lv)..Lv, v * f x v t
lemma fluxDensity_def (Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    fluxDensity Lv f = fun x t ↦ ∫ v in (-Lv)..Lv, v * f x v t := by rfl
@[simp, grind =] lemma fluxDensity_apply (Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    fluxDensity Lv f x t = ∫ v in (-Lv)..Lv, v * f x v t := by rfl

/-- Whole-line flux density $j_{\mathbb{R}}(x, t) = \int_{\mathbb{R}} v f(x, v, t)\,\mathrm{d}v$. -/
noncomputable def fluxDensityReal (f : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := ∫ v, v * f x v t
lemma fluxDensityReal_def (f : ℝ → ℝ → ℝ → ℝ) :
    fluxDensityReal f = fun x t ↦ ∫ v, v * f x v t := by rfl
@[simp, grind =] lemma fluxDensityReal_apply (f : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    fluxDensityReal f x t = ∫ v, v * f x v t := by rfl

/-- Total mass (zeroth moment) $\mathcal{M}(t) = \int_0^{L_x} \rho(x, t)\,\mathrm{d}x$. -/
noncomputable def totalMass (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in 0..Lx, chargeDensity Lv f x t
lemma totalMass_def (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    totalMass Lx Lv f = fun t ↦ ∫ x in 0..Lx, chargeDensity Lv f x t := by rfl
@[simp, grind =] lemma totalMass_apply (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    totalMass Lx Lv f t = ∫ x in 0..Lx, chargeDensity Lv f x t := by rfl

/-- Whole-line total mass
$\mathcal{M}_{\mathbb{R}}(t) = \int_0^{L_x} \rho_{\mathbb{R}}(x, t)\,\mathrm{d}x$. -/
noncomputable def totalMassReal (Lx : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in 0..Lx, chargeDensityReal f x t
lemma totalMassReal_def (Lx : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    totalMassReal Lx f = fun t ↦ ∫ x in 0..Lx, chargeDensityReal f x t := by rfl
@[simp, grind =] lemma totalMassReal_apply (Lx : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    totalMassReal Lx f t = ∫ x in 0..Lx, chargeDensityReal f x t := by rfl

/-- Total momentum (first moment) $\mathcal{P}(t) = \int_0^{L_x} j(x, t)\,\mathrm{d}x$. -/
noncomputable def totalMomentum (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in 0..Lx, fluxDensity Lv f x t
lemma totalMomentum_def (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    totalMomentum Lx Lv f = fun t ↦ ∫ x in 0..Lx, fluxDensity Lv f x t := by rfl
@[simp, grind =] lemma totalMomentum_apply (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    totalMomentum Lx Lv f t = ∫ x in 0..Lx, fluxDensity Lv f x t := by rfl

/-- Whole-line total momentum
$\mathcal{P}_{\mathbb{R}}(t) = \int_0^{L_x} j_{\mathbb{R}}(x, t)\,\mathrm{d}x$. -/
noncomputable def totalMomentumReal (Lx : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in 0..Lx, fluxDensityReal f x t
lemma totalMomentumReal_def (Lx : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    totalMomentumReal Lx f = fun t ↦ ∫ x in 0..Lx, fluxDensityReal f x t := by rfl
@[simp, grind =] lemma totalMomentumReal_apply (Lx : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    totalMomentumReal Lx f t = ∫ x in 0..Lx, fluxDensityReal f x t := by rfl

/-! #### Iterated-Integral and Compact-Support Identities -/

/-- Expanded iterated-integral representation of `totalMass` on $[0, L_x] \times [-L_v, L_v]$. -/
theorem totalMass_eq_iterated_integral (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    totalMass Lx Lv f t = ∫ x in 0..Lx, ∫ v in (-Lv)..Lv, f x v t := by simp

/-- Fubini swap identity
$\mathcal{M}(t) = \int_{-L_v}^{L_v} \int_0^{L_x} f(x, v, t)\,\mathrm{d}x\,\mathrm{d}v$. -/
theorem totalMass_eq_swap_integral {Lx Lv : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (hf : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2 t) (Set.uIoc 0 Lx ×ˢ Set.uIoc (-Lv) Lv)) :
    totalMass Lx Lv f t = ∫ v in (-Lv)..Lv, ∫ x in 0..Lx, f x v t := by
  rw [totalMass_apply]; simp_rw [chargeDensity_apply]
  exact intervalIntegral_intervalIntegral_swap hf

/-- Product-domain integral representation
$\mathcal{M}(t) = \iint_{[0, L_x] \times [-L_v, L_v]} f(x, v, t)\,\mathrm{d}(x, v)$. -/
theorem totalMass_eq_setIntegral_Icc_prod
    {Lx Lv : ℝ} (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv) {f : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (hf : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2 t) (Set.Icc 0 Lx ×ˢ Set.Icc (-Lv) Lv)) :
    totalMass Lx Lv f t = ∫ p in Set.Icc 0 Lx ×ˢ Set.Icc (-Lv) Lv, f p.1 p.2 t := by
  have hf' : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2 t)
      (Set.Icc 0 Lx ×ˢ Set.Icc (-Lv) Lv) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod, setIntegral_prod (fun p : ℝ × ℝ ↦ f p.1 p.2 t) hf',
    totalMass_apply, intervalIntegral.integral_of_le hLx, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  rw [chargeDensity_apply, intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc]

/-- Fubini swap identity for `totalMassReal` on $[0, L_x] \times \mathbb{R}$. -/
theorem totalMassReal_eq_swap_integral {Lx : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (hf : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2 t)
      ((volume.restrict (Set.uIoc 0 Lx)).prod volume)) :
    totalMassReal Lx f t = ∫ v, ∫ x in 0..Lx, f x v t := by
  rw [totalMassReal_apply]; simp_rw [chargeDensityReal_apply]
  exact intervalIntegral_integral_swap hf

/-- Expanded iterated-integral representation of `totalMomentum`. -/
theorem totalMomentum_eq_iterated_integral (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    totalMomentum Lx Lv f t = ∫ x in 0..Lx, ∫ v in (-Lv)..Lv, v * f x v t := by simp

/-- Fubini swap identity
$\mathcal{P}(t) = \int_{-L_v}^{L_v} \int_0^{L_x} v f(x, v, t)\,\mathrm{d}x\,\mathrm{d}v$. -/
theorem totalMomentum_eq_swap_integral {Lx Lv : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (hf : IntegrableOn (fun p : ℝ × ℝ ↦ p.2 * f p.1 p.2 t) (Set.uIoc 0 Lx ×ˢ Set.uIoc (-Lv) Lv)) :
    totalMomentum Lx Lv f t = ∫ v in (-Lv)..Lv, ∫ x in 0..Lx, v * f x v t := by
  rw [totalMomentum_apply]; simp_rw [fluxDensity_apply]
  exact intervalIntegral_intervalIntegral_swap hf

/-- Product-domain integral representation
$\mathcal{P}(t) = \iint_{[0, L_x] \times [-L_v, L_v]} v f(x, v, t)\,\mathrm{d}(x, v)$. -/
theorem totalMomentum_eq_setIntegral_Icc_prod
    {Lx Lv : ℝ} (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv) {f : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (hf : IntegrableOn (fun p : ℝ × ℝ ↦ p.2 * f p.1 p.2 t) (Set.Icc 0 Lx ×ˢ Set.Icc (-Lv) Lv)) :
    totalMomentum Lx Lv f t = ∫ p in Set.Icc 0 Lx ×ˢ Set.Icc (-Lv) Lv, p.2 * f p.1 p.2 t := by
  have hf' : IntegrableOn (fun p : ℝ × ℝ ↦ p.2 * f p.1 p.2 t)
      (Set.Icc 0 Lx ×ˢ Set.Icc (-Lv) Lv) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod, setIntegral_prod (fun p : ℝ × ℝ ↦ p.2 * f p.1 p.2 t) hf',
    totalMomentum_apply, intervalIntegral.integral_of_le hLx, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  rw [fluxDensity_apply, intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc]

/-- Fubini swap identity for `totalMomentumReal` on $[0, L_x] \times \mathbb{R}$. -/
theorem totalMomentumReal_eq_swap_integral {Lx : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (hf : Integrable (fun p : ℝ × ℝ ↦ p.2 * f p.1 p.2 t)
      ((volume.restrict (Set.uIoc 0 Lx)).prod volume)) :
    totalMomentumReal Lx f t = ∫ v, ∫ x in 0..Lx, v * f x v t := by
  rw [totalMomentumReal_apply]; simp_rw [fluxDensityReal_apply]
  exact intervalIntegral_integral_swap hf

private lemma integral_eq_intervalIntegral_of_support_subset_Icc
    {Lv : ℝ} (hLv : 0 ≤ Lv) {g : ℝ → ℝ} (hsupp : Function.support g ⊆ Set.Icc (-Lv) Lv) :
    ∫ v, g v = ∫ v in (-Lv)..Lv, g v := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc, Set.indicator_eq_self.mpr hsupp]

/-- When $v \mapsto f(x, v, t)$ is supported in $[-L_v, L_v]$ ($0 \le L_v$), `chargeDensityReal`
agrees with `chargeDensity Lv`. -/
theorem chargeDensityReal_eq_chargeDensity_of_support_subset
    {Lv : ℝ} (hLv : 0 ≤ Lv) {f : ℝ → ℝ → ℝ → ℝ} {x t : ℝ}
    (hsupp : Function.support (fun v ↦ f x v t) ⊆ Set.Icc (-Lv) Lv) :
    chargeDensityReal f x t = chargeDensity Lv f x t :=
  integral_eq_intervalIntegral_of_support_subset_Icc hLv hsupp

/-- When $v \mapsto f(x, v, t)$ is supported in $[-L_v, L_v]$ ($0 \le L_v$), `fluxDensityReal`
agrees with `fluxDensity Lv`. -/
theorem fluxDensityReal_eq_fluxDensity_of_support_subset
    {Lv : ℝ} (hLv : 0 ≤ Lv) {f : ℝ → ℝ → ℝ → ℝ} {x t : ℝ}
    (hsupp : Function.support (fun v ↦ f x v t) ⊆ Set.Icc (-Lv) Lv) :
    fluxDensityReal f x t = fluxDensity Lv f x t :=
  integral_eq_intervalIntegral_of_support_subset_Icc hLv
    ((Function.support_mul_subset_right (fun v ↦ v) (fun v ↦ f x v t)).trans hsupp)

/-- When $v \mapsto f(x, v, t)$ is supported in $[-L_v, L_v]$ ($0 \le L_v$) for all $x$,
`totalMassReal` agrees with `totalMass`. -/
theorem totalMassReal_eq_totalMass_of_support_subset
    {Lx Lv : ℝ} (hLv : 0 ≤ Lv) {f : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (hsupp : ∀ x, Function.support (fun v ↦ f x v t) ⊆ Set.Icc (-Lv) Lv) :
    totalMassReal Lx f t = totalMass Lx Lv f t := by
  simp only [totalMassReal_apply, totalMass_apply]
  congr 1; ext x
  exact chargeDensityReal_eq_chargeDensity_of_support_subset hLv (hsupp x)

/-- When $v \mapsto f(x, v, t)$ is supported in $[-L_v, L_v]$ ($0 \le L_v$) for all $x$,
`totalMomentumReal` agrees with `totalMomentum`. -/
theorem totalMomentumReal_eq_totalMomentum_of_support_subset
    {Lx Lv : ℝ} (hLv : 0 ≤ Lv) {f : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (hsupp : ∀ x, Function.support (fun v ↦ f x v t) ⊆ Set.Icc (-Lv) Lv) :
    totalMomentumReal Lx f t = totalMomentum Lx Lv f t := by
  simp only [totalMomentumReal_apply, totalMomentum_apply]
  congr 1; ext x
  exact fluxDensityReal_eq_fluxDensity_of_support_subset hLv (hsupp x)

/-! #### Energy Functionals -/

/-- Kinetic energy $\mathcal{E}_{\mathrm{kin}}(t) = \frac{1}{2} \int_{-L_v}^{L_v} \int_0^{L_x}
f(x, v, t) |v|^2\,\mathrm{d}x\,\mathrm{d}v$. -/
noncomputable def kineticEnergy (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ v in (-Lv)..Lv, ∫ x in 0..Lx, f x v t * |v| ^ 2
lemma kineticEnergy_def (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    kineticEnergy Lx Lv f =
      fun t ↦ (1 / 2) * ∫ v in (-Lv)..Lv, ∫ x in 0..Lx, f x v t * |v| ^ 2 := by rfl
@[simp, grind =] lemma kineticEnergy_apply (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    kineticEnergy Lx Lv f t = (1 / 2) * ∫ v in (-Lv)..Lv, ∫ x in 0..Lx, f x v t * |v| ^ 2 := by rfl

/-- Whole-velocity-line kinetic energy
$\mathcal{E}_{\mathrm{kin}, \mathbb{R}}(t) = \frac{1}{2} \int_{\mathbb{R}} \int_0^{L_x}
f(x, v, t) |v|^2\,\mathrm{d}x\,\mathrm{d}v$. -/
noncomputable def kineticEnergyReal (Lx : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ v, ∫ x in 0..Lx, f x v t * |v| ^ 2
lemma kineticEnergyReal_def (Lx : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    kineticEnergyReal Lx f = fun t ↦ (1 / 2) * ∫ v, ∫ x in 0..Lx, f x v t * |v| ^ 2 := by rfl
@[simp, grind =] lemma kineticEnergyReal_apply (Lx : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    kineticEnergyReal Lx f t = (1 / 2) * ∫ v, ∫ x in 0..Lx, f x v t * |v| ^ 2 := by rfl

/-- When $v \mapsto f(x, v, t)$ is supported in $[-L_v, L_v]$ ($0 \le L_v$) for all $x$,
`kineticEnergyReal` agrees with `kineticEnergy`. -/
theorem kineticEnergyReal_eq_kineticEnergy_of_support_subset
    {Lx Lv : ℝ} (hLv : 0 ≤ Lv) {f : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (hsupp : ∀ x, Function.support (fun v ↦ f x v t) ⊆ Set.Icc (-Lv) Lv) :
    kineticEnergyReal Lx f t = kineticEnergy Lx Lv f t := by
  simp only [kineticEnergyReal_apply, kineticEnergy_apply]; congr 1
  apply integral_eq_intervalIntegral_of_support_subset_Icc hLv
  intro v hv; by_contra hvIcc
  have hfx : ∀ x, f x v t = 0 := fun x ↦ by_contra fun hne ↦ hvIcc (hsupp x hne)
  exact hv (by simp [hfx])

/-- Electrostatic potential energy
$\mathcal{E}_{\mathrm{pot}}(t) = \frac{1}{2} \int_0^{L_x} |E(x, t)|^2\,\mathrm{d}x$. -/
noncomputable def potentialEnergy (Lx : ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ x in 0..Lx, |electricField φ x t| ^ 2
lemma potentialEnergy_def (Lx : ℝ) (φ : ℝ → ℝ → ℝ) :
    potentialEnergy Lx φ = fun t ↦ (1 / 2) * ∫ x in 0..Lx, |electricField φ x t| ^ 2 := by rfl
@[simp, grind =] lemma potentialEnergy_apply (Lx : ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) :
    potentialEnergy Lx φ t = (1 / 2) * ∫ x in 0..Lx, |electricField φ x t| ^ 2 := by rfl

/-- Total energy
$\mathcal{E}(t) = \mathcal{E}_{\mathrm{pot}}(t) + \mathcal{E}_{\mathrm{kin}}(t)$. -/
noncomputable def totalEnergy
    (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  potentialEnergy Lx φ t + kineticEnergy Lx Lv f t
lemma totalEnergy_def (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    totalEnergy Lx Lv f φ = fun t ↦ potentialEnergy Lx φ t + kineticEnergy Lx Lv f t := by rfl
@[simp, grind =] lemma totalEnergy_apply
    (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) :
    totalEnergy Lx Lv f φ t = potentialEnergy Lx φ t + kineticEnergy Lx Lv f t := by rfl

/-- Coupling-weighted total energy
$\mathcal{E}_l(t) = \frac{1}{l} \mathcal{E}_{\mathrm{pot}}(t) + \mathcal{E}_{\mathrm{kin}}(t)$. -/
noncomputable def weightedTotalEnergy
    (Lx Lv l : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / l) * potentialEnergy Lx φ t + kineticEnergy Lx Lv f t
lemma weightedTotalEnergy_def (Lx Lv l : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    weightedTotalEnergy Lx Lv l f φ =
      fun t ↦ (1 / l) * potentialEnergy Lx φ t + kineticEnergy Lx Lv f t := by rfl
@[simp, grind =] lemma weightedTotalEnergy_apply
    (Lx Lv l : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) :
    weightedTotalEnergy Lx Lv l f φ t =
      (1 / l) * potentialEnergy Lx φ t + kineticEnergy Lx Lv f t := by rfl
@[simp, grind =] lemma weightedTotalEnergy_one
    (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    weightedTotalEnergy Lx Lv 1 f φ = totalEnergy Lx Lv f φ := by ext t; simp
lemma weightedTotalEnergy_one_apply
    (Lx Lv : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) :
    weightedTotalEnergy Lx Lv 1 f φ t = totalEnergy Lx Lv f φ t := by simp

/-! ### Section 2: Phase-Space Velocity Field and Divergence-Free Identity -/

/-- Phase-space Vlasov velocity field $\mathbf{u}(x, v, t) = (v, \partial_x \phi(x, t))$. -/
noncomputable def vlasovVelocity (φ : ℝ → ℝ → ℝ) (x v t : ℝ) : ℝ × ℝ :=
  (v, deriv (fun y ↦ φ y t) x)
lemma vlasovVelocity_def (φ : ℝ → ℝ → ℝ) :
    vlasovVelocity φ = fun x v t ↦ (v, deriv (fun y ↦ φ y t) x) := by rfl
@[simp, grind =] lemma vlasovVelocity_apply (φ : ℝ → ℝ → ℝ) (x v t : ℝ) :
    vlasovVelocity φ x v t = (v, deriv (fun y ↦ φ y t) x) := by rfl

/-- Phase-space directional advection operator
$(\mathbf{u} \cdot \nabla^{\mathbf{u}} f)(x, v, t) = u_1\,\partial_x f + u_2\,\partial_v f$. -/
noncomputable def vlasovAdvectOp
    (φ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x v t : ℝ) : ℝ :=
  (vlasovVelocity φ x v t).1 * deriv (fun y ↦ f y v t) x +
    (vlasovVelocity φ x v t).2 * deriv (fun w ↦ f x w t) v
lemma vlasovAdvectOp_def (φ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    vlasovAdvectOp φ f = fun x v t ↦
      (vlasovVelocity φ x v t).1 * deriv (fun y ↦ f y v t) x +
        (vlasovVelocity φ x v t).2 * deriv (fun w ↦ f x w t) v := by rfl
@[simp, grind =] lemma vlasovAdvectOp_apply
    (φ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x v t : ℝ) :
    vlasovAdvectOp φ f x v t =
      v * deriv (fun y ↦ f y v t) x + deriv (fun y ↦ φ y t) x * deriv (fun w ↦ f x w t) v := by
  rfl

/-- Equivalence between the expanded Vlasov advection equation
and the compact form $\partial_t f + \mathbf{u} \cdot \nabla^{\mathbf{u}} f = 0$. -/
theorem vlasov_advect_iff_vlasovAdvectOp
    (φ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x v t : ℝ) :
    deriv (f x v) t + v * deriv (fun y ↦ f y v t) x +
        deriv (fun y ↦ φ y t) x * deriv (fun w ↦ f x w t) v = 0 ↔
      deriv (f x v) t + vlasovAdvectOp φ f x v t = 0 := by
  simp [add_assoc]

/-- The first Vlasov velocity component $x' \mapsto v$ has spatial derivative $0$. -/
theorem hasDerivAt_vlasovVelocity_fst (φ : ℝ → ℝ → ℝ) (x v t : ℝ) :
    HasDerivAt (fun x' ↦ (vlasovVelocity φ x' v t).1) 0 x := by
  simpa only [vlasovVelocity_apply] using hasDerivAt_const x v

/-- Differentiability of the first Vlasov velocity component with respect to position $x$. -/
theorem differentiableAt_vlasovVelocity_fst (φ : ℝ → ℝ → ℝ) (x v t : ℝ) :
    DifferentiableAt ℝ (fun x' ↦ (vlasovVelocity φ x' v t).1) x :=
  (hasDerivAt_vlasovVelocity_fst φ x v t).differentiableAt

/-- Vanishing spatial derivative $\partial_x u_1(x, v, t) = 0$. -/
theorem deriv_vlasovVelocity_fst (φ : ℝ → ℝ → ℝ) (x v t : ℝ) :
    deriv (fun x' ↦ (vlasovVelocity φ x' v t).1) x = 0 :=
  (hasDerivAt_vlasovVelocity_fst φ x v t).deriv

/-- The second Vlasov velocity component $v' \mapsto \partial_x \phi(x, t)$ has velocity
derivative $0$. -/
theorem hasDerivAt_vlasovVelocity_snd (φ : ℝ → ℝ → ℝ) (x v t : ℝ) :
    HasDerivAt (fun v' ↦ (vlasovVelocity φ x v' t).2) 0 v := by
  simpa only [vlasovVelocity_apply] using hasDerivAt_const v (deriv (fun y ↦ φ y t) x)

/-- Differentiability of the second Vlasov velocity component with respect to velocity $v$. -/
theorem differentiableAt_vlasovVelocity_snd (φ : ℝ → ℝ → ℝ) (x v t : ℝ) :
    DifferentiableAt ℝ (fun v' ↦ (vlasovVelocity φ x v' t).2) v :=
  (hasDerivAt_vlasovVelocity_snd φ x v t).differentiableAt

/-- Vanishing velocity derivative $\partial_v u_2(x, v, t) = 0$. -/
theorem deriv_vlasovVelocity_snd (φ : ℝ → ℝ → ℝ) (x v t : ℝ) :
    deriv (fun v' ↦ (vlasovVelocity φ x v' t).2) v = 0 :=
  (hasDerivAt_vlasovVelocity_snd φ x v t).deriv

/-- Phase-space divergence-free identity $\partial_x u_1 + \partial_v u_2 = 0$. -/
theorem vlasovVelocity_divergence_free (φ : ℝ → ℝ → ℝ) (x v t : ℝ) :
    deriv (fun x' ↦ (vlasovVelocity φ x' v t).1) x +
      deriv (fun v' ↦ (vlasovVelocity φ x v' t).2) v = 0 := by
  rw [deriv_vlasovVelocity_fst, deriv_vlasovVelocity_snd, add_zero]

/-! ### Section 3: Classical 1d+1d Vlasov–Poisson Solutions and Conservation Laws -/

/-- Classical smooth 1d+1d Vlasov–Poisson solution on spatial period $L_x > 0$, velocity box
$[-L_v, L_v]$ ($L_v > 0$), coupling parameter $l$, and time set $I \subseteq \mathbb{R}$:
$(f, \phi)$ has $C^2$ distribution $f$ and $C^3$ potential $\phi$, spatial $L_x$-periodicity,
vanishing distribution at $v = \pm L_v$, and pointwise Vlasov and Poisson equations on $I$. -/
def IsVlasovPoissonOn
    (Lx Lv l : ℝ) (I : Set ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  0 < Lx ∧ 0 < Lv ∧ ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∧
    ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ φ p.1 p.2) ∧
    (∀ v t, Function.Periodic (fun x ↦ f x v t) Lx) ∧ (∀ t, Function.Periodic (fun x ↦ φ x t) Lx) ∧
    (∀ x, ∀ t ∈ I, f x (-Lv) t = 0 ∧ f x Lv t = 0) ∧
    (∀ x, ∀ v ∈ Set.Icc (-Lv) Lv, ∀ t ∈ I,
      deriv (f x v) t + v * deriv (fun y ↦ f y v t) x +
        deriv (fun y ↦ φ y t) x * deriv (fun w ↦ f x w t) v = 0) ∧
    (∀ x, ∀ t ∈ I,
      deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x + 1 - l * chargeDensity Lv f x t = 0)

lemma isVlasovPoissonOn_def
    (Lx Lv l : ℝ) (I : Set ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    IsVlasovPoissonOn Lx Lv l I f φ =
      (0 < Lx ∧ 0 < Lv ∧ ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∧
        ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ φ p.1 p.2) ∧
        (∀ v t, Function.Periodic (fun x ↦ f x v t) Lx) ∧
        (∀ t, Function.Periodic (fun x ↦ φ x t) Lx) ∧
        (∀ x, ∀ t ∈ I, f x (-Lv) t = 0 ∧ f x Lv t = 0) ∧
        (∀ x, ∀ v ∈ Set.Icc (-Lv) Lv, ∀ t ∈ I,
          deriv (f x v) t + v * deriv (fun y ↦ f y v t) x +
            deriv (fun y ↦ φ y t) x * deriv (fun w ↦ f x w t) v = 0) ∧
        (∀ x, ∀ t ∈ I,
          deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x + 1 - l * chargeDensity Lv f x t = 0)) := by rfl

@[simp, grind =] lemma isVlasovPoissonOn_iff
    (Lx Lv l : ℝ) (I : Set ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    IsVlasovPoissonOn Lx Lv l I f φ ↔
      0 < Lx ∧ 0 < Lv ∧ ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∧
        ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ φ p.1 p.2) ∧
        (∀ v t, Function.Periodic (fun x ↦ f x v t) Lx) ∧
        (∀ t, Function.Periodic (fun x ↦ φ x t) Lx) ∧
        (∀ x, ∀ t ∈ I, f x (-Lv) t = 0 ∧ f x Lv t = 0) ∧
        (∀ x, ∀ v ∈ Set.Icc (-Lv) Lv, ∀ t ∈ I,
          deriv (f x v) t + v * deriv (fun y ↦ f y v t) x +
            deriv (fun y ↦ φ y t) x * deriv (fun w ↦ f x w t) v = 0) ∧
        (∀ x, ∀ t ∈ I,
          deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x + 1 - l * chargeDensity Lv f x t = 0) := by rfl

namespace IsVlasovPoissonOn
section Projections
variable {Lx Lv l : ℝ} {I : Set ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

/-- Positivity of the spatial period $L_x > 0$. -/
theorem lx_pos (h : IsVlasovPoissonOn Lx Lv l I f φ) : 0 < Lx := h.1
/-- Positivity of the velocity half-width $L_v > 0$. -/
theorem lv_pos (h : IsVlasovPoissonOn Lx Lv l I f φ) : 0 < Lv := h.2.1
/-- Joint $C^2$ regularity of $f(x, v, t)$. -/
theorem contDiff_f (h : IsVlasovPoissonOn Lx Lv l I f φ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) := h.2.2.1
/-- Joint $C^3$ regularity of $\phi(x, t)$. -/
theorem contDiff_phi (h : IsVlasovPoissonOn Lx Lv l I f φ) :
    ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ φ p.1 p.2) := h.2.2.2.1
/-- Spatial $L_x$-periodicity of $x \mapsto f(x, v, t)$. -/
theorem periodic_f (h : IsVlasovPoissonOn Lx Lv l I f φ) (v t : ℝ) :
    Function.Periodic (fun x ↦ f x v t) Lx := h.2.2.2.2.1 v t
/-- Spatial $L_x$-periodicity of $x \mapsto \phi(x, t)$. -/
theorem periodic_phi (h : IsVlasovPoissonOn Lx Lv l I f φ) (t : ℝ) :
    Function.Periodic (fun x ↦ φ x t) Lx := h.2.2.2.2.2.1 t
/-- Vanishing of $f$ at $v = \pm L_v$ for $t \in I$. -/
theorem boundary_vel (h : IsVlasovPoissonOn Lx Lv l I f φ) (x : ℝ) {t : ℝ} (ht : t ∈ I) :
    f x (-Lv) t = 0 ∧ f x Lv t = 0 := h.2.2.2.2.2.2.1 x t ht
/-- Pointwise Vlasov transport equation on $\mathbb{R} \times [-L_v, L_v] \times I$. -/
theorem vlasov_eq (h : IsVlasovPoissonOn Lx Lv l I f φ)
    (x : ℝ) {v : ℝ} (hv : v ∈ Set.Icc (-Lv) Lv) {t : ℝ} (ht : t ∈ I) :
    deriv (f x v) t + v * deriv (fun y ↦ f y v t) x +
      deriv (fun y ↦ φ y t) x * deriv (fun w ↦ f x w t) v = 0 :=
  h.2.2.2.2.2.2.2.1 x v hv t ht
/-- Compact form $\partial_t f + \mathbf{u} \cdot \nabla^{\mathbf{u}} f = 0$ on
$[-L_v, L_v] \times I$. -/
theorem vlasovAdvectOp_eq_zero (h : IsVlasovPoissonOn Lx Lv l I f φ)
    (x : ℝ) {v : ℝ} (hv : v ∈ Set.Icc (-Lv) Lv) {t : ℝ} (ht : t ∈ I) :
    deriv (f x v) t + vlasovAdvectOp φ f x v t = 0 :=
  (vlasov_advect_iff_vlasovAdvectOp φ f x v t).mp (h.vlasov_eq x hv ht)
/-- Pointwise Poisson equation $\partial_{xx}\phi + 1 - l \rho = 0$ on $\mathbb{R} \times I$. -/
theorem poisson_eq (h : IsVlasovPoissonOn Lx Lv l I f φ) (x : ℝ) {t : ℝ} (ht : t ∈ I) :
    deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x + 1 - l * chargeDensity Lv f x t = 0 :=
  h.2.2.2.2.2.2.2.2 x t ht
end Projections
end IsVlasovPoissonOn

/-- Compact velocity support inside $(-L_v, L_v)$ implies $f(x, \pm L_v, t) = 0$. -/
theorem boundary_vel_of_support_subset_Ioo {Lv : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x t : ℝ}
    (hsupp : Function.support (fun v ↦ f x v t) ⊆ Set.Ioo (-Lv) Lv) :
    f x (-Lv) t = 0 ∧ f x Lv t = 0 :=
  ⟨by_contra fun hne ↦ (hsupp hne).1.ne rfl, by_contra fun hne ↦ (hsupp hne).2.ne rfl⟩

/-! #### Private Calculus and Periodic Integration Helpers -/

private lemma periodic_deriv {g : ℝ → ℝ} {L : ℝ} (hg : Function.Periodic g L) :
    Function.Periodic (deriv g) L := fun x ↦ by
  have hshift : (fun y ↦ g (y + L)) = g := funext fun y ↦ hg y
  rw [← deriv_comp_add_const, hshift]

private lemma integral_deriv_eq_zero_of_periodic
    {g : ℝ → ℝ} {L : ℝ} (hd : Differentiable ℝ g)
    (hi : IntervalIntegrable (deriv g) volume 0 L) (hp : Function.Periodic g L) :
    ∫ x in 0..L, deriv g x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hd x).hasDerivAt) hi]
  have hL : g L = g 0 := by simpa only [zero_add] using hp 0
  rw [hL, sub_self]

private lemma integral_mul_deriv_eq_neg_of_periodic
    {u v u' v' : ℝ → ℝ} {L : ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hu' : Continuous u') (hv' : Continuous v')
    (hpu : Function.Periodic u L) (hpv : Function.Periodic v L) :
    ∫ x in 0..L, u x * v' x = -∫ x in 0..L, u' x * v x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (fun x _ ↦ hu x) (fun x _ ↦ hv x) (hu'.intervalIntegrable 0 L) (hv'.intervalIntegrable 0 L)
  have huL : u L = u 0 := by simpa only [zero_add] using hpu 0
  have hvL : v L = v 0 := by simpa only [zero_add] using hpv 0
  rw [hibp, huL, hvL, sub_self, zero_sub]

private lemma intervalIntegral_swap_of_continuous
    (F : ℝ → ℝ → ℝ) (hF : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y :=
  intervalIntegral_intervalIntegral_swap
    ((hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

private lemma hasDerivAt_half_sq {g : ℝ → ℝ} {x g' : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ (1 / 2) * g y ^ 2) (g x * g') x := by
  have hm : HasDerivAt (fun y ↦ (1 / 2) * (g y * g y)) ((1 / 2) * (g' * g x + g x * g')) x :=
    (hg.mul hg).const_mul (1 / 2)
  have hfun : (fun y ↦ (1 / 2) * (g y * g y)) = fun y ↦ (1 / 2) * g y ^ 2 := funext fun y ↦ by ring
  have hval : (1 / 2) * (g' * g x + g x * g') = g x * g' := by ring
  rwa [hfun, hval] at hm

private lemma hasDerivAt_fst_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × E → ℝ} (hg : ContDiff ℝ 1 g) (x : ℝ) (y : E) :
    HasDerivAt (fun x' ↦ g (x', y)) (fderiv ℝ g (x, y) (1, 0)) x :=
  ((hg.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).hasDerivAt

private lemma hasDerivAt_snd_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x : E) (y : ℝ) :
    HasDerivAt (fun y' ↦ g (x, y')) (fderiv ℝ g (x, y) (0, 1)) y :=
  ((hg.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).hasDerivAt

private lemma contDiff_deriv_fst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {n : ℕ} {g : ℝ × E → ℝ} (hg : ContDiff ℝ m g) (hm : (n : ℕ∞ω) + 1 ≤ m) :
    ContDiff ℝ n (fun p : ℝ × E ↦ deriv (fun x ↦ g (x, p.2)) p.1) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le ((le_add_of_nonneg_left zero_le).trans hm)
  have heq : (fun p : ℝ × E ↦ deriv (fun x ↦ g (x, p.2)) p.1) =
      fun p : ℝ × E ↦ (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × E)) (fderiv ℝ g p) :=
    funext fun p ↦ (hasDerivAt_fst_of_contDiff hg1 p.1 p.2).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × E)).contDiff.comp (hg.fderiv_right hm)

private lemma contDiff_deriv_snd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {n : ℕ} {g : E × ℝ → ℝ} (hg : ContDiff ℝ m g) (hm : (n : ℕ∞ω) + 1 ≤ m) :
    ContDiff ℝ n (fun p : E × ℝ ↦ deriv (fun y ↦ g (p.1, y)) p.2) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le ((le_add_of_nonneg_left zero_le).trans hm)
  have heq : (fun p : E × ℝ ↦ deriv (fun y ↦ g (p.1, y)) p.2) =
      fun p : E × ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : E × ℝ)) (fderiv ℝ g p) :=
    funext fun p ↦ (hasDerivAt_snd_of_contDiff hg1 p.1 p.2).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : E × ℝ)).contDiff.comp (hg.fderiv_right hm)

private lemma deriv_comm_of_contDiff
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (x t : ℝ) :
    deriv (fun y ↦ deriv (fun s ↦ ψ (y, s)) t) x =
      deriv (fun s ↦ deriv (fun y ↦ ψ (y, s)) x) t := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hfd : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) (x, t)) (x, t) :=
    ((hψ.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have heq_t : (fun y ↦ deriv (fun s ↦ ψ (y, s)) t) =
      fun y ↦ (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)) (fderiv ℝ ψ (y, t)) :=
    funext fun y ↦ (hasDerivAt_snd_of_contDiff hψ1 y t).deriv
  have heq_x : (fun s ↦ deriv (fun y ↦ ψ (y, s)) x) =
      fun s ↦ (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)) (fderiv ℝ ψ (x, s)) :=
    funext fun s ↦ (hasDerivAt_fst_of_contDiff hψ1 x s).deriv
  have h1 : HasDerivAt
      (fun y ↦ (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)) (fderiv ℝ ψ (y, t)))
      (fderiv ℝ (fderiv ℝ ψ) (x, t) (1, 0) (0, 1)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp x
      (hfd.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)))).hasDerivAt
  have h2 : HasDerivAt
      (fun s ↦ (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)) (fderiv ℝ ψ (x, s)))
      (fderiv ℝ (fderiv ℝ ψ) (x, t) (0, 1) (1, 0)) t :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp t
      (hfd.comp t ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)))).hasDerivAt
  rw [heq_t, heq_x, h1.deriv, h2.deriv]
  exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma hasDerivAt_intervalIntegral_of_contDiff
    {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 F.uncurry) (a b s₀ : ℝ) :
    HasDerivAt (fun s ↦ ∫ v in a..b, F s v)
      (∫ v in a..b, deriv (fun s ↦ F s v) s₀) s₀ := by
  have hFD := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (a := a) (b := b) (x₀ := s₀) Filter.univ_mem hF.contDiffOn
  have hD : HasDerivAt (fun s ↦ ∫ v in a..b, F s v)
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
        (∫ v in a..b, fderiv ℝ (fun s ↦ F s v) s₀)) s₀ := hFD.hasDerivAt
  have hfderiv_eq : (fun v ↦ fderiv ℝ (fun s ↦ F s v) s₀) =
      fun v ↦ (fderiv ℝ F.uncurry (s₀, v)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
    ext v
    have h1 : HasFDerivAt F.uncurry (fderiv ℝ F.uncurry (s₀, v)) (s₀, v) :=
      (hF.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun s ↦ (s, v)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s₀ :=
      (hasFDerivAt_id s₀).prodMk (hasFDerivAt_const v s₀)
    have hcomp := h1.comp s₀ h2
    change HasFDerivAt (fun s ↦ F s v) _ s₀ at hcomp
    rw [hcomp.fderiv]
  have hcont : Continuous (fun v ↦ fderiv ℝ (fun s ↦ F s v) s₀) := by
    rw [hfderiv_eq]
    have hcont_fd : Continuous (fderiv ℝ F.uncurry) :=
      (hF.fderiv_right (m := 0) (by norm_num)).continuous
    exact (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ) |>.continuous.comp
      (hcont_fd.comp (continuous_const.prodMk continuous_id))
  rwa [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
    (hcont.intervalIntegrable a b)] at hD

private lemma eq_of_isPreconnected_of_hasDerivAt_zero
    {I : Set ℝ} (hP : IsPreconnected I) {g : ℝ → ℝ} (hg : ∀ t ∈ I, HasDerivAt g 0 t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    g t₁ = g t₂ := by
  have hstep : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → g a = g b := fun a ha b hb hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hsub : Set.Icc a b ⊆ I := hP.ordConnected.out ha hb
      have hcont : ContinuousOn g (Set.Icc a b) :=
        fun t ht ↦ (hg t (hsub ht)).continuousAt.continuousWithinAt
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hcont
        (fun t ht ↦ hg t (hsub (Set.Ioo_subset_Icc_self ht)))
      linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]
  exact (le_total t₁ t₂).elim (hstep t₁ ht₁ t₂ ht₂) fun hle ↦ (hstep t₂ ht₂ t₁ ht₁ hle).symm

private lemma contDiff_f_deriv_t
    {f : ℝ → ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ deriv (f p.1 p.2.1) p.2.2) := by
  have hg : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 q.1.2 q.2) :=
    hf.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))
  exact (contDiff_deriv_snd (n := 1) hg (by norm_num)).comp
    ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd)

private lemma contDiff_f_deriv_x
    {f : ℝ → ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ f y p.2.1 p.2.2) p.1) :=
  contDiff_deriv_fst (n := 1) hf (by norm_num)

private lemma contDiff_f_deriv_v
    {f : ℝ → ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ deriv (fun w ↦ f p.1 w p.2.2) p.2.1) := by
  have hg : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ f q.2.1 q.1 q.2.2) :=
    hf.comp (contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd))
  exact (contDiff_deriv_fst (n := 1) hg (by norm_num)).comp
    (contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd))

private lemma contDiff_phi_deriv_x
    {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ φ p.1 p.2)) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ y p.2) p.1) :=
  contDiff_deriv_fst (n := 2) hφ (by norm_num)

private lemma contDiff_chargeDensity
    {Lv : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ chargeDensity Lv f p.1 p.2) := by
  simp only [chargeDensity_apply]
  exact (hf.comp (contDiff_fst.fst.prodMk
    (contDiff_snd.prodMk contDiff_fst.snd))).parametric_intervalIntegral

private lemma contDiff_fluxDensity
    {Lv : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ fluxDensity Lv f p.1 p.2) := by
  simp only [fluxDensity_apply]
  exact (contDiff_snd.mul (hf.comp (contDiff_fst.fst.prodMk
    (contDiff_snd.prodMk contDiff_fst.snd)))).parametric_intervalIntegral

private lemma periodic_fluxDensity
    {Lx Lv : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hp : ∀ v t, Function.Periodic (fun x ↦ f x v t) Lx) (t : ℝ) :
    Function.Periodic (fun x ↦ fluxDensity Lv f x t) Lx :=
  fun x ↦ by simp only [fluxDensity_apply, hp _ t x]

section SolutionHelpers
variable {Lx Lv l : ℝ} {I : Set ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

private lemma differentiable_f_vel (h : IsVlasovPoissonOn Lx Lv l I f φ) (x t : ℝ) :
    Differentiable ℝ (fun w ↦ f x w t) :=
  (h.contDiff_f.comp
    (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable (by norm_num)

private lemma continuous_deriv_f_vel (h : IsVlasovPoissonOn Lx Lv l I f φ) (x t : ℝ) :
    Continuous (deriv (fun w ↦ f x w t)) :=
  ((contDiff_f_deriv_v h.contDiff_f).comp
    (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).continuous

private lemma differentiable_f_pos (h : IsVlasovPoissonOn Lx Lv l I f φ) (v t : ℝ) :
    Differentiable ℝ (fun y ↦ f y v t) :=
  (h.contDiff_f.comp
    (contDiff_id.prodMk (contDiff_const (c := (v, t))))).differentiable (by norm_num)

private lemma continuous_deriv_f_pos (h : IsVlasovPoissonOn Lx Lv l I f φ) (v t : ℝ) :
    Continuous (deriv (fun y ↦ f y v t)) :=
  ((contDiff_f_deriv_x h.contDiff_f).comp
    (contDiff_id.prodMk (contDiff_const (c := (v, t))))).continuous

private lemma differentiableAt_f_time (h : IsVlasovPoissonOn Lx Lv l I f φ) (x v t : ℝ) :
    DifferentiableAt ℝ (f x v) t :=
  ((h.contDiff_f.comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by norm_num)) t

private lemma continuous_phi_deriv_x (h : IsVlasovPoissonOn Lx Lv l I f φ) (t : ℝ) :
    Continuous (fun x ↦ deriv (fun y ↦ φ y t) x) :=
  ((contDiff_phi_deriv_x h.contDiff_phi).comp
    (contDiff_id.prodMk (contDiff_const (c := t)))).continuous

private lemma integral_pow_mul_deriv_f_pos_eq_zero
    (h : IsVlasovPoissonOn Lx Lv l I f φ) (k : ℕ) (t : ℝ) :
    ∫ x in 0..Lx, (∫ v in (-Lv)..Lv, v ^ k * deriv (fun y ↦ f y v t) x) = 0 := by
  have hcont2d : Continuous (fun p : ℝ × ℝ ↦ p.2 ^ k * deriv (fun y ↦ f y p.2 t) p.1) :=
    (continuous_snd.pow k).mul (((contDiff_f_deriv_x h.contDiff_f).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).continuous)
  rw [intervalIntegral_swap_of_continuous (fun x v ↦ v ^ k * deriv (fun y ↦ f y v t) x)
    hcont2d 0 Lx (-Lv) Lv]
  have hinner : ∀ v, ∫ x in 0..Lx, v ^ k * deriv (fun y ↦ f y v t) x = 0 := fun v ↦ by
    rw [intervalIntegral.integral_const_mul,
      integral_deriv_eq_zero_of_periodic (differentiable_f_pos h v t)
        ((continuous_deriv_f_pos h v t).intervalIntegrable 0 Lx) (h.periodic_f v t), mul_zero]
  simp [hinner]

/-! #### Potential Energy Integration-by-Parts Identity and Witness -/

/-- Integration-by-parts identity for the electrostatic potential energy of a classical
Vlasov–Poisson solution:
$\mathcal{E}_{\mathrm{pot}}(t)
= \frac{1}{2} \int_0^{L_x} (1 - l \rho(x, t)) \phi(x, t)\,\mathrm{d}x$. -/
theorem potentialEnergy_eq_integral_one_sub_mul_phi
    (h : IsVlasovPoissonOn Lx Lv l I f φ) {t : ℝ} (ht : t ∈ I) :
    potentialEnergy Lx φ t =
      (1 / 2) * ∫ x in 0..Lx, (1 - l * chargeDensity Lv f x t) * φ x t := by
  have hψ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ y p.2) p.1) :=
    contDiff_phi_deriv_x h.contDiff_phi
  let u : ℝ → ℝ := fun x ↦ deriv (fun y ↦ φ y t) x
  have hu_diff : Differentiable ℝ u :=
    (hψ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
  have hv_diff : Differentiable ℝ (fun x ↦ φ x t) :=
    (h.contDiff_phi.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
  have hu'_cont : Continuous (deriv u) :=
    ((contDiff_deriv_fst (n := 1) hψ (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const)).continuous
  rw [potentialEnergy_apply]; congr 1
  have hsq : (∫ x in 0..Lx, |electricField φ x t| ^ 2) = ∫ x in 0..Lx, u x * u x :=
    intervalIntegral.integral_congr fun x _ ↦ by simp [u, sq]
  rw [hsq, integral_mul_deriv_eq_neg_of_periodic
    (fun x ↦ (hu_diff x).hasDerivAt) (fun x ↦ (hv_diff x).hasDerivAt)
    hu'_cont hu_diff.continuous (periodic_deriv (h.periodic_phi t)) (h.periodic_phi t),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  linear_combination -φ x t * h.poisson_eq x ht
end SolutionHelpers

/-- At unit coupling $l = 1$ and zero-mean potential $\int_0^{L_x} \phi(x, t)\,\mathrm{d}x = 0$,
$\mathcal{E}_{\mathrm{pot}}(t) = -\frac{1}{2} \int_0^{L_x} \rho(x, t)\,\phi(x, t)\,\mathrm{d}x$. -/
theorem potentialEnergy_eq_neg_half_integral_chargeDensity_mul_phi
    {Lx Lv : ℝ} {I : Set ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (h : IsVlasovPoissonOn Lx Lv 1 I f φ) {t : ℝ} (ht : t ∈ I)
    (hmean : ∫ x in 0..Lx, φ x t = 0) :
    potentialEnergy Lx φ t = -(1 / 2) * ∫ x in 0..Lx, chargeDensity Lv f x t * φ x t := by
  rw [potentialEnergy_eq_integral_one_sub_mul_phi h ht]
  have hφ_cont : Continuous (fun x ↦ φ x t) :=
    (h.contDiff_phi.comp (contDiff_id.prodMk contDiff_const)).continuous
  have hρ_cont : Continuous (fun x ↦ chargeDensity Lv f x t) :=
    ((contDiff_chargeDensity h.contDiff_f).comp (contDiff_id.prodMk contDiff_const)).continuous
  have hsub : (fun x ↦ (1 - 1 * chargeDensity Lv f x t) * φ x t) =
      fun x ↦ φ x t - chargeDensity Lv f x t * φ x t := funext fun x ↦ by ring
  have hmul_cont : Continuous (fun x ↦ chargeDensity Lv f x t * φ x t) := hρ_cont.mul hφ_cont
  rw [hsub, intervalIntegral.integral_sub (hφ_cont.intervalIntegrable 0 Lx)
    (hmul_cont.intervalIntegrable 0 Lx), hmean, zero_sub]
  ring

/-! #### Smooth Compact-Support Velocity Bump Infrastructure -/

private noncomputable def rawVelBump (Lv v : ℝ) : ℝ := expNegInvGlue (Lv ^ 2 - v ^ 2)

private lemma contDiff_rawVelBump {n : ℕ∞} (Lv : ℝ) : ContDiff ℝ n (rawVelBump Lv) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private lemma rawVelBump_nonneg (Lv v : ℝ) : 0 ≤ rawVelBump Lv v := expNegInvGlue.nonneg _

private lemma integral_rawVelBump_pos {Lv : ℝ} (hLv : 0 < Lv) :
    0 < ∫ v in (-Lv)..Lv, rawVelBump Lv v := by
  refine intervalIntegral.integral_pos (by linarith)
    (contDiff_rawVelBump (n := 0) Lv).continuous.continuousOn (fun v _ ↦ rawVelBump_nonneg Lv v)
    ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
  simpa [rawVelBump] using expNegInvGlue.pos_of_pos (pow_pos hLv 2)

private noncomputable def normVelBump (Lv v : ℝ) : ℝ :=
  (∫ w in (-Lv)..Lv, rawVelBump Lv w)⁻¹ * rawVelBump Lv v

private lemma contDiff_normVelBump {n : ℕ∞} (Lv : ℝ) : ContDiff ℝ n (normVelBump Lv) :=
  contDiff_const.mul (contDiff_rawVelBump Lv)

private lemma normVelBump_nonneg {Lv : ℝ} (hLv : 0 < Lv) (v : ℝ) : 0 ≤ normVelBump Lv v :=
  mul_nonneg (inv_nonneg.mpr (integral_rawVelBump_pos hLv).le) (rawVelBump_nonneg Lv v)

private lemma support_normVelBump {Lv : ℝ} (hLv : 0 < Lv) :
    Function.support (normVelBump Lv) = Set.Ioo (-Lv) Lv := by
  ext v
  simp only [Function.mem_support, normVelBump, ne_eq, mul_eq_zero, inv_eq_zero,
    (integral_rawVelBump_pos hLv).ne', false_or]
  simp only [rawVelBump, expNegInvGlue.zero_iff_nonpos, not_le, sub_pos, sq_lt_sq,
    abs_of_pos hLv, abs_lt, Set.mem_Ioo]

private lemma integral_normVelBump {Lv : ℝ} (hLv : 0 < Lv) :
    ∫ v in (-Lv)..Lv, normVelBump Lv v = 1 := by
  unfold normVelBump
  rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ (integral_rawVelBump_pos hLv).ne']

private lemma integral_cos_two_pi : ∫ x in 0..(2 * Real.pi), Real.cos x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
    (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi)),
    Real.sin_two_pi, Real.sin_zero, sub_self]

private lemma integral_sin_sq_two_pi : ∫ x in 0..(2 * Real.pi), Real.sin x ^ 2 = Real.pi := by
  let A : ℝ → ℝ := fun x ↦ x / 2 - Real.sin x * Real.cos x / 2
  have hA : ∀ x ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt A (Real.sin x ^ 2) x := fun x _ ↦ by
    have hd : HasDerivAt A
        ((1 / 2) - (Real.cos x * Real.cos x + Real.sin x * (-Real.sin x)) / 2) x :=
      ((hasDerivAt_id x).div_const 2).sub
        (((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).div_const 2)
    convert hd using 1
    nlinarith [Real.sin_sq_add_cos_sq x]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hA
    ((Real.continuous_sin.pow 2).intervalIntegrable 0 (2 * Real.pi))]
  simp [A]

private lemma integral_cos_sq_two_pi : ∫ x in 0..(2 * Real.pi), Real.cos x ^ 2 = Real.pi := by
  let B : ℝ → ℝ := fun x ↦ x / 2 + Real.sin x * Real.cos x / 2
  have hB : ∀ x ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt B (Real.cos x ^ 2) x := fun x _ ↦ by
    have hd : HasDerivAt B
        ((1 / 2) + (Real.cos x * Real.cos x + Real.sin x * (-Real.sin x)) / 2) x :=
      ((hasDerivAt_id x).div_const 2).add
        (((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).div_const 2)
    convert hd using 1
    nlinarith [Real.sin_sq_add_cos_sq x]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hB
    ((Real.continuous_cos.pow 2).intervalIntegrable 0 (2 * Real.pi))]
  simp [B]

/-- Explicit smooth spatially inhomogeneous witness $(f, \phi)$ on $L_x = 2\pi$, $L_v = 4\pi$,
$l = 1$ satisfying `IsVlasovPoissonOn (2 * Real.pi) (4 * Real.pi) 1 {0} f φ`, non-negativity
$f(x, v, 0) \ge 0$, compact velocity support in $(-4\pi, 4\pi)$, and zero spatial mean
$\int_0^{2\pi} \phi(x, 0)\,\mathrm{d}x = 0$, for which
$\mathcal{E}_{\mathrm{pot}}(0) = \frac{\pi}{8} > 0$ whereas
$\frac{1}{2} \int_0^{2\pi} \rho(x, 0)\,\phi(x, 0)\,\mathrm{d}x = -\frac{\pi}{8} < 0$. -/
theorem potentialEnergy_ne_pos_rho_mul_phi_witness :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ),
      IsVlasovPoissonOn (2 * Real.pi) (4 * Real.pi) 1 {0} f φ ∧
      (∀ x v, 0 ≤ f x v 0) ∧
      (∀ x, Function.support (fun v ↦ f x v 0) ⊆ Set.Ioo (-4 * Real.pi) (4 * Real.pi)) ∧
      (∫ x in 0..(2 * Real.pi), φ x 0 = 0) ∧
      potentialEnergy (2 * Real.pi) φ 0 = Real.pi / 8 ∧
      (1 / 2) * (∫ x in 0..(2 * Real.pi),
        chargeDensity (4 * Real.pi) f x 0 * φ x 0) = -Real.pi / 8 ∧
      potentialEnergy (2 * Real.pi) φ 0 ≠
        (1 / 2) * ∫ x in 0..(2 * Real.pi), chargeDensity (4 * Real.pi) f x 0 * φ x 0 := by
  let Lv : ℝ := 4 * Real.pi
  have hLv : 0 < Lv := by positivity
  let χ : ℝ → ℝ := normVelBump Lv
  let χ' : ℝ → ℝ := deriv χ
  have hχ'_c2 : ContDiff ℝ 2 χ' := by
    have hg : ContDiff ℝ 3 (fun p : ℝ × Unit ↦ χ p.1) := (contDiff_normVelBump Lv).comp contDiff_fst
    exact (contDiff_deriv_fst (n := 2) hg (by norm_num)).comp
      (contDiff_id.prodMk (contDiff_const (c := ())))
  let f : ℝ → ℝ → ℝ → ℝ := fun x v t ↦
    (1 + (1 / 2) * Real.cos x) * χ v -
      t * (v * (-(1 / 2) * Real.sin x * χ v) +
        ((1 / 2) * Real.sin x) * ((1 + (1 / 2) * Real.cos x) * χ' v))
  let φ : ℝ → ℝ → ℝ := fun x _ ↦ -(1 / 2) * Real.cos x
  have hφ_deriv : ∀ x, deriv (fun y ↦ φ y 0) x = (1 / 2) * Real.sin x := fun x ↦ by
    convert ((Real.hasDerivAt_cos x).const_mul (-(1 / 2))).deriv using 1; ring
  have hφ_deriv2 : ∀ x, deriv (fun y ↦ deriv (fun z ↦ φ z 0) y) x = (1 / 2) * Real.cos x := by
    intro x; simp_rw [hφ_deriv]; exact ((Real.hasDerivAt_sin x).const_mul (1 / 2)).deriv
  have hρ0 : ∀ x, chargeDensity Lv f x 0 = 1 + (1 / 2) * Real.cos x := fun x ↦ by
    rw [chargeDensity_apply, show (fun v ↦ f x v 0) = fun v ↦ (1 + (1 / 2) * Real.cos x) * χ v
      from funext fun v ↦ by simp [f],
      intervalIntegral.integral_const_mul, integral_normVelBump hLv, mul_one]
  have hpot_val : potentialEnergy (2 * Real.pi) φ 0 = Real.pi / 8 := by
    rw [potentialEnergy_apply]
    have heq : (fun x ↦ |electricField φ x 0| ^ 2) = fun x ↦ (1 / 4) * Real.sin x ^ 2 :=
      funext fun x ↦ by rw [electricField_apply, hφ_deriv x, sq_abs]; ring
    simp_rw [heq, intervalIntegral.integral_const_mul, integral_sin_sq_two_pi]; ring
  have hrhs_val :
      (1 / 2) * (∫ x in 0..(2 * Real.pi), chargeDensity Lv f x 0 * φ x 0) = -Real.pi / 8 := by
    have heq : (fun x ↦ chargeDensity Lv f x 0 * φ x 0) =
        fun x ↦ -(1 / 2) * Real.cos x - (1 / 4) * Real.cos x ^ 2 :=
      funext fun x ↦ by rw [hρ0 x]; dsimp only [φ]; ring
    have hc1 : Continuous (fun x ↦ -(1 / 2) * Real.cos x) :=
      continuous_const.mul Real.continuous_cos
    have hc2 : Continuous (fun x ↦ (1 / 4) * Real.cos x ^ 2) :=
      continuous_const.mul (Real.continuous_cos.pow 2)
    simp_rw [heq]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_two_pi, integral_cos_sq_two_pi]; ring
  have hsupp0 : ∀ x, Function.support (fun v ↦ f x v 0) ⊆ Set.Ioo (-Lv) Lv := fun x v hv ↦ by
    have hv' : v ∈ Function.support χ := fun h0 ↦ hv (by simp [f, h0])
    rwa [support_normVelBump hLv] at hv'
  refine ⟨f, φ, ?_, ?_, ?_, ?_, hpot_val, hrhs_val, ?_⟩
  · rw [isVlasovPoissonOn_iff]
    refine ⟨by positivity, hLv, ?_, contDiff_const.mul (Real.contDiff_cos.comp contDiff_fst),
      fun v t x ↦ by simp only [f, Real.cos_add_two_pi, Real.sin_add_two_pi],
      fun t x ↦ by simp only [φ, Real.cos_add_two_pi], ?_, ?_, ?_⟩
    · have hχp : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ χ p.2.1) :=
        (contDiff_normVelBump Lv).comp contDiff_snd.fst
      have hχ'p : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ χ' p.2.1) := hχ'_c2.comp contDiff_snd.fst
      have hcos : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ Real.cos p.1) :=
        Real.contDiff_cos.comp contDiff_fst
      have hsin : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ Real.sin p.1) :=
        Real.contDiff_sin.comp contDiff_fst
      exact (((contDiff_const.add (contDiff_const.mul hcos)).mul hχp).sub
        (contDiff_snd.snd.mul ((contDiff_snd.fst.mul ((contDiff_const.mul hsin).mul hχp)).add
          ((contDiff_const.mul hsin).mul
            ((contDiff_const.add (contDiff_const.mul hcos)).mul hχ'p)))))
    · intro x t ht; rw [Set.mem_singleton_iff] at ht; subst ht
      exact boundary_vel_of_support_subset_Ioo (hsupp0 x)
    · intro x v _ t ht
      rw [Set.mem_singleton_iff] at ht; subst ht
      have hdf_t : deriv (f x v) 0 =
          -(v * (-(1 / 2) * Real.sin x * χ v) +
            ((1 / 2) * Real.sin x) * ((1 + (1 / 2) * Real.cos x) * χ' v)) := by
        have hd : HasDerivAt (f x v)
            (0 - 1 * (v * (-(1 / 2) * Real.sin x * χ v) +
              ((1 / 2) * Real.sin x) * ((1 + (1 / 2) * Real.cos x) * χ' v))) 0 :=
          (hasDerivAt_const 0 ((1 + (1 / 2) * Real.cos x) * χ v)).sub
            ((hasDerivAt_id 0).mul_const _)
        rw [hd.deriv]; ring
      have hdf_x : deriv (fun y ↦ f y v 0) x = -(1 / 2) * Real.sin x * χ v := by
        rw [show (fun y ↦ f y v 0) = fun y ↦ (1 + (1 / 2) * Real.cos y) * χ v from
          funext fun y ↦ by simp [f]]
        have hd : HasDerivAt (fun y ↦ (1 + (1 / 2) * Real.cos y) * χ v)
            ((0 + (1 / 2) * (-Real.sin x)) * χ v) x :=
          ((hasDerivAt_const x (1 : ℝ)).add
            ((Real.hasDerivAt_cos x).const_mul (1 / 2))).mul_const (χ v)
        rw [hd.deriv]; ring
      have hdf_v : deriv (fun w ↦ f x w 0) v = (1 + (1 / 2) * Real.cos x) * χ' v := by
        rw [show (fun w ↦ f x w 0) = fun w ↦ (1 + (1 / 2) * Real.cos x) * χ w from
          funext fun w ↦ by simp [f],
          deriv_const_mul _ (((contDiff_normVelBump (n := 1) Lv).differentiable one_ne_zero) v)]
      rw [hdf_t, hdf_x, hdf_v, hφ_deriv x]; ring
    · intro x t ht; rw [Set.mem_singleton_iff] at ht; subst ht; rw [hφ_deriv2 x, hρ0 x]; ring
  · intro x v
    have hcos_bdd : -1 ≤ Real.cos x := Real.neg_one_le_cos x
    simpa [f] using mul_nonneg (by linarith) (normVelBump_nonneg hLv v)
  · intro x; simpa [Lv] using hsupp0 x
  · simp only [φ, intervalIntegral.integral_const_mul, integral_cos_two_pi, mul_zero]
  · intro heq
    have hpi : 0 < Real.pi := Real.pi_pos
    change potentialEnergy (2 * Real.pi) φ 0 =
      (1 / 2) * ∫ x in 0..(2 * Real.pi), chargeDensity Lv f x 0 * φ x 0 at heq
    linarith

/-! #### Continuity Equation, Neutrality, and Conservation Laws -/

section ConservationGeneral
variable {Lx Lv l : ℝ} {I : Set ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

/-- Parametric time derivative of the velocity-box charge density $\rho(x, t)$. -/
theorem hasDerivAt_chargeDensity (h : IsVlasovPoissonOn Lx Lv l I f φ) (x t : ℝ) :
    HasDerivAt (chargeDensity Lv f x) (∫ v in (-Lv)..Lv, deriv (f x v) t) t := by
  rw [show chargeDensity Lv f x = fun s ↦ ∫ v in (-Lv)..Lv, f x v s from rfl]
  have hF : ContDiff ℝ 1 (Function.uncurry fun s v ↦ f x v s) :=
    (h.contDiff_f.of_le (by norm_num)).comp
      (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst))
  exact hasDerivAt_intervalIntegral_of_contDiff hF (-Lv) Lv t

/-- Parametric spatial derivative of the velocity-box flux density $j(x, t)$. -/
theorem hasDerivAt_fluxDensity (h : IsVlasovPoissonOn Lx Lv l I f φ) (x t : ℝ) :
    HasDerivAt (fun y ↦ fluxDensity Lv f y t)
      (∫ v in (-Lv)..Lv, v * deriv (fun y ↦ f y v t) x) x := by
  have hF : ContDiff ℝ 1 (Function.uncurry fun y v ↦ v * f y v t) :=
    contDiff_snd.mul ((h.contDiff_f.of_le (by norm_num)).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
  have hd := hasDerivAt_intervalIntegral_of_contDiff hF (-Lv) Lv x
  have hcongr : (∫ v in (-Lv)..Lv, deriv (fun y ↦ v * f y v t) x) =
      ∫ v in (-Lv)..Lv, v * deriv (fun y ↦ f y v t) x :=
    intervalIntegral.integral_congr fun v _ ↦ deriv_const_mul v ((differentiable_f_pos h v t) x)
  rwa [hcongr] at hd

/-- Local charge conservation $\partial_t \rho(x, t) + \partial_x j(x, t) = 0$. -/
theorem continuity_equation (h : IsVlasovPoissonOn Lx Lv l I f φ) (x : ℝ) {t : ℝ} (ht : t ∈ I) :
    deriv (chargeDensity Lv f x) t + deriv (fun y ↦ fluxDensity Lv f y t) x = 0 := by
  rw [(hasDerivAt_chargeDensity h x t).deriv, (hasDerivAt_fluxDensity h x t).deriv]
  have hdt_cont : Continuous (fun v ↦ deriv (f x v) t) :=
    ((contDiff_f_deriv_t h.contDiff_f).comp
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).continuous
  have hdx_cont : Continuous (fun v ↦ v * deriv (fun y ↦ f y v t) x) :=
    continuous_id.mul (((contDiff_f_deriv_x h.contDiff_f).comp
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).continuous)
  rw [← intervalIntegral.integral_add (hdt_cont.intervalIntegrable (-Lv) Lv)
    (hdx_cont.intervalIntegrable (-Lv) Lv)]
  have hcongr : ∫ v in (-Lv)..Lv, (deriv (f x v) t + v * deriv (fun y ↦ f y v t) x) =
      ∫ v in (-Lv)..Lv, (-deriv (fun y ↦ φ y t) x * deriv (fun w ↦ f x w t) v) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le (by linarith [h.lv_pos])] at hv
    linarith [h.vlasov_eq x hv ht]
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ ↦ ((differentiable_f_vel h x t) v).hasDerivAt)
      ((continuous_deriv_f_vel h x t).intervalIntegrable (-Lv) Lv),
    (h.boundary_vel x ht).1, (h.boundary_vel x ht).2, sub_self, mul_zero]

/-- Global plasma neutrality identity $l\,\mathcal{M}(t) = L_x$. -/
theorem mul_totalMass_eq (h : IsVlasovPoissonOn Lx Lv l I f φ) {t : ℝ} (ht : t ∈ I) :
    l * totalMass Lx Lv f t = Lx := by
  have hψ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ y p.2) p.1) :=
    contDiff_phi_deriv_x h.contDiff_phi
  let g : ℝ → ℝ := fun x ↦ deriv (fun y ↦ φ y t) x
  have hg_diff : Differentiable ℝ g :=
    (hψ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
  have hg'_cont : Continuous (deriv g) :=
    ((contDiff_deriv_fst (n := 1) hψ (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const)).continuous
  have hint_g' : ∫ x in 0..Lx, deriv g x = 0 :=
    integral_deriv_eq_zero_of_periodic hg_diff (hg'_cont.intervalIntegrable 0 Lx)
      (periodic_deriv (h.periodic_phi t))
  have hpoiss : ∀ x, l * chargeDensity Lv f x t = deriv g x + 1 := fun x ↦ by
    have hp := h.poisson_eq x ht; dsimp only [g]; linarith
  calc
    l * totalMass Lx Lv f t = ∫ x in 0..Lx, l * chargeDensity Lv f x t := by
      rw [totalMass_apply, intervalIntegral.integral_const_mul]
    _ = ∫ x in 0..Lx, (deriv g x + 1) := by simp_rw [hpoiss]
    _ = (∫ x in 0..Lx, deriv g x) + ∫ _ in 0..Lx, (1 : ℝ) :=
      intervalIntegral.integral_add (hg'_cont.intervalIntegrable 0 Lx)
        (continuous_const.intervalIntegrable 0 Lx)
    _ = Lx := by simp [hint_g']

/-- Vanishing time derivative (`HasDerivAt`) of total mass $\mathcal{M}$. -/
theorem hasDerivAt_totalMass_zero (h : IsVlasovPoissonOn Lx Lv l I f φ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (totalMass Lx Lv f) 0 t := by
  rw [totalMass_def]
  have hρ : ContDiff ℝ 1 (Function.uncurry fun s x ↦ chargeDensity Lv f x s) :=
    ((contDiff_chargeDensity h.contDiff_f).of_le (by norm_num)).comp
      (contDiff_snd.prodMk contDiff_fst)
  have hd := hasDerivAt_intervalIntegral_of_contDiff hρ 0 Lx t
  have hj_diff : Differentiable ℝ (fun y ↦ fluxDensity Lv f y t) :=
    ((contDiff_fluxDensity h.contDiff_f).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by norm_num)
  have hj'_cont : Continuous (deriv (fun y ↦ fluxDensity Lv f y t)) :=
    ((contDiff_deriv_fst (n := 1) (contDiff_fluxDensity h.contDiff_f) (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const)).continuous
  have hcongr : (fun x ↦ deriv (fun s ↦ chargeDensity Lv f x s) t) =
      fun x ↦ -deriv (fun y ↦ fluxDensity Lv f y t) x := funext fun x ↦ by
    have hc := continuity_equation h x ht
    change deriv (chargeDensity Lv f x) t = _; linarith
  have hzero : ∫ x in 0..Lx, deriv (fun s ↦ chargeDensity Lv f x s) t = 0 := by
    rw [hcongr, intervalIntegral.integral_neg,
      integral_deriv_eq_zero_of_periodic hj_diff (hj'_cont.intervalIntegrable 0 Lx)
        (periodic_fluxDensity h.periodic_f t), neg_zero]
  rwa [hzero] at hd

/-- Conservation of total mass $\frac{\mathrm{d}\mathcal{M}}{\mathrm{d}t}(t) = 0$. -/
theorem deriv_totalMass_eq_zero (h : IsVlasovPoissonOn Lx Lv l I f φ) {t : ℝ} (ht : t ∈ I) :
    deriv (totalMass Lx Lv f) t = 0 :=
  (hasDerivAt_totalMass_zero h ht).deriv

/-- Constancy of total mass $\mathcal{M}(t_1) = \mathcal{M}(t_2)$ across preconnected $I$. -/
theorem totalMass_eq_of_isPreconnected (h : IsVlasovPoissonOn Lx Lv l I f φ)
    (hI : IsPreconnected I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    totalMass Lx Lv f t₁ = totalMass Lx Lv f t₂ :=
  eq_of_isPreconnected_of_hasDerivAt_zero hI (fun _ ht ↦ hasDerivAt_totalMass_zero h ht) ht₁ ht₂

/-- Vanishing time derivative (`HasDerivAt`) of total momentum $\mathcal{P}$ when $l \ne 0$. -/
theorem hasDerivAt_totalMomentum_zero (h : IsVlasovPoissonOn Lx Lv l I f φ) (hl : l ≠ 0)
    {t : ℝ} (ht : t ∈ I) : HasDerivAt (totalMomentum Lx Lv f) 0 t := by
  rw [totalMomentum_def]
  have hj : ContDiff ℝ 1 (Function.uncurry fun s x ↦ fluxDensity Lv f x s) :=
    ((contDiff_fluxDensity h.contDiff_f).of_le (by norm_num)).comp
      (contDiff_snd.prodMk contDiff_fst)
  have hd := hasDerivAt_intervalIntegral_of_contDiff hj 0 Lx t
  have hdt_j : ∀ x, deriv (fun s ↦ fluxDensity Lv f x s) t =
      ∫ v in (-Lv)..Lv, v * deriv (f x v) t := fun x ↦ by
    have hF : ContDiff ℝ 1 (Function.uncurry fun s v ↦ v * f x v s) :=
      contDiff_snd.mul ((h.contDiff_f.of_le (by norm_num)).comp
        (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst)))
    rw [show (fun s ↦ fluxDensity Lv f x s) = fun s ↦ ∫ v in (-Lv)..Lv, v * f x v s from rfl,
      (hasDerivAt_intervalIntegral_of_contDiff hF (-Lv) Lv t).deriv]
    exact intervalIntegral.integral_congr fun v _ ↦
      deriv_const_mul v (differentiableAt_f_time h x v t)
  have hv_ibp : ∀ x, ∫ v in (-Lv)..Lv, v * deriv (fun w ↦ f x w t) v =
      -chargeDensity Lv f x t := fun x ↦ by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -Lv) (b := Lv)
      (u := fun v ↦ v) (u' := fun _ ↦ 1)
      (v := fun w ↦ f x w t) (v' := deriv (fun w ↦ f x w t))
      (fun v _ ↦ hasDerivAt_id v) (fun v _ ↦ ((differentiable_f_vel h x t) v).hasDerivAt)
      (continuous_const.intervalIntegrable (-Lv) Lv)
      ((continuous_deriv_f_vel h x t).intervalIntegrable (-Lv) Lv)
    rw [hibp, (h.boundary_vel x ht).1, (h.boundary_vel x ht).2]; simp [chargeDensity_apply]
  have hstep1 : ∀ x, ∫ v in (-Lv)..Lv, v * deriv (f x v) t =
      -(∫ v in (-Lv)..Lv, v ^ 2 * deriv (fun y ↦ f y v t) x) +
        deriv (fun y ↦ φ y t) x * chargeDensity Lv f x t := fun x ↦ by
    have hcongr : ∫ v in (-Lv)..Lv, v * deriv (f x v) t =
        ∫ v in (-Lv)..Lv, (-(v ^ 2 * deriv (fun y ↦ f y v t) x) -
          deriv (fun y ↦ φ y t) x * (v * deriv (fun w ↦ f x w t) v)) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le (by linarith [h.lv_pos])] at hv
      linear_combination v * h.vlasov_eq x hv ht
    have hc1 : Continuous (fun v ↦ -(v ^ 2 * deriv (fun y ↦ f y v t) x)) :=
      ((continuous_id.pow 2).mul (((contDiff_f_deriv_x h.contDiff_f).comp
        (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).continuous)).neg
    have hc2 : Continuous (fun v ↦ deriv (fun y ↦ φ y t) x * (v * deriv (fun w ↦ f x w t) v)) :=
      continuous_const.mul (continuous_id.mul (continuous_deriv_f_vel h x t))
    rw [hcongr, intervalIntegral.integral_sub (hc1.intervalIntegrable (-Lv) Lv)
      (hc2.intervalIntegrable (-Lv) Lv), intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, hv_ibp x]; ring
  have hterm2 : ∫ x in 0..Lx, deriv (fun y ↦ φ y t) x * chargeDensity Lv f x t = 0 := by
    have hψ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ y p.2) p.1) :=
      contDiff_phi_deriv_x h.contDiff_phi
    let g : ℝ → ℝ := fun x ↦ deriv (fun y ↦ φ y t) x
    let G : ℝ → ℝ := fun x ↦ (1 / 2) * g x ^ 2 + φ x t
    have hg_diff : Differentiable ℝ g :=
      (hψ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
    have hφ_diff : Differentiable ℝ (fun x ↦ φ x t) :=
      (h.contDiff_phi.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
    have hg'_cont : Continuous (deriv g) :=
      ((contDiff_deriv_fst (n := 1) hψ (by norm_num)).comp
        (contDiff_id.prodMk contDiff_const)).continuous
    have hG_deriv : ∀ x, HasDerivAt G (g x * deriv g x + g x) x :=
      fun x ↦ (hasDerivAt_half_sq (hg_diff x).hasDerivAt).add (hφ_diff x).hasDerivAt
    have hG_per : Function.Periodic G Lx := fun x ↦ by
      have hg_per : g (x + Lx) = g x := periodic_deriv (h.periodic_phi t) x
      have hφ_per : φ (x + Lx) t = φ x t := h.periodic_phi t x
      simp only [G, hg_per, hφ_per]
    have hpoiss_mul : (fun x ↦ deriv (fun y ↦ φ y t) x * chargeDensity Lv f x t) =
        fun x ↦ l⁻¹ * (g x * deriv g x + g x) := funext fun x ↦ by
      have hp := h.poisson_eq x ht; dsimp only [g]; field_simp [hl]
      linear_combination -deriv (fun y ↦ φ y t) x * hp
    have hintG : Continuous (fun x ↦ g x * deriv g x + g x) :=
      (hg_diff.continuous.mul hg'_cont).add hg_diff.continuous
    rw [hpoiss_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hG_deriv x)
        (hintG.intervalIntegrable 0 Lx)]
    have hGL : G Lx = G 0 := by simpa only [zero_add] using hG_per 0
    rw [hGL, sub_self, mul_zero]
  have hzero : ∫ x in 0..Lx, deriv (fun s ↦ fluxDensity Lv f x s) t = 0 := by
    simp_rw [hdt_j, hstep1]
    have hp : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2 ^ 2 * deriv (fun y ↦ f y p.2 t) p.1) :=
      (contDiff_snd.pow 2).mul ((contDiff_f_deriv_x h.contDiff_f).comp
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
    have hcA : Continuous (fun x ↦ -(∫ v in (-Lv)..Lv, v ^ 2 * deriv (fun y ↦ f y v t) x)) :=
      hp.parametric_intervalIntegral.continuous.neg
    have hcB : Continuous (fun x ↦ deriv (fun y ↦ φ y t) x * chargeDensity Lv f x t) :=
      (continuous_phi_deriv_x h t).mul
        (((contDiff_chargeDensity h.contDiff_f).comp
          (contDiff_id.prodMk (contDiff_const (c := t)))).continuous)
    rw [intervalIntegral.integral_add (hcA.intervalIntegrable 0 Lx) (hcB.intervalIntegrable 0 Lx),
      intervalIntegral.integral_neg, integral_pow_mul_deriv_f_pos_eq_zero h 2 t,
      neg_zero, hterm2, add_zero]
  rwa [hzero] at hd

/-- Conservation of total momentum $\frac{\mathrm{d}\mathcal{P}}{\mathrm{d}t}(t) = 0$ when
$l \ne 0$. -/
theorem deriv_totalMomentum_eq_zero (h : IsVlasovPoissonOn Lx Lv l I f φ) (hl : l ≠ 0)
    {t : ℝ} (ht : t ∈ I) : deriv (totalMomentum Lx Lv f) t = 0 :=
  (hasDerivAt_totalMomentum_zero h hl ht).deriv

/-- Constancy of total momentum $\mathcal{P}(t_1) = \mathcal{P}(t_2)$ across preconnected $I$
when $l \ne 0$. -/
theorem totalMomentum_eq_of_isPreconnected (h : IsVlasovPoissonOn Lx Lv l I f φ) (hl : l ≠ 0)
    (hI : IsPreconnected I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    totalMomentum Lx Lv f t₁ = totalMomentum Lx Lv f t₂ :=
  eq_of_isPreconnected_of_hasDerivAt_zero hI
    (fun _ ht ↦ hasDerivAt_totalMomentum_zero h hl ht) ht₁ ht₂

/-! #### Kinetic, Potential, and Total Energy Rates and Conservation -/

/-- Time derivative of kinetic energy:
$\frac{\mathrm{d}\mathcal{E}_{\mathrm{kin}}}{\mathrm{d}t}(t)
= \int_0^{L_x} \partial_x \phi(x, t)\, j(x, t)\,\mathrm{d}x$. -/
theorem hasDerivAt_kineticEnergy (h : IsVlasovPoissonOn Lx Lv l I f φ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (kineticEnergy Lx Lv f)
      (∫ x in 0..Lx, deriv (fun y ↦ φ y t) x * fluxDensity Lv f x t) t := by
  have hinner_smooth : ContDiff ℝ 2
      (fun p : ℝ × ℝ ↦ ∫ x in 0..Lx, f x p.1 p.2 * p.1 ^ 2) := by
    have hg : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ ↦ f q.2 q.1.1 q.1.2 * q.1.1 ^ 2) :=
      (h.contDiff_f.comp (contDiff_snd.prodMk (contDiff_fst.fst.prodMk contDiff_fst.snd))).mul
        (contDiff_fst.fst.pow 2)
    exact hg.parametric_intervalIntegral
  rw [show kineticEnergy Lx Lv f =
      fun s ↦ (1 / 2) * ∫ v in (-Lv)..Lv, ∫ x in 0..Lx, f x v s * v ^ 2 from
    funext fun s ↦ by simp [kineticEnergy_apply, sq_abs]]
  have hcomp_inner : ContDiff ℝ 1
      (Function.uncurry fun s v ↦ ∫ x in 0..Lx, f x v s * v ^ 2) :=
    (hinner_smooth.of_le (by norm_num)).comp (contDiff_snd.prodMk contDiff_fst)
  have hd_outer :=
    (hasDerivAt_intervalIntegral_of_contDiff hcomp_inner (-Lv) Lv t).const_mul (1 / 2)
  have hd_inner : ∀ v, deriv (fun s ↦ ∫ x in 0..Lx, f x v s * v ^ 2) t =
      ∫ x in 0..Lx, deriv (f x v) t * v ^ 2 := fun v ↦ by
    have hFv : ContDiff ℝ 1 (Function.uncurry fun s x ↦ f x v s * v ^ 2) :=
      ((h.contDiff_f.of_le (by norm_num)).comp
        (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst))).mul contDiff_const
    rw [(hasDerivAt_intervalIntegral_of_contDiff hFv 0 Lx t).deriv]
    exact intervalIntegral.integral_congr fun x _ ↦
      deriv_mul_const (differentiableAt_f_time h x v t) (v ^ 2)
  have hv_ibp2 : ∀ x, ∫ v in (-Lv)..Lv, (1 / 2) * v ^ 2 * deriv (fun w ↦ f x w t) v =
      -fluxDensity Lv f x t := fun x ↦ by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -Lv) (b := Lv)
      (u := fun w ↦ (1 / 2) * w ^ 2) (u' := fun w ↦ w)
      (v := fun w ↦ f x w t) (v' := deriv (fun w ↦ f x w t))
      (fun v _ ↦ by simpa only [id_eq, mul_one] using hasDerivAt_half_sq (hasDerivAt_id v))
      (fun v _ ↦ ((differentiable_f_vel h x t) v).hasDerivAt)
      (continuous_id.intervalIntegrable (-Lv) Lv)
      ((continuous_deriv_f_vel h x t).intervalIntegrable (-Lv) Lv)
    rw [hibp, (h.boundary_vel x ht).1, (h.boundary_vel x ht).2]; simp [fluxDensity_apply]
  have hx_split : ∀ x, (1 / 2) * (∫ v in (-Lv)..Lv, deriv (f x v) t * v ^ 2) =
      -(1 / 2) * (∫ v in (-Lv)..Lv, v ^ 3 * deriv (fun y ↦ f y v t) x) +
        deriv (fun y ↦ φ y t) x * fluxDensity Lv f x t := fun x ↦ by
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : ∫ v in (-Lv)..Lv, (1 / 2) * (deriv (f x v) t * v ^ 2) =
        ∫ v in (-Lv)..Lv, (-(1 / 2) * (v ^ 3 * deriv (fun y ↦ f y v t) x) -
          deriv (fun y ↦ φ y t) x * ((1 / 2) * v ^ 2 * deriv (fun w ↦ f x w t) v)) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le (by linarith [h.lv_pos])] at hv
      linear_combination (1 / 2) * v ^ 2 * h.vlasov_eq x hv ht
    have hc1 : Continuous (fun v ↦ -(1 / 2) * (v ^ 3 * deriv (fun y ↦ f y v t) x)) :=
      continuous_const.mul ((continuous_id.pow 3).mul (((contDiff_f_deriv_x h.contDiff_f).comp
        (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).continuous))
    have hc2 : Continuous
        (fun v ↦ deriv (fun y ↦ φ y t) x * ((1 / 2) * v ^ 2 * deriv (fun w ↦ f x w t) v)) :=
      continuous_const.mul ((continuous_const.mul (continuous_id.pow 2)).mul
        (continuous_deriv_f_vel h x t))
    rw [hcongr, intervalIntegral.integral_sub (hc1.intervalIntegrable (-Lv) Lv)
      (hc2.intervalIntegrable (-Lv) Lv), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hv_ibp2 x]; ring
  have hval : (1 / 2) * (∫ v in (-Lv)..Lv, deriv (fun s ↦ ∫ x in 0..Lx, f x v s * v ^ 2) t) =
      ∫ x in 0..Lx, deriv (fun y ↦ φ y t) x * fluxDensity Lv f x t := by
    simp_rw [hd_inner]
    have hcont2d : Continuous (fun p : ℝ × ℝ ↦ deriv (f p.2 p.1) t * p.1 ^ 2) :=
      (((contDiff_f_deriv_t h.contDiff_f).comp
        (contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const))).continuous).mul
        (continuous_fst.pow 2)
    rw [intervalIntegral_swap_of_continuous (fun v x ↦ deriv (f x v) t * v ^ 2)
      hcont2d (-Lv) Lv 0 Lx, ← intervalIntegral.integral_const_mul]
    simp_rw [hx_split]
    have hp : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2 ^ 3 * deriv (fun y ↦ f y p.2 t) p.1) :=
      (contDiff_snd.pow 3).mul ((contDiff_f_deriv_x h.contDiff_f).comp
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
    have hcA : Continuous
        (fun x ↦ -(1 / 2) * ∫ v in (-Lv)..Lv, v ^ 3 * deriv (fun y ↦ f y v t) x) :=
      continuous_const.mul hp.parametric_intervalIntegral.continuous
    have hcB : Continuous (fun x ↦ deriv (fun y ↦ φ y t) x * fluxDensity Lv f x t) :=
      (continuous_phi_deriv_x h t).mul
        (((contDiff_fluxDensity h.contDiff_f).comp
          (contDiff_id.prodMk (contDiff_const (c := t)))).continuous)
    rw [intervalIntegral.integral_add (hcA.intervalIntegrable 0 Lx) (hcB.intervalIntegrable 0 Lx),
      intervalIntegral.integral_const_mul, integral_pow_mul_deriv_f_pos_eq_zero h 3 t,
      mul_zero, zero_add]
  rwa [hval] at hd_outer

/-- Time derivative of potential energy on an open time domain $I$:
$\frac{\mathrm{d}\mathcal{E}_{\mathrm{pot}}}{\mathrm{d}t}(t)
= -l \int_0^{L_x} \partial_x \phi(x, t)\, j(x, t)\,\mathrm{d}x$. -/
theorem hasDerivAt_potentialEnergy (h : IsVlasovPoissonOn Lx Lv l I f φ) (hI : IsOpen I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (potentialEnergy Lx φ)
      (-l * ∫ x in 0..Lx, deriv (fun y ↦ φ y t) x * fluxDensity Lv f x t) t := by
  let ψ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φ y p.2) p.1
  have hψ : ContDiff ℝ 2 ψ := contDiff_phi_deriv_x h.contDiff_phi
  rw [show potentialEnergy Lx φ = fun s ↦ ∫ x in 0..Lx, (1 / 2) * ψ (x, s) ^ 2 from
    funext fun s ↦ by simp [potentialEnergy_apply, ψ, intervalIntegral.integral_const_mul]]
  have hF : ContDiff ℝ 1 (Function.uncurry fun s x ↦ (1 / 2) * ψ (x, s) ^ 2) :=
    contDiff_const.mul (((hψ.of_le (by norm_num)).comp (contDiff_snd.prodMk contDiff_fst)).pow 2)
  have hd := hasDerivAt_intervalIntegral_of_contDiff hF 0 Lx t
  let w : ℝ → ℝ := fun x ↦ deriv (fun s ↦ ψ (x, s)) t
  have hd_half_sq : ∀ x, deriv (fun s ↦ (1 / 2) * ψ (x, s) ^ 2) t = w x * ψ (x, t) := fun x ↦ by
    have hdiff_s : DifferentiableAt ℝ (fun s ↦ ψ (x, s)) t :=
      ((hψ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)) t
    rw [(hasDerivAt_half_sq hdiff_s.hasDerivAt).deriv]; dsimp only [w]; ring
  have hw_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ψ (p.1, s)) p.2) :=
    contDiff_deriv_snd (n := 1) hψ (by norm_num)
  have hw_diff : Differentiable ℝ w :=
    (hw_c1.comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable one_ne_zero
  have hw'_cont : Continuous (deriv w) :=
    ((contDiff_deriv_fst (n := 0) hw_c1 (by norm_num)).comp
      (contDiff_id.prodMk (contDiff_const (c := t)))).continuous
  have hφ_diff : Differentiable ℝ (fun x ↦ φ x t) :=
    (h.contDiff_phi.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
  have hψ_cont : Continuous (fun x ↦ ψ (x, t)) := continuous_phi_deriv_x h t
  have hw_per : Function.Periodic w Lx := fun x ↦ by
    have hper_s : ∀ s, ψ (x + Lx, s) = ψ (x, s) := fun s ↦ periodic_deriv (h.periodic_phi s) x
    simp only [w, hper_s]
  have hderiv_w : ∀ x, deriv w x = -l * deriv (fun y ↦ fluxDensity Lv f y t) x := fun x ↦ by
    have hcomm : deriv w x = deriv (fun s ↦ deriv (fun y ↦ ψ (y, s)) x) t :=
      deriv_comm_of_contDiff hψ x t
    have hev : (fun s ↦ deriv (fun y ↦ ψ (y, s)) x) =ᶠ[nhds t]
        fun s ↦ l * chargeDensity Lv f x s - 1 := by
      filter_upwards [hI.mem_nhds ht] with s hs
      have hp := h.poisson_eq x hs; dsimp only [ψ]; linarith
    have hd_rhs : HasDerivAt (fun s ↦ l * chargeDensity Lv f x s - 1)
        (l * (∫ v in (-Lv)..Lv, deriv (f x v) t) - 0) t :=
      ((hasDerivAt_chargeDensity h x t).const_mul l).sub (hasDerivAt_const t 1)
    have hcont_eq := continuity_equation h x ht
    rw [hcomm, hev.deriv_eq, hd_rhs.deriv, ← (hasDerivAt_chargeDensity h x t).deriv]
    linear_combination l * hcont_eq
  have hj_diff : Differentiable ℝ (fun y ↦ fluxDensity Lv f y t) :=
    ((contDiff_fluxDensity h.contDiff_f).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by norm_num)
  have hj'_cont : Continuous (deriv (fun y ↦ fluxDensity Lv f y t)) :=
    ((contDiff_deriv_fst (n := 1) (contDiff_fluxDensity h.contDiff_f) (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const)).continuous
  have hval : ∫ x in 0..Lx, deriv (fun s ↦ (1 / 2) * ψ (x, s) ^ 2) t =
      -l * ∫ x in 0..Lx, deriv (fun y ↦ φ y t) x * fluxDensity Lv f x t := by
    simp_rw [hd_half_sq]
    rw [integral_mul_deriv_eq_neg_of_periodic
      (fun x ↦ (hw_diff x).hasDerivAt) (fun x ↦ (hφ_diff x).hasDerivAt)
      hw'_cont hψ_cont hw_per (h.periodic_phi t)]
    have hdw_eq : (fun x ↦ deriv w x * φ x t) =
        fun x ↦ -l * (φ x t * deriv (fun y ↦ fluxDensity Lv f y t) x) :=
      funext fun x ↦ by rw [hderiv_w x]; ring
    simp_rw [hdw_eq, intervalIntegral.integral_const_mul]
    rw [integral_mul_deriv_eq_neg_of_periodic
      (fun x ↦ (hφ_diff x).hasDerivAt) (fun x ↦ (hj_diff x).hasDerivAt)
      hψ_cont hj'_cont (h.periodic_phi t) (periodic_fluxDensity h.periodic_f t)]
    ring
  rwa [hval] at hd

/-- Total energy rate identity on an open time domain $I$:
$\frac{\mathrm{d}\mathcal{E}}{\mathrm{d}t}(t)
= (1 - l) \int_0^{L_x} \partial_x \phi(x, t)\, j(x, t)\,\mathrm{d}x$. -/
theorem hasDerivAt_totalEnergy (h : IsVlasovPoissonOn Lx Lv l I f φ) (hI : IsOpen I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (totalEnergy Lx Lv f φ)
      ((1 - l) * ∫ x in 0..Lx, deriv (fun y ↦ φ y t) x * fluxDensity Lv f x t) t := by
  rw [totalEnergy_def]
  convert (hasDerivAt_potentialEnergy h hI ht).add (hasDerivAt_kineticEnergy h ht) using 1
  ring

/-- Vanishing time derivative (`HasDerivAt`) of `weightedTotalEnergy` for any $l \ne 0$. -/
theorem hasDerivAt_weightedTotalEnergy_zero (h : IsVlasovPoissonOn Lx Lv l I f φ) (hl : l ≠ 0)
    (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (weightedTotalEnergy Lx Lv l f φ) 0 t := by
  rw [weightedTotalEnergy_def]
  convert ((hasDerivAt_potentialEnergy h hI ht).const_mul (1 / l)).add
    (hasDerivAt_kineticEnergy h ht) using 1
  field_simp [hl]; ring

/-- Conservation of `weightedTotalEnergy` for any $l \ne 0$ on an open time domain $I$. -/
theorem deriv_weightedTotalEnergy_eq_zero (h : IsVlasovPoissonOn Lx Lv l I f φ) (hl : l ≠ 0)
    (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    deriv (weightedTotalEnergy Lx Lv l f φ) t = 0 :=
  (hasDerivAt_weightedTotalEnergy_zero h hl hI ht).deriv

/-- Constancy of `weightedTotalEnergy` for any $l \ne 0$ across open preconnected $I$. -/
theorem weightedTotalEnergy_eq_of_isPreconnected (h : IsVlasovPoissonOn Lx Lv l I f φ)
    (hl : l ≠ 0) (hI : IsOpen I) (hP : IsPreconnected I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) :
    weightedTotalEnergy Lx Lv l f φ t₁ = weightedTotalEnergy Lx Lv l f φ t₂ :=
  eq_of_isPreconnected_of_hasDerivAt_zero hP
    (fun _ ht ↦ hasDerivAt_weightedTotalEnergy_zero h hl hI ht) ht₁ ht₂
end ConservationGeneral

section ConservationUnitCoupling
variable {Lx Lv : ℝ} {I : Set ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

/-- Vanishing time derivative (`HasDerivAt`) of total energy $\mathcal{E}$ at $l = 1$. -/
theorem hasDerivAt_totalEnergy_zero (h : IsVlasovPoissonOn Lx Lv 1 I f φ) (hI : IsOpen I)
    {t : ℝ} (ht : t ∈ I) : HasDerivAt (totalEnergy Lx Lv f φ) 0 t := by
  simpa using hasDerivAt_totalEnergy h hI ht

/-- Conservation of total energy $\frac{\mathrm{d}\mathcal{E}}{\mathrm{d}t}(t) = 0$ at $l = 1$. -/
theorem deriv_totalEnergy_eq_zero (h : IsVlasovPoissonOn Lx Lv 1 I f φ) (hI : IsOpen I)
    {t : ℝ} (ht : t ∈ I) : deriv (totalEnergy Lx Lv f φ) t = 0 :=
  (hasDerivAt_totalEnergy_zero h hI ht).deriv

/-- Constancy of total energy $\mathcal{E}(t_1) = \mathcal{E}(t_2)$ at $l = 1$ across any open
preconnected time domain $I$. -/
theorem totalEnergy_eq_of_isPreconnected (h : IsVlasovPoissonOn Lx Lv 1 I f φ) (hI : IsOpen I)
    (hP : IsPreconnected I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    totalEnergy Lx Lv f φ t₁ = totalEnergy Lx Lv f φ t₂ :=
  eq_of_isPreconnected_of_hasDerivAt_zero hP
    (fun _ ht ↦ hasDerivAt_totalEnergy_zero h hI ht) ht₁ ht₂
end ConservationUnitCoupling

/-! #### Intended-Domain Global Witness and Non-Tautology Check -/

/-- Concrete global smooth positive-mass, positive-kinetic-energy Vlasov–Poisson solution on
$L_x = 2\pi$, $L_v = 4\pi$, $l = 1$, $I = \mathbb{R}$, with compact velocity support strictly
inside $(-4\pi, 4\pi)$. -/
theorem exists_nontrivial_isVlasovPoissonOn :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ),
      IsVlasovPoissonOn (2 * Real.pi) (4 * Real.pi) 1 Set.univ f φ ∧
      (∀ x v t, 0 ≤ f x v t) ∧
      (∀ x t, Function.support (fun v ↦ f x v t) ⊆ Set.Ioo (-4 * Real.pi) (4 * Real.pi)) ∧
      (∀ t, 0 < totalMass (2 * Real.pi) (4 * Real.pi) f t) ∧
      (∀ t, 0 < kineticEnergy (2 * Real.pi) (4 * Real.pi) f t) := by
  let Lx : ℝ := 2 * Real.pi
  let Lv : ℝ := 4 * Real.pi
  have hLx : 0 < Lx := by positivity
  have hLv : 0 < Lv := by positivity
  let f : ℝ → ℝ → ℝ → ℝ := fun _ v _ ↦ normVelBump Lv v
  let φ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hsupp : ∀ x t, Function.support (fun v ↦ f x v t) ⊆ Set.Ioo (-Lv) Lv := fun x t ↦ by
    simp [f, support_normVelBump hLv]
  have hvp : IsVlasovPoissonOn Lx Lv 1 Set.univ f φ := by
    rw [isVlasovPoissonOn_iff]
    refine ⟨hLx, hLv, (contDiff_normVelBump Lv).comp contDiff_snd.fst, contDiff_const,
      fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun x t _ ↦ boundary_vel_of_support_subset_Ioo (hsupp x t),
      fun x v _ t _ ↦ by dsimp only [f, φ]; simp_rw [deriv_const]; ring,
      fun x t _ ↦ by
        rw [chargeDensity_apply]; dsimp only [f, φ]
        simp_rw [deriv_const, integral_normVelBump hLv]; norm_num⟩
  refine ⟨f, φ, hvp, fun _ v _ ↦ normVelBump_nonneg hLv v, fun x t ↦ by simpa [Lv] using hsupp x t,
    fun t ↦ by linarith [mul_totalMass_eq hvp (Set.mem_univ t)], fun t ↦ ?_⟩
  rw [kineticEnergy_apply]
  have hinner :
      ∀ v, ∫ x in 0..(2 * Real.pi), f x v t * |v| ^ 2 = Lx * (normVelBump Lv v * |v| ^ 2) :=
    fun v ↦ by dsimp only [f, Lx]; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  have hv_pos : 0 < ∫ v in (-Lv)..Lv, normVelBump Lv v * |v| ^ 2 := by
    refine intervalIntegral.integral_pos (by linarith)
      ((contDiff_normVelBump (n := 0) Lv).continuous.mul (continuous_abs.pow 2)).continuousOn
      (fun v _ ↦ mul_nonneg (normVelBump_nonneg hLv v) (sq_nonneg |v|))
      ⟨Lv / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hraw_pos : 0 < rawVelBump Lv (Lv / 2) := expNegInvGlue.pos_of_pos (by nlinarith)
    have hnorm_pos : 0 < normVelBump Lv (Lv / 2) :=
      mul_pos (inv_pos.mpr (integral_rawVelBump_pos hLv)) hraw_pos
    have habs_pos : 0 < |Lv / 2| ^ 2 := by rw [sq_abs]; positivity
    exact mul_pos hnorm_pos habs_pos
  positivity

/-- Negative benchmark check: $(0, 0)$ does not satisfy `IsVlasovPoissonOn` because of the unit
background ion density in the Poisson equation. -/
theorem not_isVlasovPoissonOn_zero :
    ¬ IsVlasovPoissonOn (2 * Real.pi) (4 * Real.pi) 1 Set.univ
      (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) := by
  intro h
  have hp := h.poisson_eq 0 (Set.mem_univ 0)
  simp [chargeDensity_apply] at hp
end Papers.arxiv_2311_09379
