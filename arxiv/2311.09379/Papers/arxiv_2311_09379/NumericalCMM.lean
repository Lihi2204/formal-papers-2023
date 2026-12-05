module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Krah, Xi-Yuan Yin, Julius Bergmann,
   Jean-Christophe Nave, Kai Schneider, "A Characteristic Mapping Method for Vlasov-Poisson with
   Extreme Resolution Properties", arXiv:2311.09379, https://arxiv.org/abs/2311.09379v2, DOI:
   https://doi.org/10.4208/cicp.OA-2024-0012. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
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

public import PaperLib.NumericalAnalysis.Interpolation.CubicHermite
public import PaperLib.NumericalAnalysis.Interpolation.BicubicHermite
public import Papers.arxiv_2311_09379.CharacteristicMap
public import Papers.arxiv_2311_09379.Periodization
public import Papers.arxiv_2311_09379.VlasovPoisson

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Numerical Implementation and Third-Order Error Analysis of CMM for Vlasov--Poisson

Formalization of Section 3.3 (`Numerical Implementation`, lines 320–384) and Section 3.4
(`Error Analysis`, lines 385–417) of Philipp Krah, Xi-Yuan Yin,
Julius Bergmann, Jean-Christophe Nave, and Kai Schneider, *A Characteristic Mapping Method for
Vlasov--Poisson with Extreme Resolution Properties*, `arXiv:2311.09379v2`.

## Main declarations

- **Uniform grids and bicubic Hermite map/PDF evaluation (`tabl:grids`, eq. (21))**:
  `gridStep`, `velGridStep`, `hermiteMapInterp`, `hermiteMapInterp_gridNode`,
  `bounds_comp_hermiteMapInterp`, `abs_fst_sub_hermiteMapInterp_le`,
  `abs_snd_sub_hermiteMapInterp_le`.
- **Separable streamfunction Hermite interpolation and discrete divergence-free velocity
  (eqs. (22)–(24))**: `periodizedStreamFunc`, `phaseSkewGrad_periodizedStreamFunc`,
  `deriv_fst_deriv_snd_periodizedStreamFunc_eq_zero`, `discreteStreamInterp`,
  `discreteStreamInterp_eq_sub_cubicHermiteInterp`, `discreteStreamVelocity`,
  `discreteStreamVelocity_eq`, `phaseDiv_discreteStreamVelocity_eq_zero`,
  `discreteStreamVelocity_gridNode`, `abs_fst_sub_discreteStreamVelocity_le`,
  `abs_snd_sub_discreteStreamVelocity_le`.
- **RK3 characteristic curve integrator and remapping trigger (eq. (25))**:
  `rk3Step`, `rk3Step_eq_of_vel_zero`, `rk3Step_constVel`, `remappedStep`,
  `composeSubmaps_remappedStep`, `meetsRemappingCriterion_remappedStep`.
- **Vlasov--Poisson velocity error coupling and third-order convergence bounds
  (`subsec:ErrorAnalysis`, eqs. (26)–(34))**: `poissonCoupledVelocity`,
  `abs_poissonCoupledVelocity_sub_le`, `cmmMapError`, `cmmDistError`, `cmmMassError`,
  `cmmMomentumError`, `cmmEnergyError`, `cmmDistError_le_of_lipschitz`, `cmmDistError_third_order`,
  `cmmMassError_le_of_distError`, `cmmMassError_le_of_jacobianDetError`, `cmmMassError_le_min`,
  `cmmMomentumError_le_of_distError`, `cmmEnergyError_le_of_distError`.

## Source correspondence

- `\label{tabl:grids}` and Section 3.3 Spatial Discretization (lines 328–366): `gridStep`,
  `velGridStep`, `hermiteMapInterp`, `periodizedStreamFunc`, `discreteStreamInterp`,
  `discreteStreamVelocity`, `discreteStreamVelocity_eq`,
  `phaseDiv_discreteStreamVelocity_eq_zero`.
- Section 3.3 Temporal Discretization and `\label{eq:remapping}` (lines 367–384): `rk3Step`,
  `rk3Step_constVel`, `remappedStep`, `composeSubmaps_remappedStep`,
  `meetsRemappingCriterion_remappedStep`.
- `\label{subsec:ErrorAnalysis}` and `\label{eq:map_error}`–`\label{eq:EconsError}`
  (lines 385–417): `poissonCoupledVelocity`, `abs_poissonCoupledVelocity_sub_le`, `cmmMapError`,
  `cmmDistError`, `cmmMassError`, `cmmMomentumError`, `cmmEnergyError`,
  `cmmDistError_third_order`, `cmmMassError_le_min`, `cmmMomentumError_le_of_distError`,
  `cmmEnergyError_le_of_distError`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory NumericalAnalysis
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2311_09379

/-! ### Section 1: Uniform Phase-Space Grids and Bicubic Hermite Map Evaluation -/

section SpatialGridDiscretization

/-- Uniform spatial mesh spacing $\Delta x = L_x / N$ on $[0, L_x]$. -/
def gridStep (Lx : ℝ) (N : ℕ) : ℝ := Lx / (N : ℝ)

lemma gridStep_def (Lx : ℝ) (N : ℕ) : gridStep Lx N = Lx / (N : ℝ) := rfl

@[simp, grind =] lemma gridStep_apply (Lx : ℝ) (N : ℕ) : gridStep Lx N = Lx / (N : ℝ) := rfl

lemma gridStep_pos {Lx : ℝ} {N : ℕ} (hLx : 0 < Lx) (hN : 0 < N) : 0 < gridStep Lx N :=
  div_pos hLx (Nat.cast_pos.mpr hN)

/-- Uniform velocity mesh spacing $\Delta v = 2 L_v / N$ on $[-L_v, L_v]$. -/
def velGridStep (Lv : ℝ) (N : ℕ) : ℝ := (2 * Lv) / (N : ℝ)

lemma velGridStep_def (Lv : ℝ) (N : ℕ) : velGridStep Lv N = (2 * Lv) / (N : ℝ) := rfl

@[simp, grind =] lemma velGridStep_apply (Lv : ℝ) (N : ℕ) :
    velGridStep Lv N = (2 * Lv) / (N : ℝ) := rfl

lemma velGridStep_pos {Lv : ℝ} {N : ℕ} (hLv : 0 < Lv) (hN : 0 < N) : 0 < velGridStep Lv N :=
  div_pos (by linarith) (Nat.cast_pos.mpr hN)

/-- Componentwise two-dimensional bicubic Hermite interpolation $\mathcal{H}_{G_f}[\mathbf{X}]$
of a backward characteristic map $\mathbf{X} = (X, V)$ on a uniform mesh with spacings
$(\Delta x, \Delta v)$. -/
def hermiteMapInterp (dx dv : ℝ) (X : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (sampleBicubicHermiteInterp dx dv (fun p ↦ (X p).1) z,
    sampleBicubicHermiteInterp dx dv (fun p ↦ (X p).2) z)

lemma hermiteMapInterp_def (dx dv : ℝ) (X : ℝ × ℝ → ℝ × ℝ) :
    hermiteMapInterp dx dv X = fun z ↦
      (sampleBicubicHermiteInterp dx dv (fun p ↦ (X p).1) z,
        sampleBicubicHermiteInterp dx dv (fun p ↦ (X p).2) z) := rfl

@[simp, grind =] lemma hermiteMapInterp_apply (dx dv : ℝ) (X : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    hermiteMapInterp dx dv X z =
      (sampleBicubicHermiteInterp dx dv (fun p ↦ (X p).1) z,
        sampleBicubicHermiteInterp dx dv (fun p ↦ (X p).2) z) := rfl

/-- Exact nodal agreement of $\mathcal{H}_{G_f}[\mathbf{X}]$ at every grid point
$(i \Delta x, j \Delta v)$. -/
theorem hermiteMapInterp_gridNode {dx dv : ℝ} (hdx : 0 < dx) (hdv : 0 < dv)
    (X : ℝ × ℝ → ℝ × ℝ) (i j : ℤ) :
    hermiteMapInterp dx dv X ((i : ℝ) * dx, (j : ℝ) * dv) = X ((i : ℝ) * dx, (j : ℝ) * dv) := by
  rw [hermiteMapInterp_apply, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [sampleBicubicHermiteInterp_apply, ← uniformGridNode_apply dx i,
      ← uniformGridNode_apply dv j, bicubicHermiteInterp_gridNode hdx.ne' hdv.ne',
      sampleGrid2D_apply, uniformGridNode_apply, uniformGridNode_apply]
  · rw [sampleBicubicHermiteInterp_apply, ← uniformGridNode_apply dx i,
      ← uniformGridNode_apply dv j, bicubicHermiteInterp_gridNode hdx.ne' hdv.ne',
      sampleGrid2D_apply, uniformGridNode_apply, uniformGridNode_apply]

/-- Physical bounds preservation for the Hermite-interpolated advected PDF
$f_{\mathrm{num}}(z) = f_0(\mathcal{H}_{G_f}[\mathbf{X}](z))$. -/
theorem bounds_comp_hermiteMapInterp {f₀ : ℝ × ℝ → ℝ} {a b : ℝ}
    (hf₀ : ∀ z, a ≤ f₀ z ∧ f₀ z ≤ b) (dx dv : ℝ) (X : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    a ≤ f₀ (hermiteMapInterp dx dv X z) ∧ f₀ (hermiteMapInterp dx dv X z) ≤ b :=
  bounds_comp_map hf₀ (hermiteMapInterp dx dv X) z

/-- Fourth-order $O(\Delta x^4 + \Delta v^4)$ approximation bound for the first component of
$\mathcal{H}_{G_f}[\mathbf{X}]$. -/
theorem abs_fst_sub_hermiteMapInterp_le {dx dv M₄ : ℝ} (hdx : 0 < dx) (hdv : 0 < dv)
    {X : ℝ × ℝ → ℝ × ℝ} (hX₁ : ContDiff ℝ 4 (fun p ↦ (X p).1))
    (hM : ∀ p, ‖iteratedFDeriv ℝ 4 (fun q ↦ (X q).1) p‖ ≤ M₄) (z : ℝ × ℝ) :
    |(X z).1 - (hermiteMapInterp dx dv X z).1| ≤ (M₄ / 128) * (dx ^ 4 + dv ^ 4) :=
  abs_sub_sampleBicubicHermiteInterp_le hdx hdv hX₁ hM z.1 z.2

/-- Fourth-order $O(\Delta x^4 + \Delta v^4)$ approximation bound for the second component of
$\mathcal{H}_{G_f}[\mathbf{X}]$. -/
theorem abs_snd_sub_hermiteMapInterp_le {dx dv M₄ : ℝ} (hdx : 0 < dx) (hdv : 0 < dv)
    {X : ℝ × ℝ → ℝ × ℝ} (hX₂ : ContDiff ℝ 4 (fun p ↦ (X p).2))
    (hM : ∀ p, ‖iteratedFDeriv ℝ 4 (fun q ↦ (X q).2) p‖ ≤ M₄) (z : ℝ × ℝ) :
    |(X z).2 - (hermiteMapInterp dx dv X z).2| ≤ (M₄ / 128) * (dx ^ 4 + dv ^ 4) :=
  abs_sub_sampleBicubicHermiteInterp_le hdx hdv hX₂ hM z.1 z.2

end SpatialGridDiscretization

/-! ### Section 2: Separable Streamfunction Hermite Interpolation and Skew-Gradient Velocity -/

section StreamfunctionVelocityReconstruction

/-- Periodized Vlasov stream function $\psi(x, v, t) = \int_0^v g(w)\,\mathrm{d}w - \phi(x, t)$
for the periodized velocity profile $g(v) = \mathrm{periodizedVelocity}(L_v, a, v)$. -/
def periodizedStreamFunc (Lv a : ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  (∫ w in (0 : ℝ)..z.2, periodizedVelocity Lv a w) - φ z.1 t

lemma periodizedStreamFunc_def (Lv a : ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) :
    periodizedStreamFunc Lv a φ t = fun z ↦
      (∫ w in (0 : ℝ)..z.2, periodizedVelocity Lv a w) - φ z.1 t := rfl

@[simp, grind =] lemma periodizedStreamFunc_apply (Lv a : ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ)
    (z : ℝ × ℝ) :
    periodizedStreamFunc Lv a φ t z =
      (∫ w in (0 : ℝ)..z.2, periodizedVelocity Lv a w) - φ z.1 t := rfl

/-- The skew-gradient $\nabla^\perp \psi = (\partial_v \psi, -\partial_x \psi)$ of the periodized
stream function recovers the periodized Vlasov phase-space velocity
$(g(v), \partial_x \phi(x, t))$. -/
theorem phaseSkewGrad_periodizedStreamFunc {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv)
    {φ : ℝ → ℝ → ℝ} {t : ℝ} {z : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ (fun x ↦ φ x t) z.1) :
    phaseSkewGrad (periodizedStreamFunc Lv a φ t) z =
      (periodizedVelocity Lv a z.2, deriv (fun x ↦ φ x t) z.1) := by
  have hcont : Continuous (periodizedVelocity Lv a) :=
    (contDiff_periodizedVelocity ha haLv).continuous
  have hv_deriv : HasDerivAt (fun v ↦ (∫ w in (0 : ℝ)..v, periodizedVelocity Lv a w) - φ z.1 t)
      (periodizedVelocity Lv a z.2) z.2 :=
    (intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 z.2)
      (hcont.stronglyMeasurableAtFilter volume (nhds z.2))
      hcont.continuousAt).sub_const (φ z.1 t)
  have hx_deriv : HasDerivAt (fun x ↦ (∫ w in (0 : ℝ)..z.2, periodizedVelocity Lv a w) - φ x t)
      (-deriv (fun x ↦ φ x t) z.1) z.1 :=
    ((hasDerivAt_const z.1 (∫ w in (0 : ℝ)..z.2, periodizedVelocity Lv a w)).sub
      hφ.hasDerivAt).congr_deriv (zero_sub _)
  ext
  · rw [phaseSkewGrad_fst]
    exact hv_deriv.deriv
  · rw [phaseSkewGrad_snd]
    exact (congrArg Neg.neg hx_deriv.deriv).trans (neg_neg _)

/-- Vanishing of the mixed partial derivative $\partial_x (\partial_v \psi) = 0$ for the
separable stream function $\psi(x, v, t) = G_{\mathrm{vel}}(v) - \phi(x, t)$. -/
theorem deriv_fst_deriv_snd_periodizedStreamFunc_eq_zero {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv)
    (φ : ℝ → ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) :
    deriv (fun x ↦ deriv (fun v ↦ periodizedStreamFunc Lv a φ t (x, v)) z.2) z.1 = 0 := by
  have hcont : Continuous (periodizedVelocity Lv a) :=
    (contDiff_periodizedVelocity ha haLv).continuous
  have hinner : ∀ x : ℝ,
      deriv (fun v ↦ periodizedStreamFunc Lv a φ t (x, v)) z.2 = periodizedVelocity Lv a z.2 := by
    intro x
    have hd : HasDerivAt (fun v ↦ (∫ w in (0 : ℝ)..v, periodizedVelocity Lv a w) - φ x t)
        (periodizedVelocity Lv a z.2) z.2 :=
      (intervalIntegral.integral_hasDerivAt_right
        (hcont.intervalIntegrable 0 z.2)
        (hcont.stronglyMeasurableAtFilter volume (nhds z.2))
        hcont.continuousAt).sub_const (φ x t)
    exact hd.deriv
  have hfun : (fun x : ℝ ↦ deriv (fun v ↦ periodizedStreamFunc Lv a φ t (x, v)) z.2) =
      fun _ ↦ periodizedVelocity Lv a z.2 := funext hinner
  rw [hfun, deriv_const]

/-- Sampled bicubic Hermite representation $\mathcal{H}_{G_\psi}[\psi]$ of a separable stream
function $\psi(x, v) = G_{\mathrm{vel}}(v) - \phi_1(x)$ on the velocity grid $G_\psi$ with zero
mixed cross-derivative data. -/
def discreteStreamInterp (dx dv : ℝ) (Gvel φ1 : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  bicubicHermiteInterp dx dv
    (fun i j ↦ -φ1 ((i : ℝ) * dx) + Gvel ((j : ℝ) * dv))
    (fun i _ ↦ -deriv φ1 ((i : ℝ) * dx))
    (fun _ j ↦ deriv Gvel ((j : ℝ) * dv))
    (fun _ _ ↦ 0) z

lemma discreteStreamInterp_def (dx dv : ℝ) (Gvel φ1 : ℝ → ℝ) :
    discreteStreamInterp dx dv Gvel φ1 = fun z ↦
      bicubicHermiteInterp dx dv
        (fun i j ↦ -φ1 ((i : ℝ) * dx) + Gvel ((j : ℝ) * dv))
        (fun i _ ↦ -deriv φ1 ((i : ℝ) * dx))
        (fun _ j ↦ deriv Gvel ((j : ℝ) * dv))
        (fun _ _ ↦ 0) z := rfl

@[simp, grind =] lemma discreteStreamInterp_apply (dx dv : ℝ) (Gvel φ1 : ℝ → ℝ) (z : ℝ × ℝ) :
    discreteStreamInterp dx dv Gvel φ1 z =
      bicubicHermiteInterp dx dv
        (fun i j ↦ -φ1 ((i : ℝ) * dx) + Gvel ((j : ℝ) * dv))
        (fun i _ ↦ -deriv φ1 ((i : ℝ) * dx))
        (fun _ j ↦ deriv Gvel ((j : ℝ) * dv))
        (fun _ _ ↦ 0) z := rfl

/-- Exact additive decomposition of $\mathcal{H}_{G_\psi}[\psi]$ into 1D cubic Hermite
interpolants along $v$ and $x$ (Section 3.3, lines 361–362). -/
theorem discreteStreamInterp_eq_sub_cubicHermiteInterp (dx dv : ℝ) (Gvel φ1 : ℝ → ℝ) (z : ℝ × ℝ) :
    discreteStreamInterp dx dv Gvel φ1 z =
      cubicHermiteInterp dv (fun j ↦ Gvel ((j : ℝ) * dv)) (fun j ↦ deriv Gvel ((j : ℝ) * dv)) z.2 -
      cubicHermiteInterp dx (fun i ↦ φ1 ((i : ℝ) * dx)) (fun i ↦ deriv φ1 ((i : ℝ) * dx)) z.1 := by
  rw [discreteStreamInterp_apply,
    bicubicHermiteInterp_separable dx dv
      (A := fun i ↦ -φ1 ((i : ℝ) * dx)) (DA := fun i ↦ -deriv φ1 ((i : ℝ) * dx))
      (B := fun j ↦ Gvel ((j : ℝ) * dv)) (DB := fun j ↦ deriv Gvel ((j : ℝ) * dv))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) z.1 z.2]
  have hneg : cubicHermiteInterp dx (fun i ↦ -φ1 ((i : ℝ) * dx))
      (fun i ↦ -deriv φ1 ((i : ℝ) * dx)) z.1 =
      -cubicHermiteInterp dx (fun i ↦ φ1 ((i : ℝ) * dx))
        (fun i ↦ deriv φ1 ((i : ℝ) * dx)) z.1 := by
    have hsmul := cubicHermiteInterp_smul dx (-1 : ℝ)
      (fun i ↦ φ1 ((i : ℝ) * dx)) (fun i ↦ deriv φ1 ((i : ℝ) * dx)) z.1
    simpa [Pi.smul_apply, smul_eq_mul] using hsmul
  rw [hneg]
  ring

/-- Discrete Vlasov phase-space velocity $\mathbf{u}_{\mathrm{num}} = \nabla^\perp
\mathcal{H}_{G_\psi}[\psi]$ computed from the Hermite stream function (eq. (24)). -/
def discreteStreamVelocity (dx dv : ℝ) (Gvel φ1 : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  phaseSkewGrad (discreteStreamInterp dx dv Gvel φ1) z

lemma discreteStreamVelocity_def (dx dv : ℝ) (Gvel φ1 : ℝ → ℝ) :
    discreteStreamVelocity dx dv Gvel φ1 =
      phaseSkewGrad (discreteStreamInterp dx dv Gvel φ1) := rfl

@[simp, grind =] lemma discreteStreamVelocity_apply (dx dv : ℝ) (Gvel φ1 : ℝ → ℝ) (z : ℝ × ℝ) :
    discreteStreamVelocity dx dv Gvel φ1 z =
      phaseSkewGrad (discreteStreamInterp dx dv Gvel φ1) z := rfl

/-- Decoupled 1D-derivative representation of the discrete skew-gradient velocity
$\mathbf{u}_{\mathrm{num}}(x, v) = \bigl((H_{\Delta v}[G_{\mathrm{vel}}, g])'(v),\,
(H_{\Delta x}[\phi_1, \partial_x \phi_1])'(x)\bigr)$. -/
theorem discreteStreamVelocity_eq (dx dv : ℝ) (Gvel φ1 : ℝ → ℝ) (z : ℝ × ℝ) :
    discreteStreamVelocity dx dv Gvel φ1 z =
      (deriv (cubicHermiteInterp dv (fun j ↦ Gvel ((j : ℝ) * dv))
          (fun j ↦ deriv Gvel ((j : ℝ) * dv))) z.2,
        deriv (cubicHermiteInterp dx (fun i ↦ φ1 ((i : ℝ) * dx))
          (fun i ↦ deriv φ1 ((i : ℝ) * dx))) z.1) := by
  have hsg := bicubicHermiteInterp_separable_skewGrad dx dv
    (A := fun i ↦ -φ1 ((i : ℝ) * dx)) (DA := fun i ↦ -deriv φ1 ((i : ℝ) * dx))
    (B := fun j ↦ Gvel ((j : ℝ) * dv)) (DB := fun j ↦ deriv Gvel ((j : ℝ) * dv))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) z.1 z.2
  have hneg_fn : cubicHermiteInterp dx (fun i ↦ -φ1 ((i : ℝ) * dx))
      (fun i ↦ -deriv φ1 ((i : ℝ) * dx)) =
      fun x ↦ -cubicHermiteInterp dx (fun i ↦ φ1 ((i : ℝ) * dx))
        (fun i ↦ deriv φ1 ((i : ℝ) * dx)) x := by
    ext x
    have hsmul := cubicHermiteInterp_smul dx (-1 : ℝ)
      (fun i ↦ φ1 ((i : ℝ) * dx)) (fun i ↦ deriv φ1 ((i : ℝ) * dx)) x
    simpa [Pi.smul_apply, smul_eq_mul] using hsmul
  have hfst : deriv (fun v ↦ discreteStreamInterp dx dv Gvel φ1 (z.1, v)) z.2 =
      deriv (cubicHermiteInterp dv (fun j ↦ Gvel ((j : ℝ) * dv))
        (fun j ↦ deriv Gvel ((j : ℝ) * dv))) z.2 := by
    simpa only [discreteStreamInterp_apply] using congrArg Prod.fst hsg
  have hsnd : -deriv (fun x ↦ discreteStreamInterp dx dv Gvel φ1 (x, z.2)) z.1 =
      deriv (cubicHermiteInterp dx (fun i ↦ φ1 ((i : ℝ) * dx))
        (fun i ↦ deriv φ1 ((i : ℝ) * dx))) z.1 := by
    have h2 : -deriv (fun x ↦ discreteStreamInterp dx dv Gvel φ1 (x, z.2)) z.1 =
        -deriv (cubicHermiteInterp dx (fun i ↦ -φ1 ((i : ℝ) * dx))
          (fun i ↦ -deriv φ1 ((i : ℝ) * dx))) z.1 := by
      simpa only [discreteStreamInterp_apply] using congrArg Prod.snd hsg
    rw [h2, hneg_fn, deriv.fun_neg, neg_neg]
  rw [discreteStreamVelocity_apply, phaseSkewGrad_def]
  ext
  · exact hfst
  · exact hsnd

/-- Exact discrete incompressibility: the reconstructed Hermite velocity field
$\mathbf{u}_{\mathrm{num}}$ is globally divergence-free everywhere on $\mathbb{R}^2$. -/
theorem phaseDiv_discreteStreamVelocity_eq_zero (dx dv : ℝ) (Gvel φ1 : ℝ → ℝ) (z : ℝ × ℝ) :
    phaseDiv (discreteStreamVelocity dx dv Gvel φ1) z = 0 := by
  have hfn1 : (fun x : ℝ ↦ (discreteStreamVelocity dx dv Gvel φ1 (x, z.2)).1) =
      fun _ ↦ deriv (cubicHermiteInterp dv (fun j ↦ Gvel ((j : ℝ) * dv))
        (fun j ↦ deriv Gvel ((j : ℝ) * dv))) z.2 := by
    ext x
    rw [discreteStreamVelocity_eq]
  have hfn2 : (fun v : ℝ ↦ (discreteStreamVelocity dx dv Gvel φ1 (z.1, v)).2) =
      fun _ ↦ deriv (cubicHermiteInterp dx (fun i ↦ φ1 ((i : ℝ) * dx))
        (fun i ↦ deriv φ1 ((i : ℝ) * dx))) z.1 := by
    ext v
    rw [discreteStreamVelocity_eq]
  rw [phaseDiv_def, hfn1, hfn2, deriv_const, deriv_const, add_zero]

/-- Exact nodal velocity reproduction at every grid node $(i \Delta x, j \Delta v)$. -/
theorem discreteStreamVelocity_gridNode {dx dv : ℝ} (hdx : 0 < dx) (hdv : 0 < dv)
    (Gvel φ1 : ℝ → ℝ) (i j : ℤ) :
    discreteStreamVelocity dx dv Gvel φ1 ((i : ℝ) * dx, (j : ℝ) * dv) =
      (deriv Gvel ((j : ℝ) * dv), deriv φ1 ((i : ℝ) * dx)) := by
  rw [discreteStreamVelocity_eq]
  ext
  · exact deriv_cubicHermiteInterp_uniformGridNode hdv _ _ j
  · exact deriv_cubicHermiteInterp_uniformGridNode hdx _ _ i

/-- Third-order $O(\Delta v^3)$ accuracy for the first velocity component reconstructed from
the Hermite stream function when $G_{\mathrm{vel}} \in C^4(\mathbb{R})$. -/
theorem abs_fst_sub_discreteStreamVelocity_le {dx dv M₄ : ℝ} (hdv : 0 < dv)
    {Gvel φ1 : ℝ → ℝ} (hG : ContDiff ℝ 4 Gvel)
    (hM : ∀ v, |iteratedDeriv 4 Gvel v| ≤ M₄) (z : ℝ × ℝ) :
    |deriv Gvel z.2 - (discreteStreamVelocity dx dv Gvel φ1 z).1| ≤ (M₄ / 24) * dv ^ 3 := by
  rw [discreteStreamVelocity_eq]
  exact abs_deriv_sub_deriv_cubicHermiteInterp_le hdv hG hM z.2

/-- Third-order $O(\Delta x^3)$ accuracy for the second velocity component reconstructed from
the Hermite stream function when $\phi(\cdot, t) \in C^4(\mathbb{R})$. -/
theorem abs_snd_sub_discreteStreamVelocity_le {dx dv M₄ : ℝ} (hdx : 0 < dx)
    {Gvel φ1 : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ1)
    (hM : ∀ x, |iteratedDeriv 4 φ1 x| ≤ M₄) (z : ℝ × ℝ) :
    |deriv φ1 z.1 - (discreteStreamVelocity dx dv Gvel φ1 z).2| ≤ (M₄ / 24) * dx ^ 3 := by
  rw [discreteStreamVelocity_eq]
  exact abs_deriv_sub_deriv_cubicHermiteInterp_le hdx hφ hM z.1

end StreamfunctionVelocityReconstruction

/-! ### Section 3: Third-Order Runge--Kutta Step and Compositional Remapping -/

section TemporalDiscretizationAndRemapping

/-- Classical three-stage third-order Shu--Osher Runge--Kutta (RK3) step for the characteristic
ODE $\dot{\gamma}(t) = \mathbf{u}(t, \gamma(t))$ from time $t$ by step $\Delta t$. -/
def rk3Step (u : ℝ → ℝ × ℝ → ℝ × ℝ) (t dt : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let k₁ := u t z
  let z₁ := (z.1 + dt * k₁.1, z.2 + dt * k₁.2)
  let k₂ := u (t + dt) z₁
  let z₂ := ((3 / 4 : ℝ) * z.1 + (1 / 4 : ℝ) * (z₁.1 + dt * k₂.1),
    (3 / 4 : ℝ) * z.2 + (1 / 4 : ℝ) * (z₁.2 + dt * k₂.2))
  let k₃ := u (t + dt / 2) z₂
  ((1 / 3 : ℝ) * z.1 + (2 / 3 : ℝ) * (z₂.1 + dt * k₃.1),
    (1 / 3 : ℝ) * z.2 + (2 / 3 : ℝ) * (z₂.2 + dt * k₃.2))

lemma rk3Step_def (u : ℝ → ℝ × ℝ → ℝ × ℝ) (t dt : ℝ) :
    rk3Step u t dt = fun z ↦
      let k₁ := u t z
      let z₁ := (z.1 + dt * k₁.1, z.2 + dt * k₁.2)
      let k₂ := u (t + dt) z₁
      let z₂ := ((3 / 4 : ℝ) * z.1 + (1 / 4 : ℝ) * (z₁.1 + dt * k₂.1),
        (3 / 4 : ℝ) * z.2 + (1 / 4 : ℝ) * (z₁.2 + dt * k₂.2))
      let k₃ := u (t + dt / 2) z₂
      ((1 / 3 : ℝ) * z.1 + (2 / 3 : ℝ) * (z₂.1 + dt * k₃.1),
        (1 / 3 : ℝ) * z.2 + (2 / 3 : ℝ) * (z₂.2 + dt * k₃.2)) := rfl

@[simp, grind =] lemma rk3Step_apply (u : ℝ → ℝ × ℝ → ℝ × ℝ) (t dt : ℝ) (z : ℝ × ℝ) :
    rk3Step u t dt z =
      let k₁ := u t z
      let z₁ := (z.1 + dt * k₁.1, z.2 + dt * k₁.2)
      let k₂ := u (t + dt) z₁
      let z₂ := ((3 / 4 : ℝ) * z.1 + (1 / 4 : ℝ) * (z₁.1 + dt * k₂.1),
        (3 / 4 : ℝ) * z.2 + (1 / 4 : ℝ) * (z₁.2 + dt * k₂.2))
      let k₃ := u (t + dt / 2) z₂
      ((1 / 3 : ℝ) * z.1 + (2 / 3 : ℝ) * (z₂.1 + dt * k₃.1),
        (1 / 3 : ℝ) * z.2 + (2 / 3 : ℝ) * (z₂.2 + dt * k₃.2)) := rfl

/-- RK3 preserves steady equilibria where $\mathbf{u} \equiv 0$. -/
theorem rk3Step_eq_of_vel_zero {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ∀ s w, u s w = (0, 0)) (t dt : ℝ) (z : ℝ × ℝ) :
    rk3Step u t dt z = z := by
  ext <;> simp [rk3Step, hu] <;> ring

/-- RK3 integrates constant-velocity flows $\mathbf{u}(s, w) \equiv \mathbf{c}$ identically
to $z + \Delta t\,\mathbf{c}$. -/
theorem rk3Step_constVel (c : ℝ × ℝ) (t dt : ℝ) (z : ℝ × ℝ) :
    rk3Step (fun _ _ ↦ c) t dt z = (z.1 + dt * c.1, z.2 + dt * c.2) := by
  ext <;> simp [rk3Step] <;> ring

/-- Compositional sub-map remapping step (eq. (25), lines 376–382): if the active sub-map
`cur` violates `MeetsRemappingCriterion Ω δ cur`, store `cur` in the sub-map list and
reinitialize the active map with the identity `id`. -/
def remappedStep (Ω : Set (ℝ × ℝ)) (δ : ℝ) (submaps : List (ℝ × ℝ → ℝ × ℝ))
    (cur : ℝ × ℝ → ℝ × ℝ) : List (ℝ × ℝ → ℝ × ℝ) × (ℝ × ℝ → ℝ × ℝ) := by
  classical
  exact if MeetsRemappingCriterion Ω δ cur then (submaps, cur) else (submaps ++ [cur], id)

lemma remappedStep_def (Ω : Set (ℝ × ℝ)) (δ : ℝ) (submaps : List (ℝ × ℝ → ℝ × ℝ))
    (cur : ℝ × ℝ → ℝ × ℝ) :
    remappedStep Ω δ submaps cur = by
      classical
      exact if MeetsRemappingCriterion Ω δ cur then (submaps, cur)
        else (submaps ++ [cur], id) := rfl

/-- Remapping leaves the total composed backward map
$\mathbf{X} = \mathrm{composeSubmaps}(\mathrm{submaps}) \circ \mathrm{cur}$ invariant. -/
theorem composeSubmaps_remappedStep (Ω : Set (ℝ × ℝ)) (δ : ℝ)
    (submaps : List (ℝ × ℝ → ℝ × ℝ)) (cur : ℝ × ℝ → ℝ × ℝ) :
    let res := remappedStep Ω δ submaps cur
    composeSubmaps res.1 ∘ res.2 = composeSubmaps submaps ∘ cur := by
  classical
  dsimp only [remappedStep]
  split_ifs
  · rfl
  · rw [composeSubmaps_append, composeSubmaps_singleton]
    rfl

/-- After a remapping check with $\delta \ge 0$ on a nonempty domain $\Omega$, the new active
sub-map always satisfies the Jacobian determinant error threshold. -/
theorem meetsRemappingCriterion_remappedStep {Ω : Set (ℝ × ℝ)} {δ : ℝ}
    (hΩ : Ω.Nonempty) (hδ : 0 ≤ δ) (submaps : List (ℝ × ℝ → ℝ × ℝ))
    (cur : ℝ × ℝ → ℝ × ℝ) :
    MeetsRemappingCriterion Ω δ (remappedStep Ω δ submaps cur).2 := by
  classical
  dsimp only [remappedStep]
  split_ifs with h
  · exact h
  · exact meetsRemappingCriterion_id hΩ hδ

end TemporalDiscretizationAndRemapping

/-! ### Section 4: Vlasov--Poisson Velocity Coupling and Third-Order Error Analysis -/

section ErrorAnalysis

/-- 1D Poisson-coupled velocity component $u_v(x) = l \int_0^x \bigl(\int_{-L_v}^{L_v}
f_0(\mathbf{X}(y, v))\,\mathrm{d}v - 1\bigr)\,\mathrm{d}y$ (eq. (26), line 390). -/
def poissonCoupledVelocity (Lv l : ℝ) (f₀ : ℝ × ℝ → ℝ)
    (X : ℝ × ℝ → ℝ × ℝ) (x : ℝ) : ℝ :=
  l * ∫ y in (0 : ℝ)..x, ((∫ v in (-Lv)..Lv, f₀ (X (y, v))) - 1)

lemma poissonCoupledVelocity_def (Lv l : ℝ) (f₀ : ℝ × ℝ → ℝ) (X : ℝ × ℝ → ℝ × ℝ) :
    poissonCoupledVelocity Lv l f₀ X = fun x ↦
      l * ∫ y in (0 : ℝ)..x, ((∫ v in (-Lv)..Lv, f₀ (X (y, v))) - 1) := rfl

@[simp, grind =] lemma poissonCoupledVelocity_apply (Lv l : ℝ) (f₀ : ℝ × ℝ → ℝ)
    (X : ℝ × ℝ → ℝ × ℝ) (x : ℝ) :
    poissonCoupledVelocity Lv l f₀ X x =
      l * ∫ y in (0 : ℝ)..x, ((∫ v in (-Lv)..Lv, f₀ (X (y, v))) - 1) := rfl

/-- Map-to-velocity Lipschitz coupling bound (eq. (27), lines 394–397): for an $L_{f_0}$-Lipschitz
initial distribution $f_0$, the difference $|u_v(x) - u_v^*(x)|$ of the 1D Poisson velocity
components is bounded linearly by the map error $\|\mathbf{X} - \mathbf{X}^*\|_\infty$. -/
theorem abs_poissonCoupledVelocity_sub_le {Lx Lv l Lf₀ εX x : ℝ}
    (hLv : 0 ≤ Lv) (hLf₀ : 0 ≤ Lf₀) (hεX : 0 ≤ εX)
    (hx0 : 0 ≤ x) (hxL : x ≤ Lx)
    {f₀ : ℝ × ℝ → ℝ} (hf₀_lip : ∀ p q, |f₀ p - f₀ q| ≤ Lf₀ * ‖p - q‖)
    {X Xstar : ℝ × ℝ → ℝ × ℝ}
    (hX_err : ∀ y ∈ Set.Icc (0 : ℝ) Lx, ∀ v ∈ Set.Icc (-Lv) Lv,
      ‖X (y, v) - Xstar (y, v)‖ ≤ εX)
    (hint₁ : IntervalIntegrable (fun y ↦ (∫ v in (-Lv)..Lv, f₀ (X (y, v))) - 1) volume 0 x)
    (hint₂ : IntervalIntegrable (fun y ↦ (∫ v in (-Lv)..Lv, f₀ (Xstar (y, v))) - 1) volume 0 x)
    (hintv₁ : ∀ y ∈ Set.Icc (0 : ℝ) x,
      IntervalIntegrable (fun v ↦ f₀ (X (y, v))) volume (-Lv) Lv)
    (hintv₂ : ∀ y ∈ Set.Icc (0 : ℝ) x,
      IntervalIntegrable (fun v ↦ f₀ (Xstar (y, v))) volume (-Lv) Lv) :
    |poissonCoupledVelocity Lv l f₀ X x - poissonCoupledVelocity Lv l f₀ Xstar x| ≤
      |l| * Lx * (2 * Lv) * Lf₀ * εX := by
  rw [poissonCoupledVelocity_apply, poissonCoupledVelocity_apply, ← mul_sub, abs_mul,
    ← intervalIntegral.integral_sub hint₁ hint₂]
  have hvlen : |Lv - -Lv| = 2 * Lv := by
    rw [abs_of_nonneg (by linarith)]
    ring
  have hinner : ∀ y ∈ Set.uIoc (0 : ℝ) x,
      ‖((∫ v in (-Lv)..Lv, f₀ (X (y, v))) - 1) -
        ((∫ v in (-Lv)..Lv, f₀ (Xstar (y, v))) - 1)‖ ≤ Lf₀ * εX * (2 * Lv) := by
    intro y hy
    rw [Set.uIoc_of_le hx0] at hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) x := ⟨hy.1.le, hy.2⟩
    have hyL : y ∈ Set.Icc (0 : ℝ) Lx := ⟨hy.1.le, hy.2.trans hxL⟩
    have hsub_eq : ((∫ v in (-Lv)..Lv, f₀ (X (y, v))) - 1) -
        ((∫ v in (-Lv)..Lv, f₀ (Xstar (y, v))) - 1) =
        ∫ v in (-Lv)..Lv, (f₀ (X (y, v)) - f₀ (Xstar (y, v))) := by
      rw [sub_sub_sub_cancel_right,
        ← intervalIntegral.integral_sub (hintv₁ y hyIcc) (hintv₂ y hyIcc)]
    rw [hsub_eq, Real.norm_eq_abs]
    have hv_bound : ∀ v ∈ Set.uIoc (-Lv) Lv,
        ‖f₀ (X (y, v)) - f₀ (Xstar (y, v))‖ ≤ Lf₀ * εX := by
      intro v hv
      rw [Set.uIoc_of_le (by linarith)] at hv
      rw [Real.norm_eq_abs]
      exact (hf₀_lip _ _).trans (mul_le_mul_of_nonneg_left
        (hX_err y hyL v ⟨hv.1.le, hv.2⟩) hLf₀)
    have hvb := intervalIntegral.norm_integral_le_of_norm_le_const (C := Lf₀ * εX) hv_bound
    rw [Real.norm_eq_abs, hvlen] at hvb
    exact hvb
  have houter :=
    intervalIntegral.norm_integral_le_of_norm_le_const (C := Lf₀ * εX * (2 * Lv)) hinner
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx0] at houter
  have h1 : |∫ y in (0 : ℝ)..x, ((∫ v in (-Lv)..Lv, f₀ (X (y, v))) - 1) -
      ((∫ v in (-Lv)..Lv, f₀ (Xstar (y, v))) - 1)| ≤ Lx * (2 * Lv) * Lf₀ * εX := by
    calc |∫ y in (0 : ℝ)..x, ((∫ v in (-Lv)..Lv, f₀ (X (y, v))) - 1) -
            ((∫ v in (-Lv)..Lv, f₀ (Xstar (y, v))) - 1)|
      _ ≤ Lf₀ * εX * (2 * Lv) * x := houter
      _ ≤ Lf₀ * εX * (2 * Lv) * Lx := mul_le_mul_of_nonneg_left hxL (by positivity)
      _ = Lx * (2 * Lv) * Lf₀ * εX := by ring
  calc |l| * |∫ y in (0 : ℝ)..x, ((∫ v in (-Lv)..Lv, f₀ (X (y, v))) - 1) -
          ((∫ v in (-Lv)..Lv, f₀ (Xstar (y, v))) - 1)|
    _ ≤ |l| * (Lx * (2 * Lv) * Lf₀ * εX) := mul_le_mul_of_nonneg_left h1 (abs_nonneg l)
    _ = |l| * Lx * (2 * Lv) * Lf₀ * εX := by ring

/-- Pointwise phase-space domain supremum of a nonnegative scalar observable. -/
def domainSupNorm (Ω : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun z ↦ |g z|) '' Ω)

lemma domainSupNorm_def (Ω : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) :
    domainSupNorm Ω g = sSup ((fun z ↦ |g z|) '' Ω) := rfl

/-- Backward characteristic map error $\Delta \mathbf{X} = \|\mathbf{X}^{\mathrm{ref}} -
\mathbf{X}^n\|_\infty$ on $\Omega$ (eq. (30), line 410). -/
def cmmMapError (Ω : Set (ℝ × ℝ)) (Xref Xnum : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  sSup ((fun z ↦ ‖Xref z - Xnum z‖) '' Ω)

lemma cmmMapError_def (Ω : Set (ℝ × ℝ)) (Xref Xnum : ℝ × ℝ → ℝ × ℝ) :
    cmmMapError Ω Xref Xnum = sSup ((fun z ↦ ‖Xref z - Xnum z‖) '' Ω) := rfl

/-- Distribution function error $\Delta f = \|f^{\mathrm{ref}} - f^n\|_\infty$ on $\Omega$
(eq. (31), line 411). -/
def cmmDistError (Ω : Set (ℝ × ℝ)) (fref fnum : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun z ↦ |fref z - fnum z|) '' Ω)

lemma cmmDistError_def (Ω : Set (ℝ × ℝ)) (fref fnum : ℝ × ℝ → ℝ) :
    cmmDistError Ω fref fnum = sSup ((fun z ↦ |fref z - fnum z|) '' Ω) := rfl

/-- Mass conservation error $\Delta M = |M(t^n) - M(t^0)|$ (eq. (32), line 412). -/
def cmmMassError (M_n M_0 : ℝ) : ℝ := |M_n - M_0|

lemma cmmMassError_def (M_n M_0 : ℝ) : cmmMassError M_n M_0 = |M_n - M_0| := rfl

@[simp, grind =] lemma cmmMassError_apply (M_n M_0 : ℝ) : cmmMassError M_n M_0 = |M_n - M_0| := rfl

/-- Momentum conservation error $\Delta P = |P(t^n) - P(t^0)|$ (eq. (33), line 413). -/
def cmmMomentumError (P_n P_0 : ℝ) : ℝ := |P_n - P_0|

lemma cmmMomentumError_def (P_n P_0 : ℝ) : cmmMomentumError P_n P_0 = |P_n - P_0| := rfl

@[simp, grind =] lemma cmmMomentumError_apply (P_n P_0 : ℝ) :
    cmmMomentumError P_n P_0 = |P_n - P_0| := rfl

/-- Total energy conservation error $\Delta \mathcal{E}_{\mathrm{tot}} = |\mathcal{E}(t^n) -
\mathcal{E}(t^0)|$ (eq. (34), line 414). -/
def cmmEnergyError (E_n E_0 : ℝ) : ℝ := |E_n - E_0|

lemma cmmEnergyError_def (E_n E_0 : ℝ) : cmmEnergyError E_n E_0 = |E_n - E_0| := rfl

@[simp, grind =] lemma cmmEnergyError_apply (E_n E_0 : ℝ) :
    cmmEnergyError E_n E_0 = |E_n - E_0| := rfl

/-- Distribution error is controlled by map error for Lipschitz initial data $f_0$:
$\Delta f \le L_{f_0} \Delta \mathbf{X}$ (Section 3.4, line 403). -/
theorem cmmDistError_le_of_lipschitz {Ω : Set (ℝ × ℝ)} (hΩ : Ω.Nonempty) {Lf₀ : ℝ}
    (hLf₀ : 0 ≤ Lf₀) {f₀ : ℝ × ℝ → ℝ} (hf₀_lip : ∀ p q, |f₀ p - f₀ q| ≤ Lf₀ * ‖p - q‖)
    {Xref Xnum : ℝ × ℝ → ℝ × ℝ}
    (hbdd : BddAbove ((fun z ↦ ‖Xref z - Xnum z‖) '' Ω)) :
    cmmDistError Ω (f₀ ∘ Xref) (f₀ ∘ Xnum) ≤ Lf₀ * cmmMapError Ω Xref Xnum := by
  rw [cmmDistError_def, cmmMapError_def]
  refine csSup_le (hΩ.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz_le : ‖Xref z - Xnum z‖ ≤ sSup ((fun w ↦ ‖Xref w - Xnum w‖) '' Ω) :=
    le_csSup hbdd ⟨z, hz, rfl⟩
  exact (hf₀_lip (Xref z) (Xnum z)).trans (mul_le_mul_of_nonneg_left hz_le hLf₀)

/-- Third-order spatial and temporal convergence $\Delta f \le L_{f_0} C_{\mathbf{X}}
(\Delta x^3 + \Delta t^3)$ for the advected distribution function (eq. (28) & line 403). -/
theorem cmmDistError_third_order {Ω : Set (ℝ × ℝ)} (hΩ : Ω.Nonempty)
    {Lf₀ Cx dx dt : ℝ} (hLf₀ : 0 ≤ Lf₀)
    {f₀ : ℝ × ℝ → ℝ} (hf₀_lip : ∀ p q, |f₀ p - f₀ q| ≤ Lf₀ * ‖p - q‖)
    {Xref Xnum : ℝ × ℝ → ℝ × ℝ}
    (hmap : ∀ z ∈ Ω, ‖Xref z - Xnum z‖ ≤ Cx * (dx ^ 3 + dt ^ 3)) :
    cmmDistError Ω (f₀ ∘ Xref) (f₀ ∘ Xnum) ≤ Lf₀ * Cx * (dx ^ 3 + dt ^ 3) := by
  have hbdd : BddAbove ((fun z ↦ ‖Xref z - Xnum z‖) '' Ω) := by
    refine ⟨Cx * (dx ^ 3 + dt ^ 3), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hmap z hz
  have hsup : cmmMapError Ω Xref Xnum ≤ Cx * (dx ^ 3 + dt ^ 3) := by
    refine csSup_le (hΩ.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hmap z hz
  calc cmmDistError Ω (f₀ ∘ Xref) (f₀ ∘ Xnum)
    _ ≤ Lf₀ * cmmMapError Ω Xref Xnum := cmmDistError_le_of_lipschitz hΩ hLf₀ hf₀_lip hbdd
    _ ≤ Lf₀ * (Cx * (dx ^ 3 + dt ^ 3)) := mul_le_mul_of_nonneg_left hsup hLf₀
    _ = Lf₀ * Cx * (dx ^ 3 + dt ^ 3) := by ring

/-- Mass conservation error bounded by the supremum distribution function error
$\Delta M \le L_x (2 L_v) \Delta f$ on $[0, L_x] \times [-L_v, L_v]$ (Section 3.4, line 407). -/
theorem cmmMassError_le_of_distError {Lx Lv εf : ℝ} (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv)
    {fref fnum : ℝ × ℝ → ℝ}
    (herr : ∀ x ∈ Set.Icc (0 : ℝ) Lx, ∀ v ∈ Set.Icc (-Lv) Lv, |fref (x, v) - fnum (x, v)| ≤ εf)
    (hint₁ : IntervalIntegrable (fun x ↦ ∫ v in (-Lv)..Lv, fnum (x, v)) volume 0 Lx)
    (hint₂ : IntervalIntegrable (fun x ↦ ∫ v in (-Lv)..Lv, fref (x, v)) volume 0 Lx)
    (hintv₁ : ∀ x ∈ Set.Icc (0 : ℝ) Lx,
      IntervalIntegrable (fun v ↦ fnum (x, v)) volume (-Lv) Lv)
    (hintv₂ : ∀ x ∈ Set.Icc (0 : ℝ) Lx,
      IntervalIntegrable (fun v ↦ fref (x, v)) volume (-Lv) Lv) :
    cmmMassError (∫ x in (0 : ℝ)..Lx, ∫ v in (-Lv)..Lv, fnum (x, v))
      (∫ x in (0 : ℝ)..Lx, ∫ v in (-Lv)..Lv, fref (x, v)) ≤ Lx * (2 * Lv) * εf := by
  rw [cmmMassError_apply, ← intervalIntegral.integral_sub hint₁ hint₂]
  have hvlen : |Lv - -Lv| = 2 * Lv := by
    rw [abs_of_nonneg (by linarith)]
    ring
  have hinner : ∀ x ∈ Set.uIoc (0 : ℝ) Lx,
      ‖(∫ v in (-Lv)..Lv, fnum (x, v)) - (∫ v in (-Lv)..Lv, fref (x, v))‖ ≤ εf * (2 * Lv) := by
    intro x hx
    rw [Set.uIoc_of_le hLx] at hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) Lx := ⟨hx.1.le, hx.2⟩
    rw [← intervalIntegral.integral_sub (hintv₁ x hxIcc) (hintv₂ x hxIcc), Real.norm_eq_abs]
    have hv_bound : ∀ v ∈ Set.uIoc (-Lv) Lv, ‖fnum (x, v) - fref (x, v)‖ ≤ εf := by
      intro v hv
      rw [Set.uIoc_of_le (by linarith)] at hv
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact herr x hxIcc v ⟨hv.1.le, hv.2⟩
    have hvb := intervalIntegral.norm_integral_le_of_norm_le_const (C := εf) hv_bound
    rw [Real.norm_eq_abs, hvlen] at hvb
    exact hvb
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const (C := εf * (2 * Lv)) hinner
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hLx] at houter
  calc |∫ x in (0 : ℝ)..Lx, (∫ v in (-Lv)..Lv, fnum (x, v)) - (∫ v in (-Lv)..Lv, fref (x, v))|
    _ ≤ εf * (2 * Lv) * Lx := houter
    _ = Lx * (2 * Lv) * εf := by ring

/-- Mass conservation error bounded by the Jacobian determinant error
$e_{\det}^n = \|\det \nabla \mathbf{X}^n - 1\|_\infty$ via the change-of-variables identity
$\mathcal{M}_0 = \iint (f_0 \circ \mathbf{X}^n) \det(\nabla \mathbf{X}^n)\,\mathrm{d}x\,\mathrm{d}v$
(eq. (29) and line 407). -/
theorem cmmMassError_le_of_jacobianDetError {Lx Lv M₀ δdet : ℝ}
    (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv) (hM₀ : 0 ≤ M₀)
    {f₀ : ℝ × ℝ → ℝ} {Xnum : ℝ × ℝ → ℝ × ℝ} {M_init : ℝ}
    (hcov : M_init = ∫ x in (0 : ℝ)..Lx, ∫ v in (-Lv)..Lv,
      f₀ (Xnum (x, v)) * jacobianDet2D Xnum (x, v))
    (hf₀_bound : ∀ x ∈ Set.Icc (0 : ℝ) Lx, ∀ v ∈ Set.Icc (-Lv) Lv, |f₀ (Xnum (x, v))| ≤ M₀)
    (hdet_err : ∀ x ∈ Set.Icc (0 : ℝ) Lx, ∀ v ∈ Set.Icc (-Lv) Lv,
      |jacobianDet2D Xnum (x, v) - 1| ≤ δdet)
    (hint₁ : IntervalIntegrable (fun x ↦ ∫ v in (-Lv)..Lv, f₀ (Xnum (x, v))) volume 0 Lx)
    (hint₂ : IntervalIntegrable (fun x ↦ ∫ v in (-Lv)..Lv,
      f₀ (Xnum (x, v)) * jacobianDet2D Xnum (x, v)) volume 0 Lx)
    (hintv₁ : ∀ x ∈ Set.Icc (0 : ℝ) Lx,
      IntervalIntegrable (fun v ↦ f₀ (Xnum (x, v))) volume (-Lv) Lv)
    (hintv₂ : ∀ x ∈ Set.Icc (0 : ℝ) Lx,
      IntervalIntegrable (fun v ↦ f₀ (Xnum (x, v)) * jacobianDet2D Xnum (x, v)) volume (-Lv) Lv) :
    cmmMassError (∫ x in (0 : ℝ)..Lx, ∫ v in (-Lv)..Lv, f₀ (Xnum (x, v))) M_init ≤
      M₀ * Lx * (2 * Lv) * δdet := by
  rw [cmmMassError_apply, hcov, ← intervalIntegral.integral_sub hint₁ hint₂]
  have hvlen : |Lv - -Lv| = 2 * Lv := by
    rw [abs_of_nonneg (by linarith)]
    ring
  have hinner : ∀ x ∈ Set.uIoc (0 : ℝ) Lx,
      ‖(∫ v in (-Lv)..Lv, f₀ (Xnum (x, v))) -
        (∫ v in (-Lv)..Lv, f₀ (Xnum (x, v)) * jacobianDet2D Xnum (x, v))‖ ≤
        (M₀ * δdet) * (2 * Lv) := by
    intro x hx
    rw [Set.uIoc_of_le hLx] at hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) Lx := ⟨hx.1.le, hx.2⟩
    rw [← intervalIntegral.integral_sub (hintv₁ x hxIcc) (hintv₂ x hxIcc), Real.norm_eq_abs]
    have hv_bound : ∀ v ∈ Set.uIoc (-Lv) Lv,
        ‖f₀ (Xnum (x, v)) - f₀ (Xnum (x, v)) * jacobianDet2D Xnum (x, v)‖ ≤ M₀ * δdet := by
      intro v hv
      rw [Set.uIoc_of_le (by linarith)] at hv
      have hvIcc : v ∈ Set.Icc (-Lv) Lv := ⟨hv.1.le, hv.2⟩
      rw [Real.norm_eq_abs]
      have hfac : f₀ (Xnum (x, v)) - f₀ (Xnum (x, v)) * jacobianDet2D Xnum (x, v) =
          f₀ (Xnum (x, v)) * (1 - jacobianDet2D Xnum (x, v)) := by ring
      rw [hfac, abs_mul, abs_sub_comm]
      exact mul_le_mul (hf₀_bound x hxIcc v hvIcc) (hdet_err x hxIcc v hvIcc)
        (abs_nonneg _) hM₀
    have hvb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M₀ * δdet) hv_bound
    rw [Real.norm_eq_abs, hvlen] at hvb
    exact hvb
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (M₀ * δdet) * (2 * Lv)) hinner
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hLx] at houter
  calc |∫ x in (0 : ℝ)..Lx, (∫ v in (-Lv)..Lv, f₀ (Xnum (x, v))) -
          (∫ v in (-Lv)..Lv, f₀ (Xnum (x, v)) * jacobianDet2D Xnum (x, v))|
    _ ≤ (M₀ * δdet) * (2 * Lv) * Lx := houter
    _ = M₀ * Lx * (2 * Lv) * δdet := by ring

/-- Combined mass conservation error bound (Section 3.4, line 407): $\Delta M$ is bounded by
the minimum of the distribution-error bound and the volume-conservation error bound. -/
theorem cmmMassError_le_min {M_n M_0 B_dist B_vol : ℝ}
    (h1 : cmmMassError M_n M_0 ≤ B_dist) (h2 : cmmMassError M_n M_0 ≤ B_vol) :
    cmmMassError M_n M_0 ≤ min B_dist B_vol :=
  le_min h1 h2

/-- Momentum conservation error bounded by the distribution function error
$\Delta P \le L_x L_v (2 L_v) \Delta f$ on $[0, L_x] \times [-L_v, L_v]$ (eq. (33), line 407). -/
theorem cmmMomentumError_le_of_distError {Lx Lv εf : ℝ}
    (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv)
    {fref fnum : ℝ × ℝ → ℝ}
    (herr : ∀ x ∈ Set.Icc (0 : ℝ) Lx, ∀ v ∈ Set.Icc (-Lv) Lv, |fref (x, v) - fnum (x, v)| ≤ εf)
    (hint₁ : IntervalIntegrable (fun x ↦ ∫ v in (-Lv)..Lv, v * fnum (x, v)) volume 0 Lx)
    (hint₂ : IntervalIntegrable (fun x ↦ ∫ v in (-Lv)..Lv, v * fref (x, v)) volume 0 Lx)
    (hintv₁ : ∀ x ∈ Set.Icc (0 : ℝ) Lx,
      IntervalIntegrable (fun v ↦ v * fnum (x, v)) volume (-Lv) Lv)
    (hintv₂ : ∀ x ∈ Set.Icc (0 : ℝ) Lx,
      IntervalIntegrable (fun v ↦ v * fref (x, v)) volume (-Lv) Lv) :
    cmmMomentumError (∫ x in (0 : ℝ)..Lx, ∫ v in (-Lv)..Lv, v * fnum (x, v))
      (∫ x in (0 : ℝ)..Lx, ∫ v in (-Lv)..Lv, v * fref (x, v)) ≤ Lx * Lv * (2 * Lv) * εf := by
  rw [cmmMomentumError_apply, ← intervalIntegral.integral_sub hint₁ hint₂]
  have hvlen : |Lv - -Lv| = 2 * Lv := by
    rw [abs_of_nonneg (by linarith)]
    ring
  have hinner : ∀ x ∈ Set.uIoc (0 : ℝ) Lx,
      ‖(∫ v in (-Lv)..Lv, v * fnum (x, v)) - (∫ v in (-Lv)..Lv, v * fref (x, v))‖ ≤
        (Lv * εf) * (2 * Lv) := by
    intro x hx
    rw [Set.uIoc_of_le hLx] at hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) Lx := ⟨hx.1.le, hx.2⟩
    rw [← intervalIntegral.integral_sub (hintv₁ x hxIcc) (hintv₂ x hxIcc), Real.norm_eq_abs]
    have hv_bound : ∀ v ∈ Set.uIoc (-Lv) Lv,
        ‖v * fnum (x, v) - v * fref (x, v)‖ ≤ Lv * εf := by
      intro v hv
      rw [Set.uIoc_of_le (by linarith)] at hv
      have hvIcc : v ∈ Set.Icc (-Lv) Lv := ⟨hv.1.le, hv.2⟩
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_sub_comm]
      have hv_abs : |v| ≤ Lv := abs_le.mpr hvIcc
      exact mul_le_mul hv_abs (herr x hxIcc v hvIcc) (abs_nonneg _) hLv
    have hvb := intervalIntegral.norm_integral_le_of_norm_le_const (C := Lv * εf) hv_bound
    rw [Real.norm_eq_abs, hvlen] at hvb
    exact hvb
  have houter :=
    intervalIntegral.norm_integral_le_of_norm_le_const (C := (Lv * εf) * (2 * Lv)) hinner
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hLx] at houter
  calc |∫ x in (0 : ℝ)..Lx, (∫ v in (-Lv)..Lv, v * fnum (x, v)) -
          (∫ v in (-Lv)..Lv, v * fref (x, v))|
    _ ≤ (Lv * εf) * (2 * Lv) * Lx := houter
    _ = Lx * Lv * (2 * Lv) * εf := by ring

/-- Kinetic and total energy conservation error bounded by the distribution function and
electric-field errors (eq. (34), line 407):
$\Delta \mathcal{E}_{\mathrm{tot}} \le \Delta \mathcal{E}_{\mathrm{pot}} +
\frac{1}{2} L_x L_v^2 (2 L_v) \Delta f$. -/
theorem cmmEnergyError_le_of_distError {Lx Lv εf Epot_n Epot_0 : ℝ}
    (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv) (hεf : 0 ≤ εf)
    {fref fnum : ℝ × ℝ → ℝ}
    (herr : ∀ x ∈ Set.Icc (0 : ℝ) Lx, ∀ v ∈ Set.Icc (-Lv) Lv, |fref (x, v) - fnum (x, v)| ≤ εf)
    (hint₁ : IntervalIntegrable (fun x ↦ ∫ v in (-Lv)..Lv, fnum (x, v) * |v| ^ 2) volume 0 Lx)
    (hint₂ : IntervalIntegrable (fun x ↦ ∫ v in (-Lv)..Lv, fref (x, v) * |v| ^ 2) volume 0 Lx)
    (hintv₁ : ∀ x ∈ Set.Icc (0 : ℝ) Lx,
      IntervalIntegrable (fun v ↦ fnum (x, v) * |v| ^ 2) volume (-Lv) Lv)
    (hintv₂ : ∀ x ∈ Set.Icc (0 : ℝ) Lx,
      IntervalIntegrable (fun v ↦ fref (x, v) * |v| ^ 2) volume (-Lv) Lv) :
    cmmEnergyError
      (Epot_n + (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..Lx, ∫ v in (-Lv)..Lv, fnum (x, v) * |v| ^ 2)
      (Epot_0 + (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..Lx, ∫ v in (-Lv)..Lv, fref (x, v) * |v| ^ 2) ≤
      |Epot_n - Epot_0| + (1 / 2 : ℝ) * Lx * Lv ^ 2 * (2 * Lv) * εf := by
  rw [cmmEnergyError_apply]
  have hvlen : |Lv - -Lv| = 2 * Lv := by
    rw [abs_of_nonneg (by linarith)]
    ring
  have hsplit : (Epot_n + (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..Lx,
        ∫ v in (-Lv)..Lv, fnum (x, v) * |v| ^ 2) -
      (Epot_0 + (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..Lx, ∫ v in (-Lv)..Lv, fref (x, v) * |v| ^ 2) =
      (Epot_n - Epot_0) + (1 / 2 : ℝ) *
        ∫ x in (0 : ℝ)..Lx, (∫ v in (-Lv)..Lv, fnum (x, v) * |v| ^ 2) -
          (∫ v in (-Lv)..Lv, fref (x, v) * |v| ^ 2) := by
    rw [intervalIntegral.integral_sub hint₁ hint₂]
    ring
  rw [hsplit]
  have hinner : ∀ x ∈ Set.uIoc (0 : ℝ) Lx,
      ‖(∫ v in (-Lv)..Lv, fnum (x, v) * |v| ^ 2) -
        (∫ v in (-Lv)..Lv, fref (x, v) * |v| ^ 2)‖ ≤ (εf * Lv ^ 2) * (2 * Lv) := by
    intro x hx
    rw [Set.uIoc_of_le hLx] at hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) Lx := ⟨hx.1.le, hx.2⟩
    rw [← intervalIntegral.integral_sub (hintv₁ x hxIcc) (hintv₂ x hxIcc), Real.norm_eq_abs]
    have hv_bound : ∀ v ∈ Set.uIoc (-Lv) Lv,
        ‖fnum (x, v) * |v| ^ 2 - fref (x, v) * |v| ^ 2‖ ≤ εf * Lv ^ 2 := by
      intro v hv
      rw [Set.uIoc_of_le (by linarith)] at hv
      have hvIcc : v ∈ Set.Icc (-Lv) Lv := ⟨hv.1.le, hv.2⟩
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_sq, abs_sub_comm]
      have hv_sq : |v| ^ 2 ≤ Lv ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg v) (abs_le.mpr hvIcc) 2
      exact mul_le_mul (herr x hxIcc v hvIcc) hv_sq (sq_nonneg _) hεf
    have hvb := intervalIntegral.norm_integral_le_of_norm_le_const (C := εf * Lv ^ 2) hv_bound
    rw [Real.norm_eq_abs, hvlen] at hvb
    exact hvb
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (εf * Lv ^ 2) * (2 * Lv)) hinner
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hLx] at houter
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  calc |(Epot_n - Epot_0) + (1 / 2 : ℝ) *
          ∫ x in (0 : ℝ)..Lx, (∫ v in (-Lv)..Lv, fnum (x, v) * |v| ^ 2) -
            (∫ v in (-Lv)..Lv, fref (x, v) * |v| ^ 2)|
    _ ≤ |Epot_n - Epot_0| + |(1 / 2 : ℝ) *
          ∫ x in (0 : ℝ)..Lx, (∫ v in (-Lv)..Lv, fnum (x, v) * |v| ^ 2) -
            (∫ v in (-Lv)..Lv, fref (x, v) * |v| ^ 2)| := abs_add_le _ _
    _ = |Epot_n - Epot_0| + (1 / 2 : ℝ) *
          |∫ x in (0 : ℝ)..Lx, (∫ v in (-Lv)..Lv, fnum (x, v) * |v| ^ 2) -
            (∫ v in (-Lv)..Lv, fref (x, v) * |v| ^ 2)| := by
        rw [abs_mul, hhalf]
    _ ≤ |Epot_n - Epot_0| + (1 / 2 : ℝ) * ((εf * Lv ^ 2) * (2 * Lv) * Lx) := by
        gcongr
    _ = |Epot_n - Epot_0| + (1 / 2 : ℝ) * Lx * Lv ^ 2 * (2 * Lv) * εf := by ring

end ErrorAnalysis

end Papers.arxiv_2311_09379
