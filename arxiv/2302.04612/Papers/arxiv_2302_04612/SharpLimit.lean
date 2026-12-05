module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Nöldner, Martin Burger, Harald Garcke, "Sharp interface analysis of a diffuse interface
model for cell blebbing with linker dynamics", arXiv:2302.04612 (v1),
https://arxiv.org/abs/2302.04612. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.04612/README.md. -/

public import Papers.arxiv_2302_04612.CouplingJumpLimits
public import Papers.arxiv_2302_04612.SurfaceForceLimits
public import Papers.arxiv_2302_04612.SpeciesLimit

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sharp-Interface Variational Stress-Jump Limits

Formalization of Section 4.2.6 (`Deriving the jump conditions`, L8506–8635) variational jump
functionals, variational stress-jump limits, and the fundamental lemma of the calculus of
variations on level sets from Nöldner–Burger–Garcke (`arXiv:2302.04612v1`) in $\mathbb{R}^3$,
proved under standard Lean axioms.

## Main declarations

- **Section 4.2.6 variational coupling jump functionals**: `sharpJumpPairingI0`,
  `sharpJumpPairingJ0`, `sharpJumpPairingK0`, `sharpJumpPairingL0`, `sharpJumpPairingM0`,
  `integral_sharpMembrJumpRHS_eq`, `integral_sharpCortexJumpRHS_eq`.
- **Variational stress-jump limits & level-set fundamental lemma**:
  `tendsto_membr_variational_jump`, `tendsto_cortex_variational_jump`,
  `pointwise_eq_of_variational_pairing_levelSet`.
- **Erratum counterexample**: `erratum_coupling_jump_prefactor_counterexample`.

## Source correspondence

`main_arxive.tex` (`arXiv:2302.04612v1`):
- Section 4.2.6 variational jump functionals $\bar I_0$–$\bar M_0$ and stress-jump limits
  (L8506–8635): `sharpJumpPairingI0`–`sharpJumpPairingM0`, `integral_sharpMembrJumpRHS_eq`,
  `integral_sharpCortexJumpRHS_eq`, `tendsto_membr_variational_jump`,
  `tendsto_cortex_variational_jump`, `pointwise_eq_of_variational_pairing_levelSet`.

## Formalization notes

- **L7835, L7861, L8518–8635, L9148–9160**: Using exact equipartition $\frac{1}{2}(q')^2 + W(q) =
  (q')^2$, all sharp coupling jump functionals $\bar I_0$–$\bar M_0$ carry the uniform sharp
  prefactor $Z^2$ (`erratum_coupling_jump_prefactor_counterexample`), and the species curvature
  dilution factor in `IsSharpSpeciesEvolution` equals $1$ rather than $2/3$.
-/

public section

open Asymptotics EuclideanGeometry Filter MeasureTheory PhaseField Set
open scoped ContDiff ENNReal Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace Papers.arxiv_2302_04612

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "N0" => 𝓝[>] (0 : ℝ)

/-! ### 1. Section 4.2.6 variational coupling jump functionals and identities -/

section VariationalJumpFunctionals

/-- Sharp-interface membrane variational coupling jump functional $\bar I_0$. -/
@[expose] noncomputable def sharpJumpPairingI0 (G S : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dM dC ρa : E3 → ℝ) (ξ : E3 → E3) : ℝ :=
  ∫ y in G, (-⟪gradient (sharpCouplingIntCortex S c dC ρa) y, gradient dM y⟫ +
    extMeanCurv dM y * sharpCouplingIntCortex S c dC ρa y) * ⟪ξ y, gradient dM y⟫ ∂μHE[2]
theorem sharpJumpPairingI0_def (G S : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dM dC ρa : E3 → ℝ) (ξ : E3 → E3) :
    sharpJumpPairingI0 G S c dM dC ρa ξ =
      ∫ y in G, (-⟪gradient (sharpCouplingIntCortex S c dC ρa) y, gradient dM y⟫ +
        extMeanCurv dM y * sharpCouplingIntCortex S c dC ρa y) *
        ⟪ξ y, gradient dM y⟫ ∂μHE[2] := rfl

/-- Sharp-interface cortex variational coupling jump functional $\bar J_0$. -/
@[expose] noncomputable def sharpJumpPairingJ0 (G S : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dC ρa : E3 → ℝ) (ξ : E3 → E3) : ℝ :=
  ∫ x in S, (-⟪gradient (sharpCouplingIntMembr G c dC ρa) x, gradient dC x⟫ +
    extMeanCurv dC x * sharpCouplingIntMembr G c dC ρa x) * ⟪ξ x, gradient dC x⟫ ∂μHE[2]
theorem sharpJumpPairingJ0_def (G S : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dC ρa : E3 → ℝ) (ξ : E3 → E3) :
    sharpJumpPairingJ0 G S c dC ρa ξ =
      ∫ x in S, (-⟪gradient (sharpCouplingIntMembr G c dC ρa) x, gradient dC x⟫ +
        extMeanCurv dC x * sharpCouplingIntMembr G c dC ρa x) *
        ⟪ξ x, gradient dC x⟫ ∂μHE[2] := rfl

/-- Sharp-interface cortex normal active-linker jump functional $\bar K_0$. -/
@[expose] noncomputable def sharpJumpPairingK0 (G S : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dC ρa : E3 → ℝ) (ξ : E3 → E3) : ℝ :=
  -∫ x in S, (∫ y in G, deriv (fun r ↦ c x y r (gradient dC x)) (ρa x) ∂μHE[2]) *
    extMeanCurv dC x * ρa x * ⟪ξ x, gradient dC x⟫ ∂μHE[2]
theorem sharpJumpPairingK0_def (G S : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dC ρa : E3 → ℝ) (ξ : E3 → E3) :
    sharpJumpPairingK0 G S c dC ρa ξ =
      -∫ x in S, (∫ y in G, deriv (fun r ↦ c x y r (gradient dC x)) (ρa x) ∂μHE[2]) *
        extMeanCurv dC x * ρa x * ⟪ξ x, gradient dC x⟫ ∂μHE[2] := rfl

/-- Sharp-interface cortex tangential active-linker jump functional $\bar L_0$. -/
@[expose] noncomputable def sharpJumpPairingL0 (G S : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dC ρa : E3 → ℝ) (ξ : E3 → E3) : ℝ :=
  -∫ x in S, ⟪tangentialGrad dC
      (fun z ↦ ∫ y in G, deriv (fun r ↦ c z y r (gradient dC z)) (ρa z) ∂μHE[2]) x,
    ρa x • ξ x⟫ ∂μHE[2]
theorem sharpJumpPairingL0_def (G S : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dC ρa : E3 → ℝ) (ξ : E3 → E3) :
    sharpJumpPairingL0 G S c dC ρa ξ =
      -∫ x in S, ⟪tangentialGrad dC
          (fun z ↦ ∫ y in G, deriv (fun r ↦ c z y r (gradient dC z)) (ρa z) ∂μHE[2]) x,
        ρa x • ξ x⟫ ∂μHE[2] := rfl

/-- Sharp-interface cortex normal-variation divergence jump functional $\bar M_0$. -/
@[expose] noncomputable def sharpJumpPairingM0 (G S : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dC ρa : E3 → ℝ) (ξ : E3 → E3) : ℝ :=
  -∫ x in S, (tangentialDiv dC
      (fun z ↦ ∫ y in G, gradient (fun ν ↦ c z y (ρa z) ν) (gradient dC z) ∂μHE[2]) x +
    extMeanCurv dC x * ⟪∫ y in G, gradient (fun ν ↦ c x y (ρa x) ν) (gradient dC x) ∂μHE[2],
      gradient dC x⟫) * ⟪ξ x, gradient dC x⟫ ∂μHE[2]
theorem sharpJumpPairingM0_def (G S : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dC ρa : E3 → ℝ) (ξ : E3 → E3) :
    sharpJumpPairingM0 G S c dC ρa ξ =
      -∫ x in S, (tangentialDiv dC
          (fun z ↦ ∫ y in G, gradient (fun ν ↦ c z y (ρa z) ν) (gradient dC z) ∂μHE[2]) x +
        extMeanCurv dC x * ⟪∫ y in G, gradient (fun ν ↦ c x y (ρa x) ν) (gradient dC x) ∂μHE[2],
          gradient dC x⟫) * ⟪ξ x, gradient dC x⟫ ∂μHE[2] := rfl

private lemma gradient_const_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {f : V → ℝ} {a : ℝ} {x : V} (hf : DifferentiableAt ℝ f x) :
    gradient (fun z ↦ a * f z) x = a • gradient f x := by
  have h1 : HasGradientAt (fun z ↦ a * f z) (a • gradient f x) x :=
    hasGradientAt_iff_hasFDerivAt.mpr
      ((hf.hasGradientAt.hasFDerivAt.const_mul a).congr_fderiv (by
        ext v; simp [map_smul, smul_eq_mul]))
  exact h1.gradient

private lemma sharpCouplingIntCortex_const_mul {S : Set E3} {c : E3 → E3 → ℝ → E3 → ℝ}
    {dC ρa : E3 → ℝ} (a : ℝ) (y : E3) :
    sharpCouplingIntCortex S (fun x y r ν ↦ a * c x y r ν) dC ρa y =
      a * sharpCouplingIntCortex S c dC ρa y := by
  simp only [sharpCouplingIntCortex_def, integral_const_mul]

private lemma sharpCouplingIntMembr_const_mul {G : Set E3} {c : E3 → E3 → ℝ → E3 → ℝ}
    {dC ρa : E3 → ℝ} (a : ℝ) (x : E3) :
    sharpCouplingIntMembr G (fun x y r ν ↦ a * c x y r ν) dC ρa x =
      a * sharpCouplingIntMembr G c dC ρa x := by
  simp only [sharpCouplingIntMembr_def, integral_const_mul]

private lemma euclideanDiv_congr_eventuallyEq {F G : E3 → E3} {x : E3} (h : F =ᶠ[𝓝 x] G) :
    euclideanDiv F x = euclideanDiv G x := by
  rw [euclideanDiv_def, euclideanDiv_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hi : (fun y ↦ F y i) =ᶠ[𝓝 x] fun y ↦ G y i := h.mono fun y hy ↦ congrArg (· i) hy
    rw [hi.fderiv_eq]

private lemma tangentialDiv_congr_eventuallyEq {d : E3 → ℝ} {F G : E3 → E3} {x : E3}
    (h : F =ᶠ[𝓝 x] G) : tangentialDiv d F x = tangentialDiv d G x := by
  rw [tangentialDiv_def, tangentialDiv_def, euclideanDiv_congr_eventuallyEq h, h.fderiv_eq]

private lemma tangentialGrad_congr_eventuallyEq {d : E3 → ℝ} {f g : E3 → ℝ} {x : E3}
    (h : f =ᶠ[𝓝 x] g) : tangentialGrad d f x = tangentialGrad d g x := by
  rw [tangentialGrad_def, tangentialGrad_def, h.gradient_eq]

/-- Exact variational synthesis on the membrane $\Gamma$: pairing `sharpMembrJumpRHS` (with
rescaled coupling $Z^2 c$) against $\xi$ equals the Willmore, surface-tension, and $Z^2 \bar I_0$
pairings. -/
theorem integral_sharpMembrJumpRHS_eq {G S : Set E3} (hG_meas : MeasurableSet G)
    {CβM CγM : ℝ} {c : E3 → E3 → ℝ → E3 → ℝ} {dM dC ρa : E3 → ℝ} {ξ : E3 → E3}
    (hW_int : IntegrableOn (fun y ↦ ⟪sharpWillmoreForce CβM dM y, ξ y⟫) G μHE[2])
    (hG_int : IntegrableOn (fun y ↦ ⟪sharpSurfaceTensionForce CγM dM y, ξ y⟫) G μHE[2])
    (hC_diff : ∀ y ∈ G, DifferentiableAt ℝ (sharpCouplingIntCortex S c dC ρa) y)
    (hI_int : IntegrableOn (fun y ↦ (-⟪gradient (sharpCouplingIntCortex S c dC ρa) y,
      gradient dM y⟫ + extMeanCurv dM y * sharpCouplingIntCortex S c dC ρa y) *
      ⟪ξ y, gradient dM y⟫) G μHE[2]) :
    ∫ y in G, ⟪sharpMembrJumpRHS CβM CγM S (fun x y r ν ↦ surfaceTensionConst ^ 2 * c x y r ν)
        dM dC ρa y, ξ y⟫ ∂μHE[2] =
      (∫ y in G, ⟪sharpWillmoreForce CβM dM y, ξ y⟫ ∂μHE[2]) +
        (∫ y in G, ⟪sharpSurfaceTensionForce CγM dM y, ξ y⟫ ∂μHE[2]) +
        surfaceTensionConst ^ 2 * sharpJumpPairingI0 G S c dM dC ρa ξ := by
  let cZ : E3 → E3 → ℝ → E3 → ℝ := fun x y r ν ↦ surfaceTensionConst ^ 2 * c x y r ν
  let fW : E3 → ℝ := fun y ↦ ⟪sharpWillmoreForce CβM dM y, ξ y⟫
  let fS : E3 → ℝ := fun y ↦ ⟪sharpSurfaceTensionForce CγM dM y, ξ y⟫
  let fI : E3 → ℝ := fun y ↦ surfaceTensionConst ^ 2 *
    ((-⟪gradient (sharpCouplingIntCortex S c dC ρa) y, gradient dM y⟫ +
      extMeanCurv dM y * sharpCouplingIntCortex S c dC ρa y) * ⟪ξ y, gradient dM y⟫)
  have hI_Z : IntegrableOn fI G μHE[2] := hI_int.const_mul (surfaceTensionConst ^ 2)
  have hpt : ∀ y ∈ G, ⟪sharpMembrJumpRHS CβM CγM S cZ dM dC ρa y, ξ y⟫ = fW y + fS y + fI y := by
    intro y hy
    have hcZ : sharpCouplingIntCortex S cZ dC ρa =
        fun z ↦ surfaceTensionConst ^ 2 * sharpCouplingIntCortex S c dC ρa z :=
      funext (sharpCouplingIntCortex_const_mul (surfaceTensionConst ^ 2))
    rw [sharpMembrJumpRHS_def, inner_add_left, inner_sub_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hcZ, gradient_const_mul (hC_diff y hy),
      real_inner_smul_left]
    dsimp only [fW, fS, fI]; rw [real_inner_comm (ξ y) (gradient dM y)]; ring
  rw [setIntegral_congr_fun hG_meas hpt, integral_add (f := fun y ↦ fW y + fS y) (g := fI)
      (hW_int.add hG_int) hI_Z, integral_add (f := fW) (g := fS) hW_int hG_int,
    show (∫ y in G, fI y ∂μHE[2]) =
      surfaceTensionConst ^ 2 * sharpJumpPairingI0 G S c dM dC ρa ξ from
      (integral_const_mul _ _).trans (congrArg _ (sharpJumpPairingI0_def G S c dM dC ρa ξ).symm)]

/-- Exact variational synthesis on the cortex $\Sigma$: pairing `sharpCortexJumpRHS` (with
rescaled coupling $Z^2 c$) against $\xi$ equals the Willmore, surface-tension, and
$Z^2(\bar J_0 + \bar K_0 + \bar L_0 + \bar M_0)$ pairings. -/
theorem integral_sharpCortexJumpRHS_eq {G S V : Set E3} (hS_meas : MeasurableSet S)
    (hG_meas : MeasurableSet G) (hV_open : IsOpen V) (hSV : S ⊆ V) {CβC CγC : ℝ}
    {c : E3 → E3 → ℝ → E3 → ℝ} {dC ρa : E3 → ℝ} {ξ : E3 → E3}
    (hW_int : IntegrableOn (fun x ↦ ⟪sharpWillmoreForce CβC dC x, ξ x⟫) S μHE[2])
    (hG_int : IntegrableOn (fun x ↦ ⟪sharpSurfaceTensionForce CγC dC x, ξ x⟫) S μHE[2])
    (hCM_diff : ∀ x ∈ S, DifferentiableAt ℝ (sharpCouplingIntMembr G c dC ρa) x)
    (hdCM_diff : ∀ x ∈ S, DifferentiableAt ℝ
      (fun z ↦ ∫ y in G, deriv (fun r ↦ c z y r (gradient dC z)) (ρa z) ∂μHE[2]) x)
    (hν_diff : ∀ z ∈ V, ∀ y ∈ G, DifferentiableAt ℝ (fun ν ↦ c z y (ρa z) ν) (gradient dC z))
    (hgradν_diff : ∀ x ∈ S, DifferentiableAt ℝ
      (fun z ↦ ∫ y in G, gradient (fun ν ↦ c z y (ρa z) ν) (gradient dC z) ∂μHE[2]) x)
    (hJ_int : IntegrableOn (fun x ↦ (-⟪gradient (sharpCouplingIntMembr G c dC ρa) x,
      gradient dC x⟫ + extMeanCurv dC x * sharpCouplingIntMembr G c dC ρa x) *
      ⟪ξ x, gradient dC x⟫) S μHE[2])
    (hK_int : IntegrableOn (fun x ↦ (∫ y in G,
      deriv (fun r ↦ c x y r (gradient dC x)) (ρa x) ∂μHE[2]) * extMeanCurv dC x * ρa x *
      ⟪ξ x, gradient dC x⟫) S μHE[2])
    (hL_int : IntegrableOn (fun x ↦ ⟪tangentialGrad dC (fun z ↦ ∫ y in G,
      deriv (fun r ↦ c z y r (gradient dC z)) (ρa z) ∂μHE[2]) x, ρa x • ξ x⟫) S μHE[2])
    (hM_int : IntegrableOn (fun x ↦ (tangentialDiv dC (fun z ↦ ∫ y in G,
      gradient (fun ν ↦ c z y (ρa z) ν) (gradient dC z) ∂μHE[2]) x + extMeanCurv dC x *
      ⟪∫ y in G, gradient (fun ν ↦ c x y (ρa x) ν) (gradient dC x) ∂μHE[2], gradient dC x⟫) *
      ⟪ξ x, gradient dC x⟫) S μHE[2]) :
    ∫ x in S, ⟪sharpCortexJumpRHS CβC CγC G (fun x y r ν ↦ surfaceTensionConst ^ 2 * c x y r ν)
        dC ρa x, ξ x⟫ ∂μHE[2] =
      (∫ x in S, ⟪sharpWillmoreForce CβC dC x, ξ x⟫ ∂μHE[2]) +
        (∫ x in S, ⟪sharpSurfaceTensionForce CγC dC x, ξ x⟫ ∂μHE[2]) +
        surfaceTensionConst ^ 2 * (sharpJumpPairingJ0 G S c dC ρa ξ +
          sharpJumpPairingK0 G S c dC ρa ξ + sharpJumpPairingL0 G S c dC ρa ξ +
          sharpJumpPairingM0 G S c dC ρa ξ) := by
  let Z2 : ℝ := surfaceTensionConst ^ 2
  let cZ : E3 → E3 → ℝ → E3 → ℝ := fun x y r ν ↦ Z2 * c x y r ν
  let fW : E3 → ℝ := fun x ↦ ⟪sharpWillmoreForce CβC dC x, ξ x⟫
  let fS : E3 → ℝ := fun x ↦ ⟪sharpSurfaceTensionForce CγC dC x, ξ x⟫
  let fJ : E3 → ℝ := fun x ↦ Z2 * ((-⟪gradient (sharpCouplingIntMembr G c dC ρa) x,
    gradient dC x⟫ + extMeanCurv dC x * sharpCouplingIntMembr G c dC ρa x) * ⟪ξ x, gradient dC x⟫)
  let fK : E3 → ℝ := fun x ↦ -(Z2 * ((∫ y in G,
    deriv (fun r ↦ c x y r (gradient dC x)) (ρa x) ∂μHE[2]) * extMeanCurv dC x * ρa x *
    ⟪ξ x, gradient dC x⟫))
  let fL : E3 → ℝ := fun x ↦ -(Z2 * ⟪tangentialGrad dC (fun z ↦ ∫ y in G,
    deriv (fun r ↦ c z y r (gradient dC z)) (ρa z) ∂μHE[2]) x, ρa x • ξ x⟫)
  let fM : E3 → ℝ := fun x ↦ -(Z2 * ((tangentialDiv dC (fun z ↦ ∫ y in G,
    gradient (fun ν ↦ c z y (ρa z) ν) (gradient dC z) ∂μHE[2]) x + extMeanCurv dC x *
    ⟪∫ y in G, gradient (fun ν ↦ c x y (ρa x) ν) (gradient dC x) ∂μHE[2], gradient dC x⟫) *
    ⟪ξ x, gradient dC x⟫))
  have hfJ : IntegrableOn fJ S μHE[2] := hJ_int.const_mul Z2
  have hfK : IntegrableOn fK S μHE[2] := (hK_int.const_mul Z2).neg
  have hfL : IntegrableOn fL S μHE[2] := (hL_int.const_mul Z2).neg
  have hfM : IntegrableOn fM S μHE[2] := (hM_int.const_mul Z2).neg
  have hcr_eq : (fun z : E3 ↦ ∫ y in G, deriv (fun r ↦ cZ z y r (gradient dC z)) (ρa z) ∂μHE[2]) =
      fun z ↦ Z2 * ∫ y in G, deriv (fun r ↦ c z y r (gradient dC z)) (ρa z) ∂μHE[2] :=
    funext fun z ↦ by
      simp only [cZ, deriv_const_mul_field, integral_const_mul]
  have hgradν_eq_V (z : E3) (hz : z ∈ V) :
      (∫ y in G, gradient (fun ν ↦ cZ z y (ρa z) ν) (gradient dC z) ∂μHE[2]) =
        Z2 • ∫ y in G, gradient (fun ν ↦ c z y (ρa z) ν) (gradient dC z) ∂μHE[2] := by
    rw [← integral_smul]
    exact setIntegral_congr_fun hG_meas fun y hy ↦ gradient_const_mul (hν_diff z hz y hy)
  have hpt : ∀ x ∈ S, ⟪sharpCortexJumpRHS CβC CγC G cZ dC ρa x, ξ x⟫ =
      fW x + fS x + fJ x + fK x + fL x + fM x := by
    intro x hx
    have hcZ : sharpCouplingIntMembr G cZ dC ρa =
        fun z ↦ Z2 * sharpCouplingIntMembr G c dC ρa z :=
      funext (sharpCouplingIntMembr_const_mul Z2)
    have hgradν_ev : (fun z ↦ ∫ y in G, gradient (fun ν ↦ cZ z y (ρa z) ν) (gradient dC z)
          ∂μHE[2]) =ᶠ[𝓝 x]
        fun z ↦ Z2 • ∫ y in G, gradient (fun ν ↦ c z y (ρa z) ν) (gradient dC z) ∂μHE[2] :=
      Filter.eventually_of_mem (hV_open.mem_nhds (hSV hx)) hgradν_eq_V
    rw [sharpCortexJumpRHS_def, inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left,
      inner_add_left, inner_sub_left, inner_add_left, hcZ, gradient_const_mul (hCM_diff x hx),
      hcr_eq, tangentialGrad_congr_eventuallyEq (EventuallyEq.rfl),
      EuclideanGeometry.tangentialGrad_const_smul Z2 (hdCM_diff x hx),
      tangentialDiv_congr_eventuallyEq hgradν_ev,
      EuclideanGeometry.tangentialDiv_const_smul Z2 (hgradν_diff x hx),
      hgradν_eq_V x (hSV hx)]
    simp only [real_inner_smul_left]
    have hL_comm : ⟪tangentialGrad dC (fun z ↦ ∫ y in G,
          deriv (fun r ↦ c z y r (gradient dC z)) (ρa z) ∂μHE[2]) x, ρa x • ξ x⟫ =
        ρa x * ⟪tangentialGrad dC (fun z ↦ ∫ y in G,
          deriv (fun r ↦ c z y r (gradient dC z)) (ρa z) ∂μHE[2]) x, ξ x⟫ :=
      real_inner_smul_right _ _ _
    have hcr_x : (∫ y in G, deriv (fun r ↦ cZ x y r (gradient dC x)) (ρa x) ∂μHE[2]) =
        Z2 * ∫ y in G, deriv (fun r ↦ c x y r (gradient dC x)) (ρa x) ∂μHE[2] :=
      congrFun hcr_eq x
    dsimp only [fW, fS, fJ, fK, fL, fM]
    rw [hL_comm, hcr_x, real_inner_comm (ξ x) (gradient dC x)]
    ring
  rw [setIntegral_congr_fun hS_meas hpt,
    integral_add (f := fun x ↦ fW x + fS x + fJ x + fK x + fL x) (g := fM)
      ((((hW_int.add hG_int).add hfJ).add hfK).add hfL) hfM,
    integral_add (f := fun x ↦ fW x + fS x + fJ x + fK x) (g := fL)
      (((hW_int.add hG_int).add hfJ).add hfK) hfL,
    integral_add (f := fun x ↦ fW x + fS x + fJ x) (g := fK)
      ((hW_int.add hG_int).add hfJ) hfK,
    integral_add (f := fun x ↦ fW x + fS x) (g := fJ) (hW_int.add hG_int) hfJ,
    integral_add (f := fW) (g := fS) hW_int hG_int]
  have hJ_eq : ∫ x in S, fJ x ∂μHE[2] = Z2 * sharpJumpPairingJ0 G S c dC ρa ξ :=
    (integral_const_mul _ _).trans (congrArg _ (sharpJumpPairingJ0_def G S c dC ρa ξ).symm)
  have hK_eq : ∫ x in S, fK x ∂μHE[2] = Z2 * sharpJumpPairingK0 G S c dC ρa ξ := by
    rw [integral_neg, integral_const_mul, sharpJumpPairingK0_def]; ring
  have hL_eq : ∫ x in S, fL x ∂μHE[2] = Z2 * sharpJumpPairingL0 G S c dC ρa ξ := by
    rw [integral_neg, integral_const_mul, sharpJumpPairingL0_def]; ring
  have hM_eq : ∫ x in S, fM x ∂μHE[2] = Z2 * sharpJumpPairingM0 G S c dC ρa ξ := by
    rw [integral_neg, integral_const_mul, sharpJumpPairingM0_def]; ring
  rw [hJ_eq, hK_eq, hL_eq, hM_eq]
  dsimp only [fW, fS, Z2]; ring

end VariationalJumpFunctionals

/-! ### 2. Variational jump limits and pointwise normal stress-jump recovery -/

section VariationalStressJumps

private lemma integrableOn_levelSet_zero_cont {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) (hcomp : IsCompact (levelSet d 0))
    {f : E3 → ℝ} (hf : ContinuousOn f (levelSet d 0)) :
    IntegrableOn f (levelSet d 0) μHE[2] :=
  integrableOn_levelSet_zero_of_continuousOn hδ hcont hC2 heik hcomp hf

private lemma sharpCouplingIntCortex_continuousOn_and_diff {S U : Set E3} (hS_comp : IsCompact S)
    (hS_fin : μHE[2] S < ⊤) (hU : IsOpen U) {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {dC ρa₀ : E3 → ℝ} (hdC_grad : ContinuousOn (gradient dC) S)
    (hρa_cont : ContinuousOn ρa₀ S) :
    ContinuousOn (sharpCouplingIntCortex S c dC ρa₀) U ∧
      ∀ y ∈ U, DifferentiableAt ℝ (sharpCouplingIntCortex S c dC ρa₀) y := by
  have hgy := (contDiff_partials_of_contDiff_coupling (k := 0) hc).2.1.continuous
  have hmap : ContinuousOn (fun p : E3 × E3 ↦ (p.2, p.1, ρa₀ p.2, gradient dC p.2)) (U ×ˢ S) :=
    continuousOn_snd.prodMk (continuousOn_fst.prodMk
      ((hρa_cont.comp continuousOn_snd mapsTo_snd_prod).prodMk
        (hdC_grad.comp continuousOn_snd mapsTo_snd_prod)))
  have hdiff : ∀ y ∈ U, HasGradientAt (sharpCouplingIntCortex S c dC ρa₀)
      (∫ x in S, gradient (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y ∂μHE[2]) y := fun y hy ↦ by
    rw [show sharpCouplingIntCortex S c dC ρa₀ =
        fun z ↦ ∫ x in S, c x z (ρa₀ x) (gradient dC x) ∂μHE[2] from
      funext (sharpCouplingIntCortex_def S c dC ρa₀)]
    exact hasGradientAt_surfaceIntegral_compact hS_comp hS_fin hU hy
      (F := fun z x ↦ c x z (ρa₀ x) (gradient dC x)) (hc.continuous.comp_continuousOn hmap)
      (fun x _ z _ ↦ (((hc.comp ((contDiff_const (c := x)).prodMk (contDiff_id.prodMk
        (contDiff_const (c := (ρa₀ x, gradient dC x)))))).contDiffAt).differentiableAt
          one_ne_zero))
      (hgy.comp_continuousOn hmap)
  exact ⟨fun y hy ↦ (hdiff y hy).continuousAt.continuousWithinAt,
    fun y hy ↦ (hdiff y hy).differentiableAt⟩

private lemma sharpCouplingIntCortex_grad_continuousOn {S U : Set E3} (hS_comp : IsCompact S)
    (hS_fin : μHE[2] S < ⊤) (hU : IsOpen U) {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {dC ρa₀ : E3 → ℝ} (hdC_grad : ContinuousOn (gradient dC) S)
    (hρa_cont : ContinuousOn ρa₀ S) :
    ContinuousOn (gradient (sharpCouplingIntCortex S c dC ρa₀)) U := by
  have hgy := (contDiff_partials_of_contDiff_coupling (k := 0) hc).2.1.continuous
  have hS_meas := hS_comp.isClosed.measurableSet
  have hmap : ContinuousOn (fun p : E3 × E3 ↦ (p.2, p.1, ρa₀ p.2, gradient dC p.2)) (U ×ˢ S) :=
    continuousOn_snd.prodMk (continuousOn_fst.prodMk
      ((hρa_cont.comp continuousOn_snd mapsTo_snd_prod).prodMk
        (hdC_grad.comp continuousOn_snd mapsTo_snd_prod)))
  have hdiff : ∀ y ∈ U, gradient (sharpCouplingIntCortex S c dC ρa₀) y =
      ∫ x in S, gradient (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y ∂μHE[2] := fun y hy ↦ by
    rw [show sharpCouplingIntCortex S c dC ρa₀ =
        fun z ↦ ∫ x in S, c x z (ρa₀ x) (gradient dC x) ∂μHE[2] from
      funext (sharpCouplingIntCortex_def S c dC ρa₀)]
    exact (hasGradientAt_surfaceIntegral_compact hS_comp hS_fin hU hy
      (F := fun z x ↦ c x z (ρa₀ x) (gradient dC x)) (hc.continuous.comp_continuousOn hmap)
      (fun x _ z _ ↦ (((hc.comp ((contDiff_const (c := x)).prodMk (contDiff_id.prodMk
        (contDiff_const (c := (ρa₀ x, gradient dC x)))))).contDiffAt).differentiableAt
          one_ne_zero))
      (hgy.comp_continuousOn hmap)).gradient
  have hint_c : ContinuousOn (fun y ↦ ∫ x in S, gradient (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y
      ∂μHE[2]) U := by
    intro y₀ hy₀
    rw [Metric.continuousWithinAt_iff]; intro η hη
    by_cases hS0 : μHE[2] S = 0
    · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
      simp [Measure.restrict_eq_zero.mpr hS0, hη]
    · have hS_pos : 0 < (μHE[2] S).toReal := ENNReal.toReal_pos hS0 hS_fin.ne
      obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hy₀)
      have huc := ((isCompact_closedBall y₀ r).prod hS_comp).uniformContinuousOn_of_continuous
        ((hgy.comp_continuousOn hmap).mono (Set.prod_mono_left hr_sub))
      obtain ⟨δu, hδu, hdu⟩ := Metric.uniformContinuousOn_iff.mp huc
        (η / (2 * (μHE[2] S).toReal)) (by positivity)
      have hcb (y : E3) (hy : y ∈ Metric.closedBall y₀ r) : IntegrableOn
          (fun x ↦ gradient (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y) S μHE[2] := by
        have hc_y : ContinuousOn (fun x ↦ gradient (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y) S :=
          (hgy.comp_continuousOn hmap).mono (Set.prod_mono_left hr_sub) |>.comp
            (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hy, hx⟩
        obtain ⟨M, hM⟩ := hS_comp.exists_bound_of_continuousOn hc_y
        exact (integrableOn_const hS_fin.ne (C := max M 0)).mono'
          (hc_y.aestronglyMeasurable hS_meas)
          ((ae_restrict_mem hS_meas).mono fun x hx ↦ (hM x hx).trans (le_max_left _ _))
      refine ⟨min r δu, lt_min hr hδu, fun y hy hdy ↦ ?_⟩
      have hy_cb : y ∈ Metric.closedBall y₀ r :=
        Metric.mem_closedBall.mpr (hdy.le.trans (min_le_left _ _))
      have hy0_cb : y₀ ∈ Metric.closedBall y₀ r := Metric.mem_closedBall_self hr.le
      rw [dist_eq_norm, ← integral_sub (hcb y hy_cb) (hcb y₀ hy0_cb)]
      calc ‖∫ x in S, (gradient (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y -
              gradient (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y₀) ∂μHE[2]‖
          ≤ ∫ x in S, η / (2 * (μHE[2] S).toReal) ∂μHE[2] :=
            (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on
              ((hcb y hy_cb).sub (hcb y₀ hy0_cb)).norm (integrableOn_const hS_fin.ne)
              hS_meas fun x hx ↦ by
                have hlt := hdu (y, x) ⟨hy_cb, hx⟩ (y₀, x) ⟨hy0_cb, hx⟩
                  (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
                      exact hdy.trans_le (min_le_right _ _))
                exact (dist_eq_norm (E := E3) _ _ ▸ hlt).le
        _ = (μHE[2] S).toReal * (η / (2 * (μHE[2] S).toReal)) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ = η / 2 := by field_simp [hS_pos.ne']
        _ < η := half_lt_self hη
  exact hint_c.congr fun y hy ↦ hdiff y hy

private lemma continuousOn_tube_curv_terms {d : E3 → ℝ} {δ₀ : ℝ}
    (hcont : Continuous d) (hC4 : ContDiffOn ℝ 4 d (openTube d δ₀)) :
    ContinuousOn (extMeanCurv d) (openTube d δ₀) ∧
      ContinuousOn (extGaussCurv d) (openTube d δ₀) ∧
      ContinuousOn (surfaceLaplacian d (extMeanCurv d)) (openTube d δ₀) := by
  have hU₀ := isOpen_openTube hcont δ₀
  have hC2 : ContDiffOn ℝ 2 d (openTube d δ₀) := hC4.of_le (by norm_num)
  have hH_c2 : ContDiffOn ℝ 2 (extMeanCurv d) (openTube d δ₀) := by
    rw [show extMeanCurv d = fun x ↦ -(euclideanHessian d x).trace from
      funext (extMeanCurv_def d)]
    have htr (i : Fin 3) : ContDiffOn ℝ 2 (fun x ↦ euclideanHessian d x i i) (openTube d δ₀) :=
      contDiffOn_euclideanHessian_apply hU₀ hC4 i i
    rw [show (fun x ↦ -(euclideanHessian d x).trace) = fun x ↦
        -(euclideanHessian d x 0 0 + euclideanHessian d x 1 1 + euclideanHessian d x 2 2) from
      funext fun x ↦ by simp [Matrix.trace, Fin.sum_univ_three, add_assoc]]
    exact (((htr 0).add (htr 1)).add (htr 2)).neg
  have hgd := contDiffOn_gradient_of_contDiffOn (n := 1) hU₀ (hC4.of_le (by norm_num))
  have hgH := contDiffOn_gradient_of_contDiffOn (n := 1) hU₀ hH_c2
  have htan : ContDiffOn ℝ 1 (tangentialGrad d (extMeanCurv d)) (openTube d δ₀) := by
    rw [show tangentialGrad d (extMeanCurv d) = fun x ↦
        gradient (extMeanCurv d) x - ⟪gradient d x, gradient (extMeanCurv d) x⟫ • gradient d x
      from funext (tangentialGrad_eq_sub d (extMeanCurv d))]
    exact hgH.sub ((hgd.inner ℝ hgH).smul hgd)
  have hdiv : ContinuousOn (surfaceLaplacian d (extMeanCurv d)) (openTube d δ₀) := by
    rw [show surfaceLaplacian d (extMeanCurv d) = fun x ↦
        ∑ i : Fin 3, fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y i) x
          (EuclideanSpace.single i 1) from
      funext fun x ↦ by rw [surfaceLaplacian_def, euclideanDiv_def]]
    have hsum : (fun x ↦ ∑ i : Fin 3, fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y i) x
        (EuclideanSpace.single i 1)) = fun x ↦
        fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y 1) x (EuclideanSpace.single 1 1) +
        fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y 2) x (EuclideanSpace.single 2 1) :=
      funext fun x ↦ by simp [Fin.sum_univ_three, add_assoc]
    have hcomp (i : Fin 3) : ContinuousOn
        (fun x ↦ fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y i) x
          (EuclideanSpace.single i 1)) (openTube d δ₀) :=
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp_contDiffOn
        htan).continuousOn_fderiv_of_isOpen hU₀ le_rfl).clm_apply continuousOn_const
    rw [hsum]; exact ((hcomp 0).add (hcomp 1)).add (hcomp 2)
  exact ⟨hH_c2.continuousOn, continuousOn_extGaussCurv hcont hC2, hdiv⟩

/-- **Variational membrane normal stress-jump limit** (Section 4.2.6, membrane part): combining
`tendsto_inner_stress_lhs_tube`, `tendsto_willmore_force_tube`, `tendsto_gl_force_tube`, and
`tendsto_membrCouplingPairingA_tube` + `tendsto_membrCouplingPairingB_tube` via
`tendsto_nhds_unique` establishes the sharp variational membrane jump balance. -/
theorem tendsto_membr_variational_jump {dM dC : E3 → ℝ} {δM δM₀ δC η βM γM : ℝ}
    (hδM : 0 < δM) (hδM₀ : δM < δM₀) (hδC : 0 < δC)
    (hdM_cont : Continuous dM) (hdM_C4 : ContDiffOn ℝ 4 dM (openTube dM δM₀))
    (hdM_eik : IsEikonalOn dM (openTube dM δM₀)) (hdM_comp : IsCompact (levelSet dM 0))
    (hdC_cont : Continuous dC) (hdC_C2 : ContDiffOn ℝ 2 dC (openTube dC δC))
    (hdC_eik : IsEikonalOn dC (openTube dC δC)) (hdC_comp : IsCompact (levelSet dC 0))
    {p_gC p_M p_aux p_remW p_remG : ℝ → ℝ}
    (hp_gC_meas : Measurable p_gC) (hp_gC_int : Integrable p_gC)
    (hp_M_meas : Measurable p_M) (hp_M_int : Integrable p_M)
    (hp_aux_meas : Measurable p_aux) (hp_aux_int : Integrable p_aux)
    (hp_remW_meas : Measurable p_remW) (hp_remW_int : Integrable p_remW)
    (hp_remG_meas : Measurable p_remG) (hp_remG_int : Integrable p_remG)
    {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {vM_plus vM_minus : E3 → E3} {pM_plus pM_minus : E3 → ℝ}
    {τ dτ : E3 × ℝ → E3} {p_τ : ℝ → ℝ}
    (hdτ_cont : ContinuousOn dτ (openTube dM δM₀ ×ˢ univ))
    (hτ_deriv : ∀ y ∈ levelSet dM 0, ∀ z : ℝ, HasDerivAt (fun s ↦ τ (y, s)) (dτ (y, z)) z)
    (hp_τ_meas : Measurable p_τ) (hp_τ_int : Integrable p_τ)
    (hdτ_le : ∀ y ∈ levelSet dM 0, ∀ z : ℝ, ‖dτ (y, z)‖ ≤ p_τ z)
    (hτ_top : ∀ y ∈ levelSet dM 0, Tendsto (fun z ↦ τ (y, z)) atTop
      (𝓝 (matVecMul (cauchyStress η vM_plus pM_plus y) (gradient dM y))))
    (hτ_bot : ∀ y ∈ levelSet dM 0, Tendsto (fun z ↦ τ (y, z)) atBot
      (𝓝 (matVecMul (cauchyStress η vM_minus pM_minus y) (gradient dM y))))
    {φ ψ ρa rem_gC rem_curvM rem_gradM rem_W rem_G : ℝ → E3 → ℝ} {ρa₀ : E3 → ℝ}
    {q_aux : E3 × ℝ → ℝ}
    (hq_cont : ContinuousOn (fun p : E3 × ℝ ↦
      -(linearizedAllenCahnOp (fun s ↦ q_aux (p.1, s)) p.2) * optimalProfileDeriv p.2)
      (openTube dM δM₀ ×ˢ univ))
    (hq_le : ∀ y ∈ levelSet dM 0, ∀ z : ℝ,
      |-(linearizedAllenCahnOp (fun s ↦ q_aux (y, s)) z) * optimalProfileDeriv z| ≤ p_aux z)
    (hq_int_eq_zero : ∀ y ∈ levelSet dM 0,
      (∀ z : ℝ, DifferentiableAt ℝ (fun s ↦ q_aux (y, s)) z) ∧
        (∀ z : ℝ, DifferentiableAt ℝ (deriv (fun s ↦ q_aux (y, s))) z) ∧
        Integrable (fun z ↦ deriv (deriv (fun s ↦ q_aux (y, s))) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_aux (y, s)) z * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_aux (y, s)) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ q_aux (y, z) * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ q_aux (y, z) * optimalProfileDeriv3 z) ∧
        Integrable (fun z ↦ doubleWellDeriv2 (optimalProfile z) * q_aux (y, z) *
          optimalProfileDeriv z))
    (hgC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      glEnergyDensity ε (ψ ε) x = ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 + rem_gC ε x)
    (hrem_gC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gC ε) (openTube dC δC))
    (hrem_gC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_gC ε x| ≤ C₁ * |p_gC (dC x / ε)| + C₂ * ε)
    (hρa_cont : ∀ᶠ ε in N0, ContinuousOn (ρa ε) (openTube dC δC))
    (hρa_bdd : ∃ R_ρ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC, |ρa ε x| ≤ R_ρ)
    (hρa_lim : ∀ x₀ ∈ levelSet dC 0,
      Tendsto (fun q : ℝ × E3 ↦ ρa q.1 q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (ρa₀ x₀)))
    (hνC_cont : ∀ᶠ ε in N0, ContinuousOn (pfUnitNormal (ψ ε)) (openTube dC δC))
    (hνC_lim : ∀ x₀ ∈ levelSet dC 0,
      Tendsto (fun q : ℝ × E3 ↦ pfUnitNormal (ψ q.1) q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (gradient dC x₀)))
    (hνM_cont : ∀ ε > 0, ContinuousOn (pfUnitNormal (φ ε)) (openTube dM δM))
    (hνM_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ y ∈ openTube dM δM, ‖pfUnitNormal (φ ε) y‖ ≤ Mν)
    (hνM_lim : ∀ y₀ ∈ levelSet dM 0,
      Tendsto (fun r : ℝ × E3 ↦ pfUnitNormal (φ r.1) r.2) (N0 ×ˢ 𝓝 y₀) (𝓝 (gradient dM y₀)))
    (hcurvM_decomp : ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      pfMeanCurv ε (φ ε) y = ε⁻¹ * optimalProfileDeriv (dM y / ε) ^ 2 * extMeanCurv dM y +
        rem_curvM ε y)
    (hrem_curvM_cont : ∀ᶠ ε in N0, ContinuousOn (rem_curvM ε) (openTube dM δM))
    (hrem_curvM_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      |rem_curvM ε y| ≤ C₁ * |p_M (dM y / ε)| + C₂ * ε)
    (hgradM_decomp : ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      ε * ‖gradient (φ ε) y‖ ^ 2 = ε⁻¹ * optimalProfileDeriv (dM y / ε) ^ 2 + rem_gradM ε y)
    (hrem_gradM_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gradM ε) (openTube dM δM))
    (hrem_gradM_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      |rem_gradM ε y| ≤ C₁ * |p_M (dM y / ε)| + C₂ * ε)
    {CW₁ CW₂ CG₁ CG₂ : ℝ}
    (hremW_cont : ∀ᶠ ε in N0, ContinuousOn (rem_W ε) (openTube dM δM))
    (hremW_le : ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      |rem_W ε y| ≤ CW₁ * |p_remW (dM y / ε)| + CW₂ * ε)
    (hremG_cont : ∀ᶠ ε in N0, ContinuousOn (rem_G ε) (openTube dM δM))
    (hremG_le : ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      |rem_G ε y| ≤ CG₁ * |p_remG (dM y / ε)| + CG₂ * ε)
    {ξ : E3 → E3} (hξ : ContinuousOn ξ (closedTube dM δM))
    (hW_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dM δM,
      l2GradWillmore βM ε (φ ε) x * ⟪gradient (φ ε) x, ξ x⟫ =
        βM * ε⁻¹ *
          ((-optimalProfileDeriv (dM x / ε) ^ 2 * surfaceLaplacian dM (extMeanCurv dM) x +
            2 * extMeanCurv dM x *
              deriv (fun s : ℝ ↦
                -(extMeanCurv dM (closestPointMap dM x) ^ 2 -
                  4 * extGaussCurv dM (closestPointMap dM x)) * PhaseField.wangProfile s)
                (dM x / ε) * optimalProfileDeriv (dM x / ε) +
            (optimalProfileDeriv (dM x / ε) ^ 2 *
                (extMeanCurv dM x * (extMeanCurv dM x ^ 2 - 2 * extGaussCurv dM x)) +
              2 * (dM x / ε) * optimalProfileDeriv2 (dM x / ε) * optimalProfileDeriv (dM x / ε) *
                (extMeanCurv dM (closestPointMap dM x) *
                  (extMeanCurv dM (closestPointMap dM x) ^ 2 -
                    2 * extGaussCurv dM (closestPointMap dM x)))) +
            (-2 * optimalProfileDeriv (dM x / ε) ^ 2 *
                (extMeanCurv dM x ^ 3 - 3 * extMeanCurv dM x * extGaussCurv dM x) -
              4 * (dM x / ε) * optimalProfileDeriv2 (dM x / ε) * optimalProfileDeriv (dM x / ε) *
                (extMeanCurv dM (closestPointMap dM x) ^ 3 -
                  3 * extMeanCurv dM (closestPointMap dM x) *
                    extGaussCurv dM (closestPointMap dM x))) -
            linearizedAllenCahnOp (fun s ↦ q_aux (closestPointMap dM x, s)) (dM x / ε) *
              optimalProfileDeriv (dM x / ε)) * ⟪pfUnitNormal (φ ε) x, ξ x⟫) +
          rem_W ε x)
    (hGL_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dM δM,
      l2GradGL γM ε (φ ε) x * ⟪gradient (φ ε) x, ξ x⟫ =
        ε⁻¹ * optimalProfileDeriv (dM x / ε) ^ 2 *
            (γM * extMeanCurv dM x * ⟪pfUnitNormal (φ ε) x, ξ x⟫) +
          rem_G ε x)
    (hmatch : ∀ᶠ ε in N0,
      ε⁻¹ * ∫ x in openTube dM δM, ⟪-dτ (closestPointMap dM x, dM x / ε), ξ x⟫ =
        (∫ x in openTube dM δM, l2GradWillmore βM ε (φ ε) x * ⟪gradient (φ ε) x, ξ x⟫) +
          (∫ x in openTube dM δM, l2GradGL γM ε (φ ε) x * ⟪gradient (φ ε) x, ξ x⟫) +
          membrCouplingPairingA (openTube dM δM) (openTube dC δC) ε c (φ ε) (ψ ε) (ρa ε) ξ +
          membrCouplingPairingB (openTube dM δM) (openTube dC δC) ε c (φ ε) (ψ ε) (ρa ε) ξ) :
    -∫ y in levelSet dM 0,
        ⟪sharpStressJump η dM vM_plus vM_minus pM_plus pM_minus y, ξ y⟫ ∂μHE[2] =
      ∫ y in levelSet dM 0,
        ⟪sharpMembrJumpRHS (βM * PhaseField.surfaceTensionConst / 2)
            (γM * PhaseField.surfaceTensionConst) (levelSet dC 0)
            (fun x y r ν ↦ PhaseField.surfaceTensionConst ^ 2 * c x y r ν) dM dC ρa₀ y,
          ξ y⟫ ∂μHE[2] := by
  have hsubM := (openTube_subset_closedTube dM δM).trans (closedTube_subset_openTube_of_lt hδM₀)
  have hdM_C2 : ContDiffOn ℝ 2 dM (openTube dM δM₀) := hdM_C4.of_le (by norm_num)
  have hdM_C2δ := hdM_C2.mono hsubM
  have hdM_eikδ := hdM_eik.mono hsubM
  have hGM_sub : levelSet dM 0 ⊆ openTube dM δM := levelSet_subset_openTube (abs_zero.trans_lt hδM)
  have hSC_sub : levelSet dC 0 ⊆ openTube dC δC := levelSet_subset_openTube (abs_zero.trans_lt hδC)
  have hUM := isOpen_openTube hdM_cont δM
  have hUC := isOpen_openTube hdC_cont δC
  have hlhs := tendsto_inner_stress_lhs_tube hδM hδM₀ hdM_cont hdM_C2 hdM_eik hdM_comp hdτ_cont
    hτ_deriv hp_τ_meas hp_τ_int hdτ_le hτ_top hτ_bot hξ
  have hW := tendsto_willmore_force_tube hδM hδM₀ hdM_cont hdM_C4 hdM_eik hdM_comp hq_cont
    hp_aux_meas hp_aux_int hq_le hq_int_eq_zero hνM_cont hνM_bdd hνM_lim hp_remW_meas hp_remW_int
    hremW_cont hremW_le hξ hW_decomp
  have hG := tendsto_gl_force_tube hδM hδM₀ hdM_cont hdM_C2 hdM_eik hdM_comp hνM_cont hνM_bdd
    hνM_lim hp_remG_meas hp_remG_int hremG_cont hremG_le hξ hGL_decomp
  have hνM_ev : ∀ᶠ ε in N0, ContinuousOn (pfUnitNormal (φ ε)) (openTube dM δM) :=
    eventually_of_mem self_mem_nhdsWithin hνM_cont
  have hA := tendsto_membrCouplingPairingA_tube hδM hδM₀ hδC hdM_cont hdM_C2 hdM_eik hdM_comp
    hdC_cont hdC_C2 hdC_eik hdC_comp hp_gC_meas hp_gC_int hp_M_meas hp_M_int hξ hgC_decomp
    hrem_gC_cont hrem_gC_bdd hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim hνM_ev hνM_lim hc.continuous
    hcurvM_decomp hrem_curvM_cont hrem_curvM_bdd
  have hB := tendsto_membrCouplingPairingB_tube hδM hδM₀ hδC hdM_cont hdM_C2 hdM_eik hdM_comp
    hdC_cont hdC_C2 hdC_eik hdC_comp hp_gC_meas hp_gC_int hp_M_meas hp_M_int hξ hgC_decomp
    hrem_gC_cont hrem_gC_bdd hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim hνM_ev hνM_lim hc
    hgradM_decomp hrem_gradM_cont hrem_gradM_bdd
  have hrhs := ((hW.add hG).add hA).add hB
  have heq_lim := tendsto_nhds_unique (hlhs.congr' hmatch) hrhs
  have hSC_fin := levelSet_zero_hausdorffMeasure_lt_top hδC hdC_cont hdC_C2 hdC_eik hdC_comp
  have hgdC_c : ContinuousOn (gradient dC) (levelSet dC 0) :=
    ((contDiffOn_gradient_of_contDiffOn (n := 1) hUC hdC_C2).continuousOn).mono hSC_sub
  have hρ₀_c : ContinuousOn ρa₀ (levelSet dC 0) := continuousOn_of_tendsto_prod_nhds hρa_lim
  obtain ⟨hCS_c, hCS_diff⟩ := sharpCouplingIntCortex_continuousOn_and_diff hdC_comp hSC_fin hUM
    hc hgdC_c hρ₀_c
  have hCS_grad_c := sharpCouplingIntCortex_grad_continuousOn hdC_comp hSC_fin hUM hc hgdC_c hρ₀_c
  have hgdM_c : ContinuousOn (gradient dM) (openTube dM δM) :=
    (contDiffOn_gradient_of_contDiffOn (n := 1) hUM hdM_C2δ).continuousOn
  have hξ_S : ContinuousOn ξ (levelSet dM 0) :=
    hξ.mono (hGM_sub.trans (openTube_subset_closedTube dM δM))
  have hHM_c : ContinuousOn (extMeanCurv dM) (levelSet dM 0) :=
    (continuousOn_extMeanCurv hdM_cont hdM_C2δ).mono hGM_sub
  have hKM_c : ContinuousOn (extGaussCurv dM) (levelSet dM 0) :=
    (continuousOn_extGaussCurv hdM_cont hdM_C2δ).mono hGM_sub
  have hlapM_c : ContinuousOn (surfaceLaplacian dM (extMeanCurv dM)) (levelSet dM 0) :=
    (continuousOn_tube_curv_terms hdM_cont hdM_C4).2.2.mono (hGM_sub.trans hsubM)
  have hW_int : IntegrableOn
      (fun y ↦ ⟪sharpWillmoreForce (βM * PhaseField.surfaceTensionConst / 2) dM y, ξ y⟫)
      (levelSet dM 0) μHE[2] := by
    refine integrableOn_levelSet_zero_cont hδM hdM_cont hdM_C2δ hdM_eikδ hdM_comp ?_
    simp only [sharpWillmoreForce_def]
    exact (((continuousOn_const.mul ((continuousOn_const.mul hlapM_c).add
      (hHM_c.mul ((hHM_c.pow 2).sub (continuousOn_const.mul hKM_c))))).smul
      (hgdM_c.mono hGM_sub)).inner hξ_S)
  have hGL_int : IntegrableOn
      (fun y ↦ ⟪sharpSurfaceTensionForce (γM * PhaseField.surfaceTensionConst) dM y, ξ y⟫)
      (levelSet dM 0) μHE[2] := by
    refine integrableOn_levelSet_zero_cont hδM hdM_cont hdM_C2δ hdM_eikδ hdM_comp ?_
    simp only [sharpSurfaceTensionForce_def]
    exact (((continuousOn_const.mul hHM_c).smul (hgdM_c.mono hGM_sub)).inner hξ_S)
  have hI_int : IntegrableOn (fun y ↦ (-⟪gradient (sharpCouplingIntCortex (levelSet dC 0) c dC
      ρa₀) y, gradient dM y⟫ + extMeanCurv dM y * sharpCouplingIntCortex (levelSet dC 0) c dC ρa₀
      y) * ⟪ξ y, gradient dM y⟫) (levelSet dM 0) μHE[2] := by
    refine integrableOn_levelSet_zero_cont hδM hdM_cont hdM_C2δ hdM_eikδ hdM_comp ?_
    exact (((hCS_grad_c.mono hGM_sub).inner (hgdM_c.mono hGM_sub)).neg.add
      (hHM_c.mul (hCS_c.mono hGM_sub))).mul (hξ_S.inner (hgdM_c.mono hGM_sub))
  have hJ_id := integral_sharpMembrJumpRHS_eq (G := levelSet dM 0) (S := levelSet dC 0)
    (isClosed_levelSet hdM_cont 0).measurableSet
    (CβM := βM * PhaseField.surfaceTensionConst / 2)
    (CγM := γM * PhaseField.surfaceTensionConst) hW_int hGL_int
    (fun y hy ↦ hCS_diff y (hGM_sub hy)) hI_int
  have hA_eq : surfaceTensionConst ^ 2 * ∫ y in levelSet dM 0,
        extMeanCurv dM y * sharpCouplingIntCortex (levelSet dC 0) c dC ρa₀ y *
          ⟪gradient dM y, ξ y⟫ ∂μHE[2] +
      -(surfaceTensionConst ^ 2) * ∫ y in levelSet dM 0,
        ⟪gradient (sharpCouplingIntCortex (levelSet dC 0) c dC ρa₀) y, gradient dM y⟫ *
          ⟪gradient dM y, ξ y⟫ ∂μHE[2] =
      surfaceTensionConst ^ 2 * sharpJumpPairingI0 (levelSet dM 0) (levelSet dC 0) c dM dC ρa₀
        ξ := by
    have hi1 : IntegrableOn (fun y ↦ extMeanCurv dM y *
        sharpCouplingIntCortex (levelSet dC 0) c dC ρa₀ y * ⟪gradient dM y, ξ y⟫)
        (levelSet dM 0) μHE[2] :=
      integrableOn_levelSet_zero_cont hδM hdM_cont hdM_C2δ hdM_eikδ hdM_comp
        ((hHM_c.mul (hCS_c.mono hGM_sub)).mul ((hgdM_c.mono hGM_sub).inner hξ_S))
    have hi2 : IntegrableOn (fun y ↦
        ⟪gradient (sharpCouplingIntCortex (levelSet dC 0) c dC ρa₀) y, gradient dM y⟫ *
          ⟪gradient dM y, ξ y⟫) (levelSet dM 0) μHE[2] :=
      integrableOn_levelSet_zero_cont hδM hdM_cont hdM_C2δ hdM_eikδ hdM_comp
        (((hCS_grad_c.mono hGM_sub).inner (hgdM_c.mono hGM_sub)).mul
          ((hgdM_c.mono hGM_sub).inner hξ_S))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul _)
      (hi2.const_mul _), sharpJumpPairingI0_def, ← integral_const_mul]
    exact setIntegral_congr_fun (isClosed_levelSet hdM_cont 0).measurableSet fun y _ ↦ by
      rw [real_inner_comm (ξ y) (gradient dM y)]; ring
  rw [heq_lim, hJ_id]; linarith [hA_eq]

private lemma integrableOn_levelSet_compact_vec {S : Set E3} (hS_comp : IsCompact S)
    (hS_fin : μHE[2] S < ⊤) {V : Type*} [NormedAddCommGroup V]
    {g : E3 → V} (hg : ContinuousOn g S) : IntegrableOn g S μHE[2] := by
  obtain ⟨M, hM⟩ := hS_comp.exists_bound_of_continuousOn hg
  exact (integrableOn_const hS_fin.ne (C := max M 0)).mono'
    (hg.aestronglyMeasurable hS_comp.isClosed.measurableSet)
    ((ae_restrict_mem hS_comp.isClosed.measurableSet).mono fun y hy ↦
      (hM y hy).trans (le_max_left _ _))

private lemma hasFDerivAt_sharpMembrKernel_coord {Φ : E3 → E3 → ℝ → E3 → ℝ}
    (hΦ1 : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ Φ p.1 p.2.1 p.2.2.1 p.2.2.2))
    {G U : Set E3} (hG_comp : IsCompact G) (hG_fin : μHE[2] G < ⊤) (hU : IsOpen U)
    {dC ρa₀ : E3 → ℝ} (hdC_C2 : ContDiffOn ℝ 2 dC U) (hρa₀_C1 : ContDiffOn ℝ 1 ρa₀ U)
    {x₀ : E3} (hx₀ : x₀ ∈ U) :
    HasGradientAt (fun z ↦ ∫ y in G, Φ z y (ρa₀ z) (gradient dC z) ∂μHE[2])
      ((∫ y in G, gradient (fun w ↦ Φ w y (ρa₀ x₀) (gradient dC x₀)) x₀ ∂μHE[2]) +
        (∫ y in G, deriv (fun r ↦ Φ x₀ y r (gradient dC x₀)) (ρa₀ x₀) ∂μHE[2]) •
          gradient ρa₀ x₀ +
        matVecMul (euclideanHessian dC x₀)
          (∫ y in G, gradient (fun ν ↦ Φ x₀ y (ρa₀ x₀) ν) (gradient dC x₀) ∂μHE[2]))
      x₀ ∧
    ContinuousOn (fun z ↦ ∫ y in G, Φ z y (ρa₀ z) (gradient dC z) ∂μHE[2]) U ∧
    ContinuousOn (gradient (fun z ↦ ∫ y in G, Φ z y (ρa₀ z) (gradient dC z) ∂μHE[2])) U := by
  obtain ⟨hgx, _, hcr, hgν⟩ := contDiff_partials_of_contDiff_coupling (k := 0) hΦ1
  have hgdC_C1 := contDiffOn_gradient_of_contDiffOn (n := 1) hU hdC_C2
  have hhess_c : ContinuousOn (euclideanHessian dC) U :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
      have hi : ContDiffOn ℝ 1 (fun z ↦ gradient dC z i) U :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp_contDiffOn hgdC_C1
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous
        |>.comp_continuousOn (hi.continuousOn_fderiv_of_isOpen hU le_rfl)).congr
        fun x _ ↦ euclideanHessian_apply dC x i j
  have hmap : ContinuousOn (fun p : E3 × E3 ↦ (p.1, p.2, ρa₀ p.1, gradient dC p.1)) (U ×ˢ G) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk
      ((hρa₀_C1.continuousOn.comp continuousOn_fst mapsTo_fst_prod).prodMk
        (hgdC_C1.continuousOn.comp continuousOn_fst mapsTo_fst_prod)))
  have hcomp_pt (y z : E3) (hz : z ∈ U) :=
    sharp_composite_gradient_eq (Φ := Φ) (y := y) ((hdC_C2 z hz).contDiffAt (hU.mem_nhds hz))
      (((hρa₀_C1 z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
      (((hΦ1.comp (contDiff_fst.prodMk ((contDiff_const (c := y)).prodMk
        contDiff_snd))).contDiffAt).differentiableAt one_ne_zero)
  have hgrad_sum : ContinuousOn (fun p : E3 × E3 ↦
      gradient (fun w ↦ Φ w p.2 (ρa₀ p.1) (gradient dC p.1)) p.1 +
        deriv (fun r ↦ Φ p.1 p.2 r (gradient dC p.1)) (ρa₀ p.1) • gradient ρa₀ p.1 +
        matVecMul (euclideanHessian dC p.1)
          (gradient (fun ν ↦ Φ p.1 p.2 (ρa₀ p.1) ν) (gradient dC p.1))) (U ×ˢ G) := by
    have hmv : ContinuousOn (fun p : E3 × E3 ↦ matVecMul (euclideanHessian dC p.1)
        (gradient (fun ν ↦ Φ p.1 p.2 (ρa₀ p.1) ν) (gradient dC p.1))) (U ×ˢ G) := by
      have heq : (fun p : E3 × E3 ↦ matVecMul (euclideanHessian dC p.1)
          (gradient (fun ν ↦ Φ p.1 p.2 (ρa₀ p.1) ν) (gradient dC p.1))) = fun p ↦
          ∑ i : Fin 3, (∑ j : Fin 3, euclideanHessian dC p.1 i j *
            gradient (fun ν ↦ Φ p.1 p.2 (ρa₀ p.1) ν) (gradient dC p.1) j) •
              stdBasisVec i := funext fun p ↦ by
        ext k; simp [matVecMul_apply, Finset.sum_apply, stdBasisVec_apply]
      rw [heq]
      refine continuousOn_finsetSum Finset.univ fun i _ ↦ (continuousOn_finsetSum Finset.univ
        fun j _ ↦ ((((continuous_apply j).comp (continuous_apply i)).comp_continuousOn
          (hhess_c.comp continuousOn_fst mapsTo_fst_prod)).mul
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).continuous.comp_continuousOn
            (hgν.continuous.comp_continuousOn hmap)))).smul continuousOn_const
    exact ((hgx.continuous.comp_continuousOn hmap).add ((hcr.continuous.comp_continuousOn hmap).smul
      ((contDiffOn_gradient_of_contDiffOn hU hρa₀_C1).continuousOn.comp continuousOn_fst
        mapsTo_fst_prod))).add hmv
  have hhd_at (z : E3) (hz : z ∈ U) := hasGradientAt_surfaceIntegral_compact hG_comp hG_fin hU hz
    (F := fun z y ↦ Φ z y (ρa₀ z) (gradient dC z)) (hΦ1.continuous.comp_continuousOn hmap)
    (fun y _ w hw ↦ (hcomp_pt y w hw).1) (hgrad_sum.congr fun p hp ↦ (hcomp_pt p.2 p.1 hp.1).2)
  have hG_meas := hG_comp.isClosed.measurableSet
  have hmap0 : ContinuousOn (fun y : E3 ↦ (x₀, y, ρa₀ x₀, gradient dC x₀)) G :=
    continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const)
  let g1 : E3 → E3 := fun y ↦ gradient (fun w ↦ Φ w y (ρa₀ x₀) (gradient dC x₀)) x₀
  let g2 : E3 → E3 := fun y ↦
    deriv (fun r ↦ Φ x₀ y r (gradient dC x₀)) (ρa₀ x₀) • gradient ρa₀ x₀
  let g3 : E3 → E3 := fun y ↦ matVecMul (euclideanHessian dC x₀)
    (gradient (fun ν ↦ Φ x₀ y (ρa₀ x₀) ν) (gradient dC x₀))
  have hi1 := integrableOn_levelSet_compact_vec hG_comp hG_fin
    (hgx.continuous.comp_continuousOn hmap0)
  have hi2 := (integrableOn_levelSet_compact_vec hG_comp hG_fin
    (hcr.continuous.comp_continuousOn hmap0)).smul_const (gradient ρa₀ x₀)
  have hi3v := integrableOn_levelSet_compact_vec hG_comp hG_fin
    (hgν.continuous.comp_continuousOn hmap0)
  have hi3 : IntegrableOn g3 G μHE[2] :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanHessian dC x₀)).integrable_comp hi3v).congr
      ((ae_restrict_mem hG_meas).mono fun _ _ ↦ (matVecMul_def _ _).symm)
  have hgeq : ∫ y in G, gradient (fun w ↦ Φ w y (ρa₀ w) (gradient dC w)) x₀ ∂μHE[2] =
      (∫ y in G, g1 y ∂μHE[2]) + (∫ y in G,
        deriv (fun r ↦ Φ x₀ y r (gradient dC x₀)) (ρa₀ x₀) ∂μHE[2]) • gradient ρa₀ x₀ +
      matVecMul (euclideanHessian dC x₀) (∫ y in G,
        gradient (fun ν ↦ Φ x₀ y (ρa₀ x₀) ν) (gradient dC x₀) ∂μHE[2]) := by
    rw [setIntegral_congr_fun hG_meas fun y _ ↦ (hcomp_pt y x₀ hx₀).2,
      integral_add (f := fun y ↦ g1 y + g2 y) (g := g3) (hi1.add hi2) hi3,
      integral_add (f := g1) (g := g2) hi1 hi2]
    dsimp only [g1, g2, g3]; rw [integral_smul_const]; congr 1
    exact ((setIntegral_congr_fun hG_meas fun _ _ ↦ matVecMul_def _ _).trans
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanHessian dC x₀)).integral_comp_comm hi3v)).trans
      (matVecMul_def _ _).symm
  have hgrad_c : ContinuousOn
      (gradient (fun z ↦ ∫ y in G, Φ z y (ρa₀ z) (gradient dC z) ∂μHE[2])) U := by
    let F_g : E3 → E3 → E3 := fun z y ↦ gradient (fun w ↦ Φ w y (ρa₀ w) (gradient dC w)) z
    have hFg_c : ContinuousOn (fun p : E3 × E3 ↦ F_g p.1 p.2) (U ×ˢ G) :=
      hgrad_sum.congr fun p hp ↦ (hcomp_pt p.2 p.1 hp.1).2
    have hint_c : ContinuousOn (fun z ↦ ∫ y in G, F_g z y ∂μHE[2]) U := by
      intro z₀ hz₀; rw [Metric.continuousWithinAt_iff]; intro η hη
      by_cases hG0 : μHE[2] G = 0
      · exact ⟨1, zero_lt_one, fun z _ _ ↦ by simp [Measure.restrict_eq_zero.mpr hG0, hη]⟩
      · have hG_pos : 0 < (μHE[2] G).toReal := ENNReal.toReal_pos hG0 hG_fin.ne
        obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz₀)
        have huc := ((isCompact_closedBall z₀ r).prod hG_comp).uniformContinuousOn_of_continuous
          (hFg_c.mono (Set.prod_mono_left hr_sub))
        obtain ⟨δu, hδu, hdu⟩ := Metric.uniformContinuousOn_iff.mp huc
          (η / (2 * (μHE[2] G).toReal)) (by positivity)
        have hcb (z : E3) (hz : z ∈ Metric.closedBall z₀ r) : IntegrableOn (F_g z) G μHE[2] :=
          integrableOn_levelSet_compact_vec hG_comp hG_fin
            ((hFg_c.mono (Set.prod_mono_left hr_sub)).comp
              (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hz, hy⟩)
        refine ⟨min r δu, lt_min hr hδu, fun z _ hdz ↦ ?_⟩
        have hz_cb : z ∈ Metric.closedBall z₀ r :=
          Metric.mem_closedBall.mpr (hdz.le.trans (min_le_left _ _))
        have hz0_cb : z₀ ∈ Metric.closedBall z₀ r := Metric.mem_closedBall_self hr.le
        rw [dist_eq_norm, ← integral_sub (hcb z hz_cb) (hcb z₀ hz0_cb)]
        calc ‖∫ y in G, (F_g z y - F_g z₀ y) ∂μHE[2]‖
            ≤ ∫ _ in G, η / (2 * (μHE[2] G).toReal) ∂μHE[2] :=
              (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on
                ((hcb z hz_cb).sub (hcb z₀ hz0_cb)).norm (integrableOn_const hG_fin.ne)
                hG_meas fun y hy ↦ by
                  have hlt := hdu (z, y) ⟨hz_cb, hy⟩ (z₀, y) ⟨hz0_cb, hy⟩
                    (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
                        exact hdz.trans_le (min_le_right _ _))
                  exact (dist_eq_norm (E := E3) _ _ ▸ hlt).le
          _ = η / 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real]; field_simp [hG_pos.ne']
          _ < η := half_lt_self hη
    exact hint_c.congr fun z hz ↦ (hhd_at z hz).gradient
  exact ⟨hgeq ▸ hhd_at x₀ hx₀, fun z hz ↦ (hhd_at z hz).continuousAt.continuousWithinAt, hgrad_c⟩

/-- **Variational cortex normal stress-jump limit** (Section 4.2.6, cortex part): combining
`tendsto_inner_stress_lhs_tube`, `tendsto_willmore_force_tube`, `tendsto_gl_force_tube`, and
`tendsto_cortexCouplingPairingC/D/E_tube` + `tendsto_activeLinkerPairingG/H_tube` via
`tendsto_nhds_unique` establishes the sharp variational cortex jump balance. -/
theorem tendsto_cortex_variational_jump {dM dC : E3 → ℝ} {δM δC δC₀ η βC γC : ℝ}
    (hδM : 0 < δM) (hδC : 0 < δC) (hδC₀ : δC < δC₀)
    (hdM_cont : Continuous dM) (hdM_C2 : ContDiffOn ℝ 2 dM (openTube dM δM))
    (hdM_eik : IsEikonalOn dM (openTube dM δM)) (hdM_comp : IsCompact (levelSet dM 0))
    (hdC_cont : Continuous dC) (hdC_C4 : ContDiffOn ℝ 4 dC (openTube dC δC₀))
    (hdC_eik : IsEikonalOn dC (openTube dC δC₀)) (hdC_comp : IsCompact (levelSet dC 0))
    {p_gM p_C p_aux p_remW p_remG : ℝ → ℝ}
    (hp_gM_meas : Measurable p_gM) (hp_gM_int : Integrable p_gM)
    (hp_C_meas : Measurable p_C) (hp_C_int : Integrable p_C)
    (hp_aux_meas : Measurable p_aux) (hp_aux_int : Integrable p_aux)
    (hp_remW_meas : Measurable p_remW) (hp_remW_int : Integrable p_remW)
    (hp_remG_meas : Measurable p_remG) (hp_remG_int : Integrable p_remG)
    {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : ContDiff ℝ 2 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {vC_plus vC_minus : E3 → E3} {pC_plus pC_minus : E3 → ℝ}
    {τ dτ : E3 × ℝ → E3} {p_τ : ℝ → ℝ}
    (hdτ_cont : ContinuousOn dτ (openTube dC δC₀ ×ˢ univ))
    (hτ_deriv : ∀ x ∈ levelSet dC 0, ∀ z : ℝ, HasDerivAt (fun s ↦ τ (x, s)) (dτ (x, z)) z)
    (hp_τ_meas : Measurable p_τ) (hp_τ_int : Integrable p_τ)
    (hdτ_le : ∀ x ∈ levelSet dC 0, ∀ z : ℝ, ‖dτ (x, z)‖ ≤ p_τ z)
    (hτ_top : ∀ x ∈ levelSet dC 0, Tendsto (fun z ↦ τ (x, z)) atTop
      (𝓝 (matVecMul (cauchyStress η vC_plus pC_plus x) (gradient dC x))))
    (hτ_bot : ∀ x ∈ levelSet dC 0, Tendsto (fun z ↦ τ (x, z)) atBot
      (𝓝 (matVecMul (cauchyStress η vC_minus pC_minus x) (gradient dC x))))
    {φ ψ ρa rem_gM rem_gC rem_curvC rem_gradC rem_W rem_G : ℝ → E3 → ℝ} {ρa₀ : E3 → ℝ}
    {q_aux : E3 × ℝ → ℝ}
    (hq_cont : ContinuousOn (fun p : E3 × ℝ ↦
      -(linearizedAllenCahnOp (fun s ↦ q_aux (p.1, s)) p.2) * optimalProfileDeriv p.2)
      (openTube dC δC₀ ×ˢ univ))
    (hq_le : ∀ x ∈ levelSet dC 0, ∀ z : ℝ,
      |-(linearizedAllenCahnOp (fun s ↦ q_aux (x, s)) z) * optimalProfileDeriv z| ≤ p_aux z)
    (hq_int_eq_zero : ∀ x ∈ levelSet dC 0,
      (∀ z : ℝ, DifferentiableAt ℝ (fun s ↦ q_aux (x, s)) z) ∧
        (∀ z : ℝ, DifferentiableAt ℝ (deriv (fun s ↦ q_aux (x, s))) z) ∧
        Integrable (fun z ↦ deriv (deriv (fun s ↦ q_aux (x, s))) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_aux (x, s)) z * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_aux (x, s)) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ q_aux (x, z) * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ q_aux (x, z) * optimalProfileDeriv3 z) ∧
        Integrable (fun z ↦ doubleWellDeriv2 (optimalProfile z) * q_aux (x, z) *
          optimalProfileDeriv z))
    (hgM_decomp : ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      glEnergyDensity ε (φ ε) y = ε⁻¹ * optimalProfileDeriv (dM y / ε) ^ 2 + rem_gM ε y)
    (hrem_gM_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gM ε) (openTube dM δM))
    (hrem_gM_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      |rem_gM ε y| ≤ C₁ * |p_gM (dM y / ε)| + C₂ * ε)
    (hgC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      glEnergyDensity ε (ψ ε) x = ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 + rem_gC ε x)
    (hrem_gC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gC ε) (openTube dC δC))
    (hrem_gC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_gC ε x| ≤ C₁ * |p_C (dC x / ε)| + C₂ * ε)
    (hψ_reg : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ContDiffAt ℝ 2 (ψ ε) x ∧ gradient (ψ ε) x ≠ 0 ∧ DifferentiableAt ℝ (ρa ε) x)
    (hψ_grad_cont : ∀ᶠ ε in N0, ContinuousOn (gradient (ψ ε)) (openTube dC δC))
    (hρa_cont : ∀ᶠ ε in N0, ContinuousOn (ρa ε) (openTube dC δC))
    (hρa_C1 : ∀ᶠ ε in N0, ContDiffOn ℝ 1 (ρa ε) (openTube dC δC))
    (hρa_bdd : ∃ R_ρ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC, |ρa ε x| ≤ R_ρ)
    (hρa_lim : ∀ x₀ ∈ levelSet dC 0,
      Tendsto (fun q : ℝ × E3 ↦ ρa q.1 q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (ρa₀ x₀)))
    (hρa₀_C1 : ContDiffOn ℝ 1 ρa₀ (openTube dC δC₀))
    (horth : ∀ x ∈ levelSet dC 0, ⟪gradient ρa₀ x, gradient dC x⟫ = 0)
    (hρa_tgrad_bdd : ∃ R_gρ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ‖matVecMul (pfTangentProj (ψ ε) x) (gradient (ρa ε) x)‖ ≤ R_gρ)
    (hρa_tgrad_lim : ∀ x₀ ∈ levelSet dC 0, Tendsto (fun q : ℝ × E3 ↦
      matVecMul (pfTangentProj (ψ q.1) q.2) (gradient (ρa q.1) q.2))
      (N0 ×ˢ 𝓝 x₀) (𝓝 (tangentialGrad dC ρa₀ x₀)))
    (hJν_cont : ∀ᶠ ε in N0, ContinuousOn (ambientJacobianMat (pfUnitNormal (ψ ε))) (openTube dC δC))
    (hJν_bdd : ∃ R_J ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ‖ambientJacobianMat (pfUnitNormal (ψ ε)) x‖ ≤ R_J)
    (hJν_lim : ∀ x₀ ∈ levelSet dC 0, Tendsto (fun q : ℝ × E3 ↦
      ambientJacobianMat (pfUnitNormal (ψ q.1)) q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (euclideanHessian dC x₀)))
    (hrem_ρ : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |ε * ‖gradient (ψ ε) x‖ * ⟪gradient (ρa ε) x, gradient (ψ ε) x⟫| ≤
        C₁ * |p_C (dC x / ε)| + C₂ * ε)
    (hrem_Jν : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ‖(ε * ‖gradient (ψ ε) x‖) •
        matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x) (gradient (ψ ε) x)‖ ≤
        C₁ * |p_C (dC x / ε)| + C₂ * ε)
    (hνC_cont : ∀ ε > 0, ContinuousOn (pfUnitNormal (ψ ε)) (openTube dC δC))
    (hνC_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ x ∈ openTube dC δC, ‖pfUnitNormal (ψ ε) x‖ ≤ Mν)
    (hνC_lim : ∀ x₀ ∈ levelSet dC 0,
      Tendsto (fun q : ℝ × E3 ↦ pfUnitNormal (ψ q.1) q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (gradient dC x₀)))
    (hcurvC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      pfMeanCurv ε (ψ ε) x = ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 * extMeanCurv dC x +
        rem_curvC ε x)
    (hrem_curvC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_curvC ε) (openTube dC δC))
    (hrem_curvC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_curvC ε x| ≤ C₁ * |p_C (dC x / ε)| + C₂ * ε)
    (hgradC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ε * ‖gradient (ψ ε) x‖ ^ 2 = ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 + rem_gradC ε x)
    (hrem_gradC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gradC ε) (openTube dC δC))
    (hrem_gradC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_gradC ε x| ≤ C₁ * |p_C (dC x / ε)| + C₂ * ε)
    {CW₁ CW₂ CG₁ CG₂ : ℝ}
    (hremW_cont : ∀ᶠ ε in N0, ContinuousOn (rem_W ε) (openTube dC δC))
    (hremW_le : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_W ε x| ≤ CW₁ * |p_remW (dC x / ε)| + CW₂ * ε)
    (hremG_cont : ∀ᶠ ε in N0, ContinuousOn (rem_G ε) (openTube dC δC))
    (hremG_le : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_G ε x| ≤ CG₁ * |p_remG (dC x / ε)| + CG₂ * ε)
    {ξ : E3 → E3} (hξ : ContinuousOn ξ (closedTube dC δC))
    (hW_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      l2GradWillmore βC ε (ψ ε) x * ⟪gradient (ψ ε) x, ξ x⟫ =
        βC * ε⁻¹ *
          ((-optimalProfileDeriv (dC x / ε) ^ 2 * surfaceLaplacian dC (extMeanCurv dC) x +
            2 * extMeanCurv dC x *
              deriv (fun s : ℝ ↦
                -(extMeanCurv dC (closestPointMap dC x) ^ 2 -
                  4 * extGaussCurv dC (closestPointMap dC x)) * PhaseField.wangProfile s)
                (dC x / ε) * optimalProfileDeriv (dC x / ε) +
            (optimalProfileDeriv (dC x / ε) ^ 2 *
                (extMeanCurv dC x * (extMeanCurv dC x ^ 2 - 2 * extGaussCurv dC x)) +
              2 * (dC x / ε) * optimalProfileDeriv2 (dC x / ε) * optimalProfileDeriv (dC x / ε) *
                (extMeanCurv dC (closestPointMap dC x) *
                  (extMeanCurv dC (closestPointMap dC x) ^ 2 -
                    2 * extGaussCurv dC (closestPointMap dC x)))) +
            (-2 * optimalProfileDeriv (dC x / ε) ^ 2 *
                (extMeanCurv dC x ^ 3 - 3 * extMeanCurv dC x * extGaussCurv dC x) -
              4 * (dC x / ε) * optimalProfileDeriv2 (dC x / ε) * optimalProfileDeriv (dC x / ε) *
                (extMeanCurv dC (closestPointMap dC x) ^ 3 -
                  3 * extMeanCurv dC (closestPointMap dC x) *
                    extGaussCurv dC (closestPointMap dC x))) -
            linearizedAllenCahnOp (fun s ↦ q_aux (closestPointMap dC x, s)) (dC x / ε) *
              optimalProfileDeriv (dC x / ε)) * ⟪pfUnitNormal (ψ ε) x, ξ x⟫) +
          rem_W ε x)
    (hGL_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      l2GradGL γC ε (ψ ε) x * ⟪gradient (ψ ε) x, ξ x⟫ =
        ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 *
            (γC * extMeanCurv dC x * ⟪pfUnitNormal (ψ ε) x, ξ x⟫) +
          rem_G ε x)
    (hmatch : ∀ᶠ ε in N0,
      ε⁻¹ * ∫ x in openTube dC δC, ⟪-dτ (closestPointMap dC x, dC x / ε), ξ x⟫ =
        (∫ x in openTube dC δC, l2GradWillmore βC ε (ψ ε) x * ⟪gradient (ψ ε) x, ξ x⟫) +
          (∫ x in openTube dC δC, l2GradGL γC ε (ψ ε) x * ⟪gradient (ψ ε) x, ξ x⟫) +
          cortexCouplingPairingC (openTube dC δC) (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) ξ +
          cortexCouplingPairingD (openTube dC δC) (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) ξ +
          cortexCouplingPairingE (openTube dC δC) (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) ξ +
          activeLinkerPairingG (openTube dC δC) (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) ξ +
          activeLinkerPairingH (openTube dC δC) (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) ξ) :
    -∫ x in levelSet dC 0,
        ⟪sharpStressJump η dC vC_plus vC_minus pC_plus pC_minus x, ξ x⟫ ∂μHE[2] =
      ∫ x in levelSet dC 0,
        ⟪sharpCortexJumpRHS (βC * PhaseField.surfaceTensionConst / 2)
            (γC * PhaseField.surfaceTensionConst) (levelSet dM 0)
            (fun x y r ν ↦ PhaseField.surfaceTensionConst ^ 2 * c x y r ν) dC ρa₀ x,
          ξ x⟫ ∂μHE[2] := by
  have hsubC := (openTube_subset_closedTube dC δC).trans (closedTube_subset_openTube_of_lt hδC₀)
  have hdC_C2 : ContDiffOn ℝ 2 dC (openTube dC δC₀) := hdC_C4.of_le (by norm_num)
  have hdC_C2δ := hdC_C2.mono hsubC; have hdC_eikδ := hdC_eik.mono hsubC
  have hGM_sub : levelSet dM 0 ⊆ openTube dM δM := levelSet_subset_openTube (abs_zero.trans_lt hδM)
  have hSC_sub : levelSet dC 0 ⊆ openTube dC δC := levelSet_subset_openTube (abs_zero.trans_lt hδC)
  have hSC_sub₀ := hSC_sub.trans hsubC
  have hUC := isOpen_openTube hdC_cont δC; have hUC₀ := isOpen_openTube hdC_cont δC₀
  have hGM_fin := levelSet_zero_hausdorffMeasure_lt_top hδM hdM_cont hdM_C2 hdM_eik hdM_comp
  have hGM_meas := hdM_comp.isClosed.measurableSet
  have hSC_meas := hdC_comp.isClosed.measurableSet
  have hνC_ev : ∀ᶠ ε in N0, ContinuousOn (pfUnitNormal (ψ ε)) (openTube dC δC) :=
    eventually_of_mem self_mem_nhdsWithin hνC_cont
  have hlhs := tendsto_inner_stress_lhs_tube hδC hδC₀ hdC_cont hdC_C2 hdC_eik hdC_comp hdτ_cont
    hτ_deriv hp_τ_meas hp_τ_int hdτ_le hτ_top hτ_bot hξ
  have hW := tendsto_willmore_force_tube hδC hδC₀ hdC_cont hdC_C4 hdC_eik hdC_comp hq_cont
    hp_aux_meas hp_aux_int hq_le hq_int_eq_zero hνC_cont hνC_bdd hνC_lim hp_remW_meas hp_remW_int
    hremW_cont hremW_le hξ hW_decomp
  have hGL := tendsto_gl_force_tube hδC hδC₀ hdC_cont hdC_C2 hdC_eik hdC_comp hνC_cont hνC_bdd
    hνC_lim hp_remG_meas hp_remG_int hremG_cont hremG_le hξ hGL_decomp
  have hC := tendsto_cortexCouplingPairingC_tube hδM hδC hδC₀ hdM_cont hdM_C2 hdM_eik hdM_comp
    hdC_cont hdC_C2 hdC_eik hdC_comp hp_gM_meas hp_gM_int hp_C_meas hp_C_int hξ hgM_decomp
    hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_ev hνC_lim hc.continuous hcurvC_decomp
    hrem_curvC_cont hrem_curvC_bdd
  have hD := tendsto_cortexCouplingPairingD_tube hδM hδC hδC₀ hdM_cont hdM_C2 hdM_eik hdM_comp
    hdC_cont hdC_C2 hdC_eik hdC_comp hp_gM_meas hp_gM_int hp_C_meas hp_C_int hξ hgM_decomp
    hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_ev hνC_lim (hc.of_le (by norm_num))
    hψ_reg hρa_C1 hρa₀_C1 horth hJν_cont hgradC_decomp hrem_gradC_cont hrem_gradC_bdd hψ_grad_cont
    hrem_ρ hrem_Jν
  have hψ_reg2 : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC, ContDiffAt ℝ 2 (ψ ε) x ∧ gradient (ψ ε) x ≠ 0 :=
    hψ_reg.mono fun _ h x hx ↦ ⟨(h x hx).1, (h x hx).2.1⟩
  have hE := tendsto_cortexCouplingPairingE_tube hδM hδC hδC₀ hdM_cont hdM_C2 hdM_eik hdM_comp
    hdC_cont hdC_C2 hdC_eik hdC_comp hp_gM_meas hp_gM_int hp_C_meas hp_C_int hξ hgM_decomp
    hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_ev hνC_lim hc hψ_reg2 hρa_C1 hρa₀_C1
    hρa_tgrad_bdd hρa_tgrad_lim hJν_cont hJν_bdd hJν_lim hgC_decomp hrem_gC_cont hrem_gC_bdd
    hψ_grad_cont hrem_Jν
  have hG := tendsto_activeLinkerPairingG_tube hδM hδC hδC₀ hdM_cont hdM_C2 hdM_eik hdM_comp
    hdC_cont hdC_C2 hdC_eik hdC_comp hp_gM_meas hp_gM_int hp_C_meas hp_C_int hξ hgM_decomp
    hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_ev hνC_lim (hc.of_le (by norm_num))
    hcurvC_decomp hrem_curvC_cont hrem_curvC_bdd
  have hH := tendsto_activeLinkerPairingH_tube hδM hδC hδC₀ hdM_cont hdM_C2 hdM_eik hdM_comp
    hdC_cont hdC_C2 hdC_eik hdC_comp hp_gM_meas hp_gM_int hp_C_meas hp_C_int hξ hgM_decomp
    hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_ev hνC_lim hc hψ_reg2 hρa_C1 hρa₀_C1
    hρa_tgrad_bdd hρa_tgrad_lim hJν_cont hJν_bdd hJν_lim hgC_decomp hrem_gC_cont hrem_gC_bdd
  have heq_lim := tendsto_nhds_unique (hlhs.congr' hmatch)
    ((((((hW.add hGL).add hC).add hD).add hE).add hG).add hH)
  have hgdC_c : ContinuousOn (gradient dC) (openTube dC δC₀) :=
    (contDiffOn_gradient_of_contDiffOn (n := 1) hUC₀ hdC_C2).continuousOn
  have hgdC_S := hgdC_c.mono hSC_sub₀
  have hξ_S : ContinuousOn ξ (levelSet dC 0) :=
    hξ.mono (hSC_sub.trans (openTube_subset_closedTube dC δC))
  have hHC_c := (continuousOn_extMeanCurv hdC_cont hdC_C2δ).mono hSC_sub
  have hKC_c := (continuousOn_extGaussCurv hdC_cont hdC_C2δ).mono hSC_sub
  have hlapC_c := (continuousOn_tube_curv_terms hdC_cont hdC_C4).2.2.mono hSC_sub₀
  have hW_int : IntegrableOn
      (fun x ↦ ⟪sharpWillmoreForce (βC * PhaseField.surfaceTensionConst / 2) dC x, ξ x⟫)
      (levelSet dC 0) μHE[2] := by
    refine integrableOn_levelSet_zero_cont hδC hdC_cont hdC_C2δ hdC_eikδ hdC_comp ?_
    simp only [sharpWillmoreForce_def]
    exact (((continuousOn_const.mul ((continuousOn_const.mul hlapC_c).add
      (hHC_c.mul ((hHC_c.pow 2).sub (continuousOn_const.mul hKC_c))))).smul hgdC_S).inner hξ_S)
  have hGL_int : IntegrableOn
      (fun x ↦ ⟪sharpSurfaceTensionForce (γC * PhaseField.surfaceTensionConst) dC x, ξ x⟫)
      (levelSet dC 0) μHE[2] := by
    refine integrableOn_levelSet_zero_cont hδC hdC_cont hdC_C2δ hdC_eikδ hdC_comp ?_
    simp only [sharpSurfaceTensionForce_def]
    exact ((continuousOn_const.mul hHC_c).smul hgdC_S).inner hξ_S
  have hc1 : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    hc.of_le (by norm_num)
  obtain ⟨_, _, hcr_1, hgν_1⟩ := contDiff_partials_of_contDiff_coupling (k := 1) hc
  have hcr_1' : ContDiff ℝ 1
      (fun p : E3 × E3 × ℝ × E3 ↦ deriv (fun r ↦ c p.1 p.2.1 r p.2.2.2) p.2.2.1) :=
    hcr_1.of_le (by norm_num)
  have hCM_props (x₀ : E3) (hx₀ : x₀ ∈ levelSet dC 0) :=
    hasFDerivAt_sharpMembrKernel_coord (Φ := c) hc1
      hdM_comp hGM_fin hUC₀ hdC_C2 hρa₀_C1 (hSC_sub₀ hx₀)
  have hdr_props (x₀ : E3) (hx₀ : x₀ ∈ levelSet dC 0) :=
    hasFDerivAt_sharpMembrKernel_coord (Φ := fun x y r ν ↦ deriv (fun s ↦ c x y s ν) r) hcr_1'
      hdM_comp hGM_fin hUC₀ hdC_C2 hρa₀_C1 (hSC_sub₀ hx₀)
  have hW_vec_eq (j : Fin 3) :
      (fun z ↦ (∫ y in levelSet dM 0,
        gradient (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z) ∂μHE[2]) j) =
      fun z ↦ ∫ y in levelSet dM 0,
        gradient (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z) j ∂μHE[2] :=
    funext fun z ↦ by
      let pr := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j
      have hg_c : ContinuousOn (fun y : E3 ↦ gradient (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z))
          (levelSet dM 0) :=
        hgν_1.continuous.comp_continuousOn (continuousOn_const.prodMk (continuousOn_id.prodMk
          (continuousOn_const.prodMk continuousOn_const)))
      simpa only [pr, Function.comp_def, PiLp.proj_apply] using
        (pr.integral_comp_comm (integrableOn_levelSet_compact_vec hdM_comp hGM_fin hg_c)).symm
  have hcj_C1 (j : Fin 3) : ContDiff ℝ 1
      (fun p : E3 × E3 × ℝ × E3 ↦ gradient (fun w ↦ c p.1 p.2.1 p.2.2.1 w) p.2.2.2 j) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).contDiff.comp hgν_1).of_le (by norm_num)
  have hWj_props (j : Fin 3) (x₀ : E3) (hx₀ : x₀ ∈ levelSet dC 0) :=
    hasFDerivAt_sharpMembrKernel_coord (Φ := fun x y r ν ↦ gradient (fun w ↦ c x y r w) ν j)
      (hcj_C1 j) hdM_comp hGM_fin hUC₀ hdC_C2 hρa₀_C1 (hSC_sub₀ hx₀)
  rcases (levelSet dC 0).eq_empty_or_nonempty with h_empty | ⟨x₀, hx₀⟩
  · simp [h_empty]
  · have hCM_c := (hCM_props x₀ hx₀).2.1
    have hCM_gc := (hCM_props x₀ hx₀).2.2
    have hdr_gc := (hdr_props x₀ hx₀).2.2
    have hWj_c (j : Fin 3) := (hWj_props j x₀ hx₀).2.1
    have hWj_gc (j : Fin 3) := (hWj_props j x₀ hx₀).2.2
    have hCM_c' :
        ContinuousOn (sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀) (openTube dC δC₀) := by
      rwa [show sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀ =
          fun z ↦ ∫ y in levelSet dM 0, c z y (ρa₀ z) (gradient dC z) ∂μHE[2] from
        funext (sharpCouplingIntMembr_def _ _ _ _)]
    have hCM_gc' : ContinuousOn
        (gradient (sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀)) (openTube dC δC₀) := by
      have heq : sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀ =
          fun z ↦ ∫ y in levelSet dM 0, c z y (ρa₀ z) (gradient dC z) ∂μHE[2] :=
        funext (sharpCouplingIntMembr_def _ _ _ _)
      rwa [heq]
    have hCM_diff : ∀ x ∈ levelSet dC 0,
        DifferentiableAt ℝ (sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀) x := by
      intro x hx
      rw [show sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀ =
          fun z ↦ ∫ y in levelSet dM 0, c z y (ρa₀ z) (gradient dC z) ∂μHE[2] from
        funext (sharpCouplingIntMembr_def _ _ _ _)]
      exact (hCM_props x hx).1.differentiableAt
    have hdr_diff : ∀ x ∈ levelSet dC 0, DifferentiableAt ℝ
        (fun z ↦ ∫ y in levelSet dM 0, deriv (fun r ↦ c z y r (gradient dC z)) (ρa₀ z) ∂μHE[2])
        x :=
      fun x hx ↦ (hdr_props x hx).1.differentiableAt
    have hν_diff : ∀ z ∈ openTube dC δC₀, ∀ y ∈ levelSet dM 0,
        DifferentiableAt ℝ (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z) := fun z _ y _ ↦
      ((hc.comp ((contDiff_const (c := z)).prodMk ((contDiff_const (c := y)).prodMk
        ((contDiff_const (c := ρa₀ z)).prodMk contDiff_id)))).differentiable (by norm_num) _)
    let W₀ : E3 → E3 := fun z ↦ ∫ y in levelSet dM 0,
      gradient (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z) ∂μHE[2]
    have hW₀_c : ContinuousOn W₀ (openTube dC δC₀) := by
      refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun j ↦ ?_)).congr fun p _ ↦ by ext i; rfl
      simpa only [Function.comp_def, hW_vec_eq j] using hWj_c j
    have hW₀_diff (x : E3) (hx : x ∈ levelSet dC 0) : DifferentiableAt ℝ W₀ x := by
      rw [show W₀ = fun z ↦ ∑ j : Fin 3, (W₀ z j) • stdBasisVec j from
        funext fun z ↦ (sum_smul_stdBasisVec (W₀ z)).symm]
      refine DifferentiableAt.fun_sum fun j _ ↦ ?_
      have hj : DifferentiableAt ℝ (fun z ↦ W₀ z j) x := by
        rw [show (fun z ↦ W₀ z j) = fun z ↦ ∫ y in levelSet dM 0,
            gradient (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z) j ∂μHE[2] from hW_vec_eq j]
        exact (hWj_props j x hx).1.differentiableAt
      exact hj.smul_const (stdBasisVec j)
    have hW₀_div_c : ContinuousOn (tangentialDiv dC W₀) (openTube dC δC₀) := by
      have hev_diff (z : E3) (hz : z ∈ openTube dC δC₀) : DifferentiableAt ℝ W₀ z := by
        rw [show W₀ = fun w ↦ ∑ j : Fin 3, (W₀ w j) • stdBasisVec j from
          funext fun w ↦ (sum_smul_stdBasisVec (W₀ w)).symm]
        refine DifferentiableAt.fun_sum fun j _ ↦ ?_
        have hj : DifferentiableAt ℝ (fun w ↦ W₀ w j) z := by
          rw [show (fun w ↦ W₀ w j) = fun w ↦ ∫ y in levelSet dM 0,
              gradient (fun ν ↦ c w y (ρa₀ w) ν) (gradient dC w) j ∂μHE[2] from hW_vec_eq j]
          exact (hasFDerivAt_sharpMembrKernel_coord
            (Φ := fun x y r ν ↦ gradient (fun w ↦ c x y r w) ν j)
            (hcj_C1 j) hdM_comp hGM_fin hUC₀ hdC_C2 hρa₀_C1 hz).1.differentiableAt
        exact hj.smul_const (stdBasisVec j)
      have hdiv_eq : ∀ z ∈ openTube dC δC₀,
          tangentialDiv dC W₀ z =
            ∑ j : Fin 3, (gradient (fun w ↦ W₀ w j) z j -
              ⟪gradient dC z, gradient (fun w ↦ W₀ w j) z⟫ * gradient dC z j) := by
        intro z hz
        rw [← trace_transpose_ambientJacobianMat_mul_tangentProjMatrix dC (hev_diff z hz)]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          ambientJacobianMat_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmv : matVecMul (tangentProjMatrix dC z) (gradient (fun w ↦ W₀ w j) z) j =
            ∑ i : Fin 3, gradient (fun w ↦ W₀ w j) z i * tangentProjMatrix dC z j i := by
          rw [matVecMul_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [← hmv, ← tangentialGrad_def, tangentialGrad_eq_sub, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]
      have hsum_c : ContinuousOn (fun z ↦ ∑ j : Fin 3, (gradient (fun w ↦ W₀ w j) z j -
          ⟪gradient dC z, gradient (fun w ↦ W₀ w j) z⟫ * gradient dC z j))
          (openTube dC δC₀) := continuousOn_finsetSum Finset.univ fun j _ ↦ by
        have hgj_c : ContinuousOn (gradient (fun w ↦ W₀ w j)) (openTube dC δC₀) := by
          have heq : (fun w ↦ W₀ w j) = fun w ↦ ∫ y in levelSet dM 0,
              gradient (fun ν ↦ c w y (ρa₀ w) ν) (gradient dC w) j ∂μHE[2] := by
            ext w; exact congrFun (hW_vec_eq j) w
          rw [heq]
          exact hWj_gc j
        exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).continuous.comp_continuousOn hgj_c).sub
          ((ContinuousOn.inner (𝕜 := ℝ) hgdC_c hgj_c).mul
            ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).continuous.comp_continuousOn hgdC_c))
      exact hsum_c.congr fun z hz ↦ hdiv_eq z hz
    have hdr_c : ContinuousOn (fun x ↦ ∫ y in levelSet dM 0,
        deriv (fun r ↦ c x y r (gradient dC x)) (ρa₀ x) ∂μHE[2]) (openTube dC δC₀) :=
      (hdr_props x₀ hx₀).2.1
    have htan_dr_c : ContinuousOn (tangentialGrad dC (fun z ↦ ∫ y in levelSet dM 0,
        deriv (fun r ↦ c z y r (gradient dC z)) (ρa₀ z) ∂μHE[2])) (openTube dC δC₀) := by
      let dr : E3 → ℝ := fun z ↦ ∫ y in levelSet dM 0,
        deriv (fun s ↦ c z y s (gradient dC z)) (ρa₀ z) ∂μHE[2]
      exact (hdr_gc.sub ((ContinuousOn.inner (𝕜 := ℝ) hgdC_c hdr_gc).smul hgdC_c)).congr
        fun z _ ↦ tangentialGrad_eq_sub dC dr z
    have hJ_int : IntegrableOn (fun x ↦
        (-⟪gradient (sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀) x, gradient dC x⟫ +
          extMeanCurv dC x * sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀ x) *
        ⟪ξ x, gradient dC x⟫) (levelSet dC 0) μHE[2] :=
      integrableOn_levelSet_zero_cont hδC hdC_cont hdC_C2δ hdC_eikδ hdC_comp
        ((((hCM_gc'.mono hSC_sub₀).inner hgdC_S).neg.add (hHC_c.mul (hCM_c'.mono hSC_sub₀))).mul
          (hξ_S.inner hgdC_S))
    have hK_int : IntegrableOn (fun x ↦ (∫ y in levelSet dM 0,
        deriv (fun r ↦ c x y r (gradient dC x)) (ρa₀ x) ∂μHE[2]) * extMeanCurv dC x * ρa₀ x *
        ⟪ξ x, gradient dC x⟫) (levelSet dC 0) μHE[2] :=
      integrableOn_levelSet_zero_cont hδC hdC_cont hdC_C2δ hdC_eikδ hdC_comp
        ((((hdr_c.mono hSC_sub₀).mul hHC_c).mul (hρa₀_C1.continuousOn.mono hSC_sub₀)).mul
          (hξ_S.inner hgdC_S))
    have hL_int : IntegrableOn (fun x ↦ ⟪tangentialGrad dC (fun z ↦ ∫ y in levelSet dM 0,
        deriv (fun r ↦ c z y r (gradient dC z)) (ρa₀ z) ∂μHE[2]) x, ρa₀ x • ξ x⟫)
        (levelSet dC 0) μHE[2] :=
      integrableOn_levelSet_zero_cont hδC hdC_cont hdC_C2δ hdC_eikδ hdC_comp
        ((htan_dr_c.mono hSC_sub₀).inner ((hρa₀_C1.continuousOn.mono hSC_sub₀).smul hξ_S))
    have hM_int : IntegrableOn (fun x ↦ (tangentialDiv dC W₀ x + extMeanCurv dC x *
        ⟪W₀ x, gradient dC x⟫) * ⟪ξ x, gradient dC x⟫) (levelSet dC 0) μHE[2] :=
      integrableOn_levelSet_zero_cont hδC hdC_cont hdC_C2δ hdC_eikδ hdC_comp
        (((hW₀_div_c.mono hSC_sub₀).add (hHC_c.mul ((hW₀_c.mono hSC_sub₀).inner hgdC_S))).mul
          (hξ_S.inner hgdC_S))
    have hR_id := integral_sharpCortexJumpRHS_eq (G := levelSet dM 0) (S := levelSet dC 0)
      (V := openTube dC δC₀) hSC_meas hGM_meas hUC₀ hSC_sub₀
      (CβC := βC * PhaseField.surfaceTensionConst / 2)
      (CγC := γC * PhaseField.surfaceTensionConst) hW_int hGL_int hCM_diff hdr_diff hν_diff
      hW₀_diff hJ_int hK_int hL_int hM_int
    have hC_eq : surfaceTensionConst ^ 2 * ∫ x in levelSet dC 0,
          extMeanCurv dC x * sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀ x *
            ⟪gradient dC x, ξ x⟫ ∂μHE[2] +
        -(surfaceTensionConst ^ 2) * ∫ x in levelSet dC 0,
          ⟪gradient (sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀) x, gradient dC x⟫ *
            ⟪gradient dC x, ξ x⟫ ∂μHE[2] =
        surfaceTensionConst ^ 2 *
          sharpJumpPairingJ0 (levelSet dM 0) (levelSet dC 0) c dC ρa₀ ξ := by
      have hi1 : IntegrableOn (fun x ↦ extMeanCurv dC x *
          sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀ x * ⟪gradient dC x, ξ x⟫)
          (levelSet dC 0) μHE[2] :=
        integrableOn_levelSet_zero_cont hδC hdC_cont hdC_C2δ hdC_eikδ hdC_comp
          ((hHC_c.mul (hCM_c'.mono hSC_sub₀)).mul (hgdC_S.inner hξ_S))
      have hi2 : IntegrableOn (fun x ↦
          ⟪gradient (sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀) x, gradient dC x⟫ *
            ⟪gradient dC x, ξ x⟫) (levelSet dC 0) μHE[2] :=
        integrableOn_levelSet_zero_cont hδC hdC_cont hdC_C2δ hdC_eikδ hdC_comp
          (((hCM_gc'.mono hSC_sub₀).inner hgdC_S).mul (hgdC_S.inner hξ_S))
      rw [← integral_const_mul (surfaceTensionConst ^ 2),
        ← integral_const_mul (-(surfaceTensionConst ^ 2)),
        ← integral_add (hi1.const_mul (surfaceTensionConst ^ 2))
          (hi2.const_mul (-(surfaceTensionConst ^ 2))),
        sharpJumpPairingJ0_def, ← integral_const_mul]
      exact setIntegral_congr_fun hSC_meas fun x _ ↦ by
        rw [real_inner_comm (ξ x) (gradient dC x)]; ring
    have hKLME_eq :
        (-(surfaceTensionConst ^ 2) * ∫ x in levelSet dC 0,
            (tangentialDiv dC W₀ x + extMeanCurv dC x * ⟪W₀ x, gradient dC x⟫) *
              ⟪gradient dC x, ξ x⟫ ∂μHE[2] +
          (-(surfaceTensionConst ^ 2) * ∫ x in levelSet dC 0,
            (∫ y in levelSet dM 0, deriv (fun r ↦ c x y r (gradient dC x)) (ρa₀ x) ∂μHE[2]) *
              extMeanCurv dC x * ρa₀ x * ⟪gradient dC x, ξ x⟫ ∂μHE[2] +
          -(surfaceTensionConst ^ 2) * ∫ x in levelSet dC 0,
            ρa₀ x * ⟪tangentialGrad dC (fun z ↦ ∫ y in levelSet dM 0,
              deriv (fun r ↦ c z y r (gradient dC z)) (ρa₀ z) ∂μHE[2]) x, ξ x⟫ ∂μHE[2])) =
          surfaceTensionConst ^ 2 * (sharpJumpPairingK0 (levelSet dM 0) (levelSet dC 0) c dC ρa₀ ξ +
            sharpJumpPairingL0 (levelSet dM 0) (levelSet dC 0) c dC ρa₀ ξ +
            sharpJumpPairingM0 (levelSet dM 0) (levelSet dC 0) c dC ρa₀ ξ) := by
      have hK' : -(surfaceTensionConst ^ 2) * ∫ x in levelSet dC 0,
            (∫ y in levelSet dM 0, deriv (fun r ↦ c x y r (gradient dC x)) (ρa₀ x) ∂μHE[2]) *
              extMeanCurv dC x * ρa₀ x * ⟪gradient dC x, ξ x⟫ ∂μHE[2] =
          surfaceTensionConst ^ 2 *
            sharpJumpPairingK0 (levelSet dM 0) (levelSet dC 0) c dC ρa₀ ξ := by
        rw [sharpJumpPairingK0_def, mul_neg, neg_mul]
        congr 2
        exact setIntegral_congr_fun hSC_meas fun x _ ↦ by
          rw [real_inner_comm (ξ x) (gradient dC x)]
      have hL' : -(surfaceTensionConst ^ 2) * ∫ x in levelSet dC 0,
            ρa₀ x * ⟪tangentialGrad dC (fun z ↦ ∫ y in levelSet dM 0,
              deriv (fun r ↦ c z y r (gradient dC z)) (ρa₀ z) ∂μHE[2]) x, ξ x⟫ ∂μHE[2] =
          surfaceTensionConst ^ 2 *
            sharpJumpPairingL0 (levelSet dM 0) (levelSet dC 0) c dC ρa₀ ξ := by
        rw [sharpJumpPairingL0_def, mul_neg, neg_mul]
        congr 2
        exact setIntegral_congr_fun hSC_meas fun x _ ↦ by
          rw [real_inner_smul_right]
      have hM' : -(surfaceTensionConst ^ 2) * ∫ x in levelSet dC 0,
            (tangentialDiv dC W₀ x + extMeanCurv dC x * ⟪W₀ x, gradient dC x⟫) *
              ⟪gradient dC x, ξ x⟫ ∂μHE[2] =
          surfaceTensionConst ^ 2 *
            sharpJumpPairingM0 (levelSet dM 0) (levelSet dC 0) c dC ρa₀ ξ := by
        rw [sharpJumpPairingM0_def, mul_neg, neg_mul]
        congr 2
        exact setIntegral_congr_fun hSC_meas fun x _ ↦ by
          rw [real_inner_comm (ξ x) (gradient dC x)]
      rw [hK', hL', hM']; ring
    rw [heq_lim, hR_id]; linarith [hC_eq, hKLME_eq]

private lemma levelSet_inter_ball_hausdorffMeasure_pos {d : E3 → ℝ} {δ r : ℝ} (hδ : 0 < δ)
    (hr : 0 < r) (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) (hcomp : IsCompact (levelSet d 0))
    {y₀ : E3} (hy₀ : y₀ ∈ levelSet d 0) :
    0 < μHE[2] (levelSet d 0 ∩ Metric.ball y₀ r) := by
  have hU := isOpen_openTube hcont δ
  have hy₀_tube : y₀ ∈ openTube d δ := levelSet_subset_openTube (abs_zero.trans_lt hδ) hy₀
  have hcp_c : ContinuousOn (closestPointMap d) (openTube d δ) :=
    (contDiffOn_closestPointMap (n := 1) hU hC2).continuousOn
  have hcp_at : ContinuousAt (closestPointMap d) y₀ := hcp_c.continuousAt (hU.mem_nhds hy₀_tube)
  have hcp_y₀ : closestPointMap d y₀ = y₀ := closestPointMap_of_mem_levelSet_zero hy₀
  rw [ContinuousAt, hcp_y₀] at hcp_at
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (Filter.inter_mem (hU.mem_nhds hy₀_tube) (hcp_at (Metric.ball_mem_nhds y₀ hr)))
  let s : Set E3 := Metric.ball y₀ r₁
  have hs_sub : s ⊆ openTube d δ := fun x hx ↦ (hr₁_sub hx).1
  have hs_vol : 0 < volume s := Metric.measure_ball_pos volume y₀ hr₁
  by_contra hle
  have h0 : μHE[2] (levelSet d 0 ∩ Metric.ball y₀ r) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hco := lintegral_tubular_coarea heik Metric.isOpen_ball.measurableSet hs_sub
    (measurable_const : Measurable (fun _ : E3 ↦ (1 : ℝ≥0∞)))
  rw [setLIntegral_one] at hco
  have hzero_fiber : ∀ u ∈ Ioo (-δ) δ, ∫⁻ _ in s ∩ levelSet d u, 1 ∂μHE[2] = 0 := by
    intro u hu
    have hlev_eq : ∫⁻ y in levelSet d u, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂μHE[2] =
        ∫⁻ x in levelSet d 0,
          ENNReal.ofReal (1 - u * extMeanCurv d x + u ^ 2 * extGaussCurv d x) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (levelShiftMap d u x) ∂μHE[2] :=
      lintegral_levelSet_eq_lintegral_levelSet_zero_mul_shiftDet hcont hC2 heik hcomp
        (abs_lt.mpr hu) (s.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    have hL : ∫⁻ y in levelSet d u, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂μHE[2] =
        μHE[2] (s ∩ levelSet d u) := by
      rw [setLIntegral_indicator (s := s) (t := levelSet d u) Metric.isOpen_ball.measurableSet
        (fun _ ↦ (1 : ℝ≥0∞)), setLIntegral_one]
    have hR : ∫⁻ x in levelSet d 0,
        ENNReal.ofReal (1 - u * extMeanCurv d x + u ^ 2 * extGaussCurv d x) *
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (levelShiftMap d u x) ∂μHE[2] = 0 := by
      refine le_antisymm ?_ bot_le
      have hsub_ind : ∀ x ∈ levelSet d 0,
          ENNReal.ofReal (1 - u * extMeanCurv d x + u ^ 2 * extGaussCurv d x) *
            s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (levelShiftMap d u x) ≤
          (Metric.ball y₀ r).indicator
            (fun x ↦ ENNReal.ofReal (1 - u * extMeanCurv d x + u ^ 2 * extGaussCurv d x)) x := by
        intro x hx
        by_cases hsh : levelShiftMap d u x ∈ s
        · have hmem : x ∈ Metric.ball y₀ r := by
            have hcp : closestPointMap d (levelShiftMap d u x) ∈ Metric.ball y₀ r :=
              (hr₁_sub hsh).2
            have hlev := levelShiftMap_mem_levelSet hcont hC2 heik (abs_lt.mpr hu) hx
            rwa [closestPointMap_eq_levelRetractMap_of_mem_levelSet hlev,
              levelRetractMap_levelShiftMap hcont hC2 heik (abs_lt.mpr hu) hx] at hcp
          rw [indicator_of_mem hsh, indicator_of_mem hmem, mul_one]
        · rw [indicator_of_notMem hsh, mul_zero]; exact bot_le
      calc ∫⁻ x in levelSet d 0,
            ENNReal.ofReal (1 - u * extMeanCurv d x + u ^ 2 * extGaussCurv d x) *
            s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (levelShiftMap d u x) ∂μHE[2]
          ≤ ∫⁻ x in levelSet d 0, (Metric.ball y₀ r).indicator
              (fun x ↦ ENNReal.ofReal (1 - u * extMeanCurv d x + u ^ 2 * extGaussCurv d x))
              x ∂μHE[2] :=
            setLIntegral_mono' (isClosed_levelSet hcont 0).measurableSet hsub_ind
        _ = ∫⁻ x in Metric.ball y₀ r ∩ levelSet d 0,
              ENNReal.ofReal (1 - u * extMeanCurv d x + u ^ 2 * extGaussCurv d x) ∂μHE[2] :=
            setLIntegral_indicator (s := Metric.ball y₀ r) (t := levelSet d 0)
              Metric.isOpen_ball.measurableSet _
        _ = 0 := by rw [inter_comm, Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
    rw [setLIntegral_one, ← hL, hlev_eq, hR]
  have hvol0 : volume s = 0 := by
    rw [hco, setLIntegral_congr_fun measurableSet_Ioo hzero_fiber, lintegral_zero]
  exact hs_vol.ne' hvol0

/-- **Pointwise fundamental lemma of the calculus of variations on $\{d = 0\}$**: if $F$ and $G$
are continuous on `levelSet d 0` and $\int_{\{d=0\}} \langle F, \xi \rangle\,d\mathcal{H}^2 =
\int_{\{d=0\}} \langle G, \xi \rangle\,d\mathcal{H}^2$ for every $\xi$ continuous on
`closedTube d δ`, then $F(y_0) = G(y_0)$ for every $y_0 \in \{d = 0\}$. -/
theorem pointwise_eq_of_variational_pairing_levelSet {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) (hcomp : IsCompact (levelSet d 0))
    {F G : E3 → E3} (hF : ContinuousOn F (levelSet d 0)) (hG : ContinuousOn G (levelSet d 0))
    (hpair : ∀ ξ : E3 → E3, ContinuousOn ξ (closedTube d δ) →
      ∫ y in levelSet d 0, ⟪F y, ξ y⟫ ∂μHE[2] = ∫ y in levelSet d 0, ⟪G y, ξ y⟫ ∂μHE[2])
    {y₀ : E3} (hy₀ : y₀ ∈ levelSet d 0) : F y₀ = G y₀ := by
  by_contra hne
  let w : E3 := F y₀ - G y₀
  have hw_pos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
  have hw_self : ⟪F y₀ - G y₀, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  obtain ⟨r, hr, hr_ball⟩ := Metric.continuousWithinAt_iff.mp ((hF.sub hG) y₀ hy₀)
    (‖w‖ / 2) (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  let χ : E3 → ℝ := fun y ↦ max (0 : ℝ) (1 - ‖y - y₀‖ / (r / 2))
  let ξ : E3 → E3 := fun y ↦ χ y • w
  have hξ_cont : Continuous ξ :=
    (continuous_const.max (continuous_const.sub
      (((continuous_id.sub continuous_const).norm).div_const (r / 2)))).smul continuous_const
  have hint_F : IntegrableOn (fun y ↦ ⟪F y, ξ y⟫) (levelSet d 0) μHE[2] :=
    integrableOn_levelSet_zero_cont hδ hcont hC2 heik hcomp (hF.inner hξ_cont.continuousOn)
  have hint_G : IntegrableOn (fun y ↦ ⟪G y, ξ y⟫) (levelSet d 0) μHE[2] :=
    integrableOn_levelSet_zero_cont hδ hcont hC2 heik hcomp (hG.inner hξ_cont.continuousOn)
  have hzero_int : ∫ y in levelSet d 0, ⟪F y - G y, ξ y⟫ ∂μHE[2] = 0 := by
    rw [show (fun y ↦ ⟪F y - G y, ξ y⟫) = fun y ↦ ⟪F y, ξ y⟫ - ⟪G y, ξ y⟫ from
        funext fun _ ↦ inner_sub_left _ _ _,
      integral_sub hint_F hint_G, hpair ξ hξ_cont.continuousOn, sub_self]
  have hnonneg (y : E3) (hy : y ∈ levelSet d 0) : 0 ≤ ⟪F y - G y, ξ y⟫ := by
    rw [show ⟪F y - G y, ξ y⟫ = χ y * ⟪F y - G y, w⟫ from real_inner_smul_right _ _ _]
    by_cases hχ : χ y = 0
    · rw [hχ, zero_mul]
    · have hy_r2 : ‖y - y₀‖ < r / 2 := by
        by_contra hge; push Not at hge
        have hle : 1 - ‖y - y₀‖ / (r / 2) ≤ 0 := sub_nonpos.mpr
          ((one_le_div (half_pos hr)).mpr hge)
        exact hχ (max_eq_left hle)
      have hy_dist : dist y y₀ < r := by
        rw [dist_eq_norm]; exact hy_r2.trans (half_lt_self hr)
      have hdiff_lt : ‖(F y - G y) - w‖ < ‖w‖ / 2 := by
        simpa [dist_eq_norm, w] using hr_ball hy hy_dist
      have hge_half : ‖w‖ ^ 2 / 2 ≤ ⟪F y - G y, w⟫ := by
        have hin := abs_real_inner_le_norm ((F y - G y) - w) w
        rw [inner_sub_left, hw_self] at hin
        have h1 : ‖w‖ ^ 2 - ⟪F y - G y, w⟫ ≤ ‖(F y - G y) - w‖ * ‖w‖ :=
          (le_abs_self _).trans (by simpa [abs_sub_comm] using hin)
        have h2 : ‖(F y - G y) - w‖ * ‖w‖ ≤ (‖w‖ / 2) * ‖w‖ :=
          mul_le_mul_of_nonneg_right hdiff_lt.le (norm_nonneg _)
        linarith [show (‖w‖ / 2) * ‖w‖ = ‖w‖ ^ 2 / 2 by ring]
      exact mul_nonneg (le_max_left _ _) (by linarith)
  have hsmall_lb : ∫ y in levelSet d 0 ∩ Metric.ball y₀ (r / 4),
      (1 / 2 : ℝ) * (‖w‖ ^ 2 / 2) ∂μHE[2] ≤ ∫ y in levelSet d 0, ⟪F y - G y, ξ y⟫ ∂μHE[2] := by
    have hS_meas := (isClosed_levelSet hcont 0).measurableSet
    have hB_meas : MeasurableSet (levelSet d 0 ∩ Metric.ball y₀ (r / 4)) :=
      hS_meas.inter Metric.isOpen_ball.measurableSet
    have hfin := levelSet_zero_hausdorffMeasure_lt_top hδ hcont hC2 heik hcomp
    have hsub_int : IntegrableOn (fun y ↦ ⟪F y - G y, ξ y⟫)
        (levelSet d 0 ∩ Metric.ball y₀ (r / 4)) μHE[2] :=
      (hint_F.sub hint_G |>.congr_fun (fun _ _ ↦ (inner_sub_left _ _ _).symm) hS_meas).mono_set
        inter_subset_left
    have hconst_int : IntegrableOn (fun _ : E3 ↦ (1 / 2 : ℝ) * (‖w‖ ^ 2 / 2))
        (levelSet d 0 ∩ Metric.ball y₀ (r / 4)) μHE[2] :=
      integrableOn_const (lt_of_le_of_lt (measure_mono inter_subset_left) hfin).ne
    have h1 := setIntegral_mono_on hconst_int hsub_int hB_meas fun y hy ↦ by
      have hy_r4 : ‖y - y₀‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy.2
      have hy_r2 : ‖y - y₀‖ < r / 2 := hy_r4.trans (by linarith)
      have hy_dist : dist y y₀ < r := (dist_eq_norm y y₀ ▸ hy_r2).trans (half_lt_self hr)
      have hdiff_lt : ‖(F y - G y) - w‖ < ‖w‖ / 2 := by
        simpa [dist_eq_norm, w] using hr_ball hy.1 hy_dist
      have hge_half : ‖w‖ ^ 2 / 2 ≤ ⟪F y - G y, w⟫ := by
        have hin := abs_real_inner_le_norm ((F y - G y) - w) w
        rw [inner_sub_left, hw_self] at hin
        have hb1 : ‖w‖ ^ 2 - ⟪F y - G y, w⟫ ≤ ‖(F y - G y) - w‖ * ‖w‖ :=
          (le_abs_self _).trans (by simpa [abs_sub_comm] using hin)
        have hb2 : ‖(F y - G y) - w‖ * ‖w‖ ≤ (‖w‖ / 2) * ‖w‖ :=
          mul_le_mul_of_nonneg_right hdiff_lt.le (norm_nonneg _)
        linarith [show (‖w‖ / 2) * ‖w‖ = ‖w‖ ^ 2 / 2 by ring]
      have hχ_ge : (1 / 2 : ℝ) ≤ χ y := by
        have hdiv : ‖y - y₀‖ / (r / 2) ≤ 1 / 2 :=
          (div_le_div_iff₀ (half_pos hr) zero_lt_two).mpr (by linarith)
        exact le_trans (by linarith) (le_max_right _ _)
      rw [real_inner_smul_right]
      exact mul_le_mul hχ_ge hge_half (by positivity) (le_max_left _ _)
    have h2 : ∫ y in levelSet d 0 ∩ Metric.ball y₀ (r / 4), ⟪F y - G y, ξ y⟫ ∂μHE[2] ≤
        ∫ y in levelSet d 0, ⟪F y - G y, ξ y⟫ ∂μHE[2] :=
      setIntegral_mono_set (hint_F.sub hint_G |>.congr_fun
        (fun _ _ ↦ (inner_sub_left _ _ _).symm) hS_meas)
        ((ae_restrict_mem hS_meas).mono fun y hy ↦ hnonneg y hy) inter_subset_left.eventuallySubset
    exact h1.trans h2
  have hpos_B : 0 < (μHE[2] (levelSet d 0 ∩ Metric.ball y₀ (r / 4))).toReal :=
    ENNReal.toReal_pos (levelSet_inter_ball_hausdorffMeasure_pos hδ (by positivity) hcont hC2 heik
      hcomp hy₀).ne' (lt_of_le_of_lt (measure_mono inter_subset_left)
      (levelSet_zero_hausdorffMeasure_lt_top hδ hcont hC2 heik hcomp)).ne
  rw [setIntegral_const, smul_eq_mul, Measure.real, hzero_int] at hsmall_lb
  nlinarith [mul_pos hpos_B (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hw_pos))]

/-- Erratum witness (L7835, L7861, L8593, L8620–8625): because $Z = \int_\mathbb{R} (q')^2 > 0$,
both $\frac{3}{2}Z^2$ and $(\frac{3}{2}Z)^2$ strictly differ from the true uniform sharp coupling
prefactor $Z^2$. -/
theorem erratum_coupling_jump_prefactor_counterexample :
    PhaseField.surfaceTensionConst ^ 2 ≠ (3 / 2 : ℝ) * PhaseField.surfaceTensionConst ^ 2 ∧
    PhaseField.surfaceTensionConst ^ 2 ≠ ((3 / 2 : ℝ) * PhaseField.surfaceTensionConst) ^ 2 := by
  have hZ : 0 < PhaseField.surfaceTensionConst := PhaseField.surfaceTensionConst_pos
  constructor <;> intro heq <;> nlinarith [sq_pos_of_pos hZ]

end VariationalStressJumps

end Papers.arxiv_2302_04612
