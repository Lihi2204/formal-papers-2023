module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bhoriya, Biswarup Biswas, Harish
   Kumar, Praveen Chandrashekhar, "Entropy Stable Discontinuous Galerkin Schemes for Two-Fluid
   Relativistic Plasma Flow Equations", arXiv:2310.09566, https://arxiv.org/abs/2310.09566v1, DOI:
   https://doi.org/10.1007/s10915-023-02387-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.StrictlyHyperbolic
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import Papers.arxiv_2310_09566.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Entropy Definitions, Fréchet Calculus, and Compatibility (`arXiv:2310.09566`)

Defines the thermodynamic and mathematical entropies, entropy fluxes, entropy variables, and Tadmor
entropy potentials for the fluid, Maxwell, and 18-component two-fluid relativistic plasma systems,
and proves Fréchet differentiability, `C^∞` regularity, first-order entropy-pair compatibility
(`IsSystemEntropyPairOn`), Maxwell `IsLaxConvexEntropyPairOn`, and exact Tadmor flux-potential
identities for Subsection 2.2 (`subsec:entropy`) and Section 3.1.1 of Bhoriya, Biswas, Kumar,
and Chandrashekhar, *Entropy stable discontinuous Galerkin schemes for two-fluid relativistic
plasma flow equations* (`main.tex`).

## Main declarations
- **Linear pairings & block CLMs**: `dotProductCLM`, `dotProductCLMCLM`, `fluidIonBlockCLM`,
  `fluidElectronBlockCLM`, `maxwellBlockCLM`, `fluidEntropyVarPrimCLM`.
- **Fluid entropy definitions**: `fluidSpecificEntropy`, `fluidEntropyPrim`, `fluidEntropy`,
  `fluidEntropyFluxPrimX`, `fluidEntropyFluxX`, `fluidEntropyFluxPrimY`, `fluidEntropyFluxY`,
  `fluidEntropyVarPrim`, `fluidEntropyVar`, `fluidEntropyPotentialPrimX`,
  `fluidEntropyPotentialX`, `fluidEntropyPotentialPrimY`, `fluidEntropyPotentialY`.
- **Maxwell & plasma entropy definitions**: `maxwellEntropy`, `maxwellEntropyVar`,
  `maxwellEntropyFluxX`, `maxwellEntropyFluxY`, `maxwellEntropyPotentialX`,
  `maxwellEntropyPotentialY`, `plasmaEntropy`, `plasmaFluidEntropy`, `plasmaEntropyFluxX`,
  `plasmaEntropyFluxY`, `plasmaFluidEntropyFluxX`, `plasmaFluidEntropyFluxY`, `plasmaEntropyVar`,
  `plasmaFluidEntropyVar`, `plasmaEntropyPotentialX`, `plasmaEntropyPotentialY`,
  `plasmaFluidEntropyPotentialX`, `plasmaFluidEntropyPotentialY`.
- **Calculus, compatibility, and Tadmor potentials**: `hasStrictFDerivAt_fluidSpecificEntropy`,
  `hasFDerivAt_fluidEntropy`, `fderiv_fluidEntropy`, `fderiv_fderiv_fluidEntropy_eq`,
  `contDiffOn_fluidEntropy`, `hasStrictFDerivAt_fluidEntropyVar`,
  `hasFDerivAt_fluidEntropyFluxX`, `hasFDerivAt_fluidEntropyFluxY`,
  `contDiffOn_fluidEntropyFluxX`, `contDiffOn_fluidEntropyFluxY`,
  `isSystemEntropyPairOn_fluidFluxX`, `isSystemEntropyPairOn_fluidFluxY`,
  `hasFDerivAt_maxwellEntropy`, `contDiff_maxwellEntropy`,
  `hasFDerivAt_maxwellEntropyFluxX`, `hasFDerivAt_maxwellEntropyFluxY`,
  `contDiff_maxwellEntropyFluxX`, `contDiff_maxwellEntropyFluxY`,
  `isSystemEntropyPairOn_maxwellFluxX`, `isSystemEntropyPairOn_maxwellFluxY`,
  `isLaxConvexEntropyPairOn_maxwellFluxX`, `isLaxConvexEntropyPairOn_maxwellFluxY`,
  `hasFDerivAt_plasmaEntropy`, `fderiv_plasmaEntropy`, `hasFDerivAt_plasmaFluidEntropy`,
  `contDiffOn_plasmaEntropy`, `contDiffOn_plasmaEntropyFluxX`, `contDiffOn_plasmaEntropyFluxY`,
  `hasFDerivAt_fin18OfBlocks`, `isSystemEntropyPairOn_plasmaFluxX`,
  `isSystemEntropyPairOn_plasmaFluxY`, `*_eq_fluxPotential`.

## Source correspondence & errata
`main.tex`: Subsection 2.2 (434–448), Section 3.1.1 (763–773,
922–938). Errata: none.
-/

@[expose] public section

namespace Papers.arxiv_2310_09566

open MeasureTheory NumericalAnalysis.SummationByParts
open scoped ContDiff Topology

/-! ### Continuous linear pairings, block CLMs, and entropy definitions -/
section EntropyDefs

/-- Continuous linear functional `v ↦ w ⬝ᵥ v` on `ι → ℝ`. -/
noncomputable def dotProductCLM {ι : Type*} [Fintype ι] (w : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ w ⬝ᵥ v
      map_add' := fun u v ↦ dotProduct_add w u v
      map_smul' := fun c v ↦ by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
lemma dotProductCLM_def {ι : Type*} [Fintype ι] (w : ι → ℝ) : dotProductCLM w =
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ w ⬝ᵥ v
        map_add' := fun u v ↦ dotProduct_add w u v
        map_smul' := fun c v ↦ by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply] } :=
  rfl
@[simp, grind =] lemma dotProductCLM_apply {ι : Type*} [Fintype ι] (w v : ι → ℝ) :
    dotProductCLM w v = w ⬝ᵥ v := rfl

/-- Continuous linear map packaging `dotProductCLM`: `u ↦ (v ↦ u ⬝ᵥ v)`. -/
noncomputable def dotProductCLMCLM {ι : Type*} [Fintype ι] :
    (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := dotProductCLM
      map_add' := fun u v ↦ by ext x; simp [dotProductCLM_apply, add_dotProduct]
      map_smul' := fun c u ↦ by ext x; simp [dotProductCLM_apply, smul_dotProduct] }
lemma dotProductCLMCLM_def {ι : Type*} [Fintype ι] :
    dotProductCLMCLM (ι := ι) = LinearMap.toContinuousLinearMap
      { toFun := dotProductCLM
        map_add' := fun u v ↦ by ext x; simp [dotProductCLM_apply, add_dotProduct]
        map_smul' := fun c u ↦ by ext x; simp [dotProductCLM_apply, smul_dotProduct] } :=
  rfl
@[simp, grind =] lemma dotProductCLMCLM_apply {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    dotProductCLMCLM u v = u ⬝ᵥ v := rfl

/-- Continuous linear projection onto the 5-component ion fluid block (indices `0..4`). -/
noncomputable def fluidIonBlockCLM : (Fin 18 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fluidIonBlock, map_add' := fun u v ↦ by ext k; simp [fluidIonBlock_apply],
      map_smul' := fun c u ↦ by ext k; simp [fluidIonBlock_apply] }
lemma fluidIonBlockCLM_def : fluidIonBlockCLM = LinearMap.toContinuousLinearMap
    { toFun := fluidIonBlock, map_add' := fun u v ↦ by ext k; simp [fluidIonBlock_apply],
      map_smul' := fun c u ↦ by ext k; simp [fluidIonBlock_apply] } := rfl
@[simp, grind =] lemma fluidIonBlockCLM_apply (U : Fin 18 → ℝ) :
    fluidIonBlockCLM U = fluidIonBlock U := rfl

/-- Continuous linear projection onto the 5-component electron fluid block (indices `5..9`). -/
noncomputable def fluidElectronBlockCLM : (Fin 18 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fluidElectronBlock,
      map_add' := fun u v ↦ by ext k; simp [fluidElectronBlock_apply],
      map_smul' := fun c u ↦ by ext k; simp [fluidElectronBlock_apply] }
lemma fluidElectronBlockCLM_def : fluidElectronBlockCLM = LinearMap.toContinuousLinearMap
    { toFun := fluidElectronBlock,
      map_add' := fun u v ↦ by ext k; simp [fluidElectronBlock_apply],
      map_smul' := fun c u ↦ by ext k; simp [fluidElectronBlock_apply] } := rfl
@[simp, grind =] lemma fluidElectronBlockCLM_apply (U : Fin 18 → ℝ) :
    fluidElectronBlockCLM U = fluidElectronBlock U := rfl

/-- Continuous linear projection onto the 8-component Maxwell block (indices `10..17`). -/
noncomputable def maxwellBlockCLM : (Fin 18 → ℝ) →L[ℝ] (Fin 8 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := maxwellBlock, map_add' := fun u v ↦ by ext k; simp [maxwellBlock_apply],
      map_smul' := fun c u ↦ by ext k; simp [maxwellBlock_apply] }
lemma maxwellBlockCLM_def : maxwellBlockCLM = LinearMap.toContinuousLinearMap
    { toFun := maxwellBlock, map_add' := fun u v ↦ by ext k; simp [maxwellBlock_apply],
      map_smul' := fun c u ↦ by ext k; simp [maxwellBlock_apply] } := rfl
@[simp, grind =] lemma maxwellBlockCLM_apply (U : Fin 18 → ℝ) :
    maxwellBlockCLM U = maxwellBlock U := rfl

/-- Specific thermodynamic entropy `s = \ln(p \rho^{-\gamma})` in primitive variables `W`. -/
noncomputable def fluidSpecificEntropy (γ : ℝ) (W : Fin 5 → ℝ) : ℝ := Real.log (W 4 * W 0 ^ (-γ))
lemma fluidSpecificEntropy_def :
    fluidSpecificEntropy = fun γ W ↦ Real.log (W 4 * W 0 ^ (-γ)) := rfl
@[simp, grind =] lemma fluidSpecificEntropy_apply (γ : ℝ) (W : Fin 5 → ℝ) :
    fluidSpecificEntropy γ W = Real.log (W 4 * W 0 ^ (-γ)) := rfl
lemma fluidSpecificEntropy_eq {γ : ℝ} {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    fluidSpecificEntropy γ W = Real.log (W 4) - γ * Real.log (W 0) := by
  rw [fluidSpecificEntropy_apply,
    Real.log_mul hW.p_pos.ne' (Real.rpow_pos_of_pos hW.rho_pos _).ne',
    Real.log_rpow hW.rho_pos]; ring

/-- Fluid mathematical entropy `\mathcal{U}_\alpha = -\rho \Gamma s / (\gamma - 1)` in `W`. -/
noncomputable def fluidEntropyPrim (γ : ℝ) (W : Fin 5 → ℝ) : ℝ :=
  -W 0 * lorentzFactor W * fluidSpecificEntropy γ W / (γ - 1)
lemma fluidEntropyPrim_def : fluidEntropyPrim =
    fun γ W ↦ -W 0 * lorentzFactor W * fluidSpecificEntropy γ W / (γ - 1) := rfl
@[simp, grind =] lemma fluidEntropyPrim_apply (γ : ℝ) (W : Fin 5 → ℝ) :
    fluidEntropyPrim γ W = -W 0 * lorentzFactor W * fluidSpecificEntropy γ W / (γ - 1) := rfl
/-- Fluid mathematical entropy `\mathcal{U}_\alpha(\mathbf{U}_\alpha)` on conservative states. -/
noncomputable def fluidEntropy (γ : ℝ) (U : Fin 5 → ℝ) : ℝ :=
  fluidEntropyPrim γ (fluidPrimOfCons γ U)
lemma fluidEntropy_def : fluidEntropy = fun γ U ↦ fluidEntropyPrim γ (fluidPrimOfCons γ U) := rfl
@[simp, grind =] lemma fluidEntropy_apply (γ : ℝ) (U : Fin 5 → ℝ) :
    fluidEntropy γ U = fluidEntropyPrim γ (fluidPrimOfCons γ U) := rfl
/-- Fluid `x`-directional entropy flux `\mathcal{F}_\alpha^x = \mathcal{U}_\alpha v_x`. -/
noncomputable def fluidEntropyFluxPrimX (γ : ℝ) (W : Fin 5 → ℝ) : ℝ := fluidEntropyPrim γ W * W 1
lemma fluidEntropyFluxPrimX_def :
    fluidEntropyFluxPrimX = fun γ W ↦ fluidEntropyPrim γ W * W 1 := rfl
@[simp, grind =] lemma fluidEntropyFluxPrimX_apply (γ : ℝ) (W : Fin 5 → ℝ) :
    fluidEntropyFluxPrimX γ W = fluidEntropyPrim γ W * W 1 := rfl
/-- Fluid `x`-directional entropy flux `\mathcal{F}_\alpha^x(\mathbf{U}_\alpha)`. -/
noncomputable def fluidEntropyFluxX (γ : ℝ) (U : Fin 5 → ℝ) : ℝ :=
  fluidEntropyFluxPrimX γ (fluidPrimOfCons γ U)
lemma fluidEntropyFluxX_def :
    fluidEntropyFluxX = fun γ U ↦ fluidEntropyFluxPrimX γ (fluidPrimOfCons γ U) := rfl
@[simp, grind =] lemma fluidEntropyFluxX_apply (γ : ℝ) (U : Fin 5 → ℝ) :
    fluidEntropyFluxX γ U = fluidEntropyFluxPrimX γ (fluidPrimOfCons γ U) := rfl
/-- Fluid `y`-directional entropy flux `\mathcal{F}_\alpha^y = \mathcal{U}_\alpha v_y`. -/
noncomputable def fluidEntropyFluxPrimY (γ : ℝ) (W : Fin 5 → ℝ) : ℝ := fluidEntropyPrim γ W * W 2
lemma fluidEntropyFluxPrimY_def :
    fluidEntropyFluxPrimY = fun γ W ↦ fluidEntropyPrim γ W * W 2 := rfl
@[simp, grind =] lemma fluidEntropyFluxPrimY_apply (γ : ℝ) (W : Fin 5 → ℝ) :
    fluidEntropyFluxPrimY γ W = fluidEntropyPrim γ W * W 2 := rfl
/-- Fluid `y`-directional entropy flux `\mathcal{F}_\alpha^y(\mathbf{U}_\alpha)`. -/
noncomputable def fluidEntropyFluxY (γ : ℝ) (U : Fin 5 → ℝ) : ℝ :=
  fluidEntropyFluxPrimY γ (fluidPrimOfCons γ U)
lemma fluidEntropyFluxY_def :
    fluidEntropyFluxY = fun γ U ↦ fluidEntropyFluxPrimY γ (fluidPrimOfCons γ U) := rfl
@[simp, grind =] lemma fluidEntropyFluxY_apply (γ : ℝ) (U : Fin 5 → ℝ) :
    fluidEntropyFluxY γ U = fluidEntropyFluxPrimY γ (fluidPrimOfCons γ U) := rfl

/-- Fluid entropy variables `\mathcal{V}_\alpha` expressed in primitive variables `W`. -/
noncomputable def fluidEntropyVarPrim (γ : ℝ) (W : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let s := fluidSpecificEntropy γ W; let β := W 0 / W 4; let Γ := lorentzFactor W
  ![(γ - s) / (γ - 1) + β, W 1 * Γ * β, W 2 * Γ * β, W 3 * Γ * β, -Γ * β]
lemma fluidEntropyVarPrim_def : fluidEntropyVarPrim = fun γ W ↦
    let s := fluidSpecificEntropy γ W; let β := W 0 / W 4; let Γ := lorentzFactor W
    ![(γ - s) / (γ - 1) + β, W 1 * Γ * β, W 2 * Γ * β, W 3 * Γ * β, -Γ * β] := rfl
section
variable (γ : ℝ) (W : Fin 5 → ℝ)
@[simp, grind =] lemma fluidEntropyVarPrim_zero :
    fluidEntropyVarPrim γ W 0 = (γ - fluidSpecificEntropy γ W) / (γ - 1) + W 0 / W 4 := rfl
@[simp, grind =] lemma fluidEntropyVarPrim_one :
    fluidEntropyVarPrim γ W 1 = W 1 * lorentzFactor W * (W 0 / W 4) := rfl
@[simp, grind =] lemma fluidEntropyVarPrim_two :
    fluidEntropyVarPrim γ W 2 = W 2 * lorentzFactor W * (W 0 / W 4) := rfl
@[simp, grind =] lemma fluidEntropyVarPrim_three :
    fluidEntropyVarPrim γ W 3 = W 3 * lorentzFactor W * (W 0 / W 4) := rfl
@[simp, grind =] lemma fluidEntropyVarPrim_four :
    fluidEntropyVarPrim γ W 4 = -lorentzFactor W * (W 0 / W 4) := rfl
end
/-- Fluid entropy variables `\mathcal{V}_\alpha(\mathbf{U}_\alpha)` on conservative states. -/
noncomputable def fluidEntropyVar (γ : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fluidEntropyVarPrim γ (fluidPrimOfCons γ U)
lemma fluidEntropyVar_def :
    fluidEntropyVar = fun γ U ↦ fluidEntropyVarPrim γ (fluidPrimOfCons γ U) := rfl
@[simp, grind =] lemma fluidEntropyVar_apply (γ : ℝ) (U : Fin 5 → ℝ) (k : Fin 5) :
    fluidEntropyVar γ U k = fluidEntropyVarPrim γ (fluidPrimOfCons γ U) k := rfl

/-- Continuous linear map `(∂\mathcal{V}_\alpha / ∂W)(W)` linearizing `fluidEntropyVarPrim γ`
at `W`. -/
noncomputable def fluidEntropyVarPrimCLM (γ : ℝ) (W : Fin 5 → ℝ) :
    (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  let Γ := lorentzFactor W; let β := W 0 / W 4
  LinearMap.toContinuousLinearMap
    { toFun := fun dW ↦
        let vdv := W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3
        let ds := dW 4 / W 4 - γ * dW 0 / W 0
        let dβ := dW 0 / W 4 - W 0 * dW 4 / W 4 ^ 2
        let dΓβ := Γ * dβ + β * Γ ^ 3 * vdv
        ![-ds / (γ - 1) + dβ, dW 1 * Γ * β + W 1 * dΓβ, dW 2 * Γ * β + W 2 * dΓβ,
          dW 3 * Γ * β + W 3 * dΓβ, -dΓβ]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp <;> ring }
lemma fluidEntropyVarPrimCLM_def : fluidEntropyVarPrimCLM = fun γ W ↦
    let Γ := lorentzFactor W; let β := W 0 / W 4
    LinearMap.toContinuousLinearMap
      { toFun := fun dW ↦
          let vdv := W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3
          let ds := dW 4 / W 4 - γ * dW 0 / W 0
          let dβ := dW 0 / W 4 - W 0 * dW 4 / W 4 ^ 2
          let dΓβ := Γ * dβ + β * Γ ^ 3 * vdv
          ![-ds / (γ - 1) + dβ, dW 1 * Γ * β + W 1 * dΓβ, dW 2 * Γ * β + W 2 * dΓβ,
            dW 3 * Γ * β + W 3 * dΓβ, -dΓβ]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp <;> ring } := rfl
section
variable (γ : ℝ) (W dW : Fin 5 → ℝ)
@[simp, grind =] lemma fluidEntropyVarPrimCLM_zero : fluidEntropyVarPrimCLM γ W dW 0 =
    -(dW 4 / W 4 - γ * dW 0 / W 0) / (γ - 1) + (dW 0 / W 4 - W 0 * dW 4 / W 4 ^ 2) := rfl
@[simp, grind =] lemma fluidEntropyVarPrimCLM_one : fluidEntropyVarPrimCLM γ W dW 1 =
    dW 1 * lorentzFactor W * (W 0 / W 4) + W 1 * (lorentzFactor W *
      (dW 0 / W 4 - W 0 * dW 4 / W 4 ^ 2) + (W 0 / W 4) * lorentzFactor W ^ 3 *
      (W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3)) := rfl
@[simp, grind =] lemma fluidEntropyVarPrimCLM_two : fluidEntropyVarPrimCLM γ W dW 2 =
    dW 2 * lorentzFactor W * (W 0 / W 4) + W 2 * (lorentzFactor W *
      (dW 0 / W 4 - W 0 * dW 4 / W 4 ^ 2) + (W 0 / W 4) * lorentzFactor W ^ 3 *
      (W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3)) := rfl
@[simp, grind =] lemma fluidEntropyVarPrimCLM_three : fluidEntropyVarPrimCLM γ W dW 3 =
    dW 3 * lorentzFactor W * (W 0 / W 4) + W 3 * (lorentzFactor W *
      (dW 0 / W 4 - W 0 * dW 4 / W 4 ^ 2) + (W 0 / W 4) * lorentzFactor W ^ 3 *
      (W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3)) := rfl
@[simp, grind =] lemma fluidEntropyVarPrimCLM_four : fluidEntropyVarPrimCLM γ W dW 4 =
    -(lorentzFactor W * (dW 0 / W 4 - W 0 * dW 4 / W 4 ^ 2) + (W 0 / W 4) * lorentzFactor W ^ 3 *
      (W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3)) := rfl
end

/-- Fluid `x`-directional Tadmor entropy potential `\psi_\alpha^x = \rho \Gamma v_x` in `W`. -/
noncomputable def fluidEntropyPotentialPrimX (γ : ℝ) (W : Fin 5 → ℝ) : ℝ :=
  let _ := γ; W 0 * lorentzFactor W * W 1
lemma fluidEntropyPotentialPrimX_def :
    fluidEntropyPotentialPrimX = fun _ W ↦ W 0 * lorentzFactor W * W 1 := rfl
@[simp, grind =] lemma fluidEntropyPotentialPrimX_apply (γ : ℝ) (W : Fin 5 → ℝ) :
    fluidEntropyPotentialPrimX γ W = W 0 * lorentzFactor W * W 1 := rfl
/-- Fluid `x`-directional Tadmor entropy potential `\psi_\alpha^x(\mathbf{U}_\alpha)`. -/
noncomputable def fluidEntropyPotentialX (γ : ℝ) (U : Fin 5 → ℝ) : ℝ :=
  fluidEntropyPotentialPrimX γ (fluidPrimOfCons γ U)
lemma fluidEntropyPotentialX_def :
    fluidEntropyPotentialX = fun γ U ↦ fluidEntropyPotentialPrimX γ (fluidPrimOfCons γ U) := rfl
@[simp, grind =] lemma fluidEntropyPotentialX_apply (γ : ℝ) (U : Fin 5 → ℝ) :
    fluidEntropyPotentialX γ U = fluidEntropyPotentialPrimX γ (fluidPrimOfCons γ U) := rfl
/-- Fluid `y`-directional Tadmor entropy potential `\psi_\alpha^y = \rho \Gamma v_y` in `W`. -/
noncomputable def fluidEntropyPotentialPrimY (γ : ℝ) (W : Fin 5 → ℝ) : ℝ :=
  let _ := γ; W 0 * lorentzFactor W * W 2
lemma fluidEntropyPotentialPrimY_def :
    fluidEntropyPotentialPrimY = fun _ W ↦ W 0 * lorentzFactor W * W 2 := rfl
@[simp, grind =] lemma fluidEntropyPotentialPrimY_apply (γ : ℝ) (W : Fin 5 → ℝ) :
    fluidEntropyPotentialPrimY γ W = W 0 * lorentzFactor W * W 2 := rfl
/-- Fluid `y`-directional Tadmor entropy potential `\psi_\alpha^y(\mathbf{U}_\alpha)`. -/
noncomputable def fluidEntropyPotentialY (γ : ℝ) (U : Fin 5 → ℝ) : ℝ :=
  fluidEntropyPotentialPrimY γ (fluidPrimOfCons γ U)
lemma fluidEntropyPotentialY_def :
    fluidEntropyPotentialY = fun γ U ↦ fluidEntropyPotentialPrimY γ (fluidPrimOfCons γ U) := rfl
@[simp, grind =] lemma fluidEntropyPotentialY_apply (γ : ℝ) (U : Fin 5 → ℝ) :
    fluidEntropyPotentialY γ U = fluidEntropyPotentialPrimY γ (fluidPrimOfCons γ U) := rfl

lemma fluidEntropy_fluidConsOfPrim {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) : fluidEntropy γ (fluidConsOfPrim γ W) = fluidEntropyPrim γ W := by
  simp only [fluidEntropy_def, fluidPrimOfCons_fluidConsOfPrim hγ hW]
lemma fluidEntropyFluxX_fluidConsOfPrim {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) :
    fluidEntropyFluxX γ (fluidConsOfPrim γ W) = fluidEntropyFluxPrimX γ W := by
  simp only [fluidEntropyFluxX_def, fluidPrimOfCons_fluidConsOfPrim hγ hW]
lemma fluidEntropyFluxY_fluidConsOfPrim {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) :
    fluidEntropyFluxY γ (fluidConsOfPrim γ W) = fluidEntropyFluxPrimY γ W := by
  simp only [fluidEntropyFluxY_def, fluidPrimOfCons_fluidConsOfPrim hγ hW]
lemma fluidEntropyVar_fluidConsOfPrim {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) :
    fluidEntropyVar γ (fluidConsOfPrim γ W) = fluidEntropyVarPrim γ W := by
  simp only [fluidEntropyVar_def, fluidPrimOfCons_fluidConsOfPrim hγ hW]
lemma fluidEntropyPotentialX_fluidConsOfPrim {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) :
    fluidEntropyPotentialX γ (fluidConsOfPrim γ W) = fluidEntropyPotentialPrimX γ W := by
  simp only [fluidEntropyPotentialX_def, fluidPrimOfCons_fluidConsOfPrim hγ hW]
lemma fluidEntropyPotentialY_fluidConsOfPrim {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) :
    fluidEntropyPotentialY γ (fluidConsOfPrim γ W) = fluidEntropyPotentialPrimY γ W := by
  simp only [fluidEntropyPotentialY_def, fluidPrimOfCons_fluidConsOfPrim hγ hW]

/-- Quadratic electromagnetic energy entropy
`\mathcal{U}_m = (|\mathbf{B}|^2 + \phi^2 + |\mathbf{E}|^2 + \psi^2) / 2`. -/
noncomputable def maxwellEntropy (Um : Fin 8 → ℝ) : ℝ :=
  (maxwellMagSq Um + Um 6 ^ 2 + maxwellElecSq Um + Um 7 ^ 2) / 2
lemma maxwellEntropy_def : maxwellEntropy =
    fun Um ↦ (maxwellMagSq Um + Um 6 ^ 2 + maxwellElecSq Um + Um 7 ^ 2) / 2 := rfl
@[simp, grind =] lemma maxwellEntropy_apply (Um : Fin 8 → ℝ) :
    maxwellEntropy Um = (maxwellMagSq Um + Um 6 ^ 2 + maxwellElecSq Um + Um 7 ^ 2) / 2 := rfl
lemma maxwellEntropy_eq_half_dotProduct (Um : Fin 8 → ℝ) : maxwellEntropy Um = (Um ⬝ᵥ Um) / 2 := by
  simp only [maxwellEntropy_apply, maxwellMagSq_apply, maxwellElecSq_apply, dotProduct,
    Fin.sum_univ_eight]; ring
/-- Maxwell entropy variables `\mathcal{V}_m = \mathbf{U}_m`. -/
def maxwellEntropyVar (Um : Fin 8 → ℝ) : Fin 8 → ℝ := Um
lemma maxwellEntropyVar_def : maxwellEntropyVar = fun Um ↦ Um := rfl
@[simp, grind =] lemma maxwellEntropyVar_apply (Um : Fin 8 → ℝ) (k : Fin 8) :
    maxwellEntropyVar Um k = Um k := rfl
/-- Maxwell `x`-directional entropy flux `(\mathbf{U}_m \cdot \mathbf{f}_m^x) / 2`. -/
noncomputable def maxwellEntropyFluxX (χ κ : ℝ) (Um : Fin 8 → ℝ) : ℝ :=
  (Um ⬝ᵥ maxwellFluxX χ κ Um) / 2
lemma maxwellEntropyFluxX_def :
    maxwellEntropyFluxX = fun χ κ Um ↦ (Um ⬝ᵥ maxwellFluxX χ κ Um) / 2 := rfl
@[simp, grind =] lemma maxwellEntropyFluxX_apply (χ κ : ℝ) (Um : Fin 8 → ℝ) :
    maxwellEntropyFluxX χ κ Um = (Um ⬝ᵥ maxwellFluxX χ κ Um) / 2 := rfl
/-- Maxwell `y`-directional entropy flux `(\mathbf{U}_m \cdot \mathbf{f}_m^y) / 2`. -/
noncomputable def maxwellEntropyFluxY (χ κ : ℝ) (Um : Fin 8 → ℝ) : ℝ :=
  (Um ⬝ᵥ maxwellFluxY χ κ Um) / 2
lemma maxwellEntropyFluxY_def :
    maxwellEntropyFluxY = fun χ κ Um ↦ (Um ⬝ᵥ maxwellFluxY χ κ Um) / 2 := rfl
@[simp, grind =] lemma maxwellEntropyFluxY_apply (χ κ : ℝ) (Um : Fin 8 → ℝ) :
    maxwellEntropyFluxY χ κ Um = (Um ⬝ᵥ maxwellFluxY χ κ Um) / 2 := rfl
/-- Maxwell `x`-directional Tadmor entropy potential `\psi_m^x = \mathcal{F}_m^x`. -/
noncomputable def maxwellEntropyPotentialX (χ κ : ℝ) (Um : Fin 8 → ℝ) : ℝ :=
  maxwellEntropyFluxX χ κ Um
lemma maxwellEntropyPotentialX_def :
    maxwellEntropyPotentialX = fun χ κ Um ↦ maxwellEntropyFluxX χ κ Um := rfl
@[simp, grind =] lemma maxwellEntropyPotentialX_apply (χ κ : ℝ) (Um : Fin 8 → ℝ) :
    maxwellEntropyPotentialX χ κ Um = maxwellEntropyFluxX χ κ Um := rfl
/-- Maxwell `y`-directional Tadmor entropy potential `\psi_m^y = \mathcal{F}_m^y`. -/
noncomputable def maxwellEntropyPotentialY (χ κ : ℝ) (Um : Fin 8 → ℝ) : ℝ :=
  maxwellEntropyFluxY χ κ Um
lemma maxwellEntropyPotentialY_def :
    maxwellEntropyPotentialY = fun χ κ Um ↦ maxwellEntropyFluxY χ κ Um := rfl
@[simp, grind =] lemma maxwellEntropyPotentialY_apply (χ κ : ℝ) (Um : Fin 8 → ℝ) :
    maxwellEntropyPotentialY χ κ Um = maxwellEntropyFluxY χ κ Um := rfl

/-- Total 18-component plasma entropy `\mathcal{U}_i + \mathcal{U}_e + \mathcal{U}_m`. -/
noncomputable def plasmaEntropy (γi γe : ℝ) (U : Fin 18 → ℝ) : ℝ :=
  fluidEntropy γi (fluidIonBlock U) + fluidEntropy γe (fluidElectronBlock U) +
    maxwellEntropy (maxwellBlock U)
lemma plasmaEntropy_def : plasmaEntropy = fun γi γe U ↦ fluidEntropy γi (fluidIonBlock U) +
    fluidEntropy γe (fluidElectronBlock U) + maxwellEntropy (maxwellBlock U) := rfl
@[simp, grind =] lemma plasmaEntropy_apply (γi γe : ℝ) (U : Fin 18 → ℝ) :
    plasmaEntropy γi γe U = fluidEntropy γi (fluidIonBlock U) +
      fluidEntropy γe (fluidElectronBlock U) + maxwellEntropy (maxwellBlock U) := rfl
/-- Fluid-only entropy `\mathcal{U}_i + \mathcal{U}_e` on 18-component plasma states. -/
noncomputable def plasmaFluidEntropy (γi γe : ℝ) (U : Fin 18 → ℝ) : ℝ :=
  fluidEntropy γi (fluidIonBlock U) + fluidEntropy γe (fluidElectronBlock U)
lemma plasmaFluidEntropy_def : plasmaFluidEntropy = fun γi γe U ↦
    fluidEntropy γi (fluidIonBlock U) + fluidEntropy γe (fluidElectronBlock U) := rfl
@[simp, grind =] lemma plasmaFluidEntropy_apply (γi γe : ℝ) (U : Fin 18 → ℝ) :
    plasmaFluidEntropy γi γe U =
      fluidEntropy γi (fluidIonBlock U) + fluidEntropy γe (fluidElectronBlock U) := rfl
/-- Total `x`-directional plasma entropy flux `\mathcal{F}_i^x + \mathcal{F}_e^x +
\mathcal{F}_m^x`. -/
noncomputable def plasmaEntropyFluxX (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) : ℝ :=
  fluidEntropyFluxX γi (fluidIonBlock U) + fluidEntropyFluxX γe (fluidElectronBlock U) +
    maxwellEntropyFluxX χ κ (maxwellBlock U)
lemma plasmaEntropyFluxX_def : plasmaEntropyFluxX = fun γi γe χ κ U ↦
    fluidEntropyFluxX γi (fluidIonBlock U) + fluidEntropyFluxX γe (fluidElectronBlock U) +
      maxwellEntropyFluxX χ κ (maxwellBlock U) := rfl
@[simp, grind =] lemma plasmaEntropyFluxX_apply (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) :
    plasmaEntropyFluxX γi γe χ κ U = fluidEntropyFluxX γi (fluidIonBlock U) +
      fluidEntropyFluxX γe (fluidElectronBlock U) + maxwellEntropyFluxX χ κ (maxwellBlock U) := rfl
/-- Total `y`-directional plasma entropy flux `\mathcal{F}_i^y + \mathcal{F}_e^y +
\mathcal{F}_m^y`. -/
noncomputable def plasmaEntropyFluxY (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) : ℝ :=
  fluidEntropyFluxY γi (fluidIonBlock U) + fluidEntropyFluxY γe (fluidElectronBlock U) +
    maxwellEntropyFluxY χ κ (maxwellBlock U)
lemma plasmaEntropyFluxY_def : plasmaEntropyFluxY = fun γi γe χ κ U ↦
    fluidEntropyFluxY γi (fluidIonBlock U) + fluidEntropyFluxY γe (fluidElectronBlock U) +
      maxwellEntropyFluxY χ κ (maxwellBlock U) := rfl
@[simp, grind =] lemma plasmaEntropyFluxY_apply (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) :
    plasmaEntropyFluxY γi γe χ κ U = fluidEntropyFluxY γi (fluidIonBlock U) +
      fluidEntropyFluxY γe (fluidElectronBlock U) + maxwellEntropyFluxY χ κ (maxwellBlock U) := rfl
/-- Fluid-only `x`-directional entropy flux `\mathcal{F}_i^x + \mathcal{F}_e^x`. -/
noncomputable def plasmaFluidEntropyFluxX (γi γe : ℝ) (U : Fin 18 → ℝ) : ℝ :=
  fluidEntropyFluxX γi (fluidIonBlock U) + fluidEntropyFluxX γe (fluidElectronBlock U)
lemma plasmaFluidEntropyFluxX_def : plasmaFluidEntropyFluxX = fun γi γe U ↦
    fluidEntropyFluxX γi (fluidIonBlock U) + fluidEntropyFluxX γe (fluidElectronBlock U) := rfl
@[simp, grind =] lemma plasmaFluidEntropyFluxX_apply (γi γe : ℝ) (U : Fin 18 → ℝ) :
    plasmaFluidEntropyFluxX γi γe U =
      fluidEntropyFluxX γi (fluidIonBlock U) + fluidEntropyFluxX γe (fluidElectronBlock U) := rfl
/-- Fluid-only `y`-directional entropy flux `\mathcal{F}_i^y + \mathcal{F}_e^y`. -/
noncomputable def plasmaFluidEntropyFluxY (γi γe : ℝ) (U : Fin 18 → ℝ) : ℝ :=
  fluidEntropyFluxY γi (fluidIonBlock U) + fluidEntropyFluxY γe (fluidElectronBlock U)
lemma plasmaFluidEntropyFluxY_def : plasmaFluidEntropyFluxY = fun γi γe U ↦
    fluidEntropyFluxY γi (fluidIonBlock U) + fluidEntropyFluxY γe (fluidElectronBlock U) := rfl
@[simp, grind =] lemma plasmaFluidEntropyFluxY_apply (γi γe : ℝ) (U : Fin 18 → ℝ) :
    plasmaFluidEntropyFluxY γi γe U =
      fluidEntropyFluxY γi (fluidIonBlock U) + fluidEntropyFluxY γe (fluidElectronBlock U) := rfl

/-- Total 18-component plasma entropy variable vector
`(\mathcal{V}_i, \mathcal{V}_e, \mathcal{V}_m)`. -/
noncomputable def plasmaEntropyVar (γi γe : ℝ) (U : Fin 18 → ℝ) : Fin 18 → ℝ :=
  fin18OfBlocks (fluidEntropyVar γi (fluidIonBlock U))
    (fluidEntropyVar γe (fluidElectronBlock U)) (maxwellEntropyVar (maxwellBlock U))
lemma plasmaEntropyVar_def : plasmaEntropyVar = fun γi γe U ↦
    fin18OfBlocks (fluidEntropyVar γi (fluidIonBlock U))
      (fluidEntropyVar γe (fluidElectronBlock U)) (maxwellEntropyVar (maxwellBlock U)) := rfl
section
variable (γi γe : ℝ) (U : Fin 18 → ℝ)
@[simp, grind =] lemma plasmaEntropyVar_apply (k : Fin 18) :
    plasmaEntropyVar γi γe U k = fin18OfBlocks (fluidEntropyVar γi (fluidIonBlock U))
      (fluidEntropyVar γe (fluidElectronBlock U)) (maxwellEntropyVar (maxwellBlock U)) k := rfl
@[simp, grind =] lemma fluidIonBlock_plasmaEntropyVar :
    fluidIonBlock (plasmaEntropyVar γi γe U) = fluidEntropyVar γi (fluidIonBlock U) := by
  simp [plasmaEntropyVar_def]
@[simp, grind =] lemma fluidElectronBlock_plasmaEntropyVar :
    fluidElectronBlock (plasmaEntropyVar γi γe U) = fluidEntropyVar γe (fluidElectronBlock U) := by
  simp [plasmaEntropyVar_def]
@[simp, grind =] lemma maxwellBlock_plasmaEntropyVar :
    maxwellBlock (plasmaEntropyVar γi γe U) = maxwellEntropyVar (maxwellBlock U) := by
  simp [plasmaEntropyVar_def]
end

/-- Fluid-only 18-component entropy variable vector `(\mathcal{V}_i, \mathcal{V}_e, 0)`. -/
noncomputable def plasmaFluidEntropyVar (γi γe : ℝ) (U : Fin 18 → ℝ) : Fin 18 → ℝ :=
  fin18OfBlocks (fluidEntropyVar γi (fluidIonBlock U)) (fluidEntropyVar γe (fluidElectronBlock U)) 0
lemma plasmaFluidEntropyVar_def : plasmaFluidEntropyVar = fun γi γe U ↦
    fin18OfBlocks (fluidEntropyVar γi (fluidIonBlock U))
      (fluidEntropyVar γe (fluidElectronBlock U)) 0 := rfl
section
variable (γi γe : ℝ) (U : Fin 18 → ℝ)
@[simp, grind =] lemma plasmaFluidEntropyVar_apply (k : Fin 18) :
    plasmaFluidEntropyVar γi γe U k = fin18OfBlocks (fluidEntropyVar γi (fluidIonBlock U))
      (fluidEntropyVar γe (fluidElectronBlock U)) 0 k := rfl
@[simp, grind =] lemma fluidIonBlock_plasmaFluidEntropyVar :
    fluidIonBlock (plasmaFluidEntropyVar γi γe U) = fluidEntropyVar γi (fluidIonBlock U) := by
  simp [plasmaFluidEntropyVar_def]
@[simp, grind =] lemma fluidElectronBlock_plasmaFluidEntropyVar :
    fluidElectronBlock (plasmaFluidEntropyVar γi γe U) =
      fluidEntropyVar γe (fluidElectronBlock U) := by simp [plasmaFluidEntropyVar_def]
@[simp, grind =] lemma maxwellBlock_plasmaFluidEntropyVar :
    maxwellBlock (plasmaFluidEntropyVar γi γe U) = 0 := by simp [plasmaFluidEntropyVar_def]
end

/-- Total `x`-directional plasma Tadmor potential `\psi_i^x + \psi_e^x + \psi_m^x`. -/
noncomputable def plasmaEntropyPotentialX (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) : ℝ :=
  fluidEntropyPotentialX γi (fluidIonBlock U) + fluidEntropyPotentialX γe (fluidElectronBlock U) +
    maxwellEntropyPotentialX χ κ (maxwellBlock U)
lemma plasmaEntropyPotentialX_def : plasmaEntropyPotentialX = fun γi γe χ κ U ↦
    fluidEntropyPotentialX γi (fluidIonBlock U) + fluidEntropyPotentialX γe (fluidElectronBlock U) +
      maxwellEntropyPotentialX χ κ (maxwellBlock U) := rfl
@[simp, grind =] lemma plasmaEntropyPotentialX_apply (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) :
    plasmaEntropyPotentialX γi γe χ κ U = fluidEntropyPotentialX γi (fluidIonBlock U) +
      fluidEntropyPotentialX γe (fluidElectronBlock U) +
      maxwellEntropyPotentialX χ κ (maxwellBlock U) := rfl
/-- Total `y`-directional plasma Tadmor potential `\psi_i^y + \psi_e^y + \psi_m^y`. -/
noncomputable def plasmaEntropyPotentialY (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) : ℝ :=
  fluidEntropyPotentialY γi (fluidIonBlock U) + fluidEntropyPotentialY γe (fluidElectronBlock U) +
    maxwellEntropyPotentialY χ κ (maxwellBlock U)
lemma plasmaEntropyPotentialY_def : plasmaEntropyPotentialY = fun γi γe χ κ U ↦
    fluidEntropyPotentialY γi (fluidIonBlock U) + fluidEntropyPotentialY γe (fluidElectronBlock U) +
      maxwellEntropyPotentialY χ κ (maxwellBlock U) := rfl
@[simp, grind =] lemma plasmaEntropyPotentialY_apply (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) :
    plasmaEntropyPotentialY γi γe χ κ U = fluidEntropyPotentialY γi (fluidIonBlock U) +
      fluidEntropyPotentialY γe (fluidElectronBlock U) +
      maxwellEntropyPotentialY χ κ (maxwellBlock U) := rfl
/-- Fluid-only `x`-directional Tadmor potential `\psi_i^x + \psi_e^x`. -/
noncomputable def plasmaFluidEntropyPotentialX (γi γe : ℝ) (U : Fin 18 → ℝ) : ℝ :=
  fluidEntropyPotentialX γi (fluidIonBlock U) + fluidEntropyPotentialX γe (fluidElectronBlock U)
lemma plasmaFluidEntropyPotentialX_def : plasmaFluidEntropyPotentialX = fun γi γe U ↦
    fluidEntropyPotentialX γi (fluidIonBlock U) +
      fluidEntropyPotentialX γe (fluidElectronBlock U) := rfl
@[simp, grind =] lemma plasmaFluidEntropyPotentialX_apply (γi γe : ℝ) (U : Fin 18 → ℝ) :
    plasmaFluidEntropyPotentialX γi γe U = fluidEntropyPotentialX γi (fluidIonBlock U) +
      fluidEntropyPotentialX γe (fluidElectronBlock U) := rfl
/-- Fluid-only `y`-directional Tadmor potential `\psi_i^y + \psi_e^y`. -/
noncomputable def plasmaFluidEntropyPotentialY (γi γe : ℝ) (U : Fin 18 → ℝ) : ℝ :=
  fluidEntropyPotentialY γi (fluidIonBlock U) + fluidEntropyPotentialY γe (fluidElectronBlock U)
lemma plasmaFluidEntropyPotentialY_def : plasmaFluidEntropyPotentialY = fun γi γe U ↦
    fluidEntropyPotentialY γi (fluidIonBlock U) +
      fluidEntropyPotentialY γe (fluidElectronBlock U) := rfl
@[simp, grind =] lemma plasmaFluidEntropyPotentialY_apply (γi γe : ℝ) (U : Fin 18 → ℝ) :
    plasmaFluidEntropyPotentialY γi γe U = fluidEntropyPotentialY γi (fluidIonBlock U) +
      fluidEntropyPotentialY γe (fluidElectronBlock U) := rfl

end EntropyDefs

/-! ### Fréchet derivatives, entropy-pair compatibility, and Tadmor flux potentials -/
section CalculusAndCompatibility

private lemma fluidPrimToConsCLM_comp_symm {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) : (fluidPrimToConsCLM γ W).comp
      ((fluidPrimToConsCLE γ hγ W hW).symm : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ)) =
      ContinuousLinearMap.id ℝ (Fin 5 → ℝ) := by
  ext v i; exact congrFun ((fluidPrimToConsCLE γ hγ W hW).apply_symm_apply v) i

private lemma eventuallyEq_fluidSpecificEntropy (γ : ℝ) {W : Fin 5 → ℝ}
    (hW : AdmissibleFluidPrim W) : fluidSpecificEntropy γ =ᶠ[𝓝 W]
      fun x : Fin 5 → ℝ ↦ Real.log (x 4) - γ * Real.log (x 0) := by
  filter_upwards [isOpen_admissibleFluidPrimSet.mem_nhds hW] with x hx
  exact fluidSpecificEntropy_eq (mem_admissibleFluidPrimSet x |>.mp hx)

/-- Strict Fréchet derivative of `fluidSpecificEntropy γ` at an admissible primitive state `W`. -/
theorem hasStrictFDerivAt_fluidSpecificEntropy (γ : ℝ) {W : Fin 5 → ℝ}
    (hW : AdmissibleFluidPrim W) : HasStrictFDerivAt (fluidSpecificEntropy γ)
      ((W 4)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4 -
        (γ / W 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0) W := by
  let pj (i : Fin 5) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i
  refine (((pj 4).hasStrictFDerivAt.log hW.p_pos.ne').sub
    (((pj 0).hasStrictFDerivAt.log hW.rho_pos.ne').const_smul γ)).congr_of_eventuallyEq
    (eventuallyEq_fluidSpecificEntropy γ hW).symm |>.congr_fderiv ?_
  ext dW; simp only [sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, pj]; ring

private lemma fluidEntropyVarPrim_dot_fluidConsOfPrim {γ : ℝ} (hγ : 1 < γ)
    {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    fluidEntropyVarPrim γ W ⬝ᵥ fluidConsOfPrim γ W =
      fluidEntropyPrim γ W + W 0 * lorentzFactor W := by
  rw [dotProduct, Fin.sum_univ_five]
  simp only [fluidEntropyVarPrim_zero, fluidEntropyVarPrim_one, fluidEntropyVarPrim_two,
    fluidEntropyVarPrim_three, fluidEntropyVarPrim_four, fluidConsOfPrim_zero, fluidConsOfPrim_one,
    fluidConsOfPrim_two, fluidConsOfPrim_three, fluidConsOfPrim_four, fluidEntropyPrim_apply]
  have hρ := hW.rho_pos.ne'; have hp := hW.p_pos.ne'; have hγ1 := (sub_pos.mpr hγ).ne'
  have hΓ2 := one_sub_velSq_mul_lorentzFactor_sq hW; rw [fluidVelSq_apply] at hΓ2
  rw [rho_mul_fluidEnthalpy hρ, fluidAdiabaticRatio_apply]
  set Γ := lorentzFactor W; set q := W 0 + γ / (γ - 1) * W 4; set β := W 0 / W 4
  have htail : (W 1 * Γ * β) * (q * Γ ^ 2 * W 1) + (W 2 * Γ * β) * (q * Γ ^ 2 * W 2) +
      (W 3 * Γ * β) * (q * Γ ^ 2 * W 3) + (-Γ * β) * (q * Γ ^ 2 - W 4) = Γ * β * (-q + W 4) := by
    linear_combination -(Γ * β * q) * hΓ2
  have hhead : ((γ - fluidSpecificEntropy γ W) / (γ - 1) + β) * (W 0 * Γ) + Γ * β * (-q + W 4) =
      -W 0 * Γ * fluidSpecificEntropy γ W / (γ - 1) + W 0 * Γ := by
    dsimp [β, q]; field_simp [hρ, hp, hγ1]; ring
  linarith

private lemma hasStrictFDerivAt_fluidEntropyPrim {γ : ℝ} (hγ : 1 < γ)
    {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) : HasStrictFDerivAt (fluidEntropyPrim γ)
      ((dotProductCLM (fluidEntropyVarPrim γ W)).comp (fluidPrimToConsCLM γ W)) W := by
  let pj (i : Fin 5) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i
  have h0Γ := ((pj 0).hasStrictFDerivAt.neg.mul
    (hasStrictFDerivAt_lorentzFactor hW)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hprod := (h0Γ.mul (hasStrictFDerivAt_fluidSpecificEntropy γ hW)).const_smul (γ - 1)⁻¹
  have hfun : (γ - 1)⁻¹ • ((fun x : Fin 5 → ℝ ↦ -x 0 * lorentzFactor x) *
      fluidSpecificEntropy γ) = fluidEntropyPrim γ := by
    ext x; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, fluidEntropyPrim_apply,
      div_eq_mul_inv]; ring
  change HasStrictFDerivAt ((γ - 1)⁻¹ • ((fun x : Fin 5 → ℝ ↦ -x 0 * lorentzFactor x) *
    fluidSpecificEntropy γ)) _ W at hprod
  rw [hfun] at hprod; refine hprod.congr_fderiv ?_; ext dW
  simp only [ContinuousLinearMap.comp_apply, dotProductCLM_apply, dotProduct, Fin.sum_univ_five,
    add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, pj,
    fluidEntropyVarPrim_zero, fluidEntropyVarPrim_one, fluidEntropyVarPrim_two,
    fluidEntropyVarPrim_three, fluidEntropyVarPrim_four, fluidPrimToConsCLM_zero,
    fluidPrimToConsCLM_one, fluidPrimToConsCLM_two, fluidPrimToConsCLM_three,
    fluidPrimToConsCLM_four, fluidAdiabaticRatio_apply]
  have hρ := hW.rho_pos.ne'; have hp := hW.p_pos.ne'; have hγ1 := (sub_pos.mpr hγ).ne'
  have hΓ2 := one_sub_velSq_mul_lorentzFactor_sq hW; rw [fluidVelSq_apply] at hΓ2
  set Γ := lorentzFactor W; set s := fluidSpecificEntropy γ W; set β := W 0 / W 4
  set vdv := W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3; set q := W 0 + γ / (γ - 1) * W 4
  set dq := (dW 0 + γ / (γ - 1) * dW 4) * Γ ^ 2 + 2 * q * Γ ^ 4 * vdv
  have htail : (W 1 * Γ * β) * (dq * W 1 + q * Γ ^ 2 * dW 1) +
      (W 2 * Γ * β) * (dq * W 2 + q * Γ ^ 2 * dW 2) +
      (W 3 * Γ * β) * (dq * W 3 + q * Γ ^ 2 * dW 3) + (-Γ * β) * (dq - dW 4) =
      Γ * β * (-(dW 0 + γ / (γ - 1) * dW 4) - q * Γ ^ 2 * vdv + dW 4) := by
    linear_combination -(Γ * β * ((dW 0 + γ / (γ - 1) * dW 4) + 2 * q * Γ ^ 2 * vdv)) * hΓ2
  have hhead : ((γ - s) / (γ - 1) + β) * (dW 0 * Γ + W 0 * Γ ^ 3 * vdv) +
      Γ * β * (-(dW 0 + γ / (γ - 1) * dW 4) - q * Γ ^ 2 * vdv + dW 4) =
      (γ - 1)⁻¹ * (-(W 0 * Γ) * (dW 4 * (W 4)⁻¹ - γ / W 0 * dW 0) +
        s * (-(W 0 * (Γ ^ 3 * vdv)) + Γ * -dW 0)) := by
    dsimp [β, q]; field_simp [hρ, hp, hγ1]; ring
  have h0Γ' : (-⇑(pj 0) * lorentzFactor) W = -W 0 * lorentzFactor W := rfl
  have h0' : (-⇑(pj 0)) W = -W 0 := rfl
  rw [h0Γ', h0']; linear_combination -(htail + hhead)

private lemma contDiffOn_fluidEntropyPrim (γ : ℝ) :
    ContDiffOn ℝ ⊤ (fluidEntropyPrim γ) admissibleFluidPrimSet := by
  have h0 : ContDiffOn ℝ ⊤ (fun x : Fin 5 → ℝ ↦ x 0) admissibleFluidPrimSet := by fun_prop
  have hs : ContDiffOn ℝ ⊤ (fluidSpecificEntropy γ) admissibleFluidPrimSet := fun W hW ↦ by
    rw [mem_admissibleFluidPrimSet] at hW
    have h4 : ContDiffAt ℝ ⊤ (fun x : Fin 5 → ℝ ↦ x 4) W := by fun_prop
    have ha : ContDiffAt ℝ ⊤ (fun x : Fin 5 → ℝ ↦ x 0) W := by fun_prop
    exact ((h4.log hW.p_pos.ne').sub (contDiffAt_const.mul
      (ha.log hW.rho_pos.ne'))).congr_of_eventuallyEq
      (eventuallyEq_fluidSpecificEntropy γ hW) |>.contDiffWithinAt
  exact ((h0.neg.mul contDiffOn_lorentzFactor).mul hs).div_const _

private lemma hasStrictFDerivAt_fluidEntropy {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) :
    HasStrictFDerivAt (fluidEntropy γ) (dotProductCLM (fluidEntropyVar γ U)) U := by
  have hW := admissibleFluidPrim_fluidPrimOfCons hU
  have hcomp : HasStrictFDerivAt (fun x ↦ fluidEntropyPrim γ (fluidPrimOfCons γ x)) _ U :=
    (hasStrictFDerivAt_fluidEntropyPrim hγ.1 hW).comp U (hasStrictFDerivAt_fluidPrimOfCons hγ hU)
  refine hcomp.congr_fderiv ?_
  rw [ContinuousLinearMap.comp_assoc, fluidPrimToConsCLM_comp_symm hγ hW,
    ContinuousLinearMap.comp_id]; rfl

/-- Fréchet derivative of `fluidEntropy γ` at `U ∈ admissibleFluidConsSet γ`. -/
theorem hasFDerivAt_fluidEntropy {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) :
    HasFDerivAt (fluidEntropy γ) (dotProductCLM (fluidEntropyVar γ U)) U :=
  (hasStrictFDerivAt_fluidEntropy hγ hU).hasFDerivAt

/-- Directional Fréchet derivative `fderiv ℝ (fluidEntropy γ) U v = fluidEntropyVar γ U ⬝ᵥ v`. -/
theorem fderiv_fluidEntropy {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) (v : Fin 5 → ℝ) :
    fderiv ℝ (fluidEntropy γ) U v = fluidEntropyVar γ U ⬝ᵥ v := by
  rw [(hasFDerivAt_fluidEntropy hγ hU).fderiv, dotProductCLM_apply]

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `fluidEntropy γ` on `admissibleFluidConsSet γ`. -/
theorem contDiffOn_fluidEntropy {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    ContDiffOn ℝ ⊤ (fluidEntropy γ) (admissibleFluidConsSet γ) :=
  (contDiffOn_fluidEntropyPrim γ).comp (contDiffOn_fluidPrimOfCons hγ)
    fun _ hU ↦ admissibleFluidPrim_fluidPrimOfCons hU

private lemma hasStrictFDerivAt_fluidEntropyVarPrim (γ : ℝ) {W : Fin 5 → ℝ}
    (hW : AdmissibleFluidPrim W) :
    HasStrictFDerivAt (fluidEntropyVarPrim γ) (fluidEntropyVarPrimCLM γ W) W := by
  let pj (i : Fin 5) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i
  have hinv := (hasStrictFDerivAt_inv' hW.p_pos.ne').comp W (pj 4).hasStrictFDerivAt
  have hmul : HasStrictFDerivAt (fun x : Fin 5 → ℝ ↦ x 0 * (x 4)⁻¹)
      (W 0 • ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (W 4)⁻¹ (W 4)⁻¹).comp (pj 4)) +
        (W 4)⁻¹ • pj 0) W :=
    ((pj 0).hasStrictFDerivAt.mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hβ : HasStrictFDerivAt (fun x : Fin 5 → ℝ ↦ x 0 / x 4)
      ((W 4)⁻¹ • pj 0 - (W 0 / W 4 ^ 2) • pj 4) W := by
    simpa only [div_eq_mul_inv] using hmul.congr_fderiv (by
      ext dW; simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
        neg_apply, ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, pj]; field_simp [hW.p_pos.ne']; ring)
  have hΓβ := (hasStrictFDerivAt_lorentzFactor hW).mul hβ
  have hs := hasStrictFDerivAt_fluidSpecificEntropy γ hW
  have h0 := (((hasStrictFDerivAt_const γ W).sub hs).const_smul (γ - 1)⁻¹).add hβ
  refine hasStrictFDerivAt_pi'.mpr fun i ↦ ?_; fin_cases i
  · exact (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      change (γ - 1)⁻¹ * (γ - fluidSpecificEntropy γ x) + x 0 / x 4 = fluidEntropyVarPrim γ x 0
      rw [fluidEntropyVarPrim_zero]; ring)).congr_fderiv
      (by ext dW; simp [pj, div_eq_mul_inv]; ring)
  · exact (((pj 1).hasStrictFDerivAt.mul hΓβ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by
        change x 1 * (lorentzFactor x * (x 0 / x 4)) = fluidEntropyVarPrim γ x 1
        rw [fluidEntropyVarPrim_one]; ring)).congr_fderiv
      (by ext dW; simp [pj, div_eq_mul_inv]; ring)
  · exact (((pj 2).hasStrictFDerivAt.mul hΓβ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by
        change x 2 * (lorentzFactor x * (x 0 / x 4)) = fluidEntropyVarPrim γ x 2
        rw [fluidEntropyVarPrim_two]; ring)).congr_fderiv
      (by ext dW; simp [pj, div_eq_mul_inv]; ring)
  · exact (((pj 3).hasStrictFDerivAt.mul hΓβ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by
        change x 3 * (lorentzFactor x * (x 0 / x 4)) = fluidEntropyVarPrim γ x 3
        rw [fluidEntropyVarPrim_three]; ring)).congr_fderiv
      (by ext dW; simp [pj, div_eq_mul_inv]; ring)
  · exact (hΓβ.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      change -(lorentzFactor x * (x 0 / x 4)) = fluidEntropyVarPrim γ x 4
      rw [fluidEntropyVarPrim_four]; ring)).congr_fderiv
      (by ext dW; simp [pj, div_eq_mul_inv]; ring)

/-- Strict Fréchet derivative of `fluidEntropyVar γ` at `U ∈ admissibleFluidConsSet γ` for
`\gamma \in (1, 2]`. -/
theorem hasStrictFDerivAt_fluidEntropyVar {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) :
    HasStrictFDerivAt (fluidEntropyVar γ) ((fluidEntropyVarPrimCLM γ (fluidPrimOfCons γ U)).comp
      ((fluidPrimToConsCLE γ hγ (fluidPrimOfCons γ U)
        (admissibleFluidPrim_fluidPrimOfCons hU)).symm : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ))) U :=
  (hasStrictFDerivAt_fluidEntropyVarPrim γ (admissibleFluidPrim_fluidPrimOfCons hU)).comp U
    (hasStrictFDerivAt_fluidPrimOfCons hγ hU)

private noncomputable def fluidFluxPrimDir (γ : ℝ) (j : Fin 5) (W : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i ↦ if i = 4 then fluidConsOfPrim γ W j else
    fluidConsOfPrim γ W i * W j + if i = j then W 4 else 0

private lemma fluidFluxPrimX_eq_dir (γ : ℝ) : fluidFluxPrimX γ = fluidFluxPrimDir γ 1 := by
  ext W i; fin_cases i
  · exact (fluidFluxPrimX_zero γ W).trans (by simp [fluidFluxPrimDir])
  · exact (fluidFluxPrimX_one γ W).trans (by simp [fluidFluxPrimDir])
  · exact (fluidFluxPrimX_two γ W).trans (by simp [fluidFluxPrimDir])
  · exact (fluidFluxPrimX_three γ W).trans (by simp [fluidFluxPrimDir])
  · exact (fluidFluxPrimX_four γ W).trans (by simp [fluidFluxPrimDir])

private lemma fluidFluxPrimY_eq_dir (γ : ℝ) : fluidFluxPrimY γ = fluidFluxPrimDir γ 2 := by
  ext W i; fin_cases i
  · exact (fluidFluxPrimY_zero γ W).trans (by simp [fluidFluxPrimDir])
  · exact (fluidFluxPrimY_one γ W).trans (by simp [fluidFluxPrimDir])
  · exact (fluidFluxPrimY_two γ W).trans (by simp [fluidFluxPrimDir])
  · exact (fluidFluxPrimY_three γ W).trans (by simp [fluidFluxPrimDir])
  · exact (fluidFluxPrimY_four γ W).trans (by simp [fluidFluxPrimDir])

private noncomputable def fluidFluxPrimDirCLM (γ : ℝ) (j : Fin 5) (W : Fin 5 → ℝ) :
    (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dW i ↦ if i = 4 then fluidPrimToConsCLM γ W dW j else
        fluidPrimToConsCLM γ W dW i * W j + fluidConsOfPrim γ W i * dW j +
          if i = j then dW 4 else 0
      map_add' := fun a b ↦ by
        ext i; by_cases hij : i = j
        · subst hij; by_cases hj4 : i = 4
          · simp only [hj4, ↓reduceIte, map_add, Pi.add_apply]
          · simp only [hj4, ↓reduceIte, map_add, Pi.add_apply]; ring
        · by_cases hi4 : i = 4
          · simp only [hi4, ↓reduceIte, map_add, Pi.add_apply]
          · simp only [hi4, hij, ↓reduceIte, map_add, Pi.add_apply]; ring
      map_smul' := fun c a ↦ by
        ext i; by_cases hij : i = j
        · subst hij; by_cases hj4 : i = 4
          · simp only [hj4, ↓reduceIte, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          · simp only [hj4, ↓reduceIte, map_smul, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]; ring
        · by_cases hi4 : i = 4
          · simp only [hi4, ↓reduceIte, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          · simp only [hi4, hij, ↓reduceIte, map_smul, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]; ring }

private lemma hasStrictFDerivAt_fluidFluxPrimDir (γ : ℝ) (j : Fin 5) {W : Fin 5 → ℝ}
    (hW : AdmissibleFluidPrim W) :
    HasStrictFDerivAt (fluidFluxPrimDir γ j) (fluidFluxPrimDirCLM γ j W) W := by
  let pj (i : Fin 5) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i
  refine hasStrictFDerivAt_pi'.mpr fun i ↦ ?_
  by_cases hi4 : i = 4
  · subst hi4
    have h4 : HasStrictFDerivAt (fun x ↦ fluidFluxPrimDir γ j x 4)
        ((pj j).comp (fluidPrimToConsCLM γ W)) W :=
      ((hasStrictFDerivAt_pi'.mp (hasStrictFDerivAt_fluidConsOfPrim γ hW)) j).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by simp [fluidFluxPrimDir])
    exact h4.congr_fderiv (by ext dW; simp [fluidFluxPrimDirCLM, pj])
  · have hmul := ((hasStrictFDerivAt_pi'.mp (hasStrictFDerivAt_fluidConsOfPrim γ hW)) i).mul
      (pj j).hasStrictFDerivAt
    by_cases hij : i = j
    · subst hij
      refine ((hmul.add (pj 4).hasStrictFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by simp [fluidFluxPrimDir, hi4, pj])).congr_fderiv ?_
      ext dW
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, pj, fluidFluxPrimDirCLM,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hi4, ↓reduceIte]
      ring
    · refine (hmul.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          simp [fluidFluxPrimDir, hi4, hij, pj])).congr_fderiv ?_
      ext dW
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, pj, fluidFluxPrimDirCLM,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hi4, hij,
        ↓reduceIte]
      ring

private lemma dotProductCLM_fluidEntropyVarPrim_comp_fluxDir {γ : ℝ} (hγ : 1 < γ)
    {j : Fin 5} (hj : j = 1 ∨ j = 2) {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    (dotProductCLM (fluidEntropyVarPrim γ W)).comp (fluidFluxPrimDirCLM γ j W) =
      W j • ((dotProductCLM (fluidEntropyVarPrim γ W)).comp (fluidPrimToConsCLM γ W)) +
        fluidEntropyPrim γ W • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) j := by
  ext dW
  have hdot := fluidEntropyVarPrim_dot_fluidConsOfPrim hγ hW
  rw [dotProduct, Fin.sum_univ_five] at hdot
  have hp := hW.p_pos.ne'
  have hq : fluidEntropyVarPrim γ W 4 * (W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2) =
      fluidEntropyVarPrim γ W 4 * fluidConsOfPrim γ W 4 - W 0 * lorentzFactor W := by
    simp only [fluidEntropyVarPrim_four, fluidConsOfPrim_four]; field_simp [hp]; ring
  have hdiff : fluidPrimToConsCLM γ W dW j - W j * fluidPrimToConsCLM γ W dW 4 =
      (W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2) * dW j + W j * dW 4 := by
    rcases hj with rfl | rfl <;> simp only [fluidPrimToConsCLM_one, fluidPrimToConsCLM_two,
      fluidPrimToConsCLM_four] <;> rw [rho_mul_fluidEnthalpy hW.rho_pos.ne'] <;> ring
  have hpj : fluidEntropyVarPrim γ W j + fluidEntropyVarPrim γ W 4 * W j = 0 := by
    rcases hj with rfl | rfl <;>
      simp only [fluidEntropyVarPrim_one, fluidEntropyVarPrim_two,
        fluidEntropyVarPrim_four] <;> ring
  rcases hj with rfl | rfl <;>
    simp only [ContinuousLinearMap.comp_apply, dotProductCLM_apply, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, Fin.sum_univ_five,
      fluidFluxPrimDirCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk] <;> simp only [Fin.reduceEq, ↓reduceIte] <;>
    linear_combination dW _ * hdot + fluidEntropyVarPrim γ W 4 * hdiff + dW _ * hq + dW 4 * hpj

private lemma hasFDerivAt_fluidEntropyFluxDir {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    {j : Fin 5} (hj : j = 1 ∨ j = 2) {U : Fin 5 → ℝ} (hU : U ∈ admissibleFluidConsSet γ) :
    HasFDerivAt (fun x ↦ fluidEntropyPrim γ (fluidPrimOfCons γ x) * fluidPrimOfCons γ x j)
      ((dotProductCLM (fluidEntropyVar γ U)).comp
        (fderiv ℝ (fun x ↦ fluidFluxPrimDir γ j (fluidPrimOfCons γ x)) U)) U := by
  have hW := admissibleFluidPrim_fluidPrimOfCons hU
  have hpj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) j).hasStrictFDerivAt
    (x := fluidPrimOfCons γ U)
  have hprim : HasStrictFDerivAt (fun x ↦ fluidEntropyPrim γ x * x j)
      ((dotProductCLM (fluidEntropyVarPrim γ (fluidPrimOfCons γ U))).comp
        (fluidFluxPrimDirCLM γ j (fluidPrimOfCons γ U))) (fluidPrimOfCons γ U) := by
    rw [dotProductCLM_fluidEntropyVarPrim_comp_fluxDir hγ.1 hj hW]
    exact ((hasStrictFDerivAt_fluidEntropyPrim hγ.1 hW).mul hpj).congr_fderiv
      (by rw [add_comm]; rfl)
  have hcomp := (hprim.comp U (hasStrictFDerivAt_fluidPrimOfCons hγ hU)).hasFDerivAt
  have hflux := ((hasStrictFDerivAt_fluidFluxPrimDir γ j hW).comp U
    (hasStrictFDerivAt_fluidPrimOfCons hγ hU)).hasFDerivAt
  rw [hflux.fderiv]; convert hcomp using 1; simp only [ContinuousLinearMap.comp_assoc]; rfl

/-- Fréchet derivative of `fluidEntropyFluxX γ` at `U ∈ admissibleFluidConsSet γ`. -/
theorem hasFDerivAt_fluidEntropyFluxX {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) : HasFDerivAt (fluidEntropyFluxX γ)
      ((dotProductCLM (fluidEntropyVar γ U)).comp (fderiv ℝ (fluidFluxX γ) U)) U := by
  simpa only [fluidFluxX_def, fluidFluxPrimX_eq_dir, fluidEntropyFluxX_def,
    fluidEntropyFluxPrimX_def] using hasFDerivAt_fluidEntropyFluxDir hγ (Or.inl rfl) hU

/-- Fréchet derivative of `fluidEntropyFluxY γ` at `U ∈ admissibleFluidConsSet γ`. -/
theorem hasFDerivAt_fluidEntropyFluxY {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) : HasFDerivAt (fluidEntropyFluxY γ)
      ((dotProductCLM (fluidEntropyVar γ U)).comp (fderiv ℝ (fluidFluxY γ) U)) U := by
  simpa only [fluidFluxY_def, fluidFluxPrimY_eq_dir, fluidEntropyFluxY_def,
    fluidEntropyFluxPrimY_def] using hasFDerivAt_fluidEntropyFluxDir hγ (Or.inr rfl) hU

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `fluidEntropyFluxX γ` on `admissibleFluidConsSet γ`. -/
theorem contDiffOn_fluidEntropyFluxX {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    ContDiffOn ℝ ⊤ (fluidEntropyFluxX γ) (admissibleFluidConsSet γ) := by
  have hv1 : ContDiffOn ℝ ⊤ (fun x : Fin 5 → ℝ ↦ x 1) admissibleFluidPrimSet := by fun_prop
  exact ((contDiffOn_fluidEntropyPrim γ).mul hv1).comp (contDiffOn_fluidPrimOfCons hγ)
    fun _ hU ↦ admissibleFluidPrim_fluidPrimOfCons hU

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `fluidEntropyFluxY γ` on `admissibleFluidConsSet γ`. -/
theorem contDiffOn_fluidEntropyFluxY {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    ContDiffOn ℝ ⊤ (fluidEntropyFluxY γ) (admissibleFluidConsSet γ) := by
  have hv2 : ContDiffOn ℝ ⊤ (fun x : Fin 5 → ℝ ↦ x 2) admissibleFluidPrimSet := by fun_prop
  exact ((contDiffOn_fluidEntropyPrim γ).mul hv2).comp (contDiffOn_fluidPrimOfCons hγ)
    fun _ hU ↦ admissibleFluidPrim_fluidPrimOfCons hU

private lemma isSystemEntropyPairOn_fluidDir {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    {j : Fin 5} (hj : j = 1 ∨ j = 2) :
    IsSystemEntropyPairOn (admissibleFluidConsSet γ)
      (fun x ↦ fluidFluxPrimDir γ j (fluidPrimOfCons γ x)) (fluidEntropy γ)
      (fun x ↦ fluidEntropyPrim γ (fluidPrimOfCons γ x) * fluidPrimOfCons γ x j) := by
  intro U hU
  have hflux := ((hasStrictFDerivAt_fluidFluxPrimDir γ j
    (admissibleFluidPrim_fluidPrimOfCons hU)).comp U
    (hasStrictFDerivAt_fluidPrimOfCons hγ hU)).hasFDerivAt.differentiableAt
  have hent := hasFDerivAt_fluidEntropy hγ hU; have hqf := hasFDerivAt_fluidEntropyFluxDir hγ hj hU
  refine ⟨hflux, hent.differentiableAt, hqf.differentiableAt, fun v ↦ ?_⟩
  rw [hqf.fderiv, hent.fderiv, ContinuousLinearMap.comp_apply]

/-- First-order entropy compatibility `D\mathcal{F}_\alpha^x = D\mathcal{U}_\alpha \circ
D\mathbf{f}_\alpha^x` on `admissibleFluidConsSet γ`. -/
theorem isSystemEntropyPairOn_fluidFluxX {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    IsSystemEntropyPairOn (admissibleFluidConsSet γ) (fluidFluxX γ)
      (fluidEntropy γ) (fluidEntropyFluxX γ) := by
  simpa only [fluidFluxX_def, fluidFluxPrimX_eq_dir, fluidEntropyFluxX_def,
    fluidEntropyFluxPrimX_def] using isSystemEntropyPairOn_fluidDir hγ (Or.inl rfl)

/-- First-order entropy compatibility `D\mathcal{F}_\alpha^y = D\mathcal{U}_\alpha \circ
D\mathbf{f}_\alpha^y` on `admissibleFluidConsSet γ`. -/
theorem isSystemEntropyPairOn_fluidFluxY {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    IsSystemEntropyPairOn (admissibleFluidConsSet γ) (fluidFluxY γ)
      (fluidEntropy γ) (fluidEntropyFluxY γ) := by
  simpa only [fluidFluxY_def, fluidFluxPrimY_eq_dir, fluidEntropyFluxY_def,
    fluidEntropyFluxPrimY_def] using isSystemEntropyPairOn_fluidDir hγ (Or.inr rfl)

private lemma dotProduct_maxwellFluxX_symm (χ κ : ℝ) (U V : Fin 8 → ℝ) :
    U ⬝ᵥ maxwellFluxX χ κ V = V ⬝ᵥ maxwellFluxX χ κ U := by
  simp only [dotProduct, Fin.sum_univ_eight, maxwellFluxX_zero, maxwellFluxX_one,
    maxwellFluxX_two, maxwellFluxX_three, maxwellFluxX_four, maxwellFluxX_five,
    maxwellFluxX_six, maxwellFluxX_seven]; ring

private lemma dotProduct_maxwellFluxY_symm (χ κ : ℝ) (U V : Fin 8 → ℝ) :
    U ⬝ᵥ maxwellFluxY χ κ V = V ⬝ᵥ maxwellFluxY χ κ U := by
  simp only [dotProduct, Fin.sum_univ_eight, maxwellFluxY_zero, maxwellFluxY_one,
    maxwellFluxY_two, maxwellFluxY_three, maxwellFluxY_four, maxwellFluxY_five,
    maxwellFluxY_six, maxwellFluxY_seven]; ring

private noncomputable def maxwellFluxXCLM (χ κ : ℝ) : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := maxwellFluxX χ κ, map_add' := maxwellFluxX_add χ κ,
      map_smul' := fun c U ↦ maxwellFluxX_smul χ κ U c }

private noncomputable def maxwellFluxYCLM (χ κ : ℝ) : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := maxwellFluxY χ κ, map_add' := maxwellFluxY_add χ κ,
      map_smul' := fun c U ↦ maxwellFluxY_smul χ κ U c }

private lemma hasStrictFDerivAt_half_dotProduct_symm {m : ℕ}
    (L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (hsym : ∀ u v, u ⬝ᵥ L v = v ⬝ᵥ L u) (Um : Fin m → ℝ) :
    HasStrictFDerivAt (fun x : Fin m → ℝ ↦ (x ⬝ᵥ L x) / 2) (dotProductCLM (L Um)) Um := by
  let pj (i : Fin m) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i
  have hterm (i : Fin m) : HasStrictFDerivAt (fun x : Fin m → ℝ ↦ x i * L x i)
      (L Um i • pj i + Um i • ((pj i).comp L)) Um := by
    refine ((pj i).hasStrictFDerivAt.mul
      ((pj i).hasStrictFDerivAt.comp Um L.hasStrictFDerivAt)).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, pj]; ring
  have hhalf : HasStrictFDerivAt ((2 : ℝ)⁻¹ • fun x : Fin m → ℝ ↦ ∑ i : Fin m, x i * L x i)
      (dotProductCLM (L Um)) Um := by
    refine ((HasStrictFDerivAt.fun_sum fun i _ ↦ hterm i).const_smul (2⁻¹ : ℝ)).congr_fderiv ?_
    ext v; simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib, dotProductCLM_apply, pj]
    change (2⁻¹ : ℝ) * (L Um ⬝ᵥ v + Um ⬝ᵥ L v) = L Um ⬝ᵥ v
    rw [hsym Um v, dotProduct_comm v (L Um)]; ring
  convert hhalf using 1; ext x; simp [dotProduct, div_eq_inv_mul]

/-- Fréchet derivative of `maxwellEntropy` at `Um`. -/
theorem hasFDerivAt_maxwellEntropy (Um : Fin 8 → ℝ) :
    HasFDerivAt maxwellEntropy (dotProductCLM (maxwellEntropyVar Um)) Um := by
  have heq : maxwellEntropy = fun x : Fin 8 → ℝ ↦ (x ⬝ᵥ x) / 2 :=
    funext maxwellEntropy_eq_half_dotProduct
  rw [heq]; exact (hasStrictFDerivAt_half_dotProduct_symm (ContinuousLinearMap.id ℝ _)
    (fun u v ↦ dotProduct_comm u v) Um).hasFDerivAt

/-- Global smoothness (`ContDiff ℝ ⊤`) of `maxwellEntropy`. -/
theorem contDiff_maxwellEntropy : ContDiff ℝ ⊤ maxwellEntropy := by
  have heq : maxwellEntropy = fun Um : Fin 8 → ℝ ↦ (Um 0 ^ 2 + Um 1 ^ 2 + Um 2 ^ 2 + Um 6 ^ 2 +
      (Um 3 ^ 2 + Um 4 ^ 2 + Um 5 ^ 2) + Um 7 ^ 2) / 2 := by
    ext Um; simp only [maxwellEntropy_apply, maxwellMagSq_apply, maxwellElecSq_apply]
  rw [heq]; fun_prop

/-- Fréchet derivative of `maxwellEntropyFluxX χ κ` at `Um`. -/
theorem hasFDerivAt_maxwellEntropyFluxX (χ κ : ℝ) (Um : Fin 8 → ℝ) :
    HasFDerivAt (maxwellEntropyFluxX χ κ) (dotProductCLM (maxwellFluxX χ κ Um)) Um :=
  (hasStrictFDerivAt_half_dotProduct_symm (maxwellFluxXCLM χ κ)
    (dotProduct_maxwellFluxX_symm χ κ) Um).hasFDerivAt

/-- Fréchet derivative of `maxwellEntropyFluxY χ κ` at `Um`. -/
theorem hasFDerivAt_maxwellEntropyFluxY (χ κ : ℝ) (Um : Fin 8 → ℝ) :
    HasFDerivAt (maxwellEntropyFluxY χ κ) (dotProductCLM (maxwellFluxY χ κ Um)) Um :=
  (hasStrictFDerivAt_half_dotProduct_symm (maxwellFluxYCLM χ κ)
    (dotProduct_maxwellFluxY_symm χ κ) Um).hasFDerivAt

/-- Global smoothness (`ContDiff ℝ ⊤`) of `maxwellEntropyFluxX χ κ`. -/
theorem contDiff_maxwellEntropyFluxX (χ κ : ℝ) : ContDiff ℝ ⊤ (maxwellEntropyFluxX χ κ) :=
  (ContDiff.sum fun i _ ↦ (contDiff_apply ℝ _ i).mul
    ((contDiff_pi.mp (contDiff_maxwellFluxX χ κ)) i)).div_const 2

/-- Global smoothness (`ContDiff ℝ ⊤`) of `maxwellEntropyFluxY χ κ`. -/
theorem contDiff_maxwellEntropyFluxY (χ κ : ℝ) : ContDiff ℝ ⊤ (maxwellEntropyFluxY χ κ) :=
  (ContDiff.sum fun i _ ↦ (contDiff_apply ℝ _ i).mul
    ((contDiff_pi.mp (contDiff_maxwellFluxY χ κ)) i)).div_const 2

private lemma isSystemEntropyPairOn_maxwell_aux (L : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ))
    (hsym : ∀ u v, u ⬝ᵥ L v = v ⬝ᵥ L u) :
    IsSystemEntropyPairOn Set.univ L maxwellEntropy (fun x ↦ (x ⬝ᵥ L x) / 2) := by
  intro Um _
  have hent := hasFDerivAt_maxwellEntropy Um
  have hq := (hasStrictFDerivAt_half_dotProduct_symm L hsym Um).hasFDerivAt
  refine ⟨L.differentiableAt, hent.differentiableAt, hq.differentiableAt, fun v ↦ ?_⟩
  rw [hq.fderiv, hent.fderiv, L.fderiv]; simp only [dotProductCLM_apply, maxwellEntropyVar_def]
  rw [dotProduct_comm, hsym]

/-- First-order entropy compatibility for the Maxwell `x`-flux on `Set.univ`. -/
theorem isSystemEntropyPairOn_maxwellFluxX (χ κ : ℝ) :
    IsSystemEntropyPairOn Set.univ (maxwellFluxX χ κ) maxwellEntropy (maxwellEntropyFluxX χ κ) :=
  isSystemEntropyPairOn_maxwell_aux (maxwellFluxXCLM χ κ) (dotProduct_maxwellFluxX_symm χ κ)

/-- First-order entropy compatibility for the Maxwell `y`-flux on `Set.univ`. -/
theorem isSystemEntropyPairOn_maxwellFluxY (χ κ : ℝ) :
    IsSystemEntropyPairOn Set.univ (maxwellFluxY χ κ) maxwellEntropy (maxwellEntropyFluxY χ κ) :=
  isSystemEntropyPairOn_maxwell_aux (maxwellFluxYCLM χ κ) (dotProduct_maxwellFluxY_symm χ κ)

private lemma isLaxConvexEntropyPairOn_maxwell_aux (L : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ))
    (hsym : ∀ u v, u ⬝ᵥ L v = v ⬝ᵥ L u)
    (hcd : ContDiff ℝ ⊤ (fun x : Fin 8 → ℝ ↦ (x ⬝ᵥ L x) / 2)) :
    IsLaxConvexEntropyPairOn Set.univ L maxwellEntropy (fun x ↦ (x ⬝ᵥ L x) / 2) :=
  ⟨isOpen_univ, contDiff_maxwellEntropy.contDiffOn.of_le (by simp), hcd.contDiffOn.of_le (by simp),
    isSystemEntropyPairOn_maxwell_aux L hsym, fun _ _ v ↦ by
      have h1 : fderiv ℝ maxwellEntropy = dotProductCLMCLM := by
        ext x w; rw [(hasFDerivAt_maxwellEntropy x).fderiv]; rfl
      rw [h1, (dotProductCLMCLM : (Fin 8 → ℝ) →L[ℝ] ((Fin 8 → ℝ) →L[ℝ] ℝ)).fderiv]
      change 0 ≤ v ⬝ᵥ v; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)⟩

/-- Convex `C^2` Lax entropy pair property for Maxwell `x`-flux on `Set.univ`. -/
theorem isLaxConvexEntropyPairOn_maxwellFluxX (χ κ : ℝ) :
    IsLaxConvexEntropyPairOn Set.univ (maxwellFluxX χ κ) maxwellEntropy (maxwellEntropyFluxX χ κ) :=
  isLaxConvexEntropyPairOn_maxwell_aux (maxwellFluxXCLM χ κ) (dotProduct_maxwellFluxX_symm χ κ)
    (contDiff_maxwellEntropyFluxX χ κ)

/-- Convex `C^2` Lax entropy pair property for Maxwell `y`-flux on `Set.univ`. -/
theorem isLaxConvexEntropyPairOn_maxwellFluxY (χ κ : ℝ) :
    IsLaxConvexEntropyPairOn Set.univ (maxwellFluxY χ κ) maxwellEntropy (maxwellEntropyFluxY χ κ) :=
  isLaxConvexEntropyPairOn_maxwell_aux (maxwellFluxYCLM χ κ) (dotProduct_maxwellFluxY_symm χ κ)
    (contDiff_maxwellEntropyFluxY χ κ)

private lemma dotProductCLM_plasma_blocks (v1 v2 : Fin 5 → ℝ) (v3 : Fin 8 → ℝ) :
    (dotProductCLM v1).comp fluidIonBlockCLM + (dotProductCLM v2).comp fluidElectronBlockCLM +
      (dotProductCLM v3).comp maxwellBlockCLM = dotProductCLM (fin18OfBlocks v1 v2 v3) := by
  ext U; simp only [add_apply, ContinuousLinearMap.comp_apply, dotProductCLM_apply]
  change v1 ⬝ᵥ fluidIonBlock U + v2 ⬝ᵥ fluidElectronBlock U + v3 ⬝ᵥ maxwellBlock U =
    fin18OfBlocks v1 v2 v3 ⬝ᵥ U
  nth_rw 4 [← fin18OfBlocks_blocks U]; rw [fin18OfBlocks_dotProduct]

/-- Fréchet derivative of `plasmaEntropy γi γe` at `U ∈ admissiblePlasmaConsSet γi γe`. -/
theorem hasFDerivAt_plasmaEntropy {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : Fin 18 → ℝ} (hU : U ∈ admissiblePlasmaConsSet γi γe) :
    HasFDerivAt (plasmaEntropy γi γe) (dotProductCLM (plasmaEntropyVar γi γe U)) U := by
  have hi := (hasFDerivAt_fluidEntropy hγi hU.1).comp U fluidIonBlockCLM.hasFDerivAt
  have he := (hasFDerivAt_fluidEntropy hγe hU.2).comp U fluidElectronBlockCLM.hasFDerivAt
  have hm := (hasFDerivAt_maxwellEntropy (maxwellBlock U)).comp U maxwellBlockCLM.hasFDerivAt
  exact ((hi.add he).add hm).congr_fderiv (dotProductCLM_plasma_blocks _ _ _)

/-- Directional Fréchet derivative `fderiv ℝ (plasmaEntropy γi γe) U v =
plasmaEntropyVar γi γe U ⬝ᵥ v` on `admissiblePlasmaConsSet γi γe`. -/
theorem fderiv_plasmaEntropy {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2)
    {U : Fin 18 → ℝ} (hU : U ∈ admissiblePlasmaConsSet γi γe) (v : Fin 18 → ℝ) :
    fderiv ℝ (plasmaEntropy γi γe) U v = plasmaEntropyVar γi γe U ⬝ᵥ v := by
  rw [(hasFDerivAt_plasmaEntropy hγi hγe hU).fderiv, dotProductCLM_apply]

/-- Fréchet derivative of `plasmaFluidEntropy γi γe` at `U ∈ admissiblePlasmaConsSet γi γe`. -/
theorem hasFDerivAt_plasmaFluidEntropy {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : Fin 18 → ℝ} (hU : U ∈ admissiblePlasmaConsSet γi γe) :
    HasFDerivAt (plasmaFluidEntropy γi γe)
      (dotProductCLM (plasmaFluidEntropyVar γi γe U)) U := by
  have hi := (hasFDerivAt_fluidEntropy hγi hU.1).comp U fluidIonBlockCLM.hasFDerivAt
  have he := (hasFDerivAt_fluidEntropy hγe hU.2).comp U fluidElectronBlockCLM.hasFDerivAt
  refine (hi.add he).congr_fderiv ?_
  have h := dotProductCLM_plasma_blocks (fluidEntropyVar γi (fluidIonBlock U))
    (fluidEntropyVar γe (fluidElectronBlock U)) 0
  change _ = dotProductCLM (plasmaFluidEntropyVar γi γe U) at h
  simpa only [dotProductCLM_apply, zero_dotProduct, ContinuousLinearMap.ext_iff,
    add_apply, ContinuousLinearMap.comp_apply, add_zero] using h

private lemma contDiffOn_plasma_sum {γi γe : ℝ} {fi fe : (Fin 5 → ℝ) → ℝ} {fm : (Fin 8 → ℝ) → ℝ}
    (hi : ContDiffOn ℝ ⊤ fi (admissibleFluidConsSet γi))
    (he : ContDiffOn ℝ ⊤ fe (admissibleFluidConsSet γe)) (hm : ContDiff ℝ ⊤ fm) :
    ContDiffOn ℝ ⊤ (fun U ↦ fi (fluidIonBlock U) + fe (fluidElectronBlock U) + fm (maxwellBlock U))
      (admissiblePlasmaConsSet γi γe) :=
  ((hi.comp fluidIonBlockCLM.contDiff.contDiffOn
      fun _ h ↦ (mem_admissiblePlasmaConsSet _ _ _).mp h |>.1).add
    (he.comp fluidElectronBlockCLM.contDiff.contDiffOn
      fun _ h ↦ (mem_admissiblePlasmaConsSet _ _ _).mp h |>.2)).add
    (hm.contDiffOn.comp maxwellBlockCLM.contDiff.contDiffOn (Set.mapsTo_univ _ _))

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `plasmaEntropy γi γe` on `admissiblePlasmaConsSet γi γe`. -/
theorem contDiffOn_plasmaEntropy {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) :
    ContDiffOn ℝ ⊤ (plasmaEntropy γi γe) (admissiblePlasmaConsSet γi γe) :=
  contDiffOn_plasma_sum (contDiffOn_fluidEntropy hγi) (contDiffOn_fluidEntropy hγe)
    contDiff_maxwellEntropy
/-- Smoothness (`ContDiffOn ℝ ⊤`) of `plasmaEntropyFluxX` on `admissiblePlasmaConsSet γi γe`. -/
theorem contDiffOn_plasmaEntropyFluxX {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) :
    ContDiffOn ℝ ⊤ (plasmaEntropyFluxX γi γe χ κ) (admissiblePlasmaConsSet γi γe) :=
  contDiffOn_plasma_sum (contDiffOn_fluidEntropyFluxX hγi) (contDiffOn_fluidEntropyFluxX hγe)
    (contDiff_maxwellEntropyFluxX χ κ)
/-- Smoothness (`ContDiffOn ℝ ⊤`) of `plasmaEntropyFluxY` on `admissiblePlasmaConsSet γi γe`. -/
theorem contDiffOn_plasmaEntropyFluxY {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) :
    ContDiffOn ℝ ⊤ (plasmaEntropyFluxY γi γe χ κ) (admissiblePlasmaConsSet γi γe) :=
  contDiffOn_plasma_sum (contDiffOn_fluidEntropyFluxY hγi) (contDiffOn_fluidEntropyFluxY hγe)
    (contDiff_maxwellEntropyFluxY χ κ)

/-- Fréchet derivative of a block-assembled map `x ↦ fin18OfBlocks (fi x) (fe x) (fm x)`. -/
theorem hasFDerivAt_fin18OfBlocks {fi fe : (Fin 18 → ℝ) → Fin 5 → ℝ}
    {fm : (Fin 18 → ℝ) → Fin 8 → ℝ} {fi' fe' : (Fin 18 → ℝ) →L[ℝ] (Fin 5 → ℝ)}
    {fm' : (Fin 18 → ℝ) →L[ℝ] (Fin 8 → ℝ)} {U : Fin 18 → ℝ}
    (hi : HasFDerivAt fi fi' U) (he : HasFDerivAt fe fe' U) (hm : HasFDerivAt fm fm' U) :
    HasFDerivAt (fun x ↦ fin18OfBlocks (fi x) (fe x) (fm x))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v ↦ fin18OfBlocks (fi' v) (fe' v) (fm' v)
           map_add' := fun a b ↦ by simp only [map_add, fin18OfBlocks_add]
           map_smul' := fun c a ↦ by
             simp only [map_smul, RingHom.id_apply, fin18OfBlocks_smul] } :
          (Fin 18 → ℝ) →ₗ[ℝ] (Fin 18 → ℝ))) U := by
  let pj5 (i : Fin 5) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i
  let pj8 (i : Fin 8) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) i
  let fk (k : Fin 18) : (Fin 18 → ℝ) →L[ℝ] ℝ :=
    if h1 : k.1 < 5 then (pj5 ⟨k.1, h1⟩).comp fi'
    else if h2 : k.1 < 10 then (pj5 ⟨k.1 - 5, by omega⟩).comp fe'
    else (pj8 ⟨k.1 - 10, by omega⟩).comp fm'
  refine (hasFDerivAt_pi (φ' := fk).mpr fun k ↦ ?_).congr_fderiv ?_
  · simp only [fin18OfBlocks_def, fk]; split_ifs
    · exact (pj5 ⟨k.1, by omega⟩).hasFDerivAt.comp U hi
    · exact (pj5 ⟨k.1 - 5, by omega⟩).hasFDerivAt.comp U he
    · exact (pj8 ⟨k.1 - 10, by omega⟩).hasFDerivAt.comp U hm
  · ext v k; simp only [ContinuousLinearMap.pi_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, fin18OfBlocks_apply, fk]; split_ifs <;> rfl

private lemma isSystemEntropyPairOn_plasma_of_blocks {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {fi fe : (Fin 5 → ℝ) → Fin 5 → ℝ} {fm : (Fin 8 → ℝ) → Fin 8 → ℝ}
    {qi qe : (Fin 5 → ℝ) → ℝ} {qm : (Fin 8 → ℝ) → ℝ}
    (hpi : IsSystemEntropyPairOn (admissibleFluidConsSet γi) fi (fluidEntropy γi) qi)
    (hpe : IsSystemEntropyPairOn (admissibleFluidConsSet γe) fe (fluidEntropy γe) qe)
    (hpm : IsSystemEntropyPairOn Set.univ fm maxwellEntropy qm)
    {U : Fin 18 → ℝ} (hU : U ∈ admissiblePlasmaConsSet γi γe) :
    DifferentiableAt ℝ (fun x ↦ fin18OfBlocks (fi (fluidIonBlock x))
        (fe (fluidElectronBlock x)) (fm (maxwellBlock x))) U ∧
      DifferentiableAt ℝ (plasmaEntropy γi γe) U ∧
      DifferentiableAt ℝ (fun x ↦ qi (fluidIonBlock x) + qe (fluidElectronBlock x) +
        qm (maxwellBlock x)) U ∧
      ∀ v : Fin 18 → ℝ, fderiv ℝ (fun x ↦ qi (fluidIonBlock x) + qe (fluidElectronBlock x) +
          qm (maxwellBlock x)) U v =
        fderiv ℝ (plasmaEntropy γi γe) U (fderiv ℝ (fun x ↦ fin18OfBlocks
          (fi (fluidIonBlock x)) (fe (fluidElectronBlock x)) (fm (maxwellBlock x))) U v) := by
  have hi := hpi (fluidIonBlock U) hU.1; have he := hpe (fluidElectronBlock U) hU.2
  have hm := hpm (maxwellBlock U) trivial
  have hFlux : HasFDerivAt (fun x ↦ fin18OfBlocks (fi (fluidIonBlock x))
      (fe (fluidElectronBlock x)) (fm (maxwellBlock x))) _ U :=
    hasFDerivAt_fin18OfBlocks (hi.1.hasFDerivAt.comp U fluidIonBlockCLM.hasFDerivAt)
      (he.1.hasFDerivAt.comp U fluidElectronBlockCLM.hasFDerivAt)
      (hm.1.hasFDerivAt.comp U maxwellBlockCLM.hasFDerivAt)
  have hq : HasFDerivAt (fun x ↦ qi (fluidIonBlock x) + qe (fluidElectronBlock x) +
      qm (maxwellBlock x)) _ U :=
    ((hi.2.2.1.hasFDerivAt.comp U fluidIonBlockCLM.hasFDerivAt).add
      (he.2.2.1.hasFDerivAt.comp U fluidElectronBlockCLM.hasFDerivAt)).add
      (hm.2.2.1.hasFDerivAt.comp U maxwellBlockCLM.hasFDerivAt)
  have hent := hasFDerivAt_plasmaEntropy hγi hγe hU
  refine ⟨hFlux.differentiableAt, hent.differentiableAt, hq.differentiableAt, fun v ↦ ?_⟩
  rw [hq.fderiv, hent.fderiv, hFlux.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, dotProductCLM_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  change (fderiv ℝ qi (fluidIonBlock U)) (fluidIonBlock v) +
      (fderiv ℝ qe (fluidElectronBlock U)) (fluidElectronBlock v) +
      (fderiv ℝ qm (maxwellBlock U)) (maxwellBlock v) =
    plasmaEntropyVar γi γe U ⬝ᵥ fin18OfBlocks
      ((fderiv ℝ fi (fluidIonBlock U)) (fluidIonBlock v))
      ((fderiv ℝ fe (fluidElectronBlock U)) (fluidElectronBlock v))
      ((fderiv ℝ fm (maxwellBlock U)) (maxwellBlock v))
  rw [hi.2.2.2, he.2.2.2, hm.2.2.2, (hasFDerivAt_fluidEntropy hγi hU.1).fderiv,
    (hasFDerivAt_fluidEntropy hγe hU.2).fderiv,
    (hasFDerivAt_maxwellEntropy (maxwellBlock U)).fderiv,
    dotProductCLM_apply, dotProductCLM_apply, dotProductCLM_apply,
    plasmaEntropyVar_def, fin18OfBlocks_dotProduct]

/-- First-order system entropy compatibility for `plasmaFluxX` on `admissiblePlasmaConsSet`. -/
theorem isSystemEntropyPairOn_plasmaFluxX {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) :
    IsSystemEntropyPairOn (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropy γi γe) (plasmaEntropyFluxX γi γe χ κ) :=
  fun _ hU ↦ isSystemEntropyPairOn_plasma_of_blocks hγi hγe
    (isSystemEntropyPairOn_fluidFluxX hγi) (isSystemEntropyPairOn_fluidFluxX hγe)
    (isSystemEntropyPairOn_maxwellFluxX χ κ) hU

/-- First-order system entropy compatibility for `plasmaFluxY` on `admissiblePlasmaConsSet`. -/
theorem isSystemEntropyPairOn_plasmaFluxY {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) :
    IsSystemEntropyPairOn (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ)
      (plasmaEntropy γi γe) (plasmaEntropyFluxY γi γe χ κ) :=
  fun _ hU ↦ isSystemEntropyPairOn_plasma_of_blocks hγi hγe
    (isSystemEntropyPairOn_fluidFluxY hγi) (isSystemEntropyPairOn_fluidFluxY hγe)
    (isSystemEntropyPairOn_maxwellFluxY χ κ) hU

private lemma fluidEntropyPotentialDir_eq_fluxPotential {γ : ℝ} (hγ : 1 < γ)
    {j : Fin 5} (hj : j = 1 ∨ j = 2) {U : Fin 5 → ℝ} (hU : U ∈ admissibleFluidConsSet γ) :
    let W := fluidPrimOfCons γ U
    W 0 * lorentzFactor W * W j = fluxPotential (fun x ↦ fluidFluxPrimDir γ j (fluidPrimOfCons γ x))
      (fun x ↦ fluidEntropyPrim γ (fluidPrimOfCons γ x) * fluidPrimOfCons γ x j)
      (fluidEntropyVar γ) U := by
  have hW := admissibleFluidPrim_fluidPrimOfCons hU
  have hdot := fluidEntropyVarPrim_dot_fluidConsOfPrim hγ hW
  rw [dotProduct, Fin.sum_univ_five] at hdot
  set W := fluidPrimOfCons γ U; have hp := hW.p_pos.ne'
  rcases hj with rfl | rfl
  · rw [fluxPotential_apply, fluidEntropyVar_def, dotProduct, Fin.sum_univ_five]
    simp only [fluidFluxPrimDir, Fin.reduceEq, ↓reduceIte, add_zero, fluidEntropyVarPrim_one,
      fluidEntropyVarPrim_four] at hdot ⊢
    have h14 : (W 1 * lorentzFactor W * (W 0 / W 4)) * W 4 + (-lorentzFactor W * (W 0 / W 4)) *
        (fluidConsOfPrim γ W 1 - W 1 * fluidConsOfPrim γ W 4) = 0 := by
      simp only [fluidConsOfPrim_one, fluidConsOfPrim_four]; field_simp [hp]; ring
    linear_combination -(W 1) * hdot - h14
  · rw [fluxPotential_apply, fluidEntropyVar_def, dotProduct, Fin.sum_univ_five]
    simp only [fluidFluxPrimDir, Fin.reduceEq, ↓reduceIte, add_zero, fluidEntropyVarPrim_two,
      fluidEntropyVarPrim_four] at hdot ⊢
    have h24 : (W 2 * lorentzFactor W * (W 0 / W 4)) * W 4 + (-lorentzFactor W * (W 0 / W 4)) *
        (fluidConsOfPrim γ W 2 - W 2 * fluidConsOfPrim γ W 4) = 0 := by
      simp only [fluidConsOfPrim_two, fluidConsOfPrim_four]; field_simp [hp]; ring
    linear_combination -(W 2) * hdot - h24

/-- Exact Tadmor `x`-flux potential identity for fluid states on `admissibleFluidConsSet γ`. -/
theorem fluidEntropyPotentialX_eq_fluxPotential {γ : ℝ} (hγ : 1 < γ) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) : fluidEntropyPotentialX γ U =
      fluxPotential (fluidFluxX γ) (fluidEntropyFluxX γ) (fluidEntropyVar γ) U := by
  simpa only [fluidEntropyPotentialX_def, fluidEntropyPotentialPrimX_def, fluidFluxX_def,
    fluidFluxPrimX_eq_dir, fluidEntropyFluxX_def, fluidEntropyFluxPrimX_def] using
    fluidEntropyPotentialDir_eq_fluxPotential hγ (Or.inl rfl) hU

/-- Exact Tadmor `y`-flux potential identity for fluid states on `admissibleFluidConsSet γ`. -/
theorem fluidEntropyPotentialY_eq_fluxPotential {γ : ℝ} (hγ : 1 < γ) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) : fluidEntropyPotentialY γ U =
      fluxPotential (fluidFluxY γ) (fluidEntropyFluxY γ) (fluidEntropyVar γ) U := by
  simpa only [fluidEntropyPotentialY_def, fluidEntropyPotentialPrimY_def, fluidFluxY_def,
    fluidFluxPrimY_eq_dir, fluidEntropyFluxY_def, fluidEntropyFluxPrimY_def] using
    fluidEntropyPotentialDir_eq_fluxPotential hγ (Or.inr rfl) hU

/-- Exact Tadmor `x`-flux potential identity for Maxwell states. -/
theorem maxwellEntropyPotentialX_eq_fluxPotential (χ κ : ℝ) (Um : Fin 8 → ℝ) :
    maxwellEntropyPotentialX χ κ Um =
      fluxPotential (maxwellFluxX χ κ) (maxwellEntropyFluxX χ κ) maxwellEntropyVar Um := by
  simp only [maxwellEntropyPotentialX_apply, fluxPotential_apply, maxwellEntropyFluxX_apply,
    maxwellEntropyVar_def]; ring

/-- Exact Tadmor `y`-flux potential identity for Maxwell states. -/
theorem maxwellEntropyPotentialY_eq_fluxPotential (χ κ : ℝ) (Um : Fin 8 → ℝ) :
    maxwellEntropyPotentialY χ κ Um =
      fluxPotential (maxwellFluxY χ κ) (maxwellEntropyFluxY χ κ) maxwellEntropyVar Um := by
  simp only [maxwellEntropyPotentialY_apply, fluxPotential_apply, maxwellEntropyFluxY_apply,
    maxwellEntropyVar_def]; ring

/-- Exact Tadmor `x`-flux potential identity for 18-component plasma states on `\Omega`. -/
theorem plasmaEntropyPotentialX_eq_fluxPotential {γi γe : ℝ} (hγi : 1 < γi) (hγe : 1 < γe)
    (χ κ : ℝ) {U : Fin 18 → ℝ} (hU : U ∈ admissiblePlasmaConsSet γi γe) :
    plasmaEntropyPotentialX γi γe χ κ U = fluxPotential (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) U := by
  rw [plasmaEntropyPotentialX_apply, fluidEntropyPotentialX_eq_fluxPotential hγi hU.1,
    fluidEntropyPotentialX_eq_fluxPotential hγe hU.2, maxwellEntropyPotentialX_eq_fluxPotential,
    fluxPotential_apply, fluxPotential_apply, fluxPotential_apply, fluxPotential_apply,
    plasmaEntropyVar_def, plasmaFluxX_def, fin18OfBlocks_dotProduct, plasmaEntropyFluxX_apply]; ring

/-- Exact Tadmor `y`-flux potential identity for 18-component plasma states on `\Omega`. -/
theorem plasmaEntropyPotentialY_eq_fluxPotential {γi γe : ℝ} (hγi : 1 < γi) (hγe : 1 < γe)
    (χ κ : ℝ) {U : Fin 18 → ℝ} (hU : U ∈ admissiblePlasmaConsSet γi γe) :
    plasmaEntropyPotentialY γi γe χ κ U = fluxPotential (plasmaFluxY γi γe χ κ)
      (plasmaEntropyFluxY γi γe χ κ) (plasmaEntropyVar γi γe) U := by
  rw [plasmaEntropyPotentialY_apply, fluidEntropyPotentialY_eq_fluxPotential hγi hU.1,
    fluidEntropyPotentialY_eq_fluxPotential hγe hU.2, maxwellEntropyPotentialY_eq_fluxPotential,
    fluxPotential_apply, fluxPotential_apply, fluxPotential_apply, fluxPotential_apply,
    plasmaEntropyVar_def, plasmaFluxY_def, fin18OfBlocks_dotProduct, plasmaEntropyFluxY_apply]; ring

/-- Exact Tadmor `x`-flux potential identity for the fluid-only plasma entropy variables. -/
theorem plasmaFluidEntropyPotentialX_eq_fluxPotential {γi γe : ℝ} (hγi : 1 < γi) (hγe : 1 < γe)
    (χ κ : ℝ) {U : Fin 18 → ℝ} (hU : U ∈ admissiblePlasmaConsSet γi γe) :
    plasmaFluidEntropyPotentialX γi γe U = fluxPotential (plasmaFluxX γi γe χ κ)
      (plasmaFluidEntropyFluxX γi γe) (plasmaFluidEntropyVar γi γe) U := by
  rw [plasmaFluidEntropyPotentialX_apply, fluidEntropyPotentialX_eq_fluxPotential hγi hU.1,
    fluidEntropyPotentialX_eq_fluxPotential hγe hU.2, fluxPotential_apply, fluxPotential_apply,
    fluxPotential_apply, plasmaFluidEntropyVar_def, plasmaFluxX_def, fin18OfBlocks_dotProduct,
    zero_dotProduct, plasmaFluidEntropyFluxX_apply]; ring

/-- Exact Tadmor `y`-flux potential identity for the fluid-only plasma entropy variables. -/
theorem plasmaFluidEntropyPotentialY_eq_fluxPotential {γi γe : ℝ} (hγi : 1 < γi) (hγe : 1 < γe)
    (χ κ : ℝ) {U : Fin 18 → ℝ} (hU : U ∈ admissiblePlasmaConsSet γi γe) :
    plasmaFluidEntropyPotentialY γi γe U = fluxPotential (plasmaFluxY γi γe χ κ)
      (plasmaFluidEntropyFluxY γi γe) (plasmaFluidEntropyVar γi γe) U := by
  rw [plasmaFluidEntropyPotentialY_apply, fluidEntropyPotentialY_eq_fluxPotential hγi hU.1,
    fluidEntropyPotentialY_eq_fluxPotential hγe hU.2, fluxPotential_apply, fluxPotential_apply,
    fluxPotential_apply, plasmaFluidEntropyVar_def, plasmaFluxY_def, fin18OfBlocks_dotProduct,
    zero_dotProduct, plasmaFluidEntropyFluxY_apply]; ring

/-- Second-order directional Fréchet derivative of `fluidEntropy γ` on `admissibleFluidConsSet γ`
expressed via `fluidEntropyVarPrimCLM` and the inverse conservative Jacobian. -/
theorem fderiv_fderiv_fluidEntropy_eq {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) (v : Fin 5 → ℝ) :
    fderiv ℝ (fderiv ℝ (fluidEntropy γ)) U v v =
      ((fluidEntropyVarPrimCLM γ (fluidPrimOfCons γ U))
        ((fluidPrimToConsCLE γ hγ (fluidPrimOfCons γ U)
          (admissibleFluidPrim_fluidPrimOfCons hU)).symm v)) ⬝ᵥ v := by
  have hev : fderiv ℝ (fluidEntropy γ) =ᶠ[𝓝 U] fun y ↦ dotProductCLM (fluidEntropyVar γ y) := by
    filter_upwards [(isOpen_admissibleFluidConsSet hγ).mem_nhds hU] with y hy
    exact (hasFDerivAt_fluidEntropy hγ hy).fderiv
  have hdV := (hasStrictFDerivAt_fluidEntropyVar hγ hU).hasFDerivAt
  have hd2 := ((dotProductCLMCLM.hasFDerivAt
    (x := fluidEntropyVar γ U)).comp U hdV).congr_of_eventuallyEq hev
  rw [hd2.fderiv]; simp only [ContinuousLinearMap.comp_apply, dotProductCLMCLM_apply]; rfl

end CalculusAndCompatibility

end Papers.arxiv_2310_09566
