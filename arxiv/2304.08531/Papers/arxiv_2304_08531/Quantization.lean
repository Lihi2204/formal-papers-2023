module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Trevyn Larson, Sarah Jones,
   Ray W. Simmonds, András Gyenis, Andrew Lucas, "Symplectic geometry and circuit quantization",
   arXiv:2304.08531 (v1), https://arxiv.org/abs/2304.08531, DOI:
   https://doi.org/10.1103/PRXQuantum.5.020309. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Sobolev.Circle.Derivative

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Circuit Quantization: Non-Compact CCRs, Canonical Transformations, and Periodic Flux

This module formalizes Section 3 (`\label{sec:qm}`) and the quantum canonical-transformation
invariance of spanning-forest coordinates (Appendix A, `\label{thm330}`) of Andrew Osborne,
Trevyn Larson, Sarah Jones, Ray W. Simmonds, András Gyenis, and Andrew Lucas, *"Symplectic
geometry and circuit quantization"* (`arXiv:2304.08531v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.08531».coord_hasTemperateGrowth`,
  `Papers.«arxiv-2304.08531».fluxOperator`,
  `Papers.«arxiv-2304.08531».coordDerivOp`,
  `Papers.«arxiv-2304.08531».chargeOperator`: non-compact flux multiplication operators
  $\hat{\Phi}_i$ and conjugate charge differentiation operators
  $\hat{Q}_j = -\mathrm{i}\hbar\,\partial/\partial\Phi_j$ on the Schwartz space
  $\mathcal{S}(\iota \to \mathbb{R}, \mathbb{C})$.
* `Papers.«arxiv-2304.08531».commutator_flux_charge`,
  `Papers.«arxiv-2304.08531».commutator_flux_flux`,
  `Papers.«arxiv-2304.08531».commutator_charge_charge`: canonical commutation relations
  $[\hat{\Phi}_i, \hat{Q}_j] = \mathrm{i}\hbar\delta_{ij}$,
  $[\hat{\Phi}_i, \hat{\Phi}_j] = 0$, and $[\hat{Q}_i, \hat{Q}_j] = 0$.
* `Papers.«arxiv-2304.08531».transformedFluxOp`,
  `Papers.«arxiv-2304.08531».transformedChargeOp`,
  `Papers.«arxiv-2304.08531».commutator_transformedFlux_transformedCharge`: invariance of the
  canonical commutation relations under invertible linear canonical transformations
  $\hat{\Phi}' = \Sigma^{-1}\hat{\Phi}$ and $\hat{Q}' = \Sigma^{\mathrm{T}}\hat{Q}$ relating
  different spanning-forest coordinate choices.
* `Papers.«arxiv-2304.08531».periodicFluxPhaseOp`,
  `Papers.«arxiv-2304.08531».periodicFluxPhaseHarmonicOp`,
  `Papers.«arxiv-2304.08531».norm_periodicFluxPhaseOp_zero`,
  `Papers.«arxiv-2304.08531».toContinuousMap_periodicFluxPhaseOp`: compact periodic-flux phase
  operators $\mathrm{e}^{2\pi\mathrm{i}\hat{\Phi}/\phi_0}$ (and general integer harmonics
  $\mathrm{e}^{2\pi\mathrm{i}m\hat{\Phi}/\phi_0}$) on the circle Sobolev spaces
  $H^s(\mathbb{R}/\phi_0\mathbb{Z}, \mathbb{C})$, their $L^2 = H^0$ isometry property, and their
  realization as pointwise multiplication by `fourier` on `AddCircle` for $s > 1/2$.
* `Papers.«arxiv-2304.08531».compactReducedChargeOp`,
  `Papers.«arxiv-2304.08531».compactReducedChargeOp_single`,
  `Papers.«arxiv-2304.08531».commutator_periodicFluxPhase_compactCharge`: the reduced Cooper-pair
  charge operator $\hat{Q}/(2e) = -\mathrm{i}(\phi_0/(2\pi))\,\mathrm{d}/\mathrm{d}\Phi$, its
  quantized integer spectrum on Fourier modes, and the compact phase-charge commutation relation
  $[\mathrm{e}^{2\pi\mathrm{i}\hat{\Phi}/\phi_0}, \hat{Q}/(2e)] =
  -\mathrm{e}^{2\pi\mathrm{i}\hat{\Phi}/\phi_0}$.

## Source correspondence

* Section 3 (`\label{sec:qm}`), Eqs. (3.1)–(3.3): non-compact canonical quantization on
  $\mathcal{S}(\iota \to \mathbb{R}, \mathbb{C})$ (`fluxOperator`, `chargeOperator`,
  `commutator_flux_charge`, `commutator_flux_flux`, `commutator_charge_charge`).
* Appendix A (`\label{thm330}`), spanning-tree basis change $\mathbf{Q}' = \mathbf{Q}\Sigma$,
  $\boldsymbol{\Phi}' = \Sigma^{-1}\boldsymbol{\Phi}$: `transformedFluxOp`,
  `transformedChargeOp`, and `commutator_transformedFlux_transformedCharge`.
* Section 3 (`\label{sec:qm}`), Eqs. (3.4)–(3.5) and Cooper-pair charge quantization:
  `periodicFluxPhaseOp`, `periodicFluxPhaseHarmonicOp`, `compactReducedChargeOp`,
  `compactReducedChargeOp_single`, and `commutator_periodicFluxPhase_compactCharge`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_08531

section NonCompactQuantization

variable {ι : Type*}

/-- The `i`-th coordinate projection `(ι → ℝ) → ℂ` as a continuous `ℝ`-linear map. -/
private def coordCLM (i : ι) : (ι → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) i)

private theorem coordCLM_apply (i : ι) (x : ι → ℝ) : coordCLM i x = (x i : ℂ) :=
  rfl

variable [Fintype ι]

/-- Every coordinate projection `x ↦ (x i : ℂ)` on `ι → ℝ` has temperate growth. -/
theorem coord_hasTemperateGrowth (i : ι) :
    Function.HasTemperateGrowth (fun x : ι → ℝ ↦ (x i : ℂ)) :=
  (coordCLM i).hasTemperateGrowth

/-- The non-compact flux position operator $\hat{\Phi}_i$ on the Schwartz space
$\mathcal{S}(\iota \to \mathbb{R}, \mathbb{C})$, acting by pointwise multiplication by the `i`-th
flux coordinate. -/
@[expose]
def fluxOperator (i : ι) :
    SchwartzMap (ι → ℝ) ℂ →L[ℂ] SchwartzMap (ι → ℝ) ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ι → ℝ ↦ (x i : ℂ))

theorem fluxOperator_def (i : ι) :
    fluxOperator i = SchwartzMap.smulLeftCLM ℂ (fun x : ι → ℝ ↦ (x i : ℂ)) :=
  rfl

@[simp]
theorem fluxOperator_apply (i : ι) (ψ : SchwartzMap (ι → ℝ) ℂ) (x : ι → ℝ) :
    fluxOperator i ψ x = (x i : ℂ) * ψ x := by
  rw [fluxOperator, SchwartzMap.smulLeftCLM_apply_apply (coord_hasTemperateGrowth i),
    smul_eq_mul]

private theorem fderiv_coord_mul_apply (i : ι) (ψ : SchwartzMap (ι → ℝ) ℂ) (x v : ι → ℝ) :
    fderiv ℝ (fun y : ι → ℝ ↦ (y i : ℂ) * ψ y) x v =
      (x i : ℂ) * fderiv ℝ ψ x v + ψ x * (v i : ℂ) := by
  have h1 : HasFDerivAt (fun y : ι → ℝ ↦ (y i : ℂ)) (coordCLM i) x :=
    (coordCLM i).hasFDerivAt
  have h2 : HasFDerivAt ψ (fderiv ℝ ψ x) x := ψ.differentiableAt.hasFDerivAt
  have hmul : HasFDerivAt ((fun y : ι → ℝ ↦ (y i : ℂ)) * ⇑ψ)
      ((x i : ℂ) • fderiv ℝ ψ x + ψ x • coordCLM i) x :=
    h1.mul h2
  have hf : fderiv ℝ (fun y : ι → ℝ ↦ (y i : ℂ) * ψ y) x =
      (x i : ℂ) • fderiv ℝ ψ x + ψ x • coordCLM i :=
    hmul.fderiv
  rw [hf]
  simp [coordCLM_apply]

/-- **Commutativity of flux operators**: $[\hat{\Phi}_i, \hat{\Phi}_j] = 0$ on
$\mathcal{S}(\iota \to \mathbb{R}, \mathbb{C})$. -/
theorem commutator_flux_flux (i j : ι) (ψ : SchwartzMap (ι → ℝ) ℂ) :
    fluxOperator i (fluxOperator j ψ) - fluxOperator j (fluxOperator i ψ) = 0 := by
  ext x
  simp only [sub_apply, fluxOperator_apply, zero_apply]
  ring

variable [DecidableEq ι]

/-- The coordinate directional derivative $\partial / \partial \Phi_j$ as a continuous
`ℂ`-linear operator on the Schwartz space $\mathcal{S}(\iota \to \mathbb{R}, \mathbb{C})$. -/
@[expose]
def coordDerivOp (j : ι) :
    SchwartzMap (ι → ℝ) ℂ →L[ℂ] SchwartzMap (ι → ℝ) ℂ :=
  (SchwartzMap.evalCLM ℂ (ι → ℝ) ℂ (Pi.single j (1 : ℝ))).comp
    (SchwartzMap.fderivCLM ℂ (ι → ℝ) ℂ)

theorem coordDerivOp_def (j : ι) :
    coordDerivOp j = (SchwartzMap.evalCLM ℂ (ι → ℝ) ℂ (Pi.single j (1 : ℝ))).comp
      (SchwartzMap.fderivCLM ℂ (ι → ℝ) ℂ) :=
  rfl

@[simp]
theorem coordDerivOp_apply (j : ι) (ψ : SchwartzMap (ι → ℝ) ℂ) (x : ι → ℝ) :
    coordDerivOp j ψ x = fderiv ℝ ψ x (Pi.single j 1) :=
  rfl

/-- The conjugate charge momentum operator $\hat{Q}_j = -\mathrm{i}\hbar\,\partial/\partial\Phi_j$
on the Schwartz space $\mathcal{S}(\iota \to \mathbb{R}, \mathbb{C})$. -/
@[expose]
def chargeOperator (ħ : ℝ) (j : ι) :
    SchwartzMap (ι → ℝ) ℂ →L[ℂ] SchwartzMap (ι → ℝ) ℂ :=
  (-Complex.I * (ħ : ℂ)) • coordDerivOp j

theorem chargeOperator_def (ħ : ℝ) (j : ι) :
    chargeOperator ħ j = (-Complex.I * (ħ : ℂ)) • coordDerivOp j :=
  rfl

@[simp]
theorem chargeOperator_apply (ħ : ℝ) (j : ι) (ψ : SchwartzMap (ι → ℝ) ℂ) (x : ι → ℝ) :
    chargeOperator ħ j ψ x = -Complex.I * (ħ : ℂ) * fderiv ℝ ψ x (Pi.single j 1) := by
  simp [chargeOperator]

/-- **Canonical commutation relations for flux and charge**:
$[\hat{\Phi}_i, \hat{Q}_j]\psi = \mathrm{i}\hbar\delta_{ij}\psi$ on
$\mathcal{S}(\iota \to \mathbb{R}, \mathbb{C})$. -/
theorem commutator_flux_charge (ħ : ℝ) (i j : ι) (ψ : SchwartzMap (ι → ℝ) ℂ) :
    fluxOperator i (chargeOperator ħ j ψ) - chargeOperator ħ j (fluxOperator i ψ) =
      if i = j then (Complex.I * (ħ : ℂ)) • ψ else 0 := by
  ext x
  have hfun : (fluxOperator i ψ : (ι → ℝ) → ℂ) = fun y : ι → ℝ ↦ (y i : ℂ) * ψ y :=
    SchwartzMap.smulLeftCLM_apply (coord_hasTemperateGrowth i) ψ
  simp only [sub_apply, fluxOperator_apply, chargeOperator_apply, hfun,
    fderiv_coord_mul_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Pi.single_eq_same, Complex.ofReal_one, mul_one,
      smul_apply, smul_eq_mul]
    ring
  · simp only [hij, ↓reduceIte, Pi.single_eq_of_ne hij, Complex.ofReal_zero, mul_zero,
      add_zero, zero_apply]
    ring

private theorem fderiv_coordDerivOp_apply (j : ι) (ψ : SchwartzMap (ι → ℝ) ℂ) (x w : ι → ℝ) :
    fderiv ℝ (coordDerivOp j ψ) x w = fderiv ℝ (fderiv ℝ ψ) x w (Pi.single j 1) := by
  let ev : ((ι → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ))
  have hd : HasFDerivAt (SchwartzMap.fderivCLM ℝ (ι → ℝ) ℂ ψ)
      (fderiv ℝ (SchwartzMap.fderivCLM ℝ (ι → ℝ) ℂ ψ) x) x :=
    (SchwartzMap.fderivCLM ℝ (ι → ℝ) ℂ ψ).differentiableAt.hasFDerivAt
  have hev : HasFDerivAt (ev ∘ (SchwartzMap.fderivCLM ℝ (ι → ℝ) ℂ ψ))
      (ev.comp (fderiv ℝ (SchwartzMap.fderivCLM ℝ (ι → ℝ) ℂ ψ) x)) x :=
    ev.hasFDerivAt.comp x hd
  have hfun : (ev ∘ (SchwartzMap.fderivCLM ℝ (ι → ℝ) ℂ ψ)) = ⇑(coordDerivOp j ψ) :=
    rfl
  rw [hfun] at hev
  rw [hev.fderiv]
  rfl

/-- **Commutativity of charge operators**: $[\hat{Q}_i, \hat{Q}_j] = 0$ on
$\mathcal{S}(\iota \to \mathbb{R}, \mathbb{C})$, following from symmetry of the second Fréchet
derivative on Schwartz functions. -/
theorem commutator_charge_charge (ħ : ℝ) (i j : ι) (ψ : SchwartzMap (ι → ℝ) ℂ) :
    chargeOperator ħ i (chargeOperator ħ j ψ) -
      chargeOperator ħ j (chargeOperator ħ i ψ) = 0 := by
  ext x
  have hsymm : fderiv ℝ (fderiv ℝ ψ) x (Pi.single i 1) (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ ψ) x (Pi.single j 1) (Pi.single i 1) :=
    (ContDiffAt.isSymmSndFDerivAt (𝕜 := ℝ) (n := 2)
      ((ψ.smooth 2).contDiffAt (x := x)) (by simp)).eq _ _
  have hcd (k : ι) :
      fderiv ℝ (chargeOperator ħ k ψ) x =
        (-Complex.I * (ħ : ℂ)) • fderiv ℝ (coordDerivOp k ψ) x := by
    change fderiv ℝ ((-Complex.I * (ħ : ℂ)) • ⇑(coordDerivOp k ψ)) x = _
    exact fderiv_const_smul (coordDerivOp k ψ).differentiableAt (-Complex.I * (ħ : ℂ))
  simp only [sub_apply, chargeOperator_apply, hcd, smul_apply,
    smul_eq_mul, fderiv_coordDerivOp_apply, hsymm, sub_self, zero_apply]

/-- Flux operators transformed under an invertible spanning-forest coordinate matrix $S$:
$\hat{\Phi}'_i = \sum_k (S^{-1})_{ik} \hat{\Phi}_k$. -/
@[expose]
def transformedFluxOp (S : Matrix ι ι ℝ) (i : ι) :
    SchwartzMap (ι → ℝ) ℂ →L[ℂ] SchwartzMap (ι → ℝ) ℂ :=
  ∑ k, (S⁻¹ i k : ℂ) • fluxOperator k

theorem transformedFluxOp_def (S : Matrix ι ι ℝ) (i : ι) :
    transformedFluxOp S i = ∑ k, (S⁻¹ i k : ℂ) • fluxOperator k :=
  rfl

@[simp]
theorem transformedFluxOp_apply (S : Matrix ι ι ℝ) (i : ι) (ψ : SchwartzMap (ι → ℝ) ℂ) :
    transformedFluxOp S i ψ = ∑ k, (S⁻¹ i k : ℂ) • fluxOperator k ψ := by
  simp [transformedFluxOp]

/-- Charge operators transformed under a spanning-forest coordinate matrix $S$:
$\hat{Q}'_j = \sum_k S_{kj} \hat{Q}_k$. -/
@[expose]
def transformedChargeOp (S : Matrix ι ι ℝ) (ħ : ℝ) (j : ι) :
    SchwartzMap (ι → ℝ) ℂ →L[ℂ] SchwartzMap (ι → ℝ) ℂ :=
  ∑ k, (S k j : ℂ) • chargeOperator ħ k

theorem transformedChargeOp_def (S : Matrix ι ι ℝ) (ħ : ℝ) (j : ι) :
    transformedChargeOp S ħ j = ∑ k, (S k j : ℂ) • chargeOperator ħ k :=
  rfl

@[simp]
theorem transformedChargeOp_apply (S : Matrix ι ι ℝ) (ħ : ℝ) (j : ι)
    (ψ : SchwartzMap (ι → ℝ) ℂ) :
    transformedChargeOp S ħ j ψ = ∑ k, (S k j : ℂ) • chargeOperator ħ k ψ := by
  simp [transformedChargeOp]

/-- **Canonical-transformation invariance of CCRs**: for any invertible coordinate transformation
matrix $S$, the transformed operators $\hat{\Phi}'_i = \sum_k (S^{-1})_{ik}\hat{\Phi}_k$
and $\hat{Q}'_j = \sum_k S_{kj}\hat{Q}_k$ satisfy
$[\hat{\Phi}'_i, \hat{Q}'_j]\psi = \mathrm{i}\hbar\delta_{ij}\psi$. -/
theorem commutator_transformedFlux_transformedCharge (S : Matrix ι ι ℝ) [Invertible S]
    (ħ : ℝ) (i j : ι) (ψ : SchwartzMap (ι → ℝ) ℂ) :
    transformedFluxOp S i (transformedChargeOp S ħ j ψ) -
      transformedChargeOp S ħ j (transformedFluxOp S i ψ) =
      if i = j then (Complex.I * (ħ : ℂ)) • ψ else 0 := by
  have h1 : transformedFluxOp S i (transformedChargeOp S ħ j ψ) =
      ∑ k, ∑ l, ((S⁻¹ i k : ℂ) * (S l j : ℂ)) •
        fluxOperator k (chargeOperator ħ l ψ) := by
    rw [transformedFluxOp_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [transformedChargeOp_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_smul]
  have h2 : transformedChargeOp S ħ j (transformedFluxOp S i ψ) =
      ∑ k, ∑ l, ((S⁻¹ i k : ℂ) * (S l j : ℂ)) •
        chargeOperator ħ l (fluxOperator k ψ) := by
    rw [transformedChargeOp_apply]
    trans (∑ l, ∑ k, ((S⁻¹ i k : ℂ) * (S l j : ℂ)) •
        chargeOperator ħ l (fluxOperator k ψ))
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [transformedFluxOp_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_smul, mul_comm]
    · exact Finset.sum_comm
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hcomm : (∑ k, ((∑ l, ((S⁻¹ i k : ℂ) * (S l j : ℂ)) •
        fluxOperator k (chargeOperator ħ l ψ)) -
      (∑ l, ((S⁻¹ i k : ℂ) * (S l j : ℂ)) •
        chargeOperator ħ l (fluxOperator k ψ)))) =
      (∑ k, (S⁻¹ i k : ℂ) * (S k j : ℂ)) • ((Complex.I * (ħ : ℂ)) • ψ) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ l : ι,
        ((S⁻¹ i k : ℂ) * (S l j : ℂ)) • fluxOperator k (chargeOperator ħ l ψ) -
          ((S⁻¹ i k : ℂ) * (S l j : ℂ)) • chargeOperator ħ l (fluxOperator k ψ) =
          if l = k then ((S⁻¹ i k : ℂ) * (S k j : ℂ)) • ((Complex.I * (ħ : ℂ)) • ψ) else 0 := by
      intro l
      rw [← smul_sub, commutator_flux_charge]
      by_cases hlk : l = k
      · subst hlk
        simp
      · have hkl : k ≠ l := Ne.symm hlk
        simp [hlk, hkl]
    simp [hinner]
  rw [hcomm]
  have hmat : (∑ k, (S⁻¹ i k : ℂ) * (S k j : ℂ)) = if i = j then (1 : ℂ) else 0 := by
    have hreal : ∑ k, S⁻¹ i k * S k j = (S⁻¹ * S) i j :=
      (Matrix.mul_apply (M := S⁻¹) (N := S)).symm
    rw [Matrix.inv_mul_of_invertible, Matrix.one_apply] at hreal
    have hcast : ((∑ k, S⁻¹ i k * S k j : ℝ) : ℂ) =
        ((if i = j then (1 : ℝ) else 0 : ℝ) : ℂ) :=
      congrArg Complex.ofReal hreal
    rw [apply_ite Complex.ofReal] at hcast
    simpa [Complex.ofReal_sum] using hcast
  rw [hmat]
  split_ifs <;> simp

/-- Transformed flux operators commute: $[\hat{\Phi}'_i, \hat{\Phi}'_j] = 0$. -/
theorem commutator_transformedFlux_transformedFlux (S : Matrix ι ι ℝ) (i j : ι)
    (ψ : SchwartzMap (ι → ℝ) ℂ) :
    transformedFluxOp S i (transformedFluxOp S j ψ) -
      transformedFluxOp S j (transformedFluxOp S i ψ) = 0 := by
  have h1 : transformedFluxOp S i (transformedFluxOp S j ψ) =
      ∑ k, ∑ l, ((S⁻¹ i k : ℂ) * (S⁻¹ j l : ℂ)) •
        fluxOperator k (fluxOperator l ψ) := by
    rw [transformedFluxOp_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [transformedFluxOp_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_smul]
  have h2 : transformedFluxOp S j (transformedFluxOp S i ψ) =
      ∑ k, ∑ l, ((S⁻¹ i k : ℂ) * (S⁻¹ j l : ℂ)) •
        fluxOperator k (fluxOperator l ψ) := by
    rw [transformedFluxOp_apply]
    trans (∑ l, ∑ k, ((S⁻¹ i k : ℂ) * (S⁻¹ j l : ℂ)) •
        fluxOperator k (fluxOperator l ψ))
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [transformedFluxOp_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_smul, mul_comm]
      have hcomm : fluxOperator l (fluxOperator k ψ) = fluxOperator k (fluxOperator l ψ) :=
        sub_eq_zero.mp (commutator_flux_flux l k ψ)
      rw [hcomm]
    · exact Finset.sum_comm
  rw [h1, h2, sub_self]

/-- Transformed charge operators commute: $[\hat{Q}'_i, \hat{Q}'_j] = 0$. -/
theorem commutator_transformedCharge_transformedCharge (S : Matrix ι ι ℝ) (ħ : ℝ) (i j : ι)
    (ψ : SchwartzMap (ι → ℝ) ℂ) :
    transformedChargeOp S ħ i (transformedChargeOp S ħ j ψ) -
      transformedChargeOp S ħ j (transformedChargeOp S ħ i ψ) = 0 := by
  have h1 : transformedChargeOp S ħ i (transformedChargeOp S ħ j ψ) =
      ∑ k, ∑ l, ((S k i : ℂ) * (S l j : ℂ)) •
        chargeOperator ħ k (chargeOperator ħ l ψ) := by
    rw [transformedChargeOp_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [transformedChargeOp_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_smul]
  have h2 : transformedChargeOp S ħ j (transformedChargeOp S ħ i ψ) =
      ∑ k, ∑ l, ((S k i : ℂ) * (S l j : ℂ)) •
        chargeOperator ħ k (chargeOperator ħ l ψ) := by
    rw [transformedChargeOp_apply]
    trans (∑ l, ∑ k, ((S k i : ℂ) * (S l j : ℂ)) •
        chargeOperator ħ k (chargeOperator ħ l ψ))
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [transformedChargeOp_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_smul, mul_comm]
      have hcomm :
          chargeOperator ħ l (chargeOperator ħ k ψ) =
            chargeOperator ħ k (chargeOperator ħ l ψ) :=
        sub_eq_zero.mp (commutator_charge_charge ħ l k ψ)
      rw [hcomm]
    · exact Finset.sum_comm
  rw [h1, h2, sub_self]

end NonCompactQuantization

section CompactPeriodicQuantization

/-- The fundamental periodic-flux phase operator $\mathrm{e}^{2\pi\mathrm{i}\hat{\Phi}/\phi_0}$
on the circle Sobolev space $H^s(\mathbb{R}/\phi_0\mathbb{Z}, \mathbb{C})$, shifting Fourier
coefficients by $+1$. -/
@[expose]
def periodicFluxPhaseOp (s : ℝ) :
    TauCeti.CircleSobolev s ℂ →L[ℂ] TauCeti.CircleSobolev s ℂ :=
  let hmem (a : TauCeti.CircleSobolev s ℂ) :
      Memℓp (fun n ↦ TauCeti.CircleSobolev.weight s n • a.coeff (n - 1)) 2 := by
    have h : Memℓp (fun n ↦ TauCeti.CircleSobolev.weight s (n - 1) • a.coeff (n - 1)) 2 := by
      have ha := a.memℓp_weight_smul_coeff
      rw [memℓp_gen_iff (by norm_num)] at ha ⊢
      exact (Equiv.subRight (1 : ℤ)).summable_iff.2 ha
    refine (h.const_smul (TauCeti.CircleSobolev.weight |s| 1)).mono' fun n ↦ ?_
    simp only [Pi.smul_apply, norm_smul, TauCeti.CircleSobolev.norm_weight, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa using TauCeti.CircleSobolev.weight_add_le s 1 (n - 1)
  LinearMap.mkContinuous
    { toFun a := ⟨fun n ↦ a.coeff (n - 1), hmem a⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    (TauCeti.CircleSobolev.weight |s| 1) fun a ↦ by
      have hw (n : ℤ) :
          TauCeti.CircleSobolev.weight s n * ‖a.coeff (n - 1)‖ ≤
            TauCeti.CircleSobolev.weight |s| 1 *
              (TauCeti.CircleSobolev.weight s (n - 1) * ‖a.coeff (n - 1)‖) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simpa using TauCeti.CircleSobolev.weight_add_le s 1 (n - 1)
      have ha :
          HasSum (fun n ↦ (TauCeti.CircleSobolev.weight s (n - 1) * ‖a.coeff (n - 1)‖) ^ 2)
            (‖a‖ ^ 2) :=
        (Equiv.subRight (1 : ℤ)).hasSum_iff.2
          (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff a)
      have hle :
          ‖(⟨fun n ↦ a.coeff (n - 1), hmem a⟩ : TauCeti.CircleSobolev s ℂ)‖ ^ 2 ≤
            (TauCeti.CircleSobolev.weight |s| 1 * ‖a‖) ^ 2 := by
        rw [mul_pow]
        refine hasSum_le (fun n ↦ ?_)
          (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff _) (ha.mul_left _)
        rw [← mul_pow]
        exact pow_le_pow_left₀
          (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg s n) (norm_nonneg _)) (hw n) 2
      exact (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)) two_ne_zero).1 hle

@[simp]
theorem coeff_periodicFluxPhaseOp (s : ℝ) (a : TauCeti.CircleSobolev s ℂ) (n : ℤ) :
    (periodicFluxPhaseOp s a).coeff n = a.coeff (n - 1) :=
  rfl

/-- Sobolev norm bound for the periodic-flux phase operator via Peetre's inequality. -/
theorem norm_periodicFluxPhaseOp_le (s : ℝ) (a : TauCeti.CircleSobolev s ℂ) :
    ‖periodicFluxPhaseOp s a‖ ≤ TauCeti.CircleSobolev.weight |s| 1 * ‖a‖ := by
  have hw (n : ℤ) :
      TauCeti.CircleSobolev.weight s n * ‖a.coeff (n - 1)‖ ≤
        TauCeti.CircleSobolev.weight |s| 1 *
          (TauCeti.CircleSobolev.weight s (n - 1) * ‖a.coeff (n - 1)‖) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (a.coeff (n - 1)))
    simpa using TauCeti.CircleSobolev.weight_add_le s 1 (n - 1)
  have ha :
      HasSum (fun n ↦ (TauCeti.CircleSobolev.weight s (n - 1) * ‖a.coeff (n - 1)‖) ^ 2)
        (‖a‖ ^ 2) :=
    (Equiv.subRight (1 : ℤ)).hasSum_iff.2
      (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff a)
  have hle :
      ‖periodicFluxPhaseOp s a‖ ^ 2 ≤ (TauCeti.CircleSobolev.weight |s| 1 * ‖a‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun n ↦ ?_)
      (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff (periodicFluxPhaseOp s a))
      (ha.mul_left _)
    rw [coeff_periodicFluxPhaseOp, ← mul_pow]
    exact pow_le_pow_left₀
      (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg s n) (norm_nonneg _)) (hw n) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)) two_ne_zero).1 hle

@[simp]
theorem periodicFluxPhaseOp_single (s : ℝ) (n : ℤ) (c : ℂ) :
    periodicFluxPhaseOp s (TauCeti.CircleSobolev.single n c) =
      TauCeti.CircleSobolev.single (n + 1) c := by
  refine TauCeti.CircleSobolev.ext (funext fun m ↦ ?_)
  simp only [coeff_periodicFluxPhaseOp, TauCeti.CircleSobolev.coeff_single, Pi.single_apply,
    sub_eq_iff_eq_add]

/-- On $L^2 = H^0(\mathbb{R}/\phi_0\mathbb{Z}, \mathbb{C})$, the periodic-flux phase operator
$\mathrm{e}^{2\pi\mathrm{i}\hat{\Phi}/\phi_0}$ is isometric. -/
theorem norm_periodicFluxPhaseOp_zero (a : TauCeti.CircleSobolev 0 ℂ) :
    ‖periodicFluxPhaseOp 0 a‖ = ‖a‖ := by
  have h1 : HasSum (fun n : ℤ ↦ ‖a.coeff (n - 1)‖ ^ 2) (‖periodicFluxPhaseOp 0 a‖ ^ 2) := by
    simpa [TauCeti.CircleSobolev.weight_zero_left] using
      TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff (periodicFluxPhaseOp 0 a)
  have h2 : HasSum (fun n : ℤ ↦ ‖a.coeff (n - 1)‖ ^ 2) (‖a‖ ^ 2) := by
    have h := (Equiv.subRight (1 : ℤ)).hasSum_iff.2
      (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff a)
    simpa only [Function.comp_def, Equiv.subRight_apply, TauCeti.CircleSobolev.weight_zero_left,
      one_mul] using h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h1.unique h2)

/-- For $s > 1/2$, `periodicFluxPhaseOp` acts on continuous representatives on
$\mathbb{R}/\phi_0\mathbb{Z}$ as pointwise multiplication by the fundamental Fourier mode
$\Phi \mapsto \mathrm{e}^{2\pi\mathrm{i}\Phi/\phi_0}$. -/
theorem toContinuousMap_periodicFluxPhaseOp (φ₀ : ℝ) [Fact (0 < φ₀)] {s : ℝ}
    (hs : 1 / 2 < s) (a : TauCeti.CircleSobolev s ℂ) (Φ : AddCircle φ₀) :
    TauCeti.CircleSobolev.toContinuousMap φ₀ hs (periodicFluxPhaseOp s a) Φ =
      fourier 1 Φ * TauCeti.CircleSobolev.toContinuousMap φ₀ hs a Φ := by
  have hsum : HasSum (fun n ↦ TauCeti.CircleSobolev.single n (a.coeff n)) a :=
    TauCeti.CircleSobolev.hasSum_single a
  have hLHS :
      HasSum
        (fun n ↦ TauCeti.CircleSobolev.toContinuousMap φ₀ hs
          (periodicFluxPhaseOp s (TauCeti.CircleSobolev.single n (a.coeff n))) Φ)
        (TauCeti.CircleSobolev.toContinuousMap φ₀ hs (periodicFluxPhaseOp s a) Φ) :=
    hsum.mapL ((ContinuousMap.evalCLM ℂ Φ).comp
      ((TauCeti.CircleSobolev.toContinuousMap φ₀ hs).comp (periodicFluxPhaseOp s)))
  have hRHS :
      HasSum (fun n ↦ fourier 1 Φ * (fourier n Φ * a.coeff n))
        (fourier 1 Φ * TauCeti.CircleSobolev.toContinuousMap φ₀ hs a Φ) := by
    have hbase := hsum.mapL ((ContinuousMap.evalCLM ℂ Φ).comp
      (TauCeti.CircleSobolev.toContinuousMap φ₀ hs))
    simpa [TauCeti.CircleSobolev.toContinuousMap_single] using
      hbase.mul_left (fourier 1 Φ)
  have hterm :
      (fun n ↦ TauCeti.CircleSobolev.toContinuousMap φ₀ hs
        (periodicFluxPhaseOp s (TauCeti.CircleSobolev.single n (a.coeff n))) Φ) =
      (fun n ↦ fourier 1 Φ * (fourier n Φ * a.coeff n)) := by
    funext n
    rw [periodicFluxPhaseOp_single, TauCeti.CircleSobolev.toContinuousMap_single]
    change fourier (n + 1) Φ * a.coeff n = _
    rw [add_comm, fourier_add, mul_assoc]
  rw [hterm] at hLHS
  exact hLHS.unique hRHS

/-- Continuous-map form of `toContinuousMap_periodicFluxPhaseOp`. -/
theorem toContinuousMap_periodicFluxPhaseOp_eq (φ₀ : ℝ) [Fact (0 < φ₀)] {s : ℝ}
    (hs : 1 / 2 < s) (a : TauCeti.CircleSobolev s ℂ) :
    TauCeti.CircleSobolev.toContinuousMap φ₀ hs (periodicFluxPhaseOp s a) =
      fourier 1 * TauCeti.CircleSobolev.toContinuousMap φ₀ hs a :=
  ContinuousMap.ext fun Φ ↦ toContinuousMap_periodicFluxPhaseOp φ₀ hs a Φ

/-- The general integer-harmonic periodic-flux phase operator
$\mathrm{e}^{2\pi\mathrm{i}m\hat{\Phi}/\phi_0}$ ($m \in \mathbb{Z}$) on
$H^s(\mathbb{R}/\phi_0\mathbb{Z}, \mathbb{C})$, shifting Fourier coefficients by $+m$. -/
@[expose]
def periodicFluxPhaseHarmonicOp (m : ℤ) (s : ℝ) :
    TauCeti.CircleSobolev s ℂ →L[ℂ] TauCeti.CircleSobolev s ℂ :=
  let hmem (a : TauCeti.CircleSobolev s ℂ) :
      Memℓp (fun n ↦ TauCeti.CircleSobolev.weight s n • a.coeff (n - m)) 2 := by
    have h : Memℓp (fun n ↦ TauCeti.CircleSobolev.weight s (n - m) • a.coeff (n - m)) 2 := by
      have ha := a.memℓp_weight_smul_coeff
      rw [memℓp_gen_iff (by norm_num)] at ha ⊢
      exact (Equiv.subRight m).summable_iff.2 ha
    refine (h.const_smul (TauCeti.CircleSobolev.weight |s| m)).mono' fun n ↦ ?_
    simp only [Pi.smul_apply, norm_smul, TauCeti.CircleSobolev.norm_weight, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa using TauCeti.CircleSobolev.weight_add_le s m (n - m)
  LinearMap.mkContinuous
    { toFun a := ⟨fun n ↦ a.coeff (n - m), hmem a⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    (TauCeti.CircleSobolev.weight |s| m) fun a ↦ by
      have hw (n : ℤ) :
          TauCeti.CircleSobolev.weight s n * ‖a.coeff (n - m)‖ ≤
            TauCeti.CircleSobolev.weight |s| m *
              (TauCeti.CircleSobolev.weight s (n - m) * ‖a.coeff (n - m)‖) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simpa using TauCeti.CircleSobolev.weight_add_le s m (n - m)
      have ha :
          HasSum (fun n ↦ (TauCeti.CircleSobolev.weight s (n - m) * ‖a.coeff (n - m)‖) ^ 2)
            (‖a‖ ^ 2) :=
        (Equiv.subRight m).hasSum_iff.2
          (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff a)
      have hle :
          ‖(⟨fun n ↦ a.coeff (n - m), hmem a⟩ : TauCeti.CircleSobolev s ℂ)‖ ^ 2 ≤
            (TauCeti.CircleSobolev.weight |s| m * ‖a‖) ^ 2 := by
        rw [mul_pow]
        refine hasSum_le (fun n ↦ ?_)
          (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff _) (ha.mul_left _)
        rw [← mul_pow]
        exact pow_le_pow_left₀
          (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg s n) (norm_nonneg _)) (hw n) 2
      exact (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)) two_ne_zero).1 hle

@[simp]
theorem coeff_periodicFluxPhaseHarmonicOp (m : ℤ) (s : ℝ)
    (a : TauCeti.CircleSobolev s ℂ) (n : ℤ) :
    (periodicFluxPhaseHarmonicOp m s a).coeff n = a.coeff (n - m) :=
  rfl

@[simp]
theorem periodicFluxPhaseHarmonicOp_single (m n : ℤ) (s : ℝ) (c : ℂ) :
    periodicFluxPhaseHarmonicOp m s (TauCeti.CircleSobolev.single n c) =
      TauCeti.CircleSobolev.single (n + m) c := by
  refine TauCeti.CircleSobolev.ext (funext fun p ↦ ?_)
  simp only [coeff_periodicFluxPhaseHarmonicOp, TauCeti.CircleSobolev.coeff_single,
    Pi.single_apply, sub_eq_iff_eq_add]

@[simp]
theorem periodicFluxPhaseHarmonicOp_zero (s : ℝ) (a : TauCeti.CircleSobolev s ℂ) :
    periodicFluxPhaseHarmonicOp 0 s a = a :=
  TauCeti.CircleSobolev.ext (funext fun n ↦ by simp)

theorem periodicFluxPhaseHarmonicOp_one (s : ℝ) :
    periodicFluxPhaseHarmonicOp 1 s = periodicFluxPhaseOp s :=
  ContinuousLinearMap.ext fun _ ↦ TauCeti.CircleSobolev.ext (funext fun _ ↦ rfl)

/-- Group composition law for periodic-flux phase harmonics:
$\mathrm{e}^{2\pi\mathrm{i}(m_1+m_2)\hat{\Phi}/\phi_0} =
\mathrm{e}^{2\pi\mathrm{i}m_1\hat{\Phi}/\phi_0}\mathrm{e}^{2\pi\mathrm{i}m_2\hat{\Phi}/\phi_0}$. -/
theorem periodicFluxPhaseHarmonicOp_add (m₁ m₂ : ℤ) (s : ℝ)
    (a : TauCeti.CircleSobolev s ℂ) :
    periodicFluxPhaseHarmonicOp (m₁ + m₂) s a =
      periodicFluxPhaseHarmonicOp m₁ s (periodicFluxPhaseHarmonicOp m₂ s a) :=
  TauCeti.CircleSobolev.ext (funext fun n ↦ by simp [sub_sub])

/-- The reduced Cooper-pair charge operator
$\hat{Q}/(2e) = -\mathrm{i}\frac{\phi_0}{2\pi}\frac{\mathrm{d}}{\mathrm{d}\Phi} :
H^{s+1}(\mathbb{R}/\phi_0\mathbb{Z}, \mathbb{C}) \to
H^s(\mathbb{R}/\phi_0\mathbb{Z}, \mathbb{C})$. -/
@[expose]
def compactReducedChargeOp (φ₀ : ℝ) [Fact (0 < φ₀)] (s : ℝ) :
    TauCeti.CircleSobolev (s + 1) ℂ →L[ℂ] TauCeti.CircleSobolev s ℂ :=
  (-Complex.I * ((φ₀ / (2 * Real.pi) : ℝ) : ℂ)) •
    TauCeti.CircleSobolev.derivative φ₀ le_rfl

theorem compactReducedChargeOp_def (φ₀ : ℝ) [Fact (0 < φ₀)] (s : ℝ) :
    compactReducedChargeOp φ₀ s =
      (-Complex.I * ((φ₀ / (2 * Real.pi) : ℝ) : ℂ)) •
        TauCeti.CircleSobolev.derivative φ₀ le_rfl :=
  rfl

/-- On Fourier coefficients, $\hat{Q}/(2e)$ acts as multiplication by the integer mode index $n$. -/
@[simp]
theorem coeff_compactReducedChargeOp (φ₀ : ℝ) [hφ₀ : Fact (0 < φ₀)] (s : ℝ)
    (a : TauCeti.CircleSobolev (s + 1) ℂ) (n : ℤ) :
    (compactReducedChargeOp φ₀ s a).coeff n = (n : ℂ) * a.coeff n := by
  have hφ : (φ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hφ₀.out.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [compactReducedChargeOp, smul_apply,
    TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply, TauCeti.CircleSobolev.coeff_derivative,
    smul_eq_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Integer Cooper-pair charge spectrum**: the $n$-th Fourier mode
$\mathrm{e}^{2\pi\mathrm{i}n\Phi/\phi_0}$ is an eigenstate of $\hat{Q}/(2e)$ with integer
eigenvalue $n \in \mathbb{Z}$. -/
@[simp]
theorem compactReducedChargeOp_single (φ₀ : ℝ) [Fact (0 < φ₀)] (s : ℝ) (n : ℤ) (c : ℂ) :
    compactReducedChargeOp φ₀ s (TauCeti.CircleSobolev.single n c) =
      (n : ℂ) • TauCeti.CircleSobolev.single n c := by
  refine TauCeti.CircleSobolev.ext (funext fun m ↦ ?_)
  simp only [coeff_compactReducedChargeOp, TauCeti.CircleSobolev.coeff_single,
    TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h
  · subst h
    rfl
  · simp

/-- **Compact periodic-flux and reduced-charge commutation relation**:
$[\mathrm{e}^{2\pi\mathrm{i}\hat{\Phi}/\phi_0}, \hat{Q}/(2e)] =
-\mathrm{e}^{2\pi\mathrm{i}\hat{\Phi}/\phi_0}$ as operators
$H^{s+1}(\mathbb{R}/\phi_0\mathbb{Z}, \mathbb{C}) \to
H^s(\mathbb{R}/\phi_0\mathbb{Z}, \mathbb{C})$. -/
theorem commutator_periodicFluxPhase_compactCharge (φ₀ : ℝ) [Fact (0 < φ₀)] (s : ℝ)
    (a : TauCeti.CircleSobolev (s + 1) ℂ) :
    periodicFluxPhaseOp s (compactReducedChargeOp φ₀ s a) -
      compactReducedChargeOp φ₀ s (periodicFluxPhaseOp (s + 1) a) =
      -periodicFluxPhaseOp s (TauCeti.CircleSobolev.inclusion (by linarith) a) := by
  refine TauCeti.CircleSobolev.ext (funext fun n ↦ ?_)
  simp only [TauCeti.CircleSobolev.coeff_sub, TauCeti.CircleSobolev.coeff_neg, Pi.sub_apply,
    Pi.neg_apply, coeff_periodicFluxPhaseOp, coeff_compactReducedChargeOp,
    TauCeti.CircleSobolev.coeff_inclusion, Int.cast_sub, Int.cast_one]
  ring

/-- General harmonic commutation relation between $\mathrm{e}^{2\pi\mathrm{i}m\hat{\Phi}/\phi_0}$
and $\hat{Q}/(2e)$:
$[\mathrm{e}^{2\pi\mathrm{i}m\hat{\Phi}/\phi_0}, \hat{Q}/(2e)] =
-m\,\mathrm{e}^{2\pi\mathrm{i}m\hat{\Phi}/\phi_0}$. -/
theorem commutator_periodicFluxPhaseHarmonic_compactCharge (φ₀ : ℝ) [Fact (0 < φ₀)]
    (m : ℤ) (s : ℝ) (a : TauCeti.CircleSobolev (s + 1) ℂ) :
    periodicFluxPhaseHarmonicOp m s (compactReducedChargeOp φ₀ s a) -
      compactReducedChargeOp φ₀ s (periodicFluxPhaseHarmonicOp m (s + 1) a) =
      -(m : ℂ) •
        periodicFluxPhaseHarmonicOp m s (TauCeti.CircleSobolev.inclusion (by linarith) a) := by
  refine TauCeti.CircleSobolev.ext (funext fun n ↦ ?_)
  simp only [TauCeti.CircleSobolev.coeff_sub, TauCeti.CircleSobolev.coeff_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, coeff_periodicFluxPhaseHarmonicOp, coeff_compactReducedChargeOp,
    TauCeti.CircleSobolev.coeff_inclusion, Int.cast_sub]
  ring

end CompactPeriodicQuantization

end Papers.arxiv_2304_08531
