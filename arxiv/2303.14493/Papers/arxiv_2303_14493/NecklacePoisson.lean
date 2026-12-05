module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I V Barashenkov, Frank Smuts, Alexander
   Chernyavsky, "Integrability and trajectory confinement in $\mathcal{PT}$-symmetric waveguide
   arrays", arXiv:2303.14493 (v1), https://arxiv.org/abs/2303.14493, DOI:
   https://doi.org/10.1088/1751-8121/acc3ce. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.PoissonManifold.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Weighted Planar and Gerdjikov–Ivanov–Kulish (GIK) Poisson Brackets on `Fin n → ℂ`

This module develops the weighted diagonal planar Poisson bracket on `Fin n → ℂ` (as a real
smooth manifold with model `𝓘(ℝ, Fin n → ℂ)`), its complex-valued extension, the associated
Hamiltonian vector fields and conservation laws, a `U(1)`-invariance orthogonality criterion,
and the specialization to the Gerdjikov–Ivanov–Kulish (GIK) bracket used for integrable
`\mathcal{PT}`-symmetric waveguide necklaces.

## Main declarations

- `Papers.arxiv_2303_14493.complexRealUnit`, `Papers.arxiv_2303_14493.complexImagUnit`,
  `Papers.arxiv_2303_14493.coordRe`, `Papers.arxiv_2303_14493.coordIm`,
  `Papers.arxiv_2303_14493.partialReDeriv`, `Papers.arxiv_2303_14493.partialImDeriv`:
  coordinate basis vectors, smooth real/imaginary coordinate functions, and directional
  derivations on `C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯`.
- `Papers.arxiv_2303_14493.weightedPlanarBracket`,
  `Papers.arxiv_2303_14493.isPoissonBracket_weightedPlanarBracket`: weighted diagonal planar
  Poisson bracket and proof of the Poisson axioms.
- `Papers.arxiv_2303_14493.weightedPlanarBracketC`,
  `Papers.arxiv_2303_14493.weightedPlanarBracketC_coord_conj`,
  `Papers.arxiv_2303_14493.weightedPlanarBracketC_coord_coord`,
  `Papers.arxiv_2303_14493.weightedPlanarBracketC_conj_conj`: complex-valued bracket and GIK
  canonical coordinate relations.
- `Papers.arxiv_2303_14493.weightedPlanarVF`,
  `Papers.arxiv_2303_14493.hamiltonianVectorField_weightedPlanarBracket`,
  `Papers.arxiv_2303_14493.conserved_of_poissonBracket_eq_zero`: explicit Hamiltonian vector
  field formula and conservation along integral curves.
- `Papers.arxiv_2303_14493.weightedPlanarBracket_eq_zero_of_u1Invariant`,
  `Papers.arxiv_2303_14493.hasDerivAt_zero_of_u1Invariant_weightedPlanarVF`: `U(1)`-phase
  invariance cancellation theorem for radial/product integrals.
- `Papers.arxiv_2303_14493.gikWeights`, `Papers.arxiv_2303_14493.gikBracket`,
  `Papers.arxiv_2303_14493.isPoissonBracket_gikBracket`,
  `Papers.arxiv_2303_14493.gikProduct`: GIK specialization and conserved product
  `∏ k, (1 + |u_k|^2)`.

## Source correspondence

- `BARASHENKOV_JPhysA_118177_CLEAN.tex` (`arXiv:2303.14493v1`),
  Section `\label{necks}` (GIK Poisson representation of `\eqref{AL}`, `\eqref{ALf}`, and
  `\eqref{4AL}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_14493

open Manifold TauCeti
open scoped ContDiff Manifold

/-! ### 1. Complex Basis Vectors, Coordinates, and Real Directional Derivations -/

section BasisAndDerivations

/-- The `k`-th real coordinate unit vector `Pi.single k (1 : ℂ)` in `Fin n → ℂ`. -/
noncomputable def complexRealUnit (n : ℕ) (k : Fin n) : Fin n → ℂ :=
  Pi.single k (1 : ℂ)

/-- Definitional formula for `complexRealUnit`. -/
theorem complexRealUnit_def (n : ℕ) (k : Fin n) :
    complexRealUnit n k = Pi.single k (1 : ℂ) := by rfl

@[simp]
theorem complexRealUnit_apply (n : ℕ) (k j : Fin n) :
    complexRealUnit n k j = if j = k then 1 else 0 := by
  simp [complexRealUnit, Pi.single_apply]

/-- The `k`-th imaginary coordinate unit vector `Pi.single k Complex.I` in `Fin n → ℂ`. -/
noncomputable def complexImagUnit (n : ℕ) (k : Fin n) : Fin n → ℂ :=
  Pi.single k Complex.I

/-- Definitional formula for `complexImagUnit`. -/
theorem complexImagUnit_def (n : ℕ) (k : Fin n) :
    complexImagUnit n k = Pi.single k Complex.I := by rfl

@[simp]
theorem complexImagUnit_apply (n : ℕ) (k j : Fin n) :
    complexImagUnit n k j = if j = k then Complex.I else 0 := by
  simp [complexImagUnit, Pi.single_apply]

/-- Decomposition of any vector `v : Fin n → ℂ` in the real/imaginary coordinate basis. -/
theorem eq_sum_complexUnits (n : ℕ) (v : Fin n → ℂ) :
    v = ∑ k : Fin n, ((v k).re • complexRealUnit n k + (v k).im • complexImagUnit n k) := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [Complex.real_smul, Complex.re_add_im]
  · intro k _ hkj
    simp [hkj.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Expanding a real-continuous linear functional on `Fin n → ℂ` in the real/imaginary basis. -/
theorem continuousLinearMap_apply_eq_sum_complexUnits (n : ℕ)
    (L : (Fin n → ℂ) →L[ℝ] ℝ) (v : Fin n → ℂ) :
    L v = ∑ k : Fin n,
      ((v k).re * L (complexRealUnit n k) + (v k).im * L (complexImagUnit n k)) := by
  conv_lhs => rw [eq_sum_complexUnits n v]
  simp [map_sum, map_add, map_smul, smul_eq_mul]

/-- The real projection `(u k).re` as a continuous `ℝ`-linear map `(Fin n → ℂ) →L[ℝ] ℝ`. -/
private noncomputable def coordReCLM (n : ℕ) (k : Fin n) : (Fin n → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k)

/-- The imaginary projection `(u k).im` as a continuous `ℝ`-linear map `(Fin n → ℂ) →L[ℝ] ℝ`. -/
private noncomputable def coordImCLM (n : ℕ) (k : Fin n) : (Fin n → ℂ) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k)

/-- The `k`-th real coordinate `u ↦ (u k).re` as a smooth function on `Fin n → ℂ`. -/
noncomputable def coordRe (n : ℕ) (k : Fin n) :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯ :=
  ⟨coordReCLM n k, (coordReCLM n k).contDiff.contMDiff⟩

/-- Definitional formula for `coordRe`. -/
theorem coordRe_def (n : ℕ) (k : Fin n) :
    ⇑(coordRe n k) = fun u : Fin n → ℂ ↦ (u k).re := by rfl

@[simp]
theorem coordRe_apply (n : ℕ) (k : Fin n) (u : Fin n → ℂ) :
    coordRe n k u = (u k).re := by rfl

/-- The `k`-th imaginary coordinate `u ↦ (u k).im` as a smooth function on `Fin n → ℂ`. -/
noncomputable def coordIm (n : ℕ) (k : Fin n) :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯ :=
  ⟨coordImCLM n k, (coordImCLM n k).contDiff.contMDiff⟩

/-- Definitional formula for `coordIm`. -/
theorem coordIm_def (n : ℕ) (k : Fin n) :
    ⇑(coordIm n k) = fun u : Fin n → ℂ ↦ (u k).im := by rfl

@[simp]
theorem coordIm_apply (n : ℕ) (k : Fin n) (u : Fin n → ℂ) :
    coordIm n k u = (u k).im := by rfl

@[simp]
theorem fderiv_coordRe_apply (n : ℕ) (k : Fin n) (u v : Fin n → ℂ) :
    fderiv ℝ (coordRe n k) u v = (v k).re := by
  have hf : fderiv ℝ (coordReCLM n k) u = coordReCLM n k := (coordReCLM n k).fderiv
  change fderiv ℝ (coordReCLM n k) u v = _
  rw [hf]
  rfl

@[simp]
theorem fderiv_coordIm_apply (n : ℕ) (k : Fin n) (u v : Fin n → ℂ) :
    fderiv ℝ (coordIm n k) u v = (v k).im := by
  have hf : fderiv ℝ (coordImCLM n k) u = coordImCLM n k := (coordImCLM n k).fderiv
  change fderiv ℝ (coordImCLM n k) u v = _
  rw [hf]
  rfl

/-- Partial derivative `∂_{x_k}` along `complexRealUnit n k` as a derivation of smooth real
functions on `Fin n → ℂ`. -/
noncomputable def partialReDeriv (n : ℕ) (k : Fin n) :
    Derivation ℝ C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯
      C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯ :=
  lineDerivation ℝ (complexRealUnit n k)

/-- Definitional formula for `partialReDeriv`. -/
theorem partialReDeriv_def (n : ℕ) (k : Fin n) :
    partialReDeriv n k = lineDerivation ℝ (complexRealUnit n k) := by rfl

@[simp]
theorem partialReDeriv_apply (n : ℕ) (k : Fin n)
    (F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯) (u : Fin n → ℂ) :
    partialReDeriv n k F u = fderiv ℝ F u (complexRealUnit n k) :=
  lineDerivation_apply_apply (complexRealUnit n k) F u

/-- Partial derivative `∂_{y_k}` along `complexImagUnit n k` as a derivation of smooth real
functions on `Fin n → ℂ`. -/
noncomputable def partialImDeriv (n : ℕ) (k : Fin n) :
    Derivation ℝ C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯
      C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯ :=
  lineDerivation ℝ (complexImagUnit n k)

/-- Definitional formula for `partialImDeriv`. -/
theorem partialImDeriv_def (n : ℕ) (k : Fin n) :
    partialImDeriv n k = lineDerivation ℝ (complexImagUnit n k) := by rfl

@[simp]
theorem partialImDeriv_apply (n : ℕ) (k : Fin n)
    (F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯) (u : Fin n → ℂ) :
    partialImDeriv n k F u = fderiv ℝ F u (complexImagUnit n k) :=
  lineDerivation_apply_apply (complexImagUnit n k) F u

@[simp]
theorem partialReDeriv_coordRe (n : ℕ) (k m : Fin n) :
    partialReDeriv n k (coordRe n m) = if m = k then 1 else 0 := by
  ext u
  rw [partialReDeriv_apply, fderiv_coordRe_apply, complexRealUnit_apply]
  split_ifs with h
  · subst h; simp
  · simp

@[simp]
theorem partialReDeriv_coordIm (n : ℕ) (k m : Fin n) :
    partialReDeriv n k (coordIm n m) = 0 := by
  ext u
  rw [partialReDeriv_apply, fderiv_coordIm_apply, complexRealUnit_apply]
  split_ifs <;> simp

@[simp]
theorem partialImDeriv_coordRe (n : ℕ) (k m : Fin n) :
    partialImDeriv n k (coordRe n m) = 0 := by
  ext u
  rw [partialImDeriv_apply, fderiv_coordRe_apply, complexImagUnit_apply]
  split_ifs <;> simp

@[simp]
theorem partialImDeriv_coordIm (n : ℕ) (k m : Fin n) :
    partialImDeriv n k (coordIm n m) = if m = k then 1 else 0 := by
  ext u
  rw [partialImDeriv_apply, fderiv_coordIm_apply, complexImagUnit_apply]
  split_ifs with h
  · subst h; simp
  · simp

end BasisAndDerivations

/-! ### 2. Weighted Diagonal Planar Poisson Bracket -/

section WeightedPlanarBracket

/-- Lifted site-dependent weight function `u ↦ w (u k)` as a smooth function on `Fin n → ℂ`. -/
noncomputable def siteSmooth {n : ℕ} (k : Fin n) (w : ℂ → ℝ) (hw : ContDiff ℝ ∞ w) :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯ :=
  ⟨fun u ↦ w (u k),
    (hw.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k).contDiff).contMDiff⟩

/-- Definitional formula for `siteSmooth`. -/
theorem siteSmooth_def {n : ℕ} (k : Fin n) (w : ℂ → ℝ) (hw : ContDiff ℝ ∞ w) :
    ⇑(siteSmooth (n := n) k w hw) = fun u ↦ w (u k) := by rfl

@[simp]
theorem siteSmooth_apply {n : ℕ} (k : Fin n) (w : ℂ → ℝ) (hw : ContDiff ℝ ∞ w) (u : Fin n → ℂ) :
    siteSmooth (n := n) k w hw u = w (u k) := by rfl

private lemma partialReDeriv_siteSmooth_ne {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (w : ℂ → ℝ) (hw : ContDiff ℝ ∞ w) :
    partialReDeriv n j (siteSmooth k w hw) = 0 := by
  ext u
  rw [partialReDeriv_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k
  have hcomp : fderiv ℝ (fun v : Fin n → ℂ ↦ w (p v)) u =
      (fderiv ℝ w (p u)).comp p :=
    ((hw.differentiable (by simp) (p u)).hasFDerivAt.comp u p.hasFDerivAt).fderiv
  change fderiv ℝ (fun v : Fin n → ℂ ↦ w (p v)) u (complexRealUnit n j) = 0
  rw [hcomp, ContinuousLinearMap.comp_apply]
  have hp : p (complexRealUnit n j) = 0 := by simp [p, hjk.symm]
  rw [hp, map_zero]

private lemma partialImDeriv_siteSmooth_ne {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (w : ℂ → ℝ) (hw : ContDiff ℝ ∞ w) :
    partialImDeriv n j (siteSmooth k w hw) = 0 := by
  ext u
  rw [partialImDeriv_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k
  have hcomp : fderiv ℝ (fun v : Fin n → ℂ ↦ w (p v)) u =
      (fderiv ℝ w (p u)).comp p :=
    ((hw.differentiable (by simp) (p u)).hasFDerivAt.comp u p.hasFDerivAt).fderiv
  change fderiv ℝ (fun v : Fin n → ℂ ↦ w (p v)) u (complexImagUnit n j) = 0
  rw [hcomp, ContinuousLinearMap.comp_apply]
  have hp : p (complexImagUnit n j) = 0 := by simp [p, hjk.symm]
  rw [hp, map_zero]

/-- Weighted diagonal planar Poisson bracket on `C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯`:
`{F, G}_w(u) = -(1/2) * ∑ k, w k (u k) * (∂_{x_k} F ∂_{y_k} G - ∂_{y_k} F ∂_{x_k} G)(u)`. -/
noncomputable def weightedPlanarBracket {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯ :=
  -(1 / 2 : ℝ) • ∑ k : Fin n,
    (siteSmooth k (w k) (hw k)) •
      (LinearMap.wedgeBiderivation (partialImDeriv n k) (partialReDeriv n k))

/-- Expansion of `weightedPlanarBracket w hw F G` in terms of `siteSmooth` and coordinate
derivations. -/
theorem weightedPlanarBracket_def {n : ℕ} (w : Fin n → ℂ → ℝ) (hw : ∀ k, ContDiff ℝ ∞ (w k))
    (F G : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯) :
    weightedPlanarBracket w hw F G =
      -(1 / 2 : ℝ) • ∑ k : Fin n, siteSmooth k (w k) (hw k) *
        (partialReDeriv n k F * partialImDeriv n k G -
          partialImDeriv n k F * partialReDeriv n k G) := by
  simp [weightedPlanarBracket, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Pointwise evaluation formula for `weightedPlanarBracket w hw F G u` in terms of Fréchet
derivatives along `Pi.single k 1` and `Pi.single k Complex.I`. -/
@[simp]
theorem weightedPlanarBracket_apply {n : ℕ} (w : Fin n → ℂ → ℝ) (hw : ∀ k, ContDiff ℝ ∞ (w k))
    (F G : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯) (u : Fin n → ℂ) :
    weightedPlanarBracket w hw F G u =
      -(1 / 2 : ℝ) * ∑ k : Fin n, w k (u k) *
        (fderiv ℝ F u (Pi.single k (1 : ℂ)) * fderiv ℝ G u (Pi.single k Complex.I) -
          fderiv ℝ F u (Pi.single k Complex.I) * fderiv ℝ G u (Pi.single k (1 : ℂ))) := by
  rw [weightedPlanarBracket_def]
  simp [ContMDiffMap.coe_sum, Finset.sum_apply, smul_eq_mul, complexRealUnit_def,
    complexImagUnit_def]

/-- `weightedPlanarBracket w hw` is an alternating `ℝ`-biderivation. -/
theorem isAlternatingBiderivation_weightedPlanarBracket {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) :
    (weightedPlanarBracket w hw).IsAlternatingBiderivation := by
  rw [LinearMap.isAlternatingBiderivation_iff]
  refine ⟨fun F ↦ ContMDiffMap.ext fun u ↦ ?_, fun F G H ↦ ContMDiffMap.ext fun u ↦ ?_⟩
  · simp only [weightedPlanarBracket_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
    have hs : ∑ k : Fin n, w k (u k) *
        (fderiv ℝ F u (Pi.single k (1 : ℂ)) * fderiv ℝ F u (Pi.single k Complex.I) -
          fderiv ℝ F u (Pi.single k Complex.I) * fderiv ℝ F u (Pi.single k (1 : ℂ))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by ring
    rw [hs, mul_zero]
  · simp only [weightedPlanarBracket_def, ContMDiffMap.coe_smul, ContMDiffMap.coe_sum,
      ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, Pi.smul_apply,
      Finset.sum_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, smul_eq_mul, Derivation.leibniz]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

private lemma wedge_jacobi_symm_pair {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (Dx₁ Dy₁ Dx₂ Dy₂ : Derivation R A A)
    (h11 : Commute (Dx₁ : Module.End R A) Dx₂) (h12 : Commute (Dx₁ : Module.End R A) Dy₂)
    (h21 : Commute (Dy₁ : Module.End R A) Dx₂) (h22 : Commute (Dy₁ : Module.End R A) Dy₂)
    (f g h : A) :
    let Λ₁ := LinearMap.wedgeBiderivation Dy₁ Dx₁
    let Λ₂ := LinearMap.wedgeBiderivation Dy₂ Dx₂
    (Λ₁ f (Λ₂ g h) + Λ₁ g (Λ₂ h f) + Λ₁ h (Λ₂ f g)) +
      (Λ₂ f (Λ₁ g h) + Λ₂ g (Λ₁ h f) + Λ₂ h (Λ₁ f g)) = 0 := by
  have e11 : ∀ a : A, Dx₁ (Dx₂ a) = Dx₂ (Dx₁ a) := fun a ↦ LinearMap.congr_fun h11 a
  have e12 : ∀ a : A, Dx₁ (Dy₂ a) = Dy₂ (Dx₁ a) := fun a ↦ LinearMap.congr_fun h12 a
  have e21 : ∀ a : A, Dy₁ (Dx₂ a) = Dx₂ (Dy₁ a) := fun a ↦ LinearMap.congr_fun h21 a
  have e22 : ∀ a : A, Dy₁ (Dy₂ a) = Dy₂ (Dy₁ a) := fun a ↦ LinearMap.congr_fun h22 a
  simp only [LinearMap.wedgeBiderivation_apply, map_sub, Derivation.leibniz, smul_eq_mul,
    e11, e12, e21, e22]
  ring

/-- The weighted diagonal planar bracket `weightedPlanarBracket w hw` is a Poisson bracket on
`C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯`. -/
theorem isPoissonBracket_weightedPlanarBracket {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) :
    (weightedPlanarBracket w hw).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff_isAlternatingBiderivation]
  refine ⟨isAlternatingBiderivation_weightedPlanarBracket w hw, fun F G H ↦ ?_⟩
  let W (k : Fin n) := siteSmooth k (w k) (hw k)
  let Dx (k : Fin n) := partialReDeriv n k
  let Dy (k : Fin n) := partialImDeriv n k
  let Λ (k : Fin n) := LinearMap.wedgeBiderivation (Dy k) (Dx k)
  have hB : ∀ A B : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯,
      weightedPlanarBracket w hw A B = -(1 / 2 : ℝ) • ∑ k : Fin n, W k * Λ k A B := by
    intro A B
    rw [weightedPlanarBracket_def]
    simp only [W, Dx, Dy, Λ, LinearMap.wedgeBiderivation_apply]
  have hBW : ∀ (A : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯) (j : Fin n),
      weightedPlanarBracket w hw A (W j) = -(1 / 2 : ℝ) • (W j * Λ j A (W j)) := fun A j ↦ by
    rw [hB, Finset.sum_eq_single j]
    · intro i _ hij
      have hdx : Dx i (W j) = 0 := partialReDeriv_siteSmooth_ne hij (w j) (hw j)
      have hdy : Dy i (W j) = 0 := partialImDeriv_siteSmooth_ne hij (w j) (hw j)
      simp [Λ, hdx, hdy]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hB_exp : ∀ A B C : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯,
      weightedPlanarBracket w hw A (weightedPlanarBracket w hw B C) =
        (1 / 4 : ℝ) • ∑ j : Fin n, W j * Λ j A (W j) * Λ j B C +
        (1 / 4 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, W i * W j * Λ i A (Λ j B C) := by
    intro A B C
    conv_lhs => rw [hB B C]
    rw [map_smul, map_sum]
    have hterm : ∀ j : Fin n, weightedPlanarBracket w hw A (W j * Λ j B C) =
        -(1 / 2 : ℝ) • (W j * Λ j A (W j) * Λ j B C) +
        -(1 / 2 : ℝ) • ∑ i : Fin n, W i * W j * Λ i A (Λ j B C) := by
      intro j
      rw [(isAlternatingBiderivation_weightedPlanarBracket w hw).leibniz_right, hBW A j,
        hB A (Λ j B C)]
      ext u
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_mul,
        ContMDiffMap.coe_sum, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Finset.sum_apply,
        smul_eq_mul]
      simp_rw [Finset.mul_sum]
      refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ ↦ by ring)
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
    ext u
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_sum,
      ContMDiffMap.coe_mul, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply,
      smul_eq_mul]
    rw [mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · nth_rw 2 [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hW_cyc : ∑ j : Fin n, (W j * Λ j F (W j) * Λ j G H +
      W j * Λ j G (W j) * Λ j H F + W j * Λ j H (W j) * Λ j F G) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [Λ, LinearMap.wedgeBiderivation_apply]
    ring
  have hJ_pair : ∀ i j : Fin n,
      (Λ i F (Λ j G H) + Λ i G (Λ j H F) + Λ i H (Λ j F G)) +
      (Λ j F (Λ i G H) + Λ j G (Λ i H F) + Λ j H (Λ i F G)) = 0 := fun i j ↦
    wedge_jacobi_symm_pair (Dx i) (Dy i) (Dx j) (Dy j)
      (commute_lineDerivation _ _) (commute_lineDerivation _ _)
      (commute_lineDerivation _ _) (commute_lineDerivation _ _) F G H
  let J (i j : Fin n) := Λ i F (Λ j G H) + Λ i G (Λ j H F) + Λ i H (Λ j F G)
  have hJ_sum : ∑ i : Fin n, ∑ j : Fin n, W i * W j * J i j = 0 := by
    have hswap : ∑ i : Fin n, ∑ j : Fin n, W i * W j * J i j =
        ∑ i : Fin n, ∑ j : Fin n, W i * W j * J j i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (W j) (W i)]
    have h2 : (2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, W i * W j * J i j = 0 := by
      calc (2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, W i * W j * J i j
          = ∑ i : Fin n, ∑ j : Fin n, W i * W j * J i j +
            ∑ i : Fin n, ∑ j : Fin n, W i * W j * J j i := by
              rw [two_smul]; nth_rw 2 [hswap]
        _ = ∑ i : Fin n, ∑ j : Fin n, W i * W j * (J i j + J j i) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
              rw [hJ_pair i j, mul_zero]
    ext u
    have hu := congrArg (· u) h2
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.coe_zero,
      Pi.zero_apply] at hu
    change (∑ i : Fin n, ∑ j : Fin n, W i * W j * J i j) u = 0
    linarith
  rw [hB_exp F G H, hB_exp G H F, hB_exp H F G]
  have hcomb :
      ((1 / 4 : ℝ) • ∑ j : Fin n, W j * Λ j F (W j) * Λ j G H +
        (1 / 4 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, W i * W j * Λ i F (Λ j G H)) +
      ((1 / 4 : ℝ) • ∑ j : Fin n, W j * Λ j G (W j) * Λ j H F +
        (1 / 4 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, W i * W j * Λ i G (Λ j H F)) +
      ((1 / 4 : ℝ) • ∑ j : Fin n, W j * Λ j H (W j) * Λ j F G +
        (1 / 4 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, W i * W j * Λ i H (Λ j F G)) =
      (1 / 4 : ℝ) • ∑ j : Fin n, (W j * Λ j F (W j) * Λ j G H +
        W j * Λ j G (W j) * Λ j H F + W j * Λ j H (W j) * Λ j F G) +
      (1 / 4 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, W i * W j * J i j := by
    ext u
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_sum,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, J]
    have hrearr : ∀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ,
        (a₁ + b₁) + (a₂ + b₂) + (a₃ + b₃) = (a₁ + a₂ + a₃) + (b₁ + b₂ + b₃) :=
      fun _ _ _ _ _ _ ↦ by ring
    rw [hrearr]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ by
        simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply]
        ring
  rw [hcomb, hW_cyc, hJ_sum, smul_zero, add_zero]

end WeightedPlanarBracket

/-! ### 3. Complex-Valued Extension and GIK Coordinate Relations -/

section ComplexBracket

/-- Smooth real part `u ↦ (F u).re` of a smooth `ℂ`-valued function on `Fin n → ℂ`. -/
noncomputable def smoothRePart {n : ℕ}
    (F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℂ), ℂ⟯) :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯ :=
  ⟨fun u ↦ (F u).re, (Complex.reCLM.contDiff.contMDiff.comp F.contMDiff)⟩

/-- Definitional formula for `smoothRePart`. -/
theorem smoothRePart_def {n : ℕ} (F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⇑(smoothRePart F) = fun u ↦ (F u).re := by rfl

@[simp]
theorem smoothRePart_apply {n : ℕ} (F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℂ), ℂ⟯)
    (u : Fin n → ℂ) : smoothRePart F u = (F u).re := by rfl

/-- Smooth imaginary part `u ↦ (F u).im` of a smooth `ℂ`-valued function on `Fin n → ℂ`. -/
noncomputable def smoothImPart {n : ℕ}
    (F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℂ), ℂ⟯) :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯ :=
  ⟨fun u ↦ (F u).im, (Complex.imCLM.contDiff.contMDiff.comp F.contMDiff)⟩

/-- Definitional formula for `smoothImPart`. -/
theorem smoothImPart_def {n : ℕ} (F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⇑(smoothImPart F) = fun u ↦ (F u).im := by rfl

@[simp]
theorem smoothImPart_apply {n : ℕ} (F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℂ), ℂ⟯)
    (u : Fin n → ℂ) : smoothImPart F u = (F u).im := by rfl

/-- Embed a real smooth function on `Fin n → ℂ` as a `ℂ`-valued smooth function. -/
noncomputable def ofRealSmooth {n : ℕ} (F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯) :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun u ↦ (F u : ℂ), (Complex.ofRealCLM.contDiff.contMDiff.comp F.contMDiff)⟩

/-- Definitional formula for `ofRealSmooth`. -/
theorem ofRealSmooth_def {n : ℕ} (F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯) :
    ⇑(ofRealSmooth F) = fun u ↦ (F u : ℂ) := by rfl

@[simp]
theorem ofRealSmooth_apply {n : ℕ} (F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯) (u : Fin n → ℂ) :
    ofRealSmooth F u = (F u : ℂ) := by rfl

@[simp]
theorem smoothRePart_ofRealSmooth {n : ℕ} (F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯) :
    smoothRePart (ofRealSmooth F) = F := by ext u; simp

@[simp]
theorem smoothImPart_ofRealSmooth {n : ℕ} (F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯) :
    smoothImPart (ofRealSmooth F) = 0 := by ext u; simp

/-- The `k`-th complex coordinate `u ↦ u k` as a smooth `ℂ`-valued function on `Fin n → ℂ`. -/
noncomputable def smoothCoordC (n : ℕ) (k : Fin n) :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun u ↦ u k,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k).contDiff.contMDiff⟩

/-- Definitional formula for `smoothCoordC`. -/
theorem smoothCoordC_def (n : ℕ) (k : Fin n) :
    ⇑(smoothCoordC n k) = fun u : Fin n → ℂ ↦ u k := by rfl

@[simp]
theorem smoothCoordC_apply (n : ℕ) (k : Fin n) (u : Fin n → ℂ) :
    smoothCoordC n k u = u k := by rfl

@[simp]
theorem smoothRePart_smoothCoordC (n : ℕ) (k : Fin n) :
    smoothRePart (smoothCoordC n k) = coordRe n k := by rfl

@[simp]
theorem smoothImPart_smoothCoordC (n : ℕ) (k : Fin n) :
    smoothImPart (smoothCoordC n k) = coordIm n k := by rfl

/-- The conjugated `k`-th complex coordinate `u ↦ star (u k)` as a smooth `ℂ`-valued function on
`Fin n → ℂ`. -/
noncomputable def smoothCoordConjC (n : ℕ) (k : Fin n) :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun u ↦ star (u k),
    (Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k)).contDiff.contMDiff⟩

/-- Definitional formula for `smoothCoordConjC`. -/
theorem smoothCoordConjC_def (n : ℕ) (k : Fin n) :
    ⇑(smoothCoordConjC n k) = fun u : Fin n → ℂ ↦ star (u k) := by rfl

@[simp]
theorem smoothCoordConjC_apply (n : ℕ) (k : Fin n) (u : Fin n → ℂ) :
    smoothCoordConjC n k u = star (u k) := by rfl

@[simp]
theorem smoothRePart_smoothCoordConjC (n : ℕ) (k : Fin n) :
    smoothRePart (smoothCoordConjC n k) = coordRe n k := by ext u; simp

@[simp]
theorem smoothImPart_smoothCoordConjC (n : ℕ) (k : Fin n) :
    smoothImPart (smoothCoordConjC n k) = -coordIm n k := by ext u; simp

/-- Complex-valued extension `{F, G}_ℂ` of `weightedPlanarBracket w hw`:
`{F, G}_ℂ = {Re F, Re G}_w - {Im F, Im G}_w + i ({Re F, Im G}_w + {Im F, Re G}_w)`. -/
noncomputable def weightedPlanarBracketC {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k))
    (F G : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℂ), ℂ⟯) :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℂ), ℂ⟯ :=
  let B := weightedPlanarBracket w hw
  let reB := B (smoothRePart F) (smoothRePart G) - B (smoothImPart F) (smoothImPart G)
  let imB := B (smoothRePart F) (smoothImPart G) + B (smoothImPart F) (smoothRePart G)
  ⟨fun u ↦ ⟨reB u, imB u⟩, by
    have hre : ContDiff ℝ ∞ (fun u ↦ reB u) := reB.contMDiff.contDiff
    have him : ContDiff ℝ ∞ (fun u ↦ imB u) := imB.contMDiff.contDiff
    have hfun : (fun u ↦ (⟨reB u, imB u⟩ : ℂ)) =
        fun u ↦ Complex.ofRealCLM (reB u) + Complex.I * Complex.ofRealCLM (imB u) := by
      ext u; simp [Complex.ext_iff]
    rw [hfun]
    exact ((Complex.ofRealCLM.contDiff.comp hre).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp him))).contMDiff⟩

/-- Pointwise evaluation formula for `weightedPlanarBracketC`. -/
@[simp]
theorem weightedPlanarBracketC_apply {n : ℕ} (w : Fin n → ℂ → ℝ) (hw : ∀ k, ContDiff ℝ ∞ (w k))
    (F G : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℂ), ℂ⟯) (u : Fin n → ℂ) :
    weightedPlanarBracketC w hw F G u =
      ⟨weightedPlanarBracket w hw (smoothRePart F) (smoothRePart G) u -
          weightedPlanarBracket w hw (smoothImPart F) (smoothImPart G) u,
        weightedPlanarBracket w hw (smoothRePart F) (smoothImPart G) u +
          weightedPlanarBracket w hw (smoothImPart F) (smoothRePart G) u⟩ := by rfl

/-- On real smooth functions embedded into `ℂ`, `weightedPlanarBracketC` recovers
`weightedPlanarBracket`. -/
theorem weightedPlanarBracketC_ofReal_both {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) (F G : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯)
    (u : Fin n → ℂ) :
    weightedPlanarBracketC w hw (ofRealSmooth F) (ofRealSmooth G) u =
      (weightedPlanarBracket w hw F G u : ℂ) := by
  simp [Complex.ext_iff]

private lemma piSingle_one_re {n : ℕ} (k j : Fin n) :
    ((Pi.single k (1 : ℂ) : Fin n → ℂ) j).re = if j = k then 1 else 0 := by
  by_cases h : j = k <;> simp [h]

private lemma piSingle_one_im {n : ℕ} (k j : Fin n) :
    ((Pi.single k (1 : ℂ) : Fin n → ℂ) j).im = 0 := by
  by_cases h : j = k <;> simp [h]

private lemma piSingle_I_re {n : ℕ} (k j : Fin n) :
    ((Pi.single k Complex.I : Fin n → ℂ) j).re = 0 := by
  by_cases h : j = k <;> simp [h]

private lemma piSingle_I_im {n : ℕ} (k j : Fin n) :
    ((Pi.single k Complex.I : Fin n → ℂ) j).im = if j = k then 1 else 0 := by
  by_cases h : j = k <;> simp [h]

/-- GIK canonical bracket `{u_k, u_m^*}_ℂ = i * w_k(u_k) * δ_{km}`. -/
theorem weightedPlanarBracketC_coord_conj {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) (k m : Fin n) (u : Fin n → ℂ) :
    weightedPlanarBracketC w hw (smoothCoordC n k) (smoothCoordConjC n m) u =
      if k = m then Complex.I * (w k (u k) : ℂ) else 0 := by
  have h1 : weightedPlanarBracket w hw (coordRe n k) (coordRe n m) u = 0 := by
    simp [weightedPlanarBracket_apply, piSingle_one_re, piSingle_I_re]
  have h2 : weightedPlanarBracket w hw (coordIm n k) (-coordIm n m) u = 0 := by
    rw [map_neg, ContMDiffMap.coe_neg, Pi.neg_apply]
    simp [weightedPlanarBracket_apply, piSingle_one_im, piSingle_I_im]
  have h3 : weightedPlanarBracket w hw (coordRe n k) (-coordIm n m) u =
      if k = m then (1 / 2 : ℝ) * w k (u k) else 0 := by
    rw [map_neg, ContMDiffMap.coe_neg, Pi.neg_apply, weightedPlanarBracket_apply]
    simp only [fderiv_coordRe_apply, fderiv_coordIm_apply, piSingle_one_re, piSingle_one_im,
      piSingle_I_re, piSingle_I_im]
    split_ifs with hkm
    · subst hkm
      have hs : ∑ j : Fin n, w j (u j) *
          ((if k = j then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) - 0 * 0) =
          w k (u k) := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hs]; ring
    · have hs : ∑ j : Fin n, w j (u j) *
          ((if k = j then (1 : ℝ) else 0) * (if m = j then (1 : ℝ) else 0) - 0 * 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hkj : k = j
        · subst hkj; simp [Ne.symm hkm]
        · simp [hkj]
      rw [hs]; ring
  have h4 : weightedPlanarBracket w hw (coordIm n k) (coordRe n m) u =
      if k = m then (1 / 2 : ℝ) * w k (u k) else 0 := by
    rw [weightedPlanarBracket_apply]
    simp only [fderiv_coordIm_apply, fderiv_coordRe_apply, piSingle_one_re, piSingle_one_im,
      piSingle_I_re, piSingle_I_im]
    split_ifs with hkm
    · subst hkm
      have hs : ∑ j : Fin n, w j (u j) *
          (0 * 0 - (if k = j then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) =
          -w k (u k) := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hs]; ring
    · have hs : ∑ j : Fin n, w j (u j) *
          (0 * 0 - (if k = j then (1 : ℝ) else 0) * (if m = j then (1 : ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hkj : k = j
        · subst hkj; simp [Ne.symm hkm]
        · simp [hkj]
      rw [hs]; ring
  simp only [weightedPlanarBracketC_apply, smoothRePart_smoothCoordC, smoothImPart_smoothCoordC,
    smoothRePart_smoothCoordConjC, smoothImPart_smoothCoordConjC, h1, h2, h3, h4]
  split_ifs <;> simp [Complex.ext_iff]
  ring

/-- GIK canonical bracket `{u_k, u_m}_ℂ = 0`. -/
theorem weightedPlanarBracketC_coord_coord {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) (k m : Fin n) (u : Fin n → ℂ) :
    weightedPlanarBracketC w hw (smoothCoordC n k) (smoothCoordC n m) u = 0 := by
  have h1 : weightedPlanarBracket w hw (coordRe n k) (coordRe n m) u = 0 := by
    simp [weightedPlanarBracket_apply, piSingle_one_re, piSingle_I_re]
  have h2 : weightedPlanarBracket w hw (coordIm n k) (coordIm n m) u = 0 := by
    simp [weightedPlanarBracket_apply, piSingle_one_im, piSingle_I_im]
  have h3 : weightedPlanarBracket w hw (coordRe n k) (coordIm n m) u +
      weightedPlanarBracket w hw (coordIm n k) (coordRe n m) u = 0 := by
    simp only [weightedPlanarBracket_apply, fderiv_coordRe_apply, fderiv_coordIm_apply,
      piSingle_one_re, piSingle_one_im, piSingle_I_re, piSingle_I_im, mul_zero,
      sub_zero, zero_sub, mul_neg, Finset.sum_neg_distrib]
    ring
  simp only [weightedPlanarBracketC_apply, smoothRePart_smoothCoordC, smoothImPart_smoothCoordC,
    h1, h2, h3, sub_zero, Complex.ext_iff]
  exact ⟨rfl, rfl⟩

/-- GIK canonical bracket `{u_k^*, u_m^*}_ℂ = 0`. -/
theorem weightedPlanarBracketC_conj_conj {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) (k m : Fin n) (u : Fin n → ℂ) :
    weightedPlanarBracketC w hw (smoothCoordConjC n k) (smoothCoordConjC n m) u = 0 := by
  have h1 : weightedPlanarBracket w hw (coordRe n k) (coordRe n m) u = 0 := by
    simp [weightedPlanarBracket_apply, piSingle_one_re, piSingle_I_re]
  have h2 : weightedPlanarBracket w hw (-coordIm n k) (-coordIm n m) u = 0 := by
    rw [LinearMap.map_neg, map_neg, LinearMap.neg_apply, ContMDiffMap.coe_neg,
      ContMDiffMap.coe_neg, Pi.neg_apply, Pi.neg_apply, neg_neg]
    simp [weightedPlanarBracket_apply, piSingle_one_im, piSingle_I_im]
  have h3 : weightedPlanarBracket w hw (coordRe n k) (-coordIm n m) u +
      weightedPlanarBracket w hw (-coordIm n k) (coordRe n m) u = 0 := by
    rw [map_neg, LinearMap.map_neg, LinearMap.neg_apply, ContMDiffMap.coe_neg,
      ContMDiffMap.coe_neg, Pi.neg_apply, Pi.neg_apply]
    simp only [weightedPlanarBracket_apply, fderiv_coordRe_apply, fderiv_coordIm_apply,
      piSingle_one_re, piSingle_one_im, piSingle_I_re, piSingle_I_im, mul_zero,
      sub_zero, zero_sub, mul_neg, Finset.sum_neg_distrib]
    ring
  simp only [weightedPlanarBracketC_apply, smoothRePart_smoothCoordConjC,
    smoothImPart_smoothCoordConjC, h1, h2, h3, sub_zero, Complex.ext_iff]
  exact ⟨rfl, rfl⟩

end ComplexBracket

/-! ### 4. Hamiltonian Vector Field and Conservation Along Integral Curves -/

section HamiltonianFlow

/-- Explicit component formula for the Hamiltonian vector field of a real function `H` with
respect to diagonal weights `w`:
`(X_H u k).re = (1/2) * w k (u k) * ∂_{y_k} H (u)`,
`(X_H u k).im = -(1/2) * w k (u k) * ∂_{x_k} H (u)`. -/
noncomputable def weightedPlanarVF {n : ℕ} (w : Fin n → ℂ → ℝ)
    (H : (Fin n → ℂ) → ℝ) (u : Fin n → ℂ) : Fin n → ℂ :=
  fun k ↦ ⟨(1 / 2 : ℝ) * w k (u k) * fderiv ℝ H u (Pi.single k Complex.I),
    -(1 / 2 : ℝ) * w k (u k) * fderiv ℝ H u (Pi.single k (1 : ℂ))⟩

/-- Definitional formula for `weightedPlanarVF`. -/
theorem weightedPlanarVF_def {n : ℕ} (w : Fin n → ℂ → ℝ) (H : (Fin n → ℂ) → ℝ) (u : Fin n → ℂ) :
    weightedPlanarVF w H u = fun k ↦
      ⟨(1 / 2 : ℝ) * w k (u k) * fderiv ℝ H u (Pi.single k Complex.I),
        -(1 / 2 : ℝ) * w k (u k) * fderiv ℝ H u (Pi.single k (1 : ℂ))⟩ := by rfl

@[simp]
theorem weightedPlanarVF_apply_re {n : ℕ} (w : Fin n → ℂ → ℝ) (H : (Fin n → ℂ) → ℝ)
    (u : Fin n → ℂ) (k : Fin n) :
    (weightedPlanarVF w H u k).re =
      (1 / 2 : ℝ) * w k (u k) * fderiv ℝ H u (Pi.single k Complex.I) := by rfl

@[simp]
theorem weightedPlanarVF_apply_im {n : ℕ} (w : Fin n → ℂ → ℝ) (H : (Fin n → ℂ) → ℝ)
    (u : Fin n → ℂ) (k : Fin n) :
    (weightedPlanarVF w H u k).im =
      -(1 / 2 : ℝ) * w k (u k) * fderiv ℝ H u (Pi.single k (1 : ℂ)) := by rfl

/-- The Poisson Hamiltonian vector field of `weightedPlanarBracket w hw` equals
`weightedPlanarVF w H`. -/
theorem hamiltonianVectorField_weightedPlanarBracket {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) (H : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯)
    (u : Fin n → ℂ) :
    (isPoissonBracket_weightedPlanarBracket w hw).hamiltonianVectorField H u =
      weightedPlanarVF w H u := by
  change (isPoissonBracket_weightedPlanarBracket w hw).hamiltonianVectorField H u =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm (weightedPlanarVF w H u)
  apply tangentToPointDerivation_injective (I := 𝓘(ℝ, Fin n → ℂ)) u
  ext (G : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
    LinearMap.IsPoissonBracket.mvfderiv_hamiltonianVectorField, mvfderiv_eq_fderiv_apply,
    weightedPlanarBracket_apply, NormedSpace.fromTangentSpace_symm_apply]
  rw [continuousLinearMap_apply_eq_sum_complexUnits n (fderiv ℝ G u) (weightedPlanarVF w H u)]
  simp only [weightedPlanarVF_apply_re, weightedPlanarVF_apply_im, complexRealUnit_def,
    complexImagUnit_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Componentwise evaluation of
`(isPoissonBracket_weightedPlanarBracket w hw).hamiltonianVectorField` at `(H, u, k)`. -/
@[simp]
theorem hamiltonianVectorField_weightedPlanarBracket_apply {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) (H : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯)
    (u : Fin n → ℂ) (k : Fin n) :
    (isPoissonBracket_weightedPlanarBracket w hw).hamiltonianVectorField H u k =
      ⟨(1 / 2 : ℝ) * w k (u k) * fderiv ℝ H u (Pi.single k Complex.I),
        -(1 / 2 : ℝ) * w k (u k) * fderiv ℝ H u (Pi.single k (1 : ℂ))⟩ := by
  rw [hamiltonianVectorField_weightedPlanarBracket, weightedPlanarVF_def]

/-- Relating the real Hamiltonian vector field `X_H` to the complex bracket `{H, u_k}_ℂ`:
`{ofRealSmooth H, smoothCoordC n k}_ℂ u = X_H(u)_k`. -/
theorem weightedPlanarBracketC_ofReal_coord {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) (H : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯)
    (k : Fin n) (u : Fin n → ℂ) :
    weightedPlanarBracketC w hw (ofRealSmooth H) (smoothCoordC n k) u =
      (isPoissonBracket_weightedPlanarBracket w hw).hamiltonianVectorField H u k := by
  have hre : weightedPlanarBracket w hw H (coordRe n k) u =
      (1 / 2 : ℝ) * w k (u k) * fderiv ℝ H u (Pi.single k Complex.I) := by
    rw [← (isPoissonBracket_weightedPlanarBracket w hw).mvfderiv_hamiltonianVectorField,
      mvfderiv_eq_fderiv_apply, hamiltonianVectorField_weightedPlanarBracket,
      fderiv_coordRe_apply, weightedPlanarVF_apply_re]
  have him : weightedPlanarBracket w hw H (coordIm n k) u =
      -(1 / 2 : ℝ) * w k (u k) * fderiv ℝ H u (Pi.single k (1 : ℂ)) := by
    rw [← (isPoissonBracket_weightedPlanarBracket w hw).mvfderiv_hamiltonianVectorField,
      mvfderiv_eq_fderiv_apply, hamiltonianVectorField_weightedPlanarBracket,
      fderiv_coordIm_apply, weightedPlanarVF_apply_im]
  simp only [weightedPlanarBracketC_apply, smoothRePart_ofRealSmooth, smoothImPart_ofRealSmooth,
    smoothRePart_smoothCoordC, smoothImPart_smoothCoordC, map_zero, LinearMap.zero_apply,
    ContMDiffMap.coe_zero, Pi.zero_apply, sub_zero, add_zero, hre, him]
  rw [hamiltonianVectorField_weightedPlanarBracket_apply]

/-- Along any differentiable curve solving `γ' = weightedPlanarVF w H (γ t)`, the derivative of
any differentiable observable `F` equals the weighted planar bracket expression `{H, F}_w(γ t)`
even without smoothness of `w`, `H`, or `F`. -/
theorem hasDerivAt_comp_of_weightedPlanarVF {n : ℕ} (w : Fin n → ℂ → ℝ)
    {H F : (Fin n → ℂ) → ℝ} {γ : ℝ → (Fin n → ℂ)} {t : ℝ}
    (hγ : HasDerivAt γ (weightedPlanarVF w H (γ t)) t)
    (hF : DifferentiableAt ℝ F (γ t)) :
    HasDerivAt (fun s ↦ F (γ s))
      (-(1 / 2 : ℝ) * ∑ k : Fin n, w k (γ t k) *
        (fderiv ℝ H (γ t) (Pi.single k (1 : ℂ)) * fderiv ℝ F (γ t) (Pi.single k Complex.I) -
          fderiv ℝ H (γ t) (Pi.single k Complex.I) * fderiv ℝ F (γ t) (Pi.single k (1 : ℂ))))
      t := by
  have hcomp := hF.hasFDerivAt.comp_hasDerivAt t hγ
  have heq : fderiv ℝ F (γ t) (weightedPlanarVF w H (γ t)) =
      -(1 / 2 : ℝ) * ∑ k : Fin n, w k (γ t k) *
        (fderiv ℝ H (γ t) (Pi.single k (1 : ℂ)) * fderiv ℝ F (γ t) (Pi.single k Complex.I) -
          fderiv ℝ H (γ t) (Pi.single k Complex.I) * fderiv ℝ F (γ t) (Pi.single k (1 : ℂ))) := by
    rw [continuousLinearMap_apply_eq_sum_complexUnits n (fderiv ℝ F (γ t))
      (weightedPlanarVF w H (γ t))]
    simp only [weightedPlanarVF_apply_re, weightedPlanarVF_apply_im, complexRealUnit_def,
      complexImagUnit_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  exact heq ▸ hcomp

/-- Derivative of a smooth observable `F` along an integral curve of the Hamiltonian vector field
of `weightedPlanarBracket w hw`. -/
theorem deriv_eq_of_isIntegralCurve_weightedPlanarBracket {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) {H F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯}
    {γ : ℝ → (Fin n → ℂ)} {t : ℝ}
    (hγ : HasDerivAt γ
      ((isPoissonBracket_weightedPlanarBracket w hw).hamiltonianVectorField H (γ t)) t) :
    HasDerivAt (fun s ↦ F (γ s)) (weightedPlanarBracket w hw H F (γ t)) t := by
  rw [hamiltonianVectorField_weightedPlanarBracket] at hγ
  have hF : DifferentiableAt ℝ F (γ t) := F.contMDiff.contDiff.differentiable (by simp) (γ t)
  simpa only [weightedPlanarBracket_apply] using hasDerivAt_comp_of_weightedPlanarVF w hγ hF

/-- Any smooth observable `F` commuting with `H` under `weightedPlanarBracket w hw` is conserved
along every global integral curve of `H`. -/
theorem conserved_of_poissonBracket_eq_zero {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) {H F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯}
    {γ : ℝ → (Fin n → ℂ)}
    (hγ : ∀ t : ℝ, HasDerivAt γ
      ((isPoissonBracket_weightedPlanarBracket w hw).hamiltonianVectorField H (γ t)) t)
    (hHF : weightedPlanarBracket w hw H F = 0) (t : ℝ) :
    F (γ t) = F (γ 0) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ F (γ r)) 0 s := fun s ↦ by
    have hs := deriv_eq_of_isIntegralCurve_weightedPlanarBracket w hw (F := F) (hγ s)
    rwa [hHF, ContMDiffMap.coe_zero, Pi.zero_apply] at hs
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0

/-- Preconnected-set version of `conserved_of_poissonBracket_eq_zero` for `HasDerivWithinAt`
solutions (for instance on `[0, ∞)`). -/
theorem conservedOn_of_poissonBracket_eq_zero {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) {H F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯}
    {γ : ℝ → (Fin n → ℂ)} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ
      ((isPoissonBracket_weightedPlanarBracket w hw).hamiltonianVectorField H (γ t)) s t)
    (hHF : weightedPlanarBracket w hw H F = 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    F (γ t) = F (γ t₀) := by
  have hF : ∀ y : Fin n → ℂ, DifferentiableAt ℝ F y := fun y ↦
    F.contMDiff.contDiff.differentiable (by simp) y
  have hd : ∀ r ∈ s, HasDerivWithinAt (fun x ↦ F (γ x)) 0 s r := fun r hr ↦ by
    have hr' := (hF (γ r)).hasFDerivAt.comp_hasDerivWithinAt r (hγ r hr)
    have hval : fderiv ℝ F (γ r)
        ((isPoissonBracket_weightedPlanarBracket w hw).hamiltonianVectorField H (γ r)) = 0 := by
      have hm := (isPoissonBracket_weightedPlanarBracket w hw).mvfderiv_hamiltonianVectorField
        H F (γ r)
      rw [mvfderiv_eq_fderiv_apply] at hm
      rw [hm, hHF, ContMDiffMap.coe_zero, Pi.zero_apply]
    exact hval ▸ hr'
  have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x ↦ F (γ x))
    (f' := fun _ ↦ (0 : ℝ)) (C := 0) hd (fun _ _ ↦ by simp)
    (isPreconnected_iff_ordConnected.1 hs).convex ht₀ ht
  simpa [sub_eq_zero] using hnorm

end HamiltonianFlow

/-! ### 5. `U(1)`-Phase Invariance Orthogonality Lemma -/

section U1Invariance

/-- Infinitesimal `U(1)`-invariance identity: if `s ↦ F (fun k ↦ exp (i * s) * u k)` is constant
and `F` is differentiable at `u`, then `∑ k, (-y_k ∂_{x_k} F + x_k ∂_{y_k} F) = 0`. -/
theorem u1Invariant_fderiv_sum_eq_zero {n : ℕ} {F : (Fin n → ℂ) → ℝ} {u : Fin n → ℂ}
    (hF : DifferentiableAt ℝ F u)
    (hU1 : ∀ s : ℝ, F (fun k ↦ Complex.exp ((s : ℂ) * Complex.I) * u k) = F u) :
    ∑ k : Fin n,
      (-(u k).im * fderiv ℝ F u (Pi.single k (1 : ℂ)) +
        (u k).re * fderiv ℝ F u (Pi.single k Complex.I)) = 0 := by
  let rot : ℝ → (Fin n → ℂ) := fun s k ↦ Complex.exp ((s : ℂ) * Complex.I) * u k
  have hrot0 : rot 0 = u := by ext k; simp [rot]
  have hrot_d : HasDerivAt rot (fun k ↦ Complex.I * u k) 0 := by
    rw [hasDerivAt_pi]
    intro k
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I 0 := by
      have hre := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id (0 : ℝ))
      simpa using hre.mul_const Complex.I
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I)) Complex.I 0 := by
      simpa using h1.cexp
    simpa [rot, mul_comm] using hexp.mul_const (u k)
  have hf0 : HasFDerivAt F (fderiv ℝ F u) (rot 0) := hrot0 ▸ hF.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ F (rot s))
      (fderiv ℝ F u (fun k ↦ Complex.I * u k)) 0 :=
    hf0.comp_hasDerivAt 0 hrot_d
  have hconst : (fun s : ℝ ↦ F (rot s)) = fun _ ↦ F u := funext hU1
  have h0 : HasDerivAt (fun s : ℝ ↦ F (rot s)) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 (F u)
  have heq : fderiv ℝ F u (fun k ↦ Complex.I * u k) = 0 := hcomp.unique h0
  rw [continuousLinearMap_apply_eq_sum_complexUnits n (fderiv ℝ F u) (fun k ↦ Complex.I * u k)]
    at heq
  simpa [complexRealUnit_def, complexImagUnit_def, Complex.I_mul] using heq

/-- **U(1)-phase invariance orthogonality theorem**: if `F` is globally `U(1)`-invariant and at
each `u` the `w`-weighted partial derivatives of `G` match `c * (u k).re` and `c * (u k).im`
with a site-independent multiplier `c`, then `weightedPlanarBracket w hw F G = 0`. -/
theorem weightedPlanarBracket_eq_zero_of_u1Invariant {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) {F G : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯}
    (hF : ∀ (s : ℝ) (u : Fin n → ℂ),
      F (fun k ↦ Complex.exp ((s : ℂ) * Complex.I) * u k) = F u)
    (hG : ∀ u : Fin n → ℂ, ∃ c : ℝ, ∀ k : Fin n,
      w k (u k) * fderiv ℝ G u (Pi.single k (1 : ℂ)) = c * (u k).re ∧
      w k (u k) * fderiv ℝ G u (Pi.single k Complex.I) = c * (u k).im) :
    weightedPlanarBracket w hw F G = 0 := by
  ext u
  rw [weightedPlanarBracket_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  obtain ⟨c, hc⟩ := hG u
  have hF_diff : DifferentiableAt ℝ F u := F.contMDiff.contDiff.differentiable (by simp) u
  have hU1 := u1Invariant_fderiv_sum_eq_zero hF_diff (fun s ↦ hF s u)
  have hsum : ∑ k : Fin n, w k (u k) *
      (fderiv ℝ F u (Pi.single k (1 : ℂ)) * fderiv ℝ G u (Pi.single k Complex.I) -
        fderiv ℝ F u (Pi.single k Complex.I) * fderiv ℝ G u (Pi.single k (1 : ℂ))) =
      -c * ∑ k : Fin n, (-(u k).im * fderiv ℝ F u (Pi.single k (1 : ℂ)) +
        (u k).re * fderiv ℝ F u (Pi.single k Complex.I)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨hre, him⟩ := hc k
    calc w k (u k) *
          (fderiv ℝ F u (Pi.single k (1 : ℂ)) * fderiv ℝ G u (Pi.single k Complex.I) -
            fderiv ℝ F u (Pi.single k Complex.I) * fderiv ℝ G u (Pi.single k (1 : ℂ)))
        = fderiv ℝ F u (Pi.single k (1 : ℂ)) *
              (w k (u k) * fderiv ℝ G u (Pi.single k Complex.I)) -
            fderiv ℝ F u (Pi.single k Complex.I) *
              (w k (u k) * fderiv ℝ G u (Pi.single k (1 : ℂ))) := by ring
      _ = fderiv ℝ F u (Pi.single k (1 : ℂ)) * (c * (u k).im) -
          fderiv ℝ F u (Pi.single k Complex.I) * (c * (u k).re) := by rw [him, hre]
      _ = -c * (-(u k).im * fderiv ℝ F u (Pi.single k (1 : ℂ)) +
          (u k).re * fderiv ℝ F u (Pi.single k Complex.I)) := by ring
  rw [hsum, hU1, mul_zero, mul_zero]

/-- Radial-composition corollary of `weightedPlanarBracket_eq_zero_of_u1Invariant`: when
`G u = g (fun k ↦ Complex.normSq (u k))` and `w k (u k) * ∂_k g(|u|^2)` is independent of `k`,
`weightedPlanarBracket w hw F G = 0` for every `U(1)`-invariant `F`. -/
theorem weightedPlanarBracket_eq_zero_of_u1Invariant_radial {n : ℕ} (w : Fin n → ℂ → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) {F G : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯}
    (g : (Fin n → ℝ) → ℝ)
    (hF : ∀ (s : ℝ) (u : Fin n → ℂ),
      F (fun k ↦ Complex.exp ((s : ℂ) * Complex.I) * u k) = F u)
    (hGg : ∀ u : Fin n → ℂ, G u = g (fun k ↦ Complex.normSq (u k)))
    (hg : ∀ r : Fin n → ℝ, DifferentiableAt ℝ g r)
    (hc : ∀ u : Fin n → ℂ, ∃ c : ℝ, ∀ k : Fin n,
      w k (u k) * fderiv ℝ g (fun j ↦ Complex.normSq (u j)) (Pi.single k (1 : ℝ)) = c) :
    weightedPlanarBracket w hw F G = 0 := by
  refine weightedPlanarBracket_eq_zero_of_u1Invariant w hw hF fun u ↦ ?_
  obtain ⟨c, hc⟩ := hc u
  refine ⟨2 * c, fun k ↦ ?_⟩
  let ρ : (Fin n → ℂ) → (Fin n → ℝ) := fun v j ↦ Complex.normSq (v j)
  have hρ_d : HasFDerivAt ρ
      (ContinuousLinearMap.pi fun j ↦
        (2 * (u j).re) • coordReCLM n j + (2 * (u j).im) • coordImCLM n j) u := by
    rw [hasFDerivAt_pi]
    intro j
    have hre : HasFDerivAt (fun v : Fin n → ℂ ↦ (v j).re) (coordReCLM n j) u :=
      (coordReCLM n j).hasFDerivAt
    have him : HasFDerivAt (fun v : Fin n → ℂ ↦ (v j).im) (coordImCLM n j) u :=
      (coordImCLM n j).hasFDerivAt
    have hsq : HasFDerivAt (fun v : Fin n → ℂ ↦ Complex.normSq (v j))
        ((2 * (u j).re) • coordReCLM n j + (2 * (u j).im) • coordImCLM n j) u := by
      convert (hre.mul hre).add (him.mul him) using 1
      · ext v; simp [Complex.normSq_apply]
      · ext v; simp [coordReCLM, coordImCLM]; ring
    exact hsq
  have hG_eq : (G : (Fin n → ℂ) → ℝ) = g ∘ ρ := funext hGg
  have hG_fderiv : fderiv ℝ G u =
      (fderiv ℝ g (ρ u)).comp
        (ContinuousLinearMap.pi fun j ↦
          (2 * (u j).re) • coordReCLM n j + (2 * (u j).im) • coordImCLM n j) := by
    rw [hG_eq]
    exact ((hg (ρ u)).hasFDerivAt.comp u hρ_d).fderiv
  have hpi_re : (ContinuousLinearMap.pi fun j ↦
      (2 * (u j).re) • coordReCLM n j + (2 * (u j).im) • coordImCLM n j)
      (Pi.single k (1 : ℂ)) = (2 * (u k).re) • Pi.single k (1 : ℝ) := by
    ext j
    by_cases hjk : j = k <;> simp [coordReCLM, coordImCLM, hjk]
  have hpi_im : (ContinuousLinearMap.pi fun j ↦
      (2 * (u j).re) • coordReCLM n j + (2 * (u j).im) • coordImCLM n j)
      (Pi.single k Complex.I) = (2 * (u k).im) • Pi.single k (1 : ℝ) := by
    ext j
    by_cases hjk : j = k <;> simp [coordReCLM, coordImCLM, hjk]
  constructor
  · rw [hG_fderiv, ContinuousLinearMap.comp_apply, hpi_re, map_smul, smul_eq_mul]
    calc w k (u k) * ((2 * (u k).re) * fderiv ℝ g (ρ u) (Pi.single k (1 : ℝ)))
        = 2 * (w k (u k) * fderiv ℝ g (ρ u) (Pi.single k (1 : ℝ))) * (u k).re := by ring
      _ = 2 * c * (u k).re := by rw [hc k]
  · rw [hG_fderiv, ContinuousLinearMap.comp_apply, hpi_im, map_smul, smul_eq_mul]
    calc w k (u k) * ((2 * (u k).im) * fderiv ℝ g (ρ u) (Pi.single k (1 : ℝ)))
        = 2 * (w k (u k) * fderiv ℝ g (ρ u) (Pi.single k (1 : ℝ))) * (u k).im := by ring
      _ = 2 * c * (u k).im := by rw [hc k]

/-- Pointwise `HasDerivAt` version of the `U(1)`-invariance cancellation theorem for possibly
non-smooth weights `w` and `C^1` observables `G`: if `H` is `U(1)`-invariant and differentiable
at `γ t`, `G` has `w`-weighted partial derivatives `(c * x_k, c * y_k)` at `γ t`, and `γ` solves
`γ' = weightedPlanarVF w H (γ t)`, then `(G ∘ γ)'(t) = 0`. -/
theorem hasDerivAt_zero_of_u1Invariant_weightedPlanarVF {n : ℕ} (w : Fin n → ℂ → ℝ)
    {H G : (Fin n → ℂ) → ℝ} {γ : ℝ → (Fin n → ℂ)} {t : ℝ}
    (hγ : HasDerivAt γ (weightedPlanarVF w H (γ t)) t)
    (hH_diff : DifferentiableAt ℝ H (γ t))
    (hG_diff : DifferentiableAt ℝ G (γ t))
    (hH_U1 : ∀ s : ℝ, H (fun k ↦ Complex.exp ((s : ℂ) * Complex.I) * γ t k) = H (γ t))
    (hG_rad : ∃ c : ℝ, ∀ k : Fin n,
      w k (γ t k) * fderiv ℝ G (γ t) (Pi.single k (1 : ℂ)) = c * (γ t k).re ∧
      w k (γ t k) * fderiv ℝ G (γ t) (Pi.single k Complex.I) = c * (γ t k).im) :
    HasDerivAt (fun s ↦ G (γ s)) 0 t := by
  have hd := hasDerivAt_comp_of_weightedPlanarVF w (F := G) hγ hG_diff
  obtain ⟨c, hc⟩ := hG_rad
  have hU1 := u1Invariant_fderiv_sum_eq_zero hH_diff hH_U1
  have hzero : -(1 / 2 : ℝ) * ∑ k : Fin n, w k (γ t k) *
      (fderiv ℝ H (γ t) (Pi.single k (1 : ℂ)) * fderiv ℝ G (γ t) (Pi.single k Complex.I) -
        fderiv ℝ H (γ t) (Pi.single k Complex.I) *
          fderiv ℝ G (γ t) (Pi.single k (1 : ℂ))) = 0 := by
    have hsum : ∑ k : Fin n, w k (γ t k) *
        (fderiv ℝ H (γ t) (Pi.single k (1 : ℂ)) * fderiv ℝ G (γ t) (Pi.single k Complex.I) -
          fderiv ℝ H (γ t) (Pi.single k Complex.I) * fderiv ℝ G (γ t) (Pi.single k (1 : ℂ))) =
        -c * ∑ k : Fin n, (-(γ t k).im * fderiv ℝ H (γ t) (Pi.single k (1 : ℂ)) +
          (γ t k).re * fderiv ℝ H (γ t) (Pi.single k Complex.I)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      obtain ⟨hre, him⟩ := hc k
      calc w k (γ t k) *
            (fderiv ℝ H (γ t) (Pi.single k (1 : ℂ)) * fderiv ℝ G (γ t) (Pi.single k Complex.I) -
              fderiv ℝ H (γ t) (Pi.single k Complex.I) * fderiv ℝ G (γ t) (Pi.single k (1 : ℂ)))
          = fderiv ℝ H (γ t) (Pi.single k (1 : ℂ)) *
              (w k (γ t k) * fderiv ℝ G (γ t) (Pi.single k Complex.I)) -
            fderiv ℝ H (γ t) (Pi.single k Complex.I) *
              (w k (γ t k) * fderiv ℝ G (γ t) (Pi.single k (1 : ℂ))) := by ring
        _ = fderiv ℝ H (γ t) (Pi.single k (1 : ℂ)) * (c * (γ t k).im) -
            fderiv ℝ H (γ t) (Pi.single k Complex.I) * (c * (γ t k).re) := by rw [him, hre]
        _ = -c * (-(γ t k).im * fderiv ℝ H (γ t) (Pi.single k (1 : ℂ)) +
            (γ t k).re * fderiv ℝ H (γ t) (Pi.single k Complex.I)) := by ring
    rw [hsum, hU1, mul_zero, mul_zero]
  exact hzero ▸ hd

end U1Invariance

/-! ### 6. Gerdjikov–Ivanov–Kulish (GIK) Bracket Specialization -/

section GIK

/-- GIK site weights `w_k(z) = 1 + |z|²` on `Fin n → ℂ`. -/
noncomputable def gikWeights (n : ℕ) (_ : Fin n) (z : ℂ) : ℝ :=
  1 + Complex.normSq z

/-- Definitional formula for `gikWeights`. -/
theorem gikWeights_def (n : ℕ) (k : Fin n) (z : ℂ) :
    gikWeights n k z = 1 + Complex.normSq z := by rfl

@[simp]
theorem gikWeights_apply (n : ℕ) (k : Fin n) (z : ℂ) :
    gikWeights n k z = 1 + Complex.normSq z := by rfl

/-- Smoothness of the GIK weights `1 + |z|²`. -/
theorem contDiff_gikWeights (n : ℕ) (k : Fin n) :
    ContDiff ℝ ∞ (gikWeights n k) := by
  have hfun : gikWeights n k = fun z : ℂ ↦ 1 + (Complex.reCLM z * Complex.reCLM z +
      Complex.imCLM z * Complex.imCLM z) := by
    ext z; simp [gikWeights, Complex.normSq_apply]
  rw [hfun]
  exact contDiff_const.add
    ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))

/-- The Gerdjikov–Ivanov–Kulish (GIK) Poisson bracket on `C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯`. -/
noncomputable def gikBracket (n : ℕ) :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯ :=
  weightedPlanarBracket (gikWeights n) (contDiff_gikWeights n)

/-- Definitional formula for `gikBracket`. -/
theorem gikBracket_def (n : ℕ) :
    gikBracket n = weightedPlanarBracket (gikWeights n) (contDiff_gikWeights n) := by rfl

@[simp]
theorem gikBracket_apply (n : ℕ) (F G : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯) (u : Fin n → ℂ) :
    gikBracket n F G u =
      -(1 / 2 : ℝ) * ∑ k : Fin n, (1 + Complex.normSq (u k)) *
        (fderiv ℝ F u (Pi.single k (1 : ℂ)) * fderiv ℝ G u (Pi.single k Complex.I) -
          fderiv ℝ F u (Pi.single k Complex.I) * fderiv ℝ G u (Pi.single k (1 : ℂ))) := by
  simp [gikBracket]

/-- `gikBracket n` is a Poisson bracket on `C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯`. -/
theorem isPoissonBracket_gikBracket (n : ℕ) : (gikBracket n).IsPoissonBracket :=
  isPoissonBracket_weightedPlanarBracket (gikWeights n) (contDiff_gikWeights n)

/-- Complex-valued GIK Poisson bracket. -/
noncomputable def gikBracketC (n : ℕ)
    (F G : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℂ), ℂ⟯) :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℂ), ℂ⟯ :=
  weightedPlanarBracketC (gikWeights n) (contDiff_gikWeights n) F G

/-- Definitional formula for `gikBracketC`. -/
theorem gikBracketC_def (n : ℕ) :
    gikBracketC n = weightedPlanarBracketC (gikWeights n) (contDiff_gikWeights n) := by rfl

@[simp]
theorem gikBracketC_apply (n : ℕ)
    (F G : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℂ), ℂ⟯) (u : Fin n → ℂ) :
    gikBracketC n F G u =
      ⟨gikBracket n (smoothRePart F) (smoothRePart G) u -
          gikBracket n (smoothImPart F) (smoothImPart G) u,
        gikBracket n (smoothRePart F) (smoothImPart G) u +
          gikBracket n (smoothImPart F) (smoothRePart G) u⟩ := by rfl

/-- GIK coordinate bracket `{u_k, u_m^*} = i * (1 + |u_k|^2) * δ_{km}`. -/
theorem gikBracketC_coord_conj (n : ℕ) (k m : Fin n) (u : Fin n → ℂ) :
    gikBracketC n (smoothCoordC n k) (smoothCoordConjC n m) u =
      if k = m then Complex.I * ((1 + Complex.normSq (u k) : ℝ) : ℂ) else 0 := by
  simpa [gikBracketC_def] using
    weightedPlanarBracketC_coord_conj (gikWeights n) (contDiff_gikWeights n) k m u

/-- GIK coordinate bracket `{u_k, u_m} = 0`. -/
theorem gikBracketC_coord_coord (n : ℕ) (k m : Fin n) (u : Fin n → ℂ) :
    gikBracketC n (smoothCoordC n k) (smoothCoordC n m) u = 0 :=
  weightedPlanarBracketC_coord_coord (gikWeights n) (contDiff_gikWeights n) k m u

/-- GIK coordinate bracket `{u_k^*, u_m^*} = 0`. -/
theorem gikBracketC_conj_conj (n : ℕ) (k m : Fin n) (u : Fin n → ℂ) :
    gikBracketC n (smoothCoordConjC n k) (smoothCoordConjC n m) u = 0 :=
  weightedPlanarBracketC_conj_conj (gikWeights n) (contDiff_gikWeights n) k m u

/-- Explicit component formula for the Hamiltonian vector field of `gikBracket n`. -/
@[simp]
theorem hamiltonianVectorField_gikBracket (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯) (u : Fin n → ℂ) (k : Fin n) :
    (isPoissonBracket_gikBracket n).hamiltonianVectorField H u k =
      ⟨(1 / 2 : ℝ) * (1 + Complex.normSq (u k)) * fderiv ℝ H u (Pi.single k Complex.I),
        -(1 / 2 : ℝ) * (1 + Complex.normSq (u k)) * fderiv ℝ H u (Pi.single k (1 : ℂ))⟩ := by
  exact (hamiltonianVectorField_weightedPlanarBracket_apply
    (gikWeights n) (contDiff_gikWeights n) H u k).trans (by simp [gikWeights_apply])

/-- The GIK conserved product `Π(u) = ∏ k, (1 + |u_k|^2)` as a smooth function on `Fin n → ℂ`. -/
noncomputable def gikProduct (n : ℕ) :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯ :=
  ⟨fun u ↦ ∏ k : Fin n, (1 + Complex.normSq (u k)), by
    have hprod : ContDiff ℝ ∞ (fun u : Fin n → ℂ ↦ ∏ k : Fin n, (1 + Complex.normSq (u k))) :=
      contDiff_prod fun k _ ↦ (contDiff_gikWeights n k).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k).contDiff
    exact hprod.contMDiff⟩

/-- Definitional formula for `gikProduct`. -/
theorem gikProduct_def (n : ℕ) :
    ⇑(gikProduct n) = fun u : Fin n → ℂ ↦ ∏ k : Fin n, (1 + Complex.normSq (u k)) := by rfl

@[simp]
theorem gikProduct_apply (n : ℕ) (u : Fin n → ℂ) :
    gikProduct n u = ∏ k : Fin n, (1 + Complex.normSq (u k)) := by rfl

private lemma hasFDerivAt_prod_one_add {n : ℕ} (s : Finset (Fin n)) (ρ : Fin n → ℝ) :
    HasFDerivAt (fun r : Fin n → ℝ ↦ ∏ i ∈ s, (1 + r i))
      (∑ i ∈ s, (∏ j ∈ s.erase i, (1 + ρ j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) ρ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact hasFDerivAt_const 1 ρ
  | insert a s ha ih =>
    have ha_term : HasFDerivAt (fun r : Fin n → ℝ ↦ 1 + r a)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a) ρ := by
      have h0 := (hasFDerivAt_const (1 : ℝ) ρ).add
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a).hasFDerivAt
      rwa [zero_add] at h0
    have hmul := ha_term.mul ih
    convert hmul using 1
    · ext r; exact Finset.prod_insert ha
    · rw [Finset.sum_insert ha, Finset.erase_insert ha]
      ext v
      simp only [add_apply, FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ContinuousLinearMap.proj_apply]
      rw [Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]
      ring

/-- Any `U(1)`-invariant smooth function Poisson-commutes with `gikProduct n` under
`gikBracket n`. -/
theorem gikBracket_eq_zero_of_u1Invariant_gikProduct {n : ℕ}
    {F : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; ℝ⟯}
    (hF : ∀ (s : ℝ) (u : Fin n → ℂ),
      F (fun k ↦ Complex.exp ((s : ℂ) * Complex.I) * u k) = F u) :
    gikBracket n F (gikProduct n) = 0 := by
  refine weightedPlanarBracket_eq_zero_of_u1Invariant_radial (gikWeights n)
    (contDiff_gikWeights n) (fun r : Fin n → ℝ ↦ ∏ k : Fin n, (1 + r k)) hF
    (fun u ↦ gikProduct_apply n u) ?_ ?_
  · intro r
    have hcd : ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ ∏ k : Fin n, (1 + x k)) :=
      contDiff_prod (t := Finset.univ) fun k _ ↦
        contDiff_const.add
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).contDiff
    exact hcd.differentiable (by simp) r
  · intro u
    refine ⟨gikProduct n u, fun k ↦ ?_⟩
    let ρ : Fin n → ℝ := fun j ↦ Complex.normSq (u j)
    have hfderiv := (hasFDerivAt_prod_one_add Finset.univ ρ).fderiv
    rw [hfderiv, FunLike.coe_sum, Finset.sum_apply]
    have hsingle : ∑ j : Fin n, ((∏ i ∈ Finset.univ.erase j, (1 + ρ i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)
        (Pi.single k (1 : ℝ)) = ∏ i ∈ Finset.univ.erase k, (1 + ρ i) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsingle]
    change (1 + Complex.normSq (u k)) * ∏ i ∈ Finset.univ.erase k, (1 + ρ i) = gikProduct n u
    rw [gikProduct_apply]
    exact Finset.mul_prod_erase Finset.univ (fun i ↦ 1 + Complex.normSq (u i)) (Finset.mem_univ k)

end GIK

end Papers.arxiv_2303_14493
