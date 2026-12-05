module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Fourier Analysis on
   $\mathbb{T}^m\times\mathbb{R}^n$ and Applications to Global Hypoellipticity",
   arXiv:2306.15578, https://arxiv.org/abs/2306.15578. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Papers.arxiv_2306_15578.SchwartzDecay
public import Papers.arxiv_2306_15578.TorusPrimitives

import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Tempered Distributions and Distributional Partial Fourier Transforms

This module formalizes the distributional partial and mixed Fourier transforms on
$\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ (`TorusEuclidDistrib m n`), canonical embeddings of
test functions and polynomially bounded functions, polynomial growth bounds of torus Fourier modes,
and series/integral Fourier inversion and uniqueness on distributions:

1. **Euclidean Schwartz Fourier operators**: `partialFourierEuclidCLM`,
   `invPartialFourierEuclidCLM`, `partialFourierEuclidCLE`, and `charTensorSchwartz` compatibility.
2. **Distributional partial and mixed Fourier transforms**: `distribPartialFourierRn`,
   `distribInvPartialFourierRn`, `distribPartialFourierRnCLE`, `distribPartialFourierTorus`, and
   `distribMixedPartialFourier`, with `distribMixedPartialFourier_eq`.
3. **Canonical embeddings and classical consistency**: `schwartzToDistrib` (with
   `schwartzToDistrib_injective`), `IsRegularSchwartzDistrib`, `tempGrowthToDistrib`, and
   consistency with classical partial and mixed Fourier transforms on test functions.
4. **Polynomial growth of torus distributional Fourier modes**: `euclidMultiSeminorm`
   ($\tilde{p}_N$), two-sided equivalence with `SchwartzMap.seminorm`, and
   `distribPartialFourierTorus_decay`.
5. **Distributional torus Fourier synthesis and inversion**: `distribInvPartialFourierTorus`,
   `existsUnique_distribInvPartialFourierTorus`, `distribInvPartialFourierTorus_tendsto`, and
   mutual inversion with `distribPartialFourierTorus`.
6. **Polynomial-growth Euclidean and mixed distributional Fourier inversion**:
   `distribOfPolyGrowthInvRn`, `distribPartialFourierRn_distribOfPolyGrowthInvRn`,
   `distribInvMixedPartialFourier`, `distribMixedPartialFourier_distribInvMixedPartialFourier`,
   `eq_zero_of_distribMixedPartialFourier_eq_zero`, and `eq_of_distribMixedPartialFourier_eq`.

## Main declarations

* `Papers.«arxiv-2306.15578».partialFourierEuclidCLM`,
  `Papers.«arxiv-2306.15578».invPartialFourierEuclidCLM`,
  `Papers.«arxiv-2306.15578».partialFourierEuclidCLE`
* `Papers.«arxiv-2306.15578».distribPartialFourierRn`,
  `Papers.«arxiv-2306.15578».distribInvPartialFourierRn`,
  `Papers.«arxiv-2306.15578».distribPartialFourierTorus`,
  `Papers.«arxiv-2306.15578».distribMixedPartialFourier`
* `Papers.«arxiv-2306.15578».schwartzToDistrib`,
  `Papers.«arxiv-2306.15578».IsRegularSchwartzDistrib`,
  `Papers.«arxiv-2306.15578».tempGrowthToDistrib`
* `Papers.«arxiv-2306.15578».euclidMultiSeminorm`,
  `Papers.«arxiv-2306.15578».distribPartialFourierTorus_decay`
* `Papers.«arxiv-2306.15578».distribInvPartialFourierTorus`,
  `Papers.«arxiv-2306.15578».distribOfPolyGrowthInvRn`,
  `Papers.«arxiv-2306.15578».distribInvMixedPartialFourier`,
  `Papers.«arxiv-2306.15578».eq_of_distribMixedPartialFourier_eq`

## Source correspondence

* Section 2, lines 269–388 of `main_atual.tex`:
  distributional partial and mixed Fourier transforms and classical consistency (lines 269–285),
  torus mode polynomial bound (lines 286–300), torus series synthesis and inversion (lines 319–353),
  Euclidean polynomial-growth Fourier inversion (lines 354–376), and mixed polynomial-growth
  Fourier inversion (lines 377–388).
-/

public section

namespace Papers.arxiv_2306_15578

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal FourierTransform LineDeriv Manifold
  NNReal Real RealInnerProductSpace SchwartzMap Uniformity
open scoped Papers.arxiv_2306_15578

/-! ### Section 1: Euclidean Schwartz Partial Fourier Continuous Linear Maps -/

/-- Partial Fourier transform $\mathcal{F}_{\mathbb{R}^n}(f)(\xi) =
\int_{\mathbb{R}^n} f(x) e^{-i x \cdot \xi}\,dx$ as a continuous linear map on `𝓢(Euclid n, ℂ)`. -/
def partialFourierEuclidCLM (n : ℕ) : 𝓢(Euclid n, ℂ) →L[ℂ] 𝓢(Euclid n, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
    (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')) :
      Euclid n ≃L[ℝ] Euclid n)).comp (SchwartzMap.fourierTransformCLM ℂ)

@[simp, grind =] theorem partialFourierEuclidCLM_apply (n : ℕ) (f : 𝓢(Euclid n, ℂ))
    (ξ : Euclid n) :
    partialFourierEuclidCLM n f ξ = ∫ x : Euclid n, f x * euclidChar (-ξ) x := by
  change (𝓕 (f : Euclid n → ℂ)) ((2 * Real.pi)⁻¹ • ξ) = _
  rw [Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  have hchar : (𝐞 (-⟪x, (2 * Real.pi)⁻¹ • ξ⟫) : ℂ) = euclidChar (-ξ) x := by
    have h1 := (TauCeti.exp_inner_mul_I_eq_fourierChar x (-ξ)).symm
    rw [smul_neg, inner_neg_right] at h1; rw [h1, euclidChar_def, mul_comm]
  rw [Circle.smul_def, smul_eq_mul, hchar, mul_comm]

/-- Inverse partial Fourier transform $\mathcal{F}_{\mathbb{R}^n}^{-1}(g)(x) =
(2\pi)^{-n} \int_{\mathbb{R}^n} g(\xi) e^{i x \cdot \xi}\,d\xi$ as a continuous linear map on
`𝓢(Euclid n, ℂ)`. -/
def invPartialFourierEuclidCLM (n : ℕ) : 𝓢(Euclid n, ℂ) →L[ℂ] 𝓢(Euclid n, ℂ) :=
  (((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := Euclid n)).toContinuousLinearEquiv).comp
    (SchwartzMap.fourierTransformCLM ℂ)).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne') : Euclid n ≃L[ℝ] Euclid n)))

@[simp, grind =] theorem invPartialFourierEuclidCLM_apply (n : ℕ) (g : 𝓢(Euclid n, ℂ))
    (x : Euclid n) :
    invPartialFourierEuclidCLM n g x =
      ((2 * Real.pi : ℂ) ^ n)⁻¹ * ∫ ξ : Euclid n, g ξ * euclidChar x ξ := by
  let ψ : 𝓢(Euclid n, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne') :
      Euclid n ≃L[ℝ] Euclid n) g
  have hcoe : (invPartialFourierEuclidCLM n g) x = (𝓕⁻ (ψ : Euclid n → ℂ)) x := by
    change (𝓕⁻ ψ) x = _; rw [SchwartzMap.fourierInv_coe]
  rw [hcoe]; change (𝓕⁻ (fun η : Euclid n ↦ g ((2 * Real.pi) • η))) x = _
  rw [TauCeti.fourierInv_comp_smul (g : Euclid n → ℂ) (2 * Real.pi) x,
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos Real.two_pi_pos n), Real.fourierInv_eq,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
  have hchar : (𝐞 ⟪ξ, (2 * Real.pi)⁻¹ • x⟫ : ℂ) = euclidChar x ξ := by
    rw [← TauCeti.exp_inner_mul_I_eq_fourierChar ξ x, euclidChar_def, real_inner_comm, mul_comm]
  rw [Circle.smul_def, smul_eq_mul, hchar, mul_comm]

@[simp] theorem invPartialFourierEuclidCLM_partialFourierEuclidCLM (n : ℕ) (f : 𝓢(Euclid n, ℂ)) :
    invPartialFourierEuclidCLM n (partialFourierEuclidCLM n f) = f := by
  let ψf := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
    (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne') : Euclid n ≃L[ℝ] Euclid n)
    (partialFourierEuclidCLM n f)
  have h : ψf = 𝓕 f := by
    ext η; change (𝓕 f) ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • η)) = (𝓕 f) η
    rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  change 𝓕⁻ ψf = f; rw [h, FourierPair.fourierInv_fourier_eq]

@[simp] theorem partialFourierEuclidCLM_invPartialFourierEuclidCLM (n : ℕ) (g : 𝓢(Euclid n, ℂ)) :
    partialFourierEuclidCLM n (invPartialFourierEuclidCLM n g) = g := by
  let ψs := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
    (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne') : Euclid n ≃L[ℝ] Euclid n) g
  have h : invPartialFourierEuclidCLM n g = 𝓕⁻ ψs := rfl
  ext ξ; rw [h]; change (𝓕 (𝓕⁻ ψs)) ((2 * Real.pi)⁻¹ • ξ) = g ξ
  rw [FourierInvPair.fourier_fourierInv_eq]
  change g ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ)) = g ξ
  rw [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]

theorem invPartialFourierEuclidCLM_comp (n : ℕ) :
    (invPartialFourierEuclidCLM n).comp (partialFourierEuclidCLM n) =
      ContinuousLinearMap.id ℂ 𝓢(Euclid n, ℂ) := by ext f ξ; simp

theorem partialFourierEuclidCLM_comp_inv (n : ℕ) :
    (partialFourierEuclidCLM n).comp (invPartialFourierEuclidCLM n) =
      ContinuousLinearMap.id ℂ 𝓢(Euclid n, ℂ) := by ext g ξ; simp

/-- Continuous linear equivalence on `𝓢(Euclid n, ℂ)` induced by `partialFourierEuclidCLM`. -/
def partialFourierEuclidCLE (n : ℕ) : 𝓢(Euclid n, ℂ) ≃L[ℂ] 𝓢(Euclid n, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (partialFourierEuclidCLM n) (invPartialFourierEuclidCLM n)
    (invPartialFourierEuclidCLM_partialFourierEuclidCLM n)
    (partialFourierEuclidCLM_invPartialFourierEuclidCLM n)

@[simp] theorem partialFourierEuclidCLE_apply (n : ℕ) (f : 𝓢(Euclid n, ℂ)) :
    partialFourierEuclidCLE n f = partialFourierEuclidCLM n f := by rfl

@[simp] theorem partialFourierEuclidCLE_symm_apply (n : ℕ) (g : 𝓢(Euclid n, ℂ)) :
    (partialFourierEuclidCLE n).symm g = invPartialFourierEuclidCLM n g := by rfl

theorem partialFourierRnCLM_charTensorSchwartz {m n : ℕ} (k : Fin m → ℤ) (ψ : 𝓢(Euclid n, ℂ)) :
    partialFourierRnCLM m n (charTensorSchwartz k ψ) =
      charTensorSchwartz k (partialFourierEuclidCLM n ψ) := by
  ext ⟨t, ξ⟩
  rw [partialFourierRnCLM_apply, partialFourierRn_def, charTensorSchwartz_apply,
    partialFourierEuclidCLM_apply]
  have hfn : (fun x : Euclid n ↦ charTensorSchwartz k ψ (t, x) * euclidChar (-ξ) x) =
      fun x ↦ torusChar k t * (ψ x * euclidChar (-ξ) x) :=
    funext fun x ↦ by rw [charTensorSchwartz_apply, mul_assoc]
  rw [hfn, integral_const_mul]

theorem invPartialFourierRnCLM_charTensorSchwartz {m n : ℕ} (k : Fin m → ℤ) (ψ : 𝓢(Euclid n, ℂ)) :
    invPartialFourierRnCLM m n (charTensorSchwartz k ψ) =
      charTensorSchwartz k (invPartialFourierEuclidCLM n ψ) := by
  ext ⟨t, x⟩
  rw [invPartialFourierRnCLM_apply, invPartialFourierRn_def, charTensorSchwartz_apply,
    invPartialFourierEuclidCLM_apply]
  have hfn : (fun ξ : Euclid n ↦ charTensorSchwartz k ψ (t, ξ) * euclidChar x ξ) =
      fun ξ ↦ torusChar k t * (ψ ξ * euclidChar x ξ) :=
    funext fun ξ ↦ by rw [charTensorSchwartz_apply, mul_assoc]
  rw [hfn, integral_const_mul]; ring

/-! ### Section 2: Distributional Partial and Mixed Fourier Transforms -/

private lemma schwartzSeminorm_complex_eq_real {n : ℕ} (r s : ℕ) (ψ : 𝓢(Euclid n, ℂ)) :
    SchwartzMap.seminorm ℂ r s ψ = SchwartzMap.seminorm ℝ r s ψ :=
  le_antisymm
    (SchwartzMap.seminorm_le_bound ℂ r s ψ (apply_nonneg _ _) fun x ↦ ψ.le_seminorm ℝ r s x)
    (SchwartzMap.seminorm_le_bound ℝ r s ψ (apply_nonneg _ _) fun x ↦ ψ.le_seminorm ℂ r s x)

private def charTensorSchwartzCLM {m n : ℕ} (k : Fin m → ℤ) :
    𝓢(Euclid n, ℂ) →L[ℂ] TorusEuclidSchwartz m n :=
  let L : 𝓢(Euclid n, ℂ) →ₗ[ℂ] TorusEuclidSchwartz m n :=
    { toFun := charTensorSchwartz k
      map_add' := fun _ _ ↦ by ext ⟨_, _⟩; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext ⟨_, _⟩; simp [mul_left_comm] }
  ⟨L, WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ (Euclid n) ℂ)
    TorusEuclidSchwartz.withSeminorms_individual L fun ⟨α, β, γ⟩ ↦ by
      let C : ℝ := ∏ i : Fin m, ‖(k i : ℂ)‖ ^ (α i)
      refine ⟨{(multiIndexLen γ, multiIndexLen β)}, ⟨C, Finset.prod_nonneg fun _ _ ↦ by positivity⟩,
        Seminorm.le_def.mpr fun ψ ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton, schwartzSeminormFamily]
      change schwartzTorusSeminorm m n α β γ (charTensorSchwartz k ψ) ≤
        C * SchwartzMap.seminorm ℂ (multiIndexLen γ) (multiIndexLen β) ψ
      rw [schwartzSeminorm_complex_eq_real]
      exact schwartzTorusSeminorm_charTensorSchwartz_le k ψ α β γ⟩

/-- Distributional Euclidean partial Fourier transform
$\mathcal{F}_{\mathbb{R}^n} : \mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n) \to
\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ acting by
$\langle \mathcal{F}_{\mathbb{R}^n} u, f \rangle = \langle u, \mathcal{F}_{\mathbb{R}^n} f \rangle$.
-/
def distribPartialFourierRn {m n : ℕ} : TorusEuclidDistrib m n →L[ℂ] TorusEuclidDistrib m n :=
  (partialFourierRnCLM m n).precomp ℂ

theorem distribPartialFourierRn_def {m n : ℕ} (u : TorusEuclidDistrib m n)
    (f : TorusEuclidSchwartz m n) :
    distribPartialFourierRn u f = u (partialFourierRnCLM m n f) := by rfl

@[simp, grind =] theorem distribPartialFourierRn_apply {m n : ℕ} (u : TorusEuclidDistrib m n)
    (f : TorusEuclidSchwartz m n) :
    distribPartialFourierRn u f = u (partialFourierRnCLM m n f) := by rfl

/-- Distributional inverse Euclidean partial Fourier transform
$\mathcal{F}_{\mathbb{R}^n}^{-1} : \mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n) \to
\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ acting by
$\langle \mathcal{F}_{\mathbb{R}^n}^{-1} u, f \rangle =
\langle u, \mathcal{F}_{\mathbb{R}^n}^{-1} f \rangle$. -/
def distribInvPartialFourierRn {m n : ℕ} : TorusEuclidDistrib m n →L[ℂ] TorusEuclidDistrib m n :=
  (invPartialFourierRnCLM m n).precomp ℂ

theorem distribInvPartialFourierRn_def {m n : ℕ} (u : TorusEuclidDistrib m n)
    (f : TorusEuclidSchwartz m n) :
    distribInvPartialFourierRn u f = u (invPartialFourierRnCLM m n f) := by rfl

@[simp, grind =] theorem distribInvPartialFourierRn_apply {m n : ℕ} (u : TorusEuclidDistrib m n)
    (f : TorusEuclidSchwartz m n) :
    distribInvPartialFourierRn u f = u (invPartialFourierRnCLM m n f) := by rfl

@[simp] theorem distribInvPartialFourierRn_distribPartialFourierRn {m n : ℕ}
    (u : TorusEuclidDistrib m n) :
    distribInvPartialFourierRn (distribPartialFourierRn u) = u := by
  ext f; simp only [distribInvPartialFourierRn_apply, distribPartialFourierRn_apply]
  exact congr_arg u (by simpa only [partialFourierRnCLE_apply, partialFourierRnCLE_symm_apply]
    using (partialFourierRnCLE m n).apply_symm_apply f)

@[simp] theorem distribPartialFourierRn_distribInvPartialFourierRn {m n : ℕ}
    (u : TorusEuclidDistrib m n) :
    distribPartialFourierRn (distribInvPartialFourierRn u) = u := by
  ext f; simp only [distribPartialFourierRn_apply, distribInvPartialFourierRn_apply]
  exact congr_arg u (by simpa only [partialFourierRnCLE_apply, partialFourierRnCLE_symm_apply]
    using (partialFourierRnCLE m n).symm_apply_apply f)

theorem distribInvPartialFourierRn_comp (m n : ℕ) :
    (distribInvPartialFourierRn (m := m) (n := n)).comp distribPartialFourierRn =
      ContinuousLinearMap.id ℂ (TorusEuclidDistrib m n) := by ext u f; simp

theorem distribPartialFourierRn_comp_inv (m n : ℕ) :
    (distribPartialFourierRn (m := m) (n := n)).comp distribInvPartialFourierRn =
      ContinuousLinearMap.id ℂ (TorusEuclidDistrib m n) := by ext u f; simp

/-- Continuous linear equivalence on `TorusEuclidDistrib m n` induced by
`distribPartialFourierRn`. -/
def distribPartialFourierRnCLE (m n : ℕ) : TorusEuclidDistrib m n ≃L[ℂ] TorusEuclidDistrib m n :=
  ContinuousLinearEquiv.equivOfInverse distribPartialFourierRn distribInvPartialFourierRn
    distribInvPartialFourierRn_distribPartialFourierRn
    distribPartialFourierRn_distribInvPartialFourierRn

@[simp] theorem distribPartialFourierRnCLE_apply {m n : ℕ} (u : TorusEuclidDistrib m n) :
    distribPartialFourierRnCLE m n u = distribPartialFourierRn u := by rfl

@[simp] theorem distribPartialFourierRnCLE_symm_apply {m n : ℕ} (u : TorusEuclidDistrib m n) :
    (distribPartialFourierRnCLE m n).symm u = distribInvPartialFourierRn u := by rfl

/-- Distributional torus partial Fourier coefficient
$\mathcal{F}_{\mathbb{T}^m}(u)(k, \cdot) \in \mathcal{S}'(\mathbb{R}^n)$ acting on
$f \in \mathcal{S}(\mathbb{R}^n)$ by $(2\pi)^{-m} \langle u(t, x), e^{-i k \cdot t} f(x) \rangle$.
-/
def distribPartialFourierTorus {m n : ℕ} (u : TorusEuclidDistrib m n) (k : Fin m → ℤ) :
    𝓢'(Euclid n, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(Euclid n, ℂ) ℂ
    ((((2 * Real.pi : ℂ) ^ m)⁻¹) • (u.comp (charTensorSchwartzCLM (-k))))

theorem distribPartialFourierTorus_def {m n : ℕ} (u : TorusEuclidDistrib m n) (k : Fin m → ℤ)
    (f : 𝓢(Euclid n, ℂ)) : distribPartialFourierTorus u k f =
      ((2 * Real.pi : ℂ) ^ m)⁻¹ * u (charTensorSchwartz (-k) f) := by rfl

@[simp, grind =] theorem distribPartialFourierTorus_apply {m n : ℕ} (u : TorusEuclidDistrib m n)
    (k : Fin m → ℤ) (f : 𝓢(Euclid n, ℂ)) : distribPartialFourierTorus u k f =
      ((2 * Real.pi : ℂ) ^ m)⁻¹ * u (charTensorSchwartz (-k) f) := by rfl

@[simp] theorem distribPartialFourierTorus_zero {m n : ℕ} (k : Fin m → ℤ) :
    distribPartialFourierTorus (0 : TorusEuclidDistrib m n) k = 0 := by ext f; simp

theorem distribPartialFourierTorus_add {m n : ℕ} (u v : TorusEuclidDistrib m n) (k : Fin m → ℤ) :
    distribPartialFourierTorus (u + v) k =
      distribPartialFourierTorus u k + distribPartialFourierTorus v k := by ext f; simp [mul_add]

theorem distribPartialFourierTorus_neg {m n : ℕ} (u : TorusEuclidDistrib m n) (k : Fin m → ℤ) :
    distribPartialFourierTorus (-u) k = -distribPartialFourierTorus u k := by ext f; simp

theorem distribPartialFourierTorus_sub {m n : ℕ} (u v : TorusEuclidDistrib m n) (k : Fin m → ℤ) :
    distribPartialFourierTorus (u - v) k =
      distribPartialFourierTorus u k - distribPartialFourierTorus v k := by ext f; simp [mul_sub]

theorem distribPartialFourierTorus_smul {m n : ℕ} (c : ℂ) (u : TorusEuclidDistrib m n)
    (k : Fin m → ℤ) :
    distribPartialFourierTorus (c • u) k = c • distribPartialFourierTorus u k := by
  ext f; simp [mul_left_comm]

/-- Distributional mixed partial Fourier transform
$\mathcal{F}_{\mathbb{T}^m}(\mathcal{F}_{\mathbb{R}^n}(u))(k, \cdot) \in \mathcal{S}'(\mathbb{R}^n)$
acting on $f \in \mathcal{S}(\mathbb{R}^n)$ by
$(2\pi)^{-m} \langle u(t, \xi), e^{-i k \cdot t} \mathcal{F}_{\mathbb{R}^n}(f)(\xi) \rangle$. -/
def distribMixedPartialFourier {m n : ℕ} (u : TorusEuclidDistrib m n) (k : Fin m → ℤ) :
    𝓢'(Euclid n, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(Euclid n, ℂ) ℂ
    ((((2 * Real.pi : ℂ) ^ m)⁻¹) •
      (u.comp ((charTensorSchwartzCLM (-k)).comp (partialFourierEuclidCLM n))))

theorem distribMixedPartialFourier_def {m n : ℕ} (u : TorusEuclidDistrib m n) (k : Fin m → ℤ)
    (f : 𝓢(Euclid n, ℂ)) : distribMixedPartialFourier u k f =
      ((2 * Real.pi : ℂ) ^ m)⁻¹ * u (charTensorSchwartz (-k) (partialFourierEuclidCLM n f)) := by
  rfl

@[simp, grind =] theorem distribMixedPartialFourier_apply {m n : ℕ} (u : TorusEuclidDistrib m n)
    (k : Fin m → ℤ) (f : 𝓢(Euclid n, ℂ)) : distribMixedPartialFourier u k f =
      ((2 * Real.pi : ℂ) ^ m)⁻¹ * u (charTensorSchwartz (-k) (partialFourierEuclidCLM n f)) := by
  rfl

theorem distribMixedPartialFourier_eq {m n : ℕ} (u : TorusEuclidDistrib m n) (k : Fin m → ℤ) :
    distribMixedPartialFourier u k = distribPartialFourierTorus (distribPartialFourierRn u) k := by
  ext f; simp only [distribMixedPartialFourier_apply, distribPartialFourierTorus_apply,
    distribPartialFourierRn_apply, partialFourierRnCLM_charTensorSchwartz]

@[simp] theorem distribMixedPartialFourier_zero {m n : ℕ} (k : Fin m → ℤ) :
    distribMixedPartialFourier (0 : TorusEuclidDistrib m n) k = 0 := by ext f; simp

theorem distribMixedPartialFourier_add {m n : ℕ} (u v : TorusEuclidDistrib m n) (k : Fin m → ℤ) :
    distribMixedPartialFourier (u + v) k =
      distribMixedPartialFourier u k + distribMixedPartialFourier v k := by ext f; simp [mul_add]

theorem distribMixedPartialFourier_neg {m n : ℕ} (u : TorusEuclidDistrib m n) (k : Fin m → ℤ) :
    distribMixedPartialFourier (-u) k = -distribMixedPartialFourier u k := by ext f; simp

theorem distribMixedPartialFourier_sub {m n : ℕ} (u v : TorusEuclidDistrib m n) (k : Fin m → ℤ) :
    distribMixedPartialFourier (u - v) k =
      distribMixedPartialFourier u k - distribMixedPartialFourier v k := by ext f; simp [mul_sub]

theorem distribMixedPartialFourier_smul {m n : ℕ} (c : ℂ) (u : TorusEuclidDistrib m n)
    (k : Fin m → ℤ) :
    distribMixedPartialFourier (c • u) k = c • distribMixedPartialFourier u k := by
  ext f; simp [mul_left_comm]

/-! ### Section 3: Canonical Embeddings and Consistency with Classical Partial Fourier Transforms -/

private lemma integrable_inv_one_add_norm_sq_succ (n : ℕ) :
    Integrable (fun x : Euclid n ↦ (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1))) volume := by
  have hdeg : ((Module.finrank ℝ (Euclid n) : ℝ)) < (2 * (n + 1) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith
  exact (integrable_rpow_neg_one_add_norm_sq hdeg).congr (ae_of_all _ fun _ ↦ by
    rw [show -(2 * ((n : ℝ) + 1)) / 2 = -((n : ℝ) + 1) by ring])

private lemma integrable_schwartz_mul {m n : ℕ} (φ f : TorusEuclidSchwartz m n) :
    Integrable (fun p : Torus m × Euclid n ↦ φ p * f p) volume :=
  Integrable.mono'
    ((integrable_torusEuclidSchwartz f).norm.const_mul (schwartzTorusSeminorm m n 0 0 0 φ))
    (φ.continuous.mul f.continuous).aestronglyMeasurable (ae_of_all _ fun ⟨t, x⟩ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_apply_le_schwartzTorusSeminorm φ t x) (norm_nonneg _))

private lemma norm_integral_schwartz_mul_le {m n : ℕ} :
    ∃ (K : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ (φ f : TorusEuclidSchwartz m n),
      ‖∫ p : Torus m × Euclid n, φ p * f p‖ ≤
        M * gradedSeminorm m n 0 φ * gradedSeminorm m n K f := by
  let k : ℕ := n + 1; let w : Euclid n → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1))
  have hw_int : Integrable w volume := integrable_inv_one_add_norm_sq_succ n
  have hprod_w : Integrable (fun p : Torus m × Euclid n ↦ (1 : ℝ) * w p.2) volume := by
    rw [Measure.volume_eq_prod (Torus m) (Euclid n)]
    exact (integrable_const (1 : ℝ)).mul_prod hw_int
  let I₀ : ℝ := ∫ p : Torus m × Euclid n, (1 : ℝ) * w p.2
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  let Ck : ℝ := (2 : ℝ) ^ (k + 1) * (1 + (n : ℝ) ^ (2 * k)) *
    ((Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * k + 1))).card : ℝ)
  refine ⟨4 * k * n, I₀ * Ck, by positivity, fun φ f ↦ ?_⟩
  have hφ_le : ∀ t x, ‖φ (t, x)‖ ≤ gradedSeminorm m n 0 φ := fun t x ↦
    (norm_apply_le_schwartzTorusSeminorm φ t x).trans
      (schwartzTorusSeminorm_le_gradedSeminorm (by simp) φ)
  refine (norm_integral_le_integral_norm _).trans <|
    (integral_mono (integrable_schwartz_mul φ f).norm
      (hprod_w.const_mul (Ck * gradedSeminorm m n 0 φ * gradedSeminorm m n (4 * k * n) f))
      fun ⟨t, x⟩ ↦ ?_).trans_eq (by rw [integral_const_mul]; dsimp only [I₀]; ring)
  have hpos : 0 < (1 + ‖x‖ ^ 2) ^ (k : ℝ) := by positivity
  have hf_bd : ‖f (t, x)‖ ≤ Ck * gradedSeminorm m n (4 * k * n) f * w x := by
    have h1 := norm_le_one_add_norm_sq_pow_mul_gradedSeminorm k f t x
    have hw_eq : ((1 + ‖x‖ ^ 2) ^ (k : ℝ))⁻¹ = w x := by
      rw [← Real.rpow_neg (by positivity)]; dsimp only [w, k]; push_cast; rfl
    rw [← hw_eq, inv_eq_one_div, mul_one_div, le_div_iff₀ hpos, mul_comm]
    exact h1
  rw [norm_mul, one_mul]
  exact (mul_le_mul (hφ_le t x) hf_bd (norm_nonneg _) (apply_nonneg _ _)).trans_eq (by ring)

private def schwartzToDistribAux {m n : ℕ} (φ : TorusEuclidSchwartz m n) :
    TorusEuclidDistrib m n :=
  let L : TorusEuclidSchwartz m n →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∫ p : Torus m × Euclid n, φ p * f p
      map_add' := fun f₁ f₂ ↦ by
        simp_rw [TorusEuclidSchwartz.add_apply, mul_add]
        exact integral_add (integrable_schwartz_mul φ f₁) (integrable_schwartz_mul φ f₂)
      map_smul' := fun c f ↦ by
        simp_rw [TorusEuclidSchwartz.smul_apply, smul_eq_mul, mul_left_comm (φ _),
          integral_const_mul]; rfl }
  ⟨L, (continuous_linearMap_torusEuclidSchwartz_iff L).mpr <| by
    obtain ⟨K, M, hM0, hbd⟩ := norm_integral_schwartz_mul_le (m := m) (n := n)
    exact ⟨K, M * gradedSeminorm m n 0 φ, mul_nonneg hM0 (apply_nonneg _ _), hbd φ⟩⟩

/-- Canonical continuous linear embedding $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n) \to
\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ sending $\varphi$ to
$f \mapsto \int_{\mathbb{T}^m \times \mathbb{R}^n} \varphi(t, x) f(t, x)\,dt\,dx$. -/
def schwartzToDistrib {m n : ℕ} : TorusEuclidSchwartz m n →L[ℂ] TorusEuclidDistrib m n :=
  let B : TorusEuclidSchwartz m n →ₗ[ℂ] TorusEuclidDistrib m n :=
    { toFun := schwartzToDistribAux
      map_add' := fun φ₁ φ₂ ↦ by
        ext f; change ∫ p, (φ₁ p + φ₂ p) * f p = (∫ p, φ₁ p * f p) + ∫ p, φ₂ p * f p
        simp_rw [add_mul]; exact integral_add (integrable_schwartz_mul φ₁ f)
          (integrable_schwartz_mul φ₂ f)
      map_smul' := fun c φ ↦ by
        ext f; change ∫ p, (c * φ p) * f p = c * ∫ p, φ p * f p
        simp_rw [mul_assoc, integral_const_mul] }
  ⟨B, ContinuousLinearMap.continuous_of_continuous_uncurry B <| by
    rw [continuous_iff_continuousAt]; rintro ⟨φ₀, f₀⟩
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨K, M, _, hbd⟩ := norm_integral_schwartz_mul_le (m := m) (n := n)
    let p₀ := gradedSeminorm m n 0; let pK := gradedSeminorm m n K
    have hp₀_cont : Continuous fun q : TorusEuclidSchwartz m n × TorusEuclidSchwartz m n ↦
        p₀ (q.1 - φ₀) := (TorusEuclidSchwartz.withSeminorms_graded.continuous_seminorm 0).comp
      (continuous_fst.sub continuous_const)
    have hpK_cont : Continuous fun q : TorusEuclidSchwartz m n × TorusEuclidSchwartz m n ↦
        pK (q.2 - f₀) := (TorusEuclidSchwartz.withSeminorms_graded.continuous_seminorm K).comp
      (continuous_snd.sub continuous_const)
    let maj : TorusEuclidSchwartz m n × TorusEuclidSchwartz m n → ℝ := fun q ↦
      M * p₀ (q.1 - φ₀) * pK (q.2 - f₀) + M * p₀ (q.1 - φ₀) * pK f₀ + M * p₀ φ₀ * pK (q.2 - f₀)
    have hmaj_cont : Continuous maj := by
      change Continuous fun q : TorusEuclidSchwartz m n × TorusEuclidSchwartz m n ↦
        (M * p₀ (q.1 - φ₀) * pK (q.2 - f₀) + M * p₀ (q.1 - φ₀) * pK f₀) + M * p₀ φ₀ * pK (q.2 - f₀)
      exact (((continuous_const.mul hp₀_cont).mul hpK_cont).add
        ((continuous_const.mul hp₀_cont).mul continuous_const)).add (continuous_const.mul hpK_cont)
    have hmaj_zero : maj (φ₀, f₀) = 0 := by simp [maj]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ⟨φ, f⟩ ↦ ?_)
      (hmaj_zero ▸ hmaj_cont.tendsto (φ₀, f₀))
    have hdecomp : B φ f - B φ₀ f₀ =
        B (φ - φ₀) (f - f₀) + (B (φ - φ₀) f₀ + B φ₀ (f - f₀)) := by
      simp only [map_sub, sub_apply]; ring
    rw [hdecomp]
    have h1 := norm_add_le (B (φ - φ₀) (f - f₀)) (B (φ - φ₀) f₀ + B φ₀ (f - f₀))
    have h2 := norm_add_le (B (φ - φ₀) f₀) (B φ₀ (f - f₀))
    have hb1 : ‖B (φ - φ₀) (f - f₀)‖ ≤ M * p₀ (φ - φ₀) * pK (f - f₀) := hbd (φ - φ₀) (f - f₀)
    have hb2 : ‖B (φ - φ₀) f₀‖ ≤ M * p₀ (φ - φ₀) * pK f₀ := hbd (φ - φ₀) f₀
    have hb3 : ‖B φ₀ (f - f₀)‖ ≤ M * p₀ φ₀ * pK (f - f₀) := hbd φ₀ (f - f₀)
    dsimp only [maj]; linarith⟩

@[simp, grind =] theorem schwartzToDistrib_apply {m n : ℕ} (φ f : TorusEuclidSchwartz m n) :
    schwartzToDistrib φ f = ∫ p : Torus m × Euclid n, φ p * f p := by rfl

private lemma iteratedFDerivAlong_conj_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ds : List E) {F : E → ℂ} (hF : ContDiff ℝ ∞ F) :
    TauCeti.iteratedFDerivAlong ℝ ds (fun p ↦ conj (F p)) =
      fun p ↦ conj (TauCeti.iteratedFDerivAlong ℝ ds F p) := by
  induction ds with
  | nil => simp
  | cons v vs ih =>
    have hvs : ContDiff ℝ ∞ (TauCeti.iteratedFDerivAlong ℝ vs F) :=
      hF.iteratedFDerivAlong vs (by simp)
    ext p; rw [TauCeti.iteratedFDerivAlong_cons_apply, ih, TauCeti.iteratedFDerivAlong_cons_apply]
    have hd : HasFDerivAt (fun q ↦ conj (TauCeti.iteratedFDerivAlong ℝ vs F q))
        (Complex.conjCLE.toContinuousLinearMap.comp
          (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs F) p)) p :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p
        ((hvs.differentiable (by simp)) p).hasFDerivAt
    rw [hd.fderiv]; rfl

private def conjTorusEuclidSchwartz {m n : ℕ} (φ : TorusEuclidSchwartz m n) :
    TorusEuclidSchwartz m n where
  toFun p := conj (φ p)
  smooth' := Complex.conjCLE.contDiff.comp φ.smooth
  decay' α β γ := by
    obtain ⟨C, hC⟩ := φ.decay' α β γ; refine ⟨C, fun t x ↦ ?_⟩
    obtain ⟨τ, rfl⟩ := surjective_torusMk t
    have hsm : IsSmoothTorusEuclid (fun q ↦ conj (φ q)) := Complex.conjCLE.contDiff.comp φ.smooth
    have h1 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid hsm α β) (τ, x)
    have h2 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid φ.smooth α β) (τ, x)
    rw [liftTorusEuclid_apply] at h1 h2
    have h3 := congr_fun (iteratedFDerivAlong_conj_comp (coverDirList α β) φ.smooth) (τ, x)
    have heq : partialDerivTorusEuclid α β (fun q ↦ conj (φ q)) (torusMk τ, x) =
        conj (partialDerivTorusEuclid α β φ (torusMk τ, x)) := by
      rw [h1]; change TauCeti.iteratedFDerivAlong ℝ (coverDirList α β)
        (fun q ↦ conj (liftTorusEuclid φ q)) (τ, x) = _; rw [h3, ← h2]
    rw [heq, RCLike.norm_conj]; exact hC (torusMk τ) x

/-- Injectivity of the canonical embedding $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n) \to
\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$. -/
theorem schwartzToDistrib_injective {m n : ℕ} :
    Function.Injective (schwartzToDistrib (m := m) (n := n)) := by
  intro φ₁ φ₂ h; rw [← sub_eq_zero]; let φ := φ₁ - φ₂
  have h0 : schwartzToDistrib φ = 0 := by dsimp only [φ]; rw [map_sub, h, sub_self]
  have hpair : schwartzToDistrib φ (conjTorusEuclidSchwartz φ) = 0 := by rw [h0]; rfl
  rw [schwartzToDistrib_apply] at hpair
  have hint_c := integrable_schwartz_mul φ (conjTorusEuclidSchwartz φ)
  have hre_pt : ∀ p : Torus m × Euclid n,
      Complex.reCLM (φ p * conjTorusEuclidSchwartz φ p) = ‖φ p‖ ^ 2 := fun p ↦ by
    change (φ p * conj (φ p)).re = ‖φ p‖ ^ 2
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hre_int : Integrable (fun p : Torus m × Euclid n ↦ ‖φ p‖ ^ 2) volume :=
    (Complex.reCLM.integrable_comp hint_c).congr (ae_of_all _ hre_pt)
  have hint0 : ∫ p : Torus m × Euclid n, ‖φ p‖ ^ 2 = 0 := by
    have hre0 : Complex.reCLM (∫ p : Torus m × Euclid n, φ p * conjTorusEuclidSchwartz φ p) = 0 :=
      by rw [hpair, map_zero]
    rw [← Complex.reCLM.integral_comp_comm hint_c] at hre0
    exact (integral_congr_ae (ae_of_all _ fun p ↦ (hre_pt p).symm)).trans hre0
  have hae : (fun p : Torus m × Euclid n ↦ ‖φ p‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun p ↦ sq_nonneg ‖φ p‖) hre_int).mp hint0
  have heq : (fun p : Torus m × Euclid n ↦ ‖φ p‖ ^ 2) = 0 :=
    Measure.eq_of_ae_eq hae (φ.continuous.norm.pow 2) continuous_const
  ext p; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congr_fun heq p))

/-- Predicate asserting that a distribution $u \in \mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$
is induced by a test function in $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$. -/
@[expose] def IsRegularSchwartzDistrib {m n : ℕ} (u : TorusEuclidDistrib m n) : Prop :=
  ∃ f : TorusEuclidSchwartz m n, schwartzToDistrib f = u

theorem isRegularSchwartzDistrib_def {m n : ℕ} (u : TorusEuclidDistrib m n) :
    IsRegularSchwartzDistrib u ↔ ∃ f : TorusEuclidSchwartz m n, schwartzToDistrib f = u := Iff.rfl

@[simp, grind =] theorem isRegularSchwartzDistrib_iff {m n : ℕ} {u : TorusEuclidDistrib m n} :
    IsRegularSchwartzDistrib u ↔ ∃ f : TorusEuclidSchwartz m n, schwartzToDistrib f = u := Iff.rfl

theorem isRegularSchwartzDistrib_schwartzToDistrib {m n : ℕ}
    (f : TorusEuclidSchwartz m n) : IsRegularSchwartzDistrib (schwartzToDistrib f) := ⟨f, rfl⟩

/-- Canonical embedding of polynomially bounded continuous functions into
`TorusEuclidDistrib m n`. -/
@[expose] def tempGrowthToDistrib {m n : ℕ} :
    TempGrowthContinuous m n → TorusEuclidDistrib m n := distribOfTempGrowthContinuous

theorem tempGrowthToDistrib_def {m n : ℕ} (f : TempGrowthContinuous m n) :
    tempGrowthToDistrib f = distribOfTempGrowthContinuous f := rfl

@[simp, grind =] theorem tempGrowthToDistrib_apply {m n : ℕ} (f : TempGrowthContinuous m n)
    (φ : TorusEuclidSchwartz m n) :
    tempGrowthToDistrib f φ = ∫ p : Torus m × Euclid n, f.toFun p * φ p := rfl

/-- Consistency of `distribPartialFourierRn` with `partialFourierRnCLM` on embedded Schwartz
functions. -/
theorem distribPartialFourierRn_schwartzToDistrib {m n : ℕ} (φ : TorusEuclidSchwartz m n) :
    distribPartialFourierRn (schwartzToDistrib φ) =
      schwartzToDistrib (partialFourierRnCLM m n φ) := by
  ext f; simp only [distribPartialFourierRn_apply, schwartzToDistrib_apply]
  have hint_lhs : Integrable
      (fun p : Torus m × Euclid n ↦ φ p * partialFourierRnCLM m n f p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_schwartz_mul φ (partialFourierRnCLM m n f)
  have hint_rhs : Integrable
      (fun p : Torus m × Euclid n ↦ partialFourierRnCLM m n φ p * f p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_schwartz_mul (partialFourierRnCLM m n φ) f
  rw [Measure.volume_eq_prod, integral_prod _ hint_lhs, integral_prod _ hint_rhs]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
  simp_rw [partialFourierRnCLM_apply, partialFourierRn_def]
  have hφt : Integrable (fun ξ : Euclid n ↦ φ (t, ξ)) volume := (sliceSchwartz φ t).integrable
  have hft : Integrable (fun x : Euclid n ↦ f (t, x)) volume := (sliceSchwartz f t).integrable
  have hprod_int : Integrable
      (fun q : Euclid n × Euclid n ↦ φ (t, q.1) * (f (t, q.2) * euclidChar (-q.1) q.2))
      (volume.prod volume) := by
    refine Integrable.mono' (hφt.norm.mul_prod hft.norm) ?_ (ae_of_all _ fun ⟨ξ, x⟩ ↦ ?_)
    · exact ((hφt.aestronglyMeasurable.comp_fst).mul
        ((hft.aestronglyMeasurable.comp_snd).mul
          (continuous_euclidChar_pair.comp
            (continuous_fst.neg.prodMk continuous_snd)).aestronglyMeasurable))
    · dsimp only; rw [norm_mul, norm_mul, norm_euclidChar, mul_one]
  have hlhs : (∫ ξ : Euclid n, φ (t, ξ) * ∫ x : Euclid n, f (t, x) * euclidChar (-ξ) x) =
      ∫ q : Euclid n × Euclid n, φ (t, q.1) * (f (t, q.2) * euclidChar (-q.1) q.2) ∂
        (volume.prod volume) := by
    rw [integral_prod _ hprod_int]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only; rw [← integral_const_mul]
  rw [hlhs, integral_prod_symm _ hprod_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
  have hsym : euclidChar (-ξ) x = euclidChar (-x) ξ := by
    rw [euclidChar_def, euclidChar_def, inner_neg_right, inner_neg_right, real_inner_comm]
  rw [hsym]; ring

/-- Consistency of `distribInvPartialFourierRn` with `invPartialFourierRnCLM` on embedded Schwartz
functions. -/
theorem distribInvPartialFourierRn_schwartzToDistrib {m n : ℕ} (φ : TorusEuclidSchwartz m n) :
    distribInvPartialFourierRn (schwartzToDistrib φ) =
      schwartzToDistrib (invPartialFourierRnCLM m n φ) := by
  have h := congr_arg distribInvPartialFourierRn
    (distribPartialFourierRn_schwartzToDistrib (invPartialFourierRnCLM m n φ))
  rw [distribInvPartialFourierRn_distribPartialFourierRn] at h
  have hφ : partialFourierRnCLM m n (invPartialFourierRnCLM m n φ) = φ := by
    simpa only [partialFourierRnCLE_apply, partialFourierRnCLE_symm_apply] using
      (partialFourierRnCLE m n).apply_symm_apply φ
  rw [hφ] at h; exact h.symm

/-- Consistency of `distribPartialFourierTorus` with `partialFourierTorus` on embedded Schwartz
functions. -/
theorem distribPartialFourierTorus_schwartzToDistrib {m n : ℕ} (φ : TorusEuclidSchwartz m n)
    (k : Fin m → ℤ) (ψ : 𝓢(Euclid n, ℂ)) :
    (distribPartialFourierTorus (schwartzToDistrib φ) k) ψ =
      ∫ x : Euclid n, partialFourierTorus φ k x * ψ x := by
  rw [distribPartialFourierTorus_apply, schwartzToDistrib_apply]
  have hint : Integrable
      (fun p : Torus m × Euclid n ↦ φ p * charTensorSchwartz (-k) ψ p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_schwartz_mul φ (charTensorSchwartz (-k) ψ)
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [partialFourierTorus_def, mul_assoc, ← integral_mul_const]
  congr 2; ext t; rw [charTensorSchwartz_apply, mul_assoc]

/-- Consistency of `distribMixedPartialFourier` with `mixedPartialFourier` on embedded Schwartz
functions. -/
theorem distribMixedPartialFourier_schwartzToDistrib {m n : ℕ} (φ : TorusEuclidSchwartz m n)
    (k : Fin m → ℤ) (ψ : 𝓢(Euclid n, ℂ)) :
    (distribMixedPartialFourier (schwartzToDistrib φ) k) ψ =
      ∫ ξ : Euclid n, mixedPartialFourier φ k ξ * ψ ξ := by
  rw [distribMixedPartialFourier_eq, distribPartialFourierRn_schwartzToDistrib,
    distribPartialFourierTorus_schwartzToDistrib]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
  have heq : partialFourierTorus (partialFourierRnCLM m n φ) k ξ = mixedPartialFourier φ k ξ := by
    rw [mixedPartialFourier_eq_partialFourierTorus_partialFourierRn]; congr 1
    exact funext fun ⟨t, y⟩ ↦ partialFourierRnCLM_apply φ t y
  rw [heq]

/-! ### Section 4: Euclidean Multi-Index Seminorm $\tilde{p}_N$ and Torus Mode Decay -/

/-- Finite set of Euclidean multi-index pairs $(\alpha, \gamma)$ with $|\alpha| + |\gamma| \le N$.
-/
def euclidMultiPairsLE (n N : ℕ) : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
  let box : Finset (Fin n → ℕ) := Fintype.piFinset fun _ ↦ Finset.range (N + 1)
  (box ×ˢ box).filter fun q ↦ multiIndexLen q.1 + multiIndexLen q.2 ≤ N

@[simp, grind =] theorem mem_euclidMultiPairsLE {n N : ℕ} {q : (Fin n → ℕ) × (Fin n → ℕ)} :
    q ∈ euclidMultiPairsLE n N ↔ multiIndexLen q.1 + multiIndexLen q.2 ≤ N := by
  unfold euclidMultiPairsLE
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, h⟩⟩
  · have := Finset.single_le_sum (f := q.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    simp only [multiIndexLen_def] at h; omega
  · have := Finset.single_le_sum (f := q.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    simp only [multiIndexLen_def] at h; omega

theorem euclidMultiPairsLE_mono {n : ℕ} {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    euclidMultiPairsLE n N₁ ⊆ euclidMultiPairsLE n N₂ := by
  intro q hq; rw [mem_euclidMultiPairsLE] at hq ⊢; omega

private lemma euclidMonomial_deriv_le_seminorm {n : ℕ} (α γ : Fin n → ℕ) (f : 𝓢(Euclid n, ℂ))
    (x : Euclid n) : |euclidMonomial γ x| * ‖euclidPartialDeriv α f x‖ ≤
      SchwartzMap.seminorm ℝ (multiIndexLen γ) (multiIndexLen α) f := by
  let f₀ : TorusEuclidSchwartz 0 n := charTensorSchwartz 0 f
  have hslice : euclidPartialDeriv α f x = partialDerivTorusEuclid 0 α f₀ (0, x) := by
    have hfun : (f : Euclid n → ℂ) = fun y ↦ f₀ (0, y) := funext fun y ↦ by
      dsimp only [f₀]; rw [charTensorSchwartz_apply, torusChar_zero_left, one_mul]
    rw [hfun, euclidPartialDeriv_slice]
  rw [hslice]; exact (le_schwartzTorusSeminorm 0 α γ f₀ 0 x).trans <|
    (schwartzTorusSeminorm_charTensorSchwartz_le 0 f 0 α γ).trans_eq (by simp)

private lemma bddAbove_euclidMonomial_deriv {n : ℕ} (α γ : Fin n → ℕ) (f : 𝓢(Euclid n, ℂ)) :
    BddAbove (Set.range fun x : Euclid n ↦ |euclidMonomial γ x| * ‖euclidPartialDeriv α f x‖) :=
  ⟨SchwartzMap.seminorm ℝ (multiIndexLen γ) (multiIndexLen α) f, by
    rintro _ ⟨x, rfl⟩; exact euclidMonomial_deriv_le_seminorm α γ f x⟩

/-- Multi-index Schwartz seminorm
$\tilde{p}_N(f) = \sum_{|\alpha| + |\gamma| \le N} \|x^\gamma \partial^\alpha f\|_\infty$
on `𝓢(Euclid n, ℂ)`. -/
def euclidMultiSeminorm {n : ℕ} (N : ℕ) (f : 𝓢(Euclid n, ℂ)) : ℝ :=
  ∑ q ∈ euclidMultiPairsLE n N,
    ⨆ x : Euclid n, |euclidMonomial q.2 x| * ‖euclidPartialDeriv q.1 f x‖

theorem euclidMultiSeminorm_def {n : ℕ} (N : ℕ) (f : 𝓢(Euclid n, ℂ)) :
    euclidMultiSeminorm N f = ∑ q ∈ euclidMultiPairsLE n N,
      ⨆ x : Euclid n, |euclidMonomial q.2 x| * ‖euclidPartialDeriv q.1 f x‖ := by rfl

private lemma iSup_euclidMonomial_deriv_nonneg {n : ℕ} (α γ : Fin n → ℕ) (f : 𝓢(Euclid n, ℂ)) :
    0 ≤ ⨆ x : Euclid n, |euclidMonomial γ x| * ‖euclidPartialDeriv α f x‖ :=
  le_trans (by positivity) (le_ciSup (bddAbove_euclidMonomial_deriv α γ f) (0 : Euclid n))

theorem euclidMultiSeminorm_nonneg {n : ℕ} (N : ℕ) (f : 𝓢(Euclid n, ℂ)) :
    0 ≤ euclidMultiSeminorm N f := by
  rw [euclidMultiSeminorm_def]
  exact Finset.sum_nonneg fun q _ ↦ iSup_euclidMonomial_deriv_nonneg q.1 q.2 f

theorem euclidMultiSeminorm_mono {n : ℕ} {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (f : 𝓢(Euclid n, ℂ)) :
    euclidMultiSeminorm N₁ f ≤ euclidMultiSeminorm N₂ f := by
  rw [euclidMultiSeminorm_def, euclidMultiSeminorm_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (euclidMultiPairsLE_mono h) fun q _ _ ↦
    iSup_euclidMonomial_deriv_nonneg q.1 q.2 f

theorem le_euclidMultiSeminorm {n : ℕ} {α γ : Fin n → ℕ} {N : ℕ}
    (hN : multiIndexLen α + multiIndexLen γ ≤ N) (f : 𝓢(Euclid n, ℂ)) (x : Euclid n) :
    |euclidMonomial γ x| * ‖euclidPartialDeriv α f x‖ ≤ euclidMultiSeminorm N f := by
  rw [euclidMultiSeminorm_def]
  have h1 : |euclidMonomial γ x| * ‖euclidPartialDeriv α f x‖ ≤
      ⨆ y : Euclid n, |euclidMonomial (α, γ).2 y| * ‖euclidPartialDeriv (α, γ).1 f y‖ :=
    le_ciSup (bddAbove_euclidMonomial_deriv α γ f) x
  exact h1.trans (Finset.single_le_sum (a := (α, γ))
    (f := fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦
      ⨆ y : Euclid n, |euclidMonomial q.2 y| * ‖euclidPartialDeriv q.1 f y‖)
    (fun q _ ↦ iSup_euclidMonomial_deriv_nonneg q.1 q.2 f) (mem_euclidMultiPairsLE.mpr hN))

/-- Upper bound on `euclidMultiSeminorm N f` by a finite sum of `SchwartzMap.seminorm`s. -/
theorem euclidMultiSeminorm_le_sum_seminorm {n : ℕ} (N : ℕ) (f : 𝓢(Euclid n, ℂ)) :
    euclidMultiSeminorm N f ≤
      ∑ q ∈ euclidMultiPairsLE n N,
        SchwartzMap.seminorm ℝ (multiIndexLen q.2) (multiIndexLen q.1) f := by
  rw [euclidMultiSeminorm_def]
  exact Finset.sum_le_sum fun q _ ↦ ciSup_le fun x ↦ euclidMonomial_deriv_le_seminorm q.1 q.2 f x

private lemma euclidDirTuple_perm {n d : ℕ} (r : Fin d → Fin n) :
    (List.ofFn fun u ↦ euclidCoverBasis (m := 0) (r u)).Perm
      (coverDirList 0 fun j ↦ (Finset.univ.filter fun u ↦ r u = j).card) := by
  let β : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun u ↦ r u = j).card
  let word : List (Fin n) := (List.finRange n).flatMap fun j ↦ List.replicate (β j) j
  have hperm : (List.ofFn r).Perm word := List.perm_iff_count.mpr fun j ↦ by
    have hcnt : ∀ l : List (Fin n), (l.flatMap fun i ↦ List.replicate (β i) i).count j =
        (l.map fun i ↦ if i = j then β i else 0).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons i ls ih =>
        rw [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]
        by_cases h : i = j <;> simp [h, List.count_replicate]
    have hsum : ((List.finRange n).map fun i ↦ if i = j then β i else 0).sum =
        ∑ i : Fin n, if i = j then β i else 0 := by
      rw [← Fin.sum_ofFn]; congr 1; exact List.ext_get (by simp) fun i _ _ ↦ by simp
    rw [List.count_ofFn]; dsimp only [word]
    rw [hcnt, hsum, Finset.sum_ite_eq' Finset.univ j β,
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ j)).elim]
  have hmap := hperm.map (euclidCoverBasis (m := 0))
  have hlhs : (List.ofFn r).map (euclidCoverBasis (m := 0)) =
      List.ofFn fun u ↦ euclidCoverBasis (m := 0) (r u) := by simp [Function.comp_def]
  have hrhs : word.map (euclidCoverBasis (m := 0)) = coverDirList 0 β := by
    simp [word, coverDirList_def, coverDirListT_def, coverDirListX_def, List.map_flatMap]
  rwa [hlhs, hrhs] at hmap

private lemma norm_iteratedFDeriv_le_sum_partialDeriv {n : ℕ} (s : ℕ) (f : 𝓢(Euclid n, ℂ))
    (x : Euclid n) :
    ‖iteratedFDeriv ℝ s (f : Euclid n → ℂ) x‖ ≤
      ∑ w : Fin s → Fin n,
        ‖euclidPartialDeriv (fun j ↦ (Finset.univ.filter fun u ↦ w u = j).card) f x‖ := by
  let f₀ : Torus 0 × Euclid n → ℂ := fun p ↦ f p.2
  have hf₀ : IsSmoothTorusEuclid f₀ := (f.smooth ⊤).comp contDiff_snd
  refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv ((f.smooth ⊤).of_le (by simp))
    x).trans (Finset.sum_le_sum fun w _ ↦ le_of_eq ?_)
  let α : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun u ↦ w u = j).card
  rw [TauCeti.coordinateDeriv_ofFn_eq_iteratedFDeriv w ((f.smooth ⊤).of_le (by simp)) x,
    show (f : Euclid n → ℂ) = fun y ↦ f₀ (0, y) from rfl, euclidPartialDeriv_slice α f₀ 0 x,
    Subsingleton.elim (0 : Torus 0) (torusMk 0)]
  have h3 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid hf₀ 0 α) (0, x)
  rw [liftTorusEuclid_apply] at h3
  have h2 := congr_fun ((euclidDirTuple_perm w).iteratedFDerivAlong_eq
    (ContDiff.of_le hf₀ le_rfl) (by simp)) (0, x)
  have h1 := (TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
    (ContDiff.of_le hf₀ (by simp)) (fun u ↦ euclidCoverBasis (m := 0) (w u)) (0, x)).symm
  let inrCLM : Euclid n →L[ℝ] (Fin 0 → ℝ) × Euclid n := ContinuousLinearMap.inr ℝ _ _
  have hinr : iteratedFDeriv ℝ s (liftTorusEuclid f₀) (0, x)
      (fun u ↦ euclidCoverBasis (m := 0) (w u)) =
      iteratedFDeriv ℝ s (f : Euclid n → ℂ) x (fun u ↦ EuclideanSpace.single (w u) 1) := by
    have hcomp : (f : Euclid n → ℂ) = liftTorusEuclid f₀ ∘ inrCLM := rfl
    conv_rhs => rw [hcomp, inrCLM.iteratedFDeriv_comp_right hf₀ x (by simp)]
    simp [inrCLM, euclidCoverBasis_def]
  rw [← hinr, h1, h2, ← h3]

/-- Converse equivalence bound: every `SchwartzMap.seminorm ℝ r s` is bounded by a constant
multiple of `euclidMultiSeminorm (2 * r * n + s)`. -/
theorem seminorm_le_const_mul_euclidMultiSeminorm (n r s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(Euclid n, ℂ),
      SchwartzMap.seminorm ℝ r s f ≤ C * euclidMultiSeminorm (2 * r * n + s) f := by
  let boxG := Fintype.piFinset fun _ : Fin n ↦ Finset.range (2 * r + 1)
  let C : ℝ := (1 + (n : ℝ) ^ r) * (boxG.card : ℝ) * (n : ℝ) ^ s + 1
  refine ⟨C, by positivity, fun f ↦ SchwartzMap.seminorm_le_bound ℝ r s f
    (mul_nonneg (by positivity) (euclidMultiSeminorm_nonneg _ f)) fun x ↦ ?_⟩
  have hpow := norm_pow_le_one_add_sum_monomial r x
  have hder := norm_iteratedFDeriv_le_sum_partialDeriv s f x
  have hpair_bd : ∀ γ ∈ boxG, ∀ w : Fin s → Fin n,
      |euclidMonomial γ x| *
        ‖euclidPartialDeriv (fun j ↦ (Finset.univ.filter fun u ↦ w u = j).card) f x‖ ≤
        euclidMultiSeminorm (2 * r * n + s) f := fun γ hγ w ↦ by
    have hlen_α : multiIndexLen (fun j ↦ (Finset.univ.filter fun u ↦ w u = j).card) = s := by
      have hl := (euclidDirTuple_perm w).length_eq
      rw [List.length_ofFn, coverDirList_length, multiIndexLen_zero, zero_add] at hl; exact hl.symm
    rw [Fintype.mem_piFinset] at hγ
    have hlen_γ : multiIndexLen γ ≤ 2 * r * n :=
      (Finset.sum_le_sum fun j _ ↦ Nat.le_of_lt_succ (Finset.mem_range.mp (hγ j))).trans_eq
        (by simp [mul_comm])
    have htot : multiIndexLen (fun j ↦ (Finset.univ.filter fun u ↦ w u = j).card) +
        multiIndexLen γ ≤ 2 * r * n + s := by
      rw [hlen_α, Nat.add_comm]; exact Nat.add_le_add_right hlen_γ s
    exact le_euclidMultiSeminorm htot f x
  calc ‖x‖ ^ r * ‖iteratedFDeriv ℝ s (f : Euclid n → ℂ) x‖
      ≤ ((1 + (n : ℝ) ^ r) * ∑ γ ∈ boxG, |euclidMonomial γ x|) *
          ∑ w : Fin s → Fin n,
            ‖euclidPartialDeriv (fun j ↦ (Finset.univ.filter fun u ↦ w u = j).card) f x‖ :=
        mul_le_mul hpow hder (norm_nonneg _) (by positivity)
    _ = (1 + (n : ℝ) ^ r) * ∑ γ ∈ boxG, ∑ w : Fin s → Fin n, |euclidMonomial γ x| *
          ‖euclidPartialDeriv (fun j ↦ (Finset.univ.filter fun u ↦ w u = j).card) f x‖ := by
        rw [mul_assoc, Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ ≤ (1 + (n : ℝ) ^ r) * ∑ _γ ∈ boxG, ∑ _w : Fin s → Fin n,
          euclidMultiSeminorm (2 * r * n + s) f := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun γ hγ ↦ Finset.sum_le_sum fun w _ ↦ hpair_bd γ hγ w) (by positivity)
    _ = ((1 + (n : ℝ) ^ r) * (boxG.card : ℝ) * (n : ℝ) ^ s) *
          euclidMultiSeminorm (2 * r * n + s) f := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ C * euclidMultiSeminorm (2 * r * n + s) f :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (euclidMultiSeminorm_nonneg _ f)

private lemma prod_norm_pow_le_rpow_half {m : ℕ} (k : Fin m → ℤ) (α : Fin m → ℕ) :
    ∏ i : Fin m, ‖(k i : ℂ)‖ ^ (α i) ≤ (1 + intNormSq k) ^ ((multiIndexLen α : ℝ) / 2) := by
  have hcoord : ∀ i : Fin m, ‖(k i : ℂ)‖ ≤ (1 + intNormSq k) ^ ((1 : ℝ) / 2) := fun i ↦ by
    rw [Complex.norm_intCast]
    have hi : (k i : ℝ) ^ 2 ≤ 1 + intNormSq k := by
      rw [intNormSq_def]
      have := Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i); linarith
    have hsq : ((1 + intNormSq k) ^ ((1 : ℝ) / 2)) ^ 2 = 1 + intNormSq k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (one_add_intNormSq_pos k).le]; norm_num
    have habs : |(k i : ℝ)| ^ 2 ≤ ((1 + intNormSq k) ^ ((1 : ℝ) / 2)) ^ 2 := by rwa [sq_abs, hsq]
    exact nonneg_le_nonneg_of_sq_le_sq (Real.rpow_nonneg (one_add_intNormSq_pos k).le _)
      (by simpa [sq] using habs)
  calc ∏ i : Fin m, ‖(k i : ℂ)‖ ^ (α i)
      ≤ ∏ i : Fin m, ((1 + intNormSq k) ^ ((1 : ℝ) / 2)) ^ (α i) := by
        gcongr with i _; exact hcoord i
    _ = ∏ i : Fin m, (1 + intNormSq k) ^ ((α i : ℝ) / 2) := Finset.prod_congr rfl fun i _ ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (one_add_intNormSq_pos k).le]; ring_nf
    _ = (1 + intNormSq k) ^ ((multiIndexLen α : ℝ) / 2) := by
        rw [← Real.rpow_sum_of_pos (one_add_intNormSq_pos k), multiIndexLen_def]
        congr 1; rw [Nat.cast_sum, Finset.sum_div]

/-- Polynomial growth of torus distributional Fourier modes: for every
$u \in \mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$, there exist $N \in \mathbb{N}$ and $C > 0$
such that $|\langle \mathcal{F}_{\mathbb{T}^m}(u)(k), f \rangle| \le
C \, \tilde{p}_N(f) \, (1 + |k|^2)^{N/2}$ for all $f \in \mathcal{S}(\mathbb{R}^n)$ and
$k \in \mathbb{Z}^m$. -/
theorem distribPartialFourierTorus_decay {m n : ℕ} (u : TorusEuclidDistrib m n) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (f : 𝓢(Euclid n, ℂ)) (k : Fin m → ℤ),
      ‖distribPartialFourierTorus u k f‖ ≤
        C * euclidMultiSeminorm N f * (1 + intNormSq k) ^ ((N : ℝ) / 2) := by
  obtain ⟨N₀, C₀, hC₀, hu_bd⟩ :=
    (continuous_linearMap_torusEuclidSchwartz_iff u.toLinearMap).mp u.cont
  choose Cq hCq_pos hCq using fun q : (Fin m → ℕ) × (Fin n → ℕ) × (Fin n → ℕ) ↦
    seminorm_le_const_mul_euclidMultiSeminorm n (multiIndexLen q.2.2) (multiIndexLen q.2.1)
  let N : ℕ := max (2 * N₀ * n + N₀) 1; let pre : ℝ := ((2 * Real.pi) ^ m)⁻¹
  let Csum : ℝ := ∑ q ∈ multiIndexTriplesLE m n N₀, Cq q
  have hCsum0 : 0 ≤ Csum := Finset.sum_nonneg fun q _ ↦ (hCq_pos q).le
  let C : ℝ := pre * (C₀ + 1) * Csum + 1
  refine ⟨N, C, by positivity, fun f k ↦ ?_⟩
  have hnorm_pre : ‖(((2 * Real.pi : ℂ) ^ m)⁻¹)‖ = pre := by
    rw [norm_inv, norm_pow, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [distribPartialFourierTorus_apply, norm_mul, hnorm_pre]
  have hu_k : ‖u (charTensorSchwartz (-k) f)‖ ≤
      (C₀ + 1) * gradedSeminorm m n N₀ (charTensorSchwartz (-k) f) :=
    (hu_bd _).trans (mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _))
  have hgrad : gradedSeminorm m n N₀ (charTensorSchwartz (-k) f) ≤
      Csum * (euclidMultiSeminorm N f * (1 + intNormSq k) ^ ((N : ℝ) / 2)) := by
    rw [gradedSeminorm_apply, Finset.sum_mul]; refine Finset.sum_le_sum fun q hq ↦ ?_
    rw [mem_multiIndexTriplesLE] at hq
    have hk_le : ∏ i : Fin m, ‖((-k) i : ℂ)‖ ^ (q.1 i) ≤ (1 + intNormSq k) ^ ((N : ℝ) / 2) := by
      refine (prod_norm_pow_le_rpow_half (-k) q.1).trans ?_; rw [intNormSq_neg]
      refine Real.rpow_le_rpow_of_exponent_le (one_le_one_add_intNormSq k) ?_
      have hN₀_le : N₀ ≤ N := le_trans (by omega) (le_max_left _ _)
      have hle : (multiIndexLen q.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : _ ≤ N)
      linarith
    have hN_sub : 2 * multiIndexLen q.2.2 * n + multiIndexLen q.2.1 ≤ N := by
      have hγ : multiIndexLen q.2.2 ≤ N₀ := by omega
      have h1 : 2 * multiIndexLen q.2.2 * n ≤ 2 * N₀ * n := by
        rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right n hγ)
      exact le_trans (by omega) (le_max_left _ _)
    have hf_le : SchwartzMap.seminorm ℝ (multiIndexLen q.2.2) (multiIndexLen q.2.1) f ≤
        Cq q * euclidMultiSeminorm N f :=
      (hCq q f).trans <| mul_le_mul_of_nonneg_left (euclidMultiSeminorm_mono hN_sub f)
        (hCq_pos q).le
    calc schwartzTorusSeminorm m n q.1 q.2.1 q.2.2 (charTensorSchwartz (-k) f)
        ≤ (∏ i : Fin m, ‖((-k) i : ℂ)‖ ^ (q.1 i)) *
            SchwartzMap.seminorm ℝ (multiIndexLen q.2.2) (multiIndexLen q.2.1) f :=
          schwartzTorusSeminorm_charTensorSchwartz_le (-k) f q.1 q.2.1 q.2.2
      _ ≤ (1 + intNormSq k) ^ ((N : ℝ) / 2) * (Cq q * euclidMultiSeminorm N f) :=
          mul_le_mul hk_le hf_le (apply_nonneg _ _)
            (Real.rpow_nonneg (one_add_intNormSq_pos k).le _)
      _ = Cq q * (euclidMultiSeminorm N f * (1 + intNormSq k) ^ ((N : ℝ) / 2)) := by ring
  calc pre * ‖u (charTensorSchwartz (-k) f)‖
      ≤ pre * ((C₀ + 1) * gradedSeminorm m n N₀ (charTensorSchwartz (-k) f)) :=
        mul_le_mul_of_nonneg_left hu_k (by positivity)
    _ ≤ pre * ((C₀ + 1) * (Csum * (euclidMultiSeminorm N f * (1 + intNormSq k) ^ ((N : ℝ) / 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad (by positivity)) (by positivity)
    _ = (pre * (C₀ + 1) * Csum) * euclidMultiSeminorm N f * (1 + intNormSq k) ^ ((N : ℝ) / 2) := by
        ring
    _ ≤ C * euclidMultiSeminorm N f * (1 + intNormSq k) ^ ((N : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
            (euclidMultiSeminorm_nonneg N f))
          (Real.rpow_nonneg (one_add_intNormSq_pos k).le _)

/-! ### Section 5: Distributional Torus Fourier Synthesis and Inversion -/

private def partialFourierTorusSliceCLM (m n : ℕ) (k : Fin m → ℤ) :
    TorusEuclidSchwartz m n →L[ℂ] 𝓢(Euclid n, ℂ) :=
  let L : TorusEuclidSchwartz m n →ₗ[ℂ] 𝓢(Euclid n, ℂ) :=
    { toFun := fun f ↦ partialFourierTorusSchwartzSlice f k
      map_add' := fun f₁ f₂ ↦ by
        ext x
        simp only [partialFourierTorusSchwartzSlice_apply, add_apply, partialFourierTorus_def]
        rw [← mul_add]; congr 1; simp_rw [add_mul]
        have hi : ∀ g : TorusEuclidSchwartz m n,
            Integrable (fun t : Torus m ↦ g (t, x) * torusChar (-k) t) volume := fun g ↦
          ((g.continuous.comp (Continuous.prodMk continuous_id continuous_const)).mul
            (continuous_torusChar (-k))).integrable_of_hasCompactSupport (.of_compactSpace _)
        exact integral_add (hi f₁) (hi f₂)
      map_smul' := fun c f ↦ by
        ext x; simp only [partialFourierTorusSchwartzSlice_apply, RingHom.id_apply, smul_apply,
          partialFourierTorus_def, smul_eq_mul]
        simp_rw [mul_assoc, integral_const_mul, mul_left_comm] }
  ⟨L, WithSeminorms.continuous_of_isBounded TorusEuclidSchwartz.withSeminorms_graded
    (schwartz_withSeminorms ℂ (Euclid n) ℂ) L fun ⟨r, s⟩ ↦ by
      obtain ⟨K, C, hCpos, hC⟩ :=
        one_add_intNormSq_pow_mul_seminorm_partialFourierTorusSchwartzSlice_le (m := m) (n := n)
          r s 0
      refine ⟨{K}, ⟨C, hCpos.le⟩, Seminorm.le_def.mpr fun f ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton, schwartzSeminormFamily,
        gradedSeminormFamily_apply]
      change SchwartzMap.seminorm ℂ r s (partialFourierTorusSchwartzSlice f k) ≤
        C * gradedSeminorm m n K f
      rw [schwartzSeminorm_complex_eq_real]
      have h0 := hC f k; rw [pow_zero, one_mul] at h0; exact h0⟩

private def torusModeDistrib {m n : ℕ} (w : 𝓢'(Euclid n, ℂ)) (k : Fin m → ℤ) :
    TorusEuclidDistrib m n :=
  let wCLM : 𝓢(Euclid n, ℂ) →L[ℂ] ℂ := ⟨(w : 𝓢(Euclid n, ℂ) →ₗ[ℂ] ℂ), map_continuous w⟩
  ((2 * Real.pi : ℂ) ^ m) • (wCLM.comp (partialFourierTorusSliceCLM m n (-k)))

@[simp] private theorem torusModeDistrib_apply {m n : ℕ} (w : 𝓢'(Euclid n, ℂ)) (k : Fin m → ℤ)
    (f : TorusEuclidSchwartz m n) : torusModeDistrib w k f =
      (2 * Real.pi : ℂ) ^ m * w (partialFourierTorusSchwartzSlice f (-k)) := rfl

private lemma summable_one_add_intNormSq_rpow_neg {m : ℕ} :
    Summable (fun k : Fin m → ℤ ↦ (1 + intNormSq k) ^ (-(m + 1 : ℝ))) := by
  have hdom := (TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin m)).mul_left
    ((2 : ℝ) ^ (m + 1)); rw [Fintype.card_fin] at hdom
  refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (one_add_intNormSq_pos k).le _)
    (fun k ↦ ?_) hdom
  have hsq : ‖k‖ ^ 2 ≤ intNormSq k := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Subsingleton.elim k 0, norm_zero, intNormSq_zero]; simp
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        fun j : Fin m ↦ ‖k j‖₊
      rw [show ‖k‖ = |(k i : ℝ)| by rw [← coe_nnNorm, Pi.nnNorm_def, hi, coe_nnNorm,
        Int.norm_eq_abs], sq_abs, intNormSq_def]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
  have hpow : (1 + ‖k‖) ^ (m + 1) ≤ (2 : ℝ) ^ (m + 1) * (1 + intNormSq k) ^ (m + 1) :=
    (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg k, sq_nonneg (‖k‖ - 1)])
      (m + 1)).trans_eq (mul_pow _ _ _)
  rw [show (-(m + 1 : ℝ)) = -((m + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (one_add_intNormSq_pos k).le, Real.rpow_natCast,
    inv_le_iff_one_le_mul₀ (pow_pos (one_add_intNormSq_pos k) _)]
  have h1pos : 0 < (1 + ‖k‖) ^ (m + 1) := by positivity
  calc (1 : ℝ) = ((1 + ‖k‖) ^ (m + 1))⁻¹ * (1 + ‖k‖) ^ (m + 1) := (inv_mul_cancel₀ h1pos.ne').symm
    _ ≤ ((1 + ‖k‖) ^ (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 1) * (1 + intNormSq k) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 : ℝ) ^ (m + 1) * ((1 + ‖k‖) ^ (m + 1))⁻¹ * (1 + intNormSq k) ^ (m + 1) := by ring

private lemma summable_norm_torusModeDistrib {m n : ℕ} (v : (Fin m → ℤ) → 𝓢'(Euclid n, ℂ))
    (hv : ∃ (N : ℕ) (C : ℝ), ∀ (f : 𝓢(Euclid n, ℂ)) (k : Fin m → ℤ),
      ‖v k f‖ ≤ C * euclidMultiSeminorm N f * (1 + intNormSq k) ^ ((N : ℝ) / 2))
    (f : TorusEuclidSchwartz m n) :
    Summable (fun k : Fin m → ℤ ↦ ‖torusModeDistrib (v k) k f‖) := by
  obtain ⟨N, C₀, hv_bd⟩ := hv; let C : ℝ := max C₀ 0; have hC0 : 0 ≤ C := le_max_right C₀ 0
  let M : ℕ := N + m + 1
  choose Kq Cq hCq_pos hCq using fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦
    one_add_intNormSq_pow_mul_seminorm_partialFourierTorusSchwartzSlice_le (m := m) (n := n)
      (multiIndexLen q.2) (multiIndexLen q.1) M
  let Kmax : ℕ := (euclidMultiPairsLE n N).sup Kq
  let B_f : ℝ := (∑ q ∈ euclidMultiPairsLE n N, Cq q) * gradedSeminorm m n Kmax f
  have hB_f0 : 0 ≤ B_f :=
    mul_nonneg (Finset.sum_nonneg fun q _ ↦ (hCq_pos q).le) (apply_nonneg _ _)
  let pre : ℝ := (2 * Real.pi) ^ m
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_one_add_intNormSq_rpow_neg.mul_left (pre * C * B_f))
  have hnorm_pre : ‖(2 * Real.pi : ℂ) ^ m‖ = pre := by
    rw [norm_pow, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [torusModeDistrib_apply, norm_mul, hnorm_pre]
  have hvk : ‖v k (partialFourierTorusSchwartzSlice f (-k))‖ ≤
      C * euclidMultiSeminorm N (partialFourierTorusSchwartzSlice f (-k)) *
        (1 + intNormSq k) ^ ((N : ℝ) / 2) :=
    (hv_bd _ k).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (euclidMultiSeminorm_nonneg _ _))
      (Real.rpow_nonneg (one_add_intNormSq_pos k).le _)
  have hslice_sem : euclidMultiSeminorm N (partialFourierTorusSchwartzSlice f (-k)) ≤
      B_f * (1 + intNormSq k) ^ (-(M : ℝ)) := by
    have hkM_pos : 0 < (1 + intNormSq k) ^ M := pow_pos (one_add_intNormSq_pos k) M
    rw [Real.rpow_neg (one_add_intNormSq_pos k).le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ hkM_pos, mul_comm]
    calc (1 + intNormSq k) ^ M * euclidMultiSeminorm N (partialFourierTorusSchwartzSlice f (-k))
        ≤ (1 + intNormSq k) ^ M * ∑ q ∈ euclidMultiPairsLE n N,
            SchwartzMap.seminorm ℝ (multiIndexLen q.2) (multiIndexLen q.1)
              (partialFourierTorusSchwartzSlice f (-k)) :=
          mul_le_mul_of_nonneg_left (euclidMultiSeminorm_le_sum_seminorm N _) hkM_pos.le
      _ = ∑ q ∈ euclidMultiPairsLE n N, (1 + intNormSq (-k)) ^ M *
            SchwartzMap.seminorm ℝ (multiIndexLen q.2) (multiIndexLen q.1)
              (partialFourierTorusSchwartzSlice f (-k)) := by rw [intNormSq_neg, Finset.mul_sum]
      _ ≤ ∑ q ∈ euclidMultiPairsLE n N, Cq q * gradedSeminorm m n Kmax f :=
          Finset.sum_le_sum fun q hq ↦ (hCq q f (-k)).trans <|
            mul_le_mul_of_nonneg_left (gradedSeminorm_mono (Finset.le_sup hq) f) (hCq_pos q).le
      _ = B_f := by rw [← Finset.sum_mul]
  have hk_exp : (1 + intNormSq k) ^ (-(M : ℝ)) * (1 + intNormSq k) ^ ((N : ℝ) / 2) ≤
      (1 + intNormSq k) ^ (-(m + 1 : ℝ)) := by
    rw [← Real.rpow_add (one_add_intNormSq_pos k)]
    refine Real.rpow_le_rpow_of_exponent_le (one_le_one_add_intNormSq k) ?_
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; dsimp only [M]; push_cast; linarith
  calc pre * ‖v k (partialFourierTorusSchwartzSlice f (-k))‖
      ≤ pre * (C * (B_f * (1 + intNormSq k) ^ (-(M : ℝ))) * (1 + intNormSq k) ^ ((N : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hvk.trans <| mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hslice_sem hC0)
          (Real.rpow_nonneg (one_add_intNormSq_pos k).le _)) (by positivity)
    _ = (pre * C * B_f) *
          ((1 + intNormSq k) ^ (-(M : ℝ)) * (1 + intNormSq k) ^ ((N : ℝ) / 2)) := by ring
    _ ≤ (pre * C * B_f) * (1 + intNormSq k) ^ (-(m + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hk_exp (by positivity)

/-- Inverse distributional torus Fourier transform $\mathcal{F}_{\mathbb{T}^m}^{-1}(v) \in
\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ synthesized from a polynomially bounded sequence
$v : \mathbb{Z}^m \to \mathcal{S}'(\mathbb{R}^n)$. -/
def distribInvPartialFourierTorus {m n : ℕ} (v : (Fin m → ℤ) → 𝓢'(Euclid n, ℂ))
    (hv : ∃ (N : ℕ) (C : ℝ), ∀ (f : 𝓢(Euclid n, ℂ)) (k : Fin m → ℤ),
      ‖v k f‖ ≤ C * euclidMultiSeminorm N f * (1 + intNormSq k) ^ ((N : ℝ) / 2)) :
    TorusEuclidDistrib m n :=
  (existsUnique_distrib_of_summable (fun k ↦ torusModeDistrib (v k) k)
    (summable_norm_torusModeDistrib v hv)).choose

@[simp, grind =] theorem distribInvPartialFourierTorus_apply {m n : ℕ}
    (v : (Fin m → ℤ) → 𝓢'(Euclid n, ℂ))
    (hv : ∃ (N : ℕ) (C : ℝ), ∀ (f : 𝓢(Euclid n, ℂ)) (k : Fin m → ℤ),
      ‖v k f‖ ≤ C * euclidMultiSeminorm N f * (1 + intNormSq k) ^ ((N : ℝ) / 2))
    (f : TorusEuclidSchwartz m n) : distribInvPartialFourierTorus v hv f =
      (2 * Real.pi : ℂ) ^ m *
        ∑' k : Fin m → ℤ, v k (partialFourierTorusSchwartzSlice f (-k)) := by
  have hspec := (existsUnique_distrib_of_summable (fun k ↦ torusModeDistrib (v k) k)
    (summable_norm_torusModeDistrib v hv)).choose_spec.1.2 f
  rw [distribInvPartialFourierTorus, ← hspec.tsum_eq]
  simp_rw [torusModeDistrib_apply]; exact tsum_mul_left

/-- Existence and uniqueness of $\widecheck{v} \in \mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$
satisfying $\langle \widecheck{v}, f \rangle =
(2\pi)^m \sum_{k \in \mathbb{Z}^m} \langle v(k), \widehat{f}(-k) \rangle$. -/
theorem existsUnique_distribInvPartialFourierTorus {m n : ℕ} (v : (Fin m → ℤ) → 𝓢'(Euclid n, ℂ))
    (hv : ∃ (N : ℕ) (C : ℝ), ∀ (f : 𝓢(Euclid n, ℂ)) (k : Fin m → ℤ),
      ‖v k f‖ ≤ C * euclidMultiSeminorm N f * (1 + intNormSq k) ^ ((N : ℝ) / 2)) :
    ∃! ucheck : TorusEuclidDistrib m n, ∀ f : TorusEuclidSchwartz m n,
      ucheck f = (2 * Real.pi : ℂ) ^ m *
        ∑' k : Fin m → ℤ, v k (partialFourierTorusSchwartzSlice f (-k)) :=
  ⟨distribInvPartialFourierTorus v hv, distribInvPartialFourierTorus_apply v hv, fun _ hu₁ ↦ by
    ext f; rw [hu₁ f, distribInvPartialFourierTorus_apply]⟩

/-- Weak-* convergence of the cube partial sums $S_j(f) =
(2\pi)^m \sum_{|k|_\infty \le j} \langle v(k), \widehat{f}(-k) \rangle$ to
`distribInvPartialFourierTorus v hv`. -/
theorem distribInvPartialFourierTorus_tendsto {m n : ℕ} (v : (Fin m → ℤ) → 𝓢'(Euclid n, ℂ))
    (hv : ∃ (N : ℕ) (C : ℝ), ∀ (f : 𝓢(Euclid n, ℂ)) (k : Fin m → ℤ),
      ‖v k f‖ ≤ C * euclidMultiSeminorm N f * (1 + intNormSq k) ^ ((N : ℝ) / 2))
    (f : TorusEuclidSchwartz m n) : Tendsto
      (fun j : ℕ ↦ (2 * Real.pi : ℂ) ^ m *
        ∑ k ∈ cubeFinset m j, v k (partialFourierTorusSchwartzSlice f (-k)))
      atTop (𝓝 (distribInvPartialFourierTorus v hv f)) := by
  have htend := (existsUnique_distrib_of_summable (fun k ↦ torusModeDistrib (v k) k)
    (summable_norm_torusModeDistrib v hv)).choose_spec.1.1 f
  refine htend.congr fun j ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, torusModeDistrib_apply, ← Finset.mul_sum]

/-- Distributional torus Fourier inversion $\mathcal{F}_{\mathbb{T}^m}^{-1}
(\mathcal{F}_{\mathbb{T}^m}(u)) = u$ on $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$. -/
@[simp] theorem distribInvPartialFourierTorus_distribPartialFourierTorus {m n : ℕ}
    (u : TorusEuclidDistrib m n)
    (hv : ∃ (N : ℕ) (C : ℝ), ∀ (f : 𝓢(Euclid n, ℂ)) (k : Fin m → ℤ),
      ‖distribPartialFourierTorus u k f‖ ≤
        C * euclidMultiSeminorm N f * (1 + intNormSq k) ^ ((N : ℝ) / 2) :=
      let ⟨N, C, _, h⟩ := distribPartialFourierTorus_decay u; ⟨N, C, h⟩) :
    distribInvPartialFourierTorus (distribPartialFourierTorus u) hv = u := by
  ext f; rw [distribInvPartialFourierTorus_apply, ← tsum_mul_left]
  have h2pi : ((2 * Real.pi : ℂ) ^ m) ≠ 0 :=
    pow_ne_zero m (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  have hterm : (fun k : Fin m → ℤ ↦ (2 * Real.pi : ℂ) ^ m *
      distribPartialFourierTorus u k (partialFourierTorusSchwartzSlice f (-k))) =
      fun k ↦ u (charTensorSchwartz (-k) (partialFourierTorusSchwartzSlice f (-k))) :=
    funext fun k ↦ by rw [distribPartialFourierTorus_apply, ← mul_assoc, mul_inv_cancel₀ h2pi,
      one_mul]
  rw [hterm]
  exact ((Equiv.neg (Fin m → ℤ)).tsum_eq
    (fun k : Fin m → ℤ ↦ u (charTensorSchwartz k (partialFourierTorusSchwartzSlice f k)))).trans
      (u.hasSum (hasSum_charTensorSchwartz_partialFourierTorus f)).tsum_eq

private lemma partialFourierTorusSchwartzSlice_charTensor {m n : ℕ} (k l : Fin m → ℤ)
    (ψ : 𝓢(Euclid n, ℂ)) :
    partialFourierTorusSchwartzSlice (charTensorSchwartz (-k) ψ) (-l) =
      if l = k then ψ else 0 := by
  ext x; rw [partialFourierTorusSchwartzSlice_apply, partialFourierTorus_def]
  have hfn : (fun t : Torus m ↦ charTensorSchwartz (-k) ψ (t, x) * torusChar (-(-l)) t) =
      fun t ↦ torusChar (l - k) t * ψ x := funext fun t ↦ by
    rw [charTensorSchwartz_apply, neg_neg, sub_eq_add_neg, torusChar_add_freq]; ring
  rw [hfn, integral_mul_const, integral_torusChar]
  have h2pi : ((2 * Real.pi : ℂ) ^ m) ≠ 0 :=
    pow_ne_zero m (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  by_cases hlk : l = k
  · subst hlk; simp only [sub_self, ↓reduceIte, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
  · have hsub : l - k ≠ 0 := sub_ne_zero.mpr hlk; simp [hlk, hsub]

/-- Right inverse identity $\mathcal{F}_{\mathbb{T}^m}(\mathcal{F}_{\mathbb{T}^m}^{-1}(v))(k) =
v(k)$ for polynomially bounded sequences in $\mathcal{S}'(\mathbb{R}^n)$. -/
@[simp] theorem distribPartialFourierTorus_distribInvPartialFourierTorus {m n : ℕ}
    (v : (Fin m → ℤ) → 𝓢'(Euclid n, ℂ))
    (hv : ∃ (N : ℕ) (C : ℝ), ∀ (f : 𝓢(Euclid n, ℂ)) (k : Fin m → ℤ),
      ‖v k f‖ ≤ C * euclidMultiSeminorm N f * (1 + intNormSq k) ^ ((N : ℝ) / 2))
    (k : Fin m → ℤ) : distribPartialFourierTorus (distribInvPartialFourierTorus v hv) k = v k := by
  ext ψ; rw [distribPartialFourierTorus_apply, distribInvPartialFourierTorus_apply]
  have h2pi : ((2 * Real.pi : ℂ) ^ m) ≠ 0 :=
    pow_ne_zero m (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
  have hterm : (fun l : Fin m → ℤ ↦
      v l (partialFourierTorusSchwartzSlice (charTensorSchwartz (-k) ψ) (-l))) =
      fun l ↦ if l = k then v k ψ else 0 := funext fun l ↦ by
    rw [partialFourierTorusSchwartzSlice_charTensor]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp [hlk]
  rw [hterm, tsum_ite_eq]

theorem eq_zero_of_distribPartialFourierTorus_eq_zero {m n : ℕ} {u : TorusEuclidDistrib m n}
    (h : ∀ k : Fin m → ℤ, distribPartialFourierTorus u k = 0) : u = 0 := by
  rw [← distribInvPartialFourierTorus_distribPartialFourierTorus u]
  ext f; rw [distribInvPartialFourierTorus_apply]; simp [h]

theorem eq_of_distribPartialFourierTorus_eq {m n : ℕ} {u v : TorusEuclidDistrib m n}
    (h : ∀ k : Fin m → ℤ, distribPartialFourierTorus u k = distribPartialFourierTorus v k) :
    u = v := by
  rw [← sub_eq_zero]
  exact eq_zero_of_distribPartialFourierTorus_eq_zero fun k ↦ by
    rw [distribPartialFourierTorus_sub, h k, sub_self]

/-! ### Section 6: Polynomial-Growth Euclidean & Mixed Distributional Fourier Inversion -/

private lemma polyGrowth_mul_schwartz_bound {m n : ℕ} {u : Torus m × Euclid n → ℂ}
    (hu_meas : AEStronglyMeasurable u volume)
    (hu_growth : ∃ (N C : ℝ), ∀ (t : Torus m) (ξ : Euclid n),
      ‖u (t, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (N / 2)) :
    (∀ φ : TorusEuclidSchwartz m n, Integrable (fun p ↦ u p * φ p) volume) ∧
      ∃ (K : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ φ : TorusEuclidSchwartz m n,
        ‖∫ p : Torus m × Euclid n, u p * φ p‖ ≤ B * gradedSeminorm m n K φ := by
  obtain ⟨N, C₀, hu_raw⟩ := hu_growth
  let C : ℝ := max C₀ 0; have hC0 : 0 ≤ C := le_max_right C₀ 0; let M : ℕ := ⌈max N 0 / 2⌉₊
  have hu_M : ∀ (t : Torus m) (ξ : Euclid n), ‖u (t, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (M : ℝ) :=
    fun t ξ ↦ (hu_raw t ξ).trans <| (mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
      (by positivity)).trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg ξ]) <|
          (div_le_div_of_nonneg_right (le_max_left N 0) two_pos.le).trans (Nat.le_ceil _)) hC0
  let k : ℕ := M + n + 1; let w : Euclid n → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1))
  have hw_int : Integrable w volume := integrable_inv_one_add_norm_sq_succ n
  have hprod_w : Integrable (fun p : Torus m × Euclid n ↦ (1 : ℝ) * w p.2) volume := by
    rw [Measure.volume_eq_prod (Torus m) (Euclid n)]
    exact (integrable_const (1 : ℝ)).mul_prod hw_int
  let I₀ : ℝ := ∫ p : Torus m × Euclid n, (1 : ℝ) * w p.2
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  let Kconst : ℝ := C * (2 : ℝ) ^ (k + 1) * (1 + (n : ℝ) ^ (2 * k)) *
    ((Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * k + 1))).card : ℝ)
  have hpt_bd : ∀ (φ : TorusEuclidSchwartz m n) (p : Torus m × Euclid n),
      ‖u p * φ p‖ ≤
        (Kconst * gradedSeminorm m n (4 * k * n) φ) * ((1 : ℝ) * w p.2) := fun φ ⟨t, ξ⟩ ↦ by
    have hpos : 0 < (1 + ‖ξ‖ ^ 2) ^ (k : ℝ) := by positivity
    have hpt := norm_le_one_add_norm_sq_pow_mul_gradedSeminorm k φ t ξ
    have hpow_split : (1 + ‖ξ‖ ^ 2) ^ (M : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ)) = w ξ := by
      rw [← Real.rpow_add (by positivity)]; congr 1; dsimp only [k]; push_cast; ring
    rw [norm_mul, one_mul]
    calc ‖u (t, ξ)‖ * ‖φ (t, ξ)‖
        ≤ (C * (1 + ‖ξ‖ ^ 2) ^ (M : ℝ)) *
            (((1 + ‖ξ‖ ^ 2) ^ (k : ℝ) * ‖φ (t, ξ)‖) * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ))) := by
          refine mul_le_mul (hu_M t ξ) ?_ (norm_nonneg _) (by positivity)
          rw [Real.rpow_neg (by positivity), mul_comm _ ((1 + ‖ξ‖ ^ 2) ^ (k : ℝ))⁻¹,
            ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (C * (1 + ‖ξ‖ ^ 2) ^ (M : ℝ)) *
            (((2 : ℝ) ^ (k + 1) * (1 + (n : ℝ) ^ (2 * k)) *
              ((Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * k + 1))).card : ℝ) *
                gradedSeminorm m n (4 * k * n) φ) * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ))) := by gcongr
      _ = (Kconst * gradedSeminorm m n (4 * k * n) φ) * w ξ := by
          rw [← hpow_split]; dsimp only [Kconst]; ring
  have hint_all : ∀ φ : TorusEuclidSchwartz m n, Integrable (fun p ↦ u p * φ p) volume :=
    fun φ ↦ Integrable.mono' (hprod_w.const_mul _)
      (hu_meas.mul φ.continuous.aestronglyMeasurable) (ae_of_all _ (hpt_bd φ))
  refine ⟨hint_all, 4 * k * n, Kconst * I₀, by positivity, fun φ ↦ ?_⟩
  calc ‖∫ p : Torus m × Euclid n, u p * φ p‖
      ≤ ∫ p : Torus m × Euclid n, ‖u p * φ p‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p : Torus m × Euclid n,
          (Kconst * gradedSeminorm m n (4 * k * n) φ) * ((1 : ℝ) * w p.2) :=
        integral_mono (hint_all φ).norm (hprod_w.const_mul _) (hpt_bd φ)
    _ = (Kconst * I₀) * gradedSeminorm m n (4 * k * n) φ := by
        rw [integral_const_mul]; dsimp only [I₀]; ring

/-- Tempered distribution on $\mathbb{T}^m \times \mathbb{R}^n$ defined by pairing against a
measurable function $u$ satisfying $|u(t, \xi)| \le C (1 + \|\xi\|^2)^{N/2}$. -/
def distribOfPolyGrowth {m n : ℕ} (u : Torus m × Euclid n → ℂ)
    (hu_meas : AEStronglyMeasurable u volume)
    (hu_growth : ∃ (N C : ℝ), ∀ (t : Torus m) (ξ : Euclid n),
      ‖u (t, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (N / 2)) : TorusEuclidDistrib m n :=
  let h := polyGrowth_mul_schwartz_bound hu_meas hu_growth
  let L : TorusEuclidSchwartz m n →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ ∫ p : Torus m × Euclid n, u p * φ p
      map_add' := fun φ₁ φ₂ ↦ by
        simp_rw [TorusEuclidSchwartz.add_apply, mul_add]; exact integral_add (h.1 φ₁) (h.1 φ₂)
      map_smul' := fun c φ ↦ by
        simp_rw [TorusEuclidSchwartz.smul_apply, smul_eq_mul, mul_left_comm (u _),
          integral_const_mul]; rfl }
  ⟨L, (continuous_linearMap_torusEuclidSchwartz_iff L).mpr h.2⟩

@[simp, grind =] theorem distribOfPolyGrowth_apply {m n : ℕ} (u : Torus m × Euclid n → ℂ)
    (hu_meas : AEStronglyMeasurable u volume)
    (hu_growth : ∃ (N C : ℝ), ∀ (t : Torus m) (ξ : Euclid n),
      ‖u (t, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (N / 2))
    (φ : TorusEuclidSchwartz m n) :
    distribOfPolyGrowth u hu_meas hu_growth φ = ∫ p : Torus m × Euclid n, u p * φ p := by rfl

/-- Inverse Euclidean partial Fourier transform $\mathcal{F}_{\mathbb{R}^n}^{-1}(u) \in
\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ of a measurable function $u$ satisfying
$|u(t, \xi)| \le C (1 + \|\xi\|^2)^{N/2}$, acting by
$(2\pi)^{-n} \int_{\mathbb{T}^m} \int_{\mathbb{R}^n} u(t, \xi) \widehat{f}(t, -\xi)\,d\xi\,dt$. -/
def distribOfPolyGrowthInvRn {m n : ℕ} (u : Torus m × Euclid n → ℂ)
    (hu_meas : AEStronglyMeasurable u volume)
    (hu_growth : ∃ (N C : ℝ), ∀ (t : Torus m) (ξ : Euclid n),
      ‖u (t, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (N / 2)) : TorusEuclidDistrib m n :=
  distribInvPartialFourierRn (distribOfPolyGrowth u hu_meas hu_growth)

@[simp, grind =] theorem distribOfPolyGrowthInvRn_apply {m n : ℕ} (u : Torus m × Euclid n → ℂ)
    (hu_meas : AEStronglyMeasurable u volume)
    (hu_growth : ∃ (N C : ℝ), ∀ (t : Torus m) (ξ : Euclid n),
      ‖u (t, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (N / 2))
    (f : TorusEuclidSchwartz m n) : distribOfPolyGrowthInvRn u hu_meas hu_growth f =
      ((2 * Real.pi : ℂ) ^ n)⁻¹ *
        ∫ t : Torus m, ∫ ξ : Euclid n, u (t, ξ) * partialFourierRn f t (-ξ) := by
  rw [distribOfPolyGrowthInvRn, distribInvPartialFourierRn_apply, distribOfPolyGrowth_apply]
  have hint : Integrable
      (fun p : Torus m × Euclid n ↦ u p * invPartialFourierRnCLM m n f p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (polyGrowth_mul_schwartz_bound hu_meas hu_growth).1 (invPartialFourierRnCLM m n f)
  rw [Measure.volume_eq_prod, integral_prod _ hint, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only; rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
  rw [invPartialFourierRnCLM_apply, invPartialFourierRn_def, partialFourierRn_def, neg_neg]
  have hchar : (fun x : Euclid n ↦ f (t, x) * euclidChar ξ x) =
      fun x ↦ f (t, x) * euclidChar x ξ := funext fun x ↦ by rw [euclidChar_symm]
  rw [hchar]; ring

/-- Existence and uniqueness of $\widecheck{u} \in \mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$
satisfying $\langle \widecheck{u}, f \rangle =
(2\pi)^{-n} \int_{\mathbb{T}^m} \int_{\mathbb{R}^n} u(t, \xi) \widehat{f}(t, -\xi)\,d\xi\,dt$. -/
theorem existsUnique_distribOfPolyGrowthInvRn {m n : ℕ} (u : Torus m × Euclid n → ℂ)
    (hu_meas : AEStronglyMeasurable u volume)
    (hu_growth : ∃ (N C : ℝ), ∀ (t : Torus m) (ξ : Euclid n),
      ‖u (t, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (N / 2)) :
    ∃! ucheck : TorusEuclidDistrib m n, ∀ f : TorusEuclidSchwartz m n,
      ucheck f = ((2 * Real.pi : ℂ) ^ n)⁻¹ *
        ∫ t : Torus m, ∫ ξ : Euclid n, u (t, ξ) * partialFourierRn f t (-ξ) :=
  ⟨distribOfPolyGrowthInvRn u hu_meas hu_growth,
    distribOfPolyGrowthInvRn_apply u hu_meas hu_growth, fun _ hu₁ ↦ by
      ext f; rw [hu₁ f, distribOfPolyGrowthInvRn_apply]⟩

/-- Distributional Fourier inversion $\mathcal{F}_{\mathbb{R}^n}
(\mathcal{F}_{\mathbb{R}^n}^{-1}(u)) = u$ for polynomially bounded measurable functions on
$\mathbb{T}^m \times \mathbb{R}^n$. -/
theorem distribPartialFourierRn_distribOfPolyGrowthInvRn {m n : ℕ}
    (u : Torus m × Euclid n → ℂ) (hu_meas : AEStronglyMeasurable u volume)
    (hu_growth : ∃ (N C : ℝ), ∀ (t : Torus m) (ξ : Euclid n),
      ‖u (t, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (N / 2))
    (f : TorusEuclidSchwartz m n) :
    distribPartialFourierRn (distribOfPolyGrowthInvRn u hu_meas hu_growth) f =
      ∫ p : Torus m × Euclid n, u p * f p := by
  rw [distribOfPolyGrowthInvRn, distribPartialFourierRn_distribInvPartialFourierRn,
    distribOfPolyGrowth_apply]

private lemma euclidPolySliceDistrib_family_bound {m n : ℕ} (u : (Fin m → ℤ) → Euclid n → ℂ)
    (hu_meas : ∀ k : Fin m → ℤ, AEStronglyMeasurable (u k) volume)
    (hu_growth : ∃ (N C : ℝ), ∀ (k : Fin m → ℤ) (ξ : Euclid n),
      ‖u k ξ‖ ≤ C * (1 + intNormSq k) ^ (N / 2) * (1 + ‖ξ‖ ^ 2) ^ (N / 2)) :
    ∃ (v : (Fin m → ℤ) → 𝓢'(Euclid n, ℂ)),
      (∀ (k : Fin m → ℤ) (ψ : 𝓢(Euclid n, ℂ)), v k ψ = ∫ ξ : Euclid n, u k ξ * ψ ξ) ∧
      ∃ (N' : ℕ) (C' : ℝ), ∀ (ψ : 𝓢(Euclid n, ℂ)) (k : Fin m → ℤ),
        ‖v k ψ‖ ≤ C' * euclidMultiSeminorm N' ψ * (1 + intNormSq k) ^ ((N' : ℝ) / 2) := by
  obtain ⟨N, C₀, hu_raw⟩ := hu_growth
  let C : ℝ := max C₀ 0; have hC0 : 0 ≤ C := le_max_right C₀ 0; let M : ℕ := ⌈max N 0 / 2⌉₊
  have hM_ge : N / 2 ≤ (M : ℝ) :=
    (div_le_div_of_nonneg_right (le_max_left N 0) two_pos.le).trans (Nat.le_ceil _)
  let q : ℕ := M + n + 1
  obtain ⟨Csem0, hCsem0_pos, hCsem0⟩ := seminorm_le_const_mul_euclidMultiSeminorm n 0 0
  obtain ⟨Csemq, hCsemq_pos, hCsemq⟩ := seminorm_le_const_mul_euclidMultiSeminorm n (2 * q) 0
  let N' : ℕ := max (2 * M) (4 * q * n)
  have hu_N' : ∀ (k : Fin m → ℤ) (ξ : Euclid n),
      ‖u k ξ‖ ≤ C * (1 + intNormSq k) ^ ((N' : ℝ) / 2) * (1 + ‖ξ‖ ^ 2) ^ (M : ℝ) := fun k ξ ↦ by
    have hN'_ge : N / 2 ≤ (N' : ℝ) / 2 := by
      have hle : (2 * M : ℝ) ≤ (N' : ℝ) := by exact_mod_cast le_max_left (2 * M) (4 * q * n)
      linarith
    have hk_le : (1 + intNormSq k) ^ (N / 2) ≤ (1 + intNormSq k) ^ ((N' : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_one_add_intNormSq k) hN'_ge
    have hξ_le : (1 + ‖ξ‖ ^ 2) ^ (N / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (M : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg ξ]) hM_ge
    exact (hu_raw k ξ).trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left C₀ 0) (Real.rpow_nonneg (one_add_intNormSq_pos k).le _))
      (by positivity)).trans <| mul_le_mul (mul_le_mul_of_nonneg_left hk_le hC0) hξ_le
      (by positivity) (mul_nonneg hC0 (Real.rpow_nonneg (one_add_intNormSq_pos k).le _))
  let w : Euclid n → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-((n : ℝ) + 1))
  have hw_int : Integrable w volume := integrable_inv_one_add_norm_sq_succ n
  let Kψ : ℝ := (2 : ℝ) ^ q * (Csem0 + Csemq)
  have hψ_pt : ∀ (ψ : 𝓢(Euclid n, ℂ)) (ξ : Euclid n),
      (1 + ‖ξ‖ ^ 2) ^ (q : ℝ) * ‖ψ ξ‖ ≤ Kψ * euclidMultiSeminorm N' ψ := fun ψ ξ ↦ by
    have h1 : (1 + ‖ξ‖ ^ 2) ^ (q : ℝ) ≤ (2 : ℝ) ^ q * (1 + ‖ξ‖ ^ (2 * q)) := by
      rw [Real.rpow_natCast]; by_cases hξ : ‖ξ‖ ≤ 1
      · exact (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg ξ]) q).trans
          (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
      · push Not at hξ
        exact (pow_le_pow_left₀ (by positivity) (by nlinarith : 1 + ‖ξ‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2)
          q).trans <| (by rw [mul_pow, ← pow_mul, mul_comm 2 q] : (2 * ‖ξ‖ ^ 2) ^ q =
            (2 : ℝ) ^ q * ‖ξ‖ ^ (2 * q)).trans_le (by gcongr; linarith)
    have h0_bd : ‖ψ ξ‖ ≤ Csem0 * euclidMultiSeminorm N' ψ :=
      (ψ.norm_le_seminorm ℝ ξ).trans <| (hCsem0 ψ).trans <|
        mul_le_mul_of_nonneg_left (euclidMultiSeminorm_mono (by simp) ψ) hCsem0_pos.le
    have hq_bd : ‖ξ‖ ^ (2 * q) * ‖ψ ξ‖ ≤ Csemq * euclidMultiSeminorm N' ψ := by
      have hiter0 : ‖iteratedFDeriv ℝ 0 (ψ : Euclid n → ℂ) ξ‖ = ‖ψ ξ‖ := by
        rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map]
      have hsem : ‖ξ‖ ^ (2 * q) * ‖ψ ξ‖ ≤ SchwartzMap.seminorm ℝ (2 * q) 0 ψ := by
        rw [← hiter0]; exact ψ.le_seminorm ℝ (2 * q) 0 ξ
      have hidx : 2 * (2 * q) * n + 0 ≤ N' :=
        le_trans (by rw [show 2 * (2 * q) * n + 0 = 4 * q * n by ring]) (le_max_right _ _)
      exact hsem.trans <| (hCsemq ψ).trans <|
        mul_le_mul_of_nonneg_left (euclidMultiSeminorm_mono hidx ψ) hCsemq_pos.le
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans <|
      (by ring_nf : ((2 : ℝ) ^ q * (1 + ‖ξ‖ ^ (2 * q))) * ‖ψ ξ‖ =
        (2 : ℝ) ^ q * (‖ψ ξ‖ + ‖ξ‖ ^ (2 * q) * ‖ψ ξ‖)).trans_le <|
        (mul_le_mul_of_nonneg_left (add_le_add h0_bd hq_bd) (by positivity)).trans_eq
          (by dsimp only [Kψ]; ring)
  have hpt_all : ∀ (k : Fin m → ℤ) (ψ : 𝓢(Euclid n, ℂ)) (ξ : Euclid n),
      ‖u k ξ * ψ ξ‖ ≤
        (C * Kψ * (1 + intNormSq k) ^ ((N' : ℝ) / 2) * euclidMultiSeminorm N' ψ) * w ξ :=
    fun k ψ ξ ↦ by
      have hpos : 0 < (1 + ‖ξ‖ ^ 2) ^ (q : ℝ) := by positivity
      have hsplit : (1 + ‖ξ‖ ^ 2) ^ (M : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-(q : ℝ)) = w ξ := by
        rw [← Real.rpow_add (by positivity)]; congr 1; dsimp only [q]; push_cast; ring
      have hψ_w : ‖ψ ξ‖ ≤ Kψ * euclidMultiSeminorm N' ψ * (1 + ‖ξ‖ ^ 2) ^ (-(q : ℝ)) := by
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
        exact hψ_pt ψ ξ
      rw [norm_mul]
      exact (mul_le_mul (hu_N' k ξ) hψ_w (norm_nonneg _)
        (mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg (one_add_intNormSq_pos k).le _))
          (by positivity))).trans_eq (by rw [← hsplit]; ring)
  have hint_uk : ∀ (k : Fin m → ℤ) (ψ : 𝓢(Euclid n, ℂ)),
      Integrable (fun ξ : Euclid n ↦ u k ξ * ψ ξ) volume := fun k ψ ↦
    Integrable.mono' (hw_int.const_mul _)
      ((hu_meas k).mul ψ.continuous.aestronglyMeasurable) (ae_of_all _ (hpt_all k ψ))
  let Iw : ℝ := ∫ ξ : Euclid n, w ξ
  have hIw : 0 ≤ Iw := integral_nonneg fun _ ↦ by positivity
  let C' : ℝ := C * Kψ * Iw
  have hbd_int : ∀ (ψ : 𝓢(Euclid n, ℂ)) (k : Fin m → ℤ),
      ‖∫ ξ : Euclid n, u k ξ * ψ ξ‖ ≤
        C' * euclidMultiSeminorm N' ψ * (1 + intNormSq k) ^ ((N' : ℝ) / 2) := fun ψ k ↦
    (norm_integral_le_integral_norm _).trans <|
      (integral_mono (hint_uk k ψ).norm (hw_int.const_mul _) (hpt_all k ψ)).trans_eq
        (by rw [integral_const_mul]; dsimp only [Iw, C']; ring)
  let v : (Fin m → ℤ) → 𝓢'(Euclid n, ℂ) := fun k ↦ by
    let Lk : 𝓢(Euclid n, ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun ψ ↦ ∫ ξ : Euclid n, u k ξ * ψ ξ
        map_add' := fun ψ₁ ψ₂ ↦ by
          simp_rw [add_apply, mul_add]; exact integral_add (hint_uk k ψ₁) (hint_uk k ψ₂)
        map_smul' := fun c ψ ↦ by
          simp_rw [smul_apply, smul_eq_mul, mul_left_comm (u k _), integral_const_mul]; rfl }
    have hcont : Continuous Lk := by
      let S : Finset (ℕ × ℕ) :=
        (euclidMultiPairsLE n N').image fun r ↦ (multiIndexLen r.2, multiIndexLen r.1)
      let B_k : ℝ := C' * (1 + intNormSq k) ^ ((N' : ℝ) / 2) * ((euclidMultiPairsLE n N').card : ℝ)
      have hB_k0 : 0 ≤ B_k :=
        mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (one_add_intNormSq_pos k).le _))
          (Nat.cast_nonneg _)
      refine WithSeminorms.continuous_normedSpace_rng ℂ (schwartz_withSeminorms ℂ (Euclid n) ℂ) Lk
        ⟨S, ⟨B_k, hB_k0⟩, Seminorm.le_def.mpr fun ψ ↦ ?_⟩
      change ‖Lk ψ‖ ≤ B_k * (S.sup (schwartzSeminormFamily ℂ (Euclid n) ℂ)) ψ
      have hsup : euclidMultiSeminorm N' ψ ≤
          ((euclidMultiPairsLE n N').card : ℝ) *
            (S.sup (schwartzSeminormFamily ℂ (Euclid n) ℂ)) ψ := by
        calc euclidMultiSeminorm N' ψ
            ≤ ∑ r ∈ euclidMultiPairsLE n N',
                SchwartzMap.seminorm ℝ (multiIndexLen r.2) (multiIndexLen r.1) ψ :=
              euclidMultiSeminorm_le_sum_seminorm N' ψ
          _ ≤ ∑ _r ∈ euclidMultiPairsLE n N',
                (S.sup (schwartzSeminormFamily ℂ (Euclid n) ℂ)) ψ := by
              refine Finset.sum_le_sum fun r hr ↦ ?_; rw [← schwartzSeminorm_complex_eq_real]
              have hmem : (multiIndexLen r.2, multiIndexLen r.1) ∈ S :=
                Finset.mem_image.mpr ⟨r, hr, rfl⟩
              exact Seminorm.le_def.mp
                (Finset.le_sup (f := schwartzSeminormFamily ℂ (Euclid n) ℂ) hmem) ψ
          _ = ((euclidMultiPairsLE n N').card : ℝ) *
                (S.sup (schwartzSeminormFamily ℂ (Euclid n) ℂ)) ψ := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hLk : ‖Lk ψ‖ ≤ C' * euclidMultiSeminorm N' ψ * (1 + intNormSq k) ^ ((N' : ℝ) / 2) :=
        hbd_int ψ k
      exact (by linarith : ‖Lk ψ‖ ≤
        (C' * (1 + intNormSq k) ^ ((N' : ℝ) / 2)) * euclidMultiSeminorm N' ψ).trans <|
          (mul_le_mul_of_nonneg_left hsup
            (mul_nonneg (by positivity) (Real.rpow_nonneg (one_add_intNormSq_pos k).le _))).trans_eq
              (by dsimp only [B_k]; ring)
    exact ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(Euclid n, ℂ) ℂ
      ⟨Lk, hcont⟩
  exact ⟨v, fun _ _ ↦ rfl, N', C', hbd_int⟩

/-- Inverse mixed distributional Fourier transform
$\mathcal{F}_{\mathbb{R}^n}^{-1}(\mathcal{F}_{\mathbb{T}^m}^{-1}(u)) \in
\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ for a family of measurable functions
$u : \mathbb{Z}^m \to (\mathbb{R}^n \to \mathbb{C})$ satisfying
$|u(k, \xi)| \le C (1 + |k|^2)^{N/2} (1 + \|\xi\|^2)^{N/2}$. -/
def distribInvMixedPartialFourier {m n : ℕ} (u : (Fin m → ℤ) → Euclid n → ℂ)
    (hu_meas : ∀ k : Fin m → ℤ, AEStronglyMeasurable (u k) volume)
    (hu_growth : ∃ (N C : ℝ), ∀ (k : Fin m → ℤ) (ξ : Euclid n),
      ‖u k ξ‖ ≤ C * (1 + intNormSq k) ^ (N / 2) * (1 + ‖ξ‖ ^ 2) ^ (N / 2)) :
    TorusEuclidDistrib m n :=
  let hv := euclidPolySliceDistrib_family_bound u hu_meas hu_growth
  distribInvPartialFourierRn (distribInvPartialFourierTorus hv.choose hv.choose_spec.2)

/-- Mixed distributional Fourier inversion:
$\mathcal{F}_{\mathbb{T}^m}(\mathcal{F}_{\mathbb{R}^n}
(\mathcal{F}_{\mathbb{R}^n}^{-1}(\mathcal{F}_{\mathbb{T}^m}^{-1}(u))))(k) = u(k, \cdot)$
in $\mathcal{S}'(\mathbb{R}^n)$. -/
theorem distribMixedPartialFourier_distribInvMixedPartialFourier {m n : ℕ}
    (u : (Fin m → ℤ) → Euclid n → ℂ) (hu_meas : ∀ k : Fin m → ℤ, AEStronglyMeasurable (u k) volume)
    (hu_growth : ∃ (N C : ℝ), ∀ (k : Fin m → ℤ) (ξ : Euclid n),
      ‖u k ξ‖ ≤ C * (1 + intNormSq k) ^ (N / 2) * (1 + ‖ξ‖ ^ 2) ^ (N / 2))
    (k : Fin m → ℤ) (ψ : 𝓢(Euclid n, ℂ)) :
    distribMixedPartialFourier (distribInvMixedPartialFourier u hu_meas hu_growth) k ψ =
      ∫ ξ : Euclid n, u k ξ * ψ ξ := by
  let hv := euclidPolySliceDistrib_family_bound u hu_meas hu_growth
  change distribMixedPartialFourier
    (distribInvPartialFourierRn (distribInvPartialFourierTorus hv.choose hv.choose_spec.2)) k ψ = _
  rw [distribMixedPartialFourier_eq, distribPartialFourierRn_distribInvPartialFourierRn,
    distribPartialFourierTorus_distribInvPartialFourierTorus]
  exact hv.choose_spec.1 k ψ

/-- A distribution in $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ whose mixed partial Fourier
transform vanishes at every mode $k \in \mathbb{Z}^m$ is zero. -/
theorem eq_zero_of_distribMixedPartialFourier_eq_zero {m n : ℕ} {u : TorusEuclidDistrib m n}
    (h : ∀ k : Fin m → ℤ, distribMixedPartialFourier u k = 0) : u = 0 := by
  have htorus : ∀ k : Fin m → ℤ, distribPartialFourierTorus (distribPartialFourierRn u) k = 0 :=
    fun k ↦ by rw [← distribMixedPartialFourier_eq]; exact h k
  rw [← distribInvPartialFourierRn_distribPartialFourierRn u,
    eq_zero_of_distribPartialFourierTorus_eq_zero htorus, map_zero]

/-- Injectivity of the mixed distributional Fourier transform: two distributions in
$\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ with equal mixed partial Fourier transforms at
every $k \in \mathbb{Z}^m$ are equal. -/
theorem eq_of_distribMixedPartialFourier_eq {m n : ℕ} {u v : TorusEuclidDistrib m n}
    (h : ∀ k : Fin m → ℤ, distribMixedPartialFourier u k = distribMixedPartialFourier v k) :
    u = v := by
  rw [← sub_eq_zero]; refine eq_zero_of_distribMixedPartialFourier_eq_zero fun k ↦ ?_
  rw [distribMixedPartialFourier_sub, h k, sub_self]

end

end Papers.arxiv_2306_15578
