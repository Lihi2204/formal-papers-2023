module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Kumar, "Pseudorandomness of the
   Schr\"odinger map equation", arXiv:2311.01611 (v1), https://arxiv.org/abs/2311.01611.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2311_01611.SchrodingerMap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Cubic NLS and Parallel-Frame Hasimoto Transformations

This module formalizes the focusing and defocusing cubic nonlinear Schrödinger equations (NLS),
the polar curvature-torsion filament wave definition `hasimotoWave`, helical plane-wave solutions,
the Euclidean and Minkowski parallel-frame Hasimoto transformations from smooth Schrödinger map
frames onto $\mathbb{S}^2$ and $\mathbb{H}^2$, bridges to `VortexFilament`, and an explicit
rotating hyperbolic realization under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.01611».IsCubicNLS`, `Papers.«arxiv-2311.01611».isCubicNLS_def`,
  `Papers.«arxiv-2311.01611».isCubicNLS_iff`, `Papers.«arxiv-2311.01611».zero_isCubicNLS`,
  `Papers.«arxiv-2311.01611».helixWave_isCubicNLS`
* `Papers.«arxiv-2311.01611».hasimotoWave`, `Papers.«arxiv-2311.01611».hasimotoWave_def`,
  `Papers.«arxiv-2311.01611».norm_hasimotoWave`,
  `Papers.«arxiv-2311.01611».hasimotoWave_eq_cos_add_I_sin`
* `Papers.«arxiv-2311.01611».isOrientedOrthonormalFrame_of_euclidFrame`,
  `Papers.«arxiv-2311.01611».satisfiesHasimotoSpaceSystem_of_parallelFrame`,
  `Papers.«arxiv-2311.01611».hasimoto_euclidean`
* `Papers.«arxiv-2311.01611».hasimoto_minkowski_conj`,
  `Papers.«arxiv-2311.01611».hasimoto_minkowski`,
  `Papers.«arxiv-2311.01611».rotatingHyperbola_isCubicNLS`

## Source correspondence

* `PseduorandomSME.tex` (`arXiv:2311.01611v1`), Section 1: cubic nonlinear Schrödinger equation,
  Euclidean and Minkowski parallel-frame Hasimoto transformations, and explicit helical and
  hyperbolic solutions.
-/

public section

namespace Papers.arxiv_2311_01611

open scoped Matrix

/-! ### Cubic nonlinear Schrödinger equation, polar filament wave, and helical plane waves -/

/-- A wave function $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{C}$ solves the cubic nonlinear
Schrödinger equation $\partial_t \psi = i \partial_{ss} \psi + \frac{\mathrm{sign}\, i}{2} \psi
(|\psi|^2 + A(t))$ with $t$-differentiability and second-order $s$-differentiability. -/
def IsCubicNLS (sign : ℝ) (A : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  (∀ s t, DifferentiableAt ℝ (ψ s) t) ∧
  (∀ s t, DifferentiableAt ℝ (fun s' ↦ ψ s' t) s) ∧
  (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ ψ u t) s') s) ∧
  ∀ s t, deriv (ψ s) t =
    Complex.I * deriv (fun s' ↦ deriv (fun u ↦ ψ u t) s') s +
      ((sign : ℂ) * Complex.I / 2) * ψ s t * ((‖ψ s t‖ ^ 2 : ℝ) + (A t : ℂ))

/-- Defining equivalence for `IsCubicNLS`. -/
theorem isCubicNLS_def (sign : ℝ) (A : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) :
    IsCubicNLS sign A ψ ↔
      (∀ s t, DifferentiableAt ℝ (ψ s) t) ∧
      (∀ s t, DifferentiableAt ℝ (fun s' ↦ ψ s' t) s) ∧
      (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ ψ u t) s') s) ∧
      ∀ s t, deriv (ψ s) t =
        Complex.I * deriv (fun s' ↦ deriv (fun u ↦ ψ u t) s') s +
          ((sign : ℂ) * Complex.I / 2) * ψ s t * ((‖ψ s t‖ ^ 2 : ℝ) + (A t : ℂ)) := Iff.rfl

/-- Pointwise `simp` characterization of `IsCubicNLS`. -/
@[simp, grind =] theorem isCubicNLS_iff {sign : ℝ} {A : ℝ → ℝ} {ψ : ℝ → ℝ → ℂ} :
    IsCubicNLS sign A ψ ↔
      (∀ s t, DifferentiableAt ℝ (ψ s) t) ∧
      (∀ s t, DifferentiableAt ℝ (fun s' ↦ ψ s' t) s) ∧
      (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ ψ u t) s') s) ∧
      ∀ s t, deriv (ψ s) t =
        Complex.I * deriv (fun s' ↦ deriv (fun u ↦ ψ u t) s') s +
          ((sign : ℂ) * Complex.I / 2) * ψ s t * ((‖ψ s t‖ ^ 2 : ℝ) + (A t : ℂ)) := Iff.rfl

/-- The identically zero wave function satisfies `IsCubicNLS` for every `sign` and gauge `A`. -/
theorem zero_isCubicNLS (sign : ℝ) (A : ℝ → ℝ) : IsCubicNLS sign A (fun _ _ ↦ 0) := by
  refine ⟨fun _ t ↦ differentiableAt_const 0, fun s _ ↦ differentiableAt_const 0, ?_, ?_⟩
  · intro s t; simp [differentiableAt_const]
  · intro s t; simp

private lemma hasDerivAt_ofReal_complex {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ (f τ : ℂ)) (f' : ℂ) t :=
  hf.ofReal_comp

private lemma hasDerivAt_complex_of_re_im {α β : ℝ → ℝ} {α' β' t : ℝ}
    (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t) :
    HasDerivAt (fun τ ↦ (α τ : ℂ) + Complex.I * (β τ : ℂ))
      ((α' : ℂ) + Complex.I * (β' : ℂ)) t :=
  (hasDerivAt_ofReal_complex hα).add ((hasDerivAt_ofReal_complex hβ).const_mul Complex.I)

private lemma hasDerivAt_complex_of_re_sub_im {α β : ℝ → ℝ} {α' β' t : ℝ}
    (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t) :
    HasDerivAt (fun τ ↦ (α τ : ℂ) - Complex.I * (β τ : ℂ))
      ((α' : ℂ) - Complex.I * (β' : ℂ)) t :=
  (hasDerivAt_ofReal_complex hα).sub ((hasDerivAt_ofReal_complex hβ).const_mul Complex.I)

private lemma complex_norm_sq_of_re_im (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hz : (a : ℂ) + Complex.I * (b : ℂ) = ⟨a, b⟩ := by apply Complex.ext <;> simp
  rw [hz, Complex.sq_norm, Complex.normSq_apply]; ring

private lemma complex_norm_sq_of_re_sub_im (a b : ℝ) :
    ‖(a : ℂ) - Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hz : (a : ℂ) - Complex.I * (b : ℂ) = ⟨a, -b⟩ := by apply Complex.ext <;> simp
  rw [hz, Complex.sq_norm, Complex.normSq_apply]; ring

/-- The polar curvature-torsion Hasimoto filament wave
$\psi(s, t) = \kappa(s, t) \exp(i \theta(s, t))$. -/
noncomputable def hasimotoWave (κ θ : ℝ → ℝ → ℝ) (s t : ℝ) : ℂ :=
  (κ s t : ℂ) * Complex.exp (Complex.I * (θ s t : ℂ))

/-- Unfolding formula for `hasimotoWave`. -/
theorem hasimotoWave_def (κ θ : ℝ → ℝ → ℝ) (s t : ℝ) :
    hasimotoWave κ θ s t = (κ s t : ℂ) * Complex.exp (Complex.I * (θ s t : ℂ)) := by rfl

/-- Pointwise modulus of `hasimotoWave` equals $|\kappa(s, t)|$. -/
@[simp, grind =] theorem norm_hasimotoWave (κ θ : ℝ → ℝ → ℝ) (s t : ℝ) :
    ‖hasimotoWave κ θ s t‖ = |κ s t| := by
  rw [hasimotoWave_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Rectangular decomposition $\kappa \exp(i \theta) = \kappa \cos \theta + i \kappa \sin \theta$
of `hasimotoWave`. -/
theorem hasimotoWave_eq_cos_add_I_sin (κ θ : ℝ → ℝ → ℝ) (s t : ℝ) :
    hasimotoWave κ θ s t =
      ((κ s t * Real.cos (θ s t) : ℝ) : ℂ) +
        Complex.I * ((κ s t * Real.sin (θ s t) : ℝ) : ℂ) := by
  rw [hasimotoWave_def, mul_comm Complex.I (θ s t : ℂ), Complex.exp_mul_I]
  push_cast [Complex.ofReal_cos, Complex.ofReal_sin]; ring

/-- The helical plane-wave solution $\psi(s, t) = \kappa \exp(i(\tau s + \omega t))$ with
dispersion frequency $\omega = -\tau^2 + \frac{\mathrm{sign}}{2} (\kappa^2 + a)$ satisfies
`IsCubicNLS sign (fun _ ↦ a)`. -/
theorem helixWave_isCubicNLS (sign a κ τ : ℝ) :
    IsCubicNLS sign (fun _ ↦ a) (fun s t ↦
      (κ : ℂ) * Complex.exp
        (Complex.I * ((τ * s + (-τ ^ 2 + sign * (κ ^ 2 + a) / 2) * t : ℝ) : ℂ))) := by
  let ω : ℝ := -τ ^ 2 + sign * (κ ^ 2 + a) / 2
  let ψ : ℝ → ℝ → ℂ := fun s t ↦ (κ : ℂ) * Complex.exp (Complex.I * ((τ * s + ω * t : ℝ) : ℂ))
  have hd_t : ∀ s t, HasDerivAt (ψ s) (Complex.I * (ω : ℂ) * ψ s t) t := fun s t ↦ by
    have hre : HasDerivAt (fun u : ℝ ↦ τ * s + ω * u) ω t := by
      simpa using ((hasDerivAt_id' t).const_mul ω).const_add (τ * s)
    refine (((hasDerivAt_ofReal_complex hre).const_mul Complex.I).cexp.const_mul
      (κ : ℂ)).congr_deriv ?_
    simp only [ψ]; ring
  have hd_s : ∀ s t, HasDerivAt (fun u ↦ ψ u t) (Complex.I * (τ : ℂ) * ψ s t) s := fun s t ↦ by
    have hre : HasDerivAt (fun u : ℝ ↦ τ * u + ω * t) τ s := by
      simpa using ((hasDerivAt_id' s).const_mul τ).add_const (ω * t)
    refine (((hasDerivAt_ofReal_complex hre).const_mul Complex.I).cexp.const_mul
      (κ : ℂ)).congr_deriv ?_
    simp only [ψ]; ring
  have hd_ss : ∀ s t, HasDerivAt (fun u ↦ deriv (fun v ↦ ψ v t) u)
      (-(τ : ℂ) ^ 2 * ψ s t) s := fun s t ↦ by
    have heq : (fun u ↦ deriv (fun v ↦ ψ v t) u) = fun u ↦ Complex.I * (τ : ℂ) * ψ u t :=
      funext fun u ↦ (hd_s u t).deriv
    rw [heq]
    refine ((hd_s s t).const_mul (Complex.I * (τ : ℂ))).congr_deriv ?_
    ring_nf; simp [Complex.I_sq]
  refine ⟨fun s t ↦ (hd_t s t).differentiableAt, fun s t ↦ (hd_s s t).differentiableAt,
    fun s t ↦ (hd_ss s t).differentiableAt, fun s t ↦ ?_⟩
  rw [(hd_t s t).deriv, (hd_ss s t).deriv]
  have hnorm : ‖ψ s t‖ ^ 2 = κ ^ 2 := by
    simp only [ψ, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal,
      mul_one, sq_abs]
  rw [hnorm]; simp only [ω]
  change Complex.I * (((-τ ^ 2 + sign * (κ ^ 2 + a) / 2 : ℝ) : ℂ)) * ψ s t =
    Complex.I * (-(τ : ℂ) ^ 2 * ψ s t) + ((sign : ℂ) * Complex.I / 2) * ψ s t *
      ((κ ^ 2 : ℝ) + (a : ℂ))
  push_cast; ring

/-! ### Euclidean parallel-frame Hasimoto transformation and `VortexFilament` bridge -/

private lemma euclidFrame_mem_specialOrthogonalGroup {T e₁ e₂ : Fin 3 → ℝ}
    (hT : T ⬝ᵥ T = 1) (he₁ : e₁ ⬝ᵥ e₁ = 1) (he₂ : e₂ ⬝ᵥ e₂ = 1)
    (hTe₁ : T ⬝ᵥ e₁ = 0) (hTe₂ : T ⬝ᵥ e₂ = 0) (he₁₂ : e₁ ⬝ᵥ e₂ = 0)
    (hdet : euclidTripleProduct T e₁ e₂ = 1) :
    Matrix.of ![T, e₁, e₂] ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_fin3_iff]
  refine ⟨?_, by rw [← euclidTripleProduct_eq_det]; exact hdet⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_three] <;>
    simp only [Matrix.vec3_dotProduct] at hT he₁ he₂ hTe₁ hTe₂ he₁₂ <;>
    norm_num <;> linarith

private lemma euclidCross_frame_right {T e₁ e₂ : Fin 3 → ℝ}
    (hT : T ⬝ᵥ T = 1) (he₁ : e₁ ⬝ᵥ e₁ = 1) (he₂ : e₂ ⬝ᵥ e₂ = 1)
    (hTe₁ : T ⬝ᵥ e₁ = 0) (hTe₂ : T ⬝ᵥ e₂ = 0) (he₁₂ : e₁ ⬝ᵥ e₂ = 0)
    (hdet : euclidTripleProduct T e₁ e₂ = 1) :
    T ⨯₃ e₁ = e₂ ∧ T ⨯₃ e₂ = -e₁ ∧ e₁ ⨯₃ e₂ = T := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![T, e₁, e₂]
  have hM := euclidFrame_mem_specialOrthogonalGroup hT he₁ he₂ hTe₁ hTe₂ he₁₂ hdet
  have h0 : (![1, 0, 0] : Fin 3 → ℝ) ᵥ* M = T := by
    ext j; simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have h1 : (![0, 1, 0] : Fin 3 → ℝ) ᵥ* M = e₁ := by
    ext j; simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have h2 : (![0, 0, 1] : Fin 3 → ℝ) ᵥ* M = e₂ := by
    ext j; simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h0, ← h1, crossProduct_vecMul_of_mem_specialOrthogonalGroup hM]
    have hc : (![1, 0, 0] : Fin 3 → ℝ) ⨯₃ ![0, 1, 0] = ![0, 0, 1] := by
      ext j; fin_cases j <;> simp [cross_apply]
    rw [hc, h2]
  · rw [← h0, ← h2, crossProduct_vecMul_of_mem_specialOrthogonalGroup hM]
    have hc : (![1, 0, 0] : Fin 3 → ℝ) ⨯₃ ![0, 0, 1] = -![0, 1, 0] := by
      ext j; fin_cases j <;> simp [cross_apply]
    rw [hc, Matrix.neg_vecMul, h1]
  · rw [← h1, ← h2, crossProduct_vecMul_of_mem_specialOrthogonalGroup hM]
    have hc : (![0, 1, 0] : Fin 3 → ℝ) ⨯₃ ![0, 0, 1] = ![1, 0, 0] := by
      ext j; fin_cases j <;> simp [cross_apply]
    rw [hc, h0]

private lemma euclid_frame_basis {T e₁ e₂ : Fin 3 → ℝ}
    (hT : T ⬝ᵥ T = 1) (he₁ : e₁ ⬝ᵥ e₁ = 1) (he₂ : e₂ ⬝ᵥ e₂ = 1)
    (hTe₁ : T ⬝ᵥ e₁ = 0) (hTe₂ : T ⬝ᵥ e₂ = 0) (he₁₂ : e₁ ⬝ᵥ e₂ = 0)
    (hdet : euclidTripleProduct T e₁ e₂ = 1) (v : Fin 3 → ℝ) :
    v = (v ⬝ᵥ T) • T + (v ⬝ᵥ e₁) • e₁ + (v ⬝ᵥ e₂) • e₂ := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![T, e₁, e₂]
  have hM := euclidFrame_mem_specialOrthogonalGroup hT he₁ he₂ hTe₁ hTe₂ he₁₂ hdet
  have hMT : Mᵀ * M = 1 := ((mem_specialOrthogonalGroup_fin3_iff_transpose_mul M).mp hM).1
  have hmv : v ᵥ* (Mᵀ * M) = v := by rw [hMT, Matrix.vecMul_one]
  rw [← Matrix.vecMul_vecMul] at hmv
  ext j
  have hj := congr_fun hmv j
  simp only [M, Matrix.vecMul, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_three] at hj
  have h0 : (![T, e₁, e₂] : Fin 3 → Fin 3 → ℝ) 0 = T := rfl
  have h1 : (![T, e₁, e₂] : Fin 3 → Fin 3 → ℝ) 1 = e₁ := rfl
  have h2 : (![T, e₁, e₂] : Fin 3 → Fin 3 → ℝ) 2 = e₂ := rfl
  rw [h0, h1, h2] at hj
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.vec3_dotProduct]
  linarith

/-- Every right-handed Euclidean orthonormal frame $(T, e_1, e_2)$ induces a canonical
`VortexFilament.IsOrientedOrthonormalFrame` via $N = e_1 + i e_2$. -/
theorem isOrientedOrthonormalFrame_of_euclidFrame {T e₁ e₂ : Fin 3 → ℝ}
    (hT : T ⬝ᵥ T = 1) (he₁ : e₁ ⬝ᵥ e₁ = 1) (he₂ : e₂ ⬝ᵥ e₂ = 1)
    (hTe₁ : T ⬝ᵥ e₁ = 0) (hTe₂ : T ⬝ᵥ e₂ = 0) (he₁₂ : e₁ ⬝ᵥ e₂ = 0)
    (hdet : euclidTripleProduct T e₁ e₂ = 1) :
    VortexFilament.IsOrientedOrthonormalFrame T
      (VortexFilament.ofRealVec e₁ + Complex.I • VortexFilament.ofRealVec e₂) := by
  have hc := euclidCross_frame_right hT he₁ he₂ hTe₁ hTe₂ he₁₂ hdet
  have hre : VortexFilament.reVec
      (VortexFilament.ofRealVec e₁ + Complex.I • VortexFilament.ofRealVec e₂) = e₁ := by
    ext i; simp [VortexFilament.reVec_apply, VortexFilament.ofRealVec_apply]
  have him : VortexFilament.imVec
      (VortexFilament.ofRealVec e₁ + Complex.I • VortexFilament.ofRealVec e₂) = e₂ := by
    ext i; simp [VortexFilament.imVec_apply, VortexFilament.ofRealVec_apply]
  rw [VortexFilament.isOrientedOrthonormalFrame_iff, VortexFilament.isOrthonormalFrame_iff,
    hre, him]
  exact ⟨⟨hT, he₁, he₂, hTe₁, hTe₂, he₁₂⟩, hc.1, hc.2.1⟩

/-- Every Euclidean parallel-transport frame $(T, e_1, e_2)$ satisfies the upstream spatial
Hasimoto system `VortexFilament.SatisfiesHasimotoSpaceSystem` with $\psi = \alpha + i \beta$ and
$N = e_1 + i e_2$. -/
theorem satisfiesHasimotoSpaceSystem_of_parallelFrame
    {T e₁ e₂ : ℝ → Fin 3 → ℝ} {α β : ℝ → ℝ} {s : ℝ}
    (hTs : HasDerivAt T (α s • e₁ s + β s • e₂ s) s)
    (he₁s : HasDerivAt e₁ (-(α s) • T s) s)
    (he₂s : HasDerivAt e₂ (-(β s) • T s) s) :
    VortexFilament.SatisfiesHasimotoSpaceSystem
      (fun u ↦ (α u : ℂ) + Complex.I * (β u : ℂ)) T
      (fun u ↦ VortexFilament.ofRealVec (e₁ u) + Complex.I • VortexFilament.ofRealVec (e₂ u))
      s := by
  rw [VortexFilament.satisfiesHasimotoSpaceSystem_iff]
  refine ⟨hTs.congr_deriv ?_, ?_⟩
  · ext i
    simp [VortexFilament.tangentSpaceRHS_def, VortexFilament.reVec_apply,
      VortexFilament.ofRealVec_apply]
  · rw [hasDerivAt_pi] at he₁s he₂s ⊢
    intro i
    refine ((hasDerivAt_complex_of_re_im (he₁s i) (he₂s i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp [VortexFilament.ofRealVec_apply])).congr_deriv ?_
    simp [VortexFilament.normalSpaceRHS_def, VortexFilament.ofRealVec_apply]; ring

private lemma hasimoto_signed_core {σ : ℝ} (hσ : σ ^ 2 = 1)
    (B : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (C : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hB_comm : ∀ u v, B u v = B v u)
    (hB_add : ∀ u v w, B (u + v) w = B u w + B v w)
    (hB_sub : ∀ u v w, B (u - v) w = B u w - B v w)
    (hB_smul : ∀ c u v, B (c • u) v = c * B u v)
    (hB_deriv : ∀ {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ},
      HasDerivAt u u' t → HasDerivAt v v' t →
      HasDerivAt (fun τ ↦ B (u τ) (v τ)) (B u' (v t) + B (u t) v') t)
    (hC_add : ∀ u v w, C u (v + w) = C u v + C u w)
    (hC_smul : ∀ u (c : ℝ) v, C u (c • v) = c • C u v)
    (hC_self : ∀ u, C u u = 0)
    {T e₁ e₂ : ℝ → ℝ → Fin 3 → ℝ} {α β γ : ℝ → ℝ → ℝ} {A : ℝ → ℝ}
    (hT_dt : ∀ s t, DifferentiableAt ℝ (T s) t)
    (hT_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ T u t) s)
    (hTpde : ∀ s t, deriv (T s) t = C (T s t) (deriv (fun u ↦ deriv (fun v ↦ T v t) u) s))
    (he₁ : ∀ s t, B (e₁ s t) (e₁ s t) = σ)
    (he₂ : ∀ s t, B (e₂ s t) (e₂ s t) = σ)
    (hTe₁ : ∀ s t, B (T s t) (e₁ s t) = 0)
    (hTe₂ : ∀ s t, B (T s t) (e₂ s t) = 0)
    (he₁₂ : ∀ s t, B (e₁ s t) (e₂ s t) = 0)
    (hcross1 : ∀ s t, C (T s t) (e₁ s t) = σ • e₂ s t)
    (hcross2 : ∀ s t, C (T s t) (e₂ s t) = -(σ • e₁ s t))
    (hbasis : ∀ s t (v : Fin 3 → ℝ),
      v = B v (T s t) • T s t + (σ * B v (e₁ s t)) • e₁ s t + (σ * B v (e₂ s t)) • e₂ s t)
    (he₁_dt : ∀ s t, DifferentiableAt ℝ (e₁ s) t)
    (he₂_dt : ∀ s t, DifferentiableAt ℝ (e₂ s) t)
    (he₁_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ e₁ u t) s)
    (he₂_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ e₂ u t) s)
    (hα_dt : ∀ s t, DifferentiableAt ℝ (α s) t)
    (hβ_dt : ∀ s t, DifferentiableAt ℝ (β s) t)
    (hα_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ α u t) s)
    (hβ_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ β u t) s)
    (hα_dss : ∀ s t, DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ α v t) u) s)
    (hβ_dss : ∀ s t, DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ β v t) u) s)
    (hγ_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ γ u t) s)
    (hTs : ∀ s t, deriv (fun u ↦ T u t) s = α s t • e₁ s t + β s t • e₂ s t)
    (he₁s : ∀ s t, deriv (fun u ↦ e₁ u t) s = -(σ * α s t) • T s t)
    (he₂s : ∀ s t, deriv (fun u ↦ e₂ u t) s = -(σ * β s t) • T s t)
    (hcommT : ∀ s t, deriv (fun τ ↦ deriv (fun u ↦ T u τ) s) t =
      deriv (fun u ↦ deriv (T u) t) s)
    (hcomme₁ : ∀ s t, deriv (fun τ ↦ deriv (fun u ↦ e₁ u τ) s) t =
      deriv (fun u ↦ deriv (e₁ u) t) s)
    (hγ_def : ∀ s t, γ s t = σ * B (deriv (e₁ s) t) (e₂ s t))
    (hA : ∀ t, γ 0 t = -(α 0 t ^ 2 + β 0 t ^ 2 + A t) / 2) :
    IsCubicNLS σ A (fun s t ↦ (α s t : ℂ) + (σ : ℂ) * Complex.I * (β s t : ℂ)) := by
  have hσ3 : σ ^ 3 = σ := by
    calc σ ^ 3 = σ * σ ^ 2 := by ring
      _ = σ := by rw [hσ, mul_one]
  have hσ4 : σ ^ 4 = 1 := by
    calc σ ^ 4 = (σ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hσ, one_pow]
  have hTss : ∀ s t, deriv (fun u ↦ deriv (fun v ↦ T v t) u) s =
      -(σ * ((α s t) ^ 2 + (β s t) ^ 2)) • T s t +
        deriv (fun u ↦ α u t) s • e₁ s t + deriv (fun u ↦ β u t) s • e₂ s t := fun s t ↦ by
    have heq : (fun u ↦ deriv (fun v ↦ T v t) u) =
        fun u ↦ α u t • e₁ u t + β u t • e₂ u t := funext fun u ↦ hTs u t
    rw [heq]
    have hder := (((hα_ds s t).hasDerivAt.smul (he₁_ds s t).hasDerivAt).add
      ((hβ_ds s t).hasDerivAt.smul (he₂_ds s t).hasDerivAt)).deriv
    change deriv (fun u ↦ α u t • e₁ u t + β u t • e₂ u t) s = _ at hder
    rw [hder, he₁s s t, he₂s s t]
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hTt : ∀ s t, deriv (T s) t =
      -(σ * deriv (fun u ↦ β u t) s) • e₁ s t +
        (σ * deriv (fun u ↦ α u t) s) • e₂ s t := fun s t ↦ by
    rw [hTpde s t, hTss s t]
    simp only [hC_add, hC_smul, hC_self, smul_zero, zero_add, hcross1 s t, hcross2 s t]
    ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  have he₁t : ∀ s t, deriv (e₁ s) t =
      deriv (fun u ↦ β u t) s • T s t + γ s t • e₂ s t := fun s t ↦ by
    have hd_e₁e₁ : B (deriv (e₁ s) t) (e₁ s t) = 0 := by
      have h0 : deriv (fun τ ↦ B (e₁ s τ) (e₁ s τ)) t = 0 := by simp only [he₁, deriv_const]
      rw [(hB_deriv (he₁_dt s t).hasDerivAt (he₁_dt s t).hasDerivAt).deriv,
        hB_comm (e₁ s t) (deriv (e₁ s) t)] at h0
      linarith
    have hd_e₁T : B (deriv (e₁ s) t) (T s t) = deriv (fun u ↦ β u t) s := by
      have h0 : deriv (fun τ ↦ B (T s τ) (e₁ s τ)) t = 0 := by simp only [hTe₁, deriv_const]
      rw [(hB_deriv (hT_dt s t).hasDerivAt (he₁_dt s t).hasDerivAt).deriv, hTt s t, hB_add,
        hB_smul, hB_smul, he₁ s t, hB_comm (e₂ s t) (e₁ s t), he₁₂ s t, hB_comm (T s t)] at h0
      rw [show -(σ * deriv (fun u ↦ β u t) s) * σ =
        -(σ ^ 2 * deriv (fun u ↦ β u t) s) by ring, hσ] at h0
      linarith
    have hd_e₁e₂ : B (deriv (e₁ s) t) (e₂ s t) = σ * γ s t := by
      rw [hγ_def s t, ← mul_assoc, ← sq, hσ, one_mul]
    rw [hbasis s t (deriv (e₁ s) t), hd_e₁T, hd_e₁e₁, hd_e₁e₂, mul_zero, zero_smul, add_zero,
      ← mul_assoc, ← sq, hσ, one_mul]
  have he₂t : ∀ s t, deriv (e₂ s) t =
      -(deriv (fun u ↦ α u t) s) • T s t - γ s t • e₁ s t := fun s t ↦ by
    have hd_e₂e₂ : B (deriv (e₂ s) t) (e₂ s t) = 0 := by
      have h0 : deriv (fun τ ↦ B (e₂ s τ) (e₂ s τ)) t = 0 := by simp only [he₂, deriv_const]
      rw [(hB_deriv (he₂_dt s t).hasDerivAt (he₂_dt s t).hasDerivAt).deriv,
        hB_comm (e₂ s t) (deriv (e₂ s) t)] at h0
      linarith
    have hd_e₂T : B (deriv (e₂ s) t) (T s t) = -deriv (fun u ↦ α u t) s := by
      have h0 : deriv (fun τ ↦ B (T s τ) (e₂ s τ)) t = 0 := by simp only [hTe₂, deriv_const]
      rw [(hB_deriv (hT_dt s t).hasDerivAt (he₂_dt s t).hasDerivAt).deriv, hTt s t, hB_add,
        hB_smul, hB_smul, he₁₂ s t, he₂ s t, hB_comm (T s t)] at h0
      rw [show σ * deriv (fun u ↦ α u t) s * σ = σ ^ 2 * deriv (fun u ↦ α u t) s by ring,
        hσ] at h0
      linarith
    have hd_e₂e₁ : B (deriv (e₂ s) t) (e₁ s t) = -(σ * γ s t) := by
      have h0 : deriv (fun τ ↦ B (e₁ s τ) (e₂ s τ)) t = 0 := by simp only [he₁₂, deriv_const]
      rw [(hB_deriv (he₁_dt s t).hasDerivAt (he₂_dt s t).hasDerivAt).deriv,
        hB_comm (e₁ s t)] at h0
      have h1 : B (deriv (e₁ s) t) (e₂ s t) = σ * γ s t := by
        rw [hγ_def s t, ← mul_assoc, ← sq, hσ, one_mul]
      linarith
    rw [hbasis s t (deriv (e₂ s) t), hd_e₂T, hd_e₂e₁, hd_e₂e₂, mul_zero, zero_smul, add_zero]
    ext j
    have hmul : σ * -(σ * γ s t) = -γ s t := by
      calc σ * -(σ * γ s t) = -(σ ^ 2 * γ s t) := by ring
        _ = -γ s t := by rw [hσ, one_mul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hmul]
    ring
  have hγs : ∀ s t, deriv (fun u ↦ γ u t) s =
      -(α s t * deriv (fun u ↦ α u t) s + β s t * deriv (fun u ↦ β u t) s) := fun s t ↦ by
    have hL : deriv (fun τ ↦ deriv (fun u ↦ e₁ u τ) s) t =
        -(σ * deriv (α s) t) • T s t - (σ * α s t) • deriv (T s) t := by
      have heq : (fun τ ↦ deriv (fun u ↦ e₁ u τ) s) = fun τ ↦ -(σ * α s τ) • T s τ :=
        funext fun τ ↦ he₁s s τ
      rw [heq]
      have hder := (((hα_dt s t).hasDerivAt.const_mul σ).neg.smul (hT_dt s t).hasDerivAt).deriv
      change deriv (fun τ ↦ -(σ * α s τ) • T s τ) t = _ at hder
      rw [hder]; ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hR : deriv (fun u ↦ deriv (e₁ u) t) s =
        deriv (fun u ↦ deriv (fun v ↦ β v t) u) s • T s t +
          deriv (fun u ↦ β u t) s • deriv (fun u ↦ T u t) s +
          deriv (fun u ↦ γ u t) s • e₂ s t + γ s t • deriv (fun u ↦ e₂ u t) s := by
      have heq : (fun u ↦ deriv (e₁ u) t) =
          fun u ↦ deriv (fun v ↦ β v t) u • T u t + γ u t • e₂ u t := funext fun u ↦ he₁t u t
      rw [heq]
      have hder := (((hβ_dss s t).hasDerivAt.smul (hT_ds s t).hasDerivAt).add
        ((hγ_ds s t).hasDerivAt.smul (he₂_ds s t).hasDerivAt)).deriv
      change deriv (fun u ↦ deriv (fun v ↦ β v t) u • T u t + γ u t • e₂ u t) s = _ at hder
      rw [hder]; ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hEq := hcomme₁ s t
    rw [hL, hR, hTt s t, hTs s t, he₂s s t] at hEq
    have hdot := congr_arg (B · (e₂ s t)) hEq
    simp only [hB_add, hB_sub, hB_smul, hTe₂ s t, he₁₂ s t, he₂ s t, mul_zero, add_zero, zero_add,
      zero_sub] at hdot
    have hdot' := congr_arg (σ * ·) hdot
    ring_nf at hdot'
    simp only [hσ, hσ4, one_mul] at hdot'
    linarith
  have hγ_formula : ∀ s t, γ s t = -(α s t ^ 2 + β s t ^ 2 + A t) / 2 := fun s t ↦ by
    let f : ℝ → ℝ := fun u ↦ γ u t + (α u t ^ 2 + β u t ^ 2 + A t) / 2
    have hds : ∀ u, HasDerivAt f
        (deriv (fun v ↦ γ v t) u +
          (2 * α u t * deriv (fun v ↦ α v t) u +
            2 * β u t * deriv (fun v ↦ β v t) u) / 2) u := fun u ↦ by
      have hdα := ((hα_ds u t).hasDerivAt.mul (hα_ds u t).hasDerivAt).congr_deriv
        (by ring : deriv (fun v ↦ α v t) u * α u t + α u t * deriv (fun v ↦ α v t) u =
          2 * α u t * deriv (fun v ↦ α v t) u)
      have hdβ := ((hβ_ds u t).hasDerivAt.mul (hβ_ds u t).hasDerivAt).congr_deriv
        (by ring : deriv (fun v ↦ β v t) u * β u t + β u t * deriv (fun v ↦ β v t) u =
          2 * β u t * deriv (fun v ↦ β v t) u)
      exact ((hγ_ds u t).hasDerivAt.add (((hdα.add hdβ).add_const (A t)).div_const 2)
        ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by simp [f]; ring)
    have hf_diff : Differentiable ℝ f := fun u ↦ (hds u).differentiableAt
    have hf_deriv : ∀ u, deriv f u = 0 := fun u ↦ by rw [(hds u).deriv, hγs u t]; ring
    have hfs : f s = 0 :=
      (is_const_of_deriv_eq_zero hf_diff hf_deriv s 0).trans (by simp [f, hA t]; ring)
    simp only [f] at hfs; linarith
  have hαβ_eq : ∀ s t,
      deriv (α s) t = -(σ * deriv (fun u ↦ deriv (fun v ↦ β v t) u) s) + β s t * γ s t ∧
      deriv (β s) t = σ * deriv (fun u ↦ deriv (fun v ↦ α v t) u) s - α s t * γ s t :=
    fun s t ↦ by
    have hL : deriv (fun τ ↦ deriv (fun u ↦ T u τ) s) t =
        deriv (α s) t • e₁ s t + α s t • deriv (e₁ s) t +
          (deriv (β s) t • e₂ s t + β s t • deriv (e₂ s) t) := by
      have heq : (fun τ ↦ deriv (fun u ↦ T u τ) s) =
          fun τ ↦ α s τ • e₁ s τ + β s τ • e₂ s τ := funext fun τ ↦ hTs s τ
      rw [heq]
      have hder := (((hα_dt s t).hasDerivAt.smul (he₁_dt s t).hasDerivAt).add
        ((hβ_dt s t).hasDerivAt.smul (he₂_dt s t).hasDerivAt)).deriv
      change deriv (fun τ ↦ α s τ • e₁ s τ + β s τ • e₂ s τ) t = _ at hder
      rw [hder]; ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hR : deriv (fun u ↦ deriv (T u) t) s =
        -(σ * deriv (fun u ↦ deriv (fun v ↦ β v t) u) s) • e₁ s t +
          -(σ * deriv (fun u ↦ β u t) s) • deriv (fun u ↦ e₁ u t) s +
          ((σ * deriv (fun u ↦ deriv (fun v ↦ α v t) u) s) • e₂ s t +
            (σ * deriv (fun u ↦ α u t) s) • deriv (fun u ↦ e₂ u t) s) := by
      have heq : (fun u ↦ deriv (T u) t) =
          fun u ↦ -(σ * deriv (fun v ↦ β v t) u) • e₁ u t +
            (σ * deriv (fun v ↦ α v t) u) • e₂ u t := funext fun u ↦ hTt u t
      rw [heq]
      have hder := (((((hβ_dss s t).hasDerivAt.const_mul σ).neg).smul
        (he₁_ds s t).hasDerivAt).add
        ((((hα_dss s t).hasDerivAt.const_mul σ)).smul (he₂_ds s t).hasDerivAt)).deriv
      change deriv (fun u ↦ -(σ * deriv (fun v ↦ β v t) u) • e₁ u t +
        (σ * deriv (fun v ↦ α v t) u) • e₂ u t) s = _ at hder
      rw [hder]; ext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hEq := hcommT s t
    rw [hL, hR, he₁t s t, he₂t s t, he₁s s t, he₂s s t] at hEq
    refine ⟨?_, ?_⟩
    · have hdot := congr_arg (B · (e₁ s t)) hEq
      simp only [hB_add, hB_sub, hB_smul, hTe₁ s t, he₁ s t, he₁₂ s t, hB_comm (e₂ s t) (e₁ s t),
        mul_zero, add_zero, zero_add] at hdot
      have hdot' := congr_arg (σ * ·) hdot
      ring_nf at hdot'
      simp only [hσ, hσ3, one_mul] at hdot'
      linarith
    · have hdot := congr_arg (B · (e₂ s t)) hEq
      simp only [hB_add, hB_sub, hB_smul, hTe₂ s t, he₁₂ s t, he₂ s t, mul_zero, add_zero, zero_add,
        sub_zero] at hdot
      have hdot' := congr_arg (σ * ·) hdot
      ring_nf at hdot'
      simp only [hσ, hσ3, one_mul] at hdot'
      linarith
  have hd_t : ∀ s t, HasDerivAt (fun τ ↦ (α s τ : ℂ) + (σ : ℂ) * Complex.I * (β s τ : ℂ))
      (((deriv (α s) t : ℝ) : ℂ) + (σ : ℂ) * Complex.I * ((deriv (β s) t : ℝ) : ℂ)) t :=
    fun s t ↦ (hasDerivAt_ofReal_complex (hα_dt s t).hasDerivAt).add
      ((hasDerivAt_ofReal_complex (hβ_dt s t).hasDerivAt).const_mul ((σ : ℂ) * Complex.I))
  have hd_s : ∀ s t, HasDerivAt (fun v ↦ (α v t : ℂ) + (σ : ℂ) * Complex.I * (β v t : ℂ))
      (((deriv (fun v ↦ α v t) s : ℝ) : ℂ) +
        (σ : ℂ) * Complex.I * ((deriv (fun v ↦ β v t) s : ℝ) : ℂ)) s :=
    fun s t ↦ (hasDerivAt_ofReal_complex (hα_ds s t).hasDerivAt).add
      ((hasDerivAt_ofReal_complex (hβ_ds s t).hasDerivAt).const_mul ((σ : ℂ) * Complex.I))
  have heq_s : ∀ t,
      (fun u ↦ deriv (fun v ↦ (α v t : ℂ) + (σ : ℂ) * Complex.I * (β v t : ℂ)) u) =
      fun u ↦ ((deriv (fun v ↦ α v t) u : ℝ) : ℂ) +
        (σ : ℂ) * Complex.I * ((deriv (fun v ↦ β v t) u : ℝ) : ℂ) :=
    fun t ↦ funext fun u ↦ (hd_s u t).deriv
  have hd_ss : ∀ s t, HasDerivAt
      (fun u ↦ deriv (fun v ↦ (α v t : ℂ) + (σ : ℂ) * Complex.I * (β v t : ℂ)) u)
      (((deriv (fun u ↦ deriv (fun v ↦ α v t) u) s : ℝ) : ℂ) +
        (σ : ℂ) * Complex.I * ((deriv (fun u ↦ deriv (fun v ↦ β v t) u) s : ℝ) : ℂ)) s :=
    fun s t ↦ by
    rw [heq_s t]
    exact (hasDerivAt_ofReal_complex (hα_dss s t).hasDerivAt).add
      ((hasDerivAt_ofReal_complex (hβ_dss s t).hasDerivAt).const_mul ((σ : ℂ) * Complex.I))
  refine ⟨fun s t ↦ (hd_t s t).differentiableAt, fun s t ↦ (hd_s s t).differentiableAt,
    fun s t ↦ (hd_ss s t).differentiableAt, fun s t ↦ ?_⟩
  have hnorm : ‖(α s t : ℂ) + (σ : ℂ) * Complex.I * (β s t : ℂ)‖ ^ 2 =
      α s t ^ 2 + β s t ^ 2 := by
    have hz : (α s t : ℂ) + (σ : ℂ) * Complex.I * (β s t : ℂ) = ⟨α s t, σ * β s t⟩ := by
      apply Complex.ext <;> simp
    rw [hz, Complex.sq_norm, Complex.normSq_apply]
    calc α s t * α s t + σ * β s t * (σ * β s t) = α s t ^ 2 + σ ^ 2 * β s t ^ 2 := by ring
      _ = α s t ^ 2 + β s t ^ 2 := by rw [hσ, one_mul]
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  rw [(hd_t s t).deriv, (hd_ss s t).deriv, hnorm, (hαβ_eq s t).1, (hαβ_eq s t).2,
    hγ_formula s t]
  push_cast; ring_nf; simp only [Complex.I_sq, hσc]; ring

/-- **Hasimoto transformation (Euclidean parallel frame)**: Given a smooth right-handed
parallel-transport orthonormal frame $(T, e_1, e_2)$ solving `IsEuclideanSME T` with
$\partial_s T = \alpha e_1 + \beta e_2$, $\partial_s e_1 = -\alpha T$,
$\partial_s e_2 = -\beta T$, and normal-plane time-rotation rate
$\gamma = (\partial_t e_1) \cdot e_2$ anchored by
$\gamma(0, t) = -(\alpha(0, t)^2 + \beta(0, t)^2 + A(t)) / 2$, the complex filament wave
$\psi(s, t) = \alpha(s, t) + i \beta(s, t)$ solves the focusing cubic NLS (`sign = 1`) with
gauge function $A(t)$. -/
theorem hasimoto_euclidean {T e₁ e₂ : ℝ → ℝ → Fin 3 → ℝ} {α β γ : ℝ → ℝ → ℝ} {A : ℝ → ℝ}
    (hSME : IsEuclideanSME T)
    (hT : ∀ s t, T s t ⬝ᵥ T s t = 1)
    (he₁ : ∀ s t, e₁ s t ⬝ᵥ e₁ s t = 1)
    (he₂ : ∀ s t, e₂ s t ⬝ᵥ e₂ s t = 1)
    (hTe₁ : ∀ s t, T s t ⬝ᵥ e₁ s t = 0)
    (hTe₂ : ∀ s t, T s t ⬝ᵥ e₂ s t = 0)
    (he₁₂ : ∀ s t, e₁ s t ⬝ᵥ e₂ s t = 0)
    (hdet : ∀ s t, euclidTripleProduct (T s t) (e₁ s t) (e₂ s t) = 1)
    (he₁_dt : ∀ s t, DifferentiableAt ℝ (e₁ s) t)
    (he₂_dt : ∀ s t, DifferentiableAt ℝ (e₂ s) t)
    (he₁_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ e₁ u t) s)
    (he₂_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ e₂ u t) s)
    (hα_dt : ∀ s t, DifferentiableAt ℝ (α s) t)
    (hβ_dt : ∀ s t, DifferentiableAt ℝ (β s) t)
    (hα_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ α u t) s)
    (hβ_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ β u t) s)
    (hα_dss : ∀ s t, DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ α v t) u) s)
    (hβ_dss : ∀ s t, DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ β v t) u) s)
    (hγ_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ γ u t) s)
    (hTs : ∀ s t, deriv (fun u ↦ T u t) s = α s t • e₁ s t + β s t • e₂ s t)
    (he₁s : ∀ s t, deriv (fun u ↦ e₁ u t) s = -(α s t) • T s t)
    (he₂s : ∀ s t, deriv (fun u ↦ e₂ u t) s = -(β s t) • T s t)
    (hcommT : ∀ s t, deriv (fun τ ↦ deriv (fun u ↦ T u τ) s) t =
      deriv (fun u ↦ deriv (T u) t) s)
    (hcomme₁ : ∀ s t, deriv (fun τ ↦ deriv (fun u ↦ e₁ u τ) s) t =
      deriv (fun u ↦ deriv (e₁ u) t) s)
    (hγ_def : ∀ s t, γ s t = deriv (e₁ s) t ⬝ᵥ e₂ s t)
    (hA : ∀ t, γ 0 t = -(α 0 t ^ 2 + β 0 t ^ 2 + A t) / 2) :
    IsCubicNLS 1 A (fun s t ↦ (α s t : ℂ) + Complex.I * (β s t : ℂ)) := by
  rcases (isEuclideanSME_def T).mp hSME with ⟨hT_dt, hT_ds, _, hTpde⟩
  have hcore := hasimoto_signed_core (σ := 1) (by norm_num) dotProduct (fun u v ↦ u ⨯₃ v)
    dotProduct_comm add_dotProduct sub_dotProduct smul_dotProduct
    hasDerivAt_dotProduct_fin3 (fun u v w ↦ map_add (crossProduct u) v w)
      (fun u c v ↦ map_smul (crossProduct u) c v) cross_self hT_dt hT_ds hTpde
    he₁ he₂ hTe₁ hTe₂ he₁₂
    (fun s t ↦ by
      simpa using (euclidCross_frame_right (hT s t) (he₁ s t) (he₂ s t) (hTe₁ s t) (hTe₂ s t)
        (he₁₂ s t) (hdet s t)).1)
    (fun s t ↦ by
      simpa using (euclidCross_frame_right (hT s t) (he₁ s t) (he₂ s t) (hTe₁ s t) (hTe₂ s t)
        (he₁₂ s t) (hdet s t)).2.1)
    (fun s t v ↦ by
      simpa using euclid_frame_basis (hT s t) (he₁ s t) (he₂ s t) (hTe₁ s t) (hTe₂ s t)
        (he₁₂ s t) (hdet s t) v)
    he₁_dt he₂_dt he₁_ds he₂_ds hα_dt hβ_dt hα_ds hβ_ds hα_dss hβ_dss hγ_ds hTs
    (fun s t ↦ by simpa using he₁s s t) (fun s t ↦ by simpa using he₂s s t)
    hcommT hcomme₁ (fun s t ↦ by simpa using hγ_def s t) hA
  have hfn : (fun s t ↦ (α s t : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (β s t : ℂ)) =
      fun s t ↦ (α s t : ℂ) + Complex.I * (β s t : ℂ) := by ext s t; simp
  exact hfn ▸ hcore

/-! ### Minkowski parallel-frame Hasimoto transformations in signature `(+1, -1, -1)` -/

private lemma minkowskiFrame_isSO12 {T e₁ e₂ : Fin 3 → ℝ}
    (hT : minkowskiDot T T = 1) (hT0 : 0 < T 0)
    (he₁ : minkowskiDot e₁ e₁ = -1) (he₂ : minkowskiDot e₂ e₂ = -1)
    (hTe₁ : minkowskiDot T e₁ = 0) (hTe₂ : minkowskiDot T e₂ = 0)
    (he₁₂ : minkowskiDot e₁ e₂ = 0) (hdet : minkowskiTripleProduct T e₁ e₂ = 1) :
    IsSO12 (Matrix.of ![T, e₁, e₂]) := by
  rw [isSO12_def]
  refine ⟨?_, by rw [← minkowskiTripleProduct_eq_det]; exact hdet, hT0⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [minkowskiMetric_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, Fin.sum_univ_three] <;>
    simp only [minkowskiDot_def] at hT he₁ he₂ hTe₁ hTe₂ he₁₂ <;>
    norm_num <;> linarith

private lemma minkowskiCross_frame_pos {T e₁ e₂ : Fin 3 → ℝ}
    (hT : minkowskiDot T T = 1) (hT0 : 0 < T 0)
    (he₁ : minkowskiDot e₁ e₁ = -1) (he₂ : minkowskiDot e₂ e₂ = -1)
    (hTe₁ : minkowskiDot T e₁ = 0) (hTe₂ : minkowskiDot T e₂ = 0)
    (he₁₂ : minkowskiDot e₁ e₂ = 0) (hdet : minkowskiTripleProduct T e₁ e₂ = 1) :
    minkowskiCross T e₁ = -e₂ ∧ minkowskiCross T e₂ = e₁ ∧ minkowskiCross e₁ e₂ = T := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![T, e₁, e₂]
  have hM := minkowskiFrame_isSO12 hT hT0 he₁ he₂ hTe₁ hTe₂ he₁₂ hdet
  have h0 : (![1, 0, 0] : Fin 3 → ℝ) ᵥ* M = T := by
    ext j; simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have h1 : (![0, 1, 0] : Fin 3 → ℝ) ᵥ* M = e₁ := by
    ext j; simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have h2 : (![0, 0, 1] : Fin 3 → ℝ) ᵥ* M = e₂ := by
    ext j; simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h0, ← h1, hM.minkowskiCross_vecMul]
    have hc : minkowskiCross (![1, 0, 0] : Fin 3 → ℝ) ![0, 1, 0] = -![0, 0, 1] := by
      ext j; fin_cases j <;> simp
    rw [hc, Matrix.neg_vecMul, h2]
  · rw [← h0, ← h2, hM.minkowskiCross_vecMul]
    have hc : minkowskiCross (![1, 0, 0] : Fin 3 → ℝ) ![0, 0, 1] = ![0, 1, 0] := by
      ext j; fin_cases j <;> simp
    rw [hc, h1]
  · rw [← h1, ← h2, hM.minkowskiCross_vecMul]
    have hc : minkowskiCross (![0, 1, 0] : Fin 3 → ℝ) ![0, 0, 1] = ![1, 0, 0] := by
      ext j; fin_cases j <;> simp
    rw [hc, h0]

private lemma minkowski_frame_basis {T e₁ e₂ : Fin 3 → ℝ}
    (hT : minkowskiDot T T = 1) (hT0 : 0 < T 0)
    (he₁ : minkowskiDot e₁ e₁ = -1) (he₂ : minkowskiDot e₂ e₂ = -1)
    (hTe₁ : minkowskiDot T e₁ = 0) (hTe₂ : minkowskiDot T e₂ = 0)
    (he₁₂ : minkowskiDot e₁ e₂ = 0) (hdet : minkowskiTripleProduct T e₁ e₂ = 1)
    (v : Fin 3 → ℝ) :
    v = minkowskiDot v T • T - minkowskiDot v e₁ • e₁ - minkowskiDot v e₂ • e₂ := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![T, e₁, e₂]
  have hM := minkowskiFrame_isSO12 hT hT0 he₁ he₂ hTe₁ hTe₂ he₁₂ hdet
  have hmv : v ᵥ* ((minkowskiMetric * Mᵀ * minkowskiMetric) * M) = v := by
    rw [hM.lorentzInv_mul, Matrix.vecMul_one]
  rw [← Matrix.vecMul_vecMul] at hmv
  ext j
  have hj := congr_fun hmv j
  simp only [M, minkowskiMetric_def, Matrix.vecMul, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_three] at hj
  norm_num at hj
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, minkowskiDot_def]
  linarith

/-- **Hasimoto transformation (Minkowski positively oriented `SO⁺(1,2)` frame)**: Given a smooth
pseudo-orthonormal frame $(T, e_1, e_2)$ in signature $(+1, -1, -1)$ solving `IsMinkowskiSME T`
with $T \circ_- T = 1$, $T_0 > 0$, $e_1 \circ_- e_1 = e_2 \circ_- e_2 = -1$,
$(T \wedge_- e_1) \circ_- e_2 = 1$, parallel equations $\partial_s T = \alpha e_1 + \beta e_2$,
$\partial_s e_1 = \alpha T$, $\partial_s e_2 = \beta T$, and normal-plane time-rotation rate
$\gamma = -(\partial_t e_1 \circ_- e_2)$ anchored by
$\gamma(0, t) = -(\alpha(0, t)^2 + \beta(0, t)^2 + A(t)) / 2$, the conjugate filament wave
$\psi_-(s, t) = \alpha(s, t) - i \beta(s, t)$ solves the defocusing cubic NLS (`sign = -1`). -/
theorem hasimoto_minkowski_conj {T e₁ e₂ : ℝ → ℝ → Fin 3 → ℝ} {α β γ : ℝ → ℝ → ℝ} {A : ℝ → ℝ}
    (hSME : IsMinkowskiSME T)
    (hT : ∀ s t, minkowskiDot (T s t) (T s t) = 1)
    (hT0 : ∀ s t, 0 < T s t 0)
    (he₁ : ∀ s t, minkowskiDot (e₁ s t) (e₁ s t) = -1)
    (he₂ : ∀ s t, minkowskiDot (e₂ s t) (e₂ s t) = -1)
    (hTe₁ : ∀ s t, minkowskiDot (T s t) (e₁ s t) = 0)
    (hTe₂ : ∀ s t, minkowskiDot (T s t) (e₂ s t) = 0)
    (he₁₂ : ∀ s t, minkowskiDot (e₁ s t) (e₂ s t) = 0)
    (hdet : ∀ s t, minkowskiTripleProduct (T s t) (e₁ s t) (e₂ s t) = 1)
    (he₁_dt : ∀ s t, DifferentiableAt ℝ (e₁ s) t)
    (he₂_dt : ∀ s t, DifferentiableAt ℝ (e₂ s) t)
    (he₁_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ e₁ u t) s)
    (he₂_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ e₂ u t) s)
    (hα_dt : ∀ s t, DifferentiableAt ℝ (α s) t)
    (hβ_dt : ∀ s t, DifferentiableAt ℝ (β s) t)
    (hα_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ α u t) s)
    (hβ_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ β u t) s)
    (hα_dss : ∀ s t, DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ α v t) u) s)
    (hβ_dss : ∀ s t, DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ β v t) u) s)
    (hγ_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ γ u t) s)
    (hTs : ∀ s t, deriv (fun u ↦ T u t) s = α s t • e₁ s t + β s t • e₂ s t)
    (he₁s : ∀ s t, deriv (fun u ↦ e₁ u t) s = α s t • T s t)
    (he₂s : ∀ s t, deriv (fun u ↦ e₂ u t) s = β s t • T s t)
    (hcommT : ∀ s t, deriv (fun τ ↦ deriv (fun u ↦ T u τ) s) t =
      deriv (fun u ↦ deriv (T u) t) s)
    (hcomme₁ : ∀ s t, deriv (fun τ ↦ deriv (fun u ↦ e₁ u τ) s) t =
      deriv (fun u ↦ deriv (e₁ u) t) s)
    (hγ_def : ∀ s t, γ s t = -minkowskiDot (deriv (e₁ s) t) (e₂ s t))
    (hA : ∀ t, γ 0 t = -(α 0 t ^ 2 + β 0 t ^ 2 + A t) / 2) :
    IsCubicNLS (-1) A (fun s t ↦ (α s t : ℂ) - Complex.I * (β s t : ℂ)) := by
  rcases (isMinkowskiSME_def T).mp hSME with ⟨hT_dt, hT_ds, _, hTpde⟩
  have hcore := hasimoto_signed_core (σ := -1) (by norm_num) minkowskiDot minkowskiCross
    minkowskiDot_comm minkowskiDot_add_left minkowskiDot_sub_left minkowskiDot_smul_left
    hasDerivAt_minkowskiDot minkowskiCross_add_right
    (fun u c v ↦ minkowskiCross_smul_right c u v) minkowskiCross_self hT_dt hT_ds hTpde
    he₁ he₂ hTe₁ hTe₂ he₁₂
    (fun s t ↦ by
      simpa using (minkowskiCross_frame_pos (hT s t) (hT0 s t) (he₁ s t) (he₂ s t)
        (hTe₁ s t) (hTe₂ s t) (he₁₂ s t) (hdet s t)).1)
    (fun s t ↦ by
      simpa using (minkowskiCross_frame_pos (hT s t) (hT0 s t) (he₁ s t) (he₂ s t)
        (hTe₁ s t) (hTe₂ s t) (he₁₂ s t) (hdet s t)).2.1)
    (fun s t v ↦ by
      conv_lhs =>
        rw [minkowski_frame_basis (hT s t) (hT0 s t) (he₁ s t) (he₂ s t) (hTe₁ s t) (hTe₂ s t)
          (he₁₂ s t) (hdet s t) v]
      ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
    he₁_dt he₂_dt he₁_ds he₂_ds hα_dt hβ_dt hα_ds hβ_ds hα_dss hβ_dss hγ_ds hTs
    (fun s t ↦ by simpa using he₁s s t) (fun s t ↦ by simpa using he₂s s t)
    hcommT hcomme₁ (fun s t ↦ by simpa using hγ_def s t) hA
  have hfn : (fun s t ↦ (α s t : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (β s t : ℂ)) =
      fun s t ↦ (α s t : ℂ) - Complex.I * (β s t : ℂ) := by ext s t; push_cast; ring
  exact hfn ▸ hcore

/-- **Hasimoto transformation (Minkowski negatively oriented frame)**: Given a smooth
pseudo-orthonormal frame $(T, e_1, e_2)$ in signature $(+1, -1, -1)$ solving `IsMinkowskiSME T`
with $T \circ_- T = 1$, $T_0 > 0$, $e_1 \circ_- e_1 = e_2 \circ_- e_2 = -1$,
$(T \wedge_- e_1) \circ_- e_2 = -1$, parallel equations $\partial_s T = \alpha e_1 + \beta e_2$,
$\partial_s e_1 = \alpha T$, $\partial_s e_2 = \beta T$, and normal-plane time-rotation rate
$\gamma = -(\partial_t e_1 \circ_- e_2)$ anchored by
$\gamma(0, t) = (\alpha(0, t)^2 + \beta(0, t)^2 + A(t)) / 2$, the complex filament wave
$\psi(s, t) = \alpha(s, t) + i \beta(s, t)$ solves the defocusing cubic NLS (`sign = -1`). -/
theorem hasimoto_minkowski {T e₁ e₂ : ℝ → ℝ → Fin 3 → ℝ} {α β γ : ℝ → ℝ → ℝ} {A : ℝ → ℝ}
    (hSME : IsMinkowskiSME T)
    (hT : ∀ s t, minkowskiDot (T s t) (T s t) = 1)
    (hT0 : ∀ s t, 0 < T s t 0)
    (he₁ : ∀ s t, minkowskiDot (e₁ s t) (e₁ s t) = -1)
    (he₂ : ∀ s t, minkowskiDot (e₂ s t) (e₂ s t) = -1)
    (hTe₁ : ∀ s t, minkowskiDot (T s t) (e₁ s t) = 0)
    (hTe₂ : ∀ s t, minkowskiDot (T s t) (e₂ s t) = 0)
    (he₁₂ : ∀ s t, minkowskiDot (e₁ s t) (e₂ s t) = 0)
    (hdet : ∀ s t, minkowskiTripleProduct (T s t) (e₁ s t) (e₂ s t) = -1)
    (he₁_dt : ∀ s t, DifferentiableAt ℝ (e₁ s) t)
    (he₂_dt : ∀ s t, DifferentiableAt ℝ (e₂ s) t)
    (he₁_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ e₁ u t) s)
    (he₂_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ e₂ u t) s)
    (hα_dt : ∀ s t, DifferentiableAt ℝ (α s) t)
    (hβ_dt : ∀ s t, DifferentiableAt ℝ (β s) t)
    (hα_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ α u t) s)
    (hβ_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ β u t) s)
    (hα_dss : ∀ s t, DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ α v t) u) s)
    (hβ_dss : ∀ s t, DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ β v t) u) s)
    (hγ_ds : ∀ s t, DifferentiableAt ℝ (fun u ↦ γ u t) s)
    (hTs : ∀ s t, deriv (fun u ↦ T u t) s = α s t • e₁ s t + β s t • e₂ s t)
    (he₁s : ∀ s t, deriv (fun u ↦ e₁ u t) s = α s t • T s t)
    (he₂s : ∀ s t, deriv (fun u ↦ e₂ u t) s = β s t • T s t)
    (hcommT : ∀ s t, deriv (fun τ ↦ deriv (fun u ↦ T u τ) s) t =
      deriv (fun u ↦ deriv (T u) t) s)
    (hcomme₁ : ∀ s t, deriv (fun τ ↦ deriv (fun u ↦ e₁ u τ) s) t =
      deriv (fun u ↦ deriv (e₁ u) t) s)
    (hγ_def : ∀ s t, γ s t = -minkowskiDot (deriv (e₁ s) t) (e₂ s t))
    (hA : ∀ t, γ 0 t = (α 0 t ^ 2 + β 0 t ^ 2 + A t) / 2) :
    IsCubicNLS (-1) A (fun s t ↦ (α s t : ℂ) + Complex.I * (β s t : ℂ)) := by
  have hconj := hasimoto_minkowski_conj (T := T) (e₁ := e₁) (e₂ := fun s t ↦ -e₂ s t)
    (α := α) (β := fun s t ↦ -β s t) (γ := fun s t ↦ -γ s t) (A := A) hSME hT hT0 he₁
    (fun s t ↦ by rw [minkowskiDot_neg_left, minkowskiDot_neg_right, neg_neg, he₂ s t])
    hTe₁
    (fun s t ↦ by rw [minkowskiDot_neg_right, hTe₂ s t, neg_zero])
    (fun s t ↦ by rw [minkowskiDot_neg_right, he₁₂ s t, neg_zero])
    (fun s t ↦ by rw [minkowskiTripleProduct_def, minkowskiDot_neg_right,
      ← minkowskiTripleProduct_def, hdet s t, neg_neg])
    he₁_dt (fun s t ↦ (he₂_dt s t).neg) he₁_ds (fun s t ↦ (he₂_ds s t).neg)
    hα_dt (fun s t ↦ (hβ_dt s t).neg) hα_ds (fun s t ↦ (hβ_ds s t).neg) hα_dss
    (fun s t ↦ by
      have heq : (fun u ↦ deriv (fun v ↦ -β v t) u) = fun u ↦ -deriv (fun v ↦ β v t) u :=
        funext fun u ↦ deriv.neg
      rw [heq]; exact (hβ_dss s t).neg)
    (fun s t ↦ (hγ_ds s t).neg)
    (fun s t ↦ by rw [hTs s t]; ext j; simp [smul_eq_mul])
    he₁s
    (fun s t ↦ by
      have hder := ((he₂_ds s t).hasDerivAt.neg).deriv
      change deriv (fun u ↦ -e₂ u t) s = _ at hder
      rw [hder, he₂s s t]; ext j; simp [smul_eq_mul])
    hcommT hcomme₁
    (fun s t ↦ by rw [minkowskiDot_neg_right, neg_neg, hγ_def s t, neg_neg])
    (fun t ↦ by rw [hA t]; ring)
  have hfn : (fun s t ↦ (α s t : ℂ) - Complex.I * ((-β s t : ℝ) : ℂ)) =
      fun s t ↦ (α s t : ℂ) + Complex.I * (β s t : ℂ) := by ext s t; push_cast; ring
  exact hfn ▸ hconj

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ x : ℝ}
    (h₀ : HasDerivAt f₀ d₀ x) (h₁ : HasDerivAt f₁ d₁ x) (h₂ : HasDerivAt f₂ d₂ x) :
    HasDerivAt (fun τ ↦ (![f₀ τ, f₁ τ, f₂ τ] : Fin 3 → ℝ)) ![d₀, d₁, d₂] x := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa using h₀
  · simpa using h₁
  · simpa using h₂

/-- Non-degenerate hyperbolic parallel-frame realization of `hasimoto_minkowski_conj`: along the
translating hyperbola $X(s, t) = (\sinh s, \cosh s, -t)$ with time-rotating spacelike normal frame
at angular rate $\omega$, all hypotheses of `hasimoto_minkowski_conj` hold jointly and yield the
defocusing cubic NLS solution $\psi_-(s, t) = \cos(\omega t) + i \sin(\omega t)$ with gauge
$A(t) = -1 - 2\omega$. -/
theorem rotatingHyperbola_isCubicNLS (ω : ℝ) :
    IsCubicNLS (-1) (fun _ ↦ -1 - 2 * ω)
      (fun _ t ↦ (Real.cos (ω * t) : ℂ) - Complex.I * ((-Real.sin (ω * t) : ℝ) : ℂ)) := by
  let T : ℝ → ℝ → Fin 3 → ℝ := fun s _ ↦ ![Real.cosh s, Real.sinh s, 0]
  let e₁ : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦
    ![Real.cos (ω * t) * Real.sinh s, Real.cos (ω * t) * Real.cosh s, Real.sin (ω * t)]
  let e₂ : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦
    ![-Real.sin (ω * t) * Real.sinh s, -Real.sin (ω * t) * Real.cosh s, Real.cos (ω * t)]
  have hT_eq : (fun s t ↦ deriv (fun u ↦ (![Real.sinh u, Real.cosh u, -t] : Fin 3 → ℝ)) s) = T := by
    ext s t i
    have hd : HasDerivAt (fun u : ℝ ↦ (![Real.sinh u, Real.cosh u, -t] : Fin 3 → ℝ))
        (T s t) s :=
      hasDerivAt_vec3 (Real.hasDerivAt_sinh s) (Real.hasDerivAt_cosh s) (hasDerivAt_const s (-t))
    rw [hd.deriv]
  have hSME : IsMinkowskiSME T := hT_eq ▸ hyperbola_isMinkowskiVFE.tangent_isMinkowskiSME
  have hlin_t : ∀ t, HasDerivAt (fun τ : ℝ ↦ ω * τ) ω t :=
    fun t ↦ by simpa using (hasDerivAt_id' t).const_mul ω
  have he₁_hd_t : ∀ s t, HasDerivAt (e₁ s) (ω • e₂ s t) t := fun s t ↦ by
    refine (hasDerivAt_vec3 ((hlin_t t).cos.mul_const (Real.sinh s))
      ((hlin_t t).cos.mul_const (Real.cosh s)) (hlin_t t).sin).congr_deriv ?_
    ext i; fin_cases i <;> simp [e₂] <;> ring
  have he₂_hd_t : ∀ s t, HasDerivAt (e₂ s) (-(ω • e₁ s t)) t := fun s t ↦ by
    refine (hasDerivAt_vec3 ((hlin_t t).sin.neg.mul_const (Real.sinh s))
      ((hlin_t t).sin.neg.mul_const (Real.cosh s)) (hlin_t t).cos).congr_deriv ?_
    ext i; fin_cases i <;> simp [e₁] <;> ring
  have he₁_hd_s : ∀ s t, HasDerivAt (fun u ↦ e₁ u t) (Real.cos (ω * t) • T s t) s := fun s t ↦ by
    refine (hasDerivAt_vec3 ((Real.hasDerivAt_sinh s).const_mul (Real.cos (ω * t)))
      ((Real.hasDerivAt_cosh s).const_mul (Real.cos (ω * t)))
      (hasDerivAt_const s (Real.sin (ω * t)))).congr_deriv ?_
    ext i; fin_cases i <;> simp [T]
  have he₂_hd_s : ∀ s t, HasDerivAt (fun u ↦ e₂ u t) (-Real.sin (ω * t) • T s t) s :=
    fun s t ↦ by
    refine (hasDerivAt_vec3 ((Real.hasDerivAt_sinh s).const_mul (-Real.sin (ω * t)))
      ((Real.hasDerivAt_cosh s).const_mul (-Real.sin (ω * t)))
      (hasDerivAt_const s (Real.cos (ω * t)))).congr_deriv ?_
    ext i; fin_cases i <;> simp [T]
  have hT_hd_s : ∀ s t, HasDerivAt (fun u ↦ T u t)
      (Real.cos (ω * t) • e₁ s t + (-Real.sin (ω * t)) • e₂ s t) s := fun s t ↦ by
    refine (hasDerivAt_vec3 (Real.hasDerivAt_cosh s) (Real.hasDerivAt_sinh s)
      (hasDerivAt_const s 0)).congr_deriv ?_
    ext i; fin_cases i
    · simp [e₁, e₂]; linear_combination -Real.sinh s * Real.cos_sq_add_sin_sq (ω * t)
    · simp [e₁, e₂]; linear_combination -Real.cosh s * Real.cos_sq_add_sin_sq (ω * t)
    · simp [e₁, e₂]; ring
  exact hasimoto_minkowski_conj (T := T) (e₁ := e₁) (e₂ := e₂)
    (α := fun _ t ↦ Real.cos (ω * t)) (β := fun _ t ↦ -Real.sin (ω * t)) (γ := fun _ _ ↦ ω)
    hSME
    (fun s _ ↦ by rw [minkowskiDot_def]; simp [T]; nlinarith [Real.cosh_sq_sub_sinh_sq s])
    (fun s _ ↦ Real.cosh_pos s)
    (fun s t ↦ by
      rw [minkowskiDot_def]; simp [e₁]
      nlinarith [Real.cosh_sq_sub_sinh_sq s, Real.sin_sq_add_cos_sq (ω * t)])
    (fun s t ↦ by
      rw [minkowskiDot_def]; simp [e₂]
      nlinarith [Real.cosh_sq_sub_sinh_sq s, Real.sin_sq_add_cos_sq (ω * t)])
    (fun s t ↦ by rw [minkowskiDot_def]; simp [T, e₁]; ring)
    (fun s t ↦ by rw [minkowskiDot_def]; simp [T, e₂]; ring)
    (fun s t ↦ by
      rw [minkowskiDot_def]; simp [e₁, e₂]
      linear_combination Real.cos (ω * t) * Real.sin (ω * t) * Real.cosh_sq_sub_sinh_sq s)
    (fun s t ↦ by
      rw [minkowskiTripleProduct_def, minkowskiDot_def]; simp [T, e₁, e₂]
      linear_combination
        (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) * Real.cosh_sq_sub_sinh_sq s +
          Real.sin_sq_add_cos_sq (ω * t))
    (fun s t ↦ (he₁_hd_t s t).differentiableAt)
    (fun s t ↦ (he₂_hd_t s t).differentiableAt)
    (fun s t ↦ (he₁_hd_s s t).differentiableAt)
    (fun s t ↦ (he₂_hd_s s t).differentiableAt)
    (fun _ t ↦ (hlin_t t).cos.differentiableAt)
    (fun _ t ↦ (hlin_t t).sin.neg.differentiableAt)
    (fun s _ ↦ differentiableAt_const _) (fun s _ ↦ differentiableAt_const _)
    (fun s t ↦ by simp [differentiableAt_const])
    (fun s t ↦ by simp [differentiableAt_const])
    (fun s _ ↦ differentiableAt_const _)
    (fun s t ↦ (hT_hd_s s t).deriv) (fun s t ↦ (he₁_hd_s s t).deriv)
    (fun s t ↦ (he₂_hd_s s t).deriv)
    (fun s t ↦ by
      have h1 : (fun τ ↦ deriv (fun u ↦ T u τ) s) = fun _ ↦ ![Real.sinh s, Real.cosh s, 0] :=
        funext fun _ ↦ (hasDerivAt_vec3 (Real.hasDerivAt_cosh s) (Real.hasDerivAt_sinh s)
          (hasDerivAt_const s (0 : ℝ))).deriv
      have h2 : (fun u ↦ deriv (T u) t) = fun _ ↦ 0 := funext fun u ↦ deriv_const t (T u t)
      rw [h1, h2]; simp)
    (fun s t ↦ by
      have h1 : (fun τ ↦ deriv (fun u ↦ e₁ u τ) s) = fun τ ↦ Real.cos (ω * τ) • T s t :=
        funext fun τ ↦ (he₁_hd_s s τ).deriv
      have h2 : (fun u ↦ deriv (e₁ u) t) = fun u ↦ ω • e₂ u t :=
        funext fun u ↦ (he₁_hd_t u t).deriv
      rw [h1, h2]
      have hL : HasDerivAt (fun τ ↦ Real.cos (ω * τ) • T s t)
          ((-Real.sin (ω * t) * ω) • T s t) t := (hlin_t t).cos.smul_const (T s t)
      have hR := ((he₂_hd_s s t).const_smul ω).deriv
      change deriv (fun u ↦ ω • e₂ u t) s = _ at hR
      rw [hL.deriv, hR]; ext i; fin_cases i <;> simp [T] <;> ring)
    (fun s t ↦ by
      rw [(he₁_hd_t s t).deriv, minkowskiDot_smul_left, minkowskiDot_def]; simp [e₂]
      linear_combination -ω * (Real.sin (ω * t) ^ 2 * Real.cosh_sq_sub_sinh_sq s +
        Real.sin_sq_add_cos_sq (ω * t)))
    (fun t ↦ by nlinarith [Real.sin_sq_add_cos_sq (ω * t)])

end Papers.arxiv_2311_01611
