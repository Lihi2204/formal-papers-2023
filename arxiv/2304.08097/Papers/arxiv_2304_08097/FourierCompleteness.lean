module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Bi-orthogonal spinors
   associated to T -pseudo-Hermitian Rashba Hamiltonian : Time reversal in Clifford Algebra
   Cl3(R) and Pseudo-Supersymmetry", arXiv:2304.08097 (v1), https://arxiv.org/abs/2304.08097.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation Eigenfunctions, Symmetric 2D Fourier Completeness, Plancherel, and Gelfand Triple

This module formalizes the "Comments on Completeness" subsection in Section 5 (lines 516–532,
including the Rigged Hilbert Space / Gelfand triple footnote) of Arindam Chakraborty,
*Bi-orthogonal spinors associated to $\mathcal{T}$-pseudo-Hermitian Rashba Hamiltonian :
Time reversal in Clifford Algebra $Cl_3(\mathbb{R})$ and Pseudo-Supersymmetry*
(`arXiv:2304.08097v1`), under standard Lean axioms.

## Main declarations

- `planeWaveMode2D`, `not_memLp_planeWaveMode2D`: plane waves
  $f_{\mathbf{p}}(\mathbf{x}) = \frac{1}{2\pi} e^{i\mathbf{p}\cdot\mathbf{x}}$ do not belong to
  $L^2(\mathbb{R}^2)$.
- `translate2D`, `translate2D_planeWaveMode2D`, `translate2D_norm_sq_integral`: global translation
  operator $U_{\mathbf{h}} g(\mathbf{x}) = g(\mathbf{x} + \mathbf{h})$, its eigenfunction action
  $U_{\mathbf{h}} f_{\mathbf{p}} = e^{i\mathbf{p}\cdot\mathbf{h}} f_{\mathbf{p}}$, and $L^2$
  norm preservation.
- `fourier2DSym`, `fourierInv2DSym`, `fourier2DSym_eq_fourier`, `fourierInv2DSym_fourier2DSym_eq`,
  `fourier2DSym_fourierInv2DSym_eq`: the symmetric $(2\pi)^{-1}$ 2D Fourier and inverse Fourier
  transforms (equations `\ref{fourier}`(a)–(b)) and pointwise inversion on Schwartz space
  $\mathcal{S}(\mathbb{R}^2, \mathbb{C})$.
- `translate2D_spectral_fourier`, `translate2D_spectral_double_integral`: infinite-dimensional
  spectral translation formula (equation `\ref{spectral}`).
- `plancherel_fourier2DSym`, `fourier2DPlancherelEquiv`, `gelfandTriple_schwartz_dense_in_L2`,
  `gelfandTriple_L2_to_tempered_fourier`: Plancherel theorem
  $\int |g(\mathbf{x})|^2 d\mathbf{x} = \int |\bar{g}(\mathbf{p})|^2 d\mathbf{p}$, $L^2$ unitary
  equivalence, and the Gelfand triple $\mathcal{S}(\mathbb{R}^2) \hookrightarrow L^2(\mathbb{R}^2)
  \hookrightarrow \mathcal{S}'(\mathbb{R}^2)$.
- `unitary_eigenbasis_expansion`: finite-dimensional unitary eigenbasis completeness and spectral
  decomposition $U|w\rangle = \sum_{j=1}^n \lambda_j \langle v_j \mid w\rangle |v_j\rangle$.
-/

public section

open MeasureTheory Complex SchwartzMap
open scoped FourierTransform ComplexInnerProductSpace ENNReal

namespace Papers.arxiv_2304_08097

/-- Two-dimensional Euclidean space `ℝ²` equipped with its canonical inner product and Lebesgue
measure. -/
abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)

private lemma finrank_euclideanPlane : Module.finrank ℝ EuclideanPlane = 2 := by
  simp [EuclideanPlane, finrank_euclideanSpace]

/-! ### Plane-wave modes and non-membership in `L²(ℝ²)` -/

/-- Normalized 2D momentum plane wave `f_p(x) = (x|p) = (1 / (2π)) exp(i ⟨p, x⟩)` (line 517). -/
noncomputable def planeWaveMode2D (p x : EuclideanPlane) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (I * (inner ℝ p x : ℂ))

lemma norm_planeWaveMode2D (p x : EuclideanPlane) :
    ‖planeWaveMode2D p x‖ = 1 / (2 * Real.pi) := by
  have hpos : 0 < 1 / (2 * Real.pi) := by positivity
  rw [planeWaveMode2D, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Plane-wave eigenfunctions `f_p(x) = (1/(2π)) exp(i p · x)` do not belong to `L²(ℝ²)`
(Section 5, line 517). -/
theorem not_memLp_planeWaveMode2D (p : EuclideanPlane) :
    ¬ MemLp (planeWaveMode2D p) 2 (volume : Measure EuclideanPlane) := by
  intro hmem
  have hnorm : MemLp (fun x : EuclideanPlane ↦ ‖planeWaveMode2D p x‖) 2 volume := hmem.norm
  have hconst : (fun x : EuclideanPlane ↦ ‖planeWaveMode2D p x‖) =
      fun _ ↦ (1 / (2 * Real.pi) : ℝ) := funext (norm_planeWaveMode2D p)
  rw [hconst, memLp_const_iff (by norm_num) ENNReal.ofNat_ne_top] at hnorm
  have hc : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
  have huniv : (volume : Measure EuclideanPlane) Set.univ = ⊤ := by
    have : Nontrivial EuclideanPlane :=
      Module.finrank_pos_iff.mp (by rw [finrank_euclideanPlane]; norm_num)
    exact measure_univ_of_isAddLeftInvariant volume
  rcases hnorm with h0 | hlt
  · exact hc h0
  · rw [huniv] at hlt; exact lt_irrefl ⊤ hlt

/-! ### Global translation operator `U_h` and plane-wave eigenfunctions -/

/-- Global spatial translation operator `(U_h g)(x) = g(x + h)` on `ℝ²` (Section 5, line 517). -/
def translate2D (h : EuclideanPlane) (g : EuclideanPlane → ℂ) (x : EuclideanPlane) : ℂ :=
  g (x + h)

@[simp] lemma translate2D_apply (h : EuclideanPlane) (g : EuclideanPlane → ℂ)
    (x : EuclideanPlane) : translate2D h g x = g (x + h) := by rw [translate2D]

@[simp] theorem translate2D_zero (g : EuclideanPlane → ℂ) : translate2D 0 g = g := by
  ext x; simp [translate2D]

theorem translate2D_add (h₁ h₂ : EuclideanPlane) (g : EuclideanPlane → ℂ) :
    translate2D (h₁ + h₂) g = translate2D h₂ (translate2D h₁ g) := by
  ext x; simp [translate2D, add_assoc, add_comm h₁ h₂]

/-- Each plane wave `f_p` is an eigenfunction of `U_h` with eigenvalue `exp(i ⟨p, h⟩)`
(Section 5, line 518). -/
theorem translate2D_planeWaveMode2D (h p : EuclideanPlane) :
    translate2D h (planeWaveMode2D p) =
      Complex.exp (I * (inner ℝ p h : ℂ)) • planeWaveMode2D p := by
  ext x
  simp only [translate2D, planeWaveMode2D, Pi.smul_apply, smul_eq_mul, inner_add_right,
    Complex.ofReal_add]
  rw [show I * ((inner ℝ p x : ℂ) + (inner ℝ p h : ℂ)) =
    I * (inner ℝ p h : ℂ) + I * (inner ℝ p x : ℂ) by ring, Complex.exp_add]
  ring

/-- Translation `U_h` preserves the `L²` norm integral `∫ |U_h g(x)|² dx = ∫ |g(x)|² dx`. -/
theorem translate2D_norm_sq_integral (h : EuclideanPlane) (g : EuclideanPlane → ℂ) :
    ∫ x : EuclideanPlane, ‖translate2D h g x‖ ^ 2 = ∫ x : EuclideanPlane, ‖g x‖ ^ 2 :=
  integral_add_right_eq_self (fun x : EuclideanPlane ↦ ‖g x‖ ^ 2) h

/-! ### Symmetric `(2π)⁻¹` 2D Fourier transform, inversion, and spectral formula -/

/-- Symmetric 2D Fourier transform `ḡ(p) = (1/(2π)) ∫ g(x) exp(-i ⟨p, x⟩) dx`
(equation `\ref{fourier}`(b), line 521). -/
noncomputable def fourier2DSym (g : EuclideanPlane → ℂ) (p : EuclideanPlane) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ x : EuclideanPlane, g x * Complex.exp (-I * (inner ℝ p x : ℂ))

/-- Symmetric 2D inverse Fourier transform `(1/(2π)) ∫ ḡ(p) exp(i ⟨p, x⟩) dp`
(equation `\ref{fourier}`(a), line 520). -/
noncomputable def fourierInv2DSym (gbar : EuclideanPlane → ℂ) (x : EuclideanPlane) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ p : EuclideanPlane, gbar p * Complex.exp (I * (inner ℝ p x : ℂ))

/-- Exact scaling bridge between `fourier2DSym` and Mathlib's unitary Fourier transform `𝓕`:
`fourier2DSym g p = (2π)⁻¹ · (𝓕 g)((2π)⁻¹ • p)`. -/
theorem fourier2DSym_eq_fourier (g : EuclideanPlane → ℂ) (p : EuclideanPlane) :
    fourier2DSym g p = ((1 / (2 * Real.pi) : ℝ) : ℂ) * (𝓕 g) ((2 * Real.pi)⁻¹ • p) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [fourier2DSym, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm (Complex.exp _) (g x)]
  congr 1
  have hin : -2 * Real.pi * inner ℝ x ((2 * Real.pi)⁻¹ • p) = -inner ℝ p x := by
    rw [inner_smul_right, real_inner_comm]
    field_simp [hpi]
  rw [hin]
  congr 1; push_cast; ring

/-- Exact scaling bridge between `fourierInv2DSym` and Mathlib's inverse Fourier transform `𝓕⁻`:
`fourierInv2DSym h x = (2π) · 𝓕⁻ (ξ ↦ h ((2π) • ξ)) x`. -/
theorem fourierInv2DSym_eq_fourierInv (h : EuclideanPlane → ℂ) (x : EuclideanPlane) :
    fourierInv2DSym h x = ((2 * Real.pi : ℝ) : ℂ) * (𝓕⁻ fun ξ ↦ h ((2 * Real.pi) • ξ)) x := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt hpi_pos
  have hchange := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure EuclideanPlane)
    (fun ξ : EuclideanPlane ↦ h ((2 * Real.pi) • ξ) *
      Complex.exp (I * (inner ℝ ((2 * Real.pi) • ξ) x : ℂ))) hpi_pos.le
  rw [finrank_euclideanPlane] at hchange
  have hlhs : (∫ p : EuclideanPlane,
      h ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • p)) *
        Complex.exp (I * (inner ℝ ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • p)) x : ℂ))) =
      ∫ p : EuclideanPlane, h p * Complex.exp (I * (inner ℝ p x : ℂ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [smul_inv_smul₀ hpi_ne]
  rw [hlhs] at hchange
  rw [fourierInv2DSym, hchange, Real.fourierInv_eq']
  have hint : (∫ ξ : EuclideanPlane,
      h ((2 * Real.pi) • ξ) * Complex.exp (I * (inner ℝ ((2 * Real.pi) • ξ) x : ℂ))) =
      ∫ v : EuclideanPlane, Complex.exp (2 * (Real.pi : ℂ) * I * (inner ℝ v x : ℂ)) •
        h ((2 * Real.pi) • v) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm, inner_smul_left]
    simp only [conj_trivial]
    congr 2; push_cast; ring
  rw [hint, Complex.real_smul]
  push_cast
  field_simp [hpi_ne]

/-- Pointwise Fourier inversion `fourierInv2DSym (fourier2DSym g) x = g x` for every Schwartz
function `g ∈ 𝓢(ℝ², ℂ)` (equation `\ref{fourier}`(a)–(b), lines 520–522). -/
theorem fourierInv2DSym_fourier2DSym_eq (g : 𝓢(EuclideanPlane, ℂ)) (x : EuclideanPlane) :
    fourierInv2DSym (fourier2DSym g) x = g x := by
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [fourierInv2DSym_eq_fourierInv]
  have hfun : (fun ξ : EuclideanPlane ↦ fourier2DSym g ((2 * Real.pi) • ξ)) =
      fun ξ ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) • (𝓕 (g : EuclideanPlane → ℂ)) ξ := by
    ext ξ
    rw [fourier2DSym_eq_fourier, inv_smul_smul₀ hpi_ne, smul_eq_mul]
  have hlin : (𝓕⁻ fun ξ : EuclideanPlane ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) •
      (𝓕 (g : EuclideanPlane → ℂ)) ξ) x =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (𝓕⁻ (𝓕 (g : EuclideanPlane → ℂ))) x := by
    rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only; simp only [smul_eq_mul]; ring
  have hinv : (𝓕⁻ (𝓕 (g : EuclideanPlane → ℂ))) x = g x := by
    have h1 := g.continuous.fourierInv_fourier_eq g.integrable (𝓕 g).integrable
    exact congrFun h1 x
  rw [hfun, hlin, hinv]
  push_cast; field_simp [hpi_ne]

/-- Dual symmetric Fourier inversion `fourier2DSym (fourierInv2DSym g) p = g p` on `𝓢(ℝ², ℂ)`. -/
theorem fourier2DSym_fourierInv2DSym_eq (g : 𝓢(EuclideanPlane, ℂ)) (p : EuclideanPlane) :
    fourier2DSym (fourierInv2DSym g) p = g p := by
  have hneg_inv : ∀ (f : EuclideanPlane → ℂ) (y : EuclideanPlane),
      fourier2DSym f y = fourierInv2DSym f (-y) := fun f y ↦ by
    rw [fourier2DSym, fourierInv2DSym]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_neg_right, real_inner_comm x y, Complex.ofReal_neg]
    congr 2; ring
  let g_neg : 𝓢(EuclideanPlane, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := EuclideanPlane)).toContinuousLinearEquiv g
  have hg_neg : ∀ x : EuclideanPlane, g_neg x = g (-x) := fun _ ↦ rfl
  have hscale : fourierInv2DSym g = fourier2DSym g_neg := by
    ext x
    rw [fourierInv2DSym, fourier2DSym]
    congr 1
    have hc := Measure.integral_comp_smul (volume : Measure EuclideanPlane)
      (fun y : EuclideanPlane ↦ g y * Complex.exp (I * (inner ℝ y x : ℂ))) (-1)
    rw [finrank_euclideanPlane] at hc
    norm_num at hc
    rw [← hc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hg_neg y, real_inner_comm x y]
    congr 2; ring
  rw [hscale, hneg_inv (fourier2DSym g_neg) p, fourierInv2DSym_fourier2DSym_eq g_neg (-p),
    hg_neg (-p), neg_neg]

/-- Translation of the Fourier transform:
`fourier2DSym (U_h g) p = exp(i ⟨p, h⟩) fourier2DSym g p`. -/
theorem fourier2DSym_translate2D (h : EuclideanPlane) (g : EuclideanPlane → ℂ)
    (p : EuclideanPlane) :
    fourier2DSym (translate2D h g) p =
      Complex.exp (I * (inner ℝ p h : ℂ)) * fourier2DSym g p := by
  rw [fourier2DSym, fourier2DSym, ← mul_left_comm ((1 / (2 * Real.pi) : ℝ) : ℂ)]
  congr 1
  have hlhs : (∫ x : EuclideanPlane, translate2D h g x * Complex.exp (-I * (inner ℝ p x : ℂ))) =
      ∫ x : EuclideanPlane, g (x + h) * Complex.exp (-I * (inner ℝ p (x + h - h) : ℂ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [translate2D]
    rw [add_sub_cancel_right]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure EuclideanPlane))
    (fun y : EuclideanPlane ↦ g y * Complex.exp (-I * (inner ℝ p (y - h) : ℂ))) h
  rw [hlhs, hshift, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [inner_sub_right, Complex.ofReal_sub,
    show -I * ((inner ℝ p y : ℂ) - (inner ℝ p h : ℂ)) =
      I * (inner ℝ p h : ℂ) + (-I * (inner ℝ p y : ℂ)) by ring,
    Complex.exp_add]
  ring

/-- Spectral action of the translation operator `U_h` (equation `\ref{spectral}`, line 526):
`(U_h g)(x) = (1/(2π)) ∫ exp(i ⟨p, h⟩) ḡ(p) exp(i ⟨p, x⟩) dp` for all `g ∈ 𝓢(ℝ², ℂ)`. -/
theorem translate2D_spectral_fourier (h : EuclideanPlane) (g : 𝓢(EuclideanPlane, ℂ))
    (x : EuclideanPlane) :
    translate2D h g x =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ p : EuclideanPlane,
          Complex.exp (I * (inner ℝ p h : ℂ)) * fourier2DSym g p *
            Complex.exp (I * (inner ℝ p x : ℂ)) := by
  have hlhs : translate2D h g x = fourierInv2DSym (fourier2DSym g) (x + h) := by
    rw [translate2D, fourierInv2DSym_fourier2DSym_eq g (x + h)]
  rw [hlhs, fourierInv2DSym]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [inner_add_right, Complex.ofReal_add,
    show I * ((inner ℝ p x : ℂ) + (inner ℝ p h : ℂ)) =
      I * (inner ℝ p h : ℂ) + I * (inner ℝ p x : ℂ) by ring, Complex.exp_add]
  ring

/-- Iterated double-integral spectral representation of `U_h` (equation `\ref{spectral}`,
line 527). -/
theorem translate2D_spectral_double_integral (h : EuclideanPlane) (g : 𝓢(EuclideanPlane, ℂ))
    (x : EuclideanPlane) :
    translate2D h g x =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ p : EuclideanPlane,
          Complex.exp (I * (inner ℝ p h : ℂ)) *
            (((1 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ x' : EuclideanPlane, g x' * Complex.exp (-I * (inner ℝ p x' : ℂ))) *
            Complex.exp (I * (inner ℝ p x : ℂ)) := by
  simpa only [fourier2DSym] using translate2D_spectral_fourier h g x

/-! ### Plancherel theorem, `L²` unitary equivalence, and Gelfand triple -/

/-- Symmetric 2D Plancherel relation `∫ |g(x)|² dx = ∫ |ḡ(p)|² dp` on `𝓢(ℝ², ℂ)` (line 530). -/
theorem plancherel_fourier2DSym (g : 𝓢(EuclideanPlane, ℂ)) :
    ∫ x : EuclideanPlane, ‖g x‖ ^ 2 = ∫ p : EuclideanPlane, ‖fourier2DSym g p‖ ^ 2 := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt hpi_pos
  have hnorm_eq : ∀ p : EuclideanPlane,
      ‖fourier2DSym g p‖ ^ 2 =
        (1 / (2 * Real.pi)) ^ 2 * ‖(𝓕 g) ((2 * Real.pi)⁻¹ • p)‖ ^ 2 := fun p ↦ by
    rw [fourier2DSym_eq_fourier, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, SchwartzMap.fourier_coe]
  simp_rw [hnorm_eq]
  rw [integral_const_mul]
  have hchange := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure EuclideanPlane)
    (fun ξ : EuclideanPlane ↦ ‖(𝓕 g) ξ‖ ^ 2) hpi_pos.le
  rw [finrank_euclideanPlane] at hchange
  rw [hchange, smul_eq_mul, SchwartzMap.integral_norm_sq_fourier g]
  field_simp [hpi_ne]

/-- Unitary `L²(ℝ², ℂ)` Plancherel linear isometry equivalence extending the Schwartz Fourier
transform (`MeasureTheory.Lp.fourierTransformₗᵢ`). -/
noncomputable def fourier2DPlancherelEquiv :
    Lp ℂ 2 (volume : Measure EuclideanPlane) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure EuclideanPlane) :=
  MeasureTheory.Lp.fourierTransformₗᵢ EuclideanPlane ℂ

/-- Gelfand triple lower inclusion (Section 5 footnote, line 530): `𝓢(ℝ², ℂ)` embeds continuously
and densely into `L²(ℝ², ℂ)`. -/
theorem gelfandTriple_schwartz_dense_in_L2 :
    DenseRange (SchwartzMap.toLpCLM ℂ (E := EuclideanPlane) ℂ 2 volume) :=
  SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top

/-- Gelfand triple upper compatibility (Section 5 footnote, line 530): the `L²(ℝ², ℂ)` Plancherel
Fourier transform intertwines with the tempered-distribution Fourier transform on `𝓢'(ℝ², ℂ)`. -/
theorem gelfandTriple_L2_to_tempered_fourier (f : Lp ℂ 2 (volume : Measure EuclideanPlane)) :
    𝓕 (f : 𝓢'(EuclideanPlane, ℂ)) = (𝓕 f : Lp ℂ 2 (volume : Measure EuclideanPlane)) :=
  MeasureTheory.Lp.fourier_toTemperedDistribution_eq f

/-! ### Finite-dimensional unitary eigenbasis expansion (Section 5, line 530) -/

/-- Finite-dimensional spectral completeness theorem cited in Section 5 (line 530): if
`{v₁, …, v_n}` is an orthonormal basis of eigenvectors of `U` with eigenvalues `λ₁, …, λ_n`, then
every vector `w` expands as `w = ∑_j ⟨v_j | w⟩ v_j`, `U w = ∑_j λ_j ⟨v_j | w⟩ v_j`, and `U` is
norm-preserving iff `|λ_j| = 1` for every `j`. -/
theorem unitary_eigenbasis_expansion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (v : OrthonormalBasis (Fin n) ℂ H) (U : H →ₗ[ℂ] H) (lam : Fin n → ℂ)
    (heig : ∀ j : Fin n, U (v j) = lam j • v j) :
    (∀ w : H, ∑ j : Fin n, inner ℂ (v j) w • v j = w) ∧
    (∀ w : H, U w = ∑ j : Fin n, (lam j * inner ℂ (v j) w) • v j) ∧
    ((∀ u : H, ‖U u‖ = ‖u‖) ↔ ∀ j : Fin n, ‖lam j‖ = 1) := by
  refine ⟨fun w ↦ v.sum_repr' w, fun w ↦ ?_, ?_⟩
  · conv_lhs => rw [← v.sum_repr' w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, heig j, smul_smul, mul_comm]
  · constructor
    · intro hiso j
      have h1 := hiso (v j)
      rw [heig j, norm_smul, v.norm_eq_one j, mul_one] at h1
      exact h1
    · intro hmod u
      have hsum : U u = ∑ j : Fin n, (lam j * inner ℂ (v j) u) • v j := by
        conv_lhs => rw [← v.sum_repr' u]
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, heig j, smul_smul, mul_comm]
      have hsq : ‖U u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [← v.sum_sq_norm_inner_right (U u), ← v.sum_sq_norm_inner_right u]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hin : inner ℂ (v j) (U u) = lam j * inner ℂ (v j) u := by
          rw [hsum, inner_sum, Finset.sum_eq_single j]
          · rw [inner_smul_right, v.inner_eq_one j, mul_one]
          · intro k _ hkj; rw [inner_smul_right, v.inner_eq_zero hkj.symm, mul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hin, norm_mul, hmod j, one_mul]
      nlinarith [norm_nonneg (U u), norm_nonneg u]

end Papers.arxiv_2304_08097
