module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rima Alaifari, Francesca Bartolucci,
   Matthias Wellershoff, "Uncovering the limits of uniqueness in sampled Gabor phase retrieval:
   A dense set of counterexamples in $L^2(\mathbb{R})$", arXiv:2307.03940 (v1),
   https://arxiv.org/abs/2307.03940, DOI: https://doi.org/10.1109/SampTA59647.2023.10301382.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Core Definitions for Sampled Gabor Phase Retrieval Counterexamples

This module defines the canonical Gabor transform, $\pi$-scaled Bargmann transform, global
phase equivalence, the set $\mathfrak{C}(\Lambda)$ of counterexamples to uniqueness in sampled
Gabor phase retrieval (`\label{def:counterexamples}`), planar rotations $R_\theta$, signal
translations $T_x$, the normalized Gaussian $\varphi$, sets of equidistant parallel lines, and
lattices in $\mathbb{R}^2$ from Sections 1--2 of Alaifari, Bartolucci, and Wellershoff
(`arXiv:2307.03940v1`).

## Main declarations

* `gaborTransform`, `gaborTransform_eq_integral`: Gabor transform $\mathcal{G} f(x, \omega)$.
* `bargmannTransform`, `bargmannTransform_eq_integral`: Bargmann transform
  $\mathcal{B} : L^2(\mathbb{R}) \simeq \mathcal{F}^2(\mathbb{C})$.
* `gabor_bargmann_relation`, `norm_gaborTransform_eq_norm_bargmannTransform`: the Bargmann--Gabor
  identity (`\label{eq:Gabor_Bargmann}`).
* `PhaseEquiv`, `phaseEquiv_iff`, `bargmann_phaseEquiv_iff`: global phase equivalence $f \sim g$.
* `counterexampleSet`, `mem_counterexampleSet_iff`, `counterexampleSet_anti`: the set
  $\mathfrak{C}(\Lambda)$ of counterexamples (`\label{def:counterexamples}`).
* `rotMatrix`, `rot2D`, `translateSignal`, `normalizedGaussianFun`, `normalizedGaussian`:
  planar rotations, $L^2(\mathbb{R})$ translations, and the normalized Gaussian window.
* `parallelLinesSet`, `IsEquidistantParallelLines`, `quadraticLattice`, `IsLattice2D`,
  `IsLattice2D.subset_parallelLines`: equidistant parallel lines and lattices in $\mathbb{R}^2$.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Complex

namespace Papers.arxiv_2307_03940

/-! ### Gabor Transform, Bargmann Transform, and Global Phase Equivalence -/

/-- The Gabor transform
`\mathcal{G} f (x, \omega) = 2^{1/4} \int_{\mathbb{R}} f(t) e^{-\pi(t-x)^2} e^{-2\pi i t \omega} dt`
on `L²(ℝ, ℂ)`, realized via `Gabor.stft Gabor.gaussianWindowLp`. -/
def gaborTransform (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) : ℂ :=
  Gabor.stft Gabor.gaussianWindowLp f x ω

/-- Definitional unfolding of `gaborTransform`. -/
theorem gaborTransform_def (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    gaborTransform f x ω = Gabor.stft Gabor.gaussianWindowLp f x ω := by rfl

/-- Pointwise evaluation of `gaborTransform`. -/
@[simp]
theorem gaborTransform_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    gaborTransform f x ω = Gabor.stft Gabor.gaussianWindowLp f x ω := by rfl

/-- Integral representation of `gaborTransform` matching Section 1 of `arXiv:2307.03940v1`. -/
theorem gaborTransform_eq_integral (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    gaborTransform f x ω = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      ∫ t : ℝ, (f : ℝ → ℂ) t * Complex.exp (-(Real.pi : ℂ) * ((t - x : ℝ) : ℂ) ^ 2) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) := by
  rw [gaborTransform_apply, Gabor.stft_eq_integral, ← integral_const_mul]
  have hg_sub : (fun t : ℝ ↦ (Gabor.gaussianWindowLp : ℝ → ℂ) (t - x)) =ᵐ[volume]
      fun t : ℝ ↦ Gabor.gaussianWindow (t - x) :=
    (measurePreserving_sub_right (volume : Measure ℝ) x).quasiMeasurePreserving.ae_eq_comp
      Gabor.coeFn_gaussianWindowLp
  refine integral_congr_ae (hg_sub.mono fun t ht ↦ ?_)
  dsimp only at ht ⊢
  rw [ht, Gabor.star_gaussianWindow, Gabor.gaussianWindow_apply, Complex.ofReal_mul,
    Complex.ofReal_pow, ← neg_mul (Real.pi : ℂ)]
  ring

/-- The Bargmann transform `\mathcal{B} : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] Complex.BargmannFockSpace Real.pi`. -/
def bargmannTransform :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Complex.BargmannFockSpace Real.pi :=
  Gabor.bargmannTransformPi

/-- Definitional unfolding of `bargmannTransform`. -/
theorem bargmannTransform_def :
    bargmannTransform = Gabor.bargmannTransformPi := by rfl

/-- Pointwise evaluation of `bargmannTransform`. -/
@[simp]
theorem bargmannTransform_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    bargmannTransform f z = Gabor.bargmannTransformPi f z := by rfl

/-- Integral representation of `bargmannTransform` matching Section 2 of `arXiv:2307.03940v1`. -/
theorem bargmannTransform_eq_integral (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    bargmannTransform f z = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      ∫ t : ℝ, (f : ℝ → ℂ) t * Complex.exp (2 * Real.pi * (t : ℂ) * z -
        Real.pi * (t : ℂ) ^ 2 - (Real.pi / 2 : ℂ) * z ^ 2) := by
  rw [bargmannTransform_apply, Gabor.bargmannTransformPi_apply]

/-- Bargmann--Gabor relation (`\label{eq:Gabor_Bargmann}`):
`\mathcal{G} f (x, -\omega) =
e^{\pi i x \omega} \mathcal{B} f (x + i \omega) e^{-\frac{\pi}{2}(x^2 + \omega^2)}`. -/
theorem gabor_bargmann_relation (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    gaborTransform f x (-ω) =
      Complex.exp (Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) *
        bargmannTransform f ((x : ℂ) + (ω : ℂ) * Complex.I) *
        Complex.exp (-((Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2))) := by
  let z : ℂ := (x : ℂ) + (ω : ℂ) * Complex.I
  have hzre : z.re = x := by simp [z]
  have hzim : z.im = ω := by simp [z]
  have hnorm : (‖z‖ ^ 2 : ℂ) = (x : ℂ) ^ 2 + (ω : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
    push_cast
    ring
  have hstft := Gabor.stft_gaussianWindowLp_mul_bargmannEta f z
  rw [hzre, hzim] at hstft
  have heta : Gabor.bargmannEta z *
      Complex.exp (Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) -
        (Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2)) = 1 := by
    rw [Gabor.bargmannEta_apply, hzre, hzim, hnorm, ← Complex.exp_add]
    have hexp0 : -Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) +
        (Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2) +
        (Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) -
          (Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2)) = 0 := by ring
    rw [hexp0, Complex.exp_zero]
  rw [gaborTransform_apply, bargmannTransform_apply]
  calc Gabor.stft Gabor.gaussianWindowLp f x (-ω)
      = Gabor.stft Gabor.gaussianWindowLp f x (-ω) *
          (Gabor.bargmannEta z *
            Complex.exp (Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) -
              (Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2))) := by rw [heta, mul_one]
    _ = (Gabor.stft Gabor.gaussianWindowLp f x (-ω) * Gabor.bargmannEta z) *
          Complex.exp (Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) -
            (Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2)) := by ring
    _ = Gabor.bargmannTransformPi f z *
          (Complex.exp (Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) *
            Complex.exp (-((Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2)))) := by
          rw [hstft, sub_eq_add_neg, Complex.exp_add]
    _ = _ := by ring

/-- Modulus relation between `gaborTransform` and `bargmannTransform` at `(x, ω)`:
`‖gaborTransform f x ω‖ = ‖bargmannTransform f (x - i ω)‖ * exp(-(π/2)(x² + ω²))`. -/
theorem norm_gaborTransform_eq_norm_bargmannTransform
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    ‖gaborTransform f x ω‖ =
      ‖bargmannTransform f ((x : ℂ) - (ω : ℂ) * Complex.I)‖ *
        Real.exp (-(Real.pi / 2) * (x ^ 2 + ω ^ 2)) := by
  have hrel := gabor_bargmann_relation f x (-ω)
  rw [neg_neg] at hrel
  have hz : (x : ℂ) + ((-ω : ℝ) : ℂ) * Complex.I = (x : ℂ) - (ω : ℂ) * Complex.I := by
    push_cast; ring
  rw [hz] at hrel
  rw [hrel, norm_mul, norm_mul]
  have hphase : ‖Complex.exp (Real.pi * Complex.I * (x : ℂ) * ((-ω : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (Real.pi * Complex.I * (x : ℂ) * ((-ω : ℝ) : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  have hgauss : ‖Complex.exp (-((Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + ((-ω : ℝ) : ℂ) ^ 2)))‖ =
      Real.exp (-(Real.pi / 2) * (x ^ 2 + ω ^ 2)) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, sq]
    ring
  rw [hphase, one_mul, hgauss]

/-- Global phase equivalence `f ~ g` on `L²(ℝ, ℂ)`: there exists `α : ℝ` such that
`f = e^{i α} g` (`Section 1.1` of `arXiv:2307.03940v1`). -/
def PhaseEquiv (f g : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  Gabor.LpPhaseEquiv f g

/-- Definitional unfolding of `PhaseEquiv`. -/
theorem phaseEquiv_def (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    PhaseEquiv f g = ∃ α : ℝ, f = Complex.exp (Complex.I * α) • g := by
  rw [PhaseEquiv, Gabor.lpPhaseEquiv_def]

/-- Characterization of `PhaseEquiv` as existence of a global phase factor `e^{i α}`. -/
@[simp]
theorem phaseEquiv_iff {f g : Lp ℂ 2 (volume : Measure ℝ)} :
    PhaseEquiv f g ↔ ∃ α : ℝ, f = Complex.exp (Complex.I * α) • g := by
  rw [PhaseEquiv, Gabor.lpPhaseEquiv_iff]

/-- Reflexivity of `PhaseEquiv`. -/
theorem phaseEquiv_refl (f : Lp ℂ 2 (volume : Measure ℝ)) : PhaseEquiv f f :=
  Gabor.lpPhaseEquiv_refl f

/-- Symmetry of `PhaseEquiv`. -/
theorem PhaseEquiv.symm {f g : Lp ℂ 2 (volume : Measure ℝ)} (h : PhaseEquiv f g) :
    PhaseEquiv g f :=
  Gabor.LpPhaseEquiv.symm h

/-- Transitivity of `PhaseEquiv`. -/
theorem PhaseEquiv.trans {f g h : Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : PhaseEquiv f g) (h₂ : PhaseEquiv g h) : PhaseEquiv f h :=
  Gabor.LpPhaseEquiv.trans h₁ h₂

/-- `bargmannTransform` preserves and reflects global phase equivalence. -/
theorem bargmann_phaseEquiv_iff (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    PhaseEquiv f g ↔
      ∃ α : ℝ, bargmannTransform f = Complex.exp (Complex.I * α) • bargmannTransform g := by
  rw [phaseEquiv_iff]
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨α, map_smul bargmannTransform _ g⟩
  · rintro ⟨α, hα⟩
    exact ⟨α, bargmannTransform.injective (by simpa only [map_smul] using hα)⟩

/-- Definition 1.1 (`\label{def:counterexamples}`): the set of counterexamples
`\mathfrak{C}(\Lambda)` to uniqueness in sampled Gabor phase retrieval on `\Lambda`. -/
def counterexampleSet (Λ : Set (ℝ × ℝ)) : Set (Lp ℂ 2 (volume : Measure ℝ)) :=
  {f | ∃ g : Lp ℂ 2 (volume : Measure ℝ),
    (∀ p ∈ Λ, ‖gaborTransform f p.1 p.2‖ = ‖gaborTransform g p.1 p.2‖) ∧ ¬ PhaseEquiv f g}

/-- Definitional unfolding of membership in `counterexampleSet`. -/
theorem mem_counterexampleSet_def (Λ : Set (ℝ × ℝ)) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (f ∈ counterexampleSet Λ) =
      (∃ g : Lp ℂ 2 (volume : Measure ℝ),
        (∀ p ∈ Λ, ‖gaborTransform f p.1 p.2‖ = ‖gaborTransform g p.1 p.2‖) ∧
          ¬ PhaseEquiv f g) := by rfl

/-- Membership characterization for `counterexampleSet Λ`. -/
@[simp]
theorem mem_counterexampleSet_iff {Λ : Set (ℝ × ℝ)} {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ counterexampleSet Λ ↔
      ∃ g : Lp ℂ 2 (volume : Measure ℝ),
        (∀ p ∈ Λ, ‖gaborTransform f p.1 p.2‖ = ‖gaborTransform g p.1 p.2‖) ∧
          ¬ PhaseEquiv f g := by rfl

/-- Antitonicity of `counterexampleSet`: if `Λ₁ ⊆ Λ₂`, then
`counterexampleSet Λ₂ ⊆ counterexampleSet Λ₁`. -/
theorem counterexampleSet_anti {Λ₁ Λ₂ : Set (ℝ × ℝ)} (h : Λ₁ ⊆ Λ₂) :
    counterexampleSet Λ₂ ⊆ counterexampleSet Λ₁ := by
  rintro f ⟨g, hmag, hne⟩
  exact ⟨g, fun p hp ↦ hmag p (h hp), hne⟩

/-! ### Planar Rotations, Translations, Gaussian Window, Lines, and Lattices -/

/-- Planar rotation matrix `R_\theta` with rows `(\cos\theta, -\sin\theta)` and
`(\sin\theta, \cos\theta)`. -/
def rotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- Definitional unfolding of `rotMatrix`. -/
theorem rotMatrix_def (θ : ℝ) :
    rotMatrix θ = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by rfl

/-- Rotation by `θ : ℝ` on `ℝ × ℝ`, matching `R_θ` in Section 1 of `arXiv:2307.03940v1`. -/
def rot2D (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)

/-- Definitional unfolding of `rot2D`. -/
theorem rot2D_def (θ : ℝ) (p : ℝ × ℝ) :
    rot2D θ p = (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2) := by
  rfl

/-- Pointwise evaluation of `rot2D`. -/
@[simp]
theorem rot2D_apply (θ : ℝ) (p : ℝ × ℝ) :
    rot2D θ p = (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2) := by
  rfl

/-- `rot2D θ` agrees with multiplication by `rotMatrix θ`. -/
theorem rot2D_eq_rotMatrix_mulVec (θ : ℝ) (p : ℝ × ℝ) :
    rot2D θ p = ((rotMatrix θ).mulVec ![p.1, p.2] 0, (rotMatrix θ).mulVec ![p.1, p.2] 1) := by
  simp only [rot2D_apply, rotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ext <;> dsimp; ring

/-- `rot2D (-θ)` is the left inverse of `rot2D θ`. -/
theorem rot2D_neg_rot2D (θ : ℝ) (p : ℝ × ℝ) : rot2D (-θ) (rot2D θ p) = p := by
  ext <;> simp only [rot2D_apply, Real.cos_neg, Real.sin_neg]
  · calc Real.cos θ * (Real.cos θ * p.1 - Real.sin θ * p.2) -
          -Real.sin θ * (Real.sin θ * p.1 + Real.cos θ * p.2)
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p.1 := by ring
      _ = p.1 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  · calc -Real.sin θ * (Real.cos θ * p.1 - Real.sin θ * p.2) +
          Real.cos θ * (Real.sin θ * p.1 + Real.cos θ * p.2)
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p.2 := by ring
      _ = p.2 := by rw [Real.cos_sq_add_sin_sq, one_mul]

/-- `rot2D θ` is the left inverse of `rot2D (-θ)`. -/
theorem rot2D_rot2D_neg (θ : ℝ) (p : ℝ × ℝ) : rot2D θ (rot2D (-θ) p) = p := by
  simpa using rot2D_neg_rot2D (-θ) p

/-- Translation operator `T_x : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²(ℝ, ℂ)` with `(T_x f)(t) = f(t - x)`. -/
def translateSignal (x : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Gabor.translateLp x

/-- Definitional unfolding of `translateSignal`. -/
theorem translateSignal_def (x : ℝ) : translateSignal x = Gabor.translateLp x := by rfl

/-- Almost-everywhere pointwise action `(T_x f)(t) = f(t - x)`. -/
theorem coeFn_translateSignal (x : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(translateSignal x f) : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦ (f : ℝ → ℂ) (t - x) := by
  rw [translateSignal_def]
  filter_upwards [Gabor.coeFn_translateLp x f] with t ht
  rw [ht, Gabor.translateFun_apply]

/-- Pointwise normalized Gaussian `\varphi(t) = 2^{1/4} e^{-\pi t^2}`. -/
def normalizedGaussianFun (t : ℝ) : ℂ :=
  Gabor.gaussianWindow t

/-- Pointwise evaluation of `normalizedGaussianFun`. -/
@[simp]
theorem normalizedGaussianFun_apply (t : ℝ) :
    normalizedGaussianFun t = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) := by
  rw [normalizedGaussianFun, Gabor.gaussianWindow_apply, Complex.ofReal_mul, Complex.ofReal_pow,
    neg_mul]

/-- The `L²`-normalized Gaussian `\varphi \in L^2(\mathbb{R})`
(`\varphi(t) = 2^{1/4} e^{-\pi t^2}`). -/
def normalizedGaussian : Lp ℂ 2 (volume : Measure ℝ) :=
  Gabor.gaussianWindowLp

/-- Definitional unfolding of `normalizedGaussian`. -/
theorem normalizedGaussian_def : normalizedGaussian = Gabor.gaussianWindowLp := by rfl

/-- Almost-everywhere representative of `normalizedGaussian`. -/
theorem coeFn_normalizedGaussian :
    (⇑normalizedGaussian : ℝ → ℂ) =ᵐ[volume] normalizedGaussianFun :=
  Gabor.coeFn_gaussianWindowLp

/-- `normalizedGaussian` has unit `L²` norm. -/
@[simp]
theorem norm_normalizedGaussian : ‖normalizedGaussian‖ = 1 :=
  Gabor.norm_gaussianWindowLp

/-- A rotated and shifted set of equidistant parallel lines
`R_\theta(\mathbb{R} \times a \mathbb{Z}) + \lambda_0` in `\mathbb{R}^2`. -/
def parallelLinesSet (θ a : ℝ) (lam0 : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ (t : ℝ) (k : ℤ),
    p = ((rot2D θ (t, a * (k : ℝ))).1 + lam0.1,
         (rot2D θ (t, a * (k : ℝ))).2 + lam0.2)}

/-- Characterization of membership in `parallelLinesSet θ a lam0`. -/
@[simp]
theorem mem_parallelLinesSet_iff {θ a : ℝ} {lam0 p : ℝ × ℝ} :
    p ∈ parallelLinesSet θ a lam0 ↔
      ∃ (t : ℝ) (k : ℤ),
        p = ((rot2D θ (t, a * (k : ℝ))).1 + lam0.1,
             (rot2D θ (t, a * (k : ℝ))).2 + lam0.2) := by rfl

/-- A subset `\Lambda \subset \mathbb{R}^2` is a *set of equidistant parallel lines* if it equals
`R_\theta(\mathbb{R} \times a \mathbb{Z}) + \lambda_0` for some `a > 0`, `\theta \in \mathbb{R}`,
and `\lambda_0 \in \mathbb{R}^2`. -/
def IsEquidistantParallelLines (Λ : Set (ℝ × ℝ)) : Prop :=
  ∃ (θ a : ℝ) (lam0 : ℝ × ℝ), 0 < a ∧ Λ = parallelLinesSet θ a lam0

/-- Definitional unfolding of `IsEquidistantParallelLines`. -/
theorem isEquidistantParallelLines_def (Λ : Set (ℝ × ℝ)) :
    IsEquidistantParallelLines Λ =
      ∃ (θ a : ℝ) (lam0 : ℝ × ℝ), 0 < a ∧ Λ = parallelLinesSet θ a lam0 := by rfl

/-- Characterization of `IsEquidistantParallelLines Λ`. -/
@[simp]
theorem isEquidistantParallelLines_iff {Λ : Set (ℝ × ℝ)} :
    IsEquidistantParallelLines Λ ↔
      ∃ (θ a : ℝ) (lam0 : ℝ × ℝ), 0 < a ∧ Λ = parallelLinesSet θ a lam0 := by rfl

/-- The quadratic lattice `a \mathbb{Z}^2 \subset \mathbb{R}^2`. -/
def quadraticLattice (a : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ m n : ℤ, p = (a * (m : ℝ), a * (n : ℝ))}

/-- Characterization of membership in `quadraticLattice a`. -/
@[simp]
theorem mem_quadraticLattice_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ quadraticLattice a ↔ ∃ m n : ℤ, p = (a * (m : ℝ), a * (n : ℝ)) := by rfl

/-- A *lattice* `\Lambda \subset \mathbb{R}^2` (Footnote 1 of `arXiv:2307.03940v1`): a subset of
the form `L \mathbb{Z}^k` where `L \in \mathbb{R}^{2 \times k}` has linearly independent columns
and `k \in \{1, 2\}`. -/
def IsLattice2D (Λ : Set (ℝ × ℝ)) : Prop :=
  ∃ (k : ℕ) (L : Matrix (Fin 2) (Fin k) ℝ),
    (k = 1 ∨ k = 2) ∧
    LinearIndependent ℝ (fun j : Fin k ↦ fun i : Fin 2 ↦ L i j) ∧
    Λ = Set.range (fun n : Fin k → ℤ ↦
      (L.mulVec (fun j ↦ (n j : ℝ)) 0, L.mulVec (fun j ↦ (n j : ℝ)) 1))

/-- Definitional unfolding of `IsLattice2D`. -/
theorem isLattice2D_def (Λ : Set (ℝ × ℝ)) :
    IsLattice2D Λ =
      ∃ (k : ℕ) (L : Matrix (Fin 2) (Fin k) ℝ),
        (k = 1 ∨ k = 2) ∧
        LinearIndependent ℝ (fun j : Fin k ↦ fun i : Fin 2 ↦ L i j) ∧
        Λ = Set.range (fun n : Fin k → ℤ ↦
          (L.mulVec (fun j ↦ (n j : ℝ)) 0, L.mulVec (fun j ↦ (n j : ℝ)) 1)) := by rfl

/-- Characterization of `IsLattice2D Λ`. -/
@[simp]
theorem isLattice2D_iff {Λ : Set (ℝ × ℝ)} :
    IsLattice2D Λ ↔
      ∃ (k : ℕ) (L : Matrix (Fin 2) (Fin k) ℝ),
        (k = 1 ∨ k = 2) ∧
        LinearIndependent ℝ (fun j : Fin k ↦ fun i : Fin 2 ↦ L i j) ∧
        Λ = Set.range (fun n : Fin k → ℤ ↦
          (L.mulVec (fun j ↦ (n j : ℝ)) 0, L.mulVec (fun j ↦ (n j : ℝ)) 1)) := by rfl

/-- For `a ≠ 0`, the quadratic lattice `a \mathbb{Z}^2` is a `2`-dimensional lattice in
`\mathbb{R}^2`. -/
theorem quadraticLattice_isLattice2D {a : ℝ} (ha : a ≠ 0) :
    IsLattice2D (quadraticLattice a) := by
  refine ⟨2, !![a, 0; 0, a], Or.inr rfl, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    fin_cases j
    · have h0 := congrFun hg 0
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
        Pi.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_right ha
    · have h1 := congrFun hg 1
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add,
        Pi.zero_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_right ha
  · ext ⟨x, y⟩
    simp only [mem_quadraticLattice_iff, Set.mem_range, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add, Prod.mk.injEq]
    constructor
    · rintro ⟨m, n, rfl, rfl⟩
      exact ⟨![m, n], rfl, rfl⟩
    · rintro ⟨n, rfl, rfl⟩
      exact ⟨n 0, n 1, rfl, rfl⟩

private lemma exists_cos_sin_unit {v0 v1 : ℝ} (h : v0 ^ 2 + v1 ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = v0 ∧ Real.sin θ = v1 := by
  have hv0 : v0 ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg v1]
  by_cases hv1 : 0 ≤ v1
  · refine ⟨Real.arccos v0, Real.cos_arccos hv0.1 hv0.2, ?_⟩
    rw [Real.sin_arccos]
    have hsq : 1 - v0 ^ 2 = v1 ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq hv1]
  · push Not at hv1
    refine ⟨-Real.arccos v0, by rw [Real.cos_neg, Real.cos_arccos hv0.1 hv0.2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos]
    have hsq : 1 - v0 ^ 2 = v1 ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq_eq_abs, abs_of_neg hv1, neg_neg]

private lemma exists_angle_radius {v0 v1 : ℝ} (hne : v0 ≠ 0 ∨ v1 ≠ 0) :
    ∃ (θ r : ℝ), 0 < r ∧ v0 = r * Real.cos θ ∧ v1 = r * Real.sin θ := by
  have hpos : 0 < v0 ^ 2 + v1 ^ 2 := by
    rcases hne with h0 | h1
    · positivity
    · positivity
  let r : ℝ := Real.sqrt (v0 ^ 2 + v1 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = v0 ^ 2 + v1 ^ 2 := Real.sq_sqrt hpos.le
  have hunit : (v0 / r) ^ 2 + (v1 / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hr_sq, div_self hpos.ne']
  obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_unit hunit
  exact ⟨θ, r, hr_pos, by rw [hcos, mul_div_cancel₀ _ hr_pos.ne'],
    by rw [hsin, mul_div_cancel₀ _ hr_pos.ne']⟩

/-- Any lattice `\Lambda \subset \mathbb{R}^2` is contained in a set of equidistant parallel
lines `R_\theta(\mathbb{R} \times a \mathbb{Z})` (`Section 3` of `arXiv:2307.03940v1`). -/
theorem IsLattice2D.subset_parallelLines {Λ : Set (ℝ × ℝ)} (hΛ : IsLattice2D Λ) :
    ∃ (θ a : ℝ), 0 < a ∧ Λ ⊆ parallelLinesSet θ a (0, 0) := by
  obtain ⟨k, L, hk, hlin, rfl⟩ := hΛ
  rcases hk with rfl | rfl
  · have hcol0 : (fun i : Fin 2 ↦ L i 0) ≠ 0 := hlin.ne_zero 0
    have hne : L 0 0 ≠ 0 ∨ L 1 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hcol0
      ext i
      fin_cases i <;> simp [hall]
    obtain ⟨θ, r, _, hv0, hv1⟩ := exists_angle_radius hne
    refine ⟨θ, 1, zero_lt_one, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [mem_parallelLinesSet_iff]
    refine ⟨r * (n 0 : ℝ), 0, ?_⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Int.cast_zero, mul_zero,
      rot2D_apply, sub_zero, add_zero, hv0, hv1]
    ext <;> dsimp <;> ring
  · have hcol0 : (fun i : Fin 2 ↦ L i 0) ≠ 0 := hlin.ne_zero 0
    have hne0 : L 0 0 ≠ 0 ∨ L 1 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hcol0
      ext i
      fin_cases i <;> simp [hall]
    obtain ⟨θ, r, hr_pos, hv0, hv1⟩ := exists_angle_radius hne0
    let u0 : ℝ := (rot2D (-θ) (L 0 1, L 1 1)).1
    let u1 : ℝ := (rot2D (-θ) (L 0 1, L 1 1)).2
    have hu_rot : rot2D θ (u0, u1) = (L 0 1, L 1 1) := rot2D_rot2D_neg θ (L 0 1, L 1 1)
    have hw0 : L 0 1 = Real.cos θ * u0 - Real.sin θ * u1 := congrArg Prod.fst hu_rot.symm
    have hw1 : L 1 1 = Real.sin θ * u0 + Real.cos θ * u1 := congrArg Prod.snd hu_rot.symm
    have hu1_ne : u1 ≠ 0 := by
      intro hu1
      have hdep := Fintype.linearIndependent_iff.mp hlin
        (fun j : Fin 2 ↦ if j = 0 then -u0 else r) (by
          ext i
          fin_cases i
          · simp [Fin.sum_univ_two, hv0, hw0, hu1]; ring
          · simp [Fin.sum_univ_two, hv1, hw1, hu1]; ring)
      have hr0 : r = 0 := by simpa using hdep 1
      linarith
    refine ⟨θ, |u1|, abs_pos.mpr hu1_ne, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [mem_parallelLinesSet_iff]
    by_cases hu1_nonneg : 0 ≤ u1
    · refine ⟨r * (n 0 : ℝ) + u0 * (n 1 : ℝ), n 1, ?_⟩
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rot2D_apply, add_zero,
        abs_of_nonneg hu1_nonneg, hv0, hv1, hw0, hw1]
      ext <;> dsimp <;> ring
    · push Not at hu1_nonneg
      refine ⟨r * (n 0 : ℝ) + u0 * (n 1 : ℝ), -n 1, ?_⟩
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rot2D_apply, add_zero,
        abs_of_neg hu1_nonneg, Int.cast_neg, hv0, hv1, hw0, hw1]
      ext <;> dsimp <;> ring

end Papers.arxiv_2307_03940
