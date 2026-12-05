module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v1), https://arxiv.org/abs/2305.18155v1, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.Defs
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Notation
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fourier-Space Lie Representations for `arXiv:2305.18155v1` (Sec. 4)

Formalization of Section 4 and ageing similarity conjugation of Henkel and Stoimenov,
*Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model*
(`arXiv:2305.18155v1`, *Nucl. Phys. B* **997**, 116379 (2023)):
1. 1D Fourier correspondence rules on `SchwartzMap ℝ ℂ`.
2. Smooth field spaces `SmoothPosField2` / `SmoothPosField3` and lifts `mcGenEnd` / `msGenEnd`.
3. Abstract 6D `MetaConformalAlg β` and 9D `MetaSchrodingerAlg β` Lie algebras.
4. Ageing conjugation `ageingScale2` / `ageingScale3` and `S̄ = S - ξ / t`.
5. Faithful Lie homomorphisms `mcRepHom` and `msRepHom` for all `par : OpParams`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open MeasureTheory Set
open scoped Topology ContDiff FourierTransform RealInnerProductSpace SchwartzMap

section FourierCorrespondence

/-- Physics-normalized 1D Fourier transform on Schwartz functions:
$\widehat{\varphi}(q) = \int_{\mathbb{R}} e^{-\mathrm{i} x q} \varphi(x)\,dx$. -/
def schwartzFourier1D (φ : 𝓢(ℝ, ℂ)) (q : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (q : ℂ)) * φ x
/-- Definitional unfolding lemma for `schwartzFourier1D`. -/
theorem schwartzFourier1D_def (φ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    schwartzFourier1D φ q =
      ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (q : ℂ)) * φ x := by
  unfold schwartzFourier1D; rfl

/-- Relation between `schwartzFourier1D` and Mathlib's `2π`-normalized Fourier transform. -/
theorem schwartzFourier1D_eq_fourier (φ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    schwartzFourier1D φ q = 𝓕 (φ : ℝ → ℂ) (q / (2 * Real.pi)) := by
  rw [schwartzFourier1D_def, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_); dsimp only
  rw [smul_eq_mul, show ⟪x, q / (2 * Real.pi)⟫ = x * (q / (2 * Real.pi)) from mul_comm _ _]
  congr 2; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
private theorem schwartzFourier1D_eq_clm (φ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    schwartzFourier1D φ q = (SchwartzMap.fourierTransformCLM ℂ φ) (q / (2 * Real.pi)) := by
  rw [schwartzFourier1D_eq_fourier, ← SchwartzMap.fourier_coe,
    SchwartzMap.fourierTransformCLM_apply]

/-- The Fourier transform `schwartzFourier1D φ` is smooth (`C^∞`) in the momentum variable `q`. -/
theorem schwartzFourier1D_contDiff (φ : 𝓢(ℝ, ℂ)) : ContDiff ℝ ∞ (schwartzFourier1D φ) := by
  rw [show schwartzFourier1D φ = fun q : ℝ => (SchwartzMap.fourierTransformCLM ℂ φ)
    (q / (2 * Real.pi)) from funext (schwartzFourier1D_eq_clm φ)]
  exact (SchwartzMap.fourierTransformCLM ℂ φ).smooth'.comp (contDiff_id.div_const (2 * Real.pi))

/-- Additivity of `schwartzFourier1D`. -/
theorem schwartzFourier1D_add (φ ψ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    schwartzFourier1D (φ + ψ) q = schwartzFourier1D φ q + schwartzFourier1D ψ q := by
  simp only [schwartzFourier1D_eq_clm, map_add, add_apply]
/-- Subtraction law for `schwartzFourier1D`. -/
theorem schwartzFourier1D_sub (φ ψ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    schwartzFourier1D (φ - ψ) q = schwartzFourier1D φ q - schwartzFourier1D ψ q := by
  simp only [schwartzFourier1D_eq_clm, map_sub, sub_apply]
/-- Complex scalar homogeneity of `schwartzFourier1D`. -/
theorem schwartzFourier1D_smul (c : ℂ) (φ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    schwartzFourier1D (c • φ) q = c * schwartzFourier1D φ q := by
  simp only [schwartzFourier1D_eq_clm, map_smul, smul_apply, smul_eq_mul]

/-- Correspondence rule $\partial_x \varphi \mapsto \mathrm{i} q \widehat{\varphi}(q)$. -/
theorem schwartzFourier1D_deriv (φ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    schwartzFourier1D (SchwartzMap.derivCLM ℂ ℂ φ) q =
      Complex.I * (q : ℂ) * schwartzFourier1D φ q := by
  rw [schwartzFourier1D_eq_fourier, schwartzFourier1D_eq_fourier]
  have hd : (SchwartzMap.derivCLM ℂ ℂ φ : ℝ → ℂ) = deriv (φ : ℝ → ℂ) :=
    funext (SchwartzMap.derivCLM_apply ℂ φ)
  rw [hd, congrFun (Real.fourier_deriv (φ.integrable (μ := volume)) φ.differentiable
    (hd ▸ (SchwartzMap.derivCLM ℂ ℂ φ).integrable (μ := volume))) (q / (2 * Real.pi)),
    smul_eq_mul]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Correspondence rule $x \varphi \mapsto \mathrm{i} \partial_q \widehat{\varphi}(q)$. -/
theorem schwartzFourier1D_mul_x (φ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    schwartzFourier1D (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) φ) q =
      Complex.I * deriv (schwartzFourier1D φ) q := by
  have hint : Integrable (fun x : ℝ => x • φ x) :=
    ((SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) φ).integrable (μ := volume)).congr
      (Filter.Eventually.of_forall fun x => by
        rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]; simp [Complex.real_smul])
  have hcomp : HasDerivAt (schwartzFourier1D φ) (((2 * Real.pi)⁻¹ : ℝ) •
      𝓕 (fun x : ℝ => (-2 * Real.pi * Complex.I * x) • φ x) (q / (2 * Real.pi))) q := by
    rw [show schwartzFourier1D φ = fun r : ℝ => 𝓕 (φ : ℝ → ℂ) (r / (2 * Real.pi)) from
      funext (schwartzFourier1D_eq_fourier φ)]
    exact (Real.hasDerivAt_fourier (φ.integrable (μ := volume)) hint (q / (2 * Real.pi))).scomp
      q (by simpa [one_div] using (hasDerivAt_id q).div_const (2 * Real.pi))
  rw [hcomp.deriv, schwartzFourier1D_eq_fourier, Complex.real_smul, Real.fourier_eq',
    Real.fourier_eq', ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp only [smul_eq_mul]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  linear_combination ((x : ℂ) * φ x) * Complex.I_mul_I

/-- Correspondence rule $x^2 \varphi \mapsto -\partial_q^2 \widehat{\varphi}(q)$. -/
theorem schwartzFourier1D_mul_sq (φ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    schwartzFourier1D (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ) ^ 2) φ) q =
      -deriv (deriv (schwartzFourier1D φ)) q := by
  let xφ := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) φ
  have ht1 : Function.HasTemperateGrowth (fun x : ℝ => (x : ℂ)) := by fun_prop
  have ht2 : Function.HasTemperateGrowth (fun x : ℝ => (x : ℂ) ^ 2) := by fun_prop
  have hsq : SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ) ^ 2) φ =
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) xφ := by
    ext x; simp only [xφ, SchwartzMap.smulLeftCLM_apply_apply ht1,
      SchwartzMap.smulLeftCLM_apply_apply ht2, smul_eq_mul]; ring
  have hdiff : DifferentiableAt ℝ (deriv (schwartzFourier1D φ)) q :=
    ((schwartzFourier1D_contDiff φ).of_le (by norm_num)).differentiable_deriv_two.differentiableAt
  rw [hsq, schwartzFourier1D_mul_x xφ q, funext (schwartzFourier1D_mul_x φ),
    deriv_const_mul _ hdiff]
  linear_combination deriv (deriv (schwartzFourier1D φ)) q * Complex.I_mul_I

/-- Correspondence rule $\partial_x^2 \varphi \mapsto -q^2 \widehat{\varphi}(q)$. -/
theorem schwartzFourier1D_deriv_sq (φ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    schwartzFourier1D (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ φ)) q =
      -((q : ℂ) ^ 2) * schwartzFourier1D φ q := by
  rw [schwartzFourier1D_deriv, schwartzFourier1D_deriv]
  linear_combination ((q : ℂ) ^ 2 * schwartzFourier1D φ q) * Complex.I_mul_I

/-- Correspondence rule
$x \partial_x \varphi \mapsto (-q \partial_q - 1) \widehat{\varphi}(q)$. -/
theorem schwartzFourier1D_x_mul_deriv (φ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    schwartzFourier1D
        (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) (SchwartzMap.derivCLM ℂ ℂ φ)) q =
      -(q : ℂ) * deriv (schwartzFourier1D φ) q - schwartzFourier1D φ q := by
  let xφ := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) φ
  have hid : SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) (SchwartzMap.derivCLM ℂ ℂ φ) =
      SchwartzMap.derivCLM ℂ ℂ xφ - φ := by
    ext x
    rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
      SchwartzMap.derivCLM_apply ℂ, SchwartzMap.derivCLM_apply ℂ,
      funext (SchwartzMap.smulLeftCLM_apply_apply (by fun_prop) φ)]
    have hmul := ((Complex.ofRealCLM.hasDerivAt (x := x)).mul (φ.hasDerivAt x)).deriv
    simp only [Pi.mul_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at hmul
    simp only [smul_eq_mul, hmul]; ring
  rw [hid, schwartzFourier1D_sub, schwartzFourier1D_deriv, schwartzFourier1D_mul_x]
  linear_combination ((q : ℂ) * deriv (schwartzFourier1D φ) q) * Complex.I_mul_I

end FourierCorrespondence

section SmoothPosFields

private theorem contDiffOn_fderiv_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g U) (v : E) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ g x v) U :=
  (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp_contDiffOn
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hg).2
private theorem hasDerivAt_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g U) {x : E} (hx : x ∈ U)
    {γ : ℝ → E} {t₀ : ℝ} {v : E} (hγ : HasDerivAt γ v t₀) (hγ0 : γ t₀ = x) :
    HasDerivAt (fun s => g (γ s)) (fderiv ℝ g x v) t₀ := by
  subst hγ0
  exact ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t₀ hγ
private theorem snd_fderiv_dir_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g U) {x : E} (hx : x ∈ U)
    (v w : E) {γ₁ γ₂ : ℝ → E} {t₁ t₂ : ℝ} (h1 : HasDerivAt γ₁ v t₁) (h2 : HasDerivAt γ₂ w t₂)
    (h10 : γ₁ t₁ = x) (h20 : γ₂ t₂ = x) :
    deriv (fun s => fderiv ℝ g (γ₁ s) w) t₁ = deriv (fun s => fderiv ℝ g (γ₂ s) v) t₂ := by
  have hfd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    (((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hg).2.contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
  have e (u : E) {γ : ℝ → E} {t : ℝ} (hu : HasDerivAt γ u t) (h0 : γ t = x) (z : E) :
      deriv (fun s => fderiv ℝ g (γ s) z) t = fderiv ℝ (fderiv ℝ g) x u z :=
    (((ContinuousLinearMap.apply ℝ ℂ z).hasFDerivAt.comp (γ t)
      (h0.symm ▸ hfd)).comp_hasDerivAt t hu).deriv
  rw [e v h1 h10 w, e w h2 h20 v]
  exact ((hg.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq v w
private theorem hasDerivAt_lineHalf {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x d : ℝ × V) : HasDerivAt (fun s : ℝ => x + s • d) d 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x

/-- Open half-space `(0, ∞) × V` in `ℝ × V`. -/
def posHalfSpace (V : Type*) : Set (ℝ × V) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
theorem posHalfSpace_def (V : Type*) :
    posHalfSpace V = Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set V) := by rfl
theorem isOpen_posHalfSpace {V : Type*} [TopologicalSpace V] : IsOpen (posHalfSpace V) :=
  posHalfSpace_def V ▸ isOpen_Ioi.prod isOpen_univ
private theorem mem_posHalfSpace {V : Type*} {t : ℝ} {v : V} (ht : 0 < t) :
    (t, v) ∈ posHalfSpace V := posHalfSpace_def V ▸ ⟨ht, trivial⟩

/-- Zero-extension of a function on `(0, ∞) × V` to `ℝ × V`. -/
def extendZeroHalf {V : Type*} (f : Set.Ioi (0 : ℝ) × V → ℂ) (x : ℝ × V) : ℂ :=
  if hx : 0 < x.1 then f (⟨x.1, hx⟩, x.2) else 0
theorem extendZeroHalf_def {V : Type*} (f : Set.Ioi (0 : ℝ) × V → ℂ) (x : ℝ × V) :
    extendZeroHalf f x = if hx : 0 < x.1 then f (⟨x.1, hx⟩, x.2) else 0 := by rfl
@[simp] theorem extendZeroHalf_pos {V : Type*} {f : Set.Ioi (0 : ℝ) × V → ℂ} {t : ℝ} {v : V}
    (ht : 0 < t) : extendZeroHalf f (t, v) = f (⟨t, ht⟩, v) := by simp [extendZeroHalf_def, ht]
@[simp] theorem extendZeroHalf_nonpos {V : Type*} {f : Set.Ioi (0 : ℝ) × V → ℂ} {t : ℝ} {v : V}
    (ht : t ≤ 0) : extendZeroHalf f (t, v) = 0 := by simp [extendZeroHalf_def, not_lt.mpr ht]
private theorem extendZeroHalf_add {V : Type*} (f g : Set.Ioi (0 : ℝ) × V → ℂ) :
    extendZeroHalf (f + g) = extendZeroHalf f + extendZeroHalf g := by
  ext x; by_cases hx : 0 < x.1 <;> simp [extendZeroHalf_def, hx]
private theorem extendZeroHalf_smul {V R : Type*} [SMulZeroClass R ℂ]
    (r : R) (f : Set.Ioi (0 : ℝ) × V → ℂ) : extendZeroHalf (r • f) = r • extendZeroHalf f := by
  ext x; by_cases hx : 0 < x.1 <;> simp [extendZeroHalf_def, hx]
private theorem extendZeroHalf_eventuallyEq_pos {V : Type*} [TopologicalSpace V]
    {f : Set.Ioi (0 : ℝ) × V → ℂ} {g : ℝ × V → ℂ} {t : ℝ} (ht : 0 < t) (v : V)
    (h : ∀ (t' : Set.Ioi (0 : ℝ)) (v' : V), f (t', v') = g (t'.1, v')) :
    extendZeroHalf f =ᶠ[𝓝 (t, v)] g := by
  filter_upwards [isOpen_posHalfSpace.mem_nhds (mem_posHalfSpace ht)] with ⟨s, w⟩ hs
  have hs' : 0 < s := (posHalfSpace_def V ▸ hs).1; rw [extendZeroHalf_pos hs', h ⟨s, hs'⟩ w]

/-- Space of smooth (`C^∞`) complex-valued fields on `(0, ∞) × V`. -/
structure SmoothHalfSpaceField (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type _ where
  /-- Underlying function on `(0, ∞) × V`. -/ toFun : Set.Ioi (0 : ℝ) × V → ℂ
  /-- Smoothness (`C^∞`) of the zero-extension on `(0, ∞) × V`. -/
  smooth' : ContDiffOn ℝ ∞ (extendZeroHalf toFun) (posHalfSpace V)

section SmoothHalf
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
private theorem smooth_of_eq {g : ℝ × V → ℂ} {h : Set.Ioi (0 : ℝ) × V → ℂ}
    (hh : ∀ (t : Set.Ioi (0 : ℝ)) (v : V), h (t, v) = g (t.1, v))
    (hg : ContDiffOn ℝ ∞ g (posHalfSpace V)) :
    ContDiffOn ℝ ∞ (extendZeroHalf h) (posHalfSpace V) :=
  hg.congr fun x hx => by
    have ht : 0 < x.1 := (posHalfSpace_def V ▸ hx).1
    rw [show x = (x.1, x.2) from rfl, extendZeroHalf_pos ht, hh ⟨x.1, ht⟩ x.2]
instance instFunLikeSmoothHalfSpaceField :
    FunLike (SmoothHalfSpaceField V) (Set.Ioi (0 : ℝ) × V) ℂ where
  coe := SmoothHalfSpaceField.toFun
  coe_injective := fun f g h => by cases f; cases g; congr
/-- Pointwise extensionality for `SmoothHalfSpaceField`. -/
@[ext] theorem SmoothHalfSpaceField.ext {f g : SmoothHalfSpaceField V} (h : ∀ x, f x = g x) :
    f = g := DFunLike.ext f g h
@[simp] theorem SmoothHalfSpaceField.coe_mk (f : Set.Ioi (0 : ℝ) × V → ℂ)
    (hf : ContDiffOn ℝ ∞ (extendZeroHalf f) (posHalfSpace V)) :
    ((SmoothHalfSpaceField.mk f hf : SmoothHalfSpaceField V) : Set.Ioi (0 : ℝ) × V → ℂ) = f := rfl
private theorem SmoothHalfSpaceField.coe_eq_toFun (f : SmoothHalfSpaceField V) :
    (f : Set.Ioi (0 : ℝ) × V → ℂ) = f.toFun := rfl
private theorem diffAt_posHalfSpace (f : SmoothHalfSpaceField V) {t : ℝ} (ht : 0 < t) (v : V) :
    DifferentiableAt ℝ (extendZeroHalf f.toFun) (t, v) :=
  (f.smooth'.contDiffAt (isOpen_posHalfSpace.mem_nhds (mem_posHalfSpace ht))).differentiableAt
    (by simp)
instance instZeroSmoothHalf : Zero (SmoothHalfSpaceField V) :=
  ⟨⟨0, (by exact smooth_of_eq (fun _ _ => rfl) contDiffOn_const)⟩⟩
instance : IsZeroApply (SmoothHalfSpaceField V) where zero_apply _ := rfl
instance instAddSmoothHalf : Add (SmoothHalfSpaceField V) :=
  ⟨fun f g => ⟨f.toFun + g.toFun, by rw [extendZeroHalf_add]; exact f.smooth'.add g.smooth'⟩⟩
instance : IsAddApply (SmoothHalfSpaceField V) where add_apply _ _ _ := rfl
instance instNegSmoothHalf : Neg (SmoothHalfSpaceField V) :=
  ⟨fun f => ⟨-f.toFun,
    (by exact smooth_of_eq (fun t _ => by simp [extendZeroHalf_pos t.2]) f.smooth'.neg)⟩⟩
instance : IsNegApply (SmoothHalfSpaceField V) where neg_apply _ _ := rfl
instance instSubSmoothHalf : Sub (SmoothHalfSpaceField V) :=
  ⟨fun f g => ⟨f.toFun - g.toFun, by
    refine smooth_of_eq ?_ (f.smooth'.sub g.smooth')
    intro t _; simp [extendZeroHalf_pos t.2]⟩⟩
instance : IsSubApply (SmoothHalfSpaceField V) where sub_apply _ _ _ := rfl
instance instNSMulSmoothHalf : SMul ℕ (SmoothHalfSpaceField V) :=
  ⟨fun n f => ⟨n • f.toFun, by
    refine smooth_of_eq ?_ ((contDiffOn_const (c := (n : ℂ))).smul f.smooth')
    intro t _; simp [extendZeroHalf_pos t.2, nsmul_eq_mul]⟩⟩
instance : IsSMulApply ℕ (SmoothHalfSpaceField V) where smul_apply _ _ _ := rfl
instance instZSMulSmoothHalf : SMul ℤ (SmoothHalfSpaceField V) :=
  ⟨fun n f => ⟨n • f.toFun, by
    refine smooth_of_eq ?_ ((contDiffOn_const (c := (n : ℂ))).smul f.smooth')
    intro t _; simp [extendZeroHalf_pos t.2, zsmul_eq_mul]⟩⟩
instance : IsSMulApply ℤ (SmoothHalfSpaceField V) where smul_apply _ _ _ := rfl
instance instSMulSmoothHalf : SMul ℂ (SmoothHalfSpaceField V) :=
  ⟨fun c f => ⟨c • f.toFun, by rw [extendZeroHalf_smul]; exact contDiffOn_const.smul f.smooth'⟩⟩
instance : IsSMulApply ℂ (SmoothHalfSpaceField V) where smul_apply _ _ _ := rfl
instance : AddCommGroup (SmoothHalfSpaceField V) :=
  DFunLike.coe_injective.addCommGroup (M₂ := Set.Ioi (0 : ℝ) × V → ℂ) _ (by ext; simp)
    (fun _ _ => by ext; simp) (fun _ => by ext; simp) (fun _ _ => by ext; simp)
    (fun _ _ => by ext; simp) (fun _ _ => by ext; simp)
instance : Module ℂ (SmoothHalfSpaceField V) := DFunLike.coe_injective.module ℂ
  { toFun := (⇑), map_add' := fun _ _ => by ext; simp, map_zero' := by ext; simp }
  (fun _ _ => by ext; simp)

/-- Pointwise multiplication of two smooth fields in `SmoothHalfSpaceField V`. -/
def mulHalf (g f : SmoothHalfSpaceField V) : SmoothHalfSpaceField V where
  toFun := g.toFun * f.toFun
  smooth' := smooth_of_eq (fun t _ => by simp [extendZeroHalf_pos t.2]) (g.smooth'.mul f.smooth')
@[simp] theorem mulHalf_apply (g f : SmoothHalfSpaceField V) (x : Set.Ioi (0 : ℝ) × V) :
    mulHalf g f x = g x * f x := by rfl
/-- Constant smooth field on `(0, ∞) × V`. -/
def constHalf (c : ℂ) : SmoothHalfSpaceField V where
  toFun _ := c
  smooth' := smooth_of_eq (fun _ _ => rfl) (contDiffOn_const (c := c))
@[simp] theorem constHalf_apply (c : ℂ) (x : Set.Ioi (0 : ℝ) × V) :
    constHalf c x = c := by rfl
/-- Time coordinate function `(t, v) ↦ t` in `SmoothHalfSpaceField V`. -/
def tCoordHalf : SmoothHalfSpaceField V where
  toFun x := (x.1.1 : ℂ)
  smooth' := smooth_of_eq (fun _ _ => rfl)
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffOn
@[simp] theorem tCoordHalf_apply (x : Set.Ioi (0 : ℝ) × V) :
    tCoordHalf x = (x.1.1 : ℂ) := by rfl
/-- Linear real spatial coordinate `(t, v) ↦ L v` in `SmoothHalfSpaceField V`. -/
def linearRealHalf (L : V →L[ℝ] ℝ) : SmoothHalfSpaceField V where
  toFun x := (L x.2 : ℂ)
  smooth' := smooth_of_eq (fun _ _ => rfl)
    (Complex.ofRealCLM.contDiff.comp (L.contDiff.comp contDiff_snd)).contDiffOn
@[simp] theorem linearRealHalf_apply (L : V →L[ℝ] ℝ) (x : Set.Ioi (0 : ℝ) × V) :
    linearRealHalf L x = (L x.2 : ℂ) := by rfl
/-- Reciprocal time function `(t, v) ↦ t⁻¹` in `SmoothHalfSpaceField V`. -/
def invTCoordHalf : SmoothHalfSpaceField V where
  toFun x := (x.1.1 : ℂ)⁻¹
  smooth' := smooth_of_eq (fun _ _ => rfl)
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffOn.inv fun _ hx =>
      Complex.ofReal_ne_zero.mpr ((posHalfSpace_def V ▸ hx).1).ne')
@[simp] theorem invTCoordHalf_apply (x : Set.Ioi (0 : ℝ) × V) :
    invTCoordHalf x = (x.1.1 : ℂ)⁻¹ := by rfl
/-- Complex power-law weight `(t, v) ↦ t ^ ξ` in `SmoothHalfSpaceField V`. -/
def tPowHalf (ξ : ℂ) : SmoothHalfSpaceField V where
  toFun x := (x.1.1 : ℂ) ^ ξ
  smooth' := by
    refine smooth_of_eq (fun t _ => ?_)
      (((Complex.contDiff_exp.comp ((contDiff_id (𝕜 := ℂ)).mul
        (contDiff_const (c := ξ)))).restrict_scalars ℝ).comp_contDiffOn
          (Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiffOn_log.comp
            contDiff_fst.contDiffOn fun _ hx => ((posHalfSpace_def V ▸ hx).1).ne')))
    dsimp only
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr t.2.ne'),
      ← Complex.ofReal_log t.2.le]; rfl
@[simp] theorem tPowHalf_apply (ξ : ℂ) (x : Set.Ioi (0 : ℝ) × V) :
    tPowHalf ξ x = (x.1.1 : ℂ) ^ ξ := by rfl

/-- Left multiplication by `g` as a `ℂ`-linear endomorphism of `SmoothHalfSpaceField V`. -/
def mulLeftHalf (g : SmoothHalfSpaceField V) : Module.End ℂ (SmoothHalfSpaceField V) where
  toFun := mulHalf g
  map_add' _ _ := by ext x; simp [add_apply, mul_add]
  map_smul' _ _ := by ext x; simp [smul_apply, smul_eq_mul]; ring
@[simp] theorem mulLeftHalf_apply (g f : SmoothHalfSpaceField V) (x : Set.Ioi (0 : ℝ) × V) :
    mulLeftHalf g f x = g x * f x := by rfl
theorem mulLeftHalf_const (c : ℂ) :
    mulLeftHalf (constHalf c : SmoothHalfSpaceField V) = c • (1 : Module.End ℂ _) := by
  ext1 f; ext x; simp [smul_apply, smul_eq_mul]
theorem mulLeftHalf_comm (g h : SmoothHalfSpaceField V) :
    mulLeftHalf g * mulLeftHalf h = mulLeftHalf h * mulLeftHalf g := by
  ext1 f; ext x; simp [mul_apply_eq_comp]; ring
theorem mulLeftHalf_mul (g h : SmoothHalfSpaceField V) :
    mulLeftHalf g * mulLeftHalf h = mulLeftHalf (mulHalf g h) := by
  ext1 f; ext x; simp [mul_apply_eq_comp]; ring
theorem mulLeftHalf_tCoord_invTCoord : (mulLeftHalf tCoordHalf :
    Module.End ℂ (SmoothHalfSpaceField V)) * mulLeftHalf invTCoordHalf = 1 := by
  ext1 f; ext ⟨⟨t, ht⟩, v⟩; simp [mul_apply_eq_comp, Complex.ofReal_ne_zero.mpr ht.ne']

/-- Directional derivative along `dir : ℝ × V` on `SmoothHalfSpaceField V`. -/
def derivHalf (dir : ℝ × V) : Module.End ℂ (SmoothHalfSpaceField V) where
  toFun f := ⟨fun x => fderiv ℝ (extendZeroHalf f.toFun) (x.1.1, x.2) dir,
    smooth_of_eq (fun _ _ => rfl) (contDiffOn_fderiv_dir isOpen_posHalfSpace f.smooth' dir)⟩
  map_add' f g := by
    ext ⟨⟨t, ht⟩, v⟩; simp only [SmoothHalfSpaceField.coe_mk, add_apply]
    rw [show (f + g).toFun = f.toFun + g.toFun from by rfl, extendZeroHalf_add,
      fderiv_add (diffAt_posHalfSpace f ht v) (diffAt_posHalfSpace g ht v)]; rfl
  map_smul' c f := by
    ext ⟨⟨t, ht⟩, v⟩; simp only [SmoothHalfSpaceField.coe_mk, RingHom.id_apply, smul_apply]
    rw [show (c • f).toFun = c • f.toFun from by rfl, extendZeroHalf_smul,
      fderiv_const_smul (diffAt_posHalfSpace f ht v) c]; rfl
@[simp] theorem derivHalf_apply (dir : ℝ × V) (f : SmoothHalfSpaceField V) (x) :
    derivHalf dir f x = fderiv ℝ (extendZeroHalf f.toFun) (x.1.1, x.2) dir := by rfl

private theorem derivHalf_eq_deriv_line (f : SmoothHalfSpaceField V) (t : Set.Ioi (0 : ℝ))
    (v : V) (d : ℝ × V) {γ : ℝ → ℝ × V} {t₀ : ℝ}
    (hγ : HasDerivAt γ d t₀) (hγ0 : γ t₀ = (t.1, v)) :
    derivHalf d f (t, v) = deriv (fun s => extendZeroHalf f.toFun (γ s)) t₀ :=
  (hasDerivAt_dir isOpen_posHalfSpace f.smooth' (mem_posHalfSpace t.2) hγ hγ0).deriv.symm
private theorem extendZeroHalf_line_eventuallyEq (f : SmoothHalfSpaceField V) {t : ℝ}
    (ht : 0 < t) (v : V) (d : ℝ × V) {g : ℝ → ℂ}
    (hg : ∀ (s : ℝ) (hs : 0 < t + s * d.1), f (⟨t + s * d.1, hs⟩, v + s • d.2) = g s) :
    (fun s : ℝ => extendZeroHalf f.toFun ((t, v) + s • d)) =ᶠ[𝓝 0] g := by
  filter_upwards [(hasDerivAt_lineHalf (t, v) d).continuousAt.preimage_mem_nhds
    (isOpen_posHalfSpace.mem_nhds (by simpa using mem_posHalfSpace ht))] with s hs
  have hs' : 0 < t + s * d.1 := by simpa [posHalfSpace_def] using hs
  change extendZeroHalf f.toFun (t + s * d.1, v + s • d.2) = g s
  rw [extendZeroHalf_pos hs', ← SmoothHalfSpaceField.coe_eq_toFun, hg s hs']
theorem derivHalf_comm (d₁ d₂ : ℝ × V) :
    (derivHalf d₁ : Module.End ℂ (SmoothHalfSpaceField V)) * derivHalf d₂ =
      derivHalf d₂ * derivHalf d₁ := by
  ext1 f; ext ⟨⟨t, ht⟩, v⟩
  have hev (a b : ℝ × V) : (fun s : ℝ => extendZeroHalf (derivHalf b f).toFun ((t, v) + s • a))
      =ᶠ[𝓝 0] fun s => fderiv ℝ (extendZeroHalf f.toFun) ((t, v) + s • a) b :=
    extendZeroHalf_line_eventuallyEq (derivHalf b f) ht v a fun _ _ => rfl
  change derivHalf d₁ (derivHalf d₂ f) (⟨t, ht⟩, v) = derivHalf d₂ (derivHalf d₁ f) (⟨t, ht⟩, v)
  rw [derivHalf_eq_deriv_line _ ⟨t, ht⟩ v d₁ (hasDerivAt_lineHalf (t, v) d₁) (by simp),
    derivHalf_eq_deriv_line _ ⟨t, ht⟩ v d₂ (hasDerivAt_lineHalf (t, v) d₂) (by simp),
    (hev d₁ d₂).deriv_eq, (hev d₂ d₁).deriv_eq]
  exact snd_fderiv_dir_symm isOpen_posHalfSpace f.smooth' (mem_posHalfSpace (v := v) ht) d₁ d₂
    (hasDerivAt_lineHalf (t, v) d₁) (hasDerivAt_lineHalf (t, v) d₂) (by simp) (by simp)
theorem derivHalf_mulHalf (d : ℝ × V) (g f : SmoothHalfSpaceField V) :
    derivHalf d (mulHalf g f) = mulHalf (derivHalf d g) f + mulHalf g (derivHalf d f) := by
  ext ⟨⟨t, ht⟩, v⟩; simp only [derivHalf_apply, add_apply, mulHalf_apply]
  have heq : extendZeroHalf (mulHalf g f).toFun =
      extendZeroHalf g.toFun * extendZeroHalf f.toFun := by
    ext x; unfold mulHalf; by_cases hx : 0 < x.1 <;> simp [extendZeroHalf_def, hx]
  rw [heq, fderiv_mul (diffAt_posHalfSpace g ht v) (diffAt_posHalfSpace f ht v)]
  simp only [add_apply, smul_apply, smul_eq_mul, extendZeroHalf_pos ht,
    SmoothHalfSpaceField.coe_eq_toFun]; ring
theorem derivHalf_mulLeft (d : ℝ × V) (g : SmoothHalfSpaceField V) :
    (derivHalf d : Module.End ℂ _) * mulLeftHalf g =
      mulLeftHalf g * derivHalf d + mulLeftHalf (derivHalf d g) := by
  ext1 f; ext x; simp only [mul_apply_eq_comp, LinearMap.add_apply, add_apply, mulLeftHalf_apply]
  change derivHalf d (mulHalf g f) x = g x * derivHalf d f x + derivHalf d g x * f x
  rw [derivHalf_mulHalf]; simp only [add_apply, mulHalf_apply]; ring
theorem derivHalf_constHalf (d : ℝ × V) (c : ℂ) :
    (derivHalf d : Module.End ℂ _) (constHalf c) = 0 := by
  ext ⟨⟨t, ht⟩, v⟩; rw [derivHalf_apply, (extendZeroHalf_eventuallyEq_pos
    (f := (constHalf c : SmoothHalfSpaceField V).toFun) (g := fun _ => c) ht v
    (fun _ _ => rfl)).fderiv_eq]; simp
private theorem derivHalf_of_clm (d : ℝ × V) (f : SmoothHalfSpaceField V)
    (φ : ℝ × V →L[ℝ] ℂ) (hf : ∀ (t : Set.Ioi (0 : ℝ)) (v : V), f (t, v) = φ (t.1, v)) :
    (derivHalf d : Module.End ℂ _) f = constHalf (φ d) := by
  ext ⟨⟨t, ht⟩, v⟩
  rw [derivHalf_apply, (extendZeroHalf_eventuallyEq_pos ht v fun t' v' => by
    rw [← SmoothHalfSpaceField.coe_eq_toFun, hf t' v']).fderiv_eq, φ.fderiv]; rfl
theorem derivHalf_tCoordHalf (d : ℝ × V) :
    (derivHalf d : Module.End ℂ _) tCoordHalf = constHalf (d.1 : ℂ) :=
  derivHalf_of_clm d tCoordHalf (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ V))
    (fun _ _ => rfl)
theorem derivHalf_linearRealHalf (d : ℝ × V) (L : V →L[ℝ] ℝ) :
    (derivHalf d : Module.End ℂ _) (linearRealHalf L) = constHalf ((L d.2 : ℝ) : ℂ) :=
  derivHalf_of_clm d (linearRealHalf L)
    (Complex.ofRealCLM.comp (L.comp (ContinuousLinearMap.snd ℝ ℝ V))) (fun _ _ => rfl)
theorem derivHalf_tPowHalf (d : ℝ × V) (ξ : ℂ) :
    (derivHalf d : Module.End ℂ _) (tPowHalf ξ) =
      (ξ * (d.1 : ℂ)) • mulHalf invTCoordHalf (tPowHalf ξ) := by
  ext ⟨⟨t, ht⟩, v⟩
  have hev := extendZeroHalf_line_eventuallyEq (tPowHalf ξ : SmoothHalfSpaceField V) ht v d
    (g := fun s : ℝ => ((t : ℂ) + (s : ℂ) * (d.1 : ℂ)) ^ ξ) (fun s _ => by simp [tPowHalf_apply])
  have hd_in : HasDerivAt (fun s : ℝ => (t : ℂ) + (s : ℂ) * (d.1 : ℂ)) (d.1 : ℂ) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (d.1 : ℂ)).const_add (t : ℂ)
  have hd_pow : HasDerivAt (fun z : ℂ => z ^ ξ) (ξ * (t : ℂ) ^ (ξ - 1))
      ((t : ℂ) + ((0 : ℝ) : ℂ) * (d.1 : ℂ)) := by
    simpa using
      (Complex.hasStrictDerivAt_cpow_const (Complex.ofReal_mem_slitPlane.2 ht)).hasDerivAt
  rw [derivHalf_eq_deriv_line _ ⟨t, ht⟩ v d (hasDerivAt_lineHalf (t, v) d) (by simp),
    hev.deriv_eq, (by simpa [Function.comp_def, smul_eq_mul] using hd_pow.scomp 0 hd_in :
      HasDerivAt (fun s : ℝ => ((t : ℂ) + (s : ℂ) * (d.1 : ℂ)) ^ ξ)
        ((d.1 : ℂ) * (ξ * (t : ℂ) ^ (ξ - 1))) 0).deriv]
  simp only [smul_apply, smul_eq_mul, mulHalf_apply, invTCoordHalf_apply, tPowHalf_apply]
  rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.cpow_one]; ring
private theorem derivHalf_mulLeft_const {d : ℝ × V} {g : SmoothHalfSpaceField V} {c : ℂ}
    (hg : derivHalf d g = constHalf c) :
    (derivHalf d : Module.End ℂ _) * mulLeftHalf g = mulLeftHalf g * derivHalf d + c • 1 := by
  rw [derivHalf_mulLeft, hg, mulLeftHalf_const]

end SmoothHalf

/-! ### 2D Smooth Fields `(0, ∞) × ℝ` -/

/-- Open upper half-plane `(0, ∞) × ℝ` in `(t, q)` space. -/
abbrev posDomain2 : Set (ℝ × ℝ) := posHalfSpace ℝ
/-- Zero-extension of a function on `(0, ∞) × ℝ` to `ℝ × ℝ`. -/
abbrev extendZero2 : (Set.Ioi (0 : ℝ) × ℝ → ℂ) → (ℝ × ℝ → ℂ) := extendZeroHalf
/-- Space of smooth (`C^∞`) complex-valued fields on `(0, ∞) × ℝ`. -/
abbrev SmoothPosField2 : Type := SmoothHalfSpaceField ℝ
/-- Pointwise multiplication of two smooth fields in `SmoothPosField2`. -/
abbrev mul2 : SmoothPosField2 → SmoothPosField2 → SmoothPosField2 := mulHalf
/-- Constant smooth field on `(0, ∞) × ℝ`. -/
abbrev const2 : ℂ → SmoothPosField2 := constHalf
/-- Coordinate function `(t, q) ↦ t` in `SmoothPosField2`. -/
abbrev tCoord2 : SmoothPosField2 := tCoordHalf
/-- Coordinate function `(t, q) ↦ q` in `SmoothPosField2`. -/
def qCoord2 : SmoothPosField2 := linearRealHalf (ContinuousLinearMap.id ℝ ℝ)
@[simp] theorem qCoord2_apply (x : Set.Ioi (0 : ℝ) × ℝ) : qCoord2 x = (x.2 : ℂ) := by rfl
/-- Reciprocal time function `(t, q) ↦ t⁻¹` in `SmoothPosField2`. -/
abbrev invTCoord2 : SmoothPosField2 := invTCoordHalf
/-- Complex power-law weight `(t, q) ↦ t ^ ξ` in `SmoothPosField2`. -/
abbrev tPow2 : ℂ → SmoothPosField2 := tPowHalf
/-- Left multiplication by `g` as a `ℂ`-linear endomorphism of `SmoothPosField2`. -/
abbrev mulLeft2 : SmoothPosField2 → Module.End ℂ SmoothPosField2 := mulLeftHalf
/-- Multiplication by `t` on `SmoothPosField2`. -/
def mulT2 : Module.End ℂ SmoothPosField2 := mulLeft2 tCoord2
/-- Multiplication by `q` on `SmoothPosField2`. -/
def mulQ2 : Module.End ℂ SmoothPosField2 := mulLeft2 qCoord2
/-- Multiplication by `t⁻¹` on `SmoothPosField2`. -/
def mulInvT2 : Module.End ℂ SmoothPosField2 := mulLeft2 invTCoord2
@[simp] theorem mulT2_apply (f : SmoothPosField2) (x) : mulT2 f x = (x.1.1 : ℂ) * f x := by rfl
@[simp] theorem mulQ2_apply (f : SmoothPosField2) (x) : mulQ2 f x = (x.2 : ℂ) * f x := by rfl
@[simp] theorem mulInvT2_apply (f : SmoothPosField2) (x : Set.Ioi (0 : ℝ) × ℝ) :
    mulInvT2 f x = (x.1.1 : ℂ)⁻¹ * f x := by rfl
/-- Time partial derivative `∂_t` as a `ℂ`-linear endomorphism of `SmoothPosField2`. -/
def dt2End : Module.End ℂ SmoothPosField2 := derivHalf (1, (0 : ℝ))
/-- Spatial momentum derivative `∂_q` as a `ℂ`-linear endomorphism of `SmoothPosField2`. -/
def dq2End : Module.End ℂ SmoothPosField2 := derivHalf (0, (1 : ℝ))
/-- Second momentum derivative `∂_q^2` as a `ℂ`-linear endomorphism of `SmoothPosField2`. -/
def dq2sqEnd : Module.End ℂ SmoothPosField2 := dq2End * dq2End

@[simp] theorem dt2End_apply (f : SmoothPosField2) (x : Set.Ioi (0 : ℝ) × ℝ) :
    dt2End f x = dt2 (extendZero2 f.toFun) x.1.1 x.2 := by
  rw [dt2End, dt2_def, derivHalf_eq_deriv_line f x.1 x.2 (1, 0)
    ((hasDerivAt_id x.1.1).prodMk (hasDerivAt_const x.1.1 x.2)) rfl]; rfl
@[simp] theorem dq2End_apply (f : SmoothPosField2) (x : Set.Ioi (0 : ℝ) × ℝ) :
    dq2End f x = dq2 (extendZero2 f.toFun) x.1.1 x.2 := by
  rw [dq2End, dq2_def, derivHalf_eq_deriv_line f x.1 x.2 (0, 1)
    ((hasDerivAt_const x.2 x.1.1).prodMk (hasDerivAt_id x.2)) rfl]; rfl
@[simp] theorem dq2sqEnd_apply (f : SmoothPosField2) (x : Set.Ioi (0 : ℝ) × ℝ) :
    dq2sqEnd f x = dq2sq (extendZero2 f.toFun) x.1.1 x.2 := by
  rw [dq2sqEnd, mul_apply_eq_comp, dq2End_apply, dq2_def, dq2sq_def]; congr 1; ext r
  rw [extendZero2, extendZeroHalf_pos x.1.2, ← SmoothHalfSpaceField.coe_eq_toFun, dq2End_apply]
theorem dt2End_dq2End : dt2End * dq2End = dq2End * dt2End := derivHalf_comm _ _

/-! ### 3D Smooth Fields `(0, ∞) × ℝ × ℝ` -/

/-- Open half-space `(0, ∞) × ℝ × ℝ` in `(t, q, p)` space. -/
abbrev posDomain3 : Set (ℝ × ℝ × ℝ) := posHalfSpace (ℝ × ℝ)
/-- Zero-extension of a function on `(0, ∞) × ℝ × ℝ` to `ℝ × ℝ × ℝ`. -/
abbrev extendZero3 : (Set.Ioi (0 : ℝ) × ℝ × ℝ → ℂ) → (ℝ × ℝ × ℝ → ℂ) := extendZeroHalf
/-- Space of smooth (`C^∞`) complex-valued fields on `(0, ∞) × ℝ × ℝ`. -/
abbrev SmoothPosField3 : Type := SmoothHalfSpaceField (ℝ × ℝ)
/-- Pointwise multiplication of two smooth fields in `SmoothPosField3`. -/
abbrev mul3 : SmoothPosField3 → SmoothPosField3 → SmoothPosField3 := mulHalf
/-- Constant smooth field on `(0, ∞) × ℝ × ℝ`. -/
abbrev const3 : ℂ → SmoothPosField3 := constHalf
/-- Coordinate function `(t, q, p) ↦ t` in `SmoothPosField3`. -/
abbrev tCoord3 : SmoothPosField3 := tCoordHalf
/-- Coordinate function `(t, q, p) ↦ q` in `SmoothPosField3`. -/
def qCoord3 : SmoothPosField3 := linearRealHalf (ContinuousLinearMap.fst ℝ ℝ ℝ)
/-- Coordinate function `(t, q, p) ↦ p` in `SmoothPosField3`. -/
def pCoord3 : SmoothPosField3 := linearRealHalf (ContinuousLinearMap.snd ℝ ℝ ℝ)
@[simp] theorem qCoord3_apply (x : Set.Ioi (0 : ℝ) × ℝ × ℝ) : qCoord3 x = (x.2.1 : ℂ) := by rfl
@[simp] theorem pCoord3_apply (x : Set.Ioi (0 : ℝ) × ℝ × ℝ) : pCoord3 x = (x.2.2 : ℂ) := by rfl
/-- Reciprocal time function `(t, q, p) ↦ t⁻¹` in `SmoothPosField3`. -/
abbrev invTCoord3 : SmoothPosField3 := invTCoordHalf
/-- Complex power-law weight `(t, q, p) ↦ t ^ ξ` in `SmoothPosField3`. -/
abbrev tPow3 : ℂ → SmoothPosField3 := tPowHalf
/-- Left multiplication by `g` as a `ℂ`-linear endomorphism of `SmoothPosField3`. -/
abbrev mulLeft3 : SmoothPosField3 → Module.End ℂ SmoothPosField3 := mulLeftHalf
/-- Multiplication by `t` on `SmoothPosField3`. -/
def mulT3 : Module.End ℂ SmoothPosField3 := mulLeft3 tCoord3
/-- Multiplication by `q` on `SmoothPosField3`. -/
def mulQ3 : Module.End ℂ SmoothPosField3 := mulLeft3 qCoord3
/-- Multiplication by `p` on `SmoothPosField3`. -/
def mulP3 : Module.End ℂ SmoothPosField3 := mulLeft3 pCoord3
/-- Multiplication by `t⁻¹` on `SmoothPosField3`. -/
def mulInvT3 : Module.End ℂ SmoothPosField3 := mulLeft3 invTCoord3
@[simp] theorem mulT3_apply (f : SmoothPosField3) (x) : mulT3 f x = (x.1.1 : ℂ) * f x := by rfl
@[simp] theorem mulQ3_apply (f : SmoothPosField3) (x) : mulQ3 f x = (x.2.1 : ℂ) * f x := by rfl
@[simp] theorem mulP3_apply (f : SmoothPosField3) (x) : mulP3 f x = (x.2.2 : ℂ) * f x := by rfl
@[simp] theorem mulInvT3_apply (f : SmoothPosField3) (x : Set.Ioi (0 : ℝ) × ℝ × ℝ) :
    mulInvT3 f x = (x.1.1 : ℂ)⁻¹ * f x := by rfl
/-- Time partial derivative `∂_t` as a `ℂ`-linear endomorphism of `SmoothPosField3`. -/
def dt3End : Module.End ℂ SmoothPosField3 := derivHalf (1, (0, 0))
/-- Parallel momentum derivative `∂_q` as a `ℂ`-linear endomorphism of `SmoothPosField3`. -/
def dq3End : Module.End ℂ SmoothPosField3 := derivHalf (0, (1, 0))
/-- Transverse momentum derivative `∂_p` as a `ℂ`-linear endomorphism of `SmoothPosField3`. -/
def dp3End : Module.End ℂ SmoothPosField3 := derivHalf (0, (0, 1))
/-- Second parallel momentum derivative `∂_q^2` on `SmoothPosField3`. -/
def dq3sqEnd : Module.End ℂ SmoothPosField3 := dq3End * dq3End
/-- Second transverse momentum derivative `∂_p^2` on `SmoothPosField3`. -/
def dp3sqEnd : Module.End ℂ SmoothPosField3 := dp3End * dp3End

@[simp] theorem dt3End_apply (f : SmoothPosField3) (x : Set.Ioi (0 : ℝ) × ℝ × ℝ) :
    dt3End f x = dt3 (extendZero3 f.toFun) x.1.1 x.2.1 x.2.2 := by
  rw [dt3End, dt3_def, derivHalf_eq_deriv_line f x.1 (x.2.1, x.2.2) (1, (0, 0))
    ((hasDerivAt_id x.1.1).prodMk (hasDerivAt_const x.1.1 (x.2.1, x.2.2))) rfl]; rfl
@[simp] theorem dq3End_apply (f : SmoothPosField3) (x : Set.Ioi (0 : ℝ) × ℝ × ℝ) :
    dq3End f x = dq3 (extendZero3 f.toFun) x.1.1 x.2.1 x.2.2 := by
  rw [dq3End, dq3_def, derivHalf_eq_deriv_line f x.1 (x.2.1, x.2.2) (0, (1, 0))
    ((hasDerivAt_const x.2.1 x.1.1).prodMk
      ((hasDerivAt_id x.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2))) rfl]; rfl
@[simp] theorem dp3End_apply (f : SmoothPosField3) (x : Set.Ioi (0 : ℝ) × ℝ × ℝ) :
    dp3End f x = dp3 (extendZero3 f.toFun) x.1.1 x.2.1 x.2.2 := by
  rw [dp3End, dp3_def, derivHalf_eq_deriv_line f x.1 (x.2.1, x.2.2) (0, (0, 1))
    ((hasDerivAt_const x.2.2 x.1.1).prodMk
      ((hasDerivAt_const x.2.2 x.2.1).prodMk (hasDerivAt_id x.2.2))) rfl]; rfl
@[simp] theorem dq3sqEnd_apply (f : SmoothPosField3) (x : Set.Ioi (0 : ℝ) × ℝ × ℝ) :
    dq3sqEnd f x = dq3sq (extendZero3 f.toFun) x.1.1 x.2.1 x.2.2 := by
  rw [dq3sqEnd, mul_apply_eq_comp, dq3End_apply, dq3_def, dq3sq_def]; congr 1; ext r
  rw [extendZero3, extendZeroHalf_pos x.1.2, ← SmoothHalfSpaceField.coe_eq_toFun, dq3End_apply]
@[simp] theorem dp3sqEnd_apply (f : SmoothPosField3) (x : Set.Ioi (0 : ℝ) × ℝ × ℝ) :
    dp3sqEnd f x = dp3sq (extendZero3 f.toFun) x.1.1 x.2.1 x.2.2 := by
  rw [dp3sqEnd, mul_apply_eq_comp, dp3End_apply, dp3_def, dp3sq_def]; congr 1; ext r
  rw [extendZero3, extendZeroHalf_pos x.1.2, ← SmoothHalfSpaceField.coe_eq_toFun, dp3End_apply]
theorem dt3End_dq3End : dt3End * dq3End = dq3End * dt3End := derivHalf_comm _ _
theorem dt3End_dp3End : dt3End * dp3End = dp3End * dt3End := derivHalf_comm _ _
theorem dq3End_dp3End : dq3End * dp3End = dp3End * dq3End := derivHalf_comm _ _

/-! ### Lifts of `mcGenOp` and `msGenOp` to `Module.End ℂ` -/

/-- Lift of `mcGenOp β par tag` to `Module.End ℂ SmoothPosField2`. -/
def mcGenEnd (β : ℂ) (par : OpParams) : MCGenTag → Module.End ℂ SmoothPosField2
  | .xm1 => -dt2End + par.xi • mulInvT2
  | .x0 => -mulT2 * dt2End + mulQ2 * dq2End + (-par.delta + par.xi + 1) • 1
  | .x1 => -(mulT2 * mulT2) * dt2End + (Complex.I * β) • (mulQ2 * dq2sqEnd) +
      (2 : ℂ) • (mulT2 * mulQ2 * dq2End) - (2 * Complex.I * (par.gamma - β)) • dq2End -
      (2 * par.delta - par.xi - 2) • mulT2
  | .ym1 => (-Complex.I) • mulQ2
  | .y0 => (-Complex.I) • (mulT2 * mulQ2) + β • (mulQ2 * dq2End) - (par.gamma - β) • 1
  | .y1 => (-Complex.I) • (mulT2 * mulT2 * mulQ2) + (2 * β) • (mulT2 * mulQ2 * dq2End) -
      (2 * Complex.I * β * (par.gamma - β)) • dq2End +
      (Complex.I * β ^ 2) • (mulQ2 * dq2sqEnd) - (2 * (par.gamma - β)) • mulT2

theorem mcGenEnd_apply (β : ℂ) (par : OpParams) (tag : MCGenTag) (f : SmoothPosField2)
    (t : Set.Ioi (0 : ℝ)) (q : ℝ) :
    mcGenEnd β par tag f (t, q) = mcGenOp β par tag (extendZero2 f.toFun) (t.1, q) := by
  cases tag <;> simp only [mcGenEnd, mcGenOp_def, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, one_apply_eq_self, add_apply,
    sub_apply, neg_apply, smul_apply, smul_eq_mul, dt2End_apply, dq2End_apply, dq2sqEnd_apply,
    mulT2_apply, mulQ2_apply, mulInvT2_apply, extendZeroHalf_pos t.2,
    ← SmoothHalfSpaceField.coe_eq_toFun, div_eq_mul_inv] <;> ring

/-- Lift of `msGenOp β mass par tag` to `Module.End ℂ SmoothPosField3`. -/
def msGenEnd (β mass : ℂ) (par : OpParams) : MSGenTag → Module.End ℂ SmoothPosField3
  | .xm1 => -dt3End + par.xi • mulInvT3
  | .x0 => -mulT3 * dt3End + mulQ3 * dq3End + (1 / 2 : ℂ) • (mulP3 * dp3End) +
      (-par.delta + par.xi + (3 / 2 : ℂ)) • 1
  | .x1 => -(mulT3 * mulT3) * dt3End + (Complex.I * β) • (mulQ3 * dq3sqEnd) +
      (2 : ℂ) • (mulT3 * mulQ3 * dq3End) - (2 * Complex.I * (par.gamma - β)) • dq3End +
      mulT3 * mulP3 * dp3End + (mass / 2) • dp3sqEnd - (2 * par.delta - par.xi - 3) • mulT3
  | .ym1 => (-Complex.I) • mulQ3
  | .y0 => (-Complex.I) • (mulT3 * mulQ3) + β • (mulQ3 * dq3End) - (par.gamma - β) • 1
  | .y1 => (-Complex.I) • (mulT3 * mulT3 * mulQ3) + (2 * β) • (mulT3 * mulQ3 * dq3End) -
      (2 * Complex.I * β * (par.gamma - β)) • dq3End +
      (Complex.I * β ^ 2) • (mulQ3 * dq3sqEnd) - (2 * (par.gamma - β)) • mulT3
  | .ypm => (-Complex.I) • mulP3
  | .ypp => (-Complex.I) • (mulT3 * mulP3) - (Complex.I * mass) • dp3End
  | .m0 => (-mass) • 1

theorem msGenEnd_apply (β mass : ℂ) (par : OpParams) (tag : MSGenTag) (f : SmoothPosField3)
    (t : Set.Ioi (0 : ℝ)) (q p : ℝ) :
    msGenEnd β mass par tag f (t, q, p) =
      msGenOp β mass par tag (extendZero3 f.toFun) (t.1, q, p) := by
  cases tag <;> simp only [msGenEnd, msGenOp_def, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, one_apply_eq_self, add_apply,
    sub_apply, neg_apply, smul_apply, smul_eq_mul, dt3End_apply, dq3End_apply, dp3End_apply,
    dq3sqEnd_apply, dp3sqEnd_apply, mulT3_apply, mulQ3_apply, mulP3_apply, mulInvT3_apply,
    extendZeroHalf_pos t.2, ← SmoothHalfSpaceField.coe_eq_toFun, div_eq_mul_inv] <;> ring

end SmoothPosFields

section AbstractLieAlgebras

/-- Abstract 6-dimensional meta-conformal Lie algebra $\mathfrak{mc}_1(\beta)$ over
$\mathbb{C}$ spanned by $\{X_{-1}, X_0, X_1, Y_{-1}, Y_0, Y_1\}$. -/
@[ext]
structure MetaConformalAlg (β : ℂ) : Type where
  /-- Coefficient of the time-translation generator $X_{-1}$. -/ xm1 : ℂ
  /-- Coefficient of the dilatation generator $X_0$. -/ x0 : ℂ
  /-- Coefficient of the special conformal generator $X_1$. -/ x1 : ℂ
  /-- Coefficient of the spatial-translation generator $Y_{-1}$. -/ ym1 : ℂ
  /-- Coefficient of the Galilean-like boost generator $Y_0$. -/ y0 : ℂ
  /-- Coefficient of the special bias generator $Y_1$. -/ y1 : ℂ

instance {β : ℂ} : Zero (MetaConformalAlg β) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance {β : ℂ} : Add (MetaConformalAlg β) :=
  ⟨fun a b => ⟨a.xm1 + b.xm1, a.x0 + b.x0, a.x1 + b.x1, a.ym1 + b.ym1, a.y0 + b.y0, a.y1 + b.y1⟩⟩
instance {β : ℂ} : Neg (MetaConformalAlg β) :=
  ⟨fun a => ⟨-a.xm1, -a.x0, -a.x1, -a.ym1, -a.y0, -a.y1⟩⟩
instance {β : ℂ} : Sub (MetaConformalAlg β) :=
  ⟨fun a b => ⟨a.xm1 - b.xm1, a.x0 - b.x0, a.x1 - b.x1, a.ym1 - b.ym1, a.y0 - b.y0, a.y1 - b.y1⟩⟩
instance {β : ℂ} : SMul ℕ (MetaConformalAlg β) :=
  ⟨fun n a => ⟨n • a.xm1, n • a.x0, n • a.x1, n • a.ym1, n • a.y0, n • a.y1⟩⟩
instance {β : ℂ} : SMul ℤ (MetaConformalAlg β) :=
  ⟨fun n a => ⟨n • a.xm1, n • a.x0, n • a.x1, n • a.ym1, n • a.y0, n • a.y1⟩⟩
instance {β : ℂ} : SMul ℂ (MetaConformalAlg β) :=
  ⟨fun c a => ⟨c * a.xm1, c * a.x0, c * a.x1, c * a.ym1, c * a.y0, c * a.y1⟩⟩
instance instAddCommGroupMC {β : ℂ} : AddCommGroup (MetaConformalAlg β) :=
  Function.Injective.addCommGroup
    (fun a : MetaConformalAlg β => (a.xm1, a.x0, a.x1, a.ym1, a.y0, a.y1))
    (by rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h; cases h; rfl) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
private theorem mc_zero_eq {β : ℂ} : (0 : MetaConformalAlg β) = ⟨0, 0, 0, 0, 0, 0⟩ := rfl
private theorem mc_add_eq {β : ℂ} (a b : MetaConformalAlg β) : a + b =
    ⟨a.xm1 + b.xm1, a.x0 + b.x0, a.x1 + b.x1, a.ym1 + b.ym1, a.y0 + b.y0, a.y1 + b.y1⟩ := rfl
instance instModuleMC {β : ℂ} : Module ℂ (MetaConformalAlg β) := Function.Injective.module ℂ
  { toFun := fun a : MetaConformalAlg β => (a.xm1, a.x0, a.x1, a.ym1, a.y0, a.y1)
    map_add' := fun _ _ => rfl, map_zero' := rfl }
  (by rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h; cases h; rfl) (fun _ _ => rfl)
private theorem mc_smul_eq {β : ℂ} (c : ℂ) (a : MetaConformalAlg β) :
    c • a = ⟨c * a.xm1, c * a.x0, c * a.x1, c * a.ym1, c * a.y0, c * a.y1⟩ := rfl
instance instBracketMC {β : ℂ} : Bracket (MetaConformalAlg β) (MetaConformalAlg β) where
  bracket a b :=
    ⟨a.x0 * b.xm1 - a.xm1 * b.x0, -2 * (a.xm1 * b.x1 - a.x1 * b.xm1),
      -(a.x0 * b.x1 - a.x1 * b.x0),
      -(a.xm1 * b.y0 - a.y0 * b.xm1) + (a.x0 * b.ym1 - a.ym1 * b.x0) -
        β * (a.ym1 * b.y0 - a.y0 * b.ym1),
      -2 * (a.xm1 * b.y1 - a.y1 * b.xm1) + 2 * (a.x1 * b.ym1 - a.ym1 * b.x1) -
        2 * β * (a.ym1 * b.y1 - a.y1 * b.ym1),
      -(a.x0 * b.y1 - a.y1 * b.x0) + (a.x1 * b.y0 - a.y0 * b.x1) -
        β * (a.y0 * b.y1 - a.y1 * b.y0)⟩
instance {β : ℂ} : LieRing (MetaConformalAlg β) where
  add_lie _ _ _ := by simp only [mc_add_eq, Bracket.bracket]; ext <;> dsimp only <;> ring
  lie_add _ _ _ := by simp only [mc_add_eq, Bracket.bracket]; ext <;> dsimp only <;> ring
  lie_self _ := by simp only [mc_zero_eq, Bracket.bracket]; ext <;> dsimp only <;> ring
  leibniz_lie _ _ _ := by simp only [mc_add_eq, Bracket.bracket]; ext <;> dsimp only <;> ring
instance {β : ℂ} : LieAlgebra ℂ (MetaConformalAlg β) where
  lie_smul _ _ _ := by simp only [mc_smul_eq, Bracket.bracket]; ext <;> dsimp only <;> ring

/-- Canonical basis element of `MetaConformalAlg β` indexed by `MCGenTag`. -/
def mcBasis (β : ℂ) : MCGenTag → MetaConformalAlg β
  | .xm1 => ⟨1, 0, 0, 0, 0, 0⟩ | .x0 => ⟨0, 1, 0, 0, 0, 0⟩ | .x1 => ⟨0, 0, 1, 0, 0, 0⟩
  | .ym1 => ⟨0, 0, 0, 1, 0, 0⟩ | .y0 => ⟨0, 0, 0, 0, 1, 0⟩ | .y1 => ⟨0, 0, 0, 0, 0, 1⟩

theorem mcAlg_eq_sum {β : ℂ} (a : MetaConformalAlg β) :
    a = a.xm1 • mcBasis β .xm1 + a.x0 • mcBasis β .x0 + a.x1 • mcBasis β .x1 +
      a.ym1 • mcBasis β .ym1 + a.y0 • mcBasis β .y0 + a.y1 • mcBasis β .y1 := by
  simp only [mcBasis, mc_smul_eq, mc_add_eq]; ext <;> dsimp only <;> ring

/-- Indexed generator $X_n$ ($n \in \{-1, 0, 1\}$) in `MetaConformalAlg β`. -/
def mcX (β : ℂ) : ℤ → MetaConformalAlg β
  | -1 => mcBasis β .xm1 | 0 => mcBasis β .x0 | 1 => mcBasis β .x1 | _ => 0
/-- Indexed generator $Y_n$ ($n \in \{-1, 0, 1\}$) in `MetaConformalAlg β`. -/
def mcY (β : ℂ) : ℤ → MetaConformalAlg β
  | -1 => mcBasis β .ym1 | 0 => mcBasis β .y0 | 1 => mcBasis β .y1 | _ => 0

theorem mcX_lie_mcX (β : ℂ) {n m : ℤ} (hn : -1 ≤ n ∧ n ≤ 1) (hm : -1 ≤ m ∧ m ≤ 1) :
    ⁅mcX β n, mcX β m⁆ = ((n - m : ℤ) : ℂ) • mcX β (n + m) := by
  rcases hn, hm with ⟨⟨_, _⟩, ⟨_, _⟩⟩; interval_cases n <;> interval_cases m <;>
    (simp only [mcX, mcBasis, mc_zero_eq, mc_smul_eq, Bracket.bracket]
     ext <;> push_cast <;> ring)
theorem mcX_lie_mcY (β : ℂ) {n m : ℤ} (hn : -1 ≤ n ∧ n ≤ 1) (hm : -1 ≤ m ∧ m ≤ 1) :
    ⁅mcX β n, mcY β m⁆ = ((n - m : ℤ) : ℂ) • mcY β (n + m) := by
  rcases hn, hm with ⟨⟨_, _⟩, ⟨_, _⟩⟩; interval_cases n <;> interval_cases m <;>
    (simp only [mcX, mcY, mcBasis, mc_zero_eq, mc_smul_eq, Bracket.bracket]
     ext <;> push_cast <;> ring)
theorem mcY_lie_mcY (β : ℂ) {n m : ℤ} (hn : -1 ≤ n ∧ n ≤ 1) (hm : -1 ≤ m ∧ m ≤ 1) :
    ⁅mcY β n, mcY β m⁆ = (β * ((n - m : ℤ) : ℂ)) • mcY β (n + m) := by
  rcases hn, hm with ⟨⟨_, _⟩, ⟨_, _⟩⟩; interval_cases n <;> interval_cases m <;>
    (simp only [mcY, mcBasis, mc_zero_eq, mc_smul_eq, Bracket.bracket]
     ext <;> push_cast <;> ring)

/-- Abstract 9-dimensional meta-Schrödinger Lie algebra $\mathfrak{msch}(\beta)$ over
$\mathbb{C}$ spanned by $\{X_{\pm 1}, X_0, Y_{\pm 1}^{(\parallel)}, Y_0^{(\parallel)},
Y_{\pm 1/2}^{(\perp)}, M_0\}$. -/
@[ext]
structure MetaSchrodingerAlg (β : ℂ) : Type where
  /-- Coefficient of $X_{-1}$. -/ xm1 : ℂ
  /-- Coefficient of $X_0$. -/ x0 : ℂ
  /-- Coefficient of $X_1$. -/ x1 : ℂ
  /-- Coefficient of $Y_{-1}^{(\parallel)}$. -/ ym1 : ℂ
  /-- Coefficient of $Y_0^{(\parallel)}$. -/ y0 : ℂ
  /-- Coefficient of $Y_1^{(\parallel)}$. -/ y1 : ℂ
  /-- Coefficient of $Y_{-1/2}^{(\perp)}$. -/ ypm : ℂ
  /-- Coefficient of $Y_{1/2}^{(\perp)}$. -/ ypp : ℂ
  /-- Coefficient of the central mass generator $M_0$. -/ m0 : ℂ

instance {β : ℂ} : Zero (MetaSchrodingerAlg β) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance {β : ℂ} : Add (MetaSchrodingerAlg β) :=
  ⟨fun a b => ⟨a.xm1 + b.xm1, a.x0 + b.x0, a.x1 + b.x1, a.ym1 + b.ym1, a.y0 + b.y0, a.y1 + b.y1,
    a.ypm + b.ypm, a.ypp + b.ypp, a.m0 + b.m0⟩⟩
instance {β : ℂ} : Neg (MetaSchrodingerAlg β) :=
  ⟨fun a => ⟨-a.xm1, -a.x0, -a.x1, -a.ym1, -a.y0, -a.y1, -a.ypm, -a.ypp, -a.m0⟩⟩
instance {β : ℂ} : Sub (MetaSchrodingerAlg β) :=
  ⟨fun a b => ⟨a.xm1 - b.xm1, a.x0 - b.x0, a.x1 - b.x1, a.ym1 - b.ym1, a.y0 - b.y0, a.y1 - b.y1,
    a.ypm - b.ypm, a.ypp - b.ypp, a.m0 - b.m0⟩⟩
instance {β : ℂ} : SMul ℕ (MetaSchrodingerAlg β) :=
  ⟨fun n a => ⟨n • a.xm1, n • a.x0, n • a.x1, n • a.ym1, n • a.y0, n • a.y1,
    n • a.ypm, n • a.ypp, n • a.m0⟩⟩
instance {β : ℂ} : SMul ℤ (MetaSchrodingerAlg β) :=
  ⟨fun n a => ⟨n • a.xm1, n • a.x0, n • a.x1, n • a.ym1, n • a.y0, n • a.y1,
    n • a.ypm, n • a.ypp, n • a.m0⟩⟩
instance {β : ℂ} : SMul ℂ (MetaSchrodingerAlg β) :=
  ⟨fun c a => ⟨c * a.xm1, c * a.x0, c * a.x1, c * a.ym1, c * a.y0, c * a.y1,
    c * a.ypm, c * a.ypp, c * a.m0⟩⟩
instance instAddCommGroupMS {β : ℂ} : AddCommGroup (MetaSchrodingerAlg β) :=
  Function.Injective.addCommGroup (fun a : MetaSchrodingerAlg β =>
    (a.xm1, a.x0, a.x1, a.ym1, a.y0, a.y1, a.ypm, a.ypp, a.m0))
    (by rintro ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ h; cases h; rfl) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
private theorem ms_zero_eq {β : ℂ} : (0 : MetaSchrodingerAlg β) = ⟨0,0,0,0,0,0,0,0,0⟩ := rfl
private theorem ms_add_eq {β : ℂ} (a b : MetaSchrodingerAlg β) : a + b =
    ⟨a.xm1 + b.xm1, a.x0 + b.x0, a.x1 + b.x1, a.ym1 + b.ym1, a.y0 + b.y0, a.y1 + b.y1,
      a.ypm + b.ypm, a.ypp + b.ypp, a.m0 + b.m0⟩ := rfl
private theorem ms_neg_eq {β : ℂ} (a : MetaSchrodingerAlg β) :
    -a = ⟨-a.xm1, -a.x0, -a.x1, -a.ym1, -a.y0, -a.y1, -a.ypm, -a.ypp, -a.m0⟩ := rfl
instance instModuleMS {β : ℂ} : Module ℂ (MetaSchrodingerAlg β) := Function.Injective.module ℂ
  { toFun := fun a : MetaSchrodingerAlg β =>
      (a.xm1, a.x0, a.x1, a.ym1, a.y0, a.y1, a.ypm, a.ypp, a.m0)
    map_add' := fun _ _ => rfl, map_zero' := rfl }
  (by rintro ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ h; cases h; rfl)
  (fun _ _ => rfl)
private theorem ms_smul_eq {β : ℂ} (c : ℂ) (a : MetaSchrodingerAlg β) : c • a =
    ⟨c * a.xm1, c * a.x0, c * a.x1, c * a.ym1, c * a.y0, c * a.y1, c * a.ypm, c * a.ypp,
      c * a.m0⟩ := rfl
instance instBracketMS {β : ℂ} :
    Bracket (MetaSchrodingerAlg β) (MetaSchrodingerAlg β) where
  bracket a b :=
    ⟨a.x0 * b.xm1 - a.xm1 * b.x0, -2 * (a.xm1 * b.x1 - a.x1 * b.xm1),
      -(a.x0 * b.x1 - a.x1 * b.x0),
      -(a.xm1 * b.y0 - a.y0 * b.xm1) + (a.x0 * b.ym1 - a.ym1 * b.x0) -
        β * (a.ym1 * b.y0 - a.y0 * b.ym1),
      -2 * (a.xm1 * b.y1 - a.y1 * b.xm1) + 2 * (a.x1 * b.ym1 - a.ym1 * b.x1) -
        2 * β * (a.ym1 * b.y1 - a.y1 * b.ym1),
      -(a.x0 * b.y1 - a.y1 * b.x0) + (a.x1 * b.y0 - a.y0 * b.x1) -
        β * (a.y0 * b.y1 - a.y1 * b.y0),
      (1 / 2 : ℂ) * (a.x0 * b.ypm - a.ypm * b.x0) - (a.xm1 * b.ypp - a.ypp * b.xm1),
      -(1 / 2 : ℂ) * (a.x0 * b.ypp - a.ypp * b.x0) + (a.x1 * b.ypm - a.ypm * b.x1),
      -(a.ypm * b.ypp - a.ypp * b.ypm)⟩
instance {β : ℂ} : LieRing (MetaSchrodingerAlg β) where
  add_lie _ _ _ := by simp only [ms_add_eq, Bracket.bracket]; ext <;> dsimp only <;> ring
  lie_add _ _ _ := by simp only [ms_add_eq, Bracket.bracket]; ext <;> dsimp only <;> ring
  lie_self _ := by simp only [ms_zero_eq, Bracket.bracket]; ext <;> dsimp only <;> ring
  leibniz_lie _ _ _ := by simp only [ms_add_eq, Bracket.bracket]; ext <;> dsimp only <;> ring
instance {β : ℂ} : LieAlgebra ℂ (MetaSchrodingerAlg β) where
  lie_smul _ _ _ := by simp only [ms_smul_eq, Bracket.bracket]; ext <;> dsimp only <;> ring

/-- Canonical basis element of `MetaSchrodingerAlg β` indexed by `MSGenTag`. -/
def msBasis (β : ℂ) : MSGenTag → MetaSchrodingerAlg β
  | .xm1 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩ | .x0 => ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | .x1 => ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩ | .ym1 => ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩
  | .y0 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩ | .y1 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩
  | .ypm => ⟨0, 0, 0, 0, 0, 0, 1, 0, 0⟩ | .ypp => ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩
  | .m0 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩

theorem msAlg_eq_sum {β : ℂ} (a : MetaSchrodingerAlg β) :
    a = a.xm1 • msBasis β .xm1 + a.x0 • msBasis β .x0 + a.x1 • msBasis β .x1 +
      a.ym1 • msBasis β .ym1 + a.y0 • msBasis β .y0 + a.y1 • msBasis β .y1 +
      a.ypm • msBasis β .ypm + a.ypp • msBasis β .ypp + a.m0 • msBasis β .m0 := by
  simp only [msBasis, ms_smul_eq, ms_add_eq]; ext <;> dsimp only <;> ring

/-- Indexed generator $X_n$ ($n \in \{-1, 0, 1\}$) in `MetaSchrodingerAlg β`. -/
def msX (β : ℂ) : ℤ → MetaSchrodingerAlg β
  | -1 => msBasis β .xm1 | 0 => msBasis β .x0 | 1 => msBasis β .x1 | _ => 0
/-- Indexed parallel generator $Y_n^{(\parallel)}$ ($n \in \{-1, 0, 1\}$) in
`MetaSchrodingerAlg β`. -/
def msYPar (β : ℂ) : ℤ → MetaSchrodingerAlg β
  | -1 => msBasis β .ym1 | 0 => msBasis β .y0 | 1 => msBasis β .y1 | _ => 0
/-- Indexed transverse generator $Y_k^{(\perp)}$ ($k \in \{-1/2, 1/2\}$) in
`MetaSchrodingerAlg β`. -/
def msYPerp (β : ℂ) (k : ℚ) : MetaSchrodingerAlg β :=
  if k = -1 / 2 then msBasis β .ypm else if k = 1 / 2 then msBasis β .ypp else 0
/-- Central mass generator $M_0$ in `MetaSchrodingerAlg β`. -/
def msM0 (β : ℂ) : MetaSchrodingerAlg β := msBasis β .m0

theorem msX_lie_msX (β : ℂ) {n m : ℤ} (hn : -1 ≤ n ∧ n ≤ 1) (hm : -1 ≤ m ∧ m ≤ 1) :
    ⁅msX β n, msX β m⁆ = ((n - m : ℤ) : ℂ) • msX β (n + m) := by
  rcases hn, hm with ⟨⟨_, _⟩, ⟨_, _⟩⟩; interval_cases n <;> interval_cases m <;>
    (simp only [msX, msBasis, ms_zero_eq, ms_smul_eq, Bracket.bracket]
     ext <;> push_cast <;> ring)
theorem msX_lie_msYPar (β : ℂ) {n m : ℤ} (hn : -1 ≤ n ∧ n ≤ 1) (hm : -1 ≤ m ∧ m ≤ 1) :
    ⁅msX β n, msYPar β m⁆ = ((n - m : ℤ) : ℂ) • msYPar β (n + m) := by
  rcases hn, hm with ⟨⟨_, _⟩, ⟨_, _⟩⟩; interval_cases n <;> interval_cases m <;>
    (simp only [msX, msYPar, msBasis, ms_zero_eq, ms_smul_eq, Bracket.bracket]
     ext <;> push_cast <;> ring)
theorem msYPar_lie_msYPar (β : ℂ) {n m : ℤ} (hn : -1 ≤ n ∧ n ≤ 1) (hm : -1 ≤ m ∧ m ≤ 1) :
    ⁅msYPar β n, msYPar β m⁆ = (β * ((n - m : ℤ) : ℂ)) • msYPar β (n + m) := by
  rcases hn, hm with ⟨⟨_, _⟩, ⟨_, _⟩⟩; interval_cases n <;> interval_cases m <;>
    (simp only [msYPar, msBasis, ms_zero_eq, ms_smul_eq, Bracket.bracket]
     ext <;> push_cast <;> ring)
theorem msX_lie_msYPerp (β : ℂ) {n : ℤ} (hn : -1 ≤ n ∧ n ≤ 1) {k : ℚ}
    (hk : k = -1 / 2 ∨ k = 1 / 2) :
    ⁅msX β n, msYPerp β k⁆ = ((n : ℂ) / 2 - (k : ℂ)) • msYPerp β ((n : ℚ) + k) := by
  rcases hn with ⟨_, _⟩; interval_cases n <;> rcases hk with rfl | rfl <;>
    (simp only [msX, msYPerp, msBasis, ms_zero_eq, ms_smul_eq, Bracket.bracket]; norm_num)
theorem msYPerp_lie (β : ℂ) : ⁅msYPerp β (-1 / 2), msYPerp β (1 / 2)⁆ = -msM0 β := by
  simp only [msYPerp, msM0, msBasis, ms_neg_eq, Bracket.bracket]; norm_num
theorem msYPar_lie_msYPerp (β : ℂ) (n : ℤ) (k : ℚ) : ⁅msYPar β n, msYPerp β k⁆ = 0 := by
  simp only [msYPar, msYPerp, msBasis, ms_zero_eq, Bracket.bracket]
  rcases (show n = -1 ∨ n = 0 ∨ n = 1 ∨ (n ≠ -1 ∧ n ≠ 0 ∧ n ≠ 1) by omega) with
    rfl | rfl | rfl | ⟨h1, h0, h2⟩ <;> split_ifs <;> ext <;> dsimp only <;> simp
theorem msM0_central (β : ℂ) (z : MetaSchrodingerAlg β) : ⁅msM0 β, z⁆ = 0 := by
  simp only [msM0, msBasis, ms_zero_eq, Bracket.bracket]; ext <;> dsimp only <;> ring

end AbstractLieAlgebras

section AgeingConjugation

private theorem cpow_mul_cpow_neg {t : ℝ} (ht : 0 < t) (ξ : ℂ) :
    (t : ℂ) ^ ξ * (t : ℂ) ^ (-ξ) = 1 := by
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'), add_neg_cancel,
    Complex.cpow_zero]

/-- Ageing similarity equivalence $f \mapsto t^\xi f$ on `SmoothHalfSpaceField V`. -/
def ageingScaleHalf {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ξ : ℂ) :
    SmoothHalfSpaceField V ≃ₗ[ℂ] SmoothHalfSpaceField V where
  toFun f := mulHalf (tPowHalf ξ) f
  invFun f := mulHalf (tPowHalf (-ξ)) f
  left_inv f := by
    ext ⟨⟨t, ht⟩, v⟩; simp only [mulHalf_apply, tPowHalf_apply, ← mul_assoc]
    rw [mul_comm ((t : ℂ) ^ (-ξ)), cpow_mul_cpow_neg ht, one_mul]
  right_inv f := by
    ext ⟨⟨t, ht⟩, v⟩
    simp only [mulHalf_apply, tPowHalf_apply, ← mul_assoc, cpow_mul_cpow_neg ht, one_mul]
  map_add' _ _ := by ext x; simp [add_apply, mul_add]
  map_smul' _ _ := by ext x; simp [smul_apply, smul_eq_mul]; ring
@[simp] theorem ageingScaleHalf_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ξ : ℂ) (f : SmoothHalfSpaceField V) (x : Set.Ioi (0 : ℝ) × V) :
    ageingScaleHalf ξ f x = (x.1.1 : ℂ) ^ ξ * f x := by rfl
@[simp] theorem ageingScaleHalf_symm_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ξ : ℂ) (f : SmoothHalfSpaceField V) (x : Set.Ioi (0 : ℝ) × V) :
    (ageingScaleHalf ξ).symm f x = (x.1.1 : ℂ) ^ (-ξ) * f x := by unfold ageingScaleHalf; rfl
/-- Ageing similarity equivalence $f \mapsto t^\xi f$ on `SmoothPosField2`. -/
abbrev ageingScale2 (ξ : ℂ) : SmoothPosField2 ≃ₗ[ℂ] SmoothPosField2 := ageingScaleHalf ξ
/-- Ageing similarity equivalence $f \mapsto t^\xi f$ on `SmoothPosField3`. -/
abbrev ageingScale3 (ξ : ℂ) : SmoothPosField3 ≃ₗ[ℂ] SmoothPosField3 := ageingScaleHalf ξ

private theorem ageingScaleHalf_conjAlg_mulLeft {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (ξ : ℂ) (g : SmoothHalfSpaceField V) :
    (ageingScaleHalf ξ).conjAlgEquiv ℂ (mulLeftHalf g) = mulLeftHalf g := by
  ext1 f; ext ⟨⟨t, ht⟩, v⟩
  simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ageingScaleHalf_apply, mulLeftHalf_apply, ageingScaleHalf_symm_apply]
  rw [mul_left_comm (g (⟨t, ht⟩, v)), ← mul_assoc ((t : ℂ) ^ ξ), cpow_mul_cpow_neg ht, one_mul]
private theorem ageingScaleHalf_conjAlg_derivHalf {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (ξ : ℂ) (d : ℝ × V) :
    (ageingScaleHalf ξ).conjAlgEquiv ℂ (derivHalf d) =
      derivHalf d - (ξ * (d.1 : ℂ)) • mulLeftHalf invTCoordHalf := by
  ext1 f; ext ⟨⟨t, ht⟩, v⟩
  change ageingScaleHalf ξ (derivHalf d (mulHalf (tPowHalf (-ξ)) f)) (⟨t, ht⟩, v) =
    (derivHalf d - (ξ * (d.1 : ℂ)) • mulLeftHalf invTCoordHalf :
      Module.End ℂ (SmoothHalfSpaceField V)) f (⟨t, ht⟩, v)
  rw [derivHalf_mulHalf, derivHalf_tPowHalf]
  simp only [ageingScaleHalf_apply, add_apply, smul_apply, smul_eq_mul, mulHalf_apply,
    invTCoordHalf_apply, tPowHalf_apply, LinearMap.sub_apply, sub_apply, LinearMap.smul_apply,
    mulLeftHalf_apply]
  linear_combination (-(ξ * (d.1 : ℂ) * (t : ℂ)⁻¹ * f (⟨t, ht⟩, v)) +
    derivHalf d f (⟨t, ht⟩, v)) * cpow_mul_cpow_neg ht ξ
private theorem ageingScaleHalf_conj_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (ξ : ℂ) (A : Module.End ℂ (SmoothHalfSpaceField V)) :
    (ageingScaleHalf (V := V) ξ : SmoothHalfSpaceField V →ₗ[ℂ] _) ∘ₗ A ∘ₗ
      ((ageingScaleHalf (V := V) ξ).symm : SmoothHalfSpaceField V →ₗ[ℂ] _) =
      (ageingScaleHalf (V := V) ξ).conjAlgEquiv ℂ A :=
  (LinearEquiv.conjAlgEquiv_apply (ageingScaleHalf (V := V) ξ) A).symm

/-- Equivalence between the ageing and conjugated standard meta-conformal generators. -/
theorem mcAge_eq_conj_mcStd (β : ℂ) (par : OpParams) (ξ : ℂ) (tag : MCGenTag) :
    mcGenEnd β { par with xi := ξ } tag =
      (ageingScale2 ξ : SmoothPosField2 →ₗ[ℂ] SmoothPosField2) ∘ₗ
        mcGenEnd β { par with xi := 0 } tag ∘ₗ
        ((ageingScale2 ξ).symm : SmoothPosField2 →ₗ[ℂ] SmoothPosField2) := by
  rw [ageingScaleHalf_conj_eq]
  have hdt : (ageingScaleHalf (V := ℝ) ξ).conjAlgEquiv ℂ (derivHalf (1, (0 : ℝ))) =
      derivHalf (1, (0 : ℝ)) - ξ • mulLeftHalf invTCoordHalf := by
    simpa using ageingScaleHalf_conjAlg_derivHalf (V := ℝ) ξ (1, (0 : ℝ))
  have hdq : (ageingScaleHalf (V := ℝ) ξ).conjAlgEquiv ℂ (derivHalf (0, (1 : ℝ))) =
      derivHalf (0, (1 : ℝ)) := by
    simpa using ageingScaleHalf_conjAlg_derivHalf (V := ℝ) ξ (0, (1 : ℝ))
  cases tag <;> simp only [mcGenEnd, dt2End, dq2End, dq2sqEnd, mulT2, mulQ2, mulInvT2, map_add,
    map_sub, map_neg, map_smul, map_mul, map_one, map_zero, hdt, hdq,
    ageingScaleHalf_conjAlg_mulLeft, mul_one, zero_smul, sub_zero, mul_assoc, mul_sub,
    mul_smul_comm, neg_mul, mulLeftHalf_tCoord_invTCoord] <;> module

/-- Equivalence between the ageing and conjugated standard meta-Schrödinger generators. -/
theorem msAge_eq_conj_msStd (β mass : ℂ) (par : OpParams) (ξ : ℂ) (tag : MSGenTag) :
    msGenEnd β mass { par with xi := ξ } tag =
      (ageingScale3 ξ : SmoothPosField3 →ₗ[ℂ] SmoothPosField3) ∘ₗ
        msGenEnd β mass { par with xi := 0 } tag ∘ₗ
        ((ageingScale3 ξ).symm : SmoothPosField3 →ₗ[ℂ] SmoothPosField3) := by
  rw [ageingScaleHalf_conj_eq]
  have hdt : (ageingScaleHalf (V := ℝ × ℝ) ξ).conjAlgEquiv ℂ (derivHalf (1, (0, 0))) =
      derivHalf (1, (0, 0)) - ξ • mulLeftHalf invTCoordHalf := by
    simpa using ageingScaleHalf_conjAlg_derivHalf (V := ℝ × ℝ) ξ (1, (0, 0))
  have hdq : (ageingScaleHalf (V := ℝ × ℝ) ξ).conjAlgEquiv ℂ (derivHalf (0, (1, 0))) =
      derivHalf (0, (1, 0)) := by
    simpa using ageingScaleHalf_conjAlg_derivHalf (V := ℝ × ℝ) ξ (0, (1, 0))
  have hdp : (ageingScaleHalf (V := ℝ × ℝ) ξ).conjAlgEquiv ℂ (derivHalf (0, (0, 1))) =
      derivHalf (0, (0, 1)) := by
    simpa using ageingScaleHalf_conjAlg_derivHalf (V := ℝ × ℝ) ξ (0, (0, 1))
  cases tag <;> simp only [msGenEnd, dt3End, dq3End, dp3End, dq3sqEnd, dp3sqEnd, mulT3, mulQ3,
    mulP3, mulInvT3, map_add, map_sub, map_neg, map_smul, map_mul, map_one, map_zero, hdt, hdq,
    hdp, ageingScaleHalf_conjAlg_mulLeft, mul_one, zero_smul, sub_zero, mul_assoc, mul_sub,
    mul_smul_comm, neg_mul, mulLeftHalf_tCoord_invTCoord] <;> module

/-- Fourier-space meta-conformal Schrödinger operator
$\mathscr{S} = \partial_t - \frac{\mathrm{i} q}{\beta}$ on `SmoothPosField2`. -/
def schrodingerMC (β : ℂ) : Module.End ℂ SmoothPosField2 := dt2End - (Complex.I / β) • mulQ2
@[simp] theorem schrodingerMC_apply (β : ℂ) (f : SmoothPosField2) (x : Set.Ioi (0 : ℝ) × ℝ) :
    schrodingerMC β f x =
      dt2 (extendZero2 f.toFun) x.1.1 x.2 - (Complex.I * (x.2 : ℂ) / β) * f x := by
  simp only [schrodingerMC, LinearMap.sub_apply, sub_apply, LinearMap.smul_apply, smul_apply,
    smul_eq_mul, dt2End_apply, mulQ2_apply]; ring
/-- Ageing similarity identity $\widehat{\mathscr{S}} = e^{\xi\ln t} \mathscr{S} e^{-\xi\ln t}
= \mathscr{S} - \xi/t$ for the meta-conformal Schrödinger operator (eqs. (34), (A)). -/
theorem ageingScale2_conj_schrodingerMC (β ξ : ℂ) :
    (ageingScale2 ξ : SmoothPosField2 →ₗ[ℂ] SmoothPosField2) ∘ₗ schrodingerMC β ∘ₗ
        ((ageingScale2 ξ).symm : SmoothPosField2 →ₗ[ℂ] SmoothPosField2) =
      schrodingerMC β - ξ • mulInvT2 := by
  rw [ageingScaleHalf_conj_eq]; simp only [schrodingerMC, dt2End, mulQ2, mulInvT2, map_sub,
    map_smul, ageingScaleHalf_conjAlg_derivHalf (V := ℝ) ξ (1, (0 : ℝ)),
    ageingScaleHalf_conjAlg_mulLeft]; module

/-- Fourier-space meta-Schrödinger operator
$\mathscr{S} = \partial_t - \frac{\mathrm{i} q}{\beta} + \frac{p^2}{2\mathcal{M}}$ on
`SmoothPosField3`. -/
def schrodingerMS (β mass : ℂ) : Module.End ℂ SmoothPosField3 :=
  dt3End - (Complex.I / β) • mulQ3 + (1 / (2 * mass)) • (mulP3 * mulP3)
@[simp] theorem schrodingerMS_apply (β mass : ℂ) (f : SmoothPosField3)
    (x : Set.Ioi (0 : ℝ) × ℝ × ℝ) : schrodingerMS β mass f x =
      dt3 (extendZero3 f.toFun) x.1.1 x.2.1 x.2.2 - (Complex.I * (x.2.1 : ℂ) / β) * f x +
        ((x.2.2 : ℂ) ^ 2 / (2 * mass)) * f x := by
  simp only [schrodingerMS, LinearMap.add_apply, add_apply, LinearMap.sub_apply, sub_apply,
    LinearMap.smul_apply, smul_apply, smul_eq_mul, mul_apply_eq_comp, dt3End_apply,
    mulQ3_apply, mulP3_apply]; ring
/-- Ageing similarity identity $\widehat{\mathscr{S}} = e^{\xi\ln t} \mathscr{S} e^{-\xi\ln t}
= \mathscr{S} - \xi/t$ for the meta-Schrödinger operator. -/
theorem ageingScale3_conj_schrodingerMS (β mass ξ : ℂ) :
    (ageingScale3 ξ : SmoothPosField3 →ₗ[ℂ] SmoothPosField3) ∘ₗ schrodingerMS β mass ∘ₗ
        ((ageingScale3 ξ).symm : SmoothPosField3 →ₗ[ℂ] SmoothPosField3) =
      schrodingerMS β mass - ξ • mulInvT3 := by
  rw [ageingScaleHalf_conj_eq]; simp only [schrodingerMS, dt3End, mulQ3, mulP3, mulInvT3,
    map_add, map_sub, map_smul, map_mul,
    ageingScaleHalf_conjAlg_derivHalf (V := ℝ × ℝ) ξ (1, (0, 0)),
    ageingScaleHalf_conjAlg_mulLeft]; module

end AgeingConjugation

section LieRepresentationsAndFaithfulness

attribute [local instance 100] LieRing.ofAssociativeRing

private def iEnd (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Module.End ℂ (SmoothHalfSpaceField V) := (Complex.I : ℂ) • 1
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
private theorem iEnd_mul_self : iEnd V * iEnd V = -1 := by
  ext1 f; ext x; simp [iEnd, ← mul_assoc]
private theorem iEnd_mul_self_r (x : Module.End ℂ (SmoothHalfSpaceField V)) :
    iEnd V * (iEnd V * x) = -x := by rw [← mul_assoc, iEnd_mul_self, neg_mul, one_mul]
private theorem end_mul_iEnd (A : Module.End ℂ (SmoothHalfSpaceField V)) :
    A * iEnd V = iEnd V * A := by simp [iEnd]
private theorem dh_t (c : ℝ) (v : V) :
    (derivHalf (c, v) : Module.End ℂ _) * mulLeftHalf tCoordHalf =
      mulLeftHalf tCoordHalf * derivHalf (c, v) + (c : ℂ) • 1 :=
  derivHalf_mulLeft_const (derivHalf_tCoordHalf (c, v))
private theorem dh_lin (d : ℝ × V) (L : V →L[ℝ] ℝ) :
    (derivHalf d : Module.End ℂ _) * mulLeftHalf (linearRealHalf L) =
      mulLeftHalf (linearRealHalf L) * derivHalf d + ((L d.2 : ℝ) : ℂ) • 1 :=
  derivHalf_mulLeft_const (derivHalf_linearRealHalf d L)
private theorem neg_I_smul (A : Module.End ℂ (SmoothHalfSpaceField V)) :
    (-Complex.I) • A = -(iEnd V * A) := by simp [iEnd, neg_smul]
private theorem I_mul_smul (c : ℂ) (A : Module.End ℂ (SmoothHalfSpaceField V)) :
    (Complex.I * c) • A = c • (iEnd V * A) := by rw [mul_comm Complex.I c, mul_smul]; simp [iEnd]
private theorem two_I_mul_smul (c : ℂ) (A : Module.End ℂ (SmoothHalfSpaceField V)) :
    (2 * Complex.I * c) • A = (2 * c) • (iEnd V * A) := by
  rw [mul_right_comm (2 : ℂ) Complex.I c, mul_smul]; simp [iEnd]
private theorem two_I_mul_mul_smul (c d : ℂ) (A : Module.End ℂ (SmoothHalfSpaceField V)) :
    (2 * Complex.I * c * d) • A = (2 * c * d) • (iEnd V * A) := by
  rw [show (2 * Complex.I * c * d : ℂ) = (2 * c * d) * Complex.I by ring, mul_smul]; simp [iEnd]
end
private theorem comm_r {R : Type*} [Monoid R] {a b : R} (h : a * b = b * a) (x : R) :
    a * (b * x) = b * (a * x) := by rw [← mul_assoc, h, mul_assoc]
private theorem weyl_r {R : Type*} [Ring R] {a b : R} (h : a * b = b * a + 1) (x : R) :
    a * (b * x) = b * (a * x) + x := by rw [← mul_assoc, h, add_mul, one_mul, mul_assoc]
private def mcRepLin0 (β : ℂ) (par : OpParams) :
    MetaConformalAlg β →ₗ[ℂ] Module.End ℂ SmoothPosField2 where
  toFun a := let g := mcGenEnd β { par with xi := 0 }
    a.xm1 • g .xm1 + a.x0 • g .x0 + a.x1 • g .x1 +
      a.ym1 • g .ym1 + a.y0 • g .y0 + a.y1 • g .y1
  map_add' _ _ := by simp only [mc_add_eq, add_smul]; module
  map_smul' _ _ := by simp only [mc_smul_eq, smul_add, smul_smul, RingHom.id_apply]
private theorem mcRepLin0_mcBasis (β : ℂ) (par : OpParams) (tag : MCGenTag) :
    mcRepLin0 β par (mcBasis β tag) = mcGenEnd β { par with xi := 0 } tag := by
  cases tag <;> simp [mcRepLin0, mcBasis]
private def mcTagIdx : MCGenTag → ℕ
  | .xm1 => 0 | .x0 => 1 | .x1 => 2 | .ym1 => 3 | .y0 => 4 | .y1 => 5
private theorem mcGenEnd0_lie_basis (β : ℂ) (par : OpParams) (i j : MCGenTag) :
    ⁅mcGenEnd β { par with xi := 0 } i, mcGenEnd β { par with xi := 0 } j⁆ =
      mcRepLin0 β par ⁅mcBasis β i, mcBasis β j⁆ := by
  wlog hij : mcTagIdx i ≤ mcTagIdx j generalizing i j
  · rw [← lie_skew (mcGenEnd _ _ _), ← lie_skew (mcBasis _ _), map_neg]; congr 1
    exact this j i (Nat.le_of_not_ge hij)
  rcases eq_or_lt_of_le hij with heq | hlt
  · have : i = j := by cases i <;> cases j <;> simp_all [mcTagIdx]
    subst this; rw [lie_self, lie_self, map_zero]
  · have ht_i : mulT2 * iEnd ℝ = iEnd ℝ * mulT2 := end_mul_iEnd _
    have hq_i : mulQ2 * iEnd ℝ = iEnd ℝ * mulQ2 := end_mul_iEnd _
    have hdt_i : dt2End * iEnd ℝ = iEnd ℝ * dt2End := end_mul_iEnd _
    have hdq_i : dq2End * iEnd ℝ = iEnd ℝ * dq2End := end_mul_iEnd _
    have hq_t : mulQ2 * mulT2 = mulT2 * mulQ2 := mulLeftHalf_comm _ _
    have hdt_t : dt2End * mulT2 = mulT2 * dt2End + 1 := by
      unfold dt2End mulT2; simpa using dh_t (1 : ℝ) (0 : ℝ)
    have hdt_q : dt2End * mulQ2 = mulQ2 * dt2End := by
      unfold dt2End mulQ2 qCoord2; simpa using dh_lin ((1 : ℝ), (0 : ℝ)) (.id ℝ ℝ)
    have hdq_t : dq2End * mulT2 = mulT2 * dq2End := by
      unfold dq2End mulT2; simpa using dh_t (0 : ℝ) (1 : ℝ)
    have hdq_q : dq2End * mulQ2 = mulQ2 * dq2End + 1 := by
      unfold dq2End mulQ2 qCoord2; simpa using dh_lin ((0 : ℝ), (1 : ℝ)) (.id ℝ ℝ)
    have hdq_dt : dq2End * dt2End = dt2End * dq2End := dt2End_dq2End.symm
    cases i <;> cases j
    all_goals first
      | (simp [mcTagIdx] at hlt; done)
      | (rw [Ring.lie_def]
         simp only [mcRepLin0, LinearMap.coe_mk, AddHom.coe_mk, mcBasis, Bracket.bracket,
           zero_smul, neg_zero, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add]
         simp only [mcGenEnd, dq2sqEnd, neg_I_smul, I_mul_smul, two_I_mul_smul,
           two_I_mul_mul_smul]
         simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc,
           mul_smul_comm, smul_add, smul_sub, smul_neg, smul_smul, one_mul, mul_one, mul_assoc,
           iEnd_mul_self, iEnd_mul_self_r, comm_r ht_i, hq_i, comm_r hq_i, comm_r hdt_i, hdq_i,
           comm_r hdq_i, hq_t, comm_r hq_t, hdt_t, weyl_r hdt_t, hdt_q, comm_r hdt_q, hdq_t,
           comm_r hdq_t, hdq_q, weyl_r hdq_q, hdq_dt, comm_r hdq_dt]; module)

private def mcRepHom0 (β : ℂ) (par : OpParams) :
    MetaConformalAlg β →ₗ⁅ℂ⁆ Module.End ℂ SmoothPosField2 :=
  { mcRepLin0 β par with
    map_lie' := fun {a b} => by
      have hb (i j) : mcRepLin0 β par ⁅mcBasis β i, mcBasis β j⁆ =
          ⁅mcRepLin0 β par (mcBasis β i), mcRepLin0 β par (mcBasis β j)⁆ := by
        rw [mcRepLin0_mcBasis, mcRepLin0_mcBasis]; exact (mcGenEnd0_lie_basis β par i j).symm
      have hl (x) (j) : mcRepLin0 β par ⁅x, mcBasis β j⁆ =
          ⁅mcRepLin0 β par x, mcRepLin0 β par (mcBasis β j)⁆ := by
        rw [mcAlg_eq_sum x]; simp only [add_lie, smul_lie, map_add, map_smul, hb]
      change mcRepLin0 β par ⁅a, b⁆ = ⁅mcRepLin0 β par a, mcRepLin0 β par b⁆
      rw [mcAlg_eq_sum b]; simp only [lie_add, lie_smul, map_add, map_smul, hl] }

/-- Lie algebra homomorphism from `MetaConformalAlg β` into `Module.End ℂ SmoothPosField2`
for arbitrary scaling parameters `par : OpParams`. -/
def mcRepHom (β : ℂ) (par : OpParams) :
    MetaConformalAlg β →ₗ⁅ℂ⁆ Module.End ℂ SmoothPosField2 :=
  ((ageingScale2 par.xi).lieConj (R := ℂ)).toLieHom.comp (mcRepHom0 β { par with xi := 0 })

@[simp] theorem mcRepHom_mcBasis (β : ℂ) (par : OpParams) (tag : MCGenTag) :
    mcRepHom β par (mcBasis β tag) = mcGenEnd β par tag := by
  have hp : ({ par with xi := par.xi } : OpParams) = par := by cases par; rfl
  rw [mcRepHom, LieHom.comp_apply, mcRepLin0_mcBasis β _ tag |>
      (show mcRepHom0 β { par with xi := 0 } (mcBasis β tag) = _ from ·),
    LieEquiv.coe_toLieHom, LinearEquiv.lieConj_apply, LinearEquiv.conj_apply,
    LinearMap.comp_assoc, ← mcAge_eq_conj_mcStd β par par.xi tag, hp]

theorem mcRepHom_apply (β : ℂ) (par : OpParams) (a : MetaConformalAlg β) :
    mcRepHom β par a = a.xm1 • mcGenEnd β par .xm1 + a.x0 • mcGenEnd β par .x0 +
      a.x1 • mcGenEnd β par .x1 + a.ym1 • mcGenEnd β par .ym1 +
      a.y0 • mcGenEnd β par .y0 + a.y1 • mcGenEnd β par .y1 := by
  conv_lhs => rw [mcAlg_eq_sum a]; simp only [map_add, map_smul, mcRepHom_mcBasis]

private theorem vandermonde3_of {c₀ c₁ c₂ : ℂ}
    (h : ∀ t : ℝ, 0 < t → c₀ + (t : ℂ) * c₁ + (t : ℂ) ^ 2 * c₂ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h1 : c₀ + c₁ + c₂ = 0 := by simpa using h 1 zero_lt_one
  have h2 : c₀ + 2 * c₁ + 4 * c₂ = 0 := by
    have := h 2 (by norm_num); push_cast at this; linear_combination this
  have h3 : c₀ + 3 * c₁ + 9 * c₂ = 0 := by
    have := h 3 (by norm_num); push_cast at this; linear_combination this
  exact ⟨by linear_combination 3 * h1 - 3 * h2 + h3,
    by linear_combination -(5 / 2 : ℂ) * h1 + 4 * h2 - (3 / 2 : ℂ) * h3,
    by linear_combination (1 / 2 : ℂ) * h1 - h2 + (1 / 2 : ℂ) * h3⟩

private theorem mcRepHom0_injective (β : ℂ) (par : OpParams) :
    Function.Injective (mcRepHom0 β par) := by
  intro a b hab; suffices ∀ z : MetaConformalAlg β, mcRepHom0 β par z = 0 → z = 0 from
    sub_eq_zero.mp (this (a - b) (by rw [map_sub, hab, sub_self]))
  intro z hz
  let R (t q : ℝ) : ℂ := z.x0 * (-par.delta + 1) - z.x1 * ((2 * par.delta - 2) * (t : ℂ)) -
    z.ym1 * (Complex.I * (q : ℂ)) - z.y0 * (Complex.I * (t : ℂ) * (q : ℂ) + (par.gamma - β)) -
    z.y1 * (Complex.I * (t : ℂ) ^ 2 * (q : ℂ) + 2 * (par.gamma - β) * (t : ℂ))
  have hev (f : SmoothPosField2) (hfq : dq2End f = 0) (t : ℝ) (ht : 0 < t) (q : ℝ) :
      -((z.xm1 + (t : ℂ) * z.x0 + (t : ℂ) ^ 2 * z.x1) * dt2End f (⟨t, ht⟩, q)) +
        R t q * f (⟨t, ht⟩, q) = 0 := by
    have h := DFunLike.congr_fun (DFunLike.congr_fun hz f) (⟨t, ht⟩, q)
    have hq2 : dq2sqEnd f = 0 := by rw [dq2sqEnd, mul_apply_eq_comp, hfq, map_zero]
    change (mcRepLin0 β par z) f (⟨t, ht⟩, q) = 0 at h
    simp only [mcRepLin0, LinearMap.coe_mk, AddHom.coe_mk, mcGenEnd, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      mul_apply_eq_comp, one_apply_eq_self, hfq, hq2, map_zero, zero_smul, add_apply, sub_apply,
      neg_apply, smul_apply, zero_apply, smul_eq_mul, mulT2_apply, mulQ2_apply] at h
    dsimp only [R]; linear_combination h
  have hc (t : ℝ) (ht : 0 < t) (q : ℝ) : R t q = 0 := by
    simpa [show (dt2End : Module.End ℂ _) (const2 1) = 0 from derivHalf_constHalf _ _] using
      hev (const2 1) (derivHalf_constHalf _ _) t ht q
  obtain ⟨hym1, hy0, hy1⟩ := vandermonde3_of fun t ht => by
    have h1 := hc t ht 1; have h0 := hc t ht 0; dsimp only [R] at h1 h0
    exact (mul_eq_zero.mp (show -Complex.I * (z.ym1 + (t : ℂ) * z.y0 + (t : ℂ) ^ 2 * z.y1) = 0
      by push_cast at h1 h0; linear_combination h1 - h0)).resolve_left
      (neg_ne_zero.mpr Complex.I_ne_zero)
  obtain ⟨hxm1, hx0, hx1⟩ := vandermonde3_of fun t ht => by
    have h := hev tCoord2 (by ext x; unfold dq2End; rw [derivHalf_tCoordHalf]; rfl) t ht 0
    have hdt : dt2End tCoord2 = const2 1 := by rw [dt2End]; exact derivHalf_tCoordHalf _
    rw [hdt, hc t ht 0] at h; simp only [const2, constHalf_apply, mul_one] at h
    change z.xm1 + (t : ℂ) * z.x0 + (t : ℂ) ^ 2 * z.x1 = 0; linear_combination -h
  rw [mc_zero_eq]; ext <;> assumption

/-- Faithfulness of `mcRepHom β par` for all `β` and `par : OpParams`. -/
theorem mcRepHom_injective (β : ℂ) (par : OpParams) : Function.Injective (mcRepHom β par) :=
  fun _ _ h => mcRepHom0_injective β { par with xi := 0 }
    (EquivLike.injective ((ageingScale2 par.xi).lieConj (R := ℂ)) (by simpa [mcRepHom] using h))

private def msRepLin0 (β mass : ℂ) (par : OpParams) :
    MetaSchrodingerAlg β →ₗ[ℂ] Module.End ℂ SmoothPosField3 where
  toFun a := let g := msGenEnd β mass { par with xi := 0 }
    a.xm1 • g .xm1 + a.x0 • g .x0 + a.x1 • g .x1 + a.ym1 • g .ym1 + a.y0 • g .y0 +
      a.y1 • g .y1 + a.ypm • g .ypm + a.ypp • g .ypp + a.m0 • g .m0
  map_add' _ _ := by simp only [ms_add_eq, add_smul]; module
  map_smul' _ _ := by simp only [ms_smul_eq, smul_add, smul_smul, RingHom.id_apply]
private theorem msRepLin0_msBasis (β mass : ℂ) (par : OpParams) (tag : MSGenTag) :
    msRepLin0 β mass par (msBasis β tag) = msGenEnd β mass { par with xi := 0 } tag := by
  cases tag <;> simp [msRepLin0, msBasis]
private theorem msGenEnd0_lie_m0 (β mass : ℂ) (par : OpParams) (tag : MSGenTag) :
    ⁅msGenEnd β mass { par with xi := 0 } tag, msGenEnd β mass { par with xi := 0 } .m0⁆ =
      msRepLin0 β mass par ⁅msBasis β tag, msBasis β .m0⁆ := by
  rw [show ⁅msGenEnd β mass { par with xi := 0 } tag,
      msGenEnd β mass { par with xi := 0 } .m0⁆ = 0 by simp [msGenEnd, Ring.lie_def],
    ← lie_skew (msBasis _ _), show ⁅msBasis β .m0, msBasis β tag⁆ = 0 from msM0_central β _,
    neg_zero, map_zero]
private abbrev iEnd3 : Module.End ℂ SmoothPosField3 := iEnd (ℝ × ℝ)
private theorem ht3_i : mulT3 * iEnd3 = iEnd3 * mulT3 := end_mul_iEnd _
private theorem hq3_i : mulQ3 * iEnd3 = iEnd3 * mulQ3 := end_mul_iEnd _
private theorem hp3_i : mulP3 * iEnd3 = iEnd3 * mulP3 := end_mul_iEnd _
private theorem hdt3_i : dt3End * iEnd3 = iEnd3 * dt3End := end_mul_iEnd _
private theorem hdq3_i : dq3End * iEnd3 = iEnd3 * dq3End := end_mul_iEnd _
private theorem hdp3_i : dp3End * iEnd3 = iEnd3 * dp3End := end_mul_iEnd _
private theorem hq3_t : mulQ3 * mulT3 = mulT3 * mulQ3 := mulLeftHalf_comm _ _
private theorem hp3_t : mulP3 * mulT3 = mulT3 * mulP3 := mulLeftHalf_comm _ _
private theorem hp3_q : mulP3 * mulQ3 = mulQ3 * mulP3 := mulLeftHalf_comm _ _
private theorem hdt3_t : dt3End * mulT3 = mulT3 * dt3End + 1 := by
  unfold dt3End mulT3; simpa using dh_t (1 : ℝ) ((0 : ℝ), (0 : ℝ))
private theorem hdt3_q : dt3End * mulQ3 = mulQ3 * dt3End := by
  unfold dt3End mulQ3 qCoord3; simpa using dh_lin ((1 : ℝ), (0, 0)) (.fst ℝ ℝ ℝ)
private theorem hdt3_p : dt3End * mulP3 = mulP3 * dt3End := by
  unfold dt3End mulP3 pCoord3; simpa using dh_lin ((1 : ℝ), (0, 0)) (.snd ℝ ℝ ℝ)
private theorem hdq3_t : dq3End * mulT3 = mulT3 * dq3End := by
  unfold dq3End mulT3; simpa using dh_t (0 : ℝ) ((1 : ℝ), (0 : ℝ))
private theorem hdq3_q : dq3End * mulQ3 = mulQ3 * dq3End + 1 := by
  unfold dq3End mulQ3 qCoord3; simpa using dh_lin ((0 : ℝ), (1, 0)) (.fst ℝ ℝ ℝ)
private theorem hdq3_p : dq3End * mulP3 = mulP3 * dq3End := by
  unfold dq3End mulP3 pCoord3; simpa using dh_lin ((0 : ℝ), (1, 0)) (.snd ℝ ℝ ℝ)
private theorem hdq3_dt : dq3End * dt3End = dt3End * dq3End := dt3End_dq3End.symm
private theorem hdp3_t : dp3End * mulT3 = mulT3 * dp3End := by
  unfold dp3End mulT3; simpa using dh_t (0 : ℝ) ((0 : ℝ), (1 : ℝ))
private theorem hdp3_q : dp3End * mulQ3 = mulQ3 * dp3End := by
  unfold dp3End mulQ3 qCoord3; simpa using dh_lin ((0 : ℝ), (0, 1)) (.fst ℝ ℝ ℝ)
private theorem hdp3_p : dp3End * mulP3 = mulP3 * dp3End + 1 := by
  unfold dp3End mulP3 pCoord3; simpa using dh_lin ((0 : ℝ), (0, 1)) (.snd ℝ ℝ ℝ)
private theorem hdp3_dt : dp3End * dt3End = dt3End * dp3End := dt3End_dp3End.symm
private theorem hdp3_dq : dp3End * dq3End = dq3End * dp3End := dq3End_dp3End.symm
private def msTagIdx : MSGenTag → ℕ
  | .xm1 => 0 | .x0 => 1 | .x1 => 2 | .ym1 => 3 | .y0 => 4
  | .y1 => 5 | .ypm => 6 | .ypp => 7 | .m0 => 8
private theorem msGenEnd0_lie_x (β mass : ℂ) (par : OpParams) {i j : MSGenTag}
    (hi : msTagIdx i ≤ 2) (hjm : j ≠ .m0) (hij : msTagIdx i < msTagIdx j) :
    ⁅msGenEnd β mass { par with xi := 0 } i, msGenEnd β mass { par with xi := 0 } j⁆ =
      msRepLin0 β mass par ⁅msBasis β i, msBasis β j⁆ := by
  cases i <;> (try (simp [msTagIdx] at hi; done)) <;> cases j
  all_goals first
    | exact absurd rfl hjm | (simp [msTagIdx] at hij; done)
    | (rw [Ring.lie_def]
       simp only [msRepLin0, LinearMap.coe_mk, AddHom.coe_mk, msBasis, Bracket.bracket, zero_smul,
         neg_zero, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add]
       simp only [msGenEnd, dq3sqEnd, dp3sqEnd, neg_I_smul, I_mul_smul,
         two_I_mul_smul, two_I_mul_mul_smul]
       simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc,
         mul_smul_comm, smul_add, smul_sub, smul_neg, smul_smul, one_mul, mul_one, mul_assoc,
         iEnd_mul_self, iEnd_mul_self_r, comm_r ht3_i, hq3_i, comm_r hq3_i, hp3_i, comm_r hp3_i,
         comm_r hdt3_i, hdq3_i, comm_r hdq3_i, hdp3_i, comm_r hdp3_i, hq3_t, comm_r hq3_t, hp3_t,
         comm_r hp3_t, comm_r hp3_q, hdt3_t, weyl_r hdt3_t, hdt3_q, comm_r hdt3_q, hdt3_p,
         comm_r hdt3_p, hdq3_t, comm_r hdq3_t, hdq3_q, weyl_r hdq3_q, hdq3_p, comm_r hdq3_p,
         hdq3_dt, comm_r hdq3_dt, hdp3_t, comm_r hdp3_t, hdp3_q, comm_r hdp3_q, hdp3_p,
         weyl_r hdp3_p, hdp3_dt, comm_r hdp3_dt, hdp3_dq, comm_r hdp3_dq]; module)
private theorem msGenEnd0_lie_y (β mass : ℂ) (par : OpParams) {i j : MSGenTag}
    (hi : 3 ≤ msTagIdx i ∧ msTagIdx i ≤ 6) (hjm : j ≠ .m0) (hij : msTagIdx i < msTagIdx j) :
    ⁅msGenEnd β mass { par with xi := 0 } i, msGenEnd β mass { par with xi := 0 } j⁆ =
      msRepLin0 β mass par ⁅msBasis β i, msBasis β j⁆ := by
  cases i <;> (try (simp [msTagIdx] at hi; done)) <;> cases j
  all_goals first
    | exact absurd rfl hjm | (simp [msTagIdx] at hij; done)
    | (rw [Ring.lie_def]
       simp only [msRepLin0, LinearMap.coe_mk, AddHom.coe_mk, msBasis, Bracket.bracket, zero_smul,
         neg_zero, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add]
       simp only [msGenEnd, dq3sqEnd, neg_I_smul, I_mul_smul, two_I_mul_mul_smul]
       simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc,
         mul_smul_comm, smul_add, smul_sub, smul_neg, smul_smul, one_mul, mul_one, mul_assoc,
         iEnd_mul_self, iEnd_mul_self_r, comm_r ht3_i, hq3_i, comm_r hq3_i, comm_r hp3_i, hdq3_i,
         comm_r hdq3_i, comm_r hdp3_i, hq3_t, comm_r hq3_t, hp3_t, comm_r hp3_t, hp3_q,
         comm_r hp3_q, hdq3_t, comm_r hdq3_t, hdq3_q, weyl_r hdq3_q, hdq3_p, comm_r hdq3_p,
         hdp3_t, comm_r hdp3_t, hdp3_q, comm_r hdp3_q, hdp3_p, hdp3_dq, comm_r hdp3_dq]; module)
private theorem msGenEnd0_lie_basis (β mass : ℂ) (par : OpParams) (i j : MSGenTag) :
    ⁅msGenEnd β mass { par with xi := 0 } i, msGenEnd β mass { par with xi := 0 } j⁆ =
      msRepLin0 β mass par ⁅msBasis β i, msBasis β j⁆ := by
  wlog hij : msTagIdx i ≤ msTagIdx j generalizing i j
  · rw [← lie_skew (msGenEnd _ _ _ _), ← lie_skew (msBasis _ _), map_neg]; congr 1
    exact this j i (Nat.le_of_not_ge hij)
  if heq : i = j then subst heq; rw [lie_self, lie_self, map_zero]
  else if hm : j = .m0 then subst hm; exact msGenEnd0_lie_m0 β mass par i
  else
    have hlt : msTagIdx i < msTagIdx j :=
      lt_of_le_of_ne hij (by cases i <;> cases j <;> simp_all [msTagIdx])
    if h2 : msTagIdx i ≤ 2 then exact msGenEnd0_lie_x β mass par h2 hm hlt
    else if h6 : msTagIdx i ≤ 6 then exact msGenEnd0_lie_y β mass par ⟨by omega, h6⟩ hm hlt
    else cases i <;> cases j <;> simp_all [msTagIdx]

private def msRepHom0 (β mass : ℂ) (par : OpParams) :
    MetaSchrodingerAlg β →ₗ⁅ℂ⁆ Module.End ℂ SmoothPosField3 :=
  { msRepLin0 β mass par with
    map_lie' := fun {a b} => by
      have hb (i j) : msRepLin0 β mass par ⁅msBasis β i, msBasis β j⁆ =
          ⁅msRepLin0 β mass par (msBasis β i), msRepLin0 β mass par (msBasis β j)⁆ := by
        rw [msRepLin0_msBasis, msRepLin0_msBasis]; exact (msGenEnd0_lie_basis β mass par i j).symm
      have hl (x) (j) : msRepLin0 β mass par ⁅x, msBasis β j⁆ =
          ⁅msRepLin0 β mass par x, msRepLin0 β mass par (msBasis β j)⁆ := by
        rw [msAlg_eq_sum x]; simp only [add_lie, smul_lie, map_add, map_smul, hb]
      change msRepLin0 β mass par ⁅a, b⁆ = ⁅msRepLin0 β mass par a, msRepLin0 β mass par b⁆
      rw [msAlg_eq_sum b]; simp only [lie_add, lie_smul, map_add, map_smul, hl] }

/-- Lie algebra homomorphism from `MetaSchrodingerAlg β` into `Module.End ℂ SmoothPosField3`
for arbitrary scaling parameters `par : OpParams`. -/
def msRepHom (β mass : ℂ) (par : OpParams) :
    MetaSchrodingerAlg β →ₗ⁅ℂ⁆ Module.End ℂ SmoothPosField3 :=
  ((ageingScale3 par.xi).lieConj (R := ℂ)).toLieHom.comp (msRepHom0 β mass { par with xi := 0 })

@[simp] theorem msRepHom_msBasis (β mass : ℂ) (par : OpParams) (tag : MSGenTag) :
    msRepHom β mass par (msBasis β tag) = msGenEnd β mass par tag := by
  have hp : ({ par with xi := par.xi } : OpParams) = par := by cases par; rfl
  rw [msRepHom, LieHom.comp_apply, msRepLin0_msBasis β mass _ tag |>
      (show msRepHom0 β mass { par with xi := 0 } (msBasis β tag) = _ from ·),
    LieEquiv.coe_toLieHom, LinearEquiv.lieConj_apply, LinearEquiv.conj_apply,
    LinearMap.comp_assoc, ← msAge_eq_conj_msStd β mass par par.xi tag, hp]

theorem msRepHom_apply (β mass : ℂ) (par : OpParams) (a : MetaSchrodingerAlg β) :
    msRepHom β mass par a = a.xm1 • msGenEnd β mass par .xm1 + a.x0 • msGenEnd β mass par .x0 +
      a.x1 • msGenEnd β mass par .x1 + a.ym1 • msGenEnd β mass par .ym1 +
      a.y0 • msGenEnd β mass par .y0 + a.y1 • msGenEnd β mass par .y1 +
      a.ypm • msGenEnd β mass par .ypm + a.ypp • msGenEnd β mass par .ypp +
      a.m0 • msGenEnd β mass par .m0 := by
  conv_lhs => rw [msAlg_eq_sum a]; simp only [map_add, map_smul, msRepHom_msBasis]

private theorem msRepHom0_injective (β mass : ℂ) (hm : mass ≠ 0) (par : OpParams) :
    Function.Injective (msRepHom0 β mass par) := by
  intro a b hab; suffices ∀ z : MetaSchrodingerAlg β, msRepHom0 β mass par z = 0 → z = 0 from
    sub_eq_zero.mp (this (a - b) (by rw [map_sub, hab, sub_self]))
  intro z hz
  let R (t q p : ℝ) : ℂ := z.x0 * (-par.delta + (3 / 2 : ℂ)) -
    z.x1 * ((2 * par.delta - 3) * (t : ℂ)) - z.ym1 * (Complex.I * (q : ℂ)) -
    z.y0 * (Complex.I * (t : ℂ) * (q : ℂ) + (par.gamma - β)) -
    z.y1 * (Complex.I * (t : ℂ) ^ 2 * (q : ℂ) + 2 * (par.gamma - β) * (t : ℂ)) -
    z.ypm * (Complex.I * (p : ℂ)) - z.ypp * (Complex.I * (t : ℂ) * (p : ℂ)) - z.m0 * mass
  have hev (f : SmoothPosField3) (hfq : dq3End f = 0) (hfp : dp3End f = 0) (t : ℝ) (ht : 0 < t)
      (q p : ℝ) : -((z.xm1 + (t : ℂ) * z.x0 + (t : ℂ) ^ 2 * z.x1) * dt3End f (⟨t, ht⟩, q, p)) +
        R t q p * f (⟨t, ht⟩, q, p) = 0 := by
    have h := DFunLike.congr_fun (DFunLike.congr_fun hz f) (⟨t, ht⟩, q, p)
    have hq2 : dq3sqEnd f = 0 := by rw [dq3sqEnd, mul_apply_eq_comp, hfq, map_zero]
    have hp2 : dp3sqEnd f = 0 := by rw [dp3sqEnd, mul_apply_eq_comp, hfp, map_zero]
    change (msRepLin0 β mass par z) f (⟨t, ht⟩, q, p) = 0 at h
    simp only [msRepLin0, LinearMap.coe_mk, AddHom.coe_mk, msGenEnd, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      mul_apply_eq_comp, one_apply_eq_self, hfq, hfp, hq2, hp2, map_zero, zero_smul, add_apply,
      sub_apply, neg_apply, smul_apply, zero_apply, smul_eq_mul, mulT3_apply, mulQ3_apply,
      mulP3_apply] at h
    dsimp only [R]; linear_combination h
  have hc (t : ℝ) (ht : 0 < t) (q p : ℝ) : R t q p = 0 := by
    simpa [show (dt3End : Module.End ℂ _) (const3 1) = 0 from derivHalf_constHalf _ _] using
      hev (const3 1) (derivHalf_constHalf _ _) (derivHalf_constHalf _ _) t ht q p
  obtain ⟨hym1, hy0, hy1⟩ := vandermonde3_of fun t ht => by
    have h1 := hc t ht 1 0; have h0 := hc t ht 0 0; dsimp only [R] at h1 h0
    exact (mul_eq_zero.mp (show -Complex.I * (z.ym1 + (t : ℂ) * z.y0 + (t : ℂ) ^ 2 * z.y1) = 0
      by push_cast at h1 h0; linear_combination h1 - h0)).resolve_left
      (neg_ne_zero.mpr Complex.I_ne_zero)
  obtain ⟨hypm, hypp, _⟩ := vandermonde3_of fun t ht => by
    have h1 := hc t ht 0 1; have h0 := hc t ht 0 0; dsimp only [R] at h1 h0
    exact (mul_eq_zero.mp (show -Complex.I * (z.ypm + (t : ℂ) * z.ypp + (t : ℂ) ^ 2 * 0) = 0
      by push_cast at h1 h0; linear_combination h1 - h0)).resolve_left
      (neg_ne_zero.mpr Complex.I_ne_zero)
  obtain ⟨hxm1, hx0, hx1⟩ := vandermonde3_of fun t ht => by
    have h := hev tCoord3 (by ext x; unfold dq3End; rw [derivHalf_tCoordHalf]; rfl)
      (by ext x; unfold dp3End; rw [derivHalf_tCoordHalf]; rfl) t ht 0 0
    have hdt : dt3End tCoord3 = const3 1 := by rw [dt3End]; exact derivHalf_tCoordHalf _
    rw [hdt, hc t ht 0 0] at h; simp only [const3, constHalf_apply, mul_one] at h
    change z.xm1 + (t : ℂ) * z.x0 + (t : ℂ) ^ 2 * z.x1 = 0; linear_combination -h
  have hm0raw := hc 1 zero_lt_one 0 0; dsimp only [R] at hm0raw
  rw [hx0, hx1, hym1, hy0, hy1, hypm, hypp] at hm0raw; push_cast at hm0raw
  have hm0 : z.m0 = 0 :=
    (mul_eq_zero.mp (by linear_combination hm0raw)).resolve_right (neg_ne_zero.mpr hm)
  rw [ms_zero_eq]; ext <;> assumption

/-- Faithfulness of `msRepHom β mass par` for all `β`, `mass ≠ 0`, and `par : OpParams`. -/
theorem msRepHom_injective (β mass : ℂ) (hm : mass ≠ 0) (par : OpParams) :
    Function.Injective (msRepHom β mass par) :=
  fun _ _ h => msRepHom0_injective β mass hm { par with xi := 0 }
    (EquivLike.injective ((ageingScale3 par.xi).lieConj (R := ℂ)) (by simpa [msRepHom] using h))

end LieRepresentationsAndFaithfulness

end Papers.arxiv_2305_18155

end
