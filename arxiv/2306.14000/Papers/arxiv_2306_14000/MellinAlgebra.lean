module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Liflyand, A. Mirotin, "Algebras of
   Hausdorff Operators on the Real Line", arXiv:2306.14000, https://arxiv.org/abs/2306.14000,
   DOI: https://doi.org/10.1007/s10958-023-06275-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.ContinuousWiener.Algebra
public import PaperLib.Analysis.Fourier.ContinuousWiener.Characters
public import PaperLib.Analysis.MellinTransform.Plancherel
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Angular Wiener Algebra $W_0(\mathbb{R})$ and Unitary Split Mellin Transform

This module develops the Fourier-analytic and Mellin--Plancherel foundations for one-dimensional
Hausdorff operator algebras (`main.tex`, `arXiv:2306.14000`):

1. **Angular Fourier transform and continuous Wiener algebra $W_0(\mathbb{R})$**:
   Rescaling the standard Fourier transform on $L^1(\mathbb{R})$ by $s \mapsto s / (2\pi)$ via
   `c0ScaleEquiv` produces the injective contractive $\star$-algebra homomorphism
   `fourierC₀Angle : L1ConvStarAlgebra ℝ →⋆ₙₐ[ℂ] C₀(ℝ, ℂ)` with convention
   $\widehat{g}(s) = \int_{\mathbb{R}} e^{-ist} g(t)\,dt$ and range
   `wienerSubalgebraAngle`. We establish non-unitality, non-closedness in
   $C_0(\mathbb{R}, \mathbb{C})$, and the $0$-preserving continuous Wiener--Lévy holomorphic
   functional calculus theorem.
2. **Unitary half-line Mellin isomorphism**:
   Specializing `MeasureTheory.mellinPlancherelₗᵢ` to the critical line $\mathrm{Re}\,s = 1/2$
   where `mellinMeasure (1 / 2) = volume.restrict (Set.Ioi 0)` and normalizing the vertical
   measure `(2 * π)⁻¹ dy` via `TauCeti.weightL2Isometry` gives the unitary operator
   `mellinHalfLineEquiv` on `Lp ℂ 2 (volume.restrict (Set.Ioi 0))` onto
   `Lp ℂ 2 volume` and its explicit integral representation on
   $L^1(\mathbb{R}_+, x^{-1/2}\,dx) \cap L^2(\mathbb{R}_+)$.
3. **Unitary split Mellin transform and dilation equivariance**:
   Splitting $L^2(\mathbb{R})$ into positive and reflected negative half-lines via
   `splitHalfLineEquiv` and packaging pairs via
   `pairToLpEuclideanEquiv` yields the unitary equivalence
   `mellinSplitEquiv` from `Lp ℂ 2 volume` onto
   `Lp (EuclideanSpace ℂ (Fin 2)) 2 volume`, together with the half-line dilation identity
   `mellinHalfLineEquiv_dilate`.

## Main declarations

* `c0ScaleEquiv`, `c0ScaleIsometryEquiv`:
  rescaling automorphism and linear isometry of $C_0(\mathbb{R}, \mathbb{C})$ sending
  `f ↦ (fun s ↦ f (s / (2 * π)))`.
* `fourierC₀Angle`, `wienerSubalgebraAngle`,
  `fourierC₀AngleEquiv`: angular $L^1(\mathbb{R})$ Fourier transform and
  continuous Wiener $\star$-subalgebra $W_0(\mathbb{R}) \subseteq C_0(\mathbb{R}, \mathbb{C})$.
* `wienerSubalgebraAngle_no_left_identity`,
  `not_isClosed_wienerSubalgebraAngle`,
  `exists_l1Conv_fourierC₀Angle_comp_of_holomorphic`,
  `wienerSubalgebraAngle_holomorphicCalculus`:
  algebraic, topological, and holomorphic Wiener--Lévy properties of $W_0(\mathbb{R})$.
* `mellinMeasure_half`, `mellinVerticalToVolume`,
  `mellinHalfLineEquiv`,
  `coeFn_mellinHalfLineEquiv_of_integrable`:
  unitary half-line Mellin isomorphism at abscissa $1/2$.
* `splitHalfLineEquiv`, `pairToLpEuclideanEquiv`,
  `mellinSplitEquiv`,
  `coeFn_mellinSplitEquiv_of_integrable`,
  `dilateHalfLine`, `mellinHalfLineEquiv_dilate`:
  unitary splitting $L^2(\mathbb{R}) \simeq_{\ell^2} L^2(\mathbb{R}, \mathbb{C}^2)$ and
  dilation intertwiner.

## Source correspondence

* `main.tex` (`arXiv:2306.14000`):
  * Eqs. (6)–(7) (`main.tex:173-179`): `fourierC₀Angle`,
    `fourierC₀Angle_ofIntegrable_apply`,
    `wienerSubalgebraAngle`.
  * Theorem 2 (`main.tex:159-233`, Wiener-algebra ingredients):
    `wienerSubalgebraAngle_no_left_identity`,
    `not_isClosed_wienerSubalgebraAngle`.
  * Section 3 (unitary split Mellin transform $\mathcal{U}$ and Wiener--Lévy calculus):
    `mellinHalfLineEquiv`, `mellinSplitEquiv`,
    `mellinHalfLineEquiv_dilate`,
    `exists_l1Conv_fourierC₀Angle_comp_of_holomorphic`,
    `wienerSubalgebraAngle_holomorphicCalculus`.

-/

public section
noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap ZeroAtInfty

namespace Papers.arxiv_2306_14000

/-! ### Angular Fourier transform and continuous Wiener algebra $W_0(\mathbb{R})$ -/

section AngularWiener

private def twoPiHomeo : ℝ ≃ₜ ℝ :=
  Homeomorph.mulRight₀ (2 * Real.pi) Real.two_pi_pos.ne'

private theorem twoPiHomeo_apply (ξ : ℝ) : twoPiHomeo ξ = 2 * Real.pi * ξ := by
  change ξ * (2 * Real.pi) = 2 * Real.pi * ξ
  ring

private theorem twoPiHomeo_symm_apply (s : ℝ) : twoPiHomeo.symm s = s / (2 * Real.pi) := by
  change s * (2 * Real.pi)⁻¹ = s / (2 * Real.pi)
  rw [div_eq_mul_inv]

/-- Scaling $\star$-automorphism of `C₀(ℝ, ℂ)` sending `f` to `s ↦ f (s / (2 * π))`. -/
def c0ScaleEquiv : C₀(ℝ, ℂ) ≃⋆ₐ[ℂ] C₀(ℝ, ℂ) where
  toFun f := f.comp twoPiHomeo.symm.toCocompactMap
  invFun f := f.comp twoPiHomeo.toCocompactMap
  left_inv f := by
    ext ξ
    simp
  right_inv f := by
    ext s
    simp
  map_mul' _ _ := by
    ext s
    simp
  map_add' _ _ := by
    ext s
    simp
  map_smul' _ _ := by
    ext s
    simp
  map_star' _ := by
    ext s
    simp

/-- Pointwise evaluation of `c0ScaleEquiv`. -/
@[simp]
theorem c0ScaleEquiv_apply (f : C₀(ℝ, ℂ)) (s : ℝ) :
    c0ScaleEquiv f s = f (s / (2 * Real.pi)) := by
  change f (twoPiHomeo.symm s) = f (s / (2 * Real.pi))
  rw [twoPiHomeo_symm_apply]

/-- Pointwise evaluation of `c0ScaleEquiv.symm`. -/
@[simp]
theorem c0ScaleEquiv_symm_apply (f : C₀(ℝ, ℂ)) (ξ : ℝ) :
    c0ScaleEquiv.symm f ξ = f (2 * Real.pi * ξ) := by
  change f (twoPiHomeo ξ) = f (2 * Real.pi * ξ)
  rw [twoPiHomeo_apply]

/-- Isometric linear equivalence on `C₀(ℝ, ℂ)` underlying `c0ScaleEquiv`. -/
def c0ScaleIsometryEquiv : C₀(ℝ, ℂ) ≃ₗᵢ[ℂ] C₀(ℝ, ℂ) :=
  ZeroAtInftyContinuousMap.congrLeft ℂ ℂ twoPiHomeo

/-- Agreement of `c0ScaleIsometryEquiv` and `c0ScaleEquiv`. -/
theorem c0ScaleIsometryEquiv_apply (f : C₀(ℝ, ℂ)) :
    c0ScaleIsometryEquiv f = c0ScaleEquiv f := by
  ext s
  rw [c0ScaleIsometryEquiv, ZeroAtInftyContinuousMap.congrLeft_apply, twoPiHomeo_symm_apply,
    c0ScaleEquiv_apply]

/-- `c0ScaleEquiv` preserves the uniform norm on `C₀(ℝ, ℂ)`. -/
@[simp]
theorem norm_c0ScaleEquiv (f : C₀(ℝ, ℂ)) : ‖c0ScaleEquiv f‖ = ‖f‖ := by
  rw [← c0ScaleIsometryEquiv_apply]
  exact c0ScaleIsometryEquiv.norm_map f

/-- Angular-frequency Fourier transform `L1ConvStarAlgebra ℝ →⋆ₙₐ[ℂ] C₀(ℝ, ℂ)` with exponent
`-i s t` (without the `2π` factor in the phase). -/
def fourierC₀Angle : L1ConvStarAlgebra ℝ →⋆ₙₐ[ℂ] C₀(ℝ, ℂ) :=
  c0ScaleEquiv.toNonUnitalStarAlgHom.comp (Real.fourierTransformC₀ (V := ℝ))

/-- Relation between `fourierC₀Angle` and `Real.fourierTransformC₀`. -/
theorem fourierC₀Angle_eq_fourierTransformC₀ (a : L1ConvStarAlgebra ℝ) (s : ℝ) :
    fourierC₀Angle a s = Real.fourierTransformC₀ a (s / (2 * Real.pi)) := by
  change c0ScaleEquiv (Real.fourierTransformC₀ a) s = _
  rw [c0ScaleEquiv_apply]

private theorem fourier_div_two_pi_eq_angle (g : ℝ → ℂ) (s : ℝ) :
    𝓕 g (s / (2 * Real.pi)) = ∫ t : ℝ, Complex.exp (-(s * t : ℂ) * Complex.I) * g t := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
  congr 2
  have harg : 2 * Real.pi * -(s / (2 * Real.pi) * t) = -(s * t) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [h2pi]
  rw [harg]
  push_cast
  rfl

/-- Pointwise evaluation of `fourierC₀Angle a` as the angular Fourier integral
`∫ t, Complex.exp (-(s * t : ℂ) * Complex.I) * a.ofConv t`. -/
@[simp]
theorem fourierC₀Angle_apply (a : L1ConvStarAlgebra ℝ) (s : ℝ) :
    fourierC₀Angle a s = ∫ t : ℝ, Complex.exp (-(s * t : ℂ) * Complex.I) * a.ofConv t := by
  rw [fourierC₀Angle_eq_fourierTransformC₀, Real.fourierTransformC₀_apply]
  exact fourier_div_two_pi_eq_angle _ s

/-- Evaluation of `fourierC₀Angle` on `L1ConvStarAlgebra.ofIntegrable g hg`. -/
theorem fourierC₀Angle_ofIntegrable_apply (g : ℝ → ℂ) (hg : Integrable g) (s : ℝ) :
    fourierC₀Angle (L1ConvStarAlgebra.ofIntegrable g hg) s =
      ∫ t : ℝ, Complex.exp (-(s * t : ℂ) * Complex.I) * g t := by
  rw [fourierC₀Angle_eq_fourierTransformC₀, Real.fourierTransformC₀_ofIntegrable_apply]
  exact fourier_div_two_pi_eq_angle g s

/-- Contractive uniform norm bound `‖fourierC₀Angle a‖ ≤ ‖a‖`. -/
theorem norm_fourierC₀Angle_le (a : L1ConvStarAlgebra ℝ) : ‖fourierC₀Angle a‖ ≤ ‖a‖ := by
  change ‖c0ScaleEquiv (Real.fourierTransformC₀ a)‖ ≤ ‖a‖
  rw [norm_c0ScaleEquiv]
  exact Real.norm_fourierTransformC₀_le a

/-- Uniqueness of the angular Fourier transform on `L1ConvStarAlgebra ℝ`. -/
theorem fourierC₀Angle_injective : Function.Injective fourierC₀Angle := by
  change Function.Injective
    (c0ScaleEquiv.toNonUnitalStarAlgHom.comp (Real.fourierTransformC₀ (V := ℝ)))
  exact c0ScaleEquiv.injective.comp Real.fourierTransformC₀_injective

/-- The continuous angular Wiener $\star$-subalgebra
$W_0(\mathbb{R}) \subseteq C_0(\mathbb{R}, \mathbb{C})$, defined as the range of
`fourierC₀Angle`. -/
def wienerSubalgebraAngle : NonUnitalStarSubalgebra ℂ C₀(ℝ, ℂ) :=
  fourierC₀Angle.range

/-- Membership characterization for `wienerSubalgebraAngle`. -/
@[simp]
theorem mem_wienerSubalgebraAngle_iff (f : C₀(ℝ, ℂ)) :
    f ∈ wienerSubalgebraAngle ↔ ∃ a : L1ConvStarAlgebra ℝ, fourierC₀Angle a = f :=
  Iff.rfl

/-- Every angular Fourier transform lies in `wienerSubalgebraAngle`. -/
theorem fourierC₀Angle_mem_wienerSubalgebraAngle (a : L1ConvStarAlgebra ℝ) :
    fourierC₀Angle a ∈ wienerSubalgebraAngle :=
  ⟨a, rfl⟩

/-- The non-unital $\star$-algebra isomorphism between `L1ConvStarAlgebra ℝ` and
`wienerSubalgebraAngle`. -/
def fourierC₀AngleEquiv : L1ConvStarAlgebra ℝ ≃⋆ₐ[ℂ] wienerSubalgebraAngle :=
  StarAlgEquiv.ofInjective' fourierC₀Angle fourierC₀Angle_injective

/-- Coercion of `fourierC₀AngleEquiv a` back to `C₀(ℝ, ℂ)` is
`fourierC₀Angle a`. -/
@[simp]
theorem fourierC₀AngleEquiv_apply (a : L1ConvStarAlgebra ℝ) :
    ((fourierC₀AngleEquiv a : wienerSubalgebraAngle) : C₀(ℝ, ℂ)) = fourierC₀Angle a := by
  rw [fourierC₀AngleEquiv]
  rfl

/-- Applying `fourierC₀Angle` to the inverse of `fourierC₀AngleEquiv` recovers
the element of `wienerSubalgebraAngle`. -/
@[simp]
theorem fourierC₀Angle_symm_apply (f : wienerSubalgebraAngle) :
    fourierC₀Angle (fourierC₀AngleEquiv.symm f) = (f : C₀(ℝ, ℂ)) :=
  congrArg Subtype.val (fourierC₀AngleEquiv.apply_symm_apply f)

private theorem mem_wienerSubalgebraAngle_iff_symm_mem (f : C₀(ℝ, ℂ)) :
    f ∈ wienerSubalgebraAngle ↔ c0ScaleEquiv.symm f ∈ Real.wienerSubalgebra ℝ := by
  rw [mem_wienerSubalgebraAngle_iff, Real.mem_wienerSubalgebra_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    exact (c0ScaleEquiv.symm_apply_apply (Real.fourierTransformC₀ a)).symm
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have h := congrArg c0ScaleEquiv ha
    rw [c0ScaleEquiv.apply_symm_apply] at h
    exact h

/-- `wienerSubalgebraAngle` has no left multiplicative identity. -/
theorem wienerSubalgebraAngle_no_left_identity (u : wienerSubalgebraAngle) :
    ∃ f : wienerSubalgebraAngle, u * f ≠ f := by
  let u' : Real.wienerSubalgebra ℝ :=
    ⟨c0ScaleEquiv.symm (u : C₀(ℝ, ℂ)), (mem_wienerSubalgebraAngle_iff_symm_mem _).1 u.2⟩
  obtain ⟨f', hf'⟩ := Real.wienerSubalgebra_no_left_identity u'
  refine ⟨⟨c0ScaleEquiv (f' : C₀(ℝ, ℂ)), ?_⟩, fun hmul ↦ hf' ?_⟩
  · rw [mem_wienerSubalgebraAngle_iff_symm_mem, c0ScaleEquiv.symm_apply_apply]
    exact f'.2
  · apply Subtype.ext
    have hmul' : (u : C₀(ℝ, ℂ)) * c0ScaleEquiv (f' : C₀(ℝ, ℂ)) =
        c0ScaleEquiv (f' : C₀(ℝ, ℂ)) :=
      congrArg Subtype.val hmul
    have hsym := congrArg c0ScaleEquiv.symm hmul'
    simpa [u', map_mul, c0ScaleEquiv.symm_apply_apply] using hsym

/-- `wienerSubalgebraAngle` is not closed in `C₀(ℝ, ℂ)` with respect to the
uniform norm. -/
theorem not_isClosed_wienerSubalgebraAngle :
    ¬ IsClosed (wienerSubalgebraAngle : Set C₀(ℝ, ℂ)) := by
  intro hclosed
  have heq : (Real.wienerSubalgebra ℝ : Set C₀(ℝ, ℂ)) =
      c0ScaleIsometryEquiv ⁻¹' (wienerSubalgebraAngle : Set C₀(ℝ, ℂ)) := by
    ext f
    change f ∈ Real.wienerSubalgebra ℝ ↔ c0ScaleIsometryEquiv f ∈ wienerSubalgebraAngle
    rw [c0ScaleIsometryEquiv_apply, mem_wienerSubalgebraAngle_iff_symm_mem,
      c0ScaleEquiv.symm_apply_apply]
  apply Real.not_isClosed_wienerSubalgebra (V := ℝ)
  rw [heq]
  exact hclosed.preimage c0ScaleIsometryEquiv.continuous

private theorem range_fourierC₀Angle_eq (a : L1ConvStarAlgebra ℝ) :
    Set.range (fourierC₀Angle a) = Set.range (Real.fourierTransformC₀ a) := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s / (2 * Real.pi), (fourierC₀Angle_eq_fourierTransformC₀ a s).symm⟩
  · rintro ⟨ξ, rfl⟩
    refine ⟨2 * Real.pi * ξ, ?_⟩
    rw [fourierC₀Angle_eq_fourierTransformC₀, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- **$0$-preserving continuous Wiener--Lévy theorem (in `L1ConvStarAlgebra ℝ`)** for the angular
Fourier transform `fourierC₀Angle`. -/
theorem exists_l1Conv_fourierC₀Angle_comp_of_holomorphic
    (a : L1ConvStarAlgebra ℝ) {U : Opens ℂ}
    (hU : Set.range (fourierC₀Angle a) ∪ {0} ⊆ (U : Set ℂ))
    (F : TauCeti.holomorphicFunctions U)
    (hF0 : F.val ⟨0, hU (Or.inr rfl)⟩ = 0) :
    ∃! b : L1ConvStarAlgebra ℝ, ∀ s : ℝ,
      fourierC₀Angle b s = F.val ⟨fourierC₀Angle a s, hU (Or.inl ⟨s, rfl⟩)⟩ := by
  have hU' : Set.range (Real.fourierTransformC₀ a) ∪ {0} ⊆ (U : Set ℂ) := by
    rwa [← range_fourierC₀Angle_eq a]
  obtain ⟨b, hb, huniq⟩ := Real.exists_l1Conv_fourierTransformC₀_comp_of_holomorphic a hU' F hF0
  refine ⟨b, fun s ↦ ?_, fun b' hb' ↦ huniq b' fun ξ ↦ ?_⟩
  · have hbs := hb (s / (2 * Real.pi))
    rw [← fourierC₀Angle_eq_fourierTransformC₀] at hbs
    simpa only [fourierC₀Angle_eq_fourierTransformC₀] using hbs
  · have hs := hb' (2 * Real.pi * ξ)
    have h2pi : 2 * Real.pi * ξ / (2 * Real.pi) = ξ :=
      mul_div_cancel_left₀ _ Real.two_pi_pos.ne'
    rw [fourierC₀Angle_eq_fourierTransformC₀, h2pi] at hs
    simpa only [fourierC₀Angle_eq_fourierTransformC₀, h2pi] using hs

/-- **$0$-preserving continuous Wiener--Lévy theorem (existence in `W₀(ℝ)`)**: if
`f ∈ wienerSubalgebraAngle` and `F` is holomorphic on an open neighborhood `U` of
`Set.range f ∪ {0}` with `F 0 = 0`, there exists `g ∈ wienerSubalgebraAngle` agreeing pointwise
with `s ↦ F (f s)`. -/
theorem exists_mem_wienerSubalgebraAngle_holomorphic_comp
    {f : C₀(ℝ, ℂ)} (hf : f ∈ wienerSubalgebraAngle) {U : Opens ℂ}
    (hU : Set.range f ∪ {0} ⊆ (U : Set ℂ))
    (F : TauCeti.holomorphicFunctions U)
    (hF0 : F.val ⟨0, hU (Or.inr rfl)⟩ = 0) :
    ∃ g ∈ wienerSubalgebraAngle, ∀ s : ℝ,
      g s = F.val ⟨f s, hU (Or.inl ⟨s, rfl⟩)⟩ := by
  obtain ⟨a, rfl⟩ := (mem_wienerSubalgebraAngle_iff f).1 hf
  obtain ⟨b, hb, _⟩ := exists_l1Conv_fourierC₀Angle_comp_of_holomorphic a hU F hF0
  exact ⟨fourierC₀Angle b, fourierC₀Angle_mem_wienerSubalgebraAngle b, hb⟩

/-- **$0$-preserving continuous Wiener--Lévy theorem (`wienerSubalgebraAngle` closure)**:
if `f ∈ wienerSubalgebraAngle` and `F` is holomorphic on an open neighborhood `U` of
`Set.range f ∪ {0}` with `F 0 = 0`, then any `g : C₀(ℝ, ℂ)` agreeing pointwise with
`s ↦ F (f s)` belongs to `wienerSubalgebraAngle`. -/
theorem wienerSubalgebraAngle_holomorphicCalculus
    {f : C₀(ℝ, ℂ)} (hf : f ∈ wienerSubalgebraAngle) {U : Opens ℂ}
    (hU : Set.range f ∪ {0} ⊆ (U : Set ℂ))
    (F : TauCeti.holomorphicFunctions U)
    (hF0 : F.val ⟨0, hU (Or.inr rfl)⟩ = 0)
    {g : C₀(ℝ, ℂ)} (hg : ∀ s : ℝ, g s = F.val ⟨f s, hU (Or.inl ⟨s, rfl⟩)⟩) :
    g ∈ wienerSubalgebraAngle := by
  obtain ⟨g₀, hg₀, hEq⟩ := exists_mem_wienerSubalgebraAngle_holomorphic_comp hf hU F hF0
  have hge : g = g₀ := by
    ext s
    exact (hg s).trans (hEq s).symm
  rwa [hge]

end AngularWiener

/-! ### Unitary half-line Mellin isomorphism -/

section HalfLineMellin

/-- At critical abscissa `σ = 1 / 2`, the weighted multiplicative Mellin measure
`MeasureTheory.mellinMeasure (1 / 2)` coincides with Lebesgue measure restricted to `(0, ∞)`. -/
theorem mellinMeasure_half :
    mellinMeasure (1 / 2 : ℝ) = volume.restrict (Set.Ioi (0 : ℝ)) := by
  rw [mellinMeasure_def]
  have hw : (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * (1 / 2 : ℝ) - 1))) = 1 := by
    ext t
    rw [show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    rfl
  rw [hw, withDensity_one]

private lemma mellinVerticalMeasure_eq_withDensity :
    mellinVerticalMeasure =
      (volume : Measure ℝ).withDensity (fun _ : ℝ ↦ ENNReal.ofReal (2 * Real.pi)⁻¹) := by
  rw [mellinVerticalMeasure_def, withDensity_const]

private lemma ae_inv_two_pi_pos :
    ∀ᵐ _ : ℝ ∂(volume : Measure ℝ), 0 < (2 * Real.pi)⁻¹ :=
  .of_forall fun _ ↦ inv_pos.2 Real.two_pi_pos

/-- Unitary identification `Lp ℂ 2 mellinVerticalMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)`
multiplying by `(2 * π)⁻¹/²` via `TauCeti.weightL2Isometry`. -/
def mellinVerticalToVolume :
    Lp ℂ 2 mellinVerticalMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℂ) mellinVerticalMeasure_eq_withDensity).trans
    (TauCeti.weightL2Isometry ℂ (volume : Measure ℝ) (fun _ : ℝ ↦ (2 * Real.pi)⁻¹)
      ae_inv_two_pi_pos measurable_const.aemeasurable)

/-- Almost-everywhere evaluation of `mellinVerticalToVolume`. -/
theorem coeFn_mellinVerticalToVolume (g : Lp ℂ 2 mellinVerticalMeasure) :
    (mellinVerticalToVolume g : ℝ → ℂ) =ᵐ[volume]
      fun s : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * g s := by
  have hwt := TauCeti.coeFn_weightL2Isometry ℂ (volume : Measure ℝ)
    (fun _ : ℝ ↦ (2 * Real.pi)⁻¹) ae_inv_two_pi_pos measurable_const.aemeasurable
    (TauCeti.castLpₗᵢ (𝕜 := ℂ) mellinVerticalMeasure_eq_withDensity g)
  filter_upwards [hwt] with s hs
  change (TauCeti.weightL2Isometry ℂ (volume : Measure ℝ) (fun _ : ℝ ↦ (2 * Real.pi)⁻¹)
    ae_inv_two_pi_pos measurable_const.aemeasurable
    (TauCeti.castLpₗᵢ (𝕜 := ℂ) mellinVerticalMeasure_eq_withDensity g) : ℝ → ℂ) s = _ at hs
  rw [mellinVerticalToVolume, LinearIsometryEquiv.trans_apply, hs, TauCeti.coeFn_castLpₗᵢ,
    Complex.real_smul, Real.sqrt_inv, Complex.ofReal_inv]

/-- Almost-everywhere evaluation of `mellinVerticalToVolume.symm`. -/
theorem coeFn_mellinVerticalToVolume_symm (h : Lp ℂ 2 (volume : Measure ℝ)) :
    (mellinVerticalToVolume.symm h : ℝ → ℂ) =ᵐ[volume]
      fun s : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * h s := by
  have hwt := TauCeti.coeFn_weightL2Isometry_symm ℂ (volume : Measure ℝ)
    (fun _ : ℝ ↦ (2 * Real.pi)⁻¹) ae_inv_two_pi_pos measurable_const.aemeasurable h
  filter_upwards [hwt] with s hs
  have hsym : (mellinVerticalToVolume.symm h : ℝ → ℂ) s =
      ((TauCeti.weightL2Isometry ℂ (volume : Measure ℝ) (fun _ : ℝ ↦ (2 * Real.pi)⁻¹)
        ae_inv_two_pi_pos measurable_const.aemeasurable).symm h : ℝ → ℂ) s := by
    rw [mellinVerticalToVolume, LinearIsometryEquiv.symm_trans,
      LinearIsometryEquiv.trans_apply, TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ]
  rw [hsym, hs, Complex.real_smul, Real.sqrt_inv, inv_inv]

/-- Unitary half-line Mellin isomorphism
`Lp ℂ 2 (volume.restrict (Set.Ioi 0)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)` obtained by
composing `mellinPlancherelₗᵢ ℂ (1 / 2)` with `mellinVerticalToVolume`. -/
def mellinHalfLineEquiv :
    Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℂ) mellinMeasure_half.symm).trans
    ((mellinPlancherelₗᵢ ℂ (1 / 2 : ℝ)).trans mellinVerticalToVolume)

private lemma castLp_mellinMeasure_half (g : ℝ → ℂ)
    (hg₂ : MemLp g 2 (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg₂' : MemLp g 2 (mellinMeasure (1 / 2 : ℝ))) :
    TauCeti.castLpₗᵢ (𝕜 := ℂ) mellinMeasure_half.symm (hg₂.toLp g) = hg₂'.toLp g := by
  refine Lp.ext ?_
  have hcoe : (hg₂.toLp g : ℝ → ℂ) =ᵐ[mellinMeasure (1 / 2 : ℝ)] g := by
    rw [mellinMeasure_half]
    exact hg₂.coeFn_toLp
  filter_upwards [hcoe, hg₂'.coeFn_toLp] with x hx1 hx2
  rw [TauCeti.coeFn_castLpₗᵢ, hx1, hx2]

/-- Almost-everywhere integral formula for `mellinHalfLineEquiv` on
`L¹((0, ∞), x⁻¹/² dx) ∩ L²((0, ∞))`. -/
theorem coeFn_mellinHalfLineEquiv_of_integrable {g : ℝ → ℂ}
    (hg₁ : MellinConvergent g (1 / 2))
    (hg₂ : MemLp g 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    (mellinHalfLineEquiv (hg₂.toLp g) : ℝ → ℂ) =ᵐ[volume]
      fun s : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (-(1 / 2 : ℂ) + (s : ℂ) * Complex.I) * g x := by
  have hg₁' : MellinConvergent g ((1 / 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hg₁
  have hg₂' : MemLp g 2 (mellinMeasure (1 / 2 : ℝ)) := by
    rwa [mellinMeasure_half]
  have hcast := castLp_mellinMeasure_half g hg₂ hg₂'
  have hmp := coeFn_mellinPlancherelₗᵢ_toLp (F := ℂ) hg₁' hg₂'
  have hvt := coeFn_mellinVerticalToVolume (mellinPlancherelₗᵢ ℂ (1 / 2 : ℝ) (hg₂'.toLp g))
  have hm_eq : ∀ s : ℝ, mellin g ((1 / 2 : ℝ) + (s : ℂ) * Complex.I) =
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (-(1 / 2 : ℂ) + (s : ℂ) * Complex.I) * g x := by
    intro s
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  filter_upwards [hvt, hmp] with s hs1 hs2
  have heq : (mellinHalfLineEquiv (hg₂.toLp g) : ℝ → ℂ) s =
      (mellinVerticalToVolume (mellinPlancherelₗᵢ ℂ (1 / 2 : ℝ) (hg₂'.toLp g)) : ℝ → ℂ) s := by
    rw [mellinHalfLineEquiv, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.trans_apply, hcast]
  rw [heq, hs1, hs2, hm_eq s]

end HalfLineMellin

/-! ### Unitary splitting $L^2(\mathbb{R}) \simeq_{\ell^2} L^2(\mathbb{R}, \mathbb{C}^2)$
and dilation identity -/

section SplitAndDilation

private def negLpEquiv :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg volume)
    (Measure.measurePreserving_neg volume) (.of_forall neg_neg)

private theorem coeFn_negLpEquiv (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (negLpEquiv f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ f (-x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv _ _ _ _ f

private theorem negLpEquiv_negLpEquiv (f : Lp ℂ 2 (volume : Measure ℝ)) :
    negLpEquiv (negLpEquiv f) = f := by
  refine Lp.ext ?_
  have h1 := coeFn_negLpEquiv (negLpEquiv f)
  have h2 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    (coeFn_negLpEquiv f)
  filter_upwards [h1, h2] with x hx1 hx2
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, neg_neg]

private def extendIoiToVolume :
    Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℂ) Measure.restrict_univ).toLinearIsometry.comp
    (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℝ)
      (measurableSet_Ioi (a := (0 : ℝ))).nullMeasurableSet (Set.subset_univ _))

private theorem coeFn_extendIoiToVolume (g : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    (extendIoiToVolume g : ℝ → ℂ) =ᵐ[volume] Set.indicator (Set.Ioi (0 : ℝ)) (g : ℝ → ℂ) := by
  have h : (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℝ)
      (measurableSet_Ioi (a := (0 : ℝ))).nullMeasurableSet
      (Set.subset_univ _) g : ℝ → ℂ) =ᵐ[volume] Set.indicator (Set.Ioi (0 : ℝ)) (g : ℝ → ℂ) := by
    simpa only [Measure.restrict_univ] using
      TauCeti.coeFn_extendByZeroLpₗᵢ ℂ
        (measurableSet_Ioi (a := (0 : ℝ))).nullMeasurableSet
        (Set.subset_univ (Set.Ioi (0 : ℝ))) g
  filter_upwards [h] with x hx
  change ((TauCeti.castLpₗᵢ (𝕜 := ℂ) Measure.restrict_univ)
    (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℝ)
      (measurableSet_Ioi (a := (0 : ℝ))).nullMeasurableSet
      (Set.subset_univ _) g) : ℝ → ℂ) x = _
  rw [TauCeti.coeFn_castLpₗᵢ, hx]

private theorem restrict_Ioi_extendIoiToVolume
    (g : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ))
      (extendIoiToVolume g) = g := by
  refine Lp.ext ?_
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (Set.Ioi (0 : ℝ)) (extendIoiToVolume g),
    ae_restrict_of_ae (coeFn_extendIoiToVolume g),
    ae_restrict_mem measurableSet_Ioi] with x h1 h2 hx
  rw [h1, h2, Set.indicator_of_mem hx]

private theorem restrict_Ioi_neg_extendIoiToVolume
    (g : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ))
      (negLpEquiv (extendIoiToVolume g)) = 0 := by
  refine Lp.ext ?_
  have hneg : (negLpEquiv (extendIoiToVolume g) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ)) (g : ℝ → ℂ) (-x) :=
    (coeFn_negLpEquiv (extendIoiToVolume g)).trans
      ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
        (coeFn_extendIoiToVolume g))
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (Set.Ioi (0 : ℝ)) (negLpEquiv (extendIoiToVolume g)),
    ae_restrict_of_ae hneg, ae_restrict_mem measurableSet_Ioi,
    Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ)))] with x h1 h2 hx h0
  have hnot : -x ∉ Set.Ioi (0 : ℝ) := by
    simp only [Set.mem_Ioi, not_lt]
    linarith [show 0 < x from hx]
  simp only [h1, h2, Set.indicator_of_notMem hnot, h0, Pi.zero_apply]

private theorem inner_extendIoiToVolume_neg
    (g₁ g₂ : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    ⟪extendIoiToVolume g₁, negLpEquiv (extendIoiToVolume g₂)⟫_ℂ = 0 := by
  rw [L2.inner_def]
  have hneg : (negLpEquiv (extendIoiToVolume g₂) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ)) (g₂ : ℝ → ℂ) (-x) :=
    (coeFn_negLpEquiv (extendIoiToVolume g₂)).trans
      ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
        (coeFn_extendIoiToVolume g₂))
  have hzero : (fun x : ℝ ↦ ⟪(extendIoiToVolume g₁ : ℝ → ℂ) x,
      (negLpEquiv (extendIoiToVolume g₂) : ℝ → ℂ) x⟫_ℂ) =ᵐ[volume] 0 := by
    filter_upwards [coeFn_extendIoiToVolume g₁, hneg] with x hx1 hx2
    rw [Pi.zero_apply, hx1, hx2]
    rcases le_or_gt x 0 with hxle | hxpos
    · have hnot : x ∉ Set.Ioi (0 : ℝ) := not_lt.2 hxle
      rw [Set.indicator_of_notMem hnot, inner_zero_left]
    · have hnot : -x ∉ Set.Ioi (0 : ℝ) := not_lt.2 (neg_nonpos.2 hxpos.le)
      rw [Set.indicator_of_notMem hnot, inner_zero_right]
  rw [integral_congr_ae hzero]
  simp

private theorem split_reconstruct (f : Lp ℂ 2 (volume : Measure ℝ)) :
    extendIoiToVolume (LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ)) f) +
      negLpEquiv (extendIoiToVolume
        (LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ)) (negLpEquiv f))) = f := by
  refine Lp.ext ?_
  have h1 := coeFn_extendIoiToVolume
    (LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ)) f)
  have h1r : (LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ)) f : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] f :=
    LpToLpRestrictCLM_coeFn ℝ (Set.Ioi (0 : ℝ)) f
  have h2 := coeFn_extendIoiToVolume
    (LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ)) (negLpEquiv f))
  have h2r : (LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ))
      (negLpEquiv f) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] (negLpEquiv f : ℝ → ℂ) :=
    LpToLpRestrictCLM_coeFn ℝ (Set.Ioi (0 : ℝ)) (negLpEquiv f)
  have h2ext : (negLpEquiv (extendIoiToVolume
      (LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ)) (negLpEquiv f))) :
      ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
        (LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ))
          (negLpEquiv f) : ℝ → ℂ) (-x) :=
    (coeFn_negLpEquiv _).trans
      ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp h2)
  have h1_ind : (fun x : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ)) f : ℝ → ℂ) x) =ᵐ[volume]
      Set.indicator (Set.Ioi (0 : ℝ)) (f : ℝ → ℂ) :=
    (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioi).1 h1r
  have h2_ind : (fun x : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ))
        (negLpEquiv f) : ℝ → ℂ) (-x))
      =ᵐ[volume] fun x : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ)) (fun y : ℝ ↦ f (-y)) (-x) := by
    have h2' := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioi).1
      (h2r.trans (ae_restrict_of_ae (coeFn_negLpEquiv f)))
    exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp h2'
  have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  filter_upwards [Lp.coeFn_add
      (extendIoiToVolume (LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ)) f))
      (negLpEquiv (extendIoiToVolume
        (LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ)) (negLpEquiv f)))),
    h1, h1_ind, h2ext, h2_ind, hne0] with x hadd hx1 hx1i hx2 hx2i hxne
  rw [hadd, Pi.add_apply, hx1, hx1i, hx2, hx2i]
  rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
  · have hnot : x ∉ Set.Ioi (0 : ℝ) := not_lt.2 hxlt.le
    have hmem : -x ∈ Set.Ioi (0 : ℝ) := neg_pos.2 hxlt
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, neg_neg, zero_add]
  · exact absurd rfl hxne
  · have hmem : x ∈ Set.Ioi (0 : ℝ) := hxgt
    have hnot : -x ∉ Set.Ioi (0 : ℝ) := not_lt.2 (neg_nonpos.2 hxgt.le)
    rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero]

/-- Unitary half-line splitting of `L²(ℝ)` into `L²((0, ∞)) ⊕₂ L²((0, ∞))` sending
`f ↦ (f|_{x > 0}, x ↦ f (-x)|_{x > 0})`. -/
def splitHalfLineEquiv :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ]
      WithLp 2 (Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))) ×
        Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) where
  toFun f := WithLp.toLp 2
    (LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ)) f,
     LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ)) (negLpEquiv f))
  invFun p := extendIoiToVolume p.fst + negLpEquiv (extendIoiToVolume p.snd)
  left_inv := split_reconstruct
  right_inv p := by
    rw [WithLp.ext_iff, Prod.ext_iff]
    constructor
    · dsimp only
      rw [map_add, restrict_Ioi_extendIoiToVolume, restrict_Ioi_neg_extendIoiToVolume, add_zero]
      rfl
    · dsimp only
      rw [map_add, negLpEquiv_negLpEquiv, map_add, restrict_Ioi_neg_extendIoiToVolume,
        restrict_Ioi_extendIoiToVolume, zero_add]
      rfl
  map_add' f g := by
    rw [WithLp.ext_iff, Prod.ext_iff]
    exact ⟨map_add _ f g, by simp only [map_add]; rfl⟩
  map_smul' c f := by
    rw [WithLp.ext_iff, Prod.ext_iff]
    exact ⟨map_smul _ c f, by simp only [RingHom.id_apply, map_smul]; rfl⟩
  norm_map' f := by
    let p := WithLp.toLp 2
      (LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ)) f,
       LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Set.Ioi (0 : ℝ)) (negLpEquiv f))
    have hsq : ‖f‖ ^ 2 = ‖p‖ ^ 2 := by
      have horth : ⟪extendIoiToVolume p.fst, negLpEquiv (extendIoiToVolume p.snd)⟫_ℂ = 0 :=
        inner_extendIoiToVolume_neg p.fst p.snd
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (extendIoiToVolume p.fst) (negLpEquiv (extendIoiToVolume p.snd)) horth
      simp only [← sq] at hpyth
      have hrec : extendIoiToVolume p.fst + negLpEquiv (extendIoiToVolume p.snd) = f :=
        split_reconstruct f
      rw [hrec] at hpyth
      rw [hpyth, negLpEquiv.norm_map, extendIoiToVolume.norm_map, extendIoiToVolume.norm_map,
        WithLp.prod_norm_sq_eq_of_L2]
    exact (sq_eq_sq₀ (norm_nonneg p) (norm_nonneg f)).1 hsq.symm

/-- First coordinate of `splitHalfLineEquiv f` agrees with `f` almost
everywhere on `(0, ∞)`. -/
theorem coeFn_splitHalfLineEquiv_fst (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ((splitHalfLineEquiv f).fst : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f :=
  LpToLpRestrictCLM_coeFn ℂ (Set.Ioi (0 : ℝ)) f

/-- Second coordinate of `splitHalfLineEquiv f` agrees with `x ↦ f (-x)` almost
everywhere on `(0, ∞)`. -/
theorem coeFn_splitHalfLineEquiv_snd (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ((splitHalfLineEquiv f).snd : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun x : ℝ ↦ f (-x) :=
  (LpToLpRestrictCLM_coeFn ℂ (Set.Ioi (0 : ℝ)) (negLpEquiv f)).trans
    (ae_restrict_of_ae (coeFn_negLpEquiv f))

/-- On `(0, ∞)`, `splitHalfLineEquiv.symm p` agrees almost everywhere with `p.fst`. -/
theorem coeFn_splitHalfLineEquiv_symm_Ioi
    (p : WithLp 2 (Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))) ×
      Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))))) :
    (splitHalfLineEquiv.symm p : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] p.fst := by
  have h := coeFn_splitHalfLineEquiv_fst (splitHalfLineEquiv.symm p)
  rw [splitHalfLineEquiv.apply_symm_apply] at h
  exact h.symm

/-- On `(-∞, 0)`, `splitHalfLineEquiv.symm p` agrees almost everywhere with `x ↦ p.snd (-x)`. -/
theorem coeFn_splitHalfLineEquiv_symm_Iio
    (p : WithLp 2 (Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))) ×
      Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))))) :
    (splitHalfLineEquiv.symm p : ℝ → ℂ) =ᵐ[volume.restrict (Set.Iio (0 : ℝ))]
      fun x : ℝ ↦ p.snd (-x) := by
  have hsnd := coeFn_splitHalfLineEquiv_snd (splitHalfLineEquiv.symm p)
  rw [splitHalfLineEquiv.apply_symm_apply] at hsnd
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x) (volume.restrict (Set.Iio (0 : ℝ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ⟨measurable_neg, ?_⟩
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x
      simp
    conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [← hpre, Measure.restrict_map measurable_neg measurableSet_Ioi]
  filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hsnd.symm] with x hx
  dsimp only [Function.comp_apply] at hx
  simpa only [neg_neg] using hx

private def singleEuclideanCLM (i : Fin 2) : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (LinearMap.toSpanSingleton ℂ (EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace.single i (1 : ℂ))).toContinuousLinearMap

private theorem singleEuclideanCLM_apply (i : Fin 2) (z : ℂ) :
    singleEuclideanCLM i z = z • EuclideanSpace.single i (1 : ℂ) := rfl

private theorem norm_singleEuclideanCLM (i : Fin 2) (z : ℂ) :
    ‖singleEuclideanCLM i z‖ = ‖z‖ := by
  rw [singleEuclideanCLM_apply, norm_smul, EuclideanSpace.orthonormal_single.1 i, mul_one]

private theorem inner_singleEuclideanCLM_zero_one (z w : ℂ) :
    ⟪singleEuclideanCLM 0 z, singleEuclideanCLM 1 w⟫_ℂ = 0 := by
  rw [singleEuclideanCLM_apply, singleEuclideanCLM_apply, inner_smul_left, inner_smul_right,
    EuclideanSpace.orthonormal_single.2 (by decide : (0 : Fin 2) ≠ 1), mul_zero, mul_zero]

private theorem singleEuclideanCLM_add_eq (z w : ℂ) :
    singleEuclideanCLM 0 z + singleEuclideanCLM 1 w = WithLp.toLp 2 ![z, w] := by
  ext j
  fin_cases j <;> simp [singleEuclideanCLM_apply]

private theorem norm_compLpL_singleEuclidean (i : Fin 2) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖(singleEuclideanCLM i).compLpL 2 (volume : Measure ℝ) g‖ = ‖g‖ := by
  have hinner :
      ⟪(singleEuclideanCLM i).compLpL 2 (volume : Measure ℝ) g,
        (singleEuclideanCLM i).compLpL 2 (volume : Measure ℝ) g⟫_ℂ = ⟪g, g⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(singleEuclideanCLM i).coeFn_compLpL g] with s hs
    rw [hs, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_singleEuclideanCLM]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  have hsq : ‖(singleEuclideanCLM i).compLpL 2 (volume : Measure ℝ) g‖ ^ 2 = ‖g‖ ^ 2 := by
    exact_mod_cast hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private theorem inner_compLpL_singleEuclidean (g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪(singleEuclideanCLM 0).compLpL 2 (volume : Measure ℝ) g₁,
      (singleEuclideanCLM 1).compLpL 2 (volume : Measure ℝ) g₂⟫_ℂ = 0 := by
  rw [L2.inner_def]
  have h0 : (fun s : ℝ ↦ ⟪((singleEuclideanCLM 0).compLpL 2 (volume : Measure ℝ) g₁ :
      ℝ → EuclideanSpace ℂ (Fin 2)) s,
      ((singleEuclideanCLM 1).compLpL 2 (volume : Measure ℝ) g₂ :
      ℝ → EuclideanSpace ℂ (Fin 2)) s⟫_ℂ) =ᵐ[volume] 0 := by
    filter_upwards [(singleEuclideanCLM 0).coeFn_compLpL g₁,
      (singleEuclideanCLM 1).coeFn_compLpL g₂] with s hs1 hs2
    rw [Pi.zero_apply, hs1, hs2, inner_singleEuclideanCLM_zero_one]
  rw [integral_congr_ae h0]
  simp

/-- Unitary identification of `WithLp 2 (Lp ℂ 2 volume × Lp ℂ 2 volume)` with
`Lp (EuclideanSpace ℂ (Fin 2)) 2 volume`. -/
def pairToLpEuclideanEquiv :
    WithLp 2 (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ) where
  toFun p := (singleEuclideanCLM 0).compLpL 2 volume p.fst +
    (singleEuclideanCLM 1).compLpL 2 volume p.snd
  invFun F := WithLp.toLp 2
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).compLpL 2 volume F,
     (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).compLpL 2 volume F)
  left_inv p := by
    rw [WithLp.ext_iff, Prod.ext_iff]
    let F : Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ) :=
      (singleEuclideanCLM 0).compLpL 2 volume p.fst +
        (singleEuclideanCLM 1).compLpL 2 volume p.snd
    constructor
    · refine Lp.ext ?_
      filter_upwards [(EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).coeFn_compLpL F,
        Lp.coeFn_add ((singleEuclideanCLM 0).compLpL 2 volume p.fst)
          ((singleEuclideanCLM 1).compLpL 2 volume p.snd),
        (singleEuclideanCLM 0).coeFn_compLpL p.fst,
        (singleEuclideanCLM 1).coeFn_compLpL p.snd] with s hs hadd h1 h2
      change ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).compLpL 2 volume F : ℝ → ℂ) s = _
      rw [hs, hadd, Pi.add_apply, h1, h2, singleEuclideanCLM_add_eq]
      simp
    · refine Lp.ext ?_
      filter_upwards [(EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).coeFn_compLpL F,
        Lp.coeFn_add ((singleEuclideanCLM 0).compLpL 2 volume p.fst)
          ((singleEuclideanCLM 1).compLpL 2 volume p.snd),
        (singleEuclideanCLM 0).coeFn_compLpL p.fst,
        (singleEuclideanCLM 1).coeFn_compLpL p.snd] with s hs hadd h1 h2
      change ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).compLpL 2 volume F : ℝ → ℂ) s = _
      rw [hs, hadd, Pi.add_apply, h1, h2, singleEuclideanCLM_add_eq]
      simp
  right_inv F := by
    refine Lp.ext ?_
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    filter_upwards [Lp.coeFn_add
        ((singleEuclideanCLM 0).compLpL 2 volume
          ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).compLpL 2 volume F))
        ((singleEuclideanCLM 1).compLpL 2 volume
          ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).compLpL 2 volume F)),
      (singleEuclideanCLM 0).coeFn_compLpL
        ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).compLpL 2 volume F),
      (singleEuclideanCLM 1).coeFn_compLpL
        ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).compLpL 2 volume F),
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).coeFn_compLpL F,
      (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).coeFn_compLpL F] with s hadd h1 h2 hp0 hp1
    rw [hadd, Pi.add_apply, h1, h2, hp0, hp1, singleEuclideanCLM_add_eq]
    ext j
    fin_cases j <;> simp
  map_add' p q := by
    simp only [WithLp.add_fst, WithLp.add_snd, map_add]
    abel
  map_smul' c p := by
    simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, RingHom.id_apply, smul_add]
  norm_map' p := by
    have hsq : ‖(singleEuclideanCLM 0).compLpL 2 volume p.fst +
        (singleEuclideanCLM 1).compLpL 2 volume p.snd‖ ^ 2 = ‖p‖ ^ 2 := by
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
        (inner_compLpL_singleEuclidean p.fst p.snd)
      simp only [← sq] at hpyth
      rw [hpyth, norm_compLpL_singleEuclidean 0 p.fst, norm_compLpL_singleEuclidean 1 p.snd,
        WithLp.prod_norm_sq_eq_of_L2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Almost-everywhere evaluation of `pairToLpEuclideanEquiv`. -/
theorem coeFn_pairToLpEuclideanEquiv
    (p : WithLp 2 (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ))) :
    (pairToLpEuclideanEquiv p : ℝ → EuclideanSpace ℂ (Fin 2)) =ᵐ[volume]
      fun s : ℝ ↦ WithLp.toLp 2 ![p.fst s, p.snd s] := by
  have heq : pairToLpEuclideanEquiv p =
      (singleEuclideanCLM 0).compLpL 2 volume p.fst +
        (singleEuclideanCLM 1).compLpL 2 volume p.snd := rfl
  rw [heq]
  filter_upwards [Lp.coeFn_add ((singleEuclideanCLM 0).compLpL 2 volume p.fst)
      ((singleEuclideanCLM 1).compLpL 2 volume p.snd),
    (singleEuclideanCLM 0).coeFn_compLpL p.fst,
    (singleEuclideanCLM 1).coeFn_compLpL p.snd] with s hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2, singleEuclideanCLM_add_eq]

/-- Almost-everywhere evaluation of the first coordinate of `pairToLpEuclideanEquiv.symm`. -/
theorem coeFn_pairToLpEuclideanEquiv_symm_fst
    (F : Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ)) :
    ((pairToLpEuclideanEquiv.symm F).fst : ℝ → ℂ) =ᵐ[volume] fun s : ℝ ↦ F s 0 :=
  (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).coeFn_compLpL F

/-- Almost-everywhere evaluation of the second coordinate of `pairToLpEuclideanEquiv.symm`. -/
theorem coeFn_pairToLpEuclideanEquiv_symm_snd
    (F : Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ)) :
    ((pairToLpEuclideanEquiv.symm F).snd : ℝ → ℂ) =ᵐ[volume] fun s : ℝ ↦ F s 1 :=
  (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).coeFn_compLpL F

private def pairMellinHalfLineEquiv :
    WithLp 2 (Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))) ×
      Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) ≃ₗᵢ[ℂ]
    WithLp 2 (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ)) where
  toFun p := WithLp.toLp 2 (mellinHalfLineEquiv p.fst, mellinHalfLineEquiv p.snd)
  invFun q := WithLp.toLp 2 (mellinHalfLineEquiv.symm q.fst, mellinHalfLineEquiv.symm q.snd)
  left_inv p := by rw [WithLp.ext_iff]; ext1 <;> simp
  right_inv q := by rw [WithLp.ext_iff]; ext1 <;> simp
  map_add' p₁ p₂ := by rw [WithLp.ext_iff]; ext1 <;> simp [map_add]
  map_smul' c p := by rw [WithLp.ext_iff]; ext1 <;> simp [map_smul]
  norm_map' p := by
    have hsq : ‖WithLp.toLp 2 (mellinHalfLineEquiv p.fst, mellinHalfLineEquiv p.snd)‖ ^ 2 =
        ‖p‖ ^ 2 := by
      simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
        LinearIsometryEquiv.norm_map]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Unitary split Mellin transform
`Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ)`
sending `f` to the pair of half-line Mellin transforms of `f|_{x > 0}` and `x ↦ f (-x)|_{x > 0}`. -/
def mellinSplitEquiv :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ) :=
  splitHalfLineEquiv.trans (pairMellinHalfLineEquiv.trans pairToLpEuclideanEquiv)

/-- Almost-everywhere evaluation of `mellinSplitEquiv` on an arbitrary `L²(ℝ)`
class in terms of `mellinHalfLineEquiv`. -/
theorem coeFn_mellinSplitEquiv (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (mellinSplitEquiv f : ℝ → EuclideanSpace ℂ (Fin 2)) =ᵐ[volume]
      fun s : ℝ ↦ WithLp.toLp 2
        ![(mellinHalfLineEquiv (splitHalfLineEquiv f).fst : ℝ → ℂ) s,
          (mellinHalfLineEquiv (splitHalfLineEquiv f).snd : ℝ → ℂ) s] := by
  have heq : mellinSplitEquiv f =
      pairToLpEuclideanEquiv (pairMellinHalfLineEquiv (splitHalfLineEquiv f)) := rfl
  rw [heq]
  filter_upwards [coeFn_pairToLpEuclideanEquiv (pairMellinHalfLineEquiv (splitHalfLineEquiv f))]
    with s hs
  exact hs

/-- Almost-everywhere integral formula for `mellinSplitEquiv` when both
half-lines lie in $L^1((0, ∞), x^{-1/2}\,dx) \cap L^2((0, ∞))$. -/
theorem coeFn_mellinSplitEquiv_of_integrable {f : ℝ → ℂ}
    (hf₁ : MellinConvergent f (1 / 2))
    (hf₁' : MellinConvergent (fun x : ℝ ↦ f (-x)) (1 / 2))
    (hf₂ : MemLp f 2 (volume : Measure ℝ)) :
    (mellinSplitEquiv (hf₂.toLp f) : ℝ → EuclideanSpace ℂ (Fin 2)) =ᵐ[volume]
      fun s : ℝ ↦ WithLp.toLp 2
        ![(Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
            ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (-(1 / 2 : ℂ) + (s : ℂ) * Complex.I) * f x,
          (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
            ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (-(1 / 2 : ℂ) + (s : ℂ) * Complex.I) * f (-x)] := by
  have hf_pos : MemLp f 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hf₂.restrict (Set.Ioi (0 : ℝ))
  have hf_neg : MemLp (fun x : ℝ ↦ f (-x)) 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (hf₂.comp_measurePreserving (Measure.measurePreserving_neg volume)).restrict (Set.Ioi (0 : ℝ))
  have hfst : (splitHalfLineEquiv (hf₂.toLp f)).fst = hf_pos.toLp f := by
    refine Lp.ext ?_
    filter_upwards [coeFn_splitHalfLineEquiv_fst (hf₂.toLp f),
      ae_restrict_of_ae hf₂.coeFn_toLp, hf_pos.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]
  have hsnd : (splitHalfLineEquiv (hf₂.toLp f)).snd = hf_neg.toLp (fun x : ℝ ↦ f (-x)) := by
    refine Lp.ext ?_
    have hcomp := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
      hf₂.coeFn_toLp
    filter_upwards [coeFn_splitHalfLineEquiv_snd (hf₂.toLp f),
      ae_restrict_of_ae hcomp, hf_neg.coeFn_toLp] with x h1 h2 h3
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, h3]
  have hmp1 := coeFn_mellinHalfLineEquiv_of_integrable hf₁ hf_pos
  have hmp2 := coeFn_mellinHalfLineEquiv_of_integrable hf₁' hf_neg
  filter_upwards [coeFn_mellinSplitEquiv (hf₂.toLp f), hmp1, hmp2] with s hs hs1 hs2
  rw [hs, hfst, hsnd, hs1, hs2]

private theorem map_mul_left_Ioi {c : ℝ} (hc : 0 < c) :
    (volume.restrict (Set.Ioi (0 : ℝ))).map (fun x : ℝ ↦ c * x) =
      ENNReal.ofReal c⁻¹ • (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hpre : (fun x : ℝ ↦ c * x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext x
    simp [mul_pos_iff_of_pos_left hc]
  have hmap : Measure.map (fun x : ℝ ↦ c * x) (volume : Measure ℝ) =
      ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
    simpa only [smul_eq_mul, Module.finrank_self, pow_one, abs_of_pos (inv_pos.2 hc)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
  conv_lhs =>
    rw [← hpre, ← Measure.restrict_map (measurable_const_mul c) measurableSet_Ioi, hmap,
      Measure.restrict_smul]

/-- Half-line dilation operator `g ↦ (x ↦ g (c * x))` on `Lp ℂ 2 (volume.restrict (Set.Ioi 0))`
for `c > 0`, as a continuous complex-linear equivalence. -/
def dilateHalfLine (c : ℝ) (hc : 0 < c) :
    Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))) ≃L[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
  Lp.compEquivOfMapLeSmul ℂ (measurable_const_mul c) ENNReal.ofReal_ne_top
    (map_mul_left_Ioi hc).le (measurable_const_mul c⁻¹) ENNReal.ofReal_ne_top
    (map_mul_left_Ioi (inv_pos.2 hc)).le
    (fun x ↦ inv_mul_cancel_left₀ hc.ne' x) (fun x ↦ mul_inv_cancel_left₀ hc.ne' x)

/-- Almost-everywhere evaluation of `dilateHalfLine`. -/
theorem coeFn_dilateHalfLine {c : ℝ} (hc : 0 < c)
    (g : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    (dilateHalfLine c hc g : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun x : ℝ ↦ g (c * x) := by
  have h : (dilateHalfLine c hc g : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) =
      Lp.compOfMapLeSmul ℂ (measurable_const_mul c) ENNReal.ofReal_ne_top
        (map_mul_left_Ioi hc).le g := by
    rw [dilateHalfLine, Lp.compEquivOfMapLeSmul_apply]
  rw [h]
  exact Lp.coeFn_compOfMapLeSmul (measurable_const_mul c) ENNReal.ofReal_ne_top
    (map_mul_left_Ioi hc).le g

/-- Action of `dilateHalfLine` on `MemLp.toLp`. -/
theorem dilateHalfLine_toLp {c : ℝ} (hc : 0 < c) {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioi (0 : ℝ))))
    (hgc : MemLp (fun x : ℝ ↦ g (c * x)) 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    dilateHalfLine c hc (hg.toLp g) = hgc.toLp (fun x : ℝ ↦ g (c * x)) := by
  refine Lp.ext ?_
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ c * x)
      (volume.restrict (Set.Ioi (0 : ℝ))) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    QuasiMeasurePreserving.of_map_le_smul (measurable_const_mul c) (map_mul_left_Ioi hc).le
  filter_upwards [coeFn_dilateHalfLine hc (hg.toLp g),
    hqmp.ae_eq_comp hg.coeFn_toLp, hgc.coeFn_toLp] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, hx3]

private noncomputable def halfLinePullbackInv (φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ :=
  Set.indicator (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t ^ (-(1 / 2 : ℝ)) : ℝ) • φ (-Real.log t))

private lemma mellinLogPullback_halfLinePullbackInv (φ : 𝓢(ℝ, ℂ)) :
    mellinLogPullback (1 / 2 : ℝ) (halfLinePullbackInv φ) = (φ : ℝ → ℂ) := by
  ext u
  rw [mellinLogPullback_apply, halfLinePullbackInv, Set.indicator_of_mem (Real.exp_pos (-u)),
    Real.log_exp, neg_neg, smul_smul, Real.rpow_def_of_pos (Real.exp_pos (-u)), Real.log_exp,
    ← Real.exp_add, show -(1 / 2 : ℝ) * u + -u * -(1 / 2 : ℝ) = 0 by ring, Real.exp_zero, one_smul]

private lemma mellinLogPullback_dilate_halfLinePullbackInv {c : ℝ} (hc : 0 < c) (φ : 𝓢(ℝ, ℂ)) :
    mellinLogPullback (1 / 2 : ℝ) (fun x : ℝ ↦ halfLinePullbackInv φ (c * x)) =
      fun u : ℝ ↦ (c ^ (-(1 / 2 : ℝ)) : ℝ) • φ (u - Real.log c) := by
  ext u
  rw [mellinLogPullback_apply, halfLinePullbackInv,
    Set.indicator_of_mem (mul_pos hc (Real.exp_pos (-u)))]
  have hlog : -Real.log (c * Real.exp (-u)) = u - Real.log c := by
    rw [Real.log_mul hc.ne' (Real.exp_pos (-u)).ne', Real.log_exp]
    ring
  rw [hlog, smul_smul]
  congr 1
  rw [Real.mul_rpow hc.le (Real.exp_pos (-u)).le,
    Real.rpow_def_of_pos (Real.exp_pos (-u)), Real.log_exp, mul_comm (c ^ (-(1 / 2 : ℝ))),
    ← mul_assoc, ← Real.exp_add,
    show -(1 / 2 : ℝ) * u + -u * -(1 / 2 : ℝ) = 0 by ring, Real.exp_zero, one_mul]

private lemma integral_Ioi_cpow_mul_dilate {c : ℝ} (hc : 0 < c) (f : ℝ → ℂ) (s : ℝ) :
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (-(1 / 2 : ℂ) + (s : ℂ) * Complex.I) * f (c * x)) =
      (c : ℂ) ^ (-(1 / 2 : ℂ) - (s : ℂ) * Complex.I) *
        ∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (-(1 / 2 : ℂ) + (s : ℂ) * Complex.I) * f y := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  let z : ℂ := -(1 / 2 : ℂ) + (s : ℂ) * Complex.I
  have hfactor : (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ (t : ℂ) ^ z * f (c * t)) =
      fun x : ℝ ↦ (c : ℂ) ^ (-z) *
        (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ (y : ℂ) ^ z * f y) (c * x) := by
    ext x
    by_cases hx : 0 < x
    · have hcx : 0 < c * x := mul_pos hc hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hcx]
      have hcpow : ((c * x : ℝ) : ℂ) ^ z = (c : ℂ) ^ z * (x : ℂ) ^ z := by
        rw [Complex.ofReal_mul]
        exact Complex.mul_cpow_ofReal_nonneg hc.le hx.le z
      rw [hcpow, ← mul_assoc, ← mul_assoc, ← Complex.cpow_add _ _ hc_ne, neg_add_cancel,
        Complex.cpow_zero, one_mul]
    · have hcx : ¬ (0 < c * x) := fun h ↦ hx (pos_of_mul_pos_right h hc.le)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hcx, mul_zero]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  change ∫ x : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ (t : ℂ) ^ z * f (c * t)) x =
    (c : ℂ) ^ (-(1 / 2 : ℂ) - (s : ℂ) * Complex.I) *
      ∫ y : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ (y : ℂ) ^ z * f y) y
  rw [hfactor, integral_const_mul, Measure.integral_comp_mul_left
    (fun y : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ (y : ℂ) ^ z * f y) y) c,
    abs_of_pos (inv_pos.2 hc), Complex.real_smul, Complex.ofReal_inv]
  have hexp :
      (c : ℂ) ^ (-z) * (c : ℂ)⁻¹ = (c : ℂ) ^ (-(1 / 2 : ℂ) - (s : ℂ) * Complex.I) := by
    rw [← Complex.cpow_neg_one (c : ℂ), ← Complex.cpow_add _ _ hc_ne]
    congr 1
    dsimp only [z]
    ring
  rw [← mul_assoc, hexp]

private lemma mellinHalfLineEquiv_dilate_schwartz {c : ℝ} (hc : 0 < c)
    {mFun : ℝ → ℂ}
    (hmFun : mFun = fun s : ℝ ↦ (c : ℂ) ^ (-(1 / 2 : ℂ) - (s : ℂ) * Complex.I))
    (hm : MemLp mFun ∞ (volume : Measure ℝ))
    (φ : 𝓢(ℝ, ℂ)) :
    let P : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
      (TauCeti.castLpₗᵢ (𝕜 := ℂ) mellinMeasure_half.symm).trans
        (mellinLogPullbackL2ₗᵢ ℂ (1 / 2 : ℝ))
    mellinHalfLineEquiv
        (dilateHalfLine c hc (P.symm (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume φ))) =
      Lp.multiplicationOperator (E := ℂ) (hm.toLp mFun)
        (mellinHalfLineEquiv (P.symm (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume φ))) := by
  intro P
  let f : ℝ → ℂ := halfLinePullbackInv φ
  have hpull : mellinLogPullback (1 / 2 : ℝ) f = (φ : ℝ → ℂ) :=
    mellinLogPullback_halfLinePullbackInv φ
  have hf₁' : MellinConvergent f ((1 / 2 : ℝ) : ℂ) :=
    mellinConvergent_ofReal_iff_integrable_mellinLogPullback.2 (hpull ▸ φ.integrable)
  have hf₁ : MellinConvergent f (1 / 2) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hf₁'
  have hf₂m : MemLp f 2 (mellinMeasure (1 / 2 : ℝ)) :=
    memLp_two_mellinMeasure_iff_mellinLogPullback.2 (hpull ▸ φ.memLp 2)
  have hf₂ : MemLp f 2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rwa [← mellinMeasure_half]
  have hPsym : P.symm (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume φ) = hf₂.toLp f := by
    apply P.injective
    rw [LinearIsometryEquiv.apply_symm_apply, SchwartzMap.toLpCLM_apply]
    have hP_app : P (hf₂.toLp f) =
        (mellinLogPullbackL2ₗᵢ ℂ (1 / 2 : ℝ)) (hf₂m.toLp f) := by
      rw [← castLp_mellinMeasure_half f hf₂ hf₂m]
      rfl
    rw [hP_app, mellinLogPullbackL2ₗᵢ_toLp]
    exact Lp.ext ((MemLp.coeFn_toLp _).trans
      ((EventuallyEq.of_eq hpull).trans (MemLp.coeFn_toLp _).symm)).symm
  let fc : ℝ → ℂ := fun x ↦ f (c * x)
  have hpull_c : mellinLogPullback (1 / 2 : ℝ) fc =
      fun u : ℝ ↦ (c ^ (-(1 / 2 : ℝ)) : ℝ) • φ (u - Real.log c) :=
    mellinLogPullback_dilate_halfLinePullbackInv hc φ
  have hfc₁ : MellinConvergent fc (1 / 2) := by
    have hfc₁' : MellinConvergent fc ((1 / 2 : ℝ) : ℂ) := by
      rw [mellinConvergent_ofReal_iff_integrable_mellinLogPullback, hpull_c]
      exact Integrable.smul (c ^ (-(1 / 2 : ℝ))) ((φ.integrable).comp_sub_right (Real.log c))
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hfc₁'
  have hfc₂ : MemLp fc 2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [← mellinMeasure_half, memLp_two_mellinMeasure_iff_mellinLogPullback, hpull_c]
    exact ((φ.memLp 2).comp_measurePreserving
      (measurePreserving_sub_right volume (Real.log c))).const_smul (c ^ (-(1 / 2 : ℝ)))
  rw [hPsym, dilateHalfLine_toLp hc hf₂ hfc₂]
  refine Lp.ext ?_
  have hT2 : (Lp.multiplicationOperator (E := ℂ) (hm.toLp mFun)
      (mellinHalfLineEquiv (hf₂.toLp f)) : ℝ → ℂ) =ᵐ[volume]
      fun s : ℝ ↦ mFun s * ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        ∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (-(1 / 2 : ℂ) + (s : ℂ) * Complex.I) * f y) := by
    filter_upwards [Lp.multiplicationOperator_ae (hm.toLp mFun) (mellinHalfLineEquiv (hf₂.toLp f)),
      hm.coeFn_toLp, coeFn_mellinHalfLineEquiv_of_integrable hf₁ hf₂] with s hs1 hs2 hs3
    rw [hs1, smul_eq_mul, hs2, hs3]
  filter_upwards [coeFn_mellinHalfLineEquiv_of_integrable hfc₁ hfc₂, hT2] with s hs1 hs2
  rw [hs1, hs2, hmFun]
  dsimp only [fc]
  rw [integral_Ioi_cpow_mul_dilate hc f s]
  ring

/-- **Half-line dilation identity for `mellinHalfLineEquiv`**: for `c > 0`,
dilating `x ↦ g (c * x)` on `L²((0, ∞))` multiplies `mellinHalfLineEquiv g`
by `(c : ℂ) ^ (-(1 / 2 : ℂ) - (s : ℂ) * Complex.I)` almost everywhere on `ℝ`. -/
theorem mellinHalfLineEquiv_dilate {c : ℝ} (hc : 0 < c)
    (g : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    (mellinHalfLineEquiv (dilateHalfLine c hc g) : ℝ → ℂ) =ᵐ[volume]
      fun s : ℝ ↦ (c : ℂ) ^ (-(1 / 2 : ℂ) - (s : ℂ) * Complex.I) *
        (mellinHalfLineEquiv g : ℝ → ℂ) s := by
  let mFun : ℝ → ℂ := fun s ↦ (c : ℂ) ^ (-(1 / 2 : ℂ) - (s : ℂ) * Complex.I)
  have hm_norm : ∀ s : ℝ, ‖mFun s‖ = c ^ (-(1 / 2 : ℝ)) := fun s ↦ by
    dsimp only [mFun]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hc]
    congr 1
    simp only [Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      zero_mul, sub_self, sub_zero]
  have hm_cont : Continuous mFun := by
    refine Continuous.cpow continuous_const
      (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)) (fun _ ↦ ?_)
    exact Complex.mem_slitPlane_iff.2 (Or.inl (by exact_mod_cast hc))
  have hm : MemLp mFun ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound hm_cont.aestronglyMeasurable (c ^ (-(1 / 2 : ℝ)))
      (.of_forall fun s ↦ (hm_norm s).le)
  let M : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.multiplicationOperator (E := ℂ) (hm.toLp mFun)
  let T₁ : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    mellinHalfLineEquiv.toLinearIsometry.toContinuousLinearMap.comp
      (dilateHalfLine c hc : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))) →L[ℂ] _)
  let T₂ : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    M.comp mellinHalfLineEquiv.toLinearIsometry.toContinuousLinearMap
  have hT : T₁ = T₂ := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    let P : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
      (TauCeti.castLpₗᵢ (𝕜 := ℂ) mellinMeasure_half.symm).trans
        (mellinLogPullbackL2ₗᵢ ℂ (1 / 2 : ℝ))
    suffices hcomp : ∀ u : Lp ℂ 2 (volume : Measure ℝ), T₁ (P.symm u) = T₂ (P.symm u) by
      rw [← P.symm_apply_apply h, hcomp (P h)]
    have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume) :=
      SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
    refine congrFun (hdense.equalizer (T₁.continuous.comp P.symm.continuous)
      (T₂.continuous.comp P.symm.continuous) (funext fun φ : 𝓢(ℝ, ℂ) ↦ ?_))
    exact mellinHalfLineEquiv_dilate_schwartz hc rfl hm φ
  have heq : mellinHalfLineEquiv (dilateHalfLine c hc g) = M (mellinHalfLineEquiv g) :=
    congrArg (fun T : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))) →L[ℂ]
      Lp ℂ 2 (volume : Measure ℝ) ↦ T g) hT
  rw [heq]
  filter_upwards [Lp.multiplicationOperator_ae (hm.toLp mFun) (mellinHalfLineEquiv g),
    hm.coeFn_toLp] with s hs1 hs2
  rw [hs1, smul_eq_mul, hs2]

/-- Half-line dilation identity stated directly on `MemLp.toLp` representatives. -/
theorem mellinHalfLineEquiv_dilate_toLp {c : ℝ} (hc : 0 < c) {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioi (0 : ℝ))))
    (hgc : MemLp (fun x : ℝ ↦ g (c * x)) 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    (mellinHalfLineEquiv (hgc.toLp (fun x : ℝ ↦ g (c * x))) : ℝ → ℂ) =ᵐ[volume]
      fun s : ℝ ↦ (c : ℂ) ^ (-(1 / 2 : ℂ) - (s : ℂ) * Complex.I) *
        (mellinHalfLineEquiv (hg.toLp g) : ℝ → ℂ) s := by
  rw [← dilateHalfLine_toLp hc hg hgc]
  exact mellinHalfLineEquiv_dilate hc (hg.toLp g)

/-- Exact $L^2((0, ∞))$ norm scaling of `dilateHalfLine`:
`‖dilateHalfLine c hc g‖ = c ^ (-1 / 2 : ℝ) * ‖g‖`. -/
theorem norm_dilateHalfLine {c : ℝ} (hc : 0 < c)
    (g : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    ‖dilateHalfLine c hc g‖ = c ^ (-(1 / 2 : ℝ)) * ‖g‖ := by
  let x₁ : Lp ℂ 2 (volume : Measure ℝ) := mellinHalfLineEquiv (dilateHalfLine c hc g)
  let x₂ : Lp ℂ 2 (volume : Measure ℝ) := (c ^ (-(1 / 2 : ℝ)) : ℝ) • mellinHalfLineEquiv g
  have hx₁ : ‖x₁‖ = ‖dilateHalfLine c hc g‖ := mellinHalfLineEquiv.norm_map _
  have hx₂ : ‖x₂‖ = c ^ (-(1 / 2 : ℝ)) * ‖g‖ := by
    dsimp only [x₂]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _), mellinHalfLineEquiv.norm_map]
  have hinner : ⟪x₁, x₁⟫_ℂ = ⟪x₂, x₂⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mellinHalfLineEquiv_dilate hc g,
      Lp.coeFn_smul (c ^ (-(1 / 2 : ℝ)) : ℝ) (mellinHalfLineEquiv g)] with s hs1 hs2
    have hnorm_s : ‖(x₁ : ℝ → ℂ) s‖ = ‖(x₂ : ℝ → ℂ) s‖ := by
      dsimp only [x₁, x₂]
      rw [hs1, hs2, Pi.smul_apply, norm_mul, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]
      congr 1
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hc]
      congr 1
      simp only [Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, zero_mul, sub_self, sub_zero]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm_s]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  have hsq : ‖x₁‖ ^ 2 = ‖x₂‖ ^ 2 := by
    exact_mod_cast hinner
  rw [← hx₁, ← hx₂]
  exact (sq_eq_sq₀ (norm_nonneg x₁) (norm_nonneg x₂)).1 hsq

end SplitAndDilation

end Papers.arxiv_2306_14000
