module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Hamidine, Mahamane Saminou Ali,
   "Riemann-Poisson and K\"ahler-Poisson complex manifolds and structures", arXiv:2307.12739v1,
   https://arxiv.org/abs/2307.12739v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2307_12739.ComplexPoisson
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Complex Poisson Manifolds on Complex Manifolds (Section 3 of arXiv:2307.12739)

Manifold-level formalization of Section 3 of Hamidine and Ali, *Riemann-Poisson and Kähler-Poisson
complex manifolds and structures* (`arXiv:2307.12739`), using canonical `TauCeti` smooth forms,
almost complex structures, and Dolbeault operators on complex manifolds `M` modelled on `𝓘(ℂ, E)`.

Contents:
1. Definition 3.1: `(1,1)`-forms (`OneOneForm`), Dolbeault decomposition ($d = \partial +
   \bar\partial$, $\partial^2 = \bar\partial^2 = 0$, $\partial\bar\partial + \bar\partial\partial =
   0$), and `(1,1)`-bivector fields (`OneOneBivector`) on a complex manifold.
2. Theorem 3.1(1),(2): skew-symmetry and Leibniz rule for the manifold bracket `π.bracket`.
3. Proposition 3.2: $J$-invariance of every `(1,1)`-bivector on a complex manifold and its converse
   characterization among $\mathbb{C}$-bilinear cotangent pairings.
4. Remark 3.2: vanishing on holomorphic/antiholomorphic pairs, `(1,0)/(0,1)` bracket decomposition,
   and the Hamiltonian derivation $X_f(g) = \{f, g\}$.
5. Coordinate bridge from `OneOneBivector` on `Fin n → ℂ` to `bivectorBracket` in
   `ComplexPoisson.lean`, with concrete instantiations from Section 3.
6. Remark 3.1: disproof of the printed formula $(2i\pi)^{-2} dz \wedge dz = dx \wedge dy$, disproof
   of the prefactor $(2i\pi)^{-2}$ even for $dz \wedge d\bar{z}$, sharp repair in complex
   dimension $1$, bidegree $(1,1)$ verification, and degree mismatch in complex dimension $n \ge 2$.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2307_12739

open scoped Manifold ContDiff TauCeti.ComplexManifold
open Complex ContinuousLinearMap TauCeti

public section

/-! ### 1. Definition 3.1: `(1,1)`-Forms, Dolbeault Decomposition, and `(1,1)`-Bivectors -/

/-- **Definition 3.1**: The complex vector space $\Omega^{1,1}(M)$ of smooth $(1,1)$-forms on a
complex manifold $M$. -/
noncomputable abbrev OneOneForm (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    Submodule ℂ (SmoothForm 𝓘(ℝ, E) M ℂ 2) :=
  (SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) 1 1

/-- **Definition 3.1**: A $(1,1)$-bivector field on a complex manifold $M$ (a section of
$T^{1,1}M = T^{1,0}M \wedge T^{0,1}M$), encoded by its alternating $\mathbb{C}$-bilinear pairing
on complexified cotangent vectors that vanishes on pure $(1,0)$ and pure $(0,1)$ pairs. -/
structure OneOneBivector (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] where
  /-- Pointwise $\mathbb{C}$-bilinear pairing on complexified cotangent vectors at `x`. -/
  eval (x : M) :
    (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) →ₗ[ℂ] (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) →ₗ[ℂ] ℂ
  /-- Alternating property $\pi_x(\alpha, \alpha) = 0$. -/
  alt (x : M) (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) : eval x α α = 0
  /-- Vanishing on pairs of $(1,0)$-covectors. -/
  vanish_oneZero (x : M) {α β : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ}
    (hα : ∀ v, α (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = Complex.I * α v)
    (hβ : ∀ v, β (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = Complex.I * β v) :
    eval x α β = 0
  /-- Vanishing on pairs of $(0,1)$-covectors. -/
  vanish_zeroOne (x : M) {α β : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ}
    (hα : ∀ v, α (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = -Complex.I * α v)
    (hβ : ∀ v, β (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = -Complex.I * β v) :
    eval x α β = 0

section ManifoldSetup

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Membership characterization for `OneOneForm`. -/
theorem mem_oneOneForm_iff (φ : SmoothForm 𝓘(ℝ, E) M ℂ 2) :
    φ ∈ OneOneForm E M ↔ φ.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 1 1 :=
  (SmoothAlmostComplexStructure.ofComplexManifold E M).mem_typeForms 1 1 φ

/-- Dolbeault decomposition $d = \partial + \bar\partial$ on any finite-dimensional complex
manifold. -/
theorem complexManifold_mextDerivₗ_eq_del_add_delBar [FiniteDimensional ℂ E] {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    mextDerivₗ 𝓘(ℝ, E) k φ =
      (SmoothAlmostComplexStructure.ofComplexManifold E M).del φ +
        (SmoothAlmostComplexStructure.ofComplexManifold E M).delBar φ :=
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  J.mextDerivₗ_eq_del_add_delBar_of_nijenhuis_eq_zero
    (SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold (E := E) (M := M)) φ

/-- Nilpotency $\partial^2 = 0$ on any finite-dimensional complex manifold. -/
theorem complexManifold_del_del_eq_zero [FiniteDimensional ℂ E] {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (SmoothAlmostComplexStructure.ofComplexManifold E M).del
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).del φ) = 0 :=
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  J.del_del_eq_zero_of_nijenhuis_eq_zero
    (SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold (E := E) (M := M)) φ

/-- Nilpotency $\bar\partial^2 = 0$ on any finite-dimensional complex manifold. -/
theorem complexManifold_delBar_delBar_eq_zero [FiniteDimensional ℂ E] {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar φ) = 0 :=
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  J.delBar_delBar_eq_zero_of_nijenhuis_eq_zero
    (SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold (E := E) (M := M)) φ

/-- Anticommutation $\partial\bar\partial + \bar\partial\partial = 0$ on any finite-dimensional
complex manifold. -/
theorem complexManifold_del_delBar_add_delBar_del [FiniteDimensional ℂ E] {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (SmoothAlmostComplexStructure.ofComplexManifold E M).del
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar φ) +
      (SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).del φ) = 0 :=
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  J.del_delBar_add_delBar_del_of_nijenhuis_eq_zero
    (SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold (E := E) (M := M)) φ

/-- Skew-symmetry of `OneOneBivector.eval`. -/
theorem OneOneBivector.eval_skew (π : OneOneBivector E M) (x : M)
    (α β : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) :
    π.eval x α β = -π.eval x β α := by
  have h := π.alt x (α + β)
  simp only [map_add, LinearMap.add_apply, π.alt x α, π.alt x β, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The bracket $\{f, g\}(x) = \pi_x(df_x, dg_x)$ associated to a $(1,1)$-bivector field `π`. -/
noncomputable def OneOneBivector.bracket (π : OneOneBivector E M) (f g : M → ℂ) (x : M) : ℂ :=
  π.eval x (mvfderiv 𝓘(ℝ, E) f x) (mvfderiv 𝓘(ℝ, E) g x)

/-- Unfolding formula for `OneOneBivector.bracket`. -/
theorem OneOneBivector.bracket_def (π : OneOneBivector E M) (f g : M → ℂ) (x : M) :
    π.bracket f g x = π.eval x (mvfderiv 𝓘(ℝ, E) f x) (mvfderiv 𝓘(ℝ, E) g x) := by
  rw [OneOneBivector.bracket]

/-! ### 2. Theorem 3.1(1),(2) on a Complex Manifold -/

/-- **Theorem 3.1(1)**: Skew-symmetry $\{f, g\} = -\{g, f\}$ on a complex manifold. -/
theorem OneOneBivector.bracket_skew (π : OneOneBivector E M) (f g : M → ℂ) (x : M) :
    π.bracket f g x = -π.bracket g f x :=
  π.eval_skew x _ _

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma mvfderiv_mul_complex {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) g x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ f y * g y) x =
      f x • mvfderiv 𝓘(ℝ, E) g x + g x • mvfderiv 𝓘(ℝ, E) f x := by
  have hfg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦ f y * g y) x := hf.mul hg
  rw [hfg.mvfderiv, hf.mvfderiv, hg.mvfderiv]
  have hdf := hf.differentiableWithinAt_writtenInExtChartAt
  have hdg := hg.differentiableWithinAt_writtenInExtChartAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_def, id] at hdf hdg ⊢
  have hu : UniqueDiffWithinAt ℝ (Set.range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) :=
    𝓘(ℝ, E).uniqueDiffOn _ (Set.mem_range_self _)
  have h1 := fderivWithin_fun_mul hu hdf hdg
  rwa [(extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)] at h1

/-- **Theorem 3.1(2)**: Leibniz product rule $\{f g, h\} = f \{g, h\} + g \{f, h\}$ on a complex
manifold. -/
theorem OneOneBivector.bracket_leibniz (π : OneOneBivector E M) {f g : M → ℂ} (h : M → ℂ) {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) g x) :
    π.bracket (fun y ↦ f y * g y) h x = f x * π.bracket g h x + g x * π.bracket f h x := by
  rw [OneOneBivector.bracket_def, mvfderiv_mul_complex hf hg, map_add, map_smul, map_smul]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, OneOneBivector.bracket_def]

/-! ### 3. Proposition 3.2: $J$-Invariance on a Complex Manifold -/

/-- The $(1,0)$-component $\alpha^{1,0} = \frac{1}{2}(\alpha - i\, \alpha \circ J)$ of a
complexified cotangent vector $\alpha : T_x M \to_{\mathbb{R}} \mathbb{C}$. -/
noncomputable def cotangentDel (x : M) (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ :=
  (2 : ℂ)⁻¹ •
    (α - Complex.I • α.comp ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x))

/-- The $(0,1)$-component $\alpha^{0,1} = \frac{1}{2}(\alpha + i\, \alpha \circ J)$ of a
complexified cotangent vector $\alpha : T_x M \to_{\mathbb{R}} \mathbb{C}$. -/
noncomputable def cotangentDelBar (x : M) (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ :=
  (2 : ℂ)⁻¹ •
    (α + Complex.I • α.comp ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x))

/-- Explicit formula for `cotangentDel`. -/
theorem cotangentDel_def (x : M) (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) :
    cotangentDel x α =
      (2 : ℂ)⁻¹ • (α - Complex.I •
        α.comp ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x)) := by
  rw [cotangentDel]

/-- Explicit formula for `cotangentDelBar`. -/
theorem cotangentDelBar_def (x : M) (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) :
    cotangentDelBar x α =
      (2 : ℂ)⁻¹ • (α + Complex.I •
        α.comp ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x)) := by
  rw [cotangentDelBar]

/-- Splitting $\alpha = \alpha^{1,0} + \alpha^{0,1}$ of any complexified cotangent vector. -/
theorem cotangentDel_add_cotangentDelBar (x : M) (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) :
    cotangentDel x α + cotangentDelBar x α = α := by
  ext v
  simp only [cotangentDel_def, cotangentDelBar_def, add_apply, smul_apply, sub_apply, comp_apply,
    smul_eq_mul]
  ring

/-- Eigenvalue property $\alpha^{1,0} \circ J = i \alpha^{1,0}$. -/
theorem cotangentDel_comp_J (x : M) (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    cotangentDel x α (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      Complex.I * cotangentDel x α v := by
  have hsq :
      (SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x
        (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = -v :=
    (SmoothAlmostComplexStructure.ofComplexManifold E M).apply_apply x v
  simp only [cotangentDel_def, smul_apply, sub_apply, comp_apply, smul_eq_mul, hsq, map_neg]
  change (2 : ℂ)⁻¹ * (α (SmoothAlmostComplexStructure.ofComplexManifold E M x v) -
      Complex.I * -α v) =
    Complex.I * ((2 : ℂ)⁻¹ * (α v -
      Complex.I * α (SmoothAlmostComplexStructure.ofComplexManifold E M x v)))
  linear_combination (2 : ℂ)⁻¹ * α (SmoothAlmostComplexStructure.ofComplexManifold E M x v) *
    Complex.I_sq

/-- Eigenvalue property $\alpha^{0,1} \circ J = -i \alpha^{0,1}$. -/
theorem cotangentDelBar_comp_J (x : M) (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    cotangentDelBar x α (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      -Complex.I * cotangentDelBar x α v := by
  have hsq :
      (SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x
        (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = -v :=
    (SmoothAlmostComplexStructure.ofComplexManifold E M).apply_apply x v
  simp only [cotangentDelBar_def, smul_apply, add_apply, comp_apply, smul_eq_mul, hsq, map_neg]
  change (2 : ℂ)⁻¹ * (α (SmoothAlmostComplexStructure.ofComplexManifold E M x v) +
      Complex.I * -α v) =
    -Complex.I * ((2 : ℂ)⁻¹ * (α v +
      Complex.I * α (SmoothAlmostComplexStructure.ofComplexManifold E M x v)))
  linear_combination (2 : ℂ)⁻¹ * α (SmoothAlmostComplexStructure.ofComplexManifold E M x v) *
    Complex.I_sq

private lemma comp_J_eq_split (x : M) (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) :
    α.comp ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) =
      Complex.I • cotangentDel x α + (-Complex.I) • cotangentDelBar x α := by
  ext v
  simp only [comp_apply, add_apply, smul_apply, smul_eq_mul, cotangentDel_def, cotangentDelBar_def,
    sub_apply]
  linear_combination
    α ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x v) * Complex.I_sq

/-- Converse characterization of $J$-invariance: a $\mathbb{C}$-bilinear pairing on complexified
cotangent vectors is $J$-invariant if and only if it vanishes on all pure $(1,0)$ pairs and all
pure $(0,1)$ pairs. -/
theorem jInvariant_iff_vanish_oneZero_zeroOne (x : M)
    (B : (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) →ₗ[ℂ] (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) →ₗ[ℂ] ℂ) :
    (∀ α β,
      B (α.comp ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x))
        (β.comp ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x)) =
        B α β) ↔
      (∀ α β,
        (∀ v, α (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = Complex.I * α v) →
        (∀ v, β (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = Complex.I * β v) →
        B α β = 0) ∧
      (∀ α β,
        (∀ v, α (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = -Complex.I * α v) →
        (∀ v, β (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = -Complex.I * β v) →
        B α β = 0) := by
  constructor
  · intro hJ
    refine ⟨fun α β hα hβ ↦ ?_, fun α β hα hβ ↦ ?_⟩
    · have hα' :
          α.comp ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) =
            Complex.I • α := by
        ext v; exact hα v
      have hβ' :
          β.comp ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) =
            Complex.I • β := by
        ext v; exact hβ v
      have h := hJ α β
      rw [hα', hβ', map_smul, map_smul, LinearMap.smul_apply] at h
      simp only [smul_eq_mul, ← mul_assoc, Complex.I_mul_I, neg_one_mul] at h
      have h2 : (2 : ℂ) * B α β = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    · have hα' :
          α.comp ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) =
            (-Complex.I) • α := by
        ext v; exact hα v
      have hβ' :
          β.comp ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) =
            (-Complex.I) • β := by
        ext v; exact hβ v
      have h := hJ α β
      rw [hα', hβ', map_smul, map_smul, LinearMap.smul_apply] at h
      simp only [smul_eq_mul, ← mul_assoc, neg_mul, mul_neg, neg_neg, Complex.I_mul_I] at h
      have h2 : (2 : ℂ) * B α β = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · rintro ⟨h10, h01⟩ α β
    have hα0 := cotangentDel_add_cotangentDelBar x α
    have hβ0 := cotangentDel_add_cotangentDelBar x β
    have h1 : B (cotangentDel x α) (cotangentDel x β) = 0 :=
      h10 _ _ (cotangentDel_comp_J x α) (cotangentDel_comp_J x β)
    have h2 : B (cotangentDelBar x α) (cotangentDelBar x β) = 0 :=
      h01 _ _ (cotangentDelBar_comp_J x α) (cotangentDelBar_comp_J x β)
    conv_rhs => rw [← hα0, ← hβ0]
    rw [comp_J_eq_split x α, comp_J_eq_split x β]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1, h2,
      mul_zero, zero_add, add_zero]
    linear_combination
      (B (cotangentDel x α) (cotangentDelBar x β) +
        B (cotangentDelBar x α) (cotangentDel x β)) * (-Complex.I_sq)

/-- **Proposition 3.2**: Every $(1,1)$-bivector field on a complex manifold $M$ is $J$-invariant:
$\pi_x(\alpha \circ J, \beta \circ J) = \pi_x(\alpha, \beta)$. -/
theorem OneOneBivector.J_invariant (π : OneOneBivector E M) (x : M)
    (α β : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) :
    π.eval x (α.comp ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x))
      (β.comp ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x)) =
      π.eval x α β :=
  ((jInvariant_iff_vanish_oneZero_zeroOne x (π.eval x)).mpr
    ⟨fun _ _ hα hβ ↦ π.vanish_oneZero x hα hβ,
      fun _ _ hα hβ ↦ π.vanish_zeroOne x hα hβ⟩) α β

/-! ### 4. Remark 3.2 on a Complex Manifold -/

private lemma fromTangentSpace_ofComplexManifold {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (z : V) (v : TangentSpace 𝓘(ℝ, V) z) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) z
        (SmoothAlmostComplexStructure.ofComplexManifold V V z v) =
      Complex.I • NormedSpace.fromTangentSpace (𝕜 := ℝ) z v := by
  rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]
  exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := V) (M := V) z v

private lemma mvfderiv_comp_ofComplexManifold_of_holomorphic {f : M → ℂ} {x : M}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) f x (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      Complex.I * mvfderiv 𝓘(ℝ, E) f x v := by
  have hps : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold E M)
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) f x :=
    isPseudoholomorphicAt_ofComplexManifold_iff.mpr hf
  have hmf := (isPseudoholomorphicAt_iff_mfderiv.mp hps).2 v
  simp only [mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hmf, fromTangentSpace_ofComplexManifold, smul_eq_mul]

/-- **Remark 3.2 (holomorphic pair)**: On any complex manifold, the bracket of two holomorphic
functions vanishes identically. -/
theorem OneOneBivector.bracket_eq_zero_of_holomorphic (π : OneOneBivector E M) {f g : M → ℂ}
    {x : M} (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x)
    (hg : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) g x) :
    π.bracket f g x = 0 :=
  π.vanish_oneZero x (mvfderiv_comp_ofComplexManifold_of_holomorphic hf)
    (mvfderiv_comp_ofComplexManifold_of_holomorphic hg)

/-- **Remark 3.2 (antiholomorphic pair)**: On any complex manifold, the bracket of two
antiholomorphic functions vanishes identically. -/
theorem OneOneBivector.bracket_eq_zero_of_antiholomorphic (π : OneOneBivector E M) {f g : M → ℂ}
    {x : M}
    (hf : ∀ v, mvfderiv 𝓘(ℝ, E) f x (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      -Complex.I * mvfderiv 𝓘(ℝ, E) f x v)
    (hg : ∀ v, mvfderiv 𝓘(ℝ, E) g x (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      -Complex.I * mvfderiv 𝓘(ℝ, E) g x v) :
    π.bracket f g x = 0 :=
  π.vanish_zeroOne x hf hg

/-- **Remark 3.2 (type decomposition of the bracket)**: splitting $df = \partial f + \bar\partial f$
and $dg = \partial g + \bar\partial g$ gives
$\{f, g\}(x) = \pi_x(\partial f_x, \bar\partial g_x) + \pi_x(\bar\partial f_x, \partial g_x)$. -/
theorem OneOneBivector.bracket_eq_del_delBar (π : OneOneBivector E M) (f g : M → ℂ) (x : M) :
    π.bracket f g x =
      π.eval x (cotangentDel x (mvfderiv 𝓘(ℝ, E) f x))
          (cotangentDelBar x (mvfderiv 𝓘(ℝ, E) g x)) +
        π.eval x (cotangentDelBar x (mvfderiv 𝓘(ℝ, E) f x))
          (cotangentDel x (mvfderiv 𝓘(ℝ, E) g x)) := by
  rw [OneOneBivector.bracket_def]
  conv_lhs =>
    rw [← cotangentDel_add_cotangentDelBar x (mvfderiv 𝓘(ℝ, E) f x),
      ← cotangentDel_add_cotangentDelBar x (mvfderiv 𝓘(ℝ, E) g x)]
  simp only [map_add, LinearMap.add_apply]
  rw [π.vanish_oneZero x (cotangentDel_comp_J x _) (cotangentDel_comp_J x _),
    π.vanish_zeroOne x (cotangentDelBar_comp_J x _) (cotangentDelBar_comp_J x _),
    zero_add, add_zero, add_comm]

/-- **Remark 3.2**: The Hamiltonian derivation $X_f(g) := \{f, g\}$ on a complex manifold $M$. -/
noncomputable def OneOneBivector.hamiltonianDeriv (π : OneOneBivector E M) (f g : M → ℂ) (x : M) :
    ℂ :=
  π.bracket f g x

/-- Unfolding formula for `OneOneBivector.hamiltonianDeriv`. -/
theorem OneOneBivector.hamiltonianDeriv_def (π : OneOneBivector E M) (f g : M → ℂ) (x : M) :
    π.hamiltonianDeriv f g x = π.bracket f g x := by
  rw [OneOneBivector.hamiltonianDeriv]

/-- Additivity of the Hamiltonian derivation $X_f$ in its argument $g$. -/
theorem OneOneBivector.hamiltonianDeriv_add (π : OneOneBivector E M) (f : M → ℂ)
    {g₁ g₂ : M → ℂ} {x : M} (hg₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) g₁ x)
    (hg₂ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) g₂ x) :
    π.hamiltonianDeriv f (fun y ↦ g₁ y + g₂ y) x =
      π.hamiltonianDeriv f g₁ x + π.hamiltonianDeriv f g₂ x := by
  rw [OneOneBivector.hamiltonianDeriv_def, OneOneBivector.bracket_def,
    mvfderiv_fun_add hg₁ hg₂, map_add]
  rfl

/-- Complex scalar homogeneity of the Hamiltonian derivation $X_f$ in its argument $g$. -/
theorem OneOneBivector.hamiltonianDeriv_smul (π : OneOneBivector E M) (f : M → ℂ) (c : ℂ)
    {g : M → ℂ} {x : M} (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) g x) :
    π.hamiltonianDeriv f (fun y ↦ c * g y) x = c * π.hamiltonianDeriv f g x := by
  have hsmul : mvfderiv 𝓘(ℝ, E) (fun y ↦ c * g y) x = c • mvfderiv 𝓘(ℝ, E) g x := by
    simpa only [smul_eq_mul] using TauCeti.mvfderiv_const_smul hg c
  rw [OneOneBivector.hamiltonianDeriv_def, OneOneBivector.bracket_def, hsmul, map_smul, smul_eq_mul]
  rfl

/-- **Remark 3.2**: Leibniz derivation law $X_f(g_1 g_2) = g_1 X_f(g_2) + g_2 X_f(g_1)$. -/
theorem OneOneBivector.hamiltonianDeriv_mul (π : OneOneBivector E M) (f : M → ℂ)
    {g₁ g₂ : M → ℂ} {x : M} (hg₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) g₁ x)
    (hg₂ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) g₂ x) :
    π.hamiltonianDeriv f (fun y ↦ g₁ y * g₂ y) x =
      g₁ x * π.hamiltonianDeriv f g₂ x + g₂ x * π.hamiltonianDeriv f g₁ x := by
  rw [OneOneBivector.hamiltonianDeriv_def, π.bracket_skew, π.bracket_leibniz f hg₁ hg₂]
  rw [π.bracket_skew g₂ f, π.bracket_skew g₁ f]
  simp only [OneOneBivector.hamiltonianDeriv_def]
  ring

end ManifoldSetup

/-! ### 5. Bridge to Local Coordinates `Fin n → ℂ` -/

section CoordinateBridge

private lemma delEval_add {n : ℕ} (α β : (Fin n → ℂ) →L[ℝ] ℂ) (j : Fin n) :
    delEval (α + β) j = delEval α j + delEval β j := by
  simp only [delEval_def, add_apply]; ring

private lemma delEval_smul {n : ℕ} (c : ℂ) (α : (Fin n → ℂ) →L[ℝ] ℂ) (j : Fin n) :
    delEval (c • α) j = c * delEval α j := by
  simp only [delEval_def, smul_apply, smul_eq_mul]; ring

private lemma delBarEval_add {n : ℕ} (α β : (Fin n → ℂ) →L[ℝ] ℂ) (k : Fin n) :
    delBarEval (α + β) k = delBarEval α k + delBarEval β k := by
  simp only [delBarEval_def, add_apply]; ring

private lemma delBarEval_smul {n : ℕ} (c : ℂ) (α : (Fin n → ℂ) →L[ℝ] ℂ) (k : Fin n) :
    delBarEval (c • α) k = c * delBarEval α k := by
  simp only [delBarEval_def, smul_apply, smul_eq_mul]; ring

private lemma delBarEval_eq_zero_of_oneZero {n : ℕ} {α : (Fin n → ℂ) →L[ℝ] ℂ}
    (hα : ∀ v : Fin n → ℂ, α (Complex.I • v) = Complex.I * α v) (k : Fin n) :
    delBarEval α k = 0 := by
  have hsingle : (Complex.I : ℂ) • Pi.single k (1 : ℂ) = Pi.single k Complex.I := by
    ext j; by_cases hj : j = k
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  rw [delBarEval_def, ← hsingle, hα (Pi.single k (1 : ℂ))]
  linear_combination (2 : ℂ)⁻¹ * α (Pi.single k (1 : ℂ)) * Complex.I_sq

private lemma delEval_eq_zero_of_zeroOne {n : ℕ} {α : (Fin n → ℂ) →L[ℝ] ℂ}
    (hα : ∀ v : Fin n → ℂ, α (Complex.I • v) = -Complex.I * α v) (j : Fin n) :
    delEval α j = 0 := by
  have hsingle : (Complex.I : ℂ) • Pi.single j (1 : ℂ) = Pi.single j Complex.I := by
    ext k; by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  rw [delEval_def, ← hsingle, hα (Pi.single j (1 : ℂ))]
  linear_combination (2 : ℂ)⁻¹ * α (Pi.single j (1 : ℂ)) * Complex.I_sq

private noncomputable def toModelCovector {n : ℕ} (z : Fin n → ℂ)
    (α : TangentSpace 𝓘(ℝ, Fin n → ℂ) z →L[ℝ] ℂ) : (Fin n → ℂ) →L[ℝ] ℂ :=
  α.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap

private lemma toModelCovector_add {n : ℕ} (z : Fin n → ℂ)
    (α β : TangentSpace 𝓘(ℝ, Fin n → ℂ) z →L[ℝ] ℂ) :
    toModelCovector z (α + β) = toModelCovector z α + toModelCovector z β := by
  ext v; simp [toModelCovector]

private lemma toModelCovector_smul {n : ℕ} (z : Fin n → ℂ) (c : ℂ)
    (α : TangentSpace 𝓘(ℝ, Fin n → ℂ) z →L[ℝ] ℂ) :
    toModelCovector z (c • α) = c • toModelCovector z α := by
  ext v; simp [toModelCovector]

private lemma toModelCovector_comp_I {n : ℕ} (z : Fin n → ℂ)
    (α : TangentSpace 𝓘(ℝ, Fin n → ℂ) z →L[ℝ] ℂ) (v : Fin n → ℂ) :
    toModelCovector z α (Complex.I • v) =
      α (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ) z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) := by
  have hJ :
      SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ) z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (Complex.I • v) := by
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).injective
    rw [fromTangentSpace_ofComplexManifold, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [hJ]; rfl

/-- Construct a manifold-level `OneOneBivector` on $\mathbb{C}^n = \mathrm{Fin}\, n \to \mathbb{C}$
from a matrix-valued coordinate bivector $\pi_{jk}(z)$. -/
noncomputable def OneOneBivector.ofMatrix {n : ℕ}
    (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) :
    OneOneBivector (Fin n → ℂ) (Fin n → ℂ) where
  eval z :=
    { toFun := fun α ↦
        { toFun := fun β ↦ bivectorForm π z (toModelCovector z α) (toModelCovector z β)
          map_add' := fun β₁ β₂ ↦ by
            rw [toModelCovector_add]
            simp only [bivectorForm_def, delEval_add, delBarEval_add, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          map_smul' := fun c β ↦ by
            rw [toModelCovector_smul]
            simp only [bivectorForm_def, delEval_smul, delBarEval_smul, RingHom.id_apply,
              smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun α₁ α₂ ↦ by
        ext β
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, toModelCovector_add,
          bivectorForm_def, delEval_add, delBarEval_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      map_smul' := fun c α ↦ by
        ext β
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, toModelCovector_smul, bivectorForm_def, delEval_smul, delBarEval_smul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
  alt z α := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, bivectorForm_def]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    ring
  vanish_oneZero z {α β} hα hβ := by
    have hα' : ∀ v : Fin n → ℂ, toModelCovector z α (Complex.I • v) =
        Complex.I * toModelCovector z α v := fun v ↦ by
      rw [toModelCovector_comp_I, hα]; rfl
    have hβ' : ∀ v : Fin n → ℂ, toModelCovector z β (Complex.I • v) =
        Complex.I * toModelCovector z β v := fun v ↦ by
      rw [toModelCovector_comp_I, hβ]; rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, bivectorForm_def,
      delBarEval_eq_zero_of_oneZero hα', delBarEval_eq_zero_of_oneZero hβ',
      mul_zero, zero_mul, sub_self, Finset.sum_const_zero]
  vanish_zeroOne z {α β} hα hβ := by
    have hα' : ∀ v : Fin n → ℂ, toModelCovector z α (Complex.I • v) =
        -Complex.I * toModelCovector z α v := fun v ↦ by
      rw [toModelCovector_comp_I, hα]; rfl
    have hβ' : ∀ v : Fin n → ℂ, toModelCovector z β (Complex.I • v) =
        -Complex.I * toModelCovector z β v := fun v ↦ by
      rw [toModelCovector_comp_I, hβ]; rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, bivectorForm_def,
      delEval_eq_zero_of_zeroOne hα', delEval_eq_zero_of_zeroOne hβ',
      mul_zero, zero_mul, sub_self, Finset.sum_const_zero]

/-- Pointwise evaluation of `OneOneBivector.ofMatrix`. -/
theorem OneOneBivector.ofMatrix_eval {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) (α β : TangentSpace 𝓘(ℝ, Fin n → ℂ) z →L[ℝ] ℂ) :
    (OneOneBivector.ofMatrix π).eval z α β =
      bivectorForm π z
        (α.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
        (β.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap) := by
  rw [OneOneBivector.ofMatrix]; rfl

/-- Bridge theorem: on $\mathbb{C}^n$, the manifold bracket of `OneOneBivector.ofMatrix π` agrees
identically with the coordinate bracket `bivectorBracket π`. -/
theorem OneOneBivector.ofMatrix_bracket {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (f g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    (OneOneBivector.ofMatrix π).bracket f g z = bivectorBracket π f g z := by
  have hcomp : ∀ u : (Fin n → ℂ) → ℂ,
      (mvfderiv 𝓘(ℝ, Fin n → ℂ) u z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap = fderiv ℝ u z := by
    intro u; ext v
    rw [comp_apply, ContinuousLinearEquiv.coe_coe, mvfderiv_eq_fderiv, comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  rw [OneOneBivector.bracket_def, OneOneBivector.ofMatrix_eval, hcomp f, hcomp g,
    bivectorForm_fderiv]

/-- Non-Poisson real $(1,1)$-bivector on $\mathbb{C}^2$ as a manifold `OneOneBivector`. -/
noncomputable def nonPoissonOneOneBivector : OneOneBivector (Fin 2 → ℂ) (Fin 2 → ℂ) :=
  OneOneBivector.ofMatrix nonPoissonBivector

/-- Example 3.1 real $(1,1)$-Poisson bivector on $\mathbb{C}^n$ as a manifold `OneOneBivector`. -/
noncomputable def example31OneOneBivector (n : ℕ) : OneOneBivector (Fin n → ℂ) (Fin n → ℂ) :=
  OneOneBivector.ofMatrix (example31Bivector n)

/-- Theorem 3.2 counterexample bivector on $\mathbb{C}^2$ as a manifold `OneOneBivector`. -/
noncomputable def thm32CounterexampleOneOneBivector : OneOneBivector (Fin 2 → ℂ) (Fin 2 → ℂ) :=
  OneOneBivector.ofMatrix (fun _ ↦ thm32CounterexampleBivector)

/-- Manifold-level witness that `nonPoissonOneOneBivector` violates the Jacobi identity on
$\mathbb{C}^2$ (bridging `theorem_3_1_jacobi_false` to `OneOneBivector`). -/
theorem nonPoissonOneOneBivector_jacobi_ne_zero :
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦ z 0
    let g : (Fin 2 → ℂ) → ℂ := fun z ↦ star (z 0)
    let h : (Fin 2 → ℂ) → ℂ := fun z ↦ z 1
    let z₀ : Fin 2 → ℂ := ![0, 1]
    nonPoissonOneOneBivector.bracket f (nonPoissonOneOneBivector.bracket g h) z₀ +
      nonPoissonOneOneBivector.bracket g (nonPoissonOneOneBivector.bracket h f) z₀ +
      nonPoissonOneOneBivector.bracket h (nonPoissonOneOneBivector.bracket f g) z₀ ≠ 0 := by
  intro f g h z₀
  have hbr : ∀ u v : (Fin 2 → ℂ) → ℂ,
      nonPoissonOneOneBivector.bracket u v = bivectorBracket nonPoissonBivector u v :=
    fun u v ↦ funext fun z ↦ OneOneBivector.ofMatrix_bracket nonPoissonBivector u v z
  simpa only [hbr, ← bivectorJacobiator_def] using theorem_3_1_jacobi_false.2

/-- Manifold-level Jacobi identity for `example31OneOneBivector n` (bridging
`example31Bivector_jacobi` to `OneOneBivector`). -/
theorem example31OneOneBivector_jacobi {n : ℕ} {f g h : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (hh : ContDiffAt ℝ 2 h z) :
    (example31OneOneBivector n).bracket f ((example31OneOneBivector n).bracket g h) z +
      (example31OneOneBivector n).bracket g ((example31OneOneBivector n).bracket h f) z +
      (example31OneOneBivector n).bracket h ((example31OneOneBivector n).bracket f g) z = 0 := by
  have hbr : ∀ u v : (Fin n → ℂ) → ℂ,
      (example31OneOneBivector n).bracket u v = bivectorBracket (example31Bivector n) u v :=
    fun u v ↦ funext fun w ↦ OneOneBivector.ofMatrix_bracket (example31Bivector n) u v w
  simpa only [hbr, ← bivectorJacobiator_def] using example31Bivector_jacobi hf hg hh

/-- Manifold-level bracket evaluation of `thm32CounterexampleOneOneBivector`. -/
theorem thm32CounterexampleOneOneBivector_bracket (f g : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ) :
    thm32CounterexampleOneOneBivector.bracket f g z =
      bivectorBracket (fun _ ↦ thm32CounterexampleBivector) f g z :=
  OneOneBivector.ofMatrix_bracket (fun _ ↦ thm32CounterexampleBivector) f g z

end CoordinateBridge

/-! ### 6. Remark 3.1: Disproof, Prefactor Refutation, and Sharp Repair -/

section Remark31

/-- Exterior product of complex-valued smooth differential forms via multiplication in $\mathbb{C}$.
-/
noncomputable def wedgeC {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {k l : ℕ}
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ l) :
    SmoothForm 𝓘(ℝ, E) M ℂ (k + l) :=
  SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ ψ

/-- Pointwise evaluation of `wedgeC` on two 1-forms. -/
theorem wedgeC_apply_one_one {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (φ ψ : SmoothForm 𝓘(ℝ, E) M ℂ 1) (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (wedgeC φ ψ).1 x ![v, w] = φ.1 x ![v] * ψ.1 x ![w] - φ.1 x ![w] * ψ.1 x ![v] :=
  SmoothForm.wedgeWith_apply_one_one (ContinuousLinearMap.mul ℝ ℂ) φ ψ x v w

/-- Canonical $\mathbb{C}$-valued 1-form $dx$ on $\mathbb{C}$. -/
noncomputable def dxFormC : SmoothForm 𝓘(ℝ, ℂ) ℂ ℂ 1 :=
  SmoothForm.const
    (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
      (Complex.ofRealCLM.comp Complex.reCLM))

/-- Canonical $\mathbb{C}$-valued 1-form $dy$ on $\mathbb{C}$. -/
noncomputable def dyFormC : SmoothForm 𝓘(ℝ, ℂ) ℂ ℂ 1 :=
  SmoothForm.const
    (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
      (Complex.ofRealCLM.comp Complex.imCLM))

/-- Canonical holomorphic 1-form $dz = dx + i\, dy$ on $\mathbb{C}$. -/
noncomputable def dzForm : SmoothForm 𝓘(ℝ, ℂ) ℂ ℂ 1 :=
  SmoothForm.const
    (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℂ))

/-- Canonical antiholomorphic 1-form $d\bar{z} = dx - i\, dy$ on $\mathbb{C}$. -/
noncomputable def dzBarForm : SmoothForm 𝓘(ℝ, ℂ) ℂ ℂ 1 :=
  SmoothForm.const
    (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
      Complex.conjCLE.toContinuousLinearMap)

/-- Evaluation of `dxFormC` on a tangent vector. -/
theorem dxFormC_apply (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    dxFormC.1 z ![v] = ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z v).re : ℂ) := by
  rw [dxFormC, SmoothForm.const_apply]
  rfl

/-- Evaluation of `dyFormC` on a tangent vector. -/
theorem dyFormC_apply (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    dyFormC.1 z ![v] = ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z v).im : ℂ) := by
  rw [dyFormC, SmoothForm.const_apply]
  rfl

/-- Evaluation of `dzForm` on a tangent vector. -/
theorem dzForm_apply (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    dzForm.1 z ![v] = NormedSpace.fromTangentSpace (𝕜 := ℝ) z v := by
  rw [dzForm, SmoothForm.const_apply]
  rfl

/-- Evaluation of `dzBarForm` on a tangent vector. -/
theorem dzBarForm_apply (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    dzBarForm.1 z ![v] = starRingEnd ℂ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v) := by
  rw [dzBarForm, SmoothForm.const_apply]
  rfl

private lemma fin1_eq_vec {α : Type*} (v : Fin 1 → α) : v = ![v 0] := by
  ext i; fin_cases i; rfl

private lemma fin2_eq_vec {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] := by
  ext i; fin_cases i <;> rfl

/-- Decomposition $dz = dx + i\, dy$ on $\mathbb{C}$. -/
theorem dzForm_eq_dx_add_I_dy : dzForm = dxFormC + Complex.I • dyFormC := by
  ext z v
  rw [fin1_eq_vec v]
  change dzForm.1 z ![v 0] = dxFormC.1 z ![v 0] + Complex.I * dyFormC.1 z ![v 0]
  rw [dzForm_apply, dxFormC_apply, dyFormC_apply, mul_comm Complex.I, Complex.re_add_im]

/-- Decomposition $d\bar{z} = dx - i\, dy$ on $\mathbb{C}$. -/
theorem dzBarForm_eq_dx_sub_I_dy : dzBarForm = dxFormC - Complex.I • dyFormC := by
  ext z v
  rw [fin1_eq_vec v]
  change dzBarForm.1 z ![v 0] = dxFormC.1 z ![v 0] - Complex.I * dyFormC.1 z ![v 0]
  rw [dzBarForm_apply, dxFormC_apply, dyFormC_apply]
  apply Complex.ext <;> simp

/-- `dzForm` has bidegree $(1,0)$ on $\mathbb{C}$. -/
theorem dzForm_isOfType :
    dzForm.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) 1 0 := by
  rw [SmoothForm.isOfType_one_zero_iff]
  intro z v
  rw [dzForm_apply, dzForm_apply, fromTangentSpace_ofComplexManifold]

/-- `dzBarForm` has bidegree $(0,1)$ on $\mathbb{C}$. -/
theorem dzBarForm_isOfType :
    dzBarForm.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) 0 1 := by
  rw [SmoothForm.isOfType_zero_one_iff]
  intro z v
  rw [dzBarForm_apply, dzBarForm_apply, fromTangentSpace_ofComplexManifold, smul_eq_mul, map_mul,
    Complex.conj_I, neg_smul, smul_eq_mul, neg_mul]

/-- $dz \wedge d\bar{z}$ is a smooth $(1,1)$-form on $\mathbb{C}$. -/
theorem dz_wedge_dzBar_mem_oneOneForm : wedgeC dzForm dzBarForm ∈ OneOneForm ℂ ℂ := by
  rw [mem_oneOneForm_iff]
  exact dzForm_isOfType.wedgeWith
    (fun c a b ↦ by simp [smul_eq_mul, mul_assoc])
    (fun c a b ↦ by simp [smul_eq_mul, mul_left_comm])
    dzBarForm_isOfType

/-- Any 1-form wedged with itself vanishes: $dz \wedge dz = 0$. -/
theorem dz_wedge_dz_eq_zero : wedgeC dzForm dzForm = 0 := by
  ext z v
  rw [fin2_eq_vec v]
  change (wedgeC dzForm dzForm).1 z ![v 0, v 1] = 0
  rw [wedgeC_apply_one_one, dzForm_apply, dzForm_apply, mul_comm, sub_self]

/-- Evaluation $(dx \wedge dy)(1, i) = 1$ at every point $z \in \mathbb{C}$. -/
theorem dx_wedge_dy_eval_one_I (z : ℂ) :
    (wedgeC dxFormC dyFormC).1 z
      ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm 1,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm Complex.I] = 1 := by
  rw [wedgeC_apply_one_one, dxFormC_apply, dyFormC_apply, dxFormC_apply, dyFormC_apply]
  simp

/-- The real area 2-form $dx \wedge dy$ on $\mathbb{C}$ is nonzero. -/
theorem dx_wedge_dy_ne_zero : wedgeC dxFormC dyFormC ≠ 0 := by
  intro h
  have h1 := dx_wedge_dy_eval_one_I 0
  rw [h] at h1
  exact zero_ne_one h1

/-- **Remark 3.1 (literal formula refuted)**: On $\mathbb{C}$ ($n = 1$), the printed identity
$(2i\pi)^{-2}\, dz \wedge dz = dx \wedge dy$ fails because the left-hand side is identically $0$
while the right-hand side is nonzero. -/
theorem remark_3_1_literal_false :
    ((2 * Complex.I * Real.pi) ^ 2)⁻¹ • wedgeC dzForm dzForm ≠ wedgeC dxFormC dyFormC := by
  rw [dz_wedge_dz_eq_zero, smul_zero]
  exact dx_wedge_dy_ne_zero.symm

/-- Exact identity $dz \wedge d\bar{z} = -2i\, (dx \wedge dy)$ on $\mathbb{C}$. -/
theorem dz_wedge_dzBar_eq :
    wedgeC dzForm dzBarForm = (-2 * Complex.I) • wedgeC dxFormC dyFormC := by
  ext z v
  rw [fin2_eq_vec v]
  change (wedgeC dzForm dzBarForm).1 z ![v 0, v 1] =
    (-2 * Complex.I) * (wedgeC dxFormC dyFormC).1 z ![v 0, v 1]
  rw [wedgeC_apply_one_one, wedgeC_apply_one_one, dzForm_apply, dzBarForm_apply, dzForm_apply,
    dzBarForm_apply, dxFormC_apply, dyFormC_apply, dxFormC_apply, dyFormC_apply]
  apply Complex.ext <;> simp <;> ring

/-- **Remark 3.1 (prefactor refuted)**: Even after replacing the second $dz$ by $d\bar{z}$, the
paper's prefactor $(2i\pi)^{-2}$ fails to match $dx \wedge dy$ on $\mathbb{C}$. -/
theorem remark_3_1_scalar_false :
    ((2 * Complex.I * Real.pi) ^ 2)⁻¹ • wedgeC dzForm dzBarForm ≠ wedgeC dxFormC dyFormC := by
  intro h
  let v₁ : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm 1
  let v₂ : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm Complex.I
  have h1 := congrArg (fun (η : SmoothForm 𝓘(ℝ, ℂ) ℂ ℂ 2) ↦ η.1 0 ![v₁, v₂]) h
  rw [dz_wedge_dzBar_eq, smul_smul] at h1
  change (((2 * Complex.I * (Real.pi : ℂ)) ^ 2)⁻¹ * (-2 * Complex.I)) *
      (wedgeC dxFormC dyFormC).1 0 ![v₁, v₂] =
    (wedgeC dxFormC dyFormC).1 0 ![v₁, v₂] at h1
  rw [dx_wedge_dy_eval_one_I, mul_one] at h1
  have hden : (2 * Complex.I * (Real.pi : ℂ)) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_)
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul : -2 * Complex.I = (2 * Complex.I * (Real.pi : ℂ)) ^ 2 := by
    have h2 := congrArg (fun (w : ℂ) ↦ (2 * Complex.I * (Real.pi : ℂ)) ^ 2 * w) h1
    simpa [mul_inv_cancel_left₀ hden] using h2
  have him := congrArg Complex.im hmul
  have hsq : (2 * Complex.I * (Real.pi : ℂ)) ^ 2 = ((-4 * Real.pi ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination 4 * (Real.pi : ℂ) ^ 2 * Complex.I_sq
  rw [hsq, Complex.ofReal_im] at him
  simp at him

/-- **Remark 3.1 (sharp repair in complex dimension $1$)**:
$\frac{i}{2}\, dz \wedge d\bar{z} = dx \wedge dy$ on $\mathbb{C}$. -/
theorem remark_3_1_repaired_dim_one :
    (Complex.I / 2) • wedgeC dzForm dzBarForm = wedgeC dxFormC dyFormC := by
  rw [dz_wedge_dzBar_eq, smul_smul]
  have hc : (Complex.I / 2) * (-2 * Complex.I) = 1 := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    field_simp
    linear_combination -hI
  rw [hc, one_smul]

/-- **Remark 3.1 (degree mismatch in complex dimension $n \ge 2$)**: A $(1,1)$-form has total
degree $2$, whereas a real volume form on $\mathbb{C}^n$ must have top degree
$\dim_{\mathbb{R}}(\mathbb{C}^n) = 2n > 2$ whenever $n \ge 2$. -/
theorem remark_3_1_degree_mismatch {n : ℕ} (hn : 2 ≤ n) :
    2 < Module.finrank ℝ (Fin n → ℂ) ∧ 2 ≠ Module.finrank ℝ (Fin n → ℂ) := by
  have hdim : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Complex.finrank_real_complex, smul_eq_mul, mul_comm]
  omega

end Remark31

end

end Papers.arxiv_2307_12739
