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

public import Mathlib.Analysis.Calculus.VectorField
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Complex Manifolds, CR-Structures, and Holomorphic Vector Fields

This module formalizes Section 2.1 of Hamidine and Ali,
*Riemann-Poisson and Kähler-Poisson complex manifolds and structures* (`arXiv:2307.12739`):

- **Definition 2.1**: Holomorphic and antiholomorphic tangent spaces $T^{1,0}_x M$ and
  $T^{0,1}_x M$ of a smooth almost complex manifold, their transversality
  $T^{1,0}_x M \cap T^{0,1}_x M = \{0\}$ and conjugation symmetry, the CR-structure condition
  `IsCRHolomorphicTangent` on $T^{1,0} M$, and its verification on every complex manifold via
  vanishing of the Nijenhuis tensor.
- **Proposition 2.1**: On an open domain $U$ of a finite-dimensional complex manifold
  (`mdifferentiableOn_mlieBracket`) and in local coordinates on $E$ (`differentiableOn_lieBracket`,
  `lieBracket_coord`), the Lie bracket $[X, Y]$ of two holomorphic vector fields is again
  holomorphic on $U$.
- **Corollary 2.1**: Skew-symmetry $[X, Y] = -[Y, X]$ (`mlieBracket_skew`, `lieBracket_skew`) and
  the commutator identity $L_{[X, Y]} = L_X \circ L_Y - L_Y \circ L_X$ for the holomorphic Lie
  derivative operators (`mholoLieDeriv_mlieBracket`, `holoLieDeriv_lieBracket_eq_commutator`).

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2307_12739

open scoped Manifold ContDiff TensorProduct TauCeti.ComplexManifold
open TauCeti

/-! ### Definition 2.1: Holomorphic Tangent Bundle and CR-Structure -/

section CRStructure

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The holomorphic tangent space $T^{1,0}_x M \subseteq \mathbb{C} \otimes_{\mathbb{R}} T_x M$
at $x \in M$, defined as the $+i$-eigenspace of the complexified almost complex structure $J_x$. -/
noncomputable def holomorphicTangentSpace (J : SmoothAlmostComplexStructure I M) (x : M) :
    Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x) :=
  Module.End.eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ) Complex.I

/-- Definitional formula for `holomorphicTangentSpace`. -/
theorem holomorphicTangentSpace_def (J : SmoothAlmostComplexStructure I M) (x : M) :
    holomorphicTangentSpace J x =
      Module.End.eigenspace
        ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ) Complex.I := by
  rfl

/-- Membership characterization for `holomorphicTangentSpace`. -/
@[simp]
theorem mem_holomorphicTangentSpace_iff (J : SmoothAlmostComplexStructure I M) (x : M)
    (v : ℂ ⊗[ℝ] TangentSpace I x) :
    v ∈ holomorphicTangentSpace J x ↔
      (J.almostComplexStructureAt x).toLinearMap.baseChange ℂ v = Complex.I • v := by
  rw [holomorphicTangentSpace_def, Module.End.mem_eigenspace_iff]

/-- The antiholomorphic tangent space
$T^{0,1}_x M \subseteq \mathbb{C} \otimes_{\mathbb{R}} T_x M$ at $x \in M$, defined as the
$-i$-eigenspace of the complexified almost complex structure $J_x$. -/
noncomputable def antiholomorphicTangentSpace (J : SmoothAlmostComplexStructure I M) (x : M) :
    Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x) :=
  Module.End.eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ) (-Complex.I)

/-- Definitional formula for `antiholomorphicTangentSpace`. -/
theorem antiholomorphicTangentSpace_def (J : SmoothAlmostComplexStructure I M) (x : M) :
    antiholomorphicTangentSpace J x =
      Module.End.eigenspace
        ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ) (-Complex.I) := by
  rfl

/-- Membership characterization for `antiholomorphicTangentSpace`. -/
@[simp]
theorem mem_antiholomorphicTangentSpace_iff (J : SmoothAlmostComplexStructure I M) (x : M)
    (v : ℂ ⊗[ℝ] TangentSpace I x) :
    v ∈ antiholomorphicTangentSpace J x ↔
      (J.almostComplexStructureAt x).toLinearMap.baseChange ℂ v = (-Complex.I) • v := by
  rw [antiholomorphicTangentSpace_def, Module.End.mem_eigenspace_iff]

/-- The holomorphic and antiholomorphic tangent spaces are complementary subspaces of the
complexified tangent space $\mathbb{C} \otimes_{\mathbb{R}} T_x M$. -/
theorem isCompl_holomorphicTangentSpace_antiholomorphicTangentSpace
    (J : SmoothAlmostComplexStructure I M) (x : M) :
    IsCompl (holomorphicTangentSpace J x) (antiholomorphicTangentSpace J x) :=
  (J.almostComplexStructureAt x).isCompl_eigenspace_baseChange_I_neg_I

/-- Condition (1) of Definition 2.1: $T^{1,0}_x M \cap T^{0,1}_x M = \{0\}$ at every point
$x \in M$. -/
theorem holomorphicTangentSpace_inf_antiholomorphicTangentSpace_eq_bot
    (J : SmoothAlmostComplexStructure I M) (x : M) :
    holomorphicTangentSpace J x ⊓ antiholomorphicTangentSpace J x = ⊥ :=
  (isCompl_holomorphicTangentSpace_antiholomorphicTangentSpace J x).inf_eq_bot

/-- Direct-sum span of the holomorphic and antiholomorphic tangent spaces:
$T^{1,0}_x M + T^{0,1}_x M = \mathbb{C} \otimes_{\mathbb{R}} T_x M$. -/
theorem holomorphicTangentSpace_sup_antiholomorphicTangentSpace_eq_top
    (J : SmoothAlmostComplexStructure I M) (x : M) :
    holomorphicTangentSpace J x ⊔ antiholomorphicTangentSpace J x = ⊤ :=
  (isCompl_holomorphicTangentSpace_antiholomorphicTangentSpace J x).sup_eq_top

/-- Complex conjugation maps $T^{1,0}_x M$ into $T^{0,1}_x M$ (`T^{0,1} M = \overline{T^{1,0} M}`).
-/
theorem tmulConj_mem_antiholomorphicTangentSpace_of_mem
    (J : SmoothAlmostComplexStructure I M) (x : M) {v : ℂ ⊗[ℝ] TangentSpace I x}
    (hv : v ∈ holomorphicTangentSpace J x) :
    tmulConj (TangentSpace I x) v ∈ antiholomorphicTangentSpace J x := by
  have hmem : v ∈ LinearMap.range (J.almostComplexStructureAt x).holomorphicPart := by
    rw [AlmostComplexStructure.range_holomorphicPart]
    exact hv
  rcases hmem with ⟨u, rfl⟩
  rw [AlmostComplexStructure.tmulConj_holomorphicPart]
  exact (J.almostComplexStructureAt x).antiholomorphicPart_mem_eigenspace_baseChange_neg_I u

/-- Complex conjugation maps $T^{0,1}_x M$ into $T^{1,0}_x M$. -/
theorem tmulConj_mem_holomorphicTangentSpace_of_mem
    (J : SmoothAlmostComplexStructure I M) (x : M) {v : ℂ ⊗[ℝ] TangentSpace I x}
    (hv : v ∈ antiholomorphicTangentSpace J x) :
    tmulConj (TangentSpace I x) v ∈ holomorphicTangentSpace J x := by
  have hmem : v ∈ LinearMap.range (J.almostComplexStructureAt x).antiholomorphicPart := by
    rw [AlmostComplexStructure.range_antiholomorphicPart]
    exact hv
  rcases hmem with ⟨u, rfl⟩
  rw [AlmostComplexStructure.tmulConj_antiholomorphicPart]
  exact (J.almostComplexStructureAt x).holomorphicPart_mem_eigenspace_baseChange_I u

/-- The $\mathbb{C}$-bilinear Lie bracket on complexified vector fields
$(1 \otimes X_1 + i \otimes X_2)$ and $(1 \otimes Y_1 + i \otimes Y_2)$:
$$[X_1 + i X_2, Y_1 + i Y_2] = ([X_1, Y_1] - [X_2, Y_2]) + i([X_1, Y_2] + [X_2, Y_1]).$$ -/
noncomputable def complexifiedLieBracket
    (X₁ X₂ Y₁ Y₂ : (x : M) → TangentSpace I x) (x : M) :
    ℂ ⊗[ℝ] TangentSpace I x :=
  (1 : ℂ) ⊗ₜ[ℝ] (VectorField.mlieBracket I X₁ Y₁ x - VectorField.mlieBracket I X₂ Y₂ x) +
    Complex.I ⊗ₜ[ℝ] (VectorField.mlieBracket I X₁ Y₂ x + VectorField.mlieBracket I X₂ Y₁ x)

omit [IsManifold I ∞ M] in
/-- Definitional formula for `complexifiedLieBracket`. -/
theorem complexifiedLieBracket_def
    (X₁ X₂ Y₁ Y₂ : (x : M) → TangentSpace I x) (x : M) :
    complexifiedLieBracket (I := I) X₁ X₂ Y₁ Y₂ x =
      (1 : ℂ) ⊗ₜ[ℝ] (VectorField.mlieBracket I X₁ Y₁ x - VectorField.mlieBracket I X₂ Y₂ x) +
        Complex.I ⊗ₜ[ℝ]
          (VectorField.mlieBracket I X₁ Y₂ x + VectorField.mlieBracket I X₂ Y₁ x) := by
  rfl

omit [IsManifold I ∞ M] in
/-- Skew-symmetry of the complexified Lie bracket. -/
theorem complexifiedLieBracket_swap
    (X₁ X₂ Y₁ Y₂ : (x : M) → TangentSpace I x) (x : M) :
    complexifiedLieBracket (I := I) X₁ X₂ Y₁ Y₂ x =
      -complexifiedLieBracket (I := I) Y₁ Y₂ X₁ X₂ x := by
  simp only [complexifiedLieBracket_def]
  rw [VectorField.mlieBracket_swap_apply (V := X₁) (W := Y₁),
    VectorField.mlieBracket_swap_apply (V := X₂) (W := Y₂),
    VectorField.mlieBracket_swap_apply (V := X₁) (W := Y₂),
    VectorField.mlieBracket_swap_apply (V := X₂) (W := Y₁)]
  have h1 :
      -VectorField.mlieBracket I Y₁ X₁ x - -VectorField.mlieBracket I Y₂ X₂ x =
        -(VectorField.mlieBracket I Y₁ X₁ x - VectorField.mlieBracket I Y₂ X₂ x) := by
    abel
  have h2 :
      -VectorField.mlieBracket I Y₂ X₁ x + -VectorField.mlieBracket I Y₁ X₂ x =
        -(VectorField.mlieBracket I Y₁ X₂ x + VectorField.mlieBracket I Y₂ X₁ x) := by
    abel
  rw [h1, h2, TensorProduct.tmul_neg, TensorProduct.tmul_neg, neg_add]

/-- Definition 2.1: A smooth almost complex structure $J$ makes $T^{1,0} M$ a CR-structure on $M$
if:
1. $T^{1,0}_x M \cap T^{0,1}_x M = \{0\}$ for every $x \in M$;
2. for every open domain $U \subseteq M$ and smooth sections $Z = 1 \otimes X_1 + i \otimes X_2$,
   $W = 1 \otimes Y_1 + i \otimes Y_2$ of $T^{1,0} M$ over $U$, their complexified Lie bracket
   $[Z, W]$ takes values in $T^{1,0}_x M$ at every $x \in U$. -/
def IsCRHolomorphicTangent (J : SmoothAlmostComplexStructure I M) : Prop :=
  (∀ x : M, holomorphicTangentSpace J x ⊓ antiholomorphicTangentSpace J x = ⊥) ∧
    ∀ (U : Set M), IsOpen U →
      ∀ (X₁ X₂ Y₁ Y₂ : (x : M) → TangentSpace I x),
        (∀ x ∈ U, MDifferentiableAt I I.tangent (fun y ↦ (X₁ y : TangentBundle I M)) x) →
        (∀ x ∈ U, MDifferentiableAt I I.tangent (fun y ↦ (Y₁ y : TangentBundle I M)) x) →
        (∀ x ∈ U, (1 : ℂ) ⊗ₜ[ℝ] X₁ x + Complex.I ⊗ₜ[ℝ] X₂ x ∈ holomorphicTangentSpace J x) →
        (∀ x ∈ U, (1 : ℂ) ⊗ₜ[ℝ] Y₁ x + Complex.I ⊗ₜ[ℝ] Y₂ x ∈ holomorphicTangentSpace J x) →
        ∀ x ∈ U, complexifiedLieBracket (I := I) X₁ X₂ Y₁ Y₂ x ∈ holomorphicTangentSpace J x

/-- Definitional expansion of `IsCRHolomorphicTangent`. -/
theorem isCRHolomorphicTangent_def (J : SmoothAlmostComplexStructure I M) :
    IsCRHolomorphicTangent J ↔
      (∀ x : M, holomorphicTangentSpace J x ⊓ antiholomorphicTangentSpace J x = ⊥) ∧
        ∀ (U : Set M), IsOpen U →
          ∀ (X₁ X₂ Y₁ Y₂ : (x : M) → TangentSpace I x),
            (∀ x ∈ U, MDifferentiableAt I I.tangent (fun y ↦ (X₁ y : TangentBundle I M)) x) →
            (∀ x ∈ U, MDifferentiableAt I I.tangent (fun y ↦ (Y₁ y : TangentBundle I M)) x) →
            (∀ x ∈ U, (1 : ℂ) ⊗ₜ[ℝ] X₁ x + Complex.I ⊗ₜ[ℝ] X₂ x ∈ holomorphicTangentSpace J x) →
            (∀ x ∈ U, (1 : ℂ) ⊗ₜ[ℝ] Y₁ x + Complex.I ⊗ₜ[ℝ] Y₂ x ∈ holomorphicTangentSpace J x) →
            ∀ x ∈ U, complexifiedLieBracket (I := I) X₁ X₂ Y₁ Y₂ x ∈ holomorphicTangentSpace J x :=
  Iff.rfl

/-- Every integrable smooth almost complex structure (`J.nijenhuis = 0`) induces a CR-structure on
its holomorphic tangent bundle $T^{1,0} M$. -/
theorem isCRHolomorphicTangent_of_nijenhuis_eq_zero [FiniteDimensional ℝ E]
    (J : SmoothAlmostComplexStructure I M) (hN : J.nijenhuis = 0) :
    IsCRHolomorphicTangent J := by
  refine ⟨holomorphicTangentSpace_inf_antiholomorphicTangentSpace_eq_bot J, ?_⟩
  intro U hU X₁ X₂ Y₁ Y₂ hX₁ hY₁ hZ hW x hx
  have hX₂_eq : ∀ y ∈ U, X₂ y = -(J y (X₁ y)) := fun y hy ↦ by
    have h := hZ y hy
    rw [holomorphicTangentSpace_def,
      AlmostComplexStructure.one_tmul_add_I_tmul_mem_eigenspace_baseChange_I_iff] at h
    simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe] using h
  have hY₂_eq : ∀ y ∈ U, Y₂ y = -(J y (Y₁ y)) := fun y hy ↦ by
    have h := hW y hy
    rw [holomorphicTangentSpace_def,
      AlmostComplexStructure.one_tmul_add_I_tmul_mem_eigenspace_baseChange_I_iff] at h
    simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe] using h
  have hX₂_ev : X₂ =ᶠ[nhds x] -(fun y ↦ J y (X₁ y)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, hX₂_eq⟩
  have hY₂_ev : Y₂ =ᶠ[nhds x] -(fun y ↦ J y (Y₁ y)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, hY₂_eq⟩
  have h12 : VectorField.mlieBracket I X₁ Y₂ x =
      -VectorField.mlieBracket I X₁ (fun y ↦ J y (Y₁ y)) x := by
    rw [Filter.EventuallyEq.mlieBracket_vectorField_eq (I := I)
      (Filter.EventuallyEq.rfl (f := X₁)) hY₂_ev]
    exact VectorField.mlieBracket_neg_right
  have h21 : VectorField.mlieBracket I X₂ Y₁ x =
      -VectorField.mlieBracket I (fun y ↦ J y (X₁ y)) Y₁ x := by
    rw [Filter.EventuallyEq.mlieBracket_vectorField_eq (I := I)
      hX₂_ev (Filter.EventuallyEq.rfl (f := Y₁))]
    exact VectorField.mlieBracket_neg_left
  have h22 : VectorField.mlieBracket I X₂ Y₂ x =
      VectorField.mlieBracket I (fun y ↦ J y (X₁ y)) (fun y ↦ J y (Y₁ y)) x := by
    rw [Filter.EventuallyEq.mlieBracket_vectorField_eq hX₂_ev hY₂_ev]
    rw [VectorField.mlieBracket_neg_left, VectorField.mlieBracket_neg_right, neg_neg]
  rw [complexifiedLieBracket_def, holomorphicTangentSpace_def,
    AlmostComplexStructure.one_tmul_add_I_tmul_mem_eigenspace_baseChange_I_iff]
  rw [h12, h21, h22]
  have hN0 : J.nijenhuis x (X₁ x) (Y₁ x) = 0 := by simp [hN]
  rw [J.nijenhuis_apply (hX₁ x hx) (hY₁ x hx)] at hN0
  have hJ_apply := congrArg (J.almostComplexStructureAt x) hN0
  rw [AlmostComplexStructure.apply_zero, AlmostComplexStructure.apply_sub,
    AlmostComplexStructure.apply_sub, AlmostComplexStructure.apply_sub,
    ← SmoothAlmostComplexStructure.almostComplexStructureAt_apply J x
      (VectorField.mlieBracket I (fun y ↦ J y (X₁ y)) Y₁ x),
    ← SmoothAlmostComplexStructure.almostComplexStructureAt_apply J x
      (VectorField.mlieBracket I X₁ (fun y ↦ J y (Y₁ y)) x),
    AlmostComplexStructure.apply_apply, AlmostComplexStructure.apply_apply] at hJ_apply
  -- `J([JX₁, JY₁]) - J([X₁, Y₁]) - (-[JX₁, Y₁]) - (-[X₁, JY₁]) = 0`
  change -VectorField.mlieBracket I X₁ (fun y ↦ J y (Y₁ y)) x +
      -VectorField.mlieBracket I (fun y ↦ J y (X₁ y)) Y₁ x =
    -(J.almostComplexStructureAt x
      (VectorField.mlieBracket I X₁ Y₁ x -
        VectorField.mlieBracket I (fun y ↦ J y (X₁ y)) (fun y ↦ J y (Y₁ y)) x))
  rw [AlmostComplexStructure.apply_sub]
  have h_eq :
      J.almostComplexStructureAt x
          (VectorField.mlieBracket I (fun y ↦ J y (X₁ y)) (fun y ↦ J y (Y₁ y)) x) -
        J.almostComplexStructureAt x (VectorField.mlieBracket I X₁ Y₁ x) +
        VectorField.mlieBracket I (fun y ↦ J y (X₁ y)) Y₁ x +
        VectorField.mlieBracket I X₁ (fun y ↦ J y (Y₁ y)) x = 0 := by
    simpa only [sub_neg_eq_add] using hJ_apply
  calc
    -VectorField.mlieBracket I X₁ (fun y ↦ J y (Y₁ y)) x +
        -VectorField.mlieBracket I (fun y ↦ J y (X₁ y)) Y₁ x
      = (J.almostComplexStructureAt x
            (VectorField.mlieBracket I (fun y ↦ J y (X₁ y)) (fun y ↦ J y (Y₁ y)) x) -
          J.almostComplexStructureAt x (VectorField.mlieBracket I X₁ Y₁ x)) -
        (J.almostComplexStructureAt x
            (VectorField.mlieBracket I (fun y ↦ J y (X₁ y)) (fun y ↦ J y (Y₁ y)) x) -
          J.almostComplexStructureAt x (VectorField.mlieBracket I X₁ Y₁ x) +
          VectorField.mlieBracket I (fun y ↦ J y (X₁ y)) Y₁ x +
          VectorField.mlieBracket I X₁ (fun y ↦ J y (Y₁ y)) x) := by
        abel
    _ = -(J.almostComplexStructureAt x (VectorField.mlieBracket I X₁ Y₁ x) -
          J.almostComplexStructureAt x
            (VectorField.mlieBracket I (fun y ↦ J y (X₁ y)) (fun y ↦ J y (Y₁ y)) x)) := by
        rw [h_eq, sub_zero, neg_sub]

end CRStructure

/-- On every finite-dimensional complex manifold $M$ modeled on $E$, the canonical almost complex
structure `SmoothAlmostComplexStructure.ofComplexManifold E M` satisfies Definition 2.1
(`IsCRHolomorphicTangent`). -/
theorem isCRHolomorphicTangent_ofComplexManifold (E M : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    IsCRHolomorphicTangent (SmoothAlmostComplexStructure.ofComplexManifold E M) :=
  isCRHolomorphicTangent_of_nijenhuis_eq_zero _
    (SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold (E := E) (M := M))

/-! ### Proposition 2.1 and Corollary 2.1: Lie Bracket of Holomorphic Vector Fields -/

section HolomorphicVectorFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The holomorphic Lie derivative operator $L_X f (z) = df_z(X(z))$ acting on $\mathbb{C}$-valued
functions on a complex normed space $E$. -/
noncomputable def holoLieDeriv (X : E → E) (f : E → ℂ) (z : E) : ℂ :=
  fderiv ℂ f z (X z)

/-- Definitional formula for `holoLieDeriv`. -/
theorem holoLieDeriv_def (X : E → E) (f : E → ℂ) :
    holoLieDeriv X f = fun z ↦ fderiv ℂ f z (X z) := by
  rfl

/-- Pointwise evaluation of `holoLieDeriv`. -/
@[simp]
theorem holoLieDeriv_apply (X : E → E) (f : E → ℂ) (z : E) :
    holoLieDeriv X f z = fderiv ℂ f z (X z) := by
  rfl

/-- On an open set $U \subseteq E$, the real Lie bracket of two holomorphic vector fields agrees
with their complex Lie bracket `fderiv ℂ Y z (X z) - fderiv ℂ X z (Y z)`. -/
theorem lieBracket_eq_fderiv_complex {U : Set E} (hU : IsOpen U) {X Y : E → E}
    (hX : DifferentiableOn ℂ X U) (hY : DifferentiableOn ℂ Y U) {z : E} (hz : z ∈ U) :
    VectorField.lieBracket ℝ X Y z = fderiv ℂ Y z (X z) - fderiv ℂ X z (Y z) := by
  have hXz : DifferentiableAt ℂ X z := hX.differentiableAt (hU.mem_nhds hz)
  have hYz : DifferentiableAt ℂ Y z := hY.differentiableAt (hU.mem_nhds hz)
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [hXz.fderiv_restrictScalars (𝕜 := ℝ), hYz.fderiv_restrictScalars (𝕜 := ℝ)]
  rfl

/-- On an open set $U \subseteq E$, the real and complex Lie brackets of holomorphic vector fields
coincide pointwise on $U$. -/
private lemma lieBracket_real_eq_complex {U : Set E} (hU : IsOpen U) {X Y : E → E}
    (hX : DifferentiableOn ℂ X U) (hY : DifferentiableOn ℂ Y U) {z : E} (hz : z ∈ U) :
    VectorField.lieBracket ℝ X Y z = VectorField.lieBracket ℂ X Y z := by
  rw [lieBracket_eq_fderiv_complex hU hX hY hz, VectorField.lieBracket_eq]

/-- **Proposition 2.1 (complex bracket)**: If $X$ and $Y$ are holomorphic vector fields on an open
domain $U \subseteq E$ in a finite-dimensional complex normed space, then their complex Lie bracket
`VectorField.lieBracket ℂ X Y` is holomorphic on $U$. -/
theorem differentiableOn_lieBracket_complex [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {X Y : E → E} (hX : DifferentiableOn ℂ X U) (hY : DifferentiableOn ℂ Y U) :
    DifferentiableOn ℂ (VectorField.lieBracket ℂ X Y) U := by
  have hXc : ContDiffOn ℂ 2 X U := hX.contDiffOn_of_finiteDimensional hU
  have hYc : ContDiffOn ℂ 2 Y U := hY.contDiffOn_of_finiteDimensional hU
  intro z hz
  have hXat : ContDiffAt ℂ 2 X z := hXc.contDiffAt (hU.mem_nhds hz)
  have hYat : ContDiffAt ℂ 2 Y z := hYc.contDiffAt (hU.mem_nhds hz)
  have hbr : ContDiffAt ℂ 1 (VectorField.lieBracket ℂ X Y) z :=
    hXat.lieBracket_vectorField hYat (by norm_cast)
  exact (hbr.differentiableAt (by simp)).differentiableWithinAt

/-- **Proposition 2.1**: If $X$ and $Y$ are holomorphic vector fields on an open domain
$U \subseteq E$ in a finite-dimensional complex normed space, then their Lie bracket
`VectorField.lieBracket ℝ X Y` is holomorphic on $U$. -/
theorem differentiableOn_lieBracket [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {X Y : E → E} (hX : DifferentiableOn ℂ X U) (hY : DifferentiableOn ℂ Y U) :
    DifferentiableOn ℂ (VectorField.lieBracket ℝ X Y) U := by
  refine (differentiableOn_lieBracket_complex hU hX hY).congr fun z hz ↦ ?_
  exact lieBracket_real_eq_complex hU hX hY hz

/-- Derivation identity (Proposition 2.1 / Corollary 2.1) for the complex Lie bracket:
for holomorphic vector fields $X, Y$ and a holomorphic function $f$ on an open domain
$U \subseteq E$, $L_{[X, Y]} f = L_X (L_Y f) - L_Y (L_X f)$ at every $z \in U$. -/
theorem holoLieDeriv_lieBracket_complex [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {X Y : E → E} {f : E → ℂ}
    (hX : DifferentiableOn ℂ X U) (hY : DifferentiableOn ℂ Y U) (hf : DifferentiableOn ℂ f U)
    {z : E} (hz : z ∈ U) :
    holoLieDeriv (VectorField.lieBracket ℂ X Y) f z =
      holoLieDeriv X (holoLieDeriv Y f) z - holoLieDeriv Y (holoLieDeriv X f) z := by
  have hfc : ContDiffAt ℂ 2 f z :=
    (hf.contDiffOn_of_finiteDimensional hU).contDiffAt (hU.mem_nhds hz)
  have hXz : DifferentiableAt ℂ X z := hX.differentiableAt (hU.mem_nhds hz)
  have hYz : DifferentiableAt ℂ Y z := hY.differentiableAt (hU.mem_nhds hz)
  simp only [holoLieDeriv_apply, holoLieDeriv_def]
  exact VectorField.fderiv_apply_lieBracket (𝕜 := ℂ) (n := 2) hfc (by simp) hXz hYz

/-- Derivation identity (Proposition 2.1): for holomorphic vector fields $X, Y$ and a holomorphic
function $f$ on an open domain $U \subseteq E$,
$$L_{[X, Y]} f(z) = L_X (L_Y f)(z) - L_Y (L_X f)(z).$$ -/
theorem holoLieDeriv_lieBracket [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {X Y : E → E} {f : E → ℂ}
    (hX : DifferentiableOn ℂ X U) (hY : DifferentiableOn ℂ Y U) (hf : DifferentiableOn ℂ f U)
    {z : E} (hz : z ∈ U) :
    holoLieDeriv (VectorField.lieBracket ℝ X Y) f z =
      holoLieDeriv X (holoLieDeriv Y f) z - holoLieDeriv Y (holoLieDeriv X f) z := by
  rw [holoLieDeriv_apply, lieBracket_real_eq_complex hU hX hY hz]
  exact holoLieDeriv_lieBracket_complex hU hX hY hf hz

/-- **Corollary 2.1 (skew-symmetry)**: The Lie bracket of vector fields is skew-symmetric,
$[X, Y] = -[Y, X]$. -/
theorem lieBracket_skew (X Y : E → E) :
    VectorField.lieBracket ℝ X Y = -VectorField.lieBracket ℝ Y X := by
  funext z
  exact VectorField.lieBracket_swap (𝕜 := ℝ)

/-- Skew-symmetry of the complex Lie bracket: $[X, Y] = -[Y, X]$. -/
theorem lieBracket_complex_skew (X Y : E → E) :
    VectorField.lieBracket ℂ X Y = -VectorField.lieBracket ℂ Y X := by
  funext z
  exact VectorField.lieBracket_swap (𝕜 := ℂ)

/-- **Corollary 2.1 (operator commutator)**: On holomorphic functions $f$ on an open domain
$U \subseteq E$, the holomorphic Lie derivative satisfies
$L_{[X, Y]} f(z) = (L_X \circ L_Y) f(z) - (L_Y \circ L_X) f(z)$. -/
theorem holoLieDeriv_lieBracket_eq_commutator [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {X Y : E → E} {f : E → ℂ}
    (hX : DifferentiableOn ℂ X U) (hY : DifferentiableOn ℂ Y U) (hf : DifferentiableOn ℂ f U)
    {z : E} (hz : z ∈ U) :
    holoLieDeriv (VectorField.lieBracket ℝ X Y) f z =
      (holoLieDeriv X ∘ holoLieDeriv Y) f z - (holoLieDeriv Y ∘ holoLieDeriv X) f z :=
  holoLieDeriv_lieBracket hU hX hY hf hz

/-- Coordinate expansion of a complex Fréchet derivative on $\mathbb{C}^n$:
$df_z(v) = \sum_{j=1}^n v_j \frac{\partial f}{\partial z_j}(z)$. -/
theorem fderiv_complex_pi_apply {n : ℕ} {f : (Fin n → ℂ) → ℂ} (z v : Fin n → ℂ) :
    fderiv ℂ f z v = ∑ j : Fin n, v j * fderiv ℂ f z (Pi.single j 1) := by
  have hv : v = ∑ j : Fin n, v j • (Pi.single j (1 : ℂ) : Fin n → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Coordinate expansion of the holomorphic Lie derivative on $\mathbb{C}^n$:
$L_X f(z) = \sum_{j=1}^n X_j(z) \frac{\partial f}{\partial z_j}(z)$. -/
theorem holoLieDeriv_coord {n : ℕ} (X : (Fin n → ℂ) → (Fin n → ℂ))
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    holoLieDeriv X f z = ∑ j : Fin n, X z j * fderiv ℂ f z (Pi.single j 1) :=
  fderiv_complex_pi_apply z (X z)

/-- **Proposition 2.1 (coordinate formula)**: On an open domain $U \subseteq \mathbb{C}^n$,
the $k$-th component of the Lie bracket $[X, Y]$ of two holomorphic vector fields is
$$[X, Y]_k(z) = \sum_{j=1}^n \left( X_j(z)\frac{\partial Y_k}{\partial z_j}(z)
  - Y_j(z)\frac{\partial X_k}{\partial z_j}(z) \right).$$ -/
theorem lieBracket_coord {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {X Y : (Fin n → ℂ) → (Fin n → ℂ)}
    (hX : DifferentiableOn ℂ X U) (hY : DifferentiableOn ℂ Y U)
    {z : Fin n → ℂ} (hz : z ∈ U) (k : Fin n) :
    VectorField.lieBracket ℝ X Y z k =
      ∑ j : Fin n,
        (X z j * fderiv ℂ (fun w ↦ Y w k) z (Pi.single j 1) -
          Y z j * fderiv ℂ (fun w ↦ X w k) z (Pi.single j 1)) := by
  have hXz : DifferentiableAt ℂ X z := hX.differentiableAt (hU.mem_nhds hz)
  have hYz : DifferentiableAt ℂ Y z := hY.differentiableAt (hU.mem_nhds hz)
  rw [lieBracket_eq_fderiv_complex hU hX hY hz, Pi.sub_apply]
  have hYk : (fderiv ℂ Y z (X z)) k = fderiv ℂ (fun w ↦ Y w k) z (X z) := by
    have hcomp :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) k).hasFDerivAt.comp z
        hYz.hasFDerivAt
    simpa [Function.comp_def] using congrArg (fun L ↦ L (X z)) hcomp.fderiv.symm
  have hXk : (fderiv ℂ X z (Y z)) k = fderiv ℂ (fun w ↦ X w k) z (Y z) := by
    have hcomp :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) k).hasFDerivAt.comp z
        hXz.hasFDerivAt
    simpa [Function.comp_def] using congrArg (fun L ↦ L (Y z)) hcomp.fderiv.symm
  rw [hYk, hXk, fderiv_complex_pi_apply z (X z), fderiv_complex_pi_apply z (Y z),
    Finset.sum_sub_distrib]

end HolomorphicVectorFields

/-! ### Manifold-Level Proposition 2.1 and Corollary 2.1 on Complex Manifolds -/

section ComplexManifoldVectorFields

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Holomorphic Lie derivative $L_X f(x) = df_x(X(x))$ of a $\mathbb{C}$-valued function $f$ along
a holomorphic vector field $X$ on a complex manifold $M$. -/
noncomputable def mholoLieDeriv (X : (x : M) → TangentSpace 𝓘(ℂ, E) x) (f : M → ℂ) (x : M) : ℂ :=
  mvfderiv 𝓘(ℂ, E) f x (X x)

/-- Definitional formula for `mholoLieDeriv`. -/
theorem mholoLieDeriv_def (X : (x : M) → TangentSpace 𝓘(ℂ, E) x) (f : M → ℂ) :
    mholoLieDeriv (E := E) X f = fun x ↦ mvfderiv 𝓘(ℂ, E) f x (X x) := by rfl

/-- Pointwise evaluation of `mholoLieDeriv`. -/
@[simp]
theorem mholoLieDeriv_apply (X : (x : M) → TangentSpace 𝓘(ℂ, E) x) (f : M → ℂ) (x : M) :
    mholoLieDeriv (E := E) X f x = mvfderiv 𝓘(ℂ, E) f x (X x) := by rfl

/-- **Proposition 2.1 (complex manifold)**: On an open domain $U \subseteq M$ of a
finite-dimensional complex manifold $M$, the Lie bracket $[X, Y]$ of two holomorphic vector fields
is again a holomorphic vector field on $U$. -/
theorem mdifferentiableOn_mlieBracket [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E]
    {U : Set M} (hU : IsOpen U) {X Y : (x : M) → TangentSpace 𝓘(ℂ, E) x}
    (hX : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E).tangent (fun x ↦ (X x : TangentBundle 𝓘(ℂ, E) M)) U)
    (hY : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E).tangent (fun x ↦ (Y x : TangentBundle 𝓘(ℂ, E) M)) U) :
    MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun x ↦ (VectorField.mlieBracket 𝓘(ℂ, E) X Y x : TangentBundle 𝓘(ℂ, E) M)) U := by
  have : IsManifold 𝓘(ℂ, E) ((2 : ℕ∞) + 1 : ℕ∞ω) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ, E) (minSmoothness ℂ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hXc : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E).tangent (2 : ℕ∞)
      (fun x ↦ (X x : TangentBundle 𝓘(ℂ, E) M)) U := hX.contMDiffOn hU
  have hYc : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E).tangent (2 : ℕ∞)
      (fun x ↦ (Y x : TangentBundle 𝓘(ℂ, E) M)) U := hY.contMDiffOn hU
  intro x hx
  have hXat : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent (2 : ℕ∞)
      (fun y ↦ (X y : TangentBundle 𝓘(ℂ, E) M)) x := hXc.contMDiffAt (hU.mem_nhds hx)
  have hYat : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent (2 : ℕ∞)
      (fun y ↦ (Y y : TangentBundle 𝓘(ℂ, E) M)) x := hYc.contMDiffAt (hU.mem_nhds hx)
  have hbr : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent (1 : ℕ∞)
      (fun y ↦ (VectorField.mlieBracket 𝓘(ℂ, E) X Y y : TangentBundle 𝓘(ℂ, E) M)) x :=
    hXat.mlieBracket_vectorField hYat (by simp; norm_num)
  exact (hbr.mdifferentiableAt (by simp)).mdifferentiableWithinAt

/-- **Corollary 2.1 (complex manifold, skew-symmetry)**: $[X, Y] = -[Y, X]$ for vector fields on a
complex manifold $M$. -/
theorem mlieBracket_skew (X Y : (x : M) → TangentSpace 𝓘(ℂ, E) x) :
    VectorField.mlieBracket 𝓘(ℂ, E) X Y = -VectorField.mlieBracket 𝓘(ℂ, E) Y X :=
  VectorField.mlieBracket_swap

/-- **Corollary 2.1 (complex manifold, operator commutator)**: On an open domain $U \subseteq M$ of
a finite-dimensional complex manifold, for holomorphic vector fields $X, Y$ and a holomorphic
function $f$ on $U$, $L_{[X, Y]} f = L_X (L_Y f) - L_Y (L_X f)$ pointwise on $U$. -/
theorem mholoLieDeriv_mlieBracket [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E]
    {U : Set M} (hU : IsOpen U) {X Y : (x : M) → TangentSpace 𝓘(ℂ, E) x} {f : M → ℂ}
    (hX : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E).tangent (fun x ↦ (X x : TangentBundle 𝓘(ℂ, E) M)) U)
    (hY : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E).tangent (fun x ↦ (Y x : TangentBundle 𝓘(ℂ, E) M)) U)
    (hf : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f U) {x : M} (hx : x ∈ U) :
    mholoLieDeriv (E := E) (VectorField.mlieBracket 𝓘(ℂ, E) X Y) f x =
      (mholoLieDeriv (E := E) X ∘ mholoLieDeriv (E := E) Y) f x -
        (mholoLieDeriv (E := E) Y ∘ mholoLieDeriv (E := E) X) f x := by
  have : IsManifold 𝓘(ℂ, E) (minSmoothness ℂ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hfc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f x :=
    (hf.contMDiffOn hU).contMDiffAt (hU.mem_nhds hx)
  have hXat : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (X y : TangentBundle 𝓘(ℂ, E) M)) x := hX.mdifferentiableAt (hU.mem_nhds hx)
  have hYat : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (Y y : TangentBundle 𝓘(ℂ, E) M)) x := hY.mdifferentiableAt (hU.mem_nhds hx)
  simp only [Function.comp_apply, mholoLieDeriv_apply, mholoLieDeriv_def]
  exact mvfderiv_mlieBracket (I := 𝓘(ℂ, E)) (n := ω) hfc (by simp) hXat hYat

end ComplexManifoldVectorFields

end Papers.arxiv_2307_12739
