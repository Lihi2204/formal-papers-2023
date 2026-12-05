/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mehraj Ahmad Lone and Prince Majeed, "Warped product Quasi Bi-slant Submanifolds of Kaehler
Manifolds", arXiv:2309.07603 (staged 2023-09-14), https://arxiv.org/abs/2309.07603. Original
paper copyright (c) 2023 Mehraj Ahmad Lone and Prince Majeed, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4 (including statement corrections and explicit
counterexamples documented in README.md#formalization-notes); no endorsement by the original authors
is implied. See
Papers/arxiv_2309_07603/README.md. -/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2309_07603.Preliminaries

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Standard Complex Euclidean Space and Submanifold Classifications

Standard Kähler structure on `\mathbb{R}^{2n} \cong \mathbb{C}^n` and the submanifold classes
(1)–(6) and Definition 2.1 from Section 2 of *Warped product Quasi Bi-slant Submanifolds of Kaehler
Manifolds* (`arXiv:2309.07603`, staged 2023-09-14):

1. Canonical Kähler structure `stdComplexStructure` on `\mathbb{R}^{2n} \cong \mathbb{C}^n`.
2. Orthogonal complementary tangent distributions `IsOrthogonalCompl`.
3. Slant, pointwise slant, invariant, anti-invariant, semi-invariant, semi-slant, hemi-slant, and
   pointwise bi-slant submanifolds (classes (1)–(6) and Definition 2.1), together with Euclidean
   angle characterizations.

## Main declarations

* `Papers.arxiv_2309_07603.stdComplexLinearMap`, `Papers.arxiv_2309_07603.stdComplexStructure`,
  `Papers.arxiv_2309_07603.isKahlerStructure_stdComplexStructure`: canonical Kähler structure on
  `\mathbb{R}^{2n}`.
* `Papers.arxiv_2309_07603.IsOrthogonalCompl`: orthogonal complementary distributions.
* `Papers.arxiv_2309_07603.IsSlantDistribution`,
  `Papers.arxiv_2309_07603.isSlantDistribution_iff_angle`,
  `Papers.arxiv_2309_07603.IsPointwiseSlantDistribution`,
  `Papers.arxiv_2309_07603.IsSlantSubmanifold`,
  `Papers.arxiv_2309_07603.IsProperSlantSubmanifold`,
  `Papers.arxiv_2309_07603.IsInvariantSubmanifold`,
  `Papers.arxiv_2309_07603.IsAntiInvariantSubmanifold`,
  `Papers.arxiv_2309_07603.IsSemiInvariantSubmanifold`,
  `Papers.arxiv_2309_07603.IsSemiSlantSubmanifold`,
  `Papers.arxiv_2309_07603.IsHemiSlantSubmanifold`,
  `Papers.arxiv_2309_07603.IsBiSlantSubmanifold`,
  `Papers.arxiv_2309_07603.IsProperBiSlantSubmanifold`: submanifold classes (1)–(6) and
  Definition 2.1.

## Source correspondence

* `quasi_bislant.tex`, Section 2 (classes (1)–(6), Definition 2.1)
  and Section 7 (`J(\partial/\partial x_i) = \partial/\partial y_i`,
  `J(\partial/\partial y_j) = -\partial/\partial x_j`).

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti
open PaperLib.Geometry.Riemannian TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2309_07603

/-! ### 1. Standard Kähler structure on `\mathbb{R}^{2n} \cong \mathbb{C}^n` -/

section StandardComplexEuclidean

/-- The canonical complex-structure linear endomorphism `J` on `\mathbb{R}^{2n}` sending
`∂/∂x_i ↦ ∂/∂y_i` and `∂/∂y_i ↦ -∂/∂x_i` in coordinates `(x_1, y_1, …, x_n, y_n)`. -/
@[expose] def stdComplexLinearMap (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin (2 * n) ↦
        if hi : i.1 % 2 = 0 then -v ⟨i.1 + 1, by omega⟩ else v ⟨i.1 - 1, by omega⟩
      map_add' := fun u v ↦ by
        ext i
        simp only [PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c u ↦ by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

/-- Coordinate evaluation of `stdComplexLinearMap n`. -/
@[simp]
theorem stdComplexLinearMap_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n)))
    (i : Fin (2 * n)) :
    stdComplexLinearMap n v i =
      if hi : i.1 % 2 = 0 then -v ⟨i.1 + 1, by omega⟩ else v ⟨i.1 - 1, by omega⟩ := rfl

/-- Applying `stdComplexLinearMap n` twice negates the vector. -/
@[simp]
theorem stdComplexLinearMap_sq (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n))) :
    stdComplexLinearMap n (stdComplexLinearMap n v) = -v := by
  ext i
  simp only [stdComplexLinearMap_apply, PiLp.neg_apply]
  split_ifs with h1 h2 h3
  · omega
  · exact congrArg (fun x ↦ -v.ofLp x) (Fin.ext (Nat.add_sub_cancel i.1 1))
  · have hi0 : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h ↦ h1 (by simp [h])
    exact congrArg (fun x ↦ -v.ofLp x) (Fin.ext (Nat.sub_add_cancel hi0))
  · omega

/-- `stdComplexLinearMap n` preserves the standard Euclidean inner product. -/
@[simp]
theorem inner_stdComplexLinearMap (n : ℕ) (u v : EuclideanSpace ℝ (Fin (2 * n))) :
    inner ℝ (stdComplexLinearMap n u) (stdComplexLinearMap n v) = inner ℝ u v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, stdComplexLinearMap_apply]
  have hsplit : ∀ (f : Fin (2 * n) → ℝ),
      ∑ i : Fin (2 * n), f i =
        ∑ k : Fin n, (f ⟨2 * k.1, by omega⟩ + f ⟨2 * k.1 + 1, by omega⟩) := by
    intro f
    have hinj : Function.Injective (fun p : Fin n × Fin 2 ↦
        (⟨2 * p.1.1 + p.2.1, by omega⟩ : Fin (2 * n))) := by
      rintro ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ h
      simp only [Fin.ext_iff] at h
      have h1 : k₁ = k₂ := Fin.ext (by omega)
      have h2 : r₁ = r₂ := Fin.ext (by omega)
      exact Prod.ext h1 h2
    have hsurj : Function.Surjective (fun p : Fin n × Fin 2 ↦
        (⟨2 * p.1.1 + p.2.1, by omega⟩ : Fin (2 * n))) := by
      intro i
      refine ⟨(⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩), Fin.ext ?_⟩
      dsimp only
      omega
    have heq := Fintype.sum_equiv (Equiv.ofBijective _ ⟨hinj, hsurj⟩)
      (fun p ↦ f ⟨2 * p.1.1 + p.2.1, by omega⟩) f fun _ ↦ rfl
    rw [← heq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp
  rw [hsplit, hsplit]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h0 : (2 * k.1) % 2 = 0 := by omega
  have h1 : (2 * k.1 + 1) % 2 ≠ 0 := by omega
  simp only [h0, ↓reduceDIte, h1, Nat.add_sub_cancel]
  ring

/-- The canonical smooth almost complex structure `J` on `\mathbb{R}^{2n} \cong \mathbb{C}^n`. -/
def stdComplexStructure (n : ℕ) :
    TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n)))
      (EuclideanSpace ℝ (Fin (2 * n))) :=
  TauCeti.SmoothAlmostComplexStructure.const (stdComplexLinearMap n) (stdComplexLinearMap_sq n)

/-- Evaluation of `stdComplexStructure n`. -/
@[simp]
theorem stdComplexStructure_apply (n : ℕ) (x v : EuclideanSpace ℝ (Fin (2 * n))) :
    stdComplexStructure n x v = stdComplexLinearMap n v :=
  TauCeti.SmoothAlmostComplexStructure.const_apply
    (stdComplexLinearMap n) (stdComplexLinearMap_sq n) x v

/-- The standard Euclidean metric and `stdComplexStructure n` form a Riemannian-Hermitian
manifold. -/
theorem isRiemannianHermitian_stdComplexStructure (n : ℕ) :
    (stdComplexStructure n).IsRiemannianHermitian := fun x u v ↦ by
  have hx : (stdComplexStructure n).toEndomorphism x = stdComplexLinearMap n :=
    TauCeti.SmoothAlmostComplexStructure.const_toEndomorphism_apply _ _ x
  dsimp only
  rw [hx]
  exact inner_stdComplexLinearMap n u v

/-- The standard Euclidean space `(\mathbb{R}^{2n}, J)` is a Kähler manifold. -/
theorem isKahlerStructure_stdComplexStructure (n : ℕ) :
    (stdComplexStructure n).IsKahlerStructure := by
  refine ⟨isRiemannianHermitian_stdComplexStructure n, fun x u v ↦ ?_⟩
  let V : Π y : EuclideanSpace ℝ (Fin (2 * n)),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n))) y :=
    FiberBundle.extend (EuclideanSpace ℝ (Fin (2 * n))) v
  have hV : MDiffAt (T% V) x :=
    FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n))) _ v
  have hJm := (stdComplexStructure n).toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hhom := CovariantDerivative.hom_apply (leviCivitaConnection _ _)
    (leviCivitaConnection _ _) hJm hV u
  have hVx : V x = v := FiberBundle.extend_apply_self _ v
  rw [hVx] at hhom
  rw [hhom]
  let V' : EuclideanSpace ℝ (Fin (2 * n)) → EuclideanSpace ℝ (Fin (2 * n)) := V
  have hV_diff : DifferentiableAt ℝ V' x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hV
  have hJV_diff : DifferentiableAt ℝ (fun y ↦ stdComplexLinearMap n (V' y)) x :=
    (stdComplexLinearMap n).differentiableAt.comp x hV_diff
  have hJeq : (fun y ↦ (stdComplexStructure n).toEndomorphism y (V y)) =
      fun y ↦ stdComplexLinearMap n (V' y) := funext fun y ↦ by
    have hy : (stdComplexStructure n).toEndomorphism y = stdComplexLinearMap n :=
      TauCeti.SmoothAlmostComplexStructure.const_toEndomorphism_apply
        (stdComplexLinearMap n) (stdComplexLinearMap_sq n) y
    rw [hy]
    rfl
  have h1 : leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n)))
      (EuclideanSpace ℝ (Fin (2 * n))) (fun y ↦ (stdComplexStructure n).toEndomorphism y (V y))
      x u = stdComplexLinearMap n (fderiv ℝ V' x u) := by
    rw [hJeq]
    let u' : EuclideanSpace ℝ (Fin (2 * n)) := u
    have hlc := leviCivitaConnection_eq_fderiv_model_space
      (F := EuclideanSpace ℝ (Fin (2 * n))) (V := fun y ↦ stdComplexLinearMap n (V' y))
      (x := x) hJV_diff u'
    have hderiv : fderiv ℝ (fun y ↦ stdComplexLinearMap n (V' y)) x =
        (stdComplexLinearMap n).comp (fderiv ℝ V' x) :=
      ((stdComplexLinearMap n).hasFDerivAt.comp x hV_diff.hasFDerivAt).fderiv
    change (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n)))
      (EuclideanSpace ℝ (Fin (2 * n))) (fun y ↦ stdComplexLinearMap n (V' y)) x) u' = _ at hlc
    rw [hlc]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 * n)) ↦ L u') hderiv
  have h2 : leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n)))
      (EuclideanSpace ℝ (Fin (2 * n))) V x u = fderiv ℝ V' x u :=
    leviCivitaConnection_eq_fderiv_model_space hV_diff u
  have hJx : (stdComplexStructure n).toEndomorphism x = stdComplexLinearMap n :=
    TauCeti.SmoothAlmostComplexStructure.const_toEndomorphism_apply _ _ x
  rw [h1, h2, hJx]
  exact sub_self _

end StandardComplexEuclidean

/-! ### 2. Submanifold classes (1)–(6) and Definition 2.1 -/

section SubmanifoldClasses

section OrthCompl
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Orthogonal complementarity of two tangent distributions `D₁` and `D₂` on `M`: fiberwise
`D₁ x ⊔ D₂ x = ⊤` and `D₁ x ⊥ D₂ x`. -/
def IsOrthogonalCompl (D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)) : Prop :=
  ∀ x : M, D₁ x ⊔ D₂ x = ⊤ ∧ ∀ u ∈ D₁ x, ∀ v ∈ D₂ x, inner ℝ u v = 0

@[simp, grind =]
theorem isOrthogonalCompl_iff {D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)} :
    IsOrthogonalCompl I D₁ D₂ ↔
      ∀ x : M, D₁ x ⊔ D₂ x = ⊤ ∧ ∀ u ∈ D₁ x, ∀ v ∈ D₂ x, inner ℝ u v = 0 := Iff.rfl

/-- Orthogonal projections onto complementary orthogonal distributions sum to the identity. -/
theorem IsOrthogonalCompl.starProjection_add_starProjection [FiniteDimensional ℝ E]
    {D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)} (h : IsOrthogonalCompl I D₁ D₂)
    (x : M) (v : TangentSpace I x) :
    (D₁ x).starProjection v + (D₂ x).starProjection v = v := by
  have horth : v - (D₁ x).starProjection v ∈ D₂ x := by
    have hvmem : v - (D₁ x).starProjection v ∈ (⊤ : Submodule ℝ (TangentSpace I x)) :=
      Submodule.mem_top
    rw [← (h x).1, Submodule.mem_sup] at hvmem
    obtain ⟨a, ha, b, hb, hab⟩ := hvmem
    have ha0 : inner ℝ a a = 0 := by
      have horth1 : inner ℝ a (v - (D₁ x).starProjection v) = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' (D₁ x) _).mp
          (Submodule.sub_starProjection_mem_orthogonal v) a ha
      have h12 : inner ℝ a b = 0 := (h x).2 a ha b hb
      rw [← hab, inner_add_right, h12, add_zero] at horth1
      exact horth1
    have ha_eq : a = 0 := inner_self_eq_zero.mp ha0
    rw [ha_eq, zero_add] at hab
    simpa [← hab] using hb
  have hproj2 : (D₂ x).starProjection v = v - (D₁ x).starProjection v :=
    Submodule.eq_starProjection_of_mem_orthogonal horth (by
      rw [sub_sub_cancel]
      exact (Submodule.mem_orthogonal' _ _).mpr fun w hw ↦
        (h x).2 _ (Submodule.starProjection_apply_mem _ _) w hw)
  rw [hproj2, add_sub_cancel]

/-- On an orthogonal complementary pair `D₁, D₂`, `(D₁ x).starProjection` kills `D₂ x`. -/
theorem IsOrthogonalCompl.starProjection_eq_zero_of_mem_right [FiniteDimensional ℝ E]
    {D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)} (h : IsOrthogonalCompl I D₁ D₂)
    {x : M} {v : TangentSpace I x} (hv : v ∈ D₂ x) :
    (D₁ x).starProjection v = 0 :=
  Submodule.eq_starProjection_of_mem_orthogonal (zero_mem (D₁ x)) (by
    rw [sub_zero]
    refine (Submodule.mem_orthogonal' _ _).mpr fun w hw ↦ ?_
    rw [real_inner_comm]
    exact (h x).2 w hw v hv)

end OrthCompl

section DistributionClasses

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

variable (I I') in
/-- A distribution `D` on `M` is **invariant** (`J`-invariant) if `J(dφ_x(D_x)) ⊆ dφ_x(D_x)` at
every point `x ∈ M`. -/
def IsInvariantDistribution (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) : Prop :=
  ∀ x : M, ∀ v ∈ D x,
    J (φ x) (mfderiv I I' φ x v) ∈ Submodule.map (mfderiv I I' φ x).toLinearMap (D x)

@[simp, grind =]
theorem isInvariantDistribution_iff {φ : M → N} {J : TauCeti.SmoothAlmostComplexStructure I' N}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} :
    IsInvariantDistribution I I' φ J D ↔
      ∀ x : M, ∀ v ∈ D x,
        J (φ x) (mfderiv I I' φ x v) ∈ Submodule.map (mfderiv I I' φ x).toLinearMap (D x) :=
  Iff.rfl

/-- For an invariant distribution along an immersion, `J(dφ_x(D_x)) = dφ_x(D_x)`. -/
theorem IsInvariantDistribution.map_J_eq {φ : M → N}
    {J : TauCeti.SmoothAlmostComplexStructure I' N}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hD : IsInvariantDistribution I I' φ J D) (x : M) :
    Submodule.map (J.toEndomorphism (φ x)).toLinearMap
        (Submodule.map (mfderiv I I' φ x).toLinearMap (D x)) =
      Submodule.map (mfderiv I I' φ x).toLinearMap (D x) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact hD x v hv
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hJw⟩ := hD x v hv
    refine ⟨mfderiv I I' φ x (-w), ⟨-w, (D x).neg_mem hw, rfl⟩, ?_⟩
    change (J.toEndomorphism (φ x)) ((mfderiv I I' φ x) (-w)) = mfderiv I I' φ x v
    rw [map_neg, ContinuousLinearMap.map_neg]
    change -(J (φ x) ((mfderiv I I' φ x).toLinearMap w)) = mfderiv I I' φ x v
    rw [hJw, J.apply_apply, neg_neg]

variable (I I') in
/-- **(2) Invariant (holomorphic / complex) submanifold**: `J(dφ_x(T_x M)) ⊆ dφ_x(T_x M)` at every
`x ∈ M`. -/
def IsInvariantSubmanifold (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N) : Prop :=
  IsInvariantDistribution I I' φ J (fun _ ↦ ⊤)

/-- Characterization of an invariant submanifold as `J(range dφ_x) ⊆ range dφ_x`. -/
theorem isInvariantSubmanifold_iff_map_subset {φ : M → N}
    {J : TauCeti.SmoothAlmostComplexStructure I' N} :
    IsInvariantSubmanifold I I' φ J ↔
      ∀ x : M, ∀ v : TangentSpace I x,
        J (φ x) (mfderiv I I' φ x v) ∈ LinearMap.range (mfderiv I I' φ x).toLinearMap := by
  simp only [IsInvariantSubmanifold, IsInvariantDistribution, Submodule.map_top,
    Submodule.mem_top, forall_const]

variable [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]

variable (I I') in
/-- A distribution `D` on `M` is **anti-invariant** (totally real) if `J(dφ_x(D_x)) ⊥ dφ_x(T_x M)`
at every point `x ∈ M`, i.e., `J(dφ_x(D_x)) ⊆ (dφ_x(T_x M))^\perp`. -/
def IsAntiInvariantDistribution (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) : Prop :=
  ∀ x : M, ∀ v ∈ D x,
    J (φ x) (mfderiv I I' φ x v) ∈ (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ

@[simp, grind =]
theorem isAntiInvariantDistribution_iff {φ : M → N}
    {J : TauCeti.SmoothAlmostComplexStructure I' N}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} :
    IsAntiInvariantDistribution I I' φ J D ↔
      ∀ x : M, ∀ v ∈ D x,
        J (φ x) (mfderiv I I' φ x v) ∈ (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ :=
  Iff.rfl

variable (I I') in
/-- **(3) Anti-invariant (totally real) submanifold**: `J(dφ_x(T_x M)) ⊆ (dφ_x(T_x M))^\perp` at
every `x ∈ M`. -/
def IsAntiInvariantSubmanifold (φ : M → N)
    (J : TauCeti.SmoothAlmostComplexStructure I' N) : Prop :=
  IsAntiInvariantDistribution I I' φ J (fun _ ↦ ⊤)

variable (I I') in
/-- **(4) Semi-invariant submanifold**: `TM = D ⊕ D^\perp` orthogonally with `D` invariant and
`D^\perp` anti-invariant. -/
def IsSemiInvariantSubmanifold [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N) : Prop :=
  ∃ (D Dperp : ∀ x : M, Submodule ℝ (TangentSpace I x)),
    IsOrthogonalCompl I D Dperp ∧
    IsInvariantDistribution I I' φ J D ∧
    IsAntiInvariantDistribution I I' φ J Dperp

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Along an isometric immersion `φ`, `D` is invariant iff `φ_x(D_x) ⊆ D_x` and `ω_x(D_x) = 0`. -/
theorem isInvariantDistribution_iff_tan_nor
    {r : ℕ∞ω} {φ : M → N} (hφ : IsIsometricImmersion I I' r φ)
    {J : TauCeti.SmoothAlmostComplexStructure I' N}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} :
    IsInvariantDistribution I I' φ J D ↔
      ∀ x : M, ∀ v ∈ D x,
        tanAlmostComplex I I' φ J x v ∈ D x ∧ norAlmostComplex I I' φ J x v = 0 := by
  constructor
  · intro hD x v hv
    obtain ⟨w, hw, hJw⟩ := hD x v hv
    have htan : tanAlmostComplex I I' φ J x v = w := by
      have hadj := congrArg (mfderiv I I' φ x).adjoint hJw
      dsimp only [ContinuousLinearMap.coe_coe] at hadj
      rw [mfderiv_adjoint_mfderiv hφ] at hadj
      rw [tanAlmostComplex_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      exact hadj.symm
    have hnor : norAlmostComplex I I' φ J x v = 0 := by
      rw [norAlmostComplex_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      change (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ.starProjection
        (J (φ x) (mfderiv I I' φ x v)) = 0
      rw [← hJw]
      exact Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ _)
    exact ⟨htan ▸ hw, hnor⟩
  · intro h x v hv
    obtain ⟨ht, hn⟩ := h x v hv
    refine ⟨tanAlmostComplex I I' φ J x v, ht, ?_⟩
    have hdec := mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x v
    rw [hn, add_zero] at hdec
    exact hdec

/-- Along an isometric immersion `φ`, `D` is anti-invariant iff `φ_x v = 0` for all `v ∈ D_x`. -/
theorem isAntiInvariantDistribution_iff_tan_eq_zero {φ : M → N}
    {J : TauCeti.SmoothAlmostComplexStructure I' N}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} :
    IsAntiInvariantDistribution I I' φ J D ↔
      ∀ x : M, ∀ v ∈ D x, tanAlmostComplex I I' φ J x v = 0 := by
  constructor
  · intro h x v hv
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_tanAlmostComplex_eq_inner_J, inner_zero_left]
    exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ w) (h x v hv)
  · intro h x v hv
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    rw [real_inner_comm]
    change inner ℝ (J (φ x) (mfderiv I I' φ x v)) (mfderiv I I' φ x w) = 0
    rw [← inner_tanAlmostComplex_eq_inner_J, h x v hv, inner_zero_left]

/-- Characterization of an anti-invariant submanifold as `φ_x = 0`. -/
theorem isAntiInvariantSubmanifold_iff_tan_eq_zero {φ : M → N}
    {J : TauCeti.SmoothAlmostComplexStructure I' N} :
    IsAntiInvariantSubmanifold I I' φ J ↔
      ∀ x : M, tanAlmostComplex I I' φ J x = 0 := by
  rw [IsAntiInvariantSubmanifold, isAntiInvariantDistribution_iff_tan_eq_zero]
  exact ⟨fun h x ↦ ContinuousLinearMap.ext fun v ↦ h x v Submodule.mem_top,
    fun h x v _ ↦ by simp [h x]⟩

variable (I I') in
/-- A distribution `D` on `M` is **pointwise slant** with slant function `θ : M → [0, π/2]` if at
every `x ∈ M`, the orthogonal projection of `φ_x v` onto `D_x` has norm `cos(θ x) * ‖v‖` for all
`v ∈ D_x`. -/
def IsPointwiseSlantDistribution (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) [∀ x, (D x).HasOrthogonalProjection]
    (θ : M → ℝ) : Prop :=
  (∀ x : M, θ x ∈ Set.Icc 0 (Real.pi / 2)) ∧
    ∀ x : M, ∀ v ∈ D x,
      ‖(D x).starProjection (tanAlmostComplex I I' φ J x v)‖ = Real.cos (θ x) * ‖v‖

@[simp, grind =]
theorem isPointwiseSlantDistribution_iff {φ : M → N}
    {J : TauCeti.SmoothAlmostComplexStructure I' N}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} [∀ x, (D x).HasOrthogonalProjection]
    {θ : M → ℝ} :
    IsPointwiseSlantDistribution I I' φ J D θ ↔
      (∀ x : M, θ x ∈ Set.Icc 0 (Real.pi / 2)) ∧
        ∀ x : M, ∀ v ∈ D x,
          ‖(D x).starProjection (tanAlmostComplex I I' φ J x v)‖ = Real.cos (θ x) * ‖v‖ :=
  Iff.rfl

variable (I I') in
/-- A distribution `D` on `M` is **slant** with constant slant angle `θ ∈ [0, π/2]` if
`IsPointwiseSlantDistribution` holds with the constant function `fun _ ↦ θ`. -/
def IsSlantDistribution (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) [∀ x, (D x).HasOrthogonalProjection]
    (θ : ℝ) : Prop :=
  θ ∈ Set.Icc 0 (Real.pi / 2) ∧
    ∀ x : M, ∀ v ∈ D x,
      ‖(D x).starProjection (tanAlmostComplex I I' φ J x v)‖ = Real.cos θ * ‖v‖

@[simp, grind =]
theorem isSlantDistribution_iff {φ : M → N} {J : TauCeti.SmoothAlmostComplexStructure I' N}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} [∀ x, (D x).HasOrthogonalProjection]
    {θ : ℝ} :
    IsSlantDistribution I I' φ J D θ ↔
      θ ∈ Set.Icc 0 (Real.pi / 2) ∧
        ∀ x : M, ∀ v ∈ D x,
          ‖(D x).starProjection (tanAlmostComplex I I' φ J x v)‖ = Real.cos θ * ‖v‖ :=
  Iff.rfl

/-- Constant slantness is pointwise slantness with a constant slant function. -/
theorem isSlantDistribution_iff_pointwise {φ : M → N}
    {J : TauCeti.SmoothAlmostComplexStructure I' N}
    [Nonempty M] {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    [∀ x, (D x).HasOrthogonalProjection] {θ : ℝ} :
    IsSlantDistribution I I' φ J D θ ↔
      IsPointwiseSlantDistribution I I' φ J D (fun _ ↦ θ) :=
  ⟨fun h ↦ ⟨fun _ ↦ h.1, h.2⟩, fun h ↦ ⟨h.1 (Classical.arbitrary M), h.2⟩⟩

private lemma mfderiv_starProjection_eq_starProjection_J {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I I' r φ) (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M)
    (v : TangentSpace I x) (S : Submodule ℝ (TangentSpace I x)) :
    mfderiv I I' φ x (S.starProjection (tanAlmostComplex I I' φ J x v)) =
      (Submodule.map (mfderiv I I' φ x).toLinearMap S).starProjection
        (J (φ x) (mfderiv I I' φ x v)) := by
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.mem_map.mpr ⟨S.starProjection (tanAlmostComplex I I' φ J x v),
      Submodule.starProjection_apply_mem _ _, rfl⟩) ?_).symm
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨w, hw, rfl⟩
  dsimp only [ContinuousLinearMap.coe_coe]
  rw [inner_sub_right]
  have h1 : inner ℝ (mfderiv I I' φ x w) (J (φ x) (mfderiv I I' φ x v)) =
      inner ℝ w (tanAlmostComplex I I' φ J x v) := by
    rw [real_inner_comm, ← inner_tanAlmostComplex_eq_inner_J, real_inner_comm]
  have h2 : inner ℝ (mfderiv I I' φ x w)
      (mfderiv I I' φ x (S.starProjection (tanAlmostComplex I I' φ J x v))) =
      inner ℝ w (S.starProjection (tanAlmostComplex I I' φ J x v)) := hφ.inner_mfderiv x _ _
  have h3 : inner ℝ w (S.starProjection (tanAlmostComplex I I' φ J x v)) =
      inner ℝ w (tanAlmostComplex I I' φ J x v) := by
    calc inner ℝ w (S.starProjection (tanAlmostComplex I I' φ J x v))
        = inner ℝ (S.starProjection w) (tanAlmostComplex I I' φ J x v) := by
          rw [real_inner_comm, Submodule.inner_starProjection_left_eq_right, real_inner_comm]
      _ = inner ℝ w (tanAlmostComplex I I' φ J x v) := by
          rw [Submodule.starProjection_eq_self_iff.mpr hw]
  rw [h1, h2, h3, sub_self]

private lemma eq_pi_div_two_of_cos_eq_zero_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) (hcos : Real.cos θ = 0) :
    θ = Real.pi / 2 :=
  Real.injOn_cos ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (hcos.trans Real.cos_pi_div_two.symm)

private lemma inner_self_starProjection {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : Submodule ℝ V) [K.HasOrthogonalProjection] (w : V) :
    inner ℝ w (K.starProjection w) = ‖K.starProjection w‖ ^ 2 := by
  have h1 : inner ℝ (K.starProjection (K.starProjection w)) w =
      inner ℝ (K.starProjection w) (K.starProjection w) :=
    Submodule.inner_starProjection_left_eq_right K (K.starProjection w) w
  rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K w),
    real_inner_comm] at h1
  exact h1.trans (real_inner_self_eq_norm_sq _)

/-- **Angle characterization of pointwise slantness**: `θ(x) ∈ [0, π/2]` is the pointwise slant
function of `D` iff for every `x` and every nonzero `v ∈ D_x`, the Euclidean angle between
`J(dφ_x v)` and its orthogonal projection onto `dφ_x(D_x)` equals `θ(x)`. -/
theorem isPointwiseSlantDistribution_iff_angle {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I I' r φ) {J : TauCeti.SmoothAlmostComplexStructure I' N}
    (hJ : J.IsRiemannianHermitian) {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {θ : M → ℝ} :
    IsPointwiseSlantDistribution I I' φ J D θ ↔
      (∀ x : M, θ x ∈ Set.Icc 0 (Real.pi / 2)) ∧
        ∀ x : M, ∀ v ∈ D x, v ≠ 0 →
          InnerProductGeometry.angle (J (φ x) (mfderiv I I' φ x v))
            ((Submodule.map (mfderiv I I' φ x).toLinearMap (D x)).starProjection
              (J (φ x) (mfderiv I I' φ x v))) = θ x := by
  refine and_congr_right fun hIcc ↦ ⟨fun h x v hv hv0 ↦ ?_, fun h x v hv ↦ ?_⟩
  · let K : Submodule ℝ (TangentSpace I' (φ x)) :=
      Submodule.map (mfderiv I I' φ x).toLinearMap (D x)
    let w := J (φ x) (mfderiv I I' φ x v)
    let p := K.starProjection w
    have hp_eq : p = mfderiv I I' φ x ((D x).starProjection (tanAlmostComplex I I' φ J x v)) :=
      (mfderiv_starProjection_eq_starProjection_J hφ J x v (D x)).symm
    have hnorm_p : ‖p‖ = Real.cos (θ x) * ‖v‖ := by
      rw [hp_eq, hφ.norm_mfderiv]
      exact h x v hv
    have hnorm_w : ‖w‖ = ‖v‖ := by
      rw [hJ.norm_apply, hφ.norm_mfderiv]
    by_cases hp0 : p = 0
    · change InnerProductGeometry.angle w p = θ x
      rw [hp0, InnerProductGeometry.angle_zero_right]
      rw [hp0, norm_zero] at hnorm_p
      have hcos0 : Real.cos (θ x) = 0 :=
        (mul_eq_zero.mp hnorm_p.symm).resolve_right (norm_ne_zero_iff.mpr hv0)
      exact (eq_pi_div_two_of_cos_eq_zero_of_mem_Icc (hIcc x) hcos0).symm
    · have hinner : inner ℝ w p = ‖p‖ ^ 2 := inner_self_starProjection K w
      have hcos_eq : Real.cos (InnerProductGeometry.angle w p) = Real.cos (θ x) := by
        rw [InnerProductGeometry.cos_angle, hinner, hnorm_w, hnorm_p, sq]
        have hv_pos : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
        have hp_pos : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp0
        rw [hnorm_p] at hp_pos
        field_simp [hv_pos, hp_pos]
      have hle1 : InnerProductGeometry.angle w p ∈ Set.Icc 0 Real.pi :=
        ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      have hle2 : θ x ∈ Set.Icc 0 Real.pi :=
        ⟨(hIcc x).1, (hIcc x).2.trans (by linarith [Real.pi_pos])⟩
      exact Real.injOn_cos hle1 hle2 hcos_eq
  · by_cases hv0 : v = 0
    · subst hv0; simp
    · let K : Submodule ℝ (TangentSpace I' (φ x)) :=
        Submodule.map (mfderiv I I' φ x).toLinearMap (D x)
      let w := J (φ x) (mfderiv I I' φ x v)
      let p := K.starProjection w
      have hp_eq : p = mfderiv I I' φ x ((D x).starProjection (tanAlmostComplex I I' φ J x v)) :=
        (mfderiv_starProjection_eq_starProjection_J hφ J x v (D x)).symm
      have hnorm_p : ‖(D x).starProjection (tanAlmostComplex I I' φ J x v)‖ = ‖p‖ := by
        rw [hp_eq, hφ.norm_mfderiv]
      have hnorm_w : ‖w‖ = ‖v‖ := by
        rw [hJ.norm_apply, hφ.norm_mfderiv]
      have hang := h x v hv hv0
      change InnerProductGeometry.angle w p = θ x at hang
      by_cases hp0 : p = 0
      · rw [hp0, InnerProductGeometry.angle_zero_right] at hang
        rw [hnorm_p, hp0, norm_zero, ← hang, Real.cos_pi_div_two, zero_mul]
      · have hinner : inner ℝ w p = ‖p‖ ^ 2 := inner_self_starProjection K w
        have hcos := congrArg Real.cos hang
        rw [InnerProductGeometry.cos_angle, hinner, hnorm_w, sq] at hcos
        have hp_pos : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp0
        have hv_pos : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
        rw [hnorm_p]
        field_simp [hp_pos, hv_pos] at hcos ⊢
        linarith

/-- **Angle characterization of slant distributions**. -/
theorem isSlantDistribution_iff_angle {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I I' r φ) {J : TauCeti.SmoothAlmostComplexStructure I' N}
    (hJ : J.IsRiemannianHermitian) {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {θ : ℝ} :
    IsSlantDistribution I I' φ J D θ ↔
      θ ∈ Set.Icc 0 (Real.pi / 2) ∧
        ∀ x : M, ∀ v ∈ D x, v ≠ 0 →
          InnerProductGeometry.angle (J (φ x) (mfderiv I I' φ x v))
            ((Submodule.map (mfderiv I I' φ x).toLinearMap (D x)).starProjection
              (J (φ x) (mfderiv I I' φ x v))) = θ :=
  and_congr_right fun hIcc ↦ by
    have heq := isPointwiseSlantDistribution_iff_angle hφ hJ (D := D) (θ := fun _ ↦ θ)
    simp only [isPointwiseSlantDistribution_iff] at heq
    exact ⟨fun h x v hv hv0 ↦ (heq.mp ⟨fun _ ↦ hIcc, h⟩).2 x v hv hv0,
      fun h x v hv ↦ (heq.mpr ⟨fun _ ↦ hIcc, h⟩).2 x v hv⟩

variable (I I') in
/-- **(1) Slant submanifold**: the angle between `J(dφ_x v)` and `dφ_x(T_x M)` is a constant
`θ ∈ [0, π/2]` independent of `x ∈ M` and nonzero `v ∈ T_x M`. -/
def IsSlantSubmanifold (φ : M → N)
    (J : TauCeti.SmoothAlmostComplexStructure I' N) (θ : ℝ) : Prop :=
  IsSlantDistribution I I' φ J (fun _ ↦ ⊤) θ

@[simp, grind =]
theorem isSlantSubmanifold_iff {φ : M → N}
    {J : TauCeti.SmoothAlmostComplexStructure I' N} {θ : ℝ} :
    IsSlantSubmanifold I I' φ J θ ↔
      θ ∈ Set.Icc 0 (Real.pi / 2) ∧
        ∀ x : M, ∀ v : TangentSpace I x, ‖tanAlmostComplex I I' φ J x v‖ = Real.cos θ * ‖v‖ :=
  and_congr_right fun _ ↦
    ⟨fun h x v ↦ by simpa [Submodule.starProjection_top] using h x v Submodule.mem_top,
      fun h x v _ ↦ by simpa [Submodule.starProjection_top] using h x v⟩

variable (I I') in
/-- **Proper slant submanifold**: a slant submanifold with `θ ∈ (0, π/2)`. -/
def IsProperSlantSubmanifold (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N)
    (θ : ℝ) : Prop :=
  IsSlantSubmanifold I I' φ J θ ∧ θ ∈ Set.Ioo 0 (Real.pi / 2)

variable (I I') in
/-- **(5) Semi-slant submanifold**: `TM = D ⊕ D_θ` orthogonally with `D` invariant and `D_θ`
slant with angle `θ`. -/
def IsSemiSlantSubmanifold (φ : M → N)
    (J : TauCeti.SmoothAlmostComplexStructure I' N) : Prop :=
  ∃ (D Dθ : ∀ x : M, Submodule ℝ (TangentSpace I x)) (θ : ℝ),
    IsOrthogonalCompl I D Dθ ∧
    IsInvariantDistribution I I' φ J D ∧
    IsSlantDistribution I I' φ J Dθ θ

variable (I I') in
/-- **(6) Hemi-slant submanifold**: `TM = D_θ ⊕ D^\perp` orthogonally with `D_θ` slant with angle
`θ` and `D^\perp` anti-invariant. -/
def IsHemiSlantSubmanifold (φ : M → N)
    (J : TauCeti.SmoothAlmostComplexStructure I' N) : Prop :=
  ∃ (Dθ Dperp : ∀ x : M, Submodule ℝ (TangentSpace I x)) (θ : ℝ),
    IsOrthogonalCompl I Dθ Dperp ∧
    IsSlantDistribution I I' φ J Dθ θ ∧
    IsAntiInvariantDistribution I I' φ J Dperp

variable (I I') in
/-- **Definition 2.1 (Pointwise bi-slant submanifold)**: `TM = D₁ ⊕ D₂` orthogonally with
`J(D₁) ⊥ D₂`, `J(D₂) ⊥ D₁`, and `D₁, D₂` pointwise slant with slant functions `θ₁, θ₂`. -/
def IsBiSlantSubmanifold (φ : M → N)
    (J : TauCeti.SmoothAlmostComplexStructure I' N) : Prop :=
  ∃ (D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)) (θ₁ θ₂ : M → ℝ),
    IsOrthogonalCompl I D₁ D₂ ∧
    (∀ x : M, ∀ u ∈ D₁ x, ∀ v ∈ D₂ x,
      inner ℝ (J (φ x) (mfderiv I I' φ x u)) (mfderiv I I' φ x v) = 0) ∧
    (∀ x : M, ∀ u ∈ D₂ x, ∀ v ∈ D₁ x,
      inner ℝ (J (φ x) (mfderiv I I' φ x u)) (mfderiv I I' φ x v) = 0) ∧
    IsPointwiseSlantDistribution I I' φ J D₁ θ₁ ∧
    IsPointwiseSlantDistribution I I' φ J D₂ θ₂

variable (I I') in
/-- **Proper pointwise bi-slant submanifold**: a pointwise bi-slant submanifold whose slant
functions `θ₁, θ₂` take values in `(0, π/2)` and are both non-constant on `M`. -/
def IsProperBiSlantSubmanifold (φ : M → N)
    (J : TauCeti.SmoothAlmostComplexStructure I' N) : Prop :=
  ∃ (D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)) (θ₁ θ₂ : M → ℝ),
    IsOrthogonalCompl I D₁ D₂ ∧
    (∀ x : M, ∀ u ∈ D₁ x, ∀ v ∈ D₂ x,
      inner ℝ (J (φ x) (mfderiv I I' φ x u)) (mfderiv I I' φ x v) = 0) ∧
    (∀ x : M, ∀ u ∈ D₂ x, ∀ v ∈ D₁ x,
      inner ℝ (J (φ x) (mfderiv I I' φ x u)) (mfderiv I I' φ x v) = 0) ∧
    IsPointwiseSlantDistribution I I' φ J D₁ θ₁ ∧
    IsPointwiseSlantDistribution I I' φ J D₂ θ₂ ∧
    (∀ x : M, θ₁ x ∈ Set.Ioo 0 (Real.pi / 2)) ∧
    (∀ x : M, θ₂ x ∈ Set.Ioo 0 (Real.pi / 2)) ∧
    (∃ x y : M, θ₁ x ≠ θ₁ y) ∧
    (∃ x y : M, θ₂ x ≠ θ₂ y)

end DistributionClasses

end SubmanifoldClasses

end Papers.arxiv_2309_07603

end
