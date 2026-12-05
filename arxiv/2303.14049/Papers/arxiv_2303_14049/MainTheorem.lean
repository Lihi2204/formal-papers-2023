module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Fritz, Fabio Gadducci, Paolo
   Perrone, Davide Trotta, "Weakly Markov categories and weakly affine monads",
   arXiv:2303.14049, https://arxiv.org/abs/2303.14049, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2023.16. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.14049/README.md.
-/

public import Papers.arxiv_2303_14049.Background
public import Papers.arxiv_2303_14049.CommutativeMonad
public import Papers.arxiv_2303_14049.ConditionalIndependence
public import Papers.arxiv_2303_14049.ConcreteMonads
public import Mathlib.Tactic.TFAE
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Main Theorem: Weakly Affine Monads, Action Recovery, and Positivity

This module formalizes the main characterization theorem (Theorem 4.7) of Tobias Fritz, Fabio
Gadducci, Paolo Perrone, and Davide Trotta, *Weakly Markov categories and weakly affine monads*
(`arXiv:2303.14049`), together with its recovery of Proposition 2.1 via the monoid action monad,
joint intended-domain instantiation on the non-zero finite measure monad `M*`, and Section 5 on
strongly affine and positive monads, under standard Lean axioms.

## Main declarations

* `assoc_pullback_commSq`, `assoc_pullback_iff_left`, `IsWeaklyAffineMonad.assoc_isPullback`,
  `isWeaklyAffineMonad_of_assoc_isPullback`, `weaklyAffine_tfae`,
  `isWeaklyAffineMonad_iff_forall_assoc_isPullback`,
  `isWeaklyMarkov_kleisli_iff_forall_assoc_isPullback`: Theorem 4.7 characterizing weakly affine
  commutative monads, weakly Markov Kleisli categories, and pullback associativity squares.
* `actionMonad_assoc_unit_isPullback_iff`, `commMonoid_assoc_isPullback_iff_isGroup`: recovery of
  Proposition 2.1 for commutative monoids as a direct corollary of Theorem 4.7 applied to
  `actionMonad A`.
* `nonZeroMeasureMonad_isWeaklyAffine`, `nonZeroMeasureMonad_isWeaklyMarkov_kleisli`,
  `nonZeroMeasureMonad_assoc_isPullback`, `nonZeroMeasureMonad_not_affine`: joint instantiation
  on the non-zero finitely supported measure monad `M*`.
* `IsStronglyAffineMonad`, `IsStronglyAffineMonad.isAffineMonad`,
  `measureMonad_strength_diagram_ne`, `not_isStronglyAffineMonad_measureMonad`,
  `IsPositiveMonad`, `positive_diagram_commSq`, `isPositiveMonad_iff_rightUnitor`,
  `isPositiveMonad_iff_isStronglyAffineMonad_of_isAffineMonad`: Section 5 strongly affine and
  positive monads.

## Source correspondence

* Section 4.1, Theorem 4.7 (`\label{mainthm}`, Eq. `\label{assoc_pullback}`):
  `assoc_pullback_commSq`, `assoc_pullback_iff_left`, `IsWeaklyAffineMonad.assoc_isPullback`,
  `isWeaklyAffineMonad_of_assoc_isPullback`, `weaklyAffine_tfae`,
  `isWeaklyAffineMonad_iff_forall_assoc_isPullback`,
  `isWeaklyMarkov_kleisli_iff_forall_assoc_isPullback`.
* Section 4.1 (recovery of Proposition 2.1, `\label{assoc_group}`) & Section 3.3 Example 3.7
  (`M*`): `actionMonad_assoc_unit_isPullback_iff`, `commMonoid_assoc_isPullback_iff_isGroup`,
  `nonZeroMeasureMonad_isWeaklyAffine`, `nonZeroMeasureMonad_isWeaklyMarkov_kleisli`,
  `nonZeroMeasureMonad_assoc_isPullback`, `nonZeroMeasureMonad_not_affine`.
* Section 5 ("On the positivity axiom"): `IsStronglyAffineMonad`,
  `IsStronglyAffineMonad.isAffineMonad`, `measureMonad_strength_diagram_ne`,
  `not_isStronglyAffineMonad_measureMonad`, `IsPositiveMonad`, `positive_diagram_commSq`,
  `isPositiveMonad_iff_rightUnitor`, `isPositiveMonad_iff_isStronglyAffineMonad_of_isAffineMonad`.
-/

public section

universe v u

namespace Papers.arxiv_2303_14049

open scoped Papers.arxiv_2303_14049

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonObj ComonObj
open scoped CategoryTheory.Obj CategoryTheory.MonObj

/-! ### Theorem 4.7: Pullback Characterization of Weakly Affine Monads -/

section AssocPullback

/-- Commutativity of the right-parenthesized lax monoidal associativity square
`\eqref{assoc_pullback}` for any lax monoidal monad `T`. -/
theorem assoc_pullback_commSq {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    (T : Monad D) [T.toFunctor.LaxMonoidal] (X Y Z : D) :
    CommSq (T.obj X ◁ Functor.LaxMonoidal.μ T.toFunctor Y Z)
      ((α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫
        (Functor.LaxMonoidal.μ T.toFunctor X Y ▷ T.obj Z))
      (Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z))
      (Functor.LaxMonoidal.μ T.toFunctor (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom) := by
  refine ⟨?_⟩
  have hassoc := (Functor.LaxMonoidal.associativity T.toFunctor X Y Z).symm
  calc
    (T.obj X ◁ Functor.LaxMonoidal.μ T.toFunctor Y Z) ≫
        Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z)
      = (α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫
          (α_ (T.obj X) (T.obj Y) (T.obj Z)).hom ≫
            (T.obj X ◁ Functor.LaxMonoidal.μ T.toFunctor Y Z) ≫
              Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z) := by simp
    _ = (α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫
          (Functor.LaxMonoidal.μ T.toFunctor X Y ▷ T.obj Z) ≫
            Functor.LaxMonoidal.μ T.toFunctor (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom := by
      rw [hassoc]
    _ = ((α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫
          (Functor.LaxMonoidal.μ T.toFunctor X Y ▷ T.obj Z)) ≫
            (Functor.LaxMonoidal.μ T.toFunctor (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom) := by
      simp only [Category.assoc]

/-- The right-parenthesized associativity square is a pullback if and only if the
left-parenthesized associativity square is a pullback. -/
theorem assoc_pullback_iff_left {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    (T : Monad D) [T.toFunctor.LaxMonoidal] (X Y Z : D) :
    IsPullback (T.obj X ◁ Functor.LaxMonoidal.μ T.toFunctor Y Z)
        ((α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫
          (Functor.LaxMonoidal.μ T.toFunctor X Y ▷ T.obj Z))
        (Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z))
        (Functor.LaxMonoidal.μ T.toFunctor (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom) ↔
      IsPullback (Functor.LaxMonoidal.μ T.toFunctor X Y ▷ T.obj Z)
        ((α_ (T.obj X) (T.obj Y) (T.obj Z)).hom ≫
          (T.obj X ◁ Functor.LaxMonoidal.μ T.toFunctor Y Z))
        (Functor.LaxMonoidal.μ T.toFunctor (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom)
        (Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z)) := by
  constructor
  · intro h
    exact h.flip.of_iso (α_ (T.obj X) (T.obj Y) (T.obj Z)).symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  · intro h
    exact h.flip.of_iso (α_ (T.obj X) (T.obj Y) (T.obj Z))
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

end AssocPullback

section MainTheoremProof

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D] [BraidedCategory.{v} D]

private theorem assoc_pullback_existsUnique {T : Monad D} [T.toFunctor.LaxBraided]
    [IsCommutativeMonad T] (hT : IsWeaklyAffineMonad T) {X Y Z A : D}
    (s₁ : A ⟶ T.obj X ⊗ T.obj (Y ⊗ Z)) (s₂ : A ⟶ T.obj (X ⊗ Y) ⊗ T.obj Z)
    (hs : s₁ ≫ Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z) =
      s₂ ≫ Functor.LaxMonoidal.μ T.toFunctor (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom) :
    ∃! ℓ : A ⟶ T.obj X ⊗ (T.obj Y ⊗ T.obj Z),
      ℓ ≫ (T.obj X ◁ Functor.LaxMonoidal.μ T.toFunctor Y Z) = s₁ ∧
        ℓ ≫ ((α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫
          (Functor.LaxMonoidal.μ T.toFunctor X Y ▷ T.obj Z)) = s₂ := by
  let _ : IsWeaklyMarkov (Kleisli T) := hT.isWeaklyMarkov_kleisli
  let g₁ : A ⟶ T.obj X := s₁ ≫ fst _ _
  let g₂₃ : A ⟶ T.obj (Y ⊗ Z) := s₁ ≫ snd _ _
  let g₁₂ : A ⟶ T.obj (X ⊗ Y) := s₂ ≫ fst _ _
  let g₃ : A ⟶ T.obj Z := s₂ ≫ snd _ _
  have hs₁ : s₁ = lift g₁ g₂₃ := by ext <;> simp [g₁, g₂₃]
  have hs₂ : s₂ = lift g₁₂ g₃ := by ext <;> simp [g₁₂, g₃]
  let g₁k : Kleisli.mk T A ⟶ Kleisli.mk T X := Kleisli.Hom.mk g₁
  let g₂₃k : Kleisli.mk T A ⟶ Kleisli.mk T Y ⊗ Kleisli.mk T Z := Kleisli.Hom.mk g₂₃
  let g₁₂k : Kleisli.mk T A ⟶ Kleisli.mk T X ⊗ Kleisli.mk T Y := Kleisli.Hom.mk g₁₂
  let g₃k : Kleisli.mk T A ⟶ Kleisli.mk T Z := Kleisli.Hom.mk g₃
  let f : Kleisli.mk T A ⟶ Kleisli.mk T X ⊗ (Kleisli.mk T Y ⊗ Kleisli.mk T Z) :=
    Kleisli.Hom.mk (s₁ ≫ Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z))
  have hf₁ : f = copyProd g₁k g₂₃k := by
    apply Kleisli.hom_ext
    rw [kleisli_copyProd_of]
    exact congrArg (· ≫ Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z)) hs₁
  have hf₂ : f ≫ (α_ (Kleisli.mk T X) (Kleisli.mk T Y) (Kleisli.mk T Z)).inv =
      copyProd g₁₂k g₃k := by
    apply Kleisli.hom_ext
    change (f ≫ (Kleisli.Adjunction.toKleisli T).map (α_ X Y Z).inv).of = _
    rw [kleisli_comp_toKleisli_map_of, kleisli_copyProd_of]
    change (s₁ ≫ Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z)) ≫ T.map (α_ X Y Z).inv =
      lift g₁₂ g₃ ≫ Functor.LaxMonoidal.μ T.toFunctor (X ⊗ Y) Z
    rw [hs, Category.assoc, Category.assoc, ← T.map_comp, Iso.hom_inv_id, T.map_id,
      Category.comp_id, ← hs₂]
  have hIndep₃ : ExhibitsCondIndep₃ f := by
    refine localised_independence ?_ ?_
    · rw [exhibitsCondIndep₂_def]
      exact ⟨g₁₂k, g₃k, hf₂⟩
    · rw [exhibitsCondIndep₂_def]
      exact ⟨g₁k, g₂₃k, hf₁⟩
  rw [exhibitsCondIndep₃_def] at hIndep₃
  obtain ⟨k₁, k₂, k₃, hk⟩ := hIndep₃
  have hk₁₂ : copyProd k₁ (copyProd k₂ k₃) = copyProd g₁k g₂₃k := hk.symm.trans hf₁
  have hk₂₃ : copyProd (copyProd k₁ k₂) k₃ = copyProd g₁₂k g₃k := by
    calc
      copyProd (copyProd k₁ k₂) k₃
        = (copyProd (copyProd k₁ k₂) k₃ ≫
            (α_ (Kleisli.mk T X) (Kleisli.mk T Y) (Kleisli.mk T Z)).hom) ≫
            (α_ (Kleisli.mk T X) (Kleisli.mk T Y) (Kleisli.mk T Z)).inv := by simp
      _ = copyProd k₁ (copyProd k₂ k₃) ≫
            (α_ (Kleisli.mk T X) (Kleisli.mk T Y) (Kleisli.mk T Z)).inv := by
        rw [copyProd_assoc]
      _ = f ≫ (α_ (Kleisli.mk T X) (Kleisli.mk T Y) (Kleisli.mk T Z)).inv := by rw [← hk]
      _ = copyProd g₁₂k g₃k := hf₂
  let a : Effect (Kleisli.mk T A) := (mass (copyProd k₂ k₃))⁻¹ * mass g₂₃k
  let c : Effect (Kleisli.mk T A) := (mass (copyProd k₁ k₂))⁻¹ * mass g₁₂k
  have ha : k₁ = a • g₁k := by
    have hfst := congrArg marginalFst hk₁₂
    simp only [marginalFst_copyProd] at hfst
    have hinv := congrArg ((mass (copyProd k₂ k₃))⁻¹ • ·) hfst
    simpa [a, inv_smul_smul, mul_smul] using hinv
  have hc : k₃ = c • g₃k := by
    have hsnd := congrArg marginalSnd hk₂₃
    simp only [marginalSnd_copyProd] at hsnd
    have hinv := congrArg ((mass (copyProd k₁ k₂))⁻¹ • ·) hsnd
    simpa [c, inv_smul_smul, mul_smul] using hinv
  let m₂ : Kleisli.mk T A ⟶ Kleisli.mk T Y := (a * c) • k₂
  have hm₂_eq : copyProd g₁k (copyProd m₂ g₃k) = copyProd g₁k g₂₃k := by
    calc
      copyProd g₁k (copyProd m₂ g₃k)
        = (a * c) • copyProd g₁k (copyProd k₂ g₃k) := by
          simp only [m₂, copyProd_smul_left, copyProd_smul_right]
      _ = a • (c • copyProd g₁k (copyProd k₂ g₃k)) := mul_smul a c _
      _ = copyProd (a • g₁k) (copyProd k₂ (c • g₃k)) := by
          simp only [copyProd_smul_left, copyProd_smul_right]
          exact smul_comm a c _
      _ = copyProd k₁ (copyProd k₂ k₃) := by rw [← ha, ← hc]
      _ = copyProd g₁k g₂₃k := hk₁₂
  have hg₂₃ : lift m₂.of g₃ ≫ Functor.LaxMonoidal.μ T.toFunctor Y Z = g₂₃ := by
    have hsnd := congrArg marginalSnd hm₂_eq
    simp only [marginalSnd_copyProd] at hsnd
    have hcancel := congrArg ((mass g₁k)⁻¹ • ·) hsnd
    simp only [inv_smul_smul] at hcancel
    have hof := congrArg Kleisli.Hom.of hcancel
    rwa [kleisli_copyProd_of] at hof
  have hm₁₂_eq : copyProd (copyProd g₁k m₂) g₃k = copyProd g₁₂k g₃k := by
    calc
      copyProd (copyProd g₁k m₂) g₃k
        = (copyProd (copyProd g₁k m₂) g₃k ≫
            (α_ (Kleisli.mk T X) (Kleisli.mk T Y) (Kleisli.mk T Z)).hom) ≫
            (α_ (Kleisli.mk T X) (Kleisli.mk T Y) (Kleisli.mk T Z)).inv := by simp
      _ = copyProd g₁k (copyProd m₂ g₃k) ≫
            (α_ (Kleisli.mk T X) (Kleisli.mk T Y) (Kleisli.mk T Z)).inv := by
        rw [copyProd_assoc]
      _ = copyProd g₁k g₂₃k ≫
            (α_ (Kleisli.mk T X) (Kleisli.mk T Y) (Kleisli.mk T Z)).inv := by rw [hm₂_eq]
      _ = copyProd g₁₂k g₃k := by rw [← hf₁, hf₂]
  have hg₁₂ : lift g₁ m₂.of ≫ Functor.LaxMonoidal.μ T.toFunctor X Y = g₁₂ := by
    have hfst := congrArg marginalFst hm₁₂_eq
    simp only [marginalFst_copyProd] at hfst
    have hcancel := congrArg ((mass g₃k)⁻¹ • ·) hfst
    simp only [inv_smul_smul] at hcancel
    have hof := congrArg Kleisli.Hom.of hcancel
    rwa [kleisli_copyProd_of] at hof
  refine ⟨lift g₁ (lift m₂.of g₃), ⟨?_, ?_⟩, ?_⟩
  · ext
    · simp [g₁]
    · simp [hg₂₃, g₂₃]
  · ext
    · have hassoc_fst :
          lift g₁ (lift m₂.of g₃) ≫ (α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫
            (Functor.LaxMonoidal.μ T.toFunctor X Y ▷ T.obj Z) ≫ fst _ _ = g₁₂ := by
        rw [whiskerRight_fst, ← Category.assoc]
        have hpair : lift g₁ (lift m₂.of g₃) ≫
            (α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫ fst _ _ = lift g₁ m₂.of := by
          ext <;> simp
        rw [← Category.assoc, Category.assoc _ _ (fst _ _), hpair, hg₁₂]
      simpa [Category.assoc, g₁₂] using hassoc_fst
    · simp [g₃]
  · intro ℓ ⟨hℓ₁, hℓ₂⟩
    let x : A ⟶ T.obj X := ℓ ≫ fst _ _
    let y : A ⟶ T.obj Y := ℓ ≫ snd _ _ ≫ fst _ _
    let z : A ⟶ T.obj Z := ℓ ≫ snd _ _ ≫ snd _ _
    have hx : x = g₁ := by
      have h := congrArg (· ≫ fst _ _) hℓ₁
      simpa [x, g₁] using h
    have hz : z = g₃ := by
      have h := congrArg (· ≫ snd _ _) hℓ₂
      simpa [z, g₃] using h
    have hxy : lift x y ≫ Functor.LaxMonoidal.μ T.toFunctor X Y = g₁₂ := by
      have h := congrArg (· ≫ fst _ _) hℓ₂
      have hpair : ℓ ≫ (α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫ fst _ _ = lift x y := by
        ext <;> simp [x, y]
      simpa [Category.assoc, whiskerRight_fst, reassoc_of% hpair, g₁₂] using h
    have hpair_k : copyProd g₁k (Kleisli.Hom.mk y) = copyProd g₁k m₂ := by
      apply Kleisli.hom_ext
      rw [kleisli_copyProd_of, kleisli_copyProd_of]
      change lift g₁ y ≫ Functor.LaxMonoidal.μ T.toFunctor X Y =
        lift g₁ m₂.of ≫ Functor.LaxMonoidal.μ T.toFunctor X Y
      calc
        lift g₁ y ≫ Functor.LaxMonoidal.μ T.toFunctor X Y
          = lift x y ≫ Functor.LaxMonoidal.μ T.toFunctor X Y := by rw [hx]
        _ = g₁₂ := hxy
        _ = lift g₁ m₂.of ≫ Functor.LaxMonoidal.μ T.toFunctor X Y := hg₁₂.symm
    have hy : y = m₂.of := by
      have hsnd := congrArg marginalSnd hpair_k
      simp only [marginalSnd_copyProd] at hsnd
      have hcancel := congrArg ((mass g₁k)⁻¹ • ·) hsnd
      simp only [inv_smul_smul] at hcancel
      exact congrArg Kleisli.Hom.of hcancel
    ext
    · simpa [x] using hx
    · simpa [y] using hy
    · simpa [z] using hz

/-- Theorem 4.7 (`(1) ⇒ (3)`): if `T` is a weakly affine commutative monad, then its associativity
square `\eqref{assoc_pullback}` is a pullback for all `X, Y, Z : D`. -/
theorem IsWeaklyAffineMonad.assoc_isPullback {T : Monad D} [T.toFunctor.LaxBraided]
    [IsCommutativeMonad T] (hT : IsWeaklyAffineMonad T) (X Y Z : D) :
    IsPullback (T.obj X ◁ Functor.LaxMonoidal.μ T.toFunctor Y Z)
      ((α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫
        (Functor.LaxMonoidal.μ T.toFunctor X Y ▷ T.obj Z))
      (Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z))
      (Functor.LaxMonoidal.μ T.toFunctor (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom) := by
  have hcomm := assoc_pullback_commSq T X Y Z
  refine IsPullback.mk hcomm ⟨PullbackCone.IsLimit.mk hcomm.w
    (fun s ↦ Classical.choose (assoc_pullback_existsUnique hT s.fst s.snd s.condition).exists)
    (fun s ↦ (Classical.choose_spec
      (assoc_pullback_existsUnique hT s.fst s.snd s.condition).exists).1)
    (fun s ↦ (Classical.choose_spec
      (assoc_pullback_existsUnique hT s.fst s.snd s.condition).exists).2)
    (fun s m hm₁ hm₂ ↦ (assoc_pullback_existsUnique hT s.fst s.snd s.condition).unique
      ⟨hm₁, hm₂⟩ (Classical.choose_spec
        (assoc_pullback_existsUnique hT s.fst s.snd s.condition).exists))⟩

/-- Theorem 4.7 (`(3) ⇒ (1)`): if the associativity square `\eqref{assoc_pullback}` is a pullback
for all `X, Y, Z : D`, then `T` is weakly affine. -/
theorem isWeaklyAffineMonad_of_assoc_isPullback (T : Monad D) [T.toFunctor.LaxBraided]
    (h : ∀ X Y Z : D,
      IsPullback (T.obj X ◁ Functor.LaxMonoidal.μ T.toFunctor Y Z)
        ((α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫
          (Functor.LaxMonoidal.μ T.toFunctor X Y ▷ T.obj Z))
        (Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z))
        (Functor.LaxMonoidal.μ T.toFunctor (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom)) :
    IsWeaklyAffineMonad T := by
  let M : D := T.obj (𝟙_ D)
  let e₁ : T.obj (𝟙_ D ⊗ 𝟙_ D) ≅ M := T.mapIso (λ_ (𝟙_ D))
  let e₂ : T.obj (𝟙_ D ⊗ (𝟙_ D ⊗ 𝟙_ D)) ≅ M :=
    T.mapIso (whiskerLeftIso (𝟙_ D) (λ_ (𝟙_ D)) ≪≫ λ_ (𝟙_ D))
  have hunit : IsPullback (M ◁ μ[M]) ((α_ M M M).inv ≫ (μ[M] ▷ M)) μ[M] μ[M] := by
    refine (h (𝟙_ D) (𝟙_ D) (𝟙_ D)).of_iso (Iso.refl _) (whiskerLeftIso M e₁)
      (whiskerRightIso e₁ M) e₂ ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.id_comp]
      change (M ◁ Functor.LaxMonoidal.μ T.toFunctor (𝟙_ D) (𝟙_ D)) ≫
          (M ◁ T.map (λ_ (𝟙_ D)).hom) = M ◁ μ[M]
      rw [← whiskerLeft_comp, monObj_T_unit_mul]
    · rw [Iso.refl_hom, Category.id_comp]
      change ((α_ M M M).inv ≫ (Functor.LaxMonoidal.μ T.toFunctor (𝟙_ D) (𝟙_ D) ▷ M)) ≫
          (T.map (λ_ (𝟙_ D)).hom ▷ M) = (α_ M M M).inv ≫ (μ[M] ▷ M)
      rw [Category.assoc, ← comp_whiskerRight, monObj_T_unit_mul]
    · change Functor.LaxMonoidal.μ T.toFunctor (𝟙_ D) (𝟙_ D ⊗ 𝟙_ D) ≫
          T.map ((𝟙_ D ◁ (λ_ (𝟙_ D)).hom) ≫ (λ_ (𝟙_ D)).hom) =
        (M ◁ T.map (λ_ (𝟙_ D)).hom) ≫ μ[M]
      rw [T.map_comp, ← Category.assoc,
        ← Functor.LaxMonoidal.μ_natural_right T.toFunctor (𝟙_ D) (λ_ (𝟙_ D)).hom,
        Category.assoc, monObj_T_unit_mul]
    · change (Functor.LaxMonoidal.μ T.toFunctor (𝟙_ D ⊗ 𝟙_ D) (𝟙_ D) ≫
          T.map (α_ (𝟙_ D) (𝟙_ D) (𝟙_ D)).hom) ≫
          T.map ((𝟙_ D ◁ (λ_ (𝟙_ D)).hom) ≫ (λ_ (𝟙_ D)).hom) =
        (T.map (λ_ (𝟙_ D)).hom ▷ M) ≫ μ[M]
      rw [Category.assoc, ← T.map_comp, MonoidalCategory.triangle_assoc, ← unitors_equal,
        T.map_comp, ← Category.assoc,
        ← Functor.LaxMonoidal.μ_natural_left T.toFunctor (λ_ (𝟙_ D)).hom (𝟙_ D),
        Category.assoc, monObj_T_unit_mul]
  rw [isWeaklyAffineMonad_def]
  exact (isPullback_internal_assoc_right_iff_exists_grpObj M).mp hunit.flip

/-- Theorem 4.7 (`\label{mainthm}`): for a commutative monad `T` on a cartesian monoidal category
`D`, the following are equivalent:
1. `T` is weakly affine;
2. the Kleisli category `Kleisli T` is weakly Markov;
3. the associativity square `\eqref{assoc_pullback}` is a pullback for all `X, Y, Z : D`. -/
theorem weaklyAffine_tfae (T : Monad D) [T.toFunctor.LaxBraided] [IsCommutativeMonad T] :
    List.TFAE
      [IsWeaklyAffineMonad T,
       IsWeaklyMarkov (Kleisli T),
       ∀ X Y Z : D,
         IsPullback (T.obj X ◁ Functor.LaxMonoidal.μ T.toFunctor Y Z)
           ((α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫
             (Functor.LaxMonoidal.μ T.toFunctor X Y ▷ T.obj Z))
           (Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z))
           (Functor.LaxMonoidal.μ T.toFunctor (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom)] := by
  tfae_have 1 ↔ 2 := (isWeaklyMarkov_kleisli_iff_isWeaklyAffineMonad T).symm
  tfae_have 1 → 3 := fun h X Y Z ↦ h.assoc_isPullback X Y Z
  tfae_have 3 → 1 := isWeaklyAffineMonad_of_assoc_isPullback T
  tfae_finish

/-- Equivalence `(1) ↔ (3)` of Theorem 4.7: `T` is weakly affine if and only if its
right-parenthesized associativity square is a pullback for all `X, Y, Z : D`. -/
theorem isWeaklyAffineMonad_iff_forall_assoc_isPullback (T : Monad D)
    [T.toFunctor.LaxBraided] [IsCommutativeMonad T] :
    IsWeaklyAffineMonad T ↔
      ∀ X Y Z : D,
        IsPullback (T.obj X ◁ Functor.LaxMonoidal.μ T.toFunctor Y Z)
          ((α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫
            (Functor.LaxMonoidal.μ T.toFunctor X Y ▷ T.obj Z))
          (Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z))
          (Functor.LaxMonoidal.μ T.toFunctor (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom) :=
  (weaklyAffine_tfae T).out 1 3

/-- Equivalence `(2) ↔ (3)` of Theorem 4.7: `Kleisli T` is weakly Markov if and only if the
right-parenthesized associativity square of `T` is a pullback for all `X, Y, Z : D`. -/
theorem isWeaklyMarkov_kleisli_iff_forall_assoc_isPullback (T : Monad D)
    [T.toFunctor.LaxBraided] [IsCommutativeMonad T] :
    IsWeaklyMarkov (Kleisli T) ↔
      ∀ X Y Z : D,
        IsPullback (T.obj X ◁ Functor.LaxMonoidal.μ T.toFunctor Y Z)
          ((α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫
            (Functor.LaxMonoidal.μ T.toFunctor X Y ▷ T.obj Z))
          (Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z))
          (Functor.LaxMonoidal.μ T.toFunctor (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom) :=
  (weaklyAffine_tfae T).out 2 3

/-- Left-parenthesized variant of `(1) ↔ (3)` in Theorem 4.7. -/
theorem isWeaklyAffineMonad_iff_forall_assoc_left_isPullback (T : Monad D)
    [T.toFunctor.LaxBraided] [IsCommutativeMonad T] :
    IsWeaklyAffineMonad T ↔
      ∀ X Y Z : D,
        IsPullback (Functor.LaxMonoidal.μ T.toFunctor X Y ▷ T.obj Z)
          ((α_ (T.obj X) (T.obj Y) (T.obj Z)).hom ≫
            (T.obj X ◁ Functor.LaxMonoidal.μ T.toFunctor Y Z))
          (Functor.LaxMonoidal.μ T.toFunctor (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom)
          (Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z)) := by
  rw [isWeaklyAffineMonad_iff_forall_assoc_isPullback]
  exact forall₃_congr fun X Y Z ↦ assoc_pullback_iff_left T X Y Z

/-- Left-parenthesized variant of `(2) ↔ (3)` in Theorem 4.7. -/
theorem isWeaklyMarkov_kleisli_iff_forall_assoc_left_isPullback (T : Monad D)
    [T.toFunctor.LaxBraided] [IsCommutativeMonad T] :
    IsWeaklyMarkov (Kleisli T) ↔
      ∀ X Y Z : D,
        IsPullback (Functor.LaxMonoidal.μ T.toFunctor X Y ▷ T.obj Z)
          ((α_ (T.obj X) (T.obj Y) (T.obj Z)).hom ≫
            (T.obj X ◁ Functor.LaxMonoidal.μ T.toFunctor Y Z))
          (Functor.LaxMonoidal.μ T.toFunctor (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom)
          (Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z)) :=
  (isWeaklyMarkov_kleisli_iff_isWeaklyAffineMonad T).trans
    (isWeaklyAffineMonad_iff_forall_assoc_left_isPullback T)

end MainTheoremProof

/-! ### Recovery of Proposition 2.1 and Intended-Domain Instantiation on `M*` -/

section ConcreteCorollaries

attribute [local simp] types_tensorObj_def types_tensorUnit_def

private theorem isWeaklyAffineMonad_iff_forall_isUnit_of_mulEquiv
    {T : Monad (Type u)} [T.toFunctor.LaxBraided] [IsCommutativeMonad T] {M : Type*}
    [Monoid M] (e : T.obj (𝟙_ (Type u)) ≃* M) :
    IsWeaklyAffineMonad T ↔ ∀ a : M, IsUnit a := by
  rw [isWeaklyAffineMonad_iff_forall_hom_isUnit]
  have hone : ∀ (X : Type u) (x : X),
      e ((1 : X ⟶ T.obj (𝟙_ (Type u))) x) = 1 := by
    intro X x
    have h1 : (1 : X ⟶ T.obj (𝟙_ (Type u))) = toUnit X ≫ T.η.app (𝟙_ (Type u)) := by
      rw [CategoryTheory.Hom.one_def, monObj_T_unit_one]
    have hε : T.η.app (𝟙_ (Type u)) PUnit.unit = (1 : T.obj (𝟙_ (Type u))) := by
      rw [← IsCommutativeMonad.ε_eq T, laxUnitMonoid_one]
    rw [h1]
    change e (T.η.app (𝟙_ (Type u)) PUnit.unit) = 1
    rw [hε, map_one]
  have hmul : ∀ (X : Type u) (f g : X ⟶ T.obj (𝟙_ (Type u))) (x : X),
      e ((f * g) x) = e (f x) * e (g x) := by
    intro X f g x
    change e ((lift f g ≫ μ[T.obj (𝟙_ (Type u))]) x) = e (f x) * e (g x)
    have hpt : (lift f g ≫ μ[T.obj (𝟙_ (Type u))]) x = f x * g x := by
      rw [monObj_T_unit_mul, laxUnitMonoid_mul]
      rfl
    rw [hpt, map_mul]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h (T.obj (𝟙_ (Type u))) (𝟙 (T.obj (𝟙_ (Type u))))
    intro a
    refine ⟨⟨a,
        e ((↑u⁻¹ : T.obj (𝟙_ (Type u)) ⟶ T.obj (𝟙_ (Type u))) (e.symm a)), ?_, ?_⟩, rfl⟩
    · have hmul_pt :=
        congrArg (fun k : T.obj (𝟙_ (Type u)) ⟶ T.obj (𝟙_ (Type u)) ↦ e (k (e.symm a)))
          u.mul_inv
      have hfu : e ((↑u : T.obj (𝟙_ (Type u)) ⟶ T.obj (𝟙_ (Type u))) (e.symm a)) = a := by
        rw [hu]
        exact e.apply_symm_apply a
      rw [hmul, hone, hfu] at hmul_pt
      exact hmul_pt
    · have hinv_pt :=
        congrArg (fun k : T.obj (𝟙_ (Type u)) ⟶ T.obj (𝟙_ (Type u)) ↦ e (k (e.symm a)))
          u.inv_mul
      have hfu : e ((↑u : T.obj (𝟙_ (Type u)) ⟶ T.obj (𝟙_ (Type u))) (e.symm a)) = a := by
        rw [hu]
        exact e.apply_symm_apply a
      rw [hmul, hone, hfu] at hinv_pt
      exact hinv_pt
  · intro ha X f
    let invF : X ⟶ T.obj (𝟙_ (Type u)) := ↾fun x ↦ e.symm (↑(ha (e (f x))).unit⁻¹)
    refine ⟨⟨f, invF, ?_, ?_⟩, rfl⟩
    · apply ConcreteCategory.hom_ext; intro x; apply e.injective
      rw [hmul, hone]
      dsimp [invF]
      rw [e.apply_symm_apply]
      exact (ha (e (f x))).unit.mul_inv
    · apply ConcreteCategory.hom_ext; intro x; apply e.injective
      rw [hmul, hone]
      dsimp [invF]
      rw [e.apply_symm_apply]
      exact (ha (e (f x))).unit.inv_mul

section ActionRecovery

local instance instLocalIsCommutativeMonadActionMonad (A : Type u) [CommMonoid A] :
    IsCommutativeMonad (actionMonad A) := {}

/-- Identification of the associativity square for `actionMonad A` at `X = Y = Z = 𝟙_ (Type u)`
with the left-parenthesized associativity square on `A` from Proposition 2.1. -/
theorem actionMonad_assoc_unit_isPullback_iff (A : Type u) [CommMonoid A] :
    IsPullback ((actionMonad A).obj (𝟙_ (Type u)) ◁
          Functor.LaxMonoidal.μ (actionMonad A).toFunctor (𝟙_ (Type u)) (𝟙_ (Type u)))
        ((α_ ((actionMonad A).obj (𝟙_ (Type u))) ((actionMonad A).obj (𝟙_ (Type u)))
            ((actionMonad A).obj (𝟙_ (Type u)))).inv ≫
          (Functor.LaxMonoidal.μ (actionMonad A).toFunctor (𝟙_ (Type u)) (𝟙_ (Type u)) ▷
            (actionMonad A).obj (𝟙_ (Type u))))
        (Functor.LaxMonoidal.μ (actionMonad A).toFunctor (𝟙_ (Type u))
          (𝟙_ (Type u) ⊗ 𝟙_ (Type u)))
        (Functor.LaxMonoidal.μ (actionMonad A).toFunctor (𝟙_ (Type u) ⊗ 𝟙_ (Type u))
            (𝟙_ (Type u)) ≫
          (actionMonad A).map (α_ (𝟙_ (Type u)) (𝟙_ (Type u)) (𝟙_ (Type u))).hom) ↔
      IsPullback (C := Type u)
        (↾Prod.map (fun p : A × A ↦ p.1 * p.2) id)
        (↾fun x : (A × A) × A ↦ (x.1.1, x.1.2 * x.2))
        (↾fun p : A × A ↦ p.1 * p.2)
        (↾fun p : A × A ↦ p.1 * p.2) := by
  rw [assoc_pullback_iff_left]
  let eP : ((A × PUnit) × (A × PUnit)) × (A × PUnit) ≃ (A × A) × A :=
    { toFun := fun x ↦ ((x.1.1.1, x.1.2.1), x.2.1)
      invFun := fun y ↦ (((y.1.1, PUnit.unit), (y.1.2, PUnit.unit)), (y.2, PUnit.unit))
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let eX : (A × (PUnit × PUnit)) × (A × PUnit) ≃ A × A :=
    { toFun := fun x ↦ (x.1.1, x.2.1)
      invFun := fun y ↦ ((y.1, (PUnit.unit, PUnit.unit)), (y.2, PUnit.unit))
      left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let eY : (A × PUnit) × (A × (PUnit × PUnit)) ≃ A × A :=
    { toFun := fun x ↦ (x.1.1, x.2.1)
      invFun := fun y ↦ ((y.1, PUnit.unit), (y.2, (PUnit.unit, PUnit.unit)))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let eZ : A × (PUnit × (PUnit × PUnit)) ≃ A :=
    { toFun := fun x ↦ x.1
      invFun := fun a ↦ (a, (PUnit.unit, (PUnit.unit, PUnit.unit)))
      left_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  constructor
  · intro h
    exact h.of_iso eP.toIso eX.toIso eY.toIso eZ.toIso
      (by apply ConcreteCategory.hom_ext; rintro ⟨⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩⟩, ⟨_, ⟨⟩⟩⟩; rfl)
      (by apply ConcreteCategory.hom_ext; rintro ⟨⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩⟩, ⟨_, ⟨⟩⟩⟩; rfl)
      (by apply ConcreteCategory.hom_ext; rintro ⟨⟨_, ⟨⟩, ⟨⟩⟩, ⟨_, ⟨⟩⟩⟩; rfl)
      (by apply ConcreteCategory.hom_ext; rintro ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩, ⟨⟩⟩⟩; rfl)
  · intro h
    exact h.of_iso eP.symm.toIso eX.symm.toIso eY.symm.toIso eZ.symm.toIso
      (by apply ConcreteCategory.hom_ext; rintro ⟨⟨_, _⟩, _⟩; rfl)
      (by apply ConcreteCategory.hom_ext; rintro ⟨⟨_, _⟩, _⟩; rfl)
      (by apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩; rfl)
      (by apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩; rfl)

/-- Recovery of Proposition 2.1 (`\label{assoc_group}`, `main2.tex:690`) for a commutative monoid
`A` directly as a corollary of Theorem 4.7 applied to `actionMonad A`. -/
theorem commMonoid_assoc_isPullback_iff_isGroup (A : Type u) [inst : CommMonoid A] :
    IsPullback (C := Type u)
      (↾Prod.map (fun p : A × A ↦ p.1 * p.2) id)
      (↾fun x : (A × A) × A ↦ (x.1.1, x.1.2 * x.2))
      (↾fun p : A × A ↦ p.1 * p.2)
      (↾fun p : A × A ↦ p.1 * p.2) ↔
      ∃ g : Group A, g.toMonoid = inst.toMonoid := by
  have hall : (∀ X Y Z : Type u,
      IsPullback ((actionMonad A).obj X ◁ Functor.LaxMonoidal.μ (actionMonad A).toFunctor Y Z)
        ((α_ ((actionMonad A).obj X) ((actionMonad A).obj Y) ((actionMonad A).obj Z)).inv ≫
          (Functor.LaxMonoidal.μ (actionMonad A).toFunctor X Y ▷ (actionMonad A).obj Z))
        (Functor.LaxMonoidal.μ (actionMonad A).toFunctor X (Y ⊗ Z))
        (Functor.LaxMonoidal.μ (actionMonad A).toFunctor (X ⊗ Y) Z ≫
          (actionMonad A).map (α_ X Y Z).hom)) ↔
      IsPullback (C := Type u)
        (↾Prod.map (fun p : A × A ↦ p.1 * p.2) id)
        (↾fun x : (A × A) × A ↦ (x.1.1, x.1.2 * x.2))
        (↾fun p : A × A ↦ p.1 * p.2)
        (↾fun p : A × A ↦ p.1 * p.2) := by
    constructor
    · intro h
      exact (actionMonad_assoc_unit_isPullback_iff A).mp
        (h (𝟙_ (Type u)) (𝟙_ (Type u)) (𝟙_ (Type u)))
    · intro hpb X Y Z
      rw [Types.isPullback_iff] at hpb ⊢
      rcases hpb with ⟨-, hinjA, hexA⟩
      refine ⟨?_, ?_, ?_⟩
      · exact (assoc_pullback_commSq (actionMonad A) X Y Z).w
      · rintro ⟨⟨a₁, x₁⟩, ⟨a₂, y₁⟩, ⟨a₃, z₁⟩⟩ ⟨⟨b₁, x₂⟩, ⟨b₂, y₂⟩, ⟨b₃, z₂⟩⟩ ⟨ht, hl⟩
        have h1 : a₁ = b₁ := congrArg (fun p ↦ p.1.1) ht
        have h23 : a₂ * a₃ = b₂ * b₃ := congrArg (fun p ↦ p.2.1) ht
        have h12 : a₁ * a₂ = b₁ * b₂ := congrArg (fun p ↦ p.1.1) hl
        have h3 : a₃ = b₃ := congrArg (fun p ↦ p.2.1) hl
        have hx : x₁ = x₂ := congrArg (fun p ↦ p.1.2) ht
        have hy : y₁ = y₂ := congrArg (fun p ↦ p.2.2.1) ht
        have hz : z₁ = z₂ := congrArg (fun p ↦ p.2.2) hl
        have hA := hinjA ((a₁, a₂), a₃) ((b₁, b₂), b₃)
          ⟨Prod.ext h12 h3, Prod.ext h1 h23⟩
        have ha2 : a₂ = b₂ := congrArg (fun q : (A × A) × A ↦ q.1.2) hA
        subst h1 ha2 h3 hx hy hz
        rfl
      · rintro ⟨⟨a₁, x⟩, ⟨a₂₃, y, z⟩⟩ ⟨⟨a₁₂, x', y'⟩, ⟨a₃, z'⟩⟩ hcomm
        have hA : a₁ * a₂₃ = a₁₂ * a₃ := congrArg Prod.fst hcomm
        have hx : x = x' := congrArg (fun p ↦ p.2.1) hcomm
        have hy : y = y' := congrArg (fun p ↦ p.2.2.1) hcomm
        have hz : z = z' := congrArg (fun p ↦ p.2.2.2) hcomm
        obtain ⟨⟨⟨a₁', a₂⟩, a₃'⟩, htA, hlA⟩ := hexA (a₁₂, a₃) (a₁, a₂₃) hA.symm
        have ha₁ : a₁' = a₁ := congrArg Prod.fst hlA
        have ha₂₃ : a₂ * a₃' = a₂₃ := congrArg Prod.snd hlA
        have ha₁₂ : a₁' * a₂ = a₁₂ := congrArg Prod.fst htA
        have ha₃ : a₃' = a₃ := congrArg Prod.snd htA
        refine ⟨((a₁', x), ((a₂, y), (a₃', z))), ?_, ?_⟩
        · exact Prod.ext (Prod.ext ha₁ rfl) (Prod.ext ha₂₃ rfl)
        · exact Prod.ext (Prod.ext ha₁₂ (Prod.ext hx hy)) (Prod.ext ha₃ hz)
  calc
    IsPullback (C := Type u)
        (↾Prod.map (fun p : A × A ↦ p.1 * p.2) id)
        (↾fun x : (A × A) × A ↦ (x.1.1, x.1.2 * x.2))
        (↾fun p : A × A ↦ p.1 * p.2)
        (↾fun p : A × A ↦ p.1 * p.2)
      ↔ ∀ X Y Z : Type u,
          IsPullback ((actionMonad A).obj X ◁
              Functor.LaxMonoidal.μ (actionMonad A).toFunctor Y Z)
            ((α_ ((actionMonad A).obj X) ((actionMonad A).obj Y)
                ((actionMonad A).obj Z)).inv ≫
              (Functor.LaxMonoidal.μ (actionMonad A).toFunctor X Y ▷
                (actionMonad A).obj Z))
            (Functor.LaxMonoidal.μ (actionMonad A).toFunctor X (Y ⊗ Z))
            (Functor.LaxMonoidal.μ (actionMonad A).toFunctor (X ⊗ Y) Z ≫
              (actionMonad A).map (α_ X Y Z).hom) := hall.symm
    _ ↔ IsWeaklyAffineMonad (actionMonad A) :=
      (isWeaklyAffineMonad_iff_forall_assoc_isPullback (actionMonad A)).symm
    _ ↔ ∀ a : A, IsUnit a :=
      isWeaklyAffineMonad_iff_forall_isUnit_of_mulEquiv (actionMonadUnitMulEquiv A)
    _ ↔ ∃ g : Group A, g.toMonoid = inst.toMonoid :=
      exists_group_eq_toMonoid_iff_forall_isUnit.symm

end ActionRecovery

section NonZeroMeasureInstantiation

open scoped NNReal

local instance instLocalIsCommutativeMonadNonZeroMeasureMonad :
    IsCommutativeMonad nonZeroMeasureMonad.{u} := {}

/-- The non-zero finitely supported measure monad `M*` is weakly affine. -/
theorem nonZeroMeasureMonad_isWeaklyAffine :
    IsWeaklyAffineMonad nonZeroMeasureMonad.{u} :=
  (isWeaklyAffineMonad_iff_forall_isUnit_of_mulEquiv nonZeroMeasureMonadUnitMulEquiv.{u}).mpr
    (fun u : ℝ≥0ˣ ↦ Group.isUnit u)

/-- The Kleisli category `Kleisli M*` of the non-zero measure monad is weakly Markov, by
Theorem 4.7 `(1) ↔ (2)`. -/
theorem nonZeroMeasureMonad_isWeaklyMarkov_kleisli :
    IsWeaklyMarkov (Kleisli nonZeroMeasureMonad.{u}) :=
  ((weaklyAffine_tfae nonZeroMeasureMonad.{u}).out 1 2).mp nonZeroMeasureMonad_isWeaklyAffine

/-- The associativity square for `nonZeroMeasureMonad` (`M*`) is a pullback for all `X, Y, Z`,
by Theorem 4.7 `(1) ↔ (3)`. -/
theorem nonZeroMeasureMonad_assoc_isPullback (X Y Z : Type u) :
    IsPullback (nonZeroMeasureMonad.obj X ◁
        Functor.LaxMonoidal.μ nonZeroMeasureMonad.toFunctor Y Z)
      ((α_ (nonZeroMeasureMonad.obj X) (nonZeroMeasureMonad.obj Y)
          (nonZeroMeasureMonad.obj Z)).inv ≫
        (Functor.LaxMonoidal.μ nonZeroMeasureMonad.toFunctor X Y ▷
          nonZeroMeasureMonad.obj Z))
      (Functor.LaxMonoidal.μ nonZeroMeasureMonad.toFunctor X (Y ⊗ Z))
      (Functor.LaxMonoidal.μ nonZeroMeasureMonad.toFunctor (X ⊗ Y) Z ≫
        nonZeroMeasureMonad.map (α_ X Y Z).hom) :=
  nonZeroMeasureMonad_isWeaklyAffine.assoc_isPullback X Y Z

/-- The non-zero finitely supported measure monad `M*` is not affine, witnessing strictness of
weak affinity. -/
theorem nonZeroMeasureMonad_not_affine : ¬ IsAffineMonad nonZeroMeasureMonad.{u} := by
  rw [isAffineMonad_iff_isTerminal]
  rintro ⟨ht⟩
  obtain ⟨m₁, m₂, hne⟩ := exists_pair_ne (nonZeroMeasureMonad.{u}.obj (𝟙_ (Type u)))
  have hhom : (↾fun _ : 𝟙_ (Type u) ↦ m₁) = (↾fun _ : 𝟙_ (Type u) ↦ m₂) := ht.hom_ext _ _
  exact hne (congrArg (fun f : 𝟙_ (Type u) ⟶ nonZeroMeasureMonad.{u}.obj (𝟙_ (Type u)) ↦
    f PUnit.unit) hhom)

end NonZeroMeasureInstantiation

end ConcreteCorollaries

/-! ### Section 5: Strongly Affine and Positive Monads -/

section Section5Positivity

/-- Section 5 (Jacobs): a lax monoidal monad `T` on a cartesian monoidal category is strongly
affine if the strength-projection square is a pullback for every pair of objects `X, Y : D`. -/
def IsStronglyAffineMonad {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D]
    (T : Monad D) [T.toFunctor.LaxMonoidal] : Prop :=
  ∀ (X Y : D),
    IsPullback (fst X (T.obj Y)) (leftStrength T X Y) (T.η.app X) (T.map (fst X Y))

/-- Unfolding equation for `IsStronglyAffineMonad`. -/
theorem isStronglyAffineMonad_def {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D]
    (T : Monad D) [T.toFunctor.LaxMonoidal] :
    IsStronglyAffineMonad T =
      (∀ (X Y : D),
        IsPullback (fst X (T.obj Y)) (leftStrength T X Y) (T.η.app X) (T.map (fst X Y))) := by
  rfl

@[simp, grind =]
theorem isStronglyAffineMonad_iff {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D]
    (T : Monad D) [T.toFunctor.LaxMonoidal] :
    IsStronglyAffineMonad T ↔
      ∀ (X Y : D),
        IsPullback (fst X (T.obj Y)) (leftStrength T X Y) (T.η.app X) (T.map (fst X Y)) :=
  Iff.rfl

/-- Section 5 (`main2.tex:899`): every strongly affine monad is affine. -/
theorem IsStronglyAffineMonad.isAffineMonad {D : Type u} [Category.{v} D]
    [CartesianMonoidalCategory.{v} D] {T : Monad D} [T.toFunctor.LaxMonoidal]
    [NatTrans.IsMonoidal T.η] (h : IsStronglyAffineMonad T) : IsAffineMonad T := by
  rw [isAffineMonad_iff_toUnit_comp_eta]
  have hcomm := (h (𝟙_ D) (𝟙_ D)).toCommSq.w
  have hpre := (λ_ (T.obj (𝟙_ D))).inv ≫= hcomm
  have hlhs : (λ_ (T.obj (𝟙_ D))).inv ≫ fst (𝟙_ D) (T.obj (𝟙_ D)) ≫ T.η.app (𝟙_ D) =
      toUnit (T.obj (𝟙_ D)) ≫ T.η.app (𝟙_ D) := by
    rw [← Category.assoc, toUnit_unique ((λ_ (T.obj (𝟙_ D))).inv ≫ fst _ _) (toUnit _)]
  have hε : T.η.app (𝟙_ D) = Functor.LaxMonoidal.ε T.toFunctor := by
    simpa using (NatTrans.IsMonoidal.unit (τ := T.η))
  have hfst : fst (𝟙_ D) (𝟙_ D) = (λ_ (𝟙_ D)).hom :=
    toUnit_unique (fst (𝟙_ D) (𝟙_ D)) (λ_ (𝟙_ D)).hom
  have hrhs : (λ_ (T.obj (𝟙_ D))).inv ≫ leftStrength T (𝟙_ D) (𝟙_ D) ≫ T.map (fst (𝟙_ D) (𝟙_ D)) =
      𝟙 (T.obj (𝟙_ D)) := by
    rw [leftStrength_def, hε, hfst, Category.assoc,
      ← Functor.LaxMonoidal.left_unitality T.toFunctor (𝟙_ D), Iso.inv_hom_id]
  exact hlhs.symm.trans (hpre.trans hrhs)

section MeasureNonCommutativity

open scoped NNReal

/-- Section 5 (`main2.tex:902`): for the measure monad `M`, the strongly affine diagram fails to
commute at `(x, 0)`. -/
theorem measureMonad_strength_diagram_ne {X Y : Type u} (x : X) :
    ((fst X (measureMonad.obj Y) ≫ measureMonad.η.app X) (x, (0 : Y →₀ ℝ≥0))) ≠
      ((leftStrength measureMonad X Y ≫ measureMonad.map (fst X Y)) (x, (0 : Y →₀ ℝ≥0))) := by
  intro h
  let mL : X →₀ ℝ≥0 := (fst X (measureMonad.obj Y) ≫ measureMonad.η.app X) (x, (0 : Y →₀ ℝ≥0))
  let mR : X →₀ ℝ≥0 :=
    (leftStrength measureMonad X Y ≫ measureMonad.map (fst X Y)) (x, (0 : Y →₀ ℝ≥0))
  have h1 : mL x = 1 := by
    change (Finsupp.single x (1 : ℝ≥0)) x = 1
    exact Finsupp.single_eq_same
  have h0 : mR = 0 := by
    change Finsupp.mapDomain Prod.fst (measureProd (Finsupp.single x (1 : ℝ≥0)) 0) = 0
    rw [measureProd_zero_right, Finsupp.mapDomain_zero]
  have hval : mL x = mR x := congrArg (fun m : X →₀ ℝ≥0 ↦ m x) h
  rw [h1, h0] at hval
  exact one_ne_zero hval

/-- Consequently, `measureMonad` is not strongly affine. -/
theorem not_isStronglyAffineMonad_measureMonad : ¬ IsStronglyAffineMonad measureMonad.{u} := by
  intro h
  have hcomm := (h PUnit.{u + 1} PUnit.{u + 1}).toCommSq.w
  have hpt := congrArg (fun f : PUnit ⊗ measureMonad.obj PUnit ⟶ measureMonad.obj PUnit ↦
    f (PUnit.unit, (0 : PUnit.{u + 1} →₀ ℝ≥0))) hcomm
  exact measureMonad_strength_diagram_ne (X := PUnit.{u + 1}) (Y := PUnit.{u + 1}) PUnit.unit hpt

end MeasureNonCommutativity

/-- Section 5 (`main2.tex:903-910`): a lax monoidal monad `T` on a cartesian monoidal category is
positive if the strength-deletion square is a pullback for every pair of objects `X, Y : D`. -/
def IsPositiveMonad {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D]
    (T : Monad D) [T.toFunctor.LaxMonoidal] : Prop :=
  ∀ (X Y : D),
    IsPullback (X ◁ T.map (toUnit Y)) (leftStrength T X Y)
      (leftStrength T X (𝟙_ D)) (T.map (X ◁ toUnit Y))

/-- Unfolding equation for `IsPositiveMonad`. -/
theorem isPositiveMonad_def {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D]
    (T : Monad D) [T.toFunctor.LaxMonoidal] :
    IsPositiveMonad T =
      (∀ (X Y : D),
        IsPullback (X ◁ T.map (toUnit Y)) (leftStrength T X Y)
          (leftStrength T X (𝟙_ D)) (T.map (X ◁ toUnit Y))) := by
  rfl

@[simp, grind =]
theorem isPositiveMonad_iff {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D]
    (T : Monad D) [T.toFunctor.LaxMonoidal] :
    IsPositiveMonad T ↔
      ∀ (X Y : D),
        IsPullback (X ◁ T.map (toUnit Y)) (leftStrength T X Y)
          (leftStrength T X (𝟙_ D)) (T.map (X ◁ toUnit Y)) :=
  Iff.rfl

/-- Commutativity of the Section 5 positivity diagram (`main2.tex:909`) by naturality of the
left strength. -/
theorem positive_diagram_commSq {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D]
    (T : Monad D) [T.toFunctor.LaxMonoidal] (X Y : D) :
    CommSq (X ◁ T.map (toUnit Y)) (leftStrength T X Y)
      (leftStrength T X (𝟙_ D)) (T.map (X ◁ toUnit Y)) :=
  ⟨leftStrength_whiskerLeft_toUnit T X Y⟩

/-- Equivalent formulation of `IsPositiveMonad` composing the bottom-right corner with
`T.map (ρ_ X).hom : T(X ⊗ 𝟙_ D) ≅ T X`, matching the display diagram `main2.tex:906`. -/
theorem isPositiveMonad_iff_rightUnitor {D : Type u} [Category.{v} D]
    [CartesianMonoidalCategory.{v} D] (T : Monad D) [T.toFunctor.LaxMonoidal] :
    IsPositiveMonad T ↔
      ∀ (X Y : D),
        IsPullback (X ◁ T.map (toUnit Y)) (leftStrength T X Y)
          (leftStrength T X (𝟙_ D) ≫ T.map (ρ_ X).hom) (T.map (fst X Y)) := by
  refine forall₂_congr fun X Y ↦ ?_
  have hfst : (X ◁ toUnit Y) ≫ (ρ_ X).hom = fst X Y :=
    (SemiCartesianMonoidalCategory.fst_def X Y).symm
  constructor
  · intro h
    refine h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (T.mapIso (ρ_ X))
      (by simp) (by simp) (by simp) ?_
    change T.map (X ◁ toUnit Y) ≫ T.map (ρ_ X).hom = 𝟙 _ ≫ T.map (fst X Y)
    rw [Category.id_comp, ← T.map_comp, hfst]
  · intro h
    refine h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (T.mapIso (ρ_ X)).symm
      (by simp) (by simp) ?_ ?_
    · change (leftStrength T X (𝟙_ D) ≫ T.map (ρ_ X).hom) ≫ T.map (ρ_ X).inv =
          𝟙 _ ≫ leftStrength T X (𝟙_ D)
      rw [Category.id_comp, Category.assoc, ← T.map_comp, Iso.hom_inv_id, T.map_id,
        Category.comp_id]
    · change T.map (fst X Y) ≫ T.map (ρ_ X).inv = 𝟙 _ ≫ T.map (X ◁ toUnit Y)
      rw [Category.id_comp, ← T.map_comp, ← hfst, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]

/-- Section 5 (`main2.tex:902`): when `T` is affine, the positivity diagram reduces up to
isomorphism to the strongly affine diagram, so `IsPositiveMonad T ↔ IsStronglyAffineMonad T`. -/
theorem isPositiveMonad_iff_isStronglyAffineMonad_of_isAffineMonad {D : Type u} [Category.{v} D]
    [CartesianMonoidalCategory.{v} D] (T : Monad D) [T.toFunctor.LaxMonoidal]
    [NatTrans.IsMonoidal T.η] (haff : IsAffineMonad T) :
    IsPositiveMonad T ↔ IsStronglyAffineMonad T := by
  rw [isPositiveMonad_iff_rightUnitor, isStronglyAffineMonad_iff]
  let uIso : T.obj (𝟙_ D) ≅ 𝟙_ D :=
    ⟨toUnit (T.obj (𝟙_ D)), T.η.app (𝟙_ D), (isAffineMonad_iff_toUnit_comp_eta T).mp haff,
      toUnit_unique _ _⟩
  refine forall₂_congr fun X Y ↦ ?_
  let eTopRight : X ⊗ T.obj (𝟙_ D) ≅ X := whiskerLeftIso X uIso ≪≫ ρ_ X
  have heTopRight_hom : (X ◁ T.map (toUnit Y)) ≫ eTopRight.hom = fst X (T.obj Y) := by
    change (X ◁ T.map (toUnit Y)) ≫ (X ◁ toUnit (T.obj (𝟙_ D))) ≫ (ρ_ X).hom = fst X (T.obj Y)
    rw [← Category.assoc, ← whiskerLeft_comp,
      toUnit_unique (T.map (toUnit Y) ≫ toUnit (T.obj (𝟙_ D))) (toUnit (T.obj Y)),
      SemiCartesianMonoidalCategory.fst_def,
      toUnit_unique (isTerminalTensorUnit.from (T.obj Y)) (toUnit (T.obj Y))]
  have heTopRight_inv :
      eTopRight.inv ≫ (leftStrength T X (𝟙_ D) ≫ T.map (ρ_ X).hom) = T.η.app X := by
    have hε : T.η.app (𝟙_ D) = Functor.LaxMonoidal.ε T.toFunctor := by
      simpa using (NatTrans.IsMonoidal.unit (τ := T.η))
    calc
      eTopRight.inv ≫ (leftStrength T X (𝟙_ D) ≫ T.map (ρ_ X).hom)
        = (ρ_ X).inv ≫ ((X ◁ T.η.app (𝟙_ D)) ≫ (T.η.app X ▷ T.obj (𝟙_ D))) ≫
            Functor.LaxMonoidal.μ T.toFunctor X (𝟙_ D) ≫ T.map (ρ_ X).hom := by
          simp [eTopRight, leftStrength_def, uIso, Category.assoc]
      _ = (ρ_ X).inv ≫ (T.η.app X ▷ 𝟙_ D) ≫ (T.obj X ◁ Functor.LaxMonoidal.ε T.toFunctor) ≫
            Functor.LaxMonoidal.μ T.toFunctor X (𝟙_ D) ≫ T.map (ρ_ X).hom := by
          rw [whisker_exchange, hε, Category.assoc]
      _ = T.η.app X ≫ (ρ_ (T.obj X)).inv ≫ (T.obj X ◁ Functor.LaxMonoidal.ε T.toFunctor) ≫
            Functor.LaxMonoidal.μ T.toFunctor X (𝟙_ D) ≫ T.map (ρ_ X).hom := by
          rw [← rightUnitor_inv_naturality_assoc]
      _ = T.η.app X := by
          rw [← Functor.LaxMonoidal.right_unitality T.toFunctor X, Iso.inv_hom_id,
            Category.comp_id]
  constructor
  · intro h
    refine h.of_iso (Iso.refl _) eTopRight (Iso.refl _) (Iso.refl _)
      (by simpa using heTopRight_hom) (by simp) ?_ (by simp)
    rw [Iso.refl_hom, Category.comp_id, ← heTopRight_inv, ← Category.assoc, Iso.hom_inv_id,
      Category.id_comp]
  · intro h
    refine h.of_iso (Iso.refl _) eTopRight.symm (Iso.refl _) (Iso.refl _)
      ?_ (by simp) ?_ (by simp)
    · rw [Iso.refl_hom, Category.id_comp, ← heTopRight_hom, Iso.symm_hom, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, heTopRight_inv]

end Section5Positivity

end Papers.arxiv_2303_14049
