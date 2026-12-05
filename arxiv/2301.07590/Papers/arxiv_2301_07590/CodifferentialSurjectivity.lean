module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Mizerka, Piotr W. Nowak, "On order
   units in the augmentation ideal", arXiv:2301.07590, https://arxiv.org/abs/2301.07590, DOI:
   https://doi.org/10.1090/proc/16699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MonoidAlgebra.AugmentationPower
public import Mathlib.Basic.Real.Star
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Surjectivity of the Codifferential Map on the Augmentation Ideal

This module formalizes Section 3 of Piotr Mizerka and
Piotr W. Nowak, *On order units in the augmentation ideal* (arXiv:2301.07590), characterizing
surjectivity of the matrix codifferential map `D : M_{|S| × |S|}(I[G]) → I[G]` for a finitely
generated group `G` with finite generating set `S` in terms of idempotence of the augmentation
ideal `I[G]` and injectivity on first group cohomology `H¹(G, M) → H¹(G, N)` for every inclusion
of a trivial `G`-module `M` into an `ℝ[G]`-module `N`.

## Main declarations (in `namespace Papers.arxiv_2301_07590`)

- **Codifferential map**: `augCodiffMap`, `augCodiffMap_def`, `val_augCodiffMap_apply`,
  `augCodiffMap_mem_augIdeal_pow_three`.
- **Dual translation representations**: `leftTranslateRepresentation`,
  `leftTranslateRepresentation_def`, `leftTranslateRepresentation_apply`, `leftTranslateRep`,
  `leftTranslateRep_def`, `leftTranslateRep_ρ_apply`, `rightTranslateRepresentation`,
  `rightTranslateRepresentation_def`, `rightTranslateRepresentation_apply`, `rightTranslateRep`,
  `rightTranslateRep_def`, `rightTranslateRep_ρ_apply`, `constInclusionLeftRep`,
  `constInclusionLeftRep_def`, `constInclusionLeftRep_apply`, `constInclusionLeftRep_injective`,
  `constInclusionRightRep`, `constInclusionRightRep_def`, `constInclusionRightRep_apply`,
  `constInclusionRightRep_injective`.
- **Equivalence of idempotence, cohomological injectivity, and surjectivity of `D`**:
  `injective_groupCohomology_H1_map_of_augIdeal_sq_eq_self`,
  `surjective_augCodiffMap_of_injective_groupCohomology_H1_map`,
  `augIdeal_sq_eq_self_of_surjective_augCodiffMap`, `tfae_augIdeal_idempotent`.
- **Direct algebraic surjectivity and applications**:
  `surjective_augCodiffMap_of_augIdeal_sq_eq_self`,
  `surjective_augCodiffMap_of_finite_abelianization`, `not_surjective_augCodiffMap_int`.

## Source correspondence

`main.tex`:
-  — `tfae_augIdeal_idempotent`,
  `injective_groupCohomology_H1_map_of_augIdeal_sq_eq_self`,
  `surjective_augCodiffMap_of_injective_groupCohomology_H1_map`,
  `augIdeal_sq_eq_self_of_surjective_augCodiffMap`, `not_surjective_augCodiffMap_int`.
-  — `surjective_augCodiffMap_of_augIdeal_sq_eq_self`,
  `surjective_augCodiffMap_of_finite_abelianization`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_07590

open CategoryTheory MonoidAlgebra
open scoped GroupStarAlgebra

/-! ### 1. The matrix codifferential map on the augmentation ideal -/

section AugCodiffMap

variable {G : Type*} [Group G]

/-- The `ℝ`-linear matrix codifferential map `D : M_{|S| × |S|}(I[G]) → I[G]` sending a matrix
`ξ` with entries in the augmentation ideal `augIdeal ℝ G` to
`∑ s : S, ∑ t : S, star (1 - single s 1) * ξ s t * (1 - single t 1)` (under
`open scoped GroupStarAlgebra`). -/
noncomputable def augCodiffMap (S : Finset G) :
    Matrix S S (augIdeal ℝ G) →ₗ[ℝ] augIdeal ℝ G where
  toFun ξ :=
    ⟨∑ s : S, ∑ t : S,
      star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) * (ξ s t : MonoidAlgebra ℝ G) *
        ((1 : MonoidAlgebra ℝ G) - single (t : G) 1),
      sum_mem fun _ _ ↦ sum_mem fun t _ ↦
        (augIdeal ℝ G).mul_mem_left _ (one_sub_single_mem_augIdeal (t : G))⟩
  map_add' ξ η := by
    apply Subtype.ext
    change ∑ s : S, ∑ t : S,
        star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) *
          ((ξ s t : MonoidAlgebra ℝ G) + (η s t : MonoidAlgebra ℝ G)) *
          ((1 : MonoidAlgebra ℝ G) - single (t : G) 1) =
      (∑ s : S, ∑ t : S,
        star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) * (ξ s t : MonoidAlgebra ℝ G) *
          ((1 : MonoidAlgebra ℝ G) - single (t : G) 1)) +
      (∑ s : S, ∑ t : S,
        star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) * (η s t : MonoidAlgebra ℝ G) *
          ((1 : MonoidAlgebra ℝ G) - single (t : G) 1))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_add, add_mul]
  map_smul' r ξ := by
    apply Subtype.ext
    change ∑ s : S, ∑ t : S,
        star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) *
          (r • (ξ s t : MonoidAlgebra ℝ G)) *
          ((1 : MonoidAlgebra ℝ G) - single (t : G) 1) =
      r • ∑ s : S, ∑ t : S,
        star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) * (ξ s t : MonoidAlgebra ℝ G) *
          ((1 : MonoidAlgebra ℝ G) - single (t : G) 1)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]

/-- Definitional expansion of `augCodiffMap` as an element of `augIdeal ℝ G`. -/
theorem augCodiffMap_def (S : Finset G) (ξ : Matrix S S (augIdeal ℝ G)) :
    augCodiffMap S ξ =
      ⟨∑ s : S, ∑ t : S,
        star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) * (ξ s t : MonoidAlgebra ℝ G) *
          ((1 : MonoidAlgebra ℝ G) - single (t : G) 1),
        sum_mem fun _ _ ↦ sum_mem fun t _ ↦
          (augIdeal ℝ G).mul_mem_left _ (one_sub_single_mem_augIdeal (t : G))⟩ := by
  rfl

/-- Underlying value in `MonoidAlgebra ℝ G` of `augCodiffMap S ξ`. -/
@[simp, grind =]
theorem val_augCodiffMap_apply (S : Finset G) (ξ : Matrix S S (augIdeal ℝ G)) :
    (augCodiffMap S ξ : MonoidAlgebra ℝ G) =
      ∑ s : S, ∑ t : S,
        star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) * (ξ s t : MonoidAlgebra ℝ G) *
          ((1 : MonoidAlgebra ℝ G) - single (t : G) 1) := by
  rfl

/-- Every value of `augCodiffMap S` lies in the third power `augIdeal ℝ G ^ 3`. -/
theorem augCodiffMap_mem_augIdeal_pow_three (S : Finset G) (ξ : Matrix S S (augIdeal ℝ G)) :
    (augCodiffMap S ξ : MonoidAlgebra ℝ G) ∈ augIdeal ℝ G ^ 3 := by
  rw [val_augCodiffMap_apply]
  refine sum_mem fun s _ ↦ sum_mem fun t _ ↦ ?_
  have hpow : augIdeal ℝ G ^ 3 = augIdeal ℝ G * augIdeal ℝ G * augIdeal ℝ G := by
    rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, Ideal.IsTwoSided.pow_add, Ideal.IsTwoSided.pow_add,
      Submodule.pow_one]
  rw [hpow]
  exact Ideal.mul_mem_mul
    (Ideal.mul_mem_mul (star_mem_augIdeal (one_sub_single_mem_augIdeal (s : G))) (ξ s t).2)
    (one_sub_single_mem_augIdeal (t : G))

end AugCodiffMap

/-! ### 2. Dual translation representations on `G → ℝ` -/

section DualRepresentations

variable (G : Type) [Group G]

/-- Left-translation `G`-representation on the algebraic dual `G → ℝ` of `ℝ[G]`, sending `g` and
`φ` to `fun x ↦ φ (g⁻¹ * x)`. -/
noncomputable def leftTranslateRepresentation : Representation ℝ G (G → ℝ) where
  toFun g :=
    { toFun φ x := φ (g⁻¹ * x)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    ext φ x
    simp
  map_mul' g h := by
    ext φ x
    simp [mul_assoc]

/-- Definitional expansion of `leftTranslateRepresentation`. -/
theorem leftTranslateRepresentation_def (g : G) (φ : G → ℝ) :
    leftTranslateRepresentation G g φ = fun x ↦ φ (g⁻¹ * x) := by
  rfl

/-- Pointwise evaluation of `leftTranslateRepresentation`. -/
@[simp, grind =]
theorem leftTranslateRepresentation_apply (g : G) (φ : G → ℝ) (x : G) :
    leftTranslateRepresentation G g φ x = φ (g⁻¹ * x) := by
  rfl

/-- Bundled `Rep ℝ G` object for the left-translation representation on `G → ℝ`. -/
@[expose] noncomputable def leftTranslateRep : Rep ℝ G :=
  Rep.of (leftTranslateRepresentation G)

/-- Definitional expansion of `leftTranslateRep`. -/
theorem leftTranslateRep_def :
    leftTranslateRep G = Rep.of (leftTranslateRepresentation G) := by
  rfl

/-- Action formula for `leftTranslateRep`. -/
@[simp, grind =]
theorem leftTranslateRep_ρ_apply (g : G) (φ : G → ℝ) (x : G) :
    ((leftTranslateRep G).ρ g φ) x = φ (g⁻¹ * x) := by
  rfl

/-- Right-translation (left) `G`-representation on the algebraic dual `G → ℝ` of `ℝ[G]`, sending
`g` and `φ` to `fun x ↦ φ (x * g)`. -/
noncomputable def rightTranslateRepresentation : Representation ℝ G (G → ℝ) where
  toFun g :=
    { toFun φ x := φ (x * g)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    ext φ x
    simp
  map_mul' g h := by
    ext φ x
    simp [mul_assoc]

/-- Definitional expansion of `rightTranslateRepresentation`. -/
theorem rightTranslateRepresentation_def (g : G) (φ : G → ℝ) :
    rightTranslateRepresentation G g φ = fun x ↦ φ (x * g) := by
  rfl

/-- Pointwise evaluation of `rightTranslateRepresentation`. -/
@[simp, grind =]
theorem rightTranslateRepresentation_apply (g : G) (φ : G → ℝ) (x : G) :
    rightTranslateRepresentation G g φ x = φ (x * g) := by
  rfl

/-- Bundled `Rep ℝ G` object for the right-translation (left) representation on `G → ℝ`. -/
@[expose] noncomputable def rightTranslateRep : Rep ℝ G :=
  Rep.of (rightTranslateRepresentation G)

/-- Definitional expansion of `rightTranslateRep`. -/
theorem rightTranslateRep_def :
    rightTranslateRep G = Rep.of (rightTranslateRepresentation G) := by
  rfl

/-- Action formula for `rightTranslateRep`. -/
@[simp, grind =]
theorem rightTranslateRep_ρ_apply (g : G) (φ : G → ℝ) (x : G) :
    ((rightTranslateRep G).ρ g φ) x = φ (x * g) := by
  rfl

/-- Canonical inclusion of the trivial `G`-module `ℝ` as constant functions in
`leftTranslateRep G`. -/
noncomputable def constInclusionLeftRep :
    Rep.trivial ℝ G ℝ ⟶ leftTranslateRep G :=
  Rep.ofHom
    { toFun c _ := c
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      isIntertwining' g := by
        ext c
        simp [leftTranslateRepresentation_apply] }

/-- Definitional expansion of `constInclusionLeftRep`. -/
theorem constInclusionLeftRep_def (c : ℝ) :
    (constInclusionLeftRep G).hom c = fun _ ↦ c := by
  rfl

/-- Evaluation of `constInclusionLeftRep` on a scalar `c : ℝ`. -/
@[simp, grind =]
theorem constInclusionLeftRep_apply (c : ℝ) (x : G) :
    ((constInclusionLeftRep G).hom c) x = c := by
  rfl

/-- The inclusion of constant functions into `leftTranslateRep G` is injective. -/
theorem constInclusionLeftRep_injective :
    Function.Injective (constInclusionLeftRep G).hom := by
  intro c₁ c₂ h
  exact congrFun h 1

/-- Canonical inclusion of the trivial `G`-module `ℝ` as constant functions in
`rightTranslateRep G`. -/
noncomputable def constInclusionRightRep :
    Rep.trivial ℝ G ℝ ⟶ rightTranslateRep G :=
  Rep.ofHom
    { toFun c _ := c
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      isIntertwining' g := by
        ext c
        simp [rightTranslateRepresentation_apply] }

/-- Definitional expansion of `constInclusionRightRep`. -/
theorem constInclusionRightRep_def (c : ℝ) :
    (constInclusionRightRep G).hom c = fun _ ↦ c := by
  rfl

/-- Evaluation of `constInclusionRightRep` on a scalar `c : ℝ`. -/
@[simp, grind =]
theorem constInclusionRightRep_apply (c : ℝ) (x : G) :
    ((constInclusionRightRep G).hom c) x = c := by
  rfl

/-- The inclusion of constant functions into `rightTranslateRep G` is injective. -/
theorem constInclusionRightRep_injective :
    Function.Injective (constInclusionRightRep G).hom := by
  intro c₁ c₂ h
  exact congrFun h 1

end DualRepresentations

/-! ### 3. Equivalence of idempotence, cohomological injectivity, and surjectivity of `D` -/

section Equivalence

/-- If `augIdeal ℝ G` is idempotent, then for any inclusion `ι : M ⟶ N` of a trivial
`G`-representation `M` into a `G`-representation `N`, the induced map on first group cohomology
`H¹(G, M) → H¹(G, N)` is injective. -/
theorem injective_groupCohomology_H1_map_of_augIdeal_sq_eq_self
    {G : Type} [Group G] (hidemp : augIdeal ℝ G ^ 2 = augIdeal ℝ G)
    (M N : Rep ℝ G) [M.IsTrivial] (ι : M ⟶ N) (hι : Function.Injective ι.hom) :
    Function.Injective (groupCohomology.map (MonoidHom.id G) ι 1) := by
  rw [show (groupCohomology.map (MonoidHom.id G) ι 1 : _ → _) =
      (groupCohomology.map (MonoidHom.id G) ι 1).hom from rfl,
    injective_iff_map_eq_zero]
  intro x hx
  induction x using groupCohomology.H1_induction_on with | @h z =>
  change groupCohomology.map (MonoidHom.id G) ι 1 (groupCohomology.H1π M z) = 0 at hx
  rw [groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_eq_zero_iff] at hx
  rcases hx with ⟨n, hn⟩
  have hcob (g : G) : N.ρ g n - n = ι.hom (z g) := by
    have hg := congrFun hn g
    exact hg
  have halg_one_sub (g : G) :
      N.ρ.asAlgebraHom ((1 : MonoidAlgebra ℝ G) - single g 1) n = -ι.hom (z g) := by
    rw [map_sub, map_one, Representation.asAlgebraHom_single_one]
    change n - N.ρ g n = -ι.hom (z g)
    rw [← neg_sub, hcob g]
  have halg_prod (g h : G) :
      N.ρ.asAlgebraHom
          (((1 : MonoidAlgebra ℝ G) - single g 1) * ((1 : MonoidAlgebra ℝ G) - single h 1)) n =
        0 := by
    rw [map_mul, mul_apply_eq_comp, halg_one_sub h, map_neg, map_sub, map_one,
      Representation.asAlgebraHom_single_one]
    change -(ι.hom (z h) - N.ρ g (ι.hom (z h))) = 0
    rw [← Rep.hom_comm_apply ι g (z h), Representation.isTrivial_apply M.ρ g (z h), sub_self,
      neg_zero]
  have halg_sq (y : MonoidAlgebra ℝ G) (hy : y ∈ augIdeal ℝ G ^ 2) :
      N.ρ.asAlgebraHom y n = 0 := by
    have hy' : y ∈ ((augIdeal ℝ G) ^ 2).restrictScalars ℝ := hy
    rw [augIdeal_pow_restrictScalars_eq_span ℝ G (by decide : 1 ≤ 2)] at hy'
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
      (fun c u _ hu ↦ by rw [map_smul, LinearMap.smul_apply, hu, smul_zero]) hy'
    rintro _ ⟨w, rfl⟩
    dsimp only
    have hexp : augWordProd ℝ w =
        ((1 : MonoidAlgebra ℝ G) - single (w 0) 1) *
          ((1 : MonoidAlgebra ℝ G) - single (w 1) 1) := by
      rw [augWordProd_succ, augWordProd_succ, augWordProd_zero, mul_one]
      rfl
    rw [hexp]
    exact halg_prod (w 0) (w 1)
  have hz0 : z = 0 := by
    ext g
    have hmem : (1 : MonoidAlgebra ℝ G) - single g 1 ∈ augIdeal ℝ G ^ 2 := by
      rw [hidemp]
      exact one_sub_single_mem_augIdeal g
    have h0 := halg_sq _ hmem
    rw [halg_one_sub g, neg_eq_zero] at h0
    exact hι (h0.trans (map_zero ι.hom).symm)
  rw [hz0, map_zero]

/-- If `ι : M ⟶ N` embeds a trivial `G`-module `M` into `N` injectively on `H¹`, and `v : N` has
coboundary `N.ρ s v - v` in the range of `ι` for every generator `s` in a generating set `S` of
`G`, then `v` is `G`-invariant. -/
private lemma fixed_of_coboundary_mem_range_on_generators
    {G : Type} [Group G] {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {M N : Rep ℝ G} [M.IsTrivial] (ι : M ⟶ N) (hι : Function.Injective ι.hom)
    (hH1 : Function.Injective (groupCohomology.map (MonoidHom.id G) ι 1))
    (v : N) (hv : ∀ s ∈ S, ∃ c : M, N.ρ s v - v = ι.hom c) (g : G) :
    N.ρ g v = v := by
  classical
  let H : Subgroup G :=
    { carrier := {h : G | ∃ c : M, N.ρ h v - v = ι.hom c}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro a b ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
        refine ⟨c₂ + c₁, ?_⟩
        have hstep : N.ρ (a * b) v - v = N.ρ a (N.ρ b v - v) + (N.ρ a v - v) := by
          rw [map_mul, mul_apply_eq_comp, map_sub]
          abel
        rw [hstep, hc₂, hc₁, ← Rep.hom_comm_apply ι a c₂,
          Representation.isTrivial_apply M.ρ a c₂, map_add]
      inv_mem' := by
        rintro a ⟨c, hc⟩
        refine ⟨-c, ?_⟩
        have hstep := congrArg (N.ρ a⁻¹) hc
        rw [map_sub, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
          one_apply_eq_self, ← Rep.hom_comm_apply ι a⁻¹ c,
          Representation.isTrivial_apply M.ρ a⁻¹ c] at hstep
        rw [map_neg, ← hstep, neg_sub] }
  have hHtop : H = ⊤ := by
    rw [eq_top_iff, ← hS, Subgroup.closure_le]
    intro s hs
    exact hv s hs
  have hall : ∀ h : G, ∃ c : M, N.ρ h v - v = ι.hom c := fun h ↦ by
    have : h ∈ H := hHtop ▸ Subgroup.mem_top h
    exact this
  let zfun : G → M := fun h ↦ (hall h).choose
  have hzfun (h : G) : N.ρ h v - v = ι.hom (zfun h) := (hall h).choose_spec
  have hzcoc : zfun ∈ groupCohomology.cocycles₁ M := by
    rw [groupCohomology.mem_cocycles₁_iff]
    intro a b
    apply hι
    rw [map_add, Rep.hom_comm_apply ι a (zfun b), ← hzfun (a * b), ← hzfun b, ← hzfun a,
      map_mul, mul_apply_eq_comp, map_sub]
    abel
  let z : groupCohomology.cocycles₁ M := ⟨zfun, hzcoc⟩
  have hmap0 : groupCohomology.map (MonoidHom.id G) ι 1 (groupCohomology.H1π M z) = 0 := by
    rw [groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_eq_zero_iff]
    refine ⟨v, funext fun h ↦ ?_⟩
    exact hzfun h
  have hπ0 : groupCohomology.H1π M z = 0 :=
    hH1 (hmap0.trans (map_zero (groupCohomology.map (MonoidHom.id G) ι 1).hom).symm)
  rw [groupCohomology.H1π_eq_zero_iff, groupCohomology.coboundaries₁_eq_bot_of_isTrivial M,
    Submodule.mem_bot] at hπ0
  have hzg : zfun g = 0 := congrFun hπ0 g
  have hsub := hzfun g
  rw [hzg, map_zero, sub_eq_zero] at hsub
  exact hsub

/-- Canonical `ℝ`-linear projection from `MonoidAlgebra ℝ G` onto `augIdeal ℝ G` sending `x` to
`x - single 1 (MonoidAlgebra.augmentation ℝ G x)`. -/
private noncomputable def augProject {G : Type*} [Group G] :
    MonoidAlgebra ℝ G →ₗ[ℝ] augIdeal ℝ G where
  toFun x :=
    ⟨x - single 1 (MonoidAlgebra.augmentation ℝ G x), by
      rw [mem_augIdeal_iff, map_sub, MonoidAlgebra.augmentation_single, sub_self]⟩
  map_add' x y := by
    apply Subtype.ext
    change (x + y) - single 1 (MonoidAlgebra.augmentation ℝ G (x + y)) =
      (x - single 1 (MonoidAlgebra.augmentation ℝ G x)) +
        (y - single 1 (MonoidAlgebra.augmentation ℝ G y))
    rw [map_add, single_add]
    abel
  map_smul' r x := by
    apply Subtype.ext
    change r • x - single 1 (MonoidAlgebra.augmentation ℝ G (r • x)) =
      r • (x - single 1 (MonoidAlgebra.augmentation ℝ G x))
    have hsmul :
        MonoidAlgebra.augmentation ℝ G (r • x) =
          r * MonoidAlgebra.augmentation ℝ G x := by
      have hmul : r • x = single 1 r * x := by
        calc
          r • x = r • (single (1 : G) (1 : ℝ) * x) := by rw [← one_def, one_mul]
          _ = (r • single (1 : G) (1 : ℝ)) * x := (smul_mul_assoc r _ x).symm
          _ = single 1 r * x := by rw [smul_single, smul_eq_mul, mul_one]
      rw [hmul, map_mul, MonoidAlgebra.augmentation_single]
    rw [hsmul, smul_sub, smul_single, smul_eq_mul]

/-- If the induced map on `H¹` is injective for every inclusion `ι : M ⟶ N` of a trivial
`G`-representation `M` into an `ℝ`-linear `G`-representation `N`, then the matrix codifferential
`augCodiffMap S` is surjective for any finite generating set `S` of `G`. -/
theorem surjective_augCodiffMap_of_injective_groupCohomology_H1_map
    {G : Type} [Group G] {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    (hH1 : ∀ (M N : Rep ℝ G) [M.IsTrivial] (ι : M ⟶ N),
      Function.Injective ι.hom →
        Function.Injective (groupCohomology.map (MonoidHom.id G) ι 1)) :
    Function.Surjective (augCodiffMap S) := by
  classical
  rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
  intro Φ hΦ
  have hΦ_eval (ξ : Matrix S S (augIdeal ℝ G)) : Φ (augCodiffMap S ξ) = 0 := by
    have h := LinearMap.congr_fun hΦ ξ
    simpa [LinearMap.dualMap_apply] using h
  let φ_lin : MonoidAlgebra ℝ G →ₗ[ℝ] ℝ := Φ.comp augProject
  have hφ_on_aug (x : augIdeal ℝ G) : φ_lin (x : MonoidAlgebra ℝ G) = Φ x := by
    have hproj : augProject (x : MonoidAlgebra ℝ G) = x := by
      apply Subtype.ext
      change (x : MonoidAlgebra ℝ G) -
          single 1 (MonoidAlgebra.augmentation ℝ G (x : MonoidAlgebra ℝ G)) =
        (x : MonoidAlgebra ℝ G)
      rw [mem_augIdeal_iff.mp x.2, single_zero, sub_zero]
    exact congrArg Φ hproj
  let φ : G → ℝ := fun g ↦ φ_lin (single g 1)
  have hφ_one : φ 1 = 0 := by
    have hproj1 : augProject (single (1 : G) (1 : ℝ)) = 0 := by
      apply Subtype.ext
      change single (1 : G) (1 : ℝ) -
          single 1 (MonoidAlgebra.augmentation ℝ G (single 1 1)) = 0
      rw [MonoidAlgebra.augmentation_single, sub_self]
    exact (congrArg Φ hproj1).trans (map_zero Φ)
  have hker_triple (s t : S) (g : G) :
      φ_lin (star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) *
          ((1 : MonoidAlgebra ℝ G) - single g 1) *
          ((1 : MonoidAlgebra ℝ G) - single (t : G) 1)) = 0 := by
    let ξ : Matrix S S (augIdeal ℝ G) :=
      Matrix.of fun s' t' ↦
        if s' = s ∧ t' = t then ⟨1 - single g 1, one_sub_single_mem_augIdeal g⟩ else 0
    have hval : (augCodiffMap S ξ : MonoidAlgebra ℝ G) =
        star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) *
          ((1 : MonoidAlgebra ℝ G) - single g 1) *
          ((1 : MonoidAlgebra ℝ G) - single (t : G) 1) := by
      rw [val_augCodiffMap_apply]
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single t]
        · simp [ξ]
        · intro t' _ ht'
          simp [ξ, ht']
        · intro ht
          exact absurd (Finset.mem_univ t) ht
      · intro s' _ hs'
        refine Finset.sum_eq_zero fun t' _ ↦ ?_
        simp [ξ, hs']
      · intro hs
        exact absurd (Finset.mem_univ s) hs
    rw [← hval, hφ_on_aug, hΦ_eval ξ]
  let ψ : G → G → ℝ := fun s x ↦ φ x - φ (s⁻¹ * x)
  have hψ_const_step (s : S) (t : S) (g : G) :
      ψ (s : G) (g * (t : G)) - ψ (s : G) g = ψ (s : G) (t : G) - ψ (s : G) 1 := by
    have h0 := hker_triple s t g
    have hstar : star ((1 : MonoidAlgebra ℝ G) - single (s : G) 1) =
        (1 : MonoidAlgebra ℝ G) - single (s : G)⁻¹ 1 := by
      rw [star_sub, star_one, star_single_of_group, star_one]
    rw [hstar] at h0
    have hexp :
        ((1 : MonoidAlgebra ℝ G) - single (s : G)⁻¹ 1) *
            ((1 : MonoidAlgebra ℝ G) - single g 1) *
            ((1 : MonoidAlgebra ℝ G) - single (t : G) 1) =
          (single 1 1 - single (t : G) 1) - (single g 1 - single (g * (t : G)) 1) -
            (single (s : G)⁻¹ 1 - single ((s : G)⁻¹ * (t : G)) 1) +
            (single ((s : G)⁻¹ * g) 1 - single ((s : G)⁻¹ * g * (t : G)) 1) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, single_mul_single, one_def]
      abel
    rw [hexp, map_add, map_sub, map_sub, map_sub, map_sub, map_sub, map_sub] at h0
    change (φ 1 - φ (t : G)) - (φ g - φ (g * (t : G))) -
        (φ (s : G)⁻¹ - φ ((s : G)⁻¹ * (t : G))) +
        (φ ((s : G)⁻¹ * g) - φ ((s : G)⁻¹ * g * (t : G))) = 0 at h0
    simp only [ψ, mul_one]
    rw [mul_assoc] at h0
    linarith
  have hψ_const (s : S) (x : G) : ψ (s : G) x = ψ (s : G) 1 := by
    have hfix := fixed_of_coboundary_mem_range_on_generators hS (constInclusionRightRep G)
      (constInclusionRightRep_injective G)
      (hH1 _ _ (constInclusionRightRep G) (constInclusionRightRep_injective G))
      (ψ (s : G))
      (fun t ht ↦ ⟨ψ (s : G) t - ψ (s : G) 1, funext fun g ↦ hψ_const_step s ⟨t, ht⟩ g⟩) x
    have h1 := congrFun hfix 1
    simpa [one_mul] using h1
  have hφ_const (x : G) : φ x = φ 1 := by
    have hfix := fixed_of_coboundary_mem_range_on_generators hS (constInclusionLeftRep G)
      (constInclusionLeftRep_injective G)
      (hH1 _ _ (constInclusionLeftRep G) (constInclusionLeftRep_injective G))
      φ
      (fun s hs ↦ ⟨-ψ s 1, funext fun g ↦ by
        have hgs := hψ_const ⟨s, hs⟩ g
        change φ (s⁻¹ * g) - φ g = -ψ s 1
        simp only [ψ] at hgs ⊢
        linarith⟩) x⁻¹
    have h1 := congrFun hfix 1
    simpa [inv_inv, mul_one] using h1
  have hφ_lin_zero (x : MonoidAlgebra ℝ G) : φ_lin x = 0 := by
    induction x using induction_linear with
    | zero => exact map_zero φ_lin
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
    | single g r =>
      have hsingle : single g r = r • single g (1 : ℝ) := by
        rw [smul_single, smul_eq_mul, mul_one]
      rw [hsingle, map_smul, show φ_lin (single g 1) = φ g from rfl, hφ_const g, hφ_one, smul_zero]
  ext x
  rw [← hφ_on_aug x, hφ_lin_zero x.1, LinearMap.zero_apply]

/-- If the matrix codifferential `augCodiffMap S` is surjective, then `augIdeal ℝ G` is
idempotent (`augIdeal ℝ G ^ 2 = augIdeal ℝ G`). -/
theorem augIdeal_sq_eq_self_of_surjective_augCodiffMap
    {G : Type*} [Group G] {S : Finset G} (hsurj : Function.Surjective (augCodiffMap S)) :
    augIdeal ℝ G ^ 2 = augIdeal ℝ G := by
  refine le_antisymm (Ideal.pow_le_self two_ne_zero) ?_
  intro x hx
  obtain ⟨ξ, hξ⟩ := hsurj ⟨x, hx⟩
  have hxval : x = (augCodiffMap S ξ : MonoidAlgebra ℝ G) := (congrArg Subtype.val hξ).symm
  rw [hxval]
  exact Ideal.pow_le_pow_right (by decide : 2 ≤ 3) (augCodiffMap_mem_augIdeal_pow_three S ξ)

/-- Equivalence for a group `G` generated by a finite set `S : Finset G` between:
1. idempotence of the augmentation ideal `(augIdeal ℝ G) ^ 2 = augIdeal ℝ G`,
2. injectivity on first group cohomology `H¹(G, M) → H¹(G, N)` for every inclusion `ι : M ⟶ N` of
   a trivial `G`-representation `M` into an `ℝ`-linear `G`-representation `N`, and
3. surjectivity of the matrix codifferential `augCodiffMap S : M_{|S| × |S|}(I[G]) → I[G]`. -/
theorem tfae_augIdeal_idempotent {G : Type} [Group G] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    List.TFAE
      [ augIdeal ℝ G ^ 2 = augIdeal ℝ G,
        ∀ (M N : Rep ℝ G) [M.IsTrivial] (ι : M ⟶ N),
          Function.Injective ι.hom →
            Function.Injective (groupCohomology.map (MonoidHom.id G) ι 1),
        Function.Surjective (augCodiffMap S) ] := by
  tfae_have 1 → 2 := fun h M N _ ι hι ↦
    injective_groupCohomology_H1_map_of_augIdeal_sq_eq_self h M N ι hι
  tfae_have 2 → 3 := surjective_augCodiffMap_of_injective_groupCohomology_H1_map hS
  tfae_have 3 → 1 := augIdeal_sq_eq_self_of_surjective_augCodiffMap
  tfae_finish

end Equivalence

/-! ### 4. Direct algebraic surjectivity and consequences -/

section DirectSurjectivity

/-- Direct algebraic proof that if `S : Finset G` generates `G` and `augIdeal ℝ G` is idempotent,
then `augCodiffMap S` is surjective (via `I[G] = I[G]^3` and the matrix factorization of
`I[G]^(1 + 2)`). -/
theorem surjective_augCodiffMap_of_augIdeal_sq_eq_self
    {G : Type*} [Group G] {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    (hidemp : augIdeal ℝ G ^ 2 = augIdeal ℝ G) :
    Function.Surjective (augCodiffMap S) := by
  intro ⟨x, hx⟩
  have hx3 : x ∈ augIdeal ℝ G ^ (1 + 2) := by
    rw [augIdeal_pow_eq_self_of_sq_eq_self hidemp (by decide : 1 ≤ 1 + 2)]
    exact hx
  obtain ⟨ξ, hξmem, hxrepr⟩ := exists_matrix_repr_of_mem_augIdeal_pow_add_two hS 1 hx3
  refine ⟨Matrix.of fun s t ↦ ⟨ξ s t, by simpa only [Submodule.pow_one] using hξmem s t⟩, ?_⟩
  apply Subtype.ext
  simpa only [val_augCodiffMap_apply, Matrix.of_apply] using hxrepr.symm

/-- If `G` has finite abelianization and `S : Finset G` generates `G`, then the matrix
codifferential `augCodiffMap S` is surjective. -/
theorem surjective_augCodiffMap_of_finite_abelianization
    {G : Type*} [Group G] [Finite (Group.Abelianization G)]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    Function.Surjective (augCodiffMap S) :=
  surjective_augCodiffMap_of_augIdeal_sq_eq_self hS augIdeal_sq_eq_self_of_finite_abelianization

/-- For `G = Multiplicative ℤ`, the matrix codifferential `augCodiffMap S` is never surjective for
any finite subset `S : Finset (Multiplicative ℤ)`. -/
theorem not_surjective_augCodiffMap_int (S : Finset (Multiplicative ℤ)) :
    ¬ Function.Surjective (augCodiffMap S) :=
  fun hsurj ↦ augIdeal_sq_ne_self_int (augIdeal_sq_eq_self_of_surjective_augCodiffMap hsurj)

end DirectSurjectivity

end Papers.arxiv_2301_07590
