module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitry Leites, Irina Shchepochkina,
   "Supertraces on queerified algebras", arXiv:2302.11857, https://arxiv.org/abs/2302.11857v1,
   DOI: https://doi.org/10.1007/s40598-023-00232-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Graded-Simple Associative Algebras, Supercenters, and Quotient Lie Superalgebras

Foundational graded-ring and Lie-superalgebra infrastructure for Section 3.1, Theorem 3.1.1
(`\label{ThM}`, `[Mon, Th. 3.8]`, with condition `\label{Cond}`) of Dimitry Leites and Irina
Shchepochkina, *"Supertraces on queerified algebras"* (`arXiv:2302.11857v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2302_11857.IsGradedTwoSidedIdeal`,
  `Papers.arxiv_2302_11857.IsGradedSimpleAlgebra`:
  `ZMod 2`-graded two-sided ideals and `ZMod 2`-graded simplicity of an associative algebra
  `(A, 𝒜)`, plus `isGradedSimpleAlgebra_of_isSimpleRing`.
- `Papers.arxiv_2302_11857.IsGradedLieIdeal`,
  `Papers.arxiv_2302_11857.IsAbelianLieSuperalgebra`,
  `Papers.arxiv_2302_11857.IsSimpleLieSuperalgebra`:
  graded Lie ideals, abelianness, and simplicity for Lie superalgebras `(L, ℒ)`.
- `Papers.arxiv_2302_11857.quotGrading`,
  `Papers.arxiv_2302_11857.quotDecomposition`,
  `Papers.arxiv_2302_11857.quotLieSuperalgebra`,
  `Papers.arxiv_2302_11857.isSimpleLieSuperalgebra_quot_of_dichotomy`:
  quotient Lie superalgebra `(L ⧸ K, quotGrading ℒ K)` by a graded Lie ideal `K` and dichotomy
  transfer of simplicity.
- `Papers.arxiv_2302_11857.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero`,
  `Papers.arxiv_2302_11857.eq_zero_of_forall_mul_mul_self_eq_zero`:
  graded primeness and graded semiprimeness of graded-simple associative algebras.
- `Papers.arxiv_2302_11857.centerSubmodule_le_zero`,
  `Papers.arxiv_2302_11857.mem_centerSubmodule_iff_mem_center_and_zero`,
  `Papers.arxiv_2302_11857.exists_inv_of_mem_centerSubmodule`,
  `Papers.arxiv_2302_11857.mem_centerSubmodule_of_mem_zero_of_forall_lie_lie_eq_zero`,
  `Papers.arxiv_2302_11857.eq_zero_of_mem_one_of_forall_bracket_bracket_eq_zero`,
  `Papers.arxiv_2302_11857.centralizerSubmodule_derivedSubmodule_eq_centerSubmodule`:
  supercenter field structure in characteristic `≠ 2`, double-commutator characterizations, and
  centralizer of `[A, A]_s`.

## Source correspondence

- `main.tex` (`arXiv:2302.11857v1`):
  Section 3.1, Theorem 3.1.1 (`\label{ThM}`, lines 261–268; `\label{Cond}`, line 265).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_11857

public section

open scoped DirectSum
open Superalgebra LieSuperalgebra

/-! ### Graded two-sided ideals, graded simplicity, and Lie superalgebra simplicity -/

section Defs

section GradedSimple

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]

/-- A two-sided ideal `I : TwoSidedIdeal A` is `ZMod 2`-graded with respect to `𝒜` if it is
stable under all homogeneous projections `proj 𝒜 i`. -/
@[expose]
def IsGradedTwoSidedIdeal (I : TwoSidedIdeal A) : Prop :=
  ∀ (i : ZMod 2), ∀ x ∈ I, proj 𝒜 i x ∈ I

/-- Definitional unfolding of `IsGradedTwoSidedIdeal 𝒜 I`. -/
theorem isGradedTwoSidedIdeal_def (I : TwoSidedIdeal A) :
    IsGradedTwoSidedIdeal 𝒜 I = (∀ (i : ZMod 2), ∀ x ∈ I, proj 𝒜 i x ∈ I) := rfl

/-- Characterization of `IsGradedTwoSidedIdeal 𝒜 I`. -/
@[simp, grind =]
theorem isGradedTwoSidedIdeal_iff {I : TwoSidedIdeal A} :
    IsGradedTwoSidedIdeal 𝒜 I ↔ ∀ (i : ZMod 2), ∀ x ∈ I, proj 𝒜 i x ∈ I := Iff.rfl

/-- An associative `ZMod 2`-graded `R`-algebra `(A, 𝒜)` is graded simple if `A` is nontrivial and
every `ZMod 2`-graded two-sided ideal of `A` is either `⊥` or `⊤`. -/
@[expose]
def IsGradedSimpleAlgebra : Prop :=
  Nontrivial A ∧ ∀ I : TwoSidedIdeal A, IsGradedTwoSidedIdeal 𝒜 I → I = ⊥ ∨ I = ⊤

/-- Definitional unfolding of `IsGradedSimpleAlgebra 𝒜`. -/
theorem isGradedSimpleAlgebra_def :
    IsGradedSimpleAlgebra 𝒜 =
      (Nontrivial A ∧ ∀ I : TwoSidedIdeal A, IsGradedTwoSidedIdeal 𝒜 I → I = ⊥ ∨ I = ⊤) := rfl

/-- Characterization of `IsGradedSimpleAlgebra 𝒜`. -/
@[simp, grind =]
theorem isGradedSimpleAlgebra_iff :
    IsGradedSimpleAlgebra 𝒜 ↔
      Nontrivial A ∧ ∀ I : TwoSidedIdeal A, IsGradedTwoSidedIdeal 𝒜 I → I = ⊥ ∨ I = ⊤ := Iff.rfl

/-- Every ungraded simple ring `[IsSimpleRing A]` is `ZMod 2`-graded simple. -/
theorem isGradedSimpleAlgebra_of_isSimpleRing [IsSimpleRing A] : IsGradedSimpleAlgebra 𝒜 :=
  ⟨inferInstance, fun I _ ↦ IsSimpleOrder.eq_bot_or_eq_top I⟩

end GradedSimple

section LieSuperSimplicity

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- A submodule `U : Submodule R L` is a graded Lie ideal of `(L, ℒ)` if it is a graded
submodule closed under left superbracketing `[L, U]_s ⊆ U`. -/
@[expose]
def IsGradedLieIdeal (U : Submodule R L) : Prop :=
  IsGradedSubmodule ℒ U ∧ ∀ x : L, ∀ u ∈ U, LieSuperalgebra.bracket ℒ x u ∈ U

/-- Definitional unfolding of `IsGradedLieIdeal ℒ U`. -/
theorem isGradedLieIdeal_def (U : Submodule R L) :
    IsGradedLieIdeal ℒ U =
      (IsGradedSubmodule ℒ U ∧ ∀ x : L, ∀ u ∈ U, LieSuperalgebra.bracket ℒ x u ∈ U) := rfl

/-- Characterization of `IsGradedLieIdeal ℒ U`. -/
@[simp, grind =]
theorem isGradedLieIdeal_iff {U : Submodule R L} :
    IsGradedLieIdeal ℒ U ↔
      IsGradedSubmodule ℒ U ∧ ∀ x : L, ∀ u ∈ U, LieSuperalgebra.bracket ℒ x u ∈ U := Iff.rfl

/-- A Lie superalgebra `(L, ℒ)` is abelian if all superbrackets vanish. -/
@[expose]
def IsAbelianLieSuperalgebra : Prop :=
  ∀ x y : L, LieSuperalgebra.bracket ℒ x y = 0

/-- Definitional unfolding of `IsAbelianLieSuperalgebra ℒ`. -/
theorem isAbelianLieSuperalgebra_def :
    IsAbelianLieSuperalgebra ℒ = (∀ x y : L, LieSuperalgebra.bracket ℒ x y = 0) := rfl

/-- Characterization of `IsAbelianLieSuperalgebra ℒ`. -/
@[simp, grind =]
theorem isAbelianLieSuperalgebra_iff :
    IsAbelianLieSuperalgebra ℒ ↔ ∀ x y : L, LieSuperalgebra.bracket ℒ x y = 0 := Iff.rfl

/-- A Lie superalgebra `(L, ℒ)` is simple if it is non-abelian and has only `⊥` and `⊤` as graded
Lie ideals. -/
@[expose]
def IsSimpleLieSuperalgebra : Prop :=
  ¬ IsAbelianLieSuperalgebra ℒ ∧ ∀ U : Submodule R L, IsGradedLieIdeal ℒ U → U = ⊥ ∨ U = ⊤

/-- Definitional unfolding of `IsSimpleLieSuperalgebra ℒ`. -/
theorem isSimpleLieSuperalgebra_def :
    IsSimpleLieSuperalgebra ℒ =
      (¬ IsAbelianLieSuperalgebra ℒ ∧
        ∀ U : Submodule R L, IsGradedLieIdeal ℒ U → U = ⊥ ∨ U = ⊤) := rfl

/-- Characterization of `IsSimpleLieSuperalgebra ℒ`. -/
@[simp, grind =]
theorem isSimpleLieSuperalgebra_iff :
    IsSimpleLieSuperalgebra ℒ ↔
      ¬ IsAbelianLieSuperalgebra ℒ ∧
        ∀ U : Submodule R L, IsGradedLieIdeal ℒ U → U = ⊥ ∨ U = ⊤ := Iff.rfl

end LieSuperSimplicity

end Defs

/-! ### Quotient Lie superalgebra by a graded Lie ideal -/

section QuotDefs

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L)

/-- Induced `ZMod 2`-grading `i ↦ (ℒ i).map K.mkQ` on the quotient `L ⧸ K`. -/
@[expose]
def quotGrading (K : Submodule R L) (i : ZMod 2) : Submodule R (L ⧸ K) :=
  (ℒ i).map K.mkQ

/-- Definitional unfolding of `quotGrading ℒ K i`. -/
theorem quotGrading_def (K : Submodule R L) (i : ZMod 2) :
    quotGrading ℒ K i = (ℒ i).map K.mkQ := rfl

/-- Characterization of membership in `quotGrading ℒ K i`. -/
@[simp, grind =]
theorem mem_quotGrading_iff {K : Submodule R L} {i : ZMod 2} {q : L ⧸ K} :
    q ∈ quotGrading ℒ K i ↔ ∃ x ∈ ℒ i, K.mkQ x = q := Iff.rfl

end QuotDefs

section QuotientLieSuperalgebra

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

private lemma map_units_smul_quot {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (u : ℤˣ) (x : M) :
    f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- A graded submodule `K ≤ L` induces an internal `ZMod 2`-direct-sum decomposition
`quotGrading ℒ K` on `L ⧸ K`. -/
@[instance_reducible]
def quotDecomposition {K : Submodule R L} (hK : IsGradedSubmodule ℒ K) :
    DirectSum.Decomposition (quotGrading ℒ K) :=
  let qcomp (i : ZMod 2) : (L ⧸ K) →ₗ[R] ↥(quotGrading ℒ K i) :=
    (K.liftQ (K.mkQ.comp (proj ℒ i)) fun x hx ↦ by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hK i x hx).codRestrict (quotGrading ℒ K i) fun q ↦ by
      obtain ⟨x, rfl⟩ := K.mkQ_surjective q
      exact ⟨proj ℒ i x, proj_mem ℒ i x, rfl⟩
  let decomp : (L ⧸ K) →ₗ[R] ⨁ i : ZMod 2, ↥(quotGrading ℒ K i) :=
    (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(quotGrading ℒ K i)) 0).comp (qcomp 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(quotGrading ℒ K i)) 1).comp (qcomp 1)
  DirectSum.Decomposition.ofLinearMap (quotGrading ℒ K) decomp
    (LinearMap.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := K.mkQ_surjective q
      simp only [decomp, qcomp, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      change K.mkQ (proj ℒ 0 x) + K.mkQ (proj ℒ 1 x) = K.mkQ x
      rw [← map_add, proj_zero_add_proj_one])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun ⟨q, hq⟩ ↦ by
      rcases (mem_quotGrading_iff ℒ).mp hq with ⟨x, hx, rfl⟩
      simp only [decomp, LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : qcomp 0 (K.mkQ x) = ⟨K.mkQ x, hq⟩ := Subtype.ext <| by
          change K.mkQ (proj ℒ 0 x) = K.mkQ x
          rw [proj_of_mem_same ℒ hx]
        have h1 : qcomp 1 (K.mkQ x) = 0 := Subtype.ext <| by
          change K.mkQ (proj ℒ 1 x) = 0
          rw [proj_of_mem_ne ℒ hx (by decide), map_zero]
        rw [h0, h1, map_zero, add_zero]
      · have h0 : qcomp 0 (K.mkQ x) = 0 := Subtype.ext <| by
          change K.mkQ (proj ℒ 0 x) = 0
          rw [proj_of_mem_ne ℒ hx (by decide), map_zero]
        have h1 : qcomp 1 (K.mkQ x) = ⟨K.mkQ x, hq⟩ := Subtype.ext <| by
          change K.mkQ (proj ℒ 1 x) = K.mkQ x
          rw [proj_of_mem_same ℒ hx]
        rw [h0, h1, map_zero, zero_add])

private lemma bracket_mem_of_isGradedLieIdeal_left {K : Submodule R L}
    (hK : IsGradedLieIdeal ℒ K) {x : L} (hx : x ∈ K) (y : L) :
    LieSuperalgebra.bracket ℒ x y ∈ K := by
  rw [isGradedLieIdeal_iff] at hK
  have hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → a ∈ K → b ∈ ℒ j →
      LieSuperalgebra.bracket ℒ a b ∈ K := fun {i j a b} haℒ haK hbℒ ↦ by
    rw [LieSuperalgebra.bracket_skew haℒ hbℒ]
    refine neg_mem ?_
    rcases Int.units_eq_one_or (koszulSign i j) with hs | hs
    · simp [hs, hK.2 _ _ haK]
    · simp [hs, hK.2 _ _ haK]
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  exact add_mem
    (add_mem (hhom (proj_mem ℒ 0 x) (hK.1 0 x hx) (proj_mem ℒ 0 y))
      (hhom (proj_mem ℒ 1 x) (hK.1 1 x hx) (proj_mem ℒ 0 y)))
    (add_mem (hhom (proj_mem ℒ 0 x) (hK.1 0 x hx) (proj_mem ℒ 1 y))
      (hhom (proj_mem ℒ 1 x) (hK.1 1 x hx) (proj_mem ℒ 1 y)))

/-- Induced Lie superalgebra structure on `L ⧸ K` along `quotGrading ℒ K` for any graded Lie
ideal `K` of `(L, ℒ)`. -/
@[expose, instance_reducible]
def quotLieSuperalgebra {K : Submodule R L} (hK : IsGradedLieIdeal ℒ K) :
    let _ := quotDecomposition ℒ ((isGradedLieIdeal_iff ℒ).mp hK).1
    LieSuperalgebra R (quotGrading ℒ K) :=
  let hK' := (isGradedLieIdeal_iff ℒ).mp hK
  let _ := quotDecomposition ℒ hK'.1
  let rightLift (x : L) : (L ⧸ K) →ₗ[R] (L ⧸ K) :=
    K.liftQ (K.mkQ.comp (LieSuperalgebra.bracket ℒ x)) fun y hy ↦ by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hK'.2 x y hy
  let br : (L ⧸ K) →ₗ[R] (L ⧸ K) →ₗ[R] (L ⧸ K) :=
    K.liftQ
      { toFun := rightLift
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦ by
          obtain ⟨y, rfl⟩ := K.mkQ_surjective q
          simp [rightLift, map_add]
        map_smul' := fun r x ↦ LinearMap.ext fun q ↦ by
          obtain ⟨y, rfl⟩ := K.mkQ_surjective q
          simp [rightLift, map_smul] }
      fun x hx ↦ LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := K.mkQ_surjective q
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, rightLift,
          Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact bracket_mem_of_isGradedLieIdeal_left ℒ hK hx y
  { bracket := br
    bracket_mem_grading := fun {i j q₁ q₂} hq₁ hq₂ ↦ by
      rcases (mem_quotGrading_iff ℒ).mp hq₁ with ⟨x, hx, rfl⟩
      rcases (mem_quotGrading_iff ℒ).mp hq₂ with ⟨y, hy, rfl⟩
      exact (mem_quotGrading_iff ℒ).mpr
        ⟨LieSuperalgebra.bracket ℒ x y, LieSuperalgebra.bracket_mem_grading hx hy, rfl⟩
    bracket_skew := fun {i j q₁ q₂} hq₁ hq₂ ↦ by
      rcases (mem_quotGrading_iff ℒ).mp hq₁ with ⟨x, hx, rfl⟩
      rcases (mem_quotGrading_iff ℒ).mp hq₂ with ⟨y, hy, rfl⟩
      have hbr : br (K.mkQ x) (K.mkQ y) = K.mkQ (LieSuperalgebra.bracket ℒ x y) := rfl
      have hbr' : br (K.mkQ y) (K.mkQ x) = K.mkQ (LieSuperalgebra.bracket ℒ y x) := rfl
      rw [hbr, hbr', LieSuperalgebra.bracket_skew hx hy, map_neg,
        map_units_smul_quot K.mkQ]
    bracket_jacobi := fun {i j q₁ q₂} q₃ hq₁ hq₂ ↦ by
      rcases (mem_quotGrading_iff ℒ).mp hq₁ with ⟨x, hx, rfl⟩
      rcases (mem_quotGrading_iff ℒ).mp hq₂ with ⟨y, hy, rfl⟩
      obtain ⟨z, rfl⟩ := K.mkQ_surjective q₃
      change K.mkQ (LieSuperalgebra.bracket ℒ x (LieSuperalgebra.bracket ℒ y z)) =
        K.mkQ (LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ x y) z) +
          koszulSign i j •
            K.mkQ (LieSuperalgebra.bracket ℒ y (LieSuperalgebra.bracket ℒ x z))
      rw [LieSuperalgebra.bracket_jacobi z hx hy, map_add, map_units_smul_quot K.mkQ] }

/-- Quotient-map compatibility of the bracket on `L ⧸ K`. -/
theorem quotLieSuperalgebra_bracket_mkQ {K : Submodule R L} (hK : IsGradedLieIdeal ℒ K)
    (x y : L) :
    let _ := quotDecomposition ℒ ((isGradedLieIdeal_iff ℒ).mp hK).1
    (quotLieSuperalgebra ℒ hK).bracket (K.mkQ x) (K.mkQ y) =
      K.mkQ (LieSuperalgebra.bracket ℒ x y) := by
  dsimp only
  rfl

omit [LieSuperalgebra R ℒ] in
/-- Homogeneous projections intertwine `K.mkQ` from `ℒ` to `quotGrading ℒ K`. -/
theorem quot_proj_mkQ {K : Submodule R L} [DirectSum.Decomposition (quotGrading ℒ K)]
    (i : ZMod 2) (x : L) :
    proj (quotGrading ℒ K) i (K.mkQ x) = K.mkQ (proj ℒ i x) := by
  have hx : K.mkQ (proj ℒ 0 x) + K.mkQ (proj ℒ 1 x) = K.mkQ x := by
    rw [← map_add, proj_zero_add_proj_one]
  have h0 : K.mkQ (proj ℒ 0 x) ∈ quotGrading ℒ K 0 := ⟨proj ℒ 0 x, proj_mem ℒ 0 x, rfl⟩
  have h1 : K.mkQ (proj ℒ 1 x) ∈ quotGrading ℒ K 1 := ⟨proj ℒ 1 x, proj_mem ℒ 1 x, rfl⟩
  conv_lhs => rw [← hx]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

/-- Every graded Lie ideal `I` of `(L ⧸ K, quotGrading ℒ K)` pulls back to a graded Lie ideal
`I.comap K.mkQ` of `(L, ℒ)` containing `K`. -/
theorem isGradedLieIdeal_comap_mkQ {K : Submodule R L} (hK : IsGradedLieIdeal ℒ K)
    {I : Submodule R (L ⧸ K)}
    (hI : let _ := quotDecomposition ℒ ((isGradedLieIdeal_iff ℒ).mp hK).1
      let _ := quotLieSuperalgebra ℒ hK
      IsGradedLieIdeal (quotGrading ℒ K) I) :
    IsGradedLieIdeal ℒ (I.comap K.mkQ) := by
  let _ := quotDecomposition ℒ ((isGradedLieIdeal_iff ℒ).mp hK).1
  let _ := quotLieSuperalgebra ℒ hK
  dsimp only at hI
  rw [isGradedLieIdeal_iff] at hI
  refine ⟨fun i x hx ↦ ?_, fun x u hu ↦ ?_⟩
  · change K.mkQ (proj ℒ i x) ∈ I
    rw [← quot_proj_mkQ ℒ i x]
    exact hI.1 i (K.mkQ x) hx
  · change K.mkQ (LieSuperalgebra.bracket ℒ x u) ∈ I
    rw [← quotLieSuperalgebra_bracket_mkQ ℒ hK x u]
    exact hI.2 (K.mkQ x) (K.mkQ u) hu

/-- Dichotomy transfer to quotient Lie superalgebras: if every graded Lie ideal `U` of `(L, ℒ)`
satisfies `U ≤ K ∨ U = ⊤` and `(L, ℒ)` satisfies `[L, L]_s ≰ K`, then `(L ⧸ K, quotGrading ℒ K)`
is a simple Lie superalgebra. -/
theorem isSimpleLieSuperalgebra_quot_of_dichotomy {K : Submodule R L} (hK : IsGradedLieIdeal ℒ K)
    (hdich : ∀ U : Submodule R L, IsGradedLieIdeal ℒ U → U ≤ K ∨ U = ⊤)
    (hnonab : ¬ LieSuperalgebra.derivedSubmodule ℒ ≤ K) :
    let _ := quotDecomposition ℒ ((isGradedLieIdeal_iff ℒ).mp hK).1
    let _ := quotLieSuperalgebra ℒ hK
    IsSimpleLieSuperalgebra (quotGrading ℒ K) := by
  let _ := quotDecomposition ℒ ((isGradedLieIdeal_iff ℒ).mp hK).1
  let _ := quotLieSuperalgebra ℒ hK
  dsimp only
  refine ⟨fun hab ↦ hnonab ((LieSuperalgebra.derivedSubmodule_le_iff ℒ).mpr fun x y ↦ ?_),
    fun I hI ↦ ?_⟩
  · have hz := hab (K.mkQ x) (K.mkQ y)
    rw [quotLieSuperalgebra_bracket_mkQ ℒ hK x y] at hz
    exact (Submodule.Quotient.mk_eq_zero K).mp hz
  · rcases hdich (I.comap K.mkQ) (isGradedLieIdeal_comap_mkQ ℒ hK hI) with hle | htop
    · refine Or.inl (eq_bot_iff.mpr fun q hq ↦ ?_)
      obtain ⟨x, rfl⟩ := K.mkQ_surjective q
      rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hle hq
    · refine Or.inr (eq_top_iff.mpr fun q _ ↦ ?_)
      obtain ⟨x, rfl⟩ := K.mkQ_surjective q
      have hx : x ∈ I.comap K.mkQ := htop ▸ trivial
      exact hx

end QuotientLieSuperalgebra

/-! ### Graded primeness, supercenter structure, and double-commutator lemmas -/

section GradedSimpleStructure

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- A two-sided ideal generated by homogeneous elements is `ZMod 2`-graded. -/
theorem isGradedTwoSidedIdeal_span_of_homogeneous {s : Set A}
    (hs : ∀ g ∈ s, g ∈ 𝒜 0 ∨ g ∈ 𝒜 1) :
    IsGradedTwoSidedIdeal 𝒜 (TwoSidedIdeal.span s) := by
  let J : TwoSidedIdeal A :=
    TwoSidedIdeal.mk'
      {x : A | proj 𝒜 0 x ∈ TwoSidedIdeal.span s ∧ proj 𝒜 1 x ∈ TwoSidedIdeal.span s}
      ⟨by simp, by simp⟩
      (fun ha hb ↦ ⟨by rw [map_add]; exact TwoSidedIdeal.add_mem _ ha.1 hb.1,
        by rw [map_add]; exact TwoSidedIdeal.add_mem _ ha.2 hb.2⟩)
      (fun ha ↦ ⟨by rw [map_neg]; exact TwoSidedIdeal.neg_mem _ ha.1,
        by rw [map_neg]; exact TwoSidedIdeal.neg_mem _ ha.2⟩)
      (fun {a x} hx ↦ by
        have hmul : a * x =
            (proj 𝒜 0 a * proj 𝒜 0 x + proj 𝒜 1 a * proj 𝒜 1 x) +
            (proj 𝒜 0 a * proj 𝒜 1 x + proj 𝒜 1 a * proj 𝒜 0 x) := by
          conv_lhs => rw [← proj_zero_add_proj_one 𝒜 a, ← proj_zero_add_proj_one 𝒜 x]
          noncomm_ring
        have h0 : proj 𝒜 0 a * proj 𝒜 0 x + proj 𝒜 1 a * proj 𝒜 1 x ∈ 𝒜 0 := by
          have ha0 := SetLike.mul_mem_graded (proj_mem 𝒜 0 a) (proj_mem 𝒜 0 x)
          have ha1 := SetLike.mul_mem_graded (proj_mem 𝒜 1 a) (proj_mem 𝒜 1 x)
          rw [zero_add] at ha0; rw [show (1 : ZMod 2) + 1 = 0 by decide] at ha1
          exact add_mem ha0 ha1
        have h1 : proj 𝒜 0 a * proj 𝒜 1 x + proj 𝒜 1 a * proj 𝒜 0 x ∈ 𝒜 1 := by
          have ha01 := SetLike.mul_mem_graded (proj_mem 𝒜 0 a) (proj_mem 𝒜 1 x)
          have ha10 := SetLike.mul_mem_graded (proj_mem 𝒜 1 a) (proj_mem 𝒜 0 x)
          rw [zero_add] at ha01; rw [add_zero] at ha10
          exact add_mem ha01 ha10
        have hp0 : proj 𝒜 0 (a * x) =
            proj 𝒜 0 a * proj 𝒜 0 x + proj 𝒜 1 a * proj 𝒜 1 x := by
          rw [hmul, map_add, proj_of_mem_same 𝒜 h0, proj_of_mem_ne 𝒜 h1 (by decide), add_zero]
        have hp1 : proj 𝒜 1 (a * x) =
            proj 𝒜 0 a * proj 𝒜 1 x + proj 𝒜 1 a * proj 𝒜 0 x := by
          rw [hmul, map_add, proj_of_mem_ne 𝒜 h0 (by decide), proj_of_mem_same 𝒜 h1, zero_add]
        refine ⟨hp0 ▸ TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mul_mem_left _ _ _ hx.1)
            (TwoSidedIdeal.mul_mem_left _ _ _ hx.2),
          hp1 ▸ TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mul_mem_left _ _ _ hx.2)
            (TwoSidedIdeal.mul_mem_left _ _ _ hx.1)⟩)
      (fun {x b} hx ↦ by
        have hmul : x * b =
            (proj 𝒜 0 x * proj 𝒜 0 b + proj 𝒜 1 x * proj 𝒜 1 b) +
            (proj 𝒜 0 x * proj 𝒜 1 b + proj 𝒜 1 x * proj 𝒜 0 b) := by
          conv_lhs => rw [← proj_zero_add_proj_one 𝒜 x, ← proj_zero_add_proj_one 𝒜 b]
          noncomm_ring
        have h0 : proj 𝒜 0 x * proj 𝒜 0 b + proj 𝒜 1 x * proj 𝒜 1 b ∈ 𝒜 0 := by
          have ha0 := SetLike.mul_mem_graded (proj_mem 𝒜 0 x) (proj_mem 𝒜 0 b)
          have ha1 := SetLike.mul_mem_graded (proj_mem 𝒜 1 x) (proj_mem 𝒜 1 b)
          rw [zero_add] at ha0; rw [show (1 : ZMod 2) + 1 = 0 by decide] at ha1
          exact add_mem ha0 ha1
        have h1 : proj 𝒜 0 x * proj 𝒜 1 b + proj 𝒜 1 x * proj 𝒜 0 b ∈ 𝒜 1 := by
          have ha01 := SetLike.mul_mem_graded (proj_mem 𝒜 0 x) (proj_mem 𝒜 1 b)
          have ha10 := SetLike.mul_mem_graded (proj_mem 𝒜 1 x) (proj_mem 𝒜 0 b)
          rw [zero_add] at ha01; rw [add_zero] at ha10
          exact add_mem ha01 ha10
        have hp0 : proj 𝒜 0 (x * b) =
            proj 𝒜 0 x * proj 𝒜 0 b + proj 𝒜 1 x * proj 𝒜 1 b := by
          rw [hmul, map_add, proj_of_mem_same 𝒜 h0, proj_of_mem_ne 𝒜 h1 (by decide), add_zero]
        have hp1 : proj 𝒜 1 (x * b) =
            proj 𝒜 0 x * proj 𝒜 1 b + proj 𝒜 1 x * proj 𝒜 0 b := by
          rw [hmul, map_add, proj_of_mem_ne 𝒜 h0 (by decide), proj_of_mem_same 𝒜 h1, zero_add]
        refine ⟨hp0 ▸ TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mul_mem_right _ _ _ hx.1)
            (TwoSidedIdeal.mul_mem_right _ _ _ hx.2),
          hp1 ▸ TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mul_mem_right _ _ _ hx.1)
            (TwoSidedIdeal.mul_mem_right _ _ _ hx.2)⟩)
  have hle : TwoSidedIdeal.span s ≤ J := TwoSidedIdeal.span_le.mpr fun g hg ↦ by
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    change proj 𝒜 0 g ∈ TwoSidedIdeal.span s ∧ proj 𝒜 1 g ∈ TwoSidedIdeal.span s
    rcases hs g hg with hg0 | hg1
    · rw [proj_of_mem_same 𝒜 hg0, proj_of_mem_ne 𝒜 hg0 (by decide)]
      exact ⟨TwoSidedIdeal.subset_span hg, TwoSidedIdeal.zero_mem _⟩
    · rw [proj_of_mem_ne 𝒜 hg1 (by decide), proj_of_mem_same 𝒜 hg1]
      exact ⟨TwoSidedIdeal.zero_mem _, TwoSidedIdeal.subset_span hg⟩
  intro i x hx
  have hxJ := hle hx
  rw [TwoSidedIdeal.mem_mk'] at hxJ
  rcases eq_zero_or_eq_one i with rfl | rfl
  · exact hxJ.1
  · exact hxJ.2

/-- **Graded primeness of a graded-simple algebra**: if `u ∈ 𝒜 k` is homogeneous and
`∀ r : A, u * r * v = 0`, then `u = 0 ∨ v = 0`. -/
theorem eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero (hsimple : IsGradedSimpleAlgebra 𝒜)
    {k : ZMod 2} {u v : A} (hu : u ∈ 𝒜 k) (h : ∀ r : A, u * r * v = 0) :
    u = 0 ∨ v = 0 := by
  by_cases hu0 : u = 0
  · exact Or.inl hu0
  · right
    have hI_gr : IsGradedTwoSidedIdeal 𝒜 (TwoSidedIdeal.span {u}) :=
      isGradedTwoSidedIdeal_span_of_homogeneous 𝒜 fun g hg ↦ by
        rcases Set.mem_singleton_iff.mp hg with rfl
        rcases eq_zero_or_eq_one k with rfl | rfl
        · exact Or.inl hu
        · exact Or.inr hu
    have hI_ne : TwoSidedIdeal.span {u} ≠ ⊥ := fun hbot ↦ by
      have hum : u ∈ (⊥ : TwoSidedIdeal A) := hbot ▸ TwoSidedIdeal.subset_span rfl
      rw [TwoSidedIdeal.mem_bot] at hum
      exact hu0 hum
    have hI_top : TwoSidedIdeal.span {u} = ⊤ := (hsimple.2 _ hI_gr).resolve_left hI_ne
    have h1 : (1 : A) ∈ TwoSidedIdeal.span {u} := hI_top ▸ TwoSidedIdeal.mem_top A
    let J : TwoSidedIdeal A :=
      TwoSidedIdeal.mk' {x : A | ∀ r : A, x * r * v = 0}
        (fun r ↦ by simp) (fun ha hb r ↦ by rw [add_mul, add_mul, ha r, hb r, add_zero])
        (fun ha r ↦ by rw [neg_mul, neg_mul, ha r, neg_zero])
        (fun {a x} hx r ↦ by rw [mul_assoc a, mul_assoc a, hx r, mul_zero])
        (fun {x b} hx r ↦ by rw [mul_assoc x b r, hx (b * r)])
    have hle : TwoSidedIdeal.span {u} ≤ J :=
      TwoSidedIdeal.span_le.mpr fun g hg ↦ by
        rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
        rcases Set.mem_singleton_iff.mp hg with rfl
        exact h
    have h1J := hle h1
    rw [TwoSidedIdeal.mem_mk'] at h1J
    simpa only [one_mul] using h1J 1

/-- **Graded semiprimeness**: if `u ∈ 𝒜 k` is homogeneous and `∀ r : A, u * r * u = 0`, then
`u = 0`. -/
theorem eq_zero_of_forall_mul_mul_self_eq_zero (hsimple : IsGradedSimpleAlgebra 𝒜)
    {k : ZMod 2} {u : A} (hu : u ∈ 𝒜 k) (h : ∀ r : A, u * r * u = 0) : u = 0 :=
  (eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero 𝒜 hsimple hu h).elim id id

/-- Left supercommutator with an even element `x ∈ 𝒜 0` is the ordinary commutator `x * y - y * x`.
-/
theorem bracket_ofGradedAlgebra_zero_left {x : A} (hx : x ∈ 𝒜 0) (y : A) :
    let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
    LieSuperalgebra.bracket 𝒜 x y = x * y - y * x := by
  let L := LieSuperalgebra.ofGradedAlgebra 𝒜
  change L.bracket x y = x * y - y * x
  rw [← proj_zero_add_proj_one 𝒜 y, map_add,
    LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hx (proj_mem 𝒜 0 y),
    LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hx (proj_mem 𝒜 1 y),
    supercommutator_zero_left, supercommutator_zero_left]
  noncomm_ring

/-- `(2 : A)` always lies in `centerSubmodule 𝒜 ⊓ 𝒜 0`. -/
theorem two_mem_centerSubmodule_zero :
    let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
    (2 : A) ∈ LieSuperalgebra.centerSubmodule 𝒜 ⊓ 𝒜 0 := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  dsimp only
  have h2_0 : (2 : A) ∈ 𝒜 0 := by
    rw [show (2 : A) = 1 + 1 from (one_add_one_eq_two).symm]
    exact add_mem SetLike.GradedOne.one_mem SetLike.GradedOne.one_mem
  refine ⟨(LieSuperalgebra.mem_centerSubmodule_iff 𝒜).mpr fun y ↦ ?_, h2_0⟩
  rw [bracket_ofGradedAlgebra_zero_left 𝒜 h2_0 y]
  rw [show (2 : A) * y - y * 2 = 0 by simp [two_mul, mul_two]]

/-- In a graded-simple algebra with `(2 : A) ≠ 0`, `2` has no zero-divisors (`2 * x = 0 → x = 0`).
-/
theorem two_mul_eq_zero_imp (hsimple : IsGradedSimpleAlgebra 𝒜) (h2 : (2 : A) ≠ 0) :
    ∀ x : A, 2 * x = 0 → x = 0 := fun x hx ↦
  (eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero 𝒜 hsimple (two_mem_centerSubmodule_zero 𝒜).2
    fun r ↦ by
      rw [show (2 : A) * r = r * 2 by simp [two_mul, mul_two], mul_assoc, hx,
        mul_zero]).resolve_left h2

/-- Scalar version `(2 : ℕ) • x = 0 → x = 0` in a graded-simple algebra with `(2 : A) ≠ 0`. -/
theorem two_smul_eq_zero_imp (hsimple : IsGradedSimpleAlgebra 𝒜) (h2 : (2 : A) ≠ 0) :
    ∀ x : A, (2 : ℕ) • x = 0 → x = 0 := fun x hx ↦
  two_mul_eq_zero_imp 𝒜 hsimple h2 x (by rwa [two_mul, ← two_nsmul])

/-- Every element of the supercenter `Z = LieSuperalgebra.centerSubmodule 𝒜` of a graded-simple
algebra with `(2 : A) ≠ 0` is purely even (`Z ≤ 𝒜 0`). -/
theorem centerSubmodule_le_zero (hsimple : IsGradedSimpleAlgebra 𝒜) (h2 : (2 : A) ≠ 0) :
    let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
    LieSuperalgebra.centerSubmodule 𝒜 ≤ 𝒜 0 := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  dsimp only
  intro z hz
  have hz1 : proj 𝒜 1 z ∈ LieSuperalgebra.centerSubmodule 𝒜 :=
    LieSuperalgebra.isGradedSubmodule_centerSubmodule 𝒜 1 z hz
  have hz1_mem : proj 𝒜 1 z ∈ 𝒜 1 := proj_mem 𝒜 1 z
  have hsq2 : (2 : A) * (proj 𝒜 1 z * proj 𝒜 1 z) = 0 := by
    have hbr := (LieSuperalgebra.mem_centerSubmodule_iff 𝒜).mp hz1 (proj 𝒜 1 z)
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hz1_mem hz1_mem,
      supercommutator_one_one, ← two_mul] at hbr
    exact hbr
  have hsq : proj 𝒜 1 z * proj 𝒜 1 z = 0 := two_mul_eq_zero_imp 𝒜 hsimple h2 _ hsq2
  have hz1_zero : proj 𝒜 1 z = 0 :=
    eq_zero_of_forall_mul_mul_self_eq_zero 𝒜 hsimple hz1_mem fun r ↦ by
      have hhom : ∀ {j : ZMod 2} {y : A}, y ∈ 𝒜 j → proj 𝒜 1 z * y * proj 𝒜 1 z = 0 :=
        fun {j y} hy ↦ by
          have hbr := (LieSuperalgebra.mem_centerSubmodule_iff 𝒜).mp hz1 y
          rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hz1_mem hy,
            supercommutator_def, sub_eq_zero] at hbr
          rcases eq_zero_or_eq_one j with rfl | rfl
          · rw [show koszulSign 1 0 = 1 by decide, one_smul] at hbr
            rw [mul_assoc, ← hbr, ← mul_assoc, hsq, zero_mul]
          · rw [koszulSign_one_one, Units.neg_smul, one_smul] at hbr
            rw [hbr, neg_mul, mul_assoc, hsq, mul_zero, neg_zero]
      rw [← proj_zero_add_proj_one 𝒜 r, mul_add, add_mul,
        hhom (proj_mem 𝒜 0 r), hhom (proj_mem 𝒜 1 r), add_zero]
  rw [← proj_zero_add_proj_one 𝒜 z, hz1_zero, add_zero]
  exact proj_mem 𝒜 0 z

/-- The supercenter `centerSubmodule 𝒜` of a graded-simple algebra with `(2 : A) ≠ 0` lies in the
ordinary ring center `Subring.center A`, and in fact equals `Subring.center A ⊓ 𝒜 0`. -/
theorem mem_centerSubmodule_iff_mem_center_and_zero (hsimple : IsGradedSimpleAlgebra 𝒜)
    (h2 : (2 : A) ≠ 0) {z : A} :
    let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
    z ∈ LieSuperalgebra.centerSubmodule 𝒜 ↔ z ∈ Subring.center A ∧ z ∈ 𝒜 0 := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  dsimp only
  refine ⟨fun hz ↦ ⟨Subring.mem_center_iff.mpr fun y ↦ ?_, centerSubmodule_le_zero 𝒜 hsimple h2 hz⟩,
    fun ⟨hc, hz0⟩ ↦ (LieSuperalgebra.mem_centerSubmodule_iff 𝒜).mpr fun y ↦ ?_⟩
  · have hz0 : z ∈ 𝒜 0 := centerSubmodule_le_zero 𝒜 hsimple h2 hz
    have hbr := (LieSuperalgebra.mem_centerSubmodule_iff 𝒜).mp hz y
    rw [bracket_ofGradedAlgebra_zero_left 𝒜 hz0 y, sub_eq_zero] at hbr
    exact hbr.symm
  · rw [bracket_ofGradedAlgebra_zero_left 𝒜 hz0 y, (Subring.mem_center_iff.mp hc y).symm, sub_self]

/-- Every nonzero element `z` of `centerSubmodule 𝒜` has a multiplicative inverse
`w ∈ centerSubmodule 𝒜`. -/
theorem exists_inv_of_mem_centerSubmodule (hsimple : IsGradedSimpleAlgebra 𝒜) (h2 : (2 : A) ≠ 0)
    {z : A} (hz : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; z ∈ LieSuperalgebra.centerSubmodule 𝒜)
    (hz0 : z ≠ 0) :
    let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
    ∃ w ∈ LieSuperalgebra.centerSubmodule 𝒜, z * w = 1 ∧ w * z = 1 := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  dsimp only at hz ⊢
  rcases (mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mp hz with ⟨hzc, hz_even⟩
  have hI_gr : IsGradedTwoSidedIdeal 𝒜 (TwoSidedIdeal.span {z}) :=
    isGradedTwoSidedIdeal_span_of_homogeneous 𝒜 fun g hg ↦ by
      rcases Set.mem_singleton_iff.mp hg with rfl; exact Or.inl hz_even
  have hI_ne : TwoSidedIdeal.span {z} ≠ ⊥ := fun hbot ↦ by
    have hzm : z ∈ (⊥ : TwoSidedIdeal A) := hbot ▸ TwoSidedIdeal.subset_span rfl
    rw [TwoSidedIdeal.mem_bot] at hzm; exact hz0 hzm
  have hI_top : TwoSidedIdeal.span {z} = ⊤ := (hsimple.2 _ hI_gr).resolve_left hI_ne
  have h1 : (1 : A) ∈ TwoSidedIdeal.span {z} := hI_top ▸ TwoSidedIdeal.mem_top A
  let J : TwoSidedIdeal A :=
    TwoSidedIdeal.mk' {x : A | ∃ y : A, x = z * y}
      ⟨0, by simp⟩
      (fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ⟨y₁ + y₂, by rw [hy₁, hy₂, mul_add]⟩)
      (fun ⟨y, hy⟩ ↦ ⟨-y, by rw [hy, mul_neg]⟩)
      (fun {a x} ⟨y, hy⟩ ↦ ⟨a * y, by
        rw [hy, ← mul_assoc, Subring.mem_center_iff.mp hzc a, mul_assoc]⟩)
      (fun {x b} ⟨y, hy⟩ ↦ ⟨y * b, by rw [hy, mul_assoc]⟩)
  have hle : TwoSidedIdeal.span {z} ≤ J :=
    TwoSidedIdeal.span_le.mpr fun g hg ↦ by
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
      rcases Set.mem_singleton_iff.mp hg with rfl; exact ⟨1, by simp⟩
  have h1J := hle h1
  rw [TwoSidedIdeal.mem_mk'] at h1J
  obtain ⟨w, hw1⟩ := h1J
  let w₀ := proj 𝒜 0 w
  have hw₀_mul : z * w₀ = 1 := by
    have hmul : z * w = z * proj 𝒜 0 w + z * proj 𝒜 1 w := by
      conv_lhs => rw [← proj_zero_add_proj_one 𝒜 w, mul_add]
    have hm0 : z * proj 𝒜 0 w ∈ 𝒜 0 := by
      simpa using SetLike.mul_mem_graded hz_even (proj_mem 𝒜 0 w)
    have hm1 : z * proj 𝒜 1 w ∈ 𝒜 1 := by
      simpa using SetLike.mul_mem_graded hz_even (proj_mem 𝒜 1 w)
    have hproj1 : proj 𝒜 0 (1 : A) = 1 := proj_of_mem_same 𝒜 SetLike.GradedOne.one_mem
    have hprojzw : proj 𝒜 0 (z * w) = z * w₀ := by
      rw [hmul, map_add, proj_of_mem_same 𝒜 hm0, proj_of_mem_ne 𝒜 hm1 (by decide), add_zero]
    rw [← hw1, hproj1] at hprojzw
    exact hprojzw.symm
  have hw₀_mul_left : w₀ * z = 1 :=
    (Subring.mem_center_iff.mp hzc w₀).trans hw₀_mul
  have hw₀_cent : w₀ ∈ Subring.center A := Subring.mem_center_iff.mpr fun a ↦ by
    calc a * w₀ = (w₀ * z) * a * w₀ := by rw [hw₀_mul_left, one_mul]
      _ = w₀ * (z * a) * w₀ := by simp only [mul_assoc]
      _ = w₀ * (a * z) * w₀ := by rw [Subring.mem_center_iff.mp hzc a]
      _ = w₀ * a * (z * w₀) := by simp only [mul_assoc]
      _ = w₀ * a := by rw [hw₀_mul, mul_one]
  exact ⟨w₀, (mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mpr
    ⟨hw₀_cent, proj_mem 𝒜 0 w⟩, hw₀_mul, hw₀_mul_left⟩

/-- `centerSubmodule 𝒜` is closed under multiplication when `𝒜` is graded simple and `(2 : A) ≠ 0`.
-/
theorem centerSubmodule_mul_mem (hsimple : IsGradedSimpleAlgebra 𝒜) (h2 : (2 : A) ≠ 0) :
    let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
    ∀ {x y : A}, x ∈ LieSuperalgebra.centerSubmodule 𝒜 → y ∈ LieSuperalgebra.centerSubmodule 𝒜 →
      x * y ∈ LieSuperalgebra.centerSubmodule 𝒜 := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  dsimp only
  intro x y hx hy
  rcases (mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mp hx with ⟨hxc, hx0⟩
  rcases (mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mp hy with ⟨hyc, hy0⟩
  refine (mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mpr
    ⟨Subring.mul_mem _ hxc hyc, ?_⟩
  simpa using SetLike.mul_mem_graded hx0 hy0

/-- **Graded even double-commutator lemma**: in a graded-simple algebra `(A, 𝒜)` with `(2 : A) ≠ 0`,
any even element `b ∈ 𝒜 0` satisfying `∀ r : A, (b * r - r * b)` commutes with `b` (i.e.
`⁅b, ⁅b, r⁆⁆ = 0`) lies in `centerSubmodule 𝒜`. -/
theorem mem_centerSubmodule_of_mem_zero_of_forall_lie_lie_eq_zero
    (hsimple : IsGradedSimpleAlgebra 𝒜) (h2 : (2 : A) ≠ 0) {b : A} (hb0 : b ∈ 𝒜 0)
    (hb : ∀ r : A, b * (b * r - r * b) - (b * r - r * b) * b = 0) :
    let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
    b ∈ LieSuperalgebra.centerSubmodule 𝒜 := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  dsimp only
  have hprod : ∀ x y : A, (b * x - x * b) * (b * y - y * b) = 0 := fun x y ↦ by
    have hleib :
        b * (b * (x * y) - x * y * b) - (b * (x * y) - x * y * b) * b =
          (b * (b * x - x * b) - (b * x - x * b) * b) * y +
            2 * ((b * x - x * b) * (b * y - y * b)) +
            x * (b * (b * y - y * b) - (b * y - y * b) * b) := by
      noncomm_ring
    have h0 := hb (x * y)
    rw [hleib, hb x, hb y, zero_mul, zero_add, mul_zero, add_zero] at h0
    exact two_mul_eq_zero_imp 𝒜 hsimple h2 _ h0
  have hhom : ∀ {j : ZMod 2} {x : A}, x ∈ 𝒜 j → b * x - x * b = 0 := fun {j x} hx ↦ by
    have hmem : b * x - x * b ∈ 𝒜 j := by
      have h1 := SetLike.mul_mem_graded hb0 hx
      have h2' := SetLike.mul_mem_graded hx hb0
      rw [zero_add] at h1; rw [add_zero] at h2'
      exact sub_mem h1 h2'
    refine eq_zero_of_forall_mul_mul_self_eq_zero 𝒜 hsimple hmem fun z ↦ ?_
    have hzx := hprod x (z * x)
    have hder : b * (z * x) - z * x * b = (b * z - z * b) * x + z * (b * x - x * b) := by
      noncomm_ring
    rw [hder, mul_add, ← mul_assoc, hprod x z, zero_mul, zero_add, ← mul_assoc] at hzx
    exact hzx
  refine (mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mpr
    ⟨Subring.mem_center_iff.mpr fun x ↦ ?_, hb0⟩
  rw [← proj_zero_add_proj_one 𝒜 x, mul_add, add_mul,
    sub_eq_zero.mp (hhom (proj_mem 𝒜 0 x)), sub_eq_zero.mp (hhom (proj_mem 𝒜 1 x))]

/-- **Graded odd double-commutator lemma**: in a graded-simple algebra `(A, 𝒜)` with `(2 : A) ≠ 0`
and condition `\label{Cond}`, any odd element `u ∈ 𝒜 1` satisfying
`∀ r : A, [u, [u, r]_s]_s = 0` vanishes (and lies in `centerSubmodule 𝒜`). -/
theorem eq_zero_of_mem_one_of_forall_bracket_bracket_eq_zero
    (hsimple : IsGradedSimpleAlgebra 𝒜) (h2 : (2 : A) ≠ 0)
    (hcond : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
      ∀ u ∈ 𝒜 1,
        u ^ 2 ∈ LieSuperalgebra.centerSubmodule 𝒜 → u ∈ LieSuperalgebra.centerSubmodule 𝒜)
    {u : A} (hu1 : u ∈ 𝒜 1)
    (hu : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
      ∀ r : A, LieSuperalgebra.bracket 𝒜 u (LieSuperalgebra.bracket 𝒜 u r) = 0) :
    u = 0 := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  dsimp only at hcond hu
  have hu2_cent : u ^ 2 ∈ LieSuperalgebra.centerSubmodule 𝒜 := by
    refine (LieSuperalgebra.mem_centerSubmodule_iff 𝒜).mpr fun r ↦ ?_
    have hjac := LieSuperalgebra.bracket_bracket_left 𝒜 r hu1 hu1
    have hbr_self : LieSuperalgebra.bracket 𝒜 u u = (2 : ℕ) • (u ^ 2) := by
      rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hu1 hu1,
        supercommutator_one_one, two_smul, pow_two]
    rw [hbr_self, map_nsmul, LinearMap.smul_apply, hu r, smul_zero, sub_zero] at hjac
    have h2' : (2 : ℕ) • LieSuperalgebra.bracket 𝒜 (u ^ 2) r = 0 := hjac
    exact two_smul_eq_zero_imp 𝒜 hsimple h2 _ h2'
  have hu_cent : u ∈ LieSuperalgebra.centerSubmodule 𝒜 := hcond u hu1 hu2_cent
  exact (Submodule.mem_bot R).mp
    (Superalgebra.inf_eq_bot 𝒜 ▸ ⟨centerSubmodule_le_zero 𝒜 hsimple h2 hu_cent, hu1⟩)

/-- **Centralizer of `[A, A]_s`**: in a graded-simple algebra `(A, 𝒜)` with `(2 : A) ≠ 0` and
`\label{Cond}`, the centralizer of `derivedSubmodule 𝒜` inside `A` equals `centerSubmodule 𝒜`. -/
theorem centralizerSubmodule_derivedSubmodule_eq_centerSubmodule
    (hsimple : IsGradedSimpleAlgebra 𝒜) (h2 : (2 : A) ≠ 0)
    (hcond : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
      ∀ u ∈ 𝒜 1,
        u ^ 2 ∈ LieSuperalgebra.centerSubmodule 𝒜 → u ∈ LieSuperalgebra.centerSubmodule 𝒜) :
    let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
    LieSuperalgebra.centralizerSubmodule 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜 : Set A) =
      LieSuperalgebra.centerSubmodule 𝒜 := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  dsimp only at hcond ⊢
  refine le_antisymm (fun c hc ↦ ?_)
    (LieSuperalgebra.centralizerSubmodule_anti 𝒜 (Set.subset_univ _))
  have hc0 : proj 𝒜 0 c ∈ LieSuperalgebra.centralizerSubmodule 𝒜
      (LieSuperalgebra.derivedSubmodule 𝒜 : Set A) :=
    LieSuperalgebra.isGradedSubmodule_centralizerSubmodule 𝒜
      (LieSuperalgebra.isGradedSubmodule_derivedSubmodule 𝒜) 0 c hc
  have hc1 : proj 𝒜 1 c ∈ LieSuperalgebra.centralizerSubmodule 𝒜
      (LieSuperalgebra.derivedSubmodule 𝒜 : Set A) :=
    LieSuperalgebra.isGradedSubmodule_centralizerSubmodule 𝒜
      (LieSuperalgebra.isGradedSubmodule_derivedSubmodule 𝒜) 1 c hc
  have hz0 : proj 𝒜 0 c ∈ LieSuperalgebra.centerSubmodule 𝒜 :=
    mem_centerSubmodule_of_mem_zero_of_forall_lie_lie_eq_zero 𝒜 hsimple h2 (proj_mem 𝒜 0 c)
      fun r ↦ by
        have hmem := (LieSuperalgebra.mem_centralizerSubmodule_iff 𝒜).mp hc0 _
          (LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 (proj 𝒜 0 c) r)
        rwa [bracket_ofGradedAlgebra_zero_left 𝒜 (proj_mem 𝒜 0 c) r,
          bracket_ofGradedAlgebra_zero_left 𝒜 (proj_mem 𝒜 0 c) _] at hmem
  have hz1 : proj 𝒜 1 c = 0 :=
    eq_zero_of_mem_one_of_forall_bracket_bracket_eq_zero 𝒜 hsimple h2 hcond (proj_mem 𝒜 1 c)
      fun r ↦ (LieSuperalgebra.mem_centralizerSubmodule_iff 𝒜).mp hc1 _
        (LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 (proj 𝒜 1 c) r)
  rw [← proj_zero_add_proj_one 𝒜 c, hz1, add_zero]
  exact hz0

end GradedSimpleStructure

end

end Papers.arxiv_2302_11857
