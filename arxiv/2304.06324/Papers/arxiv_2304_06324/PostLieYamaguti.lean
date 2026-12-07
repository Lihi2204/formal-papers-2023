module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Zhao, Senrong Xu, Yu Qiao, "Post
   Lie-Yamaguti algebras, relative Rota-Baxter operators of nonzero weights, and their
   deformations", arXiv:2304.06324v1, https://arxiv.org/abs/2304.06324v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.LieYamaguti.Bridges
public import PaperLib.Algebra.NonAssociative.LieYamaguti.PostLieYamaguti

/-!
# Post-Lie–Yamaguti Algebras and Relative Rota–Baxter Operators of Weight One

This module formalizes Section 4 of Jia Zhao, Senrong Xu, and Yu Qiao,
*"Post Lie-Yamaguti algebras, relative Rota-Baxter operators of nonzero weights, and their
deformations"* (`arXiv:2304.06324v1`), on the canonical bundled carriers
`LieYamaguti.PostAlgebra`, `LieYamaguti.PostHom`, `LieYamaguti.PostEquiv`, `LieYamaguti.Action`,
`LieYamaguti.RBOHom`, `LieYamaguti.RBOEquiv`, `LieYamaguti.IsRelativeRotaBaxterOp`, and
`LieYamaguti.FourDimNonLie`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_06324.postLieYamaguti_auxiliary_operations`,
  `Papers.arxiv_2304_06324.postLieYamaguti_defining_identities`,
  `Papers.arxiv_2304_06324.postLieYamaguti_derived_identities`: auxiliary operations (`starAssoc`,
  `postD`, `subBracket`, `subTriple`) and the repaired defining system `(PLY1)`–`(PLY8)` of
  `LieYamaguti.PostAlgebra` (Definition 4.1).
- `Papers.arxiv_2304_06324.PreLieYamagutiAlgebra`,
  `Papers.arxiv_2304_06324.PreLieYamagutiAlgebra.ofAbelianPostAlgebra`,
  `Papers.arxiv_2304_06324.PreLieYamagutiAlgebra.toPostAlgebra`,
  `Papers.arxiv_2304_06324.abelianPostAlgebraEquivPreLie`,
  `Papers.arxiv_2304_06324.isAbelianPostAlgebraEquivSigmaPreLie`,
  `Papers.arxiv_2304_06324.repRBOZeroPreLieYamaguti`,
  `Papers.arxiv_2304_06324.actionRBOZeroPreLieYamaguti`: bundled pre-Lie–Yamaguti algebras,
  their exact equivalence with abelian-underlying post-Lie–Yamaguti algebras, and their descent
  construction from weight-zero relative Rota–Baxter operators (Remark 4.2).
- `Papers.arxiv_2304_06324.postHom_characterization`,
  `Papers.arxiv_2304_06324.postEquivOfBijective`,
  `Papers.arxiv_2304_06324.postHom_bijective_iff_exists_equiv`: homomorphisms and isomorphisms
  of post-Lie–Yamaguti algebras (Definition 4.3).
- `Papers.arxiv_2304_06324.subAdjacent_structure_and_rbo`,
  `Papers.arxiv_2304_06324.subAdjacentHom_functorial`,
  `Papers.arxiv_2304_06324.subAdjacentEquiv_functorial`: sub-adjacent Lie–Yamaguti algebra `A^c`,
  canonical action `(L, R)` on `A`, weight-`1` relative Rota–Baxter identity map, and functoriality
  under homomorphisms and equivalences (Theorem 4.4 and Corollary 4.5).
- `Papers.arxiv_2304_06324.rbo_induces_postLieYamaguti`,
  `Papers.arxiv_2304_06324.subAdjacent_rboPostAlgebra_roundTrip`,
  `Papers.arxiv_2304_06324.descent_structure_and_hom`,
  `Papers.arxiv_2304_06324.rboHom_toPostHom_and_toDescentHom`,
  `Papers.arxiv_2304_06324.rboEquiv_toPostEquiv_and_toDescentEquiv`: post-Lie–Yamaguti algebra
  and descent Lie–Yamaguti algebra of a weight-`1` relative Rota–Baxter operator, round-trip
  recovery, and functoriality for morphisms and equivalences of relative Rota–Baxter operators
  (Theorem 4.6, Corollary 4.7, and Proposition 4.8).
- `Papers.arxiv_2304_06324.fourDimPostAlgebra`,
  `Papers.arxiv_2304_06324.fourDimPreLieYamagutiAlgebra`,
  `Papers.arxiv_2304_06324.fourDimPostAlgebra_nondegenerate`: concrete non-degenerate
  post-Lie–Yamaguti and pre-Lie–Yamaguti witnesses on `LieYamaguti.FourDimNonLie ℤ`.

## Source correspondence

- `main.tex` lines 787–807: Definition 4.1.
- `main.tex` lines 809–811: Remark 4.2.
- `main.tex` lines 813–819: Definition 4.3.
- `main.tex` lines 822–868: Theorem 4.4.
- `main.tex` lines 870–873: Corollary 4.5.
- `main.tex` lines 876–906: Theorem 4.6.
- `main.tex` lines 909–917: Corollary 4.7.
- `main.tex` lines 919–938: Proposition 4.8.

## Formalization notes

- The repaired `(PLY4)`–`(PLY6)` axioms and ternary centrality `{x, y, z} ∈ C(A)` (as well as the
  Proposition 4.8 display typo at `main.tex:926–927`) are verified in
  `Papers/arxiv_2304_06324/Errata.lean` and documented in `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_06324

universe u v w w₁

/-! ### 1. Defining operations and repaired axioms of a post-Lie–Yamaguti algebra -/

section PostLieIdentities

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Defining formulas for the associator `starAssoc`, derived operator `postD`, sub-adjacent
binary bracket `subBracket`, and sub-adjacent ternary bracket `subTriple` of a post-Lie–Yamaguti
algebra `P` (`main.tex` lines 800–806). -/
theorem postLieYamaguti_auxiliary_operations (P : LieYamaguti.PostAlgebra R A) (x y z : A) :
    P.starAssoc x y z = P.postMul (P.postMul x y) z - P.postMul x (P.postMul y z) ∧
    P.postD x y z =
      P.postTriple z y x - P.postTriple z x y + P.starAssoc y x z - P.starAssoc x y z -
        P.postMul (P.bracket x y) z ∧
    P.subBracket x y = P.postMul x y - P.postMul y x + P.bracket x y ∧
    P.subTriple x y z =
      P.postD x y z + P.postTriple x y z - P.postTriple y x z + P.triple x y z :=
  ⟨P.starAssoc_apply x y z, P.postD_apply x y z, P.subBracket_apply x y, P.subTriple_apply x y z⟩

/-- Complete system of repaired post-Lie–Yamaguti identities on `P : LieYamaguti.PostAlgebra R A`:
compatibility laws `(PLY1)`–`(PLY5)` for `postMul` and `postTriple` with `postD`, `subBracket`, and
`subTriple`, three-slot centrality `(PLY6)` of `postMul x y` and `postTriple x y z` in
`P.toAlgebra.center` (with explicit bracket annihilation), and annihilation `(PLY7)`–`(PLY8)` of
underlying Lie–Yamaguti brackets (`main.tex` lines 787–798). -/
theorem postLieYamaguti_defining_identities (P : LieYamaguti.PostAlgebra R A) :
    (∀ x y z w : A,
      P.postTriple z (P.subBracket x y) w =
        P.postTriple (P.postMul y z) x w - P.postTriple (P.postMul x z) y w) ∧
    (∀ x y z w : A,
      P.postTriple x y (P.subBracket z w) =
        P.postMul z (P.postTriple x y w) - P.postMul w (P.postTriple x y z)) ∧
    (∀ x y z w : A,
      P.postMul (P.subTriple x y z) w = P.postD x y (P.postMul z w) - P.postMul z (P.postD x y w)) ∧
    (∀ x y z w t : A,
      P.postTriple x y (P.subTriple z w t) =
        P.postTriple (P.postTriple x y z) w t - P.postTriple (P.postTriple x y w) z t +
          P.postD z w (P.postTriple x y t)) ∧
    (∀ x y z w t : A,
      P.postD x y (P.postTriple z w t) =
        P.postTriple (P.postD x y z) w t + P.postTriple z (P.subTriple x y w) t +
          P.postTriple z w (P.subTriple x y t)) ∧
    (∀ x y : A, P.postMul x y ∈ P.toAlgebra.center) ∧
    (∀ x y z : A, P.postTriple x y z ∈ P.toAlgebra.center) ∧
    (∀ x y z : A, P.bracket (P.postMul x y) z = 0) ∧
    (∀ x y z w : A, P.triple (P.postMul x y) z w = 0 ∧ P.triple z w (P.postMul x y) = 0) ∧
    (∀ x y z w : A, P.bracket (P.postTriple x y z) w = 0) ∧
    (∀ x y z w t : A,
      P.triple (P.postTriple x y z) w t = 0 ∧ P.triple w t (P.postTriple x y z) = 0) ∧
    (∀ x y z : A, P.postMul x (P.bracket y z) = 0) ∧
    (∀ x y z w : A, P.postTriple (P.bracket x y) z w = 0) ∧
    (∀ x y z w : A, P.postMul x (P.triple y z w) = 0) ∧
    (∀ x y z w t : A, P.postTriple (P.triple x y z) w t = 0) :=
  ⟨P.postTriple_subBracket_mid, P.postTriple_subBracket_right, P.subTriple_postMul,
    P.postTriple_subTriple_right, P.postD_postTriple, P.postMul_mem_center,
    P.postTriple_mem_center, P.bracket_postMul_left,
    fun x y z w ↦ ⟨P.triple_postMul_left x y z w, P.triple_postMul_right x y z w⟩,
    P.bracket_postTriple_left,
    fun x y z w t ↦ ⟨P.triple_postTriple_left x y z w t, P.triple_postTriple_right x y z w t⟩,
    P.postMul_bracket, P.postTriple_bracket_left, P.postMul_triple, P.postTriple_triple_left⟩

/-- Derived consequences of the post-Lie–Yamaguti axioms: `P.postD x y z` lies in
`P.toAlgebra.center`, annihilates underlying brackets, is skew-symmetric in `(x, y)`, and admits
the commutator expression via `P.subBracket`. -/
theorem postLieYamaguti_derived_identities (P : LieYamaguti.PostAlgebra R A) :
    (∀ x y z : A, P.postD x y z ∈ P.toAlgebra.center) ∧
    (∀ x y z w : A, P.postD x y (P.bracket z w) = 0) ∧
    (∀ x y z w t : A, P.postD x y (P.triple z w t) = 0) ∧
    (∀ x y z : A, P.postD x y z = -P.postD y x z) ∧
    (∀ x y z : A, P.postD x y z =
      P.postTriple z y x - P.postTriple z x y + P.postMul x (P.postMul y z) -
        P.postMul y (P.postMul x z) - P.postMul (P.subBracket x y) z) :=
  ⟨P.postD_mem_center, P.postD_bracket_right, P.postD_triple_right, P.postD_skew,
    P.postD_eq_subBracket⟩

end PostLieIdentities

/-! ### 2. Pre-Lie–Yamaguti algebras, abelian reduction, and weight-zero RBO descent -/

/-- A *pre-Lie–Yamaguti algebra* over a commutative ring `R` is an `R`-module `A` equipped with
an `R`-bilinear binary product `preMul` and an `R`-trilinear ternary product `preTriple`
satisfying the five pre-Lie–Yamaguti compatibility identities (Remark 4.2, `main.tex:809–811`). -/
@[ext]
structure PreLieYamagutiAlgebra (R : Type u) (A : Type v)
    [CommRing R] [AddCommGroup A] [Module R A] where
  /-- Binary `R`-bilinear pre-Lie–Yamaguti product `x * y`. -/
  preMul : A →ₗ[R] A →ₗ[R] A
  /-- Ternary `R`-trilinear pre-Lie–Yamaguti product `{x, y, z}`. -/
  preTriple : A →ₗ[R] A →ₗ[R] A →ₗ[R] A
  /-- Middle-slot commutator compatibility for `preTriple`. -/
  preTriple_subBracket_mid' : ∀ x y z w : A,
    preTriple z (preMul x y - preMul y x) w =
      preTriple (preMul y z) x w - preTriple (preMul x z) y w
  /-- Right-slot commutator compatibility for `preTriple`. -/
  preTriple_subBracket_right' : ∀ x y z w : A,
    preTriple x y (preMul z w - preMul w z) =
      preMul z (preTriple x y w) - preMul w (preTriple x y z)
  /-- Sub-adjacent ternary compatibility with `preMul`. -/
  subTriple_preMul' : ∀ x y z w : A,
    let d := fun u ↦ preTriple u y x - preTriple u x y +
      (preMul (preMul y x) u - preMul y (preMul x u)) -
      (preMul (preMul x y) u - preMul x (preMul y u))
    preMul (d z + preTriple x y z - preTriple y x z) w = d (preMul z w) - preMul z (d w)
  /-- Right-slot sub-adjacent ternary compatibility for `preTriple`. -/
  preTriple_subTriple_right' : ∀ x y z w t : A,
    let d := fun u ↦ preTriple u w z - preTriple u z w +
      (preMul (preMul w z) u - preMul w (preMul z u)) -
      (preMul (preMul z w) u - preMul z (preMul w u))
    preTriple x y (d t + preTriple z w t - preTriple w z t) =
      preTriple (preTriple x y z) w t - preTriple (preTriple x y w) z t + d (preTriple x y t)
  /-- Derivation compatibility of `preD` over `preTriple`. -/
  preD_preTriple' : ∀ x y z w t : A,
    let d := fun u ↦ preTriple u y x - preTriple u x y +
      (preMul (preMul y x) u - preMul y (preMul x u)) -
      (preMul (preMul x y) u - preMul x (preMul y u))
    let st := fun u ↦ d u + preTriple x y u - preTriple y x u
    d (preTriple z w t) = preTriple (d z) w t + preTriple z (st w) t + preTriple z w (st t)

namespace PreLieYamagutiAlgebra

section Operations

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Associator `(x * y) * z - x * (y * z)` of `Pre.preMul`, bundled as an `R`-trilinear map. -/
def preStarAssoc (Pre : PreLieYamagutiAlgebra R A) : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R
    (fun x y ↦
      { toFun := fun z ↦ Pre.preMul (Pre.preMul x y) z - Pre.preMul x (Pre.preMul y z)
        map_add' := fun _ _ ↦ by simp only [map_add]; abel
        map_smul' := fun _ _ ↦ by simp only [map_smul, RingHom.id_apply, smul_sub] })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_sub])

/-- Definitional characterization of `Pre.preStarAssoc`. -/
theorem preStarAssoc_def (Pre : PreLieYamagutiAlgebra R A) :
    (fun x y z ↦ Pre.preStarAssoc x y z) =
      fun x y z ↦ Pre.preMul (Pre.preMul x y) z - Pre.preMul x (Pre.preMul y z) := by rfl

/-- Evaluation formula for `Pre.preStarAssoc`. -/
@[simp, grind =] theorem preStarAssoc_apply (Pre : PreLieYamagutiAlgebra R A) (x y z : A) :
    Pre.preStarAssoc x y z =
      Pre.preMul (Pre.preMul x y) z - Pre.preMul x (Pre.preMul y z) := by rfl

/-- Derived `R`-bilinear endomorphism
`preD x y z = {z, y, x} - {z, x, y} + (y, x, z)_* - (x, y, z)_*` of a pre-Lie–Yamaguti algebra. -/
def preD (Pre : PreLieYamagutiAlgebra R A) : A →ₗ[R] A →ₗ[R] Module.End R A :=
  LinearMap.mk₂ R
    (fun x y ↦
      { toFun := fun z ↦
          Pre.preTriple z y x - Pre.preTriple z x y +
            Pre.preStarAssoc y x z - Pre.preStarAssoc x y z
        map_add' := fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel
        map_smul' := fun _ _ ↦ by
          simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add, smul_sub] })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_add,
        smul_sub])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_add,
        smul_sub])

/-- Definitional characterization of `Pre.preD`. -/
theorem preD_def (Pre : PreLieYamagutiAlgebra R A) :
    (fun x y z ↦ Pre.preD x y z) =
      fun x y z ↦
        Pre.preTriple z y x - Pre.preTriple z x y +
          Pre.preStarAssoc y x z - Pre.preStarAssoc x y z := by rfl

/-- Evaluation formula for `Pre.preD`. -/
@[simp, grind =] theorem preD_apply (Pre : PreLieYamagutiAlgebra R A) (x y z : A) :
    Pre.preD x y z =
      Pre.preTriple z y x - Pre.preTriple z x y +
        Pre.preStarAssoc y x z - Pre.preStarAssoc x y z := by rfl

/-- Sub-adjacent binary commutator `[x, y]_C = x * y - y * x` of a pre-Lie–Yamaguti algebra. -/
def preSubBracket (Pre : PreLieYamagutiAlgebra R A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ Pre.preMul x y - Pre.preMul y x)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])

/-- Definitional characterization of `Pre.preSubBracket`. -/
theorem preSubBracket_def (Pre : PreLieYamagutiAlgebra R A) :
    (fun x y ↦ Pre.preSubBracket x y) = fun x y ↦ Pre.preMul x y - Pre.preMul y x := by rfl

/-- Evaluation formula for `Pre.preSubBracket`. -/
@[simp, grind =] theorem preSubBracket_apply (Pre : PreLieYamagutiAlgebra R A) (x y : A) :
    Pre.preSubBracket x y = Pre.preMul x y - Pre.preMul y x := by rfl

/-- Sub-adjacent ternary bracket `⟪x, y, z⟫_C = preD x y z + {x, y, z} - {y, x, z}` of a
pre-Lie–Yamaguti algebra. -/
def preSubTriple (Pre : PreLieYamagutiAlgebra R A) : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R
    (fun x y ↦
      { toFun := fun z ↦ Pre.preD x y z + Pre.preTriple x y z - Pre.preTriple y x z
        map_add' := fun _ _ ↦ by simp only [map_add]; abel
        map_smul' := fun _ _ ↦ by
          simp only [map_smul, RingHom.id_apply, smul_add, smul_sub] })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_add,
        smul_sub])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_add,
        smul_sub])

/-- Definitional characterization of `Pre.preSubTriple`. -/
theorem preSubTriple_def (Pre : PreLieYamagutiAlgebra R A) :
    (fun x y z ↦ Pre.preSubTriple x y z) =
      fun x y z ↦ Pre.preD x y z + Pre.preTriple x y z - Pre.preTriple y x z := by rfl

/-- Evaluation formula for `Pre.preSubTriple`. -/
@[simp, grind =] theorem preSubTriple_apply (Pre : PreLieYamagutiAlgebra R A) (x y z : A) :
    Pre.preSubTriple x y z = Pre.preD x y z + Pre.preTriple x y z - Pre.preTriple y x z := by rfl

/-- First compatibility identity of a pre-Lie–Yamaguti algebra. -/
theorem preTriple_subBracket_mid (Pre : PreLieYamagutiAlgebra R A) (x y z w : A) :
    Pre.preTriple z (Pre.preSubBracket x y) w =
      Pre.preTriple (Pre.preMul y z) x w - Pre.preTriple (Pre.preMul x z) y w :=
  Pre.preTriple_subBracket_mid' x y z w

/-- Second compatibility identity of a pre-Lie–Yamaguti algebra. -/
theorem preTriple_subBracket_right (Pre : PreLieYamagutiAlgebra R A) (x y z w : A) :
    Pre.preTriple x y (Pre.preSubBracket z w) =
      Pre.preMul z (Pre.preTriple x y w) - Pre.preMul w (Pre.preTriple x y z) :=
  Pre.preTriple_subBracket_right' x y z w

/-- Third compatibility identity of a pre-Lie–Yamaguti algebra. -/
theorem subTriple_preMul (Pre : PreLieYamagutiAlgebra R A) (x y z w : A) :
    Pre.preMul (Pre.preSubTriple x y z) w =
      Pre.preD x y (Pre.preMul z w) - Pre.preMul z (Pre.preD x y w) :=
  Pre.subTriple_preMul' x y z w

/-- Fourth compatibility identity of a pre-Lie–Yamaguti algebra. -/
theorem preTriple_subTriple_right (Pre : PreLieYamagutiAlgebra R A) (x y z w t : A) :
    Pre.preTriple x y (Pre.preSubTriple z w t) =
      Pre.preTriple (Pre.preTriple x y z) w t - Pre.preTriple (Pre.preTriple x y w) z t +
        Pre.preD z w (Pre.preTriple x y t) :=
  Pre.preTriple_subTriple_right' x y z w t

/-- Fifth compatibility identity of a pre-Lie–Yamaguti algebra. -/
theorem preD_preTriple (Pre : PreLieYamagutiAlgebra R A) (x y z w t : A) :
    Pre.preD x y (Pre.preTriple z w t) =
      Pre.preTriple (Pre.preD x y z) w t + Pre.preTriple z (Pre.preSubTriple x y w) t +
        Pre.preTriple z w (Pre.preSubTriple x y t) :=
  Pre.preD_preTriple' x y z w t

end Operations

section Trivial

/-- Trivial pre-Lie–Yamaguti algebra on an `R`-module `A` with zero products. -/
def trivial (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A] :
    PreLieYamagutiAlgebra R A where
  preMul := 0
  preTriple := 0
  preTriple_subBracket_mid' _ _ _ _ := by simp
  preTriple_subBracket_right' _ _ _ _ := by simp
  subTriple_preMul' _ _ _ _ := by simp
  preTriple_subTriple_right' _ _ _ _ _ := by simp
  preD_preTriple' _ _ _ _ _ := by simp

/-- Definitional characterization of `PreLieYamagutiAlgebra.trivial`. -/
theorem trivial_def (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A] :
    (trivial R A).preMul = 0 ∧ (trivial R A).preTriple = 0 :=
  ⟨rfl, rfl⟩

end Trivial

section Operations

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

instance instInhabited : Inhabited (PreLieYamagutiAlgebra R A) := ⟨trivial R A⟩

@[simp] theorem trivial_preMul : (trivial R A).preMul = 0 := by rfl

@[simp] theorem trivial_preTriple : (trivial R A).preTriple = 0 := by rfl

/-! #### Equivalence between abelian post-Lie–Yamaguti algebras and pre-Lie–Yamaguti algebras -/

/-- Any post-Lie–Yamaguti `R`-algebra `P` whose underlying Lie–Yamaguti algebra `P.toAlgebra` is
abelian reduces to a `PreLieYamagutiAlgebra R A` with `(P.postMul, P.postTriple)`. -/
def ofAbelianPostAlgebra (P : LieYamaguti.PostAlgebra R A) (hP : P.toAlgebra.IsAbelian) :
    PreLieYamagutiAlgebra R A where
  preMul := P.postMul
  preTriple := P.postTriple
  preTriple_subBracket_mid' x y z w := by
    have h := P.postTriple_subBracket_mid x y z w
    rwa [P.subBracket_of_isAbelian hP] at h
  preTriple_subBracket_right' x y z w := by
    have h := P.postTriple_subBracket_right x y z w
    rwa [P.subBracket_of_isAbelian hP] at h
  subTriple_preMul' x y z w := by
    have h := P.subTriple_postMul x y z w
    rw [P.subTriple_of_isAbelian hP, P.postD_of_isAbelian hP, P.postD_of_isAbelian hP,
      P.postD_of_isAbelian hP] at h
    simpa only [P.starAssoc_apply] using h
  preTriple_subTriple_right' x y z w t := by
    have h := P.postTriple_subTriple_right x y z w t
    rw [P.subTriple_of_isAbelian hP, P.postD_of_isAbelian hP, P.postD_of_isAbelian hP] at h
    simpa only [P.starAssoc_apply] using h
  preD_preTriple' x y z w t := by
    have h := P.postD_postTriple x y z w t
    rw [P.subTriple_of_isAbelian hP, P.subTriple_of_isAbelian hP, P.postD_of_isAbelian hP,
      P.postD_of_isAbelian hP, P.postD_of_isAbelian hP, P.postD_of_isAbelian hP] at h
    simpa only [P.starAssoc_apply] using h

/-- Definitional characterization of `PreLieYamagutiAlgebra.ofAbelianPostAlgebra`. -/
theorem ofAbelianPostAlgebra_def (P : LieYamaguti.PostAlgebra R A) (hP : P.toAlgebra.IsAbelian) :
    (ofAbelianPostAlgebra P hP).preMul = P.postMul ∧
      (ofAbelianPostAlgebra P hP).preTriple = P.postTriple :=
  ⟨rfl, rfl⟩

@[simp] theorem ofAbelianPostAlgebra_preMul (P : LieYamaguti.PostAlgebra R A)
    (hP : P.toAlgebra.IsAbelian) : (ofAbelianPostAlgebra P hP).preMul = P.postMul := by rfl

@[simp] theorem ofAbelianPostAlgebra_preTriple (P : LieYamaguti.PostAlgebra R A)
    (hP : P.toAlgebra.IsAbelian) : (ofAbelianPostAlgebra P hP).preTriple = P.postTriple := by rfl

theorem ofAbelianPostAlgebra_preStarAssoc (P : LieYamaguti.PostAlgebra R A)
    (hP : P.toAlgebra.IsAbelian) (x y z : A) :
    (ofAbelianPostAlgebra P hP).preStarAssoc x y z = P.starAssoc x y z := by
  simp [P.starAssoc_apply]

theorem ofAbelianPostAlgebra_preD (P : LieYamaguti.PostAlgebra R A)
    (hP : P.toAlgebra.IsAbelian) (x y z : A) :
    (ofAbelianPostAlgebra P hP).preD x y z = P.postD x y z := by
  rw [P.postD_of_isAbelian hP, P.starAssoc_apply, P.starAssoc_apply]
  rfl

theorem ofAbelianPostAlgebra_preSubBracket (P : LieYamaguti.PostAlgebra R A)
    (hP : P.toAlgebra.IsAbelian) (x y : A) :
    (ofAbelianPostAlgebra P hP).preSubBracket x y = P.subBracket x y := by
  simp [P.subBracket_of_isAbelian hP]

theorem ofAbelianPostAlgebra_preSubTriple (P : LieYamaguti.PostAlgebra R A)
    (hP : P.toAlgebra.IsAbelian) (x y z : A) :
    (ofAbelianPostAlgebra P hP).preSubTriple x y z = P.subTriple x y z := by
  rw [P.subTriple_of_isAbelian hP, ← ofAbelianPostAlgebra_preD P hP]
  rfl

/-- Any `PreLieYamagutiAlgebra R A` extends any abelian `LieYamaguti.Algebra R A` (`hLY :
LY.IsAbelian`) to a `LieYamaguti.PostAlgebra R A` via `LieYamaguti.PostAlgebra.ofIsAbelian`. -/
def toPostAlgebra (Pre : PreLieYamagutiAlgebra R A) {LY : LieYamaguti.Algebra R A}
    (hLY : LY.IsAbelian) : LieYamaguti.PostAlgebra R A :=
  LieYamaguti.PostAlgebra.ofIsAbelian hLY Pre.preMul Pre.preTriple
    Pre.preTriple_subBracket_mid' Pre.preTriple_subBracket_right'
    Pre.subTriple_preMul' Pre.preTriple_subTriple_right' Pre.preD_preTriple'

/-- Definitional characterization of `PreLieYamagutiAlgebra.toPostAlgebra`. -/
theorem toPostAlgebra_def (Pre : PreLieYamagutiAlgebra R A) {LY : LieYamaguti.Algebra R A}
    (hLY : LY.IsAbelian) :
    Pre.toPostAlgebra hLY =
      LieYamaguti.PostAlgebra.ofIsAbelian hLY Pre.preMul Pre.preTriple
        Pre.preTriple_subBracket_mid' Pre.preTriple_subBracket_right'
        Pre.subTriple_preMul' Pre.preTriple_subTriple_right' Pre.preD_preTriple' := by rfl

@[simp] theorem toPostAlgebra_toAlgebra (Pre : PreLieYamagutiAlgebra R A)
    {LY : LieYamaguti.Algebra R A} (hLY : LY.IsAbelian) :
    (Pre.toPostAlgebra hLY).toAlgebra = LY :=
  LieYamaguti.PostAlgebra.ofIsAbelian_toAlgebra hLY Pre.preMul Pre.preTriple
    Pre.preTriple_subBracket_mid' Pre.preTriple_subBracket_right'
    Pre.subTriple_preMul' Pre.preTriple_subTriple_right' Pre.preD_preTriple'

@[simp] theorem toPostAlgebra_postMul (Pre : PreLieYamagutiAlgebra R A)
    {LY : LieYamaguti.Algebra R A} (hLY : LY.IsAbelian) :
    (Pre.toPostAlgebra hLY).postMul = Pre.preMul :=
  LieYamaguti.PostAlgebra.ofIsAbelian_postMul hLY Pre.preMul Pre.preTriple
    Pre.preTriple_subBracket_mid' Pre.preTriple_subBracket_right'
    Pre.subTriple_preMul' Pre.preTriple_subTriple_right' Pre.preD_preTriple'

@[simp] theorem toPostAlgebra_postTriple (Pre : PreLieYamagutiAlgebra R A)
    {LY : LieYamaguti.Algebra R A} (hLY : LY.IsAbelian) :
    (Pre.toPostAlgebra hLY).postTriple = Pre.preTriple :=
  LieYamaguti.PostAlgebra.ofIsAbelian_postTriple hLY Pre.preMul Pre.preTriple
    Pre.preTriple_subBracket_mid' Pre.preTriple_subBracket_right'
    Pre.subTriple_preMul' Pre.preTriple_subTriple_right' Pre.preD_preTriple'

/-- The underlying Lie–Yamaguti algebra of `Pre.toPostAlgebra hLY` is abelian. -/
theorem toPostAlgebra_isAbelian (Pre : PreLieYamagutiAlgebra R A) {LY : LieYamaguti.Algebra R A}
    (hLY : LY.IsAbelian) : (Pre.toPostAlgebra hLY).toAlgebra.IsAbelian := by
  rw [Pre.toPostAlgebra_toAlgebra]
  exact hLY

/-- Canonical realization of `Pre : PreLieYamagutiAlgebra R A` as a post-Lie–Yamaguti algebra
over the trivial Lie–Yamaguti algebra `LieYamaguti.Algebra.trivial R A`. -/
def toTrivialPostAlgebra (Pre : PreLieYamagutiAlgebra R A) : LieYamaguti.PostAlgebra R A :=
  Pre.toPostAlgebra (LieYamaguti.Algebra.isAbelian_trivial (R := R) (G := A))

/-- Definitional characterization of `PreLieYamagutiAlgebra.toTrivialPostAlgebra`. -/
theorem toTrivialPostAlgebra_def (Pre : PreLieYamagutiAlgebra R A) :
    Pre.toTrivialPostAlgebra =
      Pre.toPostAlgebra (LieYamaguti.Algebra.isAbelian_trivial (R := R) (G := A)) :=
  Eq.refl Pre.toTrivialPostAlgebra

@[simp] theorem toTrivialPostAlgebra_toAlgebra (Pre : PreLieYamagutiAlgebra R A) :
    Pre.toTrivialPostAlgebra.toAlgebra = LieYamaguti.Algebra.trivial R A :=
  toPostAlgebra_toAlgebra Pre _

@[simp] theorem toTrivialPostAlgebra_postMul (Pre : PreLieYamagutiAlgebra R A) :
    Pre.toTrivialPostAlgebra.postMul = Pre.preMul :=
  toPostAlgebra_postMul Pre _

@[simp] theorem toTrivialPostAlgebra_postTriple (Pre : PreLieYamagutiAlgebra R A) :
    Pre.toTrivialPostAlgebra.postTriple = Pre.preTriple :=
  toPostAlgebra_postTriple Pre _

/-- Sub-adjacent Lie–Yamaguti algebra `(A, preSubBracket, preSubTriple)` of a
`PreLieYamagutiAlgebra R A`. -/
def subAdjacent (Pre : PreLieYamagutiAlgebra R A) : LieYamaguti.Algebra R A :=
  Pre.toTrivialPostAlgebra.subAdjacent

/-- Definitional characterization of `PreLieYamagutiAlgebra.subAdjacent`. -/
theorem subAdjacent_def (Pre : PreLieYamagutiAlgebra R A) :
    Pre.subAdjacent = Pre.toTrivialPostAlgebra.subAdjacent := by rfl

@[simp, grind =] theorem subAdjacent_bracket_apply (Pre : PreLieYamagutiAlgebra R A) (x y : A) :
    Pre.subAdjacent.bracket x y = Pre.preSubBracket x y := by
  rw [subAdjacent_def, toTrivialPostAlgebra_def,
    LieYamaguti.PostAlgebra.subAdjacent_bracket_apply,
    LieYamaguti.PostAlgebra.subBracket_of_isAbelian _
      (Pre.toPostAlgebra_isAbelian (LieYamaguti.Algebra.isAbelian_trivial (R := R) (G := A)))]
  simp

@[simp, grind =] theorem subAdjacent_triple_apply (Pre : PreLieYamagutiAlgebra R A)
    (x y z : A) : Pre.subAdjacent.triple x y z = Pre.preSubTriple x y z := by
  have hAb : Pre.toTrivialPostAlgebra.toAlgebra.IsAbelian :=
    Pre.toPostAlgebra_isAbelian (LieYamaguti.Algebra.isAbelian_trivial (R := R) (G := A))
  rw [subAdjacent_def, LieYamaguti.PostAlgebra.subAdjacent_triple_apply,
    LieYamaguti.PostAlgebra.subTriple_of_isAbelian _ hAb,
    LieYamaguti.PostAlgebra.postD_of_isAbelian _ hAb]
  simp [LieYamaguti.PostAlgebra.starAssoc_apply]

end Operations

end PreLieYamagutiAlgebra

section AbelianPostEquivalence

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

private theorem postAlgebra_eq_of_eq {P₁ P₂ : LieYamaguti.PostAlgebra R A}
    (h1 : P₁.toAlgebra = P₂.toAlgebra) (h2 : P₁.postMul = P₂.postMul)
    (h3 : P₁.postTriple = P₂.postTriple) : P₁ = P₂ := by
  cases P₁; cases P₂; congr

/-- For any fixed abelian Lie–Yamaguti algebra `LY` on `A`, post-Lie–Yamaguti structures on `A`
extending `LY` are in canonical bijection with `PreLieYamagutiAlgebra R A`. -/
def abelianPostAlgebraEquivPreLie (LY : LieYamaguti.Algebra R A) (hLY : LY.IsAbelian) :
    { P : LieYamaguti.PostAlgebra R A // P.toAlgebra = LY } ≃ PreLieYamagutiAlgebra R A where
  toFun P := PreLieYamagutiAlgebra.ofAbelianPostAlgebra P.1 (P.2.symm ▸ hLY)
  invFun Pre := ⟨Pre.toPostAlgebra hLY, Pre.toPostAlgebra_toAlgebra hLY⟩
  left_inv P := Subtype.ext <| postAlgebra_eq_of_eq
    ((PreLieYamagutiAlgebra.ofAbelianPostAlgebra P.1
      (P.2.symm ▸ hLY)).toPostAlgebra_toAlgebra hLY |>.trans P.2.symm)
    ((PreLieYamagutiAlgebra.ofAbelianPostAlgebra P.1
      (P.2.symm ▸ hLY)).toPostAlgebra_postMul hLY)
    ((PreLieYamagutiAlgebra.ofAbelianPostAlgebra P.1
      (P.2.symm ▸ hLY)).toPostAlgebra_postTriple hLY)
  right_inv Pre := PreLieYamagutiAlgebra.ext
    (Pre.toPostAlgebra_postMul hLY) (Pre.toPostAlgebra_postTriple hLY)

/-- Definitional characterization of `abelianPostAlgebraEquivPreLie`. -/
theorem abelianPostAlgebraEquivPreLie_def (LY : LieYamaguti.Algebra R A) (hLY : LY.IsAbelian)
    (P : { P : LieYamaguti.PostAlgebra R A // P.toAlgebra = LY }) :
    abelianPostAlgebraEquivPreLie LY hLY P =
      PreLieYamagutiAlgebra.ofAbelianPostAlgebra P.1 (P.2.symm ▸ hLY) := by rfl

@[simp] theorem abelianPostAlgebraEquivPreLie_apply (LY : LieYamaguti.Algebra R A)
    (hLY : LY.IsAbelian) (P : { P : LieYamaguti.PostAlgebra R A // P.toAlgebra = LY }) :
    abelianPostAlgebraEquivPreLie LY hLY P =
      PreLieYamagutiAlgebra.ofAbelianPostAlgebra P.1 (P.2.symm ▸ hLY) := by rfl

@[simp] theorem abelianPostAlgebraEquivPreLie_symm_apply (LY : LieYamaguti.Algebra R A)
    (hLY : LY.IsAbelian) (Pre : PreLieYamagutiAlgebra R A) :
    ((abelianPostAlgebraEquivPreLie LY hLY).symm Pre : LieYamaguti.PostAlgebra R A) =
      Pre.toPostAlgebra hLY := by rfl

end AbelianPostEquivalence

section SigmaEquiv

variable (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A]

/-- Across all abelian Lie–Yamaguti structures on `A`, abelian-underlying post-Lie–Yamaguti
algebras are in canonical bijection with pairs `(LY, Pre)` of an abelian Lie–Yamaguti algebra `LY`
and a pre-Lie–Yamaguti algebra `Pre` on `A`. -/
def isAbelianPostAlgebraEquivSigmaPreLie :
    { P : LieYamaguti.PostAlgebra R A // P.toAlgebra.IsAbelian } ≃
      { LY : LieYamaguti.Algebra R A // LY.IsAbelian } × PreLieYamagutiAlgebra R A where
  toFun P := ⟨⟨P.1.toAlgebra, P.2⟩, PreLieYamagutiAlgebra.ofAbelianPostAlgebra P.1 P.2⟩
  invFun x := ⟨x.2.toPostAlgebra x.1.2, x.2.toPostAlgebra_isAbelian x.1.2⟩
  left_inv P := Subtype.ext <| postAlgebra_eq_of_eq
    ((PreLieYamagutiAlgebra.ofAbelianPostAlgebra P.1 P.2).toPostAlgebra_toAlgebra P.2)
    ((PreLieYamagutiAlgebra.ofAbelianPostAlgebra P.1 P.2).toPostAlgebra_postMul P.2)
    ((PreLieYamagutiAlgebra.ofAbelianPostAlgebra P.1 P.2).toPostAlgebra_postTriple P.2)
  right_inv x := Prod.ext (Subtype.ext (x.2.toPostAlgebra_toAlgebra x.1.2))
    (PreLieYamagutiAlgebra.ext (x.2.toPostAlgebra_postMul x.1.2)
      (x.2.toPostAlgebra_postTriple x.1.2))

/-- Definitional characterization of `isAbelianPostAlgebraEquivSigmaPreLie`. -/
theorem isAbelianPostAlgebraEquivSigmaPreLie_def
    (P : { P : LieYamaguti.PostAlgebra R A // P.toAlgebra.IsAbelian }) :
    isAbelianPostAlgebraEquivSigmaPreLie R A P =
      (⟨P.1.toAlgebra, P.2⟩, PreLieYamagutiAlgebra.ofAbelianPostAlgebra P.1 P.2) := by rfl

@[simp] theorem isAbelianPostAlgebraEquivSigmaPreLie_apply
    (P : { P : LieYamaguti.PostAlgebra R A // P.toAlgebra.IsAbelian }) :
    isAbelianPostAlgebraEquivSigmaPreLie R A P =
      (⟨P.1.toAlgebra, P.2⟩, PreLieYamagutiAlgebra.ofAbelianPostAlgebra P.1 P.2) := by rfl

@[simp] theorem isAbelianPostAlgebraEquivSigmaPreLie_symm_apply
    (x : { LY : LieYamaguti.Algebra R A // LY.IsAbelian } × PreLieYamagutiAlgebra R A) :
    ((isAbelianPostAlgebraEquivSigmaPreLie R A).symm x : LieYamaguti.PostAlgebra R A) =
      x.2.toPostAlgebra x.1.2 := by rfl

end SigmaEquiv

section AbelianPostEquivalence

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- On an abelian Lie–Yamaguti algebra `LY`, a pair `(pm, pt)` of bilinear and trilinear maps
extends `LY` to a `LieYamaguti.PostAlgebra R A` if and only if `(pm, pt)` defines a
`PreLieYamagutiAlgebra R A`. -/
theorem abelianPostAlgebra_iff_preLieYamaguti (LY : LieYamaguti.Algebra R A) (hLY : LY.IsAbelian)
    (pm : A →ₗ[R] A →ₗ[R] A) (pt : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    (∃ P : LieYamaguti.PostAlgebra R A,
      P.toAlgebra = LY ∧ P.postMul = pm ∧ P.postTriple = pt) ↔
    (∃ Pre : PreLieYamagutiAlgebra R A, Pre.preMul = pm ∧ Pre.preTriple = pt) := by
  constructor
  · rintro ⟨P, h1, rfl, rfl⟩
    exact ⟨PreLieYamagutiAlgebra.ofAbelianPostAlgebra P (h1 ▸ hLY), rfl, rfl⟩
  · rintro ⟨Pre, rfl, rfl⟩
    exact ⟨Pre.toPostAlgebra hLY, Pre.toPostAlgebra_toAlgebra hLY,
      Pre.toPostAlgebra_postMul hLY, Pre.toPostAlgebra_postTriple hLY⟩

end AbelianPostEquivalence

section ZeroWeightRBODescent

variable {R : Type u} {G : Type v} {H : Type w} {V : Type w₁}
variable [CommRing R] [AddCommGroup G] [Module R G]
variable [AddCommGroup H] [Module R H] [AddCommGroup V] [Module R V]

/-- Canonical action of `LYG` on the trivial Lie–Yamaguti algebra `LieYamaguti.Algebra.trivial R V`
induced by a representation `rep : LieYamaguti.Representation LYG V`. -/
def trivialRepAction {LYG : LieYamaguti.Algebra R G} (rep : LieYamaguti.Representation LYG V) :
    LieYamaguti.Action LYG (LieYamaguti.Algebra.trivial R V) :=
  LieYamaguti.Action.ofIsAbelian (LieYamaguti.Algebra.isAbelian_trivial (R := R) (G := V)) rep

/-- Definitional characterization of `trivialRepAction`. -/
theorem trivialRepAction_def {LYG : LieYamaguti.Algebra R G}
    (rep : LieYamaguti.Representation LYG V) :
    trivialRepAction rep =
      LieYamaguti.Action.ofIsAbelian
        (LieYamaguti.Algebra.isAbelian_trivial (R := R) (G := V)) rep := by
  rfl

@[simp] theorem trivialRepAction_rho_apply {LYG : LieYamaguti.Algebra R G}
    (rep : LieYamaguti.Representation LYG V) (x : G) (v : V) :
    (trivialRepAction rep).rho x v = rep.rho x v :=
  congrArg (fun r : LieYamaguti.Representation LYG V ↦ r.rho x v)
    (LieYamaguti.Action.ofIsAbelian_toRepresentation _ rep)

@[simp] theorem trivialRepAction_theta_apply {LYG : LieYamaguti.Algebra R G}
    (rep : LieYamaguti.Representation LYG V) (x y : G) (v : V) :
    (trivialRepAction rep).theta x y v = rep.theta x y v :=
  congrArg (fun r : LieYamaguti.Representation LYG V ↦ r.theta x y v)
    (LieYamaguti.Action.ofIsAbelian_toRepresentation _ rep)

@[simp] theorem trivialRepAction_derivOp_apply {LYG : LieYamaguti.Algebra R G}
    (rep : LieYamaguti.Representation LYG V) (x y : G) (v : V) :
    (trivialRepAction rep).derivOp x y v = rep.derivOp x y v :=
  congrArg (fun r : LieYamaguti.Representation LYG V ↦ r.derivOp x y v)
    (LieYamaguti.Action.ofIsAbelian_toRepresentation _ rep)

/-- Exact characterization of a relative Rota–Baxter operator `T : V →ₗ[R] G` of weight `0` with
respect to a representation `rep : LieYamaguti.Representation LYG V` (`main.tex` line 810). -/
theorem isRelativeRotaBaxterOp_zero_trivialRepAction_iff {LYG : LieYamaguti.Algebra R G}
    (rep : LieYamaguti.Representation LYG V) (T : V →ₗ[R] G) :
    LieYamaguti.IsRelativeRotaBaxterOp (trivialRepAction rep) 0 T ↔
      (∀ u v : V, LYG.bracket (T u) (T v) = T (rep.rho (T u) v - rep.rho (T v) u)) ∧
      (∀ u v w : V, LYG.triple (T u) (T v) (T w) =
        T (rep.derivOp (T u) (T v) w + rep.theta (T v) (T w) u - rep.theta (T u) (T w) v)) := by
  simp [LieYamaguti.isRelativeRotaBaxterOp_iff]

/-- Every relative Rota–Baxter operator `T : V →ₗ[R] G` of weight `0` with respect to a
representation `rep` induces a `PreLieYamagutiAlgebra R V` with `u * v = rep.rho (T u) v` and
`{u, v, w} = rep.theta (T v) (T w) u` (Remark 4.2, `main.tex:809–811`). -/
def repRBOZeroPreLieYamaguti {LYG : LieYamaguti.Algebra R G}
    (rep : LieYamaguti.Representation LYG V) (T : V →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp (trivialRepAction rep) 0 T) :
    PreLieYamagutiAlgebra R V :=
  let hT1 : LieYamaguti.IsRelativeRotaBaxterOp (trivialRepAction rep) 1 T :=
    (LieYamaguti.isRelativeRotaBaxterOp_iff_of_isAbelian
      (LieYamaguti.Algebra.isAbelian_trivial (R := R) (G := V)) 0 1 T).mp hT
  PreLieYamagutiAlgebra.ofAbelianPostAlgebra ((trivialRepAction rep).rboPostAlgebra T hT1)
    (by rw [LieYamaguti.Action.rboPostAlgebra_toAlgebra]
        exact LieYamaguti.Algebra.isAbelian_trivial (R := R) (G := V))

/-- Definitional characterization of `repRBOZeroPreLieYamaguti`. -/
theorem repRBOZeroPreLieYamaguti_def {LYG : LieYamaguti.Algebra R G}
    (rep : LieYamaguti.Representation LYG V) (T : V →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp (trivialRepAction rep) 0 T) :
    repRBOZeroPreLieYamaguti rep T hT =
      PreLieYamagutiAlgebra.ofAbelianPostAlgebra
        ((trivialRepAction rep).rboPostAlgebra T
          ((LieYamaguti.isRelativeRotaBaxterOp_iff_of_isAbelian
            (LieYamaguti.Algebra.isAbelian_trivial (R := R) (G := V)) 0 1 T).mp hT))
        (by rw [LieYamaguti.Action.rboPostAlgebra_toAlgebra]
            exact LieYamaguti.Algebra.isAbelian_trivial (R := R) (G := V)) := by
  rfl

@[simp] theorem repRBOZeroPreLieYamaguti_preMul_apply {LYG : LieYamaguti.Algebra R G}
    (rep : LieYamaguti.Representation LYG V) (T : V →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp (trivialRepAction rep) 0 T) (u v : V) :
    (repRBOZeroPreLieYamaguti rep T hT).preMul u v = rep.rho (T u) v := by
  rw [repRBOZeroPreLieYamaguti_def, PreLieYamagutiAlgebra.ofAbelianPostAlgebra_preMul,
    LieYamaguti.Action.rboPostAlgebra_postMul_apply, trivialRepAction_rho_apply]

@[simp] theorem repRBOZeroPreLieYamaguti_preTriple_apply {LYG : LieYamaguti.Algebra R G}
    (rep : LieYamaguti.Representation LYG V) (T : V →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp (trivialRepAction rep) 0 T) (u v w : V) :
    (repRBOZeroPreLieYamaguti rep T hT).preTriple u v w = rep.theta (T v) (T w) u := by
  rw [repRBOZeroPreLieYamaguti_def, PreLieYamagutiAlgebra.ofAbelianPostAlgebra_preTriple,
    LieYamaguti.Action.rboPostAlgebra_postTriple_apply, trivialRepAction_theta_apply]

theorem repRBOZeroPreLieYamaguti_preD_apply {LYG : LieYamaguti.Algebra R G}
    (rep : LieYamaguti.Representation LYG V) (T : V →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp (trivialRepAction rep) 0 T) (u v w : V) :
    (repRBOZeroPreLieYamaguti rep T hT).preD u v w = rep.derivOp (T u) (T v) w := by
  rw [repRBOZeroPreLieYamaguti_def, PreLieYamagutiAlgebra.ofAbelianPostAlgebra_preD,
    LieYamaguti.Action.rboPostAlgebra_postD_apply, trivialRepAction_derivOp_apply]

/-- Reinterprets a weight-`0` relative Rota–Baxter operator with respect to an action `act` as a
weight-`0` relative Rota–Baxter operator with respect to `trivialRepAction act.toRepresentation`.
-/
theorem isRBOZero_trivialRepAction_of_action {LYG : LieYamaguti.Algebra R G}
    {LYH : LieYamaguti.Algebra R H} (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 0 T) :
    LieYamaguti.IsRelativeRotaBaxterOp (trivialRepAction act.toRepresentation) 0 T := by
  rw [isRelativeRotaBaxterOp_zero_trivialRepAction_iff]
  refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩
  · simpa using hT.map_bracket u v
  · simpa using hT.map_triple u v w

/-- Any relative Rota–Baxter operator `T : H →ₗ[R] G` of weight `0` with respect to an action
`act : LieYamaguti.Action LYG LYH` induces a `PreLieYamagutiAlgebra R H` with
`u * v = act.rho (T u) v` and `{u, v, w} = act.theta (T v) (T w) u` (Remark 4.2). -/
def actionRBOZeroPreLieYamaguti {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 0 T) : PreLieYamagutiAlgebra R H :=
  repRBOZeroPreLieYamaguti act.toRepresentation T (isRBOZero_trivialRepAction_of_action act T hT)

/-- Definitional characterization of `actionRBOZeroPreLieYamaguti`. -/
theorem actionRBOZeroPreLieYamaguti_def {LYG : LieYamaguti.Algebra R G}
    {LYH : LieYamaguti.Algebra R H} (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 0 T) :
    actionRBOZeroPreLieYamaguti act T hT =
      repRBOZeroPreLieYamaguti act.toRepresentation T
        (isRBOZero_trivialRepAction_of_action act T hT) := by
  rfl

@[simp] theorem actionRBOZeroPreLieYamaguti_preMul_apply {LYG : LieYamaguti.Algebra R G}
    {LYH : LieYamaguti.Algebra R H} (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 0 T) (u v : H) :
    (actionRBOZeroPreLieYamaguti act T hT).preMul u v = act.rho (T u) v :=
  repRBOZeroPreLieYamaguti_preMul_apply act.toRepresentation T _ u v

@[simp] theorem actionRBOZeroPreLieYamaguti_preTriple_apply {LYG : LieYamaguti.Algebra R G}
    {LYH : LieYamaguti.Algebra R H} (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 0 T) (u v w : H) :
    (actionRBOZeroPreLieYamaguti act T hT).preTriple u v w = act.theta (T v) (T w) u :=
  repRBOZeroPreLieYamaguti_preTriple_apply act.toRepresentation T _ u v w

theorem actionRBOZeroPreLieYamaguti_preD_apply {LYG : LieYamaguti.Algebra R G}
    {LYH : LieYamaguti.Algebra R H} (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 0 T) (u v w : H) :
    (actionRBOZeroPreLieYamaguti act T hT).preD u v w = act.derivOp (T u) (T v) w :=
  repRBOZeroPreLieYamaguti_preD_apply act.toRepresentation T _ u v w

/-- When `LYH` is abelian, the weight-`0` RBO pre-Lie–Yamaguti algebra
`actionRBOZeroPreLieYamaguti act T hT` coincides with the abelian reduction
`PreLieYamagutiAlgebra.ofAbelianPostAlgebra` of `act.rboPostAlgebra T hT1`. -/
theorem actionRBOZeroPreLieYamaguti_eq_ofAbelianPostAlgebra {LYG : LieYamaguti.Algebra R G}
    {LYH : LieYamaguti.Algebra R H} (act : LieYamaguti.Action LYG LYH) (hH : LYH.IsAbelian)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp act 0 T) :
    actionRBOZeroPreLieYamaguti act T hT =
      PreLieYamagutiAlgebra.ofAbelianPostAlgebra
        (act.rboPostAlgebra T
          ((LieYamaguti.isRelativeRotaBaxterOp_iff_of_isAbelian hH 0 1 T).mp hT))
        (by rw [LieYamaguti.Action.rboPostAlgebra_toAlgebra]; exact hH) := by
  ext u v w <;> simp

end ZeroWeightRBODescent

/-! ### 3. Homomorphisms and isomorphisms of post-Lie–Yamaguti algebras -/

section Morphisms

variable {R : Type u} {A₁ : Type v} {A₂ : Type w} [CommRing R]
variable [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
variable {P₁ : LieYamaguti.PostAlgebra R A₁} {P₂ : LieYamaguti.PostAlgebra R A₂}

/-- Characterization of post-Lie–Yamaguti homomorphisms `LieYamaguti.PostHom P₁ P₂` as
`R`-linear maps preserving `bracket`, `triple`, `postMul`, and `postTriple` (Definition 4.3,
`main.tex:813–819`). -/
theorem postHom_characterization (P₁ : LieYamaguti.PostAlgebra R A₁)
    (P₂ : LieYamaguti.PostAlgebra R A₂) (ψ : A₁ →ₗ[R] A₂) :
    (∃ f : LieYamaguti.PostHom P₁ P₂, (f : A₁ →ₗ[R] A₂) = ψ) ↔
      (∀ x y : A₁, ψ (P₁.bracket x y) = P₂.bracket (ψ x) (ψ y)) ∧
      (∀ x y z : A₁, ψ (P₁.triple x y z) = P₂.triple (ψ x) (ψ y) (ψ z)) ∧
      (∀ x y : A₁, ψ (P₁.postMul x y) = P₂.postMul (ψ x) (ψ y)) ∧
      (∀ x y z : A₁, ψ (P₁.postTriple x y z) = P₂.postTriple (ψ x) (ψ y) (ψ z)) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.map_bracket, f.map_triple, f.map_postMul, f.map_postTriple⟩
  · rintro ⟨hbr, htr, hpm, hpt⟩
    exact ⟨{ toLinearMap := ψ
             map_bracket' := hbr
             map_triple' := htr
             map_postMul' := hpm
             map_postTriple' := hpt }, rfl⟩

/-- Every `LieYamaguti.PostHom P₁ P₂` preserves the auxiliary operations `starAssoc`, `postD`,
`subBracket`, and `subTriple`. -/
theorem postHom_preserves_auxiliary (f : LieYamaguti.PostHom P₁ P₂) (x y z : A₁) :
    f (P₁.starAssoc x y z) = P₂.starAssoc (f x) (f y) (f z) ∧
    f (P₁.postD x y z) = P₂.postD (f x) (f y) (f z) ∧
    f (P₁.subBracket x y) = P₂.subBracket (f x) (f y) ∧
    f (P₁.subTriple x y z) = P₂.subTriple (f x) (f y) (f z) :=
  ⟨f.map_starAssoc x y z, f.map_postD x y z, f.map_subBracket x y, f.map_subTriple x y z⟩

/-- Any bijective homomorphism `ψ : LieYamaguti.PostHom P₁ P₂` upgrades to a post-Lie–Yamaguti
isomorphism `LieYamaguti.PostEquiv P₁ P₂` (Definition 4.3). -/
noncomputable def postEquivOfBijective (ψ : LieYamaguti.PostHom P₁ P₂)
    (hψ : Function.Bijective ψ) : LieYamaguti.PostEquiv P₁ P₂ :=
  LieYamaguti.PostEquiv.ofBijective ψ hψ

/-- Definitional characterization of `postEquivOfBijective`. -/
theorem postEquivOfBijective_def (ψ : LieYamaguti.PostHom P₁ P₂) (hψ : Function.Bijective ψ) :
    postEquivOfBijective ψ hψ = LieYamaguti.PostEquiv.ofBijective ψ hψ := by
  rfl

@[simp] theorem postEquivOfBijective_apply (ψ : LieYamaguti.PostHom P₁ P₂)
    (hψ : Function.Bijective ψ) (x : A₁) : postEquivOfBijective ψ hψ x = ψ x :=
  LieYamaguti.PostEquiv.ofBijective_apply ψ hψ x

@[simp] theorem toPostHom_postEquivOfBijective (ψ : LieYamaguti.PostHom P₁ P₂)
    (hψ : Function.Bijective ψ) : (postEquivOfBijective ψ hψ).toPostHom = ψ :=
  LieYamaguti.PostEquiv.toPostHom_ofBijective ψ hψ

/-- A post-Lie–Yamaguti homomorphism is bijective if and only if it is the underlying map of a
`LieYamaguti.PostEquiv`. -/
theorem postHom_bijective_iff_exists_equiv (ψ : LieYamaguti.PostHom P₁ P₂) :
    Function.Bijective ψ ↔ ∃ e : LieYamaguti.PostEquiv P₁ P₂, e.toPostHom = ψ := by
  constructor
  · intro hψ
    exact ⟨postEquivOfBijective ψ hψ, toPostHom_postEquivOfBijective ψ hψ⟩
  · rintro ⟨e, rfl⟩
    rw [e.coe_toPostHom]
    exact (e : LieYamaguti.Equiv P₁.toAlgebra P₂.toAlgebra).toLinearEquiv.bijective

end Morphisms

/-! ### 4. Sub-adjacent Lie–Yamaguti algebra, action, identity RBO, and functoriality -/

section SubAdjacent

variable {R : Type u} {A₁ : Type v} {A₂ : Type w} {A₃ : Type w₁} [CommRing R]
variable [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
variable [AddCommGroup A₃] [Module R A₃]

/-- **Theorem 4.4 (`main.tex:822–831`)**: every post-Lie–Yamaguti `R`-algebra
`P : LieYamaguti.PostAlgebra R A₁` induces:
1. the sub-adjacent Lie–Yamaguti algebra `P.subAdjacent` (`A^c`) with brackets `[x, y]_C` and
   `⟪x, y, z⟫_C`,
2. the canonical action `P.subAdjacentAction` of `P.subAdjacent` on `P.toAlgebra` given by
   `L(x) z = x * z`, `R(x, y) z = {z, x, y}`, and `D_{L,R}(x, y) z = {x, y, z}_D`, and
3. the weight-`1` relative Rota–Baxter property of the identity map
   `LinearMap.id : A₁ →ₗ[R] A₁` with respect to `P.subAdjacentAction`. -/
theorem subAdjacent_structure_and_rbo (P : LieYamaguti.PostAlgebra R A₁) :
    (∀ x y : A₁, P.subAdjacent.bracket x y = P.subBracket x y) ∧
    (∀ x y z : A₁, P.subAdjacent.triple x y z = P.subTriple x y z) ∧
    (∀ x z : A₁, P.subAdjacentAction.rho x z = P.postMul x z) ∧
    (∀ x y z : A₁, P.subAdjacentAction.theta x y z = P.postTriple z x y) ∧
    (∀ x y z : A₁, P.subAdjacentAction.derivOp x y z = P.postD x y z) ∧
    LieYamaguti.IsRelativeRotaBaxterOp P.subAdjacentAction 1 LinearMap.id :=
  ⟨P.subAdjacent_bracket_apply, P.subAdjacent_triple_apply, P.subAdjacentAction_rho_apply,
    P.subAdjacentAction_theta_apply, P.subAdjacentAction_derivOp_apply,
    P.isRelativeRotaBaxterOp_id⟩

/-- **Corollary 4.5 (`main.tex:870–873`)**: functoriality of the sub-adjacent
Lie–Yamaguti algebra on post-Lie–Yamaguti homomorphisms: every `φ : LieYamaguti.PostHom P₁ P₂`
induces a Lie–Yamaguti homomorphism `φ.toSubAdjacentHom : LieYamaguti.Hom P₁.subAdjacent
P₂.subAdjacent`, preserving identities and compositions. -/
theorem subAdjacentHom_functorial {P₁ : LieYamaguti.PostAlgebra R A₁}
    {P₂ : LieYamaguti.PostAlgebra R A₂} {P₃ : LieYamaguti.PostAlgebra R A₃}
    (ψ : LieYamaguti.PostHom P₂ P₃) (φ : LieYamaguti.PostHom P₁ P₂) :
    (∀ x : A₁, φ.toSubAdjacentHom x = φ x) ∧
    (LieYamaguti.PostHom.id : LieYamaguti.PostHom P₁ P₁).toSubAdjacentHom =
      LieYamaguti.Hom.id ∧
    (ψ.comp φ).toSubAdjacentHom = ψ.toSubAdjacentHom.comp φ.toSubAdjacentHom :=
  ⟨φ.toSubAdjacentHom_apply, LieYamaguti.PostHom.toSubAdjacentHom_id,
    LieYamaguti.PostHom.toSubAdjacentHom_comp ψ φ⟩

/-- Functoriality of the sub-adjacent Lie–Yamaguti algebra on post-Lie–Yamaguti equivalences:
every `e : LieYamaguti.PostEquiv P₁ P₂` induces a Lie–Yamaguti equivalence
`e.toSubAdjacentEquiv : LieYamaguti.Equiv P₁.subAdjacent P₂.subAdjacent`, commuting with `refl`,
`symm`, `trans`, and `toHom`. -/
theorem subAdjacentEquiv_functorial {P₁ : LieYamaguti.PostAlgebra R A₁}
    {P₂ : LieYamaguti.PostAlgebra R A₂} {P₃ : LieYamaguti.PostAlgebra R A₃}
    (e₁ : LieYamaguti.PostEquiv P₁ P₂) (e₂ : LieYamaguti.PostEquiv P₂ P₃) :
    (∀ x : A₁, e₁.toSubAdjacentEquiv x = e₁ x) ∧
    (LieYamaguti.PostEquiv.refl : LieYamaguti.PostEquiv P₁ P₁).toSubAdjacentEquiv =
      LieYamaguti.Equiv.refl ∧
    e₁.symm.toSubAdjacentEquiv = e₁.toSubAdjacentEquiv.symm ∧
    (e₁.trans e₂).toSubAdjacentEquiv = e₁.toSubAdjacentEquiv.trans e₂.toSubAdjacentEquiv ∧
    e₁.toSubAdjacentEquiv.toHom = e₁.toPostHom.toSubAdjacentHom :=
  ⟨e₁.toSubAdjacentEquiv_apply, LieYamaguti.PostEquiv.toSubAdjacentEquiv_refl,
    LieYamaguti.PostEquiv.toSubAdjacentEquiv_symm e₁,
    LieYamaguti.PostEquiv.toSubAdjacentEquiv_trans e₁ e₂,
    LieYamaguti.PostEquiv.toSubAdjacentEquiv_toHom e₁⟩

end SubAdjacent

/-! ### 5. Post-Lie–Yamaguti and descent algebras of weight-`1` relative Rota–Baxter operators -/

section FromRBO

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}

/-- **Theorem 4.6 (`main.tex:876–906`)**: every weight-`1` relative
Rota–Baxter operator `T : H →ₗ[R] G` with respect to `act : LieYamaguti.Action LYG LYH` induces a
post-Lie–Yamaguti algebra `act.rboPostAlgebra T hT` on `H` extending `LYH` with
`u * v = act.rho (T u) v`, `{u, v, w} = act.theta (T v) (T w) u`, and
`{u, v, w}_D = act.derivOp (T u) (T v) w`. -/
theorem rbo_induces_postLieYamaguti (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) :
    (act.rboPostAlgebra T hT).toAlgebra = LYH ∧
    (∀ u v : H, (act.rboPostAlgebra T hT).postMul u v = act.rho (T u) v) ∧
    (∀ u v w : H, (act.rboPostAlgebra T hT).postTriple u v w = act.theta (T v) (T w) u) ∧
    (∀ u v w : H, (act.rboPostAlgebra T hT).postD u v w = act.derivOp (T u) (T v) w) :=
  ⟨act.rboPostAlgebra_toAlgebra T hT, act.rboPostAlgebra_postMul_apply T hT,
    act.rboPostAlgebra_postTriple_apply T hT, act.rboPostAlgebra_postD_apply T hT⟩

/-- Round-trip identity: applying `Action.rboPostAlgebra` to `LinearMap.id` on
`P.subAdjacentAction` recovers `P` identically. -/
theorem subAdjacent_rboPostAlgebra_roundTrip {A : Type v} [AddCommGroup A] [Module R A]
    (P : LieYamaguti.PostAlgebra R A) :
    P.subAdjacentAction.rboPostAlgebra LinearMap.id P.isRelativeRotaBaxterOp_id = P :=
  P.rboPostAlgebra_subAdjacentAction_id

/-- **Corollary 4.7 (`main.tex:909–917`)**: every weight-`1` relative
Rota–Baxter operator `T : H →ₗ[R] G` with respect to `act` defines the descent Lie–Yamaguti
algebra `act.descentAlgebra T hT` (`H_T`) on `H`, coinciding with `(act.rboPostAlgebra T
hT).subAdjacent`, and `T` itself is a Lie–Yamaguti homomorphism `act.descentHom T hT :
LieYamaguti.Hom (act.descentAlgebra T hT) LYG`. -/
theorem descent_structure_and_hom (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) :
    act.descentAlgebra T hT = (act.rboPostAlgebra T hT).subAdjacent ∧
    (∀ u v : H, (act.descentAlgebra T hT).bracket u v =
      act.rho (T u) v - act.rho (T v) u + LYH.bracket u v) ∧
    (∀ u v w : H, (act.descentAlgebra T hT).triple u v w =
      act.derivOp (T u) (T v) w + act.theta (T v) (T w) u - act.theta (T u) (T w) v +
        LYH.triple u v w) ∧
    (∀ u : H, act.descentHom T hT u = T u) ∧
    (∀ u v : H, T ((act.descentAlgebra T hT).bracket u v) = LYG.bracket (T u) (T v)) ∧
    (∀ u v w : H, T ((act.descentAlgebra T hT).triple u v w) = LYG.triple (T u) (T v) (T w)) :=
  ⟨act.descentAlgebra_def T hT, act.descentAlgebra_bracket_apply T hT,
    act.descentAlgebra_triple_apply T hT, act.descentHom_apply T hT,
    fun u v ↦ by simpa only [act.descentHom_apply T hT] using (act.descentHom T hT).map_bracket u v,
    fun u v w ↦ by
      simpa only [act.descentHom_apply T hT] using (act.descentHom T hT).map_triple u v w⟩

/-- **Proposition 4.8 (`main.tex:919–938`) — homomorphism part**: every
homomorphism `φ : LieYamaguti.RBOHom act T' T` between weight-`1` relative Rota–Baxter operators
induces a post-Lie–Yamaguti homomorphism `φ.toPostHom hT' hT : LieYamaguti.PostHom
(act.rboPostAlgebra T' hT') (act.rboPostAlgebra T hT)` and a descent Lie–Yamaguti homomorphism
`φ.toDescentHom hT' hT : LieYamaguti.Hom (act.descentAlgebra T' hT') (act.descentAlgebra T hT)`
intertwining `descentHom`. -/
theorem rboHom_toPostHom_and_toDescentHom (act : LieYamaguti.Action LYG LYH)
    {T₁ T₂ T₃ : H →ₗ[R] G}
    (φ : LieYamaguti.RBOHom act T₂ T₃) (ψ : LieYamaguti.RBOHom act T₁ T₂)
    (hT₁ : LieYamaguti.IsRelativeRotaBaxterOp act 1 T₁)
    (hT₂ : LieYamaguti.IsRelativeRotaBaxterOp act 1 T₂)
    (hT₃ : LieYamaguti.IsRelativeRotaBaxterOp act 1 T₃) :
    (∀ u : H, ψ.toPostHom hT₁ hT₂ u = ψ.psiH u) ∧
    (LieYamaguti.RBOHom.id act T₁).toPostHom hT₁ hT₁ = LieYamaguti.PostHom.id ∧
    (φ.comp ψ).toPostHom hT₁ hT₃ = (φ.toPostHom hT₂ hT₃).comp (ψ.toPostHom hT₁ hT₂) ∧
    (∀ u : H, ψ.toDescentHom hT₁ hT₂ u = ψ.psiH u) ∧
    (act.descentHom T₂ hT₂).comp (ψ.toDescentHom hT₁ hT₂) =
      ψ.psiG.comp (act.descentHom T₁ hT₁) :=
  ⟨ψ.toPostHom_apply hT₁ hT₂, LieYamaguti.RBOHom.toPostHom_id hT₁,
    LieYamaguti.RBOHom.toPostHom_comp φ ψ hT₁ hT₂ hT₃, ψ.toDescentHom_apply hT₁ hT₂,
    ψ.descentHom_comp_toDescentHom hT₁ hT₂⟩

/-- **Proposition 4.8 (`main.tex:919–938`) — isomorphism part**: every
equivalence `e : LieYamaguti.RBOEquiv act T' T` between weight-`1` relative Rota–Baxter operators
induces a post-Lie–Yamaguti equivalence `e.toPostEquiv hT' hT` and a descent Lie–Yamaguti
equivalence `e.toDescentEquiv hT' hT`. -/
theorem rboEquiv_toPostEquiv_and_toDescentEquiv (act : LieYamaguti.Action LYG LYH)
    {T' T : H →ₗ[R] G} (e : LieYamaguti.RBOEquiv act T' T)
    (hT' : LieYamaguti.IsRelativeRotaBaxterOp act 1 T')
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) :
    (∀ u : H, e.toPostEquiv hT' hT u = e.psiH u) ∧
    (∀ u : H, (e.toPostEquiv hT' hT).symm u = e.psiH.symm u) ∧
    (e.toPostEquiv hT' hT).toPostHom = e.toRBOHom.toPostHom hT' hT ∧
    (∀ u : H, e.toDescentEquiv hT' hT u = e.psiH u) ∧
    (∀ u : H, (e.toDescentEquiv hT' hT).symm u = e.psiH.symm u) ∧
    (e.toDescentEquiv hT' hT).toHom = e.toRBOHom.toDescentHom hT' hT :=
  ⟨e.toPostEquiv_apply hT' hT, e.toPostEquiv_symm_apply hT' hT, e.toPostEquiv_toPostHom hT' hT,
    e.toDescentEquiv_apply hT' hT, e.toDescentEquiv_symm_apply hT' hT,
    e.toDescentEquiv_toHom hT' hT⟩

end FromRBO

/-! ### 6. Non-vacuity witness on the four-dimensional non-Lie Lie–Yamaguti algebra -/

section NonVacuityWitness

open LieYamaguti (FourDimNonLie)
open LieYamaguti.FourDimNonLie (e₁ e₂)

/-- Adjoint action of `LieYamaguti.FourDimNonLie R` on itself via `derived_le_center`. -/
def fourDimAdjointAction (R : Type u) [CommRing R] :
    LieYamaguti.Action (FourDimNonLie.algebra R) (FourDimNonLie.algebra R) :=
  LieYamaguti.Action.adjointAction (FourDimNonLie.derived_le_center (R := R))

/-- Definitional characterization of `fourDimAdjointAction`. -/
theorem fourDimAdjointAction_def (R : Type u) [CommRing R] :
    fourDimAdjointAction R =
      LieYamaguti.Action.adjointAction (FourDimNonLie.derived_le_center (R := R)) := by
  rfl

@[simp] theorem fourDimAdjointAction_rho_apply {R : Type u} [CommRing R]
    (x y : FourDimNonLie R) :
    (fourDimAdjointAction R).rho x y = (FourDimNonLie.algebra R).bracket x y :=
  LieYamaguti.Action.adjointAction_rho_apply (FourDimNonLie.derived_le_center (R := R)) x y

@[simp] theorem fourDimAdjointAction_theta_apply {R : Type u} [CommRing R]
    (x y z : FourDimNonLie R) :
    (fourDimAdjointAction R).theta x y z = (FourDimNonLie.algebra R).triple z x y :=
  LieYamaguti.Action.adjointAction_theta_apply (FourDimNonLie.derived_le_center (R := R)) x y z

@[simp] theorem fourDimAdjointAction_derivOp_apply {R : Type u} [CommRing R]
    (x y z : FourDimNonLie R) :
    (fourDimAdjointAction R).derivOp x y z = (FourDimNonLie.algebra R).triple x y z :=
  LieYamaguti.Action.adjointAction_derivOp_apply (FourDimNonLie.derived_le_center (R := R)) x y z

/-- Coordinate projection `P(c₁, c₂, c₃, c₄) = (c₁, 0, 0, 0)` onto the abelian subalgebra
`R · e₁` along the complementary submodule `span_R {e₂, e₃, e₄}` containing the derived ideal. -/
def fourDimProj (R : Type u) [CommRing R] : FourDimNonLie R →ₗ[R] FourDimNonLie R where
  toFun x := ⟨x.c₁, 0, 0, 0⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- Definitional characterization of `fourDimProj`. -/
theorem fourDimProj_def (R : Type u) [CommRing R] :
    ∀ x : FourDimNonLie R, fourDimProj R x = ⟨x.c₁, 0, 0, 0⟩ :=
  fun _ ↦ rfl

@[simp] theorem fourDimProj_apply {R : Type u} [CommRing R] (x : FourDimNonLie R) :
    fourDimProj R x = ⟨x.c₁, 0, 0, 0⟩ := by
  rfl

/-- `fourDimProj R` is a relative Rota–Baxter operator of every weight `wt : R` (in particular,
weights `1` and `0`) on `LieYamaguti.FourDimNonLie R` with respect to `fourDimAdjointAction R`. -/
theorem fourDimProj_isRelativeRotaBaxterOp (R : Type u) [CommRing R] (wt : R) :
    LieYamaguti.IsRelativeRotaBaxterOp (fourDimAdjointAction R) wt (fourDimProj R) := by
  rw [LieYamaguti.isRelativeRotaBaxterOp_iff]
  refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩
  · ext <;> simp [FourDimNonLie.algebra_bracket_apply]
  · ext <;> simp [FourDimNonLie.algebra_triple_apply]

/-- Non-degenerate bundled `LieYamaguti.PostAlgebra R (FourDimNonLie R)` induced by the weight-`1`
relative Rota–Baxter projection `fourDimProj R`. -/
def fourDimPostAlgebra (R : Type u) [CommRing R] :
    LieYamaguti.PostAlgebra R (FourDimNonLie R) :=
  (fourDimAdjointAction R).rboPostAlgebra (fourDimProj R) (fourDimProj_isRelativeRotaBaxterOp R 1)

/-- Definitional characterization of `fourDimPostAlgebra`. -/
theorem fourDimPostAlgebra_def (R : Type u) [CommRing R] :
    fourDimPostAlgebra R =
      (fourDimAdjointAction R).rboPostAlgebra (fourDimProj R)
        (fourDimProj_isRelativeRotaBaxterOp R 1) := by
  rfl

@[simp] theorem fourDimPostAlgebra_toAlgebra (R : Type u) [CommRing R] :
    (fourDimPostAlgebra R).toAlgebra = FourDimNonLie.algebra R :=
  (fourDimAdjointAction R).rboPostAlgebra_toAlgebra (fourDimProj R)
    (fourDimProj_isRelativeRotaBaxterOp R 1)

@[simp] theorem fourDimPostAlgebra_postMul_apply {R : Type u} [CommRing R]
    (x y : FourDimNonLie R) :
    (fourDimPostAlgebra R).postMul x y =
      (FourDimNonLie.algebra R).bracket (fourDimProj R x) y := by
  rw [fourDimPostAlgebra_def, LieYamaguti.Action.rboPostAlgebra_postMul_apply,
    fourDimAdjointAction_rho_apply]

@[simp] theorem fourDimPostAlgebra_postTriple_apply {R : Type u} [CommRing R]
    (x y z : FourDimNonLie R) :
    (fourDimPostAlgebra R).postTriple x y z =
      (FourDimNonLie.algebra R).triple x (fourDimProj R y) (fourDimProj R z) := by
  rw [fourDimPostAlgebra_def, LieYamaguti.Action.rboPostAlgebra_postTriple_apply,
    fourDimAdjointAction_theta_apply]

/-- Non-trivial `PreLieYamagutiAlgebra R (FourDimNonLie R)` induced by viewing `fourDimProj R` as a
weight-`0` relative Rota–Baxter operator. -/
def fourDimPreLieYamagutiAlgebra (R : Type u) [CommRing R] :
    PreLieYamagutiAlgebra R (FourDimNonLie R) :=
  actionRBOZeroPreLieYamaguti (fourDimAdjointAction R) (fourDimProj R)
    (fourDimProj_isRelativeRotaBaxterOp R 0)

/-- Definitional characterization of `fourDimPreLieYamagutiAlgebra`. -/
theorem fourDimPreLieYamagutiAlgebra_def (R : Type u) [CommRing R] :
    fourDimPreLieYamagutiAlgebra R =
      actionRBOZeroPreLieYamaguti (fourDimAdjointAction R) (fourDimProj R)
        (fourDimProj_isRelativeRotaBaxterOp R 0) := by
  rfl

@[simp] theorem fourDimPreLieYamagutiAlgebra_preMul_apply {R : Type u} [CommRing R]
    (x y : FourDimNonLie R) :
    (fourDimPreLieYamagutiAlgebra R).preMul x y =
      (FourDimNonLie.algebra R).bracket (fourDimProj R x) y := by
  rw [fourDimPreLieYamagutiAlgebra_def, actionRBOZeroPreLieYamaguti_preMul_apply,
    fourDimAdjointAction_rho_apply]

@[simp] theorem fourDimPreLieYamagutiAlgebra_preTriple_apply {R : Type u} [CommRing R]
    (x y z : FourDimNonLie R) :
    (fourDimPreLieYamagutiAlgebra R).preTriple x y z =
      (FourDimNonLie.algebra R).triple x (fourDimProj R y) (fourDimProj R z) := by
  rw [fourDimPreLieYamagutiAlgebra_def, actionRBOZeroPreLieYamaguti_preTriple_apply,
    fourDimAdjointAction_theta_apply]

/-- Unconditional non-vacuity theorem on `LieYamaguti.FourDimNonLie ℤ`:
- `fourDimPostAlgebra ℤ` is a non-abelian `LieYamaguti.PostAlgebra` on a `Nontrivial` carrier
  whose underlying `bracket`, `triple`, `postMul`, `postTriple`, `subBracket`, and `subTriple` are
  simultaneously nonzero, and whose sub-adjacent Lie–Yamaguti algebra is non-abelian;
- `fourDimPreLieYamagutiAlgebra ℤ` is a nontrivial `PreLieYamagutiAlgebra` with simultaneously
  nonzero `preMul`, `preTriple`, `preSubBracket`, and `preSubTriple`. -/
theorem fourDimPostAlgebra_nondegenerate :
    let P := fourDimPostAlgebra ℤ
    let Pre := fourDimPreLieYamagutiAlgebra ℤ
    let x₁ : FourDimNonLie ℤ := e₁
    let x₂ : FourDimNonLie ℤ := e₂
    Nontrivial (FourDimNonLie ℤ) ∧
      ¬ P.toAlgebra.IsAbelian ∧ ¬ P.subAdjacent.IsAbelian ∧
      P.bracket x₁ x₂ ≠ 0 ∧ P.triple x₁ x₂ x₁ ≠ 0 ∧
      P.postMul x₁ x₂ ≠ 0 ∧ P.postTriple x₂ x₁ x₁ ≠ 0 ∧
      P.subBracket x₁ x₂ ≠ 0 ∧ P.subTriple x₁ x₂ x₁ ≠ 0 ∧
      Pre.preMul x₁ x₂ ≠ 0 ∧ Pre.preTriple x₂ x₁ x₁ ≠ 0 ∧
      Pre.preSubBracket x₁ x₂ ≠ 0 ∧ Pre.preSubTriple x₁ x₂ x₁ ≠ 0 := by
  intro P Pre x₁ x₂
  have hx12 : x₁ ≠ x₂ := fun h ↦ by simpa [x₁, x₂] using congrArg FourDimNonLie.c₁ h
  have hbr : P.bracket x₁ x₂ ≠ 0 := fun h ↦ by
    simpa [P, x₁, x₂, FourDimNonLie.algebra_bracket_apply] using congrArg FourDimNonLie.c₄ h
  have htr : P.triple x₁ x₂ x₁ ≠ 0 := fun h ↦ by
    simpa [P, x₁, x₂, FourDimNonLie.algebra_triple_apply] using congrArg FourDimNonLie.c₄ h
  have hpm : P.postMul x₁ x₂ ≠ 0 := fun h ↦ by
    simpa [P, x₁, x₂, FourDimNonLie.algebra_bracket_apply] using congrArg FourDimNonLie.c₄ h
  have hpt : P.postTriple x₂ x₁ x₁ ≠ 0 := fun h ↦ by
    simpa [P, x₁, x₂, FourDimNonLie.algebra_triple_apply] using congrArg FourDimNonLie.c₄ h
  have hsb : P.subBracket x₁ x₂ ≠ 0 := fun h ↦ by
    simpa [P, x₁, x₂, LieYamaguti.PostAlgebra.subBracket_apply,
      FourDimNonLie.algebra_bracket_apply] using congrArg FourDimNonLie.c₄ h
  have hst : P.subTriple x₁ x₂ x₁ ≠ 0 := fun h ↦ by
    simpa [P, x₁, x₂, LieYamaguti.PostAlgebra.subTriple_apply,
      LieYamaguti.PostAlgebra.postD_apply, LieYamaguti.PostAlgebra.starAssoc_apply,
      FourDimNonLie.algebra_bracket_apply, FourDimNonLie.algebra_triple_apply] using
      congrArg FourDimNonLie.c₄ h
  have hnotAbP : ¬ P.toAlgebra.IsAbelian := fun hAb ↦ hbr (hAb.bracket_eq_zero x₁ x₂)
  have hnotAbSub : ¬ P.subAdjacent.IsAbelian := fun hAb ↦
    hsb (by simpa [LieYamaguti.PostAlgebra.subAdjacent_bracket_apply] using
      hAb.bracket_eq_zero x₁ x₂)
  have hpreMul : Pre.preMul x₁ x₂ ≠ 0 := fun h ↦ by
    simpa [Pre, x₁, x₂, FourDimNonLie.algebra_bracket_apply] using congrArg FourDimNonLie.c₄ h
  have hpreTriple : Pre.preTriple x₂ x₁ x₁ ≠ 0 := fun h ↦ by
    simpa [Pre, x₁, x₂, FourDimNonLie.algebra_triple_apply] using congrArg FourDimNonLie.c₄ h
  have hpreSB : Pre.preSubBracket x₁ x₂ ≠ 0 := fun h ↦ by
    simpa [Pre, x₁, x₂, FourDimNonLie.algebra_bracket_apply] using congrArg FourDimNonLie.c₄ h
  have hpreST : Pre.preSubTriple x₁ x₂ x₁ ≠ 0 := fun h ↦ by
    simpa [Pre, x₁, x₂, FourDimNonLie.algebra_bracket_apply,
      FourDimNonLie.algebra_triple_apply] using congrArg FourDimNonLie.c₄ h
  exact ⟨⟨⟨x₁, x₂, hx12⟩⟩, hnotAbP, hnotAbSub, hbr, htr, hpm, hpt, hsb, hst,
    hpreMul, hpreTriple, hpreSB, hpreST⟩

end NonVacuityWitness

end Papers.arxiv_2304_06324
