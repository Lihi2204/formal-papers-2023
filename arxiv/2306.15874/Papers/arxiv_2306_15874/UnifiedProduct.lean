module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-song Peng, Yi Zhang, "Extending
   structures of Rota-Baxter Lie algebras", arXiv:2306.15874, https://arxiv.org/abs/2306.15874.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.RotaBaxter

/-!
# Unified Products for Rota–Baxter Lie Algebras

This module formalizes the first part of Section 2 of Xiao-song Peng and Yi Zhang,
*"Extending structures of Rota-Baxter Lie algebras"* (`arXiv:2306.15874v1`), introducing extending
data of weighted Rota–Baxter Lie algebras, characterizing when the unified product
$\mathfrak{g} \natural V$ is a weighted Rota–Baxter Lie algebra, and constructing the bundled
unified product together with its canonical inclusion and complement projection.

## Main declarations

* `Papers.arxiv_2306_15874.ExtendingMaps`, `Papers.arxiv_2306_15874.UnifiedProductCore`,
  `Papers.arxiv_2306_15874.unifiedCoreBracket`,
  `Papers.arxiv_2306_15874.unifiedCoreOp`: extending data of a module $V$ over a Lie algebra
  $\mathfrak{g}$, the product carrier $\mathfrak{g} \times V$ with unified bracket and operator,
  and component projection lemmas.
* `Papers.arxiv_2306_15874.IsUnifiedProduct`,
  `Papers.arxiv_2306_15874.IsLieExtendingStructure`,
  `Papers.arxiv_2306_15874.IsRotaBaxterExtendingCompatibility`,
  `Papers.arxiv_2306_15874.IsExtendingStructure`,
  `Papers.arxiv_2306_15874.isUnifiedProduct_iff_isExtendingStructure`: necessary and sufficient
  conditions for a unified product to form a weighted Rota–Baxter Lie algebra.
* `Papers.arxiv_2306_15874.isRightRotaBaxterModule_of_isExtendingStructure`: extraction of the
  right Rota–Baxter module structure on $(V, P_2)$ over $(\mathfrak{g}, P_{\mathfrak{g}})$.
* `Papers.arxiv_2306_15874.ExtendingStructure`, `Papers.arxiv_2306_15874.UnifiedProduct`,
  `Papers.arxiv_2306_15874.unifiedOp`,
  `Papers.arxiv_2306_15874.isRotaBaxterLieOperator_unifiedOp`,
  `Papers.arxiv_2306_15874.inlRotaBaxterHom`,
  `Papers.arxiv_2306_15874.inlRotaBaxterHom_injective`,
  `Papers.arxiv_2306_15874.sndLinearMap`: bundled unified product Rota–Baxter Lie algebra,
  canonical inclusion, and complement projection.
* `Papers.arxiv_2306_15874.swapDiagExtendingMaps`,
  `Papers.arxiv_2306_15874.swapDiagExtendingMaps_printed_lhs_holds_not_extending`: genuine-carrier
  counterexample on `TauCeti.LieAlgebra.AffineLine ℚ` showing that replacing `[P(g), P(h)]` by
  `P[g, h]` on the left-hand side of the Rota–Baxter Lie identity breaks the characterization of
  unified products.

## Source correspondence

* `main.tex` (Section 2):
  * Definition 2.8 (Equations (3)–(4)): `ExtendingMaps`,
    `UnifiedProductCore`, `unifiedCoreBracket`, `unifiedCoreOp`, `IsUnifiedProduct`,
    `ExtendingStructure`, `UnifiedProduct`, `unifiedOp`, `inlRotaBaxterHom`, `sndLinearMap`.
  * Theorem 2.9: `IsLieExtendingStructure`,
    `IsRotaBaxterExtendingCompatibility`, `IsExtendingStructure`,
    `isUnifiedProduct_iff_isExtendingStructure`.
  * Remark 2.10 (after Theorem 2.9): `isRightRotaBaxterModule_of_isExtendingStructure`.
-/

@[expose] public section

namespace Papers.arxiv_2306_15874

/-! ### 1. Extending Data and Unified Product Carrier -/

section ExtendingDatum

/-- An extending datum of a $k$-module $\mathfrak{g}$ through a $k$-module $V$, consisting of
four $k$-bilinear maps $\triangleleft : V \to_k \mathfrak{g} \to_k V$,
$\triangleright : V \to_k \mathfrak{g} \to_k \mathfrak{g}$,
$f : V \to_k V \to_k \mathfrak{g}$, and $\{-,-\} : V \to_k V \to_k V$, together with two
$k$-linear maps $P_1 : V \to_k \mathfrak{g}$ and $P_2 : V \to_k V$. -/
@[ext]
structure ExtendingMaps (k : Type*) [CommRing k] (g V : Type*)
    [AddCommGroup g] [Module k g] [AddCommGroup V] [Module k V] where
  /-- Right action $\triangleleft : V \times \mathfrak{g} \to V$. -/
  tril : V →ₗ[k] g →ₗ[k] V
  /-- Left-like action $\triangleright : V \times \mathfrak{g} \to \mathfrak{g}$. -/
  trir : V →ₗ[k] g →ₗ[k] g
  /-- Cocycle-type bilinear map $f : V \times V \to \mathfrak{g}$. -/
  f : V →ₗ[k] V →ₗ[k] g
  /-- Skew-symmetric bilinear map $\{-,-\} : V \times V \to V$. -/
  bracketV : V →ₗ[k] V →ₗ[k] V
  /-- Crossed operator component $P_1 : V \to \mathfrak{g}$. -/
  P1 : V →ₗ[k] g
  /-- Complement operator component $P_2 : V \to V$. -/
  P2 : V →ₗ[k] V

/-- Underlying product carrier $\mathfrak{g} \times V$ of an extending datum `Ω`. -/
abbrev UnifiedProductCore {k : Type*} [CommRing k] {g V : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup V] [Module k V]
    (_Ω : ExtendingMaps k g V) : Type _ :=
  g × V

/-- Unified product bracket $[(a, x), (b, y)]$ on $\mathfrak{g} \times V$ induced by `Ω`. -/
def unifiedCoreBracket {k : Type*} [CommRing k] {g V : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup V] [Module k V] [Bracket g g]
    (Ω : ExtendingMaps k g V) (u v : g × V) : g × V :=
  (⁅u.1, v.1⁆ + Ω.trir u.2 v.1 - Ω.trir v.2 u.1 + Ω.f u.2 v.2,
    Ω.bracketV u.2 v.2 + Ω.tril u.2 v.1 - Ω.tril v.2 u.1)

/-- Definitional unfolding of `unifiedCoreBracket`. -/
theorem unifiedCoreBracket_def {k : Type*} [CommRing k] {g V : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup V] [Module k V] [Bracket g g]
    (Ω : ExtendingMaps k g V) (u v : g × V) :
    unifiedCoreBracket Ω u v =
      (⁅u.1, v.1⁆ + Ω.trir u.2 v.1 - Ω.trir v.2 u.1 + Ω.f u.2 v.2,
        Ω.bracketV u.2 v.2 + Ω.tril u.2 v.1 - Ω.tril v.2 u.1) :=
  rfl

/-- First component of `unifiedCoreBracket Ω u v`. -/
@[simp, grind =]
theorem unifiedCoreBracket_fst {k : Type*} [CommRing k] {g V : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup V] [Module k V] [Bracket g g]
    (Ω : ExtendingMaps k g V) (u v : g × V) :
    (unifiedCoreBracket Ω u v).1 =
      ⁅u.1, v.1⁆ + Ω.trir u.2 v.1 - Ω.trir v.2 u.1 + Ω.f u.2 v.2 := rfl

/-- Second component of `unifiedCoreBracket Ω u v`. -/
@[simp, grind =]
theorem unifiedCoreBracket_snd {k : Type*} [CommRing k] {g V : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup V] [Module k V] [Bracket g g]
    (Ω : ExtendingMaps k g V) (u v : g × V) :
    (unifiedCoreBracket Ω u v).2 =
      Ω.bracketV u.2 v.2 + Ω.tril u.2 v.1 - Ω.tril v.2 u.1 := rfl

/-- Linear operator $\mathcal{P}(a, x) = (P_{\mathfrak{g}}(a) + P_1(x), P_2(x))$ on
$\mathfrak{g} \times V$. -/
def unifiedCoreOp {k : Type*} [CommRing k] {g V : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup V] [Module k V]
    (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V) : (g × V) →ₗ[k] (g × V) where
  toFun u := (P_g u.1 + Ω.P1 u.2, Ω.P2 u.2)
  map_add' u v := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
    · simp only [Prod.snd_add, map_add]
  map_smul' c u := by ext <;> simp [smul_add]

/-- Definitional unfolding of `unifiedCoreOp`. -/
theorem unifiedCoreOp_def {k : Type*} [CommRing k] {g V : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup V] [Module k V]
    (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V) :
    unifiedCoreOp P_g Ω =
      { toFun := fun u ↦ (P_g u.1 + Ω.P1 u.2, Ω.P2 u.2)
        map_add' := fun u v ↦ by
          ext
          · simp only [Prod.fst_add, Prod.snd_add, map_add]
            abel
          · simp only [Prod.snd_add, map_add]
        map_smul' := fun c u ↦ by ext <;> simp [smul_add] } :=
  rfl

/-- First component of `unifiedCoreOp P_g Ω u`. -/
@[simp, grind =]
theorem unifiedCoreOp_fst {k : Type*} [CommRing k] {g V : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup V] [Module k V]
    (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V) (u : g × V) :
    (unifiedCoreOp P_g Ω u).1 = P_g u.1 + Ω.P1 u.2 := rfl

/-- Second component of `unifiedCoreOp P_g Ω u`. -/
@[simp, grind =]
theorem unifiedCoreOp_snd {k : Type*} [CommRing k] {g V : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup V] [Module k V]
    (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V) (u : g × V) :
    (unifiedCoreOp P_g Ω u).2 = Ω.P2 u.2 := rfl

end ExtendingDatum

/-! ### 2. Characterization of Unified Products and Bundled Unified Product -/

section Characterization

variable {k : Type*} [CommRing k] {g V : Type*}
  [LieRing g] [LieAlgebra k g] [AddCommGroup V] [Module k V]

private lemma unifiedCoreBracket_add_left (Ω : ExtendingMaps k g V) (u v w : g × V) :
    unifiedCoreBracket Ω (u + v) w = unifiedCoreBracket Ω u w + unifiedCoreBracket Ω v w := by
  ext <;> simp [add_lie] <;> abel

private lemma unifiedCoreBracket_add_right (Ω : ExtendingMaps k g V) (u v w : g × V) :
    unifiedCoreBracket Ω u (v + w) = unifiedCoreBracket Ω u v + unifiedCoreBracket Ω u w := by
  ext <;> simp [lie_add] <;> abel

private lemma unifiedCoreBracket_smul_left (Ω : ExtendingMaps k g V) (c : k) (u v : g × V) :
    unifiedCoreBracket Ω (c • u) v = c • unifiedCoreBracket Ω u v := by
  ext <;> simp [smul_lie, smul_add, smul_sub]

private lemma unifiedCoreBracket_smul_right (Ω : ExtendingMaps k g V) (c : k) (u v : g × V) :
    unifiedCoreBracket Ω u (c • v) = c • unifiedCoreBracket Ω u v := by
  ext <;> simp [lie_smul, smul_add, smul_sub]

/-- Predicate stating that `UnifiedProductCore Ω` equipped with `unifiedCoreBracket Ω` and
`unifiedCoreOp P_g Ω` is a weighted Rota–Baxter Lie algebra of weight $\lambda$. -/
def IsUnifiedProduct (lam : k) (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V) : Prop :=
  (∀ u : g × V, unifiedCoreBracket Ω u u = 0) ∧
  (∀ u v w : g × V,
    unifiedCoreBracket Ω u (unifiedCoreBracket Ω v w) =
      unifiedCoreBracket Ω (unifiedCoreBracket Ω u v) w +
        unifiedCoreBracket Ω v (unifiedCoreBracket Ω u w)) ∧
  (∀ u v : g × V,
    unifiedCoreBracket Ω (unifiedCoreOp P_g Ω u) (unifiedCoreOp P_g Ω v) =
      unifiedCoreOp P_g Ω
        (unifiedCoreBracket Ω (unifiedCoreOp P_g Ω u) v +
          unifiedCoreBracket Ω u (unifiedCoreOp P_g Ω v) +
          lam • unifiedCoreBracket Ω u v))

/-- Definitional unfolding of `IsUnifiedProduct`. -/
theorem isUnifiedProduct_def (lam : k) (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V) :
    IsUnifiedProduct lam P_g Ω =
      ((∀ u : g × V, unifiedCoreBracket Ω u u = 0) ∧
      (∀ u v w : g × V,
        unifiedCoreBracket Ω u (unifiedCoreBracket Ω v w) =
          unifiedCoreBracket Ω (unifiedCoreBracket Ω u v) w +
            unifiedCoreBracket Ω v (unifiedCoreBracket Ω u w)) ∧
      (∀ u v : g × V,
        unifiedCoreBracket Ω (unifiedCoreOp P_g Ω u) (unifiedCoreOp P_g Ω v) =
          unifiedCoreOp P_g Ω
            (unifiedCoreBracket Ω (unifiedCoreOp P_g Ω u) v +
              unifiedCoreBracket Ω u (unifiedCoreOp P_g Ω v) +
              lam • unifiedCoreBracket Ω u v))) :=
  rfl

/-- Pointwise characterization of `IsUnifiedProduct`. -/
@[simp, grind =]
theorem isUnifiedProduct_iff (lam : k) (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V) :
    IsUnifiedProduct lam P_g Ω ↔
      (∀ u : g × V, unifiedCoreBracket Ω u u = 0) ∧
      (∀ u v w : g × V,
        unifiedCoreBracket Ω u (unifiedCoreBracket Ω v w) =
          unifiedCoreBracket Ω (unifiedCoreBracket Ω u v) w +
            unifiedCoreBracket Ω v (unifiedCoreBracket Ω u w)) ∧
      (∀ u v : g × V,
        unifiedCoreBracket Ω (unifiedCoreOp P_g Ω u) (unifiedCoreOp P_g Ω v) =
          unifiedCoreOp P_g Ω
            (unifiedCoreBracket Ω (unifiedCoreOp P_g Ω u) v +
              unifiedCoreBracket Ω u (unifiedCoreOp P_g Ω v) +
              lam • unifiedCoreBracket Ω u v)) :=
  Iff.rfl

/-- The seven Lie-algebra compatibility conditions on an extending datum `Ω`. -/
def IsLieExtendingStructure (Ω : ExtendingMaps k g V) : Prop :=
  ((∀ x : V, Ω.f x x = 0) ∧ (∀ x : V, Ω.bracketV x x = 0)) ∧
  LieModule.IsRightLieModule Ω.tril ∧
  (∀ (x : V) (a b : g), Ω.trir x ⁅a, b⁆ =
    ⁅Ω.trir x a, b⁆ + ⁅a, Ω.trir x b⁆ + Ω.trir (Ω.tril x a) b - Ω.trir (Ω.tril x b) a) ∧
  (∀ (x y : V) (a : g), Ω.tril (Ω.bracketV x y) a =
    Ω.bracketV x (Ω.tril y a) + Ω.bracketV (Ω.tril x a) y +
      Ω.tril x (Ω.trir y a) - Ω.tril y (Ω.trir x a)) ∧
  (∀ (x y : V) (a : g), Ω.trir (Ω.bracketV x y) a =
    Ω.trir x (Ω.trir y a) - Ω.trir y (Ω.trir x a) + ⁅a, Ω.f x y⁆ +
      Ω.f x (Ω.tril y a) + Ω.f (Ω.tril x a) y) ∧
  (∀ x y z : V, Ω.f x (Ω.bracketV y z) + Ω.f y (Ω.bracketV z x) + Ω.f z (Ω.bracketV x y) +
    Ω.trir x (Ω.f y z) + Ω.trir y (Ω.f z x) + Ω.trir z (Ω.f x y) = 0) ∧
  (∀ x y z : V, Ω.bracketV x (Ω.bracketV y z) + Ω.bracketV y (Ω.bracketV z x) +
    Ω.bracketV z (Ω.bracketV x y) + Ω.tril x (Ω.f y z) + Ω.tril y (Ω.f z x) +
    Ω.tril z (Ω.f x y) = 0)

/-- Definitional unfolding of `IsLieExtendingStructure`. -/
theorem isLieExtendingStructure_def (Ω : ExtendingMaps k g V) :
    IsLieExtendingStructure Ω =
      (((∀ x : V, Ω.f x x = 0) ∧ (∀ x : V, Ω.bracketV x x = 0)) ∧
      LieModule.IsRightLieModule Ω.tril ∧
      (∀ (x : V) (a b : g), Ω.trir x ⁅a, b⁆ =
        ⁅Ω.trir x a, b⁆ + ⁅a, Ω.trir x b⁆ + Ω.trir (Ω.tril x a) b - Ω.trir (Ω.tril x b) a) ∧
      (∀ (x y : V) (a : g), Ω.tril (Ω.bracketV x y) a =
        Ω.bracketV x (Ω.tril y a) + Ω.bracketV (Ω.tril x a) y +
          Ω.tril x (Ω.trir y a) - Ω.tril y (Ω.trir x a)) ∧
      (∀ (x y : V) (a : g), Ω.trir (Ω.bracketV x y) a =
        Ω.trir x (Ω.trir y a) - Ω.trir y (Ω.trir x a) + ⁅a, Ω.f x y⁆ +
          Ω.f x (Ω.tril y a) + Ω.f (Ω.tril x a) y) ∧
      (∀ x y z : V, Ω.f x (Ω.bracketV y z) + Ω.f y (Ω.bracketV z x) + Ω.f z (Ω.bracketV x y) +
        Ω.trir x (Ω.f y z) + Ω.trir y (Ω.f z x) + Ω.trir z (Ω.f x y) = 0) ∧
      (∀ x y z : V, Ω.bracketV x (Ω.bracketV y z) + Ω.bracketV y (Ω.bracketV z x) +
        Ω.bracketV z (Ω.bracketV x y) + Ω.tril x (Ω.f y z) + Ω.tril y (Ω.f z x) +
        Ω.tril z (Ω.f x y) = 0)) :=
  rfl

/-- Componentwise characterization of `IsLieExtendingStructure`. -/
@[simp, grind =]
theorem isLieExtendingStructure_iff (Ω : ExtendingMaps k g V) :
    IsLieExtendingStructure Ω ↔
      ((∀ x : V, Ω.f x x = 0) ∧ (∀ x : V, Ω.bracketV x x = 0)) ∧
      LieModule.IsRightLieModule Ω.tril ∧
      (∀ (x : V) (a b : g), Ω.trir x ⁅a, b⁆ =
        ⁅Ω.trir x a, b⁆ + ⁅a, Ω.trir x b⁆ + Ω.trir (Ω.tril x a) b - Ω.trir (Ω.tril x b) a) ∧
      (∀ (x y : V) (a : g), Ω.tril (Ω.bracketV x y) a =
        Ω.bracketV x (Ω.tril y a) + Ω.bracketV (Ω.tril x a) y +
          Ω.tril x (Ω.trir y a) - Ω.tril y (Ω.trir x a)) ∧
      (∀ (x y : V) (a : g), Ω.trir (Ω.bracketV x y) a =
        Ω.trir x (Ω.trir y a) - Ω.trir y (Ω.trir x a) + ⁅a, Ω.f x y⁆ +
          Ω.f x (Ω.tril y a) + Ω.f (Ω.tril x a) y) ∧
      (∀ x y z : V, Ω.f x (Ω.bracketV y z) + Ω.f y (Ω.bracketV z x) + Ω.f z (Ω.bracketV x y) +
        Ω.trir x (Ω.f y z) + Ω.trir y (Ω.f z x) + Ω.trir z (Ω.f x y) = 0) ∧
      (∀ x y z : V, Ω.bracketV x (Ω.bracketV y z) + Ω.bracketV y (Ω.bracketV z x) +
        Ω.bracketV z (Ω.bracketV x y) + Ω.tril x (Ω.f y z) + Ω.tril y (Ω.f z x) +
        Ω.tril z (Ω.f x y) = 0) :=
  Iff.rfl

/-- The four Rota–Baxter compatibility conditions of weight $\lambda$ on an extending datum `Ω`
relative to `P_g`. -/
def IsRotaBaxterExtendingCompatibility (lam : k) (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) : Prop :=
  (∀ (a : g) (y : V),
    ⁅P_g a, Ω.P1 y⁆ - Ω.trir (Ω.P2 y) (P_g a) + P_g (Ω.trir y (P_g a)) +
      Ω.P1 (Ω.tril y (P_g a)) - P_g ⁅a, Ω.P1 y⁆ + P_g (Ω.trir (Ω.P2 y) a) +
      Ω.P1 (Ω.tril (Ω.P2 y) a) + lam • P_g (Ω.trir y a) + lam • Ω.P1 (Ω.tril y a) = 0) ∧
  (∀ (a : g) (y : V),
    Ω.tril (Ω.P2 y) (P_g a) - Ω.P2 (Ω.tril y (P_g a)) -
      Ω.P2 (Ω.tril (Ω.P2 y) a) - lam • Ω.P2 (Ω.tril y a) = 0) ∧
  (∀ x y : V,
    ⁅Ω.P1 x, Ω.P1 y⁆ + Ω.trir (Ω.P2 x) (Ω.P1 y) - Ω.trir (Ω.P2 y) (Ω.P1 x) +
      Ω.f (Ω.P2 x) (Ω.P2 y) + P_g (Ω.trir y (Ω.P1 x)) - P_g (Ω.f (Ω.P2 x) y) -
      Ω.P1 (Ω.bracketV (Ω.P2 x) y) + Ω.P1 (Ω.tril y (Ω.P1 x)) - P_g (Ω.trir x (Ω.P1 y)) -
      P_g (Ω.f x (Ω.P2 y)) - Ω.P1 (Ω.bracketV x (Ω.P2 y)) - Ω.P1 (Ω.tril x (Ω.P1 y)) -
      lam • P_g (Ω.f x y) - lam • Ω.P1 (Ω.bracketV x y) = 0) ∧
  (∀ x y : V,
    Ω.bracketV (Ω.P2 x) (Ω.P2 y) + Ω.tril (Ω.P2 x) (Ω.P1 y) -
      Ω.tril (Ω.P2 y) (Ω.P1 x) - Ω.P2 (Ω.bracketV (Ω.P2 x) y) +
      Ω.P2 (Ω.tril y (Ω.P1 x)) - Ω.P2 (Ω.bracketV x (Ω.P2 y)) -
      Ω.P2 (Ω.tril x (Ω.P1 y)) - lam • Ω.P2 (Ω.bracketV x y) = 0)

/-- Definitional unfolding of `IsRotaBaxterExtendingCompatibility`. -/
theorem isRotaBaxterExtendingCompatibility_def (lam : k) (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) :
    IsRotaBaxterExtendingCompatibility lam P_g Ω =
      ((∀ (a : g) (y : V),
        ⁅P_g a, Ω.P1 y⁆ - Ω.trir (Ω.P2 y) (P_g a) + P_g (Ω.trir y (P_g a)) +
          Ω.P1 (Ω.tril y (P_g a)) - P_g ⁅a, Ω.P1 y⁆ + P_g (Ω.trir (Ω.P2 y) a) +
          Ω.P1 (Ω.tril (Ω.P2 y) a) + lam • P_g (Ω.trir y a) + lam • Ω.P1 (Ω.tril y a) = 0) ∧
      (∀ (a : g) (y : V),
        Ω.tril (Ω.P2 y) (P_g a) - Ω.P2 (Ω.tril y (P_g a)) -
          Ω.P2 (Ω.tril (Ω.P2 y) a) - lam • Ω.P2 (Ω.tril y a) = 0) ∧
      (∀ x y : V,
        ⁅Ω.P1 x, Ω.P1 y⁆ + Ω.trir (Ω.P2 x) (Ω.P1 y) - Ω.trir (Ω.P2 y) (Ω.P1 x) +
          Ω.f (Ω.P2 x) (Ω.P2 y) + P_g (Ω.trir y (Ω.P1 x)) - P_g (Ω.f (Ω.P2 x) y) -
          Ω.P1 (Ω.bracketV (Ω.P2 x) y) + Ω.P1 (Ω.tril y (Ω.P1 x)) - P_g (Ω.trir x (Ω.P1 y)) -
          P_g (Ω.f x (Ω.P2 y)) - Ω.P1 (Ω.bracketV x (Ω.P2 y)) - Ω.P1 (Ω.tril x (Ω.P1 y)) -
          lam • P_g (Ω.f x y) - lam • Ω.P1 (Ω.bracketV x y) = 0) ∧
      (∀ x y : V,
        Ω.bracketV (Ω.P2 x) (Ω.P2 y) + Ω.tril (Ω.P2 x) (Ω.P1 y) -
          Ω.tril (Ω.P2 y) (Ω.P1 x) - Ω.P2 (Ω.bracketV (Ω.P2 x) y) +
          Ω.P2 (Ω.tril y (Ω.P1 x)) - Ω.P2 (Ω.bracketV x (Ω.P2 y)) -
          Ω.P2 (Ω.tril x (Ω.P1 y)) - lam • Ω.P2 (Ω.bracketV x y) = 0)) :=
  rfl

/-- Componentwise characterization of `IsRotaBaxterExtendingCompatibility`. -/
@[simp, grind =]
theorem isRotaBaxterExtendingCompatibility_iff (lam : k) (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) :
    IsRotaBaxterExtendingCompatibility lam P_g Ω ↔
      (∀ (a : g) (y : V),
        ⁅P_g a, Ω.P1 y⁆ - Ω.trir (Ω.P2 y) (P_g a) + P_g (Ω.trir y (P_g a)) +
          Ω.P1 (Ω.tril y (P_g a)) - P_g ⁅a, Ω.P1 y⁆ + P_g (Ω.trir (Ω.P2 y) a) +
          Ω.P1 (Ω.tril (Ω.P2 y) a) + lam • P_g (Ω.trir y a) + lam • Ω.P1 (Ω.tril y a) = 0) ∧
      (∀ (a : g) (y : V),
        Ω.tril (Ω.P2 y) (P_g a) - Ω.P2 (Ω.tril y (P_g a)) -
          Ω.P2 (Ω.tril (Ω.P2 y) a) - lam • Ω.P2 (Ω.tril y a) = 0) ∧
      (∀ x y : V,
        ⁅Ω.P1 x, Ω.P1 y⁆ + Ω.trir (Ω.P2 x) (Ω.P1 y) - Ω.trir (Ω.P2 y) (Ω.P1 x) +
          Ω.f (Ω.P2 x) (Ω.P2 y) + P_g (Ω.trir y (Ω.P1 x)) - P_g (Ω.f (Ω.P2 x) y) -
          Ω.P1 (Ω.bracketV (Ω.P2 x) y) + Ω.P1 (Ω.tril y (Ω.P1 x)) - P_g (Ω.trir x (Ω.P1 y)) -
          P_g (Ω.f x (Ω.P2 y)) - Ω.P1 (Ω.bracketV x (Ω.P2 y)) - Ω.P1 (Ω.tril x (Ω.P1 y)) -
          lam • P_g (Ω.f x y) - lam • Ω.P1 (Ω.bracketV x y) = 0) ∧
      (∀ x y : V,
        Ω.bracketV (Ω.P2 x) (Ω.P2 y) + Ω.tril (Ω.P2 x) (Ω.P1 y) -
          Ω.tril (Ω.P2 y) (Ω.P1 x) - Ω.P2 (Ω.bracketV (Ω.P2 x) y) +
          Ω.P2 (Ω.tril y (Ω.P1 x)) - Ω.P2 (Ω.bracketV x (Ω.P2 y)) -
          Ω.P2 (Ω.tril x (Ω.P1 y)) - lam • Ω.P2 (Ω.bracketV x y) = 0) :=
  Iff.rfl

/-- An extending datum `Ω` is a *Rota–Baxter Lie extending structure* of weight $\lambda$ relative
to $P_{\mathfrak{g}}$ if it satisfies both the Lie extending identities and the Rota–Baxter
compatibility equations. -/
def IsExtendingStructure (lam : k) (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V) : Prop :=
  IsLieExtendingStructure Ω ∧ IsRotaBaxterExtendingCompatibility lam P_g Ω

/-- Definitional unfolding of `IsExtendingStructure`. -/
theorem isExtendingStructure_def (lam : k) (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V) :
    IsExtendingStructure lam P_g Ω =
      (IsLieExtendingStructure Ω ∧ IsRotaBaxterExtendingCompatibility lam P_g Ω) :=
  rfl

/-- Characterization of `IsExtendingStructure`. -/
@[simp, grind =]
theorem isExtendingStructure_iff (lam : k) (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V) :
    IsExtendingStructure lam P_g Ω ↔
      IsLieExtendingStructure Ω ∧ IsRotaBaxterExtendingCompatibility lam P_g Ω :=
  Iff.rfl

namespace IsExtendingStructure

variable {lam : k} {P_g : g →ₗ[k] g} {Ω : ExtendingMaps k g V}

/-- First condition of an extending structure: $f(x, x) = 0$ and $\{x, x\} = 0$. -/
theorem cond1 (h : IsExtendingStructure lam P_g Ω) :
    (∀ x : V, Ω.f x x = 0) ∧ (∀ x : V, Ω.bracketV x x = 0) := h.1.1

/-- Second condition of an extending structure: $(V, \triangleleft)$ is a right
$\mathfrak{g}$-module. -/
theorem cond2 (h : IsExtendingStructure lam P_g Ω) :
    LieModule.IsRightLieModule Ω.tril := h.1.2.1

/-- Third condition of an extending structure. -/
theorem cond3 (h : IsExtendingStructure lam P_g Ω) (x : V) (a b : g) :
    Ω.trir x ⁅a, b⁆ =
      ⁅Ω.trir x a, b⁆ + ⁅a, Ω.trir x b⁆ + Ω.trir (Ω.tril x a) b - Ω.trir (Ω.tril x b) a :=
  h.1.2.2.1 x a b

/-- Fourth condition of an extending structure. -/
theorem cond4 (h : IsExtendingStructure lam P_g Ω) (x y : V) (a : g) :
    Ω.tril (Ω.bracketV x y) a =
      Ω.bracketV x (Ω.tril y a) + Ω.bracketV (Ω.tril x a) y +
        Ω.tril x (Ω.trir y a) - Ω.tril y (Ω.trir x a) :=
  h.1.2.2.2.1 x y a

/-- Fifth condition of an extending structure. -/
theorem cond5 (h : IsExtendingStructure lam P_g Ω) (x y : V) (a : g) :
    Ω.trir (Ω.bracketV x y) a =
      Ω.trir x (Ω.trir y a) - Ω.trir y (Ω.trir x a) + ⁅a, Ω.f x y⁆ +
        Ω.f x (Ω.tril y a) + Ω.f (Ω.tril x a) y :=
  h.1.2.2.2.2.1 x y a

/-- Sixth condition of an extending structure. -/
theorem cond6 (h : IsExtendingStructure lam P_g Ω) (x y z : V) :
    Ω.f x (Ω.bracketV y z) + Ω.f y (Ω.bracketV z x) + Ω.f z (Ω.bracketV x y) +
      Ω.trir x (Ω.f y z) + Ω.trir y (Ω.f z x) + Ω.trir z (Ω.f x y) = 0 :=
  h.1.2.2.2.2.2.1 x y z

/-- Seventh condition of an extending structure. -/
theorem cond7 (h : IsExtendingStructure lam P_g Ω) (x y z : V) :
    Ω.bracketV x (Ω.bracketV y z) + Ω.bracketV y (Ω.bracketV z x) +
      Ω.bracketV z (Ω.bracketV x y) + Ω.tril x (Ω.f y z) + Ω.tril y (Ω.f z x) +
      Ω.tril z (Ω.f x y) = 0 :=
  h.1.2.2.2.2.2.2 x y z

/-- Eighth condition of an extending structure. -/
theorem cond8 (h : IsExtendingStructure lam P_g Ω) (a : g) (y : V) :
    ⁅P_g a, Ω.P1 y⁆ - Ω.trir (Ω.P2 y) (P_g a) + P_g (Ω.trir y (P_g a)) +
      Ω.P1 (Ω.tril y (P_g a)) - P_g ⁅a, Ω.P1 y⁆ + P_g (Ω.trir (Ω.P2 y) a) +
      Ω.P1 (Ω.tril (Ω.P2 y) a) + lam • P_g (Ω.trir y a) + lam • Ω.P1 (Ω.tril y a) = 0 :=
  h.2.1 a y

/-- Ninth condition of an extending structure. -/
theorem cond9 (h : IsExtendingStructure lam P_g Ω) (a : g) (y : V) :
    Ω.tril (Ω.P2 y) (P_g a) - Ω.P2 (Ω.tril y (P_g a)) -
      Ω.P2 (Ω.tril (Ω.P2 y) a) - lam • Ω.P2 (Ω.tril y a) = 0 :=
  h.2.2.1 a y

/-- Tenth condition of an extending structure. -/
theorem cond10 (h : IsExtendingStructure lam P_g Ω) (x y : V) :
    ⁅Ω.P1 x, Ω.P1 y⁆ + Ω.trir (Ω.P2 x) (Ω.P1 y) - Ω.trir (Ω.P2 y) (Ω.P1 x) +
      Ω.f (Ω.P2 x) (Ω.P2 y) + P_g (Ω.trir y (Ω.P1 x)) - P_g (Ω.f (Ω.P2 x) y) -
      Ω.P1 (Ω.bracketV (Ω.P2 x) y) + Ω.P1 (Ω.tril y (Ω.P1 x)) - P_g (Ω.trir x (Ω.P1 y)) -
      P_g (Ω.f x (Ω.P2 y)) - Ω.P1 (Ω.bracketV x (Ω.P2 y)) - Ω.P1 (Ω.tril x (Ω.P1 y)) -
      lam • P_g (Ω.f x y) - lam • Ω.P1 (Ω.bracketV x y) = 0 :=
  h.2.2.2.1 x y

/-- Eleventh condition of an extending structure. -/
theorem cond11 (h : IsExtendingStructure lam P_g Ω) (x y : V) :
    Ω.bracketV (Ω.P2 x) (Ω.P2 y) + Ω.tril (Ω.P2 x) (Ω.P1 y) -
      Ω.tril (Ω.P2 y) (Ω.P1 x) - Ω.P2 (Ω.bracketV (Ω.P2 x) y) +
      Ω.P2 (Ω.tril y (Ω.P1 x)) - Ω.P2 (Ω.bracketV x (Ω.P2 y)) -
      Ω.P2 (Ω.tril x (Ω.P1 y)) - lam • Ω.P2 (Ω.bracketV x y) = 0 :=
  h.2.2.2.2 x y

end IsExtendingStructure

private lemma unifiedCoreBracket_skew {Ω : ExtendingMaps k g V}
    (h_self : ∀ u : g × V, unifiedCoreBracket Ω u u = 0) (u v : g × V) :
    unifiedCoreBracket Ω u v = -unifiedCoreBracket Ω v u := by
  have h := h_self (u + v)
  rw [unifiedCoreBracket_add_left, unifiedCoreBracket_add_right, unifiedCoreBracket_add_right,
    h_self u, h_self v, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma bilinear_skew_of_diag_zero {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (B : M → M → N) (h_add_l : ∀ x y z, B (x + y) z = B x z + B y z)
    (h_add_r : ∀ x y z, B x (y + z) = B x y + B x z)
    (hdiag : ∀ x : M, B x x = 0) (x y : M) : B x y = -B y x := by
  have h := hdiag (x + y)
  rw [h_add_l, h_add_r, h_add_r, hdiag, hdiag, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private def unifiedCoreJacobi (Ω : ExtendingMaps k g V) (u v w : g × V) : g × V :=
  unifiedCoreBracket Ω u (unifiedCoreBracket Ω v w) -
    unifiedCoreBracket Ω (unifiedCoreBracket Ω u v) w -
    unifiedCoreBracket Ω v (unifiedCoreBracket Ω u w)

private lemma unifiedCoreJacobi_add_left (Ω : ExtendingMaps k g V) (u₁ u₂ v w : g × V) :
    unifiedCoreJacobi Ω (u₁ + u₂) v w =
      unifiedCoreJacobi Ω u₁ v w + unifiedCoreJacobi Ω u₂ v w := by
  simp only [unifiedCoreJacobi, unifiedCoreBracket_add_left, unifiedCoreBracket_add_right]
  abel

private lemma unifiedCoreJacobi_add_mid (Ω : ExtendingMaps k g V) (u v₁ v₂ w : g × V) :
    unifiedCoreJacobi Ω u (v₁ + v₂) w =
      unifiedCoreJacobi Ω u v₁ w + unifiedCoreJacobi Ω u v₂ w := by
  simp only [unifiedCoreJacobi, unifiedCoreBracket_add_left, unifiedCoreBracket_add_right]
  abel

private lemma unifiedCoreJacobi_add_right (Ω : ExtendingMaps k g V) (u v w₁ w₂ : g × V) :
    unifiedCoreJacobi Ω u v (w₁ + w₂) =
      unifiedCoreJacobi Ω u v w₁ + unifiedCoreJacobi Ω u v w₂ := by
  simp only [unifiedCoreJacobi, unifiedCoreBracket_add_right]
  abel

private lemma unifiedCoreJacobi_swap_left {Ω : ExtendingMaps k g V}
    (h_skew : ∀ x y : g × V, unifiedCoreBracket Ω x y = -unifiedCoreBracket Ω y x)
    (u v w : g × V) : unifiedCoreJacobi Ω u v w = -unifiedCoreJacobi Ω v u w := by
  have huv :
      unifiedCoreBracket Ω (unifiedCoreBracket Ω u v) w =
        -unifiedCoreBracket Ω (unifiedCoreBracket Ω v u) w := by
    rw [h_skew u v, ← neg_one_smul k (unifiedCoreBracket Ω v u),
      unifiedCoreBracket_smul_left, neg_one_smul]
  simp only [unifiedCoreJacobi, huv]
  abel

private lemma unifiedCoreJacobi_cycle {Ω : ExtendingMaps k g V}
    (h_skew : ∀ x y : g × V, unifiedCoreBracket Ω x y = -unifiedCoreBracket Ω y x)
    (u v w : g × V) : unifiedCoreJacobi Ω w u v = unifiedCoreJacobi Ω u v w := by
  have h1 :
      unifiedCoreBracket Ω w (unifiedCoreBracket Ω u v) =
        -unifiedCoreBracket Ω (unifiedCoreBracket Ω u v) w :=
    h_skew w _
  have h2 :
      unifiedCoreBracket Ω (unifiedCoreBracket Ω w u) v =
        unifiedCoreBracket Ω v (unifiedCoreBracket Ω u w) := by
    rw [h_skew w u, ← neg_one_smul k (unifiedCoreBracket Ω u w),
      unifiedCoreBracket_smul_left, neg_one_smul, h_skew (unifiedCoreBracket Ω u w) v, neg_neg]
  have h3 :
      unifiedCoreBracket Ω u (unifiedCoreBracket Ω w v) =
        -unifiedCoreBracket Ω u (unifiedCoreBracket Ω v w) := by
    rw [h_skew w v, ← neg_one_smul k (unifiedCoreBracket Ω v w),
      unifiedCoreBracket_smul_right, neg_one_smul]
  simp only [unifiedCoreJacobi, h1, h2, h3]
  abel

private lemma unifiedCoreJacobi_ggV_fst (Ω : ExtendingMaps k g V) (a b : g) (x : V) :
    (unifiedCoreJacobi Ω (a, 0) (b, 0) (0, x)).1 =
      Ω.trir x ⁅a, b⁆ -
        (⁅Ω.trir x a, b⁆ + ⁅a, Ω.trir x b⁆ + Ω.trir (Ω.tril x a) b - Ω.trir (Ω.tril x b) a) := by
  simp only [unifiedCoreJacobi, Prod.fst_sub, unifiedCoreBracket_fst, unifiedCoreBracket_snd,
    lie_zero, map_zero, LinearMap.zero_apply, add_zero, sub_zero, zero_sub, map_neg,
    LinearMap.neg_apply, lie_neg]
  rw [lie_skew (Ω.trir x a) b]
  abel

private lemma unifiedCoreJacobi_ggV_snd (Ω : ExtendingMaps k g V) (a b : g) (x : V) :
    (unifiedCoreJacobi Ω (a, 0) (b, 0) (0, x)).2 =
      Ω.tril x ⁅a, b⁆ - (Ω.tril (Ω.tril x a) b - Ω.tril (Ω.tril x b) a) := by
  simp only [unifiedCoreJacobi, Prod.snd_sub, unifiedCoreBracket_fst, unifiedCoreBracket_snd,
    map_zero, LinearMap.zero_apply, add_zero, sub_zero, zero_sub, map_neg, LinearMap.neg_apply]
  abel

private lemma unifiedCoreJacobi_VVg_fst (Ω : ExtendingMaps k g V)
    (hf_skew : ∀ x y : V, Ω.f x y = -Ω.f y x) (x y : V) (a : g) :
    (unifiedCoreJacobi Ω (0, x) (0, y) (a, 0)).1 =
      -(Ω.trir (Ω.bracketV x y) a -
        (Ω.trir x (Ω.trir y a) - Ω.trir y (Ω.trir x a) + ⁅a, Ω.f x y⁆ +
          Ω.f x (Ω.tril y a) + Ω.f (Ω.tril x a) y)) := by
  simp only [unifiedCoreJacobi, Prod.fst_sub, unifiedCoreBracket_fst, unifiedCoreBracket_snd,
    lie_zero, zero_lie, map_zero, LinearMap.zero_apply, zero_add, add_zero, sub_zero]
  rw [hf_skew y (Ω.tril x a), (lie_skew a (Ω.f x y)).symm]
  abel

private lemma unifiedCoreJacobi_VVg_snd (Ω : ExtendingMaps k g V)
    (hb_skew : ∀ x y : V, Ω.bracketV x y = -Ω.bracketV y x) (x y : V) (a : g) :
    (unifiedCoreJacobi Ω (0, x) (0, y) (a, 0)).2 =
      -(Ω.tril (Ω.bracketV x y) a -
        (Ω.bracketV x (Ω.tril y a) + Ω.bracketV (Ω.tril x a) y +
          Ω.tril x (Ω.trir y a) - Ω.tril y (Ω.trir x a))) := by
  simp only [unifiedCoreJacobi, Prod.snd_sub, unifiedCoreBracket_fst, unifiedCoreBracket_snd,
    zero_lie, map_zero, LinearMap.zero_apply, zero_add, add_zero, sub_zero]
  rw [hb_skew y (Ω.tril x a)]
  abel

private lemma unifiedCoreJacobi_VVV_fst (Ω : ExtendingMaps k g V)
    (hf_skew : ∀ x y : V, Ω.f x y = -Ω.f y x)
    (hb_skew : ∀ x y : V, Ω.bracketV x y = -Ω.bracketV y x) (x y z : V) :
    (unifiedCoreJacobi Ω (0, x) (0, y) (0, z)).1 =
      Ω.f x (Ω.bracketV y z) + Ω.f y (Ω.bracketV z x) + Ω.f z (Ω.bracketV x y) +
        Ω.trir x (Ω.f y z) + Ω.trir y (Ω.f z x) + Ω.trir z (Ω.f x y) := by
  simp only [unifiedCoreJacobi, Prod.fst_sub, unifiedCoreBracket_fst, unifiedCoreBracket_snd,
    lie_zero, zero_lie, map_zero, zero_add, add_zero, sub_zero]
  rw [hf_skew (Ω.bracketV x y) z, hb_skew x z, map_neg, hf_skew x z, map_neg]
  abel

private lemma unifiedCoreJacobi_VVV_snd (Ω : ExtendingMaps k g V)
    (hf_skew : ∀ x y : V, Ω.f x y = -Ω.f y x)
    (hb_skew : ∀ x y : V, Ω.bracketV x y = -Ω.bracketV y x) (x y z : V) :
    (unifiedCoreJacobi Ω (0, x) (0, y) (0, z)).2 =
      Ω.bracketV x (Ω.bracketV y z) + Ω.bracketV y (Ω.bracketV z x) +
        Ω.bracketV z (Ω.bracketV x y) + Ω.tril x (Ω.f y z) + Ω.tril y (Ω.f z x) +
        Ω.tril z (Ω.f x y) := by
  simp only [unifiedCoreJacobi, Prod.snd_sub, unifiedCoreBracket_fst, unifiedCoreBracket_snd,
    lie_zero, map_zero, zero_add, add_zero, sub_zero]
  rw [hb_skew (Ω.bracketV x y) z, hb_skew x z, map_neg, hf_skew x z, map_neg]
  abel

/-- Equivalence between Lie ring identities on `UnifiedProductCore Ω` and
`IsLieExtendingStructure Ω`. -/
theorem isLieExtendingStructure_iff_lie_identities (Ω : ExtendingMaps k g V) :
    ((∀ u : g × V, unifiedCoreBracket Ω u u = 0) ∧
      (∀ u v w : g × V,
        unifiedCoreBracket Ω u (unifiedCoreBracket Ω v w) =
          unifiedCoreBracket Ω (unifiedCoreBracket Ω u v) w +
            unifiedCoreBracket Ω v (unifiedCoreBracket Ω u w))) ↔
      IsLieExtendingStructure Ω := by
  constructor
  · rintro ⟨h_self, h_leibniz⟩
    have hJ : ∀ u v w : g × V, unifiedCoreJacobi Ω u v w = 0 :=
      fun u v w ↦ by simp only [unifiedCoreJacobi, h_leibniz u v w, add_sub_cancel_left, sub_self]
    have hf_skew : ∀ x y : V, Ω.f x y = -Ω.f y x :=
      bilinear_skew_of_diag_zero (fun x y ↦ Ω.f x y) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun z ↦ by simpa using congrArg Prod.fst (h_self (0, z)))
    have hb_skew : ∀ x y : V, Ω.bracketV x y = -Ω.bracketV y x :=
      bilinear_skew_of_diag_zero (fun x y ↦ Ω.bracketV x y) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun z ↦ by simpa using congrArg Prod.snd (h_self (0, z)))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · simpa using congrArg Prod.fst (h_self (0, x))
      · simpa using congrArg Prod.snd (h_self (0, x))
    · intro x a b
      have h := congrArg Prod.snd (hJ (a, 0) (b, 0) (0, x))
      rwa [unifiedCoreJacobi_ggV_snd, Prod.snd_zero, sub_eq_zero] at h
    · intro x a b
      have h := congrArg Prod.fst (hJ (a, 0) (b, 0) (0, x))
      rwa [unifiedCoreJacobi_ggV_fst, Prod.fst_zero, sub_eq_zero] at h
    · intro x y a
      have h := congrArg Prod.snd (hJ (0, x) (0, y) (a, 0))
      rwa [unifiedCoreJacobi_VVg_snd Ω hb_skew, Prod.snd_zero, neg_eq_zero, sub_eq_zero] at h
    · intro x y a
      have h := congrArg Prod.fst (hJ (0, x) (0, y) (a, 0))
      rwa [unifiedCoreJacobi_VVg_fst Ω hf_skew, Prod.fst_zero, neg_eq_zero, sub_eq_zero] at h
    · intro x y z
      have h := congrArg Prod.fst (hJ (0, x) (0, y) (0, z))
      rwa [unifiedCoreJacobi_VVV_fst Ω hf_skew hb_skew, Prod.fst_zero] at h
    · intro x y z
      have h := congrArg Prod.snd (hJ (0, x) (0, y) (0, z))
      rwa [unifiedCoreJacobi_VVV_snd Ω hf_skew hb_skew, Prod.snd_zero] at h
  · rintro ⟨⟨hf_self, hb_self⟩, h_rmod, h3, h4, h5, h6, h7⟩
    have h_self : ∀ u : g × V, unifiedCoreBracket Ω u u = 0 := by
      intro u
      ext <;> simp [hf_self, hb_self]
    have h_skew := unifiedCoreBracket_skew h_self
    have hf_skew : ∀ x y : V, Ω.f x y = -Ω.f y x :=
      bilinear_skew_of_diag_zero (fun x y ↦ Ω.f x y) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) hf_self
    have hb_skew : ∀ x y : V, Ω.bracketV x y = -Ω.bracketV y x :=
      bilinear_skew_of_diag_zero (fun x y ↦ Ω.bracketV x y) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) hb_self
    have h_ggg : ∀ a b c : g, unifiedCoreJacobi Ω (a, 0) (b, 0) (c, 0) = 0 := by
      intro a b c
      ext
      · simp only [unifiedCoreJacobi, Prod.fst_sub, unifiedCoreBracket_fst,
          unifiedCoreBracket_snd, map_zero, LinearMap.zero_apply, add_zero, sub_zero, Prod.fst_zero]
        rw [leibniz_lie a b c]
        abel
      · simp [unifiedCoreJacobi]
    have h_ggV : ∀ (a b : g) (x : V), unifiedCoreJacobi Ω (a, 0) (b, 0) (0, x) = 0 := by
      intro a b x
      ext
      · rw [unifiedCoreJacobi_ggV_fst, h3 x a b, sub_self]; rfl
      · rw [unifiedCoreJacobi_ggV_snd, h_rmod x a b, sub_self]; rfl
    have h_VVg : ∀ (x y : V) (a : g), unifiedCoreJacobi Ω (0, x) (0, y) (a, 0) = 0 := by
      intro x y a
      ext
      · rw [unifiedCoreJacobi_VVg_fst Ω hf_skew, h5 x y a, sub_self, neg_zero]; rfl
      · rw [unifiedCoreJacobi_VVg_snd Ω hb_skew, h4 x y a, sub_self, neg_zero]; rfl
    have h_VVV : ∀ x y z : V, unifiedCoreJacobi Ω (0, x) (0, y) (0, z) = 0 := by
      intro x y z
      ext
      · rw [unifiedCoreJacobi_VVV_fst Ω hf_skew hb_skew, h6 x y z]; rfl
      · rw [unifiedCoreJacobi_VVV_snd Ω hf_skew hb_skew, h7 x y z]; rfl
    have h_Vgg : ∀ (x : V) (a b : g), unifiedCoreJacobi Ω (0, x) (a, 0) (b, 0) = 0 :=
      fun x a b ↦ (unifiedCoreJacobi_cycle h_skew _ _ _).trans (h_ggV a b x)
    have h_gVg : ∀ (a : g) (x : V) (b : g), unifiedCoreJacobi Ω (a, 0) (0, x) (b, 0) = 0 :=
      fun a x b ↦ by rw [unifiedCoreJacobi_swap_left h_skew, h_Vgg x a b, neg_zero]
    have h_gVV : ∀ (a : g) (x y : V), unifiedCoreJacobi Ω (a, 0) (0, x) (0, y) = 0 :=
      fun a x y ↦ (unifiedCoreJacobi_cycle h_skew _ _ _).trans (h_VVg x y a)
    have h_VgV : ∀ (x : V) (a : g) (y : V), unifiedCoreJacobi Ω (0, x) (a, 0) (0, y) = 0 :=
      fun x a y ↦ by rw [unifiedCoreJacobi_swap_left h_skew, h_gVV a x y, neg_zero]
    refine ⟨h_self, fun u v w ↦ ?_⟩
    have hu : u = (u.1, 0) + (0, u.2) := by ext <;> simp
    have hv : v = (v.1, 0) + (0, v.2) := by ext <;> simp
    have hw : w = (w.1, 0) + (0, w.2) := by ext <;> simp
    have hJ : unifiedCoreJacobi Ω u v w = 0 := by
      rw [hu, hv, hw]
      simp only [unifiedCoreJacobi_add_left, unifiedCoreJacobi_add_mid,
        unifiedCoreJacobi_add_right, h_ggg, h_ggV, h_gVg, h_gVV, h_Vgg, h_VgV, h_VVg, h_VVV,
        add_zero]
    exact eq_add_of_sub_eq' (sub_eq_zero.mp hJ)

private def unifiedCoreRB (lam : k) (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V)
    (u v : g × V) : g × V :=
  unifiedCoreBracket Ω (unifiedCoreOp P_g Ω u) (unifiedCoreOp P_g Ω v) -
    unifiedCoreOp P_g Ω
      (unifiedCoreBracket Ω (unifiedCoreOp P_g Ω u) v +
        unifiedCoreBracket Ω u (unifiedCoreOp P_g Ω v) +
        lam • unifiedCoreBracket Ω u v)

private lemma unifiedCoreRB_add_left (lam : k) (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V)
    (u₁ u₂ v : g × V) :
    unifiedCoreRB lam P_g Ω (u₁ + u₂) v =
      unifiedCoreRB lam P_g Ω u₁ v + unifiedCoreRB lam P_g Ω u₂ v := by
  simp only [unifiedCoreRB, map_add, unifiedCoreBracket_add_left, smul_add]
  abel

private lemma unifiedCoreRB_add_right (lam : k) (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V)
    (u v₁ v₂ : g × V) :
    unifiedCoreRB lam P_g Ω u (v₁ + v₂) =
      unifiedCoreRB lam P_g Ω u v₁ + unifiedCoreRB lam P_g Ω u v₂ := by
  simp only [unifiedCoreRB, map_add, unifiedCoreBracket_add_right, smul_add]
  abel

private lemma unifiedCoreRB_swap (lam : k) (P_g : g →ₗ[k] g) {Ω : ExtendingMaps k g V}
    (h_skew : ∀ x y : g × V, unifiedCoreBracket Ω x y = -unifiedCoreBracket Ω y x)
    (u v : g × V) : unifiedCoreRB lam P_g Ω u v = -unifiedCoreRB lam P_g Ω v u := by
  simp only [unifiedCoreRB]
  rw [h_skew (unifiedCoreOp P_g Ω u) (unifiedCoreOp P_g Ω v),
    h_skew (unifiedCoreOp P_g Ω u) v, h_skew u (unifiedCoreOp P_g Ω v), h_skew u v]
  simp only [smul_neg, map_neg, map_add]
  abel

private lemma unifiedCoreRB_g_g (lam : k) {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
    (Ω : ExtendingMaps k g V) (a b : g) :
    unifiedCoreRB lam P_g Ω (a, 0) (b, 0) = 0 := by
  ext <;> simp [unifiedCoreRB, hP_g.map_lie_map a b]

private lemma unifiedCoreRB_g_V_fst (lam : k) (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V)
    (a : g) (y : V) :
    (unifiedCoreRB lam P_g Ω (a, 0) (0, y)).1 =
      ⁅P_g a, Ω.P1 y⁆ - Ω.trir (Ω.P2 y) (P_g a) + P_g (Ω.trir y (P_g a)) +
        Ω.P1 (Ω.tril y (P_g a)) - P_g ⁅a, Ω.P1 y⁆ + P_g (Ω.trir (Ω.P2 y) a) +
        Ω.P1 (Ω.tril (Ω.P2 y) a) + lam • P_g (Ω.trir y a) + lam • Ω.P1 (Ω.tril y a) := by
  simp only [unifiedCoreRB, Prod.fst_sub, unifiedCoreBracket_fst, unifiedCoreOp_fst,
    unifiedCoreOp_snd, Prod.fst_add, Prod.smul_fst, unifiedCoreBracket_snd, lie_zero, map_zero,
    LinearMap.zero_apply, add_zero, zero_add, zero_sub, map_add, map_sub, map_neg, map_smul,
    smul_neg, smul_add]
  abel

private lemma unifiedCoreRB_g_V_snd (lam : k) (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V)
    (a : g) (y : V) :
    (unifiedCoreRB lam P_g Ω (a, 0) (0, y)).2 =
      -(Ω.tril (Ω.P2 y) (P_g a) - Ω.P2 (Ω.tril y (P_g a)) -
        Ω.P2 (Ω.tril (Ω.P2 y) a) - lam • Ω.P2 (Ω.tril y a)) := by
  simp only [unifiedCoreRB, Prod.snd_sub, unifiedCoreBracket_snd, unifiedCoreOp_fst,
    unifiedCoreOp_snd, Prod.snd_add, Prod.smul_snd, map_zero, LinearMap.zero_apply, add_zero,
    zero_add, zero_sub, map_add, map_neg, map_smul, smul_neg]
  abel

private lemma unifiedCoreRB_V_V_fst (lam : k) (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V)
    (x y : V) :
    (unifiedCoreRB lam P_g Ω (0, x) (0, y)).1 =
      ⁅Ω.P1 x, Ω.P1 y⁆ + Ω.trir (Ω.P2 x) (Ω.P1 y) - Ω.trir (Ω.P2 y) (Ω.P1 x) +
        Ω.f (Ω.P2 x) (Ω.P2 y) + P_g (Ω.trir y (Ω.P1 x)) - P_g (Ω.f (Ω.P2 x) y) -
        Ω.P1 (Ω.bracketV (Ω.P2 x) y) + Ω.P1 (Ω.tril y (Ω.P1 x)) - P_g (Ω.trir x (Ω.P1 y)) -
        P_g (Ω.f x (Ω.P2 y)) - Ω.P1 (Ω.bracketV x (Ω.P2 y)) - Ω.P1 (Ω.tril x (Ω.P1 y)) -
        lam • P_g (Ω.f x y) - lam • Ω.P1 (Ω.bracketV x y) := by
  simp only [unifiedCoreRB, Prod.fst_sub, unifiedCoreBracket_fst, unifiedCoreOp_fst,
    unifiedCoreOp_snd, Prod.fst_add, Prod.smul_fst, unifiedCoreBracket_snd, lie_zero, zero_lie,
    map_zero, add_zero, zero_add, sub_zero, map_add, map_sub, map_smul, smul_add]
  abel

private lemma unifiedCoreRB_V_V_snd (lam : k) (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V)
    (x y : V) :
    (unifiedCoreRB lam P_g Ω (0, x) (0, y)).2 =
      Ω.bracketV (Ω.P2 x) (Ω.P2 y) + Ω.tril (Ω.P2 x) (Ω.P1 y) -
        Ω.tril (Ω.P2 y) (Ω.P1 x) - Ω.P2 (Ω.bracketV (Ω.P2 x) y) +
        Ω.P2 (Ω.tril y (Ω.P1 x)) - Ω.P2 (Ω.bracketV x (Ω.P2 y)) -
        Ω.P2 (Ω.tril x (Ω.P1 y)) - lam • Ω.P2 (Ω.bracketV x y) := by
  simp only [unifiedCoreRB, Prod.snd_sub, unifiedCoreBracket_snd, unifiedCoreOp_fst,
    unifiedCoreOp_snd, Prod.snd_add, Prod.smul_snd, map_zero, add_zero, zero_add, sub_zero,
    map_add, map_sub, map_smul]
  abel

/-- Characterization of unified products: `UnifiedProductCore Ω` with `unifiedCoreOp P_g Ω` is a
Rota–Baxter Lie algebra of weight $\lambda$ if and only if `Ω` is a Rota–Baxter Lie extending
structure of weight $\lambda$. -/
theorem isUnifiedProduct_iff_isExtendingStructure
    {lam : k} {P_g : g →ₗ[k] g} (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
    (Ω : ExtendingMaps k g V) :
    IsUnifiedProduct lam P_g Ω ↔ IsExtendingStructure lam P_g Ω := by
  have hgV :
      (∀ (a : g) (y : V), unifiedCoreRB lam P_g Ω (a, 0) (0, y) = 0) ↔
        ((∀ (a : g) (y : V),
          ⁅P_g a, Ω.P1 y⁆ - Ω.trir (Ω.P2 y) (P_g a) + P_g (Ω.trir y (P_g a)) +
            Ω.P1 (Ω.tril y (P_g a)) - P_g ⁅a, Ω.P1 y⁆ + P_g (Ω.trir (Ω.P2 y) a) +
            Ω.P1 (Ω.tril (Ω.P2 y) a) + lam • P_g (Ω.trir y a) + lam • Ω.P1 (Ω.tril y a) = 0) ∧
        (∀ (a : g) (y : V),
          Ω.tril (Ω.P2 y) (P_g a) - Ω.P2 (Ω.tril y (P_g a)) -
            Ω.P2 (Ω.tril (Ω.P2 y) a) - lam • Ω.P2 (Ω.tril y a) = 0)) := by
    simp only [Prod.ext_iff, unifiedCoreRB_g_V_fst, unifiedCoreRB_g_V_snd, Prod.fst_zero,
      Prod.snd_zero, neg_eq_zero, forall_and]
  have hVV :
      (∀ x y : V, unifiedCoreRB lam P_g Ω (0, x) (0, y) = 0) ↔
        ((∀ x y : V,
          ⁅Ω.P1 x, Ω.P1 y⁆ + Ω.trir (Ω.P2 x) (Ω.P1 y) - Ω.trir (Ω.P2 y) (Ω.P1 x) +
            Ω.f (Ω.P2 x) (Ω.P2 y) + P_g (Ω.trir y (Ω.P1 x)) - P_g (Ω.f (Ω.P2 x) y) -
            Ω.P1 (Ω.bracketV (Ω.P2 x) y) + Ω.P1 (Ω.tril y (Ω.P1 x)) - P_g (Ω.trir x (Ω.P1 y)) -
            P_g (Ω.f x (Ω.P2 y)) - Ω.P1 (Ω.bracketV x (Ω.P2 y)) - Ω.P1 (Ω.tril x (Ω.P1 y)) -
            lam • P_g (Ω.f x y) - lam • Ω.P1 (Ω.bracketV x y) = 0) ∧
        (∀ x y : V,
          Ω.bracketV (Ω.P2 x) (Ω.P2 y) + Ω.tril (Ω.P2 x) (Ω.P1 y) -
            Ω.tril (Ω.P2 y) (Ω.P1 x) - Ω.P2 (Ω.bracketV (Ω.P2 x) y) +
            Ω.P2 (Ω.tril y (Ω.P1 x)) - Ω.P2 (Ω.bracketV x (Ω.P2 y)) -
            Ω.P2 (Ω.tril x (Ω.P1 y)) - lam • Ω.P2 (Ω.bracketV x y) = 0)) := by
    simp only [Prod.ext_iff, unifiedCoreRB_V_V_fst, unifiedCoreRB_V_V_snd, Prod.fst_zero,
      Prod.snd_zero, forall_and]
  constructor
  · rintro ⟨h_self, h_leibniz, h_rb⟩
    have h_lie := (isLieExtendingStructure_iff_lie_identities Ω).1 ⟨h_self, h_leibniz⟩
    have h_rb_zero : ∀ u v : g × V, unifiedCoreRB lam P_g Ω u v = 0 :=
      fun u v ↦ sub_eq_zero.mpr (h_rb u v)
    obtain ⟨h8, h9⟩ := hgV.1 (fun a y ↦ h_rb_zero (a, 0) (0, y))
    obtain ⟨h10, h11⟩ := hVV.1 (fun x y ↦ h_rb_zero (0, x) (0, y))
    exact ⟨h_lie, h8, h9, h10, h11⟩
  · rintro ⟨h_lie, h8, h9, h10, h11⟩
    obtain ⟨h_self, h_leibniz⟩ := (isLieExtendingStructure_iff_lie_identities Ω).2 h_lie
    have h_skew := unifiedCoreBracket_skew h_self
    have h_gV : ∀ (a : g) (y : V), unifiedCoreRB lam P_g Ω (a, 0) (0, y) = 0 := hgV.2 ⟨h8, h9⟩
    have h_Vg : ∀ (x : V) (a : g), unifiedCoreRB lam P_g Ω (0, x) (a, 0) = 0 :=
      fun x a ↦ by rw [unifiedCoreRB_swap lam P_g h_skew, h_gV a x, neg_zero]
    have h_VV : ∀ x y : V, unifiedCoreRB lam P_g Ω (0, x) (0, y) = 0 := hVV.2 ⟨h10, h11⟩
    refine ⟨h_self, h_leibniz, fun u v ↦ ?_⟩
    have hu : u = (u.1, 0) + (0, u.2) := by ext <;> simp
    have hv : v = (v.1, 0) + (0, v.2) := by ext <;> simp
    have h_rb_zero : unifiedCoreRB lam P_g Ω u v = 0 := by
      rw [hu, hv]
      simp only [unifiedCoreRB_add_left, unifiedCoreRB_add_right,
        unifiedCoreRB_g_g lam hP_g Ω, h_gV, h_Vg, h_VV, add_zero]
    exact sub_eq_zero.mp h_rb_zero

/-- Any Rota–Baxter Lie extending structure `Ω` endows `(V, Ω.P2)` with the structure of a right
Rota–Baxter Lie module over $(\mathfrak{g}, P_{\mathfrak{g}})$ under `Ω.tril`. -/
theorem isRightRotaBaxterModule_of_isExtendingStructure
    {lam : k} {P_g : g →ₗ[k] g} {Ω : ExtendingMaps k g V}
    (h : IsExtendingStructure lam P_g Ω) :
    LieModule.IsRightLieModule Ω.tril ∧
      LieModule.IsRightRotaBaxterModule lam P_g Ω.P2 Ω.tril := by
  refine ⟨h.cond2, fun a y ↦ ?_⟩
  have h9 := h.cond9 a y
  simp only [map_add, map_smul]
  rw [← sub_eq_zero]
  calc Ω.tril (Ω.P2 y) (P_g a) - (Ω.P2 (Ω.tril y (P_g a)) +
        Ω.P2 (Ω.tril (Ω.P2 y) a) + lam • Ω.P2 (Ω.tril y a))
      = Ω.tril (Ω.P2 y) (P_g a) - Ω.P2 (Ω.tril y (P_g a)) -
          Ω.P2 (Ω.tril (Ω.P2 y) a) - lam • Ω.P2 (Ω.tril y a) := by abel
    _ = 0 := h9

end Characterization

section UnifiedProductAPI

/-- Bundled Rota–Baxter Lie extending structure of weight $\lambda$ on `V` over
$(\mathfrak{g}, P_{\mathfrak{g}})$. -/
abbrev ExtendingStructure {k : Type*} [CommRing k] {g : Type*}
    [LieRing g] [LieAlgebra k g] (lam : k) (P_g : g →ₗ[k] g) (V : Type*)
    [AddCommGroup V] [Module k V] :=
  { Ω : ExtendingMaps k g V // IsExtendingStructure lam P_g Ω }

/-- Bundled unified product Rota–Baxter Lie algebra $\mathfrak{g} \natural V$ associated to an
extending structure `Ω`. -/
@[ext]
structure UnifiedProduct {k : Type*} [CommRing k] {g V : Type*}
    [LieRing g] [LieAlgebra k g] [AddCommGroup V] [Module k V]
    {lam : k} {P_g : g →ₗ[k] g} (Ω : ExtendingStructure lam P_g V) where
  /-- First component in $\mathfrak{g}$. -/
  fst : g
  /-- Second component in $V$. -/
  snd : V

variable {k : Type*} [CommRing k] {g V : Type*}
  [LieRing g] [LieAlgebra k g] [AddCommGroup V] [Module k V]

namespace UnifiedProduct

variable {lam : k} {P_g : g →ₗ[k] g} {Ω : ExtendingStructure lam P_g V}

/-- Construct an element of `UnifiedProduct Ω` from components in $\mathfrak{g}$ and $V$. -/
def pair (a : g) (x : V) : UnifiedProduct Ω := ⟨a, x⟩

/-- Definitional unfolding of `UnifiedProduct.pair`. -/
theorem pair_def (a : g) (x : V) : (pair a x : UnifiedProduct Ω) = ⟨a, x⟩ := rfl

/-- First projection of `UnifiedProduct.pair`. -/
@[simp, grind =] theorem pair_fst (a : g) (x : V) : (pair a x : UnifiedProduct Ω).fst = a := rfl

/-- Second projection of `UnifiedProduct.pair`. -/
@[simp, grind =] theorem pair_snd (a : g) (x : V) : (pair a x : UnifiedProduct Ω).snd = x := rfl

instance instAddCommGroup : AddCommGroup (UnifiedProduct Ω) where
  zero := ⟨0, 0⟩
  add u v := ⟨u.fst + v.fst, u.snd + v.snd⟩
  neg u := ⟨-u.fst, -u.snd⟩
  sub u v := ⟨u.fst - v.fst, u.snd - v.snd⟩
  nsmul n u := ⟨n • u.fst, n • u.snd⟩
  zsmul z u := ⟨z • u.fst, z • u.snd⟩
  add_assoc u v w := by ext <;> exact add_assoc _ _ _
  zero_add u := by ext <;> exact zero_add _
  add_zero u := by ext <;> exact add_zero _
  neg_add_cancel u := by ext <;> exact neg_add_cancel _
  add_comm u v := by ext <;> exact add_comm _ _
  nsmul_zero u := by ext <;> exact zero_nsmul _
  nsmul_succ n u := by ext <;> exact succ_nsmul _ _
  zsmul_zero' u := by ext <;> exact zero_zsmul _
  zsmul_succ' n u := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n u := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  sub_eq_add_neg u v := by ext <;> exact sub_eq_add_neg _ _

/-- First component of `0` in `UnifiedProduct Ω`. -/
@[simp, grind =] theorem fst_zero : (0 : UnifiedProduct Ω).fst = 0 := rfl

/-- Second component of `0` in `UnifiedProduct Ω`. -/
@[simp, grind =] theorem snd_zero : (0 : UnifiedProduct Ω).snd = 0 := rfl

/-- First component of addition in `UnifiedProduct Ω`. -/
@[simp, grind =] theorem fst_add (u v : UnifiedProduct Ω) : (u + v).fst = u.fst + v.fst := rfl

/-- Second component of addition in `UnifiedProduct Ω`. -/
@[simp, grind =] theorem snd_add (u v : UnifiedProduct Ω) : (u + v).snd = u.snd + v.snd := rfl

/-- First component of negation in `UnifiedProduct Ω`. -/
@[simp, grind =] theorem fst_neg (u : UnifiedProduct Ω) : (-u).fst = -u.fst := rfl

/-- Second component of negation in `UnifiedProduct Ω`. -/
@[simp, grind =] theorem snd_neg (u : UnifiedProduct Ω) : (-u).snd = -u.snd := rfl

/-- First component of subtraction in `UnifiedProduct Ω`. -/
@[simp, grind =] theorem fst_sub (u v : UnifiedProduct Ω) : (u - v).fst = u.fst - v.fst := rfl

/-- Second component of subtraction in `UnifiedProduct Ω`. -/
@[simp, grind =] theorem snd_sub (u v : UnifiedProduct Ω) : (u - v).snd = u.snd - v.snd := rfl

instance instModule : Module k (UnifiedProduct Ω) where
  smul c u := ⟨c • u.fst, c • u.snd⟩
  one_smul u := by ext <;> exact one_smul _ _
  mul_smul c d u := by ext <;> exact mul_smul _ _ _
  smul_zero c := by ext <;> exact smul_zero _
  smul_add c u v := by ext <;> exact smul_add _ _ _
  add_smul c d u := by ext <;> exact add_smul _ _ _
  zero_smul u := by ext <;> exact zero_smul _ _

/-- First component of scalar multiplication in `UnifiedProduct Ω`. -/
@[simp, grind =] theorem fst_smul (c : k) (u : UnifiedProduct Ω) : (c • u).fst = c • u.fst := rfl

/-- Second component of scalar multiplication in `UnifiedProduct Ω`. -/
@[simp, grind =] theorem snd_smul (c : k) (u : UnifiedProduct Ω) : (c • u).snd = c • u.snd := rfl

instance instBracket : Bracket (UnifiedProduct Ω) (UnifiedProduct Ω) where
  bracket u v :=
    ⟨⁅u.fst, v.fst⁆ + Ω.1.trir u.snd v.fst - Ω.1.trir v.snd u.fst + Ω.1.f u.snd v.snd,
      Ω.1.bracketV u.snd v.snd + Ω.1.tril u.snd v.fst - Ω.1.tril v.snd u.fst⟩

/-- First component of the Lie bracket in `UnifiedProduct Ω`. -/
@[simp, grind =]
theorem fst_bracket (u v : UnifiedProduct Ω) :
    ⁅u, v⁆.fst = ⁅u.fst, v.fst⁆ + Ω.1.trir u.snd v.fst - Ω.1.trir v.snd u.fst + Ω.1.f u.snd v.snd :=
  rfl

/-- Second component of the Lie bracket in `UnifiedProduct Ω`. -/
@[simp, grind =]
theorem snd_bracket (u v : UnifiedProduct Ω) :
    ⁅u, v⁆.snd = Ω.1.bracketV u.snd v.snd + Ω.1.tril u.snd v.fst - Ω.1.tril v.snd u.fst :=
  rfl

instance instLieRing : LieRing (UnifiedProduct Ω) where
  toAddCommGroup := instAddCommGroup
  toBracket := instBracket
  add_lie u v w := by ext <;> simp [add_lie] <;> abel
  lie_add u v w := by ext <;> simp [lie_add] <;> abel
  lie_self u := by
    have h := ((isLieExtendingStructure_iff_lie_identities Ω.1).2 Ω.2.1).1 (u.fst, u.snd)
    ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  leibniz_lie u v w := by
    have h := ((isLieExtendingStructure_iff_lie_identities Ω.1).2 Ω.2.1).2
      (u.fst, u.snd) (v.fst, v.snd) (w.fst, w.snd)
    ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

instance instLieAlgebra : LieAlgebra k (UnifiedProduct Ω) where
  toModule := instModule
  lie_smul c u v := by ext <;> simp [lie_smul, smul_add, smul_sub]

end UnifiedProduct

/-- The Rota–Baxter linear operator $\mathcal{P}(a, x) = (P_{\mathfrak{g}}(a) + P_1(x), P_2(x))$ on
the bundled unified product `UnifiedProduct Ω`. -/
def unifiedOp {lam : k} {P_g : g →ₗ[k] g} (Ω : ExtendingStructure lam P_g V) :
    UnifiedProduct Ω →ₗ[k] UnifiedProduct Ω where
  toFun u := ⟨P_g u.fst + Ω.1.P1 u.snd, Ω.1.P2 u.snd⟩
  map_add' u v := by
    ext
    · simp only [UnifiedProduct.fst_add, UnifiedProduct.snd_add, map_add]
      abel
    · simp only [UnifiedProduct.snd_add, map_add]
  map_smul' c u := by ext <;> simp [smul_add]

/-- Definitional unfolding of `unifiedOp`. -/
theorem unifiedOp_def {lam : k} {P_g : g →ₗ[k] g} (Ω : ExtendingStructure lam P_g V) :
    unifiedOp Ω =
      { toFun := fun u ↦ ⟨P_g u.fst + Ω.1.P1 u.snd, Ω.1.P2 u.snd⟩
        map_add' := fun u v ↦ by
          ext
          · simp only [UnifiedProduct.fst_add, UnifiedProduct.snd_add, map_add]
            abel
          · simp only [UnifiedProduct.snd_add, map_add]
        map_smul' := fun c u ↦ by ext <;> simp [smul_add] } :=
  rfl

/-- First component of `unifiedOp Ω u`. -/
@[simp, grind =]
theorem unifiedOp_fst {lam : k} {P_g : g →ₗ[k] g} (Ω : ExtendingStructure lam P_g V)
    (u : UnifiedProduct Ω) : (unifiedOp Ω u).fst = P_g u.fst + Ω.1.P1 u.snd := rfl

/-- Second component of `unifiedOp Ω u`. -/
@[simp, grind =]
theorem unifiedOp_snd {lam : k} {P_g : g →ₗ[k] g} (Ω : ExtendingStructure lam P_g V)
    (u : UnifiedProduct Ω) : (unifiedOp Ω u).snd = Ω.1.P2 u.snd := rfl

/-- `unifiedOp Ω` is a Rota–Baxter Lie operator of weight $\lambda$ on `UnifiedProduct Ω`. -/
theorem isRotaBaxterLieOperator_unifiedOp {lam : k} {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
    (Ω : ExtendingStructure lam P_g V) :
    LieAlgebra.IsRotaBaxterLieOperator lam (unifiedOp Ω) := by
  intro u v
  have hup := ((isUnifiedProduct_iff_isExtendingStructure hP_g Ω.1).2 Ω.2).2.2
    (u.fst, u.snd) (v.fst, v.snd)
  ext
  · exact congrArg Prod.fst hup
  · exact congrArg Prod.snd hup

/-- Canonical inclusion $(\mathfrak{g}, P_{\mathfrak{g}}) \to (\mathfrak{g} \natural V,
\mathcal{P})$ mapping $a \mapsto (a, 0)$ as a Rota–Baxter Lie algebra morphism. -/
def inlRotaBaxterHom {lam : k} {P_g : g →ₗ[k] g} (Ω : ExtendingStructure lam P_g V) :
    LieAlgebra.RotaBaxterLieHom P_g (unifiedOp Ω) where
  toFun a := ⟨a, 0⟩
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp
  map_lie' {a b} := by ext <;> simp
  map_rb' a := by ext <;> simp

/-- Definitional unfolding of `inlRotaBaxterHom`. -/
theorem inlRotaBaxterHom_def {lam : k} {P_g : g →ₗ[k] g} (Ω : ExtendingStructure lam P_g V) :
    inlRotaBaxterHom Ω =
      { toFun := fun a ↦ ⟨a, 0⟩
        map_add' := fun a b ↦ by ext <;> simp
        map_smul' := fun c a ↦ by ext <;> simp
        map_lie' := fun {a b} ↦ by ext <;> simp
        map_rb' := fun a ↦ by ext <;> simp } :=
  rfl

/-- First component of `inlRotaBaxterHom Ω a`. -/
@[simp, grind =]
theorem inlRotaBaxterHom_fst {lam : k} {P_g : g →ₗ[k] g} (Ω : ExtendingStructure lam P_g V)
    (a : g) : (inlRotaBaxterHom Ω a).fst = a := rfl

/-- Second component of `inlRotaBaxterHom Ω a`. -/
@[simp, grind =]
theorem inlRotaBaxterHom_snd {lam : k} {P_g : g →ₗ[k] g} (Ω : ExtendingStructure lam P_g V)
    (a : g) : (inlRotaBaxterHom Ω a).snd = 0 := rfl

/-- The canonical inclusion `inlRotaBaxterHom Ω` is injective. -/
theorem inlRotaBaxterHom_injective {lam : k} {P_g : g →ₗ[k] g}
    (Ω : ExtendingStructure lam P_g V) :
    Function.Injective (inlRotaBaxterHom Ω) :=
  fun _ _ h ↦ congrArg UnifiedProduct.fst h

/-- Canonical $k$-linear projection `UnifiedProduct Ω →ₗ[k] V` onto the complement component. -/
def sndLinearMap {lam : k} {P_g : g →ₗ[k] g} (Ω : ExtendingStructure lam P_g V) :
    UnifiedProduct Ω →ₗ[k] V where
  toFun u := u.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `sndLinearMap`. -/
theorem sndLinearMap_def {lam : k} {P_g : g →ₗ[k] g} (Ω : ExtendingStructure lam P_g V) :
    sndLinearMap Ω =
      { toFun := fun u ↦ u.snd
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } :=
  rfl

/-- Pointwise evaluation of `sndLinearMap Ω`. -/
@[simp, grind =]
theorem sndLinearMap_apply {lam : k} {P_g : g →ₗ[k] g} (Ω : ExtendingStructure lam P_g V)
    (u : UnifiedProduct Ω) : sndLinearMap Ω u = u.snd := rfl

/-- `sndLinearMap Ω` vanishes on the image of `inlRotaBaxterHom Ω`. -/
@[simp, grind =]
theorem sndLinearMap_inlRotaBaxterHom {lam : k} {P_g : g →ₗ[k] g}
    (Ω : ExtendingStructure lam P_g V) (a : g) :
    sndLinearMap Ω (inlRotaBaxterHom Ω a) = 0 := rfl

end UnifiedProductAPI

section PrintedLhsDiscrepancy

open TauCeti.LieAlgebra

/-- Extending datum over `AffineLine ℚ` (with `P_g = 0`) through `AffineLine ℚ` with
`P₂ = AffineLine.swapDiagOp ℚ`, witnessing the printed `P[g, h]` discrepancy in Section 2. -/
def swapDiagExtendingMaps :
    ExtendingMaps ℚ (AffineLine ℚ) (AffineLine ℚ) where
  tril := 0
  trir := 0
  f := 0
  bracketV :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⁅x, y⁆
          map_add' := fun y z ↦ lie_add x y z
          map_smul' := fun c y ↦ lie_smul c x y }
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ add_lie x y z
      map_smul' := fun c x ↦ LinearMap.ext fun z ↦ smul_lie c x z }
  P1 := 0
  P2 := AffineLine.swapDiagOp ℚ

/-- On `swapDiagExtendingMaps`, the unified bracket satisfies `lie_self` and `leibniz_lie` and
`unifiedCoreOp` satisfies the printed equation `P[u, v] = P([P u, v] + [u, P v] + 0 • [u, v])` at
weight `0`, whereas `IsExtendingStructure 0 0 swapDiagExtendingMaps` fails at condition (xi). -/
theorem swapDiagExtendingMaps_printed_lhs_holds_not_extending :
    (∀ u, unifiedCoreBracket swapDiagExtendingMaps u u = 0) ∧
    (∀ u v w,
      unifiedCoreBracket swapDiagExtendingMaps u (unifiedCoreBracket swapDiagExtendingMaps v w) =
        unifiedCoreBracket swapDiagExtendingMaps (unifiedCoreBracket swapDiagExtendingMaps u v) w +
          unifiedCoreBracket swapDiagExtendingMaps v
            (unifiedCoreBracket swapDiagExtendingMaps u w)) ∧
    (∀ u v,
      unifiedCoreOp 0 swapDiagExtendingMaps (unifiedCoreBracket swapDiagExtendingMaps u v) =
        unifiedCoreOp 0 swapDiagExtendingMaps
          (unifiedCoreBracket swapDiagExtendingMaps (unifiedCoreOp 0 swapDiagExtendingMaps u) v +
            unifiedCoreBracket swapDiagExtendingMaps u (unifiedCoreOp 0 swapDiagExtendingMaps v) +
            (0 : ℚ) • unifiedCoreBracket swapDiagExtendingMaps u v)) ∧
    ¬ IsExtendingStructure (0 : ℚ) 0 swapDiagExtendingMaps := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    refine Prod.ext ?_ ?_ <;> simp [swapDiagExtendingMaps]
  · intro u v w
    refine Prod.ext ?_ ?_
    · simp only [unifiedCoreBracket_fst, Prod.fst_add, swapDiagExtendingMaps,
        LinearMap.zero_apply, add_zero, sub_zero]
      exact leibniz_lie u.1 v.1 w.1
    · simp only [unifiedCoreBracket_snd, Prod.snd_add, swapDiagExtendingMaps,
        LinearMap.zero_apply, add_zero, sub_zero, LinearMap.coe_mk, AddHom.coe_mk]
      exact leibniz_lie u.2 v.2 w.2
  · intro u v
    refine Prod.ext ?_ ?_
    · simp [swapDiagExtendingMaps]
    · simp only [unifiedCoreOp_snd, unifiedCoreBracket_snd, Prod.snd_add, zero_smul, add_zero,
        swapDiagExtendingMaps, LinearMap.zero_apply, sub_zero, LinearMap.coe_mk, AddHom.coe_mk]
      exact AffineLine.swapDiagOp_apply_lie_eq ℚ u.2 v.2
  · intro h
    apply AffineLine.not_isRotaBaxterLieOperator_swapDiagOp (R := ℚ)
    intro x y
    have h11 := h.cond11 x y
    simp only [swapDiagExtendingMaps, LinearMap.zero_apply, map_zero, add_zero, sub_zero, zero_smul,
      LinearMap.coe_mk, AddHom.coe_mk, map_add] at h11 ⊢
    calc ⁅AffineLine.swapDiagOp ℚ x, AffineLine.swapDiagOp ℚ y⁆
        = (AffineLine.swapDiagOp ℚ ⁅AffineLine.swapDiagOp ℚ x, y⁆ +
            AffineLine.swapDiagOp ℚ ⁅x, AffineLine.swapDiagOp ℚ y⁆) +
          (⁅AffineLine.swapDiagOp ℚ x, AffineLine.swapDiagOp ℚ y⁆ -
            AffineLine.swapDiagOp ℚ ⁅AffineLine.swapDiagOp ℚ x, y⁆ -
            AffineLine.swapDiagOp ℚ ⁅x, AffineLine.swapDiagOp ℚ y⁆) := by abel
      _ = AffineLine.swapDiagOp ℚ ⁅AffineLine.swapDiagOp ℚ x, y⁆ +
            AffineLine.swapDiagOp ℚ ⁅x, AffineLine.swapDiagOp ℚ y⁆ := by rw [h11, add_zero]

end PrintedLhsDiscrepancy

end Papers.arxiv_2306_15874
